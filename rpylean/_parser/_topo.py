"""
Topological declaration indexer and cycle validator for unordered environments.

`.olean` / `.ltar` `ModuleData` arrays can store declarations in arbitrary (or
reverse-topological) order. Before checking, declarations must be sorted into a
valid dependency order with mutual/inductive blocks grouped contiguously so that
`KernelChecker.check_reference` enforces acyclicity and `Environment` enables
warm-checker reuse.
"""

from __future__ import absolute_import

from rpython.rlib.listsort import make_timsort_class
from rpython.rlib.objectmodel import always_inline, dont_inline, try_inline
from rpython.rtyper.lltypesystem import lltype, rffi

from rpylean._objects._dag import (
    DAG_APP,
    DAG_BVAR,
    DAG_CONST,
    DAG_FORALL,
    DAG_LAM,
    DAG_LET,
    DAG_LIT,
    DAG_PROJ,
    DAG_SHARED_BIT,
    DAG_SORT,
    DAG_TAG_MASK,
)
from rpylean._objects._decls import (
    NO_GROUP,
    Constructor,
    DeclKindWalker,
    Definition,
    Inductive,
    Quotient,
    Recursor,
)
from rpylean._objects._exprs import LitNat
from rpylean._objects._names import (
    SAFETY_PARTIAL,
    SAFETY_UNSAFE,
    Name,
    name_dict,
)
from rpylean._rlib.rraw import (
    SIGNED_ARRAY as _SIGNED_ARRAY,
    alloc_u8_mmap as _alloc_u8_mmap,
    alloc_words as _alloc_words,
    free_u8_mmap as _free_u8_mmap,
    free_words as _free_words,
    grow_words as _grow_words,
    s32 as _s32,
)
from rpylean.exceptions import CyclicDeclarations

_WHITE = 0
_GRAY = 1
_BLACK = 2

_QUOT_NAME = Name.simple("Quot")
_QUOT_MK_NAME = _QUOT_NAME.child("mk")
_EQ_NAME = Name.simple("Eq")
_NAT_NAME = Name.simple("Nat")
_STRING_NAME = Name.simple("String")


class _DeclRootCollector(DeclKindWalker):
    """Collect root `FlatDAG` expression IDs and implicit kernel deps for a decl."""

    _attrs_ = ['roots', 'extra_names']

    def __init__(self, roots, extra_names):
        self.roots = roots
        self.extra_names = extra_names

    def collect(self, decl):
        if decl.type_id >= 0:
            self.roots.append(decl.type_id)
        decl.kind.accept(self)

    def visit_definition(self, kind):
        if kind.value_id >= 0:
            self.roots.append(kind.value_id)

    def visit_theorem(self, kind):
        if kind.value_id >= 0:
            self.roots.append(kind.value_id)

    def visit_opaque(self, kind):
        if kind.value_id >= 0:
            self.roots.append(kind.value_id)

    def visit_quotient(self, kind):
        qk = kind.kind
        if qk == Quotient.KIND_TYPE:
            return
        self.extra_names.append(_QUOT_NAME)
        if qk == Quotient.KIND_LIFT:
            self.extra_names.append(_EQ_NAME)
        elif qk == Quotient.KIND_IND:
            self.extra_names.append(_QUOT_MK_NAME)

    def visit_inductive(self, kind):
        for cn in kind.ctor_names:
            self.extra_names.append(cn)
        if kind.all is not None:
            for an in kind.all:
                self.extra_names.append(an)

    def visit_constructor(self, kind):
        if kind.induct is not Name.ANONYMOUS:
            self.extra_names.append(kind.induct)

    def visit_recursor(self, kind):
        for rule in kind.rules:
            if rule.rhs_id >= 0:
                self.roots.append(rule.rhs_id)
            self.extra_names.append(rule.ctor_name)
        if kind.all is not None:
            for an in kind.all:
                self.extra_names.append(an)


class _MemberKey(object):
    _attrs_ = ['decl', 'rank', 'primary', 'secondary']

    def __init__(self, decl, rank, primary, secondary=0):
        self.decl = decl
        self.rank = rank
        self.primary = primary
        self.secondary = secondary


def _member_lt(a, b):
    if a.rank != b.rank:
        return a.rank < b.rank
    if a.primary != b.primary:
        return a.primary < b.primary
    return a.secondary < b.secondary


_MemberSort = make_timsort_class(lt=_member_lt)


def _sort_block_members(members):
    """Order members of an inductive/mutual block canonically:
    Inductives (in `all` order) -> Constructors (by induct then `cidx`) ->
    Recursors -> mutual Definitions (in `all` order)."""
    if len(members) <= 1:
        return members
    ind_pos = name_dict()
    def_pos = name_dict()
    for decl in members:
        kind = decl.kind
        if isinstance(kind, Inductive) and kind.all is not None:
            for i in range(len(kind.all)):
                if kind.all[i] not in ind_pos:
                    ind_pos[kind.all[i]] = i
        elif isinstance(kind, Definition):
            all_names = kind._get_all()
            if all_names is not None:
                for i in range(len(all_names)):
                    if all_names[i] not in def_pos:
                        def_pos[all_names[i]] = i
    keys = []
    for i in range(len(members)):
        decl = members[i]
        kind = decl.kind
        if isinstance(kind, Inductive):
            keys.append(_MemberKey(decl, 0, ind_pos.get(decl.name, i)))
        elif isinstance(kind, Constructor):
            keys.append(_MemberKey(decl, 1, ind_pos.get(kind.induct, 0), kind.cidx))
        elif isinstance(kind, Recursor):
            keys.append(_MemberKey(decl, 2, i))
        elif isinstance(kind, Definition):
            keys.append(_MemberKey(decl, 3, def_pos.get(decl.name, i)))
        else:
            keys.append(_MemberKey(decl, 4, i))
    _MemberSort(keys).sort()
    return [k.decl for k in keys]


def _names_list_eq(a, b):
    if len(a) != len(b):
        return False
    for i in range(len(a)):
        if not a[i].syntactic_eq(b[i]):
            return False
    return True


def _valid_all_list(all_names, self_name):
    """Return True iff ``all_names`` is non-empty, duplicate-free, and
    contains ``self_name``."""
    if all_names is None or len(all_names) == 0:
        return False
    n = len(all_names)
    if n == 1:
        return all_names[0].syntactic_eq(self_name)
    seen = name_dict()
    has_self = False
    for an in all_names:
        if an in seen:
            return False
        seen[an] = True
        if an.syntactic_eq(self_name):
            has_self = True
    return has_self


def _name_in_list(target, names):
    for nm in names:
        if nm.syntactic_eq(target):
            return True
    return False


class _TopoStack(object):
    """Unmanaged 64-bit DFS frame stack for `_topo_dfs` (zero GC list churn)."""

    _attrs_ = ['buf', 'top', 'cap']

    def __init__(self, initial_cap=1 << 14):
        if initial_cap < 16:
            initial_cap = 16
        self.buf = _alloc_words(initial_cap)
        self.top = 0
        self.cap = initial_cap

    def free(self):
        if self.buf:
            _free_words(self.buf)
            self.buf = lltype.nullptr(_SIGNED_ARRAY)
            self.top = 0
            self.cap = 0

    @dont_inline
    def grow(self, stop):
        ncap = self.cap * 2
        self.buf = _grow_words(self.buf, stop, ncap)
        self.cap = ncap
        return self.buf

    @always_inline
    def push(self, val):
        stop = self.top
        if stop == self.cap:
            buf = self.grow(stop)
        else:
            buf = self.buf
        buf[stop] = val
        self.top = stop + 1


@always_inline
def _get_node_color(arr, nid):
    byte = rffi.cast(lltype.Signed, arr[nid >> 2])
    return (byte >> ((nid & 3) << 1)) & 3


@always_inline
def _set_node_color(arr, nid, color):
    idx = nid >> 2
    shift = (nid & 3) << 1
    byte = rffi.cast(lltype.Signed, arr[idx])
    byte = (byte & ~(3 << shift)) | (color << shift)
    arr[idx] = rffi.cast(rffi.UCHAR, byte)


@always_inline
def _is_live(nid, num_nodes, node_color):
    return 0 <= nid < num_nodes and _get_node_color(node_color, nid) != _BLACK


@always_inline
def _child_is_live(cid, num_nodes, nodes, node_color):
    if not (0 <= cid < num_nodes):
        return False
    chdr = _s32(nodes[cid * 3])
    if (chdr & DAG_SHARED_BIT) != 0:
        return _get_node_color(node_color, cid) != _BLACK
    ctag = chdr & DAG_TAG_MASK
    return ctag != DAG_BVAR and ctag != DAG_SORT


@always_inline
def _push_local(nid, num_nodes, node_color, local_seen, work):
    if _is_live(nid, num_nodes, node_color) and nid not in local_seen:
        local_seen[nid] = True
        work.append(nid)


@try_inline
def _leaf_dep_group(tag, arg, dag_name_to_group, lits, nat_group, string_group):
    if tag == DAG_CONST:
        return dag_name_to_group[arg]
    return nat_group if isinstance(lits[arg], LitNat) else string_group


def _walk_dag_local(
    start_nids, active_gid, dag, num_nodes, node_color,
    dag_name_to_group, nat_group, string_group,
    group_color, group_is_block, cur_group_stack,
    group_rep_name, stack,
):
    """Locally walk acyclic `FlatDAG` subgraphs rooted at ``start_nids``,
    stopping at `BLACK` nodes (without modifying `node_color`).

    Used both for:
      1. Block groups (`Inductive`/`Constructor`/`Recursor` and mutual/unsafe
         `Definition` blocks), so `FlatDAG` nodes inside a block are never
         marked `BLACK` while the block itself is still `GRAY`.
      2. The rare case where a non-block group encounters a `GRAY` `FlatDAG`
         node (cycle detection / exact cycle path extraction).
    """
    nodes = dag.nodes
    let_pairs = dag.let_pairs
    proj_pairs = dag.proj_pairs
    lits = dag.lits
    local_seen = {}
    work = []
    for nid in start_nids:
        _push_local(nid, num_nodes, node_color, local_seen, work)
    while work:
        nid = work.pop()
        base = nid * 3
        tag = _s32(nodes[base]) & DAG_TAG_MASK
        if tag == DAG_APP or tag == DAG_LAM or tag == DAG_FORALL:
            a = _s32(nodes[base + 1])
            b = _s32(nodes[base + 2])
            _push_local(b, num_nodes, node_color, local_seen, work)
            _push_local(a, num_nodes, node_color, local_seen, work)
        elif tag == DAG_LET:
            a = _s32(nodes[base + 1])
            pidx = _s32(nodes[base + 2])
            v = _s32(let_pairs[pidx << 1])
            b = _s32(let_pairs[(pidx << 1) + 1])
            _push_local(b, num_nodes, node_color, local_seen, work)
            _push_local(v, num_nodes, node_color, local_seen, work)
            _push_local(a, num_nodes, node_color, local_seen, work)
        elif tag == DAG_CONST or tag == DAG_LIT:
            dep_g = _leaf_dep_group(
                tag, _s32(nodes[base + 1]),
                dag_name_to_group, lits, nat_group, string_group,
            )
            if dep_g >= 0:
                _check_or_push_group(
                    dep_g, active_gid, group_color, group_is_block,
                    cur_group_stack, group_rep_name, stack,
                )
        elif tag == DAG_PROJ:
            sid = _s32(nodes[base + 1])
            _push_local(sid, num_nodes, node_color, local_seen, work)
            pidx = _s32(nodes[base + 2])
            dep_g = dag_name_to_group[_s32(proj_pairs[pidx << 1])]
            if dep_g >= 0:
                _check_or_push_group(
                    dep_g, active_gid, group_color, group_is_block,
                    cur_group_stack, group_rep_name, stack,
                )


def _raise_cycle(dep_g, cur_group_stack, group_rep_name):
    cycle = []
    found = False
    for g in cur_group_stack:
        if g == dep_g:
            found = True
        if found:
            cycle.append(group_rep_name[g])
    cycle.append(group_rep_name[dep_g])
    raise CyclicDeclarations(cycle)


def _check_or_push_group(
    dep_g, active_gid, group_color, group_is_block,
    cur_group_stack, group_rep_name, stk,
):
    gc = group_color[dep_g]
    if gc == _BLACK:
        return
    if gc == _GRAY:
        if dep_g == active_gid and group_is_block[dep_g]:
            return
        _raise_cycle(dep_g, cur_group_stack, group_rep_name)
    stk.push((dep_g << 2) | 2)  # ENTER group


def _valid_def_block(decl, all_names, decls, name_to_decl):
    """Return True iff every name in ``all_names`` is a declared `Definition`
    with matching ``safety`` and identical ``all`` list."""
    if not _valid_all_list(all_names, decl.name):
        return False
    safety = decl.safety
    for an in all_names:
        idx = name_to_decl.get(an, -1)
        if idx < 0:
            return False
        other = decls[idx]
        other_kind = other.kind
        if other.safety != safety or not isinstance(other_kind, Definition):
            return False
        other_all = other_kind._get_all()
        if other_all is None or not _names_list_eq(other_all, all_names):
            return False
    return True


def _get_or_add_block(key, key_to_group, group_is_block, group_rep_name):
    g = key_to_group.get(key, -1)
    if g < 0:
        g = len(group_is_block)
        group_is_block.append(True)
        group_rep_name.append(key)
        key_to_group[key] = g
    return g


def _partition_groups(decls):
    """Partition declarations into validated block groups and singletons.

    Keeps inductive and definition block namespaces strictly separate and
    verifies member agreement (`all`, `safety`, `ctor_names`) so forged `all`
    lists cannot merge unrelated declarations or safe recursors into one block.
    """
    n_decls = len(decls)
    name_to_decl = name_dict()
    for i in range(n_decls):
        nm = decls[i].name
        if nm not in name_to_decl:
            name_to_decl[nm] = i

    ind_key_to_group = name_dict()
    def_key_to_group = name_dict()
    ind_idx_by_name = name_dict()
    decl_to_group = [-1] * n_decls
    group_is_block = []
    group_rep_name = []

    # Pass 1a: Inductives and unsafe/partial Definition blocks.
    for i in range(n_decls):
        decl = decls[i]
        kind = decl.kind
        if isinstance(kind, Inductive):
            all_names = kind.all
            if not _valid_all_list(all_names, decl.name):
                continue
            first_nm = all_names[0]
            first_idx = name_to_decl.get(first_nm, -1)
            if first_idx < 0:
                continue
            first_decl = decls[first_idx]
            first_kind = first_decl.kind
            if (
                not isinstance(first_kind, Inductive)
                or first_decl.safety != decl.safety
                or first_kind.all is None
                or not _names_list_eq(first_kind.all, all_names)
            ):
                continue
            g = _get_or_add_block(
                first_nm, ind_key_to_group, group_is_block, group_rep_name,
            )
            ind_idx_by_name[decl.name] = i
            decl_to_group[i] = g
        elif isinstance(kind, Definition):
            safety = decl.safety
            if safety != SAFETY_UNSAFE and safety != SAFETY_PARTIAL:
                continue
            all_names = kind._get_all()
            if all_names is None:
                if safety == SAFETY_UNSAFE:
                    g = len(group_is_block)
                    group_is_block.append(True)
                    group_rep_name.append(decl.name)
                    decl_to_group[i] = g
                continue
            if not _valid_def_block(decl, all_names, decls, name_to_decl):
                continue
            decl_to_group[i] = _get_or_add_block(
                all_names[0], def_key_to_group, group_is_block, group_rep_name,
            )

    # Pass 1b: Attach validated Constructors and Recursors to their Inductive's
    # block; all other declarations become standalone singleton groups.
    for i in range(n_decls):
        if decl_to_group[i] >= 0:
            continue
        decl = decls[i]
        kind = decl.kind
        g = -1
        if isinstance(kind, Constructor):
            ind_idx = ind_idx_by_name.get(kind.induct, -1)
            if ind_idx >= 0:
                ind_decl = decls[ind_idx]
                ind_kind = ind_decl.kind
                assert isinstance(ind_kind, Inductive)
                if (
                    decl.safety == ind_decl.safety
                    and _name_in_list(decl.name, ind_kind.ctor_names)
                ):
                    g = decl_to_group[ind_idx]
        elif isinstance(kind, Recursor):
            if kind.all is not None and len(kind.all) > 0:
                ind_idx = ind_idx_by_name.get(kind.all[0], -1)
                if ind_idx >= 0:
                    ind_decl = decls[ind_idx]
                    ind_kind = ind_decl.kind
                    assert isinstance(ind_kind, Inductive)
                    if (
                        decl.safety == ind_decl.safety
                        and ind_kind.all is not None
                        and _names_list_eq(kind.all, ind_kind.all)
                    ):
                        g = decl_to_group[ind_idx]
        if g < 0:
            g = len(group_is_block)
            group_is_block.append(False)
            group_rep_name.append(decl.name)
        decl_to_group[i] = g

    return name_to_decl, decl_to_group, group_is_block, group_rep_name


def order_declarations(decls, dag, num_nodes):
    """Topologically sort ``decls`` using their `FlatDAG` expressions and
    inductive/mutual block relationships.

    Returns ``(ordered_decls, decl_groups)`` where ``decl_groups[i]`` is the
    ``group`` argument to pass to `Environment.register_declaration` (`NO_GROUP`
    for standalone declarations, or a shared non-negative block ID for members
    of an inductive or mutual-definition block).

    Raises `CyclicDeclarations` if any dependency cycle exists outside a valid
    inductive or mutual/unsafe definition block.
    """
    n_decls = len(decls)
    if n_decls == 0:
        return [], []

    name_to_decl, decl_to_group, group_is_block, group_rep_name = (
        _partition_groups(decls)
    )
    n_groups = len(group_is_block)

    # Compact CSR adjacency: group -> member declaration indices.
    group_head = [-1] * n_groups
    decl_next = [-1] * n_decls
    i = n_decls - 1
    while i >= 0:
        g = decl_to_group[i]
        decl_next[i] = group_head[g]
        group_head[g] = i
        i -= 1

    # Pre-map FlatDAG name indices -> target group index (-1 if external).
    dag_names = dag.names
    n_names = len(dag_names)
    dag_name_to_group = [-1] * n_names
    for nidx in range(n_names):
        di = name_to_decl.get(dag_names[nidx], -1)
        if di >= 0:
            dag_name_to_group[nidx] = decl_to_group[di]

    nat_di = name_to_decl.get(_NAT_NAME, -1)
    nat_group = decl_to_group[nat_di] if nat_di >= 0 else -1
    str_di = name_to_decl.get(_STRING_NAME, -1)
    string_group = decl_to_group[str_di] if str_di >= 0 else -1

    # 2-bit-per-node color table for shared FlatDAG nodes + raw DFS stack.
    color_bytes = (num_nodes >> 2) + 1
    if color_bytes < 16:
        color_bytes = 16
    node_color, color_mmap = _alloc_u8_mmap(color_bytes)
    stk = None
    try:
        stk = _TopoStack()
        res = _topo_dfs(
            decls, dag, num_nodes, node_color, stk, n_groups,
            group_head, decl_next, name_to_decl, decl_to_group,
            group_is_block, group_rep_name, dag_name_to_group,
            nat_group, string_group,
        )
    finally:
        if stk is not None:
            stk.free()
        _free_u8_mmap(node_color, color_mmap)
    return res


def _topo_dfs(
    decls, dag, num_nodes, node_color, stk, n_groups,
    group_head, decl_next, name_to_decl, decl_to_group,
    group_is_block, group_rep_name, dag_name_to_group,
    nat_group, string_group,
):
    ordered_decls = []
    decl_groups = []
    group_color = [_WHITE] * n_groups
    nodes = dag.nodes
    let_pairs = dag.let_pairs
    proj_pairs = dag.proj_pairs
    lits = dag.lits
    sbuf = stk.buf
    stop = stk.top
    scap = stk.cap
    cur_group_stack = []
    roots = []
    extra_names = []
    collector = _DeclRootCollector(roots, extra_names)

    # Stack frame encoding:
    #   bit 0: 0 = ENTER, 1 = EXIT
    #   bit 1: 0 = FlatDAG node, 1 = Group
    #   bits 2..: nid or gid
    for start_g in range(n_groups):
        if group_color[start_g] != _WHITE:
            continue
        if stop == scap:
            sbuf = stk.grow(stop)
            scap = stk.cap
        sbuf[stop] = (start_g << 2) | 2
        stop += 1
        while stop > 0:
            stop -= 1
            frame = sbuf[stop]
            is_exit = frame & 1
            is_group = frame & 2
            ident = frame >> 2
            if is_group:
                g = ident
                if is_exit:
                    group_color[g] = _BLACK
                    cur_group_stack.pop()
                    if not group_is_block[g]:
                        d = group_head[g]
                        while d >= 0:
                            ordered_decls.append(decls[d])
                            decl_groups.append(NO_GROUP)
                            d = decl_next[d]
                    else:
                        members = []
                        d = group_head[g]
                        while d >= 0:
                            members.append(decls[d])
                            d = decl_next[d]
                        members = _sort_block_members(members)
                        blk_gid = len(ordered_decls)
                        for m in members:
                            ordered_decls.append(m)
                            decl_groups.append(blk_gid)
                else:
                    gc = group_color[g]
                    if gc == _BLACK:
                        continue
                    if gc == _GRAY:
                        active_gid = cur_group_stack[-1] if cur_group_stack else -1
                        if g == active_gid and group_is_block[g]:
                            continue
                        _raise_cycle(g, cur_group_stack, group_rep_name)
                    group_color[g] = _GRAY
                    cur_group_stack.append(g)
                    if stop == scap:
                        sbuf = stk.grow(stop)
                        scap = stk.cap
                    sbuf[stop] = (g << 2) | 3  # EXIT group
                    stop += 1
                    del roots[:]
                    del extra_names[:]
                    d = group_head[g]
                    while d >= 0:
                        collector.collect(decls[d])
                        d = decl_next[d]
                    if extra_names:
                        stk.top = stop
                        for ename in extra_names:
                            edi = name_to_decl.get(ename, -1)
                            if edi >= 0:
                                _check_or_push_group(
                                    decl_to_group[edi], g, group_color,
                                    group_is_block, cur_group_stack,
                                    group_rep_name, stk,
                                )
                        sbuf = stk.buf
                        stop = stk.top
                        scap = stk.cap
                    if group_is_block[g]:
                        # Walk block DAG roots locally without mutating
                        # node_color so no node reaching `g` is marked
                        # BLACK while `g` is still GRAY.
                        stk.top = stop
                        _walk_dag_local(
                            roots, g, dag, num_nodes, node_color,
                            dag_name_to_group, nat_group, string_group,
                            group_color, group_is_block, cur_group_stack,
                            group_rep_name, stk,
                        )
                        sbuf = stk.buf
                        stop = stk.top
                        scap = stk.cap
                    else:
                        for r_nid in roots:
                            if _child_is_live(r_nid, num_nodes, nodes, node_color):
                                if stop == scap:
                                    sbuf = stk.grow(stop)
                                    scap = stk.cap
                                sbuf[stop] = r_nid << 2  # ENTER node
                                stop += 1
            elif is_exit:
                _set_node_color(node_color, ident, _BLACK)
            else:
                nid = ident
                while True:
                    base = nid * 3
                    hdr = _s32(nodes[base])
                    tag = hdr & DAG_TAG_MASK
                    if (hdr & DAG_SHARED_BIT) == 0:
                        # Unshared FlatDAG node (in-degree 1): skip `node_color`
                        # and EXIT frames; tail-iterate left spine `a` in place.
                        if tag == DAG_APP or tag == DAG_LAM or tag == DAG_FORALL:
                            a = _s32(nodes[base + 1])
                            b = _s32(nodes[base + 2])
                            if 0 <= b < num_nodes:
                                bhdr = _s32(nodes[b * 3])
                                if (bhdr & DAG_SHARED_BIT) != 0:
                                    if _get_node_color(node_color, b) != _BLACK:
                                        if stop == scap:
                                            sbuf = stk.grow(stop)
                                            scap = stk.cap
                                        sbuf[stop] = b << 2
                                        stop += 1
                                else:
                                    btag = bhdr & DAG_TAG_MASK
                                    if btag == DAG_CONST:
                                        dep_g = dag_name_to_group[
                                            _s32(nodes[b * 3 + 1])
                                        ]
                                        if dep_g >= 0:
                                            gc = group_color[dep_g]
                                            if gc != _BLACK:
                                                if gc == _GRAY:
                                                    _raise_cycle(
                                                        dep_g, cur_group_stack,
                                                        group_rep_name,
                                                    )
                                                if stop == scap:
                                                    sbuf = stk.grow(stop)
                                                    scap = stk.cap
                                                sbuf[stop] = (dep_g << 2) | 2
                                                stop += 1
                                    elif btag != DAG_BVAR and btag != DAG_SORT:
                                        if stop == scap:
                                            sbuf = stk.grow(stop)
                                            scap = stk.cap
                                        sbuf[stop] = b << 2
                                        stop += 1
                            if 0 <= a < num_nodes:
                                nid = a
                                continue
                            break
                        if tag == DAG_CONST or tag == DAG_LIT:
                            dep_g = _leaf_dep_group(
                                tag, _s32(nodes[base + 1]),
                                dag_name_to_group, lits, nat_group, string_group,
                            )
                            if dep_g >= 0:
                                gc = group_color[dep_g]
                                if gc == _GRAY:
                                    _raise_cycle(
                                        dep_g, cur_group_stack, group_rep_name,
                                    )
                                if gc != _BLACK:
                                    if stop == scap:
                                        sbuf = stk.grow(stop)
                                        scap = stk.cap
                                    sbuf[stop] = (dep_g << 2) | 2
                                    stop += 1
                            break
                        if tag == DAG_LET:
                            a = _s32(nodes[base + 1])
                            pidx = _s32(nodes[base + 2])
                            v = _s32(let_pairs[pidx << 1])
                            b = _s32(let_pairs[(pidx << 1) + 1])
                            if _child_is_live(b, num_nodes, nodes, node_color):
                                if stop == scap:
                                    sbuf = stk.grow(stop)
                                    scap = stk.cap
                                sbuf[stop] = b << 2
                                stop += 1
                            if _child_is_live(v, num_nodes, nodes, node_color):
                                if stop == scap:
                                    sbuf = stk.grow(stop)
                                    scap = stk.cap
                                sbuf[stop] = v << 2
                                stop += 1
                            if 0 <= a < num_nodes:
                                nid = a
                                continue
                            break
                        if tag == DAG_PROJ:
                            sid = _s32(nodes[base + 1])
                            pidx = _s32(nodes[base + 2])
                            dep_g = dag_name_to_group[_s32(proj_pairs[pidx << 1])]
                            if dep_g >= 0:
                                gc = group_color[dep_g]
                                if gc == _GRAY:
                                    _raise_cycle(
                                        dep_g, cur_group_stack, group_rep_name,
                                    )
                                if gc != _BLACK:
                                    if stop == scap:
                                        sbuf = stk.grow(stop)
                                        scap = stk.cap
                                    sbuf[stop] = (dep_g << 2) | 2
                                    stop += 1
                            if 0 <= sid < num_nodes:
                                nid = sid
                                continue
                            break
                        break

                    # Shared FlatDAG node: full 3-color cycle & memo tracking.
                    nc = _get_node_color(node_color, nid)
                    if nc == _BLACK:
                        break
                    if nc == _GRAY:
                        stk.top = stop
                        _walk_dag_local(
                            [nid], cur_group_stack[-1], dag, num_nodes,
                            node_color, dag_name_to_group, nat_group,
                            string_group, group_color, group_is_block,
                            cur_group_stack, group_rep_name, stk,
                        )
                        sbuf = stk.buf
                        stop = stk.top
                        scap = stk.cap
                        break
                    if tag == DAG_APP or tag == DAG_LAM or tag == DAG_FORALL:
                        a = _s32(nodes[base + 1])
                        b = _s32(nodes[base + 2])
                        a_live = _child_is_live(a, num_nodes, nodes, node_color)
                        b_live = _child_is_live(b, num_nodes, nodes, node_color)
                        if not a_live and not b_live:
                            _set_node_color(node_color, nid, _BLACK)
                        else:
                            _set_node_color(node_color, nid, _GRAY)
                            if stop + 3 > scap:
                                sbuf = stk.grow(stop)
                                scap = stk.cap
                            sbuf[stop] = (nid << 2) | 1  # EXIT node
                            stop += 1
                            if b_live:
                                sbuf[stop] = b << 2
                                stop += 1
                            if a_live:
                                sbuf[stop] = a << 2
                                stop += 1
                    elif tag == DAG_CONST or tag == DAG_LIT:
                        dep_g = _leaf_dep_group(
                            tag, _s32(nodes[base + 1]),
                            dag_name_to_group, lits, nat_group, string_group,
                        )
                        if dep_g < 0 or group_color[dep_g] == _BLACK:
                            _set_node_color(node_color, nid, _BLACK)
                        elif group_color[dep_g] == _GRAY:
                            _raise_cycle(dep_g, cur_group_stack, group_rep_name)
                        else:
                            _set_node_color(node_color, nid, _GRAY)
                            if stop + 2 > scap:
                                sbuf = stk.grow(stop)
                                scap = stk.cap
                            sbuf[stop] = (nid << 2) | 1
                            sbuf[stop + 1] = (dep_g << 2) | 2
                            stop += 2
                    elif tag == DAG_LET:
                        a = _s32(nodes[base + 1])
                        pidx = _s32(nodes[base + 2])
                        v = _s32(let_pairs[pidx << 1])
                        b = _s32(let_pairs[(pidx << 1) + 1])
                        a_live = _child_is_live(a, num_nodes, nodes, node_color)
                        v_live = _child_is_live(v, num_nodes, nodes, node_color)
                        b_live = _child_is_live(b, num_nodes, nodes, node_color)
                        if not a_live and not v_live and not b_live:
                            _set_node_color(node_color, nid, _BLACK)
                        else:
                            _set_node_color(node_color, nid, _GRAY)
                            if stop + 4 > scap:
                                sbuf = stk.grow(stop)
                                scap = stk.cap
                            sbuf[stop] = (nid << 2) | 1
                            stop += 1
                            if b_live:
                                sbuf[stop] = b << 2
                                stop += 1
                            if v_live:
                                sbuf[stop] = v << 2
                                stop += 1
                            if a_live:
                                sbuf[stop] = a << 2
                                stop += 1
                    elif tag == DAG_PROJ:
                        sid = _s32(nodes[base + 1])
                        pidx = _s32(nodes[base + 2])
                        dep_g = dag_name_to_group[_s32(proj_pairs[pidx << 1])]
                        s_live = _child_is_live(sid, num_nodes, nodes, node_color)
                        g_live = dep_g >= 0 and group_color[dep_g] != _BLACK
                        if g_live and group_color[dep_g] == _GRAY:
                            _raise_cycle(dep_g, cur_group_stack, group_rep_name)
                        if not s_live and not g_live:
                            _set_node_color(node_color, nid, _BLACK)
                        else:
                            _set_node_color(node_color, nid, _GRAY)
                            if stop + 3 > scap:
                                sbuf = stk.grow(stop)
                                scap = stk.cap
                            sbuf[stop] = (nid << 2) | 1
                            stop += 1
                            if g_live:
                                sbuf[stop] = (dep_g << 2) | 2
                                stop += 1
                            if s_live:
                                sbuf[stop] = sid << 2
                                stop += 1
                    else:
                        _set_node_color(node_color, nid, _BLACK)
                    break

    stk.top = stop
    return ordered_decls, decl_groups
