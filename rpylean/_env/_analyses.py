"""
Static declaration analyses used by `rpylean._kernel`, `rpylean._scalar`, and
`rpylean.environment`.

Thin re-export facade over:
- `_prop_mask`: Prop-argument bitmasks (`init_prop_mask`, `_PROP_MASK_DONE`, `PropMaskStore`)
- `_ctor_body`: Bound-variable bitmasks, `simple_proj`, and `_CtorBody` (`init_ctor_body`, `pack_proj_chain_key`)
- `_recursor`: `simple_minor`, `_CasesBody` (`init_cases_body`), `major_induct_name_dag`, `init_proj_cache`
"""

from rpylean._env._ctor_body import (  # noqa: F401
    _CtorBody,
    _NO_CTOR_BODY,
    _PeelResult,
    _ProjFieldRule,
    _dag_has_bvar_lt,
    init_ctor_body,
    pack_proj_chain_key,
    simple_proj,
)
from rpylean._env._lookup import DeclStore, find_decl  # noqa: F401
from rpylean._env._prop_mask import (  # noqa: F401
    PropMaskStore,
    _PROP_MASK_DONE,
    _pm_decl_ret_sort,
    init_prop_mask,
)
from rpylean._env._recursor import (  # noqa: F401
    _CasesBody,
    _NO_CASES_BODY,
    init_cases_body,
    init_proj_cache,
    major_induct_name_dag,
    simple_minor,
)
from rpylean.objects import Inductive, Opaque, Recursor, Theorem


def prewarm_decl_batch(batch, store):
    """Pre-populate static per-declaration caches (`_prop_mask`, recursor
    rule maps + `simple_minor`, structure projection caches) in the parent
    before ``fork()`` so worker children share them read-only over COW."""
    declarations = store.declarations
    dag = store.dag
    for decl in batch:
        k = decl.kind
        if isinstance(k, Theorem) or isinstance(k, Opaque):
            continue
        if decl._prop_mask == 0:
            init_prop_mask(decl, store)
        if isinstance(k, Recursor):
            if k._rules_by_ctor is None and k.rules:
                k.rule_for_ctor(k.rules[0].ctor_name)
            for rule in k.rules:
                if rule._simple_minor == -2:
                    simple_minor(
                        rule, decl,
                        k.num_params, k.num_motives,
                        k.num_minors, k.num_indices,
                        dag,
                    )
        elif isinstance(k, Inductive):
            if k._proj_ctor is None and len(k.ctor_names) == 1:
                ctor_decl = find_decl(declarations, k.ctor_names[0])
                if ctor_decl is not None:
                    init_proj_cache(k, decl, ctor_decl, dag)
