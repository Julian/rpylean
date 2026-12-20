"""
Static declaration analyses used by `rpylean._kernel`, `rpylean._scalar`, and
`rpylean.environment`.

Thin re-export facade over:
- `_proj_rule`: `simple_proj` and static `_ProjFieldRule` projection-chain rules
- `_prop_mask`: Prop-argument bitmasks (`init_prop_mask`, `_PROP_MASK_DONE`, `PropMaskStore`)
- `_ctor_body`: Bound-variable bitmasks and `_CtorBody` (`init_ctor_body`, `pack_proj_chain_key`)
- `_recursor`: `simple_minor`, `_CasesBody` (`init_cases_body`), `major_induct_name`, `major_induct_decl`, `init_proj_cache`
"""

from rpylean._env._ctor_body import (  # noqa: F401
    init_ctor_body,
    pack_proj_chain_key,
)
from rpylean._env._lookup import find_decl
from rpylean._env._proj_rule import (  # noqa: F401
    simple_proj,
    simple_proj_dag,
)
from rpylean._env._prop_mask import (  # noqa: F401
    _PROP_MASK_DONE,
    PropMaskStore,
    _pm_decl_ret_sort,
    init_prop_mask,
)
from rpylean._env._recursor import (  # noqa: F401
    init_cases_body,
    init_proj_cache,
    major_induct_decl,
    major_induct_name,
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
            if k._major_induct_name is None and dag is not None and decl.type_id >= 0:
                major_induct_name(k, decl, dag)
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
            if k.has_projections and k._proj_ctor is None and len(k.ctor_names) == 1:
                ctor_decl = find_decl(declarations, k.ctor_names[0])
                if ctor_decl is not None:
                    init_proj_cache(k, ctor_decl, dag)
