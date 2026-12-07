"""
Static declaration analyses used by `rpylean._kernel`, `rpylean._scalar`, and
`rpylean.environment`.

Thin re-export facade over:
- `_prop_mask`: Prop-argument bitmasks (`init_prop_mask`, `_PROP_MASK_DONE`, `_PROP_MASK_PLANS`)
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
from rpylean._env._prop_mask import (  # noqa: F401
    _PROP_MASK_DONE,
    _PROP_MASK_PLANS,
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
