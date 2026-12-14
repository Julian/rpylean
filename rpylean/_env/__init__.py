"""
Internal environment-level declaration lookup (`DeclStore`), and static
FlatDAG declaration analyses (behind `rpylean.environment`).

Acyclic layering: `_lookup` -> `_proj_rule` -> (`_ctor_body`, `_prop_mask`, `_recursor`) -> `_analyses`.
Kept free of eager imports and free of any import dependency on `rpylean._kernel`.
"""
