"""
Internal environment-level declaration resolution, static persistent-AST
analyses, and inductive/recursor validation package (behind `rpylean.environment`).

Acyclic layering: `_lookup` -> `_ctor_body` -> (`_prop_mask`, `_recursor`) -> `_analyses`; `_lookup` -> `_recursor_gen` -> `_inductive_block` -> `_inductive`.
Kept free of eager imports and free of any import dependency on `rpylean._kernel`
(`_inductive` consumes a `KernelChecker` strictly through its `*_expr` boundary).
"""
