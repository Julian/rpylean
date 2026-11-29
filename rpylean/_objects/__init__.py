"""
Internal implementation package for `rpylean.objects`.

Acyclic layering: `_names` -> `_levels` -> `_exprs` -> `_decls`.
Kept free of eager imports; public callers should import from `rpylean.objects`.
"""
