"""
Internal implementation package for `rpylean.parser`.

Acyclic layering: `_refcount` -> `_swar` -> `_prescan`.
Kept free of eager imports; public callers should import from `rpylean.parser`.
"""
