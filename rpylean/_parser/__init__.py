"""
Internal implementation package for `rpylean.parser`.

Acyclic layering:
  - NDJSON: `_refcount` -> `_swar_ops` -> `_compact` -> `_swar_dag` -> `_swar`
    -> `_stream` -> `_parallel`, with general decoders in `_general` and `_prescan`.
  - Binary `.ltar` / topological ordering: `_ltar`, `_topo`.
Kept free of eager imports; public callers should import from `rpylean.parser`.
"""
