"""
Internal implementation package for `rpylean.parser`.

Acyclic layering:
  - NDJSON: `_refcount` -> `_swar_ops` -> `_compact` -> `_swar_dag` -> `_swar`
    -> `_stream` -> `_parallel`, with general decoders in `_inductive`, `_general`,
    and `_prescan`.
  - Binary `.ltar` / `.lgz` / topological ordering: `_ltar`, `_lgz*`, `_topo`.
Kept free of eager imports; public callers should import from `rpylean.parser`.
"""
