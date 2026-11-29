"""
CLI streaming and fork-parallel batch declaration runner package.

Acyclic layering: `_parallel` -> `_batch`.
Kept free of eager imports so `_parallel` can be imported without pulling in
`environment`, `kernel`, or `parser`.
"""
