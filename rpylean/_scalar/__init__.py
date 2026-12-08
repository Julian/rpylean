"""
Optional meta-traced call-by-need scalar VM (`ScalarVM`) for closed Nat/Bool
evaluation (Layer 4).

Acyclic layering: `_nodes` -> `_code` -> `_vm`.
Kept free of eager imports so `_nodes` and `_code` can be imported without
initializing `_vm`'s `JitDriver`.
"""
