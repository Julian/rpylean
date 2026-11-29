"""
Optional meta-traced call-by-need scalar VM (`ScalarVM`) for closed Nat/Bool
evaluation (Layer 4).

Acyclic layering: `_code` -> `_vm`.
Kept free of eager imports so `_code` can be imported without initializing
`_vm`'s `JitDriver`.
"""
