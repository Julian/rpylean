"""
Internal kernel implementation package for `rpylean.kernel`.

Kept intentionally free of eager submodule imports so lower-layer modules
(`rpylean._kernel._ll`, `rpylean._kernel._arena`) can be imported by
`rpylean._scalar_code` without pulling in `KernelChecker` or creating an
import cycle with `rpylean._scalar_vm`.
"""
