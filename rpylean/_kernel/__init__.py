"""
Internal kernel implementation package for `rpylean.kernel`.

Kept intentionally free of eager submodule imports so lower-layer modules
(`rpylean._kernel._ll`) can be imported by
`rpylean._scalar._code` without pulling in `KernelChecker` or creating an
import cycle with `rpylean._scalar._vm`.
"""
