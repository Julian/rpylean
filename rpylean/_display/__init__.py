"""
Internal formatting, pretty-printing, streaming printer, and tracer package.

Acyclic layering: `_tokens` -> `_format` -> `_pretty` -> (`_printers`, `_tracer`).
"""
