"""
Architectural invariants for `rpylean`'s package hierarchy:
- Zero circular module imports across `rpylean/`.
- Strict layer dependency rules between private packages and public facades.
- Private package `__init__.py` files stay free of eager imports.
"""

import ast
import os

_RPYLEAN_ROOT = os.path.join(os.path.dirname(os.path.dirname(__file__)), "rpylean")

_PRIVATE_PACKAGES = (
    "_rlib",
    "_objects",
    "_display",
    "_env",
    "_kernel",
    "_scalar",
    "_parser",
    "_runner",
)


def _iter_modules():
    """Yield ``(module_name, abs_path)`` for every ``.py`` file under ``rpylean/``."""
    out = []
    for root, dirs, files in os.walk(_RPYLEAN_ROOT):
        dirs[:] = sorted(d for d in dirs if d != "__pycache__")
        for fname in sorted(files):
            if not fname.endswith(".py"):
                continue
            path = os.path.join(root, fname)
            rel = os.path.relpath(path, _RPYLEAN_ROOT)
            parts = rel[:-3].split(os.sep)
            if parts[-1] == "__init__":
                mod = "rpylean" if len(parts) == 1 else "rpylean." + ".".join(parts[:-1])
            else:
                mod = "rpylean." + ".".join(parts)
            out.append((mod, path))
    return out


def _rpylean_imports(path, top_level_only=False):
    """Return the set of ``rpylean.*`` module/package targets imported by ``path``."""
    with open(path, "r") as fp:
        tree = ast.parse(fp.read(), path)
    nodes = tree.body if top_level_only else ast.walk(tree)
    imports = set()
    for node in nodes:
        if isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name == "rpylean" or alias.name.startswith("rpylean."):
                    imports.add(alias.name)
        elif isinstance(node, ast.ImportFrom) and node.module:
            mod = node.module
            if mod == "rpylean":
                for alias in node.names:
                    imports.add("rpylean." + alias.name)
            elif mod.startswith("rpylean."):
                # Resolve `from rpylean.pkg import submod` to `rpylean.pkg.submod`
                # rather than creating a spurious edge back to `rpylean.pkg`.
                added_all_as_submods = True
                for alias in node.names:
                    cand = mod + "." + alias.name
                    parts = cand.split(".")[1:]
                    rel_py = os.path.join(_RPYLEAN_ROOT, *parts) + ".py"
                    rel_pkg = os.path.join(_RPYLEAN_ROOT, *(parts + ["__init__.py"]))
                    if os.path.isfile(rel_py) or os.path.isfile(rel_pkg):
                        imports.add(cand)
                    else:
                        added_all_as_submods = False
                if not added_all_as_submods:
                    imports.add(mod)
    return imports


def _layer_of(mod_name):
    """First path component under ``rpylean.`` (e.g. ``_kernel``, ``objects``)."""
    parts = mod_name.split(".")
    return parts[1] if len(parts) > 1 else ""


def test_private_package_inits_have_no_eager_rpylean_imports():
    for pkg in _PRIVATE_PACKAGES:
        init_path = os.path.join(_RPYLEAN_ROOT, pkg, "__init__.py")
        assert os.path.isfile(init_path), "missing %s" % init_path
        eager = _rpylean_imports(init_path, top_level_only=True)
        assert not eager, (
            "rpylean/%s/__init__.py must stay free of eager rpylean imports, got %s"
            % (pkg, sorted(eager))
        )


def test_no_circular_module_imports():
    modules = dict(_iter_modules())
    graph = {}
    for mod, path in modules.items():
        deps = set()
        for imp in _rpylean_imports(path, top_level_only=True):
            if imp in modules and imp != mod:
                deps.add(imp)
        graph[mod] = deps

    # Standard 3-color DFS cycle check.
    WHITE, GRAY, BLACK = 0, 1, 2
    color = {m: WHITE for m in graph}
    stack = []

    def dfs(u):
        color[u] = GRAY
        stack.append(u)
        for v in sorted(graph[u]):
            if color[v] == GRAY:
                cycle = stack[stack.index(v):] + [v]
                raise AssertionError("circular import: %s" % " -> ".join(cycle))
            if color[v] == WHITE:
                dfs(v)
        stack.pop()
        color[u] = BLACK

    for mod in sorted(graph):
        if color[mod] == WHITE:
            dfs(mod)


def test_no_circular_layer_imports():
    """The top-level package/module layer graph must itself be a strict DAG."""
    graph = {}
    for mod, path in _iter_modules():
        layer = _layer_of(mod)
        if not layer:
            continue
        deps = graph.setdefault(layer, set())
        for imp in _rpylean_imports(path):
            imp_layer = _layer_of(imp)
            if imp_layer and imp_layer != layer:
                deps.add(imp_layer)

    WHITE, GRAY, BLACK = 0, 1, 2
    color = {k: WHITE for k in graph}
    stack = []

    def dfs(u):
        color[u] = GRAY
        stack.append(u)
        for v in sorted(graph.get(u, ())):
            if color.get(v, BLACK) == GRAY:
                cycle = stack[stack.index(v):] + [v]
                raise AssertionError("circular layer dependency: %s" % " -> ".join(cycle))
            if color.get(v, BLACK) == WHITE:
                dfs(v)
        stack.pop()
        color[u] = BLACK

    for layer in sorted(graph):
        if color[layer] == WHITE:
            dfs(layer)


def test_layer_boundaries():
    allowed_deps = {
        "_rlib": {"_rlib"},
        "_objects": {"_rlib", "_objects"},
        "objects": {"_objects"},
        "_display": {"_rlib", "_display", "objects"},
        "display": {"_display"},
        "exceptions": {"display", "objects"},
        "_env": {"_rlib", "_env", "_objects", "objects", "exceptions"},
        "_scalar": {"_rlib", "_scalar", "_env", "_objects", "objects"},
        "_kernel": {"_rlib", "_kernel", "_env", "_scalar", "_objects", "objects", "exceptions"},
        "kernel": {"_kernel"},
        "_parser": {"_rlib", "_parser", "_objects", "objects", "exceptions"},
        "ffi": {"_rlib", "ffi", "_objects", "objects"},
        "exporter": {"_rlib", "_objects", "objects", "__version__"},
        "environment": {
            "_rlib", "display", "_env", "_scalar", "_objects", "objects",
            "exceptions", "exporter", "kernel",
        },
        "parser": {"_rlib", "_parser", "_objects", "objects", "exceptions", "environment"},
        "repl": {"_rlib", "display", "objects", "exceptions", "environment"},
        "_runner": {
            "_rlib", "display", "_runner", "objects", "exceptions",
            "environment", "exporter", "ffi", "kernel",
        },
        "_cli_ffi": {
            "_rlib", "_runner", "objects", "exporter", "ffi",
        },
        "cli": {
            "_rlib", "display", "_runner", "objects", "exceptions",
            "parser", "repl", "_cli_ffi", "__version__",
        },
    }

    for mod, path in _iter_modules():
        layer = _layer_of(mod)
        deps = {_layer_of(imp) for imp in _rpylean_imports(path)}
        deps.discard("")
        if layer in allowed_deps:
            bad = deps - allowed_deps[layer]
            assert not bad, "%s imports disallowed layer(s): %s" % (mod, sorted(bad))


def test_objects_public_surface():
    """`rpylean/objects.py` must only re-export public symbols from `rpylean._objects.*`."""
    with open(os.path.join(_RPYLEAN_ROOT, "objects.py")) as fp:
        tree = ast.parse(fp.read())
    body = tree.body
    if (body and isinstance(body[0], ast.Expr)
            and isinstance(body[0].value, ast.Str)):
        body = body[1:]
    private = []
    for node in body:
        assert isinstance(node, ast.ImportFrom), (
            "rpylean/objects.py must only contain re-export imports, found %s"
            % type(node).__name__
        )
        assert node.module and node.module.startswith("rpylean._objects."), (
            "rpylean/objects.py imports outside rpylean._objects: %s" % node.module
        )
        for alias in node.names:
            exported = alias.asname or alias.name
            if exported.startswith("_"):
                private.append(exported)
    assert not private, "rpylean/objects.py exposes private symbols: %s" % sorted(private)
