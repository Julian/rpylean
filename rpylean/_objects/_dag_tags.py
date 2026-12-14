"""
Tag and header bit-field constants for :class:`rpylean._objects._dag.FlatDAG`.

Kept as a zero-dependency leaf module so ``_dag.py`` and its mixin modules
(``_dag_prop.py``, ``_dag_expr.py``) can share compile-time integer constants
without circular imports.
"""

DAG_DEAD = 0
DAG_BVAR = 1
DAG_SORT = 2
DAG_CONST = 3
DAG_APP = 4
DAG_LAM = 5
DAG_FORALL = 6
DAG_LET = 7
DAG_PROJ = 8
DAG_LIT = 9
DAG_FVAR = 10

DAG_TAG_MASK = 0xF
DAG_LP_BIT = 1 << 4
DAG_SHARED_BIT = 1 << 5
DAG_SUB_SHIFT = 6
DAG_SUB_MASK = 3
DAG_LBR_SHIFT = 8
DAG_LBR_MAX = 0xFFFFFF
