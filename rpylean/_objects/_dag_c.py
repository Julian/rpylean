"""
C-accelerated bulk propagation kernel for :class:`rpylean._objects._dag.FlatDAG`.
"""

from __future__ import absolute_import

from rpython.rtyper.lltypesystem import lltype, rffi
from rpython.translator.tool.cbuild import ExternalCompilationInfo

_propagate_dag_eci = ExternalCompilationInfo(
    includes=["stdint.h", "stddef.h"],
    post_include_bits=[
        (
            "RPY_EXTERN intptr_t rpylean_propagate_dag_run("
            "uint32_t *nodes, uint8_t *rc_data, intptr_t rc_len, "
            "const uint8_t *level_lp, intptr_t levels_len, "
            "const uint8_t *name_ok, intptr_t name_ok_len, "
            "intptr_t start, intptr_t limit);"
        ),
    ],
    separate_module_sources=["""
#include <stdint.h>
#include <stddef.h>

/* Tag constants must match rpylean._objects._dag:
 * 0=DEAD, 1=BVAR, 2=SORT, 3=CONST, 4=APP, 5=LAM, 6=FORALL.
 * Header bits: 0..3=tag, 4=LP(16), 5=SHARED(32), 6..7=sub, 8..31=lbr.
 *
 * In-place 1-byte child metadata encoding stored into rc_data[i] once node i
 * is finalized (12x smaller random-access working set than 12-byte nodes[]):
 *   0          : DAG_DEAD (slow path checks nodes[a*3] for out-of-order defs)
 *   bit 7      : DAG_LP_BIT
 *   bits 0..6  : 1..126 => exact lbr = val - 1; 127 => overflow (read nodes[])
 *
 * Returns:
 *   limit + 1 : range [start .. limit] fully finalized
 *   i         : DAG_CONST at i needs name materialization/validation
 *               (rc_data[i] is left untouched so resume reads original rc)
 *   -1        : OutOfOrderDAG
 *   -2 - i    : DAG_DEAD node at i has non-zero rc_data[i] (out-of-order
 *               definition; caller disables in-place rc_data reuse and
 *               finishes [i .. limit] in RPython)
 */
RPY_EXTERN intptr_t rpylean_propagate_dag_run(
    uint32_t *nodes,
    uint8_t *rc_data, intptr_t rc_len,
    const uint8_t *level_lp, intptr_t levels_len,
    const uint8_t *name_ok, intptr_t name_ok_len,
    intptr_t start, intptr_t limit
) {
    intptr_t i = start;
    intptr_t fast_end = limit < rc_len ? limit : (rc_len - 1);
    uint32_t *cur = nodes + (size_t)start * 3;
    for (; i <= fast_end; i++, cur += 3) {
        uint32_t w0 = cur[0];
        uint32_t tag = w0 & 0xFu;
        if (tag == 0u) {
            if (__builtin_expect(rc_data[i] != 0u, 0)) {
                return -2 - i;
            }
            continue;
        }
        uint32_t sbit = (rc_data[i] != 1u) ? 32u : 0u;
        if (tag == 4u) {
            uint32_t a = cur[1];
            uint32_t b = cur[2];
            if ((uint64_t)a >= (uint64_t)i || (uint64_t)b >= (uint64_t)i) {
                return -1;
            }
            uint8_t ma = rc_data[a];
            uint8_t mb = rc_data[b];
            uint32_t ma7 = ma & 0x7Fu;
            uint32_t mb7 = mb & 0x7Fu;
            if (__builtin_expect(ma != 0u && mb != 0u && ma7 < 127u && mb7 < 127u, 1)) {
                uint32_t m7 = ma7 >= mb7 ? ma7 : mb7;
                uint32_t lp8 = (ma | mb) & 0x80u;
                rc_data[i] = (uint8_t)(lp8 | m7);
                cur[0] = 4u | (lp8 >> 3) | sbit | ((m7 - 1u) << 8);
            } else {
                uint32_t ha = nodes[(size_t)a * 3];
                uint32_t hb = nodes[(size_t)b * 3];
                if ((ha & 0xFu) == 0u || (hb & 0xFu) == 0u) {
                    return -1;
                }
                uint32_t lbr_a = ha >> 8;
                uint32_t lbr_b = hb >> 8;
                uint32_t lbr = lbr_a >= lbr_b ? lbr_a : lbr_b;
                uint32_t lp = (ha | hb) & 16u;
                rc_data[i] = (uint8_t)((lp << 3) | (lbr < 126u ? (lbr + 1u) : 127u));
                cur[0] = 4u | lp | sbit | (lbr << 8);
            }
        } else if (tag == 5u || tag == 6u) {
            uint32_t a = cur[1];
            uint32_t b = cur[2];
            if ((uint64_t)a >= (uint64_t)i || (uint64_t)b >= (uint64_t)i) {
                return -1;
            }
            uint8_t ma = rc_data[a];
            uint8_t mb = rc_data[b];
            uint32_t ma7 = ma & 0x7Fu;
            uint32_t mb7 = mb & 0x7Fu;
            if (__builtin_expect(ma != 0u && mb != 0u && ma7 < 127u && mb7 < 127u, 1)) {
                uint32_t lb1 = mb7 > 1u ? (mb7 - 1u) : 1u;
                uint32_t m7 = ma7 >= lb1 ? ma7 : lb1;
                uint32_t lp8 = (ma | mb) & 0x80u;
                rc_data[i] = (uint8_t)(lp8 | m7);
                cur[0] = (w0 & 0xCFu) | (lp8 >> 3) | sbit | ((m7 - 1u) << 8);
            } else {
                uint32_t ha = nodes[(size_t)a * 3];
                uint32_t hb = nodes[(size_t)b * 3];
                if ((ha & 0xFu) == 0u || (hb & 0xFu) == 0u) {
                    return -1;
                }
                int32_t lbr_a = (int32_t)(ha >> 8);
                int32_t lbr_b = (int32_t)(hb >> 8) - 1;
                uint32_t lbr = (uint32_t)(lbr_a >= lbr_b ? lbr_a : lbr_b);
                uint32_t lp = (ha | hb) & 16u;
                rc_data[i] = (uint8_t)((lp << 3) | (lbr < 126u ? (lbr + 1u) : 127u));
                cur[0] = (w0 & 0xCFu) | lp | sbit | (lbr << 8);
            }
        } else if (tag == 3u) {
            uint32_t sub = (w0 >> 6) & 3u;
            if (sub <= 1u) {
                uint32_t nidx = cur[1];
                if (nidx != 0u) {
                    if ((uint64_t)nidx >= (uint64_t)name_ok_len || name_ok[nidx] == 0u) {
                        return i;
                    }
                }
                if (sub == 0u) {
                    rc_data[i] = 1u;
                    cur[0] = 3u | sbit;
                } else {
                    uint32_t l0 = cur[2];
                    if ((uint64_t)l0 >= (uint64_t)levels_len) {
                        return -1;
                    }
                    uint32_t lp = level_lp[l0] ? 16u : 0u;
                    rc_data[i] = (uint8_t)((lp << 3) | 1u);
                    cur[0] = 3u | 64u | lp | sbit;
                }
            } else {
                rc_data[i] = (uint8_t)(((w0 & 16u) << 3) | 1u);
            }
        } else if (tag == 1u) {
            uint32_t bid = cur[1];
            uint32_t lbr = (bid >= 0xFFFFFFu) ? 0xFFFFFFu : (bid + 1u);
            rc_data[i] = (uint8_t)(lbr < 126u ? (lbr + 1u) : 127u);
            cur[0] = 1u | sbit | (lbr << 8);
        } else if (tag == 2u) {
            uint32_t lidx = cur[1];
            if ((uint64_t)lidx >= (uint64_t)levels_len) {
                return -1;
            }
            uint32_t lp = level_lp[lidx] ? 16u : 0u;
            rc_data[i] = (uint8_t)((lp << 3) | 1u);
            cur[0] = 2u | lp | sbit;
        } else {
            uint32_t lbr = w0 >> 8;
            rc_data[i] = (uint8_t)(((w0 & 16u) << 3) | (lbr < 126u ? (lbr + 1u) : 127u));
        }
    }
    for (; i <= limit; i++, cur += 3) {
        uint32_t w0 = cur[0];
        uint32_t tag = w0 & 0xFu;
        if (tag == 0u) {
            continue;
        }
        if (tag == 4u) {
            uint32_t a = cur[1];
            uint32_t b = cur[2];
            if ((uint64_t)a >= (uint64_t)i || (uint64_t)b >= (uint64_t)i) {
                return -1;
            }
            uint32_t ha = nodes[(size_t)a * 3];
            uint32_t hb = nodes[(size_t)b * 3];
            if ((ha & 0xFu) == 0u || (hb & 0xFu) == 0u) {
                return -1;
            }
            uint32_t lbr_a = ha >> 8;
            uint32_t lbr_b = hb >> 8;
            uint32_t lbr = lbr_a >= lbr_b ? lbr_a : lbr_b;
            uint32_t lp = (ha | hb) & 16u;
            cur[0] = 4u | lp | (lbr << 8);
        } else if (tag == 5u || tag == 6u) {
            uint32_t a = cur[1];
            uint32_t b = cur[2];
            if ((uint64_t)a >= (uint64_t)i || (uint64_t)b >= (uint64_t)i) {
                return -1;
            }
            uint32_t ha = nodes[(size_t)a * 3];
            uint32_t hb = nodes[(size_t)b * 3];
            if ((ha & 0xFu) == 0u || (hb & 0xFu) == 0u) {
                return -1;
            }
            int32_t lbr_a = (int32_t)(ha >> 8);
            int32_t lbr_b = (int32_t)(hb >> 8) - 1;
            uint32_t lbr = (uint32_t)(lbr_a >= lbr_b ? lbr_a : lbr_b);
            uint32_t lp = (ha | hb) & 16u;
            cur[0] = (w0 & 0xCFu) | lp | (lbr << 8);
        } else if (tag == 3u) {
            uint32_t sub = (w0 >> 6) & 3u;
            if (sub <= 1u) {
                uint32_t nidx = cur[1];
                if (nidx != 0u) {
                    if ((uint64_t)nidx >= (uint64_t)name_ok_len || name_ok[nidx] == 0u) {
                        return i;
                    }
                }
                if (sub == 0u) {
                    cur[0] = 3u;
                } else {
                    uint32_t l0 = cur[2];
                    if ((uint64_t)l0 >= (uint64_t)levels_len) {
                        return -1;
                    }
                    uint32_t lp = level_lp[l0] ? 16u : 0u;
                    cur[0] = 3u | 64u | lp;
                }
            }
        } else if (tag == 1u) {
            uint32_t bid = cur[1];
            uint32_t lbr = (bid >= 0xFFFFFFu) ? 0xFFFFFFu : (bid + 1u);
            cur[0] = 1u | (lbr << 8);
        } else if (tag == 2u) {
            uint32_t lidx = cur[1];
            if ((uint64_t)lidx >= (uint64_t)levels_len) {
                return -1;
            }
            uint32_t lp = level_lp[lidx] ? 16u : 0u;
            cur[0] = 2u | lp;
        }
    }
    return limit + 1;
}
"""],
)

_c_propagate_dag_run = rffi.llexternal(
    "rpylean_propagate_dag_run",
    [
        rffi.UINTP, rffi.UCHARP, lltype.Signed,
        rffi.UCHARP, lltype.Signed,
        rffi.UCHARP, lltype.Signed,
        lltype.Signed, lltype.Signed,
    ],
    lltype.Signed,
    compilation_info=_propagate_dag_eci,
    _nowrapper=True,
    releasegil=False,
)


def propagate_dag_run(
    nodes, rc_data, rc_len, level_lp, levels_len, name_ok, name_ok_len,
    start, limit,
):
    """C-accelerated bulk propagation loop for :meth:`FlatDAG.propagate_up_to`.

    Returns:
      - ``limit + 1`` when ``[start .. limit]`` is fully finalized;
      - ``i`` (``0 <= i <= limit``) when a ``DAG_CONST`` node at ``i`` needs
        name materialization/validation;
      - ``-1`` on an out-of-order or missing child/level reference;
      - ``-2 - i`` (``< -1``) when a ``DAG_DEAD`` node at ``i`` has non-zero
        ``rc_data[i]``, signaling the caller to disable in-place ``rc_data``
        reuse and finish ``[i .. limit]`` in RPython.
    """
    return _c_propagate_dag_run(
        rffi.cast(rffi.UINTP, nodes),
        rffi.cast(rffi.UCHARP, rc_data), rc_len,
        rffi.cast(rffi.UCHARP, level_lp), levels_len,
        rffi.cast(rffi.UCHARP, name_ok), name_ok_len,
        start, limit,
    )
