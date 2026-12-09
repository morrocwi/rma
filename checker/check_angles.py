# SPDX-FileCopyrightText: 2026 Yaoharee Lahtee
# SPDX-License-Identifier: MIT
"""Independent checker for angle-per-tick records (kind "angle").

Imports nothing from `rma`, and no numerical library. Usage:
  python checker/check_angles.py FILE.json      FILE is {"records": [...]}.
A record states c = p/q (|c| <= 1), the depths N (counting route) and K
(analytic route), the two brackets of theta/(2 pi) in turns and their
intersection. Everything is recomputed from (c, N, K) with this file's own
code: the counting route by the integer recurrence v_{n+1} = 2p v_n - q^2
v_{n-1}; the analytic route by the arctan continued fraction in t^2 and a
bracket of pi from its own continued fraction. Stored values are never
trusted, and every length and type is checked before any comparison.
"""

import json
import re
import sys
from fractions import Fraction as Q

EXACT = {Q(1): Q(0), Q(1, 2): Q(1, 6), Q(0): Q(1, 4), Q(-1, 2): Q(1, 3), Q(-1): Q(1, 2)}


class Bad(Exception):
    pass


def q(s):
    if type(s) is not str or not re.fullmatch(r"-?\d+(/[1-9]\d*)?", s):
        raise Bad(f"not an exact rational string: {s!r}")
    return Q(s)


def isq(n):
    lo, hi = 0, 1 << (n.bit_length() // 2 + 1)
    while lo < hi:  # largest r with r*r <= n
        mid = (lo + hi + 1) // 2
        if mid * mid <= n:
            lo = mid
        else:
            hi = mid - 1
    return lo


def cf_bracket(a, b):
    """[min, max] of the last two convergents of a_0 + b_1/(a_1 + b_2/(...))."""
    K = len(b)
    if len(a) != K + 1 or K < 1:
        raise Bad("shape: need len(a) == len(b) + 1 and K >= 1")
    if any(x <= 0 for x in a[1:]) or any(x <= 0 for x in b):
        raise Bad("positivity hypothesis fails")
    p, qq = [Q(a[0]), Q(a[1]) * a[0] + b[0]], [Q(1), Q(a[1])]
    for k in range(2, K + 1):
        p.append(a[k] * p[-1] + b[k - 1] * p[-2])
        qq.append(a[k] * qq[-1] + b[k - 1] * qq[-2])
    x, y = p[K - 1] / qq[K - 1], p[K] / qq[K]
    return min(x, y), max(x, y)


def counting(c, N):
    """Sign changes s of v_0..v_N; theta/(2 pi) in [s/(2(N+1)), (s+1)/(2(N+1))]."""
    p, den = c.numerator, c.denominator
    prev, cur = 1, 2 * p
    if cur == 0:
        raise Bad("v_1 = 0 outside the exact cases")
    s = int(cur < 0)
    for _ in range(2, N + 1):
        prev, cur = cur, 2 * p * cur - den * den * prev
        if cur == 0:
            raise Bad("a zero term outside the exact cases")
        s += int((cur < 0) != (prev < 0))
    return Q(s, 2 * (N + 1)), Q(s + 1, 2 * (N + 1))


def analytic(c, K):
    t2 = (1 - c) / (1 + c)
    a = [0] + [2 * k - 1 for k in range(1, K + 1)]
    b = [Q(1)] + [(k - 1) ** 2 * t2 for k in range(2, K + 1)]
    g_lo, g_hi = cf_bracket(a, b)
    pa = [0] + list(range(1, 2 * K, 2))
    pb = [4] + [(k - 1) ** 2 for k in range(2, K + 1)]
    p_lo, p_hi = cf_bracket(pa, pb)
    lo2, hi2 = t2 * g_lo * g_lo / (p_hi * p_hi), t2 * g_hi * g_hi / (p_lo * p_lo)
    bits = 4 * K + 64
    x, top = lo2 * 4**bits, hi2 * 4**bits
    n_lo = x.numerator // x.denominator
    n_top = -((-top.numerator) // top.denominator)
    return Q(isq(n_lo), 2**bits), Q(isq(n_top) + 1, 2**bits)


def expect(c, N, K):
    if c in EXACT:
        t = EXACT[c]
        return (t, t), (t, t)
    return counting(c, N), analytic(c, K)


def box(rec, key, want):
    r = rec.get(key)
    if not isinstance(r, dict) or set(r) != {"lo", "hi", "width"}:
        raise Bad(f"{key}: need exactly lo, hi, width")
    lo, hi, w = q(r["lo"]), q(r["hi"]), q(r["width"])
    if w != hi - lo:
        raise Bad(f"{key}: width != hi - lo")
    if (lo, hi) != want:
        raise Bad(f"{key}: bracket does not match recomputation")


def check_record(r):
    if not isinstance(r, dict) or r.get("kind") != "angle":
        raise Bad("kind must be 'angle'")
    if set(r) != {"kind", "label", "c", "N", "K", "counting", "analytic", "intersection"}:
        raise Bad("record keys: need exactly kind, label, c, N, K, counting, analytic, intersection")
    if r.get("label") != "finite_diagnostic":
        raise Bad("label must be finite_diagnostic")
    c = q(r.get("c"))
    if not -1 <= c <= 1:
        raise Bad("|c| must be at most 1")
    N, K = r.get("N"), r.get("K")
    for v in (N, K):
        if type(v) is not int or v < 1:
            raise Bad("N and K must be ints >= 1")
    cnt, ana = expect(c, N, K)
    box(r, "counting", cnt)
    box(r, "analytic", ana)
    lo, hi = max(cnt[0], ana[0]), min(cnt[1], ana[1])
    if lo > hi:
        raise Bad("the two routes do not intersect")
    box(r, "intersection", (lo, hi))


def check_doc(doc):
    recs = doc.get("records") if isinstance(doc, dict) else None
    if not isinstance(recs, list) or not recs:
        raise Bad("records missing")
    for r in recs:
        check_record(r)
    return len(recs)


def main(argv):
    with open(argv[1], encoding="utf-8") as f:
        doc = json.load(f)
    try:
        print(f"OK: {check_doc(doc)} angle records re-checked")
    except (Bad, KeyError, TypeError, ValueError, ZeroDivisionError) as e:
        print(f"REJECT: {e}")
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
