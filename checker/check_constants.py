# SPDX-FileCopyrightText: 2026 Yaoharee Lahtee
# SPDX-License-Identifier: MIT
"""Independent checker for constants certificates (kind "constant").

Imports nothing from `rma`, and no numerical library. Usage:
  python checker/check_constants.py FILE.json      FILE is {"records": [...]}.
It recomputes every bracket from (name, route, K) with its own code, never from
the stored lo/hi: continued-fraction families are regenerated and evaluated by
the three-term recurrence and, separately, backwards; the determinant relation
p_K q_{K-1} - p_{K-1} q_K = (-1)^(K+1) b_1..b_K is checked; series routes use
their own implementation of the tail bounds. Lengths are checked before any
comparison. Identities that tie a route to a named constant are RELAYED links.
"""

import json
import re
import sys
from fractions import Fraction as Q

ROUTES = {
    "pi": ("cf-arctan1", "machin"),
    "e": ("cf-euler", "series-inv-factorial"),
    "ln2": ("cf-euler", "series-ln2"),
    "zeta3": ("cf-apery-transformed", "series-apery-alternating"),
    "catalan": ("series-fast", "series-alternating", "cf-euler-transform-slow"),
    "zeta2": ("series-central-binomial", "machin-pi-squared", "cf-euler-transform-slow"),
    "sqrt2": ("cf-pell", "quadratic-dyadic"),
    "phi": ("cf-fibonacci", "quadratic-dyadic"),
}


class Bad(Exception):
    pass


def q(s):
    if type(s) is not str or not re.fullmatch(r"-?\d+(/[1-9]\d*)?", s):
        raise Bad(f"not an exact rational string: {s!r}")
    return Q(s)


def fact(n):
    r = 1
    for i in range(2, n + 1):
        r *= i
    return r


def binom(n, k):
    return fact(n) // (fact(k) * fact(n - k))


def isq(n):
    lo, hi = 0, 1 << (n.bit_length() // 2 + 1)
    while lo < hi:  # largest r with r*r <= n
        mid = (lo + hi + 1) // 2
        if mid * mid <= n:
            lo = mid
        else:
            hi = mid - 1
    return lo


def sq_pair(n, bits):
    r = isq(n << (2 * bits))
    return Q(r, 1 << bits), Q(r + 1, 1 << bits)


# ---------------------------------------------------------------- CF routes


def family(name, K):
    """(a_0..a_K), (b_1..b_K): denominators and numerators, in separate lists."""
    if name == "pi":
        return [0] + list(range(1, 2 * K, 2)), [4] + [(k - 1) ** 2 for k in range(2, K + 1)]
    if name == "e":
        return [2] + [2 * (k + 1) // 3 if k % 3 == 2 else 1 for k in range(1, K + 1)], [1] * K
    if name == "ln2":
        return [0] + list(range(1, K + 1)), [1] + [(k // 2) ** 2 for k in range(2, K + 1)]
    if name == "sqrt2":
        return [1] + [2] * K, [1] * K
    if name == "phi":
        return [1] * (K + 1), [1] * K
    head = {"zeta3": Q(5, 4), "catalan": Q(1), "zeta2": Q(2)}[name]
    if name == "zeta3":
        t = lambda k: Q((k - 1) ** 3, 2 * k * k * (2 * k - 1))  # noqa: E731
    elif name == "catalan":
        t = lambda k: Q((2 * k - 3) ** 2, (2 * k - 1) ** 2)  # noqa: E731
    else:
        t = lambda k: Q((k - 1) ** 2, k * k)  # noqa: E731
    return [Q(0), Q(1)] + [1 - t(k) for k in range(2, K + 1)], [head] + [t(k) for k in range(2, K + 1)]


def cf_bracket(a, b):
    K = len(b)
    if len(a) != K + 1 or K < 1:
        raise Bad("shape: need len(a) == len(b) + 1 and K >= 1")
    if any(x <= 0 for x in a[1:]) or any(x <= 0 for x in b):
        raise Bad("positivity hypothesis fails")
    p, qq = [Q(a[0]), Q(a[1]) * a[0] + b[0]], [Q(1), Q(a[1])]
    for k in range(2, K + 1):
        p.append(a[k] * p[-1] + b[k - 1] * p[-2])
        qq.append(a[k] * qq[-1] + b[k - 1] * qq[-2])
    prod = Q(1)
    for x in b:
        prod *= x
    if p[K] * qq[K - 1] - p[K - 1] * qq[K] != (1 if K % 2 else -1) * prod:
        raise Bad("determinant relation fails")
    t = Q(a[K])  # backward evaluation of c_K as an independent route
    for j in range(K, 0, -1):
        t = a[j - 1] + b[j - 1] / t
    if t != p[K] / qq[K]:
        raise Bad("backward evaluation disagrees with the recurrence")
    x, y = p[K - 1] / qq[K - 1], p[K] / qq[K]
    return min(x, y), max(x, y)


# ------------------------------------------------------------- series routes


def alt(terms):
    """Between S_N and S_{N+1} for t_0 > t_1 > ... > t_N > 0 (alternating)."""
    s = sum(((-1) ** i * t for i, t in enumerate(terms[:-1])), Q(0))
    s2 = s + (-1) ** (len(terms) - 1) * terms[-1]
    return min(s, s2), max(s, s2)


def machin(N):
    def at(m):
        return alt([Q(1, (2 * k + 1) * m ** (2 * k + 1)) for k in range(N + 1)])
    (al, ah), (bl, bh) = at(5), at(239)
    return 16 * al - 4 * bh, 16 * ah - 4 * bl


def series(name, route, K):
    if route == "machin":
        return machin(K)
    if name == "e":
        s = sum((Q(1, fact(k)) for k in range(K + 1)), Q(0))
        return s, s + Q(1, fact(K) * K)
    if name == "ln2":
        s = sum((Q(1, k << k) for k in range(1, K + 1)), Q(0))
        return s, s + Q(1, (K + 1) << K)
    if name == "zeta3":
        lo, hi = alt([Q(1, n**3 * binom(2 * n, n)) for n in range(1, K + 2)])
        return lo * Q(5, 2), hi * Q(5, 2)
    if name == "zeta2" and route == "machin-pi-squared":
        lo, hi = machin(K)
        return lo * lo / 6, hi * hi / 6
    if name == "zeta2":
        s = sum((Q(1, k * k * binom(2 * k, k)) for k in range(1, K + 1)), Q(0))
        return 3 * s, 3 * s + 4 * Q(1, (K + 1) ** 2 * binom(2 * K + 2, K + 1))
    if name == "catalan" and route == "series-alternating":
        return alt([Q(1, (2 * k + 1) ** 2) for k in range(2 * K + 1)])
    if name == "catalan":
        s = sum((Q(1, (2 * n + 1) ** 2 * binom(2 * n, n)) for n in range(K)), Q(0))
        tail = Q(3, 2) / ((2 * K + 1) ** 2 * binom(2 * K, K))
        pl, ph = machin(K)
        ls = sum((Q(1, 3**k * (2 * k + 1)) for k in range(K)), Q(0))
        lt = Q(3, 2) / (3**K * (2 * K + 1))
        rl, rh = sq_pair(3, 4 * K)
        l_lo, l_hi = 2 * rl / 3 * ls, 2 * rh / 3 * (ls + lt)
        return pl * l_lo / 8 + Q(3, 8) * s, ph * l_hi / 8 + Q(3, 8) * (s + tail)
    if name == "sqrt2":
        lo, hi = sq_pair(2, 2 * K)
        if not lo * lo < 2 < hi * hi:
            raise Bad("quadratic check fails")
        return lo, hi
    r_lo, r_hi = sq_pair(5, 2 * K)  # phi
    lo, hi = (1 + r_lo) / 2, (1 + r_hi) / 2
    if not (lo * lo - lo - 1 < 0 < hi * hi - hi - 1):
        raise Bad("quadratic check fails")
    return lo, hi


def recompute(name, route, K):
    if route.startswith("cf-"):
        a, b = family(name, K)
        return cf_bracket(a, b), (a, b)
    return series(name, route, K), None


# ------------------------------------------------------------------ records


def check_record(r):
    if not isinstance(r, dict) or r.get("kind") != "constant":
        raise Bad("kind must be 'constant'")
    if r.get("label") != "finite_diagnostic":
        raise Bad("label must be finite_diagnostic")
    name, route, K = r.get("name"), r.get("route"), r.get("K")
    if name not in ROUTES or route not in ROUTES[name]:
        raise Bad("unknown name or route")
    if type(K) is not int or K < 1:
        raise Bad("K must be an int >= 1")
    lo, hi, w = q(r.get("lo")), q(r.get("hi")), q(r.get("width"))
    if not lo < hi or w != hi - lo:
        raise Bad("need lo < hi and width == hi - lo")
    bits = r.get("bits")
    if type(bits) is not int or bits != max(lo.denominator.bit_length(),
                                            hi.denominator.bit_length()):
        raise Bad("bits do not match")
    (wl, wh), fam = recompute(name, route, K)
    if (lo, hi) != (wl, wh):
        raise Bad("bracket does not match recomputation")
    if fam is not None:
        a, b = r.get("a"), r.get("b")
        if not isinstance(a, list) or not isinstance(b, list):
            raise Bad("a and b must be lists")
        if len(a) != K + 1 or len(b) != K:
            raise Bad("a or b has the wrong length")
        if [q(x) for x in a] != [Q(x) for x in fam[0]] or \
                [q(x) for x in b] != [Q(x) for x in fam[1]]:
            raise Bad("stored a, b differ from the regenerated family")
    src = r.get("source")
    if type(src) is not str or "RELAYED" not in src:
        raise Bad("source must say RELAYED")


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
        print(f"OK: {check_doc(doc)} constants records re-checked")
    except (Bad, KeyError, TypeError, ValueError, ZeroDivisionError) as e:
        print(f"REJECT: {e}")
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
