# SPDX-FileCopyrightText: 2026 Yaoharee Lahtee
# SPDX-License-Identifier: MIT
"""Rational brackets with exact widths for eight named constants (v1.2).

One exact API: `bounds(name, K, route=1) -> Bounds(lo, hi, width, K, route)`.
Everything is `fractions.Fraction`; no decimal approximation, no root and no
numerical library is on this path. Every equation here is NOT YET IN TOLEDO /
PROPOSAL; the parent of the companion step [[a, b], [1, 0]] is RMA C1,
ordered composition (docs/BRIDGE_CF.md). Every tail bound of a series route is
an occurrence of R/M.14.v1 (geometric majorant tail). Every identity that ties
a series or a continued fraction to a named constant is a class-A comparator
link and is RELAYED: its citation is in `IDENTITY_SOURCES`, and it is a link
to the conventional constant, never a Toledo result.

K convention (stated once). The record of a continued-fraction route is
(a_0..a_K, b_1..b_K) in the convention of `rma.contfrac`; K counts the partial
numerators b_1..b_K that are used. The bracket is [c_{K-1}, c_K] (sorted). For
pi the leading numerator 4 counts, so pi at K = 12 is 4/(c'_10, c'_11) of the
fraction 4/pi = 1 + 1^2/(3 + 2^2/(5 + ...)) and its 11 partial numerators.
For a series route K is the number of terms used (stated per route).

Scope of the bracket. A `Bounds` is the finite readout of its record at depth
K, labelled finite_diagnostic. For integer entries the Coq theorem `cf_bracket`
(coq/RMA_CF_Bracket.v, T1) proves that every deeper convergent lies between
c_{K-1} and c_K; that statement is about the integer record, not about the
constant. For rational entries (zeta3, catalan, zeta2 legacy rows) the Coq
theorem does not apply and the bracket stays finite_diagnostic at the shipped
K. That the real constant lies inside needs the borrowed class-A identity.
"""

from __future__ import annotations

from fractions import Fraction
from functools import lru_cache
from typing import NamedTuple

from rma.contfrac import convergents_matrix

NAMES = ("pi", "e", "ln2", "zeta3", "catalan", "zeta2", "sqrt2", "phi")

ROUTE_IDS = {
    "pi": ("cf-arctan1", "machin"),
    "e": ("cf-euler", "series-inv-factorial"),
    "ln2": ("cf-euler", "series-ln2"),
    "zeta3": ("cf-apery-transformed", "series-apery-alternating"),
    "catalan": ("series-fast", "series-alternating"),
    "zeta2": ("series-central-binomial", "machin-pi-squared"),
    "sqrt2": ("cf-pell", "quadratic-dyadic"),
    "phi": ("cf-fibonacci", "quadratic-dyadic"),
}
LEGACY_IDS = {"catalan": "cf-euler-transform-slow", "zeta2": "cf-euler-transform-slow"}

# Every entry is a class-A comparator link to the conventional constant, never
# our result. "RELAYED" marks a citation whose page or equation this repository
# has not read; where an equation number is given it was read in DLMF online.
# Tail-bound parent for every series route: R/M.14.v1 (bare code).
IDENTITY_SOURCES = {
    "pi/cf-arctan1": "RELAYED: arctan continued fraction, DLMF 4.25.4 at z = 1 (4/pi = 1 + 1^2/(3 + 2^2/(5 + ...)))",
    "pi/machin": "RELAYED: Machin 1706, pi = 16 arctan(1/5) - 4 arctan(1/239); the arctan Taylor series with its alternating tail",
    "e/cf-euler": "RELAYED: Euler, De fractionibus continuis dissertatio (E71, written 1737, published 1744), e = [2; 1, 2, 1, 1, 4, 1, 1, 6, ...]; partial quotients as OEIS A003417",
    "e/series-inv-factorial": "RELAYED: e = sum 1/k! (Taylor series of exp at 1); tail <= 1/(K! K) is R/M.14.v1 with rho = 1/(K+2)",
    "ln2/cf-euler": "RELAYED: continued fraction for ln(1+z), DLMF 4.9.1 at z = 1 (ln 2 = 1/(1 + 1/(2 + 1/(3 + 4/(4 + 4/(5 + 9/(6 + ...)))))))",
    "ln2/series-ln2": "RELAYED: ln 2 = sum 1/(k 2^k), DLMF 4.6.1 (Mercator) at z = -1/2 with ln(1/2) = -ln 2; tail 2^-K/(K+1) is R/M.14.v1 with rho = 1/2",
    "zeta3/cf-apery-transformed": "RELAYED: Apery partial sums rewritten as a continued fraction (Euler transform); its convergents equal the Apery partial sums, so this is the same series as route 2",
    "zeta3/series-apery-alternating": "RELAYED: Apery, zeta(3) = (5/2) sum (-1)^(k-1)/(k^3 C(2k,k)), DLMF 25.6.9; alternating tail",
    "catalan/series-fast": "RELAYED: G = (pi/8) ln(2+sqrt3) + (3/8) sum 1/((2n+1)^2 C(2n,n)), a classical series attributed to Ramanujan (Berndt, Ramanujan's Notebooks Part I, 1985, p. 289, relayed via a secondary source); its tail and the ln(2+sqrt3) tail are R/M.14.v1 with rho = 1/3; identity checked here only against a comparator",
    "catalan/series-alternating": "RELAYED: G = sum (-1)^k/(2k+1)^2 (definition of Catalan's constant); alternating tail",
    "catalan/cf-euler-transform-slow": "RELAYED: Euler transform of the Catalan definition series sum (-1)^k/(2k+1)^2 as a continued fraction (slow legacy row)",
    "zeta2/series-central-binomial": "RELAYED: zeta(2) = 3 sum 1/(k^2 C(2k,k)), DLMF 25.6.8; tail is R/M.14.v1 with rho = 1/4",
    "zeta2/machin-pi-squared": "RELAYED: zeta(2) = pi^2/6, DLMF 25.6.1, with the Machin pi bracket (shares the Machin route with catalan/series-fast)",
    "zeta2/cf-euler-transform-slow": "RELAYED: Euler transform of the series zeta(2) = sum 1/k^2, DLMF 25.6.1 value pi^2/6, as a continued fraction (slow legacy row)",
    "sqrt2/cf-pell": "RELAYED: sqrt 2 = [1; 2, 2, 2, ...] (classical, Pell)",
    "sqrt2/quadratic-dyadic": "exact quadratic check lo^2 < 2 < hi^2",
    "phi/cf-fibonacci": "RELAYED: phi = [1; 1, 1, ...] (classical, Fibonacci ratios)",
    "phi/quadratic-dyadic": "exact quadratic check lo^2 - lo - 1 < 0 < hi^2 - hi - 1",
}


class ConstantsError(Exception):
    """Typed refusal; `.reason` carries the readable reason."""

    def __init__(self, reason: str) -> None:
        super().__init__(reason)
        self.reason = reason


class PositivityHold(ConstantsError):
    """HOLD: the bracketing hypothesis (all a_k > 0, b_k > 0, k >= 1) fails."""


class Bounds(NamedTuple):
    lo: Fraction
    hi: Fraction
    width: Fraction
    K: int
    route: str

    @property
    def bits(self) -> int:
        return max(self.lo.denominator.bit_length(), self.hi.denominator.bit_length())

    @property
    def name(self) -> str:
        return self.route.split("/")[0]


def _make(lo: Fraction, hi: Fraction, K: int, route: str) -> Bounds:
    assert lo < hi
    return Bounds(lo, hi, hi - lo, K, route)


def _check_k(K: object, minimum: int = 1) -> int:
    if type(K) is not int or K < minimum:
        raise ConstantsError(f"K must be an int >= {minimum}")
    return K


# ------------------------------------------------------------ CF families


def factorial(n: int) -> int:
    out = 1
    for i in range(2, n + 1):
        out *= i
    return out


def comb(n: int, k: int) -> int:
    return factorial(n) // (factorial(k) * factorial(n - k))


def isqrt(n: int) -> int:
    """floor(sqrt(n)) for n >= 0 by Newton's iteration on integers."""
    if n < 2:
        return n
    x = 1 << ((n.bit_length() + 1) // 2)
    while True:
        y = (x + n // x) // 2
        if y >= x:
            return x
        x = y


def _family(name: str, K: int, legacy: bool = False):
    """(a_0..a_K, b_1..b_K) of the named family, repo convention."""
    ks = range(1, K + 1)
    if name == "pi":
        a = [0] + [2 * k - 1 for k in ks]
        b = [4] + [(k - 1) ** 2 for k in range(2, K + 1)]
    elif name == "e":
        a = [2] + [2 * (k + 1) // 3 if k % 3 == 2 else 1 for k in ks]
        b = [1] * K
    elif name == "ln2":
        a = [0] + list(ks)
        b = [1] + [(k // 2) ** 2 for k in range(2, K + 1)]
    elif name == "zeta3":
        t = [Fraction((k - 1) ** 3, 2 * k * k * (2 * k - 1)) for k in ks]
        a = [Fraction(0), Fraction(1)] + [1 - t[k - 1] for k in range(2, K + 1)]
        b = [Fraction(5, 4)] + t[1:]
    elif name == "catalan" and legacy:
        t = [Fraction((2 * k - 3) ** 2, (2 * k - 1) ** 2) for k in ks]
        a = [Fraction(0), Fraction(1)] + [1 - t[k - 1] for k in range(2, K + 1)]
        b = [Fraction(1)] + t[1:]
    elif name == "zeta2" and legacy:
        t = [Fraction((k - 1) ** 2, k * k) for k in ks]
        a = [Fraction(0), Fraction(1)] + [1 - t[k - 1] for k in range(2, K + 1)]
        b = [Fraction(2)] + t[1:]
    elif name == "sqrt2":
        a = [1] + [2] * K
        b = [1] * K
    elif name == "phi":
        a = [1] * (K + 1)
        b = [1] * K
    else:
        raise ConstantsError(f"no continued-fraction family for {name!r}")
    return tuple(map(Fraction, a)), tuple(map(Fraction, b))


def cf_family(name: str, K: int, legacy: bool = False):
    """Public view of the family: (a, b) with len(a) = K + 1, len(b) = K."""
    return _family(name, _check_k(K), legacy)


def bracket_cf(a, b, K: int | None = None, label: str = "cf") -> Bounds:
    """Bracket [c_{K-1}, c_K] of a finite record, refusing when positivity fails.

    Hypothesis (A6): a_k > 0 and b_k > 0 for every k >= 1. When it fails the
    call raises `PositivityHold` naming the failed entry; no Bounds is made.
    """
    av = tuple(Fraction(x) for x in a)
    bv = tuple(Fraction(x) for x in b)
    if len(av) != len(bv) + 1 or len(bv) < 1:
        raise ConstantsError("need len(a) == len(b) + 1 and K >= 1")
    kk = len(bv)
    if K is not None and K != kk:
        raise ConstantsError("K does not match the record length")
    for k in range(1, kk + 1):
        if av[k] <= 0:
            raise PositivityHold(f"a_{k} <= 0: bracketing hypothesis fails")
        if bv[k - 1] <= 0:
            raise PositivityHold(f"b_{k} <= 0: bracketing hypothesis fails")
    p, q, _ = convergents_matrix(av, bv)
    x, y = p[kk - 1] / q[kk - 1], p[kk] / q[kk]
    return _make(min(x, y), max(x, y), kk, label)


# -------------------------------------------------------- series helpers


def _alt(terms: list[Fraction]) -> tuple[Fraction, Fraction]:
    """Alternating series with decreasing positive terms t_0 > t_1 > ...

    `terms` holds t_0..t_N (N + 1 values). The sum lies between the partial
    sums S_N and S_{N+1}; returns them sorted.
    """
    s = Fraction(0)
    for i, t in enumerate(terms[:-1]):
        s += t if i % 2 == 0 else -t
    n = len(terms) - 1
    s2 = s + (terms[-1] if n % 2 == 0 else -terms[-1])
    return (min(s, s2), max(s, s2))


def _atan_inv(m: int, N: int) -> tuple[Fraction, Fraction]:
    """Bounds on arctan(1/m), N terms plus the alternating-series pair."""
    terms = [Fraction(1, (2 * k + 1) * m ** (2 * k + 1)) for k in range(N + 1)]
    return _alt(terms)


def _pi_machin(N: int) -> tuple[Fraction, Fraction]:
    a_lo, a_hi = _atan_inv(5, N)
    b_lo, b_hi = _atan_inv(239, N)
    return 16 * a_lo - 4 * b_hi, 16 * a_hi - 4 * b_lo


def _sqrt_dyadic(n: int, bits: int) -> tuple[Fraction, Fraction]:
    r = isqrt(n * 4**bits)
    return Fraction(r, 2**bits), Fraction(r + 1, 2**bits)


def _ln_2_plus_sqrt3(N: int, bits: int) -> tuple[Fraction, Fraction]:
    """ln(2 + sqrt3) = 2 atanh(1/sqrt3) = (2/sqrt3) sum_{k>=0} 3^-k/(2k+1).

    Tail from k = N is at most (3/2) 3^-N/(2N+1): R/M.14.v1 with rho = 1/3.
    """
    s = sum((Fraction(1, 3**k * (2 * k + 1)) for k in range(N)), Fraction(0))
    tail = Fraction(3, 2) * Fraction(1, 3**N * (2 * N + 1))
    r_lo, r_hi = _sqrt_dyadic(3, bits)  # x = 1/sqrt3 = sqrt3/3
    return 2 * (r_lo / 3) * s, 2 * (r_hi / 3) * (s + tail)


def _series_fast_catalan(K: int) -> tuple[Fraction, Fraction]:
    """G in (pi/8) L + (3/8) S: S = sum_{n<K} 1/((2n+1)^2 C(2n,n)).

    Tail: R/M.14.v1 (geometric majorant tail) with rho = 1/3. The ratio lemma
    is NEW DERIVATION / PROPOSAL: t_{n+1}/t_n = (2n+1)(n+1)/(2(2n+3)^2) < 1/4
    < 1/3 for every n >= 0, because 8n^2 + 12n + 4 < 8n^2 + 24n + 18. So the
    tail from n = K (K >= 1) is at most t_K/(1 - 1/3) = (3/2) t_K.
    """
    s = sum((Fraction(1, (2 * n + 1) ** 2 * comb(2 * n, n)) for n in range(K)),
            Fraction(0))
    tail = Fraction(3, 2) * Fraction(1, (2 * K + 1) ** 2 * comb(2 * K, K))
    p_lo, p_hi = _pi_machin(K)
    l_lo, l_hi = _ln_2_plus_sqrt3(K, 4 * K)
    return p_lo * l_lo / 8 + Fraction(3, 8) * s, p_hi * l_hi / 8 + Fraction(3, 8) * (s + tail)


def _series_central_zeta2(K: int) -> tuple[Fraction, Fraction]:
    """zeta2 in 3 sum_{k=1..K} 1/(k^2 C(2k,k)) + tail.

    Ratio t_{k+1}/t_k = k^2/(4k^2 + 6k + 2) < 1/4 for every k >= 1, so
    R/M.14.v1 with rho = 1/4 gives tail <= (4/3) t_{K+1}; the shipped bound
    4 t_{K+1} is looser and still valid.
    """
    s = sum((Fraction(1, k * k * comb(2 * k, k)) for k in range(1, K + 1)),
            Fraction(0))
    return 3 * s, 3 * s + 4 * Fraction(1, (K + 1) ** 2 * comb(2 * K + 2, K + 1))


def _series_alt_catalan(K: int) -> tuple[Fraction, Fraction]:
    """G = sum (-1)^k/(2k+1)^2: its own partial-sum loop (no shared helper).

    Terms t_k = 1/(2k+1)^2 decrease to 0, so G lies between S_{2K} and S_{2K+1}
    (alternating-series bracket); S_n is the sum of the first n terms.
    """
    s = Fraction(0)
    for k in range(2 * K):
        s += Fraction(1 if k % 2 == 0 else -1, (2 * k + 1) ** 2)
    s_next = s + Fraction(1, (4 * K + 1) ** 2)  # k = 2K is even: sign +
    return s, s_next


def _series_e(K: int) -> tuple[Fraction, Fraction]:
    """e in [S_K, S_K + 1/(K! K)]: tail t'(j) = 1/(K+1+j)!, R/M.14.v1 with rho = 1/(K+2)."""
    s = sum((Fraction(1, factorial(k)) for k in range(K + 1)), Fraction(0))
    return s, s + Fraction(1, factorial(K) * K)


def _series_ln2(K: int) -> tuple[Fraction, Fraction]:
    s = sum((Fraction(1, k * 2**k) for k in range(1, K + 1)), Fraction(0))
    return s, s + Fraction(1, 2**K * (K + 1))


def _series_zeta3(K: int) -> tuple[Fraction, Fraction]:
    terms = [Fraction(1, n**3 * comb(2 * n, n)) for n in range(1, K + 2)]
    lo, hi = _alt(terms)
    return Fraction(5, 2) * lo, Fraction(5, 2) * hi


def _series_pi_squared(K: int) -> tuple[Fraction, Fraction]:
    lo, hi = _pi_machin(K)
    return lo * lo / 6, hi * hi / 6


def _quadratic(name: str, K: int) -> tuple[Fraction, Fraction]:
    bits = 2 * K
    if name == "sqrt2":
        lo, hi = _sqrt_dyadic(2, bits)
        ok = lo * lo < 2 < hi * hi
    else:
        r_lo, r_hi = _sqrt_dyadic(5, bits)
        lo, hi = (1 + r_lo) / 2, (1 + r_hi) / 2
        ok = lo * lo - lo - 1 < 0 < hi * hi - hi - 1
    assert ok
    return lo, hi


_SERIES = {
    ("pi", 2): lambda K: _pi_machin(K),
    ("e", 2): _series_e,
    ("ln2", 2): _series_ln2,
    ("zeta3", 2): _series_zeta3,
    ("catalan", 1): _series_fast_catalan,
    ("catalan", 2): _series_alt_catalan,
    ("zeta2", 1): _series_central_zeta2,
    ("zeta2", 2): _series_pi_squared,
    ("sqrt2", 2): lambda K: _quadratic("sqrt2", K),
    ("phi", 2): lambda K: _quadratic("phi", K),
}


@lru_cache(maxsize=1024)
def bounds(name: str, K: int, route: object = 1) -> Bounds:
    """Exact bracket (lo, hi, width, K, route) of a named constant.

    route 1 and 2 are the two routes (see ROUTE_IDS; for zeta3 both
    evaluate the same series, so they are not independent); route
    "legacy" is the slow continued-fraction row kept for zeta2 and catalan.
    """
    if name not in NAMES:
        raise ConstantsError(f"unknown constant {name!r}")
    K = _check_k(K)
    if route == "legacy":
        if name not in LEGACY_IDS:
            raise ConstantsError(f"{name} has no legacy row")
        a, b = _family(name, K, legacy=True)
        return bracket_cf(a, b, K, f"{name}/{LEGACY_IDS[name]}")
    if route not in (1, 2):
        raise ConstantsError("route must be 1, 2 or 'legacy'")
    label = f"{name}/{ROUTE_IDS[name][route - 1]}"
    fn = _SERIES.get((name, route))
    if fn is None:
        a, b = _family(name, K)
        return bracket_cf(a, b, K, label)
    lo, hi = fn(K)
    return _make(lo, hi, K, label)


def intersection(x: Bounds, y: Bounds) -> tuple[Fraction, Fraction] | None:
    lo, hi = max(x.lo, y.lo), min(x.hi, y.hi)
    return (lo, hi) if lo <= hi else None


def both_routes(name: str, K: int) -> tuple[Bounds, Bounds, tuple[Fraction, Fraction]]:
    """Both routes and their intersection; refuses when they do not meet (A3)."""
    r1, r2 = bounds(name, K, 1), bounds(name, K, 2)
    meet = intersection(r1, r2)
    if meet is None:
        raise ConstantsError(f"routes for {name} at K={K} do not intersect")
    return r1, r2, meet


# Reference pairs from an independent exact computation of the convergents;
# `bounds` reproduces them at K = 12.
REF_E = (Fraction(25946, 9545), Fraction(23225, 8544))
REF_PI = (Fraction(1013549056, 322622685), Fraction(54743776, 17425485))
REF_K = 12


def certificate(name: str, K: int, route: object = 1) -> dict:
    """JSON-ready record for checker/check_constants.py."""
    r = bounds(name, K, route)
    rid = r.route.split("/")[1]
    rec = {
        "kind": "constant",
        "label": "finite_diagnostic",
        "name": name,
        "route": rid,
        "K": r.K,
        "lo": str(r.lo),
        "hi": str(r.hi),
        "width": str(r.width),
        "bits": r.bits,
        "source": IDENTITY_SOURCES[r.route] + " [RELAYED link]",
    }
    if rid.startswith("cf-"):
        a, b = _family(name, K, legacy=route == "legacy")
        rec["a"] = [str(x) for x in a]
        rec["b"] = [str(x) for x in b]
    return rec
