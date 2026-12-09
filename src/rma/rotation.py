# SPDX-FileCopyrightText: 2026 Yaoharee Lahtee
# SPDX-License-Identifier: MIT
"""Angle per tick (v1.2, finite_diagnostic): exact rotations and rational brackets.

Every equation here is NOT YET IN TOLEDO / PROPOSAL. Parent: RMA C7.1
(docs/STATEMENTS.md). The exact angles are an instance of q_formal/M.11.v1
(rotation orders 1, 2, 3, 4, 6), cited as a comparator only, never as a parent.
Class-A comparator facts used only as links (never as our results): the
classical identities cos(theta) = c for U_n(c) = sin((n+1) theta)/sin(theta)
and tan^2(theta/2) = (1 - c)/(1 + c), Gauss's arctan continued fraction, and
Niven's theorem (a rational cosine of a rational angle is 0, +-1/2, +-1).

Conventions. An angle is stored in TURNS as an exact `Fraction` (k/n of a
turn). Radians only appear as an interval, through the pi bracket of
`rma.constants`. No float, no root and no unbounded process is on this path.
"""

from __future__ import annotations

from fractions import Fraction

from rma.constants import Bounds, ConstantsError, bounds, bracket_cf, isqrt
from rma.contfrac import Poly, to_q

Matrix = tuple[tuple[int, ...], ...]

R3: Matrix = ((0, -1), (1, -1))  # order 3: R3^3 = I


class AngleHold(ConstantsError):
    """HOLD: no angle bracket can be made (|c| > 1, a zero term, or a bad form)."""


# ------------------------------------------------------- exact integer matrices


def identity(n: int) -> Matrix:
    return tuple(tuple(int(i == j) for j in range(n)) for i in range(n))


def mat_mul(a: Matrix, b: Matrix) -> Matrix:
    cols = list(zip(*b))
    return tuple(tuple(sum(x * y for x, y in zip(row, col)) for col in cols) for row in a)


def mat_pow(a: Matrix, n: int) -> Matrix:
    out = identity(len(a))
    for _ in range(n):
        out = mat_mul(out, a)
    return out


def transpose(a: Matrix) -> Matrix:
    return tuple(zip(*a))


def mat_add(a: Matrix, b: Matrix) -> Matrix:
    return tuple(tuple(x + y for x, y in zip(r, s)) for r, s in zip(a, b))


def cyclic_shift(n: int) -> Matrix:
    """P_n: row i has its 1 in column i + 1 (mod n); P_n^n = I."""
    return tuple(tuple(int(j == (i + 1) % n) for j in range(n)) for i in range(n))


def order(a: Matrix, max_order: int = 12) -> int | None:
    """Smallest n <= max_order with a^n = I, else None."""
    cur = identity(len(a))
    for n in range(1, max_order + 1):
        cur = mat_mul(cur, a)
        if cur == identity(len(a)):
            return n
    return None


def charpoly(a: Matrix) -> Poly:
    """Characteristic polynomial, low degree first (Faddeev-LeVerrier over Q)."""
    n = len(a)
    m = tuple(tuple(Fraction(x) for x in row) for row in a)
    coeffs = [Fraction(0)] * (n + 1)
    coeffs[n] = Fraction(1)
    mk = tuple(tuple(Fraction(0) for _ in range(n)) for _ in range(n))
    for k in range(1, n + 1):
        mk = tuple(
            tuple(
                sum(m[i][t] * mk[t][j] for t in range(n))
                + (coeffs[n - k + 1] if i == j else 0)
                for j in range(n)
            )
            for i in range(n)
        )
        am = sum(m[i][t] * mk[t][i] for i in range(n) for t in range(n))
        coeffs[n - k] = -am / k
    return tuple(coeffs)


def symmetric_part(p: Matrix) -> Matrix:
    return mat_add(p, transpose(p))


# ------------------------------------------------------- turns and radians


def turns(k: int, n: int) -> Fraction:
    """k/n of a turn, exact."""
    if type(k) is not int or type(n) is not int or n < 1:
        raise AngleHold("turns needs ints with n >= 1")
    return Fraction(k, n)


def radians_interval(t: Fraction, K: int = 30) -> tuple[Fraction, Fraction]:
    """Radians of an angle of t turns, 2 pi t, as an interval from the pi bracket."""
    t = to_q(t)
    pi = bounds("pi", K)
    x, y = 2 * t * pi.lo, 2 * t * pi.hi
    return (min(x, y), max(x, y))


# ---------------------------------------------------- the two routes, one c


def _exact_case(c: Fraction) -> Bounds | None:
    table = {
        Fraction(1): Fraction(0),
        Fraction(1, 2): Fraction(1, 6),
        Fraction(0): Fraction(1, 4),
        Fraction(-1, 2): Fraction(1, 3),
        Fraction(-1): Fraction(1, 2),
    }
    if c in table:
        return Bounds(table[c], table[c], Fraction(0), 0, "angle/exact")
    return None


def sign_changes(c: object, N: int) -> int:
    """Sign changes of v_0..v_N, v_{n+1} = 2p v_n - q^2 v_{n-1}, c = p/q, |c| < 1.

    v_n = q^n U_n(c) with v_0 = 1, v_1 = 2p, all integers. The count equals
    floor((N + 1) theta / pi) for cos(theta) = c (classical link, class A);
    neither pi nor any arccos is used to compute it.
    """
    cc = to_q(c)
    if not -1 < cc < 1:
        raise AngleHold("counting route needs |c| < 1")
    if type(N) is not int or N < 1:
        raise AngleHold("N must be an int >= 1")
    p, q = cc.numerator, cc.denominator
    prev, cur, count = 1, 2 * p, 0
    if cur == 0:
        raise AngleHold("v_1 = 0: use the exact case c = 0")
    count += (cur < 0)
    for _ in range(2, N + 1):
        prev, cur = cur, 2 * p * cur - q * q * prev
        if cur == 0:
            raise AngleHold("a zero term: use the exact cases c = 0, +-1/2")
        count += (cur < 0) != (prev < 0)
    return count


def angle_counting(c: object, N: int = 200) -> Bounds:
    """theta/(2 pi) in [s/(2(N+1)), (s+1)/(2(N+1))] from the sign-change count s."""
    cc = to_q(c)
    exact = _exact_case(cc)
    if exact is not None:
        return exact
    s = sign_changes(cc, N)
    return Bounds(
        Fraction(s, 2 * (N + 1)),
        Fraction(s + 1, 2 * (N + 1)),
        Fraction(1, 2 * (N + 1)),
        N,
        "angle/counting",
    )


def _t_squared(c: Fraction) -> Fraction:
    if not -1 < c < 1:
        raise AngleHold("analytic route needs |c| < 1")
    return (1 - c) / (1 + c)


def turns_squared_analytic(c: object, K: int = 30) -> tuple[Fraction, Fraction]:
    """Bracket of (theta/(2 pi))^2 = t^2 g^2 / pi^2 with g = arctan(t)/t.

    g = 1/(1 + t^2/(3 + 4 t^2/(5 + 9 t^2/(7 + ...)))) uses t^2 only; the pi
    bracket is `bounds("pi", K)`. Rational endpoints, no root.
    """
    t2 = _t_squared(to_q(c))
    a = [Fraction(0)] + [Fraction(2 * k - 1) for k in range(1, K + 1)]
    b = [Fraction(1)] + [(k - 1) ** 2 * t2 for k in range(2, K + 1)]
    g = bracket_cf(a, b, K, "arctan-over-t")
    pi = bounds("pi", K)
    return t2 * g.lo * g.lo / (pi.hi * pi.hi), t2 * g.hi * g.hi / (pi.lo * pi.lo)


def _sqrt_pair(lo: Fraction, hi: Fraction, bits: int) -> tuple[Fraction, Fraction]:
    """Rational pair (r_lo, r_hi) with r_lo^2 <= lo and hi <= r_hi^2, lo >= 0."""
    sc = 4**bits
    x, top = lo * sc, hi * sc
    n_lo = x.numerator // x.denominator
    n_top = -((-top.numerator) // top.denominator)
    return Fraction(isqrt(n_lo), 2**bits), Fraction(isqrt(n_top) + 1, 2**bits)


def angle_analytic(c: object, K: int = 30) -> Bounds:
    """theta/(2 pi) from the arctan J-fraction, with exact cases handled first."""
    cc = to_q(c)
    exact = _exact_case(cc)
    if exact is not None:
        return exact
    lo2, hi2 = turns_squared_analytic(cc, K)
    lo, hi = _sqrt_pair(lo2, hi2, 4 * K + 64)
    return Bounds(lo, hi, hi - lo, K, "angle/analytic")


def angle_per_tick(c: object, N: int = 200, K: int = 30) -> dict:
    """Both routes and their intersection (never empty on a correct pair)."""
    cc = to_q(c)
    if cc > 1 or cc < -1:
        raise AngleHold("|c| > 1: real roots, no angle (HOLD)")
    r1, r2 = angle_counting(cc, N), angle_analytic(cc, K)
    lo, hi = max(r1.lo, r2.lo), min(r1.hi, r2.hi)
    if lo > hi:
        raise AngleHold("the two routes do not intersect")
    return {
        "c": cc,
        "counting": r1,
        "analytic": r2,
        "intersection": (lo, hi),
        "analytic_inside_counting": r1.lo <= r2.lo and r2.hi <= r1.hi,
    }


def angle_certificate(c: object, N: int = 200, K: int = 30) -> dict:
    """JSON-ready record for checker/check_angles.py (both routes, exact strings)."""
    r = angle_per_tick(c, N, K)
    lo, hi = r["intersection"]

    def box(x: Fraction, y: Fraction) -> dict:
        return {"lo": str(x), "hi": str(y), "width": str(y - x)}

    return {
        "kind": "angle",
        "label": "finite_diagnostic",
        "c": str(r["c"]),
        "N": N,
        "K": K,
        "counting": box(r["counting"].lo, r["counting"].hi),
        "analytic": box(r["analytic"].lo, r["analytic"].hi),
        "intersection": box(lo, hi),
    }


# --------------------------------------------------------------- damped form


def damped_cos2theta(a1: object, a2: object) -> Fraction:
    """x^2 - a1 x - a2 with a2 < 0 has roots r e^{+-i theta}: cos 2 theta is rational.

    cos 2 theta = a1^2 / (2 (-a2)) - 1, valid when the roots are a complex
    pair (a1^2 < 4 (-a2)); otherwise HOLD. The half-angle step (theta from
    2 theta) is a declared choice: theta in [0, pi/2] when a1 >= 0, else
    theta in (pi/2, pi].
    """
    x, y = to_q(a1), to_q(a2)
    if y >= 0:
        raise AngleHold("damped form needs a_2 < 0")
    c2 = x * x / (2 * -y) - 1
    if c2 >= 1:
        raise AngleHold("real roots (a_1^2 >= 4 (-a_2)): HOLD")
    return c2


def damped_angle_turns(a1: object, a2: object, N: int = 200) -> Bounds:
    """Bracket of theta/(2 pi) per tick for the damped pair (counting route only).

    Finite diagnostic; no independent checker record exists for this form.
    """
    c2 = damped_cos2theta(a1, a2)
    r = angle_counting(c2, N)
    half = Bounds(r.lo / 2, r.hi / 2, r.width / 2, r.K, "angle/damped-counting")
    if to_q(a1) >= 0:
        return half
    return Bounds(
        Fraction(1, 2) - half.hi, Fraction(1, 2) - half.lo, half.width, half.K,
        "angle/damped-counting",
    )
