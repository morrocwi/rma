# SPDX-FileCopyrightText: 2026 Yaoharee Lahtee
# SPDX-License-Identifier: MIT
"""Finite algebraic reconstruction of a Rogers-Ramanujan special value
(v1.2, finite_diagnostic): path-graph Laplacian records and one quartic.

The factorisations below are recomputed here with exact integers and
fractions and compared with the exact characteristic polynomials; they are
declared, not trusted. Every equation is NOT YET IN TOLEDO / PROPOSAL.

Honest framing: this is a representation using the known closed form, not a
derivation. The Rogers-Ramanujan value R(e^{-2 pi}) is taken from its
known closed form as an input; nothing here derives it. pi and e are never
eigenvalues of a finite rational matrix: they are reached only through the
rational brackets of `rma.constants`.
"""

from __future__ import annotations

from fractions import Fraction

from rma.contfrac import Poly, poly_mul
from rma.rotation import Matrix, charpoly

QUARTIC: Poly = tuple(Fraction(x) for x in (1, -2, -6, 2, 1))  # 1 - 2x - 6x^2 + 2x^3 + x^4
INTERVAL = (Fraction(9, 32), Fraction(2, 7))

# Factorisations of the charpolys, low degree first (checked against the exact
# characteristic polynomial in tests).
FACTORS = {
    4: [(0, 1), (-2, 1), (2, -4, 1)],
    5: [(0, 1), (5, -5, 1), (1, -3, 1)],
    10: [(0, 1), (-2, 1), (5, -5, 1), (1, -3, 1), (1, -12, 19, -8, 1)],
}


def path_laplacian(n: int) -> Matrix:
    """Laplacian of the path graph on n >= 2 vertices (diagonal 1, 2, ..., 2, 1)."""
    if type(n) is not int or n < 2:
        raise ValueError("n must be an int >= 2")
    rows = []
    for i in range(n):
        row = [0] * n
        row[i] = 1 if i in (0, n - 1) else 2
        if i > 0:
            row[i - 1] = -1
        if i < n - 1:
            row[i + 1] = -1
        rows.append(tuple(row))
    return tuple(rows)


def record(n: int, count: int) -> tuple[int, ...]:
    """T_k = e_1^T L^k e_1 for k < count (exact integers)."""
    lap = path_laplacian(n)
    v = [1] + [0] * (n - 1)
    out = []
    for _ in range(count):
        out.append(v[0])
        v = [sum(lap[i][j] * v[j] for j in range(n)) for i in range(n)]
    return tuple(out)


def factor_product(n: int) -> Poly:
    prod: Poly = (Fraction(1),)
    for f in FACTORS[n]:
        prod = poly_mul(prod, f)
    return prod


def seed_record(n: int, count: int = 10) -> dict:
    """Record, exact charpoly, and the check against the relayed factorisation."""
    cp = charpoly(path_laplacian(n))
    return {
        "n": n,
        "T": list(record(n, count)),
        "charpoly": [str(x) for x in cp],
        "factors": [list(f) for f in FACTORS[n]],
        "factorisation_matches": cp == factor_product(n),
    }


def poly_eval(p: Poly, x: Fraction) -> Fraction:
    acc = Fraction(0)
    for c in reversed(p):
        acc = acc * x + c
    return acc


def poly_derivative(p: Poly) -> Poly:
    return tuple(i * c for i, c in enumerate(p))[1:]


def poly_rem(a: Poly, b: Poly) -> Poly:
    """Remainder of a by b over Q (low degree first); b has a nonzero leading term."""
    r = list(a)
    while len(r) >= len(b):
        f = r[-1] / b[-1]
        shift = len(r) - len(b)
        for i, c in enumerate(b):
            r[shift + i] -= f * c
        r.pop()
    while len(r) > 1 and not r[-1]: r.pop()  # noqa: E701
    return tuple(r) if r else (Fraction(0),)


def sturm_chain(p: Poly) -> list[Poly]:
    chain = [p, poly_derivative(p)]
    while True:
        rem = poly_rem(chain[-2], chain[-1])
        if all(x == 0 for x in rem):
            return chain
        chain.append(tuple(-x for x in rem))


def _variations(chain: list[Poly], x: Fraction) -> int:
    signs = [v for v in (poly_eval(p, x) for p in chain) if v != 0]
    return sum((s < 0) != (t < 0) for s, t in zip(signs, signs[1:]))


def roots_in(p: Poly, a: Fraction, b: Fraction) -> int:
    """Number of distinct real roots in (a, b] by an exact Sturm sequence over Q."""
    chain = sturm_chain(p)
    return _variations(chain, a) - _variations(chain, b)


def bisect_root(p: Poly, lo: Fraction, hi: Fraction, steps: int) -> tuple[Fraction, Fraction]:
    """Halve an interval with a sign change of p; exact."""
    slo = poly_eval(p, lo) < 0
    for _ in range(steps):
        mid = (lo + hi) / 2
        if (poly_eval(p, mid) < 0) == slo:
            lo = mid
        else:
            hi = mid
    return lo, hi


def quartic_identity() -> bool:
    """x^4 + 2x^3 - 6x^2 - 2x + 1 = (1 - x^2)^2 - 2x(1 - x^2) - 4x^2.

    This is the elimination of phi (phi^2 = phi + 1, phi = (1 - r^2)/(2r), from
    (r + phi)^2 = phi + 2, the square of r + phi = sqrt((5 + sqrt5)/2)).
    """
    one_minus = (Fraction(1), Fraction(0), Fraction(-1))
    sq = poly_mul(one_minus, one_minus)
    mid = poly_mul((Fraction(0), Fraction(-2)), one_minus)
    tot = [s + (mid[i] if i < len(mid) else 0) for i, s in enumerate(sq)]
    tot[2] -= 4
    return tuple(tot) == QUARTIC


def isolate(steps: int = 40) -> dict:
    """The quartic has exactly one root in (9/32, 2/7]; refine it by bisection."""
    a, b = INTERVAL
    va, vb = poly_eval(QUARTIC, a), poly_eval(QUARTIC, b)
    lo, hi = bisect_root(QUARTIC, a, b, steps)
    return {
        "interval": (a, b),
        "sturm_roots": roots_in(QUARTIC, a, b),
        "sign_change": (va < 0) != (vb < 0),
        "refined": (lo, hi),
        "width": hi - lo,
        "identity": quartic_identity(),
    }
