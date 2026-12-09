# SPDX-FileCopyrightText: 2026 Yaoharee Lahtee
# SPDX-License-Identifier: MIT
"""Finite continued fractions and J-fractions of a finite moment record (v1.2).

Everything is exact `fractions.Fraction`. Nothing here uses a root or a decimal
approximation: every statement is about the finite input that was given.
Equations below are NOT YET IN TOLEDO / PROPOSAL; the parent for the companion
step [[a, b], [1, 0]] is RMA C1, ordered composition (docs/BRIDGE_CF.md).

Convention (stated once). A finite continued fraction is

    c_K = a_0 + b_1/(a_1 + b_2/(a_2 + ... + b_K/a_K)),

with `a` = (a_0, ..., a_K) and `b` = (b_1, ..., b_K). Let M_k = [[a_k, b_k],
[1, 0]]. The column (p_k, p_{k-1}) is M_k applied to (p_{k-1}, p_{k-2}), and
the same for q, so W_k = M_k W_{k-1} with W_0 = [[a_0, 1], [1, 0]].
"""

from __future__ import annotations

from collections.abc import Sequence
from dataclasses import dataclass
from fractions import Fraction

Poly = tuple[Fraction, ...]


class ContFracError(Exception):
    """Base of the typed refusals; `.reason` carries the readable reason."""

    def __init__(self, reason: str) -> None:
        super().__init__(reason)
        self.reason = reason


class ContFracTypeError(ContFracError, TypeError):
    """An entry is not an int or a Fraction (bool, str, None, ... refused)."""


class ContFracValueError(ContFracError, ValueError):
    """A shape or range problem in the input."""


class ContFracZeroDenominator(ContFracError, ArithmeticError):
    """A partial denominator or a tail is zero."""


def to_q(x: object) -> Fraction:
    if type(x) not in (int, Fraction):
        raise ContFracTypeError(f"expected int or Fraction, got {type(x).__name__}")
    return Fraction(x)


def _qs(seq: object, name: str) -> tuple[Fraction, ...]:
    if not isinstance(seq, (list, tuple)):
        raise ContFracTypeError(f"{name} must be a list or tuple")
    return tuple(to_q(x) for x in seq)


def _text(x: Fraction) -> str:
    return str(x)


# ---------------------------------------------------------------- finite CF


@dataclass(frozen=True)
class CFResult:
    """Convergents c_0..c_K of a finite continued fraction, with exact data."""

    a: tuple[Fraction, ...]
    b: tuple[Fraction, ...]
    p: tuple[Fraction, ...]
    q: tuple[Fraction, ...]
    convergents: tuple[Fraction, ...]
    diffs: tuple[Fraction, ...]  # c_k - c_{k-1}, k = 1..K, direct subtraction
    diffs_relation: tuple[Fraction, ...]  # same, by the determinant relation
    cross: tuple[Fraction, ...]  # p_k q_{k-1} - p_{k-1} q_k, k = 1..K
    bits: tuple[int, ...]  # bit length of the denominator of c_k

    @property
    def K(self) -> int:
        return len(self.a) - 1


def _check_cf_input(a: object, b: object) -> tuple[tuple, tuple]:
    av, bv = _qs(a, "a"), _qs(b, "b")
    if not av:
        raise ContFracValueError("a must be nonempty")
    if len(bv) != len(av) - 1:
        raise ContFracValueError("need len(b) == len(a) - 1")
    return av, bv


def _mul2(m, w):
    return (
        (m[0][0] * w[0][0] + m[0][1] * w[1][0], m[0][0] * w[0][1] + m[0][1] * w[1][1]),
        (m[1][0] * w[0][0] + m[1][1] * w[1][0], m[1][0] * w[0][1] + m[1][1] * w[1][1]),
    )


def convergents_matrix(a: Sequence, b: Sequence):
    """Matrix route. Returns (p, q, det_W) with det_W[k] = det W_k.

    W_k = M_k ... M_1 W_0, so det W_k = det W_0 * prod(-b_j) = -prod(-b_j).
    Refuses when some q_k (k >= 1) is zero.
    """
    av, bv = _check_cf_input(a, b)
    one, zero = Fraction(1), Fraction(0)
    w = ((av[0], one), (one, zero))  # rows (p_0, q_0), (p_-1, q_-1)
    ps, qs, dets = [w[0][0]], [w[0][1]], [w[0][0] * w[1][1] - w[0][1] * w[1][0]]
    for k in range(1, len(av)):
        w = _mul2(((av[k], bv[k - 1]), (one, zero)), w)
        if w[0][1] == 0:
            raise ContFracZeroDenominator(f"q_{k} = 0")
        ps.append(w[0][0])
        qs.append(w[0][1])
        dets.append(w[0][0] * w[1][1] - w[0][1] * w[1][0])
    return tuple(ps), tuple(qs), tuple(dets)


def convergent_backward(a: Sequence, b: Sequence, k: int) -> Fraction:
    """Independent route: nested evaluation of c_k from the inside out."""
    av, bv = _check_cf_input(a, b)
    if type(k) is not int or not 0 <= k < len(av):
        raise ContFracValueError("k out of range")
    t = av[k]
    for j in range(k, 0, -1):
        if t == 0:
            raise ContFracZeroDenominator(f"tail t_{j} = 0")
        t = av[j - 1] + bv[j - 1] / t
    return t


def convergents(a: Sequence, b: Sequence) -> CFResult:
    """All convergents by both routes; the routes must agree."""
    av, bv = _check_cf_input(a, b)
    ps, qs, dets = convergents_matrix(av, bv)
    cs = tuple(convergent_backward(av, bv, k) for k in range(len(av)))
    for k, c in enumerate(cs):
        if c != ps[k] / qs[k]:
            raise ContFracError(f"routes disagree at k={k}")
    diffs = tuple(cs[k] - cs[k - 1] for k in range(1, len(cs)))
    cross = tuple(ps[k] * qs[k - 1] - ps[k - 1] * qs[k] for k in range(1, len(cs)))
    rel = []
    prod = Fraction(1)
    for k in range(1, len(cs)):
        prod *= bv[k - 1]
        sign = 1 if (k + 1) % 2 == 0 else -1
        rel.append(sign * prod / (qs[k] * qs[k - 1]))
        if cross[k - 1] != sign * prod or dets[k] != cross[k - 1]:
            raise ContFracError(f"determinant relation fails at k={k}")
    return CFResult(
        av, bv, ps, qs, cs, diffs, tuple(rel), cross,
        tuple(c.denominator.bit_length() for c in cs),
    )


def horizon_rows(res: CFResult) -> list[tuple[int, Fraction, Fraction | None, int]]:
    """Rows (k, c_k, c_k - c_{k-1}, denominator bits) for the finite horizon."""
    return [
        (k, res.convergents[k], res.diffs[k - 1] if k else None, res.bits[k])
        for k in range(len(res.convergents))
    ]


def cf_certificate(a: Sequence, b: Sequence) -> dict:
    """JSON-ready record for checker/check_contfrac.py."""
    r = convergents(a, b)
    return {
        "kind": "cf",
        "label": "finite_diagnostic",
        "K": r.K,
        "a": [_text(x) for x in r.a],
        "b": [_text(x) for x in r.b],
        "p": [_text(x) for x in r.p],
        "q": [_text(x) for x in r.q],
        "convergents": [_text(x) for x in r.convergents],
        "diffs": [_text(x) for x in r.diffs],
        "bits": list(r.bits),
    }


# ----------------------------------------------------------------- Hankel


def determinant(rows: Sequence[Sequence[Fraction]]) -> Fraction:
    """Exact determinant (Gauss over Q with row swaps)."""
    m = [list(map(to_q, r)) for r in rows]
    n = len(m)
    if any(len(r) != n for r in m):
        raise ContFracValueError("determinant needs a square matrix")
    det = Fraction(1)
    for c in range(n):
        piv = next((r for r in range(c, n) if m[r][c] != 0), None)
        if piv is None:
            return Fraction(0)
        if piv != c:
            m[c], m[piv] = m[piv], m[c]
            det = -det
        det *= m[c][c]
        for r in range(c + 1, n):
            f = m[r][c] / m[c][c]
            for j in range(c, n):
                m[r][j] -= f * m[c][j]
    return det


def hankel_determinant(moments: Sequence, n: int, shift: int = 0) -> Fraction:
    """det (m_{i+j+shift}), 0 <= i, j < n; n = 0 gives 1."""
    m = _qs(moments, "moments")
    if type(n) is not int or n < 0 or (n > 0 and 2 * n - 2 + shift > len(m) - 1):
        raise ContFracValueError("record too short for this Hankel determinant")
    return determinant([[m[i + j + shift] for j in range(n)] for i in range(n)])


# ---------------------------------------------------------------- J-fraction


@dataclass(frozen=True)
class Termination:
    """The algorithm stopped because H_{level+1} = 0 (the witness)."""

    level: int
    witness: str


@dataclass(frozen=True)
class JFraction:
    """J-fraction data fixed by a finite moment record.

    Fixed by the record: alpha_0..alpha_{len(alpha)-1}, beta_1..beta_{len(beta)}.
    Anything beyond is a declared truncation, never a prediction.
    """

    moments: tuple[Fraction, ...]
    mu0: Fraction
    alpha: tuple[Fraction, ...]
    beta: tuple[Fraction, ...]
    hankel: tuple[Fraction, ...]  # H_1.. for every level reached
    termination: Termination | None
    dangling_beta: bool  # odd record: last moment fixes beta_n but not alpha_n

    def jacobi(self) -> tuple[tuple[Fraction, ...], ...]:
        return jacobi_matrix(self.alpha, self.beta)


def jfraction(moments: Sequence) -> JFraction:
    """Chebyshev/Stieltjes algorithm over Q on the finite record m_0..m_{N-1}."""
    m = _qs(moments, "moments")
    n = len(m)
    if n == 0:
        raise ContFracValueError("moment record is empty")
    prev2 = [Fraction(0)] * n  # sigma_{-1, l}
    prev = list(m)  # sigma_{0, l}
    alpha: list[Fraction] = []
    beta: list[Fraction] = []
    hankel: list[Fraction] = []
    term = None
    dangling = False
    prod = Fraction(1)
    prev_skk = Fraction(1)
    k = 0
    while 2 * k <= n - 1:
        if k == 0:
            row = prev
        else:
            b_prev = beta[k - 2] if k >= 2 else Fraction(0)
            row = [Fraction(0)] * n
            for ell in range(k, n - k):
                row[ell] = prev[ell + 1] - alpha[k - 1] * prev[ell] - b_prev * prev2[ell]
        skk = row[k]
        if skk == 0:
            hankel.append(Fraction(0))
            term = Termination(k, f"H_{k + 1} = 0 (sigma_{k},{k} = 0)")
            break
        prod *= skk
        hankel.append(prod)
        if k >= 1:
            beta.append(skk / prev_skk)
        if 2 * k + 2 > n:
            dangling = k >= 1
            break
        a_k = row[k + 1] / skk - (prev[k] / prev[k - 1] if k >= 1 else 0)
        alpha.append(a_k)
        prev2, prev, prev_skk = prev, row, skk
        k += 1
    return JFraction(
        m, m[0], tuple(alpha), tuple(beta), tuple(hankel), term, dangling
    )


def jacobi_matrix(alpha: Sequence, beta: Sequence) -> tuple[tuple[Fraction, ...], ...]:
    """Rational tridiagonal form: diagonal alpha, superdiagonal 1, subdiagonal beta.

    No square root: the symmetric form with roots of beta is refused (not in Q).
    """
    al, be = _qs(alpha, "alpha"), _qs(beta, "beta")
    n = len(al)
    if n == 0 or len(be) not in (n - 1, n):
        raise ContFracValueError("need len(beta) in (len(alpha)-1, len(alpha))")
    rows = []
    for i in range(n):
        row = [Fraction(0)] * n
        row[i] = al[i]
        if i + 1 < n:
            row[i + 1] = Fraction(1)
        if i >= 1:
            row[i - 1] = be[i - 1]
        rows.append(tuple(row))
    return tuple(rows)


def moments_from_jfraction(
    mu0: object, alpha: Sequence, beta: Sequence, count: int
) -> tuple[Fraction, ...]:
    """m_j = mu0 * (T^j)_{00} for j < count (Motzkin-path weights).

    Any alpha beyond the given list is the declared truncation alpha = 0; it
    only matters for indices that reach a level whose alpha was not given.
    """
    mu = to_q(mu0)
    al, be = _qs(alpha, "alpha"), _qs(beta, "beta")
    if type(count) is not int or count < 0:
        raise ContFracValueError("count must be a nonnegative int")
    size = max(len(al), len(be) + 1)
    v = [Fraction(1)] + [Fraction(0)] * (size - 1)
    out = []
    for _ in range(count):
        out.append(mu * v[0])
        nv = [Fraction(0)] * size
        for i in range(size):
            if i < len(al):
                nv[i] += al[i] * v[i]
            if i + 1 < size:
                nv[i] += v[i + 1]
            if i >= 1:
                nv[i] += be[i - 1] * v[i - 1]
        v = nv
    return tuple(out)


def fixed_count(jf: JFraction) -> int:
    """How many leading moments the J-fraction data fixes: all of them, or
    m_0..m_{2L} when the algorithm stopped at level L (alpha_L is unknown)."""
    n = len(jf.moments)
    return n if jf.termination is None else 2 * jf.termination.level + 1


def check_moments(jf: JFraction) -> tuple[int, ...]:
    """Indices (among the fixed ones) where the series differs from the record."""
    cnt = fixed_count(jf)
    got = moments_from_jfraction(jf.mu0, jf.alpha, jf.beta, cnt)
    return tuple(i for i, (x, y) in enumerate(zip(got, jf.moments)) if x != y)


def hankel_relation(jf: JFraction) -> tuple[tuple[int, Fraction, Fraction], ...]:
    """Rows (n, H_n by Gauss, mu0^n prod beta_i^(n-i)); equal on every row."""
    be = jf.beta + ((Fraction(0),) if jf.termination and jf.termination.level else ())
    rows = []
    for n in range(1, len(jf.hankel) + 1):
        want = jf.mu0**n
        for i in range(1, n):
            want *= be[i - 1] ** (n - i)
        rows.append((n, hankel_determinant(jf.moments, n), want))
    return tuple(rows)


def declared_continuation(jf: JFraction, declared_beta: Sequence, count: int) -> dict:
    """Series values past the record under DECLARED beta (alpha pad = 0).

    Label: declared_truncation. These are values of the truncated J-fraction,
    not a prediction of the record: the record does not fix them.
    """
    extra = _qs(declared_beta, "declared_beta")
    n = len(jf.moments)
    vals = moments_from_jfraction(jf.mu0, jf.alpha, jf.beta + extra, n + count)
    return {
        "label": "declared_truncation",
        "declared_beta": [_text(x) for x in extra],
        "alpha_pad": "0",
        "first_index": n,
        "values": [_text(x) for x in vals[n:]],
    }


def jfraction_certificate(moments: Sequence, continuation: dict | None = None) -> dict:
    jf = jfraction(moments)
    cert = {
        "kind": "jfraction",
        "label": "finite_diagnostic",
        "moments": [_text(x) for x in jf.moments],
        "mu0": _text(jf.mu0),
        "alpha": [_text(x) for x in jf.alpha],
        "beta": [_text(x) for x in jf.beta],
        "hankel": [_text(x) for x in jf.hankel],
        "termination": jf.termination.level if jf.termination else None,
        "dangling_beta": jf.dangling_beta,
        "fixed": fixed_count(jf),
        "series": [
            _text(x)
            for x in moments_from_jfraction(
                jf.mu0, jf.alpha, jf.beta, fixed_count(jf)
            )
        ],
    }
    if continuation is not None:
        cert["continuation"] = continuation
    return cert


# -------------------------------------------------------------- polynomials


def poly_mul(p: Sequence, r: Sequence) -> Poly:
    pp, rr = _qs(p, "p"), _qs(r, "r")
    out = [Fraction(0)] * (len(pp) + len(rr) - 1)
    for i, x in enumerate(pp):
        for j, y in enumerate(rr):
            out[i + j] += x * y
    return tuple(out)


def poly_recurrence(alpha: Sequence, beta: Sequence, n: int) -> Poly:
    """Monic P_n, low degree first: P_{k+1} = (x - alpha_k) P_k - beta_k P_{k-1}."""
    al, be = _qs(alpha, "alpha"), _qs(beta, "beta")
    if type(n) is not int or n < 0 or n > len(al) or n - 1 > len(be):
        raise ContFracValueError("n beyond the fixed levels")
    p_prev: Poly = (Fraction(0),)
    p_cur: Poly = (Fraction(1),)
    for k in range(n):
        shifted = (Fraction(0),) + p_cur
        base = p_cur + (Fraction(0),)
        nxt = [s - al[k] * c for s, c in zip(shifted, base)]
        if k >= 1:
            pad = p_prev + (Fraction(0),) * (len(nxt) - len(p_prev))
            nxt = [x - be[k - 1] * y for x, y in zip(nxt, pad)]
        p_prev, p_cur = p_cur, tuple(nxt)
    return p_cur


def poly_hankel(moments: Sequence, n: int) -> Poly:
    """Monic P_n by the Hankel-determinant formula (needs m_0..m_{2n-1}).

    P_n(x) = det [[m_0..m_n], ..., [m_{n-1}..m_{2n-1}], [1, x, .., x^n]] / H_n.
    """
    m = _qs(moments, "moments")
    if type(n) is not int or n < 1 or 2 * n > len(m):
        raise ContFracValueError("record too short for this polynomial")
    h = hankel_determinant(m, n)
    if h == 0:
        raise ContFracZeroDenominator(f"H_{n} = 0")
    coeffs = []
    for j in range(n + 1):
        rows = [[m[i + c] for c in range(n + 1) if c != j] for i in range(n)]
        sign = -1 if (n + j) % 2 else 1
        coeffs.append(sign * determinant(rows) / h)
    return tuple(coeffs)


# ------------------------------------------------------- Rogers-Ramanujan


def rr_cf(q: object, K: int) -> CFResult:
    """Finite part 1/(1 + q/(1 + q^2/(... + q^K/1))), K >= 0, exact at rational q.

    a = (0, 1, ..., 1) with K+2 entries, b = (1, q, ..., q^K). The convergent
    c_{K+1} of this record is the finite part with K powers. The prefactor
    q^(1/5) is NOT part of it: see rr_prefactor_hold.
    """
    qq = to_q(q)
    if type(K) is not int or K < 0:
        raise ContFracValueError("K must be a nonnegative int")
    a = (0,) + (1,) * (K + 1)
    b = (Fraction(1),) + tuple(qq**j for j in range(1, K + 1))
    return convergents(a, b)


def rr_prefactor_hold() -> dict:
    """q^(1/5) is a non-rational power: a HOLD record, with no value."""
    return {"prefactor": "q^(1/5)", "status": "HOLD", "value": None}


def _s_mul(x: list, y: list, deg: int) -> list:
    out = [Fraction(0)] * (deg + 1)
    for i, u in enumerate(x):
        if u:
            for j, v in enumerate(y):
                if i + j > deg:
                    break
                out[i + j] += u * v
    return out


def _s_inv(x: list, deg: int) -> list:
    if x[0] != 1:
        raise ContFracValueError("series needs constant term 1")
    out = [Fraction(1)] + [Fraction(0)] * deg
    for n in range(1, deg + 1):
        out[n] = -sum(x[i] * out[n - i] for i in range(1, min(n, len(x) - 1) + 1))
    return out


def rr_series_compare(K: int, deg: int) -> dict:
    """Formal q-series (degree <= deg) of the finite part vs truncated H(q)/G(q).

    G = sum q^(n^2)/(q;q)_n, H = sum q^(n^2+n)/(q;q)_n, truncated at deg.
    Returns the first power at which the two series differ (None if none <= deg).
    """
    if type(K) is not int or K < 0 or type(deg) is not int or deg < 1:
        raise ContFracValueError("bad K or deg")
    one = Fraction(1)

    t = [one] + [Fraction(0)] * deg  # tail t_{K+1} = 1
    for j in range(K, 0, -1):  # t_j = 1 + q^j / t_{j+1}
        inv = _s_inv(t, deg)
        sh = [Fraction(0)] * j + inv[: deg + 1 - j] if j <= deg else [Fraction(0)] * (deg + 1)
        t = [(one if i == 0 else Fraction(0)) + sh[i] for i in range(deg + 1)]
    finite = _s_inv(t, deg)  # c = 1 / t_1  (b_1 = 1)
    g = [Fraction(0)] * (deg + 1)
    h = [Fraction(0)] * (deg + 1)
    n = 0
    while n * n <= deg:
        poch = [one] + [Fraction(0)] * deg  # 1/(q;q)_n
        for i in range(1, n + 1):
            geo = [one if (c % i == 0) else Fraction(0) for c in range(deg + 1)]
            poch = _s_mul(poch, geo, deg)
        for target, shift in ((g, n * n), (h, n * n + n)):
            for c in range(deg + 1 - shift):
                target[c + shift] += poch[c]
        n += 1
    ratio = _s_mul(h, _s_inv(g, deg), deg)
    first = next((i for i in range(deg + 1) if finite[i] != ratio[i]), None)
    return {
        "K": K,
        "deg": deg,
        "first_difference": first,
        "finite_series": [int(x) for x in finite],
        "comparator_series": [int(x) for x in ratio],
    }
