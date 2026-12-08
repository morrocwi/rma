# SPDX-FileCopyrightText: 2026 Yaoharee Lahtee
# SPDX-License-Identifier: MIT
"""Explicit finite certificates for RMA-C5.1–C5.7 and C6.1–C6.6."""

from dataclasses import dataclass
from fractions import Fraction as Q
from typing import Sequence

from .core import Matrix, QInput, Vector, identity, quadratic, vector
from .readout import _coordinates, _flatten, _forms


@dataclass(frozen=True)
class Rect:
    """RMA-C5/C6: rational matrix including empty shapes."""

    rows: tuple[Vector, ...]
    cols: int

    def __post_init__(self) -> None:
        if type(self.cols) is not int or self.cols < 0:
            raise ValueError("invalid column count")
        rows = tuple(vector(row) for row in self.rows)
        if any(len(row) != self.cols for row in rows):
            raise ValueError("invalid row shape")
        object.__setattr__(self, "rows", rows)

    def mul(self, b: "Rect") -> "Rect":
        """Finite product, including zero inner dimension."""
        if self.cols != len(b.rows):
            raise ValueError("product shape")
        return Rect(tuple(tuple(sum((row[k]*b.rows[k][j]
                                     for k in range(self.cols)), Q(0))
                                for j in range(b.cols)) for row in self.rows), b.cols)

    def mv(self, z: Vector) -> Vector:
        """Finite readout, including empty query families."""
        z = vector(z)
        if len(z) != self.cols:
            raise ValueError("vector shape")
        return tuple(sum((a*b for a,b in zip(row,z,strict=True)), Q(0))
                     for row in self.rows)


def _eye(n: int) -> Rect:
    return Rect(tuple(tuple(Q(i == j) for j in range(n)) for i in range(n)), n)


def _zero(r: int, c: int) -> Rect:
    return Rect(tuple((Q(0),)*c for _ in range(r)), c)


@dataclass(frozen=True)
class BasisCertificate:
    """RMA-C6.4: W=L*B, B=R*W, B*J=I_r."""

    w: Rect
    b: Rect
    decoder: Rect
    r: Rect
    j: Rect

    def valid(self) -> bool:
        """Check all three certificate identities, fail on malformed shapes."""
        try:
            return (self.decoder.mul(self.b) == self.w
                    and self.r.mul(self.w) == self.b
                    and self.b.mul(self.j) == _eye(len(self.b.rows)))
        except ValueError:
            return False


def basis_certificate(w: Rect) -> BasisCertificate:
    """RMA-C6.6: construct a checked certificate, not a formal algorithm proof."""
    indices: list[int] = []
    rows: list[Vector] = []
    for i, row in enumerate(w.rows):
        if _coordinates(rows, row) is None:
            indices.append(i)
            rows.append(row)
    r, m, s = len(rows), len(w.rows), w.cols
    b = Rect(tuple(rows), s)
    l_rows = []
    for row in w.rows:
        c = _coordinates(rows, row)
        if c is None:
            raise ArithmeticError("span construction failed")
        l_rows.append(c)
    selection = Rect(tuple(tuple(Q(i == j) for j in range(m))
                           for i in indices), m)
    cols = tuple(tuple(row[j] for row in rows) for j in range(s))
    solutions = []
    for e in _eye(r).rows:
        x = _coordinates(cols, e)
        if x is None:
            raise ArithmeticError("right inverse construction failed")
        solutions.append(x)
    jmat = Rect(tuple(tuple(x[i] for x in solutions) for i in range(s)), r)
    cert = BasisCertificate(w, b, Rect(tuple(l_rows), r), selection, jmat)
    if not cert.valid():
        raise ArithmeticError("invalid basis certificate")
    return cert


def form_certificate(forms: Sequence[Matrix], d: int) -> BasisCertificate:
    """RMA-C6.1/C6.6: lexicographic quadratic coefficient rows."""
    fs = _forms(forms, d)
    return basis_certificate(Rect(tuple(_flatten(h) for h in fs), d*(d+1)//2))


def section(p: Rect) -> Rect:
    """O02/RMA-C5.1: produce D=J*R and verify P*D*P=P."""
    cert = basis_certificate(p)
    d = cert.j.mul(cert.r)
    if p.mul(d).mul(p) != p:
        raise ArithmeticError("section certificate failed")
    return d


def residual(p: Rect, d: Rect) -> Rect:
    """RMA-C5.1: N=I-DP, with supplied section checked."""
    if p.mul(d).mul(p) != p:
        raise ValueError("invalid section certificate")
    dp = d.mul(p)
    return Rect(tuple(tuple(Q(i == j)-dp.rows[i][j] for j in range(p.cols))
                      for i in range(p.cols)), p.cols)


def quadratic_decode(p: Rect, d: Rect, h: Matrix, y: Vector) -> Q:
    """RMA-C5.2/C5.5: decode only when H*N=0."""
    h = _forms((h,), p.cols)[0]
    if Rect(h, p.cols).mul(residual(p, d)) != _zero(p.cols, p.cols):
        raise ValueError("insufficient readout")
    return quadratic(h, d.mv(y))


def lift(z: Sequence[QInput]) -> Vector:
    """RMA-C6.1: finite quadratic coordinate lift."""
    z = vector(z)
    identity(len(z))
    return tuple(z[i]*z[j] for i in range(len(z)) for j in range(i,len(z)))


def witness_seeds(d: int) -> tuple[Vector, ...]:
    """RMA-C2.4/C6.3: finite identifying seeds."""
    e = identity(d)
    return e + tuple(tuple(a+b for a,b in zip(e[i],e[j],strict=True))
                     for i in range(d) for j in range(i+1,d))
