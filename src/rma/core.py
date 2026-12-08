# SPDX-FileCopyrightText: 2026 Yaoharee Lahtee
# SPDX-License-Identifier: MIT
"""RMA-C1.1–C4.4: finite rational operators and ordered records."""

from dataclasses import dataclass
from fractions import Fraction
from typing import Sequence

QInput = int | Fraction
Vector = tuple[Fraction, ...]
Matrix = tuple[Vector, ...]
Tape = Vector


def rational(value: QInput) -> Fraction:
    if type(value) not in (int, Fraction):
        raise TypeError("expected int or Fraction")
    return Fraction(value)


def vector(values: Sequence[QInput]) -> Vector:
    return tuple(rational(v) for v in values)


def matrix(rows: Sequence[Sequence[QInput]]) -> Matrix:
    result = tuple(vector(row) for row in rows)
    if not result or not result[0]:
        raise ValueError("matrix must be nonempty")
    if any(len(row) != len(result[0]) for row in result):
        raise ValueError("ragged matrix")
    return result


def identity(d: int) -> Matrix:
    if type(d) is not int or d < 1:
        raise ValueError("positive integer dimension required")
    return tuple(tuple(Fraction(i == j) for j in range(d)) for i in range(d))


def transpose(a: Matrix) -> Matrix:
    return tuple(zip(*matrix(a), strict=True))


def matmul(a: Matrix, b: Matrix) -> Matrix:
    a, b = matrix(a), matrix(b)
    if len(a[0]) != len(b):
        raise ValueError("incompatible matrix product")
    columns = transpose(b)
    return tuple(tuple(_dot(row, col) for col in columns) for row in a)


def _dot(a: Vector, b: Vector) -> Fraction:
    return sum((x * y for x, y in zip(a, b, strict=True)), Fraction(0))


def matvec(a: Matrix, z: Vector) -> Vector:
    a, z = matrix(a), vector(z)
    if len(a[0]) != len(z):
        raise ValueError("incompatible matrix/vector product")
    return tuple(_dot(row, z) for row in a)


def add(a: Matrix, b: Matrix) -> Matrix:
    a, b = matrix(a), matrix(b)
    if (len(a), len(a[0])) != (len(b), len(b[0])):
        raise ValueError("incompatible matrix sum")
    return tuple(
        tuple(x + y for x, y in zip(r, s, strict=True))
        for r, s in zip(a, b, strict=True)
    )


def scale(c: QInput, a: Matrix) -> Matrix:
    c = rational(c)
    return tuple(tuple(c * x for x in row) for row in matrix(a))


def pullback(a: Matrix, h: Matrix) -> Matrix:
    return matmul(matmul(transpose(a), h), a)


def quadratic(h: Matrix, z: Vector) -> Fraction:
    z = vector(z)
    return _dot(z, matvec(h, z))


@dataclass(frozen=True)
class Operator:
    """A fixed word's endpoint and ordered forms in initial coordinates."""

    a: Matrix
    forms: tuple[Matrix, ...] = ()

    def __post_init__(self) -> None:
        a = matrix(self.a)
        d = len(a)
        if len(a[0]) != d:
            raise ValueError("endpoint must be square")
        forms = tuple(matrix(h) for h in self.forms)
        for h in forms:
            if len(h) != d or len(h[0]) != d or h != transpose(h):
                raise ValueError("form must be symmetric and match dimension")
        object.__setattr__(self, "a", a)
        object.__setattr__(self, "forms", forms)

    @property
    def dimension(self) -> int:
        return len(self.a)

    def run(self, z: Vector, tape: Tape = ()) -> tuple[Vector, Tape]:
        z, tape = vector(z), vector(tape)
        endpoint = matvec(self.a, z)
        return endpoint, tape + tuple(quadratic(h, z) for h in self.forms)


def compose(p: Operator, q: Operator) -> Operator:
    """Execute p before q."""
    return Operator(
        matmul(q.a, p.a),
        p.forms + tuple(pullback(p.a, h) for h in q.forms),
    )


def aggregate(p: Operator) -> Matrix:
    result = scale(0, identity(p.dimension))
    for h in p.forms:
        result = add(result, h)
    return result


def equivalence(p: Operator, q: Operator) -> tuple[bool, bool, bool]:
    """Endpoint, aggregate and ordered equality, in that order."""
    same = p.a == q.a
    return same, same and aggregate(p) == aggregate(q), p == q


def change_basis(p: Operator, s: Matrix, inverse: Matrix) -> Operator:
    """Coordinates z = s*z_new; caller supplies a verified inverse."""
    i = identity(p.dimension)
    if matmul(s, inverse) != i or matmul(inverse, s) != i:
        raise ValueError("invalid coordinate inverse")
    return Operator(
        matmul(matmul(inverse, p.a), s),
        tuple(pullback(s, h) for h in p.forms),
    )
