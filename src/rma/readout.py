# SPDX-FileCopyrightText: 2026 Yaoharee Lahtee
# SPDX-License-Identifier: MIT
"""RMA-C5.7 and C6.1–C6.6: finite query spans and decoding."""

from fractions import Fraction
from typing import Sequence

from .core import Matrix, QInput, Vector, identity, matrix, transpose, vector


def _coordinates(rows: Sequence[Vector], target: Vector) -> Vector | None:
    """Solve sum(c_i*rows_i)=target; free coefficients are zero."""
    n = len(rows)
    work = [list(col) + [v] for col, v in zip(
        zip(*rows, strict=True) if rows else [()] * len(target),
        target, strict=True,
    )]
    pivots = []
    r = 0
    for c in range(n):
        pivot = next((i for i in range(r, len(work)) if work[i][c]), None)
        if pivot is None:
            continue
        work[r], work[pivot] = work[pivot], work[r]
        value = work[r][c]
        work[r] = [x / value for x in work[r]]
        for i in range(len(work)):
            if i != r and work[i][c]:
                factor = work[i][c]
                work[i] = [x - factor * y for x, y in zip(
                    work[i], work[r], strict=True,
                )]
        pivots.append(c)
        r += 1
    if any(not any(row[:-1]) and row[-1] for row in work):
        return None
    result = [Fraction(0)] * n
    for i, c in enumerate(pivots):
        result[c] = work[i][-1]
    return tuple(result)


def _forms(forms: Sequence[Matrix], d: int) -> tuple[Matrix, ...]:
    identity(d)
    result = tuple(matrix(h) for h in forms)
    for h in result:
        if len(h) != d or len(h[0]) != d or h != transpose(h):
            raise ValueError("invalid quadratic form")
    return result


def _flatten(h: Matrix) -> Vector:
    return tuple(
        h[i][j] if i == j else 2 * h[i][j]
        for i in range(len(h)) for j in range(i, len(h))
    )


def query_basis(
    forms: Sequence[Matrix], d: int,
) -> tuple[tuple[Matrix, ...], tuple[Vector, ...]]:
    """Select independent original forms; return their decoder rows."""
    forms = _forms(forms, d)
    basis = []
    rows: list[Vector] = []
    for h in forms:
        v = _flatten(h)
        if _coordinates(rows, v) is None:
            rows.append(v)
            basis.append(h)
    decoder = []
    for h in forms:
        c = _coordinates(rows, _flatten(h))
        if c is None:
            raise ArithmeticError("basis construction failed")
        decoder.append(c)
    return tuple(basis), tuple(decoder)


def decode(coefficients: Sequence[Sequence[QInput]], values: Vector) -> Vector:
    values = vector(values)
    return tuple(
        sum((a * b for a, b in zip(vector(row), values, strict=True)),
            Fraction(0))
        for row in coefficients
    )


def linear_sufficient(
    projection: Sequence[Sequence[QInput]], forms: Sequence[Matrix], d: int,
) -> bool:
    """Check every form row is in the projection row span."""
    forms = _forms(forms, d)
    rows = tuple(vector(row) for row in projection)
    if any(len(row) != d for row in rows):
        raise ValueError("projection dimension mismatch")
    return all(_coordinates(rows, row) is not None for h in forms for row in h)
