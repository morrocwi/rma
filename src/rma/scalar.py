# SPDX-FileCopyrightText: 2026 Yaoharee Lahtee
# SPDX-License-Identifier: MIT
"""RMA-C9.1–C9.7 and C7.1: restricted scalar Reader sector."""

from fractions import Fraction

from .core import Matrix, Operator, QInput, matrix, rational


def metric(k: QInput) -> Matrix:
    k = rational(k)
    if not 0 < k < 4:
        raise ValueError("declared scope requires 0 < k < 4")
    c = (k - 2) / 2
    return matrix(((1, c), (c, 1)))


def scalar_step(k: QInput, lam: QInput) -> Operator:
    k, lam = rational(k), rational(lam)
    metric(k)
    if not 0 <= lam < 1:
        raise ValueError("declared scope requires 0 <= lambda < 1")
    a = (2 - k) / (1 + lam)
    b = -(1 - lam) / (1 + lam)
    c = b - 1
    return Operator(
        matrix(((a, b), (1, 0))),
        (matrix(((lam * a * a, lam * a * c),
                 (lam * a * c, lam * c * c))),),
    )


def rotation_factor(lam: QInput) -> Fraction:
    lam = rational(lam)
    scalar_step(2, lam)
    return (1 - lam) / (1 + lam)
