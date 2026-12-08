# SPDX-FileCopyrightText: 2026 Yaoharee Lahtee
# SPDX-License-Identifier: MIT

from fractions import Fraction as Q

import pytest

import rma.readout as readout
from rma import (
    decode,
    fold_word,
    identity,
    linear_sufficient,
    matrix,
    quadratic,
    query_basis,
    scalar_step,
    scale,
    vector,
)


def test_query_basis() -> None:
    h = matrix(((1, 0), (0, 0)))
    j = matrix(((0, 1), (1, 0)))
    k = matrix(((0, 0), (0, 1)))
    forms = (scale(0, h), h, scale(3, h), j, k)
    basis, c = query_basis(forms, 2)
    assert basis == (h, j, k)
    z = vector((2, -3))
    assert decode(c, tuple(quadratic(m, z) for m in basis)) == tuple(
        quadratic(m, z) for m in forms
    )
    assert query_basis((), 2) == ((), ())
    assert query_basis((scale(0, h),), 2) == ((), ((),))
    assert decode(((),), ()) == vector((0,))
    with pytest.raises(ValueError):
        decode(((1, 2),), vector((1,)))


def test_linear_sufficiency() -> None:
    h = matrix(((1, 0), (0, 0)))
    assert linear_sufficient(((1, 0), (2, 0)), (h,), 2)
    assert not linear_sufficient(((0, 1),), (h,), 2)
    assert not linear_sufficient((), (h,), 2)
    assert linear_sufficient((), (scale(0, h),), 2)
    assert linear_sufficient((), (), 2)
    with pytest.raises(ValueError):
        linear_sufficient(((1,),), (h,), 2)
    with pytest.raises(ValueError):
        query_basis((identity(3),), 2)
    with pytest.raises(ValueError):
        query_basis((), 0)


def test_rotation_query_dimension() -> None:
    a = scalar_step(2, Q(1, 4))
    b = scalar_step(2, Q(1, 2))
    p = fold_word(2, (a, b, a, b))
    assert len(query_basis(p.forms, 2)[0]) == 2
    c = scalar_step(1, Q(1, 2))
    r = fold_word(2, (a, b, c))
    assert len(query_basis(r.forms, 2)[0]) == 3


def test_defensive_invariant(monkeypatch: pytest.MonkeyPatch) -> None:
    # Fault injection only: force the coordinate solver to fail.
    monkeypatch.setattr(readout, "_coordinates", lambda rows, target: None)
    with pytest.raises(ArithmeticError):
        query_basis((identity(1),), 1)


def test_projection_dimension_mismatch_message() -> None:
    h = matrix(((1, 0), (0, 0)))
    with pytest.raises(ValueError, match="projection dimension mismatch"):
        linear_sufficient(((1,),), (h,), 2)
    with pytest.raises(ValueError, match="projection dimension mismatch"):
        linear_sufficient(((1, 0, 0),), (h,), 2)
