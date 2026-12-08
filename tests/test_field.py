# SPDX-FileCopyrightText: 2026 Yaoharee Lahtee
# SPDX-License-Identifier: MIT

from fractions import Fraction as Q

import pytest

from rma import Operator, fold_word, identity, run_field, scalar_step, vector
from rma.core import Tape, Vector


def test_adaptive_field() -> None:
    quiet, loss = scalar_step(2, 0), scalar_step(2, Q(1, 2))

    def selector(z: Vector, t: Tape, context: int) -> Operator:
        return loss if t and t[-1] > context else quiet

    z = vector((1, 1))
    a = run_field(selector, (0, 0), z)
    b = run_field(selector, (0, 0), z, vector((1,)))
    assert a[2] != b[2]
    assert b[1][:1] == vector((1,))
    assert fold_word(2, b[2]).run(z, vector((1,))) == b[:2]
    assert run_field(selector, (), z) == (z, (), ())
    assert fold_word(2, ()) == Operator(identity(2))


def test_invalid_selector() -> None:
    def wrong(z: Vector, t: Tape, c: int) -> Operator:
        return Operator(identity(1))

    with pytest.raises(ValueError):
        run_field(wrong, (0,), vector((1, 2)))
    with pytest.raises(ValueError):
        run_field(wrong, (), ())


def test_invalid_selector_messages() -> None:
    def wrong_dim(z: Vector, t: Tape, c: int) -> Operator:
        return Operator(identity(1))

    def not_operator(z: Vector, t: Tape, c: int) -> Operator:
        return identity(2)  # type: ignore[return-value]

    with pytest.raises(ValueError, match="selector returned an invalid operator"):
        run_field(wrong_dim, (0,), vector((1, 2)))
    with pytest.raises(ValueError, match="selector returned an invalid operator"):
        run_field(not_operator, (0,), vector((1, 2)))
