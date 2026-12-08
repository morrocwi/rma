# SPDX-FileCopyrightText: 2026 Yaoharee Lahtee
# SPDX-License-Identifier: MIT
"""RMA-C1.5 and C10.1–C10.4: finite words and supplied selectors."""

from typing import Callable, Sequence, TypeVar

from .core import Operator, Tape, Vector, compose, identity, vector

Context = TypeVar("Context")


def fold_word(d: int, word: Sequence[Operator]) -> Operator:
    p = Operator(identity(d))
    for step in word:
        p = compose(p, step)
    return p


def run_field(
    selector: Callable[[Vector, Tape, Context], Operator],
    contexts: Sequence[Context],
    seed: Vector,
    tape: Tape = (),
) -> tuple[Vector, Tape, tuple[Operator, ...]]:
    """Return the executed word, not a universal selector representation."""
    z, t = vector(seed), vector(tape)
    if not z:
        raise ValueError("nonempty state required")
    word = []
    for context in contexts:
        step = selector(z, t, context)
        if not isinstance(step, Operator) or step.dimension != len(z):
            raise ValueError("selector returned an invalid operator")
        z, t = step.run(z, t)
        word.append(step)
    return z, t, tuple(word)
