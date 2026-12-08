# SPDX-FileCopyrightText: 2026 Yaoharee Lahtee
# SPDX-License-Identifier: MIT
"""RMA-C12.1–C13.3: finite quotient admission and ordered replay."""

from dataclasses import dataclass
from typing import Sequence

from .core import Tape, Vector, vector


@dataclass(frozen=True)
class FiniteSystem:
    """Supplied finite transitions, observations and ordered append lists."""

    f: tuple[tuple[int, ...], ...]
    obs: tuple[Vector, ...]
    appends: tuple[tuple[Tape, ...], ...]

    def __post_init__(self) -> None:
        f = tuple(tuple(row) for row in self.f)
        n = len(f)
        if not n or not f[0]:
            raise ValueError("nonempty state/context carriers required")
        c = len(f[0])
        if any(len(row) != c or any(type(i) is not int or not 0 <= i < n
                                    for i in row) for row in f):
            raise ValueError("invalid transition table")
        obs = tuple(vector(row) for row in self.obs)
        a = tuple(tuple(vector(t) for t in row) for row in self.appends)
        if len(obs) != n or any(len(row) != len(obs[0]) for row in obs):
            raise ValueError("invalid readout table")
        if len(a) != n or any(len(row) != c for row in a):
            raise ValueError("invalid append table")
        object.__setattr__(self, "f", f)
        object.__setattr__(self, "obs", obs)
        object.__setattr__(self, "appends", a)

    def run(self, initial: int, contexts: Sequence[int], tape: Tape = ()) -> tuple[
        tuple[int, ...], tuple[Vector, ...], tuple[Tape, ...]
    ]:
        """RMA-C12.2/C13.2: include initial and every finite prefix."""
        if type(initial) is not int or not 0 <= initial < len(self.f):
            raise ValueError("invalid initial index")
        i, t = initial, vector(tape)
        states, observations, tapes = [i], [self.obs[i]], [t]
        for c in contexts:
            if type(c) is not int or not 0 <= c < len(self.f[0]):
                raise ValueError("invalid context index")
            t = t + self.appends[i][c]
            i = self.f[i][c]
            states.append(i)
            observations.append(self.obs[i])
            tapes.append(t)
        return tuple(states), tuple(observations), tuple(tapes)


@dataclass(frozen=True)
class Refusal:
    """RMA-C12.3/C13.3: concrete conflicting pair and index."""

    kind: str
    i: int
    other: int
    index: int


def admit(system: FiniteSystem, labels: Sequence[int], reps: Sequence[int],
          *, ordered: bool = True) -> FiniteSystem | Refusal:
    """RMA-C12.1/C13.1: exhaustive finite certificate scan.

    With ordered=False the quotient has empty append outputs by design;
    only states and observations may be replayed in that mode.
    """
    q, rep = tuple(labels), tuple(reps)
    n, r = len(system.f), len(rep)
    if len(q) != n or not r or any(type(i) is not int or not 0 <= i < r for i in q):
        raise ValueError("invalid quotient labels")
    if any(type(i) is not int or not 0 <= i < n or q[i] != a
           for a,i in enumerate(rep)):
        raise ValueError("invalid representative certificate")
    for i in range(n):
        j = rep[q[i]]
        for c in range(len(system.f[0])):
            if q[system.f[i][c]] != q[system.f[j][c]]:
                return Refusal("transition", i, j, c)
            if ordered and system.appends[i][c] != system.appends[j][c]:
                return Refusal("append", i, j, c)
        for k in range(len(system.obs[i])):
            if system.obs[i][k] != system.obs[j][k]:
                return Refusal("observation", i, j, k)
    return FiniteSystem(tuple(tuple(q[j] for j in system.f[i]) for i in rep),
                        tuple(system.obs[i] for i in rep),
                        tuple(system.appends[i] if ordered else ((),)*len(system.f[0])
                              for i in rep))
