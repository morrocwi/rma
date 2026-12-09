# SPDX-FileCopyrightText: 2026 Yaoharee Lahtee
# SPDX-License-Identifier: MIT
"""Exact decimal ingestion and MATPOWER case-file reading (v1.1).

Decimal text goes straight to an exact Fraction. No float is created on this
path. Anything that is not a plain decimal string is refused with a reason.
NOT YET IN TOLEDO / PROPOSAL: this is input handling, not an RMA theorem.
"""

import re
from dataclasses import dataclass
from fractions import Fraction

_DECIMAL = re.compile(
    r"(?P<sign>[+-]?)(?:(?P<int>[0-9]+)(?:\.(?P<frac>[0-9]*))?|\.(?P<only>[0-9]+))"
    r"(?:[eE](?P<exp>[+-]?[0-9]+))?"
)
_MAX_EXP = 1000


class IngestError(ValueError):
    """Refusal with a machine-readable reason."""

    def __init__(self, reason: str, detail: str = "") -> None:
        super().__init__(f"{reason}: {detail}" if detail else reason)
        self.reason = reason


def _split(text: object) -> tuple[bool, int, int]:
    """Return (negative, digits-as-int, power-of-ten exponent)."""
    if type(text) is not str:
        raise IngestError("not-a-string", type(text).__name__)
    if not text:
        raise IngestError("empty")
    low = text.lower()
    if "nan" in low or "inf" in low:
        raise IngestError("nan-or-inf", text)
    if "x" in low:
        raise IngestError("hex", text)
    m = _DECIMAL.fullmatch(text)
    if m is None:
        raise IngestError("malformed", text)
    whole = m["int"] if m["int"] is not None else ""
    frac = m["frac"] if m["frac"] is not None else (m["only"] or "")
    exp = int(m["exp"]) if m["exp"] else 0
    if abs(exp) > _MAX_EXP:
        raise IngestError("exponent-too-large", text)
    return m["sign"] == "-", int(whole + frac), exp - len(frac)


def parse_decimal(text: str) -> Fraction:
    """Exact value of a decimal string (sign, point, exponent allowed)."""
    neg, digits, e10 = _split(text)
    value = Fraction(digits * 10**e10) if e10 >= 0 else Fraction(digits, 10**-e10)
    return -value if neg else value


def canonical_decimal(text: str) -> str:
    """Canonical text of the same number, by digit-string rules only."""
    neg, digits, e10 = _split(text)
    if digits == 0:
        return "0"
    s = str(digits)
    if e10 >= 0:
        s += "0" * e10
    else:
        k = -e10
        s = s.rjust(k + 1, "0")
        s = (s[:-k] + "." + s[-k:]).rstrip("0").rstrip(".")
    return ("-" if neg else "") + s


def render_decimal(value: Fraction) -> str:
    """Canonical decimal text of a Fraction; refuses non-terminating ones."""
    if type(value) is not Fraction:
        raise IngestError("not-a-fraction", type(value).__name__)
    den = value.denominator
    k2 = k5 = 0
    while den % 2 == 0:
        den //= 2
        k2 += 1
    while den % 5 == 0:
        den //= 5
        k5 += 1
    if den != 1:
        raise IngestError("non-terminating", str(value))
    k = max(k2, k5)
    return canonical_decimal(f"{(value * 10**k).numerator}e-{k}")


@dataclass(frozen=True)
class Branch:
    f: int
    t: int
    r: Fraction
    x: Fraction
    b: Fraction
    tap: Fraction


@dataclass(frozen=True)
class Case:
    base_mva: Fraction
    buses: tuple[int, ...]
    pd: tuple[Fraction, ...]
    qd: tuple[Fraction, ...]
    gs: tuple[Fraction, ...]
    bs: tuple[Fraction, ...]
    gen_buses: tuple[int, ...]
    branches: tuple[Branch, ...]
    skipped_out_of_service: int = 0


def _strip_comments(text: str) -> str:
    return "\n".join(line.split("%", 1)[0] for line in text.splitlines())


def _block(clean: str, name: str) -> list[list[str]]:
    m = re.search(rf"mpc\.{name}\s*=\s*\[(.*?)\];", clean, re.S)
    if m is None:
        raise IngestError("missing-block", name)
    rows = [r.split() for r in m[1].replace(";", "\n").splitlines()]
    return [r for r in rows if r]


def _int(token: str) -> int:
    if not token.isdigit():
        raise IngestError("bad-index", token)
    return int(token)


def parse_case(text: str) -> Case:
    """Read a MATPOWER v2 case file. Phase shifters (angle != 0) are refused."""
    clean = _strip_comments(text)
    m = re.search(r"mpc\.baseMVA\s*=\s*([^;\s]+)\s*;", clean)
    if m is None:
        raise IngestError("missing-block", "baseMVA")
    base = parse_decimal(m[1])
    if base <= 0:
        raise IngestError("bad-base", m[1])
    bus = _block(clean, "bus")
    gen = _block(clean, "gen")
    br = _block(clean, "branch")
    if any(len(r) < 6 for r in bus) or any(len(r) < 11 for r in br):
        raise IngestError("short-row", "bus or branch")
    ids = tuple(_int(r[0]) for r in bus)
    if len(set(ids)) != len(ids):
        raise IngestError("duplicate-bus")
    branches = []
    skipped = 0
    for r in br:
        if parse_decimal(r[9]) != 0:
            raise IngestError("phase-shift-refused", f"angle {r[9]} (degrees)")
        if parse_decimal(r[10]) == 0:
            skipped += 1
            continue
        f, t = _int(r[0]), _int(r[1])
        if f not in ids or t not in ids or f == t:
            raise IngestError("bad-branch-end", f"{f}-{t}")
        rr, xx, tap = parse_decimal(r[2]), parse_decimal(r[3]), parse_decimal(r[8])
        if rr == 0 and xx == 0:
            raise IngestError("zero-impedance-branch", f"{f}-{t}")
        branches.append(Branch(f, t, rr, xx, parse_decimal(r[4]),
                               tap if tap != 0 else Fraction(1)))
    return Case(
        base, ids,
        tuple(parse_decimal(r[2]) for r in bus),
        tuple(parse_decimal(r[3]) for r in bus),
        tuple(parse_decimal(r[4]) for r in bus),
        tuple(parse_decimal(r[5]) for r in bus),
        tuple(sorted({_int(r[0]) for r in gen})), tuple(branches), skipped,
    )
