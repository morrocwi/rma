# SPDX-FileCopyrightText: 2026 Yaoharee Lahtee
# SPDX-License-Identifier: MIT

import random
import re
from fractions import Fraction as Q
from pathlib import Path

import pytest

from rma.ingest import (
    IngestError,
    canonical_decimal,
    parse_case,
    parse_decimal,
    render_decimal,
)

ROOT = Path(__file__).resolve().parents[1]
FLT = float(Q(3, 2))  # a runtime float, built without a float literal

TOY = """function mpc = toy
% comment line
mpc.version = '2';
mpc.baseMVA = 100;
mpc.bus = [
\t1\t3\t0\t0\t0\t0\t1\t1.06\t0\t0\t1\t1.06\t0.94;
\t2\t1\t10\t5\t0\t0\t1\t1\t0\t0\t1\t1.06\t0.94;
\t3\t1\t0\t0\t0.5\t1\t1\t1\t0\t0\t1\t1.06\t0.94;
\t4\t1\t7\t2\t0\t0\t1\t1\t0\t0\t1\t1.06\t0.94;
];
mpc.gen = [
\t1\t10\t0\t10\t0\t1.06\t100\t1\t20\t0;
];
mpc.branch = [
\t1\t2\t0.02\t0.06\t0.05\t0\t0\t0\t0\t0\t1\t-360\t360;
\t2\t3\t0.05\t0.20\t0.04\t0\t0\t0\t0.95\t0\t1\t-360\t360;
\t3\t4\t0\t0.20\t0\t0\t0\t0\t0\t0\t1\t-360\t360;
\t1\t3\t0.05\t0.20\t0\t0\t0\t0\t0\t0\t0\t-360\t360;
\t1\t4\t0.1\t0.4\t0\t0\t0\t0\t0\t0\t1\t-360\t360;
];
"""


def test_toy_case_reads_exactly():
    c = parse_case(TOY)
    assert c.base_mva == 100 and c.buses == (1, 2, 3, 4)
    assert c.gen_buses == (1,) and len(c.branches) == 4
    assert c.skipped_out_of_service == 1
    assert c.branches[1].tap == Q(95, 100) and c.branches[0].tap == 1
    assert c.branches[0].b == Q(5, 100) and c.gs[2] == Q(1, 2)


@pytest.mark.parametrize("bad, reason", [
    (FLT, "not-a-string"), (True, "not-a-string"), (None, "not-a-string"),
    ("", "empty"), ("nan", "nan-or-inf"), ("-inf", "nan-or-inf"),
    ("Infinity", "nan-or-inf"), ("0x1F", "hex"), ("1,5", "malformed"),
    (" 1", "malformed"), ("1 ", "malformed"), ("1.2.3", "malformed"),
    ("--1", "malformed"), ("+", "malformed"), (".", "malformed"),
    ("1e", "malformed"), ("1e5000", "exponent-too-large"),
    ("1e-5000", "exponent-too-large"), ("١", "malformed"),
])
def test_parse_refuses_with_reason(bad, reason):
    with pytest.raises(IngestError) as e:
        parse_decimal(bad)
    assert e.value.reason == reason and isinstance(e.value, ValueError)


def test_numpy_float_refused():
    np = pytest.importorskip("numpy")
    with pytest.raises(IngestError, match="not-a-string"):
        parse_decimal(np.float64(FLT))


def test_parse_values():
    assert parse_decimal("1.06") == Q(106, 100)
    assert parse_decimal("-.5") == Q(-1, 2) and parse_decimal("5.") == 5
    assert parse_decimal("1e3") == 1000 and parse_decimal("25E-2") == Q(1, 4)
    assert parse_decimal("-0") == 0 and parse_decimal("0.1") != Q(float(Q(1, 10)))


def test_canonical_and_render():
    assert canonical_decimal("007.5000") == "7.5"
    assert canonical_decimal("-0.000") == "0" and canonical_decimal("1e2") == "100"
    assert canonical_decimal("-12e-4") == "-0.0012"
    assert render_decimal(Q(-3, 8)) == "-0.375"
    assert render_decimal(Q(7)) == "7" and render_decimal(Q(1, 5)) == "0.2"
    with pytest.raises(IngestError, match="non-terminating"):
        render_decimal(Q(1, 3))
    with pytest.raises(IngestError, match="not-a-fraction"):
        render_decimal(FLT)


def test_round_trip_ten_thousand():
    rng = random.Random(20261208)
    for _ in range(12000):
        n = rng.randrange(0, 10 ** rng.randrange(1, 25))
        e = rng.randrange(-30, 31)
        neg = rng.randrange(2) == 0
        digits = str(n).rjust(rng.randrange(1, 4) + len(str(n)), "0") if rng.randrange(10) < 3 else str(n)
        # text: digits with the point placed p places from the right, times 10^x
        p = rng.randrange(0, len(digits) + 1)
        shown = digits[:len(digits) - p] + ("." + digits[len(digits) - p:] if p else "")
        if shown.startswith("."):
            shown = "0" + shown if rng.randrange(2) == 0 else shown
        text = ("-" if neg else rng.choice(["", "+"])) + shown
        if e or rng.randrange(10) < 3:
            text += rng.choice("eE") + (rng.choice(["", "+"]) if e >= 0 else "") + str(e)
        shift = e - p  # value = n * 10**shift, built by hand
        want = Q(n, 10 ** -shift) if shift < 0 else Q(n * 10 ** shift)
        want = -want if neg else want
        got = parse_decimal(text)
        assert got == want and type(got) is Q
        canon = canonical_decimal(text)
        assert render_decimal(got) == canon == canonical_decimal(canon)
        assert parse_decimal(canon) == got
        assert re.fullmatch(r"-?(0|[1-9][0-9]*)(\.[0-9]*[1-9])?", canon)


@pytest.mark.parametrize("edit, reason", [
    (lambda t: t.replace("mpc.baseMVA = 100;", ""), "missing-block"),
    (lambda t: t.replace("mpc.baseMVA = 100;", "mpc.baseMVA = 0;"), "bad-base"),
    (lambda t: t.replace("mpc.gen = [", "mpc.genx = ["), "missing-block"),
    (lambda t: t.replace("\t0.05\t0\t0\t0\t0\t0\t1\t-360", "\t0.05\t0\t0\t0\t0\t5\t1\t-360", 1),
     "phase-shift-refused"),
    (lambda t: t.replace("\t2\t1\t10\t5\t0\t0\t1\t1\t0\t0\t1\t1.06\t0.94;",
                         "\t1\t1\t10\t5\t0\t0\t1\t1\t0\t0\t1\t1.06\t0.94;"), "duplicate-bus"),
    (lambda t: t.replace("\t1\t4\t0.1\t0.4", "\t1\t9\t0.1\t0.4"), "bad-branch-end"),
    (lambda t: t.replace("\t1\t4\t0.1\t0.4", "\t1\t1\t0.1\t0.4"), "bad-branch-end"),
    (lambda t: t.replace("\t1\t4\t0.1\t0.4", "\t1\t4\t0\t0"), "zero-impedance-branch"),
    (lambda t: t.replace("\t4\t1\t7\t2\t0\t0\t1\t1\t0\t0\t1\t1.06\t0.94;",
                         "\t4\t1\t7;"), "short-row"),
    (lambda t: t.replace("\t4\t1\t7\t2", "\tx4\t1\t7\t2"), "bad-index"),
    (lambda t: t.replace("0.02\t0.06", "0.02\tnan"), "nan-or-inf"),
])
def test_parse_case_refusals(edit, reason):
    with pytest.raises(IngestError) as e:
        parse_case(edit(TOY))
    assert e.value.reason == reason


def test_ingest_path_has_no_float_route():
    src = (ROOT / "src" / "rma" / "ingest.py").read_text()
    code = "\n".join(line for line in src.splitlines() if not line.lstrip().startswith("#"))
    for banned in ("float(", "numpy", "loadtxt", "eval(", "import math", "Decimal"):
        assert banned not in code.split('"""', 2)[2]
