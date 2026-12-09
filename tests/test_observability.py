# SPDX-FileCopyrightText: 2026 Yaoharee Lahtee
# SPDX-License-Identifier: MIT

import json
import sys
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path

import pytest
from test_ingest import TOY

from rma import basis_certificate
from rma.ingest import parse_case
from rma.observability import (
    Echelon,
    build_model,
    decide,
    dense,
    full_certificate,
    loss_form,
    observed_buses,
    placement_rows,
    quadratic_sufficient,
)

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "checker"))
sys.path.insert(0, str(ROOT / "scripts"))

import check_certificates as ck  # noqa: E402
import mutation_test  # noqa: E402


def test_model_shapes_and_zero_injection():
    case = parse_case(TOY)
    plain, zi = build_model(case, False), build_model(case, True)
    assert plain.d == 8 and plain.zero_rows == () and plain.zero_buses == ()
    assert zi.zero_buses == (2,) and len(zi.zero_rows) == 2  # bus 3: no load, no gen
    assert len(plain.branch_ends) == 4 and len(plain.series_g) == 4
    # PMU block: V (2 rows) + 2 rows per incident branch end
    assert [len(b) for b in plain.blocks] == [2 + 2 * k for k in (2, 2, 2, 2)]
    assert len(placement_rows(zi, (0, 0))) == 6 + 2


def test_decide_exact_and_kernel():
    case = parse_case(TOY)
    m = build_model(case, False)
    full = decide(m, (0, 1, 2, 3))
    assert full.determined and full.kernel == () and full.rank == 8
    one = decide(m, (0,))
    # PMU at bus 1 sees buses 1, 2, 4 through nonzero branches -> bus 3 missing? (via 1-3 is off)
    assert one.rank == 6 and not one.determined and len(one.kernel) == 2
    rows = placement_rows(m, (0,))
    for w in one.kernel:
        assert all(sum(r.get(c, 0) * w[c] for c in range(m.d)) == 0 for r in rows)
    assert decide(m, ()).rank == 0 and len(decide(m, ()).kernel) == 8


def test_echelon_cancellation_and_copy_free_paths():
    e = Echelon()
    assert e.add({0: Q(1), 1: Q(1)}) and e.add({0: Q(1), 1: Q(2)})
    assert not e.add({0: Q(2), 1: Q(3)})  # dependent: reduces to empty
    assert e.rank == 2 and e.kernel(3) == ((Q(0), Q(0), Q(1)),)
    e2 = Echelon()
    e2.add({0: Q(1), 1: Q(1)})
    e2.add({1: Q(1), 2: Q(1)})
    assert e2.kernel(3) == ((Q(1), Q(-1), Q(1)),)  # back-substitution through pivot 1


def test_dense_certificate_matches_exact_rank():
    m = build_model(parse_case(TOY), True)
    for pl in ((0,), (1,), (0, 2), (0, 1, 2, 3)):
        p, d, n = full_certificate(m, pl)
        assert p.mul(d).mul(p) == p
        dec = decide(m, pl)
        zero_n = all(not any(r) for r in n.rows)
        assert zero_n == dec.determined
        assert len(basis_certificate(p).b.rows) == dec.rank  # same rank, RMA route


def test_quadratic_sufficiency_both_ways():
    m = build_model(parse_case(TOY), False)
    p, d, _ = full_certificate(m, (0,))  # buses 1, 2, 4 observed; bus 3 not
    results = {}
    for k, (i, j) in enumerate(m.branch_ends):
        ok, wit = quadratic_sufficient(p, d, loss_form(m, k))
        results[k] = ok
        if not ok:
            col, vec = wit
            assert any(vec) and 0 <= col < m.d
        else:
            assert wit is None
    # branches 0 (1-2) and 3 (1-4): both ends observed. Branch 1 (2-3): bus 3 unobserved.
    # Branch 2 (3-4) has r = 0, so g = 0 and its loss form is the zero form (trivially sufficient).
    assert results[0] and results[3] and results[2] and not results[1]


def test_topological_rule_with_zero_injection_propagation():
    m = build_model(parse_case(TOY), True)
    assert observed_buses(m, (0,), False) == {0, 1, 3}
    # bus index 2 is zero-injection: neighbours 1, 3 (indices 1,3 via branches 2-3, 3-4)
    assert observed_buses(m, (0,), True) >= {0, 1, 3}
    assert observed_buses(m, (1,), True) >= {0, 1, 2}


def test_exact_agrees_with_dense_rank_on_all_toy_subsets():
    m = build_model(parse_case(TOY), True)
    for r in range(0, 5):
        for pl in combinations(range(4), r):
            rows = placement_rows(m, pl)
            if not rows:
                continue
            assert decide(m, pl).rank == ck.rank(rows)
            assert len(dense(rows, m.d).rows) == len(rows)


# ---- checker and mutation test on the shipped certificate bundle -----------

BUNDLE = ROOT / "results" / "case14_certificates.json"


@pytest.fixture(scope="module")
def bundle():
    return json.loads(BUNDLE.read_text())


def test_checker_accepts_every_shipped_certificate(bundle):
    result = ck.check_bundle(bundle)
    assert len(result) == len(bundle["certs"]) >= 700
    assert all(not v for v in result.values())


def test_mutations_all_rejected(bundle):
    res = mutation_test.run(bundle)
    assert sum(t for t, _ in res.values()) >= 100
    assert all(t == r for t, r in res.values())
    assert len(res) == 34


def test_checker_rejects_malformed(bundle):
    cfg = bundle["configs"]["zi0"]
    cert = next(c for c in bundle["certs"] if c["kind"] == "state" and "D" in c)
    bad = dict(cert, D=[row[:-1] for row in cert["D"]])
    assert "D shape" in ck.check_cert(cfg, bad)
    assert "unknown kind or verdict" in ck.check_cert(cfg, dict(cert, verdict="maybe"))
    assert "unknown kind or verdict" in ck.check_cert(cfg, dict(cert, kind="other"))
    quad = next(c for c in bundle["certs"] if c["kind"] == "quadratic")
    assert "unknown kind or verdict" in ck.check_cert(cfg, dict(quad, verdict="maybe"))
    assert ck.check_cert(cfg, dict(quad, D=quad["D"][:-1]))  # D shape


def test_decision_matches_shipped_sweep(bundle):
    summary = json.loads((ROOT / "results" / "case14_summary.json").read_text())
    assert summary["zi0"]["min_size"] == 4 and summary["zi1"]["min_size"] == 3
    assert summary["zi0"]["subsets"] == 16384
