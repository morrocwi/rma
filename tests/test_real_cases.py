# SPDX-FileCopyrightText: 2026 Yaoharee Lahtee
# SPDX-License-Identifier: MIT
"""Tests on the pinned published case files (fetched, hash-verified)."""

import json
import sys
from pathlib import Path

import pytest

from rma.ingest import parse_case
from rma.observability import build_model, decide, observed_buses

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))

from fetch_data import SOURCES, fetch, sha256  # noqa: E402


@pytest.fixture(scope="module")
def case14():
    return parse_case(fetch("case14.m").read_text())


def test_fetch_is_hash_pinned():
    for name, spec in SOURCES["files"].items():
        assert sha256(fetch(name).read_bytes()) == spec["sha256"]
    assert len(SOURCES["commit"]) == 40


@pytest.mark.parametrize("name, buses, branches", [
    ("case14.m", 14, 20), ("case30.m", 30, 41), ("case57.m", 57, 80),
    ("case118.m", 118, 186)])
def test_published_cases_ingest_exactly(name, buses, branches):
    case = parse_case(fetch(name).read_text())
    assert len(case.buses) == buses and len(case.branches) == branches
    assert case.skipped_out_of_service == 0


def test_case14_minimum_placement_matches_shipped_sweep(case14):
    summary = json.loads((ROOT / "results" / "case14_summary.json").read_text())
    n = len(case14.buses)
    for tag, zi in (("zi0", False), ("zi1", True)):
        m = build_model(case14, zi)
        idx = {b: i for i, b in enumerate(case14.buses)}
        for bus_set in summary[tag]["minimal_sets"]:
            pl = tuple(idx[b] for b in bus_set)
            assert decide(m, pl).determined
            assert len(observed_buses(m, pl, zi)) == n
            for drop in pl:
                assert not decide(m, tuple(i for i in pl if i != drop)).determined
