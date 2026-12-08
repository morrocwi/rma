# SPDX-FileCopyrightText: 2026 Yaoharee Lahtee
# SPDX-License-Identifier: MIT
"""Run every exact fixture; report one row per statement ID."""

import ast
import contextlib
import io
import json
import os
import re
import subprocess
import sys
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[1]
GROUPS = {1: 6, 2: 6, 3: 3, 4: 4, 5: 7, 6: 6, 7: 6,
          8: 8, 9: 7, 10: 5, 11: 3, 12: 3, 13: 3}
EXPECTED = {f"RMA-C{g}.{n}" for g, size in GROUPS.items()
            for n in range(1, size+1)}
OPEN = {"RMA-C10.5"}


class Ledger:
    """Collect setup, call and teardown outcomes without hiding failures."""

    def __init__(self) -> None:
        self.reports: dict[str, list[str]] = {}

    def pytest_runtest_logreport(self, report: pytest.TestReport) -> None:
        match = re.search(r"::test_c(\d+)_(\d+)$", report.nodeid)
        if match:
            key = f"RMA-C{match[1]}.{match[2]}"
            self.reports.setdefault(key, []).append(report.outcome)


def main() -> int:
    if sys.flags.optimize:
        raise RuntimeError("run this script without -O; it checks -O separately")
    os.chdir(ROOT)
    sources = sorted((*Path("src/rma").glob("*.py"),
                      *Path("tests").glob("*.py"), Path(__file__)))
    for path in sources:
        for node in ast.walk(ast.parse(path.read_text(encoding="utf-8"))):
            if isinstance(node, ast.Constant) and type(node.value) in (float, complex):
                raise RuntimeError(f"inexact literal: {path}:{node.lineno}")
    outputs = [subprocess.check_output([sys.executable, *flags, "-m", "rma.check"])
               for flags in ([], ["-O"])]
    if outputs[0] != outputs[1]:
        raise RuntimeError("normal/optimized diagnostic mismatch")
    print("FROZEN_COUNTS", json.loads(outputs[0]), flush=True)
    ledger = Ledger()
    buffer = io.StringIO()
    with contextlib.redirect_stdout(buffer):
        result = pytest.main(
            ["-q", "-p", "no:cacheprovider", "tests"], plugins=[ledger])
    # Wall-clock time is the only nondeterministic part of the pytest summary.
    print(re.sub(r" in \d+\.\d+s( \(\d+:\d{2}:\d{2}\))?", "", buffer.getvalue()),
          end="", flush=True)
    failed = bool(result)
    print("ID | tier | exact fixture | formal status")
    for key in sorted(EXPECTED, key=lambda k: tuple(map(int, k[5:].split(".")))):
        reports = ledger.reports.get(key, [])
        if key in OPEN:
            status = "NOT RUN"
        else:
            status = "PASS" if reports == ["passed"]*3 else "FAIL/MISSING"
            failed |= status != "PASS"
        formal = ("OPEN (unrestricted; restricted C10.5a-i Th_coqc in coq/RMA_C105.v)"
                  if key in OPEN else
                  "Th_coqc (coq/RMA_C66.v; mathematical constructor closed)"
                  if key == "RMA-C6.6" else
                  "N/A" if key.startswith("RMA-C8.") else
                  "Th_coqc (coq/, Closed under the global context)")
        print(f"{key} | finite_diagnostic | {status} | {formal}")
    if set(ledger.reports) != EXPECTED - OPEN:
        failed = True
        print("ID_INVENTORY_MISMATCH", sorted(set(ledger.reports) ^ (EXPECTED-OPEN)))
    return int(failed)


if __name__ == "__main__":
    raise SystemExit(main())
