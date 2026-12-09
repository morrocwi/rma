# SPDX-FileCopyrightText: 2026 Yaoharee Lahtee
# SPDX-License-Identifier: MIT
"""Benchmark harness: ingestion / model build / decision / independent check /
comparator, per published case, >= 5 repeats, raw CSV. No extrapolation.

Placement: a greedy topological cover (no zero-injection), fixed per case.
Writes benchmark_raw.csv and benchmark_summary.json to results/ (or --out DIR).
"""

import csv
import json
import os
import platform
import statistics
import subprocess
import sys
import time
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
sys.path.insert(0, str(ROOT / "scripts"))
sys.path.insert(0, str(ROOT / "checker"))

import check_certificates as ck  # noqa: E402
from comparators import pmat  # noqa: E402
from fetch_data import fetch  # noqa: E402

from rma.ingest import parse_case  # noqa: E402
from rma.observability import build_model, decide, observed_buses  # noqa: E402

REPEATS = 7
CASES = ("case14.m", "case30.m", "case57.m", "case118.m")


def greedy_cover(m):
    n = len(m.buses)
    chosen, seen = [], set()
    while len(seen) < n:
        best = max(range(n), key=lambda i: (len((m.adjacency[i] | {i}) - seen), -i))
        chosen.append(best)
        seen |= m.adjacency[best] | {best}
    return tuple(sorted(chosen))


def fr(x):
    return f"{x.numerator}/{x.denominator}"


def hardware():
    cpu = next(line.split(":", 1)[1].strip() for line in open("/proc/cpuinfo")
               if line.startswith("model name"))
    mem = next(line.split()[1] for line in open("/proc/meminfo")
               if line.startswith("MemTotal"))
    sha = subprocess.run(["git", "-C", str(ROOT), "rev-parse", "HEAD"],
                         capture_output=True, text=True).stdout.strip()
    dirty = bool(subprocess.run(["git", "-C", str(ROOT), "status", "--porcelain"],
                                capture_output=True, text=True).stdout.strip())
    return {"cpu": cpu, "logical_cores": os.cpu_count(),
            "ram_gib": round(int(mem) / 2**20, 1), "os": platform.platform(),
            "python": platform.python_version(), "numpy": np.__version__,
            "git_sha": sha, "tree_dirty": dirty, "repeats": REPEATS}


def main() -> None:
    rows, summary = [], {"hardware": hardware(), "cases": {}}
    for name in CASES:
        text = fetch(name).read_text()
        times: dict[str, list[float]] = {k: [] for k in
                                         ("ingest", "model", "decide", "check", "numpy_rank")}
        info = {}
        for rep in range(REPEATS):
            t = time.perf_counter()
            case = parse_case(text)
            times["ingest"].append(time.perf_counter() - t)
            t = time.perf_counter()
            m = build_model(case, False)
            times["model"].append(time.perf_counter() - t)
            pl = greedy_cover(m)
            t = time.perf_counter()
            dec = decide(m, pl)
            times["decide"].append(time.perf_counter() - t)
            cfg = {"d": m.d, "zero_rows": [],
                   "blocks": [[[[c, fr(v)] for c, v in sorted(r.items())] for r in b]
                              for b in m.blocks]}
            cert = {"placement": list(pl), "rank": dec.rank, "kind": "state",
                    "verdict": "determined"}
            t = time.perf_counter()
            errs = ck.check_cert(cfg, cert)
            times["check"].append(time.perf_counter() - t)
            t = time.perf_counter()
            rk = int(np.linalg.matrix_rank(pmat(m, pl)))
            times["numpy_rank"].append(time.perf_counter() - t)
            assert dec.determined and not errs and rk == m.d
            assert len(observed_buses(m, pl, False)) == len(m.buses)
        rws = [r for i in range(len(pl)) for r in m.blocks[pl[i]]]
        bits = max(v.denominator.bit_length()
                   for r in rws for v in r.values())
        info = {"buses": len(m.buses), "branches": len(case.branches), "d": m.d,
                "pmus": len(pl), "rows_in_P": len(rws), "max_denominator_bits": bits}
        for phase, xs in times.items():
            for i, x in enumerate(xs):
                rows.append([name, i + 1, phase, f"{x:.9f}"])
            info[phase] = {"median_s": statistics.median(xs), "min_s": min(xs),
                           "max_s": max(xs)}
        summary["cases"][name] = info
        print(name, {k: round(v["median_s"], 4) for k, v in info.items()
                     if isinstance(v, dict)}, flush=True)
    out = Path(sys.argv[sys.argv.index("--out") + 1]) if "--out" in sys.argv else ROOT / "results"
    out.mkdir(exist_ok=True)
    with open(out / "benchmark_raw.csv", "w", newline="") as fh:
        w = csv.writer(fh, lineterminator="\n")
        w.writerow(["case", "repeat", "phase", "seconds"])
        w.writerows(rows)
    (out / "benchmark_summary.json").write_text(json.dumps(summary, indent=1))


if __name__ == "__main__":
    main()
