# SPDX-FileCopyrightText: 2026 Yaoharee Lahtee
# SPDX-License-Identifier: MIT
"""IEEE 14-bus linear PMU observability, end to end (published test case).

Writes results/case14_certificates.json, results/case14_inputs.json,
results/sweep_case14_zi0.csv, results/sweep_case14_zi1.csv and prints a
summary. Model: see docs/TUTORIAL.md section 2. Noise-free, structural only.
"""

import csv
import json
import sys
from itertools import combinations
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
sys.path.insert(0, str(ROOT / "scripts"))

from fetch_data import SOURCES, fetch  # noqa: E402

from rma.ingest import parse_case, render_decimal  # noqa: E402
from rma.observability import (  # noqa: E402
    Model,
    build_model,
    decide,
    full_certificate,
    loss_form,
    quadratic_sufficient,
)

OUT = ROOT / "results"


def fr(x):
    return f"{x.numerator}/{x.denominator}"


def sparse(row):
    return [[c, fr(v)] for c, v in sorted(row.items())]


def dense_json(rows):
    return [[fr(x) for x in r] for r in rows]


def config_json(m: Model):
    return {"d": m.d, "blocks": [[sparse(r) for r in b] for b in m.blocks],
            "zero_rows": [sparse(r) for r in m.zero_rows]}


def sweep(m: Model, tag: str):
    n = len(m.buses)
    rows = []
    for mask in range(1 << n):
        placement = tuple(i for i in range(n) if mask >> i & 1)
        dec = decide(m, placement)
        rows.append((mask, len(placement), dec.rank, int(dec.determined)))
    with open(OUT / f"sweep_case14_{tag}.csv", "w", newline="") as fh:
        w = csv.writer(fh, lineterminator="\n")
        w.writerow(["mask", "size", "rank", "determined"])
        w.writerows(rows)
    good = [r for r in rows if r[3]]
    k = min(r[1] for r in good)
    minimal = [r[0] for r in good if r[1] == k]
    return rows, k, minimal


def buses_of(mask, n):
    return tuple(i for i in range(n) if mask >> i & 1)


def state_cert(cid, cfg, m, placement, with_d=False):
    dec = decide(m, placement)
    cert = {"id": cid, "config": cfg, "kind": "state",
            "placement": list(dec.placement), "rank": dec.rank,
            "verdict": "determined" if dec.determined else "refused"}
    if not dec.determined:
        cert["kernel"] = dense_json(dec.kernel)
    if with_d:
        p, d, n = full_certificate(m, placement)
        assert all(not any(r) for r in n.rows) == dec.determined
        cert["D"] = dense_json(d.rows)
    return cert


def quad_certs(cfg, m, placement, tag):
    p, d, _ = full_certificate(m, placement)
    out = []
    for k in range(len(m.branch_ends)):
        h = loss_form(m, k)
        ok, wit = quadratic_sufficient(p, d, h)
        cert = {"id": f"{tag}-branch{k}", "config": cfg, "kind": "quadratic",
                "placement": list(placement), "rank": decide(m, placement).rank,
                "branch": k, "H": dense_json(h), "D": dense_json(d.rows),
                "verdict": "certified" if ok else "refused"}
        if not ok:
            cert["witness_col"], cert["witness"] = wit[0], [fr(x) for x in wit[1]]
        out.append(cert)
    return out


def main() -> None:
    OUT.mkdir(exist_ok=True)
    path = fetch("case14.m")
    case = parse_case(path.read_text())
    n = len(case.buses)
    inputs = {
        "source": SOURCES["upstream"], "tag": SOURCES["tag"],
        "commit": SOURCES["commit"],
        "sha256": SOURCES["files"]["case14.m"]["sha256"],
        "baseMVA": render_decimal(case.base_mva),
        "bus": [[b, render_decimal(pd), render_decimal(qd), render_decimal(gs),
                 render_decimal(bs)] for b, pd, qd, gs, bs in
                zip(case.buses, case.pd, case.qd, case.gs, case.bs)],
        "gen_buses": list(case.gen_buses),
        "branch": [[b.f, b.t, render_decimal(b.r), render_decimal(b.x),
                    render_decimal(b.b), render_decimal(b.tap)]
                   for b in case.branches],
    }
    (OUT / "case14_inputs.json").write_text(json.dumps(inputs, indent=1))
    configs, certs, summary = {}, [], {}
    for tag, zi in (("zi0", False), ("zi1", True)):
        m = build_model(case, zi)
        configs[tag] = config_json(m)
        rows, k, minimal = sweep(m, tag)
        summary[tag] = {"zero_injection_buses": [case.buses[i] for i in m.zero_buses],
                        "subsets": len(rows), "min_size": k,
                        "n_minimal_sets": len(minimal),
                        "minimal_sets": [[case.buses[i] for i in buses_of(x, n)]
                                         for x in minimal]}
        print(tag, "ZI buses", summary[tag]["zero_injection_buses"],
              "min size", k, "minimal sets", len(minimal))
        first = buses_of(minimal[0], n)
        certs.append(state_cert(f"{tag}-minimal-first", tag, m, first, True))
        for x in minimal[1:]:
            certs.append(state_cert(f"{tag}-minimal-{x}", tag, m, buses_of(x, n)))
        for x in minimal:  # single-PMU removals
            for drop in buses_of(x, n):
                rest = tuple(i for i in buses_of(x, n) if i != drop)
                certs.append(state_cert(f"{tag}-drop-{x}-{drop}", tag, m, rest))
        for s3 in combinations(range(n), 3):
            certs.append(state_cert(f"{tag}-size3-{'-'.join(map(str, s3))}",
                                    tag, m, s3))
        part = (1, 5, 6)  # buses 2, 6, 7: not determined without ZI
        certs += quad_certs(tag, m, part, f"{tag}-quad")
    refused = [c for c in certs if c["kind"] == "state" and c["verdict"] == "refused"]
    summary["certificates"] = len(certs)
    summary["state_refusals"] = len(refused)
    qc = [c for c in certs if c["kind"] == "quadratic"]
    summary["quadratic_certified"] = sum(c["verdict"] == "certified" for c in qc)
    summary["quadratic_refused"] = sum(c["verdict"] == "refused" for c in qc)
    bundle = {"format": "rma-cert-bundle-v1", "case": "case14",
              "case_sha256": inputs["sha256"], "configs": configs, "certs": certs}
    (OUT / "case14_certificates.json").write_text(json.dumps(bundle))
    (OUT / "case14_summary.json").write_text(json.dumps(summary, indent=1))
    print(json.dumps({k: v for k, v in summary.items() if k.startswith(("cert", "state", "quad"))}))


if __name__ == "__main__":
    main()
