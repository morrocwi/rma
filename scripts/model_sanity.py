# SPDX-FileCopyrightText: 2026 Yaoharee Lahtee
# SPDX-License-Identifier: MIT
"""Float comparator check of the measurement model against the published
power-flow solution stored in case14.m (voltage magnitude and angle in
degrees). Floats and trigonometry appear only here, as a comparator readout:
at every load bus the rows of the model must reproduce the published
injection to the rounding of the published digits. Not a proof of anything.
"""

import cmath
import json
import math
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
sys.path.insert(0, str(ROOT / "scripts"))

from fetch_data import fetch  # noqa: E402

from rma.ingest import parse_case  # noqa: E402
from rma.observability import build_model  # noqa: E402


def main() -> None:
    text = fetch("case14.m").read_text()
    case = parse_case(text)
    m = build_model(case, False)
    block = re.search(r"mpc\.bus = \[(.*?)\];", text, re.S)[1]
    bus_rows = [r.split() for r in block.replace(";", "\n").splitlines() if r.split()]
    z = []
    for r in bus_rows:
        v = cmath.rect(float(r[7]), math.radians(float(r[8])))
        z += [v.real, v.imag]
    out = []
    for i, b in enumerate(case.buses):
        if b in case.gen_buses:
            continue
        rows = m.blocks[i][2:]
        cur = complex(sum(float(v) * z[c] for r in rows[0::2] for c, v in r.items()),
                      sum(float(v) * z[c] for r in rows[1::2] for c, v in r.items()))
        vb = complex(z[2 * i], z[2 * i + 1])
        cur += complex(float(case.gs[i]), float(case.bs[i])) / float(case.base_mva) * vb
        s = vb * cur.conjugate()  # injected-from-bus power into the network
        want = -complex(float(case.pd[i]), float(case.qd[i])) / float(case.base_mva)
        # Only the error is stored: the published load and the model injection
        # would reproduce upstream data columns (docs/KNOWN_RISKS.md N1).
        out.append({"bus": b, "abs_error_pu": round(abs(s - want), 4)})
    worst = max(o["abs_error_pu"] for o in out)
    res = {"note": "comparator only; published digits are rounded; per-bus values omitted (upstream data)", "buses": out,
           "worst_abs_error_pu": worst}
    (ROOT / "results" / "model_sanity_case14.json").write_text(json.dumps(res, indent=1))
    print("load buses", len(out), "worst abs error (pu)", worst)


if __name__ == "__main__":
    main()
