# SPDX-FileCopyrightText: 2026 Yaoharee Lahtee
# SPDX-License-Identifier: MIT
"""Fetch the pinned MATPOWER case files into data/cache/ and verify SHA-256.

The case files are NOT vendored: the upstream licence says the case files are
not covered by its BSD licence (see data/PROVENANCE.md). Each file is fetched
from a pinned upstream commit and refused unless its SHA-256 matches.
"""

import hashlib
import json
import urllib.request
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SOURCES = json.loads((ROOT / "data" / "SOURCES.json").read_text())
CACHE = ROOT / "data" / "cache"


def sha256(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def fetch(name: str) -> Path:
    spec = SOURCES["files"][name]
    target = CACHE / name
    if target.exists() and sha256(target.read_bytes()) == spec["sha256"]:
        return target
    url = f"{SOURCES['base_url']}/{SOURCES['commit']}/{spec['path']}"
    with urllib.request.urlopen(url, timeout=60) as resp:
        data = resp.read()
    if sha256(data) != spec["sha256"]:
        raise SystemExit(f"SHA-256 mismatch for {name}: refusing to store")
    CACHE.mkdir(parents=True, exist_ok=True)
    target.write_bytes(data)
    return target


if __name__ == "__main__":
    for case in SOURCES["files"]:
        print(f"ok {fetch(case).name} {SOURCES['files'][case]['sha256']}")
