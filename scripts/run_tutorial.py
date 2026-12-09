# SPDX-FileCopyrightText: 2026 Yaoharee Lahtee
# SPDX-License-Identifier: MIT
"""Run every ```sh block of docs/TUTORIAL.md in order and compare its output.

A ```sh block followed by a ```text block must print exactly that text.
`<!-- not-run -->` before a block skips it (setup / network-only steps).
`<!-- varies -->` before a block runs it and checks only the exit code.
`--write` fills the ```text blocks with the actual output instead.
"""

import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DOC = ROOT / "docs" / "TUTORIAL.md"
PAIR = re.compile(
    r"(?P<flag><!-- (?:not-run|varies) -->\n)?```sh\n(?P<cmd>.*?)```\n"
    r"(?:\n?```text\n(?P<out>.*?)```\n)?", re.S)


def main(write: bool) -> int:
    text = DOC.read_text()
    failures, ran, pieces, last = 0, 0, [], 0
    for m in PAIR.finditer(text):
        pieces.append(text[last:m.start()])
        last = m.end()
        flag, cmd, out = m["flag"], m["cmd"], m["out"]
        block = m[0]
        if flag and "not-run" in flag:
            pieces.append(block)
            continue
        res = subprocess.run(["bash", "-c", cmd], cwd=ROOT, capture_output=True, text=True)
        ran += 1
        if res.returncode:
            failures += 1
            print("EXIT", res.returncode, cmd[:80], res.stderr[-300:])
        if out is not None and not (flag and "varies" in flag):
            if write:
                a, b = m.start("out") - m.start(), m.end("out") - m.start()
                block = block[:a] + res.stdout + block[b:]
            elif res.stdout != out:
                failures += 1
                print("OUTPUT MISMATCH for:", cmd[:80])
                print("--- expected\n" + out + "--- got\n" + res.stdout)
        pieces.append(block)
    pieces.append(text[last:])
    if write:
        DOC.write_text("".join(pieces))
    print(f"ran {ran} blocks, {failures} failures")
    return int(bool(failures))


if __name__ == "__main__":
    raise SystemExit(main("--write" in sys.argv))
