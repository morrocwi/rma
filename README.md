<!--
SPDX-FileCopyrightText: 2026 Yaoharee Lahtee
SPDX-License-Identifier: CC-BY-4.0
-->

# rma — Retained Matrix Algebra

Author: Yaoharee Lahtee  
Version: 1.0.0rc1  
Repository: https://github.com/morrocwi/rma  
Visibility requirement: PRIVATE  
Acceptance target: A4  
Release status: HOLD

Finite rational algebra for retained dynamics, ordered quadratic records,
coordinate changes, finite query certificates and finite-state quotient
admission. The mathematical Tape is append-only. Aggregation and query
compression never authorize deletion of the original Tape.

## Install and reproduce

Python >=3.10; no runtime dependencies. The development extra installs the
verification tools. The custodian must authorize private repository access.

```sh
git clone https://github.com/morrocwi/rma.git
cd rma
python -m pip install -e '.[dev]'
python scripts/reproduce.py
coverage erase
coverage run -m pytest -q
coverage report --fail-under=100
ruff check .
reuse lint
cffconvert --validate
```

For a ZIP handoff, extract it into a clean directory and run the same commands
from its root (omit the clone commands). Before installing, verify:

```sh
sha256sum -c MANIFEST.sha256
```

The manifest lists every shipped file except itself, in lexical path order.
The external ZIP SHA-256 is supplied separately. Generated caches and logs are
not source files.

`python scripts/reproduce.py` executes the frozen normal and optimized
rational diagnostics, checks their output equality, runs pytest, and emits a
row per statement ID. It is the maker's one-command finite reproduction gate.
It is not a substitute for the independent formal gate, lint, licensing,
coverage, leak check or horizontal reproduction.

## Scope and authoritative statement source

- [STATEMENTS.md](docs/STATEMENTS.md): preserved historical statement contract
  from the maker's chat delivery, reconstructed as raw Markdown. The maker has
  no independent byte-for-byte export of the original chat; the custodian must
  compare it with its accepted source. Do not silently edit it.
- [STATEMENTS_v0.3.1.md](docs/STATEMENTS_v0.3.1.md): current corrected contract.
- [STATEMENTS_ERRATA.md](docs/STATEMENTS_ERRATA.md): recorded corrections and historical notes.
- [FORMAL_ACCEPTANCE.md](docs/FORMAL_ACCEPTANCE.md): custodian-reported formal acceptance.
- [RMA.md](docs/RMA.md): standalone mathematical specification and derivations.
- [CLAIM_LEDGER.md](docs/CLAIM_LEDGER.md): statement-to-test correspondence.
- [MILESTONES.md](MILESTONES.md): closure and A4 acceptance conditions.

The fixed-word operator algebra is distinct from a history-sensitive selector.
A selected word is valid for the executed trajectory; it is not in general a
single linear law for all possible trajectories. The scalar Reader model is
restricted to a declared unit-mass, zero-source sector. The finite-state quotient
acceptance tests do not establish that the full IFP state admits such a quotient.

## Evidence and release gates

The maker rerun under Python 3.13.5 reports 86 passing pytest tests, 435/435
package statements covered and 1,807 frozen C8 cases. The statement-indexed
ledger reports 66 PASS and one NOT RUN (C10.5). These are finite diagnostics
from synthetic mathematical fixtures, relayed until the custodian reruns them.
The integrated v1.0 release candidate adds the formal files described below.
The pytest suite now has 88 tests (two premise-check tests were added).
The unrestricted original C10.5 stays OPEN; its restricted form C10.5a-i is
formalized. Minimum-version Python execution, clean dependency installation
and exhaustive hypothesis mutation coverage remain pending.

## Formal files and one-command rebuild

| directory | content | result |
|---|---|---|
| `coq/` | Coq 8.20.1: base C1-C13, C6.6a-l, C10.5a-i, M05-M06 (C14, C15) | 125 theorems Closed under the global context |
| `coq_mathcomp/` | independent MathComp cross-check (Rocq 9.1.1, rocq-mathcomp 2.5.0) | 71 Closed |
| `lean/` | independent Lean 4 / Mathlib cross-check (`lake-manifest.json` pinned) | 20 `#print axioms` lines |

Each directory has its own report (`coq/CHECK_REPORT*.md`,
`coq_mathcomp/MC_REPORT.md`, `lean/LEAN_REPORT.md`). One command rebuilds the
whole integrated tree (Coq build and assumptions targets, MathComp, `lake
build`, pytest, coverage and ruff) and checks the counts 125, 71 and 20:

```sh
make all
```

It needs `coqc` 8.20.1, an opam switch named `coq818` with Rocq 9.1.1 and
rocq-mathcomp 2.5.0 (override with `make all MC_COQC="..."`), `lake` with the
Mathlib cache (`make lean-cache` once) and the `dev` extra. Individual steps are
`make coq`, `make mathcomp`, `make lean` and `make python`.

A passing test does not confer Th_coqc. Do not promote a statement until the
custodian confirms the exact formal statement, successful compilation and
closed assumptions. General full-IFP factorization, physical agency access,
verification of the Python interpreter (general basis construction is Th_coqc: C6.6a-l, 12/12 EXACT, with the public C6.6b theorem `rma_c6_6b_column_invariant`), application measurements, duplicate
search, registration and release authorization remain open.

## License

Source code, tests and scripts: MIT. Research documentation: CC-BY-4.0, per
founder/custodian instruction. The historical SPDX marker in STATEMENTS.md is
preserved as part of the frozen source; current documentation licensing is
recorded in LICENSE, REUSE.toml and the separate errata.

Private visibility is an access requirement, not a restriction added to either
license. No publication or repository modification is performed by the maker.
