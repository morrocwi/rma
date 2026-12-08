<!--
SPDX-FileCopyrightText: 2026 Yaoharee Lahtee
SPDX-License-Identifier: CC-BY-4.0
-->

# Changelog

All notable changes to rma are documented here. The format follows Keep a
Changelog and versions follow Semantic Versioning 2.0.0. Entries describe
research candidates, not public releases or Git tags.

## [Unreleased]

- Attach actual formal proof inventory paths and assumption logs.
- Full IFP factorization and physical agency access.
- Application measurements, duplicate search and registration.

## [1.0.1] - 2026-12-08

Editorial and metadata cleanup for public archive; no statement, proof or API change.

## [1.0.0] - 2026-12-08

Release candidate for v1.0. Not a public release and not a Git tag.

- Editorial status updates after final A4 re-check (no statement or proof change).

### Added

- Formal additions checked in Coq 8.20.1 under `coq/`: C6.6a-l (`RMA_C66.v`,
  Gaussian elimination and the reflexive generalized inverse constructor),
  C10.5a-i (`RMA_C105.v`, restricted adaptive certificate) and the M05-M06
  addenda C14.1-C14.12 and C15.1-C15.7 (`RMA_M05.v`, `RMA_M05_Sat.v`,
  `RMA_M06.v`). The integrated tree has 125 theorems, each reporting
  "Closed under the global context"; `coqchk` reports no axioms.
- MathComp cross-check (`coq_mathcomp/`): an independent formalization on the
  MathComp matrix library, 71 theorems Closed (Rocq 9.1.1, rocq-mathcomp 2.5.0).
- Lean 4 / Mathlib cross-check (`lean/`): 20 theorems, `#print axioms` lines
  only; `lean/lake-manifest.json` is now committed to pin Mathlib's transitive
  packages.
- Top-level `Makefile`: `make all` rebuilds the Coq tree and its assumptions
  targets, the MathComp build, `lake build` and the Python gate.
- Tests for the two premise checks that previously survived mutation
  (`projection dimension mismatch` in `readout.py`, `selector returned an
  invalid operator` in `field.py`); 88 tests, coverage 100%.
- `CHECK_REPORT*` kernel computation notes disclosing every `vm_compute` use.

### Changed

- Version set to 1.0.0rc1 (package, citation metadata, `rma.__version__`).
- `RMA_M05.v` and `RMA_M05_Sat.v` use explicit binders instead of `Section`
  variables and hypotheses; theorem names and statements are unchanged.
- `scripts/reproduce.py` omits pytest's wall-clock summary so repeated runs are
  byte-identical, and reports C6.6 as Th_coqc.
- Development tools are pinned exactly (pytest 9.1.0, pytest-cov 7.1.0,
  coverage 7.14.1, ruff 0.15.17, reuse 6.3.0, cffconvert 2.0.0).
- `.gitignore` covers `.nra.cache`; `MANIFEST.sha256` is regenerated from
  `git ls-files` and now includes `docs/PAPER.md`.

### Lineage

- weld/M.01.v1 is retired as a parent in the active documents; the eight
  occurrences in the frozen `STATEMENTS.md` are recorded as retired in the
  errata.

### Compliance

- REUSE 3.x compliance for the integrated tree (MIT headers on the Coq files,
  `REUSE.toml` annotations), checked with `reuse lint`.

## [0.3.1] - 2026-12-08

### Fixed

- Renamed ambiguous Python identifiers and sorted imports to address the
  custodian's Ruff findings without suppressing lint rules.
- Restored the omitted RMA-C5.7 Python correspondence caveat verbatim.
- Relocated the historical statement-delivery footer to
  `docs/STATEMENTS_PROVENANCE.md`. No proposition was modified.
- Synchronized package, citation and current documentation version metadata.

### Formal contract reconciliation

- Record custodian-reported 59 closed Coq theorems: 57/57 EXACT groups; C4.3 locally restates its existing n>=1 condition.
- Preserve historical STATEMENTS.md unchanged from the prior 0.3.1 archive;
  add corrected STATEMENTS_v0.3.1.md, errata and formal acceptance report.
- Clarify all C8.7 inputs/expected outputs without changing frozen counts.
- Accept all-rational C7.1 and full C7.5/C7.6 rank conclusions; clarify
  unverified orientation background and named IDM axioms.
- Reconcile the current ledger and milestone status; C6.6/C10.5 remain OPEN.

### Changed

- The `BasisCertificate` field for the mathematical L matrix is named
  `decoder` in Python (formerly `l`); field order and certificate equations
  are unchanged. Update named arguments and attribute access accordingly.

### Verification

- Custodian independently reproduced v0.3.0: 86 tests, 435/435 statements,
  1807 rational cases, 66 indexed PASS rows and C10.5 OPEN; REUSE, citation
  and leak scans passed. Ruff returned 14 findings. Those are historical
  results, not acceptance evidence for this patch.
- Maker v0.3.1 rerun: 86 tests, 435/435 statements, all 1807 frozen cases,
  and 66 indexed PASS rows with C10.5 OPEN. Normal and optimized diagnostic
  outputs match. Ruff is unavailable in the maker environment; installation
  was unsuccessful. Independent Ruff acceptance and attachment of formal proof-path records remain pending.

## [0.3.0] - 2026-12-08

### Added

- Explicit-shape rational matrices, including empty shapes.
- Checked basis and section certificates.
- Finite-state quotient admission, refusal witnesses and ordered replay.
- Statement-indexed exact fixtures and reproduction ledger.
- Standalone source archive with file integrity manifest.

### Changed

- Preserved the historical statement contract; errata are separate.
- Adopted maker/checker separation; no formal source in maker delivery.
- Documentation license changed to CC-BY-4.0 by instruction.
- Package minimum Python version changed to 3.10.

### Fixed

- Added defensive tests after an earlier 98% coverage finding.
- Removed obsolete parent references from the current documentation.
- Excluded private registry metadata from distributed source.

## [0.1.0] - 2026-12-08

### Added

- Initial exact scalar, composition, adaptive field and readout candidate.
- Frozen C8 finite fixture record.

[Unreleased]: https://github.com/morrocwi/rma
[1.0.1]: https://github.com/morrocwi/rma
[0.3.1]: https://github.com/morrocwi/rma
[0.3.0]: https://github.com/morrocwi/rma
[0.1.0]: https://github.com/morrocwi/rma
