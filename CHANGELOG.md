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

## [1.2.0] - 2026-12-09

Additive minor release (SemVer): finite continued-fraction and J-fraction
bridge. Base: commit 60af11d (the v1.1-dev head). No statement, proof or
earlier API change; no frozen statement changed (`docs/STATEMENTS.md` is
unedited; `docs/STATEMENTS_ERRATA.md` gained an appended row v7), and the
existing `coq/*.v` files, `coq_mathcomp/` and `lean/` are untouched. `coq/` gained new files only (listed
below) and new targets in `coq/Makefile` and `coq/_CoqProject`. Claims are
finite_diagnostic on named finite inputs, except the Coq theorems listed below
(Th_coqc, integer entries only). The Motzkin, Bell and n! J-fraction forms were
read at the cited page or theorem (Flajolet 1980); the Catalan form is derived.
Not a Git tag and not an archive deposit.

### Added (Coq)

- `coq/RMA_CF_Bracket.v`: determinant identity, positivity, alternation and
  the universal bracket `cf_bracket` for integer entries; e and 4/pi
  instances. Standard library only, no axiom.
- `coq/Assumptions_CF.v` and `coq/ASSUMPTIONS_CF.txt`: 28 of 28 "Closed under
  the global context".
- `coq/mutants_cf/` (14 files `m01` to `m14`): each mutant must fail to compile.
- Makefile targets `coq-cf` (assumptions and `coqchk`), `mutants-cf`,
  `manifest`, `check-manifest`; `make coq` also runs `assumptions_cf`.
- `coq/Makefile` targets `coq-cf`, `assumptions_cf`, `coqchk_cf`,
  `mutants_cf`; `coq/_CoqProject` lists the two new files.

### Added

- `src/rma/contfrac.py`: exact convergents by two routes, J-fraction data of a
  finite moment record, Hankel relation, monic polynomials by two routes,
  Rogers-Ramanujan finite part and a formal q-series comparison.
- `checker/check_contfrac.py`: independent checker (imports nothing from rma).
- `examples/contfrac_examples.py` and `examples/out/contfrac_examples.txt`,
  `examples/out/contfrac_certificates.json`.
- `tests/test_contfrac.py`, `tests/test_check_contfrac.py` (Hypothesis
  properties and 46 forgery mutants, all rejected).
- `docs/BRIDGE_CF.md` (convention, Toledo lookup log, declared choices).
- Makefile targets `cf`, `cf-check`, `cf-examples`; `make python` runs
  `cf-check`.
- `hypothesis==6.155.7` in the `dev` extra.
- `src/rma/constants.py`: one exact-`Fraction` API `bounds(name, K, route)` for
  pi, e, ln2, zeta3, catalan, zeta2, sqrt2, phi, two routes per
  constant (zeta3: the same series twice, stated), a typed `PositivityHold`, fast replacements for the slow catalan
  and zeta2 rows (slow rows kept as `route="legacy"`). Every
  route-to-constant identity is RELAYED with its own citation. Rational
  brackets with exact widths; deeper-convergent coverage proved in Coq for
  integer entries. Tier finite_diagnostic. The zeta3 routes read the same
  series; this is stated in `docs/BRIDGE_CF.md`.
- `src/rma/rotation.py`: exact integer rotations (R3, cyclic shift), angle in
  turns, counting and arctan-fraction routes for the angle per tick, and
  `angle_certificate`.
- `src/rma/rrvalue.py`: finite algebraic reconstruction of a Rogers-Ramanujan
  special value (path-graph Laplacian records at n = 4, 5, 10 with exact
  charpolys, exact Sturm isolation of one quartic root; a representation using
  the known closed form, not a derivation).
- `checker/check_constants.py` and `checker/check_angles.py` (both import
  nothing from rma), `examples/constants_examples.py`,
  `examples/out/constants.json`, `examples/out/angles.json`,
  `examples/out/constants_examples.txt`.
- `tests/test_constants.py`, `tests/test_rotation.py`,
  `tests/test_check_constants.py`, `tests/test_check_angles.py` (Hypothesis
  properties, mpmath comparator at 10x digits, 35 constants forgery mutants,
  26 angle forgery mutants, overclaim grep).
- `docs/BRIDGE_CF.md` sections 11 to 15 (constants, angle per tick,
  Rogers-Ramanujan value, RELAYED list, Coq status) and a Toledo lineage
  table of draft codes, all NOT YET IN TOLEDO / PROPOSAL.
  `mpmath==1.3.0` in the `dev` extra (comparator only; the runtime dependency
  list stays empty).
- `docs/STATEMENTS_ERRATA.md` v7: lineage row for the C9 ledger (an occurrence
  of MQ08-stepper/M.02.v1, a Toledo proposal, not canonical).
- Makefile: `cf-examples` and `cf-check` also run the constants example and
  both checkers; `cf` runs the new tests.

### Changed

- Version 1.2.0 (pyproject, CITATION.cff, `rma.__version__`, README);
  REUSE.toml annotates `examples/out/**`.

## [1.1.0] - 2026-12-08

Additive minor release (SemVer): real-data observability example. No statement,
proof or existing API change; `docs/STATEMENTS*.md`, `coq/`, `coq_mathcomp/`
and `lean/RMA` are untouched. Not a Git tag and not an archive deposit.

### Changed after audit

- `results/case14_inputs.json` and `results/case14_certificates.json` are no
  longer committed (upstream case files carry no licence grant); `make data
  results` regenerates them, digests in `results/HASHES`.
- Build-dependent comparator outputs go to the git-ignored
  `results/build_dependent/`; the disagreement CSV now carries singular values
  and the tolerance threshold used.
- Checker rejects any kernel vector, witness, H or D whose shape is not d, any
  duplicate certificate id, any P column or placement index that is not an int
  in range (negative, above d, bool, float, string) or is repeated, and a bad
  declared d; the mutation test adds these forgeries (219/219 rejected).

### Added

- `src/rma/ingest.py`: exact decimal-to-Fraction ingestion, typed refusals
  (floats, bool, NaN, inf, hex, commas, empty, huge exponents), MATPOWER case
  reader that refuses nonzero phase-shift angles.
- `src/rma/observability.py`: linear PMU model on exact rationals, sparse exact
  rank/kernel, dense RMA-C5.1 certificate route, branch-loss quadratic target,
  topological comparator rule.
- `checker/check_certificates.py`: independent checker (no `rma` import).
- `examples/case14_observability.py`: IEEE 14-bus, all 2^14 placements, two
  declared zero-injection settings, 797 certificates.
- `scripts/fetch_data.py`, `data/SOURCES.json`, `data/PROVENANCE.md`,
  `data/MATPOWER_LICENSE.txt`, `LICENSES/LicenseRef-MATPOWER-BSD-3-Clause.txt`:
  hash-pinned fetch of MATPOWER 8.1 case files (not vendored).
- `scripts/comparators.py`, `scripts/mutation_test.py`, `scripts/model_sanity.py`,
  `scripts/benchmark.py`, `scripts/run_tutorial.py`.
- `docs/TUTORIAL.md`; `results/` (sweeps, certificates, comparator tables,
  mutation test, model sanity, raw benchmark CSV).
- `tests/test_ingest.py`, `tests/test_observability.py`, `tests/test_real_cases.py`.
- `make data` target; `compare` optional extra; `numpy==2.4.6` and
  `scipy==1.17.1` pinned in the `dev` and `compare` extras (comparators only).

### Changed

- Version 1.1.0 in `pyproject.toml`, `CITATION.cff`, `rma.__version__`, README.
- `tests/test_check.py` version assertion.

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
[1.1.0]: https://github.com/morrocwi/rma
[1.0.1]: https://github.com/morrocwi/rma
[0.3.1]: https://github.com/morrocwi/rma
[0.3.0]: https://github.com/morrocwi/rma
[0.1.0]: https://github.com/morrocwi/rma
