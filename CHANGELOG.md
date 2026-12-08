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
[0.3.1]: https://github.com/morrocwi/rma
[0.3.0]: https://github.com/morrocwi/rma
[0.1.0]: https://github.com/morrocwi/rma
