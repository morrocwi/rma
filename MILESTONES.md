<!--
SPDX-FileCopyrightText: 2026 Yaoharee Lahtee
SPDX-License-Identifier: CC-BY-4.0
-->

# rma — Milestones and A4 acceptance contract

Author: Yaoharee Lahtee. Version: 1.1.0. Target: v1.0 (met by 1.0.1); 1.1.0 adds the real-data observability example.

## Per-milestone gate

For each of M01–M06: (a) required core propositions must have compiled Coq
proofs with closed assumptions and matching statements; other claims must be
explicitly classified Definition, finite_diagnostic or PROPOSAL; (b) lineage
must resolve to actual Toledo identifiers, Genesis sections or IDM objects,
with new derivations declared; (c) Axiom Guardian audit must pass without
foreign physical laws as derivation; (d) applicable exact Fraction tests must
pass. Formal closure is not deferred to M07. Relabeling a required core
claim as optional cannot discharge a milestone.

| Milestone | Deliverables | Pass criteria | Status | Evidence |
|---|---|---|---|---|
| M01 Genesis | `scalar.py`; C9.1–C9.7; indexed tests | Required statements compiled, exact scalar and domain controls pass, declared restrictions audited | Restricted formal gate PASS (custodian report); current A4 gates pending | C8.1 and `test_c9_*`; maker pass relayed |
| M02 Algebra | `core.py`, `field.py`; C1.1–C4.4 | Ordered action, structural laws, coordinate transport and ledgers accepted exactly; all parent and audit gates | Restricted formal gate PASS (custodian report); current A4 gates pending | `test_c1_*`–`test_c4_*`, C8.2–C8.5; relayed |
| M03 Matrix fields | `field.py`, `quotient.py`; C10.1–C10.4, C12.1–C12.3 | Replay and finite transition/readout certificates accepted; adaptive semantics distinguished; same deterministic selector and exact prior records | Restricted formal gate PASS (custodian report); general scope OPEN | Indexed tests; C10.5 NOT RUN |
| M04 Tape/readout | `readout.py`, `certificates.py`, `quotient.py`; C5, C6, C11, C13 | Checked section and basis certificates, negative witnesses, ordered replay; universal proofs for declared scope; no deletion or physical access claim | Restricted formal gate PASS (custodian report); general scope OPEN | Indexed tests including C6.6; general construction is Th_coqc via C6.6a-l (12/12 EXACT) plus `rma_c6_6b_column_invariant`; physical access OPEN |
| M05 Rotation | `scalar.py`, C7.1–C7.6 | Restricted rotation/rank statements formally accepted; declared general finite invariance scope checked | Restricted C7 formal gate PASS; OPEN general case | C8.6 and `test_c7_*`; no general classification |
| M06 Computational measurements | O07, frozen workload, operation/storage/exact-error report | Count convention, parameters and all metadata costs stated; exact error vs task reference; measured counts only, comparator in labelled side column | OPEN | No workload report |
| M07 Registry and duplicate search | O08, registration intake, duplicate search report | Search existing objects first; register accepted objects without renaming known results | OPEN | No submission or completed duplicate audit |
| M08 A4 release | O09, technical paper, CES, horizontal reproduction, release manifest | All applicable A4 gates pass; second checker reproduces from repository; founder authorization | Public release 1.0.1 | Maker ZIP only |

## Open obligations

- O01/C10.5: full admissible IFP successor factorization and autonomous
  selector derivation; required future readouts preserved.
- O02/O03/C6.6: general section/basis construction algorithm correctness and
  termination, including empty shapes: discharged by C6.6a-l (Th_coqc,
  coq/RMA_C66.v; 12/12 EXACT, plus the public per-prefix theorem
  `rma_c6_6b_column_invariant`). Open only: verification of the Python
  interpreter itself. C6.4/C6.5 rank claims are accepted per checker report.
- O04: physical agency can obtain the required sufficient queries from
  licensed accessible records; an abstract projection is not physical access.
- O05: general finite invariant-subspace and recurrence classification under
  admissible history-sensitive transitions.
- O06: number-genesis readout identification without presupposing the target.
- O07: freeze actual workload, parameters, exact reference, counts and costs;
  report measurements, not comparative superiority.
- O08: search-first duplicate audit and accepted-object registration.
- O09: independent formal acceptance, horizontal reproduction, leak check,
  repository verification, release decision.

## A4 checklist

Unchecked boxes remain pending final repository acceptance. The custodian
reports 59 assumption-closed Coq theorems, 57/57 EXACT groups; C4.3 has only a local n>=1 clarification. The prior ZIP execution was independently reproduced;
current archive acceptance remains pending. See docs/FORMAL_ACCEPTANCE.md.

### A4-F — Formal verification (custodian only)

- [ ] F01 Coq version pinned to 8.20.1.
- [ ] F02 Clean `make coq` builds successfully after custodian supplies sources.
- [x] F03 Zero warnings reported by custodian (formal run).
- [x] F04 No unproved proof declarations or assumptions reported for the 59 theorems.
- [ ] F05 Print Assumptions file enumerates every accepted proposition as Closed.
- [ ] F06 Exact semantic correspondence to each statement ID; split conclusions audited.
- [ ] F07 Formal gate applied to each milestone M01–M06.

### A4-P — Python

- [ ] P01 PEP 621 metadata validated by clean installation.
- [ ] P02 src/rma layout accepted.
- [ ] P03 Public API annotations audited.
- [ ] P04 Public API exercise and per-ID fixture inventory independently checked.
- [ ] P05 100% package statement coverage independently reproduced.
- [ ] P06 `ruff check .` clean.
- [ ] P07 Exact arithmetic verified; no floats in numerical checks.
- [ ] P08 Invalid input rejection and complete applicable hypothesis controls audited.
- [ ] P09 Normal/optimized frozen output identical; minimum Python 3.10 run.

### A4-L — Licensing and citation

- [ ] L01 REUSE 3.x specification compliance.
- [ ] L02 SPDX metadata present; frozen source and manifest exceptions recorded in REUSE.toml.
- [ ] L03 MIT and CC-BY-4.0 license texts under LICENSES/.
- [ ] L04 Code MIT; documentation CC-BY-4.0.
- [ ] L05 `reuse lint` passes.
- [ ] L06 `cffconvert --validate` passes.
- [ ] L07 Author metadata Yaoharee Lahtee only.

### A4-V — Version and CI

- [ ] V01 SemVer 2.0, initial candidate v0.1.0 retained as history; current package 1.1.0.
- [ ] V02 Package and citation current metadata consistent; immutable historical source exempted.
- [ ] V03 Keep a Changelog format.
- [ ] V04 GitHub Actions CI runs pytest and custodian's `make coq`.
- [ ] V05 CI fails closed and preserves findings.

### A4-R — Reproduction

- [ ] R01 `python scripts/reproduce.py` reproduces all executable ledger rows.
- [ ] R02 Every diagnostic row has exact test invocation; C10.5 explicitly NOT RUN.
- [ ] R03 C8 freeze preserved; new fixtures independently freeze/audit before acceptance.
- [ ] R04 Prior coverage finding and later correction retained.
- [ ] R05 Exact parameters and finite scope documented.
- [ ] R06 Different checker independently reproduces results from repository.

### A4-G — Governance

- [ ] G01 Every parent resolves and local dependencies are distinguished.
- [ ] G02 Axiom Guardian audited per milestone.
- [ ] G03 Every accepted mathematical proposition mapped to actual compiled proof.
- [ ] G04 Every diagnostic mapped to exact test.
- [ ] G05 Definition, PROPOSAL, finite_diagnostic, Th_coqc, OPEN distinct.
- [ ] G06 Claim ledger technical rows only.
- [ ] G07 Technical paper includes CES.
- [ ] G08 Duplicate search precedes registration.
- [ ] G09 Leak check, archive manifest and original statement-text comparison complete.
- [ ] G10 Repository visibility independently verified. Public release 1.0.1.
- [ ] G11 Founder authorizes publication separately. Public release 1.0.1.

## Evidence note

Maker run: 88 tests passed; 435/435 package statements covered; 1,807 frozen
cases; 66 executable ID rows pass, C10.5 NOT RUN. Earlier expanded coverage
was 98%, followed by additional tests. These are not formal acceptance or
measured application results. No formal source is part of the maker archive.
Independent v0.3.0 reproduction and formal report are recorded in
CLAIM_LEDGER.md and FORMAL_ACCEPTANCE.md. Actual proof-path mapping, current
Ruff acceptance, current archive reproduction and remaining A4 gates are pending.
