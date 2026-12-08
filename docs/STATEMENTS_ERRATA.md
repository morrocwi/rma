<!--
SPDX-FileCopyrightText: 2026 Yaoharee Lahtee
SPDX-License-Identifier: CC-BY-4.0
-->

# Statement errata and metadata notes

Historical proposals and current accepted corrections are recorded below.
None of these entries alter STATEMENTS.md. That file is a
manual raw-text reconstruction of the original chat contract, not a verified
byte-identical export. The custodian's already accepted text is the formal
comparison authority. Any discrepancy found during comparison must be fixed
as a transcription correction, not a change of proposition.

| ID | Old | New (proposed or metadata only) | Reason |
|---|---|---|---|
| Header | Version 0.1.0; LicenseRef-Research | Current package 0.3.0; docs CC-BY-4.0 | Historical contract frozen; current license and version apply to the handoff. REUSE override records current license without editing the source. |
| C5.2 | Equivalently, the finite matrix certificate is | Under the stated hypotheses, the finite matrix certificate also holds; equality for every seed in Seeds(d) is equivalent to matrix equality | Equality at one supplied seed alone does not imply matrix equality. Both original conclusions follow from the stated hypotheses. |
| C6.6 / O02 / O03 | Extension must expose R and J; section construction pending | Python now returns checked W,B,L,R,J and constructs D=J*R with PDP=P | Implementation supplied; universal correctness/termination and minimality remain formal obligations. |
| C8.6 | Check RMA-C7.1 | Frozen runner checks the two-tick equality; `test_c7_1` additionally checks the fourth-power and special cases | Do not expand the old frozen count retroactively. |
| C8.8 | 17 pytest tests; 275/275 statements | Historical Part 2 result retained; current maker rerun 86 tests, 435/435 statements | Separate execution records, not amendments to the freeze. |
| C12–C13 | Not included in the current Part 2 package | `FiniteSystem`, `admit` and their indexed tests now implement the finite-table checks | Current package evidence only. |
| Parents | Some parent fields include RMA-C identifiers | Those identifiers are local dependencies, not registered Toledo parents | Canonical lineage remains distinct from local dependencies. |
| Section 1 / C7 | EQ-001/P.11.v1 supplies conditional orientation structure | It is an existing complexification-gate entry, untagged/unverified; no formal status inherited | Registry existence is not proof status. |
| C10.5 | OPEN | OPEN | No finite diagnostic discharges full IFP factorization. |
| Section 20 | Next executable revision should implement C12-C13 and C6 certificates | Delivered in package 0.3.0 | Historical handoff unchanged. |

Historical note: at the time of the initial table, the checker fix list had
not been received. The current correction table below supersedes pending
formal-status notes.

## v0.3.1 transcription reconciliation

The custodian reported that all statement IDs matched the frozen chat contract
except an omitted C5.7 Python correspondence caveat. That caveat has been
restored verbatim; the historical SRC/RSN/EVAL/Simulation footer was moved to
[STATEMENTS_PROVENANCE.md](STATEMENTS_PROVENANCE.md). No proposition was edited.
The current Python certificate field `decoder` denotes the unchanged
mathematical L matrix.


## v0.3.1 independent checker reconciliation

The corrected contract is [STATEMENTS_v0.3.1.md](STATEMENTS_v0.3.1.md).
The original STATEMENTS.md is frozen, with the prior C5.7 transcription
repair and footer relocation already applied. No additional historical bytes
are edited in this handoff.

| ID | Old | New | Reason |
|---|---|---|---|
| C4.3 | Local hypothesis starts "For each i=1,...,n" | Explicit local hypothesis n>=1, then the same local ledger identity | Clarification only. The custodian confirmed C4.3 EXACT because the frozen common C4 carrier already declares n>=1. Restating it locally avoids an out-of-context reading. No formula or domain changes. |
| C8.7 | Counts only: 1 + 27 + 2 + 2 | Explicit ordered words, 9 seeds per word, exact output table, two projection inputs and boolean outcomes, two adaptive inputs and complete expected outputs in corrected C8.7 | ILL-POSED fixture description; clarify existing frozen cases, no retroactive count changes. |
| C8.6 | Check RMA-C7.1 | Frozen check is the two-tick equality on the three declared damping values; other conclusions checked separately | Preserve the original finite runner scope. |
| C7.1 | q tied to restricted lambda for both identities | A(q)^2=-q*I_2 and A(q)^4=q^2*I_2 for every supplied q in Q; retain scalar-domain hypotheses for the lambda special cases | Stronger exact algebraic result reported by checker; no expansion of physical admissibility. |
| C7.5 | Rank machinery pending; rank equals parity count | Rank equals parity count, with rank defined as smallest dimension through which W factors; remove pending-rank note | Full proof reported. |
| C7.6 | Statement C conditional on rank bridge | rank(W)=3; remove conditional note; give explicit inverse V for exact witness | Full proof via explicit inverse reported. |
| IDM parent labels | IDM A1 READOUT, IDM A2 FOLD, IDM A3 DECISION as parent labels | IDM:READOUT, IDM:FOLD, IDM:DECISION, each marked IDM axiom, not yet in Toledo | These are not Toledo registry codes. |
| C7.1, C7.2, O05 and source boundary | EQ-001/P.11.v1 as parent | Unverified, tier untagged, historical background only; derivation uses local C9/C7.1 and finite FOLD | No inherited proof status or unverified derivational premise. |
| Internal RMA parents | Local RMA IDs in parent fields | Local dependencies only; registry admission PROPOSAL, even for Th_coqc results | Formal acceptance is not Toledo registration. |
| Formal tiers | PROPOSAL across the inventory | 57/57 EXACT groups: Th_coqc per custodian; C6.6 and C10.5 OPEN; C8.1-C8.8 finite_diagnostic | 59 compiled declarations reported; no C8 execution row promoted to Th_coqc. |
| C5.7 | Restored caveat | Unchanged verbatim in both contracts | Python row-span / certified factorization equivalence remains separately tracked. |


## C10.5 independent acceptance and lineage reconciliation

Evidence: custodian reports MEASURED Coq 8.20.1 results for C10.5a-i:
9/9 EXACT, 9/9 Closed, zero errors, zero warnings; C10.5i reproduced
exactly over Q. Formal acceptance applies to the restricted statements
only. O-IFP-BRIDGE remains OPEN. No source-state IFP factorization was
claimed or accepted. The maker does not assign unreported theorem names.

| ID | Old | New | Reason |
|---|---|---|---|
| Historical footer | SRC/RSN/EVAL/Simulation footer at end of STATEMENTS.md | Moved verbatim to STATEMENTS_PROVENANCE.md | Metadata relocation already applied in v0.3.1; explicitly logged now. No mathematical statement change. |
| D105.2 | Prior transition parent `weld/M.01.v1` (RETIRED; prohibited as an active parent) plus EQ-015/M.02.v1 and IDM:FOLD | none in Toledo for finite mode/branch construction; IDM:FOLD (named IDM axiom); weld/M.03.v1 for question-relative finite-horizon scope only | Custodian verified BORROWED-LOADBEARING status of the retired parent and SPLIT-IMPORT-COQ-LINK action. Mode and branch tables are declared finite definitions, not derived from that parent. |
| C10.5f | deterministic reduced rule | A function respecting rational equality of the retained vector, with the same mode, ordered Tape and context | Clarification of extensionality; no change to accepted rational statement. |
| C10.5g | Nested finite loops as displayed | SEC first; ascending branches, SUCC then ascending APP; ascending modes, LIN then ascending QUAD; row-major matrix scan; stop at first failure | Clarification of existing pseudocode order; unchanged bound and test predicates. |
| C10.5i, Statement C | Modify one object at a time, retaining the rest of Statement A | Each modified family satisfies the D105.1-D105.4 carrier (shapes, rational entries, symmetry, valid tables and SEC); the residual equalities under test need not hold | Clarification; the negative controls remain inside the mathematical input carrier. |
| C10.5a-i | PROPOSAL in original delivery | Th_coqc per custodian; registry admission PROPOSAL | Independent formal acceptance of nine restricted groups; no transfer to full IFP. |
| C10.5 / O-IFP-BRIDGE | OPEN | OPEN | Full source carrier, autonomous generation and commuting/readout lemma remain unresolved. |

The file STATEMENTS_C10_5_RECONCILED.md applies the D105.2 lineage fix
and three clarifications only. Its original proposal-tier labels remain
historical in the statement text; use this acceptance record for current
formal status. The accepted source STATEMENTS_C10_5.md is preserved.

## Active baseline lineage cleanup before v1.0

A literal scan found additional references to the same retired code in
the frozen historical STATEMENTS.md (eight occurrences), active
STATEMENTS_v0.3.1.md (eight), CLAIM_LEDGER.md (five), and RMA.md (three).
Historical STATEMENTS.md stays frozen and is not an active parent list.
The accompanying baseline lineage patch changes the three active files
only; the following are the exact categories of changes.

| ID / location | Old | New | Reason |
|---|---|---|---|
| Source boundary (STATEMENTS_v0.3.1; RMA.md) | Retired root-weld derivational reference | EQ-015/M.02.v1 interface only; in RMA.md, L_R/M.20.v1, L_R/M.21.v1, L_R/M.22.v1 for symmetry, zero row sum and constant-vector kernel only | Registry row existence and scope checked; no step derivation inferred. |
| D04 | Retired root parent | EQ-009/E.01.v1 for append semantics; none in Toledo for operator construction | Declared finite mathematical carrier. |
| C9.1; scalar paper section; ledger | Retired root parent plus stepper parent | IFP ME v2.6 page 3, declared Reader realization; none in Toledo for restricted scalar update | Source-defined restricted equation; no root-forcing claim. |
| C9.2; ledger | Retired root parent | Local C9.1, registry PROPOSAL; IDM:DECISION | Algebraic uniqueness from explicit nonzero coefficient. |
| C10.1, C10.3; ledger | Retired root parent | IDM:FOLD; none in Toledo for supplied adaptive-execution construction | Finite word replay and concatenation. |
| C10.4; ledger | Retired root parent | weld/E.06.v1 noncollapse; local C9, registry PROPOSAL | Explicit witness, not a full-IFP derivation. |
| Adaptive paper section | Retired root parent | Retain existing admission, append and noncollapse parents only | Supplied selector, not autonomous physics. |
| O06 | Retired root parent | IDM:DECISION; none in Toledo for proposed number-genesis bridge | Open obligation, not a derivation. |

Other delivered addenda STATEMENTS_C6_6.md and STATEMENTS_M05_M06.md
contain zero literal occurrences of the retired parent. The earlier
C6.6_ADDENDUM working copy also contains zero. This is a targeted scan,
not a claim that the entire registry contamination ledger has been audited.
The patch is a proposed metadata reconciliation; custodian must verify
its application to the active repository. No Coq source, mathematical
formula, hypothesis, conclusion or frozen historical statement is changed
by the baseline metadata patch.
