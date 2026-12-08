<!--
SPDX-FileCopyrightText: 2026 Yaoharee Lahtee
SPDX-License-Identifier: CC-BY-4.0
-->

# Claim ledger — v0.3.1

Source: [corrected contract](STATEMENTS_v0.3.1.md); [frozen history](STATEMENTS.md); [errata](STATEMENTS_ERRATA.md).
Formal evidence: [custodian report](FORMAL_ACCEPTANCE.md). Proposed identifier targets: corrected contract section 18; actual Coq paths and names are custodian-owned, not supplied.
Local RMA-C parents are dependencies, not Toledo codes; their registry status remains PROPOSAL until registered, even where formal tier is Th_coqc. IDM names below are axioms, not registry codes.

| ID | Claim | Tier | Exact check | Fixture status | Formal status | Parents/dependencies |
|---|---|---|---|---|---|---|
| RMA-C1.1 | Composition action | Th_coqc | [`test_c1_1`](../tests/test_statements.py) | PASS (maker; relayed) | EXACT; [report](FORMAL_ACCEPTANCE.md) | EQ-009/E.01.v1; IDM:FOLD (IDM axiom, not yet in Toledo) |
| RMA-C1.2 | Structural associativity | Th_coqc | [`test_c1_2`](../tests/test_statements.py) | PASS (maker; relayed) | EXACT; [report](FORMAL_ACCEPTANCE.md) | IDM:FOLD (IDM axiom, not yet in Toledo) |
| RMA-C1.3 | Two-sided identity | Th_coqc | [`test_c1_3`](../tests/test_statements.py) | PASS (maker; relayed) | EXACT; [report](FORMAL_ACCEPTANCE.md) | IDM:FOLD (IDM axiom, not yet in Toledo) |
| RMA-C1.4 | Append-only noninvertibility | Th_coqc | [`test_c1_4`](../tests/test_statements.py) | PASS (maker; relayed) | EXACT; [report](FORMAL_ACCEPTANCE.md) | EQ-009/E.01.v1 |
| RMA-C1.5 | Fixed-word fold | Th_coqc | [`test_c1_5`](../tests/test_statements.py) | PASS (maker; relayed) | EXACT; [report](FORMAL_ACCEPTANCE.md) | IDM:FOLD (IDM axiom, not yet in Toledo) |
| RMA-C1.6 | Local symmetry preservation | Th_coqc | [`test_c1_6`](../tests/test_statements.py) | PASS (maker; relayed) | EXACT; [report](FORMAL_ACCEPTANCE.md) | IDM:READOUT (IDM axiom, not yet in Toledo) |
| RMA-C2.1 | Implication hierarchy | Th_coqc | [`test_c2_1`](../tests/test_statements.py) | PASS (maker; relayed) | EXACT; [report](FORMAL_ACCEPTANCE.md) | weld/M.03.v1 |
| RMA-C2.2 | Aggregate composition | Th_coqc | [`test_c2_2`](../tests/test_statements.py) | PASS (maker; relayed) | EXACT; [report](FORMAL_ACCEPTANCE.md) | IDM:FOLD (IDM axiom, not yet in Toledo) |
| RMA-C2.3 | Composition congruences | Th_coqc | [`test_c2_3`](../tests/test_statements.py) | PASS (maker; relayed) | EXACT; [report](FORMAL_ACCEPTANCE.md) | weld/M.03.v1; IDM:FOLD (IDM axiom, not yet in Toledo) |
| RMA-C2.4 | Finite identification of symmetric forms | Th_coqc | [`test_c2_4`](../tests/test_statements.py) | PASS (maker; relayed) | EXACT; [report](FORMAL_ACCEPTANCE.md) | IDM:DECISION (IDM axiom, not yet in Toledo); weld/E.06.v1 |
| RMA-C2.5 | Finite identification of ordered operators | Th_coqc | [`test_c2_5`](../tests/test_statements.py) | PASS (maker; relayed) | EXACT; [report](FORMAL_ACCEPTANCE.md) | weld/E.06.v1; IDM:DECISION (IDM axiom, not yet in Toledo) |
| RMA-C2.6 | Strictness of the equivalence hierarchy | Th_coqc | [`test_c2_6`](../tests/test_statements.py) | PASS (maker; relayed) | EXACT; [report](FORMAL_ACCEPTANCE.md) | weld/M.03.v1; weld/E.06.v1 |
| RMA-C3.1 | Action covariance | Th_coqc | [`test_c3_1`](../tests/test_statements.py) | PASS (maker; relayed) | EXACT; [report](FORMAL_ACCEPTANCE.md) | IDM:READOUT (IDM axiom, not yet in Toledo); weld/M.02.v1 |
| RMA-C3.2 | Composition covariance | Th_coqc | [`test_c3_2`](../tests/test_statements.py) | PASS (maker; relayed) | EXACT; [report](FORMAL_ACCEPTANCE.md) | IDM:FOLD (IDM axiom, not yet in Toledo); weld/M.02.v1 |
| RMA-C3.3 | Coordinate round trip | Th_coqc | [`test_c3_3`](../tests/test_statements.py) | PASS (maker; relayed) | EXACT; [report](FORMAL_ACCEPTANCE.md) | IDM:READOUT (IDM axiom, not yet in Toledo) |
| RMA-C4.1 | Fixed-metric telescoping | Th_coqc | [`test_c4_1`](../tests/test_statements.py) | PASS (maker; relayed) | EXACT; [report](FORMAL_ACCEPTANCE.md) | IDM:FOLD (IDM axiom, not yet in Toledo) |
| RMA-C4.2 | Endpoint determines aggregate under fixed G | Th_coqc | [`test_c4_2`](../tests/test_statements.py) | PASS (maker; relayed) | EXACT; [report](FORMAL_ACCEPTANCE.md) | IDM:FOLD (IDM axiom, not yet in Toledo); weld/M.03.v1 |
| RMA-C4.3 | Changing-metric work ledger | Th_coqc | [`test_c4_3`](../tests/test_statements.py) | PASS (maker; relayed) | EXACT (existing n>=1, restated locally); [report](FORMAL_ACCEPTANCE.md) | IDM:FOLD (IDM axiom, not yet in Toledo) |
| RMA-C4.4 | Scalar evaluation of the ledger | Th_coqc | [`test_c4_4`](../tests/test_statements.py) | PASS (maker; relayed) | EXACT; [report](FORMAL_ACCEPTANCE.md) | IDM:FOLD (IDM axiom, not yet in Toledo) |
| RMA-C5.1 | Kernel residual certificate | Th_coqc | [`test_c5_1`](../tests/test_statements.py) | PASS (maker; relayed) | EXACT; [report](FORMAL_ACCEPTANCE.md) | weld/E.06.v1; IDM:READOUT (IDM axiom, not yet in Toledo) |
| RMA-C5.2 | Sufficient quadratic readout | Th_coqc | [`test_c5_2`](../tests/test_statements.py) | PASS (maker; relayed) | EXACT; [report](FORMAL_ACCEPTANCE.md) | weld/E.06.v1 |
| RMA-C5.3 | Finite necessity witnesses | Th_coqc | [`test_c5_3`](../tests/test_statements.py) | PASS (maker; relayed) | EXACT; [report](FORMAL_ACCEPTANCE.md) | weld/E.06.v1; IDM:DECISION (IDM axiom, not yet in Toledo) |
| RMA-C5.4 | Explicit noncollapse witness | Th_coqc | [`test_c5_4`](../tests/test_statements.py) | PASS (maker; relayed) | EXACT; [report](FORMAL_ACCEPTANCE.md) | weld/E.06.v1; IDM:DECISION (IDM axiom, not yet in Toledo) |
| RMA-C5.5 | Ordered-family reconstruction | Th_coqc | [`test_c5_5`](../tests/test_statements.py) | PASS (maker; relayed) | EXACT; [report](FORMAL_ACCEPTANCE.md) | weld/E.06.v1; IDM:FOLD (IDM axiom, not yet in Toledo) |
| RMA-C5.6 | Linear endpoint readout | Th_coqc | [`test_c5_6`](../tests/test_statements.py) | PASS (maker; relayed) | EXACT; [report](FORMAL_ACCEPTANCE.md) | weld/E.06.v1; weld/M.02.v1 |
| RMA-C5.7 | Row-factor certificate | Th_coqc | [`test_c5_7`](../tests/test_statements.py) | PASS (maker; relayed) | EXACT; [report](FORMAL_ACCEPTANCE.md) | weld/E.06.v1 |
| RMA-C6.1 | Exact quadratic coordinate lift | Th_coqc | [`test_c6_1`](../tests/test_statements.py) | PASS (maker; relayed) | EXACT; [report](FORMAL_ACCEPTANCE.md) | IDM:READOUT (IDM axiom, not yet in Toledo); IDM:FOLD (IDM axiom, not yet in Toledo) |
| RMA-C6.2 | Exact reconstruction from a supplied query basis | Th_coqc | [`test_c6_2`](../tests/test_statements.py) | PASS (maker; relayed) | EXACT; [report](FORMAL_ACCEPTANCE.md) | weld/E.06.v1; IDM:FOLD (IDM axiom, not yet in Toledo) |
| RMA-C6.3 | Finite completeness of coefficient identification | Th_coqc | [`test_c6_3`](../tests/test_statements.py) | PASS (maker; relayed) | EXACT; [report](FORMAL_ACCEPTANCE.md) | IDM:DECISION (IDM axiom, not yet in Toledo) |
| RMA-C6.4 | Minimum linear query dimension certificate | Th_coqc | [`test_c6_4`](../tests/test_statements.py) | PASS (maker; relayed) | EXACT; [report](FORMAL_ACCEPTANCE.md) | IDM:READOUT (IDM axiom, not yet in Toledo) |
| RMA-C6.5 | Minimum dimension from finite seed agreement | Th_coqc | [`test_c6_5`](../tests/test_statements.py) | PASS (maker; relayed) | EXACT; [report](FORMAL_ACCEPTANCE.md) | IDM:DECISION (IDM axiom, not yet in Toledo); weld/E.06.v1 |
| RMA-C6.6 | Basis construction obligation | OPEN | [`test_c6_6`](../tests/test_statements.py) | PASS (maker; relayed) | OPEN | IDM:DECISION (IDM axiom, not yet in Toledo) |
| RMA-C7.1 | Two-tick rotation identity | Th_coqc | [`test_c7_1`](../tests/test_statements.py) | PASS (maker; relayed) | EXACT + stronger result; [report](FORMAL_ACCEPTANCE.md) | EQ-001/P.11.v1 (unverified background, not derivational); RMA-C9 |
| RMA-C7.2 | Alternating prefix structure | Th_coqc | [`test_c7_2`](../tests/test_statements.py) | PASS (maker; relayed) | EXACT; [report](FORMAL_ACCEPTANCE.md) | EQ-001/P.11.v1 (unverified background, not derivational); IDM:FOLD (IDM axiom, not yet in Toledo) |
| RMA-C7.3 | Diagonal history closure | Th_coqc | [`test_c7_3`](../tests/test_statements.py) | PASS (maker; relayed) | EXACT; [report](FORMAL_ACCEPTANCE.md) | IDM:FOLD (IDM axiom, not yet in Toledo) |
| RMA-C7.4 | Two-query reconstruction | Th_coqc | [`test_c7_4`](../tests/test_statements.py) | PASS (maker; relayed) | EXACT; [report](FORMAL_ACCEPTANCE.md) | weld/E.06.v1; RMA-C6.1 |
| RMA-C7.5 | Exact parity rank classification | Th_coqc | [`test_c7_5`](../tests/test_statements.py) | PASS (maker; relayed) | EXACT + stronger result; [report](FORMAL_ACCEPTANCE.md) | RMA-C7.2; RMA-C7.3; IDM:READOUT (IDM axiom, not yet in Toledo) |
| RMA-C7.6 | Sharp three-query witness in the mixed sector | Th_coqc | [`test_c7_6`](../tests/test_statements.py) | PASS (maker; relayed) | EXACT + stronger result; [report](FORMAL_ACCEPTANCE.md) | RMA-C9; RMA-C1.5; RMA-C6.1 |
| RMA-C8.1 | Scalar fixtures | finite_diagnostic | [`test_c8_1`](../tests/test_statements.py) | PASS (maker; relayed) | N/A | IDM:DECISION (IDM axiom, not yet in Toledo) |
| RMA-C8.2 | Composition fixtures | finite_diagnostic | [`test_c8_2`](../tests/test_statements.py) | PASS (maker; relayed) | N/A | IDM:DECISION (IDM axiom, not yet in Toledo) |
| RMA-C8.3 | Associativity fixtures | finite_diagnostic | [`test_c8_3`](../tests/test_statements.py) | PASS (maker; relayed) | N/A | IDM:DECISION (IDM axiom, not yet in Toledo) |
| RMA-C8.4 | Coordinate fixtures | finite_diagnostic | [`test_c8_4`](../tests/test_statements.py) | PASS (maker; relayed) | N/A | IDM:DECISION (IDM axiom, not yet in Toledo) |
| RMA-C8.5 | Ledger fixtures | finite_diagnostic | [`test_c8_5`](../tests/test_statements.py) | PASS (maker; relayed) | N/A | IDM:DECISION (IDM axiom, not yet in Toledo) |
| RMA-C8.6 | Rotation fixtures | finite_diagnostic | [`test_c8_6`](../tests/test_statements.py) | PASS (maker; relayed) | N/A | IDM:DECISION (IDM axiom, not yet in Toledo) |
| RMA-C8.7 | Readout and adaptive controls | finite_diagnostic | [`test_c8_7`](../tests/test_statements.py) | PASS (maker; relayed) | N/A | IDM:DECISION (IDM axiom, not yet in Toledo) |
| RMA-C8.8 | Diagnostic outcome | finite_diagnostic | [`test_c8_8`](../tests/test_statements.py) | PASS (maker; relayed) | N/A | IDM:DECISION (IDM axiom, not yet in Toledo) |
| RMA-C9.1 | Scalar step residual | Th_coqc | [`test_c9_1`](../tests/test_statements.py) | PASS (maker; relayed) | EXACT; [report](FORMAL_ACCEPTANCE.md) | none in Toledo for the restricted scalar update; IFP ME v2.6, page 3 |
| RMA-C9.2 | Unique scalar successor | Th_coqc | [`test_c9_2`](../tests/test_statements.py) | PASS (maker; relayed) | EXACT; [report](FORMAL_ACCEPTANCE.md) | local RMA-C9.1 (registry PROPOSAL); IDM:DECISION (IDM axiom, not yet in Toledo) |
| RMA-C9.3 | Quadratic append | Th_coqc | [`test_c9_3`](../tests/test_statements.py) | PASS (maker; relayed) | EXACT; [report](FORMAL_ACCEPTANCE.md) | EQ-009/E.01.v1 |
| RMA-C9.4 | Scalar Tape balance | Th_coqc | [`test_c9_4`](../tests/test_statements.py) | PASS (maker; relayed) | EXACT; [report](FORMAL_ACCEPTANCE.md) | IDM:FOLD (IDM axiom, not yet in Toledo); EQ-009/E.01.v1 |
| RMA-C9.5 | Matrix form of scalar balance | Th_coqc | [`test_c9_5`](../tests/test_statements.py) | PASS (maker; relayed) | EXACT; [report](FORMAL_ACCEPTANCE.md) | RMA-C9.3; RMA-C9.4; IDM:DECISION (IDM axiom, not yet in Toledo) |
| RMA-C9.6 | Positive retention metric | Th_coqc | [`test_c9_6`](../tests/test_statements.py) | PASS (maker; relayed) | EXACT; [report](FORMAL_ACCEPTANCE.md) | IDM:READOUT (IDM axiom, not yet in Toledo) |
| RMA-C9.7 | Explicit restricted inverse | Th_coqc | [`test_c9_7`](../tests/test_statements.py) | PASS (maker; relayed) | EXACT; [report](FORMAL_ACCEPTANCE.md) | IDM:READOUT (IDM axiom, not yet in Toledo) |
| RMA-C10.1 | Executed-word replay | Th_coqc | [`test_c10_1`](../tests/test_statements.py) | PASS (maker; relayed) | EXACT; [report](FORMAL_ACCEPTANCE.md) | IDM:FOLD (IDM axiom, not yet in Toledo); none in Toledo for this adaptive-execution construction |
| RMA-C10.2 | Tape prefix preservation | Th_coqc | [`test_c10_2`](../tests/test_statements.py) | PASS (maker; relayed) | EXACT; [report](FORMAL_ACCEPTANCE.md) | EQ-009/E.01.v1; IDM:FOLD (IDM axiom, not yet in Toledo) |
| RMA-C10.3 | Finite execution composition | Th_coqc | [`test_c10_3`](../tests/test_statements.py) | PASS (maker; relayed) | EXACT; [report](FORMAL_ACCEPTANCE.md) | IDM:FOLD (IDM axiom, not yet in Toledo); none in Toledo for this adaptive-execution construction |
| RMA-C10.4 | Adaptive nonidentification witness | Th_coqc | [`test_c10_4`](../tests/test_statements.py) | PASS (maker; relayed) | EXACT; [report](FORMAL_ACCEPTANCE.md) | weld/E.06.v1 (noncollapse); local RMA-C9 (registry PROPOSAL) |
| RMA-C10.5 | Autonomous field closure obligation | OPEN | NOT RUN — O01 | NOT RUN | OPEN | weld/M.02.v1; weld/E.06.v1 |
| RMA-C11.1 | Equal endpoint and aggregate | Th_coqc | [`test_c11_1`](../tests/test_statements.py) | PASS (maker; relayed) | EXACT; [report](FORMAL_ACCEPTANCE.md) | RMA-C4.1; RMA-C9.5; weld/M.03.v1 |
| RMA-C11.2 | Unequal ordered history | Th_coqc | [`test_c11_2`](../tests/test_statements.py) | PASS (maker; relayed) | EXACT; [report](FORMAL_ACCEPTANCE.md) | EQ-009/E.01.v1; weld/E.06.v1; RMA-C2.1 |
| RMA-C11.3 | Finite aggregate collision certificate | Th_coqc | [`test_c11_3`](../tests/test_statements.py) | PASS (maker; relayed) | EXACT; [report](FORMAL_ACCEPTANCE.md) | weld/E.06.v1; IDM:DECISION (IDM axiom, not yet in Toledo) |
| RMA-C12.1 | One-step finite quotient certificate | Th_coqc | [`test_c12_1`](../tests/test_statements.py) | PASS (maker; relayed) | EXACT; [report](FORMAL_ACCEPTANCE.md) | weld/M.02.v1; weld/M.03.v1; weld/E.06.v1 |
| RMA-C12.2 | Finite-horizon quotient preservation | Th_coqc | [`test_c12_2`](../tests/test_statements.py) | PASS (maker; relayed) | EXACT; [report](FORMAL_ACCEPTANCE.md) | weld/M.02.v1; weld/M.03.v1 |
| RMA-C12.3 | Finite refusal certificate | Th_coqc | [`test_c12_3`](../tests/test_statements.py) | PASS (maker; relayed) | EXACT; [report](FORMAL_ACCEPTANCE.md) | weld/E.06.v1; IDM:DECISION (IDM axiom, not yet in Toledo) |
| RMA-C13.1 | Ordered append admissibility | Th_coqc | [`test_c13_1`](../tests/test_statements.py) | PASS (maker; relayed) | EXACT; [report](FORMAL_ACCEPTANCE.md) | EQ-009/E.01.v1; weld/E.06.v1 |
| RMA-C13.2 | Ordered finite-horizon replay | Th_coqc | [`test_c13_2`](../tests/test_statements.py) | PASS (maker; relayed) | EXACT; [report](FORMAL_ACCEPTANCE.md) | weld/M.02.v1; weld/E.06.v1; EQ-009/E.01.v1 |
| RMA-C13.3 | Refusal despite equal endpoint | Th_coqc | [`test_c13_3`](../tests/test_statements.py) | PASS (maker; relayed) | EXACT; [report](FORMAL_ACCEPTANCE.md) | weld/E.06.v1; EQ-009/E.01.v1 |


## Reproduction records

| Record | Exact check | Maker result | Independent acceptance |
|---|---|---|---|
| C8 frozen cases | `python -m rma.check` | 1807 | v0.3.0 PASS, custodian reported; current archive rerun required |
| Optimized equivalence | `python scripts/reproduce.py` | identical output | v0.3.0 PASS |
| All indexed fixture rows | `python scripts/reproduce.py` | 66 PASS; C10.5 NOT RUN | v0.3.0 PASS |
| Full pytest suite | `python -m pytest -q` | 86 passed | v0.3.0 PASS |
| Package statement coverage | `coverage run -m pytest -q`; `coverage report --fail-under=100` | 435/435 | v0.3.0 PASS |
| Previous expanded coverage run | prior maker execution | 98%; retained finding | not an acceptance pass |
| Hypothesis mutation | [`test_hypothesis_controls`](../tests/test_statements.py) and indexed negative controls | partial | pending |
| Coq statement and assumption acceptance | [custodian report](FORMAL_ACCEPTANCE.md) | not run by maker | 59 theorems Closed; 57/57 EXACT; actual proof paths pending attachment |
| Ruff | `ruff check .` | prior corrections retained; unavailable locally | v0.3.0 FAIL (14); current rerun required |
| REUSE, CFF, leak scan | README commands | current archive pending independent check | v0.3.0 PASS |
| Minimum Python 3.10, clean install | README commands | NOT VERIFIED | pending |

No fixture result is Th_coqc. The formal tiers are based on the independent checker report, not Python execution. C6.6 has passing bounded fixtures but remains OPEN as a general algorithm obligation.
