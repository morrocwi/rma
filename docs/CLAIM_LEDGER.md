<!--
SPDX-FileCopyrightText: 2026 Yaoharee Lahtee
SPDX-License-Identifier: CC-BY-4.0
-->

# Claim ledger — 1.0.0rc1

Source: [corrected contract](STATEMENTS_v0.3.1.md); [frozen history](STATEMENTS.md); [errata](STATEMENTS_ERRATA.md).
Formal evidence: [baseline custodian report](FORMAL_ACCEPTANCE.md), [paper Appendix A](PAPER.md), and independent checker reports under ../coq/. Current integrated branch: `v1.0-rc`; 97 proposition groups; revised inventory 125 primary declarations, of which 124 were Closed in the measured clean-clone build; the additional C6.6b export awaits push and integrated verification. coqchk reports no axioms in the measured build. Branch pointers below are original proof branches. The historical baseline table is retained with its diagnostic provenance.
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
| RMA-C6.6 | Basis construction obligation (parent group; not separately counted) | Th_coqc | [`test_c6_6`](../tests/test_statements.py); C6.6a–l below | PASS; supplemental exact diagnostic independently rerun | Historical branch: 12/12 EXACT, 27/27 Closed; C6.6b export repair reported in current re-audit; `c6-6-check`, [RMA_C66.v](../coq/RMA_C66.v) | IDM:DECISION (IDM axiom, not yet in Toledo) |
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


## Accepted addenda — 40 proposition groups

Rows record the prior branch-level Th_coqc acceptance, with the C6.6b public-boundary fidelity repair explicitly qualified below; registry admission remains separate. These are mathematical statements, not claims of Python interpreter verification. The combined C14.6 row covers A/B/C; C14.7 includes the output application without counting it as an extra group. The source links resolve on integrated branch `v1.0-rc`; the branch column preserves independent proof provenance.

| ID | Claim | Tier | Formal status | Original branch | Source / declaration(s) |
|---|---|---|---|---|---|
| RMA-C6.6a | Elementary row-operation invariant | Th_coqc | EXACT; Closed | `c6-6-check` | [RMA_C66.v](../coq/RMA_C66.v) — `rma_c6_6a_row_invariant`, `rma_c6_6a_elementary` |
| RMA-C6.6b | Pivot invariant and finite termination | Th_coqc (existing declarations); export reported | A4 narrower public boundary; repair pushed; measured Coq 125/125 Closed (C66 28), coqchk no axioms, MathComp 71, Lean 20, pytest 88 | `c6-6-check` | [RMA_C66.v](../coq/RMA_C66.v) — `rma_c6_6b_pivot_bound`, `rma_c6_6b_scan_bounds`; additional `rma_c6_6b_column_invariant` (`v1.0-rc`, pushed) |
| RMA-C6.6c | Successful elimination is sound and complete | Th_coqc | EXACT; Closed | `c6-6-check` | [RMA_C66.v](../coq/RMA_C66.v) — `rma_c6_6c_solver_success` |
| RMA-C6.6d | Refusal is a constructive inconsistency certificate | Th_coqc | EXACT; Closed | `c6-6-check` | [RMA_C66.v](../coq/RMA_C66.v) — `rma_c6_6d_refusal`, `rma_c6_6d_empty_rows`, `rma_c6_6d_dichotomy` |
| RMA-C6.6e | Greedy basis selection preserves span and independence | Th_coqc | EXACT; Closed | `c6-6-check` | [RMA_C66.v](../coq/RMA_C66.v) — `rma_c6_6e_greedy_invariant` |
| RMA-C6.6f | Total constructor and minimum factorization dimension | Th_coqc | EXACT; Closed | `c6-6-check` | [RMA_C66.v](../coq/RMA_C66.v) — `rma_c6_6f_constructor`, `rma_c6_6f_seed_minimum` |
| RMA-C6.6g | Constructor resource bounds and degenerate shapes | Th_coqc | EXACT; Closed | `c6-6-check` | [RMA_C66.v](../coq/RMA_C66.v) — `rma_c6_6g_bounds_a`, `rma_c6_6g_zero_rank_b`, `rma_c6_6g_deficient_c`, `rma_c6_6g_solver_no_rows_d`, `rma_c6_6g_solver_no_columns_d` |
| RMA-C6.6h | Section construction, including reflexive identity | Th_coqc | EXACT; Closed | `c6-6-check` | [RMA_C66.v](../coq/RMA_C66.v) — `rma_c6_6h_identities`, `rma_c6_6h_section` |
| RMA-C6.6i | Validator correctness versus constructor correctness | Th_coqc | EXACT; Closed | `c6-6-check` | [RMA_C66.v](../coq/RMA_C66.v) — `rma_c6_6i_validator_a`, `rma_c6_6i_validator_b`, `rma_c6_6i_validator_c` |
| RMA-C6.6j | Exact row-span admission discharges the C5.7 caveat | Th_coqc | EXACT; Closed | `c6-6-check` | [RMA_C66.v](../coq/RMA_C66.v) — `rma_c6_6j_row_span`, `rma_c6_6j_linear_sufficient` |
| RMA-C6.6k | Ordered form constructor and legacy API correspondence | Th_coqc | EXACT; Closed | `c6-6-check` | [RMA_C66.v](../coq/RMA_C66.v) — `rma_c6_6k_form_constructor_a`, `rma_c6_6k_form_constructor_b` |
| RMA-C6.6l | Fixed exact degenerate and deficient witnesses | Th_coqc | EXACT; Closed | `c6-6-check` | [RMA_C66.v](../coq/RMA_C66.v) — `rma_c6_6l_finite_witnesses`, `rma_c6_6l_negative_controls` |
| RMA-C10.5a | History-mode fold and cache invariant | Th_coqc | EXACT; Closed | `c10-5-check` | [RMA_C105.v](../coq/RMA_C105.v) — `rma_c10_5a_mode_append` |
| RMA-C10.5b | Successor intertwining and image invariance | Th_coqc | EXACT; Closed | `c10-5-check` | [RMA_C105.v](../coq/RMA_C105.v) — `rma_c10_5b_successor` |
| RMA-C10.5c | Ordered append and observation reconstruction | Th_coqc | EXACT; Closed | `c10-5-check` | [RMA_C105.v](../coq/RMA_C105.v) — `rma_c10_5c_readout` |
| RMA-C10.5d | Restricted commuting successor and readout certificate | Th_coqc | EXACT; Closed | `c10-5-check` | [RMA_C105.v](../coq/RMA_C105.v) — `rma_c10_5d_commute` |
| RMA-C10.5e | Finite-horizon adaptive replay | Th_coqc | EXACT; Closed | `c10-5-check` | [RMA_C105.v](../coq/RMA_C105.v) — `rma_c10_5e_horizon` |
| RMA-C10.5f | Finite refusal certificates on admissible input fibers | Th_coqc | EXACT; Closed | `c10-5-check` | [RMA_C105.v](../coq/RMA_C105.v) — `rma_c10_5f_refusal` |
| RMA-C10.5g | Finite admission decision and termination | Th_coqc | EXACT; Closed | `c10-5-check` | [RMA_C105.v](../coq/RMA_C105.v) — `rma_c10_5g_decision` |
| RMA-C10.5h | Zero-dimensional reduction and rank-deficient boundary | Th_coqc | EXACT; Closed | `c10-5-check` | [RMA_C105.v](../coq/RMA_C105.v) — `rma_c10_5h_empty_image` |
| RMA-C10.5i | Nontrivial admitted adaptive reduction and refusals | Th_coqc | EXACT; Closed | `c10-5-check` | [RMA_C105.v](../coq/RMA_C105.v) — `rma_c10_5i_fixture` |
| RMA-C14.1 | Quadratic lift and finite composition | Th_coqc | EXACT; Closed | `m05-m06-check` | [RMA_M05.v](../coq/RMA_M05.v) — `rma_c14_1_lift_transfer` |
| RMA-C14.2 | One-edge query-space intertwining | Th_coqc | EXACT; Closed | `m05-m06-check` | [RMA_M05.v](../coq/RMA_M05.v) — `rma_c14_2_edge_intertwine` |
| RMA-C14.3 | Closure under allowed compositions | Th_coqc | EXACT; Closed | `m05-m06-check` | [RMA_M05.v](../coq/RMA_M05.v) — `rma_c14_3_path_closure` |
| RMA-C14.4 | Exact membership, constructive refusal | Th_coqc | EXACT; Closed | `m05-m06-check` | [RMA_M05.v](../coq/RMA_M05.v) — `rma_c14_4_membership_refusal` |
| RMA-C14.5 | Saturation termination and certificate construction | Th_coqc | EXACT; Closed | `m05-m06-check` | [RMA_M05_Sat.v](../coq/RMA_M05_Sat.v) — `rma_c14_5_saturation` |
| RMA-C14.6 | Finite provenance and generated-space characterization | Th_coqc | EXACT; Closed | `m05-m06-check` | [RMA_M05_Sat.v](../coq/RMA_M05_Sat.v) — `rma_c14_6A_provenance`; [RMA_M05.v](../coq/RMA_M05.v) — `rma_c14_6B_span`; [RMA_M05_Sat.v](../coq/RMA_M05_Sat.v) — `rma_c14_6C_degenerate` |
| RMA-C14.7 | Minimal invariant linear query dimension | Th_coqc | EXACT; Closed | `m05-m06-check` | [RMA_M05.v](../coq/RMA_M05.v) — `rma_c14_7_minimal_space`, `rma_c14_7_mutual`; [RMA_M05_Sat.v](../coq/RMA_M05_Sat.v) — `rma_c14_7_on_output` |
| RMA-C14.8 | Linear queries and combined query tasks | Th_coqc | EXACT; Closed | `m05-m06-check` | [RMA_M05.v](../coq/RMA_M05.v) — `rma_c14_8_combined_transfer`, `rma_c14_8_combined_closure`, `rma_c14_8_seed_identification` |
| RMA-C14.9 | Ordered adaptive replay through query coordinates | Th_coqc | EXACT; Closed (abstract equality-respecting interface) | `m05-m06-check` | [RMA_M05.v](../coq/RMA_M05.v) — `rma_c14_9_adaptive_replay` |
| RMA-C14.10 | Concrete diagonal-space noncollapse | Th_coqc | EXACT; Closed | `m05-m06-check` | [RMA_M05.v](../coq/RMA_M05.v) — `rma_c14_10_seed_refusal` |
| RMA-C14.11 | Fixed rational rotation: exact return classification | Th_coqc | EXACT; Closed | `m05-m06-check` | [RMA_M05.v](../coq/RMA_M05.v) — `rma_c14_11_return_classification`, `rma_c14_11_trivial_cases` |
| RMA-C14.12 | Supplied periodic word and finite return witness | Th_coqc | EXACT; Closed | `m05-m06-check` | [RMA_M05.v](../coq/RMA_M05.v) — `rma_c14_12_repeated_word`, `rma_c14_12_tape` |
| RMA-C15.1 | Exact counted primitive lengths | Th_coqc | EXACT; Closed | `m05-m06-check` | [RMA_M06.v](../coq/RMA_M06.v) — `rma_c15_1_primitive_counts` |
| RMA-C15.2 | Direct kernel output and operation count | Th_coqc | EXACT; Closed | `m05-m06-check` | [RMA_M06.v](../coq/RMA_M06.v) — `rma_c15_2_direct_counts` |
| RMA-C15.3 | Precomposed kernel output and operation count | Th_coqc | EXACT; Closed | `m05-m06-check` | [RMA_M06.v](../coq/RMA_M06.v) — `rma_c15_3_precomposed_counts` |
| RMA-C15.4 | Declared coordinate-selection admission | Th_coqc | EXACT; Closed | `m05-m06-check` | [RMA_M06.v](../coq/RMA_M06.v) — `rma_c15_4_coordinate_admission` |
| RMA-C15.5 | Logical retained-slot identities | Th_coqc | EXACT; Closed | `m05-m06-check` | [RMA_M06.v](../coq/RMA_M06.v) — `rma_c15_5_storage_slots` |
| RMA-C15.6 | Exact finite payload count recurrence | Th_coqc | EXACT; Closed | `m05-m06-check` | [RMA_M06.v](../coq/RMA_M06.v) — `rma_c15_6_bitlen`, `rma_c15_6_payload` |
| RMA-C15.7 | Frozen finite workload count table | Th_coqc | EXACT; Closed | `m05-m06-check` | [RMA_M06.v](../coq/RMA_M06.v) — `rma_c15_7_alphabet`, `rma_c15_7_frozen_table` |

## Reproduction records

| Record | Exact check | Maker result | Independent acceptance |
|---|---|---|---|
| C8 frozen cases | `python -m rma.check` | 1807 | v0.3.0 PASS, custodian reported; current archive rerun required |
| Optimized equivalence | `python scripts/reproduce.py` | identical output | v0.3.0 PASS |
| All indexed fixture rows | `python scripts/reproduce.py` | 66 PASS; C10.5 NOT RUN | v0.3.0 PASS |
| Full pytest suite | `python -m pytest -q` | 86 passed (historical maker baseline) | historical baseline PASS; integrated re-audit: 88 passed |
| Package statement coverage | `coverage run -m pytest -q`; `coverage report --fail-under=100` | 435/435 (historical baseline) | integrated re-audit: 100% statement and branch coverage |
| Previous expanded coverage run | prior maker execution | 98%; retained finding | not an acceptance pass |
| Hypothesis mutation | [`test_hypothesis_controls`](../tests/test_statements.py) and indexed negative controls | partial | pending |
| Coq statement and assumption acceptance | [custodian report](FORMAL_ACCEPTANCE.md) | not run by maker | Historical baseline: 59 Closed; 57/57 EXACT; current pointers in PAPER.md Appendix A |
| Ruff | `ruff check .` | prior corrections retained; unavailable locally | Historical v0.3.0 FAIL (14); integrated 1.0.0rc1 PASS |
| REUSE, CFF, leak scan | README commands | historical baseline check | v0.3.0 PASS; integrated 1.0.0rc1 REUSE compliant, cffconvert PASS, leak checks clean |
| Minimum Python 3.10, clean install | README commands | NOT VERIFIED | pending |

No fixture result is Th_coqc. The formal tiers are based on the independent checker report, not Python execution. C6.6 is formally CLOSED by C6.6a–l; the independent diagnostic reproduced 591 solved, 270 refused and 1,621 basis/section cases (15 zero-rank). The full C10.5 / O-IFP-BRIDGE remains OPEN; restricted C10.5a–i are accepted. C8 execution rows remain finite_diagnostic.

## Integrated independent A4 evidence

Independent A4 auditor MEASURED (earlier audit): 124/124 Coq Closed, coqchk no axioms; MathComp 71/71 Closed; Lean 20 declarations with standard three axioms only; 25/25 sampled theorems EXACT with carriers quoted; seven compiling vacuity witnesses; every paper number reproduced; frozen statements byte-identical and all eight historical parent citations retired. Earlier integrated pytest 86 passed, statement coverage 100%, Ruff and cffconvert PASS, REUSE compliant, leak checks clean. These do not prove interpreter correctness or physical applicability. Overall release acceptance HOLD for bookkeeping and author decision.

### Current re-audit and C6.6b export

Independent A4 re-audit (MEASURED, reported): 13 of 17 previous FAILs now PASS; clean-clone `make all` exit 0 in 274 s; Coq 124 Closed, coqchk no axioms; MathComp 71; Lean 20; pytest 88 passed, 100% statement and branch coverage.

The independent A4 re-audit read 97/107 groups directly (all groups with formal theorems): 96 were EXACT or STRONGER and C6.6b was narrower at its public theorem boundary. The custodian reports the repair `rma_c6_6b_column_invariant` (in `coq/RMA_C66.v`, intended integrated branch `v1.0-rc`, pushed). This exports the frozen column invariant; no proposition or group count changes. Revised inventory: 125 primary declarations in 97 groups; measured clean-clone inventory before that repair: 124 Closed. The 125-declaration integrated assumptions/build rerun is measured: Coq 125/125 Closed (C66 28), coqchk no axioms, MathComp 71, Lean 20, pytest 88.

Release acceptance HOLD.
