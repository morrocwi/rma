<!--
SPDX-FileCopyrightText: 2026 Yaoharee Lahtee
SPDX-License-Identifier: CC-BY-4.0
-->

# Independent formal acceptance — 2026-12-08

Source: custodian report supplied in the research handoff. MEASURED on the
custodian machine; not independently compiled by the maker. This file is a
transcription of the reported aggregate results, not a compiler log.

| Item | Reported result |
|---|---|
| Toolchain | Coq 8.20.1, stdlib only, Q scalars |
| Compiled theorems | 59 |
| Errors | 0 |
| Warnings | 0 |
| Print Assumptions | Closed for all 59 |
| Admitted, Axiom, classical logic | None |
| Inventory groups EXACT | 57 of 57 |
| STRENGTHENED-HYP | 0; C4.3 local n>=1 is a clarification |
| FALSE | 0 |
| OPEN | C6.6 and C10.5 (outside the 57-group formal inventory) |
| C7.1 | First two identities for all rational q |
| C7.5 | Full minimum factorization dimension |
| C7.6 | Rank 3 via explicit inverse, unconditional in the stated witness |
| C8.7 | Original fixture specification ill-posed; clarified separately |

The corrected statement contract is STATEMENTS_v0.3.1.md. The historical
STATEMENTS.md is retained byte-for-byte from the preceding archive.
The formal tiers in CLAIM_LEDGER.md reflect the custodian report, not a
new maker proof. Actual Coq file paths, theorem names and individual
Print Assumptions records were not supplied in this handoff and must be
linked by the custodian; section 18 of the contract lists proposed names
only. No formal source is shipped by the maker. No Toledo registration
or independent verification of the parent orientation entry is inferred.
