<!--
SPDX-FileCopyrightText: 2026 Yaoharee Lahtee
SPDX-License-Identifier: CC-BY-4.0
-->

# Known risks accepted at v1.0.0 (2026-12-08)

Accepted by the author with the merge approval. None is a known mathematical error; each is a limit of the audit's coverage.

- F1 / F3: no blind Coq spec files and no bridge lemmas. Fidelity rests on auditor reading (97/97 groups + C6.6b export now EXACT).
- F2: definition probes not run. Supporting definitions were read two-way for a subset only.
- F6(2): the four fidelity-classifier mutants were not run.
- F7: no full detached-conjunct scan (only C4.3).
- F10: C8 fixture sets compared by family totals only (1,807).
- F11: C8.7 well-posedness not read case by case.
- P14: statement-named tests not mapped one by one.
- V1 / V3: vacuity witnesses for 7 sampled IDs plus built-in fixtures only.
- Lean relies on `Classical.choice`. MathComp build uses `-w -all`.
- M05/M06 and C6.6 supplemental Python diagnostics are maker-side. Their scripts are not in the repo.
- C14.9 is proved on the abstract interface only.
- The private repo URL appears in the docs (pre-public item).
- Fresh `make lean` needs network for the Mathlib cache. This recheck's Lean step used a manifest-equal local cache.
- New (pre-public only): 7 historical commits still contain the removed Bilbao text. That is harmless while private; rewrite or squash before any public push if the founder wants it gone from history.
