# SPDX-FileCopyrightText: 2026 Yaoharee Lahtee
# SPDX-License-Identifier: MIT
# One command rebuilds the integrated tree:  make all
#   coq        Coq 8.20.1 build of coq/ plus the four assumptions targets
#              (expects 59 + 9 + 28 + 29 = 125 "Closed under the global context")
#   mathcomp   MathComp cross-check (Rocq 9.1.1 + rocq-mathcomp 2.5.0): 71 Closed
#   lean       Lean 4 / Mathlib cross-check: `lake build`, 20 `#print axioms` lines
#   python     pytest, coverage (fail under 100) and ruff
# Overrides: MC_COQC (default: opam exec --switch=coq818 -- coqc), LAKE, PYTHON.
# Before the first `make lean` on a clean machine run `make lean-cache`
# (downloads the prebuilt Mathlib .olean files; needs network).
MC_COQC ?= opam exec --switch=coq818 -- coqc
LAKE ?= lake
PYTHON ?= python3

.PHONY: all coq mathcomp lean lean-cache python

all: coq mathcomp lean python
	@echo "ALL OK: coq 125/125, mathcomp 71/71, lean 20/20, python"

coq:
	$(MAKE) -C coq coq
	$(MAKE) -C coq assumptions assumptions_c105 assumptions_c66 assumptions_m0506
	@test "$$(cat coq/ASSUMPTIONS.txt coq/ASSUMPTIONS_C105.txt coq/ASSUMPTIONS_C66.txt coq/ASSUMPTIONS_M0506.txt | grep -c 'Closed under the global context')" = 125
	@echo "coq: 125 Closed"

mathcomp:
	$(MAKE) -C coq_mathcomp assumptions COQC="$(MC_COQC)"
	@test "$$(grep -c 'Closed under the global context' coq_mathcomp/ASSUMPTIONS.txt)" = 71
	@echo "mathcomp: 71 Closed"

lean-cache:
	cd lean && $(LAKE) exe cache get

lean:
	cd lean && $(LAKE) build
	@test "$$(cd lean && $(LAKE) env lean RMA/Core.lean 2>&1 | grep -c 'propext')" = 20
	@echo "lean: 20 axioms lines"

python:
	PYTHONPATH=src $(PYTHON) -m coverage erase
	PYTHONPATH=src $(PYTHON) -m coverage run -m pytest -q -p no:cacheprovider
	$(PYTHON) -m coverage report --fail-under=100
	$(PYTHON) -m ruff check .
