# SPDX-FileCopyrightText: 2026 Yaoharee Lahtee
# SPDX-License-Identifier: MIT
# One command rebuilds the integrated tree:  make all
#   coq        Coq 8.20.1 build of coq/ plus the four assumptions targets
#              (expects 59 + 9 + 28 + 29 = 125 "Closed under the global context")
#   mathcomp   MathComp cross-check (Rocq 9.1.1 + rocq-mathcomp 2.5.0): 71 Closed
#   lean       Lean 4 / Mathlib cross-check: `lake build`, 20 `#print axioms` lines
#   data       fetch + SHA-256-verify the pinned MATPOWER case files (needs network once)
#   results    regenerate results/ (needs data); verifies results/HASHES
#   python     (needs data, results) pytest, coverage (fail under 100) and ruff
#   cf         v1.2 continued-fraction bridge: examples, independent checker, its tests
# Overrides: MC_COQC (default: opam exec --switch=coq818 -- coqc), LAKE, PYTHON.
# Before the first `make lean` on a clean machine run `make lean-cache`
# (downloads the prebuilt Mathlib .olean files; needs network).
MC_COQC ?= opam exec --switch=coq818 -- coqc
LAKE ?= lake
PYTHON ?= python3

.PHONY: manifest check-manifest coq-cf mutants-cf all coq mathcomp lean lean-cache python data results benchmark cf cf-check cf-examples

all: coq mathcomp lean python
	@echo "ALL OK: coq 125/125, mathcomp 71/71, lean 20/20, python"

coq:
	$(MAKE) -C coq coq
	$(MAKE) -C coq assumptions assumptions_c105 assumptions_c66 assumptions_m0506
	@test "$$(cat coq/ASSUMPTIONS.txt coq/ASSUMPTIONS_C105.txt coq/ASSUMPTIONS_C66.txt coq/ASSUMPTIONS_M0506.txt | grep -c 'Closed under the global context')" = 125
	@echo "coq: 125 Closed"
	$(MAKE) -C coq assumptions_cf
	@test "$$(grep -c 'Closed under the global context' coq/ASSUMPTIONS_CF.txt)" = 28
	@echo "coq-cf: 28 Closed"

coq-cf:
	$(MAKE) -C coq assumptions_cf coqchk_cf

mutants-cf:
	$(MAKE) -C coq mutants_cf

# MANIFEST.sha256 = every tracked file except itself, lexical path order.
manifest:
	git ls-files | grep -v '^MANIFEST.sha256$$' | LC_ALL=C sort | xargs -d '\n' sha256sum > MANIFEST.sha256

check-manifest:
	cd $(CURDIR) && sha256sum -c --quiet MANIFEST.sha256
	@echo "manifest: 0 failures"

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

data:
	$(PYTHON) scripts/fetch_data.py

# Regenerates every results file that is not a timing measurement.
# case14_inputs.json and case14_certificates.json carry upstream data values
# and are NOT committed (the case files have no upstream licence);
# results/build_dependent/ depends on the numpy BLAS build and is NOT
# committed either (see results/HASHES and docs/KNOWN_RISKS.md N1, N7).
# Timings (results/benchmark_*) come from `make benchmark` and vary per run.
results: data
	$(PYTHON) examples/case14_observability.py
	$(PYTHON) scripts/model_sanity.py
	$(PYTHON) checker/check_certificates.py results/case14_certificates.json
	$(PYTHON) scripts/mutation_test.py
	$(PYTHON) scripts/comparators.py
	sha256sum -c results/HASHES

benchmark: data
	$(PYTHON) scripts/benchmark.py

# v1.2 continued-fraction bridge: regenerate the exact example outputs, then
# re-check every certificate with the independent checker (imports no rma).
cf-examples:
	PYTHONPATH=src $(PYTHON) examples/contfrac_examples.py examples/out
	PYTHONPATH=src $(PYTHON) examples/constants_examples.py examples/out

cf-check: cf-examples
	$(PYTHON) checker/check_contfrac.py examples/out/contfrac_certificates.json
	$(PYTHON) checker/check_constants.py examples/out/constants.json
	$(PYTHON) checker/check_angles.py examples/out/angles.json

cf: cf-check
	PYTHONPATH=src $(PYTHON) -m pytest -q -p no:cacheprovider tests/test_contfrac.py tests/test_check_contfrac.py tests/test_constants.py tests/test_rotation.py tests/test_check_constants.py tests/test_check_angles.py

python: data results cf-check
	PYTHONPATH=src $(PYTHON) -m coverage erase
	PYTHONPATH=src $(PYTHON) -m coverage run -m pytest -q -p no:cacheprovider
	$(PYTHON) -m coverage report --fail-under=100
	$(PYTHON) -m ruff check .
