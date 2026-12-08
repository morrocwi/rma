# SPDX-FileCopyrightText: 2026 Yaoharee Lahtee
# RMA formal check build.  Targets: coq, assumptions, assumptions_c66.
COQC ?= coqc
FLAGS := -Q . RMA
VFILES := RMA_M00_Base.v RMA_M00_Rank.v RMA_M01_Scalar.v RMA_M02_Compose.v \
          RMA_M03_Adaptive.v RMA_M04_Readout.v RMA_M05_Rotation.v
C66FILES := RMA_C66.v

.PHONY: coq assumptions assumptions_c66

# Rebuilds every file in dependency order on each call.
coq:
	@set -e; for f in $(VFILES) $(C66FILES); do echo "COQC $$f"; $(COQC) $(FLAGS) $$f; done

assumptions: coq
	@echo 'From RMA Require Import RMA_M00_Base RMA_M00_Rank RMA_M01_Scalar RMA_M02_Compose RMA_M03_Adaptive RMA_M04_Readout RMA_M05_Rotation.' > Assumptions_check.v
	@for t in $$(grep -ho '^Theorem rma_c[0-9a-z_]*' $(VFILES) | awk '{print $$2}'); do \
	  echo "Locate $$t. Print Assumptions $$t." >> Assumptions_check.v; done
	@$(COQC) $(FLAGS) Assumptions_check.v > ASSUMPTIONS.txt 2>&1
	@echo "theorems: $$(grep -c "Print Assumptions" Assumptions_check.v)"
	@echo "closed:   $$(grep -c 'Closed under the global context' ASSUMPTIONS.txt)"

# Addendum C6.6 (docs/STATEMENTS_C6_6.md): Print Assumptions on every Theorem rma_c6_6*.
assumptions_c66: coq
	@echo 'From RMA Require Import RMA_C66.' > Assumptions_check_c66.v
	@for t in $$(grep -ho '^Theorem rma_c6_6[0-9a-z_]*' $(C66FILES) | awk '{print $$2}'); do \
	  echo "Locate $$t. Print Assumptions $$t." >> Assumptions_check_c66.v; done
	@$(COQC) $(FLAGS) Assumptions_check_c66.v > ASSUMPTIONS_C66.txt 2>&1
	@echo "theorems: $$(grep -c "Print Assumptions" Assumptions_check_c66.v)"
	@echo "closed:   $$(grep -c 'Closed under the global context' ASSUMPTIONS_C66.txt)"
