# SPDX-FileCopyrightText: 2026 Yaoharee Lahtee
# SPDX-License-Identifier: MIT
# RMA formal check build.  Targets: coq, assumptions, assumptions_c105, assumptions_c66, assumptions_m0506.
COQC ?= coqc
FLAGS := -Q . RMA
BASEFILES := RMA_M00_Base.v RMA_M00_Rank.v RMA_M01_Scalar.v RMA_M02_Compose.v \
          RMA_M03_Adaptive.v RMA_M04_Readout.v RMA_M05_Rotation.v
C66FILES := RMA_C66.v
VFILES := $(BASEFILES) RMA_C105.v $(C66FILES) RMA_M05.v RMA_M05_Sat.v RMA_M06.v RMA_CF_Bracket.v

.PHONY: coq assumptions assumptions_c105 assumptions_c66 assumptions_m0506 coq-cf assumptions_cf coqchk_cf mutants_cf

# v1.2 continued-fraction bracket (NEW DERIVATION / PROPOSAL, not in Toledo).
coq-cf:
	@echo "COQC RMA_CF_Bracket.v"; $(COQC) $(FLAGS) RMA_CF_Bracket.v

assumptions_cf: coq-cf
	@$(COQC) $(FLAGS) Assumptions_CF.v > ASSUMPTIONS_CF.txt 2>&1
	@echo "theorems: $$(grep -c 'Print Assumptions' Assumptions_CF.v)"
	@echo "closed:   $$(grep -c 'Closed under the global context' ASSUMPTIONS_CF.txt)"
	@test "$$(grep -vc 'Closed under the global context' ASSUMPTIONS_CF.txt)" = 0

coqchk_cf: coq-cf
	coqchk -silent -Q . RMA RMA.RMA_CF_Bracket

# Every mutant must FAIL to compile (killed). A compiling mutant is a failure.
mutants_cf: coq-cf
	@set -e; killed=0; total=0; for f in mutants_cf/m*.v; do total=$$((total+1)); \
	  if $(COQC) -Q . RMA $$f > /dev/null 2>&1; then echo "SURVIVED $$f"; exit 1; else killed=$$((killed+1)); fi; done; \
	  echo "mutants_cf: $$killed/$$total killed"

# Rebuilds every file in dependency order on each call.
coq:
	@set -e; for f in $(VFILES); do echo "COQC $$f"; $(COQC) $(FLAGS) $$f; done

assumptions: coq
	@echo '(* SPDX-License-'"Identifier: MIT *)" > Assumptions_check.v
	@echo 'From RMA Require Import RMA_M00_Base RMA_M00_Rank RMA_M01_Scalar RMA_M02_Compose RMA_M03_Adaptive RMA_M04_Readout RMA_M05_Rotation.' >> Assumptions_check.v
	@for t in $$(grep -ho '^Theorem rma_c[0-9a-z_]*' $(BASEFILES) | awk '{print $$2}'); do \
	  echo "Locate $$t. Print Assumptions $$t." >> Assumptions_check.v; done
	@$(COQC) $(FLAGS) Assumptions_check.v > ASSUMPTIONS.txt 2>&1
	@echo "theorems: $$(grep -c "Print Assumptions" Assumptions_check.v)"
	@echo "closed:   $$(grep -c 'Closed under the global context' ASSUMPTIONS.txt)"

# Addendum C10.5 (docs/STATEMENTS_C10_5.md): separate assumption record.
assumptions_c105: coq
	@echo 'From RMA Require Import RMA_C105.' > Assumptions_C105.v
	@for t in $$(grep -ho '^Theorem rma_c10_5[a-z_]*' RMA_C105.v | awk '{print $$2}'); do \
	  echo "Locate $$t. Print Assumptions $$t." >> Assumptions_C105.v; done
	@$(COQC) $(FLAGS) Assumptions_C105.v > ASSUMPTIONS_C105.txt 2>&1
	@echo "theorems: $$(grep -c "Print Assumptions" Assumptions_C105.v)"
	@echo "closed:   $$(grep -c 'Closed under the global context' ASSUMPTIONS_C105.txt)"

# Addendum C6.6 (docs/STATEMENTS_C6_6.md): Print Assumptions on every Theorem rma_c6_6*.
assumptions_c66: coq
	@echo 'From RMA Require Import RMA_C66.' > Assumptions_check_c66.v
	@for t in $$(grep -ho '^Theorem rma_c6_6[0-9a-z_]*' $(C66FILES) | awk '{print $$2}'); do \
	  echo "Locate $$t. Print Assumptions $$t." >> Assumptions_check_c66.v; done
	@$(COQC) $(FLAGS) Assumptions_check_c66.v > ASSUMPTIONS_C66.txt 2>&1
	@echo "theorems: $$(grep -c "Print Assumptions" Assumptions_check_c66.v)"
	@echo "closed:   $$(grep -c 'Closed under the global context' ASSUMPTIONS_C66.txt)"

# Addenda M05-M06 (docs/STATEMENTS_M05_M06.md): separate assumption record.
assumptions_m0506: coq
	@echo 'From RMA Require Import RMA_M05 RMA_M05_Sat RMA_M06.' > Assumptions_M0506.v
	@for t in $$(grep -ho '^Theorem rma_c1[45]_[0-9a-zA-Z_]*' RMA_M05.v RMA_M05_Sat.v RMA_M06.v | awk '{print $$2}'); do \
	  echo "Locate $$t. Print Assumptions $$t." >> Assumptions_M0506.v; done
	@$(COQC) $(FLAGS) Assumptions_M0506.v > ASSUMPTIONS_M0506.txt 2>&1
	@echo "theorems: $$(grep -c "Print Assumptions" Assumptions_M0506.v)"
	@echo "closed:   $$(grep -c 'Closed under the global context' ASSUMPTIONS_M0506.txt)"
