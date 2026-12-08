# SPDX-FileCopyrightText: 2026 Yaoharee Lahtee
# SPDX-License-Identifier: MIT
# RMA formal check build.  Targets: coq, assumptions.
COQC ?= coqc
FLAGS := -Q . RMA
VFILES := RMA_M00_Base.v RMA_M00_Rank.v RMA_M01_Scalar.v RMA_M02_Compose.v \
          RMA_M03_Adaptive.v RMA_M04_Readout.v RMA_M05_Rotation.v

.PHONY: coq assumptions

# Rebuilds every file in dependency order on each call.
coq:
	@set -e; for f in $(VFILES); do echo "COQC $$f"; $(COQC) $(FLAGS) $$f; done

assumptions: coq
	@echo '(* SPDX-License-Identifier: MIT *)' > Assumptions_check.v
	@echo 'From RMA Require Import RMA_M00_Base RMA_M00_Rank RMA_M01_Scalar RMA_M02_Compose RMA_M03_Adaptive RMA_M04_Readout RMA_M05_Rotation.' >> Assumptions_check.v
	@for t in $$(grep -ho '^Theorem rma_c[0-9a-z_]*' $(VFILES) | awk '{print $$2}'); do \
	  echo "Locate $$t. Print Assumptions $$t." >> Assumptions_check.v; done
	@$(COQC) $(FLAGS) Assumptions_check.v > ASSUMPTIONS.txt 2>&1
	@echo "theorems: $$(grep -c "Print Assumptions" Assumptions_check.v)"
	@echo "closed:   $$(grep -c 'Closed under the global context' ASSUMPTIONS.txt)"
