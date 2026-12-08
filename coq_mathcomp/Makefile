# SPDX-FileCopyrightText: 2026 Yaoharee Lahtee
# SPDX-License-Identifier: MIT
# MathComp cross-check build.  Needs Rocq 9.1.1 + rocq-mathcomp 2.5.0.
# Example: make assumptions COQC="opam exec --switch=<switch> -- coqc"
COQC ?= coqc
FLAGS := -w -all -Q . RMAMC -Q _first RMA
FIRST := RMA_M00_Base.v RMA_M00_Rank.v
VFILES := RMA_MC_Tac.v RMA_MC_Base.v RMA_MC_C1_C4.v RMA_MC_C5_C6.v \
          RMA_MC_C10_C13.v RMA_MC_C9.v RMA_MC_C7_C11.v RMA_MC_C6L.v \
          RMA_MC_C7R.v RMA_MC_C76.v RMA_MC_Bridge.v

.PHONY: all first assumptions

all: first
	@set -e; for f in $(VFILES); do echo "COQC $$f"; $(COQC) $(FLAGS) $$f; done

# The first checker's base files are copied unchanged into _first/ and
# compiled with this toolchain, so the bridge can load them next to MathComp.
first:
	@mkdir -p _first
	@set -e; for f in $(FIRST); do cp ../coq/$$f _first/$$f; \
	  echo "COQC _first/$$f"; (cd _first && $(COQC) -w -all -Q . RMA $$f); done

assumptions: all
	@echo '(* SPDX-License-'"Identifier: MIT *)" > Assumptions_check.v
	@echo 'From RMAMC Require Import RMA_MC_Tac RMA_MC_Base RMA_MC_C1_C4 RMA_MC_C5_C6 RMA_MC_C10_C13 RMA_MC_C9 RMA_MC_C7_C11 RMA_MC_C6L RMA_MC_C7R RMA_MC_C76 RMA_MC_Bridge.' >> Assumptions_check.v
	@for t in $$(grep -ho '^Theorem [a-zA-Z0-9_]*' $(VFILES) | awk '{print $$2}'); do \
	  echo "Locate $$t. Print Assumptions $$t." >> Assumptions_check.v; done
	@$(COQC) $(FLAGS) Assumptions_check.v > ASSUMPTIONS.txt
	@echo "theorems: $$(grep -c 'Print Assumptions' Assumptions_check.v)"
	@echo "closed:   $$(grep -c 'Closed under the global context' ASSUMPTIONS.txt)"
