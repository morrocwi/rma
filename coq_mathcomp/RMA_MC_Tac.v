(* SPDX-License-Identifier: MIT *)
(* Scalar tactics for rat.  The Stdlib ring/field engine is registered on
   MathComp's rat with a theory proved from MathComp lemmas (no axiom).
   rnorm rewrites every operator instance to one canonical instance path,
   by conversion only, so that ring/field can reify the goal. *)
From Stdlib Require Import Ring Field.
From mathcomp Require Import all_boot all_order all_algebra.
Import GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Notation RT := (GRing.PzSemiRing.sort rat_rat__canonical__GRing_PzSemiRing).
Notation radd := (@Algebra.add rat_rat__canonical__Algebra_BaseAddMagma).
Notation ropp := (@Algebra.opp rat_rat__canonical__Algebra_BaseZmodule).
Notation rmul := (@GRing.mul rat_rat__canonical__GRing_PzSemiRing).
Notation rinv := (@GRing.inv rat_rat__canonical__GRing_UnitRing).
Notation rzero := (@Algebra.zero rat_rat__canonical__Algebra_BaseAddUMagma).
Notation rone := (GRing.one rat_rat__canonical__GRing_PzSemiRing).

Lemma rat_ring_th : ring_theory (rzero : RT) rone radd rmul
  (fun x y => radd x (ropp y)) ropp (@eq RT).
Proof.
split=> //=; [exact: add0r|exact: addrC|exact: addrA|exact: mul1r|exact: mulrC
 |exact: mulrA|exact: mulrDl|exact: subrr].
Qed.

Lemma rat_field_th : field_theory (rzero : RT) rone radd rmul
  (fun x y => radd x (ropp y)) ropp (fun x y => rmul x (rinv y)) rinv (@eq RT).
Proof.
split=> //; first exact: rat_ring_th.
by move=> x /eqP; exact: mulVf.
Qed.

Add Field ratF : rat_field_th.

Ltac rnorm :=
  repeat match goal with
  | |- context [@Algebra.add ?i ?a ?b] =>
      lazymatch i with rat_rat__canonical__Algebra_BaseAddMagma => fail
      | _ => progress change (@Algebra.add i a b) with (radd a b) end
  | |- context [@Algebra.opp ?i ?a] =>
      lazymatch i with rat_rat__canonical__Algebra_BaseZmodule => fail
      | _ => progress change (@Algebra.opp i a) with (ropp a) end
  | |- context [@GRing.mul ?i ?a ?b] =>
      lazymatch i with rat_rat__canonical__GRing_PzSemiRing => fail
      | _ => progress change (@GRing.mul i a b) with (rmul a b) end
  | |- context [@GRing.inv ?i ?a] =>
      lazymatch i with rat_rat__canonical__GRing_UnitRing => fail
      | _ => progress change (@GRing.inv i a) with (rinv a) end
  | |- context [@Algebra.zero ?i] =>
      lazymatch i with rat_rat__canonical__Algebra_BaseAddUMagma => fail
      | _ => progress change (@Algebra.zero i) with rzero end
  | |- context [GRing.one ?i] =>
      lazymatch i with rat_rat__canonical__GRing_PzSemiRing => fail
      | _ => progress change (GRing.one i) with rone end
  end.

Lemma rat2E : (2%:R : rat) = 1 + 1. Proof. by []. Qed.
Lemma rat3E : (3%:R : rat) = 1 + 1 + 1. Proof. by []. Qed.
Lemma rat4E : (4%:R : rat) = 1 + 1 + 1 + 1. Proof. by []. Qed.

Lemma rwrap (a b : rat) : rmul rone a = rmul rone b -> a = b.
Proof. by rewrite !mul1r. Qed.

Ltac rprep := rewrite ?rat2E ?rat3E ?rat4E ?mulr2n ?expr2;
  apply: rwrap; rnorm.
Ltac rring := rprep; ring.
Ltac rfield := rprep; field.

Lemma rt1 (x y z : rat) : (x+y) * z = x*z + y*z. Proof. rring. Qed.
Lemma rt2 (x : rat) : 2%:R * x = x + x. Proof. rring. Qed.
Lemma rt3 (x l : rat) : 1 + l != 0 -> x / (1 + l) * (1 + l) - 0 = x.
Proof. move=> /eqP h. rfield. exact: h. Qed.
Lemma big2 (F : 'I_2 -> rat) : \sum_(i < 2) F i = F 0 + F 1.
Proof. rewrite !big_ord_recl big_ord0 addr0; congr (F _ + F _); exact: val_inj. Qed.

Lemma rt4 (M : 'M[rat]_2) : (M *m M) 0 0 = M 0 0 * M 0 0 + M 0 1 * M 1 0.
Proof. rewrite !mxE big2. set a := M 0 0. set b := M 0 1. set c := M 1 0. rring. Qed.
