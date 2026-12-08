(* SPDX-FileCopyrightText: 2026 Yaoharee Lahtee
   SPDX-License-Identifier: MIT
   RMA formal check, addendum M05 (docs/STATEMENTS_M05_M06.md, C14.x):
   finite lifted transfer, mode-indexed invariant query certificates,
   exact membership and refusal, minimal dimension, rotation return,
   repeated words.  Exact Q only; finite sums, finite lists.
   Author: Yaoharee Lahtee. *)

From Coq Require Import QArith Qfield Lia List Bool Arith Setoid Morphisms Lqa.
From RMA Require Import RMA_M00_Base RMA_M00_Rank RMA_M01_Scalar RMA_M02_Compose
  RMA_M04_Readout RMA_M05_Rotation.
Import ListNotations.
Open Scope Q_scope.

(* ------------------------------------------------------------------ *)
(* D56.2: finite lifted transfer T(A)                                  *)
(* ------------------------------------------------------------------ *)

Definition Tm (d : nat) (A : mat) : mat := fun c1 c2 =>
  let '(i, j) := nth c1 (Jd d) (0%nat, 0%nat) in
  let '(h, k) := nth c2 (Jd d) (0%nat, 0%nat) in
  if Nat.eqb h k then A i h * A j h else A i h * A j k + A i k * A j h.

(* Row vector times matrix: (v*M)[c] = SUM_c' v[c'] * M[c',c]. *)
Definition vm (n : nat) (v : vec) (M : mat) : vec := fun c => sum n (fun c' => v c' * M c' c).

Lemma lift_m : forall d z z', veq d z z' -> veq (sdim d) (lift d z) (lift d z').
Proof.
  intros d z z' H c Hc. pose proof (Jd_nth_le d c Hc) as Hle. unfold lift.
  destruct (nth c (Jd d) (0%nat, 0%nat)) as [i j]. simpl in Hle.
  rewrite (H i ltac:(lia)), (H j ltac:(lia)). reflexivity.
Qed.

Lemma sum_prod : forall n m (f g : nat -> Q),
  sum n f * sum m g == sum n (fun h => sum m (fun k => f h * g k)).
Proof.
  intros n m f g. rewrite <- sum_scal_r. apply sum_ext. intros h _.
  rewrite <- sum_scal_l. reflexivity.
Qed.

Lemma lift_mv : forall d A z,
  veq (sdim d) (lift d (mv d A z)) (mv (sdim d) (Tm d A) (lift d z)).
Proof.
  intros d A z c Hc.
  unfold lift at 1. unfold mv at 3.
  destruct (nth c (Jd d) (0%nat, 0%nat)) as [i j] eqn:Ec.
  set (G := fun h k => (A i h * A j k + A i k * A j h) / 2).
  assert (HG : sym d G). { intros h k _ _. unfold tr, G. field. }
  assert (Hq : quad d G z == mv d A z i * mv d A z j).
  { unfold mv. rewrite sum_prod. unfold quad.
    transitivity (sum d (fun h => sum d (fun k => (1#2) * (A i h * z h * (A j k * z k))
                                         + (1#2) * (A i k * z k * (A j h * z h))))).
    { apply sum_ext; intros h _; apply sum_ext; intros k _. unfold G. field. }
    rewrite (sum_ext d _ (fun h => (1#2) * sum d (fun k => A i h * z h * (A j k * z k))
                               + (1#2) * sum d (fun k => A i k * z k * (A j h * z h)))).
    2:{ intros h _. rewrite <- !sum_scal_l, <- sum_plus. reflexivity. }
    rewrite sum_plus, !sum_scal_l.
    rewrite (sum_swap d d (fun h k => A i k * z k * (A j h * z h))). ring. }
  rewrite <- Hq. rewrite (quad_row_lift d G z HG). unfold dot.
  apply sum_ext. intros c' Hc'. unfold row, Tm. rewrite Ec.
  destruct (nth c' (Jd d) (0%nat, 0%nat)) as [h k].
  destruct (Nat.eqb_spec h k) as [<-|Hne]; unfold G; field.
Qed.

Lemma Tm_ext : forall d m (X Y : mat),
  (forall z, veq m (mv (sdim d) X (lift d z)) (mv (sdim d) Y (lift d z))) ->
  meq m (sdim d) X Y.
Proof. intros. apply rma_c6_3_coefficient_witness. intros z _. auto. Qed.

(* RMA-C14.1 *)
Theorem rma_c14_1_lift_transfer : forall d (A B H : mat) (z : vec),
  sym d H ->
  veq (sdim d) (lift d (mv d A z)) (mv (sdim d) (Tm d A) (lift d z))
  /\ meq (sdim d) (sdim d) (Tm d Iden) Iden
  /\ meq (sdim d) (sdim d) (Tm d (mmul d B A)) (mmul (sdim d) (Tm d B) (Tm d A))
  /\ veq (sdim d) (row d (pull d A H)) (vm (sdim d) (row d H) (Tm d A)).
Proof.
  intros d A B H z HH. split; [apply lift_mv|]. split; [|split].
  - apply Tm_ext. intros w. rewrite <- lift_mv.
    rewrite (lift_m d _ _ (mv_I d w)). symmetry. apply mv_I.
  - apply Tm_ext. intros w. rewrite <- lift_mv.
    rewrite (lift_m d _ _ (mv_mmul d d d B A w)). rewrite lift_mv.
    rewrite (mv_compat (sdim d) (sdim d) _ _ _ _ (reflexivity _) (lift_mv d A w)).
    symmetry. apply mv_mmul.
  - set (s := sdim d).
    assert (E : meq 1 s (fun _ c => row d (pull d A H) c) (fun _ c => vm s (row d H) (Tm d A) c)).
    { apply Tm_ext. intros w r Hr. unfold mv.
      change (dot s (row d (pull d A H)) (lift d w)
              == sum s (fun j => vm s (row d H) (Tm d A) j * lift d w j)).
      transitivity (quad d (pull d A H) w).
      { symmetry. apply (quad_row_lift d _ w (sym_pull d A H HH)). }
      rewrite quad_pull. rewrite (quad_row_lift d H _ HH). unfold dot.
      transitivity (sum s (fun c' => row d H c' * mv s (Tm d A) (lift d w) c')).
      { apply sum_ext. intros c' Hc'. apply Qmult_comp; [reflexivity|]. apply (lift_mv d A w c' Hc'). }
      unfold mv, vm.
      transitivity (sum s (fun c' => sum s (fun c => row d H c' * Tm d A c' c * lift d w c))).
      { apply sum_ext. intros c' _. rewrite <- sum_scal_l. apply sum_ext. intros; ring. }
      rewrite sum_swap. apply sum_ext. intros c _. rewrite <- sum_scal_r. reflexivity. }
    intros c Hc. exact (E 0%nat c ltac:(lia) Hc).
Qed.

(* ------------------------------------------------------------------ *)
(* D56.1, D56.3: finite mode graph, paths, certificates (generic       *)
(* coordinate carrier X with transfer TT, so C14.8 reuses it).         *)
(* ------------------------------------------------------------------ *)

Section Graph.
Definition esrc (E : list (nat * nat * nat)) (x : nat) : nat := fst (fst (nth x E (0%nat, 0%nat, 0%nat))).
Definition elab (E : list (nat * nat * nat)) (x : nat) : nat := snd (fst (nth x E (0%nat, 0%nat, 0%nat))).
Definition etgt (E : list (nat * nat * nat)) (x : nat) : nat := snd (nth x E (0%nat, 0%nat, 0%nat)).

(* A path is a finite list of edge indices into E (parallel edges keep
   their list identity). *)
Fixpoint legal (E : list (nat * nat * nat)) (a : nat) (p : list nat) : Prop :=
  match p with
  | [] => True
  | x :: p' => (x < length E)%nat /\ (esrc E) x = a /\ (legal E) ((etgt E) x) p'
  end.

Fixpoint endm (E : list (nat * nat * nat)) (a : nat) (p : list nat) : nat :=
  match p with [] => a | x :: p' => (endm E) ((etgt E) x) p' end.

Fixpoint zend (d : nat) (As : nat -> mat) (E : list (nat * nat * nat)) (p : list nat) (z : vec) : vec :=
  match p with [] => z | x :: p' => (zend d As E) p' (mv d (As ((elab E) x)) z) end.

(* V_n = T_(k_n) * ... * T_(k_1). *)
Fixpoint Vp (s : nat) (TT : nat -> mat) (E : list (nat * nat * nat)) (p : list nat) : mat :=
  match p with [] => Iden | x :: p' => mmul s ((Vp s TT E) p') (TT ((elab E) x)) end.

Fixpoint Zp (E : list (nat * nat * nat)) (r : nat -> nat) (Dm : nat -> mat) (p : list nat) : mat :=
  match p with [] => Iden | x :: p' => mmul (r ((etgt E) x)) ((Zp E r Dm) p') (Dm x) end.

Fixpoint yend (E : list (nat * nat * nat)) (r : nat -> nat) (Dm : nat -> mat) (p : list nat) (y : vec) : vec :=
  match p with [] => y | x :: p' => (yend E r Dm) p' (mv (r ((esrc E) x)) (Dm x) y) end.

Definition EDGE (s : nat) (TT : nat -> mat) (E : list (nat * nat * nat)) (r : nat -> nat) (Bm : nat -> mat) (Dm : nat -> mat) (x : nat) : Prop :=
  meq (r ((etgt E) x)) s (mmul s (Bm ((etgt E) x)) (TT ((elab E) x))) (mmul (r ((esrc E) x)) (Dm x) (Bm ((esrc E) x))).
Definition OBS (s : nat) (r : nat -> nat) (w : nat -> nat) (Bm : nat -> mat) (Lm : nat -> mat) (Wm : nat -> mat) (a : nat) : Prop := meq (w a) s (Wm a) (mmul (r a) (Lm a) (Bm a)).
Definition BASIS (s : nat) (r : nat -> nat) (Bm : nat -> mat) (Jm : nat -> mat) (a : nat) : Prop := meq (r a) (r a) (mmul s (Bm a) (Jm a)) Iden.

Lemma zend_X : forall (d : nat) (s : nat) (As : nat -> mat) (X : vec -> vec) (TT : nat -> mat) (E : list (nat * nat * nat)) (LIFT : forall k z, veq s (X (mv d (As k) z)) (mv s (TT k) (X z))),
  forall p z, veq s (X ((zend d As E) p z)) (mv s ((Vp s TT E) p) (X z)).
Proof.
  intros d s As X TT E LIFT.
  induction p as [|x p IH]; intros z; simpl.
  - symmetry. apply mv_I.
  - rewrite IH. rewrite (mv_compat s s _ _ _ _ (reflexivity _) (LIFT ((elab E) x) z)).
    symmetry. apply mv_mmul.
Qed.

Lemma legal_app : forall (d : nat) (E : list (nat * nat * nat)) (r : nat -> nat) (w : nat -> nat) (Bm : nat -> mat) (Jm : nat -> mat) (Lm : nat -> mat) (Wm : nat -> mat) (Dm : nat -> mat),
  forall p q a, (legal E) a (p ++ q) <-> (legal E) a p /\ (legal E) ((endm E) a p) q.
Proof.
  intros d E r w Bm Jm Lm Wm Dm.
  induction p as [|x p IH]; intros q a; simpl; [tauto|].
  rewrite IH. tauto.
Qed.

Lemma endm_app : forall (E : list (nat * nat * nat)),
  forall p q a, (endm E) a (p ++ q) = (endm E) ((endm E) a p) q.
Proof.
  intros E. induction p as [|x p IH]; intros q a; simpl; [reflexivity|apply IH]. Qed.

Lemma legal_firstn : forall (d : nat) (E : list (nat * nat * nat)) (r : nat -> nat) (w : nat -> nat) (Bm : nat -> mat) (Jm : nat -> mat) (Lm : nat -> mat) (Wm : nat -> mat) (Dm : nat -> mat),
  forall p a i, (legal E) a p -> (legal E) a (firstn i p).
Proof.
  intros d E r w Bm Jm Lm Wm Dm.
  intros p a i H. rewrite <- (firstn_skipn i p) in H. apply (legal_app d E r w Bm Jm Lm Wm Dm) in H. tauto.
Qed.

(* Core induction for C14.3 (i): B_(a_n) * V_n = Z_n * B_(a_0). *)
Lemma path_B : forall (s : nat) (TT : nat -> mat) (E : list (nat * nat * nat)) (r : nat -> nat) (Bm : nat -> mat) (Dm : nat -> mat),
  forall p a, (legal E) a p -> (forall x, In x p -> (EDGE s TT E r Bm Dm) x) ->
  meq (r ((endm E) a p)) s (mmul s (Bm ((endm E) a p)) ((Vp s TT E) p)) (mmul (r a) ((Zp E r Dm) p) (Bm a)).
Proof.
  intros s TT E r Bm Dm.
  induction p as [|x p IH]; intros a Hl He; simpl.
  - rewrite mmul_I_r. symmetry. apply mmul_I_l.
  - destruct Hl as [Hx [Hs Hl]].
    rewrite <- (mmul_assoc _ _ _ _ (Bm ((endm E) ((etgt E) x) p)) ((Vp s TT E) p) (TT ((elab E) x))).
    rewrite (mmul_compat _ _ _ _ _ _ _ (IH ((etgt E) x) Hl (fun y Hy => He y (or_intror Hy)))
               (reflexivity (TT ((elab E) x)))).
    rewrite (mmul_assoc _ _ _ _ ((Zp E r Dm) p) (Bm ((etgt E) x)) (TT ((elab E) x))).
    pose proof (He x (or_introl eq_refl)) as Hx'. unfold EDGE in Hx'. rewrite Hs in Hx'.
    rewrite (mmul_compat _ _ _ _ _ _ _ (reflexivity ((Zp E r Dm) p)) Hx').
    rewrite <- (mmul_assoc _ _ _ _ ((Zp E r Dm) p) (Dm x) (Bm a)). reflexivity.
Qed.

Lemma yend_m : forall (E : list (nat * nat * nat)) (r : nat -> nat) (Dm : nat -> mat),
  forall q b u u', veq (r b) u u' -> (legal E) b q ->
  veq (r ((endm E) b q)) ((yend E r Dm) q u) ((yend E r Dm) q u').
Proof.
  intros E r Dm.
  induction q as [|y q IHq]; intros b u u' Hu Hq; simpl; [exact Hu|].
  destruct Hq as [_ [Hb Hq]]. apply IHq; [|exact Hq].
  apply mv_compat; [reflexivity|]. rewrite Hb. exact Hu.
Qed.

Lemma edge_y : forall (d : nat) (s : nat) (As : nat -> mat) (X : vec -> vec) (TT : nat -> mat) (E : list (nat * nat * nat)) (r : nat -> nat) (Bm : nat -> mat) (Dm : nat -> mat) (LIFT : forall k z, veq s (X (mv d (As k) z)) (mv s (TT k) (X z))),
  forall x a z, (esrc E) x = a -> (EDGE s TT E r Bm Dm) x ->
  veq (r ((etgt E) x)) (mv (r ((esrc E) x)) (Dm x) (mv s (Bm a) (X z)))
      (mv s (Bm ((etgt E) x)) (X (mv d (As ((elab E) x)) z))).
Proof.
  intros d s As X TT E r Bm Dm LIFT.
  intros x a z Hs Hx. unfold EDGE in Hx. subst a.
  symmetry.
  transitivity (mv s (Bm ((etgt E) x)) (mv s (TT ((elab E) x)) (X z))).
  { apply mv_compat; [reflexivity|apply LIFT]. }
  transitivity (mv s (mmul s (Bm ((etgt E) x)) (TT ((elab E) x))) (X z)).
  { symmetry. apply mv_mmul. }
  transitivity (mv s (mmul (r ((esrc E) x)) (Dm x) (Bm ((esrc E) x))) (X z)).
  { apply mv_compat; [exact Hx|reflexivity]. }
  apply mv_mmul.
Qed.

Lemma path_y : forall (d : nat) (s : nat) (As : nat -> mat) (X : vec -> vec) (TT : nat -> mat) (E : list (nat * nat * nat)) (r : nat -> nat) (Bm : nat -> mat) (Dm : nat -> mat) (LIFT : forall k z, veq s (X (mv d (As k) z)) (mv s (TT k) (X z))),
  forall p a z, (legal E) a p -> (forall x, In x p -> (EDGE s TT E r Bm Dm) x) ->
  veq (r ((endm E) a p)) ((yend E r Dm) p (mv s (Bm a) (X z))) (mv s (Bm ((endm E) a p)) (X ((zend d As E) p z))).
Proof.
  intros d s As X TT E r Bm Dm LIFT.
  induction p as [|x p IH]; intros a z Hl He; simpl; [reflexivity|].
  destruct Hl as [Hx [Hs Hl]].
  rewrite ((yend_m E r Dm) p ((etgt E) x) _ _ ((edge_y d s As X TT E r Bm Dm LIFT) x a z Hs (He x (or_introl eq_refl))) Hl).
  apply IH; [exact Hl|]. intros y Hy. apply He. right. exact Hy.
Qed.

Lemma Zp_app : forall (E : list (nat * nat * nat)) (r : nat -> nat) (Dm : nat -> mat),
  forall p q a, (legal E) a p ->
  meq (r ((endm E) a (p ++ q))) (r a) ((Zp E r Dm) (p ++ q)) (mmul (r ((endm E) a p)) ((Zp E r Dm) q) ((Zp E r Dm) p)).
Proof.
  intros E r Dm.
  induction p as [|x p IH]; intros q a Hl; simpl.
  - symmetry. apply mmul_I_r.
  - destruct Hl as [_ [Hs Hl]].
    rewrite (mmul_compat _ _ _ _ _ _ _ (IH q ((etgt E) x) Hl) (reflexivity (Dm x))).
    apply mmul_assoc.
Qed.

(* RMA-C14.2 (generic carrier; the quadratic instance is below). *)
Theorem c14_2_generic : forall (d : nat) (s : nat) (As : nat -> mat) (X : vec -> vec) (TT : nat -> mat) (E : list (nat * nat * nat)) (r : nat -> nat) (w : nat -> nat) (Bm : nat -> mat) (Lm : nat -> mat) (Wm : nat -> mat) (Dm : nat -> mat) (LIFT : forall k z, veq s (X (mv d (As k) z)) (mv s (TT k) (X z))),
  forall x z, (EDGE s TT E r Bm Dm) x -> (OBS s r w Bm Lm Wm) ((etgt E) x) ->
  veq (r ((etgt E) x)) (mv s (Bm ((etgt E) x)) (X (mv d (As ((elab E) x)) z)))
                   (mv (r ((esrc E) x)) (Dm x) (mv s (Bm ((esrc E) x)) (X z)))
  /\ veq (w ((etgt E) x)) (mv s (Wm ((etgt E) x)) (X (mv d (As ((elab E) x)) z)))
                      (mv (r ((etgt E) x)) (Lm ((etgt E) x)) (mv (r ((esrc E) x)) (Dm x) (mv s (Bm ((esrc E) x)) (X z)))).
Proof.
  intros d s As X TT E r w Bm Lm Wm Dm LIFT.
  intros x z He Ho.
  assert (H1 : veq (r ((etgt E) x)) (mv s (Bm ((etgt E) x)) (X (mv d (As ((elab E) x)) z)))
                   (mv (r ((esrc E) x)) (Dm x) (mv s (Bm ((esrc E) x)) (X z)))).
  { symmetry. apply (edge_y d s As X TT E r Bm Dm LIFT); [reflexivity|exact He]. }
  split; [exact H1|].
  rewrite (mv_compat _ _ _ _ _ _ Ho (reflexivity _)). rewrite mv_mmul.
  apply mv_compat; [reflexivity|exact H1].
Qed.

(* RMA-C14.3 (generic carrier): closure under allowed compositions, at
   every prefix i in [0..n], plus the concatenation law. *)
Theorem c14_3_generic : forall (d : nat) (s : nat) (As : nat -> mat) (X : vec -> vec) (TT : nat -> mat) (E : list (nat * nat * nat)) (r : nat -> nat) (w : nat -> nat) (Bm : nat -> mat) (Jm : nat -> mat) (Lm : nat -> mat) (Wm : nat -> mat) (Dm : nat -> mat) (LIFT : forall k z, veq s (X (mv d (As k) z)) (mv s (TT k) (X z))),
  forall p a z,
  (legal E) a p -> (forall x, In x p -> (EDGE s TT E r Bm Dm) x) ->
  (forall i, (i <= length p)%nat -> (OBS s r w Bm Lm Wm) ((endm E) a (firstn i p))) ->
  (forall i, (i <= length p)%nat ->
     let q := firstn i p in
     meq (r ((endm E) a q)) s (mmul s (Bm ((endm E) a q)) ((Vp s TT E) q)) (mmul (r a) ((Zp E r Dm) q) (Bm a))
     /\ veq (r ((endm E) a q)) ((yend E r Dm) q (mv s (Bm a) (X z))) (mv s (Bm ((endm E) a q)) (X ((zend d As E) q z)))
     /\ veq (w ((endm E) a q)) (mv (r ((endm E) a q)) (Lm ((endm E) a q)) ((yend E r Dm) q (mv s (Bm a) (X z))))
                           (mv s (Wm ((endm E) a q)) (X ((zend d As E) q z)))
     /\ veq s (X ((zend d As E) q z)) (mv s ((Vp s TT E) q) (X z)))
  /\ (Zp E r Dm) [] = Iden
  /\ (forall q1 q2, p = q1 ++ q2 ->
        meq (r ((endm E) a p)) (r a) ((Zp E r Dm) p) (mmul (r ((endm E) a q1)) ((Zp E r Dm) q2) ((Zp E r Dm) q1))).
Proof.
  intros d s As X TT E r w Bm Jm Lm Wm Dm LIFT.
  intros p a z Hl He Ho. split; [|split; [reflexivity|]].
  - intros i Hi q.
    assert (Hlq : (legal E) a q) by (apply (legal_firstn d E r w Bm Jm Lm Wm Dm); exact Hl).
    assert (Heq : forall x, In x q -> (EDGE s TT E r Bm Dm) x)
      by (intros x Hx; apply He; rewrite <- (firstn_skipn i p); apply in_or_app; left; exact Hx).
    split; [apply (path_B s TT E r Bm Dm); assumption|].
    assert (Hy := (path_y d s As X TT E r Bm Dm LIFT) q a z Hlq Heq).
    split; [exact Hy|]. split; [|apply (zend_X d s As X TT E LIFT)].
    rewrite (mv_compat _ _ _ _ _ _ (reflexivity _) Hy). rewrite <- mv_mmul.
    symmetry. apply mv_compat; [exact (Ho i Hi)|reflexivity].
  - intros q1 q2 ->. apply (Zp_app E r Dm). apply (legal_app d E r w Bm Jm Lm Wm Dm) in Hl. tauto.
Qed.


(* RMA-C14.6 Statement B (generic): any supplied legal path from a ending
   at c pulls the required rows of W_c back into the span of B_a with the
   explicit coefficient rows L_c * Z_n. *)
Theorem c14_6B_generic : forall (s : nat) (TT : nat -> mat) (E : list (nat * nat * nat)) (r : nat -> nat) (w : nat -> nat) (Bm : nat -> mat) (Lm : nat -> mat) (Wm : nat -> mat) (Dm : nat -> mat),
  forall p a, (legal E) a p -> (forall x, In x p -> (EDGE s TT E r Bm Dm) x) ->
  (OBS s r w Bm Lm Wm) ((endm E) a p) ->
  meq (w ((endm E) a p)) s (mmul s (Wm ((endm E) a p)) ((Vp s TT E) p))
      (mmul (r a) (mmul (r ((endm E) a p)) (Lm ((endm E) a p)) ((Zp E r Dm) p)) (Bm a)).
Proof.
  intros s TT E r w Bm Lm Wm Dm.
  intros p a Hl He Ho.
  transitivity (mmul s (mmul (r ((endm E) a p)) (Lm ((endm E) a p)) (Bm ((endm E) a p))) ((Vp s TT E) p)).
  { apply mmul_compat; [exact Ho|reflexivity]. }
  rewrite mmul_assoc.
  rewrite (mmul_compat _ _ _ _ _ _ _ (reflexivity (Lm ((endm E) a p))) ((path_B s TT E r Bm Dm) p a Hl He)).
  symmetry. apply mmul_assoc.
Qed.

(* ------------------------------------------------------------------ *)
(* RMA-C14.9: ordered adaptive replay through query coordinates.       *)
(* Abstract C10.5 interface: finite context type Ctx, selector         *)
(* sel(mode,context)=branch, ordered append-row index lists idx a k    *)
(* (rows of W_a), and a mode advance adv(a,k,appended values) that     *)
(* respects rational equality of the ordered append list (the C10.5    *)
(* sign advance does).  eidx a k c names the edge used for (a,k,c).    *)
(* ------------------------------------------------------------------ *)

Definition sapp (s : nat) (X : vec -> vec) (Wm : nat -> mat) (idx : nat -> nat -> list nat) (a k : nat) (z : vec) : list Q := map (fun i => mv s (Wm a) (X z) i) (idx a k).
Definition rapp (r : nat -> nat) (Lm : nat -> mat) (idx : nat -> nat -> list nat) (a k : nat) (y : vec) : list Q := map (fun i => mv (r a) (Lm a) y i) (idx a k).

Definition sstep (d : nat) (s : nat) (As : nat -> mat) (X : vec -> vec) (Wm : nat -> mat) (Ctx : Type) (sel : nat -> Ctx -> nat) (idx : nat -> nat -> list nat) (adv : nat -> nat -> list Q -> nat) (st : nat * vec * list Q) (x : Ctx) : nat * vec * list Q :=
  let '(a, z, T) := st in
  let k := sel a x in
  let app := (sapp s X Wm idx) a k z in
  (adv a k app, mv d (As k) z, T ++ app).

Definition rstep (r : nat -> nat) (Lm : nat -> mat) (Dm : nat -> mat) (Ctx : Type) (sel : nat -> Ctx -> nat) (idx : nat -> nat -> list nat) (adv : nat -> nat -> list Q -> nat) (eidx : nat -> nat -> nat -> nat) (st : nat * vec * list Q) (x : Ctx) : nat * vec * list Q :=
  let '(a, y, T) := st in
  let k := sel a x in
  let app := (rapp r Lm idx) a k y in
  let c := adv a k app in
  (c, mv (r a) (Dm (eidx a k c)) y, T ++ app).

Fixpoint srun (d : nat) (s : nat) (As : nat -> mat) (X : vec -> vec) (Wm : nat -> mat) (Ctx : Type) (sel : nat -> Ctx -> nat) (idx : nat -> nat -> list nat) (adv : nat -> nat -> list Q -> nat) (st : nat * vec * list Q) (ctx : list Ctx) : nat * vec * list Q :=
  match ctx with [] => st | x :: ctx' => (srun d s As X Wm Ctx sel idx adv) ((sstep d s As X Wm Ctx sel idx adv) st x) ctx' end.
Fixpoint rrun (r : nat -> nat) (Lm : nat -> mat) (Dm : nat -> mat) (Ctx : Type) (sel : nat -> Ctx -> nat) (idx : nat -> nat -> list nat) (adv : nat -> nat -> list Q -> nat) (eidx : nat -> nat -> nat -> nat) (st : nat * vec * list Q) (ctx : list Ctx) : nat * vec * list Q :=
  match ctx with [] => st | x :: ctx' => (rrun r Lm Dm Ctx sel idx adv eidx) ((rstep r Lm Dm Ctx sel idx adv eidx) st x) ctx' end.

(* Actual (mode, branch, next mode) triples of the source execution. *)
Definition triple (s : nat) (X : vec -> vec) (Wm : nat -> mat) (Ctx : Type) (sel : nat -> Ctx -> nat) (idx : nat -> nat -> list nat) (adv : nat -> nat -> list Q -> nat) (st : nat * vec * list Q) (x : Ctx) : nat * nat * nat :=
  let '(a, z, _) := st in (a, sel a x, adv a (sel a x) ((sapp s X Wm idx) a (sel a x) z)).
Fixpoint strace (d : nat) (s : nat) (As : nat -> mat) (X : vec -> vec) (Wm : nat -> mat) (Ctx : Type) (sel : nat -> Ctx -> nat) (idx : nat -> nat -> list nat) (adv : nat -> nat -> list Q -> nat) (st : nat * vec * list Q) (ctx : list Ctx) : list (nat * nat * nat) :=
  match ctx with [] => [] | x :: ctx' => (triple s X Wm Ctx sel idx adv) st x :: (strace d s As X Wm Ctx sel idx adv) ((sstep d s As X Wm Ctx sel idx adv) st x) ctx' end.

Definition COVER (s : nat) (TT : nat -> mat) (E : list (nat * nat * nat)) (r : nat -> nat) (Bm : nat -> mat) (Dm : nat -> mat) (eidx : nat -> nat -> nat -> nat) (t : nat * nat * nat) : Prop :=
  let '(a, k, c) := t in
  (esrc E) (eidx a k c) = a /\ (elab E) (eidx a k c) = k /\ (etgt E) (eidx a k c) = c /\ (EDGE s TT E r Bm Dm) (eidx a k c).

(* Reduced state relation: same mode, y = B_a lift(z), same ordered Tape. *)
Definition RREL (s : nat) (X : vec -> vec) (r : nat -> nat) (Bm : nat -> mat) (st st' : nat * vec * list Q) : Prop :=
  let '(a, z, T) := st in let '(a', y, T') := st' in
  a' = a /\ veq (r a) y (mv s (Bm a) (X z)) /\ leq T' T.

Lemma obs_entry : forall (s : nat) (X : vec -> vec) (r : nat -> nat) (w : nat -> nat) (Bm : nat -> mat) (Lm : nat -> mat) (Wm : nat -> mat),
  forall a y z i, (OBS s r w Bm Lm Wm) a -> (i < w a)%nat ->
  veq (r a) y (mv s (Bm a) (X z)) -> mv (r a) (Lm a) y i == mv s (Wm a) (X z) i.
Proof.
  intros s X r w Bm Lm Wm.
  intros a y z i Ho Hi Hy.
  transitivity (mv (r a) (Lm a) (mv s (Bm a) (X z)) i).
  { apply (mv_compat (w a) (r a)); [intros p q _ _; reflexivity|exact Hy|exact Hi]. }
  transitivity (mv s (mmul (r a) (Lm a) (Bm a)) (X z) i).
  { symmetry. exact (mv_mmul (w a) (r a) s (Lm a) (Bm a) (X z) i Hi). }
  symmetry. apply (mv_compat (w a) s); [exact Ho|intros p _; reflexivity|exact Hi].
Qed.

Lemma app_agree : forall (s : nat) (X : vec -> vec) (r : nat -> nat) (w : nat -> nat) (Bm : nat -> mat) (Lm : nat -> mat) (Wm : nat -> mat) (idx : nat -> nat -> list nat),
  forall a k y z, (OBS s r w Bm Lm Wm) a -> Forall (fun i => (i < w a)%nat) (idx a k) ->
  veq (r a) y (mv s (Bm a) (X z)) -> leq ((rapp r Lm idx) a k y) ((sapp s X Wm idx) a k z).
Proof.
  intros s X r w Bm Lm Wm idx.
  intros a k y z Ho Hi Hy. unfold rapp, sapp. induction Hi as [|i l Hi _ IH]; simpl; constructor.
  - apply (obs_entry s X r w Bm Lm Wm); assumption.
  - exact IH.
Qed.

Lemma leq_app2 : forall l1 l2 l3 l4, leq l1 l2 -> leq l3 l4 -> leq (l1 ++ l3) (l2 ++ l4).
Proof. intros l1 l2 l3 l4 H1 H2. induction H1; simpl; [exact H2|constructor; assumption]. Qed.

Lemma rstep_rel : forall (d : nat) (s : nat) (As : nat -> mat) (X : vec -> vec) (TT : nat -> mat) (E : list (nat * nat * nat)) (r : nat -> nat) (w : nat -> nat) (Bm : nat -> mat) (Lm : nat -> mat) (Wm : nat -> mat) (Dm : nat -> mat) (LIFT : forall k z, veq s (X (mv d (As k) z)) (mv s (TT k) (X z))) (Ctx : Type) (sel : nat -> Ctx -> nat) (idx : nat -> nat -> list nat) (adv : nat -> nat -> list Q -> nat) (eidx : nat -> nat -> nat -> nat),
  forall st st' x,
  (forall a, (OBS s r w Bm Lm Wm) a) -> (forall a k, Forall (fun i => (i < w a)%nat) (idx a k)) ->
  (forall a k u v, leq u v -> adv a k u = adv a k v) ->
  (COVER s TT E r Bm Dm eidx) ((triple s X Wm Ctx sel idx adv) st x) -> (RREL s X r Bm) st st' -> (RREL s X r Bm) ((sstep d s As X Wm Ctx sel idx adv) st x) ((rstep r Lm Dm Ctx sel idx adv eidx) st' x).
Proof.
  intros d s As X TT E r w Bm Lm Wm Dm LIFT Ctx sel idx adv eidx.
  intros [[a z] T] [[a' y] T'] x Ho Hi Hadv Hc [Ha [Hy HT]]. subst a'.
  unfold sstep, rstep, triple in *. cbn [RREL].
  set (k := sel a x) in *.
  assert (HA : leq ((rapp r Lm idx) a k y) ((sapp s X Wm idx) a k z)) by (apply (app_agree s X r w Bm Lm Wm idx); auto).
  rewrite (Hadv a k _ _ HA).
  set (c := adv a k ((sapp s X Wm idx) a k z)) in *.
  destruct Hc as [Hs [Hl [Ht He]]].
  split; [reflexivity|]. split; [|apply leq_app2; assumption].
  pose proof ((edge_y d s As X TT E r Bm Dm LIFT) (eidx a k c) a z Hs He) as Hey.
  rewrite Ht, Hl, Hs in Hey.
  intros i Hi'. rewrite <- (Hey i Hi').
  apply (mv_compat (r c) (r a)); [intros p q _ _; reflexivity|exact Hy|exact Hi'].
Qed.

Theorem c14_9_generic : forall (d : nat) (s : nat) (As : nat -> mat) (X : vec -> vec) (TT : nat -> mat) (E : list (nat * nat * nat)) (r : nat -> nat) (w : nat -> nat) (Bm : nat -> mat) (Lm : nat -> mat) (Wm : nat -> mat) (Dm : nat -> mat) (LIFT : forall k z, veq s (X (mv d (As k) z)) (mv s (TT k) (X z))) (Ctx : Type) (sel : nat -> Ctx -> nat) (idx : nat -> nat -> list nat) (adv : nat -> nat -> list Q -> nat) (eidx : nat -> nat -> nat -> nat),
  forall ctx st st',
  (forall a, (OBS s r w Bm Lm Wm) a) -> (forall a k, Forall (fun i => (i < w a)%nat) (idx a k)) ->
  (forall a k u v, leq u v -> adv a k u = adv a k v) ->
  Forall (COVER s TT E r Bm Dm eidx) ((strace d s As X Wm Ctx sel idx adv) st ctx) -> (RREL s X r Bm) st st' ->
  forall i, (RREL s X r Bm) ((srun d s As X Wm Ctx sel idx adv) st (firstn i ctx)) ((rrun r Lm Dm Ctx sel idx adv eidx) st' (firstn i ctx)).
Proof.
  intros d s As X TT E r w Bm Lm Wm Dm LIFT Ctx sel idx adv eidx.
  induction ctx as [|x ctx IH]; intros st st' Ho Hi Hadv Hc Hr i.
  - destruct i; exact Hr.
  - destruct i as [|i]; [exact Hr|]. cbn [firstn srun rrun].
    inversion Hc as [|? ? Hc1 Hc2]; subst.
    apply IH; auto. apply (rstep_rel d s As X TT E r w Bm Lm Wm Dm LIFT Ctx sel idx adv eidx); auto.
Qed.

End Graph.

(* ------------------------------------------------------------------ *)
(* Quadratic-carrier instances of C14.2, C14.3, C14.6B                 *)
(* ------------------------------------------------------------------ *)

Definition Tk (d : nat) (As : nat -> mat) : nat -> mat := fun k => Tm d (As k).

Lemma LIFT_quad : forall d As k z,
  veq (sdim d) (lift d (mv d (As k) z)) (mv (sdim d) (Tk d As k) (lift d z)).
Proof. intros. apply lift_mv. Qed.

(* RMA-C14.2 *)
Theorem rma_c14_2_edge_intertwine : forall d As E r w (Bm Lm Wm Dm : nat -> mat) x z,
  EDGE (sdim d) (Tk d As) E r Bm Dm x -> OBS (sdim d) r w Bm Lm Wm (etgt E x) ->
  veq (r (etgt E x)) (mv (sdim d) (Bm (etgt E x)) (lift d (mv d (As (elab E x)) z)))
                     (mv (r (esrc E x)) (Dm x) (mv (sdim d) (Bm (esrc E x)) (lift d z)))
  /\ veq (w (etgt E x)) (mv (sdim d) (Wm (etgt E x)) (lift d (mv d (As (elab E x)) z)))
         (mv (r (etgt E x)) (Lm (etgt E x))
             (mv (r (esrc E x)) (Dm x) (mv (sdim d) (Bm (esrc E x)) (lift d z)))).
Proof. intros. apply (c14_2_generic d (sdim d) As (lift d) (Tk d As)); auto. apply LIFT_quad. Qed.

(* RMA-C14.3 *)
Theorem rma_c14_3_path_closure : forall d As E r w (Bm Jm Lm Wm Dm : nat -> mat) p a z,
  legal E a p -> (forall x, In x p -> EDGE (sdim d) (Tk d As) E r Bm Dm x) ->
  (forall i, (i <= length p)%nat -> OBS (sdim d) r w Bm Lm Wm (endm E a (firstn i p))) ->
  (forall i, (i <= length p)%nat ->
     let q := firstn i p in
     meq (r (endm E a q)) (sdim d) (mmul (sdim d) (Bm (endm E a q)) (Vp (sdim d) (Tk d As) E q))
         (mmul (r a) (Zp E r Dm q) (Bm a))
     /\ veq (r (endm E a q)) (yend E r Dm q (mv (sdim d) (Bm a) (lift d z)))
            (mv (sdim d) (Bm (endm E a q)) (lift d (zend d As E q z)))
     /\ veq (w (endm E a q))
            (mv (r (endm E a q)) (Lm (endm E a q)) (yend E r Dm q (mv (sdim d) (Bm a) (lift d z))))
            (mv (sdim d) (Wm (endm E a q)) (lift d (zend d As E q z)))
     /\ veq (sdim d) (lift d (zend d As E q z)) (mv (sdim d) (Vp (sdim d) (Tk d As) E q) (lift d z)))
  /\ Zp E r Dm [] = Iden
  /\ (forall q1 q2, p = q1 ++ q2 ->
        meq (r (endm E a p)) (r a) (Zp E r Dm p)
            (mmul (r (endm E a q1)) (Zp E r Dm q2) (Zp E r Dm q1))).
Proof.
  intros. apply (c14_3_generic d (sdim d) As (lift d) (Tk d As) E r w Bm Jm Lm Wm Dm);
    auto. apply LIFT_quad.
Qed.

(* RMA-C14.6 Statement B, quadratic carrier. *)
Theorem rma_c14_6B_span : forall d As E r w (Bm Lm Wm Dm : nat -> mat) p a,
  legal E a p -> (forall x, In x p -> EDGE (sdim d) (Tk d As) E r Bm Dm x) ->
  OBS (sdim d) r w Bm Lm Wm (endm E a p) ->
  meq (w (endm E a p)) (sdim d) (mmul (sdim d) (Wm (endm E a p)) (Vp (sdim d) (Tk d As) E p))
      (mmul (r a) (mmul (r (endm E a p)) (Lm (endm E a p)) (Zp E r Dm p)) (Bm a)).
Proof. intros. apply c14_6B_generic; assumption. Qed.

(* ------------------------------------------------------------------ *)
(* RMA-C14.4: exact membership, constructive refusal                   *)
(* ------------------------------------------------------------------ *)

Definition Nproj (s r : nat) (B J : mat) : mat := msub Iden (mmul r J B).
Definition member (s r : nat) (v : vec) (B J : mat) : Prop := veq s (vm r (vm s v J) B) v.

Lemma vm_assoc : forall n1 n2 v (A B : mat) c,
  vm n1 (vm n2 v A) B c == vm n2 v (mmul n1 A B) c.
Proof.
  intros. unfold vm, mmul.
  transitivity (sum n1 (fun k => sum n2 (fun i => v i * A i k * B k c))).
  { apply sum_ext; intros k _. rewrite <- sum_scal_r. apply sum_ext; intros; ring. }
  rewrite sum_swap. apply sum_ext; intros i _. rewrite <- sum_scal_l. apply sum_ext; intros; ring.
Qed.

Lemma vm_compat : forall n v v' (A A' : mat) c,
  veq n v v' -> (forall i, (i < n)%nat -> A i c == A' i c) -> vm n v A c == vm n v' A' c.
Proof. intros. unfold vm. apply sum_ext. intros i Hi. rewrite (H i Hi), (H0 i Hi). reflexivity. Qed.

Lemma vm_I : forall n v, veq n (vm n v Iden) v.
Proof.
  intros n v c Hc. unfold vm. rewrite (sum_single n c _ Hc).
  - unfold Iden. rewrite Nat.eqb_refl. ring.
  - intros i _ Hne. unfold Iden. destruct (Nat.eqb_spec i c); [lia|ring].
Qed.

Theorem rma_c14_4_membership_refusal : forall s r (B J : mat),
  meq r r (mmul s B J) Iden ->
  (* Statement A *)
  (forall v, member s r v B J <-> veq s (vm s v (Nproj s r B J)) vzero)
  /\ (forall v c, veq s v (vm r c B) -> veq r c (vm s v J))
  (* Statement B *)
  /\ (forall v, ~ veq s (vm s v (Nproj s r B J)) vzero ->
        exists j, (j < s)%nat /\ ~ vm s v (Nproj s r B J) j == 0
          /\ veq r (mv s B (col (Nproj s r B J) j)) vzero
          /\ ~ dot s v (col (Nproj s r B J) j) == 0
          /\ veq r (mv s B vzero) (mv s B (col (Nproj s r B J) j))
          /\ ~ dot s v vzero == dot s v (col (Nproj s r B J) j)
          /\ (forall c, ~ veq s v (vm r c B)))
  (* Statement C *)
  /\ (forall t (C : mat),
        ((exists i, (i < t)%nat /\ ~ member s r (fun c => C i c) B J) ->
           ~ exists D, meq t s C (mmul r D B))
        /\ ((forall i, (i < t)%nat -> member s r (fun c => C i c) B J) ->
           meq t s C (mmul r (mmul s C J) B))).
Proof.
  intros s r B J HBJ.
  assert (HBN : meq r s (mmul s B (Nproj s r B J)) Ozero).
  { intros i j Hi Hj. unfold Nproj, Ozero.
    transitivity (mmul s B Iden i j - mmul s B (mmul r J B) i j).
    { unfold mmul, msub. rewrite <- sum_minus. apply sum_ext. intros; ring. }
    rewrite (mmul_I_r r s B i j Hi Hj).
    rewrite <- (mmul_assoc r s s r B J B i j Hi Hj).
    rewrite (mmul_compat r r s _ _ B B HBJ (reflexivity _) i j Hi Hj).
    rewrite (mmul_I_l r s B i j Hi Hj). ring. }
  assert (HvN : forall v c, (c < s)%nat ->
            vm s v (Nproj s r B J) c == v c - vm r (vm s v J) B c).
  { intros v c Hc. unfold Nproj.
    transitivity (vm s v Iden c - vm s v (mmul r J B) c).
    { unfold vm, msub. rewrite <- sum_minus. apply sum_ext; intros; ring. }
    rewrite (vm_I s v c Hc). rewrite vm_assoc. reflexivity. }
  assert (Hfac : forall v c, veq s v (vm r c B) -> veq r c (vm s v J)).
  { intros v c Hv k Hk. symmetry.
    rewrite (vm_compat s v (vm r c B) J J k Hv (fun _ _ => reflexivity _)).
    rewrite vm_assoc. rewrite (vm_compat r c c (mmul s B J) Iden k (reflexivity _)
                                 (fun i Hi => HBJ i k Hi Hk)).
    apply vm_I; exact Hk. }
  assert (HA : forall v, member s r v B J <-> veq s (vm s v (Nproj s r B J)) vzero).
  { intros v. split.
    - intros Hm c Hc. rewrite (HvN v c Hc). rewrite (Hm c Hc). unfold vzero. ring.
    - intros H0 c Hc. pose proof (H0 c Hc) as E. rewrite (HvN v c Hc) in E. unfold vzero in E.
      setoid_replace (v c) with ((v c - vm r (vm s v J) B c) + vm r (vm s v J) B c) by ring.
      rewrite E. ring. }
  assert (Hdot : forall v j, dot s v (col (Nproj s r B J) j) == vm s v (Nproj s r B J) j).
  { intros. unfold dot, vm, col. reflexivity. }
  assert (Hnot : forall v c, veq s v (vm r c B) -> veq s (vm s v (Nproj s r B J)) vzero).
  { intros v c Hv. apply HA. intros k Hk. rewrite (Hv k Hk).
    rewrite (vm_compat r _ _ B B k (Hfac v c Hv) (fun _ _ => reflexivity _)).
    reflexivity. }
  split; [exact HA|]. split; [exact Hfac|]. split.
  - intros v Hn. destruct (exists_nonzero_dec s (vm s v (Nproj s r B J))) as [[j [Hj Hnz]]|Hall].
    2:{ exfalso. apply Hn. intros c Hc. apply Hall. exact Hc. }
    exists j. split; [exact Hj|]. split; [exact Hnz|].
    assert (HBh : veq r (mv s B (col (Nproj s r B J) j)) vzero).
    { intros i Hi. rewrite (mv_col r s B (Nproj s r B J) j i Hi). apply (HBN i j Hi Hj). }
    split; [exact HBh|]. split; [rewrite Hdot; exact Hnz|]. split.
    { rewrite HBh. apply mv_vzero. }
    split.
    { rewrite Hdot. unfold dot, vzero. rewrite sum_zero by (intros; ring). intro E.
      apply Hnz. rewrite <- E. reflexivity. }
    intros c Hc. apply Hn. apply (Hnot v c Hc).
  - intros t C. split.
    + intros [i [Hi Hm]] [D HD]. apply Hm. apply HA. apply (Hnot _ (fun k => D i k)).
      intros c Hc. rewrite (HD i c Hi Hc). unfold mmul, vm. reflexivity.
    + intros Hall i c Hi Hc. pose proof (Hall i Hi c Hc) as E. simpl in E.
      rewrite <- E. unfold vm, mmul. apply sum_ext. intros k _. reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* RMA-C14.7: minimal invariant linear query dimension                 *)
(* ------------------------------------------------------------------ *)

Lemma endm_lt : forall E m p a, (a < m)%nat ->
  (forall x, (x < length E)%nat -> (esrc E x < m)%nat /\ (etgt E x < m)%nat) ->
  legal E a p -> (endm E a p < m)%nat.
Proof.
  intros E m p. induction p as [|x p IH]; intros a Ha HE Hl; simpl; [exact Ha|].
  destruct Hl as [Hx [_ Hl]]. apply IH; [apply (HE x Hx)|exact HE|exact Hl].
Qed.

(* Provenance hypothesis (C14.6A form): row i of B_a equals row pi(i) of
   W_c * V(pp(i)) for a legal path pp(i) from a ending at c. *)
Definition provenance (s : nat) (TT : nat -> mat) (E : list (nat * nat * nat))
  (w : nat -> nat) (Wm : nat -> mat) (ra : nat) (Ba : mat) (a : nat)
  (pp : nat -> list nat) (pi : nat -> nat) : Prop :=
  forall i, (i < ra)%nat ->
    legal E a (pp i) /\ (pi i < w (endm E a (pp i)))%nat
    /\ forall c, (c < s)%nat ->
         Ba i c == mmul s (Wm (endm E a (pp i))) (Vp s TT E (pp i)) (pi i) c.

Theorem rma_c14_7_minimal_space : forall s TT E m (r w t : nat -> nat)
    (Bm Jm Wm Qm Km Fm : nat -> mat) a pp pi,
  (a < m)%nat ->
  (forall x, (x < length E)%nat -> (esrc E x < m)%nat /\ (etgt E x < m)%nat) ->
  meq (r a) (r a) (mmul s (Bm a) (Jm a)) Iden ->
  provenance s TT E w Wm (r a) (Bm a) a pp pi ->
  (forall c, (c < m)%nat -> meq (w c) s (Wm c) (mmul (t c) (Km c) (Qm c))) ->
  (forall x, (x < length E)%nat -> EDGE s TT E t Qm Fm x) ->
  let M := fun i u => mmul (t (endm E a (pp i))) (Km (endm E a (pp i))) (Zp E t Fm (pp i)) (pi i) u in
  meq (r a) s (Bm a) (mmul (t a) M (Qm a)) /\ (r a <= t a)%nat.
Proof.
  intros s TT E m r w t Bm Jm Wm Qm Km Fm a pp pi Ha HE HBJ Hprov HW HF M.
  assert (HB : meq (r a) s (Bm a) (mmul (t a) M (Qm a))).
  { intros i c Hi Hc. destruct (Hprov i Hi) as [Hl [Hpi Hrow]].
    rewrite (Hrow c Hc).
    assert (Hend : (endm E a (pp i) < m)%nat) by (apply endm_lt; assumption).
    assert (Hedge : forall x, In x (pp i) -> EDGE s TT E t Qm Fm x).
    { intros x Hx. apply HF. clear -Hl Hx. revert a Hl. induction (pp i) as [|y q IH]; intros a Hl.
      - destruct Hx.
      - destruct Hl as [Hy [_ Hl]]. destruct Hx as [<-|Hx]; [exact Hy|]. apply (IH Hx _ Hl). }
    pose proof (c14_6B_generic s TT E t w Qm Km Wm Fm (pp i) a Hl Hedge (HW _ Hend)) as H6.
    rewrite (H6 (pi i) c Hpi Hc). unfold mmul at 1. unfold mmul at 2. apply sum_ext.
    intros u _. unfold M. reflexivity. }
  split; [exact HB|].
  apply (rank_bound (r a) (t a) M (mmul s (Qm a) (Jm a))).
  rewrite <- HBJ. rewrite <- (mmul_assoc (r a) (r a) (t a) s M (Qm a) (Jm a)).
  apply mmul_compat; [symmetry; exact HB|reflexivity].
Qed.

(* Mutual minimality: two certificates, each with provenance at a,
   have equal dimension and factor through each other. *)
Theorem rma_c14_7_mutual : forall s TT E m (r w t : nat -> nat)
    (Bm Jm Lm Dm Qm J2 Km Fm Wm : nat -> mat) a pp pi pp2 pi2,
  (a < m)%nat ->
  (forall x, (x < length E)%nat -> (esrc E x < m)%nat /\ (etgt E x < m)%nat) ->
  meq (r a) (r a) (mmul s (Bm a) (Jm a)) Iden ->
  meq (t a) (t a) (mmul s (Qm a) (J2 a)) Iden ->
  provenance s TT E w Wm (r a) (Bm a) a pp pi ->
  provenance s TT E w Wm (t a) (Qm a) a pp2 pi2 ->
  (forall c, (c < m)%nat -> OBS s r w Bm Lm Wm c) ->
  (forall x, (x < length E)%nat -> EDGE s TT E r Bm Dm x) ->
  (forall c, (c < m)%nat -> OBS s t w Qm Km Wm c) ->
  (forall x, (x < length E)%nat -> EDGE s TT E t Qm Fm x) ->
  r a = t a
  /\ (exists M, meq (r a) s (Bm a) (mmul (t a) M (Qm a)))
  /\ (exists M', meq (t a) s (Qm a) (mmul (r a) M' (Bm a))).
Proof.
  intros s TT E m r w t Bm Jm Lm Dm Qm J2 Km Fm Wm a pp pi pp2 pi2 Ha HE H1 H2 P1 P2 O1 E1 O2 E2'.
  destruct (rma_c14_7_minimal_space s TT E m r w t Bm Jm Wm Qm Km Fm a pp pi Ha HE H1 P1 O2 E2')
    as [HM Hle1].
  destruct (rma_c14_7_minimal_space s TT E m t w r Qm J2 Wm Bm Lm Dm a pp2 pi2 Ha HE H2 P2 O1 E1)
    as [HM' Hle2].
  split; [lia|]. split; eexists; eassumption.
Qed.

(* ------------------------------------------------------------------ *)
(* RMA-C14.10: concrete diagonal-space noncollapse on rational seeds   *)
(* ------------------------------------------------------------------ *)

Definition B1410 : mat := fun i c =>
  match i, c with O, O => 1 | S O, S (S O) => 1 | _, _ => 0 end.
Definition A1410 : mat := m2 (2 # 3) (-1 # 3) 1 0.
Definition w1410 : vec := fun c => match c with O => 1 | _ => 0 end.

Theorem rma_c14_10_seed_refusal :
  meq 2 2 A1410 (sA 1 (1 # 2))
  /\ veq 2 (mv 3 B1410 (lift 2 (v2 1 1))) (v2 1 1)
  /\ veq 2 (mv 3 B1410 (lift 2 (v2 1 (-1)))) (v2 1 1)
  /\ dot 3 w1410 (lift 2 (mv 2 A1410 (v2 1 1))) == 1 # 9
  /\ dot 3 w1410 (lift 2 (mv 2 A1410 (v2 1 (-1)))) == 1
  /\ (forall G : vec -> Q, (forall u v, veq 2 u v -> G u == G v) ->
        ~ (G (mv 3 B1410 (lift 2 (v2 1 1))) == dot 3 w1410 (lift 2 (mv 2 A1410 (v2 1 1)))
           /\ G (mv 3 B1410 (lift 2 (v2 1 (-1)))) == dot 3 w1410 (lift 2 (mv 2 A1410 (v2 1 (-1)))))).
Proof.
  assert (Hb1 : veq 2 (mv 3 B1410 (lift 2 (v2 1 1))) (v2 1 1)).
  { intros i Hi. destruct i as [|[|i]]; [vm_compute; reflexivity|vm_compute; reflexivity|lia]. }
  assert (Hb2 : veq 2 (mv 3 B1410 (lift 2 (v2 1 (-1)))) (v2 1 1)).
  { intros i Hi. destruct i as [|[|i]]; [vm_compute; reflexivity|vm_compute; reflexivity|lia]. }
  assert (Hw1 : dot 3 w1410 (lift 2 (mv 2 A1410 (v2 1 1))) == 1 # 9) by (vm_compute; reflexivity).
  assert (Hw2 : dot 3 w1410 (lift 2 (mv 2 A1410 (v2 1 (-1)))) == 1) by (vm_compute; reflexivity).
  split.
  { intros i j Hi Hj. destruct i as [|[|i]]; [| |lia]; destruct j as [|[|j]];
      try lia; vm_compute; reflexivity. }
  split; [exact Hb1|]. split; [exact Hb2|]. split; [exact Hw1|]. split; [exact Hw2|].
  intros G HG [E1 E2]. rewrite Hw1 in E1. rewrite Hw2 in E2.
  rewrite (HG _ _ (transitivity Hb1 (symmetry Hb2))) in E1.
  rewrite E1 in E2. discriminate E2.
Qed.

(* ------------------------------------------------------------------ *)
(* RMA-C14.11: fixed rational rotation, exact return classification    *)
(* ------------------------------------------------------------------ *)

Fixpoint mpow (d : nat) (A : mat) (n : nat) : mat :=
  match n with O => Iden | S n' => mmul d A (mpow d A n') end.

Fixpoint qpow (t : Q) (n : nat) : Q :=
  match n with O => 1 | S n' => t * qpow t n' end.

Lemma qpow_m : forall t t' n, t == t' -> qpow t n == qpow t' n.
Proof. intros t t' n H. induction n as [|n IH]; simpl; [reflexivity|]. apply Qmult_comp; assumption. Qed.

Lemma qpow_mul : forall a b n, qpow (a * b) n == qpow a n * qpow b n.
Proof. intros a b n. induction n as [|n IH]; simpl; [ring|]. rewrite IH. ring. Qed.

Lemma qpow_add : forall t n m, qpow t (n + m) == qpow t n * qpow t m.
Proof. intros t n m. induction n as [|n IH]; simpl; [ring|]. rewrite IH. ring. Qed.

Lemma qpow_one : forall n, qpow 1 n == 1.
Proof. induction n as [|n IH]; simpl; [reflexivity|]. rewrite IH. ring. Qed.

Lemma qpow_m1 : forall n, qpow (-1) n == if Nat.even n then 1 else -1.
Proof.
  induction n as [|n IH]; simpl qpow; [reflexivity|]. rewrite IH.
  rewrite Nat.even_succ, <- Nat.negb_even. destruct (Nat.even n); simpl; ring.
Qed.

Lemma qpow_lt1 : forall s, 0 <= s -> s < 1 -> forall n, (n >= 1)%nat -> qpow s n < 1.
Proof.
  intros s H0 H1.
  assert (B : forall n, 0 <= qpow s n /\ qpow s n <= 1).
  { induction n as [|n [IHa IHb]]; simpl; [split; lra|]. split; nra. }
  intros n Hn. destruct n as [|n]; [lia|]. simpl. destruct (B n). nra.
Qed.

Lemma qpow_gt1 : forall s, 1 < s -> forall n, (n >= 1)%nat -> 1 < qpow s n.
Proof.
  intros s H1.
  assert (B : forall n, 1 <= qpow s n).
  { induction n as [|n IH]; simpl; [lra|]. nra. }
  intros n Hn. destruct n as [|n]; [lia|]. simpl. pose proof (B n). nra.
Qed.

Lemma qpow_eq1 : forall t n, (n >= 1)%nat -> qpow t n == 1 ->
  t == 1 \/ (t == -1 /\ Nat.even n = true).
Proof.
  intros t n Hn H.
  assert (Hs : qpow (t * t) n == 1) by (rewrite qpow_mul, H; ring).
  assert (Hss : t * t == 1).
  { destruct (Q_dec (t * t) 1) as [[Hlt|Hgt]|Heq]; [|exfalso|exact Heq].
    - exfalso. assert (0 <= t * t) by nra. pose proof (qpow_lt1 _ H0 Hlt n Hn). lra.
    - pose proof (qpow_gt1 _ Hgt n Hn). lra. }
  assert (Hf : (t - 1) * (t + 1) == 0) by (rewrite <- (Qplus_0_l 0); ring_simplify; rewrite Hss; ring).
  apply Qmult_integral in Hf. destruct Hf as [Hf|Hf].
  - left. lra.
  - right. assert (Ht : t == -1) by lra. split; [exact Ht|].
    rewrite (qpow_m t (-1) n Ht), qpow_m1 in H. destruct (Nat.even n); [reflexivity|].
    exfalso. discriminate H.
Qed.

Lemma veq2_iff : forall a b c e', veq 2 (v2 a b) (v2 c e') <-> a == c /\ b == e'.
Proof.
  intros. split.
  - intros H. split; [apply (H 0%nat)|apply (H 1%nat)]; lia.
  - intros [H1 H2] i Hi. destruct i as [|[|i]]; [exact H1|exact H2|lia].
Qed.

Lemma mvA : forall q a b, veq 2 (mv 2 (Aq q) (v2 a b)) (v2 (- q * b) a).
Proof. intros q a b i Hi. destruct i as [|[|i]]; [| |lia]; unfold mv, Aq, m2, v2; simpl; ring. Qed.

Lemma v2_m : forall a b a' b', a == a' -> b == b' -> veq 2 (v2 a b) (v2 a' b').
Proof. intros. apply veq2_iff. split; assumption. Qed.

Lemma it_even : forall q m x y,
  veq 2 (mv 2 (mpow 2 (Aq q) (2 * m)) (v2 x y)) (v2 (qpow (-q) m * x) (qpow (-q) m * y)).
Proof.
  intros q m x y. induction m as [|m IH].
  - simpl. rewrite mv_I. apply v2_m; ring.
  - replace (2 * S m)%nat with (S (S (2 * m))) by lia. simpl mpow.
    rewrite mv_mmul. rewrite (mv_compat _ _ _ _ _ _ (reflexivity _) (mv_mmul 2 2 2 _ _ _)).
    rewrite (mv_compat _ _ _ _ _ _ (reflexivity _) (mv_compat _ _ _ _ _ _ (reflexivity _) IH)).
    rewrite (mv_compat _ _ _ _ _ _ (reflexivity _) (mvA _ _ _)). rewrite mvA.
    simpl qpow. apply v2_m; ring.
Qed.

Lemma it_odd : forall q m x y,
  veq 2 (mv 2 (mpow 2 (Aq q) (S (2 * m))) (v2 x y))
        (v2 (qpow (-q) m * (- q * y)) (qpow (-q) m * x)).
Proof.
  intros q m x y. simpl mpow. rewrite mv_mmul.
  rewrite (mv_compat _ _ _ _ _ _ (reflexivity _) (it_even q m x y)). rewrite mvA.
  apply v2_m; ring.
Qed.

Ltac modl n := pose proof (Nat.div_mod_eq n 4); pose proof (Nat.mod_upper_bound n 4 ltac:(lia)).

Lemma lin_zero : forall c x, c * x == x -> ~ x == 0 -> c == 1.
Proof.
  intros c x H Hx. assert (E : (c - 1) * x == 0).
  { transitivity (c * x - x); [ring|]. rewrite H. ring. }
  apply Qmult_integral in E. destruct E as [E|E]; [lra|contradiction].
Qed.

Lemma even_double : forall m, Nat.even (2 * m) = true.
Proof. intros m. rewrite Nat.even_mul. reflexivity. Qed.

Lemma odd_double : forall m, Nat.even (2 * m + 1) = false.
Proof. intros m. rewrite Nat.add_1_r, Nat.even_succ, <- Nat.negb_even, even_double. reflexivity. Qed.

Theorem rma_c14_11_return_classification : forall q x y n,
  (n >= 1)%nat -> ~ (x == 0 /\ y == 0) ->
  (veq 2 (mv 2 (mpow 2 (Aq q) n) (v2 x y)) (v2 x y) <->
     (q == 1 /\ Nat.modulo n 4 = 0%nat) \/ (q == -1 /\ (Nat.even n = true \/ x == y))).
Proof.
  intros q x y n Hn Hz.
  destruct (Nat.Even_or_Odd n) as [[m Hm]|[m Hm]]; subst n.
  - (* even tick n = 2m, m >= 1 *)
    assert (Hm1 : (m >= 1)%nat) by lia.
    assert (Step : veq 2 (mv 2 (mpow 2 (Aq q) (2 * m)) (v2 x y)) (v2 x y) <-> qpow (-q) m == 1).
    { split.
      - intros H. rewrite (it_even q m x y) in H. apply veq2_iff in H. destruct H as [H1 H2].
        destruct (Qeq_dec x 0) as [Hx|Hx].
        + apply (lin_zero _ y H2). intro Hy. apply Hz. split; assumption.
        + apply (lin_zero _ x H1 Hx).
      - intros Hc. rewrite (it_even q m x y). apply v2_m; rewrite Hc; ring. }
    rewrite Step. rewrite even_double. split.
    + intros Hc. destruct (qpow_eq1 (-q) m Hm1 Hc) as [H1|[H1 He]].
      * right. split; [lra|left; reflexivity].
      * left. split; [lra|]. apply Nat.even_spec in He. destruct He as [k ->]. modl (2 * (2 * k))%nat. lia.
    + intros [[Hq Hmod]|[Hq _]].
      * assert (Hk : exists k, m = (2 * k)%nat) by (modl (2 * m)%nat; exists ((2 * m) / 4)%nat; lia).
        destruct Hk as [k ->]. rewrite (qpow_m (-q) (-1)) by lra. rewrite qpow_m1, even_double.
        reflexivity.
      * rewrite (qpow_m (-q) 1) by lra. apply qpow_one.
  - (* odd tick n = 2m+1 *)
    rewrite odd_double. replace (2 * m + 1)%nat with (S (2 * m)) by lia.
    split.
    + intros H. rewrite (it_odd q m x y) in H. apply veq2_iff in H. destruct H as [H1 H2].
      assert (Hx : ~ x == 0).
      { intro Hx. apply Hz. split; [exact Hx|]. rewrite <- H2, Hx. ring. }
      set (c := qpow (- q) m) in *.
      assert (Hkey : (c * c * - q) * x == x).
      { setoid_replace ((c * c * - q) * x) with (c * (- q * (c * x))) by ring.
        rewrite H2. exact H1. }
      assert (Hodd : qpow (- q) (2 * m + 1) == 1).
      { rewrite qpow_add. replace (2 * m)%nat with (m + m)%nat by lia.
        rewrite qpow_add. fold c. simpl qpow.
        transitivity (c * c * - q); [ring|]. apply (lin_zero _ x Hkey Hx). }
      destruct (qpow_eq1 (- q) (2 * m + 1) ltac:(lia) Hodd) as [Hq|[_ He]].
      * right. split; [lra|right].
        assert (Hc : c == 1) by (unfold c; rewrite (qpow_m (-q) 1) by exact Hq; apply qpow_one).
        rewrite <- H2, Hc. ring.
      * rewrite odd_double in He. discriminate He.
    + intros [[_ Hmod]|[Hq [He|Hxy]]].
      * exfalso. modl (S (2 * m))%nat. lia.
      * discriminate He.
      * rewrite (it_odd q m x y). apply v2_m.
        -- rewrite (qpow_m (-q) 1) by lra. rewrite qpow_one, Hq, Hxy. ring.
        -- rewrite (qpow_m (-q) 1) by lra. rewrite qpow_one, Hxy. ring.
Qed.

(* Trivial cases stated in C14.11: zero seed always returns; q = 0
   gives A^2 = O_2 and no positive tick returns a nonzero seed. *)
Theorem rma_c14_11_trivial_cases :
  (forall q n, veq 2 (mv 2 (mpow 2 (Aq q) n) (v2 0 0)) (v2 0 0))
  /\ meq 2 2 (mmul 2 (Aq 0) (Aq 0)) Ozero
  /\ (forall n x y, (n >= 1)%nat -> ~ (x == 0 /\ y == 0) ->
        ~ veq 2 (mv 2 (mpow 2 (Aq 0) n) (v2 x y)) (v2 x y)).
Proof.
  split; [|split].
  - intros q n. destruct (Nat.Even_or_Odd n) as [[m ->]|[m ->]].
    + rewrite it_even. apply v2_m; ring.
    + rewrite Nat.add_1_r, it_odd. apply v2_m; ring.
  - intros i j Hi Hj. destruct i as [|[|i]]; [| |lia]; destruct j as [|[|j]]; try lia;
      unfold mmul, Aq, m2, Ozero; simpl; ring.
  - intros n x y Hn Hz H. apply (rma_c14_11_return_classification 0 x y n Hn Hz) in H.
    destruct H as [[H _]|[H _]]; discriminate H.
Qed.

(* ------------------------------------------------------------------ *)
(* RMA-C14.12: supplied periodic word and finite return witness        *)
(* ------------------------------------------------------------------ *)

(* U_n = A_n * ... * A_1 for the word [A_1; ...; A_n]. *)
Definition Uw (d : nat) (wd : list mat) : mat := fold_left (fun U A => mmul d A U) wd Iden.
Definition exec1 (d : nat) (wd : list mat) (z : vec) : vec := fold_left (fun z A => mv d A z) wd z.
Fixpoint execj (d : nat) (wd : list mat) (j : nat) (z : vec) : vec :=
  match j with O => z | S j' => exec1 d wd (execj d wd j' z) end.

Lemma exec1_gen : forall d wd U0 z z', veq d z' (mv d U0 z) ->
  veq d (fold_left (fun z A => mv d A z) wd z') (mv d (fold_left (fun U A => mmul d A U) wd U0) z).
Proof.
  intros d wd. induction wd as [|A wd IH]; intros U0 z z' H; simpl; [exact H|].
  apply IH. rewrite (mv_compat _ _ _ _ _ _ (reflexivity A) H). symmetry. apply mv_mmul.
Qed.

Lemma exec1_U : forall d wd z, veq d (exec1 d wd z) (mv d (Uw d wd) z).
Proof. intros. apply exec1_gen. symmetry. apply mv_I. Qed.

Lemma col_Iden : forall d i, (i < d)%nat -> veq d (col Iden i) (e i).
Proof. intros d i Hi k Hk. unfold col, Iden, e. rewrite Nat.eqb_sym. reflexivity. Qed.

Theorem rma_c14_12_repeated_word : forall d (wd : list mat) j,
  (forall z, veq d (execj d wd j z) (mv d (mpow d (Uw d wd) j) z))
  /\ ((forall i, (i < d)%nat -> veq d (execj d wd j (e i)) (e i))
       <-> meq d d (mpow d (Uw d wd) j) Iden)
  /\ (meq d d (mpow d (Uw d wd) j) Iden -> forall z, veq d (execj d wd j z) z)
  /\ (~ meq d d (mpow d (Uw d wd) j) Iden ->
        exists i k, (i < d)%nat /\ (k < d)%nat
          /\ ~ msub (mpow d (Uw d wd) j) Iden k i == 0
          /\ ~ veq d (execj d wd j (e i)) (e i)).
Proof.
  intros d wd j.
  assert (H1 : forall z, veq d (execj d wd j z) (mv d (mpow d (Uw d wd) j) z)).
  { induction j as [|j IH]; intros z; simpl.
    - symmetry. apply mv_I.
    - rewrite exec1_U. rewrite (mv_compat _ _ _ _ _ _ (reflexivity _) (IH z)).
      symmetry. apply mv_mmul. }
  set (M := mpow d (Uw d wd) j) in *.
  assert (Hcol : forall i, (i < d)%nat -> veq d (execj d wd j (e i)) (col M i)).
  { intros i Hi. rewrite H1. apply mv_e. exact Hi. }
  assert (H2 : (forall i, (i < d)%nat -> veq d (execj d wd j (e i)) (e i)) <-> meq d d M Iden).
  { split.
    - intros H k i Hk Hi. pose proof (H i Hi k Hk) as E. rewrite (Hcol i Hi k Hk) in E.
      unfold col in E. rewrite E. unfold e, Iden. rewrite Nat.eqb_sym. reflexivity.
    - intros H i Hi. rewrite (Hcol i Hi). rewrite <- (col_Iden d i Hi).
      intros k Hk. unfold col. apply H; assumption. }
  split; [exact H1|]. split; [exact H2|]. split.
  - intros HI z. rewrite H1. rewrite (mv_compat _ _ _ _ _ _ HI (reflexivity z)). apply mv_I.
  - intros Hn. assert (Hs : ~ meq d d (msub M Iden) Ozero).
    { intro H0. apply Hn. intros k i Hk Hi. pose proof (H0 k i Hk Hi) as E.
      unfold msub, Ozero in E. lra. }
    destruct (meq_Ozero_entry d d _ Hs) as [k [i [Hk [Hi Hnz]]]].
    exists i, k. split; [exact Hi|]. split; [exact Hk|]. split; [exact Hnz|].
    intros Hv. apply Hnz. pose proof (Hv k Hk) as E. rewrite (Hcol i Hi k Hk) in E.
    unfold msub, col in *. rewrite E. unfold e, Iden. rewrite Nat.eqb_sym. ring.
Qed.

(* Tape part of C14.12: appended lengths add independently of endpoint
   identity; an identity endpoint does not imply an unchanged Tape. *)
Definition rep (wo : list op) (j : nat) : list op := concat (repeat wo j).
Definition app_len (wo : list op) : nat := list_sum (map (fun o => length (opH o)) wo).

Lemma forms_fold_left : forall d wo p,
  length (opH (fold_left (star d) wo p)) = (length (opH p) + app_len wo)%nat.
Proof.
  intros d wo. induction wo as [|o wo IH]; intros p; simpl; [unfold app_len; simpl; lia|].
  rewrite IH. simpl. rewrite length_app, pull_list_length. unfold app_len. simpl. lia.
Qed.

Lemma app_len_app : forall a b, app_len (a ++ b) = (app_len a + app_len b)%nat.
Proof. intros. unfold app_len. rewrite map_app, list_sum_app. reflexivity. Qed.

Lemma app_len_rep : forall wo j, app_len (rep wo j) = (j * app_len wo)%nat.
Proof.
  intros wo j. induction j as [|j IH]; [reflexivity|].
  unfold rep in *. simpl. rewrite app_len_app, IH. lia.
Qed.

Theorem rma_c14_12_tape : forall d (wo : list op) j (z : vec) (T : list Q),
  length (forms (fold d (rep wo j))) = (j * app_len wo)%nat
  /\ length (snd (run d (fold d (rep wo j)) z T)) = (length T + j * app_len wo)%nat
  /\ ((j > 0)%nat -> (app_len wo > 0)%nat ->
        ~ E2 d (fold d (rep wo j)) unit
        /\ (length (snd (run d (fold d (rep wo j)) z T)) > length T)%nat)
  /\ (E0 2 (fold 2 (rep [mkOp Iden [Iden]] 1)) unit
      /\ ~ E2 2 (fold 2 (rep [mkOp Iden [Iden]] 1)) unit).
Proof.
  intros d wo j z T.
  assert (L : length (forms (fold d (rep wo j))) = (j * app_len wo)%nat).
  { unfold forms, fold. rewrite forms_fold_left, app_len_rep. reflexivity. }
  assert (LT : length (snd (run d (fold d (rep wo j)) z T)) = (length T + j * app_len wo)%nat).
  { unfold run. simpl. rewrite length_app, read_length. unfold forms in L. rewrite L. reflexivity. }
  split; [exact L|]. split; [exact LT|]. split.
  - intros Hj Ha. split.
    + intros [_ HH]. apply Forall2_length in HH. unfold forms in L. simpl in HH. rewrite L in HH. nia.
    + rewrite LT. nia.
  - split.
    + unfold E0. simpl. apply mmul_I_l.
    + intros [_ HH]. apply Forall2_length in HH. simpl in HH. discriminate HH.
Qed.

(* ------------------------------------------------------------------ *)
(* RMA-C14.8: linear and combined query carriers                       *)
(* ------------------------------------------------------------------ *)

Definition xcomb (d : nat) (z : vec) : vec :=
  fun i => if Nat.ltb i d then z i else lift d z (i - d)%nat.
Definition Tcomb (d : nat) (A : mat) : mat := fun i j =>
  if Nat.ltb i d then (if Nat.ltb j d then A i j else 0)
  else (if Nat.ltb j d then 0 else Tm d A (i - d)%nat (j - d)%nat).

Lemma sum_split : forall a b f, sum (a + b) f == sum a f + sum b (fun j => f (a + j)%nat).
Proof.
  intros a b f. induction b as [|b IH]; simpl.
  - rewrite Nat.add_0_r. ring.
  - rewrite Nat.add_succ_r. simpl. rewrite IH. ring.
Qed.

Lemma ltb_add : forall d j, Nat.ltb (d + j) d = false.
Proof. intros. apply Nat.ltb_ge. lia. Qed.

Lemma add_sub_l : forall d j, (d + j - d = j)%nat.
Proof. intros. lia. Qed.

Theorem rma_c14_8_combined_transfer : forall d (A B : mat) (z : vec),
  veq (d + sdim d) (xcomb d (mv d A z)) (mv (d + sdim d) (Tcomb d A) (xcomb d z))
  /\ meq (d + sdim d) (d + sdim d) (Tcomb d (mmul d B A))
         (mmul (d + sdim d) (Tcomb d B) (Tcomb d A))
  (* linear-only carrier: x(z) = z, T(A) = A *)
  /\ veq d (mv d A z) (mv d A z)
  /\ meq d d (mmul d B A) (mmul d B A).
Proof.
  intros d A B z. set (s := sdim d). split; [|split; [|split; reflexivity]].
  - intros i Hi. unfold mv at 2. rewrite sum_split.
    destruct (Nat.ltb_spec i d) as [Hid|Hid].
    + unfold xcomb at 1. rewrite (proj2 (Nat.ltb_lt i d) Hid).
      rewrite (sum_zero s) by (intros j _; unfold Tcomb; rewrite (proj2 (Nat.ltb_lt i d) Hid), ltb_add; ring).
      rewrite Qplus_0_r. unfold mv. apply sum_ext. intros j Hj.
      unfold Tcomb, xcomb. rewrite (proj2 (Nat.ltb_lt i d) Hid), (proj2 (Nat.ltb_lt j d) Hj). reflexivity.
    + unfold xcomb at 1. rewrite (proj2 (Nat.ltb_ge i d) Hid).
      rewrite (sum_zero d) by (intros j Hj; unfold Tcomb; rewrite (proj2 (Nat.ltb_ge i d) Hid),
                                                     (proj2 (Nat.ltb_lt j d) Hj); ring).
      rewrite Qplus_0_l. rewrite (lift_mv d A z (i - d)%nat ltac:(unfold s in Hi; lia)).
      unfold mv. apply sum_ext. intros j Hj. unfold Tcomb, xcomb.
      rewrite (proj2 (Nat.ltb_ge i d) Hid), !ltb_add, add_sub_l. reflexivity.
  - pose proof (proj1 (proj2 (proj2 (rma_c14_1_lift_transfer d A B Ozero vzero
                    ltac:(intros a b _ _; reflexivity))))) as HT.
    intros i j Hi Hj. unfold mmul at 2. rewrite sum_split. unfold Tcomb.
    destruct (Nat.ltb_spec i d) as [Hid|Hid]; destruct (Nat.ltb_spec j d) as [Hjd|Hjd].
    + rewrite (sum_zero s) by (intros k _; rewrite ltb_add; ring). rewrite Qplus_0_r.
      unfold mmul. apply sum_ext. intros k Hk. rewrite (proj2 (Nat.ltb_lt k d) Hk). reflexivity.
    + rewrite (sum_zero d) by (intros k Hk; rewrite (proj2 (Nat.ltb_lt k d) Hk); ring).
      rewrite (sum_zero s) by (intros k _; rewrite ltb_add; ring). ring.
    + rewrite (sum_zero d) by (intros k Hk; rewrite (proj2 (Nat.ltb_lt k d) Hk); ring).
      rewrite (sum_zero s) by (intros k _; rewrite ltb_add; ring). ring.
    + rewrite (sum_zero d) by (intros k Hk; rewrite (proj2 (Nat.ltb_lt k d) Hk); ring).
      rewrite Qplus_0_l. rewrite (HT (i - d)%nat (j - d)%nat ltac:(unfold s in Hi; lia) ltac:(unfold s in Hj; lia)).
      unfold mmul. apply sum_ext. intros k _. rewrite ltb_add, add_sub_l. reflexivity.
Qed.

(* C14.2/C14.3 on the combined carrier (C14.4, C14.6B, C14.7 are stated
   for an arbitrary carrier length s and transfer family TT above). *)
Theorem rma_c14_8_combined_closure : forall d As E r w (Bm Jm Lm Wm Dm : nat -> mat) p a z,
  legal E a p ->
  (forall x, In x p -> EDGE (d + sdim d) (fun k => Tcomb d (As k)) E r Bm Dm x) ->
  (forall i, (i <= length p)%nat -> OBS (d + sdim d) r w Bm Lm Wm (endm E a (firstn i p))) ->
  forall i, (i <= length p)%nat ->
    let q := firstn i p in
    veq (w (endm E a q))
        (mv (r (endm E a q)) (Lm (endm E a q)) (yend E r Dm q (mv (d + sdim d) (Bm a) (xcomb d z))))
        (mv (d + sdim d) (Wm (endm E a q)) (xcomb d (zend d As E q z))).
Proof.
  intros d As E r w Bm Jm Lm Wm Dm p a z Hl He Ho i Hi q.
  destruct (c14_3_generic d (d + sdim d) As (xcomb d) (fun k => Tcomb d (As k)) E r w Bm Jm Lm Wm Dm
              (fun k z0 => proj1 (rma_c14_8_combined_transfer d (As k) Iden z0)) p a z Hl He Ho)
    as [H _]. apply (H i Hi).
Qed.

Definition vneg (v : vec) : vec := fun k => - v k.
Definition comb_seeds (d : nat) : list vec :=
  flat_map (fun i => [e i; vneg (e i)]) (seq 0 d) ++
  flat_map (fun i => map (fun j => vadd (e i) (e j)) (seq (S i) (d - S i))) (seq 0 d).

Theorem rma_c14_8_seed_identification : forall d (u u' : vec),
  (forall z, In z (comb_seeds d) ->
     dot (d + sdim d) u (xcomb d z) == dot (d + sdim d) u' (xcomb d z)) ->
  veq (d + sdim d) u u'.
Proof.
  intros d u u' H. set (s := sdim d).
  set (D := vsub u u').
  assert (HD : forall z, In z (comb_seeds d) ->
             sum d (fun k => D k * z k) + sum s (fun c => D (d + c)%nat * lift d z c) == 0).
  { intros z Hz. pose proof (H z Hz) as E. unfold dot in E. rewrite !sum_split in E.
    unfold D, vsub.
    transitivity ((sum d (fun i => u i * xcomb d z i) + sum s (fun j => u (d + j)%nat * xcomb d z (d + j)%nat))
                  - (sum d (fun i => u' i * xcomb d z i) + sum s (fun j => u' (d + j)%nat * xcomb d z (d + j)%nat))).
    - assert (X1 : forall i, (i < d)%nat -> xcomb d z i == z i)
        by (intros i Hi; unfold xcomb; rewrite (proj2 (Nat.ltb_lt i d) Hi); reflexivity).
      assert (X2 : forall j, xcomb d z (d + j)%nat == lift d z j)
        by (intros j; unfold xcomb; rewrite ltb_add, add_sub_l; reflexivity).
      rewrite (sum_ext d (fun i => u i * xcomb d z i) (fun i => u i * z i))
        by (intros i Hi; rewrite X1 by exact Hi; reflexivity).
      rewrite (sum_ext d (fun i => u' i * xcomb d z i) (fun i => u' i * z i))
        by (intros i Hi; rewrite X1 by exact Hi; reflexivity).
      rewrite (sum_ext s (fun j => u (d + j)%nat * xcomb d z (d + j)%nat) (fun j => u (d + j)%nat * lift d z j))
        by (intros j _; rewrite X2; reflexivity).
      rewrite (sum_ext s (fun j => u' (d + j)%nat * xcomb d z (d + j)%nat) (fun j => u' (d + j)%nat * lift d z j))
        by (intros j _; rewrite X2; reflexivity).
      rewrite (sum_ext d (fun k => (u k - u' k) * z k) (fun k => u k * z k - u' k * z k)) by (intros; ring).
      rewrite (sum_ext s (fun c => (u (d + c)%nat - u' (d + c)%nat) * lift d z c)
                 (fun c => u (d + c)%nat * lift d z c - u' (d + c)%nat * lift d z c)) by (intros; ring).
      rewrite !sum_minus. ring.
    - fold s in E. rewrite E. ring. }
  assert (Hin1 : forall i, (i < d)%nat -> In (e i) (comb_seeds d) /\ In (vneg (e i)) (comb_seeds d)).
  { intros i Hi. unfold comb_seeds. split; apply in_or_app; left; apply in_flat_map;
      exists i; (split; [apply in_seq; lia|simpl; tauto]). }
  assert (Hlin : forall i, (i < d)%nat -> D i == 0).
  { intros i Hi. destruct (Hin1 i Hi) as [H1 H2].
    pose proof (HD _ H1) as E1. pose proof (HD _ H2) as E2.
    assert (S1 : sum d (fun k => D k * e i k) == D i).
    { rewrite (sum_single d i _ Hi). unfold e. rewrite Nat.eqb_refl. ring.
      intros k _ Hk. unfold e. destruct (Nat.eqb_spec i k); [lia|ring]. }
    assert (S2 : sum d (fun k => D k * vneg (e i) k) == - D i).
    { rewrite (sum_single d i _ Hi). unfold vneg, e. rewrite Nat.eqb_refl. ring.
      intros k _ Hk. unfold vneg, e. destruct (Nat.eqb_spec i k); [lia|ring]. }
    assert (S3 : sum s (fun c => D (d + c)%nat * lift d (vneg (e i)) c)
                 == sum s (fun c => D (d + c)%nat * lift d (e i) c)).
    { apply sum_ext. intros c _. unfold lift, vneg.
      destruct (nth c (Jd d) (0%nat, 0%nat)). ring. }
    rewrite S1 in E1. rewrite S2, S3 in E2. lra. }
  assert (Hq : meq 1 s (fun _ c => D (d + c)%nat) Ozero).
  { apply rma_c6_3_coefficient_witness. intros z Hz r Hr.
    assert (Hz' : In z (comb_seeds d)).
    { unfold Seeds in Hz. apply in_app_or in Hz. destruct Hz as [Hz|Hz].
      - apply in_map_iff in Hz. destruct Hz as [i [<- Hi]]. apply in_seq in Hi. apply Hin1. lia.
      - unfold comb_seeds. apply in_or_app. right. exact Hz. }
    pose proof (HD z Hz') as E.
    rewrite (sum_zero d) in E by (intros k Hk; rewrite (Hlin k Hk); ring).
    unfold mv, Ozero. fold s. transitivity 0.
    - rewrite <- E. ring.
    - symmetry. apply sum_zero. intros; ring. }
  intros k Hk. destruct (Nat.ltb_spec k d) as [Hkd|Hkd].
  - pose proof (Hlin k Hkd) as E. unfold D, vsub in E. lra.
  - pose proof (Hq 0%nat (k - d)%nat ltac:(lia) ltac:(unfold s in Hk; lia)) as E.
    simpl in E. replace (d + (k - d))%nat with k in E by lia. unfold D, vsub, Ozero in E. lra.
Qed.

(* RMA-C14.9 on the quadratic lift: at every prefix of the supplied finite
   context list, reduced mode = source mode, y = B_a lift(z), and the
   reduced ordered Tape agrees entrywise with the source Tape. *)
Theorem rma_c14_9_adaptive_replay :
  forall d As E r w (Bm Lm Wm Dm : nat -> mat) (Ctx : Type) (sel : nat -> Ctx -> nat)
         (idx : nat -> nat -> list nat) (adv : nat -> nat -> list Q -> nat)
         (eidx : nat -> nat -> nat -> nat) (ctx : list Ctx) a z T,
  (forall a, OBS (sdim d) r w Bm Lm Wm a) ->
  (forall a k, Forall (fun i => (i < w a)%nat) (idx a k)) ->
  (forall a k u v, leq u v -> adv a k u = adv a k v) ->
  Forall (COVER (sdim d) (Tk d As) E r Bm Dm eidx)
    (strace d (sdim d) As (lift d) Wm Ctx sel idx adv (a, z, T) ctx) ->
  forall i, RREL (sdim d) (lift d) r Bm
    (srun d (sdim d) As (lift d) Wm Ctx sel idx adv (a, z, T) (firstn i ctx))
    (rrun r Lm Dm Ctx sel idx adv eidx (a, mv (sdim d) (Bm a) (lift d z), T) (firstn i ctx)).
Proof.
  intros. eapply c14_9_generic; eauto.
  - apply LIFT_quad.
  - cbn [RREL]. split; [reflexivity|]. split; [reflexivity|apply leq_refl].
Qed.
