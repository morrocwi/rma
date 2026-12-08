(* SPDX-FileCopyrightText: 2026 Yaoharee Lahtee
   SPDX-License-Identifier: MIT
   RMA formal check, addendum C6.6 (docs/STATEMENTS_C6_6.md):
   finite certificate construction.  D66.2 elimination with shadow E,
   greedy basis selection, total certificate constructor, section,
   validator, row-span admission, ordered form constructor and the
   fixed exact witnesses.  Scalars are exact rationals (Q); matrices
   are the carrier of RMA_M00_Base (nat -> nat -> Q read on a declared
   finite shape).  Every loop is structural recursion on a finite list
   or on a fuel equal to the stated bound.  Author: Yaoharee Lahtee. *)

From Coq Require Import QArith Qfield Lia List Bool Arith Setoid Morphisms.
From RMA Require Import RMA_M00_Base RMA_M00_Rank RMA_M01_Scalar RMA_M02_Compose
  RMA_M03_Adaptive RMA_M04_Readout.
Import ListNotations.
Open Scope Q_scope.

(* ------------------------------------------------------------------ *)
(* Small facts                                                         *)
(* ------------------------------------------------------------------ *)

Definition nzb (q : Q) : bool := negb (Qeq_bool q 0).

Lemma nzb_true : forall q, nzb q = true <-> ~ q == 0.
Proof.
  intros q. unfold nzb. rewrite negb_true_iff. split.
  - intros H E. apply Qeq_bool_iff in E. congruence.
  - intros H. destruct (Qeq_bool q 0) eqn:E; [|reflexivity].
    exfalso. apply H. apply Qeq_bool_iff. exact E.
Qed.

Lemma nzb_false : forall q, nzb q = false <-> q == 0.
Proof.
  intros q. unfold nzb. rewrite negb_false_iff. apply Qeq_bool_iff.
Qed.

Lemma Iden_row : forall p x b (M : mat), (x < p)%nat ->
  sum p (fun l => Iden x l * M l b) == M x b.
Proof. intros p x b M Hx. exact (mmul_I_l p (S b) M x b Hx ltac:(lia)). Qed.

Lemma Iden_sym : forall a b, Iden a b = Iden b a.
Proof. intros a b. unfold Iden. rewrite Nat.eqb_sym. reflexivity. Qed.

(* Strictly increasing finite list of indices. *)
Definition incr (l : list nat) : Prop :=
  forall a b, (a < b)%nat -> (b < length l)%nat -> (nth a l 0 < nth b l 0)%nat.

Definition below (j : nat) (l : list nat) : Prop :=
  forall a, (a < length l)%nat -> (nth a l 0 < j)%nat.

Lemma incr_snoc : forall l j, incr l -> below j l -> incr (l ++ [j]).
Proof.
  intros l j Hi Hb a b Hab Hbl. rewrite length_app in Hbl. simpl in Hbl.
  rewrite app_nth1 by lia.
  destruct (Nat.eq_dec b (length l)) as [->|Hne].
  - rewrite app_nth2 by lia. rewrite Nat.sub_diag. simpl. apply Hb. lia.
  - rewrite app_nth1 by lia. apply Hi; lia.
Qed.

Lemma below_snoc : forall l j j', below j' l -> (j < j')%nat -> below j' (l ++ [j]).
Proof.
  intros l j j' Hb Hj a Ha. rewrite length_app in Ha. simpl in Ha.
  destruct (Nat.lt_ge_cases a (length l)).
  - rewrite app_nth1 by lia. apply Hb. lia.
  - rewrite app_nth2 by lia. replace (a - length l)%nat with 0%nat by lia. exact Hj.
Qed.

Lemma below_mono : forall l j j', below j l -> (j <= j')%nat -> below j' l.
Proof. intros l j j' H Hj a Ha. specialize (H a Ha). lia. Qed.

Lemma incr_NoDup : forall l, incr l -> NoDup l.
Proof.
  intros l H. apply (NoDup_nth l 0%nat). intros a b Ha Hb E.
  destruct (Nat.lt_trichotomy a b) as [Hab|[Hab|Hab]]; [|exact Hab|].
  - specialize (H a b Hab Hb). lia.
  - specialize (H b a Hab Ha). lia.
Qed.

(* ------------------------------------------------------------------ *)
(* Elementary row operations as left multiplications (C6.6a)           *)
(* ------------------------------------------------------------------ *)

Definition swap_rows (i k : nat) (M : mat) : mat :=
  fun a b => if Nat.eqb a i then M k b else if Nat.eqb a k then M i b else M a b.
Definition div_row (k : nat) (v : Q) (M : mat) : mat :=
  fun a b => if Nat.eqb a k then M a b / v else M a b.
Definition mul_row (k : nat) (v : Q) (M : mat) : mat :=
  fun a b => if Nat.eqb a k then M a b * v else M a b.
Definition sub_row (j k : nat) (f : Q) (M : mat) : mat :=
  fun a b => if Nat.eqb a j then M a b - f * M k b else M a b.
Definition add_row (j k : nat) (f : Q) (M : mat) : mat :=
  fun a b => if Nat.eqb a j then M a b + f * M k b else M a b.

Inductive rop : Type :=
| RSwap (i k : nat)
| RDiv (k : nat) (v : Q)
| RSub (j k : nat) (f : Q).

Definition apply_rop (o : rop) (M : mat) : mat :=
  match o with
  | RSwap i k => swap_rows i k M
  | RDiv k v => div_row k v M
  | RSub j k f => sub_row j k f M
  end.

Definition undo_rop (o : rop) (M : mat) : mat :=
  match o with
  | RSwap i k => swap_rows i k M
  | RDiv k v => mul_row k v M
  | RSub j k f => add_row j k f M
  end.

(* Validity: valid row indices, nonzero divisor, distinct rows. *)
Definition rop_ok (p : nat) (o : rop) : Prop :=
  match o with
  | RSwap i k => (i < p)%nat /\ (k < p)%nat
  | RDiv k v => (k < p)%nat /\ ~ v == 0
  | RSub j k f => (j < p)%nat /\ (k < p)%nat /\ j <> k
  end.

Definition Umat (o : rop) : mat := apply_rop o Iden.
Definition Uinv (o : rop) : mat := undo_rop o Iden.

Lemma apply_left : forall p w o M, rop_ok p o ->
  meq p w (apply_rop o M) (mmul p (Umat o) M).
Proof.
  intros p w o M Hok a b Ha Hb. unfold Umat, mmul.
  destruct o as [i k|k v|j k f]; simpl in Hok |- *.
  - destruct Hok as [Hi Hk]. unfold swap_rows.
    destruct (Nat.eqb a i); [|destruct (Nat.eqb a k)];
      symmetry; apply Iden_row; assumption.
  - destruct Hok as [Hk Hv]. unfold div_row.
    destruct (Nat.eqb_spec a k) as [->|Hne].
    + rewrite (sum_ext p _ (fun l => / v * (Iden k l * M l b))) by (intros; unfold Qdiv; ring).
      rewrite sum_scal_l, (Iden_row p k b M Hk). unfold Qdiv. ring.
    + symmetry. apply Iden_row; assumption.
  - destruct Hok as [Hj [Hk Hjk]]. unfold sub_row.
    destruct (Nat.eqb_spec a j) as [->|Hne].
    + rewrite (sum_ext p _ (fun l => Iden j l * M l b - f * (Iden k l * M l b)))
        by (intros; ring).
      rewrite sum_minus, sum_scal_l, (Iden_row p j b M Hj), (Iden_row p k b M Hk). ring.
    + symmetry. apply Iden_row; assumption.
Qed.

Lemma undo_left : forall p w o M, rop_ok p o ->
  meq p w (undo_rop o M) (mmul p (Uinv o) M).
Proof.
  intros p w o M Hok a b Ha Hb. unfold Uinv, mmul.
  destruct o as [i k|k v|j k f]; simpl in Hok |- *.
  - destruct Hok as [Hi Hk]. unfold swap_rows.
    destruct (Nat.eqb a i); [|destruct (Nat.eqb a k)];
      symmetry; apply Iden_row; assumption.
  - destruct Hok as [Hk Hv]. unfold mul_row.
    destruct (Nat.eqb_spec a k) as [->|Hne].
    + rewrite (sum_ext p _ (fun l => (Iden k l * M l b) * v)) by (intros; ring).
      rewrite sum_scal_r, (Iden_row p k b M Hk). ring.
    + symmetry. apply Iden_row; assumption.
  - destruct Hok as [Hj [Hk Hjk]]. unfold add_row.
    destruct (Nat.eqb_spec a j) as [->|Hne].
    + rewrite (sum_ext p _ (fun l => Iden j l * M l b + f * (Iden k l * M l b)))
        by (intros; ring).
      rewrite sum_plus, sum_scal_l, (Iden_row p j b M Hj), (Iden_row p k b M Hk). ring.
    + symmetry. apply Iden_row; assumption.
Qed.

Lemma apply_undo_pt : forall p o a b, rop_ok p o ->
  apply_rop o (undo_rop o Iden) a b == Iden a b.
Proof.
  intros p o a b Hok. destruct o as [i k|k v|j k f]; simpl in Hok |- *.
  - unfold swap_rows.
    destruct (Nat.eqb_spec a i), (Nat.eqb_spec k i), (Nat.eqb_spec k k),
             (Nat.eqb_spec i i), (Nat.eqb_spec a k); subst; try reflexivity; try lia.
  - destruct Hok as [_ Hv]. unfold div_row, mul_row.
    destruct (Nat.eqb_spec a k); [|reflexivity]. field. exact Hv.
  - destruct Hok as [_ [_ Hjk]]. unfold sub_row, add_row.
    destruct (Nat.eqb_spec a j); [|reflexivity]. subst.
    destruct (Nat.eqb_spec k j); [lia|]. ring.
Qed.

Lemma undo_apply_pt : forall p o a b, rop_ok p o ->
  undo_rop o (apply_rop o Iden) a b == Iden a b.
Proof.
  intros p o a b Hok. destruct o as [i k|k v|j k f]; simpl in Hok |- *.
  - unfold swap_rows.
    destruct (Nat.eqb_spec a i), (Nat.eqb_spec k i), (Nat.eqb_spec k k),
             (Nat.eqb_spec i i), (Nat.eqb_spec a k); subst; try reflexivity; try lia.
  - destruct Hok as [_ Hv]. unfold div_row, mul_row.
    destruct (Nat.eqb_spec a k); [|reflexivity]. field. exact Hv.
  - destruct Hok as [_ [_ Hjk]]. unfold sub_row, add_row.
    destruct (Nat.eqb_spec a j); [|reflexivity]. subst.
    destruct (Nat.eqb_spec k j); [lia|]. ring.
Qed.

Lemma U_Uinv : forall p o, rop_ok p o -> meq p p (mmul p (Umat o) (Uinv o)) Iden.
Proof.
  intros p o Hok. rewrite <- (apply_left p p o (Uinv o) Hok).
  intros a b _ _. apply (apply_undo_pt p); exact Hok.
Qed.

Lemma Uinv_U : forall p o, rop_ok p o -> meq p p (mmul p (Uinv o) (Umat o)) Iden.
Proof.
  intros p o Hok. rewrite <- (undo_left p p o (Umat o) Hok).
  intros a b _ _. apply (undo_apply_pt p); exact Hok.
Qed.

Definition apply_rops (os : list rop) (M : mat) : mat :=
  fold_left (fun X o => apply_rop o X) os M.

(* V: undo the recorded operations in reverse order, V := V * U^-1. *)
Definition undo_mat (p : nat) (os : list rop) (V : mat) : mat :=
  fold_left (fun V o => mmul p V (Uinv o)) os V.

Lemma apply_rops_app : forall l1 l2 M,
  apply_rops (l1 ++ l2) M = apply_rops l2 (apply_rops l1 M).
Proof. intros. unfold apply_rops. apply fold_left_app. Qed.

Lemma rops_invariant : forall p w os (M0 E0 V0 X : mat),
  Forall (rop_ok p) os ->
  meq p w M0 (mmul p E0 X) ->
  meq p p (mmul p E0 V0) Iden -> meq p p (mmul p V0 E0) Iden ->
  meq p w (apply_rops os M0) (mmul p (apply_rops os E0) X)
  /\ meq p p (mmul p (apply_rops os E0) (undo_mat p os V0)) Iden
  /\ meq p p (mmul p (undo_mat p os V0) (apply_rops os E0)) Iden.
Proof.
  intros p w os. induction os as [|o os IH]; intros M0 E0 V0 X Hall HM HEV HVE.
  - simpl. auto.
  - inversion Hall as [|o' os' Hok Hrest]; subst.
    apply (IH (apply_rop o M0) (apply_rop o E0) (mmul p V0 (Uinv o)) X Hrest).
    + rewrite (apply_left p w o M0 Hok).
      rewrite (apply_left p p o E0 Hok).
      rewrite (mmul_compat p p w (Umat o) (Umat o) M0 (mmul p E0 X) (reflexivity _) HM).
      symmetry. apply mmul_assoc.
    + rewrite (apply_left p p o E0 Hok).
      transitivity (mmul p (Umat o) (mmul p E0 (mmul p V0 (Uinv o)))).
      { apply mmul_assoc. }
      transitivity (mmul p (Umat o) (mmul p (mmul p E0 V0) (Uinv o))).
      { apply mmul_compat; [reflexivity|]. symmetry. apply mmul_assoc. }
      transitivity (mmul p (Umat o) (mmul p Iden (Uinv o))).
      { apply mmul_compat; [reflexivity|]. apply mmul_compat; [exact HEV|reflexivity]. }
      transitivity (mmul p (Umat o) (Uinv o)).
      { apply mmul_compat; [reflexivity|]. apply mmul_I_l. }
      apply U_Uinv. exact Hok.
    + rewrite (apply_left p p o E0 Hok).
      transitivity (mmul p V0 (mmul p (Uinv o) (mmul p (Umat o) E0))).
      { apply mmul_assoc. }
      transitivity (mmul p V0 (mmul p (mmul p (Uinv o) (Umat o)) E0)).
      { apply mmul_compat; [reflexivity|]. symmetry. apply mmul_assoc. }
      transitivity (mmul p V0 (mmul p Iden E0)).
      { apply mmul_compat; [reflexivity|]. apply mmul_compat; [apply Uinv_U; exact Hok|reflexivity]. }
      transitivity (mmul p V0 E0).
      { apply mmul_compat; [reflexivity|]. apply mmul_I_l. }
      exact HVE.
Qed.

(* Augmented matrix [A | t] of shape (p, n+1). *)
Definition aug (n : nat) (A : mat) (t : vec) : mat :=
  fun a b => if Nat.ltb b n then A a b else t a.

(* Transformed system equivalence: A*x = t iff Abar*x = tbar. *)
Lemma sys_equiv : forall p n (A : mat) (t : vec) (M E V : mat) (x : vec),
  meq p (S n) M (mmul p E (aug n A t)) -> meq p p (mmul p V E) Iden ->
  (veq p (mv n A x) t <-> veq p (mv n M x) (fun i => M i n)).
Proof.
  intros p n A t M E V x HM HVE.
  set (r := fun l => mv n A x l - t l).
  assert (Key : veq p (fun i => mv n M x i - M i n) (mv p E r)).
  { intros i Hi. unfold mv, r.
    rewrite (sum_ext n (fun j => M i j * x j)
               (fun j => sum p (fun l => E i l * A l j) * x j)).
    2:{ intros j Hj. rewrite (HM i j Hi ltac:(lia)). unfold mmul, aug.
        apply Qmult_comp; [|reflexivity]. apply sum_ext. intros l _.
        rewrite (proj2 (Nat.ltb_lt j n) Hj). reflexivity. }
    rewrite (HM i n Hi ltac:(lia)). unfold mmul, aug. rewrite Nat.ltb_irrefl.
    rewrite (sum_ext p (fun l => E i l * (sum n (fun j => A l j * x j) - t l))
               (fun l => sum n (fun j => E i l * A l j * x j) - E i l * t l)).
    2:{ intros l _.
        rewrite (sum_ext n (fun j => E i l * A l j * x j) (fun j => E i l * (A l j * x j)))
          by (intros; ring).
        rewrite sum_scal_l. ring. }
    rewrite sum_minus. rewrite sum_swap.
    apply Qplus_comp; [|reflexivity].
    apply sum_ext. intros j _. rewrite <- sum_scal_r. reflexivity. }
  split.
  - intros Hs i Hi. specialize (Key i Hi).
    assert (Hr : veq p r vzero) by (intros l Hl; unfold r, vzero; rewrite (Hs l Hl); ring).
    rewrite (mv_compat p p E E r vzero (reflexivity _) Hr i Hi) in Key.
    rewrite (mv_vzero p p E i Hi) in Key. unfold vzero in Key.
    setoid_replace (mv n M x i) with ((mv n M x i - M i n) + M i n) by ring.
    rewrite Key. ring.
  - intros Hs.
    assert (Hr' : veq p (mv p E r) vzero).
    { intros i Hi. rewrite <- (Key i Hi). unfold vzero. rewrite (Hs i Hi). ring. }
    assert (Hr : veq p r vzero).
    { intros l Hl. rewrite <- (mv_I p r l Hl).
      rewrite <- (mv_compat p p (mmul p V E) Iden r r HVE (reflexivity _) l Hl).
      rewrite (mv_mmul p p p V E r l Hl).
      rewrite (mv_compat p p V V _ _ (reflexivity _) Hr' l Hl).
      apply (mv_vzero p p V l Hl). }
    intros l Hl. specialize (Hr l Hl). unfold r, vzero in Hr.
    setoid_replace (mv n A x l) with ((mv n A x l - t l) + t l) by ring.
    rewrite Hr. ring.
Qed.

(* ------------------------------------------------------------------ *)
(* D66.2: deterministic elimination with shadow E                      *)
(* ------------------------------------------------------------------ *)

(* State: M, shadow E, pivot count k, pivot columns, and the proof-only
   log of the elementary operations actually applied. *)
Record est := mkEst { eM : mat; eE : mat; ek : nat; epiv : list nat; elog : list rop }.

(* Search rows k..p-1 in ascending order for the first M[i,c] != 0. *)
Definition find_pivot (p k c : nat) (M : mat) : option nat :=
  find (fun i => nzb (M i c)) (seq k (p - k)).

Definition cst : Type := (mat * mat * list rop)%type.

(* One clearing step for row j: if j != k and M[j,c] != 0, row j -= a*row k
   in both M and E, with a = M[j,c] read before the update. *)
Definition clear_step (k c : nat) (st : cst) (j : nat) : cst :=
  match st with
  | (M, E, lg) =>
      if (negb (Nat.eqb j k) && nzb (M j c))%bool
      then (apply_rop (RSub j k (M j c)) M, apply_rop (RSub j k (M j c)) E,
            lg ++ [RSub j k (M j c)])
      else (M, E, lg)
  end.

(* The column-c transition. *)
Definition col_step (p c : nat) (st : est) : est :=
  match find_pivot p (ek st) c (eM st) with
  | None => st
  | Some i =>
      let k := ek st in
      let M1 := apply_rop (RSwap i k) (eM st) in
      let E1 := apply_rop (RSwap i k) (eE st) in
      let v := M1 k c in
      let M2 := apply_rop (RDiv k v) M1 in
      let E2 := apply_rop (RDiv k v) E1 in
      match fold_left (clear_step k c) (seq 0 p) (M2, E2, elog st ++ [RSwap i k; RDiv k v]) with
      | (M3, E3, lg3) => mkEst M3 E3 (S k) (epiv st ++ [c]) lg3
      end
  end.

(* eliminate(fuel,c,k,M,E,pivots); decreasing measure: fuel. *)
Fixpoint eliminate (p fuel c : nat) (st : est) : est :=
  match fuel with
  | O => st
  | S f => eliminate p f (S c) (col_step p c st)
  end.

Definition init (n : nat) (A : mat) (t : vec) : est := mkEst (aug n A t) Iden 0 [] [].

(* initial call: eliminate(n,0,0,[A|t],I_p,[]) *)
Definition run_elim (p n : nat) (A : mat) (t : vec) : est := eliminate p n 0 (init n A t).

Definition zero_rowb (n : nat) (M : mat) (i : nat) : bool :=
  forallb (fun b => Qeq_bool (M i b) 0) (seq 0 n).
Definition bad_row (n : nat) (M : mat) (i : nat) : bool :=
  (zero_rowb n M i && nzb (M i n))%bool.

(* x[pivot_columns[j]] := tbar[j], recursing on the pivot list. *)
Fixpoint assign (pl : list nat) (j : nat) (tb : vec) (x : vec) : vec :=
  match pl with
  | [] => x
  | c :: pl' => assign pl' (S j) tb (fun b => if Nat.eqb b c then tb j else x b)
  end.

Inductive result : Type := Solved (x : vec) | Refused (u : vec).

Definition solve (p n : nat) (A : mat) (t : vec) : result :=
  let st := run_elim p n A t in
  match find (bad_row n (eM st)) (seq 0 p) with
  | Some i => Refused (eE st i)
  | None => Solved (assign (epiv st) 0 (fun j => eM st j n) vzero)
  end.

(* ------------------------------------------------------------------ *)
(* Clearing pass: closed form                                          *)
(* ------------------------------------------------------------------ *)

Lemma clear_fold : forall k c l M E lg, NoDup l ->
  let r := fold_left (clear_step k c) l (M, E, lg) in
  (forall a b, fst (fst r) a b ==
     if in_dec Nat.eq_dec a l
     then (if Nat.eq_dec a k then M a b else M a b - M a c * M k b) else M a b)
  /\ (forall a b, snd (fst r) a b ==
     if in_dec Nat.eq_dec a l
     then (if Nat.eq_dec a k then E a b else E a b - M a c * E k b) else E a b)
  /\ (exists ops, snd r = lg ++ ops /\ fst (fst r) = apply_rops ops M
       /\ snd (fst r) = apply_rops ops E
       /\ Forall (fun o => exists j f, o = RSub j k f /\ In j l /\ j <> k) ops
       /\ (length ops + (if in_dec Nat.eq_dec k l then 1 else 0) <= length l)%nat).
Proof.
  intros k c l. induction l as [|x l IH]; intros M E lg Hnd; cbv zeta.
  - simpl. split; [intros; reflexivity|]. split; [intros; reflexivity|].
    exists []. rewrite app_nil_r. repeat split; auto.
  - inversion Hnd as [|x' l' Hx Hnd']; subst.
    change (fold_left (clear_step k c) (x :: l) (M, E, lg))
      with (fold_left (clear_step k c) l (clear_step k c (M, E, lg) x)).
    destruct ((negb (Nat.eqb x k) && nzb (M x c))%bool) eqn:Hc.
    + assert (Hst : clear_step k c (M, E, lg) x =
              (apply_rop (RSub x k (M x c)) M, apply_rop (RSub x k (M x c)) E,
               lg ++ [RSub x k (M x c)])) by (unfold clear_step; rewrite Hc; reflexivity).
      rewrite Hst.
      apply andb_true_iff in Hc. destruct Hc as [Hxk Hmx].
      apply negb_true_iff, Nat.eqb_neq in Hxk. apply nzb_true in Hmx.
      destruct (IH (apply_rop (RSub x k (M x c)) M) (apply_rop (RSub x k (M x c)) E)
                   (lg ++ [RSub x k (M x c)]) Hnd') as [HM [HE [ops [Hl [HMo [HEo [Hf Hlen]]]]]]].
      simpl in HM, HE. split; [|split].
      * intros a b. rewrite HM. unfold sub_row.
        destruct (in_dec Nat.eq_dec a l) as [Hin|Hnin].
        -- assert (Hax : a <> x) by (intro; subst; contradiction).
           destruct (in_dec Nat.eq_dec a (x :: l)) as [_|Hn]; [|exfalso; apply Hn; right; exact Hin].
           rewrite (proj2 (Nat.eqb_neq a x) Hax).
           rewrite (proj2 (Nat.eqb_neq k x) (not_eq_sym Hxk)). reflexivity.
        -- destruct (Nat.eq_dec a x) as [->|Hax].
           ++ destruct (in_dec Nat.eq_dec x (x :: l)) as [_|Hn]; [|exfalso; apply Hn; left; reflexivity].
              destruct (Nat.eq_dec x k); [contradiction|]. rewrite Nat.eqb_refl. reflexivity.
           ++ destruct (in_dec Nat.eq_dec a (x :: l)) as [Hn|_].
              ** exfalso. destruct Hn; [congruence|contradiction].
              ** rewrite (proj2 (Nat.eqb_neq a x) Hax). reflexivity.
      * intros a b. rewrite HE. unfold sub_row.
        destruct (in_dec Nat.eq_dec a l) as [Hin|Hnin].
        -- assert (Hax : a <> x) by (intro; subst; contradiction).
           destruct (in_dec Nat.eq_dec a (x :: l)) as [_|Hn]; [|exfalso; apply Hn; right; exact Hin].
           rewrite (proj2 (Nat.eqb_neq a x) Hax).
           rewrite (proj2 (Nat.eqb_neq k x) (not_eq_sym Hxk)). reflexivity.
        -- destruct (Nat.eq_dec a x) as [->|Hax].
           ++ destruct (in_dec Nat.eq_dec x (x :: l)) as [_|Hn]; [|exfalso; apply Hn; left; reflexivity].
              destruct (Nat.eq_dec x k); [contradiction|]. rewrite Nat.eqb_refl. reflexivity.
           ++ destruct (in_dec Nat.eq_dec a (x :: l)) as [Hn|_].
              ** exfalso. destruct Hn; [congruence|contradiction].
              ** rewrite (proj2 (Nat.eqb_neq a x) Hax). reflexivity.
      * exists (RSub x k (M x c) :: ops). split; [rewrite Hl, <- app_assoc; reflexivity|].
        split; [exact HMo|]. split; [exact HEo|]. split.
        -- constructor.
           ++ exists x, (M x c). split; [reflexivity|]. split; [left; reflexivity|exact Hxk].
           ++ eapply Forall_impl; [|exact Hf]. intros o [j [f [Ho [Hj Hjk]]]].
              exists j, f. split; [exact Ho|]. split; [right; exact Hj|exact Hjk].
        -- simpl length. destruct (in_dec Nat.eq_dec k l), (in_dec Nat.eq_dec k (x :: l)).
           ++ lia.
           ++ exfalso. apply n. right. assumption.
           ++ destruct i; [congruence|contradiction].
           ++ lia.
    + assert (Hst : clear_step k c (M, E, lg) x = (M, E, lg))
        by (unfold clear_step; rewrite Hc; reflexivity).
      rewrite Hst.
      destruct (IH M E lg Hnd') as [HM [HE [ops [Hl [HMo [HEo [Hf Hlen]]]]]]].
      assert (Hz : x <> k -> M x c == 0).
      { intros Hxk. apply andb_false_iff in Hc. destruct Hc as [Hc|Hc].
        - apply negb_false_iff, Nat.eqb_eq in Hc. contradiction.
        - apply nzb_false. exact Hc. }
      split; [|split].
      * intros a b. rewrite HM.
        destruct (in_dec Nat.eq_dec a l) as [Hin|Hnin].
        -- destruct (in_dec Nat.eq_dec a (x :: l)) as [_|Hn]; [reflexivity|].
           exfalso. apply Hn. right. exact Hin.
        -- destruct (Nat.eq_dec a x) as [->|Hax].
           ++ destruct (in_dec Nat.eq_dec x (x :: l)) as [_|Hn]; [|exfalso; apply Hn; left; reflexivity].
              destruct (Nat.eq_dec x k) as [_|Hxk]; [reflexivity|]. rewrite (Hz Hxk). ring.
           ++ destruct (in_dec Nat.eq_dec a (x :: l)) as [Hn|_]; [|reflexivity].
              exfalso. destruct Hn; [congruence|contradiction].
      * intros a b. rewrite HE.
        destruct (in_dec Nat.eq_dec a l) as [Hin|Hnin].
        -- destruct (in_dec Nat.eq_dec a (x :: l)) as [_|Hn]; [reflexivity|].
           exfalso. apply Hn. right. exact Hin.
        -- destruct (Nat.eq_dec a x) as [->|Hax].
           ++ destruct (in_dec Nat.eq_dec x (x :: l)) as [_|Hn]; [|exfalso; apply Hn; left; reflexivity].
              destruct (Nat.eq_dec x k) as [_|Hxk]; [reflexivity|]. rewrite (Hz Hxk). ring.
           ++ destruct (in_dec Nat.eq_dec a (x :: l)) as [Hn|_]; [|reflexivity].
              exfalso. destruct Hn; [congruence|contradiction].
      * exists ops. split; [exact Hl|]. split; [exact HMo|]. split; [exact HEo|]. split.
        -- eapply Forall_impl; [|exact Hf]. intros o [j [f [Ho [Hj Hjk]]]].
           exists j, f. split; [exact Ho|]. split; [right; exact Hj|exact Hjk].
        -- simpl length. destruct (in_dec Nat.eq_dec k l), (in_dec Nat.eq_dec k (x :: l)).
           ++ lia.
           ++ exfalso. apply n. right. assumption.
           ++ destruct i; [|contradiction]. subst. lia.
           ++ lia.
Qed.

(* ------------------------------------------------------------------ *)
(* Column-step invariants (C6.6a log, C6.6b pivots and counts)         *)
(* ------------------------------------------------------------------ *)

Definition piv_inv (p j : nat) (st : est) : Prop :=
  (ek st <= j)%nat /\ (ek st <= p)%nat /\ length (epiv st) = ek st /\
  incr (epiv st) /\ below j (epiv st) /\
  (forall i h, (i < p)%nat -> (h < ek st)%nat ->
     eM st i (nth h (epiv st) 0%nat) == if Nat.eqb i h then 1 else 0) /\
  (forall i c, (ek st <= i < p)%nat -> (c < j)%nat -> eM st i c == 0).

Definition log_inv (p : nat) (X : mat) (st : est) : Prop :=
  eM st = apply_rops (elog st) X /\ eE st = apply_rops (elog st) Iden /\
  Forall (rop_ok p) (elog st).

Definition is_swap (o : rop) : bool := match o with RSwap _ _ => true | _ => false end.
Definition is_div (o : rop) : bool := match o with RDiv _ _ => true | _ => false end.
Definition is_sub (o : rop) : bool := match o with RSub _ _ _ => true | _ => false end.
Definition count (f : rop -> bool) (l : list rop) : nat := length (filter f l).

Definition cnt_inv (p : nat) (st : est) : Prop :=
  count is_swap (elog st) = ek st /\ count is_div (elog st) = ek st /\
  (count is_sub (elog st) <= ek st * (p - 1))%nat.

Lemma subs_only : forall k l ops,
  Forall (fun o => exists j f, o = RSub j k f /\ In j l /\ j <> k) ops ->
  count is_swap ops = 0%nat /\ count is_div ops = 0%nat /\ count is_sub ops = length ops.
Proof.
  intros k l ops H. induction H as [|o ops [j [f [-> _]]] _ IH]; [repeat split|].
  unfold count in *. simpl. destruct IH as [A [B C]]. repeat split; auto.
Qed.

Lemma count_app : forall f l1 l2, count f (l1 ++ l2) = (count f l1 + count f l2)%nat.
Proof. intros. unfold count. rewrite filter_app, length_app. reflexivity. Qed.

Lemma col_step_inv : forall p c X st,
  piv_inv p c st -> log_inv p X st -> cnt_inv p st ->
  piv_inv p (S c) (col_step p c st) /\ log_inv p X (col_step p c st)
  /\ cnt_inv p (col_step p c st).
Proof.
  intros p c X st [Hkj [Hkp [Hlen [Hinc [Hbel [Hunit Hzero]]]]]] [HMl [HEl Hok]] [Csw [Cdv Csb]].
  unfold col_step.
  destruct (find_pivot p (ek st) c (eM st)) as [i|] eqn:Hf.
  2:{ unfold find_pivot in Hf. pose proof (find_none _ _ Hf) as Hn.
      split; [|split; [split; [exact HMl|split; assumption]|repeat split; assumption]].
      repeat split; try assumption; try lia.
      - apply (below_mono _ c); [exact Hbel|lia].
      - intros a q Ha Hq. destruct (Nat.eq_dec q c) as [->|Hqc].
        + apply nzb_false. apply Hn. apply in_seq. lia.
        + apply Hzero; lia. }
  unfold find_pivot in Hf. apply find_some in Hf. destruct Hf as [Hi Hmi].
  apply in_seq in Hi. apply nzb_true in Hmi.
  cbv zeta.
  set (k := ek st) in *. set (M := eM st) in *.
  set (M1 := apply_rop (RSwap i k) M).
  set (E1 := apply_rop (RSwap i k) (eE st)).
  set (v := M1 k c).
  set (M2 := apply_rop (RDiv k v) M1).
  set (E2 := apply_rop (RDiv k v) E1).
  pose proof (clear_fold k c (seq 0 p) M2 E2 (elog st ++ [RSwap i k; RDiv k v]) (seq_NoDup p 0))
    as CF.
  cbv zeta in CF.
  destruct (fold_left (clear_step k c) (seq 0 p) (M2, E2, elog st ++ [RSwap i k; RDiv k v]))
    as [[M3 E3] lg3].
  simpl in CF. destruct CF as [HM3 [HE3 [ops [Hlg [HMo [HEo [Hops Hlo]]]]]]].
  assert (F1 : forall b, M1 k b = M i b).
  { intros b. unfold M1. simpl. unfold swap_rows.
    destruct (Nat.eqb_spec k i) as [->|Hne]; [reflexivity|rewrite Nat.eqb_refl; reflexivity]. }
  assert (F2 : forall b, M1 i b = M k b).
  { intros b. unfold M1. simpl. unfold swap_rows. rewrite Nat.eqb_refl. reflexivity. }
  assert (F3 : forall a b, a <> i -> a <> k -> M1 a b = M a b).
  { intros a b Hai Hak. unfold M1. simpl. unfold swap_rows.
    rewrite (proj2 (Nat.eqb_neq a i) Hai), (proj2 (Nat.eqb_neq a k) Hak). reflexivity. }
  assert (Hv0 : ~ v == 0) by (unfold v; rewrite F1; exact Hmi).
  assert (F4 : forall b, M2 k b = M1 k b / v).
  { intros b. unfold M2. simpl. unfold div_row. rewrite Nat.eqb_refl. reflexivity. }
  assert (F5 : forall a b, a <> k -> M2 a b = M1 a b).
  { intros a b Hak. unfold M2. simpl. unfold div_row.
    rewrite (proj2 (Nat.eqb_neq a k) Hak). reflexivity. }
  assert (M2kc : M2 k c == 1) by (rewrite F4; unfold v; field; exact Hv0).
  assert (HM3' : forall a b, (a < p)%nat ->
            M3 a b == if Nat.eq_dec a k then M2 a b else M2 a b - M2 a c * M2 k b).
  { intros a b Ha. rewrite HM3.
    destruct (in_dec Nat.eq_dec a (seq 0 p)) as [_|Hn]; [reflexivity|].
    exfalso. apply Hn, in_seq. lia. }
  assert (Hkin : In k (seq 0 p)) by (apply in_seq; lia).
  destruct (subs_only k (seq 0 p) ops Hops) as [Osw [Odv Osb]].
  unfold piv_inv, log_inv, cnt_inv. simpl. split; [|split].
  - (* pivot invariant *)
    split; [lia|]. split; [lia|]. split; [rewrite length_app, Hlen; simpl; lia|].
    split; [apply incr_snoc; assumption|].
    split; [apply below_snoc; [apply (below_mono _ c); [exact Hbel|lia]|lia]|].
    split.
    + intros a h Ha Hh. rewrite (HM3' a _ Ha).
      destruct (Nat.eq_dec h k) as [->|Hhk].
      * rewrite app_nth2 by lia. rewrite Hlen, Nat.sub_diag. simpl nth.
        destruct (Nat.eq_dec a k) as [->|Hak].
        -- rewrite Nat.eqb_refl. exact M2kc.
        -- rewrite (proj2 (Nat.eqb_neq a k) Hak). rewrite M2kc. ring.
      * rewrite app_nth1 by lia.
        assert (M2kq : M2 k (nth h (epiv st) 0%nat) == 0).
        { rewrite F4, F1. rewrite (Hunit i h ltac:(lia) ltac:(lia)).
          rewrite (proj2 (Nat.eqb_neq i h) ltac:(lia)). unfold Qdiv. ring. }
        destruct (Nat.eq_dec a k) as [->|Hak].
        -- rewrite M2kq. rewrite (proj2 (Nat.eqb_neq k h) ltac:(lia)). reflexivity.
        -- rewrite M2kq, (F5 _ _ Hak).
           destruct (Nat.eq_dec a i) as [->|Hai].
           ++ rewrite F2, (Hunit k h ltac:(lia) ltac:(lia)).
              rewrite (proj2 (Nat.eqb_neq k h) ltac:(lia)), (proj2 (Nat.eqb_neq i h) ltac:(lia)).
              ring.
           ++ rewrite (F3 _ _ Hai Hak). rewrite (Hunit a h Ha ltac:(lia)). ring.
    + intros a q Ha Hq. rewrite (HM3' a q ltac:(lia)).
      destruct (Nat.eq_dec a k) as [->|Hak]; [lia|].
      destruct (Nat.eq_dec q c) as [->|Hqc].
      * rewrite M2kc. ring.
      * assert (M2kq : M2 k q == 0).
        { rewrite F4, F1, (Hzero i q ltac:(lia) ltac:(lia)). unfold Qdiv. ring. }
        rewrite M2kq, (F5 a q Hak).
        destruct (Nat.eq_dec a i) as [->|Hai].
        -- rewrite F2, (Hzero k q ltac:(lia) ltac:(lia)). ring.
        -- rewrite (F3 a q Hai Hak), (Hzero a q ltac:(lia) ltac:(lia)). ring.
  - (* log invariant *)
    split; [|split].
    + rewrite HMo, Hlg, !apply_rops_app. rewrite <- HMl. reflexivity.
    + rewrite HEo, Hlg, !apply_rops_app. rewrite <- HEl. reflexivity.
    + rewrite Hlg. apply Forall_app. split; [apply Forall_app; split; [exact Hok|]|].
      * constructor; [simpl; lia|]. constructor; [simpl; split; [lia|exact Hv0]|constructor].
      * eapply Forall_impl; [|exact Hops]. intros o [j [f [-> [Hj Hjk]]]].
        apply in_seq in Hj. simpl. lia.
  - (* operation counts *)
    rewrite Hlg, !count_app. rewrite Osw, Odv, Osb. unfold count at 2 4 6. simpl.
    destruct (in_dec Nat.eq_dec k (seq 0 p)) as [_|Hn]; [|contradiction].
    rewrite length_seq in Hlo.
    split; [lia|]. split; [lia|]. nia.
Qed.

Lemma elim_inv : forall p X fuel c st,
  piv_inv p c st -> log_inv p X st -> cnt_inv p st ->
  piv_inv p (c + fuel) (eliminate p fuel c st) /\ log_inv p X (eliminate p fuel c st)
  /\ cnt_inv p (eliminate p fuel c st).
Proof.
  intros p X fuel. induction fuel as [|f IH]; intros c st H1 H2 H3; simpl.
  - rewrite Nat.add_0_r. auto.
  - destruct (col_step_inv p c X st H1 H2 H3) as [G1 [G2 G3]].
    replace (c + S f)%nat with (S c + f)%nat by lia. apply IH; assumption.
Qed.

Lemma init_inv : forall p n A t,
  piv_inv p 0 (init n A t) /\ log_inv p (aug n A t) (init n A t) /\ cnt_inv p (init n A t).
Proof.
  intros p n A t. unfold init, piv_inv, log_inv, cnt_inv. simpl.
  repeat split; try lia; try constructor; try (intros; simpl in *; lia);
    unfold incr, below; intros; simpl in *; lia.
Qed.

Lemma run_inv : forall p n A t,
  piv_inv p n (run_elim p n A t) /\ log_inv p (aug n A t) (run_elim p n A t)
  /\ cnt_inv p (run_elim p n A t).
Proof.
  intros p n A t. destruct (init_inv p n A t) as [H1 [H2 H3]].
  exact (elim_inv p (aug n A t) n 0 (init n A t) H1 H2 H3).
Qed.

(* ------------------------------------------------------------------ *)
(* RMA-C6.6a: elementary row-operation invariant                       *)
(* ------------------------------------------------------------------ *)

Theorem rma_c6_6a_elementary : forall p w o (M : mat), rop_ok p o ->
  meq p w (apply_rop o M) (mmul p (Umat o) M)
  /\ meq p p (mmul p (Umat o) (Uinv o)) Iden /\ meq p p (mmul p (Uinv o) (Umat o)) Iden.
Proof.
  intros p w o M Hok. split; [apply apply_left; exact Hok|].
  split; [apply U_Uinv|apply Uinv_U]; exact Hok.
Qed.

Lemma prefix_props : forall p n (A : mat) (t : vec) os,
  Forall (rop_ok p) os ->
  meq p (S n) (apply_rops os (aug n A t)) (mmul p (apply_rops os Iden) (aug n A t))
  /\ meq p p (mmul p (apply_rops os Iden) (undo_mat p os Iden)) Iden
  /\ meq p p (mmul p (undo_mat p os Iden) (apply_rops os Iden)) Iden.
Proof.
  intros p n A t os Hok. apply rops_invariant; [exact Hok| |apply mmul_I_l|apply mmul_I_l].
  symmetry. apply mmul_I_l.
Qed.

(* Every prefix of the operations actually applied by D66.2 (and the
   final state itself) satisfies M = E*[A|t], E*V = V*E = I_p with V the
   reverse-order undo, and the transformed system is equivalent. *)
Theorem rma_c6_6a_row_invariant : forall p n (A : mat) (t : vec) q,
  let st := run_elim p n A t in
  let os := firstn q (elog st) in
  let M := apply_rops os (aug n A t) in
  let E := apply_rops os Iden in
  let V := undo_mat p os Iden in
  eM st = apply_rops (elog st) (aug n A t) /\ eE st = apply_rops (elog st) Iden
  /\ Forall (rop_ok p) os
  /\ meq p (S n) M (mmul p E (aug n A t))
  /\ meq p p (mmul p E V) Iden /\ meq p p (mmul p V E) Iden
  /\ (forall x, veq p (mv n A x) t <-> veq p (mv n M x) (fun i => M i n)).
Proof.
  intros p n A t q st os M E V.
  destruct (run_inv p n A t) as [_ [[HM [HE Hok]] _]]. fold st in HM, HE, Hok.
  assert (Hos : Forall (rop_ok p) os).
  { unfold os. rewrite <- (firstn_skipn q (elog st)) in Hok.
    apply Forall_app in Hok. exact (proj1 Hok). }
  destruct (prefix_props p n A t os Hos) as [H1 [H2 H3]].
  split; [exact HM|]. split; [exact HE|]. split; [exact Hos|].
  split; [exact H1|]. split; [exact H2|]. split; [exact H3|].
  intros x. exact (sys_equiv p n A t M E V x H1 H3).
Qed.

Lemma final_props : forall p n (A : mat) (t : vec),
  let st := run_elim p n A t in
  meq p (S n) (eM st) (mmul p (eE st) (aug n A t))
  /\ exists V, meq p p (mmul p V (eE st)) Iden /\ meq p p (mmul p (eE st) V) Iden.
Proof.
  intros p n A t st.
  destruct (run_inv p n A t) as [_ [[HM [HE Hok]] _]]. fold st in HM, HE, Hok.
  destruct (prefix_props p n A t (elog st) Hok) as [H1 [H2 H3]].
  rewrite HM, HE. split; [exact H1|].
  exists (undo_mat p (elog st) Iden). split; assumption.
Qed.

(* ------------------------------------------------------------------ *)
(* RMA-C6.6b: pivot invariant, finite termination, operation counts    *)
(* ------------------------------------------------------------------ *)

Lemma eliminate_fold : forall p fuel c st,
  eliminate p fuel c st = fold_left (fun s c' => col_step p c' s) (seq c fuel) st.
Proof.
  intros p fuel. induction fuel as [|f IH]; intros c st; [reflexivity|].
  simpl. apply IH.
Qed.

Theorem rma_c6_6b_pivot_bound : forall p n (A : mat) (t : vec),
  let st := run_elim p n A t in
  let k := ek st in
  (* exactly n outer iterations, over columns 0..n-1 in order *)
  st = fold_left (fun s c => col_step p c s) (seq 0 n) (init n A t)
  /\ (k <= Nat.min n p)%nat /\ length (epiv st) = k
  /\ incr (epiv st) /\ below n (epiv st)
  /\ (forall i h, (i < p)%nat -> (h < k)%nat ->
        eM st i (nth h (epiv st) 0%nat) == if Nat.eqb i h then 1 else 0)
  /\ (forall i c, (k <= i < p)%nat -> (c < n)%nat -> eM st i c == 0)
  (* operation counts: one swap and one division per pivot, at most p-1 additions *)
  /\ count is_swap (elog st) = k /\ count is_div (elog st) = k
  /\ (count is_sub (elog st) <= k * (p - 1))%nat
  /\ (k * (p - 1) <= Nat.min p n * Nat.max (p - 1) 0)%nat
  (* every division uses a nonzero pivot, every addition distinct rows *)
  /\ Forall (rop_ok p) (elog st).
Proof.
  intros p n A t st k.
  destruct (run_inv p n A t) as [[H1 [H2 [H3 [H4 [H5 [H6 H7]]]]]] [[_ [_ Hok]] [C1 [C2 C3]]]].
  split; [unfold st, run_elim; apply eliminate_fold|].
  split; [fold st in H1, H2; unfold k; lia|].
  repeat split; try assumption.
  rewrite Nat.max_l by lia. apply Nat.mul_le_mono_r. fold st in H1, H2. unfold k. lia.
Qed.

(* RMA-C6.6b, per-prefix form: the invariant after the first j columns, 0<=j<=n. *)
Theorem rma_c6_6b_column_invariant : forall p n (A : mat) (t : vec) j,
  (j <= n)%nat ->
  let st := eliminate p j 0 (init n A t) in
  let k := ek st in
  (k <= Nat.min j p)%nat /\ length (epiv st) = k
  /\ incr (epiv st) /\ below j (epiv st)
  /\ (forall i h, (i < p)%nat -> (h < k)%nat ->
        eM st i (nth h (epiv st) 0%nat) == if Nat.eqb i h then 1 else 0)
  /\ (forall i c, (k <= i < p)%nat -> (c < j)%nat -> eM st i c == 0).
Proof.
  intros p n A t j Hj st k.
  destruct (init_inv p n A t) as [H1 [H2 H3]].
  destruct (elim_inv p (aug n A t) j 0 (init n A t) H1 H2 H3) as [P _].
  rewrite Nat.add_0_l in P. fold st in P.
  destruct P as [G1 [G2 [G3 [G4 [G5 [G6 G7]]]]]]. unfold k.
  split; [lia|]. repeat split; try assumption.
Qed.

(* Scan costs: candidates examined by find and by forallb. *)
Fixpoint find_cost {X} (f : X -> bool) (g : X -> nat) (l : list X) : nat :=
  match l with
  | [] => 0
  | x :: l' => g x + (if f x then 0 else find_cost f g l')
  end.

Fixpoint fall_cost {X} (f : X -> bool) (l : list X) : nat :=
  match l with
  | [] => 0
  | x :: l' => if f x then S (fall_cost f l') else 1
  end.

Lemma find_cost_le : forall {X} (f : X -> bool) g K l,
  (forall x, (g x <= K)%nat) -> (find_cost f g l <= K * length l)%nat.
Proof.
  intros X f g K l Hg. induction l as [|x l IH]; simpl; [lia|].
  specialize (Hg x). destruct (f x); nia.
Qed.

Lemma fall_cost_le : forall {X} (f : X -> bool) l, (fall_cost f l <= length l)%nat.
Proof. intros X f l. induction l as [|x l IH]; simpl; [lia|]. destruct (f x); lia. Qed.

(* Pivot-search candidates examined in column c, and clearing indices. *)
Definition search_cost (p c : nat) (st : est) : nat :=
  find_cost (fun i => nzb (eM st i c)) (fun _ => 1%nat) (seq (ek st) (p - ek st)).
Definition clear_cost (p c : nat) (st : est) : nat :=
  match find_pivot p (ek st) c (eM st) with Some _ => p | None => 0%nat end.

Fixpoint total_cost (cost : nat -> nat -> est -> nat) (p fuel c : nat) (st : est) : nat :=
  match fuel with
  | O => 0
  | S f => (cost p c st + total_cost cost p f (S c) (col_step p c st))%nat
  end.

(* Entries examined by the final inconsistency scan. *)
Definition final_cost (p n : nat) (M : mat) : nat :=
  find_cost (bad_row n M)
    (fun i => (fall_cost (fun b => Qeq_bool (M i b) 0) (seq 0 n)
               + if zero_rowb n M i then 1 else 0)%nat) (seq 0 p).

Lemma col_step_k : forall p c st,
  ek (col_step p c st) = match find_pivot p (ek st) c (eM st) with
                         | Some _ => S (ek st) | None => ek st end.
Proof.
  intros p c st. unfold col_step.
  destruct (find_pivot p (ek st) c (eM st)); [|reflexivity].
  cbv zeta. destruct (fold_left _ _ _) as [[? ?] ?]. reflexivity.
Qed.

Lemma total_clear : forall p fuel c st,
  (total_cost clear_cost p fuel c st + p * ek st = p * ek (eliminate p fuel c st))%nat.
Proof.
  intros p fuel. induction fuel as [|f IH]; intros c st; simpl; [lia|].
  rewrite <- (IH (S c) (col_step p c st)). rewrite col_step_k. unfold clear_cost.
  destruct (find_pivot p (ek st) c (eM st)); nia.
Qed.

Lemma total_search : forall p fuel c st,
  (total_cost search_cost p fuel c st <= fuel * p)%nat.
Proof.
  intros p fuel. induction fuel as [|f IH]; intros c st; simpl; [lia|].
  specialize (IH (S c) (col_step p c st)).
  assert (H : (search_cost p c st <= p)%nat).
  { unfold search_cost. pose proof (find_cost_le (fun i => nzb (eM st i c)) (fun _ => 1%nat) 1
      (seq (ek st) (p - ek st)) ltac:(intros; cbv beta; lia)) as Hc. rewrite length_seq in Hc. lia. }
  lia.
Qed.

Theorem rma_c6_6b_scan_bounds : forall p n (A : mat) (t : vec),
  let st := run_elim p n A t in
  (total_cost search_cost p n 0 (init n A t) <= n * p)%nat
  /\ total_cost clear_cost p n 0 (init n A t) = (p * ek st)%nat
  /\ (p * ek st <= p * Nat.min p n)%nat
  /\ (final_cost p n (eM st) <= p * (n + 1))%nat.
Proof.
  intros p n A t st.
  destruct (run_inv p n A t) as [[H1 [H2 _]] _]. fold st in H1, H2.
  split; [apply total_search|].
  split; [pose proof (total_clear p n 0 (init n A t)) as Hc; simpl in Hc; unfold st, run_elim; lia|].
  split; [apply Nat.mul_le_mono_l; lia|].
  unfold final_cost. rewrite <- (length_seq p 0) at 2. rewrite Nat.mul_comm.
  apply find_cost_le. intros i.
  pose proof (fall_cost_le (fun b => Qeq_bool (eM st i b) 0) (seq 0 n)) as Hf.
  rewrite length_seq in Hf. destruct (zero_rowb n (eM st) i); lia.
Qed.

(* ------------------------------------------------------------------ *)
(* RMA-C6.6c: successful elimination is sound and complete             *)
(* ------------------------------------------------------------------ *)

Lemma assign_notin : forall pl j tb x b, ~ In b pl -> assign pl j tb x b = x b.
Proof.
  induction pl as [|c pl IH]; intros j tb x b Hn; simpl; [reflexivity|].
  rewrite IH by (intro; apply Hn; right; assumption).
  destruct (Nat.eqb_spec b c); [exfalso; apply Hn; left; auto|reflexivity].
Qed.

Lemma assign_nth : forall pl j tb x h, NoDup pl -> (h < length pl)%nat ->
  assign pl j tb x (nth h pl 0%nat) = tb (j + h)%nat.
Proof.
  induction pl as [|c pl IH]; intros j tb x h Hnd Hh; simpl in Hh; [lia|].
  inversion Hnd as [|c' pl' Hc Hnd']; subst. destruct h as [|h]; simpl.
  - rewrite assign_notin by assumption. rewrite Nat.eqb_refl, Nat.add_0_r. reflexivity.
  - rewrite IH by (auto; lia). f_equal. lia.
Qed.

Lemma zero_rowb_true : forall n M i, zero_rowb n M i = true <-> (forall b, (b < n)%nat -> M i b == 0).
Proof.
  intros n M i. unfold zero_rowb. rewrite forallb_forall. split.
  - intros H b Hb. apply Qeq_bool_iff. apply H. apply in_seq. lia.
  - intros H b Hb. apply in_seq in Hb. apply Qeq_bool_iff. apply H. lia.
Qed.

Definition solution (p n : nat) (A : mat) (t : vec) : vec :=
  assign (epiv (run_elim p n A t)) 0 (fun j => eM (run_elim p n A t) j n) vzero.

(* When no inconsistent row exists, the prescribed x solves Abar*x = tbar. *)
Lemma solved_transformed : forall p n (A : mat) (t : vec),
  let st := run_elim p n A t in
  find (bad_row n (eM st)) (seq 0 p) = None ->
  veq p (mv n (eM st) (solution p n A t)) (fun i => eM st i n).
Proof.
  intros p n A t st Hnone.
  destruct (run_inv p n A t) as [[H1 [H2 [H3 [H4 [H5 [H6 H7]]]]]] _].
  fold st in H1, H2, H3, H4, H5, H6, H7. unfold solution. fold st.
  set (x := assign (epiv st) 0 (fun j => eM st j n) vzero).
  pose proof (find_none _ _ Hnone) as Hn.
  pose proof (incr_NoDup _ H4) as Hnd.
  intros i Hi. unfold mv.
  destruct (Nat.lt_ge_cases i (ek st)) as [Hik|Hik].
  - assert (Hpi : (nth i (epiv st) 0%nat < n)%nat) by (apply H5; lia).
    rewrite (sum_single n (nth i (epiv st) 0%nat) _ Hpi).
    + rewrite (H6 i i Hi Hik), Nat.eqb_refl. unfold x.
      rewrite assign_nth by (auto; lia). simpl. ring.
    + intros b Hb Hne. destruct (in_dec Nat.eq_dec b (epiv st)) as [Hin|Hnin].
      * apply (In_nth _ _ 0%nat) in Hin. destruct Hin as [h [Hh <-]].
        rewrite (H6 i h Hi ltac:(lia)).
        destruct (Nat.eqb_spec i h) as [->|]; [contradiction|]. ring.
      * unfold x. rewrite assign_notin by exact Hnin. unfold vzero. ring.
  - rewrite (sum_zero n _).
    + assert (Hb : bad_row n (eM st) i = false) by (apply Hn, in_seq; lia).
      unfold bad_row in Hb.
      rewrite (proj2 (zero_rowb_true n (eM st) i) (fun b Hb' => H7 i b ltac:(lia) Hb')) in Hb.
      simpl in Hb. apply nzb_false in Hb. rewrite Hb. reflexivity.
    + intros b Hb. rewrite (H7 i b ltac:(lia) Hb). ring.
Qed.

Theorem rma_c6_6c_solver_success : forall p n (A : mat) (t : vec),
  (forall x, solve p n A t = Solved x ->
     veq p (mv n A x) t
     /\ (forall b, (b < n)%nat -> ~ In b (epiv (run_elim p n A t)) -> x b == 0))
  /\ (forall x0, veq p (mv n A x0) t -> exists x, solve p n A t = Solved x).
Proof.
  intros p n A t.
  destruct (final_props p n A t) as [HM [V [HVE HEV]]].
  split.
  - intros x Hs. unfold solve in Hs. fold (run_elim p n A t) in Hs.
    destruct (find (bad_row n (eM (run_elim p n A t))) (seq 0 p)) eqn:Hf; [discriminate|].
    injection Hs as <-. split.
    + apply (proj2 (sys_equiv p n A t _ _ V _ HM HVE)).
      apply solved_transformed. exact Hf.
    + intros b Hb Hnin. rewrite assign_notin by exact Hnin. reflexivity.
  - intros x0 Hx0. unfold solve.
    destruct (find (bad_row n (eM (run_elim p n A t))) (seq 0 p)) as [i|] eqn:Hf;
      [|eexists; reflexivity].
    exfalso. apply find_some in Hf. destruct Hf as [Hi Hb].
    apply in_seq in Hi. unfold bad_row in Hb. apply andb_true_iff in Hb.
    destruct Hb as [Hz Hnz]. pose proof (proj1 (zero_rowb_true _ _ _) Hz) as Hzz; clear Hz; rename Hzz into Hz. apply nzb_true in Hnz.
    pose proof (proj1 (sys_equiv p n A t _ _ V x0 HM HVE) Hx0 i ltac:(lia)) as E.
    simpl in E. apply Hnz. rewrite <- E. unfold mv.
    apply sum_zero. intros b Hb. rewrite (Hz b Hb). ring.
Qed.

(* ------------------------------------------------------------------ *)
(* RMA-C6.6d: refusal is a constructive inconsistency certificate      *)
(* ------------------------------------------------------------------ *)

Theorem rma_c6_6d_refusal : forall p n (A : mat) (t : vec) (u : vec),
  solve p n A t = Refused u ->
  (forall b, (b < n)%nat -> sum p (fun i => u i * A i b) == 0)
  /\ ~ sum p (fun i => u i * t i) == 0
  /\ (forall x, ~ veq p (mv n A x) t).
Proof.
  intros p n A t u Hs.
  destruct (final_props p n A t) as [HM _].
  unfold solve in Hs. fold (run_elim p n A t) in Hs.
  set (st := run_elim p n A t) in *.
  destruct (find (bad_row n (eM st)) (seq 0 p)) as [i|] eqn:Hf; [|discriminate].
  injection Hs as <-.
  apply find_some in Hf. destruct Hf as [Hi Hb].
  apply in_seq in Hi. unfold bad_row in Hb. apply andb_true_iff in Hb.
  destruct Hb as [Hz Hnz]. pose proof (proj1 (zero_rowb_true _ _ _) Hz) as Hzz; clear Hz; rename Hzz into Hz. apply nzb_true in Hnz.
  assert (HuA : forall b, (b < n)%nat -> sum p (fun l => eE st i l * A l b) == 0).
  { intros b Hb. rewrite <- (Hz b Hb). rewrite (HM i b ltac:(lia) ltac:(lia)).
    unfold mmul, aug. apply sum_ext. intros l _.
    rewrite (proj2 (Nat.ltb_lt b n) Hb). reflexivity. }
  assert (Hut : sum p (fun l => eE st i l * t l) == eM st i n).
  { rewrite (HM i n ltac:(lia) ltac:(lia)). unfold mmul, aug.
    apply sum_ext. intros l _. rewrite Nat.ltb_irrefl. reflexivity. }
  split; [exact HuA|]. split; [rewrite Hut; exact Hnz|].
  intros x Hx. apply Hnz. rewrite <- Hut.
  rewrite (sum_ext p _ (fun l => eE st i l * mv n A x l))
    by (intros l Hl; rewrite (Hx l Hl); reflexivity).
  unfold mv.
  rewrite (sum_ext p _ (fun l => sum n (fun b => eE st i l * A l b * x b)))
    by (intros l _; rewrite <- sum_scal_l; apply sum_ext; intros; ring).
  rewrite sum_swap. apply sum_zero. intros b Hb.
  rewrite (sum_scal_r p (x b) (fun l => eE st i l * A l b)).
  rewrite (HuA b Hb). ring.
Qed.

Theorem rma_c6_6d_empty_rows : forall n (A : mat) (t : vec) (u : vec),
  solve 0 n A t <> Refused u.
Proof. intros n A t u. unfold solve. simpl. discriminate. Qed.

(* Total dichotomy: exactly one of a valid solution or a valid witness. *)
Theorem rma_c6_6d_dichotomy : forall p n (A : mat) (t : vec),
  ((exists x, solve p n A t = Solved x /\ veq p (mv n A x) t)
   \/ (exists u, solve p n A t = Refused u
        /\ (forall b, (b < n)%nat -> sum p (fun i => u i * A i b) == 0)
        /\ ~ sum p (fun i => u i * t i) == 0))
  /\ ~ ((exists x, veq p (mv n A x) t)
        /\ (exists u, solve p n A t = Refused u)).
Proof.
  intros p n A t. split.
  - destruct (solve p n A t) as [x|u] eqn:Hs.
    + left. exists x. split; [reflexivity|].
      exact (proj1 (proj1 (rma_c6_6c_solver_success p n A t) x Hs)).
    + right. exists u. split; [reflexivity|].
      destruct (rma_c6_6d_refusal p n A t u Hs) as [H1 [H2 _]]. auto.
  - intros [[x Hx] [u Hu]].
    exact (proj2 (proj2 (rma_c6_6d_refusal p n A t u Hu)) x Hx).
Qed.

(* ------------------------------------------------------------------ *)
(* RMA-C6.6e: greedy basis selection                                   *)
(* ------------------------------------------------------------------ *)

Definition selB (W : mat) (sel : list nat) : mat := fun a b => W (nth a sel 0%nat) b.
Definition selR (sel : list nat) : mat :=
  fun a b => if Nat.eqb b (nth a sel 0%nat) then 1 else 0.
Definition rowv (W : mat) (i : nat) : vec := fun b => W i b.

(* A logged solver call: its (p, n, A, t). *)
Record call := mkCall { cp : nat; cn : nat; cA : mat; ct : vec }.

(* Selection loop of basis_certificate / query_basis: solve B^T c = w_i^T
   with p = s, n = current number of selected rows. *)
Fixpoint greedy (s : nat) (W : mat) (rows : list nat) (sel : list nat) (lg : list call)
  : list nat * list call :=
  match rows with
  | [] => (sel, lg)
  | i :: rest =>
      match solve s (length sel) (tr (selB W sel)) (rowv W i) with
      | Refused _ => greedy s W rest (sel ++ [i])
                       (lg ++ [mkCall s (length sel) (tr (selB W sel)) (rowv W i)])
      | Solved _ => greedy s W rest sel
                       (lg ++ [mkCall s (length sel) (tr (selB W sel)) (rowv W i)])
      end
  end.

Definition select (m s : nat) (W : mat) : list nat := fst (greedy s W (seq 0 m) [] []).

(* Proof-only witnesses L_i and Jstar_i, built by the stated updates. *)
Fixpoint greedy_w (s : nat) (W : mat) (rows : list nat) (sel : list nat) (Lw Jw : mat)
  : list nat * mat * mat :=
  match rows with
  | [] => (sel, Lw, Jw)
  | i :: rest =>
      match solve s (length sel) (tr (selB W sel)) (rowv W i) with
      | Refused u =>
          let r := length sel in
          let v := fun b => u b / dot s u (rowv W i) in
          let Jw' := fun b h => if Nat.ltb h r
                                then Jw b h - v b * sum s (fun b' => W i b' * Jw b' h)
                                else if Nat.eqb h r then v b else 0 in
          let Lw' := fun a h => if Nat.eqb a i then (if Nat.eqb h r then 1 else 0) else Lw a h in
          greedy_w s W rest (sel ++ [i]) Lw' Jw'
      | Solved c =>
          let r := length sel in
          let Lw' := fun a h => if Nat.eqb a i then (if Nat.ltb h r then c h else 0) else Lw a h in
          greedy_w s W rest sel Lw' Jw
      end
  end.

Lemma greedy_w_sel : forall s W rows sel Lw Jw lg,
  fst (fst (greedy_w s W rows sel Lw Jw)) = fst (greedy s W rows sel lg).
Proof.
  intros s W rows. induction rows as [|i rows IH]; intros sel Lw Jw lg; simpl; [reflexivity|].
  destruct (solve s (length sel) (tr (selB W sel)) (rowv W i)); apply IH.
Qed.

Definition ginv (s : nat) (W : mat) (i : nat) (sel : list nat) (Lw Jw : mat) : Prop :=
  incr sel /\ below i sel
  /\ (forall a h, (a < i)%nat -> (length sel <= h)%nat -> Lw a h == 0)
  /\ meq i s W (mmul (length sel) Lw (selB W sel))
  /\ meq (length sel) (length sel) (mmul s (selB W sel) Jw) Iden.

Lemma selB_snoc_lt : forall W sel i h b, (h < length sel)%nat ->
  selB W (sel ++ [i]) h b = selB W sel h b.
Proof. intros. unfold selB. rewrite app_nth1 by lia. reflexivity. Qed.

Lemma selB_snoc_eq : forall W sel i b, selB W (sel ++ [i]) (length sel) b = W i b.
Proof. intros. unfold selB. rewrite app_nth2 by lia. rewrite Nat.sub_diag. reflexivity. Qed.

Lemma ginv_step : forall s W i sel Lw Jw, ginv s W i sel Lw Jw ->
  match solve s (length sel) (tr (selB W sel)) (rowv W i) with
  | Refused u =>
      let r := length sel in
      let v := fun b => u b / dot s u (rowv W i) in
      ginv s W (S i) (sel ++ [i])
        (fun a h => if Nat.eqb a i then (if Nat.eqb h r then 1 else 0) else Lw a h)
        (fun b h => if Nat.ltb h r
                    then Jw b h - v b * sum s (fun b' => W i b' * Jw b' h)
                    else if Nat.eqb h r then v b else 0)
  | Solved c =>
      let r := length sel in
      ginv s W (S i) sel
        (fun a h => if Nat.eqb a i then (if Nat.ltb h r then c h else 0) else Lw a h) Jw
  end.
Proof.
  intros s W i sel Lw Jw [Hinc [Hbel [HL0 [HW HJ]]]].
  set (r := length sel) in *. set (B := selB W sel) in *.
  destruct (solve s r (tr B) (rowv W i)) as [c|u] eqn:Hs; cbv zeta.
  - (* Solved: w_i = c^T B *)
    pose proof (proj1 (proj1 (rma_c6_6c_solver_success s r (tr B) (rowv W i)) c Hs)) as Hc.
    split; [exact Hinc|]. split; [apply (below_mono _ i); [exact Hbel|lia]|].
    split; [|split; [|exact HJ]].
    + intros a h Ha Hh. fold r in Hh. destruct (Nat.eqb_spec a i).
      * rewrite (proj2 (Nat.ltb_ge h r) Hh). reflexivity.
      * apply HL0; lia.
    + intros a b Ha Hb. fold r. fold B. unfold mmul.
      destruct (Nat.eqb_spec a i) as [->|Hai].
      * rewrite <- (Hc b Hb). unfold mv, tr. apply sum_ext. intros h Hh.
        rewrite (proj2 (Nat.ltb_lt h r) Hh). ring.
      * apply (HW a b ltac:(lia) Hb).
  - (* Refused: u*B^T = 0, u*w_i^T != 0 *)
    destruct (rma_c6_6d_refusal s r (tr B) (rowv W i) u Hs) as [HuB [Hdw _]].
    set (dl := dot s u (rowv W i)).
    assert (Hdl : ~ dl == 0) by exact Hdw.
    set (v := fun b => u b / dl).
    assert (Bv : forall h, (h < r)%nat -> sum s (fun b => B h b * v b) == 0).
    { intros h Hh. unfold v.
      rewrite (sum_ext s _ (fun b => (u b * tr B b h) * / dl)) by (intros; unfold tr, Qdiv; ring).
      rewrite sum_scal_r, (HuB h Hh). ring. }
    assert (wv : sum s (fun b => W i b * v b) == 1).
    { unfold v. rewrite (sum_ext s _ (fun b => (u b * rowv W i b) * / dl))
        by (intros; unfold rowv, Qdiv; ring).
      rewrite sum_scal_r. fold (dot s u (rowv W i)). fold dl. field. exact Hdl. }
    assert (HB1 : forall h b, (h < r)%nat -> selB W (sel ++ [i]) h b = B h b)
      by (intros; apply selB_snoc_lt; assumption).
    assert (HB2 : forall b, selB W (sel ++ [i]) r b = W i b) by (intros; apply selB_snoc_eq).
    split; [apply incr_snoc; assumption|].
    split; [apply below_snoc; [apply (below_mono _ i); [exact Hbel|lia]|lia]|].
    rewrite length_app. simpl length. replace (length sel + 1)%nat with (S r) by (unfold r; lia).
    split; [|split].
    + intros a h Ha Hh. destruct (Nat.eqb_spec a i).
      * destruct (Nat.eqb_spec h r); [lia|reflexivity].
      * apply HL0; lia.
    + intros a b Ha Hb. unfold mmul. simpl sum. rewrite HB2.
      rewrite (sum_ext r _ (fun h => (if Nat.eqb a i then (if Nat.eqb h r then 1 else 0)
                                      else Lw a h) * B h b))
        by (intros h Hh; rewrite HB1 by exact Hh; reflexivity).
      destruct (Nat.eqb_spec a i) as [->|Hai].
      * rewrite Nat.eqb_refl. rewrite sum_zero.
        -- ring.
        -- intros h Hh. destruct (Nat.eqb_spec h r); [lia|ring].
      * rewrite (HL0 a r ltac:(lia) (le_n r)). rewrite <- (HW a b ltac:(lia) Hb). ring.
    + intros h1 h2 H1 H2. unfold mmul.
      destruct (Nat.eq_dec h2 r) as [->|H2r].
      * rewrite Nat.ltb_irrefl, Nat.eqb_refl.
        destruct (Nat.eq_dec h1 r) as [->|H1r].
        -- rewrite (sum_ext s _ (fun b => W i b * v b)) by (intros; rewrite HB2; reflexivity).
           rewrite wv. unfold Iden. rewrite Nat.eqb_refl. reflexivity.
        -- rewrite (sum_ext s _ (fun b => B h1 b * v b))
             by (intros; rewrite HB1 by lia; reflexivity).
           rewrite (Bv h1 ltac:(lia)). unfold Iden.
           destruct (Nat.eqb_spec h1 r); [lia|reflexivity].
      * rewrite (proj2 (Nat.ltb_lt h2 r) ltac:(lia)).
        set (wJ := sum s (fun b' => W i b' * Jw b' h2)).
        destruct (Nat.eq_dec h1 r) as [->|H1r].
        -- transitivity (sum s (fun b => W i b * Jw b h2 - (W i b * v b) * wJ)).
           { apply sum_ext. intros b _. rewrite HB2. unfold v. ring. }
           rewrite sum_minus, sum_scal_r, wv. fold wJ. unfold Iden.
           destruct (Nat.eqb_spec r h2); [lia|]. ring.
        -- transitivity (sum s (fun b => B h1 b * Jw b h2 - (B h1 b * v b) * wJ)).
           { apply sum_ext. intros b _. rewrite HB1 by lia. unfold v. ring. }
           rewrite sum_minus, sum_scal_r, (Bv h1 ltac:(lia)).
           rewrite (HJ h1 h2 ltac:(lia) ltac:(lia)). ring.
Qed.

Lemma greedy_w_inv : forall s W k i sel Lw Jw, ginv s W i sel Lw Jw ->
  let g := greedy_w s W (seq i k) sel Lw Jw in
  ginv s W (i + k) (fst (fst g)) (snd (fst g)) (snd g).
Proof.
  intros s W k. induction k as [|k IH]; intros i sel Lw Jw H; cbv zeta.
  - simpl. rewrite Nat.add_0_r. exact H.
  - replace (i + S k)%nat with (S i + k)%nat by lia.
    change (seq i (S k)) with (i :: seq (S i) k). simpl greedy_w.
    pose proof (ginv_step s W i sel Lw Jw H) as Hst.
    destruct (solve s (length sel) (tr (selB W sel)) (rowv W i)); apply IH; exact Hst.
Qed.

Definition gw (s : nat) (W : mat) (i : nat) : list nat * mat * mat :=
  greedy_w s W (seq 0 i) [] Ozero Ozero.

Lemma ginv_init : forall s W, ginv s W 0 [] Ozero Ozero.
Proof.
  intros s W. unfold ginv, incr, below. simpl.
  repeat split; unfold meq; intros; exfalso; lia.
Qed.

Lemma selR_W : forall i s W sel, below i sel ->
  meq (length sel) s (selB W sel) (mmul i (selR sel) W).
Proof.
  intros i s W sel Hb a b Ha _. unfold mmul, selR, selB.
  rewrite (sum_single i (nth a sel 0%nat) _ (Hb a Ha)).
  - rewrite Nat.eqb_refl. ring.
  - intros l _ Hne. destruct (Nat.eqb_spec l (nth a sel 0%nat)); [contradiction|ring].
Qed.

Theorem rma_c6_6e_greedy_invariant : forall s (W : mat) i,
  let sel := fst (greedy s W (seq 0 i) [] []) in
  let r := length sel in
  let B := selB W sel in
  let L := snd (fst (gw s W i)) in
  let Jstar := snd (gw s W i) in
  fst (fst (gw s W i)) = sel
  /\ incr sel /\ below i sel
  /\ meq r s B (mmul i (selR sel) W)
  /\ meq i s W (mmul r L B)
  /\ meq r r (mmul s B Jstar) Iden
  /\ (forall c : vec, (forall b, (b < s)%nat -> sum r (fun h => c h * B h b) == 0) ->
        forall h, (h < r)%nat -> c h == 0)
  /\ (r <= Nat.min i s)%nat.
Proof.
  intros s W i sel r B L Jstar.
  assert (Hsel : fst (fst (gw s W i)) = sel) by (apply greedy_w_sel).
  pose proof (greedy_w_inv s W i 0 [] Ozero Ozero (ginv_init s W)) as G.
  cbv zeta in G. fold (gw s W i) in G. simpl Nat.add in G.
  rewrite Hsel in G. fold r B L Jstar in G.
  destruct G as [Hinc [Hbel [_ [HW HJ]]]].
  assert (HR : meq r s B (mmul i (selR sel) W)) by (apply selR_W; exact Hbel).
  split; [exact Hsel|]. split; [exact Hinc|]. split; [exact Hbel|].
  split; [exact HR|]. split; [exact HW|]. split; [exact HJ|]. split.
  - intros c Hc h Hh.
    transitivity (sum r (fun h' => c h' * Iden h' h)).
    { rewrite (sum_single r h _ Hh).
      - unfold Iden. rewrite Nat.eqb_refl. ring.
      - intros h' _ Hne. unfold Iden. destruct (Nat.eqb_spec h' h); [contradiction|ring]. }
    transitivity (sum r (fun h' => c h' * mmul s B Jstar h' h)).
    { apply sum_ext. intros h' Hh'. apply Qmult_comp; [reflexivity|].
      symmetry. apply HJ; assumption. }
    unfold mmul.
    transitivity (sum r (fun h' => sum s (fun b => c h' * B h' b * Jstar b h))).
    { apply sum_ext. intros h' _. rewrite <- sum_scal_l. apply sum_ext. intros; ring. }
    rewrite sum_swap. apply sum_zero. intros b Hb.
    rewrite (sum_scal_r r (Jstar b h) (fun h' => c h' * B h' b)).
    rewrite (Hc b Hb). ring.
  - apply Nat.min_glb.
    + apply (rank_bound r i (selR sel) (mmul s W Jstar)).
      rewrite <- HJ. rewrite <- (mmul_assoc r r i s (selR sel) W Jstar).
      apply mmul_compat; [symmetry; exact HR|reflexivity].
    + exact (rank_bound r s B Jstar HJ).
Qed.

(* ------------------------------------------------------------------ *)
(* RMA-C6.6f: total constructor and minimum factorization dimension    *)
(* ------------------------------------------------------------------ *)

(* Decoder loop: row i of L := solve B^T*c = w_i^T (p = s, n = r). *)
Fixpoint Lloop (s r : nat) (B W : mat) (rows : list nat) (L : mat) (lg : list call)
  : option (mat * list call) :=
  match rows with
  | [] => Some (L, lg)
  | i :: rest =>
      match solve s r (tr B) (rowv W i) with
      | Solved c => Lloop s r B W rest (fun a h => if Nat.eqb a i then c h else L a h)
                      (lg ++ [mkCall s r (tr B) (rowv W i)])
      | Refused _ => None
      end
  end.

(* Right-inverse loop: column h of J := solve B*x = e_h (p = r, n = s). *)
Fixpoint Jloop (s r : nat) (B : mat) (hs : list nat) (J : mat) (lg : list call)
  : option (mat * list call) :=
  match hs with
  | [] => Some (J, lg)
  | h :: rest =>
      match solve r s B (e h) with
      | Solved x => Jloop s r B rest (fun b h' => if Nat.eqb h' h then x b else J b h')
                      (lg ++ [mkCall r s B (e h)])
      | Refused _ => None
      end
  end.

Record cert := mkCert { cr : nat; cB : mat; cL : mat; cR : mat; cJ : mat; ccalls : list call }.

(* None models an arithmetic failure (ArithmeticError in the source). *)
Definition construct (m s : nat) (W : mat) : option cert :=
  let g := greedy s W (seq 0 m) [] [] in
  let sel := fst g in
  let r := length sel in
  let B := selB W sel in
  match Lloop s r B W (seq 0 m) Ozero (snd g) with
  | None => None
  | Some (L, lg1) =>
      match Jloop s r B (seq 0 r) Ozero lg1 with
      | None => None
      | Some (J, lg2) => Some (mkCert r B L (selR sel) J lg2)
      end
  end.

Lemma Lloop_spec : forall s r B W rows L lg,
  (forall i, In i rows -> exists c0 : vec, veq s (mv r (tr B) c0) (rowv W i)) ->
  exists L' calls, Lloop s r B W rows L lg = Some (L', lg ++ calls)
   /\ (forall i, In i rows -> veq s (mv r (tr B) (fun h => L' i h)) (rowv W i))
   /\ (forall a, ~ In a rows -> forall h, L' a h = L a h)
   /\ length calls = length rows
   /\ Forall (fun cl => cp cl = s /\ cn cl = r) calls
   /\ (forall i, In i rows -> exists c, solve s r (tr B) (rowv W i) = Solved c).
Proof.
  intros s r B W rows. induction rows as [|i rows IH]; intros L lg Hw.
  - exists L, []. rewrite app_nil_r. repeat split; auto; intros; contradiction.
  - destruct (Hw i (or_introl eq_refl)) as [c0 Hc0].
    destruct (proj2 (rma_c6_6c_solver_success s r (tr B) (rowv W i)) c0 Hc0) as [c Hs].
    pose proof (proj1 (proj1 (rma_c6_6c_solver_success s r (tr B) (rowv W i)) c Hs)) as Hc.
    destruct (IH (fun a h => if Nat.eqb a i then c h else L a h)
                 (lg ++ [mkCall s r (tr B) (rowv W i)]) (fun i' Hi' => Hw i' (or_intror Hi')))
      as [L' [calls [Hl [H1 [H2 [H3 [H4 H5]]]]]]].
    exists L', (mkCall s r (tr B) (rowv W i) :: calls). simpl. rewrite Hs, Hl, <- app_assoc.
    split; [reflexivity|]. split; [|split; [|split; [simpl; lia|split]]].
    + intros i' [<-|Hin].
      * destruct (in_dec Nat.eq_dec i rows) as [Hin|Hnin]; [apply H1; exact Hin|].
        rewrite <- Hc. apply mv_compat; [reflexivity|].
        intros h _. rewrite (H2 i Hnin h), Nat.eqb_refl. reflexivity.
      * apply H1. exact Hin.
    + intros a Hn h. rewrite (H2 a (fun H => Hn (or_intror H)) h).
      destruct (Nat.eqb_spec a i) as [->|]; [exfalso; apply Hn; left; reflexivity|reflexivity].
    + constructor; [simpl; auto|exact H4].
    + intros i' [<-|Hin]; [exists c; exact Hs|apply H5; exact Hin].
Qed.

Lemma Jloop_spec : forall s r B hs J lg,
  (forall h, In h hs -> exists x0 : vec, veq r (mv s B x0) (e h)) ->
  exists J' calls, Jloop s r B hs J lg = Some (J', lg ++ calls)
   /\ (forall h, In h hs -> veq r (mv s B (fun b => J' b h)) (e h))
   /\ (forall h, ~ In h hs -> forall b, J' b h = J b h)
   /\ length calls = length hs
   /\ Forall (fun cl => cp cl = r /\ cn cl = s) calls
   /\ (forall h, In h hs -> exists x, solve r s B (e h) = Solved x).
Proof.
  intros s r B hs. induction hs as [|h hs IH]; intros J lg Hw.
  - exists J, []. rewrite app_nil_r. repeat split; auto; intros; contradiction.
  - destruct (Hw h (or_introl eq_refl)) as [x0 Hx0].
    destruct (proj2 (rma_c6_6c_solver_success r s B (e h)) x0 Hx0) as [x Hs].
    pose proof (proj1 (proj1 (rma_c6_6c_solver_success r s B (e h)) x Hs)) as Hx.
    destruct (IH (fun b h' => if Nat.eqb h' h then x b else J b h')
                 (lg ++ [mkCall r s B (e h)]) (fun h' Hh' => Hw h' (or_intror Hh')))
      as [J' [calls [Hl [H1 [H2 [H3 [H4 H5]]]]]]].
    exists J', (mkCall r s B (e h) :: calls). simpl. rewrite Hs, Hl, <- app_assoc.
    split; [reflexivity|]. split; [|split; [|split; [simpl; lia|split]]].
    + intros h' [<-|Hin].
      * destruct (in_dec Nat.eq_dec h hs) as [Hin|Hnin]; [apply H1; exact Hin|].
        rewrite <- Hx. apply mv_compat; [reflexivity|].
        intros b _. rewrite (H2 h Hnin b), Nat.eqb_refl. reflexivity.
      * apply H1. exact Hin.
    + intros a Hn b. rewrite (H2 a (fun H => Hn (or_intror H)) b).
      destruct (Nat.eqb_spec a h) as [->|]; [exfalso; apply Hn; left; reflexivity|reflexivity].
    + constructor; [simpl; auto|exact H4].
    + intros h' [<-|Hin]; [exists x; exact Hs|apply H5; exact Hin].
Qed.

Lemma RL_I : forall m s r (W B L R J : mat),
  meq m s W (mmul r L B) -> meq r s B (mmul m R W) -> meq r r (mmul s B J) Iden ->
  meq r r (mmul m R L) Iden.
Proof.
  intros m s r W B L R J HW HR HJ.
  transitivity (mmul r (mmul m R L) Iden). { symmetry. apply mmul_I_r. }
  transitivity (mmul r (mmul m R L) (mmul s B J)).
  { apply mmul_compat; [reflexivity|symmetry; exact HJ]. }
  transitivity (mmul s (mmul r (mmul m R L) B) J). { symmetry. apply mmul_assoc. }
  transitivity (mmul s (mmul m R (mmul r L B)) J).
  { apply (mmul_compat r s r); [apply mmul_assoc|reflexivity]. }
  transitivity (mmul s (mmul m R W) J).
  { apply (mmul_compat r s r); [apply (mmul_compat r m s); [reflexivity|symmetry; exact HW]|reflexivity]. }
  transitivity (mmul s B J).
  { apply (mmul_compat r s r); [symmetry; exact HR|reflexivity]. }
  exact HJ.
Qed.

Lemma greedy_log : forall s W rows sel lg,
  exists calls, snd (greedy s W rows sel lg) = lg ++ calls
   /\ length calls = length rows
   /\ (length sel <= length (fst (greedy s W rows sel lg)))%nat
   /\ Forall (fun cl => cp cl = s /\ (cn cl <= length (fst (greedy s W rows sel lg)))%nat) calls.
Proof.
  intros s W rows. induction rows as [|i rows IH]; intros sel lg.
  - exists []. rewrite app_nil_r. simpl. repeat split; auto.
  - simpl. destruct (solve s (length sel) (tr (selB W sel)) (rowv W i)).
    + destruct (IH sel (lg ++ [mkCall s (length sel) (tr (selB W sel)) (rowv W i)]))
        as [calls [H1 [H2 [H3 H4]]]].
      exists (mkCall s (length sel) (tr (selB W sel)) (rowv W i) :: calls).
      rewrite H1, <- app_assoc. split; [reflexivity|]. split; [simpl; lia|].
      split; [exact H3|]. constructor; [simpl; split; [reflexivity|exact H3]|exact H4].
    + destruct (IH (sel ++ [i]) (lg ++ [mkCall s (length sel) (tr (selB W sel)) (rowv W i)]))
        as [calls [H1 [H2 [H3 H4]]]].
      rewrite length_app in H3. simpl in H3.
      exists (mkCall s (length sel) (tr (selB W sel)) (rowv W i) :: calls).
      rewrite H1, <- app_assoc. split; [reflexivity|]. split; [simpl; lia|].
      split; [lia|]. constructor; [simpl; split; [reflexivity|lia]|exact H4].
Qed.

(* Full constructor specification: totality, the four identities, the
   rank bound, minimality, and the logged solver calls. *)
Lemma construct_spec : forall m s (W : mat),
  let sel := select m s W in
  let r := length sel in
  exists c, construct m s W = Some c
   /\ cr c = r /\ cB c = selB W sel /\ cR c = selR sel
   /\ (forall i, (i < m)%nat -> exists x, solve s r (tr (selB W sel)) (rowv W i) = Solved x)
   /\ (forall h, (h < r)%nat -> exists x, solve r s (selB W sel) (e h) = Solved x)
   /\ meq m s W (mmul r (cL c) (cB c))
   /\ meq r s (cB c) (mmul m (cR c) W)
   /\ meq r r (mmul s (cB c) (cJ c)) Iden
   /\ meq r r (mmul m (cR c) (cL c)) Iden
   /\ (r <= Nat.min m s)%nat
   /\ (exists l1 l2 l3, ccalls c = l1 ++ l2 ++ l3
        /\ length l1 = m /\ Forall (fun cl => cp cl = s /\ (cn cl <= r)%nat) l1
        /\ length l2 = m /\ Forall (fun cl => cp cl = s /\ cn cl = r) l2
        /\ length l3 = r /\ Forall (fun cl => cp cl = r /\ cn cl = s) l3).
Proof.
  intros m s W sel r.
  destruct (rma_c6_6e_greedy_invariant s W m) as [Hsel [Hinc [Hbel [HR [HW [HJ [_ Hrk]]]]]]].
  fold (select m s W) in *. fold sel in Hsel, Hinc, Hbel, HR, HW, HJ, Hrk.
  set (B := selB W sel) in *.
  set (Lw := snd (fst (gw s W m))) in *. set (Jw := snd (gw s W m)) in *.
  destruct (greedy_log s W (seq 0 m) [] []) as [lg0 [G1 [G2 [_ G4]]]].
  rewrite length_seq in G2. simpl in G1.
  destruct (Lloop_spec s r B W (seq 0 m) Ozero (snd (greedy s W (seq 0 m) [] [])))
    as [L [cl1 [HL1 [HL2 [_ [HL4 [HL5 HL6]]]]]]].
  { intros i Hi. apply in_seq in Hi. exists (fun h => Lw i h).
    intros b Hb. unfold mv, tr, rowv. rewrite (HW i b ltac:(lia) Hb). unfold mmul.
    apply sum_ext. intros; ring. }
  destruct (Jloop_spec s r B (seq 0 r) Ozero (snd (greedy s W (seq 0 m) [] [])
              ++ cl1)) as [J [cl2 [HJ1 [HJ2 [_ [HJ4 [HJ5 HJ6]]]]]]].
  { intros h Hh. apply in_seq in Hh. exists (fun b => Jw b h).
    intros a Ha. transitivity (Iden a h).
    { change (mmul s B Jw a h == Iden a h). apply HJ; lia. }
    unfold Iden, e. rewrite Nat.eqb_sym. reflexivity. }
  rewrite length_seq in HL4, HJ4.
  assert (HW' : meq m s W (mmul r L B)).
  { intros i b Hi Hb. rewrite <- (HL2 i (proj2 (in_seq m 0 i) ltac:(lia)) b Hb).
    unfold mv, tr, mmul. apply sum_ext. intros; ring. }
  assert (HJ' : meq r r (mmul s B J) Iden).
  { intros a h Ha Hh. unfold mmul.
    rewrite (HJ2 h (proj2 (in_seq r 0 h) ltac:(lia)) a Ha). unfold e, Iden.
    rewrite Nat.eqb_sym. reflexivity. }
  exists (mkCert r B L (selR sel) J (snd (greedy s W (seq 0 m) [] []) ++ cl1 ++ cl2)).
  split.
  { unfold construct. fold (select m s W). fold sel r B. rewrite HL1, HJ1, app_assoc. reflexivity. }
  simpl. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [intros i Hi; apply HL6, in_seq; lia|].
  split; [intros h Hh; apply HJ6, in_seq; lia|].
  split; [exact HW'|]. split; [exact HR|]. split; [exact HJ'|].
  split; [exact (RL_I m s r W B L (selR sel) J HW' HR HJ')|].
  split; [exact Hrk|].
  exists lg0, cl1, cl2. rewrite G1. split; [reflexivity|]. split; [exact G2|].
  split; [exact G4|]. split; [exact HL4|]. split; [exact HL5|]. split; [exact HJ4|exact HJ5].
Qed.

Theorem rma_c6_6f_constructor : forall m s (W : mat),
  exists c, construct m s W = Some c
   /\ (forall i, (i < m)%nat ->
         exists x, solve s (cr c) (tr (cB c)) (rowv W i) = Solved x)
   /\ (forall h, (h < cr c)%nat -> exists x, solve (cr c) s (cB c) (e h) = Solved x)
   /\ meq m s W (mmul (cr c) (cL c) (cB c))
   /\ meq (cr c) s (cB c) (mmul m (cR c) W)
   /\ meq (cr c) (cr c) (mmul s (cB c) (cJ c)) Iden
   /\ meq (cr c) (cr c) (mmul m (cR c) (cL c)) Iden
   /\ (cr c <= Nat.min m s)%nat
   /\ (forall t (E F : mat), meq m s W (mmul t F E) -> (cr c <= t)%nat).
Proof.
  intros m s W.
  destruct (construct_spec m s W) as [c [Hc [Hr [HB [HRs [H1 [H2 [HW [HR [HJ [HRL [Hrk _]]]]]]]]]]]].
  exists c. rewrite <- HB in H1, H2. rewrite <- Hr in H1, H2, HW, HR, HJ, HRL, Hrk.
  split; [exact Hc|]. split; [exact H1|]. split; [exact H2|].
  split; [exact HW|]. split; [exact HR|]. split; [exact HJ|]. split; [exact HRL|].
  split; [exact Hrk|].
  intros t E F HF. exact (rma_c6_4_minimum_dimension m s _ t W _ (cL c) (cR c) (cJ c) E F HW HR HJ HF).
Qed.

(* RMA lift: competing factorizations agreeing on the finite Seeds(d). *)
Theorem rma_c6_6f_seed_minimum : forall d m (W : mat) c,
  construct m (sdim d) W = Some c ->
  forall t (E F : mat),
  (forall z, In z (Seeds d) ->
     veq m (mv (sdim d) W (lift d z)) (mv (sdim d) (mmul t F E) (lift d z))) ->
  (cr c <= t)%nat.
Proof.
  intros d m W c Hc t E F Hz.
  destruct (rma_c6_6f_constructor m (sdim d) W) as [c' [Hc' [_ [_ [HW [HR [HJ _]]]]]]].
  rewrite Hc in Hc'. injection Hc' as <-.
  exact (rma_c6_5_finite_seed_minimum d m _ t W (cB c) (cL c) (cR c) (cJ c) E F HW HR HJ Hz).
Qed.

(* ------------------------------------------------------------------ *)
(* RMA-C6.6g: resource bounds and degenerate shapes                    *)
(* ------------------------------------------------------------------ *)

Definition npiv (cl : call) : nat := ek (run_elim (cp cl) (cn cl) (cA cl) (ct cl)).

Definition lsumn (f : call -> nat) (l : list call) : nat :=
  fold_right (fun c acc => (f c + acc)%nat) 0%nat l.

Lemma lsumn_app : forall f l1 l2, lsumn f (l1 ++ l2) = (lsumn f l1 + lsumn f l2)%nat.
Proof. intros f l1 l2. induction l1 as [|x l1 IH]; simpl; [reflexivity|]. rewrite IH. lia. Qed.

Lemma lsumn_le : forall f K l, Forall (fun c => (f c <= K)%nat) l ->
  (lsumn f l <= K * length l)%nat.
Proof. intros f K l H. induction H as [|x l Hx _ IH]; simpl; nia. Qed.

Lemma npiv_le : forall cl, (npiv cl <= Nat.min (cn cl) (cp cl))%nat.
Proof.
  intros cl. unfold npiv.
  destruct (run_inv (cp cl) (cn cl) (cA cl) (ct cl)) as [[H1 [H2 _]] _]. lia.
Qed.

Theorem rma_c6_6g_bounds_a : forall m s (W : mat),
  exists c, construct m s W = Some c
   /\ length (ccalls c) = (2 * m + cr c)%nat
   /\ (exists l1 l2 l3, ccalls c = l1 ++ l2 ++ l3
        /\ length l1 = m /\ Forall (fun cl => cp cl = s /\ (cn cl <= Nat.min m s)%nat) l1
        /\ length l2 = m /\ Forall (fun cl => cp cl = s /\ cn cl = cr c) l2
        /\ length l3 = cr c /\ Forall (fun cl => cp cl = cr c /\ cn cl = s) l3)
   /\ (lsumn npiv (ccalls c) <= (2 * m + cr c) * Nat.min m s)%nat
   /\ (lsumn cn (ccalls c) <= 2 * m * cr c + cr c * s)%nat.
Proof.
  intros m s W.
  destruct (construct_spec m s W)
    as [c [Hc [Hr [_ [_ [_ [_ [_ [_ [_ [_ [Hrk [l1 [l2 [l3 [Hl [L1 [F1 [L2 [F2 [L3 F3]]]]]]]]]]]]]]]]]]]]].
  rewrite <- Hr in *. exists c. split; [exact Hc|].
  split; [rewrite Hl, !length_app; lia|].
  split.
  { exists l1, l2, l3. split; [exact Hl|]. split; [exact L1|].
    split; [eapply Forall_impl; [|exact F1]; intros cl [H1 H2]; split; [exact H1|lia]|].
    split; [exact L2|]. split; [exact F2|]. split; [exact L3|exact F3]. }
  assert (Hall : Forall (fun cl => (npiv cl <= Nat.min m s)%nat) (ccalls c)).
  { rewrite Hl. apply Forall_app. split; [|apply Forall_app; split].
    - eapply Forall_impl; [|exact F1]. intros cl [H1 H2]. pose proof (npiv_le cl). lia.
    - eapply Forall_impl; [|exact F2]. intros cl [H1 H2]. pose proof (npiv_le cl). lia.
    - eapply Forall_impl; [|exact F3]. intros cl [H1 H2]. pose proof (npiv_le cl). lia. }
  split.
  - pose proof (lsumn_le npiv _ _ Hall) as H. rewrite Hl, !length_app, L1, L2, L3 in H.
    rewrite Hl. nia.
  - rewrite Hl, !lsumn_app.
    pose proof (lsumn_le cn (cr c) l1 ltac:(eapply Forall_impl; [|exact F1]; intros cl [_ Hq]; exact Hq)).
    pose proof (lsumn_le cn (cr c) l2 ltac:(eapply Forall_impl; [|exact F2]; intros cl [_ Hq]; lia)).
    pose proof (lsumn_le cn s l3 ltac:(eapply Forall_impl; [|exact F3]; intros cl [_ Hq]; lia)).
    rewrite L1 in *. rewrite L2 in *. rewrite L3 in *. nia.
Qed.

Theorem rma_c6_6g_zero_rank_b : forall m s (W : mat) c,
  construct m s W = Some c ->
  (meq m s W Ozero ->
     cr c = 0%nat /\ meq 0 s (cB c) Ozero /\ meq m 0 (cL c) Ozero
     /\ meq 0 m (cR c) Ozero /\ meq s 0 (cJ c) Ozero
     /\ meq m s W (mmul 0 (cL c) (cB c)) /\ meq 0 s (cB c) (mmul m (cR c) W)
     /\ meq 0 0 (mmul s (cB c) (cJ c)) Iden /\ meq 0 0 (mmul m (cR c) (cL c)) Iden)
  /\ (cr c = 0%nat -> meq m s W Ozero)
  /\ ((m = 0 \/ s = 0)%nat -> cr c = 0%nat).
Proof.
  intros m s W c Hc.
  destruct (rma_c6_6f_constructor m s W) as [c' [Hc' [_ [_ [HW [HR [HJ [HRL [_ Hmin]]]]]]]]].
  rewrite Hc in Hc'. injection Hc' as <-.
  assert (Z : meq m s W Ozero -> cr c = 0%nat).
  { intros HZ. assert (H0 : (cr c <= 0)%nat); [|lia].
    apply (Hmin 0%nat Ozero Ozero). rewrite HZ. intros i j _ _. reflexivity. }
  split; [|split].
  - intros HZ. pose proof (Z HZ) as Hr0. rewrite Hr0 in HW, HR, HJ, HRL.
    split; [exact Hr0|]. repeat split; try (intros i j Hi Hj; lia); assumption.
  - intros Hr0. rewrite HW, Hr0. intros i j _ _. reflexivity.
  - intros Hms. apply Z. intros i j Hi Hj. lia.
Qed.

Theorem rma_c6_6g_deficient_c : forall m s (W : mat) c t (E F : mat),
  construct m s W = Some c -> meq m s W (mmul t F E) -> (t < Nat.min m s)%nat ->
  (cr c <= t)%nat /\ (cr c < Nat.min m s)%nat.
Proof.
  intros m s W c t E F Hc HF Ht.
  destruct (rma_c6_6f_constructor m s W) as [c' [Hc' [_ [_ [_ [_ [_ [_ [_ Hmin]]]]]]]]].
  rewrite Hc in Hc'. injection Hc' as <-. pose proof (Hmin t E F HF). lia.
Qed.

Lemma elim_p0 : forall fuel c st, eliminate 0 fuel c st = st.
Proof.
  intros fuel. induction fuel as [|f IH]; intros c st; simpl; [reflexivity|].
  rewrite IH. unfold col_step, find_pivot. simpl. reflexivity.
Qed.

Theorem rma_c6_6g_solver_no_rows_d : forall n (A : mat) (t : vec),
  solve 0 n A t = Solved vzero.
Proof. intros n A t. unfold solve, run_elim. rewrite elim_p0. reflexivity. Qed.

Lemma find_seq_first : forall (f : nat -> bool) n a i,
  find f (seq a n) = Some i ->
  (a <= i < a + n)%nat /\ f i = true /\ (forall j, (a <= j < i)%nat -> f j = false).
Proof.
  intros f n. induction n as [|n IH]; intros a i H; simpl in H; [discriminate|].
  destruct (f a) eqn:Ha.
  - injection H as <-. split; [lia|]. split; [exact Ha|]. intros j Hj. lia.
  - destruct (IH (S a) i H) as [H1 [H2 H3]]. split; [lia|]. split; [exact H2|].
    intros j Hj. destruct (Nat.eq_dec j a) as [->|Hne]; [exact Ha|]. apply H3. lia.
Qed.

Theorem rma_c6_6g_solver_no_columns_d : forall p (A : mat) (t : vec),
  ((exists x, solve p 0 A t = Solved x) <-> veq p t vzero)
  /\ (~ veq p t vzero -> exists i, (i < p)%nat /\ ~ t i == 0
        /\ (forall j, (j < i)%nat -> t j == 0) /\ solve p 0 A t = Refused (e i))
  /\ (forall x y : vec, veq 0 x y).
Proof.
  intros p A t.
  assert (Hs : solve p 0 A t = match find (fun i => nzb (t i)) (seq 0 p) with
                               | Some i => Refused (e i)
                               | None => Solved (assign [] 0 (fun j => aug 0 A t j 0%nat) vzero)
                               end) by reflexivity.
  split; [|split].
  - rewrite Hs. split.
    + intros [x Hx]. destruct (find (fun i => nzb (t i)) (seq 0 p)) eqn:Hf; [discriminate|].
      intros i Hi. apply nzb_false. apply (find_none _ _ Hf). apply in_seq. lia.
    + intros Hz. destruct (find (fun i => nzb (t i)) (seq 0 p)) as [i|] eqn:Hf;
        [|eexists; reflexivity].
      exfalso. apply find_some in Hf. destruct Hf as [Hi Hn]. apply in_seq in Hi.
      apply nzb_true in Hn. apply Hn. apply Hz. lia.
  - intros Hnz. rewrite Hs.
    destruct (find (fun i => nzb (t i)) (seq 0 p)) as [i|] eqn:Hf.
    + destruct (find_seq_first _ p 0 i Hf) as [H1 [H2 H3]].
      exists i. split; [lia|]. split; [apply nzb_true; exact H2|].
      split; [|reflexivity]. intros j Hj. apply nzb_false. apply H3. lia.
    + exfalso. apply Hnz. intros i Hi. apply nzb_false. apply (find_none _ _ Hf).
      apply in_seq. lia.
  - intros x y i Hi. lia.
Qed.

(* ------------------------------------------------------------------ *)
(* RMA-C6.6h: section construction and reflexive identity              *)
(* ------------------------------------------------------------------ *)

Definition meqb (r c : nat) (A B : mat) : bool :=
  forallb (fun i => forallb (fun j => Qeq_bool (A i j) (B i j)) (seq 0 c)) (seq 0 r).

Lemma meqb_spec : forall r c A B, meqb r c A B = true <-> meq r c A B.
Proof.
  intros r c A B. unfold meqb. rewrite forallb_forall. split.
  - intros H i j Hi Hj. specialize (H i (proj2 (in_seq r 0 i) ltac:(lia))).
    rewrite forallb_forall in H. apply Qeq_bool_iff. apply H. apply in_seq. lia.
  - intros H i Hi. apply in_seq in Hi. rewrite forallb_forall. intros j Hj.
    apply in_seq in Hj. apply Qeq_bool_iff. apply H; lia.
Qed.

(* section(p): D = J*R from the C6.6f certificate, then the P*D*P = P check. *)
Definition section (a b : nat) (P : mat) : option mat :=
  match construct a b P with
  | None => None
  | Some c => if meqb a b (mmul a (mmul b P (mmul (cr c) (cJ c) (cR c))) P) P
              then Some (mmul (cr c) (cJ c) (cR c)) else None
  end.

Theorem rma_c6_6h_identities : forall a b r (P B L R J : mat),
  meq a b P (mmul r L B) -> meq r b B (mmul a R P) -> meq r r (mmul b B J) Iden ->
  let D := mmul r J R in
  meq r r (mmul a R L) Iden
  /\ pdp a b P D
  /\ meq b a (mmul b (mmul a D P) D) D
  /\ meq a b (mmul b P (Nres a P D)) Ozero
  /\ meq b b (mmul b (Nres a P D) (Nres a P D)) (Nres a P D).
Proof.
  intros a b r P B L R J HP HB HJ D.
  assert (DP : meq b b (mmul a D P) (mmul r J B)).
  { unfold D. rewrite (mmul_assoc b b r a J R P).
    apply (mmul_compat b r b); [reflexivity|symmetry; exact HB]. }
  assert (PJ : meq a r (mmul b P J) L).
  { rewrite (mmul_compat a b r P (mmul r L B) J J HP (reflexivity _)).
    rewrite (mmul_assoc a r r b L B J).
    rewrite (mmul_compat a r r L L (mmul b B J) Iden (reflexivity _) HJ).
    apply mmul_I_r. }
  assert (BD : meq r a (mmul b B D) R).
  { unfold D. rewrite <- (mmul_assoc r a b r B J R).
    rewrite (mmul_compat r r a (mmul b B J) Iden R R HJ (reflexivity _)).
    apply mmul_I_l. }
  assert (HPDP : pdp a b P D).
  { unfold pdp. rewrite (mmul_assoc a b b a P D P).
    rewrite (mmul_compat a b b P P (mmul a D P) (mmul r J B) (reflexivity _) DP).
    rewrite <- (mmul_assoc a b b r P J B).
    rewrite (mmul_compat a r b (mmul b P J) L B B PJ (reflexivity _)).
    symmetry. exact HP. }
  split; [exact (RL_I a b r P B L R J HP HB HJ)|].
  split; [exact HPDP|].
  split.
  - rewrite (mmul_compat b b a (mmul a D P) (mmul r J B) D D DP (reflexivity _)).
    rewrite (mmul_assoc b a r b J B D).
    rewrite (mmul_compat b r a J J (mmul b B D) R (reflexivity _) BD).
    reflexivity.
  - split; [apply PN_zero; exact HPDP|].
    set (X := mmul a D P).
    assert (XX : meq b b (mmul b X X) X).
    { unfold X. rewrite (mmul_assoc b b a b D P (mmul a D P)).
      rewrite <- (mmul_assoc a b b a P D P). rewrite (mmul_compat b a b D D _ P (reflexivity _) HPDP).
      reflexivity. }
    unfold Nres. fold X.
    rewrite (mmul_msub_l b b b Iden X (msub Iden X)).
    rewrite (mmul_I_l b b (msub Iden X)).
    rewrite (mmul_msub_r b b b X Iden X).
    rewrite (mmul_I_r b b X). rewrite XX.
    intros i j _ _. unfold msub. ring.
Qed.

Theorem rma_c6_6h_section : forall a b (P : mat),
  exists c D, construct a b P = Some c /\ section a b P = Some D
   /\ D = mmul (cr c) (cJ c) (cR c)
   /\ meq (cr c) (cr c) (mmul a (cR c) (cL c)) Iden
   /\ pdp a b P D
   /\ meq b a (mmul b (mmul a D P) D) D
   /\ meq a b (mmul b P (Nres a P D)) Ozero
   /\ meq b b (mmul b (Nres a P D) (Nres a P D)) (Nres a P D)
   /\ (meq a b P Ozero -> cr c = 0%nat /\ meq b a D Ozero).
Proof.
  intros a b P.
  destruct (rma_c6_6f_constructor a b P) as [c [Hc [_ [_ [HP [HB [HJ _]]]]]]].
  destruct (rma_c6_6h_identities a b (cr c) P (cB c) (cL c) (cR c) (cJ c) HP HB HJ)
    as [H1 [H2 [H3 [H4 H5]]]].
  exists c, (mmul (cr c) (cJ c) (cR c)).
  split; [exact Hc|]. split.
  { unfold section. rewrite Hc. unfold pdp in H2.
    rewrite (proj2 (meqb_spec _ _ _ _) H2). reflexivity. }
  split; [reflexivity|]. split; [exact H1|]. split; [exact H2|]. split; [exact H3|].
  split; [exact H4|]. split; [exact H5|].
  intros HZ. destruct (rma_c6_6g_zero_rank_b a b P c Hc) as [Z _].
  destruct (Z HZ) as [Hr0 _]. split; [exact Hr0|].
  rewrite Hr0. intros i j _ _. reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* RMA-C6.6i: validator correctness versus constructor correctness     *)
(* ------------------------------------------------------------------ *)

(* A matrix with its declared explicit shape. *)
Record dmat := mkD { drows : nat; dcols : nat; dm : mat }.

(* Rect.mul: shape error (None) unless inner dimensions agree. *)
Definition dmul (X Y : dmat) : option dmat :=
  if Nat.eqb (dcols X) (drows Y)
  then Some (mkD (drows X) (dcols Y) (mmul (dcols X) (dm X) (dm Y))) else None.
(* Rect equality: same declared shape and entrywise rational equality. *)
Definition deqb (X Y : dmat) : bool :=
  (Nat.eqb (drows X) (drows Y) && Nat.eqb (dcols X) (dcols Y)
   && meqb (drows X) (dcols X) (dm X) (dm Y))%bool.
Definition deye (n : nat) : dmat := mkD n n Iden.

(* BasisCertificate.valid: false on any shape error, else compare the products. *)
Definition validb (W B L R J : dmat) : bool :=
  match dmul L B, dmul R W, dmul B J with
  | Some LB, Some RW, Some BJ => (deqb LB W && deqb RW B && deqb BJ (deye (drows B)))%bool
  | _, _, _ => false
  end.

Definition Valid (W B L R J : dmat) : Prop :=
  let m := drows W in let s := dcols W in let r := drows B in
  dcols B = s /\ drows L = m /\ dcols L = r /\ drows R = r /\ dcols R = m
  /\ drows J = s /\ dcols J = r
  /\ meq m s (mmul r (dm L) (dm B)) (dm W)
  /\ meq r s (mmul m (dm R) (dm W)) (dm B)
  /\ meq r r (mmul s (dm B) (dm J)) Iden.

Theorem rma_c6_6i_validator_a : forall W B L R J,
  (validb W B L R J = true <-> Valid W B L R J)
  /\ (Valid W B L R J -> forall t (E F : mat),
        meq (drows W) (dcols W) (dm W) (mmul t F E) -> (drows B <= t)%nat).
Proof.
  intros [m s Wm] [rb cb Bm] [rl cl Lm] [rr cR Rm] [rj cj Jm].
  unfold Valid, validb, dmul, deqb, deye. simpl. split.
  - split.
    + destruct (Nat.eqb_spec cl rb) as [E1|]; [|discriminate].
      destruct (Nat.eqb_spec cR m) as [E2|]; [|discriminate].
      destruct (Nat.eqb_spec cb rj) as [E3|]; [|discriminate].
      intros H. apply andb_true_iff in H. destruct H as [H Hc].
      apply andb_true_iff in H. destruct H as [Ha Hb].
      apply andb_true_iff in Ha. destruct Ha as [Ha Ha3]. apply andb_true_iff in Ha.
      destruct Ha as [Ha1 Ha2].
      apply andb_true_iff in Hb. destruct Hb as [Hb Hb3]. apply andb_true_iff in Hb.
      destruct Hb as [Hb1 Hb2].
      apply andb_true_iff in Hc. destruct Hc as [Hc Hc3]. apply andb_true_iff in Hc.
      destruct Hc as [Hc1 Hc2].
      apply Nat.eqb_eq in Ha1, Ha2, Hb1, Hb2, Hc1, Hc2.
      apply meqb_spec in Ha3, Hb3, Hc3. cbn in *. subst.
      repeat split; try reflexivity; assumption.
    + intros [E1 [E2 [E3 [E4 [E5 [E6 [E7 [H1 [H2 H3]]]]]]]]]. subst.
      rewrite !Nat.eqb_refl. simpl.
      rewrite (proj2 (meqb_spec _ _ _ _) H1), (proj2 (meqb_spec _ _ _ _) H2),
              (proj2 (meqb_spec _ _ _ _) H3). reflexivity.
  - intros [E1 [E2 [E3 [E4 [E5 [E6 [E7 [H1 [H2 H3]]]]]]]]] t E F HF. subst.
    exact (rma_c6_4_minimum_dimension m s rb t Wm Bm Lm Rm Jm E F
             (symmetry H1) (symmetry H2) H3 HF).
Qed.

Definition cert_d (m s : nat) (W : mat) (c : cert) : dmat * dmat * dmat * dmat * dmat :=
  (mkD m s W, mkD (cr c) s (cB c), mkD m (cr c) (cL c), mkD (cr c) m (cR c), mkD s (cr c) (cJ c)).

Theorem rma_c6_6i_validator_b : forall m s (W : mat),
  exists c, construct m s W = Some c
   /\ validb (mkD m s W) (mkD (cr c) s (cB c)) (mkD m (cr c) (cL c))
             (mkD (cr c) m (cR c)) (mkD s (cr c) (cJ c)) = true.
Proof.
  intros m s W.
  destruct (rma_c6_6f_constructor m s W) as [c [Hc [_ [_ [HW [HR [HJ _]]]]]]].
  exists c. split; [exact Hc|].
  apply (proj1 (rma_c6_6i_validator_a _ _ _ _ _)).
  unfold Valid. simpl. repeat split; try reflexivity.
  - symmetry. exact HW.
  - symmetry. exact HR.
  - exact HJ.
Qed.

Definition q1 : mat := fun _ _ => 1.
Definition q2 : mat := fun _ _ => 2.
Definition qh : mat := fun _ _ => 1 # 2.

Theorem rma_c6_6i_validator_c :
  Valid (mkD 1 1 q1) (mkD 1 1 q2) (mkD 1 1 qh) (mkD 1 1 q2) (mkD 1 1 qh)
  /\ validb (mkD 1 1 q1) (mkD 1 1 q2) (mkD 1 1 qh) (mkD 1 1 q2) (mkD 1 1 qh) = true
  /\ ~ (exists i, (i < 1)%nat /\ forall b, (b < 1)%nat -> q2 0%nat b == q1 i b).
Proof.
  assert (Hb : validb (mkD 1 1 q1) (mkD 1 1 q2) (mkD 1 1 qh) (mkD 1 1 q2) (mkD 1 1 qh) = true)
    by (vm_compute; reflexivity).
  split; [apply (proj1 (rma_c6_6i_validator_a _ _ _ _ _)); exact Hb|].
  split; [exact Hb|].
  intros [i [Hi H]]. specialize (H 0%nat ltac:(lia)). unfold q1, q2 in H. discriminate H.
Qed.

(* ------------------------------------------------------------------ *)
(* RMA-C6.6j: exact row-span admission discharges the C5.7 caveat      *)
(* ------------------------------------------------------------------ *)

Definition row_of (H : mat) (j : nat) : vec := fun b => H j b.

(* linear_sufficient(projection,forms,d): every form row in the row span of P. *)
Definition linear_sufficient (a d : nat) (P : mat) (Hl : list mat) : bool :=
  forallb (fun H => forallb (fun j => match solve d a (tr P) (row_of H j) with
                                      | Solved _ => true | Refused _ => false end)
                            (seq 0 d)) Hl.

Definition rowfactor (a d : nat) (P H : mat) : mat :=
  fun j a' => match solve d a (tr P) (row_of H j) with Solved c => c a' | Refused _ => 0 end.

Lemma section_pdp : forall a d P D, section a d P = Some D -> pdp a d P D.
Proof.
  intros a d P D H. unfold section in H.
  destruct (construct a d P) as [c|]; [|discriminate].
  destruct (meqb a d _ P) eqn:Hm; [|discriminate]. injection H as <-.
  apply meqb_spec in Hm. exact Hm.
Qed.

Theorem rma_c6_6j_row_span : forall a d (P D : mat), section a d P = Some D ->
  forall H : mat,
  ((forall j, (j < d)%nat -> exists c, solve d a (tr P) (row_of H j) = Solved c)
     <-> meq d d (mmul d H (Nres a P D)) Ozero)
  /\ ((forall j, (j < d)%nat -> exists c, solve d a (tr P) (row_of H j) = Solved c) ->
        meq d d H (mmul a (rowfactor a d P H) P))
  /\ (forall j u, (j < d)%nat -> solve d a (tr P) (row_of H j) = Refused u ->
        veq a (mv d P u) vzero /\ ~ mv d H u j == 0).
Proof.
  intros a d P D HS H. pose proof (section_pdp a d P D HS) as Hp.
  assert (Fac : (forall j, (j < d)%nat -> exists c, solve d a (tr P) (row_of H j) = Solved c) ->
                meq d d H (mmul a (rowfactor a d P H) P)).
  { intros Hall j b Hj Hb. destruct (Hall j Hj) as [c Hc].
    pose proof (proj1 (proj1 (rma_c6_6c_solver_success d a (tr P) (row_of H j)) c Hc) b Hb) as E.
    unfold row_of in E. rewrite <- E. unfold mmul, mv, tr, rowfactor. rewrite Hc.
    apply sum_ext. intros; ring. }
  split; [split|split; [exact Fac|]].
  - intros Hall. rewrite (mmul_compat d d d H _ _ _ (Fac Hall) (reflexivity _)).
    rewrite (mmul_assoc d d a d (rowfactor a d P H) P (Nres a P D)).
    rewrite (mmul_compat d a d _ _ _ _ (reflexivity _) (PN_zero a d P D Hp)).
    apply mmul_O_r.
  - intros HN j Hj. pose proof (HN_HDP a d P D H HN) as E.
    apply (proj2 (rma_c6_6c_solver_success d a (tr P) (row_of H j)) (fun a' => mmul d H D j a')).
    intros b Hb. unfold row_of. rewrite (E j b Hj Hb).
    rewrite <- (mmul_assoc_pt d a H D P j b). unfold mv, tr.
    change (mmul a (mmul d H D) P j b) with (sum a (fun k => mmul d H D j k * P k b)).
    apply sum_ext. intros; ring.
  - intros j u Hj Hs. destruct (rma_c6_6d_refusal d a (tr P) (row_of H j) u Hs) as [H1 [H2 _]].
    split.
    + intros b Hb. unfold mv, vzero. rewrite <- (H1 b Hb). unfold tr. apply sum_ext. intros; ring.
    + intros E. apply H2. rewrite <- E. unfold mv, row_of. apply sum_ext. intros; ring.
Qed.

Theorem rma_c6_6j_linear_sufficient : forall a d (P D : mat) (Hl : list mat),
  section a d P = Some D ->
  (linear_sufficient a d P Hl = true <->
   Forall (fun H => meq d d (mmul d H (Nres a P D)) Ozero) Hl).
Proof.
  intros a d P D Hl HS. unfold linear_sufficient. rewrite forallb_forall, Forall_forall.
  split.
  - intros Hall H Hin. apply (proj1 (proj1 (rma_c6_6j_row_span a d P D HS H))).
    intros j Hj. specialize (Hall H Hin). rewrite forallb_forall in Hall.
    specialize (Hall j (proj2 (in_seq d 0 j) ltac:(lia))).
    destruct (solve d a (tr P) (row_of H j)) as [c|u]; [exists c; reflexivity|discriminate].
  - intros Hall H Hin. rewrite forallb_forall. intros j Hj. apply in_seq in Hj.
    destruct (proj2 (proj1 (rma_c6_6j_row_span a d P D HS H)) (Hall H Hin) j ltac:(lia))
      as [c Hc].
    rewrite Hc. reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* RMA-C6.6l: fixed exact degenerate and deficient witnesses           *)
(* ------------------------------------------------------------------ *)

Definition mkm (l : list (list Q)) : mat := fun i j => nth j (nth i l []) 0.
Definition mkv (l : list Q) : vec := fun i => nth i l 0.

Definition veqb (n : nat) (u v : vec) : bool := forallb (fun i => Qeq_bool (u i) (v i)) (seq 0 n).

Lemma veqb_spec : forall n u v, veqb n u v = true -> veq n u v.
Proof.
  intros n u v H i Hi. unfold veqb in H. rewrite forallb_forall in H.
  apply Qeq_bool_iff. apply H. apply in_seq. lia.
Qed.

Definition solved_as (n : nat) (r : result) (xs : list Q) : bool :=
  match r with Solved x => veqb n x (mkv xs) | Refused _ => false end.
Definition refused_as (p : nat) (r : result) (us : list Q) : bool :=
  match r with Refused u => veqb p u (mkv us) | Solved _ => false end.

Lemma solved_as_spec : forall n r xs, solved_as n r xs = true ->
  exists x, r = Solved x /\ veq n x (mkv xs).
Proof.
  intros n [x|u] xs H; [|discriminate]. exists x. split; [reflexivity|]. apply veqb_spec. exact H.
Qed.

Lemma refused_as_spec : forall p r us, refused_as p r us = true ->
  exists u, r = Refused u /\ veq p u (mkv us).
Proof.
  intros p [x|u] us H; [discriminate|]. exists u. split; [reflexivity|]. apply veqb_spec. exact H.
Qed.

Definition cert_as (m s : nat) (W : mat) (r : nat) (Bx Lx Rx Jx : list (list Q)) : bool :=
  match construct m s W with
  | Some c => (Nat.eqb (cr c) r && meqb r s (cB c) (mkm Bx) && meqb m r (cL c) (mkm Lx)
               && meqb r m (cR c) (mkm Rx) && meqb s r (cJ c) (mkm Jx))%bool
  | None => false
  end.

Lemma cert_as_spec : forall m s W r Bx Lx Rx Jx, cert_as m s W r Bx Lx Rx Jx = true ->
  exists c, construct m s W = Some c /\ cr c = r
   /\ meq r s (cB c) (mkm Bx) /\ meq m r (cL c) (mkm Lx)
   /\ meq r m (cR c) (mkm Rx) /\ meq s r (cJ c) (mkm Jx).
Proof.
  intros m s W r Bx Lx Rx Jx H. unfold cert_as in H.
  destruct (construct m s W) as [c|]; [|discriminate]. exists c. split; [reflexivity|].
  repeat (apply andb_true_iff in H; destruct H as [H ?]).
  apply Nat.eqb_eq in H. subst r.
  repeat match goal with Hm : meqb _ _ _ _ = true |- _ => apply meqb_spec in Hm end.
  repeat split; assumption.
Qed.

Definition Wd1 : mat := mkm [[1; 2]; [2; 4]].
Definition Wd2 : mat := mkm [[0; 1; 2]; [0; 2; 4]].
Definition Ad : mat := mkm [[0; 1]; [0; 2]].

Theorem rma_c6_6l_finite_witnesses :
  (* linear systems *)
  solved_as 2 (solve 0 2 (mkm []) (mkv [])) [0; 0] = true
  /\ solved_as 0 (solve 2 0 (mkm [[]; []]) (mkv [0; 0])) [] = true
  /\ refused_as 2 (solve 2 0 (mkm [[]; []]) (mkv [0; 1])) [0; 1] = true
  /\ solved_as 2 (solve 2 2 Ad (mkv [3; 6])) [0; 3] = true
  /\ refused_as 2 (solve 2 2 Ad (mkv [3; 7])) [-2; 1] = true
  (* first deficient certificate and its section *)
  /\ cert_as 2 2 Wd1 1 [[1; 2]] [[1]; [2]] [[1; 0]] [[1]; [0]] = true
  /\ meqb 2 2 (mmul 1 (mkm [[1]; [0]]) (mkm [[1; 0]])) (mkm [[1; 0]; [0; 0]]) = true
  /\ (forall c, construct 2 2 Wd1 = Some c ->
        let D := mmul (cr c) (cJ c) (cR c) in
        meqb 2 2 (mmul 2 (mmul 2 Wd1 D) Wd1) Wd1 = true
        /\ meqb 2 2 (mmul 2 (mmul 2 D Wd1) D) D = true
        /\ meqb 1 1 (mmul 2 (cR c) (cL c)) (mkm [[1]]) = true)
  (* second deficient certificate *)
  /\ cert_as 2 3 Wd2 1 [[0; 1; 2]] [[1]; [2]] [[1; 0]] [[0]; [1]; [0]] = true
  (* empty shapes *)
  /\ (exists c, construct 0 3 (mkm []) = Some c /\ cr c = 0%nat)
  /\ (exists c, construct 2 0 (mkm [[]; []]) = Some c /\ cr c = 0%nat).
Proof.
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  split; [vm_compute; reflexivity|]. split.
  { intros c Hc. assert (Hc' : construct 2 2 Wd1 = Some c) by exact Hc.
    vm_compute in Hc. injection Hc as <-. vm_compute. repeat split. }
  split; [vm_compute; reflexivity|]. split.
  - eexists. split; [vm_compute; reflexivity|reflexivity].
  - eexists. split; [vm_compute; reflexivity|reflexivity].
Qed.

Theorem rma_c6_6l_negative_controls :
  ~ veq 1 (mv 1 (mkm [[1]]) (mkv [0])) (mkv [1])
  /\ ~ (forall b, (b < 1)%nat -> sum 1 (fun i => mkv [1] i * mkm [[1]] i b) == 0)
  /\ validb (mkD 2 2 Wd1) (mkD 1 2 (mkm [[1; 2]])) (mkD 2 1 (mkm [[1]; [2]]))
            (mkD 1 2 (mkm [[1; 0]])) (mkD 2 1 Ozero) = false
  /\ validb (mkD 2 2 Wd1) (mkD 1 2 (mkm [[1; 2]])) (mkD 2 2 (mkm [[1; 0]; [2; 0]]))
            (mkD 1 2 (mkm [[1; 0]])) (mkD 2 1 (mkm [[1]; [0]]))  = false
  /\ (forall p k, ~ rop_ok p (RDiv k 0)).
Proof.
  split; [intros H; specialize (H 0%nat ltac:(lia)); vm_compute in H; discriminate H|].
  split; [intros H; specialize (H 0%nat ltac:(lia)); vm_compute in H; discriminate H|].
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  intros p k [_ H]. apply H. reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* Solver extensionality: rationally equal inputs on the declared       *)
(* shape give the same branch and rationally equal outputs.            *)
(* ------------------------------------------------------------------ *)

Definition st_eq (p w : nat) (s1 s2 : est) : Prop :=
  meq p w (eM s1) (eM s2) /\ meq p p (eE s1) (eE s2) /\ ek s1 = ek s2 /\ epiv s1 = epiv s2.

Lemma nzb_m : forall x y, x == y -> nzb x = nzb y.
Proof.
  intros x y H. destruct (nzb y) eqn:Hy.
  - apply nzb_true. rewrite H. apply nzb_true. exact Hy.
  - apply nzb_false. rewrite H. apply nzb_false. exact Hy.
Qed.

Lemma Qeq0_bool_m : forall x y, x == y -> Qeq_bool x 0 = Qeq_bool y 0.
Proof.
  intros x y H. pose proof (nzb_m x y H) as E. unfold nzb in E.
  destruct (Qeq_bool x 0), (Qeq_bool y 0); simpl in E; congruence.
Qed.

Lemma find_ext : forall {X} (f g : X -> bool) l,
  (forall x, In x l -> f x = g x) -> find f l = find g l.
Proof.
  intros X f g l H. induction l as [|x l IH]; simpl; [reflexivity|].
  rewrite (H x (or_introl eq_refl)). destruct (g x); [reflexivity|].
  apply IH. intros y Hy. apply H. right. exact Hy.
Qed.

Lemma col_step_ext : forall p w c s1 s2, (c < w)%nat -> st_eq p w s1 s2 ->
  st_eq p w (col_step p c s1) (col_step p c s2).
Proof.
  intros p w c s1 s2 Hc [HM [HE [Hk Hp]]]. unfold col_step.
  assert (Hf : find_pivot p (ek s1) c (eM s1) = find_pivot p (ek s2) c (eM s2)).
  { unfold find_pivot. rewrite Hk. apply find_ext. intros i Hi. apply in_seq in Hi.
    apply nzb_m. apply HM; lia. }
  rewrite Hf. destruct (find_pivot p (ek s2) c (eM s2)) as [i|] eqn:Hf2.
  2:{ split; [exact HM|]. split; [exact HE|]. split; assumption. }
  unfold find_pivot in Hf2. apply find_some in Hf2. destruct Hf2 as [Hi _].
  apply in_seq in Hi. cbv zeta. rewrite Hk.
  set (k := ek s2).
  pose proof (clear_fold k c (seq 0 p) (apply_rop (RDiv k (apply_rop (RSwap i k) (eM s1) k c))
                (apply_rop (RSwap i k) (eM s1)))
              (apply_rop (RDiv k (apply_rop (RSwap i k) (eM s1) k c))
                (apply_rop (RSwap i k) (eE s1)))
              (elog s1 ++ [RSwap i k; RDiv k (apply_rop (RSwap i k) (eM s1) k c)])
              (seq_NoDup p 0)) as C1.
  pose proof (clear_fold k c (seq 0 p) (apply_rop (RDiv k (apply_rop (RSwap i k) (eM s2) k c))
                (apply_rop (RSwap i k) (eM s2)))
              (apply_rop (RDiv k (apply_rop (RSwap i k) (eM s2) k c))
                (apply_rop (RSwap i k) (eE s2)))
              (elog s2 ++ [RSwap i k; RDiv k (apply_rop (RSwap i k) (eM s2) k c)])
              (seq_NoDup p 0)) as C2.
  cbv zeta in C1, C2.
  destruct (fold_left (clear_step k c) (seq 0 p) _) as [[M3 E3] lg3] in C1 |- *.
  destruct (fold_left (clear_step k c) (seq 0 p) _) as [[M3' E3'] lg3'] in C2 |- *.
  simpl in C1, C2. destruct C1 as [A1 [B1 _]]. destruct C2 as [A2 [B2 _]].
  (* row facts for the swapped, divided matrices *)
  assert (SW : forall (X Y : mat) w', meq p w' X Y ->
            meq p w' (apply_rop (RSwap i k) X) (apply_rop (RSwap i k) Y)).
  { intros X Y w' HXY a b Ha Hb. simpl. unfold swap_rows.
    destruct (Nat.eqb a i); [|destruct (Nat.eqb a k)]; apply HXY; lia. }
  assert (S1 := SW _ _ _ HM). assert (S2 := SW _ _ _ HE).
  assert (Hv : apply_rop (RSwap i k) (eM s1) k c == apply_rop (RSwap i k) (eM s2) k c)
    by (apply S1; lia).
  assert (DV : forall (X Y : mat) w', meq p w' X Y ->
            meq p w' (apply_rop (RDiv k (apply_rop (RSwap i k) (eM s1) k c)) X)
                     (apply_rop (RDiv k (apply_rop (RSwap i k) (eM s2) k c)) Y)).
  { intros X Y w' HXY a b Ha Hb. simpl. unfold div_row.
    destruct (Nat.eqb a k); rewrite (HXY a b Ha Hb); [rewrite Hv|]; reflexivity. }
  assert (D1 := DV _ _ _ S1). assert (D2 := DV _ _ _ S2).
  split; [|split; [|split; [reflexivity|simpl; rewrite Hp; reflexivity]]]; simpl.
  - intros a b Ha Hb. rewrite (A1 a b), (A2 a b).
    destruct (in_dec Nat.eq_dec a (seq 0 p)); [|apply D1; lia].
    destruct (Nat.eq_dec a k); [apply D1; lia|].
    rewrite (D1 a b Ha Hb), (D1 a c Ha Hc), (D1 k b ltac:(lia) Hb). reflexivity.
  - intros a b Ha Hb. rewrite (B1 a b), (B2 a b).
    destruct (in_dec Nat.eq_dec a (seq 0 p)); [|apply D2; lia].
    destruct (Nat.eq_dec a k); [apply D2; lia|].
    rewrite (D2 a b Ha Hb), (D1 a c Ha Hc), (D2 k b ltac:(lia) Hb). reflexivity.
Qed.

Lemma eliminate_ext : forall p n fuel c s1 s2, (c + fuel <= n)%nat -> st_eq p (S n) s1 s2 ->
  st_eq p (S n) (eliminate p fuel c s1) (eliminate p fuel c s2).
Proof.
  intros p n fuel. induction fuel as [|f IH]; intros c s1 s2 Hc H; simpl; [exact H|].
  apply IH; [lia|]. apply col_step_ext; [lia|exact H].
Qed.

Lemma assign_ext : forall pl j (tb1 tb2 x1 x2 : vec),
  (forall h, (h < length pl)%nat -> tb1 (j + h)%nat == tb2 (j + h)%nat) ->
  (forall b, x1 b == x2 b) -> forall b, assign pl j tb1 x1 b == assign pl j tb2 x2 b.
Proof.
  induction pl as [|c pl IH]; intros j tb1 tb2 x1 x2 Ht Hx b; simpl; [apply Hx|].
  apply IH.
  - intros h Hh. replace (S j + h)%nat with (j + S h)%nat by lia. apply Ht. simpl. lia.
  - intros b'. destruct (Nat.eqb b' c); [|apply Hx].
    rewrite <- (Nat.add_0_r j) at 1 2. apply Ht. simpl. lia.
Qed.

Definition res_eq (p n : nat) (r1 r2 : result) : Prop :=
  match r1, r2 with
  | Solved x1, Solved x2 => forall b, x1 b == x2 b
  | Refused u1, Refused u2 => veq p u1 u2
  | _, _ => False
  end.

Lemma forallb_ext_in : forall {X} (f g : X -> bool) l,
  (forall x, In x l -> f x = g x) -> forallb f l = forallb g l.
Proof.
  intros X f g l H. induction l as [|x l IH]; simpl; [reflexivity|].
  rewrite (H x (or_introl eq_refl)). f_equal. apply IH. intros y Hy. apply H. right. exact Hy.
Qed.

Theorem solve_ext : forall p n (A1 A2 : mat) (t1 t2 : vec),
  meq p n A1 A2 -> veq p t1 t2 -> res_eq p n (solve p n A1 t1) (solve p n A2 t2).
Proof.
  intros p n A1 A2 t1 t2 HA Ht.
  assert (H0 : st_eq p (S n) (init n A1 t1) (init n A2 t2)).
  { split; [|split; [intros; reflexivity|split; reflexivity]].
    intros a b Ha Hb. simpl. unfold aug. destruct (Nat.ltb_spec b n).
    - apply HA; lia.
    - apply Ht; lia. }
  pose proof (eliminate_ext p n n 0 _ _ ltac:(lia) H0) as [HM [HE [Hk Hp]]].
  fold (run_elim p n A1 t1) in HM, HE, Hk, Hp. fold (run_elim p n A2 t2) in HM, HE, Hk, Hp.
  destruct (run_inv p n A1 t1) as [[_ [Hkp [Hlen _]]] _].
  unfold solve. fold (run_elim p n A1 t1). fold (run_elim p n A2 t2).
  rewrite (find_ext (bad_row n (eM (run_elim p n A1 t1))) (bad_row n (eM (run_elim p n A2 t2)))).
  2:{ intros i Hi. apply in_seq in Hi. unfold bad_row, zero_rowb.
      rewrite (nzb_m _ _ (HM i n ltac:(lia) ltac:(lia))). f_equal.
      apply forallb_ext_in. intros b Hb. apply in_seq in Hb.
      apply Qeq0_bool_m. apply HM; lia. }
  destruct (find (bad_row n (eM (run_elim p n A2 t2))) (seq 0 p)) as [i|] eqn:Hf; simpl.
  - apply find_some in Hf. destruct Hf as [Hi _]. apply in_seq in Hi.
    intros b Hb. apply HE; lia.
  - rewrite <- Hp. apply assign_ext; [|intros; reflexivity].
    intros h Hh. simpl. apply HM; lia.
Qed.

(* ------------------------------------------------------------------ *)
(* RMA-C6.6k: ordered form constructor and legacy API correspondence   *)
(* ------------------------------------------------------------------ *)

(* query_basis(forms,d): rows are the C6.1 coefficient rows row(H) (the
   lexicographic, doubled off-diagonal _flatten); same solver D66.2. *)
Definition rowsB (d : nat) (basis : list mat) : mat := fun a b => row d (nth a basis Ozero) b.

Fixpoint qb_select (d : nat) (fs : list mat) (basis : list mat) : list mat :=
  match fs with
  | [] => basis
  | H :: rest =>
      match solve (sdim d) (length basis) (tr (rowsB d basis)) (row d H) with
      | Refused _ => qb_select d rest (basis ++ [H])
      | Solved _ => qb_select d rest basis
      end
  end.

Fixpoint qb_decoder (d : nat) (fs : list mat) (basis : list mat) : option (list vec) :=
  match fs with
  | [] => Some []
  | H :: rest =>
      match solve (sdim d) (length basis) (tr (rowsB d basis)) (row d H) with
      | Solved c => match qb_decoder d rest basis with
                    | Some l => Some (c :: l) | None => None end
      | Refused _ => None
      end
  end.

Definition query_basis (d : nat) (Hl : list mat) : option (list mat * list vec) :=
  let basis := qb_select d Hl [] in
  match qb_decoder d Hl basis with Some dec => Some (basis, dec) | None => None end.

Definition form_certificate (d : nat) (Hl : list mat) : option cert :=
  construct (length Hl) (sdim d) (Wof d Hl).

Lemma map_nth_ids : forall (Hl : list mat), map (fun i => nth i Hl Ozero) (seq 0 (length Hl)) = Hl.
Proof.
  intros Hl. rewrite (map_nth_seq (fun x : mat => x) Hl Ozero). apply map_id.
Qed.

Lemma rowsB_selB : forall d Hl sel a b, (a < length sel)%nat ->
  rowsB d (map (fun i => nth i Hl Ozero) sel) a b = selB (Wof d Hl) sel a b.
Proof.
  intros d Hl sel a b Ha. unfold rowsB, selB, Wof.
  rewrite (nth_indep _ Ozero (nth 0%nat Hl Ozero)) by (rewrite length_map; exact Ha).
  rewrite (map_nth (fun i => nth i Hl Ozero)). reflexivity.
Qed.

Lemma qb_greedy : forall d Hl rows sel lg,
  qb_select d (map (fun i => nth i Hl Ozero) rows) (map (fun i => nth i Hl Ozero) sel)
  = map (fun i => nth i Hl Ozero) (fst (greedy (sdim d) (Wof d Hl) rows sel lg)).
Proof.
  intros d Hl rows. induction rows as [|i rows IH]; intros sel lg; simpl; [reflexivity|].
  rewrite length_map.
  pose proof (solve_ext (sdim d) (length sel)
                (tr (rowsB d (map (fun i0 => nth i0 Hl Ozero) sel))) (tr (selB (Wof d Hl) sel))
                (row d (nth i Hl Ozero)) (rowv (Wof d Hl) i)) as E.
  destruct (solve (sdim d) (length sel) (tr (rowsB d (map (fun i0 => nth i0 Hl Ozero) sel)))
              (row d (nth i Hl Ozero))) as [x1|u1];
  destruct (solve (sdim d) (length sel) (tr (selB (Wof d Hl) sel)) (rowv (Wof d Hl) i))
    as [x2|u2];
  try (exfalso; apply E; [intros b a Hb Ha; unfold tr; rewrite rowsB_selB by exact Ha;
                          reflexivity|intros b Hb; reflexivity]).
  - apply IH.
  - replace (map (fun i0 => nth i0 Hl Ozero) sel ++ [nth i Hl Ozero])
      with (map (fun i0 => nth i0 Hl Ozero) (sel ++ [i])) by (rewrite map_app; reflexivity).
    apply IH.
Qed.

Lemma qb_decoder_spec : forall d fs basis dec, qb_decoder d fs basis = Some dec ->
  length dec = length fs /\
  forall i, (i < length fs)%nat ->
    solve (sdim d) (length basis) (tr (rowsB d basis)) (row d (nth i fs Ozero))
    = Solved (nth i dec vzero).
Proof.
  intros d fs basis. induction fs as [|H fs IH]; intros dec Hd; simpl in Hd.
  - injection Hd as <-. split; [reflexivity|]. intros i Hi. simpl in Hi. lia.
  - destruct (solve (sdim d) (length basis) (tr (rowsB d basis)) (row d H)) as [c|u] eqn:Hs;
      [|discriminate].
    destruct (qb_decoder d fs basis) as [l|] eqn:Hl; [|discriminate]. injection Hd as <-.
    destruct (IH l eq_refl) as [L1 L2]. split; [simpl; lia|].
    intros [|i] Hi; simpl; [exact Hs|]. apply L2. simpl in Hi. lia.
Qed.

Lemma qb_decoder_some : forall d fs basis,
  (forall i, (i < length fs)%nat ->
     exists c, solve (sdim d) (length basis) (tr (rowsB d basis)) (row d (nth i fs Ozero))
               = Solved c) ->
  exists dec, qb_decoder d fs basis = Some dec.
Proof.
  intros d fs basis. induction fs as [|H fs IH]; intros Hall; simpl; [eexists; reflexivity|].
  destruct (Hall 0%nat ltac:(simpl; lia)) as [c Hc]. simpl in Hc. rewrite Hc.
  destruct IH as [l Hl]; [intros i Hi; apply (Hall (S i)); simpl; lia|]. rewrite Hl.
  eexists; reflexivity.
Qed.

Lemma Lloop_entries : forall s r B W rows L lg L' lg', NoDup rows ->
  Lloop s r B W rows L lg = Some (L', lg') ->
  (forall a, ~ In a rows -> forall h, L' a h = L a h)
  /\ (forall i, In i rows -> exists c, solve s r (tr B) (rowv W i) = Solved c
                                       /\ forall h, L' i h = c h).
Proof.
  intros s r B W rows. induction rows as [|i rows IH]; intros L lg L' lg' Hnd HL; simpl in HL.
  - injection HL as <- <-. split; [auto|intros; contradiction].
  - inversion Hnd as [|i' rows' Hi Hnd']; subst.
    destruct (solve s r (tr B) (rowv W i)) as [c|u] eqn:Hs; [|discriminate].
    destruct (IH _ _ L' lg' Hnd' HL) as [U V]. split.
    + intros a Ha h. rewrite (U a (fun H => Ha (or_intror H)) h).
      destruct (Nat.eqb_spec a i) as [->|]; [exfalso; apply Ha; left; reflexivity|reflexivity].
    + intros i' [<-|Hin]; [|apply V; exact Hin].
      exists c. split; [exact Hs|]. intros h. rewrite (U i Hi h), Nat.eqb_refl. reflexivity.
Qed.

Theorem rma_c6_6k_form_constructor_a : forall d (Hl : list mat),
  let m := length Hl in
  let W := Wof d Hl in
  let sel := select m (sdim d) W in
  exists c basis dec,
    form_certificate d Hl = Some c /\ query_basis d Hl = Some (basis, dec)
    /\ cr c = length sel /\ cB c = selB W sel /\ cR c = selR sel
    /\ basis = map (fun i => nth i Hl Ozero) sel
    /\ length dec = m
    /\ (forall i h, (i < m)%nat -> nth i dec vzero h == cL c i h).
Proof.
  intros d Hl m W sel.
  destruct (construct_spec m (sdim d) W) as [c [Hc [Hr [HB [HR _]]]]].
  fold sel in Hr, HB, HR.
  assert (Hbasis : qb_select d Hl [] = map (fun i => nth i Hl Ozero) sel).
  { rewrite <- (map_nth_ids Hl) at 1. change (@nil mat) with (map (fun i => nth i Hl Ozero) []).
    rewrite (qb_greedy d Hl (seq 0 (length Hl)) [] []). reflexivity. }
  (* the decoder loop of construct *)
  assert (HL : exists lg', Lloop (sdim d) (length sel) (selB W sel) W (seq 0 m) Ozero
                             (snd (greedy (sdim d) W (seq 0 m) [] [])) = Some (cL c, lg')).
  { unfold construct in Hc. fold (select m (sdim d) W) in Hc. fold sel in Hc.
    destruct (Lloop _ _ _ _ _ _ _) as [[L lg1]|] eqn:HLl in Hc; [|discriminate].
    destruct (Jloop _ _ _ _ _ _) as [[J lg2]|] in Hc; [|discriminate].
    injection Hc as <-. exists lg1. exact HLl. }
  destruct HL as [lg' HL].
  destruct (Lloop_entries _ _ _ _ _ _ _ _ _ (seq_NoDup m 0) HL) as [_ HE].
  assert (Hsol : forall i, (i < m)%nat ->
            exists c', solve (sdim d) (length (qb_select d Hl [])) (tr (rowsB d (qb_select d Hl [])))
                         (row d (nth i Hl Ozero)) = Solved c'
                       /\ forall h, c' h == cL c i h).
  { intros i Hi. destruct (HE i (proj2 (in_seq m 0 i) ltac:(lia))) as [c0 [Hs Hc0]].
    rewrite Hbasis.
    pose proof (solve_ext (sdim d) (length sel)
                  (tr (rowsB d (map (fun i0 => nth i0 Hl Ozero) sel))) (tr (selB W sel))
                  (row d (nth i Hl Ozero)) (rowv W i)) as E.
    rewrite length_map.
    destruct (solve (sdim d) (length sel) (tr (rowsB d (map (fun i0 => nth i0 Hl Ozero) sel)))
                (row d (nth i Hl Ozero))) as [x1|u1].
    - exists x1. split; [reflexivity|]. rewrite Hs in E. intros h. rewrite Hc0.
      apply E; [intros b a Hb Ha; unfold tr; rewrite rowsB_selB by exact Ha; reflexivity|
                intros b Hb; reflexivity].
    - exfalso. rewrite Hs in E.
      apply E; [intros b a Hb Ha; unfold tr; rewrite rowsB_selB by exact Ha; reflexivity|
                intros b Hb; reflexivity]. }
  destruct (qb_decoder_some d Hl (qb_select d Hl [])) as [dec Hdec].
  { intros i Hi. destruct (Hsol i Hi) as [c' [Hs _]]. exists c'. exact Hs. }
  destruct (qb_decoder_spec d Hl _ dec Hdec) as [Hlen Hnth].
  exists c, (qb_select d Hl []), dec.
  split; [exact Hc|]. split; [unfold query_basis; rewrite Hdec; reflexivity|].
  split; [exact Hr|]. split; [exact HB|]. split; [exact HR|]. split; [exact Hbasis|].
  split; [exact Hlen|].
  intros i h Hi. destruct (Hsol i Hi) as [c' [Hs Hc']].
  rewrite (Hnth i Hi) in Hs. injection Hs as ->. apply Hc'.
Qed.

Theorem rma_c6_6k_form_constructor_b : forall d (Hl : list mat) c,
  Forall (sym d) Hl -> form_certificate d Hl = Some c ->
  let sel := select (length Hl) (sdim d) (Wof d Hl) in
  forall z,
    (forall a, (a < cr c)%nat ->
       quad d (nth (nth a sel 0%nat) Hl Ozero) z == mv (sdim d) (cB c) (lift d z) a)
    /\ leq (vlist (length Hl) (mv (cr c) (cL c) (mv (sdim d) (cB c) (lift d z)))) (read d Hl z)
    /\ length (read d Hl z) = length Hl
    /\ (forall t (E F : mat),
          (forall z', In z' (Seeds d) ->
             veq (length Hl) (mv (sdim d) (Wof d Hl) (lift d z'))
                 (mv (sdim d) (mmul t F E) (lift d z'))) -> (cr c <= t)%nat).
Proof.
  intros d Hl c Hsym Hc sel z.
  destruct (construct_spec (length Hl) (sdim d) (Wof d Hl)) as [c' [Hc' [Hr [HB _]]]].
  unfold form_certificate in Hc. rewrite Hc in Hc'. injection Hc' as <-.
  fold sel in Hr, HB.
  destruct (rma_c6_6f_constructor (length Hl) (sdim d) (Wof d Hl))
    as [c2 [Hc2 [_ [_ [HW _]]]]].
  rewrite Hc in Hc2. injection Hc2 as <-.
  split; [|split; [|split]].
  - intros a Ha. rewrite HB. rewrite Hr in Ha.
    assert (Hin : (nth a sel 0%nat < length Hl)%nat).
    { destruct (rma_c6_6e_greedy_invariant (sdim d) (Wof d Hl) (length Hl))
        as [_ [_ [Hbel _]]]. apply Hbel. exact Ha. }
    rewrite (proj1 (rma_c6_1_quadratic_lift d _ z [] (proj1 (Forall_forall _ _) Hsym _
               (nth_In _ _ Hin)) (Forall_nil _))).
    unfold dot, mv, selB, Wof. apply sum_ext. intros; reflexivity.
  - apply rma_c6_2_linear_decode; [exact Hsym|exact HW].
  - apply read_length.
  - intros t E F Hz. exact (rma_c6_6f_seed_minimum d (length Hl) (Wof d Hl) c Hc t E F Hz).
Qed.
