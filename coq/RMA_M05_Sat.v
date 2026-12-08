(* SPDX-FileCopyrightText: 2026 Yaoharee Lahtee
   SPDX-License-Identifier: MIT
   RMA formal check, addendum M05 (docs/STATEMENTS_M05_M06.md):
   D56.4 membership and saturation as a fuelled Fixpoint, and the
   statements C14.5 (termination and certificate), C14.6A (finite
   provenance) and C14.6C (degenerate first sweep).  The basis
   constructor is the C6.6 `construct` of RMA_C66.v (proved there,
   C6.6e-f); membership is the D56.4 test (v*J)*B=v of RMA_M05.v.
   Exact Q only; every loop is structural recursion on a finite list
   or on the stated natural fuel.  Author: Yaoharee Lahtee. *)

From Coq Require Import QArith Qfield Lia List Bool Arith Setoid Morphisms.
From RMA Require Import RMA_M00_Base RMA_M00_Rank RMA_M04_Readout RMA_C66 RMA_M05.
Import ListNotations.
Open Scope Q_scope.

(* ------------------------------------------------------------------ *)
(* Row lists, the D56.4 membership test, certified right inverse       *)
(* ------------------------------------------------------------------ *)

(* A retained row with its provenance pair (path of edge indices into E,
   terminal required-row index). *)
Definition prow : Type := (vec * (list nat * nat))%type.
Definition pdef : prow := (vzero, ([], 0%nat)).

(* The finite row list read as a matrix: row i is the i-th listed row. *)
Definition rowsM (l : list prow) : mat := fun i c => fst (nth i l pdef) c.

(* D56.4: member(v,B,J) iff (v*J)*B = v, decided entrywise on Idx(s). *)
Definition memb (s r : nat) (v : vec) (B J : mat) : bool :=
  forallb (fun c => Qeq_bool (vm r (vm s v J) B c) (v c)) (seq 0 s).

Lemma memb_spec : forall s r v B J, memb s r v B J = true <-> member s r v B J.
Proof.
  intros s r v B J. unfold memb, member. rewrite forallb_forall. split.
  - intros H c Hc. apply Qeq_bool_iff. apply H. apply in_seq. lia.
  - intros H c Hc. apply in_seq in Hc. apply Qeq_bool_iff. apply H. lia.
Qed.

(* D56.4: "construct and check a new right inverse".  The C6.6
   constructor is run on the row list; the result is accepted only if it
   kept every row and B*J = I checks exactly; otherwise None
   (diagnostic failure). *)
Definition rinv (s : nat) (l : list prow) : option mat :=
  match construct (length l) s (rowsM l) with
  | None => None
  | Some c =>
      if Nat.eqb (cr c) (length l)
         && meqb (length l) (length l) (mmul s (rowsM l) (cJ c)) Iden
      then Some (cJ c) else None
  end.

Lemma rinv_spec : forall s l J, rinv s l = Some J ->
  meq (length l) (length l) (mmul s (rowsM l) J) Iden.
Proof.
  intros s l J H. unfold rinv in H.
  destruct (construct (length l) s (rowsM l)) as [c|]; [|discriminate].
  destruct (Nat.eqb (cr c) (length l)
            && meqb (length l) (length l) (mmul s (rowsM l) (cJ c)) Iden) eqn:Hb;
    [|discriminate].
  injection H as <-. apply andb_true_iff in Hb. apply meqb_spec. apply Hb.
Qed.

(* Row j of W is outside the span of rows 0..j-1. *)
Definition fresh (s : nat) (W : mat) (j : nat) : Prop :=
  forall c : vec, ~ veq s (mv j (tr (selB W (seq 0 j))) c) (rowv W j).

Lemma selB_seq : forall W n h b, (h < n)%nat -> selB W (seq 0 n) h b = W h b.
Proof. intros. unfold selB. rewrite seq_nth by lia. reflexivity. Qed.

(* The C6.6 greedy selection keeps every row of a list whose rows are
   each outside the span of the earlier rows. *)
Lemma greedy_full : forall s W k i lg,
  (forall j, (i <= j < i + k)%nat -> fresh s W j) ->
  fst (greedy s W (seq i k) (seq 0 i) lg) = seq 0 (i + k).
Proof.
  intros s W k. induction k as [|k IH]; intros i lg H.
  - simpl. rewrite Nat.add_0_r. reflexivity.
  - change (seq i (S k)) with (i :: seq (S i) k). simpl greedy.
    rewrite length_seq.
    destruct (solve s i (tr (selB W (seq 0 i))) (rowv W i)) as [c|u] eqn:Hs.
    + exfalso. apply (H i ltac:(lia) c).
      exact (proj1 (proj1 (rma_c6_6c_solver_success s i _ _) c Hs)).
    + rewrite <- seq_S. replace (i + S k)%nat with (S i + k)%nat by lia.
      apply IH. intros j Hj. apply H. lia.
Qed.

Lemma rinv_fresh : forall s l,
  (forall j, (j < length l)%nat -> fresh s (rowsM l) j) ->
  exists J, rinv s l = Some J.
Proof.
  intros s l H. set (n := length l) in *. set (W := rowsM l) in *.
  assert (Hsel : select n s W = seq 0 n).
  { unfold select. pose proof (greedy_full s W n 0 [] ltac:(intros; apply H; lia)) as G.
    simpl in G. exact G. }
  destruct (construct_spec n s W) as [c [Hc [Hr [HB [_ [_ [_ [_ [_ [HJ _]]]]]]]]]].
  cbv zeta in HJ. rewrite Hsel in Hr, HB, HJ. rewrite length_seq in Hr, HJ.
  exists (cJ c). unfold rinv. fold n W. rewrite Hc.
  replace (Nat.eqb (cr c) n) with true by (symmetry; apply Nat.eqb_eq; exact Hr).
  replace (meqb n n (mmul s W (cJ c)) Iden) with true; [reflexivity|].
  symmetry. apply meqb_spec. intros i j Hi Hj. rewrite <- (HJ i j ltac:(lia) ltac:(lia)).
  rewrite HB. unfold mmul. apply sum_ext. intros b _. rewrite selB_seq by exact Hi.
  reflexivity.
Qed.

(* A list with a right inverse has every row fresh. *)
Lemma fresh_of_rinv : forall s n (W J : mat), meq n n (mmul s W J) Iden ->
  forall j, (j < n)%nat -> fresh s W j.
Proof.
  intros s n W J HJ j Hj c Hc.
  assert (E1 : mmul s W J j j == 1).
  { rewrite (HJ j j Hj Hj). unfold Iden. rewrite Nat.eqb_refl. reflexivity. }
  assert (E0 : mmul s W J j j == 0).
  { unfold mmul.
    transitivity (sum s (fun b => sum j (fun h => c h * (W h b * J b j)))).
    { apply sum_ext. intros b Hb. rewrite <- (Hc b Hb). unfold mv, tr.
      rewrite <- sum_scal_r. apply sum_ext. intros h Hh. rewrite selB_seq by exact Hh. ring. }
    rewrite sum_swap. apply sum_zero. intros h Hh. rewrite sum_scal_l.
    fold (mmul s W J h j). rewrite (HJ h j ltac:(lia) Hj). unfold Iden.
    destruct (Nat.eqb_spec h j); [lia|ring]. }
  apply Q1_neq_0. rewrite <- E1. exact E0.
Qed.

(* A row in the span of B is a member (via C14.4). *)
Lemma span_member : forall s r (B J : mat) (v c : vec),
  meq r r (mmul s B J) Iden -> veq s v (vm r c B) -> member s r v B J.
Proof.
  intros s r B J v c HBJ Hv.
  destruct (rma_c14_4_membership_refusal s r B J HBJ) as [_ [Hfac _]].
  pose proof (Hfac v c Hv) as Hc. intros k Hk. rewrite (Hv k Hk).
  apply vm_compat; [symmetry; exact Hc|intros; reflexivity].
Qed.

Lemma nth_map_prow : forall (f : nat -> prow) l h, (h < length l)%nat ->
  nth h (map f l) pdef = f (nth h l 0%nat).
Proof.
  intros f l. induction l as [|x l IH]; intros h Hh; simpl in *; [lia|].
  destruct h; [reflexivity|]. apply IH. lia.
Qed.

Lemma rowsM_app1 : forall l x i b, (i < length l)%nat -> rowsM (l ++ [x]) i b = rowsM l i b.
Proof. intros. unfold rowsM. rewrite app_nth1 by exact H. reflexivity. Qed.

Lemma rowsM_app2 : forall l x b, rowsM (l ++ [x]) (length l) b = fst x b.
Proof. intros. unfold rowsM. rewrite app_nth2 by lia. rewrite Nat.sub_diag. reflexivity. Qed.

(* D56.4 insertion step: appending a non-member to a list with a checked
   right inverse yields a list on which the C6.6 constructor and check
   succeed (C6.6e: "appending a row outside its span preserves
   independence"). *)
Lemma rinv_app : forall s l (J : mat) (x : prow),
  meq (length l) (length l) (mmul s (rowsM l) J) Iden ->
  ~ member s (length l) (fst x) (rowsM l) J ->
  exists J', rinv s (l ++ [x]) = Some J'.
Proof.
  intros s l J x HJ Hnm. apply rinv_fresh. rewrite length_app. simpl length.
  intros j Hj c Hc.
  destruct (Nat.eq_dec j (length l)) as [->|Hne].
  - apply Hnm. apply (span_member s (length l) (rowsM l) J (fst x) c HJ).
    intros b Hb. transitivity (rowv (rowsM (l ++ [x])) (length l) b).
    { unfold rowv. rewrite rowsM_app2. reflexivity. }
    rewrite <- (Hc b Hb). unfold mv, vm, tr. apply sum_ext. intros h Hh.
    rewrite selB_seq by exact Hh. rewrite rowsM_app1 by exact Hh. ring.
  - apply (fresh_of_rinv s (length l) (rowsM l) J HJ j ltac:(lia) c).
    intros b Hb. transitivity (rowv (rowsM (l ++ [x])) j b).
    { rewrite <- (Hc b Hb). unfold mv, tr. apply sum_ext. intros h Hh.
      rewrite !selB_seq by exact Hh. rewrite rowsM_app1 by lia. reflexivity. }
    unfold rowv. rewrite rowsM_app1 by lia. reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* D56.4: the saturation algorithm                                     *)
(* ------------------------------------------------------------------ *)

Section Saturation.

(* Retained state: per-mode row lists with provenance, per-mode right
   inverses, insertion count, row-membership-test count. *)
Record sst := mkS { sR : nat -> list prow; sJ : nat -> mat; sins : nat; stest : nat }.

Definition upd {X : Type} (f : nat -> X) (a : nat) (x : X) : nat -> X :=
  fun b => if Nat.eqb b a then x else f b.

(* One snapshot row v of B_c on edge x=(a,k,c): u = v*T_k; if u is not a
   member of B_a, append it (provenance (x::path, index)), construct and
   check a new right inverse, count one insertion.  Every row is one
   membership test. *)
Definition step_row (s : nat) (TT : nat -> mat) (E : list (nat * nat * nat)) (x : nat) (o : option sst) (vr : prow) : option sst :=
  match o with
  | None => None
  | Some st =>
      let a := esrc E x in
      let u := vm s (fst vr) (TT (elab E x)) in
      let Ba := sR st a in
      if memb s (length Ba) u (rowsM Ba) (sJ st a)
      then Some (mkS (sR st) (sJ st) (sins st) (S (stest st)))
      else
        let Ba' := Ba ++ [(u, (x :: fst (snd vr), snd (snd vr)))] in
        match rinv s Ba' with
        | None => None
        | Some J' => Some (mkS (upd (sR st) a Ba') (upd (sJ st) a J')
                              (S (sins st)) (S (stest st)))
        end
  end.

(* One edge: the snapshot sR st c is taken once, before any row of the
   edge is processed (also when a = c). *)
Definition step_edge (s : nat) (TT : nat -> mat) (E : list (nat * nat * nat)) (o : option sst) (x : nat) : option sst :=
  match o with
  | None => None
  | Some st => fold_left ((step_row s TT E) x) (sR st (etgt E x)) (Some st)
  end.

(* One sweep traverses E in supplied order. *)
Definition sweep (s : nat) (TT : nat -> mat) (E : list (nat * nat * nat)) (st : sst) : option sst := fold_left (step_edge s TT E) (seq 0 (length E)) (Some st).

(* SatFail 0: fuel exhausted; 1: constructor/check failure;
   2: final certificate check failure. *)
Inductive sat_out : Type := SatOk (st : sst) (nsw : nat) | SatFail (code : nat).

Fixpoint sat_loop (s : nat) (TT : nat -> mat) (E : list (nat * nat * nat)) (fuel : nat) (st : sst) (nsw : nat) : sat_out :=
  match fuel with
  | O => SatFail 0
  | S f =>
      match (sweep s TT E) st with
      | None => SatFail 1
      | Some st' => if Nat.eqb (sins st') (sins st) then SatOk st' (S nsw)
                    else (sat_loop s TT E) f st' (S nsw)
      end
  end.

(* Initialization: rows selected greedily from W_a by the C6.6
   constructor, each with provenance (empty path, its row index). *)
Definition sel0 (s : nat) (w : nat -> nat) (Wm : nat -> mat) (a : nat) : list nat := select (w a) s (Wm a).
Definition rows0 (s : nat) (w : nat -> nat) (Wm : nat -> mat) (a : nat) : list prow := map (B:=prow) (fun i => (rowv (Wm a) i, ([], i))) ((sel0 s w Wm) a).
(* One C6.6 constructor call per mode on W_a; its right inverse is
   accepted only if it matches the selected rows and B*J = I checks. *)
Definition cinit (s : nat) (w : nat -> nat) (Wm : nat -> mat) (a : nat) : option mat :=
  match construct (w a) s (Wm a) with
  | None => None
  | Some c =>
      if Nat.eqb (cr c) (length ((rows0 s w Wm) a))
         && meqb (length ((rows0 s w Wm) a)) (length ((rows0 s w Wm) a)) (mmul s (rowsM ((rows0 s w Wm) a)) (cJ c)) Iden
      then Some (cJ c) else None
  end.
Definition J0 (s : nat) (w : nat -> nat) (Wm : nat -> mat) (a : nat) : mat := match (cinit s w Wm) a with Some J => J | None => Ozero end.
Definition init_ok (s : nat) (m : nat) (w : nat -> nat) (Wm : nat -> mat) : bool :=
  forallb (fun a => match (cinit s w Wm) a with Some _ => true | None => false end) (seq 0 m).

Fixpoint totn (n : nat) (R : nat -> list prow) : nat :=
  match n with O => O | S n' => (totn n' R + length (R n'))%nat end.
Definition R0 (s : nat) (m : nat) (w : nat -> nat) (Wm : nat -> mat) : nat := totn m (rows0 s w Wm).
Definition fuel0 (s : nat) (m : nat) (w : nat -> nat) (Wm : nat -> mat) : nat := (m * s - (R0 s m w Wm) + 1)%nat.
Definition st0 (s : nat) (w : nat -> nat) (Wm : nat -> mat) : sst := mkS (rows0 s w Wm) (J0 s w Wm) 0 0.

(* Certificate read from a state. *)
Definition rk (st : sst) (a : nat) : nat := length (sR st a).
Definition Bfin (st : sst) (a : nat) : mat := rowsM (sR st a).
Definition Lfin (s : nat) (Wm : nat -> mat) (st : sst) (a : nat) : mat := mmul s (Wm a) (sJ st a).
Definition Dfin (s : nat) (TT : nat -> mat) (E : list (nat * nat * nat)) (st : sst) (x : nat) : mat :=
  mmul s (mmul s (Bfin st (etgt E x)) (TT (elab E x))) (sJ st (esrc E x)).

Definition final_check (s : nat) (TT : nat -> mat) (E : list (nat * nat * nat)) (m : nat) (w : nat -> nat) (Wm : nat -> mat) (st : sst) : bool :=
  forallb (fun a => meqb (rk st a) (rk st a) (mmul s (Bfin st a) (sJ st a)) Iden
                    && meqb (w a) s (Wm a) (mmul (rk st a) ((Lfin s Wm) st a) (Bfin st a))) (seq 0 m)
  && forallb (fun x => meqb (rk st (etgt E x)) s (mmul s (Bfin st (etgt E x)) (TT (elab E x)))
                            (mmul (rk st (esrc E x)) ((Dfin s TT E) st x) (Bfin st (esrc E x))))
             (seq 0 (length E)).

Definition saturate (s : nat) (TT : nat -> mat) (E : list (nat * nat * nat)) (m : nat) (w : nat -> nat) (Wm : nat -> mat) : sat_out :=
  if (init_ok s m w Wm) then
    match (sat_loop s TT E) (fuel0 s m w Wm) (st0 s w Wm) 0 with
    | SatOk st n => if (final_check s TT E m w Wm) st then SatOk st n else SatFail 2
    | SatFail k => SatFail k
    end
  else SatFail 1.

(* ------------------------------------------------------------------ *)
(* Invariants                                                          *)
(* ------------------------------------------------------------------ *)


(* Provenance of a retained row of mode a, path length at most n. *)
Definition prov (s : nat) (TT : nat -> mat) (E : list (nat * nat * nat)) (w : nat -> nat) (Wm : nat -> mat) (a : nat) (vr : prow) (n : nat) : Prop :=
  legal E a (fst (snd vr))
  /\ (snd (snd vr) < w (endm E a (fst (snd vr))))%nat
  /\ (length (fst (snd vr)) <= n)%nat
  /\ veq s (fst vr) (fun c => mmul s (Wm (endm E a (fst (snd vr))))
                                    (Vp s TT E (fst (snd vr))) (snd (snd vr)) c).

Lemma prov_mono : forall (s : nat) (TT : nat -> mat) (E : list (nat * nat * nat)) (w : nat -> nat) (Wm : nat -> mat),
  forall a vr n n', (prov s TT E w Wm) a vr n -> (n <= n')%nat -> (prov s TT E w Wm) a vr n'.
Proof.
  intros s TT E w Wm. intros a vr n n' [H1 [H2 [H3 H4]]] Hn. repeat split; auto. lia. Qed.

Definition INV (s : nat) (TT : nat -> mat) (E : list (nat * nat * nat)) (m : nat) (w : nat -> nat) (Wm : nat -> mat) (st : sst) : Prop :=
  (forall a, (a < m)%nat -> meq (rk st a) (rk st a) (mmul s (Bfin st a) (sJ st a)) Iden)
  /\ (forall a, (a < m)%nat -> exists ext, sR st a = (rows0 s w Wm) a ++ ext)
  /\ totn m (sR st) = ((R0 s m w Wm) + sins st)%nat
  /\ (forall a vr, (a < m)%nat -> In vr (sR st a) -> (prov s TT E w Wm) a vr (sins st)).

Definition FINAL (s : nat) (TT : nat -> mat) (E : list (nat * nat * nat)) (st : sst) : Prop :=
  forall x, (x < length E)%nat -> forall vr, In vr (sR st (etgt E x)) ->
    member s (rk st (esrc E x)) (vm s (fst vr) (TT (elab E x)))
           (Bfin st (esrc E x)) (sJ st (esrc E x)).

Lemma totn_upd_out : forall n R a l, (n <= a)%nat -> totn n (upd R a l) = totn n R.
Proof.
  induction n as [|n IH]; intros R a l Ha; simpl; [reflexivity|].
  rewrite IH by lia. unfold upd. destruct (Nat.eqb_spec n a); [lia|reflexivity].
Qed.

Lemma totn_upd : forall n R a l, (a < n)%nat ->
  (totn n (upd R a l) + length (R a) = totn n R + length l)%nat.
Proof.
  induction n as [|n IH]; intros R a l Ha; [lia|]. simpl.
  unfold upd at 2. destruct (Nat.eqb_spec n a) as [->|Hne].
  - rewrite totn_upd_out by lia. lia.
  - specialize (IH R a l ltac:(lia)). lia.
Qed.

Lemma totn_le : forall (s : nat),
  forall n R, (forall a, (a < n)%nat -> (length (R a) <= s)%nat) ->
  (totn n R <= n * s)%nat.
Proof.
  intros s.
  induction n as [|n IH]; intros R H; simpl; [lia|].
  specialize (IH R (fun a Ha => H a ltac:(lia))). specialize (H n ltac:(lia)). lia.
Qed.

Lemma rk_le : forall (s : nat) (TT : nat -> mat) (E : list (nat * nat * nat)) (m : nat) (w : nat -> nat) (Wm : nat -> mat),
  forall st a, (INV s TT E m w Wm) st -> (a < m)%nat -> (rk st a <= s)%nat.
Proof.
  intros s TT E m w Wm. intros st a [HB _] Ha. exact (rank_bound _ s _ _ (HB a Ha)). Qed.

Lemma sins_le : forall (s : nat) (TT : nat -> mat) (E : list (nat * nat * nat)) (m : nat) (w : nat -> nat) (Wm : nat -> mat),
  forall st, (INV s TT E m w Wm) st -> ((R0 s m w Wm) + sins st <= m * s)%nat.
Proof.
  intros s TT E m w Wm.
  intros st Hi. pose proof Hi as [_ [_ [HT _]]]. rewrite <- HT.
  apply (totn_le s). intros a Ha. exact ((rk_le s TT E m w Wm) st a Hi Ha).
Qed.

(* Inserted row: provenance (x::path, index). *)
Lemma prov_insert : forall (s : nat) (TT : nat -> mat) (E : list (nat * nat * nat)) (w : nat -> nat) (Wm : nat -> mat),
  forall x vr n, (x < length E)%nat ->
  (prov s TT E w Wm) (etgt E x) vr n ->
  (prov s TT E w Wm) (esrc E x) (vm s (fst vr) (TT (elab E x)), (x :: fst (snd vr), snd (snd vr))) (S n).
Proof.
  intros s TT E w Wm.
  intros x [v [p j]] n Hx [Hl [Hj [Hn Hv]]]. unfold prov. simpl in *.
  split; [split; [exact Hx|split; [reflexivity|exact Hl]]|].
  split; [exact Hj|]. split; [lia|].
  intros c Hc. rewrite <- mmul_assoc_pt. unfold vm, mmul at 1.
  apply sum_ext. intros c' Hc'. rewrite (Hv c' Hc'). reflexivity.
Qed.

Lemma step_row_ok : forall (s : nat) (TT : nat -> mat) (E : list (nat * nat * nat)) (m : nat) (w : nat -> nat) (Wm : nat -> mat) (HE : forall x, (x < length E)%nat -> (esrc E x < m)%nat /\ (etgt E x < m)%nat),
  forall x st vr, (x < length E)%nat -> (INV s TT E m w Wm) st ->
  (prov s TT E w Wm) (etgt E x) vr (sins st) ->
  exists st', (step_row s TT E) x (Some st) vr = Some st' /\ (INV s TT E m w Wm) st'
   /\ stest st' = S (stest st)
   /\ ((sins st' = sins st /\ sR st' = sR st /\ sJ st' = sJ st
        /\ member s (rk st (esrc E x)) (vm s (fst vr) (TT (elab E x)))
                  (Bfin st (esrc E x)) (sJ st (esrc E x)))
       \/ sins st' = S (sins st)).
Proof.
  intros s TT E m w Wm HE.
  intros x st vr Hx Hi Hp. pose proof Hi as [HB [HP [HT HV]]].
  destruct (HE x Hx) as [Ha Hc].
  set (a := esrc E x) in *. set (u := vm s (fst vr) (TT (elab E x))).
  unfold step_row. cbv zeta. fold a u.
  destruct (memb s (length (sR st a)) u (rowsM (sR st a)) (sJ st a)) eqn:Hm.
  - eexists. split; [reflexivity|]. split; [exact Hi|]. split; [reflexivity|].
    left. simpl. repeat split. apply memb_spec. exact Hm.
  - assert (Hnm : ~ member s (length (sR st a)) u (rowsM (sR st a)) (sJ st a)).
    { intro H. apply memb_spec in H. congruence. }
    set (nr := (u, (x :: fst (snd vr), snd (snd vr)))).
    destruct (rinv_app s (sR st a) (sJ st a) nr (HB a Ha) Hnm) as [J' HJ'].
    match goal with |- context [rinv s ?l] => replace (rinv s l) with (Some J') by (symmetry; exact HJ') end.
    eexists. split; [reflexivity|]. split; [|split; [reflexivity|right; reflexivity]].
    unfold INV, rk, Bfin. simpl. split; [|split; [|split]].
    + intros b Hb. unfold upd. destruct (Nat.eqb_spec b a) as [->|]; [|apply HB; exact Hb].
      exact (rinv_spec s _ _ HJ').
    + intros b Hb. unfold upd. destruct (Nat.eqb_spec b a) as [->|]; [|apply HP; exact Hb].
      destruct (HP a Ha) as [ext Hext]. exists (ext ++ [nr]). rewrite Hext, app_assoc. reflexivity.
    + pose proof (totn_upd m (sR st) a (sR st a ++ [nr]) Ha) as Hu.
      rewrite length_app in Hu. simpl in Hu. rewrite HT in Hu. lia.
    + intros b vr' Hb Hin. unfold upd in Hin. destruct (Nat.eqb_spec b a) as [->|].
      * apply in_app_or in Hin. destruct Hin as [Hin|[<-|[]]].
        -- apply ((prov_mono s TT E w Wm) _ _ (sins st)); [apply HV; assumption|lia].
        -- apply ((prov_insert s TT E w Wm) x vr (sins st) Hx Hp).
      * apply ((prov_mono s TT E w Wm) _ _ (sins st)); [apply HV; assumption|lia].
Qed.

Lemma fold_rows_ok : forall (s : nat) (TT : nat -> mat) (E : list (nat * nat * nat)) (m : nat) (w : nat -> nat) (Wm : nat -> mat) (HE : forall x, (x < length E)%nat -> (esrc E x < m)%nat /\ (etgt E x < m)%nat),
  forall x snap st, (x < length E)%nat -> (INV s TT E m w Wm) st ->
  (forall vr, In vr snap -> (prov s TT E w Wm) (etgt E x) vr (sins st)) ->
  exists st', fold_left ((step_row s TT E) x) snap (Some st) = Some st' /\ (INV s TT E m w Wm) st'
   /\ (sins st <= sins st')%nat /\ stest st' = (stest st + length snap)%nat
   /\ (sins st' = sins st -> sR st' = sR st /\ sJ st' = sJ st
        /\ forall vr, In vr snap ->
             member s (rk st (esrc E x)) (vm s (fst vr) (TT (elab E x)))
                    (Bfin st (esrc E x)) (sJ st (esrc E x))).
Proof.
  intros s TT E m w Wm HE.
  intros x snap. induction snap as [|vr snap IH]; intros st Hx Hi Hp.
  - exists st. simpl. split; [reflexivity|]. split; [exact Hi|]. split; [lia|].
    split; [lia|]. intros _. split; [reflexivity|]. split; [reflexivity|]. intros vr [].
  - destruct ((step_row_ok s TT E m w Wm HE) x st vr Hx Hi (Hp vr (or_introl eq_refl)))
      as [st1 [H1 [Hi1 [Ht1 Hor]]]].
    assert (Hle1 : (sins st <= sins st1)%nat) by (destruct Hor as [[Hq _]|Hq]; rewrite Hq; lia).
    destruct (IH st1 Hx Hi1 (fun vr' Hin => (prov_mono s TT E w Wm) _ _ _ _ (Hp vr' (or_intror Hin)) Hle1))
      as [st' [H2 [Hi2 [Hle2 [Ht2 Hno]]]]].
    exists st'. cbn [fold_left]. rewrite H1. split; [exact H2|]. split; [exact Hi2|].
    split; [lia|]. split; [rewrite Ht2, Ht1; simpl; lia|].
    intros Heq. destruct Hor as [[Hs1 [HR1 [HJ1 Hm1]]]|Hs1]; [|lia].
    destruct (Hno ltac:(lia)) as [HR2 [HJ2 Hm2]].
    split; [congruence|]. split; [congruence|].
    intros vr' [<-|Hin]; [exact Hm1|].
    pose proof (Hm2 vr' Hin) as Hm. unfold rk, Bfin in *. rewrite HR1, HJ1 in Hm. exact Hm.
Qed.

Lemma fold_edges_ok : forall (s : nat) (TT : nat -> mat) (E : list (nat * nat * nat)) (m : nat) (w : nat -> nat) (Wm : nat -> mat) (HE : forall x, (x < length E)%nat -> (esrc E x < m)%nat /\ (etgt E x < m)%nat),
  forall xs st, (forall x, In x xs -> (x < length E)%nat) -> (INV s TT E m w Wm) st ->
  exists st', fold_left (step_edge s TT E) xs (Some st) = Some st' /\ (INV s TT E m w Wm) st'
   /\ (sins st <= sins st')%nat /\ (stest st' <= stest st + length xs * s)%nat
   /\ (sins st' = sins st -> sR st' = sR st /\ sJ st' = sJ st
        /\ forall x, In x xs -> forall vr, In vr (sR st (etgt E x)) ->
             member s (rk st (esrc E x)) (vm s (fst vr) (TT (elab E x)))
                    (Bfin st (esrc E x)) (sJ st (esrc E x))).
Proof.
  intros s TT E m w Wm HE.
  intros xs. induction xs as [|x xs IH]; intros st Hxs Hi.
  - exists st. simpl. split; [reflexivity|]. split; [exact Hi|]. split; [lia|].
    split; [lia|]. intros _. split; [reflexivity|]. split; [reflexivity|]. intros x [].
  - assert (Hx : (x < length E)%nat) by (apply Hxs; left; reflexivity).
    destruct (HE x Hx) as [_ Hc]. pose proof Hi as [_ [_ [_ HV]]].
    destruct ((fold_rows_ok s TT E m w Wm HE) x (sR st (etgt E x)) st Hx Hi (fun vr Hin => HV _ vr Hc Hin))
      as [st1 [H1 [Hi1 [Hle1 [Ht1 Hno1]]]]].
    pose proof ((rk_le s TT E m w Wm) st (etgt E x) Hi Hc) as Hsnap. unfold rk in Hsnap.
    destruct (IH st1 (fun y Hy => Hxs y (or_intror Hy)) Hi1)
      as [st' [H2 [Hi2 [Hle2 [Ht2 Hno2]]]]].
    exists st'. cbn [fold_left]. change ((step_edge s TT E) (Some st) x) with (fold_left ((step_row s TT E) x) (sR st (etgt E x)) (Some st)). rewrite H1. split; [exact H2|]. split; [exact Hi2|].
    split; [lia|]. split; [change (length (x :: xs)) with (S (length xs)); rewrite Nat.mul_succ_l; lia|].
    intros Heq. destruct (Hno1 ltac:(lia)) as [HR1 [HJ1 Hm1]].
    destruct (Hno2 ltac:(lia)) as [HR2 [HJ2 Hm2]].
    split; [congruence|]. split; [congruence|].
    intros y [<-|Hy] vr Hin; [exact (Hm1 vr Hin)|].
    rewrite <- HR1 in Hin. pose proof (Hm2 y Hy vr Hin) as Hm.
    unfold rk, Bfin in *. rewrite HR1, HJ1 in Hm. exact Hm.
Qed.

Lemma sweep_ok : forall (s : nat) (TT : nat -> mat) (E : list (nat * nat * nat)) (m : nat) (w : nat -> nat) (Wm : nat -> mat) (HE : forall x, (x < length E)%nat -> (esrc E x < m)%nat /\ (etgt E x < m)%nat),
  forall st, (INV s TT E m w Wm) st ->
  exists st', (sweep s TT E) st = Some st' /\ (INV s TT E m w Wm) st'
   /\ (sins st <= sins st')%nat /\ (stest st' <= stest st + length E * s)%nat
   /\ (sins st' = sins st -> sR st' = sR st /\ sJ st' = sJ st /\ (FINAL s TT E) st').
Proof.
  intros s TT E m w Wm HE.
  intros st Hi.
  destruct ((fold_edges_ok s TT E m w Wm HE) (seq 0 (length E)) st (fun x Hx => proj2 (proj1 (in_seq _ _ _) Hx)) Hi)
    as [st' [H1 [Hi1 [Hle [Ht Hno]]]]].
  rewrite length_seq in Ht. exists st'. unfold sweep. rewrite H1.
  split; [reflexivity|]. split; [exact Hi1|]. split; [exact Hle|]. split; [exact Ht|].
  intros Heq. destruct (Hno Heq) as [HR [HJ Hm]].
  split; [exact HR|]. split; [exact HJ|].
  intros x Hx vr Hin. unfold rk, Bfin. rewrite HR, HJ. rewrite HR in Hin.
  apply (Hm x (proj2 (in_seq (length E) 0 x) ltac:(lia)) vr Hin).
Qed.

Lemma loop_ok : forall (s : nat) (TT : nat -> mat) (E : list (nat * nat * nat)) (m : nat) (w : nat -> nat) (Wm : nat -> mat) (HE : forall x, (x < length E)%nat -> (esrc E x < m)%nat /\ (etgt E x < m)%nat),
  forall f st nsw, (INV s TT E m w Wm) st -> (m * s - (R0 s m w Wm) < sins st + f)%nat ->
  exists st' nsw', (sat_loop s TT E) f st nsw = SatOk st' nsw' /\ (INV s TT E m w Wm) st' /\ (FINAL s TT E) st'
   /\ (nsw < nsw')%nat /\ (nsw' <= nsw + f)%nat
   /\ (nsw' - nsw <= sins st' - sins st + 1)%nat /\ (sins st <= sins st')%nat
   /\ (stest st' <= stest st + (nsw' - nsw) * (length E * s))%nat.
Proof.
  intros s TT E m w Wm HE.
  induction f as [|f IH]; intros st nsw Hi Hf.
  - exfalso. pose proof ((sins_le s TT E m w Wm) st Hi). lia.
  - destruct ((sweep_ok s TT E m w Wm HE) st Hi) as [st1 [H1 [Hi1 [Hle1 [Ht1 Hno1]]]]].
    simpl. rewrite H1. destruct (Nat.eqb_spec (sins st1) (sins st)) as [Heq|Hne].
    + destruct (Hno1 Heq) as [_ [_ HF]]. exists st1, (S nsw).
      split; [reflexivity|]. split; [exact Hi1|]. split; [exact HF|].
      split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
      replace (S nsw - nsw)%nat with 1%nat by lia. lia.
    + destruct (IH st1 (S nsw) Hi1 ltac:(lia))
        as [st' [nsw' [H2 [Hi2 [HF2 [Hlt2 [Hle2 [Hsw2 [Hins2 Ht2]]]]]]]]].
      exists st', nsw'. split; [exact H2|]. split; [exact Hi2|]. split; [exact HF2|].
      split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
      replace (nsw' - nsw)%nat with (S (nsw' - S nsw)) by lia. nia.
Qed.

(* ------------------------------------------------------------------ *)
(* Initialization                                                      *)
(* ------------------------------------------------------------------ *)

Lemma rows0_len : forall (s : nat) (w : nat -> nat) (Wm : nat -> mat),
  forall a, length ((rows0 s w Wm) a) = length ((sel0 s w Wm) a).
Proof.
  intros s w Wm. intros. unfold rows0. apply length_map. Qed.

Lemma rows0_mat : forall (s : nat) (w : nat -> nat) (Wm : nat -> mat),
  forall a h b, (h < length ((sel0 s w Wm) a))%nat ->
  rowsM ((rows0 s w Wm) a) h b = selB (Wm a) ((sel0 s w Wm) a) h b.
Proof.
  intros s w Wm.
  intros a h b Hh. unfold rowsM, rows0. rewrite nth_map_prow by exact Hh. reflexivity.
Qed.

Lemma sel0_below : forall (s : nat) (w : nat -> nat) (Wm : nat -> mat),
  forall a, below (w a) ((sel0 s w Wm) a).
Proof.
  intros s w Wm.
  intros a. destruct (rma_c6_6e_greedy_invariant s (Wm a) (w a)) as [_ [_ [Hb _]]]. exact Hb.
Qed.

Lemma cinit_ok : forall (s : nat) (w : nat -> nat) (Wm : nat -> mat),
  forall a, exists J, (cinit s w Wm) a = Some J
  /\ meq (length ((rows0 s w Wm) a)) (length ((rows0 s w Wm) a)) (mmul s (rowsM ((rows0 s w Wm) a)) J) Iden.
Proof.
  intros s w Wm.
  intros a. destruct (construct_spec (w a) s (Wm a)) as [c [Hc [Hr [HB [_ [_ [_ [_ [_ [HJ _]]]]]]]]]].
  cbv zeta in Hr, HB, HJ. fold (sel0 a) in Hr, HB, HJ.
  assert (HJ' : meq (length ((rows0 s w Wm) a)) (length ((rows0 s w Wm) a)) (mmul s (rowsM ((rows0 s w Wm) a)) (cJ c)) Iden).
  { rewrite (rows0_len s w Wm). intros i k Hi Hk. rewrite <- (HJ i k Hi Hk). rewrite HB.
    unfold mmul. apply sum_ext. intros b _. rewrite (rows0_mat s w Wm) by exact Hi. reflexivity. }
  exists (cJ c). split; [|exact HJ'].
  unfold cinit. rewrite Hc. rewrite Hr, (rows0_len s w Wm), Nat.eqb_refl. rewrite <- (rows0_len s w Wm).
  replace (meqb (length ((rows0 s w Wm) a)) (length ((rows0 s w Wm) a)) (mmul s (rowsM ((rows0 s w Wm) a)) (cJ c)) Iden)
    with true by (symmetry; apply meqb_spec; exact HJ'). reflexivity.
Qed.

Lemma init_ok_true : forall (s : nat) (m : nat) (w : nat -> nat) (Wm : nat -> mat),
  (init_ok s m w Wm) = true.
Proof.
  intros s m w Wm.
  unfold init_ok. apply forallb_forall. intros a _.
  destruct ((cinit_ok s w Wm) a) as [J [HJ _]]. rewrite HJ. reflexivity.
Qed.

Lemma INV0 : forall (s : nat) (TT : nat -> mat) (E : list (nat * nat * nat)) (m : nat) (w : nat -> nat) (Wm : nat -> mat),
  (INV s TT E m w Wm) (st0 s w Wm).
Proof.
  intros s TT E m w Wm.
  unfold INV, st0, rk, Bfin. simpl. split; [|split; [|split]].
  - intros a _. unfold J0. destruct ((cinit_ok s w Wm) a) as [J [HJ HJ']]. rewrite HJ. exact HJ'.
  - intros a _. exists []. rewrite app_nil_r. reflexivity.
  - unfold R0. lia.
  - intros a vr _ Hin. unfold rows0 in Hin. apply in_map_iff in Hin.
    destruct Hin as [i [<- Hi]]. apply In_nth with (d := 0%nat) in Hi.
    destruct Hi as [k [Hk Hki]]. pose proof ((sel0_below s w Wm) a k Hk) as Hlt. rewrite Hki in Hlt.
    unfold prov. simpl. split; [exact I|]. split; [exact Hlt|]. split; [lia|].
    intros c Hc. rewrite (mmul_I_r (w a) s (Wm a) i c Hlt Hc). reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* Certificate from the final no-insertion sweep                       *)
(* ------------------------------------------------------------------ *)

Lemma obs_rows_member : forall (s : nat) (TT : nat -> mat) (E : list (nat * nat * nat)) (m : nat) (w : nat -> nat) (Wm : nat -> mat),
  forall st a i, (INV s TT E m w Wm) st -> (a < m)%nat -> (i < w a)%nat ->
  member s (rk st a) (fun c => Wm a i c) (Bfin st a) (sJ st a).
Proof.
  intros s TT E m w Wm.
  intros st a i Hi Ha Hia. pose proof Hi as [HB [HP _]].
  destruct (construct_spec (w a) s (Wm a)) as [c [_ [Hr [HBc [_ [_ [_ [HW _]]]]]]]].
  cbv zeta in Hr, HBc, HW. fold (sel0 a) in Hr, HBc, HW.
  destruct (HP a Ha) as [ext Hext].
  set (r0 := length ((sel0 s w Wm) a)) in *.
  apply (span_member s (rk st a) (Bfin st a) (sJ st a) _
           (fun h => if Nat.ltb h r0 then cL c i h else 0) (HB a Ha)).
  intros b Hb. simpl. rewrite (HW i b Hia Hb).
  unfold vm, rk, Bfin. rewrite Hext, length_app, (rows0_len s w Wm). fold r0.
  rewrite sum_split.
  rewrite (sum_zero (length ext)) by (intros j _; rewrite (proj2 (Nat.ltb_ge (r0 + j) r0) ltac:(lia)); ring).
  rewrite Qplus_0_r. unfold mmul. apply sum_ext. intros h Hh.
  rewrite (proj2 (Nat.ltb_lt h r0) Hh). rewrite HBc. unfold rowsM.
  rewrite app_nth1 by (rewrite (rows0_len s w Wm); exact Hh).
  change (fst (nth h ((rows0 s w Wm) a) pdef) b) with (rowsM ((rows0 s w Wm) a) h b). rewrite (rows0_mat s w Wm) by exact Hh. reflexivity.
Qed.

Lemma cert_ok : forall (s : nat) (TT : nat -> mat) (E : list (nat * nat * nat)) (m : nat) (w : nat -> nat) (Wm : nat -> mat) (HE : forall x, (x < length E)%nat -> (esrc E x < m)%nat /\ (etgt E x < m)%nat),
  forall st, (INV s TT E m w Wm) st -> (FINAL s TT E) st ->
  (forall a, (a < m)%nat -> BASIS s (rk st) (Bfin st) (sJ st) a)
  /\ (forall a, (a < m)%nat -> OBS s (rk st) w (Bfin st) ((Lfin s Wm) st) Wm a)
  /\ (forall x, (x < length E)%nat -> EDGE s TT E (rk st) (Bfin st) ((Dfin s TT E) st) x).
Proof.
  intros s TT E m w Wm HE.
  intros st Hi HF. pose proof Hi as [HB _]. split; [|split].
  - intros a Ha. exact (HB a Ha).
  - intros a Ha. unfold OBS, Lfin.
    destruct (rma_c14_4_membership_refusal s (rk st a) (Bfin st a) (sJ st a) (HB a Ha))
      as [_ [_ [_ HC]]].
    apply (proj2 (HC (w a) (Wm a))). intros i Hia. apply (obs_rows_member s TT E m w Wm); assumption.
  - intros x Hx. destruct (HE x Hx) as [Ha Hc]. unfold EDGE, Dfin.
    destruct (rma_c14_4_membership_refusal s (rk st (esrc E x)) (Bfin st (esrc E x))
                (sJ st (esrc E x)) (HB _ Ha)) as [_ [_ [_ HC]]].
    apply (proj2 (HC (rk st (etgt E x)) (mmul s (Bfin st (etgt E x)) (TT (elab E x))))).
    intros i Hii. exact (HF x Hx (nth i (sR st (etgt E x)) pdef) (nth_In _ _ Hii)).
Qed.

Lemma final_check_true : forall (s : nat) (TT : nat -> mat) (E : list (nat * nat * nat)) (m : nat) (w : nat -> nat) (Wm : nat -> mat) (HE : forall x, (x < length E)%nat -> (esrc E x < m)%nat /\ (etgt E x < m)%nat),
  forall st, (INV s TT E m w Wm) st -> (FINAL s TT E) st -> (final_check s TT E m w Wm) st = true.
Proof.
  intros s TT E m w Wm HE.
  intros st Hi HF. destruct ((cert_ok s TT E m w Wm HE) st Hi HF) as [HB [HO HE']].
  unfold final_check. apply andb_true_intro. split; apply forallb_forall; intros y Hy;
    apply in_seq in Hy.
  - apply andb_true_intro. split; apply meqb_spec; [apply HB|apply HO]; lia.
  - apply meqb_spec. apply HE'. lia.
Qed.

(* ------------------------------------------------------------------ *)
(* Generic C14.5, C14.6A, C14.6C                                      *)
(* ------------------------------------------------------------------ *)

Theorem c14_5_generic :
  forall (s : nat) (TT : nat -> mat) (E : list (nat * nat * nat)) (m : nat) (w : nat -> nat) (Wm : nat -> mat) (HE : forall x, (x < length E)%nat -> (esrc E x < m)%nat /\ (etgt E x < m)%nat),
  exists st nsw, (saturate s TT E m w Wm) = SatOk st nsw /\ (INV s TT E m w Wm) st /\ (FINAL s TT E) st
   /\ (sins st <= m * s - (R0 s m w Wm))%nat
   /\ (1 <= nsw)%nat /\ (nsw <= m * s - (R0 s m w Wm) + 1)%nat /\ (nsw <= sins st + 1)%nat
   /\ (stest st <= length E * s * (m * s - (R0 s m w Wm) + 1))%nat.
Proof.
  intros s TT E m w Wm HE.
  destruct ((loop_ok s TT E m w Wm HE) (fuel0 s m w Wm) (st0 s w Wm) 0 (INV0 s TT E m w Wm) ltac:(unfold fuel0, st0; simpl; lia))
    as [st [nsw [H1 [Hi [HF [Hlt [Hle [Hsw [_ Ht]]]]]]]]].
  exists st, nsw. unfold saturate. rewrite (init_ok_true s m w Wm), H1, ((final_check_true s TT E m w Wm HE) st Hi HF).
  split; [reflexivity|]. split; [exact Hi|]. split; [exact HF|].
  pose proof ((sins_le s TT E m w Wm) st Hi) as Hs. unfold st0, fuel0 in *. simpl in *.
  split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
  rewrite Nat.sub_0_r in Ht. rewrite Nat.mul_comm.
  apply (Nat.le_trans _ _ _ Ht). apply Nat.mul_le_mono_r. lia.
Qed.

Lemma saturate_inv : forall (s : nat) (TT : nat -> mat) (E : list (nat * nat * nat)) (m : nat) (w : nat -> nat) (Wm : nat -> mat) (HE : forall x, (x < length E)%nat -> (esrc E x < m)%nat /\ (etgt E x < m)%nat),
  forall st nsw, (saturate s TT E m w Wm) = SatOk st nsw ->
  (INV s TT E m w Wm) st /\ (FINAL s TT E) st /\ (sins st <= m * s - (R0 s m w Wm))%nat
  /\ (1 <= nsw)%nat /\ (nsw <= m * s - (R0 s m w Wm) + 1)%nat /\ (nsw <= sins st + 1)%nat
  /\ (stest st <= length E * s * (m * s - (R0 s m w Wm) + 1))%nat.
Proof.
  intros s TT E m w Wm HE.
  intros st nsw H. destruct (c14_5_generic s TT E m w Wm HE) as [st' [nsw' [H' Hrest]]].
  rewrite H in H'. injection H' as -> ->. exact Hrest.
Qed.

Definition ppath (st : sst) (a i : nat) : list nat := fst (snd (nth i (sR st a) pdef)).
Definition pidx (st : sst) (a i : nat) : nat := snd (snd (nth i (sR st a) pdef)).

Theorem c14_6A_generic : forall (s : nat) (TT : nat -> mat) (E : list (nat * nat * nat)) (m : nat) (w : nat -> nat) (Wm : nat -> mat) (HE : forall x, (x < length E)%nat -> (esrc E x < m)%nat /\ (etgt E x < m)%nat),
  forall st nsw, (saturate s TT E m w Wm) = SatOk st nsw ->
  forall a, (a < m)%nat ->
    provenance s TT E w Wm (rk st a) (Bfin st a) a (ppath st a) (pidx st a)
    /\ (forall i, (i < rk st a)%nat -> (length (ppath st a i) <= sins st)%nat)
    /\ (forall i, (i < length ((rows0 s w Wm) a))%nat -> ppath st a i = [] /\ (i < rk st a)%nat).
Proof.
  intros s TT E m w Wm HE.
  intros st nsw H a Ha. destruct ((saturate_inv s TT E m w Wm HE) st nsw H) as [Hi _].
  pose proof Hi as [_ [HP [_ HV]]]. split; [|split].
  - intros i Hii. destruct (HV a _ Ha (nth_In _ pdef Hii)) as [Hl [Hj [_ Hv]]].
    split; [exact Hl|]. split; [exact Hj|]. intros c Hc. exact (Hv c Hc).
  - intros i Hii. destruct (HV a _ Ha (nth_In _ pdef Hii)) as [_ [_ [Hn _]]]. exact Hn.
  - intros i Hii. destruct (HP a Ha) as [ext Hext]. unfold ppath, rk. rewrite Hext.
    rewrite app_nth1 by exact Hii. rewrite length_app. split; [|lia].
    unfold rows0. rewrite (rows0_len s w Wm) in Hii. rewrite nth_map_prow by exact Hii. reflexivity.
Qed.

Lemma fold_edges_empty : forall (s : nat) (TT : nat -> mat) (E : list (nat * nat * nat)),
  forall xs st, (forall x, In x xs -> sR st (etgt E x) = []) ->
  fold_left (step_edge s TT E) xs (Some st) = Some st.
Proof.
  intros s TT E.
  intros xs. induction xs as [|x xs IH]; intros st H; [reflexivity|].
  cbn [fold_left]. change ((step_edge s TT E) (Some st) x) with (fold_left ((step_row s TT E) x) (sR st (etgt E x)) (Some st)).
  rewrite (H x (or_introl eq_refl)). apply IH. intros y Hy. apply H. right. exact Hy.
Qed.

(* If no edge target holds an initial row, the first sweep inserts
   nothing and saturation returns the initial state after one sweep. *)
Lemma first_sweep_empty : forall (s : nat) (TT : nat -> mat) (E : list (nat * nat * nat)) (m : nat) (w : nat -> nat) (Wm : nat -> mat) (HE : forall x, (x < length E)%nat -> (esrc E x < m)%nat /\ (etgt E x < m)%nat),
  (forall x, (x < length E)%nat -> (rows0 s w Wm) (etgt E x) = []) ->
  (saturate s TT E m w Wm) = SatOk (st0 s w Wm) 1.
Proof.
  intros s TT E m w Wm HE.
  intros H.
  assert (Hsw : (sweep s TT E) (st0 s w Wm) = Some (st0 s w Wm)).
  { unfold sweep. apply (fold_edges_empty s TT E). intros x Hx. apply in_seq in Hx. apply H. lia. }
  assert (HF : (FINAL s TT E) (st0 s w Wm)).
  { intros x Hx vr Hin. simpl in Hin. rewrite (H x Hx) in Hin. destruct Hin. }
  unfold saturate. rewrite (init_ok_true s m w Wm).
  unfold fuel0. rewrite Nat.add_1_r. simpl sat_loop. rewrite Hsw, Nat.eqb_refl.
  rewrite ((final_check_true s TT E m w Wm HE) (st0 s w Wm) (INV0 s TT E m w Wm) HF). reflexivity.
Qed.

Theorem c14_6C_generic :
  forall (s : nat) (TT : nat -> mat) (E : list (nat * nat * nat)) (m : nat) (w : nat -> nat) (Wm : nat -> mat) (HE : forall x, (x < length E)%nat -> (esrc E x < m)%nat /\ (etgt E x < m)%nat),
  ((forall a, (a < m)%nat -> forall i c, (i < w a)%nat -> (c < s)%nat -> Wm a i c == 0) ->
     (saturate s TT E m w Wm) = SatOk (st0 s w Wm) 1 /\ sins (st0 s w Wm) = 0%nat /\ (forall a, (a < m)%nat -> rk (st0 s w Wm) a = 0%nat))
  /\ (E = [] -> (saturate s TT E m w Wm) = SatOk (st0 s w Wm) 1 /\ (forall a, sR (st0 s w Wm) a = (rows0 s w Wm) a)).
Proof.
  intros s TT E m w Wm HE.
  split.
  - intros HW0.
    assert (Hz : forall a, (a < m)%nat -> (rows0 s w Wm) a = []).
    { intros a Ha. destruct ((rows0 s w Wm) a) as [|vr l] eqn:Hr; [reflexivity|exfalso].
      pose proof (INV0 s TT E m w Wm) as [HB _]. specialize (HB a Ha). unfold rk, Bfin, st0 in HB. simpl in HB.
      rewrite Hr in HB. simpl length in HB.
      assert (H00 := HB 0%nat 0%nat ltac:(lia) ltac:(lia)).
      assert (Hl : (0 < length ((sel0 s w Wm) a))%nat) by (rewrite <- (rows0_len s w Wm), Hr; simpl; lia).
      apply Q1_neq_0. unfold Iden in H00. simpl in H00. rewrite <- H00.
      unfold mmul. apply sum_zero. intros b Hb.
      rewrite <- Hr. rewrite (rows0_mat s w Wm) by exact Hl. unfold selB.
      rewrite (HW0 a Ha _ b ((sel0_below s w Wm) a 0%nat Hl) Hb). ring. }
    split; [|split; [reflexivity|]].
    + apply (first_sweep_empty s TT E m w Wm HE). intros x Hx. apply Hz. apply (HE x Hx).
    + intros a Ha. unfold rk, st0. simpl. rewrite (Hz a Ha). reflexivity.
  - intros HE0. split; [|reflexivity].
    apply (first_sweep_empty s TT E m w Wm HE). intros x Hx. rewrite HE0 in Hx. simpl in Hx. lia.
Qed.

(* C14.7 discharged on the actual output: the provenance hypothesis of
   rma_c14_7_minimal_space is supplied by C14.6A. *)
Theorem c14_7_on_output_generic : forall (s : nat) (TT : nat -> mat) (E : list (nat * nat * nat)) (m : nat) (w : nat -> nat) (Wm : nat -> mat) (HE : forall x, (x < length E)%nat -> (esrc E x < m)%nat /\ (etgt E x < m)%nat),
  forall st nsw, (saturate s TT E m w Wm) = SatOk st nsw ->
  forall (t : nat -> nat) (Qm Km Fm : nat -> mat) a, (a < m)%nat ->
  (forall c, (c < m)%nat -> meq (w c) s (Wm c) (mmul (t c) (Km c) (Qm c))) ->
  (forall x, (x < length E)%nat -> EDGE s TT E t Qm Fm x) ->
  (rk st a <= t a)%nat.
Proof.
  intros s TT E m w Wm HE.
  intros st nsw H t Qm Km Fm a Ha HW HF.
  destruct ((saturate_inv s TT E m w Wm HE) st nsw H) as [Hi _]. pose proof Hi as [HB _].
  destruct ((c14_6A_generic s TT E m w Wm HE) st nsw H a Ha) as [Hprov _].
  exact (proj2 (rma_c14_7_minimal_space s TT E m (rk st) w t (Bfin st) (sJ st) Wm Qm Km Fm a
                  (ppath st a) (pidx st a) Ha HE (HB a Ha) Hprov HW HF)).
Qed.

End Saturation.

(* ------------------------------------------------------------------ *)
(* Quadratic-carrier statements: s = d(d+1)/2, T_k = T(A_k) (D56.2)    *)
(* ------------------------------------------------------------------ *)

(* RMA-C14.5: D56.4 returns a certificate; insertions <= m*s-R0;
   sweeps <= m*s-R0+1; edge-sweep membership tests
   <= length(E)*s*(m*s-R0+1); BASIS, OBS, EDGE; initial rows kept. *)
Theorem rma_c14_5_saturation : forall d (As : nat -> mat) (E : list (nat * nat * nat))
    m (w : nat -> nat) (Wm : nat -> mat),
  (forall x, (x < length E)%nat -> (esrc E x < m)%nat /\ (etgt E x < m)%nat) ->
  let s := sdim d in
  let TT := Tk d As in
  exists st nsw, saturate s TT E m w Wm = SatOk st nsw
   /\ (sins st <= m * s - R0 s m w Wm)%nat
   /\ (1 <= nsw)%nat /\ (nsw <= m * s - R0 s m w Wm + 1)%nat
   /\ (stest st <= length E * s * (m * s - R0 s m w Wm + 1))%nat
   /\ (forall a, (a < m)%nat -> BASIS s (rk st) (Bfin st) (sJ st) a)
   /\ (forall a, (a < m)%nat -> OBS s (rk st) w (Bfin st) (Lfin s Wm st) Wm a)
   /\ (forall x, (x < length E)%nat -> EDGE s TT E (rk st) (Bfin st) (Dfin s TT E st) x)
   /\ (forall a, (a < m)%nat -> exists ext, sR st a = rows0 s w Wm a ++ ext)
   /\ (forall a, (a < m)%nat -> (rk st a <= s)%nat).
Proof.
  intros d As E m w Wm HE s TT.
  destruct (c14_5_generic s TT E m w Wm HE)
    as [st [nsw [H [Hi [HF [Hs [H1 [Hn [_ Ht]]]]]]]]].
  destruct (cert_ok s TT E m w Wm HE st Hi HF) as [HB [HO HEd]].
  exists st, nsw. split; [exact H|]. split; [exact Hs|]. split; [exact H1|].
  split; [exact Hn|]. split; [exact Ht|]. split; [exact HB|]. split; [exact HO|].
  split; [exact HEd|]. split; [apply (proj1 (proj2 Hi))|].
  intros a Ha. exact (rk_le s TT E m w Wm st a Hi Ha).
Qed.

(* RMA-C14.6 Statement A: every returned row of B_a equals w*V(path) for
   a legal path from a and a row index of W at its endpoint, with
   length(path) <= Nins (the actual insertion count); initial rows have
   the empty path. *)
Theorem rma_c14_6A_provenance : forall d (As : nat -> mat) (E : list (nat * nat * nat))
    m (w : nat -> nat) (Wm : nat -> mat),
  (forall x, (x < length E)%nat -> (esrc E x < m)%nat /\ (etgt E x < m)%nat) ->
  let s := sdim d in
  let TT := Tk d As in
  forall st nsw, saturate s TT E m w Wm = SatOk st nsw ->
  forall a, (a < m)%nat ->
    provenance s TT E w Wm (rk st a) (Bfin st a) a (ppath st a) (pidx st a)
    /\ (forall i, (i < rk st a)%nat -> (length (ppath st a i) <= sins st)%nat)
    /\ (forall i, (i < length (rows0 s w Wm a))%nat -> ppath st a i = [] /\ (i < rk st a)%nat).
Proof. intros d As E m w Wm HE s TT. apply c14_6A_generic. exact HE. Qed.

(* RMA-C14.6 Statement C. *)
Theorem rma_c14_6C_degenerate : forall d (As : nat -> mat) (E : list (nat * nat * nat))
    m (w : nat -> nat) (Wm : nat -> mat),
  (forall x, (x < length E)%nat -> (esrc E x < m)%nat /\ (etgt E x < m)%nat) ->
  let s := sdim d in
  let TT := Tk d As in
  ((forall a, (a < m)%nat -> forall i c, (i < w a)%nat -> (c < s)%nat -> Wm a i c == 0) ->
     saturate s TT E m w Wm = SatOk (st0 s w Wm) 1 /\ sins (st0 s w Wm) = 0%nat
     /\ (forall a, (a < m)%nat -> rk (st0 s w Wm) a = 0%nat))
  /\ (E = [] -> saturate s TT E m w Wm = SatOk (st0 s w Wm) 1
               /\ (forall a, sR (st0 s w Wm) a = rows0 s w Wm a)).
Proof. intros d As E m w Wm HE s TT. apply c14_6C_generic. exact HE. Qed.

(* RMA-C14.7 applied to the actual D56.4 output (its C14.6A hypothesis is
   now supplied by rma_c14_6A_provenance). *)
Theorem rma_c14_7_on_output : forall d (As : nat -> mat) (E : list (nat * nat * nat))
    m (w : nat -> nat) (Wm : nat -> mat),
  (forall x, (x < length E)%nat -> (esrc E x < m)%nat /\ (etgt E x < m)%nat) ->
  let s := sdim d in
  let TT := Tk d As in
  forall st nsw, saturate s TT E m w Wm = SatOk st nsw ->
  forall (t : nat -> nat) (Qm Km Fm : nat -> mat) a, (a < m)%nat ->
  (forall c, (c < m)%nat -> meq (w c) s (Wm c) (mmul (t c) (Km c) (Qm c))) ->
  (forall x, (x < length E)%nat -> EDGE s TT E t Qm Fm x) ->
  (rk st a <= t a)%nat.
Proof. intros d As E m w Wm HE s TT. apply c14_7_on_output_generic. exact HE. Qed.

(* Executable witness (exact Q, computed by the kernel): d=2, one mode,
   one self-edge with the coordinate swap A=[[0,1],[1,0]], W_0 = row of
   z0^2.  Sweep 1 inserts the row of z1^2 (snapshot rule: the inserted
   row is not re-scanned in the same edge); sweep 2 inserts nothing. *)
Definition Aswap : mat := mkm [[0; 1]; [1; 0]].
Definition Wz0 : mat := mkm [[1; 0; 0]].

Example c14_5_witness :
  match saturate (sdim 2) (Tk 2 (fun _ => Aswap)) [(0%nat, 0%nat, 0%nat)] 1 (fun _ => 1%nat)
                 (fun _ => Wz0) with
  | SatOk st n => Nat.eqb n 2 && Nat.eqb (sins st) 1 && Nat.eqb (rk st 0) 2
                  && Nat.eqb (stest st) 3
                  && veqb 3 (rowv (Bfin st 0) 1) (mkv [0; 0; 1])
  | SatFail _ => false
  end = true.
Proof. vm_compute. reflexivity. Qed.
