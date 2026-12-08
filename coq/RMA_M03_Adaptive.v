(* SPDX-FileCopyrightText: 2026 Yaoharee Lahtee
   SPDX-License-Identifier: LicenseRef-Research
   RMA formal check, milestone M03:
   RMA-C10 finite adaptive matrix fields (supplied selector),
   RMA-C12 finite quotient admission.
   Author: Yaoharee Lahtee. *)

From Coq Require Import QArith Qfield Lia List Bool Arith Setoid Morphisms.
From RMA Require Import RMA_M00_Base RMA_M01_Scalar RMA_M02_Compose.
Import ListNotations.
Open Scope Q_scope.

(* ------------------------------------------------------------------ *)
(* Supporting facts on run                                             *)
(* ------------------------------------------------------------------ *)

Lemma run_eq_refl : forall d x, run_eq d x x.
Proof. intros d x. split; [reflexivity|apply leq_refl]. Qed.

Lemma run_eq_sym : forall d x y, run_eq d x y -> run_eq d y x.
Proof. intros d x y [H1 H2]. split; [symmetry; exact H1|apply leq_sym; exact H2]. Qed.

Lemma run_eq_trans : forall d x y w, run_eq d x y -> run_eq d y w -> run_eq d x w.
Proof.
  intros d x y w [H1 H2] [H3 H4]. split.
  - rewrite H1. exact H3.
  - eapply leq_trans; eassumption.
Qed.

Lemma run_compat : forall d p p' z z' T T',
  E2 d p p' -> veq d z z' -> leq T T' -> run_eq d (run d p z T) (run d p' z' T').
Proof.
  intros d p p' z z' T T' [HA HH] Hz HT. unfold run. split; simpl.
  - apply mv_compat; assumption.
  - apply leq_app; [exact HT|]. apply read_m; assumption.
Qed.

Lemma fold_left_star : forall d w q,
  E2 d (fold_left (star d) w q) (star d q (fold_left (star d) w unit)).
Proof.
  intros d w. induction w as [|p w IH]; intros q; simpl.
  - apply E2_sym. apply (proj2 (rma_c1_3_identity d q)).
  - eapply E2_trans; [apply IH|].
    eapply E2_trans; [apply rma_c1_2_assoc|].
    apply star_E2; [apply E2_refl|].
    eapply E2_trans; [|apply E2_sym; apply IH].
    apply star_E2; [|apply E2_refl].
    apply E2_sym. apply (proj1 (rma_c1_3_identity d p)).
Qed.

(* ------------------------------------------------------------------ *)
(* RMA-C10: execution under a supplied deterministic selector          *)
(* ------------------------------------------------------------------ *)

(* execute(contexts,z,T) = (endpoint, Tape, executed operator word). *)
Fixpoint execute (d : nat) {Ctx : Type} (select : vec -> list Q -> Ctx -> op)
    (cs : list Ctx) (z : vec) (T : list Q) : vec * list Q * list op :=
  match cs with
  | [] => (z, T, [])
  | c :: cs' =>
      let p := select z T c in
      let r := run d p z T in
      match execute d select cs' (fst r) (snd r) with
      | (z2, T2, w) => (z2, T2, p :: w)
      end
  end.

Definition ex_state {A B C : Type} (x : A * B * C) : A := fst (fst x).
Definition ex_tape {A B C : Type} (x : A * B * C) : B := snd (fst x).
Definition ex_word {A B C : Type} (x : A * B * C) : C := snd x.

Theorem rma_c10_1_replay : forall d {Ctx : Type} (select : vec -> list Q -> Ctx -> op)
    (cs : list Ctx) (z : vec) (T : list Q),
  run_eq d (run d (fold d (ex_word (execute d select cs z T))) z T)
           (ex_state (execute d select cs z T), ex_tape (execute d select cs z T)).
Proof.
  intros d Ctx select cs. induction cs as [|c cs IH]; intros z T.
  - simpl. unfold fold. simpl. unfold run. split; simpl.
    + apply mv_I.
    + rewrite app_nil_r. apply leq_refl.
  - cbn [execute]. set (p := select z T c).
    specialize (IH (fst (run d p z T)) (snd (run d p z T))).
    destruct (execute d select cs (fst (run d p z T)) (snd (run d p z T)))
      as [[z2 T2] w] eqn:Ex.
    unfold ex_word, ex_state, ex_tape in *. simpl in IH |- *.
    unfold fold in *. simpl fold_left.
    eapply run_eq_trans.
    { apply run_compat; [apply fold_left_star|reflexivity|apply leq_refl]. }
    eapply run_eq_trans.
    { apply rma_c1_1_compose_run. }
    eapply run_eq_trans; [|exact IH].
    apply run_compat; [apply E2_refl| |].
    + unfold run, star, unit. simpl.
      transitivity (mv d (opA p) (mv d Iden z)).
      * apply mv_mmul.
      * apply mv_compat; [reflexivity|apply mv_I].
    + unfold run, star, unit. simpl. apply leq_app; [apply leq_refl|].
      apply read_m; [|reflexivity].
      unfold pull_list. apply mleq_map_id. intros H _. apply pull_Iden.
Qed.

(* Prefix quantities state_i, tape_i, op_i and suffix_i of RMA-C10.2. *)
Definition state_i d {Ctx} select (cs : list Ctx) z T i : vec :=
  ex_state (execute d select (firstn i cs) z T).
Definition tape_i d {Ctx} select (cs : list Ctx) z T i : list Q :=
  ex_tape (execute d select (firstn i cs) z T).

Fixpoint suffix_i d {Ctx} (select : vec -> list Q -> Ctx -> op) (cs : list Ctx) z T i
    : list Q :=
  match i with
  | O => []
  | S i' =>
      suffix_i d select cs z T i'
      ++ match nth_error cs i' with
         | Some c =>
             read d (forms (select (state_i d select cs z T i') (tape_i d select cs z T i') c))
                  (state_i d select cs z T i')
         | None => []
         end
  end.

Lemma execute_app : forall d {Ctx} (select : vec -> list Q -> Ctx -> op) C D z T,
  execute d select (C ++ D) z T =
  match execute d select C z T with
  | (z1, T1, w1) =>
      match execute d select D z1 T1 with
      | (z2, T2, w2) => (z2, T2, w1 ++ w2)
      end
  end.
Proof.
  intros d Ctx select C. induction C as [|c C IH]; intros D z T.
  - simpl. destruct (execute d select D z T) as [[z2 T2] w2]. reflexivity.
  - cbn [execute app]. rewrite IH.
    destruct (execute d select C (fst (run d (select z T c) z T)) (snd (run d (select z T c) z T)))
      as [[z1 T1] w1].
    destruct (execute d select D z1 T1) as [[z2 T2] w2]. reflexivity.
Qed.

Lemma firstn_S_nth : forall {A} (l : list A) i c,
  nth_error l i = Some c -> firstn (S i) l = firstn i l ++ [c].
Proof.
  intros A l. induction l as [|x l IH]; intros i c H.
  - destruct i; discriminate.
  - destruct i as [|i]; simpl in *.
    + injection H as ->. reflexivity.
    + rewrite (IH i c H). reflexivity.
Qed.

Theorem rma_c10_2_tape_prefix : forall d {Ctx} (select : vec -> list Q -> Ctx -> op)
    (cs : list Ctx) (z : vec) (T : list Q) i,
  (i <= length cs)%nat ->
  tape_i d select cs z T i = T ++ suffix_i d select cs z T i
  /\ (length (tape_i d select cs z T i) >= length T)%nat
  /\ firstn (length T) (tape_i d select cs z T i) = T.
Proof.
  intros d Ctx select cs z T i Hi.
  assert (Hmain : tape_i d select cs z T i = T ++ suffix_i d select cs z T i).
  { induction i as [|i IH].
    - unfold tape_i. simpl. rewrite app_nil_r. reflexivity.
    - assert (Hlt : (i < length cs)%nat) by lia.
      destruct (nth_error cs i) as [c|] eqn:Hn.
      2:{ apply nth_error_None in Hn. lia. }
      simpl suffix_i. rewrite Hn.
      rewrite app_assoc, <- IH by lia.
      unfold tape_i, state_i. rewrite (firstn_S_nth cs i c Hn).
      rewrite execute_app.
      destruct (execute d select (firstn i cs) z T) as [[z1 T1] w1].
      unfold ex_tape, ex_state. simpl. reflexivity. }
  split; [exact Hmain|]. rewrite Hmain. split.
  - rewrite length_app. lia.
  - rewrite firstn_app, Nat.sub_diag, firstn_all. simpl. apply app_nil_r.
Qed.

(* Composition of two executions: words concatenate. *)
Theorem rma_c10_3_execution_append : forall d {Ctx} (select : vec -> list Q -> Ctx -> op)
    (C D : list Ctx) (z : vec) (T : list Q),
  execute d select (C ++ D) z T =
  match execute d select C z T with
  | (z1, T1, w1) =>
      match execute d select D z1 T1 with
      | (z2, T2, w2) => (z2, T2, w1 ++ w2)
      end
  end.
Proof. intros. apply execute_app. Qed.

(* RMA-C10.4: a history-sensitive supplied selector. *)
Definition quiet : op := scalar_step 2 0.
Definition loss : op := scalar_step 2 (1 # 2).
Definition z11 : vec := v2 1 1.
Definition select_hist (z : vec) (T : list Q) (c : Q) : op :=
  if (Nat.ltb 0 (length T) && negb (Qle_bool (last T 0) c))%bool then loss else quiet.

Theorem rma_c10_4_history_sensitive :
  select_hist z11 [] 0 = quiet
  /\ select_hist z11 [1] 0 = loss
  /\ veq 2 (fst (run 2 (select_hist z11 [] 0) z11 [])) (v2 (-1) 1)
  /\ veq 2 (fst (run 2 (select_hist z11 [1] 0) z11 [1])) (v2 (-1 # 3) 1)
  /\ ~ veq 2 (fst (run 2 (select_hist z11 [] 0) z11 []))
             (fst (run 2 (select_hist z11 [1] 0) z11 [1])).
Proof.
  split; [reflexivity|]. split; [reflexivity|]. split; [|split].
  - intros i Hi. destruct i as [|[|i]]; [| |lia]; vm_compute; reflexivity.
  - intros i Hi. destruct i as [|[|i]]; [| |lia]; vm_compute; reflexivity.
  - intros H. specialize (H 0%nat ltac:(lia)). vm_compute in H. discriminate H.
Qed.

(* ------------------------------------------------------------------ *)
(* RMA-C12: finite quotient admission                                  *)
(* ------------------------------------------------------------------ *)

(* Carrier of RMA-C12: tables f, q, rep with declared ranges and
   q[rep[a]] = a. *)
Definition c12_carrier (N C R : nat) (f : nat -> nat -> nat) (q rep : nat -> nat) : Prop :=
  (1 <= N)%nat /\ (1 <= C)%nat /\ (1 <= R)%nat
  /\ (forall i j, (i < N)%nat -> (j < C)%nat -> (f i j < N)%nat)
  /\ (forall i, (i < N)%nat -> (q i < R)%nat)
  /\ (forall a, (a < R)%nat -> (rep a < N)%nat)
  /\ (forall a, (a < R)%nat -> q (rep a) = a).

Definition fq (f : nat -> nat -> nat) (q rep : nat -> nat) (a j : nat) : nat := q (f (rep a) j).
Definition oq (obs : nat -> nat -> Q) (rep : nat -> nat) (a k : nat) : Q := obs (rep a) k.

(* Premises of RMA-C12.1. *)
Definition c12_1_hyp (N C M : nat) (f : nat -> nat -> nat) (q : nat -> nat)
    (obs : nat -> nat -> Q) : Prop :=
  forall i i', (i < N)%nat -> (i' < N)%nat -> q i = q i' ->
    (forall j, (j < C)%nat -> q (f i j) = q (f i' j))
    /\ (forall k, (k < M)%nat -> obs i k == obs i' k).

Theorem rma_c12_1_quotient_step : forall N C R M f q rep obs,
  c12_carrier N C R f q rep ->
  c12_1_hyp N C M f q obs ->
  (forall i j, (i < N)%nat -> (j < C)%nat -> q (f i j) = fq f q rep (q i) j)
  /\ (forall i k, (i < N)%nat -> (k < M)%nat -> obs i k == oq obs rep (q i) k).
Proof.
  intros N C R M f q rep obs [_ [_ [_ [Hf [Hq [Hrep Hqr]]]]]] Hh.
  split.
  - intros i j Hi Hj. unfold fq.
    destruct (Hh i (rep (q i)) Hi (Hrep _ (Hq i Hi)) (eq_sym (Hqr _ (Hq i Hi)))) as [Ht _].
    apply Ht. exact Hj.
  - intros i k Hi Hk. unfold oq.
    destruct (Hh i (rep (q i)) Hi (Hrep _ (Hq i Hi)) (eq_sym (Hqr _ (Hq i Hi)))) as [_ Ho].
    apply Ho. exact Hk.
Qed.

(* i_n and a_n of RMA-C12.2 (jlist entries are read only for n < L). *)
Fixpoint ipath (f : nat -> nat -> nat) (i0 : nat) (jl : list nat) (n : nat) : nat :=
  match n with
  | O => i0
  | S n' => f (ipath f i0 jl n') (nth n' jl 0%nat)
  end.
Fixpoint apath (f : nat -> nat -> nat) (q rep : nat -> nat) (i0 : nat) (jl : list nat) (n : nat)
    : nat :=
  match n with
  | O => q i0
  | S n' => fq f q rep (apath f q rep i0 jl n') (nth n' jl 0%nat)
  end.

Lemma ipath_range : forall N C R f q rep i0 jl n,
  c12_carrier N C R f q rep -> (i0 < N)%nat ->
  (forall j, In j jl -> (j < C)%nat) -> (n <= length jl)%nat ->
  (ipath f i0 jl n < N)%nat.
Proof.
  intros N C R f q rep i0 jl n Hc Hi0 Hjl. induction n as [|n IH]; intros Hn; simpl.
  - exact Hi0.
  - destruct Hc as [_ [_ [_ [Hf _]]]]. apply Hf; [apply IH; lia|].
    apply Hjl. apply nth_In. lia.
Qed.

Theorem rma_c12_2_quotient_horizon : forall N C R M f q rep obs i0 jl,
  c12_carrier N C R f q rep ->
  c12_1_hyp N C M f q obs ->
  (forall j, In j jl -> (j < C)%nat) ->
  (i0 < N)%nat ->
  forall n, (n <= length jl)%nat ->
    q (ipath f i0 jl n) = apath f q rep i0 jl n
    /\ (forall k, (k < M)%nat -> obs (ipath f i0 jl n) k == oq obs rep (apath f q rep i0 jl n) k).
Proof.
  intros N C R M f q rep obs i0 jl Hc Hh Hjl Hi0.
  destruct (rma_c12_1_quotient_step N C R M f q rep obs Hc Hh) as [Hstep Hobs].
  assert (Hq : forall n, (n <= length jl)%nat -> q (ipath f i0 jl n) = apath f q rep i0 jl n).
  { induction n as [|n IH]; intros Hn; simpl; [reflexivity|].
    rewrite (Hstep (ipath f i0 jl n) (nth n jl 0%nat)).
    - rewrite IH by lia. reflexivity.
    - apply (ipath_range N C R f q rep); try assumption. lia.
    - apply Hjl. apply nth_In. lia. }
  intros n Hn. split; [apply Hq; exact Hn|].
  intros k Hk. rewrite <- (Hq n Hn). apply Hobs; [|exact Hk].
  apply (ipath_range N C R f q rep); assumption.
Qed.

Theorem rma_c12_3_quotient_refusal : forall N C R M f q rep obs i i',
  c12_carrier N C R f q rep ->
  (i < N)%nat -> (i' < N)%nat -> q i = q i' ->
  ((exists j, (j < C)%nat /\ q (f i j) <> q (f i' j))
   \/ (exists k, (k < M)%nat /\ ~ obs i k == obs i' k)) ->
  forall (g : nat -> nat -> nat) (o : nat -> nat -> Q),
  ~ ((forall i0 j, (i0 < N)%nat -> (j < C)%nat -> q (f i0 j) = g (q i0) j)
     /\ (forall i0 k, (i0 < N)%nat -> (k < M)%nat -> obs i0 k == o (q i0) k)).
Proof.
  intros N C R M f q rep obs i i' Hc Hi Hi' Heq Hw g o [Hs Ho].
  destruct Hw as [[j [Hj Hne]]|[k [Hk Hne]]].
  - apply Hne. rewrite (Hs i j Hi Hj), (Hs i' j Hi' Hj), Heq. reflexivity.
  - apply Hne. rewrite (Ho i k Hi Hk), (Ho i' k Hi' Hk), Heq. reflexivity.
Qed.
