(* SPDX-FileCopyrightText: 2026 Yaoharee Lahtee
   SPDX-License-Identifier: LicenseRef-Research
   RMA formal check, milestone M05: RMA-C7 restricted rotation and
   query dimension.  Carrier d=2, all scalars in Q.
   Author: Yaoharee Lahtee. *)

From Coq Require Import QArith Qfield Lia List Bool Arith Setoid Morphisms.
From RMA Require Import RMA_M00_Base RMA_M00_Rank RMA_M01_Scalar RMA_M02_Compose
  RMA_M04_Readout.
Import ListNotations.
Open Scope Q_scope.

(* q = (1-lambda)/(1+lambda), A(q), H(lambda,q). *)
Definition qof (lam : Q) : Q := (1 - lam) / (1 + lam).
Definition Aq (q : Q) : mat := m2 0 (- q) 1 0.
Definition Hq (lam q : Q) : mat := m2 0 0 0 (lam * ((q + 1) * (q + 1))).

Definition lam_dom (lam : Q) : Prop := 0 <= lam /\ lam < 1.

Lemma lam_den : forall lam, lam_dom lam -> 0 < 1 + lam.
Proof.
  intros lam [Hl _]. apply Qlt_le_trans with (1 + 0); [reflexivity|].
  apply Qplus_le_compat; [apply Qle_refl|exact Hl].
Qed.

Lemma qof_pos : forall lam, lam_dom lam -> 0 < qof lam.
Proof.
  intros lam Hd. pose proof (lam_den lam Hd) as Hp. destruct Hd as [_ Hl].
  unfold qof, Qdiv. apply Qmult_lt_0_compat; [|apply Qinv_lt_0_compat; exact Hp].
  apply Qlt_minus_iff in Hl. exact Hl.
Qed.

Lemma Qpos_neq : forall a, 0 < a -> ~ a == 0.
Proof. intros a H E. rewrite E in H. apply (Qlt_irrefl 0 H). Qed.

Lemma Qnz_mult : forall a b, ~ a == 0 -> ~ b == 0 -> ~ a * b == 0.
Proof. intros a b Ha Hb E. destruct (Qmult_integral a b E); contradiction. Qed.

(* The k=2 instance of the RMA-C9 generator is A(q), H(lambda,q). *)
Lemma c7_k2_instance : forall lam, lam_dom lam ->
  meq 2 2 (sA 2 lam) (Aq (qof lam)) /\ meq 2 2 (sH 2 lam) (Hq lam (qof lam)).
Proof.
  intros lam Hd. pose proof (Qpos_neq _ (lam_den lam Hd)) as Hn.
  split; fin2; unfold sA, sH, Aq, Hq, m2, sc, sa, sb, qof; simpl; try reflexivity; field; auto.
Qed.

Theorem rma_c7_1_two_tick : forall q : Q,
  meq 2 2 (mmul 2 (Aq q) (Aq q)) (mscale (- q) Iden)
  /\ meq 2 2 (mmul 2 (mmul 2 (Aq q) (Aq q)) (mmul 2 (Aq q) (Aq q))) (mscale (q * q) Iden)
  /\ (qof 0 == 1
      /\ meq 2 2 (mmul 2 (Aq (qof 0)) (Aq (qof 0))) (mscale (-1) Iden)
      /\ meq 2 2 (mmul 2 (tr (Aq (qof 0))) (Aq (qof 0))) Iden)
  /\ (qof (1 # 2) == 1 # 3
      /\ meq 2 2 (mmul 2 (Aq (qof (1 # 2))) (Aq (qof (1 # 2)))) (mscale (-(1 # 3)) Iden)).
Proof.
  intros q. repeat split; try (vm_compute; reflexivity);
    fin2; unfold mmul, Aq, m2, mscale, Iden, tr, qof; simpl; field.
Qed.

(* RMA-C7.2: a word of n rotation steps, lambda_i for i = 1..n. *)
Definition rotA (lam : nat -> Q) (i : nat) : mat := Aq (qof (lam i)).
Definition rotH (lam : nat -> Q) (i : nat) : mat := Hq (lam i) (qof (lam i)).
Definition rot_dom (n : nat) (lam : nat -> Q) : Prop :=
  forall i, (1 <= i <= n)%nat -> lam_dom (lam i).

Definition diag2 (U : mat) : Prop :=
  U 0%nat 1%nat == 0 /\ U 1%nat 0%nat == 0 /\ ~ U 0%nat 0%nat == 0 /\ ~ U 1%nat 1%nat == 0.
Definition anti2 (U : mat) : Prop :=
  U 0%nat 0%nat == 0 /\ U 1%nat 1%nat == 0 /\ ~ U 0%nat 1%nat == 0 /\ ~ U 1%nat 0%nat == 0.

Lemma Aq_row0 : forall q U b, mmul 2 (Aq q) U 0%nat b == - q * U 1%nat b.
Proof. intros. unfold mmul, Aq, m2. simpl. ring. Qed.
Lemma Aq_row1 : forall q U b, mmul 2 (Aq q) U 1%nat b == U 0%nat b.
Proof. intros. unfold mmul, Aq, m2. simpl. ring. Qed.

Theorem rma_c7_2_prefix_parity : forall n (lam : nat -> Q),
  rot_dom n lam ->
  forall i, (i <= n)%nat ->
    (Nat.even i = true -> diag2 (Upre 2 (rotA lam) i))
    /\ (Nat.even i = false -> anti2 (Upre 2 (rotA lam) i)).
Proof.
  intros n lam Hd i. induction i as [|i IH]; intros Hi.
  - split; [|intros H; discriminate H].
    intros _. unfold diag2, Iden. simpl. repeat split; intro E; discriminate E.
  - specialize (IH ltac:(lia)).
    assert (Hq0 : ~ - qof (lam (S i)) == 0).
    { intros E. apply (Qpos_neq _ (qof_pos _ (Hd (S i) ltac:(lia)))).
      setoid_replace (qof (lam (S i))) with (- - qof (lam (S i))) by ring. rewrite E. reflexivity. }
    change (Upre 2 (rotA lam) (S i)) with (mmul 2 (rotA lam (S i)) (Upre 2 (rotA lam) i)).
    set (U := Upre 2 (rotA lam) i) in *.
    change (rotA lam (S i)) with (Aq (qof (lam (S i)))).
    rewrite Nat.even_succ, <- Nat.negb_even.
    destruct (Nat.even i) eqn:Ei; simpl; split; intros Hb; try discriminate Hb.
    + destruct (proj1 IH eq_refl) as [H01 [H10 [H00 H11]]].
      unfold anti2. rewrite !Aq_row0, !Aq_row1. repeat split.
      * rewrite H10. ring.
      * exact H01.
      * apply Qnz_mult; assumption.
      * exact H00.
    + destruct (proj2 IH eq_refl) as [H00 [H11 [H01 H10]]].
      unfold diag2. rewrite !Aq_row0, !Aq_row1. repeat split.
      * rewrite H11. ring.
      * exact H00.
      * apply Qnz_mult; assumption.
      * exact H01.
Qed.

Lemma pull_Hq_entry : forall U h a b,
  pull 2 U (m2 0 0 0 h) a b == U 1%nat a * h * U 1%nat b.
Proof. intros. unfold pull, mmul, tr, m2. simpl. ring. Qed.

Definition rotJ (lam : nat -> Q) (i : nat) : mat := Jform 2 (rotA lam) (rotH lam) i.

Lemma rotJ_entry : forall lam i a b,
  rotJ lam i a b == Upre 2 (rotA lam) (pred i) 1%nat a
                    * (lam i * ((qof (lam i) + 1) * (qof (lam i) + 1)))
                    * Upre 2 (rotA lam) (pred i) 1%nat b.
Proof. intros. unfold rotJ, Jform, rotH, Hq. apply pull_Hq_entry. Qed.

Lemma U_zero_10_11 : forall n lam, rot_dom n lam -> forall i, (i <= n)%nat ->
  Upre 2 (rotA lam) i 1%nat 0%nat == 0 \/ Upre 2 (rotA lam) i 1%nat 1%nat == 0.
Proof.
  intros n lam Hd i Hi. destruct (rma_c7_2_prefix_parity n lam Hd i Hi) as [He Ho].
  destruct (Nat.even i).
  - left. apply (He eq_refl).
  - right. apply (Ho eq_refl).
Qed.

Theorem rma_c7_3_diagonal_history : forall n (lam : nat -> Q),
  rot_dom n lam ->
  forall i, (1 <= i <= n)%nat ->
    rotJ lam i 0%nat 1%nat == 0 /\ rotJ lam i 1%nat 0%nat == 0.
Proof.
  intros n lam Hd i Hi. rewrite !rotJ_entry.
  destruct (U_zero_10_11 n lam Hd (pred i) ltac:(lia)) as [E|E]; rewrite E; split; ring.
Qed.

(* RMA-C7.4: L[i,:] = (J_(i+1)[0,0], J_(i+1)[1,1]) with 0-based rows. *)
Definition rotL (lam : nat -> Q) : mat := fun i c =>
  match c with O => rotJ lam (S i) 0%nat 0%nat | S O => rotJ lam (S i) 1%nat 1%nat | _ => 0 end.

Lemma leq_map_ext : forall {A} (f g : A -> Q) l,
  (forall x, In x l -> f x == g x) -> leq (map f l) (map g l).
Proof.
  intros A f g l H. induction l as [|x l IH]; simpl; constructor.
  - apply H. left. reflexivity.
  - apply IH. intros y Hy. apply H. right. exact Hy.
Qed.

Theorem rma_c7_4_two_queries : forall n (lam : nat -> Q) (x y : Q),
  rot_dom n lam ->
  leq (read 2 (map (rotJ lam) (seq 1 n)) (v2 x y))
      (vlist n (mv 2 (rotL lam) (v2 (x * x) (y * y)))).
Proof.
  intros n lam x y Hd. unfold read, vlist.
  rewrite <- seq_shift, map_map, map_map. apply leq_map_ext.
  intros i Hi. apply in_seq in Hi.
  destruct (rma_c7_3_diagonal_history n lam Hd (S i) ltac:(lia)) as [E01 E10].
  unfold quad, mv, rotL, v2, dot. simpl. rewrite E01, E10. ring.
Qed.

(* RMA-C7.5 *)
Definition even_present (n : nat) (lam : nat -> Q) : bool :=
  existsb (fun i => Nat.even i && negb (Qle_bool (lam i) 0)) (seq 1 n).
Definition odd_present (n : nat) (lam : nat -> Q) : bool :=
  existsb (fun i => negb (Nat.even i) && negb (Qle_bool (lam i) 0)) (seq 1 n).
Definition parity_rank (n : nat) (lam : nat -> Q) : nat :=
  Nat.b2n (even_present n lam) + Nat.b2n (odd_present n lam).

(* Coefficient matrix of the ordered forms (rows i = 0..n-1). *)
Definition rotW (n : nat) (lam : nat -> Q) : mat := Wof 2 (map (rotJ lam) (seq 1 n)).

Lemma Jd2 : Jd 2 = [(0, 0); (0, 1); (1, 1)]%nat.
Proof. reflexivity. Qed.

Lemma existsb_false_all : forall {A} (f : A -> bool) l,
  existsb f l = false -> forall x, In x l -> f x = false.
Proof.
  intros A f l E x Hx. destruct (f x) eqn:Ef; [|reflexivity].
  rewrite (proj2 (existsb_exists f l) (ex_intro _ x (conj Hx Ef))) in E. discriminate E.
Qed.

Lemma existsb_ext_in : forall {A} (f g : A -> bool) l,
  (forall x, In x l -> f x = g x) -> existsb f l = existsb g l.
Proof.
  intros A f g l H. induction l as [|x l IH]; simpl; [reflexivity|].
  rewrite (H x (or_introl eq_refl)), IH; [reflexivity|].
  intros y Hy. apply H. right. exact Hy.
Qed.

Lemma existsb_map' : forall {A B} (f : B -> bool) (g : A -> B) l,
  existsb f (map g l) = existsb (fun x => f (g x)) l.
Proof. intros. induction l as [|x l IH]; simpl; [reflexivity|]. rewrite IH. reflexivity. Qed.

Lemma Qeq_bool_false : forall a, Qeq_bool a 0 = false -> ~ a == 0.
Proof. intros a H E. apply Qeq_bool_iff in E. rewrite E in H. discriminate H. Qed.

Lemma Qeq_bool_true : forall a, Qeq_bool a 0 = true -> a == 0.
Proof. intros a H. apply Qeq_bool_iff. exact H. Qed.

Definition colnz (m : nat) (W : mat) (c : nat) : bool :=
  existsb (fun i => negb (Qeq_bool (W i c) 0)) (seq 0 m).

Lemma colnz_true : forall m W c, colnz m W c = true ->
  exists i, (i < m)%nat /\ ~ W i c == 0.
Proof.
  intros m W c H. apply existsb_exists in H. destruct H as [i [Hi Hb]].
  apply in_seq in Hi. exists i. split; [lia|].
  apply Qeq_bool_false. destruct (Qeq_bool (W i c) 0); [discriminate Hb|reflexivity].
Qed.

Lemma colnz_false : forall m W c, colnz m W c = false ->
  forall i, (i < m)%nat -> W i c == 0.
Proof.
  intros m W c H i Hi. apply Qeq_bool_true.
  pose proof (existsb_false_all _ _ H i ltac:(apply in_seq; lia)) as E. cbv beta in E.
  destruct (Qeq_bool (W i c) 0); [reflexivity|simpl in E; discriminate E].
Qed.

Lemma sel_mmul : forall m (W : mat) (r : nat -> nat) (c : nat -> Q) a j, (r a < m)%nat ->
  mmul m (fun a' i => if Nat.eqb i (r a') then c a' else 0) W a j == c a * W (r a) j.
Proof.
  intros m W r c a j Ha. unfold mmul.
  rewrite (sum_single m (r a)); [rewrite Nat.eqb_refl; reflexivity|exact Ha|].
  intros i _ Hne. destruct (Nat.eqb_spec i (r a)); [contradiction|ring].
Qed.

Lemma cert_eval : forall m (W : mat) r c (J : mat) a b, (r a < m)%nat ->
  mmul 3 (mmul m (fun a' i => if Nat.eqb i (r a') then c a' else 0) W) J a b
  == c a * (W (r a) 0%nat * J 0%nat b + W (r a) 1%nat * J 1%nat b + W (r a) 2%nat * J 2%nat b).
Proof.
  intros m W r c J a b Ha. unfold mmul at 1.
  rewrite (sum_ext 3 _ (fun j => c a * W (r a) j * J j b)).
  - simpl. ring.
  - intros j _. rewrite (sel_mmul m W r c a j Ha). reflexivity.
Qed.

(* Rank of an m-by-3 matrix whose middle column is zero and whose
   columns 0 and 2 have disjoint row supports. *)
Lemma rank_cols02 : forall m (W : mat),
  (forall i, (i < m)%nat -> W i 1%nat == 0) ->
  (forall i, (i < m)%nat -> W i 0%nat == 0 \/ W i 2%nat == 0) ->
  rank_is m 3 W (Nat.b2n (colnz m W 0) + Nat.b2n (colnz m W 2)).
Proof.
  intros m W H1 Hd.
  destruct (colnz m W 0) eqn:C0, (colnz m W 2) eqn:C2; simpl.
  - (* rank 2 *)
    destruct (colnz_true _ _ _ C0) as [i0 [Hi0 N0]].
    destruct (colnz_true _ _ _ C2) as [i2 [Hi2 N2]].
    assert (Z02 : W i0 2%nat == 0) by (destruct (Hd i0 Hi0); [contradiction|assumption]).
    assert (Z20 : W i2 0%nat == 0) by (destruct (Hd i2 Hi2); [assumption|contradiction]).
    split.
    + exists (fun a j => match a with O => if Nat.eqb j 0 then 1 else 0
                               | _ => if Nat.eqb j 2 then 1 else 0 end),
             (fun i a => match a with O => W i 0%nat | _ => W i 2%nat end).
      intros i j Hi Hj. unfold mmul. simpl.
      destruct j as [|[|[|j]]]; simpl; try lia; try ring.
      rewrite (H1 i Hi). ring.
    + set (r := fun a : nat => match a with O => i0 | _ => i2 end).
      set (c := fun a : nat => match a with O => / W i0 0%nat | _ => / W i2 2%nat end).
      set (J := fun j a : nat => match a with O => if Nat.eqb j 0 then 1 else 0
                                       | _ => if Nat.eqb j 2 then 1 else 0 end).
      apply (rank_lower_cert m 3 2 W (fun a' i => if Nat.eqb i (r a') then c a' else 0) J).
      intros a b Ha Hb.
      rewrite (cert_eval m W r c J a b) by (destruct a as [|[|a]]; simpl; lia).
      destruct a as [|[|a]]; [| |lia]; destruct b as [|[|b]]; try lia;
        unfold r, c, J, Iden; simpl; rewrite ?(H1 i0 Hi0), ?(H1 i2 Hi2), ?Z02, ?Z20;
        field; assumption.
  - (* rank 1, column 0 *)
    destruct (colnz_true _ _ _ C0) as [i0 [Hi0 N0]].
    pose proof (colnz_false _ _ _ C2) as Z2. split.
    + exists (fun _ j => if Nat.eqb j 0 then 1 else 0), (fun i _ => W i 0%nat).
      intros i j Hi Hj. unfold mmul. simpl.
      destruct j as [|[|[|j]]]; simpl; try lia; try ring.
      * rewrite (H1 i Hi). ring.
      * rewrite (Z2 i Hi). ring.
    + set (r := fun _ : nat => i0). set (c := fun _ : nat => / W i0 0%nat).
      set (J := fun j _ : nat => if Nat.eqb j 0 then 1 else 0).
      apply (rank_lower_cert m 3 1 W (fun a' i => if Nat.eqb i (r a') then c a' else 0) J).
      intros a b Ha Hb. rewrite (cert_eval m W r c J a b) by exact Hi0.
      destruct a as [|a]; [|lia]. destruct b as [|b]; [|lia].
      unfold r, c, J, Iden; simpl. field. exact N0.
  - (* rank 1, column 2 *)
    destruct (colnz_true _ _ _ C2) as [i2 [Hi2 N2]].
    pose proof (colnz_false _ _ _ C0) as Z0. split.
    + exists (fun _ j => if Nat.eqb j 2 then 1 else 0), (fun i _ => W i 2%nat).
      intros i j Hi Hj. unfold mmul. simpl.
      destruct j as [|[|[|j]]]; simpl; try lia; try ring.
      * rewrite (Z0 i Hi). ring.
      * rewrite (H1 i Hi). ring.
    + set (r := fun _ : nat => i2). set (c := fun _ : nat => / W i2 2%nat).
      set (J := fun j _ : nat => if Nat.eqb j 2 then 1 else 0).
      apply (rank_lower_cert m 3 1 W (fun a' i => if Nat.eqb i (r a') then c a' else 0) J).
      intros a b Ha Hb. rewrite (cert_eval m W r c J a b) by exact Hi2.
      destruct a as [|a]; [|lia]. destruct b as [|b]; [|lia].
      unfold r, c, J, Iden; simpl. field. exact N2.
  - (* rank 0 *)
    pose proof (colnz_false _ _ _ C0) as Z0. pose proof (colnz_false _ _ _ C2) as Z2. split.
    + exists Ozero, Ozero. intros i j Hi Hj. unfold mmul. simpl.
      destruct j as [|[|[|j]]]; try lia; auto.
    + intros t _. lia.
Qed.

Lemma rotW_entry : forall n lam i c, (i < n)%nat -> (c < 3)%nat ->
  rotW n lam i c == match c with
                    | O => rotJ lam (S i) 0%nat 0%nat
                    | S O => 2 * rotJ lam (S i) 0%nat 1%nat
                    | _ => rotJ lam (S i) 1%nat 1%nat end.
Proof.
  intros n lam i c Hi Hc. unfold rotW, Wof, row.
  rewrite <- seq_shift, map_map.
  rewrite (nth_indep _ Ozero (rotJ lam (S 0))) by (rewrite length_map, length_seq; exact Hi).
  rewrite (map_nth (fun x => rotJ lam (S x)) (seq 0 n) 0%nat i), seq_nth by exact Hi.
  simpl.
  destruct c as [|[|[|c]]]; try lia; reflexivity.
Qed.

Lemma h_zero_iff : forall lam u, lam_dom lam -> ~ u == 0 ->
  negb (Qeq_bool (u * (lam * ((qof lam + 1) * (qof lam + 1))) * u) 0)
  = negb (Qle_bool lam 0).
Proof.
  intros lam u Hd Hu.
  assert (Hq1 : ~ qof lam + 1 == 0).
  { apply Qpos_neq. apply Qlt_trans with (qof lam); [apply qof_pos; exact Hd|].
    apply Qlt_minus_iff. setoid_replace (qof lam + 1 + - qof lam) with 1 by ring. reflexivity. }
  f_equal.
  destruct (Qle_bool lam 0) eqn:El.
  - apply Qle_bool_iff in El. destruct Hd as [H0 _].
    assert (Hz : lam == 0) by (apply Qle_antisym; assumption).
    apply Qeq_bool_iff.
    setoid_replace (u * (lam * ((qof lam + 1) * (qof lam + 1))) * u)
      with (lam * (u * ((qof lam + 1) * (qof lam + 1)) * u)) by ring.
    transitivity (0 * (u * ((qof lam + 1) * (qof lam + 1)) * u)).
    { apply Qmult_comp; [exact Hz|reflexivity]. }
    ring.
  - destruct (Qeq_bool _ 0) eqn:Ez; [|reflexivity].
    apply Qeq_bool_iff in Ez. exfalso.
    assert (Hl : ~ lam == 0).
    { intros E. rewrite E in El. discriminate El. }
    revert Ez. apply Qnz_mult; [apply Qnz_mult; [exact Hu|]|exact Hu].
    apply Qnz_mult; [exact Hl|apply Qnz_mult; exact Hq1].
Qed.

Theorem rma_c7_5_parity_rank : forall n (lam : nat -> Q),
  rot_dom n lam ->
  rank_is n 3 (rotW n lam) (parity_rank n lam) /\ (parity_rank n lam <= 2)%nat.
Proof.
  intros n lam Hd. split.
  2:{ unfold parity_rank. destruct (even_present n lam), (odd_present n lam); simpl; lia. }
  assert (Hcol : forall c, (c < 3)%nat -> c <> 1%nat ->
            colnz n (rotW n lam) c
            = existsb (fun i => (if Nat.eqb c 0 then Nat.even i else negb (Nat.even i))
                                && negb (Qle_bool (lam i) 0)) (seq 1 n)).
  { intros c Hc Hc1. unfold colnz. rewrite <- seq_shift, existsb_map'.
    apply existsb_ext_in. intros i Hi. apply in_seq in Hi.
    rewrite (rotW_entry n lam i c ltac:(lia) Hc).
    pose proof (rma_c7_2_prefix_parity n lam Hd i ltac:(lia)) as [He Ho].
    pose proof (Hd (S i) ltac:(lia)) as HdS.
    destruct c as [|[|[|c]]]; try lia; rewrite rotJ_entry; simpl pred;
      rewrite Nat.even_succ, <- Nat.negb_even; destruct (Nat.even i) eqn:Ei; simpl.
    - destruct (He eq_refl) as [_ [H10 _]]. rewrite H10.
      replace (Qeq_bool _ 0) with true; [reflexivity|]. symmetry. apply Qeq_bool_iff. ring.
    - destruct (Ho eq_refl) as [_ [_ [_ H10]]]. apply h_zero_iff; assumption.
    - destruct (He eq_refl) as [_ [_ [_ H11]]]. apply h_zero_iff; assumption.
    - destruct (Ho eq_refl) as [_ [H11 _]]. rewrite H11.
      replace (Qeq_bool _ 0) with true; [reflexivity|]. symmetry. apply Qeq_bool_iff. ring. }
  unfold parity_rank, even_present, odd_present.
  pose proof (Hcol 0%nat ltac:(lia) ltac:(lia)) as K0. pose proof (Hcol 2%nat ltac:(lia) ltac:(lia)) as K2.
  simpl in K0, K2. rewrite <- K0, <- K2.
  apply rank_cols02.
  - intros i Hi. rewrite (rotW_entry n lam i 1 Hi ltac:(lia)).
    destruct (rma_c7_3_diagonal_history n lam Hd (S i) ltac:(lia)) as [E _]. rewrite E. ring.
  - intros i Hi. rewrite (rotW_entry n lam i 0 Hi ltac:(lia)), (rotW_entry n lam i 2 Hi ltac:(lia)).
    rewrite !rotJ_entry. simpl pred.
    destruct (U_zero_10_11 n lam Hd i ltac:(lia)) as [E|E]; rewrite E; [left|right]; ring.
Qed.

(* RMA-C7.6: the three-step mixed word. *)
Definition c76_word : list op :=
  [scalar_step 2 (1 # 4); scalar_step 2 (1 # 2); scalar_step 1 (1 # 2)].
Definition c76_W : mat := fun i j =>
  match i, j with
  | O, O => 0 | O, S O => 0 | O, S (S O) => 16 # 25
  | S O, O => 8 # 9 | S O, S O => 0 | S O, S (S O) => 0
  | S (S O), O => 2 # 81 | S (S O), S O => - (8 # 45) | S (S O), S (S O) => 8 # 25
  | _, _ => 0 end.
Definition c76_Winv : mat := fun i j =>
  match i, j with
  | O, S O => 9 # 8
  | S O, O => 45 # 16 | S O, S O => 5 # 32 | S O, S (S O) => - (45 # 8)
  | S (S O), O => 25 # 16
  | _, _ => 0 end.
Definition det3 (M : mat) : Q :=
  M 0%nat 0%nat * (M 1%nat 1%nat * M 2%nat 2%nat - M 1%nat 2%nat * M 2%nat 1%nat)
  - M 0%nat 1%nat * (M 1%nat 0%nat * M 2%nat 2%nat - M 1%nat 2%nat * M 2%nat 0%nat)
  + M 0%nat 2%nat * (M 1%nat 0%nat * M 2%nat 1%nat - M 1%nat 1%nat * M 2%nat 0%nat).

Ltac fin3 := intros i j Hi Hj;
  destruct i as [|[|[|i]]]; try lia; destruct j as [|[|[|j]]]; try lia.

Theorem rma_c7_6_mixed_rank_witness :
  meq 3 3 (Wof 2 (forms (fold 2 c76_word))) c76_W
  /\ det3 c76_W == - (1024 # 10125)
  /\ ~ det3 c76_W == 0
  /\ rank_is 3 3 c76_W 3.
Proof.
  split; [fin3; vm_compute; reflexivity|].
  split; [vm_compute; reflexivity|].
  split; [vm_compute; intro E; discriminate E|].
  split.
  - exists c76_W, Iden. symmetry. apply mmul_I_l.
  - apply (rank_lower_cert 3 3 3 c76_W c76_Winv Iden). fin3; vm_compute; reflexivity.
Qed.

(* RMA-C8.6 (finite fixture, an instance of RMA-C7.1): k=2, Lambda=[0,1/4,1/2]. *)
Theorem rma_c8_6_rotation_fixtures : forall lam, In lam [0; 1 # 4; 1 # 2] ->
  lam_dom lam
  /\ meq 2 2 (mmul 2 (Aq (qof lam)) (Aq (qof lam))) (mscale (- qof lam) Iden)
  /\ meq 2 2 (mmul 2 (mmul 2 (Aq (qof lam)) (Aq (qof lam)))
                     (mmul 2 (Aq (qof lam)) (Aq (qof lam))))
             (mscale (qof lam * qof lam) Iden)
  /\ meq 2 2 (sA 2 lam) (Aq (qof lam)) /\ meq 2 2 (sH 2 lam) (Hq lam (qof lam)).
Proof.
  intros lam Hin.
  assert (Hd : lam_dom lam).
  { simpl in Hin. unfold lam_dom.
    destruct Hin as [<-|[<-|[<-|[]]]]; split; vm_compute; first [discriminate | reflexivity]. }
  destruct (rma_c7_1_two_tick (qof lam)) as [H2 [H4 _]].
  destruct (c7_k2_instance lam Hd) as [HA HH].
  exact (conj Hd (conj H2 (conj H4 (conj HA HH)))).
Qed.
