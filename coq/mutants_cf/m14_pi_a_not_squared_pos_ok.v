(* MUTANT m14_pi_a_not_squared_pos_ok: pi partial numerator (k-1); positivity proof repaired so only the endpoint can fail *)
(* RMA continued-fraction bridge: finite convergent readouts, determinant
   identity, positivity, alternation, nested bracketing, width.

   STATUS: NEW DERIVATION / PROPOSAL.  NOT YET IN TOLEDO.
   Parent: RMA C1 (ordered composition); NOT YET IN TOLEDO / PROPOSAL.
   Parent (cited, not restated):
     - RMA-C1 "Ordered Tape composition" (milestone M02, coq/RMA_M02_Compose.v):
       the convergent matrix is an ordered product of 2x2 companion steps.
   Comparator links (class A, borrowed, NOT used in any proof here):
     Euler's continued fraction for e; the arctan continued fraction at z = 1
     (DLMF 4.25.4) for 4/pi.

   NAMING MAP (Coq against docs/BRIDGE_CF.md section 2 and rma.contfrac).
     Coq a_k (partial numerators, a 0 unused) = docs/Python b_k.
     Coq b_k (partial denominators, b 0 = leading term) = docs/Python a_k.
     So the Coq product prod_(k=1..K) a_k is the docs product b_1 ... b_K.

   WHAT THIS FILE DOES NOT CLAIM.
   Coq has no e and no pi in this file.  No real numbers, no limits, no
   infinite continued fraction appear.  Every object is a finite rational
   readout (Z numerators/denominators, Q convergents).  The universal theorem
   [cf_bracket] says: for positive partial numerators/denominators, the
   closed interval spanned by C_K and C_(K+1) contains EVERY deeper convergent
   C_M (M >= K).  It is stated for integer entries (Z): the rational-entry
   rows of the Python catalogue are not covered.  The concrete corollaries
   [e_bracket_all] and [pi_bracket_all] say the same for the two named
   sequences.  That the conventional real e or pi lies in the interval is NOT
   stated here; it needs the class-A classical identity as an extra, borrowed
   link.

   INDEXING (stated once, used everywhere).
     Inputs: a, b : nat -> Z.  b 0 is b_0.  a 0 is unused.
     P_(-1) = 1,  P_0 = b_0,  Q_(-1) = 0,  Q_0 = 1,
     P_k = b_k P_(k-1) + a_k P_(k-2),  Q_k = b_k Q_(k-1) + a_k Q_(k-2)  (k >= 1).
     Index shift onto nat:  cfP k = P_k, cfPm k = P_(k-1), cfQ k = Q_k,
     cfQm k = Q_(k-1), for every k : nat (k >= 0).
     Convergent C_k := P_k / Q_k  ([conv k]; meaningful when Q_k > 0).
     K counts the companion steps M_1..M_K after M_0, i.e. C_K uses
     a_1..a_K and b_0..b_K.
   SIGN CONVENTION.
     D_K := P_K Q_(K-1) - P_(K-1) Q_K   ([cfD K]),
     D_K = (-1)^(K+1) * prod_(k=1..K) a_k     (and (-1)^(K+1) = (-1)^(K-1)).
   Standard library only (ZArith, QArith, Qminmax, Lia, Lqa).  Closed proofs
   only; the assumption gate is Assumptions_CF.v. *)

From Coq Require Import ZArith QArith Qminmax Qabs Lia Lqa List.
Import ListNotations.
Open Scope Z_scope.

(* ------------------------------------------------------------------ *)
(* 1. Definitions                                                      *)
(* ------------------------------------------------------------------ *)

Record cfst := mkst { spm : Z; sp : Z; sqm : Z; sq : Z }.

Section CF.
Variables a b : nat -> Z.

(* state k = (P_(k-1), P_k, Q_(k-1), Q_k) *)
Fixpoint state (k : nat) : cfst :=
  match k with
  | O => mkst 1 (b O) 0 1
  | S k' => let s := state k' in
      mkst (sp s) (b (S k') * sp s + a (S k') * spm s)
           (sq s) (b (S k') * sq s + a (S k') * sqm s)
  end.

Definition cfP  (k : nat) : Z := sp  (state k).
Definition cfPm (k : nat) : Z := spm (state k).
Definition cfQ  (k : nat) : Z := sq  (state k).
Definition cfQm (k : nat) : Z := sqm (state k).

(* Convergent C_k = P_k / Q_k, as an explicit rational P_k # Q_k. *)
Definition conv (k : nat) : Q := Qmake (cfP k) (Z.to_pos (cfQ k)).

(* prod_(k=1..K) a_k *)
Fixpoint prodA (K : nat) : Z :=
  match K with O => 1 | S K' => a (S K') * prodA K' end.

Definition cfD (K : nat) : Z := cfP K * cfQm K - cfPm K * cfQ K.

(* positivity hypothesis: a_k > 0 and b_k > 0 for every k >= 1 *)
Definition pos_cf : Prop := forall k, (1 <= k)%nat -> 0 < a k /\ 0 < b k.

Lemma cfP_0  : cfP 0 = b 0.  Proof. reflexivity. Qed.
Lemma cfPm_0 : cfPm 0 = 1.   Proof. reflexivity. Qed.
Lemma cfQ_0  : cfQ 0 = 1.    Proof. reflexivity. Qed.
Lemma cfQm_0 : cfQm 0 = 0.   Proof. reflexivity. Qed.
Lemma cfP_S  : forall k, cfP (S k) = b (S k) * cfP k + a (S k) * cfPm k.
Proof. reflexivity. Qed.
Lemma cfPm_S : forall k, cfPm (S k) = cfP k.  Proof. reflexivity. Qed.
Lemma cfQ_S  : forall k, cfQ (S k) = b (S k) * cfQ k + a (S k) * cfQm k.
Proof. reflexivity. Qed.
Lemma cfQm_S : forall k, cfQm (S k) = cfQ k.  Proof. reflexivity. Qed.

(* The three-term recurrence in its usual form, for k >= 1 (here S k). *)
Theorem cf_recurrence : forall k,
  cfP (S (S k)) = b (S (S k)) * cfP (S k) + a (S (S k)) * cfP k /\
  cfQ (S (S k)) = b (S (S k)) * cfQ (S k) + a (S (S k)) * cfQ k /\
  cfP 1 = b 1 * b 0 + a 1 /\ cfQ 1 = b 1.
Proof.
  intro k. refine (conj _ (conj _ (conj _ _))).
  - rewrite (cfP_S (S k)), (cfPm_S k). reflexivity.
  - rewrite (cfQ_S (S k)), (cfQm_S k). reflexivity.
  - rewrite cfP_S, cfP_0, cfPm_0. ring.
  - rewrite cfQ_S, cfQ_0, cfQm_0. ring.
Qed.

(* ------------------------------------------------------------------ *)
(* 2. Ordered product of companion matrices and the determinant        *)
(* ------------------------------------------------------------------ *)

Record m2 := M2 { m11 : Z; m12 : Z; m21 : Z; m22 : Z }.

Definition mmul (x y : m2) : m2 :=
  M2 (m11 x * m11 y + m12 x * m21 y) (m11 x * m12 y + m12 x * m22 y)
     (m21 x * m11 y + m22 x * m21 y) (m21 x * m12 y + m22 x * m22 y).

Definition mdet (x : m2) : Z := m11 x * m22 x - m12 x * m21 x.

Lemma mdet_mmul : forall x y, mdet (mmul x y) = mdet x * mdet y.
Proof. intros [] []. unfold mdet, mmul; simpl. ring. Qed.

(* M_0 = [[b_0,1],[1,0]],  M_k = [[b_k,1],[a_k,0]]  (k >= 1) *)
Definition step (k : nat) : m2 :=
  match k with O => M2 (b O) 1 1 0 | S _ => M2 (b k) 1 (a k) 0 end.

(* M_0 M_1 ... M_K, multiplied in this order *)
Fixpoint mprod (K : nat) : m2 :=
  match K with O => step O | S K' => mmul (mprod K') (step (S K')) end.

(* det M_0 * det M_1 * ... * det M_K = (-1) * (-a_1) * ... * (-a_K) *)
Fixpoint detprod (K : nat) : Z :=
  match K with O => -1 | S K' => detprod K' * (- a (S K')) end.

Theorem cf_product_matrix : forall K,
  mprod K = M2 (cfP K) (cfPm K) (cfQ K) (cfQm K).
Proof.
  induction K as [|K IH]; [reflexivity|].
  cbn [mprod step]. rewrite IH. unfold mmul; cbn [m11 m12 m21 m22].
  rewrite cfP_S, cfPm_S, cfQ_S, cfQm_S. f_equal; ring.
Qed.

Theorem cf_product_det : forall K, mdet (mprod K) = detprod K.
Proof.
  induction K as [|K IH]; [unfold mdet; simpl; ring|].
  cbn [mprod detprod]. rewrite mdet_mmul, IH. unfold mdet. cbn [step m11 m12 m21 m22]. ring.
Qed.

Lemma detprod_closed : forall K,
  detprod K = (-1) ^ (Z.of_nat K + 1) * prodA K.
Proof.
  induction K as [|K IH]; [reflexivity|].
  cbn [detprod prodA]. rewrite IH.
  replace (Z.of_nat (S K) + 1) with (Z.succ (Z.of_nat K + 1)) by lia.
  rewrite Z.pow_succ_r by lia. ring.
Qed.

(* DETERMINANT IDENTITY (T1, every K >= 0):
   P_K Q_(K-1) - P_(K-1) Q_K = (-1)^(K+1) * prod_(k=1..K) a_k. *)
Theorem cf_det_identity : forall K,
  cfP K * cfQm K - cfPm K * cfQ K = (-1) ^ (Z.of_nat K + 1) * prodA K.
Proof.
  intro K. rewrite <- detprod_closed, <- cf_product_det, cf_product_matrix.
  unfold mdet; simpl. reflexivity.
Qed.

Lemma cfD_S : forall K, cfD (S K) = - a (S K) * cfD K.
Proof. intro K. unfold cfD. rewrite cfP_S, cfPm_S, cfQ_S, cfQm_S. ring. Qed.

(* ------------------------------------------------------------------ *)
(* 3. Positivity                                                       *)
(* ------------------------------------------------------------------ *)

Lemma cfQ_pos_aux : pos_cf -> forall K, 0 <= cfQm K /\ 0 < cfQ K.
Proof.
  intros Hp K. induction K as [|K [IH1 IH2]]; [cbn; lia|].
  rewrite cfQm_S, cfQ_S. destruct (Hp (S K) ltac:(lia)) as [Ha Hb].
  split; [lia|nia].
Qed.

(* POSITIVITY (T1): a_k > 0, b_k > 0 (k >= 1)  ==>  Q_K > 0 for every K >= 0. *)
Theorem cf_Q_pos : pos_cf -> forall K, 0 < cfQ K.
Proof. intros Hp K. apply (cfQ_pos_aux Hp K). Qed.

Lemma prodA_pos : pos_cf -> forall K, 0 < prodA K.
Proof.
  intros Hp K. induction K as [|K IH]; [cbn; lia|].
  cbn [prodA]. destruct (Hp (S K) ltac:(lia)). nia.
Qed.

Theorem cf_det_abs : pos_cf -> forall K, Z.abs (cfD K) = prodA K.
Proof.
  intros Hp K. unfold cfD. rewrite cf_det_identity, Z.abs_mul, Z.abs_pow.
  replace (Z.abs (-1)) with 1 by reflexivity.
  rewrite Z.pow_1_l by lia. rewrite Z.abs_eq by (pose proof (prodA_pos Hp K); lia).
  ring.
Qed.

Lemma cfD_nz : pos_cf -> forall K, cfD K <> 0.
Proof. intros Hp K H. pose proof (cf_det_abs Hp K). pose proof (prodA_pos Hp K). lia. Qed.

Lemma cfD_parity : pos_cf -> forall n, cfD (2 * n) < 0 /\ 0 < cfD (2 * n + 1).
Proof.
  intros Hp n. induction n as [|n [IH1 IH2]].
  - assert (H0 : cfD 0 = -1) by (unfold cfD; cbn; ring).
    simpl. rewrite cfD_S, H0. destruct (Hp 1%nat ltac:(lia)). lia.
  - replace (2 * S n)%nat with (S (2 * n + 1)) by lia.
    replace (S (2 * n + 1) + 1)%nat with (S (S (2 * n + 1))) by lia.
    rewrite (cfD_S (S (2 * n + 1))), (cfD_S (2 * n + 1)).
    destruct (Hp (S (2 * n + 1)) ltac:(lia)) as [Ha1 _].
    destruct (Hp (S (S (2 * n + 1))) ltac:(lia)) as [Ha2 _].
    split; nia.
Qed.

(* ------------------------------------------------------------------ *)
(* 4. Order of convergents: cross-multiplication                       *)
(* ------------------------------------------------------------------ *)

Lemma conv_le_iff : pos_cf -> forall i j,
  (conv i <= conv j)%Q <-> cfP i * cfQ j <= cfP j * cfQ i.
Proof.
  intros Hp i j. unfold conv, Qle; simpl.
  rewrite !Z2Pos.id by (apply cf_Q_pos; exact Hp). reflexivity.
Qed.

Lemma conv_lt_iff : pos_cf -> forall i j,
  (conv i < conv j)%Q <-> cfP i * cfQ j < cfP j * cfQ i.
Proof.
  intros Hp i j. unfold conv, Qlt; simpl.
  rewrite !Z2Pos.id by (apply cf_Q_pos; exact Hp). reflexivity.
Qed.

Lemma diff1 : forall K, cfP (S K) * cfQ K - cfP K * cfQ (S K) = cfD (S K).
Proof. intro K. unfold cfD. rewrite cfPm_S, cfQm_S. ring. Qed.

Lemma diff2 : forall K,
  cfP (S (S K)) * cfQ K - cfP K * cfQ (S (S K)) = b (S (S K)) * cfD (S K).
Proof.
  intro K. rewrite (cfP_S (S K)), (cfQ_S (S K)), cfPm_S, cfQm_S.
  unfold cfD. rewrite cfPm_S, cfQm_S. ring.
Qed.

(* ALTERNATION (T1) *)
Theorem cf_even_increasing : pos_cf -> forall n, (conv (2 * n) < conv (2 * n + 2))%Q.
Proof.
  intros Hp n. apply (proj2 (conv_lt_iff Hp _ _)).
  replace (2 * n + 2)%nat with (S (S (2 * n))) by lia.
  pose proof (diff2 (2 * n)) as H.
  destruct (cfD_parity Hp n) as [_ HD].
  replace (2 * n + 1)%nat with (S (2 * n)) in HD by lia.
  destruct (Hp (S (S (2 * n))) ltac:(lia)) as [_ Hb]. nia.
Qed.

Theorem cf_odd_decreasing : pos_cf -> forall n, (conv (2 * n + 3) < conv (2 * n + 1))%Q.
Proof.
  intros Hp n. apply (proj2 (conv_lt_iff Hp _ _)).
  replace (2 * n + 3)%nat with (S (S (2 * n + 1))) by lia.
  pose proof (diff2 (2 * n + 1)) as H.
  destruct (cfD_parity Hp (S n)) as [HD _].
  replace (2 * S n)%nat with (S (2 * n + 1)) in HD by lia.
  destruct (Hp (S (S (2 * n + 1))) ltac:(lia)) as [_ Hb]. nia.
Qed.

Lemma even_below_next_odd : pos_cf -> forall n, (conv (2 * n) < conv (2 * n + 1))%Q.
Proof.
  intros Hp n. apply (proj2 (conv_lt_iff Hp _ _)).
  pose proof (diff1 (2 * n)) as H.
  destruct (cfD_parity Hp n) as [_ HD].
  replace (2 * n + 1)%nat with (S (2 * n)) in * by lia. lia.
Qed.

Lemma even_chain : pos_cf -> forall m j, (conv (2 * m) <= conv (2 * (m + j)))%Q.
Proof.
  intros Hp m j. induction j as [|j IH].
  - rewrite Nat.add_0_r. apply Qle_refl.
  - apply (Qle_trans _ _ _ IH). apply Qlt_le_weak.
    replace (2 * (m + S j))%nat with (2 * (m + j) + 2)%nat by lia.
    apply cf_even_increasing; exact Hp.
Qed.

Lemma odd_chain : pos_cf -> forall m j, (conv (2 * (m + j) + 1) <= conv (2 * m + 1))%Q.
Proof.
  intros Hp m j. induction j as [|j IH].
  - rewrite Nat.add_0_r. apply Qle_refl.
  - refine (Qle_trans _ _ _ _ IH). apply Qlt_le_weak.
    replace (2 * (m + S j) + 1)%nat with (2 * (m + j) + 3)%nat by lia.
    apply cf_odd_decreasing; exact Hp.
Qed.

Theorem cf_even_below_odd : pos_cf -> forall m n, (conv (2 * m) < conv (2 * n + 1))%Q.
Proof.
  intros Hp m n.
  apply (Qle_lt_trans _ _ _ (even_chain Hp m n)).
  apply (Qlt_le_trans _ _ _ (even_below_next_odd Hp (m + n))).
  replace (m + n)%nat with (n + m)%nat by lia. apply odd_chain; exact Hp.
Qed.

(* ------------------------------------------------------------------ *)
(* 5. Nested bracketing, universal in K                                *)
(* ------------------------------------------------------------------ *)

Definition between (x y z : Q) : Prop := (x <= z <= y)%Q \/ (y <= z <= x)%Q.

Lemma between_l : forall x y, between x y x.
Proof. intros x y. destruct (Qlt_le_dec y x); [right|left]; split; lra. Qed.

Lemma between_r : forall x y, between x y y.
Proof. intros x y. destruct (Qlt_le_dec y x); [right|left]; split; lra. Qed.

Lemma between_hull : forall x y u v w,
  between x y u -> between x y v -> between u v w -> between x y w.
Proof.
  intros x y u v w H1 H2 H3.
  destruct (Qlt_le_dec y x) as [Hyx|Hxy]; [right|left];
  destruct H1 as [[]|[]]; destruct H2 as [[]|[]]; destruct H3 as [[]|[]];
  split; lra.
Qed.

Lemma next_between : pos_cf -> forall K,
  between (conv K) (conv (S K)) (conv (S (S K))).
Proof.
  intros Hp K.
  pose proof (diff2 K) as H2. pose proof (diff1 (S K)) as H1.
  rewrite cfD_S in H1. pose proof (cfD_nz Hp (S K)) as Hnz.
  destruct (Hp (S (S K)) ltac:(lia)) as [Ha Hb].
  destruct (Z.lt_total (cfD (S K)) 0) as [Hneg|[Hz|Hposd]]; [|contradiction|].
  - right. split.
    + apply (proj2 (conv_le_iff Hp _ _)). nia.
    + apply (proj2 (conv_le_iff Hp _ _)). nia.
  - left. split.
    + apply (proj2 (conv_le_iff Hp _ _)). nia.
    + apply (proj2 (conv_le_iff Hp _ _)). nia.
Qed.

Lemma cf_bracket_between : pos_cf -> forall j K,
  between (conv K) (conv (S K)) (conv (K + j)).
Proof.
  intros Hp j. induction j as [|j IH]; intro K.
  - rewrite Nat.add_0_r. apply between_l.
  - replace (K + S j)%nat with (S K + j)%nat by lia.
    apply (between_hull _ _ (conv (S K)) (conv (S (S K)))).
    + apply between_r.
    + apply next_between; exact Hp.
    + apply IH.
Qed.

(* NESTED BRACKETING (T1, every K, every M >= K, arbitrary positive a, b):
   min(C_K, C_(K+1)) <= C_M <= max(C_K, C_(K+1)). *)
Theorem cf_bracket : pos_cf -> forall K M, (K <= M)%nat ->
  (Qmin (conv K) (conv (S K)) <= conv M <= Qmax (conv K) (conv (S K)))%Q.
Proof.
  intros Hp K M HKM.
  replace M with (K + (M - K))%nat by lia.
  destruct (cf_bracket_between Hp (M - K) K) as [[H1 H2]|[H1 H2]]; split.
  - apply (Qle_trans _ _ _ (Q.le_min_l _ _) H1).
  - apply (Qle_trans _ _ _ H2 (Q.le_max_r _ _)).
  - apply (Qle_trans _ _ _ (Q.le_min_r _ _) H1).
  - apply (Qle_trans _ _ _ H2 (Q.le_max_l _ _)).
Qed.

(* Same statement in the (K-1, K) form of the task text, K >= 1. *)
Theorem cf_bracket_prev : pos_cf -> forall K M, (1 <= K)%nat -> (K <= M)%nat ->
  (Qmin (conv (K - 1)) (conv K) <= conv M <= Qmax (conv (K - 1)) (conv K))%Q.
Proof.
  intros Hp K M H1 H2. destruct K as [|K]; [lia|].
  replace (S K - 1)%nat with K by lia. apply cf_bracket; [exact Hp|lia].
Qed.

(* ------------------------------------------------------------------ *)
(* 6. Convergent difference and width                                  *)
(* ------------------------------------------------------------------ *)

Lemma conv_div : pos_cf -> forall K, (conv K == inject_Z (cfP K) / inject_Z (cfQ K))%Q.
Proof.
  intros Hp K. unfold conv. rewrite Qmake_Qdiv.
  rewrite Z2Pos.id by (apply cf_Q_pos; exact Hp). reflexivity.
Qed.

Lemma injZ_nz : forall z, z <> 0 -> ~ (inject_Z z == 0)%Q.
Proof.
  intros z Hz H. apply Hz. unfold Qeq in H. simpl in H. lia. Qed.

(* CONVERGENT DIFFERENCE (T1): C_(K+1) - C_K = D_(K+1) / (Q_(K+1) Q_K). *)
Theorem cf_conv_diff : pos_cf -> forall K,
  (conv (S K) - conv K == inject_Z (cfD (S K)) / (inject_Z (cfQ (S K)) * inject_Z (cfQ K)))%Q.
Proof.
  intros Hp K. rewrite !conv_div by exact Hp. rewrite <- diff1.
  unfold Z.sub. rewrite inject_Z_plus, inject_Z_opp, !inject_Z_mult.
  pose proof (cf_Q_pos Hp K). pose proof (cf_Q_pos Hp (S K)).
  field. split; apply injZ_nz; lia.
Qed.

Lemma Qabs_div_pos : forall z w, 0 < w ->
  (Qabs (inject_Z z / inject_Z w) == inject_Z (Z.abs z) / inject_Z w)%Q.
Proof.
  intros z w Hw. rewrite <- (Z2Pos.id w Hw). rewrite <- !Qmake_Qdiv. reflexivity.
Qed.

(* WIDTH (T1): |C_(K+1) - C_K| = prod_(k=1..K+1) a_k / (Q_(K+1) Q_K). *)
Theorem cf_width : pos_cf -> forall K,
  (Qabs (conv (S K) - conv K)
  == inject_Z (prodA (S K)) / (inject_Z (cfQ (S K)) * inject_Z (cfQ K)))%Q.
Proof.
  intros Hp K. rewrite (cf_conv_diff Hp K).
  pose proof (cf_Q_pos Hp K). pose proof (cf_Q_pos Hp (S K)).
  rewrite <- inject_Z_mult. rewrite Qabs_div_pos by nia.
  rewrite (cf_det_abs Hp). reflexivity.
Qed.

End CF.

(* ------------------------------------------------------------------ *)
(* 7. Fixed-K instances (T2 by vm_compute; T1 corollaries)            *)
(* ------------------------------------------------------------------ *)

(* e family: b_0 = 2, a_k = 1, b_k = 2(k+1)/3 if k mod 3 = 2, else 1. *)
Definition e_a (k : nat) : Z := 1.
Definition e_b (k : nat) : Z :=
  match k with
  | O => 2
  | S _ => if Nat.eqb (k mod 3) 2 then Z.of_nat (2 * (k + 1) / 3) else 1
  end.

(* 4/pi family: b_0 = 0, a_1 = 4, a_k = (k-1)^2 (k >= 2), b_k = 2k - 1. *)
Definition pi_a (k : nat) : Z := if Nat.eqb k 1 then 4 else (Z.of_nat k - 1).
Definition pi_b (k : nat) : Z := match k with O => 0 | S _ => 2 * Z.of_nat k - 1 end.

Lemma e_pos : pos_cf e_a e_b.
Proof.
  intros k Hk. split; [unfold e_a; lia|]. unfold e_b.
  destruct k as [|k]; [lia|].
  destruct (Nat.eqb (S k mod 3) 2); [|lia].
  assert (1 <= 2 * (S k + 1) / 3)%nat by (apply Nat.div_le_lower_bound; lia). lia.
Qed.

Lemma pi_pos : pos_cf pi_a pi_b.
Proof.
  intros k Hk. split.
  - unfold pi_a. destruct (Nat.eqb_spec k 1); [lia|].
    lia.
  - unfold pi_b. destruct k as [|k]; lia.
Qed.

(* --- e: the pair is (C_11, C_12) --- *)
Lemma e_C11 : (conv e_a e_b 11 == 23225 # 8544)%Q.
Proof. vm_compute. reflexivity. Qed.

Lemma e_C12 : (conv e_a e_b 12 == 25946 # 9545)%Q.
Proof. vm_compute. reflexivity. Qed.

Lemma e_order : (conv e_a e_b 12 < conv e_a e_b 11)%Q.
Proof. vm_compute. reflexivity. Qed.

Lemma e_width_exact : ((23225 # 8544) - (25946 # 9545) == 1 # 81552480)%Q.
Proof. vm_compute. reflexivity. Qed.

(* T2: listed deeper convergents C_11 .. C_40 checked one by one *)
Lemma e_finite_check :
  forallb (fun M => Qle_bool (25946 # 9545)%Q (conv e_a e_b M)
                    && Qle_bool (conv e_a e_b M) (23225 # 8544)%Q)
          (seq 11 30) = true.
Proof. vm_compute. reflexivity. Qed.

(* T1 corollary for the e family: EVERY convergent C_M, M >= 11. *)
Theorem e_bracket_all : forall M, (11 <= M)%nat ->
  (25946 # 9545 <= conv e_a e_b M <= 23225 # 8544)%Q.
Proof.
  intros M HM.
  pose proof (cf_bracket_between e_a e_b e_pos (M - 11) 11) as H.
  replace (11 + (M - 11))%nat with M in H by lia.
  pose proof e_C11. pose proof e_C12. pose proof e_order.
  destruct H as [[Hl Hr]|[Hl Hr]]; split; lra.
Qed.

(* --- 4/pi family: the pair is (C_11, C_12) --- *)
Lemma pi_C11 : (conv pi_a pi_b 11 == 54743776 # 17425485)%Q.
Proof. vm_compute. reflexivity. Qed.

Lemma pi_C12 : (conv pi_a pi_b 12 == 1013549056 # 322622685)%Q.
Proof. vm_compute. reflexivity. Qed.

Lemma pi_order : (conv pi_a pi_b 12 < conv pi_a pi_b 11)%Q.
Proof. vm_compute. reflexivity. Qed.

Lemma pi_width_exact :
  ((54743776 # 17425485) - (1013549056 # 322622685) == 32 # 1404735483)%Q.
Proof. vm_compute. reflexivity. Qed.

Lemma pi_finite_check :
  forallb (fun M => Qle_bool (1013549056 # 322622685)%Q (conv pi_a pi_b M)
                    && Qle_bool (conv pi_a pi_b M) (54743776 # 17425485)%Q)
          (seq 11 30) = true.
Proof. vm_compute. reflexivity. Qed.

Theorem pi_bracket_all : forall M, (11 <= M)%nat ->
  (1013549056 # 322622685 <= conv pi_a pi_b M <= 54743776 # 17425485)%Q.
Proof.
  intros M HM.
  pose proof (cf_bracket_between pi_a pi_b pi_pos (M - 11) 11) as H.
  replace (11 + (M - 11))%nat with M in H by lia.
  pose proof pi_C11. pose proof pi_C12. pose proof pi_order.
  destruct H as [[Hl Hr]|[Hl Hr]]; split; lra.
Qed.
