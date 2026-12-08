(* SPDX-License-Identifier: MIT *)
(* RMA C7.2-C7.6 on MathComp matrices over rat.
   C7 carrier: d = 2, rational arithmetic, finite words.
   Step i (i = 1..n) has 0 <= lambda_i < 1, q_i = (1-lambda_i)/(1+lambda_i),
   A(q_i) = [[0,-q_i],[1,0]], H(lambda_i,q_i) = [[0,0],[0,lambda_i*(q_i+1)^2]]. *)
From mathcomp Require Import all_boot all_order all_algebra.
From RMAMC Require Import RMA_MC_Tac RMA_MC_Base RMA_MC_C1_C4 RMA_MC_C5_C6
  RMA_MC_C9 RMA_MC_C7_C11 RMA_MC_C6L.
Import Order.Theory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Definition C7dom (n : nat) (lam : nat -> rat) := forall i, (0 < i <= n)%N -> 0 <= lam i < 1.
Definition As7 (lam : nat -> rat) (i : nat) := Aq (qof (lam i)).
Definition Hs7 (lam : nat -> rat) (i : nat) := Hq (lam i) (qof (lam i)).
Definition U7 lam i := Upre (As7 lam) i.
Definition J7 lam i := Jf (As7 lam) (Hs7 lam) i.
Definition Js7 lam n := [seq J7 lam i | i <- iota 1 n].

Definition diag_nz (M : 'M[rat]_2) := exists a b, [/\ a != 0, b != 0 & M = mx2 a 0 0 b].
Definition anti_nz (M : 'M[rat]_2) := exists a b, [/\ a != 0, b != 0 & M = mx2 0 a b 0].

Lemma qof_gt0 l : 0 <= l < 1 -> 0 < qof l.
Proof.
move=> /andP [l0 l1]; rewrite /qof divr_gt0 // ?subr_gt0 //.
by rewrite (lt_le_trans ltr01) // lerDl.
Qed.

(* ---------- C7.2 ---------- *)
Theorem mc_C7_2 n lam : C7dom n lam ->
  forall i, (i <= n)%N -> if odd i then anti_nz (U7 lam i) else diag_nz (U7 lam i).
Proof.
move=> hdom; elim=> [|i IH] hi /=.
  by exists 1, 1; split => //; rewrite /U7 /= one2.
have q0 : 0 < qof (lam i.+1) by apply: qof_gt0; apply: hdom; rewrite hi.
have qn : - qof (lam i.+1) != 0 by rewrite oppr_eq0 lt0r_neq0.
have := IH (ltnW hi); rewrite /U7 /= -/(U7 lam i) /As7 /Aq.
case: (odd i) => /= [[a [b [na nb ->]]]|[a [b [na nb ->]]]].
- exists (- qof (lam i.+1) * b), a; split => //; first by rewrite mulf_neq0.
  by rewrite mul2; congr mx2; rring.
- exists (- qof (lam i.+1) * b), a; split => //; first by rewrite mulf_neq0.
  by rewrite mul2; congr mx2; rring.
Qed.

(* Explicit form of J_i: diagonal, one coordinate, beta = 0 iff lambda_i = 0. *)
Lemma J7_form n lam i : C7dom n lam -> (0 < i <= n)%N ->
  exists beta : rat, (beta == 0) = (lam i == 0) /\
    J7 lam i = if odd i then mx2 0 0 0 beta else mx2 beta 0 0 0.
Proof.
move=> hdom /andP [i0 hi]; case: i i0 hi => // j _ hi.
have [l0 l1] : 0 <= lam j.+1 /\ lam j.+1 < 1 by apply/andP; apply: hdom; rewrite hi.
have q1 : qof (lam j.+1) + 1 != 0.
  by rewrite lt0r_neq0 // addr_gt0 // qof_gt0 // l0 l1.
have hU := mc_C7_2 hdom (ltnW hi).
rewrite /J7 /Jf /= -/(U7 lam j) /Hs7 /Hq.
set c := lam j.+1 * (qof (lam j.+1) + 1) ^+ 2.
have hc : (c == 0) = (lam j.+1 == 0).
  by rewrite /c mulf_eq0 expf_eq0 /= (negbTE q1) orbF.
move: hU; rewrite /=.
case: (odd j) => /= [[a [b [na nb ->]]]|[a [b [na nb ->]]]].
- exists (b * c * b); split.
    by rewrite !mulf_eq0 (negbTE nb) (negbTE q1) /= ?orbF.
  by rewrite tr2 !mul2; congr mx2; rring.
- exists (b * c * b); split.
    by rewrite !mulf_eq0 (negbTE nb) (negbTE q1) /= ?orbF.
  by rewrite tr2 !mul2; congr mx2; rring.
Qed.

(* ---------- C7.3 ---------- *)
Theorem mc_C7_3 n lam : C7dom n lam ->
  forall i, (0 < i <= n)%N -> J7 lam i 0 1 = 0 /\ J7 lam i 1 0 = 0.
Proof.
move=> hdom i hi; have [beta [_ ->]] := J7_form hdom hi.
by case: (odd i); rewrite !mxE.
Qed.

(* ---------- C7.4 ---------- *)
Definition L74 n lam : 'M[rat]_(n, 2) := \matrix_(a < n, c < 2) J7 lam a.+1 c c.

Lemma L74E n lam (a : 'I_n) c : L74 n lam a c = J7 lam a.+1 c c.
Proof. by rewrite mxE. Qed.
Lemma v2E0 x y : v2 x y 0 0 = x. Proof. by rewrite mxE. Qed.
Lemma v2E1 x y : v2 x y 1 0 = y. Proof. by rewrite mxE. Qed.

Theorem mc_C7_4 n lam x y : C7dom n lam ->
  read (Js7 lam n) (v2 x y) = cvseq (L74 n lam *m v2 (x * x) (y * y)).
Proof.
move=> hdom; rewrite /read /Js7 /cvseq -map_comp.
pose G (a : nat) := J7 lam a.+1 0 0 * (x * x) + J7 lam a.+1 1 1 * (y * y).
transitivity [seq G a | a <- iota 0 n].
  have -> : iota 1 n = map (addn 1) (iota 0 n) by rewrite -iotaDl.
  rewrite -map_comp; apply/eq_in_map => a; rewrite mem_iota => /andP [_ ha] /=.
  have ha' : (0 < a.+1 <= n)%N by [].
  have [h01 h10] := mc_C7_3 hdom ha'.
  rewrite add1n (eq_mx2 (M := J7 lam a.+1) (erefl _) h01 h10 (erefl _)) quad2 /G !mxE /=.
  rring.
rewrite -val_enum_ord -map_comp; apply: eq_map => a /=.
by rewrite mxE big2 !L74E !v2E0 !v2E1.
Qed.

(* ---------- lifted coordinates for d = 2: [x*x, x*y, y*y] ---------- *)
Lemma enum_I2 : enum 'I_2 = [:: 0; 1].
Proof. by apply: (inj_map val_inj); rewrite val_enum_ord. Qed.

Lemma Jd2 : Jd 2 = [:: (0, 0); (0, 1); (1, 1)].
Proof. by rewrite /Jd enum_I2. Qed.

Lemma rowH2 (H : 'M[rat]_2) (k : 'I_(sdim 2)) :
  rowH H 0 k = nth 0 [:: H 0 0; 2%:R * H 0 1; H 1 1] k.
Proof. by rewrite mxE Jd2 /rowc; case: k => [[|[|[|//]]] hk]. Qed.

Lemma liftz2 x y (k : 'I_(sdim 2)) :
  liftz (v2 x y) k 0 = nth 0 [:: x * x; x * y; y * y] k.
Proof. by rewrite mxE Jd2 /liftc; case: k => [[|[|[|//]]] hk]; rewrite /= !mxE. Qed.

Lemma WofE d (Hl : seq 'M[rat]_d) a k : Wof Hl a k = rowH (nth 0 Hl a) 0 k.
Proof. by rewrite mxE. Qed.

Lemma size_Js7 lam n : size (Js7 lam n) = n.
Proof. by rewrite size_map size_iota. Qed.

Lemma nth_Js7 lam n a : (a < n)%N -> nth 0 (Js7 lam n) a = J7 lam a.+1.
Proof. by move=> ha; rewrite (nth_map 0%N) ?size_iota // nth_iota // add1n. Qed.

(* ---------- C7.5 ---------- *)
Definition evp n (lam : nat -> rat) := has (fun i => (0 < lam i) && ~~ odd i) (iota 1 n).
Definition odp n (lam : nat -> rat) := has (fun i => (0 < lam i) && odd i) (iota 1 n).
Definition r75 n (lam : nat -> rat) := (evp n lam + odp n lam)%N.

Lemma Wrow n lam (a : 'I_(size (Js7 lam n))) : C7dom n lam ->
  exists beta : rat, (beta != 0) = (0 < lam a.+1) /\
    forall k : 'I_(sdim 2), Wof (Js7 lam n) a k =
      if odd a.+1 then nth 0 [:: 0; 0; beta] k else nth 0 [:: beta; 0; 0] k.
Proof.
move=> hdom; have ha : (a < n)%N by move: (nat_of_ord a) (ltn_ord a) => a0; rewrite size_Js7.
have ha' : (0 < a.+1 <= n)%N by [].
have [l0 _] : 0 <= lam a.+1 /\ lam a.+1 < 1 by apply/andP; apply: hdom.
have [beta [hb hJ]] := J7_form hdom ha'.
exists beta; split; first by rewrite lt0r l0 andbT hb.
move=> k; rewrite WofE nth_Js7 // rowH2 hJ.
by case: (odd a.+1); case: k => [[|[|[|//]]] hk]; rewrite /= !mxE /= ?mulr0.
Qed.

Lemma lower_cert m r (W : 'M[rat]_(m, sdim 2)) (R : 'M[rat]_(r, m)) (Jm : 'M[rat]_(sdim 2, r)) :
  R *m W *m Jm = 1%:M ->
  forall t (F : 'M[rat]_(m, t)) (E : 'M[rat]_(t, sdim 2)), W = F *m E -> (r <= t)%N.
Proof.
move=> e t F E eW; apply: (@mc_C6_4_aux r t (R *m F) (E *m Jm)).
by rewrite mulmxA -(mulmxA R) -eW.
Qed.

Lemma minfac_rank m r (W : 'M[rat]_(m, sdim 2)) :
  (exists (F : 'M[rat]_(m, r)) (E : 'M[rat]_(r, sdim 2)), W = F *m E) ->
  (forall t (F : 'M[rat]_(m, t)) (E : 'M[rat]_(t, sdim 2)), W = F *m E -> (r <= t)%N) ->
  \rank W = r.
Proof.
move=> [F [E ->]] hmin; apply/eqP; rewrite eqn_leq.
rewrite (leq_trans (mxrankM_maxl F E) (rank_leq_col F)) /=.
by apply: (hmin _ (col_base (F *m E)) (row_base (F *m E))); rewrite mulmx_base.
Qed.

Lemma sum_delta m (b : 'I_m) (f : 'I_m -> rat) : \sum_(a < m) (a == b)%:R * f a = f b.
Proof.
rewrite (bigD1 b) //= eqxx mul1r big1 ?addr0 // => a /negbTE ->.
by rewrite mul0r.
Qed.

Lemma ord3 (k : 'I_3) : k = 0 :> nat \/ k = 1 :> nat \/ k = 2 :> nat.
Proof. by case: k => [[|[|[|//]]] hk]; [left|right; left|right; right]. Qed.

Lemma big3 (F : 'I_(sdim 2) -> rat) :
  \sum_(k < sdim 2) F k = F 0 + F 1 + F 2%:R.
Proof.
rewrite !big_ord_recl big_ord0 addr0 addrA.
by congr (F _ + F _ + F _); apply: val_inj.
Qed.

Lemma k3E (k : 'I_(sdim 2)) : k = 0 \/ k = 1 \/ k = 2%:R.
Proof.
by case: k => [[|[|[|//]]] hk]; [left|right; left|right; right]; apply: val_inj.
Qed.

Lemma sel_mul m p (sel : 'I_p -> 'I_m) (W : 'M[rat]_(m, sdim 2)) u k :
  ((\matrix_(u0 < p, a < m) (a == sel u0)%:R) *m W) u k = W (sel u) k.
Proof.
rewrite mxE -[RHS](sum_delta (sel u) (fun a => W a k)).
by apply: eq_bigr => a _; rewrite mxE.
Qed.

Lemma Wshape n (lam : nat -> rat) (hdom : C7dom n lam) (a : 'I_(size (Js7 lam n))) :
  [/\ (Wof (Js7 lam n)) a 1 = 0,
      odd a.+1 -> (Wof (Js7 lam n)) a 0 = 0 /\ ((Wof (Js7 lam n)) a 2%:R != 0) = (0 < lam a.+1) &
      ~~ odd a.+1 -> (Wof (Js7 lam n)) a 2%:R = 0 /\ ((Wof (Js7 lam n)) a 0 != 0) = (0 < lam a.+1)].
Proof.
have [beta [hb hW]] := Wrow a hdom.
rewrite !hW; case: (odd a.+1) => /=; split=> //.
Qed.

Lemma mem_row n (lam : nat -> rat) (a : 'I_(size (Js7 lam n))) : a.+1 \in iota 1 n.
Proof.
by rewrite mem_iota add1n ltnS /=; move: (nat_of_ord a) (ltn_ord a) => a0; rewrite size_Js7.
Qed.

Lemma row_of n (lam : nat -> rat) (i : nat) : i \in iota 1 n -> exists a : 'I_(size (Js7 lam n)), a.+1 = i.
Proof.
rewrite mem_iota add1n => /andP [i0 hi].
have ha : (i.-1 < size (Js7 lam n))%N by rewrite size_Js7 -ltnS prednK.
by exists (Ordinal ha); rewrite /= prednK.
Qed.

Lemma present n (lam : nat -> rat) (par : bool) :
  has (fun i => (0 < lam i) && (odd i == par)) (iota 1 n) ->
  exists a : 'I_(size (Js7 lam n)), odd a.+1 = par /\ 0 < lam a.+1.
Proof.
move=> /hasP [i hi /andP [hl /eqP hp]]; have [a ha] := row_of lam hi.
by exists a; rewrite ha.
Qed.

Lemma absent n (lam : nat -> rat) (par : bool) :
  ~~ has (fun i => (0 < lam i) && (odd i == par)) (iota 1 n) ->
  forall a : 'I_(size (Js7 lam n)), odd a.+1 = par -> ~~ (0 < lam a.+1).
Proof.
move=> /hasPn h a hp; have := h _ (mem_row a); rewrite hp eqxx andbT //.
Qed.

Lemma evpE n (lam : nat -> rat) : evp n lam = has (fun i => (0 < lam i) && (odd i == false)) (iota 1 n).
Proof. by apply: eq_has => i; rewrite eqbF_neg. Qed.
Lemma odpE n (lam : nat -> rat) : odp n lam = has (fun i => (0 < lam i) && (odd i == true)) (iota 1 n).
Proof. by apply: eq_has => i; rewrite eqb_id. Qed.

Lemma col0_zero n (lam : nat -> rat) (hdom : C7dom n lam) : ~~ evp n lam -> forall a : 'I_(size (Js7 lam n)), (Wof (Js7 lam n)) a 0 = 0.
Proof.
rewrite evpE => he a; have [_ ho hev] := Wshape hdom a.
case hpa: (odd a.+1); first by case: ho.
have [_ e] := hev (negbT hpa); apply/eqP; rewrite -[_ == _]negbK e.
exact: (absent he hpa).
Qed.

Lemma col2_zero n (lam : nat -> rat) (hdom : C7dom n lam) : ~~ odp n lam -> forall a : 'I_(size (Js7 lam n)), (Wof (Js7 lam n)) a 2%:R = 0.
Proof.
rewrite odpE => he a; have [_ ho hev] := Wshape hdom a.
case hpa: (odd a.+1); last by case: hev; rewrite ?hpa.
have [_ e] := ho hpa; apply/eqP; rewrite -[_ == _]negbK e.
exact: (absent he hpa).
Qed.

Lemma ev_row n (lam : nat -> rat) (hdom : C7dom n lam) : evp n lam -> exists ae : 'I_(size (Js7 lam n)), (Wof (Js7 lam n)) ae 0 != 0 /\ (Wof (Js7 lam n)) ae 2%:R = 0.
Proof.
rewrite evpE => /present [a [hp hl]]; exists a.
have [_ _ hev] := Wshape hdom a; have [e2 e0] := hev (negbT hp).
by rewrite e0 hl e2.
Qed.

Lemma od_row n (lam : nat -> rat) (hdom : C7dom n lam) : odp n lam -> exists ao : 'I_(size (Js7 lam n)), (Wof (Js7 lam n)) ao 2%:R != 0 /\ (Wof (Js7 lam n)) ao 0 = 0.
Proof.
rewrite odpE => /present [a [hp hl]]; exists a.
have [_ ho _] := Wshape hdom a; have [e0 e2] := ho hp.
by rewrite e2 hl e0.
Qed.


Lemma cert m p (W0 : 'M[rat]_(m, sdim 2)) (sel : 'I_p -> 'I_m) (c : 'I_p -> 'I_(sdim 2)) :
  (forall u v, W0 (sel u) (c v) / W0 (sel v) (c v) = (u == v)%:R) ->
  (\matrix_(u < p, a < m) (a == sel u)%:R) *m W0 *m
  (\matrix_(k < sdim 2, v < p) ((k == c v)%:R / W0 (sel v) (c v))) = 1%:M.
Proof.
move=> h; apply/matrixP => u v; rewrite mxE.
rewrite (eq_bigr (fun k => W0 (sel u) k * ((k == c v)%:R / W0 (sel v) (c v)))); last first.
  by move=> k _; rewrite sel_mul mxE.
rewrite (bigD1 (c v)) //= eqxx mul1r big1 ?addr0; last first.
  by move=> k /negbTE ->; rewrite mul0r mulr0.
by rewrite h mxE.
Qed.

Lemma fac1 m (W0 : 'M[rat]_(m, sdim 2)) (c : 'I_(sdim 2)) :
  (forall a k, k != c -> W0 a k = 0) ->
  W0 = (\matrix_(a < m, u < 1) W0 a c) *m (\matrix_(u < 1, k < sdim 2) (k == c)%:R).
Proof.
move=> h; apply/matrixP => a k; rewrite [RHS]mxE big_ord1 !mxE.
by case: (eqVneq k c) => [->|nk]; rewrite ?mulr1 // mulr0; exact: h.
Qed.

Lemma fac2 m (W0 : 'M[rat]_(m, sdim 2)) :
  (forall a, W0 a 1 = 0) ->
  W0 = (\matrix_(a < m, u < 2) (if u == 0 then W0 a 0 else W0 a 2%:R)) *m
       (\matrix_(u < 2, k < sdim 2) (if u == 0 then (k == 0)%:R else (k == 2%:R)%:R)).
Proof.
move=> W1; apply/matrixP => a k; rewrite [RHS]mxE big2 !mxE /=.
by case: (k3E k) => [->|[->|->]]; rewrite /= ?W1 ?mulr0 ?mulr1 ?addr0 ?add0r.
Qed.

Theorem mc_C7_5 n lam : C7dom n lam ->
  let W := Wof (Js7 lam n) in
  let r := r75 n lam in
  [/\ exists (F : 'M[rat]_(size (Js7 lam n), r)) (E : 'M[rat]_(r, sdim 2)), W = F *m E,
      forall t (F : 'M[rat]_(size (Js7 lam n), t)) (E : 'M[rat]_(t, sdim 2)),
        W = F *m E -> (r <= t)%N,
      \rank W = r & (r <= 2)%N].
Proof.
move=> hdom W r.
suff [hex hmin] : (exists (F : 'M[rat]_(size (Js7 lam n), r)) (E : 'M[rat]_(r, sdim 2)), W = F *m E) /\
    (forall t (F : 'M[rat]_(size (Js7 lam n), t)) (E : 'M[rat]_(t, sdim 2)), W = F *m E -> (r <= t)%N).
  split=> //; first exact: minfac_rank.
  by rewrite /r /r75; case: evp; case: odp.
have W1 a : W a 1 = 0 by have [] := Wshape hdom a.
rewrite /r /r75; case he: (evp n lam); case ho: (odp n lam) => /=.
- (* both present: r = 2 *)
  have [ae [nae ae2]] := ev_row hdom he; have [ao [nao ao0]] := od_row hdom ho.
  split; first by eexists; eexists; exact: fac2.
  apply: (lower_cert (cert (sel := fun u : 'I_2 => if u == 0 then ae else ao)
                           (c := fun v : 'I_2 => if v == 0 then 0 else 2%:R) _)).
  move=> u v; case: (ord2 u) => ->; case: (ord2 v) => -> /=;
    by rewrite ?ae2 ?ao0 ?mul0r ?divff.
- (* even only: r = 1 *)
  have [ae [nae ae2]] := ev_row hdom he; have c2 := col2_zero hdom (negbT ho).
  split.
    eexists; eexists; apply: (fac1 (c := 0)) => a k nk.
    by case: (k3E k) nk => [->|[->|->]]; rewrite ?eqxx // => _; rewrite ?W1 ?c2.
  apply: (lower_cert (cert (sel := fun _ : 'I_1 => ae) (c := fun _ : 'I_1 => 0) _)).
  by move=> u v; rewrite !ord1 divff.
- (* odd only: r = 1 *)
  have [ao [nao ao0]] := od_row hdom ho; have c0 := col0_zero hdom (negbT he).
  split.
    eexists; eexists; apply: (fac1 (c := 2%:R)) => a k nk.
    by case: (k3E k) nk => [->|[->|->]]; rewrite ?eqxx // => _; rewrite ?W1 ?c0.
  apply: (lower_cert (cert (sel := fun _ : 'I_1 => ao) (c := fun _ : 'I_1 => 2%:R) _)).
  by move=> u v; rewrite !ord1 divff.
- (* none present: r = 0 *)
  have c0 := col0_zero hdom (negbT he); have c2 := col2_zero hdom (negbT ho).
  split=> //; exists 0, 0; rewrite mul0mx.
  by apply/matrixP => a k; rewrite [RHS]mxE; case: (k3E k) => [->|[->|->]]; rewrite ?W1 ?c0 ?c2.
Qed.

