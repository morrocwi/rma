(* SPDX-License-Identifier: MIT *)
(* RMA C7.1, C10.4, C11 on MathComp 2x2 matrices over rat. *)
From mathcomp Require Import all_boot all_order all_algebra.
From RMAMC Require Import RMA_MC_Tac RMA_MC_Base RMA_MC_C1_C4 RMA_MC_C9.
Import Order.Theory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Lemma scale2 s a b c e : s *: mx2 a b c e = mx2 (s * a) (s * b) (s * c) (s * e).
Proof. by apply: eq_mx2; rewrite !mxE. Qed.
Lemma add2 a b c e a' b' c' e' :
  mx2 a b c e + mx2 a' b' c' e' = mx2 (a + a') (b + b') (c + c') (e + e').
Proof. by apply: eq_mx2; rewrite !mxE. Qed.
Lemma opp2 a b c e : - mx2 a b c e = mx2 (- a) (- b) (- c) (- e).
Proof. by apply: eq_mx2; rewrite !mxE. Qed.

(* C7 carrier: d=2, 0 <= lambda < 1, q = (1-lambda)/(1+lambda). *)
Definition qof (l : rat) := (1 - l) / (1 + l).
Definition Aq (q : rat) := mx2 0 (- q) 1 0.
Definition Hq (l q : rat) := mx2 0 0 0 (l * (q + 1) ^+ 2).

Theorem mc_C7_1 l : 0 <= l < 1 ->
  let q := qof l in
  [/\ Aq q *m Aq q = (- q) *: 1%:M,
      (Aq q) ^+ 4 = (q ^+ 2) *: 1%:M,
      l = 0 -> Aq q *m Aq q = - 1%:M /\ (Aq q)^T *m Aq q = 1%:M &
      l = 1 / 2%:R -> q = 1 / 3%:R /\ Aq q *m Aq q = (- (1 / 3%:R)) *: 1%:M].
Proof.
move=> _ q.
have A2 : Aq q *m Aq q = (- q) *: 1%:M.
  by rewrite /Aq mul2 one2 scale2; congr mx2; rring.
split=> //.
- rewrite (_ : 4 = 2 + 2)%N // exprD !expr2 -!mulmxE A2 -scalemxAl mul1mx.
  by rewrite scalerA one2 !scale2; congr mx2; rring.
- move=> l0; have q1 : q = 1 by rewrite /q /qof l0.
  rewrite A2 q1 /Aq tr2 mul2 one2 scale2 opp2; split; congr mx2; rring.
- move=> lh; have q3 : q = 1 / 3%:R by rewrite /q /qof lh; apply/eqP.
  by rewrite A2 q3.
Qed.

(* C10.4 *)
Definition quiet := scalar_step 2%:R 0.
Definition loss := scalar_step 2%:R (1 / 2%:R).
Definition sel_hist (z : 'cV[rat]_2) (T : Tape) (c : rat) : op 2 :=
  if (0 < size T)%N && (c < last 0 T) then loss else quiet.

Theorem mc_C10_4 :
  let z := v2 1 1 in
  [/\ sel_hist z [::] 0 = quiet, sel_hist z [:: 1] 0 = loss,
      opA quiet *m z = v2 (-1) 1, opA loss *m z = v2 (- (1 / 3%:R)) 1 &
      opA quiet *m z != opA loss *m z].
Proof.
have e0 : opA quiet *m v2 1 1 = v2 (-1) 1.
  by rewrite /quiet /scalar_step /= /sA mulv2; congr v2; apply/eqP.
have e1 : opA loss *m v2 1 1 = v2 (- (1 / 3%:R)) 1.
  by rewrite /loss /scalar_step /= /sA mulv2; congr v2; apply/eqP.
split=> //; rewrite e0 e1; apply/negP => /eqP /matrixP /(_ 0 0).
by rewrite !mxE /= => /eqP.
Qed.

(* C11 carrier: d = 2, words of length four. *)
Definition Q0 := scalar_step 2%:R 0.
Definition L0 := scalar_step 2%:R (1 / 2%:R).
Definition p11 := fold [:: L0; Q0; Q0; Q0].
Definition q11 := fold [:: Q0; Q0; L0; Q0].
Definition z11 := v2 1 1.

Ltac norm11 :=
  rewrite /p11 /q11 /fold /= /star /= /pull_list /= /pull /Q0 /L0 /scalar_step /= /sA /sH
    ?one2 !tr2 !mul2.

Theorem mc_C11_1 :
  endpoint p11 = mx2 1 0 0 (1 / 3%:R) /\ endpoint q11 = mx2 1 0 0 (1 / 3%:R) /\
  aggregate p11 = mx2 0 0 0 (8%:R / 9%:R) /\ aggregate q11 = mx2 0 0 0 (8%:R / 9%:R).
Proof.
rewrite /endpoint /aggregate /total; norm11.
rewrite ?big_cons ?big_nil ?addr0; do 8 rewrite ?tr2 ?mul2 ?add2.
by split; [|split; [|split]]; congr mx2; rewrite /sa /sb /sc; apply/eqP.
Qed.

Theorem mc_C11_2 :
  read (forms p11) z11 = [:: 8%:R / 9%:R; 0; 0; 0] /\
  read (forms q11) z11 = [:: 0; 0; 8%:R / 9%:R; 0] /\
  E1 p11 q11 /\ ~ E2 p11 q11.
Proof.
have [r1 r2] : read (forms p11) z11 = [:: 8%:R / 9%:R; 0; 0; 0] /\
               read (forms q11) z11 = [:: 0; 0; 8%:R / 9%:R; 0].
  rewrite /forms /read /z11; norm11; do 8 rewrite ?tr2 ?mul2 ?add2; rewrite !quad2 /sa /sb /sc.
  by split; apply/eqP.
have [e1 [e2 [a1 a2]]] := mc_C11_1.
split=> //; split=> //; split.
  split; first by move: e1 e2; rewrite /endpoint => -> ->.
  by move: a1 a2; rewrite /aggregate => -> ->.
by move=> [_ hf]; move: r1; rewrite /forms hf r2 => /eqP.
Qed.

Theorem mc_C11_3 :
  let encode (p : op 2) := (endpoint p, aggregate p) in
  let target (p : op 2) := read (forms p) z11 in
  encode p11 = encode q11 /\ target p11 <> target q11 /\
  forall (Dec : 'M[rat]_2 * 'M[rat]_2 -> seq rat),
    ~ (Dec (encode p11) = target p11 /\ Dec (encode q11) = target q11).
Proof.
move=> encode target.
have [e1 [e2 [a1 a2]]] := mc_C11_1.
have [r1 [r2 _]] := mc_C11_2.
have ee : encode p11 = encode q11 by rewrite /encode e1 e2 a1 a2.
have nt : target p11 <> target q11 by rewrite /target r1 r2 => /eqP.
split=> //; split=> // Dec [h1 h2]; apply: nt; by rewrite -h1 -h2 ee.
Qed.
