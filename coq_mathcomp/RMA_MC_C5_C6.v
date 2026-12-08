(* SPDX-License-Identifier: MIT *)
(* RMA C5 and C6.4 on MathComp matrices over rat. *)
From mathcomp Require Import all_boot all_order all_algebra.
From RMAMC Require Import RMA_MC_Tac RMA_MC_Base RMA_MC_C1_C4.
Import GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

(* C5 carrier: d >= 1, r >= 0, P in Mat(r,d), D in Mat(d,r), H in Sym(d), P*D*P = P. *)
Definition Nres d r (P : 'M[rat]_(r,d)) (D : 'M[rat]_(d,r)) : 'M[rat]_d := 1%:M - D *m P.

Lemma quad_pullR d r (A : 'M[rat]_(r,d)) (H : 'M[rat]_r) z :
  quad (A^T *m H *m A) z = quad H (A *m z).
Proof. by rewrite !quadE trmx_mul !mulmxA. Qed.

Lemma PN0 d r (P : 'M[rat]_(r,d)) D : P *m D *m P = P -> P *m Nres P D = 0.
Proof. by move=> e; rewrite /Nres mulmxBr mulmx1 mulmxA e subrr. Qed.

Theorem mc_C5_1 d r (P : 'M[rat]_(r,d)) (D : 'M[rat]_(d,r)) (H : 'M[rat]_d) :
  (0 < d)%N -> sym H -> P *m D *m P = P ->
  [/\ P *m Nres P D = 0,
      forall w : 'cV[rat]_d, P *m w = 0 -> Nres P D *m w = w &
      forall z : 'cV[rat]_d, z = D *m P *m z + Nres P D *m z].
Proof.
move=> _ _ e; split; first exact: PN0.
  by move=> w Pw; rewrite /Nres mulmxBl mul1mx -mulmxA Pw mulmx0 subr0.
by move=> z; rewrite /Nres mulmxBl mul1mx addrC subrK.
Qed.

Lemma HN0_HDP d r (P : 'M[rat]_(r,d)) D (H : 'M[rat]_d) :
  H *m Nres P D = 0 -> H = H *m D *m P.
Proof. by rewrite /Nres mulmxBr mulmx1 mulmxA => /eqP; rewrite subr_eq0 => /eqP. Qed.

Theorem mc_C5_2 d r (P : 'M[rat]_(r,d)) (D : 'M[rat]_(d,r)) (H : 'M[rat]_d) z :
  (0 < d)%N -> sym H -> P *m D *m P = P -> H *m Nres P D = 0 ->
  quad H z = quad (D^T *m H *m D) (P *m z) /\
  H = P^T *m D^T *m H *m D *m P.
Proof.
move=> _ /eqP sH _ hN.
have e1 := HN0_HDP hN.
have e2 : H = P^T *m D^T *m H.
  by rewrite -[LHS]sH [in LHS]e1 !trmx_mul sH mulmxA.
have e3 : H = P^T *m D^T *m H *m D *m P by rewrite {1}e1 {1}e2.
split=> //; rewrite -quad_pullR; congr quad.
by rewrite {1}e3 !mulmxA.
Qed.

Lemma bil_sym d (H : 'M[rat]_d) x y : sym H -> bil x H y = bil y H x.
Proof.
move=> /eqP sH; rewrite /bil.
transitivity ((x^T *m H *m y)^T 0 0); first by rewrite [RHS]mxE.
by rewrite !trmx_mul trmxK sH mulmxA.
Qed.

Definition wcol d r (P : 'M[rat]_(r,d)) D (j : 'I_d) : 'cV[rat]_d := col j (Nres P D).

Lemma quad0 d (H : 'M[rat]_d) : quad H 0 = 0.
Proof. by rewrite quadE mulmx0 mxE. Qed.

Theorem mc_C5_3 d r (P : 'M[rat]_(r,d)) (D : 'M[rat]_(d,r)) (H : 'M[rat]_d) :
  (0 < d)%N -> sym H -> P *m D *m P = P ->
  (forall j, quad H 0 = quad H (wcol P D j)) ->
  (forall i j, quad H (ev i) = quad H (ev i + wcol P D j)) ->
  H *m Nres P D = 0.
Proof.
move=> _ sH _ h0 h1; apply/matrixP => i j; rewrite [RHS]mxE.
have hw : bil (wcol P D j) H (wcol P D j) = 0 by rewrite -quad_bil -h0 quad0.
have := h1 i j; rewrite !quad_bil bilDl !bilDr hw addr0 (bil_sym _ (wcol P D j) sH) ?addrA.
move: (bil (ev i) H (ev i)) => a; set b := bil (wcol P D j) H (ev i) => e.
have hb : b + b = 0.
  transitivity ((a + b + b) - a); first by rring.
  by rewrite -e subrr.
have hb2 : (1 + 1) * b = 0 by rewrite mulrDl mul1r hb.
have {hb hb2} : b = 0.
  move/eqP: hb2; rewrite mulf_eq0 => /orP [h2|/eqP //].
  by move: h2; rewrite (_ : 1 + 1 = 2%:R) // pnatr_eq0.
move=> hb0; rewrite -hb0 /b (bil_sym _ _ sH) /bil /ev trmx_delta -rowE /wcol.
rewrite [RHS]mxE [LHS]mxE; apply: eq_bigr => k _; rewrite !mxE.
by [].
Qed.

Theorem mc_C5_4 d r (P : 'M[rat]_(r,d)) (D : 'M[rat]_(d,r)) (H : 'M[rat]_d) :
  (0 < d)%N -> sym H -> P *m D *m P = P -> H *m Nres P D != 0 ->
  (exists j, P *m 0 = P *m wcol P D j /\ quad H 0 != quad H (wcol P D j)) \/
  (exists i j, P *m ev i = P *m (ev i + wcol P D j) /\
               quad H (ev i) != quad H (ev i + wcol P D j)).
Proof.
move=> hd sH e hN.
have Pw j : P *m wcol P D j = 0 by rewrite /wcol colE mulmxA (PN0 e) mul0mx.
case: (boolP [exists j, quad H 0 != quad H (wcol P D j)]) => [/existsP [j hj]|h0].
  by left; exists j; rewrite Pw mulmx0.
case: (boolP [exists i, exists j, quad H (ev i) != quad H (ev i + wcol P D j)]).
  move=> /existsP [i /existsP [j hj]]; right; exists i, j.
  by rewrite mulmxDr Pw addr0.
move=> h1; exfalso; move/eqP: hN; apply; apply: mc_C5_3 => //.
  by move=> j; apply/eqP; move: h0; rewrite negb_exists => /forallP /(_ j); rewrite negbK.
move=> i j; apply/eqP; move: h1; rewrite negb_exists => /forallP /(_ i).
by rewrite negb_exists => /forallP /(_ j); rewrite negbK.
Qed.

Theorem mc_C5_5 d r (P : 'M[rat]_(r,d)) (D : 'M[rat]_(d,r)) (Hl : seq 'M[rat]_d) z :
  (0 < d)%N -> all (@sym d) Hl -> P *m D *m P = P ->
  (forall H, H \in Hl -> H *m Nres P D = 0) ->
  read Hl z = [seq quad (D^T *m H *m D) (P *m z) | H <- Hl].
Proof.
move=> hd sHl e hN; apply/eq_in_map => H hH.
by have [-> _] := mc_C5_2 z hd (allP sHl _ hH) e (hN _ hH).
Qed.

Theorem mc_C5_6 d r s (P : 'M[rat]_(r,d)) (D : 'M[rat]_(d,r)) (A : 'M[rat]_d) (C : 'M[rat]_(s,d)) :
  (0 < d)%N -> P *m D *m P = P ->
  ((C *m A) *m Nres P D = 0 ->
     forall z : 'cV[rat]_d, (C *m A) *m z = (C *m A) *m D *m P *m z) /\
  ((C *m A) *m Nres P D != 0 ->
     exists j, P *m wcol P D j = 0 /\ (C *m A) *m wcol P D j != 0).
Proof.
move=> _ e; set M := C *m A; split.
  move=> hN z; have := congr1 (fun X => X *m z) hN.
  by rewrite mul0mx /Nres mulmxBr mulmx1 mulmxBl !mulmxA => /eqP; rewrite subr_eq0 => /eqP.
move=> hN; have Pw j : P *m wcol P D j = 0 by rewrite /wcol colE mulmxA (PN0 e) mul0mx.
case: (boolP [exists j, M *m wcol P D j != 0]) => [/existsP [j hj]|h]; first by exists j.
exfalso; move/eqP: hN; apply; apply/matrixP => i j; rewrite [RHS]mxE.
move: h; rewrite negb_exists => /forallP /(_ j); rewrite negbK /wcol colE mulmxA -colE.
by move=> /eqP /matrixP /(_ i 0); rewrite [X in X = _]mxE [RHS]mxE.
Qed.

Theorem mc_C5_6C d r (P : 'M[rat]_(r,d)) (D : 'M[rat]_(d,r)) (A Ai : 'M[rat]_d) :
  (0 < d)%N -> P *m D *m P = P ->
  A *m Ai = 1%:M -> Ai *m A = 1%:M ->
  let M := 1%:M *m A in M *m Nres P D = 0 ->
  Nres P D = 0 /\ D *m P = 1%:M.
Proof.
move=> _ _ _ iA M hN.
have N0 : Nres P D = 0 by rewrite -[Nres P D]mul1mx -iA -mulmxA -[A]mul1mx hN mulmx0.
by split=> //; move/eqP: N0; rewrite /Nres subr_eq0 eq_sym => /eqP.
Qed.

Theorem mc_C5_7 d r (P : 'M[rat]_(r,d)) (D : 'M[rat]_(d,r)) (H : 'M[rat]_d) :
  (0 < d)%N -> sym H -> P *m D *m P = P ->
  (H *m Nres P D = 0 <-> H = (H *m D) *m P) /\
  (forall L : 'M[rat]_(d,r), H = L *m P -> H *m Nres P D = 0).
Proof.
move=> _ _ e; split.
  split; first exact: HN0_HDP.
  by move=> h; rewrite /Nres mulmxBr mulmx1 mulmxA -h subrr.
by move=> L ->; rewrite -mulmxA (PN0 e) mulmx0.
Qed.

(* ---------------- C6.4 ---------------- *)
Theorem mc_C6_4_aux r t (U : 'M[rat]_(r,t)) (V : 'M[rat]_(t,r)) :
  U *m V = 1%:M -> (r <= t)%N.
Proof.
move=> e; have := mxrankM_maxl U V; rewrite e mxrank1 => h.
exact: leq_trans h (rank_leq_col U).
Qed.

Theorem mc_C6_4 d m r t (W : 'M[rat]_(m, (d * d.+1)./2)) (B : 'M[rat]_(r, (d * d.+1)./2))
  (L : 'M[rat]_(m,r)) (R : 'M[rat]_(r,m)) (J : 'M[rat]_((d * d.+1)./2, r))
  (E : 'M[rat]_(t, (d * d.+1)./2)) (F : 'M[rat]_(m,t)) :
  (0 < d)%N ->
  W = L *m B -> B = R *m W -> B *m J = 1%:M -> W = F *m E -> (r <= t)%N.
Proof.
move=> _ _ eB eJ eW.
apply: (@mc_C6_4_aux r t (R *m F) (E *m J)).
by rewrite mulmxA -(mulmxA R) -eW -eB eJ.
Qed.
