/-
RMA core subset: independent Lean 4 + Mathlib cross-check.
Statements: docs/STATEMENTS_v0.3.1.md (corrected contract) of the rma repository.
Scalars are ℚ. Matrices are `Matrix (Fin m) (Fin n) ℚ`. The Tape is `List ℚ`.
No ℝ, no limit, no topology is used in any definition or proof.
Every section carrier and common hypothesis is kept as an explicit hypothesis,
even where the proof does not consume it (hence the unused-variable linter is off).
-/
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

set_option linter.unusedVariables false

namespace RMA

open Matrix

/-! ## D01-D07 carrier -/

abbrev Mat (r c : ℕ) := Matrix (Fin r) (Fin c) ℚ
abbrev Vec (d : ℕ) := Fin d → ℚ

/-- `Sym(d)` membership. -/
def IsSym {d : ℕ} (H : Mat d d) : Prop := Hᵀ = H

/-- D03 quadratic readout, written as the literal finite double sum. -/
def quad {d : ℕ} (H : Mat d d) (z : Vec d) : ℚ := ∑ i, ∑ j, z i * H i j * z j

/-- D03 ordered readout list. -/
def read {d : ℕ} (Hs : List (Mat d d)) (z : Vec d) : List ℚ := Hs.map (fun H => quad H z)

/-- D03 aggregate; the empty total is `O_d`. -/
def total {d : ℕ} (Hs : List (Mat d d)) : Mat d d := Hs.sum

/-- D04 operator `P(A,Hlist)`. -/
@[ext] structure Op (d : ℕ) where
  A : Mat d d
  forms : List (Mat d d)

/-- D04 carrier: every listed form is in `Sym(d)`. -/
def OpSym {d : ℕ} (p : Op d) : Prop := ∀ H ∈ p.forms, IsSym H

/-- D04 action `run(p,z,T) = (Az, T ++ read(Hlist,z))`. -/
def run {d : ℕ} (p : Op d) (z : Vec d) (T : List ℚ) : Vec d × List ℚ :=
  (p.A *ᵥ z, T ++ read p.forms z)

/-- D02 pullback `pull(A,H) = Aᵀ H A` (general shapes). -/
def pull {r d : ℕ} (A : Mat r d) (H : Mat r r) : Mat d d := Aᵀ * H * A

/-- D05 composition: `p` first, then `q`. -/
def star {d : ℕ} (p q : Op d) : Op d :=
  ⟨q.A * p.A, p.forms ++ q.forms.map (pull p.A)⟩

/-- D05 unit. -/
def unit (d : ℕ) : Op d := ⟨1, []⟩

/-! ### Basic lemmas -/

lemma quad_eq_dot {d : ℕ} (H : Mat d d) (z : Vec d) : quad H z = z ⬝ᵥ (H *ᵥ z) := by
  simp only [quad, dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  ring

/-- Pullback lemma: `quad(Aᵀ K A, z) = quad(K, A z)`. -/
lemma quad_pull {r d : ℕ} (A : Mat r d) (K : Mat r r) (z : Vec d) :
    quad (pull A K) z = quad K (A *ᵥ z) := by
  rw [quad_eq_dot, quad_eq_dot, pull, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec, vecMul_transpose]

lemma pull_mul {d : ℕ} (A B K : Mat d d) : pull (B * A) K = pull A (pull B K) := by
  simp only [pull, transpose_mul, Matrix.mul_assoc]

lemma pull_one {d : ℕ} (K : Mat d d) : pull (1 : Mat d d) K = K := by
  simp [pull]

/-! ## RMA-C1 — Ordered Tape composition (carrier D01-D06, d ≥ 1, forms in Sym(d)) -/

theorem rma_c1_1_compose_run {d : ℕ} (hd : 1 ≤ d) (p q : Op d) (hp : OpSym p) (hq : OpSym q)
    (z : Vec d) (T : List ℚ) :
    run (star p q) z T = run q (run p z T).1 (run p z T).2 := by
  simp only [run, star, read, List.map_append, List.map_map, List.append_assoc, Prod.mk.injEq]
  refine ⟨(mulVec_mulVec _ _ _).symm, ?_⟩
  congr 2
  apply List.map_congr_left
  intro K _
  exact quad_pull _ _ _

theorem rma_c1_2_assoc {d : ℕ} (hd : 1 ≤ d) (p q r : Op d)
    (hp : OpSym p) (hq : OpSym q) (hr : OpSym r) :
    star (star p q) r = star p (star q r) := by
  simp only [star, List.map_append, List.map_map, List.append_assoc, Op.mk.injEq]
  refine ⟨(Matrix.mul_assoc _ _ _).symm, ?_⟩
  congr 2
  apply List.map_congr_left
  intro K _
  exact pull_mul _ _ _

theorem rma_c1_3_identity {d : ℕ} (hd : 1 ≤ d) (p : Op d) (hp : OpSym p) :
    star (unit d) p = p ∧ star p (unit d) = p := by
  constructor
  · cases p with
    | mk A Hs =>
      simp only [star, unit, Matrix.mul_one, List.nil_append, Op.mk.injEq, true_and]
      conv_rhs => rw [← List.map_id Hs]
      apply List.map_congr_left
      intro K _
      exact pull_one K
  · cases p with
    | mk A Hs => simp [star, unit]

theorem rma_c1_4_append_noninverse {d : ℕ} (hd : 1 ≤ d) (p q : Op d)
    (hp : OpSym p) (hq : OpSym q) (hm : 0 < p.forms.length) :
    (star p q).forms.length = p.forms.length + q.forms.length ∧
    (star q p).forms.length = q.forms.length + p.forms.length ∧
    star p q ≠ unit d ∧ star q p ≠ unit d := by
  have h1 : (star p q).forms.length = p.forms.length + q.forms.length := by
    simp [star]
  have h2 : (star q p).forms.length = q.forms.length + p.forms.length := by
    simp [star]
  refine ⟨h1, h2, ?_, ?_⟩
  · intro h
    have := congrArg (fun o : Op d => o.forms.length) h
    simp only [unit, List.length_nil] at this
    omega
  · intro h
    have := congrArg (fun o : Op d => o.forms.length) h
    simp only [unit, List.length_nil] at this
    omega

theorem rma_c1_6_symmetry {d : ℕ} (hd : 1 ≤ d) (A H : Mat d d) (hH : IsSym H) :
    (pull A H)ᵀ = pull A H := by
  unfold IsSym at hH
  simp only [pull, transpose_mul, transpose_transpose, hH, Matrix.mul_assoc]

/-! ## RMA-C2.6 — Strictness (unrestricted carrier, d = 2) -/

def E0 {d : ℕ} (p q : Op d) : Prop := p.A = q.A
def E1 {d : ℕ} (p q : Op d) : Prop := p.A = q.A ∧ total p.forms = total q.forms
def E2 {d : ℕ} (p q : Op d) : Prop := p.A = q.A ∧ p.forms = q.forms

def c26_h : Mat 2 2 := !![1, 0; 0, 0]
def c26_j : Mat 2 2 := !![0, 0; 0, 1]

theorem rma_c2_6_strictness :
    let p : Op 2 := ⟨1, [c26_h, c26_j]⟩
    let q : Op 2 := ⟨1, [c26_j, c26_h]⟩
    let a : Op 2 := ⟨1, [0]⟩
    let b : Op 2 := ⟨1, [1]⟩
    (E1 p q ∧ ¬ E2 p q) ∧ (E0 a b ∧ ¬ E1 a b) := by
  intro p q a b
  refine ⟨⟨⟨rfl, ?_⟩, ?_⟩, ⟨rfl, ?_⟩⟩
  · simp only [p, q, total, List.sum_cons, List.sum_nil, add_zero]
    exact add_comm _ _
  · rintro ⟨_, h⟩
    have h2 := congrArg (fun l => l.head?) h
    simp only [p, q, List.head?_cons, Option.some.injEq] at h2
    have := congrFun (congrFun h2 0) 0
    simp [c26_h, c26_j] at this
  · rintro ⟨_, h⟩
    have := congrFun (congrFun h 0) 0
    simp [a, b, total] at this

/-! ## RMA-C9 — Restricted scalar generator (d = 2, 0<k<4, 0≤λ<1) -/

section Scalar

variable (k lam x y : ℚ)

def sa : ℚ := (2 - k) / (1 + lam)
def sb : ℚ := -(1 - lam) / (1 + lam)
def sc : ℚ := sb lam - 1
def su : ℚ := sa k lam * x + sb lam * y
def sA : Mat 2 2 := !![sa k lam, sb lam; 1, 0]
def sH : Mat 2 2 :=
  !![lam * sa k lam * sa k lam, lam * sa k lam * sc lam;
     lam * sa k lam * sc lam, lam * sc lam * sc lam]
def sG : Mat 2 2 := !![1, (k - 2) / 2; (k - 2) / 2, 1]
def sz : Vec 2 := ![x, y]
def sz' : Vec 2 := ![su k lam x y, x]
def srho : ℚ := lam * (su k lam x y - y) ^ 2

/-- Scalar domain of C9. -/
def Dom : Prop := 0 < k ∧ k < 4 ∧ 0 ≤ lam ∧ lam < 1

lemma quad_two (H : Mat 2 2) (v : Vec 2) :
    quad H v = v 0 * H 0 0 * v 0 + v 0 * H 0 1 * v 1 + (v 1 * H 1 0 * v 0 + v 1 * H 1 1 * v 1) := by
  simp [quad, Fin.sum_univ_two]

theorem rma_c9_1_scalar_residual (h : Dom k lam) :
    1 + lam ≠ 0 ∧ sA k lam *ᵥ sz x y = ![su k lam x y, x] ∧
    (1 + lam) * (su k lam x y - x) = (1 - lam) * (x - y) - k * x := by
  obtain ⟨hk0, hk4, hl0, hl1⟩ := h
  have hne : 1 + lam ≠ 0 := by linarith
  refine ⟨hne, ?_, ?_⟩
  · ext i; fin_cases i <;> simp [sA, sz, su, mulVec, dotProduct, Fin.sum_univ_two]
  · simp only [su, sa, sb]; field_simp; ring

theorem rma_c9_2_scalar_unique (h : Dom k lam) (v : ℚ)
    (hv : (1 + lam) * (v - x) = (1 - lam) * (x - y) - k * x) :
    v = su k lam x y := by
  obtain ⟨_, hres⟩ := (rma_c9_1_scalar_residual k lam x y h).1, (rma_c9_1_scalar_residual k lam x y h).2.2
  have hne : 1 + lam ≠ 0 := (rma_c9_1_scalar_residual k lam x y h).1
  have : (1 + lam) * (v - su k lam x y) = 0 := by linarith
  rcases mul_eq_zero.mp this with h0 | h0
  · exact absurd h0 hne
  · linarith

theorem rma_c9_3_quadratic_append (h : Dom k lam) :
    IsSym (sH k lam) ∧ quad (sH k lam) (sz x y) = srho k lam x y ∧ 0 ≤ srho k lam x y := by
  obtain ⟨hk0, hk4, hl0, hl1⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · unfold IsSym; ext i j; fin_cases i <;> fin_cases j <;> simp [sH]
  · rw [quad_two]; simp only [sH, sz, srho, su, sc, of_apply, cons_val', cons_val_zero,
      cons_val_one, empty_val', cons_val_fin_one, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · unfold srho; positivity

theorem rma_c9_4_tape_balance (h : Dom k lam) :
    quad (sG k) (sz x y) = quad (sG k) (sz' k lam x y) + srho k lam x y := by
  obtain ⟨hk0, hk4, hl0, hl1⟩ := h
  have hne : 1 + lam ≠ 0 := by linarith
  rw [quad_two, quad_two]
  simp only [sG, sz, sz', srho, su, sa, sb, of_apply, cons_val', cons_val_zero,
      cons_val_one, empty_val', cons_val_fin_one, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp
  ring

theorem rma_c9_6_positive_metric (h : Dom k lam) (hz : sz x y ≠ 0) :
    quad (sG k) (sz x y) = (k / 4) * (x + y) ^ 2 + ((4 - k) / 4) * (x - y) ^ 2 ∧
    0 < quad (sG k) (sz x y) := by
  obtain ⟨hk0, hk4, hl0, hl1⟩ := h
  have hsos : quad (sG k) (sz x y) = (k / 4) * (x + y) ^ 2 + ((4 - k) / 4) * (x - y) ^ 2 := by
    rw [quad_two]
    simp only [sG, sz, of_apply, cons_val', cons_val_zero,
      cons_val_one, empty_val', cons_val_fin_one, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  refine ⟨hsos, ?_⟩
  rw [hsos]
  have hxy : x ≠ 0 ∨ y ≠ 0 := by
    by_contra hc
    push Not at hc
    apply hz
    ext i; fin_cases i <;> simp [sz, hc.1, hc.2]
  have h1 : 0 ≤ (k / 4) * (x + y) ^ 2 := by positivity
  have h2 : 0 ≤ ((4 - k) / 4) * (x - y) ^ 2 := by
    have : 0 < (4 - k) / 4 := by linarith
    positivity
  by_contra hc
  push Not at hc
  have e1 : (k / 4) * (x + y) ^ 2 = 0 := by linarith
  have e2 : ((4 - k) / 4) * (x - y) ^ 2 = 0 := by linarith
  have hk : k / 4 ≠ 0 := by positivity
  have hk' : (4 - k) / 4 ≠ 0 := by
    have : 0 < (4 - k) / 4 := by linarith
    exact this.ne'
  have s1 : x + y = 0 := by
    rcases mul_eq_zero.mp e1 with h | h
    · exact absurd h hk
    · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h
  have s2 : x - y = 0 := by
    rcases mul_eq_zero.mp e2 with h | h
    · exact absurd h hk'
    · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h
  have hx : x = 0 := by linarith
  have hy : y = 0 := by linarith
  rcases hxy with h | h
  · exact h hx
  · exact h hy

end Scalar

/-! ## RMA-C5 — Exact readout sufficiency (d ≥ 1, r ≥ 0, H ∈ Sym(d), P*D*P = P) -/

section Readout

variable {r d : ℕ}

/-- `N = I_d - D*P`. -/
def resid (P : Mat r d) (D : Mat d r) : Mat d d := 1 - D * P

theorem rma_c5_1_residual_certificate (hd : 1 ≤ d) (P : Mat r d) (D : Mat d r)
    (hPDP : P * D * P = P) :
    P * resid P D = 0 ∧
    (∀ w : Vec d, P *ᵥ w = 0 → resid P D *ᵥ w = w) ∧
    (∀ z : Vec d, z = (D * P) *ᵥ z + resid P D *ᵥ z) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [resid, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hPDP, sub_self]
  · intro w hw
    rw [resid, sub_mulVec, one_mulVec, ← mulVec_mulVec, hw, mulVec_zero, sub_zero]
  · intro z
    rw [resid, sub_mulVec, one_mulVec]
    abel

/-- Row-factor form of the hypothesis `H*N = 0`. -/
lemma HN_zero_iff (P : Mat r d) (D : Mat d r) (H : Mat d d) :
    H * resid P D = 0 ↔ H = (H * D) * P := by
  rw [resid, Matrix.mul_sub, Matrix.mul_one, sub_eq_zero, Matrix.mul_assoc]

theorem rma_c5_2_quadratic_decoder (hd : 1 ≤ d) (P : Mat r d) (D : Mat d r) (H : Mat d d)
    (hH : IsSym H) (hPDP : P * D * P = P) (hHN : H * resid P D = 0) (z : Vec d) :
    quad H z = quad (Dᵀ * H * D) (P *ᵥ z) ∧ H = Pᵀ * Dᵀ * H * D * P := by
  have h1 : H = H * D * P := (HN_zero_iff P D H).mp hHN
  have h2 : H = Pᵀ * Dᵀ * H := by
    have := congrArg Matrix.transpose h1
    unfold IsSym at hH
    simpa [transpose_mul, hH, Matrix.mul_assoc] using this
  have hcert : H = Pᵀ * Dᵀ * H * D * P := by
    calc H = Pᵀ * Dᵀ * H := h2
      _ = Pᵀ * Dᵀ * (H * D * P) := by rw [← h1]
      _ = Pᵀ * Dᵀ * H * D * P := by simp only [Matrix.mul_assoc]
  refine ⟨?_, hcert⟩
  have : Pᵀ * Dᵀ * H * D * P = pull P (Dᵀ * H * D) := by
    simp only [pull, Matrix.mul_assoc]
  conv_lhs => rw [hcert, this]
  exact quad_pull _ _ _

theorem rma_c5_7_row_factor (hd : 1 ≤ d) (P : Mat r d) (D : Mat d r) (H : Mat d d)
    (hH : IsSym H) (hPDP : P * D * P = P) :
    (H * resid P D = 0 ↔ H = (H * D) * P) ∧
    (∀ L : Mat d r, H = L * P → H * resid P D = 0) := by
  refine ⟨HN_zero_iff P D H, ?_⟩
  intro L hL
  have hPN := (rma_c5_1_residual_certificate hd P D hPDP).1
  rw [hL, Matrix.mul_assoc, hPN, Matrix.mul_zero]

end Readout

/-! ## RMA-C6.4 — Minimum linear query dimension -/

/-- C6.4 auxiliary obligation: `U*V = I_r` implies `r ≤ t`. -/
theorem rma_c6_4_aux_rank_bound {r t : ℕ} (U : Mat r t) (V : Mat t r)
    (hUV : U * V = 1) : r ≤ t := by
  have h1 : (U * V).rank ≤ U.rank := rank_mul_le_left U V
  have h2 : U.rank ≤ t := by simpa using rank_le_card_width U
  rw [hUV, rank_one] at h1
  simpa using h1.trans h2

/-- Second, rank-free route for the same obligation: `U` is a surjective linear map
`ℚ^t → ℚ^r` (`V` is a right inverse), and ℚ has Mathlib's `RankCondition`. -/
theorem rma_c6_4_aux_rank_bound_surj {r t : ℕ} (U : Mat r t) (V : Mat t r)
    (hUV : U * V = 1) : r ≤ t := by
  apply le_of_fin_surjective ℚ (Matrix.mulVecLin U)
  intro y
  refine ⟨V *ᵥ y, ?_⟩
  simp [mulVec_mulVec, hUV]

/-- C6.4, with the C6 carrier `d ≥ 1`, `s = d(d+1)/2` kept explicitly. -/
theorem rma_c6_4_minimum_dimension {d m s r t : ℕ} (hd : 1 ≤ d) (hs : s = d * (d + 1) / 2)
    (W : Mat m s) (B : Mat r s) (L : Mat m r) (R : Mat r m) (J : Mat s r)
    (hW : W = L * B) (hB : B = R * W) (hBJ : B * J = 1)
    (E : Mat t s) (F : Mat m t) (hWFE : W = F * E) : r ≤ t := by
  apply rma_c6_4_aux_rank_bound (R * F) (E * J)
  rw [← hBJ, hB, hWFE]
  simp only [Matrix.mul_assoc]

/-! ## RMA-C7 — Restricted rotation (d = 2) -/

def rA (q : ℚ) : Mat 2 2 := !![0, -q; 1, 0]

def qOf (lam : ℚ) : ℚ := (1 - lam) / (1 + lam)

theorem rma_c7_1_two_tick (q : ℚ) :
    rA q * rA q = (-q) • (1 : Mat 2 2) ∧ rA q ^ 4 = (q ^ 2) • (1 : Mat 2 2) := by
  have h2 : rA q * rA q = (-q) • (1 : Mat 2 2) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [rA, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨h2, ?_⟩
  have : rA q ^ 4 = (rA q * rA q) * (rA q * rA q) := by
    rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, sq]
  rw [this, h2, smul_mul_smul_comm, Matrix.one_mul]
  congr 1; ring

theorem rma_c7_1_special (lam : ℚ) (hl0 : 0 ≤ lam) (hl1 : lam < 1) :
    (lam = 0 → rA (qOf lam) ^ 2 = -1 ∧ (rA (qOf lam))ᵀ * rA (qOf lam) = 1) ∧
    (lam = 1 / 2 → qOf lam = 1 / 3 ∧ rA (qOf lam) ^ 2 = (-1 / 3 : ℚ) • (1 : Mat 2 2)) := by
  constructor
  · rintro rfl
    have hq : qOf 0 = 1 := by norm_num [qOf]
    rw [hq, sq, (rma_c7_1_two_tick 1).1]
    refine ⟨by simp, ?_⟩
    ext i j
    simp only [Matrix.mul_apply, transpose_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [rA]
  · rintro rfl
    have hq : qOf (1 / 2) = 1 / 3 := by norm_num [qOf]
    refine ⟨hq, ?_⟩
    rw [hq, sq, (rma_c7_1_two_tick _).1]
    norm_num

/-- C7.2 prefix products `U_0 = I`, `U_i = A(q_i) U_(i-1)`, steps indexed 1..n. -/
def rU (lam : ℕ → ℚ) : ℕ → Mat 2 2
  | 0 => 1
  | (i + 1) => rA (qOf (lam (i + 1))) * rU lam i

def IsDiagNZ (M : Mat 2 2) : Prop := M 0 1 = 0 ∧ M 1 0 = 0 ∧ M 0 0 ≠ 0 ∧ M 1 1 ≠ 0
def IsAntiNZ (M : Mat 2 2) : Prop := M 0 0 = 0 ∧ M 1 1 = 0 ∧ M 0 1 ≠ 0 ∧ M 1 0 ≠ 0

theorem rma_c7_2_prefix_parity (n : ℕ) (lam : ℕ → ℚ)
    (hdom : ∀ i, 1 ≤ i → i ≤ n → 0 ≤ lam i ∧ lam i < 1) :
    ∀ i, i ≤ n → (Even i → IsDiagNZ (rU lam i)) ∧ (Odd i → IsAntiNZ (rU lam i)) := by
  intro i
  induction i with
  | zero =>
    intro _
    refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
    simp [IsDiagNZ, rU]
  | succ i ih =>
    intro hi
    obtain ⟨hl0, hl1⟩ := hdom (i + 1) (by omega) hi
    have hq : 0 < qOf (lam (i + 1)) := by
      unfold qOf; apply div_pos <;> linarith
    have hqne : qOf (lam (i + 1)) ≠ 0 := hq.ne'
    obtain ⟨ihE, ihO⟩ := ih (by omega)
    have e00 : rU lam (i + 1) 0 0 = -qOf (lam (i + 1)) * rU lam i 1 0 := by
      rw [rU, Matrix.mul_apply, Fin.sum_univ_two]; simp [rA]
    have e01 : rU lam (i + 1) 0 1 = -qOf (lam (i + 1)) * rU lam i 1 1 := by
      rw [rU, Matrix.mul_apply, Fin.sum_univ_two]; simp [rA]
    have e10 : rU lam (i + 1) 1 0 = rU lam i 0 0 := by
      rw [rU, Matrix.mul_apply, Fin.sum_univ_two]; simp [rA]
    have e11 : rU lam (i + 1) 1 1 = rU lam i 0 1 := by
      rw [rU, Matrix.mul_apply, Fin.sum_univ_two]; simp [rA]
    refine ⟨fun hev => ?_, fun hodd => ?_⟩
    · have hio : Odd i := by
        rcases Nat.even_or_odd i with h | h
        · exact absurd hev (by rw [Nat.even_add_one]; exact not_not.mpr h)
        · exact h
      obtain ⟨a00, a11, a01, a10⟩ := ihO hio
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [e01, a11, mul_zero]
      · rw [e10, a00]
      · rw [e00]; exact mul_ne_zero (neg_ne_zero.mpr hqne) a10
      · rw [e11]; exact a01
    · have hie : Even i := by
        rcases Nat.even_or_odd i with h | h
        · exact h
        · exact absurd hodd (by rw [Nat.odd_add_one]; exact not_not.mpr h)
      obtain ⟨d01, d10, d00, d11⟩ := ihE hie
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [e00, d10, mul_zero]
      · rw [e11, d01]
      · rw [e01]; exact mul_ne_zero (neg_ne_zero.mpr hqne) d11
      · rw [e10]; exact d00

/-! ## Mathlib bridges (duplicate search, milestone M07)
Each `example` shows that a Mathlib theorem directly implies the RMA item. -/

/-- C1.6 from `Matrix.isHermitian_conjTranspose_mul_mul` (ℚ has trivial star). -/
example {d : ℕ} (A H : Mat d d) (hH : IsSym H) : (pull A H)ᵀ = pull A H := by
  have hh : H.IsHermitian := by
    unfold IsSym at hH
    simpa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using hH
  have := (isHermitian_conjTranspose_mul_mul A hh)
  simpa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, pull] using this

/-- C1.1 pullback step from `QuadraticForm.toMatrix'_comp` is the matrix form of
`Q ∘ A`; here the readout identity itself via `Matrix.dotProduct_mulVec` and
`Matrix.vecMul_transpose` (see `quad_pull`). -/
example {r d : ℕ} (A : Mat r d) (K : Mat r r) (z : Vec d) :
    z ⬝ᵥ ((Aᵀ * K * A) *ᵥ z) = (A *ᵥ z) ⬝ᵥ (K *ᵥ (A *ᵥ z)) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

end RMA


/-! ## Assumption audit -/
#print axioms RMA.rma_c1_1_compose_run
#print axioms RMA.rma_c1_2_assoc
#print axioms RMA.rma_c1_3_identity
#print axioms RMA.rma_c1_4_append_noninverse
#print axioms RMA.rma_c1_6_symmetry
#print axioms RMA.rma_c2_6_strictness
#print axioms RMA.rma_c9_1_scalar_residual
#print axioms RMA.rma_c9_2_scalar_unique
#print axioms RMA.rma_c9_3_quadratic_append
#print axioms RMA.rma_c9_4_tape_balance
#print axioms RMA.rma_c9_6_positive_metric
#print axioms RMA.rma_c5_1_residual_certificate
#print axioms RMA.rma_c5_2_quadratic_decoder
#print axioms RMA.rma_c5_7_row_factor
#print axioms RMA.rma_c6_4_aux_rank_bound
#print axioms RMA.rma_c6_4_aux_rank_bound_surj
#print axioms RMA.rma_c6_4_minimum_dimension
#print axioms RMA.rma_c7_1_two_tick
#print axioms RMA.rma_c7_1_special
#print axioms RMA.rma_c7_2_prefix_parity
