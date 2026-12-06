module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeff Murugan, Hendrik J. R. van Zyl, "A
   Schwinger-Keldysh Formulation of Semiclassical Operator Dynamics", arXiv:2602.02106 (v2),
   https://arxiv.org/abs/2602.02106. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Lie.Sl2
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer

import Mathlib.Analysis.InnerProductSpace.Basic
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# The $\mathfrak{su}(1,1)$ Lie Algebra and $2 \times 2$ Perelomov Disentangling

Paper-independent $\mathfrak{su}(1,1)$ Lie-algebra, lowest-weight ladder tower, and
$2 \times 2$ Perelomov disentangling from Section 5.2 of `arXiv:2602.02106v2` (lines 579--695):
* **Abstract $\mathfrak{su}(1,1)$ & Lowest-Weight Tower**: `su11_commutators_iff_isSl2Triple`,
  `su11_commutators_iff_isSl2Triple_symm`, `su11_cartan_pow_raising`,
  `su11_lowering_pow_raising_succ`, `su11_inner_pow_raising_self`.
* **$2 \times 2$ Realization & Disentangling**: `su11MatZero`, `su11MatPlus`, `su11MatMinus`,
  `isSl2Triple_su11Mat`, `su11_xi_smul_sub_conj`, `exp_smul_su11MatPlus`,
  `exp_smul_su11MatMinus`, `exp_smul_su11MatZero`,
  `exp_neg_I_smul_su11MatPlus_add_su11MatMinus`, `su11Mat_perelomov_disentangling`,
  `exp_su11MatZero_conj_su11MatPlus`, `exp_su11MatZero_conj_su11MatMinus`.
* **Group Determinants & $2 \times 2$ Lowest-Weight Action**:
  `det_exp_neg_I_smul_su11MatPlus_add_su11MatMinus` and lowest-weight vector evaluations.

Source discrepancies: None. All results are proved under standard Lean axioms.
-/

public section
namespace Papers.arxiv_2602_02106
open scoped InnerProductSpace Matrix

/-! ## 1. Abstract $\mathfrak{su}(1,1)$ Commutation Relations and Lowest-Weight Tower -/

/-- Equivalence of `[L₀, L₊] = L₊`, `[L₀, L₋] = -L₋`, `[L₊, L₋] = -2 L₀` (`L₀ ≠ 0`) with
`IsSl2Triple ((2 : ℂ) • L₀) L₊ (-L₋)` in any complex torsion-free Lie algebra. -/
theorem su11_commutators_iff_isSl2Triple {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    [Module.IsTorsionFree ℂ L] (LZero LPlus LMinus : L) :
    (⁅LZero, LPlus⁆ = LPlus ∧ ⁅LZero, LMinus⁆ = -LMinus ∧
      ⁅LPlus, LMinus⁆ = -(2 : ℂ) • LZero ∧ LZero ≠ 0) ↔
      IsSl2Triple ((2 : ℂ) • LZero) LPlus (-LMinus) := by
  have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
  refine ⟨fun ⟨h0p, h0m, hpm, hne⟩ ↦ ⟨smul_ne_zero h2 hne,
    by rw [lie_neg, hpm, neg_smul, neg_neg],
    by rw [smul_lie, h0p, two_smul ℕ, two_smul ℂ], ?_⟩, fun ht ↦ ?_⟩
  · rw [smul_lie, lie_neg, h0m, neg_neg, two_smul ℕ, two_smul ℂ]; abel
  · refine ⟨smul_right_injective L h2 (by simpa [smul_lie, two_smul ℕ, two_smul ℂ] using
      ht.lie_h_e_nsmul), smul_right_injective L h2 ?_, ?_, fun h0 ↦ ht.h_ne_zero (by simp [h0])⟩
    · have h := ht.lie_h_f_nsmul
      rw [smul_lie, lie_neg, smul_neg, neg_inj, two_smul ℕ, ← two_smul ℂ] at h; exact h
    · have h := ht.lie_e_f; rw [lie_neg, neg_eq_iff_eq_neg] at h; simpa [neg_smul] using h

/-- Symmetric $\mathfrak{sl}_2$ triple presentation `IsSl2Triple (-(2 : ℂ) • L₀) (-L₋) L₊`. -/
theorem su11_commutators_iff_isSl2Triple_symm {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    [Module.IsTorsionFree ℂ L] (LZero LPlus LMinus : L) :
    (⁅LZero, LPlus⁆ = LPlus ∧ ⁅LZero, LMinus⁆ = -LMinus ∧
      ⁅LPlus, LMinus⁆ = -(2 : ℂ) • LZero ∧ LZero ≠ 0) ↔
      IsSl2Triple (-(2 : ℂ) • LZero) (-LMinus) LPlus := by
  rw [su11_commutators_iff_isSl2Triple, neg_smul, IsSl2Triple.symm_iff]

/-- Cartan eigenvalue on the lowest-weight tower: `L₀ ((L₊ ^ n) v₀) = (k + n) • (L₊ ^ n) v₀`. -/
theorem su11_cartan_pow_raising {V : Type*} [AddCommGroup V] [Module ℂ V]
    {LZero LPlus : Module.End ℂ V} (h0p : ⁅LZero, LPlus⁆ = LPlus) {v₀ : V} {k : ℂ}
    (hv₀ : LZero v₀ = k • v₀) (n : ℕ) :
    LZero ((LPlus ^ n) v₀) = (k + (n : ℂ)) • ((LPlus ^ n) v₀) := by
  have hcomm (x : V) : LZero (LPlus x) = LPlus (LZero x) + LPlus x := by
    simpa [Ring.lie_def, sub_eq_iff_eq_add'] using LinearMap.congr_fun h0p x
  induction n with | zero => simp [hv₀] | succ m ih =>
    rw [pow_succ' LPlus m, mul_apply_eq_comp, hcomm, ih, map_smul]
    nth_rw 2 [← one_smul ℂ (LPlus ((LPlus ^ m) v₀))]; rw [← add_smul]; congr 1; push_cast; ring

/-- Lowering action `L₋ ((L₊ ^ (n + 1)) v₀) = ((n + 1) * (2k + n)) • (L₊ ^ n) v₀` on the tower. -/
theorem su11_lowering_pow_raising_succ {V : Type*} [AddCommGroup V] [Module ℂ V]
    {LZero LPlus LMinus : Module.End ℂ V} (h0p : ⁅LZero, LPlus⁆ = LPlus)
    (hpm : ⁅LPlus, LMinus⁆ = -(2 : ℂ) • LZero) {v₀ : V} {k : ℂ} (hlow : LMinus v₀ = 0)
    (hv₀ : LZero v₀ = k • v₀) (n : ℕ) :
    LMinus ((LPlus ^ (n + 1)) v₀) =
      (((n + 1 : ℂ) * (2 * k + (n : ℂ)))) • ((LPlus ^ n) v₀) := by
  have hcomm (x : V) : LMinus (LPlus x) = LPlus (LMinus x) + (2 : ℂ) • LZero x := by
    have h' := congrArg Neg.neg (LinearMap.congr_fun hpm x)
    simp only [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, neg_smul,
      LinearMap.neg_apply, LinearMap.smul_apply] at h'
    rwa [neg_sub, neg_neg, sub_eq_iff_eq_add'] at h'
  induction n with
  | zero => rw [pow_one, hcomm, hlow, map_zero, zero_add, hv₀, smul_smul, pow_zero,
      one_apply_eq_self]; congr 1; push_cast; ring
  | succ m ih => rw [pow_succ' LPlus (m + 1), mul_apply_eq_comp, hcomm, ih, map_smul,
      su11_cartan_pow_raising h0p hv₀ (m + 1), smul_smul, ← mul_apply_eq_comp,
      ← pow_succ' LPlus m, ← add_smul]; congr 1; push_cast; ring

/-- Squared norm `⟪(L₊ ^ n) v₀, (L₊ ^ n) v₀⟫ = n! (2k)_n` when `L₊` and `L₋` are formal
adjoints. -/
theorem su11_inner_pow_raising_self {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {LZero LPlus LMinus : Module.End ℂ H} (h0p : ⁅LZero, LPlus⁆ = LPlus)
    (hpm : ⁅LPlus, LMinus⁆ = -(2 : ℂ) • LZero)
    (hadj : ∀ x y, ⟪LPlus x, y⟫_ℂ = ⟪x, LMinus y⟫_ℂ) {v₀ : H} {k : ℝ}
    (hlow : LMinus v₀ = 0) (hv₀ : LZero v₀ = (k : ℂ) • v₀) (hnorm : ⟪v₀, v₀⟫_ℂ = 1) (n : ℕ) :
    ⟪(LPlus ^ n) v₀, (LPlus ^ n) v₀⟫_ℂ =
      (((Nat.factorial n : ℝ) * (ascPochhammer ℝ n).eval (2 * k) : ℝ) : ℂ) := by
  induction n with
  | zero =>
    simp only [pow_zero, one_apply_eq_self, hnorm, Nat.factorial_zero, Nat.cast_one,
      ascPochhammer_zero, Polynomial.eval_one, mul_one, Complex.ofReal_one]
  | succ m ih =>
    rw [pow_succ' LPlus m, mul_apply_eq_comp, hadj,
      show LPlus ((LPlus ^ m) v₀) = (LPlus ^ (m + 1)) v₀ by rw [pow_succ', mul_apply_eq_comp],
      su11_lowering_pow_raising_succ h0p hpm hlow hv₀ m, inner_smul_right, ih,
      Nat.factorial_succ, ascPochhammer_succ_eval]; push_cast; ring

/-! ## 2. Faithful $2 \times 2$ Matrix Realization and Perelomov Disentangling -/

/-- Canonical $2 \times 2$ Cartan generator `L₀ = diag(1/2, -1/2)` of $\mathfrak{su}(1,1)$. -/
@[nolint defsWithUnderscore]
noncomputable def su11MatZero : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![1 / 2, 0], ![0, -(1 / 2)]]

/-- Unfolding equation for `su11MatZero`. -/
theorem su11MatZero_def : su11MatZero = Matrix.of ![![1 / 2, 0], ![0, -(1 / 2)]] := by rfl

/-- Entrywise evaluation of `su11MatZero`. -/
@[simp] theorem su11MatZero_apply (i j : Fin 2) :
    su11MatZero i j = ![![(1 / 2 : ℂ), 0], ![0, -(1 / 2 : ℂ)]] i j := by rfl

/-- Canonical $2 \times 2$ raising generator `L₊ = [[0, 1], [0, 0]]` of $\mathfrak{su}(1,1)$. -/
@[nolint defsWithUnderscore]
def su11MatPlus : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 1], ![0, 0]]

/-- Unfolding equation for `su11MatPlus`. -/
theorem su11MatPlus_def : su11MatPlus = Matrix.of ![![0, 1], ![0, 0]] := by rfl

/-- Entrywise evaluation of `su11MatPlus`. -/
@[simp] theorem su11MatPlus_apply (i j : Fin 2) :
    su11MatPlus i j = ![![0, 1], ![0, 0]] i j := by rfl

/-- Canonical $2 \times 2$ lowering generator `L₋ = [[0, 0], [-1, 0]]` of $\mathfrak{su}(1,1)$. -/
@[nolint defsWithUnderscore]
def su11MatMinus : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 0], ![-1, 0]]

/-- Unfolding equation for `su11MatMinus`. -/
theorem su11MatMinus_def : su11MatMinus = Matrix.of ![![0, 0], ![-1, 0]] := by rfl

/-- Entrywise evaluation of `su11MatMinus`. -/
@[simp] theorem su11MatMinus_apply (i j : Fin 2) :
    su11MatMinus i j = ![![0, 0], ![-1, 0]] i j := by rfl

/-- Commutator `[L₀, L₊] = L₊` in the $2 \times 2$ matrix realization. -/
theorem lie_su11MatZero_su11MatPlus : ⁅su11MatZero, su11MatPlus⁆ = su11MatPlus := by
  ext i j; (fin_cases i <;> fin_cases j <;>
    simp [Ring.lie_def, Matrix.mul_apply, Fin.sum_univ_two]); norm_num

/-- Commutator `[L₀, L₋] = -L₋` in the $2 \times 2$ matrix realization. -/
theorem lie_su11MatZero_su11MatMinus : ⁅su11MatZero, su11MatMinus⁆ = -su11MatMinus := by
  ext i j; (fin_cases i <;> fin_cases j <;>
    simp [Ring.lie_def, Matrix.mul_apply, Fin.sum_univ_two]); norm_num

/-- Non-compact commutator `[L₊, L₋] = -2 L₀` in the $2 \times 2$ matrix realization. -/
theorem lie_su11MatPlus_su11MatMinus :
    ⁅su11MatPlus, su11MatMinus⁆ = -(2 : ℂ) • su11MatZero := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Ring.lie_def, Matrix.mul_apply, Fin.sum_univ_two]

section MatrixSl2
attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

/-- The $2 \times 2$ $\mathfrak{su}(1,1)$ generators form an $\mathfrak{sl}_2$ triple. -/
theorem isSl2Triple_su11Mat :
    IsSl2Triple ((2 : ℂ) • su11MatZero) su11MatPlus (-su11MatMinus) := by
  refine (su11_commutators_iff_isSl2Triple su11MatZero su11MatPlus su11MatMinus).mp
    ⟨lie_su11MatZero_su11MatPlus, lie_su11MatZero_su11MatMinus, lie_su11MatPlus_su11MatMinus, ?_⟩
  intro h; have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) h; norm_num at h00
end MatrixSl2

/-- Anti-Hermitian displacement rewriting `ξ L₊ - ξ* L₋ = -i α t (L₊ + L₋)` for `ξ = -i α t`. -/
theorem su11_xi_smul_sub_conj {M : Type*} [AddCommGroup M] [Module ℂ M] (α t : ℝ)
    (LPlus LMinus : M) : let ξ : ℂ := -Complex.I * (α : ℂ) * (t : ℂ)
    ξ • LPlus - starRingEnd ℂ ξ • LMinus =
      (-Complex.I * ((α * t : ℝ) : ℂ)) • (LPlus + LMinus) := by
  dsimp only; rw [show starRingEnd ℂ (-Complex.I * (α : ℂ) * (t : ℂ)) =
    Complex.I * (α : ℂ) * (t : ℂ) by simp, sub_eq_add_neg, ← neg_smul, smul_add]
  congr 1 <;> (congr 1; push_cast; ring)

private lemma exp_of_mul_self_eq_zero {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A * A = 0) :
    NormedSpace.exp A = 1 + A := by
  rw [congrFun NormedSpace.exp_eq_tsum_rat A, tsum_eq_sum (s := Finset.range 2)]
  · simp [Finset.sum_range_succ]
  · intro n hn
    rw [pow_eq_zero_of_le (not_lt.mp (Finset.mem_range.not.mp hn)) (by rwa [sq]), smul_zero]

/-- Matrix exponential of the nilpotent raising generator: `exp(z L₊) = 1 + z L₊`. -/
theorem exp_smul_su11MatPlus (z : ℂ) :
    NormedSpace.exp (z • su11MatPlus) = 1 + z • su11MatPlus :=
  exp_of_mul_self_eq_zero (by ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two])

/-- Matrix exponential of the nilpotent lowering generator: `exp(z L₋) = 1 + z L₋`. -/
theorem exp_smul_su11MatMinus (z : ℂ) :
    NormedSpace.exp (z • su11MatMinus) = 1 + z • su11MatMinus :=
  exp_of_mul_self_eq_zero (by ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two])

/-- Matrix exponential of the Cartan generator: `exp(z L₀) = diag(exp(z / 2), exp(-z / 2))`. -/
theorem exp_smul_su11MatZero (z : ℂ) : NormedSpace.exp (z • su11MatZero) =
    Matrix.diagonal ![Complex.exp (z / 2), Complex.exp (-z / 2)] := by
  rw [show z • su11MatZero = Matrix.diagonal ![z / 2, -z / 2] by
    ext i j; fin_cases i <;> fin_cases j <;> simp [div_eq_mul_inv], Matrix.exp_diagonal]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Complex.exp_eq_exp_ℂ]

/-- Matrix exponential `exp(-i θ (L₊ + L₋)) = cosh(θ) • 1 + (-i sinh(θ)) • (L₊ + L₋)`. -/
theorem exp_neg_I_smul_su11MatPlus_add_su11MatMinus (θ : ℝ) :
    NormedSpace.exp ((-Complex.I * (θ : ℂ)) • (su11MatPlus + su11MatMinus)) =
      (Real.cosh θ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        (-Complex.I * (Real.sinh θ : ℂ)) • (su11MatPlus + su11MatMinus) := by
  let U : (Matrix (Fin 2) (Fin 2) ℂ)ˣ :=
    { val := Matrix.of ![![1, -Complex.I], ![1, Complex.I]]
      inv := Matrix.of ![![(1 / 2 : ℂ), (1 / 2 : ℂ)], ![Complex.I / 2, -Complex.I / 2]]
      val_inv := by ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> norm_num [Complex.I_sq]
      inv_val := by ext i j; (fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf); simp [Complex.I_sq] }
  rw [show ((-Complex.I * (θ : ℂ)) • (su11MatPlus + su11MatMinus)) =
      Units.val U⁻¹ * Matrix.diagonal ![(θ : ℂ), -(θ : ℂ)] * Units.val U by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [U, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;> ring,
    Matrix.exp_units_conj', Matrix.exp_diagonal]
  ext i j; (fin_cases i <;> fin_cases j <;> simp [U, Matrix.mul_apply, Matrix.vecMul, dotProduct,
    Fin.sum_univ_two, Complex.exp_eq_exp_ℂ, -Complex.ofReal_cosh, -Complex.ofReal_sinh,
    Real.cosh_eq, Real.sinh_eq] <;> ring_nf); simp [Complex.I_sq]; ring

/-- Exact Perelomov disentangling in `Matrix (Fin 2) (Fin 2) ℂ` with `τ = -i tanh(α t)`. -/
theorem su11Mat_perelomov_disentangling (α t : ℝ) :
    let τ : ℂ := -Complex.I * Real.tanh (α * t)
    NormedSpace.exp ((-Complex.I * (α * t)) • (su11MatPlus + su11MatMinus)) =
      NormedSpace.exp (τ • su11MatPlus) * NormedSpace.exp ((Real.log (1 - ‖τ‖ ^ 2) : ℂ) •
        su11MatZero) * NormedSpace.exp (-(starRingEnd ℂ τ) • su11MatMinus) := by
  intro τ; set θ : ℝ := α * t
  rw [show (-Complex.I * ((α : ℂ) * (t : ℂ))) = -Complex.I * (θ : ℂ) by simp [θ],
    exp_neg_I_smul_su11MatPlus_add_su11MatMinus θ, exp_smul_su11MatPlus,
    exp_smul_su11MatZero, exp_smul_su11MatMinus]
  have hc_pos := Real.cosh_pos θ; have hc_ne : (Real.cosh θ : ℂ) ≠ 0 := mod_cast hc_pos.ne'
  have hlog : Real.log (1 - ‖τ‖ ^ 2) = -2 * Real.log (Real.cosh θ) := by
    rw [show ‖τ‖ ^ 2 = Real.tanh θ ^ 2 by dsimp [τ]; rw [norm_mul, norm_neg, Complex.norm_I,
      one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs], Real.one_sub_tanh_sq, one_div,
      Real.log_inv, Real.log_pow]; ring
  have hexp : Complex.exp (-(Real.log (1 - ‖τ‖ ^ 2) : ℂ) / 2) = (Real.cosh θ : ℂ) := by
    rw [hlog, show -(((-2 * Real.log (Real.cosh θ) : ℝ) : ℂ)) / 2 =
      (Real.log (Real.cosh θ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp, Real.exp_log hc_pos]
  have hcs : (Real.cosh θ : ℂ) ^ 2 - (Real.sinh θ : ℂ) ^ 2 = 1 :=
    mod_cast Real.cosh_sq_sub_sinh_sq θ
  rw [show (Real.log (1 - ‖τ‖ ^ 2) : ℂ) / 2 = -(-(Real.log (1 - ‖τ‖ ^ 2) : ℂ) / 2) by ring,
    Complex.exp_neg, hexp, show -(starRingEnd ℂ τ) = τ by
      dsimp [τ]; rw [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]; ring,
    show τ = -Complex.I * ((Real.sinh θ : ℂ) / (Real.cosh θ : ℂ)) by
      dsimp [τ]; rw [Real.tanh_eq_sinh_div_cosh, Complex.ofReal_div]]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one,
      -Complex.ofReal_cosh, -Complex.ofReal_sinh] <;> field_simp [hc_ne]
  linear_combination hcs + (Real.sinh θ : ℂ) ^ 2 * Complex.I_sq

/-- Exact Cartan adjoint identity `exp(i χ L₀) L₊ exp(-i χ L₀) = exp(i χ) L₊`. -/
theorem exp_su11MatZero_conj_su11MatPlus (χ : ℝ) :
    NormedSpace.exp ((Complex.I * (χ : ℂ)) • su11MatZero) * su11MatPlus *
      NormedSpace.exp ((-Complex.I * (χ : ℂ)) • su11MatZero) =
      Complex.exp (Complex.I * (χ : ℂ)) • su11MatPlus := by
  rw [exp_smul_su11MatZero, exp_smul_su11MatZero]; ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, ← Complex.exp_add]

/-! ## 3. `SL(2, ℂ)` Determinant Preservation and $2 \times 2$ Lowest-Weight Action -/

/-- Exact Cartan adjoint identity `exp(i χ L₀) L₋ exp(-i χ L₀) = exp(-i χ) L₋`. -/
theorem exp_su11MatZero_conj_su11MatMinus (χ : ℝ) :
    NormedSpace.exp ((Complex.I * (χ : ℂ)) • su11MatZero) * su11MatMinus *
      NormedSpace.exp ((-Complex.I * (χ : ℂ)) • su11MatZero) =
      Complex.exp (-Complex.I * (χ : ℂ)) • su11MatMinus := by
  rw [exp_smul_su11MatZero, exp_smul_su11MatZero]; ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, ← Complex.exp_add]
/-- Determinant `det(exp(z L₊)) = 1` for the raising exponential factor in `SL(2, ℂ)`. -/
theorem det_exp_smul_su11MatPlus (z : ℂ) : (NormedSpace.exp (z • su11MatPlus)).det = 1 := by
  rw [exp_smul_su11MatPlus, Matrix.det_fin_two]; simp
/-- Determinant `det(exp(z L₋)) = 1` for the lowering exponential factor in `SL(2, ℂ)`. -/
theorem det_exp_smul_su11MatMinus (z : ℂ) : (NormedSpace.exp (z • su11MatMinus)).det = 1 := by
  rw [exp_smul_su11MatMinus, Matrix.det_fin_two]; simp
/-- Determinant `det(exp(z L₀)) = 1` for the Cartan exponential factor in `SL(2, ℂ)`. -/
theorem det_exp_smul_su11MatZero (z : ℂ) : (NormedSpace.exp (z • su11MatZero)).det = 1 := by
  rw [exp_smul_su11MatZero, Matrix.det_fin_two]; simp [← Complex.exp_add, neg_div]
/-- Group membership `det(exp(-i θ (L₊ + L₋))) = 1` in `SL(2, ℂ)`. -/
theorem det_exp_neg_I_smul_su11MatPlus_add_su11MatMinus (θ : ℝ) :
    (NormedSpace.exp ((-Complex.I * (θ : ℂ)) • (su11MatPlus + su11MatMinus))).det = 1 := by
  rw [exp_neg_I_smul_su11MatPlus_add_su11MatMinus, Matrix.det_fin_two]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
    Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
    Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), smul_eq_mul, mul_one, mul_zero,
    su11MatPlus_apply, su11MatMinus_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    add_zero, zero_add]
  have hcs : (Real.cosh θ : ℂ) ^ 2 - (Real.sinh θ : ℂ) ^ 2 = 1 :=
    mod_cast Real.cosh_sq_sub_sinh_sq θ
  linear_combination hcs + (Real.sinh θ : ℂ) ^ 2 * Complex.I_sq
/-- Lowest-weight annihilation `L₋ ![0, 1] = 0` in the $2 \times 2$ realization. -/
theorem su11MatMinus_mulVec_basisOne : su11MatMinus *ᵥ ![0, 1] = 0 := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
/-- Lowest-weight Cartan action `L₀ ![0, 1] = (-1/2) • ![0, 1]` (`k = -1/2`). -/
theorem su11MatZero_mulVec_basisOne : su11MatZero *ᵥ ![0, 1] = (-(1 / 2 : ℂ)) • ![0, 1] := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
/-- Raising action `L₊ ![0, 1] = ![1, 0]` in the $2 \times 2$ realization. -/
theorem su11MatPlus_mulVec_basisOne : su11MatPlus *ᵥ ![0, 1] = ![1, 0] := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
/-- Cartan exponential action `exp(z L₀) ![0, 1] = exp(-z / 2) • ![0, 1]`. -/
theorem exp_smul_su11MatZero_mulVec_basisOne (z : ℂ) :
    NormedSpace.exp (z • su11MatZero) *ᵥ ![0, 1] = Complex.exp (-z / 2) • ![0, 1] := by
  rw [exp_smul_su11MatZero]; ext i; fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
/-- Lowering exponential fixes the lowest-weight vector: `exp(z L₋) ![0, 1] = ![0, 1]`. -/
theorem exp_smul_su11MatMinus_mulVec_basisOne (z : ℂ) :
    NormedSpace.exp (z • su11MatMinus) *ᵥ ![0, 1] = ![0, 1] := by
  rw [exp_smul_su11MatMinus]; ext i; fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
/-- Disentangled evolution on `![0, 1]`: `exp(-i θ (L₊ + L₋)) ![0, 1]`. -/
theorem exp_neg_I_smul_su11MatPlus_add_su11MatMinus_mulVec_basisOne (θ : ℝ) :
    NormedSpace.exp ((-Complex.I * (θ : ℂ)) • (su11MatPlus + su11MatMinus)) *ᵥ ![0, 1] =
      (Real.cosh θ : ℂ) • ![0, 1] + (-Complex.I * (Real.sinh θ : ℂ)) • ![1, 0] := by
  rw [exp_neg_I_smul_su11MatPlus_add_su11MatMinus]
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

end Papers.arxiv_2602_02106
