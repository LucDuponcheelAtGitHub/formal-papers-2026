module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Bücker, "The price of a weak shadow
   variable: inference under nonignorable missingness as relevance vanishes", arXiv:2610.14695
   (v3), https://arxiv.org/abs/2610.14695. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Analysis.Matrix.Perturbation
public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import Mathlib.Probability.IdentDistrib
public import Papers.arxiv_2610_14695.RepresenterFactorization
public import Papers.arxiv_2610_14695.RepresenterSetup

import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.Moments.Variance

/-!
# Neumann Remainder and Empirical Cross-Term Bounds

This module formalizes Appendix C.8 (Appendix Lemma C.3) of Michael
Bücker's "The price of a weak shadow variable: inference under nonignorable missingness as relevance
vanishes" (`arXiv:2610.14695v3`):

- **Deterministic Neumann expansion**: second-order remainder `neumannRemainder`, exact identities
  `neumann_remainder_identity` and `neumann_cross_term_identity`, and spectral-norm bound
  `neumann_remainder_bound` on `{‖Δ_M‖ ≤ s / 4}`.
- **Empirical representer primitives & `O_p(n⁻¹)` bounds**: `empMean`, `empDesignMatrix`,
  `empRhsMatrix`, `empMissingSieveMean`, Chebyshev concentration
  `tendsto_measureReal_norm_empMean_sub_gt`, invertibility event
  `tendsto_measureReal_neumann_event`, and `neumann_remainder_Op_inv_n`.

All theorems are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2610_14695

open Filter MeasureTheory ProbabilityTheory Real Set Matrix
open scoped Topology ProbabilityTheory ENNReal

section NeumannRemainder

/-- Second-order Neumann remainder
`Rem = -A⁻¹ Δ_M A⁻¹ Δ_r + A⁻¹ Δ_M A⁻¹ Δ_M Â⁻¹ r̂` (Appendix Lemma C.3). -/
noncomputable def neumannRemainder {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (A hatA ΔM : Matrix ι ι ℝ) (Δr hatr : Matrix ι κ ℝ) : Matrix ι κ ℝ :=
  -(A⁻¹ * ΔM * A⁻¹ * Δr) + A⁻¹ * ΔM * A⁻¹ * ΔM * hatA⁻¹ * hatr

theorem neumannRemainder_def {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (A hatA ΔM : Matrix ι ι ℝ) (Δr hatr : Matrix ι κ ℝ) :
    neumannRemainder A hatA ΔM Δr hatr =
      -(A⁻¹ * ΔM * A⁻¹ * Δr) + A⁻¹ * ΔM * A⁻¹ * ΔM * hatA⁻¹ * hatr := by rfl

@[simp, grind =]
theorem neumannRemainder_apply {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (A hatA ΔM : Matrix ι ι ℝ) (Δr hatr : Matrix ι κ ℝ) (i : ι) (j : κ) :
    neumannRemainder A hatA ΔM Δr hatr i j =
      (-(A⁻¹ * ΔM * A⁻¹ * Δr) + A⁻¹ * ΔM * A⁻¹ * ΔM * hatA⁻¹ * hatr) i j := by rfl

/-- **Exact second-order Neumann remainder identity** (Appendix Lemma C.3): for invertible
`A` and `hatA = A + ΔM` with `hatr = r + Δr`,
`hatA⁻¹ * hatr - A⁻¹ * r = A⁻¹ * (Δr - ΔM * (A⁻¹ * r)) + Rem`. -/
theorem neumann_remainder_identity {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    {A hatA ΔM : Matrix ι ι ℝ} {r hatr Δr : Matrix ι κ ℝ}
    (hhatA : hatA = A + ΔM) (hhatr : hatr = r + Δr)
    (hA : IsUnit A) (hhatA_unit : IsUnit hatA) :
    hatA⁻¹ * hatr - A⁻¹ * r =
      A⁻¹ * (Δr - ΔM * (A⁻¹ * r)) + neumannRemainder A hatA ΔM Δr hatr := by
  have h1 : hatA⁻¹ = A⁻¹ - A⁻¹ * ΔM * hatA⁻¹ := by
    have hdiff := Matrix.inv_sub_inv (⟨fun _ ↦ hhatA_unit, fun _ ↦ hA⟩)
    rw [hhatA, add_sub_cancel_left, ← hhatA] at hdiff
    exact eq_sub_of_add_eq' (by rw [← hdiff]; abel)
  have hinv : hatA⁻¹ = A⁻¹ - A⁻¹ * ΔM * A⁻¹ + A⁻¹ * ΔM * A⁻¹ * ΔM * hatA⁻¹ := by
    calc hatA⁻¹ = A⁻¹ - A⁻¹ * ΔM * hatA⁻¹ := h1
      _ = A⁻¹ - A⁻¹ * ΔM * (A⁻¹ - A⁻¹ * ΔM * hatA⁻¹) := congrArg (A⁻¹ - A⁻¹ * ΔM * ·) h1
      _ = _ := by simp only [Matrix.mul_sub, Matrix.mul_assoc]; abel
  have h2 : hatA⁻¹ * hatr =
      (A⁻¹ - A⁻¹ * ΔM * A⁻¹) * (r + Δr) + A⁻¹ * ΔM * A⁻¹ * ΔM * hatA⁻¹ * hatr := by
    conv_lhs => rw [hinv, Matrix.add_mul]; lhs; rw [hhatr]
  rw [h2, neumannRemainder_def]
  simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_assoc]; abel

private lemma spectralNorm_one_le (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Matrix.spectralNorm (1 : Matrix ι ι ℝ) ≤ 1 := by
  refine (Matrix.spectralNorm_le_iff zero_le_one).mpr fun x ↦ ?_
  rw [one_mul, show (1 : Matrix ι ι ℝ).toEuclideanLin x = x from by
    ext i; change ((1 : Matrix ι ι ℝ) *ᵥ x.ofLp) i = _; simp]

private lemma spectralNorm_inv_pos_of_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : IsUnit A) : 0 < Matrix.spectralNorm A⁻¹ := by
  have h1 : (1 : ℝ) ≤ Matrix.spectralNorm A * Matrix.spectralNorm A⁻¹ := by
    open scoped Matrix.Norms.L2Operator in
    simpa [Matrix.l2CondNumber_def, Matrix.spectralNorm_eq_l2OpNorm] using
      Matrix.one_le_l2CondNumber hA
  by_contra hle
  rw [le_antisymm (not_lt.mp hle) (Matrix.spectralNorm_nonneg _), mul_zero] at h1; linarith

private lemma isUnit_add_inv_spectralNorm_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A E : Matrix ι ι ℝ} (hA : IsUnit A)
    (hAE : Matrix.spectralNorm A⁻¹ * Matrix.spectralNorm E ≤ 1 / 2) :
    IsUnit (A + E) ∧ Matrix.spectralNorm (A + E)⁻¹ ≤ 2 * Matrix.spectralNorm A⁻¹ := by
  have hban : IsUnit (A + E) ∧ Matrix.spectralNorm (A + E)⁻¹ ≤
      Matrix.spectralNorm A⁻¹ / (1 - Matrix.spectralNorm A⁻¹ * Matrix.spectralNorm E) := by
    open scoped Matrix.Norms.L2Operator in
    simpa [← Matrix.spectralNorm_eq_l2OpNorm] using
      Matrix.isUnit_add_and_l2_opNorm_inv_le hA (hAE.trans_lt (by norm_num))
  refine ⟨hban.1, hban.2.trans ((div_le_div_of_nonneg_left (Matrix.spectralNorm_nonneg _)
    (by norm_num : (0 : ℝ) < 1 / 2) (by linarith)).trans_eq (by ring))⟩

private lemma spectralNorm_mul3_le {m₁ m₂ m₃ m₄ : Type*} [Fintype m₁] [Fintype m₂]
    [DecidableEq m₂] [Fintype m₃] [DecidableEq m₃] [Fintype m₄] [DecidableEq m₄]
    (X : Matrix m₁ m₂ ℝ) (Y : Matrix m₂ m₃ ℝ) (Z : Matrix m₃ m₄ ℝ) :
    Matrix.spectralNorm (X * Y * Z) ≤
      Matrix.spectralNorm X * Matrix.spectralNorm Y * Matrix.spectralNorm Z :=
  (Matrix.spectralNorm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_right (Matrix.spectralNorm_mul_le _ _) (Matrix.spectralNorm_nonneg _))

/-- **Deterministic Neumann remainder bound** (Appendix Lemma C.3): when `IsUnit M`,
`s = σ_min(M) > 0`, `0 ≤ λ ≤ s / 2`, and `‖Δ_M‖ ≤ s / 4`, both `A = M + λ I` and `Â = A + Δ_M`
are invertible with `‖A⁻¹‖ ≤ 2 / s`, `‖Â⁻¹‖ ≤ 4 / s`, and
`‖Rem‖ ≤ 4 s⁻² ‖Δ_M‖ ‖Δ_r‖ + 16 s⁻³ ‖Δ_M‖² ‖r̂‖`. -/
theorem neumann_remainder_bound {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype κ] [DecidableEq κ] {M ΔM : Matrix ι ι ℝ} (Δr hatr : Matrix ι κ ℝ) {lam : ℝ}
    (hM : IsUnit M) (hlam_nn : 0 ≤ lam)
    (hlam_le : lam ≤ M.singularValue (Fintype.card ι - 1) / 2)
    (hΔM : Matrix.spectralNorm ΔM ≤ M.singularValue (Fintype.card ι - 1) / 4) :
    let s := M.singularValue (Fintype.card ι - 1)
    let A := M + lam • (1 : Matrix ι ι ℝ)
    let hatA := A + ΔM
    0 < s ∧ IsUnit A ∧ Matrix.spectralNorm A⁻¹ ≤ 2 / s ∧
      IsUnit hatA ∧ Matrix.spectralNorm hatA⁻¹ ≤ 4 / s ∧
      Matrix.spectralNorm (neumannRemainder A hatA ΔM Δr hatr) ≤
        4 * s⁻¹ ^ 2 * Matrix.spectralNorm ΔM * Matrix.spectralNorm Δr +
          16 * s⁻¹ ^ 3 * Matrix.spectralNorm ΔM ^ 2 * Matrix.spectralNorm hatr := by
  dsimp only
  let s := M.singularValue (Fintype.card ι - 1)
  let A := M + lam • (1 : Matrix ι ι ℝ)
  let hatA := A + ΔM
  have hs_eq : s = (Matrix.spectralNorm M⁻¹)⁻¹ := singularValue_min_eq_inv_spectralNorm_inv hM
  have hs_pos : 0 < s := by rw [hs_eq]; exact inv_pos.mpr (spectralNorm_inv_pos_of_isUnit hM)
  have hMinv : Matrix.spectralNorm M⁻¹ = s⁻¹ := by rw [hs_eq, inv_inv]
  have hE : Matrix.spectralNorm (lam • (1 : Matrix ι ι ℝ)) ≤ s / 2 := by
    rw [Matrix.spectralNorm_smul, abs_of_nonneg hlam_nn]
    exact (mul_le_of_le_one_right hlam_nn (spectralNorm_one_le ι)).trans hlam_le
  have hprod1 : Matrix.spectralNorm M⁻¹ * Matrix.spectralNorm (lam • (1 : Matrix ι ι ℝ)) ≤
      1 / 2 := by
    rw [hMinv]
    exact (mul_le_mul_of_nonneg_left hE (by positivity)).trans_eq (by field_simp [hs_pos.ne'])
  obtain ⟨hA_unit, hAinv_2⟩ := isUnit_add_inv_spectralNorm_le hM hprod1
  have hAinv_le : Matrix.spectralNorm A⁻¹ ≤ 2 / s := hAinv_2.trans_eq (by rw [hMinv]; ring)
  have hprod2 : Matrix.spectralNorm A⁻¹ * Matrix.spectralNorm ΔM ≤ 1 / 2 := by
    change Matrix.spectralNorm ΔM ≤ s / 4 at hΔM
    refine (mul_le_mul hAinv_le hΔM (Matrix.spectralNorm_nonneg _) (by positivity)).trans_eq ?_
    field_simp [hs_pos.ne']; norm_num
  obtain ⟨hhatA_unit, hhatAinv_2⟩ := isUnit_add_inv_spectralNorm_le hA_unit hprod2
  have hhatAinv_le : Matrix.spectralNorm hatA⁻¹ ≤ 4 / s :=
    hhatAinv_2.trans ((mul_le_mul_of_nonneg_left hAinv_le (by norm_num)).trans_eq (by ring))
  refine ⟨hs_pos, hA_unit, hAinv_le, hhatA_unit, hhatAinv_le, ?_⟩
  rw [neumannRemainder_def]
  have hΔM_nn : 0 ≤ Matrix.spectralNorm ΔM := Matrix.spectralNorm_nonneg _
  have hAΔA : Matrix.spectralNorm (A⁻¹ * ΔM * A⁻¹) ≤
      (2 / s) * Matrix.spectralNorm ΔM * (2 / s) :=
    (spectralNorm_mul3_le A⁻¹ ΔM A⁻¹).trans (mul_le_mul
      (mul_le_mul_of_nonneg_right hAinv_le hΔM_nn) hAinv_le (Matrix.spectralNorm_nonneg _)
      (by positivity))
  have hn1 : Matrix.spectralNorm (-(A⁻¹ * ΔM * A⁻¹ * Δr)) ≤
      4 * s⁻¹ ^ 2 * Matrix.spectralNorm ΔM * Matrix.spectralNorm Δr := by
    rw [Matrix.spectralNorm_neg]
    exact ((Matrix.spectralNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hAΔA
      (Matrix.spectralNorm_nonneg _))).trans_eq (by ring)
  have hn2 : Matrix.spectralNorm (A⁻¹ * ΔM * A⁻¹ * ΔM * hatA⁻¹ * hatr) ≤
      16 * s⁻¹ ^ 3 * Matrix.spectralNorm ΔM ^ 2 * Matrix.spectralNorm hatr := by
    have h5 := (spectralNorm_mul3_le (A⁻¹ * ΔM * A⁻¹) ΔM hatA⁻¹).trans (mul_le_mul
      (mul_le_mul_of_nonneg_right hAΔA hΔM_nn) hhatAinv_le (Matrix.spectralNorm_nonneg _)
      (by positivity))
    exact ((Matrix.spectralNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_right h5
      (Matrix.spectralNorm_nonneg _))).trans_eq (by ring)
  exact (Matrix.spectralNorm_add_le _ _).trans (add_le_add hn1 hn2)

/-- **Neumann cross-term identity** (Appendix Lemma C.3): for `hatA = A + ΔM`, `hatr = r + Δr`,
`hatv = v + Δv`, `Θ = A⁻¹ * r`, `hatΘ = hatA⁻¹ * hatr`, and `w = A⁻¹ᵀ *ᵥ v`,
`hatΘᵀ *ᵥ hatv = Θᵀ *ᵥ v + Θᵀ *ᵥ Δv + (Δr - ΔM * Θ)ᵀ *ᵥ w + Remᵀ *ᵥ v + (hatΘ - Θ)ᵀ *ᵥ Δv`. -/
theorem neumann_cross_term_identity {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    {A hatA ΔM : Matrix ι ι ℝ} {r hatr Δr : Matrix ι κ ℝ} {v hatv Δv : ι → ℝ}
    (hhatA : hatA = A + ΔM) (hhatr : hatr = r + Δr) (hhatv : hatv = v + Δv)
    (hA : IsUnit A) (hhatA_unit : IsUnit hatA) :
    let Θ := A⁻¹ * r
    let hatΘ := hatA⁻¹ * hatr
    let w := A⁻¹ᵀ *ᵥ v
    let Rem := neumannRemainder A hatA ΔM Δr hatr
    hatΘᵀ *ᵥ hatv = Θᵀ *ᵥ v + Θᵀ *ᵥ Δv + (Δr - ΔM * Θ)ᵀ *ᵥ w + Remᵀ *ᵥ v +
      (hatΘ - Θ)ᵀ *ᵥ Δv := by
  dsimp only
  have hrem := neumann_remainder_identity hhatA hhatr hA hhatA_unit
  have hsplit : hatA⁻¹ * hatr = (A⁻¹ * r) + (hatA⁻¹ * hatr - A⁻¹ * r) := by abel
  have h1 : (A⁻¹ * (Δr - ΔM * (A⁻¹ * r)))ᵀ *ᵥ v = (Δr - ΔM * (A⁻¹ * r))ᵀ *ᵥ (A⁻¹ᵀ *ᵥ v) := by
    rw [Matrix.transpose_mul, Matrix.mulVec_mulVec]
  rw [hhatv, Matrix.mulVec_add]
  conv_lhs =>
    lhs; rw [hsplit, hrem, Matrix.transpose_add, Matrix.transpose_add, Matrix.add_mulVec,
      Matrix.add_mulVec, h1]
  conv_lhs => rhs; rw [hsplit, Matrix.transpose_add, Matrix.add_mulVec]
  abel

/-- Empirical sample average `n⁻¹ ∑_{i=0}^{n-1} X_i(ω)`. -/
noncomputable def empMean {Ω E : Type*} [AddCommMonoid E] [Module ℝ E]
    (n : ℕ) (X : ℕ → Ω → E) (ω : Ω) : E :=
  ((n : ℝ)⁻¹) • ∑ i ∈ Finset.range n, X i ω

theorem empMean_def {Ω E : Type*} [AddCommMonoid E] [Module ℝ E]
    (n : ℕ) (X : ℕ → Ω → E) :
    empMean n X = fun ω ↦ ((n : ℝ)⁻¹) • ∑ i ∈ Finset.range n, X i ω := by rfl

@[simp, grind =]
theorem empMean_apply {Ω E : Type*} [AddCommMonoid E] [Module ℝ E]
    (n : ℕ) (X : ℕ → Ω → E) (ω : Ω) :
    empMean n X ω = ((n : ℝ)⁻¹) • ∑ i ∈ Finset.range n, X i ω := by rfl

/-- Empirical design matrix `M̂_n = n⁻¹ ∑ R_i a_i b_iᵀ`. -/
noncomputable def empDesignMatrix {Ω ι : Type*} (R : ℕ → Ω → ℝ) (a b : ℕ → Ω → ι → ℝ)
    (n : ℕ) (ω : Ω) : Matrix ι ι ℝ :=
  Matrix.of fun r s ↦ empMean n (fun i ω' ↦ R i ω' * a i ω' r * b i ω' s) ω

theorem empDesignMatrix_def {Ω ι : Type*} (R : ℕ → Ω → ℝ) (a b : ℕ → Ω → ι → ℝ) (n : ℕ) :
    empDesignMatrix R a b n =
      fun ω ↦ Matrix.of fun r s ↦ empMean n (fun i ω' ↦ R i ω' * a i ω' r * b i ω' s) ω := by rfl

@[simp, grind =]
theorem empDesignMatrix_apply {Ω ι : Type*} (R : ℕ → Ω → ℝ) (a b : ℕ → Ω → ι → ℝ)
    (n : ℕ) (ω : Ω) (r s : ι) :
    empDesignMatrix R a b n ω r s = empMean n (fun i ω' ↦ R i ω' * a i ω' r * b i ω' s) ω := by rfl

/-- Empirical right-hand side matrix `r̂_n(β) = n⁻¹ ∑ R_i a_i ψ_i(β)ᵀ`. -/
noncomputable def empRhsMatrix {Ω ι κ B : Type*} (R : ℕ → Ω → ℝ) (a : ℕ → Ω → ι → ℝ)
    (ψ : ℕ → Ω → B → κ → ℝ) (β : B) (n : ℕ) (ω : Ω) : Matrix ι κ ℝ :=
  Matrix.of fun r s ↦ empMean n (fun i ω' ↦ R i ω' * a i ω' r * ψ i ω' β s) ω

theorem empRhsMatrix_def {Ω ι κ B : Type*} (R : ℕ → Ω → ℝ) (a : ℕ → Ω → ι → ℝ)
    (ψ : ℕ → Ω → B → κ → ℝ) (β : B) (n : ℕ) :
    empRhsMatrix R a ψ β n = fun ω ↦ Matrix.of fun r s ↦
      empMean n (fun i ω' ↦ R i ω' * a i ω' r * ψ i ω' β s) ω := by rfl

@[simp, grind =]
theorem empRhsMatrix_apply {Ω ι κ B : Type*} (R : ℕ → Ω → ℝ) (a : ℕ → Ω → ι → ℝ)
    (ψ : ℕ → Ω → B → κ → ℝ) (β : B) (n : ℕ) (ω : Ω) (r : ι) (s : κ) :
    empRhsMatrix R a ψ β n ω r s =
      empMean n (fun i ω' ↦ R i ω' * a i ω' r * ψ i ω' β s) ω := by rfl

/-- Empirical missing-sieve mean `v̂_n = n⁻¹ ∑ (1 - R_i) b_i`. -/
noncomputable def empMissingSieveMean {Ω ι : Type*} (R : ℕ → Ω → ℝ) (b : ℕ → Ω → ι → ℝ)
    (n : ℕ) (ω : Ω) : ι → ℝ :=
  fun s ↦ empMean n (fun i ω' ↦ (1 - R i ω') * b i ω' s) ω

theorem empMissingSieveMean_def {Ω ι : Type*} (R : ℕ → Ω → ℝ) (b : ℕ → Ω → ι → ℝ) (n : ℕ) :
    empMissingSieveMean R b n =
      fun ω s ↦ empMean n (fun i ω' ↦ (1 - R i ω') * b i ω' s) ω := by rfl

@[simp, grind =]
theorem empMissingSieveMean_apply {Ω ι : Type*} (R : ℕ → Ω → ℝ) (b : ℕ → Ω → ι → ℝ)
    (n : ℕ) (ω : Ω) (s : ι) :
    empMissingSieveMean R b n ω s = empMean n (fun i ω' ↦ (1 - R i ω') * b i ω' s) ω := by rfl

/-- Exact algebraic identity `n⁻¹ ∑_i (1 - R_i) (Θ̂ᵀ b_i) = Θ̂ᵀ v̂_n`. -/
theorem transpose_mulVec_empMissingSieveMean {Ω ι κ : Type*} [Fintype ι]
    (R : ℕ → Ω → ℝ) (b : ℕ → Ω → ι → ℝ) (Θhat : Matrix ι κ ℝ) (n : ℕ) (ω : Ω) (j : κ) :
    (Θhatᵀ *ᵥ empMissingSieveMean R b n ω) j =
      empMean n (fun i ω' ↦ (1 - R i ω') * (Θhatᵀ *ᵥ b i ω') j) ω := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, empMissingSieveMean_apply,
    empMean_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring

private lemma memLp_comp_pi_nr {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω}
    {f : Ω → ι → ℝ} {p : ℝ≥0∞} (hf : MemLp f p P) (i : ι) : MemLp (fun ω ↦ f ω i) p P :=
  hf.mono ((measurable_pi_apply i).comp_aemeasurable hf.aemeasurable |>.aestronglyMeasurable)
    (ae_of_all P fun ω ↦ norm_le_pi_norm (f ω) i)

private lemma memLp_two_mul_four_nr {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 4 P) (hg : MemLp g 4 P) : MemLp (fun ω ↦ f ω * g ω) 2 P :=
  have : ENNReal.HolderTriple 4 4 2 := ⟨by
    change (4 : ℝ≥0∞)⁻¹ + 4⁻¹ = 2⁻¹
    rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (by simp) (by simp),
      ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]⟩
  hf.mul hg

private lemma memLp_two_of_memLp_four_nr {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {f : Ω → ℝ} (hf : MemLp f 4 P) : MemLp f 2 P :=
  hf.mono_exponent (by norm_num)

/-- **Chebyshev `L²` concentration for i.i.d. empirical averages**: for i.i.d. `X_i` in `L²`,
`‖empMean n X - E[X_0]‖₂ = O_p(n⁻¹/²)` and `‖empMean n X - E[X_0]‖₂ → 0` in probability. -/
theorem tendsto_measureReal_norm_empMean_sub_gt {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ι → ℝ}
    (h_indep : Pairwise fun i j ↦ IndepFun (X i) (X j) P)
    (h_ident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hX_mem : MemLp (X 0) 2 P) :
    (∀ ε > 0, ∃ C > 0, ∀ n : ℕ, 0 < n →
      P.real {ω | C / √(n : ℝ) < ‖WithLp.toLp 2 (empMean n X ω - ∫ ω', X 0 ω' ∂P)‖} < ε) ∧
    (∀ δ > 0, Tendsto (fun n ↦
      P.real {ω | δ < ‖WithLp.toLp 2 (empMean n X ω - ∫ ω', X 0 ω' ∂P)‖})
      atTop (𝓝 0)) := by
  by_cases hemp : IsEmpty ι
  · have hz : ∀ (n : ℕ) (ω : Ω),
        ‖WithLp.toLp 2 (empMean n X ω - ∫ ω', X 0 ω' ∂P)‖ = 0 := fun _ _ ↦ by
      simp [EuclideanSpace.norm_eq]
    have hempty : ∀ {n : ℕ} {t : ℝ}, 0 ≤ t →
        {ω | t < ‖WithLp.toLp 2 (empMean n X ω - ∫ ω', X 0 ω' ∂P)‖} = ∅ := fun ht ↦
      Set.eq_empty_of_forall_notMem fun ω hω ↦ by
        have h := Set.mem_ofPred.mp hω; rw [hz] at h; linarith
    exact ⟨fun ε hε ↦ ⟨1, one_pos, fun n _ ↦ by
        rw [hempty (div_nonneg zero_le_one (Real.sqrt_nonneg _)), measureReal_empty]; exact hε⟩,
      fun δ hδ ↦ by simp only [hempty hδ.le, measureReal_empty]; exact tendsto_const_nhds⟩
  have hne : Nonempty ι := not_isEmpty_iff.mp hemp
  let m : ℝ := Fintype.card ι
  have hm_pos : 0 < m := Nat.cast_pos.mpr Fintype.card_pos
  have hX_int : Integrable (X 0) P := hX_mem.integrable one_le_two
  let μ : ι → ℝ := fun j ↦ ∫ ω', X 0 ω' j ∂P
  have hμ_eq : ∀ j : ι, (∫ ω', X 0 ω' ∂P) j = μ j := fun j ↦ by
    have h := ((ContinuousLinearMap.proj (R := ℝ) j).integral_comp_comm hX_int).symm
    simpa [ContinuousLinearMap.proj_apply] using h
  let V : ℝ := ∑ j : ι, variance (fun ω ↦ X 0 ω j) P
  have hV_nn : 0 ≤ V := Finset.sum_nonneg fun _ _ ↦ variance_nonneg _ _
  have h_coord : ∀ (j : ι) {n : ℕ} (hn : 0 < n) {c : ℝ} (hc : 0 < c),
      P.real {ω | c ≤ |empMean n X ω j - μ j|} ≤ variance (fun ω ↦ X 0 ω j) P / (n * c ^ 2) := by
    intro j n hn c hc
    let Xj : ℕ → Ω → ℝ := fun i ω ↦ X i ω j
    let En : Ω → ℝ := fun ω ↦ empMean n X ω j
    have hX0j : MemLp (Xj 0) 2 P := memLp_comp_pi_nr hX_mem j
    have hXj_id : ∀ i, IdentDistrib (Xj i) (Xj 0) P P := fun i ↦
      (h_ident i).comp (measurable_pi_apply j)
    have hXj_mem : ∀ i, MemLp (Xj i) 2 P := fun i ↦ (hXj_id i).symm.memLp_snd hX0j
    have hXj_ind : Pairwise fun i₁ i₂ ↦ IndepFun (Xj i₁) (Xj i₂) P := fun _ _ hne ↦
      (h_indep hne).comp (measurable_pi_apply j) (measurable_pi_apply j)
    have hE : En = fun ω ↦ (n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, Xj i) ω := by
      ext ω; simp [En, Xj, empMean_apply, smul_eq_mul, Finset.sum_apply]
    have hEn_mem : MemLp En 2 P :=
      ((memLp_finsetSum (Finset.range n) fun i _ ↦ hXj_mem i).const_mul (n : ℝ)⁻¹).ae_eq
        (Filter.Eventually.of_forall fun ω ↦ by simp [hE])
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hEn_mean : ∫ ω, En ω ∂P = μ j := by
      rw [hE, integral_const_mul]; simp_rw [Finset.sum_apply]
      rw [integral_finsetSum _ fun i _ ↦ (hXj_mem i).integrable one_le_two]
      simp_rw [show ∀ i, ∫ ω, Xj i ω ∂P = μ j from fun i ↦ (hXj_id i).integral_eq]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp [hn_ne]
    have hEn_var : variance En P = variance (Xj 0) P / n := by
      rw [hE, variance_const_mul,
        IndepFun.variance_sum (fun i _ ↦ hXj_mem i) (hXj_ind.set_pairwise _)]
      simp_rw [show ∀ i, variance (Xj i) P = variance (Xj 0) P from
        fun i ↦ (hXj_id i).variance_eq]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp [hn_ne]
    have hμ := meas_ge_le_variance_div_sq hEn_mem hc
    rw [hEn_mean, hEn_var] at hμ
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hμ
    rw [ENNReal.toReal_ofReal (div_nonneg (div_nonneg (variance_nonneg _ _) (Nat.cast_nonneg _))
      (sq_nonneg _))] at hreal
    simpa [En, Measure.real, div_div, mul_comm (n : ℝ) (c ^ 2)] using hreal
  have h_tail : ∀ {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 < t),
      P.real {ω | t < ‖WithLp.toLp 2 (empMean n X ω - ∫ ω', X 0 ω' ∂P)‖} ≤
        (m * V) / (n * t ^ 2) := by
    intro n hn t ht
    have hsub : {ω | t < ‖WithLp.toLp 2 (empMean n X ω - ∫ ω', X 0 ω' ∂P)‖} ⊆
        ⋃ j : ι, {ω | t / √m ≤ |empMean n X ω j - μ j|} := by
      intro ω hω; rw [Set.mem_iUnion]; by_contra! hall
      have hsq_lt : ∑ j : ι, ‖empMean n X ω j - μ j‖ ^ 2 < ∑ _j : ι, (t / √m) ^ 2 :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦ by
          rw [Real.norm_eq_abs]
          exact pow_lt_pow_left₀ (not_le.mp (hall j)) (abs_nonneg _) two_ne_zero
      have hsum_eq : ∑ _j : ι, (t / √m) ^ 2 = t ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, m]
        rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
        field_simp [Nat.cast_ne_zero.mpr Fintype.card_ne_zero]
      have hnorm_lt : ‖WithLp.toLp 2 (empMean n X ω - ∫ ω', X 0 ω' ∂P)‖ < t :=
        (sq_lt_sq₀ (norm_nonneg _) ht.le).mp (by
          rw [EuclideanSpace.norm_sq_eq]; simp_rw [Pi.sub_apply, hμ_eq]
          exact hsq_lt.trans_eq hsum_eq)
      linarith [Set.mem_ofPred.mp hω]
    have ht_pos : 0 < t / √m := div_pos ht (Real.sqrt_pos.mpr hm_pos)
    calc P.real {ω | t < ‖WithLp.toLp 2 (empMean n X ω - ∫ ω', X 0 ω' ∂P)‖}
        ≤ P.real (⋃ j : ι, {ω | t / √m ≤ |empMean n X ω j - μ j|}) := measureReal_mono hsub
      _ ≤ ∑ j : ι, P.real {ω | t / √m ≤ |empMean n X ω j - μ j|} := by
          simpa using measureReal_biUnion_finset_le Finset.univ _
      _ ≤ ∑ j : ι, variance (fun ω ↦ X 0 ω j) P / (n * (t / √m) ^ 2) :=
          Finset.sum_le_sum fun j _ ↦ h_coord j hn ht_pos
      _ = (m * V) / (n * t ^ 2) := by
          rw [← Finset.sum_div, div_pow, Real.sq_sqrt hm_pos.le]
          change V / ((n : ℝ) * (t ^ 2 / m)) = _; field_simp [hm_pos.ne']
  refine ⟨fun ε hε ↦ ?_, fun δ hδ ↦ ?_⟩
  · let C := √((m * V + 1) / ε)
    refine ⟨C, Real.sqrt_pos.mpr (by positivity), fun n hn ↦ (h_tail hn (div_pos
      (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)))).trans_lt ?_⟩
    have heq : (m * V) / ((n : ℝ) * (C / √(n : ℝ)) ^ 2) = (m * V) / ((m * V + 1) / ε) := by
      rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (by positivity)]
      field_simp [Nat.cast_ne_zero.mpr hn.ne']
    rw [heq]
    calc (m * V) / ((m * V + 1) / ε) = ε * (m * V / (m * V + 1)) := by
          field_simp [hε.ne', show m * V + 1 ≠ 0 by positivity]
      _ < ε * 1 := mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).mpr (by linarith)) hε
      _ = ε := mul_one ε
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
        Tendsto (fun n : ℕ ↦ ((m * V) / δ ^ 2) / (n : ℝ)) atTop (𝓝 0))
      (Eventually.of_forall fun _ ↦ measureReal_nonneg)
      (eventually_atTop.mpr ⟨1, fun n hn ↦ (h_tail hn hδ).trans_eq (by ring)⟩)

private lemma memLp_two_of_coord_memLp {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} {f : Ω → ι → ℝ} (hcomp : ∀ j : ι, MemLp (fun ω ↦ f ω j) 2 P) :
    MemLp f 2 P := by
  have hm := (aemeasurable_pi_iff.mpr fun j ↦ (hcomp j).aemeasurable).aestronglyMeasurable
  refine (memLp_finsetSum Finset.univ fun j _ ↦ (hcomp j).norm).of_le hm
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
  exact (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)).mpr
    fun j ↦ Finset.single_le_sum (fun q _ ↦ norm_nonneg (f ω q)) (Finset.mem_univ j)

private lemma memLp_two_of_bin_mul_four_prod {Ω ι₁ ι₂ : Type*} [MeasurableSpace Ω] [Fintype ι₁]
    [Fintype ι₂] {P : Measure Ω} {R : Ω → ℝ} {f : Ω → ι₁ → ℝ} {g : Ω → ι₂ → ℝ}
    (hR_ae : AEMeasurable R P) (hR_bin : ∀ᵐ ω ∂P, R ω = 0 ∨ R ω = 1)
    (hf : MemLp f 4 P) (hg : MemLp g 4 P) :
    MemLp (fun ω (p : ι₁ × ι₂) ↦ R ω * f ω p.1 * g ω p.2) 2 P := by
  refine memLp_two_of_coord_memLp fun p ↦
    (memLp_two_mul_four_nr (memLp_comp_pi_nr hf p.1) (memLp_comp_pi_nr hg p.2)).of_le
      ((hR_ae.aestronglyMeasurable.mul (memLp_comp_pi_nr hf p.1).aestronglyMeasurable).mul
        (memLp_comp_pi_nr hg p.2).aestronglyMeasurable) ?_
  filter_upwards [hR_bin] with ω hω
  rcases hω with h0 | h1
  · rw [h0, zero_mul, zero_mul, norm_zero]; positivity
  · rw [h1, one_mul]

private lemma spectralNorm_empMatrix_le_toLp {Ω ι₁ ι₂ : Type*} [MeasurableSpace Ω] [Fintype ι₁]
    [Fintype ι₂] [DecidableEq ι₂] {P : Measure Ω} (X : ℕ → Ω → (ι₁ × ι₂) → ℝ)
    (hX_int : Integrable (X 0) P) (n : ℕ) (ω : Ω) :
    Matrix.spectralNorm (Matrix.of (fun r s ↦ empMean n (fun i ω' ↦ X i ω' (r, s)) ω) -
        Matrix.of (fun r s ↦ ∫ ω', X 0 ω' (r, s) ∂P)) ≤
      ‖WithLp.toLp 2 (empMean n X ω - ∫ ω', X 0 ω' ∂P)‖ := by
  let D : Matrix ι₁ ι₂ ℝ :=
    Matrix.of (fun r s ↦ empMean n (fun i ω' ↦ X i ω' (r, s)) ω) -
      Matrix.of (fun r s ↦ ∫ ω', X 0 ω' (r, s) ∂P)
  refine (Matrix.spectralNorm_le_frobenius_norm D).trans_eq ?_
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, EuclideanSpace.norm_eq,
    Fintype.sum_prod_type]
  congr 1; refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  have hμ := ((ContinuousLinearMap.proj (R := ℝ) (r, s)).integral_comp_comm hX_int).symm
  rw [ContinuousLinearMap.proj_apply] at hμ
  have hDrs : D r s = (empMean n X ω - ∫ ω', X 0 ω' ∂P) (r, s) := by
    simp only [D, Matrix.sub_apply, Matrix.of_apply, Pi.sub_apply, hμ, empMean_apply,
      Pi.smul_apply, smul_eq_mul, Finset.sum_apply]; rfl
  rw [Real.rpow_two, hDrs, WithLp.ofLp_toLp]

/-- **Neumann invertibility event probability tends to 1** (Appendix Lemma C.3): under i.i.d.
fourth-moment assumptions and nonsingular `M = designMatrix P (R 0) (a 0) (b 0)` with smallest
singular value `s`, `P({‖M̂_n - M‖ ≤ s / 4}) → 1` as `n → ∞`. -/
theorem tendsto_measureReal_neumann_event {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [DecidableEq ι] [Nonempty ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {R : ℕ → Ω → ℝ} {a b : ℕ → Ω → ι → ℝ}
    (h_indep : Pairwise fun i j ↦
      IndepFun (fun ω ↦ (R i ω, a i ω, b i ω)) (fun ω ↦ (R j ω, a j ω, b j ω)) P)
    (h_ident : ∀ i, IdentDistrib (fun ω ↦ (R i ω, a i ω, b i ω))
      (fun ω ↦ (R 0 ω, a 0 ω, b 0 ω)) P P)
    (hR_bin : ∀ᵐ ω ∂P, R 0 ω = 0 ∨ R 0 ω = 1)
    (ha_mem : MemLp (a 0) 4 P) (hb_mem : MemLp (b 0) 4 P)
    (hM : NonSingularDesign (designMatrix P (R 0) (a 0) (b 0))) :
    let M := designMatrix P (R 0) (a 0) (b 0)
    let s := M.singularValue (Fintype.card ι - 1)
    Tendsto (fun n ↦ P.real {ω | Matrix.spectralNorm (empDesignMatrix R a b n ω - M) ≤ s / 4})
      atTop (𝓝 1) := by
  dsimp only
  set M := designMatrix P (R 0) (a 0) (b 0)
  set s := M.singularValue (Fintype.card ι - 1)
  have hs_pos : 0 < s := by
    dsimp only [s]; rw [singularValue_min_eq_inv_spectralNorm_inv hM]
    exact inv_pos.mpr (spectralNorm_inv_pos_of_isUnit hM)
  let φ : ℝ × (ι → ℝ) × (ι → ℝ) → (ι × ι) → ℝ := fun t p ↦ t.1 * t.2.1 p.1 * t.2.2 p.2
  have hφ : Measurable φ := Measurable.of_eval fun _ ↦ by dsimp only [φ]; fun_prop
  let X : ℕ → Ω → (ι × ι) → ℝ := fun i ω ↦ φ (R i ω, a i ω, b i ω)
  have hX_mem : MemLp (X 0) 2 P := memLp_two_of_bin_mul_four_prod
    (measurable_fst.comp_aemeasurable (h_ident 0).aemeasurable_snd) hR_bin ha_mem hb_mem
  have h_tend := (tendsto_measureReal_norm_empMean_sub_gt
    (fun _ _ hne ↦ (h_indep hne).comp hφ hφ) (fun i ↦ (h_ident i).comp hφ) hX_mem).2
    (s / 4) (by positivity)
  have hbad_zero : Tendsto (fun n ↦ P.real {ω |
      s / 4 < Matrix.spectralNorm (empDesignMatrix R a b n ω - M)}) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_tend
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) (Eventually.of_forall fun n ↦
        measureReal_mono fun ω hω ↦ lt_of_lt_of_le (Set.mem_ofPred.mp hω)
          (spectralNorm_empMatrix_le_toLp X (hX_mem.integrable one_le_two) n ω))
  have hlo : ∀ n : ℕ, 1 - P.real {ω |
      s / 4 < Matrix.spectralNorm (empDesignMatrix R a b n ω - M)} ≤
      P.real {ω | Matrix.spectralNorm (empDesignMatrix R a b n ω - M) ≤ s / 4} := fun n ↦ by
    let S_good : Set Ω := {ω | Matrix.spectralNorm (empDesignMatrix R a b n ω - M) ≤ s / 4}
    have hu := measureReal_union_le (μ := P) S_good S_goodᶜ
    rw [Set.union_compl_self, Measure.real, measure_univ, ENNReal.toReal_one,
      show S_goodᶜ = {ω | s / 4 < Matrix.spectralNorm (empDesignMatrix R a b n ω - M)} from by
        ext ω; simp [S_good, not_le]] at hu
    linarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using tendsto_const_nhds.sub hbad_zero)
    tendsto_const_nhds (Eventually.of_forall hlo) (Eventually.of_forall fun _ ↦ measureReal_le_one)

/-- **Neumann remainder `O_p(n⁻¹)` stochastic bounds** (Appendix Lemma C.3): under i.i.d.
fourth-moment assumptions `FourthMomentsFinite`, nonsingular `M`, and `0 ≤ λ_n ≤ s / 2`,
the event `{‖Δ_M‖ ≤ s / 4}` has probability tending to `1`, and `‖Rem‖`, `‖Remᵀ v‖`, and
`‖(Θ̂_λ - Θ_λ)ᵀ Δ_v‖` are all `O_p(n⁻¹)`. -/
theorem neumann_remainder_Op_inv_n {Ω ι κ B : Type*} [MeasurableSpace Ω] [Fintype ι]
    [DecidableEq ι] [Nonempty ι] [Fintype κ] [DecidableEq κ]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {R : ℕ → Ω → ℝ} {a b : ℕ → Ω → ι → ℝ} {ψ : ℕ → Ω → B → κ → ℝ} (β₀ : B) {δ₀ : Ω → κ → ℝ}
    (h_indep : Pairwise fun i j ↦
      IndepFun (fun ω ↦ (R i ω, a i ω, b i ω, ψ i ω β₀))
        (fun ω ↦ (R j ω, a j ω, b j ω, ψ j ω β₀)) P)
    (h_ident : ∀ i, IdentDistrib (fun ω ↦ (R i ω, a i ω, b i ω, ψ i ω β₀))
      (fun ω ↦ (R 0 ω, a 0 ω, b 0 ω, ψ 0 ω β₀)) P P)
    (hR_bin : ∀ᵐ ω ∂P, R 0 ω = 0 ∨ R 0 ω = 1)
    (hmom : FourthMomentsFinite P (a 0) (b 0) (fun ω ↦ ψ 0 ω β₀) δ₀)
    (hM : NonSingularDesign (designMatrix P (R 0) (a 0) (b 0)))
    {lam : ℕ → ℝ} (hlam_nn : ∀ n, 0 ≤ lam n)
    (hlam_le : ∀ n, lam n ≤
      (designMatrix P (R 0) (a 0) (b 0)).singularValue (Fintype.card ι - 1) / 2) :
    let M := designMatrix P (R 0) (a 0) (b 0)
    let r := rhsMatrix P (R 0) (a 0) (ψ 0) β₀
    let v := missingSieveMean P (R 0) (b 0)
    let s := M.singularValue (Fintype.card ι - 1)
    let ΔM n ω := empDesignMatrix R a b n ω - M
    let Δr n ω := empRhsMatrix R a ψ β₀ n ω - r
    let Δv n ω := empMissingSieveMean R b n ω - v
    let A n := M + lam n • (1 : Matrix ι ι ℝ)
    let hatA n ω := empDesignMatrix R a b n ω + lam n • (1 : Matrix ι ι ℝ)
    let hatr n ω := empRhsMatrix R a ψ β₀ n ω
    let Rem n ω := neumannRemainder (A n) (hatA n ω) (ΔM n ω) (Δr n ω) (hatr n ω)
    let Θ n := (A n)⁻¹ * r
    let hatΘ n ω := (hatA n ω)⁻¹ * hatr n ω
    Tendsto (fun n ↦ P.real {ω | Matrix.spectralNorm (ΔM n ω) ≤ s / 4}) atTop (𝓝 1) ∧
    (∀ ε > 0, ∃ C > 0, ∀ᶠ (n : ℕ) in atTop,
      P.real {ω | C / (n : ℝ) < Matrix.spectralNorm (Rem n ω)} < ε) ∧
    (∀ ε > 0, ∃ C > 0, ∀ᶠ (n : ℕ) in atTop,
      P.real {ω | C / (n : ℝ) < ‖WithLp.toLp 2 ((Rem n ω)ᵀ *ᵥ v)‖} < ε) ∧
    (∀ ε > 0, ∃ C > 0, ∀ᶠ (n : ℕ) in atTop,
      P.real {ω | C / (n : ℝ) < ‖WithLp.toLp 2 ((hatΘ n ω - Θ n)ᵀ *ᵥ Δv n ω)‖} < ε) := by
  dsimp only
  set M := designMatrix P (R 0) (a 0) (b 0)
  set r := rhsMatrix P (R 0) (a 0) (ψ 0) β₀
  set v := missingSieveMean P (R 0) (b 0)
  set s := M.singularValue (Fintype.card ι - 1)
  have hs_pos : 0 < s := by
    dsimp only [s]; rw [singularValue_min_eq_inv_spectralNorm_inv hM]
    exact inv_pos.mpr (spectralNorm_inv_pos_of_isUnit hM)
  let dropψ : ℝ × (ι → ℝ) × (ι → ℝ) × (κ → ℝ) → ℝ × (ι → ℝ) × (ι → ℝ) :=
    fun t ↦ (t.1, t.2.1, t.2.2.1)
  have hdropψ : Measurable dropψ := by dsimp only [dropψ]; fun_prop
  refine ⟨tendsto_measureReal_neumann_event
    (fun _ _ hne ↦ (h_indep hne).comp hdropψ hdropψ)
    (fun i ↦ (h_ident i).comp hdropψ) hR_bin hmom.1 hmom.2.1 hM, ?_⟩
  have hR_ae : AEMeasurable (R 0) P := measurable_fst.comp_aemeasurable (h_ident 0).aemeasurable_snd
  let φM : ℝ × (ι → ℝ) × (ι → ℝ) × (κ → ℝ) → (ι × ι) → ℝ :=
    fun t p ↦ t.1 * t.2.1 p.1 * t.2.2.1 p.2
  let φr : ℝ × (ι → ℝ) × (ι → ℝ) × (κ → ℝ) → (ι × κ) → ℝ :=
    fun t p ↦ t.1 * t.2.1 p.1 * t.2.2.2 p.2
  let φv : ℝ × (ι → ℝ) × (ι → ℝ) × (κ → ℝ) → ι → ℝ := fun t j ↦ (1 - t.1) * t.2.2.1 j
  have hφM : Measurable φM := Measurable.of_eval fun _ ↦ by dsimp only [φM]; fun_prop
  have hφr : Measurable φr := Measurable.of_eval fun _ ↦ by dsimp only [φr]; fun_prop
  have hφv : Measurable φv := Measurable.of_eval fun _ ↦ by dsimp only [φv]; fun_prop
  let XM : ℕ → Ω → (ι × ι) → ℝ := fun i ω ↦ φM (R i ω, a i ω, b i ω, ψ i ω β₀)
  let Xr : ℕ → Ω → (ι × κ) → ℝ := fun i ω ↦ φr (R i ω, a i ω, b i ω, ψ i ω β₀)
  let Xv : ℕ → Ω → ι → ℝ := fun i ω ↦ φv (R i ω, a i ω, b i ω, ψ i ω β₀)
  have hXM_mem : MemLp (XM 0) 2 P := memLp_two_of_bin_mul_four_prod hR_ae hR_bin hmom.1 hmom.2.1
  have hXr_mem : MemLp (Xr 0) 2 P := memLp_two_of_bin_mul_four_prod hR_ae hR_bin hmom.1 hmom.2.2.1
  have hXv_mem : MemLp (Xv 0) 2 P := memLp_two_of_coord_memLp fun j ↦ by
    have hb2 := memLp_two_of_memLp_four_nr (memLp_comp_pi_nr hmom.2.1 j)
    refine hb2.of_le (((measurable_const.sub measurable_id).comp_aemeasurable
      hR_ae).aestronglyMeasurable.mul hb2.aestronglyMeasurable) ?_
    filter_upwards [hR_bin] with ω hω
    rcases hω with h0 | h1
    · rw [show Xv 0 ω j = b 0 ω j by dsimp [Xv, φv]; rw [h0]; ring]
    · rw [show Xv 0 ω j = 0 by dsimp [Xv, φv]; rw [h1]; ring, norm_zero]; exact norm_nonneg _
  have hOpM := (tendsto_measureReal_norm_empMean_sub_gt
    (fun _ _ hne ↦ (h_indep hne).comp hφM hφM) (fun i ↦ (h_ident i).comp hφM) hXM_mem).1
  have hOpr := (tendsto_measureReal_norm_empMean_sub_gt
    (fun _ _ hne ↦ (h_indep hne).comp hφr hφr) (fun i ↦ (h_ident i).comp hφr) hXr_mem).1
  have hOpv := (tendsto_measureReal_norm_empMean_sub_gt
    (fun _ _ hne ↦ (h_indep hne).comp hφv hφv) (fun i ↦ (h_ident i).comp hφv) hXv_mem).1
  have hv_eq : v = ∫ ω', Xv 0 ω' ∂P := by
    ext j
    have hproj := ((ContinuousLinearMap.proj (R := ℝ) j).integral_comp_comm
      (hXv_mem.integrable one_le_two)).symm
    rw [ContinuousLinearMap.proj_apply] at hproj
    simpa [v, missingSieveMean_apply, Xv, φv] using hproj.symm
  let ΔM' n ω := empDesignMatrix R a b n ω - M
  let Δr' n ω := empRhsMatrix R a ψ β₀ n ω - r
  let Δv' n ω := empMissingSieveMean R b n ω - v
  let A' n := M + lam n • (1 : Matrix ι ι ℝ)
  let hatA' n ω := empDesignMatrix R a b n ω + lam n • (1 : Matrix ι ι ℝ)
  let hatr' n ω := empRhsMatrix R a ψ β₀ n ω
  let Rem' n ω := neumannRemainder (A' n) (hatA' n ω) (ΔM' n ω) (Δr' n ω) (hatr' n ω)
  let Θ' n := (A' n)⁻¹ * r
  let hatΘ' n ω := (hatA' n ω)⁻¹ * hatr' n ω
  have h_master : ∀ ε > 0, ∃ C > 0, ∀ᶠ (n : ℕ) in atTop,
      P.real {ω | C / (n : ℝ) < Matrix.spectralNorm (Rem' n ω)} < ε ∧
      P.real {ω | C / (n : ℝ) < ‖WithLp.toLp 2 ((Rem' n ω)ᵀ *ᵥ v)‖} < ε ∧
      P.real {ω | C / (n : ℝ) < ‖WithLp.toLp 2 ((hatΘ' n ω - Θ' n)ᵀ *ᵥ Δv' n ω)‖} < ε := by
    intro ε hε
    obtain ⟨CM, hCM_pos, hCM⟩ := hOpM (ε / 3) (by positivity)
    obtain ⟨Cr, hCr_pos, hCr⟩ := hOpr (ε / 3) (by positivity)
    obtain ⟨Cv, hCv_pos, hCv⟩ := hOpv (ε / 3) (by positivity)
    let C1 := 4 * s⁻¹ ^ 2 * CM * Cr + 16 * s⁻¹ ^ 3 * CM ^ 2 * (Matrix.spectralNorm r + 1)
    let C2 := C1 * ‖WithLp.toLp 2 v‖
    let C3 := ((2 / s) * (Cr + (2 / s) * Matrix.spectralNorm r * CM) + C1) * Cv
    let C := max C1 (max C2 C3) + 1
    have hr_nn : 0 ≤ Matrix.spectralNorm r := Matrix.spectralNorm_nonneg _
    have hC1 : 0 ≤ C1 := by positivity
    have hC_pos : 0 < C := by dsimp only [C]; linarith [le_max_left C1 (max C2 C3)]
    obtain ⟨NM, hNM⟩ := eventually_atTop.mp ((tendsto_const_nhds.div_atTop
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop) :
        Tendsto (fun n : ℕ ↦ CM / √(n : ℝ)) atTop (𝓝 0)).eventually
      (Iic_mem_nhds (div_pos hs_pos (by norm_num) : (0 : ℝ) < s / 4)))
    obtain ⟨Nr, hNr⟩ := eventually_atTop.mp ((tendsto_const_nhds.div_atTop
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop) :
        Tendsto (fun n : ℕ ↦ Cr / √(n : ℝ)) atTop (𝓝 0)).eventually (Iic_mem_nhds zero_lt_one))
    refine ⟨C, hC_pos, eventually_atTop.mpr ⟨max 1 (max NM Nr), fun n hn ↦ ?_⟩⟩
    have hn_pos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_left _ _) hn)
    have hn_pos' : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
    have hsqn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos'
    have hsqn_sq : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos'.le
    have hsqn_1 : 1 ≤ √(n : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hn_pos)
    have hCM_s := hNM n (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn)
    have hCr_1 := hNr n (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn)
    let BM : Set Ω := {ω | CM / √(n : ℝ) < Matrix.spectralNorm (ΔM' n ω)}
    let Br : Set Ω := {ω | Cr / √(n : ℝ) < Matrix.spectralNorm (Δr' n ω)}
    let Bv : Set Ω := {ω | Cv / √(n : ℝ) < ‖WithLp.toLp 2 (Δv' n ω)‖}
    have hBM_lt : P.real BM < ε / 3 := lt_of_le_of_lt (measureReal_mono fun ω hω ↦
      lt_of_lt_of_le (Set.mem_ofPred.mp hω)
        (spectralNorm_empMatrix_le_toLp XM (hXM_mem.integrable one_le_two) n ω)) (hCM n hn_pos)
    have hBr_lt : P.real Br < ε / 3 := lt_of_le_of_lt (measureReal_mono fun ω hω ↦
      lt_of_lt_of_le (Set.mem_ofPred.mp hω)
        (spectralNorm_empMatrix_le_toLp Xr (hXr_mem.integrable one_le_two) n ω)) (hCr n hn_pos)
    have hBv_lt : P.real Bv < ε / 3 := by
      refine lt_of_le_of_lt (measureReal_mono fun ω hω ↦ ?_) (hCv n hn_pos)
      have hXv_emp : empMean n Xv ω = empMissingSieveMean R b n ω := by
        ext j; simp [empMean_apply, empMissingSieveMean_apply, Finset.sum_apply, Xv, φv]
      change Cv / √(n : ℝ) < ‖WithLp.toLp 2 (empMean n Xv ω - ∫ ω', Xv 0 ω' ∂P)‖
      rw [hXv_emp, ← hv_eq]; exact Set.mem_ofPred.mp hω
    have hU_lt : P.real (BM ∪ Br ∪ Bv) < ε :=
      ((measureReal_union_le (BM ∪ Br) Bv).trans
        (add_le_add (measureReal_union_le BM Br) le_rfl)).trans_lt (by linarith)
    have hgood : ∀ ω, ω ∉ BM ∪ Br ∪ Bv → Matrix.spectralNorm (Rem' n ω) ≤ C / (n : ℝ) ∧
        ‖WithLp.toLp 2 ((Rem' n ω)ᵀ *ᵥ v)‖ ≤ C / (n : ℝ) ∧
        ‖WithLp.toLp 2 ((hatΘ' n ω - Θ' n)ᵀ *ᵥ Δv' n ω)‖ ≤ C / (n : ℝ) := fun ω hω ↦ by
      have hM_le : Matrix.spectralNorm (ΔM' n ω) ≤ CM / √(n : ℝ) :=
        not_lt.mp fun h ↦ hω (Or.inl (Or.inl h))
      have hr_le : Matrix.spectralNorm (Δr' n ω) ≤ Cr / √(n : ℝ) :=
        not_lt.mp fun h ↦ hω (Or.inl (Or.inr h))
      have hv_le : ‖WithLp.toLp 2 (Δv' n ω)‖ ≤ Cv / √(n : ℝ) := not_lt.mp fun h ↦ hω (Or.inr h)
      have hA_eq : A' n + ΔM' n ω = hatA' n ω := by dsimp [A', ΔM', hatA']; abel
      have hr_eq : r + Δr' n ω = hatr' n ω := by dsimp [Δr', hatr']; abel
      obtain ⟨_, hA_unit, hAinv_le, hhatA_unit, _, hrem_bd⟩ :=
        neumann_remainder_bound (Δr' n ω) (hatr' n ω) hM (hlam_nn n) (hlam_le n)
          (hM_le.trans hCM_s)
      change Matrix.spectralNorm (A' n)⁻¹ ≤ 2 / s at hAinv_le
      rw [hA_eq] at hhatA_unit hrem_bd
      have hhatr_le : Matrix.spectralNorm (hatr' n ω) ≤ Matrix.spectralNorm r + 1 := by
        rw [← hr_eq]
        exact (Matrix.spectralNorm_add_le r (Δr' n ω)).trans (add_le_add le_rfl (hr_le.trans hCr_1))
      have hrem_n : Matrix.spectralNorm (Rem' n ω) ≤ C1 / (n : ℝ) := by
        have h4s : 0 ≤ 4 * s⁻¹ ^ 2 := by positivity
        have h16s : 0 ≤ 16 * s⁻¹ ^ 3 :=
          mul_nonneg (by norm_num) (pow_nonneg (inv_nonneg.mpr hs_pos.le) 3)
        have h1 : 4 * s⁻¹ ^ 2 * Matrix.spectralNorm (ΔM' n ω) * Matrix.spectralNorm (Δr' n ω) ≤
            4 * s⁻¹ ^ 2 * CM * Cr / (n : ℝ) :=
          (mul_le_mul (mul_le_mul_of_nonneg_left hM_le h4s) hr_le (Matrix.spectralNorm_nonneg _)
            (by positivity)).trans_eq
            (by rw [mul_assoc (4 * s⁻¹ ^ 2), div_mul_div_comm, hsqn_sq]; ring)
        have h2 : 16 * s⁻¹ ^ 3 * Matrix.spectralNorm (ΔM' n ω) ^ 2 *
              Matrix.spectralNorm (hatr' n ω) ≤
            16 * s⁻¹ ^ 3 * CM ^ 2 * (Matrix.spectralNorm r + 1) / (n : ℝ) :=
          (mul_le_mul (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (Matrix.spectralNorm_nonneg _) hM_le 2) h16s) hhatr_le
            (Matrix.spectralNorm_nonneg _) (by positivity)).trans_eq
            (by rw [div_pow, pow_two √(n : ℝ), hsqn_sq]; ring)
        exact hrem_bd.trans ((add_le_add h1 h2).trans_eq (by dsimp only [C1]; ring))
      refine ⟨hrem_n.trans (div_le_div_of_nonneg_right
          (by dsimp [C]; linarith [le_max_left C1 (max C2 C3)]) hn_pos'.le), ?_, ?_⟩
      · have hvec := Matrix.norm_toEuclideanLin_le_spectralNorm (Rem' n ω)ᵀ (WithLp.toLp 2 v)
        rw [Matrix.spectralNorm_transpose] at hvec
        refine hvec.trans ((mul_le_mul_of_nonneg_right hrem_n (norm_nonneg _)).trans ?_)
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right
          (by dsimp [C, C2]; linarith [le_trans (le_max_left C2 C3) (le_max_right C1 (max C2 C3))])
          hn_pos'.le
      · have hid := neumann_remainder_identity hA_eq.symm hr_eq.symm hA_unit hhatA_unit
        have hΘ_norm : Matrix.spectralNorm ((A' n)⁻¹ * r) ≤ (2 / s) * Matrix.spectralNorm r :=
          (Matrix.spectralNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hAinv_le hr_nn)
        have hinner : Matrix.spectralNorm (Δr' n ω - ΔM' n ω * ((A' n)⁻¹ * r)) ≤
            Cr / √(n : ℝ) + CM / √(n : ℝ) * (2 / s * Matrix.spectralNorm r) := by
          rw [sub_eq_add_neg]
          refine (Matrix.spectralNorm_add_le _ _).trans (add_le_add hr_le ?_)
          rw [Matrix.spectralNorm_neg]
          exact (Matrix.spectralNorm_mul_le _ _).trans
            (mul_le_mul hM_le hΘ_norm (Matrix.spectralNorm_nonneg _) (by positivity))
        have hlin_norm : Matrix.spectralNorm ((A' n)⁻¹ * (Δr' n ω - ΔM' n ω * ((A' n)⁻¹ * r))) ≤
            ((2 / s) * (Cr + (2 / s) * Matrix.spectralNorm r * CM)) / √(n : ℝ) :=
          (Matrix.spectralNorm_mul_le _ _).trans
            ((mul_le_mul hAinv_le hinner (Matrix.spectralNorm_nonneg _)
              (by positivity)).trans_eq (by ring))
        have hdiff_norm : Matrix.spectralNorm (hatΘ' n ω - Θ' n) ≤
            ((2 / s) * (Cr + (2 / s) * Matrix.spectralNorm r * CM) + C1) / √(n : ℝ) := by
          change Matrix.spectralNorm ((hatA' n ω)⁻¹ * hatr' n ω - (A' n)⁻¹ * r) ≤ _
          rw [hid]
          exact ((Matrix.spectralNorm_add_le _ _).trans (add_le_add hlin_norm
            (hrem_n.trans (div_le_div_of_nonneg_left hC1 hsqn_pos (by nlinarith))))).trans_eq
            (by ring)
        have hvec := Matrix.norm_toEuclideanLin_le_spectralNorm
          (hatΘ' n ω - Θ' n)ᵀ (WithLp.toLp 2 (Δv' n ω))
        rw [Matrix.spectralNorm_transpose] at hvec
        refine hvec.trans ((mul_le_mul hdiff_norm hv_le (norm_nonneg _) (by positivity)).trans ?_)
        rw [div_mul_div_comm, hsqn_sq]
        exact div_le_div_of_nonneg_right
          (by dsimp [C, C3]; linarith [le_trans (le_max_right C2 C3) (le_max_right C1 (max C2 C3))])
          hn_pos'.le
    have hlt_eps : ∀ {T : Set Ω}, (∀ ω, ω ∉ BM ∪ Br ∪ Bv → ω ∉ T) → P.real T < ε := fun hT ↦
      (measureReal_mono fun ω hω ↦ by_contra fun hn ↦ hT ω hn hω).trans_lt hU_lt
    exact ⟨hlt_eps fun ω hnot hω ↦ not_le_of_gt (Set.mem_ofPred.mp hω) (hgood ω hnot).1,
      hlt_eps fun ω hnot hω ↦ not_le_of_gt (Set.mem_ofPred.mp hω) (hgood ω hnot).2.1,
      hlt_eps fun ω hnot hω ↦ not_le_of_gt (Set.mem_ofPred.mp hω) (hgood ω hnot).2.2⟩
  exact ⟨fun ε hε ↦ let ⟨C, hC, h⟩ := h_master ε hε; ⟨C, hC, h.mono fun _ p ↦ p.1⟩,
    fun ε hε ↦ let ⟨C, hC, h⟩ := h_master ε hε; ⟨C, hC, h.mono fun _ p ↦ p.2.1⟩,
    fun ε hε ↦ let ⟨C, hC, h⟩ := h_master ε hε; ⟨C, hC, h.mono fun _ p ↦ p.2.2⟩⟩

end NeumannRemainder

end Papers.arxiv_2610_14695
