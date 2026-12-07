module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Wu, "Diagnostic Certificates of Data
   Quality and Regression Identifiability for Koopman Identification", arXiv:2605.09545,
   https://arxiv.org/abs/2605.09545. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_09545.Certificates

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Layer-Separation Counterexample for Koopman Diagnostic Certificates

This module formalizes the layer-separation counterexample from Section 5.4 ("Counterexample for
layer separation", lines 382–393, Equations (32)–(33)) of `main.tex`
(`arXiv:2605.09545`) under standard Lean axioms.

On the four-point cross state sample `crossStateMatrix` in $\mathbb{R}^2$ and the five-element
quadratic dictionary `quadDict2D`, the centered state covariance equals $\frac{1}{2} I_2$ and
`stateIsotropy` equals `1`, whereas the mixed-monomial column $x_1 x_2$ vanishes identically and
the affine identity $x_1^2 + x_2^2 = 1$ forces both unscreened and active-screened lifted and
EDMDc regression spectra to vanish for every control matrix `U`.

## Main declarations

* `Papers.arxiv_2605_09545.crossStateMatrix`, `Papers.arxiv_2605_09545.crossStateMatrix_def`,
  `Papers.arxiv_2605_09545.crossStateMatrix_apply`
* `Papers.arxiv_2605_09545.quadDict2D`, `Papers.arxiv_2605_09545.quadDict2D_def`,
  `Papers.arxiv_2605_09545.quadDict2D_apply`
* `Papers.arxiv_2605_09545.crossStateMatrix_centeredSampleCov`,
  `Papers.arxiv_2605_09545.crossStateMatrix_centeredSampleCov_posDef`,
  `Papers.arxiv_2605_09545.crossStateMatrix_stateIsotropy`
* `Papers.arxiv_2605_09545.crossStateMatrix_lifted_col3_eq_zero`,
  `Papers.arxiv_2605_09545.crossStateMatrix_lifted_gram_det`,
  `Papers.arxiv_2605_09545.crossStateMatrix_lifted_gram_lambdaMin`,
  `Papers.arxiv_2605_09545.crossStateMatrix_lifted_centeredSampleCov_det`,
  `Papers.arxiv_2605_09545.crossStateMatrix_lifted_centeredSampleCov_lambdaMin`,
  `Papers.arxiv_2605_09545.crossStateMatrix_liftIsotropy`,
  `Papers.arxiv_2605_09545.crossStateMatrix_liftIsotropy_not_posDef`
* `Papers.arxiv_2605_09545.crossStateMatrix_edmdc_gram_det`,
  `Papers.arxiv_2605_09545.crossStateMatrix_edmdc_gram_lambdaMin`,
  `Papers.arxiv_2605_09545.crossStateMatrix_edmdc_centeredSampleCov_lambdaMin`,
  `Papers.arxiv_2605_09545.crossStateMatrix_regIsotropy`,
  `Papers.arxiv_2605_09545.layer_separation_counterexample`

## Source correspondence

* `main.tex`, Section 5.4 (lines 382–393): Equations (32)–(33).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_09545

open Finset Matrix
open scoped MatrixOrder

section LayerSeparationCounterexample

/-- Four-point two-dimensional cross sample set `{(1, 0), (-1, 0), (0, 1), (0, -1)}`. -/
def crossStateMatrix : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of fun k j ↦ match k, j with
    | 0, 0 => 1 | 0, 1 => 0 | 1, 0 => -1 | 1, 1 => 0
    | 2, 0 => 0 | 2, 1 => 1 | 3, 0 => 0 | 3, 1 => -1

/-- Definitional unfolding of `crossStateMatrix`. -/
lemma crossStateMatrix_def : crossStateMatrix = Matrix.of fun k j ↦ match k, j with
    | 0, 0 => 1 | 0, 1 => 0 | 1, 0 => -1 | 1, 1 => 0
    | 2, 0 => 0 | 2, 1 => 1 | 3, 0 => 0 | 3, 1 => -1 := by rfl

/-- Entrywise evaluation of `crossStateMatrix`. -/
@[simp, grind =]
lemma crossStateMatrix_apply (k : Fin 4) (j : Fin 2) : crossStateMatrix k j = match k, j with
    | 0, 0 => 1 | 0, 1 => 0 | 1, 0 => -1 | 1, 1 => 0
    | 2, 0 => 0 | 2, 1 => 1 | 3, 0 => 0 | 3, 1 => -1 := by rfl

/-- Five-element two-dimensional quadratic dictionary `ψ(x) = [x₀, x₁, x₀², x₀ x₁, x₁²]`. -/
def quadDict2D (x : Fin 2 → ℝ) (j : Fin 5) : ℝ :=
  match j with | 0 => x 0 | 1 => x 1 | 2 => x 0 ^ 2 | 3 => x 0 * x 1 | 4 => x 1 ^ 2

/-- Definitional unfolding of `quadDict2D`. -/
lemma quadDict2D_def : quadDict2D = fun x j ↦
    match j with | 0 => x 0 | 1 => x 1 | 2 => x 0 ^ 2 | 3 => x 0 * x 1 | 4 => x 1 ^ 2 := by rfl

/-- Coordinatewise evaluation of `quadDict2D`. -/
@[simp, grind =]
lemma quadDict2D_apply (x : Fin 2 → ℝ) (j : Fin 5) : quadDict2D x j = match j with
    | 0 => x 0 | 1 => x 1 | 2 => x 0 ^ 2 | 3 => x 0 * x 1 | 4 => x 1 ^ 2 := by rfl

private lemma crossStateMatrix_colMean (j : Fin 2) : colMean crossStateMatrix j = 0 := by
  fin_cases j <;> (simp only [colMean_apply, Fin.sum_univ_four, crossStateMatrix_apply]; norm_num)

private lemma crossStateMatrix_colVariance (j : Fin 2) :
    colVariance crossStateMatrix j = 1 / 2 := by
  rw [colVariance_apply, Fin.sum_univ_four]
  simp_rw [colCentered_apply, crossStateMatrix_colMean, crossStateMatrix_apply]
  fin_cases j <;> norm_num

/-- `centeredSampleCov crossStateMatrix = (1 / 2 : ℝ) • 1` ($\Sigma_x = \frac12 I_2$). -/
theorem crossStateMatrix_centeredSampleCov :
    centeredSampleCov crossStateMatrix = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j; rw [centeredSampleCov_apply, Fin.sum_univ_four]
  simp_rw [colCentered_apply, crossStateMatrix_colMean, crossStateMatrix_apply]
  fin_cases i <;> fin_cases j <;> simp <;> norm_num

/-- `centeredSampleCov crossStateMatrix` is positive definite. -/
theorem crossStateMatrix_centeredSampleCov_posDef :
    (centeredSampleCov crossStateMatrix).PosDef := by
  rw [crossStateMatrix_centeredSampleCov]; exact Matrix.PosDef.one.smul (by norm_num)

/-- `stateIsotropy crossStateMatrix 0 = 1`. -/
theorem crossStateMatrix_stateIsotropy : stateIsotropy crossStateMatrix 0 = 1 := by
  have hcov : activeSampleCov crossStateMatrix 0 = 1 := by
    ext i j; rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
    fin_cases i <;> fin_cases j
    · rw [Matrix.one_apply_eq]
      exact activeSampleCov_diag_eq_one crossStateMatrix (le_refl 0) ⟨_, hi⟩
    · rw [Matrix.one_apply_ne (by simp)]
      simp [activeSampleCov_apply, activeStdMatrix_apply, colCentered_apply, Fin.sum_univ_four]
    · rw [Matrix.one_apply_ne (by simp)]
      simp [activeSampleCov_apply, activeStdMatrix_apply, colCentered_apply, Fin.sum_univ_four]
    · rw [Matrix.one_apply_eq]
      exact activeSampleCov_diag_eq_one crossStateMatrix (le_refl 0) ⟨_, hi⟩
  have : Nonempty {j : Fin 2 // j ∈ activeCols crossStateMatrix 0} :=
    ⟨⟨0, (mem_activeCols_iff _ _ _).mpr (by rw [crossStateMatrix_colVariance]; norm_num)⟩⟩
  rw [stateIsotropy_def, spectralIsotropy_def, hcov, Matrix.lambdaMin_one]

/-- Every entry of the `x₁ x₂` column (`3`) in `liftedDesignMatrix quadDict2D crossStateMatrix`
vanishes. -/
theorem crossStateMatrix_lifted_col3_eq_zero (k : Fin 4) :
    liftedDesignMatrix quadDict2D crossStateMatrix k 3 = 0 := by
  rw [liftedDesignMatrix_apply, quadDict2D_apply]
  fin_cases k <;> simp [crossStateMatrix_apply]

private lemma crossStateMatrix_lifted_colMean (j : Fin 5) :
    colMean (liftedDesignMatrix quadDict2D crossStateMatrix) j =
      if j = 2 ∨ j = 4 then 1 / 2 else 0 := by
  fin_cases j <;>
    simp [colMean_apply, Fin.sum_univ_four, liftedDesignMatrix_apply, quadDict2D_apply,
      crossStateMatrix_apply] <;> norm_num

private lemma crossStateMatrix_lifted_colVariance (j : Fin 5) :
    colVariance (liftedDesignMatrix quadDict2D crossStateMatrix) j =
      match j with | 0 => 1 / 2 | 1 => 1 / 2 | 2 => 1 / 4 | 3 => 0 | 4 => 1 / 4 := by
  rw [colVariance_apply, Fin.sum_univ_four]
  simp_rw [colCentered_apply, crossStateMatrix_lifted_colMean, liftedDesignMatrix_apply]
  fin_cases j <;> simp [quadDict2D_apply, crossStateMatrix_apply] <;> norm_num

private lemma psd_det_and_lambdaMin_eq_zero_of_mulVec {κ : Type*} [Fintype κ] [DecidableEq κ]
    {G : Matrix κ κ ℝ} (hG : G.PosSemidef) {v : κ → ℝ} (hv : v ≠ 0) (hGv : G *ᵥ v = 0) :
    G.det = 0 ∧ G.lambdaMin = 0 := by
  have hdet : G.det = 0 := by
    by_contra hne
    have hinj : Function.Injective G.mulVec := Matrix.mulVec_injective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det G).mpr (isUnit_iff_ne_zero.mpr hne))
    exact hv (hinj (hGv.trans (Matrix.mulVec_zero G).symm))
  refine ⟨hdet, le_antisymm ?_ hG.lambdaMin_nonneg⟩
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
  have : Nonempty κ := ⟨i₀⟩
  have hq := (Matrix.le_iff.mp
    ((hG.isHermitian.le_lambdaMin_iff_smul_one_le _).mp le_rfl)).re_dotProduct_nonneg v
  simp only [RCLike.re_to_real, star_trivial, sub_mulVec, smul_mulVec, one_mulVec, hGv, zero_sub,
    dotProduct_neg, dotProduct_smul, smul_eq_mul, neg_nonneg] at hq
  have hvv : 0 < v ⬝ᵥ v := lt_of_lt_of_le (mul_self_pos.mpr hi₀)
    (Finset.single_le_sum (fun i _ ↦ mul_self_nonneg (v i)) (Finset.mem_univ i₀))
  nlinarith

private lemma gram_psd {N : ℕ} {κ : Type*} (M : Matrix (Fin N) κ ℝ) :
    (Mᵀ * M).PosSemidef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self M

private lemma gram_mulVec_single_zero {N : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : Matrix (Fin N) κ ℝ) {j₀ : κ} (hcol : ∀ k : Fin N, M k j₀ = 0) :
    (Mᵀ * M) *ᵥ Pi.single j₀ (1 : ℝ) = 0 := by
  ext i; simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Pi.single_apply, hcol]

private lemma single_one_ne_zero {κ : Type*} [DecidableEq κ] (j₀ : κ) :
    (Pi.single j₀ (1 : ℝ) : κ → ℝ) ≠ 0 := by
  intro h; have h1 := congrFun h j₀; simp at h1

/-- Unscreened lifted Gram determinant vanishes on `crossStateMatrix` with `quadDict2D`. -/
theorem crossStateMatrix_lifted_gram_det :
    ((liftedDesignMatrix quadDict2D crossStateMatrix)ᵀ *
      liftedDesignMatrix quadDict2D crossStateMatrix).det = 0 :=
  (psd_det_and_lambdaMin_eq_zero_of_mulVec (gram_psd _) (single_one_ne_zero (3 : Fin 5))
    (gram_mulVec_single_zero _ crossStateMatrix_lifted_col3_eq_zero)).1

/-- Unscreened lifted Gram smallest eigenvalue vanishes on `crossStateMatrix` with `quadDict2D`. -/
theorem crossStateMatrix_lifted_gram_lambdaMin :
    ((liftedDesignMatrix quadDict2D crossStateMatrix)ᵀ *
      liftedDesignMatrix quadDict2D crossStateMatrix).lambdaMin = 0 :=
  (psd_det_and_lambdaMin_eq_zero_of_mulVec (gram_psd _) (single_one_ne_zero (3 : Fin 5))
    (gram_mulVec_single_zero _ crossStateMatrix_lifted_col3_eq_zero)).2

/-- Centered lifted covariance determinant vanishes on `crossStateMatrix` with `quadDict2D`. -/
theorem crossStateMatrix_lifted_centeredSampleCov_det :
    (centeredSampleCov (liftedDesignMatrix quadDict2D crossStateMatrix)).det = 0 :=
  (psd_det_and_lambdaMin_eq_zero_of_mulVec (centeredSampleCov_posSemidef _)
    (single_one_ne_zero (3 : Fin 5)) (by
      ext i
      have hm : colMean (liftedDesignMatrix quadDict2D crossStateMatrix) 3 = 0 := by
        simp only [colMean_apply, crossStateMatrix_lifted_col3_eq_zero, Finset.sum_const_zero,
          mul_zero]
      simp only [Matrix.mulVec, dotProduct, centeredSampleCov_apply, colCentered_apply,
        Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, crossStateMatrix_lifted_col3_eq_zero, hm, sub_self, Finset.sum_const_zero,
        Pi.zero_apply])).1

/-- Centered lifted covariance smallest eigenvalue vanishes on `crossStateMatrix` with `quadDict2D`.
-/
theorem crossStateMatrix_lifted_centeredSampleCov_lambdaMin :
    (centeredSampleCov (liftedDesignMatrix quadDict2D crossStateMatrix)).lambdaMin = 0 :=
  lambdaMin_centeredSampleCov_eq_zero_of_colVariance_eq_zero (by norm_num) _ (j₀ := 3)
    (by rw [crossStateMatrix_lifted_colVariance])

/-- Even after active-column screening (`θ = 0`), `liftIsotropy` vanishes because `x₀² + x₁² = 1`.
-/
theorem crossStateMatrix_liftIsotropy : liftIsotropy quadDict2D crossStateMatrix 0 = 0 := by
  let Ψ := liftedDesignMatrix quadDict2D crossStateMatrix
  have hj2 : (2 : Fin 5) ∈ activeCols Ψ 0 :=
    (mem_activeCols_iff Ψ 0 2).mpr (by rw [crossStateMatrix_lifted_colVariance]; norm_num)
  have hj4 : (4 : Fin 5) ∈ activeCols Ψ 0 :=
    (mem_activeCols_iff Ψ 0 4).mpr (by rw [crossStateMatrix_lifted_colVariance]; norm_num)
  let j2 : {j : Fin 5 // j ∈ activeCols Ψ 0} := ⟨2, hj2⟩
  let j4 : {j : Fin 5 // j ∈ activeCols Ψ 0} := ⟨4, hj4⟩
  let v : {j : Fin 5 // j ∈ activeCols Ψ 0} → ℝ := Pi.single j2 1 + Pi.single j4 1
  have hv_ne : v ≠ 0 := fun h0 ↦ by
    have hne : j2 ≠ j4 := fun h ↦ by have := congrArg Subtype.val h; simp [j2, j4] at this
    have h2 := congrFun h0 j2; simp [v, hne] at h2
  have hsum_zero : ∀ k : Fin 4, activeStdMatrix Ψ 0 k j2 + activeStdMatrix Ψ 0 k j4 = 0 := by
    intro k; simp only [activeStdMatrix_apply, colCentered_apply, j2, j4, Ψ,
      crossStateMatrix_lifted_colMean, crossStateMatrix_lifted_colVariance]
    fin_cases k <;>
      (simp [liftedDesignMatrix_apply, quadDict2D_apply, crossStateMatrix_apply]; norm_num)
  have hmulStd : activeStdMatrix Ψ 0 *ᵥ v = 0 := by
    ext k; simp only [Matrix.mulVec, dotProduct, v, Pi.add_apply, Pi.single_apply, mul_add,
      Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, hsum_zero, Pi.zero_apply]
  have hmulCov : activeSampleCov Ψ 0 *ᵥ v = 0 := by
    rw [activeSampleCov_def, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hmulStd,
      Matrix.mulVec_zero, smul_zero]
  rw [liftIsotropy_def, spectralIsotropy_def]
  exact (psd_det_and_lambdaMin_eq_zero_of_mulVec (activeSampleCov_posSemidef Ψ 0) hv_ne hmulCov).2

/-- Active standardized lifted covariance is not positive definite on `crossStateMatrix`. -/
theorem crossStateMatrix_liftIsotropy_not_posDef :
    ¬ (activeSampleCov (liftedDesignMatrix quadDict2D crossStateMatrix) 0).PosDef := by
  let Ψ := liftedDesignMatrix quadDict2D crossStateMatrix
  have hne : (activeCols Ψ 0).Nonempty := ⟨0, (mem_activeCols_iff Ψ 0 0).mpr (by
    rw [crossStateMatrix_lifted_colVariance]; norm_num)⟩
  intro hpd; have hpos := (spectralIsotropy_pos_iff_posDef Ψ 0 hne).mpr hpd
  rw [← liftIsotropy_def] at hpos; linarith [crossStateMatrix_liftIsotropy]

private lemma edmdc_col3_zero {nu : ℕ} (U : Matrix (Fin 4) (Fin nu) ℝ) (k : Fin 4) :
    edmdcDesignMatrix quadDict2D crossStateMatrix U k (Sum.inl 3) = 0 := by
  rw [edmdcDesignMatrix_apply_inl]
  simpa only [liftedDesignMatrix_apply] using crossStateMatrix_lifted_col3_eq_zero k

/-- Unscreened full regression Gram determinant vanishes for every control matrix `U`. -/
theorem crossStateMatrix_edmdc_gram_det {nu : ℕ} (U : Matrix (Fin 4) (Fin nu) ℝ) :
    ((edmdcDesignMatrix quadDict2D crossStateMatrix U)ᵀ *
      edmdcDesignMatrix quadDict2D crossStateMatrix U).det = 0 :=
  (psd_det_and_lambdaMin_eq_zero_of_mulVec (gram_psd _)
    (single_one_ne_zero (Sum.inl 3 : Fin 5 ⊕ Fin nu))
    (gram_mulVec_single_zero _ (edmdc_col3_zero U))).1

/-- Unscreened full regression Gram smallest eigenvalue vanishes for every control matrix `U`. -/
theorem crossStateMatrix_edmdc_gram_lambdaMin {nu : ℕ} (U : Matrix (Fin 4) (Fin nu) ℝ) :
    ((edmdcDesignMatrix quadDict2D crossStateMatrix U)ᵀ *
      edmdcDesignMatrix quadDict2D crossStateMatrix U).lambdaMin = 0 :=
  (psd_det_and_lambdaMin_eq_zero_of_mulVec (gram_psd _)
    (single_one_ne_zero (Sum.inl 3 : Fin 5 ⊕ Fin nu))
    (gram_mulVec_single_zero _ (edmdc_col3_zero U))).2

/-- Centered full regression covariance smallest eigenvalue vanishes for every `U`. -/
theorem crossStateMatrix_edmdc_centeredSampleCov_lambdaMin {nu : ℕ}
    (U : Matrix (Fin 4) (Fin nu) ℝ) :
    (centeredSampleCov (edmdcDesignMatrix quadDict2D crossStateMatrix U)).lambdaMin = 0 :=
  lambdaMin_centeredSampleCov_eq_zero_of_const_col (by norm_num) _ (j₀ := Sum.inl 3) fun k₁ k₂ ↦
    (edmdc_col3_zero U k₁).trans (edmdc_col3_zero U k₂).symm

/-- Active-screened `regIsotropy` vanishes for every control matrix `U`. -/
theorem crossStateMatrix_regIsotropy {nu : ℕ} (U : Matrix (Fin 4) (Fin nu) ℝ) :
    regIsotropy quadDict2D crossStateMatrix U 0 = 0 := by
  have hne : (activeCols (liftedDesignMatrix quadDict2D crossStateMatrix) 0).Nonempty :=
    ⟨0, (mem_activeCols_iff _ 0 0).mpr (by rw [crossStateMatrix_lifted_colVariance]; norm_num)⟩
  refine le_antisymm ?_ (by rw [regIsotropy_def]; exact spectralIsotropy_nonneg _ _)
  calc regIsotropy quadDict2D crossStateMatrix U 0
      ≤ liftIsotropy quadDict2D crossStateMatrix 0 := regIsotropy_le_liftIsotropy _ _ U 0 hne
    _ = 0 := crossStateMatrix_liftIsotropy

/-- Bundled layer-separation counterexample: favorable state geometry alongside singular unscreened
and screened lifted and regression spectra for every control matrix `U`. -/
theorem layer_separation_counterexample :
    centeredSampleCov crossStateMatrix = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      stateIsotropy crossStateMatrix 0 = 1 ∧
      (∀ k : Fin 4, liftedDesignMatrix quadDict2D crossStateMatrix k 3 = 0) ∧
      ((liftedDesignMatrix quadDict2D crossStateMatrix)ᵀ *
        liftedDesignMatrix quadDict2D crossStateMatrix).det = 0 ∧
      liftIsotropy quadDict2D crossStateMatrix 0 = 0 ∧
      ∀ {nu : ℕ} (U : Matrix (Fin 4) (Fin nu) ℝ),
        ((edmdcDesignMatrix quadDict2D crossStateMatrix U)ᵀ *
          edmdcDesignMatrix quadDict2D crossStateMatrix U).det = 0 ∧
        regIsotropy quadDict2D crossStateMatrix U 0 = 0 :=
  ⟨crossStateMatrix_centeredSampleCov, crossStateMatrix_stateIsotropy,
    crossStateMatrix_lifted_col3_eq_zero, crossStateMatrix_lifted_gram_det,
    crossStateMatrix_liftIsotropy, fun U ↦
      ⟨crossStateMatrix_edmdc_gram_det U, crossStateMatrix_regIsotropy U⟩⟩

end LayerSeparationCounterexample

end Papers.arxiv_2605_09545
