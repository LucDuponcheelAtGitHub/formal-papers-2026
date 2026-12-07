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

public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Papers.arxiv_2605_09545.Certificates

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Minimum Singular Value and Least-Squares Projection Target (`arXiv:2605.09545`, Section 5.1)

Formalization of the active standardized singular-value identity and least-squares projection
target from Section 5.1 ("Finite-sample regression stability", lines 258–278) and Appendix
Figure A1 (lines 661–670) of Yue Wu, *Diagnostic Certificates of Data Quality and Regression
Identifiability for Koopman Identification* (`main.tex`,
`arXiv:2605.09545`):

1. **Minimum singular value and active identity** (Eq. (18), lines 273–278, Fig. A1):
   `minSingularValue` bridged to `Real.sqrt ((Aᵀ * A).lambdaMin)`, `activeStdMatrix`, and
   `regIsotropy`.
2. **Projection target and repaired decomposition** (Eqs. (16)–(17), lines 260–272):
   `projection_noisy_target_incompatibility`, `Fin 2 × Fin 1` counterexample
   `projection_noisy_target_counterexample`, `olsTarget`, `projResidual`, Pythagorean identity, and
   unique optimality.

## Main declarations

* `Papers.arxiv_2605_09545.minSingularValue`,
  `Papers.arxiv_2605_09545.minSingularValue_eq_singularValues`,
  `Papers.arxiv_2605_09545.minSingularValue_eq_sqrt_lambdaMin_gram`,
  `Papers.arxiv_2605_09545.lambdaMin_transpose_mul_activeStdMatrix`,
  `Papers.arxiv_2605_09545.minSingularValue_activeStdMatrix`,
  `Papers.arxiv_2605_09545.minSingularValue_activeStdMatrix_edmdc`,
  `Papers.arxiv_2605_09545.minSingularValue_activeStdMatrix_edmdc_pos`
* `Papers.arxiv_2605_09545.normalEq_of_isMin_edmdcObjective`,
  `Papers.arxiv_2605_09545.projection_noisy_target_incompatibility`,
  `Papers.arxiv_2605_09545.counterexampleDesign`,
  `Papers.arxiv_2605_09545.counterexampleNoise`,
  `Papers.arxiv_2605_09545.projection_noisy_target_counterexample`
* `Papers.arxiv_2605_09545.olsTarget`, `Papers.arxiv_2605_09545.projResidual`,
  `Papers.arxiv_2605_09545.transpose_mul_projResidual_eq_zero`,
  `Papers.arxiv_2605_09545.edmdcObjective_pythagorean`,
  `Papers.arxiv_2605_09545.olsTarget_isMin_edmdcObjective`,
  `Papers.arxiv_2605_09545.olsTarget_unique_min_edmdcObjective`,
  `Papers.arxiv_2605_09545.noisy_eq_phi_mul_olsTarget_add_projResidual_add_noise`,
  `Papers.arxiv_2605_09545.posDef_transpose_mul_of_pos_spectralIsotropy`

## Source correspondence

* `main.tex`, Section 5.1 (lines 258–278) and Appendix Figure A1 (lines 661–670).

## Formalization Notes

* **Statement discrepancy in Eqs. (16)–(17) (`arXiv:2605.09545`, lines 260–272)**:
  Section 5.1 defines $K_N^\star = \arg\min_K \|\bar{Y} - \bar{\Phi} K\|_F^2$ on the noisy
  matrix $\bar{Y}$ (Eq. (16)) while writing $\bar{Y} = \bar{\Phi} K_N^\star + R_N + E$ with
  $\bar{\Phi}^\top R_N = 0$ (Eq. (17)). First-order optimality forces
  $\bar{\Phi}^\top(R_N + E) = 0$, hence $\bar{\Phi}^\top E = 0$
  (`projection_noisy_target_incompatibility`), failing whenever noise has a nonzero component in
  $\mathrm{col}(\bar{\Phi})$ (`projection_noisy_target_counterexample`). The intended target is
  `olsTarget` $K_N^\star = (\bar{\Phi}^\top \bar{\Phi})^{-1} \bar{\Phi}^\top \bar{Y}_0$ with
  `projResidual` $R_N = \bar{Y}_0 - \bar{\Phi} K_N^\star$ and
  $\bar{Y} = \bar{Y}_0 + E = \bar{\Phi} K_N^\star + R_N + E$.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_09545

open Finset
open scoped Matrix MatrixOrder RealInnerProductSpace

/-! ### 1. Minimum Singular Value and Active Standardized Identity -/

section MinimumSingularValue

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- Minimum singular value of `A : Matrix m n ℝ`: `(Matrix.toEuclideanLin A).singularValues
(Fintype.card n - 1)` when `n` is nonempty, else `0`. -/
def minSingularValue (A : Matrix m n ℝ) : ℝ :=
  if 0 < Fintype.card n then (Matrix.toEuclideanLin A).singularValues (Fintype.card n - 1) else 0

/-- Definitional unfolding of `minSingularValue`. -/
lemma minSingularValue_def (A : Matrix m n ℝ) : minSingularValue A = if 0 < Fintype.card n then
    (Matrix.toEuclideanLin A).singularValues (Fintype.card n - 1) else 0 := by rfl

/-- On an empty column index type, `minSingularValue` is `0`. -/
@[simp, grind =] lemma minSingularValue_empty [IsEmpty n] (A : Matrix m n ℝ) :
    minSingularValue A = 0 := by
  rw [minSingularValue_def, Fintype.card_eq_zero, ite_eq_right_iff]; exact (lt_irrefl 0).elim

/-- On a nonempty column index type, `minSingularValue A` equals
`(Matrix.toEuclideanLin A).singularValues (Fintype.card n - 1)`. -/
theorem minSingularValue_eq_singularValues [Nonempty n] (A : Matrix m n ℝ) :
    minSingularValue A = (Matrix.toEuclideanLin A).singularValues (Fintype.card n - 1) := by
  rw [minSingularValue_def, ite_eq_left_iff]; intro h; exact (h Fintype.card_pos).elim

/-- `minSingularValue A` is nonnegative. -/
theorem minSingularValue_nonneg (A : Matrix m n ℝ) : 0 ≤ minSingularValue A := by
  rw [minSingularValue_def]; split_ifs
  · exact LinearMap.singularValues_nonneg _ _
  · exact le_rfl

/-- `minSingularValue A` equals `Real.sqrt (Aᵀ * A).lambdaMin`. -/
theorem minSingularValue_eq_sqrt_lambdaMin_gram (A : Matrix m n ℝ) :
    minSingularValue A = Real.sqrt (Aᵀ * A).lambdaMin := by
  by_cases hn : Nonempty n
  · have : Nonempty n := hn
    have hk : Fintype.card n - 1 < Fintype.card n := Nat.sub_lt Fintype.card_pos Nat.one_pos
    have hH : (Aᵀ * A).IsHermitian := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial A]
      exact Matrix.isHermitian_conjTranspose_mul_self A
    have heq : LinearMap.adjoint (Matrix.toEuclideanLin A) ∘ₗ Matrix.toEuclideanLin A =
        Matrix.toEuclideanLin (Aᵀ * A) := by
      classical
      rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        Matrix.conjTranspose_eq_transpose_of_trivial]
      exact (Matrix.toLpLin_mul_same 2 Aᵀ A).symm
    have hsq : minSingularValue A ^ 2 = hH.eigenvalues₀ ⟨Fintype.card n - 1, hk⟩ := by
      rw [minSingularValue_eq_singularValues A, LinearMap.sq_singularValues_of_lt _
        finrank_euclideanSpace hk, Matrix.IsHermitian.eigenvalues₀]
      exact congrFun (LinearMap.IsSymmetric.eigenvalues_congr heq _ _ finrank_euclideanSpace) _
    have hmin : hH.eigenvalues₀ ⟨Fintype.card n - 1, hk⟩ = (Aᵀ * A).lambdaMin := by
      let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
      refine le_antisymm ?_ (by rw [← hH.eigenvalues_apply_equivOfCardEq ⟨Fintype.card n - 1, hk⟩]
                                exact hH.lambdaMin_le_eigenvalues _)
      obtain ⟨i₀, hi₀⟩ := hH.exists_eigenvalues_eq_lambdaMin
      calc hH.eigenvalues₀ ⟨Fintype.card n - 1, hk⟩ ≤ hH.eigenvalues₀ (e.symm i₀) :=
            hH.eigenvalues₀_antitone (Nat.le_pred_of_lt (e.symm i₀).2)
        _ = hH.eigenvalues i₀ := by
            rw [← hH.eigenvalues_apply_equivOfCardEq (e.symm i₀), Equiv.apply_symm_apply]
        _ = (Aᵀ * A).lambdaMin := hi₀
    rw [← Real.sqrt_sq (minSingularValue_nonneg A), hsq, hmin]
  · have : IsEmpty n := not_nonempty_iff.mp hn; simp

end MinimumSingularValue

section ActiveSingularValue

/-- Scaling identity `((activeStdMatrix M θ)ᵀ * activeStdMatrix M θ).lambdaMin =
(N : ℝ) * spectralIsotropy M θ`. -/
theorem lambdaMin_transpose_mul_activeStdMatrix {N : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : Matrix (Fin N) κ ℝ) (θ : ℝ) :
    ((activeStdMatrix M θ)ᵀ * activeStdMatrix M θ).lambdaMin = (N : ℝ) * spectralIsotropy M θ := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hzero : (activeStdMatrix M θ)ᵀ * activeStdMatrix M θ = 0 := by
      ext i j; simp [Matrix.mul_apply]
    rw [hzero, Matrix.lambdaMin_zero, Nat.cast_zero, zero_mul]
  · have hEq : (activeStdMatrix M θ)ᵀ * activeStdMatrix M θ = (N : ℝ) • activeSampleCov M θ := by
      rw [activeSampleCov_def, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hN.ne'), one_smul]
    rw [hEq, (activeSampleCov_isSymm M θ).lambdaMin_smul (Nat.cast_nonneg N), spectralIsotropy_def]

/-- `minSingularValue (activeStdMatrix M θ) = Real.sqrt ((N : ℝ) * spectralIsotropy M θ)`. -/
theorem minSingularValue_activeStdMatrix {N : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : Matrix (Fin N) κ ℝ) (θ : ℝ) : minSingularValue (activeStdMatrix M θ) =
      Real.sqrt ((N : ℝ) * spectralIsotropy M θ) := by
  rw [minSingularValue_eq_sqrt_lambdaMin_gram, lambdaMin_transpose_mul_activeStdMatrix]

/-- Active standardized EDMDc minimum singular value identity
`minSingularValue (activeStdMatrix (edmdcDesignMatrix ψ X U) θ) =
  Real.sqrt ((N : ℝ) * regIsotropy ψ X U θ)`. -/
theorem minSingularValue_activeStdMatrix_edmdc {N nx dPsi nu : ℕ}
    (ψ : (Fin nx → ℝ) → (Fin dPsi → ℝ)) (X : Matrix (Fin N) (Fin nx) ℝ)
    (U : Matrix (Fin N) (Fin nu) ℝ) (θ : ℝ) : minSingularValue (activeStdMatrix
      (edmdcDesignMatrix ψ X U) θ) = Real.sqrt ((N : ℝ) * regIsotropy ψ X U θ) := by
  rw [regIsotropy_def]; exact minSingularValue_activeStdMatrix (edmdcDesignMatrix ψ X U) θ

/-- Positivity and identity for `minSingularValue` on active EDMDc coordinates when
`0 < N` and `0 < regIsotropy ψ X U θ`. -/
theorem minSingularValue_activeStdMatrix_edmdc_pos {N nx dPsi nu : ℕ} (hN : 0 < N)
    (ψ : (Fin nx → ℝ) → (Fin dPsi → ℝ)) (X : Matrix (Fin N) (Fin nx) ℝ)
    (U : Matrix (Fin N) (Fin nu) ℝ) {θ : ℝ} (hreg : 0 < regIsotropy ψ X U θ) :
    0 < minSingularValue (activeStdMatrix (edmdcDesignMatrix ψ X U) θ) ∧
      minSingularValue (activeStdMatrix (edmdcDesignMatrix ψ X U) θ) =
        Real.sqrt ((N : ℝ) * regIsotropy ψ X U θ) :=
  have hid := minSingularValue_activeStdMatrix_edmdc ψ X U θ
  ⟨hid ▸ Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr hN) hreg), hid⟩

end ActiveSingularValue

/-! ### 2. Projection Target, Incompatibility Counterexample, and Repaired Decomposition -/

section ProjectionTarget

open scoped Matrix.Norms.Frobenius

/-- First-order optimality (normal equations) for any global minimizer of `edmdcObjective`. -/
theorem normalEq_of_isMin_edmdcObjective {N : ℕ} {p q : Type*} [Fintype p] [Fintype q]
    {PhiBar : Matrix (Fin N) p ℝ} {Ybar : Matrix (Fin N) q ℝ} {Kstar : Matrix p q ℝ}
    (hmin : ∀ K, edmdcObjective PhiBar Ybar Kstar ≤ edmdcObjective PhiBar Ybar K) :
    PhiBarᵀ * (Ybar - PhiBar * Kstar) = 0 := by
  set R := Ybar - PhiBar * Kstar; set G := PhiBarᵀ * R; set D := PhiBar * G
  have htr : Rᵀ * PhiBar = Gᵀ := by
    dsimp only [G]; rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  have hinner : ⟪R, D⟫ = ‖G‖ ^ 2 := by
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial]
    dsimp only [D]; rw [← Matrix.mul_assoc Rᵀ PhiBar G, htr,
      ← Matrix.conjTranspose_eq_transpose_of_trivial G,
      ← Matrix.frobenius_inner_eq_trace_conjTranspose_mul, real_inner_self_eq_norm_sq]
  have hexp (t : ℝ) : ‖R - t • D‖ ^ 2 = ‖R‖ ^ 2 - 2 * t * ‖G‖ ^ 2 + t ^ 2 * ‖D‖ ^ 2 := by
    have hsmul : ⟪R, t • D⟫ = t * ⟪R, D⟫ := by
      simp only [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, Matrix.mul_smul,
        Matrix.trace_smul, smul_eq_mul]
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hsmul, hinner]; ring
  have hquad (t : ℝ) : 0 ≤ -2 * t * ‖G‖ ^ 2 + t ^ 2 * ‖D‖ ^ 2 := by
    have hle : ‖R‖ ^ 2 ≤ ‖R - t • D‖ ^ 2 := by
      simpa only [edmdcObjective_def, R, D, Matrix.mul_add, Matrix.mul_smul, ← sub_sub] using
        hmin (Kstar + t • G)
    rw [hexp] at hle; linarith
  have hG0 : ‖G‖ ^ 2 = 0 := by
    by_contra hne
    have hpos : 0 < ‖G‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne)
    have hbad := hquad (‖G‖ ^ 2 / (‖D‖ ^ 2 + 1))
    have hid : -2 * (‖G‖ ^ 2 / (‖D‖ ^ 2 + 1)) * ‖G‖ ^ 2 +
        (‖G‖ ^ 2 / (‖D‖ ^ 2 + 1)) ^ 2 * ‖D‖ ^ 2 =
        -(‖G‖ ^ 2) ^ 2 * (‖D‖ ^ 2 + 2) / (‖D‖ ^ 2 + 1) ^ 2 := by field_simp; ring
    have hneg : -(‖G‖ ^ 2) ^ 2 * (‖D‖ ^ 2 + 2) / (‖D‖ ^ 2 + 1) ^ 2 < 0 := div_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (neg_lt_zero.mpr (pow_pos hpos 2)) (by positivity)) (by positivity)
    linarith
  rwa [sq_eq_zero_iff, norm_eq_zero] at hG0

/-- Algebraic incompatibility: if `Kstar` minimizes `edmdcObjective PhiBar Ybar` and
`Ybar = PhiBar * Kstar + RN + E` with `PhiBarᵀ * RN = 0`, then `PhiBarᵀ * E = 0`. -/
theorem projection_noisy_target_incompatibility {N : ℕ} {p q : Type*} [Fintype p] [Fintype q]
    {PhiBar : Matrix (Fin N) p ℝ} {Ybar RN E : Matrix (Fin N) q ℝ} {Kstar : Matrix p q ℝ}
    (hmin : ∀ K, edmdcObjective PhiBar Ybar Kstar ≤ edmdcObjective PhiBar Ybar K)
    (hdecomp : Ybar = PhiBar * Kstar + RN + E) (hRN : PhiBarᵀ * RN = 0) : PhiBarᵀ * E = 0 := by
  have hnorm := normalEq_of_isMin_edmdcObjective hmin
  have hsub : Ybar - PhiBar * Kstar = RN + E := by rw [hdecomp]; abel
  rwa [hsub, Matrix.mul_add, hRN, zero_add] at hnorm

/-- `2 × 1` design matrix with entries `1` and `-1`. -/
def counterexampleDesign : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun k _ ↦ if k = 0 then 1 else -1

/-- Definitional unfolding of `counterexampleDesign`. -/
lemma counterexampleDesign_def :
    counterexampleDesign = Matrix.of fun (k : Fin 2) (_ : Fin 1) ↦ if k = 0 then 1 else -1 := by rfl

@[simp, grind =] lemma counterexampleDesign_apply (k : Fin 2) (j : Fin 1) :
    counterexampleDesign k j = if k = 0 then 1 else -1 := by rfl

/-- `2 × 1` noise matrix with entries `1` and `0`. -/
def counterexampleNoise : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun k _ ↦ if k = 0 then 1 else 0

/-- Definitional unfolding of `counterexampleNoise`. -/
lemma counterexampleNoise_def :
    counterexampleNoise = Matrix.of fun (k : Fin 2) (_ : Fin 1) ↦ if k = 0 then 1 else 0 := by rfl

@[simp, grind =] lemma counterexampleNoise_apply (k : Fin 2) (j : Fin 1) :
    counterexampleNoise k j = if k = 0 then 1 else 0 := by rfl

/-- Concrete `N = 2` counterexample on active standardized coordinates showing that when
`PhiBarᵀ * E ≠ 0`, no `(Kstar, RN)` can both minimize `edmdcObjective PhiBar Ybar` and satisfy
`Ybar = PhiBar * Kstar + RN + E` with `PhiBarᵀ * RN = 0`. -/
theorem projection_noisy_target_counterexample :
    let PhiBar := activeStdMatrix counterexampleDesign 0; let Ybar := counterexampleNoise
    spectralIsotropy counterexampleDesign 0 = 1 ∧ PhiBarᵀ * counterexampleNoise ≠ 0 ∧
      ¬ ∃ (Kstar : Matrix {j : Fin 1 // j ∈ activeCols counterexampleDesign 0} (Fin 1) ℝ)
          (RN : Matrix (Fin 2) (Fin 1) ℝ),
        (∀ K, edmdcObjective PhiBar Ybar Kstar ≤ edmdcObjective PhiBar Ybar K) ∧
          Ybar = PhiBar * Kstar + RN + counterexampleNoise ∧ PhiBarᵀ * RN = 0 := by
  intro PhiBar Ybar
  have hmean : colMean counterexampleDesign 0 = 0 := by
    rw [colMean_apply, Fin.sum_univ_two]; norm_num [counterexampleDesign_apply]
  have hvar : colVariance counterexampleDesign 0 = 1 := by
    rw [colVariance_apply, Fin.sum_univ_two]
    simp only [colCentered_apply, hmean, counterexampleDesign_apply]; norm_num
  have hmem0 : (0 : Fin 1) ∈ activeCols counterexampleDesign 0 :=
    (mem_activeCols_iff _ _ _).mpr (by rw [hvar]; norm_num)
  have hcov : activeSampleCov counterexampleDesign 0 = 1 := by
    ext ⟨i, _⟩ ⟨j, _⟩; fin_cases i; fin_cases j; rw [Matrix.one_apply_eq]
    exact activeSampleCov_diag_eq_one counterexampleDesign le_rfl ⟨0, hmem0⟩
  have hne : Nonempty {j : Fin 1 // j ∈ activeCols counterexampleDesign 0} := ⟨⟨0, hmem0⟩⟩
  have hiso : spectralIsotropy counterexampleDesign 0 = 1 := by
    rw [spectralIsotropy_def, hcov, Matrix.lambdaMin_one]
  have hprod : (PhiBarᵀ * counterexampleNoise) ⟨0, hmem0⟩ 0 = 1 := by
    simp only [PhiBar, Matrix.mul_apply, Matrix.transpose_apply, activeStdMatrix_apply,
      colCentered_apply, hmean, hvar, Fin.sum_univ_two, counterexampleDesign_apply,
      counterexampleNoise_apply]; norm_num
  have hne0 : PhiBarᵀ * counterexampleNoise ≠ 0 := fun h ↦ by
    have h0 := congrFun (congrFun h ⟨0, hmem0⟩) 0
    rw [hprod, Matrix.zero_apply] at h0; norm_num at h0
  exact ⟨hiso, hne0, fun ⟨Kstar, RN, hmin, hdec, hRN⟩ ↦
    hne0 (projection_noisy_target_incompatibility hmin hdec hRN)⟩

section RepairedProjection

variable {N : ℕ} {p q : Type*} [Fintype p] [DecidableEq p]

/-- Repaired noiseless OLS projection target `(PhiBarᵀ * PhiBar)⁻¹ * PhiBarᵀ * Y0`. -/
def olsTarget (PhiBar : Matrix (Fin N) p ℝ) (Y0 : Matrix (Fin N) q ℝ) : Matrix p q ℝ :=
  (PhiBarᵀ * PhiBar)⁻¹ * PhiBarᵀ * Y0

/-- Definitional unfolding of `olsTarget`. -/
lemma olsTarget_def (PhiBar : Matrix (Fin N) p ℝ) (Y0 : Matrix (Fin N) q ℝ) :
    olsTarget PhiBar Y0 = (PhiBarᵀ * PhiBar)⁻¹ * PhiBarᵀ * Y0 := by rfl

/-- Orthogonal projection residual `Y0 - PhiBar * olsTarget PhiBar Y0`. -/
def projResidual (PhiBar : Matrix (Fin N) p ℝ) (Y0 : Matrix (Fin N) q ℝ) : Matrix (Fin N) q ℝ :=
  Y0 - PhiBar * olsTarget PhiBar Y0

/-- Definitional unfolding of `projResidual`. -/
lemma projResidual_def (PhiBar : Matrix (Fin N) p ℝ) (Y0 : Matrix (Fin N) q ℝ) :
    projResidual PhiBar Y0 = Y0 - PhiBar * olsTarget PhiBar Y0 := by rfl

/-- When `(PhiBarᵀ * PhiBar).PosDef`, `PhiBarᵀ * projResidual PhiBar Y0 = 0`. -/
theorem transpose_mul_projResidual_eq_zero {PhiBar : Matrix (Fin N) p ℝ}
    (hG : (PhiBarᵀ * PhiBar).PosDef) (Y0 : Matrix (Fin N) q ℝ) :
    PhiBarᵀ * projResidual PhiBar Y0 = 0 := by
  rw [projResidual_def, olsTarget_def, Matrix.mul_sub]
  calc PhiBarᵀ * Y0 - PhiBarᵀ * (PhiBar * ((PhiBarᵀ * PhiBar)⁻¹ * PhiBarᵀ * Y0))
      = PhiBarᵀ * Y0 - ((PhiBarᵀ * PhiBar) * (PhiBarᵀ * PhiBar)⁻¹) * (PhiBarᵀ * Y0) := by
          simp only [Matrix.mul_assoc]
    _ = 0 := by rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hG.det_pos.ne'),
          Matrix.one_mul, sub_self]

/-- Pythagorean decomposition for `edmdcObjective PhiBar Y0` when `(PhiBarᵀ * PhiBar).PosDef`. -/
theorem edmdcObjective_pythagorean [Fintype q] {PhiBar : Matrix (Fin N) p ℝ}
    (hG : (PhiBarᵀ * PhiBar).PosDef) (Y0 : Matrix (Fin N) q ℝ) (K : Matrix p q ℝ) :
    edmdcObjective PhiBar Y0 K = edmdcObjective PhiBar Y0 (olsTarget PhiBar Y0) +
      ‖PhiBar * (K - olsTarget PhiBar Y0)‖ ^ 2 := by
  have hsplit : Y0 - PhiBar * K = projResidual PhiBar Y0 - PhiBar * (K - olsTarget PhiBar Y0) := by
    rw [projResidual_def, Matrix.mul_sub]; abel
  have htr : (projResidual PhiBar Y0)ᵀ * PhiBar = 0 := by
    simpa [Matrix.transpose_mul] using
      congrArg Matrix.transpose (transpose_mul_projResidual_eq_zero hG Y0)
  have horth : ⟪projResidual PhiBar Y0, PhiBar * (K - olsTarget PhiBar Y0)⟫ = 0 := by
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.mul_assoc, htr, Matrix.zero_mul,
      Matrix.trace_zero]
  rw [edmdcObjective_def, edmdcObjective_def, ← projResidual_def, hsplit, norm_sub_sq_real,
    horth, mul_zero, sub_zero]

/-- `olsTarget PhiBar Y0` minimizes `edmdcObjective PhiBar Y0` when `(PhiBarᵀ * PhiBar).PosDef`. -/
theorem olsTarget_isMin_edmdcObjective [Fintype q] {PhiBar : Matrix (Fin N) p ℝ}
    (hG : (PhiBarᵀ * PhiBar).PosDef) (Y0 : Matrix (Fin N) q ℝ) (K : Matrix p q ℝ) :
    edmdcObjective PhiBar Y0 (olsTarget PhiBar Y0) ≤ edmdcObjective PhiBar Y0 K := by
  rw [edmdcObjective_pythagorean hG Y0 K]; linarith [sq_nonneg ‖PhiBar * (K - olsTarget PhiBar Y0)‖]

/-- Uniqueness of `olsTarget PhiBar Y0` as the global minimizer of `edmdcObjective PhiBar Y0`. -/
theorem olsTarget_unique_min_edmdcObjective [Fintype q] {PhiBar : Matrix (Fin N) p ℝ}
    (hG : (PhiBarᵀ * PhiBar).PosDef) (Y0 : Matrix (Fin N) q ℝ) {K : Matrix p q ℝ}
    (hmin : edmdcObjective PhiBar Y0 K ≤ edmdcObjective PhiBar Y0 (olsTarget PhiBar Y0)) :
    K = olsTarget PhiBar Y0 := by
  rw [edmdcObjective_pythagorean hG Y0 K] at hmin
  have hnorm0 : ‖PhiBar * (K - olsTarget PhiBar Y0)‖ ^ 2 = 0 :=
    le_antisymm (by linarith) (sq_nonneg _)
  rw [sq_eq_zero_iff, norm_eq_zero] at hnorm0
  have h := congrArg ((PhiBarᵀ * PhiBar)⁻¹ * ·)
    (show (PhiBarᵀ * PhiBar) * (K - olsTarget PhiBar Y0) = 0 by
      rw [Matrix.mul_assoc, hnorm0, Matrix.mul_zero])
  rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hG.det_pos.ne'),
    Matrix.one_mul, Matrix.mul_zero] at h
  exact sub_eq_zero.mp h

/-- Repaired observation decomposition:
`Y0 + E = PhiBar * olsTarget PhiBar Y0 + projResidual PhiBar Y0 + E`. -/
theorem noisy_eq_phi_mul_olsTarget_add_projResidual_add_noise (PhiBar : Matrix (Fin N) p ℝ)
    (Y0 E : Matrix (Fin N) q ℝ) :
    Y0 + E = PhiBar * olsTarget PhiBar Y0 + projResidual PhiBar Y0 + E := by
  rw [projResidual_def, add_sub_cancel]

end RepairedProjection

/-- When `0 < N`, active columns are nonempty, and `0 < spectralIsotropy M θ`, the active Gram
matrix `(activeStdMatrix M θ)ᵀ * activeStdMatrix M θ` is positive definite. -/
theorem posDef_transpose_mul_of_pos_spectralIsotropy {N : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (hN : 0 < N) (M : Matrix (Fin N) κ ℝ) {θ : ℝ} (hne : (activeCols M θ).Nonempty)
    (hiso : 0 < spectralIsotropy M θ) : ((activeStdMatrix M θ)ᵀ * activeStdMatrix M θ).PosDef := by
  have hcov : (activeSampleCov M θ).PosDef := (spectralIsotropy_pos_iff_posDef M θ hne).mp hiso
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hEq : (activeStdMatrix M θ)ᵀ * activeStdMatrix M θ = (N : ℝ) • activeSampleCov M θ := by
    rw [activeSampleCov_def, smul_smul, mul_inv_cancel₀ hNpos.ne', one_smul]
  exact hEq ▸ hcov.smul hNpos

end ProjectionTarget

end Papers.arxiv_2605_09545
