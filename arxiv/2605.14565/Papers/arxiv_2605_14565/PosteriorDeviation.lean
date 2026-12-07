module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. T. Korley, "A Bayesian Longitudinal
   Spatial Normative Model for Individualized Brain Deviation Mapping", arXiv:2605.14565 (v2),
   https://arxiv.org/abs/2605.14565. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Kernel.Posterior
public import Papers.arxiv_2605_14565.SpatialModel
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Probability.Kernel.Composition.WithDensity
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Posterior Distribution of Subject-Specific Spatial Deviations

This module formalizes Proposition 2 (`\label{prop:posterior_ui}`) and its full Supplementary
Section S2.2 derivation from J. T. Korley, *A Bayesian Longitudinal Spatial Normative Model for
Individualized Brain Deviation Mapping* (`arXiv:2605.14565v2`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2605.14565».sum_norm_sub_sq`,
  `Papers.«arxiv-2605.14565».quadratic_completion_posterior`: Section S2.2 expansion of the
  sum of squared visit residuals and exact completion of the square for the Gaussian prior-plus-
  likelihood exponent.
- `Papers.«arxiv-2605.14565».posteriorDensityConst`,
  `Papers.«arxiv-2605.14565».multivariateGaussianPDF_prior_mul_likelihood`: exact factorization of
  the prior density times the multi-visit Gaussian likelihood into a `u`-free factor `C(y)` times
  the posterior Gaussian density `N(m_i, S_i)`.
- `Papers.«arxiv-2605.14565».visitLikelihoodKernel`,
  `Papers.«arxiv-2605.14565».posteriorDeviationKernel`,
  `Papers.«arxiv-2605.14565».posteriorDeviationKernelJoint`: Markov kernels for the multi-visit
  conditional observation law and the conditional posterior deviation law (both fixed-`b_i` and
  joint in `(Y_i, b_i)`).
- `Papers.«arxiv-2605.14565».posterior_visitLikelihoodKernel`,
  `Papers.«arxiv-2605.14565».condDistrib_deviation_fixed_intercept`,
  `Papers.«arxiv-2605.14565».condDistrib_deviation_normativeHierarchy`: kernel Bayes formula
  and regular conditional distribution identification of `u_i` given `({Y_it}, b_i)` as
  `N(m_i, S_i)`.
- `Papers.«arxiv-2605.14565».dotProduct_posteriorPrecision_mono`,
  `Papers.«arxiv-2605.14565».posteriorCov_zero`,
  `Papers.«arxiv-2605.14565».posteriorMean_isEmpty`,
  `Papers.«arxiv-2605.14565».posteriorMean_abnormalVectorResponse`: longitudinal precision
  monotonicity, zero-visit prior recovery, and abnormal-signal shift in `m_i`.
-/

public section

namespace Papers.arxiv_2605_14565

open MeasureTheory ProbabilityTheory Matrix BigOperators Real TauCeti.Probability
open scoped ENNReal NNReal InnerProductSpace

/-! ### Section S2.2: Quadratic completion of the square and density factorization -/

section QuadraticCompletion

variable {P_cov R V : Type*} [Fintype R] [DecidableEq R] [Fintype V]

omit [DecidableEq R] in
/-- Section S2.2 likelihood quadratic expansion:
$\sum_t \|\widetilde{\bm{Y}}_{it} - \bm{u}\|_2^2 = \sum_t \|\widetilde{\bm{Y}}_{it}\|_2^2
  - 2 \langle \bm{u}, \sum_t \widetilde{\bm{Y}}_{it} \rangle + T_i \|\bm{u}\|_2^2$. -/
theorem sum_norm_sub_sq (Y_tilde : V → EuclideanSpace ℝ R) (u : EuclideanSpace ℝ R) :
    ∑ t : V, ‖Y_tilde t - u‖ ^ 2 =
      (∑ t : V, ‖Y_tilde t‖ ^ 2) - 2 * ⟪u, ∑ t : V, Y_tilde t⟫_ℝ +
        (Fintype.card V : ℝ) * ‖u‖ ^ 2 := by
  have hexp : ∀ t : V, ‖Y_tilde t - u‖ ^ 2 = ‖Y_tilde t‖ ^ 2 - 2 * ⟪u, Y_tilde t⟫_ℝ + ‖u‖ ^ 2 :=
    fun t ↦ by
      rw [norm_sub_sq_real, real_inner_comm (Y_tilde t) u]
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← inner_sum]

private theorem inner_toEuclideanLin_eq_real (A : Matrix R R ℝ) (hA : A.IsSymm)
    (x y : EuclideanSpace ℝ R) : ⟪x, A.toEuclideanLin y⟫_ℝ = ⟪A.toEuclideanLin x, y⟫_ℝ := by
  have hHerm : A.IsHermitian := by
    ext r s
    simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hA r) s
  exact ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hHerm) x y).symm

private theorem toEuclideanLin_posteriorPrecision_posteriorMeanResidual
    {W : Matrix R R ℝ} {ρ τ_u : ℝ} (hQ : (carPrecision W ρ).PosDef) (hτ : τ_u ≠ 0) (σ : ℝ)
    (Y_tilde : V → EuclideanSpace ℝ R) :
    (posteriorPrecision W ρ τ_u σ (Fintype.card V)).toEuclideanLin
        (posteriorMeanResidual W ρ τ_u σ Y_tilde) =
      (σ ^ 2)⁻¹ • ∑ t : V, Y_tilde t := by
  rw [posteriorMeanResidual_def, ← LinearMap.comp_apply,
    Matrix.toEuclideanLin_eq_toLin_orthonormal, ← Matrix.toLin_mul,
    ← Matrix.toEuclideanLin_eq_toLin_orthonormal,
    posteriorPrecision_mul_posteriorCov hQ hτ σ (Fintype.card V), Matrix.toLpLin_one 2,
    LinearMap.id_apply]

/-- Section S2.2 exact completion of the square for the prior-plus-likelihood quadratic form:
for $\bm{Q}(\rho) \succ 0$ and $\tau_u \ne 0$,
$\tau_u^{-2} \bm{u}^\top \bm{Q}(\rho) \bm{u} + \sigma^{-2} \sum_t \|\widetilde{\bm{Y}}_{it}
  - \bm{u}\|_2^2 = (\bm{u} - \bm{m}_i)^\top \bm{S}_i^{-1} (\bm{u} - \bm{m}_i)
  + (\sigma^{-2} \sum_t \|\widetilde{\bm{Y}}_{it}\|_2^2 - \bm{m}_i^\top \bm{S}_i^{-1} \bm{m}_i)$.
-/
theorem quadratic_completion_posterior {W : Matrix R R ℝ} {ρ τ_u : ℝ}
    (hQ : (carPrecision W ρ).PosDef) (hτ : τ_u ≠ 0) (σ : ℝ)
    (Y_tilde : V → EuclideanSpace ℝ R) (u : EuclideanSpace ℝ R) :
    (τ_u ^ 2)⁻¹ * ⟪u, (carPrecision W ρ).toEuclideanLin u⟫_ℝ +
        (σ ^ 2)⁻¹ * ∑ t : V, ‖Y_tilde t - u‖ ^ 2 =
      ⟪u - posteriorMeanResidual W ρ τ_u σ Y_tilde,
          (posteriorPrecision W ρ τ_u σ (Fintype.card V)).toEuclideanLin
            (u - posteriorMeanResidual W ρ τ_u σ Y_tilde)⟫_ℝ +
        ((σ ^ 2)⁻¹ * ∑ t : V, ‖Y_tilde t‖ ^ 2 -
          ⟪posteriorMeanResidual W ρ τ_u σ Y_tilde,
            (posteriorPrecision W ρ τ_u σ (Fintype.card V)).toEuclideanLin
              (posteriorMeanResidual W ρ τ_u σ Y_tilde)⟫_ℝ) := by
  set P_mat := posteriorPrecision W ρ τ_u σ (Fintype.card V)
  set m := posteriorMeanResidual W ρ τ_u σ Y_tilde
  have hP_symm : P_mat.IsSymm := isSymm_posteriorPrecision hQ hτ σ (Fintype.card V)
  have hPm : P_mat.toEuclideanLin m = (σ ^ 2)⁻¹ • ∑ t : V, Y_tilde t :=
    toEuclideanLin_posteriorPrecision_posteriorMeanResidual hQ hτ σ Y_tilde
  have hP_quad : ⟪u, P_mat.toEuclideanLin u⟫_ℝ =
      (τ_u ^ 2)⁻¹ * ⟪u, (carPrecision W ρ).toEuclideanLin u⟫_ℝ +
        ((Fintype.card V : ℝ) * (σ ^ 2)⁻¹) * ‖u‖ ^ 2 := by
    simp only [P_mat, posteriorPrecision_def, map_add, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply, Matrix.toLpLin_one 2, LinearMap.id_apply, inner_add_right,
      inner_smul_right, real_inner_self_eq_norm_sq]
  have h_um : ⟪u - m, P_mat.toEuclideanLin (u - m)⟫_ℝ =
      ⟪u, P_mat.toEuclideanLin u⟫_ℝ - 2 * ⟪u, P_mat.toEuclideanLin m⟫_ℝ +
        ⟪m, P_mat.toEuclideanLin m⟫_ℝ := by
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right,
      inner_toEuclideanLin_eq_real P_mat hP_symm m u,
      real_inner_comm (P_mat.toEuclideanLin m) u]
    ring
  rw [sum_norm_sub_sq, h_um, hP_quad, hPm, inner_smul_right]
  ring

private lemma posDef_smul_inv_carPrecision {W : Matrix R R ℝ} {ρ τ_u : ℝ}
    (hQ : (carPrecision W ρ).PosDef) (hτ : τ_u ≠ 0) :
    (τ_u ^ 2 • (carPrecision W ρ)⁻¹).PosDef :=
  hQ.inv.smul (sq_pos_of_ne_zero hτ)

omit [Fintype R] in
private lemma posDef_sq_smul_one {σ : ℝ} (hσ : σ ≠ 0) :
    (σ ^ 2 • (1 : Matrix R R ℝ)).PosDef :=
  Matrix.PosDef.one.smul (sq_pos_of_ne_zero hσ)

private lemma inv_sq_smul_carPrecision_inv {W : Matrix R R ℝ} {ρ τ_u : ℝ}
    (hQ : (carPrecision W ρ).PosDef) (hτ : τ_u ≠ 0) :
    (τ_u ^ 2 • (carPrecision W ρ)⁻¹)⁻¹ = (τ_u ^ 2)⁻¹ • carPrecision W ρ := by
  have hQunit : IsUnit (carPrecision W ρ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hQ.isUnit
  have hτ2 : τ_u ^ 2 ≠ 0 := pow_ne_zero 2 hτ
  have hQinv_unit : IsUnit (carPrecision W ρ)⁻¹.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hQ.inv.isUnit
  let _ := invertibleOfNonzero hτ2
  rw [Matrix.inv_smul _ _ hQinv_unit, invOf_eq_inv, Matrix.nonsing_inv_nonsing_inv _ hQunit]

private lemma inv_sq_smul_one {σ : ℝ} (hσ : σ ≠ 0) :
    (σ ^ 2 • (1 : Matrix R R ℝ))⁻¹ = (σ ^ 2)⁻¹ • (1 : Matrix R R ℝ) := by
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  have h1unit : IsUnit (1 : Matrix R R ℝ).det := by simp
  let _ := invertibleOfNonzero hσ2
  rw [Matrix.inv_smul _ _ h1unit, invOf_eq_inv, inv_one]

/-- Real-valued `u`-independent normalizing factor `C(y)` arising in the Gaussian prior-times-
likelihood density factorization. -/
noncomputable def posteriorDensityConstReal [Fintype P_cov] (W : Matrix R R ℝ) (ρ τ_u σ : ℝ)
    (B : Matrix P_cov R ℝ) (X_i : V → P_cov → ℝ) (b_i : ℝ) (y : V → EuclideanSpace ℝ R) : ℝ :=
  ((2 * π) ^ (-(Fintype.card R : ℝ) / 2)) ^ Fintype.card V *
    ((τ_u ^ 2 • (carPrecision W ρ)⁻¹).det ^ (-(1 : ℝ) / 2) *
      ((σ ^ 2 • (1 : Matrix R R ℝ)).det ^ (-(1 : ℝ) / 2)) ^ Fintype.card V /
        (posteriorCov W ρ τ_u σ (Fintype.card V)).det ^ (-(1 : ℝ) / 2)) *
    Real.exp (-((σ ^ 2)⁻¹ * ∑ t : V, ‖residualizedVisit B (X_i t) b_i (y t)‖ ^ 2 -
      ⟪posteriorMean W ρ τ_u σ B X_i b_i y,
        (posteriorPrecision W ρ τ_u σ (Fintype.card V)).toEuclideanLin
          (posteriorMean W ρ τ_u σ B X_i b_i y)⟫_ℝ) / 2)

theorem posteriorDensityConstReal_def [Fintype P_cov] (W : Matrix R R ℝ) (ρ τ_u σ : ℝ)
    (B : Matrix P_cov R ℝ) (X_i : V → P_cov → ℝ) (b_i : ℝ) (y : V → EuclideanSpace ℝ R) :
    posteriorDensityConstReal W ρ τ_u σ B X_i b_i y =
      ((2 * π) ^ (-(Fintype.card R : ℝ) / 2)) ^ Fintype.card V *
        ((τ_u ^ 2 • (carPrecision W ρ)⁻¹).det ^ (-(1 : ℝ) / 2) *
          ((σ ^ 2 • (1 : Matrix R R ℝ)).det ^ (-(1 : ℝ) / 2)) ^ Fintype.card V /
            (posteriorCov W ρ τ_u σ (Fintype.card V)).det ^ (-(1 : ℝ) / 2)) *
        Real.exp (-((σ ^ 2)⁻¹ * ∑ t : V, ‖residualizedVisit B (X_i t) b_i (y t)‖ ^ 2 -
          ⟪posteriorMean W ρ τ_u σ B X_i b_i y,
            (posteriorPrecision W ρ τ_u σ (Fintype.card V)).toEuclideanLin
              (posteriorMean W ρ τ_u σ B X_i b_i y)⟫_ℝ) / 2) :=
  (rfl)

/-- `ℝ≥0∞`-valued `u`-independent normalizing factor `C(y)` arising in the Gaussian prior-times-
likelihood density factorization. -/
noncomputable def posteriorDensityConst [Fintype P_cov] (W : Matrix R R ℝ) (ρ τ_u σ : ℝ)
    (B : Matrix P_cov R ℝ) (X_i : V → P_cov → ℝ) (b_i : ℝ) (y : V → EuclideanSpace ℝ R) :
    ℝ≥0∞ :=
  ENNReal.ofReal (posteriorDensityConstReal W ρ τ_u σ B X_i b_i y)

theorem posteriorDensityConst_def [Fintype P_cov] (W : Matrix R R ℝ) (ρ τ_u σ : ℝ)
    (B : Matrix P_cov R ℝ) (X_i : V → P_cov → ℝ) (b_i : ℝ) (y : V → EuclideanSpace ℝ R) :
    posteriorDensityConst W ρ τ_u σ B X_i b_i y =
      ENNReal.ofReal (posteriorDensityConstReal W ρ τ_u σ B X_i b_i y) :=
  (rfl)

theorem posteriorDensityConstReal_pos [Fintype P_cov] {W : Matrix R R ℝ} {ρ τ_u σ : ℝ}
    (hQ : (carPrecision W ρ).PosDef) (hτ : τ_u ≠ 0) (hσ : σ ≠ 0)
    (B : Matrix P_cov R ℝ) (X_i : V → P_cov → ℝ) (b_i : ℝ) (y : V → EuclideanSpace ℝ R) :
    0 < posteriorDensityConstReal W ρ τ_u σ B X_i b_i y := by
  have h1 : 0 < (τ_u ^ 2 • (carPrecision W ρ)⁻¹).det :=
    (posDef_smul_inv_carPrecision hQ hτ).det_pos
  have h2 : 0 < (σ ^ 2 • (1 : Matrix R R ℝ)).det := (posDef_sq_smul_one hσ).det_pos
  have h3 : 0 < (posteriorCov W ρ τ_u σ (Fintype.card V)).det :=
    (posDef_posteriorCov hQ hτ σ (Fintype.card V)).det_pos
  rw [posteriorDensityConstReal_def]
  positivity

theorem posteriorDensityConst_pos [Fintype P_cov] {W : Matrix R R ℝ} {ρ τ_u σ : ℝ}
    (hQ : (carPrecision W ρ).PosDef) (hτ : τ_u ≠ 0) (hσ : σ ≠ 0)
    (B : Matrix P_cov R ℝ) (X_i : V → P_cov → ℝ) (b_i : ℝ) (y : V → EuclideanSpace ℝ R) :
    0 < posteriorDensityConst W ρ τ_u σ B X_i b_i y := by
  rw [posteriorDensityConst_def]
  exact ENNReal.ofReal_pos.mpr (posteriorDensityConstReal_pos hQ hτ hσ B X_i b_i y)

theorem posteriorDensityConst_ne_top [Fintype P_cov] (W : Matrix R R ℝ) (ρ τ_u σ : ℝ)
    (B : Matrix P_cov R ℝ) (X_i : V → P_cov → ℝ) (b_i : ℝ) (y : V → EuclideanSpace ℝ R) :
    posteriorDensityConst W ρ τ_u σ B X_i b_i y ≠ ⊤ := by
  rw [posteriorDensityConst_def]
  exact ENNReal.ofReal_ne_top

/-- Pointwise factorization of the real-valued Gaussian prior density times multi-visit Gaussian
likelihood density into `C(y)` times the posterior Gaussian density `N(m_i, S_i)`. -/
theorem multivariateGaussianPDFReal_prior_mul_likelihood [Fintype P_cov]
    {W : Matrix R R ℝ} {ρ τ_u σ : ℝ} (hQ : (carPrecision W ρ).PosDef) (hτ : τ_u ≠ 0)
    (hσ : σ ≠ 0) (B : Matrix P_cov R ℝ) (X_i : V → P_cov → ℝ) (b_i : ℝ)
    (u : EuclideanSpace ℝ R) (y : V → EuclideanSpace ℝ R) :
    multivariateGaussianPDFReal 0 (τ_u ^ 2 • (carPrecision W ρ)⁻¹) u *
        ∏ t : V, multivariateGaussianPDFReal
          (normativeVectorMean B (X_i t) + b_i • onesVec R + u) (σ ^ 2 • 1) (y t) =
      posteriorDensityConstReal W ρ τ_u σ B X_i b_i y *
        multivariateGaussianPDFReal (posteriorMean W ρ τ_u σ B X_i b_i y)
          (posteriorCov W ρ τ_u σ (Fintype.card V)) u := by
  let Y_tilde : V → EuclideanSpace ℝ R := fun t ↦ residualizedVisit B (X_i t) b_i (y t)
  have hS_pos : 0 < (posteriorCov W ρ τ_u σ (Fintype.card V)).det :=
    (posDef_posteriorCov hQ hτ σ (Fintype.card V)).det_pos
  have hS_rpow_ne : (posteriorCov W ρ τ_u σ (Fintype.card V)).det ^ (-(1 : ℝ) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos hS_pos _).ne'
  have hres : ∀ t : V,
      y t - (normativeVectorMean B (X_i t) + b_i • onesVec R + u) = Y_tilde t - u := by
    intro t
    simp only [Y_tilde, residualizedVisit_def]
    abel
  have hquad_prior :
      ⟪u - 0, (τ_u ^ 2 • (carPrecision W ρ)⁻¹)⁻¹.toEuclideanLin (u - 0)⟫_ℝ =
        (τ_u ^ 2)⁻¹ * ⟪u, (carPrecision W ρ).toEuclideanLin u⟫_ℝ := by
    rw [sub_zero, inv_sq_smul_carPrecision_inv hQ hτ, map_smul, LinearMap.smul_apply,
      inner_smul_right]
  have hquad_lik : ∀ t : V,
      ⟪y t - (normativeVectorMean B (X_i t) + b_i • onesVec R + u),
          (σ ^ 2 • (1 : Matrix R R ℝ))⁻¹.toEuclideanLin
            (y t - (normativeVectorMean B (X_i t) + b_i • onesVec R + u))⟫_ℝ =
        (σ ^ 2)⁻¹ * ‖Y_tilde t - u‖ ^ 2 := by
    intro t
    rw [hres t, inv_sq_smul_one hσ, map_smul, LinearMap.smul_apply, Matrix.toLpLin_one 2,
      LinearMap.id_apply, inner_smul_right, real_inner_self_eq_norm_sq]
  have hexp_prod :
      ∏ t : V,
          Real.exp (-⟪y t - (normativeVectorMean B (X_i t) + b_i • onesVec R + u),
            (σ ^ 2 • (1 : Matrix R R ℝ))⁻¹.toEuclideanLin
              (y t - (normativeVectorMean B (X_i t) + b_i • onesVec R + u))⟫_ℝ / 2) =
        Real.exp (-((σ ^ 2)⁻¹ * ∑ t : V, ‖Y_tilde t - u‖ ^ 2) / 2) := by
    simp_rw [hquad_lik, ← Real.exp_sum]
    congr 1
    rw [← Finset.sum_div, Finset.sum_neg_distrib, ← Finset.mul_sum]
  simp only [multivariateGaussianPDFReal_def]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
    Finset.card_univ, hexp_prod, hquad_prior]
  have hcomp := quadratic_completion_posterior hQ hτ σ Y_tilde u
  have hinvS : (posteriorCov W ρ τ_u σ (Fintype.card V))⁻¹ =
      posteriorPrecision W ρ τ_u σ (Fintype.card V) :=
    inv_posteriorCov hQ hτ σ (Fintype.card V)
  have hm_eq : posteriorMean W ρ τ_u σ B X_i b_i y = posteriorMeanResidual W ρ τ_u σ Y_tilde := rfl
  have hexp_all :
      Real.exp (-((τ_u ^ 2)⁻¹ * ⟪u, (carPrecision W ρ).toEuclideanLin u⟫_ℝ) / 2) *
          Real.exp (-((σ ^ 2)⁻¹ * ∑ t : V, ‖Y_tilde t - u‖ ^ 2) / 2) =
        Real.exp (-((σ ^ 2)⁻¹ * ∑ t : V, ‖Y_tilde t‖ ^ 2 -
          ⟪posteriorMean W ρ τ_u σ B X_i b_i y,
            (posteriorPrecision W ρ τ_u σ (Fintype.card V)).toEuclideanLin
              (posteriorMean W ρ τ_u σ B X_i b_i y)⟫_ℝ) / 2) *
          Real.exp (-⟪u - posteriorMean W ρ τ_u σ B X_i b_i y,
            (posteriorCov W ρ τ_u σ (Fintype.card V))⁻¹.toEuclideanLin
              (u - posteriorMean W ρ τ_u σ B X_i b_i y)⟫_ℝ / 2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    rw [← hm_eq] at hcomp
    rw [hinvS]
    linarith [hcomp]
  rw [posteriorDensityConstReal_def]
  calc
    (2 * π) ^ (-(Fintype.card R : ℝ) / 2) * (τ_u ^ 2 • (carPrecision W ρ)⁻¹).det ^ (-(1 : ℝ) / 2) *
          Real.exp (-((τ_u ^ 2)⁻¹ * ⟪u, (carPrecision W ρ).toEuclideanLin u⟫_ℝ) / 2) *
        (((2 * π) ^ (-(Fintype.card R : ℝ) / 2)) ^ Fintype.card V *
            ((σ ^ 2 • (1 : Matrix R R ℝ)).det ^ (-(1 : ℝ) / 2)) ^ Fintype.card V *
          Real.exp (-((σ ^ 2)⁻¹ * ∑ t : V, ‖Y_tilde t - u‖ ^ 2) / 2))
      = (2 * π) ^ (-(Fintype.card R : ℝ) / 2) *
          ((2 * π) ^ (-(Fintype.card R : ℝ) / 2)) ^ Fintype.card V *
          ((τ_u ^ 2 • (carPrecision W ρ)⁻¹).det ^ (-(1 : ℝ) / 2) *
            ((σ ^ 2 • (1 : Matrix R R ℝ)).det ^ (-(1 : ℝ) / 2)) ^ Fintype.card V) *
          (Real.exp (-((τ_u ^ 2)⁻¹ * ⟪u, (carPrecision W ρ).toEuclideanLin u⟫_ℝ) / 2) *
            Real.exp (-((σ ^ 2)⁻¹ * ∑ t : V, ‖Y_tilde t - u‖ ^ 2) / 2)) := by ring
    _ = ((2 * π) ^ (-(Fintype.card R : ℝ) / 2)) ^ Fintype.card V *
          ((τ_u ^ 2 • (carPrecision W ρ)⁻¹).det ^ (-(1 : ℝ) / 2) *
            ((σ ^ 2 • (1 : Matrix R R ℝ)).det ^ (-(1 : ℝ) / 2)) ^ Fintype.card V /
              (posteriorCov W ρ τ_u σ (Fintype.card V)).det ^ (-(1 : ℝ) / 2)) *
          Real.exp (-((σ ^ 2)⁻¹ * ∑ t : V, ‖Y_tilde t‖ ^ 2 -
            ⟪posteriorMean W ρ τ_u σ B X_i b_i y,
              (posteriorPrecision W ρ τ_u σ (Fintype.card V)).toEuclideanLin
                (posteriorMean W ρ τ_u σ B X_i b_i y)⟫_ℝ) / 2) *
          ((2 * π) ^ (-(Fintype.card R : ℝ) / 2) *
            (posteriorCov W ρ τ_u σ (Fintype.card V)).det ^ (-(1 : ℝ) / 2) *
            Real.exp (-⟪u - posteriorMean W ρ τ_u σ B X_i b_i y,
              (posteriorCov W ρ τ_u σ (Fintype.card V))⁻¹.toEuclideanLin
                (u - posteriorMean W ρ τ_u σ B X_i b_i y)⟫_ℝ / 2)) := by
        rw [hexp_all]
        field_simp [hS_rpow_ne]

/-- `ℝ≥0∞`-valued pointwise factorization of the Gaussian prior density times multi-visit Gaussian
likelihood density into `C(y)` times the posterior Gaussian density `N(m_i, S_i)`. -/
theorem multivariateGaussianPDF_prior_mul_likelihood [Fintype P_cov]
    {W : Matrix R R ℝ} {ρ τ_u σ : ℝ} (hQ : (carPrecision W ρ).PosDef) (hτ : τ_u ≠ 0)
    (hσ : σ ≠ 0) (B : Matrix P_cov R ℝ) (X_i : V → P_cov → ℝ) (b_i : ℝ)
    (u : EuclideanSpace ℝ R) (y : V → EuclideanSpace ℝ R) :
    multivariateGaussianPDF 0 (τ_u ^ 2 • (carPrecision W ρ)⁻¹) u *
        ∏ t : V, multivariateGaussianPDF
          (normativeVectorMean B (X_i t) + b_i • onesVec R + u) (σ ^ 2 • 1) (y t) =
      posteriorDensityConst W ρ τ_u σ B X_i b_i y *
        multivariateGaussianPDF (posteriorMean W ρ τ_u σ B X_i b_i y)
          (posteriorCov W ρ τ_u σ (Fintype.card V)) u := by
  simp only [multivariateGaussianPDF_def, posteriorDensityConst_def]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun t _ ↦ multivariateGaussianPDFReal_nonneg _ _ _),
    ← ENNReal.ofReal_mul (multivariateGaussianPDFReal_nonneg _ _ _),
    ← ENNReal.ofReal_mul (posteriorDensityConstReal_pos hQ hτ hσ B X_i b_i y).le,
    multivariateGaussianPDFReal_prior_mul_likelihood hQ hτ hσ B X_i b_i u y]

end QuadraticCompletion

/-! ### Likelihood and posterior Markov kernels -/

section Kernels

variable {P_cov R V : Type*} [Fintype P_cov] [Fintype R] [DecidableEq R] [Fintype V]

/-- Continuity of the posterior mean vector `m_i(y)` in the observed visit trajectory `y`. -/
theorem continuous_posteriorMean (W : Matrix R R ℝ) (ρ τ_u σ : ℝ) (B : Matrix P_cov R ℝ)
    (X_i : V → P_cov → ℝ) (b_i : ℝ) :
    Continuous (posteriorMean W ρ τ_u σ B X_i b_i) := by
  have hlin : Continuous (posteriorCov W ρ τ_u σ (Fintype.card V)).toEuclideanLin :=
    LinearMap.continuous_of_finiteDimensional _
  have hsum : Continuous fun y : V → EuclideanSpace ℝ R ↦
      (σ ^ 2)⁻¹ • ∑ t : V, residualizedVisit B (X_i t) b_i (y t) := by
    simp only [residualizedVisit_def]
    fun_prop
  change Continuous fun y ↦ posteriorMean W ρ τ_u σ B X_i b_i y
  simp only [posteriorMean_def, posteriorMeanResidual_def]
  exact hlin.comp hsum

/-- Measurability of the posterior mean vector `m_i(y)` in the observed visit trajectory `y`. -/
@[fun_prop]
theorem measurable_posteriorMean (W : Matrix R R ℝ) (ρ τ_u σ : ℝ) (B : Matrix P_cov R ℝ)
    (X_i : V → P_cov → ℝ) (b_i : ℝ) :
    Measurable (posteriorMean W ρ τ_u σ B X_i b_i) :=
  (continuous_posteriorMean W ρ τ_u σ B X_i b_i).measurable

/-- Joint continuity of the posterior mean vector `m_i(y, b_i)` in `(y, b_i)`. -/
theorem continuous_posteriorMean_joint (W : Matrix R R ℝ) (ρ τ_u σ : ℝ) (B : Matrix P_cov R ℝ)
    (X_i : V → P_cov → ℝ) :
    Continuous (fun p : (V → EuclideanSpace ℝ R) × ℝ ↦
      posteriorMean W ρ τ_u σ B X_i p.2 p.1) := by
  have hlin : Continuous (posteriorCov W ρ τ_u σ (Fintype.card V)).toEuclideanLin :=
    LinearMap.continuous_of_finiteDimensional _
  have hsum : Continuous fun p : (V → EuclideanSpace ℝ R) × ℝ ↦
      (σ ^ 2)⁻¹ • ∑ t : V, residualizedVisit B (X_i t) p.2 (p.1 t) := by
    simp only [residualizedVisit_def]
    fun_prop
  simp only [posteriorMean_def, posteriorMeanResidual_def]
  exact hlin.comp hsum

/-- Joint measurability of the posterior mean vector `m_i(y, b_i)` in `(y, b_i)`. -/
@[fun_prop]
theorem measurable_posteriorMean_joint (W : Matrix R R ℝ) (ρ τ_u σ : ℝ) (B : Matrix P_cov R ℝ)
    (X_i : V → P_cov → ℝ) :
    Measurable (fun p : (V → EuclideanSpace ℝ R) × ℝ ↦
      posteriorMean W ρ τ_u σ B X_i p.2 p.1) :=
  (continuous_posteriorMean_joint W ρ τ_u σ B X_i).measurable

private lemma multivariateGaussian_map_const_add (μ : EuclideanSpace ℝ R) (S : Matrix R R ℝ) :
    (multivariateGaussian 0 S).map (fun x ↦ μ + x) = multivariateGaussian μ S := by
  rw [multivariateGaussian, multivariateGaussian, Measure.map_map (measurable_const_add μ)
    (by fun_prop)]
  congr 1
  funext x
  simp

private lemma visitLikelihood_eq_map (σ : ℝ) (B : Matrix P_cov R ℝ) (X_i : V → P_cov → ℝ)
    (b_i : ℝ) (u : EuclideanSpace ℝ R) :
    Measure.pi (fun t : V ↦
        multivariateGaussian (normativeVectorMean B (X_i t) + b_i • onesVec R + u) (σ ^ 2 • 1)) =
      (Measure.pi (fun _ : V ↦ multivariateGaussian 0 (σ ^ 2 • 1))).map
        (fun ε t ↦ normativeVectorMean B (X_i t) + b_i • onesVec R + u + ε t) := by
  have hshift : ∀ t : V,
      (multivariateGaussian 0 (σ ^ 2 • 1)).map
          (fun x ↦ normativeVectorMean B (X_i t) + b_i • onesVec R + u + x) =
        multivariateGaussian (normativeVectorMean B (X_i t) + b_i • onesVec R + u)
          (σ ^ 2 • 1) :=
    fun t ↦ multivariateGaussian_map_const_add _ _
  have hpi := Measure.pi_map_pi (μ := fun _ : V ↦ multivariateGaussian 0 (σ ^ 2 • 1))
    (f := fun t x ↦ normativeVectorMean B (X_i t) + b_i • onesVec R + u + x)
    (fun t ↦ (measurable_const_add _).aemeasurable)
  simpa only [hshift] using hpi.symm

/-- Conditional likelihood Markov kernel mapping subject spatial deviation $\bm{u}_i$ to the
multi-visit observation law
$\bigotimes_{t} \mathcal{N}(\bm{B}^\top \bm{X}_{it} + b_i \bm{1}_R + \bm{u}_i, \sigma^2 \bm{I}_R)$
given fixed $(\bm{B}, \bm{X}_i, b_i, \sigma)$. -/
@[expose] noncomputable def visitLikelihoodKernel (σ : ℝ) (B : Matrix P_cov R ℝ)
    (X_i : V → P_cov → ℝ) (b_i : ℝ) : Kernel (EuclideanSpace ℝ R) (V → EuclideanSpace ℝ R) where
  toFun u := Measure.pi fun t : V ↦
    multivariateGaussian (normativeVectorMean B (X_i t) + b_i • onesVec R + u) (σ ^ 2 • 1)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have hmap : ∀ u, (Measure.pi fun t : V ↦
          multivariateGaussian (normativeVectorMean B (X_i t) + b_i • onesVec R + u)
            (σ ^ 2 • 1)) s =
        ∫⁻ ε, s.indicator (fun _ ↦ (1 : ℝ≥0∞))
          (fun t ↦ normativeVectorMean B (X_i t) + b_i • onesVec R + u + ε t)
          ∂(Measure.pi fun _ : V ↦ multivariateGaussian 0 (σ ^ 2 • 1)) := by
      intro u
      have hm_u : Measurable (fun (ε : V → EuclideanSpace ℝ R) (t : V) ↦
          normativeVectorMean B (X_i t) + b_i • onesVec R + u + ε t) :=
        measurable_pi_iff.mpr fun t ↦ measurable_const.add (measurable_pi_apply t)
      rw [visitLikelihood_eq_map σ B X_i b_i u, Measure.map_apply hm_u hs,
        ← lintegral_indicator_one (hs.preimage hm_u)]
      congr 1
    simp_rw [hmap]
    have hmeas : Measurable (fun p : EuclideanSpace ℝ R × (V → EuclideanSpace ℝ R) ↦
        s.indicator (fun _ ↦ (1 : ℝ≥0∞))
          (fun t ↦ normativeVectorMean B (X_i t) + b_i • onesVec R + p.1 + p.2 t)) :=
      measurable_const.indicator
        (hs.preimage (measurable_pi_iff.mpr fun t ↦
          (measurable_const.add measurable_fst).add ((measurable_pi_apply t).comp measurable_snd)))
    exact hmeas.lintegral_prod_right'

@[simp]
theorem visitLikelihoodKernel_apply (σ : ℝ) (B : Matrix P_cov R ℝ) (X_i : V → P_cov → ℝ)
    (b_i : ℝ) (u : EuclideanSpace ℝ R) :
    visitLikelihoodKernel σ B X_i b_i u =
      Measure.pi fun t : V ↦
        multivariateGaussian (normativeVectorMean B (X_i t) + b_i • onesVec R + u) (σ ^ 2 • 1) :=
  rfl

instance instIsMarkovKernelVisitLikelihoodKernel (σ : ℝ) (B : Matrix P_cov R ℝ)
    (X_i : V → P_cov → ℝ) (b_i : ℝ) :
    IsMarkovKernel (visitLikelihoodKernel σ B X_i b_i) :=
  ⟨fun u ↦ by rw [visitLikelihoodKernel_apply]; infer_instance⟩

/-- Conditional posterior Markov kernel mapping subject $i$'s observed visits $\bm{Y}_i$ to
$\mathcal{N}(\bm{m}_i(\bm{Y}_i), \bm{S}_i)$ for fixed $(\bm{W}, \rho, \tau_u, \sigma, \bm{B},
\bm{X}_i, b_i)$. -/
@[expose] noncomputable def posteriorDeviationKernel (W : Matrix R R ℝ) (ρ τ_u σ : ℝ)
    (B : Matrix P_cov R ℝ) (X_i : V → P_cov → ℝ) (b_i : ℝ) :
    Kernel (V → EuclideanSpace ℝ R) (EuclideanSpace ℝ R) where
  toFun y := multivariateGaussian (posteriorMean W ρ τ_u σ B X_i b_i y)
    (posteriorCov W ρ τ_u σ (Fintype.card V))
  measurable' :=
    measurable_multivariateGaussian.comp
      ((measurable_posteriorMean W ρ τ_u σ B X_i b_i).prodMk measurable_const)

@[simp]
theorem posteriorDeviationKernel_apply (W : Matrix R R ℝ) (ρ τ_u σ : ℝ)
    (B : Matrix P_cov R ℝ) (X_i : V → P_cov → ℝ) (b_i : ℝ) (y : V → EuclideanSpace ℝ R) :
    posteriorDeviationKernel W ρ τ_u σ B X_i b_i y =
      multivariateGaussian (posteriorMean W ρ τ_u σ B X_i b_i y)
        (posteriorCov W ρ τ_u σ (Fintype.card V)) :=
  rfl

instance instIsMarkovKernelPosteriorDeviationKernel (W : Matrix R R ℝ) (ρ τ_u σ : ℝ)
    (B : Matrix P_cov R ℝ) (X_i : V → P_cov → ℝ) (b_i : ℝ) :
    IsMarkovKernel (posteriorDeviationKernel W ρ τ_u σ B X_i b_i) :=
  ⟨fun y ↦ by rw [posteriorDeviationKernel_apply]; infer_instance⟩

/-- Joint conditional posterior Markov kernel mapping $(\bm{Y}_i, b_i)$ to
$\mathcal{N}(\bm{m}_i(\bm{Y}_i, b_i), \bm{S}_i)$. -/
@[expose] noncomputable def posteriorDeviationKernelJoint (W : Matrix R R ℝ) (ρ τ_u σ : ℝ)
    (B : Matrix P_cov R ℝ) (X_i : V → P_cov → ℝ) :
    Kernel ((V → EuclideanSpace ℝ R) × ℝ) (EuclideanSpace ℝ R) where
  toFun p := multivariateGaussian (posteriorMean W ρ τ_u σ B X_i p.2 p.1)
    (posteriorCov W ρ τ_u σ (Fintype.card V))
  measurable' :=
    measurable_multivariateGaussian.comp
      ((measurable_posteriorMean_joint W ρ τ_u σ B X_i).prodMk measurable_const)

@[simp]
theorem posteriorDeviationKernelJoint_apply (W : Matrix R R ℝ) (ρ τ_u σ : ℝ)
    (B : Matrix P_cov R ℝ) (X_i : V → P_cov → ℝ) (p : (V → EuclideanSpace ℝ R) × ℝ) :
    posteriorDeviationKernelJoint W ρ τ_u σ B X_i p =
      multivariateGaussian (posteriorMean W ρ τ_u σ B X_i p.2 p.1)
        (posteriorCov W ρ τ_u σ (Fintype.card V)) :=
  rfl

instance instIsMarkovKernelPosteriorDeviationKernelJoint (W : Matrix R R ℝ) (ρ τ_u σ : ℝ)
    (B : Matrix P_cov R ℝ) (X_i : V → P_cov → ℝ) :
    IsMarkovKernel (posteriorDeviationKernelJoint W ρ τ_u σ B X_i) :=
  ⟨fun p ↦ by rw [posteriorDeviationKernelJoint_apply]; infer_instance⟩

end Kernels

/-! ### Proposition 2: Kernel Bayes theorem and `condDistrib` posterior laws -/

section Proposition2

variable {P_cov R V : Type*} [Fintype P_cov] [Fintype R] [DecidableEq R] [Fintype V]

private theorem compProd_posteriorDeviation_eq_map_swap
    {W : Matrix R R ℝ} {ρ τ_u σ : ℝ} (hQ : (carPrecision W ρ).PosDef) (hτ : τ_u ≠ 0)
    (hσ : σ ≠ 0) (B : Matrix P_cov R ℝ) (X_i : V → P_cov → ℝ) (b_i : ℝ) :
    let π_u : Measure (EuclideanSpace ℝ R) :=
      multivariateGaussian 0 (τ_u ^ 2 • (carPrecision W ρ)⁻¹)
    ((visitLikelihoodKernel σ B X_i b_i) ∘ₘ π_u) ⊗ₘ
        posteriorDeviationKernel W ρ τ_u σ B X_i b_i =
      (π_u ⊗ₘ visitLikelihoodKernel σ B X_i b_i).map Prod.swap := by
  intro π_u
  let volU : Measure (EuclideanSpace ℝ R) := volume
  let volY : Measure (V → EuclideanSpace ℝ R) := Measure.pi fun _ : V ↦ volume
  let p_u : EuclideanSpace ℝ R → ℝ≥0∞ :=
    multivariateGaussianPDF 0 (τ_u ^ 2 • (carPrecision W ρ)⁻¹)
  let ℓ : EuclideanSpace ℝ R → (V → EuclideanSpace ℝ R) → ℝ≥0∞ := fun u y ↦
    ∏ t : V, multivariateGaussianPDF
      (normativeVectorMean B (X_i t) + b_i • onesVec R + u) (σ ^ 2 • 1) (y t)
  let q : (V → EuclideanSpace ℝ R) → EuclideanSpace ℝ R → ℝ≥0∞ := fun y u ↦
    multivariateGaussianPDF (posteriorMean W ρ τ_u σ B X_i b_i y)
      (posteriorCov W ρ τ_u σ (Fintype.card V)) u
  let C : (V → EuclideanSpace ℝ R) → ℝ≥0∞ := posteriorDensityConst W ρ τ_u σ B X_i b_i
  have hℓ_meas : Measurable (Function.uncurry ℓ) := by
    refine Finset.measurable_prod Finset.univ fun t _ ↦ ?_
    simp_rw [multivariateGaussianPDF_def, multivariateGaussianPDFReal_def]
    refine Measurable.ennreal_ofReal (measurable_const.mul ?_)
    have hdiff : Measurable (fun p : EuclideanSpace ℝ R × (V → EuclideanSpace ℝ R) ↦
        p.2 t - (normativeVectorMean B (X_i t) + b_i • onesVec R + p.1)) :=
      ((measurable_pi_apply t).comp measurable_snd).sub (measurable_const.add measurable_fst)
    have hlin : Continuous (σ ^ 2 • (1 : Matrix R R ℝ))⁻¹.toEuclideanLin :=
      LinearMap.continuous_of_finiteDimensional _
    have hinner : Measurable (fun p : EuclideanSpace ℝ R × (V → EuclideanSpace ℝ R) ↦
        ⟪p.2 t - (normativeVectorMean B (X_i t) + b_i • onesVec R + p.1),
          (σ ^ 2 • (1 : Matrix R R ℝ))⁻¹.toEuclideanLin
            (p.2 t - (normativeVectorMean B (X_i t) + b_i • onesVec R + p.1))⟫_ℝ) :=
      continuous_inner.measurable.comp (hdiff.prodMk (hlin.measurable.comp hdiff))
    exact Real.continuous_exp.measurable.comp (hinner.neg.div_const 2)
  have hq_meas : Measurable (Function.uncurry q) := by
    change Measurable fun p : (V → EuclideanSpace ℝ R) × EuclideanSpace ℝ R ↦
      multivariateGaussianPDF (posteriorMean W ρ τ_u σ B X_i b_i p.1)
        (posteriorCov W ρ τ_u σ (Fintype.card V)) p.2
    simp_rw [multivariateGaussianPDF_def, multivariateGaussianPDFReal_def]
    refine Measurable.ennreal_ofReal (measurable_const.mul ?_)
    have hdiff : Measurable (fun p : (V → EuclideanSpace ℝ R) × EuclideanSpace ℝ R ↦
        p.2 - posteriorMean W ρ τ_u σ B X_i b_i p.1) :=
      measurable_snd.sub ((measurable_posteriorMean W ρ τ_u σ B X_i b_i).comp measurable_fst)
    have hlin : Continuous (posteriorCov W ρ τ_u σ (Fintype.card V))⁻¹.toEuclideanLin :=
      LinearMap.continuous_of_finiteDimensional _
    have hinner : Measurable (fun p : (V → EuclideanSpace ℝ R) × EuclideanSpace ℝ R ↦
        ⟪p.2 - posteriorMean W ρ τ_u σ B X_i b_i p.1,
          (posteriorCov W ρ τ_u σ (Fintype.card V))⁻¹.toEuclideanLin
            (p.2 - posteriorMean W ρ τ_u σ B X_i b_i p.1)⟫_ℝ) :=
      continuous_inner.measurable.comp (hdiff.prodMk (hlin.measurable.comp hdiff))
    exact Real.continuous_exp.measurable.comp (hinner.neg.div_const 2)
  have hC_meas : Measurable C := by
    change Measurable fun y ↦ posteriorDensityConst W ρ τ_u σ B X_i b_i y
    simp_rw [posteriorDensityConst_def, posteriorDensityConstReal_def]
    refine Measurable.ennreal_ofReal (measurable_const.mul (Real.continuous_exp.measurable.comp ?_))
    refine (Measurable.neg ?_).div_const 2
    refine (measurable_const.mul (Finset.measurable_sum Finset.univ fun t _ ↦ ?_)).sub ?_
    · exact ((continuous_pow 2).comp continuous_norm).measurable.comp
        (((measurable_pi_apply t).sub measurable_const).sub measurable_const)
    · have hm := measurable_posteriorMean W ρ τ_u σ B X_i b_i
      have hlin : Continuous (posteriorPrecision W ρ τ_u σ (Fintype.card V)).toEuclideanLin :=
        LinearMap.continuous_of_finiteDimensional _
      exact continuous_inner.measurable.comp (hm.prodMk (hlin.measurable.comp hm))
  have hπ_eq : π_u = volU.withDensity p_u :=
    multivariateGaussian_eq_withDensity (posDef_smul_inv_carPrecision hQ hτ) 0
  have hκ_eq : visitLikelihoodKernel σ B X_i b_i = (Kernel.const _ volY).withDensity ℓ := by
    ext1 u
    rw [visitLikelihoodKernel_apply, Kernel.withDensity_apply _ hℓ_meas, Kernel.const_apply]
    have hfactor : ∀ t : V,
        multivariateGaussian (normativeVectorMean B (X_i t) + b_i • onesVec R + u) (σ ^ 2 • 1) =
          volU.withDensity (fun x ↦ multivariateGaussianPDF
            (normativeVectorMean B (X_i t) + b_i • onesVec R + u) (σ ^ 2 • 1) x) :=
      fun t ↦ multivariateGaussian_eq_withDensity (posDef_sq_smul_one hσ) _
    simp_rw [hfactor]
    have hsf : ∀ t : V, SigmaFinite (volU.withDensity fun x ↦ multivariateGaussianPDF
        (normativeVectorMean B (X_i t) + b_i • onesVec R + u) (σ ^ 2 • 1) x) := fun t ↦ by
      rw [← hfactor t]
      infer_instance
    exact TauCeti.pi_withDensity (fun _ : V ↦ volU)
      (fun t ↦ measurable_multivariateGaussianPDF _ _)
  have hη_eq : posteriorDeviationKernel W ρ τ_u σ B X_i b_i =
      (Kernel.const _ volU).withDensity q := by
    ext1 y
    rw [posteriorDeviationKernel_apply, Kernel.withDensity_apply _ hq_meas, Kernel.const_apply]
    exact multivariateGaussian_eq_withDensity (posDef_posteriorCov hQ hτ σ (Fintype.card V)) _
  have hsf_κ : IsSFiniteKernel ((Kernel.const _ volY).withDensity ℓ) := by
    rw [← hκ_eq]
    infer_instance
  have hsf_η : IsSFiniteKernel ((Kernel.const _ volU).withDensity q) := by
    rw [← hη_eq]
    infer_instance
  have hjoint : π_u ⊗ₘ visitLikelihoodKernel σ B X_i b_i =
      (volU.prod volY).withDensity (fun uy ↦ p_u uy.1 * ℓ uy.1 uy.2) := by
    rw [hπ_eq, hκ_eq, Measure.withDensity_compProd_withDensity
        (measurable_multivariateGaussianPDF _ _) hℓ_meas,
      Measure.compProd_const]
  have hswap : (π_u ⊗ₘ visitLikelihoodKernel σ B X_i b_i).map Prod.swap =
      (volY.prod volU).withDensity (fun yu ↦ C yu.1 * q yu.1 yu.2) := by
    have he_map := MeasurableEquiv.map_withDensity
      (MeasurableEquiv.prodComm (α := EuclideanSpace ℝ R) (β := V → EuclideanSpace ℝ R))
      (volU.prod volY) (fun uy ↦ p_u uy.1 * ℓ uy.1 uy.2)
    have hcoe : (MeasurableEquiv.prodComm (α := EuclideanSpace ℝ R) (β := V → EuclideanSpace ℝ R) :
        EuclideanSpace ℝ R × (V → EuclideanSpace ℝ R) →
          (V → EuclideanSpace ℝ R) × EuclideanSpace ℝ R) = Prod.swap := rfl
    rw [hjoint, ← hcoe, he_map, hcoe, Measure.prod_swap]
    refine withDensity_congr_ae (.of_forall fun yu ↦ ?_)
    exact multivariateGaussianPDF_prior_mul_likelihood hQ hτ hσ B X_i b_i yu.2 yu.1
  have hmarg : (visitLikelihoodKernel σ B X_i b_i) ∘ₘ π_u = volY.withDensity C := by
    have h_snd : (visitLikelihoodKernel σ B X_i b_i) ∘ₘ π_u =
        ((π_u ⊗ₘ visitLikelihoodKernel σ B X_i b_i).map Prod.swap).fst := by
      rw [Measure.fst_map_swap, Measure.snd_compProd]
    rw [h_snd, hswap]
    ext s hs
    rw [Measure.fst_apply hs, withDensity_apply _ (measurable_fst hs),
      withDensity_apply _ hs, ← lintegral_indicator (measurable_fst hs),
      ← lintegral_indicator hs, MeasureTheory.lintegral_prod]
    · refine lintegral_congr fun y ↦ ?_
      by_cases hy : y ∈ s
      · have h1 : (fun u : EuclideanSpace ℝ R ↦
            (Prod.fst ⁻¹' s).indicator (fun yu ↦ C yu.1 * q yu.1 yu.2) (y, u)) =
            fun u ↦ C y * q y u := by
          ext u
          simp [hy]
        rw [h1, lintegral_const_mul _ (measurable_multivariateGaussianPDF _ _)]
        have hq_one : ∫⁻ u, q y u ∂volU = 1 := by
          have hprob :=
            (instIsMarkovKernelPosteriorDeviationKernel W ρ τ_u σ B X_i b_i).isProbabilityMeasure y
          rw [posteriorDeviationKernel_apply,
            multivariateGaussian_eq_withDensity (posDef_posteriorCov hQ hτ σ (Fintype.card V))]
            at hprob
          have huniv : (volU.withDensity (q y)) Set.univ = 1 := @measure_univ _ _ _ hprob
          simpa [withDensity_apply _ MeasurableSet.univ] using huniv
        rw [hq_one, mul_one, Set.indicator_of_mem hy]
      · have h0 : (fun u : EuclideanSpace ℝ R ↦
            (Prod.fst ⁻¹' s).indicator (fun yu ↦ C yu.1 * q yu.1 yu.2) (y, u)) = fun _ ↦ 0 := by
          ext u
          simp [hy]
        rw [h0, lintegral_zero, Set.indicator_of_notMem hy]
    · exact (((hC_meas.comp measurable_fst).mul hq_meas).indicator
        (measurable_fst hs)).aemeasurable
  rw [hmarg, hη_eq, Measure.withDensity_compProd_withDensity hC_meas hq_meas,
    Measure.compProd_const, hswap]

/-- **Proposition 2 (`\label{prop:posterior_ui}`) — Kernel Bayes theorem**:
For `Q(ρ) ≻ 0`, `τ_u ≠ 0`, `σ ≠ 0`, and prior `π_u = N(0, τ_u² Q(ρ)⁻¹)`, the Bayes posterior of
`visitLikelihoodKernel` equals `posteriorDeviationKernel` almost surely under the marginal
observation law `(visitLikelihoodKernel ∘ₘ π_u)`. -/
theorem posterior_visitLikelihoodKernel {W : Matrix R R ℝ} {ρ τ_u σ : ℝ}
    (hQ : (carPrecision W ρ).PosDef) (hτ : τ_u ≠ 0) (hσ : σ ≠ 0)
    (B : Matrix P_cov R ℝ) (X_i : V → P_cov → ℝ) (b_i : ℝ) :
    posterior (visitLikelihoodKernel σ B X_i b_i)
        (multivariateGaussian 0 (τ_u ^ 2 • (carPrecision W ρ)⁻¹)) =ᵐ[
          visitLikelihoodKernel σ B X_i b_i ∘ₘ
            multivariateGaussian 0 (τ_u ^ 2 • (carPrecision W ρ)⁻¹)]
      posteriorDeviationKernel W ρ τ_u σ B X_i b_i :=
  (ae_eq_posterior_of_compProd_eq
    (compProd_posteriorDeviation_eq_map_swap hQ hτ hσ B X_i b_i)).symm

omit [Fintype V] in
private lemma indepFun_head_tail_of_iIndepFun_option {Ω α : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {u : Ω → α} {ε : V → Ω → α} [MeasurableSpace α] [Finite V]
    (hIndep : iIndepFun (Option.elim · u ε) P) (hu_meas : AEMeasurable u P)
    (hε_meas : ∀ t : V, AEMeasurable (ε t) P) :
    IndepFun u (fun ω t ↦ ε t ω) P ∧ iIndepFun ε P := by
  have : Fintype V := Fintype.ofFinite V
  have hε_indep : iIndepFun ε P := hIndep.precomp (g := Option.some) (fun _ _ h ↦ Option.some.inj h)
  refine ⟨?_, hε_indep⟩
  classical
  let S : Finset (Option V) := {none}
  let T : Finset (Option V) := Finset.univ.image some
  have hST : Disjoint S T := by
    simp [S, T]
  have hm : ∀ o : Option V, AEMeasurable (Option.elim o u ε) P := by
    rintro (_ | t)
    · exact hu_meas
    · exact hε_meas t
  have hind := hIndep.indepFun_finset₀ S T hST hm
  have hφ : Measurable (fun f : (o : S) → α ↦ f ⟨none, by simp [S]⟩) :=
    measurable_pi_apply _
  have hψ : Measurable (fun f : (o : T) → α ↦ fun t : V ↦ f ⟨some t, by simp [T]⟩) :=
    measurable_pi_iff.mpr fun t ↦
      measurable_pi_apply (⟨some t, Finset.mem_image_of_mem some (Finset.mem_univ t)⟩ : T)
  exact hind.comp hφ hψ

private lemma map_pair_eq_compProd_visitLikelihood {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {τ_u σ : ℝ} {W : Matrix R R ℝ} {ρ : ℝ}
    (B : Matrix P_cov R ℝ) (X_i : V → P_cov → ℝ) (b_i : ℝ)
    {u : Ω → EuclideanSpace ℝ R} {ε Y : V → Ω → EuclideanSpace ℝ R}
    (hu : HasLaw u (multivariateGaussian 0 (τ_u ^ 2 • (carPrecision W ρ)⁻¹)) P)
    (hε : ∀ t : V, HasLaw (ε t) (multivariateGaussian 0 (σ ^ 2 • 1)) P)
    (hIndep : iIndepFun (Option.elim · u ε) P)
    (hY : ∀ (t : V) (ω : Ω), Y t ω = normativeVectorResponse B (X_i t) b_i (u ω) (ε t ω)) :
    P.map (fun ω ↦ (u ω, fun t ↦ Y t ω)) =
      (multivariateGaussian 0 (τ_u ^ 2 • (carPrecision W ρ)⁻¹)) ⊗ₘ
        visitLikelihoodKernel σ B X_i b_i := by
  let π_u : Measure (EuclideanSpace ℝ R) :=
    multivariateGaussian 0 (τ_u ^ 2 • (carPrecision W ρ)⁻¹)
  let ν_ε : Measure (V → EuclideanSpace ℝ R) :=
    Measure.pi fun _ : V ↦ multivariateGaussian 0 (σ ^ 2 • 1)
  let f : EuclideanSpace ℝ R × (V → EuclideanSpace ℝ R) →
      EuclideanSpace ℝ R × (V → EuclideanSpace ℝ R) :=
    fun p ↦ (p.1, fun t ↦ normativeVectorMean B (X_i t) + b_i • onesVec R + p.1 + p.2 t)
  have hf_meas : Measurable f :=
    measurable_fst.prodMk
      (measurable_pi_iff.mpr fun t ↦
        (measurable_const.add measurable_fst).add ((measurable_pi_apply t).comp measurable_snd))
  have ⟨huε_indep, hε_indep⟩ := indepFun_head_tail_of_iIndepFun_option hIndep hu.aemeasurable
    (fun t ↦ (hε t).aemeasurable)
  have hε_map : P.map (fun ω t ↦ ε t ω) = ν_ε := by
    rw [hε_indep.map_fun_eq_pi_map (fun t ↦ (hε t).aemeasurable)]
    congr 1
    funext t
    exact (hε t).map_eq
  have hjoint_uε : P.map (fun ω ↦ (u ω, fun t ↦ ε t ω)) = π_u.prod ν_ε := by
    rw [huε_indep.map_prod_eq_prod_map_map hu.aemeasurable
      (aemeasurable_pi_iff.mpr fun t ↦ (hε t).aemeasurable), hu.map_eq, hε_map]
  have hY_eq : (fun ω ↦ (u ω, fun t ↦ Y t ω)) = f ∘ fun ω ↦ (u ω, fun t ↦ ε t ω) := by
    ext ω <;> simp [f, hY, normativeVectorResponse_def]
  rw [hY_eq, ← AEMeasurable.map_map_of_aemeasurable hf_meas.aemeasurable
    (hu.aemeasurable.prodMk (aemeasurable_pi_iff.mpr fun t ↦ (hε t).aemeasurable)), hjoint_uε]
  ext s hs
  rw [Measure.map_apply hf_meas hs, Measure.compProd_apply hs,
    ← lintegral_indicator_one (hs.preimage hf_meas),
    MeasureTheory.lintegral_prod _ ((measurable_one.indicator (hs.preimage hf_meas)).aemeasurable)]
  congr 1
  ext u_val
  have hm_u : Measurable (fun (ε_val : V → EuclideanSpace ℝ R) (t : V) ↦
      normativeVectorMean B (X_i t) + b_i • onesVec R + u_val + ε_val t) :=
    measurable_pi_iff.mpr fun t ↦ measurable_const.add (measurable_pi_apply t)
  rw [visitLikelihoodKernel_apply, visitLikelihood_eq_map σ B X_i b_i u_val,
    Measure.map_apply hm_u (measurable_prodMk_left hs),
    ← lintegral_indicator_one ((measurable_prodMk_left hs).preimage hm_u)]
  congr 1

/-- **Proposition 2 (`\label{prop:posterior_ui}`, fixed-`b_i` `condDistrib` form)**:
Under mutually independent prior $\bm{u}_i \sim \mathcal{N}(\bm{0}, \tau_u^2 \bm{Q}(\rho)^{-1})$
and visit residuals $\bm{\varepsilon}_{it} \sim \mathcal{N}(\bm{0}, \sigma^2 \bm{I}_R)$ with
$\bm{Y}_{it} = \bm{B}^\top \bm{X}_{it} + b_i \bm{1}_R + \bm{u}_i + \bm{\varepsilon}_{it}$,
the regular conditional distribution of $\bm{u}_i$ given $\{\bm{Y}_{it}\}_{t \in V}$ equals
$\mathcal{N}(\bm{m}_i, \bm{S}_i)$ almost everywhere under the marginal law of $\bm{Y}_i$. -/
theorem condDistrib_deviation_fixed_intercept {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Matrix R R ℝ} {ρ τ_u σ : ℝ} (hQ : (carPrecision W ρ).PosDef)
    (hτ : τ_u ≠ 0) (hσ : σ ≠ 0) (B : Matrix P_cov R ℝ) (X_i : V → P_cov → ℝ) (b_i : ℝ)
    {u : Ω → EuclideanSpace ℝ R} {ε Y : V → Ω → EuclideanSpace ℝ R}
    (hu : HasLaw u (multivariateGaussian 0 (τ_u ^ 2 • (carPrecision W ρ)⁻¹)) P)
    (hε : ∀ t : V, HasLaw (ε t) (multivariateGaussian 0 (σ ^ 2 • 1)) P)
    (hIndep : iIndepFun (Option.elim · u ε) P)
    (hY : ∀ (t : V) (ω : Ω), Y t ω = normativeVectorResponse B (X_i t) b_i (u ω) (ε t ω)) :
    condDistrib u (fun ω t ↦ Y t ω) P =ᵐ[P.map (fun ω t ↦ Y t ω)]
      posteriorDeviationKernel W ρ τ_u σ B X_i b_i := by
  let π_u : Measure (EuclideanSpace ℝ R) :=
    multivariateGaussian 0 (τ_u ^ 2 • (carPrecision W ρ)⁻¹)
  have hpair : P.map (fun ω ↦ (u ω, fun t ↦ Y t ω)) =
      π_u ⊗ₘ visitLikelihoodKernel σ B X_i b_i :=
    map_pair_eq_compProd_visitLikelihood B X_i b_i hu hε hIndep hY
  have hY_meas : AEMeasurable (fun ω t ↦ Y t ω) P :=
    aemeasurable_pi_iff.mpr fun t ↦ by
      simp_rw [hY t]
      exact ((aemeasurable_const.add hu.aemeasurable).add (hε t).aemeasurable)
  have hmargY : P.map (fun ω t ↦ Y t ω) = visitLikelihoodKernel σ B X_i b_i ∘ₘ π_u := by
    have hsnd : P.map (fun ω t ↦ Y t ω) = (P.map (fun ω ↦ (u ω, fun t ↦ Y t ω))).snd := by
      rw [Measure.snd_map_prodMk₀ hu.aemeasurable hY_meas]
    rw [hsnd, hpair, Measure.snd_compProd]
  refine condDistrib_ae_eq_of_measure_eq_compProd hY_meas hu.aemeasurable ?_
  have hswap : P.map (fun ω ↦ ((fun t ↦ Y t ω), u ω)) =
      (P.map (fun ω ↦ (u ω, fun t ↦ Y t ω))).map Prod.swap := by
    rw [AEMeasurable.map_map_of_aemeasurable measurable_swap.aemeasurable
      (hu.aemeasurable.prodMk hY_meas)]
    rfl
  rw [hswap, hpair, hmargY, ← compProd_posteriorDeviation_eq_map_swap hQ hτ hσ B X_i b_i]

/-- **Proposition 2 (`\label{prop:posterior_ui}`, full `NormativeHierarchy` form)**:
Under the full hierarchical model `NormativeHierarchy` (with random intercept $b_i$, spatial
deviation $\bm{u}_i$, and visit residuals $\bm{\varepsilon}_{it}$), for any subject $i$,
the regular conditional distribution of $\bm{u}_i$ given $(\{\bm{Y}_{it}\}_{t \in T_i}, b_i)$
is almost everywhere equal to $\mathcal{N}(\bm{m}_i(\bm{Y}_i, b_i), \bm{S}_i)$. -/
theorem condDistrib_deviation_normativeHierarchy {I : Type*} {T : I → Type*} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Matrix R R ℝ} {ρ : ℝ} {B : Matrix P_cov R ℝ}
    {X : (i : I) → T i → P_cov → ℝ} {σ_b τ_u σ : ℝ}
    {b : I → Ω → ℝ} {u : I → Ω → EuclideanSpace ℝ R}
    {ε Y : (i : I) → T i → Ω → EuclideanSpace ℝ R}
    (hModel : NormativeHierarchy P W ρ B X σ_b τ_u σ b u ε Y)
    (hτ : τ_u ≠ 0) (hσ : σ ≠ 0) (i : I) [Fintype (T i)] :
    condDistrib (u i) (fun ω ↦ (fun t ↦ Y i t ω, b i ω)) P =ᵐ[
        P.map (fun ω ↦ (fun t ↦ Y i t ω, b i ω))]
      posteriorDeviationKernelJoint W ρ τ_u σ B (X i) := by
  classical
  let φ : Bool ⊕ T i → LatentIndex I T
    | Sum.inl true => Sum.inl i
    | Sum.inl false => Sum.inr (Sum.inl i)
    | Sum.inr t => Sum.inr (Sum.inr ⟨i, t⟩)
  have hφ_inj : Function.Injective φ := by
    rintro (a | a) (b | b) h
    · cases a <;> cases b <;> simp [φ] at h ⊢
    · cases a <;> simp [φ] at h
    · cases b <;> simp [φ] at h
    · simp only [φ, Sum.inr.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at h
      rw [h]
  have hsub : iIndepFun (fun k ω ↦ (latentFamily b u ε) (φ k) ω) P :=
    hModel.indep_latent.precomp hφ_inj
  have hb_law := hModel.hasLaw_intercept i
  have hu_law := hModel.hasLaw_deviation i
  have hε_law := hModel.hasLaw_residual i
  have hm_k : ∀ k : Bool ⊕ T i, AEMeasurable (fun ω ↦ (latentFamily b u ε) (φ k) ω) P := by
    rintro (a | t)
    · cases a
      · exact hu_law.aemeasurable
      · exact MeasurableEquiv.ulift.symm.measurable.comp_aemeasurable hb_law.aemeasurable
    · exact (hε_law t).aemeasurable
  have h_indep_uε_b :
      IndepFun (fun ω ↦ (u i ω, fun t : T i ↦ ε i t ω)) (b i) P := by
    let S : Finset (Bool ⊕ T i) := insert (Sum.inl false) (Finset.univ.image Sum.inr)
    let U : Finset (Bool ⊕ T i) := {Sum.inl true}
    have hSU : Disjoint S U := by
      simp [S, U]
    have hind := hsub.indepFun_finset₀ S U hSU hm_k
    have hproj1 : Measurable (fun f : (k : S) → LatentCarrier R (φ k.1) ↦
        (f ⟨Sum.inl false, by simp [S]⟩,
          fun t : T i ↦ f ⟨Sum.inr t, by simp [S]⟩)) :=
      (measurable_pi_apply _).prodMk (measurable_pi_iff.mpr fun t ↦ measurable_pi_apply _)
    have hproj2 : Measurable (fun f : (k : U) → LatentCarrier R (φ k.1) ↦
        (f ⟨Sum.inl true, by simp [U]⟩).down) :=
      MeasurableEquiv.ulift.measurable.comp (measurable_pi_apply _)
    exact hind.comp hproj1 hproj2
  have h_indep_u_ε : iIndepFun (Option.elim · (u i) (ε i)) P := by
    let ψ : Option (T i) → Bool ⊕ T i
      | none => Sum.inl false
      | some t => Sum.inr t
    have hψ_inj : Function.Injective ψ := by
      rintro (_ | t₁) (_ | t₂) h
      · rfl
      · cases h
      · cases h
      · exact congrArg some (Sum.inr.inj h)
    rw [iIndepFun_iff_iIndep]
    have hm_eq : (fun k : Option (T i) ↦
        MeasurableSpace.comap (Option.elim k (u i) (ε i)) inferInstance) =
        fun k : Option (T i) ↦
        MeasurableSpace.comap (fun ω ↦ latentFamily b u ε (φ (ψ k)) ω)
          (instMeasurableSpaceLatentCarrier R (φ (ψ k))) := by
      ext (_ | t) <;> rfl
    rw [hm_eq]
    exact (hsub.precomp hψ_inj).iIndep
  have ⟨huε_indep, hε_indep⟩ := indepFun_head_tail_of_iIndepFun_option h_indep_u_ε
    hu_law.aemeasurable (fun t ↦ (hε_law t).aemeasurable)
  let π_u : Measure (EuclideanSpace ℝ R) :=
    multivariateGaussian 0 (τ_u ^ 2 • (carPrecision W ρ)⁻¹)
  let μ_b : Measure ℝ := gaussianReal 0 ⟨σ_b ^ 2, sq_nonneg σ_b⟩
  let ν_ε : Measure (T i → EuclideanSpace ℝ R) :=
    Measure.pi fun _ : T i ↦ multivariateGaussian 0 (σ ^ 2 • 1)
  have hε_map : P.map (fun ω t ↦ ε i t ω) = ν_ε := by
    rw [hε_indep.map_fun_eq_pi_map (fun t ↦ (hε_law t).aemeasurable)]
    congr 1
    funext t
    exact (hε_law t).map_eq
  have hjoint_uεb :
      P.map (fun ω ↦ ((u i ω, fun t ↦ ε i t ω), b i ω)) = (π_u.prod ν_ε).prod μ_b := by
    have h1 := h_indep_uε_b.map_prod_eq_prod_map_map
      (hu_law.aemeasurable.prodMk (aemeasurable_pi_iff.mpr fun t ↦ (hε_law t).aemeasurable))
      hb_law.aemeasurable
    have h2 : P.map (fun ω ↦ (u i ω, fun t ↦ ε i t ω)) = π_u.prod ν_ε := by
      rw [huε_indep.map_prod_eq_prod_map_map hu_law.aemeasurable
        (aemeasurable_pi_iff.mpr fun t ↦ (hε_law t).aemeasurable), hu_law.map_eq, hε_map]
    rw [h1, h2, hb_law.map_eq]
  let g : (EuclideanSpace ℝ R × (T i → EuclideanSpace ℝ R)) × ℝ →
      ((T i → EuclideanSpace ℝ R) × ℝ) × EuclideanSpace ℝ R :=
    fun p ↦ ((fun t ↦ normativeVectorMean B (X i t) + p.2 • onesVec R + p.1.1 + p.1.2 t,
        p.2), p.1.1)
  have hg_meas : Measurable g :=
    ((measurable_pi_iff.mpr fun t ↦
      ((measurable_const.add (measurable_snd.smul measurable_const)).add
        (measurable_fst.comp measurable_fst)).add
        ((measurable_pi_apply t).comp (measurable_snd.comp measurable_fst))).prodMk
      measurable_snd).prodMk (measurable_fst.comp measurable_fst)
  have hY_meas : AEMeasurable (fun ω t ↦ Y i t ω) P :=
    aemeasurable_pi_iff.mpr fun t ↦ by
      simp_rw [hModel.response_eq i t]
      exact ((aemeasurable_const.add (hb_law.aemeasurable.smul measurable_const.aemeasurable)).add
        hu_law.aemeasurable).add (hε_law t).aemeasurable
  have hYb_meas : AEMeasurable (fun ω ↦ (fun t ↦ Y i t ω, b i ω)) P :=
    hY_meas.prodMk hb_law.aemeasurable
  have hYb_u_eq : (fun ω ↦ ((fun t ↦ Y i t ω, b i ω), u i ω)) =
      g ∘ fun ω ↦ ((u i ω, fun t ↦ ε i t ω), b i ω) := by
    ext ω <;> simp [g, hModel.response_eq, normativeVectorResponse_def]
  have hjoint_all : P.map (fun ω ↦ ((fun t ↦ Y i t ω, b i ω), u i ω)) =
      ((π_u.prod ν_ε).prod μ_b).map g := by
    rw [hYb_u_eq, ← AEMeasurable.map_map_of_aemeasurable hg_meas.aemeasurable
      ((hu_law.aemeasurable.prodMk
        (aemeasurable_pi_iff.mpr fun t ↦ (hε_law t).aemeasurable)).prodMk hb_law.aemeasurable),
      hjoint_uεb]
  have hmarg_Yb : P.map (fun ω ↦ (fun t ↦ Y i t ω, b i ω)) =
      (((π_u.prod ν_ε).prod μ_b).map g).fst := by
    rw [← hjoint_all, Measure.fst_map_prodMk₀ hYb_meas hu_law.aemeasurable]
  have hfin_fst : IsFiniteMeasure (((π_u.prod ν_ε).prod μ_b).map g).fst := by
    rw [← hmarg_Yb]
    infer_instance
  refine condDistrib_ae_eq_of_measure_eq_compProd hYb_meas hu_law.aemeasurable ?_
  rw [hjoint_all, hmarg_Yb]
  ext s hs
  have hfst_meas : Measurable (Prod.fst :
      ((T i → EuclideanSpace ℝ R) × ℝ) × EuclideanSpace ℝ R → (T i → EuclideanSpace ℝ R) × ℝ) :=
    measurable_fst
  have hprob_b : IsProbabilityMeasure μ_b :=
    instIsProbabilityMeasureGaussianReal 0 ⟨σ_b ^ 2, sq_nonneg σ_b⟩
  have hprob_uε : IsProbabilityMeasure (π_u.prod ν_ε) := by dsimp only [π_u, ν_ε]; infer_instance
  have hfst_g : (Measure.map g ((π_u.prod ν_ε).prod μ_b)).fst =
      Measure.map (Prod.fst ∘ g) ((π_u.prod ν_ε).prod μ_b) :=
    Measure.fst_map_prodMk (measurable_fst.comp hg_meas) (measurable_snd.comp hg_meas)
  have hrhs_meas : AEMeasurable (fun a : (EuclideanSpace ℝ R × (T i → EuclideanSpace ℝ R)) × ℝ ↦
      posteriorDeviationKernelJoint W ρ τ_u σ B (X i) ((Prod.fst ∘ g) a)
        (Prod.mk ((Prod.fst ∘ g) a) ⁻¹' s))
      ((π_u.prod ν_ε).prod μ_b) :=
    ((Kernel.measurable_kernel_prodMk_left hs).comp (hfst_meas.comp hg_meas)).aemeasurable
  rw [Measure.map_apply hg_meas hs, Measure.compProd_apply hs, hfst_g,
    MeasureTheory.lintegral_map (Kernel.measurable_kernel_prodMk_left hs) (hfst_meas.comp hg_meas),
    ← lintegral_indicator_one (hs.preimage hg_meas),
    MeasureTheory.lintegral_prod _ ((measurable_one.indicator (hs.preimage hg_meas)).aemeasurable),
    MeasureTheory.lintegral_prod _ hrhs_meas]
  have hsymm_lhs : ∫⁻ p : EuclideanSpace ℝ R × (T i → EuclideanSpace ℝ R),
        ∫⁻ b₀ : ℝ, (g ⁻¹' s).indicator 1 (p, b₀) ∂μ_b ∂(π_u.prod ν_ε) =
      ∫⁻ b₀ : ℝ, ∫⁻ p : EuclideanSpace ℝ R × (T i → EuclideanSpace ℝ R),
        (g ⁻¹' s).indicator 1 (p, b₀) ∂(π_u.prod ν_ε) ∂μ_b :=
    MeasureTheory.lintegral_lintegral_swap
      ((measurable_one.indicator (hs.preimage hg_meas)).aemeasurable)
  have hsymm_rhs : ∫⁻ p : EuclideanSpace ℝ R × (T i → EuclideanSpace ℝ R),
        ∫⁻ b₀ : ℝ, posteriorDeviationKernelJoint W ρ τ_u σ B (X i) ((Prod.fst ∘ g) (p, b₀))
          (Prod.mk ((Prod.fst ∘ g) (p, b₀)) ⁻¹' s) ∂μ_b ∂(π_u.prod ν_ε) =
      ∫⁻ b₀ : ℝ, ∫⁻ p : EuclideanSpace ℝ R × (T i → EuclideanSpace ℝ R),
        posteriorDeviationKernelJoint W ρ τ_u σ B (X i) ((Prod.fst ∘ g) (p, b₀))
          (Prod.mk ((Prod.fst ∘ g) (p, b₀)) ⁻¹' s) ∂(π_u.prod ν_ε) ∂μ_b :=
    MeasureTheory.lintegral_lintegral_swap hrhs_meas
  rw [hsymm_lhs, hsymm_rhs]
  dsimp only [Function.comp_apply]
  refine lintegral_congr fun b₀ ↦ ?_
  let f_b : EuclideanSpace ℝ R × (T i → EuclideanSpace ℝ R) →
      (T i → EuclideanSpace ℝ R) × EuclideanSpace ℝ R :=
    fun p ↦ (fun t ↦ normativeVectorMean B (X i t) + b₀ • onesVec R + p.1 + p.2 t, p.1)
  have hf_b_meas : Measurable f_b :=
    (measurable_pi_iff.mpr fun t ↦
      (measurable_const.add measurable_fst).add
        ((measurable_pi_apply t).comp measurable_snd)).prodMk
      measurable_fst
  let s_b : Set ((T i → EuclideanSpace ℝ R) × EuclideanSpace ℝ R) :=
    {q | ((q.1, b₀), q.2) ∈ s}
  have hs_b : MeasurableSet s_b :=
    hs.preimage ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
  have hlhs_b : ∫⁻ p : EuclideanSpace ℝ R × (T i → EuclideanSpace ℝ R),
        (g ⁻¹' s).indicator 1 (p, b₀) ∂(π_u.prod ν_ε) =
      ((π_u ⊗ₘ visitLikelihoodKernel σ B (X i) b₀).map Prod.swap) s_b := by
    have hmap_swap : (π_u ⊗ₘ visitLikelihoodKernel σ B (X i) b₀).map Prod.swap =
        (π_u.prod ν_ε).map f_b := by
      ext A hA
      rw [Measure.map_apply measurable_swap hA, Measure.map_apply hf_b_meas hA,
        Measure.compProd_apply (measurable_swap hA),
        ← lintegral_indicator_one (hA.preimage hf_b_meas),
        MeasureTheory.lintegral_prod _
          ((measurable_one.indicator (hA.preimage hf_b_meas)).aemeasurable)]
      congr 1
      ext u_val
      have hm_u : Measurable (fun (ε_val : T i → EuclideanSpace ℝ R) (t : T i) ↦
          normativeVectorMean B (X i t) + b₀ • onesVec R + u_val + ε_val t) :=
        measurable_pi_iff.mpr fun t ↦ measurable_const.add (measurable_pi_apply t)
      rw [visitLikelihoodKernel_apply, visitLikelihood_eq_map σ B (X i) b₀ u_val,
        Measure.map_apply hm_u (measurable_prodMk_left (measurable_swap hA)),
        ← lintegral_indicator_one ((measurable_prodMk_left (measurable_swap hA)).preimage hm_u)]
      congr 1
    rw [hmap_swap, Measure.map_apply hf_b_meas hs_b,
      ← lintegral_indicator_one (hs_b.preimage hf_b_meas)]
    congr 1
  have hrhs_b : ∫⁻ p : EuclideanSpace ℝ R × (T i → EuclideanSpace ℝ R),
        posteriorDeviationKernelJoint W ρ τ_u σ B (X i) (g (p, b₀)).1
          (Prod.mk (g (p, b₀)).1 ⁻¹' s) ∂(π_u.prod ν_ε) =
      (((visitLikelihoodKernel σ B (X i) b₀) ∘ₘ π_u) ⊗ₘ
        posteriorDeviationKernel W ρ τ_u σ B (X i) b₀) s_b := by
    have hmarg_b : (visitLikelihoodKernel σ B (X i) b₀) ∘ₘ π_u =
        (π_u.prod ν_ε).map (Prod.fst ∘ f_b) := by
      have hfst_swap : ((π_u ⊗ₘ visitLikelihoodKernel σ B (X i) b₀).map Prod.swap).fst =
          (π_u ⊗ₘ visitLikelihoodKernel σ B (X i) b₀).snd :=
        Measure.fst_map_swap
      rw [← Measure.snd_compProd, ← hfst_swap]
      ext A hA
      have hfstA : MeasurableSet
          (Prod.fst ⁻¹' A : Set ((T i → EuclideanSpace ℝ R) × EuclideanSpace ℝ R)) :=
        measurable_fst hA
      rw [Measure.fst_apply hA, Measure.map_apply (measurable_fst.comp hf_b_meas) hA,
        Measure.map_apply measurable_swap hfstA,
        Measure.compProd_apply (measurable_swap hfstA),
        ← lintegral_indicator_one (hA.preimage (measurable_fst.comp hf_b_meas)),
        MeasureTheory.lintegral_prod _
          ((measurable_one.indicator (hA.preimage (measurable_fst.comp hf_b_meas))).aemeasurable)]
      refine lintegral_congr fun u_val ↦ ?_
      have hm_u : Measurable (fun (ε_val : T i → EuclideanSpace ℝ R) (t : T i) ↦
          normativeVectorMean B (X i t) + b₀ • onesVec R + u_val + ε_val t) :=
        measurable_pi_iff.mpr fun t ↦ measurable_const.add (measurable_pi_apply t)
      rw [visitLikelihoodKernel_apply, visitLikelihood_eq_map σ B (X i) b₀ u_val,
        Measure.map_apply hm_u (measurable_prodMk_left (measurable_swap hfstA)),
        ← lintegral_indicator_one ((measurable_prodMk_left (measurable_swap hfstA)).preimage hm_u)]
      congr 1
    rw [Measure.compProd_apply hs_b, hmarg_b,
      MeasureTheory.lintegral_map (Kernel.measurable_kernel_prodMk_left hs_b)
        (measurable_fst.comp hf_b_meas)]
    dsimp only [Function.comp_apply]
    congr 1
  rw [hlhs_b, hrhs_b,
    compProd_posteriorDeviation_eq_map_swap hModel.posDef_precision hτ hσ B (X i) b₀]

end Proposition2

/-! ### Posterior shrinkage, zero-visit limit, and abnormal-signal shift -/

section ShrinkageAndShift

variable {P_cov R V : Type*} [Fintype R] [DecidableEq R]

/-- Precision increases monotonically with visit count: for `T₁ ≤ T₂`,
$\bm{x}^\top (\tau_u^{-2} \bm{Q}(\rho) + T_1 \sigma^{-2} \bm{I}_R) \bm{x}
  \le \bm{x}^\top (\tau_u^{-2} \bm{Q}(\rho) + T_2 \sigma^{-2} \bm{I}_R) \bm{x}$. -/
theorem dotProduct_posteriorPrecision_mono (W : Matrix R R ℝ) (ρ τ_u σ : ℝ)
    {T₁ T₂ : ℕ} (hT : T₁ ≤ T₂) (x : R → ℝ) :
    x ⬝ᵥ (posteriorPrecision W ρ τ_u σ T₁ *ᵥ x) ≤
      x ⬝ᵥ (posteriorPrecision W ρ τ_u σ T₂ *ᵥ x) := by
  have h1 : x ⬝ᵥ (posteriorPrecision W ρ τ_u σ T₁ *ᵥ x) =
      (τ_u ^ 2)⁻¹ * (x ⬝ᵥ (carPrecision W ρ *ᵥ x)) +
        ((T₁ : ℝ) * (σ ^ 2)⁻¹) * (x ⬝ᵥ x) := by
    simp only [posteriorPrecision_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_add, dotProduct_smul, smul_eq_mul]
  have h2 : x ⬝ᵥ (posteriorPrecision W ρ τ_u σ T₂ *ᵥ x) =
      (τ_u ^ 2)⁻¹ * (x ⬝ᵥ (carPrecision W ρ *ᵥ x)) +
        ((T₂ : ℝ) * (σ ^ 2)⁻¹) * (x ⬝ᵥ x) := by
    simp only [posteriorPrecision_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_add, dotProduct_smul, smul_eq_mul]
  rw [h1, h2]
  have hT_real : (T₁ : ℝ) ≤ (T₂ : ℝ) := Nat.cast_le.mpr hT
  have hxx : 0 ≤ x ⬝ᵥ x := dotProduct_self_star_nonneg x
  have hdiff : 0 ≤ ((T₂ : ℝ) - (T₁ : ℝ)) * (σ ^ 2)⁻¹ * (x ⬝ᵥ x) :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hT_real) (inv_nonneg.mpr (sq_nonneg σ))) hxx
  linarith

/-- At zero visits ($T_i = 0$), the posterior precision reduces to the prior precision
$\tau_u^{-2} \bm{Q}(\rho)$. -/
@[simp]
theorem posteriorPrecision_zero (W : Matrix R R ℝ) (ρ τ_u σ : ℝ) :
    posteriorPrecision W ρ τ_u σ 0 = (τ_u ^ 2)⁻¹ • carPrecision W ρ := by
  simp [posteriorPrecision_def]

/-- At zero visits ($T_i = 0$), the posterior covariance reduces to the prior covariance
$\tau_u^2 \bm{Q}(\rho)^{-1}$. -/
theorem posteriorCov_zero {W : Matrix R R ℝ} {ρ τ_u : ℝ} (hQ : (carPrecision W ρ).PosDef)
    (hτ : τ_u ≠ 0) (σ : ℝ) :
    posteriorCov W ρ τ_u σ 0 = τ_u ^ 2 • (carPrecision W ρ)⁻¹ := by
  rw [posteriorCov_def, posteriorPrecision_zero]
  have hQunit : IsUnit (carPrecision W ρ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hQ.isUnit
  have hτ2 : (τ_u ^ 2)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero 2 hτ)
  let _ := invertibleOfNonzero hτ2
  rw [Matrix.inv_smul _ _ hQunit, invOf_eq_inv, inv_inv]

/-- With an empty visit schedule, the residualized posterior mean vanishes identically. -/
@[simp]
theorem posteriorMeanResidual_isEmpty [Fintype V] [IsEmpty V] (W : Matrix R R ℝ) (ρ τ_u σ : ℝ)
    (Y_tilde : V → EuclideanSpace ℝ R) :
    posteriorMeanResidual W ρ τ_u σ Y_tilde = 0 := by
  simp [posteriorMeanResidual_def]

/-- With an empty visit schedule, the posterior mean vanishes identically. -/
@[simp]
theorem posteriorMean_isEmpty [Fintype P_cov] [Fintype V] [IsEmpty V] (W : Matrix R R ℝ)
    (ρ τ_u σ : ℝ) (B : Matrix P_cov R ℝ) (X_i : V → P_cov → ℝ) (b_i : ℝ)
    (Y_i : V → EuclideanSpace ℝ R) :
    posteriorMean W ρ τ_u σ B X_i b_i Y_i = 0 :=
  posteriorMeanResidual_isEmpty W ρ τ_u σ _

/-- Shifting every visit observation $\bm{Y}_{it}$ by an abnormal signal $\bm{\delta}$ shifts the
posterior mean $\bm{m}_i$ by $(T_i \sigma^{-2}) \bm{S}_i \bm{\delta}$. -/
theorem posteriorMean_abnormalVectorResponse [Fintype P_cov] [Fintype V] (W : Matrix R R ℝ)
    (ρ τ_u σ : ℝ) (B : Matrix P_cov R ℝ) (X_i : V → P_cov → ℝ) (b_i : ℝ)
    (Y_i : V → EuclideanSpace ℝ R) (δ : EuclideanSpace ℝ R) :
    posteriorMean W ρ τ_u σ B X_i b_i (fun t ↦ abnormalVectorResponse (Y_i t) δ) =
      posteriorMean W ρ τ_u σ B X_i b_i Y_i +
        ((Fintype.card V : ℝ) * (σ ^ 2)⁻¹) •
          (posteriorCov W ρ τ_u σ (Fintype.card V)).toEuclideanLin δ := by
  have hres : ∀ t : V,
      residualizedVisit B (X_i t) b_i (abnormalVectorResponse (Y_i t) δ) =
        residualizedVisit B (X_i t) b_i (Y_i t) + δ := by
    intro t
    ext r
    simp only [residualizedVisit_apply, abnormalVectorResponse_apply, abnormalResponse_apply,
      PiLp.add_apply]
    ring
  calc
    posteriorMean W ρ τ_u σ B X_i b_i (fun t ↦ abnormalVectorResponse (Y_i t) δ)
      = (posteriorCov W ρ τ_u σ (Fintype.card V)).toEuclideanLin
          ((σ ^ 2)⁻¹ • ∑ t : V, (residualizedVisit B (X_i t) b_i (Y_i t) + δ)) := by
        simp only [posteriorMean_def, posteriorMeanResidual_def, hres]
    _ = (posteriorCov W ρ τ_u σ (Fintype.card V)).toEuclideanLin
          ((σ ^ 2)⁻¹ • ∑ t : V, residualizedVisit B (X_i t) b_i (Y_i t)) +
        ((Fintype.card V : ℝ) * (σ ^ 2)⁻¹) •
          (posteriorCov W ρ τ_u σ (Fintype.card V)).toEuclideanLin δ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_add, map_add,
          map_smul, ← Nat.cast_smul_eq_nsmul ℝ (Fintype.card V) δ, smul_smul,
          mul_comm (σ ^ 2)⁻¹ (Fintype.card V : ℝ), map_smul]
    _ = posteriorMean W ρ τ_u σ B X_i b_i Y_i +
        ((Fintype.card V : ℝ) * (σ ^ 2)⁻¹) •
          (posteriorCov W ρ τ_u σ (Fintype.card V)).toEuclideanLin δ := rfl

end ShrinkageAndShift

end Papers.arxiv_2605_14565
