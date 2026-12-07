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

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2605_09545.FisherInformation

import PaperLib.Analysis.Matrix.Loewner.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Topology.Instances.Matrix

/-!
# Ridge Perturbation and Least-Squares MSE Stability (`arXiv:2605.09545`, Section 5.1)

Formalization of the ridge estimator perturbation bound, ordinary least-squares fixed-design and
conditional-expectation MSE bounds, scope-boundary witness, and combined `N = 4` non-vacuity
witness from Section 5.1 ("Finite-sample regression stability", lines 292–318) of Yue Wu,
*Diagnostic Certificates of Data Quality and Regression Identifiability for Koopman
Identification* (`main.tex`, `arXiv:2605.09545`), proved under
standard Lean axioms:

1. **Ridge perturbation bound** (Eqs. (21)–(22), lines 292–304): `ridgeEstimator`,
   `ridgeEstimator_sub_target_frobenius_le`, and
   `ridgeEstimator_sub_target_activeStdMatrix_edmdc_le`.
2. **Least-squares MSE bounds** (Eq. (23), lines 305–316): `olsEstimator`,
   `olsEstimator_eq_olsTarget`, `pairwise_uncorrelated_of_iIndepFun_zero_mean`,
   `row_sq_integral_le_of_cov_le`, `condExp_row_sq_le_of_condCov_le`, fixed-design bounds
   (`integral_olsEstimator_mse_le`, `integral_olsEstimator_activeStdMatrix_edmdc_mse_le`,
   `integral_olsEstimator_activeStdMatrix_edmdc_mse_le_of_iIndepFun`), and conditional-expectation
   bounds (`condExp_olsEstimator_mse_le_of_condMoments`, `condExp_olsEstimator_mse_le`,
   `condExp_olsEstimator_mse_le_comap`, `stdSubmatrix`,
   `condExp_olsEstimator_activeStdMatrix_edmdc_mse_le`).
3. **Scope-boundary and `N = 4` non-vacuity witnesses** (line 317 and Eqs. (18)–(23)):
   `section51_boundary_witness` and `section51_nonvacuity_witness`.

## Main declarations

* `Papers.arxiv_2605_09545.ridgeEstimator`,
  `Papers.arxiv_2605_09545.ridgeEstimator_sub_target_frobenius_le`,
  `Papers.arxiv_2605_09545.ridgeEstimator_sub_target_activeStdMatrix_edmdc_le`
* `Papers.arxiv_2605_09545.olsEstimator`, `Papers.arxiv_2605_09545.olsEstimator_eq_olsTarget`,
  `Papers.arxiv_2605_09545.integral_olsEstimator_mse_le`,
  `Papers.arxiv_2605_09545.integral_olsEstimator_activeStdMatrix_edmdc_mse_le`,
  `Papers.arxiv_2605_09545.integral_olsEstimator_activeStdMatrix_edmdc_mse_le_of_iIndepFun`
* `Papers.arxiv_2605_09545.condExp_olsEstimator_mse_le_of_condMoments`,
  `Papers.arxiv_2605_09545.condExp_olsEstimator_mse_le`,
  `Papers.arxiv_2605_09545.condExp_olsEstimator_mse_le_comap`,
  `Papers.arxiv_2605_09545.stdSubmatrix`,
  `Papers.arxiv_2605_09545.condExp_olsEstimator_activeStdMatrix_edmdc_mse_le`
* `Papers.arxiv_2605_09545.section51_boundary_witness`,
  `Papers.arxiv_2605_09545.section51_nonvacuity_witness`

## Source correspondence

* `main.tex`, Section 5.1 (lines 292–318).

## Formalization Notes

None in Equations (21)–(23); uses the noiseless projection target `olsTarget` and orthogonal
residual `projResidual` established in `Papers.arxiv_2605_09545.ProjectionTarget`.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_09545

open Finset MeasureTheory ProbabilityTheory
open scoped Matrix MatrixOrder RealInnerProductSpace

/-! ### 1. Ridge Estimator Perturbation Bound -/

section RidgeEstimator

open scoped Matrix.Norms.Frobenius

/-- Ridge-regularized EDMDc estimator `(PhiBarᵀ * PhiBar + lam • 1)⁻¹ * (PhiBarᵀ * Ybar)`. -/
def ridgeEstimator {N : ℕ} {p q : Type*} [Fintype p] [DecidableEq p]
    (lam : ℝ) (PhiBar : Matrix (Fin N) p ℝ) (Ybar : Matrix (Fin N) q ℝ) : Matrix p q ℝ :=
  (PhiBarᵀ * PhiBar + lam • (1 : Matrix p p ℝ))⁻¹ * (PhiBarᵀ * Ybar)

/-- Definitional unfolding of `ridgeEstimator`. -/
lemma ridgeEstimator_def {N : ℕ} {p q : Type*} [Fintype p] [DecidableEq p]
    (lam : ℝ) (PhiBar : Matrix (Fin N) p ℝ) (Ybar : Matrix (Fin N) q ℝ) :
    ridgeEstimator lam PhiBar Ybar =
      (PhiBarᵀ * PhiBar + lam • (1 : Matrix p p ℝ))⁻¹ * (PhiBarᵀ * Ybar) := by rfl

private lemma inv_smul_one_eq {q : Type*} [Fintype q] [DecidableEq q] {c : ℝ} (hc : c ≠ 0) :
    (c • (1 : Matrix q q ℝ))⁻¹ = c⁻¹ • (1 : Matrix q q ℝ) := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hc, one_smul]

private lemma posDef_of_le_smul_one {p : Type*} [DecidableEq p] {H : Matrix p p ℝ} {c : ℝ}
    (hc : 0 < c) (hH : c • (1 : Matrix p p ℝ) ≤ H) : H.PosDef := by
  simpa only [add_sub_cancel] using
    (Matrix.PosDef.one.smul hc).add_posSemidef (Matrix.le_iff.mp hH)

private lemma frobenius_norm_sq_eq_sum_cols {p q : Type*} [Fintype p] [Fintype q]
    (M : Matrix p q ℝ) : ‖M‖ ^ 2 = ∑ j : q, ∑ i : p, M i j ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity), Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, Real.rpow_two, sq_abs]

private lemma frobenius_norm_inv_mul_le {p q : Type*} [Fintype p] [DecidableEq p] [Fintype q]
    {H : Matrix p p ℝ} {c : ℝ} (hc : 0 < c) (hH_ge : c • (1 : Matrix p p ℝ) ≤ H)
    (B : Matrix p q ℝ) : ‖H⁻¹ * B‖ ≤ ‖B‖ / c := by
  have hH_pd := posDef_of_le_smul_one hc hH_ge
  have hcol (v : p → ℝ) : ∑ i : p, (H⁻¹ *ᵥ v) i ^ 2 ≤ (∑ i : p, v i ^ 2) / c ^ 2 := by
    let w : p → ℝ := H⁻¹ *ᵥ v
    have hHw : H *ᵥ w = v := by
      dsimp only [w]; rw [Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hH_pd.det_pos.ne'), Matrix.one_mulVec]
    have hquad := (Matrix.le_iff.mp hH_ge).re_dotProduct_nonneg w
    simp only [RCLike.re_to_real, star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, hHw, dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg] at hquad
    have hcs : (w ⬝ᵥ v) ^ 2 ≤ (w ⬝ᵥ w) * (v ⬝ᵥ v) := by
      simpa only [dotProduct, ← sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w v
    have hww : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    have hvv : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    have hsq : c ^ 2 * (w ⬝ᵥ w) ^ 2 ≤ (w ⬝ᵥ w) * (v ⬝ᵥ v) :=
      (show c ^ 2 * (w ⬝ᵥ w) ^ 2 = (c * (w ⬝ᵥ w)) ^ 2 by ring).symm ▸
        (pow_le_pow_left₀ (mul_nonneg hc.le hww) hquad 2).trans hcs
    have hdot : w ⬝ᵥ w ≤ v ⬝ᵥ v / c ^ 2 := by
      rcases eq_or_lt_of_le hww with hw0 | hwpos
      · rw [← hw0]; exact div_nonneg hvv (sq_nonneg c)
      · exact (le_div_iff₀ (pow_pos hc 2)).mpr (by nlinarith)
    simpa only [w, dotProduct, sq] using hdot
  have hnorm_sq : ‖H⁻¹ * B‖ ^ 2 ≤ (‖B‖ / c) ^ 2 := by
    rw [frobenius_norm_sq_eq_sum_cols, div_pow, frobenius_norm_sq_eq_sum_cols, Finset.sum_div]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    simp_rw [show ∀ i : p, (H⁻¹ * B) i j = (H⁻¹ *ᵥ fun r ↦ B r j) i from
      fun i ↦ by simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]]
    exact hcol (fun i ↦ B i j)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hnorm_sq

/-- Deterministic Frobenius perturbation bound for `ridgeEstimator`: under
`Ybar = PhiBar * Kstar + RN + E` with `PhiBarᵀ * RN = 0`, `[Nonempty p]`, and
`0 < (PhiBarᵀ * PhiBar).lambdaMin + lam`,
`‖ridgeEstimator lam PhiBar Ybar - Kstar‖_F ≤
  (‖PhiBarᵀ * E‖_F + |lam| * ‖Kstar‖_F) / ((PhiBarᵀ * PhiBar).lambdaMin + lam)`. -/
theorem ridgeEstimator_sub_target_frobenius_le {N : ℕ} {p q : Type*} [Fintype p] [DecidableEq p]
    [Nonempty p] [Fintype q] (lam : ℝ) (PhiBar : Matrix (Fin N) p ℝ)
    {Ybar RN E : Matrix (Fin N) q ℝ} {Kstar : Matrix p q ℝ}
    (hdecomp : Ybar = PhiBar * Kstar + RN + E) (hRN : PhiBarᵀ * RN = 0)
    (hc : 0 < (PhiBarᵀ * PhiBar).lambdaMin + lam) :
    ‖ridgeEstimator lam PhiBar Ybar - Kstar‖ ≤
      (‖PhiBarᵀ * E‖ + |lam| * ‖Kstar‖) / ((PhiBarᵀ * PhiBar).lambdaMin + lam) := by
  let G := PhiBarᵀ * PhiBar; let H := G + lam • (1 : Matrix p p ℝ)
  have hG_symm : G.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hH_ge : (G.lambdaMin + lam) • (1 : Matrix p p ℝ) ≤ H := by
    rw [add_smul]; exact add_le_add_left ((hG_symm.le_lambdaMin_iff_smul_one_le _).mp le_rfl) _
  have hH_pd := posDef_of_le_smul_one hc hH_ge
  have hdiff_eq : ridgeEstimator lam PhiBar Ybar - Kstar = H⁻¹ * (PhiBarᵀ * E - lam • Kstar) := by
    have hPhiY : PhiBarᵀ * Ybar = G * Kstar + PhiBarᵀ * E := by
      rw [hdecomp, Matrix.mul_add, Matrix.mul_add, hRN, add_zero, ← Matrix.mul_assoc PhiBarᵀ]
    have h1 : H * (ridgeEstimator lam PhiBar Ybar - Kstar) = PhiBarᵀ * E - lam • Kstar :=
      calc H * (ridgeEstimator lam PhiBar Ybar - Kstar)
          = (H * H⁻¹) * (PhiBarᵀ * Ybar) - H * Kstar := by
              rw [Matrix.mul_sub, ridgeEstimator_def, ← Matrix.mul_assoc]
        _ = (G * Kstar + PhiBarᵀ * E) - (G * Kstar + lam • Kstar) := by
              rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hH_pd.det_pos.ne'),
                Matrix.one_mul, hPhiY]
              simp only [H, G, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul]
        _ = PhiBarᵀ * E - lam • Kstar := by abel
    have h := congrArg (H⁻¹ * ·) h1
    rwa [← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hH_pd.det_pos.ne'), Matrix.one_mul] at h
  rw [hdiff_eq]
  refine (frobenius_norm_inv_mul_le hc hH_ge _).trans (div_le_div_of_nonneg_right ?_ hc.le)
  calc ‖PhiBarᵀ * E - lam • Kstar‖ ≤ ‖PhiBarᵀ * E‖ + ‖lam • Kstar‖ := norm_sub_le _ _
    _ = ‖PhiBarᵀ * E‖ + |lam| * ‖Kstar‖ := by rw [norm_smul, Real.norm_eq_abs]

/-- Ridge estimator Frobenius perturbation bound specialized to active standardized EDMDc
coordinates with `0 ≤ lam`. -/
theorem ridgeEstimator_sub_target_activeStdMatrix_edmdc_le {N nx dPsi nu : ℕ} {q : Type*}
    [Fintype q] (ψ : (Fin nx → ℝ) → (Fin dPsi → ℝ)) (X : Matrix (Fin N) (Fin nx) ℝ)
    (U : Matrix (Fin N) (Fin nu) ℝ) (θ : ℝ)
    (hne : (activeCols (edmdcDesignMatrix ψ X U) θ).Nonempty)
    {lam : ℝ} (hlam : 0 ≤ lam) {Ybar RN E : Matrix (Fin N) q ℝ}
    {Kstar : Matrix {j : Fin dPsi ⊕ Fin nu // j ∈ activeCols (edmdcDesignMatrix ψ X U) θ} q ℝ}
    (hdecomp : Ybar = activeStdMatrix (edmdcDesignMatrix ψ X U) θ * Kstar + RN + E)
    (hRN : (activeStdMatrix (edmdcDesignMatrix ψ X U) θ)ᵀ * RN = 0)
    (hpos : 0 < (N : ℝ) * regIsotropy ψ X U θ + lam) :
    ‖ridgeEstimator lam (activeStdMatrix (edmdcDesignMatrix ψ X U) θ) Ybar - Kstar‖ ≤
      (‖(activeStdMatrix (edmdcDesignMatrix ψ X U) θ)ᵀ * E‖ + lam * ‖Kstar‖) /
        ((N : ℝ) * regIsotropy ψ X U θ + lam) := by
  obtain ⟨j₀, hj₀⟩ := hne
  have : Nonempty {j : Fin dPsi ⊕ Fin nu // j ∈ activeCols (edmdcDesignMatrix ψ X U) θ} :=
    ⟨⟨j₀, hj₀⟩⟩
  have hlam_eq : ((activeStdMatrix (edmdcDesignMatrix ψ X U) θ)ᵀ *
      activeStdMatrix (edmdcDesignMatrix ψ X U) θ).lambdaMin = (N : ℝ) * regIsotropy ψ X U θ := by
    rw [lambdaMin_transpose_mul_activeStdMatrix, ← regIsotropy_def]
  have hb := ridgeEstimator_sub_target_frobenius_le lam
    (activeStdMatrix (edmdcDesignMatrix ψ X U) θ) hdecomp hRN (by rwa [hlam_eq])
  rwa [hlam_eq, abs_of_nonneg hlam] at hb

end RidgeEstimator

/-! ### 2. Least-Squares MSE Bounds (Fixed-Design and Conditional Expectation) -/

section LeastSquaresMSE

open scoped Matrix.Norms.Frobenius

/-- Ordinary least-squares estimator `ridgeEstimator 0 PhiBar Ybar`. -/
def olsEstimator {N : ℕ} {p q : Type*} [Fintype p] [DecidableEq p]
    (PhiBar : Matrix (Fin N) p ℝ) (Ybar : Matrix (Fin N) q ℝ) : Matrix p q ℝ :=
  ridgeEstimator 0 PhiBar Ybar

/-- Definitional unfolding of `olsEstimator`. -/
lemma olsEstimator_def {N : ℕ} {p q : Type*} [Fintype p] [DecidableEq p]
    (PhiBar : Matrix (Fin N) p ℝ) (Ybar : Matrix (Fin N) q ℝ) :
    olsEstimator PhiBar Ybar = ridgeEstimator 0 PhiBar Ybar := by rfl

/-- `olsEstimator PhiBar Ybar` agrees with `olsTarget PhiBar Ybar`. -/
theorem olsEstimator_eq_olsTarget {N : ℕ} {p q : Type*} [Fintype p] [DecidableEq p]
    (PhiBar : Matrix (Fin N) p ℝ) (Ybar : Matrix (Fin N) q ℝ) :
    olsEstimator PhiBar Ybar = olsTarget PhiBar Ybar := by
  rw [olsEstimator_def, ridgeEstimator_def, olsTarget_def, zero_smul, add_zero, Matrix.mul_assoc]

/-- Pairwise row independence plus zero coordinate means implies pairwise uncorrelatedness across
distinct rows: `∫ ω, E ω k₁ j * E ω k₂ j ∂μ = 0` for `k₁ ≠ k₂`. -/
theorem pairwise_uncorrelated_of_iIndepFun_zero_mean {N : ℕ} {q Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {E : Ω → Matrix (Fin N) q ℝ}
    (hInd : iIndepFun (fun (k : Fin N) (ω : Ω) ↦ E ω k) μ)
    (hMeas : ∀ k j, AEStronglyMeasurable (fun ω ↦ E ω k j) μ)
    (hMean : ∀ k j, ∫ ω, E ω k j ∂μ = 0) {k₁ k₂ : Fin N} (hk : k₁ ≠ k₂) (j : q) :
    ∫ ω, E ω k₁ j * E ω k₂ j ∂μ = 0 := by
  have h12 : IndepFun (fun ω ↦ E ω k₁ j) (fun ω ↦ E ω k₂ j) μ :=
    (hInd.indepFun hk).comp (measurable_pi_apply j) (measurable_pi_apply j)
  rw [h12.integral_fun_mul_eq_mul_integral (hMeas k₁ j) (hMeas k₂ j), hMean k₁ j, zero_mul]

/-- A quadratic row covariance bound `∫ (v ⬝ᵥ E ω k)^2 ∂μ ≤ σ^2 * (v ⬝ᵥ v)` implies the
coordinatewise second-moment bound `∫ (E ω k j)^2 ∂μ ≤ σ^2`. -/
theorem row_sq_integral_le_of_cov_le {N : ℕ} {q Ω : Type*} [Fintype q] [MeasurableSpace Ω]
    {μ : Measure Ω} {E : Ω → Matrix (Fin N) q ℝ} {σ : ℝ}
    (hCov : ∀ (k : Fin N) (v : q → ℝ), ∫ ω, (v ⬝ᵥ E ω k) ^ 2 ∂μ ≤ σ ^ 2 * (v ⬝ᵥ v))
    (k : Fin N) (j : q) : ∫ ω, (E ω k j) ^ 2 ∂μ ≤ σ ^ 2 := by
  classical
  simpa only [single_dotProduct, Pi.single_eq_same, one_mul, mul_one] using hCov k (Pi.single j 1)

/-- A conditional quadratic row covariance bound
`μ[fun ω ↦ (v ⬝ᵥ E ω k) ^ 2 | mPhi] ≤ᵐ[μ] fun _ ↦ σ ^ 2 * (v ⬝ᵥ v)` implies the coordinatewise
conditional second-moment bound `μ[fun ω ↦ (E ω k j) ^ 2 | mPhi] ≤ᵐ[μ] fun _ ↦ σ ^ 2`. -/
theorem condExp_row_sq_le_of_condCov_le {N : ℕ} {q Ω : Type*} [Fintype q]
    {mPhi m0 : MeasurableSpace Ω} {μ : Measure Ω} {E : Ω → Matrix (Fin N) q ℝ} {σ : ℝ}
    (hCondCov : ∀ (k : Fin N) (v : q → ℝ),
      μ[fun ω ↦ (v ⬝ᵥ E ω k) ^ 2 | mPhi] ≤ᵐ[μ] fun _ ↦ σ ^ 2 * (v ⬝ᵥ v))
    (k : Fin N) (j : q) : μ[fun ω ↦ (E ω k j) ^ 2 | mPhi] ≤ᵐ[μ] fun _ ↦ σ ^ 2 := by
  classical
  simpa only [single_dotProduct, Pi.single_eq_same, one_mul, mul_one] using
    hCondCov k (Pi.single j 1)

private lemma frobenius_norm_sq_mul_eq_sumProd {N : ℕ} {p q : Type*} [Fintype p] [Fintype q]
    (M : Matrix p (Fin N) ℝ) (E : Matrix (Fin N) q ℝ) :
    ‖M * E‖ ^ 2 = ∑ x : (q × p) × (Fin N × Fin N),
      (M x.1.2 x.2.1 * M x.1.2 x.2.2) * (E x.2.1 x.1.1 * E x.2.2 x.1.1) := by
  rw [frobenius_norm_sq_eq_sum_cols]; simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mul_apply, sq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k₂ _ ↦ by ring

section MSEHelpers

variable {N : ℕ} {p q : Type*} [Fintype p] [DecidableEq p] [Nonempty p]

private lemma posDef_gram_of_lambdaMin_pos (PhiBar : Matrix (Fin N) p ℝ)
    (hc : 0 < (PhiBarᵀ * PhiBar).lambdaMin) : (PhiBarᵀ * PhiBar).PosDef :=
  posDef_of_le_smul_one hc <|
    ((by rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose] :
      (PhiBarᵀ * PhiBar).IsSymm).le_lambdaMin_iff_smul_one_le _).mp le_rfl

private lemma olsEstimator_sub_eq_inv_mul_transpose_mul {PhiBar : Matrix (Fin N) p ℝ}
    {Ybar RN E : Matrix (Fin N) q ℝ} {Kstar : Matrix p q ℝ}
    (hdecomp : Ybar = PhiBar * Kstar + RN + E) (hRN : PhiBarᵀ * RN = 0)
    (hc : 0 < (PhiBarᵀ * PhiBar).lambdaMin) :
    olsEstimator PhiBar Ybar - Kstar = (PhiBarᵀ * PhiBar)⁻¹ * PhiBarᵀ * E := by
  let G := PhiBarᵀ * PhiBar; have hG_pd := posDef_gram_of_lambdaMin_pos PhiBar hc
  have hPhiY : PhiBarᵀ * Ybar = G * Kstar + PhiBarᵀ * E := by
    rw [hdecomp, Matrix.mul_add, Matrix.mul_add, hRN, add_zero, ← Matrix.mul_assoc PhiBarᵀ]
  calc olsEstimator PhiBar Ybar - Kstar
      = G⁻¹ * (PhiBarᵀ * Ybar) - Kstar := by
          rw [olsEstimator_eq_olsTarget, olsTarget_def, Matrix.mul_assoc]
    _ = (G⁻¹ * G) * Kstar + G⁻¹ * (PhiBarᵀ * E) - Kstar := by
          rw [hPhiY, Matrix.mul_add, ← Matrix.mul_assoc G⁻¹ G Kstar]
    _ = G⁻¹ * PhiBarᵀ * E := by
          rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hG_pd.det_pos.ne'),
            Matrix.one_mul, add_sub_cancel_left, Matrix.mul_assoc]

private lemma trace_inv_gram_le (PhiBar : Matrix (Fin N) p ℝ)
    (hc : 0 < (PhiBarᵀ * PhiBar).lambdaMin) :
    ((PhiBarᵀ * PhiBar)⁻¹).trace ≤ (Fintype.card p : ℝ) / (PhiBarᵀ * PhiBar).lambdaMin := by
  let G := PhiBarᵀ * PhiBar
  have hG_symm : G.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hinv_le : G⁻¹ ≤ G.lambdaMin⁻¹ • (1 : Matrix p p ℝ) := by
    have h := (Matrix.PosDef.one.smul hc).inv_le_inv
      ((hG_symm.le_lambdaMin_iff_smul_one_le _).mp le_rfl)
    rwa [inv_smul_one_eq hc.ne'] at h
  have hpsd : (G.lambdaMin⁻¹ • (1 : Matrix p p ℝ) - G⁻¹).PosSemidef := Matrix.le_iff.mp hinv_le
  calc G⁻¹.trace = ∑ i : p, G⁻¹ i i := rfl
    _ ≤ ∑ _i : p, G.lambdaMin⁻¹ := Finset.sum_le_sum fun i _ ↦ by
          simpa only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
            mul_one, sub_nonneg] using hpsd.diag_nonneg (i := i)
    _ = (Fintype.card p : ℝ) / G.lambdaMin := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, div_eq_mul_inv]

private lemma frobenius_norm_sq_pinv_eq_trace_inv (PhiBar : Matrix (Fin N) p ℝ)
    (hc : 0 < (PhiBarᵀ * PhiBar).lambdaMin) :
    ‖(PhiBarᵀ * PhiBar)⁻¹ * PhiBarᵀ‖ ^ 2 = ((PhiBarᵀ * PhiBar)⁻¹).trace := by
  let G := PhiBarᵀ * PhiBar; have hG_pd := posDef_gram_of_lambdaMin_pos PhiBar hc
  have hG_symm : G.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hMMT : (G⁻¹ * PhiBarᵀ) * (G⁻¹ * PhiBarᵀ)ᵀ = G⁻¹ := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, hG_symm.inv.eq, Matrix.mul_assoc,
      ← Matrix.mul_assoc PhiBarᵀ, show PhiBarᵀ * PhiBar = G from rfl,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hG_pd.det_pos.ne'), Matrix.mul_one]
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.trace_mul_comm, hMMT]

private lemma mse_sum_bound [Fintype q] (PhiBar : Matrix (Fin N) p ℝ)
    (hc : 0 < (PhiBarᵀ * PhiBar).lambdaMin) (c : Fin N → Fin N → q → ℝ) (σ : ℝ)
    (hUncorr : ∀ k₁ k₂ j, k₁ ≠ k₂ → c k₁ k₂ j = 0) (hVar : ∀ k j, c k k j ≤ σ ^ 2) :
    let M := (PhiBarᵀ * PhiBar)⁻¹ * PhiBarᵀ
    ∑ x : (q × p) × (Fin N × Fin N), (M x.1.2 x.2.1 * M x.1.2 x.2.2) * c x.2.1 x.2.2 x.1.1 ≤
      σ ^ 2 * (Fintype.card q : ℝ) * (Fintype.card p : ℝ) / (PhiBarᵀ * PhiBar).lambdaMin := by
  intro M; simp only [Fintype.sum_prod_type]
  have hcol (j : q) (i : p) :
      (∑ k₁ : Fin N, ∑ k₂ : Fin N, (M i k₁ * M i k₂) * c k₁ k₂ j) =
        ∑ k : Fin N, M i k ^ 2 * c k k j := by
    refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    rw [Finset.sum_eq_single k₁]
    · simp [sq]
    · intro k₂ _ hk; rw [hUncorr k₁ k₂ j hk.symm, mul_zero]
    · intro hmem; exact (hmem (Finset.mem_univ k₁)).elim
  simp_rw [hcol]
  calc ∑ j : q, ∑ i : p, ∑ k : Fin N, M i k ^ 2 * c k k j
      ≤ ∑ _j : q, ∑ i : p, ∑ k : Fin N, M i k ^ 2 * σ ^ 2 := Finset.sum_le_sum fun j _ ↦
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦
          mul_le_mul_of_nonneg_left (hVar k j) (sq_nonneg _)
    _ = σ ^ 2 * (Fintype.card q : ℝ) * ‖M‖ ^ 2 := by
        rw [frobenius_norm_sq_eq_sum_cols]; simp only [Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, ← Finset.sum_mul]; rw [Finset.sum_comm]; ring
    _ = σ ^ 2 * (Fintype.card q : ℝ) * ((PhiBarᵀ * PhiBar)⁻¹).trace := by
        rw [frobenius_norm_sq_pinv_eq_trace_inv PhiBar hc]
    _ ≤ σ ^ 2 * (Fintype.card q : ℝ) * ((Fintype.card p : ℝ) / (PhiBarᵀ * PhiBar).lambdaMin) :=
        mul_le_mul_of_nonneg_left (trace_inv_gram_le PhiBar hc)
          (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
    _ = σ ^ 2 * (Fintype.card q : ℝ) * (Fintype.card p : ℝ) /
          (PhiBarᵀ * PhiBar).lambdaMin := by ring

end MSEHelpers

/-- Fixed-design least-squares Frobenius MSE bound under pairwise uncorrelated noise rows and
coordinatewise second moments bounded by `σ ^ 2`. -/
theorem integral_olsEstimator_mse_le {N : ℕ} {p q Ω : Type*} [Fintype p] [DecidableEq p]
    [Nonempty p] [Fintype q] [MeasurableSpace Ω] {μ : Measure Ω} (PhiBar : Matrix (Fin N) p ℝ)
    {Ybar E : Ω → Matrix (Fin N) q ℝ} {RN : Matrix (Fin N) q ℝ} {Kstar : Matrix p q ℝ} (σ : ℝ)
    (hdecomp : ∀ ω, Ybar ω = PhiBar * Kstar + RN + E ω) (hRN : PhiBarᵀ * RN = 0)
    (hc : 0 < (PhiBarᵀ * PhiBar).lambdaMin)
    (hE_int : ∀ k₁ k₂ j, Integrable (fun ω ↦ E ω k₁ j * E ω k₂ j) μ)
    (hUncorr : ∀ k₁ k₂ j, k₁ ≠ k₂ → ∫ ω, E ω k₁ j * E ω k₂ j ∂μ = 0)
    (hVar : ∀ k j, ∫ ω, (E ω k j) ^ 2 ∂μ ≤ σ ^ 2) :
    ∫ ω, ‖olsEstimator PhiBar (Ybar ω) - Kstar‖ ^ 2 ∂μ ≤
      σ ^ 2 * (Fintype.card q : ℝ) * (Fintype.card p : ℝ) / (PhiBarᵀ * PhiBar).lambdaMin := by
  let M := (PhiBarᵀ * PhiBar)⁻¹ * PhiBarᵀ
  have hsub : ∀ ω, olsEstimator PhiBar (Ybar ω) - Kstar = M * E ω := fun ω ↦
    olsEstimator_sub_eq_inv_mul_transpose_mul (hdecomp ω) hRN hc
  simp_rw [hsub, frobenius_norm_sq_mul_eq_sumProd]
  rw [integral_finsetSum Finset.univ fun x _ ↦ (hE_int x.2.1 x.2.2 x.1.1).const_mul _]
  simp_rw [integral_const_mul]
  exact mse_sum_bound PhiBar hc (fun k₁ k₂ j ↦ ∫ ω, E ω k₁ j * E ω k₂ j ∂μ) σ hUncorr
    (fun k j ↦ by simpa only [← sq] using hVar k j)

/-- Fixed-design least-squares MSE bound specialized to active standardized EDMDc coordinates. -/
theorem integral_olsEstimator_activeStdMatrix_edmdc_mse_le {N nx dPsi nu : ℕ} {q Ω : Type*}
    [Fintype q] [MeasurableSpace Ω] {μ : Measure Ω} (ψ : (Fin nx → ℝ) → (Fin dPsi → ℝ))
    (X : Matrix (Fin N) (Fin nx) ℝ) (U : Matrix (Fin N) (Fin nu) ℝ) (θ : ℝ)
    (hne : (activeCols (edmdcDesignMatrix ψ X U) θ).Nonempty)
    {Ybar E : Ω → Matrix (Fin N) q ℝ} {RN : Matrix (Fin N) q ℝ}
    {Kstar : Matrix {j : Fin dPsi ⊕ Fin nu // j ∈ activeCols (edmdcDesignMatrix ψ X U) θ} q ℝ}
    (σ : ℝ) (hdecomp : ∀ ω,
      Ybar ω = activeStdMatrix (edmdcDesignMatrix ψ X U) θ * Kstar + RN + E ω)
    (hRN : (activeStdMatrix (edmdcDesignMatrix ψ X U) θ)ᵀ * RN = 0)
    (hN : 0 < N) (hreg : 0 < regIsotropy ψ X U θ)
    (hE_int : ∀ k₁ k₂ j, Integrable (fun ω ↦ E ω k₁ j * E ω k₂ j) μ)
    (hUncorr : ∀ k₁ k₂ j, k₁ ≠ k₂ → ∫ ω, E ω k₁ j * E ω k₂ j ∂μ = 0)
    (hVar : ∀ k j, ∫ ω, (E ω k j) ^ 2 ∂μ ≤ σ ^ 2) :
    ∫ ω, ‖olsEstimator (activeStdMatrix (edmdcDesignMatrix ψ X U) θ) (Ybar ω) - Kstar‖ ^ 2 ∂μ ≤
      σ ^ 2 * (Fintype.card q : ℝ) * (activeDim (edmdcDesignMatrix ψ X U) θ : ℝ) /
        ((N : ℝ) * regIsotropy ψ X U θ) := by
  obtain ⟨j₀, hj₀⟩ := hne
  have : Nonempty {j : Fin dPsi ⊕ Fin nu // j ∈ activeCols (edmdcDesignMatrix ψ X U) θ} :=
    ⟨⟨j₀, hj₀⟩⟩
  have hlam : ((activeStdMatrix (edmdcDesignMatrix ψ X U) θ)ᵀ *
      activeStdMatrix (edmdcDesignMatrix ψ X U) θ).lambdaMin = (N : ℝ) * regIsotropy ψ X U θ := by
    rw [lambdaMin_transpose_mul_activeStdMatrix, ← regIsotropy_def]
  have hb := integral_olsEstimator_mse_le (activeStdMatrix (edmdcDesignMatrix ψ X U) θ)
    σ hdecomp hRN (hlam ▸ mul_pos (Nat.cast_pos.mpr hN) hreg) hE_int hUncorr hVar
  rwa [hlam, Fintype.card_coe, ← activeDim_def] at hb

/-- Fixed-design active standardized EDMDc least-squares MSE bound under mutually independent,
zero-mean, square-integrable noise rows with quadratic covariance bounded by `σ ^ 2`. -/
theorem integral_olsEstimator_activeStdMatrix_edmdc_mse_le_of_iIndepFun {N nx dPsi nu : ℕ}
    {q Ω : Type*} [Fintype q] [MeasurableSpace Ω] {μ : Measure Ω}
    (ψ : (Fin nx → ℝ) → (Fin dPsi → ℝ)) (X : Matrix (Fin N) (Fin nx) ℝ)
    (U : Matrix (Fin N) (Fin nu) ℝ) (θ : ℝ)
    (hne : (activeCols (edmdcDesignMatrix ψ X U) θ).Nonempty)
    {Ybar E : Ω → Matrix (Fin N) q ℝ} {RN : Matrix (Fin N) q ℝ}
    {Kstar : Matrix {j : Fin dPsi ⊕ Fin nu // j ∈ activeCols (edmdcDesignMatrix ψ X U) θ} q ℝ}
    (σ : ℝ) (hdecomp : ∀ ω,
      Ybar ω = activeStdMatrix (edmdcDesignMatrix ψ X U) θ * Kstar + RN + E ω)
    (hRN : (activeStdMatrix (edmdcDesignMatrix ψ X U) θ)ᵀ * RN = 0) (hN : 0 < N)
    (hreg : 0 < regIsotropy ψ X U θ) (hE_memLp : ∀ k j, MemLp (fun ω ↦ E ω k j) 2 μ)
    (hInd : iIndepFun (fun (k : Fin N) (ω : Ω) ↦ E ω k) μ) (hMean : ∀ k j, ∫ ω, E ω k j ∂μ = 0)
    (hCov : ∀ (k : Fin N) (v : q → ℝ), ∫ ω, (v ⬝ᵥ E ω k) ^ 2 ∂μ ≤ σ ^ 2 * (v ⬝ᵥ v)) :
    ∫ ω, ‖olsEstimator (activeStdMatrix (edmdcDesignMatrix ψ X U) θ) (Ybar ω) - Kstar‖ ^ 2 ∂μ ≤
      σ ^ 2 * (Fintype.card q : ℝ) * (activeDim (edmdcDesignMatrix ψ X U) θ : ℝ) /
        ((N : ℝ) * regIsotropy ψ X U θ) := by
  exact integral_olsEstimator_activeStdMatrix_edmdc_mse_le ψ X U θ hne σ hdecomp hRN hN hreg
    (fun k₁ k₂ j ↦ (hE_memLp k₁ j).integrable_mul (hE_memLp k₂ j))
    (fun k₁ k₂ j hk ↦ pairwise_uncorrelated_of_iIndepFun_zero_mean hInd
      (fun k j ↦ (hE_memLp k j).aestronglyMeasurable) hMean hk j)
    (row_sq_integral_le_of_cov_le hCov)

private lemma condExp_ae_eq_integral_of_indep {Ω : Type*} {m m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hm : m ≤ m0) {g : Ω → ℝ}
    (hg_int : Integrable g μ) (hg_ind : Indep m (MeasurableSpace.comap g inferInstance) μ) :
    μ[g | m] =ᵐ[μ] fun _ ↦ ∫ ω, g ω ∂μ := by
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm hg_int
    (fun _ _ _ ↦ (integrable_const _).integrableOn) (fun s hs _ ↦ ?_)
    aestronglyMeasurable_const).symm
  simpa only [id_eq, setIntegral_const, smul_eq_mul] using
    (hg_ind.setIntegral_eq_mul hm hg_int.aemeasurable hs aestronglyMeasurable_id).symm

private lemma measurable_pinv_mul_transpose_mat (N : ℕ) (p : Type*) [Fintype p] [DecidableEq p] :
    Measurable (fun A : Matrix (Fin N) p ℝ ↦ (Aᵀ * A)⁻¹ * Aᵀ) := by
  have hT : Measurable (fun A : Matrix (Fin N) p ℝ ↦ Aᵀ) :=
    Matrix.measurable_iff.mpr fun _ _ ↦ Matrix.measurable_apply
  have hG : Measurable (fun A : Matrix (Fin N) p ℝ ↦ Aᵀ * A) :=
    Matrix.measurable_iff.mpr fun _ _ ↦ by
      simp only [Matrix.mul_apply]
      exact Finset.measurable_sum _ fun _ _ ↦ hT.eval_matrix.mul Matrix.measurable_apply
  have hinv := (TauCeti.measurable_matrix_inv : Measurable (fun G : Matrix p p ℝ ↦ G⁻¹)).comp hG
  exact Matrix.measurable_iff.mpr fun _ _ ↦ by
    simp only [Matrix.mul_apply]
    exact Finset.measurable_sum _ fun _ _ ↦ hinv.eval_matrix.mul hT.eval_matrix

private lemma eventuallyEq_finsetSum {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {s : Finset ι} {f g : ι → Ω → ℝ} (h : ∀ i ∈ s, f i =ᵐ[μ] g i) :
    (∑ i ∈ s, f i) =ᵐ[μ] ∑ i ∈ s, g i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s' ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s')).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- Conditional-expectation least-squares MSE bound under general conditional moment hypotheses
(`μ[E · k₁ j * E · k₂ j | mPhi] =ᵐ 0` for `k₁ ≠ k₂` and `μ[(E · k j)^2 | mPhi] ≤ᵐ σ^2`), without
requiring unconditional independence between `E` and `mPhi`. -/
theorem condExp_olsEstimator_mse_le_of_condMoments {N : ℕ} {p q Ω : Type*} [Fintype p]
    [DecidableEq p] [Nonempty p] [Fintype q] {mPhi _ : MeasurableSpace Ω}
    {μ : Measure Ω} {PhiBar : Ω → Matrix (Fin N) p ℝ} {Ybar E RN : Ω → Matrix (Fin N) q ℝ}
    {Kstar : Ω → Matrix p q ℝ} (σ : ℝ) (hPhi_meas : Measurable[mPhi] PhiBar)
    (hdecomp : ∀ᵐ ω ∂μ, Ybar ω = PhiBar ω * Kstar ω + RN ω + E ω)
    (hRN : ∀ᵐ ω ∂μ, (PhiBar ω)ᵀ * RN ω = 0)
    (hPhi_pos : ∀ᵐ ω ∂μ, 0 < ((PhiBar ω)ᵀ * PhiBar ω).lambdaMin)
    (hE_int : ∀ k₁ k₂ j, Integrable (fun ω ↦ E ω k₁ j * E ω k₂ j) μ)
    (hCross_int : ∀ i k₁ k₂ j, Integrable (fun ω ↦
      (((PhiBar ω)ᵀ * PhiBar ω)⁻¹ * (PhiBar ω)ᵀ) i k₁ *
        (((PhiBar ω)ᵀ * PhiBar ω)⁻¹ * (PhiBar ω)ᵀ) i k₂ * (E ω k₁ j * E ω k₂ j)) μ)
    (hCondUncorr : ∀ k₁ k₂ j, k₁ ≠ k₂ → μ[fun ω ↦ E ω k₁ j * E ω k₂ j | mPhi] =ᵐ[μ] 0)
    (hCondVar : ∀ k j, μ[fun ω ↦ (E ω k j) ^ 2 | mPhi] ≤ᵐ[μ] fun _ ↦ σ ^ 2) :
    μ[fun ω ↦ ‖olsEstimator (PhiBar ω) (Ybar ω) - Kstar ω‖ ^ 2 | mPhi] ≤ᵐ[μ]
      fun ω ↦ σ ^ 2 * (Fintype.card q : ℝ) * (Fintype.card p : ℝ) /
        ((PhiBar ω)ᵀ * PhiBar ω).lambdaMin := by
  let M : Ω → Matrix p (Fin N) ℝ := fun ω ↦ ((PhiBar ω)ᵀ * PhiBar ω)⁻¹ * (PhiBar ω)ᵀ
  have hM_meas : Measurable[mPhi] M := (measurable_pinv_mul_transpose_mat N p).comp hPhi_meas
  let F : (q × p) × (Fin N × Fin N) → Ω → ℝ := fun x ω ↦
    (M ω x.1.2 x.2.1 * M ω x.1.2 x.2.2) * (E ω x.2.1 x.1.1 * E ω x.2.2 x.1.1)
  have hsub_ae : (fun ω ↦ ‖olsEstimator (PhiBar ω) (Ybar ω) - Kstar ω‖ ^ 2) =ᵐ[μ]
      ∑ x : (q × p) × (Fin N × Fin N), F x := by
    filter_upwards [hdecomp, hRN, hPhi_pos] with ω hdec hrn hpos
    rw [olsEstimator_sub_eq_inv_mul_transpose_mul hdec hrn hpos,
      frobenius_norm_sq_mul_eq_sumProd, Finset.sum_apply]
  have hf_meas (i : p) (k₁ k₂ : Fin N) : Measurable[mPhi] (fun ω ↦ M ω i k₁ * M ω i k₂) :=
    ((Matrix.measurable_apply (i := i) (j := k₁)).comp hM_meas).mul
      ((Matrix.measurable_apply (i := i) (j := k₂)).comp hM_meas)
  have hfg_int (x : (q × p) × (Fin N × Fin N)) : Integrable (F x) μ :=
    hCross_int x.1.2 x.2.1 x.2.2 x.1.1
  have hterm (x : (q × p) × (Fin N × Fin N)) : μ[F x | mPhi] =ᵐ[μ] fun ω ↦
      (M ω x.1.2 x.2.1 * M ω x.1.2 x.2.2) *
        μ[fun ω' ↦ E ω' x.2.1 x.1.1 * E ω' x.2.2 x.1.1 | mPhi] ω := by
    have hF : F x = (fun ω ↦ M ω x.1.2 x.2.1 * M ω x.1.2 x.2.2) *
        (fun ω ↦ E ω x.2.1 x.1.1 * E ω x.2.2 x.1.1) := rfl
    have hpull := condExp_mul_of_stronglyMeasurable_left
      (hf_meas x.1.2 x.2.1 x.2.2).stronglyMeasurable (hfg_int x) (hE_int x.2.1 x.2.2 x.1.1)
    rw [hF]; filter_upwards [hpull] with ω hp; simpa only [Pi.mul_apply] using hp
  have hce_eq : μ[fun ω ↦ ‖olsEstimator (PhiBar ω) (Ybar ω) - Kstar ω‖ ^ 2 | mPhi] =ᵐ[μ]
      fun ω ↦ ∑ x : (q × p) × (Fin N × Fin N), (M ω x.1.2 x.2.1 * M ω x.1.2 x.2.2) *
        μ[fun ω' ↦ E ω' x.2.1 x.1.1 * E ω' x.2.2 x.1.1 | mPhi] ω := by
    refine (condExp_congr_ae hsub_ae).trans
      ((condExp_finsetSum (fun x _ ↦ hfg_int x) mPhi).trans ?_)
    have he := eventuallyEq_finsetSum (s := (Finset.univ : Finset ((q × p) × (Fin N × Fin N))))
      fun x _ ↦ hterm x
    filter_upwards [he] with ω hω; simpa only [Finset.sum_apply] using hω
  have hUncorr_ae : ∀ᵐ ω ∂μ, ∀ (k₁ k₂ : Fin N) (j : q), k₁ ≠ k₂ →
      μ[fun ω' ↦ E ω' k₁ j * E ω' k₂ j | mPhi] ω = 0 := by
    rw [ae_all_iff]; intro k₁; rw [ae_all_iff]; intro k₂; rw [ae_all_iff]; intro j
    by_cases hk : k₁ = k₂
    · exact Filter.Eventually.of_forall fun _ hne ↦ (hne hk).elim
    · exact (hCondUncorr k₁ k₂ j hk).mono fun _ h _ ↦ by simpa only [Pi.zero_apply] using h
  have hVar_ae : ∀ᵐ ω ∂μ, ∀ (k : Fin N) (j : q),
      μ[fun ω' ↦ E ω' k j * E ω' k j | mPhi] ω ≤ σ ^ 2 := by
    rw [ae_all_iff]; intro k; rw [ae_all_iff]; intro j
    have hsq_eq : (fun ω' ↦ E ω' k j * E ω' k j) = fun ω' ↦ (E ω' k j) ^ 2 :=
      funext fun _ ↦ (sq _).symm
    rw [hsq_eq]; exact (hCondVar k j).mono fun _ h ↦ h
  filter_upwards [hce_eq, hPhi_pos, hUncorr_ae, hVar_ae] with ω hω hpos hunc hvar
  rw [hω]
  exact mse_sum_bound (PhiBar ω) hpos
    (fun k₁ k₂ j ↦ μ[fun ω' ↦ E ω' k₁ j * E ω' k₂ j | mPhi] ω) σ hunc hvar

/-- Conditional-expectation least-squares MSE bound when `PhiBar` is `mPhi`-measurable
(`hmPhi : mPhi ≤ m0`) and noise `E` is independent of `mPhi` with pairwise uncorrelated rows and
entrywise second moments bounded by `σ ^ 2`. -/
theorem condExp_olsEstimator_mse_le {N : ℕ} {p q Ω : Type*} [Fintype p] [DecidableEq p]
    [Nonempty p] [Fintype q] {mPhi m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hmPhi : mPhi ≤ m0) {PhiBar : Ω → Matrix (Fin N) p ℝ}
    {Ybar E RN : Ω → Matrix (Fin N) q ℝ} {Kstar : Ω → Matrix p q ℝ} (σ : ℝ)
    (hPhi_meas : Measurable[mPhi] PhiBar)
    (hInd : Indep mPhi (MeasurableSpace.comap E inferInstance) μ)
    (hdecomp : ∀ᵐ ω ∂μ, Ybar ω = PhiBar ω * Kstar ω + RN ω + E ω)
    (hRN : ∀ᵐ ω ∂μ, (PhiBar ω)ᵀ * RN ω = 0)
    (hPhi_pos : ∀ᵐ ω ∂μ, 0 < ((PhiBar ω)ᵀ * PhiBar ω).lambdaMin)
    (hIntPhi : Integrable (fun ω ↦ ((PhiBar ω)ᵀ * PhiBar ω).lambdaMin⁻¹) μ)
    (hE_int : ∀ k₁ k₂ j, Integrable (fun ω ↦ E ω k₁ j * E ω k₂ j) μ)
    (hUncorr : ∀ k₁ k₂ j, k₁ ≠ k₂ → ∫ ω, E ω k₁ j * E ω k₂ j ∂μ = 0)
    (hVar : ∀ k j, ∫ ω, (E ω k j) ^ 2 ∂μ ≤ σ ^ 2) :
    μ[fun ω ↦ ‖olsEstimator (PhiBar ω) (Ybar ω) - Kstar ω‖ ^ 2 | mPhi] ≤ᵐ[μ]
      fun ω ↦ σ ^ 2 * (Fintype.card q : ℝ) * (Fintype.card p : ℝ) /
        ((PhiBar ω)ᵀ * PhiBar ω).lambdaMin := by
  let M : Ω → Matrix p (Fin N) ℝ := fun ω ↦ ((PhiBar ω)ᵀ * PhiBar ω)⁻¹ * (PhiBar ω)ᵀ
  have hM_meas : Measurable[mPhi] M := (measurable_pinv_mul_transpose_mat N p).comp hPhi_meas
  have hf_meas (i : p) (k₁ k₂ : Fin N) : Measurable[mPhi] (fun ω ↦ M ω i k₁ * M ω i k₂) :=
    ((Matrix.measurable_apply (i := i) (j := k₁)).comp hM_meas).mul
      ((Matrix.measurable_apply (i := i) (j := k₂)).comp hM_meas)
  have hf_int (i : p) (k₁ k₂ : Fin N) : Integrable (fun ω ↦ M ω i k₁ * M ω i k₂) μ := by
    refine Integrable.mono' (hIntPhi.const_mul (Fintype.card p : ℝ))
      ((hf_meas i k₁ k₂).mono hmPhi le_rfl).aestronglyMeasurable ?_
    filter_upwards [hPhi_pos] with ω hpos
    have hMnorm : ‖M ω‖ ^ 2 ≤ (Fintype.card p : ℝ) * ((PhiBar ω)ᵀ * PhiBar ω).lambdaMin⁻¹ := by
      rw [frobenius_norm_sq_pinv_eq_trace_inv (PhiBar ω) hpos]
      simpa only [div_eq_mul_inv] using trace_inv_gram_le (PhiBar ω) hpos
    have hsq (k : Fin N) : M ω i k ^ 2 ≤ ‖M ω‖ ^ 2 := by
      rw [frobenius_norm_sq_eq_sum_cols, Finset.sum_comm]
      exact (Finset.single_le_sum (f := fun r ↦ M ω i r ^ 2) (fun _ _ ↦ sq_nonneg _)
        (Finset.mem_univ k)).trans (Finset.single_le_sum (f := fun c ↦ ∑ r : Fin N, M ω c r ^ 2)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))
    have hprod_le : |M ω i k₁ * M ω i k₂| ≤ (M ω i k₁ ^ 2 + M ω i k₂ ^ 2) / 2 := by
      rw [abs_mul, ← sq_abs (M ω i k₁), ← sq_abs (M ω i k₂)]
      nlinarith [sq_nonneg (|M ω i k₁| - |M ω i k₂|)]
    rw [Real.norm_eq_abs]; linarith [hsq k₁, hsq k₂]
  have hg_ind (k₁ k₂ : Fin N) (j : q) :
      Indep mPhi (MeasurableSpace.comap (fun ω ↦ E ω k₁ j * E ω k₂ j) inferInstance) μ := by
    let φ : Matrix (Fin N) q ℝ → ℝ := fun A ↦ A k₁ j * A k₂ j
    have hφ : Measurable φ := Matrix.measurable_apply.mul Matrix.measurable_apply
    exact indep_of_indep_of_le_right hInd
      (MeasurableSpace.comap_comp (g := E) (f := φ) ▸ MeasurableSpace.comap_mono hφ.comap_le)
  have hcross (i : p) (k₁ k₂ : Fin N) (j : q) : Integrable (fun ω ↦
      (((PhiBar ω)ᵀ * PhiBar ω)⁻¹ * (PhiBar ω)ᵀ) i k₁ *
        (((PhiBar ω)ᵀ * PhiBar ω)⁻¹ * (PhiBar ω)ᵀ) i k₂ * (E ω k₁ j * E ω k₂ j)) μ :=
    IndepFun.integrable_mul (indep_of_indep_of_le_left (hg_ind k₁ k₂ j)
      (measurable_iff_comap_le.1 (hf_meas i k₁ k₂))) (hf_int i k₁ k₂) (hE_int k₁ k₂ j)
  refine condExp_olsEstimator_mse_le_of_condMoments σ hPhi_meas hdecomp hRN hPhi_pos hE_int hcross
    (fun k₁ k₂ j hk ↦ ?_) (fun k j ↦ ?_)
  · filter_upwards [condExp_ae_eq_integral_of_indep hmPhi (hE_int k₁ k₂ j) (hg_ind k₁ k₂ j)]
      with _ h; rw [h, hUncorr k₁ k₂ j hk, Pi.zero_apply]
  · have hsq_eq : (fun ω ↦ (E ω k j) ^ 2) = fun ω ↦ E ω k j * E ω k j := funext fun _ ↦ sq _
    rw [hsq_eq]
    filter_upwards [condExp_ae_eq_integral_of_indep hmPhi (hE_int k k j) (hg_ind k k j)] with _ h
    exact h.le.trans (by simpa only [← sq] using hVar k j)

/-- Conditional-expectation least-squares MSE bound with respect to
`MeasurableSpace.comap PhiBar inferInstance`, assuming `IndepFun PhiBar E μ`. -/
theorem condExp_olsEstimator_mse_le_comap {N : ℕ} {p q Ω : Type*} [Fintype p] [DecidableEq p]
    [Nonempty p] [Fintype q] [m0 : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {PhiBar : Ω → Matrix (Fin N) p ℝ} {Ybar E RN : Ω → Matrix (Fin N) q ℝ}
    {Kstar : Ω → Matrix p q ℝ} (σ : ℝ) (hPhi_meas : Measurable PhiBar)
    (hInd : IndepFun PhiBar E μ)
    (hdecomp : ∀ᵐ ω ∂μ, Ybar ω = PhiBar ω * Kstar ω + RN ω + E ω)
    (hRN : ∀ᵐ ω ∂μ, (PhiBar ω)ᵀ * RN ω = 0)
    (hPhi_pos : ∀ᵐ ω ∂μ, 0 < ((PhiBar ω)ᵀ * PhiBar ω).lambdaMin)
    (hIntPhi : Integrable (fun ω ↦ ((PhiBar ω)ᵀ * PhiBar ω).lambdaMin⁻¹) μ)
    (hE_int : ∀ k₁ k₂ j, Integrable (fun ω ↦ E ω k₁ j * E ω k₂ j) μ)
    (hUncorr : ∀ k₁ k₂ j, k₁ ≠ k₂ → ∫ ω, E ω k₁ j * E ω k₂ j ∂μ = 0)
    (hVar : ∀ k j, ∫ ω, (E ω k j) ^ 2 ∂μ ≤ σ ^ 2) :
    μ[fun ω ↦ ‖olsEstimator (PhiBar ω) (Ybar ω) - Kstar ω‖ ^ 2 |
        MeasurableSpace.comap PhiBar inferInstance] ≤ᵐ[μ]
      fun ω ↦ σ ^ 2 * (Fintype.card q : ℝ) * (Fintype.card p : ℝ) /
        ((PhiBar ω)ᵀ * PhiBar ω).lambdaMin := by
  exact condExp_olsEstimator_mse_le hPhi_meas.comap_le σ (Measurable.of_comap_le le_rfl) hInd
    hdecomp hRN hPhi_pos hIntPhi hE_int hUncorr hVar

/-- Standardized design submatrix on a prescribed column subset `S : Finset κ`, with entries
`colCentered M k j.1 / Real.sqrt (colVariance M j.1)`. When `S = activeCols M θ`, this coincides
with `activeStdMatrix M θ`. -/
def stdSubmatrix {N : ℕ} {κ : Type*} (M : Matrix (Fin N) κ ℝ) (S : Finset κ) :
    Matrix (Fin N) {j : κ // j ∈ S} ℝ :=
  Matrix.of fun k j ↦ colCentered M k j.1 / Real.sqrt (colVariance M j.1)

/-- Definitional unfolding of `stdSubmatrix`. -/
lemma stdSubmatrix_def {N : ℕ} {κ : Type*} (M : Matrix (Fin N) κ ℝ) (S : Finset κ) :
    stdSubmatrix M S = Matrix.of fun k (j : {j : κ // j ∈ S}) ↦
      colCentered M k j.1 / Real.sqrt (colVariance M j.1) := by rfl

/-- Entrywise evaluation of `stdSubmatrix`. -/
@[simp, grind =] lemma stdSubmatrix_apply {N : ℕ} {κ : Type*} (M : Matrix (Fin N) κ ℝ)
    (S : Finset κ) (k : Fin N) (j : {j : κ // j ∈ S}) :
    stdSubmatrix M S k j = colCentered M k j.1 / Real.sqrt (colVariance M j.1) := by rfl

/-- On `S = activeCols M θ`, `stdSubmatrix M (activeCols M θ)` equals `activeStdMatrix M θ`. -/
@[simp, grind =] theorem stdSubmatrix_activeCols {N : ℕ} {κ : Type*} [Fintype κ]
    (M : Matrix (Fin N) κ ℝ) (θ : ℝ) : stdSubmatrix M (activeCols M θ) = activeStdMatrix M θ := by
  ext k j; rw [stdSubmatrix_apply, activeStdMatrix_apply]

private lemma lambdaMin_transpose_mul_stdSubmatrix_of_activeCols_eq {N : ℕ} {κ : Type*}
    [Fintype κ] [DecidableEq κ] (M : Matrix (Fin N) κ ℝ) (θ : ℝ) {S : Finset κ}
    (hS_eq : activeCols M θ = S) :
    ((stdSubmatrix M S)ᵀ * stdSubmatrix M S).lambdaMin = (N : ℝ) * spectralIsotropy M θ := by
  subst hS_eq; rw [stdSubmatrix_activeCols, lambdaMin_transpose_mul_activeStdMatrix]

private lemma measurable_stdSubmatrix_edmdc (N nx dPsi nu : ℕ)
    {ψ : (Fin nx → ℝ) → (Fin dPsi → ℝ)} (hψ : Measurable ψ) (S : Finset (Fin dPsi ⊕ Fin nu)) :
    Measurable (fun p : Matrix (Fin N) (Fin nx) ℝ × Matrix (Fin N) (Fin nu) ℝ ↦
      stdSubmatrix (edmdcDesignMatrix ψ p.1 p.2) S) := by
  let P := Matrix (Fin N) (Fin nx) ℝ × Matrix (Fin N) (Fin nu) ℝ
  let M : P → Matrix (Fin N) (Fin dPsi ⊕ Fin nu) ℝ := fun p ↦ edmdcDesignMatrix ψ p.1 p.2
  have hM : Measurable M := Matrix.measurable_iff.mpr fun k j ↦ by
    rcases j with j | j
    · simp only [M, edmdcDesignMatrix_apply_inl]
      exact (measurable_pi_apply j).comp (hψ.comp (measurable_pi_iff.mpr fun r ↦
        (Matrix.measurable_apply (i := k) (j := r)).comp measurable_fst))
    · simp only [M, edmdcDesignMatrix_apply_inr]
      exact (Matrix.measurable_apply (i := k) (j := j)).comp measurable_snd
  have hmean (j : Fin dPsi ⊕ Fin nu) : Measurable (fun p : P ↦ colMean (M p) j) := by
    simp only [colMean_apply]; exact measurable_const.mul
      (Finset.measurable_sum _ fun k _ ↦ (Matrix.measurable_apply (i := k) (j := j)).comp hM)
  have hcent (k : Fin N) (j : Fin dPsi ⊕ Fin nu) :
      Measurable (fun p : P ↦ colCentered (M p) k j) := by
    simp only [colCentered_apply]
    exact ((Matrix.measurable_apply (i := k) (j := j)).comp hM).sub (hmean j)
  have hvar (j : Fin dPsi ⊕ Fin nu) : Measurable (fun p : P ↦ colVariance (M p) j) := by
    simp only [colVariance_apply]
    exact measurable_const.mul (Finset.measurable_sum _ fun k _ ↦ (hcent k j).pow_const 2)
  refine Matrix.measurable_iff.mpr fun k j ↦ ?_
  simp only [stdSubmatrix_apply]
  exact (hcent k j.1).div (Real.continuous_sqrt.measurable.comp (hvar j.1))

/-- Active standardized EDMDc conditional-expectation least-squares MSE bound for random state and
input sample matrices `(X ω, U ω)` measurable with respect to `mPhi` on a nonempty active column
set `S`. -/
theorem condExp_olsEstimator_activeStdMatrix_edmdc_mse_le {N nx dPsi nu : ℕ} {q Ω : Type*}
    [Fintype q] {mPhi m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hmPhi : mPhi ≤ m0) (hN : 0 < N) {ψ : (Fin nx → ℝ) → (Fin dPsi → ℝ)} (hψ : Measurable ψ)
    {X : Ω → Matrix (Fin N) (Fin nx) ℝ} {U : Ω → Matrix (Fin N) (Fin nu) ℝ}
    (hX : Measurable[mPhi] X) (hU : Measurable[mPhi] U) (θ : ℝ)
    {S : Finset (Fin dPsi ⊕ Fin nu)} (hS : S.Nonempty)
    (hS_eq : ∀ ω, activeCols (edmdcDesignMatrix ψ (X ω) (U ω)) θ = S)
    {Ybar E RN : Ω → Matrix (Fin N) q ℝ}
    {Kstar : Ω → Matrix {j : Fin dPsi ⊕ Fin nu // j ∈ S} q ℝ} (σ : ℝ)
    (hInd : Indep mPhi (MeasurableSpace.comap E inferInstance) μ)
    (hdecomp : ∀ᵐ ω ∂μ,
      Ybar ω = stdSubmatrix (edmdcDesignMatrix ψ (X ω) (U ω)) S * Kstar ω + RN ω + E ω)
    (hRN : ∀ᵐ ω ∂μ, (stdSubmatrix (edmdcDesignMatrix ψ (X ω) (U ω)) S)ᵀ * RN ω = 0)
    (hreg_pos : ∀ᵐ ω ∂μ, 0 < regIsotropy ψ (X ω) (U ω) θ)
    (hIntReg : Integrable (fun ω ↦ (regIsotropy ψ (X ω) (U ω) θ)⁻¹) μ)
    (hE_int : ∀ k₁ k₂ j, Integrable (fun ω ↦ E ω k₁ j * E ω k₂ j) μ)
    (hUncorr : ∀ k₁ k₂ j, k₁ ≠ k₂ → ∫ ω, E ω k₁ j * E ω k₂ j ∂μ = 0)
    (hVar : ∀ k j, ∫ ω, (E ω k j) ^ 2 ∂μ ≤ σ ^ 2) :
    μ[fun ω ↦ ‖olsEstimator (stdSubmatrix (edmdcDesignMatrix ψ (X ω) (U ω)) S) (Ybar ω) -
        Kstar ω‖ ^ 2 | mPhi] ≤ᵐ[μ]
      fun ω ↦ σ ^ 2 * (Fintype.card q : ℝ) *
          (activeDim (edmdcDesignMatrix ψ (X ω) (U ω)) θ : ℝ) /
        ((N : ℝ) * regIsotropy ψ (X ω) (U ω) θ) := by
  obtain ⟨j₀, hj₀⟩ := hS
  have : Nonempty {j : Fin dPsi ⊕ Fin nu // j ∈ S} := ⟨⟨j₀, hj₀⟩⟩
  let PhiBar : Ω → Matrix (Fin N) {j : Fin dPsi ⊕ Fin nu // j ∈ S} ℝ :=
    fun ω ↦ stdSubmatrix (edmdcDesignMatrix ψ (X ω) (U ω)) S
  have hPhi_meas : Measurable[mPhi] PhiBar :=
    (measurable_stdSubmatrix_edmdc N nx dPsi nu hψ S).comp (hX.prodMk hU)
  have hlam (ω : Ω) :
      ((PhiBar ω)ᵀ * PhiBar ω).lambdaMin = (N : ℝ) * regIsotropy ψ (X ω) (U ω) θ := by
    rw [lambdaMin_transpose_mul_stdSubmatrix_of_activeCols_eq _ θ (hS_eq ω), ← regIsotropy_def]
  have hPhi_pos : ∀ᵐ ω ∂μ, 0 < ((PhiBar ω)ᵀ * PhiBar ω).lambdaMin := by
    filter_upwards [hreg_pos] with ω hreg; rw [hlam ω]; exact mul_pos (Nat.cast_pos.mpr hN) hreg
  have hIntPhi : Integrable (fun ω ↦ ((PhiBar ω)ᵀ * PhiBar ω).lambdaMin⁻¹) μ := by
    have heq : (fun ω ↦ ((PhiBar ω)ᵀ * PhiBar ω).lambdaMin⁻¹) =
        fun ω ↦ (N : ℝ)⁻¹ * (regIsotropy ψ (X ω) (U ω) θ)⁻¹ := by ext ω; rw [hlam ω, mul_inv]
    rw [heq]; exact hIntReg.const_mul (N : ℝ)⁻¹
  have hb := condExp_olsEstimator_mse_le hmPhi σ hPhi_meas hInd hdecomp hRN hPhi_pos hIntPhi
    hE_int hUncorr hVar
  filter_upwards [hb] with ω hω
  have hdim : (Fintype.card {j : Fin dPsi ⊕ Fin nu // j ∈ S} : ℝ) =
      (activeDim (edmdcDesignMatrix ψ (X ω) (U ω)) θ : ℝ) := by
    rw [Fintype.card_coe, activeDim_def, hS_eq ω]
  rwa [hlam ω, hdim] at hω

end LeastSquaresMSE

/-! ### 3. Scope-Boundary Witness and Combined `N = 4` Non-Vacuity Witness -/

section Witnesses

open scoped Matrix.Norms.Frobenius

/-- `4 × 1` state matrix `[1, 1, -1, -1]ᵀ` for the orthogonal regression stability witnesses. -/
def witnessRegX : Matrix (Fin 4) (Fin 1) ℝ := Matrix.of fun k _ ↦ if k.1 < 2 then 1 else -1

/-- Definitional unfolding of `witnessRegX`. -/
lemma witnessRegX_def :
    witnessRegX = Matrix.of fun (k : Fin 4) (_ : Fin 1) ↦ if k.1 < 2 then 1 else -1 := by rfl

/-- Entrywise evaluation of `witnessRegX`. -/
@[simp, grind =] lemma witnessRegX_apply (k : Fin 4) (j : Fin 1) :
    witnessRegX k j = if k.1 < 2 then 1 else -1 := by rfl

/-- `4 × 1` control matrix `[1, -1, 1, -1]ᵀ` for the orthogonal regression stability witnesses. -/
def witnessRegU : Matrix (Fin 4) (Fin 1) ℝ := Matrix.of fun k _ ↦ if k.1 % 2 = 0 then 1 else -1

/-- Definitional unfolding of `witnessRegU`. -/
lemma witnessRegU_def :
    witnessRegU = Matrix.of fun (k : Fin 4) (_ : Fin 1) ↦ if k.1 % 2 = 0 then 1 else -1 := by rfl

/-- Entrywise evaluation of `witnessRegU`. -/
@[simp, grind =] lemma witnessRegU_apply (k : Fin 4) (j : Fin 1) :
    witnessRegU k j = if k.1 % 2 = 0 then 1 else -1 := by rfl

/-- Identity dictionary `ψ(x) = x` on `Fin 1 → ℝ`. -/
def witnessRegDict : (Fin 1 → ℝ) → (Fin 1 → ℝ) := id

/-- Definitional unfolding of `witnessRegDict`. -/
lemma witnessRegDict_def : witnessRegDict = id := by rfl

/-- Evaluation of `witnessRegDict`. -/
@[simp, grind =] lemma witnessRegDict_apply (x : Fin 1 → ℝ) : witnessRegDict x = x := by rfl

private lemma witnessReg_colMean (j : Fin 1 ⊕ Fin 1) :
    colMean (edmdcDesignMatrix witnessRegDict witnessRegX witnessRegU) j = 0 := by
  rw [colMean_apply, Fin.sum_univ_four]; rcases j with j | j <;> fin_cases j <;> simp

private lemma witnessReg_colVariance (j : Fin 1 ⊕ Fin 1) :
    colVariance (edmdcDesignMatrix witnessRegDict witnessRegX witnessRegU) j = 1 := by
  rw [colVariance_apply, Fin.sum_univ_four]; simp_rw [colCentered_apply, witnessReg_colMean]
  rcases j with j | j <;> fin_cases j <;> (simp; norm_num)

private lemma witnessReg_activeStdMatrix_apply (k : Fin 4)
    (j : {j : Fin 1 ⊕ Fin 1 //
      j ∈ activeCols (edmdcDesignMatrix witnessRegDict witnessRegX witnessRegU) 0}) :
    activeStdMatrix (edmdcDesignMatrix witnessRegDict witnessRegX witnessRegU) 0 k j =
      edmdcDesignMatrix witnessRegDict witnessRegX witnessRegU k j.1 := by
  rw [activeStdMatrix_apply, colCentered_apply, witnessReg_colMean, witnessReg_colVariance,
    sub_zero, Real.sqrt_one, div_one]

/-- On `witnessRegX`, `witnessRegU`, and `witnessRegDict`, `regIsotropy` equals `1`. -/
theorem witnessReg_regIsotropy_eq_one :
    regIsotropy witnessRegDict witnessRegX witnessRegU 0 = 1 := by
  let Φ := edmdcDesignMatrix witnessRegDict witnessRegX witnessRegU
  have hcov : activeSampleCov Φ 0 = 1 := by
    ext ⟨i, hi⟩ ⟨j, hj⟩
    by_cases hij : i = j
    · subst hij; rw [Matrix.one_apply_eq]; exact activeSampleCov_diag_eq_one Φ le_rfl ⟨_, hi⟩
    · rw [Matrix.one_apply_ne fun h ↦ hij (congrArg Subtype.val h),
        activeSampleCov_apply, Fin.sum_univ_four]
      dsimp only [Φ]; simp only [witnessReg_activeStdMatrix_apply]
      rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · simp
      · simp
      · exact (hij rfl).elim
  have hmem : Sum.inl (0 : Fin 1) ∈ activeCols Φ 0 :=
    (mem_activeCols_iff Φ 0 _).mpr (by rw [witnessReg_colVariance]; norm_num)
  have : Nonempty {j : Fin 1 ⊕ Fin 1 // j ∈ activeCols Φ 0} := ⟨⟨Sum.inl 0, hmem⟩⟩
  rw [regIsotropy_def, spectralIsotropy_def, hcov, Matrix.lambdaMin_one]

/-- Regression-stability scope boundary witness: with `regIsotropy = 1` and zero noise, one-step
stability controls neither out-of-sample dictionary approximation error nor long-horizon `T`-step
rollout error propagation. -/
theorem section51_boundary_witness :
    regIsotropy witnessRegDict witnessRegX witnessRegU 0 = 1 ∧
      (∀ M : ℝ, 0 < M →
        let PhiBar := activeStdMatrix (edmdcDesignMatrix witnessRegDict witnessRegX witnessRegU) 0
        let f : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun x _ _ ↦ M * ((x 0) ^ 2 - 1)
        let Y0 : Matrix (Fin 4) (Fin 1) ℝ :=
          Matrix.of fun k _ ↦ witnessRegDict (f (witnessRegX k) (witnessRegU k)) 0
        Y0 = 0 ∧ olsTarget PhiBar Y0 = 0 ∧ M ≤ |witnessRegDict (f (fun _ ↦ 2) 0) 0 - 0|) ∧
      (∀ ε : ℝ, 0 < ε → ∀ C : ℝ, ∃ T : ℕ, C ≤ |(2 + ε) ^ T - (2 : ℝ) ^ T|) := by
  refine ⟨witnessReg_regIsotropy_eq_one, ?_, ?_⟩
  · intro M hM PhiBar f Y0
    have hY0 : Y0 = 0 := by ext k j; fin_cases k <;> fin_cases j <;> simp [Y0, f]
    refine ⟨hY0, by rw [hY0, olsTarget_def, Matrix.mul_zero], ?_⟩
    simp only [f, witnessRegDict_apply, sub_zero]; rw [abs_of_pos (by linarith)]; linarith
  · intro ε hε C
    have hpow (T : ℕ) : (T : ℝ) * ε ≤ (2 + ε) ^ T - (2 : ℝ) ^ T := by
      induction T with
      | zero => simp
      | succ n ih =>
        have h1 : (1 : ℝ) ≤ (2 + ε) ^ n := one_le_pow₀ (by linarith)
        have h2 : (2 : ℝ) ^ n ≤ (2 + ε) ^ n := pow_le_pow_left₀ (by norm_num) (by linarith) n
        rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, pow_succ, pow_succ]; nlinarith
    obtain ⟨T, hT⟩ := exists_nat_gt (C / ε)
    exact ⟨T, ((div_mul_cancel₀ C hε.ne').symm.trans_le
      (mul_le_mul_of_nonneg_right hT.le hε.le)).trans ((hpow T).trans (le_abs_self _))⟩

/-- `4 × 1` orthogonal residual `[1, -1, -1, 1]ᵀ` satisfying `PhiBarᵀ * RN = 0`. -/
def witnessRegRN : Matrix (Fin 4) (Fin 1) ℝ :=
  Matrix.of fun k _ ↦ witnessRegX k 0 * witnessRegU k 0

/-- Definitional unfolding of `witnessRegRN`. -/
lemma witnessRegRN_def : witnessRegRN = Matrix.of fun (k : Fin 4) (_ : Fin 1) ↦
  witnessRegX k 0 * witnessRegU k 0 := by rfl

/-- Entrywise evaluation of `witnessRegRN`. -/
@[simp, grind =] lemma witnessRegRN_apply (k : Fin 4) (j : Fin 1) :
    witnessRegRN k j = witnessRegX k 0 * witnessRegU k 0 := by rfl

/-- `4 × 1` deterministic noise `[1, 0, 0, 0]ᵀ` for the non-vacuity ridge witness. -/
def witnessRegE : Matrix (Fin 4) (Fin 1) ℝ := Matrix.of fun k _ ↦ if k = 0 then 1 else 0

/-- Definitional unfolding of `witnessRegE`. -/
lemma witnessRegE_def :
    witnessRegE = Matrix.of fun (k : Fin 4) (_ : Fin 1) ↦ if k = 0 then 1 else 0 := by rfl

/-- Entrywise evaluation of `witnessRegE`. -/
@[simp, grind =] lemma witnessRegE_apply (k : Fin 4) (j : Fin 1) :
    witnessRegE k j = if k = 0 then 1 else 0 := by rfl

/-- Combined non-vacuity witness on `N = 4` (`regIsotropy = 1 > 0`, `SigmaE = 1`, `lam = 1`)
instantiating the singular-value identity, repaired decomposition, Fisher spectral bound, ridge
perturbation bound, and Gaussian OLS MSE bound (`≤ 1 / 2`). -/
theorem section51_nonvacuity_witness :
    let Φ := edmdcDesignMatrix witnessRegDict witnessRegX witnessRegU
    let PhiBar := activeStdMatrix Φ 0
    let Kstar : Matrix {j : Fin 1 ⊕ Fin 1 // j ∈ activeCols Φ 0} (Fin 1) ℝ :=
      Matrix.of fun _ _ ↦ 1
    let μ := TauCeti.Probability.matrixNormalMeasure (PhiBar * Kstar + witnessRegRN)
      (1 : Matrix (Fin 4) (Fin 4) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
    regIsotropy witnessRegDict witnessRegX witnessRegU 0 = 1 ∧
      minSingularValue PhiBar = 2 ∧ (PhiBarᵀ * PhiBar).PosDef ∧
      PhiBarᵀ * witnessRegRN = 0 ∧ witnessRegRN ≠ 0 ∧
      (4 : ℝ) ≤ (fisherInfoMatrix PhiBar (1 : Matrix (Fin 1) (Fin 1) ℝ)).lambdaMin ∧
      ‖ridgeEstimator 1 PhiBar (PhiBar * Kstar + witnessRegRN + witnessRegE) - Kstar‖ ≤
        (‖PhiBarᵀ * witnessRegE‖ + 1 * ‖Kstar‖) / 5 ∧
      ∫ Ybar, ‖olsEstimator PhiBar Ybar - Kstar‖ ^ 2 ∂μ ≤ 1 / 2 := by
  intro Φ PhiBar Kstar μ
  have hmemL : Sum.inl (0 : Fin 1) ∈ activeCols Φ 0 :=
    (mem_activeCols_iff Φ 0 _).mpr (by rw [witnessReg_colVariance]; norm_num)
  have hne : (activeCols Φ 0).Nonempty := ⟨Sum.inl 0, hmemL⟩
  have hiso := witnessReg_regIsotropy_eq_one
  have hmin : minSingularValue PhiBar = 2 := by
    rw [minSingularValue_activeStdMatrix_edmdc, hiso, Nat.cast_ofNat, mul_one,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hpd : (PhiBarᵀ * PhiBar).PosDef := posDef_transpose_mul_of_pos_spectralIsotropy
    (by norm_num) Φ hne (by rw [← regIsotropy_def, hiso]; norm_num)
  have hRN : PhiBarᵀ * witnessRegRN = 0 := by
    ext ⟨i, _⟩ j; fin_cases j; rw [Matrix.mul_apply, Fin.sum_univ_four]; dsimp only [PhiBar, Φ]
    simp only [Matrix.transpose_apply, witnessReg_activeStdMatrix_apply, witnessRegRN_apply,
      Matrix.zero_apply]
    rcases i with i | i <;> fin_cases i <;> simp
  have hRN0 : witnessRegRN ≠ 0 := fun h ↦ by have h0 := congrFun (congrFun h 0) 0; simp at h0
  have hfish : (4 : ℝ) ≤ (fisherInfoMatrix PhiBar (1 : Matrix (Fin 1) (Fin 1) ℝ)).lambdaMin := by
    simpa [hiso, Matrix.lambdaMax_one] using fisherInfoMatrix_activeStdMatrix_edmdc_lambdaMin_ge
      witnessRegDict witnessRegX witnessRegU 0 hne (Matrix.PosDef.one (n := Fin 1))
  have hridge : ‖ridgeEstimator 1 PhiBar (PhiBar * Kstar + witnessRegRN + witnessRegE) - Kstar‖ ≤
      (‖PhiBarᵀ * witnessRegE‖ + 1 * ‖Kstar‖) / 5 := by
    have h := ridgeEstimator_sub_target_activeStdMatrix_edmdc_le witnessRegDict witnessRegX
      witnessRegU 0 hne (lam := 1) (by norm_num)
      (Ybar := PhiBar * Kstar + witnessRegRN + witnessRegE) rfl hRN (by rw [hiso]; norm_num)
    rwa [hiso, mul_one, Nat.cast_ofNat, show (4 : ℝ) + 1 = 5 by norm_num] at h
  have hdim : activeDim Φ 0 = 2 := by
    rw [activeDim_def, activeCols_def,
      Finset.filter_eq_self.mpr (fun j _ ↦ by rw [witnessReg_colVariance]; norm_num),
      Finset.card_univ, Fintype.card_sum, Fintype.card_fin]
  let M0 := PhiBar * Kstar + witnessRegRN
  let Efn : Matrix (Fin 4) (Fin 1) ℝ → Matrix (Fin 4) (Fin 1) ℝ := fun Ybar ↦ Ybar - M0
  have hE_ind : iIndepFun (fun (k : Fin 4) Ybar ↦ Efn Ybar k) μ :=
    (iIndepFun_row_gaussianNoiseModel PhiBar Kstar witnessRegRN
      (Matrix.PosDef.one (n := Fin 1)).posSemidef).comp
      (fun _ r ↦ r - M0 _) fun _ ↦ measurable_id.sub measurable_const
  have hE_memLp (k : Fin 4) (j : Fin 1) : MemLp (fun Ybar ↦ Efn Ybar k j) 2 μ :=
    (TauCeti.Probability.memLp_apply_matrixNormalMeasure M0 1 1 k j 2).sub (memLp_const _)
  have hE_mean (k : Fin 4) (j : Fin 1) : ∫ Ybar, Efn Ybar k j ∂μ = 0 := by
    have hi : Integrable (fun Ybar : Matrix (Fin 4) (Fin 1) ℝ ↦ Ybar k j) μ :=
      (TauCeti.Probability.memLp_apply_matrixNormalMeasure M0 1 1 k j 1).integrable le_rfl
    change ∫ Ybar, (Ybar k j - M0 k j) ∂μ = 0
    rw [integral_sub hi (integrable_const _),
      TauCeti.Probability.integral_apply_matrixNormalMeasure, integral_const, probReal_univ,
      smul_eq_mul, one_mul, sub_self]
  have hVar0 (k : Fin 4) : ∫ Ybar, (Efn Ybar k 0) ^ 2 ∂μ ≤ 1 := by
    have hcov := TauCeti.Probability.covariance_matrixNormalMeasure M0
      (Matrix.PosDef.one (n := Fin 4)).posSemidef (Matrix.PosDef.one (n := Fin 1)).posSemidef
      k k 0 0
    rw [covariance_self (TauCeti.Probability.memLp_apply_matrixNormalMeasure M0 1 1 k 0
      2).aemeasurable, variance_eq_integral
      (TauCeti.Probability.memLp_apply_matrixNormalMeasure M0 1 1 k 0 2).aemeasurable,
      TauCeti.Probability.integral_apply_matrixNormalMeasure] at hcov
    simp only [Matrix.one_apply_eq, one_mul] at hcov; exact hcov.le
  have hCov (k : Fin 4) (v : Fin 1 → ℝ) :
      ∫ Ybar, (v ⬝ᵥ Efn Ybar k) ^ 2 ∂μ ≤ 1 ^ 2 * (v ⬝ᵥ v) := by
    have hv : ∀ Ybar, (v ⬝ᵥ Efn Ybar k) ^ 2 = (v 0) ^ 2 * (Efn Ybar k 0) ^ 2 := fun Ybar ↦ by
      simp [dotProduct]; ring
    simp_rw [hv, integral_const_mul, dotProduct, Fin.sum_univ_one, ← sq, one_pow, one_mul]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hVar0 k) (sq_nonneg (v 0))
  have hmse : ∫ Ybar, ‖olsEstimator PhiBar Ybar - Kstar‖ ^ 2 ∂μ ≤ 1 / 2 := by
    have hb := integral_olsEstimator_activeStdMatrix_edmdc_mse_le_of_iIndepFun witnessRegDict
      witnessRegX witnessRegU 0 hne (Ybar := id) (E := Efn) (RN := witnessRegRN)
      (Kstar := Kstar) 1 (fun Ybar ↦ by dsimp [Efn, M0]; abel) hRN (by norm_num)
      (by rw [hiso]; norm_num) hE_memLp hE_ind hE_mean hCov
    exact hb.trans_eq (by rw [hdim, hiso]; norm_num)
  exact ⟨hiso, hmin, hpd, hRN, hRN0, hfish, hridge, hmse⟩

end Witnesses

end Papers.arxiv_2605_09545
