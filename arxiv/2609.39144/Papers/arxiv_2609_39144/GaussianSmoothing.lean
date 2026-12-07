module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junghoon Seo, "Sharp Stationary Gaussian
   Approximation for Constant-Stepsize SGD", arXiv:2609.39144 (v2),
   https://arxiv.org/abs/2609.39144v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_39144.Metrics
public import Papers.arxiv_2609_39144.Setup

import PaperLib.Analysis.Matrix.MetricEquivalence
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Gaussian Smoothing Core: Regularity and Integration by Parts (`arxiv-2609.39144`)

Core regularity and Gaussian integration-by-parts identities for the unlabelled Gaussian
convolution derivative bounds in Appendix F (`\label{app:smoothing}`, `main.tex` L1280--1350) of
Junghoon Seo, *Sharp Stationary Gaussian Approximation for Constant-Stepsize SGD*
(`arXiv:2609.39144v2`):

- `gaussianSmoothTarget`, `lipschitzWith_gaussianSmoothTarget`, and `contDiff_gaussianSmoothTarget`
  (`C²` regularity of Gaussian convolution of a `1`-Lipschitz test function).
- `fderiv_gaussianSmoothTarget_apply` and `fderiv_fderiv_gaussianSmoothTarget_apply`
  (`\eqref{eq:ibp2}`).

Quantitative Hessian bounds (`\eqref{eq:a2}`, `\eqref{eq:a3}`) and Taylor bound
(`\eqref{eq:taylor-psi}`) are formalized in `GaussianSmoothingBounds.lean`; `lem:gaussian-cov` is
in `GaussianCov.lean`.

## Source correspondence

- Appendix F (`app:smoothing`, `main.tex` L1280--1350): unlabelled Gaussian convolution
  derivative bounds, defining `ψ` (`L1281`) and establishing `C²` regularity and the second-order
  integration-by-parts identity `\eqref{eq:ibp2}` (`L1320`).

## Formalization Notes

None. All proofs use only standard Lean axioms.
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal Gradient InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator NNReal
open scoped RealInnerProductSpace

namespace Papers.arxiv_2609_39144

/-! ### 1. Gaussian-Weighted Integrability Helpers -/

section Helpers

private lemma integrable_norm_pow_stdGaussian {d : ℕ} (k : ℕ) :
    Integrable (fun ε : EuclideanSpace ℝ (Fin d) ↦ ‖ε‖ ^ k)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  cases k with
  | zero => simp
  | succ m =>
    have hmem : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
        ((m + 1 : ℕ) : ℝ≥0∞) (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
      IsGaussian.memLp_id _ _ (by simp)
    simpa using hmem.integrable_norm_pow (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m))

private lemma integrable_norm_pow_mul_exp_volume {d : ℕ} {τ : ℝ} (hτ : 0 < τ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
      ‖w - x₀‖ ^ k * Real.exp (-‖w - x₀‖ ^ 2 / (2 * τ ^ 2))) volume := by
  let e : EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d) :=
    (Homeomorph.smul (Units.mk0 τ hτ.ne')).trans (Homeomorph.addLeft x₀)
  have hek : Integrable (fun ε : EuclideanSpace ℝ (Fin d) ↦ ‖e ε - x₀‖ ^ k)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    have hsimp : (fun ε : EuclideanSpace ℝ (Fin d) ↦ ‖e ε - x₀‖ ^ k) =
        fun ε : EuclideanSpace ℝ (Fin d) ↦ τ ^ k * ‖ε‖ ^ k := by
      ext ε
      rw [show e ε - x₀ = τ • ε from add_sub_cancel_left x₀ (τ • ε),
        norm_smul, Real.norm_of_nonneg hτ.le, mul_pow]
    rw [hsimp]
    exact (integrable_norm_pow_stdGaussian k).const_mul (τ ^ k)
  have hmap : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦ ‖w - x₀‖ ^ k)
      ((stdGaussian (EuclideanSpace ℝ (Fin d))).map e) :=
    e.measurableEmbedding.integrable_map_iff.2 hek
  let S₀ : Matrix (Fin d) (Fin d) ℝ := (τ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)
  have hS₀ : S₀.PosDef := Matrix.PosDef.one.smul (sq_pos_of_pos hτ)
  have he_map : (stdGaussian (EuclideanSpace ℝ (Fin d))).map e =
      ProbabilityTheory.multivariateGaussian x₀ S₀ := by
    have he_fun : (e : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =
        fun z ↦ x₀ + τ • z := rfl
    rw [← multivariateGaussian_zero_one, he_fun]
    simpa [S₀] using TauCeti.Probability.map_add_smul_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin d)) Matrix.PosSemidef.one x₀ τ
  rw [he_map, TauCeti.Probability.multivariateGaussian_eq_withDensity hS₀ x₀,
    integrable_withDensity_iff (TauCeti.Probability.measurable_multivariateGaussianPDF x₀ S₀)
      (ae_of_all _ fun _ ↦ TauCeti.Probability.multivariateGaussianPDF_lt_top x₀ S₀ _)] at hmap
  have hS₀_inv : S₀⁻¹ = (τ ^ 2)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    simp [S₀, hτ.ne']
  set κ₀ : ℝ := (2 * Real.pi) ^ (-(Fintype.card (Fin d) : ℝ) / 2) * S₀.det ^ (-(1 : ℝ) / 2)
  have hκ₀_pos : 0 < κ₀ := by
    have := hS₀.det_pos
    dsimp only [κ₀]
    positivity
  refine (hmap.const_mul κ₀⁻¹).congr (ae_of_all _ fun w ↦ ?_)
  dsimp only
  rw [TauCeti.Probability.toReal_multivariateGaussianPDF,
    TauCeti.Probability.multivariateGaussianPDFReal_def]
  have hquad : ⟪w - x₀, S₀⁻¹.toEuclideanLin (w - x₀)⟫_ℝ = (τ ^ 2)⁻¹ * ‖w - x₀‖ ^ 2 := by
    rw [hS₀_inv, map_smul, LinearMap.smul_apply, inner_smul_right,
      show (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin (w - x₀) = w - x₀ by
        simp [Matrix.toEuclideanLin],
      real_inner_self_eq_norm_sq]
  have hexp : -⟪w - x₀, S₀⁻¹.toEuclideanLin (w - x₀)⟫_ℝ / 2 = -‖w - x₀‖ ^ 2 / (2 * τ ^ 2) := by
    rw [hquad]
    ring
  dsimp only
  rw [hexp]
  change κ₀⁻¹ * (‖w - x₀‖ ^ k * (κ₀ * Real.exp (-‖w - x₀‖ ^ 2 / (2 * τ ^ 2)))) = _
  field_simp [hκ₀_pos.ne']

private lemma exp_inv_quad_le_ball {d : ℕ} [NeZero d] {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) (x₀ : EuclideanSpace ℝ (Fin d)) {x w : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ ball x₀ 1) :
    Real.exp (-⟪w - x, S⁻¹.toEuclideanLin (w - x)⟫_ℝ / 2) ≤
      Real.exp (hS.inv.isHermitian.minEigenvalue / 2) *
        Real.exp (-‖w - x₀‖ ^ 2 /
          (2 * (Real.sqrt (2 / hS.inv.isHermitian.minEigenvalue)) ^ 2)) := by
  let a := hS.inv.isHermitian.minEigenvalue
  have ha : 0 < a := hS.inv.minEigenvalue_pos
  let τ := Real.sqrt (2 / a)
  have hτ_sq : 2 * τ ^ 2 = 4 / a := by
    dsimp only [τ]
    rw [Real.sq_sqrt (by positivity)]
    ring
  rw [mem_ball, dist_eq_norm] at hx
  have htri : ‖w - x₀‖ ≤ ‖w - x‖ + 1 := by
    have h1 := norm_add_le (w - x) (x - x₀)
    rw [show (w - x) + (x - x₀) = w - x₀ by abel] at h1
    linarith
  have hsq : ‖w - x₀‖ ^ 2 ≤ 2 * ‖w - x‖ ^ 2 + 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖w - x‖ - 1)]
  have hquad : a * ‖w - x‖ ^ 2 ≤ ⟪w - x, S⁻¹.toEuclideanLin (w - x)⟫_ℝ :=
    hS.inv.isHermitian.minEigenvalue_mul_norm_sq_le_re_inner (w - x)
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  rw [hτ_sq]
  have hdiv : -‖w - x₀‖ ^ 2 / (4 / a) = -a * ‖w - x₀‖ ^ 2 / 4 := by
    field_simp [ha.ne']
  rw [hdiv]
  have ha_sq : a * ‖w - x₀‖ ^ 2 ≤ a * (2 * ‖w - x‖ ^ 2 + 2) :=
    mul_le_mul_of_nonneg_left hsq ha.le
  dsimp only [a] at hquad hdiv ha_sq ⊢
  linarith

private lemma continuous_multivariateGaussianPDFReal {d : ℕ}
    (m : EuclideanSpace ℝ (Fin d)) (S : Matrix (Fin d) (Fin d) ℝ) :
    Continuous (TauCeti.Probability.multivariateGaussianPDFReal m S) := by
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
  fun_prop

end Helpers

/-! ### 2. `gaussianSmoothTarget`, `ContDiff ℝ 2`, and Integration by Parts -/

section SmoothingCore

/-- Gaussian-smoothed Lipschitz test function `ψ(x) = 𝔼[h(x + G)]` for `G ~ 𝒩(0, S)`. -/
def gaussianSmoothTarget {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (h : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ g, h (x + g) ∂(ProbabilityTheory.multivariateGaussian 0 S)

theorem gaussianSmoothTarget_def {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (h : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    gaussianSmoothTarget S h x =
      ∫ g, h (x + g) ∂(ProbabilityTheory.multivariateGaussian 0 S) := by
  unfold gaussianSmoothTarget; rfl

private lemma integrable_comp_add_multivariateGaussian {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} {K : ℝ≥0} (hh : LipschitzWith K h)
    (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun g ↦ h (x + g)) (ProbabilityTheory.multivariateGaussian 0 S) := by
  have hdom : Integrable (fun g : EuclideanSpace ℝ (Fin d) ↦ |h x| + (K : ℝ) * ‖g‖)
      (ProbabilityTheory.multivariateGaussian 0 S) :=
    (integrable_const |h x|).add
      ((IsGaussian.integrable_id (μ := ProbabilityTheory.multivariateGaussian 0 S)).norm.const_mul
        (K : ℝ))
  refine hdom.mono' (hh.continuous.comp (continuous_const_add x)).aestronglyMeasurable
    (ae_of_all _ fun g ↦ ?_)
  have h1 : |h (x + g) - h x| ≤ (K : ℝ) * ‖g‖ := by
    simpa [Real.dist_eq, dist_eq_norm] using hh.dist_le_mul (x + g) x
  have h2 : |h (x + g)| ≤ |h x| + |h (x + g) - h x| := by
    have : h (x + g) = h x + (h (x + g) - h x) := by ring
    exact (congrArg abs this).le.trans (abs_add_le _ _)
  rw [Real.norm_eq_abs]
  linarith

/-- Gaussian convolution preserves Lipschitz constants. -/
theorem lipschitzWith_gaussianSmoothTarget {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} {K : ℝ≥0} (hh : LipschitzWith K h) :
    LipschitzWith K (gaussianSmoothTarget S h) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    have hx := integrable_comp_add_multivariateGaussian S hh x
    have hy := integrable_comp_add_multivariateGaussian S hh y
    rw [Real.dist_eq, gaussianSmoothTarget_def, gaussianSmoothTarget_def, ← integral_sub hx hy]
    calc |∫ g, (h (x + g) - h (y + g)) ∂(ProbabilityTheory.multivariateGaussian 0 S)|
        ≤ ∫ g, |h (x + g) - h (y + g)| ∂(ProbabilityTheory.multivariateGaussian 0 S) :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _g, (K : ℝ) * ‖x - y‖ ∂(ProbabilityTheory.multivariateGaussian 0 S) := by
          refine integral_mono (hx.sub hy).abs (integrable_const _) fun g ↦ ?_
          simpa [Real.dist_eq, dist_eq_norm, add_sub_add_right_eq_sub] using
            hh.dist_le_mul (x + g) (y + g)
      _ = (K : ℝ) * dist x y := by simp [dist_eq_norm]

private lemma gaussianSmoothTarget_eq_integral_volume {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) (h : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    gaussianSmoothTarget S h x =
      ∫ w : EuclideanSpace ℝ (Fin d),
        h w * TauCeti.Probability.multivariateGaussianPDFReal 0 S (w - x) ∂volume := by
  rw [gaussianSmoothTarget_def, TauCeti.Probability.multivariateGaussian_eq_withDensity hS 0,
    integral_withDensity_eq_integral_toReal_smul
      (TauCeti.Probability.measurable_multivariateGaussianPDF 0 S)
      (ae_of_all _ fun _ ↦ TauCeti.Probability.multivariateGaussianPDF_lt_top 0 S _)]
  simp_rw [TauCeti.Probability.toReal_multivariateGaussianPDF, smul_eq_mul,
    mul_comm (TauCeti.Probability.multivariateGaussianPDFReal 0 S _) (h _)]
  have heq : (fun g : EuclideanSpace ℝ (Fin d) ↦
      h (x + g) * TauCeti.Probability.multivariateGaussianPDFReal 0 S g) =
      fun g ↦ (fun w ↦
        h w * TauCeti.Probability.multivariateGaussianPDFReal 0 S (w - x)) (x + g) := by
    ext g
    simp [add_sub_cancel_left]
  rw [heq]
  exact integral_add_left_eq_self (μ := volume)
    (fun w ↦ h w * TauCeti.Probability.multivariateGaussianPDFReal 0 S (w - x)) x

private def gaussianScoreCLM {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (g : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  let T := Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹
  let inSL : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := innerSL ℝ
  (inSL (T g)).smulRight (inSL (T g)) - inSL.comp T

private lemma continuous_gaussianScoreCLM {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) :
    Continuous (gaussianScoreCLM S) := by
  let T := Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹
  let inSL : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := innerSL ℝ
  let smL := ContinuousLinearMap.smulRightL ℝ
    (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
  have heq : gaussianScoreCLM S = fun g ↦ smL (inSL (T g)) (inSL (T g)) - inSL.comp T := rfl
  rw [heq]
  have h1 : Continuous fun g ↦ inSL (T g) := inSL.continuous.comp T.continuous
  exact (smL.continuous₂.comp (h1.prodMk h1)).sub continuous_const

private lemma gaussianScoreCLM_apply_apply {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) (g u v : EuclideanSpace ℝ (Fin d)) :
    gaussianScoreCLM S g u v =
      ⟪u, S⁻¹.toEuclideanLin g⟫_ℝ * ⟪v, S⁻¹.toEuclideanLin g⟫_ℝ -
        ⟪u, S⁻¹.toEuclideanLin v⟫_ℝ := by
  have hsymm : S⁻¹.IsHermitian := hS.inv.isHermitian
  have hcomm (z : EuclideanSpace ℝ (Fin d)) :
      ⟪S⁻¹.toEuclideanLin g, z⟫_ℝ = ⟪z, S⁻¹.toEuclideanLin g⟫_ℝ := real_inner_comm _ _
  have huv : ⟪S⁻¹.toEuclideanLin u, v⟫_ℝ = ⟪u, S⁻¹.toEuclideanLin v⟫_ℝ :=
    (Matrix.inner_toEuclideanLin_comm hsymm u v).symm
  simp only [gaussianScoreCLM, sub_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, ContinuousLinearMap.comp_apply, Matrix.toEuclideanCLM_apply, smul_eq_mul]
  change (innerSL ℝ (S⁻¹.toEuclideanLin g) u) * (innerSL ℝ (S⁻¹.toEuclideanLin g) v) -
      innerSL ℝ (S⁻¹.toEuclideanLin u) v = _
  simp only [innerSL_apply_apply, hcomm, huv]

private lemma norm_smulRight_clm_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (c : E →L[ℝ] ℝ) (f : F) :
    ‖c.smulRight f‖ ≤ ‖c‖ * ‖f‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ by
    rw [ContinuousLinearMap.smulRight_apply, norm_smul, Real.norm_eq_abs]
    calc |c v| * ‖f‖ ≤ (‖c‖ * ‖v‖) * ‖f‖ :=
          mul_le_mul_of_nonneg_right (by simpa only [Real.norm_eq_abs] using c.le_opNorm v)
            (norm_nonneg _)
      _ = ‖c‖ * ‖f‖ * ‖v‖ := by ring

private lemma norm_gaussianScoreCLM_le {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (g : EuclideanSpace ℝ (Fin d)) :
    ‖gaussianScoreCLM S g‖ ≤ ‖S⁻¹‖ ^ 2 * ‖g‖ ^ 2 + ‖S⁻¹‖ := by
  let T := Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹
  let inSL : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := innerSL ℝ
  have hT_norm : ‖T‖ = ‖S⁻¹‖ := Matrix.l2_opNorm_toEuclideanCLM S⁻¹
  have h1 : ‖(inSL (T g)).smulRight (inSL (T g))‖ ≤ ‖S⁻¹‖ ^ 2 * ‖g‖ ^ 2 := by
    calc ‖(inSL (T g)).smulRight (inSL (T g))‖
        ≤ ‖inSL (T g)‖ * ‖inSL (T g)‖ := norm_smulRight_clm_le _ _
      _ = ‖T g‖ ^ 2 := by
          dsimp only [inSL]
          rw [innerSL_apply_norm, sq]
      _ ≤ (‖T‖ * ‖g‖) ^ 2 := by gcongr; exact T.le_opNorm g
      _ = ‖S⁻¹‖ ^ 2 * ‖g‖ ^ 2 := by rw [hT_norm, mul_pow]
  have h2 : ‖inSL.comp T‖ ≤ ‖S⁻¹‖ := by
    calc ‖inSL.comp T‖ ≤ ‖inSL‖ * ‖T‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * ‖S⁻¹‖ := by
          rw [hT_norm]
          exact mul_le_mul_of_nonneg_right
            (by simpa [inSL] using norm_innerSL_le (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin d)))
            (norm_nonneg _)
      _ = ‖S⁻¹‖ := one_mul _
  exact (norm_sub_le _ _).trans (add_le_add h1 h2)

private lemma hasFDerivAt_multivariateGaussianPDFReal_sub {d : ℕ}
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) (w x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun x' ↦ TauCeti.Probability.multivariateGaussianPDFReal 0 S (w - x'))
      (TauCeti.Probability.multivariateGaussianPDFReal 0 S (w - x) •
        innerSL ℝ (Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹ (w - x))) x := by
  let T := Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹
  have hsymm : S⁻¹.IsHermitian := hS.inv.isHermitian
  have hquad_z (z : EuclideanSpace ℝ (Fin d)) :
      HasFDerivAt (fun y ↦ ⟪y, T y⟫_ℝ) (2 • innerSL ℝ (T z)) z := by
    have hd := (hasFDerivAt_id z).inner ℝ (T.hasFDerivAt (x := z))
    refine hd.congr_fderiv ?_
    ext v
    have hcomm : ⟪z, T v⟫_ℝ = ⟪T z, v⟫_ℝ := by
      simp only [T, Matrix.toEuclideanCLM_apply]
      exact Matrix.inner_toEuclideanLin_comm hsymm z v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, id_eq, fderivInnerCLM_apply, nsmul_eq_mul, smul_apply,
      innerSL_apply_apply, hcomm, real_inner_comm v (T z)]
    ring
  have haff : HasFDerivAt (fun x' : EuclideanSpace ℝ (Fin d) ↦ w - x')
      (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) x := by
    refine ((hasFDerivAt_const w x).sub (hasFDerivAt_id (𝕜 := ℝ) x)).congr_fderiv ?_
    ext v
    simp
  have hcomp := (hquad_z (w - x)).comp x haff
  have hscale := (hcomp.const_mul (-(1 / 2 : ℝ))).exp.const_mul
    ((2 * Real.pi) ^ (-(Fintype.card (Fin d) : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2))
  refine (hscale.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun x' ↦ ?_)
  · ext v
    rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
    dsimp only [T]
    simp only [smul_apply, ContinuousLinearMap.comp_apply, neg_apply,
      ContinuousLinearMap.id_apply, nsmul_eq_mul, Nat.cast_ofNat, innerSL_apply_apply,
      smul_eq_mul, sub_zero, Matrix.toEuclideanCLM_apply, inner_neg_right,
      Function.comp_apply]
    have hexp : -(1 / 2 : ℝ) * ⟪w - x, S⁻¹.toEuclideanLin (w - x)⟫_ℝ =
        -⟪w - x, S⁻¹.toEuclideanLin (w - x)⟫_ℝ / 2 := by ring
    rw [hexp]
    ring
  · rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
    dsimp only [T]
    simp only [sub_zero, Matrix.toEuclideanCLM_apply, Function.comp_apply]
    congr 2
    ring

private lemma integrable_poly_exp_dom {d : ℕ} [NeZero d] {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) (x₀ : EuclideanSpace ℝ (Fin d)) (A₀ A₁ A₂ A₃ : ℝ) :
    Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
      (A₀ + A₁ * ‖w - x₀‖ + A₂ * ‖w - x₀‖ ^ 2 + A₃ * ‖w - x₀‖ ^ 3) *
        Real.exp (-‖w - x₀‖ ^ 2 /
          (2 * (Real.sqrt (2 / hS.inv.isHermitian.minEigenvalue)) ^ 2))) volume := by
  have ha : 0 < hS.inv.isHermitian.minEigenvalue := hS.inv.minEigenvalue_pos
  have hτ : 0 < Real.sqrt (2 / hS.inv.isHermitian.minEigenvalue) := by positivity
  let E : EuclideanSpace ℝ (Fin d) → ℝ := fun w ↦
    Real.exp (-‖w - x₀‖ ^ 2 / (2 * (Real.sqrt (2 / hS.inv.isHermitian.minEigenvalue)) ^ 2))
  have i0 : Integrable E volume := by
    simpa [E] using integrable_norm_pow_mul_exp_volume hτ x₀ 0
  have i1 : Integrable (fun w ↦ ‖w - x₀‖ * E w) volume := by
    simpa [E] using integrable_norm_pow_mul_exp_volume hτ x₀ 1
  have i2 : Integrable (fun w ↦ ‖w - x₀‖ ^ 2 * E w) volume :=
    integrable_norm_pow_mul_exp_volume hτ x₀ 2
  have i3 : Integrable (fun w ↦ ‖w - x₀‖ ^ 3 * E w) volume :=
    integrable_norm_pow_mul_exp_volume hτ x₀ 3
  have hsum := (((i0.const_mul A₀).add (i1.const_mul A₁)).add (i2.const_mul A₂)).add
    (i3.const_mul A₃)
  refine hsum.congr (ae_of_all _ fun w ↦ ?_)
  change A₀ * E w + A₁ * (‖w - x₀‖ * E w) + A₂ * (‖w - x₀‖ ^ 2 * E w) +
      A₃ * (‖w - x₀‖ ^ 3 * E w) =
    (A₀ + A₁ * ‖w - x₀‖ + A₂ * ‖w - x₀‖ ^ 2 + A₃ * ‖w - x₀‖ ^ 3) * E w
  ring

private lemma hasFDerivAt_gaussianSmoothTarget_steps {d : ℕ} [NeZero d]
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : LipschitzWith 1 h) (x₀ : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (gaussianSmoothTarget S h)
      (∫ w : EuclideanSpace ℝ (Fin d),
        (h w * TauCeti.Probability.multivariateGaussianPDFReal 0 S (w - x₀)) •
          innerSL ℝ (Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹ (w - x₀)) ∂volume) x₀ ∧
    HasFDerivAt (fderiv ℝ (gaussianSmoothTarget S h))
      (∫ w : EuclideanSpace ℝ (Fin d),
        (h w * TauCeti.Probability.multivariateGaussianPDFReal 0 S (w - x₀)) •
          gaussianScoreCLM S (w - x₀) ∂volume) x₀ ∧
    Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
      (h w * TauCeti.Probability.multivariateGaussianPDFReal 0 S (w - x₀)) •
        gaussianScoreCLM S (w - x₀)) volume ∧
    ContinuousAt (fun x ↦ ∫ w : EuclideanSpace ℝ (Fin d),
      (h w * TauCeti.Probability.multivariateGaussianPDFReal 0 S (w - x)) •
        gaussianScoreCLM S (w - x) ∂volume) x₀ ∧
    Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
      (h w * TauCeti.Probability.multivariateGaussianPDFReal 0 S (w - x₀)) •
        innerSL ℝ (Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹ (w - x₀))) volume := by
  let T := Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹
  let κ : ℝ := (2 * Real.pi) ^ (-(Fintype.card (Fin d) : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)
  have hκ_pos : 0 < κ := by
    have := hS.det_pos
    dsimp only [κ]
    positivity
  let a := hS.inv.isHermitian.minEigenvalue
  have ha : 0 < a := hS.inv.minEigenvalue_pos
  let τ := Real.sqrt (2 / a)
  let Cₑ : ℝ := κ * Real.exp (a / 2)
  have hCₑ_nn : 0 ≤ Cₑ := by positivity
  let M₀ : ℝ := |h 0| + ‖x₀‖
  have hM₀_nn : 0 ≤ M₀ := by positivity
  have hw_le (w : EuclideanSpace ℝ (Fin d)) : |h w| ≤ M₀ + ‖w - x₀‖ := by
    have h0 : |h w - h 0| ≤ ‖w‖ := by
      simpa [Real.dist_eq, dist_eq_norm] using hh.dist_le_mul w 0
    have h1 : |h w| ≤ |h 0| + |h w - h 0| := by
      have : h w = h 0 + (h w - h 0) := by ring
      exact (congrArg abs this).le.trans (abs_add_le _ _)
    have h2 : ‖w‖ ≤ ‖x₀‖ + ‖w - x₀‖ := by
      simpa [add_sub_cancel] using norm_add_le x₀ (w - x₀)
    linarith
  have hpdf_le (x w : EuclideanSpace ℝ (Fin d)) (hx : x ∈ ball x₀ 1) :
      TauCeti.Probability.multivariateGaussianPDFReal 0 S (w - x) ≤
        Cₑ * Real.exp (-‖w - x₀‖ ^ 2 / (2 * τ ^ 2)) := by
    have hexp := exp_inv_quad_le_ball hS x₀ hx (w := w)
    simp only [TauCeti.Probability.multivariateGaussianPDFReal_def, sub_zero]
    calc κ * Real.exp (-⟪w - x, S⁻¹.toEuclideanLin (w - x)⟫_ℝ / 2)
        ≤ κ * (Real.exp (a / 2) * Real.exp (-‖w - x₀‖ ^ 2 / (2 * τ ^ 2))) :=
          mul_le_mul_of_nonneg_left hexp hκ_pos.le
      _ = Cₑ * Real.exp (-‖w - x₀‖ ^ 2 / (2 * τ ^ 2)) := by ring
  let F₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ := fun x w ↦
    h w * TauCeti.Probability.multivariateGaussianPDFReal 0 S (w - x)
  let F₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := fun x w ↦
    (h w * TauCeti.Probability.multivariateGaussianPDFReal 0 S (w - x)) • innerSL ℝ (T (w - x))
  let F₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := fun x w ↦
    (h w * TauCeti.Probability.multivariateGaussianPDFReal 0 S (w - x)) •
      gaussianScoreCLM S (w - x)
  have hψ_eq : gaussianSmoothTarget S h = fun x ↦ ∫ w, F₀ x w ∂volume :=
    funext fun x ↦ gaussianSmoothTarget_eq_integral_volume hS h x
  have hcont_pdf := continuous_multivariateGaussianPDFReal (0 : EuclideanSpace ℝ (Fin d)) S
  have hF₀_cont (x : EuclideanSpace ℝ (Fin d)) : Continuous (F₀ x) :=
    hh.continuous.mul (hcont_pdf.comp (continuous_id.sub continuous_const))
  have hF₁_cont (x : EuclideanSpace ℝ (Fin d)) : Continuous (F₁ x) :=
    (hF₀_cont x).smul ((innerSL ℝ).continuous.comp
      (T.continuous.comp (continuous_id.sub continuous_const)))
  have hF₂_cont (x : EuclideanSpace ℝ (Fin d)) : Continuous (F₂ x) :=
    (hF₀_cont x).smul ((continuous_gaussianScoreCLM S).comp (continuous_id.sub continuous_const))
  let dom₁ : EuclideanSpace ℝ (Fin d) → ℝ := fun w ↦
    (Cₑ * ‖S⁻¹‖ * M₀ + Cₑ * ‖S⁻¹‖ * (M₀ + 1) * ‖w - x₀‖ + Cₑ * ‖S⁻¹‖ * ‖w - x₀‖ ^ 2 +
      0 * ‖w - x₀‖ ^ 3) * Real.exp (-‖w - x₀‖ ^ 2 / (2 * τ ^ 2))
  let dom₂ : EuclideanSpace ℝ (Fin d) → ℝ := fun w ↦
    (Cₑ * M₀ * (‖S⁻¹‖ ^ 2 + ‖S⁻¹‖) +
      Cₑ * (2 * M₀ * ‖S⁻¹‖ ^ 2 + ‖S⁻¹‖ ^ 2 + ‖S⁻¹‖) * ‖w - x₀‖ +
      Cₑ * (M₀ * ‖S⁻¹‖ ^ 2 + 2 * ‖S⁻¹‖ ^ 2) * ‖w - x₀‖ ^ 2 +
      Cₑ * ‖S⁻¹‖ ^ 2 * ‖w - x₀‖ ^ 3) * Real.exp (-‖w - x₀‖ ^ 2 / (2 * τ ^ 2))
  have hdom₁_int : Integrable dom₁ volume := integrable_poly_exp_dom hS x₀ _ _ _ _
  have hdom₂_int : Integrable dom₂ volume := integrable_poly_exp_dom hS x₀ _ _ _ _
  have hnorm_sub (x w : EuclideanSpace ℝ (Fin d)) (hx : x ∈ ball x₀ 1) :
      ‖w - x‖ ≤ ‖w - x₀‖ + 1 := by
    rw [mem_ball, dist_eq_norm] at hx
    have h1 := norm_sub_le (w - x₀) (x - x₀)
    rw [show (w - x₀) - (x - x₀) = w - x by abel] at h1
    linarith
  have hF₁_bound (w x : EuclideanSpace ℝ (Fin d)) (hx : x ∈ ball x₀ 1) :
      ‖F₁ x w‖ ≤ dom₁ w := by
    have hpdf_nn := TauCeti.Probability.multivariateGaussianPDFReal_nonneg
      (0 : EuclideanSpace ℝ (Fin d)) S (w - x)
    dsimp only [F₁]
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hpdf_nn, innerSL_apply_norm]
    have hT_le : ‖T (w - x)‖ ≤ ‖S⁻¹‖ * (‖w - x₀‖ + 1) := by
      calc ‖T (w - x)‖ ≤ ‖T‖ * ‖w - x‖ := T.le_opNorm _
        _ = ‖S⁻¹‖ * ‖w - x‖ := by rw [Matrix.l2_opNorm_toEuclideanCLM]
        _ ≤ ‖S⁻¹‖ * (‖w - x₀‖ + 1) :=
            mul_le_mul_of_nonneg_left (hnorm_sub x w hx) (norm_nonneg _)
    calc |h w| * TauCeti.Probability.multivariateGaussianPDFReal 0 S (w - x) * ‖T (w - x)‖
        ≤ (M₀ + ‖w - x₀‖) * (Cₑ * Real.exp (-‖w - x₀‖ ^ 2 / (2 * τ ^ 2))) *
            (‖S⁻¹‖ * (‖w - x₀‖ + 1)) := by
          have h1 := mul_le_mul (hw_le w) (hpdf_le x w hx) hpdf_nn (by positivity)
          exact mul_le_mul h1 hT_le (norm_nonneg _) (by positivity)
      _ = dom₁ w := by dsimp only [dom₁]; ring
  have hF₂_bound (w x : EuclideanSpace ℝ (Fin d)) (hx : x ∈ ball x₀ 1) :
      ‖F₂ x w‖ ≤ dom₂ w := by
    have hpdf_nn := TauCeti.Probability.multivariateGaussianPDFReal_nonneg
      (0 : EuclideanSpace ℝ (Fin d)) S (w - x)
    dsimp only [F₂]
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hpdf_nn]
    have hsc_le : ‖gaussianScoreCLM S (w - x)‖ ≤ ‖S⁻¹‖ ^ 2 * (‖w - x₀‖ + 1) ^ 2 + ‖S⁻¹‖ := by
      refine (norm_gaussianScoreCLM_le S (w - x)).trans ?_
      have hsq : ‖w - x‖ ^ 2 ≤ (‖w - x₀‖ + 1) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hnorm_sub x w hx) 2
      gcongr
    calc |h w| * TauCeti.Probability.multivariateGaussianPDFReal 0 S (w - x) *
            ‖gaussianScoreCLM S (w - x)‖
        ≤ (M₀ + ‖w - x₀‖) * (Cₑ * Real.exp (-‖w - x₀‖ ^ 2 / (2 * τ ^ 2))) *
            (‖S⁻¹‖ ^ 2 * (‖w - x₀‖ + 1) ^ 2 + ‖S⁻¹‖) := by
          have h1 := mul_le_mul (hw_le w) (hpdf_le x w hx) hpdf_nn (by positivity)
          exact mul_le_mul h1 hsc_le (norm_nonneg _) (by positivity)
      _ = dom₂ w := by dsimp only [dom₂]; ring
  have hF₀_int (x : EuclideanSpace ℝ (Fin d)) : Integrable (F₀ x) volume := by
    have hτ' : 0 < τ := by dsimp only [τ]; positivity
    have hdom_x : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
        (κ * Real.exp (hS.inv.isHermitian.minEigenvalue / 2)) *
          ((|h 0| + ‖x‖) * Real.exp (-‖w - x‖ ^ 2 /
            (2 * (Real.sqrt (2 / hS.inv.isHermitian.minEigenvalue)) ^ 2)) +
           ‖w - x‖ * Real.exp (-‖w - x‖ ^ 2 /
            (2 * (Real.sqrt (2 / hS.inv.isHermitian.minEigenvalue)) ^ 2)))) volume := by
      have j0 := integrable_norm_pow_mul_exp_volume hτ' x 0
      have j1 := integrable_norm_pow_mul_exp_volume hτ' x 1
      simp only [pow_zero, one_mul, pow_one] at j0 j1
      exact ((j0.const_mul (|h 0| + ‖x‖)).add j1).const_mul _
    refine hdom_x.mono' (hF₀_cont x).aestronglyMeasurable (ae_of_all _ fun w ↦ ?_)
    have hexp := exp_inv_quad_le_ball hS x (mem_ball_self zero_lt_one) (w := w)
    have hhw : |h w| ≤ |h 0| + ‖x‖ + ‖w - x‖ := by
      have h0 : |h w - h 0| ≤ ‖w‖ := by
        simpa [Real.dist_eq, dist_eq_norm] using hh.dist_le_mul w 0
      have h1 : |h w| ≤ |h 0| + |h w - h 0| := by
        have : h w = h 0 + (h w - h 0) := by ring
        exact (congrArg abs this).le.trans (abs_add_le _ _)
      have h2 : ‖w‖ ≤ ‖x‖ + ‖w - x‖ := by
        simpa [add_sub_cancel] using norm_add_le x (w - x)
      linarith
    have hpdf_nn := TauCeti.Probability.multivariateGaussianPDFReal_nonneg
      (0 : EuclideanSpace ℝ (Fin d)) S (w - x)
    dsimp only [F₀]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hpdf_nn]
    simp only [TauCeti.Probability.multivariateGaussianPDFReal_def, sub_zero]
    calc |h w| * (κ * Real.exp (-⟪w - x, S⁻¹.toEuclideanLin (w - x)⟫_ℝ / 2))
        ≤ (|h 0| + ‖x‖ + ‖w - x‖) *
            (κ * (Real.exp (hS.inv.isHermitian.minEigenvalue / 2) *
              Real.exp (-‖w - x‖ ^ 2 /
                (2 * (Real.sqrt (2 / hS.inv.isHermitian.minEigenvalue)) ^ 2)))) := by
          refine mul_le_mul hhw (mul_le_mul_of_nonneg_left hexp hκ_pos.le)
            (mul_nonneg hκ_pos.le (Real.exp_nonneg _)) (by positivity)
      _ = (κ * Real.exp (hS.inv.isHermitian.minEigenvalue / 2)) *
            ((|h 0| + ‖x‖) * Real.exp (-‖w - x‖ ^ 2 /
              (2 * (Real.sqrt (2 / hS.inv.isHermitian.minEigenvalue)) ^ 2)) +
             ‖w - x‖ * Real.exp (-‖w - x‖ ^ 2 /
              (2 * (Real.sqrt (2 / hS.inv.isHermitian.minEigenvalue)) ^ 2))) := by ring
  have hdiff₁_global (x : EuclideanSpace ℝ (Fin d)) :
      HasFDerivAt (gaussianSmoothTarget S h) (∫ w, F₁ x w ∂volume) x := by
    let Mₓ : ℝ := |h 0| + ‖x‖
    let d₁ₓ : EuclideanSpace ℝ (Fin d) → ℝ := fun w ↦
      (Cₑ * ‖S⁻¹‖ * Mₓ + Cₑ * ‖S⁻¹‖ * (Mₓ + 1) * ‖w - x‖ + Cₑ * ‖S⁻¹‖ * ‖w - x‖ ^ 2 +
        0 * ‖w - x‖ ^ 3) * Real.exp (-‖w - x‖ ^ 2 / (2 * τ ^ 2))
    have hd₁ₓ_int : Integrable d₁ₓ volume := integrable_poly_exp_dom hS x _ _ _ _
    have hboundₓ : ∀ᵐ w ∂volume, ∀ y ∈ ball x 1, ‖F₁ y w‖ ≤ d₁ₓ w :=
      ae_of_all _ fun w y hy ↦ by
        have hpdf_nn := TauCeti.Probability.multivariateGaussianPDFReal_nonneg
          (0 : EuclideanSpace ℝ (Fin d)) S (w - y)
        dsimp only [F₁]
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hpdf_nn, innerSL_apply_norm]
        have hw_x : |h w| ≤ Mₓ + ‖w - x‖ := by
          have h0 : |h w - h 0| ≤ ‖w‖ := by
            simpa [Real.dist_eq, dist_eq_norm] using hh.dist_le_mul w 0
          have h1 : |h w| ≤ |h 0| + |h w - h 0| := by
            have : h w = h 0 + (h w - h 0) := by ring
            exact (congrArg abs this).le.trans (abs_add_le _ _)
          have h2 : ‖w‖ ≤ ‖x‖ + ‖w - x‖ := by
            simpa [add_sub_cancel] using norm_add_le x (w - x)
          linarith
        have hny : ‖w - y‖ ≤ ‖w - x‖ + 1 := by
          rw [mem_ball, dist_eq_norm] at hy
          have h1 := norm_sub_le (w - x) (y - x)
          rw [show (w - x) - (y - x) = w - y by abel] at h1
          linarith
        have hpdf_y : TauCeti.Probability.multivariateGaussianPDFReal 0 S (w - y) ≤
            Cₑ * Real.exp (-‖w - x‖ ^ 2 / (2 * τ ^ 2)) := by
          have hexp := exp_inv_quad_le_ball hS x hy (w := w)
          simp only [TauCeti.Probability.multivariateGaussianPDFReal_def, sub_zero]
          calc κ * Real.exp (-⟪w - y, S⁻¹.toEuclideanLin (w - y)⟫_ℝ / 2)
              ≤ κ * (Real.exp (a / 2) * Real.exp (-‖w - x‖ ^ 2 / (2 * τ ^ 2))) :=
                mul_le_mul_of_nonneg_left hexp hκ_pos.le
            _ = Cₑ * Real.exp (-‖w - x‖ ^ 2 / (2 * τ ^ 2)) := by ring
        have hT_le : ‖T (w - y)‖ ≤ ‖S⁻¹‖ * (‖w - x‖ + 1) := by
          calc ‖T (w - y)‖ ≤ ‖T‖ * ‖w - y‖ := T.le_opNorm _
            _ = ‖S⁻¹‖ * ‖w - y‖ := by rw [Matrix.l2_opNorm_toEuclideanCLM]
            _ ≤ ‖S⁻¹‖ * (‖w - x‖ + 1) :=
                mul_le_mul_of_nonneg_left hny (norm_nonneg _)
        calc |h w| * TauCeti.Probability.multivariateGaussianPDFReal 0 S (w - y) * ‖T (w - y)‖
            ≤ (Mₓ + ‖w - x‖) * (Cₑ * Real.exp (-‖w - x‖ ^ 2 / (2 * τ ^ 2))) *
                (‖S⁻¹‖ * (‖w - x‖ + 1)) := by
              have h1 := mul_le_mul hw_x hpdf_y hpdf_nn (by
                have hMₓ : 0 ≤ Mₓ := by positivity
                positivity)
              exact mul_le_mul h1 hT_le (norm_nonneg _) (by positivity)
          _ = d₁ₓ w := by dsimp only [d₁ₓ]; ring
    have hdiff_pt : ∀ᵐ w ∂volume, ∀ y ∈ ball x 1, HasFDerivAt (F₀ · w) (F₁ y w) y :=
      ae_of_all _ fun w y _ ↦ by
        have hpd := (hasFDerivAt_multivariateGaussianPDFReal_sub hS w y).const_mul (h w)
        refine hpd.congr_fderiv ?_
        ext v
        dsimp only [F₁, T]
        simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, Matrix.toEuclideanCLM_apply]
        ring
    rw [hψ_eq]
    exact hasFDerivAt_integral_of_dominated_of_fderiv_le (ball_mem_nhds x zero_lt_one)
      (Eventually.of_forall fun y ↦ (hF₀_cont y).aestronglyMeasurable) (hF₀_int x)
      (hF₁_cont x).aestronglyMeasurable hboundₓ hd₁ₓ_int hdiff_pt
  have hfderiv_eq : fderiv ℝ (gaussianSmoothTarget S h) = fun x ↦ ∫ w, F₁ x w ∂volume :=
    funext fun x ↦ (hdiff₁_global x).fderiv
  have hF₁_int : Integrable (F₁ x₀) volume :=
    hdom₁_int.mono' (hF₁_cont x₀).aestronglyMeasurable
      (ae_of_all _ fun w ↦ hF₁_bound w x₀ (mem_ball_self zero_lt_one))
  have hF₂_int : Integrable (F₂ x₀) volume :=
    hdom₂_int.mono' (hF₂_cont x₀).aestronglyMeasurable
      (ae_of_all _ fun w ↦ hF₂_bound w x₀ (mem_ball_self zero_lt_one))
  have hdiff₂_pt : ∀ᵐ w ∂volume, ∀ x ∈ ball x₀ 1, HasFDerivAt (F₁ · w) (F₂ x w) x :=
    ae_of_all _ fun w x _ ↦ by
      have ha_deriv : HasFDerivAt
          (fun y ↦ h w * TauCeti.Probability.multivariateGaussianPDFReal 0 S (w - y))
          ((h w * TauCeti.Probability.multivariateGaussianPDFReal 0 S (w - x)) •
            innerSL ℝ (T (w - x))) x := by
        have h1 := (hasFDerivAt_multivariateGaussianPDFReal_sub hS w x).const_mul (h w)
        refine h1.congr_fderiv ?_
        ext v
        dsimp only [T]
        simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, Matrix.toEuclideanCLM_apply]
        ring
      let L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
        (innerSL ℝ : EuclideanSpace ℝ (Fin d) →L[ℝ]
          EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).comp T
      have hlin : (fun y : EuclideanSpace ℝ (Fin d) ↦ innerSL ℝ (T (w - y))) =
          fun y ↦ innerSL ℝ (T w) - L y := by
        ext y v
        simp [L, map_sub]
      have hb_deriv :=
        ((hasFDerivAt_const (innerSL ℝ (T w)) x).sub L.hasFDerivAt).congr_of_eventuallyEq
          (Eventually.of_forall fun y ↦ congrFun hlin y)
      refine (ha_deriv.smul hb_deriv).congr_fderiv ?_
      ext u v
      have hin (a b : EuclideanSpace ℝ (Fin d)) :
          ((innerSL ℝ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) a) b =
            ⟪a, b⟫_ℝ :=
        innerSL_apply_apply ℝ a b
      simp only [F₂, gaussianScoreCLM, add_apply, smul_apply, neg_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply, sub_apply,
        smul_eq_mul, zero_sub, L]
      rw [hin (T u) v, hin (T (w - x)) u, hin (T (w - x)) v]
      ring
  have hdiff₂ : HasFDerivAt (fderiv ℝ (gaussianSmoothTarget S h)) (∫ w, F₂ x₀ w ∂volume) x₀ := by
    rw [hfderiv_eq]
    exact hasFDerivAt_integral_of_dominated_of_fderiv_le (ball_mem_nhds x₀ zero_lt_one)
      (Eventually.of_forall fun y ↦ (hF₁_cont y).aestronglyMeasurable) hF₁_int
      (hF₂_cont x₀).aestronglyMeasurable (ae_of_all _ hF₂_bound) hdom₂_int hdiff₂_pt
  have hcont₂ : ContinuousAt (fun x ↦ ∫ w, F₂ x w ∂volume) x₀ := by
    refine continuousAt_of_dominated
      (Eventually.of_forall fun y ↦ (hF₂_cont y).aestronglyMeasurable)
      (Filter.Eventually.mono (ball_mem_nhds x₀ zero_lt_one) fun y hy ↦
        ae_of_all _ fun w ↦ hF₂_bound w y hy)
      hdom₂_int (ae_of_all _ fun w ↦ ?_)
    have hc_pdf : ContinuousAt
        (fun x ↦ h w * TauCeti.Probability.multivariateGaussianPDFReal 0 S (w - x)) x₀ :=
      (continuousAt_const.mul (hcont_pdf.continuousAt.comp
        (continuousAt_const.sub continuousAt_id)))
    have hc_sc : ContinuousAt (fun x ↦ gaussianScoreCLM S (w - x)) x₀ :=
      (continuous_gaussianScoreCLM S).continuousAt.comp (continuousAt_const.sub continuousAt_id)
    exact hc_pdf.smul hc_sc
  exact ⟨hdiff₁_global x₀, hdiff₂, hF₂_int, hcont₂, hF₁_int⟩

/-- `ψ(x) = 𝔼[h(x + G)]` is of class `C²` for `S ≻ 0` and `1`-Lipschitz `h`. -/
theorem contDiff_gaussianSmoothTarget {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : LipschitzWith 1 h) :
    ContDiff ℝ 2 (gaussianSmoothTarget S h) := by
  by_cases hd : d = 0
  · subst hd
    have hconst : gaussianSmoothTarget S h = fun _ ↦ gaussianSmoothTarget S h 0 := by
      ext x
      rw [Subsingleton.elim x 0]
    rw [hconst]
    exact contDiff_const
  · have : NeZero d := ⟨hd⟩
    have h1 : ∀ x, HasFDerivAt (gaussianSmoothTarget S h)
        (fderiv ℝ (gaussianSmoothTarget S h) x) x := fun x ↦
      (hasFDerivAt_gaussianSmoothTarget_steps hS hh x).1.fderiv ▸
        (hasFDerivAt_gaussianSmoothTarget_steps hS hh x).1
    have h2 : ∀ x, HasFDerivAt (fderiv ℝ (gaussianSmoothTarget S h))
        (∫ w : EuclideanSpace ℝ (Fin d),
          (h w * TauCeti.Probability.multivariateGaussianPDFReal 0 S (w - x)) •
            gaussianScoreCLM S (w - x) ∂volume) x := fun x ↦
      (hasFDerivAt_gaussianSmoothTarget_steps hS hh x).2.1
    have hcont2 : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦
        ∫ w : EuclideanSpace ℝ (Fin d),
          (h w * TauCeti.Probability.multivariateGaussianPDFReal 0 S (w - x)) •
            gaussianScoreCLM S (w - x) ∂volume :=
      continuous_iff_continuousAt.mpr fun x ↦
        (hasFDerivAt_gaussianSmoothTarget_steps hS hh x).2.2.2.1
    rw [show (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 by rfl,
      contDiff_succ_iff_hasFDerivAt]
    refine ⟨fderiv ℝ (gaussianSmoothTarget S h), ?_, h1⟩
    rw [show (((1 : ℕ) : WithTop ℕ∞)) = ((0 : ℕ) : WithTop ℕ∞) + 1 by rfl,
      contDiff_succ_iff_hasFDerivAt]
    exact ⟨_, contDiff_zero.mpr hcont2, h2⟩

/-- Second-order Gaussian integration by parts:
`D²ψ(x)(u, v) = 𝔼[h(x + G) * ((uᵀ S⁻¹ G)(vᵀ S⁻¹ G) - uᵀ S⁻¹ v)]`. -/
theorem fderiv_fderiv_gaussianSmoothTarget_apply {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : LipschitzWith 1 h)
    (x u v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fderiv ℝ (gaussianSmoothTarget S h)) x u v =
      ∫ g, h (x + g) *
        (⟪u, S⁻¹.toEuclideanLin g⟫_ℝ * ⟪v, S⁻¹.toEuclideanLin g⟫_ℝ -
          ⟪u, S⁻¹.toEuclideanLin v⟫_ℝ)
        ∂(ProbabilityTheory.multivariateGaussian 0 S) := by
  by_cases hd : d = 0
  · subst hd
    have hu : u = 0 := Subsingleton.elim u 0
    have hv : v = 0 := Subsingleton.elim v 0
    simp [hu, hv]
  · have : NeZero d := ⟨hd⟩
    have hstep := hasFDerivAt_gaussianSmoothTarget_steps hS hh x
    rw [hstep.2.1.fderiv]
    let ev : (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.apply ℝ ℝ v).comp
        (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) u)
    have hcomm := ev.integral_comp_comm hstep.2.2.1
    change ev (∫ w, _ ∂volume) = _
    rw [← hcomm]
    have hev_eq : (fun w : EuclideanSpace ℝ (Fin d) ↦
        ev ((h w * TauCeti.Probability.multivariateGaussianPDFReal 0 S (w - x)) •
          gaussianScoreCLM S (w - x))) =
        fun w ↦ TauCeti.Probability.multivariateGaussianPDFReal 0 S (w - x) *
          (h w * (⟪u, S⁻¹.toEuclideanLin (w - x)⟫_ℝ * ⟪v, S⁻¹.toEuclideanLin (w - x)⟫_ℝ -
            ⟪u, S⁻¹.toEuclideanLin v⟫_ℝ)) := by
      ext w
      simp only [ev, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
        smul_apply, smul_eq_mul, gaussianScoreCLM_apply_apply hS]
      ring
    rw [hev_eq, ← integral_add_left_eq_self (μ := volume) _ x,
      TauCeti.Probability.multivariateGaussian_eq_withDensity hS 0,
      integral_withDensity_eq_integral_toReal_smul
        (TauCeti.Probability.measurable_multivariateGaussianPDF 0 S)
        (ae_of_all _ fun _ ↦ TauCeti.Probability.multivariateGaussianPDF_lt_top 0 S _)]
    simp_rw [TauCeti.Probability.toReal_multivariateGaussianPDF, smul_eq_mul, add_sub_cancel_left]

theorem integrable_norm_pow_multivariateGaussian {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (k : ℕ) :
    Integrable (fun g : EuclideanSpace ℝ (Fin d) ↦ ‖g‖ ^ k)
      (ProbabilityTheory.multivariateGaussian 0 S) := by
  cases k with
  | zero => simp
  | succ m =>
    have hmem : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
        ((m + 1 : ℕ) : ℝ≥0∞) (ProbabilityTheory.multivariateGaussian 0 S) :=
      IsGaussian.memLp_id _ _ (by simp)
    simpa using hmem.integrable_norm_pow (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m))

theorem integrable_comp_mul_inner_inv {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : LipschitzWith 1 h)
    (x u : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun g : EuclideanSpace ℝ (Fin d) ↦ h (x + g) * ⟪u, S⁻¹.toEuclideanLin g⟫_ℝ)
      (ProbabilityTheory.multivariateGaussian 0 S) := by
  let C₀ : ℝ := (|h 0| + ‖x‖) * ‖S⁻¹‖ * ‖u‖
  let C₁ : ℝ := ‖S⁻¹‖ * ‖u‖
  have hdom : Integrable (fun g : EuclideanSpace ℝ (Fin d) ↦
      C₀ * ‖g‖ + C₁ * ‖g‖ ^ 2) (ProbabilityTheory.multivariateGaussian 0 S) := by
    have h1 : Integrable (fun g : EuclideanSpace ℝ (Fin d) ↦ C₀ * ‖g‖)
        (ProbabilityTheory.multivariateGaussian 0 S) := by
      simpa only [pow_one] using (integrable_norm_pow_multivariateGaussian S 1).const_mul C₀
    have h2 : Integrable (fun g : EuclideanSpace ℝ (Fin d) ↦ C₁ * ‖g‖ ^ 2)
        (ProbabilityTheory.multivariateGaussian 0 S) :=
      (integrable_norm_pow_multivariateGaussian S 2).const_mul C₁
    exact h1.add h2
  have hm : AEStronglyMeasurable
      (fun g : EuclideanSpace ℝ (Fin d) ↦ h (x + g) * ⟪u, S⁻¹.toEuclideanLin g⟫_ℝ)
      (ProbabilityTheory.multivariateGaussian 0 S) :=
    ((hh.continuous.comp (continuous_const_add x)).mul
      (continuous_const.inner (Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹).continuous)).aestronglyMeasurable
  refine hdom.mono' hm (ae_of_all _ fun g ↦ ?_)
  have h0 : |h (x + g) - h 0| ≤ ‖x + g‖ := by
    simpa [Real.dist_eq, dist_eq_norm] using hh.dist_le_mul (x + g) 0
  have hhw : |h (x + g)| ≤ |h 0| + ‖x‖ + ‖g‖ := by
    have h1 : |h (x + g)| ≤ |h 0| + |h (x + g) - h 0| := by
      have : h (x + g) = h 0 + (h (x + g) - h 0) := by ring
      exact (congrArg abs this).le.trans (abs_add_le _ _)
    linarith [norm_add_le x g]
  have hin : |⟪u, S⁻¹.toEuclideanLin g⟫_ℝ| ≤ ‖S⁻¹‖ * ‖u‖ * ‖g‖ := by
    calc |⟪u, S⁻¹.toEuclideanLin g⟫_ℝ| ≤ ‖u‖ * ‖S⁻¹.toEuclideanLin g‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ ‖u‖ * (‖S⁻¹‖ * ‖g‖) := mul_le_mul_of_nonneg_left (by
          simpa [Matrix.toEuclideanCLM_apply, Matrix.l2_opNorm_toEuclideanCLM] using
            (Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹).le_opNorm g) (norm_nonneg _)
      _ = ‖S⁻¹‖ * ‖u‖ * ‖g‖ := by ring
  rw [Real.norm_eq_abs, abs_mul]
  calc |h (x + g)| * |⟪u, S⁻¹.toEuclideanLin g⟫_ℝ|
      ≤ (|h 0| + ‖x‖ + ‖g‖) * (‖S⁻¹‖ * ‖u‖ * ‖g‖) :=
        mul_le_mul hhw hin (abs_nonneg _) (by positivity)
    _ = C₀ * ‖g‖ + C₁ * ‖g‖ ^ 2 := by dsimp only [C₀, C₁]; ring

/-- First-order Gaussian integration by parts:
`Dψ(x)(u) = 𝔼[h(x + G) * (uᵀ S⁻¹ G)]`. -/
theorem fderiv_gaussianSmoothTarget_apply {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : LipschitzWith 1 h)
    (x u : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (gaussianSmoothTarget S h) x u =
      ∫ g, h (x + g) * ⟪u, S⁻¹.toEuclideanLin g⟫_ℝ
        ∂(ProbabilityTheory.multivariateGaussian 0 S) := by
  by_cases hd : d = 0
  · subst hd
    have hu : u = 0 := Subsingleton.elim u 0
    simp [hu]
  · have : NeZero d := ⟨hd⟩
    have hstep := hasFDerivAt_gaussianSmoothTarget_steps hS hh x
    rw [hstep.1.fderiv]
    let ev : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ u
    have hcomm := ev.integral_comp_comm hstep.2.2.2.2
    change ev (∫ w, _ ∂volume) = _
    rw [← hcomm]
    have hev_eq : (fun w : EuclideanSpace ℝ (Fin d) ↦
        ev ((h w * TauCeti.Probability.multivariateGaussianPDFReal 0 S (w - x)) •
          innerSL ℝ (Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹ (w - x)))) =
        fun w ↦ TauCeti.Probability.multivariateGaussianPDFReal 0 S (w - x) *
          (h w * ⟪u, S⁻¹.toEuclideanLin (w - x)⟫_ℝ) := by
      ext w
      simp only [ev, ContinuousLinearMap.apply_apply, smul_apply, smul_eq_mul,
        innerSL_apply_apply, Matrix.toEuclideanCLM_apply]
      rw [real_inner_comm (S⁻¹.toEuclideanLin (w - x)) u]
      ring
    rw [hev_eq, ← integral_add_left_eq_self (μ := volume) _ x,
      TauCeti.Probability.multivariateGaussian_eq_withDensity hS 0,
      integral_withDensity_eq_integral_toReal_smul
        (TauCeti.Probability.measurable_multivariateGaussianPDF 0 S)
        (ae_of_all _ fun _ ↦ TauCeti.Probability.multivariateGaussianPDF_lt_top 0 S _)]
    simp_rw [TauCeti.Probability.toReal_multivariateGaussianPDF, smul_eq_mul, add_sub_cancel_left]

end SmoothingCore

end Papers.arxiv_2609_39144
