module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zetai Cen, Chenfei Gu, Jin Zhu, Ting Li,
   Yunxiao Chen, Chengchun Shi, "Learning Perturbations to Extrapolate Your LLM",
   arXiv:2605.13284 (v1), https://arxiv.org/abs/2605.13284. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_13284.Model
public import Papers.arxiv_2605_13284.FisherConsistency
public import Papers.arxiv_2605_13284.OverparametrizedConsistency
public import Papers.arxiv_2605_13284.ErrataModels
public import Papers.arxiv_2605_13284.GaussianModel
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Counterexample to Unguarded Theorem 3 (`thm: normality_2`) of `arXiv:2605.13284v1`

This module formalizes `erratum_normality_counterexample`, showing on `EuclideanSpace ℝ (Fin 2)`
with `r₀ = 1`, normalized product-Gaussian `ContinuousPerturbModel` (`d = 3, L = 2, K = 1, r = 1`),
and i.i.d. observation process `(gpmP 3, gpmZ 3, gpmMu 3)` satisfying `HasPerturbedDGP` across the
entire stationary set `Γ*` that unguarded Theorem `thm: normality_2` (Appendix B.2, lines
1288–1298; proof lines 1717–1804) of Cen et al. (`arXiv:2605.13284v1`) fails even when
`AssCompact`, `AssSmoothJ`, `AssHessian`, `AssVariance` (`Σ̃ = !![2]`), Hessian symmetry,
alignment `(1 - Q Qᵀ) H = 0`, constant `H* = !![-1]`, constant `g* = ![0]`,
`γ_hat - Optimization.convexProj Γ* γ_hat ∈ range Q` everywhere, `d(γ_hat, Γ*) →p 0`,
`d(γ_hat, Γ*) = O_P(n⁻¹/²)`, and `√n ‖Ψ_n(γ_hat)‖ →p 0` all hold: when `γ* ↦ Qᵀ ψ(γ*; obs)`
varies along `Γ*`, a rotational phase estimator keeps `(√n • (Qᵀ γ_hat - g*)) 0 ≥ 0` everywhere,
contradicting convergence in distribution to `𝒩(0, (H*)⁻¹ Σ̃ (H*)⁻¹ᵀ)`.

## Source correspondence

* `thm: normality_2` (`arxiv_main.tex:1288-1298`, `1717-1804`) ↦ refuted by
  `erratum_normality_counterexample` (see `OverparametrizedNormality.lean` for the repaired theorem)
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix NNReal ProbabilityTheory Topology InnerProductSpace

namespace Papers.arxiv_2605_13284

section NormalityCounterexample

private abbrev ce2Rb : ℝ := 16 / 5
private abbrev ce2Gamma : Set (EuclideanSpace ℝ (Fin 2)) := boxSet2D 0 4
private abbrev ce2Gamma0 : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 8
private abbrev ce2Phi (t : ℝ) : ℝ := bump4 (ce2Rb ^ 2) t
private abbrev ce2Phi' (t : ℝ) : ℝ := bump4Deriv (ce2Rb ^ 2) t
private abbrev ce2Phi'' (t : ℝ) : ℝ := bump4Deriv2 (ce2Rb ^ 2) t

private def ce2M (θ β : ℝ) : TokenEmb 3 :=
  ![ce2Phi β, θ * Real.sin β, θ * Real.cos β]

private def ce2Model : ContinuousPerturbModel (EuclideanSpace ℝ (Fin 2)) ℝ ℝ 3 2 1 1 :=
  gaussianPerturbModel ce2M

private def ce2DmVec (γ : EuclideanSpace ℝ (Fin 2)) : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => ce2Phi' (γ 1) • e₁
  | 1 => Real.sin (γ 1) • e₀ + (γ 0 * Real.cos (γ 1)) • e₁
  | 2 => Real.cos (γ 1) • e₀ + (-γ 0 * Real.sin (γ 1)) • e₁

private lemma ce2_hm_fderiv (γ : EuclideanSpace ℝ (Fin 2)) (j : Fin 3) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ ce2M (x 0) (x 1) j)
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))) (ce2DmVec γ j)) γ := by
  have hp₀ : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) p₀ γ :=
    p₀.hasFDerivAt.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ (p₀_apply x).symm)
  have hsin : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (x 1))
      (Real.cos (γ 1) • p₁) γ := by
    simpa [zero_add] using hasFDerivAt_sin_coord1 0 γ
  have hcos : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (x 1))
      ((-Real.sin (γ 1)) • p₁) γ := by
    simpa [zero_add] using hasFDerivAt_cos_coord1 0 γ
  fin_cases j
  · have hp : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ ce2Phi (x 1))
        (ce2Phi' (γ 1) • p₁) γ := by
      simpa [zero_add] using hasFDerivAt_bump4_coord1 (ce2Rb ^ 2) 0 γ
    refine hp.congr_fderiv ?_
    change ce2Phi' (γ 1) • p₁ =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))) (ce2Phi' (γ 1) • e₁)
    rw [map_smul, e₁_def, toDual_toLp2, zero_smul, one_smul, zero_add]
  · refine (hp₀.mul hsin).congr_fderiv ?_
    change γ 0 • (Real.cos (γ 1) • p₁) + Real.sin (γ 1) • p₀ =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)))
        (Real.sin (γ 1) • e₀ + (γ 0 * Real.cos (γ 1)) • e₁)
    rw [map_add, map_smul, map_smul, e₀_def, e₁_def, toDual_toLp2, toDual_toLp2]
    ext v; simp; ring
  · refine (hp₀.mul hcos).congr_fderiv ?_
    change γ 0 • ((-Real.sin (γ 1)) • p₁) + Real.cos (γ 1) • p₀ =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)))
        (Real.cos (γ 1) • e₀ + (-γ 0 * Real.sin (γ 1)) • e₁)
    rw [map_add, map_smul, map_smul, e₀_def, e₁_def, toDual_toLp2, toDual_toLp2]
    ext v; simp; ring

private lemma ce2_hm_cont (θ : ℝ) (j : Fin 3) : Continuous (fun β : ℝ ↦ ce2M θ β j) := by
  fin_cases j
  · exact continuous_bump4 (ce2Rb ^ 2)
  · exact continuous_const.mul Real.continuous_sin
  · exact continuous_const.mul Real.continuous_cos

private lemma ce2_sampleScoreDiff_eq (γ : EuclideanSpace ℝ (Fin 2))
    (obs : PerturbTrainingObs 3 2 1 1) :
    sampleScoreDiff ce2Model γ obs = WithLp.toLp 2 ![
      -γ 0 + (Real.sin (γ 1) * obsD obs 1 + Real.cos (γ 1) * obsD obs 2),
      (obsD obs 0 - ce2Phi (γ 1)) * ce2Phi' (γ 1) +
        γ 0 * (Real.cos (γ 1) * obsD obs 1 - Real.sin (γ 1) * obsD obs 2)] := by
  rw [ce2Model, gp_sampleScoreDiff_eq ce2_hm_fderiv, Fin.sum_univ_three]
  have hsc := Real.sin_sq_add_cos_sq (γ 1)
  ext i; fin_cases i <;> dsimp
  · simp [ce2M, ce2DmVec, e₀_def, e₁_def]
    linear_combination -(γ 0) * hsc
  · simp [ce2M, ce2DmVec, e₀_def, e₁_def]; ring

private def ce2Psi' (γ : EuclideanSpace ℝ (Fin 2)) (obs : PerturbTrainingObs 3 2 1 1) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  let q := Real.cos (γ 1) * obsD obs 1 - Real.sin (γ 1) * obsD obs 2
  let r := -Real.sin (γ 1) * obsD obs 1 - Real.cos (γ 1) * obsD obs 2
  matCLM (-1) q q (-(ce2Phi' (γ 1)) ^ 2 + (obsD obs 0 - ce2Phi (γ 1)) * ce2Phi'' (γ 1) +
    γ 0 * r)

private lemma ce2_sampleScoreDiff_hasFDerivAt (γ : EuclideanSpace ℝ (Fin 2))
    (obs : PerturbTrainingObs 3 2 1 1) :
    HasFDerivAt (fun x ↦ sampleScoreDiff ce2Model x obs) (ce2Psi' γ obs) γ := by
  simp_rw [ce2_sampleScoreDiff_eq]
  let a := obsD obs 0; let b₁ := obsD obs 1; let b₂ := obsD obs 2
  have hp₀ : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) p₀ γ :=
    p₀.hasFDerivAt.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ (p₀_apply x).symm)
  have hp : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ ce2Phi (x 1))
      (ce2Phi' (γ 1) • p₁) γ := by
    simpa [zero_add] using hasFDerivAt_bump4_coord1 (ce2Rb ^ 2) 0 γ
  have hp' : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ ce2Phi' (x 1))
      (ce2Phi'' (γ 1) • p₁) γ := by
    simpa [zero_add] using hasFDerivAt_bump4Deriv_coord1 (ce2Rb ^ 2) 0 γ
  have hsin : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (x 1))
      (Real.cos (γ 1) • p₁) γ := by
    simpa [zero_add] using hasFDerivAt_sin_coord1 0 γ
  have hcos : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (x 1))
      ((-Real.sin (γ 1)) • p₁) γ := by
    simpa [zero_add] using hasFDerivAt_cos_coord1 0 γ
  let q := Real.cos (γ 1) * b₁ - Real.sin (γ 1) * b₂
  let r := -Real.sin (γ 1) * b₁ - Real.cos (γ 1) * b₂
  have hd₀ : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦
      -x 0 + (Real.sin (x 1) * b₁ + Real.cos (x 1) * b₂)) ((-1 : ℝ) • p₀ + q • p₁) γ := by
    refine (hp₀.neg.add ((hsin.mul_const b₁).add (hcos.mul_const b₂))).congr_fderiv ?_
    ext v; simp [q]; ring
  have hq : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦
      Real.cos (x 1) * b₁ - Real.sin (x 1) * b₂) (r • p₁) γ := by
    refine ((hcos.mul_const b₁).sub (hsin.mul_const b₂)).congr_fderiv ?_
    ext v; simp [r]; ring
  have hd₁ : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦
      (a - ce2Phi (x 1)) * ce2Phi' (x 1) +
        x 0 * (Real.cos (x 1) * b₁ - Real.sin (x 1) * b₂))
      (q • p₀ + (-(ce2Phi' (γ 1)) ^ 2 + (a - ce2Phi (γ 1)) * ce2Phi'' (γ 1) +
        γ 0 * r) • p₁) γ := by
    refine (((hp.const_sub a).mul hp').add (hp₀.mul hq)).congr_fderiv ?_
    ext v; simp [q, r]; ring
  exact hasFDerivAt_vec2 hd₀ hd₁

private lemma ce2_measurable_score (γ : EuclideanSpace ℝ (Fin 2)) :
    Measurable (fun obs ↦ sampleScoreDiff ce2Model γ obs) := by
  have ha := measurable_obsD (d := 3) 0
  have hb1 := measurable_obsD (d := 3) 1
  have hb2 := measurable_obsD (d := 3) 2
  rw [show (fun obs ↦ sampleScoreDiff ce2Model γ obs) = fun obs ↦
      (-γ 0 + (Real.sin (γ 1) * obsD obs 1 + Real.cos (γ 1) * obsD obs 2)) • e₀ +
      ((obsD obs 0 - ce2Phi (γ 1)) * ce2Phi' (γ 1) +
        γ 0 * (Real.cos (γ 1) * obsD obs 1 - Real.sin (γ 1) * obsD obs 2)) • e₁ from
    funext fun obs ↦ by rw [ce2_sampleScoreDiff_eq, toLp_eq_smul_add]]
  exact (((measurable_const.add ((hb1.const_mul _).add (hb2.const_mul _))).smul_const e₀).add
    (((((ha.sub_const _).mul_const _).add
      (((hb1.const_mul _).sub (hb2.const_mul _)).const_mul _))).smul_const e₁))

private lemma ce2_measurable_psi' (γ : EuclideanSpace ℝ (Fin 2)) :
    Measurable (fun obs ↦ ce2Psi' γ obs) := by
  have ha := measurable_obsD (d := 3) 0
  have hb1 := measurable_obsD (d := 3) 1
  have hb2 := measurable_obsD (d := 3) 2
  have hq := (hb1.const_mul (Real.cos (γ 1))).sub (hb2.const_mul (Real.sin (γ 1)))
  have hr := (hb1.const_mul (-Real.sin (γ 1))).sub (hb2.const_mul (Real.cos (γ 1)))
  exact measurable_matCLM measurable_const hq hq
    ((measurable_const.add ((ha.sub_const _).mul_const _)).add (hr.const_mul _))

private lemma ce2_memLp_score (γ : EuclideanSpace ℝ (Fin 2)) :
    MemLp (sampleScoreDiff ce2Model γ) 2 (gpmMu 3) := by
  have h0 := gpm_obsD_memLp 3 0
  have h1 := gpm_obsD_memLp 3 1
  have h2 := gpm_obsD_memLp 3 2
  rw [show sampleScoreDiff ce2Model γ = fun obs ↦
      (-γ 0 + (Real.sin (γ 1) * obsD obs 1 + Real.cos (γ 1) * obsD obs 2)) • e₀ +
      ((obsD obs 0 - ce2Phi (γ 1)) * ce2Phi' (γ 1) +
        γ 0 * (Real.cos (γ 1) * obsD obs 1 - Real.sin (γ 1) * obsD obs 2)) • e₁ from
    funext fun obs ↦ by rw [ce2_sampleScoreDiff_eq, toLp_eq_smul_add]]
  exact (memLp_smul_const ((memLp_const _).add ((h1.const_mul _).add (h2.const_mul _))) e₀).add
    (memLp_smul_const ((((h0.sub (memLp_const _)).mul_const _).add
      (((h1.const_mul _).sub (h2.const_mul _)).const_mul _))) e₁)

private lemma ce2_popGrad_eq (γ : EuclideanSpace ℝ (Fin 2)) :
    popGrad ce2Model (gpmMu 3) γ = WithLp.toLp 2 ![-γ 0, -ce2Phi (γ 1) * ce2Phi' (γ 1)] := by
  have h0i : Integrable (fun obs : PerturbTrainingObs 3 2 1 1 ↦ obsD obs 0) (gpmMu 3) :=
    (gpm_obsD_memLp 3 0).integrable one_le_two
  have h1i : Integrable (fun obs : PerturbTrainingObs 3 2 1 1 ↦ obsD obs 1) (gpmMu 3) :=
    (gpm_obsD_memLp 3 1).integrable one_le_two
  have h2i : Integrable (fun obs : PerturbTrainingObs 3 2 1 1 ↦ obsD obs 2) (gpmMu 3) :=
    (gpm_obsD_memLp 3 2).integrable one_le_two
  have hlin0 : Integrable
      (fun obs ↦ Real.sin (γ 1) * obsD obs 1 + Real.cos (γ 1) * obsD obs 2) (gpmMu 3) :=
    (h1i.const_mul _).add (h2i.const_mul _)
  have hlin1 : Integrable
      (fun obs ↦ Real.cos (γ 1) * obsD obs 1 - Real.sin (γ 1) * obsD obs 2) (gpmMu 3) :=
    (h1i.const_mul _).sub (h2i.const_mul _)
  have ht0 : Integrable (fun obs ↦
      (-γ 0 + (Real.sin (γ 1) * obsD obs 1 + Real.cos (γ 1) * obsD obs 2)) • e₀) (gpmMu 3) :=
    ((integrable_const _).add hlin0).smul_const e₀
  have ht1 : Integrable (fun obs ↦
      ((obsD obs 0 - ce2Phi (γ 1)) * ce2Phi' (γ 1) +
        γ 0 * (Real.cos (γ 1) * obsD obs 1 - Real.sin (γ 1) * obsD obs 2)) • e₁) (gpmMu 3) :=
    ((((h0i.sub (integrable_const _)).mul_const _).add (hlin1.const_mul _))).smul_const e₁
  have hi_lin0 : ∫ obs, Real.sin (γ 1) * obsD obs 1 + Real.cos (γ 1) * obsD obs 2 ∂(gpmMu 3) =
      0 := by
    rw [integral_add (h1i.const_mul _) (h2i.const_mul _), integral_const_mul, integral_const_mul,
      gpm_integral_obsD_eq_zero 3 1, gpm_integral_obsD_eq_zero 3 2, mul_zero, mul_zero, add_zero]
  have hi_lin1 : ∫ obs, Real.cos (γ 1) * obsD obs 1 - Real.sin (γ 1) * obsD obs 2 ∂(gpmMu 3) =
      0 := by
    rw [integral_sub (h1i.const_mul _) (h2i.const_mul _), integral_const_mul, integral_const_mul,
      gpm_integral_obsD_eq_zero 3 1, gpm_integral_obsD_eq_zero 3 2, mul_zero, mul_zero, sub_zero]
  have hi0 : ∫ obs, (-γ 0 + (Real.sin (γ 1) * obsD obs 1 + Real.cos (γ 1) * obsD obs 2))
      ∂(gpmMu 3) = -γ 0 := by
    rw [integral_add (integrable_const _) hlin0, hi_lin0, add_zero, integral_const, probReal_univ,
      smul_eq_mul, one_mul]
  have hsub0 : Integrable (fun obs ↦ (obsD obs 0 - ce2Phi (γ 1)) * ce2Phi' (γ 1)) (gpmMu 3) :=
    (h0i.sub (integrable_const _)).mul_const _
  have hi1 : ∫ obs, ((obsD obs 0 - ce2Phi (γ 1)) * ce2Phi' (γ 1) +
      γ 0 * (Real.cos (γ 1) * obsD obs 1 - Real.sin (γ 1) * obsD obs 2)) ∂(gpmMu 3) =
      -ce2Phi (γ 1) * ce2Phi' (γ 1) := by
    rw [integral_add hsub0 (hlin1.const_mul _), integral_const_mul, hi_lin1, mul_zero, add_zero,
      integral_mul_const]
    have hdiff0 : ∫ obs, obsD obs 0 - ce2Phi (γ 1) ∂(gpmMu 3) = -ce2Phi (γ 1) := by
      rw [integral_sub h0i (integrable_const _), gpm_integral_obsD_eq_zero 3 0, integral_const,
        probReal_univ, smul_eq_mul, one_mul, zero_sub]
    rw [hdiff0]
  rw [popGrad_def]
  simp_rw [ce2_sampleScoreDiff_eq, toLp_eq_smul_add]
  rw [integral_add ht0 ht1, integral_smul_const, integral_smul_const, hi0, hi1]

private lemma ce2_stationarySet_eq :
    stationarySet ce2Model (gpmMu 3) ce2Gamma = segSet2D 0 ce2Rb := by
  ext γ; rw [mem_stationarySet_iff, ce2_popGrad_eq, mem_segSet2D_iff]; constructor
  · rintro ⟨_, h0⟩
    have h00 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    have h01 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h0
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.zero_apply] at h00 h01
    have hsq : (γ 1) ^ 2 ≤ ce2Rb ^ 2 := by
      rcases mul_eq_zero.mp (by linarith : ce2Phi (γ 1) * ce2Phi' (γ 1) = 0) with hA | hB
      · exact bump4_eq_zero_iff.mp hA
      · exact (bump4Deriv_eq_zero_iff (by norm_num [ce2Rb])).mp hB
    exact ⟨by linarith, (sq_le_sq_iff_abs (by norm_num [ce2Rb])).mp hsq⟩
  · rintro ⟨h0, h1⟩
    have hsq : (γ 1) ^ 2 ≤ ce2Rb ^ 2 := (sq_le_sq_iff_abs (by norm_num [ce2Rb])).mpr h1
    refine ⟨mem_boxSet2D_iff.mpr ⟨by simp [h0], h1.trans (by norm_num [ce2Rb])⟩, ?_⟩
    ext i; fin_cases i <;> simp [h0, bump4_eq_zero hsq, bump4Deriv_eq_zero hsq]

private lemma ce2_assCompact : AssCompact ce2Model (gpmMu 3) ce2Gamma := by
  rw [assCompact_iff]
  refine ⟨boxSet2D_isCompact 0 4, fun γ hγ ↦ ?_⟩
  rw [ce2_stationarySet_eq, mem_segSet2D_iff] at hγ
  exact mem_interior_boxSet2D (by simp [hγ.1]) (lt_of_le_of_lt hγ.2 (by norm_num [ce2Rb]))

private lemma ce2_assSmoothJ : AssSmoothJ ce2Model (gpmMu 3) ce2Gamma ce2Gamma0 := by
  have hstat_sub : stationarySet ce2Model (gpmMu 3) ce2Gamma ⊆ ce2Gamma0 := fun γ hγ ↦ by
    rw [ce2_stationarySet_eq, mem_segSet2D_iff] at hγ
    rw [Metric.mem_ball, dist_zero_right, ← sq_lt_sq₀ (norm_nonneg _) (by norm_num),
      EuclideanSpace.norm_sq_eq]; simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, hγ.1]
    have h1 := hγ.2; dsimp only [ce2Rb] at h1; nlinarith [sq_abs (γ 1), abs_nonneg (γ 1)]
  let D : PerturbTrainingObs 3 2 1 1 → ℝ := fun obs ↦
    131072 * |obsD obs 0| + 5 * (|obsD obs 1| + |obsD obs 2|) + (4 + 131072 * 65536)
  have hD_int : Integrable D (gpmMu 3) :=
    (((((gpm_obsD_memLp 3 0).integrable one_le_two).norm.const_mul 131072).add
      ((((gpm_obsD_memLp 3 1).integrable one_le_two).norm.add
        ((gpm_obsD_memLp 3 2).integrable one_le_two).norm).const_mul 5)).add
      (integrable_const _))
  let Mₑ : ℝ := ‖clmE 0 0‖ + ‖clmE 0 1‖ + ‖clmE 1 0‖ + ‖clmE 1 1‖
  let C' : ℝ := (8 * 8 ^ 7) ^ 2 + (8 ^ 8) * (56 * 8 ^ 6) + 1
  let D' : PerturbTrainingObs 3 2 1 1 → ℝ := fun obs ↦
    ((56 * 8 ^ 6) * |obsD obs 0| + 8 * (|obsD obs 1| + |obsD obs 2|) + C') * Mₑ
  have hD'_lp : MemLp D' 2 (gpmMu 3) :=
    ((((gpm_obsD_memLp 3 0).norm.const_mul (56 * 8 ^ 6)).add
      (((gpm_obsD_memLp 3 1).norm.add (gpm_obsD_memLp 3 2).norm).const_mul 8)).add
      (memLp_const C')).mul_const Mₑ
  rw [assSmoothJ_iff]
  refine ⟨Metric.isOpen_ball, hstat_sub, fun obs ↦ (continuous_iff_continuousAt.mpr fun γ ↦
      (ce2_sampleScoreDiff_hasFDerivAt γ obs).continuousAt).continuousOn,
    fun γ _ ↦ ce2_measurable_score γ, ⟨D, hD_int, fun γ hγ obs ↦ ?_⟩,
    fun γ _ ↦ ce2_memLp_score γ, ce2Psi', fun γ _ obs ↦ ce2_sampleScoreDiff_hasFDerivAt γ obs,
    fun obs ↦ ?_, fun γ _ ↦ ce2_measurable_psi' γ, ⟨D', hD'_lp, fun γ hγ obs ↦ ?_⟩⟩
  · rw [mem_boxSet2D_iff, sub_zero] at hγ
    obtain ⟨hb, hb', _⟩ :=
      bump4_bounds (rSq := ce2Rb ^ 2) (sq_nonneg _) (by norm_num : (0 : ℝ) ≤ 4) hγ.2
    have hb_nn := bump4_nonneg (ce2Rb ^ 2) (γ 1)
    let a := obsD obs 0; let b₁ := obsD obs 1; let b₂ := obsD obs 2
    have hsc : ∀ s c, |s| ≤ 1 → |c| ≤ 1 → |s * b₁ + c * b₂| ≤ |b₁| + |b₂| := fun s c hs hc ↦
      (abs_add_le _ _).trans (add_le_add
        (by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hs)
        (by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hc))
    have hsc1 := hsc _ _ (Real.abs_sin_le_one (γ 1)) (Real.abs_cos_le_one (γ 1))
    have hsc2 := hsc (Real.cos (γ 1)) (-Real.sin (γ 1))
      (Real.abs_cos_le_one _) (by rw [abs_neg]; exact Real.abs_sin_le_one _)
    have hc0 : |-γ 0 + (Real.sin (γ 1) * b₁ + Real.cos (γ 1) * b₂)| ≤ 4 + (|b₁| + |b₂|) :=
      (abs_add_le _ _).trans (add_le_add (by rw [abs_neg]; exact hγ.1) hsc1)
    have hc1a : |(a - ce2Phi (γ 1)) * ce2Phi' (γ 1)| ≤ 131072 * |a| + 131072 * 65536 := by
      rw [abs_mul]
      calc |a - ce2Phi (γ 1)| * |ce2Phi' (γ 1)|
        _ ≤ (|a| + 4 ^ 8) * (8 * 4 ^ 7) := mul_le_mul
            ((abs_sub _ _).trans (add_le_add le_rfl (by rwa [abs_of_nonneg hb_nn])))
            hb' (abs_nonneg _) (by positivity)
        _ = 131072 * |a| + 131072 * 65536 := by ring
    have hc1b : |γ 0 * (Real.cos (γ 1) * b₁ - Real.sin (γ 1) * b₂)| ≤ 4 * (|b₁| + |b₂|) := by
      rw [abs_mul]; refine mul_le_mul hγ.1 ?_ (abs_nonneg _) (by norm_num)
      simpa [sub_eq_add_neg, neg_mul] using hsc2
    have hc1 := (abs_add_le _ _).trans (add_le_add hc1a hc1b)
    rw [ce2_sampleScoreDiff_eq]; refine (norm_toLp2_le _ _).trans ?_
    dsimp only [D]; change _ ≤ 131072 * |a| + 5 * (|b₁| + |b₂|) + (4 + 131072 * 65536); linarith
  · have hc0 : Continuous (fun γ : EuclideanSpace ℝ (Fin 2) ↦ γ 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous
    have hc1 : Continuous (fun γ : EuclideanSpace ℝ (Fin 2) ↦ γ 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous
    have hs := Real.continuous_sin.comp hc1; have hc := Real.continuous_cos.comp hc1
    have hp := (continuous_bump4 (ce2Rb ^ 2)).comp hc1
    have hp' := (continuous_bump4Deriv (ce2Rb ^ 2)).comp hc1
    have hp'' := (continuous_bump4Deriv2 (ce2Rb ^ 2)).comp hc1
    have hq : Continuous (fun γ : EuclideanSpace ℝ (Fin 2) ↦
        Real.cos (γ 1) * obsD obs 1 - Real.sin (γ 1) * obsD obs 2) :=
      (hc.fun_mul continuous_const).fun_sub (hs.fun_mul continuous_const)
    have hr : Continuous (fun γ : EuclideanSpace ℝ (Fin 2) ↦
        -Real.sin (γ 1) * obsD obs 1 - Real.cos (γ 1) * obsD obs 2) :=
      (hs.fun_neg.fun_mul continuous_const).fun_sub (hc.fun_mul continuous_const)
    have hdiag : Continuous (fun γ : EuclideanSpace ℝ (Fin 2) ↦
        -(ce2Phi' (γ 1)) ^ 2 + (obsD obs 0 - ce2Phi (γ 1)) * ce2Phi'' (γ 1) +
          γ 0 * (-Real.sin (γ 1) * obsD obs 1 - Real.cos (γ 1) * obsD obs 2)) :=
      ((hp'.fun_pow 2).fun_neg.fun_add
        ((continuous_const.fun_sub hp).fun_mul hp'')).fun_add (hc0.fun_mul hr)
    exact continuousOn_matCLM continuousOn_const hq.continuousOn hq.continuousOn
      hdiag.continuousOn
  · have hγ_norm : ‖γ‖ < 8 := by simpa [Metric.mem_ball, dist_zero_right] using hγ
    have hγ0 : |γ 0| ≤ 8 := by
      simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le γ 0).trans hγ_norm.le
    have hγ1 : |γ 1| ≤ 8 := by
      simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le γ 1).trans hγ_norm.le
    obtain ⟨hb, hb', hb''⟩ :=
      bump4_bounds (rSq := ce2Rb ^ 2) (sq_nonneg _) (by norm_num : (0 : ℝ) ≤ 8) hγ1
    have hb_nn := bump4_nonneg (ce2Rb ^ 2) (γ 1)
    let a := obsD obs 0; let b₁ := obsD obs 1; let b₂ := obsD obs 2
    let B : ℝ := (56 * 8 ^ 6) * |a| + 8 * (|b₁| + |b₂|) + C'
    have hq : |Real.cos (γ 1) * b₁ - Real.sin (γ 1) * b₂| ≤ |b₁| + |b₂| :=
      (abs_sub _ _).trans (add_le_add
        (by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _))
        (by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)))
    have ha00 : |(-1 : ℝ)| ≤ B := by
      rw [abs_neg, abs_one]; dsimp only [B, C']
      linarith [abs_nonneg a, abs_nonneg b₁, abs_nonneg b₂]
    have ha01 : |Real.cos (γ 1) * b₁ - Real.sin (γ 1) * b₂| ≤ B := by
      dsimp only [B, C']
      have hpos : 0 ≤ (56 * 8 ^ 6) * |a| + ((8 * 8 ^ 7) ^ 2 + 8 ^ 8 * (56 * 8 ^ 6) + 1) := by
        positivity
      linarith [abs_nonneg b₁, abs_nonneg b₂]
    have ha11 : |-(ce2Phi' (γ 1)) ^ 2 + (a - ce2Phi (γ 1)) * ce2Phi'' (γ 1) +
        γ 0 * (-Real.sin (γ 1) * b₁ - Real.cos (γ 1) * b₂)| ≤ B := by
      have hsq : |-(ce2Phi' (γ 1)) ^ 2| ≤ (8 * 8 ^ 7) ^ 2 := by
        rw [abs_neg, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hb' 2
      have hmid : |(a - ce2Phi (γ 1)) * ce2Phi'' (γ 1)| ≤
          (56 * 8 ^ 6) * |a| + 8 ^ 8 * (56 * 8 ^ 6) := by
        rw [abs_mul]
        calc |a - ce2Phi (γ 1)| * |ce2Phi'' (γ 1)|
          _ ≤ (|a| + 8 ^ 8) * (56 * 8 ^ 6) := mul_le_mul
              ((abs_sub _ _).trans (add_le_add le_rfl (by rwa [abs_of_nonneg hb_nn])))
              hb'' (abs_nonneg _) (by positivity)
          _ = (56 * 8 ^ 6) * |a| + 8 ^ 8 * (56 * 8 ^ 6) := by ring
      have hlin : |γ 0 * (-Real.sin (γ 1) * b₁ - Real.cos (γ 1) * b₂)| ≤
          8 * (|b₁| + |b₂|) := by
        rw [abs_mul]
        refine mul_le_mul hγ0 ((abs_sub _ _).trans (add_le_add ?_ ?_)) (abs_nonneg _) (by norm_num)
        · rw [abs_mul, abs_neg]; exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)
        · rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)
      refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
      dsimp only [B, C']; linarith
    exact norm_matCLM_le_of_bounds ha00 ha01 ha01 ha11

private lemma ce2_hessMat_eq {γStar : EuclideanSpace ℝ (Fin 2)}
    (hγ : γStar ∈ stationarySet ce2Model (gpmMu 3) ce2Gamma) :
    hessMat ce2Model (gpmMu 3) γStar = ceH := by
  rw [ce2_stationarySet_eq, mem_segSet2D_iff] at hγ
  have hsq : (γStar 1) ^ 2 ≤ ce2Rb ^ 2 := (sq_le_sq_iff_abs (by norm_num [ce2Rb])).mpr hγ.2
  let B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := clmE 0 1 + clmE 1 0
  have hpsi (obs : PerturbTrainingObs 3 2 1 1) : ce2Psi' γStar obs =
      Matrix.toEuclideanCLM (𝕜 := ℝ) ceH +
        (Real.cos (γStar 1) * obsD obs 1 - Real.sin (γStar 1) * obsD obs 2) • B := by
    ext v i
    have hmat : ce2Psi' γStar obs = matCLM (-1)
        (Real.cos (γStar 1) * obsD obs 1 - Real.sin (γStar 1) * obsD obs 2)
        (Real.cos (γStar 1) * obsD obs 1 - Real.sin (γStar 1) * obsD obs 2) 0 := by
      simp [ce2Psi', hγ.1, bump4_eq_zero hsq, bump4Deriv_eq_zero hsq, bump4Deriv2_eq_zero hsq]
    rw [hmat, matCLM_apply, add_apply, smul_apply, Matrix.toEuclideanCLM_apply,
      Matrix.toLpLin_apply]
    fin_cases i <;> simp [B, clmE_def, e₀_def, e₁_def, ceH_def, dotProduct, Fin.sum_univ_two]
  have h1i : Integrable (fun obs : PerturbTrainingObs 3 2 1 1 ↦ obsD obs 1) (gpmMu 3) :=
    (gpm_obsD_memLp 3 1).integrable one_le_two
  have h2i : Integrable (fun obs : PerturbTrainingObs 3 2 1 1 ↦ obsD obs 2) (gpmMu 3) :=
    (gpm_obsD_memLp 3 2).integrable one_le_two
  have hint_q : Integrable (fun obs : PerturbTrainingObs 3 2 1 1 ↦
      Real.cos (γStar 1) * obsD obs 1 - Real.sin (γStar 1) * obsD obs 2) (gpmMu 3) :=
    (h1i.const_mul _).sub (h2i.const_mul _)
  have hint_B : Integrable (fun obs : PerturbTrainingObs 3 2 1 1 ↦
      (Real.cos (γStar 1) * obsD obs 1 - Real.sin (γStar 1) * obsD obs 2) • B) (gpmMu 3) :=
    hint_q.smul_const B
  have hzero : ∫ obs : PerturbTrainingObs 3 2 1 1,
      Real.cos (γStar 1) * obsD obs 1 - Real.sin (γStar 1) * obsD obs 2 ∂(gpmMu 3) = 0 := by
    rw [integral_sub (h1i.const_mul _) (h2i.const_mul _), integral_const_mul, integral_const_mul,
      gpm_integral_obsD_eq_zero 3 1, gpm_integral_obsD_eq_zero 3 2, mul_zero, mul_zero, sub_zero]
  have hpop : popHessian ce2Model (gpmMu 3) γStar = Matrix.toEuclideanCLM (𝕜 := ℝ) ceH := by
    rw [popHessian_def]
    simp_rw [fun obs ↦ (ce2_sampleScoreDiff_hasFDerivAt γStar obs).fderiv, hpsi]
    rw [integral_add (integrable_const _) hint_B, integral_const, integral_smul_const, hzero]
    simp
  rw [hessMat_def, hpop, (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm_apply_apply]

private lemma ce2_assHessian : AssHessian ce2Model (gpmMu 3) ce2Gamma ceQ :=
  ce_assHessian_of ce2Model (gpmMu 3) ce2Gamma ce2Gamma0 0 ce2Rb ce2_assSmoothJ
    ce2_stationarySet_eq fun _ h ↦ ce2_hessMat_eq h

private lemma ce2_assVariance : AssVariance ce2Model (gpmMu 3) ce2Gamma ceQ !![2] := by
  rw [assVariance_iff]
  refine ⟨posDef_two_mat, fun γStar hγStar ↦ ⟨ce2_memLp_score γStar, ?_⟩⟩
  rw [ce2_stationarySet_eq, mem_segSet2D_iff] at hγStar
  ext i j; fin_cases i; fin_cases j
  change (ceQᵀ * TauCeti.covMatrix ((gpmMu 3).map (sampleScoreDiff ce2Model γStar)) * ceQ) 0 0 =
    (!![(2 : ℝ)]) 0 0
  have hmat :
      (ceQᵀ * TauCeti.covMatrix ((gpmMu 3).map (sampleScoreDiff ce2Model γStar)) * ceQ) 0 0 =
        TauCeti.covMatrix ((gpmMu 3).map (sampleScoreDiff ce2Model γStar)) 0 0 := by
    simp [ceQ_def, Matrix.mul_apply, Fin.sum_univ_two]
  rw [hmat, TauCeti.covMatrix_apply]
  let proj0 : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ z.ofLp 0
  have hp0 : AEStronglyMeasurable proj0 ((gpmMu 3).map (sampleScoreDiff ce2Model γStar)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.aestronglyMeasurable
  rw [covariance_map hp0 hp0 (ce2_measurable_score γStar).aemeasurable]
  let g : PerturbTrainingObs 3 2 1 1 → ℝ := fun obs ↦ (sampleScoreDiff ce2Model γStar obs).ofLp 0
  have hg_meas : Measurable g :=
    (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.measurable.comp (ce2_measurable_score γStar)
  let lin : ℝ × ℝ → ℝ := fun p ↦ Real.sin (γStar 1) * p.1 + Real.cos (γStar 1) * p.2
  have hlin_meas : Measurable lin :=
    (measurable_const.mul measurable_fst).add (measurable_const.mul measurable_snd)
  have hpair := gpm_map_obsD_pair (d := 3) (j₁ := 1) (j₂ := 2) (by decide)
  have hlin_law : HasLaw (fun p : ℝ × ℝ ↦ lin p) (gaussianReal 0 1)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    ⟨hlin_meas.aemeasurable,
      TauCeti.Probability.gaussianReal_map_linear_combination _ _ (Real.sin_sq_add_cos_sq _)⟩
  have hlin_obs : HasLaw (fun obs : PerturbTrainingObs 3 2 1 1 ↦
      Real.sin (γStar 1) * (obsD obs 1 / √2) + Real.cos (γStar 1) * (obsD obs 2 / √2))
      (gaussianReal 0 1) (gpmMu 3) := by
    refine ⟨(hlin_meas.comp (((measurable_obsD 1).div_const _).prodMk
      ((measurable_obsD 2).div_const _))).aemeasurable, ?_⟩
    change (gpmMu 3).map (lin ∘ fun obs ↦ (obsD obs 1 / √2, obsD obs 2 / √2)) = gaussianReal 0 1
    rw [← Measure.map_map hlin_meas (((measurable_obsD 1).div_const _).prodMk
      ((measurable_obsD 2).div_const _)), hpair.map_eq, hlin_law.map_eq]
  have hmul_law := gaussianReal_const_mul hlin_obs √2
  have hg_eq : (fun obs ↦ √2 * (Real.sin (γStar 1) * (obsD obs 1 / √2) +
      Real.cos (γStar 1) * (obsD obs 2 / √2))) = g := by
    ext obs; dsimp only [g]
    rw [ce2_sampleScoreDiff_eq]; simp [hγStar.1]
    field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
  have hlaw_g : HasLaw g (gaussianReal 0 2) (gpmMu 3) := by
    rw [← hg_eq]; convert hmul_law using 2
    · rw [mul_zero]
    · ext; simp [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  change cov[g, g; gpmMu 3] = _
  rw [covariance_self hg_meas.aemeasurable]
  change Var[id ∘ g; gpmMu 3] = _
  rw [← variance_map aemeasurable_id hlaw_g.aemeasurable, hlaw_g.map_eq, variance_id_gaussianReal]
  norm_num

private def ce2Z1 (n : ℕ) (ω : ℕ → GPMOmega 3) : ℝ := √2 * xBar (gpmB 3 1) n ω
private def ce2Z2 (n : ℕ) (ω : ℕ → GPMOmega 3) : ℝ := √2 * xBar (gpmB 3 2) n ω
private def ce2R (n : ℕ) (ω : ℕ → GPMOmega 3) : ℝ := √((ce2Z1 n ω) ^ 2 + (ce2Z2 n ω) ^ 2)
private def ce2Theta (n : ℕ) (ω : ℕ → GPMOmega 3) : ℝ :=
  Complex.arg ((ce2Z2 n ω : ℂ) + (ce2Z1 n ω : ℂ) * Complex.I)
private def ce2Est (n : ℕ) (ω : ℕ → GPMOmega 3) : EuclideanSpace ℝ (Fin 2) :=
  if ce2R n ω ≤ 4 then WithLp.toLp 2 ![ce2R n ω, ce2Theta n ω] else 0
private def ce2Proj (n : ℕ) (ω : ℕ → GPMOmega 3) : EuclideanSpace ℝ (Fin 2) :=
  if ce2R n ω ≤ 4 then WithLp.toLp 2 ![0, ce2Theta n ω] else 0

private lemma ce2Theta_abs_le (n : ℕ) (ω : ℕ → GPMOmega 3) : |ce2Theta n ω| ≤ ce2Rb :=
  (Complex.abs_arg_le_pi _).trans (Real.pi_lt_d2.le.trans (by norm_num [ce2Rb]))

private lemma ce2Est_mem (n : ℕ) (ω : ℕ → GPMOmega 3) : ce2Est n ω ∈ ce2Gamma := by
  dsimp only [ce2Est]; rw [mem_boxSet2D_iff, sub_zero]; split_ifs with hr
  · exact ⟨by dsimp [ce2R] at hr ⊢; rwa [abs_of_nonneg (Real.sqrt_nonneg _)],
      (ce2Theta_abs_le n ω).trans (by norm_num [ce2Rb])⟩
  · simp

private lemma ce2Est_measurable (n : ℕ) : Measurable (ce2Est n) := by
  have hz1 : Measurable (ce2Z1 n) :=
    measurable_const.mul (measurable_xBar (measurable_gpmB 3 1) n)
  have hz2 : Measurable (ce2Z2 n) :=
    measurable_const.mul (measurable_xBar (measurable_gpmB 3 2) n)
  have hr : Measurable (ce2R n) := ((hz1.pow_const 2).add (hz2.pow_const 2)).sqrt
  have hth : Measurable (ce2Theta n) := Complex.measurable_arg.comp
    ((Complex.continuous_ofReal.measurable.comp hz2).add
      ((Complex.continuous_ofReal.measurable.comp hz1).mul_const Complex.I))
  rw [show ce2Est n = fun ω ↦ if ce2R n ω ≤ 4 then ce2R n ω • e₀ + ce2Theta n ω • e₁ else 0 from
    funext fun ω ↦ by dsimp only [ce2Est]; split_ifs <;> simp [toLp_eq_smul_add]]
  exact ((hr.smul_const e₀).add (hth.smul_const e₁)).piecewise
    (measurableSet_le hr measurable_const) measurable_const

private lemma ce2Est_convexProj_eq (n : ℕ) (ω : ℕ → GPMOmega 3)
    (hne : (stationarySet ce2Model (gpmMu 3) ce2Gamma).Nonempty)
    (hclosed : IsClosed (stationarySet ce2Model (gpmMu 3) ce2Gamma))
    (hconv : Convex ℝ (stationarySet ce2Model (gpmMu 3) ce2Gamma)) :
    ce2Proj n ω =
      Optimization.convexProj (stationarySet ce2Model (gpmMu 3) ce2Gamma) (ce2Est n ω) := by
  rw [Optimization.eq_convexProj_iff_inner_le_zero hne hclosed hconv]
  refine ⟨?_, fun γStar hγStar ↦ ?_⟩
  · rw [ce2_stationarySet_eq, mem_segSet2D_iff]; dsimp only [ce2Proj]; split_ifs
    · exact ⟨by simp, by simpa using ce2Theta_abs_le n ω⟩
    · simp only [PiLp.zero_apply, abs_zero, true_and]; norm_num [ce2Rb]
  · rw [ce2_stationarySet_eq, mem_segSet2D_iff] at hγStar
    have hdiff : ⟪ce2Est n ω - ce2Proj n ω, γStar - ce2Proj n ω⟫_ℝ = 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      dsimp only [ce2Est, ce2Proj]; split_ifs <;> simp [hγStar.1]
    exact hdiff.le

private lemma ce2_empEq_eq_zero_of_r_le {n : ℕ} {ω : ℕ → GPMOmega 3} (hr : ce2R n ω ≤ 4) :
    empiricalEstimatingEq ce2Model (ce2Est n ω) (fun i : Fin n ↦ gpmZ 3 i.1 ω) = 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [empiricalEstimatingEq_def]
  · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    let z1 := ce2Z1 n ω; let z2 := ce2Z2 n ω; let r := ce2R n ω; let θ := ce2Theta n ω
    have havg1 : (n : ℝ)⁻¹ * ∑ i : Fin n, obsD (gpmZ 3 i.1 ω) 1 = z1 := by
      have hterm (i : Fin n) : obsD (gpmZ 3 i.1 ω) 1 = √2 * gpmB 3 1 i.1 ω := by
        rw [gpmB_def, mul_div_cancel₀ _ (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2))]
      simp_rw [hterm, ← Finset.mul_sum]; dsimp only [z1, ce2Z1]; rw [xBar_def]; ring
    have havg2 : (n : ℝ)⁻¹ * ∑ i : Fin n, obsD (gpmZ 3 i.1 ω) 2 = z2 := by
      have hterm (i : Fin n) : obsD (gpmZ 3 i.1 ω) 2 = √2 * gpmB 3 2 i.1 ω := by
        rw [gpmB_def, mul_div_cancel₀ _ (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2))]
      simp_rw [hterm, ← Finset.mul_sum]; dsimp only [z2, ce2Z2]; rw [xBar_def]; ring
    have hsqθ : θ ^ 2 ≤ ce2Rb ^ 2 :=
      (sq_le_sq_iff_abs (by norm_num [ce2Rb])).mpr (ce2Theta_abs_le n ω)
    have hp' : ce2Phi' θ = 0 := bump4Deriv_eq_zero hsqθ
    let w : ℂ := (z2 : ℂ) + (z1 : ℂ) * Complex.I
    have hw_norm : ‖w‖ = r := by
      dsimp only [w, r, ce2R]; rw [Complex.norm_add_mul_I, add_comm (z2 ^ 2)]
    have hcos : r * Real.cos θ = z2 := by
      simpa [hw_norm, θ, ce2Theta, w] using Complex.norm_mul_cos_arg w
    have hsin : r * Real.sin θ = z1 := by
      simpa [hw_norm, θ, ce2Theta, w] using Complex.norm_mul_sin_arg w
    have hemp : empiricalEstimatingEq ce2Model (ce2Est n ω) (fun i : Fin n ↦ gpmZ 3 i.1 ω) =
        WithLp.toLp 2 ![-r + (Real.sin θ * z1 + Real.cos θ * z2),
          r * (Real.cos θ * z1 - Real.sin θ * z2)] := by
      rw [empiricalEstimatingEq_def]; dsimp only [ce2Est]; simp only [hr, ↓reduceIte]
      have hp'' : ce2Phi' (ce2Theta n ω) = 0 := hp'
      simp_rw [ce2_sampleScoreDiff_eq]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hp'',
        mul_zero, zero_add]
      rw [inv_nsmul_sum_toLp2]
      ext j; fin_cases j <;> dsimp
      · simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.mul_sum]
        rw [mul_add, mul_add, inv_mul_cancel_left₀ hn_ne, mul_left_comm (n : ℝ)⁻¹ (Real.sin _),
          mul_left_comm (n : ℝ)⁻¹ (Real.cos _), havg1, havg2]
      · simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
        calc (n : ℝ)⁻¹ * (ce2R n ω * (Real.cos (ce2Theta n ω) * ∑ i : Fin n,
              obsD (gpmZ 3 i.1 ω) 1 - Real.sin (ce2Theta n ω) * ∑ i : Fin n,
              obsD (gpmZ 3 i.1 ω) 2))
          _ = ce2R n ω * (Real.cos (ce2Theta n ω) * ((n : ℝ)⁻¹ * ∑ i : Fin n,
                obsD (gpmZ 3 i.1 ω) 1) - Real.sin (ce2Theta n ω) * ((n : ℝ)⁻¹ * ∑ i : Fin n,
                obsD (gpmZ 3 i.1 ω) 2)) := by ring
          _ = _ := by rw [havg1, havg2]
    rw [hemp]
    have hc0 : -r + (Real.sin θ * z1 + Real.cos θ * z2) = 0 := by
      rcases eq_or_ne r 0 with hr0 | hr0
      · have hsq : z1 ^ 2 + z2 ^ 2 = 0 := (Real.sqrt_eq_zero (by positivity)).mp hr0
        have hz1 : z1 = 0 := by nlinarith [sq_nonneg z1, sq_nonneg z2]
        have hz2 : z2 = 0 := by nlinarith [sq_nonneg z1, sq_nonneg z2]
        rw [hr0, hz1, hz2]; ring
      · have hr2 : r ^ 2 = z1 ^ 2 + z2 ^ 2 := Real.sq_sqrt (by positivity)
        have hmul : r * (-r + (Real.sin θ * z1 + Real.cos θ * z2)) = 0 := by
          calc r * (-r + (Real.sin θ * z1 + Real.cos θ * z2))
            _ = -r ^ 2 + (r * Real.sin θ) * z1 + (r * Real.cos θ) * z2 := by ring
            _ = -(z1 ^ 2 + z2 ^ 2) + z1 * z1 + z2 * z2 := by rw [hsin, hcos, hr2]
            _ = 0 := by ring
        exact mul_left_cancel₀ hr0 (by simpa using hmul)
    have hc1 : r * (Real.cos θ * z1 - Real.sin θ * z2) = 0 := by
      calc r * (Real.cos θ * z1 - Real.sin θ * z2)
        _ = (r * Real.cos θ) * z1 - (r * Real.sin θ) * z2 := by ring
        _ = z2 * z1 - z1 * z2 := by rw [hcos, hsin]
        _ = 0 := by ring
    ext j; fin_cases j <;> simp [hc0, hc1]

/-- **Counterexample 2 to unguarded `thm: normality_2` (Appendix B.2, lines 1288–1298)**:
Constructs a normalized Gaussian `ContinuousPerturbModel` on `ℝ²` (`d = 3`, `r₀ = 1`) and i.i.d.
observation process `(gpmP 3, gpmZ 3, gpmMu 3)` satisfying `HasPerturbedDGP` across the entire
stationary set `Γ*`, `AssCompact`, `AssSmoothJ`, `AssHessian`, symmetry, alignment
`(1 - Q Qᵀ) H = 0`, constant `H* = !![-1]`, constant `g* = ![0]`, AND `AssVariance` (`Σ̃ = !![2]`),
together with a measurable estimator `γ_hat` in `Γ` satisfying
`γ_hat - Optimization.convexProj Γ* γ_hat ∈ range Q` everywhere, `d(γ_hat, Γ*) →p 0`,
`d(γ_hat, Γ*) = O_P(n^{-1/2})`, and `√n ‖Ψ_n(γ_hat)‖ →p 0`, yet
`(√n • (Qᵀ γ_hat - g*)) 0 ≥ 0` everywhere, directly refuting convergence in distribution to
`𝒩(0, (H*)⁻¹ Σ̃ (H*)⁻¹ᵀ) = 𝒩(0, 2)`. -/
theorem erratum_normality_counterexample.{u} :
    ∃ (M : ContinuousPerturbModel (EuclideanSpace ℝ (Fin 2)) ℝ ℝ 3 2 1 1)
      (μ : Measure (PerturbTrainingObs 3 2 1 1))
      (Γ Γ₀ : Set (EuclideanSpace ℝ (Fin 2))) (Q : Matrix (Fin 2) (Fin 1) ℝ)
      (HStar SigmaTilde : Matrix (Fin 1) (Fin 1) ℝ) (gStar : Fin 1 → ℝ)
      (P : Measure (ℕ → GPMOmega 3)) (Z : ℕ → (ℕ → GPMOmega 3) → PerturbTrainingObs 3 2 1 1)
      (γ_hat : ℕ → (ℕ → GPMOmega 3) → EuclideanSpace ℝ (Fin 2)),
      IsProbabilityMeasure μ ∧
      ∃ (_ : IsProbabilityMeasure P),
      (stationarySet M μ Γ).Nonempty ∧ AssHessian M μ Γ Q ∧
      AssCompact M μ Γ ∧ AssSmoothJ M μ Γ Γ₀ ∧ AssVariance M μ Γ Q SigmaTilde ∧
      HStar = !![-1] ∧ SigmaTilde = !![2] ∧ gStar = ![0] ∧
      (∀ γStar ∈ stationarySet M μ Γ, (hessMat M μ γStar).IsSymm) ∧
      (∀ γStar ∈ stationarySet M μ Γ, (1 - Q * Qᵀ) * hessMat M μ γStar = 0) ∧
      (∀ γStar ∈ stationarySet M μ Γ, Qᵀ * hessMat M μ γStar * Q = HStar) ∧
      (∀ γStar ∈ stationarySet M μ Γ, Qᵀ *ᵥ γStar.ofLp = gStar) ∧
      iIndepFun Z P ∧ (∀ i, IdentDistrib (Z i) (Z 0) P P) ∧ P.map (Z 0) = μ ∧
      (∀ γStar ∈ stationarySet M μ Γ, ∀ n : ℕ,
        HasPerturbedDGP M γStar P (fun i : Fin n ↦ Z i.1)) ∧
      (∀ n ω, γ_hat n ω ∈ Γ) ∧ (∀ n, Measurable (γ_hat n)) ∧
      (∀ n ω, γ_hat n ω - Optimization.convexProj (stationarySet M μ Γ) (γ_hat n ω) ∈
        LinearMap.range Q.toEuclideanLin) ∧
      (∀ ε > 0, Tendsto (fun n : ℕ ↦ P.real {ω |
        ε ≤ paramSetDist (γ_hat n ω) (stationarySet M μ Γ)}) atTop (𝓝 0)) ∧
      (∀ η > 0, ∃ C > 0, ∀ᶠ n : ℕ in atTop, P.real {ω |
        C * (√(n : ℝ))⁻¹ ≤ paramSetDist (γ_hat n ω) (stationarySet M μ Γ)} < η) ∧
      (∀ ε > 0, Tendsto (fun n : ℕ ↦ P.real {ω |
        ε ≤ √(n : ℝ) * ‖empiricalEstimatingEq M (γ_hat n ω) (fun i : Fin n ↦ Z i.1 ω)‖})
        atTop (𝓝 0)) ∧
      (∀ (n : ℕ) ω, 0 ≤ (√(n : ℝ) •
        (Qᵀ.toEuclideanLin (γ_hat n ω) - WithLp.toLp 2 gStar)) 0) ∧
      (∀ n : ℕ, P.real {ω | (√(n : ℝ) •
        (Qᵀ.toEuclideanLin (γ_hat n ω) - WithLp.toLp 2 gStar)) 0 < 0} = 0) ∧
      (∀ {Ω' : Type u} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
        {W : Ω' → EuclideanSpace ℝ (Fin 1)},
        HasLaw W (multivariateGaussian 0 (HStar⁻¹ * SigmaTilde * HStar⁻¹.transpose)) P' →
        P'.real {ω' | W ω' 0 < 0} = 1 / 2 ∧
        ¬ TendstoInDistribution (fun (n : ℕ) ω ↦
            √(n : ℝ) • (Qᵀ.toEuclideanLin (γ_hat n ω) - WithLp.toLp 2 gStar))
          atTop W (fun _ ↦ P) P') := by
  have hstat_ne : (stationarySet ce2Model (gpmMu 3) ce2Gamma).Nonempty := by
    rw [ce2_stationarySet_eq, segSet2D_def]
    exact ⟨0, by
      simp only [Set.mem_ofPred_eq, PiLp.zero_apply, abs_zero, true_and]; norm_num [ce2Rb]⟩
  have hdgp : ∀ γStar ∈ stationarySet ce2Model (gpmMu 3) ce2Gamma, ∀ n : ℕ,
      HasPerturbedDGP ce2Model γStar (gpmP 3) (fun i : Fin n ↦ gpmZ 3 i.1) :=
    fun γStar hγStar n ↦ by
    rw [ce2_stationarySet_eq, mem_segSet2D_iff] at hγStar
    have hsq : (γStar 1) ^ 2 ≤ ce2Rb ^ 2 := (sq_le_sq_iff_abs (by norm_num [ce2Rb])).mpr hγStar.2
    refine gp_hasPerturbedDGP ce2_hm_fderiv ce2_hm_cont γStar (fun j ↦ ?_) n
    fin_cases j <;> simp [ce2M, hγStar.1, bump4_eq_zero hsq]
  have hr_le (n : ℕ) (ω : ℕ → GPMOmega 3) : ce2R n ω ≤ |ce2Z1 n ω| + |ce2Z2 n ω| := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [← sq_abs (ce2Z1 n ω), ← sq_abs (ce2Z2 n ω)]
    nlinarith [abs_nonneg (ce2Z1 n ω), abs_nonneg (ce2Z2 n ω)]
  have hdist_le (n : ℕ) (ω : ℕ → GPMOmega 3) :
      paramSetDist (ce2Est n ω) (stationarySet ce2Model (gpmMu 3) ce2Gamma) ≤
        |ce2Z1 n ω| + |ce2Z2 n ω| := by
    refine (paramSetDist_le_dist_of_mem
        (show ce2Proj n ω ∈ stationarySet ce2Model (gpmMu 3) ce2Gamma from by
      rw [ce2_stationarySet_eq, mem_segSet2D_iff]; dsimp only [ce2Proj]; split_ifs
      · exact ⟨by simp, by simpa using ce2Theta_abs_le n ω⟩
      · simp only [PiLp.zero_apply, abs_zero, true_and]; norm_num [ce2Rb])).trans ?_
    dsimp only [ce2Est, ce2Proj]; split_ifs
    · have hd : dist (WithLp.toLp 2 ![ce2R n ω, ce2Theta n ω])
          (WithLp.toLp 2 ![0, ce2Theta n ω]) = ce2R n ω := by
        rw [dist_eq_norm, EuclideanSpace.norm_eq]
        simp only [Fin.sum_univ_two, WithLp.ofLp_sub, Pi.sub_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_zero, Real.norm_eq_abs, sq_abs,
          sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
        dsimp [ce2R]; exact Real.sqrt_sq (Real.sqrt_nonneg _)
      rw [hd]; exact hr_le n ω
    · rw [dist_self]; positivity
  have hZ1_lim {ε : ℝ} (hε : 0 < ε) :
      Tendsto (fun n : ℕ ↦ (gpmP 3).real {ω | ε ≤ |ce2Z1 n ω|}) atTop (𝓝 0) := by
    have hsqrt2_pos : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
    have heq : (fun n : ℕ ↦ (gpmP 3).real {ω | ε ≤ |ce2Z1 n ω|}) =
        fun n ↦ (gpmP 3).real {ω | ε / √2 ≤ |xBar (gpmB 3 1) n ω|} := by
      ext n; congr 2; ext ω; dsimp only [ce2Z1]
      rw [abs_mul, abs_of_nonneg hsqrt2_pos.le, div_le_iff₀' hsqrt2_pos]
    rw [heq]
    exact tendsto_probReal_abs_xBar_ge (iIndepFun_gpmB 3 1) (measurable_gpmB 3 1)
      (hasLaw_gpmB 3 1) (div_pos hε hsqrt2_pos)
  have hZ2_lim {ε : ℝ} (hε : 0 < ε) :
      Tendsto (fun n : ℕ ↦ (gpmP 3).real {ω | ε ≤ |ce2Z2 n ω|}) atTop (𝓝 0) := by
    have hsqrt2_pos : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
    have heq : (fun n : ℕ ↦ (gpmP 3).real {ω | ε ≤ |ce2Z2 n ω|}) =
        fun n ↦ (gpmP 3).real {ω | ε / √2 ≤ |xBar (gpmB 3 2) n ω|} := by
      ext n; congr 2; ext ω; dsimp only [ce2Z2]
      rw [abs_mul, abs_of_nonneg hsqrt2_pos.le, div_le_iff₀' hsqrt2_pos]
    rw [heq]
    exact tendsto_probReal_abs_xBar_ge (iIndepFun_gpmB 3 2) (measurable_gpmB 3 2)
      (hasLaw_gpmB 3 2) (div_pos hε hsqrt2_pos)
  have hcons : ∀ ε > 0, Tendsto (fun n : ℕ ↦ (gpmP 3).real {ω |
      ε ≤ paramSetDist (ce2Est n ω) (stationarySet ce2Model (gpmMu 3) ce2Gamma)})
      atTop (𝓝 0) := fun ε hε ↦
    squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦
      (measureReal_mono (s₂ := {ω | ε / 2 ≤ |ce2Z1 n ω|} ∪ {ω | ε / 2 ≤ |ce2Z2 n ω|}) fun ω hω ↦ by
        simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢; by_contra! hnot
        linarith [hdist_le n ω, hnot.1, hnot.2]).trans (measureReal_union_le _ _))
      (by simpa only [add_zero] using (hZ1_lim (half_pos hε)).add (hZ2_lim (half_pos hε)))
  have hrate : ∀ η > 0, ∃ C > 0, ∀ᶠ n : ℕ in atTop, (gpmP 3).real {ω |
      C * (√(n : ℝ))⁻¹ ≤ paramSetDist (ce2Est n ω) (stationarySet ce2Model (gpmMu 3) ce2Gamma)} <
      η := fun η hη ↦ by
    let I : ℝ := ∫ x : ℝ, |x| ∂gaussianReal 0 1
    have hI : 0 ≤ I := integral_nonneg fun _ ↦ abs_nonneg _
    have hsqrt2_pos : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
    have hsqrt2_le2 : √2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by positivity, by norm_num⟩
    let C : ℝ := 8 * (I + 1) / η; have hC : 0 < C := by positivity
    refine ⟨C, hC, eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩⟩
    have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
    have hsub : {ω | C * (√(n : ℝ))⁻¹ ≤
        paramSetDist (ce2Est n ω) (stationarySet ce2Model (gpmMu 3) ce2Gamma)} ⊆
        {ω | C / (2 * √2) ≤ √(n : ℝ) * |xBar (gpmB 3 1) n ω|} ∪
        {ω | C / (2 * √2) ≤ √(n : ℝ) * |xBar (gpmB 3 2) n ω|} := by
      intro ω hω; simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢; by_contra! hnot
      have hz1 : √(n : ℝ) * |ce2Z1 n ω| < C / 2 := by
        have hlt := mul_lt_mul_of_pos_left hnot.1 hsqrt2_pos
        dsimp only [ce2Z1]; rw [abs_mul, abs_of_nonneg hsqrt2_pos.le]
        calc √(n : ℝ) * (√2 * |xBar (gpmB 3 1) n ω|)
          _ = √2 * (√(n : ℝ) * |xBar (gpmB 3 1) n ω|) := by ring
          _ < √2 * (C / (2 * √2)) := hlt
          _ = C / 2 := by field_simp [hsqrt2_pos.ne']
      have hz2 : √(n : ℝ) * |ce2Z2 n ω| < C / 2 := by
        have hlt := mul_lt_mul_of_pos_left hnot.2 hsqrt2_pos
        dsimp only [ce2Z2]; rw [abs_mul, abs_of_nonneg hsqrt2_pos.le]
        calc √(n : ℝ) * (√2 * |xBar (gpmB 3 2) n ω|)
          _ = √2 * (√(n : ℝ) * |xBar (gpmB 3 2) n ω|) := by ring
          _ < √2 * (C / (2 * √2)) := hlt
          _ = C / 2 := by field_simp [hsqrt2_pos.ne']
      have h1 : √(n : ℝ) * paramSetDist (ce2Est n ω) (stationarySet ce2Model (gpmMu 3) ce2Gamma) <
          √(n : ℝ) * (C * (√(n : ℝ))⁻¹) := by
        have := mul_le_mul_of_nonneg_left (hdist_le n ω) hsqrt_pos.le
        have hC1 : C ≤ √(n : ℝ) * (C * (√(n : ℝ))⁻¹) := by
          rw [mul_comm C, ← mul_assoc, mul_inv_cancel₀ hsqrt_pos.ne', one_mul]
        linarith
      exact not_le_of_gt h1 (mul_le_mul_of_nonneg_left hω hsqrt_pos.le)
    have h1 := probReal_abs_xBar_ge_le (iIndepFun_gpmB 3 1) (measurable_gpmB 3 1)
      (hasLaw_gpmB 3 1) hn (t := C / (2 * √2)) (div_pos hC (by positivity))
    have h2 := probReal_abs_xBar_ge_le (iIndepFun_gpmB 3 2) (measurable_gpmB 3 2)
      (hasLaw_gpmB 3 2) hn (t := C / (2 * √2)) (div_pos hC (by positivity))
    have hlt : I / (C / (2 * √2)) < η / 2 := by
      rw [div_lt_iff₀ (div_pos hC (by positivity))]
      calc I < I + 1 := by linarith
        _ = (η / 2) * (8 * (I + 1) / η / (2 * 2)) := by field_simp [hη.ne']; ring
        _ ≤ (η / 2) * (C / (2 * √2)) := by gcongr
    exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans_lt (by linarith)
  have hfast : ∀ ε > 0, Tendsto (fun n : ℕ ↦ (gpmP 3).real {ω |
      ε ≤ √(n : ℝ) * ‖empiricalEstimatingEq ce2Model (ce2Est n ω)
        (fun i : Fin n ↦ gpmZ 3 i.1 ω)‖}) atTop (𝓝 0) := fun ε hε ↦
    squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦
      (measureReal_mono (s₂ := {ω | 2 ≤ |ce2Z1 n ω|} ∪ {ω | 2 ≤ |ce2Z2 n ω|}) fun ω hω ↦ by
        simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢; by_contra! hnot
        have hrl : ce2R n ω ≤ 4 := (hr_le n ω).trans (by linarith [hnot.1, hnot.2])
        rw [ce2_empEq_eq_zero_of_r_le hrl, norm_zero, mul_zero] at hω; linarith).trans
        (measureReal_union_le _ _))
      (by simpa only [add_zero] using (hZ1_lim (by norm_num)).add (hZ2_lim (by norm_num)))
  have hnonneg : ∀ (n : ℕ) ω, 0 ≤ (√(n : ℝ) •
      (ceQᵀ.toEuclideanLin (ce2Est n ω) - WithLp.toLp 2 (![0] : Fin 1 → ℝ))) 0 := fun n ω ↦ by
    simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, Matrix.toLpLin_apply,
      Matrix.cons_val_zero, sub_zero, ceQ_def, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_one, one_mul,
      zero_mul, add_zero]
    refine mul_nonneg (Real.sqrt_nonneg n) ?_
    dsimp only [ce2Est]; split_ifs
    · dsimp [ce2R]; exact Real.sqrt_nonneg _
    · simp
  have hzero_neg : ∀ n : ℕ, (gpmP 3).real {ω | (√(n : ℝ) •
      (ceQᵀ.toEuclideanLin (ce2Est n ω) - WithLp.toLp 2 (![0] : Fin 1 → ℝ))) 0 < 0} = 0 :=
    fun n ↦ by
    rw [show {ω | (√(n : ℝ) •
        (ceQᵀ.toEuclideanLin (ce2Est n ω) - WithLp.toLp 2 (![0] : Fin 1 → ℝ))) 0 < 0} = ∅ from
      Set.eq_empty_of_forall_notMem fun ω hω ↦ not_le_of_gt hω (hnonneg n ω), measureReal_empty]
  refine ⟨ce2Model, gpmMu 3, ce2Gamma, ce2Gamma0, ceQ, !![-1], !![2], ![0], gpmP 3, gpmZ 3,
    ce2Est, inferInstance, inferInstance, hstat_ne, ce2_assHessian, ce2_assCompact, ce2_assSmoothJ,
    ce2_assVariance, rfl, rfl, rfl,
    fun _ h ↦ by rw [ce2_hessMat_eq h]; exact ceH_isSymm,
    fun _ h ↦ by rw [ce2_hessMat_eq h]; exact ceQ_align_ceH,
    fun _ h ↦ by rw [ce2_hessMat_eq h]; exact ceQ_mul_ceH_mul_ceQ,
    fun γ h ↦ by
      rw [ce2_stationarySet_eq, mem_segSet2D_iff] at h
      ext i; fin_cases i; simp [ceQ_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, h.1],
    gpmZ_indep 3, gpmZ_ident 3, gpmZ_map 3 0, hdgp, ce2Est_mem, ce2Est_measurable,
    fun n ω ↦ ⟨WithLp.toLp 2 (![if ce2R n ω ≤ 4 then ce2R n ω else 0] : Fin 1 → ℝ), by
      rw [← ce2Est_convexProj_eq n ω hstat_ne (assHessian_iff.mp ce2_assHessian).1
        (assHessian_iff.mp ce2_assHessian).2.1]
      dsimp only [ce2Est, ce2Proj]; split_ifs <;> ext i <;> fin_cases i <;>
        simp [ceQ_def, Matrix.toLpLin_apply]⟩,
    hcons, hrate, hfast, hnonneg, hzero_neg, fun {Ω'} _ {P'} _ {W} hW ↦ ?_⟩
  have hV_eq : (!![(-1 : ℝ)] : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ * !![(2 : ℝ)] *
      (!![(-1 : ℝ)] : Matrix (Fin 1) (Fin 1) ℝ)⁻¹.transpose = !![2] := by
    have hinv : (!![(-1 : ℝ)] : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = !![(-1 : ℝ)] :=
      Matrix.inv_eq_right_inv (A := (!![(-1 : ℝ)] : Matrix (Fin 1) (Fin 1) ℝ))
        (B := !![(-1 : ℝ)]) (by ext i j; fin_cases i; fin_cases j; simp)
    rw [hinv]; ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]
  have hW_law : HasLaw (fun ω' ↦ W ω' 0) (gaussianReal 0 2) P' := by
    have hm : Measurable (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.measurable
    have hmp := measurePreserving_eval_multivariateGaussian posDef_two_mat.posSemidef
      (μ := 0) (i := 0)
    refine ⟨hm.comp_aemeasurable hW.aemeasurable, ?_⟩
    change P'.map ((fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) ∘ W) = gaussianReal 0 2
    rw [← AEMeasurable.map_map_of_aemeasurable hm.aemeasurable hW.aemeasurable, hW.map_eq, hV_eq]
    simpa using hmp.map_eq
  have hprob_half : P'.real {ω' | W ω' 0 < 0} = 1 / 2 := by
    rw [hW_law.measureReal_eq (measurableSet_Iio (a := (0 : ℝ)))]
    change (gaussianReal 0 2).real (Set.Iio 0) = 1 / 2
    have heq : (gaussianReal 0 2).real (Set.Iio 0) = (gaussianReal 0 2).real (Set.Ioi 0) := by
      have hneg := gaussianReal_map_neg (μ := 0) (v := 2)
      rw [neg_zero] at hneg; conv_lhs => rw [← hneg]
      rw [map_measureReal_apply measurable_neg measurableSet_Iio]; congr 1; ext x; simp
    rw [heq, TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf 0 (by norm_num) 0]
    simp [TauCeti.Probability.cdf_gaussianReal_self]
  refine ⟨hprob_half, fun ht ↦ ?_⟩
  let Uopen : Set (EuclideanSpace ℝ (Fin 1)) := {v | v 0 < 0}
  have hU_open : IsOpen Uopen :=
    isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous continuous_const
  have hliminf := ProbabilityMeasure.le_liminf_measure_open_of_tendsto ht.tendsto hU_open
  have hzero_meas (n : ℕ) : ((gpmP 3).map (fun ω ↦
      √(n : ℝ) • (ceQᵀ.toEuclideanLin (ce2Est n ω) - WithLp.toLp 2 (![0] : Fin 1 → ℝ))))
      Uopen = 0 := by
    have hm : Measurable (fun ω ↦
        √(n : ℝ) • (ceQᵀ.toEuclideanLin (ce2Est n ω) - WithLp.toLp 2 (![0] : Fin 1 → ℝ))) :=
      Measurable.const_smul
        ((ceQᵀ.toEuclideanLin.toContinuousLinearMap.continuous.measurable.comp
          (ce2Est_measurable n)).sub_const (WithLp.toLp 2 (![0] : Fin 1 → ℝ))) (√(n : ℝ))
    rw [Measure.map_apply hm hU_open.measurableSet,
      show (fun ω ↦ √(n : ℝ) • (ceQᵀ.toEuclideanLin (ce2Est n ω) -
        WithLp.toLp 2 (![0] : Fin 1 → ℝ))) ⁻¹' Uopen = ∅ from
        Set.eq_empty_of_forall_notMem fun ω hω ↦ not_le_of_gt hω (hnonneg n ω), measure_empty]
  simp only [ProbabilityMeasure.coe_mk, hzero_meas, liminf_const] at hliminf
  have hpos_meas : 0 < (P'.map W) Uopen := by
    rw [Measure.map_apply_of_aemeasurable hW.aemeasurable hU_open.measurableSet]
    by_contra! h0
    have hz : P' (W ⁻¹' Uopen) = 0 := le_antisymm h0 bot_le
    have hr0 : P'.real {ω' | W ω' 0 < 0} = 0 := by
      change (P' (W ⁻¹' Uopen)).toReal = 0; rw [hz, ENNReal.toReal_zero]
    linarith [hprob_half]
  exact not_le_of_gt hpos_meas hliminf

end NormalityCounterexample

end Papers.arxiv_2605_13284
