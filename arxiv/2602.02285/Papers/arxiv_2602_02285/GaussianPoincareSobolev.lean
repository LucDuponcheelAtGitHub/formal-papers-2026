module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanhe Zhang, Jason D. Lee, Fanghui Liu,
   "AI4SLT: Empirical Processes in Lean 4 for Formal Statistical Learning Theory",
   arXiv:2602.02285 (v1), https://arxiv.org/abs/2602.02285. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Analysis.Calculus.BumpFunction.Convolution
public import TauCeti.Probability.Concentration.EfronStein
public import TauCeti.Probability.Concentration.Poincare.Gaussian.Basic

import Mathlib.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Gaussian.Poincare

/-!
# Gaussian Carriers, Efron–Stein, Poincaré, Sobolev Density, and Mollification

This module formalizes the first part of the high-dimensional Gaussian functional analysis toolbox
from `arXiv:2602.02285v1` under standard Lean axioms:

1. **Canonical Euclidean and Gaussian product carriers**: `E n = EuclideanSpace ℝ (Fin n)`,
   the product Gaussian measure `stdGaussianPi n` on `Fin n → ℝ`, the standard Gaussian measure
   `stdGaussianE n` on `E n`, and their measure-preserving identification via `WithLp.toLp 2`.
2. **Efron–Stein jackknife variance inequality**: `condExpExceptCoord` and `efronStein` on finite
   product probability spaces `Measure.pi μs`.
3. **1D Gaussian Poincaré inequality**: `CompactlySupportedSmooth` and `gaussianPoincare` for
   smooth compactly supported functions under `gaussianReal 0 1`.
4. **Gaussian Sobolev space, smooth compact-support density, and Lipschitz mollification**:
   `MemW12Gaussian`, `GaussianSobolevNormSq`, `dense_smooth_compactSupport_W12Gaussian`,
   `mollify`, `mollify_contDiff`, `mollify_lipschitzWith`, `mollify_dist_le_of_lipschitz`,
   `mollify_tendstoUniformly_of_lipschitz`, and `mollify_tendsto_of_lipschitz`.

## Main declarations

* `Papers.arxiv_2602_02285.E`, `Papers.arxiv_2602_02285.stdGaussianPi`,
  `Papers.arxiv_2602_02285.stdGaussianE`, `Papers.arxiv_2602_02285.map_toLp_stdGaussianPi`,
  `Papers.arxiv_2602_02285.measurePreserving_toLp_stdGaussianPi`
* `Papers.arxiv_2602_02285.condExpExceptCoord`, `Papers.arxiv_2602_02285.efronStein`
* `Papers.arxiv_2602_02285.CompactlySupportedSmooth`,
  `Papers.arxiv_2602_02285.gaussianPoincare`
* `Papers.arxiv_2602_02285.MemW12Gaussian`, `Papers.arxiv_2602_02285.GaussianSobolevNormSq`,
  `Papers.arxiv_2602_02285.dense_smooth_compactSupport_W12Gaussian`
* `Papers.arxiv_2602_02285.mollify`, `Papers.arxiv_2602_02285.mollify_contDiff`,
  `Papers.arxiv_2602_02285.mollify_lipschitzWith`,
  `Papers.arxiv_2602_02285.mollify_dist_le_of_lipschitz`,
  `Papers.arxiv_2602_02285.mollify_tendstoUniformly_of_lipschitz`,
  `Papers.arxiv_2602_02285.mollify_tendsto_of_lipschitz`

## Source correspondence

* `main/pathway.tex`: Section 3.1, `\label{lem:mollify}`.
* `app/docs.tex`: Table 1.

## Formalization Notes

None.
-/

public section

noncomputable section

open ContinuousLinearMap Filter Function MeasureTheory Metric ProbabilityTheory Real Set
open scoped ContDiff Convolution ENNReal NNReal Topology

namespace Papers.arxiv_2602_02285

/-! ### 0. Canonical Euclidean and Gaussian Carriers -/

/-- The `n`-dimensional real Euclidean space `ℝ^n = EuclideanSpace ℝ (Fin n)`. -/
abbrev E (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- Definitional unfolding of `E`. -/
@[simp]
theorem E_def (n : ℕ) : E n = EuclideanSpace ℝ (Fin n) := by rfl

/-- The `n`-fold product measure of independent standard one-dimensional Gaussian distributions
`gaussianReal 0 1` on `Fin n → ℝ`. -/
noncomputable def stdGaussianPi (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1)

/-- Definitional unfolding of `stdGaussianPi`. -/
@[simp]
theorem stdGaussianPi_def (n : ℕ) :
    stdGaussianPi n = Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1) := by rfl

/-- `stdGaussianPi n` is a probability measure on `Fin n → ℝ`. -/
instance instIsProbabilityMeasureStdGaussianPi (n : ℕ) :
    IsProbabilityMeasure (stdGaussianPi n) := by
  rw [stdGaussianPi_def]
  infer_instance

/-- The standard multivariate Gaussian measure on `E n = EuclideanSpace ℝ (Fin n)`. -/
noncomputable def stdGaussianE (n : ℕ) : Measure (E n) :=
  ProbabilityTheory.stdGaussian (E n)

/-- Definitional unfolding of `stdGaussianE`. -/
@[simp]
theorem stdGaussianE_def (n : ℕ) :
    stdGaussianE n = ProbabilityTheory.stdGaussian (E n) := by rfl

/-- `stdGaussianE n` is a probability measure on `E n`. -/
instance instIsProbabilityMeasureStdGaussianE (n : ℕ) :
    IsProbabilityMeasure (stdGaussianE n) := by
  rw [stdGaussianE_def]
  infer_instance

/-- Pushing `stdGaussianPi n` forward along `WithLp.toLp 2` yields `stdGaussianE n`. -/
theorem map_toLp_stdGaussianPi (n : ℕ) :
    (stdGaussianPi n).map (WithLp.toLp 2) = stdGaussianE n :=
  ProbabilityTheory.map_pi_eq_stdGaussian

/-- `WithLp.toLp 2` is measure-preserving from `stdGaussianPi n` to `stdGaussianE n`. -/
theorem measurePreserving_toLp_stdGaussianPi (n : ℕ) :
    MeasurePreserving (WithLp.toLp 2 : (Fin n → ℝ) → E n) (stdGaussianPi n) (stdGaussianE n) :=
  ⟨WithLp.measurable_toLp 2 _, map_toLp_stdGaussianPi n⟩

/-! ### 1. Efron–Stein Inequality -/

/-- The coordinate-wise conditional expectation `E^{(i)}[f](x) = ∫ y, f (update x i y) d(μs i)`
obtained by integrating out the `i`-th coordinate while holding all other coordinates fixed. -/
noncomputable def condExpExceptCoord {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μs : Fin n → Measure Ω) (i : Fin n) (f : (Fin n → Ω) → ℝ) : (Fin n → Ω) → ℝ :=
  fun x ↦ ∫ y, f (Function.update x i y) ∂(μs i)

/-- Function-level unfolding of `condExpExceptCoord`. -/
theorem condExpExceptCoord_def {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μs : Fin n → Measure Ω) (i : Fin n) (f : (Fin n → Ω) → ℝ) :
    condExpExceptCoord μs i f = fun x ↦ ∫ y, f (Function.update x i y) ∂(μs i) := by rfl

/-- Pointwise evaluation of `condExpExceptCoord`. -/
@[simp]
theorem condExpExceptCoord_apply {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μs : Fin n → Measure Ω) (i : Fin n) (f : (Fin n → Ω) → ℝ) (x : Fin n → Ω) :
    condExpExceptCoord μs i f x = ∫ y, f (Function.update x i y) ∂(μs i) := by rfl

private lemma efronStein_of_measurable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μs : Fin n → Measure Ω) [∀ i, IsProbabilityMeasure (μs i)]
    {f : (Fin n → Ω) → ℝ} (hf_meas : Measurable f) (hf : MemLp f 2 (Measure.pi μs)) :
    variance f (Measure.pi μs) ≤
      ∑ i : Fin n, ∫ x, (f x - condExpExceptCoord μs i f x) ^ 2 ∂(Measure.pi μs) := by
  have hES := TauCeti.Probability.efronStein μs hf_meas hf
  rw [← hf.ofReal_variance_eq] at hES
  have hcoord (i : Fin n) :
      ∫⁻ x, evariance (fun y ↦ f (Function.update x i y)) (μs i) ∂(Measure.pi μs) =
        ENNReal.ofReal (∫ x, (f x - condExpExceptCoord μs i f x) ^ 2 ∂(Measure.pi μs)) := by
    have hmp := TauCeti.measurePreserving_update_prod_pi μs i
    have hF_meas : Measurable (fun p : (Fin n → Ω) × Ω ↦ f (Function.update p.1 i p.2)) :=
      hf_meas.comp measurable_update'
    have hF_lp : MemLp (fun p : (Fin n → Ω) × Ω ↦ f (Function.update p.1 i p.2)) 2
        ((Measure.pi μs).prod (μs i)) := hf.comp_measurePreserving hmp
    have hmean_lp : MemLp (condExpExceptCoord μs i f) 2 (Measure.pi μs) := by
      have hK : Measurable (fun x : Fin n → Ω ↦ (μs i).map (Prod.mk x)) :=
        Measurable.map_prodMk_left
      have hbind : (Measure.pi μs).bind (fun x ↦ (μs i).map (Prod.mk x)) =
          (Measure.pi μs).prod (μs i) :=
        (Measure.prod_eq_of_sfinite (Measure.pi μs) (μs i)).symm
      have hprob : ∀ᵐ x ∂(Measure.pi μs), IsProbabilityMeasure ((μs i).map (Prod.mk x)) :=
        .of_forall fun _ ↦ inferInstance
      have hbm := TauCeti.Probability.memLp_integral_bind hK hprob (hbind ▸ hF_lp)
      refine hbm.ae_eq (.of_forall fun x ↦ ?_)
      rw [integral_map measurable_prodMk_left.aemeasurable hF_meas.aestronglyMeasurable]
      rfl
    have hdiff_lp : MemLp (fun x ↦ f x - condExpExceptCoord μs i f x) 2 (Measure.pi μs) :=
      hf.sub hmean_lp
    have hsq_int : Integrable (fun x ↦ (f x - condExpExceptCoord μs i f x) ^ 2)
        (Measure.pi μs) := hdiff_lp.integrable_sq
    have hupd_eq (x : Fin n → Ω) (y : Ω) :
        condExpExceptCoord μs i f (Function.update x i y) = condExpExceptCoord μs i f x := by
      simp only [condExpExceptCoord_apply, Function.update_idem]
    have hvar_ae : ∀ᵐ x ∂(Measure.pi μs),
        evariance (fun y ↦ f (Function.update x i y)) (μs i) =
          ENNReal.ofReal (∫ y, (f (Function.update x i y) -
            condExpExceptCoord μs i f x) ^ 2 ∂(μs i)) := by
      filter_upwards [TauCeti.ae_memLp_pi_update μs i hf] with x hx
      rw [← hx.ofReal_variance_eq, variance_eq_integral hx.aemeasurable]
      rfl
    have hG_int : Integrable (fun x ↦ ∫ y, (f (Function.update x i y) -
        condExpExceptCoord μs i f x) ^ 2 ∂(μs i)) (Measure.pi μs) := by
      have hcomp := (hmp.integrable_comp_of_integrable hsq_int).integral_prod_left
      simpa only [Function.comp_def, hupd_eq] using hcomp
    rw [lintegral_congr_ae hvar_ae, ← ofReal_integral_eq_lintegral_ofReal hG_int
      (.of_forall fun x ↦ integral_nonneg fun y ↦ sq_nonneg _)]
    congr 1
    have hfub := TauCeti.integral_integral_update_pi μs i hsq_int
    simpa only [hupd_eq] using hfub
  simp_rw [hcoord] at hES
  have hnn : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      0 ≤ ∫ x, (f x - condExpExceptCoord μs i f x) ^ 2 ∂(Measure.pi μs) :=
    fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  rw [← ENNReal.ofReal_sum_of_nonneg hnn] at hES
  exact (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg hnn)).mp hES

/-- **Efron–Stein Inequality**: for any square-integrable function `f` of `n` independent random
variables with marginal distributions `μs i`, the variance of `f` under `Measure.pi μs` is bounded
above by the sum of the expected squared coordinate fluctuations
`∑ i, ∫ x, (f x - condExpExceptCoord μs i f x) ^ 2 ∂(Measure.pi μs)`. -/
theorem efronStein {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μs : Fin n → Measure Ω) [∀ i, IsProbabilityMeasure (μs i)]
    (f : (Fin n → Ω) → ℝ) (hf : MemLp f 2 (Measure.pi μs)) :
    variance f (Measure.pi μs) ≤
      ∑ i : Fin n, ∫ x, (f x - condExpExceptCoord μs i f x) ^ 2 ∂(Measure.pi μs) := by
  let g : (Fin n → Ω) → ℝ := hf.aestronglyMeasurable.mk f
  have hg_meas : Measurable g := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hfg : f =ᵐ[Measure.pi μs] g := hf.aestronglyMeasurable.ae_eq_mk
  have hg_lp : MemLp g 2 (Measure.pi μs) := hf.ae_eq hfg
  rw [variance_congr hfg]
  refine (efronStein_of_measurable μs hg_meas hg_lp).trans_eq ?_
  refine Finset.sum_congr rfl fun i _ ↦ integral_congr_ae ?_
  have hmp := TauCeti.measurePreserving_update_prod_pi μs i
  have hprod : (fun p : (Fin n → Ω) × Ω ↦ f (Function.update p.1 i p.2)) =ᵐ[
      (Measure.pi μs).prod (μs i)]
      (fun p ↦ g (Function.update p.1 i p.2)) :=
    hmp.quasiMeasurePreserving.ae_eq_comp hfg
  filter_upwards [hfg, Measure.ae_ae_of_ae_prod hprod] with x hfx hslice
  rw [hfx, condExpExceptCoord_apply, condExpExceptCoord_apply, integral_congr_ae hslice]

/-! ### 2. One-Dimensional Gaussian Poincaré Inequality -/

/-- A function `f : ℝ → ℝ` is smooth and compactly supported (`f ∈ C_c^\infty(ℝ)`). -/
def CompactlySupportedSmooth (f : ℝ → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f

/-- Definitional unfolding of `CompactlySupportedSmooth`. -/
@[simp]
theorem CompactlySupportedSmooth_def (f : ℝ → ℝ) :
    CompactlySupportedSmooth f ↔ ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f := Iff.rfl

/-- **One-dimensional Gaussian Poincaré inequality** for smooth compactly supported functions:
under the standard Gaussian measure `gaussianReal 0 1`, `Var(f) ≤ ∫ (f')² dγ`. -/
theorem gaussianPoincare {f : ℝ → ℝ} (hf : CompactlySupportedSmooth f) :
    variance (fun x ↦ f x) (gaussianReal 0 1) ≤
      ∫ x, (deriv f x) ^ 2 ∂(gaussianReal 0 1) := by
  obtain ⟨A, hA⟩ := hf.2.exists_bound_of_continuous hf.1.continuous
  obtain ⟨B, hB⟩ := (hf.2.fderiv ℝ).exists_bound_of_continuous
    (hf.1.continuous_fderiv (by simp))
  have hf_lp : MemLp f 2 (gaussianReal 0 1) :=
    MemLp.of_bound hf.1.continuous.aestronglyMeasurable A (.of_forall hA)
  have hdf_lp : MemLp (fun x ↦ ‖fderiv ℝ f x‖) 2 (gaussianReal 0 1) :=
    MemLp.of_bound (hf.1.continuous_fderiv (by simp)).norm.aestronglyMeasurable B
      (.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact hB x)
  have hpoinc := TauCeti.Probability.poincareInequality_gaussianReal_zero_one.apply
    f hf.1 hf_lp hdf_lp
  simpa only [one_mul, ← norm_deriv_eq_norm_fderiv, Real.norm_eq_abs, sq_abs] using hpoinc

/-! ### 3. Gaussian Sobolev Space $W^{1,2}(\gamma^{\otimes n})$, Density, and Mollification -/

/-- Membership in the Gaussian Sobolev space $W^{1,2}(\gamma)$: both `f` and its Fréchet
derivative `fderiv ℝ f` belong to `L²(γ)`. -/
def MemW12Gaussian (n : ℕ) (f : E n → ℝ) (γ : Measure (E n)) : Prop :=
  MemLp f 2 γ ∧ MemLp (fun x ↦ fderiv ℝ f x) 2 γ

/-- Definitional unfolding of `MemW12Gaussian`. -/
@[simp]
theorem MemW12Gaussian_def (n : ℕ) (f : E n → ℝ) (γ : Measure (E n)) :
    MemW12Gaussian n f γ ↔ MemLp f 2 γ ∧ MemLp (fun x ↦ fderiv ℝ f x) 2 γ := Iff.rfl

/-- The squared Gaussian Sobolev norm
`‖f‖_{W^{1,2}(γ)}² = eLpNorm f 2 γ ^ 2 + eLpNorm (fun x ↦ ‖fderiv ℝ f x‖) 2 γ ^ 2`
valued in `ℝ≥0∞`. -/
noncomputable def GaussianSobolevNormSq (n : ℕ) (f : E n → ℝ) (γ : Measure (E n)) : ℝ≥0∞ :=
  eLpNorm f 2 γ ^ 2 + eLpNorm (fun x ↦ ‖fderiv ℝ f x‖) 2 γ ^ 2

/-- Definitional unfolding of `GaussianSobolevNormSq`. -/
@[simp]
theorem GaussianSobolevNormSq_def (n : ℕ) (f : E n → ℝ) (γ : Measure (E n)) :
    GaussianSobolevNormSq n f γ =
      eLpNorm f 2 γ ^ 2 + eLpNorm (fun x ↦ ‖fderiv ℝ f x‖) 2 γ ^ 2 := by rfl

private lemma eLpNorm_two_le_of_integral_norm_sq_le {α F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup F] {μ : Measure α} {w : α → F} (hw : MemLp w 2 μ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hint : ∫ x, ‖w x‖ ^ 2 ∂μ ≤ δ ^ 2) :
    eLpNorm w 2 μ ≤ ENNReal.ofReal δ := by
  rw [← ENNReal.ofReal_toReal hw.eLpNorm_ne_top]
  refine ENNReal.ofReal_le_ofReal ?_
  have hsq : ‖hw.toLp w‖ ^ 2 ≤ δ ^ 2 := by rwa [hw.norm_toLp_sq]
  rw [← Lp.norm_toLp]
  exact (abs_le_of_sq_le_sq' hsq hδ).2

private lemma eLpNorm_two_le_of_forall_norm_le {α F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup F] {μ : Measure α} [IsProbabilityMeasure μ] {w : α → F}
    (hw : AEStronglyMeasurable w μ) {δ : ℝ} (hδ : 0 ≤ δ) (hb : ∀ x, ‖w x‖ ≤ δ) :
    eLpNorm w 2 μ ≤ ENNReal.ofReal δ := by
  have hmem : MemLp w 2 μ := MemLp.of_bound hw δ (.of_forall hb)
  have hsq_int : Integrable (fun x ↦ ‖w x‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hw).mp hmem
  refine eLpNorm_two_le_of_integral_norm_sq_le hmem hδ ?_
  calc ∫ x, ‖w x‖ ^ 2 ∂μ ≤ ∫ _, δ ^ 2 ∂μ :=
        integral_mono hsq_int (integrable_const _) fun x ↦
          pow_le_pow_left₀ (norm_nonneg _) (hb x) 2
    _ = δ ^ 2 := by simp

/-- Stage B of Gaussian Sobolev density: every compactly supported `C¹` function `u : E n → ℝ` can
be approximated uniformly (simultaneously in value and Fréchet derivative) by a smooth compactly
supported function `g ∈ C_c^\infty(E n)`. -/
private lemma exists_smooth_compactSupport_uniform_approx_of_contDiff_one {n : ℕ}
    {u : E n → ℝ} (hu : ContDiff ℝ 1 u) (huc : HasCompactSupport u) {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : E n → ℝ, ContDiff ℝ (⊤ : ℕ∞) g ∧ HasCompactSupport g ∧
      (∀ x, ‖(u - g) x‖ ≤ δ) ∧ (∀ x, ‖fderiv ℝ (u - g) x‖ ≤ δ) := by
  let ρ : ℕ → ContDiffBump (0 : E n) := ContDiffBump.shrinking (c := (0 : E n)) zero_lt_one
  let g : ℕ → E n → ℝ := fun k ↦ (ρ k).normed volume ⋆[lsmul ℝ ℝ, volume] u
  have hg_smooth (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (g k) :=
    (ρ k).hasCompactSupport_normed.contDiff_convolution_left _ (ρ k).contDiff_normed
      hu.continuous.locallyIntegrable
  have hg_cs (k : ℕ) : HasCompactSupport (g k) :=
    (ρ k).hasCompactSupport_normed.convolution (lsmul ℝ ℝ) huc
  have hpre : (lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).precompR (E n) =
      (lsmul ℝ ℝ : ℝ →L[ℝ] (E n →L[ℝ] ℝ) →L[ℝ] (E n →L[ℝ] ℝ)) := by
    ext a B; rfl
  have hdg_eq (k : ℕ) :
      fderiv ℝ (g k) = (ρ k).normed volume ⋆[lsmul ℝ ℝ, volume] (fderiv ℝ u) := by
    have hloc : LocallyIntegrable ((ρ k).normed volume) volume :=
      (ρ k).continuous_normed.locallyIntegrable
    funext x
    rw [← hpre]
    exact (huc.hasFDerivAt_convolution_right (lsmul ℝ ℝ) hloc hu x).fderiv
  have hu_uc : UniformContinuous u := huc.uniformContinuous_of_continuous hu.continuous
  have hdu_uc : UniformContinuous (fderiv ℝ u) :=
    (huc.fderiv ℝ).uniformContinuous_of_continuous (hu.continuous_fderiv one_ne_zero)
  have h_tend_u : TendstoUniformly g u atTop :=
    ContDiffBump.tendstoUniformly_normed_convolution
      (ContDiffBump.tendsto_rOut_shrinking zero_lt_one) hu_uc
  have h_tend_du : TendstoUniformly (fun k ↦ fderiv ℝ (g k)) (fderiv ℝ u) atTop := by
    simp_rw [hdg_eq]
    exact ContDiffBump.tendstoUniformly_normed_convolution
      (ContDiffBump.tendsto_rOut_shrinking zero_lt_one) hdu_uc
  have hev_u := (Metric.tendstoUniformly_iff.mp h_tend_u) δ hδ
  have hev_du := (Metric.tendstoUniformly_iff.mp h_tend_du) δ hδ
  obtain ⟨k, hk_u, hk_du⟩ := (hev_u.and hev_du).exists
  refine ⟨g k, hg_smooth k, hg_cs k, fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [Pi.sub_apply, ← dist_eq_norm]
    exact (hk_u x).le
  · have hsub_d : fderiv ℝ (u - g k) x = fderiv ℝ u x - fderiv ℝ (g k) x :=
      (((hu.differentiable one_ne_zero x).hasFDerivAt.sub
        ((hg_smooth k).differentiable (by simp) x).hasFDerivAt).fderiv)
    rw [hsub_d, ← dist_eq_norm]
    exact (hk_du x).le

/-- Stage A of Gaussian Sobolev density: every `C¹` function `f ∈ W^{1,2}(\gamma^{\otimes n})` can
be approximated in `W^{1,2}(\gamma^{\otimes n})` by a compactly supported `C¹` function `u`. -/
private lemma exists_contDiff_one_compactSupport_approx_W12Gaussian {n : ℕ}
    {f : E n → ℝ} (hf_w12 : MemW12Gaussian n f (stdGaussianE n))
    (hf_diff : Differentiable ℝ f) (hf_cont : Continuous (fun x ↦ fderiv ℝ f x))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ u : E n → ℝ, ContDiff ℝ 1 u ∧ HasCompactSupport u ∧
      eLpNorm (f - u) 2 (stdGaussianE n) ≤ ENNReal.ofReal δ ∧
      eLpNorm (fun x ↦ ‖fderiv ℝ (f - u) x‖) 2 (stdGaussianE n) ≤ ENNReal.ofReal δ := by
  let μ := stdGaussianE n
  have hf_c1 : ContDiff ℝ 1 f := contDiff_one_iff_fderiv.mpr ⟨hf_diff, hf_cont⟩
  let χ₀ : ContDiffBump (0 : E n) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  have hχc : ContDiff ℝ (⊤ : ℕ∞) (χ₀ : E n → ℝ) := χ₀.contDiff
  obtain ⟨C₀, hC₀⟩ := (χ₀.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (hχc.continuous_fderiv (by simp))
  let C : ℝ := max C₀ 0
  have hC_nn : 0 ≤ C := le_max_right C₀ 0
  have hC (y : E n) : ‖fderiv ℝ (χ₀ : E n → ℝ) y‖ ≤ C := (hC₀ y).trans (le_max_left C₀ 0)
  let s : ℕ → ℝ := fun m ↦ ((m : ℝ) + 1)⁻¹
  have hs_pos (m : ℕ) : 0 < s m := by dsimp [s]; positivity
  have hs_le_one (m : ℕ) : s m ≤ 1 := by
    dsimp [s]
    exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m])
  let ψ : ℕ → E n → ℝ := fun m x ↦ χ₀ (s m • x)
  let u : ℕ → E n → ℝ := fun m x ↦ ψ m x * f x
  have hψ_c1 (m : ℕ) : ContDiff ℝ 1 (ψ m) :=
    (hχc.of_le (by simp)).comp (contDiff_id.const_smul (s m))
  have hu_c1 (m : ℕ) : ContDiff ℝ 1 (u m) := (hψ_c1 m).mul hf_c1
  have hu_cs (m : ℕ) : HasCompactSupport (u m) :=
    (χ₀.hasCompactSupport.comp_smul (hs_pos m).ne').mul_right
  have hψ_fderiv (m : ℕ) (x : E n) :
      HasFDerivAt (ψ m) (s m • fderiv ℝ (χ₀ : E n → ℝ) (s m • x)) x := by
    have hcomp := (hχc.differentiable (by simp) (s m • x)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).const_smul (s m))
    refine hcomp.congr_fderiv ?_
    ext v
    simp
  have hψ_norm_fderiv_le (m : ℕ) (x : E n) : ‖fderiv ℝ (ψ m) x‖ ≤ C := by
    rw [(hψ_fderiv m x).fderiv, norm_smul, Real.norm_eq_abs, abs_of_pos (hs_pos m)]
    calc s m * ‖fderiv ℝ (χ₀ : E n → ℝ) (s m • x)‖
        ≤ 1 * C := mul_le_mul (hs_le_one m) (hC _) (norm_nonneg _) zero_le_one
      _ = C := one_mul C
  have hsub_val_le (m : ℕ) (x : E n) : ‖(f - u m) x‖ ≤ ‖f x‖ := by
    have h1 : (f - u m) x = (1 - ψ m x) * f x := by dsimp [u]; ring
    have hψ0 : 0 ≤ ψ m x := χ₀.nonneg
    have hψ1 : ψ m x ≤ 1 := χ₀.le_one
    rw [h1, norm_mul, Real.norm_eq_abs (1 - ψ m x), abs_of_nonneg (sub_nonneg.mpr hψ1)]
    calc (1 - ψ m x) * ‖f x‖ ≤ 1 * ‖f x‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ = ‖f x‖ := one_mul _
  have hsub_fderiv_eq (m : ℕ) (x : E n) :
      fderiv ℝ (f - u m) x =
        (1 - ψ m x) • fderiv ℝ f x - (fderiv ℝ (ψ m) x).smulRight (f x) := by
    have hu_d : HasFDerivAt (u m)
        (ψ m x • fderiv ℝ f x + (fderiv ℝ (ψ m) x).smulRight (f x)) x := by
      have h := (((hψ_c1 m).differentiable one_ne_zero x).hasFDerivAt.smul (hf_diff x).hasFDerivAt)
      convert h using 1
    have hsub_d := ((hf_diff x).hasFDerivAt.sub hu_d).fderiv
    rw [hsub_d]
    ext v
    simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
    ring
  have hsub_fderiv_le (m : ℕ) (x : E n) :
      ‖fderiv ℝ (f - u m) x‖ ≤ ‖fderiv ℝ f x‖ + C * ‖f x‖ := by
    rw [hsub_fderiv_eq m x]
    have hψ0 : 0 ≤ ψ m x := χ₀.nonneg
    have hψ1 : ψ m x ≤ 1 := χ₀.le_one
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hψ1)]
      calc (1 - ψ m x) * ‖fderiv ℝ f x‖ ≤ 1 * ‖fderiv ℝ f x‖ :=
            mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        _ = ‖fderiv ℝ f x‖ := one_mul _
    · rw [ContinuousLinearMap.norm_smulRight_apply]
      exact mul_le_mul_of_nonneg_right (hψ_norm_fderiv_le m x) (norm_nonneg _)
  have hev_zero (x : E n) :
      ∀ᶠ m : ℕ in atTop, (f - u m) x = 0 ∧ fderiv ℝ (f - u m) x = 0 := by
    have ht : Tendsto (fun m : ℕ ↦ s m • x) atTop (𝓝 (0 : E n)) := by
      simpa [s] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const x
    filter_upwards [ht.eventually (Metric.ball_mem_nhds (0 : E n) zero_lt_one)] with m hm
    have hψ_one : ψ m x = 1 :=
      χ₀.one_of_mem_closedBall (Metric.ball_subset_closedBall hm)
    have hdχ_zero : fderiv ℝ (χ₀ : E n → ℝ) (s m • x) = 0 := by
      have hev : (χ₀ : E n → ℝ) =ᶠ[𝓝 (s m • x)] fun _ ↦ (1 : ℝ) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hm] with y hy
        exact χ₀.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
      rw [hev.fderiv_eq]
      simp
    have hdψ_zero : fderiv ℝ (ψ m) x = 0 := by
      rw [(hψ_fderiv m x).fderiv, hdχ_zero, smul_zero]
    refine ⟨?_, ?_⟩
    · simp [Pi.sub_apply, u, hψ_one]
    · rw [hsub_fderiv_eq m x, hψ_one, sub_self, zero_smul, hdψ_zero]
      ext v; simp
  have hf_sq_int : Integrable (fun x ↦ ‖f x‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hf_w12.1.aestronglyMeasurable).mp hf_w12.1
  have hsub_lp (m : ℕ) : MemLp (f - u m) 2 μ :=
    hf_w12.1.norm.mono' (hf_c1.continuous.sub (hu_c1 m).continuous).aestronglyMeasurable
      (.of_forall (hsub_val_le m))
  have hdsub_lp (m : ℕ) : MemLp (fun x ↦ ‖fderiv ℝ (f - u m) x‖) 2 μ := by
    have hdom : MemLp (fun x ↦ ‖fderiv ℝ f x‖ + C * ‖f x‖) 2 μ :=
      hf_w12.2.norm.add (hf_w12.1.norm.const_mul C)
    exact hdom.mono'
      (((hf_c1.sub (hu_c1 m)).continuous_fderiv one_ne_zero).norm.aestronglyMeasurable)
      (.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact hsub_fderiv_le m x)
  have h_tend_val :
      Tendsto (fun m ↦ ∫ x, ‖(f - u m) x‖ ^ 2 ∂μ) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence
      (F := fun m (x : E n) ↦ ‖(f - u m) x‖ ^ 2) (f := fun _ ↦ (0 : ℝ))
      (fun x ↦ ‖f x‖ ^ 2)
      (fun m ↦ ((hf_c1.continuous.sub (hu_c1 m).continuous).norm.pow 2).aestronglyMeasurable)
      hf_sq_int
      (fun m ↦ .of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hsub_val_le m x) 2)
      (.of_forall fun x ↦ tendsto_const_nhds.congr' (by
        filter_upwards [hev_zero x] with m hm
        rw [hm.1, norm_zero, sq, zero_mul]))
    simpa only [integral_zero] using h
  have h_tend_grad :
      Tendsto (fun m ↦ ∫ x, ‖fderiv ℝ (f - u m) x‖ ^ 2 ∂μ) atTop (𝓝 0) := by
    have hdom_int : Integrable (fun x ↦ (‖fderiv ℝ f x‖ + C * ‖f x‖) ^ 2) μ :=
      (hf_w12.2.norm.add (hf_w12.1.norm.const_mul C)).integrable_sq
    have h := tendsto_integral_of_dominated_convergence
      (F := fun m (x : E n) ↦ ‖fderiv ℝ (f - u m) x‖ ^ 2) (f := fun _ ↦ (0 : ℝ))
      (fun x ↦ (‖fderiv ℝ f x‖ + C * ‖f x‖) ^ 2)
      (fun m ↦ ((((hf_c1.sub (hu_c1 m)).continuous_fderiv
        one_ne_zero).norm).pow 2).aestronglyMeasurable)
      hdom_int
      (fun m ↦ .of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hsub_fderiv_le m x) 2)
      (.of_forall fun x ↦ tendsto_const_nhds.congr' (by
        filter_upwards [hev_zero x] with m hm
        rw [hm.2, norm_zero, sq, zero_mul]))
    simpa only [integral_zero] using h
  have hδ2 : 0 < δ ^ 2 := sq_pos_of_pos hδ
  have hev_v := h_tend_val.eventually (gt_mem_nhds hδ2)
  have hev_g := h_tend_grad.eventually (gt_mem_nhds hδ2)
  obtain ⟨m, hm_v, hm_g⟩ := (hev_v.and hev_g).exists
  refine ⟨u m, hu_c1 m, hu_cs m,
    eLpNorm_two_le_of_integral_norm_sq_le (hsub_lp m) hδ.le hm_v.le, ?_⟩
  have hnorm_sq : ∫ x, ‖‖fderiv ℝ (f - u m) x‖‖ ^ 2 ∂μ ≤ δ ^ 2 := by
    simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hm_g.le
  exact eLpNorm_two_le_of_integral_norm_sq_le (hdsub_lp m) hδ.le hnorm_sq

/-- **Density of $C_c^\infty(\mathbb{R}^n)$ in $W^{1,2}(\gamma^{\otimes n})$**: for any
continuously differentiable function `f : E n → ℝ` belonging to
`MemW12Gaussian n f (stdGaussianE n)` and any `ε > 0`, there exists a smooth compactly supported
function `g : E n → ℝ` such that
`GaussianSobolevNormSq n (f - g) (stdGaussianE n) < ENNReal.ofReal ε`. -/
theorem dense_smooth_compactSupport_W12Gaussian {n : ℕ} :
    ∀ f : E n → ℝ, MemW12Gaussian n f (stdGaussianE n) →
    Differentiable ℝ f →
    Continuous (fun x ↦ fderiv ℝ f x) →
    ∀ ε > 0, ∃ g : E n → ℝ, ContDiff ℝ (⊤ : ℕ∞) g ∧ HasCompactSupport g ∧
      GaussianSobolevNormSq n (f - g) (stdGaussianE n) < ENNReal.ofReal ε := by
  intro f hf_w12 hf_diff hf_cont ε hε
  let μ := stdGaussianE n
  let δ : ℝ := Real.sqrt (ε / 10)
  have hδ : 0 < δ := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨u, hu_c1, hu_cs, hfu_val, hfu_grad⟩ :=
    exists_contDiff_one_compactSupport_approx_W12Gaussian hf_w12 hf_diff hf_cont hδ
  obtain ⟨g, hg_smooth, hg_cs, hug_val, hug_grad⟩ :=
    exists_smooth_compactSupport_uniform_approx_of_contDiff_one hu_c1 hu_cs hδ
  refine ⟨g, hg_smooth, hg_cs, ?_⟩
  have hfg_eq : f - g = (f - u) + (u - g) := by ext x; simp
  have hdfg_le (x : E n) :
      ‖fderiv ℝ (f - g) x‖ ≤ ‖fderiv ℝ (f - u) x‖ + ‖fderiv ℝ (u - g) x‖ := by
    have hu_d : DifferentiableAt ℝ u x := hu_c1.differentiable one_ne_zero x
    have hg_d : DifferentiableAt ℝ g x := hg_smooth.differentiable (by simp) x
    have h1 := ((hf_diff x).hasFDerivAt.sub hg_d.hasFDerivAt).fderiv
    have h2 := ((hf_diff x).hasFDerivAt.sub hu_d.hasFDerivAt).fderiv
    have h3 := (hu_d.hasFDerivAt.sub hg_d.hasFDerivAt).fderiv
    have hsum : fderiv ℝ (f - g) x = fderiv ℝ (f - u) x + fderiv ℝ (u - g) x := by
      rw [h1, h2, h3]
      ext v
      simp only [add_apply, sub_apply]
      ring
    rw [hsum]
    exact norm_add_le _ _
  have hug_lp_val : eLpNorm (u - g) 2 μ ≤ ENNReal.ofReal δ :=
    eLpNorm_two_le_of_forall_norm_le
      (hu_c1.continuous.sub hg_smooth.continuous).aestronglyMeasurable hδ.le hug_val
  have hug_lp_grad : eLpNorm (fun x ↦ ‖fderiv ℝ (u - g) x‖) 2 μ ≤ ENNReal.ofReal δ :=
    eLpNorm_two_le_of_forall_norm_le
      (((hu_c1.sub (hg_smooth.of_le (by simp))).continuous_fderiv
        one_ne_zero).norm.aestronglyMeasurable)
      hδ.le fun x ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact hug_grad x
  have hval_le : eLpNorm (f - g) 2 μ ≤ ENNReal.ofReal (2 * δ) := by
    calc eLpNorm (f - g) 2 μ
        = eLpNorm ((f - u) + (u - g)) 2 μ := by rw [hfg_eq]
      _ ≤ eLpNorm (f - u) 2 μ + eLpNorm (u - g) 2 μ := eLpNorm_add_le one_le_two
      _ ≤ ENNReal.ofReal δ + ENNReal.ofReal δ := add_le_add hfu_val hug_lp_val
      _ = ENNReal.ofReal (2 * δ) := by
          rw [← ENNReal.ofReal_add hδ.le hδ.le, two_mul]
  have hf_c1 : ContDiff ℝ 1 f := contDiff_one_iff_fderiv.mpr ⟨hf_diff, hf_cont⟩
  have hgrad_le : eLpNorm (fun x ↦ ‖fderiv ℝ (f - g) x‖) 2 μ ≤ ENNReal.ofReal (2 * δ) := by
    calc eLpNorm (fun x ↦ ‖fderiv ℝ (f - g) x‖) 2 μ
        ≤ eLpNorm ((fun x ↦ ‖fderiv ℝ (f - u) x‖) + (fun x ↦ ‖fderiv ℝ (u - g) x‖)) 2 μ :=
          eLpNorm_mono_real
            (((hf_c1.sub (hg_smooth.of_le (by simp))).continuous_fderiv
              one_ne_zero).norm.aestronglyMeasurable)
            fun x ↦ by
              rw [Real.norm_of_nonneg (norm_nonneg _)]
              exact hdfg_le x
      _ ≤ eLpNorm (fun x ↦ ‖fderiv ℝ (f - u) x‖) 2 μ +
            eLpNorm (fun x ↦ ‖fderiv ℝ (u - g) x‖) 2 μ :=
          eLpNorm_add_le one_le_two
      _ ≤ ENNReal.ofReal δ + ENNReal.ofReal δ := add_le_add hfu_grad hug_lp_grad
      _ = ENNReal.ofReal (2 * δ) := by
          rw [← ENNReal.ofReal_add hδ.le hδ.le, two_mul]
  rw [GaussianSobolevNormSq_def]
  calc eLpNorm (f - g) 2 μ ^ 2 + eLpNorm (fun x ↦ ‖fderiv ℝ (f - g) x‖) 2 μ ^ 2
      ≤ ENNReal.ofReal (2 * δ) ^ 2 + ENNReal.ofReal (2 * δ) ^ 2 :=
        add_le_add (pow_le_pow_left' hval_le 2) (pow_le_pow_left' hgrad_le 2)
    _ = ENNReal.ofReal (8 * δ ^ 2) := by
        have h2d : 0 ≤ 2 * δ := by positivity
        rw [← ENNReal.ofReal_pow h2d 2, ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
        congr 1; ring
    _ < ENNReal.ofReal ε := by
        refine ENNReal.ofReal_lt_ofReal_iff hε |>.mpr ?_
        dsimp [δ]
        rw [Real.sq_sqrt (by positivity)]
        linarith

/-- Smooth mollification of `f : E n → ℝ` at scale `ε > 0` by convolution with a normalized smooth
bump supported in `ball 0 ε`. -/
noncomputable def mollify {n : ℕ} (ε : ℝ) (f : E n → ℝ) : E n → ℝ :=
  if hε : 0 < ε then
    (⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩ : ContDiffBump (0 : E n)).normed volume ⋆[
      ContinuousLinearMap.lsmul ℝ ℝ, volume] f
  else f

/-- Definitional unfolding of `mollify`. -/
theorem mollify_def {n : ℕ} (ε : ℝ) (f : E n → ℝ) :
    mollify ε f =
      if hε : 0 < ε then
        (⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩ : ContDiffBump (0 : E n)).normed volume ⋆[
          ContinuousLinearMap.lsmul ℝ ℝ, volume] f
      else f := by rfl

/-- Smoothness of bump mollification: for any locally integrable function `f : E n → ℝ` and
scale `ε > 0`, `mollify ε f` is infinitely differentiable (`C^∞`). -/
theorem mollify_contDiff {n : ℕ} {f : E n → ℝ} (hf : LocallyIntegrable f volume)
    {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ (⊤ : ℕ∞) (mollify ε f) := by
  let ρ : ContDiffBump (0 : E n) := ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩
  have hm : mollify ε f = ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f := by
    rw [mollify_def]
    split_ifs
    rfl
  rw [hm]
  exact ρ.hasCompactSupport_normed.contDiff_convolution_left _ ρ.contDiff_normed hf

/-- Lipschitz preservation under bump mollification: if `f : E n → ℝ` is `L`-Lipschitz and
`0 < ε`, then `mollify ε f` is also `L`-Lipschitz. -/
theorem mollify_lipschitzWith {n : ℕ} {f : E n → ℝ} {L : ℝ≥0}
    (hf : LipschitzWith L f) {ε : ℝ} (hε : 0 < ε) :
    LipschitzWith L (mollify ε f) := by
  let ρ : ContDiffBump (0 : E n) := ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩
  have hm : mollify ε f = ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f := by
    rw [mollify_def]
    split_ifs
    rfl
  rw [hm, lipschitzWith_iff_dist_le_mul]
  intro x y
  have h_int (u : E n) : Integrable (fun z : E n ↦ ρ.normed volume z * f (u - z)) volume :=
    (ρ.continuous_normed.mul
      (hf.continuous.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      ρ.hasCompactSupport_normed.mul_right
  have hconv (u : E n) :
      (ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) u =
        ∫ z : E n, ρ.normed volume z * f (u - z) ∂volume := by
    simp [convolution_def]
  rw [hconv x, hconv y, Real.dist_eq, ← integral_sub (h_int x) (h_int y)]
  have hsub : (fun z : E n ↦ ρ.normed volume z * f (x - z) - ρ.normed volume z * f (y - z)) =
      fun z : E n ↦ ρ.normed volume z * (f (x - z) - f (y - z)) := by
    ext z; ring
  rw [hsub, ← Real.norm_eq_abs]
  calc ‖∫ z : E n, ρ.normed volume z * (f (x - z) - f (y - z)) ∂volume‖
      ≤ ∫ z : E n, ‖ρ.normed volume z * (f (x - z) - f (y - z))‖ ∂volume :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ z : E n, ρ.normed volume z * ((L : ℝ) * dist x y) ∂volume := by
        refine integral_mono
          (((h_int x).sub (h_int y)).congr
            (.of_forall fun z ↦ by dsimp only [Pi.sub_apply]; ring)).norm
          ((ρ.continuous_normed.integrable_of_hasCompactSupport
            ρ.hasCompactSupport_normed).mul_const _) fun z ↦ ?_
        rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (ρ.nonneg_normed _), Real.norm_eq_abs,
          ← Real.dist_eq]
        refine mul_le_mul_of_nonneg_left ?_ (ρ.nonneg_normed _)
        simpa only [dist_sub_right] using hf.dist_le_mul (x - z) (y - z)
    _ = (∫ z : E n, ρ.normed volume z ∂volume) * ((L : ℝ) * dist x y) :=
        integral_mul_const _ _
    _ = (L : ℝ) * dist x y := by
        rw [ρ.integral_normed, one_mul]

/-- Uniform approximation error bound for `mollify ε f` when `f : E n → ℝ` is `L`-Lipschitz and
`0 < ε`: `|mollify ε f x - f x| ≤ L * ε` for all `x : E n`. -/
theorem mollify_dist_le_of_lipschitz {n : ℕ} {f : E n → ℝ} {L : ℝ≥0}
    (hf : LipschitzWith L f) {ε : ℝ} (hε : 0 < ε) (x : E n) :
    |mollify ε f x - f x| ≤ (L : ℝ) * ε := by
  let ρ : ContDiffBump (0 : E n) := ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩
  have hm : mollify ε f = ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f := by
    rw [mollify_def]
    split_ifs
    rfl
  rw [hm, ← Real.dist_eq]
  refine ρ.dist_normed_convolution_le hf.continuous.aestronglyMeasurable fun y hy ↦ ?_
  exact (hf.dist_le_mul y x).trans
    (mul_le_mul_of_nonneg_left (mem_ball.mp hy).le L.coe_nonneg)

/-- Uniform convergence of the smooth mollification `mollify ε f → f` on `E n` as `ε ↓ 0` for any
`L`-Lipschitz function `f : E n → ℝ`. -/
theorem mollify_tendstoUniformly_of_lipschitz {n : ℕ} {f : E n → ℝ} {L : ℝ≥0}
    (hf : LipschitzWith L f) :
    TendstoUniformly (fun ε ↦ mollify ε f) f (nhdsWithin 0 (Set.Ioi 0)) := by
  rw [Metric.tendstoUniformly_iff]
  intro δ hδ
  have hcont : Continuous (fun ε : ℝ ↦ (L : ℝ) * ε) := by fun_prop
  have h0 : Tendsto (fun ε : ℝ ↦ (L : ℝ) * ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa only [mul_zero] using (hcont.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, h0.eventually (gt_mem_nhds hδ)] with ε (hε : 0 < ε) hLε x
  rw [dist_comm, Real.dist_eq]
  exact (mollify_dist_le_of_lipschitz hf hε x).trans_lt hLε

/-- Pointwise convergence of the smooth mollification `mollify ε f x → f x` as `ε ↓ 0` for any
`L`-Lipschitz function `f : E n → ℝ`. -/
theorem mollify_tendsto_of_lipschitz {n : ℕ} {f : E n → ℝ} {L : ℝ≥0}
    (hf : LipschitzWith L f) (x : E n) :
    Filter.Tendsto (fun ε ↦ mollify ε f x) (nhdsWithin 0 (Set.Ioi 0)) (nhds (f x)) :=
  (mollify_tendstoUniformly_of_lipschitz hf).tendsto_at x

end Papers.arxiv_2602_02285
