module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Kogelbauer, "Non-Hydrodynamic
   Solutions to the linear Density-dependent BGK equation", arXiv:2601.15259v1,
   https://arxiv.org/abs/2601.15259. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_15259.LaplaceVolterra

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Duhamel BGK Mode Solution, PDE Verification, and Density Derivative Bounds

Explicit Duhamel representation of the linear BGK mode solution $\hat{f}_{k_0}(t, v)$,
verification of `IsBGKModeSolution` and physical-space `IsLinearBGKSolution`, and
differentiability with uniform derivative bounds for `bgkDensityMode` on $[0, \infty)$ for
`arXiv:2601.15259v1`.

## Main declarations

* `Papers.arxiv_2601_15259.bgkModeSolution`,
  `Papers.arxiv_2601_15259.velMassDensity_bgkModeSolution`,
  `Papers.arxiv_2601_15259.isBGKModeSolution_bgkModeSolution`,
  `Papers.arxiv_2601_15259.isLinearBGKSolution_planeWaveSynthesis_bgkModeSolution`,
  `Papers.arxiv_2601_15259.planeWaveSynthesis_bgkModeSolution_zero`:
  Duhamel BGK mode solution and verification of the frequency and physical-space BGK equations.
* `Papers.arxiv_2601_15259.differentiableOn_bgkDensityMode`,
  `Papers.arxiv_2601_15259.hasDerivWithinAt_bgkDensityMode`,
  `Papers.arxiv_2601_15259.hasDerivAt_bgkDensityMode_of_pos`,
  `Papers.arxiv_2601_15259.continuousOn_derivWithin_bgkDensityMode`,
  `Papers.arxiv_2601_15259.continuousOn_deriv_bgkDensityMode_Ioi`,
  `Papers.arxiv_2601_15259.norm_deriv_bgkDensityMode_le`:
  differentiability, continuity, and uniform derivative bounds for `bgkDensityMode`.

## Source correspondence

* `main.tex` (`arXiv:2601.15259v1`): Section 4.2
  (`\label{initial2}`, lines 371--410).

## Formalization Notes

* None in this module (frequency-space denominator and asymptotic errata are recorded in
  `LaplaceSolution.lean` and `LaplaceInversion.lean`).
-/

public section

noncomputable section

open Complex Filter InnerProductSpace MeasureTheory Metric Real Set Topology
open scoped Interval

namespace Papers.arxiv_2601_15259

local notation:max "VelSpace " d:max => EuclideanSpace ℝ (Fin d)

/-! ### 1. Duhamel BGK Mode Solution and PDE Verification -/

private def duhamelVecMode (d : ℕ) (A τ : ℝ) (ξ : VelSpace d) (t : ℝ)
    (v : VelSpace d) : ℂ :=
  (standardMaxwellian d v : ℂ) *
    ((A : ℂ) * Complex.exp (-((τ : ℂ)⁻¹ + Complex.I * (⟪ξ, v⟫_ℝ : ℂ)) * (t : ℂ)) +
      (τ : ℂ)⁻¹ * ∫ u in (0 : ℝ)..t,
        Complex.exp (-((τ : ℂ)⁻¹ + Complex.I * (⟪ξ, v⟫_ℝ : ℂ)) * ((t - u : ℝ) : ℂ)) *
          bgkDensityMode A τ ‖ξ‖ u)

private lemma norm_cexp_neg_damping_mul (τ a s : ℝ) :
    ‖Complex.exp (-((τ : ℂ)⁻¹ + Complex.I * (a : ℂ)) * (s : ℂ))‖ = Real.exp (-s / τ) := by
  rw [Complex.norm_exp]; congr 1
  rw [show -((τ : ℂ)⁻¹ + Complex.I * (a : ℂ)) * (s : ℂ) =
    ((-s / τ : ℝ) : ℂ) + (-(a * s : ℝ) : ℂ) * Complex.I by push_cast; ring]
  simp

private lemma duhamelVecMode_zero (d : ℕ) (A τ : ℝ) (ξ : VelSpace d) (v : VelSpace d) :
    duhamelVecMode d A τ ξ 0 v = (A : ℂ) * (standardMaxwellian d v : ℂ) := by
  simp [duhamelVecMode, mul_comm]

private lemma norm_duhamelVecMode_le (d : ℕ) (A : ℝ) {τ : ℝ} (hτ : 0 < τ) (ξ : VelSpace d)
    {t : ℝ} (ht : 0 ≤ t) (v : VelSpace d) :
    ‖duhamelVecMode d A τ ξ t v‖ ≤ |A| * standardMaxwellian d v := by
  have hmax_nn : 0 ≤ standardMaxwellian d v := (globalMaxwellian_pos one_pos one_pos 0 v).le
  rw [duhamelVecMode, norm_mul, Complex.norm_real, Real.norm_of_nonneg hmax_nn]
  have hint_norm : ‖∫ u in (0 : ℝ)..t,
      Complex.exp (-((τ : ℂ)⁻¹ + Complex.I * (⟪ξ, v⟫_ℝ : ℂ)) * ((t - u : ℝ) : ℂ)) *
        bgkDensityMode A τ ‖ξ‖ u‖ ≤ |A| * τ * (1 - Real.exp (-t / τ)) := by
    have hcont_f : ContinuousOn (fun u : ℝ ↦
        Complex.exp (-((τ : ℂ)⁻¹ + Complex.I * (⟪ξ, v⟫_ℝ : ℂ)) * ((t - u : ℝ) : ℂ)) *
          bgkDensityMode A τ ‖ξ‖ u) (uIcc 0 t) := by
      rw [uIcc_of_le ht]
      exact (Continuous.continuousOn (by fun_prop)).mul
        ((continuousOn_bgkDensityMode A hτ ‖ξ‖).mono Icc_subset_Ici_self)
    have hint_f : IntervalIntegrable (fun u : ℝ ↦
        ‖Complex.exp (-((τ : ℂ)⁻¹ + Complex.I * (⟪ξ, v⟫_ℝ : ℂ)) * ((t - u : ℝ) : ℂ)) *
          bgkDensityMode A τ ‖ξ‖ u‖) volume 0 t := hcont_f.norm.intervalIntegrable
    have hdom : IntervalIntegrable (fun u : ℝ ↦ |A| * Real.exp (-(t - u) / τ)) volume 0 t :=
      (continuous_const.mul (Real.continuous_exp.comp (by fun_prop))).intervalIntegrable 0 t
    have hle := (intervalIntegral.norm_integral_le_integral_norm ht).trans
      (intervalIntegral.integral_mono_on ht hint_f hdom fun u hu ↦ by
        rw [norm_mul, norm_cexp_neg_damping_mul, mul_comm |A|]
        exact mul_le_mul_of_nonneg_left (norm_bgkDensityMode_le A hτ ‖ξ‖ hu.1)
          (Real.exp_pos _).le)
    have hderiv : ∀ u ∈ uIcc (0 : ℝ) t,
        HasDerivAt (fun x : ℝ ↦ |A| * τ * Real.exp (-(t - x) / τ))
          (|A| * Real.exp (-(t - u) / τ)) u := fun u _ ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ -(t - x) / τ) τ⁻¹ u := by
        simpa using (((hasDerivAt_id' u).const_sub t).neg.div_const τ).congr_deriv (by ring)
      convert (h1.exp.const_mul (|A| * τ)) using 1; field_simp [hτ.ne']
    have heval := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hdom
    rw [sub_self, neg_zero, zero_div, Real.exp_zero, mul_one, sub_zero] at heval
    have heq : |A| * τ - |A| * τ * Real.exp (-t / τ) = |A| * τ * (1 - Real.exp (-t / τ)) := by
      ring
    exact hle.trans_eq (heval.trans heq)
  have h1 : ‖(A : ℂ) * Complex.exp (-((τ : ℂ)⁻¹ + Complex.I * (⟪ξ, v⟫_ℝ : ℂ)) * (t : ℂ))‖ =
      |A| * Real.exp (-t / τ) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_cexp_neg_damping_mul]
  have h2 : ‖(τ : ℂ)⁻¹ * ∫ u in (0 : ℝ)..t,
      Complex.exp (-((τ : ℂ)⁻¹ + Complex.I * (⟪ξ, v⟫_ℝ : ℂ)) * ((t - u : ℝ) : ℂ)) *
        bgkDensityMode A τ ‖ξ‖ u‖ ≤ |A| * (1 - Real.exp (-t / τ)) := by
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hτ.le]
    calc τ⁻¹ * ‖∫ u in (0 : ℝ)..t, _‖
        ≤ τ⁻¹ * (|A| * τ * (1 - Real.exp (-t / τ))) :=
          mul_le_mul_of_nonneg_left hint_norm (by positivity)
      _ = |A| * (1 - Real.exp (-t / τ)) := by field_simp [hτ.ne']
  have hsum : ‖(A : ℂ) * Complex.exp (-((τ : ℂ)⁻¹ + Complex.I * (⟪ξ, v⟫_ℝ : ℂ)) * (t : ℂ)) +
      (τ : ℂ)⁻¹ * ∫ u in (0 : ℝ)..t,
        Complex.exp (-((τ : ℂ)⁻¹ + Complex.I * (⟪ξ, v⟫_ℝ : ℂ)) * ((t - u : ℝ) : ℂ)) *
          bgkDensityMode A τ ‖ξ‖ u‖ ≤ |A| := by
    calc ‖_ + _‖ ≤ ‖(A : ℂ) * _‖ + ‖(τ : ℂ)⁻¹ * _‖ := norm_add_le _ _
      _ ≤ |A| * Real.exp (-t / τ) + |A| * (1 - Real.exp (-t / τ)) := add_le_add h1.le h2
      _ = |A| := by ring
  calc standardMaxwellian d v * ‖_ + _‖ ≤ standardMaxwellian d v * |A| :=
        mul_le_mul_of_nonneg_left hsum hmax_nn
    _ = |A| * standardMaxwellian d v := mul_comm _ _

private lemma continuous_duhamelVecMode (d : ℕ) (A : ℝ) {τ : ℝ} (hτ : 0 < τ) (ξ : VelSpace d)
    {t : ℝ} (ht : 0 ≤ t) : Continuous (duhamelVecMode d A τ ξ t) := by
  have hcont_int : Continuous (fun v : VelSpace d ↦ ∫ u in (0 : ℝ)..t,
      Complex.exp (-((τ : ℂ)⁻¹ + Complex.I * (⟪ξ, v⟫_ℝ : ℂ)) * ((t - u : ℝ) : ℂ)) *
        bgkDensityMode A τ ‖ξ‖ u) := by
    refine intervalIntegral.continuous_of_dominated_interval
      (bound := fun _ ↦ Real.exp (|t| / τ) * |A|) ?_ ?_ intervalIntegrable_const ?_
    · intro v
      have hu_meas : AEStronglyMeasurable (bgkDensityMode A τ ‖ξ‖) (volume.restrict (Ι 0 t)) :=
        ((continuousOn_bgkDensityMode A hτ ‖ξ‖).mono (by
          rw [uIoc_of_le ht]; exact Ioc_subset_Icc_self.trans Icc_subset_Ici_self))
            |>.aestronglyMeasurable measurableSet_uIoc
      exact (Continuous.aestronglyMeasurable (by fun_prop)).mul hu_meas
    · intro v
      filter_upwards with u hu
      rw [uIoc_of_le ht] at hu
      rw [norm_mul, norm_cexp_neg_damping_mul]
      have hexp : Real.exp (-(t - u) / τ) ≤ Real.exp (|t| / τ) := Real.exp_le_exp.mpr
        (div_le_div_of_nonneg_right (by linarith [hu.1, hu.2, le_abs_self t, abs_nonneg t]) hτ.le)
      exact mul_le_mul hexp (norm_bgkDensityMode_le A hτ ‖ξ‖ hu.1.le) (norm_nonneg _)
        (Real.exp_pos _).le
    · filter_upwards with u; intro _
      exact (Continuous.mul (by fun_prop) continuous_const)
  refine (Complex.continuous_ofReal.comp (contDiff_standardMaxwellian d).continuous).mul ?_
  exact (continuous_const.mul (by fun_prop)).add (continuous_const.mul hcont_int)

private lemma integrable_duhamelVecMode (d : ℕ) (A : ℝ) {τ : ℝ} (hτ : 0 < τ) (ξ : VelSpace d)
    {t : ℝ} (ht : 0 ≤ t) : Integrable (duhamelVecMode d A τ ξ t) :=
  ((integrable_standardMaxwellian d).const_mul |A|).mono'
    (continuous_duhamelVecMode d A hτ ξ ht).aestronglyMeasurable
    (Eventually.of_forall fun v ↦ norm_duhamelVecMode_le d A hτ ξ ht v)

private lemma integral_standardMaxwellian_exp_damping (d : ℕ) (τ : ℝ) (ξ : VelSpace d) (s : ℝ) :
    (∫ v : VelSpace d, (standardMaxwellian d v : ℂ) *
      Complex.exp (-((τ : ℂ)⁻¹ + Complex.I * (⟪ξ, v⟫_ℝ : ℂ)) * (s : ℂ))) =
      (Real.exp (-s / τ - ‖ξ‖ ^ 2 * s ^ 2 / 2) : ℂ) := by
  have heq : (fun v : VelSpace d ↦ (standardMaxwellian d v : ℂ) *
        Complex.exp (-((τ : ℂ)⁻¹ + Complex.I * (⟪ξ, v⟫_ℝ : ℂ)) * (s : ℂ))) =
      fun v ↦ (Real.exp (-s / τ) : ℂ) *
        ((standardMaxwellian d v : ℂ) * Complex.exp (-Complex.I * (⟪s • ξ, v⟫_ℝ : ℂ))) := by
    ext v
    rw [real_inner_smul_left, Complex.ofReal_exp, ← mul_assoc, mul_comm (Complex.exp _),
      mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [heq, integral_const_mul, integral_standardMaxwellian_exp_neg_I_inner, ← Complex.ofReal_pow,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  simp only [Complex.ofReal_exp]
  rw [← Complex.exp_add]; congr 1; push_cast; ring

private lemma velMassDensity_duhamelVecMode (d : ℕ) (A : ℝ) {τ : ℝ} (hτ : 0 < τ) (ξ : VelSpace d)
    {t : ℝ} (ht : 0 ≤ t) :
    velMassDensity (duhamelVecMode d A τ ξ t) = bgkDensityMode A τ ‖ξ‖ t := by
  rw [velMassDensity_def]
  have h1 : Integrable (fun v : VelSpace d ↦ (standardMaxwellian d v : ℂ) *
      ((A : ℂ) * Complex.exp (-((τ : ℂ)⁻¹ + Complex.I * (⟪ξ, v⟫_ℝ : ℂ)) * (t : ℂ)))) := by
    refine ((integrable_standardMaxwellian d).const_mul |A|).mono'
      ((Complex.continuous_ofReal.comp (contDiff_standardMaxwellian d).continuous).mul
        (by fun_prop) |>.aestronglyMeasurable) (Eventually.of_forall fun v ↦ ?_)
    have hmax : 0 ≤ standardMaxwellian d v := (globalMaxwellian_pos one_pos one_pos 0 v).le
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hmax, norm_cexp_neg_damping_mul]
    have hexp : Real.exp (-t / τ) ≤ 1 := Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) hτ.le)
    calc standardMaxwellian d v * (|A| * Real.exp (-t / τ))
        ≤ standardMaxwellian d v * (|A| * 1) := by gcongr
      _ = |A| * standardMaxwellian d v := by ring
  let F : VelSpace d → ℝ → ℂ := fun v u ↦ (standardMaxwellian d v : ℂ) * ((τ : ℂ)⁻¹ *
    (Complex.exp (-((τ : ℂ)⁻¹ + Complex.I * (⟪ξ, v⟫_ℝ : ℂ)) * ((t - u : ℝ) : ℂ)) *
      bgkDensityMode A τ ‖ξ‖ u))
  have h2 : Integrable (fun v : VelSpace d ↦ (standardMaxwellian d v : ℂ) * ((τ : ℂ)⁻¹ *
      ∫ u in (0 : ℝ)..t, Complex.exp (-((τ : ℂ)⁻¹ + Complex.I * (⟪ξ, v⟫_ℝ : ℂ)) *
        ((t - u : ℝ) : ℂ)) * bgkDensityMode A τ ‖ξ‖ u)) := by
    refine ((integrable_duhamelVecMode d A hτ ξ ht).sub h1).congr
      (Eventually.of_forall fun v ↦ ?_)
    dsimp only [Pi.sub_apply, duhamelVecMode]; ring
  have hsplit : (fun v : VelSpace d ↦ duhamelVecMode d A τ ξ t v) =
      fun v ↦ (standardMaxwellian d v : ℂ) * ((A : ℂ) *
        Complex.exp (-((τ : ℂ)⁻¹ + Complex.I * (⟪ξ, v⟫_ℝ : ℂ)) * (t : ℂ))) +
        (standardMaxwellian d v : ℂ) * ((τ : ℂ)⁻¹ * ∫ u in (0 : ℝ)..t,
          Complex.exp (-((τ : ℂ)⁻¹ + Complex.I * (⟪ξ, v⟫_ℝ : ℂ)) * ((t - u : ℝ) : ℂ)) *
            bgkDensityMode A τ ‖ξ‖ u) := funext fun v ↦ by dsimp only [duhamelVecMode]; ring
  rw [hsplit, integral_add h1 h2]
  have hterm1 : (∫ v : VelSpace d, (standardMaxwellian d v : ℂ) * ((A : ℂ) *
        Complex.exp (-((τ : ℂ)⁻¹ + Complex.I * (⟪ξ, v⟫_ℝ : ℂ)) * (t : ℂ)))) =
      (A : ℂ) * (Real.exp (-t / τ - ‖ξ‖ ^ 2 * t ^ 2 / 2) : ℂ) := by
    rw [show (fun v : VelSpace d ↦ (standardMaxwellian d v : ℂ) * ((A : ℂ) *
        Complex.exp (-((τ : ℂ)⁻¹ + Complex.I * (⟪ξ, v⟫_ℝ : ℂ)) * (t : ℂ)))) =
      fun v ↦ (A : ℂ) * ((standardMaxwellian d v : ℂ) *
        Complex.exp (-((τ : ℂ)⁻¹ + Complex.I * (⟪ξ, v⟫_ℝ : ℂ)) * (t : ℂ))) from
      funext fun v ↦ by ring, integral_const_mul, integral_standardMaxwellian_exp_damping]
  have hF_int : Integrable (Function.uncurry F)
      (volume.prod (volume.restrict (Ioc 0 t))) := by
    have hmeas_ρ : AEStronglyMeasurable (bgkDensityMode A τ ‖ξ‖) (volume.restrict (Ioc 0 t)) :=
      ((continuousOn_bgkDensityMode A hτ ‖ξ‖).mono
        (Ioc_subset_Icc_self.trans Icc_subset_Ici_self)).aestronglyMeasurable measurableSet_Ioc
    have hF_eq : Function.uncurry F = fun p : VelSpace d × ℝ ↦
        ((standardMaxwellian d p.1 : ℂ) * (τ : ℂ)⁻¹ *
          Complex.exp (-((τ : ℂ)⁻¹ + Complex.I * (⟪ξ, p.1⟫_ℝ : ℂ)) * ((t - p.2 : ℝ) : ℂ))) *
          bgkDensityMode A τ ‖ξ‖ p.2 :=
      funext fun p ↦ by dsimp only [Function.uncurry, F]; ring
    have hmeas_F : AEStronglyMeasurable (Function.uncurry F)
        (volume.prod (volume.restrict (Ioc 0 t))) := by
      rw [hF_eq]
      refine (Continuous.aestronglyMeasurable ?_).mul hmeas_ρ.comp_snd
      refine (((Complex.continuous_ofReal.comp (contDiff_standardMaxwellian d).continuous).comp
        continuous_fst).mul continuous_const).mul (Complex.continuous_exp.comp ?_)
      exact (continuous_const.add (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_inner.comp (continuous_const.prodMk continuous_fst))))).neg.mul
        (Complex.continuous_ofReal.comp (continuous_const.sub continuous_snd))
    have hdom : Integrable (fun p : VelSpace d × ℝ ↦
        (standardMaxwellian d p.1) * (τ⁻¹ * |A|)) (volume.prod (volume.restrict (Ioc 0 t))) := by
      have : Fact (volume (Ioc (0 : ℝ) t) < ⊤) := ⟨measure_Ioc_lt_top⟩
      exact (integrable_standardMaxwellian d).mul_prod (integrable_const (τ⁻¹ * |A|))
    refine hdom.mono' hmeas_F ?_
    refine (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)).mono
      fun p hp ↦ ?_
    dsimp only [Function.uncurry, F]
    have hmax : 0 ≤ standardMaxwellian d p.1 := (globalMaxwellian_pos one_pos one_pos 0 p.1).le
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hmax, norm_inv,
      Complex.norm_real, Real.norm_of_nonneg hτ.le, norm_cexp_neg_damping_mul]
    have hexp : Real.exp (-(t - p.2) / τ) ≤ 1 := Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sub_nonneg.mpr hp.2)) hτ.le)
    refine mul_le_mul_of_nonneg_left ?_ hmax
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc Real.exp (-(t - p.2) / τ) * ‖bgkDensityMode A τ ‖ξ‖ p.2‖
        ≤ 1 * |A| := mul_le_mul hexp (norm_bgkDensityMode_le A hτ ‖ξ‖ hp.1.le)
          (norm_nonneg _) zero_le_one
      _ = |A| := one_mul _
  have hterm2 : (∫ v : VelSpace d, (standardMaxwellian d v : ℂ) * ((τ : ℂ)⁻¹ * ∫ u in (0 : ℝ)..t,
        Complex.exp (-((τ : ℂ)⁻¹ + Complex.I * (⟪ξ, v⟫_ℝ : ℂ)) * ((t - u : ℝ) : ℂ)) *
          bgkDensityMode A τ ‖ξ‖ u)) =
      ∫ u in (0 : ℝ)..t,
        (volterraDensityKernel τ ‖ξ‖ (t - u) : ℂ) * bgkDensityMode A τ ‖ξ‖ u := by
    have hrew1 : (fun v : VelSpace d ↦ (standardMaxwellian d v : ℂ) *
          ((τ : ℂ)⁻¹ * ∫ u in (0 : ℝ)..t,
            Complex.exp (-((τ : ℂ)⁻¹ + Complex.I * (⟪ξ, v⟫_ℝ : ℂ)) * ((t - u : ℝ) : ℂ)) *
              bgkDensityMode A τ ‖ξ‖ u)) =
        fun v ↦ ∫ u in Ioc 0 t, F v u := by
      ext v
      rw [intervalIntegral.integral_of_le ht, ← integral_const_mul, ← integral_const_mul]
    rw [hrew1, integral_integral_swap hF_int]
    refine (setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_).trans
      (intervalIntegral.integral_of_le ht).symm
    dsimp only [F]
    have hrew : (fun v : VelSpace d ↦ (standardMaxwellian d v : ℂ) * ((τ : ℂ)⁻¹ *
          (Complex.exp (-((τ : ℂ)⁻¹ + Complex.I * (⟪ξ, v⟫_ℝ : ℂ)) * ((t - u : ℝ) : ℂ)) *
            bgkDensityMode A τ ‖ξ‖ u))) =
        fun v ↦ ((τ : ℂ)⁻¹ * bgkDensityMode A τ ‖ξ‖ u) * ((standardMaxwellian d v : ℂ) *
          Complex.exp (-((τ : ℂ)⁻¹ + Complex.I * (⟪ξ, v⟫_ℝ : ℂ)) * ((t - u : ℝ) : ℂ))) :=
      funext fun v ↦ by ring
    rw [hrew, integral_const_mul, integral_standardMaxwellian_exp_damping,
      volterraDensityKernel_apply]
    push_cast; ring
  rw [hterm1, hterm2, ← bgkDensityMode_volterra_eq A hτ ‖ξ‖ ht]

private lemma hasDerivWithinAt_duhamelVecMode (d : ℕ) (A : ℝ) {τ : ℝ} (hτ : 0 < τ)
    (ξ : VelSpace d) {t : ℝ} (ht : 0 ≤ t) (v : VelSpace d) :
    HasDerivWithinAt (fun s : ℝ ↦ duhamelVecMode d A τ ξ s v)
      (-Complex.I * (⟪ξ, v⟫_ℝ : ℂ) * duhamelVecMode d A τ ξ t v -
        (τ : ℂ)⁻¹ * (duhamelVecMode d A τ ξ t v -
          bgkDensityMode A τ ‖ξ‖ t * (standardMaxwellian d v : ℂ))) (Ici 0) t := by
  let ω : ℂ := (τ : ℂ)⁻¹ + Complex.I * (⟪ξ, v⟫_ℝ : ℂ)
  let g : ℝ → ℂ := fun u ↦ Complex.exp (ω * (u : ℂ)) * bgkDensityMode A τ ‖ξ‖ u
  have hcont_g : ContinuousOn g (Ici 0) :=
    (Continuous.continuousOn (by fun_prop)).mul (continuousOn_bgkDensityMode A hτ ‖ξ‖)
  have hint_g : IntervalIntegrable g volume 0 t :=
    (hcont_g.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht
  have hI_deriv : HasDerivWithinAt (fun s : ℝ ↦ ∫ u in (0 : ℝ)..s, g u) (g t) (Ici 0) t := by
    rcases eq_or_lt_of_le ht with rfl | ht0
    · have hsub : Ioo (0 : ℝ) 1 ⊆ Ici 0 := fun s hs ↦ Set.mem_Ici.mpr hs.1.le
      have hmeas_g : StronglyMeasurableAtFilter g (𝓝[>] (0 : ℝ)) :=
        ⟨Ioo 0 1, Ioo_mem_nhdsGT one_pos,
          (hcont_g.mono hsub).aestronglyMeasurable measurableSet_Ioo⟩
      exact intervalIntegral.integral_hasDerivWithinAt_right hint_g hmeas_g
        ((hcont_g 0 (Set.mem_Ici.mpr le_rfl)).mono Ioi_subset_Ici_self)
    · have hsub : Ioo (t / 2) (t + 1) ⊆ Ici 0 := fun s hs ↦
        Set.mem_Ici.mpr (by linarith [hs.1])
      have hmeas_g : StronglyMeasurableAtFilter g (𝓝 t) :=
        ⟨Ioo (t / 2) (t + 1), Ioo_mem_nhds (by linarith) (by linarith),
          (hcont_g.mono hsub).aestronglyMeasurable measurableSet_Ioo⟩
      have hc_at : ContinuousAt g t := (hcont_g t ht).continuousAt (Ici_mem_nhds ht0)
      exact (intervalIntegral.integral_hasDerivAt_right hint_g hmeas_g hc_at).hasDerivWithinAt
  have heq : (fun s : ℝ ↦ duhamelVecMode d A τ ξ s v) =
      fun s : ℝ ↦ (standardMaxwellian d v : ℂ) * Complex.exp (-ω * (s : ℂ)) *
        ((A : ℂ) + (τ : ℂ)⁻¹ * ∫ u in (0 : ℝ)..s, g u) := by
    ext s; dsimp only [duhamelVecMode, ω, g]
    have hmul : (fun u : ℝ ↦ Complex.exp (-ω * ((s - u : ℝ) : ℂ)) * bgkDensityMode A τ ‖ξ‖ u) =
        fun u : ℝ ↦ Complex.exp (-ω * (s : ℂ)) * (Complex.exp (ω * (u : ℂ)) *
          bgkDensityMode A τ ‖ξ‖ u) := funext fun u ↦ by
      rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
    rw [hmul, intervalIntegral.integral_const_mul]; ring
  have hexp_d : HasDerivWithinAt
      (fun s : ℝ ↦ (standardMaxwellian d v : ℂ) * Complex.exp (-ω * (s : ℂ)))
      ((standardMaxwellian d v : ℂ) * (-ω * Complex.exp (-ω * (t : ℂ)))) (Ici 0) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ -ω * (s : ℂ)) (-ω) t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-ω)
    exact ((hlin.cexp.const_mul (standardMaxwellian d v : ℂ)).hasDerivWithinAt).congr_deriv
      (by ring)
  have hfac_d : HasDerivWithinAt (fun s : ℝ ↦ (A : ℂ) + (τ : ℂ)⁻¹ * ∫ u in (0 : ℝ)..s, g u)
      ((τ : ℂ)⁻¹ * g t) (Ici 0) t := (hI_deriv.const_mul (τ : ℂ)⁻¹).const_add (A : ℂ)
  rw [heq]
  refine (hexp_d.mul hfac_d).congr_deriv ?_
  have hcancel : Complex.exp (-ω * (t : ℂ)) * Complex.exp (ω * (t : ℂ)) = 1 := by
    rw [← Complex.exp_add, show -ω * (t : ℂ) + ω * (t : ℂ) = 0 by ring, Complex.exp_zero]
  have hback : (standardMaxwellian d v : ℂ) * Complex.exp (-ω * (t : ℂ)) *
      ((A : ℂ) + (τ : ℂ)⁻¹ * ∫ u in (0 : ℝ)..t, g u) = duhamelVecMode d A τ ξ t v :=
    (congrFun heq t).symm
  calc (standardMaxwellian d v : ℂ) * (-ω * Complex.exp (-ω * (t : ℂ))) *
        ((A : ℂ) + (τ : ℂ)⁻¹ * ∫ u in (0 : ℝ)..t, g u) +
      (standardMaxwellian d v : ℂ) * Complex.exp (-ω * (t : ℂ)) * ((τ : ℂ)⁻¹ * g t)
      = -ω * ((standardMaxwellian d v : ℂ) * Complex.exp (-ω * (t : ℂ)) *
          ((A : ℂ) + (τ : ℂ)⁻¹ * ∫ u in (0 : ℝ)..t, g u)) +
        (τ : ℂ)⁻¹ * (standardMaxwellian d v : ℂ) *
          (Complex.exp (-ω * (t : ℂ)) * Complex.exp (ω * (t : ℂ))) *
          bgkDensityMode A τ ‖ξ‖ t := by dsimp only [g]; ring
    _ = -ω * duhamelVecMode d A τ ξ t v +
          (τ : ℂ)⁻¹ * (bgkDensityMode A τ ‖ξ‖ t * (standardMaxwellian d v : ℂ)) := by
        rw [hback, hcancel, mul_one]; ring
    _ = -Complex.I * (⟪ξ, v⟫_ℝ : ℂ) * duhamelVecMode d A τ ξ t v -
          (τ : ℂ)⁻¹ * (duhamelVecMode d A τ ξ t v -
            bgkDensityMode A τ ‖ξ‖ t * (standardMaxwellian d v : ℂ)) := by
        dsimp only [ω]; ring

/-- Explicit Duhamel BGK mode solution $\hat{f}_{k_0}(t, v)$ on
$[0, \infty) \times \mathbb{R}^d$. -/
def bgkModeSolution (d : ℕ) (A τ : ℝ) (k₀ : Fin d → ℤ) (t : ℝ) (v : VelSpace d) : ℂ :=
  (standardMaxwellian d v : ℂ) *
    ((A : ℂ) * Complex.exp (-((τ : ℂ)⁻¹ + Complex.I * (⟪intModeToEuclid k₀, v⟫_ℝ : ℂ)) *
        (t : ℂ)) +
      (τ : ℂ)⁻¹ * ∫ u in (0 : ℝ)..t,
        Complex.exp (-((τ : ℂ)⁻¹ + Complex.I * (⟪intModeToEuclid k₀, v⟫_ℝ : ℂ)) *
          ((t - u : ℝ) : ℂ)) *
          bgkDensityMode A τ ‖intModeToEuclid k₀‖ u)
theorem bgkModeSolution_def (d : ℕ) (A τ : ℝ) (k₀ : Fin d → ℤ) :
    bgkModeSolution d A τ k₀ = fun (t : ℝ) (v : VelSpace d) ↦ (standardMaxwellian d v : ℂ) *
      ((A : ℂ) * Complex.exp (-((τ : ℂ)⁻¹ + Complex.I * (⟪intModeToEuclid k₀, v⟫_ℝ : ℂ)) *
          (t : ℂ)) +
        (τ : ℂ)⁻¹ * ∫ u in (0 : ℝ)..t,
          Complex.exp (-((τ : ℂ)⁻¹ + Complex.I * (⟪intModeToEuclid k₀, v⟫_ℝ : ℂ)) *
            ((t - u : ℝ) : ℂ)) *
            bgkDensityMode A τ ‖intModeToEuclid k₀‖ u) := (rfl)
theorem bgkModeSolution_apply (d : ℕ) (A τ : ℝ) (k₀ : Fin d → ℤ) (t : ℝ) (v : VelSpace d) :
    bgkModeSolution d A τ k₀ t v = (standardMaxwellian d v : ℂ) *
      ((A : ℂ) * Complex.exp (-((τ : ℂ)⁻¹ + Complex.I * (⟪intModeToEuclid k₀, v⟫_ℝ : ℂ)) *
          (t : ℂ)) +
        (τ : ℂ)⁻¹ * ∫ u in (0 : ℝ)..t,
          Complex.exp (-((τ : ℂ)⁻¹ + Complex.I * (⟪intModeToEuclid k₀, v⟫_ℝ : ℂ)) *
            ((t - u : ℝ) : ℂ)) *
            bgkDensityMode A τ ‖intModeToEuclid k₀‖ u) := (rfl)

@[simp] theorem bgkModeSolution_zero (d : ℕ) (A τ : ℝ) (k₀ : Fin d → ℤ) (v : VelSpace d) :
    bgkModeSolution d A τ k₀ 0 v = (A : ℂ) * (standardMaxwellian d v : ℂ) :=
  duhamelVecMode_zero d A τ (intModeToEuclid k₀) v

theorem norm_bgkModeSolution_le (d : ℕ) (A : ℝ) {τ : ℝ} (hτ : 0 < τ) (k₀ : Fin d → ℤ) {t : ℝ}
    (ht : 0 ≤ t) (v : VelSpace d) :
    ‖bgkModeSolution d A τ k₀ t v‖ ≤ |A| * standardMaxwellian d v :=
  norm_duhamelVecMode_le d A hτ (intModeToEuclid k₀) ht v

theorem integrable_bgkModeSolution (d : ℕ) (A : ℝ) {τ : ℝ} (hτ : 0 < τ) (k₀ : Fin d → ℤ) {t : ℝ}
    (ht : 0 ≤ t) : Integrable (bgkModeSolution d A τ k₀ t) :=
  integrable_duhamelVecMode d A hτ (intModeToEuclid k₀) ht

theorem velMassDensity_bgkModeSolution (d : ℕ) (A : ℝ) {τ : ℝ} (hτ : 0 < τ) (k₀ : Fin d → ℤ)
    {t : ℝ} (ht : 0 ≤ t) :
    velMassDensity (bgkModeSolution d A τ k₀ t) = bgkDensityMode A τ ‖intModeToEuclid k₀‖ t :=
  velMassDensity_duhamelVecMode d A hτ (intModeToEuclid k₀) ht

/-- The Duhamel mode `bgkModeSolution d A τ k₀` is a genuine `IsBGKModeSolution` on
$[0, \infty) \times \mathbb{R}^d$ for every $\tau > 0$. -/
theorem isBGKModeSolution_bgkModeSolution (d : ℕ) (A : ℝ) {τ : ℝ} (hτ : 0 < τ)
    (k₀ : Fin d → ℤ) : IsBGKModeSolution τ k₀ (bgkModeSolution d A τ k₀) := by
  rw [isBGKModeSolution_iff]
  refine ⟨hτ, fun t ht ↦ integrable_bgkModeSolution d A hτ k₀ ht, fun t ht v ↦ ?_⟩
  rw [velMassDensity_bgkModeSolution d A hτ k₀ ht]
  exact hasDerivWithinAt_duhamelVecMode d A hτ (intModeToEuclid k₀) ht v

/-- Physical-space plane-wave synthesis of `bgkModeSolution` is a genuine `IsLinearBGKSolution` on
$[0, \infty) \times \mathbb{T}^d \times \mathbb{R}^d$. -/
theorem isLinearBGKSolution_planeWaveSynthesis_bgkModeSolution (d : ℕ) (A : ℝ) {τ : ℝ}
    (hτ : 0 < τ) (k₀ : Fin d → ℤ) :
    IsLinearBGKSolution τ (planeWaveSynthesis k₀ (bgkModeSolution d A τ k₀)) :=
  (isBGKModeSolution_bgkModeSolution d A hτ k₀).isLinearBGKSolution_planeWaveSynthesis

/-- At $t = 0$, the synthesized plane wave recovers `planeWaveInitial A k₀`. -/
theorem planeWaveSynthesis_bgkModeSolution_zero (d : ℕ) (A τ : ℝ) (k₀ : Fin d → ℤ) :
    planeWaveSynthesis k₀ (bgkModeSolution d A τ k₀) 0 = planeWaveInitial A k₀ :=
  planeWaveSynthesis_zero_eq_planeWaveInitial A k₀ (bgkModeSolution_zero d A τ k₀)

/-! ### 2. Differentiability, Continuity, and Uniform Derivative Bounds of `bgkDensityMode` -/

private lemma integrable_norm_mul_standardMaxwellian (d : ℕ) :
    Integrable (fun v : VelSpace d ↦ ‖v‖ * standardMaxwellian d v) := by
  have hc := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add_of_euclideanSpace
    (show 0 < (1 / 4 : ℂ).re by norm_num) 0 (0 : VelSpace d)
  have h14 : Integrable (fun v : VelSpace d ↦ Real.exp (-(1 / 4 : ℝ) * ‖v‖ ^ 2)) := by
    refine (Complex.reCLM.integrable_comp hc).congr (Eventually.of_forall fun v ↦ ?_)
    dsimp only [Function.comp_apply, Complex.reCLM_apply]
    rw [show -(1 / 4 : ℂ) * (‖v‖ : ℂ) ^ 2 + 0 * (⟪(0 : VelSpace d), v⟫_ℝ : ℂ) =
      ((-(1 / 4 : ℝ) * ‖v‖ ^ 2 : ℝ) : ℂ) by push_cast; ring, Complex.exp_ofReal_re]
  refine (h14.const_mul ((2 * Real.pi) ^ (-(d : ℝ) / 2))).mono'
    ((continuous_norm.mul (contDiff_standardMaxwellian d).continuous).aestronglyMeasurable)
    (Eventually.of_forall fun v ↦ ?_)
  have hle : ‖v‖ ≤ Real.exp (‖v‖ ^ 2 / 4) := by
    have hsq : ‖v‖ ≤ 1 + ‖v‖ ^ 2 / 4 := by nlinarith [sq_nonneg (‖v‖ - 2)]
    exact hsq.trans (by linarith [Real.add_one_le_exp (‖v‖ ^ 2 / 4)])
  have hmax : 0 ≤ standardMaxwellian d v := (globalMaxwellian_pos one_pos one_pos 0 v).le
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) hmax), standardMaxwellian_apply,
    globalMaxwellian_apply]
  simp only [one_mul, mul_one, sub_zero]
  calc ‖v‖ * ((2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖v‖ ^ 2 / 2))
      = (2 * Real.pi) ^ (-(d : ℝ) / 2) * (‖v‖ * Real.exp (-‖v‖ ^ 2 / 2)) := by ring
    _ ≤ (2 * Real.pi) ^ (-(d : ℝ) / 2) *
          (Real.exp (‖v‖ ^ 2 / 4) * Real.exp (-‖v‖ ^ 2 / 2)) := by gcongr
    _ = (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-(1 / 4 : ℝ) * ‖v‖ ^ 2) := by
        rw [← Real.exp_add]; congr 2; ring

private def vecModeDerivIntegrand (d : ℕ) (A τ : ℝ) (ξ : VelSpace d) (s : ℝ)
    (v : VelSpace d) : ℂ :=
  -Complex.I * (⟪ξ, v⟫_ℝ : ℂ) * duhamelVecMode d A τ ξ s v -
    (τ : ℂ)⁻¹ * (duhamelVecMode d A τ ξ s v -
      bgkDensityMode A τ ‖ξ‖ s * (standardMaxwellian d v : ℂ))

private lemma norm_vecModeDerivIntegrand_le (d : ℕ) (A : ℝ) {τ : ℝ} (hτ : 0 < τ)
    (ξ : VelSpace d) {s : ℝ} (hs : 0 ≤ s) (v : VelSpace d) :
    ‖vecModeDerivIntegrand d A τ ξ s v‖ ≤ (‖ξ‖ * ‖v‖ + 2 * τ⁻¹) * |A| * standardMaxwellian d v := by
  have h1 := norm_duhamelVecMode_le d A hτ ξ hs v
  have h2 := norm_bgkDensityMode_le A hτ ‖ξ‖ hs
  have hcs : |⟪ξ, v⟫_ℝ| ≤ ‖ξ‖ * ‖v‖ := abs_real_inner_le_norm ξ v
  have hmax : 0 ≤ standardMaxwellian d v := (globalMaxwellian_pos one_pos one_pos 0 v).le
  dsimp only [vecModeDerivIntegrand]
  have ha : ‖-Complex.I * (⟪ξ, v⟫_ℝ : ℂ) * duhamelVecMode d A τ ξ s v‖ ≤
      (‖ξ‖ * ‖v‖) * |A| * standardMaxwellian d v := by
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs]
    calc |⟪ξ, v⟫_ℝ| * ‖duhamelVecMode d A τ ξ s v‖
        ≤ (‖ξ‖ * ‖v‖) * (|A| * standardMaxwellian d v) :=
          mul_le_mul hcs h1 (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hb : ‖(τ : ℂ)⁻¹ * (duhamelVecMode d A τ ξ s v -
        bgkDensityMode A τ ‖ξ‖ s * (standardMaxwellian d v : ℂ))‖ ≤
      (2 * τ⁻¹) * |A| * standardMaxwellian d v := by
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hτ.le]
    have hsub : ‖duhamelVecMode d A τ ξ s v -
        bgkDensityMode A τ ‖ξ‖ s * (standardMaxwellian d v : ℂ)‖ ≤
        2 * (|A| * standardMaxwellian d v) := by
      calc ‖_ - _‖ ≤ ‖duhamelVecMode d A τ ξ s v‖ +
            ‖bgkDensityMode A τ ‖ξ‖ s * (standardMaxwellian d v : ℂ)‖ := norm_sub_le _ _
        _ ≤ |A| * standardMaxwellian d v + |A| * standardMaxwellian d v := by
            gcongr; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hmax]
            exact mul_le_mul_of_nonneg_right h2 hmax
        _ = 2 * (|A| * standardMaxwellian d v) := by ring
    calc τ⁻¹ * ‖_‖ ≤ τ⁻¹ * (2 * (|A| * standardMaxwellian d v)) :=
          mul_le_mul_of_nonneg_left hsub (by positivity)
      _ = _ := by ring
  calc ‖_ - _‖ ≤ ‖-Complex.I * (⟪ξ, v⟫_ℝ : ℂ) * duhamelVecMode d A τ ξ s v‖ +
        ‖(τ : ℂ)⁻¹ * (duhamelVecMode d A τ ξ s v -
          bgkDensityMode A τ ‖ξ‖ s * (standardMaxwellian d v : ℂ))‖ := norm_sub_le _ _
    _ ≤ (‖ξ‖ * ‖v‖) * |A| * standardMaxwellian d v + (2 * τ⁻¹) * |A| * standardMaxwellian d v :=
        add_le_add ha hb
    _ = _ := by ring

private lemma hasDerivAt_bgkDensityMode_of_vec (d : ℕ) (A : ℝ) {τ : ℝ} (hτ : 0 < τ)
    (ξ : VelSpace d) :
    (∀ {t : ℝ}, 0 < t → HasDerivAt (bgkDensityMode A τ ‖ξ‖)
      (∫ v : VelSpace d, vecModeDerivIntegrand d A τ ξ t v) t) ∧
    ContinuousOn (fun t : ℝ ↦ ∫ v : VelSpace d, vecModeDerivIntegrand d A τ ξ t v) (Ici 0) := by
  let bound : VelSpace d → ℝ := fun v ↦ (‖ξ‖ * ‖v‖ + 2 * τ⁻¹) * |A| * standardMaxwellian d v
  have hbound_int : Integrable bound := by
    have hrew : bound = fun v : VelSpace d ↦
        (‖ξ‖ * |A|) * (‖v‖ * standardMaxwellian d v) +
          (2 * τ⁻¹ * |A|) * standardMaxwellian d v := by
      ext v; dsimp only [bound]; ring
    rw [hrew]
    exact ((integrable_norm_mul_standardMaxwellian d).const_mul _).add
      ((integrable_standardMaxwellian d).const_mul _)
  have hmeas : ∀ s : ℝ, 0 ≤ s → AEStronglyMeasurable (vecModeDerivIntegrand d A τ ξ s) := by
    intro s hs
    have hcont_d := continuous_duhamelVecMode d A hτ ξ hs
    exact ((continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_inner.comp (continuous_const.prodMk continuous_id)))).mul hcont_d).sub
      (continuous_const.mul (hcont_d.sub (continuous_const.mul
        (Complex.continuous_ofReal.comp
          (contDiff_standardMaxwellian d).continuous)))) |>.aestronglyMeasurable
  have hdiff : ∀ {t : ℝ}, 0 < t → HasDerivAt (bgkDensityMode A τ ‖ξ‖)
      (∫ v : VelSpace d, vecModeDerivIntegrand d A τ ξ t v) t := fun {t} ht ↦ by
    have hball : ball t (t / 2) ∈ 𝓝 t := ball_mem_nhds t (half_pos ht)
    have hball_pos : ∀ s ∈ ball t (t / 2), 0 < s := fun s hs ↦ by
      have := abs_lt.mp (Real.dist_eq s t ▸ mem_ball.mp hs); linarith
    have hderiv_ball := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun s v ↦ duhamelVecMode d A τ ξ s v)
      (F' := fun s v ↦ vecModeDerivIntegrand d A τ ξ s v)
      hball (eventually_of_mem hball fun s hs ↦
        (continuous_duhamelVecMode d A hτ ξ (hball_pos s hs).le).aestronglyMeasurable)
      (integrable_duhamelVecMode d A hτ ξ ht.le) (hmeas t ht.le)
      (Eventually.of_forall fun v s hs ↦
        norm_vecModeDerivIntegrand_le d A hτ ξ (hball_pos s hs).le v)
      hbound_int
      (Eventually.of_forall fun v s hs ↦
        (hasDerivWithinAt_duhamelVecMode d A hτ ξ (hball_pos s hs).le v).hasDerivAt
          (Ici_mem_nhds (hball_pos s hs)))
    have heq : (fun s : ℝ ↦ ∫ v : VelSpace d, duhamelVecMode d A τ ξ s v) =ᶠ[𝓝 t]
        bgkDensityMode A τ ‖ξ‖ :=
      eventually_of_mem hball fun s hs ↦ by
        dsimp only; rw [← velMassDensity_def]
        exact velMassDensity_duhamelVecMode d A hτ ξ (hball_pos s hs).le
    exact hderiv_ball.2.congr_of_eventuallyEq heq.symm
  refine ⟨hdiff, ?_⟩
  refine continuousOn_of_dominated hmeas (fun s hs ↦ Eventually.of_forall
    (norm_vecModeDerivIntegrand_le d A hτ ξ hs)) hbound_int ?_
  filter_upwards with v
  intro t ht
  have hcont_d' : ContinuousWithinAt (fun s : ℝ ↦ duhamelVecMode d A τ ξ s v) (Ici 0) t :=
    (hasDerivWithinAt_duhamelVecMode d A hτ ξ ht v).continuousWithinAt
  exact ((continuousWithinAt_const.mul hcont_d').sub (continuousWithinAt_const.mul
    (hcont_d'.sub ((continuousOn_bgkDensityMode A hτ ‖ξ‖ t ht).mul continuousWithinAt_const))))

private lemma integral_velSpace_one_norm_mul_standardMaxwellian :
    (∫ v : VelSpace 1, ‖v‖ * standardMaxwellian 1 v) = Real.sqrt (2 / Real.pi) := by
  let e₀ : VelSpace 1 := (WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ ↦ 1)
  have he₀_norm : ‖e₀‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [e₀]
  have he₀_ne : e₀ ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hinner : ∀ v : VelSpace 1, ‖v‖ = |⟪e₀, v⟫_ℝ| := fun v ↦ by
    rw [EuclideanSpace.norm_eq, PiLp.inner_apply]; simp [e₀, Real.sqrt_sq_eq_abs]
  have hpos_c : IntegrableOn (fun w : ℝ ↦ (w : ℂ) ^ 1 *
      Complex.exp (Complex.I * 0 * (w : ℂ) - (w : ℂ) ^ 2 / 2)) (Ioi 0) :=
    integrableOn_Ioi_pow_mul_cexp_I_mul_sub_half_sq 1 0
  have hpos : IntegrableOn (fun w : ℝ ↦ w * Real.exp (-(w ^ 2 / 2))) (Ioi 0) := by
    refine (Complex.reCLM.integrable_comp hpos_c).congr (Eventually.of_forall fun w ↦ ?_)
    simp only [Complex.reCLM_apply, pow_one, mul_zero, zero_mul, zero_sub]
    rw [show -((w : ℂ) ^ 2 / 2) = ((-(w ^ 2 / 2) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hpos_val : (∫ w in Ioi (0 : ℝ), w * Real.exp (-(w ^ 2 / 2))) = 1 := by
    have hderiv : ∀ w ∈ Ici (0 : ℝ),
        HasDerivAt (fun x : ℝ ↦ -Real.exp (-(x ^ 2 / 2))) (w * Real.exp (-(w ^ 2 / 2))) w :=
      fun w _ ↦ by
        have h1 : HasDerivAt (fun x : ℝ ↦ -(x ^ 2 / 2)) (-w) w := by
          simpa using ((hasDerivAt_pow 2 w).div_const 2).fun_neg.congr_deriv (by ring)
        exact h1.exp.fun_neg.congr_deriv (by ring)
    have htend : Tendsto (fun x : ℝ ↦ -Real.exp (-(x ^ 2 / 2))) atTop (𝓝 0) := by
      have h0 := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const zero_lt_two))).neg
      simpa using h0
    have hval := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hpos htend
    simpa using hval
  let φ : ℝ → ℝ := Set.indicator (Ioi 0) (fun w : ℝ ↦ w * Real.exp (-(w ^ 2 / 2)))
  have hφ_int : Integrable φ := hpos.integrable_indicator measurableSet_Ioi
  have hφ_val : (∫ w : ℝ, φ w) = 1 := by rw [integral_indicator measurableSet_Ioi, hpos_val]
  have hae : (fun w : ℝ ↦ |w| * Real.exp (-(w ^ 2 / 2))) =ᵐ[volume] fun w ↦ φ w + φ (-w) := by
    refine (MeasureTheory.ae_iff.mpr (by simp : volume {w : ℝ | ¬w ≠ 0} = 0)).mono
      fun w hw ↦ ?_
    rcases lt_or_gt_of_ne hw with hw | hw
    · have h1 : w ∉ Ioi (0 : ℝ) := not_lt.mpr hw.le
      have h2 : -w ∈ Ioi (0 : ℝ) := neg_pos.mpr hw
      simp [φ, Set.indicator_of_notMem h1, Set.indicator_of_mem h2, abs_of_neg hw]
    · have h1 : w ∈ Ioi (0 : ℝ) := hw
      have h2 : -w ∉ Ioi (0 : ℝ) := not_lt.mpr (neg_nonpos.mpr hw.le)
      simp [φ, Set.indicator_of_mem h1, Set.indicator_of_notMem h2, abs_of_pos hw]
  have hreal_int : Integrable (fun w : ℝ ↦ |w| * Real.exp (-(w ^ 2 / 2))) :=
    (hφ_int.add hφ_int.comp_neg).congr hae.symm
  have hreal_val : (∫ w : ℝ, |w| * Real.exp (-(w ^ 2 / 2))) = 2 := by
    rw [integral_congr_ae hae, integral_add hφ_int hφ_int.comp_neg, integral_neg_eq_self, hφ_val]
    ring
  have hg_int : Integrable
      (fun w : ℝ ↦ (Real.exp (-(w ^ 2 / 2)) : ℂ) * ((|‖e₀‖ * w| : ℝ) : ℂ)) := by
    refine (Complex.ofRealCLM.integrable_comp hreal_int).congr (Eventually.of_forall fun w ↦ ?_)
    simp [he₀_norm, mul_comm, Complex.ofRealCLM_apply]
  have hslice :=
    integral_standardMaxwellian_comp_inner (g := fun x : ℝ ↦ ((|x| : ℝ) : ℂ)) he₀_ne hg_int
  have hlhs : (∫ v : VelSpace 1, (standardMaxwellian 1 v : ℂ) * ((|⟪e₀, v⟫_ℝ| : ℝ) : ℂ)) =
      ((∫ v : VelSpace 1, ‖v‖ * standardMaxwellian 1 v : ℝ) : ℂ) := by
    have hcomm :=
      Complex.ofRealCLM.integral_comp_comm (integrable_norm_mul_standardMaxwellian 1)
    simp only [Complex.ofRealCLM_apply] at hcomm
    rw [← hcomm]
    congr 1; ext v; simp [hinner v, mul_comm]
  have hrhs : (∫ w : ℝ, (Real.exp (-(w ^ 2 / 2)) : ℂ) * ((|‖e₀‖ * w| : ℝ) : ℂ)) = (2 : ℂ) := by
    have hcomm := Complex.ofRealCLM.integral_comp_comm hreal_int
    simp only [Complex.ofRealCLM_apply] at hcomm
    calc (∫ w : ℝ, (Real.exp (-(w ^ 2 / 2)) : ℂ) * ((|‖e₀‖ * w| : ℝ) : ℂ))
        = ∫ w : ℝ, ((|w| * Real.exp (-(w ^ 2 / 2)) : ℝ) : ℂ) := by
          congr 1; ext w; simp [he₀_norm, mul_comm]
      _ = ((∫ w : ℝ, |w| * Real.exp (-(w ^ 2 / 2)) : ℝ) : ℂ) := hcomm
      _ = (2 : ℂ) := by rw [hreal_val]; norm_num
  rw [hlhs, hrhs] at hslice
  have hre := congrArg Complex.re hslice
  have hpi : (Real.sqrt (2 * Real.pi))⁻¹ * 2 = Real.sqrt (2 / Real.pi) := by
    have hs := Real.sqrt_mul' (2 / Real.pi) (by positivity : 0 ≤ (2 * Real.pi))
    rw [show (2 / Real.pi) * (2 * Real.pi) = 2 ^ 2 by field_simp [Real.pi_pos.ne'],
      Real.sqrt_sq zero_le_two] at hs
    field_simp [(Real.sqrt_pos.mpr Real.two_pi_pos).ne'] at hs ⊢; exact hs
  have hre' : (∫ v : VelSpace 1, ‖v‖ * standardMaxwellian 1 v) =
      (Real.sqrt (2 * Real.pi))⁻¹ * 2 := by
    simpa [← Complex.ofReal_inv, Complex.ofReal_re] using hre
  exact hre'.trans hpi

private lemma bgkDensityMode_deriv_bundle (A : ℝ) {τ : ℝ} (hτ : 0 < τ) (r : ℝ) :
    ∃ D : ℝ → ℂ, (∀ {t : ℝ}, 0 < t → HasDerivAt (bgkDensityMode A τ r) (D t) t) ∧
      (∀ {t : ℝ}, 0 ≤ t → HasDerivWithinAt (bgkDensityMode A τ r) (D t) (Ici 0) t) ∧
      ContinuousOn D (Ici 0) ∧
      ∀ {t : ℝ}, 0 ≤ t → ‖D t‖ ≤ (|r| * Real.sqrt (2 / Real.pi) + 2 * τ⁻¹) * |A| := by
  let e₀ : VelSpace 1 := (WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ ↦ 1)
  have he₀_norm : ‖e₀‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [e₀]
  let ξ : VelSpace 1 := r • e₀
  have hξ_norm : ‖ξ‖ = |r| := by rw [norm_smul, Real.norm_eq_abs, he₀_norm, mul_one]
  have hρ_eq : bgkDensityMode A τ ‖ξ‖ = bgkDensityMode A τ r := by
    ext t; rw [hξ_norm]
    rcases le_or_gt 0 r with hr | hr
    · rw [abs_of_nonneg hr]
    · rw [abs_of_neg hr, bgkDensityMode_neg_r]
  obtain ⟨hdiff_pos, hcont_D⟩ := hasDerivAt_bgkDensityMode_of_vec 1 A hτ ξ
  let D : ℝ → ℂ := fun t ↦ ∫ v : VelSpace 1, vecModeDerivIntegrand 1 A τ ξ t v
  rw [hρ_eq] at hdiff_pos
  have hbound : ∀ {t : ℝ}, 0 ≤ t → ‖D t‖ ≤ (|r| * Real.sqrt (2 / Real.pi) + 2 * τ⁻¹) * |A| :=
    fun {t} ht ↦ by
      have hint_dom : Integrable (fun v : VelSpace 1 ↦
          (|r| * ‖v‖ + 2 * τ⁻¹) * |A| * standardMaxwellian 1 v) := by
        rw [show (fun v : VelSpace 1 ↦ (|r| * ‖v‖ + 2 * τ⁻¹) * |A| * standardMaxwellian 1 v) =
          fun v ↦ (|r| * |A|) * (‖v‖ * standardMaxwellian 1 v) +
            (2 * τ⁻¹ * |A|) * standardMaxwellian 1 v by
          ext v; ring]
        exact ((integrable_norm_mul_standardMaxwellian 1).const_mul _).add
          ((integrable_standardMaxwellian 1).const_mul _)
      have hint_D : Integrable (fun v : VelSpace 1 ↦ vecModeDerivIntegrand 1 A τ ξ t v) := by
        refine hint_dom.mono' ?_ (Eventually.of_forall fun v ↦ ?_)
        · have hc := continuous_duhamelVecMode 1 A hτ ξ ht
          exact ((continuous_const.mul (Complex.continuous_ofReal.comp
            (continuous_inner.comp (continuous_const.prodMk continuous_id)))).mul hc).sub
            (continuous_const.mul (hc.sub (continuous_const.mul
              (Complex.continuous_ofReal.comp (contDiff_standardMaxwellian 1).continuous))))
                |>.aestronglyMeasurable
        · rw [← hξ_norm]; exact norm_vecModeDerivIntegrand_le 1 A hτ ξ ht v
      have hle := (norm_integral_le_integral_norm _).trans (integral_mono hint_D.norm hint_dom
        fun v ↦ by simpa [hξ_norm] using norm_vecModeDerivIntegrand_le 1 A hτ ξ ht v)
      have heval : (∫ v : VelSpace 1, (|r| * ‖v‖ + 2 * τ⁻¹) * |A| * standardMaxwellian 1 v) =
          (|r| * Real.sqrt (2 / Real.pi) + 2 * τ⁻¹) * |A| := by
        rw [show (fun v : VelSpace 1 ↦ (|r| * ‖v‖ + 2 * τ⁻¹) * |A| * standardMaxwellian 1 v) =
          fun v ↦ (|r| * |A|) * (‖v‖ * standardMaxwellian 1 v) +
            (2 * τ⁻¹ * |A|) * standardMaxwellian 1 v by
          ext v; ring, integral_add ((integrable_norm_mul_standardMaxwellian 1).const_mul _)
          ((integrable_standardMaxwellian 1).const_mul _), integral_const_mul, integral_const_mul,
          integral_velSpace_one_norm_mul_standardMaxwellian, integral_standardMaxwellian]
        ring
      exact hle.trans_eq heval
  have hint_eq : ∀ s : ℝ, 0 ≤ s →
      bgkDensityMode A τ r s = (A : ℂ) + ∫ u in (0 : ℝ)..s, D u := fun s hs ↦ by
    rcases eq_or_lt_of_le hs with rfl | hs0
    · simp
    · let B₀ : ℝ := (|r| * Real.sqrt (2 / Real.pi) + 2 * τ⁻¹) * |A|
      have hInt : IntervalIntegrable D volume 0 s :=
        (hcont_D.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hs
      have h1 : ∀ ε ∈ Ioo (0 : ℝ) s,
          (∫ u in (0 : ℝ)..s, D u) - (∫ u in (0 : ℝ)..ε, D u) =
            bgkDensityMode A τ r s - bgkDensityMode A τ r ε := fun ε hε ↦ by
        have hIntεs : IntervalIntegrable D volume ε s := hInt.mono_set
          (uIcc_subset_uIcc (mem_uIcc_of_le hε.1.le hε.2.le) right_mem_uIcc)
        have hInt0ε : IntervalIntegrable D volume 0 ε := hInt.mono_set
          (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc_of_le hε.1.le hε.2.le))
        rw [← intervalIntegral.integral_add_adjacent_intervals hInt0ε hIntεs, add_sub_cancel_left]
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u hu ↦ ?_) hIntεs
        rw [uIcc_of_le hε.2.le] at hu
        exact hdiff_pos (lt_of_lt_of_le hε.1 hu.1)
      have hlim_l : Tendsto (fun ε : ℝ ↦ (∫ u in (0 : ℝ)..s, D u) - ∫ u in (0 : ℝ)..ε, D u)
          (𝓝[>] 0) (𝓝 (∫ u in (0 : ℝ)..s, D u)) := by
        have h0 : Tendsto (fun ε : ℝ ↦ ∫ u in (0 : ℝ)..ε, D u) (𝓝[>] 0) (𝓝 0) := by
          refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
          have hbd : ∀ᶠ ε : ℝ in 𝓝[>] 0, ‖∫ u in (0 : ℝ)..ε, D u‖ ≤ B₀ * ε := by
            filter_upwards [eventually_mem_nhdsWithin] with ε (hε : 0 < ε)
            have hle := intervalIntegral.norm_integral_le_of_norm_le (μ := volume)
              (a := (0 : ℝ)) (b := ε) hε.le (Eventually.of_forall fun u hu ↦ hbound hu.1.le)
              intervalIntegrable_const
            rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle
            exact hle.trans_eq (by dsimp only [B₀]; ring)
          exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa using
            ((continuous_id.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds).const_mul B₀)
            (Eventually.of_forall fun _ ↦ norm_nonneg _) hbd
        simpa using tendsto_const_nhds.sub h0
      have hlim_r : Tendsto (fun ε : ℝ ↦ bgkDensityMode A τ r s - bgkDensityMode A τ r ε)
          (𝓝[>] 0) (𝓝 (bgkDensityMode A τ r s - (A : ℂ))) := by
        have hρ0 := (continuousOn_bgkDensityMode A hτ r 0 (Set.mem_Ici.mpr le_rfl)).mono_left
          (nhdsWithin_mono _ Ioi_subset_Ici_self)
        simpa [bgkDensityMode_zero] using tendsto_const_nhds.sub hρ0
      have hsub := tendsto_nhds_unique (hlim_l.congr' (eventually_of_mem
        (Ioo_mem_nhdsGT hs0) h1)) hlim_r
      exact eq_add_of_sub_eq' hsub.symm
  have hdiff_within : ∀ {t : ℝ}, 0 ≤ t →
      HasDerivWithinAt (bgkDensityMode A τ r) (D t) (Ici 0) t := fun {t} ht ↦ by
    rcases eq_or_lt_of_le ht with rfl | ht0
    · have hsub : Ioo (0 : ℝ) 1 ⊆ Ici 0 := fun s hs ↦ Set.mem_Ici.mpr hs.1.le
      have hmeas_D : StronglyMeasurableAtFilter D (𝓝[>] 0) :=
        ⟨Ioo 0 1, Ioo_mem_nhdsGT one_pos,
          (hcont_D.mono hsub).aestronglyMeasurable measurableSet_Ioo⟩
      have hI : HasDerivWithinAt (fun s : ℝ ↦ ∫ u in (0 : ℝ)..s, D u) (D 0) (Ici 0) 0 :=
        intervalIntegral.integral_hasDerivWithinAt_right IntervalIntegrable.refl
          hmeas_D ((hcont_D 0 (Set.mem_Ici.mpr le_rfl)).mono Ioi_subset_Ici_self)
      exact (hI.const_add (A : ℂ)).congr (fun s hs ↦ hint_eq s hs) (by simp)
    · exact (hdiff_pos ht0).hasDerivWithinAt
  exact ⟨D, hdiff_pos, hdiff_within, hcont_D, hbound⟩

/-- Differentiability of `bgkDensityMode A τ r` on $[0, \infty)$ for $\tau > 0$. -/
theorem differentiableOn_bgkDensityMode (A : ℝ) {τ : ℝ} (hτ : 0 < τ) (r : ℝ) :
    DifferentiableOn ℝ (bgkDensityMode A τ r) (Ici 0) :=
  let ⟨_, _, hw, _, _⟩ := bgkDensityMode_deriv_bundle A hτ r
  fun _ ht ↦ (hw ht).differentiableWithinAt

/-- Forward-in-time `HasDerivWithinAt` of `bgkDensityMode A τ r` on $[0, \infty)$ for
$\tau > 0$. -/
theorem hasDerivWithinAt_bgkDensityMode (A : ℝ) {τ : ℝ} (hτ : 0 < τ) (r : ℝ) {t : ℝ}
    (ht : 0 ≤ t) :
    HasDerivWithinAt (bgkDensityMode A τ r)
      (derivWithin (bgkDensityMode A τ r) (Ici 0) t) (Ici 0) t := by
  obtain ⟨_, _, hw, _, _⟩ := bgkDensityMode_deriv_bundle A hτ r
  have h := hw ht
  rwa [h.derivWithin (uniqueDiffOn_Ici 0 t ht)]

/-- Two-sided `HasDerivAt` of `bgkDensityMode A τ r` at every $t > 0$ for $\tau > 0$. -/
theorem hasDerivAt_bgkDensityMode_of_pos (A : ℝ) {τ : ℝ} (hτ : 0 < τ) (r : ℝ) {t : ℝ}
    (ht : 0 < t) :
    HasDerivAt (bgkDensityMode A τ r) (deriv (bgkDensityMode A τ r) t) t := by
  obtain ⟨_, hd, _, _, _⟩ := bgkDensityMode_deriv_bundle A hτ r
  have h := hd ht
  rwa [h.deriv]

/-- Continuity of `derivWithin (bgkDensityMode A τ r) (Ici 0)` on $[0, \infty)$ for $\tau > 0$. -/
theorem continuousOn_derivWithin_bgkDensityMode (A : ℝ) {τ : ℝ} (hτ : 0 < τ) (r : ℝ) :
    ContinuousOn (derivWithin (bgkDensityMode A τ r) (Ici 0)) (Ici 0) := by
  obtain ⟨_, _, hw, hc, _⟩ := bgkDensityMode_deriv_bundle A hτ r
  exact hc.congr fun t ht ↦ (hw ht).derivWithin (uniqueDiffOn_Ici 0 t ht)

/-- Continuity of `deriv (bgkDensityMode A τ r)` on $(0, \infty)$ for $\tau > 0$. -/
theorem continuousOn_deriv_bgkDensityMode_Ioi (A : ℝ) {τ : ℝ} (hτ : 0 < τ) (r : ℝ) :
    ContinuousOn (deriv (bgkDensityMode A τ r)) (Ioi 0) := by
  obtain ⟨_, hd, _, hc, _⟩ := bgkDensityMode_deriv_bundle A hτ r
  exact (hc.mono Ioi_subset_Ici_self).congr fun _ ht ↦ (hd ht).deriv

/-- Uniform derivative bound for `derivWithin (bgkDensityMode A τ r) (Ici 0)` on $t \ge 0$. -/
theorem norm_derivWithin_bgkDensityMode_le (A : ℝ) {τ : ℝ} (hτ : 0 < τ) (r : ℝ) {t : ℝ}
    (ht : 0 ≤ t) :
    ‖derivWithin (bgkDensityMode A τ r) (Ici 0) t‖ ≤
      (|r| * Real.sqrt (2 / Real.pi) + 2 * τ⁻¹) * |A| := by
  obtain ⟨_, _, hw, _, hb⟩ := bgkDensityMode_deriv_bundle A hτ r
  rw [(hw ht).derivWithin (uniqueDiffOn_Ici 0 t ht)]; exact hb ht

/-- Uniform derivative bound $\|\hat{\rho}'(t)\| \le (|r|\sqrt{2/\pi} + 2\tau^{-1})|A|$ on
$t \ge 0$ for $\tau > 0$. -/
theorem norm_deriv_bgkDensityMode_le (A : ℝ) {τ : ℝ} (hτ : 0 < τ) (r : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ‖deriv (bgkDensityMode A τ r) t‖ ≤ (|r| * Real.sqrt (2 / Real.pi) + 2 * τ⁻¹) * |A| := by
  obtain ⟨_, _, hw, _, hb⟩ := bgkDensityMode_deriv_bundle A hτ r
  by_cases hdiff : DifferentiableAt ℝ (bgkDensityMode A τ r) t
  · rw [← hdiff.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht),
      (hw ht).derivWithin (uniqueDiffOn_Ici 0 t ht)]
    exact hb ht
  · rw [deriv_zero_of_not_differentiableAt hdiff, norm_zero]
    positivity

/-- Uniform derivative bound specialized to a spatial wave vector $k_0 \in \mathbb{Z}^d$. -/
theorem norm_deriv_bgkDensityMode_intModeToEuclid_le {d : ℕ} (A : ℝ) {τ : ℝ} (hτ : 0 < τ)
    (k₀ : Fin d → ℤ) {t : ℝ} (ht : 0 ≤ t) :
    ‖deriv (bgkDensityMode A τ ‖intModeToEuclid k₀‖) t‖ ≤
      (‖intModeToEuclid k₀‖ * Real.sqrt (2 / Real.pi) + 2 * τ⁻¹) * |A| := by
  simpa [abs_of_nonneg (norm_nonneg (intModeToEuclid k₀))] using
    norm_deriv_bgkDensityMode_le A hτ ‖intModeToEuclid k₀‖ ht

end Papers.arxiv_2601_15259
end
end
