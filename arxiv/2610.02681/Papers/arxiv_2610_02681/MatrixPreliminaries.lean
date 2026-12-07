module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leyou Xu, Bo Zhou, "Positive discrepancy of
   graphs far from Turán graphs", arXiv:2610.02681 (v1), https://arxiv.org/abs/2610.02681v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.HermiteCovariance
public import Papers.arxiv_2610_02681.MatrixDefs

import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Matrix Preliminaries: Weyl, Gaussian Rounding, and Positive-Part Energy

This module formalizes Section 2 (Lemmas 2.1–2.3) of Leyou Xu and Bo Zhou, *Positive discrepancy
of graphs far from Turán graphs* (`arXiv:2610.02681v1`), proved entirely under standard Lean axioms:

* **Lemma 2.1 (`leastEigenvalue_sub_ge_weyl`)**: Weyl's perturbation lower bound
  `λ_n(M - M') ≥ λ_n(M) - Matrix.l2OpNorm M'`.
* **Lemma 2.2 (`abs_arcsin_sub_le_sq`, `integral_sign_mul_bivariateStdGaussian`,
  `frobInner_sub_frobNorm_sq_le_of_rounding`)**: exact 2D Gaussian hyperplane rounding identity,
  the elementary trigonometric error estimate `|arcsin u - u| ≤ u ^ 2`, and Goemans–Williamson
  quadratic Frobenius error rounding `⟨M, X⟩ - ‖X‖_F^2 ≤ (π / 2) β`.
* **Lemma 2.3 (`posPartEnergy` calculus on `Matrix.IsHermitian.posSquareEnergy`)**: variational
  characterization `g(M) = (1 / 4) hM.posSquareEnergy`, unique maximizer `(1 / 2) • hM.posPart`,
  Fréchet differentiability (`C^1` on `selfAdjoint (Matrix V V ℝ)`), continuity, directional
  derivatives, and coordinatewise diagonal derivatives.
-/

public section

namespace Papers.arxiv_2610_02681

open scoped Matrix Real RealInnerProductSpace Topology

/-! ### Lemma 2.1: Weyl's Inequality -/

/-- Weyl's perturbation lower bound for the least eigenvalue:
`λ_n(M - M') ≥ λ_n(M) - Matrix.l2OpNorm M'`. -/
theorem leastEigenvalue_sub_ge_weyl {V : Type*} [Fintype V] [DecidableEq V]
    {M M' : Matrix V V ℝ} (hM : M.IsSymm) (hM' : M'.IsSymm) :
    leastEigenvalue M - Matrix.l2OpNorm M' ≤ leastEigenvalue (M - M') :=
  leastEigenvalue_sub_ge hM hM'

/-! ### Lemma 2.2: Gaussian Hyperplane Rounding with Frobenius Error -/

/-- Elementary trigonometric bound `|Real.arcsin u - u| ≤ u ^ 2` for `|u| ≤ 1`. -/
theorem abs_arcsin_sub_le_sq {u : ℝ} (hu : |u| ≤ 1) : |Real.arcsin u - u| ≤ u ^ 2 := by
  wlog hu0 : 0 ≤ u
  · have hneg := this (by rwa [abs_neg]) (neg_nonneg.mpr (le_of_not_ge hu0))
    have heq : Real.arcsin (-u) - (-u) = -(Real.arcsin u - u) := by
      rw [Real.arcsin_neg]
      ring
    rwa [heq, abs_neg, neg_sq] at hneg
  have hu1 : u ≤ 1 := (abs_le.mp hu).2
  set θ : ℝ := Real.arcsin u
  have hθ0 : 0 ≤ θ := Real.arcsin_nonneg.mpr hu0
  have hθpi : θ ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two u
  have hsin : Real.sin θ = u := Real.sin_arcsin (by linarith) hu1
  have hlower : 0 ≤ θ - Real.sin θ := sub_nonneg.mpr (Real.sin_le hθ0)
  rw [show Real.arcsin u - u = θ - Real.sin θ by rw [hsin], abs_of_nonneg hlower]
  have hupper : ∀ t : ℝ, t ∈ Set.Icc 0 (Real.pi / 2) → t ≤ Real.sin t + Real.sin t ^ 2 := by
    let φ : ℝ → ℝ := fun t ↦ Real.sin t ^ 2 + Real.sin t - t
    have hcont : Continuous φ := by fun_prop
    have hderiv : ∀ t : ℝ,
        HasDerivAt φ (2 * Real.sin t * Real.cos t + Real.cos t - 1) t := by
      intro t
      have hs := Real.hasDerivAt_sin t
      exact (((hs.pow 2).add hs).sub (hasDerivAt_id t)).congr_deriv (by ring)
    have hmono1 : MonotoneOn φ (Set.Icc 0 (Real.pi / 3)) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) hcont.continuousOn
        (fun t _ ↦ (hderiv t).hasDerivWithinAt) fun t ht ↦ ?_
      rw [interior_Icc] at ht
      have hsin_nn : 0 ≤ Real.sin t :=
        Real.sin_nonneg_of_nonneg_of_le_pi ht.1.le (by linarith [Real.pi_pos, ht.2])
      have hcos_ge : 1 / 2 ≤ Real.cos t := by
        rw [← Real.cos_pi_div_three]
        exact Real.strictAntiOn_cos.antitoneOn
          ⟨ht.1.le, by linarith [Real.pi_pos, ht.2]⟩
          ⟨by positivity, by linarith [Real.pi_pos]⟩ ht.2.le
      have hpyth := Real.sin_sq_add_cos_sq t
      nlinarith [sq_nonneg (Real.sin t - (1 - Real.cos t))]
    have hphi0 : 0 ≤ φ 0 := by simp [φ]
    intro t ht
    rcases le_total t (Real.pi / 3) with ht3 | ht3
    · have := hmono1 ⟨le_rfl, by positivity⟩ ⟨ht.1, ht3⟩ ht.1
      dsimp [φ] at this hphi0
      linarith
    · have hsin_ge : √3 / 2 ≤ Real.sin t := by
        rw [← Real.sin_pi_div_three]
        exact Real.strictMonoOn_sin.monotoneOn
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          ⟨by linarith [Real.pi_pos], ht.2⟩ ht3
      have hsq3 : (3 : ℝ) = (√3) ^ 2 := (Real.sq_sqrt (by norm_num)).symm
      have hrt3 : (1.7 : ℝ) ≤ √3 := by nlinarith [Real.sqrt_nonneg 3]
      have hpi_ub : Real.pi < 3.15 := Real.pi_lt_d2
      nlinarith [ht.2]
  have := hupper θ ⟨hθ0, hθpi⟩
  rw [hsin] at this
  linarith

private noncomputable def quadSign (x : ℝ) : ℝ :=
  if 0 ≤ x then 1 else -1

private theorem measurable_quadSign : Measurable quadSign :=
  Measurable.ite measurableSet_Ici measurable_const measurable_const

private theorem abs_quadSign (x : ℝ) : |quadSign x| = 1 := by
  unfold quadSign
  split_ifs <;> norm_num

private theorem quadSign_mul_pos {r x : ℝ} (hr : 0 < r) :
    quadSign (r * x) = quadSign x := by
  have hiff : 0 ≤ r * x ↔ 0 ≤ x := mul_nonneg_iff_of_pos_left hr
  simp only [quadSign, hiff]

private theorem integral_mul_exp_neg_half_sq_Ioi :
    ∫ r : ℝ in Set.Ioi 0, r * Real.exp (-(r ^ 2 / 2)) = 1 := by
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun t : ℝ ↦ -Real.exp (-(t ^ 2 / 2)))
        (x * Real.exp (-(x ^ 2 / 2))) x := by
    intro x _
    have hp : HasDerivAt (fun t : ℝ ↦ -(t ^ 2 / 2)) (-x) x :=
      (((hasDerivAt_pow 2 x).div_const 2).neg).congr_deriv (by ring)
    exact (hp.exp.neg).congr_deriv (by ring)
  have hint : MeasureTheory.IntegrableOn (fun x : ℝ ↦ x * Real.exp (-(x ^ 2 / 2))) (Set.Ioi 0) := by
    have h := (integrable_mul_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num)).integrableOn
      (s := Set.Ioi 0)
    refine h.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
    dsimp only
    congr 2
    ring
  have htend : Filter.Tendsto (fun t : ℝ ↦ -Real.exp (-(t ^ 2 / 2))) Filter.atTop (𝓝 0) := by
    have hsq : Filter.Tendsto (fun t : ℝ ↦ -(t ^ 2 / 2)) Filter.atTop Filter.atBot :=
      Filter.tendsto_neg_atTop_atBot.comp
        ((Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const (by norm_num))
    simpa using (Real.tendsto_exp_atBot.comp hsq).neg
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend]
  simp

private theorem intervalIntegral_quadSign_cos_mul_sin_add {θ : ℝ}
    (hθ : θ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2)) :
    ∫ α in (-Real.pi)..Real.pi,
      quadSign (Real.cos α) * quadSign (Real.sin (α + θ)) = 4 * θ := by
  rcases hθ with ⟨hθ1, hθ2⟩
  let g : ℝ → ℝ := fun α ↦ quadSign (Real.cos α) * quadSign (Real.sin (α + θ))
  have hmeas : Measurable g :=
    (measurable_quadSign.comp Real.measurable_cos).mul
      (measurable_quadSign.comp (Real.measurable_sin.comp (measurable_id.add_const θ)))
  have hper : Function.Periodic g (2 * Real.pi) := by
    intro α
    dsimp only [g]
    rw [Real.cos_periodic α, show α + 2 * Real.pi + θ = (α + θ) + 2 * Real.pi by ring,
      Real.sin_periodic (α + θ)]
  have hint : ∀ a b : ℝ, IntervalIntegrable g MeasureTheory.volume a b := by
    intro a b
    rw [intervalIntegrable_iff]
    refine (MeasureTheory.integrableOn_const (C := (1 : ℝ)) ?_).mono' hmeas.aestronglyMeasurable ?_
    · rw [Set.uIoc, Real.volume_Ioc]
      exact ENNReal.ofReal_lt_top.ne
    · refine Filter.Eventually.of_forall fun α ↦ ?_
      dsimp only [g]
      rw [Real.norm_eq_abs, abs_mul, abs_quadSign, abs_quadSign, mul_one]
  have hshift := hper.intervalIntegral_add_eq (-Real.pi - θ) (-Real.pi)
  have h1 : -Real.pi + 2 * Real.pi = Real.pi := by ring
  rw [h1] at hshift
  rw [← hshift]
  have ha01 : -Real.pi - θ ≤ -(Real.pi / 2) := by linarith
  have ha12 : -(Real.pi / 2) ≤ -θ := by linarith
  have ha23 : -θ ≤ Real.pi / 2 := by linarith
  have ha34 : Real.pi / 2 ≤ Real.pi - θ := by linarith
  have hsplit : ∫ α in (-Real.pi - θ)..(-Real.pi - θ + 2 * Real.pi), g α =
      (∫ α in (-Real.pi - θ)..(-(Real.pi / 2)), g α) +
      (∫ α in (-(Real.pi / 2))..(-θ), g α) +
      (∫ α in (-θ)..(Real.pi / 2), g α) +
      (∫ α in (Real.pi / 2)..(Real.pi - θ), g α) +
      (∫ α in (Real.pi - θ)..(-Real.pi - θ + 2 * Real.pi), g α) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _),
      intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _),
      intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _),
      intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)]
  have hi1 : ∫ α in (-Real.pi - θ)..(-(Real.pi / 2)), g α = Real.pi / 2 + θ := by
    have hcongr : ∫ α in (-Real.pi - θ)..(-(Real.pi / 2)), g α =
        ∫ _ in (-Real.pi - θ)..(-(Real.pi / 2)), (1 : ℝ) := by
      refine intervalIntegral.integral_congr_Ioo_of_le ha01 fun α hα ↦ ?_
      have hcos : Real.cos α < 0 := by
        have hsub : Real.cos α = -Real.cos (α + Real.pi) := by rw [Real.cos_add_pi]; ring
        rw [hsub]
        have hpos : 0 < Real.cos (α + Real.pi) :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith [hα.1], by linarith [hα.2]⟩
        linarith
      have hsin : Real.sin (α + θ) < 0 :=
        Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [hα.2]) (by linarith [hα.1])
      simp [g, quadSign, not_le.mpr hcos, not_le.mpr hsin]
    rw [hcongr, intervalIntegral.integral_const]
    simp
    ring
  have hi2 : ∫ α in (-(Real.pi / 2))..(-θ), g α = -(Real.pi / 2 - θ) := by
    have hcongr : ∫ α in (-(Real.pi / 2))..(-θ), g α =
        ∫ _ in (-(Real.pi / 2))..(-θ), (-1 : ℝ) := by
      refine intervalIntegral.integral_congr_Ioo_of_le ha12 fun α hα ↦ ?_
      have hcos : 0 ≤ Real.cos α :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [hα.1], by linarith [hα.2]⟩
      have hsin : Real.sin (α + θ) < 0 :=
        Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [hα.2]) (by linarith [hα.1, Real.pi_pos])
      simp [g, quadSign, hcos, not_le.mpr hsin]
    rw [hcongr, intervalIntegral.integral_const]
    simp
    ring
  have hi3 : ∫ α in (-θ)..(Real.pi / 2), g α = Real.pi / 2 + θ := by
    have hcongr : ∫ α in (-θ)..(Real.pi / 2), g α =
        ∫ _ in (-θ)..(Real.pi / 2), (1 : ℝ) := by
      refine intervalIntegral.integral_congr_Ioo_of_le ha23 fun α hα ↦ ?_
      have hcos : 0 ≤ Real.cos α :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [hα.1], by linarith [hα.2]⟩
      have hsin : 0 ≤ Real.sin (α + θ) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hα.1]) (by linarith [hα.2])
      simp [g, quadSign, hcos, hsin]
    rw [hcongr, intervalIntegral.integral_const]
    simp
  have hi4 : ∫ α in (Real.pi / 2)..(Real.pi - θ), g α = -(Real.pi / 2 - θ) := by
    have hcongr : ∫ α in (Real.pi / 2)..(Real.pi - θ), g α =
        ∫ _ in (Real.pi / 2)..(Real.pi - θ), (-1 : ℝ) := by
      refine intervalIntegral.integral_congr_Ioo_of_le ha34 fun α hα ↦ ?_
      have hcos : Real.cos α < 0 :=
        Real.cos_neg_of_pi_div_two_lt_of_lt hα.1 (by linarith [hα.2, Real.pi_pos])
      have hsin : 0 ≤ Real.sin (α + θ) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hα.1]) (by linarith [hα.2])
      simp [g, quadSign, not_le.mpr hcos, hsin]
    rw [hcongr, intervalIntegral.integral_const]
    simp
    ring
  have hi5 : ∫ α in (Real.pi - θ)..(-Real.pi - θ + 2 * Real.pi), g α = 0 := by
    have hend : -Real.pi - θ + 2 * Real.pi = Real.pi - θ := by ring
    rw [hend, intervalIntegral.integral_same]
  rw [hsplit, hi1, hi2, hi3, hi4, hi5]
  ring

/-- Exact quadrant-sign expectation under a correlated standard bivariate Gaussian: for `|ρ| ≤ 1`,
`𝔼[sgn(X) sgn(Y)] = (2 / π) arcsin ρ`. -/
theorem integral_sign_mul_bivariateStdGaussian {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    ∫ p : ℝ × ℝ,
      (if 0 ≤ p.1 then (1 : ℝ) else -1) * (if 0 ≤ p.2 then 1 else -1)
        ∂(ProbabilityTheory.bivariateStdGaussian ρ) =
      (2 / Real.pi) * Real.arcsin ρ := by
  have hρIcc : ρ ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp hρ
  set θ := Real.arcsin ρ
  have hθ : θ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := Real.arcsin_mem_Icc ρ
  have hsinθ : Real.sin θ = ρ := Real.sin_arcsin hρIcc.1 hρIcc.2
  have hcosθ : Real.cos θ = √(1 - ρ ^ 2) := Real.cos_arcsin ρ
  let μ := ProbabilityTheory.gaussianReal 0 1
  let hfun : ℝ × ℝ → ℝ := fun p ↦
    quadSign p.1 * quadSign (ρ * p.1 + √(1 - ρ ^ 2) * p.2)
  have hhmeas : Measurable hfun :=
    (measurable_quadSign.comp measurable_fst).mul
      (measurable_quadSign.comp
        ((measurable_const.mul measurable_fst).add (measurable_const.mul measurable_snd)))
  have hhint : MeasureTheory.Integrable hfun (μ.prod μ) := by
    refine (MeasureTheory.integrable_const (1 : ℝ)).mono' hhmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only [hfun]
    rw [Real.norm_eq_abs, abs_mul, abs_quadSign, abs_quadSign, mul_one]
  have hmap_eq : ∫ p : ℝ × ℝ, quadSign p.1 * quadSign p.2
      ∂(ProbabilityTheory.bivariateStdGaussian ρ) = ∫ p : ℝ × ℝ, hfun p ∂(μ.prod μ) := by
    rw [ProbabilityTheory.bivariateStdGaussian_def]
    exact MeasureTheory.integral_map (by fun_prop)
      ((measurable_quadSign.comp measurable_fst).mul
        (measurable_quadSign.comp measurable_snd)).aestronglyMeasurable
  change ∫ p : ℝ × ℝ, quadSign p.1 * quadSign p.2 ∂(ProbabilityTheory.bivariateStdGaussian ρ) =
    (2 / Real.pi) * θ
  rw [hmap_eq, MeasureTheory.integral_prod hfun hhint]
  have h1ne : (1 : NNReal) ≠ 0 := one_ne_zero
  have hinner : ∀ x : ℝ, ∫ y : ℝ, hfun (x, y) ∂μ =
      ∫ y : ℝ, ProbabilityTheory.gaussianPDFReal 0 1 y * hfun (x, y) := fun x ↦ by
    have h := ProbabilityTheory.integral_gaussianReal_eq_integral_smul
      (μ := 0) (v := 1) (f := fun y : ℝ ↦ hfun (x, y)) h1ne
    simp only [smul_eq_mul] at h
    exact h
  simp_rw [hinner]
  have houter : (∫ x : ℝ, (∫ y : ℝ, ProbabilityTheory.gaussianPDFReal 0 1 y * hfun (x, y)) ∂μ) =
      ∫ x : ℝ, ProbabilityTheory.gaussianPDFReal 0 1 x *
        ∫ y : ℝ, ProbabilityTheory.gaussianPDFReal 0 1 y * hfun (x, y) := by
    have h := ProbabilityTheory.integral_gaussianReal_eq_integral_smul
      (μ := 0) (v := 1)
      (f := fun x : ℝ ↦ ∫ y : ℝ, ProbabilityTheory.gaussianPDFReal 0 1 y * hfun (x, y)) h1ne
    simp only [smul_eq_mul] at h
    exact h
  rw [houter]
  have hprod_int : MeasureTheory.Integrable
      (fun p : ℝ × ℝ ↦ ProbabilityTheory.gaussianPDFReal 0 1 p.1 *
        ProbabilityTheory.gaussianPDFReal 0 1 p.2 * hfun p) := by
    have hpdf_prod : MeasureTheory.Integrable
        (fun p : ℝ × ℝ ↦ ProbabilityTheory.gaussianPDFReal 0 1 p.1 *
          ProbabilityTheory.gaussianPDFReal 0 1 p.2) :=
      (ProbabilityTheory.integrable_gaussianPDFReal 0 1).mul_prod
        (ProbabilityTheory.integrable_gaussianPDFReal 0 1)
    refine hpdf_prod.mono' ((by fun_prop : Measurable _).mul hhmeas).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only [hfun]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_quadSign, abs_quadSign, mul_one, mul_one,
      abs_of_nonneg (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 p.1),
      abs_of_nonneg (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 p.2)]
  have hiter : (∫ x : ℝ, ProbabilityTheory.gaussianPDFReal 0 1 x *
      ∫ y : ℝ, ProbabilityTheory.gaussianPDFReal 0 1 y * hfun (x, y)) =
      ∫ p : ℝ × ℝ, ProbabilityTheory.gaussianPDFReal 0 1 p.1 *
        ProbabilityTheory.gaussianPDFReal 0 1 p.2 * hfun p := by
    rw [MeasureTheory.Measure.volume_eq_prod ℝ ℝ] at hprod_int ⊢
    rw [MeasureTheory.integral_prod _ hprod_int]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [← MeasureTheory.integral_const_mul]
    congr 1; ext y; ring
  rw [hiter, ← integral_comp_polarCoord_symm]
  have hpolar : ∫ p in polarCoord.target,
      p.1 • (ProbabilityTheory.gaussianPDFReal 0 1 (polarCoord.symm p).1 *
        ProbabilityTheory.gaussianPDFReal 0 1 (polarCoord.symm p).2 * hfun (polarCoord.symm p)) =
      ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
        ((2 * Real.pi)⁻¹ * (p.1 * Real.exp (-(p.1 ^ 2 / 2)))) *
          (quadSign (Real.cos p.2) * quadSign (Real.sin (p.2 + θ))) := by
    rw [polarCoord_target]
    refine MeasureTheory.setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
      fun p hp ↦ ?_
    have hr : 0 < p.1 := hp.1
    dsimp only [hfun]
    simp only [polarCoord_symm_apply, ProbabilityTheory.gaussianPDFReal_def, NNReal.coe_one,
      mul_one, sub_zero, smul_eq_mul]
    have hlin : ρ * (p.1 * Real.cos p.2) + √(1 - ρ ^ 2) * (p.1 * Real.sin p.2) =
        p.1 * Real.sin (p.2 + θ) := by
      rw [← hcosθ, ← hsinθ, Real.sin_add]
      ring
    rw [hlin, quadSign_mul_pos hr, quadSign_mul_pos hr]
    have hexp : Real.exp (-(p.1 * Real.cos p.2) ^ 2 / 2) *
        Real.exp (-(p.1 * Real.sin p.2) ^ 2 / 2) = Real.exp (-(p.1 ^ 2 / 2)) := by
      rw [← Real.exp_add]
      congr 1
      have hsc := Real.sin_sq_add_cos_sq p.2
      nlinarith
    have hinv : (√(2 * Real.pi))⁻¹ * (√(2 * Real.pi))⁻¹ = (2 * Real.pi)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
    calc p.1 * ((√(2 * Real.pi))⁻¹ * Real.exp (-(p.1 * Real.cos p.2) ^ 2 / 2) *
          ((√(2 * Real.pi))⁻¹ * Real.exp (-(p.1 * Real.sin p.2) ^ 2 / 2)) *
          (quadSign (Real.cos p.2) * quadSign (Real.sin (p.2 + θ))))
        = ((√(2 * Real.pi))⁻¹ * (√(2 * Real.pi))⁻¹) * p.1 *
          (Real.exp (-(p.1 * Real.cos p.2) ^ 2 / 2) *
            Real.exp (-(p.1 * Real.sin p.2) ^ 2 / 2)) *
          (quadSign (Real.cos p.2) * quadSign (Real.sin (p.2 + θ))) := by ring
      _ = ((2 * Real.pi)⁻¹ * (p.1 * Real.exp (-(p.1 ^ 2 / 2)))) *
          (quadSign (Real.cos p.2) * quadSign (Real.sin (p.2 + θ))) := by
        rw [hinv, hexp]; ring
  rw [hpolar]
  have hprod_set := MeasureTheory.setIntegral_prod_mul (μ := MeasureTheory.volume)
    (ν := MeasureTheory.volume)
    (fun r : ℝ ↦ (2 * Real.pi)⁻¹ * (r * Real.exp (-(r ^ 2 / 2))))
    (fun α : ℝ ↦ quadSign (Real.cos α) * quadSign (Real.sin (α + θ)))
    (Set.Ioi 0) (Set.Ioo (-Real.pi) Real.pi)
  rw [← MeasureTheory.Measure.volume_eq_prod ℝ ℝ] at hprod_set
  rw [hprod_set, MeasureTheory.integral_const_mul, integral_mul_exp_neg_half_sq_Ioi, mul_one,
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    intervalIntegral_quadSign_cos_mul_sin_add hθ]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]
  ring

private theorem integrable_and_integral_finset_sum {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} (s : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, MeasureTheory.Integrable (f i) μ) :
    MeasureTheory.Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ ∧
      (∫ ω, (∑ i ∈ s, f i ω) ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | insert a s ha ih =>
    rcases ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) with ⟨hint_s, hsum_s⟩
    have ha_int : MeasureTheory.Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hfun : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω
      exact Finset.sum_insert ha
    rw [hfun]
    refine ⟨ha_int.add hint_s, ?_⟩
    rw [MeasureTheory.integral_add ha_int hint_s, hsum_s, Finset.sum_insert ha]

/-- Goemans–Williamson hyperplane rounding with quadratic Frobenius error (explicit upper-bound
form): if `M` has zero diagonal and `|M i j| ≤ 1`, and `σᵀ M σ ≤ β` for every `±1`-valued
vector `σ`, then `⟨M, X⟩ - ‖X‖_F^2 ≤ (π / 2) β` for every `X ≽ 0` with `X i i ≤ 1`
(generalizing the symmetry assumption on `M`). -/
theorem frobInner_sub_frobNorm_sq_le_of_forall_sign {V : Type*} [Fintype V]
    {M X : Matrix V V ℝ} (hM_diag : ∀ i, M i i = 0)
    (hM_entry : ∀ i j, |M i j| ≤ 1) (hX_psd : X.PosSemidef) (hX_diag : ∀ i, X i i ≤ 1)
    {β : ℝ} (hβ : ∀ σ : V → ℝ, (∀ i, σ i = 1 ∨ σ i = -1) → σ ⬝ᵥ (M *ᵥ σ) ≤ β) :
    Matrix.frobInner M X - PaperLib.Matrix.frobNorm X ^ 2 ≤ (Real.pi / 2) * β := by
  classical
  let Xhat : Matrix V V ℝ := X + Matrix.diagonal (fun i ↦ 1 - X i i)
  have hdiag_nn : 0 ≤ (fun i : V ↦ 1 - X i i) := fun i ↦ sub_nonneg.mpr (hX_diag i)
  have hXhat_psd : Xhat.PosSemidef := hX_psd.add (Matrix.PosSemidef.diagonal hdiag_nn)
  have hXhat_diag : ∀ i : V, Xhat i i = 1 := fun i ↦ by simp [Xhat]
  have hXhat_off : ∀ {i j : V}, i ≠ j → Xhat i j = X i j := fun hij ↦ by
    simp [Xhat, Matrix.diagonal_apply_ne _ hij]
  have hX_entry : ∀ {i j : V}, i ≠ j → |X i j| ≤ 1 := by
    intro i j hij
    have hle := abs_apply_le_sqrt_diag_mul_diag hXhat_psd i j
    rw [hXhat_diag i, hXhat_diag j, mul_one, Real.sqrt_one, hXhat_off hij] at hle
    exact hle
  let P : MeasureTheory.Measure (EuclideanSpace ℝ V) :=
    ProbabilityTheory.multivariateGaussian 0 Xhat
  let σRV : EuclideanSpace ℝ V → V → ℝ := fun ω i ↦ quadSign (ω i)
  have hmeas_coord : ∀ i : V, Measurable (fun ω : EuclideanSpace ℝ V ↦ σRV ω i) := fun i ↦
    measurable_quadSign.comp ((EuclideanSpace.proj i : EuclideanSpace ℝ V →L[ℝ] ℝ).measurable)
  have hint_pair : ∀ i j : V,
      MeasureTheory.Integrable (fun ω : EuclideanSpace ℝ V ↦ M i j * (σRV ω i * σRV ω j)) P := by
    intro i j
    refine (MeasureTheory.integrable_const (|M i j|)).mono'
      (measurable_const.mul ((hmeas_coord i).mul (hmeas_coord j))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_quadSign, abs_quadSign, mul_one, mul_one]
  have hquad_eq : ∀ ω : EuclideanSpace ℝ V,
      (σRV ω) ⬝ᵥ (M *ᵥ (σRV ω)) = ∑ i : V, ∑ j : V, M i j * (σRV ω i * σRV ω j) := by
    intro ω
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hint_row : ∀ i : V, MeasureTheory.Integrable
      (fun ω : EuclideanSpace ℝ V ↦ ∑ j : V, M i j * (σRV ω i * σRV ω j)) P := fun i ↦
    (integrable_and_integral_finset_sum Finset.univ (fun j _ ↦ hint_pair i j)).1
  have hint_quad : MeasureTheory.Integrable
      (fun ω : EuclideanSpace ℝ V ↦ (σRV ω) ⬝ᵥ (M *ᵥ (σRV ω))) P := by
    simp_rw [hquad_eq]
    exact (integrable_and_integral_finset_sum Finset.univ (fun i _ ↦ hint_row i)).1
  have hexp_le : ∫ ω, (σRV ω) ⬝ᵥ (M *ᵥ (σRV ω)) ∂P ≤ β := by
    have hpt : ∀ ω : EuclideanSpace ℝ V, (σRV ω) ⬝ᵥ (M *ᵥ (σRV ω)) ≤ β := fun ω ↦
      hβ (σRV ω) fun i ↦ by dsimp [σRV, quadSign]; split_ifs <;> simp
    calc ∫ ω, (σRV ω) ⬝ᵥ (M *ᵥ (σRV ω)) ∂P
        ≤ ∫ _, β ∂P :=
          MeasureTheory.integral_mono_ae hint_quad (MeasureTheory.integrable_const β)
            (Filter.Eventually.of_forall hpt)
      _ = β := by simp [P]
  have hexp_pair : ∀ {i j : V}, i ≠ j →
      ∫ ω, M i j * (σRV ω i * σRV ω j) ∂P =
        (2 / Real.pi) * (M i j * Real.arcsin (X i j)) := by
    intro i j hij
    rw [MeasureTheory.integral_const_mul]
    have hmap := ProbabilityTheory.map_coordPair_multivariateGaussian_eq_bivariateStdGaussian
      hXhat_psd (hXhat_diag i) (hXhat_diag j)
    have hmeas_prod : Measurable (fun p : ℝ × ℝ ↦
        (if 0 ≤ p.1 then (1 : ℝ) else -1) * (if 0 ≤ p.2 then 1 else -1)) :=
      (measurable_quadSign.comp measurable_fst).mul (measurable_quadSign.comp measurable_snd)
    have hint_eq : ∫ ω, σRV ω i * σRV ω j ∂P =
        ∫ p : ℝ × ℝ, (if 0 ≤ p.1 then (1 : ℝ) else -1) * (if 0 ≤ p.2 then 1 else -1)
          ∂(ProbabilityTheory.bivariateStdGaussian (Xhat i j)) := by
      rw [← hmap, MeasureTheory.integral_map (by fun_prop) hmeas_prod.aestronglyMeasurable]
      rfl
    rw [hint_eq, hXhat_off hij, integral_sign_mul_bivariateStdGaussian (hX_entry hij)]
    ring
  have hexp_sum : ∫ ω, (σRV ω) ⬝ᵥ (M *ᵥ (σRV ω)) ∂P =
      (2 / Real.pi) * ∑ i : V, ∑ j : V, if i = j then 0 else M i j * Real.arcsin (X i j) := by
    simp_rw [hquad_eq]
    rw [(integrable_and_integral_finset_sum Finset.univ (fun i _ ↦ hint_row i)).2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [(integrable_and_integral_finset_sum Finset.univ (fun j _ ↦ hint_pair i j)).2,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : i = j
    · subst hij
      simp [hM_diag i]
    · simp only [hij, ↓reduceIte]
      exact hexp_pair hij
  have hterm_ge : ∀ i j : V,
      M i j * X i j - X i j ^ 2 ≤
        if i = j then 0 else M i j * Real.arcsin (X i j) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, hM_diag i, zero_mul, zero_sub]
      linarith [sq_nonneg (X i i)]
    · simp only [hij, ↓reduceIte]
      have habs : |M i j * (Real.arcsin (X i j) - X i j)| ≤ X i j ^ 2 := by
        calc |M i j * (Real.arcsin (X i j) - X i j)|
            = |M i j| * |Real.arcsin (X i j) - X i j| := abs_mul _ _
          _ ≤ 1 * X i j ^ 2 := mul_le_mul (hM_entry i j)
              (abs_arcsin_sub_le_sq (hX_entry hij)) (abs_nonneg _) zero_le_one
          _ = X i j ^ 2 := one_mul _
      have hlow := (abs_le.mp habs).1
      linarith
  have hsum_ge : Matrix.frobInner M X - PaperLib.Matrix.frobNorm X ^ 2 ≤
      ∑ i : V, ∑ j : V, if i = j then 0 else M i j * Real.arcsin (X i j) := by
    rw [Matrix.frobInner_eq_sum, PaperLib.Matrix.frobNorm_sq_eq_sum_sq, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun j _ ↦ hterm_ge i j
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hmul := mul_le_mul_of_nonneg_left hsum_ge (by positivity : 0 ≤ 2 / Real.pi)
  rw [← hexp_sum] at hmul
  have hcomb : (2 / Real.pi) * (Matrix.frobInner M X - PaperLib.Matrix.frobNorm X ^ 2) ≤ β :=
    hmul.trans hexp_le
  have hscale := mul_le_mul_of_nonneg_left hcomb (by positivity : 0 ≤ Real.pi / 2)
  calc Matrix.frobInner M X - PaperLib.Matrix.frobNorm X ^ 2
      = (Real.pi / 2) *
          ((2 / Real.pi) * (Matrix.frobInner M X - PaperLib.Matrix.frobNorm X ^ 2)) := by
        field_simp [hpi_pos.ne']
    _ ≤ (Real.pi / 2) * β := hscale

/-- Goemans–Williamson hyperplane rounding with quadratic Frobenius error (`iSup` form over
`σ : V → ({-1, 1} : Finset ℝ)`, generalizing the symmetry assumption on `M`). -/
theorem frobInner_sub_frobNorm_sq_le_of_rounding {V : Type*} [Fintype V]
    {M X : Matrix V V ℝ} (hM_diag : ∀ i, M i i = 0)
    (hM_entry : ∀ i j, |M i j| ≤ 1) (hX_psd : X.PosSemidef) (hX_diag : ∀ i, X i i ≤ 1) :
    Matrix.frobInner M X - PaperLib.Matrix.frobNorm X ^ 2 ≤
      (Real.pi / 2) * ⨆ σ : V → ({-1, 1} : Finset ℝ),
        (fun i ↦ (σ i : ℝ)) ⬝ᵥ (M *ᵥ (fun i ↦ (σ i : ℝ))) := by
  have hmem1 : (1 : ℝ) ∈ ({-1, 1} : Finset ℝ) := by simp
  have hmem_neg1 : (-1 : ℝ) ∈ ({-1, 1} : Finset ℝ) := by simp
  have hbdd : BddAbove (Set.range fun σ : V → ({-1, 1} : Finset ℝ) ↦
      (fun i ↦ (σ i : ℝ)) ⬝ᵥ (M *ᵥ (fun i ↦ (σ i : ℝ)))) :=
    Set.Finite.bddAbove (Set.finite_range _)
  refine frobInner_sub_frobNorm_sq_le_of_forall_sign hM_diag hM_entry hX_psd hX_diag
    fun σ hσ ↦ ?_
  let σ' : V → ({-1, 1} : Finset ℝ) := fun i ↦
    if σ i = 1 then ⟨1, hmem1⟩ else ⟨-1, hmem_neg1⟩
  have hcoe : (fun i ↦ (σ' i : ℝ)) = σ := by
    ext i
    rcases hσ i with h1 | hm1
    · simp [σ', h1]
    · have hne : (-1 : ℝ) ≠ 1 := by norm_num
      simp [σ', hm1, hne]
  rw [← hcoe]
  exact le_ciSup hbdd σ'

/-! ### Lemma 2.3: Positive-Part Energy Bridges and Differentiability -/

/-- The positive-part Frobenius energy `g(M) = (1 / 4) ‖M_+‖_F^2 = (1 / 4) hM.posSquareEnergy` of
a real symmetric matrix (defaulting to `0` if `M` is not Hermitian). -/
noncomputable def posPartEnergy {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) : ℝ :=
  if hM : M.IsHermitian then (1 / 4 : ℝ) * hM.posSquareEnergy else 0

theorem posPartEnergy_eq_of_isHermitian {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : M.IsHermitian) :
    posPartEnergy M = (1 / 4 : ℝ) * hM.posSquareEnergy := by
  rw [posPartEnergy, dite_eq_left]

theorem posPartEnergy_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) :
    0 ≤ posPartEnergy M := by
  rw [posPartEnergy]
  split_ifs with hM
  · exact mul_nonneg (by norm_num) hM.posSquareEnergy_nonneg
  · exact le_rfl

/-- Variational upper bound `⟨M, X⟩ - ‖X‖_F^2 ≤ (1 / 4) hM.posSquareEnergy` for every
`X ≽ 0`. -/
theorem frobInner_sub_frobNorm_sq_le_posSquareEnergy {V : Type*} [Fintype V] [DecidableEq V]
    {M X : Matrix V V ℝ} (hM : M.IsHermitian) (hX : X.PosSemidef) :
    Matrix.frobInner M X - PaperLib.Matrix.frobNorm X ^ 2 ≤ (1 / 4 : ℝ) * hM.posSquareEnergy := by
  have h1 := hM.two_mul_trace_sub_le_posSquareEnergy
    (hX.smul (show (0 : ℝ) ≤ (2 : ℝ) by norm_num))
  have hXsymm : X.IsSymm := Matrix.isHermitian_iff_isSymm.mp hX.isHermitian
  have hMsymm : M.IsSymm := Matrix.isHermitian_iff_isSymm.mp hM
  have htr1 : (Mᵀ * ((2 : ℝ) • X)).trace = 2 * Matrix.frobInner M X := by
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, hMsymm.eq,
      Matrix.frobInner_def, hXsymm.eq]
  have htr2 : (((2 : ℝ) • X)ᵀ * ((2 : ℝ) • X)).trace = 4 * PaperLib.Matrix.frobNorm X ^ 2 := by
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
      Matrix.trace_smul, smul_eq_mul, smul_eq_mul, frobNorm_sq_eq_frobInner,
      frobInner_eq_trace_transpose_mul]
    ring
  rw [htr1, htr2] at h1
  linarith

/-- Attainment of `(1 / 4) hM.posSquareEnergy` at `X = (1 / 2) • hM.posPart`. -/
theorem frobInner_sub_frobNorm_sq_self_posPart {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : M.IsHermitian) :
    Matrix.frobInner M ((1 / 2 : ℝ) • hM.posPart) -
        PaperLib.Matrix.frobNorm ((1 / 2 : ℝ) • hM.posPart) ^ 2 =
      (1 / 4 : ℝ) * hM.posSquareEnergy := by
  rw [Matrix.frobInner_smul_right, frobInner_posPart_self hM, PaperLib.Matrix.frobNorm_smul,
    posSquareEnergy_eq_frobNorm_sq_posPart hM]
  norm_num
  ring

/-- Unique maximizer characterization for positive-part Frobenius energy: for `X ≽ 0`,
`⟨M, X⟩ - ‖X‖_F^2 = (1 / 4) hM.posSquareEnergy` iff `X = (1 / 2) • hM.posPart`. -/
theorem frobInner_sub_frobNorm_sq_eq_posSquareEnergy_iff {V : Type*} [Fintype V]
    [DecidableEq V] {M X : Matrix V V ℝ} (hM : M.IsHermitian) (hX : X.PosSemidef) :
    Matrix.frobInner M X - PaperLib.Matrix.frobNorm X ^ 2 = (1 / 4 : ℝ) * hM.posSquareEnergy ↔
      X = (1 / 2 : ℝ) • hM.posPart := by
  constructor
  · intro heq
    have hneg_nn : 0 ≤ Matrix.frobInner hM.negPart X :=
      frobInner_nonneg_of_posSemidef hM.negPart_posSemidef hX
    have hdecomp : Matrix.frobInner M X =
        Matrix.frobInner hM.posPart X - Matrix.frobInner hM.negPart X := by
      conv_lhs => rw [← hM.posPart_sub_negPart]
      exact Matrix.frobInner_sub_left _ _ _
    have hcomp : Matrix.frobInner hM.posPart X - PaperLib.Matrix.frobNorm X ^ 2 =
        (1 / 4 : ℝ) * hM.posSquareEnergy -
          PaperLib.Matrix.frobNorm (X - (1 / 2 : ℝ) • hM.posPart) ^ 2 := by
      rw [posSquareEnergy_eq_frobNorm_sq_posPart hM, frobNorm_sq_eq_frobInner,
        frobNorm_sq_eq_frobInner, frobNorm_sq_eq_frobInner, Matrix.frobInner_sub_left,
        Matrix.frobInner_sub_right, Matrix.frobInner_sub_right, Matrix.frobInner_smul_left,
        Matrix.frobInner_smul_right, Matrix.frobInner_smul_left, Matrix.frobInner_smul_right,
        Matrix.frobInner_comm X hM.posPart]
      ring
    have hsq_nn : 0 ≤ PaperLib.Matrix.frobNorm (X - (1 / 2 : ℝ) • hM.posPart) ^ 2 := sq_nonneg _
    have hsq_zero : PaperLib.Matrix.frobNorm (X - (1 / 2 : ℝ) • hM.posPart) ^ 2 = 0 := by linarith
    have hn_zero : PaperLib.Matrix.frobNorm (X - (1 / 2 : ℝ) • hM.posPart) = 0 :=
      sq_eq_zero_iff.mp hsq_zero
    exact sub_eq_zero.mp (PaperLib.Matrix.frobNorm_eq_zero_iff _ |>.mp hn_zero)
  · rintro rfl
    exact frobInner_sub_frobNorm_sq_self_posPart hM

/-- Metric projection nonexpansiveness of `IsHermitian.posPart` in Frobenius norm:
`‖hA.posPart - hB.posPart‖_F ≤ ‖A - B‖_F`. -/
theorem frobNorm_posPart_sub_le {V : Type*} [Fintype V] [DecidableEq V]
    {A B : Matrix V V ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    PaperLib.Matrix.frobNorm (hA.posPart - hB.posPart) ≤ PaperLib.Matrix.frobNorm (A - B) := by
  have hAnBn : Matrix.frobInner (hA.posPart - hB.posPart) (hA.negPart - hB.negPart) ≤ 0 := by
    rw [Matrix.frobInner_sub_left, Matrix.frobInner_sub_right, Matrix.frobInner_sub_right,
      frobInner_posPart_negPart hA, frobInner_posPart_negPart hB]
    have h1 : 0 ≤ Matrix.frobInner hA.posPart hB.negPart :=
      frobInner_nonneg_of_posSemidef hA.posPart_posSemidef hB.negPart_posSemidef
    have h2 : 0 ≤ Matrix.frobInner hB.posPart hA.negPart :=
      frobInner_nonneg_of_posSemidef hB.posPart_posSemidef hA.negPart_posSemidef
    linarith
  have hdiff : (hA.posPart - hB.posPart) - (A - B) = hA.negPart - hB.negPart := by
    have hA_eq := hA.posPart_sub_negPart
    have hB_eq := hB.posPart_sub_negPart
    ext i j
    have hijA := congrArg (fun X : Matrix V V ℝ ↦ X i j) hA_eq
    have hijB := congrArg (fun X : Matrix V V ℝ ↦ X i j) hB_eq
    simp only [Matrix.sub_apply] at hijA hijB ⊢
    linarith
  have hle_inner : PaperLib.Matrix.frobNorm (hA.posPart - hB.posPart) ^ 2 ≤
      Matrix.frobInner (hA.posPart - hB.posPart) (A - B) := by
    have h := hAnBn
    rw [← hdiff, Matrix.frobInner_sub_right, ← frobNorm_sq_eq_frobInner] at h
    linarith
  have hcs := frobInner_le_frobNorm_mul_frobNorm (hA.posPart - hB.posPart) (A - B)
  by_cases h0 : PaperLib.Matrix.frobNorm (hA.posPart - hB.posPart) = 0
  · rw [h0]
    exact PaperLib.Matrix.frobNorm_nonneg _
  · have hpos : 0 < PaperLib.Matrix.frobNorm (hA.posPart - hB.posPart) :=
      lt_of_le_of_ne (PaperLib.Matrix.frobNorm_nonneg _) (Ne.symm h0)
    nlinarith

/-- Convexity subgradient lower bound `0 ≤ g(M + E) - g(M) - (1 / 2) ⟨hM.posPart, E⟩`. -/
theorem posSquareEnergy_add_sub_ge {V : Type*} [Fintype V] [DecidableEq V]
    {M E : Matrix V V ℝ} (hM : M.IsHermitian) (hE : E.IsHermitian) :
    0 ≤ (1 / 4 : ℝ) * (hM.add hE).posSquareEnergy - (1 / 4 : ℝ) * hM.posSquareEnergy -
      (1 / 2 : ℝ) * Matrix.frobInner hM.posPart E := by
  have hX_psd : ((1 / 2 : ℝ) • hM.posPart).PosSemidef :=
    hM.posPart_posSemidef.smul (by norm_num)
  have hmax := frobInner_sub_frobNorm_sq_le_posSquareEnergy (hM.add hE) hX_psd
  have hatt := frobInner_sub_frobNorm_sq_self_posPart hM
  rw [Matrix.frobInner_add_left, Matrix.frobInner_smul_right (1 / 2 : ℝ) E,
    Matrix.frobInner_comm E hM.posPart] at hmax
  linarith

/-- Quadratic upper remainder bound
`g(M + E) - g(M) - (1 / 2) ⟨hM.posPart, E⟩ ≤ (1 / 2) ‖E‖_F^2`. -/
theorem posSquareEnergy_add_sub_le {V : Type*} [Fintype V] [DecidableEq V]
    {M E : Matrix V V ℝ} (hM : M.IsHermitian) (hE : E.IsHermitian) :
    (1 / 4 : ℝ) * (hM.add hE).posSquareEnergy - (1 / 4 : ℝ) * hM.posSquareEnergy -
        (1 / 2 : ℝ) * Matrix.frobInner hM.posPart E ≤
      (1 / 2 : ℝ) * PaperLib.Matrix.frobNorm E ^ 2 := by
  have hY_psd : ((1 / 2 : ℝ) • (hM.add hE).posPart).PosSemidef :=
    (hM.add hE).posPart_posSemidef.smul (by norm_num)
  have hmax := frobInner_sub_frobNorm_sq_le_posSquareEnergy hM hY_psd
  have hatt := frobInner_sub_frobNorm_sq_self_posPart (hM.add hE)
  have hstep1 : (1 / 4 : ℝ) * (hM.add hE).posSquareEnergy - (1 / 4 : ℝ) * hM.posSquareEnergy -
      (1 / 2 : ℝ) * Matrix.frobInner hM.posPart E ≤
      (1 / 2 : ℝ) * Matrix.frobInner ((hM.add hE).posPart - hM.posPart) E := by
    rw [Matrix.frobInner_add_left, Matrix.frobInner_smul_right (1 / 2 : ℝ) E,
      Matrix.frobInner_comm E (hM.add hE).posPart] at hatt
    rw [Matrix.frobInner_sub_left]
    linarith
  have hcs := frobInner_le_frobNorm_mul_frobNorm ((hM.add hE).posPart - hM.posPart) E
  have hnonexp :
      PaperLib.Matrix.frobNorm ((hM.add hE).posPart - hM.posPart) ≤
        PaperLib.Matrix.frobNorm E := by
    simpa [add_sub_cancel_left] using frobNorm_posPart_sub_le (hM.add hE) hM
  have hmul :
      PaperLib.Matrix.frobNorm ((hM.add hE).posPart - hM.posPart) * PaperLib.Matrix.frobNorm E ≤
        PaperLib.Matrix.frobNorm E ^ 2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right hnonexp (PaperLib.Matrix.frobNorm_nonneg E)
  linarith

section SymmCalculus

open scoped Matrix.Norms.L2Operator ContDiff

private theorem isHermitian_of_mem_selfAdjoint {V : Type*} (M : Matrix V V ℝ)
    (hM : M ∈ selfAdjoint (Matrix V V ℝ)) : M.IsHermitian :=
  Matrix.isHermitian_iff_isSelfAdjoint.mpr hM

private theorem frobNorm_le_card_mul_l2Norm {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) :
    PaperLib.Matrix.frobNorm M ≤ (Fintype.card V : ℝ) * ‖M‖ := by
  have hsq : PaperLib.Matrix.frobNorm M ^ 2 ≤ ((Fintype.card V : ℝ) * ‖M‖) ^ 2 := by
    rw [PaperLib.Matrix.frobNorm_sq_eq_sum_sq]
    calc ∑ i : V, ∑ j : V, M i j ^ 2
        ≤ ∑ _i : V, ∑ _j : V, ‖M‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          have h := Matrix.norm_apply_le_l2_opNorm M i j
          rw [Real.norm_eq_abs] at h
          exact sq_le_sq.mpr (by simpa [abs_of_nonneg (norm_nonneg M)] using h)
      _ = ((Fintype.card V : ℝ) * ‖M‖) ^ 2 := by
          simp
          ring
  have hnn : 0 ≤ (Fintype.card V : ℝ) * ‖M‖ :=
    mul_nonneg (Nat.cast_nonneg _) (norm_nonneg M)
  simpa [Real.sqrt_sq (PaperLib.Matrix.frobNorm_nonneg M), Real.sqrt_sq hnn] using
    Real.sqrt_le_sqrt hsq

/-- Continuous linear functional `E ↦ (1 / 2) ⟨hM.posPart, E⟩` on `selfAdjoint (Matrix V V ℝ)`,
representing the Fréchet derivative `∇g(M)`. -/
noncomputable def posPartGradCLM {V : Type*} [Fintype V] [DecidableEq V]
    (M : selfAdjoint (Matrix V V ℝ)) : selfAdjoint (Matrix V V ℝ) →L[ℝ] ℝ :=
  let hM := isHermitian_of_mem_selfAdjoint M.1 M.2
  LinearMap.mkContinuous
    { toFun := fun E ↦ (1 / 2 : ℝ) * Matrix.frobInner hM.posPart E.1
      map_add' := fun E₁ E₂ ↦ by simp [mul_add]
      map_smul' := fun c E ↦ by simp; ring }
    ((1 / 2 : ℝ) * PaperLib.Matrix.frobNorm hM.posPart * (Fintype.card V : ℝ))
    fun E ↦ by
      change |(1 / 2 : ℝ) * Matrix.frobInner hM.posPart E.1| ≤
        (1 / 2 : ℝ) * PaperLib.Matrix.frobNorm hM.posPart * (Fintype.card V : ℝ) * ‖E‖
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      calc (1 / 2 : ℝ) * |Matrix.frobInner hM.posPart E.1|
          ≤ (1 / 2 : ℝ) * (PaperLib.Matrix.frobNorm hM.posPart * PaperLib.Matrix.frobNorm E.1) :=
            mul_le_mul_of_nonneg_left (abs_frobInner_le_frobNorm_mul_frobNorm _ _) (by norm_num)
        _ ≤ (1 / 2 : ℝ) * (PaperLib.Matrix.frobNorm hM.posPart * ((Fintype.card V : ℝ) * ‖E.1‖)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (frobNorm_le_card_mul_l2Norm E.1)
                (PaperLib.Matrix.frobNorm_nonneg _))
              (by norm_num)
        _ = (1 / 2 : ℝ) * PaperLib.Matrix.frobNorm hM.posPart * (Fintype.card V : ℝ) * ‖E‖ := by
            change _ =
              (1 / 2 : ℝ) * PaperLib.Matrix.frobNorm hM.posPart * (Fintype.card V : ℝ) * ‖E.1‖
            ring

@[simp]
theorem posPartGradCLM_apply {V : Type*} [Fintype V] [DecidableEq V]
    (M E : selfAdjoint (Matrix V V ℝ)) :
    posPartGradCLM M E =
      (1 / 2 : ℝ) * Matrix.frobInner
        (Matrix.isHermitian_iff_isSelfAdjoint.mpr M.2).posPart E.1 := by
  rfl

/-- Fréchet derivative of `g(M) = (1 / 4) hM.posSquareEnergy` on the space of real symmetric
matrices: `∇g(M)(E) = (1 / 2) ⟨hM.posPart, E⟩` for every symmetric `M` (even when `M` has zero
eigenvalues). -/
theorem hasFDerivAt_posPartEnergy_selfAdjoint {V : Type*} [Fintype V] [DecidableEq V]
    (M : selfAdjoint (Matrix V V ℝ)) :
    HasFDerivAt (fun X : selfAdjoint (Matrix V V ℝ) ↦ posPartEnergy X.1)
      (posPartGradCLM M) M := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  rw [Metric.eventually_nhds_iff]
  refine ⟨(2 * c) / ((Fintype.card V : ℝ) ^ 2 + 1), by positivity, fun X hX ↦ ?_⟩
  rw [dist_eq_norm] at hX
  have hM := isHermitian_of_mem_selfAdjoint M.1 M.2
  have hX_herm := isHermitian_of_mem_selfAdjoint X.1 X.2
  have hSub := isHermitian_of_mem_selfAdjoint (X - M).1 (X - M).2
  have hMadd : (hM.add hSub).posSquareEnergy = hX_herm.posSquareEnergy := by
    have : M.1 + (X - M).1 = X.1 := add_sub_cancel M.1 X.1
    congr 1
  have hge : 0 ≤ posPartEnergy X.1 - posPartEnergy M.1 -
      (1 / 2 : ℝ) * Matrix.frobInner hM.posPart (X.1 - M.1) := by
    rw [posPartEnergy_eq_of_isHermitian hX_herm, posPartEnergy_eq_of_isHermitian hM, ← hMadd]
    exact posSquareEnergy_add_sub_ge hM hSub
  have hle : posPartEnergy X.1 - posPartEnergy M.1 -
      (1 / 2 : ℝ) * Matrix.frobInner hM.posPart (X.1 - M.1) ≤
      (1 / 2 : ℝ) * PaperLib.Matrix.frobNorm (X.1 - M.1) ^ 2 := by
    rw [posPartEnergy_eq_of_isHermitian hX_herm, posPartEnergy_eq_of_isHermitian hM, ← hMadd]
    exact posSquareEnergy_add_sub_le hM hSub
  rw [posPartGradCLM_apply]
  change ‖posPartEnergy X.1 - posPartEnergy M.1 -
    (1 / 2 : ℝ) * Matrix.frobInner hM.posPart (X.1 - M.1)‖ ≤ c * ‖X - M‖
  rw [Real.norm_eq_abs, abs_of_nonneg hge]
  have hfrob : PaperLib.Matrix.frobNorm (X.1 - M.1) ≤ (Fintype.card V : ℝ) * ‖X - M‖ :=
    frobNorm_le_card_mul_l2Norm (X.1 - M.1)
  have hfrob_sq : PaperLib.Matrix.frobNorm (X.1 - M.1) ^ 2 ≤
      ((Fintype.card V : ℝ) ^ 2 + 1) * ‖X - M‖ ^ 2 := by
    have h1 : PaperLib.Matrix.frobNorm (X.1 - M.1) ^ 2 ≤ ((Fintype.card V : ℝ) * ‖X - M‖) ^ 2 :=
      pow_le_pow_left₀ (PaperLib.Matrix.frobNorm_nonneg _) hfrob 2
    nlinarith [sq_nonneg ‖X - M‖]
  have hmul_lt : ‖X - M‖ * ((Fintype.card V : ℝ) ^ 2 + 1) ≤ 2 * c :=
    (lt_div_iff₀ (by positivity)).mp hX |>.le
  have hquad : (1 / 2 : ℝ) * PaperLib.Matrix.frobNorm (X.1 - M.1) ^ 2 ≤ c * ‖X - M‖ := by
    nlinarith [norm_nonneg (X - M)]
  exact hle.trans hquad

/-- Continuity of the gradient `M ↦ ∇g(M)` on `selfAdjoint (Matrix V V ℝ)`. -/
theorem continuous_posPartGradCLM {V : Type*} [Fintype V] [DecidableEq V] :
    Continuous (posPartGradCLM (V := V)) := by
  let K : NNReal := (1 / 2 : NNReal) * (Fintype.card V : NNReal) ^ 2
  refine (LipschitzWith.of_dist_le_mul (K := K) fun A B ↦ ?_).continuous
  rw [dist_eq_norm, dist_eq_norm]
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg K.2 (norm_nonneg (A - B))) fun E ↦ ?_
  rw [sub_apply, posPartGradCLM_apply, posPartGradCLM_apply,
    ← mul_sub, ← Matrix.frobInner_sub_left, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hA := isHermitian_of_mem_selfAdjoint A.1 A.2
  have hB := isHermitian_of_mem_selfAdjoint B.1 B.2
  have h1 : PaperLib.Matrix.frobNorm (hA.posPart - hB.posPart) ≤ (Fintype.card V : ℝ) * ‖A - B‖ :=
    (frobNorm_posPart_sub_le hA hB).trans (frobNorm_le_card_mul_l2Norm (A.1 - B.1))
  have h2 : PaperLib.Matrix.frobNorm E.1 ≤ (Fintype.card V : ℝ) * ‖E‖ :=
    frobNorm_le_card_mul_l2Norm E.1
  calc (1 / 2 : ℝ) * |Matrix.frobInner (hA.posPart - hB.posPart) E.1|
      ≤ (1 / 2 : ℝ) *
          (PaperLib.Matrix.frobNorm (hA.posPart - hB.posPart) * PaperLib.Matrix.frobNorm E.1) :=
        mul_le_mul_of_nonneg_left (abs_frobInner_le_frobNorm_mul_frobNorm _ _) (by norm_num)
    _ ≤ (1 / 2 : ℝ) * (((Fintype.card V : ℝ) * ‖A - B‖) * ((Fintype.card V : ℝ) * ‖E‖)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul h1 h2 (PaperLib.Matrix.frobNorm_nonneg _)
            (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)))
          (by norm_num)
    _ = (K : ℝ) * ‖A - B‖ * ‖E‖ := by
        push_cast [K]
        ring

/-- `g(M) = (1 / 4) hM.posSquareEnergy` is continuously differentiable (`C^1`) on the space of
real symmetric matrices. -/
theorem contDiff_posPartEnergy_selfAdjoint {V : Type*} [Fintype V] [DecidableEq V] :
    ContDiff ℝ 1 (fun X : selfAdjoint (Matrix V V ℝ) ↦ posPartEnergy X.1) :=
  contDiff_one_iff_hasFDerivAt.mpr
    ⟨posPartGradCLM, continuous_posPartGradCLM,
      hasFDerivAt_posPartEnergy_selfAdjoint⟩

/-- Continuity of `posPartEnergy` on `{M | M.IsSymm}`. -/
theorem continuousOn_posPartEnergy_isSymm {V : Type*} [Fintype V] [DecidableEq V] :
    ContinuousOn (posPartEnergy (V := V)) {M : Matrix V V ℝ | M.IsSymm} := by
  rw [continuousOn_iff_continuous_domRestrict]
  let φ : {M : Matrix V V ℝ | M.IsSymm} → selfAdjoint (Matrix V V ℝ) :=
    fun M ↦ ⟨M.1, Matrix.isHermitian_iff_isSelfAdjoint.mp (Matrix.isHermitian_iff_isSymm.mpr M.2)⟩
  have hφ : Continuous φ := Continuous.subtype_mk continuous_subtype_val _
  exact (contDiff_posPartEnergy_selfAdjoint (V := V)).continuous.comp hφ

/-- Continuity of `y ↦ posPartEnergy (M - diag(y))` on `V → ℝ` for symmetric `M`. -/
theorem continuous_posPartEnergy_sub_diagonal {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : M.IsSymm) :
    Continuous (fun y : V → ℝ ↦ posPartEnergy (M - Matrix.diagonal y)) := by
  have hmap : Continuous (fun y : V → ℝ ↦ M - Matrix.diagonal y) := by
    refine continuous_matrix fun i j ↦ ?_
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.sub_apply, Matrix.diagonal_apply_eq]
      exact continuous_const.sub (continuous_apply i)
    · simp only [Matrix.sub_apply, Matrix.diagonal_apply_ne _ hij, sub_zero]
      exact continuous_const
  exact continuousOn_posPartEnergy_isSymm.comp_continuous hmap fun y ↦
    hM.sub (Matrix.isSymm_diagonal y)

end SymmCalculus

/-- Directional derivative of `g(M) = (1 / 4) hM.posSquareEnergy` along a symmetric perturbation
`E`: `(d/dt) g(M + t • E)|_{t = t₀} = (1 / 2) ⟨(M + t₀ • E)_+, E⟩` (even when `M + t₀ • E` has
zero eigenvalues). -/
theorem hasDerivAt_posPartEnergy_line {V : Type*} [Fintype V] [DecidableEq V]
    {M E : Matrix V V ℝ} (hM : M.IsHermitian) (hE : E.IsHermitian) (t₀ : ℝ)
    (hMt₀ : (M + t₀ • E).IsHermitian := hM.add (hE.smul (star_trivial t₀))) :
    HasDerivAt (fun t : ℝ ↦ posPartEnergy (M + t • E))
      ((1 / 2 : ℝ) * Matrix.frobInner hMt₀.posPart E) t₀ := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  by_cases hEn : PaperLib.Matrix.frobNorm E = 0
  · have hE0 : E = 0 := (PaperLib.Matrix.frobNorm_eq_zero_iff E).mp hEn
    subst hE0
    exact Filter.Eventually.of_forall fun h ↦ by
      simp only [smul_zero, add_zero, sub_self, Matrix.frobInner_zero_right, mul_zero, norm_zero,
        Real.norm_eq_abs]
      positivity
  · have hEpos : 0 < PaperLib.Matrix.frobNorm E :=
      lt_of_le_of_ne (PaperLib.Matrix.frobNorm_nonneg E) (Ne.symm hEn)
    rw [Metric.eventually_nhds_iff]
    refine ⟨(2 * c) / PaperLib.Matrix.frobNorm E ^ 2, by positivity, fun h hh ↦ ?_⟩
    rw [dist_zero_right, Real.norm_eq_abs] at hh
    have hhE : (h • E).IsHermitian := hE.smul (star_trivial h)
    have hshift : M + (t₀ + h) • E = (M + t₀ • E) + h • E := by rw [add_smul, add_assoc]
    have hsum : (M + t₀ • E + h • E).IsHermitian := hMt₀.add hhE
    have hge := posSquareEnergy_add_sub_ge hMt₀ hhE
    have hle := posSquareEnergy_add_sub_le hMt₀ hhE
    rw [← posPartEnergy_eq_of_isHermitian hsum,
      ← posPartEnergy_eq_of_isHermitian hMt₀, ← hshift, Matrix.frobInner_smul_right] at hge hle
    rw [PaperLib.Matrix.frobNorm_smul] at hle
    have hlin : (1 / 2 : ℝ) * (h * Matrix.frobInner hMt₀.posPart E) =
        h • ((1 / 2 : ℝ) * Matrix.frobInner hMt₀.posPart E) := by
      simp [smul_eq_mul]
      ring
    rw [hlin] at hge hle
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hge]
    have hquad : (1 / 2 : ℝ) * (|h| * PaperLib.Matrix.frobNorm E) ^ 2 ≤ c * |h| := by
      have hmul : |h| * PaperLib.Matrix.frobNorm E ^ 2 ≤ 2 * c :=
        (lt_div_iff₀ (sq_pos_of_pos hEpos)).mp hh |>.le
      nlinarith [abs_nonneg h]
    exact hle.trans hquad

/-- Directional derivative of `g` at `M` in symmetric direction `E` at `t = 0`:
`(d/dt) g(M + t • E)|_{t = 0} = (1 / 2) ⟨hM.posPart, E⟩`. -/
theorem hasDerivAt_posPartEnergy_zero {V : Type*} [Fintype V] [DecidableEq V]
    {M E : Matrix V V ℝ} (hM : M.IsHermitian) (hE : E.IsHermitian) :
    HasDerivAt (fun t : ℝ ↦ posPartEnergy (M + t • E))
      ((1 / 2 : ℝ) * Matrix.frobInner hM.posPart E) 0 := by
  have hzero : M + (0 : ℝ) • E = M := by simp
  have hM₀ : (M + (0 : ℝ) • E).IsHermitian := hzero.symm ▸ hM
  have h := hasDerivAt_posPartEnergy_line hM hE 0 hM₀
  have hpos : hM₀.posPart = hM.posPart := by
    have hcongr : ∀ {N : Matrix V V ℝ} (hN : N.IsHermitian), N = M → hN.posPart = hM.posPart := by
      rintro N hN rfl
      rfl
    exact hcongr hM₀ hzero
  rwa [hpos] at h

/-- Coordinate partial derivative of `y ↦ posPartEnergy (M - diag(y))` along coordinate `i`:
`(d/ds) g(M - diag(Function.update y i s))|_{s = y i} = -(1 / 2) (hM₀.posPart) i i`. -/
theorem hasDerivAt_posPartEnergy_sub_diagonal_update {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : M.IsSymm) (y : V → ℝ) (i : V)
    (hM₀ : (M - Matrix.diagonal y).IsHermitian :=
      Matrix.isHermitian_iff_isSymm.mpr (hM.sub (Matrix.isSymm_diagonal y))) :
    HasDerivAt
      (fun s : ℝ ↦ posPartEnergy (M - Matrix.diagonal (Function.update y i s)))
      (-(1 / 2 : ℝ) * hM₀.posPart i i) (y i) := by
  let M₀ : Matrix V V ℝ := M - Matrix.diagonal y
  let E : Matrix V V ℝ := -Matrix.diagonal (Pi.single i (1 : ℝ))
  have hE : E.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_diagonal _).neg
  have hfun : (fun s : ℝ ↦ posPartEnergy (M - Matrix.diagonal (Function.update y i s))) =
      fun s : ℝ ↦ posPartEnergy (M₀ + (s - y i) • E) := by
    ext s
    congr 1
    ext p q
    by_cases hpq : p = q
    · subst hpq
      by_cases hpi : p = i
      · subst hpi
        simp only [M₀, E, Matrix.sub_apply, Matrix.diagonal_apply_eq, Function.update_self,
          Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, Pi.single_eq_same, smul_eq_mul]
        ring
      · simp [M₀, E, hpi]
    · simp [M₀, E, Matrix.diagonal_apply_ne _ hpq]
  have hfrob : Matrix.frobInner hM₀.posPart E = -hM₀.posPart i i := by
    rw [Matrix.frobInner_eq_sum]
    have hsum : ∑ p : V, ∑ q : V, hM₀.posPart p q * E p q =
        ∑ p : V, hM₀.posPart p p * E p p := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.sum_eq_single p]
      · intro q _ hqp
        simp [E, Matrix.diagonal_apply_ne _ hqp.symm]
      · simp
    rw [hsum, Finset.sum_eq_single i]
    · simp [E]
    · intro p _ hpi
      simp [E, Pi.single_eq_of_ne hpi]
    · simp
  rw [hfun]
  have hbase := hasDerivAt_posPartEnergy_zero hM₀ hE
  have hsub : HasDerivAt (fun s : ℝ ↦ s - y i) 1 (y i) :=
    (hasDerivAt_id (y i)).sub_const (y i)
  have hcomp := HasDerivAt.comp (y i) (by simpa using hbase) hsub
  refine hcomp.congr_deriv ?_
  rw [hfrob]
  ring

end Papers.arxiv_2610_02681
