module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Gomez, Joshua B. Plotkin,
   "Prevalence and the rate of antigenic evolution are jointly determined in an eco-evolutionary
   SIR model", arXiv:2609.30515 (v1), https://arxiv.org/abs/2609.30515v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2609_30515.Defs

import PaperLib.Analysis.SpecialFunctions.ErfcAsymptotics
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Small-`m` Regime Functionals and Leading-Order System (`arXiv:2609.30515v1`)

Formalizes the distinguished short-infection regime `ε² ≪ m ≪ ε` for the traveling pulse
closure system: integrability and positivity of `smallMFuncK` and `smallMFuncH`, integration-by-
parts identities, exact `erfc` inner integral `-1/4` and dominated convergence asymptotic,
continuity, strict monotonicity, boundary limits, unique solvability of
`ζ * smallMFuncK K ζ = (R₀ - w) / (1 - w)`, and the leading-order small-`m` formulas
`(smallMI, smallMSigmaSq, smallMC)`.

## Main declarations

* `Papers.arxiv_2609_30515.integrableOn_smallMFuncK`, `smallMFuncK_pos`, `smallMFuncH_pos`:
  Integrability and strict positivity of the small-`m` kernel functionals.
* `Papers.arxiv_2609_30515.integral_kernel_mul_exp_sub_mul_integral`,
  `integrableOn_smallMFuncH_and_eq`, `integral_Ioi_mul_erfc_neg_sub_two`,
  `isEquivalent_integral_kernel_mul_erfc_neg_div`:
  Integration-by-parts identities and inner `erfc` cross-immunity integral asymptotic.
* `Papers.arxiv_2609_30515.mul_smallMFuncK_eq_integral_div`,
  `continuousOn_mul_smallMFuncK`, `strictMonoOn_mul_smallMFuncK`,
  `tendsto_mul_smallMFuncK_nhdsGT_zero`, `tendsto_mul_smallMFuncK_atTop`,
  `existsUnique_smallMNonlinearEq`:
  Existence and uniqueness of the root `ζ_star > 0` solving `ζ * K(ζ) = (R₀ - w) / (1 - w)`.
* `Papers.arxiv_2609_30515.smallMC`, `smallMI`, `smallMSigmaSq`,
  `solvesSmallMLeadingSystem_iff`, `existsUnique_smallMLeadingSystem`,
  `tendsto_asySpeed_smallMI_div_smallMC`:
  Leading-order small-`m` expressions, equivalence, uniqueness, and speed asymptotic.

## Source correspondence

Corresponds to `arxiv-submission-01.tex` (§2.4 and Appendix B, Eqs. (26), (27a)–(27b),
lines 444–457 and 760–795, `arXiv:2609.30515v1`).
-/

namespace Papers.arxiv_2609_30515

public section

open Asymptotics Filter MeasureTheory Set
open scoped Topology

/-! ### Kernel Continuity and Integrability Helpers -/

/-- Continuity of the cumulative kernel integral `u ↦ ∫ z in 0..u, K z`. -/
theorem continuous_kernel_integral {K : ℝ → ℝ} {a : ℝ}
    (hK : IsCrossImmunityKernel K a) : Continuous fun u : ℝ ↦ ∫ z in (0 : ℝ)..u, K z :=
  intervalIntegral.continuous_primitive (fun _ _ ↦ hK.monotone.intervalIntegrable) 0

private lemma isCrossImmunityKernel_continuousAt_zero {K : ℝ → ℝ} {a : ℝ}
    (hK : IsCrossImmunityKernel K a) : ContinuousAt K 0 := by
  rw [ContinuousAt, hK.eq_zero_of_nonpos le_rfl, Metric.tendsto_nhds]
  intro ε hε
  have hball := hK.tendsto_slope.eventually (gt_mem_nhds (by linarith [hK.a_pos] : a < a + 1))
  obtain ⟨δ₁, hδ₁, hδ₁_prop⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hball)
  rw [Metric.eventually_nhds_iff]
  refine ⟨min δ₁ (ε / (a + 1)), lt_min hδ₁ (div_pos hε (by linarith [hK.a_pos])), fun {z} hz ↦ ?_⟩
  rw [Real.dist_eq, sub_zero] at hz ⊢
  rcases le_or_gt z 0 with hz0 | hz0
  · rwa [hK.eq_zero_of_nonpos hz0, abs_zero]
  · have hK_lt : K z < (a + 1) * z := (div_lt_iff₀ hz0).mp
      (hδ₁_prop (by simpa [Real.dist_eq] using hz.trans_le (min_le_left _ _)) hz0)
    have hz_eps : z < ε / (a + 1) := by
      simpa [abs_of_pos hz0] using hz.trans_le (min_le_right _ _)
    rw [abs_of_pos (hK.pos_of_pos hz0)]
    exact hK_lt.trans ((lt_div_iff₀' (by linarith [hK.a_pos])).mp hz_eps)

/-- Global continuity of a cross-immunity kernel `K` differentiable on `(0, ∞)`. -/
theorem isCrossImmunityKernel_continuous_of_hasDerivAt {K K' : ℝ → ℝ} {a : ℝ}
    (hK : IsCrossImmunityKernel K a) (hK' : ∀ z > 0, HasDerivAt K (K' z) z) : Continuous K := by
  rw [continuous_iff_continuousAt]
  intro z
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · exact continuousAt_const.congr (eventually_of_mem (Iio_mem_nhds hz) fun y hy ↦
      (hK.eq_zero_of_nonpos (le_of_lt (Set.mem_Iio.mp hy))).symm)
  · exact isCrossImmunityKernel_continuousAt_zero hK
  · exact (hK' z hz).continuousAt

private lemma isCrossImmunityKernel_slope_bound {K : ℝ → ℝ} {a : ℝ}
    (hK : IsCrossImmunityKernel K a) : ∃ M : ℝ, 0 < M ∧ ∀ z > 0, K z ≤ M * z := by
  have hball := hK.tendsto_slope.eventually (gt_mem_nhds (by linarith [hK.a_pos] : a < a + 1))
  obtain ⟨δ, hδ, hδ_prop⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hball)
  refine ⟨max (a + 1) (1 / δ), by positivity, fun z hz ↦ ?_⟩
  rcases lt_or_ge z δ with hzd | hzd
  · exact (div_le_iff₀ hz).mp ((hδ_prop (by simpa [Real.dist_eq, abs_of_pos hz] using hzd)
      hz).le.trans (le_max_left _ _))
  · have h2 : 1 ≤ (1 / δ) * z := by rw [one_div, inv_mul_eq_div, le_div_iff₀ hδ]; linarith
    exact (hK.le_one z).trans (h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hz.le))

private lemma kernel_integral_ge_linear {K : ℝ → ℝ} {a : ℝ}
    (hK : IsCrossImmunityKernel K a) {u : ℝ} (hu : 0 ≤ u) :
    K 1 * (u - 1) ≤ ∫ z in (0 : ℝ)..u, K z := by
  have hK_int : ∀ x y : ℝ, IntervalIntegrable K volume x y :=
    fun _ _ ↦ hK.monotone.intervalIntegrable
  rcases le_or_gt u 1 with hu1 | hu1
  · exact (mul_nonpos_of_nonneg_of_nonpos (hK.nonneg 1) (by linarith)).trans
      (intervalIntegral.integral_nonneg hu fun z _ ↦ hK.nonneg z)
  · have hsplit := (intervalIntegral.integral_add_adjacent_intervals (hK_int 0 1) (hK_int 1 u)).symm
    have h01 : 0 ≤ ∫ z in (0 : ℝ)..1, K z :=
      intervalIntegral.integral_nonneg zero_le_one fun z _ ↦ hK.nonneg z
    have h1u : K 1 * (u - 1) ≤ ∫ z in (1 : ℝ)..u, K z := by
      rw [show K 1 * (u - 1) = ∫ _ in (1 : ℝ)..u, K 1 by
        simp [intervalIntegral.integral_const, smul_eq_mul, mul_comm]]
      exact intervalIntegral.integral_mono_on hu1.le intervalIntegrable_const (hK_int 1 u)
        fun z hz ↦ hK.monotone hz.1
    linarith

private lemma kernel_integral_exp_integrableOn {K : ℝ → ℝ} {a : ℝ}
    (hK : IsCrossImmunityKernel K a) {α ζ : ℝ} (hα : 0 ≤ α) (hζ : 0 < ζ) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-α * u - ζ * ∫ z in (0 : ℝ)..u, K z)) (Set.Ioi 0) := by
  have hK1 : 0 < K 1 := hK.pos_of_pos zero_lt_one
  have hdom : IntegrableOn (fun u : ℝ ↦ Real.exp (ζ * K 1) * Real.exp (-(ζ * K 1) * u))
      (Set.Ioi 0) :=
    (integrableOn_exp_mul_Ioi (a := -(ζ * K 1)) (by nlinarith) 0).const_mul _
  have hcont : Continuous fun u : ℝ ↦ Real.exp (-α * u - ζ * ∫ z in (0 : ℝ)..u, K z) :=
    Real.continuous_exp.comp ((continuous_const.mul continuous_id).sub
      (continuous_const.mul (continuous_kernel_integral hK)))
  refine hdom.mono' hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : (0 : ℝ) < u)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact (Real.exp_le_exp.mpr (by
    nlinarith [mul_nonneg hα hu.le, kernel_integral_ge_linear hK hu.le])).trans_eq
    (Real.exp_add _ _)

private lemma tendsto_mul_const_nhdsGT_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun σ : ℝ ↦ σ * c) (𝓝[>] 0) (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr
    ⟨by simpa using (tendsto_nhdsWithin_of_tendsto_nhds
        ((continuousAt_id (x := (0 : ℝ))).tendsto.mul_const c)),
      eventually_of_mem self_mem_nhdsWithin fun σ (hσ : (0 : ℝ) < σ) ↦ mul_pos hσ hc⟩

private lemma tendsto_kernel_div_nhdsGT_zero {K : ℝ → ℝ} (hK : IsCrossImmunityKernel K 1)
    {c z : ℝ} (hc : 0 < c) (hz : 0 < z) :
    Tendsto (fun σ : ℝ ↦ K (σ * c * z) / (σ * c)) (𝓝[>] 0) (𝓝 z) := by
  have hσz : Tendsto (fun σ : ℝ ↦ σ * c * z) (𝓝[>] 0) (𝓝[>] 0) :=
    (tendsto_mul_const_nhdsGT_zero (mul_pos hc hz)).congr (fun σ ↦ by ring)
  have h1 := (hK.tendsto_slope.comp hσz).mul_const z
  rw [one_mul] at h1
  refine h1.congr' (eventually_of_mem self_mem_nhdsWithin fun σ (hσ : (0 : ℝ) < σ) ↦ ?_)
  have hσc : 0 < σ * c := mul_pos hσ hc
  rw [Function.comp_apply]; field_simp [hσc.ne', hz.ne']

/-! ### Small-`m` Functionals, IBP Identities, and Nonlinear Equation -/

/-- Integrability of the `smallMFuncK` integrand on `(0, ∞)` for `0 < ζ` under
`IsNormalizedKernel K`. -/
theorem integrableOn_smallMFuncK {K : ℝ → ℝ} (hK : IsNormalizedKernel K) {ζ : ℝ} (hζ : 0 < ζ) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-ζ * ∫ z in (0 : ℝ)..u, K z)) (Set.Ioi 0) := by
  rw [isNormalizedKernel_iff] at hK; simpa using kernel_integral_exp_integrableOn hK le_rfl hζ

/-- Strict positivity of `smallMFuncK K ζ` for `0 < ζ` under `IsNormalizedKernel K`. -/
theorem smallMFuncK_pos {K : ℝ → ℝ} (hK : IsNormalizedKernel K) {ζ : ℝ} (hζ : 0 < ζ) :
    0 < smallMFuncK K ζ := by
  rw [smallMFuncK_apply]
  have hint := integrableOn_smallMFuncK hK hζ
  rw [isNormalizedKernel_iff] at hK
  have h1 : (0 : ℝ) < ∫ u in Set.Ioc (0 : ℝ) 1, Real.exp (-ζ * ∫ z in (0 : ℝ)..u, K z) := by
    have hlow := MeasureTheory.setIntegral_ge_of_const_le_real measurableSet_Ioc
      measure_Ioc_lt_top.ne (c := Real.exp (-ζ)) (fun u hu ↦ Real.exp_le_exp.mpr (by
        have h1' : ∫ z in (0 : ℝ)..u, K z ≤ ∫ _ in (0 : ℝ)..u, (1 : ℝ) :=
          intervalIntegral.integral_mono_on hu.1.le
            (hK.monotone.intervalIntegrable (μ := volume))
            intervalIntegrable_const fun z _ ↦ hK.le_one z
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero] at h1'
        nlinarith [h1'.trans hu.2]))
      (hint.mono_set (Set.Ioc_subset_Ioi_self : Set.Ioc (0 : ℝ) 1 ⊆ Set.Ioi 0))
    rw [Real.volume_real_Ioc_of_le zero_le_one, sub_zero, mul_one] at hlow
    exact lt_of_lt_of_le (Real.exp_pos _) hlow
  exact lt_of_lt_of_le h1 (MeasureTheory.setIntegral_mono_set hint
    (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
    (Set.Ioc_subset_Ioi_self : Set.Ioc (0 : ℝ) 1 ⊆ Set.Ioi 0).eventuallySubset)

/-- Integration-by-parts identity `∫ u in Ioi 0, K u * exp (-α u - ζ ∫₀^u K) =
1 / ζ - α / ζ * ∫ u in Ioi 0, exp (-α u - ζ ∫₀^u K)` for `0 ≤ α` and `0 < ζ`. -/
theorem integral_kernel_mul_exp_sub_mul_integral {K : ℝ → ℝ} (hK : IsNormalizedKernel K)
    {α ζ : ℝ} (hα : 0 ≤ α) (hζ : 0 < ζ) :
    ∫ u in Set.Ioi (0 : ℝ), K u * Real.exp (-α * u - ζ * ∫ z in (0 : ℝ)..u, K z) =
      1 / ζ - α / ζ *
        ∫ u in Set.Ioi (0 : ℝ), Real.exp (-α * u - ζ * ∫ z in (0 : ℝ)..u, K z) := by
  rw [isNormalizedKernel_iff] at hK
  let Φ : ℝ → ℝ := fun u ↦ ∫ z in (0 : ℝ)..u, K z
  let g : ℝ → ℝ := fun u ↦ -α * u - ζ * Φ u
  let F : ℝ → ℝ := fun u ↦ Real.exp (g u)
  have hint_F : IntegrableOn F (Set.Ioi 0) := kernel_integral_exp_integrableOn hK hα hζ
  have hint_KF : IntegrableOn (fun u : ℝ ↦ K u * F u) (Set.Ioi 0) :=
    hint_F.mono' ((hK.measurable.mul (Real.continuous_exp.comp
      ((continuous_const.mul continuous_id).sub
        (continuous_const.mul (continuous_kernel_integral hK)))).measurable).aestronglyMeasurable)
      ((ae_restrict_mem measurableSet_Ioi).mono fun u _ ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (hK.nonneg u) (Real.exp_pos _).le)]
        exact mul_le_of_le_one_left (Real.exp_pos _).le (hK.le_one u))
  have hAC_F : ∀ b ≥ (0 : ℝ), AbsolutelyContinuousOnInterval F 0 b := fun b hb ↦ by
    have hAC_g : AbsolutelyContinuousOnInterval g 0 b :=
      (contDiffOn_const.mul contDiffOn_id).absolutelyContinuousOnInterval.sub
        (((hK.monotone.intervalIntegrable (a := 0)
          (b := b)).absolutelyContinuousOnInterval_intervalIntegral (by simp [hb])).const_mul ζ)
    obtain ⟨L, hL⟩ := (Real.contDiff_exp (n := 1)).contDiffOn.exists_lipschitzOnWith (by decide)
      (convex_Icc (-(α + ζ) * b) 0) isCompact_Icc
    refine hL.comp_absolutelyContinuousOnInterval (fun u hu ↦ ?_) hAC_g
    rw [Set.uIcc_of_le hb] at hu
    have hΦ_nn : 0 ≤ Φ u := intervalIntegral.integral_nonneg hu.1 fun z _ ↦ hK.nonneg z
    have hΦ_le : Φ u ≤ u := by
      have h1 := intervalIntegral.integral_mono_on hu.1
        (hK.monotone.intervalIntegrable (μ := volume))
        intervalIntegrable_const fun z _ ↦ hK.le_one z
      simpa [intervalIntegral.integral_const, smul_eq_mul] using h1
    exact ⟨by dsimp [g]; nlinarith [mul_le_mul_of_nonneg_left hu.2 hα,
      mul_le_mul_of_nonneg_left (hΦ_le.trans hu.2) hζ.le],
      by dsimp [g]; nlinarith [hα, hζ, hu.1, hΦ_nn]⟩
  have hderiv_ae : ∀ᵐ u ∂volume, HasDerivAt F (-(α + ζ * K u) * F u) u := by
    filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hK.monotone.locallyIntegrable]
      with u hu
    have hg' : HasDerivAt g (-(α + ζ * K u)) u := by
      convert (((hasDerivAt_id' u).const_mul (-α)).sub ((hu 0).const_mul ζ)) using 1; ring
    exact (hg'.exp).congr_deriv (by ring)
  have hibp_b : ∀ b ≥ (0 : ℝ), ∫ u in (0 : ℝ)..b, (-(α + ζ * K u) * F u) = F b - 1 := fun b hb ↦ by
    rw [intervalIntegral.integral_congr_ae (hderiv_ae.mono fun u hu _ ↦ hu.deriv.symm),
      (hAC_F b hb).integral_deriv_eq_sub]
    simp [F, g, Φ]
  have heq_fn : (fun u : ℝ ↦ -(α + ζ * K u) * F u) =
      fun u ↦ (-α) * F u + (-ζ) * (K u * F u) := funext fun u ↦ by ring
  have hint_tot : IntegrableOn (fun u : ℝ ↦ -(α + ζ * K u) * F u) (Set.Ioi 0) := by
    rw [heq_fn]; exact (hint_F.const_mul (-α)).add (hint_KF.const_mul (-ζ))
  have htend_Fb : Tendsto F atTop (𝓝 0) := by
    have hK1 : 0 < K 1 := hK.pos_of_pos zero_lt_one
    have hpow : Tendsto (fun b : ℝ ↦ -(ζ * K 1) * b + ζ * K 1) atTop atBot := by
      simpa [neg_mul] using (tendsto_neg_atTop_atBot.comp
        (tendsto_id.const_mul_atTop (mul_pos hζ hK1))).atBot_add (tendsto_const_nhds (x := ζ * K 1))
    refine squeeze_zero' (Eventually.of_forall fun b ↦ (Real.exp_pos _).le) ?_
      (Real.tendsto_exp_atBot.comp hpow)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with b hb
    have hlin := mul_le_mul_of_nonneg_left (kernel_integral_ge_linear hK hb) hζ.le
    exact Real.exp_le_exp.mpr (by dsimp [g, Φ]; linarith [mul_nonneg hα hb])
  have heq_lim := tendsto_nhds_unique_of_eventuallyEq
    (intervalIntegral_tendsto_integral_Ioi 0 hint_tot tendsto_id)
    (by simpa using htend_Fb.sub_const 1)
    (eventually_ge_atTop (0 : ℝ) |>.mono fun b hb ↦ hibp_b b hb)
  rw [heq_fn, integral_add (hint_F.const_mul (-α)) (hint_KF.const_mul (-ζ)),
    integral_const_mul, integral_const_mul] at heq_lim
  change ∫ u in Set.Ioi (0 : ℝ), K u * F u = 1 / ζ - α / ζ * ∫ u in Set.Ioi (0 : ℝ), F u
  have hlin : ζ * ∫ u in Set.Ioi (0 : ℝ), K u * F u = 1 - α * ∫ u in Set.Ioi (0 : ℝ), F u := by
    linarith
  calc ∫ u in Set.Ioi (0 : ℝ), K u * F u
      = (ζ * ∫ u in Set.Ioi (0 : ℝ), K u * F u) / ζ := by field_simp [hζ.ne']
    _ = (1 - α * ∫ u in Set.Ioi (0 : ℝ), F u) / ζ := by rw [hlin]
    _ = 1 / ζ - α / ζ * ∫ u in Set.Ioi (0 : ℝ), F u := by ring

/-- Specialization of `integral_kernel_mul_exp_sub_mul_integral` at `α = 0`:
`ζ * ∫ u in Ioi 0, K u * exp (-ζ ∫₀^u K) = 1`. -/
theorem integral_kernel_mul_exp_neg_mul_integral {K : ℝ → ℝ} (hK : IsNormalizedKernel K)
    {ζ : ℝ} (hζ : 0 < ζ) :
    ζ * ∫ u in Set.Ioi (0 : ℝ), K u * Real.exp (-ζ * ∫ z in (0 : ℝ)..u, K z) = 1 := by
  have h := integral_kernel_mul_exp_sub_mul_integral hK (α := 0) le_rfl hζ
  simp only [neg_zero, zero_mul, zero_sub, zero_div, sub_zero] at h
  have h' := congrArg (fun x ↦ ζ * x) h
  rw [mul_one_div_cancel hζ.ne'] at h'
  simpa [neg_mul] using h'

/-- Integration-by-parts identity `smallMFuncH K' K ζ = ζ * ∫ u in Ioi 0, K u ^ 2 *
exp (-ζ ∫₀^u K)` and automatic `IntegrableOn` of `smallMFuncH` for `0 < ζ`. -/
theorem integrableOn_smallMFuncH_and_eq {K K' : ℝ → ℝ} (hK : IsNormalizedKernel K)
    (hK' : ∀ z > 0, HasDerivAt K (K' z) z) {ζ : ℝ} (hζ : 0 < ζ) :
    IntegrableOn (fun u : ℝ ↦ K' u * Real.exp (-ζ * ∫ z in (0 : ℝ)..u, K z)) (Set.Ioi 0) ∧
      smallMFuncH K' K ζ =
        ζ * ∫ u in Set.Ioi (0 : ℝ), K u ^ 2 * Real.exp (-ζ * ∫ z in (0 : ℝ)..u, K z) := by
  have hK_norm := hK
  rw [isNormalizedKernel_iff] at hK
  have hcont_K : Continuous K := isCrossImmunityKernel_continuous_of_hasDerivAt hK hK'
  let Φ : ℝ → ℝ := fun u ↦ ∫ z in (0 : ℝ)..u, K z
  let F : ℝ → ℝ := fun u ↦ Real.exp (-ζ * Φ u)
  have hint_F : IntegrableOn F (Set.Ioi 0) := integrableOn_smallMFuncK hK_norm hζ
  have hcont_F : Continuous F := Real.continuous_exp.comp
    (continuous_const.mul (continuous_kernel_integral hK))
  have hcont_K2F : Continuous fun t : ℝ ↦ ζ * (K t ^ 2 * F t) :=
    continuous_const.mul ((hcont_K.pow 2).mul hcont_F)
  have hint_K2F : IntegrableOn (fun u : ℝ ↦ ζ * (K u ^ 2 * F u)) (Set.Ioi 0) :=
    (hint_F.const_mul ζ).mono' hcont_K2F.aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioi).mono fun u _ ↦ by
        have hK2_le : K u ^ 2 ≤ 1 := by nlinarith [hK.nonneg u, hK.le_one u]
        dsimp [F]
        simp only [abs_of_nonneg (mul_nonneg hζ.le (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le))]
        exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (Real.exp_pos _).le hK2_le) hζ.le)
  let G : ℝ → ℝ := fun u ↦ K u * F u + ∫ t in (0 : ℝ)..u, ζ * (K t ^ 2 * F t)
  have hG_cont0 : ContinuousWithinAt G (Set.Ici 0) 0 :=
    ((hcont_K.mul hcont_F).add (intervalIntegral.continuous_primitive
      (fun x y ↦ hcont_K2F.intervalIntegrable x y) 0)).continuousWithinAt
  have hG_deriv : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivAt G (K' u * F u) u := fun u hu ↦ by
    have hΦ' : HasDerivAt Φ (K u) u := (hcont_K.integral_hasStrictDerivAt 0 u).hasDerivAt
    have hF' : HasDerivAt F (-(ζ * K u) * F u) u :=
      ((hΦ'.const_mul (-ζ)).exp).congr_deriv (by ring)
    have hI' := (hcont_K2F.integral_hasStrictDerivAt 0 u).hasDerivAt
    exact (((hK' u hu).mul hF').add hI').congr_deriv (by ring)
  have hK'_nn : ∀ u ∈ Set.Ioi (0 : ℝ), 0 ≤ K' u * F u := fun u hu ↦
    mul_nonneg (by rw [← (hK' u hu).deriv]; exact hK.monotone.deriv_nonneg) (Real.exp_pos _).le
  have hKF_lim : Tendsto (fun u : ℝ ↦ K u * F u) atTop (𝓝 0) := by
    have hK1 : 0 < K 1 := hK.pos_of_pos zero_lt_one
    have hpow : Tendsto (fun u : ℝ ↦ -(ζ * K 1) * u + ζ * K 1) atTop atBot := by
      simpa [neg_mul] using (tendsto_neg_atTop_atBot.comp
        (tendsto_id.const_mul_atTop (mul_pos hζ hK1))).atBot_add (tendsto_const_nhds (x := ζ * K 1))
    refine squeeze_zero' (Eventually.of_forall fun u ↦ mul_nonneg (hK.nonneg u) (Real.exp_pos _).le)
      ?_ (Real.tendsto_exp_atBot.comp hpow)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
    have hlin := mul_le_mul_of_nonneg_left (kernel_integral_ge_linear hK hu) hζ.le
    exact (mul_le_of_le_one_left (Real.exp_pos _).le (hK.le_one u)).trans
      (Real.exp_le_exp.mpr (by dsimp [F, Φ]; linarith))
  have hG_lim : Tendsto G atTop (𝓝 (∫ t in Set.Ioi (0 : ℝ), ζ * (K t ^ 2 * F t))) := by
    simpa [G] using hKF_lim.add (intervalIntegral_tendsto_integral_Ioi 0 hint_K2F tendsto_id)
  have hint_H := MeasureTheory.integrableOn_Ioi_deriv_of_nonneg hG_cont0 hG_deriv hK'_nn hG_lim
  refine ⟨hint_H, ?_⟩
  rw [smallMFuncH_apply]
  have hFTC := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hG_cont0 hG_deriv hint_H hG_lim
  rw [show G 0 = 0 by simp [G, hK.eq_zero_of_nonpos le_rfl], sub_zero] at hFTC
  simpa [F, Φ, integral_const_mul] using hFTC

/-- Strict positivity of `smallMFuncH K' K ζ` for `0 < ζ` under `IsNormalizedKernel K` and
`∀ z > 0, HasDerivAt K (K' z) z`. -/
theorem smallMFuncH_pos {K K' : ℝ → ℝ} (hK : IsNormalizedKernel K)
    (hK' : ∀ z > 0, HasDerivAt K (K' z) z) {ζ : ℝ} (hζ : 0 < ζ) :
    0 < smallMFuncH K' K ζ := by
  have hK_norm := hK
  rw [(integrableOn_smallMFuncH_and_eq hK hK' hζ).2, mul_pos_iff_of_pos_left hζ]
  rw [isNormalizedKernel_iff] at hK
  have hint : IntegrableOn (fun u : ℝ ↦ K u ^ 2 * Real.exp (-ζ * ∫ z in (0 : ℝ)..u, K z))
      (Set.Ioi 0) :=
    (integrableOn_smallMFuncK hK_norm hζ).mono'
      ((((isCrossImmunityKernel_continuous_of_hasDerivAt hK hK').pow 2).mul
        (Real.continuous_exp.comp
          (continuous_const.mul (continuous_kernel_integral hK)))).aestronglyMeasurable)
      ((ae_restrict_mem measurableSet_Ioi).mono fun u _ ↦ by
        simp only [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
        exact mul_le_of_le_one_left (Real.exp_pos _).le (by nlinarith [hK.nonneg u, hK.le_one u]))
  have h1 : (0 : ℝ) < ∫ u in Set.Ioc (1 : ℝ) 2,
      K u ^ 2 * Real.exp (-ζ * ∫ z in (0 : ℝ)..u, K z) := by
    have hlow := MeasureTheory.setIntegral_ge_of_const_le_real measurableSet_Ioc
      measure_Ioc_lt_top.ne (c := K 1 ^ 2 * Real.exp (-ζ * 2)) (fun u hu ↦ by
        have hKsq : K 1 ^ 2 ≤ K u ^ 2 := by
          have := hK.monotone hu.1.le; nlinarith [hK.nonneg 1, hK.nonneg u]
        have h1' : ∫ z in (0 : ℝ)..u, K z ≤ ∫ _ in (0 : ℝ)..u, (1 : ℝ) :=
          intervalIntegral.integral_mono_on (by linarith [hu.1])
            (hK.monotone.intervalIntegrable (μ := volume)) intervalIntegrable_const
            fun z _ ↦ hK.le_one z
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero] at h1'
        exact mul_le_mul hKsq (Real.exp_le_exp.mpr (by nlinarith [h1'.trans hu.2]))
          (Real.exp_pos _).le (sq_nonneg _))
      (hint.mono_set ((Set.Ioc_subset_Ioi_self : Set.Ioc (1 : ℝ) 2 ⊆ Set.Ioi 1).trans
        (Set.Ioi_subset_Ioi zero_le_one)))
    rw [Real.volume_real_Ioc_of_le (by norm_num), show (2 : ℝ) - 1 = 1 by ring, mul_one] at hlow
    exact lt_of_lt_of_le (mul_pos (sq_pos_of_pos (hK.pos_of_pos zero_lt_one)) (Real.exp_pos _)) hlow
  exact lt_of_lt_of_le h1 (MeasureTheory.setIntegral_mono_set hint
    (ae_of_all _ fun _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
    ((Set.Ioc_subset_Ioi_self : Set.Ioc (1 : ℝ) 2 ⊆ Set.Ioi 1).trans
      (Set.Ioi_subset_Ioi zero_le_one)).eventuallySubset)

/-- Exact integral `∫ z in Ioi 0, z * (erfc (-z) - 2) = -1 / 4`. -/
theorem integral_Ioi_mul_erfc_neg_sub_two :
    ∫ z in Set.Ioi (0 : ℝ), z * (TauCeti.Real.erfc (-z) - 2) = -1 / 4 := by
  let F : ℝ → ℝ := fun z ↦
    (z ^ 2 / 2 - 1 / 4) * TauCeti.Real.erfc z - z / (2 * Real.sqrt Real.pi) * Real.exp (-z ^ 2)
  have hderiv : ∀ z ∈ Set.Ici (0 : ℝ), HasDerivAt F (z * TauCeti.Real.erfc z) z := fun z _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2 - 1 / 4) z z := by
      simpa using ((hasDerivAt_pow 2 z).div_const 2).sub_const (1 / 4 : ℝ)
    have hsq : HasDerivAt (fun t : ℝ ↦ -t ^ 2) (-2 * z) z :=
      ((hasDerivAt_pow 2 z).neg).congr_deriv (by norm_num)
    refine ((h1.mul (TauCeti.Real.hasDerivAt_erfc z)).sub
      (((hasDerivAt_id' z).div_const (2 * Real.sqrt Real.pi)).mul hsq.exp)).congr_deriv ?_
    field_simp [(Real.sqrt_ne_zero'.mpr Real.pi_pos)]; ring
  have htop : Tendsto F atTop (𝓝 0) := by
    have hsq : Tendsto (fun z : ℝ ↦ z ^ 2 * Real.exp (-z ^ 2)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
        (tendsto_pow_atTop (n := 2) (by norm_num))
    have hlin : Tendsto (fun z : ℝ ↦ z * Real.exp (-z ^ 2)) atTop (𝓝 0) :=
      squeeze_zero_norm' (eventually_ge_atTop (1 : ℝ) |>.mono fun z hz ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (by linarith) (Real.exp_pos _).le)]
        exact mul_le_mul_of_nonneg_right (by nlinarith) (Real.exp_pos _).le) hsq
    have h0 : Tendsto (fun z : ℝ ↦ Real.exp (-z ^ 2)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        (tendsto_pow_atTop (n := 2) (by norm_num)))
    have hsum : Tendsto (fun z : ℝ ↦ (z ^ 2 + z + 1) * Real.exp (-z ^ 2)) atTop (𝓝 0) := by
      simpa [add_mul, mul_add] using (hsq.add hlin).add h0
    refine squeeze_zero_norm' ?_
      (by simpa only [mul_zero] using hsum.const_mul (1 / Real.sqrt Real.pi + 1))
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with z hz1
    have h_erfc : TauCeti.Real.erfc z < Real.exp (-z ^ 2) / (Real.sqrt Real.pi * z) := by
      simpa [TauCeti.Real.erfcAsympSum_def] using
        TauCeti.Real.erfc_lt_erfcAsympSum_odd 0 (by linarith)
    have hpi : 1 ≤ Real.sqrt Real.pi := by
      simpa using Real.sqrt_le_sqrt (by linarith [Real.two_le_pi] : (1 : ℝ) ≤ Real.pi)
    have h1 : |z ^ 2 / 2 - 1 / 4| / (Real.sqrt Real.pi * z) ≤ z ^ 2 + 1 :=
      (div_le_self (by positivity) (by nlinarith)).trans (abs_le.mpr ⟨by nlinarith, by nlinarith⟩)
    have h2 : z / (2 * Real.sqrt Real.pi) ≤ z := div_le_self (by linarith) (by linarith)
    have h3 : |z ^ 2 / 2 - 1 / 4| / (Real.sqrt Real.pi * z) + z / (2 * Real.sqrt Real.pi) ≤
        (1 / Real.sqrt Real.pi + 1) * (z ^ 2 + z + 1) := by
      have : 0 ≤ 1 / Real.sqrt Real.pi := by positivity
      nlinarith [sq_nonneg z]
    rw [Real.norm_eq_abs]
    calc |F z| ≤ |z ^ 2 / 2 - 1 / 4| * TauCeti.Real.erfc z +
          z / (2 * Real.sqrt Real.pi) * Real.exp (-z ^ 2) := by
          refine (abs_sub _ _).trans_eq ?_
          rw [abs_mul, abs_of_pos (TauCeti.Real.erfc_pos z), abs_mul,
            abs_of_nonneg (by positivity : 0 ≤ z / (2 * Real.sqrt Real.pi)),
            abs_of_pos (Real.exp_pos _)]
      _ ≤ |z ^ 2 / 2 - 1 / 4| * (Real.exp (-z ^ 2) / (Real.sqrt Real.pi * z)) +
            z / (2 * Real.sqrt Real.pi) * Real.exp (-z ^ 2) := by gcongr
      _ = (|z ^ 2 / 2 - 1 / 4| / (Real.sqrt Real.pi * z) + z / (2 * Real.sqrt Real.pi)) *
            Real.exp (-z ^ 2) := by ring
      _ ≤ (1 / Real.sqrt Real.pi + 1) * ((z ^ 2 + z + 1) * Real.exp (-z ^ 2)) :=
          (mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le).trans_eq (by ring)
  have hint := MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' hderiv
    (fun z hz ↦ mul_nonneg (le_of_lt (Set.mem_Ioi.mp hz)) (TauCeti.Real.erfc_pos z).le) htop
  have hval := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htop
  rw [show F 0 = -1 / 4 by simp [F]; norm_num, zero_sub] at hval
  have heq : (fun z : ℝ ↦ z * (TauCeti.Real.erfc (-z) - 2)) =
      fun z ↦ -(z * TauCeti.Real.erfc z) := funext fun z ↦ by rw [TauCeti.Real.erfc_neg]; ring
  rw [heq, integral_neg, hval]; norm_num

/-- Small-`m` inner `erfc` cross-immunity integral asymptotic as `σ → 0⁺`:
`∫ u in Ioi 0, K u * (1 / 2 * erfc (-u / (σ √2)) - 1) ~ -(1 / 4) * σ ^ 2`. -/
theorem tendsto_integral_kernel_mul_erfc_neg_div {K : ℝ → ℝ} (hK : IsNormalizedKernel K) :
    Tendsto (fun σ : ℝ ↦
      (∫ u in Set.Ioi (0 : ℝ),
        K u * (1 / 2 * TauCeti.Real.erfc (-u / (σ * Real.sqrt 2)) - 1)) /
        (-(1 / 4 : ℝ) * σ ^ 2)) (𝓝[>] 0) (𝓝 1) := by
  rw [isNormalizedKernel_iff] at hK
  obtain ⟨M, _, hM⟩ := isCrossImmunityKernel_slope_bound hK
  have h_pos : ∀ᶠ σ : ℝ in 𝓝[>] 0, 0 < σ := self_mem_nhdsWithin
  let F : ℝ → ℝ → ℝ := fun σ z ↦
    -4 * (K (σ * Real.sqrt 2 * z) / (σ * Real.sqrt 2)) * (TauCeti.Real.erfc (-z) - 2)
  have hdom_erfc : IntegrableOn (fun z : ℝ ↦ z * TauCeti.Real.erfc z) (Set.Ioi 0) := by
    have hdom : IntegrableOn (fun z : ℝ ↦ (1 / Real.sqrt Real.pi) * Real.exp (-z ^ 2))
        (Set.Ioi 0) := by
      simpa [neg_one_mul] using ((integrable_exp_neg_mul_sq (b := 1) one_pos).const_mul
        (1 / Real.sqrt Real.pi)).integrableOn
    refine hdom.mono' ((continuous_id.mul TauCeti.Real.continuous_erfc).aestronglyMeasurable)
      ((ae_restrict_mem measurableSet_Ioi).mono fun z (hz : (0 : ℝ) < z) ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg hz.le (TauCeti.Real.erfc_pos z).le)]
    have h_lt : TauCeti.Real.erfc z < Real.exp (-z ^ 2) / (Real.sqrt Real.pi * z) := by
      simpa [TauCeti.Real.erfcAsympSum_def] using TauCeti.Real.erfc_lt_erfcAsympSum_odd 0 hz
    exact (mul_le_mul_of_nonneg_left h_lt.le hz.le).trans_eq
      (by field_simp [hz.ne', (Real.sqrt_ne_zero'.mpr Real.pi_pos)])
  have htend := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun z ↦ 4 * M * (z * TauCeti.Real.erfc z))
    (Eventually.of_forall fun σ ↦
      ((((hK.measurable.comp (measurable_const.mul measurable_id)).div_const _).const_mul _).mul
        ((TauCeti.Real.continuous_erfc.comp continuous_neg).sub
          continuous_const).measurable).aestronglyMeasurable)
    (h_pos.mono fun σ hσ ↦ (ae_restrict_mem measurableSet_Ioi).mono fun z (hz : (0 : ℝ) < z) ↦ by
      have hσ2 : 0 < σ * Real.sqrt 2 := mul_pos hσ (Real.sqrt_pos.mpr zero_lt_two)
      have h1 : K (σ * Real.sqrt 2 * z) / (σ * Real.sqrt 2) ≤ M * z :=
        (div_le_iff₀ hσ2).mpr ((hM (σ * Real.sqrt 2 * z) (mul_pos hσ2 hz)).trans_eq (by ring))
      rw [Real.norm_eq_abs]; dsimp [F]
      rw [show TauCeti.Real.erfc (-z) - 2 = -TauCeti.Real.erfc z by
          rw [TauCeti.Real.erfc_neg]; ring,
        show -4 * (K (σ * Real.sqrt 2 * z) / (σ * Real.sqrt 2)) * (-TauCeti.Real.erfc z) =
          4 * (K (σ * Real.sqrt 2 * z) / (σ * Real.sqrt 2)) * TauCeti.Real.erfc z by ring,
        abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num)
          (div_nonneg (hK.nonneg _) hσ2.le)) (TauCeti.Real.erfc_pos z).le)]
      nlinarith [TauCeti.Real.erfc_pos z])
    (hdom_erfc.const_mul (4 * M))
    ((ae_restrict_mem measurableSet_Ioi).mono fun z (hz : (0 : ℝ) < z) ↦ by
      have hK_slope := tendsto_kernel_div_nhdsGT_zero hK (Real.sqrt_pos.mpr zero_lt_two) hz
      simpa [F, mul_assoc] using (hK_slope.const_mul (-4)).mul_const (TauCeti.Real.erfc (-z) - 2))
  have hlim_val : ∫ z in Set.Ioi (0 : ℝ), 4 * (z * TauCeti.Real.erfc z) = 1 := by
    have h0 : ∫ z in Set.Ioi (0 : ℝ), z * TauCeti.Real.erfc z = 1 / 4 := by
      have h := integral_Ioi_mul_erfc_neg_sub_two
      have heq : (fun z : ℝ ↦ z * (TauCeti.Real.erfc (-z) - 2)) =
          fun z ↦ -(z * TauCeti.Real.erfc z) := funext fun z ↦ by rw [TauCeti.Real.erfc_neg]; ring
      rw [heq, integral_neg] at h; linarith
    rw [integral_const_mul, h0]; ring
  rw [hlim_val] at htend
  refine htend.congr' (h_pos.mono fun σ hσ ↦ ?_)
  have hσ2 : 0 < σ * Real.sqrt 2 := mul_pos hσ (Real.sqrt_pos.mpr zero_lt_two)
  have hsub := MeasureTheory.integral_comp_mul_left_Ioi
    (fun u : ℝ ↦ K u * (1 / 2 * TauCeti.Real.erfc (-u / (σ * Real.sqrt 2)) - 1)) 0 hσ2
  rw [mul_zero, smul_eq_mul] at hsub
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  calc ∫ z in Set.Ioi (0 : ℝ), F σ z
      = ∫ z in Set.Ioi (0 : ℝ), (-(1 / 4 : ℝ) * σ ^ 2)⁻¹ *
          ((σ * Real.sqrt 2) * (K (σ * Real.sqrt 2 * z) *
            (1 / 2 * TauCeti.Real.erfc (-(σ * Real.sqrt 2 * z) / (σ * Real.sqrt 2)) - 1))) :=
        setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ by
          dsimp [F]
          rw [show -(σ * Real.sqrt 2 * z) / (σ * Real.sqrt 2) = -z by field_simp [hσ2.ne']]
          field_simp [hσ.ne', hσ2.ne', (Real.sqrt_ne_zero'.mpr zero_lt_two)]
          rw [hsq2]; ring
    _ = (∫ u in Set.Ioi (0 : ℝ),
          K u * (1 / 2 * TauCeti.Real.erfc (-u / (σ * Real.sqrt 2)) - 1)) /
          (-(1 / 4 : ℝ) * σ ^ 2) := by
        rw [integral_const_mul, integral_const_mul, hsub, div_eq_inv_mul]
        field_simp [hσ2.ne', hσ.ne']

/-- Asymptotic equivalence form of `tendsto_integral_kernel_mul_erfc_neg_div`. -/
theorem isEquivalent_integral_kernel_mul_erfc_neg_div {K : ℝ → ℝ} (hK : IsNormalizedKernel K) :
    (fun σ : ℝ ↦ ∫ u in Set.Ioi (0 : ℝ),
      K u * (1 / 2 * TauCeti.Real.erfc (-u / (σ * Real.sqrt 2)) - 1))
      ~[𝓝[>] 0] (fun σ : ℝ ↦ -(1 / 4 : ℝ) * σ ^ 2) :=
  Asymptotics.isEquivalent_of_tendsto_one (tendsto_integral_kernel_mul_erfc_neg_div hK)

private lemma integrableOn_exp_neg_integral_div {K : ℝ → ℝ} (hK : IsNormalizedKernel K)
    {ζ : ℝ} (hζ : 0 < ζ) :
    IntegrableOn (fun u ↦ Real.exp (-∫ z in (0 : ℝ)..u, K (z / ζ))) (Set.Ioi 0) := by
  have hsub := (integrableOn_Ioi_comp_mul_left_iff
    (fun v ↦ Real.exp (-ζ * ∫ w in (0 : ℝ)..v, K w)) 0 (inv_pos.mpr hζ)).mpr
    (by simpa [mul_zero] using integrableOn_smallMFuncK hK hζ)
  refine hsub.congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
  have hdiv := intervalIntegral.integral_comp_div (f := K) (a := (0 : ℝ)) (b := u) hζ.ne'
  rw [zero_div, smul_eq_mul] at hdiv
  dsimp only; rw [inv_mul_eq_div, neg_mul, ← hdiv]

/-- Change of variables `ζ * smallMFuncK K ζ = ∫ u in Ioi 0, exp (-∫₀^u K (z / ζ) dz)`
for `0 < ζ`. -/
theorem mul_smallMFuncK_eq_integral_div (K : ℝ → ℝ) {ζ : ℝ} (hζ : 0 < ζ) :
    ζ * smallMFuncK K ζ =
      ∫ u in Set.Ioi (0 : ℝ), Real.exp (-∫ z in (0 : ℝ)..u, K (z / ζ)) := by
  rw [smallMFuncK_apply]
  have hsub := MeasureTheory.integral_comp_mul_left_Ioi
    (fun v : ℝ ↦ Real.exp (-ζ * ∫ w in (0 : ℝ)..v, K w)) 0 (inv_pos.mpr hζ)
  rw [mul_zero, inv_inv, smul_eq_mul] at hsub
  rw [← hsub]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
  have hdiv := intervalIntegral.integral_comp_div (f := K) (a := (0 : ℝ)) (b := u) hζ.ne'
  rw [zero_div, smul_eq_mul] at hdiv
  rw [inv_mul_eq_div, neg_mul, ← hdiv]

/-- Continuity of `ζ ↦ ζ * smallMFuncK K ζ` on `(0, ∞)` under `IsNormalizedKernel K`. -/
theorem continuousOn_mul_smallMFuncK {K : ℝ → ℝ} (hK : IsNormalizedKernel K) :
    ContinuousOn (fun ζ : ℝ ↦ ζ * smallMFuncK K ζ) (Set.Ioi 0) := by
  have hK_norm := hK
  rw [isNormalizedKernel_iff] at hK
  refine continuousOn_id.mul fun ζ₀ (hζ₀ : (0 : ℝ) < ζ₀) ↦ ?_
  let a : ℝ := ζ₀ / 2
  have ha : 0 < a := by positivity
  have hcont_at : ContinuousOn (fun ζ : ℝ ↦ smallMFuncK K ζ) (Set.Ioi a) := by
    simp only [smallMFuncK_def]
    refine MeasureTheory.continuousOn_of_dominated (μ := volume.restrict (Set.Ioi (0 : ℝ)))
      (bound := fun u : ℝ ↦ Real.exp (-a * ∫ z in (0 : ℝ)..u, K z))
      (fun _ _ ↦ (Real.continuous_exp.comp
        (continuous_const.mul (continuous_kernel_integral hK))).aestronglyMeasurable)
      (fun ζ (hζ : a < ζ) ↦ (ae_restrict_mem measurableSet_Ioi).mono fun u (hu : (0 : ℝ) < u) ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hζ.le)
          (intervalIntegral.integral_nonneg hu.le fun z _ ↦ hK.nonneg z)))
      (integrableOn_smallMFuncK hK_norm ha)
      ((ae_restrict_mem measurableSet_Ioi).mono fun u _ ↦
        (Real.continuous_exp.comp (continuous_id.neg.mul continuous_const)).continuousOn)
  exact (hcont_at.continuousAt (Ioi_mem_nhds (by dsimp [a]; linarith))).continuousWithinAt

/-- Strict monotonicity of `ζ ↦ ζ * smallMFuncK K ζ` on `(0, ∞)` under `IsNormalizedKernel K`. -/
theorem strictMonoOn_mul_smallMFuncK {K : ℝ → ℝ} (hK : IsNormalizedKernel K) :
    StrictMonoOn (fun ζ : ℝ ↦ ζ * smallMFuncK K ζ) (Set.Ioi 0) := by
  have hK_norm := hK
  rw [isNormalizedKernel_iff] at hK
  intro ζ₁ (hζ₁ : (0 : ℝ) < ζ₁) ζ₂ (hζ₂ : (0 : ℝ) < ζ₂) hζ
  dsimp only
  rw [mul_smallMFuncK_eq_integral_div K hζ₁, mul_smallMFuncK_eq_integral_div K hζ₂]
  let ε : ℝ := min (1 / 2) ((ζ₂ - ζ₁) / (2 * (ζ₂ + ζ₁)))
  have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos (sub_pos.mpr hζ) (by positivity))
  have hε_ineq : (1 + ε) / ζ₂ < (1 - ε) / ζ₁ := by
    rw [div_lt_div_iff₀ hζ₂ hζ₁]
    have hmul : ε * (ζ₂ + ζ₁) ≤ (ζ₂ - ζ₁) / 2 :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans_eq
        (by field_simp [(by linarith : ζ₂ + ζ₁ ≠ 0)])
    linarith
  obtain ⟨δ, hδ, hδ_prop⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (Metric.tendsto_nhds.mp hK.tendsto_slope ε hε_pos))
  let b : ℝ := ζ₁ * δ / 2
  have hb : 0 < b := by positivity
  let c : ℝ := (1 - ε) / ζ₁ - (1 + ε) / ζ₂
  have hc : 0 < c := sub_pos.mpr hε_ineq
  have hK_le : ∀ z : ℝ, K (z / ζ₂) ≤ K (z / ζ₁) := fun z ↦ by
    rcases le_or_gt z 0 with hz | hz
    · rw [hK.eq_zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hz hζ₂.le),
        hK.eq_zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hz hζ₁.le)]
    · exact hK.monotone (div_le_div_of_nonneg_left hz.le hζ₁ hζ.le)
  have hK_gap_z : ∀ z ∈ Set.Icc (0 : ℝ) b, c * z ≤ K (z / ζ₁) - K (z / ζ₂) := fun z hz ↦ by
    rcases hz.1.eq_or_lt with rfl | hz0
    · simp [hK.eq_zero_of_nonpos le_rfl]
    · have hz1 : z / ζ₁ < δ := (div_lt_iff₀ hζ₁).mpr (by dsimp [b] at hz; linarith [hz.2])
      have hz2 : z / ζ₂ < δ := (div_lt_div_of_pos_left hz0 hζ₁ hζ).trans hz1
      have h1 := abs_lt.mp (hδ_prop
        (by rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos hz0 hζ₁)]; exact hz1)
        (div_pos hz0 hζ₁))
      have h2 := abs_lt.mp (hδ_prop
        (by rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos hz0 hζ₂)]; exact hz2)
        (div_pos hz0 hζ₂))
      have hlow : (1 - ε) * (z / ζ₁) < K (z / ζ₁) :=
        (lt_div_iff₀ (div_pos hz0 hζ₁)).mp (by linarith [h1.1])
      have hhigh : K (z / ζ₂) < (1 + ε) * (z / ζ₂) :=
        (div_lt_iff₀ (div_pos hz0 hζ₂)).mp (by linarith [h2.2])
      dsimp [c]
      linarith [show ((1 - ε) / ζ₁ - (1 + ε) / ζ₂) * z =
        (1 - ε) * (z / ζ₁) - (1 + ε) * (z / ζ₂) by ring]
  let Φ₁ : ℝ → ℝ := fun u ↦ ∫ z in (0 : ℝ)..u, K (z / ζ₁)
  let Φ₂ : ℝ → ℝ := fun u ↦ ∫ z in (0 : ℝ)..u, K (z / ζ₂)
  have hK₁_int : ∀ x y : ℝ, IntervalIntegrable (fun z ↦ K (z / ζ₁)) volume x y := fun _ _ ↦
    (hK.monotone.comp fun _ _ h ↦ div_le_div_of_nonneg_right h hζ₁.le).intervalIntegrable
  have hK₂_int : ∀ x y : ℝ, IntervalIntegrable (fun z ↦ K (z / ζ₂)) volume x y := fun _ _ ↦
    (hK.monotone.comp fun _ _ h ↦ div_le_div_of_nonneg_right h hζ₂.le).intervalIntegrable
  have hΦ_le : ∀ u ≥ (0 : ℝ), Φ₂ u ≤ Φ₁ u := fun u hu ↦
    intervalIntegral.integral_mono_on hu (hK₂_int 0 u) (hK₁_int 0 u) fun z _ ↦ hK_le z
  let gap : ℝ := c * b ^ 2 / 2
  have hgap : 0 < gap := by positivity
  have hΦ_gap : ∀ u ≥ b, Φ₂ u + gap ≤ Φ₁ u := fun u hu ↦ by
    have hb_gap : gap ≤ Φ₁ b - Φ₂ b := by
      have hcz : ∫ z in (0 : ℝ)..b, c * z = gap := by
        rw [intervalIntegral.integral_const_mul, integral_id]; dsimp [gap]; ring
      rw [← hcz]; dsimp [Φ₁, Φ₂]
      rw [← intervalIntegral.integral_sub (hK₁_int 0 b) (hK₂_int 0 b)]
      exact intervalIntegral.integral_mono_on hb.le
        (intervalIntegrable_const.mul_continuousOn continuousOn_id)
        ((hK₁_int 0 b).sub (hK₂_int 0 b)) hK_gap_z
    have hbu : 0 ≤ (∫ z in b..u, K (z / ζ₁)) - ∫ z in b..u, K (z / ζ₂) := by
      rw [← intervalIntegral.integral_sub (hK₁_int b u) (hK₂_int b u)]
      exact intervalIntegral.integral_nonneg hu fun z _ ↦ sub_nonneg.mpr (hK_le z)
    have hs1 := (intervalIntegral.integral_add_adjacent_intervals (hK₁_int 0 b) (hK₁_int b u)).symm
    have hs2 := (intervalIntegral.integral_add_adjacent_intervals (hK₂_int 0 b) (hK₂_int b u)).symm
    dsimp [Φ₁, Φ₂] at hs1 hs2 ⊢; linarith
  have hint1 := integrableOn_exp_neg_integral_div hK_norm hζ₁
  have hint2 := integrableOn_exp_neg_integral_div hK_norm hζ₂
  have hsplit : ∀ {f : ℝ → ℝ}, IntegrableOn f (Set.Ioi 0) →
      ∫ u in Set.Ioi (0 : ℝ), f u =
        (∫ u in Set.Ioc (0 : ℝ) b, f u) + ∫ u in Set.Ioi b, f u := fun {f} hf ↦ by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hb.le, MeasureTheory.setIntegral_union
      Set.Ioc_disjoint_Ioi_same measurableSet_Ioi (hf.mono_set Set.Ioc_subset_Ioi_self)
      (hf.mono_set (Set.Ioi_subset_Ioi hb.le))]
  rw [hsplit hint1, hsplit hint2]
  have h1_le : ∫ u in Set.Ioc (0 : ℝ) b, Real.exp (-Φ₁ u) ≤
      ∫ u in Set.Ioc (0 : ℝ) b, Real.exp (-Φ₂ u) :=
    MeasureTheory.setIntegral_mono_on (hint1.mono_set Set.Ioc_subset_Ioi_self)
      (hint2.mono_set Set.Ioc_subset_Ioi_self) measurableSet_Ioc
      fun u hu ↦ Real.exp_le_exp.mpr (neg_le_neg (hΦ_le u hu.1.le))
  have h2_le : ∫ u in Set.Ioi b, Real.exp (-Φ₁ u) ≤
      Real.exp (-gap) * ∫ u in Set.Ioi b, Real.exp (-Φ₂ u) := by
    rw [← integral_const_mul]
    refine MeasureTheory.setIntegral_mono_on (hint1.mono_set (Set.Ioi_subset_Ioi hb.le))
      ((hint2.mono_set (Set.Ioi_subset_Ioi hb.le)).const_mul _) measurableSet_Ioi
      fun u (hu : b < u) ↦ ?_
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith [hΦ_gap u hu.le])
  have h2_pos : 0 < ∫ u in Set.Ioi b, Real.exp (-Φ₂ u) := by
    have hlow := MeasureTheory.setIntegral_ge_of_const_le_real measurableSet_Ioc
      measure_Ioc_lt_top.ne (c := Real.exp (-(b + 1))) (fun u hu ↦ Real.exp_le_exp.mpr (by
        have h1' : ∫ z in (0 : ℝ)..u, K (z / ζ₂) ≤ ∫ _ in (0 : ℝ)..u, (1 : ℝ) :=
          intervalIntegral.integral_mono_on (hb.le.trans hu.1.le) (hK₂_int 0 u)
            intervalIntegrable_const fun z _ ↦ hK.le_one _
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero] at h1'
        exact neg_le_neg (h1'.trans hu.2)))
      (hint2.mono_set ((Set.Ioc_subset_Ioi_self : Set.Ioc b (b + 1) ⊆ Set.Ioi b).trans
        (Set.Ioi_subset_Ioi hb.le)))
    rw [Real.volume_real_Ioc_of_le (by linarith), show b + 1 - b = 1 by ring, mul_one] at hlow
    have hle := MeasureTheory.setIntegral_mono_set (hint2.mono_set (Set.Ioi_subset_Ioi hb.le))
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
      (Set.Ioc_subset_Ioi_self : Set.Ioc b (b + 1) ⊆ Set.Ioi b).eventuallySubset
    exact lt_of_lt_of_le (lt_of_lt_of_le (Real.exp_pos _) hlow) hle
  linarith [mul_lt_of_lt_one_left h2_pos (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hgap))]

/-- Limit as `ζ → 0⁺`: `ζ * smallMFuncK K ζ → 1` under `IsNormalizedKernel K` and
`Tendsto K atTop (𝓝 1)`. -/
theorem tendsto_mul_smallMFuncK_nhdsGT_zero {K : ℝ → ℝ} (hK : IsNormalizedKernel K)
    (hK_top : Tendsto K atTop (𝓝 1)) :
    Tendsto (fun ζ : ℝ ↦ ζ * smallMFuncK K ζ) (𝓝[>] 0) (𝓝 1) := by
  have hK_norm := hK
  rw [isNormalizedKernel_iff] at hK
  have h_mem : ∀ᶠ ζ : ℝ in 𝓝[>] 0, ζ ∈ Set.Ioo (0 : ℝ) 1 :=
    inter_mem_nhdsWithin _ (Iio_mem_nhds zero_lt_one)
  have htend := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (F := fun ζ u ↦ Real.exp (-∫ z in (0 : ℝ)..u, K (z / ζ)))
    (fun u ↦ Real.exp (-∫ z in (0 : ℝ)..u, K z))
    (h_mem.mono fun ζ hζ ↦ (Real.continuous_exp.comp
      (intervalIntegral.continuous_primitive (fun _ _ ↦
        (hK.monotone.comp fun _ _ h ↦ div_le_div_of_nonneg_right h hζ.1.le).intervalIntegrable)
        0).neg).aestronglyMeasurable)
    (h_mem.mono fun ζ hζ ↦ (ae_restrict_mem measurableSet_Ioi).mono fun u (hu : (0 : ℝ) < u) ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      refine Real.exp_le_exp.mpr (neg_le_neg (intervalIntegral.integral_mono_on hu.le
        (hK.monotone.intervalIntegrable (μ := volume))
        (hK.monotone.comp fun _ _ h ↦ div_le_div_of_nonneg_right h hζ.1.le).intervalIntegrable
        fun z hz ↦ hK.monotone ((le_div_iff₀ hζ.1).mpr (mul_le_of_le_one_right hz.1 hζ.2.le)))))
    ((integrableOn_smallMFuncK hK_norm one_pos).congr_fun
      (fun u _ ↦ by simp) measurableSet_Ioi)
    ((ae_restrict_mem measurableSet_Ioi).mono fun u (hu : (0 : ℝ) < u) ↦ by
      have hint_K : Tendsto (fun ζ : ℝ ↦ ∫ z in (0 : ℝ)..u, K (z / ζ)) (𝓝[>] 0) (𝓝 u) := by
        have ht := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
          (F := fun ζ z ↦ K (z / ζ)) (μ := volume.restrict (Set.Ioc (0 : ℝ) u)) (fun _ ↦ (1 : ℝ))
          (h_mem.mono fun ζ _ ↦
            (hK.measurable.comp (measurable_id.div_const ζ)).aestronglyMeasurable)
          (h_mem.mono fun _ _ ↦ Eventually.of_forall fun z ↦ by
            simpa [Real.norm_of_nonneg (hK.nonneg _)] using hK.le_one _)
          (integrableOn_const (hs := (measure_Ioc_lt_top (μ := volume)).ne))
          ((ae_restrict_mem measurableSet_Ioc).mono fun z hz ↦
            hK_top.comp (Tendsto.const_mul_atTop hz.1 tendsto_inv_nhdsGT_zero))
        simp only [← intervalIntegral.integral_of_le hu.le] at ht
        simpa [intervalIntegral.integral_const, smul_eq_mul] using ht
      exact Real.continuous_exp.continuousAt.tendsto.comp hint_K.neg)
  have hval : ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) = 1 := by
    simpa [neg_one_mul] using (integral_exp_mul_Ioi (a := (-1 : ℝ)) (by norm_num) 0)
  rw [hval] at htend
  exact htend.congr' (h_mem.mono fun ζ hζ ↦ (mul_smallMFuncK_eq_integral_div K hζ.1).symm)

/-- Limit as `ζ → +∞`: `ζ * smallMFuncK K ζ → +∞` under `IsNormalizedKernel K`. -/
theorem tendsto_mul_smallMFuncK_atTop {K : ℝ → ℝ} (hK : IsNormalizedKernel K) :
    Tendsto (fun ζ : ℝ ↦ ζ * smallMFuncK K ζ) atTop atTop := by
  have hK_norm := hK
  rw [isNormalizedKernel_iff] at hK
  rw [Filter.tendsto_atTop_atTop]
  intro B
  let M : ℝ := max 1 (2 * B)
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hBM : B ≤ M / 2 := by linarith [le_max_right (1 : ℝ) (2 * B)]
  have hK_lim : Tendsto (fun ζ : ℝ ↦ K (M / ζ)) atTop (𝓝 0) := by
    have h0 := isCrossImmunityKernel_continuousAt_zero hK
    rw [ContinuousAt, hK.eq_zero_of_nonpos le_rfl] at h0
    exact h0.comp (tendsto_const_nhds.div_atTop tendsto_id)
  obtain ⟨ζ₀, hζ₀⟩ := Filter.eventually_atTop.mp
    (hK_lim.eventually (Iic_mem_nhds (div_pos (Real.log_pos one_lt_two) hM)))
  refine ⟨max 1 ζ₀, fun ζ hζ ↦ ?_⟩
  have hζ_pos : 0 < ζ := lt_of_lt_of_le zero_lt_one ((le_max_left 1 ζ₀).trans hζ)
  have hKM : K (M / ζ) ≤ Real.log 2 / M := hζ₀ ζ ((le_max_right 1 ζ₀).trans hζ)
  rw [mul_smallMFuncK_eq_integral_div K hζ_pos]
  have hint := integrableOn_exp_neg_integral_div hK_norm hζ_pos
  have hKζ : Monotone (fun z ↦ K (z / ζ)) :=
    hK.monotone.comp fun _ _ h ↦ div_le_div_of_nonneg_right h hζ_pos.le
  have hlow := MeasureTheory.setIntegral_ge_of_const_le_real measurableSet_Ioc
    measure_Ioc_lt_top.ne (c := (1 / 2 : ℝ)) (fun u hu ↦ by
      rw [show (1 / 2 : ℝ) = Real.exp (-Real.log 2) by
        rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num]
      refine Real.exp_le_exp.mpr (neg_le_neg ?_)
      have h1 : ∫ z in (0 : ℝ)..u, K (z / ζ) ≤ ∫ _ in (0 : ℝ)..u, K (u / ζ) :=
        intervalIntegral.integral_mono_on hu.1.le (hKζ.intervalIntegrable (μ := volume))
          intervalIntegrable_const fun z hz ↦
            hK.monotone (div_le_div_of_nonneg_right hz.2 hζ_pos.le)
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
      calc ∫ z in (0 : ℝ)..u, K (z / ζ)
          ≤ u * K (M / ζ) := h1.trans (mul_le_mul_of_nonneg_left (hK.monotone
            (div_le_div_of_nonneg_right hu.2 hζ_pos.le)) hu.1.le)
        _ ≤ M * (Real.log 2 / M) := mul_le_mul hu.2 hKM (hK.nonneg _) hM.le
        _ = Real.log 2 := mul_div_cancel₀ _ hM.ne')
    (hint.mono_set Set.Ioc_subset_Ioi_self)
  rw [Real.volume_real_Ioc_of_le hM.le, sub_zero] at hlow
  have hle := MeasureTheory.setIntegral_mono_set hint (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
    (Set.Ioc_subset_Ioi_self : Set.Ioc (0 : ℝ) M ⊆ Set.Ioi 0).eventuallySubset
  linarith [hBM, hlow, hle]

/-- Existence and uniqueness of `ζ_star > 0` solving the small-`m` nonlinear equation
`ζ * smallMFuncK K ζ = (R₀ - w) / (1 - w)`. -/
theorem existsUnique_smallMNonlinearEq {K : ℝ → ℝ} (hK : IsNormalizedKernel K)
    (hK_top : Tendsto K atTop (𝓝 1)) {R₀ w : ℝ} (hR₀ : 1 < R₀) (hw : w < 1) :
    ∃! ζ : ℝ, 0 < ζ ∧ ζ * smallMFuncK K ζ = (R₀ - w) / (1 - w) := by
  have hw' : 0 < 1 - w := sub_pos.mpr hw
  have hy : 1 < (R₀ - w) / (1 - w) := (one_lt_div hw').mpr (by linarith)
  obtain ⟨a, ha_lt, ha_pos⟩ :=
    (((tendsto_mul_smallMFuncK_nhdsGT_zero hK hK_top).eventually (gt_mem_nhds hy)).and
      self_mem_nhdsWithin).exists
  obtain ⟨b₀, hb₀⟩ := Filter.eventually_atTop.mp
    ((tendsto_mul_smallMFuncK_atTop hK).eventually (eventually_gt_atTop _))
  let b : ℝ := max a b₀
  have hIcc : Set.Icc a b ⊆ Set.Ioi 0 := fun x hx ↦ lt_of_lt_of_le ha_pos hx.1
  obtain ⟨ζ, hζ_mem, hζ_eq⟩ := intermediate_value_Icc (le_max_left a b₀)
    ((continuousOn_mul_smallMFuncK hK).mono hIcc) ⟨ha_lt.le, (hb₀ b (le_max_right a b₀)).le⟩
  refine ⟨ζ, ⟨hIcc hζ_mem, hζ_eq⟩, ?_⟩
  rintro ζ' ⟨hζ'_pos, hζ'_eq⟩
  exact (strictMonoOn_mul_smallMFuncK hK).injOn hζ'_pos (hIcc hζ_mem) (hζ'_eq.trans hζ_eq.symm)

/-! ### Leading-Order Small-`m` System (Eq. (27a)) -/

/-- Leading-order small-`m` traveling pulse speed `c_asy = 2 * ε * √(R₀ - 1)`. -/
noncomputable def smallMC (ε R₀ : ℝ) : ℝ :=
  2 * ε * Real.sqrt (R₀ - 1)

/-- Unfolding formula for `smallMC`. -/
theorem smallMC_def : smallMC = fun ε R₀ ↦ 2 * ε * Real.sqrt (R₀ - 1) := by rfl

/-- Pointwise evaluation formula for `smallMC`. -/
@[simp] theorem smallMC_apply (ε R₀ : ℝ) :
    smallMC ε R₀ = 2 * ε * Real.sqrt (R₀ - 1) := by rfl

/-- Leading-order small-`m` endemic infected proportion
`I_asy = 2 * ε * ζ_star * √(R₀ - 1) / R₀`. -/
noncomputable def smallMI (ε R₀ ζ_star : ℝ) : ℝ :=
  2 * ε * ζ_star * Real.sqrt (R₀ - 1) / R₀

/-- Unfolding formula for `smallMI`. -/
theorem smallMI_def :
    smallMI = fun ε R₀ ζ_star ↦ 2 * ε * ζ_star * Real.sqrt (R₀ - 1) / R₀ := by rfl

/-- Pointwise evaluation formula for `smallMI`. -/
@[simp] theorem smallMI_apply (ε R₀ ζ_star : ℝ) :
    smallMI ε R₀ ζ_star = 2 * ε * ζ_star * Real.sqrt (R₀ - 1) / R₀ := by rfl

/-- Leading-order small-`m` infected antigenic variance
`σ_asy² = 2 * ε * √(R₀ - 1) / ((1 - w) * ζ_star * H(ζ_star))`. -/
noncomputable def smallMSigmaSq (K' K : ℝ → ℝ) (ε R₀ w ζ_star : ℝ) : ℝ :=
  2 * ε * Real.sqrt (R₀ - 1) / ((1 - w) * ζ_star * smallMFuncH K' K ζ_star)

/-- Unfolding formula for `smallMSigmaSq`. -/
theorem smallMSigmaSq_def :
    smallMSigmaSq = fun K' K ε R₀ w ζ_star ↦
      2 * ε * Real.sqrt (R₀ - 1) / ((1 - w) * ζ_star * smallMFuncH K' K ζ_star) := by rfl

/-- Pointwise evaluation formula for `smallMSigmaSq`. -/
@[simp] theorem smallMSigmaSq_apply (K' K : ℝ → ℝ) (ε R₀ w ζ_star : ℝ) :
    smallMSigmaSq K' K ε R₀ w ζ_star =
      2 * ε * Real.sqrt (R₀ - 1) / ((1 - w) * ζ_star * smallMFuncH K' K ζ_star) := by rfl

/-- Positivity of `smallMC` when `0 < ε` and `1 < R₀`. -/
theorem smallMC_pos {ε R₀ : ℝ} (hε : 0 < ε) (hR₀ : 1 < R₀) : 0 < smallMC ε R₀ := by
  have : 0 < R₀ - 1 := sub_pos.mpr hR₀
  rw [smallMC_apply]; positivity

/-- Positivity of `smallMI` when `0 < ε`, `1 < R₀`, and `0 < ζ_star`. -/
theorem smallMI_pos {ε R₀ ζ_star : ℝ} (hε : 0 < ε) (hR₀ : 1 < R₀) (hζ : 0 < ζ_star) :
    0 < smallMI ε R₀ ζ_star := by
  have : 0 < R₀ - 1 := sub_pos.mpr hR₀
  rw [smallMI_apply]; positivity

/-- Positivity of `smallMSigmaSq` when `0 < ε`, `1 < R₀`, `w < 1`, and `0 < ζ_star`. -/
theorem smallMSigmaSq_pos {K K' : ℝ → ℝ} (hK : IsNormalizedKernel K)
    (hK' : ∀ z > 0, HasDerivAt K (K' z) z) {ε R₀ w ζ_star : ℝ}
    (hε : 0 < ε) (hR₀ : 1 < R₀) (hw : w < 1) (hζ : 0 < ζ_star) :
    0 < smallMSigmaSq K' K ε R₀ w ζ_star := by
  have h1 := sub_pos.mpr hR₀
  have h2 := sub_pos.mpr hw
  have h3 := smallMFuncH_pos hK hK' hζ
  rw [smallMSigmaSq_apply]; positivity

/-- Equivalence characterizing positive solutions `(I_asy, σ_asy²)` of the leading-order
small-`m` algebraic system given `ζ_star > 0` solving `ζ_star * smallMFuncK K ζ_star =
(R₀ - w) / (1 - w)`. -/
theorem solvesSmallMLeadingSystem_iff {K K' : ℝ → ℝ} (hK : IsNormalizedKernel K)
    (hK' : ∀ z > 0, HasDerivAt K (K' z) z) {ε R₀ w ζ_star I_asy σ_asySq : ℝ}
    (hε : 0 < ε) (hR₀ : 1 < R₀) (hw : w < 1) (hζ_pos : 0 < ζ_star)
    (hζ_eq : ζ_star * smallMFuncK K ζ_star = (R₀ - w) / (1 - w))
    (hI_pos : 0 < I_asy) :
    let c := smallMC ε R₀
    let ζ := R₀ * I_asy / c
    (ζ * smallMFuncK K ζ - (R₀ - w) / (1 - w) = 0 ∧
        (1 - w) * σ_asySq * ζ * smallMFuncH K' K ζ - c = 0) ↔
      I_asy = smallMI ε R₀ ζ_star ∧ σ_asySq = smallMSigmaSq K' K ε R₀ w ζ_star := by
  intro c ζ
  have hc_pos : 0 < c := smallMC_pos hε hR₀
  have hR₀_pos : 0 < R₀ := by linarith
  have hζ_I_pos : 0 < ζ := by dsimp [ζ]; positivity
  have h1w : 0 < 1 - w := sub_pos.mpr hw
  have hH_pos : 0 < smallMFuncH K' K ζ_star := smallMFuncH_pos hK hK' hζ_pos
  constructor
  · rintro ⟨h1, h2⟩
    have hζ_val : ζ * smallMFuncK K ζ = (R₀ - w) / (1 - w) := sub_eq_zero.mp h1
    have hζ_eq' : ζ = ζ_star :=
      (strictMonoOn_mul_smallMFuncK hK).injOn hζ_I_pos hζ_pos (hζ_val.trans hζ_eq.symm)
    have hI_eq : I_asy = smallMI ε R₀ ζ_star := by
      rw [smallMI_apply]
      calc I_asy = ζ * c / R₀ := by dsimp [ζ]; field_simp [hc_pos.ne', hR₀_pos.ne']
        _ = ζ_star * smallMC ε R₀ / R₀ := by rw [hζ_eq']
        _ = 2 * ε * ζ_star * Real.sqrt (R₀ - 1) / R₀ := by rw [smallMC_apply]; ring
    refine ⟨hI_eq, ?_⟩
    rw [hζ_eq', sub_eq_zero] at h2
    rw [smallMSigmaSq_apply, ← smallMC_apply ε R₀]
    change σ_asySq = c / ((1 - w) * ζ_star * smallMFuncH K' K ζ_star)
    have hden_ne : (1 - w) * ζ_star * smallMFuncH K' K ζ_star ≠ 0 := by positivity
    field_simp [hden_ne]; linarith
  · rintro ⟨rfl, rfl⟩
    have hζ_eq' : ζ = ζ_star := by
      dsimp [ζ, c]; rw [smallMI_apply, smallMC_apply]
      have hsq : Real.sqrt (R₀ - 1) ≠ 0 := Real.sqrt_ne_zero'.mpr (sub_pos.mpr hR₀)
      field_simp [hε.ne', hR₀_pos.ne', hsq]
    refine ⟨by rw [hζ_eq', hζ_eq, sub_self], ?_⟩
    rw [hζ_eq', smallMSigmaSq_apply, ← smallMC_apply ε R₀]
    have hden_ne : (1 - w) * ζ_star * smallMFuncH K' K ζ_star ≠ 0 := by positivity
    change (1 - w) * (c / ((1 - w) * ζ_star * smallMFuncH K' K ζ_star)) * ζ_star *
      smallMFuncH K' K ζ_star - c = 0
    field_simp [hden_ne]; ring

/-- Existence and uniqueness of `(I_asy, σ_asy²)` solving the leading-order small-`m` system
Eq. (27b) and `arxiv-submission-01.tex:792`. -/
theorem existsUnique_smallMLeadingSystem {K K' : ℝ → ℝ} (hK : IsNormalizedKernel K)
    (hK_top : Tendsto K atTop (𝓝 1)) (hK' : ∀ z > 0, HasDerivAt K (K' z) z)
    {ε R₀ w : ℝ} (hε : 0 < ε) (hR₀ : 1 < R₀) (hw : w < 1) :
    ∃! p : ℝ × ℝ, 0 < p.1 ∧ 0 < p.2 ∧
      let c := smallMC ε R₀
      let ζ := R₀ * p.1 / c
      ζ * smallMFuncK K ζ - (R₀ - w) / (1 - w) = 0 ∧
        (1 - w) * p.2 * ζ * smallMFuncH K' K ζ - c = 0 := by
  obtain ⟨ζ_star, ⟨hζ_pos, hζ_eq⟩, _⟩ := existsUnique_smallMNonlinearEq hK hK_top hR₀ hw
  have hI₀ : 0 < smallMI ε R₀ ζ_star := smallMI_pos hε hR₀ hζ_pos
  have hS₀ : 0 < smallMSigmaSq K' K ε R₀ w ζ_star :=
    smallMSigmaSq_pos hK hK' hε hR₀ hw hζ_pos
  refine ⟨(smallMI ε R₀ ζ_star, smallMSigmaSq K' K ε R₀ w ζ_star),
    ⟨hI₀, hS₀, (solvesSmallMLeadingSystem_iff hK hK' hε hR₀ hw hζ_pos hζ_eq hI₀).mpr ⟨rfl, rfl⟩⟩,
    ?_⟩
  rintro ⟨I_asy, σ_asySq⟩ ⟨hI, _, h1, h2⟩
  have h := (solvesSmallMLeadingSystem_iff hK hK' hε hR₀ hw hζ_pos hζ_eq hI).mp ⟨h1, h2⟩
  exact Prod.ext h.1 h.2

/-- Leading-order speed equivalence as `ε → 0⁺`: `asySpeed ε R₀ (smallMI ε R₀ ζ_star) /
smallMC ε R₀ → 1`. -/
theorem tendsto_asySpeed_smallMI_div_smallMC {R₀ ζ_star : ℝ} (hR₀ : 1 < R₀) :
    Tendsto (fun ε : ℝ ↦ asySpeed ε R₀ (smallMI ε R₀ ζ_star) / smallMC ε R₀) (𝓝[>] 0) (𝓝 1) := by
  have hR₀1 : 0 < R₀ - 1 := sub_pos.mpr hR₀
  have hR₀_pos : 0 < R₀ := by linarith
  have hsq : Real.sqrt (R₀ - 1) ≠ 0 := Real.sqrt_ne_zero'.mpr hR₀1
  have hlin : Tendsto (fun ε : ℝ ↦ R₀ * (1 - smallMI ε R₀ ζ_star) - 1) (𝓝[>] 0)
      (𝓝 (R₀ - 1)) := by
    have hI0 : Tendsto (fun ε : ℝ ↦ smallMI ε R₀ ζ_star) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous fun ε : ℝ ↦ smallMI ε R₀ ζ_star := by
        simp only [smallMI_def]; fun_prop
      simpa [smallMI_apply] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    convert ((tendsto_const_nhds (x := (1 : ℝ)).sub hI0).const_mul R₀).sub_const 1 using 2; ring
  have hroot : Tendsto (fun ε : ℝ ↦ Real.sqrt (R₀ * (1 - smallMI ε R₀ ζ_star) - 1) /
      Real.sqrt (R₀ - 1)) (𝓝[>] 0) (𝓝 1) := by
    simpa [div_self hsq] using (hlin.sqrt.div_const (Real.sqrt (R₀ - 1)))
  refine hroot.congr' (eventually_of_mem self_mem_nhdsWithin fun ε (hε : (0 : ℝ) < ε) ↦ ?_)
  dsimp only
  rw [asySpeed_apply, minWaveSpeedBase_apply, smallMC_apply]
  field_simp [hε.ne', hsq]

end

end Papers.arxiv_2609_30515
