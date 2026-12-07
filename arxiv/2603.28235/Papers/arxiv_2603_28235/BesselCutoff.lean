module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. V. Ivanov, I. V. Korenev, "Quasi-local
   probability averaging in the context of cutoff regularization", arXiv:2603.28235 (v1),
   https://arxiv.org/abs/2603.28235. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.RadonTransform.BesselZero
public import PaperLib.Analysis.SpecialFunctions.CosineIntegral.Basic
public import PaperLib.Analysis.SpecialFunctions.SineIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2603_28235.Defs

import PaperLib.Analysis.Fourier.BesselHankel.Plancherel
import PaperLib.Analysis.Fourier.HankelTransform
import PaperLib.Analysis.SpecialFunctions.Bessel
import PaperLib.Analysis.SpecialFunctions.HankelLargeArg
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Two-Dimensional Mixed Bessel Cutoff Regularization and Step 1 of Lemma 1

Formalizes the two-dimensional setup and Step 1 of Lemma 1 from Section 4.3 (
`35-eng.tex` lines 640–756, Eqs. (43), (44), Eq. (45),
Eq. (46), Eq. (47), Eq. (48), Eq. (49), Eq. (50),
Eq. (51), Eq. (52), Eq. (53)) of A. V. Ivanov and I. V. Korenev,
*Quasi-local probability averaging in the context of cutoff regularization*
(`arXiv:2603.28235v1`), under standard Lean axioms.

## Main declarations

* `integral_inv_sqrt_mul_one_sub_eq_two_arcsin`, `sphereKernelGap_two_eq_arcsin`: incomplete-beta
  `arcsin` representation of `g_2(r, s, t)`.
* `integral_besselJ_one`, `abs_besselJ_zero_sub_one_le`, `fourier_ball_2D`: elementary `J_0, J_1`
  identities and the two-dimensional Fourier transform of the unit ball.
* `kappa2D`, `mixedKernel2D`, `upsilon2D`, `upsilonHat`, `upsilonHatInf`, `theta2D`,
  `theta2DPart1`, `theta2DPart2`, `theta2DPart3`, `integral_mixedKernel2D`,
  `upsilon2D_eq_upsilonHat`, `integrableOn_theta2D_integrand`, `integral_upsilon2D_eq_theta2D`,
  `theta2D_eq_add`: mixed-cutoff kernel, radial Fourier transform, limit profile, and `θ_j^α`.
* `siTail`, `abs_cosineIntegral_le_two_div`, `exists_besselJ_asymptotic_zero_one`,
  `tendsto_integral_besselJ_zero_mul_one`, `tendsto_integral_besselJ_zero_mul_one_tail`,
  `lemma_1_step1`: Hankel asymptotic for `J_0, J_1`, Weber–Schafheitlin integral via the 1D
  Hankel transform Plancherel isometry, and Step 1 bounds (Eq. (48), Eq. (49)).
-/

public section

noncomputable section

namespace Papers.arxiv_2603_28235

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace Real

/-! ### 1. Incomplete-beta `arcsin` formula for `g_2` -/

/-- Incomplete beta integral `∫_0^a p^(-1/2) (1 - p)^(-1/2) dp = 2 arcsin(√a)` (`a ∈ [0, 1]`). -/
theorem integral_inv_sqrt_mul_one_sub_eq_two_arcsin {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    ∫ p in (0 : ℝ)..a, p ^ (-(1 / 2 : ℝ)) * (1 - p) ^ (-(1 / 2 : ℝ)) =
      2 * Real.arcsin (√a) := by
  rcases ha0.eq_or_lt with rfl | ha_pos
  · simp
  have hderiv : ∀ p ∈ Ioo (0 : ℝ) a,
      HasDerivAt (fun x : ℝ ↦ 2 * Real.arcsin (√x))
        (p ^ (-(1 / 2 : ℝ)) * (1 - p) ^ (-(1 / 2 : ℝ))) p := fun p hp ↦ by
    have hp0 : 0 < p := hp.1
    have hp1 : p < 1 := lt_of_lt_of_le hp.2 ha1
    have hsp_lt : √p < 1 := (Real.sqrt_lt' one_pos).mpr (by simpa using hp1)
    have h1p : 0 < 1 - p := sub_pos.mpr hp1
    have hcomp := (Real.hasDerivAt_arcsin (by linarith [Real.sqrt_nonneg p]) hsp_lt.ne).comp p
      (Real.hasDerivAt_sqrt hp0.ne')
    refine (hcomp.const_mul 2).congr_deriv ?_
    rw [Real.sq_sqrt hp0.le, Real.rpow_neg hp0.le, Real.rpow_neg h1p.le,
      ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    field_simp [(Real.sqrt_pos.mpr hp0).ne', (Real.sqrt_pos.mpr h1p).ne']
  have hint : IntervalIntegrable
      (fun p : ℝ ↦ p ^ (-(1 / 2 : ℝ)) * (1 - p) ^ (-(1 / 2 : ℝ))) volume 0 a := by
    simpa only [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num] using
      TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow (a := 1 / 2) (b := 1 / 2)
        (by norm_num) (by norm_num) (u := 0) (v := a) ⟨le_rfl, zero_le_one⟩ ⟨ha_pos.le, ha1⟩
  have hcont : Continuous (fun x : ℝ ↦ 2 * Real.arcsin (√x)) :=
    continuous_const.mul (Real.continuous_arcsin.comp Real.continuous_sqrt)
  have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto ha_pos
    hderiv hint
    (by simpa [Real.arcsin_zero] using
      (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds)
    ((hcont.continuousAt (x := a)).tendsto.mono_left nhdsWithin_le_nhds)
  simpa only [sub_zero] using hsub

/-- Two-dimensional remainder kernel formula (Eqs. (43), (44)):
`g_2(r, s, t) = π⁻² ∫_r^{t+s} u⁻¹ arcsin(√((u² - (t - s)²) / (4 t s))) du`. -/
theorem sphereKernelGap_two_eq_arcsin {r s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hr1 : |t - s| ≤ r) (hr2 : r ≤ t + s) :
    sphereKernelGap 2 r s t =
      (Real.pi ^ 2)⁻¹ *
        ∫ u in r..(t + s), u⁻¹ * Real.arcsin (√((u ^ 2 - (t - s) ^ 2) / (4 * t * s))) := by
  rw [sphereKernelGap_of_two_le (by decide)]
  simp only [Nat.cast_ofNat, sub_self, Real.rpow_zero, one_mul,
    show (2 : ℕ) - 1 = 1 from rfl, sphereArea_one, sphereArea_two]
  have hinner : ∀ u ∈ uIcc r (t + s),
      u ^ (1 - (2 : ℝ)) *
        ∫ p in (0 : ℝ)..((u ^ 2 - (t - s) ^ 2) / (4 * t * s)),
          p ^ (((2 : ℝ) - 3) / 2) * (1 - p) ^ (((2 : ℝ) - 3) / 2) =
      2 * (u⁻¹ * Real.arcsin (√((u ^ 2 - (t - s) ^ 2) / (4 * t * s)))) := fun u hu ↦ by
    rw [uIcc_of_le hr2] at hu
    have hu0 : 0 ≤ u := (abs_nonneg (t - s)).trans (hr1.trans hu.1)
    have hlow : (t - s) ^ 2 ≤ u ^ 2 := by
      have h1 : |t - s| ≤ u := hr1.trans hu.1
      nlinarith [sq_abs (t - s), abs_nonneg (t - s)]
    have hhi : u ^ 2 ≤ (t + s) ^ 2 := by nlinarith [hu.2]
    have hden : 0 < 4 * t * s := by positivity
    rw [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one,
      show ((2 : ℝ) - 3) / 2 = -(1 / 2 : ℝ) by norm_num,
      integral_inv_sqrt_mul_one_sub_eq_two_arcsin
        (div_nonneg (sub_nonneg.mpr hlow) hden.le) ((div_le_one hden).mpr (by linarith))]
    ring
  rw [intervalIntegral.integral_congr hinner, intervalIntegral.integral_const_mul]
  field_simp [Real.pi_ne_zero]

/-! ### 2. Two-dimensional Fourier transform of the unit ball -/

private lemma continuous_besselJ_zero : Continuous (Real.besselJ 0) :=
  by simpa using Real.continuous_besselJ_natCast 0

private lemma continuous_besselJ_one : Continuous (Real.besselJ 1) :=
  by simpa using Real.continuous_besselJ_natCast 1

private lemma abs_besselJ_zero_le_one (x : ℝ) : |Real.besselJ 0 x| ≤ 1 :=
  by simpa using Real.abs_besselJ_natCast_le_one 0 x

private lemma abs_besselJ_one_le_one (x : ℝ) : |Real.besselJ 1 x| ≤ 1 :=
  by simpa using Real.abs_besselJ_natCast_le_one 1 x

private lemma continuous_besselJ_prod (t : ℝ) :
    Continuous (fun s : ℝ ↦ Real.besselJ 0 (s * t) * Real.besselJ 1 s) :=
  (continuous_besselJ_zero.comp (continuous_id.mul continuous_const)).mul continuous_besselJ_one

private lemma sqrt_two_div_pi_mul {r : ℝ} (hr : 0 < r) :
    √(2 / (Real.pi * r)) = √(2 / Real.pi) * r ^ (-(1 / 2 : ℝ)) := by
  rw [show 2 / (Real.pi * r) = (2 / Real.pi) * r⁻¹ by ring, Real.sqrt_mul (by positivity),
    Real.sqrt_inv, Real.rpow_neg hr.le, Real.sqrt_eq_rpow r]

private lemma exists_polarVec2D (x : EuclideanSpace ℝ (Fin 2)) :
    ∃ φ : ℝ, x = polarVec2D ‖x‖ φ := by
  let z : ℂ := (x 0 : ℂ) + Complex.I * (x 1 : ℂ)
  have hnorm : ‖z‖ = ‖x‖ := by
    rw [Complex.norm_def, Complex.normSq_apply, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [z, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
      Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, add_zero, Complex.add_im,
      Complex.mul_im, one_mul, zero_add, Real.norm_eq_abs, sq_abs]
    congr 1; ring
  refine ⟨z.arg, ?_⟩
  have hpolar := Complex.norm_mul_exp_arg_mul_I z
  rw [hnorm] at hpolar
  ext i; fin_cases i
  · have hre := congrArg Complex.re hpolar.symm
    simpa [z, polarVec2D_apply_zero, Complex.exp_ofReal_mul_I_re] using hre
  · have him := congrArg Complex.im hpolar.symm
    simpa [z, polarVec2D_apply_one, Complex.exp_ofReal_mul_I_im] using him

private lemma integral_exp_I_inner_polar {k : EuclideanSpace ℝ (Fin 2)} {φ r : ℝ}
    (hk : k = polarVec2D ‖k‖ φ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (⟪k, polarVec2D r θ⟫_ℝ : ℂ)) =
      2 * (Real.pi : ℂ) * (Real.besselJ 0 (r * ‖k‖) : ℂ) := by
  have hcongr : ∀ θ ∈ uIcc (0 : ℝ) (2 * Real.pi),
      Complex.exp (Complex.I * (⟪k, polarVec2D r θ⟫_ℝ : ℂ)) =
        Complex.exp (Complex.I * ((r * ‖k‖ : ℝ) : ℂ) * Real.cos (θ - φ)) := fun θ _ ↦ by
    conv_lhs => rw [hk, real_inner_comm, inner_polarVec2D]
    congr 1; push_cast; ring
  rw [intervalIntegral.integral_congr hcongr, Real.integral_exp_I_mul_cos_sub]

private lemma integral_mul_besselJ_zero (a : ℝ) {c : ℝ} (hc : c ≠ 0) :
    ∫ t in (0 : ℝ)..a, t * Real.besselJ 0 (t * c) = a * Real.besselJ 1 (a * c) / c := by
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) a,
      HasDerivAt (fun u : ℝ ↦ u * Real.besselJ 1 (u * c) / c)
        (t * Real.besselJ 0 (t * c)) t := fun t _ ↦ by
    have hcomp := (Real.hasDerivAt_mul_besselJ_one (t * c)).comp t
      (by simpa using (hasDerivAt_id t).mul_const c)
    rw [show (fun u : ℝ ↦ u * Real.besselJ 1 (u * c) / c) =
        fun u : ℝ ↦ ((u * c) * Real.besselJ 1 (u * c)) / c ^ 2 from funext fun u ↦ by
      field_simp [hc]]
    refine (hcomp.div_const (c ^ 2)).congr_deriv ?_; field_simp [hc]
  have hcont : Continuous (fun t : ℝ ↦ t * Real.besselJ 0 (t * c)) :=
    continuous_id.mul (continuous_besselJ_zero.comp (continuous_id.mul continuous_const))
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 a)

/-- Elementary antiderivative `∫_a^b J_1(s) ds = J_0(a) - J_0(b)`. -/
theorem integral_besselJ_one (a b : ℝ) :
    ∫ s in a..b, Real.besselJ 1 s = Real.besselJ 0 a - Real.besselJ 0 b := by
  have hderiv : ∀ s ∈ uIcc a b,
      HasDerivAt (fun u : ℝ ↦ -Real.besselJ 0 u) (Real.besselJ 1 s) s :=
    fun s _ ↦ (Real.hasDerivAt_besselJ_zero s).neg.congr_deriv (neg_neg _)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (continuous_besselJ_one.intervalIntegrable a b)]
  ring

/-- Lipschitz bound `|J_0(x) - 1| ≤ |x|` for every `x : ℝ`. -/
theorem abs_besselJ_zero_sub_one_le (x : ℝ) : |Real.besselJ 0 x - 1| ≤ |x| := by
  have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := Real.besselJ 0) (f' := fun t ↦ -Real.besselJ 1 t) (s := univ)
    (fun t _ ↦ (Real.hasDerivAt_besselJ_zero t).hasDerivWithinAt)
    (fun t _ ↦ by simpa only [Real.norm_eq_abs, abs_neg] using abs_besselJ_one_le_one t)
    convex_univ (mem_univ 0) (mem_univ x)
  simpa [Real.besselJ_zero_zero, Real.norm_eq_abs] using hm

/-- Two-dimensional Fourier transform of the unit ball (Eq. (46)): for `x ≠ 0`,
`(2π)⁻¹ ∫_{B_1} exp(i ⟨k, x⟩) dk = J_1(‖x‖) / ‖x‖`. -/
theorem fourier_ball_2D {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    (2 * (Real.pi : ℂ))⁻¹ *
        ∫ k in ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
          Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)) =
      ((Real.besselJ 1 ‖x‖ / ‖x‖ : ℝ) : ℂ) := by
  obtain ⟨φ, hφ⟩ := exists_polarVec2D x
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hint : Integrable ((ball (0 : EuclideanSpace ℝ (Fin 2)) 1).indicator
      (fun k ↦ Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)))) volume := by
    rw [integrable_indicator_iff measurableSet_ball]
    exact ((by fun_prop : Continuous fun k : EuclideanSpace ℝ (Fin 2) ↦
      Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ))).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)).mono_set ball_subset_closedBall
  rw [← integral_indicator measurableSet_ball, integral_eq_polar_euclideanFinTwo_zero_two_pi hint]
  have hrad : ∫ r in Ioi (0 : ℝ), r • ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (ball (0 : EuclideanSpace ℝ (Fin 2)) 1).indicator
          (fun k ↦ Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ))) (polarVec2D r θ) =
      ∫ r in Ioi (0 : ℝ), (Ioo (0 : ℝ) 1).indicator
        (fun t : ℝ ↦ (2 * (Real.pi : ℂ)) * ((t * Real.besselJ 0 (t * ‖x‖) : ℝ) : ℂ)) r := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
    by_cases hr1 : r < 1
    · rw [Set.indicator_of_mem (show r ∈ Ioo (0 : ℝ) 1 from ⟨hr, hr1⟩)]
      have hcongr : ∀ θ ∈ uIcc (0 : ℝ) (2 * Real.pi),
          (ball (0 : EuclideanSpace ℝ (Fin 2)) 1).indicator
            (fun k ↦ Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ))) (polarVec2D r θ) =
          Complex.exp (Complex.I * (⟪x, polarVec2D r θ⟫_ℝ : ℂ)) := fun θ _ ↦ by
        have hb : polarVec2D r θ ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
          rw [mem_ball_zero_iff, norm_polarVec2D_of_nonneg hr.le]; exact hr1
        rw [Set.indicator_of_mem hb, real_inner_comm]
      rw [intervalIntegral.integral_congr hcongr, integral_exp_I_inner_polar hφ,
        Complex.real_smul, Complex.ofReal_mul]; ring
    · rw [Set.indicator_of_notMem (show r ∉ Ioo (0 : ℝ) 1 from fun h ↦ hr1 h.2),
        intervalIntegral.integral_congr fun θ _ ↦ Set.indicator_of_notMem
          (by rw [mem_ball_zero_iff, norm_polarVec2D_of_nonneg hr.le]; exact hr1) _,
        intervalIntegral.integral_zero, smul_zero]
  rw [hrad, setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr Ioo_subset_Ioi_self,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
    integral_mul_besselJ_zero 1 hnx.ne', one_mul, one_mul]
  exact inv_mul_cancel_left₀
    (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) _

/-! ### 3. Mixed-cutoff 2D kernel and `θ_j^α` functionals -/

/-- Normalization factor `κ_α = 1 - J_0(α / 2)` for the 2D mixed cutoff kernel (Eq. (47)). -/
def kappa2D (α : ℝ) : ℝ := 1 - Real.besselJ 0 (α / 2)

/-- Defining equation for `kappa2D`. -/
theorem kappa2D_def (α : ℝ) : kappa2D α = 1 - Real.besselJ 0 (α / 2) := by rw [kappa2D]

private lemma besselJ_zero_lt_one_of_pos {r : ℝ} (hr : 0 < r) : Real.besselJ 0 r < 1 := by
  rw [show (0 : ℝ) = ((0 : ℤ) : ℝ) by norm_num, Real.besselJ_int_eq_integral]
  simp only [Int.cast_zero, zero_mul, sub_zero]
  have hlt : ∫ θ in (0 : ℝ)..Real.pi, (1 - Real.cos (r * Real.sin θ)) > 0 := by
    refine intervalIntegral.integral_pos Real.pi_pos (by fun_prop : Continuous fun θ ↦
        1 - Real.cos (r * Real.sin θ)).continuousOn
      (fun θ _ ↦ sub_nonneg.mpr (Real.cos_le_one _)) ?_
    let c : ℝ := min (r / 2) 1
    have hc_pos : 0 < c := lt_min (half_pos hr) zero_lt_one
    have hc_mem : c ∈ Icc (r * Real.sin 0) (r * Real.sin (Real.pi / 2)) := by
      rw [Real.sin_zero, mul_zero, Real.sin_pi_div_two, mul_one]
      exact ⟨hc_pos.le, min_le_of_left_le (by linarith)⟩
    obtain ⟨θ₀, hθ₀_mem, hθ₀_eq⟩ := intermediate_value_Icc Real.pi_div_two_pos.le
      (by fun_prop : Continuous fun θ : ℝ ↦ r * Real.sin θ).continuousOn hc_mem
    refine ⟨θ₀, ⟨hθ₀_mem.1, hθ₀_mem.2.trans (by linarith [Real.pi_pos])⟩, ?_⟩
    dsimp only at hθ₀_eq; rw [hθ₀_eq]
    have hcos_lt : Real.cos c < 1 := by
      simpa [Real.cos_zero] using Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
        ⟨hc_pos.le, ((min_le_right (r / 2) 1).trans_lt (by linarith [Real.two_le_pi])).le⟩ hc_pos
    linarith
  have hsub := intervalIntegral.integral_sub (μ := volume) (a := (0 : ℝ)) (b := Real.pi)
    (intervalIntegrable_const (c := (1 : ℝ)))
    ((by fun_prop : Continuous fun θ : ℝ ↦ Real.cos (r * Real.sin θ)).intervalIntegrable _ _)
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at hsub
  rw [inv_mul_lt_iff₀ Real.pi_pos, mul_one]; linarith

/-- Strict positivity `0 < κ_α` for every `α > 0`. -/
theorem kappa2D_pos {α : ℝ} (hα : 0 < α) : 0 < kappa2D α := by
  rw [kappa2D_def]; linarith [besselJ_zero_lt_one_of_pos (half_pos hα)]

/-- Global upper bound `κ_α ≤ 2` for every `α : ℝ`. -/
theorem kappa2D_le_two (α : ℝ) : kappa2D α ≤ 2 := by
  rw [kappa2D_def]; linarith [(abs_le.mp (abs_besselJ_zero_le_one (α / 2))).1]

/-- Mixed-cutoff 2D averaging kernel `ω_α(s) = (α / (2π κ_α)) (J_1(α s) / s) χ_{(0, 1/2)}(s)`
(Eq. (47)). -/
def mixedKernel2D (α s : ℝ) : ℝ :=
  radialDomain.indicator
    (fun u ↦ (α / (2 * Real.pi * kappa2D α)) * (Real.besselJ 1 (α * u) / u)) s

/-- Defining equation for `mixedKernel2D`. -/
theorem mixedKernel2D_def (α s : ℝ) :
    mixedKernel2D α s = radialDomain.indicator
      (fun u ↦ (α / (2 * Real.pi * kappa2D α)) * (Real.besselJ 1 (α * u) / u)) s := by
  rw [mixedKernel2D]

/-- Two-dimensional Fourier transform `υ_α(k) = ∫_{ℝ²} exp(i ⟨k, x⟩) ω_α(‖x‖) dx`. -/
def upsilon2D (α : ℝ) (k : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ∫ x : EuclideanSpace ℝ (Fin 2),
    Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)) * (mixedKernel2D α ‖x‖ : ℂ)

/-- Defining equation for `upsilon2D`. -/
theorem upsilon2D_def (α : ℝ) (k : EuclideanSpace ℝ (Fin 2)) :
    upsilon2D α k = ∫ x : EuclideanSpace ℝ (Fin 2),
      Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)) * (mixedKernel2D α ‖x‖ : ℂ) := by rw [upsilon2D]

/-- Scaled radial Fourier profile `υ̂(α, t) = κ_α⁻¹ ∫_0^{α/2} J_0(s t) J_1(s) ds`. -/
def upsilonHat (α t : ℝ) : ℝ :=
  (kappa2D α)⁻¹ * ∫ s in (0 : ℝ)..(α / 2), Real.besselJ 0 (s * t) * Real.besselJ 1 s

/-- Defining equation for `upsilonHat`. -/
theorem upsilonHat_def (α t : ℝ) :
    upsilonHat α t = (kappa2D α)⁻¹ *
      ∫ s in (0 : ℝ)..(α / 2), Real.besselJ 0 (s * t) * Real.besselJ 1 s := by rw [upsilonHat]

/-- Limiting profile `υ̂(+∞, t) = 1` for `t < 1`, `1/2` for `t = 1`, and `0` for `t > 1`. -/
def upsilonHatInf (t : ℝ) : ℝ := if t < 1 then 1 else if t = 1 then 1 / 2 else 0

/-- Defining equation for `upsilonHatInf`. -/
theorem upsilonHatInf_def (t : ℝ) :
    upsilonHatInf t = if t < 1 then 1 else if t = 1 then 1 / 2 else 0 := by rw [upsilonHatInf]

/-- Evaluation `upsilonHatInf t = 1` for `t < 1`. -/
@[simp]
theorem upsilonHatInf_of_lt_one {t : ℝ} (ht : t < 1) : upsilonHatInf t = 1 := by
  simp [upsilonHatInf_def, ht]

/-- Evaluation `upsilonHatInf 1 = 1 / 2`. -/
@[simp]
theorem upsilonHatInf_one : upsilonHatInf 1 = 1 / 2 := by rw [upsilonHatInf_def]; norm_num

/-- Evaluation `upsilonHatInf t = 0` for `1 < t`. -/
@[simp]
theorem upsilonHatInf_of_one_lt {t : ℝ} (ht : 1 < t) : upsilonHatInf t = 0 := by
  simp [upsilonHatInf_def, not_lt.mpr ht.le, ht.ne']

/-- Renormalization functional `θ_j^α = 2π ∫_0^∞ t⁻¹ (υ̂(α, t)^{2j+2} - υ̂(α, t)^{2j}) dt`. -/
def theta2D (j : ℕ) (α : ℝ) : ℝ :=
  2 * Real.pi *
    ∫ t in Ioi (0 : ℝ), t⁻¹ * (upsilonHat α t ^ (2 * j + 2) - upsilonHat α t ^ (2 * j))

/-- Defining equation for `theta2D`. -/
theorem theta2D_def (j : ℕ) (α : ℝ) :
    theta2D j α = 2 * Real.pi * ∫ t in Ioi (0 : ℝ),
      t⁻¹ * (upsilonHat α t ^ (2 * j + 2) - upsilonHat α t ^ (2 * j)) := by rw [theta2D]

/-- High-momentum part `θ_{j,1}^α = 2π ∫_1^∞ t⁻¹ (υ̂(α, t)^{2j+2} - υ̂(α, t)^{2j}) dt`. -/
def theta2DPart1 (j : ℕ) (α : ℝ) : ℝ :=
  2 * Real.pi *
    ∫ t in Ioi (1 : ℝ), t⁻¹ * (upsilonHat α t ^ (2 * j + 2) - upsilonHat α t ^ (2 * j))

/-- Defining equation for `theta2DPart1`. -/
theorem theta2DPart1_def (j : ℕ) (α : ℝ) :
    theta2DPart1 j α = 2 * Real.pi * ∫ t in Ioi (1 : ℝ),
      t⁻¹ * (upsilonHat α t ^ (2 * j + 2) - upsilonHat α t ^ (2 * j)) := by rw [theta2DPart1]

/-- Transition-zone part `θ_{j,2}^α = 2π ∫_{1/2}^1 t⁻¹ (υ̂(α, t)^{2j+2} - υ̂(α, t)^{2j}) dt`. -/
def theta2DPart2 (j : ℕ) (α : ℝ) : ℝ :=
  2 * Real.pi *
    ∫ t in (1 / 2 : ℝ)..1, t⁻¹ * (upsilonHat α t ^ (2 * j + 2) - upsilonHat α t ^ (2 * j))

/-- Defining equation for `theta2DPart2`. -/
theorem theta2DPart2_def (j : ℕ) (α : ℝ) :
    theta2DPart2 j α = 2 * Real.pi * ∫ t in (1 / 2 : ℝ)..1,
      t⁻¹ * (upsilonHat α t ^ (2 * j + 2) - upsilonHat α t ^ (2 * j)) := by rw [theta2DPart2]

/-- Low-momentum part `θ_{j,3}^α = 2π ∫_0^{1/2} t⁻¹ (υ̂(α, t)^{2j+2} - υ̂(α, t)^{2j}) dt`. -/
def theta2DPart3 (j : ℕ) (α : ℝ) : ℝ :=
  2 * Real.pi *
    ∫ t in (0 : ℝ)..(1 / 2), t⁻¹ * (upsilonHat α t ^ (2 * j + 2) - upsilonHat α t ^ (2 * j))

/-- Defining equation for `theta2DPart3`. -/
theorem theta2DPart3_def (j : ℕ) (α : ℝ) :
    theta2DPart3 j α = 2 * Real.pi * ∫ t in (0 : ℝ)..(1 / 2),
      t⁻¹ * (upsilonHat α t ^ (2 * j + 2) - upsilonHat α t ^ (2 * j)) := by rw [theta2DPart3]

private lemma radialDomain_eq_Ioo : radialDomain = Ioo (0 : ℝ) (1 / 2) := by
  ext t; simp [mem_radialDomain]

private lemma integrable_radial_2D {f : ℝ → ℝ} (hf : IntegrableOn (fun r ↦ r * f r) (Ioi 0)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ f ‖x‖) volume := by
  rw [integrable_polar_euclideanFinTwo_iff]
  have hc : IntegrableOn (fun p : ℝ × ℝ ↦ p.1 • f ‖polarVec2D p.1 p.2‖)
      (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) volume ↔
      IntegrableOn (fun p : ℝ × ℝ ↦ (p.1 * f p.1) * (1 : ℝ))
        (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) volume := by
    refine integrableOn_congr_fun_ae ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)] with p hp
    rw [norm_polarVec2D_of_nonneg hp.1.le, smul_eq_mul, mul_one]
  rw [hc, IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
  exact hf.mul_prod (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioo_lt_top.ne))

private lemma integral_radial_2D {f : ℝ → ℝ} (hf : IntegrableOn (fun r ↦ r * f r) (Ioi 0)) :
    ∫ x : EuclideanSpace ℝ (Fin 2), f ‖x‖ =
      2 * Real.pi * ∫ r in Ioi (0 : ℝ), r * f r := by
  rw [integral_eq_polar_euclideanFinTwo_zero_two_pi (integrable_radial_2D hf),
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
  rw [intervalIntegral.integral_congr fun θ _ ↦ by rw [norm_polarVec2D_of_nonneg hr.le],
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, smul_eq_mul]; ring

private lemma integrableOn_mul_mixedKernel2D (α : ℝ) :
    IntegrableOn (fun r : ℝ ↦ r * mixedKernel2D α r) (Ioi (0 : ℝ)) volume := by
  have hc : IntegrableOn (fun r : ℝ ↦ r * mixedKernel2D α r) (Ioi (0 : ℝ)) volume ↔
      IntegrableOn ((Ioo (0 : ℝ) (1 / 2)).indicator
        (fun u : ℝ ↦ (α / (2 * Real.pi * kappa2D α)) * Real.besselJ 1 (α * u)))
        (Ioi (0 : ℝ)) volume := by
    refine integrableOn_congr_fun_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
    rw [mixedKernel2D_def, radialDomain_eq_Ioo]
    by_cases hmem : r ∈ Ioo (0 : ℝ) (1 / 2)
    · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem]; field_simp [hr.ne']
    · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem, mul_zero]
  rw [hc, integrableOn_indicator_iff measurableSet_Ioo.nullMeasurableSet,
    inter_eq_left.mpr Ioo_subset_Ioi_self]
  exact (continuous_const.mul (continuous_besselJ_one.comp
    (continuous_const.mul continuous_id))).integrableOn_Icc.mono_set Ioo_subset_Icc_self

private lemma integrable_mixedKernel2D (α : ℝ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ mixedKernel2D α ‖x‖) volume :=
  integrable_radial_2D (integrableOn_mul_mixedKernel2D α)

/-- Normalization of the mixed-cutoff 2D kernel: `∫_{ℝ²} ω_α(‖x‖) dx = 1` for every `α > 0`. -/
theorem integral_mixedKernel2D {α : ℝ} (hα : 0 < α) :
    ∫ x : EuclideanSpace ℝ (Fin 2), mixedKernel2D α ‖x‖ = 1 := by
  rw [integral_radial_2D (integrableOn_mul_mixedKernel2D α)]
  have hrad : ∫ r in Ioi (0 : ℝ), r * mixedKernel2D α r =
      ∫ r in Ioi (0 : ℝ), (Ioo (0 : ℝ) (1 / 2)).indicator
        (fun u : ℝ ↦ (α / (2 * Real.pi * kappa2D α)) * Real.besselJ 1 (α * u)) r := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
    rw [mixedKernel2D_def, radialDomain_eq_Ioo]
    by_cases hmem : r ∈ Ioo (0 : ℝ) (1 / 2)
    · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem]; field_simp [hr.ne']
    · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem, mul_zero]
  rw [hrad, setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr Ioo_subset_Ioi_self,
    ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2),
    intervalIntegral.integral_const_mul]
  have hcomp := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 1 / 2)
    (Real.besselJ 1) hα.ne'
  simp only [mul_zero, smul_eq_mul, show α * (1 / 2 : ℝ) = α / 2 by ring] at hcomp
  rw [hcomp, integral_besselJ_one, Real.besselJ_zero_zero, ← kappa2D_def]
  field_simp [Real.pi_ne_zero, hα.ne', (kappa2D_pos hα).ne']

/-- Value `υ̂(α, 0) = 1` for every `α > 0`. -/
theorem upsilonHat_zero {α : ℝ} (hα : 0 < α) : upsilonHat α 0 = 1 := by
  rw [upsilonHat_def]
  simp only [mul_zero, Real.besselJ_zero_zero, one_mul, integral_besselJ_one, ← kappa2D_def]
  exact inv_mul_cancel₀ (kappa2D_pos hα).ne'

/-- Continuity of `t ↦ υ̂(α, t)` on `ℝ`. -/
theorem continuous_upsilonHat (α : ℝ) : Continuous (upsilonHat α) := by
  rw [show upsilonHat α = fun t ↦ (kappa2D α)⁻¹ *
      ∫ s in (0 : ℝ)..(α / 2), Real.besselJ 0 (s * t) * Real.besselJ 1 s from
    funext (upsilonHat_def α)]
  exact continuous_const.mul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun t s ↦ Real.besselJ 0 (s * t) * Real.besselJ 1 s)
      ((continuous_besselJ_zero.comp (continuous_snd.mul continuous_fst)).mul
        (continuous_besselJ_one.comp continuous_snd)) 0 (α / 2))

/-- Radial Fourier transform identity: `υ_α(k) = υ̂(α, ‖k‖ / α)` for `α > 0`, `k ∈ ℝ²`. -/
theorem upsilon2D_eq_upsilonHat {α : ℝ} (hα : 0 < α) (k : EuclideanSpace ℝ (Fin 2)) :
    upsilon2D α k = (upsilonHat α (‖k‖ / α) : ℂ) := by
  obtain ⟨φ, hφ⟩ := exists_polarVec2D k
  have hint : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)) * (mixedKernel2D α ‖x‖ : ℂ)) volume := by
    refine Integrable.bdd_mul (c := 1)
      (Complex.ofRealCLM.integrable_comp (integrable_mixedKernel2D α))
      (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦
        Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ))).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [show Complex.I * (⟪k, x⟫_ℝ : ℂ) = ((⟪k, x⟫_ℝ : ℝ) : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I]
  rw [upsilon2D_def, integral_eq_polar_euclideanFinTwo_zero_two_pi hint]
  have hrad : ∫ r in Ioi (0 : ℝ), r • ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (Complex.I * (⟪k, polarVec2D r θ⟫_ℝ : ℂ)) *
          (mixedKernel2D α ‖polarVec2D r θ‖ : ℂ) =
      ∫ r in Ioi (0 : ℝ), (((Ioo (0 : ℝ) (1 / 2)).indicator
        (fun u : ℝ ↦ (α / kappa2D α) *
          (Real.besselJ 0 (u * ‖k‖) * Real.besselJ 1 (α * u))) r : ℝ) : ℂ) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
    have hang : ∫ θ in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (Complex.I * (⟪k, polarVec2D r θ⟫_ℝ : ℂ)) *
            (mixedKernel2D α ‖polarVec2D r θ‖ : ℂ) =
        (mixedKernel2D α r : ℂ) * (2 * (Real.pi : ℂ) * (Real.besselJ 0 (r * ‖k‖) : ℂ)) := by
      rw [intervalIntegral.integral_congr fun θ _ ↦ by
            rw [norm_polarVec2D_of_nonneg hr.le, mul_comm],
        intervalIntegral.integral_const_mul, integral_exp_I_inner_polar hφ]
    rw [hang, Complex.real_smul, mixedKernel2D_def, radialDomain_eq_Ioo]
    by_cases hmem : r ∈ Ioo (0 : ℝ) (1 / 2)
    · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem]; push_cast
      field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero,
        Complex.ofReal_ne_zero.mpr hr.ne', Complex.ofReal_ne_zero.mpr (kappa2D_pos hα).ne']
    · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem]; simp
  rw [hrad, integral_complex_ofReal, setIntegral_indicator measurableSet_Ioo,
    inter_eq_right.mpr Ioo_subset_Ioi_self, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2),
    intervalIntegral.integral_const_mul, upsilonHat_def]
  congr 1
  have hcomp := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 1 / 2)
    (fun s : ℝ ↦ Real.besselJ 0 (s * (‖k‖ / α)) * Real.besselJ 1 s) hα.ne'
  simp only [mul_zero, smul_eq_mul, show α * (1 / 2 : ℝ) = α / 2 by ring] at hcomp
  rw [intervalIntegral.integral_congr (fun u _ ↦ by
        rw [show u * ‖k‖ = α * u * (‖k‖ / α) by field_simp [hα.ne']]),
    hcomp, ← mul_assoc,
    show α / kappa2D α * α⁻¹ = (kappa2D α)⁻¹ by field_simp [hα.ne', (kappa2D_pos hα).ne']]

private lemma exists_abs_besselJ_zero_le_rpow_neg_half :
    ∃ M > (0 : ℝ), ∀ x > (0 : ℝ), |Real.besselJ 0 x| ≤ M * x ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨C, _, hbd⟩ := Real.exists_abs_besselJ_le_rpow_neg_half_of_hankel (ν := 0) (by norm_num)
  refine ⟨max C 1, by positivity, fun x hx ↦ ?_⟩
  rcases le_or_gt 1 x with hx1 | hx1
  · exact (hbd x hx1).trans
      (mul_le_mul_of_nonneg_right (le_max_left C 1) (Real.rpow_nonneg hx.le _))
  · have h1 : (1 : ℝ) ≤ x ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_neg hx.le]
      exact (one_le_inv₀ (Real.rpow_pos_of_pos hx _)).mpr
        (Real.rpow_le_one hx.le hx1.le (by norm_num))
    calc |Real.besselJ 0 x| ≤ 1 := abs_besselJ_zero_le_one x
      _ ≤ 1 * x ^ (-(1 / 2 : ℝ)) := by linarith
      _ ≤ max C 1 * x ^ (-(1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_right (le_max_right C 1) (Real.rpow_nonneg hx.le _)

/-- Integrability of the `θ_j^α` integrand `t⁻¹ (υ̂(α, t)^{2j+2} - υ̂(α, t)^{2j})` on `(0, ∞)`
for `1 ≤ j` and `0 < α`. -/
theorem integrableOn_theta2D_integrand {j : ℕ} (hj : 1 ≤ j) {α : ℝ} (hα : 0 < α) :
    IntegrableOn
      (fun t : ℝ ↦ t⁻¹ * (upsilonHat α t ^ (2 * j + 2) - upsilonHat α t ^ (2 * j)))
      (Ioi (0 : ℝ)) volume := by
  have hκ : 0 < kappa2D α := kappa2D_pos hα
  have hcont : ContinuousOn
      (fun t : ℝ ↦ t⁻¹ * (upsilonHat α t ^ (2 * j + 2) - upsilonHat α t ^ (2 * j)))
      (Ioi (0 : ℝ)) :=
    (continuousOn_inv₀.mono fun t (ht : t ∈ Ioi (0 : ℝ)) ↦ (mem_Ioi.mp ht).ne').mul
      (((continuous_upsilonHat α).pow _).sub ((continuous_upsilonHat α).pow _)).continuousOn
  set B : ℝ := (kappa2D α)⁻¹ * (α / 2)
  have hu_bdd : ∀ t : ℝ, |upsilonHat α t| ≤ B := fun t ↦ by
    rw [upsilonHat_def, abs_mul, abs_of_pos (inv_pos.mpr hκ)]
    refine mul_le_mul_of_nonneg_left ((intervalIntegral.abs_integral_le_integral_abs
      (by positivity)).trans ((intervalIntegral.integral_mono_on (by positivity)
      ((continuous_besselJ_prod t).abs.intervalIntegrable _ _) intervalIntegrable_const
      fun s _ ↦ ?_).trans_eq
      (by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]))) (by positivity)
    rw [abs_mul]
    nlinarith [abs_besselJ_zero_le_one (s * t), abs_besselJ_one_le_one s,
      abs_nonneg (Real.besselJ 0 (s * t)), abs_nonneg (Real.besselJ 1 s)]
  have hu_lip : ∀ t : ℝ, 0 ≤ t → |upsilonHat α t - 1| ≤ (kappa2D α)⁻¹ * (α ^ 2 / 8) * t :=
      fun t ht ↦ by
    rw [← upsilonHat_zero hα, upsilonHat_def, upsilonHat_def, ← mul_sub,
      ← intervalIntegral.integral_sub (μ := volume)
        ((continuous_besselJ_prod t).intervalIntegrable 0 (α / 2))
        ((continuous_besselJ_prod 0).intervalIntegrable 0 (α / 2)),
      abs_mul, abs_of_pos (inv_pos.mpr hκ)]
    have hi1 : IntervalIntegrable
        (fun s : ℝ ↦ |Real.besselJ 0 (s * t) * Real.besselJ 1 s -
          Real.besselJ 0 (s * 0) * Real.besselJ 1 s|) volume 0 (α / 2) :=
      (((continuous_besselJ_prod t).sub
        (continuous_besselJ_prod 0)).abs).intervalIntegrable 0 (α / 2)
    have hint_le : |∫ s in (0 : ℝ)..(α / 2),
          (Real.besselJ 0 (s * t) * Real.besselJ 1 s -
            Real.besselJ 0 (s * 0) * Real.besselJ 1 s)| ≤ (α ^ 2 / 8) * t := by
      refine (intervalIntegral.abs_integral_le_integral_abs (by positivity)).trans ?_
      refine (intervalIntegral.integral_mono_on (by positivity) hi1
        ((by fun_prop : Continuous fun s : ℝ ↦ t * s).intervalIntegrable 0 (α / 2))
        fun s hs ↦ ?_).trans_eq
        (by rw [intervalIntegral.integral_const_mul, integral_id]; ring)
      rw [mul_zero, Real.besselJ_zero_zero, one_mul,
        show Real.besselJ 0 (s * t) * Real.besselJ 1 s - Real.besselJ 1 s =
          (Real.besselJ 0 (s * t) - 1) * Real.besselJ 1 s by ring, abs_mul]
      have h1 := abs_besselJ_zero_sub_one_le (s * t)
      rw [abs_of_nonneg (mul_nonneg hs.1 ht)] at h1
      exact (mul_le_mul h1 (abs_besselJ_one_le_one s) (abs_nonneg _)
        (mul_nonneg hs.1 ht)).trans_eq (by ring)
    exact (mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hκ.le)).trans_eq (by ring)
  have hint_01 : IntegrableOn
      (fun t : ℝ ↦ t⁻¹ * (upsilonHat α t ^ (2 * j + 2) - upsilonHat α t ^ (2 * j)))
      (Ioc (0 : ℝ) 1) volume := by
    set C0 : ℝ := B ^ (2 * j) * (B + 1) * ((kappa2D α)⁻¹ * (α ^ 2 / 8))
    refine (integrableOn_const (C := C0) (hs := measure_Ioc_lt_top.ne)).mono'
      ((hcont.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht0 : 0 < t := ht.1
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr ht0),
      show upsilonHat α t ^ (2 * j + 2) - upsilonHat α t ^ (2 * j) =
        upsilonHat α t ^ (2 * j) * (upsilonHat α t + 1) * (upsilonHat α t - 1) by ring,
      abs_mul, abs_mul, abs_pow]
    have hb1 : |upsilonHat α t| ^ (2 * j) ≤ B ^ (2 * j) :=
      pow_le_pow_left₀ (abs_nonneg _) (hu_bdd t) _
    have hb2 : |upsilonHat α t + 1| ≤ B + 1 :=
      (abs_add_le _ _).trans (by rw [abs_one]; linarith [hu_bdd t])
    have hb3 := hu_lip t ht0.le
    calc t⁻¹ * (|upsilonHat α t| ^ (2 * j) * |upsilonHat α t + 1| * |upsilonHat α t - 1|)
        ≤ t⁻¹ * (B ^ (2 * j) * (B + 1) * ((kappa2D α)⁻¹ * (α ^ 2 / 8) * t)) := by gcongr
      _ = C0 := by dsimp only [C0]; field_simp [ht0.ne']
  have hint_1inf : IntegrableOn
      (fun t : ℝ ↦ t⁻¹ * (upsilonHat α t ^ (2 * j + 2) - upsilonHat α t ^ (2 * j)))
      (Ioi (1 : ℝ)) volume := by
    obtain ⟨M, hM, hMb⟩ := exists_abs_besselJ_zero_le_rpow_neg_half
    set K : ℝ := (kappa2D α)⁻¹ * M * (2 * √(α / 2))
    have hu_dec : ∀ t : ℝ, 0 < t → |upsilonHat α t| ≤ K * t ^ (-(1 / 2 : ℝ)) := fun t ht ↦ by
      rw [upsilonHat_def, abs_mul, abs_of_pos (inv_pos.mpr hκ)]
      have hint_s : IntegrableOn (fun s : ℝ ↦ M * t ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ)))
          (Ioc 0 (α / 2)) volume :=
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).mp
          (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := α / 2)
            (by norm_num : (-1 : ℝ) < -(1 / 2)))).const_mul _
      have hle : |∫ s in (0 : ℝ)..(α / 2), Real.besselJ 0 (s * t) * Real.besselJ 1 s| ≤
          M * (2 * √(α / 2)) * t ^ (-(1 / 2 : ℝ)) := by
        refine (intervalIntegral.abs_integral_le_integral_abs (by positivity)).trans ?_
        rw [intervalIntegral.integral_of_le (by positivity)]
        refine (setIntegral_mono_on
          ((continuous_besselJ_prod t).abs.intervalIntegrable 0 (α / 2)).1
          hint_s measurableSet_Ioc fun s hs ↦ ?_).trans_eq ?_
        · rw [abs_mul]
          have h1 := hMb (s * t) (mul_pos hs.1 ht)
          rw [Real.mul_rpow hs.1.le ht.le] at h1
          exact (mul_le_mul h1 (abs_besselJ_one_le_one s) (abs_nonneg _)
            (mul_nonneg hM.le (mul_nonneg (Real.rpow_nonneg hs.1.le _)
              (Real.rpow_nonneg ht.le _)))).trans_eq (by ring)
        · rw [← intervalIntegral.integral_of_le (by positivity),
            intervalIntegral.integral_const_mul,
            integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2))),
            show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, Real.zero_rpow (by norm_num),
            sub_zero, ← Real.sqrt_eq_rpow]
          ring
      exact (mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hκ.le)).trans_eq (by dsimp [K]; ring)
    have hexp_lt : -((j : ℝ) + 1) < -1 := by
      have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
      linarith
    refine ((integrableOn_Ioi_rpow_of_lt hexp_lt zero_lt_one).const_mul
        (K ^ (2 * j) * (B ^ 2 + 1))).mono'
      ((hcont.mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
    have ht0 : 0 < t := zero_lt_one.trans ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr ht0),
      show upsilonHat α t ^ (2 * j + 2) - upsilonHat α t ^ (2 * j) =
        upsilonHat α t ^ (2 * j) * (upsilonHat α t ^ 2 - 1) by ring, abs_mul, abs_pow]
    have hpow : |upsilonHat α t| ^ (2 * j) ≤ K ^ (2 * j) * t ^ (-(j : ℝ)) :=
      (pow_le_pow_left₀ (abs_nonneg _) (hu_dec t ht0) _).trans_eq (by
        rw [mul_pow, ← Real.rpow_natCast (t ^ (-(1 / 2 : ℝ))), ← Real.rpow_mul ht0.le]
        congr 2; push_cast; ring)
    have hsq : |upsilonHat α t ^ 2 - 1| ≤ B ^ 2 + 1 :=
      (abs_sub _ _).trans (by rw [abs_pow, abs_one]; gcongr; exact hu_bdd t)
    have htr : t⁻¹ * t ^ (-(j : ℝ)) = t ^ (-((j : ℝ) + 1)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add ht0]; congr 1; ring
    calc t⁻¹ * (|upsilonHat α t| ^ (2 * j) * |upsilonHat α t ^ 2 - 1|)
        ≤ t⁻¹ * ((K ^ (2 * j) * t ^ (-(j : ℝ))) * (B ^ 2 + 1)) := by gcongr
      _ = K ^ (2 * j) * (B ^ 2 + 1) * t ^ (-((j : ℝ) + 1)) := by rw [← htr]; ring
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  exact hint_01.union hint_1inf

/-- Two-dimensional to one-dimensional scaling identity for `θ_j^α` (Eq. (45)). -/
theorem integral_upsilon2D_eq_theta2D {j : ℕ} (hj : 1 ≤ j) {α : ℝ} (hα : 0 < α) :
    ∫ k : EuclideanSpace ℝ (Fin 2),
        (‖k‖ ^ 2)⁻¹ * ((upsilon2D α k).re ^ (2 * j + 2) - (upsilon2D α k).re ^ (2 * j)) =
      theta2D j α := by
  let g : ℝ → ℝ := fun t ↦ t⁻¹ * (upsilonHat α t ^ (2 * j + 2) - upsilonHat α t ^ (2 * j))
  let f : ℝ → ℝ := fun r ↦
    (r ^ 2)⁻¹ * (upsilonHat α (r / α) ^ (2 * j + 2) - upsilonHat α (r / α) ^ (2 * j))
  have h1 : IntegrableOn (fun r : ℝ ↦ α⁻¹ * g (α⁻¹ * r)) (Ioi (0 : ℝ)) volume :=
    ((integrableOn_Ioi_comp_mul_left_iff g 0 (inv_pos.mpr hα)).mpr
      (by simpa only [mul_zero] using integrableOn_theta2D_integrand hj hα)).const_mul α⁻¹
  have hfg : EqOn (fun r ↦ r * f r) (fun r ↦ α⁻¹ * g (α⁻¹ * r)) (Ioi (0 : ℝ)) := fun r hr ↦ by
    dsimp only [f, g]
    rw [show α⁻¹ * r = r / α by ring, inv_div]; field_simp [hα.ne', (mem_Ioi.mp hr).ne']
  have hrf_int : IntegrableOn (fun r : ℝ ↦ r * f r) (Ioi (0 : ℝ)) volume :=
    h1.congr_fun (fun r hr ↦ (hfg hr).symm) measurableSet_Ioi
  have hrew : (fun k : EuclideanSpace ℝ (Fin 2) ↦
        (‖k‖ ^ 2)⁻¹ * ((upsilon2D α k).re ^ (2 * j + 2) - (upsilon2D α k).re ^ (2 * j))) =
      fun k ↦ f ‖k‖ := by
    ext k; dsimp only [f]; rw [upsilon2D_eq_upsilonHat hα, Complex.ofReal_re]
  rw [hrew, integral_radial_2D hrf_int, setIntegral_congr_fun measurableSet_Ioi hfg,
    integral_const_mul, integral_comp_mul_left_Ioi g 0 (inv_pos.mpr hα), mul_zero,
    inv_inv, smul_eq_mul, theta2D_def]
  dsimp only [g]; field_simp [hα.ne']

/-- Three-region decomposition `θ_j^α = θ_{j,1}^α + θ_{j,2}^α + θ_{j,3}^α` for `1 ≤ j` and
`0 < α`. -/
theorem theta2D_eq_add {j : ℕ} (hj : 1 ≤ j) {α : ℝ} (hα : 0 < α) :
    theta2D j α = theta2DPart1 j α + theta2DPart2 j α + theta2DPart3 j α := by
  let g : ℝ → ℝ := fun t ↦ t⁻¹ * (upsilonHat α t ^ (2 * j + 2) - upsilonHat α t ^ (2 * j))
  have hg : IntegrableOn g (Ioi (0 : ℝ)) volume := integrableOn_theta2D_integrand hj hα
  have h01 : IntegrableOn g (Ioc (0 : ℝ) 1) volume := hg.mono_set Ioc_subset_Ioi_self
  rw [theta2D_def, theta2DPart1_def, theta2DPart2_def, theta2DPart3_def]
  change 2 * Real.pi * ∫ t in Ioi (0 : ℝ), g t =
    2 * Real.pi * (∫ t in Ioi (1 : ℝ), g t) +
    2 * Real.pi * (∫ t in (1 / 2 : ℝ)..1, g t) +
    2 * Real.pi * (∫ t in (0 : ℝ)..(1 / 2), g t)
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi h01
      (hg.mono_set (Ioi_subset_Ioi zero_le_one)),
    ← Ioc_union_Ioc_eq_Ioc (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1),
    setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (h01.mono_set (Ioc_subset_Ioc_right (by norm_num)))
      (h01.mono_set (Ioc_subset_Ioc_left (by norm_num))),
    intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1),
    intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  ring

/-! ### 4. Sine-integral tail, Hankel asymptotic (Eq. (51)), and Weber–Schafheitlin integral -/

/-- Shifted sine integral `si(x) = Si(x) - π / 2` (Gradshteyn–Ryzhik convention). -/
def siTail (x : ℝ) : ℝ :=
  Real.sineIntegral x - Real.pi / 2

/-- Defining equation for `siTail`. -/
theorem siTail_def (x : ℝ) : siTail x = Real.sineIntegral x - Real.pi / 2 := by rw [siTail]

/-- Tail decay `|si(x)| ≤ 2 / x` for every `x > 0`. -/
theorem abs_siTail_le_two_div {x : ℝ} (hx : 0 < x) : |siTail x| ≤ 2 / x := by
  rw [siTail_def]; exact Real.abs_sineIntegral_sub_pi_div_two_le hx

/-- Global uniform bound `|si(x)| ≤ π + 2` for every `x : ℝ`. -/
theorem abs_siTail_le (x : ℝ) : |siTail x| ≤ Real.pi + 2 := by
  rw [siTail_def]
  have h := abs_sub (Real.sineIntegral x) (Real.pi / 2)
  rw [abs_of_pos Real.pi_div_two_pos] at h
  linarith [Real.abs_sineIntegral_le x]

/-- Continuity of `siTail` on `ℝ`. -/
theorem continuous_siTail : Continuous siTail := by
  rw [show siTail = fun x ↦ Real.sineIntegral x - Real.pi / 2 from funext siTail_def]
  exact Real.continuous_sineIntegral.sub continuous_const

/-- Tail decay `|ci(r)| ≤ 2 / r` for every `r ≥ 2`. -/
theorem abs_cosineIntegral_le_two_div {r : ℝ} (hr : 2 ≤ r) :
    |Real.cosineIntegral r| ≤ 2 / r := by
  have hr0 : 0 < r := by linarith
  have h1 : |Real.sin r / r| ≤ 1 / r := by
    rw [abs_div, abs_of_pos hr0]; exact div_le_div_of_nonneg_right (Real.abs_sin_le_one r) hr0.le
  have h2 : 2 / r ^ 2 ≤ 1 / r := by rw [div_le_div_iff₀ (pow_pos hr0 2) hr0]; nlinarith
  linarith [abs_sub_abs_le_abs_sub (Real.cosineIntegral r) (Real.sin r / r),
    Real.abs_cosineIntegral_sub_sin_div_le hr0, show 1 / r + 1 / r = 2 / r by ring]

private lemma exists_besselJ_hankel_one_order {ν : ℝ} (hν : -1 / 2 < ν) :
    ∃ C > (0 : ℝ), ∀ r ≥ (1 : ℝ),
      |Real.besselJ ν r - √(2 / (Real.pi * r)) * Real.cos (r - ν * Real.pi / 2 - Real.pi / 4)| ≤
        C * r ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨C₀, _, hbd⟩ := Real.exists_abs_besselJ_sub_hankelCosApprox_le hν 1
  set C : ℝ := C₀ + √(2 / Real.pi) * |Real.hankelCoeff ν 1| + 1
  refine ⟨C, by positivity, fun r hr ↦ ?_⟩
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have h1 := hbd r hr
  rw [Real.hankelCosApprox_def, Real.hankelEvenPoly_def, Real.hankelOddPoly_def,
    Real.hankelPhase_def] at h1
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, mul_zero, Real.hankelCoeff_zero,
    one_mul, inv_one, mul_one, zero_add, pow_one, Nat.cast_one] at h1
  set rem : ℝ := √(2 / (Real.pi * r)) *
    (Real.sin (r - ν * Real.pi / 2 - Real.pi / 4) * (Real.hankelCoeff ν 1 * r⁻¹))
  have hodd : |rem| ≤ √(2 / Real.pi) * |Real.hankelCoeff ν 1| * r ^ (-(3 / 2 : ℝ)) := by
    dsimp only [rem]
    rw [sqrt_two_div_pi_mul hr0, abs_mul, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos (Real.rpow_pos_of_pos hr0 _),
      abs_of_pos (inv_pos.mpr hr0)]
    calc √(2 / Real.pi) * r ^ (-(1 / 2 : ℝ)) *
            (|Real.sin (r - ν * Real.pi / 2 - Real.pi / 4)| * (|Real.hankelCoeff ν 1| * r⁻¹))
        ≤ √(2 / Real.pi) * r ^ (-(1 / 2 : ℝ)) * (1 * (|Real.hankelCoeff ν 1| * r⁻¹)) := by
          gcongr; exact Real.abs_sin_le_one _
      _ = √(2 / Real.pi) * |Real.hankelCoeff ν 1| * (r ^ (-(1 / 2 : ℝ)) * r⁻¹) := by ring
      _ = √(2 / Real.pi) * |Real.hankelCoeff ν 1| * r ^ (-(3 / 2 : ℝ)) := by
          rw [← Real.rpow_neg_one, ← Real.rpow_add hr0]; congr 2; norm_num
  have hpow : r ^ (-(2 + 1 / 2 : ℝ)) ≤ r ^ (-(3 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hr (by norm_num)
  have heq : Real.besselJ ν r -
      √(2 / (Real.pi * r)) * Real.cos (r - ν * Real.pi / 2 - Real.pi / 4) =
      (Real.besselJ ν r -
        √(2 / (Real.pi * r)) * (Real.cos (r - ν * Real.pi / 2 - Real.pi / 4) -
          Real.sin (r - ν * Real.pi / 2 - Real.pi / 4) * (Real.hankelCoeff ν 1 * r⁻¹))) +
      (-rem) := by dsimp only [rem]; ring
  have htri : |Real.besselJ ν r -
      √(2 / (Real.pi * r)) * Real.cos (r - ν * Real.pi / 2 - Real.pi / 4)| ≤
      |Real.besselJ ν r -
        √(2 / (Real.pi * r)) * (Real.cos (r - ν * Real.pi / 2 - Real.pi / 4) -
          Real.sin (r - ν * Real.pi / 2 - Real.pi / 4) * (Real.hankelCoeff ν 1 * r⁻¹))| +
      |rem| := by
    rw [heq]; exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
  have hnn : 0 ≤ r ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg hr0.le _
  have hC0 : C₀ * r ^ (-(2 + 1 / 2 : ℝ)) ≤ C₀ * r ^ (-(3 / 2 : ℝ)) := by gcongr
  dsimp only [C]; nlinarith

/-- Large-argument Hankel asymptotic expansion for `J_0` and `J_1` (Eq. (51)), together with
`|J_0(r)| ≤ r^(-1/2)` for `r > N₁`. -/
theorem exists_besselJ_asymptotic_zero_one :
    ∃ N₁ > (1 : ℝ), ∃ C₁ > (0 : ℝ), ∀ r > N₁,
      |Real.besselJ 0 r| ≤ r ^ (-(1 / 2 : ℝ)) ∧
      |Real.besselJ 0 r - √(2 / (Real.pi * r)) * Real.cos (r - Real.pi / 4)| ≤
        C₁ * r ^ (-(3 / 2 : ℝ)) ∧
      |Real.besselJ 1 r - √(2 / (Real.pi * r)) * Real.cos (r - 3 * Real.pi / 4)| ≤
        C₁ * r ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨C₀, hC₀, h0⟩ := exists_besselJ_hankel_one_order (ν := 0) (by norm_num)
  obtain ⟨C₁', _, h1⟩ := exists_besselJ_hankel_one_order (ν := 1) (by norm_num)
  set C₁ : ℝ := max C₀ C₁'
  have hC₁ : 0 < C₁ := lt_of_lt_of_le hC₀ (le_max_left _ _)
  have hsq_lt : √(2 / Real.pi) < 1 := by
    rw [Real.sqrt_lt' one_pos, one_pow, div_lt_one Real.pi_pos]; linarith [Real.pi_gt_three]
  set N₁ : ℝ := max 1 (C₁ / (1 - √(2 / Real.pi))) + 1
  refine ⟨N₁, by linarith [le_max_left 1 (C₁ / (1 - √(2 / Real.pi)))], C₁, hC₁, fun r hr ↦ ?_⟩
  have hr1 : 1 ≤ r := by linarith [le_max_left 1 (C₁ / (1 - √(2 / Real.pi)))]
  have hr0 : 0 < r := zero_lt_one.trans_le hr1
  have h0r : |Real.besselJ 0 r - √(2 / (Real.pi * r)) * Real.cos (r - Real.pi / 4)| ≤
      C₁ * r ^ (-(3 / 2 : ℝ)) := by
    simpa [sub_zero, zero_mul] using (h0 r hr1).trans
      (mul_le_mul_of_nonneg_right (le_max_left C₀ C₁') (Real.rpow_nonneg hr0.le _))
  have h1r : |Real.besselJ 1 r - √(2 / (Real.pi * r)) * Real.cos (r - 3 * Real.pi / 4)| ≤
      C₁ * r ^ (-(3 / 2 : ℝ)) := by
    have h1' := (h1 r hr1).trans
      (mul_le_mul_of_nonneg_right (le_max_right C₀ C₁') (Real.rpow_nonneg hr0.le _))
    rwa [show r - (1 : ℝ) * Real.pi / 2 - Real.pi / 4 = r - 3 * Real.pi / 4 by ring] at h1'
  have hJ0_le : |Real.besselJ 0 r| ≤ r ^ (-(1 / 2 : ℝ)) := by
    have hCr : C₁ / r ≤ 1 - √(2 / Real.pi) := (div_le_iff₀ hr0).mpr (by
      linarith [(div_lt_iff₀ (sub_pos.mpr hsq_lt)).mp
        (show C₁ / (1 - √(2 / Real.pi)) < r by
          linarith [le_max_right 1 (C₁ / (1 - √(2 / Real.pi)))])])
    have hr32 : r ^ (-(3 / 2 : ℝ)) = r⁻¹ * r ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hr0]; congr 1; norm_num
    have htri := abs_add_le (Real.besselJ 0 r - √(2 / (Real.pi * r)) * Real.cos (r - Real.pi / 4))
      (√(2 / (Real.pi * r)) * Real.cos (r - Real.pi / 4))
    rw [sub_add_cancel] at htri
    have hmain : |√(2 / (Real.pi * r)) * Real.cos (r - Real.pi / 4)| ≤
        √(2 / Real.pi) * r ^ (-(1 / 2 : ℝ)) := by
      rw [sqrt_two_div_pi_mul hr0, abs_mul,
        abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hr0.le _))]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
    calc |Real.besselJ 0 r|
        ≤ C₁ * r ^ (-(3 / 2 : ℝ)) + √(2 / Real.pi) * r ^ (-(1 / 2 : ℝ)) := by linarith
      _ = (C₁ / r + √(2 / Real.pi)) * r ^ (-(1 / 2 : ℝ)) := by rw [hr32, div_eq_mul_inv]; ring
      _ ≤ 1 * r ^ (-(1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hr0.le _)
      _ = r ^ (-(1 / 2 : ℝ)) := one_mul _
  exact ⟨hJ0_le, h0r, h1r⟩

private lemma two_mul_cos_sub_pi_div_four_mul_cos (s t : ℝ) :
    2 * Real.cos (s * t - Real.pi / 4) * Real.cos (s - 3 * Real.pi / 4) =
      Real.sin (s * (1 - t)) - Real.cos (s * (1 + t)) := by
  rw [Real.two_mul_cos_mul_cos,
    show s * t - Real.pi / 4 - (s - 3 * Real.pi / 4) = Real.pi / 2 - s * (1 - t) by ring,
    show s * t - Real.pi / 4 + (s - 3 * Real.pi / 4) = s * (1 + t) - Real.pi by ring,
    Real.cos_pi_div_two_sub, Real.cos_sub_pi]
  ring

private lemma tendsto_integral_sin_mul_div_atTop {a A : ℝ} (hA : 0 < A) :
    Tendsto (fun R : ℝ ↦ ∫ s in A..R, Real.sin (a * s) / s) atTop
      (𝓝 (if a = 0 then 0 else if 0 < a then -siTail (a * A) else siTail ((-a) * A))) := by
  by_cases ha0 : a = 0
  · subst ha0; simp
  simp only [ha0, ↓reduceIte]
  have hpos_case : ∀ c : ℝ, 0 < c →
      Tendsto (fun R : ℝ ↦ ∫ s in A..R, Real.sin (c * s) / s) atTop (𝓝 (-siTail (c * A))) := by
    intro c hc
    have hcomp : ∀ R : ℝ, A ≤ R →
        ∫ s in A..R, Real.sin (c * s) / s =
          Real.sineIntegral (c * R) - Real.sineIntegral (c * A) := fun R hR ↦ by
      have hcA : 0 < c * A := mul_pos hc hA
      have hsc := intervalIntegral.integral_comp_mul_left (a := A) (b := R)
        (fun u : ℝ ↦ Real.sin u / u) hc.ne'
      simp only [smul_eq_mul] at hsc
      have hrew : ∫ s in A..R, Real.sin (c * s) / s =
          c * ∫ s in A..R, Real.sin (c * s) / (c * s) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le hR] at hs; field_simp [hc.ne', (hA.trans_le hs.1).ne']
      rw [hrew, hsc, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
      have h1 : (∫ u in (0 : ℝ)..(c * A), Real.sinc u) +
          ∫ u in (c * A)..(c * R), Real.sinc u = ∫ u in (0 : ℝ)..(c * R), Real.sinc u :=
        intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          (Real.continuous_sinc.intervalIntegrable 0 (c * A))
          (Real.continuous_sinc.intervalIntegrable (c * A) (c * R))
      have h2 : ∫ u in (c * A)..(c * R), Real.sinc u =
          ∫ u in (c * A)..(c * R), Real.sin u / u :=
        intervalIntegral.integral_congr fun u hu ↦ by
          rw [uIcc_of_le (mul_le_mul_of_nonneg_left hR hc.le)] at hu
          exact Real.sinc_of_ne_zero (hcA.trans_le hu.1).ne'
      rw [h2, ← Real.sineIntegral_def, ← Real.sineIntegral_def] at h1; linarith
    have hlim : Tendsto (fun R : ℝ ↦ Real.sineIntegral (c * R) - Real.sineIntegral (c * A))
        atTop (𝓝 (-siTail (c * A))) := by
      have h := (Real.tendsto_sineIntegral_atTop.comp
        (tendsto_id.const_mul_atTop hc)).sub_const (Real.sineIntegral (c * A))
      simpa only [Function.comp_def, id_eq, siTail_def, neg_sub] using h
    exact hlim.congr' ((eventually_ge_atTop A).mono fun R hR ↦ (hcomp R hR).symm)
  split_ifs with ha
  · exact hpos_case a ha
  · have h := (hpos_case (-a) (neg_pos.mpr (lt_of_le_of_ne (not_lt.mp ha) ha0))).neg
    rw [neg_neg] at h
    refine h.congr fun R ↦ ?_
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun s _ ↦ by
      rw [neg_mul, Real.sin_neg, neg_div, neg_neg]

private lemma tendsto_neg_integral_cos_mul_div_atTop {c A : ℝ} (hc : 0 < c) (hA : 0 < A) :
    Tendsto (fun R : ℝ ↦ -∫ s in A..R, Real.cos (c * s) / s) atTop
      (𝓝 (Real.cosineIntegral (c * A))) := by
  have hcomp : ∀ R : ℝ, A ≤ R → -∫ s in A..R, Real.cos (c * s) / s =
      -∫ u in (c * A)..(c * R), Real.cos u / u := fun R hR ↦ by
    congr 1
    have hsc := intervalIntegral.integral_comp_mul_left (a := A) (b := R)
      (fun u : ℝ ↦ Real.cos u / u) hc.ne'
    simp only [smul_eq_mul] at hsc
    have hrew : ∫ s in A..R, Real.cos (c * s) / s =
        c * ∫ s in A..R, Real.cos (c * s) / (c * s) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hR] at hs; field_simp [hc.ne', (hA.trans_le hs.1).ne']
    rw [hrew, hsc, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
  exact ((Real.tendsto_neg_integral_cos_div_eq_cosineIntegral (mul_pos hc hA)).comp
    (tendsto_id.const_mul_atTop hc)).congr'
    ((eventually_ge_atTop A).mono fun R hR ↦ (hcomp R hR).symm)

private lemma besselJ_prod_hankel_decomp {N₁ C₁ : ℝ} (hN₁ : 1 < N₁)
    (hH : ∀ r > N₁,
      |Real.besselJ 0 r| ≤ r ^ (-(1 / 2 : ℝ)) ∧
      |Real.besselJ 0 r - √(2 / (Real.pi * r)) * Real.cos (r - Real.pi / 4)| ≤
        C₁ * r ^ (-(3 / 2 : ℝ)) ∧
      |Real.besselJ 1 r - √(2 / (Real.pi * r)) * Real.cos (r - 3 * Real.pi / 4)| ≤
        C₁ * r ^ (-(3 / 2 : ℝ)))
    {t A : ℝ} (ht : 0 < t) (hA : N₁ < A) (hAt : N₁ < A * t) :
    ∃ L : ℝ,
      Tendsto (fun R : ℝ ↦ ∫ s in A..R, Real.besselJ 0 (s * t) * Real.besselJ 1 s)
        atTop (𝓝 L) ∧
      |L| ≤ (Real.pi * √t)⁻¹ *
          (|siTail (A * |1 - t|)| + |Real.cosineIntegral (A * (1 + t))|) +
        C₁ ^ 2 * t ^ (-(3 / 2 : ℝ)) / (2 * A ^ 2) +
        C₁ * √(2 / Real.pi) * (t ^ (-(3 / 2 : ℝ)) + t ^ (-(1 / 2 : ℝ))) / A := by
  have hA0 : 0 < A := (zero_lt_one.trans hN₁).trans hA
  let m0 : ℝ → ℝ := fun s ↦ √(2 / (Real.pi * (s * t))) * Real.cos (s * t - Real.pi / 4)
  let m1 : ℝ → ℝ := fun s ↦ √(2 / (Real.pi * s)) * Real.cos (s - 3 * Real.pi / 4)
  let r0 : ℝ → ℝ := fun s ↦ Real.besselJ 0 (s * t) - m0 s
  let r1 : ℝ → ℝ := fun s ↦ Real.besselJ 1 s - m1 s
  let err : ℝ → ℝ := fun s ↦ r0 s * r1 s + r0 s * m1 s + m0 s * r1 s
  let main : ℝ → ℝ := fun s ↦
    (Real.pi * √t)⁻¹ * (Real.sin ((1 - t) * s) / s - Real.cos ((1 + t) * s) / s)
  have hsplit : ∀ s : ℝ, 0 < s →
      Real.besselJ 0 (s * t) * Real.besselJ 1 s = main s + err s := fun s hs ↦ by
    have hprod : m0 s * m1 s = main s := by
      dsimp only [m0, m1, main]
      have hsq : √(2 / (Real.pi * (s * t))) * √(2 / (Real.pi * s)) =
          2 / (Real.pi * s * √t) := by
        rw [sqrt_two_div_pi_mul (mul_pos hs ht), sqrt_two_div_pi_mul hs,
          Real.mul_rpow hs.le ht.le, Real.rpow_neg hs.le, Real.rpow_neg ht.le,
          ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
          show √(2 / Real.pi) * ((√s)⁻¹ * (√t)⁻¹) * (√(2 / Real.pi) * (√s)⁻¹) =
            (√(2 / Real.pi) * √(2 / Real.pi)) * ((√s)⁻¹ * (√s)⁻¹) * (√t)⁻¹ by ring,
          Real.mul_self_sqrt (by positivity), ← mul_inv_rev, Real.mul_self_sqrt hs.le]
        field_simp [Real.pi_ne_zero, hs.ne', (Real.sqrt_pos.mpr ht).ne']
      rw [show √(2 / (Real.pi * (s * t))) * Real.cos (s * t - Real.pi / 4) *
            (√(2 / (Real.pi * s)) * Real.cos (s - 3 * Real.pi / 4)) =
          (√(2 / (Real.pi * (s * t))) * √(2 / (Real.pi * s))) *
            (Real.cos (s * t - Real.pi / 4) * Real.cos (s - 3 * Real.pi / 4)) by ring, hsq,
        show 2 / (Real.pi * s * √t) *
            (Real.cos (s * t - Real.pi / 4) * Real.cos (s - 3 * Real.pi / 4)) =
          (Real.pi * √t)⁻¹ *
            (2 * Real.cos (s * t - Real.pi / 4) * Real.cos (s - 3 * Real.pi / 4)) / s by
          field_simp,
        two_mul_cos_sub_pi_div_four_mul_cos, mul_comm s (1 - t), mul_comm s (1 + t)]
      ring
    rw [← hprod]; dsimp only [err, r0, r1]; ring
  let Lmain : ℝ := (Real.pi * √t)⁻¹ *
    ((if 1 - t = 0 then 0 else if 0 < 1 - t then -siTail ((1 - t) * A)
        else siTail ((-(1 - t)) * A)) + Real.cosineIntegral ((1 + t) * A))
  have hmain_lim : Tendsto (fun R : ℝ ↦ ∫ s in A..R, main s) atTop (𝓝 Lmain) := by
    refine (((tendsto_integral_sin_mul_div_atTop (a := 1 - t) hA0).add
      (tendsto_neg_integral_cos_mul_div_atTop (c := 1 + t) (by linarith) hA0)).const_mul
      (Real.pi * √t)⁻¹).congr' ((eventually_ge_atTop A).mono fun R hR ↦ ?_)
    have hpos : ∀ s ∈ uIcc A R, s ≠ 0 := fun s hs ↦ by
      rw [uIcc_of_le hR] at hs; exact (hA0.trans_le hs.1).ne'
    dsimp only [main]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
      (f := fun s : ℝ ↦ Real.sin ((1 - t) * s) / s)
      (g := fun s : ℝ ↦ Real.cos ((1 + t) * s) / s)
      ((by fun_prop : Continuous fun s : ℝ ↦ Real.sin ((1 - t) * s)).continuousOn.div
        continuousOn_id hpos).intervalIntegrable
      ((by fun_prop : Continuous fun s : ℝ ↦ Real.cos ((1 + t) * s)).continuousOn.div
        continuousOn_id hpos).intervalIntegrable]
    ring
  have herr_bd : ∀ s ∈ Ioi A,
      |err s| ≤ C₁ ^ 2 * t ^ (-(3 / 2 : ℝ)) * s ^ (-3 : ℝ) +
        C₁ * √(2 / Real.pi) * (t ^ (-(3 / 2 : ℝ)) + t ^ (-(1 / 2 : ℝ))) * s ^ (-2 : ℝ) := by
    intro s (hs : A < s)
    have hs0 : 0 < s := hA0.trans hs
    have hC₁ : 0 ≤ C₁ := nonneg_of_mul_nonneg_left
      ((abs_nonneg _).trans (hH (N₁ + 1) (by linarith)).2.2)
      (Real.rpow_pos_of_pos (by linarith) _)
    have hr0_le : |r0 s| ≤ C₁ * (s ^ (-(3 / 2 : ℝ)) * t ^ (-(3 / 2 : ℝ))) := by
      simpa only [Real.mul_rpow hs0.le ht.le] using
        (hH (s * t) (hAt.trans (mul_lt_mul_of_pos_right hs ht))).2.1
    have hr1_le : |r1 s| ≤ C₁ * s ^ (-(3 / 2 : ℝ)) := (hH s (hA.trans hs)).2.2
    have hm0_le : |m0 s| ≤ √(2 / Real.pi) * t ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ)) := by
      dsimp only [m0]; rw [sqrt_two_div_pi_mul (mul_pos hs0 ht), Real.mul_rpow hs0.le ht.le,
        abs_mul, abs_of_nonneg (by positivity)]
      exact (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans_eq (by ring)
    have hm1_le : |m1 s| ≤ √(2 / Real.pi) * s ^ (-(1 / 2 : ℝ)) := by
      dsimp only [m1]; rw [sqrt_two_div_pi_mul hs0, abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
    have hs3 : s ^ (-(3 / 2 : ℝ)) * s ^ (-(3 / 2 : ℝ)) = s ^ (-3 : ℝ) := by
      rw [← Real.rpow_add hs0]; congr 1; norm_num
    have hs2 : s ^ (-(3 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ)) = s ^ (-2 : ℝ) := by
      rw [← Real.rpow_add hs0]; congr 1; norm_num
    have htri : |err s| ≤ |r0 s| * |r1 s| + |r0 s| * |m1 s| + |m0 s| * |r1 s| := by
      dsimp only [err]; linarith [abs_add_le (r0 s * r1 s + r0 s * m1 s) (m0 s * r1 s),
        abs_add_le (r0 s * r1 s) (r0 s * m1 s),
        abs_mul (r0 s) (r1 s), abs_mul (r0 s) (m1 s), abs_mul (m0 s) (r1 s)]
    refine htri.trans ((add_le_add (add_le_add
      (mul_le_mul hr0_le hr1_le (abs_nonneg _)
        (mul_nonneg hC₁ (mul_nonneg (Real.rpow_nonneg hs0.le _) (Real.rpow_nonneg ht.le _))))
      (mul_le_mul hr0_le hm1_le (abs_nonneg _)
        (mul_nonneg hC₁ (mul_nonneg (Real.rpow_nonneg hs0.le _) (Real.rpow_nonneg ht.le _)))))
      (mul_le_mul hm0_le hr1_le (abs_nonneg _) (by positivity))).trans_eq ?_)
    rw [show (C₁ * (s ^ (-(3 / 2 : ℝ)) * t ^ (-(3 / 2 : ℝ)))) * (C₁ * s ^ (-(3 / 2 : ℝ))) +
        (C₁ * (s ^ (-(3 / 2 : ℝ)) * t ^ (-(3 / 2 : ℝ)))) * (√(2 / Real.pi) * s ^ (-(1 / 2 : ℝ))) +
        (√(2 / Real.pi) * t ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ))) * (C₁ * s ^ (-(3 / 2 : ℝ))) =
      C₁ ^ 2 * t ^ (-(3 / 2 : ℝ)) * (s ^ (-(3 / 2 : ℝ)) * s ^ (-(3 / 2 : ℝ))) +
      C₁ * √(2 / Real.pi) * (t ^ (-(3 / 2 : ℝ)) + t ^ (-(1 / 2 : ℝ))) *
        (s ^ (-(3 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ))) by ring, hs3, hs2]
  have hdom_int : IntegrableOn (fun s : ℝ ↦
      C₁ ^ 2 * t ^ (-(3 / 2 : ℝ)) * s ^ (-3 : ℝ) +
      C₁ * √(2 / Real.pi) * (t ^ (-(3 / 2 : ℝ)) + t ^ (-(1 / 2 : ℝ))) * s ^ (-2 : ℝ))
      (Ioi A) volume :=
    ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) hA0).const_mul _).add
      ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hA0).const_mul _)
  have herr_cont : ContinuousOn err (Ioi A) := by
    have hm0c : ContinuousOn m0 (Ioi A) :=
      (ContinuousOn.sqrt (continuousOn_const.div
        (continuousOn_const.mul (continuousOn_id.mul continuousOn_const))
        fun s (hs : s ∈ Ioi A) ↦ mul_ne_zero Real.pi_ne_zero
          (mul_ne_zero (hA0.trans hs).ne' ht.ne'))).mul (by fun_prop)
    have hm1c : ContinuousOn m1 (Ioi A) :=
      (ContinuousOn.sqrt (continuousOn_const.div (continuousOn_const.mul continuousOn_id)
        fun s (hs : s ∈ Ioi A) ↦
          mul_ne_zero Real.pi_ne_zero (hA0.trans hs).ne')).mul (by fun_prop)
    have hr0c : ContinuousOn r0 (Ioi A) :=
      (continuous_besselJ_zero.comp (continuous_id.mul continuous_const)).continuousOn.sub hm0c
    exact ((hr0c.mul (continuous_besselJ_one.continuousOn.sub hm1c)).add (hr0c.mul hm1c)).add
      (hm0c.mul (continuous_besselJ_one.continuousOn.sub hm1c))
  have herr_int : IntegrableOn err (Ioi A) volume :=
    hdom_int.mono' (herr_cont.aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_mem measurableSet_Ioi).mono fun s hs ↦ by
        rw [Real.norm_eq_abs]; exact herr_bd s hs)
  refine ⟨Lmain + ∫ s in Ioi A, err s, ?_, ?_⟩
  · refine (hmain_lim.add (intervalIntegral_tendsto_integral_Ioi A herr_int tendsto_id)).congr'
        ((eventually_ge_atTop A).mono fun R hR ↦ ?_)
    dsimp only [id_eq]
    have hpos : ∀ s ∈ uIcc A R, 0 < s := fun s hs ↦ by
      rw [uIcc_of_le hR] at hs; exact hA0.trans_le hs.1
    have hm_int : IntervalIntegrable main volume A R :=
      (continuousOn_const.mul ((ContinuousOn.div (by fun_prop) continuousOn_id
        fun s hs ↦ (hpos s hs).ne').sub (ContinuousOn.div (by fun_prop) continuousOn_id
        fun s hs ↦ (hpos s hs).ne'))).intervalIntegrable
    rw [← intervalIntegral.integral_add hm_int
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hR).mpr
        (herr_int.mono_set Ioc_subset_Ioi_self))]
    exact intervalIntegral.integral_congr fun s hs ↦ (hsplit s (hpos s hs)).symm
  · have hLmain : |Lmain| ≤ (Real.pi * √t)⁻¹ *
        (|siTail (A * |1 - t|)| + |Real.cosineIntegral (A * (1 + t))|) := by
      dsimp only [Lmain]; rw [abs_mul, abs_of_pos (inv_pos.mpr
        (mul_pos Real.pi_pos (Real.sqrt_pos.mpr ht))), mul_comm (1 + t) A]
      refine mul_le_mul_of_nonneg_left
        ((abs_add_le _ _).trans (add_le_add_left ?_ _)) (by positivity)
      split_ifs with h0 hpos
      · simp
      · rw [abs_neg, abs_of_pos hpos, mul_comm]
      · rw [abs_of_neg (lt_of_le_of_ne (not_lt.mp hpos) h0), mul_comm]
    have hLerr : |∫ s in Ioi A, err s| ≤
        C₁ ^ 2 * t ^ (-(3 / 2 : ℝ)) / (2 * A ^ 2) +
        C₁ * √(2 / Real.pi) * (t ^ (-(3 / 2 : ℝ)) + t ^ (-(1 / 2 : ℝ))) / A := by
      refine ((Real.norm_eq_abs _).symm.le.trans (norm_integral_le_integral_norm _)).trans ?_
      refine (setIntegral_mono_on herr_int.norm hdom_int measurableSet_Ioi fun s hs ↦ by
        rw [Real.norm_eq_abs]; exact herr_bd s hs).trans_eq ?_
      rw [integral_add
          ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) hA0).const_mul _)
          ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hA0).const_mul _),
        integral_const_mul, integral_const_mul,
        integral_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) hA0,
        integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hA0,
        show (-3 : ℝ) + 1 = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hA0.le,
        Real.rpow_natCast, show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]; ring
    exact (abs_add_le _ _).trans (by linarith)

private lemma hankelKernel1D_one (z : ℝ) : hankelKernel1D 1 z = Real.besselJ 0 z := by
  by_cases hz : z = 0
  · subst hz; rw [hankelKernel1D_zero, Real.besselJ_zero_zero]; norm_num [Real.Gamma_one]
  · rw [hankelKernel1D_of_ne_zero 1 hz]; norm_num

private lemma besselMeasure1DSub_Iio_lt_top {R : ℝ} (hR : 0 ≤ R) :
    besselMeasure1DSub 1 {x : PosHalfLine | x.val < R} < ⊤ := by
  rw [besselMeasure1DSub_apply 1
    (measurableSet_lt continuous_subtype_val.measurable measurable_const)]
  have him : Subtype.val '' {x : PosHalfLine | x.val < R} = Ioo (0 : ℝ) R := by
    ext x; simp only [mem_image, mem_ofPred_eq, mem_Ioo]
    exact ⟨by rintro ⟨⟨y, hy⟩, hyR, rfl⟩; exact ⟨hy, hyR⟩,
      by rintro ⟨hx0, hxR⟩; exact ⟨⟨x, hx0⟩, hxR, rfl⟩⟩
  rw [him, besselMeasure1D_Ioo (by norm_num) le_rfl hR]; exact ENNReal.ofReal_lt_top

private lemma tendsto_besselJ_zero_atTop : Tendsto (Real.besselJ 0) atTop (𝓝 0) := by
  obtain ⟨M, _, hbd⟩ := exists_abs_besselJ_zero_le_rpow_neg_half
  refine squeeze_zero_norm' ?_ (by simpa only [mul_zero] using
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul M)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx; rw [Real.norm_eq_abs]; exact hbd x hx

private lemma hankelIntegral1D_one_congr {F G : PosHalfLine → ℂ}
    (hFG : F =ᵐ[besselMeasure1DSub 1] G) (ξ : PosHalfLine) :
    hankelIntegral1D 1 (fun x : ℝ ↦ if hx : 0 < x then F ⟨x, hx⟩ else 0) ξ.val =
      ∫ x : PosHalfLine, G x * (Real.besselJ 0 (x.val * ξ.val) : ℂ) ∂(besselMeasure1DSub 1) := by
  rw [hankelIntegral1D_def]
  have h1 := integral_besselMeasure1DSub_eq_setIntegral (α := 1) (f := fun x : ℝ ↦
    (if hx : 0 < x then F ⟨x, hx⟩ else 0) * (hankelKernel1D 1 (x * ξ.val) : ℂ))
  have h2 : ∫ x in Ioi (0 : ℝ), (if hx : 0 < x then F ⟨x, hx⟩ else 0) *
        (hankelKernel1D 1 (x * ξ.val) : ℂ) * ((x ^ (1 : ℝ) : ℝ) : ℂ) =
      ∫ x in Ioi (0 : ℝ), x ^ (1 : ℝ) •
        ((if hx : 0 < x then F ⟨x, hx⟩ else 0) * (hankelKernel1D 1 (x * ξ.val) : ℂ)) :=
    setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by rw [Complex.real_smul]; ring
  rw [h2, ← h1]
  refine integral_congr_ae (hFG.mono fun x hx ↦ ?_)
  dsimp only; have hx0 : 0 < x.val := mem_Ioi.mp x.prop
  simp only [hx0, ↓reduceDIte, hx, hankelKernel1D_one]

private lemma integral_besselMeasure1DSub_Iio {R : ℝ} (hR : 0 ≤ R) (F : ℝ → ℝ) (ξ : ℝ) :
    ∫ s : PosHalfLine,
        ({x : PosHalfLine | x.val < R}.indicator (fun x ↦ (F x.val : ℂ)) s) *
          (Real.besselJ 0 (s.val * ξ) : ℂ) ∂(besselMeasure1DSub 1) =
      ((∫ s in (0 : ℝ)..R, s * F s * Real.besselJ 0 (s * ξ) : ℝ) : ℂ) := by
  have hcongr : (fun s : PosHalfLine ↦
        ({x : PosHalfLine | x.val < R}.indicator (fun x ↦ (F x.val : ℂ)) s) *
          (Real.besselJ 0 (s.val * ξ) : ℂ)) =
      fun s : PosHalfLine ↦
        (if s.val < R then (F s.val : ℂ) else 0) * (Real.besselJ 0 (s.val * ξ) : ℂ) :=
    funext fun s ↦ by by_cases hs : s.val < R <;> simp [hs]
  rw [hcongr, integral_besselMeasure1DSub_eq_setIntegral (α := 1)
    (f := fun s : ℝ ↦ (if s < R then (F s : ℂ) else 0) * (Real.besselJ 0 (s * ξ) : ℂ))]
  have h3 : ∫ s in Ioi (0 : ℝ), s ^ (1 : ℝ) •
        ((if s < R then (F s : ℂ) else 0) * (Real.besselJ 0 (s * ξ) : ℂ)) =
      ∫ s in Ioi (0 : ℝ), (Ioo (0 : ℝ) R).indicator
        (fun u : ℝ ↦ ((u * F u * Real.besselJ 0 (u * ξ) : ℝ) : ℂ)) s := by
    refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
    rw [Real.rpow_one, Complex.real_smul]
    by_cases hsR : s < R
    · simp only [hsR, ↓reduceIte, Set.indicator_of_mem (show s ∈ Ioo 0 R from ⟨hs, hsR⟩)]
      push_cast; ring
    · simp only [hsR, ↓reduceIte, zero_mul, mul_zero,
        Set.indicator_of_notMem (show s ∉ Ioo 0 R from fun h ↦ hsR h.2)]
  rw [h3, setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr Ioo_subset_Ioi_self,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR,
    intervalIntegral.integral_ofReal]

/-- **Weber–Schafheitlin discontinuous integral** (GR 6.512.2): for every `t ≥ 0`,
`lim_{R → ∞} ∫_0^R J_0(s t) J_1(s) ds = υ̂(+∞, t)`. -/
theorem tendsto_integral_besselJ_zero_mul_one {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun R : ℝ ↦ ∫ s in (0 : ℝ)..R, Real.besselJ 0 (s * t) * Real.besselJ 1 s)
      atTop (𝓝 (upsilonHatInf t)) := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp only [mul_zero, Real.besselJ_zero_zero, one_mul, integral_besselJ_one,
      upsilonHatInf_of_lt_one zero_lt_one]
    simpa only [sub_zero] using tendsto_besselJ_zero_atTop.const_sub 1
  by_cases ht1 : t = 1
  · subst ht1; rw [upsilonHatInf_one]
    have heval : ∀ R : ℝ, ∫ s in (0 : ℝ)..R, Real.besselJ 0 (s * 1) * Real.besselJ 1 s =
        (1 - Real.besselJ 0 R ^ 2) / 2 := fun R ↦ by
      have hderiv : ∀ s ∈ uIcc (0 : ℝ) R,
          HasDerivAt (fun u : ℝ ↦ -(Real.besselJ 0 u ^ 2) / 2)
            (Real.besselJ 0 (s * 1) * Real.besselJ 1 s) s := fun s _ ↦
        ((((Real.hasDerivAt_besselJ_zero s).pow 2).neg).div_const 2).congr_deriv (by simp; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((continuous_besselJ_prod 1).intervalIntegrable 0 R), Real.besselJ_zero_zero]
      ring
    simp_rw [heval]
    simpa using ((tendsto_besselJ_zero_atTop.pow 2).const_sub (1 : ℝ)).div_const 2
  obtain ⟨N₁, hN₁, C₁, _, hH⟩ := exists_besselJ_asymptotic_zero_one
  have hlim_ex : ∀ u : ℝ, 0 < u →
      ∃ L : ℝ, Tendsto (fun R : ℝ ↦ ∫ s in (0 : ℝ)..R, Real.besselJ 0 (s * u) * Real.besselJ 1 s)
        atTop (𝓝 L) := fun u hu ↦ by
    let A : ℝ := max N₁ (N₁ / u) + 1
    obtain ⟨Ltail, hLt, _⟩ := besselJ_prod_hankel_decomp hN₁ hH (t := u) (A := A) hu
      (by linarith [le_max_left N₁ (N₁ / u)])
      ((div_lt_iff₀ hu).mp (by linarith [le_max_right N₁ (N₁ / u)]))
    refine ⟨(∫ s in (0 : ℝ)..A, Real.besselJ 0 (s * u) * Real.besselJ 1 s) + Ltail,
      (hLt.const_add _).congr fun R ↦ intervalIntegral.integral_add_adjacent_intervals
        ((continuous_besselJ_prod u).intervalIntegrable 0 A)
        ((continuous_besselJ_prod u).intervalIntegrable A R)⟩
  let L : ℝ → ℝ := fun u ↦ if hu : 0 < u then Classical.choose (hlim_ex u hu) else 0
  have hL_lim : ∀ u : ℝ, 0 < u →
      Tendsto (fun R : ℝ ↦ ∫ s in (0 : ℝ)..R, Real.besselJ 0 (s * u) * Real.besselJ 1 s)
        atTop (𝓝 (L u)) := fun u hu ↦ by
    simp only [L, hu, ↓reduceDIte]; exact Classical.choose_spec (hlim_ex u hu)
  have hL_cont : ∀ u : ℝ, 0 < u → u ≠ 1 → ContinuousAt L u := by
    intro u hu hu1
    rw [Metric.continuousAt_iff]
    intro ε hε
    set a0 : ℝ := u / 2; set d0 : ℝ := |1 - u| / 2
    have ha0 : 0 < a0 := half_pos hu
    have hd0 : 0 < d0 := half_pos (abs_pos.mpr (sub_ne_zero.mpr hu1.symm))
    set K0 : ℝ := (Real.pi * √a0)⁻¹ * (2 / d0 + 2) + C₁ ^ 2 * a0 ^ (-(3 / 2 : ℝ)) / 2 +
      C₁ * √(2 / Real.pi) * (a0 ^ (-(3 / 2 : ℝ)) + a0 ^ (-(1 / 2 : ℝ)))
    set M0 : ℝ := max N₁ (N₁ / a0); set M1 : ℝ := max 2 (3 * K0 / ε); set A : ℝ := max M0 M1 + 1
    have hA_gt2 : 2 < A := by
      dsimp [A, M1]; linarith [le_max_left 2 (3 * K0 / ε), le_max_right M0 M1]
    have hA_gtN : N₁ < A := by
      dsimp [A, M0]; linarith [le_max_left N₁ (N₁ / a0), le_max_left M0 M1]
    have hA_gtNa : N₁ / a0 < A := by
      dsimp [A, M0]; linarith [le_max_right N₁ (N₁ / a0), le_max_left M0 M1]
    have hKA : K0 / A < ε / 3 := by
      have h1 : 3 * K0 / ε < A := by
        dsimp [A, M1]; linarith [le_max_right 2 (3 * K0 / ε), le_max_right M0 M1]
      rw [div_lt_iff₀ (by linarith)]; linarith [(div_lt_iff₀ hε).mp h1]
    have htail_unif : ∀ v : ℝ, dist v u < min a0 d0 →
        |L v - ∫ s in (0 : ℝ)..A, Real.besselJ 0 (s * v) * Real.besselJ 1 s| < ε / 3 := by
      intro v hv; rw [Real.dist_eq] at hv
      have hv_low : a0 < v := by
        have h1 := lt_of_lt_of_le hv (min_le_left _ _)
        dsimp [a0] at h1 ⊢; linarith [(abs_lt.mp h1).1]
      have h1v_low : d0 < |1 - v| := by
        have h2 := lt_of_lt_of_le hv (min_le_right _ _)
        have htri := abs_add_le (1 - v) (v - u); rw [sub_add_sub_cancel] at htri
        dsimp [d0] at h2 ⊢; linarith
      have hv_pos : 0 < v := ha0.trans hv_low
      obtain ⟨Ltail, hLt, hLbd⟩ := besselJ_prod_hankel_decomp hN₁ hH hv_pos hA_gtN
        (((div_lt_iff₀ ha0).mp hA_gtNa).trans (mul_lt_mul_of_pos_left hv_low (by linarith)))
      have hsub : Tendsto (fun R : ℝ ↦
          ∫ s in A..R, Real.besselJ 0 (s * v) * Real.besselJ 1 s) atTop
          (𝓝 (L v - ∫ s in (0 : ℝ)..A, Real.besselJ 0 (s * v) * Real.besselJ 1 s)) :=
        ((hL_lim v hv_pos).sub_const _).congr fun R ↦ by
          linarith [intervalIntegral.integral_add_adjacent_intervals (μ := volume)
            ((continuous_besselJ_prod v).intervalIntegrable 0 A)
            ((continuous_besselJ_prod v).intervalIntegrable A R)]
      rw [tendsto_nhds_unique hsub hLt]
      have hsi : |siTail (A * |1 - v|)| ≤ 2 / (A * d0) :=
        (abs_siTail_le_two_div (mul_pos (by linarith) (hd0.trans h1v_low))).trans
          (div_le_div_of_nonneg_left zero_le_two (mul_pos (by linarith) hd0)
            (mul_le_mul_of_nonneg_left h1v_low.le (by linarith)))
      have hci : |Real.cosineIntegral (A * (1 + v))| ≤ 2 / A :=
        (abs_cosineIntegral_le_two_div (by nlinarith)).trans
          (div_le_div_of_nonneg_left zero_le_two (by linarith) (by nlinarith))
      have hsqv : (Real.pi * √v)⁻¹ ≤ (Real.pi * √a0)⁻¹ :=
        inv_anti₀ (mul_pos Real.pi_pos (Real.sqrt_pos.mpr ha0))
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hv_low.le) Real.pi_pos.le)
      have hv32 : v ^ (-(3 / 2 : ℝ)) ≤ a0 ^ (-(3 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos ha0 hv_low.le (by norm_num)
      have hv12 : v ^ (-(1 / 2 : ℝ)) ≤ a0 ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos ha0 hv_low.le (by norm_num)
      have hp1 : (Real.pi * √v)⁻¹ *
          (|siTail (A * |1 - v|)| + |Real.cosineIntegral (A * (1 + v))|) ≤
          (Real.pi * √a0)⁻¹ * (2 / d0 + 2) / A :=
        (mul_le_mul hsqv (add_le_add hsi hci) (by positivity) (by positivity)).trans_eq
          (by field_simp [hd0.ne', (by linarith : A ≠ 0)])
      have hp2 : C₁ ^ 2 * v ^ (-(3 / 2 : ℝ)) / (2 * A ^ 2) ≤
          C₁ ^ 2 * a0 ^ (-(3 / 2 : ℝ)) / 2 / A := by
        have hA2 : 1 / (2 * A ^ 2) ≤ 1 / (2 * A) :=
          div_le_div_of_nonneg_left zero_le_one (by linarith) (by nlinarith)
        calc C₁ ^ 2 * v ^ (-(3 / 2 : ℝ)) / (2 * A ^ 2)
            = (C₁ ^ 2 * v ^ (-(3 / 2 : ℝ))) * (1 / (2 * A ^ 2)) := by ring
          _ ≤ (C₁ ^ 2 * a0 ^ (-(3 / 2 : ℝ))) * (1 / (2 * A)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hv32 (sq_nonneg C₁))
                hA2 (by positivity) (by positivity)
          _ = C₁ ^ 2 * a0 ^ (-(3 / 2 : ℝ)) / 2 / A := by ring
      have hp3 : C₁ * √(2 / Real.pi) * (v ^ (-(3 / 2 : ℝ)) + v ^ (-(1 / 2 : ℝ))) / A ≤
          C₁ * √(2 / Real.pi) * (a0 ^ (-(3 / 2 : ℝ)) + a0 ^ (-(1 / 2 : ℝ))) / A := by gcongr
      exact (show |Ltail| ≤ K0 / A by
        dsimp only [K0]; rw [add_div, add_div]; linarith).trans_lt hKA
    have hFA_cont : Continuous (fun v : ℝ ↦
        ∫ s in (0 : ℝ)..A, Real.besselJ 0 (s * v) * Real.besselJ 1 s) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun v s ↦ Real.besselJ 0 (s * v) * Real.besselJ 1 s)
        ((continuous_besselJ_zero.comp (continuous_snd.mul continuous_fst)).mul
          (continuous_besselJ_one.comp continuous_snd)) 0 A
    obtain ⟨δ₁, hδ₁, hFA_δ⟩ := Metric.continuousAt_iff.mp (hFA_cont.continuousAt (x := u))
      (ε / 3) (by positivity)
    refine ⟨min (min a0 d0) δ₁, lt_min (lt_min ha0 hd0) hδ₁, fun v hv ↦ ?_⟩
    let Fv : ℝ := ∫ s in (0 : ℝ)..A, Real.besselJ 0 (s * v) * Real.besselJ 1 s
    let Fu : ℝ := ∫ s in (0 : ℝ)..A, Real.besselJ 0 (s * u) * Real.besselJ 1 s
    have h1 : |L v - Fv| < ε / 3 := htail_unif v (lt_of_lt_of_le hv (min_le_left _ _))
    have h2 : |L u - Fu| < ε / 3 := htail_unif u (by simpa using lt_min ha0 hd0)
    have h3 : |Fv - Fu| < ε / 3 := by
      simpa [Real.dist_eq, Fv, Fu] using hFA_δ (lt_of_lt_of_le hv (min_le_right _ _))
    rw [Real.dist_eq, show L v - L u = ((L v - Fv) + (Fv - Fu)) - (L u - Fu) by ring]
    linarith [abs_sub ((L v - Fv) + (Fv - Fu)) (L u - Fu), abs_add_le (L v - Fv) (Fv - Fu)]
  -- Identify `L = upsilonHatInf` a.e. via 1D Hankel Plancherel isometry.
  let μ : Measure PosHalfLine := besselMeasure1DSub 1
  have h1gt : (-1 : ℝ) < 1 := by norm_num
  let S1 : Set PosHalfLine := {x : PosHalfLine | x.val < 1}
  have hS1_meas : MeasurableSet S1 :=
    measurableSet_lt continuous_subtype_val.measurable measurable_const
  let φ : PosHalfLine → ℂ := S1.indicator (fun _ ↦ (1 : ℂ))
  let f : Lp ℂ 2 μ :=
    indicatorConstLp 2 hS1_meas (besselMeasure1DSub_Iio_lt_top zero_le_one).ne (1 : ℂ)
  have hf_ae : ⇑f =ᵐ[μ] φ := indicatorConstLp_coeFn
  have hφ_int : Integrable φ μ :=
    (integrable_indicator_iff hS1_meas).mpr
      (integrableOn_const (C := (1 : ℂ)) (hs := (besselMeasure1DSub_Iio_lt_top zero_le_one).ne))
  let fhat : Lp ℂ 2 μ := hankelTransform1D 1 h1gt f
  let ψ : PosHalfLine → ℂ := fun s ↦ ((Real.besselJ 1 s.val / s.val : ℝ) : ℂ)
  have hfhat_ae : ⇑fhat =ᵐ[μ] ψ := by
    have hsupp : ∀ᵐ x : PosHalfLine ∂μ, (1 : ℝ) < x.val → f x = 0 :=
      hf_ae.mono fun x hx hx1 ↦ by rw [hx]; exact Set.indicator_of_notMem (not_lt.mpr hx1.le) _
    filter_upwards [hankelTransform1D_eq_hankelIntegral1D_of_boundedSupport h1gt f
      (hφ_int.congr hf_ae.symm) hsupp] with ξ hξ
    rw [hξ, hankelIntegral1D_one_congr hf_ae ξ]
    have hφ' : φ = {x : PosHalfLine | x.val < 1}.indicator (fun _ ↦ ((1 : ℝ) : ℂ)) := by
      ext x; simp [φ, S1]
    rw [hφ', integral_besselMeasure1DSub_Iio zero_le_one (F := fun _ ↦ (1 : ℝ)) ξ.val]
    congr 1
    rw [intervalIntegral.integral_congr (g := fun s : ℝ ↦ s * Real.besselJ 0 (s * ξ.val))
      fun s _ ↦ by simp only [mul_one],
      integral_mul_besselJ_zero 1 (mem_Ioi.mp ξ.prop).ne', one_mul, one_mul]
  let Sn : ℕ → Set PosHalfLine := fun n ↦ {s : PosHalfLine | s.val < (n : ℝ)}
  have hSn_meas : ∀ n : ℕ, MeasurableSet (Sn n) := fun n ↦
    measurableSet_lt continuous_subtype_val.measurable measurable_const
  let gFun : ℕ → PosHalfLine → ℂ := fun n ↦ (Sn n).indicator fhat
  have hg_memLp : ∀ n : ℕ, MemLp (gFun n) 2 μ := fun n ↦
    (Lp.memLp fhat).mono ((Lp.aestronglyMeasurable fhat).indicator (hSn_meas n))
      (ae_of_all _ fun s ↦ by dsimp [gFun]; by_cases h : s ∈ Sn n <;> simp [h])
  let gLp : ℕ → Lp ℂ 2 μ := fun n ↦ (hg_memLp n).toLp (gFun n)
  have hg_tendsto : Tendsto gLp atTop (𝓝 fhat) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hnorm_sq : ∀ n : ℕ,
        ‖gLp n - fhat‖ ^ 2 = ∫ s : PosHalfLine, ‖gFun n s - fhat s‖ ^ 2 ∂μ := fun n ↦ by
      have h1 : ‖gLp n - fhat‖ ^ 2 = (inner ℂ (gLp n - fhat) (gLp n - fhat)).re := by
        rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; norm_cast
      rw [h1, L2.inner_def, ← RCLike.re_to_complex,
        ← integral_re (L2.integrable_inner (gLp n - fhat) (gLp n - fhat))]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (gLp n) fhat, (hg_memLp n).coeFn_toLp] with s hsub hto
      rw [hsub, Pi.sub_apply, hto, RCLike.re_to_complex,
        inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; norm_cast
    have hdom_int : Integrable (fun s : PosHalfLine ↦ ‖fhat s‖ ^ 2) μ :=
      (L2.integrable_inner (𝕜 := ℂ) fhat fhat).re.congr (ae_of_all _ fun s ↦ by
        dsimp only; rw [RCLike.re_to_complex, inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; norm_cast)
    have hsq : Tendsto (fun n : ℕ ↦ ‖gLp n - fhat‖ ^ 2) atTop (𝓝 0) := by
      simp_rw [hnorm_sq]
      refine (tendsto_integral_of_dominated_convergence (f := fun _ ↦ (0 : ℝ))
        (fun s ↦ ‖fhat s‖ ^ 2) (fun n ↦ (((hg_memLp n).aestronglyMeasurable.sub
          (Lp.aestronglyMeasurable fhat)).norm.pow 2)) hdom_int
        (fun n ↦ ae_of_all _ fun s ↦ by
          simp only [Pi.pow_apply, Real.norm_of_nonneg (sq_nonneg _)]
          dsimp [gFun]; by_cases h : s ∈ Sn n <;> simp [h])
        (ae_of_all _ fun s ↦ tendsto_atTop_of_eventually_const (i₀ := Nat.floor s.val + 1)
          fun n hn ↦ by
            have hmem : s ∈ Sn n :=
              lt_of_lt_of_le (Nat.lt_floor_add_one s.val) (by exact_mod_cast hn)
            simp [gFun, hmem])).trans (by simp)
    have hsq' : Tendsto (fun n : ℕ ↦ √(‖gLp n - fhat‖ ^ 2)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp hsq
    exact hsq'.congr fun n ↦ Real.sqrt_sq (norm_nonneg _)
  have hHg_tendsto : Tendsto (fun n : ℕ ↦ hankelTransform1D 1 h1gt (gLp n)) atTop (𝓝 f) := by
    have h := ((hankelTransform1D 1 h1gt).continuous.tendsto fhat).comp hg_tendsto
    rwa [hankelTransform1D_involutive] at h
  obtain ⟨ns, hns_mono, hns_ae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hHg_tendsto).exists_seq_tendsto_ae
  have hHg_eval : ∀ n : ℕ, ⇑(hankelTransform1D 1 h1gt (gLp n)) =ᵐ[μ] fun ξ : PosHalfLine ↦
      ((∫ s in (0 : ℝ)..(n : ℝ), Real.besselJ 0 (s * ξ.val) * Real.besselJ 1 s : ℝ) : ℂ) := by
    intro n
    have hg_ψ : ⇑(gLp n) =ᵐ[μ] (Sn n).indicator ψ := by
      filter_upwards [(hg_memLp n).coeFn_toLp, hfhat_ae] with s hs1 hs2
      rw [hs1]; dsimp [gFun]; by_cases h : s ∈ Sn n <;> simp [h, hs2]
    have hg_int : Integrable (gLp n : PosHalfLine → ℂ) μ := by
      refine Integrable.congr ?_ (hg_memLp n).coeFn_toLp.symm
      rw [integrable_indicator_iff (hSn_meas n)]
      have hfin : IsFiniteMeasure (μ.restrict (Sn n)) := ⟨by
        rw [Measure.restrict_apply_univ]; exact besselMeasure1DSub_Iio_lt_top (Nat.cast_nonneg n)⟩
      exact ((Lp.memLp fhat).restrict (Sn n)).integrable one_le_two
    have hsupp : ∀ᵐ s : PosHalfLine ∂μ, (n : ℝ) < s.val → gLp n s = 0 :=
      hg_ψ.mono fun s hs hsn ↦ by rw [hs]; exact Set.indicator_of_notMem (not_lt.mpr hsn.le) _
    filter_upwards [hankelTransform1D_eq_hankelIntegral1D_of_boundedSupport h1gt (gLp n)
      hg_int hsupp] with ξ hξ
    rw [hξ, hankelIntegral1D_one_congr hg_ψ ξ,
      integral_besselMeasure1DSub_Iio (Nat.cast_nonneg n) (fun s ↦ Real.besselJ 1 s / s) ξ.val]
    congr 1; refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with s hs _
    rw [mul_div_cancel₀ _ (by simpa using hs), mul_comm]
  have hL_ae : (fun ξ : PosHalfLine ↦ (L ξ.val : ℂ)) =ᵐ[μ] φ := by
    filter_upwards [ae_all_iff.mpr fun k ↦ hHg_eval (ns k), hns_ae, hf_ae] with
      ξ hξ_eq hξ_lim hξ_f
    rw [hξ_f] at hξ_lim
    exact tendsto_nhds_unique (((Complex.continuous_ofReal.tendsto _).comp
      ((hL_lim ξ.val (mem_Ioi.mp ξ.prop)).comp
        (tendsto_natCast_atTop_atTop.comp hns_mono.tendsto_atTop))).congr fun k ↦
      (hξ_eq k).symm) hξ_lim
  have hopen_pos : Measure.IsOpenPosMeasure μ := isOpenPosMeasure_besselMeasure1DSub h1gt
  have hopen_eq : ∀ (U : Set PosHalfLine) (c : ℝ), IsOpen U → (∀ ξ ∈ U, ξ.val ≠ 1) →
      (∀ ξ ∈ U, φ ξ = (c : ℂ)) → ⟨t, ht_pos⟩ ∈ U → L t = c := fun U c hUo hne hφc htU ↦
    Complex.ofReal_injective (Measure.eqOn_open_of_ae_eq
      ((ae_restrict_of_ae hL_ae).mp ((ae_restrict_mem hUo.measurableSet).mono
        fun ξ h2 h1 ↦ by dsimp only at h1; change (L ξ.val : ℂ) = (c : ℂ); rw [h1, hφc ξ h2]))
      hUo (fun ξ hξ ↦ ((Complex.continuous_ofReal.continuousAt.comp
        (hL_cont ξ.val (mem_Ioi.mp ξ.prop) (hne ξ hξ))).comp
        continuous_subtype_val.continuousAt).continuousWithinAt) continuousOn_const htU)
  have hLt_eq : L t = upsilonHatInf t := by
    rcases lt_or_gt_of_ne ht1 with hlt | hgt
    · rw [upsilonHatInf_of_lt_one hlt]
      exact hopen_eq S1 1 (isOpen_lt continuous_subtype_val continuous_const)
        (fun _ h ↦ ne_of_lt h) (fun ξ h ↦ by simp [φ, h]) hlt
    · rw [upsilonHatInf_of_one_lt hgt]
      exact hopen_eq {ξ : PosHalfLine | 1 < ξ.val} 0
        (isOpen_lt continuous_const continuous_subtype_val) (fun _ h ↦ ne_of_gt h)
        (fun ξ (h : 1 < ξ.val) ↦ by simp [φ, S1, not_lt.mpr h.le]) hgt
  rw [← hLt_eq]; exact hL_lim t ht_pos

/-- Tail integral representation (Eq. (50)): for `0 ≤ t` and `0 < α`,
`lim_{R → ∞} ∫_{α/2}^R J_0(s t) J_1(s) ds = υ̂(+∞, t) - κ_α υ̂(α, t)`. -/
theorem tendsto_integral_besselJ_zero_mul_one_tail {t α : ℝ} (ht : 0 ≤ t) (hα : 0 < α) :
    Tendsto (fun R : ℝ ↦ ∫ s in (α / 2)..R, Real.besselJ 0 (s * t) * Real.besselJ 1 s)
      atTop (𝓝 (upsilonHatInf t - kappa2D α * upsilonHat α t)) := by
  rw [upsilonHat_def, mul_inv_cancel_left₀ (kappa2D_pos hα).ne']
  refine ((tendsto_integral_besselJ_zero_mul_one ht).sub_const _).congr fun R ↦ by
    linarith [intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      ((continuous_besselJ_prod t).intervalIntegrable 0 (α / 2))
      ((continuous_besselJ_prod t).intervalIntegrable (α / 2) R)]

/-! ### 5. Step 1 of Lemma 1 -/

/-- **Step 1 of Lemma 1** (Eqs. (48), (49)): for sufficiently large `α > N` and all
`t ≥ 1 / 2`, `|υ̂(+∞, t) - κ_α υ̂(α, t)|` satisfies both the oscillatory tail bound (Eq. (48)) and
the uniform bound `V₁` (Eq. (49)). -/
theorem lemma_1_step1 :
    ∃ N > (1 : ℝ), ∃ C > (0 : ℝ), ∃ V₁ > (0 : ℝ),
      ∀ α > N, ∀ t ≥ (1 / 2 : ℝ),
        |upsilonHatInf t - kappa2D α * upsilonHat α t| ≤
          (Real.pi * √t)⁻¹ *
            (Real.pi * C / α + |siTail (α * |1 - t| / 2)| +
              |Real.cosineIntegral (α * (1 + t) / 2)|) ∧
        |upsilonHatInf t - kappa2D α * upsilonHat α t| ≤ V₁ := by
  obtain ⟨N₁, hN₁, C₁, hC₁, hH⟩ := exists_besselJ_asymptotic_zero_one
  set N : ℝ := 4 * N₁ ^ 2
  have hN : 1 < N := by dsimp [N]; nlinarith
  set C : ℝ := C₁ ^ 2 / N₁ ^ 2 + 6 * C₁ * √(2 / Real.pi)
  set V₁ : ℝ := (Real.pi * √(1 / 2))⁻¹ * (Real.pi * C + (Real.pi + 2) + 2)
  refine ⟨N, hN, C, by positivity, V₁, by positivity, fun α hα t ht ↦ ?_⟩
  have hα0 : 0 < α := zero_lt_one.trans (hN.trans hα)
  have ht0 : 0 < t := by linarith
  have h4 : 4 * N₁ < α := by dsimp [N] at hα; nlinarith
  have h4_gt : 4 < α := by linarith
  have hA : N₁ < α / 2 := by linarith
  have hAt : N₁ < (α / 2) * t := by nlinarith
  obtain ⟨L, hL_lim, hL_bd⟩ := besselJ_prod_hankel_decomp hN₁ hH ht0 hA hAt
  rw [tendsto_nhds_unique (tendsto_integral_besselJ_zero_mul_one_tail ht0.le hα0) hL_lim]
  have ht32 : t ^ (-(3 / 2 : ℝ)) ≤ 2 * (√t)⁻¹ := by
    rw [show -(3 / 2 : ℝ) = (-1 : ℝ) + -(1 / 2 : ℝ) by norm_num, Real.rpow_add ht0,
      Real.rpow_neg_one, Real.rpow_neg ht0.le, ← Real.sqrt_eq_rpow]
    exact mul_le_mul_of_nonneg_right
      ((inv_le_comm₀ ht0 two_pos).mpr (by linarith)) (by positivity)
  have ht12 : t ^ (-(1 / 2 : ℝ)) = (√t)⁻¹ := by rw [Real.rpow_neg ht0.le, ← Real.sqrt_eq_rpow]
  have h1 : 4 / α < 1 / N₁ ^ 2 := by
    rw [div_lt_div_iff₀ hα0 (pow_pos (zero_lt_one.trans hN₁) 2)]; dsimp [N] at hα; linarith
  have hrem1 : C₁ ^ 2 * t ^ (-(3 / 2 : ℝ)) / (2 * (α / 2) ^ 2) ≤ (C₁ ^ 2 / N₁ ^ 2) / (α * √t) :=
    calc C₁ ^ 2 * t ^ (-(3 / 2 : ℝ)) / (2 * (α / 2) ^ 2)
        ≤ C₁ ^ 2 * (2 * (√t)⁻¹) * (2 / α ^ 2) := by
          rw [show C₁ ^ 2 * t ^ (-(3 / 2 : ℝ)) / (2 * (α / 2) ^ 2) =
            C₁ ^ 2 * t ^ (-(3 / 2 : ℝ)) * (2 / α ^ 2) by ring]; gcongr
      _ = (C₁ ^ 2 / (α * √t)) * (4 / α) := by
          field_simp [hα0.ne', (Real.sqrt_pos.mpr ht0).ne']; ring
      _ ≤ (C₁ ^ 2 / (α * √t)) * (1 / N₁ ^ 2) := by gcongr
      _ = (C₁ ^ 2 / N₁ ^ 2) / (α * √t) := by ring
  have hrem2 : C₁ * √(2 / Real.pi) * (t ^ (-(3 / 2 : ℝ)) + t ^ (-(1 / 2 : ℝ))) / (α / 2) ≤
      (6 * C₁ * √(2 / Real.pi)) / (α * √t) := by
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add ht32 ht12.le)
      (by positivity)) (by positivity)).trans_eq ?_
    field_simp [hα0.ne', (Real.sqrt_pos.mpr ht0).ne']; ring
  have hmain_bd : |L| ≤ (Real.pi * √t)⁻¹ *
      (Real.pi * C / α + |siTail (α * |1 - t| / 2)| +
        |Real.cosineIntegral (α * (1 + t) / 2)|) := by
    rw [show α / 2 * |1 - t| = α * |1 - t| / 2 by ring,
      show α / 2 * (1 + t) = α * (1 + t) / 2 by ring] at hL_bd
    have hC_eq : (Real.pi * √t)⁻¹ * (Real.pi * C / α) =
        (C₁ ^ 2 / N₁ ^ 2) / (α * √t) + (6 * C₁ * √(2 / Real.pi)) / (α * √t) := by
      dsimp [C]; field_simp [Real.pi_ne_zero, hα0.ne', (Real.sqrt_pos.mpr ht0).ne']
    linarith [hL_bd, hrem1, hrem2]
  refine ⟨hmain_bd, hmain_bd.trans ?_⟩
  have hsq : (Real.pi * √t)⁻¹ ≤ (Real.pi * √(1 / 2))⁻¹ :=
    inv_anti₀ (mul_pos Real.pi_pos (Real.sqrt_pos.mpr (by norm_num)))
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ht) Real.pi_pos.le)
  have hpiC : Real.pi * C / α ≤ Real.pi * C := div_le_self (by positivity) (hN.trans hα).le
  have hci : |Real.cosineIntegral (α * (1 + t) / 2)| ≤ 2 :=
    (abs_cosineIntegral_le_two_div (by nlinarith)).trans (div_le_self zero_le_two (by linarith))
  have hsi := abs_siTail_le (α * |1 - t| / 2)
  dsimp [V₁]; exact mul_le_mul hsq (by linarith) (by positivity) (by positivity)

end Papers.arxiv_2603_28235
