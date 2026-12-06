module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juliane Rosemeier, Rupert Klein, "A
   WKB-related time-stepping scheme for differential equations describing oscillatory systems",
   arXiv:2606.13807, https://arxiv.org/abs/2606.13807. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.Trapezoidal
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Mollifier Smoothing and Composite Trapezoidal Quadrature

This module formalizes the compactly supported smooth mollifier kernel, continuous convolution
smoothing, quantitative high-frequency oscillation attenuation, and composite trapezoidal
quadrature discretization for oscillatory systems, under standard Lean axioms:

1. **Compactly supported $C^\infty$ bump kernel** (`unnormalizedBump`, `bumpMass`, `wkbKernel`):
   nonnegativity, symmetry (`wkbKernel (-s) = wkbKernel s`), compact support in $[-1/2, 1/2]$ with
   boundary vanishing at $\pm 1/2$, $C^\infty$ regularity via `expNegInvGlue`, strict positivity of
   the normalization mass `bumpMass`, and unit $L^1(\mathbb{R})$ mass (`integral_wkbKernel_eq_one`,
   `integral_univ_wkbKernel_eq_one`, `l1_norm_wkbKernel_eq_one`).
2. **Continuous convolution smoothing** (`smoothData`): linearity, monotonicity, $L^\infty$
   stability (`abs_smoothData_sub_le`), vanishing first moment (`integral_mul_wkbKernel_eq_zero`),
   exact preservation of affine trends (`smoothData_affine`), and quantitative
   $O((\omega \eta)^{-2})$ attenuation of high-frequency cosine and sine modes
   (`abs_smoothData_cos_le`, `abs_smoothData_sin_le`) proved via two integrations by parts.
3. **Discrete trapezoidal quadrature and scaled kernel** (`discreteSmoothGrid`, `scaledRho`,
   `discreteSmoothData`): uniform grid discretization in $[-\eta/2, \eta/2]$, equivalence with
   `intervalIntegral.compositeTrapezoidal` (`discreteSmoothData_eq_compositeTrapezoidal`) showing
   that boundary vanishing $\rho(\pm 1/2) = 0$ eliminates the endpoint factor $1/2$, and
   $O(\Delta t^2)$ quadrature convergence (`abs_smoothData_sub_discreteSmoothData_le`).

## Main declarations

* `Papers.arxiv_2606_13807.unnormalizedBump`, `Papers.arxiv_2606_13807.unnormalizedBump_nonneg`,
  `Papers.arxiv_2606_13807.unnormalizedBump_pos_of_abs_lt`,
  `Papers.arxiv_2606_13807.unnormalizedBump_eq_zero_of_abs_ge`,
  `Papers.arxiv_2606_13807.unnormalizedBump_even`,
  `Papers.arxiv_2606_13807.unnormalizedBump_boundary_pos`,
  `Papers.arxiv_2606_13807.unnormalizedBump_boundary_neg`,
  `Papers.arxiv_2606_13807.continuous_unnormalizedBump`,
  `Papers.arxiv_2606_13807.contDiff_unnormalizedBump`,
  `Papers.arxiv_2606_13807.bumpMass`, `Papers.arxiv_2606_13807.bumpMass_pos`.
* `Papers.arxiv_2606_13807.wkbKernel`, `Papers.arxiv_2606_13807.wkbKernel_nonneg`,
  `Papers.arxiv_2606_13807.wkbKernel_pos_of_abs_lt`, `Papers.arxiv_2606_13807.wkbKernel_even`,
  `Papers.arxiv_2606_13807.wkbKernel_eq_zero_of_abs_ge`,
  `Papers.arxiv_2606_13807.wkbKernel_boundary_pos`,
  `Papers.arxiv_2606_13807.wkbKernel_boundary_neg`,
  `Papers.arxiv_2606_13807.continuous_wkbKernel`, `Papers.arxiv_2606_13807.contDiff_wkbKernel`,
  `Papers.arxiv_2606_13807.hasCompactSupport_wkbKernel`,
  `Papers.arxiv_2606_13807.integrable_wkbKernel`,
  `Papers.arxiv_2606_13807.integral_wkbKernel_eq_one`,
  `Papers.arxiv_2606_13807.integral_univ_wkbKernel_eq_one`,
  `Papers.arxiv_2606_13807.l1_norm_wkbKernel_eq_one`.
* `Papers.arxiv_2606_13807.smoothData`, `Papers.arxiv_2606_13807.smoothData_eq_integral_unit`,
  `Papers.arxiv_2606_13807.smoothData_const`, `Papers.arxiv_2606_13807.smoothData_add`,
  `Papers.arxiv_2606_13807.smoothData_smul`, `Papers.arxiv_2606_13807.smoothData_sub`,
  `Papers.arxiv_2606_13807.smoothData_mono`,
  `Papers.arxiv_2606_13807.integral_mul_wkbKernel_eq_zero`,
  `Papers.arxiv_2606_13807.smoothData_affine`, `Papers.arxiv_2606_13807.abs_smoothData_sub_le`,
  `Papers.arxiv_2606_13807.abs_smoothData_sub_affine_le`,
  `Papers.arxiv_2606_13807.wkbKernelSecondDerivL1`,
  `Papers.arxiv_2606_13807.wkbKernelSecondDerivL1_nonneg`,
  `Papers.arxiv_2606_13807.abs_smoothData_cos_le`,
  `Papers.arxiv_2606_13807.abs_smoothData_sin_le`.
* `Papers.arxiv_2606_13807.discreteSmoothGrid`,
  `Papers.arxiv_2606_13807.discreteSmoothGrid_zero`,
  `Papers.arxiv_2606_13807.discreteSmoothGrid_end`,
  `Papers.arxiv_2606_13807.discreteSmoothGrid_eq_trapezoidalNode`,
  `Papers.arxiv_2606_13807.scaledRho`, `Papers.arxiv_2606_13807.scaledRho_eq_algorithm10`,
  `Papers.arxiv_2606_13807.scaledRho_zero_boundary`,
  `Papers.arxiv_2606_13807.scaledRho_end_boundary`, `Papers.arxiv_2606_13807.scaledRho_nonneg`,
  `Papers.arxiv_2606_13807.discreteSmoothData`,
  `Papers.arxiv_2606_13807.discreteSmoothData_eq_sum_scaledRho`,
  `Papers.arxiv_2606_13807.discreteSmoothData_eq_sum_Ico`,
  `Papers.arxiv_2606_13807.discreteSmoothData_eq_sum_range`,
  `Papers.arxiv_2606_13807.discreteSmoothData_eq_compositeTrapezoidal`,
  `Papers.arxiv_2606_13807.abs_smoothData_sub_discreteSmoothData_le`.

## Source correspondence

Formalizes Section 4.3 (`Smoothing of the amplitude and phase data`, eqs. (30)–(32)) and
Algorithm 10 (`main.tex` lines 1689–1707, `Scaled Kernel Function`, `scaled_rho`) of
`main.tex` (`arXiv:2606.13807`).

## Formalization Notes

`bumpMass` and `wkbKernel` use the exact integral normalization
`∫ s in (-1 / 2)..(1 / 2), unnormalizedBump s` rather than Algorithm 10 line 1693's 16-digit
floating-point constant `0.007029858406609657`, matching Section 4.3 (`main.tex` line 564,
`‖ρ‖_{L^1(ℝ)} = 1`), and `eta > 0` is guarded explicitly wherever division by `eta` occurs.
-/

public section

namespace Papers.arxiv_2606_13807

open Filter MeasureTheory Set
open scoped Topology Interval

/-! ### 1. Unnormalized Bump Kernel and Normalization Mass -/

section BumpKernel

/-- Unnormalized smooth bump kernel `exp(1 / ((s - 1/2) * (s + 1/2)))` for `|s| < 1/2` and `0`
otherwise. -/
@[expose]
noncomputable def unnormalizedBump (s : ℝ) : ℝ :=
  if |s| < 1 / 2 then Real.exp (1 / ((s - 1 / 2) * (s + 1 / 2))) else 0

/-- Definitional unfolding of `unnormalizedBump`. -/
theorem unnormalizedBump_def :
    unnormalizedBump = fun s : ℝ ↦
      if |s| < 1 / 2 then Real.exp (1 / ((s - 1 / 2) * (s + 1 / 2))) else 0 := rfl

/-- Pointwise evaluation of `unnormalizedBump`. -/
@[simp, grind =]
theorem unnormalizedBump_apply (s : ℝ) :
    unnormalizedBump s =
      if |s| < 1 / 2 then Real.exp (1 / ((s - 1 / 2) * (s + 1 / 2))) else 0 := rfl

/-- Pointwise nonnegativity of `unnormalizedBump`. -/
theorem unnormalizedBump_nonneg (s : ℝ) : 0 ≤ unnormalizedBump s := by
  rw [unnormalizedBump_apply]
  split_ifs
  · exact (Real.exp_pos _).le
  · exact le_rfl

/-- Strict positivity of `unnormalizedBump s` on the open interval `(-1 / 2, 1 / 2)`. -/
theorem unnormalizedBump_pos_of_abs_lt {s : ℝ} (hs : |s| < 1 / 2) : 0 < unnormalizedBump s := by
  rw [unnormalizedBump_apply]
  split_ifs
  exact Real.exp_pos _

/-- Vanishing of `unnormalizedBump s` outside `(-1 / 2, 1 / 2)`. -/
theorem unnormalizedBump_eq_zero_of_abs_ge {s : ℝ} (hs : 1 / 2 ≤ |s|) :
    unnormalizedBump s = 0 := by
  rw [unnormalizedBump_apply]
  split_ifs with h
  · linarith
  · rfl

/-- Even symmetry `unnormalizedBump (-s) = unnormalizedBump s`. -/
theorem unnormalizedBump_even (s : ℝ) : unnormalizedBump (-s) = unnormalizedBump s := by
  simp only [unnormalizedBump_apply, abs_neg]
  split_ifs
  · congr 1
    ring
  · rfl

/-- Vanishing of `unnormalizedBump` at the right endpoint `1 / 2`. -/
theorem unnormalizedBump_boundary_pos : unnormalizedBump (1 / 2) = 0 :=
  unnormalizedBump_eq_zero_of_abs_ge (by norm_num)

/-- Vanishing of `unnormalizedBump` at the left endpoint `-1 / 2`. -/
theorem unnormalizedBump_boundary_neg : unnormalizedBump (-1 / 2) = 0 :=
  unnormalizedBump_eq_zero_of_abs_ge (by norm_num)

/-- Representation of `unnormalizedBump s` as `expNegInvGlue (1 / 4 - s ^ 2)`. -/
private lemma unnormalizedBump_eq_expNegInvGlue (s : ℝ) :
    unnormalizedBump s = expNegInvGlue (1 / 4 - s ^ 2) := by
  rw [unnormalizedBump_apply, expNegInvGlue]
  by_cases hs : |s| < 1 / 2
  · have hsq : s ^ 2 < 1 / 4 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg s]
    have hnot : ¬ (1 / 4 - s ^ 2 ≤ 0) := by linarith
    simp only [hs, ↓reduceIte, hnot]
    rw [one_div, show (s - 1 / 2) * (s + 1 / 2) = -(1 / 4 - s ^ 2) by ring, inv_neg]
  · have hge : 1 / 2 ≤ |s| := le_of_not_gt hs
    have hsq : 1 / 4 ≤ s ^ 2 := by
      rw [← sq_abs]
      nlinarith
    have hle : 1 / 4 - s ^ 2 ≤ 0 := by linarith
    simp only [hs, ↓reduceIte, hle]

/-- Smoothness (`C^∞`) of `unnormalizedBump` on `ℝ`. -/
theorem contDiff_unnormalizedBump : ContDiff ℝ (⊤ : ℕ∞) unnormalizedBump := by
  have h_eq : unnormalizedBump = fun s : ℝ ↦ expNegInvGlue (1 / 4 - s ^ 2) :=
    funext unnormalizedBump_eq_expNegInvGlue
  rw [h_eq]
  exact expNegInvGlue.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2))

/-- Continuity of `unnormalizedBump` on `ℝ`. -/
theorem continuous_unnormalizedBump : Continuous unnormalizedBump :=
  contDiff_unnormalizedBump.continuous

/-- Normalization mass `∫ s in (-1 / 2)..(1 / 2), unnormalizedBump s`. -/
@[expose]
noncomputable def bumpMass : ℝ :=
  ∫ s in (-1 / 2 : ℝ)..(1 / 2), unnormalizedBump s

/-- Definitional unfolding of `bumpMass`. -/
theorem bumpMass_def : bumpMass = ∫ s in (-1 / 2 : ℝ)..(1 / 2), unnormalizedBump s := rfl

/-- Strict positivity of the normalization integral
`∫ s in (-1 / 2)..(1 / 2), unnormalizedBump s`. -/
theorem bumpMass_pos : 0 < ∫ s in (-1 / 2 : ℝ)..(1 / 2), unnormalizedBump s :=
  intervalIntegral.intervalIntegral_pos_of_pos_on
    (continuous_unnormalizedBump.intervalIntegrable (-1 / 2) (1 / 2))
    (fun _ hs ↦ unnormalizedBump_pos_of_abs_lt (abs_lt.mpr ⟨by linarith [hs.1], hs.2⟩))
    (by norm_num)

end BumpKernel

/-! ### 2. Normalized WKB Smoothing Kernel -/

section NormalizedKernel

/-- Unit-$L^1$-normalized smooth smoothing kernel `ρ(s) = bumpMass⁻¹ * unnormalizedBump s`
supported in `[-1 / 2, 1 / 2]`. -/
@[expose]
noncomputable def wkbKernel (s : ℝ) : ℝ :=
  bumpMass⁻¹ * unnormalizedBump s

/-- Definitional unfolding of `wkbKernel`. -/
theorem wkbKernel_def : wkbKernel = fun s : ℝ ↦ bumpMass⁻¹ * unnormalizedBump s := rfl

/-- Pointwise evaluation of `wkbKernel`. -/
@[simp, grind =]
theorem wkbKernel_apply (s : ℝ) : wkbKernel s = bumpMass⁻¹ * unnormalizedBump s := rfl

/-- Pointwise nonnegativity of `wkbKernel`. -/
theorem wkbKernel_nonneg (s : ℝ) : 0 ≤ wkbKernel s :=
  mul_nonneg (inv_nonneg.mpr bumpMass_pos.le) (unnormalizedBump_nonneg s)

/-- Strict positivity of `wkbKernel s` on `(-1 / 2, 1 / 2)`. -/
theorem wkbKernel_pos_of_abs_lt {s : ℝ} (hs : |s| < 1 / 2) : 0 < wkbKernel s :=
  mul_pos (inv_pos.mpr bumpMass_pos) (unnormalizedBump_pos_of_abs_lt hs)

/-- Even symmetry `wkbKernel (-s) = wkbKernel s`. -/
theorem wkbKernel_even (s : ℝ) : wkbKernel (-s) = wkbKernel s := by
  simp only [wkbKernel_apply, unnormalizedBump_even]

/-- Vanishing of `wkbKernel s` whenever `1 / 2 ≤ |s|`. -/
theorem wkbKernel_eq_zero_of_abs_ge {s : ℝ} (hs : 1 / 2 ≤ |s|) : wkbKernel s = 0 := by
  simp only [wkbKernel_apply, unnormalizedBump_eq_zero_of_abs_ge hs, mul_zero]

/-- Vanishing of `wkbKernel` at the right endpoint `1 / 2`. -/
theorem wkbKernel_boundary_pos : wkbKernel (1 / 2) = 0 :=
  wkbKernel_eq_zero_of_abs_ge (by norm_num)

/-- Vanishing of `wkbKernel` at the left endpoint `-1 / 2`. -/
theorem wkbKernel_boundary_neg : wkbKernel (-1 / 2) = 0 :=
  wkbKernel_eq_zero_of_abs_ge (by norm_num)

/-- Smoothness (`C^∞`) of `wkbKernel` on `ℝ`. -/
theorem contDiff_wkbKernel : ContDiff ℝ (⊤ : ℕ∞) wkbKernel := by
  rw [wkbKernel_def]
  exact contDiff_const.mul contDiff_unnormalizedBump

/-- Continuity of `wkbKernel` on `ℝ`. -/
theorem continuous_wkbKernel : Continuous wkbKernel :=
  contDiff_wkbKernel.continuous

/-- Compact support of `wkbKernel`. -/
theorem hasCompactSupport_wkbKernel : HasCompactSupport wkbKernel := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -1 / 2) (b := 1 / 2))
    fun s hs ↦ ?_
  rw [Function.mem_support] at hs
  by_contra hmem
  have hge : 1 / 2 ≤ |s| := by
    by_contra! hlt
    exact hmem ⟨by linarith [(abs_lt.mp hlt).1], (abs_lt.mp hlt).2.le⟩
  exact hs (wkbKernel_eq_zero_of_abs_ge hge)

/-- Lebesgue integrability of `wkbKernel` on `ℝ`. -/
theorem integrable_wkbKernel : Integrable wkbKernel volume :=
  continuous_wkbKernel.integrable_of_hasCompactSupport hasCompactSupport_wkbKernel

/-- Unit integral of `wkbKernel` over `[-1 / 2, 1 / 2]`. -/
theorem integral_wkbKernel_eq_one : ∫ s in (-1 / 2 : ℝ)..(1 / 2), wkbKernel s = 1 := by
  have hbm : bumpMass ≠ 0 := bumpMass_pos.ne'
  simp_rw [wkbKernel_apply]
  rw [intervalIntegral.integral_const_mul, ← bumpMass_def, inv_mul_cancel₀ hbm]

/-- Unit integral of `wkbKernel` over `ℝ`. -/
theorem integral_univ_wkbKernel_eq_one : ∫ s : ℝ, wkbKernel s = 1 := by
  have hsupp : Function.support wkbKernel ⊆ Ioc (-1 / 2 : ℝ) (1 / 2) := by
    intro s hs
    rw [Function.mem_support] at hs
    have hlt : |s| < 1 / 2 := by
      by_contra! hge
      exact hs (wkbKernel_eq_zero_of_abs_ge hge)
    exact ⟨by linarith [(abs_lt.mp hlt).1], (abs_lt.mp hlt).2.le⟩
  rw [← intervalIntegral.integral_eq_integral_of_support_subset hsupp, integral_wkbKernel_eq_one]

/-- Unit $L^1(\mathbb{R})$ norm `∫ s : ℝ, |wkbKernel s| = 1`. -/
theorem l1_norm_wkbKernel_eq_one : ∫ s : ℝ, |wkbKernel s| = 1 := by
  simp_rw [abs_of_nonneg (wkbKernel_nonneg _), integral_univ_wkbKernel_eq_one]

end NormalizedKernel

/-! ### 3. Continuous Convolution Smoothing and High-Frequency Attenuation -/

section ContinuousSmoothing

/-- Continuous convolution smoothing of `f` over window width `eta`:
`eta⁻¹ * ∫ s in (-(eta / 2))..(eta / 2), wkbKernel (s / eta) * f (t + s)`. -/
@[expose]
noncomputable def smoothData (eta : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  eta⁻¹ * ∫ s in (-(eta / 2))..(eta / 2), wkbKernel (s / eta) * f (t + s)

/-- Definitional unfolding of `smoothData`. -/
theorem smoothData_def (eta : ℝ) (f : ℝ → ℝ) :
    smoothData eta f = fun t ↦
      eta⁻¹ * ∫ s in (-(eta / 2))..(eta / 2), wkbKernel (s / eta) * f (t + s) := rfl

/-- Pointwise evaluation of `smoothData`. -/
@[simp, grind =]
theorem smoothData_apply (eta : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    smoothData eta f t =
      eta⁻¹ * ∫ s in (-(eta / 2))..(eta / 2), wkbKernel (s / eta) * f (t + s) := rfl

/-- Rescaled unit-interval representation of `smoothData` for `eta ≠ 0`. -/
theorem smoothData_eq_integral_unit {eta : ℝ} (heta : eta ≠ 0) (f : ℝ → ℝ) (t : ℝ) :
    smoothData eta f t = ∫ u in (-1 / 2 : ℝ)..(1 / 2), wkbKernel u * f (t + eta * u) := by
  rw [smoothData_apply]
  have hcomp := intervalIntegral.integral_comp_div
    (fun u : ℝ ↦ wkbKernel u * f (t + eta * u)) heta (a := -(eta / 2)) (b := eta / 2)
  have heq : (∫ s in (-(eta / 2))..(eta / 2), wkbKernel (s / eta) * f (t + eta * (s / eta))) =
      ∫ s in (-(eta / 2))..(eta / 2), wkbKernel (s / eta) * f (t + s) :=
    intervalIntegral.integral_congr fun s _ ↦ by rw [mul_div_cancel₀ s heta]
  rw [← heq, hcomp, smul_eq_mul, inv_mul_cancel_left₀ heta,
    show -(eta / 2) / eta = (-1 / 2 : ℝ) by field_simp,
    show (eta / 2) / eta = (1 / 2 : ℝ) by field_simp]

/-- Interval integrability of the weighted integrand `s ↦ wkbKernel (s / eta) * f (t + s)`. -/
private lemma intervalIntegrable_wkbKernel_mul {eta : ℝ} {f : ℝ → ℝ} {t : ℝ}
    (hf : IntervalIntegrable f volume (t - eta / 2) (t + eta / 2)) :
    IntervalIntegrable (fun s ↦ wkbKernel (s / eta) * f (t + s)) volume
      (-(eta / 2)) (eta / 2) := by
  have hshift : IntervalIntegrable (fun s ↦ f (t + s)) volume (-(eta / 2)) (eta / 2) := by
    have h1 := hf.comp_add_right t
    rw [show (fun x ↦ f (x + t)) = (fun s ↦ f (t + s)) from
        funext fun x ↦ congrArg f (add_comm x t),
      show t - eta / 2 - t = -(eta / 2) by ring, show t + eta / 2 - t = eta / 2 by ring] at h1
    exact h1
  exact hshift.continuousOn_mul
    (continuous_wkbKernel.comp (continuous_id.div_const eta)).continuousOn

/-- Preservation of constant functions under `smoothData` for `0 < eta`. -/
theorem smoothData_const {eta : ℝ} (heta : 0 < eta) (c t : ℝ) :
    smoothData eta (fun _ ↦ c) t = c := by
  rw [smoothData_eq_integral_unit heta.ne', intervalIntegral.integral_mul_const,
    integral_wkbKernel_eq_one, one_mul]

/-- Additivity of `smoothData` for interval-integrable functions. -/
theorem smoothData_add (eta : ℝ) {f g : ℝ → ℝ} {t : ℝ}
    (hf : IntervalIntegrable f volume (t - eta / 2) (t + eta / 2))
    (hg : IntervalIntegrable g volume (t - eta / 2) (t + eta / 2)) :
    smoothData eta (fun x ↦ f x + g x) t = smoothData eta f t + smoothData eta g t := by
  simp only [smoothData_apply, mul_add]
  rw [intervalIntegral.integral_add (intervalIntegrable_wkbKernel_mul hf)
    (intervalIntegrable_wkbKernel_mul hg), mul_add]

/-- Homogeneous scaling of `smoothData`. -/
theorem smoothData_smul (eta c : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    smoothData eta (fun x ↦ c * f x) t = c * smoothData eta f t := by
  simp only [smoothData_apply]
  rw [show (fun s ↦ wkbKernel (s / eta) * (c * f (t + s))) =
      fun s ↦ c * (wkbKernel (s / eta) * f (t + s)) from funext fun s ↦ by ring,
    intervalIntegral.integral_const_mul]
  ring

/-- Subtraction linearity of `smoothData` for interval-integrable functions. -/
theorem smoothData_sub (eta : ℝ) {f g : ℝ → ℝ} {t : ℝ}
    (hf : IntervalIntegrable f volume (t - eta / 2) (t + eta / 2))
    (hg : IntervalIntegrable g volume (t - eta / 2) (t + eta / 2)) :
    smoothData eta (fun x ↦ f x - g x) t = smoothData eta f t - smoothData eta g t := by
  simp only [smoothData_apply, mul_sub]
  rw [intervalIntegral.integral_sub (intervalIntegrable_wkbKernel_mul hf)
    (intervalIntegrable_wkbKernel_mul hg), mul_sub]

/-- Monotonicity of `smoothData` on `[t - eta / 2, t + eta / 2]` for `0 ≤ eta`. -/
theorem smoothData_mono {eta : ℝ} (heta : 0 ≤ eta) {f g : ℝ → ℝ} {t : ℝ}
    (hf : IntervalIntegrable f volume (t - eta / 2) (t + eta / 2))
    (hg : IntervalIntegrable g volume (t - eta / 2) (t + eta / 2))
    (hfg : ∀ x ∈ Icc (t - eta / 2) (t + eta / 2), f x ≤ g x) :
    smoothData eta f t ≤ smoothData eta g t := by
  rw [smoothData_apply, smoothData_apply]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr heta)
  refine intervalIntegral.integral_mono_on (by linarith) (intervalIntegrable_wkbKernel_mul hf)
    (intervalIntegrable_wkbKernel_mul hg) fun s hs ↦ ?_
  refine mul_le_mul_of_nonneg_left (hfg (t + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    (wkbKernel_nonneg _)

/-- Vanishing of the first moment `∫ s in (-1 / 2)..(1 / 2), s * wkbKernel s = 0` by oddness. -/
theorem integral_mul_wkbKernel_eq_zero :
    ∫ s in (-1 / 2 : ℝ)..(1 / 2), s * wkbKernel s = 0 := by
  have hcomp := intervalIntegral.integral_comp_mul_left
    (fun s : ℝ ↦ s * wkbKernel s) (by norm_num : (-1 : ℝ) ≠ 0) (a := -1 / 2) (b := 1 / 2)
  have hlhs : (∫ x in (-1 / 2 : ℝ)..(1 / 2), (-1 * x) * wkbKernel (-1 * x)) =
      -∫ s in (-1 / 2 : ℝ)..(1 / 2), s * wkbKernel s := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun x _ ↦ by rw [neg_one_mul, wkbKernel_even, neg_mul]
  have hrhs : ((-1 : ℝ)⁻¹ •
      ∫ x in ((-1 : ℝ) * (-1 / 2))..((-1 : ℝ) * (1 / 2)), x * wkbKernel x) =
      ∫ s in (-1 / 2 : ℝ)..(1 / 2), s * wkbKernel s := by
    rw [show (-1 : ℝ) * (-1 / 2) = (1 / 2 : ℝ) by norm_num,
      show (-1 : ℝ) * (1 / 2) = (-1 / 2 : ℝ) by norm_num,
      intervalIntegral.integral_symm (-1 / 2) (1 / 2), smul_eq_mul]
    ring
  rw [hlhs, hrhs] at hcomp
  linarith

/-- Exact preservation of affine functions `x ↦ α + β * x` under `smoothData` for `0 < eta`. -/
theorem smoothData_affine {eta : ℝ} (heta : 0 < eta) (α β t : ℝ) :
    smoothData eta (fun x ↦ α + β * x) t = α + β * t := by
  rw [smoothData_eq_integral_unit heta.ne']
  have h_eq : (fun u : ℝ ↦ wkbKernel u * (α + β * (t + eta * u))) =
      fun u : ℝ ↦ (α + β * t) * wkbKernel u + (β * eta) * (u * wkbKernel u) := by
    ext u
    ring
  have h1 : IntervalIntegrable (fun u : ℝ ↦ (α + β * t) * wkbKernel u) volume (-1 / 2) (1 / 2) :=
    (continuous_const.mul continuous_wkbKernel).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun u : ℝ ↦ (β * eta) * (u * wkbKernel u))
      volume (-1 / 2) (1 / 2) :=
    (continuous_const.mul (continuous_id.mul continuous_wkbKernel)).intervalIntegrable _ _
  rw [h_eq, intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_wkbKernel_eq_one,
    integral_mul_wkbKernel_eq_zero]
  ring

/-- Uniform stability bound `|smoothData eta f t - smoothData eta g t| ≤ M` when `|f - g| ≤ M` on
`[t - eta / 2, t + eta / 2]`. -/
theorem abs_smoothData_sub_le {eta M : ℝ} (heta : 0 < eta) {f g : ℝ → ℝ} {t : ℝ}
    (hf : IntervalIntegrable f volume (t - eta / 2) (t + eta / 2))
    (hg : IntervalIntegrable g volume (t - eta / 2) (t + eta / 2))
    (hfg : ∀ x ∈ Icc (t - eta / 2) (t + eta / 2), |f x - g x| ≤ M) :
    |smoothData eta f t - smoothData eta g t| ≤ M := by
  have hconst : IntervalIntegrable (fun _ : ℝ ↦ M) volume (t - eta / 2) (t + eta / 2) :=
    intervalIntegrable_const
  have h_upper : smoothData eta f t ≤ smoothData eta g t + M := by
    have h_mono := smoothData_mono heta.le hf (hg.add hconst)
      fun x hx ↦ by linarith [(abs_le.mp (hfg x hx)).2]
    rwa [smoothData_add eta hg hconst, smoothData_const heta M t] at h_mono
  have h_lower : smoothData eta g t - M ≤ smoothData eta f t := by
    have h_mono := smoothData_mono heta.le (hg.sub hconst) hf
      fun x hx ↦ by linarith [(abs_le.mp (hfg x hx)).1]
    rwa [smoothData_sub eta hg hconst, smoothData_const heta M t] at h_mono
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Uniform approximation bound against an affine reference `α + β * x` on
`[t - eta / 2, t + eta / 2]`. -/
theorem abs_smoothData_sub_affine_le {eta M : ℝ} (heta : 0 < eta) {f : ℝ → ℝ} (α β t : ℝ)
    (hf : IntervalIntegrable f volume (t - eta / 2) (t + eta / 2))
    (hfg : ∀ x ∈ Icc (t - eta / 2) (t + eta / 2), |f x - (α + β * x)| ≤ M) :
    |smoothData eta f t - (α + β * t)| ≤ M := by
  have hg : IntervalIntegrable (fun x : ℝ ↦ α + β * x) volume (t - eta / 2) (t + eta / 2) :=
    (continuous_const.add (continuous_const.mul continuous_id)).intervalIntegrable _ _
  have hsub := abs_smoothData_sub_le heta hf hg hfg
  rwa [smoothData_affine heta α β t] at hsub

/-- $L^1([-1 / 2, 1 / 2])$ norm of the second derivative of `wkbKernel`. -/
@[expose]
noncomputable def wkbKernelSecondDerivL1 : ℝ :=
  ∫ u in (-1 / 2 : ℝ)..(1 / 2), |iteratedDeriv 2 wkbKernel u|

/-- Definitional unfolding of `wkbKernelSecondDerivL1`. -/
theorem wkbKernelSecondDerivL1_def :
    wkbKernelSecondDerivL1 =
      ∫ u in (-1 / 2 : ℝ)..(1 / 2), |iteratedDeriv 2 wkbKernel u| := rfl

/-- Nonnegativity of `wkbKernelSecondDerivL1`. -/
theorem wkbKernelSecondDerivL1_nonneg : 0 ≤ wkbKernelSecondDerivL1 :=
  intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ abs_nonneg _

/-- Vanishing of the first derivative of `wkbKernel` at `1 / 2`. -/
private lemma deriv_wkbKernel_boundary_pos : deriv wkbKernel (1 / 2) = 0 := by
  have hdiff : DifferentiableAt ℝ wkbKernel (1 / 2) :=
    contDiff_wkbKernel.differentiable (by simp) (1 / 2)
  have hwithin : HasDerivWithinAt wkbKernel (deriv wkbKernel (1 / 2)) (Ioi (1 / 2 : ℝ)) (1 / 2) :=
    hdiff.hasDerivAt.hasDerivWithinAt
  have hzero : HasDerivWithinAt wkbKernel 0 (Ioi (1 / 2 : ℝ)) (1 / 2) :=
    (hasDerivWithinAt_const (1 / 2 : ℝ) (Ioi (1 / 2 : ℝ)) (0 : ℝ)).congr
      (fun x hx ↦ wkbKernel_eq_zero_of_abs_ge (le_trans (le_of_lt hx) (le_abs_self x)))
      wkbKernel_boundary_pos
  exact (uniqueDiffWithinAt_Ioi (1 / 2 : ℝ)).eq_deriv _ hwithin hzero

/-- Vanishing of the first derivative of `wkbKernel` at `-1 / 2`. -/
private lemma deriv_wkbKernel_boundary_neg : deriv wkbKernel (-1 / 2) = 0 := by
  have hdiff : DifferentiableAt ℝ wkbKernel (-1 / 2) :=
    contDiff_wkbKernel.differentiable (by simp) (-1 / 2)
  have hwithin :
      HasDerivWithinAt wkbKernel (deriv wkbKernel (-1 / 2)) (Iio (-1 / 2 : ℝ)) (-1 / 2) :=
    hdiff.hasDerivAt.hasDerivWithinAt
  have hzero : HasDerivWithinAt wkbKernel 0 (Iio (-1 / 2 : ℝ)) (-1 / 2) :=
    (hasDerivWithinAt_const (-1 / 2 : ℝ) (Iio (-1 / 2 : ℝ)) (0 : ℝ)).congr
      (fun x hx ↦ wkbKernel_eq_zero_of_abs_ge (by linarith [neg_le_abs x, le_of_lt hx]))
      wkbKernel_boundary_neg
  exact (uniqueDiffWithinAt_Iio (-1 / 2 : ℝ)).eq_deriv _ hwithin hzero

/-- Derivative of `x ↦ lam⁻¹ * sin (θ + lam * x)`. -/
private lemma hasDerivAt_inv_mul_sin {lam : ℝ} (hlam : lam ≠ 0) (θ u : ℝ) :
    HasDerivAt (fun x ↦ lam⁻¹ * Real.sin (θ + lam * x)) (Real.cos (θ + lam * u)) u := by
  have hlin : HasDerivAt (fun x : ℝ ↦ θ + lam * x) lam u := by
    simpa using ((hasDerivAt_id u).const_mul lam).const_add θ
  have hmul := ((Real.hasDerivAt_sin (θ + lam * u)).comp u hlin).const_mul lam⁻¹
  have hfn : (fun y ↦ lam⁻¹ * (Real.sin ∘ fun x ↦ θ + lam * x) y) =
      fun x ↦ lam⁻¹ * Real.sin (θ + lam * x) := rfl
  rw [hfn, show lam⁻¹ * (Real.cos (θ + lam * u) * lam) = Real.cos (θ + lam * u) by
    field_simp] at hmul
  exact hmul

/-- Derivative of `x ↦ -lam⁻¹ * cos (θ + lam * x)`. -/
private lemma hasDerivAt_neg_inv_mul_cos {lam : ℝ} (hlam : lam ≠ 0) (θ u : ℝ) :
    HasDerivAt (fun x ↦ -lam⁻¹ * Real.cos (θ + lam * x)) (Real.sin (θ + lam * u)) u := by
  have hlin : HasDerivAt (fun x : ℝ ↦ θ + lam * x) lam u := by
    simpa using ((hasDerivAt_id u).const_mul lam).const_add θ
  have hmul := ((Real.hasDerivAt_cos (θ + lam * u)).comp u hlin).const_mul (-lam⁻¹)
  have hfn : (fun y ↦ -lam⁻¹ * (Real.cos ∘ fun x ↦ θ + lam * x) y) =
      fun x ↦ -lam⁻¹ * Real.cos (θ + lam * x) := rfl
  rw [hfn, show -lam⁻¹ * (-Real.sin (θ + lam * u) * lam) = Real.sin (θ + lam * u) by
    field_simp] at hmul
  exact hmul

/-- Differentiability of `deriv wkbKernel`. -/
private lemma differentiable_deriv_wkbKernel : Differentiable ℝ (deriv wkbKernel) := by
  rw [← iteratedDeriv_one]
  exact contDiff_wkbKernel.differentiable_iteratedDeriv 1 (by simp)

/-- Continuity of `iteratedDeriv 2 wkbKernel`. -/
private lemma continuous_iteratedDeriv_two_wkbKernel :
    Continuous (iteratedDeriv 2 wkbKernel) :=
  contDiff_wkbKernel.continuous_iteratedDeriv 2 (by simp)

/-- Derivative relation `HasDerivAt (deriv wkbKernel) (iteratedDeriv 2 wkbKernel u) u`. -/
private lemma hasDerivAt_deriv_wkbKernel (u : ℝ) :
    HasDerivAt (deriv wkbKernel) (iteratedDeriv 2 wkbKernel u) u := by
  have hρ''_eq : iteratedDeriv 2 wkbKernel = deriv (deriv wkbKernel) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact hρ''_eq ▸ (differentiable_deriv_wkbKernel u).hasDerivAt

/-- Scaled integration by parts on `[-1 / 2, 1 / 2]` when `u` vanishes at `±1 / 2`. -/
private lemma intervalIntegral_ibp_scaled_zero_boundary {u u' w v' : ℝ → ℝ} (c : ℝ)
    (hu : ∀ x ∈ [[(-1 / 2 : ℝ), 1 / 2]], HasDerivAt u (u' x) x)
    (hv : ∀ x ∈ [[(-1 / 2 : ℝ), 1 / 2]], HasDerivAt (fun x ↦ c * w x) (v' x) x)
    (hu' : IntervalIntegrable u' volume (-1 / 2) (1 / 2))
    (hv' : IntervalIntegrable v' volume (-1 / 2) (1 / 2))
    (hpos : u (1 / 2) = 0) (hneg : u (-1 / 2) = 0) :
    ∫ x in (-1 / 2 : ℝ)..(1 / 2), u x * v' x =
      -c * ∫ x in (-1 / 2 : ℝ)..(1 / 2), u' x * w x := by
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
  rw [hpos, hneg, zero_mul, zero_mul, sub_zero, zero_sub] at h
  have hpull : (∫ x in (-1 / 2 : ℝ)..(1 / 2), u' x * (c * w x)) =
      c * ∫ x in (-1 / 2 : ℝ)..(1 / 2), u' x * w x := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ ↦ by ring
  rw [h, hpull]
  ring

/-- Integration by parts for `∫ u in (-1 / 2)..(1 / 2), wkbKernel u * cos (θ + lam * u)`. -/
private lemma integral_wkbKernel_mul_cos_eq {lam : ℝ} (hlam : lam ≠ 0) (θ : ℝ) :
    (∫ u in (-1 / 2 : ℝ)..(1 / 2), wkbKernel u * Real.cos (θ + lam * u)) =
      -(lam⁻¹ ^ 2) *
        ∫ u in (-1 / 2 : ℝ)..(1 / 2), iteratedDeriv 2 wkbKernel u * Real.cos (θ + lam * u) := by
  have hρ_diff : Differentiable ℝ wkbKernel := contDiff_wkbKernel.differentiable (by simp)
  have hρ'_int : IntervalIntegrable (deriv wkbKernel) volume (-1 / 2) (1 / 2) :=
    differentiable_deriv_wkbKernel.continuous.intervalIntegrable _ _
  have hρ''_int : IntervalIntegrable (iteratedDeriv 2 wkbKernel) volume (-1 / 2) (1 / 2) :=
    continuous_iteratedDeriv_two_wkbKernel.intervalIntegrable _ _
  have hcos_int : IntervalIntegrable (fun u ↦ Real.cos (θ + lam * u)) volume (-1 / 2) (1 / 2) :=
    (Real.continuous_cos.comp (continuous_const.add (continuous_const.mul
      continuous_id))).intervalIntegrable _ _
  have hsin_int : IntervalIntegrable (fun u ↦ Real.sin (θ + lam * u)) volume (-1 / 2) (1 / 2) :=
    (Real.continuous_sin.comp (continuous_const.add (continuous_const.mul
      continuous_id))).intervalIntegrable _ _
  have hibp1 := intervalIntegral_ibp_scaled_zero_boundary lam⁻¹
    (fun u _ ↦ (hρ_diff u).hasDerivAt) (fun u _ ↦ hasDerivAt_inv_mul_sin hlam θ u)
    hρ'_int hcos_int wkbKernel_boundary_pos wkbKernel_boundary_neg
  have hibp2 := intervalIntegral_ibp_scaled_zero_boundary (-lam⁻¹)
    (fun u _ ↦ hasDerivAt_deriv_wkbKernel u) (fun u _ ↦ hasDerivAt_neg_inv_mul_cos hlam θ u)
    hρ''_int hsin_int deriv_wkbKernel_boundary_pos deriv_wkbKernel_boundary_neg
  rw [hibp1, hibp2]
  ring

/-- Integration by parts for `∫ u in (-1 / 2)..(1 / 2), wkbKernel u * sin (θ + lam * u)`. -/
private lemma integral_wkbKernel_mul_sin_eq {lam : ℝ} (hlam : lam ≠ 0) (θ : ℝ) :
    (∫ u in (-1 / 2 : ℝ)..(1 / 2), wkbKernel u * Real.sin (θ + lam * u)) =
      -(lam⁻¹ ^ 2) *
        ∫ u in (-1 / 2 : ℝ)..(1 / 2), iteratedDeriv 2 wkbKernel u * Real.sin (θ + lam * u) := by
  have hρ_diff : Differentiable ℝ wkbKernel := contDiff_wkbKernel.differentiable (by simp)
  have hρ'_int : IntervalIntegrable (deriv wkbKernel) volume (-1 / 2) (1 / 2) :=
    differentiable_deriv_wkbKernel.continuous.intervalIntegrable _ _
  have hρ''_int : IntervalIntegrable (iteratedDeriv 2 wkbKernel) volume (-1 / 2) (1 / 2) :=
    continuous_iteratedDeriv_two_wkbKernel.intervalIntegrable _ _
  have hsin_int : IntervalIntegrable (fun u ↦ Real.sin (θ + lam * u)) volume (-1 / 2) (1 / 2) :=
    (Real.continuous_sin.comp (continuous_const.add (continuous_const.mul
      continuous_id))).intervalIntegrable _ _
  have hcos_int : IntervalIntegrable (fun u ↦ Real.cos (θ + lam * u)) volume (-1 / 2) (1 / 2) :=
    (Real.continuous_cos.comp (continuous_const.add (continuous_const.mul
      continuous_id))).intervalIntegrable _ _
  have hibp1 := intervalIntegral_ibp_scaled_zero_boundary (-lam⁻¹)
    (fun u _ ↦ (hρ_diff u).hasDerivAt) (fun u _ ↦ hasDerivAt_neg_inv_mul_cos hlam θ u)
    hρ'_int hsin_int wkbKernel_boundary_pos wkbKernel_boundary_neg
  have hibp2 := intervalIntegral_ibp_scaled_zero_boundary lam⁻¹
    (fun u _ ↦ hasDerivAt_deriv_wkbKernel u) (fun u _ ↦ hasDerivAt_inv_mul_sin hlam θ u)
    hρ''_int hcos_int deriv_wkbKernel_boundary_pos deriv_wkbKernel_boundary_neg
  rw [hibp1, hibp2]
  ring

/-- Uniform bound on `|∫ u in (-1 / 2)..(1 / 2), iteratedDeriv 2 wkbKernel u * φ u|` whenever
`|φ u| ≤ 1`. -/
private lemma abs_integral_iteratedDeriv_two_wkbKernel_mul_le {φ : ℝ → ℝ}
    (hφ_cont : Continuous φ) (hφ_le : ∀ u, |φ u| ≤ 1) :
    |∫ u in (-1 / 2 : ℝ)..(1 / 2), iteratedDeriv 2 wkbKernel u * φ u| ≤
      wkbKernelSecondDerivL1 := by
  refine (intervalIntegral.abs_integral_le_integral_abs (by norm_num)).trans ?_
  rw [wkbKernelSecondDerivL1_def]
  refine intervalIntegral.integral_mono_on (by norm_num)
    ((continuous_iteratedDeriv_two_wkbKernel.mul hφ_cont).abs.intervalIntegrable (-1 / 2) (1 / 2))
    (continuous_iteratedDeriv_two_wkbKernel.abs.intervalIntegrable (-1 / 2) (1 / 2))
    fun u _ ↦ ?_
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hφ_le u)

/-- Quantitative $O((\omega \eta)^{-2})$ attenuation of cosine oscillations under `smoothData`. -/
theorem abs_smoothData_cos_le {eta omega : ℝ} (heta : 0 < eta) (homega : omega ≠ 0) (t : ℝ) :
    |smoothData eta (fun x ↦ Real.cos (omega * x)) t| ≤
      wkbKernelSecondDerivL1 * (omega * eta)⁻¹ ^ 2 := by
  have hlam : omega * eta ≠ 0 := mul_ne_zero homega heta.ne'
  rw [smoothData_eq_integral_unit heta.ne']
  have harg : (∫ u in (-1 / 2 : ℝ)..(1 / 2), wkbKernel u * Real.cos (omega * (t + eta * u))) =
      ∫ u in (-1 / 2 : ℝ)..(1 / 2), wkbKernel u * Real.cos (omega * t + (omega * eta) * u) :=
    intervalIntegral.integral_congr fun u _ ↦ by
      rw [show omega * (t + eta * u) = omega * t + (omega * eta) * u by ring]
  rw [harg, integral_wkbKernel_mul_cos_eq hlam (omega * t), abs_mul, abs_neg,
    abs_of_nonneg (sq_nonneg (omega * eta)⁻¹), mul_comm ((omega * eta)⁻¹ ^ 2)]
  exact mul_le_mul_of_nonneg_right
    (abs_integral_iteratedDeriv_two_wkbKernel_mul_le
      (φ := fun u ↦ Real.cos (omega * t + (omega * eta) * u))
      (Real.continuous_cos.comp (continuous_const.add (continuous_const.mul continuous_id)))
      fun u ↦ Real.abs_cos_le_one _)
    (sq_nonneg _)

/-- Quantitative $O((\omega \eta)^{-2})$ attenuation of sine oscillations under `smoothData`. -/
theorem abs_smoothData_sin_le {eta omega : ℝ} (heta : 0 < eta) (homega : omega ≠ 0) (t : ℝ) :
    |smoothData eta (fun x ↦ Real.sin (omega * x)) t| ≤
      wkbKernelSecondDerivL1 * (omega * eta)⁻¹ ^ 2 := by
  have hlam : omega * eta ≠ 0 := mul_ne_zero homega heta.ne'
  rw [smoothData_eq_integral_unit heta.ne']
  have harg : (∫ u in (-1 / 2 : ℝ)..(1 / 2), wkbKernel u * Real.sin (omega * (t + eta * u))) =
      ∫ u in (-1 / 2 : ℝ)..(1 / 2), wkbKernel u * Real.sin (omega * t + (omega * eta) * u) :=
    intervalIntegral.integral_congr fun u _ ↦ by
      rw [show omega * (t + eta * u) = omega * t + (omega * eta) * u by ring]
  rw [harg, integral_wkbKernel_mul_sin_eq hlam (omega * t), abs_mul, abs_neg,
    abs_of_nonneg (sq_nonneg (omega * eta)⁻¹), mul_comm ((omega * eta)⁻¹ ^ 2)]
  exact mul_le_mul_of_nonneg_right
    (abs_integral_iteratedDeriv_two_wkbKernel_mul_le
      (φ := fun u ↦ Real.sin (omega * t + (omega * eta) * u))
      (Real.continuous_sin.comp (continuous_const.add (continuous_const.mul continuous_id)))
      fun u ↦ Real.abs_sin_le_one _)
    (sq_nonneg _)

end ContinuousSmoothing

/-! ### 4. Discrete Trapezoidal Quadrature and Scaled Kernel Algorithm -/

section DiscreteQuadrature

/-- Uniform smoothing grid node `-(eta / 2) + i * dt` on `[-(eta / 2), eta / 2]`. -/
@[expose]
noncomputable def discreteSmoothGrid (eta dt : ℝ) (i : ℕ) : ℝ :=
  -(eta / 2) + (i : ℝ) * dt

/-- Definitional unfolding of `discreteSmoothGrid`. -/
theorem discreteSmoothGrid_def (eta dt : ℝ) :
    discreteSmoothGrid eta dt = fun i : ℕ ↦ -(eta / 2) + (i : ℝ) * dt := rfl

/-- Pointwise evaluation of `discreteSmoothGrid`. -/
@[simp, grind =]
theorem discreteSmoothGrid_apply (eta dt : ℝ) (i : ℕ) :
    discreteSmoothGrid eta dt i = -(eta / 2) + (i : ℝ) * dt := rfl

/-- Initial grid node `discreteSmoothGrid eta dt 0 = -(eta / 2)`. -/
theorem discreteSmoothGrid_zero (eta dt : ℝ) :
    discreteSmoothGrid eta dt 0 = -(eta / 2) := by
  simp

/-- Terminal grid node `discreteSmoothGrid eta dt K = eta / 2` when `eta = K * dt`. -/
theorem discreteSmoothGrid_end {eta dt : ℝ} {K : ℕ} (hK : eta = (K : ℝ) * dt) :
    discreteSmoothGrid eta dt K = eta / 2 := by
  rw [discreteSmoothGrid_apply, ← hK]
  ring

/-- Alignment of `discreteSmoothGrid` with `intervalIntegral.trapezoidalNode` on
`[-(eta / 2), eta / 2]`. -/
theorem discreteSmoothGrid_eq_trapezoidalNode {eta dt : ℝ} {K : ℕ}
    (hK_ne : K ≠ 0) (hK : eta = (K : ℝ) * dt) (i : ℕ) :
    discreteSmoothGrid eta dt i =
      intervalIntegral.trapezoidalNode (-(eta / 2)) (eta / 2) K i := by
  have hK_real : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK_ne
  rw [intervalIntegral.trapezoidalNode_def, intervalIntegral.trapezoidalStep_def,
    discreteSmoothGrid_apply]
  have hstep : (eta / 2 - -(eta / 2)) / (K : ℝ) = dt := by
    rw [hK]
    field_simp
    ring
  rw [hstep]

/-- Scaled smoothing kernel weights `eta⁻¹ * wkbKernel (discreteSmoothGrid eta dt i / eta)`. -/
@[expose]
noncomputable def scaledRho (eta dt : ℝ) (i : ℕ) : ℝ :=
  eta⁻¹ * wkbKernel (discreteSmoothGrid eta dt i / eta)

/-- Definitional unfolding of `scaledRho`. -/
theorem scaledRho_def (eta dt : ℝ) :
    scaledRho eta dt = fun i : ℕ ↦ eta⁻¹ * wkbKernel (discreteSmoothGrid eta dt i / eta) := rfl

/-- Pointwise evaluation of `scaledRho`. -/
@[simp, grind =]
theorem scaledRho_apply (eta dt : ℝ) (i : ℕ) :
    scaledRho eta dt i = eta⁻¹ * wkbKernel (discreteSmoothGrid eta dt i / eta) := rfl

/-- Equivalence of `scaledRho` with the piecewise loop specification of the scaled kernel
algorithm (`Algorithm 10`, `main.tex` lines 1689–1707) for `0 < eta`. -/
theorem scaledRho_eq_algorithm10 {eta : ℝ} (_heta : 0 < eta) (dt : ℝ) (i : ℕ) :
    scaledRho eta dt i =
      if -1 / 2 < |discreteSmoothGrid eta dt i / eta| ∧
          |discreteSmoothGrid eta dt i / eta| < 1 / 2
      then (bumpMass⁻¹ *
        Real.exp (1 / ((discreteSmoothGrid eta dt i / eta - 1 / 2) *
          (discreteSmoothGrid eta dt i / eta + 1 / 2)))) / eta
      else 0 := by
  rw [scaledRho_apply, wkbKernel_apply, unnormalizedBump_apply]
  split_ifs with h1 h2 h2
  · ring
  · exact False.elim (h2 ⟨by linarith [abs_nonneg (discreteSmoothGrid eta dt i / eta)], h1⟩)
  · exact False.elim (h1 h2.2)
  · ring

/-- Boundary vanishing `scaledRho eta dt 0 = 0` for `eta ≠ 0`. -/
theorem scaledRho_zero_boundary {eta : ℝ} (heta : eta ≠ 0) (dt : ℝ) :
    scaledRho eta dt 0 = 0 := by
  rw [scaledRho_apply, discreteSmoothGrid_zero,
    show -(eta / 2) / eta = (-1 / 2 : ℝ) by field_simp, wkbKernel_boundary_neg, mul_zero]

/-- Boundary vanishing `scaledRho eta dt K = 0` for `eta ≠ 0` and `eta = K * dt`. -/
theorem scaledRho_end_boundary {eta dt : ℝ} {K : ℕ}
    (heta : eta ≠ 0) (hK : eta = (K : ℝ) * dt) :
    scaledRho eta dt K = 0 := by
  rw [scaledRho_apply, discreteSmoothGrid_end hK,
    show (eta / 2) / eta = (1 / 2 : ℝ) by field_simp, wkbKernel_boundary_pos, mul_zero]

/-- Nonnegativity of `scaledRho` for `0 < eta`. -/
theorem scaledRho_nonneg {eta : ℝ} (heta : 0 < eta) (dt : ℝ) (i : ℕ) :
    0 ≤ scaledRho eta dt i :=
  mul_nonneg (inv_nonneg.mpr heta.le) (wkbKernel_nonneg _)

/-- Discrete trapezoidal quadrature approximation of `smoothData eta f t` on `[-(eta / 2), eta / 2]`
with step `dt` and `K + 1` grid nodes. -/
@[expose]
noncomputable def discreteSmoothData (eta dt : ℝ) (K : ℕ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  eta⁻¹ * ∑ i ∈ Finset.range (K + 1),
    wkbKernel (discreteSmoothGrid eta dt i / eta) * f (t + discreteSmoothGrid eta dt i) * dt

/-- Definitional unfolding of `discreteSmoothData`. -/
theorem discreteSmoothData_def (eta dt : ℝ) (K : ℕ) (f : ℝ → ℝ) :
    discreteSmoothData eta dt K f = fun t ↦
      eta⁻¹ * ∑ i ∈ Finset.range (K + 1),
        wkbKernel (discreteSmoothGrid eta dt i / eta) * f (t + discreteSmoothGrid eta dt i) * dt :=
  rfl

/-- Pointwise evaluation of `discreteSmoothData`. -/
@[simp, grind =]
theorem discreteSmoothData_apply (eta dt : ℝ) (K : ℕ) (f : ℝ → ℝ) (t : ℝ) :
    discreteSmoothData eta dt K f t =
      eta⁻¹ * ∑ i ∈ Finset.range (K + 1),
        wkbKernel (discreteSmoothGrid eta dt i / eta) * f (t + discreteSmoothGrid eta dt i) * dt :=
  rfl

/-- Representation of `discreteSmoothData` in terms of `scaledRho`. -/
theorem discreteSmoothData_eq_sum_scaledRho (eta dt : ℝ) (K : ℕ) (f : ℝ → ℝ) (t : ℝ) :
    discreteSmoothData eta dt K f t =
      ∑ i ∈ Finset.range (K + 1),
        scaledRho eta dt i * f (t + discreteSmoothGrid eta dt i) * dt := by
  rw [discreteSmoothData_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [scaledRho_apply]
  ring

/-- Interior-node representation of `discreteSmoothData`: because `wkbKernel (±1 / 2) = 0`, the
`i = 0` and `i = K` endpoint terms vanish when `K ≠ 0` and `eta = K * dt`. -/
theorem discreteSmoothData_eq_sum_Ico {eta dt : ℝ} {K : ℕ}
    (hK_ne : K ≠ 0) (hK : eta = (K : ℝ) * dt) (f : ℝ → ℝ) (t : ℝ) :
    discreteSmoothData eta dt K f t =
      eta⁻¹ * ∑ i ∈ Finset.Ico 1 K,
        wkbKernel (discreteSmoothGrid eta dt i / eta) *
          f (t + discreteSmoothGrid eta dt i) * dt := by
  by_cases heta : eta = 0
  · simp [heta]
  · rw [discreteSmoothData_apply]
    congr 1
    have hterm0 : wkbKernel (discreteSmoothGrid eta dt 0 / eta) *
        f (t + discreteSmoothGrid eta dt 0) * dt = 0 := by
      rw [discreteSmoothGrid_zero, show -(eta / 2) / eta = (-1 / 2 : ℝ) by field_simp,
        wkbKernel_boundary_neg, zero_mul, zero_mul]
    have htermK : wkbKernel (discreteSmoothGrid eta dt K / eta) *
        f (t + discreteSmoothGrid eta dt K) * dt = 0 := by
      rw [discreteSmoothGrid_end hK, show (eta / 2) / eta = (1 / 2 : ℝ) by field_simp,
        wkbKernel_boundary_pos, zero_mul, zero_mul]
    have hsplit : Finset.range K = insert 0 (Finset.Ico 1 K) := by
      rw [Finset.range_eq_Ico, ← Finset.insert_Ico_succ_left_eq_Ico (Nat.pos_of_ne_zero hK_ne)]
      rfl
    rw [Finset.sum_range_succ, hsplit, Finset.sum_insert (by simp), hterm0, htermK,
      zero_add, add_zero]

/-- Unweighted $K$-panel Riemann sum representation of `discreteSmoothData`: because the terminal
weight at `i = K` vanishes, the `(K + 1)`-point trapezoidal sum equals the `K`-point sum over
`Finset.range K`. -/
theorem discreteSmoothData_eq_sum_range {eta dt : ℝ} {K : ℕ}
    (hK : eta = (K : ℝ) * dt) (f : ℝ → ℝ) (t : ℝ) :
    discreteSmoothData eta dt K f t =
      eta⁻¹ * ∑ i ∈ Finset.range K,
        wkbKernel (discreteSmoothGrid eta dt i / eta) *
          f (t + discreteSmoothGrid eta dt i) * dt := by
  by_cases heta : eta = 0
  · simp [heta]
  · rw [discreteSmoothData_apply, Finset.sum_range_succ]
    have htermK : wkbKernel (discreteSmoothGrid eta dt K / eta) *
        f (t + discreteSmoothGrid eta dt K) * dt = 0 := by
      rw [discreteSmoothGrid_end hK, show (eta / 2) / eta = (1 / 2 : ℝ) by field_simp,
        wkbKernel_boundary_pos, zero_mul, zero_mul]
    rw [htermK, add_zero]

/-- Bridge between `discreteSmoothData` and `intervalIntegral.compositeTrapezoidal`: because
`wkbKernel (±1 / 2) = 0`, the endpoint weights `1 / 2` in the composite trapezoidal rule vanish
so `discreteSmoothData` equals `compositeTrapezoidal` applied to
`s ↦ eta⁻¹ * wkbKernel (s / eta) * f (t + s)`. -/
theorem discreteSmoothData_eq_compositeTrapezoidal {eta dt : ℝ} {K : ℕ}
    (hK_ne : K ≠ 0) (hK : eta = (K : ℝ) * dt) (f : ℝ → ℝ) (t : ℝ) :
    discreteSmoothData eta dt K f t =
      intervalIntegral.compositeTrapezoidal
        (fun s ↦ eta⁻¹ * wkbKernel (s / eta) * f (t + s)) (-(eta / 2)) (eta / 2) K := by
  have hK_real : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK_ne
  by_cases heta : eta = 0
  · have hdt : dt = 0 := (mul_eq_zero.mp (heta ▸ hK).symm).resolve_left hK_real
    simp [heta, hdt]
  · let g : ℝ → ℝ := fun s ↦ eta⁻¹ * wkbKernel (s / eta) * f (t + s)
    have htrap := intervalIntegral.compositeTrapezoidal_eq_step_mul_sum_Ico
      g (-(eta / 2)) (eta / 2) hK_ne
    have hstep : intervalIntegral.trapezoidalStep (-(eta / 2)) (eta / 2) K = dt := by
      rw [intervalIntegral.trapezoidalStep_def, hK]
      field_simp
      ring
    have hg_neg : g (-(eta / 2)) = 0 := by
      dsimp only [g]
      rw [show -(eta / 2) / eta = (-1 / 2 : ℝ) by field_simp, wkbKernel_boundary_neg,
        mul_zero, zero_mul]
    have hg_pos : g (eta / 2) = 0 := by
      dsimp only [g]
      rw [show (eta / 2) / eta = (1 / 2 : ℝ) by field_simp, wkbKernel_boundary_pos,
        mul_zero, zero_mul]
    have hsum_eq :
        (∑ i ∈ Finset.Ico 1 K,
          g (intervalIntegral.trapezoidalNode (-(eta / 2)) (eta / 2) K i)) =
          eta⁻¹ * ∑ i ∈ Finset.Ico 1 K,
            wkbKernel (discreteSmoothGrid eta dt i / eta) *
              f (t + discreteSmoothGrid eta dt i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← discreteSmoothGrid_eq_trapezoidalNode hK_ne hK i]
      dsimp only [g]
      ring
    rw [htrap, hstep, hg_neg, hg_pos, zero_add, zero_div, zero_add, hsum_eq,
      discreteSmoothData_eq_sum_Ico hK_ne hK f t, ← Finset.sum_mul]
    ring

/-- Second-order $O(\Delta t^2)$ quadrature convergence of `discreteSmoothData` to `smoothData`
whenever `s ↦ eta⁻¹ * wkbKernel (s / eta) * f (t + s)` is $C^2$ on `[-(eta / 2), eta / 2]`. -/
theorem abs_smoothData_sub_discreteSmoothData_le {eta dt M : ℝ} {K : ℕ}
    (heta : 0 < eta) (hK_ne : K ≠ 0) (hK : eta = (K : ℝ) * dt)
    {f f' f'' : ℝ → ℝ} {t : ℝ}
    (hg : ∀ s ∈ Icc (-(eta / 2)) (eta / 2),
      HasDerivAt (fun x ↦ eta⁻¹ * wkbKernel (x / eta) * f (t + x)) (f' s) s)
    (hg' : ∀ s ∈ Icc (-(eta / 2)) (eta / 2), HasDerivAt f' (f'' s) s)
    (hg'' : IntervalIntegrable f'' volume (-(eta / 2)) (eta / 2))
    (hM : ∀ s ∈ Icc (-(eta / 2)) (eta / 2), |f'' s| ≤ M) :
    |smoothData eta f t - discreteSmoothData eta dt K f t| ≤ M * eta * dt ^ 2 / 12 := by
  have hsmooth : smoothData eta f t =
      ∫ s in (-(eta / 2))..(eta / 2), eta⁻¹ * wkbKernel (s / eta) * f (t + s) := by
    rw [smoothData_apply, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun s _ ↦ by ring
  rw [hsmooth, discreteSmoothData_eq_compositeTrapezoidal hK_ne hK f t]
  have hbound := intervalIntegral.abs_integral_sub_compositeTrapezoidal_le
    (by linarith : -(eta / 2) ≤ eta / 2) (Nat.pos_of_ne_zero hK_ne) hg hg' hg'' hM
  have hK_real : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK_ne
  have halg : M * (eta / 2 - -(eta / 2)) ^ 3 / (12 * (K : ℝ) ^ 2) = M * eta * dt ^ 2 / 12 := by
    rw [hK]
    field_simp
    ring
  rwa [halg] at hbound

end DiscreteQuadrature

attribute [nolint defsWithUnderscore]
  bumpMass discreteSmoothData discreteSmoothGrid scaledRho smoothData unnormalizedBump wkbKernel
  wkbKernelSecondDerivL1

end Papers.arxiv_2606_13807
