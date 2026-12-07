module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rupert L. Frank and Paata Ivanisvili,
   "A counterexample to the Kato conjecture for positive commutators", arXiv:2608.07805 (v1),
   https://arxiv.org/abs/2608.07805. Original paper copyright (c) 2026 the authors, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.IntegralEquation.HilbertSchmidt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv

/-!
# The Function $-\ln(\mathrm{sinc}\,t)$, Integral Operator $T$, and Step Functions $h_x$

This module formalizes the analytic core objects from Frank and Ivanisvili,
*A counterexample to the Kato conjecture for positive commutators* (arXiv:2608.07805v1):

1. The even smooth function $F(t) = -\ln(\mathrm{sinc}\,t)$ on $(-\pi, \pi)$ together with its
   first and second derivatives $F'$ and $F''$ (including Taylor-based differentiability and
   continuity at $t = 0$, and nonnegativity of $F''$ on $(-\pi, \pi)$).
2. The interval $I = (-\pi/2, \pi/2)$ with restricted Lebesgue measure $\mu_I$, the reflection
   isometry on $L^2(I)$, the closed orthogonal complementary even and odd subspaces
   $L^2_{\mathrm{even}}(I)$ and $L^2_{\mathrm{odd}}(I)$, and the bounded self-adjoint
   Hilbert–Schmidt integral operator $T$ with kernel
   $T(\theta, \varphi) = \cos\theta \cos\varphi\, F''(\theta - \varphi)$ together with its
   parity restrictions $T_{\mathrm{even}}$ and $T_{\mathrm{odd}}$.
3. The family of step functions $h_x \in L^2(\mathbb{R})$ satisfying
   $h_y - h_x = \mathbf{1}_{(x, y)}$ a.e. for $x \le y$ and $\|h_x - h_y\|_{L^2}^2 = |x - y|$.

## Main declarations

- `Papers.«arxiv-2608.07805».logSinc`, `Papers.«arxiv-2608.07805».logSincDeriv`,
  `Papers.«arxiv-2608.07805».logSincSecondDeriv`, `Papers.«arxiv-2608.07805».logSinc_def`,
  `Papers.«arxiv-2608.07805».logSincDeriv_def`, `Papers.«arxiv-2608.07805».logSincSecondDeriv_def`,
  `Papers.«arxiv-2608.07805».logSinc_zero`, `Papers.«arxiv-2608.07805».logSincDeriv_zero`,
  `Papers.«arxiv-2608.07805».logSincSecondDeriv_zero`, `Papers.«arxiv-2608.07805».logSinc_neg`,
  `Papers.«arxiv-2608.07805».logSincDeriv_neg`, `Papers.«arxiv-2608.07805».logSincSecondDeriv_neg`,
  `Papers.«arxiv-2608.07805».sinc_pos_of_mem_Ioo`, `Papers.«arxiv-2608.07805».hasDerivAt_logSinc`,
  `Papers.«arxiv-2608.07805».hasDerivAt_logSincDeriv`,
  `Papers.«arxiv-2608.07805».continuousOn_logSinc`,
  `Papers.«arxiv-2608.07805».continuousOn_logSincDeriv`,
  `Papers.«arxiv-2608.07805».continuousOn_logSincSecondDeriv`,
  `Papers.«arxiv-2608.07805».logSincSecondDeriv_nonneg`.
- `Papers.«arxiv-2608.07805».katoI`, `Papers.«arxiv-2608.07805».muI`,
  `Papers.«arxiv-2608.07805».instIsFiniteMeasureMuI`, `Papers.«arxiv-2608.07805».reflectMuI`,
  `Papers.«arxiv-2608.07805».coeFn_reflectMuI`, `Papers.«arxiv-2608.07805».evenSubspace`,
  `Papers.«arxiv-2608.07805».oddSubspace`,
  `Papers.«arxiv-2608.07805».mem_evenSubspace_iff_reflectMuI`,
  `Papers.«arxiv-2608.07805».mem_oddSubspace_iff_reflectMuI`,
  `Papers.«arxiv-2608.07805».isClosed_evenSubspace`,
  `Papers.«arxiv-2608.07805».isClosed_oddSubspace`,
  `Papers.«arxiv-2608.07805».orthogonal_evenSubspace_eq_oddSubspace`,
  `Papers.«arxiv-2608.07805».instCompleteSpaceEvenSubspace`,
  `Papers.«arxiv-2608.07805».instCompleteSpaceOddSubspace`,
  `Papers.«arxiv-2608.07805».instHasOrthogonalProjectionEvenSubspace`,
  `Papers.«arxiv-2608.07805».instHasOrthogonalProjectionOddSubspace`.
- `Papers.«arxiv-2608.07805».katoTKernel`, `Papers.«arxiv-2608.07805».katoTKernel_symm`,
  `Papers.«arxiv-2608.07805».katoTKernel_neg_neg`,
  `Papers.«arxiv-2608.07805».katoTKernel_nonneg_of_mem`,
  `Papers.«arxiv-2608.07805».exists_bound_katoTKernel`, `Papers.«arxiv-2608.07805».katoTKernelL2`,
  `Papers.«arxiv-2608.07805».katoT`, `Papers.«arxiv-2608.07805».coeFn_katoT`,
  `Papers.«arxiv-2608.07805».inner_katoT_right`, `Papers.«arxiv-2608.07805».isSelfAdjoint_katoT`,
  `Papers.«arxiv-2608.07805».katoT_mapsTo_evenSubspace`,
  `Papers.«arxiv-2608.07805».katoT_mapsTo_oddSubspace`, `Papers.«arxiv-2608.07805».katoTeven`,
  `Papers.«arxiv-2608.07805».katoTodd`, `Papers.«arxiv-2608.07805».katoTeven_apply`,
  `Papers.«arxiv-2608.07805».katoTodd_apply`, `Papers.«arxiv-2608.07805».isSelfAdjoint_katoTeven`,
  `Papers.«arxiv-2608.07805».isSelfAdjoint_katoTodd`.
- `Papers.«arxiv-2608.07805».katoHxFun`, `Papers.«arxiv-2608.07805».memLp_katoHxFun`,
  `Papers.«arxiv-2608.07805».katoHx`, `Papers.«arxiv-2608.07805».coeFn_katoHx`,
  `Papers.«arxiv-2608.07805».katoHx_sub_eq_indicator`,
  `Papers.«arxiv-2608.07805».norm_sq_katoHx_sub`,
  `Papers.«arxiv-2608.07805».continuous_katoHx`.

## Source correspondence

- `main_v4.tex` (`arXiv:2608.07805v1`):
  - `\label{eq:F-def}`: `Papers.«arxiv-2608.07805».logSinc`,
    `Papers.«arxiv-2608.07805».sinc_pos_of_mem_Ioo`
  - `\label{eq:Fpp}`: `Papers.«arxiv-2608.07805».logSincDeriv`,
    `Papers.«arxiv-2608.07805».logSincSecondDeriv`, `Papers.«arxiv-2608.07805».hasDerivAt_logSinc`,
    `Papers.«arxiv-2608.07805».hasDerivAt_logSincDeriv`,
    `Papers.«arxiv-2608.07805».logSincSecondDeriv_zero`,
    `Papers.«arxiv-2608.07805».logSincSecondDeriv_nonneg`
  - `\label{eq:k-def}`: `Papers.«arxiv-2608.07805».katoI`, `Papers.«arxiv-2608.07805».katoTKernel`,
    `Papers.«arxiv-2608.07805».katoTKernelL2`, `Papers.«arxiv-2608.07805».katoT`,
    `Papers.«arxiv-2608.07805».katoTeven`, `Papers.«arxiv-2608.07805».katoTodd`
  - `\label{eq:hx-def}`: `Papers.«arxiv-2608.07805».katoHxFun`, `Papers.«arxiv-2608.07805».katoHx`,
    `Papers.«arxiv-2608.07805».katoHx_sub_eq_indicator`,
    `Papers.«arxiv-2608.07805».norm_sq_katoHx_sub`,
    `Papers.«arxiv-2608.07805».continuous_katoHx`

-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal InnerProductSpace ComplexConjugate Topology

namespace Papers.arxiv_2608_07805

/-! ### 1. The function $F(t) = -\ln(\mathrm{sinc}\,t)$ and its first two derivatives -/

section LogSinc

/-- The function $F(t) = -\ln(\mathrm{sinc}\,t)$, representing $\ln(t / \sin t)$ on $(-\pi, \pi)$
with value $0$ at $t = 0$. -/
def logSinc (t : ℝ) : ℝ := -Real.log (Real.sinc t)

/-- The first derivative of `logSinc`: $F'(t) = t^{-1} - (\tan t)^{-1}$ for $t \ne 0$, and $0$
at $t = 0$. -/
def logSincDeriv (t : ℝ) : ℝ := if t = 0 then 0 else t⁻¹ - (Real.tan t)⁻¹

/-- The second derivative of `logSinc`: $F''(t) = (\sin t)^{-2} - t^{-2}$ for $t \ne 0$, and
$1/3$ at $t = 0$. -/
def logSincSecondDeriv (t : ℝ) : ℝ := if t = 0 then 1 / 3 else (Real.sin t)⁻¹ ^ 2 - t⁻¹ ^ 2

/-- Unfolding formula for `logSinc`. -/
theorem logSinc_def (t : ℝ) : logSinc t = -Real.log (Real.sinc t) := by rw [logSinc]

/-- Unfolding formula for `logSincDeriv`. -/
theorem logSincDeriv_def (t : ℝ) :
    logSincDeriv t = if t = 0 then 0 else t⁻¹ - (Real.tan t)⁻¹ := by rw [logSincDeriv]

/-- Unfolding formula for `logSincSecondDeriv`. -/
theorem logSincSecondDeriv_def (t : ℝ) :
    logSincSecondDeriv t = if t = 0 then 1 / 3 else (Real.sin t)⁻¹ ^ 2 - t⁻¹ ^ 2 := by
  rw [logSincSecondDeriv]

@[simp, grind =]
theorem logSinc_zero : logSinc 0 = 0 := by
  simp [logSinc_def]

@[simp, grind =]
theorem logSincDeriv_zero : logSincDeriv 0 = 0 := by
  simp [logSincDeriv_def]

@[simp, grind =]
theorem logSincSecondDeriv_zero : logSincSecondDeriv 0 = 1 / 3 := by
  simp [logSincSecondDeriv_def]

/-- Evaluation of `logSincDeriv` away from $0$. -/
theorem logSincDeriv_of_ne_zero {t : ℝ} (ht : t ≠ 0) :
    logSincDeriv t = t⁻¹ - (Real.tan t)⁻¹ := by
  simp [logSincDeriv_def, ht]

/-- Evaluation of `logSincSecondDeriv` away from $0$. -/
theorem logSincSecondDeriv_of_ne_zero {t : ℝ} (ht : t ≠ 0) :
    logSincSecondDeriv t = (Real.sin t)⁻¹ ^ 2 - t⁻¹ ^ 2 := by
  simp [logSincSecondDeriv_def, ht]

@[simp]
theorem logSinc_neg (t : ℝ) : logSinc (-t) = logSinc t := by
  simp [logSinc_def]

@[simp]
theorem logSincDeriv_neg (t : ℝ) : logSincDeriv (-t) = -logSincDeriv t := by
  by_cases ht : t = 0
  · simp [ht]
  · rw [logSincDeriv_of_ne_zero (neg_ne_zero.mpr ht), logSincDeriv_of_ne_zero ht,
      Real.tan_neg, inv_neg, inv_neg]
    ring

@[simp]
theorem logSincSecondDeriv_neg (t : ℝ) : logSincSecondDeriv (-t) = logSincSecondDeriv t := by
  by_cases ht : t = 0
  · simp [ht]
  · rw [logSincSecondDeriv_of_ne_zero (neg_ne_zero.mpr ht), logSincSecondDeriv_of_ne_zero ht,
      Real.sin_neg, inv_neg, inv_neg, neg_sq, neg_sq]

/-- On $(-\pi, \pi)$, $\mathrm{sinc}\,t$ is strictly positive. -/
theorem sinc_pos_of_mem_Ioo {t : ℝ} (ht : t ∈ Set.Ioo (-Real.pi) Real.pi) : 0 < Real.sinc t :=
  Real.sinc_pos (abs_lt.2 ht)

private theorem sin_ne_zero_of_mem_Ioo_ne {t : ℝ} (ht : t ∈ Set.Ioo (-Real.pi) Real.pi)
    (ht0 : t ≠ 0) : Real.sin t ≠ 0 := by
  have hsinc : 0 < Real.sinc t := sinc_pos_of_mem_Ioo ht
  rw [Real.sinc_of_ne_zero ht0] at hsinc
  intro hsin
  simp [hsin] at hsinc

private theorem inv_tan_eq_cos_div_sin (t : ℝ) : (Real.tan t)⁻¹ = Real.cos t / Real.sin t := by
  rw [Real.tan_eq_sin_div_cos, inv_div]

private theorem cos_le_taylor4 (t : ℝ) : Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 := by
  wlog ht : 0 ≤ t
  · have h := this (-t) (neg_nonneg.2 (le_of_not_ge ht))
    have heq2 : (-t) ^ 2 = t ^ 2 := by ring
    have heq4 : (-t) ^ 4 = t ^ 4 := by ring
    rw [Real.cos_neg, heq2, heq4] at h
    exact h
  have hderiv : ∀ x : ℝ,
      HasDerivAt (fun y : ℝ ↦ 1 - y ^ 2 / 2 + y ^ 4 / 24 - Real.cos y)
        (Real.sin x - (x - x ^ 3 / 6)) x := fun x ↦ by
    have hp := (((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2)).add
      ((hasDerivAt_pow 4 x).div_const 24)).sub (Real.hasDerivAt_cos x)
    refine hp.congr_deriv ?_
    norm_num
    ring
  have hmono : MonotoneOn (fun y : ℝ ↦ 1 - y ^ 2 / 2 + y ^ 4 / 24 - Real.cos y) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ ↦ (hderiv x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hderiv x).differentiableAt.differentiableWithinAt) fun x hx ↦ ?_
    rw [(hderiv x).deriv, sub_nonneg]
    exact Real.sin_ge_sub_cube (interior_subset hx)
  have hg0 : (1 - (0 : ℝ) ^ 2 / 2 + 0 ^ 4 / 24 - Real.cos 0) ≤
      (1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t) :=
    hmono (Set.mem_Ici.2 le_rfl) ht ht
  norm_num at hg0
  linarith

private theorem sin_le_taylor5 {t : ℝ} (ht : 0 ≤ t) :
    Real.sin t ≤ t - t ^ 3 / 6 + t ^ 5 / 120 := by
  have hderiv : ∀ x : ℝ,
      HasDerivAt (fun y : ℝ ↦ y - y ^ 3 / 6 + y ^ 5 / 120 - Real.sin y)
        (1 - x ^ 2 / 2 + x ^ 4 / 24 - Real.cos x) x := fun x ↦ by
    have hp := (((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 6)).add
      ((hasDerivAt_pow 5 x).div_const 120)).sub (Real.hasDerivAt_sin x)
    refine hp.congr_deriv ?_
    norm_num
    ring
  have hmono : MonotoneOn (fun y : ℝ ↦ y - y ^ 3 / 6 + y ^ 5 / 120 - Real.sin y) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ ↦ (hderiv x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hderiv x).differentiableAt.differentiableWithinAt) fun x _ ↦ ?_
    rw [(hderiv x).deriv, sub_nonneg]
    exact cos_le_taylor4 x
  have hg0 : ((0 : ℝ) - 0 ^ 3 / 6 + 0 ^ 5 / 120 - Real.sin 0) ≤
      (t - t ^ 3 / 6 + t ^ 5 / 120 - Real.sin t) :=
    hmono (Set.mem_Ici.2 le_rfl) ht ht
  norm_num at hg0
  linarith

private theorem abs_sin_sub_taylor3_le (t : ℝ) :
    |Real.sin t - (t - t ^ 3 / 6)| ≤ |t| ^ 5 / 120 := by
  wlog ht : 0 ≤ t
  · have h := this (-t) (neg_nonneg.2 (le_of_not_ge ht))
    have heq : Real.sin t - (t - t ^ 3 / 6) = -(Real.sin (-t) - (-t - (-t) ^ 3 / 6)) := by
      rw [Real.sin_neg]; ring
    rw [heq, abs_neg]
    simpa [abs_neg] using h
  have hlo : 0 ≤ Real.sin t - (t - t ^ 3 / 6) := sub_nonneg.2 (Real.sin_ge_sub_cube ht)
  have hhi : Real.sin t - (t - t ^ 3 / 6) ≤ t ^ 5 / 120 := by linarith [sin_le_taylor5 ht]
  rw [abs_of_nonneg hlo, abs_of_nonneg ht]
  exact hhi

private theorem abs_cos_sub_taylor2_le (t : ℝ) :
    |Real.cos t - (1 - t ^ 2 / 2)| ≤ t ^ 4 / 24 := by
  have hlo : 0 ≤ Real.cos t - (1 - t ^ 2 / 2) := sub_nonneg.2 Real.one_sub_sq_div_two_le_cos
  have hhi : Real.cos t - (1 - t ^ 2 / 2) ≤ t ^ 4 / 24 := by linarith [cos_le_taylor4 t]
  rwa [abs_of_nonneg hlo]

private theorem one_sub_sq_div_six_le_sinc (t : ℝ) : 1 - t ^ 2 / 6 ≤ Real.sinc t := by
  wlog ht : 0 ≤ t
  · have := this (-t) (neg_nonneg.2 (le_of_not_ge ht))
    simpa [Real.sinc_neg, neg_sq] using this
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  rw [Real.sinc_of_ne_zero ht_pos.ne', le_div_iff₀ ht_pos]
  have h := Real.sin_ge_sub_cube ht
  nlinarith

private theorem hasDerivAt_logSinc_zero : HasDerivAt logSinc 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hbound : ∀ᶠ x in 𝓝[≠] (0 : ℝ), ‖slope logSinc 0 x‖ ≤ |x| / 5 := by
    have hball : Set.Ioo (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
    filter_upwards [nhdsWithin_le_nhds hball, self_mem_nhdsWithin] with x hx hne
    have hx_abs : |x| < 1 := abs_lt.2 hx
    have hsinc_lo : (5 / 6 : ℝ) ≤ Real.sinc x := by
      have h1 := one_sub_sq_div_six_le_sinc x
      have hx2 : x ^ 2 ≤ 1 := by nlinarith [abs_lt.1 hx_abs]
      linarith
    have hsinc_pos : 0 < Real.sinc x := by linarith
    have hsinc_le : Real.sinc x ≤ 1 := Real.sinc_le_one x
    have hlog_nonpos : Real.log (Real.sinc x) ≤ 0 :=
      (Real.log_le_sub_one_of_pos hsinc_pos).trans (sub_nonpos.2 hsinc_le)
    have hlog_lo : 1 - (Real.sinc x)⁻¹ ≤ Real.log (Real.sinc x) :=
      Real.one_sub_inv_le_log_of_pos hsinc_pos
    have hlog_neg_nonneg : 0 ≤ logSinc x := by rw [logSinc_def]; linarith
    have hlog_neg_le : logSinc x ≤ x ^ 2 / 5 := by
      rw [logSinc_def]
      have h1 : -Real.log (Real.sinc x) ≤ (Real.sinc x)⁻¹ - 1 := by linarith
      have h2 : (Real.sinc x)⁻¹ - 1 = (1 - Real.sinc x) / Real.sinc x := by
        field_simp [hsinc_pos.ne']
      have h3 : (1 - Real.sinc x) / Real.sinc x ≤ (x ^ 2 / 6) / (5 / 6) := by
        have hnum : 1 - Real.sinc x ≤ x ^ 2 / 6 := by linarith [one_sub_sq_div_six_le_sinc x]
        exact div_le_div₀ (by positivity) hnum (by positivity) hsinc_lo
      linarith
    rw [slope_def_field, logSinc_zero, sub_zero, sub_zero, Real.norm_eq_abs, abs_div,
      abs_of_nonneg hlog_neg_nonneg]
    calc logSinc x / |x| ≤ (x ^ 2 / 5) / |x| := by gcongr
      _ = |x| / 5 := by
        rw [← sq_abs x]
        have hxa : 0 < |x| := abs_pos.2 hne
        field_simp [hxa.ne']
  have hlim : Filter.Tendsto (fun x : ℝ ↦ |x| / 5) (𝓝[≠] 0) (𝓝 0) := by
    refine Filter.Tendsto.mono_left ?_ nhdsWithin_le_nhds
    simpa using ((continuous_abs.div_const 5).tendsto (0 : ℝ))
  exact tendsto_zero_iff_norm_tendsto_zero.2
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hbound)

/-- First derivative of `logSinc` on $(-\pi, \pi)$. -/
theorem hasDerivAt_logSinc {t : ℝ} (ht : t ∈ Set.Ioo (-Real.pi) Real.pi) :
    HasDerivAt logSinc (logSincDeriv t) t := by
  rcases eq_or_ne t 0 with rfl | ht0
  · simpa using hasDerivAt_logSinc_zero
  have hsin_ne : Real.sin t ≠ 0 := sin_ne_zero_of_mem_Ioo_ne ht ht0
  have hsinc_pos : 0 < Real.sinc t := sinc_pos_of_mem_Ioo ht
  have hsinc_ne : Real.sin t / t ≠ 0 := by
    rw [← Real.sinc_of_ne_zero ht0]; exact hsinc_pos.ne'
  have hdiv : HasDerivAt (fun x : ℝ ↦ Real.sin x / x)
      ((Real.cos t * t - Real.sin t * 1) / t ^ 2) t :=
    (Real.hasDerivAt_sin t).div (hasDerivAt_id t) ht0
  have hlog : HasDerivAt (fun x : ℝ ↦ -Real.log (Real.sin x / x))
      (-(((Real.cos t * t - Real.sin t * 1) / t ^ 2) / (Real.sin t / t))) t :=
    (hdiv.log hsinc_ne).neg
  have heq : logSinc =ᶠ[𝓝 t] fun x : ℝ ↦ -Real.log (Real.sin x / x) := by
    filter_upwards [compl_singleton_mem_nhds ht0] with x hx
    rw [logSinc_def, Real.sinc_of_ne_zero hx]
  refine (hlog.congr_of_eventuallyEq heq).congr_deriv ?_
  rw [logSincDeriv_of_ne_zero ht0, inv_tan_eq_cos_div_sin]
  field_simp [ht0, hsin_ne]
  ring

private theorem hasDerivAt_logSincDeriv_zero : HasDerivAt logSincDeriv (1 / 3) 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hbound : ∀ᶠ x in 𝓝[≠] (0 : ℝ),
      ‖slope logSincDeriv 0 x - 1 / 3‖ ≤ (2 / 5 : ℝ) * x ^ 2 := by
    have hball : Set.Ioo (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
    filter_upwards [nhdsWithin_le_nhds hball, self_mem_nhdsWithin] with x hx hne
    have hx0 : x ≠ 0 := hne
    have hx_abs : |x| < 1 := abs_lt.2 hx
    have hxI : x ∈ Set.Ioo (-Real.pi) Real.pi :=
      ⟨lt_trans (by linarith [Real.two_le_pi]) hx.1,
        lt_trans hx.2 (by linarith [Real.two_le_pi])⟩
    have hsin_ne : Real.sin x ≠ 0 := sin_ne_zero_of_mem_Ioo_ne hxI hx0
    have hsinc_lo : (5 / 6 : ℝ) ≤ Real.sinc x := by
      have h1 := one_sub_sq_div_six_le_sinc x
      have hx2 : x ^ 2 ≤ 1 := by nlinarith [abs_lt.1 hx_abs]
      linarith
    have hslope_eq : slope logSincDeriv 0 x - 1 / 3 =
        (3 * Real.sin x - 3 * x * Real.cos x - x ^ 2 * Real.sin x) /
          (3 * x ^ 2 * Real.sin x) := by
      rw [slope_def_field, logSincDeriv_zero, sub_zero, sub_zero,
        logSincDeriv_of_ne_zero hx0, inv_tan_eq_cos_div_sin]
      field_simp
    have hnum_id : 3 * Real.sin x - 3 * x * Real.cos x - x ^ 2 * Real.sin x =
        x ^ 5 / 6 + (3 - x ^ 2) * (Real.sin x - (x - x ^ 3 / 6)) -
          3 * x * (Real.cos x - (1 - x ^ 2 / 2)) := by ring
    have hx2_le : x ^ 2 ≤ 1 := by nlinarith [abs_lt.1 hx_abs]
    have h3_abs : |3 - x ^ 2| ≤ 3 :=
      abs_le.2 ⟨by linarith [sq_nonneg x], by linarith [sq_nonneg x]⟩
    have hnum_bound :
        |3 * Real.sin x - 3 * x * Real.cos x - x ^ 2 * Real.sin x| ≤ |x| ^ 5 := by
      rw [hnum_id]
      have h1 : |x ^ 5 / 6| = |x| ^ 5 / 6 := by
        rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
      have h2 : |(3 - x ^ 2) * (Real.sin x - (x - x ^ 3 / 6))| ≤ 3 * (|x| ^ 5 / 120) := by
        rw [abs_mul]
        exact mul_le_mul h3_abs (abs_sin_sub_taylor3_le x) (abs_nonneg _) (by norm_num)
      have h3 : |3 * x * (Real.cos x - (1 - x ^ 2 / 2))| ≤ 3 * |x| * (x ^ 4 / 24) := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num)]
        exact mul_le_mul_of_nonneg_left (abs_cos_sub_taylor2_le x) (by positivity)
      have h4 : 3 * |x| * (x ^ 4 / 24) = |x| ^ 5 / 8 := by
        have hx4 : x ^ 4 = |x| ^ 4 := by
          rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
        rw [hx4]; ring
      calc |x ^ 5 / 6 + (3 - x ^ 2) * (Real.sin x - (x - x ^ 3 / 6)) -
            3 * x * (Real.cos x - (1 - x ^ 2 / 2))|
          ≤ |x ^ 5 / 6 + (3 - x ^ 2) * (Real.sin x - (x - x ^ 3 / 6))| +
              |3 * x * (Real.cos x - (1 - x ^ 2 / 2))| := abs_sub _ _
        _ ≤ |x ^ 5 / 6| + |(3 - x ^ 2) * (Real.sin x - (x - x ^ 3 / 6))| +
              |3 * x * (Real.cos x - (1 - x ^ 2 / 2))| :=
            add_le_add (abs_add_le _ _) le_rfl
        _ ≤ |x| ^ 5 / 6 + 3 * (|x| ^ 5 / 120) + |x| ^ 5 / 8 := by linarith
        _ ≤ |x| ^ 5 := by linarith [pow_nonneg (abs_nonneg x) 5]
    have hden_bound : (5 / 2 : ℝ) * |x| ^ 3 ≤ |3 * x ^ 2 * Real.sin x| := by
      have hsinc_pos : 0 < Real.sinc x := by linarith
      have hsin_div : |Real.sin x| / |x| = Real.sinc x := by
        rw [← abs_div, ← Real.sinc_of_ne_zero hx0, abs_of_pos hsinc_pos]
      have hsin_eq : |Real.sin x| = |x| * Real.sinc x := by
        rw [← hsin_div]; field_simp
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_pow, hsin_eq]
      calc (5 / 2 : ℝ) * |x| ^ 3 = 3 * |x| ^ 2 * (|x| * (5 / 6)) := by ring
        _ ≤ 3 * |x| ^ 2 * (|x| * Real.sinc x) := by gcongr
    rw [Real.norm_eq_abs, hslope_eq, abs_div]
    have hxa : 0 < |x| := abs_pos.2 hx0
    calc |3 * Real.sin x - 3 * x * Real.cos x - x ^ 2 * Real.sin x| / |3 * x ^ 2 * Real.sin x|
        ≤ |x| ^ 5 / ((5 / 2 : ℝ) * |x| ^ 3) :=
          div_le_div₀ (by positivity) hnum_bound (by positivity) hden_bound
      _ = (2 / 5 : ℝ) * x ^ 2 := by
        rw [← sq_abs x]
        field_simp
  have hlim : Filter.Tendsto (fun x : ℝ ↦ (2 / 5 : ℝ) * x ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    refine Filter.Tendsto.mono_left ?_ nhdsWithin_le_nhds
    simpa using (tendsto_const_nhds (x := (2 / 5 : ℝ))).mul ((continuous_pow 2).tendsto 0)
  have hsub : Filter.Tendsto (fun x ↦ slope logSincDeriv 0 x - 1 / 3) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.2
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hbound)
  simpa using hsub.add_const (1 / 3 : ℝ)

/-- Second derivative of `logSinc` on $(-\pi, \pi)$. -/
theorem hasDerivAt_logSincDeriv {t : ℝ} (ht : t ∈ Set.Ioo (-Real.pi) Real.pi) :
    HasDerivAt logSincDeriv (logSincSecondDeriv t) t := by
  rcases eq_or_ne t 0 with rfl | ht0
  · simpa using hasDerivAt_logSincDeriv_zero
  have hsin_ne : Real.sin t ≠ 0 := sin_ne_zero_of_mem_Ioo_ne ht ht0
  have h1 : HasDerivAt (fun x : ℝ ↦ x⁻¹) (-(t ^ 2)⁻¹) t := hasDerivAt_inv ht0
  have h2 : HasDerivAt (fun x : ℝ ↦ Real.cos x / Real.sin x)
      (((-Real.sin t) * Real.sin t - Real.cos t * Real.cos t) / Real.sin t ^ 2) t :=
    (Real.hasDerivAt_cos t).div (Real.hasDerivAt_sin t) hsin_ne
  have heq : logSincDeriv =ᶠ[𝓝 t] fun x : ℝ ↦ x⁻¹ - Real.cos x / Real.sin x := by
    filter_upwards [compl_singleton_mem_nhds ht0] with x hx
    rw [logSincDeriv_of_ne_zero hx, inv_tan_eq_cos_div_sin]
  refine ((h1.sub h2).congr_of_eventuallyEq heq).congr_deriv ?_
  rw [logSincSecondDeriv_of_ne_zero ht0]
  have hpyth : Real.sin t ^ 2 + Real.cos t ^ 2 = 1 := Real.sin_sq_add_cos_sq t
  rw [show -Real.sin t * Real.sin t - Real.cos t * Real.cos t =
      -(Real.sin t ^ 2 + Real.cos t ^ 2) by ring, hpyth]
  field_simp
  ring

/-- Continuity of `logSinc` on $(-\pi, \pi)$. -/
theorem continuousOn_logSinc : ContinuousOn logSinc (Set.Ioo (-Real.pi) Real.pi) :=
  fun _ ht ↦ (hasDerivAt_logSinc ht).continuousAt.continuousWithinAt

/-- Continuity of `logSincDeriv` on $(-\pi, \pi)$. -/
theorem continuousOn_logSincDeriv : ContinuousOn logSincDeriv (Set.Ioo (-Real.pi) Real.pi) :=
  fun _ ht ↦ (hasDerivAt_logSincDeriv ht).continuousAt.continuousWithinAt

private theorem continuousAt_logSincSecondDeriv_zero : ContinuousAt logSincSecondDeriv 0 := by
  rw [continuousAt_iff_punctured_nhds]
  have hbound : ∀ᶠ x in 𝓝[≠] (0 : ℝ), ‖logSincSecondDeriv x - 1 / 3‖ ≤ x ^ 2 := by
    have hball : Set.Ioo (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
    filter_upwards [nhdsWithin_le_nhds hball, self_mem_nhdsWithin] with x hx hne
    have hx0 : x ≠ 0 := hne
    have hx_abs : |x| < 1 := abs_lt.2 hx
    have hxI : x ∈ Set.Ioo (-Real.pi) Real.pi :=
      ⟨lt_trans (by linarith [Real.two_le_pi]) hx.1,
        lt_trans hx.2 (by linarith [Real.two_le_pi])⟩
    have hsin_ne : Real.sin x ≠ 0 := sin_ne_zero_of_mem_Ioo_ne hxI hx0
    have hsinc_lo : (5 / 6 : ℝ) ≤ Real.sinc x := by
      have h1 := one_sub_sq_div_six_le_sinc x
      have hx2 : x ^ 2 ≤ 1 := by nlinarith [abs_lt.1 hx_abs]
      linarith
    have heq : logSincSecondDeriv x - 1 / 3 =
        (3 * x ^ 2 - (3 + x ^ 2) * Real.sin x ^ 2) / (3 * x ^ 2 * Real.sin x ^ 2) := by
      rw [logSincSecondDeriv_of_ne_zero hx0]
      field_simp
      ring
    set p : ℝ := x - x ^ 3 / 6
    have hp_abs : |p| ≤ |x| := by
      have hp_eq : p = x * (1 - x ^ 2 / 6) := by dsimp only [p]; ring
      have hfac : |1 - x ^ 2 / 6| ≤ 1 := by
        have hx2 : x ^ 2 ≤ 1 := by nlinarith [abs_lt.1 hx_abs]
        exact abs_le.2 ⟨by linarith [sq_nonneg x], by linarith [sq_nonneg x]⟩
      rw [hp_eq, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg x) hfac
    have hsp_sq : |Real.sin x ^ 2 - p ^ 2| ≤ |x| ^ 6 / 60 := by
      have hdiff : Real.sin x ^ 2 - p ^ 2 = (Real.sin x - p) * (Real.sin x + p) := by ring
      have hsum_le : |Real.sin x + p| ≤ 2 * |x| :=
        (abs_add_le _ _).trans (by linarith [Real.abs_sin_le_abs (x := x), hp_abs])
      rw [hdiff, abs_mul]
      calc |Real.sin x - p| * |Real.sin x + p|
          ≤ (|x| ^ 5 / 120) * (2 * |x|) :=
            mul_le_mul (abs_sin_sub_taylor3_le x) hsum_le (abs_nonneg _) (by positivity)
        _ = |x| ^ 6 / 60 := by ring
    have hpoly : 3 * x ^ 2 - (3 + x ^ 2) * p ^ 2 = x ^ 6 / 4 - x ^ 8 / 36 := by
      dsimp only [p]; ring
    have hnum_split : 3 * x ^ 2 - (3 + x ^ 2) * Real.sin x ^ 2 =
        (3 * x ^ 2 - (3 + x ^ 2) * p ^ 2) - (3 + x ^ 2) * (Real.sin x ^ 2 - p ^ 2) := by ring
    have hx2_le : x ^ 2 ≤ 1 := by nlinarith [abs_lt.1 hx_abs]
    have h3x2_le : |3 + x ^ 2| ≤ 4 := abs_le.2 ⟨by linarith [sq_nonneg x], by linarith⟩
    have hx_le1 : |x| ≤ 1 := hx_abs.le
    have hx8_le : |x| ^ 8 ≤ |x| ^ 6 := by
      have hsq1 : |x| ^ 2 ≤ 1 := by rw [sq_abs]; exact hx2_le
      calc |x| ^ 8 = |x| ^ 6 * |x| ^ 2 := by ring
        _ ≤ |x| ^ 6 * 1 := mul_le_mul_of_nonneg_left hsq1 (by positivity)
        _ = |x| ^ 6 := mul_one _
    have hnum_bound : |3 * x ^ 2 - (3 + x ^ 2) * Real.sin x ^ 2| ≤ |x| ^ 6 := by
      rw [hnum_split, hpoly]
      have h8 : |x ^ 8 / 36| ≤ |x| ^ 6 / 36 := by
        rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 36)]
        exact div_le_div_of_nonneg_right hx8_le (by norm_num)
      have h6 : |x ^ 6 / 4| = |x| ^ 6 / 4 := by
        rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      have hsp' : |(3 + x ^ 2) * (Real.sin x ^ 2 - p ^ 2)| ≤ 4 * (|x| ^ 6 / 60) := by
        rw [abs_mul]
        exact mul_le_mul h3x2_le hsp_sq (abs_nonneg _) (by norm_num)
      calc |x ^ 6 / 4 - x ^ 8 / 36 - (3 + x ^ 2) * (Real.sin x ^ 2 - p ^ 2)|
          ≤ |x ^ 6 / 4 - x ^ 8 / 36| + |(3 + x ^ 2) * (Real.sin x ^ 2 - p ^ 2)| := abs_sub _ _
        _ ≤ |x ^ 6 / 4| + |x ^ 8 / 36| + |(3 + x ^ 2) * (Real.sin x ^ 2 - p ^ 2)| :=
          add_le_add (abs_sub _ _) le_rfl
        _ ≤ |x| ^ 6 / 4 + |x| ^ 6 / 36 + 4 * (|x| ^ 6 / 60) := by linarith
        _ ≤ |x| ^ 6 := by linarith [pow_nonneg (abs_nonneg x) 6]
    have hden_bound : (25 / 12 : ℝ) * |x| ^ 4 ≤ |3 * x ^ 2 * Real.sin x ^ 2| := by
      have hsin_sq : Real.sin x ^ 2 = x ^ 2 * Real.sinc x ^ 2 := by
        rw [Real.sinc_of_ne_zero hx0]; field_simp
      have hnonneg : 0 ≤ 3 * x ^ 2 * Real.sin x ^ 2 := by positivity
      rw [abs_of_nonneg hnonneg, hsin_sq, ← sq_abs x]
      calc (25 / 12 : ℝ) * |x| ^ 4 = 3 * |x| ^ 2 * (|x| ^ 2 * (5 / 6) ^ 2) := by ring
        _ ≤ 3 * |x| ^ 2 * (|x| ^ 2 * Real.sinc x ^ 2) := by gcongr
    rw [Real.norm_eq_abs, heq, abs_div]
    calc |3 * x ^ 2 - (3 + x ^ 2) * Real.sin x ^ 2| / |3 * x ^ 2 * Real.sin x ^ 2|
        ≤ |x| ^ 6 / ((25 / 12 : ℝ) * |x| ^ 4) :=
          div_le_div₀ (by positivity) hnum_bound (by positivity) hden_bound
      _ = (12 / 25 : ℝ) * x ^ 2 := by
        rw [← sq_abs x]; field_simp
      _ ≤ x ^ 2 := by nlinarith [sq_nonneg x]
  have hlim : Filter.Tendsto (fun x : ℝ ↦ x ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    refine Filter.Tendsto.mono_left ?_ nhdsWithin_le_nhds
    simpa using ((continuous_pow 2).tendsto (0 : ℝ))
  have hsub : Filter.Tendsto (fun x ↦ logSincSecondDeriv x - 1 / 3) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.2
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hbound)
  rw [logSincSecondDeriv_zero]
  simpa using hsub.add_const (1 / 3 : ℝ)

/-- Continuity of `logSincSecondDeriv` on $(-\pi, \pi)$. -/
theorem continuousOn_logSincSecondDeriv :
    ContinuousOn logSincSecondDeriv (Set.Ioo (-Real.pi) Real.pi) := by
  intro t ht
  refine ContinuousAt.continuousWithinAt ?_
  rcases eq_or_ne t 0 with rfl | ht0
  · exact continuousAt_logSincSecondDeriv_zero
  have hsin_ne : Real.sin t ≠ 0 := sin_ne_zero_of_mem_Ioo_ne ht ht0
  have hcont : ContinuousAt (fun x : ℝ ↦ (Real.sin x)⁻¹ ^ 2 - x⁻¹ ^ 2) t :=
    ((Real.continuous_sin.continuousAt.inv₀ hsin_ne).pow 2).sub
      ((continuousAt_id.inv₀ ht0).pow 2)
  have heq : logSincSecondDeriv =ᶠ[𝓝 t] fun x : ℝ ↦ (Real.sin x)⁻¹ ^ 2 - x⁻¹ ^ 2 := by
    filter_upwards [compl_singleton_mem_nhds ht0] with x hx
    exact logSincSecondDeriv_of_ne_zero hx
  exact hcont.congr heq.symm

/-- Nonnegativity of `logSincSecondDeriv` on $(-\pi, \pi)$. -/
theorem logSincSecondDeriv_nonneg {t : ℝ} (ht : t ∈ Set.Ioo (-Real.pi) Real.pi) :
    0 ≤ logSincSecondDeriv t := by
  rcases eq_or_ne t 0 with rfl | ht0
  · simp
  rw [logSincSecondDeriv_of_ne_zero ht0, sub_nonneg]
  have hsin_ne : Real.sin t ≠ 0 := sin_ne_zero_of_mem_Ioo_ne ht ht0
  have hsq : Real.sin t ^ 2 < t ^ 2 := Real.sin_sq_lt_sq ht0
  rw [inv_pow, inv_pow]
  exact inv_anti₀ (sq_pos_of_ne_zero hsin_ne) hsq.le

end LogSinc

/-! ### 2. The interval $I = (-\pi/2, \pi/2)$, even/odd subspaces, and operator $T$ -/

section SubspacesAndOperator

/-- The symmetric open interval $I = (-\pi/2, \pi/2)$. -/
def katoI : Set ℝ := Set.Ioo (-Real.pi / 2) (Real.pi / 2)

/-- Unfolding formula for `katoI`. -/
theorem katoI_def : katoI = Set.Ioo (-Real.pi / 2) (Real.pi / 2) := by rw [katoI]

@[simp, grind =]
theorem mem_katoI_iff {θ : ℝ} : θ ∈ katoI ↔ -Real.pi / 2 < θ ∧ θ < Real.pi / 2 := by
  rw [katoI_def, Set.mem_Ioo]

/-- `katoI` is Borel measurable. -/
theorem measurableSet_katoI : MeasurableSet katoI := by
  rw [katoI_def]; exact measurableSet_Ioo

/-- Membership in `katoI` is invariant under negation. -/
theorem neg_mem_katoI_iff {θ : ℝ} : -θ ∈ katoI ↔ θ ∈ katoI := by
  simp only [mem_katoI_iff]; constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Any difference $\theta - \varphi$ of points $\theta, \varphi \in I$ lies in $(-\pi, \pi)$. -/
theorem sub_mem_Ioo_of_mem_katoI {θ φ : ℝ} (hθ : θ ∈ katoI) (hφ : φ ∈ katoI) :
    θ - φ ∈ Set.Ioo (-Real.pi) Real.pi := by
  rw [mem_katoI_iff] at hθ hφ
  exact ⟨by linarith, by linarith⟩

private theorem cos_pos_of_mem_katoI {θ : ℝ} (hθ : θ ∈ katoI) : 0 < Real.cos θ :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [(mem_katoI_iff.1 hθ).1], (mem_katoI_iff.1 hθ).2⟩

/-- Restricted Lebesgue measure $\mu_I = \mathrm{vol}|_{I}$ on $I = (-\pi/2, \pi/2)$. -/
def muI : Measure ℝ := (volume : Measure ℝ).restrict katoI

/-- Unfolding formula for `muI`. -/
theorem muI_def : muI = (volume : Measure ℝ).restrict katoI := by rw [muI]

/-- $\mu_I$ is a finite measure with $\mu_I(\mathbb{R}) = \pi$. -/
instance instIsFiniteMeasureMuI : IsFiniteMeasure muI := by
  refine ⟨?_⟩
  rw [muI_def, Measure.restrict_apply_univ, katoI_def, Real.volume_Ioo]
  exact ENNReal.ofReal_lt_top

private theorem measurePreserving_neg_muI :
    MeasurePreserving (fun x : ℝ ↦ -x) muI muI := by
  have himg : (fun x : ℝ ↦ -x) '' katoI = katoI := by
    ext θ
    simp only [Set.mem_image]
    exact ⟨fun ⟨φ, hφ, h⟩ ↦ h ▸ (neg_mem_katoI_iff.2 hφ),
      fun h ↦ ⟨-θ, neg_mem_katoI_iff.2 h, neg_neg θ⟩⟩
  rw [muI_def]
  conv_rhs => rw [← himg]
  exact (Measure.measurePreserving_neg volume).restrict_image_emb
    (Homeomorph.neg ℝ).measurableEmbedding katoI

private theorem neg_neg_ae_muI :
    ((fun x : ℝ ↦ -x) ∘ fun x : ℝ ↦ -x) =ᵐ[muI] id :=
  Filter.Eventually.of_forall fun _ ↦ neg_neg _

/-- Reflection $v(\theta) \mapsto v(-\theta)$ as a unitary operator on
$L^2(I, \mu_I; \mathbb{C})$. -/
def reflectMuI : Lp ℂ 2 muI ≃ₗᵢ[ℂ] Lp ℂ 2 muI :=
  Lp.compMeasurePreservingₗᵢEquiv ℂ measurePreserving_neg_muI measurePreserving_neg_muI
    neg_neg_ae_muI

/-- `reflectMuI v` agrees $\mu_I$-a.e. with $\theta \mapsto v(-\theta)$. -/
theorem coeFn_reflectMuI (v : Lp ℂ 2 muI) :
    (reflectMuI v : ℝ → ℂ) =ᵐ[muI] fun θ ↦ v (-θ) := by
  rw [reflectMuI]
  exact Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ measurePreserving_neg_muI
    measurePreserving_neg_muI neg_neg_ae_muI v

@[simp]
theorem reflectMuI_reflectMuI (v : Lp ℂ 2 muI) : reflectMuI (reflectMuI v) = v := by
  refine Lp.ext ?_
  filter_upwards [coeFn_reflectMuI (reflectMuI v),
    measurePreserving_neg_muI.quasiMeasurePreserving.ae_eq_comp (coeFn_reflectMuI v)]
    with θ h1 h2
  dsimp only [Function.comp_def] at h2
  rw [h1, h2, neg_neg]

@[simp]
theorem symm_reflectMuI : reflectMuI.symm = reflectMuI := by
  refine LinearIsometryEquiv.ext fun v ↦ ?_
  rw [LinearIsometryEquiv.symm_apply_eq]
  exact (reflectMuI_reflectMuI v).symm

/-- The subspace $L^2_{\mathrm{even}}(I) \subseteq L^2(I)$ of $\mu_I$-a.e. even functions. -/
def evenSubspace : Submodule ℂ (Lp ℂ 2 muI) where
  carrier := {v : Lp ℂ 2 muI | ∀ᵐ θ ∂muI, v (-θ) = v θ}
  zero_mem' := by
    filter_upwards [Lp.coeFn_zero ℂ 2 muI,
      measurePreserving_neg_muI.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_zero ℂ 2 muI)]
      with θ h0 h0neg
    dsimp only [Function.comp_def] at h0neg
    change (0 : Lp ℂ 2 muI) (-θ) = (0 : Lp ℂ 2 muI) θ
    exact h0neg.trans h0.symm
  add_mem' {u v} hu hv := by
    have hu' : ∀ᵐ θ ∂muI, u (-θ) = u θ := hu
    have hv' : ∀ᵐ θ ∂muI, v (-θ) = v θ := hv
    filter_upwards [Lp.coeFn_add u v,
      measurePreserving_neg_muI.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_add u v),
      hu', hv'] with θ hadd hadd_neg huθ hvθ
    dsimp only [Function.comp_def] at hadd_neg
    change (u + v) (-θ) = (u + v) θ
    rw [hadd_neg, hadd, Pi.add_apply, Pi.add_apply, huθ, hvθ]
  smul_mem' c {u} hu := by
    have hu' : ∀ᵐ θ ∂muI, u (-θ) = u θ := hu
    filter_upwards [Lp.coeFn_smul c u,
      measurePreserving_neg_muI.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_smul c u),
      hu'] with θ hsmul hsmul_neg huθ
    dsimp only [Function.comp_def] at hsmul_neg
    change (c • u) (-θ) = (c • u) θ
    rw [hsmul_neg, hsmul, Pi.smul_apply, Pi.smul_apply, huθ]

/-- The subspace $L^2_{\mathrm{odd}}(I) \subseteq L^2(I)$ of $\mu_I$-a.e. odd functions. -/
def oddSubspace : Submodule ℂ (Lp ℂ 2 muI) where
  carrier := {v : Lp ℂ 2 muI | ∀ᵐ θ ∂muI, v (-θ) = -v θ}
  zero_mem' := by
    filter_upwards [Lp.coeFn_zero ℂ 2 muI,
      measurePreserving_neg_muI.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_zero ℂ 2 muI)]
      with θ h0 h0neg
    dsimp only [Function.comp_def] at h0neg
    change (0 : Lp ℂ 2 muI) (-θ) = -((0 : Lp ℂ 2 muI) θ)
    rw [h0neg, h0]
    simp only [Pi.zero_apply, neg_zero]
  add_mem' {u v} hu hv := by
    have hu' : ∀ᵐ θ ∂muI, u (-θ) = -u θ := hu
    have hv' : ∀ᵐ θ ∂muI, v (-θ) = -v θ := hv
    filter_upwards [Lp.coeFn_add u v,
      measurePreserving_neg_muI.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_add u v),
      hu', hv'] with θ hadd hadd_neg huθ hvθ
    dsimp only [Function.comp_def] at hadd_neg
    change (u + v) (-θ) = -((u + v) θ)
    rw [hadd_neg, hadd, Pi.add_apply, Pi.add_apply, huθ, hvθ]
    ring
  smul_mem' c {u} hu := by
    have hu' : ∀ᵐ θ ∂muI, u (-θ) = -u θ := hu
    filter_upwards [Lp.coeFn_smul c u,
      measurePreserving_neg_muI.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_smul c u),
      hu'] with θ hsmul hsmul_neg huθ
    dsimp only [Function.comp_def] at hsmul_neg
    change (c • u) (-θ) = -((c • u) θ)
    rw [hsmul_neg, hsmul, Pi.smul_apply, Pi.smul_apply, huθ, smul_neg]

/-- Membership characterization for `evenSubspace`. -/
theorem mem_evenSubspace_iff {v : Lp ℂ 2 muI} :
    v ∈ evenSubspace ↔ ∀ᵐ θ ∂muI, v (-θ) = v θ := by
  rw [evenSubspace]; rfl

/-- Membership characterization for `oddSubspace`. -/
theorem mem_oddSubspace_iff {v : Lp ℂ 2 muI} :
    v ∈ oddSubspace ↔ ∀ᵐ θ ∂muI, v (-θ) = -v θ := by
  rw [oddSubspace]; rfl

/-- Characterization of `evenSubspace` as the fixed-point space of `reflectMuI`. -/
theorem mem_evenSubspace_iff_reflectMuI {v : Lp ℂ 2 muI} :
    v ∈ evenSubspace ↔ reflectMuI v = v := by
  rw [mem_evenSubspace_iff]
  refine ⟨fun hv ↦ Lp.ext ((coeFn_reflectMuI v).trans hv), fun h ↦ ?_⟩
  filter_upwards [coeFn_reflectMuI v] with θ hθ
  rw [← hθ, h]

/-- Characterization of `oddSubspace` as the $(-1)$-eigenspace of `reflectMuI`. -/
theorem mem_oddSubspace_iff_reflectMuI {v : Lp ℂ 2 muI} :
    v ∈ oddSubspace ↔ reflectMuI v = -v := by
  rw [mem_oddSubspace_iff]
  refine ⟨fun hv ↦ Lp.ext ?_, fun h ↦ ?_⟩
  · filter_upwards [coeFn_reflectMuI v, Lp.coeFn_neg v, hv] with θ h1 h2 h3
    rw [h1, h2, Pi.neg_apply, h3]
  · filter_upwards [coeFn_reflectMuI v, Lp.coeFn_neg v] with θ h1 h2
    rw [← h1, h, h2, Pi.neg_apply]

/-- `evenSubspace` is closed in $L^2(I)$. -/
theorem isClosed_evenSubspace : IsClosed (evenSubspace : Set (Lp ℂ 2 muI)) := by
  have heq : (evenSubspace : Set (Lp ℂ 2 muI)) = {v : Lp ℂ 2 muI | reflectMuI v = v} := by
    ext v; exact mem_evenSubspace_iff_reflectMuI
  rw [heq]
  exact isClosed_eq reflectMuI.continuous continuous_id

/-- `oddSubspace` is closed in $L^2(I)$. -/
theorem isClosed_oddSubspace : IsClosed (oddSubspace : Set (Lp ℂ 2 muI)) := by
  have heq : (oddSubspace : Set (Lp ℂ 2 muI)) = {v : Lp ℂ 2 muI | reflectMuI v = -v} := by
    ext v; exact mem_oddSubspace_iff_reflectMuI
  rw [heq]
  exact isClosed_eq reflectMuI.continuous continuous_neg

/-- Completeness of `evenSubspace` inherited from `Lp ℂ 2 muI`. -/
instance instCompleteSpaceEvenSubspace : CompleteSpace evenSubspace :=
  isClosed_evenSubspace.completeSpace_coe

/-- Completeness of `oddSubspace` inherited from `Lp ℂ 2 muI`. -/
instance instCompleteSpaceOddSubspace : CompleteSpace oddSubspace :=
  isClosed_oddSubspace.completeSpace_coe

/-- `evenSubspace` admits an orthogonal projection in `Lp ℂ 2 muI`. -/
instance instHasOrthogonalProjectionEvenSubspace : evenSubspace.HasOrthogonalProjection :=
  Submodule.HasOrthogonalProjection.ofCompleteSpace evenSubspace

/-- `oddSubspace` admits an orthogonal projection in `Lp ℂ 2 muI`. -/
instance instHasOrthogonalProjectionOddSubspace : oddSubspace.HasOrthogonalProjection :=
  Submodule.HasOrthogonalProjection.ofCompleteSpace oddSubspace

/-- The orthogonal complement of `evenSubspace` in $L^2(I)$ is `oddSubspace`. -/
theorem orthogonal_evenSubspace_eq_oddSubspace : evenSubspaceᗮ = oddSubspace := by
  apply le_antisymm
  · intro w hw
    rw [Submodule.mem_orthogonal] at hw
    have hrefl_orth : reflectMuI w ∈ evenSubspaceᗮ := by
      rw [Submodule.mem_orthogonal]
      intro v hv
      have hrv : reflectMuI v = v := mem_evenSubspace_iff_reflectMuI.1 hv
      calc ⟪v, reflectMuI w⟫_ℂ = ⟪reflectMuI v, reflectMuI (reflectMuI w)⟫_ℂ :=
            (reflectMuI.inner_map_map v (reflectMuI w)).symm
        _ = ⟪v, w⟫_ℂ := by rw [hrv, reflectMuI_reflectMuI]
        _ = 0 := hw v hv
    have hsum_even : w + reflectMuI w ∈ evenSubspace := by
      rw [mem_evenSubspace_iff_reflectMuI, map_add, reflectMuI_reflectMuI, add_comm]
    have hw_orth : w ∈ evenSubspaceᗮ := (Submodule.mem_orthogonal evenSubspace w).2 hw
    have hsum_orth : w + reflectMuI w ∈ evenSubspaceᗮ :=
      evenSubspaceᗮ.add_mem hw_orth hrefl_orth
    have hzero : w + reflectMuI w = 0 :=
      inner_self_eq_zero.1
        ((Submodule.mem_orthogonal evenSubspace (w + reflectMuI w)).1 hsum_orth _ hsum_even)
    exact mem_oddSubspace_iff_reflectMuI.2 (eq_neg_of_add_eq_zero_right hzero)
  · intro u hu
    rw [Submodule.mem_orthogonal]
    intro v hv
    have hru : reflectMuI u = -u := mem_oddSubspace_iff_reflectMuI.1 hu
    have hrv : reflectMuI v = v := mem_evenSubspace_iff_reflectMuI.1 hv
    have heq : ⟪v, u⟫_ℂ = -⟪v, u⟫_ℂ := by
      calc ⟪v, u⟫_ℂ = ⟪reflectMuI v, reflectMuI u⟫_ℂ := (reflectMuI.inner_map_map v u).symm
        _ = ⟪v, -u⟫_ℂ := by rw [hrv, hru]
        _ = -⟪v, u⟫_ℂ := inner_neg_right v u
    have h2 : (2 : ℂ) * ⟪v, u⟫_ℂ = 0 := by
      rw [two_mul]; exact add_eq_zero_iff_eq_neg.2 heq
    exact (mul_eq_zero.1 h2).resolve_left two_ne_zero

/-- The real integral kernel $T(\theta, \varphi) = \cos\theta \cos\varphi\, F''(\theta - \varphi)$
of the operator $T$ on $L^2(I)$. -/
def katoTKernel (θ φ : ℝ) : ℝ := Real.cos θ * Real.cos φ * logSincSecondDeriv (θ - φ)

/-- Unfolding formula for `katoTKernel`. -/
theorem katoTKernel_def (θ φ : ℝ) :
    katoTKernel θ φ = Real.cos θ * Real.cos φ * logSincSecondDeriv (θ - φ) := by
  rw [katoTKernel]

/-- Symmetry of the kernel `katoTKernel`: $T(\theta, \varphi) = T(\varphi, \theta)$. -/
theorem katoTKernel_symm (θ φ : ℝ) : katoTKernel θ φ = katoTKernel φ θ := by
  simp only [katoTKernel_def]
  rw [mul_comm (Real.cos θ) (Real.cos φ), ← logSincSecondDeriv_neg (θ - φ), neg_sub]

/-- Parity invariance of `katoTKernel`: $T(-\theta, -\varphi) = T(\theta, \varphi)$. -/
theorem katoTKernel_neg_neg (θ φ : ℝ) : katoTKernel (-θ) (-φ) = katoTKernel θ φ := by
  simp only [katoTKernel_def, Real.cos_neg]
  rw [show -θ - -φ = -(θ - φ) by ring, logSincSecondDeriv_neg]

/-- Nonnegativity of `katoTKernel` on $I \times I$. -/
theorem katoTKernel_nonneg_of_mem {θ φ : ℝ} (hθ : θ ∈ katoI) (hφ : φ ∈ katoI) :
    0 ≤ katoTKernel θ φ := by
  rw [katoTKernel_def]
  have hc1 : 0 ≤ Real.cos θ := (cos_pos_of_mem_katoI hθ).le
  have hc2 : 0 ≤ Real.cos φ := (cos_pos_of_mem_katoI hφ).le
  exact mul_nonneg (mul_nonneg hc1 hc2)
    (logSincSecondDeriv_nonneg (sub_mem_Ioo_of_mem_katoI hθ hφ))

/-- Uniform boundedness of `katoTKernel` on $I \times I$. -/
theorem exists_bound_katoTKernel :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ θ ∈ katoI, ∀ φ ∈ katoI, |katoTKernel θ φ| ≤ C := by
  have hcomp : IsCompact (Set.Icc (-Real.pi / 2) (Real.pi / 2)) := isCompact_Icc
  have hsub : Set.Icc (-Real.pi / 2) (Real.pi / 2) ⊆ Set.Ioo (-Real.pi) Real.pi := by
    intro t ⟨ht1, ht2⟩
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn (continuousOn_logSincSecondDeriv.mono hsub)
  refine ⟨max M (1 / 2), le_max_of_le_right (by norm_num), fun θ hθ φ hφ ↦ ?_⟩
  rw [abs_of_nonneg (katoTKernel_nonneg_of_mem hθ hφ)]
  set t := θ - φ
  by_cases ht : |t| ≤ Real.pi / 2
  · have ht_icc : t ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2) := by
      have h1 := abs_le.1 ht
      exact ⟨by linarith, by linarith⟩
    have hlogM : logSincSecondDeriv t ≤ M :=
      (Real.norm_eq_abs _ ▸ hM t ht_icc).trans' (le_abs_self _)
    have hMnn : 0 ≤ M := (logSincSecondDeriv_nonneg (sub_mem_Ioo_of_mem_katoI hθ hφ)).trans hlogM
    have hc1 : 0 ≤ Real.cos θ := (cos_pos_of_mem_katoI hθ).le
    have hc2 : 0 ≤ Real.cos φ := (cos_pos_of_mem_katoI hφ).le
    rw [katoTKernel_def]
    calc Real.cos θ * Real.cos φ * logSincSecondDeriv t
        ≤ 1 * 1 * M :=
          mul_le_mul (mul_le_mul (Real.cos_le_one θ) (Real.cos_le_one φ) hc2 zero_le_one)
            hlogM (logSincSecondDeriv_nonneg (sub_mem_Ioo_of_mem_katoI hθ hφ))
            (by positivity)
      _ = M := by ring
      _ ≤ max M (1 / 2) := le_max_left _ _
  · push Not at ht
    have ht_mem : t ∈ Set.Ioo (-Real.pi) Real.pi := sub_mem_Ioo_of_mem_katoI hθ hφ
    have ht0 : t ≠ 0 := fun h0 ↦ by
      rw [h0, abs_zero] at ht; linarith [Real.pi_pos]
    have hcos_prod : Real.cos θ * Real.cos φ ≤ Real.cos (t / 2) ^ 2 := by
      have hid1 : 2 * (Real.cos θ * Real.cos φ) = Real.cos (θ - φ) + Real.cos (θ + φ) := by
        rw [Real.cos_sub, Real.cos_add]; ring
      have hid2 : Real.cos t = 2 * Real.cos (t / 2) ^ 2 - 1 := by
        simpa [two_mul] using Real.cos_two_mul (t / 2)
      have hle : Real.cos (θ + φ) ≤ 1 := Real.cos_le_one _
      change 2 * (Real.cos θ * Real.cos φ) = Real.cos t + Real.cos (θ + φ) at hid1
      linarith
    have hcos_half_ne : Real.cos (t / 2) ≠ 0 := by
      have ht_abs : |t| < Real.pi := abs_lt.2 ht_mem
      have hhalf : t / 2 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
        have := abs_lt.1 ht_abs
        exact ⟨by linarith, by linarith⟩
      exact (Real.cos_pos_of_mem_Ioo hhalf).ne'
    have hsin_half_sq : (1 / 2 : ℝ) ≤ Real.sin (t / 2) ^ 2 := by
      have hle_pi_div_4 : Real.pi / 4 ≤ |t| / 2 := by linarith
      have ht_abs_le : |t| ≤ Real.pi := (abs_lt.2 ht_mem).le
      have hle_pi_div_2 : |t| / 2 ≤ Real.pi / 2 := by linarith
      have hpi4_lo : -(Real.pi / 2) ≤ Real.pi / 4 := by linarith [Real.pi_pos]
      have hsin_mono : Real.sin (Real.pi / 4) ≤ Real.sin (|t| / 2) :=
        Real.sin_le_sin_of_le_of_le_pi_div_two hpi4_lo hle_pi_div_2 hle_pi_div_4
      have hsin_eq : Real.sin (|t| / 2) ^ 2 = Real.sin (t / 2) ^ 2 := by
        rcases le_or_gt 0 t with htp | htn
        · rw [abs_of_nonneg htp]
        · rw [abs_of_neg htn, neg_div, Real.sin_neg, neg_sq]
      rw [← hsin_eq]
      have hpi4 : Real.sin (Real.pi / 4) = √2 / 2 := Real.sin_pi_div_four
      have hsq : (√2 / 2) ^ 2 ≤ Real.sin (|t| / 2) ^ 2 := by
        have hpos : 0 ≤ √2 / 2 := by positivity
        nlinarith [hsin_mono, hpi4]
      have hval : (√2 / 2 : ℝ) ^ 2 = 1 / 2 := by
        rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
      linarith
    have hsin_half_ne : Real.sin (t / 2) ≠ 0 := by
      intro h0; rw [h0, zero_pow two_ne_zero] at hsin_half_sq; norm_num at hsin_half_sq
    have hT_le : katoTKernel θ φ ≤ 1 / 2 := by
      rw [katoTKernel_def, logSincSecondDeriv_of_ne_zero ht0]
      have hc1 : 0 ≤ Real.cos θ := (cos_pos_of_mem_katoI hθ).le
      have hc2 : 0 ≤ Real.cos φ := (cos_pos_of_mem_katoI hφ).le
      have hdrop : (Real.sin t)⁻¹ ^ 2 - t⁻¹ ^ 2 ≤ (Real.sin t)⁻¹ ^ 2 :=
        sub_le_self _ (sq_nonneg _)
      have h1 : Real.cos θ * Real.cos φ * ((Real.sin t)⁻¹ ^ 2 - t⁻¹ ^ 2) ≤
          Real.cos (t / 2) ^ 2 * (Real.sin t)⁻¹ ^ 2 :=
        (mul_le_mul_of_nonneg_left hdrop (mul_nonneg hc1 hc2)).trans
          (mul_le_mul_of_nonneg_right hcos_prod (sq_nonneg _))
      have hid_sin : Real.sin t = 2 * Real.sin (t / 2) * Real.cos (t / 2) := by
        simpa [two_mul] using Real.sin_two_mul (t / 2)
      have h2 : Real.cos (t / 2) ^ 2 * (Real.sin t)⁻¹ ^ 2 = (4 * Real.sin (t / 2) ^ 2)⁻¹ := by
        rw [hid_sin]; field_simp [hsin_half_ne, hcos_half_ne]; ring
      have h3 : (4 * Real.sin (t / 2) ^ 2)⁻¹ ≤ 1 / 2 := by
        rw [one_div]; exact inv_anti₀ (by norm_num) (by linarith)
      exact h1.trans (h2 ▸ h3)
    exact hT_le.trans (le_max_right _ _)

/-- Square-integrability of `katoTKernel` on $(I \times I, \mu_I \otimes \mu_I)$. -/
theorem memLp_katoTKernel :
    MemLp (fun p : ℝ × ℝ ↦ (katoTKernel p.1 p.2 : ℂ)) 2 (muI.prod muI) := by
  obtain ⟨C, _, hC⟩ := exists_bound_katoTKernel
  have hmeas_log : Measurable logSincSecondDeriv := by
    refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
    exact ((Real.continuous_sin.measurable.inv.pow_const 2).sub
      (measurable_id.inv.pow_const 2))
  have hmeas : Measurable (fun p : ℝ × ℝ ↦ (katoTKernel p.1 p.2 : ℂ)) := by
    have hfun : (fun p : ℝ × ℝ ↦ (katoTKernel p.1 p.2 : ℂ)) = fun p : ℝ × ℝ ↦
        ((Real.cos p.1 * Real.cos p.2 * logSincSecondDeriv (p.1 - p.2) : ℝ) : ℂ) := by
      ext p; rw [katoTKernel_def]
    rw [hfun]
    exact Complex.continuous_ofReal.measurable.comp
      (((Real.continuous_cos.measurable.comp measurable_fst).mul
        (Real.continuous_cos.measurable.comp measurable_snd)).mul
        (hmeas_log.comp (measurable_fst.sub measurable_snd)))
  refine MemLp.of_bound hmeas.aestronglyMeasurable C ?_
  have h1 : ∀ᵐ p : ℝ × ℝ ∂(muI.prod muI), p.1 ∈ katoI :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_katoI)
  have h2 : ∀ᵐ p : ℝ × ℝ ∂(muI.prod muI), p.2 ∈ katoI :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_katoI)
  filter_upwards [h1, h2] with p hp1 hp2
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact hC p.1 hp1 p.2 hp2

/-- The integral kernel $T(\theta, \varphi)$ as an element of
$L^2(\mu_I \otimes \mu_I; \mathbb{C})$. -/
def katoTKernelL2 : Lp ℂ 2 (muI.prod muI) :=
  memLp_katoTKernel.toLp (fun p : ℝ × ℝ ↦ (katoTKernel p.1 p.2 : ℂ))

/-- Unfolding formula for `katoTKernelL2`. -/
theorem katoTKernelL2_def :
    katoTKernelL2 = memLp_katoTKernel.toLp (fun p : ℝ × ℝ ↦ (katoTKernel p.1 p.2 : ℂ)) := by
  rw [katoTKernelL2]

/-- `katoTKernelL2` agrees $(\mu_I \otimes \mu_I)$-a.e. with `(katoTKernel p.1 p.2 : ℂ)`. -/
theorem coeFn_katoTKernelL2 :
    (katoTKernelL2 : ℝ × ℝ → ℂ) =ᵐ[muI.prod muI] fun p ↦ (katoTKernel p.1 p.2 : ℂ) := by
  rw [katoTKernelL2_def]
  exact memLp_katoTKernel.coeFn_toLp

/-- The Hilbert–Schmidt integral operator $T$ on $L^2(I)$ with kernel `katoTKernel`. -/
def katoT : Lp ℂ 2 muI →L[ℂ] Lp ℂ 2 muI :=
  MeasureTheory.hilbertSchmidtIntegralCLM katoTKernelL2

/-- Unfolding formula for `katoT`. -/
theorem katoT_def : katoT = MeasureTheory.hilbertSchmidtIntegralCLM katoTKernelL2 := by
  rw [katoT]

/-- Almost-everywhere integral representation of `katoT v`. -/
theorem coeFn_katoT (v : Lp ℂ 2 muI) :
    (katoT v : ℝ → ℂ) =ᵐ[muI] fun θ ↦ ∫ φ, (katoTKernel θ φ : ℂ) * v φ ∂muI := by
  rw [katoT_def]
  filter_upwards [MeasureTheory.coeFn_hilbertSchmidtIntegralCLM katoTKernelL2 v,
    Measure.ae_ae_of_ae_prod coeFn_katoTKernelL2] with θ hT hK
  rw [hT]
  exact integral_congr_ae (hK.mono fun φ hφ ↦ by dsimp only; rw [hφ])

/-- Inner-product pairing formula $\langle u, T v \rangle_{L^2(I)}$. -/
theorem inner_katoT_right (u v : Lp ℂ 2 muI) :
    ⟪u, katoT v⟫_ℂ =
      ∫ p, starRingEnd ℂ (u p.1) * (katoTKernel p.1 p.2 : ℂ) * v p.2 ∂(muI.prod muI) := by
  rw [katoT_def, MeasureTheory.inner_hilbertSchmidtIntegralCLM_right]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_katoTKernelL2] with p hp
  rw [hp]

/-- Self-adjointness of `katoT` on $L^2(I)$. -/
theorem isSelfAdjoint_katoT : IsSelfAdjoint katoT := by
  rw [katoT_def]
  refine MeasureTheory.isSelfAdjoint_hilbertSchmidtIntegralCLM_of_adjointKernelL2_eq ?_
  refine MeasureTheory.adjointKernelL2_eq_iff.2 ?_
  have hswap :=
    (Measure.measurePreserving_swap (μ := muI) (ν := muI)).quasiMeasurePreserving.ae_eq_comp
      coeFn_katoTKernelL2
  filter_upwards [hswap, coeFn_katoTKernelL2] with q h1 h2
  have h1' : katoTKernelL2 q.swap = (katoTKernel q.2 q.1 : ℂ) := h1
  rw [h1', h2, Complex.conj_ofReal, katoTKernel_symm]

/-- `katoT` commutes with the reflection operator `reflectMuI`. -/
theorem katoT_reflectMuI (v : Lp ℂ 2 muI) : katoT (reflectMuI v) = reflectMuI (katoT v) := by
  refine Lp.ext ?_
  have hnegT := measurePreserving_neg_muI.quasiMeasurePreserving.ae_eq_comp (coeFn_katoT v)
  filter_upwards [coeFn_katoT (reflectMuI v), coeFn_reflectMuI (katoT v), hnegT]
    with θ hLHS hRefl hnegTθ
  dsimp only [Function.comp_def] at hnegTθ
  rw [hLHS, hRefl, hnegTθ]
  have h1 : ∫ φ, (katoTKernel θ φ : ℂ) * (reflectMuI v) φ ∂muI =
      ∫ φ, (katoTKernel θ φ : ℂ) * v (-φ) ∂muI :=
    integral_congr_ae ((coeFn_reflectMuI v).mono fun φ hφ ↦ by dsimp only; rw [hφ])
  have h2 : ∫ φ, (katoTKernel θ φ : ℂ) * v (-φ) ∂muI =
      ∫ φ, (katoTKernel (-θ) φ : ℂ) * v φ ∂muI := by
    have hcomp := (measurePreserving_neg_muI).integral_comp
      (Homeomorph.neg ℝ).measurableEmbedding (fun φ : ℝ ↦ (katoTKernel (-θ) φ : ℂ) * v φ)
    rw [← hcomp]
    refine integral_congr_ae (Filter.Eventually.of_forall fun φ ↦ ?_)
    dsimp only
    rw [← katoTKernel_neg_neg (-θ) (-φ), neg_neg, neg_neg]
  exact h1.trans h2

/-- `katoT` leaves `evenSubspace` invariant. -/
theorem katoT_mapsTo_evenSubspace : ∀ v ∈ evenSubspace, katoT v ∈ evenSubspace := by
  intro v hv
  rw [mem_evenSubspace_iff_reflectMuI] at hv ⊢
  rw [← katoT_reflectMuI, hv]

/-- `katoT` leaves `oddSubspace` invariant. -/
theorem katoT_mapsTo_oddSubspace : ∀ v ∈ oddSubspace, katoT v ∈ oddSubspace := by
  intro v hv
  rw [mem_oddSubspace_iff_reflectMuI] at hv ⊢
  rw [← katoT_reflectMuI, hv, map_neg]

/-- The restriction $T_{\mathrm{even}}$ of `katoT` to `evenSubspace`. -/
def katoTeven : evenSubspace →L[ℂ] evenSubspace :=
  katoT.restrict katoT_mapsTo_evenSubspace

/-- The restriction $T_{\mathrm{odd}}$ of `katoT` to `oddSubspace`. -/
def katoTodd : oddSubspace →L[ℂ] oddSubspace :=
  katoT.restrict katoT_mapsTo_oddSubspace

/-- Unfolding formula for `katoTeven`. -/
theorem katoTeven_def : katoTeven = katoT.restrict katoT_mapsTo_evenSubspace := by
  rw [katoTeven]

/-- Unfolding formula for `katoTodd`. -/
theorem katoTodd_def : katoTodd = katoT.restrict katoT_mapsTo_oddSubspace := by
  rw [katoTodd]

@[simp]
theorem katoTeven_apply (v : evenSubspace) :
    (katoTeven v : Lp ℂ 2 muI) = katoT (v : Lp ℂ 2 muI) := by
  rw [katoTeven_def, ContinuousLinearMap.coe_restrict_apply]

@[simp]
theorem katoTodd_apply (v : oddSubspace) :
    (katoTodd v : Lp ℂ 2 muI) = katoT (v : Lp ℂ 2 muI) := by
  rw [katoTodd_def, ContinuousLinearMap.coe_restrict_apply]

/-- Self-adjointness of `katoTeven` on `evenSubspace`. -/
theorem isSelfAdjoint_katoTeven : IsSelfAdjoint katoTeven := by
  refine ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2 fun u v ↦ ?_
  change ⟪(katoTeven u : Lp ℂ 2 muI), (v : Lp ℂ 2 muI)⟫_ℂ =
    ⟪(u : Lp ℂ 2 muI), (katoTeven v : Lp ℂ 2 muI)⟫_ℂ
  rw [katoTeven_apply, katoTeven_apply]
  exact isSelfAdjoint_katoT.isSymmetric (u : Lp ℂ 2 muI) (v : Lp ℂ 2 muI)

/-- Self-adjointness of `katoTodd` on `oddSubspace`. -/
theorem isSelfAdjoint_katoTodd : IsSelfAdjoint katoTodd := by
  refine ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2 fun u v ↦ ?_
  change ⟪(katoTodd u : Lp ℂ 2 muI), (v : Lp ℂ 2 muI)⟫_ℂ =
    ⟪(u : Lp ℂ 2 muI), (katoTodd v : Lp ℂ 2 muI)⟫_ℂ
  rw [katoTodd_apply, katoTodd_apply]
  exact isSelfAdjoint_katoT.isSymmetric (u : Lp ℂ 2 muI) (v : Lp ℂ 2 muI)

end SubspacesAndOperator

/-! ### 3. The family of step functions $h_x \in L^2(\mathbb{R})$ -/

section KatoHx

/-- Pointwise definition of $h_x : \mathbb{R} \to \mathbb{C}$: $\mathbf{1}_{(0, x)}$ for $x \ge 0$
and $-\mathbf{1}_{(x, 0)}$ for $x < 0$. -/
def katoHxFun (x t : ℝ) : ℂ :=
  if 0 ≤ x then (if t ∈ Set.Ioo 0 x then 1 else 0) else (if t ∈ Set.Ioo x 0 then -1 else 0)

/-- Unfolding formula for `katoHxFun`. -/
theorem katoHxFun_def (x t : ℝ) :
    katoHxFun x t = if 0 ≤ x then (if t ∈ Set.Ioo 0 x then 1 else 0)
      else (if t ∈ Set.Ioo x 0 then -1 else 0) := by
  rw [katoHxFun]

private theorem katoHxFun_eq_indicator (x : ℝ) :
    katoHxFun x = if 0 ≤ x then (Set.Ioo 0 x).indicator (fun _ ↦ (1 : ℂ))
      else (Set.Ioo x 0).indicator (fun _ ↦ (-1 : ℂ)) := by
  ext t
  by_cases hx : 0 ≤ x <;> simp [katoHxFun_def, hx, Set.indicator_apply]

/-- For every $x \in \mathbb{R}$, `katoHxFun x` belongs to $L^2(\mathbb{R})$. -/
theorem memLp_katoHxFun (x : ℝ) : MemLp (katoHxFun x) 2 (volume : Measure ℝ) := by
  rw [katoHxFun_eq_indicator]
  split_ifs
  · exact memLp_indicator_const 2 measurableSet_Ioo.nullMeasurableSet 1
      (.inr measure_Ioo_lt_top.ne)
  · exact memLp_indicator_const 2 measurableSet_Ioo.nullMeasurableSet (-1)
      (.inr measure_Ioo_lt_top.ne)

/-- The step function $h_x$ as an element of $L^2(\mathbb{R}; \mathbb{C})$. -/
def katoHx (x : ℝ) : Lp ℂ 2 (volume : Measure ℝ) :=
  (memLp_katoHxFun x).toLp (katoHxFun x)

/-- Unfolding formula for `katoHx`. -/
theorem katoHx_def (x : ℝ) : katoHx x = (memLp_katoHxFun x).toLp (katoHxFun x) := by
  rw [katoHx]

/-- `katoHx x` agrees a.e. with `katoHxFun x`. -/
theorem coeFn_katoHx (x : ℝ) : (katoHx x : ℝ → ℂ) =ᵐ[volume] katoHxFun x := by
  rw [katoHx_def]
  exact (memLp_katoHxFun x).coeFn_toLp

private theorem katoHxFun_sub_of_ne {x y t : ℝ} (hxy : x ≤ y) (ht0 : t ≠ 0) (htx : t ≠ x)
    (hty : t ≠ y) :
    katoHxFun y t - katoHxFun x t = (Set.Ioo x y).indicator (fun _ ↦ (1 : ℂ)) t := by
  rw [katoHxFun_def, katoHxFun_def, Set.indicator_apply]
  simp only [Set.mem_Ioo]
  rcases lt_or_gt_of_ne htx with htx_lt | htx_gt
  · have hty_lt : t < y := htx_lt.trans_le hxy
    have hnot_xy : ¬ (x < t ∧ t < y) := fun h ↦ htx_lt.not_gt h.1
    simp only [hnot_xy, ↓reduceIte]
    rcases lt_or_gt_of_ne ht0 with ht0_lt | ht0_gt
    · by_cases hx0 : 0 ≤ x <;> by_cases hy0 : 0 ≤ y <;>
        simp [hx0, hy0, ht0_lt.not_gt, htx_lt.not_gt, hty_lt.not_gt]
    · have hx0 : 0 ≤ x := (ht0_gt.trans htx_lt).le
      have hy0 : 0 ≤ y := hx0.trans hxy
      simp [hx0, hy0, ht0_gt, htx_lt, hty_lt]
  · rcases lt_or_gt_of_ne hty with hty_lt | hty_gt
    · simp only [htx_gt, hty_lt, and_self, ↓reduceIte]
      rcases lt_or_gt_of_ne ht0 with ht0_lt | ht0_gt
      · have hx0 : ¬ 0 ≤ x := not_le.2 (htx_gt.trans ht0_lt)
        by_cases hy0 : 0 ≤ y <;>
          simp [hx0, hy0, ht0_lt.not_gt, hty_lt.not_gt, ht0_lt]
      · have hy0 : 0 ≤ y := (ht0_gt.trans hty_lt).le
        by_cases hx0 : 0 ≤ x <;>
          simp [hx0, hy0, ht0_gt, htx_gt.not_gt, ht0_gt.not_gt]
    · have hnot_xy : ¬ (x < t ∧ t < y) := fun h ↦ hty_gt.not_gt h.2
      simp only [hnot_xy, ↓reduceIte]
      rcases lt_or_gt_of_ne ht0 with ht0_lt | ht0_gt
      · have hy0 : ¬ 0 ≤ y := not_le.2 (hty_gt.trans ht0_lt)
        have hx0 : ¬ 0 ≤ x := not_le.2 (hxy.trans_lt (hty_gt.trans ht0_lt))
        simp [hx0, hy0, htx_gt, hty_gt, ht0_lt]
      · by_cases hx0 : 0 ≤ x <;> by_cases hy0 : 0 ≤ y <;>
          simp [hx0, hy0, htx_gt.not_gt, hty_gt.not_gt, ht0_gt.not_gt]

/-- For $x \le y$, $h_y - h_x$ agrees almost everywhere with $\mathbf{1}_{(x, y)}$. -/
theorem katoHx_sub_eq_indicator {x y : ℝ} (hxy : x ≤ y) :
    ((katoHx y - katoHx x : Lp ℂ 2 volume) : ℝ → ℂ) =ᵐ[volume]
      (Set.Ioo x y).indicator (fun _ ↦ (1 : ℂ)) := by
  filter_upwards [Lp.coeFn_sub (katoHx y) (katoHx x), coeFn_katoHx y, coeFn_katoHx x,
    (volume : Measure ℝ).ae_ne 0, (volume : Measure ℝ).ae_ne x,
    (volume : Measure ℝ).ae_ne y] with t hsub hy hx ht0 htx hty
  rw [hsub, Pi.sub_apply, hy, hx]
  exact katoHxFun_sub_of_ne hxy ht0 htx hty

/-- Squared $L^2(\mathbb{R})$ norm identity $\|h_x - h_y\|_{L^2}^2 = |x - y|$. -/
theorem norm_sq_katoHx_sub (x y : ℝ) : ‖katoHx x - katoHx y‖ ^ 2 = |x - y| := by
  wlog hxy : x ≤ y
  · rw [norm_sub_rev, abs_sub_comm]
    exact this y x (le_of_not_ge hxy)
  have heq : katoHx y - katoHx x =
      indicatorConstLp 2 measurableSet_Ioo measure_Ioo_lt_top.ne (1 : ℂ) :=
    Lp.ext ((katoHx_sub_eq_indicator hxy).trans indicatorConstLp_coeFn.symm)
  rw [norm_sub_rev, heq, norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top]
  simp only [norm_one, one_mul, Real.volume_real_Ioo_of_le hxy, ENNReal.toReal_ofNat, one_div]
  rw [← one_div, ← Real.sqrt_eq_rpow, Real.sq_sqrt (sub_nonneg.2 hxy),
    abs_of_nonpos (sub_nonpos.2 hxy), neg_sub]

/-- Continuity of $x \mapsto h_x$ as a map $\mathbb{R} \to L^2(\mathbb{R}; \mathbb{C})$. -/
theorem continuous_katoHx : Continuous katoHx := by
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε ^ 2, sq_pos_of_pos hε, fun y hy ↦ ?_⟩
  rw [Real.dist_eq] at hy
  rw [dist_eq_norm]
  have hsq : ‖katoHx y - katoHx x‖ ^ 2 < ε ^ 2 := by
    rw [norm_sq_katoHx_sub y x]
    exact hy
  exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq

end KatoHx

end Papers.arxiv_2608_07805
