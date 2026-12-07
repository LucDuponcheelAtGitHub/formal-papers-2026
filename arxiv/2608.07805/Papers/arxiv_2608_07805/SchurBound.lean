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

public import Papers.arxiv_2608_07805.LogSinc

import PaperLib.Analysis.IntegralOperator.RegularKernel
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Schur Norm Bound for the Integral Operator $T$

This module formalizes the simple Schur-test operator norm bound from Frank and Ivanisvili,
*A counterexample to the Kato conjecture for positive commutators* (`arXiv:2608.07805v1`):

1. Strict monotonicity of $F''(t) = (\sin t)^{-2} - t^{-2}$ on $[0, \pi / 2]$ via positivity of
   the auxiliary functions $\sin t - t \cos t$, $r(t) = t(1 + 2\cos^2 t) - 3\sin t \cos t$, and
   $h(t) = 3 \ln(\mathrm{sinc}\,t) - \ln(\cos t)$, yielding the uniform bound
   $F''(t) \le F''(\pi/2) = 1 - 4/\pi^2 < 3/5$ for $|t| \le \pi / 2$.
2. The pointwise kernel bound $0 \le T(\theta, \varphi) \le 3/5$ for all $\theta, \varphi \in I$.
3. Schur's test on $L^2(I, \mu_I)$ showing $\|T_{\mathrm{even}}\| \le \|T\| \le 3\pi/5$.

## Main declarations

- `Papers.«arxiv-2608.07805».logSincSecondDeriv_strictMonoOn`,
  `Papers.«arxiv-2608.07805».logSincSecondDeriv_monoOn`,
  `Papers.«arxiv-2608.07805».logSincSecondDeriv_pi_div_two`,
  `Papers.«arxiv-2608.07805».logSincSecondDeriv_pi_div_two_lt_three_fifths`,
  `Papers.«arxiv-2608.07805».logSincSecondDeriv_le_at_pi_div_two`,
  `Papers.«arxiv-2608.07805».logSincSecondDeriv_lt_three_fifths`.
- `Papers.«arxiv-2608.07805».katoTKernel_nonneg_and_le_three_fifths`.
- `Papers.«arxiv-2608.07805».norm_katoTeven_le_norm_katoT`,
  `Papers.«arxiv-2608.07805».norm_katoT_le_three_pi_div_five`,
  `Papers.«arxiv-2608.07805».norm_katoTeven_le_three_pi_div_five`,
  `Papers.«arxiv-2608.07805».norm_katoT_lt_two`,
  `Papers.«arxiv-2608.07805».norm_katoTeven_lt_two`.

## Source correspondence

- `main_v4.tex` (`arXiv:2608.07805v1`):
  - `\label{eq:F-third}`, `\label{eq:sine-cosine-cubic}`, `\label{eq:h-prime}`,
    `\label{eq:r-prime}`: `Papers.«arxiv-2608.07805».logSincSecondDeriv_strictMonoOn`,
    `Papers.«arxiv-2608.07805».logSincSecondDeriv_monoOn`,
    `Papers.«arxiv-2608.07805».logSincSecondDeriv_pi_div_two`,
    `Papers.«arxiv-2608.07805».logSincSecondDeriv_pi_div_two_lt_three_fifths`,
    `Papers.«arxiv-2608.07805».logSincSecondDeriv_le_at_pi_div_two`,
    `Papers.«arxiv-2608.07805».logSincSecondDeriv_lt_three_fifths`.
  - `\label{eq:k-bound}`, `\label{eq:cos-product-bound}`:
    `Papers.«arxiv-2608.07805».katoTKernel_nonneg_and_le_three_fifths`.
  - `\label{lem:k-bound}`: `Papers.«arxiv-2608.07805».norm_katoTeven_le_norm_katoT`,
    `Papers.«arxiv-2608.07805».norm_katoT_le_three_pi_div_five`,
    `Papers.«arxiv-2608.07805».norm_katoTeven_le_three_pi_div_five`,
    `Papers.«arxiv-2608.07805».norm_katoT_lt_two`,
    `Papers.«arxiv-2608.07805».norm_katoTeven_lt_two`.

-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2608_07805

/-! ### 1. Monotonicity and upper bound of $F''$ on $[0, \pi / 2]$ -/

section Monotonicity

private theorem sin_sub_mul_cos_pos {t : ℝ} (ht0 : 0 < t) (htpi : t < Real.pi) :
    0 < Real.sin t - t * Real.cos t := by
  let f : ℝ → ℝ := fun x ↦ Real.sin x - x * Real.cos x
  have hf_cont : ContinuousOn f (Set.Icc 0 Real.pi) :=
    (Real.continuous_sin.sub (continuous_id.mul Real.continuous_cos)).continuousOn
  have hf_deriv : ∀ x ∈ interior (Set.Icc 0 Real.pi),
      HasDerivWithinAt f (x * Real.sin x) (interior (Set.Icc 0 Real.pi)) x := fun x _ ↦ by
    have hd := (Real.hasDerivAt_sin x).sub ((hasDerivAt_id x).mul (Real.hasDerivAt_cos x))
    refine (hd.congr_deriv ?_).hasDerivWithinAt
    dsimp only [id_eq]
    ring
  have hf_pos : ∀ x ∈ interior (Set.Icc 0 Real.pi), 0 < x * Real.sin x := fun x hx ↦ by
    rw [interior_Icc] at hx
    exact mul_pos hx.1 (Real.sin_pos_of_mem_Ioo hx)
  have hf_mono : StrictMonoOn f (Set.Icc 0 Real.pi) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 Real.pi) hf_cont hf_deriv hf_pos
  have hf0 : f 0 = 0 := by simp [f]
  rw [← hf0]
  exact hf_mono ⟨le_rfl, Real.pi_pos.le⟩ ⟨ht0.le, htpi.le⟩ ht0

private theorem auxR_pos {t : ℝ} (ht0 : 0 < t) (htpi : t < Real.pi / 2) :
    0 < t * (1 + 2 * Real.cos t ^ 2) - 3 * Real.sin t * Real.cos t := by
  let r : ℝ → ℝ := fun x ↦ x * (1 + 2 * Real.cos x ^ 2) - 3 * Real.sin x * Real.cos x
  have hr_cont : ContinuousOn r (Set.Icc 0 (Real.pi / 2)) := by
    have hcont : Continuous r :=
      (continuous_id.mul
        (continuous_const.add (continuous_const.mul (Real.continuous_cos.pow 2)))).sub
        ((continuous_const.mul Real.continuous_sin).mul Real.continuous_cos)
    exact hcont.continuousOn
  have hr_deriv : ∀ x ∈ interior (Set.Icc 0 (Real.pi / 2)),
      HasDerivWithinAt r (4 * Real.sin x * (Real.sin x - x * Real.cos x))
        (interior (Set.Icc 0 (Real.pi / 2))) x := fun x _ ↦ by
    have h1 : HasDerivAt (fun y : ℝ ↦ 1 + 2 * Real.cos y ^ 2)
        (0 + 2 * (2 * Real.cos x ^ 1 * (-Real.sin x))) x :=
      (hasDerivAt_const x 1).add (((Real.hasDerivAt_cos x).pow 2).const_mul 2)
    have h2 : HasDerivAt (fun y : ℝ ↦ y * (1 + 2 * Real.cos y ^ 2))
        (1 * (1 + 2 * Real.cos x ^ 2) +
          x * (0 + 2 * (2 * Real.cos x ^ 1 * (-Real.sin x)))) x :=
      (hasDerivAt_id x).mul h1
    have h3 : HasDerivAt (fun y : ℝ ↦ 3 * Real.sin y * Real.cos y)
        (3 * Real.cos x * Real.cos x + 3 * Real.sin x * (-Real.sin x)) x :=
      ((Real.hasDerivAt_sin x).const_mul 3).mul (Real.hasDerivAt_cos x)
    refine ((h2.sub h3).congr_deriv ?_).hasDerivWithinAt
    have hpyth : Real.sin x ^ 2 + Real.cos x ^ 2 = 1 := Real.sin_sq_add_cos_sq x
    linear_combination -hpyth
  have hr_pos : ∀ x ∈ interior (Set.Icc 0 (Real.pi / 2)),
      0 < 4 * Real.sin x * (Real.sin x - x * Real.cos x) := fun x hx ↦ by
    rw [interior_Icc] at hx
    have hx_pi : x < Real.pi := hx.2.trans (half_lt_self Real.pi_pos)
    have hsin : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx.1 hx_pi
    exact mul_pos (mul_pos (by norm_num) hsin) (sin_sub_mul_cos_pos hx.1 hx_pi)
  have hr_mono : StrictMonoOn r (Set.Icc 0 (Real.pi / 2)) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 (Real.pi / 2)) hr_cont hr_deriv hr_pos
  have hr0 : r 0 = 0 := by simp [r]
  rw [← hr0]
  exact hr_mono ⟨le_rfl, (div_nonneg Real.pi_pos.le (by norm_num))⟩ ⟨ht0.le, htpi.le⟩ ht0

private theorem cos_lt_sinc_pow_three {t : ℝ} (ht0 : 0 < t) (htpi : t < Real.pi / 2) :
    Real.cos t < (Real.sin t / t) ^ 3 := by
  let h : ℝ → ℝ := fun x ↦ 3 * Real.log (Real.sinc x) - Real.log (Real.cos x)
  let S : Set ℝ := Set.Ico 0 (Real.pi / 2)
  have hS_sinc_pos : ∀ x ∈ S, 0 < Real.sinc x := fun x hx ↦ by
    refine Real.sinc_pos (abs_lt.2 ⟨?_, ?_⟩)
    · linarith [hx.1, Real.pi_pos]
    · exact hx.2.trans (half_lt_self Real.pi_pos)
  have hS_cos_pos : ∀ x ∈ S, 0 < Real.cos x := fun x hx ↦
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩
  have hh_cont : ContinuousOn h S := by
    have h1 : ContinuousOn (fun x ↦ 3 * Real.log (Real.sinc x)) S :=
      continuousOn_const.mul
        ((Real.continuous_sinc.continuousOn.log fun x hx ↦ (hS_sinc_pos x hx).ne'))
    have h2 : ContinuousOn (fun x ↦ Real.log (Real.cos x)) S :=
      Real.continuous_cos.continuousOn.log fun x hx ↦ (hS_cos_pos x hx).ne'
    exact h1.sub h2
  have hh_deriv : ∀ x ∈ interior S,
      HasDerivWithinAt h
        ((x * (1 + 2 * Real.cos x ^ 2) - 3 * Real.sin x * Real.cos x) /
          (x * Real.sin x * Real.cos x))
        (interior S) x := fun x hx ↦ by
    rw [interior_Ico] at hx
    have hx0 : x ≠ 0 := hx.1.ne'
    have hx_pi : x < Real.pi := hx.2.trans (half_lt_self Real.pi_pos)
    have hsin_pos : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx.1 hx_pi
    have hcos_pos : 0 < Real.cos x := hS_cos_pos x ⟨hx.1.le, hx.2⟩
    have hdiv : HasDerivAt (fun y : ℝ ↦ Real.sin y / y)
        ((Real.cos x * x - Real.sin x * 1) / x ^ 2) x :=
      (Real.hasDerivAt_sin x).div (hasDerivAt_id x) hx0
    have hsin_div_ne : Real.sin x / x ≠ 0 := div_ne_zero hsin_pos.ne' hx0
    have hlog1 : HasDerivAt (fun y : ℝ ↦ 3 * Real.log (Real.sin y / y))
        (3 * (((Real.cos x * x - Real.sin x * 1) / x ^ 2) / (Real.sin x / x))) x :=
      (hdiv.log hsin_div_ne).const_mul 3
    have hlog2 : HasDerivAt (fun y : ℝ ↦ Real.log (Real.cos y))
        ((-Real.sin x) / Real.cos x) x :=
      (Real.hasDerivAt_cos x).log hcos_pos.ne'
    have heq : h =ᶠ[𝓝 x] fun y : ℝ ↦ 3 * Real.log (Real.sin y / y) - Real.log (Real.cos y) := by
      filter_upwards [compl_singleton_mem_nhds hx0] with y hy
      dsimp only [h]
      rw [Real.sinc_of_ne_zero hy]
    refine (((hlog1.sub hlog2).congr_of_eventuallyEq heq).congr_deriv ?_).hasDerivWithinAt
    have hpyth : Real.sin x ^ 2 + Real.cos x ^ 2 = 1 := Real.sin_sq_add_cos_sq x
    field_simp [hx0, hsin_pos.ne', hcos_pos.ne']
    linear_combination x * hpyth
  have hh_pos : ∀ x ∈ interior S,
      0 < (x * (1 + 2 * Real.cos x ^ 2) - 3 * Real.sin x * Real.cos x) /
        (x * Real.sin x * Real.cos x) := fun x hx ↦ by
    rw [interior_Ico] at hx
    have hsin_pos : 0 < Real.sin x :=
      Real.sin_pos_of_pos_of_lt_pi hx.1 (hx.2.trans (half_lt_self Real.pi_pos))
    have hcos_pos : 0 < Real.cos x := hS_cos_pos x ⟨hx.1.le, hx.2⟩
    exact div_pos (auxR_pos hx.1 hx.2) (mul_pos (mul_pos hx.1 hsin_pos) hcos_pos)
  have hh_mono : StrictMonoOn h (Set.Ico 0 (Real.pi / 2)) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Ico 0 (Real.pi / 2)) hh_cont hh_deriv hh_pos
  have hh0 : h 0 = 0 := by simp [h]
  have hht : 0 < h t := by
    rw [← hh0]
    exact hh_mono ⟨le_rfl, div_pos Real.pi_pos (by norm_num)⟩ ⟨ht0.le, htpi⟩ ht0
  have hlog_lt : Real.log (Real.cos t) < Real.log (Real.sinc t ^ 3) := by
    rw [Real.log_pow, Nat.cast_ofNat]
    dsimp only [h] at hht
    linarith
  have hsinc_pos : 0 < Real.sinc t := hS_sinc_pos t ⟨ht0.le, htpi⟩
  have hcos_pos : 0 < Real.cos t := hS_cos_pos t ⟨ht0.le, htpi⟩
  have hlt : Real.cos t < Real.sinc t ^ 3 :=
    (Real.log_lt_log_iff hcos_pos (pow_pos hsinc_pos 3)).1 hlog_lt
  rwa [Real.sinc_of_ne_zero ht0.ne'] at hlt

/-- Strict monotonicity of $F''(t) = (\sin t)^{-2} - t^{-2}$ on $[0, \pi / 2]$. -/
theorem logSincSecondDeriv_strictMonoOn :
    StrictMonoOn logSincSecondDeriv (Set.Icc 0 (Real.pi / 2)) := by
  have hsub : Set.Icc 0 (Real.pi / 2) ⊆ Set.Ioo (-Real.pi) Real.pi := fun x hx ↦
    ⟨by linarith [hx.1, Real.pi_pos], hx.2.trans_lt (half_lt_self Real.pi_pos)⟩
  have hcont : ContinuousOn logSincSecondDeriv (Set.Icc 0 (Real.pi / 2)) :=
    continuousOn_logSincSecondDeriv.mono hsub
  have hderiv : ∀ t ∈ interior (Set.Icc 0 (Real.pi / 2)),
      HasDerivWithinAt logSincSecondDeriv (2 / t ^ 3 - 2 * Real.cos t / Real.sin t ^ 3)
        (interior (Set.Icc 0 (Real.pi / 2))) t := fun t ht ↦ by
    rw [interior_Icc] at ht
    have ht0 : t ≠ 0 := ht.1.ne'
    have hsin_ne : Real.sin t ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi ht.1 (ht.2.trans (half_lt_self Real.pi_pos))).ne'
    have hd : HasDerivAt (fun x : ℝ ↦ (Real.sin x)⁻¹ ^ 2 - x⁻¹ ^ 2)
        (2 * (Real.sin t)⁻¹ ^ 1 * (-Real.cos t / Real.sin t ^ 2) -
          2 * t⁻¹ ^ 1 * (-(t ^ 2)⁻¹)) t :=
      (((Real.hasDerivAt_sin t).inv hsin_ne).pow 2).sub ((hasDerivAt_inv ht0).pow 2)
    have heq : logSincSecondDeriv =ᶠ[𝓝 t] fun x : ℝ ↦ (Real.sin x)⁻¹ ^ 2 - x⁻¹ ^ 2 := by
      filter_upwards [compl_singleton_mem_nhds ht0] with x hx
      exact logSincSecondDeriv_of_ne_zero hx
    refine ((hd.congr_of_eventuallyEq heq).congr_deriv ?_).hasDerivWithinAt
    field_simp [ht0, hsin_ne]
    ring
  have hpos : ∀ t ∈ interior (Set.Icc 0 (Real.pi / 2)),
      0 < 2 / t ^ 3 - 2 * Real.cos t / Real.sin t ^ 3 := fun t ht ↦ by
    rw [interior_Icc] at ht
    have hsin_pos : 0 < Real.sin t :=
      Real.sin_pos_of_pos_of_lt_pi ht.1 (ht.2.trans (half_lt_self Real.pi_pos))
    have hcube : Real.cos t < (Real.sin t / t) ^ 3 := cos_lt_sinc_pow_three ht.1 ht.2
    have hid : 2 / t ^ 3 - 2 * Real.cos t / Real.sin t ^ 3 =
        2 * ((Real.sin t / t) ^ 3 - Real.cos t) / Real.sin t ^ 3 := by
      field_simp [ht.1.ne', hsin_pos.ne']
    rw [hid]
    exact div_pos (mul_pos (by norm_num) (sub_pos.2 hcube)) (pow_pos hsin_pos 3)
  exact strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 (Real.pi / 2)) hcont hderiv hpos

/-- Monotonicity of $F''$ on $[0, \pi / 2]$. -/
theorem logSincSecondDeriv_monoOn :
    MonotoneOn logSincSecondDeriv (Set.Icc 0 (Real.pi / 2)) :=
  logSincSecondDeriv_strictMonoOn.monotoneOn

/-- Exact evaluation $F''(\pi / 2) = 1 - 4 / \pi^2$. -/
theorem logSincSecondDeriv_pi_div_two :
    logSincSecondDeriv (Real.pi / 2) = 1 - 4 / Real.pi ^ 2 := by
  have hne : Real.pi / 2 ≠ 0 := (div_pos Real.pi_pos (by norm_num)).ne'
  rw [logSincSecondDeriv_of_ne_zero hne, Real.sin_pi_div_two]
  ring

/-- Strict numerical upper bound $F''(\pi / 2) < 3 / 5$. -/
theorem logSincSecondDeriv_pi_div_two_lt_three_fifths :
    logSincSecondDeriv (Real.pi / 2) < 3 / 5 := by
  rw [logSincSecondDeriv_pi_div_two]
  have hpi_sq_pos : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  have hpi_sq_lt : Real.pi ^ 2 < 10 := by nlinarith [Real.pi_pos, Real.pi_lt_d2]
  have hdiv : (2 / 5 : ℝ) < 4 / Real.pi ^ 2 := by
    rw [div_lt_div_iff₀ (by norm_num) hpi_sq_pos]
    linarith
  linarith

/-- For $|t| \le \pi / 2$, $F''(t) \le F''(\pi / 2)$. -/
theorem logSincSecondDeriv_le_at_pi_div_two {t : ℝ} (ht : |t| ≤ Real.pi / 2) :
    logSincSecondDeriv t ≤ logSincSecondDeriv (Real.pi / 2) := by
  have heven : logSincSecondDeriv t = logSincSecondDeriv |t| := by
    rcases le_or_gt 0 t with ht0 | ht0
    · rw [abs_of_nonneg ht0]
    · rw [abs_of_neg ht0, logSincSecondDeriv_neg]
  rw [heven]
  exact logSincSecondDeriv_monoOn ⟨abs_nonneg t, ht⟩
    ⟨div_nonneg Real.pi_pos.le (by norm_num), le_rfl⟩ ht

/-- For $|t| \le \pi / 2$, $F''(t) < 3 / 5$. -/
theorem logSincSecondDeriv_lt_three_fifths {t : ℝ} (ht : |t| ≤ Real.pi / 2) :
    logSincSecondDeriv t < 3 / 5 :=
  (logSincSecondDeriv_le_at_pi_div_two ht).trans_lt logSincSecondDeriv_pi_div_two_lt_three_fifths

end Monotonicity

/-! ### 2. Pointwise kernel bound $0 \le T(\theta, \varphi) \le 3 / 5$ -/

section KernelBound

private theorem katoTKernel_le_half_of_pi_div_two_le {θ φ : ℝ} (hθ : θ ∈ katoI)
    (hφ : φ ∈ katoI) (ht : Real.pi / 2 ≤ |θ - φ|) : katoTKernel θ φ ≤ 1 / 2 := by
  set t := θ - φ
  have ht_mem : t ∈ Set.Ioo (-Real.pi) Real.pi := sub_mem_Ioo_of_mem_katoI hθ hφ
  have ht0 : t ≠ 0 := fun h0 ↦ by
    rw [h0, abs_zero] at ht
    linarith [Real.pi_pos]
  have hcos_prod : Real.cos θ * Real.cos φ ≤ Real.cos (t / 2) ^ 2 := by
    have hid1 : 2 * (Real.cos θ * Real.cos φ) = Real.cos t + Real.cos (θ + φ) := by
      dsimp only [t]
      rw [Real.cos_sub, Real.cos_add]
      ring
    have hid2 : Real.cos t = 2 * Real.cos (t / 2) ^ 2 - 1 := by
      simpa [two_mul] using Real.cos_two_mul (t / 2)
    have hle : Real.cos (θ + φ) ≤ 1 := Real.cos_le_one _
    linarith
  have hcos_half_ne : Real.cos (t / 2) ≠ 0 := by
    have ht_abs := abs_lt.1 (abs_lt.2 ht_mem)
    exact (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne'
  have hsin_half_sq : (1 / 2 : ℝ) ≤ Real.sin (t / 2) ^ 2 := by
    have hle_pi_div_4 : Real.pi / 4 ≤ |t| / 2 := by linarith
    have hle_pi_div_2 : |t| / 2 ≤ Real.pi / 2 := by linarith [(abs_lt.2 ht_mem).le]
    have hsin_mono : Real.sin (Real.pi / 4) ≤ Real.sin (|t| / 2) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hle_pi_div_2 hle_pi_div_4
    have hsin_eq : Real.sin (|t| / 2) ^ 2 = Real.sin (t / 2) ^ 2 := by
      rcases le_or_gt 0 t with htp | htn
      · rw [abs_of_nonneg htp]
      · rw [abs_of_neg htn, neg_div, Real.sin_neg, neg_sq]
    rw [← hsin_eq]
    have hsin_ge : √2 / 2 ≤ Real.sin (|t| / 2) := Real.sin_pi_div_four ▸ hsin_mono
    have hsq : (√2 / 2 : ℝ) ^ 2 ≤ Real.sin (|t| / 2) ^ 2 := by
      nlinarith [hsin_ge, Real.sqrt_nonneg 2]
    have hval : (√2 / 2 : ℝ) ^ 2 = 1 / 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    linarith
  have hsin_half_ne : Real.sin (t / 2) ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero] at hsin_half_sq
    norm_num at hsin_half_sq
  have hc1 : 0 ≤ Real.cos θ :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [(mem_katoI_iff.1 hθ).1], (mem_katoI_iff.1 hθ).2⟩).le
  have hc2 : 0 ≤ Real.cos φ :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [(mem_katoI_iff.1 hφ).1], (mem_katoI_iff.1 hφ).2⟩).le
  rw [katoTKernel_def, logSincSecondDeriv_of_ne_zero ht0]
  have hdrop : (Real.sin t)⁻¹ ^ 2 - t⁻¹ ^ 2 ≤ (Real.sin t)⁻¹ ^ 2 := sub_le_self _ (sq_nonneg _)
  have h1 : Real.cos θ * Real.cos φ * ((Real.sin t)⁻¹ ^ 2 - t⁻¹ ^ 2) ≤
      Real.cos (t / 2) ^ 2 * (Real.sin t)⁻¹ ^ 2 :=
    (mul_le_mul_of_nonneg_left hdrop (mul_nonneg hc1 hc2)).trans
      (mul_le_mul_of_nonneg_right hcos_prod (sq_nonneg _))
  have hid_sin : Real.sin t = 2 * Real.sin (t / 2) * Real.cos (t / 2) := by
    simpa [two_mul] using Real.sin_two_mul (t / 2)
  have h2 : Real.cos (t / 2) ^ 2 * (Real.sin t)⁻¹ ^ 2 = (4 * Real.sin (t / 2) ^ 2)⁻¹ := by
    rw [hid_sin]
    field_simp [hsin_half_ne, hcos_half_ne]
    ring
  have h3 : (4 * Real.sin (t / 2) ^ 2)⁻¹ ≤ 1 / 2 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) (by linarith)
  exact h1.trans (h2 ▸ h3)

/-- Uniform pointwise bounds $0 \le T(\theta, \varphi) \le 3 / 5$ for $\theta, \varphi \in I$. -/
theorem katoTKernel_nonneg_and_le_three_fifths {θ φ : ℝ} (hθ : θ ∈ katoI) (hφ : φ ∈ katoI) :
    0 ≤ katoTKernel θ φ ∧ katoTKernel θ φ ≤ 3 / 5 := by
  refine ⟨katoTKernel_nonneg_of_mem hθ hφ, ?_⟩
  by_cases ht : |θ - φ| ≤ Real.pi / 2
  · have hc1 : 0 ≤ Real.cos θ :=
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [(mem_katoI_iff.1 hθ).1], (mem_katoI_iff.1 hθ).2⟩).le
    have hc2 : 0 ≤ Real.cos φ :=
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [(mem_katoI_iff.1 hφ).1], (mem_katoI_iff.1 hφ).2⟩).le
    have hcos_le : Real.cos θ * Real.cos φ ≤ 1 := by
      calc Real.cos θ * Real.cos φ ≤ 1 * 1 :=
            mul_le_mul (Real.cos_le_one θ) (Real.cos_le_one φ) hc2 zero_le_one
        _ = 1 := one_mul 1
    have hF_nn : 0 ≤ logSincSecondDeriv (θ - φ) :=
      logSincSecondDeriv_nonneg (sub_mem_Ioo_of_mem_katoI hθ hφ)
    have hF_le : logSincSecondDeriv (θ - φ) ≤ 3 / 5 :=
      (logSincSecondDeriv_lt_three_fifths ht).le
    rw [katoTKernel_def]
    calc Real.cos θ * Real.cos φ * logSincSecondDeriv (θ - φ)
        ≤ 1 * (3 / 5) :=
          mul_le_mul hcos_le hF_le hF_nn zero_le_one
      _ = 3 / 5 := one_mul _
  · push Not at ht
    exact (katoTKernel_le_half_of_pi_div_two_le hθ hφ ht.le).trans (by norm_num)

end KernelBound

/-! ### 3. Schur's test and operator norm bounds $\|T_{\mathrm{even}}\| \le \|T\| \le 3\pi / 5$ -/

section OperatorNormBound

/-- The even restriction `katoTeven` has operator norm at most `‖katoT‖`. -/
theorem norm_katoTeven_le_norm_katoT : ‖katoTeven‖ ≤ ‖katoT‖ := by
  refine ContinuousLinearMap.opNorm_le_bound katoTeven (norm_nonneg katoT) fun v ↦ ?_
  rw [← Submodule.norm_coe (katoTeven v), ← Submodule.norm_coe v, katoTeven_apply]
  exact katoT.le_opNorm (v : Lp ℂ 2 muI)

/-- Schur's test upper bound $\|T\| \le 3\pi / 5$ on $L^2(I, \mu_I)$. -/
theorem norm_katoT_le_three_pi_div_five : ‖katoT‖ ≤ 3 * Real.pi / 5 := by
  let K : ℝ → ℝ → ℂ := fun θ φ ↦ (katoTKernel θ φ : ℂ)
  have hK : AEStronglyMeasurable (Function.uncurry K) (muI.prod muI) :=
    memLp_katoTKernel.aestronglyMeasurable
  let C : ℝ≥0 := ⟨3 * Real.pi / 5, by positivity⟩
  have hmuI_univ : muI Set.univ = ENNReal.ofReal Real.pi := by
    rw [muI_def, Measure.restrict_apply_univ, katoI_def, Real.volume_Ioo]
    congr 1
    ring
  have hrow_of_mem : ∀ {θ : ℝ}, θ ∈ katoI → ∫⁻ φ, ‖K θ φ‖ₑ ∂muI ≤ (C : ℝ≥0∞) := by
    intro θ hθ
    have hae : ∀ᵐ φ ∂muI, ‖K θ φ‖ₑ ≤ ENNReal.ofReal (3 / 5) := by
      rw [muI_def]
      filter_upwards [ae_restrict_mem measurableSet_katoI] with φ hφ
      have hbd := katoTKernel_nonneg_and_le_three_fifths hθ hφ
      dsimp only [K]
      rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hbd.1]
      exact ENNReal.ofReal_le_ofReal hbd.2
    calc ∫⁻ φ, ‖K θ φ‖ₑ ∂muI
        ≤ ∫⁻ _φ, ENNReal.ofReal (3 / 5) ∂muI := lintegral_mono_ae hae
      _ = ENNReal.ofReal (3 / 5) * muI Set.univ := lintegral_const _
      _ = ENNReal.ofReal (3 / 5) * ENNReal.ofReal Real.pi := by rw [hmuI_univ]
      _ = ENNReal.ofReal (3 / 5 * Real.pi) := (ENNReal.ofReal_mul (by norm_num)).symm
      _ = ENNReal.ofReal (C : ℝ) := by
        congr 1
        change 3 / 5 * Real.pi = 3 * Real.pi / 5
        ring
      _ = (C : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
  have hA : ∀ᵐ θ ∂muI, ∫⁻ φ, ‖K θ φ‖ₑ ∂muI ≤ (C : ℝ≥0∞) :=
    (muI_def ▸ ae_restrict_mem measurableSet_katoI).mono fun _ hθ ↦ hrow_of_mem hθ
  have hB : ∀ᵐ φ ∂muI, ∫⁻ θ, ‖K θ φ‖ₑ ∂muI ≤ (C : ℝ≥0∞) := by
    refine hA.mono fun φ hφ ↦ ?_
    simpa only [K, katoTKernel_symm] using hφ
  have hfact : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  let Tschur : Lp ℂ 2 muI →L[ℂ] Lp ℂ 2 muI :=
    MeasureTheory.scalarKernelCLM K 2 hK hA hB
  have hT_eq : katoT = Tschur := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    exact (MeasureTheory.scalarKernelCLM_eq_iff.2 (coeFn_katoT v).symm).symm
  rw [hT_eq]
  have hnorm : ‖Tschur‖ ≤ max (C : ℝ) (C : ℝ) := MeasureTheory.norm_scalarKernelCLM_le_max
  exact hnorm.trans_eq (by simp only [max_self]; rfl)

/-- Schur's test upper bound $\|T_{\mathrm{even}}\| \le 3\pi / 5$ on $L^2_{\mathrm{even}}(I)$. -/
theorem norm_katoTeven_le_three_pi_div_five : ‖katoTeven‖ ≤ 3 * Real.pi / 5 :=
  norm_katoTeven_le_norm_katoT.trans norm_katoT_le_three_pi_div_five

/-- Strict upper bound $\|T\| < 2$, immediate from $\|T\| \le 3\pi / 5$. -/
theorem norm_katoT_lt_two : ‖katoT‖ < 2 := by
  have hpi : 3 * Real.pi / 5 < 2 := by linarith [Real.pi_lt_d2]
  exact norm_katoT_le_three_pi_div_five.trans_lt hpi

/-- Strict upper bound $\|T_{\mathrm{even}}\| < 2$, immediate from
$\|T_{\mathrm{even}}\| \le \|T\| < 2$. -/
theorem norm_katoTeven_lt_two : ‖katoTeven‖ < 2 :=
  norm_katoTeven_le_norm_katoT.trans_lt norm_katoT_lt_two

end OperatorNormBound

end Papers.arxiv_2608_07805
