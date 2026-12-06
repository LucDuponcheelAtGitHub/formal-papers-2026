/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlo Cattani, "A Delayed Generalized
   Lotka--Volterra Model for Threshold Instability and Structural Recognition",
   arXiv:2606.20685, https://arxiv.org/abs/2606.20685. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_20685.CriticalChar

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Critical-Delay Spectral Projection Coordinates `critZ` and `critW`

Constructs the spectral coordinate `critZ v t` along the $\pm i$ center eigenspace of
$\dot{v}(t) = -v(t - \pi/2) + g(t)$ and its complementary remainder `critW v t`, proves
$\frac{d}{dt} z[v](t) = e^{-it} g(t)$, shows that every center eigenmode `critMode c` lies in
$\ker(\mathrm{critW})$, and derives the shifted Duhamel remainder formula `critW_shift_eq`
governed solely by the exponentially decaying kernel `critTildeY`.

## Main declarations

* `Papers.arxiv_2606_20685.critZ`, `Papers.arxiv_2606_20685.critW`,
  `Papers.arxiv_2606_20685.critMode`.
* `Papers.arxiv_2606_20685.continuousOn_critZ`,
  `Papers.arxiv_2606_20685.continuousOn_critW`, `Papers.arxiv_2606_20685.critZ_sub`,
  `Papers.arxiv_2606_20685.critZ_add`, `Papers.arxiv_2606_20685.critMode_ofReal_eq`,
  `Papers.arxiv_2606_20685.hasDerivAt_critMode`, `Papers.arxiv_2606_20685.critZ_critMode`,
  `Papers.arxiv_2606_20685.critW_critMode`, `Papers.arxiv_2606_20685.hasDerivWithinAt_critZ`,
  `Papers.arxiv_2606_20685.critZ_sub_eq_integral`,
  `Papers.arxiv_2606_20685.critW_shift_eq`.

## Source correspondence

* Supports the formal disproof analysis of `\label{thm:common-delay-spectral}`
  (`4_delayed.tex:1673-1704`).

## Formalization notes

* See `Papers/arxiv_2606_20685/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2606_20685

open Complex Filter MeasureTheory Metric Set Topology
open scoped Matrix

section ProjectionDecomposition

/-- Complex spectral coordinate
$z[v](t) = e^{-i t} v(t) + i \int_{t - \pi/2}^t e^{-i s} v(s)\,ds$ on the $\pm i$ eigenspace. -/
noncomputable def critZ (v : ℝ → ℝ) (t : ℝ) : ℂ :=
  Complex.exp (-Complex.I * (t : ℂ)) * (v t : ℂ) +
    Complex.I * ∫ s in (t - critDelay)..t, Complex.exp (-Complex.I * (s : ℂ)) * (v s : ℂ)

/-- Definitional unfolding of `critZ`. -/
theorem critZ_def (v : ℝ → ℝ) (t : ℝ) :
    critZ v t = Complex.exp (-Complex.I * (t : ℂ)) * (v t : ℂ) +
      Complex.I * ∫ s in (t - critDelay)..t,
        Complex.exp (-Complex.I * (s : ℂ)) * (v s : ℂ) := by rfl

/-- Complementary non-eigenmode remainder
$w[v](t) = v(t) - 2\,\mathrm{Re}(\alpha e^{it} z[v](t))$. -/
noncomputable def critW (v : ℝ → ℝ) (t : ℝ) : ℝ :=
  v t - 2 * (critAlpha * Complex.exp (Complex.I * (t : ℂ)) * critZ v t).re

/-- Definitional unfolding of `critW`. -/
theorem critW_def (v : ℝ → ℝ) (t : ℝ) :
    critW v t = v t - 2 * (critAlpha * Complex.exp (Complex.I * (t : ℂ)) * critZ v t).re := by rfl

/-- Real $\pm i$ center eigenmode $u_1(c, t) = 2\,\mathrm{Re}(c e^{it})$. -/
noncomputable def critMode (c : ℂ) (t : ℝ) : ℝ :=
  2 * (c * Complex.exp (Complex.I * (t : ℂ))).re

/-- Definitional unfolding of `critMode`. -/
theorem critMode_def (c : ℂ) (t : ℝ) :
    critMode c t = 2 * (c * Complex.exp (Complex.I * (t : ℂ))).re := by rfl

/-- Continuous dependence of `critZ v` on `[a, b]` when `v` is continuous on `[a - critDelay, b]`.
-/
theorem continuousOn_critZ {v : ℝ → ℝ} {a b : ℝ}
    (hv : ContinuousOn v (Icc (a - critDelay) b)) :
    ContinuousOn (critZ v) (Icc a b) := by
  by_cases hab : a ≤ b
  · have hint : IntervalIntegrable
        (fun s : ℝ ↦ Complex.exp (-Complex.I * (s : ℂ)) * (v s : ℂ)) volume (a - critDelay) b :=
      ((Continuous.continuousOn (by fun_prop)).mul
        (Complex.continuous_ofReal.comp_continuousOn hv)).intervalIntegrable_of_Icc
          (by linarith [critDelay_pos, hab])
    let F : ℝ → ℂ := fun t ↦
      ∫ s in (a - critDelay)..t, Complex.exp (-Complex.I * (s : ℂ)) * (v s : ℂ)
    have hF : ContinuousOn F (Icc (a - critDelay) b) := by
      have h := intervalIntegral.continuousOn_primitive_interval' hint left_mem_uIcc
      rwa [uIcc_of_le (by linarith [critDelay_pos, hab])] at h
    have heq : EqOn (critZ v) (fun t ↦ Complex.exp (-Complex.I * (t : ℂ)) * (v t : ℂ) +
        Complex.I * (F t - F (t - critDelay))) (Icc a b) := fun t ht ↦ by
      dsimp [critZ, F]
      have h1 : IntervalIntegrable (fun s : ℝ ↦ Complex.exp (-Complex.I * (s : ℂ)) * (v s : ℂ))
          volume (a - critDelay) t := hint.mono_set (by
        rw [uIcc_of_le (by linarith [critDelay_pos, ht.1]),
          uIcc_of_le (by linarith [critDelay_pos, hab])]
        exact Icc_subset_Icc_right ht.2)
      have h2 : IntervalIntegrable (fun s : ℝ ↦ Complex.exp (-Complex.I * (s : ℂ)) * (v s : ℂ))
          volume (a - critDelay) (t - critDelay) := hint.mono_set (by
        rw [uIcc_of_le (sub_le_sub_right ht.1 critDelay),
          uIcc_of_le (by linarith [critDelay_pos, hab])]
        exact Icc_subset_Icc_right (by linarith [ht.2, critDelay_pos]))
      rw [intervalIntegral.integral_interval_sub_left h1 h2]
    refine ContinuousOn.congr ?_ heq
    have h1 :
        ContinuousOn (fun t : ℝ ↦ Complex.exp (-Complex.I * (t : ℂ)) * (v t : ℂ)) (Icc a b) :=
      (Continuous.continuousOn (by fun_prop)).mul
        (Complex.continuous_ofReal.comp_continuousOn
          (hv.mono (Icc_subset_Icc_left (by linarith [critDelay_pos]))))
    have h2 : ContinuousOn (fun t : ℝ ↦ F t - F (t - critDelay)) (Icc a b) :=
      (hF.mono (Icc_subset_Icc_left (by linarith [critDelay_pos]))).sub
        (hF.comp (Continuous.continuousOn (by fun_prop)) fun t ht ↦
          ⟨by linarith [ht.1], by linarith [ht.2, critDelay_pos]⟩)
    exact h1.add (continuousOn_const.mul h2)
  · rw [Icc_eq_empty hab]
    exact continuousOn_empty _

/-- Continuous dependence of `critW v` on `[a, b]` when `v` is continuous on `[a - critDelay, b]`.
-/
theorem continuousOn_critW {v : ℝ → ℝ} {a b : ℝ}
    (hv : ContinuousOn v (Icc (a - critDelay) b)) :
    ContinuousOn (critW v) (Icc a b) := by
  have hvab := hv.mono (Icc_subset_Icc_left (by linarith [critDelay_pos]))
  refine hvab.sub (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn ?_))
  exact (continuousOn_const.mul (Continuous.continuousOn (by fun_prop))).mul (continuousOn_critZ hv)

/-- Linearity of `critZ`: `critZ (v₁ - v₂) t = critZ v₁ t - critZ v₂ t`. -/
theorem critZ_sub {v₁ v₂ : ℝ → ℝ} {t : ℝ}
    (hv₁ : ContinuousOn v₁ (Icc (t - critDelay) t))
    (hv₂ : ContinuousOn v₂ (Icc (t - critDelay) t)) :
    critZ (fun s ↦ v₁ s - v₂ s) t = critZ v₁ t - critZ v₂ t := by
  have h1 : IntervalIntegrable (fun s : ℝ ↦ Complex.exp (-Complex.I * (s : ℂ)) * (v₁ s : ℂ))
      volume (t - critDelay) t :=
    ((Continuous.continuousOn (by fun_prop)).mul
      (Complex.continuous_ofReal.comp_continuousOn hv₁)).intervalIntegrable_of_Icc
        (by linarith [critDelay_pos])
  have h2 : IntervalIntegrable (fun s : ℝ ↦ Complex.exp (-Complex.I * (s : ℂ)) * (v₂ s : ℂ))
      volume (t - critDelay) t :=
    ((Continuous.continuousOn (by fun_prop)).mul
      (Complex.continuous_ofReal.comp_continuousOn hv₂)).intervalIntegrable_of_Icc
        (by linarith [critDelay_pos])
  dsimp [critZ]
  have hsub : (fun s : ℝ ↦ Complex.exp (-Complex.I * (s : ℂ)) * ((v₁ s - v₂ s : ℝ) : ℂ)) =
      fun s : ℝ ↦ Complex.exp (-Complex.I * (s : ℂ)) * (v₁ s : ℂ) -
        Complex.exp (-Complex.I * (s : ℂ)) * (v₂ s : ℂ) := by
    ext s; push_cast; ring
  rw [hsub, intervalIntegral.integral_sub h1 h2]
  push_cast; ring

/-- Linearity of `critZ` for addition. -/
theorem critZ_add {v₁ v₂ : ℝ → ℝ} {t : ℝ}
    (hv₁ : ContinuousOn v₁ (Icc (t - critDelay) t))
    (hv₂ : ContinuousOn v₂ (Icc (t - critDelay) t)) :
    critZ (fun s ↦ v₁ s + v₂ s) t = critZ v₁ t + critZ v₂ t := by
  have h1 : IntervalIntegrable (fun s : ℝ ↦ Complex.exp (-Complex.I * (s : ℂ)) * (v₁ s : ℂ))
      volume (t - critDelay) t :=
    ((Continuous.continuousOn (by fun_prop)).mul
      (Complex.continuous_ofReal.comp_continuousOn hv₁)).intervalIntegrable_of_Icc
        (by linarith [critDelay_pos])
  have h2 : IntervalIntegrable (fun s : ℝ ↦ Complex.exp (-Complex.I * (s : ℂ)) * (v₂ s : ℂ))
      volume (t - critDelay) t :=
    ((Continuous.continuousOn (by fun_prop)).mul
      (Complex.continuous_ofReal.comp_continuousOn hv₂)).intervalIntegrable_of_Icc
        (by linarith [critDelay_pos])
  dsimp [critZ]
  have hadd : (fun s : ℝ ↦ Complex.exp (-Complex.I * (s : ℂ)) * ((v₁ s + v₂ s : ℝ) : ℂ)) =
      fun s : ℝ ↦ Complex.exp (-Complex.I * (s : ℂ)) * (v₁ s : ℂ) +
        Complex.exp (-Complex.I * (s : ℂ)) * (v₂ s : ℂ) := by
    ext s; push_cast; ring
  rw [hadd, intervalIntegral.integral_add h1 h2]
  push_cast; ring

/-- Complex-conjugate decomposition `critMode c t = c e^{it} + c̄ e^{-it}`. -/
theorem critMode_ofReal_eq (c : ℂ) (t : ℝ) :
    (critMode c t : ℂ) =
      c * Complex.exp (Complex.I * (t : ℂ)) +
        starRingEnd ℂ c * Complex.exp (-Complex.I * (t : ℂ)) := by
  dsimp [critMode]
  have hre : ((2 * (c * Complex.exp (Complex.I * (t : ℂ))).re : ℝ) : ℂ) =
      c * Complex.exp (Complex.I * (t : ℂ)) +
        starRingEnd ℂ (c * Complex.exp (Complex.I * (t : ℂ))) := by
    apply Complex.ext
    · simp [two_mul]
    · simp; ring
  rw [hre, map_mul, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]

/-- The center mode `critMode c` solves the homogeneous critical DDE $\dot{u}(t) = -u(t -
\pi/2)$ everywhere. -/
theorem hasDerivAt_critMode (c : ℂ) (t : ℝ) :
    HasDerivAt (critMode c) (-critMode c (t - critDelay)) t := by
  have hc : HasDerivAt (fun s : ℝ ↦ c * Complex.exp (Complex.I * (s : ℂ)))
      (c * (Complex.I * Complex.exp (Complex.I * (t : ℂ)))) t := by
    have ht : HasDerivAt (fun s : ℝ ↦ Complex.I * (s : ℂ)) Complex.I t := by
      simpa using Complex.ofRealCLM.hasDerivAt.const_mul Complex.I
    convert ht.cexp.const_mul c using 1
    ring
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hc
  have hd : HasDerivAt (critMode c)
      (2 * (c * (Complex.I * Complex.exp (Complex.I * (t : ℂ)))).re) t :=
    hre.const_mul (2 : ℝ)
  refine hd.congr_deriv ?_
  have hshift : Complex.exp (Complex.I * ((t - critDelay : ℝ) : ℂ)) =
      -Complex.I * Complex.exp (Complex.I * (t : ℂ)) := by
    have h : Complex.I * ((t - critDelay : ℝ) : ℂ) =
        -Complex.I * (critDelay : ℂ) + Complex.I * (t : ℂ) := by push_cast; ring
    rw [h, Complex.exp_add, exp_neg_I_mul_critDelay]
  dsimp [critMode]
  rw [hshift]
  have hneg : -(2 * (c * (-Complex.I * Complex.exp (Complex.I * (t : ℂ)))).re) =
      2 * (c * (Complex.I * Complex.exp (Complex.I * (t : ℂ)))).re := by
    rw [show c * (-Complex.I * Complex.exp (Complex.I * (t : ℂ))) =
      -(c * (Complex.I * Complex.exp (Complex.I * (t : ℂ)))) by ring, Complex.neg_re]
    ring
  exact hneg.symm

/-- Spectral projection identity on the center eigenspace: `critZ (critMode c) t = critAlpha⁻¹ * c`.
-/
theorem critZ_critMode (c : ℂ) (t : ℝ) : critZ (critMode c) t = critAlpha⁻¹ * c := by
  dsimp [critZ]
  have heq : (fun s : ℝ ↦ Complex.exp (-Complex.I * (s : ℂ)) * (critMode c s : ℂ)) =
      fun s : ℝ ↦ c + starRingEnd ℂ c * Complex.exp (-2 * Complex.I * (s : ℂ)) := by
    ext s
    rw [critMode_ofReal_eq, mul_add, mul_left_comm (Complex.exp (-Complex.I * (s : ℂ))) c,
      mul_left_comm (Complex.exp (-Complex.I * (s : ℂ))) (starRingEnd ℂ c),
      ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    · simp
    · congr 2; ring
  rw [heq, critMode_ofReal_eq]
  have h1 : Complex.exp (-Complex.I * (t : ℂ)) *
      (c * Complex.exp (Complex.I * (t : ℂ)) +
        starRingEnd ℂ c * Complex.exp (-Complex.I * (t : ℂ))) =
      c + starRingEnd ℂ c * Complex.exp (-2 * Complex.I * (t : ℂ)) := by
    calc _ = c * (Complex.exp (-Complex.I * (t : ℂ)) * Complex.exp (Complex.I * (t : ℂ))) +
          starRingEnd ℂ c * (Complex.exp (-Complex.I * (t : ℂ)) *
            Complex.exp (-Complex.I * (t : ℂ))) := by ring
      _ = c + starRingEnd ℂ c * Complex.exp (-2 * Complex.I * (t : ℂ)) := by
          rw [← Complex.exp_add, ← Complex.exp_add,
            show -Complex.I * (t : ℂ) + Complex.I * (t : ℂ) = 0 by ring, Complex.exp_zero,
            mul_one,
            show -Complex.I * (t : ℂ) + -Complex.I * (t : ℂ) = -2 * Complex.I * (t : ℂ) by ring]
  have hint_c : ∫ _s in (t - critDelay)..t, c = (critDelay : ℂ) * c := by
    rw [intervalIntegral.integral_const, sub_sub_cancel, Complex.real_smul]
  have hint_exp : ∫ s in (t - critDelay)..t,
      starRingEnd ℂ c * Complex.exp (-2 * Complex.I * (s : ℂ)) =
      Complex.I * starRingEnd ℂ c * Complex.exp (-2 * Complex.I * (t : ℂ)) := by
    rw [intervalIntegral.integral_const_mul,
      integral_exp_mul_complex (a := t - critDelay) (b := t) (c := -2 * Complex.I)
        (by simp [Complex.I_ne_zero])]
    have hshift : Complex.exp (-2 * Complex.I * ((t - critDelay : ℝ) : ℂ)) =
        -Complex.exp (-2 * Complex.I * (t : ℂ)) := by
      have harg : -2 * Complex.I * ((t - critDelay : ℝ) : ℂ) =
          -2 * Complex.I * (t : ℂ) + ((Real.pi : ℝ) : ℂ) * Complex.I := by
        rw [critDelay_def]; push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_pi, Real.sin_pi]
      simp
    rw [hshift]
    have hdiv :
        (Complex.exp (-2 * Complex.I * (t : ℂ)) - -Complex.exp (-2 * Complex.I * (t : ℂ))) /
          (-2 * Complex.I) = Complex.I * Complex.exp (-2 * Complex.I * (t : ℂ)) := by
      have hI2 : (-2 * Complex.I) ≠ 0 := by simp [Complex.I_ne_zero]
      rw [div_eq_iff hI2]
      calc Complex.exp (-2 * Complex.I * (t : ℂ)) - -Complex.exp (-2 * Complex.I * (t : ℂ))
          = 2 * Complex.exp (-2 * Complex.I * (t : ℂ)) := by ring
        _ = (-2 * (Complex.I * Complex.I)) * Complex.exp (-2 * Complex.I * (t : ℂ)) := by
            rw [Complex.I_mul_I]; ring
        _ = Complex.I * Complex.exp (-2 * Complex.I * (t : ℂ)) * (-2 * Complex.I) := by ring
    rw [hdiv]; ring
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), hint_c, hint_exp, h1, critAlpha_inv]
  have hI2 : Complex.I * (Complex.I * starRingEnd ℂ c * Complex.exp (-2 * Complex.I * (t : ℂ))) =
      -(starRingEnd ℂ c * Complex.exp (-2 * Complex.I * (t : ℂ))) := by
    calc Complex.I * (Complex.I * starRingEnd ℂ c * Complex.exp (-2 * Complex.I * (t : ℂ)))
        = (Complex.I * Complex.I) * (starRingEnd ℂ c * Complex.exp (-2 * Complex.I * (t : ℂ))) := by
            ring
      _ = -(starRingEnd ℂ c * Complex.exp (-2 * Complex.I * (t : ℂ))) := by
          rw [Complex.I_mul_I]; ring
  rw [mul_add, hI2]
  ring

/-- Every center eigenmode `critMode c` lies identically in the kernel of `critW`. -/
theorem critW_critMode (c : ℂ) (t : ℝ) : critW (critMode c) t = 0 := by
  have heq : critAlpha * Complex.exp (Complex.I * (t : ℂ)) * (critAlpha⁻¹ * c) =
      c * Complex.exp (Complex.I * (t : ℂ)) := by
    calc critAlpha * Complex.exp (Complex.I * (t : ℂ)) * (critAlpha⁻¹ * c)
        = (critAlpha * critAlpha⁻¹) * (c * Complex.exp (Complex.I * (t : ℂ))) := by ring
      _ = c * Complex.exp (Complex.I * (t : ℂ)) := by
          rw [mul_inv_cancel₀ critAlpha_ne_zero, one_mul]
  rw [critW, critZ_critMode, heq, critMode, sub_self]

/-- Derivative identity $\frac{d}{dt} z[v](t) = e^{-it} g(t)$ for forced linear solutions
$\dot{v}(t) = -v(t - \pi/2) + g(t)$. -/
theorem hasDerivWithinAt_critZ {v g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hv_cont : ContinuousOn v (Icc (a - critDelay) b))
    (hv_deriv : ∀ t ∈ Icc a b, HasDerivWithinAt v (-v (t - critDelay) + g t) (Icc a b) t)
    {t : ℝ} (ht : t ∈ Ioo a b) :
    HasDerivAt (critZ v) (Complex.exp (-Complex.I * (t : ℂ)) * (g t : ℂ)) t := by
  let k : ℝ → ℂ := fun s ↦ Complex.exp (-Complex.I * (s : ℂ)) * (v s : ℂ)
  have hk_cont_on : ContinuousOn k (Icc (a - critDelay) b) :=
    (Continuous.continuousOn (by fun_prop)).mul
      (Complex.continuous_ofReal.comp_continuousOn hv_cont)
  have hk_int : IntervalIntegrable k volume (a - critDelay) b :=
    hk_cont_on.intervalIntegrable_of_Icc (by linarith [critDelay_pos, hab])
  let F : ℝ → ℂ := fun r ↦ ∫ s in (a - critDelay)..r, k s
  have hk_cont_at : ContinuousAt k t :=
    hk_cont_on.continuousAt (Icc_mem_nhds (by linarith [ht.1, critDelay_pos]) ht.2)
  have hk_cont_shift : ContinuousAt k (t - critDelay) :=
    hk_cont_on.continuousAt
      (Icc_mem_nhds (sub_lt_sub_right ht.1 critDelay) (by linarith [ht.2, critDelay_pos]))
  have hk_sm : ∀ x ∈ Ioo (a - critDelay) b, StronglyMeasurableAtFilter k (𝓝 x) volume :=
    (hk_cont_on.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo
  have hF_t : HasDerivAt F (k t) t :=
    intervalIntegral.integral_hasDerivAt_right
      (hk_int.mono_set (by
        rw [uIcc_of_le (by linarith [critDelay_pos, ht.1]),
          uIcc_of_le (by linarith [critDelay_pos, hab])]
        exact Icc_subset_Icc_right ht.2.le))
      (hk_sm t ⟨by linarith [ht.1, critDelay_pos], ht.2⟩) hk_cont_at
  have hF_shift : HasDerivAt (fun r ↦ F (r - critDelay)) (k (t - critDelay)) t := by
    have h1 : HasDerivAt F (k (t - critDelay)) (t - critDelay) :=
      intervalIntegral.integral_hasDerivAt_right
        (hk_int.mono_set (by
          rw [uIcc_of_le (sub_le_sub_right ht.1.le critDelay),
            uIcc_of_le (by linarith [critDelay_pos, hab])]
          exact Icc_subset_Icc_right (by linarith [ht.2, critDelay_pos])))
        (hk_sm (t - critDelay) ⟨sub_lt_sub_right ht.1 critDelay,
          by linarith [ht.2, critDelay_pos]⟩)
        hk_cont_shift
    have hsub : HasDerivAt (fun r : ℝ ↦ r - critDelay) 1 t := by
      simpa using (hasDerivAt_id t).sub_const critDelay
    exact (h1.scomp t hsub).congr_deriv (one_smul _ _)
  have hvt : HasDerivAt v (-v (t - critDelay) + g t) t :=
    (hv_deriv t ⟨ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hk_deriv : HasDerivAt k
      (-Complex.I * Complex.exp (-Complex.I * (t : ℂ)) * (v t : ℂ) +
        Complex.exp (-Complex.I * (t : ℂ)) * ((-v (t - critDelay) + g t : ℝ) : ℂ)) t := by
    have he : HasDerivAt (fun s : ℝ ↦ Complex.exp (-Complex.I * (s : ℂ)))
        (-Complex.I * Complex.exp (-Complex.I * (t : ℂ))) t := by
      have ht' : HasDerivAt (fun s : ℝ ↦ -Complex.I * (s : ℂ)) (-Complex.I) t := by
        simpa using Complex.ofRealCLM.hasDerivAt.const_mul (-Complex.I)
      convert ht'.cexp using 1; ring
    have hvc : HasDerivAt (fun s : ℝ ↦ (v s : ℂ)) ((-v (t - critDelay) + g t : ℝ) : ℂ) t :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hvt
    exact he.mul hvc
  have hZ_eq : critZ v =ᶠ[𝓝 t] fun r ↦ k r + Complex.I * (F r - F (r - critDelay)) := by
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with r hr
    dsimp [critZ, k, F]
    have h1 : IntervalIntegrable k volume (a - critDelay) r := hk_int.mono_set (by
      rw [uIcc_of_le (by linarith [critDelay_pos, hr.1]),
        uIcc_of_le (by linarith [critDelay_pos, hab])]
      exact Icc_subset_Icc_right hr.2)
    have h2 : IntervalIntegrable k volume (a - critDelay) (r - critDelay) := hk_int.mono_set (by
      rw [uIcc_of_le (sub_le_sub_right hr.1 critDelay),
        uIcc_of_le (by linarith [critDelay_pos, hab])]
      exact Icc_subset_Icc_right (by linarith [hr.2, critDelay_pos]))
    rw [intervalIntegral.integral_interval_sub_left h1 h2]
  have hsum := hk_deriv.add ((hF_t.sub hF_shift).const_mul Complex.I)
  refine (hsum.congr_of_eventuallyEq hZ_eq).congr_deriv ?_
  have hIexp : Complex.I * k (t - critDelay) =
      -(Complex.exp (-Complex.I * (t : ℂ)) * (v (t - critDelay) : ℂ)) := by
    dsimp [k]
    have harg : -Complex.I * ((t - critDelay : ℝ) : ℂ) =
        Complex.I * (critDelay : ℂ) + -Complex.I * (t : ℂ) := by push_cast; ring
    rw [harg, Complex.exp_add, exp_I_mul_critDelay]
    calc Complex.I * (Complex.I * Complex.exp (-Complex.I * (t : ℂ)) * (v (t - critDelay) : ℂ))
        = (Complex.I * Complex.I) *
            (Complex.exp (-Complex.I * (t : ℂ)) * (v (t - critDelay) : ℂ)) := by ring
      _ = -(Complex.exp (-Complex.I * (t : ℂ)) * (v (t - critDelay) : ℂ)) := by
          rw [Complex.I_mul_I]; ring
  push_cast
  calc -Complex.I * Complex.exp (-Complex.I * (t : ℂ)) * (v t : ℂ) +
        Complex.exp (-Complex.I * (t : ℂ)) * (-(v (t - critDelay) : ℂ) + (g t : ℂ)) +
        Complex.I * (k t - k (t - critDelay))
      = -Complex.I * k t - Complex.exp (-Complex.I * (t : ℂ)) * (v (t - critDelay) : ℂ) +
          Complex.exp (-Complex.I * (t : ℂ)) * (g t : ℂ) +
          Complex.I * k t - Complex.I * k (t - critDelay) := by dsimp [k]; ring
    _ = Complex.exp (-Complex.I * (t : ℂ)) * (g t : ℂ) := by rw [hIexp]; ring

/-- Integral change in `critZ v`:
$z[v](t_1) - z[v](t_0) = \int_{t_0}^{t_1} e^{-it} g(t)\,dt$. -/
theorem critZ_sub_eq_integral {v g : ℝ → ℝ} {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (hv_cont : ContinuousOn v (Icc (t₀ - critDelay) t₁))
    (hg_cont : ContinuousOn g (Icc t₀ t₁))
    (hv_deriv : ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt v (-v (t - critDelay) + g t) (Icc t₀ t₁) t) :
    critZ v t₁ - critZ v t₀ =
      ∫ t in t₀..t₁, Complex.exp (-Complex.I * (t : ℂ)) * (g t : ℂ) := by
  have hint : IntervalIntegrable (fun t : ℝ ↦ Complex.exp (-Complex.I * (t : ℂ)) * (g t : ℂ))
      volume t₀ t₁ :=
    ((Continuous.continuousOn (by fun_prop)).mul
      (Complex.continuous_ofReal.comp_continuousOn hg_cont)).intervalIntegrable_of_Icc ht
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht (continuousOn_critZ hv_cont)
    (fun t hmem ↦ hasDerivWithinAt_critZ ht hv_cont hv_deriv hmem) hint).symm

private lemma duhamelCurve_crit_apply {ϕ g : ℝ → ℝ} {τ : ℝ} (hτ : critDelay ≤ τ)
    (hϕ : ContinuousOn ϕ (Icc (-critDelay) 0)) (hg : ContinuousOn g (Ici 0)) :
    duhamelCurve critA critDelayMat critXStar (fun s _ ↦ ϕ s) (fun s _ ↦ g s) τ 0 =
      critFundY τ * ϕ 0 +
        (∫ s in (0 : ℝ)..critDelay, critFundY (τ - s) * (-ϕ (s - critDelay))) +
        ∫ s in (0 : ℝ)..τ, critFundY (τ - s) * g s := by
  have hY_cont : ContinuousOn critFundY (Ici 0) := by
    change ContinuousOn (fun τ ↦ critFundY τ) (Ici 0)
    simp_rw [critFundY_def]
    exact (continuous_apply (0 : Fin 1)).comp_continuousOn
      ((continuous_apply (0 : Fin 1)).comp_continuousOn
        (continuousOn_fundamentalMatrix critA isInteractionDelay_critDelayMat critXStar))
  have hint_g : IntervalIntegrable (fun s ↦ critFundY (τ - s) * g s) volume 0 τ := by
    have hc : ContinuousOn (fun s ↦ critFundY (τ - s) * g s) (Icc 0 τ) :=
      (hY_cont.comp (Continuous.continuousOn (by fun_prop)) fun s hs ↦
        by simpa using sub_nonneg.mpr hs.2).mul (hg.mono Icc_subset_Ici_self)
    exact hc.intervalIntegrable_of_Icc (critDelay_pos.le.trans hτ)
  have hint_h0 : IntervalIntegrable (fun s ↦ critFundY (τ - s) *
      (if s - critDelay < 0 then -ϕ (s - critDelay) else 0)) volume 0 τ := by
    let K : ℝ → ℝ := fun s ↦ critFundY (τ - s) *
      (if s - critDelay < 0 then -ϕ (s - critDelay) else 0)
    have hint1 : IntervalIntegrable K volume 0 critDelay := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le critDelay_pos.le]
      let K' : ℝ → ℝ := fun s ↦ critFundY (τ - s) * (-ϕ (s - critDelay))
      have hcK' : ContinuousOn K' (Icc 0 critDelay) :=
        (hY_cont.comp (Continuous.continuousOn (by fun_prop)) fun s hs ↦
          by simpa using by linarith [hs.2, hτ]).mul
          (hϕ.comp (Continuous.continuousOn (by fun_prop)) fun s hs ↦
            ⟨by linarith [hs.1], by linarith [hs.2]⟩).neg
      have hInt : IntegrableOn K' (Ioc 0 critDelay) volume :=
        hcK'.integrableOn_Icc.mono_set Ioc_subset_Icc_self
      refine hInt.congr ?_
      have hne : ∀ᵐ s ∂volume, s ≠ critDelay := ae_iff.mpr (by simp)
      refine (ae_restrict_iff' measurableSet_Ioc).mpr ?_
      filter_upwards [hne] with s hs_ne hs_mem
      have hlt : s - critDelay < 0 := sub_neg.mpr (lt_of_le_of_ne hs_mem.2 hs_ne)
      dsimp [K, K']; rw [ite_eq_left_iff.mpr fun nh ↦ absurd hlt nh]
    have hint2 : IntervalIntegrable K volume critDelay τ := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hτ]
      refine integrableOn_zero.congr_fun ?_ measurableSet_Ioc
      intro s hs
      have hge : ¬ s - critDelay < 0 := not_lt.mpr (sub_nonneg.mpr hs.1.le)
      dsimp [K]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hge, mul_zero]
    exact hint1.trans hint2
  let cCLM : (Fin 1 → ℝ) →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun v ↦ v 0
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      1
      fun v ↦ by simpa [Real.norm_eq_abs] using norm_le_pi_norm v 0
  let repCLM : ℝ →L[ℝ] (Fin 1 → ℝ) :=
    LinearMap.mkContinuous
      { toFun := fun r _ ↦ r
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      1
      fun r ↦ by
        rw [one_mul, Real.norm_eq_abs]
        exact (pi_norm_le_iff_of_nonneg (abs_nonneg r)).mpr fun _ ↦ le_rfl
  have hcCLM : ∀ v : Fin 1 → ℝ, cCLM v = v 0 := fun _ ↦ rfl
  have hrepCLM : ∀ (r : ℝ) (i : Fin 1), repCLM r i = r := fun _ _ ↦ rfl
  have hint_vec : IntervalIntegrable (fun s : ℝ ↦
      matVec (fundamentalMatrix critA critDelayMat critXStar (τ - s))
        ((fun s _ ↦ g s) s + duhamelInitForcing critA critDelayMat critXStar
          (fun s _ ↦ ϕ s) s)) volume 0 τ := by
    have h0τ : 0 ≤ τ := critDelay_pos.le.trans hτ
    have heq_vec : (fun s : ℝ ↦ matVec (fundamentalMatrix critA critDelayMat critXStar (τ - s))
        ((fun s _ ↦ g s) s + duhamelInitForcing critA critDelayMat critXStar
          (fun s _ ↦ ϕ s) s)) = fun s ↦ repCLM (critFundY (τ - s) * g s +
            critFundY (τ - s) * (if s - critDelay < 0 then -ϕ (s - critDelay) else 0)) := by
      ext s i
      rw [Fin.eq_zero i, hrepCLM]
      simp only [matVec_apply, Fin.sum_univ_one, Fin.isValue, Pi.add_apply,
        duhamelInitForcing_apply, critXStar_apply, critA_apply, critDelayMat_apply,
        one_mul, neg_one_mul, critFundY_def]
      by_cases h : s - critDelay < 0
      · simp [h]; ring
      · simp [h]
    rw [heq_vec, intervalIntegrable_iff_integrableOn_Ioc_of_le h0τ]
    exact repCLM.integrable_comp
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le h0τ).mp (hint_g.add hint_h0))
  have hint_for := (cCLM.intervalIntegral_comp_comm hint_vec).symm
  rw [duhamelCurve_def,
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr (critDelay_pos.le.trans hτ)),
    Pi.add_apply, matVec_apply, Fin.sum_univ_one, ← critFundY_def]
  rw [show (∫ s in (0 : ℝ)..τ, matVec (fundamentalMatrix critA critDelayMat critXStar (τ - s))
      ((fun s _ ↦ g s) s + duhamelInitForcing critA critDelayMat critXStar
        (fun s _ ↦ ϕ s) s)) 0 =
      cCLM (∫ s in (0 : ℝ)..τ, matVec (fundamentalMatrix critA critDelayMat critXStar (τ - s))
        ((fun s _ ↦ g s) s + duhamelInitForcing critA critDelayMat critXStar
          (fun s _ ↦ ϕ s) s)) from rfl,
    hint_for]
  have heq_integrand : (fun s : ℝ ↦ cCLM (matVec (fundamentalMatrix critA critDelayMat critXStar
      (τ - s)) ((fun s _ ↦ g s) s + duhamelInitForcing critA critDelayMat critXStar
      (fun s _ ↦ ϕ s) s))) = fun s ↦ critFundY (τ - s) * g s + critFundY (τ - s) *
        (if s - critDelay < 0 then -ϕ (s - critDelay) else 0) := by
    ext s
    rw [hcCLM]
    simp only [matVec_apply, Fin.sum_univ_one, Fin.isValue, Pi.add_apply, duhamelInitForcing_apply,
      critXStar_apply, critA_apply, critDelayMat_apply, one_mul, neg_one_mul, critFundY_def]
    by_cases h : s - critDelay < 0
    · simp [h]; ring
    · simp [h]
  rw [heq_integrand, intervalIntegral.integral_add hint_g hint_h0]
  have hinit_split : ∫ s in (0 : ℝ)..τ, critFundY (τ - s) *
      (if s - critDelay < 0 then -ϕ (s - critDelay) else 0) =
      ∫ s in (0 : ℝ)..critDelay, critFundY (τ - s) * (-ϕ (s - critDelay)) := by
    have h1 := hint_h0.mono_set (by
      rw [uIcc_of_le critDelay_pos.le, uIcc_of_le (critDelay_pos.le.trans hτ)]
      exact Icc_subset_Icc_right hτ)
    have h2 := hint_h0.mono_set (by
      rw [uIcc_of_le hτ, uIcc_of_le (critDelay_pos.le.trans hτ)]
      exact Icc_subset_Icc_left critDelay_pos.le)
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
    have hz : ∫ s in critDelay..τ, critFundY (τ - s) *
        (if s - critDelay < 0 then -ϕ (s - critDelay) else 0) = 0 := by
      rw [intervalIntegral.integral_of_le hτ]
      refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
      simp [not_lt.mpr (sub_nonneg.mpr hs.1.le)]
    rw [hz, add_zero, intervalIntegral.integral_of_le critDelay_pos.le,
      intervalIntegral.integral_of_le critDelay_pos.le]
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    have hne : ∀ᵐ s ∂volume, s ≠ critDelay := ae_iff.mpr (by simp)
    filter_upwards [hne] with s hs_ne hs_mem
    simp [sub_neg.mpr (lt_of_le_of_ne hs_mem.2 hs_ne)]
  rw [hinit_split]
  ring

private lemma critOsc_duhamel_eq {h₀ : ℝ → ℝ} (hh₀_cont : ContinuousOn h₀ (Icc (-critDelay) 0))
    (hZ0 : critZ h₀ 0 = 0) (τ : ℝ) :
    2 * (critAlpha * Complex.exp (Complex.I * (τ : ℂ))).re * h₀ 0 +
      ∫ s in (0 : ℝ)..critDelay,
        2 * (critAlpha * Complex.exp (Complex.I * ((τ - s : ℝ) : ℂ))).re * (-h₀ (s - critDelay)) =
      0 := by
  have hint_c : IntervalIntegrable (fun s : ℝ ↦
      critAlpha * Complex.exp (Complex.I * ((τ - s : ℝ) : ℂ)) * ((-h₀ (s - critDelay) : ℝ) : ℂ))
      volume 0 critDelay :=
    ((continuousOn_const.mul (Continuous.continuousOn (by fun_prop))).mul
      (Complex.continuous_ofReal.comp_continuousOn
        ((hh₀_cont.comp (Continuous.continuousOn (by fun_prop)) fun s hs ↦
          ⟨by linarith [hs.1], by linarith [hs.2]⟩).neg))).intervalIntegrable_of_Icc
            critDelay_pos.le
  have hval : critAlpha * Complex.exp (Complex.I * (τ : ℂ)) * (h₀ 0 : ℂ) +
      ∫ s in (0 : ℝ)..critDelay,
        critAlpha * Complex.exp (Complex.I * ((τ - s : ℝ) : ℂ)) * ((-h₀ (s - critDelay) : ℝ) : ℂ) =
      critAlpha * Complex.exp (Complex.I * (τ : ℂ)) * critZ h₀ 0 := by
    have hshift : ∫ s in (0 : ℝ)..critDelay,
        critAlpha * Complex.exp (Complex.I * ((τ - s : ℝ) : ℂ)) *
          ((-h₀ (s - critDelay) : ℝ) : ℂ) =
        critAlpha * Complex.exp (Complex.I * (τ : ℂ)) *
          (Complex.I * ∫ r in (-critDelay)..(0 : ℝ),
            Complex.exp (-Complex.I * (r : ℂ)) * (h₀ r : ℂ)) := by
      have hcomp := intervalIntegral.integral_comp_sub_right (fun r : ℝ ↦
        Complex.exp (-Complex.I * (r : ℂ)) * (h₀ r : ℂ)) critDelay
        (a := (0 : ℝ)) (b := critDelay)
      simp only [zero_sub, sub_self] at hcomp
      rw [← hcomp, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      have hexp : Complex.exp (Complex.I * ((τ - s : ℝ) : ℂ)) =
          Complex.exp (Complex.I * (τ : ℂ)) *
            (-Complex.I * Complex.exp (-Complex.I * ((s - critDelay : ℝ) : ℂ))) := by
        have harg : Complex.I * ((τ - s : ℝ) : ℂ) =
            Complex.I * (τ : ℂ) + -Complex.I * (critDelay : ℂ) +
              -Complex.I * ((s - critDelay : ℝ) : ℂ) := by
          push_cast; ring
        rw [harg, Complex.exp_add, Complex.exp_add, exp_neg_I_mul_critDelay]
        ring
      rw [hexp]; push_cast; ring
    rw [hshift, critZ, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, zero_sub]
    ring
  rw [hZ0, mul_zero] at hval
  have hre0 := congrArg Complex.re hval
  have hcomm := Complex.reCLM.intervalIntegral_comp_comm hint_c
  simp only [Complex.reCLM_apply] at hcomm
  rw [Complex.zero_re, Complex.add_re, ← hcomm] at hre0
  have h2 := congrArg (fun x : ℝ ↦ 2 * x) hre0
  rw [mul_zero, mul_add, ← intervalIntegral.integral_const_mul (2 : ℝ)] at h2
  have hre2 : (2 : ℝ) * (critAlpha * Complex.exp (Complex.I * (τ : ℂ)) * (h₀ 0 : ℂ)).re =
      2 * (critAlpha * Complex.exp (Complex.I * (τ : ℂ))).re * h₀ 0 := by
    simp [Complex.mul_re]; ring
  have hint2 : ∫ s in (0 : ℝ)..critDelay,
      2 * (critAlpha * Complex.exp (Complex.I * ((τ - s : ℝ) : ℂ)) *
        ((-h₀ (s - critDelay) : ℝ) : ℂ)).re =
      ∫ s in (0 : ℝ)..critDelay,
        2 * (critAlpha * Complex.exp (Complex.I * ((τ - s : ℝ) : ℂ))).re *
          (-h₀ (s - critDelay)) := by
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp [Complex.mul_re]; ring
  linarith

private lemma critOsc_forcing_eq {g : ℝ → ℝ} {t₀ τ : ℝ} (hτ : 0 ≤ τ)
    (hg : ContinuousOn g (Icc t₀ (t₀ + τ))) :
    ∫ s in (0 : ℝ)..τ,
        2 * (critAlpha * Complex.exp (Complex.I * ((τ - s : ℝ) : ℂ))).re * g (t₀ + s) =
      2 * (critAlpha * Complex.exp (Complex.I * ((t₀ + τ : ℝ) : ℂ)) *
        ∫ s in (0 : ℝ)..τ,
          Complex.exp (-Complex.I * ((t₀ + s : ℝ) : ℂ)) * (g (t₀ + s) : ℂ)).re := by
  have hint : IntervalIntegrable (fun s : ℝ ↦
      critAlpha * Complex.exp (Complex.I * ((t₀ + τ : ℝ) : ℂ)) *
        (Complex.exp (-Complex.I * ((t₀ + s : ℝ) : ℂ)) * (g (t₀ + s) : ℂ))) volume 0 τ :=
    ((continuousOn_const.mul (Continuous.continuousOn (by fun_prop))).mul
      ((Continuous.continuousOn (by fun_prop)).mul
        (Complex.continuous_ofReal.comp_continuousOn
          (hg.comp (Continuous.continuousOn (by fun_prop)) fun s hs ↦
            ⟨by linarith [hs.1], by linarith [hs.2]⟩)))).intervalIntegrable_of_Icc hτ
  have hcomm := Complex.reCLM.intervalIntegral_comp_comm hint
  simp only [Complex.reCLM_apply] at hcomm
  rw [← intervalIntegral.integral_const_mul
    (critAlpha * Complex.exp (Complex.I * ((t₀ + τ : ℝ) : ℂ))),
    ← hcomm, ← intervalIntegral.integral_const_mul (2 : ℝ)]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  have hexp : critAlpha * Complex.exp (Complex.I * ((t₀ + τ : ℝ) : ℂ)) *
      (Complex.exp (-Complex.I * ((t₀ + s : ℝ) : ℂ)) * (g (t₀ + s) : ℂ)) =
      critAlpha * Complex.exp (Complex.I * ((τ - s : ℝ) : ℂ)) * (g (t₀ + s) : ℂ) := by
    calc critAlpha * Complex.exp (Complex.I * ((t₀ + τ : ℝ) : ℂ)) *
          (Complex.exp (-Complex.I * ((t₀ + s : ℝ) : ℂ)) * (g (t₀ + s) : ℂ))
        = critAlpha * (Complex.exp (Complex.I * ((t₀ + τ : ℝ) : ℂ)) *
            Complex.exp (-Complex.I * ((t₀ + s : ℝ) : ℂ))) * (g (t₀ + s) : ℂ) := by ring
      _ = critAlpha * Complex.exp (Complex.I * ((τ - s : ℝ) : ℂ)) * (g (t₀ + s) : ℂ) := by
          rw [← Complex.exp_add]; congr 3; push_cast; ring
  rw [hexp]
  simp [Complex.mul_re]
  ring

/-- **Duhamel projection identity for `critW`**: for any solution of
$\dot{v}(t) = -v(t - \pi/2) + g(t)$ on $[t_0, t_0 + T]$, at any $t_0 \in \mathbb{R}$ and
$\tau \in [\pi/2, T]$, letting $h_0(s) = v(t_0 + s) - \mathrm{critMode}(\alpha z[v](t_0), t_0 + s)$
for $s \in [-\pi/2, 0]$, the non-eigenmode remainder is given strictly by the decaying kernel
`critTildeY`:
$$w[v](t_0 + \tau) = \tilde{Y}(\tau) w[v](t_0) - \int_0^{\pi/2} \tilde{Y}(\tau - s) h_0(s -
\pi/2)\,ds + \int_0^\tau \tilde{Y}(\tau - s) g(t_0 + s)\,ds.$$ -/
theorem critW_shift_eq {v g : ℝ → ℝ} {t₀ T τ : ℝ} (hτ : critDelay ≤ τ)
    (hτT : τ ≤ T) (hv_cont : ContinuousOn v (Icc (t₀ - critDelay) (t₀ + T)))
    (hg_cont : ContinuousOn g (Ici t₀))
    (hv_deriv : ∀ t ∈ Icc t₀ (t₀ + T),
      HasDerivWithinAt v (-v (t - critDelay) + g t) (Icc t₀ (t₀ + T)) t) :
    let h₀ : ℝ → ℝ := fun s ↦ v (t₀ + s) - critMode (critAlpha * critZ v t₀) (t₀ + s)
    critW v (t₀ + τ) =
      critTildeY τ * critW v t₀ +
        (∫ s in (0 : ℝ)..critDelay, critTildeY (τ - s) * (-h₀ (s - critDelay))) +
        ∫ s in (0 : ℝ)..τ, critTildeY (τ - s) * g (t₀ + s) := by
  intro h₀
  let c : ℂ := critAlpha * critZ v t₀
  let u₁ : ℝ → ℝ := critMode c
  let wv : ℝ → ℝ := fun s ↦ v (t₀ + s) - u₁ (t₀ + s)
  let gw : ℝ → ℝ := fun s ↦ g (t₀ + s)
  have hu₁_cont : ContinuousOn u₁ (Icc (t₀ - critDelay) (t₀ + T)) := by
    dsimp [u₁, critMode]
    exact continuousOn_const.mul
      (Complex.continuous_re.comp_continuousOn
        (continuousOn_const.mul (Continuous.continuousOn (by fun_prop))))
  have hwv_cont : ContinuousOn (fun t ↦ v t - u₁ t) (Icc (t₀ - critDelay) (t₀ + T)) :=
    hv_cont.sub hu₁_cont
  have hZ_diff : critZ (fun t ↦ v t - u₁ t) t₀ = 0 := by
    rw [critZ_sub (hv_cont.mono (Icc_subset_Icc_right (by linarith [critDelay_pos, hτ, hτT])))
      (hu₁_cont.mono (Icc_subset_Icc_right (by linarith [critDelay_pos, hτ, hτT])))]
    dsimp [u₁]
    rw [critZ_critMode, show critZ v t₀ - critAlpha⁻¹ * c = 0 by
      dsimp [c]; rw [← mul_assoc, inv_mul_cancel₀ critAlpha_ne_zero, one_mul, sub_self]]
  have hZ0 : critZ h₀ 0 = 0 := by
    have heq : critZ h₀ 0 =
        Complex.exp (Complex.I * (t₀ : ℂ)) * critZ (fun t ↦ v t - u₁ t) t₀ := by
      dsimp [critZ]
      rw [mul_zero, Complex.exp_zero, one_mul, zero_sub]
      dsimp only [h₀]
      have hcomp := intervalIntegral.integral_comp_add_right
        (fun t : ℝ ↦ Complex.exp (-Complex.I * (t : ℂ)) * ((v t - u₁ t : ℝ) : ℂ)) t₀
        (a := -critDelay) (b := 0)
      rw [zero_add, add_comm (-critDelay) t₀, ← sub_eq_add_neg] at hcomp
      have hexp : ∀ r : ℝ, Complex.exp (-Complex.I * (r : ℂ)) *
          ((v (t₀ + r) - u₁ (t₀ + r) : ℝ) : ℂ) =
          Complex.exp (Complex.I * (t₀ : ℂ)) *
            (Complex.exp (-Complex.I * ((r + t₀ : ℝ) : ℂ)) *
              ((v (r + t₀) - u₁ (r + t₀) : ℝ) : ℂ)) :=
        fun r ↦ by
          rw [add_comm r t₀, ← mul_assoc, ← Complex.exp_add]
          congr 2; push_cast; ring
      have hint : ∫ r in (-critDelay)..(0 : ℝ),
          Complex.exp (-Complex.I * (r : ℂ)) * ((v (t₀ + r) - u₁ (t₀ + r) : ℝ) : ℂ) =
          Complex.exp (Complex.I * (t₀ : ℂ)) *
            ∫ t in (t₀ - critDelay)..t₀,
              Complex.exp (-Complex.I * (t : ℂ)) * ((v t - u₁ t : ℝ) : ℂ) := by
        rw [← hcomp, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun r _ ↦ hexp r
      rw [hint]
      have hexp0 : ((v t₀ - u₁ t₀ : ℝ) : ℂ) = Complex.exp (Complex.I * (t₀ : ℂ)) *
          (Complex.exp (-Complex.I * (t₀ : ℂ)) * ((v t₀ - u₁ t₀ : ℝ) : ℂ)) := by
        rw [← mul_assoc, ← Complex.exp_add,
          show Complex.I * (t₀ : ℂ) + -Complex.I * (t₀ : ℂ) = 0 by ring, Complex.exp_zero,
          one_mul]
      calc ((v (t₀ + 0) - critMode c (t₀ + 0) : ℝ) : ℂ) +
            Complex.I * (Complex.exp (Complex.I * (t₀ : ℂ)) *
              ∫ t in (t₀ - critDelay)..t₀,
                Complex.exp (-Complex.I * (t : ℂ)) * ((v t - u₁ t : ℝ) : ℂ))
          = ((v t₀ - u₁ t₀ : ℝ) : ℂ) +
              Complex.I * (Complex.exp (Complex.I * (t₀ : ℂ)) *
                ∫ t in (t₀ - critDelay)..t₀,
                  Complex.exp (-Complex.I * (t : ℂ)) * ((v t - u₁ t : ℝ) : ℂ)) := by
              simp only [add_zero, u₁]
        _ = Complex.exp (Complex.I * (t₀ : ℂ)) *
              (Complex.exp (-Complex.I * (t₀ : ℂ)) * ((v t₀ - u₁ t₀ : ℝ) : ℂ) +
                Complex.I * ∫ t in (t₀ - critDelay)..t₀,
                  Complex.exp (-Complex.I * (t : ℂ)) * ((v t - u₁ t : ℝ) : ℂ)) := by
              conv_lhs => rw [hexp0]
              ring
    rw [heq, hZ_diff, mul_zero]
  have hh₀_cont : ContinuousOn h₀ (Icc (-critDelay) 0) :=
    (hwv_cont.comp (Continuous.continuousOn (by fun_prop)) fun s hs ↦
      ⟨by linarith [hs.1], by linarith [hs.2, critDelay_pos, hτ, hτT]⟩)
  have hgw_cont : ContinuousOn gw (Ici 0) :=
    hg_cont.comp (Continuous.continuousOn (by fun_prop)) fun s hs ↦
      le_add_of_nonneg_right (mem_Ici.mp hs)
  have hW_deriv : ∀ s ∈ Icc 0 T,
      HasDerivWithinAt (fun (r : ℝ) (_ : Fin 1) ↦ wv r)
        (delayedLVLinearPathOp critA critDelayMat critXStar
          (ODE.historySegment (fun (r : ℝ) (_ : Fin 1) ↦ wv r) s) + (fun _ ↦ gw s))
        (Icc 0 T) s := by
    intro s hs
    rw [hasDerivWithinAt_pi]; intro _
    have htr : HasDerivAt (fun r : ℝ ↦ t₀ + r) 1 s := by
      simpa using (hasDerivAt_id s).const_add t₀
    have hvd := (hv_deriv (t₀ + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩).comp s
      (htr.hasDerivWithinAt (s := Icc 0 T)) fun _ hr ↦ ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have hud := (hasDerivAt_critMode c (t₀ + s)).comp s htr
    have hdiff := hvd.sub hud.hasDerivWithinAt
    simp only [one_mul, delayedLVLinearPathOp_apply, ODE.historySegment_apply, critXStar_apply,
      critA_apply, critDelayMat_apply, Fin.sum_univ_one, Pi.add_apply]
    refine hdiff.congr_deriv ?_
    dsimp [wv, gw]
    rw [show t₀ + s - critDelay = t₀ + (s + -critDelay) by ring]
    ring
  have hduh := duhamel_representation_of_hasDerivWithinAt critA isInteractionDelay_critDelayMat
    critXStar (continuousOn_pi.mpr fun _ ↦ by simpa [maxDelay_critDelayMat] using hh₀_cont)
    (continuousOn_pi.mpr fun _ ↦ hgw_cont) ((critDelay_pos.le.trans hτ).trans hτT)
    (fun s _ ↦ by ext _; simp [wv, u₁, c])
    (continuousOn_pi.mpr fun _ ↦ by
      rw [maxDelay_critDelayMat]
      exact hwv_cont.comp (Continuous.continuousOn (by fun_prop)) fun s hs ↦
        ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    hW_deriv
  have hτ_mem : τ ∈ Icc (-maxDelay critDelayMat) T :=
    ⟨by rw [maxDelay_critDelayMat]; linarith [critDelay_pos, hτ], hτT⟩
  have hwv_eq := congrFun (hduh hτ_mem) 0
  dsimp only at hwv_eq
  rw [duhamelCurve_crit_apply hτ hh₀_cont hgw_cont] at hwv_eq
  have h0τ : 0 ≤ τ := critDelay_pos.le.trans hτ
  have hZ_step := critZ_sub_eq_integral (le_add_of_nonneg_right h0τ)
    (hv_cont.mono (Icc_subset_Icc_right (by linarith [hτT])))
    (hg_cont.mono Icc_subset_Ici_self)
    (fun t ht ↦ (hv_deriv t ⟨ht.1, ht.2.trans (by linarith [hτT])⟩).mono
      (Icc_subset_Icc_right (by linarith [hτT])))
  have hZ_int_shift : ∫ t in t₀..(t₀ + τ), Complex.exp (-Complex.I * (t : ℂ)) * (g t : ℂ) =
      ∫ s in (0 : ℝ)..τ, Complex.exp (-Complex.I * ((t₀ + s : ℝ) : ℂ)) * (g (t₀ + s) : ℂ) := by
    have hcomp := intervalIntegral.integral_comp_add_right
      (fun t : ℝ ↦ Complex.exp (-Complex.I * (t : ℂ)) * (g t : ℂ)) t₀ (a := 0) (b := τ)
    simpa [add_comm t₀] using hcomp.symm
  have hW_split : critW v (t₀ + τ) = wv τ -
      2 * (critAlpha * Complex.exp (Complex.I * ((t₀ + τ : ℝ) : ℂ)) *
        (critZ v (t₀ + τ) - critZ v t₀)).re := by
    dsimp [critW, wv, u₁, critMode, c]
    rw [mul_sub, Complex.sub_re,
      show critAlpha * critZ v t₀ * Complex.exp (Complex.I * ((t₀ + τ : ℝ) : ℂ)) =
        critAlpha * Complex.exp (Complex.I * ((t₀ + τ : ℝ) : ℂ)) * critZ v t₀ by ring]
    ring
  rw [hW_split, hwv_eq, hZ_step, hZ_int_shift,
    ← critOsc_forcing_eq h0τ (hg_cont.mono Icc_subset_Ici_self)]
  have hsub_osc := critOsc_duhamel_eq hh₀_cont hZ0 τ
  have htilde_fn : ∀ r : ℝ, critFundY r =
      critTildeY r + 2 * (critAlpha * Complex.exp (Complex.I * (r : ℂ))).re := fun r ↦ by
    rw [critTildeY_def]; ring
  have hY_cont : ContinuousOn critFundY (Ici 0) := by
    change ContinuousOn (fun τ ↦ critFundY τ) (Ici 0)
    simp_rw [critFundY_def]
    exact (continuous_apply (0 : Fin 1)).comp_continuousOn
      ((continuous_apply (0 : Fin 1)).comp_continuousOn
        (continuousOn_fundamentalMatrix critA isInteractionDelay_critDelayMat critXStar))
  have hint_tilde_h0 : IntervalIntegrable (fun s : ℝ ↦
      critTildeY (τ - s) * (-h₀ (s - critDelay))) volume 0 critDelay := by
    have hc : ContinuousOn (fun s : ℝ ↦ critTildeY (τ - s) * (-h₀ (s - critDelay)))
        (Icc 0 critDelay) := by
      refine ContinuousOn.mul ?_ ?_
      · have hY : ContinuousOn (fun s : ℝ ↦ critFundY (τ - s)) (Icc 0 critDelay) :=
          hY_cont.comp (Continuous.continuousOn (by fun_prop)) fun s hs ↦ by
            simpa using by linarith [hs.2, hτ]
        have heq : (fun s : ℝ ↦ critTildeY (τ - s)) = fun s ↦ critFundY (τ - s) -
            2 * (critAlpha * Complex.exp (Complex.I * ((τ - s : ℝ) : ℂ))).re := by
          ext s; rw [critTildeY_def]
        rw [heq]
        exact hY.sub (Continuous.continuousOn (by fun_prop))
      · exact (hh₀_cont.comp (Continuous.continuousOn (by fun_prop)) fun s hs ↦
          ⟨by linarith [hs.1], by linarith [hs.2]⟩).neg
    exact hc.intervalIntegrable_of_Icc critDelay_pos.le
  have hint_osc_h0 : IntervalIntegrable (fun s : ℝ ↦
      2 * (critAlpha * Complex.exp (Complex.I * ((τ - s : ℝ) : ℂ))).re * (-h₀ (s - critDelay)))
      volume 0 critDelay := by
    have hc : ContinuousOn (fun s : ℝ ↦
        2 * (critAlpha * Complex.exp (Complex.I * ((τ - s : ℝ) : ℂ))).re * (-h₀ (s - critDelay)))
        (Icc 0 critDelay) :=
      (Continuous.continuousOn (by fun_prop)).mul
        ((hh₀_cont.comp (Continuous.continuousOn (by fun_prop)) fun s hs ↦
          ⟨by linarith [hs.1], by linarith [hs.2]⟩).neg)
    exact hc.intervalIntegrable_of_Icc critDelay_pos.le
  have hint_tilde_g : IntervalIntegrable (fun s : ℝ ↦ critTildeY (τ - s) * g (t₀ + s))
      volume 0 τ := by
    have hc : ContinuousOn (fun s : ℝ ↦ critTildeY (τ - s) * g (t₀ + s)) (Icc 0 τ) := by
      refine ContinuousOn.mul ?_ ?_
      · have hY : ContinuousOn (fun s : ℝ ↦ critFundY (τ - s)) (Icc 0 τ) :=
          hY_cont.comp (Continuous.continuousOn (by fun_prop)) fun s hs ↦ by
            simpa using sub_nonneg.mpr hs.2
        have heq : (fun s : ℝ ↦ critTildeY (τ - s)) = fun s ↦ critFundY (τ - s) -
            2 * (critAlpha * Complex.exp (Complex.I * ((τ - s : ℝ) : ℂ))).re := by
          ext s; rw [critTildeY_def]
        rw [heq]
        exact hY.sub (Continuous.continuousOn (by fun_prop))
      · exact hg_cont.comp (Continuous.continuousOn (by fun_prop)) fun s hs ↦
          le_add_of_nonneg_right hs.1
    exact hc.intervalIntegrable_of_Icc h0τ
  have hint_osc_g : IntervalIntegrable (fun s : ℝ ↦
      2 * (critAlpha * Complex.exp (Complex.I * ((τ - s : ℝ) : ℂ))).re * g (t₀ + s))
      volume 0 τ := by
    have hc : ContinuousOn (fun s : ℝ ↦
        2 * (critAlpha * Complex.exp (Complex.I * ((τ - s : ℝ) : ℂ))).re * g (t₀ + s))
        (Icc 0 τ) :=
      (Continuous.continuousOn (by fun_prop)).mul
        (hg_cont.comp (Continuous.continuousOn (by fun_prop)) fun s hs ↦
          le_add_of_nonneg_right hs.1)
    exact hc.intervalIntegrable_of_Icc h0τ
  have h1 : ∫ s in (0 : ℝ)..critDelay, critFundY (τ - s) * (-h₀ (s - critDelay)) =
      (∫ s in (0 : ℝ)..critDelay, critTildeY (τ - s) * (-h₀ (s - critDelay))) +
        ∫ s in (0 : ℝ)..critDelay,
          2 * (critAlpha * Complex.exp (Complex.I * ((τ - s : ℝ) : ℂ))).re *
            (-h₀ (s - critDelay)) := by
    rw [← intervalIntegral.integral_add hint_tilde_h0 hint_osc_h0]
    refine intervalIntegral.integral_congr fun s _ ↦ by rw [htilde_fn (τ - s)]; ring
  have h2 : ∫ s in (0 : ℝ)..τ, critFundY (τ - s) * g (t₀ + s) =
      (∫ s in (0 : ℝ)..τ, critTildeY (τ - s) * g (t₀ + s)) +
        ∫ s in (0 : ℝ)..τ,
          2 * (critAlpha * Complex.exp (Complex.I * ((τ - s : ℝ) : ℂ))).re * g (t₀ + s) := by
    rw [← intervalIntegral.integral_add hint_tilde_g hint_osc_g]
    refine intervalIntegral.integral_congr fun s _ ↦ by rw [htilde_fn (τ - s)]; ring
  have hw0 : h₀ 0 = critW v t₀ := by
    dsimp [h₀, critW, critMode]; rw [add_zero, mul_right_comm]
  rw [htilde_fn τ, h1, h2, ← hw0]
  linarith

end ProjectionDecomposition

end Papers.arxiv_2606_20685
