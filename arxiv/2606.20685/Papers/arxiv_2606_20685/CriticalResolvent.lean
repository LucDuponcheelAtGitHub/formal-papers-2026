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

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Critical-Delay Contour-Shift Decay of `critTildeY`

Uses Fourier inversion on a vertical line $\mathrm{Re}\,s = \sigma_0 > \sigma_{\mathrm{pic}}$
combined with a Cauchy contour shift across the holomorphic extension `critGExt` to $\mathrm{Re}\,s
= -1/4$ to prove exponential decay $|\tilde{Y}(\tau)| \le K e^{-\tau/4}$ for the pole-subtracted
critical scalar fundamental kernel `critTildeY`.

## Main declarations

* `Papers.arxiv_2606_20685.exists_abs_critTildeY_le_exp`.

## Source correspondence

* Supports the formal disproof analysis of `\label{thm:common-delay-spectral}`
  (`4_delayed.tex:1673-1704`).

## Formalization notes

* See `Papers/arxiv_2606_20685/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2606_20685

open Complex Filter MeasureTheory Metric Set Topology
open scoped FourierTransform Matrix RealInnerProductSpace

section ContourDecay

private lemma critFundY_zero : critFundY 0 = 1 := by
  rw [critFundY_def, fundamentalMatrix_zero, idKernel_apply]
  simp

private lemma critTildeY_zero : critTildeY 0 = critBeta := by
  rw [critTildeY_def, critFundY_zero, critBeta_def]
  simp

private lemma continuous_critWCurve (σ₀ : ℝ) :
    Continuous (fun τ : ℝ ↦ if τ < 0 then (0 : ℂ)
      else Complex.exp (-((σ₀ : ℂ) * (τ : ℂ))) *
        ((critTildeY τ : ℂ) -
          (critBeta : ℂ) * Complex.exp (((-5 / 4 : ℝ) : ℂ) * (τ : ℂ)))) := by
  let f : ℝ → ℂ := fun τ ↦ if τ < 0 then (0 : ℂ)
    else Complex.exp (-((σ₀ : ℂ) * (τ : ℂ))) *
      ((critTildeY τ : ℂ) - (critBeta : ℂ) * Complex.exp (((-5 / 4 : ℝ) : ℂ) * (τ : ℂ)))
  have hc_pos : ContinuousOn f (Ici 0) := by
    have hY_cont : ContinuousOn (fun τ : ℝ ↦ (critFundY τ : ℂ)) (Ici 0) := by
      simp_rw [critFundY_def]
      exact Complex.continuous_ofReal.comp_continuousOn
        ((continuous_apply (0 : Fin 1)).comp_continuousOn
          ((continuous_apply (0 : Fin 1)).comp_continuousOn
            (continuousOn_fundamentalMatrix critA isInteractionDelay_critDelayMat critXStar)))
    have htilde_cont : ContinuousOn (fun τ : ℝ ↦ (critTildeY τ : ℂ)) (Ici 0) := by
      have heq : (fun τ : ℝ ↦ (critTildeY τ : ℂ)) =
          fun τ ↦ (critFundY τ : ℂ) -
            ((2 : ℂ) * ((critAlpha * Complex.exp (Complex.I * (τ : ℂ))).re : ℂ)) := by
        ext τ; rw [critTildeY_def]; push_cast; rfl
      rw [heq]
      exact hY_cont.sub (Continuous.continuousOn (by fun_prop))
    have h_expr : ContinuousOn (fun τ : ℝ ↦ Complex.exp (-((σ₀ : ℂ) * (τ : ℂ))) *
        ((critTildeY τ : ℂ) -
          (critBeta : ℂ) * Complex.exp (((-5 / 4 : ℝ) : ℂ) * (τ : ℂ)))) (Ici 0) :=
      (Continuous.continuousOn (by fun_prop)).mul
        (htilde_cont.sub (continuousOn_const.mul (Continuous.continuousOn (by fun_prop))))
    exact h_expr.congr fun τ hτ ↦ by simp [f, not_lt.mpr (mem_Ici.mp hτ)]
  have hc_neg : ContinuousOn f (Iic 0) := by
    refine (continuousOn_const (c := (0 : ℂ))).congr fun τ hτ ↦ ?_
    rcases (mem_Iic.mp hτ).lt_or_eq with hlt | rfl
    · simp [f, hlt]
    · simp [f, critTildeY_zero]
  rw [← continuousOn_univ, ← Iic_union_Ici (a := (0 : ℝ))]
  exact hc_neg.union_of_isClosed hc_pos isClosed_Iic isClosed_Ici

private lemma integrable_critWCurve {σ₀ : ℝ} (hσ₀ : picardRate critA critXStar < σ₀) :
    Integrable (fun τ : ℝ ↦ if τ < 0 then (0 : ℂ)
      else Complex.exp (-((σ₀ : ℂ) * (τ : ℂ))) *
        ((critTildeY τ : ℂ) -
          (critBeta : ℂ) * Complex.exp (((-5 / 4 : ℝ) : ℂ) * (τ : ℂ)))) := by
  let f : ℝ → ℂ := fun τ ↦ if τ < 0 then (0 : ℂ)
    else Complex.exp (-((σ₀ : ℂ) * (τ : ℂ))) *
      ((critTildeY τ : ℂ) - (critBeta : ℂ) * Complex.exp (((-5 / 4 : ℝ) : ℂ) * (τ : ℂ)))
  have hsupp : Function.support f ⊆ Ioi (0 : ℝ) := by
    intro τ hτ
    by_contra hle
    rw [mem_Ioi, not_lt] at hle
    rcases hle.lt_or_eq with hlt | rfl
    · exact hτ (by simp [f, hlt])
    · exact hτ (by simp [f, critTildeY_zero])
  rw [← integrableOn_iff_integrable_of_support_subset hsupp]
  have hσ₀_pos : 0 < σ₀ := (picardRate_pos critA critXStar).trans hσ₀
  have hdom : IntegrableOn (fun τ : ℝ ↦
      2 * Real.exp ((picardRate critA critXStar - σ₀) * τ) +
        (2 * ‖critAlpha‖ + |critBeta|) * Real.exp ((-σ₀) * τ)) (Ioi (0 : ℝ)) volume :=
    ((integrableOn_exp_mul_Ioi (sub_neg.mpr hσ₀) 0).const_mul 2).add
      ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hσ₀_pos) 0).const_mul _)
  refine hdom.mono' (continuous_critWCurve σ₀).aestronglyMeasurable.restrict ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
  dsimp [f]
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hτ.le), norm_mul]
  have hexp_sig : ‖Complex.exp (-((σ₀ : ℂ) * (τ : ℂ)))‖ = Real.exp (-σ₀ * τ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), neg_mul]
  have hY : |critFundY τ| ≤ 2 * Real.exp (picardRate critA critXStar * τ) := by
    rw [critFundY_def]
    exact ((norm_le_pi_norm (fundamentalMatrix critA critDelayMat critXStar τ 0) 0).trans
      (norm_le_pi_norm (fundamentalMatrix critA critDelayMat critXStar τ) 0)).trans
      (norm_fundamentalMatrix_le critA isInteractionDelay_critDelayMat critXStar hτ.le)
  have hOsc : |2 * (critAlpha * Complex.exp (Complex.I * (τ : ℂ))).re| ≤ 2 * ‖critAlpha‖ := by
    rw [abs_mul, abs_of_nonneg zero_le_two]
    refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    calc |(critAlpha * Complex.exp (Complex.I * (τ : ℂ))).re|
        ≤ ‖critAlpha * Complex.exp (Complex.I * (τ : ℂ))‖ := Complex.abs_re_le_norm _
      _ = ‖critAlpha‖ := by rw [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one]
  have hB : ‖(critBeta : ℂ) * Complex.exp (((-5 / 4 : ℝ) : ℂ) * (τ : ℂ))‖ ≤ |critBeta| := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_mul, ← Complex.ofReal_exp,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (abs_nonneg _)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hτ.le))
  have hdiff :
      ‖(critTildeY τ : ℂ) - (critBeta : ℂ) * Complex.exp (((-5 / 4 : ℝ) : ℂ) * (τ : ℂ))‖ ≤
        2 * Real.exp (picardRate critA critXStar * τ) + (2 * ‖critAlpha‖ + |critBeta|) := by
    calc ‖(critTildeY τ : ℂ) - _‖
        ≤ ‖(critTildeY τ : ℂ)‖ + ‖(critBeta : ℂ) * _‖ := norm_sub_le _ _
      _ = |critFundY τ - 2 * (critAlpha * Complex.exp (Complex.I * (τ : ℂ))).re| + _ := by
          rw [Complex.norm_real, Real.norm_eq_abs, critTildeY_def]
      _ ≤ (|critFundY τ| + |2 * (critAlpha * Complex.exp (Complex.I * (τ : ℂ))).re|) +
            |critBeta| := add_le_add (abs_sub _ _) hB
      _ ≤ 2 * Real.exp (picardRate critA critXStar * τ) + (2 * ‖critAlpha‖ + |critBeta|) := by
          linarith
  rw [hexp_sig]
  calc Real.exp (-σ₀ * τ) * ‖(critTildeY τ : ℂ) - _‖
      ≤ Real.exp (-σ₀ * τ) *
          (2 * Real.exp (picardRate critA critXStar * τ) + (2 * ‖critAlpha‖ + |critBeta|)) :=
        mul_le_mul_of_nonneg_left hdiff (Real.exp_pos _).le
    _ = 2 * Real.exp ((picardRate critA critXStar - σ₀) * τ) +
          (2 * ‖critAlpha‖ + |critBeta|) * Real.exp ((-σ₀) * τ) := by
        rw [mul_add, ← mul_assoc, mul_comm (Real.exp (-σ₀ * τ)) 2, mul_assoc, ← Real.exp_add]
        ring_nf

private lemma fourier_critWCurve {σ₀ : ℝ} (hσ₀ : picardRate critA critXStar < σ₀) (y : ℝ) :
    𝓕 (fun τ : ℝ ↦ if τ < 0 then (0 : ℂ)
      else Complex.exp (-((σ₀ : ℂ) * (τ : ℂ))) *
        ((critTildeY τ : ℂ) -
          (critBeta : ℂ) * Complex.exp (((-5 / 4 : ℝ) : ℂ) * (τ : ℂ)))) y =
      critGExt ((σ₀ : ℂ) + ((2 * Real.pi * y : ℝ) : ℂ) * I) -
        (critBeta : ℂ) / ((σ₀ : ℂ) + ((2 * Real.pi * y : ℝ) : ℂ) * I - ((-5 / 4 : ℝ) : ℂ)) := by
  let s : ℂ := (σ₀ : ℂ) + ((2 * Real.pi * y : ℝ) : ℂ) * I
  have hs_re : s.re = σ₀ := by simp [s]
  have hs_pic : picardRate critA critXStar < s.re := hs_re ▸ hσ₀
  have hs_pos : 0 < s.re := (picardRate_pos critA critXStar).trans hs_pic
  have hs_c₀ : (-(s - ((-5 / 4 : ℝ) : ℂ))).re < 0 := by
    simp only [Complex.neg_re, Complex.sub_re, hs_re, Complex.ofReal_re]
    linarith
  have hs_p1 : (-(s - Complex.I)).re < 0 := by simpa [Complex.neg_re, Complex.sub_re] using hs_pos
  have hs_m1 : (-(s + Complex.I)).re < 0 := by simpa [Complex.neg_re, Complex.add_re] using hs_pos
  let f : ℝ → ℂ := fun τ ↦ if τ < 0 then (0 : ℂ)
    else Complex.exp (-((σ₀ : ℂ) * (τ : ℂ))) *
      ((critTildeY τ : ℂ) - (critBeta : ℂ) * Complex.exp (((-5 / 4 : ℝ) : ℂ) * (τ : ℂ)))
  rw [Real.fourier_eq']
  have hzero : ∀ τ : ℝ, τ ∉ Ioi (0 : ℝ) →
      Complex.exp (((-2 * Real.pi * ⟪τ, y⟫ : ℝ) : ℂ) * I) • f τ = 0 := fun τ hτ ↦ by
    rw [mem_Ioi, not_lt] at hτ
    rcases hτ.lt_or_eq with hlt | rfl
    · simp [f, hlt]
    · simp [f, critTildeY_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  have htwo_re : ∀ z : ℂ, (2 : ℂ) * (z.re : ℂ) = z + starRingEnd ℂ z := fun z ↦ by
    apply Complex.ext <;> simp [two_mul]
  let f1 : ℝ → ℂ := fun τ ↦ Complex.exp (-s * (τ : ℂ)) * (critFundY τ : ℂ)
  let f2 : ℝ → ℂ := fun τ ↦ critAlpha * Complex.exp (-(s - Complex.I) * (τ : ℂ))
  let f3 : ℝ → ℂ := fun τ ↦ starRingEnd ℂ critAlpha * Complex.exp (-(s + Complex.I) * (τ : ℂ))
  let f4 : ℝ → ℂ := fun τ ↦
    (critBeta : ℂ) * Complex.exp (-(s - ((-5 / 4 : ℝ) : ℂ)) * (τ : ℂ))
  have hset : ∫ τ in Ioi (0 : ℝ),
        Complex.exp (((-2 * Real.pi * ⟪τ, y⟫ : ℝ) : ℂ) * I) • f τ =
      ∫ τ in Ioi (0 : ℝ), (f1 τ - f2 τ - f3 τ - f4 τ) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun τ hτ ↦ ?_
    have hnn : ¬ τ < 0 := not_lt.mpr (mem_Ioi.mp hτ).le
    rw [Real.inner_apply]
    dsimp [f]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnn]
    have htilde_c : (critTildeY τ : ℂ) = (critFundY τ : ℂ) -
        (critAlpha * Complex.exp (Complex.I * (τ : ℂ)) +
          starRingEnd ℂ critAlpha * Complex.exp (-Complex.I * (τ : ℂ))) := by
      rw [critTildeY_def]
      push_cast
      rw [htwo_re, map_mul, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
        neg_mul]
    rw [htilde_c]
    have hpow : Complex.exp (((-2 * Real.pi * (τ * y) : ℝ) : ℂ) * I) *
        Complex.exp (-((σ₀ : ℂ) * (τ : ℂ))) = Complex.exp (-s * (τ : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; dsimp [s]; push_cast; ring
    have h2 : Complex.exp (-s * (τ : ℂ)) * (critAlpha * Complex.exp (Complex.I * (τ : ℂ))) =
        critAlpha * Complex.exp (-(s - Complex.I) * (τ : ℂ)) := by
      rw [mul_left_comm, ← Complex.exp_add]; congr 2; ring
    have h3 : Complex.exp (-s * (τ : ℂ)) *
          (starRingEnd ℂ critAlpha * Complex.exp (-Complex.I * (τ : ℂ))) =
        starRingEnd ℂ critAlpha * Complex.exp (-(s + Complex.I) * (τ : ℂ)) := by
      rw [mul_left_comm, ← Complex.exp_add]; congr 2; ring
    have h4 : Complex.exp (-s * (τ : ℂ)) *
          ((critBeta : ℂ) * Complex.exp (((-5 / 4 : ℝ) : ℂ) * (τ : ℂ))) =
        (critBeta : ℂ) * Complex.exp (-(s - ((-5 / 4 : ℝ) : ℂ)) * (τ : ℂ)) := by
      rw [mul_left_comm, ← Complex.exp_add]; congr 2; ring
    calc Complex.exp (((-2 * Real.pi * (τ * y) : ℝ) : ℂ) * I) *
          (Complex.exp (-((σ₀ : ℂ) * (τ : ℂ))) *
            ((critFundY τ : ℂ) -
              (critAlpha * Complex.exp (Complex.I * (τ : ℂ)) +
                starRingEnd ℂ critAlpha * Complex.exp (-Complex.I * (τ : ℂ))) -
              (critBeta : ℂ) * Complex.exp (((-5 / 4 : ℝ) : ℂ) * (τ : ℂ))))
        = Complex.exp (-s * (τ : ℂ)) *
            ((critFundY τ : ℂ) -
              (critAlpha * Complex.exp (Complex.I * (τ : ℂ)) +
                starRingEnd ℂ critAlpha * Complex.exp (-Complex.I * (τ : ℂ))) -
              (critBeta : ℂ) * Complex.exp (((-5 / 4 : ℝ) : ℂ) * (τ : ℂ))) := by
          rw [← mul_assoc, hpow]
      _ = f1 τ - f2 τ - f3 τ - f4 τ := by
          dsimp [f1, f2, f3, f4]
          rw [mul_sub, mul_sub, mul_add, h2, h3, h4]; ring
  have hi1 : IntegrableOn f1 (Ioi 0) volume := by
    have hm_fun : (fun τ : ℝ ↦ (critFundY τ : ℂ)) = fun τ ↦
        (fundamentalMatrix critA critDelayMat critXStar τ 0 0 : ℂ) := by
      ext τ; rw [critFundY_def]
    have hm : AEStronglyMeasurable f1 (volume.restrict (Ioi 0)) := by
      have hc_entry : Continuous fun M : Fin 1 → Fin 1 → ℝ ↦ (M 0 0 : ℂ) := by fun_prop
      have hmY : Measurable fun τ : ℝ ↦ (critFundY τ : ℂ) := by
        rw [hm_fun]
        exact hc_entry.measurable.comp
          (measurable_fundamentalMatrix critA isInteractionDelay_critDelayMat critXStar)
      exact ((Continuous.measurable (by fun_prop)).mul hmY).aestronglyMeasurable
    refine ((integrableOn_exp_mul_Ioi (sub_neg.mpr hs_pic) 0).const_mul 2).mono' hm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
    have hY : |critFundY τ| ≤ 2 * Real.exp (picardRate critA critXStar * τ) := by
      rw [critFundY_def]
      exact ((norm_le_pi_norm (fundamentalMatrix critA critDelayMat critXStar τ 0) 0).trans
        (norm_le_pi_norm (fundamentalMatrix critA critDelayMat critXStar τ) 0)).trans
        (norm_fundamentalMatrix_le critA isInteractionDelay_critDelayMat critXStar hτ.le)
    rw [norm_mul, Complex.norm_exp, show (-s * (τ : ℂ)).re = -s.re * τ by
      simp [Complex.neg_re, Complex.mul_re], Complex.norm_real, Real.norm_eq_abs]
    calc Real.exp (-s.re * τ) * |critFundY τ|
        ≤ Real.exp (-s.re * τ) * (2 * Real.exp (picardRate critA critXStar * τ)) :=
          mul_le_mul_of_nonneg_left hY (Real.exp_pos _).le
      _ = 2 * Real.exp ((picardRate critA critXStar - s.re) * τ) := by
          rw [show (picardRate critA critXStar - s.re) * τ =
            -s.re * τ + picardRate critA critXStar * τ by ring, Real.exp_add]; ring
  have hi2 : IntegrableOn f2 (Ioi 0) volume :=
    (integrableOn_exp_mul_complex_Ioi hs_p1 0).const_mul _
  have hi3 : IntegrableOn f3 (Ioi 0) volume :=
    (integrableOn_exp_mul_complex_Ioi hs_m1 0).const_mul _
  have hi4 : IntegrableOn f4 (Ioi 0) volume :=
    (integrableOn_exp_mul_complex_Ioi hs_c₀ 0).const_mul _
  have hint_f1 : ∫ τ in Ioi (0 : ℝ), f1 τ = (critF s)⁻¹ := by
    have hlap := congrFun (congrFun (laplaceMat_eq_inv critA isInteractionDelay_critDelayMat
      critXStar hs_pic) 0) 0
    rw [laplaceMat_apply, laplaceEntry_def, resolventMatrix_def] at hlap
    have hdet : charDet critA critDelayMat critXStar s ≠ 0 := by
      rw [critF_eq_charDet]
      refine scalarCriticalChar_ne_zero_of_re_ge (by linarith) ?_ ?_
      · intro h0; rw [h0, Complex.I_re] at hs_pos; exact lt_irrefl 0 hs_pos
      · intro h0; rw [h0, Complex.neg_re, Complex.I_re, neg_zero] at hs_pos
        exact lt_irrefl 0 hs_pos
    have hmul := Matrix.mul_nonsing_inv (s • (1 : Matrix (Fin 1) (Fin 1) ℂ) -
      charMatrix critA critDelayMat critXStar s) (Ne.isUnit hdet)
    have h00 := congrFun (congrFun hmul 0) 0
    have hcm : charMatrix critA critDelayMat critXStar s 0 0 =
        -Complex.exp (-s * (critDelay : ℂ)) := by
      simp [charMatrix_apply, critXStar_apply, critA_apply, critDelayMat_apply]
    simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, hcm, mul_one, sub_neg_eq_add] at h00
    have hres : (s • (1 : Matrix (Fin 1) (Fin 1) ℂ) -
        charMatrix critA critDelayMat critXStar s)⁻¹ 0 0 = (critF s)⁻¹ :=
      eq_inv_of_mul_eq_one_right h00
    simpa [f1, critFundY_def] using hlap.trans hres
  have hf2 : ∫ τ in Ioi (0 : ℝ), f2 τ = critAlpha / (s - Complex.I) := by
    dsimp [f2]; rw [integral_const_mul, integral_exp_mul_complex_Ioi hs_p1 0]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, div_eq_mul_inv]
    rw [inv_neg]; ring
  have hf3 : ∫ τ in Ioi (0 : ℝ), f3 τ = starRingEnd ℂ critAlpha / (s + Complex.I) := by
    dsimp [f3]; rw [integral_const_mul, integral_exp_mul_complex_Ioi hs_m1 0]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, div_eq_mul_inv]
    rw [inv_neg]; ring
  have hf4 : ∫ τ in Ioi (0 : ℝ), f4 τ = (critBeta : ℂ) / (s - ((-5 / 4 : ℝ) : ℂ)) := by
    dsimp [f4]; rw [integral_const_mul, integral_exp_mul_complex_Ioi hs_c₀ 0]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, div_eq_mul_inv]
    rw [inv_neg]; ring
  have hi12 : IntegrableOn (fun τ ↦ f1 τ - f2 τ) (Ioi 0) volume := hi1.sub hi2
  have hi123 : IntegrableOn (fun τ ↦ f1 τ - f2 τ - f3 τ) (Ioi 0) volume := hi12.sub hi3
  have hint_sub : ∫ τ in Ioi (0 : ℝ), (f1 τ - f2 τ - f3 τ - f4 τ) =
      ((critF s)⁻¹ - critAlpha / (s - Complex.I)) -
        starRingEnd ℂ critAlpha / (s + Complex.I) - (critBeta : ℂ) / (s - ((-5 / 4 : ℝ) : ℂ)) :=
    calc ∫ τ in Ioi (0 : ℝ), (f1 τ - f2 τ - f3 τ - f4 τ)
        = (∫ τ in Ioi (0 : ℝ), (f1 τ - f2 τ - f3 τ)) - ∫ τ in Ioi (0 : ℝ), f4 τ :=
          integral_sub hi123 hi4
      _ = ((∫ τ in Ioi (0 : ℝ), (f1 τ - f2 τ)) - ∫ τ in Ioi (0 : ℝ), f3 τ) -
            ∫ τ in Ioi (0 : ℝ), f4 τ := by rw [integral_sub hi12 hi3]
      _ = (((∫ τ in Ioi (0 : ℝ), f1 τ) - ∫ τ in Ioi (0 : ℝ), f2 τ) -
            ∫ τ in Ioi (0 : ℝ), f3 τ) - ∫ τ in Ioi (0 : ℝ), f4 τ := by rw [integral_sub hi1 hi2]
      _ = ((critF s)⁻¹ - critAlpha / (s - Complex.I)) -
            starRingEnd ℂ critAlpha / (s + Complex.I) -
            (critBeta : ℂ) / (s - ((-5 / 4 : ℝ) : ℂ)) := by
          rw [hint_f1, hf2, hf3, hf4]
  have hs1 : s ≠ Complex.I := fun h0 ↦ by rw [h0, Complex.I_re] at hs_pos; exact lt_irrefl 0 hs_pos
  have hs2 : s ≠ -Complex.I := fun h0 ↦ by
    rw [h0, Complex.neg_re, Complex.I_re, neg_zero] at hs_pos; exact lt_irrefl 0 hs_pos
  have hF : critF s ≠ 0 := scalarCriticalChar_ne_zero_of_re_ge (by linarith) hs1 hs2
  rw [hset, hint_sub, critGExt_eq_of_ne hs1 hs2 hF]

private lemma crit_contour_shift {σ₀ : ℝ} (hσ₀ : -1 / 4 ≤ σ₀) {τ : ℝ} (hτ : 0 ≤ τ) :
    ∫ v : ℝ, Complex.exp ((τ : ℂ) * ((σ₀ : ℂ) + (v : ℂ) * I)) *
        (critGExt ((σ₀ : ℂ) + (v : ℂ) * I) -
          (critBeta : ℂ) / ((σ₀ : ℂ) + (v : ℂ) * I - ((-5 / 4 : ℝ) : ℂ))) =
      ∫ v : ℝ, Complex.exp ((τ : ℂ) * (((-1 / 4 : ℝ) : ℂ) + (v : ℂ) * I)) *
        (critGExt (((-1 / 4 : ℝ) : ℂ) + (v : ℂ) * I) -
          (critBeta : ℂ) / (((-1 / 4 : ℝ) : ℂ) + (v : ℂ) * I - ((-5 / 4 : ℝ) : ℂ))) := by
  let γ : ℝ := -1 / 4
  let c₀ : ℝ := -5 / 4
  let R : ℂ → ℂ := fun s ↦ critGExt s - (critBeta : ℂ) / (s - (c₀ : ℂ))
  let H : ℂ → ℂ := fun s ↦ Complex.exp ((τ : ℂ) * s) * R s
  obtain ⟨C_R, hCR_nn, hCR⟩ := exists_critGExt_sub_bound σ₀
  have hH_diff : DifferentiableOn ℂ H {s : ℂ | γ ≤ s.re} := by
    intro s hs
    have hsU : -1 / 3 < s.re := by dsimp [γ] at hs; linarith
    have hsc : s - (c₀ : ℂ) ≠ 0 := by
      intro h0
      have hre : (s - (c₀ : ℂ)).re = 0 := by rw [h0, Complex.zero_re]
      simp only [Complex.sub_re, Complex.ofReal_re, c₀] at hre
      dsimp [γ] at hs; linarith
    have h1 : DifferentiableAt ℂ (fun z : ℂ ↦ Complex.exp ((τ : ℂ) * z)) s :=
      ((differentiableAt_const _).mul differentiableAt_id).cexp
    have h2 : DifferentiableAt ℂ critGExt s := (critGExt_analytic s hsU).differentiableAt
    have h3 : DifferentiableAt ℂ (fun z : ℂ ↦ (critBeta : ℂ) / (z - (c₀ : ℂ))) s :=
      (differentiableAt_const _).div (differentiableAt_id.sub (differentiableAt_const _)) hsc
    exact (h1.mul (h2.sub h3)).differentiableWithinAt
  have hH_int : ∀ x : ℝ, γ ≤ x → x ≤ σ₀ → Integrable (fun v : ℝ ↦ H ((x : ℂ) + (v : ℂ) * I)) := by
    intro x hx_ge hx_le
    have hcont : Continuous fun v : ℝ ↦ H ((x : ℂ) + (v : ℂ) * I) :=
      hH_diff.continuousOn.comp_continuous (by fun_prop) fun v ↦ by simpa using hx_ge
    refine (integrable_inv_one_add_sq.const_mul (Real.exp (τ * x) * C_R)).mono'
      hcont.aestronglyMeasurable (ae_of_all _ fun v ↦ ?_)
    dsimp [H]
    rw [norm_mul, Complex.norm_exp, show ((τ : ℂ) * ((x : ℂ) + (v : ℂ) * I)).re = τ * x by
      simp [Complex.mul_re]]
    have him_v : ((x : ℂ) + (v : ℂ) * I).im = v := by simp
    have hR := hCR ((x : ℂ) + (v : ℂ) * I) (by simpa [γ] using hx_ge) (by simpa using hx_le)
    rw [him_v, div_eq_mul_inv] at hR
    exact (mul_le_mul_of_nonneg_left hR (Real.exp_pos _).le).trans_eq (by ring)
  have hrect : ∀ T : ℝ, 0 < T →
      (∫ x in γ..σ₀, H ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) -
        (∫ x in γ..σ₀, H ((x : ℂ) + (T : ℂ) * I)) +
        I • (∫ v in (-T)..T, H ((σ₀ : ℂ) + (v : ℂ) * I)) -
        I • (∫ v in (-T)..T, H ((γ : ℂ) + (v : ℂ) * I)) = 0 := fun T _ ↦ by
    let z : ℂ := (γ : ℂ) + ((-T : ℝ) : ℂ) * I
    let w : ℂ := (σ₀ : ℂ) + (T : ℂ) * I
    have hz_re : z.re = γ := by simp [z]
    have hz_im : z.im = -T := by simp [z]
    have hw_re : w.re = σ₀ := by simp [w]
    have hw_im : w.im = T := by simp [w]
    have hmem : uIcc z.re w.re ×ℂ uIcc z.im w.im ⊆ {s : ℂ | γ ≤ s.re} := fun s hs ↦ by
      have hre := hs.1
      rw [hz_re, hw_re, uIcc_of_le hσ₀] at hre
      exact hre.1
    simpa only [hz_re, hz_im, hw_re, hw_im] using
      Complex.integral_boundary_rect_eq_zero_of_differentiableOn H z w (hH_diff.mono hmem)
  have hhoriz : ∀ sgn : ℝ, |sgn| = 1 →
      Tendsto (fun T : ℝ ↦ ∫ x in γ..σ₀, H ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I)) atTop (𝓝 0) := by
    intro sgn hsgn
    rw [tendsto_zero_iff_norm_tendsto_zero]
    let M₀ : ℝ := (Real.exp (τ * σ₀) * C_R) * |σ₀ - γ|
    have hbound : ∀ T : ℝ,
        ‖∫ x in γ..σ₀, H ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I)‖ ≤ M₀ / (1 + T ^ 2) := fun T ↦ by
      have hconst : ∀ x ∈ uIoc γ σ₀, ‖H ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I)‖ ≤
          (Real.exp (τ * σ₀) * C_R) / (1 + T ^ 2) := fun x hx ↦ by
        rw [uIoc_of_le hσ₀] at hx
        dsimp [H]
        rw [norm_mul, Complex.norm_exp,
          show ((τ : ℂ) * ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I)).re = τ * x by
            simp [Complex.mul_re]]
        have hexp_le : Real.exp (τ * x) ≤ Real.exp (τ * σ₀) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx.2 hτ)
        have hR := hCR ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I)
          (by simpa [γ] using hx.1.le) (by simpa using hx.2)
        have him : ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I).im = sgn * T := by simp
        have him_sq : (sgn * T) ^ 2 = T ^ 2 := by
          rw [mul_pow, ← sq_abs sgn, hsgn, one_pow, one_mul]
        rw [him, him_sq] at hR
        calc Real.exp (τ * x) * ‖R ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I)‖
            ≤ Real.exp (τ * σ₀) * (C_R / (1 + T ^ 2)) :=
              mul_le_mul hexp_le hR (norm_nonneg _) (Real.exp_pos _).le
          _ = (Real.exp (τ * σ₀) * C_R) / (1 + T ^ 2) := by ring
      calc ‖∫ x in γ..σ₀, H ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I)‖
          ≤ ((Real.exp (τ * σ₀) * C_R) / (1 + T ^ 2)) * |σ₀ - γ| :=
            intervalIntegral.norm_integral_le_of_norm_le_const hconst
        _ = M₀ / (1 + T ^ 2) := by dsimp [M₀]; ring
    have hdiv : Tendsto (fun T : ℝ ↦ M₀ / (1 + T ^ 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_const_nhds.add_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0)))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiv
      (fun _ ↦ norm_nonneg _) hbound
  have h1 : Tendsto (fun T : ℝ ↦ ∫ x in γ..σ₀, H ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) atTop (𝓝 0) := by
    simpa only [neg_one_mul] using hhoriz (-1) (by simp)
  have h2 : Tendsto (fun T : ℝ ↦ ∫ x in γ..σ₀, H ((x : ℂ) + (T : ℂ) * I)) atTop (𝓝 0) := by
    simpa only [one_mul] using hhoriz 1 (by simp)
  have h3 : Tendsto (fun T : ℝ ↦ I • ∫ v in (-T)..T, H ((σ₀ : ℂ) + (v : ℂ) * I)) atTop
      (𝓝 (I • ∫ v : ℝ, H ((σ₀ : ℂ) + (v : ℂ) * I))) :=
    (tendsto_const_nhds (x := I)).smul (intervalIntegral_tendsto_integral
      (hH_int σ₀ hσ₀ le_rfl) tendsto_neg_atTop_atBot tendsto_id)
  have h4 : Tendsto (fun T : ℝ ↦ I • ∫ v in (-T)..T, H ((γ : ℂ) + (v : ℂ) * I)) atTop
      (𝓝 (I • ∫ v : ℝ, H ((γ : ℂ) + (v : ℂ) * I))) :=
    (tendsto_const_nhds (x := I)).smul (intervalIntegral_tendsto_integral
      (hH_int γ le_rfl hσ₀) tendsto_neg_atTop_atBot tendsto_id)
  have hlim_lhs : Tendsto (fun T : ℝ ↦
      (∫ x in γ..σ₀, H ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) -
        (∫ x in γ..σ₀, H ((x : ℂ) + (T : ℂ) * I)) +
        I • (∫ v in (-T)..T, H ((σ₀ : ℂ) + (v : ℂ) * I)) -
        I • (∫ v in (-T)..T, H ((γ : ℂ) + (v : ℂ) * I)))
      atTop (𝓝 (I • (∫ v : ℝ, H ((σ₀ : ℂ) + (v : ℂ) * I)) -
        I • (∫ v : ℝ, H ((γ : ℂ) + (v : ℂ) * I)))) := by
    simpa only [sub_self, zero_add] using ((h1.sub h2).add h3).sub h4
  have hlim_zero : Tendsto (fun T : ℝ ↦
      (∫ x in γ..σ₀, H ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) -
        (∫ x in γ..σ₀, H ((x : ℂ) + (T : ℂ) * I)) +
        I • (∫ v in (-T)..T, H ((σ₀ : ℂ) + (v : ℂ) * I)) -
        I • (∫ v in (-T)..T, H ((γ : ℂ) + (v : ℂ) * I))) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun T hT ↦ (hrect T (by linarith)).symm⟩)
  have hdiff0 := tendsto_nhds_unique hlim_lhs hlim_zero
  rw [sub_eq_zero, smul_eq_mul, smul_eq_mul] at hdiff0
  exact mul_left_cancel₀ Complex.I_ne_zero hdiff0

/-- **Exponential decay of the pole-subtracted remainder kernel**:
there exists $K \ge 0$ such that $|\tilde{Y}(\tau)| \le K e^{-\tau/4}$ for all $\tau \ge 0$. -/
theorem exists_abs_critTildeY_le_exp :
    ∃ K ≥ (0 : ℝ), ∀ τ ≥ (0 : ℝ), |critTildeY τ| ≤ K * Real.exp (-τ / 4) := by
  let σ₀ : ℝ := picardRate critA critXStar + 1
  have hσ₀_pic : picardRate critA critXStar < σ₀ := by dsimp [σ₀]; linarith
  have hσ₀_ge : -1 / 4 ≤ σ₀ := by linarith [picardRate_pos critA critXStar]
  obtain ⟨C_R, hCR_nn, hCR⟩ := exists_critGExt_sub_bound σ₀
  let I_sq : ℝ := ∫ v : ℝ, (1 + v ^ 2)⁻¹
  have hI_sq_nn : 0 ≤ I_sq := integral_nonneg fun _ ↦ by positivity
  let K : ℝ := (C_R * I_sq) / (2 * Real.pi) + |critBeta|
  refine ⟨K, by dsimp [K]; positivity, fun τ hτ ↦ ?_⟩
  let W : ℝ → ℂ := fun t ↦ if t < 0 then (0 : ℂ)
    else Complex.exp (-((σ₀ : ℂ) * (t : ℂ))) *
      ((critTildeY t : ℂ) - (critBeta : ℂ) * Complex.exp (((-5 / 4 : ℝ) : ℂ) * (t : ℂ)))
  have hW_cont : Continuous W := continuous_critWCurve σ₀
  have hW_int : Integrable W := integrable_critWCurve hσ₀_pic
  have hFW_eq : ∀ y : ℝ, 𝓕 W y =
      critGExt ((σ₀ : ℂ) + ((2 * Real.pi * y : ℝ) : ℂ) * I) -
        (critBeta : ℂ) / ((σ₀ : ℂ) + ((2 * Real.pi * y : ℝ) : ℂ) * I - ((-5 / 4 : ℝ) : ℂ)) :=
    fourier_critWCurve hσ₀_pic
  have hFW_int : Integrable (𝓕 W) := by
    have hcont_F : Continuous (𝓕 W) := by
      have hfn : 𝓕 W = fun y : ℝ ↦
          critGExt ((σ₀ : ℂ) + ((2 * Real.pi * y : ℝ) : ℂ) * I) -
            (critBeta : ℂ) /
              ((σ₀ : ℂ) + ((2 * Real.pi * y : ℝ) : ℂ) * I - ((-5 / 4 : ℝ) : ℂ)) :=
        funext hFW_eq
      rw [hfn]
      have h1 : Continuous fun y : ℝ ↦
          critGExt ((σ₀ : ℂ) + ((2 * Real.pi * y : ℝ) : ℂ) * I) :=
        critGExt_analytic.continuousOn.comp_continuous (by fun_prop) fun y ↦ by
          simpa using by linarith [picardRate_pos critA critXStar]
      have h2 : Continuous fun y : ℝ ↦ (critBeta : ℂ) /
          ((σ₀ : ℂ) + ((2 * Real.pi * y : ℝ) : ℂ) * I - ((-5 / 4 : ℝ) : ℂ)) :=
        continuous_const.div (by fun_prop) fun y h0 ↦ by
          have hre := congrArg Complex.re h0
          have hre_lhs :
              ((σ₀ : ℂ) + ((2 * Real.pi * y : ℝ) : ℂ) * I - ((-5 / 4 : ℝ) : ℂ)).re =
                σ₀ - (-5 / 4 : ℝ) := by
            simp
          rw [hre_lhs, Complex.zero_re] at hre
          linarith [picardRate_pos critA critXStar]
      exact h1.sub h2
    have hdom : Integrable fun y : ℝ ↦ C_R * (1 + (2 * Real.pi * y) ^ 2)⁻¹ :=
      (integrable_inv_one_add_sq.comp_mul_left' (by positivity : (2 * Real.pi) ≠ 0)).const_mul _
    refine hdom.mono' hcont_F.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    rw [hFW_eq y]
    have him_y : ((σ₀ : ℂ) + ((2 * Real.pi * y : ℝ) : ℂ) * I).im = 2 * Real.pi * y := by simp
    have hR := hCR ((σ₀ : ℂ) + ((2 * Real.pi * y : ℝ) : ℂ) * I)
      (by simpa using hσ₀_ge) (by simp)
    rw [him_y, div_eq_mul_inv] at hR
    exact hR
  have hinv : W τ = 𝓕⁻ (𝓕 W) τ := (congrFun (hW_cont.fourierInv_fourier_eq hW_int hFW_int) τ).symm
  rw [Real.fourierInv_eq'] at hinv
  have hcomp := Measure.integral_comp_mul_left (fun v : ℝ ↦
    Complex.exp ((τ : ℂ) * ((σ₀ : ℂ) + (v : ℂ) * I)) *
      (critGExt ((σ₀ : ℂ) + (v : ℂ) * I) -
        (critBeta : ℂ) / ((σ₀ : ℂ) + (v : ℂ) * I - ((-5 / 4 : ℝ) : ℂ)))) (2 * Real.pi)
  rw [abs_of_pos (inv_pos.mpr (by positivity : 0 < 2 * Real.pi))] at hcomp
  have hscaled : (2 * Real.pi : ℂ) *
      ((critTildeY τ : ℂ) - (critBeta : ℂ) * Complex.exp (((-5 / 4 : ℝ) : ℂ) * (τ : ℂ))) =
      ∫ v : ℝ, Complex.exp ((τ : ℂ) * (((-1 / 4 : ℝ) : ℂ) + (v : ℂ) * I)) *
        (critGExt (((-1 / 4 : ℝ) : ℂ) + (v : ℂ) * I) -
          (critBeta : ℂ) / (((-1 / 4 : ℝ) : ℂ) + (v : ℂ) * I - ((-5 / 4 : ℝ) : ℂ))) := by
    have hW_eq : Complex.exp ((σ₀ : ℂ) * (τ : ℂ)) * W τ =
        (critTildeY τ : ℂ) - (critBeta : ℂ) * Complex.exp (((-5 / 4 : ℝ) : ℂ) * (τ : ℂ)) := by
      dsimp [W]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hτ), ← mul_assoc, ← Complex.exp_add,
        add_neg_cancel, Complex.exp_zero, one_mul]
    have hW_int_eq : Complex.exp ((σ₀ : ℂ) * (τ : ℂ)) * W τ =
        ∫ y : ℝ, Complex.exp ((τ : ℂ) * ((σ₀ : ℂ) + ((2 * Real.pi * y : ℝ) : ℂ) * I)) *
          (critGExt ((σ₀ : ℂ) + ((2 * Real.pi * y : ℝ) : ℂ) * I) -
            (critBeta : ℂ) /
              ((σ₀ : ℂ) + ((2 * Real.pi * y : ℝ) : ℂ) * I - ((-5 / 4 : ℝ) : ℂ))) := by
      rw [hinv, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      dsimp only
      rw [hFW_eq y, smul_eq_mul, ← mul_assoc, ← Complex.exp_add, Real.inner_apply]
      congr 2; push_cast; ring
    have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 := by
      norm_cast; exact mul_ne_zero two_ne_zero Real.pi_ne_zero
    rw [← crit_contour_shift hσ₀_ge hτ, ← hW_eq, hW_int_eq, hcomp, real_smul,
      Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat, ← mul_assoc,
      mul_inv_cancel₀ h2pi, one_mul]
  have hnorm_diff : (2 * Real.pi) *
      ‖(critTildeY τ : ℂ) - (critBeta : ℂ) * Complex.exp (((-5 / 4 : ℝ) : ℂ) * (τ : ℂ))‖ ≤
      (C_R * I_sq) * Real.exp (-τ / 4) := by
    have h2pi_pos : 0 < 2 * Real.pi := by positivity
    calc (2 * Real.pi) * ‖(critTildeY τ : ℂ) - _‖
        = ‖(2 * Real.pi : ℂ) * ((critTildeY τ : ℂ) - _)‖ := by
          rw [norm_mul, show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
            Complex.norm_real, Real.norm_eq_abs, abs_of_pos h2pi_pos]
      _ = ‖∫ v : ℝ, _‖ := by rw [hscaled]
      _ ≤ ∫ v : ℝ, ‖_‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ v : ℝ, (C_R * Real.exp (-τ / 4)) * (1 + v ^ 2)⁻¹ := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
            (integrable_inv_one_add_sq.const_mul _) (ae_of_all _ fun v ↦ ?_)
          dsimp only
          rw [norm_mul, Complex.norm_exp,
            show ((τ : ℂ) * (((-1 / 4 : ℝ) : ℂ) + (v : ℂ) * I)).re = -τ / 4 by
              simp [Complex.mul_re]; ring]
          have him_v : (((-1 / 4 : ℝ) : ℂ) + (v : ℂ) * I).im = v := by simp
          have hR := hCR (((-1 / 4 : ℝ) : ℂ) + (v : ℂ) * I) (by simp) (by simp [hσ₀_ge])
          rw [him_v] at hR
          calc Real.exp (-τ / 4) * ‖_‖
              ≤ Real.exp (-τ / 4) * (C_R / (1 + v ^ 2)) :=
                mul_le_mul_of_nonneg_left hR (Real.exp_pos _).le
            _ = (C_R * Real.exp (-τ / 4)) * (1 + v ^ 2)⁻¹ := by rw [div_eq_mul_inv]; ring
      _ = (C_R * I_sq) * Real.exp (-τ / 4) := by rw [integral_const_mul]; dsimp [I_sq]; ring
  have hdiff_le : ‖(critTildeY τ : ℂ) -
      (critBeta : ℂ) * Complex.exp (((-5 / 4 : ℝ) : ℂ) * (τ : ℂ))‖ ≤
      ((C_R * I_sq) / (2 * Real.pi)) * Real.exp (-τ / 4) := by
    have h2pi_pos : 0 < 2 * Real.pi := by positivity
    rw [div_mul_eq_mul_div, le_div_iff₀ h2pi_pos, mul_comm _ (2 * Real.pi)]
    exact hnorm_diff
  have hB_le : ‖(critBeta : ℂ) * Complex.exp (((-5 / 4 : ℝ) : ℂ) * (τ : ℂ))‖ ≤
      |critBeta| * Real.exp (-τ / 4) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_mul, ← Complex.ofReal_exp,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (abs_nonneg _)
  calc |critTildeY τ| = ‖(critTildeY τ : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
    _ = ‖((critTildeY τ : ℂ) - (critBeta : ℂ) * Complex.exp (((-5 / 4 : ℝ) : ℂ) * (τ : ℂ))) +
          (critBeta : ℂ) * Complex.exp (((-5 / 4 : ℝ) : ℂ) * (τ : ℂ))‖ := by congr 1; ring
    _ ≤ ‖(critTildeY τ : ℂ) - _‖ + ‖(critBeta : ℂ) * _‖ := norm_add_le _ _
    _ ≤ ((C_R * I_sq) / (2 * Real.pi)) * Real.exp (-τ / 4) + |critBeta| * Real.exp (-τ / 4) :=
        add_le_add hdiff_le hB_le
    _ = K * Real.exp (-τ / 4) := by dsimp [K]; ring

end ContourDecay

end Papers.arxiv_2606_20685
