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

public import Papers.arxiv_2606_20685.CriticalBootstrapConstants

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Single-Block Interior Continuity Bootstrap and Integral Increment Identities

Develops the interior step estimates for `critRemCurve v t₀` across $[t_0, t_0 + T_0]$:

1. `abs_critRemCurve_le_of_step`: short-time MVT / Duhamel bound up to `τ ≤ T₀`.
2. `critRemCurve_eq_next_diff`: shift transition identity between `critRemCurve v t₀` and
   `critRemCurve v (t₀ + T₀)`.
3. `critRemCurve_interior_boot`: closed interior continuity bootstrap
   `|critRemCurve v t₀ t| ≤ critBootM * (D₀ + ‖c₀‖^3)`.
4. `critTildeForcing_singleBlock_bound`, `critZ_singleBlock_sub_eq_integral`, and
   `norm_c0_add_c1_le_half`.

## Main declarations

* `Papers.arxiv_2606_20685.critRemCurve_eq_next_diff`,
  `Papers.arxiv_2606_20685.critRemCurve_interior_boot`,
  `Papers.arxiv_2606_20685.critTildeForcing_singleBlock_bound`,
  `Papers.arxiv_2606_20685.critZ_singleBlock_sub_eq_integral`,
  `Papers.arxiv_2606_20685.norm_c0_add_c1_le_half`.

## Source correspondence

* Supports the formal disproof analysis of `\label{thm:common-delay-spectral}`
  (`4_delayed.tex:1673-1704`).

## Formalization notes

* See `Papers/arxiv_2606_20685/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2606_20685

open Complex Filter MeasureTheory Metric Set Topology

section SingleBlockStepHelpers

/-- A priori single-step remainder bound from a uniform forcing bound `G_bd` over `[0, τ]`. -/
theorem abs_critRemCurve_le_of_step {v : ℝ → ℝ} {t₀ τ G_bd D₀ : ℝ}
    (hτ0 : 0 ≤ τ) (hτT : τ ≤ critBlockPeriod) (hD₀ : 0 ≤ D₀) (hG : 0 ≤ G_bd)
    (hv_cont : ContinuousOn v (Icc (t₀ - critDelay) (t₀ + critBlockPeriod)))
    (hv_deriv : ∀ t ∈ Icc t₀ (t₀ + critBlockPeriod),
      HasDerivWithinAt v (-v (t - critDelay) + critNonlin (v (t - critDelay)))
        (Icc t₀ (t₀ + critBlockPeriod)) t)
    (hD_init : ∀ s ∈ Icc (t₀ - critDelay) t₀, |critRemCurve v t₀ s| ≤ D₀)
    (hG_bd : ∀ s ∈ Icc 0 τ,
      |critNonlin (v (t₀ + s - critDelay)) -
        critQuad (critMode (critAlpha * critZ v t₀) (t₀ + s - critDelay))| ≤ G_bd) :
    |critRemCurve v t₀ (t₀ + τ)| ≤ (3 * critDecayK + 5) * D₀ + critForcingFactor * G_bd := by
  let c₀ : ℂ := critAlpha * critZ v t₀
  let vtilde : ℝ → ℝ := fun s ↦ v s - critQuadCorr c₀ s
  let gtilde : ℝ → ℝ := fun t ↦
    critNonlin (v (t - critDelay)) - critQuad (critMode c₀ (t - critDelay))
  obtain ⟨hvtilde_deriv, he₀_deriv⟩ := hasDerivWithinAt_vtilde_and_rem hv_deriv
  have hg_cont := continuousOn_gtilde hv_cont c₀
  rcases le_or_gt τ critDelay with hshort | hlong
  · have hbd_deriv : ∀ t ∈ Ico t₀ (t₀ + τ),
        ‖-critRemCurve v t₀ (t - critDelay) + gtilde t‖ ≤ D₀ + G_bd := fun t ht ↦ by
      rw [Real.norm_eq_abs]
      have hs_mem : t - critDelay ∈ Icc (t₀ - critDelay) t₀ :=
        ⟨by linarith [ht.1], by linarith [ht.2, hshort]⟩
      have hs_off : t - t₀ ∈ Icc 0 τ := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hg_t : |gtilde t| ≤ G_bd := by
        simpa only [gtilde, show t₀ + (t - t₀) = t by ring] using hG_bd (t - t₀) hs_off
      exact (abs_add_le _ _).trans (by rw [abs_neg]; exact add_le_add (hD_init _ hs_mem) hg_t)
    have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' (a := t₀) (b := t₀ + τ)
      (f := critRemCurve v t₀) (f' := fun t ↦ -critRemCurve v t₀ (t - critDelay) + gtilde t)
      (fun t ht ↦ (he₀_deriv t ⟨ht.1, ht.2.trans (by linarith [hτT])⟩).mono
        (Icc_subset_Icc_right (by linarith [hτT])))
      hbd_deriv (t₀ + τ) ⟨by linarith, le_rfl⟩
    rw [Real.norm_eq_abs, add_sub_cancel_left] at hmvt
    have hτ_le2 : τ ≤ 2 := by rw [critDelay_def] at hshort; linarith [Real.pi_lt_four]
    have ht₀_mem : t₀ ∈ Icc (t₀ - critDelay) t₀ := ⟨by linarith [critDelay_pos], le_rfl⟩
    have he₀_t₀ := hD_init t₀ ht₀_mem
    have hdiff_le : |critRemCurve v t₀ (t₀ + τ) - critRemCurve v t₀ t₀| ≤ 2 * (D₀ + G_bd) :=
      hmvt.trans ((mul_le_mul_of_nonneg_left hτ_le2 (by linarith [hD₀, hG])).trans_eq (by ring))
    have hsum : |critRemCurve v t₀ (t₀ + τ)| ≤ 3 * D₀ + 2 * G_bd := by
      have htri : |critRemCurve v t₀ (t₀ + τ)| ≤
          |critRemCurve v t₀ t₀| + |critRemCurve v t₀ (t₀ + τ) - critRemCurve v t₀ t₀| := by
        simpa only [add_sub_cancel] using abs_add_le (critRemCurve v t₀ t₀)
          (critRemCurve v t₀ (t₀ + τ) - critRemCurve v t₀ t₀)
      linarith
    have hK := critDecayK_nonneg
    have hP := critBlockPeriod_pos
    have hF : (2 : ℝ) ≤ critForcingFactor := by rw [critForcingFactor_def]; linarith
    calc |critRemCurve v t₀ (t₀ + τ)| ≤ 3 * D₀ + 2 * G_bd := hsum
      _ ≤ (3 * critDecayK + 5) * D₀ + critForcingFactor * G_bd := by
          nlinarith [mul_nonneg hK hD₀, mul_le_mul_of_nonneg_right hF hG]
  · have hv_til_cont : ContinuousOn vtilde (Icc (t₀ - critDelay) (t₀ + critBlockPeriod)) :=
      hv_cont.sub (continuous_critQuadCorr c₀).continuousOn
    have hdec := critRemCurve_eq (v := v) (t₀ := t₀) (t := t₀ + τ)
      (hv_cont.mono (Icc_subset_Icc_right (by linarith [critBlockPeriod_pos])))
    dsimp only at hdec
    change critRemCurve v t₀ (t₀ + τ) =
      critMode (critAlpha * critZ vtilde (t₀ + τ) - critAlpha * critZ vtilde t₀) (t₀ + τ) +
        critW vtilde (t₀ + τ) at hdec
    have hZ_diff : critZ vtilde (t₀ + τ) - critZ vtilde t₀ =
        ∫ s in t₀..(t₀ + τ), Complex.exp (-Complex.I * (s : ℂ)) * (gtilde s : ℂ) :=
      critZ_sub_eq_integral (by linarith)
        (hv_til_cont.mono (Icc_subset_Icc_right (by linarith [hτT])))
        (hg_cont.mono (Icc_subset_Icc_right (by linarith [hτT])))
        fun t ht ↦ (hvtilde_deriv t ⟨ht.1, ht.2.trans (by linarith [hτT])⟩).mono
          (Icc_subset_Icc_right (by linarith [hτT]))
    have hZ_bd : ‖critAlpha * critZ vtilde (t₀ + τ) - critAlpha * critZ vtilde t₀‖ ≤
        critBlockPeriod * G_bd := by
      rw [← mul_sub, norm_mul, hZ_diff]
      have hint_bd : ‖∫ s in t₀..(t₀ + τ),
          Complex.exp (-Complex.I * (s : ℂ)) * (gtilde s : ℂ)‖ ≤ G_bd * τ := by
        have h0 := intervalIntegral.norm_integral_le_of_norm_le_const (a := t₀) (b := t₀ + τ)
          (f := fun s : ℝ ↦ Complex.exp (-Complex.I * (s : ℂ)) * (gtilde s : ℂ)) (C := G_bd)
          fun s hs ↦ by
            rw [uIoc_of_le (by linarith)] at hs
            rw [norm_mul, Complex.norm_exp, show (-Complex.I * (s : ℂ)).re = 0 by simp,
              Real.exp_zero, one_mul, Complex.norm_real, Real.norm_eq_abs]
            have hmem : s - t₀ ∈ Icc 0 τ := ⟨by linarith [hs.1], by linarith [hs.2]⟩
            simpa only [gtilde, show t₀ + (s - t₀) = s by ring] using hG_bd (s - t₀) hmem
        rwa [show |(t₀ + τ) - t₀| = τ by rw [add_sub_cancel_left, abs_of_nonneg hτ0]] at h0
      calc ‖critAlpha‖ * ‖∫ s in t₀..(t₀ + τ), _‖
          ≤ 1 * (G_bd * τ) := mul_le_mul norm_critAlpha_le hint_bd (norm_nonneg _) zero_le_one
        _ = G_bd * τ := one_mul _
        _ ≤ G_bd * critBlockPeriod := mul_le_mul_of_nonneg_left hτT hG
        _ = critBlockPeriod * G_bd := mul_comm _ _
    have hm_bd : |critMode (critAlpha * critZ vtilde (t₀ + τ) - critAlpha * critZ vtilde t₀)
        (t₀ + τ)| ≤ (2 * critBlockPeriod) * G_bd :=
      (abs_critMode_le _ _).trans (by linarith)
    let g_ext : ℝ → ℝ := fun t ↦ gtilde (min t (t₀ + critBlockPeriod))
    have hg_ext_eq : ∀ t ∈ Icc t₀ (t₀ + critBlockPeriod), g_ext t = gtilde t := fun t ht ↦ by
      dsimp [g_ext]; rw [min_eq_left ht.2]
    have hg_ext_cont : ContinuousOn g_ext (Ici t₀) := by
      have hmaps : MapsTo (fun t : ℝ ↦ min t (t₀ + critBlockPeriod)) (Ici t₀)
          (Icc t₀ (t₀ + critBlockPeriod)) := fun t ht ↦
        ⟨le_min (mem_Ici.mp ht) (by linarith [critBlockPeriod_pos]), min_le_right _ _⟩
      exact hg_cont.comp ((continuous_id.min continuous_const).continuousOn) hmaps
    have hW_eq := critW_shift_eq (v := vtilde) (g := g_ext) (t₀ := t₀) (T := critBlockPeriod)
      (τ := τ) hlong.le hτT hv_til_cont hg_ext_cont fun t ht ↦
        (hvtilde_deriv t ht).congr_deriv (by rw [hg_ext_eq t ht])
    dsimp only at hW_eq
    have hW0_abs : |critW vtilde t₀| ≤ D₀ := by
      have hs := critRemCurve_self (v := v) (t₀ := t₀)
        (hv_cont.mono (Icc_subset_Icc_right (by linarith [critBlockPeriod_pos])))
      dsimp only at hs; rw [← hs]
      exact hD_init t₀ ⟨by linarith [critDelay_pos], le_rfl⟩
    have hh0_abs : ∀ s ∈ Icc 0 critDelay,
        |vtilde (t₀ + (s - critDelay)) - critMode (critAlpha * critZ vtilde t₀)
          (t₀ + (s - critDelay))| ≤ D₀ := fun s hs ↦ by
      have hi := critRemCurve_eq_shift_init (v := v) (t₀ := t₀) (s := t₀ + (s - critDelay))
        (hv_cont.mono (Icc_subset_Icc_right (by linarith [critBlockPeriod_pos])))
      dsimp only at hi
      have hrew : vtilde (t₀ + (s - critDelay)) -
          critMode (critAlpha * critZ vtilde t₀) (t₀ + (s - critDelay)) =
          critRemCurve v t₀ (t₀ + (s - critDelay)) := hi
      rw [hrew]
      exact hD_init _ ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hT1 : |critTildeY τ * critW vtilde t₀| ≤ critDecayK * D₀ := by
      rw [abs_mul]
      exact mul_le_mul (abs_critTildeY_le (critDelay_pos.le.trans hlong.le)) hW0_abs
        (abs_nonneg _) critDecayK_nonneg
    have hT2 : |∫ s in (0 : ℝ)..critDelay, critTildeY (τ - s) *
        (-(vtilde (t₀ + (s - critDelay)) -
          critMode (critAlpha * critZ vtilde t₀) (t₀ + (s - critDelay))))| ≤
        (2 * critDecayK) * D₀ := by
      have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ))
        (b := critDelay)
        (f := fun s : ℝ ↦ critTildeY (τ - s) *
          (-(vtilde (t₀ + (s - critDelay)) -
            critMode (critAlpha * critZ vtilde t₀) (t₀ + (s - critDelay)))))
        (C := critDecayK * D₀) fun s hs ↦ by
        rw [uIoc_of_le critDelay_pos.le] at hs
        rw [Real.norm_eq_abs, abs_mul, abs_neg]
        exact mul_le_mul (abs_critTildeY_le (τ := τ - s) (by linarith [hs.2, hlong.le]))
          (hh0_abs s ⟨hs.1.le, hs.2⟩) (abs_nonneg _) critDecayK_nonneg
      rw [Real.norm_eq_abs, sub_zero, abs_of_pos critDelay_pos] at hint
      have hdel_le : critDelay ≤ 2 := by rw [critDelay_def]; linarith [Real.pi_lt_four]
      exact hint.trans (by nlinarith [mul_nonneg critDecayK_nonneg hD₀])
    have hT3 : |∫ s in (0 : ℝ)..τ, critTildeY (τ - s) * g_ext (t₀ + s)| ≤
        (4 * critDecayK) * G_bd :=
      abs_integral_critTildeY_mul_le hτ0 hG
        (hg_ext_cont.comp (Continuous.continuousOn (by fun_prop)) fun s hs ↦ by
          simpa using hs.1)
        fun s hs ↦ by
          rw [hg_ext_eq (t₀ + s) ⟨by linarith [hs.1], by linarith [hs.2, hτT]⟩]
          exact hG_bd s hs
    have hW_bd : |critW vtilde (t₀ + τ)| ≤ (3 * critDecayK) * D₀ + (4 * critDecayK) * G_bd := by
      have htri : |critW vtilde (t₀ + τ)| ≤ |critTildeY τ * critW vtilde t₀| +
          |∫ s in (0 : ℝ)..critDelay, critTildeY (τ - s) *
            (-(vtilde (t₀ + (s - critDelay)) -
              critMode (critAlpha * critZ vtilde t₀) (t₀ + (s - critDelay))))| +
          |∫ s in (0 : ℝ)..τ, critTildeY (τ - s) * g_ext (t₀ + s)| := by
        rw [hW_eq]
        exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      linarith
    have htri_all : |critRemCurve v t₀ (t₀ + τ)| ≤
        |critMode (critAlpha * critZ vtilde (t₀ + τ) - critAlpha * critZ vtilde t₀) (t₀ + τ)| +
          |critW vtilde (t₀ + τ)| := by
      rw [hdec]; exact abs_add_le _ _
    have hF : 4 * critDecayK + 2 * critBlockPeriod ≤ critForcingFactor := by
      rw [critForcingFactor_def]; linarith
    calc |critRemCurve v t₀ (t₀ + τ)|
        ≤ (2 * critBlockPeriod) * G_bd + ((3 * critDecayK) * D₀ + (4 * critDecayK) * G_bd) := by
          linarith
      _ = (3 * critDecayK) * D₀ + (4 * critDecayK + 2 * critBlockPeriod) * G_bd := by ring
      _ ≤ (3 * critDecayK + 5) * D₀ + critForcingFactor * G_bd :=
          add_le_add (by nlinarith [critDecayK_nonneg]) (mul_le_mul_of_nonneg_right hF hG)

/-- Transition identity expressing the next-block remainder `critRemCurve v t₁ s` in terms of
`critW (v - critQuadCorr c₀) s` plus corrector/mode increments. -/
theorem critRemCurve_eq_next_diff {v : ℝ → ℝ} {t₀ t₁ s : ℝ}
    (hvc₀ : ContinuousOn v (Icc (s - critDelay) s))
    (hvc₁ : ContinuousOn v (Icc (t₁ - critDelay) t₁)) :
    let c₀ : ℂ := critAlpha * critZ v t₀
    let c₁ : ℂ := critAlpha * critZ v t₁
    let vtilde : ℝ → ℝ := fun r ↦ v r - critQuadCorr c₀ r
    critRemCurve v t₁ s =
      critW vtilde s + (critQuadCorr c₀ s - critQuadCorr c₁ s) +
        critMode (critAlpha * (critZ vtilde s - critZ vtilde t₁)) s +
        critMode (critEta1 c₀ t₁ - critEta1 c₁ t₁) s := by
  intro c₀ c₁ vtilde
  have hZs := critZ_sub hvc₀ (continuous_critQuadCorr c₀).continuousOn
  have hZt := critZ_sub hvc₁ (continuous_critQuadCorr c₀).continuousOn
  have hW : critW vtilde s =
      v s - critQuadCorr c₀ s -
        2 * (critAlpha * Complex.exp (Complex.I * (s : ℂ)) * critZ vtilde s).re :=
    critW_def vtilde s
  have hms : critMode (critAlpha * (critZ vtilde s - critZ vtilde t₁)) s =
      2 * (critAlpha * Complex.exp (Complex.I * (s : ℂ)) * critZ vtilde s).re -
        critMode (critAlpha * critZ vtilde t₁) s := by
    rw [critMode_def, critMode_def, mul_sub, sub_mul, Complex.sub_re]
    have heq : (critAlpha * critZ vtilde s * Complex.exp (Complex.I * (s : ℂ))).re =
        (critAlpha * Complex.exp (Complex.I * (s : ℂ)) * critZ vtilde s).re := by
      congr 1; ring
    linarith
  have hm_eta : critMode (critAlpha * critZ vtilde t₁) s -
      critMode (critEta1 c₀ t₁ - critEta1 c₁ t₁) s =
      critMode (c₁ + critEta1 c₁ t₁) s := by
    have hz : critAlpha * critZ vtilde t₁ = c₁ + critEta1 c₀ t₁ := by
      rw [hZt, critEta1_def]; dsimp [c₁]; ring
    have heq : (c₁ + critEta1 c₀ t₁) - (critEta1 c₀ t₁ - critEta1 c₁ t₁) = c₁ + critEta1 c₁ t₁ := by
      ring
    rw [hz, critMode_def, critMode_def, critMode_def, ← heq]
    simp only [sub_mul, add_mul, Complex.sub_re, Complex.add_re]
    ring
  rw [critRemCurve_def, critApprox_def, hW, hms]
  have hmode_sum : critMode c₁ s + critMode (critEta1 c₁ t₁) s =
      critMode (c₁ + critEta1 c₁ t₁) s := by
    rw [critMode_def, critMode_def, critMode_def, add_mul, Complex.add_re]; ring
  linarith

/-- Interior continuity bootstrap on $[t_0, t_0 + T_0]$:
`|critRemCurve v t₀ t| ≤ critBootM * (D₀ + ‖c₀‖^3)`. -/
theorem critRemCurve_interior_boot {v : ℝ → ℝ} {t₀ D₀ : ℝ}
    (hv_cont : ContinuousOn v (Icc (t₀ - critDelay) (t₀ + critBlockPeriod)))
    (hv_deriv : ∀ t ∈ Icc t₀ (t₀ + critBlockPeriod),
      HasDerivWithinAt v (-v (t - critDelay) + critNonlin (v (t - critDelay)))
        (Icc t₀ (t₀ + critBlockPeriod)) t)
    (hc₀ : ‖critAlpha * critZ v t₀‖ ≤ critStepEps)
    (hD₀_nn : 0 ≤ D₀) (hD₀ : D₀ ≤ critStepEps)
    (hrem₀ : ∀ s ∈ Icc (t₀ - critDelay) t₀, |critRemCurve v t₀ s| ≤ D₀) :
    ∀ t ∈ Icc t₀ (t₀ + critBlockPeriod),
      |critRemCurve v t₀ t| ≤ critBootM * (D₀ + ‖critAlpha * critZ v t₀‖ ^ 3) := by
  let c₀ : ℂ := critAlpha * critZ v t₀
  have hM := six_le_critBootM
  have heps_pos := critStepEps_pos
  have hc₀_40 : ‖c₀‖ ≤ 1 / 40 := hc₀.trans critStepEps_le_40
  have heps_le1 : critStepEps ≤ 1 := critStepEps_le_40.trans (by norm_num)
  have hB_le : critBootM * (D₀ + ‖c₀‖ ^ 3) + critStepEps ≤ 1 / 40 :=
    critBootM_sum_le_40 hD₀ hc₀ (norm_nonneg _)
  have hboot_rho : ∀ ρ : ℝ, 0 < ρ → ρ ≤ critStepEps →
      ∀ t ∈ Icc t₀ (t₀ + critBlockPeriod),
        |critRemCurve v t₀ t| < critBootM * (D₀ + ‖c₀‖ ^ 3) + ρ := by
    intro ρ hρ hρ_le t ht
    let B : ℝ := critBootM * (D₀ + ‖c₀‖ ^ 3) + ρ
    have hB_nn : 0 ≤ B := by positivity
    have hB_140 : B ≤ 1 / 40 := by linarith
    have he₀_cont : ContinuousOn (critRemCurve v t₀) (Icc t₀ (t₀ + critBlockPeriod)) :=
      continuousOn_critRemCurve (hv_cont.mono (Icc_subset_Icc_left (by linarith [critDelay_pos])))
    have hf_boot := forall_Icc_lt_zero_of_shift_bootstrap
      (f := fun s ↦ |critRemCurve v t₀ s| - B)
      (he₀_cont.abs.sub continuousOn_const)
      (by
        have h0 := hrem₀ t₀ ⟨by linarith [critDelay_pos], le_rfl⟩
        have hBD : D₀ ≤ critBootM * (D₀ + ‖c₀‖ ^ 3) := by nlinarith [pow_nonneg (norm_nonneg c₀) 3]
        linarith)
      (fun t₁ ht₁ hle_seg ↦ by
        have hτ0 : 0 ≤ t₁ - t₀ := sub_nonneg.mpr ht₁.1.le
        have hτT : t₁ - t₀ ≤ critBlockPeriod := sub_le_iff_le_add'.mpr ht₁.2
        let G_bd : ℝ := 150 * (‖c₀‖ ^ 3 + ‖c₀‖ * B + B ^ 2)
        have hG_nn : 0 ≤ G_bd := by positivity
        have hG_seg : ∀ s ∈ Icc 0 (t₁ - t₀),
            |critNonlin (v (t₀ + s - critDelay)) -
              critQuad (critMode c₀ (t₀ + s - critDelay))| ≤ G_bd := fun s hs ↦ by
          let u := t₀ + s - critDelay
          have he_u : |critRemCurve v t₀ u| ≤ B := by
            by_cases hu0 : u ≤ t₀
            · have hBD : D₀ ≤ B := by nlinarith [pow_nonneg (norm_nonneg c₀) 3]
              exact (hrem₀ u ⟨by linarith [hs.1], hu0⟩).trans hBD
            · have hu_mem : u ∈ Icc t₀ t₁ :=
                ⟨(not_le.mp hu0).le, by linarith [hs.2, critDelay_pos]⟩
              linarith [hle_seg u hu_mem]
          have hpt := abs_critTildeForcing_le hc₀_40 (he_u.trans hB_140)
          have h1 : ‖c₀‖ * |critRemCurve v t₀ u| ≤ ‖c₀‖ * B :=
            mul_le_mul_of_nonneg_left he_u (norm_nonneg _)
          have h2 : |critRemCurve v t₀ u| ^ 2 ≤ B ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) he_u 2
          exact hpt.trans (by dsimp [G_bd]; linarith)
        have hstep := abs_critRemCurve_le_of_step hτ0 hτT hD₀_nn hG_nn hv_cont hv_deriv
          hrem₀ hG_seg
        rw [add_sub_cancel] at hstep
        have heps_fg : critForcingFactor * (450 * (critBootM + 1) * critStepEps) ≤ 1 / 16 := by
          have hle_eps := critStepEps_le_branch2
          have hf_pos := critForcingFactor_pos
          have hpos_den : 0 < 16 * critForcingFactor * 450 * (critBootM + 1) := by positivity
          have h1 : critStepEps ≤ 1 / (16 * critForcingFactor * 450 * (critBootM + 1)) :=
            hle_eps.trans (div_le_div_of_nonneg_left zero_le_one hpos_den (by linarith))
          calc critForcingFactor * (450 * (critBootM + 1) * critStepEps)
              ≤ critForcingFactor * (450 * (critBootM + 1) *
                  (1 / (16 * critForcingFactor * 450 * (critBootM + 1)))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by positivity))
                  hf_pos.le
            _ = 1 / 16 := by field_simp [hf_pos.ne', (by positivity : critBootM + 1 ≠ 0)]
        have hAB : 150 * (‖c₀‖ * B + B ^ 2) ≤ (450 * (critBootM + 1) * critStepEps) * B := by
          have hB_eps : B ≤ 2 * (critBootM + 1) * critStepEps := by
            have h1 : ‖c₀‖ ^ 3 ≤ critStepEps := by
              have : ‖c₀‖ ≤ 1 := hc₀.trans heps_le1
              calc ‖c₀‖ ^ 3 = ‖c₀‖ ^ 2 * ‖c₀‖ := by ring
                _ ≤ 1 * critStepEps := mul_le_mul (by nlinarith [norm_nonneg c₀]) hc₀
                    (norm_nonneg _) zero_le_one
                _ = critStepEps := one_mul _
            dsimp [B]; nlinarith
          have hsum : ‖c₀‖ + B ≤ 3 * (critBootM + 1) * critStepEps := by nlinarith
          calc 150 * (‖c₀‖ * B + B ^ 2) = 150 * (‖c₀‖ + B) * B := by ring
            _ ≤ 150 * (3 * (critBootM + 1) * critStepEps) * B :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum (by norm_num)) hB_nn
            _ = (450 * (critBootM + 1) * critStepEps) * B := by ring
        have hFG_bd : critForcingFactor * G_bd ≤
            (1 / 4 : ℝ) * critBootM * ‖c₀‖ ^ 3 + (1 / 16 : ℝ) * B := by
          have hf_pos := critForcingFactor_pos
          have h150 : critForcingFactor * 150 ≤ (1 / 4 : ℝ) * critBootM := by
            linarith [critBootM_ge_forcing]
          calc critForcingFactor * G_bd
              = critForcingFactor * 150 * ‖c₀‖ ^ 3 +
                  critForcingFactor * (150 * (‖c₀‖ * B + B ^ 2)) := by dsimp [G_bd]; ring
            _ ≤ (1 / 4 : ℝ) * critBootM * ‖c₀‖ ^ 3 +
                  critForcingFactor * ((450 * (critBootM + 1) * critStepEps) * B) :=
                add_le_add (mul_le_mul_of_nonneg_right h150 (pow_nonneg (norm_nonneg _) 3))
                  (mul_le_mul_of_nonneg_left hAB hf_pos.le)
            _ = (1 / 4 : ℝ) * critBootM * ‖c₀‖ ^ 3 +
                  (critForcingFactor * (450 * (critBootM + 1) * critStepEps)) * B := by ring
            _ ≤ (1 / 4 : ℝ) * critBootM * ‖c₀‖ ^ 3 + (1 / 16 : ℝ) * B :=
                add_le_add le_rfl (mul_le_mul_of_nonneg_right heps_fg hB_nn)
        have hM_half : 3 * critDecayK + 5 ≤ (1 / 2 : ℝ) * critBootM := by
          linarith [critBootM_ge_decay]
        have hlt_B : |critRemCurve v t₀ t₁| < B := by
          calc |critRemCurve v t₀ t₁|
              ≤ (3 * critDecayK + 5) * D₀ + critForcingFactor * G_bd := hstep
            _ ≤ (1 / 2 : ℝ) * critBootM * D₀ + ((1 / 4 : ℝ) * critBootM * ‖c₀‖ ^ 3 +
                  (1 / 16 : ℝ) * B) :=
                add_le_add (mul_le_mul_of_nonneg_right hM_half hD₀_nn) hFG_bd
            _ = (1 / 2 : ℝ) * critBootM * D₀ + (1 / 4 : ℝ) * critBootM * ‖c₀‖ ^ 3 +
                  (1 / 16 : ℝ) * (critBootM * (D₀ + ‖c₀‖ ^ 3) + ρ) := by dsimp [B]; ring
            _ < critBootM * (D₀ + ‖c₀‖ ^ 3) + ρ := by
                nlinarith [pow_nonneg (norm_nonneg c₀) 3]
        linarith) t ht
    linarith [hf_boot]
  intro t ht
  refine le_of_forall_pos_lt_add fun ρ hρ ↦ ?_
  exact (hboot_rho (min ρ critStepEps) (lt_min hρ heps_pos) (min_le_right _ _) t ht).trans_le
    (add_le_add le_rfl (min_le_left _ _))

/-- Uniform single-block bound on `|critNonlin (v (t - critDelay)) - critQuad (critMode c₀ ...)|`
derived from the interior bootstrap estimate. -/
theorem critTildeForcing_singleBlock_bound {v : ℝ → ℝ} {t₀ D₀ : ℝ}
    (hc₀ : ‖critAlpha * critZ v t₀‖ ≤ critStepEps)
    (hD₀_nn : 0 ≤ D₀) (hD₀ : D₀ ≤ critStepEps)
    (hrem₀ : ∀ s ∈ Icc (t₀ - critDelay) t₀, |critRemCurve v t₀ s| ≤ D₀)
    (hboot : ∀ t ∈ Icc t₀ (t₀ + critBlockPeriod),
      |critRemCurve v t₀ t| ≤ critBootM * (D₀ + ‖critAlpha * critZ v t₀‖ ^ 3)) :
    let c₀ : ℂ := critAlpha * critZ v t₀
    ∀ t ∈ Icc t₀ (t₀ + critBlockPeriod),
      |critNonlin (v (t - critDelay)) - critQuad (critMode c₀ (t - critDelay))| ≤
        300 * (critBootM + 1) ^ 2 * (‖c₀‖ ^ 3 + ‖c₀‖ * D₀ + D₀ ^ 2) := by
  intro c₀ t ht
  have hM := six_le_critBootM
  have heps_le1 : critStepEps ≤ 1 := critStepEps_le_40.trans (by norm_num)
  have hc₀_40 : ‖c₀‖ ≤ 1 / 40 := hc₀.trans critStepEps_le_40
  let B_full : ℝ := critBootM * (D₀ + ‖c₀‖ ^ 3)
  have hB_full_40 : B_full ≤ 1 / 40 := by
    have := critBootM_sum_le_40 hD₀ hc₀ (norm_nonneg _)
    linarith [critStepEps_pos]
  let u := t - critDelay
  have he_u : |critRemCurve v t₀ u| ≤ B_full := by
    by_cases hu0 : u ≤ t₀
    · have hBD : D₀ ≤ B_full := by dsimp [B_full]; nlinarith [pow_nonneg (norm_nonneg c₀) 3]
      exact (hrem₀ u ⟨by linarith [ht.1], hu0⟩).trans hBD
    · exact hboot u ⟨(not_le.mp hu0).le, by linarith [ht.2, critDelay_pos]⟩
  have hpt := abs_critTildeForcing_le hc₀_40 (he_u.trans hB_full_40)
  have hc1 : ‖c₀‖ ≤ 1 := hc₀.trans heps_le1
  have hc3_1 : ‖c₀‖ ^ 3 ≤ 1 := pow_le_one₀ (norm_nonneg _) hc1
  have h1 : ‖c₀‖ * |critRemCurve v t₀ u| ≤ critBootM * (‖c₀‖ * D₀ + ‖c₀‖ ^ 3) := by
    calc ‖c₀‖ * |critRemCurve v t₀ u|
        ≤ ‖c₀‖ * (critBootM * (D₀ + ‖c₀‖ ^ 3)) := mul_le_mul_of_nonneg_left he_u (norm_nonneg _)
      _ = critBootM * (‖c₀‖ * D₀ + ‖c₀‖ * ‖c₀‖ ^ 3) := by ring
      _ ≤ critBootM * (‖c₀‖ * D₀ + ‖c₀‖ ^ 3) := by
          have : ‖c₀‖ * ‖c₀‖ ^ 3 ≤ ‖c₀‖ ^ 3 :=
            mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) 3) hc1
          nlinarith
  have h2 : |critRemCurve v t₀ u| ^ 2 ≤ 2 * critBootM ^ 2 * (D₀ ^ 2 + ‖c₀‖ ^ 3) := by
    have hsq : |critRemCurve v t₀ u| ^ 2 ≤ B_full ^ 2 := pow_le_pow_left₀ (abs_nonneg _) he_u 2
    have hb2 : B_full ^ 2 ≤ 2 * critBootM ^ 2 * (D₀ ^ 2 + (‖c₀‖ ^ 3) ^ 2) := by
      dsimp [B_full]; nlinarith [sq_nonneg (D₀ - ‖c₀‖ ^ 3)]
    have hc6 : (‖c₀‖ ^ 3) ^ 2 ≤ ‖c₀‖ ^ 3 := by
      calc (‖c₀‖ ^ 3) ^ 2 = ‖c₀‖ ^ 3 * ‖c₀‖ ^ 3 := by ring
        _ ≤ 1 * ‖c₀‖ ^ 3 := mul_le_mul_of_nonneg_right hc3_1 (by positivity)
        _ = ‖c₀‖ ^ 3 := one_mul _
    calc |critRemCurve v t₀ u| ^ 2 ≤ 2 * critBootM ^ 2 * (D₀ ^ 2 + (‖c₀‖ ^ 3) ^ 2) := hsq.trans hb2
      _ ≤ 2 * critBootM ^ 2 * (D₀ ^ 2 + ‖c₀‖ ^ 3) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl hc6) (by positivity)
  have hcoef1 : 1 + critBootM + 2 * critBootM ^ 2 ≤ 2 * (critBootM + 1) ^ 2 := by nlinarith
  have hcoef2 : critBootM ≤ 2 * (critBootM + 1) ^ 2 := by nlinarith
  have hcoef3 : 2 * critBootM ^ 2 ≤ 2 * (critBootM + 1) ^ 2 := by nlinarith
  calc |critNonlin (v u) - critQuad (critMode c₀ u)|
      ≤ 150 * (‖c₀‖ ^ 3 + ‖c₀‖ * |critRemCurve v t₀ u| + |critRemCurve v t₀ u| ^ 2) := hpt
    _ ≤ 150 * (‖c₀‖ ^ 3 + critBootM * (‖c₀‖ * D₀ + ‖c₀‖ ^ 3) +
          2 * critBootM ^ 2 * (D₀ ^ 2 + ‖c₀‖ ^ 3)) := by linarith
    _ = 150 * ((1 + critBootM + 2 * critBootM ^ 2) * ‖c₀‖ ^ 3 +
          critBootM * (‖c₀‖ * D₀) + 2 * critBootM ^ 2 * D₀ ^ 2) := by ring
    _ ≤ 150 * (2 * (critBootM + 1) ^ 2 * ‖c₀‖ ^ 3 +
          2 * (critBootM + 1) ^ 2 * (‖c₀‖ * D₀) + 2 * (critBootM + 1) ^ 2 * D₀ ^ 2) := by
        refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add ?_ ?_) ?_) (by norm_num)
        · exact mul_le_mul_of_nonneg_right hcoef1 (pow_nonneg (norm_nonneg _) 3)
        · exact mul_le_mul_of_nonneg_right hcoef2 (mul_nonneg (norm_nonneg _) hD₀_nn)
        · exact mul_le_mul_of_nonneg_right hcoef3 (sq_nonneg _)
    _ = 300 * (critBootM + 1) ^ 2 * (‖c₀‖ ^ 3 + ‖c₀‖ * D₀ + D₀ ^ 2) := by ring

/-- Exact integral formula for sub-block increments of `critZ vtilde` and the full-block
amplitude increment `c₁ - c₀`. -/
theorem critZ_singleBlock_sub_eq_integral {v : ℝ → ℝ} {t₀ : ℝ}
    (hv_cont : ContinuousOn v (Icc (t₀ - critDelay) (t₀ + critBlockPeriod)))
    (hv_deriv : ∀ t ∈ Icc t₀ (t₀ + critBlockPeriod),
      HasDerivWithinAt v (-v (t - critDelay) + critNonlin (v (t - critDelay)))
        (Icc t₀ (t₀ + critBlockPeriod)) t) :
    let c₀ : ℂ := critAlpha * critZ v t₀
    let c₁ : ℂ := critAlpha * critZ v (t₀ + critBlockPeriod)
    let vtilde : ℝ → ℝ := fun s ↦ v s - critQuadCorr c₀ s
    let gtilde : ℝ → ℝ := fun t ↦
      critNonlin (v (t - critDelay)) - critQuad (critMode c₀ (t - critDelay))
    (∀ a b : ℝ, t₀ ≤ a → a ≤ b → b ≤ t₀ + critBlockPeriod →
      critZ vtilde b - critZ vtilde a =
        ∫ s in a..b, Complex.exp (-Complex.I * (s : ℂ)) * (gtilde s : ℂ)) ∧
    c₁ - c₀ = critAlpha * ∫ s in t₀..(t₀ + critBlockPeriod),
      Complex.exp (-Complex.I * (s : ℂ)) * (gtilde s : ℂ) := by
  intro c₀ c₁ vtilde gtilde
  obtain ⟨hvtilde_deriv, _⟩ := hasDerivWithinAt_vtilde_and_rem hv_deriv
  have hv_til_cont : ContinuousOn vtilde (Icc (t₀ - critDelay) (t₀ + critBlockPeriod)) :=
    hv_cont.sub (continuous_critQuadCorr c₀).continuousOn
  have hg_cont := continuousOn_gtilde hv_cont c₀
  have hZ_seg : ∀ a b : ℝ, t₀ ≤ a → a ≤ b → b ≤ t₀ + critBlockPeriod →
      critZ vtilde b - critZ vtilde a =
        ∫ s in a..b, Complex.exp (-Complex.I * (s : ℂ)) * (gtilde s : ℂ) :=
    fun a b ha hab hb ↦ critZ_sub_eq_integral hab
      (hv_til_cont.mono (Icc_subset_Icc (by linarith) hb))
      (hg_cont.mono (Icc_subset_Icc ha hb))
      fun t ht ↦ (hvtilde_deriv t ⟨ha.trans ht.1, ht.2.trans hb⟩).mono (Icc_subset_Icc ha hb)
  refine ⟨hZ_seg, ?_⟩
  have hZ_p := critZ_critQuadCorr_add_period c₀ t₀ critBlockPeriodNat
  rw [← critBlockPeriod_def] at hZ_p
  have hZ_s0 : critZ vtilde t₀ = critZ v t₀ - critZ (critQuadCorr c₀) t₀ :=
    critZ_sub (hv_cont.mono (Icc_subset_Icc_right (by linarith [critBlockPeriod_pos])))
      (continuous_critQuadCorr c₀).continuousOn
  have hZ_s1 : critZ vtilde (t₀ + critBlockPeriod) =
      critZ v (t₀ + critBlockPeriod) - critZ (critQuadCorr c₀) (t₀ + critBlockPeriod) :=
    critZ_sub (hv_cont.mono (Icc_subset_Icc_left (by
      linarith [critDelay_lt_critBlockPeriod_sub, critDelay_pos])))
      (continuous_critQuadCorr c₀).continuousOn
  have hZ_diff : critZ v (t₀ + critBlockPeriod) - critZ v t₀ =
      critZ vtilde (t₀ + critBlockPeriod) - critZ vtilde t₀ := by
    linear_combination -hZ_s1 + hZ_s0 + hZ_p
  calc c₁ - c₀ = critAlpha * (critZ v (t₀ + critBlockPeriod) - critZ v t₀) := by
        dsimp [c₁, c₀]; ring
    _ = critAlpha * (critZ vtilde (t₀ + critBlockPeriod) - critZ vtilde t₀) := by rw [hZ_diff]
    _ = critAlpha * ∫ s in t₀..(t₀ + critBlockPeriod),
          Complex.exp (-Complex.I * (s : ℂ)) * (gtilde s : ℂ) := by
        rw [hZ_seg t₀ (t₀ + critBlockPeriod) le_rfl (by linarith [critBlockPeriod_pos]) le_rfl]

/-- Smallness bound `‖c₀‖ + ‖c₁‖ ≤ 1 / 2` across one renormalization block. -/
theorem norm_c0_add_c1_le_half {c₀ c₁ : ℂ} {D₀ G_full : ℝ}
    (hc₀ : ‖c₀‖ ≤ critStepEps) (hD₀_nn : 0 ≤ D₀) (hD₀ : D₀ ≤ critStepEps)
    (hG_def : G_full = 300 * (critBootM + 1) ^ 2 * (‖c₀‖ ^ 3 + ‖c₀‖ * D₀ + D₀ ^ 2))
    (hc_diff : ‖c₁ - c₀‖ ≤ critBlockPeriod * G_full) :
    critBlockPeriod * G_full ≤ 3 / 8 ∧ ‖c₀‖ + ‖c₁‖ ≤ 1 / 2 := by
  have heps_le1 : critStepEps ≤ 1 := critStepEps_le_40.trans (by norm_num)
  have hε3 := critStepEps_le_branch3
  have hK := critDecayK_nonneg
  have hP := critBlockPeriod_pos
  have hden_pos : 0 < 300 * (4 * critDecayK + 6) * (critBootM + 1) ^ 2 +
      (28 * critBlockPeriod + 14) * 300 * (critBootM + 1) ^ 2 + 1 := by positivity
  have h_mul : (critBlockPeriod * 300 * (critBootM + 1) ^ 2) * critStepEps ≤ 1 / 8 := by
    let B_big : ℝ := 300 * (4 * critDecayK + 6) * (critBootM + 1) ^ 2 +
      (28 * critBlockPeriod + 14) * 300 * (critBootM + 1) ^ 2 + 1
    have hlin : critBlockPeriod ≤ 28 * critBlockPeriod + 14 := by linarith
    have hsub : critBlockPeriod * 300 * (critBootM + 1) ^ 2 ≤ B_big := by
      have hmul1 : critBlockPeriod * (300 * (critBootM + 1) ^ 2) ≤
          (28 * critBlockPeriod + 14) * (300 * (critBootM + 1) ^ 2) :=
        mul_le_mul_of_nonneg_right hlin (by positivity)
      dsimp [B_big]
      have : 0 ≤ 300 * (4 * critDecayK + 6) * (critBootM + 1) ^ 2 + 1 := by positivity
      linarith [hmul1]
    calc (critBlockPeriod * 300 * (critBootM + 1) ^ 2) * critStepEps
        ≤ (critBlockPeriod * 300 * (critBootM + 1) ^ 2) * (1 / (8 * B_big)) :=
          mul_le_mul_of_nonneg_left hε3 (by positivity)
      _ = (critBlockPeriod * 300 * (critBootM + 1) ^ 2) / (8 * B_big) := mul_one_div _ _
      _ ≤ B_big / (8 * B_big) := div_le_div_of_nonneg_right hsub (by positivity)
      _ = 1 / 8 := by have hB_ne : B_big ≠ 0 := hden_pos.ne'; field_simp [hB_ne]
  have hpoly : ‖c₀‖ ^ 3 + ‖c₀‖ * D₀ + D₀ ^ 2 ≤ 3 * critStepEps := by
    have h1 : ‖c₀‖ ≤ 1 := hc₀.trans heps_le1
    have h2 : D₀ ≤ 1 := hD₀.trans heps_le1
    nlinarith [norm_nonneg c₀, sq_nonneg ‖c₀‖, hD₀_nn, sq_nonneg D₀]
  have hG_bd : critBlockPeriod * G_full ≤ 3 / 8 := by
    rw [hG_def]
    calc critBlockPeriod * (300 * (critBootM + 1) ^ 2 * (‖c₀‖ ^ 3 + ‖c₀‖ * D₀ + D₀ ^ 2))
        ≤ critBlockPeriod * (300 * (critBootM + 1) ^ 2 * (3 * critStepEps)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpoly (by positivity)) hP.le
      _ = 3 * ((critBlockPeriod * 300 * (critBootM + 1) ^ 2) * critStepEps) := by ring
      _ ≤ 3 * (1 / 8) := by linarith
      _ = 3 / 8 := by ring
  have htri : ‖c₁‖ ≤ ‖c₀‖ + ‖c₁ - c₀‖ := by
    simpa only [add_sub_cancel] using norm_add_le c₀ (c₁ - c₀)
  exact ⟨hG_bd, by linarith [hc₀.trans critStepEps_le_40]⟩

end SingleBlockStepHelpers

end Papers.arxiv_2606_20685
