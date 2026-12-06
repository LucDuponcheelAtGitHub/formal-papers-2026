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

public import Papers.arxiv_2606_20685.CriticalSingleBlock

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Single-Block Remainder Contraction and Cubic Normal-Form Update at $\delta = \pi/2$

Completes the single-block renormalization step on $[t_0 - \pi/2, t_0 + T_0]$ for solutions of
$\dot{v}(t) = -v(t - \pi/2) + \mathrm{critNonlin}(v(t - \pi/2))$:

1. `critRemCurve_nextBlock_contract`: $1/4$-contraction of the shifted remainder
   $D_1 \le \frac{1}{4} D_0 + C_D (A_0^3 + D_0^2)$.
2. `critRemCurve_cubic_update`: cubic normal-form amplitude update
   $c_1 - c_0 = T_0 \beta_{21} c_0 |c_0|^2 + R_c$.
3. `critRemCurve_singleBlock`: bundled single-block bootstrap, remainder contraction, and cubic
   amplitude update.

## Main declarations

* `Papers.arxiv_2606_20685.critRemCurve_singleBlock`.

## Source correspondence

* Supports the formal disproof analysis of `\label{thm:common-delay-spectral}`
  (`4_delayed.tex:1673-1704`).

## Formalization notes

* See `Papers/arxiv_2606_20685/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2606_20685

open Complex Filter MeasureTheory Metric Set Topology

section SingleBlockContraction

private lemma critW_shift_decay_bound {v : ℝ → ℝ} {t₀ s D₀ G_full : ℝ}
    (hs : s ∈ Icc (t₀ + critBlockPeriod - critDelay) (t₀ + critBlockPeriod))
    (hD₀_nn : 0 ≤ D₀) (hG_full_nn : 0 ≤ G_full)
    (hv_cont : ContinuousOn v (Icc (t₀ - critDelay) (t₀ + critBlockPeriod)))
    (hv_deriv : ∀ t ∈ Icc t₀ (t₀ + critBlockPeriod),
      HasDerivWithinAt v (-v (t - critDelay) + critNonlin (v (t - critDelay)))
        (Icc t₀ (t₀ + critBlockPeriod)) t)
    (hrem₀ : ∀ r ∈ Icc (t₀ - critDelay) t₀, |critRemCurve v t₀ r| ≤ D₀)
    (hgtilde_bd : ∀ t ∈ Icc t₀ (t₀ + critBlockPeriod),
      |critNonlin (v (t - critDelay)) -
        critQuad (critMode (critAlpha * critZ v t₀) (t - critDelay))| ≤ G_full) :
    let c₀ : ℂ := critAlpha * critZ v t₀
    let vtilde : ℝ → ℝ := fun r ↦ v r - critQuadCorr c₀ r
    |critW vtilde s| ≤ (1 / 8 : ℝ) * D₀ + (4 * critDecayK) * G_full := by
  intro c₀ vtilde
  let t₁ : ℝ := t₀ + critBlockPeriod
  let gtilde : ℝ → ℝ := fun t ↦
    critNonlin (v (t - critDelay)) - critQuad (critMode c₀ (t - critDelay))
  let τ : ℝ := s - t₀
  have hs_eq : t₀ + τ = s := by dsimp [τ]; ring
  have hτ_lo : critBlockPeriod - critDelay ≤ τ := by dsimp [τ]; linarith [hs.1]
  have hτ_hi : τ ≤ critBlockPeriod := by dsimp [τ]; linarith [hs.2]
  have hτ_del : critDelay ≤ τ := critDelay_lt_critBlockPeriod_sub.trans hτ_lo
  have hτ_nn : 0 ≤ τ := critDelay_pos.le.trans hτ_del
  obtain ⟨hvtilde_deriv, _⟩ := hasDerivWithinAt_vtilde_and_rem hv_deriv
  have hv_til_cont : ContinuousOn vtilde (Icc (t₀ - critDelay) t₁) :=
    hv_cont.sub (continuous_critQuadCorr c₀).continuousOn
  have hg_cont := continuousOn_gtilde hv_cont c₀
  let g_ext : ℝ → ℝ := fun t ↦ gtilde (min t t₁)
  have hg_ext_eq : ∀ t ∈ Icc t₀ t₁, g_ext t = gtilde t := fun t ht ↦ by
    dsimp [g_ext]; rw [min_eq_left ht.2]
  have hg_ext_cont : ContinuousOn g_ext (Ici t₀) := by
    have hmaps : MapsTo (fun t : ℝ ↦ min t t₁) (Ici t₀) (Icc t₀ t₁) := fun t ht ↦
      ⟨le_min (mem_Ici.mp ht) (by linarith [critBlockPeriod_pos]), min_le_right _ _⟩
    exact hg_cont.comp ((continuous_id.min continuous_const).continuousOn) hmaps
  have hW_eq := critW_shift_eq (v := vtilde) (g := g_ext) (t₀ := t₀) (T := critBlockPeriod)
    (τ := τ) hτ_del hτ_hi hv_til_cont hg_ext_cont fun t ht ↦
      (hvtilde_deriv t ht).congr_deriv (by rw [hg_ext_eq t ht])
  dsimp only at hW_eq
  rw [hs_eq] at hW_eq
  have hW0_abs : |critW vtilde t₀| ≤ D₀ := by
    have h0 := critRemCurve_self (v := v) (t₀ := t₀)
      (hv_cont.mono (Icc_subset_Icc_right (by linarith [critBlockPeriod_pos])))
    have h0' : critRemCurve v t₀ t₀ = critW vtilde t₀ := h0
    rw [← h0']; exact hrem₀ t₀ ⟨by linarith [critDelay_pos], le_rfl⟩
  have hh0_abs : ∀ r ∈ Icc 0 critDelay,
      |vtilde (t₀ + (r - critDelay)) - critMode (critAlpha * critZ vtilde t₀)
        (t₀ + (r - critDelay))| ≤ D₀ := fun r hr ↦ by
    have hi := critRemCurve_eq_shift_init (v := v) (t₀ := t₀) (s := t₀ + (r - critDelay))
      (hv_cont.mono (Icc_subset_Icc_right (by linarith [critBlockPeriod_pos])))
    have hrew : vtilde (t₀ + (r - critDelay)) -
        critMode (critAlpha * critZ vtilde t₀) (t₀ + (r - critDelay)) =
        critRemCurve v t₀ (t₀ + (r - critDelay)) := hi
    rw [hrew]; exact hrem₀ _ ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have htail_exp : Real.exp (-τ / 4) ≤ Real.exp (-(critBlockPeriod - Real.pi) / 4) :=
    Real.exp_le_exp.mpr (by rw [critDelay_def] at hτ_lo; linarith [Real.pi_pos])
  have hT1 : |critTildeY τ * critW vtilde t₀| ≤
      (critDecayK * Real.exp (-(critBlockPeriod - Real.pi) / 4)) * D₀ := by
    rw [abs_mul]
    exact mul_le_mul ((abs_critTildeY_le_exp hτ_nn).trans
      (mul_le_mul_of_nonneg_left htail_exp critDecayK_nonneg)) hW0_abs (abs_nonneg _)
      (mul_nonneg critDecayK_nonneg (Real.exp_pos _).le)
  have hT2 : |∫ r in (0 : ℝ)..critDelay, critTildeY (τ - r) *
      (-(vtilde (t₀ + (r - critDelay)) -
        critMode (critAlpha * critZ vtilde t₀) (t₀ + (r - critDelay))))| ≤
      (2 * critDecayK * Real.exp (-(critBlockPeriod - Real.pi) / 4)) * D₀ := by
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ))
      (b := critDelay)
      (f := fun r : ℝ ↦ critTildeY (τ - r) *
        (-(vtilde (t₀ + (r - critDelay)) -
          critMode (critAlpha * critZ vtilde t₀) (t₀ + (r - critDelay)))))
      (C := (critDecayK * Real.exp (-(critBlockPeriod - Real.pi) / 4)) * D₀)
      fun r hr ↦ by
        rw [uIoc_of_le critDelay_pos.le] at hr
        rw [Real.norm_eq_abs, abs_mul, abs_neg]
        have hdel_exp : Real.exp (-(τ - r) / 4) ≤ Real.exp (-(critBlockPeriod - Real.pi) / 4) :=
          Real.exp_le_exp.mpr (by rw [critDelay_def] at hτ_lo hr; linarith [hr.2])
        exact mul_le_mul ((abs_critTildeY_le_exp (by linarith [hr.2, hτ_del])).trans
          (mul_le_mul_of_nonneg_left hdel_exp critDecayK_nonneg))
          (hh0_abs r ⟨hr.1.le, hr.2⟩) (abs_nonneg _)
          (mul_nonneg critDecayK_nonneg (Real.exp_pos _).le)
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos critDelay_pos] at hint
    have hdel_le : critDelay ≤ 2 := by rw [critDelay_def]; linarith [Real.pi_lt_four]
    have hK_nn := critDecayK_nonneg
    have hexp_pos := (Real.exp_pos (-(critBlockPeriod - Real.pi) / 4)).le
    calc |∫ r in (0 : ℝ)..critDelay, _|
        ≤ (critDecayK * Real.exp (-(critBlockPeriod - Real.pi) / 4) * D₀) * critDelay := hint
      _ ≤ (critDecayK * Real.exp (-(critBlockPeriod - Real.pi) / 4) * D₀) * 2 :=
          mul_le_mul_of_nonneg_left hdel_le (by positivity)
      _ = (2 * critDecayK * Real.exp (-(critBlockPeriod - Real.pi) / 4)) * D₀ := by ring
  have hT3 : |∫ r in (0 : ℝ)..τ, critTildeY (τ - r) * g_ext (t₀ + r)| ≤
      (4 * critDecayK) * G_full :=
    abs_integral_critTildeY_mul_le hτ_nn hG_full_nn
      (hg_ext_cont.comp (Continuous.continuousOn (by fun_prop)) fun r hr ↦ by simpa using hr.1)
      fun r hr ↦ by
        rw [hg_ext_eq (t₀ + r) ⟨by linarith [hr.1], by linarith [hr.2, hτ_hi]⟩]
        exact hgtilde_bd (t₀ + r) ⟨by linarith [hr.1], by linarith [hr.2, hτ_hi]⟩
  have htri : |critW vtilde s| ≤ |critTildeY τ * critW vtilde t₀| +
      |∫ r in (0 : ℝ)..critDelay, critTildeY (τ - r) *
        (-(vtilde (t₀ + (r - critDelay)) -
          critMode (critAlpha * critZ vtilde t₀) (t₀ + (r - critDelay))))| +
      |∫ r in (0 : ℝ)..τ, critTildeY (τ - r) * g_ext (t₀ + r)| := by
    rw [hW_eq]; exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  have hcon := mul_le_mul_of_nonneg_right critDecay_contract hD₀_nn
  linarith

private lemma critRemCurve_nextBlock_contract {v : ℝ → ℝ} {t₀ D₀ : ℝ}
    (hv_cont : ContinuousOn v (Icc (t₀ - critDelay) (t₀ + critBlockPeriod)))
    (hv_deriv : ∀ t ∈ Icc t₀ (t₀ + critBlockPeriod),
      HasDerivWithinAt v (-v (t - critDelay) + critNonlin (v (t - critDelay)))
        (Icc t₀ (t₀ + critBlockPeriod)) t)
    (hc₀ : ‖critAlpha * critZ v t₀‖ ≤ critStepEps)
    (hD₀_nn : 0 ≤ D₀) (hD₀ : D₀ ≤ critStepEps)
    (hrem₀ : ∀ s ∈ Icc (t₀ - critDelay) t₀, |critRemCurve v t₀ s| ≤ D₀)
    (hboot : ∀ t ∈ Icc t₀ (t₀ + critBlockPeriod),
      |critRemCurve v t₀ t| ≤ critBootM * (D₀ + ‖critAlpha * critZ v t₀‖ ^ 3)) :
    ∀ s ∈ Icc (t₀ + critBlockPeriod - critDelay) (t₀ + critBlockPeriod),
      |critRemCurve v (t₀ + critBlockPeriod) s| ≤
        (1 / 4 : ℝ) * D₀ + critNextRemC * (‖critAlpha * critZ v t₀‖ ^ 3 + D₀ ^ 2) := by
  let c₀ : ℂ := critAlpha * critZ v t₀
  let t₁ : ℝ := t₀ + critBlockPeriod
  let c₁ : ℂ := critAlpha * critZ v t₁
  let vtilde : ℝ → ℝ := fun r ↦ v r - critQuadCorr c₀ r
  let gtilde : ℝ → ℝ := fun t ↦
    critNonlin (v (t - critDelay)) - critQuad (critMode c₀ (t - critDelay))
  let G_full : ℝ := 300 * (critBootM + 1) ^ 2 * (‖c₀‖ ^ 3 + ‖c₀‖ * D₀ + D₀ ^ 2)
  have hG_full_nn : 0 ≤ G_full := by positivity
  have hgtilde_bd := critTildeForcing_singleBlock_bound hc₀ hD₀_nn hD₀ hrem₀ hboot
  obtain ⟨hZ_seg, hc₁_sub_c₀⟩ := critZ_singleBlock_sub_eq_integral hv_cont hv_deriv
  have hZ_norm_seg : ∀ a b : ℝ, t₀ ≤ a → a ≤ b → b ≤ t₁ →
      ‖critAlpha * (critZ vtilde a - critZ vtilde b)‖ ≤ (b - a) * G_full :=
    fun a b ha hab hb ↦ by
      rw [← norm_neg, ← mul_neg, neg_sub, hZ_seg a b ha hab hb, norm_mul]
      have hint_bd : ‖∫ s in a..b, Complex.exp (-Complex.I * (s : ℂ)) * (gtilde s : ℂ)‖ ≤
          G_full * (b - a) := by
        have h0 := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
          (f := fun s : ℝ ↦ Complex.exp (-Complex.I * (s : ℂ)) * (gtilde s : ℂ)) (C := G_full)
          fun s hs ↦ by
            rw [uIoc_of_le hab] at hs
            rw [norm_mul, Complex.norm_exp, show (-Complex.I * (s : ℂ)).re = 0 by simp,
              Real.exp_zero, one_mul, Complex.norm_real, Real.norm_eq_abs]
            exact hgtilde_bd s ⟨ha.trans hs.1.le, hs.2.trans hb⟩
        rwa [abs_of_nonneg (sub_nonneg.mpr hab)] at h0
      calc ‖critAlpha‖ * ‖∫ s in a..b, _‖
          ≤ 1 * (G_full * (b - a)) := mul_le_mul norm_critAlpha_le hint_bd (norm_nonneg _)
            zero_le_one
        _ = (b - a) * G_full := by ring
  have hc₁_diff_bd : ‖c₁ - c₀‖ ≤ critBlockPeriod * G_full := by
    have h0 := hZ_norm_seg t₀ t₁ le_rfl (by linarith [critBlockPeriod_pos]) le_rfl
    have hc_eq : critAlpha * (critZ vtilde t₀ - critZ vtilde t₁) = -(c₁ - c₀) := by
      calc critAlpha * (critZ vtilde t₀ - critZ vtilde t₁)
          = -(critAlpha * (critZ vtilde t₁ - critZ vtilde t₀)) := by ring
        _ = -(c₁ - c₀) := by
            change -(critAlpha * (critZ vtilde (t₀ + critBlockPeriod) - critZ vtilde t₀)) = _
            rw [hc₁_sub_c₀, hZ_seg t₀ (t₀ + critBlockPeriod) le_rfl
              (by linarith [critBlockPeriod_pos]) le_rfl]
    rw [hc_eq, norm_neg, show t₁ - t₀ = critBlockPeriod by dsimp [t₁]; ring] at h0
    exact h0
  obtain ⟨_, hc_sum_le⟩ := norm_c0_add_c1_le_half hc₀ hD₀_nn hD₀ rfl hc₁_diff_bd
  intro s hs
  have hs_sub : Icc (s - critDelay) s ⊆ Icc (t₀ - critDelay) t₁ :=
    Icc_subset_Icc (by linarith [hs.1, critDelay_lt_critBlockPeriod_sub, critBlockPeriod_pos]) hs.2
  have ht₁_sub : Icc (t₁ - critDelay) t₁ ⊆ Icc (t₀ - critDelay) t₁ :=
    Icc_subset_Icc_left (by linarith [critBlockPeriod_pos])
  have hdiff := critRemCurve_eq_next_diff (v := v) (t₀ := t₀) (t₁ := t₁) (s := s)
    (hv_cont.mono hs_sub) (hv_cont.mono ht₁_sub)
  dsimp only at hdiff
  have hW_bd := critW_shift_decay_bound hs hD₀_nn hG_full_nn hv_cont hv_deriv hrem₀ hgtilde_bd
  dsimp only at hW_bd
  have hQ_diff : |critQuadCorr c₀ s - critQuadCorr c₁ s| ≤ critBlockPeriod * G_full := by
    have h1 := abs_critQuadCorr_sub_le c₀ c₁ s
    rw [norm_sub_rev c₀ c₁] at h1
    calc |critQuadCorr c₀ s - critQuadCorr c₁ s| ≤ 2 * (‖c₀‖ + ‖c₁‖) * ‖c₁ - c₀‖ := h1
      _ ≤ 2 * (1 / 2) * (critBlockPeriod * G_full) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hc_sum_le zero_le_two) hc₁_diff_bd
            (norm_nonneg _) (by positivity)
      _ = critBlockPeriod * G_full := by ring
  have hm_Z : |critMode (critAlpha * (critZ vtilde s - critZ vtilde t₁)) s| ≤ 4 * G_full := by
    have hs_ge : t₀ ≤ s := by
      linarith [critDelay_pos, critDelay_lt_critBlockPeriod_sub, hs.1]
    have hz := hZ_norm_seg s t₁ hs_ge hs.2 le_rfl
    have hlen : t₁ - s ≤ 2 := by
      have : t₁ - s ≤ critDelay := by linarith [hs.1]
      rw [critDelay_def] at this; linarith [Real.pi_lt_four]
    exact (abs_critMode_le _ _).trans (by linarith [hz.trans (mul_le_mul_of_nonneg_right hlen
      hG_full_nn)])
  have hm_eta : |critMode (critEta1 c₀ t₁ - critEta1 c₁ t₁) s| ≤
      6 * critBlockPeriod * G_full := by
    have h0 := norm_critEta1_sub_le c₀ c₁ t₁
    have h1 := abs_critMode_le (critEta1 c₀ t₁ - critEta1 c₁ t₁) s
    rw [norm_sub_rev c₀ c₁] at h0
    calc |critMode (critEta1 c₀ t₁ - critEta1 c₁ t₁) s|
        ≤ 2 * ‖critEta1 c₀ t₁ - critEta1 c₁ t₁‖ := h1
      _ ≤ 2 * (6 * (‖c₀‖ + ‖c₁‖) * ‖c₁ - c₀‖) := by linarith
      _ ≤ 2 * (6 * (1 / 2) * (critBlockPeriod * G_full)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hc_sum_le (by norm_num))
            hc₁_diff_bd (norm_nonneg _) (by positivity)) zero_le_two
      _ = 6 * critBlockPeriod * G_full := by ring
  have htri : |critRemCurve v t₁ s| ≤ |critW vtilde s| + |critQuadCorr c₀ s - critQuadCorr c₁ s| +
      |critMode (critAlpha * (critZ vtilde s - critZ vtilde t₁)) s| +
      |critMode (critEta1 c₀ t₁ - critEta1 c₁ t₁) s| := by
    rw [hdiff]
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
  have hsum_bd : |critRemCurve v t₁ s| ≤
      (1 / 8 : ℝ) * D₀ + (4 * critDecayK + 7 * critBlockPeriod + 4) * G_full := by linarith
  have hK := critDecayK_nonneg
  have hP := critBlockPeriod_pos
  let C_sum : ℝ := (4 * critDecayK + 7 * critBlockPeriod + 4) * 300 * (critBootM + 1) ^ 2
  have hC_nn : 0 ≤ C_sum := by dsimp [C_sum]; positivity
  have hC_le : C_sum ≤ critNextRemC := by
    have h4 : 4 * critDecayK + 7 * critBlockPeriod + 4 ≤
        (4 * critDecayK + 6) + (28 * critBlockPeriod + 14) := by linarith
    have hmul : C_sum ≤ ((4 * critDecayK + 6) + (28 * critBlockPeriod + 14)) *
        (300 * (critBootM + 1) ^ 2) := by
      dsimp [C_sum]
      rw [mul_assoc (4 * critDecayK + 7 * critBlockPeriod + 4) 300 _]
      exact mul_le_mul_of_nonneg_right h4 (by positivity)
    rw [critNextRemC_def]
    linarith [hmul]
  have hlin_bd : C_sum * ‖c₀‖ * D₀ ≤ (1 / 8 : ℝ) * D₀ := by
    have hε3 := critStepEps_le_branch3
    have hden_pos : 0 < critNextRemC := critNextRemC_pos
    have h_mul : C_sum * ‖c₀‖ ≤ 1 / 8 := by
      calc C_sum * ‖c₀‖
          ≤ C_sum * critStepEps := mul_le_mul_of_nonneg_left hc₀ hC_nn
        _ ≤ C_sum * (1 / (8 * critNextRemC)) :=
            mul_le_mul_of_nonneg_left (hε3.trans_eq (by rw [critNextRemC_def])) hC_nn
        _ = C_sum / (8 * critNextRemC) := mul_one_div _ _
        _ ≤ critNextRemC / (8 * critNextRemC) := div_le_div_of_nonneg_right hC_le (by positivity)
        _ = 1 / 8 := by field_simp [hden_pos.ne']
    exact (mul_le_mul_of_nonneg_right h_mul hD₀_nn).trans_eq (by ring)
  calc |critRemCurve v t₁ s|
      ≤ (1 / 8 : ℝ) * D₀ + (C_sum * ‖c₀‖ * D₀ + C_sum * (‖c₀‖ ^ 3 + D₀ ^ 2)) := by
        refine hsum_bd.trans_eq ?_; dsimp [G_full, C_sum]; ring
    _ ≤ (1 / 8 : ℝ) * D₀ + ((1 / 8 : ℝ) * D₀ + critNextRemC * (‖c₀‖ ^ 3 + D₀ ^ 2)) :=
        add_le_add le_rfl (add_le_add hlin_bd (mul_le_mul_of_nonneg_right hC_le (by positivity)))
    _ = (1 / 4 : ℝ) * D₀ + critNextRemC * (‖c₀‖ ^ 3 + D₀ ^ 2) := by ring

private lemma critRemCurve_cubic_update {v : ℝ → ℝ} {t₀ D₀ : ℝ}
    (hv_cont : ContinuousOn v (Icc (t₀ - critDelay) (t₀ + critBlockPeriod)))
    (hv_deriv : ∀ t ∈ Icc t₀ (t₀ + critBlockPeriod),
      HasDerivWithinAt v (-v (t - critDelay) + critNonlin (v (t - critDelay)))
        (Icc t₀ (t₀ + critBlockPeriod)) t)
    (hc₀ : ‖critAlpha * critZ v t₀‖ ≤ critStepEps)
    (hD₀_nn : 0 ≤ D₀) (hD₀ : D₀ ≤ critStepEps)
    (hrem₀ : ∀ s ∈ Icc (t₀ - critDelay) t₀, |critRemCurve v t₀ s| ≤ D₀)
    (hboot : ∀ t ∈ Icc t₀ (t₀ + critBlockPeriod),
      |critRemCurve v t₀ t| ≤ critBootM * (D₀ + ‖critAlpha * critZ v t₀‖ ^ 3)) :
    let c₀ : ℂ := critAlpha * critZ v t₀
    let c₁ : ℂ := critAlpha * critZ v (t₀ + critBlockPeriod)
    ‖c₁ - (c₀ + ((critBlockPeriod : ℝ) : ℂ) * critHopfCoeff * c₀ *
      ((Complex.normSq c₀ : ℝ) : ℂ))‖ ≤
      critResRemC * (‖c₀‖ ^ 4 + ‖c₀‖ * D₀ + D₀ ^ 2) := by
  intro c₀ c₁
  have hM := six_le_critBootM
  have heps_le1 : critStepEps ≤ 1 := critStepEps_le_40.trans (by norm_num)
  have hc₀_40 : ‖c₀‖ ≤ 1 / 40 := hc₀.trans critStepEps_le_40
  let B_full : ℝ := critBootM * (D₀ + ‖c₀‖ ^ 3)
  have hB_full_40 : B_full ≤ 1 / 40 := by
    have := critBootM_sum_le_40 hD₀ hc₀ (norm_nonneg _); linarith [critStepEps_pos]
  let gtilde : ℝ → ℝ := fun t ↦
    critNonlin (v (t - critDelay)) - critQuad (critMode c₀ (t - critDelay))
  let R₃ : ℝ → ℝ := fun t ↦
    -critMode c₀ (t - critDelay) * critQuadCorr c₀ (t - critDelay) -
      critMode c₀ (t - critDelay) * critMode (critEta1 c₀ t₀) (t - critDelay) +
      critCubic (critMode c₀ (t - critDelay))
  have hg_cont := continuousOn_gtilde hv_cont c₀
  obtain ⟨_, hc₁_sub_c₀⟩ := critZ_singleBlock_sub_eq_integral hv_cont hv_deriv
  have hres_int := integral_critResonantCubic c₀ (critEta1 c₀ t₀) critBlockPeriodNat t₀
  have hperC : ((critBlockPeriodNat : ℝ) : ℂ) * (2 * (Real.pi : ℂ)) =
      ((critBlockPeriod : ℝ) : ℂ) := by
    rw [critBlockPeriod_def]; push_cast; rfl
  rw [← critBlockPeriod_def, hperC] at hres_int
  have hdiff_int : c₁ - (c₀ + ((critBlockPeriod : ℝ) : ℂ) * critHopfCoeff * c₀ *
        ((Complex.normSq c₀ : ℝ) : ℂ)) =
      ∫ t in t₀..(t₀ + critBlockPeriod),
        critAlpha * Complex.exp (-Complex.I * (t : ℂ)) * ((gtilde t - R₃ t : ℝ) : ℂ) := by
    have hi1 : IntervalIntegrable (fun t : ℝ ↦
        critAlpha * Complex.exp (-Complex.I * (t : ℂ)) * (gtilde t : ℂ))
        volume t₀ (t₀ + critBlockPeriod) :=
      ((continuousOn_const.mul (Continuous.continuousOn (by fun_prop))).mul
        (Complex.continuous_ofReal.comp_continuousOn hg_cont)).intervalIntegrable_of_Icc
          (by linarith [critBlockPeriod_pos])
    have hi2 : IntervalIntegrable (fun t : ℝ ↦
        critAlpha * Complex.exp (-Complex.I * (t : ℂ)) * (R₃ t : ℂ))
        volume t₀ (t₀ + critBlockPeriod) := by
      have hc : Continuous (fun t : ℝ ↦
          critAlpha * Complex.exp (-Complex.I * (t : ℂ)) * (R₃ t : ℂ)) := by
        have hR3 : Continuous R₃ := by
          have heq : R₃ = fun t : ℝ ↦
              -(2 * (c₀ * Complex.exp (Complex.I * ((t - critDelay : ℝ) : ℂ))).re) *
                (-Complex.normSq c₀ + 2 * (critQ2 * c₀ ^ 2 *
                  Complex.exp (2 * Complex.I * ((t - critDelay : ℝ) : ℂ))).re) -
              (2 * (c₀ * Complex.exp (Complex.I * ((t - critDelay : ℝ) : ℂ))).re) *
                (2 * (critEta1 c₀ t₀ * Complex.exp (Complex.I *
                  ((t - critDelay : ℝ) : ℂ))).re) +
              -(1 / 6 : ℝ) * (2 * (c₀ * Complex.exp (Complex.I *
                ((t - critDelay : ℝ) : ℂ))).re) ^ 3 := by
            ext t; dsimp [R₃]; rw [critMode_def, critMode_def, critQuadCorr_def, critCubic_def]
          rw [heq]; fun_prop
        exact Continuous.mul (continuous_const.mul (by fun_prop))
          (Complex.continuous_ofReal.comp hR3)
      exact hc.intervalIntegrable _ _
    have heq_integrand : (fun t : ℝ ↦ critAlpha * Complex.exp (-Complex.I * (t : ℂ)) *
        ((gtilde t - R₃ t : ℝ) : ℂ)) = fun t : ℝ ↦
        critAlpha * Complex.exp (-Complex.I * (t : ℂ)) * (gtilde t : ℂ) -
          critAlpha * Complex.exp (-Complex.I * (t : ℂ)) * (R₃ t : ℂ) := by
      ext t; push_cast; ring
    have hcomm : critAlpha * (∫ t in t₀..(t₀ + critBlockPeriod),
          Complex.exp (-Complex.I * (t : ℂ)) * (gtilde t : ℂ)) =
        ∫ t in t₀..(t₀ + critBlockPeriod),
          critAlpha * Complex.exp (-Complex.I * (t : ℂ)) * (gtilde t : ℂ) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ by ring
    have hres_int' : (∫ t in t₀..(t₀ + critBlockPeriod),
        critAlpha * Complex.exp (-Complex.I * (t : ℂ)) * (R₃ t : ℂ)) =
        ((critBlockPeriod : ℝ) : ℂ) * critHopfCoeff * c₀ * ((Complex.normSq c₀ : ℝ) : ℂ) :=
      hres_int
    rw [heq_integrand, intervalIntegral.integral_sub hi1 hi2, hres_int', sub_add_eq_sub_sub,
      hc₁_sub_c₀, hcomm]
  rw [hdiff_int]
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := t₀)
    (b := t₀ + critBlockPeriod)
    (f := fun t : ℝ ↦ critAlpha * Complex.exp (-Complex.I * (t : ℂ)) *
      ((gtilde t - R₃ t : ℝ) : ℂ))
    (C := 2000 * (critBootM + 1) ^ 2 * (‖c₀‖ ^ 4 + ‖c₀‖ * D₀ + D₀ ^ 2)) fun t ht ↦ by
    rw [uIoc_of_le (by linarith [critBlockPeriod_pos])] at ht
    let u := t - critDelay
    have he_u : |critRemCurve v t₀ u| ≤ B_full := by
      by_cases hu0 : u ≤ t₀
      · have hBD : D₀ ≤ B_full := by dsimp [B_full]; nlinarith [pow_nonneg (norm_nonneg c₀) 3]
        exact (hrem₀ u ⟨by linarith [ht.1], hu0⟩).trans hBD
      · exact hboot u ⟨(not_le.mp hu0).le, by linarith [ht.2, critDelay_pos]⟩
    have hpt := abs_critTildeForcing_sub_cubic_le (v := v) (t₀ := t₀) (s := u)
      hc₀_40 (he_u.trans hB_full_40)
    have hc1 : ‖c₀‖ ≤ 1 := hc₀.trans heps_le1
    have h1 : ‖c₀‖ * |critRemCurve v t₀ u| ≤ critBootM * (‖c₀‖ * D₀ + ‖c₀‖ ^ 4) := by
      calc ‖c₀‖ * |critRemCurve v t₀ u|
          ≤ ‖c₀‖ * (critBootM * (D₀ + ‖c₀‖ ^ 3)) := mul_le_mul_of_nonneg_left he_u (norm_nonneg _)
        _ = critBootM * (‖c₀‖ * D₀ + ‖c₀‖ ^ 4) := by ring
    have h2 : |critRemCurve v t₀ u| ^ 2 ≤ 2 * critBootM ^ 2 * (D₀ ^ 2 + ‖c₀‖ ^ 4) := by
      have hsq : |critRemCurve v t₀ u| ^ 2 ≤ B_full ^ 2 := pow_le_pow_left₀ (abs_nonneg _) he_u 2
      have hb2 : B_full ^ 2 ≤ 2 * critBootM ^ 2 * (D₀ ^ 2 + (‖c₀‖ ^ 3) ^ 2) := by
        dsimp [B_full]; nlinarith [sq_nonneg (D₀ - ‖c₀‖ ^ 3)]
      have hc64 : (‖c₀‖ ^ 3) ^ 2 ≤ ‖c₀‖ ^ 4 := by
        have : ‖c₀‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg c₀]
        calc (‖c₀‖ ^ 3) ^ 2 = ‖c₀‖ ^ 2 * ‖c₀‖ ^ 4 := by ring
          _ ≤ 1 * ‖c₀‖ ^ 4 := mul_le_mul_of_nonneg_right this (pow_nonneg (norm_nonneg _) 4)
          _ = ‖c₀‖ ^ 4 := one_mul _
      calc |critRemCurve v t₀ u| ^ 2 ≤ 2 * critBootM ^ 2 * (D₀ ^ 2 + (‖c₀‖ ^ 3) ^ 2) :=
            hsq.trans hb2
        _ ≤ 2 * critBootM ^ 2 * (D₀ ^ 2 + ‖c₀‖ ^ 4) :=
            mul_le_mul_of_nonneg_left (add_le_add le_rfl hc64) (by positivity)
    have hsub_le : |gtilde t - R₃ t| ≤
        2000 * (critBootM + 1) ^ 2 * (‖c₀‖ ^ 4 + ‖c₀‖ * D₀ + D₀ ^ 2) := by
      have hcoef1 : 1 + critBootM + 2 * critBootM ^ 2 ≤ 2 * (critBootM + 1) ^ 2 := by nlinarith
      have hcoef2 : critBootM ≤ 2 * (critBootM + 1) ^ 2 := by nlinarith
      have hcoef3 : 2 * critBootM ^ 2 ≤ 2 * (critBootM + 1) ^ 2 := by nlinarith
      calc |gtilde t - R₃ t|
          ≤ 1000 * (‖c₀‖ ^ 4 + ‖c₀‖ * |critRemCurve v t₀ u| + |critRemCurve v t₀ u| ^ 2) := hpt
        _ ≤ 1000 * (‖c₀‖ ^ 4 + critBootM * (‖c₀‖ * D₀ + ‖c₀‖ ^ 4) +
              2 * critBootM ^ 2 * (D₀ ^ 2 + ‖c₀‖ ^ 4)) := by linarith
        _ = 1000 * ((1 + critBootM + 2 * critBootM ^ 2) * ‖c₀‖ ^ 4 +
              critBootM * (‖c₀‖ * D₀) + 2 * critBootM ^ 2 * D₀ ^ 2) := by ring
        _ ≤ 1000 * (2 * (critBootM + 1) ^ 2 * ‖c₀‖ ^ 4 +
              2 * (critBootM + 1) ^ 2 * (‖c₀‖ * D₀) + 2 * (critBootM + 1) ^ 2 * D₀ ^ 2) := by
            refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add ?_ ?_) ?_) (by norm_num)
            · exact mul_le_mul_of_nonneg_right hcoef1 (pow_nonneg (norm_nonneg _) 4)
            · exact mul_le_mul_of_nonneg_right hcoef2 (mul_nonneg (norm_nonneg _) hD₀_nn)
            · exact mul_le_mul_of_nonneg_right hcoef3 (sq_nonneg _)
        _ = 2000 * (critBootM + 1) ^ 2 * (‖c₀‖ ^ 4 + ‖c₀‖ * D₀ + D₀ ^ 2) := by ring
    rw [norm_mul, norm_mul, Complex.norm_exp, show (-Complex.I * (t : ℂ)).re = 0 by simp,
      Real.exp_zero, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (abs_nonneg _) norm_critAlpha_le).trans hsub_le
  rw [add_sub_cancel_left, abs_of_pos critBlockPeriod_pos] at hbd
  exact hbd.trans_eq (by rw [critResRemC_def]; ring)

/-- **Single-block normal-form bootstrap and contraction** on $[t_0 - \pi/2, t_0 + T_0]$ for
$\dot{v}(t) = -v(t - \pi/2) + \mathrm{critNonlin}(v(t - \pi/2))$: proves the interior remainder
bound $|e_0(t)| \le M_{\mathrm{boot}}(D_0 + A_0^3)$, the $1/4$-contracted shifted remainder bound
$D_1 \le \frac{1}{4} D_0 + C_D(A_0^3 + D_0^2)$, and the cubic normal-form amplitude update
$c_1 - c_0 = T_0 \beta_{21} c_0 |c_0|^2 + R_c$. -/
theorem critRemCurve_singleBlock {v : ℝ → ℝ} {t₀ D₀ : ℝ}
    (hv_cont : ContinuousOn v (Icc (t₀ - critDelay) (t₀ + critBlockPeriod)))
    (hv_deriv : ∀ t ∈ Icc t₀ (t₀ + critBlockPeriod),
      HasDerivWithinAt v (-v (t - critDelay) + critNonlin (v (t - critDelay)))
        (Icc t₀ (t₀ + critBlockPeriod)) t)
    (hc₀ : ‖critAlpha * critZ v t₀‖ ≤ critStepEps)
    (hD₀_nn : 0 ≤ D₀) (hD₀ : D₀ ≤ critStepEps)
    (hrem₀ : ∀ s ∈ Icc (t₀ - critDelay) t₀, |critRemCurve v t₀ s| ≤ D₀) :
    let c₀ : ℂ := critAlpha * critZ v t₀
    let c₁ : ℂ := critAlpha * critZ v (t₀ + critBlockPeriod)
    (∀ t ∈ Icc t₀ (t₀ + critBlockPeriod),
      |critRemCurve v t₀ t| ≤ critBootM * (D₀ + ‖c₀‖ ^ 3)) ∧
    (∀ s ∈ Icc (t₀ + critBlockPeriod - critDelay) (t₀ + critBlockPeriod),
      |critRemCurve v (t₀ + critBlockPeriod) s| ≤
        (1 / 4 : ℝ) * D₀ + critNextRemC * (‖c₀‖ ^ 3 + D₀ ^ 2)) ∧
    ‖c₁ - (c₀ + ((critBlockPeriod : ℝ) : ℂ) * critHopfCoeff * c₀ *
      ((Complex.normSq c₀ : ℝ) : ℂ))‖ ≤
      critResRemC * (‖c₀‖ ^ 4 + ‖c₀‖ * D₀ + D₀ ^ 2) := by
  have hboot := critRemCurve_interior_boot hv_cont hv_deriv hc₀ hD₀_nn hD₀ hrem₀
  exact ⟨hboot,
    critRemCurve_nextBlock_contract hv_cont hv_deriv hc₀ hD₀_nn hD₀ hrem₀ hboot,
    critRemCurve_cubic_update hv_cont hv_deriv hc₀ hD₀_nn hD₀ hrem₀ hboot⟩

end SingleBlockContraction

end Papers.arxiv_2606_20685
