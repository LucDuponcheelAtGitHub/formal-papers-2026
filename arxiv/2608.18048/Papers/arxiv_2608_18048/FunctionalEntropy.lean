module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pravesh K. Kothari, Andrew D. Lin, "An
   Approximate Cauchy-Schwarz Inequality and Improved Bounds for Sherali-Adams Refutation of
   Semirandom CSPs", arXiv:2608.18048v1, https://arxiv.org/abs/2608.18048. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.MeasureTheory.Integral.Entropy
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Auxiliary Functional Entropy Inequalities on Probability and Product Spaces

This module provides the bounded functional entropy inequalities (Donsker–Varadhan variational
bound, nonnegativity, product-measure convexity, and slice integrability on finite products)
used in `Papers.arxiv_2608_18048.ReadKChernoff` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2608_18048.integrable_of_nonneg_le`
* `Papers.arxiv_2608_18048.entropy_const_prob`
* `Papers.arxiv_2608_18048.integral_mul_sub_mul_log_integral_exp_le_entropy`
* `Papers.arxiv_2608_18048.entropy_nonneg_prob`
* `Papers.arxiv_2608_18048.entropy_integral_prod_le_of_bdd`
* `Papers.arxiv_2608_18048.integrable_entropy_update_pi_of_bdd`
-/

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped Topology

namespace Papers.arxiv_2608_18048

/-- Bounded measurable non-negative functions on a probability space are integrable. -/
lemma integrable_of_nonneg_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {g : Ω → ℝ} {M : ℝ} (hg : Measurable g) (hg0 : ∀ ω, 0 ≤ g ω)
    (hgM : ∀ ω, g ω ≤ M) : Integrable g P :=
  Integrable.of_mem_Icc 0 M hg.aemeasurable (Eventually.of_forall fun ω ↦ ⟨hg0 ω, hgM ω⟩)

/-- Uniform bound on `|u * log u|` for `u ∈ [0, M]`. -/
lemma abs_mul_log_le_of_nonneg_le {u M : ℝ} (hu0 : 0 ≤ u) (huM : u ≤ M) :
    |u * Real.log u| ≤ 1 + max M 0 * |Real.log (max M 1)| := by
  have hterm_nn : 0 ≤ max M 0 * |Real.log (max M 1)| := mul_nonneg (le_max_right M 0) (abs_nonneg _)
  rcases hu0.eq_or_lt with rfl | hu_pos
  · simp; linarith
  · rcases le_or_gt u 1 with hu1 | hu1
    · rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hu_pos.le (Real.log_nonpos hu_pos.le hu1))]
      linarith [Real.self_sub_one_le_mul_log hu_pos.le]
    · have hlog_nn : 0 ≤ Real.log u := Real.log_nonneg hu1.le
      have hlog_le : Real.log u ≤ |Real.log (max M 1)| :=
        (Real.log_le_log hu_pos (huM.trans (le_max_left M 1))).trans (le_abs_self _)
      rw [abs_of_nonneg (mul_nonneg hu_pos.le hlog_nn)]
      linarith [mul_le_mul (huM.trans (le_max_left M 0)) hlog_le hlog_nn (le_max_right M 0)]

/-- Bounded measurable non-negative functions `g` have integrable `g * log g` on a probability
space. -/
lemma integrable_mul_log_of_nonneg_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {g : Ω → ℝ} {M : ℝ} (hg : Measurable g) (hg0 : ∀ ω, 0 ≤ g ω)
    (hgM : ∀ ω, g ω ≤ M) : Integrable (fun ω ↦ g ω * Real.log (g ω)) P :=
  (integrable_const (1 + max M 0 * |Real.log (max M 1)|)).mono'
    (continuous_mul_log.measurable.comp hg).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]; exact abs_mul_log_le_of_nonneg_le (hg0 ω) (hgM ω))

/-- Functional entropy of a constant vanishes on a probability space. -/
lemma entropy_const_prob {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (c : ℝ) : P.entropy (fun _ ↦ c) = 0 := by
  rw [Measure.entropy_def]; simp

private lemma mul_log_sub_mul_log_le_sub {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    a * (Real.log b - Real.log a) ≤ b - a := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · simp [hb.le]
  · rw [← Real.log_div hb.ne' ha_pos.ne']
    have hlog := Real.log_le_sub_one_of_pos (div_pos hb ha_pos)
    have hmul := mul_le_mul_of_nonneg_left hlog ha_pos.le
    have hEq : a * (b / a - 1) = b - a := by field_simp [ha_pos.ne']
    linarith

private lemma integral_exp_pos_prob {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {u : Ω → ℝ} (hexp : Integrable (fun ω ↦ Real.exp (u ω)) P) :
    0 < ∫ ω, Real.exp (u ω) ∂P :=
  integral_pos_iff_support_of_nonneg (fun _ ↦ (Real.exp_pos _).le) hexp |>.mpr <| by
    have hsup : Function.support (fun ω ↦ Real.exp (u ω)) = Set.univ :=
      Set.eq_univ_of_forall fun ω ↦ (Real.exp_pos _).ne'
    rw [hsup, measure_univ]; exact zero_lt_one

/-- Donsker–Varadhan variational inequality for `Measure.entropy` on a probability space. -/
lemma integral_mul_sub_mul_log_integral_exp_le_entropy {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {g u : Ω → ℝ}
    (hg0 : ∀ᵐ ω ∂P, 0 ≤ g ω) (hg : Integrable g P)
    (hglog : Integrable (fun ω ↦ g ω * Real.log (g ω)) P)
    (hgu : Integrable (fun ω ↦ g ω * u ω) P)
    (hexp : Integrable (fun ω ↦ Real.exp (u ω)) P) :
    (∫ ω, g ω * u ω ∂P) - (∫ ω, g ω ∂P) * Real.log (∫ ω, Real.exp (u ω) ∂P) ≤ P.entropy g := by
  set I : ℝ := ∫ ω, g ω ∂P
  set Z : ℝ := ∫ ω, Real.exp (u ω) ∂P
  have hZ_pos : 0 < Z := integral_exp_pos_prob hexp
  have hI_nn : 0 ≤ I := integral_nonneg_of_ae hg0
  rcases hI_nn.eq_or_lt with hI0 | hI_pos
  · have hg_zero : g =ᵐ[P] 0 := (integral_eq_zero_iff_of_nonneg_ae hg0 hg).mp hI0.symm
    have hgu0 : (fun ω ↦ g ω * u ω) =ᵐ[P] 0 := hg_zero.mono fun ω hω ↦ by simp [hω]
    have hglog0 : (fun ω ↦ g ω * Real.log (g ω)) =ᵐ[P] 0 :=
      hg_zero.mono fun ω hω ↦ by simp [hω]
    rw [Measure.entropy_def, integral_congr_ae hgu0, integral_congr_ae hglog0,
      integral_congr_ae hg_zero, ← hI0]
    simp
  · have hpt : ∀ᵐ ω ∂P,
        g ω * u ω - Real.log Z * g ω + Real.log I * g ω - g ω * Real.log (g ω) ≤
          (I / Z) * Real.exp (u ω) - g ω := by
      filter_upwards [hg0] with ω hω
      have hb_pos : 0 < (I / Z) * Real.exp (u ω) :=
        mul_pos (div_pos hI_pos hZ_pos) (Real.exp_pos _)
      have hlogb : Real.log ((I / Z) * Real.exp (u ω)) = Real.log I - Real.log Z + u ω := by
        rw [Real.log_mul (div_pos hI_pos hZ_pos).ne' (Real.exp_pos _).ne',
          Real.log_div hI_pos.ne' hZ_pos.ne', Real.log_exp]
      have hle := mul_log_sub_mul_log_le_sub hω hb_pos
      rw [hlogb] at hle; linarith
    have h1 : Integrable (fun ω ↦ g ω * u ω - Real.log Z * g ω) P :=
      hgu.sub (hg.const_mul (Real.log Z))
    have h2 : Integrable (fun ω ↦ g ω * u ω - Real.log Z * g ω + Real.log I * g ω) P :=
      h1.add (hg.const_mul (Real.log I))
    have hLHS_int : Integrable
        (fun ω ↦ g ω * u ω - Real.log Z * g ω + Real.log I * g ω - g ω * Real.log (g ω)) P :=
      h2.sub hglog
    have hRHS_int : Integrable (fun ω ↦ (I / Z) * Real.exp (u ω) - g ω) P :=
      (hexp.const_mul (I / Z)).sub hg
    have hint := integral_mono_ae hLHS_int hRHS_int hpt
    have hLHS_val : ∫ ω, (g ω * u ω - Real.log Z * g ω + Real.log I * g ω -
        g ω * Real.log (g ω)) ∂P =
        (∫ ω, g ω * u ω ∂P) - Real.log Z * I + Real.log I * I -
          ∫ ω, g ω * Real.log (g ω) ∂P := by
      rw [integral_sub h2 hglog, integral_add h1 (hg.const_mul (Real.log I)),
        integral_sub hgu (hg.const_mul (Real.log Z)), integral_const_mul, integral_const_mul]
    have hRHS_val : ∫ ω, ((I / Z) * Real.exp (u ω) - g ω) ∂P = 0 := by
      rw [integral_sub (hexp.const_mul (I / Z)) hg, integral_const_mul]
      change (I / Z) * Z - I = 0
      field_simp [hZ_pos.ne']; ring
    rw [hLHS_val, hRHS_val] at hint
    rw [Measure.entropy_def]; linarith

/-- Nonnegativity of `Measure.entropy` on a probability space. -/
lemma entropy_nonneg_prob {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {g : Ω → ℝ} (hg0 : ∀ᵐ ω ∂P, 0 ≤ g ω) (hg : Integrable g P)
    (hglog : Integrable (fun ω ↦ g ω * Real.log (g ω)) P) : 0 ≤ P.entropy g := by
  have h := integral_mul_sub_mul_log_integral_exp_le_entropy (u := fun _ ↦ 0) hg0 hg hglog
    (by simp) (by simp)
  simpa using h

/-- Convexity of `Measure.entropy` under marginalization of bounded observables on a product
probability space. -/
lemma entropy_integral_prod_le_of_bdd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {F : α × β → ℝ} {M : ℝ} (hF : Measurable F) (hF0 : ∀ p, 0 ≤ F p) (hFM : ∀ p, F p ≤ M) :
    μ.entropy (fun a ↦ ∫ b, F (a, b) ∂ν) ≤ ∫ b, μ.entropy (fun a ↦ F (a, b)) ∂ν := by
  let G : α → ℝ := fun a ↦ ∫ b, F (a, b) ∂ν
  let I : β → ℝ := fun b ↦ ∫ a, F (a, b) ∂μ
  have hG_meas : Measurable G := hF.stronglyMeasurable.integral_prod_right'.measurable
  have hI_meas : Measurable I := hF.stronglyMeasurable.integral_prod_left'.measurable
  have hG0 : ∀ a, 0 ≤ G a := fun a ↦ integral_nonneg fun b ↦ hF0 (a, b)
  have hI0 : ∀ b, 0 ≤ I b := fun b ↦ integral_nonneg fun a ↦ hF0 (a, b)
  have hGM : ∀ a, G a ≤ M := fun a ↦
    (integral_mono (integrable_of_nonneg_le (hF.comp (measurable_const.prodMk measurable_id))
      (fun b ↦ hF0 (a, b)) (fun b ↦ hFM (a, b))) (integrable_const M) fun b ↦ hFM (a, b)).trans_eq
      (by simp)
  have hIM : ∀ b, I b ≤ M := fun b ↦
    (integral_mono (integrable_of_nonneg_le (hF.comp (measurable_id.prodMk measurable_const))
      (fun a ↦ hF0 (a, b)) (fun a ↦ hFM (a, b))) (integrable_const M) fun a ↦ hFM (a, b)).trans_eq
      (by simp)
  set J : ℝ := ∫ a, G a ∂μ
  have hF_int : Integrable F (μ.prod ν) := integrable_of_nonneg_le hF hF0 hFM
  have hJ_eq : J = ∫ b, I b ∂ν := integral_integral_swap hF_int
  have hJ_nn : 0 ≤ J := integral_nonneg hG0
  have hFlog_int : Integrable (fun p ↦ F p * Real.log (F p)) (μ.prod ν) :=
    integrable_mul_log_of_nonneg_le hF hF0 hFM
  have hent_int : Integrable (fun b ↦ μ.entropy (fun a ↦ F (a, b))) ν := by
    have h1 : Integrable (fun b ↦ ∫ a, F (a, b) * Real.log (F (a, b)) ∂μ) ν :=
      hFlog_int.integral_prod_right
    have h2 : Integrable (fun b ↦ I b * Real.log (I b)) ν :=
      integrable_mul_log_of_nonneg_le hI_meas hI0 hIM
    have hsub : Integrable
        (fun b ↦ (∫ a, F (a, b) * Real.log (F (a, b)) ∂μ) - I b * Real.log (I b)) ν :=
      h1.sub h2
    simpa only [Measure.entropy_def] using hsub
  rcases hJ_nn.eq_or_lt with hJ0 | hJ_pos
  · have hG_zero : G =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg hG0
        (integrable_of_nonneg_le hG_meas hG0 hGM)).mp hJ0.symm
    have hI_zero : I =ᵐ[ν] 0 :=
      (integral_eq_zero_iff_of_nonneg hI0
        (integrable_of_nonneg_le hI_meas hI0 hIM)).mp (hJ_eq ▸ hJ0.symm)
    have hLHS0 : μ.entropy G = 0 := by
      have hGlog0 : (fun a ↦ G a * Real.log (G a)) =ᵐ[μ] 0 :=
        hG_zero.mono fun a ha ↦ by simp [ha]
      rw [Measure.entropy_def, integral_congr_ae hGlog0, integral_congr_ae hG_zero]; simp
    have hRHS0 : ∫ b, μ.entropy (fun a ↦ F (a, b)) ∂ν = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hI_zero] with b hb
      have hFb0 : (fun a ↦ F (a, b)) =ᵐ[μ] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun a ↦ hF0 (a, b))
          (integrable_of_nonneg_le (hF.comp (measurable_id.prodMk measurable_const))
            (fun a ↦ hF0 (a, b)) (fun a ↦ hFM (a, b)))).mp hb
      have hFblog0 : (fun a ↦ F (a, b) * Real.log (F (a, b))) =ᵐ[μ] 0 :=
        hFb0.mono fun a ha ↦ by simp [ha]
      rw [Measure.entropy_def, integral_congr_ae hFblog0, integral_congr_ae hFb0]; simp
    rw [hLHS0, hRHS0]
  · suffices hε : ∀ ε : ℝ, 0 < ε →
        (∫ a, G a * Real.log (G a + ε) ∂μ) - J * Real.log (J + ε) ≤
          ∫ b, μ.entropy (fun a ↦ F (a, b)) ∂ν by
      have hGlog_le : ∀ ε : ℝ, 0 < ε →
          (∫ a, G a * Real.log (G a) ∂μ) - J * Real.log (J + ε) ≤
            ∫ b, μ.entropy (fun a ↦ F (a, b)) ∂ν := fun ε hε_pos ↦ by
        have hmono : ∫ a, G a * Real.log (G a) ∂μ ≤ ∫ a, G a * Real.log (G a + ε) ∂μ := by
          refine integral_mono (integrable_mul_log_of_nonneg_le hG_meas hG0 hGM) ?_ fun a ↦ ?_
          · refine (integrable_const (max M 0 * (|Real.log ε| + |Real.log (max M 0 + ε)|))).mono'
              (Measurable.aestronglyMeasurable (by fun_prop))
              (Eventually.of_forall fun a ↦ ?_)
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hG0 a)]
            have hlog_lo : -|Real.log ε| ≤ Real.log (G a + ε) :=
              (neg_abs_le _).trans (Real.log_le_log hε_pos (by linarith [hG0 a]))
            have hlog_hi : Real.log (G a + ε) ≤ |Real.log (max M 0 + ε)| :=
              (Real.log_le_log (by linarith [hG0 a]) (by linarith [hGM a, le_max_left M 0])).trans
                (le_abs_self _)
            have habs_log : |Real.log (G a + ε)| ≤ |Real.log ε| + |Real.log (max M 0 + ε)| :=
              abs_le.mpr ⟨by linarith [abs_nonneg (Real.log (max M 0 + ε))],
                by linarith [abs_nonneg (Real.log ε)]⟩
            exact mul_le_mul ((hGM a).trans (le_max_left M 0)) habs_log (abs_nonneg _)
              (le_max_right M 0)
          · rcases (hG0 a).eq_or_lt with hGa0 | hGa_pos
            · simp [← hGa0]
            · exact mul_le_mul_of_nonneg_left
                (Real.log_le_log hGa_pos (by linarith)) (hG0 a)
        linarith [hε ε hε_pos]
      have htend : Tendsto (fun ε : ℝ ↦ (∫ a, G a * Real.log (G a) ∂μ) - J * Real.log (J + ε))
          (𝓝[>] 0) (𝓝 ((∫ a, G a * Real.log (G a) ∂μ) - J * Real.log J)) := by
        have hlog_t : Tendsto (fun ε : ℝ ↦ Real.log (J + ε)) (𝓝[>] 0) (𝓝 (Real.log J)) := by
          have hc : ContinuousAt (fun ε : ℝ ↦ Real.log (J + ε)) 0 :=
            (Real.continuousAt_log (by linarith : J + 0 ≠ 0)).comp
              (continuousAt_const.add continuousAt_id)
          simpa [add_zero] using hc.continuousWithinAt.tendsto
        exact tendsto_const_nhds.sub (tendsto_const_nhds.mul hlog_t)
      rw [Measure.entropy_def]
      exact le_of_tendsto htend (eventually_mem_nhdsWithin.mono fun ε hε_pos ↦ hGlog_le ε hε_pos)
    intro ε hε_pos
    have hlogG_bdd : ∀ a, |Real.log (G a + ε)| ≤ |Real.log ε| + |Real.log (max M 0 + ε)| :=
      fun a ↦ by
        have hlog_lo : -|Real.log ε| ≤ Real.log (G a + ε) :=
          (neg_abs_le _).trans (Real.log_le_log hε_pos (by linarith [hG0 a]))
        have hlog_hi : Real.log (G a + ε) ≤ |Real.log (max M 0 + ε)| :=
          (Real.log_le_log (by linarith [hG0 a]) (by linarith [hGM a, le_max_left M 0])).trans
            (le_abs_self _)
        exact abs_le.mpr ⟨by linarith [abs_nonneg (Real.log (max M 0 + ε))],
          by linarith [abs_nonneg (Real.log ε)]⟩
    have hFlogG_int : Integrable (fun p : α × β ↦ F p * Real.log (G p.1 + ε)) (μ.prod ν) := by
      refine (integrable_const (max M 0 * (|Real.log ε| + |Real.log (max M 0 + ε)|))).mono'
        (Measurable.aestronglyMeasurable (by fun_prop))
        (Eventually.of_forall fun p ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hF0 p)]
      exact mul_le_mul ((hFM p).trans (le_max_left M 0)) (hlogG_bdd p.1) (abs_nonneg _)
        (le_max_right M 0)
    have hslice_le : ∀ b : β,
        (∫ a, F (a, b) * Real.log (G a + ε) ∂μ) - I b * Real.log (J + ε) ≤
          μ.entropy (fun a ↦ F (a, b)) := fun b ↦ by
      have hFb_meas : Measurable (fun a ↦ F (a, b)) :=
        hF.comp (measurable_id.prodMk measurable_const)
      have hFb_int : Integrable (fun a ↦ F (a, b)) μ :=
        integrable_of_nonneg_le hFb_meas (fun a ↦ hF0 (a, b)) (fun a ↦ hFM (a, b))
      have hFblog_int : Integrable (fun a ↦ F (a, b) * Real.log (F (a, b))) μ :=
        integrable_mul_log_of_nonneg_le hFb_meas (fun a ↦ hF0 (a, b)) (fun a ↦ hFM (a, b))
      rcases (hI0 b).eq_or_lt with hIb0 | hIb_pos
      · have hFb0 : (fun a ↦ F (a, b)) =ᵐ[μ] 0 :=
          (integral_eq_zero_iff_of_nonneg (fun a ↦ hF0 (a, b)) hFb_int).mp
            hIb0.symm
        have hFblogG0 : (fun a ↦ F (a, b) * Real.log (G a + ε)) =ᵐ[μ] 0 :=
          hFb0.mono fun a ha ↦ by simp [ha]
        have hFblog0 : (fun a ↦ F (a, b) * Real.log (F (a, b))) =ᵐ[μ] 0 :=
          hFb0.mono fun a ha ↦ by simp [ha]
        rw [Measure.entropy_def, integral_congr_ae hFblogG0,
          integral_congr_ae hFblog0, integral_congr_ae hFb0, ← hIb0]; simp
      · have hpt : ∀ a : α,
            F (a, b) * Real.log (G a + ε) + F (a, b) * Real.log (I b) -
              F (a, b) * Real.log (J + ε) - F (a, b) * Real.log (F (a, b)) ≤
            ((G a + ε) * I b / (J + ε)) - F (a, b) := fun a ↦ by
          have hb_pos : 0 < (G a + ε) * I b / (J + ε) :=
            div_pos (mul_pos (by linarith [hG0 a]) hIb_pos) (by linarith)
          have hlogb : Real.log ((G a + ε) * I b / (J + ε)) =
              Real.log (G a + ε) + Real.log (I b) - Real.log (J + ε) := by
            rw [Real.log_div (mul_pos (by linarith [hG0 a]) hIb_pos).ne' (by linarith),
              Real.log_mul (by linarith [hG0 a]) hIb_pos.ne']
          have hle := mul_log_sub_mul_log_le_sub (hF0 (a, b)) hb_pos
          rw [hlogb] at hle; linarith
        have hFlogG_slice : Integrable (fun a ↦ F (a, b) * Real.log (G a + ε)) μ := by
          refine (integrable_const (max M 0 * (|Real.log ε| + |Real.log (max M 0 + ε)|))).mono'
            (Measurable.aestronglyMeasurable (by fun_prop))
            (Eventually.of_forall fun a ↦ ?_)
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hF0 (a, b))]
          exact mul_le_mul ((hFM (a, b)).trans (le_max_left M 0)) (hlogG_bdd a) (abs_nonneg _)
            (le_max_right M 0)
        have hG_int : Integrable G μ := integrable_of_nonneg_le hG_meas hG0 hGM
        have hL1 : Integrable
            (fun a ↦ F (a, b) * Real.log (G a + ε) + F (a, b) * Real.log (I b)) μ :=
          hFlogG_slice.add (hFb_int.mul_const _)
        have hL2 : Integrable (fun a ↦ F (a, b) * Real.log (G a + ε) +
            F (a, b) * Real.log (I b) - F (a, b) * Real.log (J + ε)) μ :=
          hL1.sub (hFb_int.mul_const _)
        have hLHS_int : Integrable (fun a ↦ F (a, b) * Real.log (G a + ε) +
            F (a, b) * Real.log (I b) - F (a, b) * Real.log (J + ε) -
            F (a, b) * Real.log (F (a, b))) μ :=
          hL2.sub hFblog_int
        have hR1 : Integrable (fun a ↦ G a + ε) μ := hG_int.add (integrable_const ε)
        have hR2 : Integrable (fun a ↦ (G a + ε) * I b) μ := hR1.mul_const (I b)
        have hR3 : Integrable (fun a ↦ (G a + ε) * I b / (J + ε)) μ := hR2.div_const (J + ε)
        have hRHS_int : Integrable (fun a ↦ (G a + ε) * I b / (J + ε) - F (a, b)) μ :=
          hR3.sub hFb_int
        have hint := integral_mono hLHS_int hRHS_int hpt
        have hLHS_val : ∫ a, (F (a, b) * Real.log (G a + ε) + F (a, b) * Real.log (I b) -
            F (a, b) * Real.log (J + ε) - F (a, b) * Real.log (F (a, b))) ∂μ =
            (∫ a, F (a, b) * Real.log (G a + ε) ∂μ) + I b * Real.log (I b) -
              I b * Real.log (J + ε) - ∫ a, F (a, b) * Real.log (F (a, b)) ∂μ := by
          rw [integral_sub hL2 hFblog_int, integral_sub hL1 (hFb_int.mul_const _),
            integral_add hFlogG_slice (hFb_int.mul_const _),
            integral_mul_const, integral_mul_const]
        have hRHS_val : ∫ a, ((G a + ε) * I b / (J + ε) - F (a, b)) ∂μ = 0 := by
          rw [integral_sub hR3 hFb_int,
            integral_div, integral_mul_const, integral_add hG_int (integrable_const ε),
            integral_const, probReal_univ, smul_eq_mul, one_mul]
          change (J + ε) * I b / (J + ε) - I b = 0
          field_simp [show J + ε ≠ 0 by linarith]; ring
        rw [hLHS_val, hRHS_val] at hint
        rw [Measure.entropy_def]; linarith
    have hIlogJ_int : Integrable (fun b ↦ I b * Real.log (J + ε)) ν :=
      (integrable_of_nonneg_le hI_meas hI0 hIM).mul_const _
    have hleft_int : Integrable (fun b ↦ ∫ a, F (a, b) * Real.log (G a + ε) ∂μ) ν :=
      hFlogG_int.integral_prod_right
    have hsub_b : Integrable
        (fun b ↦ (∫ a, F (a, b) * Real.log (G a + ε) ∂μ) - I b * Real.log (J + ε)) ν :=
      hleft_int.sub hIlogJ_int
    have hint_b := integral_mono hsub_b hent_int hslice_le
    rw [integral_sub hleft_int hIlogJ_int, integral_mul_const, ← hJ_eq] at hint_b
    have hswap : ∫ b, (∫ a, F (a, b) * Real.log (G a + ε) ∂μ) ∂ν =
        ∫ a, G a * Real.log (G a + ε) ∂μ := by
      rw [← integral_integral_swap hFlogG_int]
      exact integral_congr_ae (Eventually.of_forall fun a ↦ by dsimp only; rw [integral_mul_const])
    linarith [hswap, hint_b]

/-- Integrability of the single-coordinate slice entropy on a finite product probability space for
bounded measurable non-negative observables. -/
lemma integrable_entropy_update_pi_of_bdd {S : Type*} [Fintype S] [DecidableEq S]
    {α : S → Type*} [∀ s, MeasurableSpace (α s)] (μ : ∀ s, Measure (α s))
    [∀ s, IsProbabilityMeasure (μ s)] {k : (∀ t, α t) → ℝ} {M : ℝ}
    (hk : Measurable k) (hk0 : ∀ x, 0 ≤ k x) (hkM : ∀ x, k x ≤ M) (s : S) :
    Integrable (fun x ↦ (μ s).entropy (fun v ↦ k (Function.update x s v))) (Measure.pi μ) := by
  let C := 1 + max M 0 * |Real.log (max M 1)|
  have hp : Measurable (fun p : (∀ t, α t) × α s ↦ k (Function.update p.1 s p.2)) :=
    hk.comp measurable_update'
  have hmeas : Measurable (fun x ↦ (μ s).entropy (fun v ↦ k (Function.update x s v))) := by
    rw [show (fun x ↦ (μ s).entropy (fun v ↦ k (Function.update x s v))) =
      fun x ↦ (∫ v, k (Function.update x s v) * Real.log (k (Function.update x s v)) ∂μ s) -
        (∫ v, k (Function.update x s v) ∂μ s) *
          Real.log (∫ v, k (Function.update x s v) ∂μ s) from
      funext fun _ ↦ Measure.entropy_def _ _]
    exact ((continuous_mul_log.measurable.comp hp).stronglyMeasurable.integral_prod_right'
      (ν := μ s).measurable).sub (continuous_mul_log.measurable.comp
      (hp.stronglyMeasurable.integral_prod_right' (ν := μ s).measurable))
  refine (integrable_const (C + C)).mono' hmeas.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  have hkv : Measurable (fun v ↦ k (Function.update x s v)) := hk.comp (measurable_update x)
  have h1 : |∫ v, k (Function.update x s v) * Real.log (k (Function.update x s v)) ∂μ s| ≤ C := by
    refine abs_integral_le_integral_abs.trans ?_
    exact (integral_mono (integrable_mul_log_of_nonneg_le hkv (fun _ ↦ hk0 _) (fun _ ↦ hkM _)).abs
      (integrable_const C) fun _ ↦ abs_mul_log_le_of_nonneg_le (hk0 _) (hkM _)).trans_eq (by simp)
  have hm_le : ∫ v, k (Function.update x s v) ∂μ s ≤ M :=
    (integral_mono (integrable_of_nonneg_le hkv (fun _ ↦ hk0 _) (fun _ ↦ hkM _))
      (integrable_const M) fun _ ↦ hkM _).trans_eq (by simp)
  have h2 : |(∫ v, k (Function.update x s v) ∂μ s) *
      Real.log (∫ v, k (Function.update x s v) ∂μ s)| ≤ C :=
    abs_mul_log_le_of_nonneg_le (integral_nonneg fun _ ↦ hk0 _) hm_le
  rw [Real.norm_eq_abs, Measure.entropy_def]
  exact (abs_sub _ _).trans (add_le_add h1 h2)

end Papers.arxiv_2608_18048
