module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Germain, Joonhyun La, Angeliki
   Menegaki, "A review on the kinetic theory of oscillator chains", arXiv:2606.01358 (v1),
   https://arxiv.org/abs/2606.01358. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_01358.Prerequisites.Analysis.PDE.PhononBoltzmann
public import Papers.arxiv_2606_01358.LinearizedOperator

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Papers.arxiv_2606_01358.CollisionalInvariants
import Papers.arxiv_2606_01358.DenominatorMinusBounds
import Papers.arxiv_2606_01358.WeightedCollisionBounds

/-!
# Positivity and Asymptotics of $a(\xi)$

Formalizes Section 8.3 (Lemma 8.3 `\label{asymptoticsmultiplier}`) of Pierre Germain,
Joonhyun La, and Angeliki Menegaki, *A review on the kinetic theory of oscillator chains*
(`arXiv:2606.01358v1`), under standard Lean axioms:

* Strict positivity equivalence `fputCollisionFreq_pos_iff` and `fputCollisionFreq_pos`.
* Sharp two-sided asymptotics `a(ξ) ~ |sin(ξ/2)|^{5/3}` for `fputCollisionFreq`
  (`exists_fputCollisionFreq_asymptotics`, `exists_fputCollisionFreq_asymptotics_pos`).
-/

public section
noncomputable section

open Set Filter Topology MeasureTheory PhononBoltzmann
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2606_01358

private abbrev T := AddCircle (2 * Real.pi)
local notation "μB" => brillouinMeasure
local instance instFactTwoPiPosCFA : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
local instance instFactOneLeTwoCFA : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

/-! ### 1. Positivity and Sharp Asymptotics $a(\xi) \sim \omega(\xi)^{5/3}$ -/

section CollisionFreqAsymptotics

private lemma two_le_pi_cfa : (2 : ℝ) ≤ Real.pi := by
  linarith [Real.sin_le (by linarith [Real.pi_pos] : 0 ≤ Real.pi / 2), Real.sin_pi_div_two]

private lemma disp_ge_linear_Icc {x : ℝ} (hx : x ∈ Icc 0 Real.pi) :
    x / Real.pi ≤ Real.sin (x / 2) := by
  have h := Real.mul_le_sin (x := x / 2) (by linarith [hx.1]) (by linarith [hx.2])
  rwa [show 2 / Real.pi * (x / 2) = x / Real.pi by field_simp [Real.pi_pos.ne']] at h

/-- Strict positivity $a(\xi_0) > 0 \iff \xi_0 \ne 0$ for any positive RJ profile. -/
theorem fputCollisionFreq_pos_iff {β γ : ℝ} (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ)
    (ξ₀ : AddCircle (2 * Real.pi)) : 0 < fputCollisionFreq β γ ξ₀ ↔ ξ₀ ≠ 0 := by
  constructor
  · intro ha h0; subst h0; simp at ha
  · intro h₀
    obtain ⟨cf, Cf, hcf, hle, hfb⟩ := exists_bounds_rayleighJeans_fput hpos
    have hCf : 0 < Cf := hcf.trans_le hle
    rw [fputCollisionFreq_def]
    have hω₀ : 0 < fputDispersion ξ₀ := (fputDispersion_pos_iff ξ₀).2 h₀
    have hf₀ : 0 < rayleighJeans fputDispersion β γ ξ₀ := rayleighJeans_fput_pos hpos ξ₀
    set g : T → ℝ := fun ξ₂ ↦
      (fputDispersion (fputResonantMap ξ₀ ξ₂) * fputDispersion ξ₂ *
          fputDispersion (fputFourthFreq ξ₀ ξ₂) / Real.sqrt (fputDenominatorPlus ξ₀ ξ₂)) *
        (rayleighJeans fputDispersion β γ (fputResonantMap ξ₀ ξ₂) *
          rayleighJeans fputDispersion β γ ξ₂ *
          rayleighJeans fputDispersion β γ (fputFourthFreq ξ₀ ξ₂))
    have h1_m : Measurable (fputResonantMap ξ₀) := measurable_fputResonantMap_fst ξ₀
    have h3_m : Measurable (fputFourthFreq ξ₀) :=
      (show fputFourthFreq ξ₀ = fun ξ₂ ↦ ξ₀ + fputResonantMap ξ₀ ξ₂ - ξ₂ from
        funext (fputFourthFreq_def ξ₀)) ▸ ((measurable_const.add h1_m).sub measurable_id)
    have hF_m : Measurable (fputDenominatorPlus ξ₀) := by
      rw [show fputDenominatorPlus ξ₀ = fun ξ₂ ↦ (Real.cos (toIcoTwoPi ξ₀ / 2) +
          Real.cos (toIcoTwoPi ξ₂ / 2)) ^ 2 + 4 * Real.sin (toIcoTwoPi ξ₀ / 2) *
          Real.sin (toIcoTwoPi ξ₂ / 2) from funext (fputDenominatorPlus_def ξ₀)]
      have hm2 : Measurable (fun ξ₂ : T ↦ toIcoTwoPi ξ₂ / 2) := measurable_toIcoTwoPi.div_const 2
      fun_prop
    have hf_m := (rayleighJeans_fput_continuous hpos).measurable
    have hd_m := measurable_fputDispersion
    have hg_m : Measurable g := by dsimp only [g]; fun_prop
    have hg_bd : ∀ ξ₂, 0 ≤ g ξ₂ ∧ g ξ₂ ≤ 4 * Cf ^ 3 := fun ξ₂ ↦ by
      have hf1 := hfb (fputResonantMap ξ₀ ξ₂); have hf2 := hfb ξ₂
      have hf3 := hfb (fputFourthFreq ξ₀ ξ₂)
      have hnn1 := (hcf.trans_le hf1.1).le; have hnn2 := (hcf.trans_le hf2.1).le
      have hnn3 := (hcf.trans_le hf3.1).le
      have hwt_nn : 0 ≤ fputDispersion (fputResonantMap ξ₀ ξ₂) * fputDispersion ξ₂ *
          fputDispersion (fputFourthFreq ξ₀ ξ₂) / Real.sqrt (fputDenominatorPlus ξ₀ ξ₂) :=
        div_nonneg (mul_nonneg (mul_nonneg (fputDispersion_nonneg _) (fputDispersion_nonneg _))
          (fputDispersion_nonneg _)) (Real.sqrt_nonneg _)
      have hwt_le : fputDispersion (fputResonantMap ξ₀ ξ₂) * fputDispersion ξ₂ *
          fputDispersion (fputFourthFreq ξ₀ ξ₂) / Real.sqrt (fputDenominatorPlus ξ₀ ξ₂) ≤ 4 := by
        by_cases h₂ : ξ₂ = 0
        · subst h₂; simp
        · have hω₂ : 0 < fputDispersion ξ₂ := (fputDispersion_pos_iff ξ₂).2 h₂
          have hden := two_mul_sqrt_disp_le_sqrt_fputDenominatorPlus ξ₀ ξ₂
          have hden_pos := Real.sqrt_pos.2 (fputDenominatorPlus_pos ξ₀ ξ₂)
          rcases le_or_gt (fputDispersion ξ₀) (fputDispersion ξ₂) with h02 | h20
          · have hden2 : 2 * fputDispersion ξ₀ ≤ Real.sqrt (fputDenominatorPlus ξ₀ ξ₂) := by
              have hsq := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h02 hω₀.le)
              rw [← sq, Real.sqrt_sq hω₀.le] at hsq; linarith
            rw [div_le_iff₀ hden_pos]; have htri := fputDispersion_triple_le ξ₀ ξ₂; nlinarith
          · have hs1 : fputDispersion (fputResonantMap ξ₀ ξ₂) *
                fputDispersion (fputFourthFreq ξ₀ ξ₂) ≤ 1 :=
              (mul_le_mul (fputDispersion_le_one _) (fputDispersion_le_one _)
                (fputDispersion_nonneg _) zero_le_one).trans_eq (one_mul 1)
            have hrt : fputDispersion ξ₂ ≤ Real.sqrt (fputDispersion ξ₀ * fputDispersion ξ₂) := by
              nth_rw 1 [← Real.sqrt_sq (fputDispersion_nonneg ξ₂)]
              refine Real.sqrt_le_sqrt ?_
              nth_rw 1 [sq]
              exact mul_le_mul_of_nonneg_right h20.le (fputDispersion_nonneg _)
            have hle1 : fputDispersion (fputResonantMap ξ₀ ξ₂) * fputDispersion ξ₂ *
                fputDispersion (fputFourthFreq ξ₀ ξ₂) ≤
                2 * Real.sqrt (fputDispersion ξ₀ * fputDispersion ξ₂) := by
              calc fputDispersion (fputResonantMap ξ₀ ξ₂) * fputDispersion ξ₂ *
                    fputDispersion (fputFourthFreq ξ₀ ξ₂)
                  = fputDispersion ξ₂ * (fputDispersion (fputResonantMap ξ₀ ξ₂) *
                      fputDispersion (fputFourthFreq ξ₀ ξ₂)) := by ring
                _ ≤ fputDispersion ξ₂ * 1 :=
                    mul_le_mul_of_nonneg_left hs1 (fputDispersion_nonneg _)
                _ ≤ 2 * Real.sqrt (fputDispersion ξ₀ * fputDispersion ξ₂) := by
                    linarith [Real.sqrt_nonneg (fputDispersion ξ₀ * fputDispersion ξ₂)]
            rw [div_le_iff₀ hden_pos]; linarith
      refine ⟨mul_nonneg hwt_nn (mul_nonneg (mul_nonneg hnn1 hnn2) hnn3), ?_⟩
      have hfp : rayleighJeans fputDispersion β γ (fputResonantMap ξ₀ ξ₂) *
          rayleighJeans fputDispersion β γ ξ₂ *
          rayleighJeans fputDispersion β γ (fputFourthFreq ξ₀ ξ₂) ≤ Cf ^ 3 :=
        (mul_le_mul (mul_le_mul hf1.2 hf2.2 hnn2 hCf.le) hf3.2 hnn3
          (mul_nonneg hCf.le hCf.le)).trans_eq (by ring)
      exact (mul_le_mul hwt_le hfp (mul_nonneg (mul_nonneg hnn1 hnn2) hnn3)
        (by positivity)).trans_eq (by ring)
    have hg_int : Integrable g brillouinMeasure :=
      (integrable_const (4 * Cf ^ 3)).mono' hg_m.aestronglyMeasurable
        (Eventually.of_forall fun ξ₂ ↦ by
          rw [Real.norm_of_nonneg (hg_bd ξ₂).1]; exact (hg_bd ξ₂).2)
    have hg_pos_ae : ∀ᵐ ξ₂ ∂brillouinMeasure, 0 < g ξ₂ := by
      have hne_ae : ∀ᵐ ξ₂ ∂μB, ξ₀ ≠ ξ₂ := ae_iff.mpr (by
        rw [show {a : T | ¬ξ₀ ≠ a} = {ξ₀} by ext a; simp [eq_comm]]
        exact brillouinMeasure_singleton ξ₀)
      filter_upwards [ae_ne_zero_brillouinMeasure, hne_ae] with ξ₂ h₂ hne
      have hwt := fputResonantWeight_pos h₀ h₂ hne
      have hwt' : 0 < fputDispersion (fputResonantMap ξ₀ ξ₂) * fputDispersion ξ₂ *
          fputDispersion (fputFourthFreq ξ₀ ξ₂) / Real.sqrt (fputDenominatorPlus ξ₀ ξ₂) := by
        have hfac : fputResonantWeight ξ₀ ξ₂ = fputDispersion ξ₀ *
            (fputDispersion (fputResonantMap ξ₀ ξ₂) * fputDispersion ξ₂ *
            fputDispersion (fputFourthFreq ξ₀ ξ₂) / Real.sqrt (fputDenominatorPlus ξ₀ ξ₂)) := by
          rw [fputResonantWeight_def]; ring
        rw [hfac] at hwt; exact pos_of_mul_pos_right hwt hω₀.le
      exact mul_pos hwt' (mul_pos (mul_pos (rayleighJeans_fput_pos hpos _)
        (rayleighJeans_fput_pos hpos _)) (rayleighJeans_fput_pos hpos _))
    have hint_pos : 0 < ∫ ξ₂, g ξ₂ ∂brillouinMeasure := by
      refine (integral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun ξ₂ ↦ (hg_bd ξ₂).1)
        hg_int).2 ?_
      have hsup : Function.support g =ᵐ[brillouinMeasure] (Set.univ : Set T) :=
        ae_eq_univ.mpr (hg_pos_ae.mono fun _ h ↦ h.ne')
      rw [measure_congr hsup, brillouinMeasure_univ]
      exact ENNReal.ofReal_pos.2 Real.two_pi_pos
    exact mul_pos (div_pos hω₀ hf₀) hint_pos

theorem fputCollisionFreq_pos {β γ : ℝ} (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ)
    {ξ₀ : AddCircle (2 * Real.pi)} (h₀ : ξ₀ ≠ 0) : 0 < fputCollisionFreq β γ ξ₀ :=
  (fputCollisionFreq_pos_iff hpos ξ₀).2 h₀

private lemma setLIntegral_Ioo_rpow_cfa {a b r : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hr : -1 < r) :
    ∫⁻ x in Ioo a b, ENNReal.ofReal (x ^ r) ∂volume ≤
      ENNReal.ofReal (b ^ (r + 1) / (r + 1)) := by
  have hr1 : 0 < r + 1 := by linarith
  calc ∫⁻ x in Ioo a b, ENNReal.ofReal (x ^ r) ∂volume
      ≤ ∫⁻ x in Ioo 0 b, ENNReal.ofReal (x ^ r) ∂volume :=
        lintegral_mono_set (Ioo_subset_Ioo_left ha)
    _ = ENNReal.ofReal (b ^ (r + 1) / (r + 1)) := by
        have hi0 : IntegrableOn (fun x : ℝ ↦ x ^ r) (Ioc 0 b) volume :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le (ha.trans hab)).1
            (intervalIntegral.intervalIntegrable_rpow' hr)
        rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← ofReal_integral_eq_lintegral_ofReal hi0
          ((ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦ Real.rpow_nonneg hx.1.le _),
          ← intervalIntegral.integral_of_le (ha.trans hab), integral_rpow (Or.inl hr),
          Real.zero_rpow hr1.ne', sub_zero]

private lemma setLIntegral_Ioo_rpow_neg_cfa {a b r : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hr : r < -1) :
    ∫⁻ x in Ioo a b, ENNReal.ofReal (x ^ r) ∂volume ≤
      ENNReal.ofReal (a ^ (r + 1) / (-r - 1)) := by
  have hi : IntegrableOn (fun x : ℝ ↦ x ^ r) (Ioc a b) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1
      (intervalIntegral.intervalIntegrable_rpow (Or.inr fun hx ↦ by
        rw [uIcc_of_le hab] at hx; linarith [hx.1]))
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← ofReal_integral_eq_lintegral_ofReal hi
    ((ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦ Real.rpow_nonneg (ha.trans hx.1).le _),
    ← intervalIntegral.integral_of_le hab, integral_rpow (Or.inr ⟨hr.ne, fun hx ↦ by
      rw [uIcc_of_le hab] at hx; linarith [hx.1]⟩)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : r + 1 < 0 := by linarith
  have h2 : -r - 1 ≠ 0 := by linarith
  have hb_neg : b ^ (r + 1) / (r + 1) ≤ 0 :=
    div_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (ha.trans_le hab).le _) h1.le
  have hid : a ^ (r + 1) / (-r - 1) = -(a ^ (r + 1) / (r + 1)) := by
    field_simp [h1.ne, h2]; ring
  rw [hid, sub_div]
  linarith

private lemma fputDenominatorPlus_ge_half_on_square {x₀ x₂ : ℝ}
    (hx₀ : x₀ ∈ Ioc 0 Real.pi) (hx₂ : x₂ ∈ Ioc 0 Real.pi) :
    (1 / 2 : ℝ) ≤ fputDenominatorPlus (x₀ : T) (x₂ : T) := by
  have hx₀' : x₀ ∈ Ico 0 (2 * Real.pi) := ⟨hx₀.1.le, hx₀.2.trans_lt (by linarith [Real.pi_pos])⟩
  have hx₂' : x₂ ∈ Ico 0 (2 * Real.pi) := ⟨hx₂.1.le, hx₂.2.trans_lt (by linarith [Real.pi_pos])⟩
  rw [fputDenominatorPlus_def, toIcoTwoPi_coe_of_mem hx₀', toIcoTwoPi_coe_of_mem hx₂']
  have hc0 : 0 ≤ Real.cos (x₀ / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [hx₀.1, Real.pi_pos], by linarith [hx₀.2]⟩
  have hc2 : 0 ≤ Real.cos (x₂ / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [hx₂.1, Real.pi_pos], by linarith [hx₂.2]⟩
  have hs0 : 0 ≤ Real.sin (x₀ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hx₀.1]) (by linarith [hx₀.2, Real.pi_pos])
  have hs2 : 0 ≤ Real.sin (x₂ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hx₂.1]) (by linarith [hx₂.2, Real.pi_pos])
  rcases le_or_gt x₂ (Real.pi / 2) with h2 | h2
  · have hc2_ge : Real.cos (Real.pi / 4) ≤ Real.cos (x₂ / 2) :=
      Real.strictAntiOn_cos.antitoneOn ⟨by linarith [hx₂.1], by linarith [h2, Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith)
    have hsq : 1 / 2 ≤ Real.cos (x₂ / 2) ^ 2 := by
      have h1 := pow_le_pow_left₀ (by rw [Real.cos_pi_div_four]; positivity) hc2_ge 2
      rw [Real.cos_pi_div_four, div_pow, Real.sq_sqrt zero_le_two] at h1; norm_num at h1; exact h1
    nlinarith [mul_nonneg hc0 hc2, mul_nonneg hs0 hs2]
  · rcases le_or_gt x₀ (Real.pi / 2) with h0 | h0
    · have hc0_ge : Real.cos (Real.pi / 4) ≤ Real.cos (x₀ / 2) :=
        Real.strictAntiOn_cos.antitoneOn ⟨by linarith [hx₀.1], by linarith [h0, Real.pi_pos]⟩
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith)
      have hsq : 1 / 2 ≤ Real.cos (x₀ / 2) ^ 2 := by
        have h1 := pow_le_pow_left₀ (by rw [Real.cos_pi_div_four]; positivity) hc0_ge 2
        rw [Real.cos_pi_div_four, div_pow, Real.sq_sqrt zero_le_two] at h1; norm_num at h1; exact h1
      nlinarith [mul_nonneg hc0 hc2, mul_nonneg hs0 hs2]
    · have hs0_ge : Real.sin (Real.pi / 4) ≤ Real.sin (x₀ / 2) :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
          (by linarith [hx₀.2]) (by linarith)
      have hs2_ge : Real.sin (Real.pi / 4) ≤ Real.sin (x₂ / 2) :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
          (by linarith [hx₂.2]) (by linarith)
      rw [Real.sin_pi_div_four] at hs0_ge hs2_ge
      have hprod : 1 / 2 ≤ Real.sin (x₀ / 2) * Real.sin (x₂ / 2) := by
        have h1 := mul_le_mul hs0_ge hs2_ge (by positivity) (by positivity)
        rw [div_mul_div_comm, Real.mul_self_sqrt zero_le_two] at h1; norm_num at h1; exact h1
      nlinarith [sq_nonneg (Real.cos (x₀ / 2) + Real.cos (x₂ / 2))]

private lemma abs_cos_sub_cos_ge_cfa {a b : ℝ} (ha : a ∈ Ioo 0 Real.pi)
    (hb : b ∈ Ioo 0 Real.pi) :
    (1 / (2 * Real.pi ^ 2)) * (a + b) * |b - a| ≤ |Real.cos (a / 2) - Real.cos (b / 2)| := by
  rw [Real.cos_sub_cos, show (a / 2 + b / 2) / 2 = (a + b) / 4 by ring,
    show (a / 2 - b / 2) / 2 = (a - b) / 4 by ring,
    show -2 * Real.sin ((a + b) / 4) * Real.sin ((a - b) / 4) =
      -(2 * Real.sin ((a + b) / 4) * Real.sin ((a - b) / 4)) by ring,
    abs_neg, abs_mul, abs_mul, abs_two]
  have hs1 : (a + b) / (2 * Real.pi) ≤ |Real.sin ((a + b) / 4)| := by
    have h1 := Real.mul_le_sin (x := (a + b) / 4) (by linarith [ha.1, hb.1])
      (by linarith [ha.2, hb.2])
    rw [show 2 / Real.pi * ((a + b) / 4) = (a + b) / (2 * Real.pi) by ring] at h1
    exact h1.trans (le_abs_self _)
  have hs2 : |b - a| / (2 * Real.pi) ≤ |Real.sin ((a - b) / 4)| := by
    have h := Real.mul_le_sin (x := |a - b| / 4) (div_nonneg (abs_nonneg _) (by norm_num))
      (by rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 4), abs_le]; constructor <;>
        linarith [ha.1, ha.2, hb.1, hb.2])
    have hs_abs : Real.sin (|a - b| / 4) = |Real.sin ((a - b) / 4)| := by
      rcases le_or_gt 0 (a - b) with hge | hlt
      · rw [abs_of_nonneg hge, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
          (by linarith) (by linarith [ha.2, hb.1, Real.pi_pos]))]
      · have hpos : 0 ≤ Real.sin ((b - a) / 4) := Real.sin_nonneg_of_nonneg_of_le_pi
          (by linarith) (by linarith [hb.2, ha.1, Real.pi_pos])
        rw [abs_of_neg hlt, neg_div,
          show -((a - b) / 4) = (b - a) / 4 by ring,
          show (a - b) / 4 = -((b - a) / 4) by ring,
          Real.sin_neg, abs_neg, abs_of_nonneg hpos]
    rw [hs_abs] at h
    rwa [show 2 / Real.pi * (|a - b| / 4) = |b - a| / (2 * Real.pi) by
      rw [abs_sub_comm]; ring] at h
  calc (1 / (2 * Real.pi ^ 2)) * (a + b) * |b - a|
      = 2 * ((a + b) / (2 * Real.pi)) * (|b - a| / (2 * Real.pi)) := by
        field_simp [Real.pi_pos.ne']
    _ ≤ 2 * |Real.sin ((a + b) / 4)| * |Real.sin ((a - b) / 4)| := by
        have hab_nn : 0 ≤ (a + b) / (2 * Real.pi) :=
          div_nonneg (add_pos ha.1 hb.1).le (by positivity)
        have hba_nn : 0 ≤ |b - a| / (2 * Real.pi) := div_nonneg (abs_nonneg _) (by positivity)
        gcongr

private lemma abs_cos_sub_cos_le_cfa {a b : ℝ} :
    |Real.cos (a / 2) - Real.cos (b / 2)| ≤ (1 / 8 : ℝ) * (|a + b| * |b - a|) := by
  rw [Real.cos_sub_cos, show (a / 2 + b / 2) / 2 = (a + b) / 4 by ring,
    show (a / 2 - b / 2) / 2 = (a - b) / 4 by ring,
    show -2 * Real.sin ((a + b) / 4) * Real.sin ((a - b) / 4) =
      -(2 * Real.sin ((a + b) / 4) * Real.sin ((a - b) / 4)) by ring,
    abs_neg, abs_mul, abs_mul, abs_two]
  have h1 : |Real.sin ((a + b) / 4)| ≤ |a + b| / 4 :=
    (Real.abs_sin_le_abs).trans_eq (by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)])
  have h2 : |Real.sin ((a - b) / 4)| ≤ |b - a| / 4 :=
    (Real.abs_sin_le_abs).trans_eq (by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_sub_comm])
  calc 2 * |Real.sin ((a + b) / 4)| * |Real.sin ((a - b) / 4)|
      ≤ 2 * (|a + b| / 4) * (|b - a| / 4) := by gcongr
    _ = (1 / 8 : ℝ) * (|a + b| * |b - a|) := by ring

private lemma fputDenominatorPlus_reflect_eq {x₀ b : ℝ}
    (hx₀ : x₀ ∈ Ico 0 (2 * Real.pi)) (hb : b ∈ Ioc 0 (2 * Real.pi)) :
    fputDenominatorPlus (x₀ : T) ((2 * Real.pi - b : ℝ) : T) =
      (Real.cos (x₀ / 2) - Real.cos (b / 2)) ^ 2 + 4 * Real.sin (x₀ / 2) * Real.sin (b / 2) := by
  rw [fputDenominatorPlus_def, toIcoTwoPi_coe_of_mem hx₀,
    toIcoTwoPi_coe_of_mem ⟨by linarith [hb.2], by linarith [hb.1]⟩,
    show (2 * Real.pi - b) / 2 = Real.pi - b / 2 by ring, Real.cos_pi_sub, Real.sin_pi_sub]
  ring_nf

private lemma resonant_reflect_setup {x₀ b : ℝ} (hx₀ : x₀ ∈ Ioo 0 (1 / 64 : ℝ))
    (hb : b ∈ Ioc (2 * x₀) (1 / 2 : ℝ)) :
    ∃ δ : ℝ, 0 < δ ∧ δ < Real.pi / 2 ∧
      Real.cos δ = Real.sin ((b - x₀) / 4) / Real.tan ((x₀ + b) / 4) ∧
      fputDispersion (fputResonantMap (x₀ : T) ((2 * Real.pi - b : ℝ) : T)) =
        |Real.sin ((x₀ + b) / 4 + δ)| ∧
      fputDispersion (fputFourthFreq (x₀ : T) ((2 * Real.pi - b : ℝ) : T)) =
        |Real.sin (δ - (x₀ + b) / 4)| ∧
      (2 / Real.pi ^ 2) * δ ^ 2 ≤ ((x₀ + b) / 4) ^ 2 / 2 + Real.pi * x₀ / (x₀ + b) := by
  have hx₀_lt_pi : x₀ < Real.pi := hx₀.2.trans (by linarith [two_le_pi_cfa])
  have hb_pos : 0 < b := (mul_pos zero_lt_two hx₀.1).trans hb.1
  have hb_lt_pi : b < Real.pi := hb.2.trans_lt (by linarith [two_le_pi_cfa])
  set ψ := (x₀ + b) / 4
  have hψ_pos : 0 < ψ := div_pos (add_pos hx₀.1 hb_pos) (by norm_num)
  have hψ_mem : ψ ∈ Ioo 0 (Real.pi / 4) :=
    ⟨hψ_pos, by dsimp [ψ]; linarith [hx₀.2, hb.2, two_le_pi_cfa]⟩
  have hsinψ_pos : 0 < Real.sin ψ :=
    Real.sin_pos_of_pos_of_lt_pi hψ_mem.1 (hψ_mem.2.trans (by linarith [Real.pi_pos]))
  have hcosψ_pos : 0 < Real.cos ψ := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [hψ_mem.1, Real.pi_pos], by linarith [hψ_mem.2, Real.pi_pos]⟩
  have htanψ_pos : 0 < Real.tan ψ := by rw [Real.tan_eq_sin_div_cos]; positivity
  set α := (b - x₀) / 4
  have hα_mem : α ∈ Ioo 0 ψ :=
    ⟨by dsimp [α]; linarith [hb.1, hx₀.1], by dsimp [α, ψ]; linarith [hx₀.1]⟩
  have hsinα_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα_mem.1
    (hα_mem.2.trans (hψ_mem.2.trans (by linarith [Real.pi_pos])))
  have hsin_lt : Real.sin α < Real.sin ψ :=
    Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [hα_mem.1, Real.pi_pos])
      (by linarith [hψ_mem.2]) hα_mem.2
  have hu_eq : Real.tan (|(2 * Real.pi - b - x₀)| / 4) *
      Real.cos ((x₀ + (2 * Real.pi - b)) / 4) = Real.sin α / Real.tan ψ := by
    have hpos_d : 0 < 2 * Real.pi - b - x₀ := by linarith [hb_lt_pi, hx₀_lt_pi]
    rw [abs_of_pos hpos_d, show (2 * Real.pi - b - x₀) / 4 = Real.pi / 2 - ψ by dsimp [ψ]; ring,
      Real.tan_pi_div_two_sub, show (x₀ + (2 * Real.pi - b)) / 4 = Real.pi / 2 - α by
        dsimp [α]; ring, Real.cos_pi_div_two_sub, div_eq_mul_inv, mul_comm]
  set u := Real.sin α / Real.tan ψ
  have hu_pos : 0 < u := div_pos hsinα_pos htanψ_pos
  have hu_lt_one : u < 1 := by
    have hcos_lt1 : Real.cos ψ < 1 := by
      simpa using Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
        ⟨hψ_mem.1.le, hψ_mem.2.le.trans (by linarith [Real.pi_pos])⟩ hψ_mem.1
    rw [div_lt_one htanψ_pos, Real.tan_eq_sin_div_cos]
    exact hsin_lt.trans ((lt_div_iff₀ hcosψ_pos).mpr (mul_lt_of_lt_one_right hsinψ_pos hcos_lt1))
  set δ := Real.arccos u
  have hδ_pos : 0 < δ := Real.arccos_pos.mpr hu_lt_one
  have hδ_lt_pi2 : δ < Real.pi / 2 := Real.arccos_lt_pi_div_two.mpr hu_pos
  have hcosδ : Real.cos δ = u := Real.cos_arccos (by linarith) hu_lt_one.le
  have hx₂_mem : 2 * Real.pi - b ∈ Ico 0 (2 * Real.pi) :=
    ⟨by linarith [hb_lt_pi], by linarith [hb_pos]⟩
  have hx₀_mem : x₀ ∈ Ico 0 (2 * Real.pi) := ⟨hx₀.1.le, by linarith [hx₀_lt_pi, Real.pi_pos]⟩
  have h1_coe : fputResonantMap (x₀ : T) ((2 * Real.pi - b : ℝ) : T) =
      ((2 * Real.pi - 2 * (ψ + δ) : ℝ) : T) := by
    rw [fputResonantMap_def, toIcoTwoPi_coe_of_mem hx₀_mem, toIcoTwoPi_coe_of_mem hx₂_mem,
      fputResonantReal_def, hu_eq, show u = Real.sin α / Real.tan ψ from rfl,
      Real.arcsin_eq_pi_div_two_sub_arccos u]
    congr 1; dsimp only [ψ, δ]; ring
  have h3_coe : fputFourthFreq (x₀ : T) ((2 * Real.pi - b : ℝ) : T) =
      ((2 * (ψ - δ) : ℝ) : T) := by
    rw [fputFourthFreq_def, h1_coe]
    simp only [← QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_sub]
    congr 1; dsimp only [ψ]; ring
  have hω₁_eq : fputDispersion (fputResonantMap (x₀ : T) ((2 * Real.pi - b : ℝ) : T)) =
      |Real.sin (ψ + δ)| := by
    rw [h1_coe, fputDispersion_coe,
      show (2 * Real.pi - 2 * (ψ + δ)) / 2 = Real.pi - (ψ + δ) by ring, Real.sin_pi_sub]
  have hω₃_eq : fputDispersion (fputFourthFreq (x₀ : T) ((2 * Real.pi - b : ℝ) : T)) =
      |Real.sin (δ - ψ)| := by
    rw [h3_coe, fputDispersion_coe,
      show 2 * (ψ - δ) / 2 = -(δ - ψ) by ring, Real.sin_neg, abs_neg]
  have hsin_sq_le : 2 * Real.sin (δ / 2) ^ 2 ≤ ψ ^ 2 / 2 + Real.pi * x₀ / (x₀ + b) := by
    have h1mu : 1 - u = (1 - Real.cos ψ) +
        Real.cos ψ * (Real.sin ψ - Real.sin α) / Real.sin ψ := by
      dsimp only [u]; rw [Real.tan_eq_sin_div_cos]
      field_simp [hsinψ_pos.ne', hcosψ_pos.ne']; ring
    have ht1 : 1 - Real.cos ψ ≤ ψ ^ 2 / 2 := by
      have h := Real.cos_two_mul (ψ / 2)
      rw [show 2 * (ψ / 2) = ψ by ring] at h
      have h2sin : 1 - Real.cos ψ = 2 * Real.sin (ψ / 2) ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq (ψ / 2)]
      rw [h2sin]
      have hs := Real.sin_le (by linarith [hψ_mem.1] : 0 ≤ ψ / 2)
      have := pow_le_pow_left₀ (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hψ_mem.1])
        (by linarith [hψ_mem.2, Real.pi_pos])) hs 2
      nlinarith only [this]
    have ht2 : Real.cos ψ * (Real.sin ψ - Real.sin α) / Real.sin ψ ≤
        Real.pi * x₀ / (x₀ + b) := by
      have hdiff : Real.sin ψ - Real.sin α =
          2 * Real.sin (x₀ / 4) * Real.cos ((ψ + α) / 2) := by
        rw [Real.sin_sub_sin, show (ψ - α) / 2 = x₀ / 4 by dsimp [ψ, α]; ring]
      have hnum : Real.cos ψ * (Real.sin ψ - Real.sin α) ≤ x₀ / 2 := by
        rw [hdiff]
        have hcos1 : Real.cos ψ ≤ 1 := Real.cos_le_one _
        have hcos2 : Real.cos ((ψ + α) / 2) ≤ 1 := (le_abs_self _).trans (Real.abs_cos_le_one _)
        have hsin0 : 0 ≤ Real.sin (x₀ / 4) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hx₀.1])
            (by linarith [hx₀_lt_pi, Real.pi_pos])
        have hsin_x0 : Real.sin (x₀ / 4) ≤ x₀ / 4 := Real.sin_le (by linarith [hx₀.1])
        have hcos2_nn : 0 ≤ Real.cos ((ψ + α) / 2) :=
          Real.cos_nonneg_of_mem_Icc ⟨by dsimp [ψ, α]; linarith [hb_pos, Real.pi_pos],
            by dsimp [ψ, α]; linarith [hb_lt_pi, Real.pi_pos]⟩
        calc Real.cos ψ * (2 * Real.sin (x₀ / 4) * Real.cos ((ψ + α) / 2))
            ≤ 1 * (2 * (x₀ / 4) * 1) :=
              mul_le_mul hcos1 (mul_le_mul (mul_le_mul_of_nonneg_left hsin_x0 zero_le_two) hcos2
                hcos2_nn (by linarith [hx₀.1]))
                (mul_nonneg (mul_nonneg zero_le_two hsin0) hcos2_nn) zero_le_one
          _ = x₀ / 2 := by ring
      have hden : 2 / Real.pi * ψ ≤ Real.sin ψ :=
        Real.mul_le_sin (by linarith [hψ_mem.1]) (by linarith [hψ_mem.2])
      calc Real.cos ψ * (Real.sin ψ - Real.sin α) / Real.sin ψ
          ≤ (x₀ / 2) / (2 / Real.pi * ψ) :=
            div_le_div₀ (by linarith [hx₀.1]) hnum
              (mul_pos (div_pos zero_lt_two Real.pi_pos) hψ_pos) hden
        _ = Real.pi * x₀ / (x₀ + b) := by
            dsimp only [ψ]; field_simp [Real.pi_pos.ne', (add_pos hx₀.1 hb_pos).ne']; ring
    have hcos_id : 1 - u = 2 * Real.sin (δ / 2) ^ 2 := by
      rw [← hcosδ]; have h := Real.cos_two_mul (δ / 2)
      rw [show 2 * (δ / 2) = δ by ring] at h
      linarith [Real.sin_sq_add_cos_sq (δ / 2)]
    linarith [h1mu, ht1, ht2, hcos_id]
  have hδ_le_lin : (2 / Real.pi ^ 2) * δ ^ 2 ≤ 2 * Real.sin (δ / 2) ^ 2 := by
    have h1 := Real.mul_le_sin (x := δ / 2) (by linarith [hδ_pos]) (by linarith [hδ_lt_pi2])
    have hsq := pow_le_pow_left₀ (by positivity) h1 2
    calc (2 / Real.pi ^ 2) * δ ^ 2 = 2 * (2 / Real.pi * (δ / 2)) ^ 2 := by ring
      _ ≤ 2 * Real.sin (δ / 2) ^ 2 := by gcongr
  exact ⟨δ, hδ_pos, hδ_lt_pi2, hcosδ, hω₁_eq, hω₃_eq, hδ_le_lin.trans hsin_sq_le⟩

private lemma resonant_reflect_disp_bound {x₀ b : ℝ} (hx₀ : x₀ ∈ Ioo 0 (1 / 64 : ℝ))
    (hb : b ∈ Ioc (2 * x₀) (x₀ ^ (1 / 3 : ℝ))) :
    fputDispersion (fputResonantMap (x₀ : T) ((2 * Real.pi - b : ℝ) : T)) ≤
      5 * Real.sqrt (x₀ / b) ∧
    fputDispersion (fputFourthFreq (x₀ : T) ((2 * Real.pi - b : ℝ) : T)) ≤
      6 * Real.sqrt (x₀ / b) := by
  have hx₀_lt_pi : x₀ < Real.pi := hx₀.2.trans (by linarith [two_le_pi_cfa])
  have hb_rpow_le : x₀ ^ (1 / 3 : ℝ) ≤ 1 / 4 := by
    have h1 := Real.rpow_le_rpow hx₀.1.le hx₀.2.le (by norm_num : (0 : ℝ) ≤ 1 / 3)
    have h64 : ((1 / 64 : ℝ) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = 1 / 64 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 64) (1 / 3 : ℝ)]
  have hb_pos : 0 < b := (mul_pos zero_lt_two hx₀.1).trans hb.1
  have hb_le_half : b ≤ 1 / 2 := hb.2.trans (hb_rpow_le.trans (by norm_num))
  obtain ⟨δ, hδ_pos, _, _, hω₁_eq, _, hδ_quad⟩ :=
    resonant_reflect_setup hx₀ ⟨hb.1, hb_le_half⟩
  set ψ := (x₀ + b) / 4
  have hψ_pos : 0 < ψ := div_pos (add_pos hx₀.1 hb_pos) (by norm_num)
  have hψ_le_b : ψ ≤ 3 * b / 8 := by dsimp [ψ]; linarith [hb.1]
  have hb_le_rt : b ≤ Real.sqrt (x₀ / b) := by
    have hb_cube : b ^ 3 ≤ x₀ := by
      have h1 := Real.rpow_le_rpow hb_pos.le hb.2 (by norm_num : (0 : ℝ) ≤ 3)
      rw [← Real.rpow_mul hx₀.1.le, show (1 / 3 : ℝ) * 3 = 1 by norm_num, Real.rpow_one,
        show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h1
      exact h1
    nth_rw 1 [← Real.sqrt_sq hb_pos.le]
    exact Real.sqrt_le_sqrt (by rw [le_div_iff₀ hb_pos]; nlinarith only [hb_cube])
  have hδ_le : δ ≤ 4 * Real.sqrt (x₀ / b) := by
    have hterm1 : ψ ^ 2 / 2 ≤ (9 / 128 : ℝ) * (x₀ / b) := by
      have h1 : ψ ^ 2 / 2 ≤ (3 * b / 8) ^ 2 / 2 := by gcongr
      have h2 : b ^ 2 ≤ x₀ / b := by
        have := Real.sq_sqrt (div_nonneg hx₀.1.le hb_pos.le)
        nlinarith only [this, pow_le_pow_left₀ hb_pos.le hb_le_rt 2]
      linarith only [h1, h2]
    have hterm2 : Real.pi * x₀ / (x₀ + b) ≤ Real.pi * (x₀ / b) := by
      calc Real.pi * x₀ / (x₀ + b) ≤ Real.pi * x₀ / b := by
            gcongr
            · exact mul_nonneg Real.pi_pos.le hx₀.1.le
            · linarith [hx₀.1]
        _ = Real.pi * (x₀ / b) := by ring
    have h1 : (2 / Real.pi ^ 2) * δ ^ 2 ≤ (9 / 128 + Real.pi) * (x₀ / b) := by
      linarith only [hδ_quad, hterm1, hterm2]
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ Real.pi ^ 2 / 2)
    rw [show Real.pi ^ 2 / 2 * (2 / Real.pi ^ 2 * δ ^ 2) = δ ^ 2 by
      field_simp [Real.pi_pos.ne'], ← mul_assoc] at h2
    have hnum_pi : Real.pi ^ 2 / 2 * (9 / 128 + Real.pi) ≤ 16 := by
      have hpi0 := Real.pi_pos.le; have hpi1 := Real.pi_lt_d2.le
      calc Real.pi ^ 2 / 2 * (9 / 128 + Real.pi) ≤ 3.15 ^ 2 / 2 * (9 / 128 + 3.15) := by gcongr
        _ ≤ 16 := by norm_num
    have hsq_bound : δ ^ 2 ≤ 16 * (x₀ / b) :=
      h2.trans (mul_le_mul_of_nonneg_right hnum_pi (div_nonneg hx₀.1.le hb_pos.le))
    have hrt := Real.sqrt_le_sqrt hsq_bound
    rw [Real.sqrt_sq hδ_pos.le, Real.sqrt_mul (by norm_num),
      show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at hrt
    exact hrt
  have hω₁_le : fputDispersion (fputResonantMap (x₀ : T) ((2 * Real.pi - b : ℝ) : T)) ≤
      5 * Real.sqrt (x₀ / b) := by
    rw [hω₁_eq]
    refine Real.abs_sin_le_abs.trans ?_
    rw [abs_of_pos (add_pos hψ_pos hδ_pos)]
    linarith [show ψ ≤ (3 / 8 : ℝ) * Real.sqrt (x₀ / b) by linarith]
  refine ⟨hω₁_le, ?_⟩
  have hcons := fputResonantMap_energy_conservation (x₀ : T) ((2 * Real.pi - b : ℝ) : T)
  change fputDispersion (x₀ : T) +
      fputDispersion (fputResonantMap (x₀ : T) ((2 * Real.pi - b : ℝ) : T)) =
    fputDispersion ((2 * Real.pi - b : ℝ) : T) +
      fputDispersion (fputFourthFreq (x₀ : T) ((2 * Real.pi - b : ℝ) : T)) at hcons
  have hω₀_le_rt : fputDispersion (x₀ : T) ≤ Real.sqrt (x₀ / b) := by
    rw [fputDispersion_coe_Ioo ⟨hx₀.1, hx₀_lt_pi.trans (by linarith [Real.pi_pos])⟩]
    exact (Real.sin_le (by linarith [hx₀.1])).trans
      ((by linarith [hb.1, hx₀.1] : x₀ / 2 ≤ b).trans hb_le_rt)
  linarith [fputDispersion_nonneg ((2 * Real.pi - b : ℝ) : T)]

private lemma resonant_reflect_disp_lower {x₀ b : ℝ} (hx₀ : x₀ ∈ Ioo 0 (1 / 64 : ℝ))
    (hb : b ∈ Icc (x₀ ^ (1 / 3 : ℝ)) (2 * x₀ ^ (1 / 3 : ℝ))) :
    (1 / 100 : ℝ) * x₀ ^ (1 / 3 : ℝ) ≤
      fputDispersion (fputResonantMap (x₀ : T) ((2 * Real.pi - b : ℝ) : T)) ∧
    (1 / 100 : ℝ) * x₀ ^ (1 / 3 : ℝ) ≤
      fputDispersion (fputFourthFreq (x₀ : T) ((2 * Real.pi - b : ℝ) : T)) := by
  have hx₀_lt_pi : x₀ < Real.pi := hx₀.2.trans (by linarith [two_le_pi_cfa])
  have hb_rpow_pos : 0 < x₀ ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hx₀.1 _
  have hb_rpow_le : x₀ ^ (1 / 3 : ℝ) ≤ 1 / 4 := by
    have h1 := Real.rpow_le_rpow hx₀.1.le hx₀.2.le (by norm_num : (0 : ℝ) ≤ 1 / 3)
    have h64 : ((1 / 64 : ℝ) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = 1 / 64 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 64) (1 / 3 : ℝ)]
  have hx₀_le_rpow : 4 * x₀ ≤ x₀ ^ (1 / 3 : ℝ) := by
    have h1 := Real.rpow_le_rpow hx₀.1.le hx₀.2.le (by norm_num : (0 : ℝ) ≤ 2 / 3)
    have h64 : ((1 / 64 : ℝ) ^ (2 / 3 : ℝ)) ^ (3 : ℕ) = (1 / 64) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    have hle16 : x₀ ^ (2 / 3 : ℝ) ≤ 1 / 16 := by
      have : (0 : ℝ) ≤ x₀ ^ (2 / 3 : ℝ) := Real.rpow_nonneg hx₀.1.le _
      nlinarith only [h1, h64, this]
    calc 4 * x₀ = 4 * (x₀ ^ (2 / 3 : ℝ) * x₀ ^ (1 / 3 : ℝ)) := by
          rw [← Real.rpow_add hx₀.1]; norm_num
      _ ≤ 4 * ((1 / 16 : ℝ) * x₀ ^ (1 / 3 : ℝ)) := by gcongr
      _ ≤ x₀ ^ (1 / 3 : ℝ) := by linarith
  have hb_pos : 0 < b := hb_rpow_pos.trans_le hb.1
  have hb_le_half : b ≤ 1 / 2 := hb.2.trans (by linarith)
  obtain ⟨δ, hδ_pos, hδ_lt_pi2, hcosδ, hω₁_eq, hω₃_eq, hδ_quad⟩ :=
    resonant_reflect_setup hx₀ ⟨by linarith [hb.1, hx₀.1], hb_le_half⟩
  set ψ := (x₀ + b) / 4
  set α := (b - x₀) / 4
  have hψ_pos : 0 < ψ := div_pos (add_pos hx₀.1 hb_pos) (by norm_num)
  have hψ_le : ψ ≤ 9 / 16 * x₀ ^ (1 / 3 : ℝ) := by dsimp [ψ]; linarith [hb.2]
  have hψ_le_qtr : ψ ≤ 1 / 4 := by dsimp [ψ]; linarith [hb_le_half, hx₀.2]
  have hψ_mem : ψ ∈ Ioo 0 (Real.pi / 4) :=
    ⟨hψ_pos, hψ_le_qtr.trans_lt (by linarith [two_le_pi_cfa])⟩
  have hsinψ_pos : 0 < Real.sin ψ :=
    Real.sin_pos_of_pos_of_lt_pi hψ_mem.1 (hψ_mem.2.trans (by linarith [Real.pi_pos]))
  have hcosψ_pos : 0 < Real.cos ψ := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [hψ_mem.1, Real.pi_pos], by linarith [hψ_mem.2, Real.pi_pos]⟩
  have hα_mem : α ∈ Ioo 0 ψ :=
    ⟨by dsimp [α]; linarith [hb.1, hx₀.1], by dsimp [α, ψ]; linarith [hx₀.1]⟩
  have hsin_lt : Real.sin α < Real.sin ψ :=
    Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [hα_mem.1, Real.pi_pos])
      (by linarith [hψ_mem.2]) hα_mem.2
  have hcos_diff_pos : 0 < Real.cos ψ - Real.cos δ := by
    rw [hcosδ, show Real.cos ψ - Real.sin α / Real.tan ψ =
        Real.cos ψ * (Real.sin ψ - Real.sin α) / Real.sin ψ by
      rw [Real.tan_eq_sin_div_cos]; field_simp [hsinψ_pos.ne', hcosψ_pos.ne']]
    exact div_pos (mul_pos hcosψ_pos (sub_pos.2 hsin_lt)) hsinψ_pos
  have hψ_lt_δ : ψ < δ :=
    (Real.strictAntiOn_cos.lt_iff_gt ⟨hδ_pos.le, hδ_lt_pi2.le.trans (by linarith [Real.pi_pos])⟩
      ⟨hψ_pos.le, hψ_mem.2.le.trans (by linarith [Real.pi_pos])⟩).mp (sub_pos.1 hcos_diff_pos)
  have hδ_le_ub : δ ≤ 5 * x₀ ^ (1 / 3 : ℝ) := by
    have hx₀_div : x₀ / (x₀ + b) ≤ x₀ ^ (2 / 3 : ℝ) := by
      calc x₀ / (x₀ + b) ≤ x₀ / x₀ ^ (1 / 3 : ℝ) := by
            gcongr
            · exact hx₀.1.le
            · linarith [hb.1, hx₀.1]
        _ = x₀ ^ (2 / 3 : ℝ) := by
            rw [div_eq_mul_inv, ← Real.rpow_neg hx₀.1.le, mul_comm x₀ _,
              ← Real.rpow_add_one hx₀.1.ne']; norm_num
    have h23 : x₀ ^ (2 / 3 : ℝ) = (x₀ ^ (1 / 3 : ℝ)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx₀.1.le]; norm_num
    have hsq_ψ : ψ ^ 2 / 2 ≤ (81 / 512 : ℝ) * (x₀ ^ (1 / 3 : ℝ)) ^ 2 := by
      have h1 := pow_le_pow_left₀ hψ_pos.le hψ_le 2
      calc ψ ^ 2 / 2 ≤ (9 / 16 * x₀ ^ (1 / 3 : ℝ)) ^ 2 / 2 := by gcongr
        _ = (81 / 512 : ℝ) * (x₀ ^ (1 / 3 : ℝ)) ^ 2 := by ring
    have hterm2 : Real.pi * x₀ / (x₀ + b) ≤ Real.pi * (x₀ ^ (1 / 3 : ℝ)) ^ 2 := by
      rw [← h23, mul_div_assoc]; exact mul_le_mul_of_nonneg_left hx₀_div Real.pi_pos.le
    have h1 : (2 / Real.pi ^ 2) * δ ^ 2 ≤ (81 / 512 + Real.pi) * (x₀ ^ (1 / 3 : ℝ)) ^ 2 := by
      calc (2 / Real.pi ^ 2) * δ ^ 2 ≤ ψ ^ 2 / 2 + Real.pi * x₀ / (x₀ + b) := hδ_quad
        _ ≤ (81 / 512 : ℝ) * (x₀ ^ (1 / 3 : ℝ)) ^ 2 + Real.pi * (x₀ ^ (1 / 3 : ℝ)) ^ 2 :=
            add_le_add hsq_ψ hterm2
        _ = (81 / 512 + Real.pi) * (x₀ ^ (1 / 3 : ℝ)) ^ 2 := by ring
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ Real.pi ^ 2 / 2)
    rw [show Real.pi ^ 2 / 2 * (2 / Real.pi ^ 2 * δ ^ 2) = δ ^ 2 by
      field_simp [Real.pi_pos.ne'], ← mul_assoc] at h2
    have hnum_pi : Real.pi ^ 2 / 2 * (81 / 512 + Real.pi) ≤ 25 := by
      have hpi0 := Real.pi_pos.le; have hpi1 := Real.pi_lt_d2.le
      calc Real.pi ^ 2 / 2 * (81 / 512 + Real.pi) ≤ 3.15 ^ 2 / 2 * (81 / 512 + 3.15) := by gcongr
        _ ≤ 25 := by norm_num
    have hrt := Real.sqrt_le_sqrt (h2.trans (mul_le_mul_of_nonneg_right hnum_pi (sq_nonneg _)))
    rwa [Real.sqrt_sq hδ_pos.le,
      show 25 * (x₀ ^ (1 / 3 : ℝ)) ^ 2 = (5 * x₀ ^ (1 / 3 : ℝ)) ^ 2 by ring,
      Real.sqrt_sq (mul_nonneg (by norm_num) hb_rpow_pos.le)] at hrt
  have hcosψ_ge : (1 / 2 : ℝ) ≤ Real.cos ψ := by
    rw [← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi hψ_pos.le (by linarith [Real.pi_pos])
      (by linarith [hψ_le_qtr, two_le_pi_cfa])
  have hcos_sum_ge : (1 / 2 : ℝ) ≤ Real.cos ((ψ + α) / 2) :=
    hcosψ_ge.trans (Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [hψ_pos, hα_mem.1])
      (by linarith [hψ_mem.2]) (by linarith [hα_mem.2]))
  have hcos_diff_ge : (1 / (4 * Real.pi)) * (x₀ / ψ) ≤ Real.cos ψ - Real.cos δ := by
    rw [hcosδ, show Real.cos ψ - Real.sin α / Real.tan ψ =
        Real.cos ψ * (Real.sin ψ - Real.sin α) / Real.sin ψ by
      rw [Real.tan_eq_sin_div_cos]; field_simp [hsinψ_pos.ne', hcosψ_pos.ne']]
    have hdiff : Real.sin ψ - Real.sin α = 2 * Real.sin (x₀ / 4) * Real.cos ((ψ + α) / 2) := by
      rw [Real.sin_sub_sin, show (ψ - α) / 2 = x₀ / 4 by dsimp [ψ, α]; ring]
    have hsin_x0 : x₀ / (2 * Real.pi) ≤ Real.sin (x₀ / 4) := by
      have h := Real.mul_le_sin (x := x₀ / 4) (by linarith [hx₀.1]) (by linarith [hx₀_lt_pi])
      rwa [show 2 / Real.pi * (x₀ / 4) = x₀ / (2 * Real.pi) by
        field_simp [Real.pi_pos.ne']; ring] at h
    have hx₀_nn : 0 ≤ x₀ := hx₀.1.le
    have hnum_ge : (1 / (4 * Real.pi)) * x₀ ≤ Real.cos ψ * (Real.sin ψ - Real.sin α) := by
      rw [hdiff]
      have hsx0_nn : 0 ≤ Real.sin (x₀ / 4) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hx₀_lt_pi])
      have h2 : 1 / 2 * (2 * (x₀ / (2 * Real.pi)) * (1 / 2)) ≤
          Real.cos ψ * (2 * Real.sin (x₀ / 4) * Real.cos ((ψ + α) / 2)) := by
        have h_inner : 2 * (x₀ / (2 * Real.pi)) * (1 / 2) ≤
            2 * Real.sin (x₀ / 4) * Real.cos ((ψ + α) / 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsin_x0 zero_le_two) hcos_sum_ge
            (by norm_num) (mul_nonneg zero_le_two hsx0_nn)
        exact mul_le_mul hcosψ_ge h_inner
          (mul_nonneg (mul_nonneg zero_le_two (div_nonneg hx₀_nn (by positivity))) (by norm_num))
          (by linarith)
      calc (1 / (4 * Real.pi)) * x₀ = 1 / 2 * (2 * (x₀ / (2 * Real.pi)) * (1 / 2)) := by
            field_simp [Real.pi_pos.ne']; ring
        _ ≤ _ := h2
    exact (div_le_div₀ (by positivity) hnum_ge hsinψ_pos (Real.sin_le hψ_pos.le)).trans'
      (by rw [mul_div_assoc])
  have hcos_diff_le : Real.cos ψ - Real.cos δ ≤ (1 / 2 : ℝ) * (δ - ψ) * (δ + ψ) := by
    rw [Real.cos_sub_cos, show (ψ + δ) / 2 = (δ + ψ) / 2 by ring,
      show (ψ - δ) / 2 = -((δ - ψ) / 2) by ring, Real.sin_neg]
    have h1 := Real.sin_le (by linarith [hψ_pos, hδ_pos] : 0 ≤ (δ + ψ) / 2)
    have h2 := Real.sin_le (by linarith [hψ_lt_δ] : 0 ≤ (δ - ψ) / 2)
    have hs1 : 0 ≤ Real.sin ((δ + ψ) / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hψ_pos, hδ_pos])
        (by linarith [hψ_mem.2, hδ_lt_pi2])
    have hs2 : 0 ≤ Real.sin ((δ - ψ) / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hψ_lt_δ])
        (by linarith [hδ_lt_pi2, hψ_pos, Real.pi_pos])
    calc -2 * Real.sin ((δ + ψ) / 2) * -Real.sin ((δ - ψ) / 2)
        = 2 * Real.sin ((δ + ψ) / 2) * Real.sin ((δ - ψ) / 2) := by ring
      _ ≤ 2 * ((δ + ψ) / 2) * ((δ - ψ) / 2) := by gcongr
      _ = (1 / 2 : ℝ) * (δ - ψ) * (δ + ψ) := by ring
  have hδpψ_le : δ + ψ ≤ 6 * x₀ ^ (1 / 3 : ℝ) := by linarith only [hδ_le_ub, hψ_le, hb_rpow_pos]
  have hδmψ_ge : (1 / 40 : ℝ) * x₀ ^ (1 / 3 : ℝ) ≤ δ - ψ := by
    have hpow2 : (x₀ ^ (1 / 3 : ℝ)) ^ 2 = x₀ ^ (2 / 3 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx₀.1.le]; norm_num
    have h40 : x₀ ^ (1 / 3 : ℝ) * x₀ ^ (2 / 3 : ℝ) = x₀ := by
      rw [← Real.rpow_add hx₀.1]; norm_num
    have hψ_prod : ψ * (δ + ψ) ≤ (9 / 16 * 6) * (x₀ ^ (1 / 3 : ℝ)) ^ 2 := by
      have := mul_le_mul hψ_le hδpψ_le (by linarith only [hδ_pos, hψ_pos])
        (mul_nonneg (by norm_num) hb_rpow_pos.le)
      linarith only [this]
    have h_lhs : x₀ / (2 * Real.pi) ≤ ψ * (δ - ψ) * (δ + ψ) := by
      have h3 := mul_le_mul_of_nonneg_left (hcos_diff_ge.trans hcos_diff_le)
        (mul_nonneg zero_le_two hψ_pos.le)
      calc x₀ / (2 * Real.pi) = 2 * ψ * ((1 / (4 * Real.pi)) * (x₀ / ψ)) := by
            field_simp [Real.pi_pos.ne', hψ_pos.ne']; ring
        _ ≤ 2 * ψ * ((1 / 2 : ℝ) * (δ - ψ) * (δ + ψ)) := h3
        _ = ψ * (δ - ψ) * (δ + ψ) := by ring
    have hpi_lt := Real.pi_lt_four
    have hcmp : (1 / 40 : ℝ) * x₀ ^ (1 / 3 : ℝ) * (9 / 16 * 6 * (x₀ ^ (1 / 3 : ℝ)) ^ 2) <
        x₀ / (2 * Real.pi) := by
      rw [show (1 / 40 : ℝ) * x₀ ^ (1 / 3 : ℝ) * (9 / 16 * 6 * (x₀ ^ (1 / 3 : ℝ)) ^ 2) =
          (27 / 320 : ℝ) * (x₀ ^ (1 / 3 : ℝ) * (x₀ ^ (1 / 3 : ℝ)) ^ 2) by ring, hpow2, h40]
      have hc : (27 / 320 : ℝ) < 1 / (2 * Real.pi) := by
        rw [lt_div_iff₀ (mul_pos zero_lt_two Real.pi_pos)]; linarith only [hpi_lt]
      simpa only [div_eq_mul_inv, one_mul, mul_comm x₀ _] using mul_lt_mul_of_pos_right hc hx₀.1
    by_contra! hlt
    have hprod_le : ψ * (δ - ψ) * (δ + ψ) ≤
        (1 / 40 : ℝ) * x₀ ^ (1 / 3 : ℝ) * (9 / 16 * 6 * (x₀ ^ (1 / 3 : ℝ)) ^ 2) := by
      rw [show ψ * (δ - ψ) * (δ + ψ) = (δ - ψ) * (ψ * (δ + ψ)) by ring]
      exact mul_le_mul hlt.le hψ_prod (mul_nonneg hψ_pos.le (add_pos hδ_pos hψ_pos).le)
        (mul_nonneg (by norm_num) hb_rpow_pos.le)
    linarith only [h_lhs, hprod_le, hcmp]
  have hψpδ_le_halfpi : ψ + δ ≤ Real.pi / 2 := by
    have : ψ + δ ≤ 3 / 2 := by linarith only [hδ_le_ub, hψ_le, hb_rpow_le]
    linarith only [this, Real.pi_gt_three]
  have hδmψ_le_halfpi : δ - ψ ≤ Real.pi / 2 := by linarith only [hδ_lt_pi2, hψ_pos]
  have hω₁_lb : (1 / 100 : ℝ) * x₀ ^ (1 / 3 : ℝ) ≤
      fputDispersion (fputResonantMap (x₀ : T) ((2 * Real.pi - b : ℝ) : T)) := by
    rw [hω₁_eq, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      (hψpδ_le_halfpi.trans (by linarith [Real.pi_pos])))]
    have h1 := Real.mul_le_sin (x := ψ + δ) (by positivity) hψpδ_le_halfpi
    have hpi_lt := Real.pi_lt_four
    have h2 : (1 / 100 : ℝ) * x₀ ^ (1 / 3 : ℝ) ≤ 2 / Real.pi * (ψ + δ) := by
      have hge : (1 / 40 : ℝ) * x₀ ^ (1 / 3 : ℝ) ≤ ψ + δ := by linarith only [hδmψ_ge, hψ_pos]
      calc (1 / 100 : ℝ) * x₀ ^ (1 / 3 : ℝ)
          ≤ (2 / 4 : ℝ) * ((1 / 40 : ℝ) * x₀ ^ (1 / 3 : ℝ)) := by nlinarith only [hb_rpow_pos]
        _ ≤ 2 / Real.pi * (ψ + δ) := by gcongr
    exact h2.trans h1
  have hω₃_lb : (1 / 100 : ℝ) * x₀ ^ (1 / 3 : ℝ) ≤
      fputDispersion (fputFourthFreq (x₀ : T) ((2 * Real.pi - b : ℝ) : T)) := by
    rw [hω₃_eq, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith only [hψ_lt_δ])
      (hδmψ_le_halfpi.trans (by linarith [Real.pi_pos])))]
    have h1 := Real.mul_le_sin (x := δ - ψ) (by linarith only [hψ_lt_δ]) hδmψ_le_halfpi
    have hpi_lt := Real.pi_lt_four
    have h2 : (1 / 100 : ℝ) * x₀ ^ (1 / 3 : ℝ) ≤ 2 / Real.pi * (δ - ψ) := by
      calc (1 / 100 : ℝ) * x₀ ^ (1 / 3 : ℝ)
          ≤ (2 / 4 : ℝ) * ((1 / 40 : ℝ) * x₀ ^ (1 / 3 : ℝ)) := by nlinarith only [hb_rpow_pos]
        _ ≤ 2 / Real.pi * (δ - ψ) := by gcongr
    exact h2.trans h1
  exact ⟨hω₁_lb, hω₃_lb⟩

private lemma lintegral_fputResonantWeight_edge_asymptotics {x₀ : ℝ}
    (hx₀ : x₀ ∈ Ioo 0 (1 / 64 : ℝ)) :
    ENNReal.ofReal ((1 / (20000 * Real.pi ^ 2)) * x₀ ^ (5 / 3 : ℝ)) ≤
      ∫⁻ ξ₂, ENNReal.ofReal (fputResonantWeight (x₀ : T) ξ₂) ∂brillouinMeasure ∧
    ∫⁻ ξ₂, ENNReal.ofReal (fputResonantWeight (x₀ : T) ξ₂) ∂brillouinMeasure ≤
      ENNReal.ofReal ((4 * Real.sqrt 2 * Real.pi + 100 * Real.pi ^ 2) * x₀ ^ (5 / 3 : ℝ)) := by
  have hx₀_lt_pi : x₀ < Real.pi := hx₀.2.trans (by linarith [two_le_pi_cfa])
  have hx₀_mem : x₀ ∈ Ico 0 (2 * Real.pi) := ⟨hx₀.1.le, by linarith [hx₀_lt_pi, Real.pi_pos]⟩
  have hx₀_le_one : x₀ ≤ 1 := hx₀.2.le.trans (by norm_num)
  have hx₀_rpow_le : x₀ ^ (1 / 3 : ℝ) ≤ 1 / 4 := by
    have h1 := Real.rpow_le_rpow hx₀.1.le hx₀.2.le (by norm_num : (0 : ℝ) ≤ 1 / 3)
    have h64 : ((1 / 64 : ℝ) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = 1 / 64 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 64) (1 / 3 : ℝ)]
  have hx₀_le_rpow : 4 * x₀ ≤ x₀ ^ (1 / 3 : ℝ) := by
    have h1 := Real.rpow_le_rpow hx₀.1.le hx₀.2.le (by norm_num : (0 : ℝ) ≤ 2 / 3)
    have h64 : ((1 / 64 : ℝ) ^ (2 / 3 : ℝ)) ^ (3 : ℕ) = (1 / 64) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    have hle16 : x₀ ^ (2 / 3 : ℝ) ≤ 1 / 16 := by
      have : (0 : ℝ) ≤ x₀ ^ (2 / 3 : ℝ) := Real.rpow_nonneg hx₀.1.le _; nlinarith
    have h0 : 0 ≤ x₀ ^ (1 / 3 : ℝ) := Real.rpow_nonneg hx₀.1.le _
    calc 4 * x₀ = 4 * (x₀ ^ (2 / 3 : ℝ) * x₀ ^ (1 / 3 : ℝ)) := by
          rw [← Real.rpow_add hx₀.1]; norm_num
      _ ≤ 4 * ((1 / 16 : ℝ) * x₀ ^ (1 / 3 : ℝ)) := by gcongr
      _ ≤ x₀ ^ (1 / 3 : ℝ) := by linarith
  have hω₀_le : fputDispersion (x₀ : T) ≤ x₀ / 2 := by
    rw [fputDispersion_coe_Ioo ⟨hx₀.1, hx₀_lt_pi.trans (by linarith [Real.pi_pos])⟩]
    exact Real.sin_le (by linarith [hx₀.1])
  have hω₀_ge : x₀ / Real.pi ≤ fputDispersion (x₀ : T) := by
    rw [fputDispersion_coe_Ioo ⟨hx₀.1, hx₀_lt_pi.trans (by linarith [Real.pi_pos])⟩]
    exact disp_ge_linear_Icc ⟨hx₀.1.le, hx₀_lt_pi.le⟩
  rw [lintegral_brillouinMeasure_eq_setLIntegral_Ioo _ 0, zero_add]
  have href_int : ∫⁻ x₂ in Ioo Real.pi (2 * Real.pi),
        ENNReal.ofReal (fputResonantWeight (x₀ : T) (x₂ : T)) ∂volume =
      ∫⁻ b in Ioo 0 Real.pi,
        ENNReal.ofReal (fputResonantWeight (x₀ : T) ((2 * Real.pi - b : ℝ) : T)) ∂volume := by
    have hsub := setLIntegral_const_sub_Ioo (2 * Real.pi) 0 Real.pi
      (fun x₂ : ℝ ↦ ENNReal.ofReal (fputResonantWeight (x₀ : T) (x₂ : T)))
    rw [show 2 * Real.pi - Real.pi = Real.pi by ring, sub_zero] at hsub
    exact hsub.symm
  -- Lower bound via b ∈ (x₀^{1/3}, 2 x₀^{1/3}) ⊆ Ioo 0 Real.pi
  have hlow : ENNReal.ofReal ((1 / (20000 * Real.pi ^ 2)) * x₀ ^ (5 / 3 : ℝ)) ≤
      ∫⁻ x₂ in Ioo 0 (2 * Real.pi),
        ENNReal.ofReal (fputResonantWeight (x₀ : T) (x₂ : T)) ∂volume := by
    set J := Ioo (x₀ ^ (1 / 3 : ℝ)) (2 * x₀ ^ (1 / 3 : ℝ))
    have hJ_sub : J ⊆ Ioo 0 Real.pi := fun b hb ↦
      ⟨(Real.rpow_pos_of_pos hx₀.1 _).trans hb.1,
        hb.2.trans_le ((mul_le_mul_of_nonneg_left hx₀_rpow_le zero_le_two).trans
          (by linarith [two_le_pi_cfa]))⟩
    have hpt_low : ∀ b ∈ J, (1 / (20000 * Real.pi ^ 2)) * x₀ ^ (4 / 3 : ℝ) ≤
        fputResonantWeight (x₀ : T) ((2 * Real.pi - b : ℝ) : T) := fun b hb ↦ by
      have hb_cc : b ∈ Icc (x₀ ^ (1 / 3 : ℝ)) (2 * x₀ ^ (1 / 3 : ℝ)) := ⟨hb.1.le, hb.2.le⟩
      have hb_pi := hJ_sub hb
      have hω₂_ge : x₀ ^ (1 / 3 : ℝ) / Real.pi ≤
          fputDispersion ((2 * Real.pi - b : ℝ) : T) := by
        rw [fputDispersion_coe_Ioo ⟨by linarith [hb_pi.2, Real.pi_pos], by linarith [hb_pi.1]⟩,
          show (2 * Real.pi - b) / 2 = Real.pi - b / 2 by ring, Real.sin_pi_sub]
        exact (div_le_div_of_nonneg_right hb.1.le Real.pi_pos.le).trans
          (disp_ge_linear_Icc ⟨hb_pi.1.le, hb_pi.2.le⟩)
      obtain ⟨hω₁_ge, hω₃_ge⟩ := resonant_reflect_disp_lower hx₀ hb_cc
      have hF_le : fputDenominatorPlus (x₀ : T) ((2 * Real.pi - b : ℝ) : T) ≤
          4 * x₀ ^ (4 / 3 : ℝ) := by
        rw [fputDenominatorPlus_reflect_eq hx₀_mem
          ⟨hb_pi.1, hb_pi.2.le.trans (by linarith [Real.pi_pos])⟩]
        have hcos_le : |Real.cos (x₀ / 2) - Real.cos (b / 2)| ≤
            (1 / 8 : ℝ) * ((x₀ + b) * b) := by
          refine abs_cos_sub_cos_le_cfa.trans ?_
          rw [abs_of_pos (add_pos hx₀.1 hb_pi.1),
            abs_of_pos (by linarith [hb.1, hx₀_le_rpow, hx₀.1])]
          gcongr <;> linarith [hx₀.1, hb_pi.1]
        have hcos_sq : (Real.cos (x₀ / 2) - Real.cos (b / 2)) ^ 2 ≤ x₀ ^ (4 / 3 : ℝ) := by
          have h1 : |Real.cos (x₀ / 2) - Real.cos (b / 2)| ≤ (9 / 16 : ℝ) * x₀ ^ (2 / 3 : ℝ) := by
            refine hcos_le.trans ?_
            have hsum_le : x₀ + b ≤ 9 / 4 * x₀ ^ (1 / 3 : ℝ) := by linarith [hb.2, hx₀_le_rpow]
            have hmul : (x₀ + b) * b ≤ (9 / 4 * x₀ ^ (1 / 3 : ℝ)) * (2 * x₀ ^ (1 / 3 : ℝ)) :=
              mul_le_mul hsum_le hb.2.le hb_pi.1.le
                (mul_nonneg (by norm_num) (Real.rpow_nonneg hx₀.1.le _))
            have hpow : x₀ ^ (1 / 3 : ℝ) * x₀ ^ (1 / 3 : ℝ) = x₀ ^ (2 / 3 : ℝ) := by
              rw [← Real.rpow_add hx₀.1]; norm_num
            linarith [show (1 / 8 : ℝ) * ((x₀ + b) * b) ≤ (9 / 16 : ℝ) * x₀ ^ (2 / 3 : ℝ) by
              nlinarith only [hmul, hpow]]
          have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
          rw [sq_abs] at h2
          have hpow : (x₀ ^ (2 / 3 : ℝ)) ^ 2 = x₀ ^ (4 / 3 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hx₀.1.le]; norm_num
          nlinarith [Real.rpow_nonneg hx₀.1.le (4 / 3 : ℝ)]
        have hsin_le : 4 * Real.sin (x₀ / 2) * Real.sin (b / 2) ≤ 2 * x₀ ^ (4 / 3 : ℝ) := by
          have hs0 : Real.sin (x₀ / 2) ≤ x₀ / 2 := Real.sin_le (by linarith [hx₀.1])
          have hsb : Real.sin (b / 2) ≤ b / 2 := Real.sin_le (by linarith [hb_pi.1])
          have hs0_nn : 0 ≤ Real.sin (x₀ / 2) :=
            Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hx₀.1])
              (by linarith [hx₀_lt_pi, Real.pi_pos])
          have hsb_nn : 0 ≤ Real.sin (b / 2) :=
            Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hb_pi.1])
              (by linarith [hb_pi.2, Real.pi_pos])
          have hmul := mul_le_mul hs0 hsb hsb_nn (by linarith [hx₀.1])
          have hpow : x₀ * x₀ ^ (1 / 3 : ℝ) = x₀ ^ (4 / 3 : ℝ) := by
            rw [← Real.rpow_one_add' hx₀.1.le (by norm_num : (1 : ℝ) + 1 / 3 ≠ 0)]; norm_num
          nlinarith only [hmul, hpow, hb.2, hx₀.1]
        linarith [Real.rpow_nonneg hx₀.1.le (4 / 3 : ℝ)]
      have hrtF_le : Real.sqrt (fputDenominatorPlus (x₀ : T) ((2 * Real.pi - b : ℝ) : T)) ≤
          2 * x₀ ^ (2 / 3 : ℝ) := by
        have hpow : 4 * x₀ ^ (4 / 3 : ℝ) = (2 * x₀ ^ (2 / 3 : ℝ)) ^ 2 := by
          have : (x₀ ^ (2 / 3 : ℝ)) ^ 2 = x₀ ^ (4 / 3 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hx₀.1.le]; norm_num
          linarith
        rw [← Real.sqrt_sq (mul_nonneg zero_le_two (Real.rpow_nonneg hx₀.1.le _)), ← hpow]
        exact Real.sqrt_le_sqrt hF_le
      have hnum_ge : (1 / (10000 * Real.pi ^ 2)) * x₀ ^ 2 ≤
          fputDispersion (x₀ : T) *
            fputDispersion (fputResonantMap (x₀ : T) ((2 * Real.pi - b : ℝ) : T)) *
            fputDispersion ((2 * Real.pi - b : ℝ) : T) *
            fputDispersion (fputFourthFreq (x₀ : T) ((2 * Real.pi - b : ℝ) : T)) := by
        have h0_nn : 0 ≤ x₀ / Real.pi := div_nonneg hx₀.1.le Real.pi_pos.le
        have h13_nn : 0 ≤ (1 / 100 : ℝ) * x₀ ^ (1 / 3 : ℝ) :=
          mul_nonneg (by norm_num) (Real.rpow_nonneg hx₀.1.le _)
        have h2_nn : 0 ≤ x₀ ^ (1 / 3 : ℝ) / Real.pi :=
          div_nonneg (Real.rpow_nonneg hx₀.1.le _) Real.pi_pos.le
        have hprod1 := mul_le_mul hω₀_ge hω₁_ge h13_nn (fputDispersion_nonneg _)
        have hprod2 := mul_le_mul hω₂_ge hω₃_ge h13_nn (fputDispersion_nonneg _)
        have hprod := mul_le_mul hprod1 hprod2 (mul_nonneg h2_nn h13_nn)
          (mul_nonneg (fputDispersion_nonneg _) (fputDispersion_nonneg _))
        have hpow : x₀ * x₀ ^ (1 / 3 : ℝ) * (x₀ ^ (1 / 3 : ℝ) * x₀ ^ (1 / 3 : ℝ)) = x₀ ^ 2 := by
          have hsum : x₀ ^ (1 / 3 : ℝ) * (x₀ ^ (1 / 3 : ℝ) * x₀ ^ (1 / 3 : ℝ)) = x₀ := by
            rw [← Real.rpow_add hx₀.1, ← Real.rpow_add hx₀.1,
              show (1 / 3 : ℝ) + (1 / 3 + 1 / 3) = 1 by norm_num, Real.rpow_one]
          calc x₀ * x₀ ^ (1 / 3 : ℝ) * (x₀ ^ (1 / 3 : ℝ) * x₀ ^ (1 / 3 : ℝ))
              = x₀ * (x₀ ^ (1 / 3 : ℝ) * (x₀ ^ (1 / 3 : ℝ) * x₀ ^ (1 / 3 : ℝ))) := by ring
            _ = x₀ * x₀ := by rw [hsum]
            _ = x₀ ^ 2 := by ring
        calc (1 / (10000 * Real.pi ^ 2)) * x₀ ^ 2
            = (x₀ / Real.pi * ((1 / 100) * x₀ ^ (1 / 3 : ℝ))) *
                (x₀ ^ (1 / 3 : ℝ) / Real.pi * ((1 / 100) * x₀ ^ (1 / 3 : ℝ))) := by
              rw [← hpow]; ring
          _ ≤ _ := hprod.trans_eq (by ring)
      rw [fputResonantWeight_def]
      calc (1 / (20000 * Real.pi ^ 2)) * x₀ ^ (4 / 3 : ℝ)
          = ((1 / (10000 * Real.pi ^ 2)) * x₀ ^ 2) / (2 * x₀ ^ (2 / 3 : ℝ)) := by
            have hpow : x₀ ^ 2 = x₀ ^ (4 / 3 : ℝ) * x₀ ^ (2 / 3 : ℝ) := by
              rw [← Real.rpow_add hx₀.1]; norm_num
            rw [hpow]
            field_simp [Real.pi_pos.ne', (Real.rpow_pos_of_pos hx₀.1 (2 / 3 : ℝ)).ne']
            ring
        _ ≤ _ := div_le_div₀ (mul_nonneg (mul_nonneg (mul_nonneg (fputDispersion_nonneg _)
              (fputDispersion_nonneg _)) (fputDispersion_nonneg _)) (fputDispersion_nonneg _))
            hnum_ge (Real.sqrt_pos.2 (fputDenominatorPlus_pos _ _)) hrtF_le
    calc ENNReal.ofReal ((1 / (20000 * Real.pi ^ 2)) * x₀ ^ (5 / 3 : ℝ))
        = ENNReal.ofReal ((1 / (20000 * Real.pi ^ 2)) * x₀ ^ (4 / 3 : ℝ)) *
            volume J := by
          rw [Real.volume_Ioo, show 2 * x₀ ^ (1 / 3 : ℝ) - x₀ ^ (1 / 3 : ℝ) = x₀ ^ (1 / 3 : ℝ) by
            ring, ← ENNReal.ofReal_mul (mul_nonneg (by positivity) (Real.rpow_nonneg hx₀.1.le _))]
          congr 1
          rw [mul_assoc, ← Real.rpow_add hx₀.1]; norm_num
      _ = ∫⁻ _ in J, ENNReal.ofReal ((1 / (20000 * Real.pi ^ 2)) * x₀ ^ (4 / 3 : ℝ))
            ∂volume := by rw [setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ b in J, ENNReal.ofReal (fputResonantWeight (x₀ : T) ((2 * Real.pi - b : ℝ) : T))
            ∂volume :=
          setLIntegral_mono_ae' measurableSet_Ioo (ae_of_all _ fun b hb ↦
            ENNReal.ofReal_le_ofReal (hpt_low b hb))
      _ ≤ ∫⁻ b in Ioo 0 Real.pi,
            ENNReal.ofReal (fputResonantWeight (x₀ : T) ((2 * Real.pi - b : ℝ) : T)) ∂volume :=
          lintegral_mono_set hJ_sub
      _ = ∫⁻ x₂ in Ioo Real.pi (2 * Real.pi),
            ENNReal.ofReal (fputResonantWeight (x₀ : T) (x₂ : T)) ∂volume := href_int.symm
      _ ≤ ∫⁻ x₂ in Ioo 0 (2 * Real.pi),
            ENNReal.ofReal (fputResonantWeight (x₀ : T) (x₂ : T)) ∂volume :=
          lintegral_mono_set (Ioo_subset_Ioo_left Real.pi_pos.le)
  refine ⟨hlow, ?_⟩
  -- Upper bound: split Ioo 0 (2π) into Ioo 0 π ∪ {π} ∪ Ioo π (2π)
  have hsplit1 : Ioo 0 (2 * Real.pi) ⊆ Ioo 0 Real.pi ∪ ({Real.pi} ∪ Ioo Real.pi (2 * Real.pi)) :=
    fun x hx ↦ by
      rcases lt_trichotomy x Real.pi with h1 | rfl | h2
      exacts [Or.inl ⟨hx.1, h1⟩, Or.inr (Or.inl rfl), Or.inr (Or.inr ⟨h2, hx.2⟩)]
  have h_left : ∫⁻ x₂ in Ioo 0 Real.pi,
        ENNReal.ofReal (fputResonantWeight (x₀ : T) (x₂ : T)) ∂volume ≤
      ENNReal.ofReal (4 * Real.sqrt 2 * Real.pi * x₀ ^ (5 / 3 : ℝ)) := by
    have hpt : ∀ x₂ ∈ Ioo 0 Real.pi,
        fputResonantWeight (x₀ : T) (x₂ : T) ≤ 4 * Real.sqrt 2 * x₀ ^ (5 / 3 : ℝ) := fun x₂ hx₂ ↦ by
      have hden := fputDenominatorPlus_ge_half_on_square ⟨hx₀.1, hx₀_lt_pi.le⟩ ⟨hx₂.1, hx₂.2.le⟩
      have hrt : (1 / Real.sqrt 2) ≤ Real.sqrt (fputDenominatorPlus (x₀ : T) (x₂ : T)) := by
        rw [one_div, ← Real.sqrt_inv]
        exact Real.sqrt_le_sqrt (by linarith)
      have hnum : fputDispersion (x₀ : T) * fputDispersion (fputResonantMap (x₀ : T) (x₂ : T)) *
            fputDispersion (x₂ : T) * fputDispersion (fputFourthFreq (x₀ : T) (x₂ : T)) ≤
          4 * fputDispersion (x₀ : T) ^ 2 := by
        have htri := fputDispersion_triple_le (x₀ : T) (x₂ : T)
        nlinarith [fputDispersion_nonneg (x₀ : T)]
      have hω₀_pow : fputDispersion (x₀ : T) ^ 2 ≤ x₀ ^ (5 / 3 : ℝ) := by
        have h1 : fputDispersion (x₀ : T) ^ 2 ≤ x₀ ^ (2 : ℝ) := by
          have : fputDispersion (x₀ : T) ≤ x₀ := by linarith [hx₀.1]
          simpa using pow_le_pow_left₀ (fputDispersion_nonneg _) this 2
        exact h1.trans (Real.rpow_le_rpow_of_exponent_ge hx₀.1 hx₀_le_one (by norm_num))
      rw [fputResonantWeight_def]
      calc _ ≤ (4 * fputDispersion (x₀ : T) ^ 2) / (1 / Real.sqrt 2) :=
            div_le_div₀ (by positivity) hnum (by positivity) hrt
        _ = 4 * Real.sqrt 2 * fputDispersion (x₀ : T) ^ 2 := by
            rw [div_div_eq_mul_div, div_one]; ring
        _ ≤ 4 * Real.sqrt 2 * x₀ ^ (5 / 3 : ℝ) := by gcongr
    calc _ ≤ ∫⁻ _ in Ioo 0 Real.pi, ENNReal.ofReal (4 * Real.sqrt 2 * x₀ ^ (5 / 3 : ℝ)) ∂volume :=
          setLIntegral_mono_ae' measurableSet_Ioo (ae_of_all _ fun x₂ hx₂ ↦
            ENNReal.ofReal_le_ofReal (hpt x₂ hx₂))
      _ = ENNReal.ofReal (4 * Real.sqrt 2 * Real.pi * x₀ ^ (5 / 3 : ℝ)) := by
          rw [setLIntegral_const, Real.volume_Ioo, sub_zero, mul_comm,
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
  -- Right half: split Ioo 0 π at 2x₀ and x₀^{1/3}
  have h_right : ∫⁻ b in Ioo 0 Real.pi,
        ENNReal.ofReal (fputResonantWeight (x₀ : T) ((2 * Real.pi - b : ℝ) : T)) ∂volume ≤
      ENNReal.ofReal (100 * Real.pi ^ 2 * x₀ ^ (5 / 3 : ℝ)) := by
    set b₀ := x₀ ^ (1 / 3 : ℝ)
    have hsub_b : Ioo 0 Real.pi ⊆ Ioo 0 (2 * x₀) ∪ ({2 * x₀} ∪
        (Ioo (2 * x₀) b₀ ∪ ({b₀} ∪ Ioo b₀ Real.pi))) := fun b hb ↦ by
      rcases lt_trichotomy b (2 * x₀) with h1 | rfl | h2
      · exact Or.inl ⟨hb.1, h1⟩
      · exact Or.inr (Or.inl rfl)
      · rcases lt_trichotomy b b₀ with h3 | rfl | h4
        · exact Or.inr (Or.inr (Or.inl ⟨h2, h3⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h4, hb.2⟩)))
    have h_p1 : ∫⁻ b in Ioo 0 (2 * x₀),
          ENNReal.ofReal (fputResonantWeight (x₀ : T) ((2 * Real.pi - b : ℝ) : T)) ∂volume ≤
        ENNReal.ofReal (4 * Real.pi * x₀ ^ (5 / 3 : ℝ)) := by
      have hpt : ∀ b ∈ Ioo 0 (2 * x₀),
          fputResonantWeight (x₀ : T) ((2 * Real.pi - b : ℝ) : T) ≤
            Real.sqrt Real.pi * x₀ ^ (3 / 2 : ℝ) * b ^ (-(1 / 2 : ℝ)) := fun b hb ↦ by
        have hb_lt_pi : b < Real.pi :=
          hb.2.trans (by linarith [hx₀_le_rpow, hx₀_rpow_le, two_le_pi_cfa])
        have hω₂_ge : b / Real.pi ≤ fputDispersion ((2 * Real.pi - b : ℝ) : T) := by
          rw [fputDispersion_coe_Ioo ⟨by linarith [hb_lt_pi, Real.pi_pos], by linarith [hb.1]⟩,
            show (2 * Real.pi - b) / 2 = Real.pi - b / 2 by ring, Real.sin_pi_sub]
          exact disp_ge_linear_Icc ⟨hb.1.le, hb_lt_pi.le⟩
        have hω₂_pos : 0 < fputDispersion ((2 * Real.pi - b : ℝ) : T) := by
          have : 0 < b / Real.pi := div_pos hb.1 Real.pi_pos; linarith
        have hω₀_pos : 0 < fputDispersion (x₀ : T) := (fputDispersion_pos_iff _).2 (by
          rw [← toIcoTwoPi_pos_iff, toIcoTwoPi_coe_of_mem hx₀_mem]; exact hx₀.1)
        have hden :=
          two_mul_sqrt_disp_le_sqrt_fputDenominatorPlus (x₀ : T) ((2 * Real.pi - b : ℝ) : T)
        have htri := fputDispersion_triple_le (x₀ : T) ((2 * Real.pi - b : ℝ) : T)
        have hwt1 : fputResonantWeight (x₀ : T) ((2 * Real.pi - b : ℝ) : T) ≤
            2 * fputDispersion (x₀ : T) ^ (3 / 2 : ℝ) *
              fputDispersion ((2 * Real.pi - b : ℝ) : T) ^ (-(1 / 2 : ℝ)) := by
          rw [fputResonantWeight_def]
          have hnum : fputDispersion (x₀ : T) *
              fputDispersion (fputResonantMap (x₀ : T) ((2 * Real.pi - b : ℝ) : T)) *
              fputDispersion ((2 * Real.pi - b : ℝ) : T) *
              fputDispersion (fputFourthFreq (x₀ : T) ((2 * Real.pi - b : ℝ) : T)) ≤
              4 * fputDispersion (x₀ : T) ^ 2 := by nlinarith [hω₀_pos]
          refine (div_le_div₀ (by positivity) hnum (by positivity) hden).trans_eq ?_
          rw [Real.sqrt_mul hω₀_pos.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
            Real.rpow_neg hω₂_pos.le]
          have hpow : fputDispersion (x₀ : T) ^ 2 =
              fputDispersion (x₀ : T) ^ (3 / 2 : ℝ) * fputDispersion (x₀ : T) ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_add hω₀_pos]; norm_num
          rw [hpow]
          field_simp [(Real.rpow_pos_of_pos hω₀_pos (1 / 2 : ℝ)).ne',
            (Real.rpow_pos_of_pos hω₂_pos (1 / 2 : ℝ)).ne']
          ring
        refine hwt1.trans ?_
        have h0_pow : fputDispersion (x₀ : T) ^ (3 / 2 : ℝ) ≤ (x₀ / 2) ^ (3 / 2 : ℝ) :=
          Real.rpow_le_rpow hω₀_pos.le hω₀_le (by norm_num)
        have h2_pow : fputDispersion ((2 * Real.pi - b : ℝ) : T) ^ (-(1 / 2 : ℝ)) ≤
            (b / Real.pi) ^ (-(1 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (div_pos hb.1 Real.pi_pos) hω₂_ge (by norm_num)
        have h2half : (x₀ / 2) ^ (3 / 2 : ℝ) ≤ (1 / 2 : ℝ) * x₀ ^ (3 / 2 : ℝ) := by
          rw [Real.div_rpow hx₀.1.le zero_le_two]
          have h23 : (2 : ℝ) ^ (3 / 2 : ℝ) ≥ 2 := by
            simpa using Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num : (1 : ℝ) ≤ 3 / 2)
          have : (x₀ ^ (3 / 2 : ℝ)) / (2 ^ (3 / 2 : ℝ)) ≤ x₀ ^ (3 / 2 : ℝ) / 2 :=
            div_le_div_of_nonneg_left (Real.rpow_nonneg hx₀.1.le _) zero_lt_two h23
          linarith
        have hpi_neg : (b / Real.pi) ^ (-(1 / 2 : ℝ)) = Real.sqrt Real.pi * b ^ (-(1 / 2 : ℝ)) := by
          rw [Real.div_rpow hb.1.le Real.pi_pos.le, div_eq_mul_inv,
            ← Real.rpow_neg Real.pi_pos.le, neg_neg, Real.sqrt_eq_rpow]; ring
        rw [hpi_neg] at h2_pow
        have h0_nn : 0 ≤ Real.sqrt Real.pi * b ^ (-(1 / 2 : ℝ)) :=
          mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hb.1.le _)
        have hprod := mul_le_mul h0_pow h2_pow (Real.rpow_nonneg hω₂_pos.le _)
          (div_nonneg hx₀.1.le zero_le_two |> fun h ↦ Real.rpow_nonneg h _)
        calc 2 * fputDispersion (x₀ : T) ^ (3 / 2 : ℝ) *
              fputDispersion ((2 * Real.pi - b : ℝ) : T) ^ (-(1 / 2 : ℝ))
            ≤ 2 * ((x₀ / 2) ^ (3 / 2 : ℝ) * (Real.sqrt Real.pi * b ^ (-(1 / 2 : ℝ)))) := by
              rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hprod zero_le_two
          _ ≤ 2 * (((1 / 2 : ℝ) * x₀ ^ (3 / 2 : ℝ)) * (Real.sqrt Real.pi * b ^ (-(1 / 2 : ℝ)))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2half h0_nn) zero_le_two
          _ = Real.sqrt Real.pi * x₀ ^ (3 / 2 : ℝ) * b ^ (-(1 / 2 : ℝ)) := by ring
      calc _ ≤ ∫⁻ b in Ioo 0 (2 * x₀),
              ENNReal.ofReal (Real.sqrt Real.pi * x₀ ^ (3 / 2 : ℝ)) *
                ENNReal.ofReal (b ^ (-(1 / 2 : ℝ))) ∂volume :=
            setLIntegral_mono_ae' measurableSet_Ioo (ae_of_all _ fun b hb ↦ by
              rw [← ENNReal.ofReal_mul (mul_nonneg (Real.sqrt_nonneg _)
                (Real.rpow_nonneg hx₀.1.le _))]
              exact ENNReal.ofReal_le_ofReal (hpt b hb))
        _ = ENNReal.ofReal (Real.sqrt Real.pi * x₀ ^ (3 / 2 : ℝ)) *
              ∫⁻ b in Ioo 0 (2 * x₀), ENNReal.ofReal (b ^ (-(1 / 2 : ℝ))) ∂volume :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal (Real.sqrt Real.pi * x₀ ^ (3 / 2 : ℝ)) *
              ENNReal.ofReal ((2 * x₀) ^ (-(1 / 2 : ℝ) + 1) / (-(1 / 2 : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left (setLIntegral_Ioo_rpow_cfa le_rfl (by linarith [hx₀.1])
              (by norm_num)) zero_le
        _ ≤ ENNReal.ofReal (4 * Real.pi * x₀ ^ (5 / 3 : ℝ)) := by
            rw [← ENNReal.ofReal_mul (mul_nonneg (Real.sqrt_nonneg _)
              (Real.rpow_nonneg hx₀.1.le _))]
            refine ENNReal.ofReal_le_ofReal ?_
            rw [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, Real.mul_rpow zero_le_two hx₀.1.le]
            have h2sq : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
              simpa using
                Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num : (1 / 2 : ℝ) ≤ 1)
            have hrt_pi : Real.sqrt Real.pi ≤ Real.pi := by
              nth_rw 2 [← Real.sqrt_sq Real.pi_pos.le]
              exact Real.sqrt_le_sqrt (by nlinarith [Real.pi_pos, two_le_pi_cfa])
            have hx2 : x₀ ^ (3 / 2 : ℝ) * x₀ ^ (1 / 2 : ℝ) = x₀ ^ (2 : ℝ) := by
              rw [← Real.rpow_add hx₀.1]; norm_num
            have hx_ge : x₀ ^ (2 : ℝ) ≤ x₀ ^ (5 / 3 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_ge hx₀.1 hx₀_le_one (by norm_num)
            have hx2_nn : 0 ≤ x₀ ^ (2 : ℝ) := Real.rpow_nonneg hx₀.1.le _
            calc Real.sqrt Real.pi * x₀ ^ (3 / 2 : ℝ) *
                  (2 ^ (1 / 2 : ℝ) * x₀ ^ (1 / 2 : ℝ) / (1 / 2))
                = 2 * Real.sqrt Real.pi * 2 ^ (1 / 2 : ℝ) *
                    (x₀ ^ (3 / 2 : ℝ) * x₀ ^ (1 / 2 : ℝ)) := by ring
              _ ≤ 2 * Real.pi * 2 * x₀ ^ (5 / 3 : ℝ) := by rw [hx2]; gcongr
              _ = 4 * Real.pi * x₀ ^ (5 / 3 : ℝ) := by ring
    have h_p2 : ∫⁻ b in Ioo (2 * x₀) b₀,
          ENNReal.ofReal (fputResonantWeight (x₀ : T) ((2 * Real.pi - b : ℝ) : T)) ∂volume ≤
        ENNReal.ofReal (30 * x₀ ^ (5 / 3 : ℝ)) := by
      have hpt : ∀ b ∈ Ioo (2 * x₀) b₀,
          fputResonantWeight (x₀ : T) ((2 * Real.pi - b : ℝ) : T) ≤
            15 * x₀ ^ (3 / 2 : ℝ) * b ^ (-(1 / 2 : ℝ)) := fun b hb ↦ by
        have hb_pos : 0 < b := (mul_pos zero_lt_two hx₀.1).trans hb.1
        have hb_lt_pi : b < Real.pi :=
          (lt_of_lt_of_le hb.2 hx₀_rpow_le).trans (by linarith [two_le_pi_cfa])
        have hω₀_pos : 0 < fputDispersion (x₀ : T) := (fputDispersion_pos_iff _).2 (by
          rw [← toIcoTwoPi_pos_iff, toIcoTwoPi_coe_of_mem hx₀_mem]; exact hx₀.1)
        have hω₂_le : fputDispersion ((2 * Real.pi - b : ℝ) : T) ≤ b / 2 := by
          rw [fputDispersion_coe_Ioo ⟨by linarith [hb_lt_pi], by linarith [hb_pos]⟩,
            show (2 * Real.pi - b) / 2 = Real.pi - b / 2 by ring, Real.sin_pi_sub]
          exact Real.sin_le (by linarith [hb_pos])
        have hω₂_pos : 0 < fputDispersion ((2 * Real.pi - b : ℝ) : T) :=
          (fputDispersion_pos_iff _).2 (by
            rw [← toIcoTwoPi_pos_iff,
              toIcoTwoPi_coe_of_mem ⟨by linarith [hb_lt_pi], by linarith [hb_pos]⟩]
            linarith [hb_lt_pi])
        obtain ⟨hω₁_bd, hω₃_bd⟩ := resonant_reflect_disp_bound hx₀ ⟨hb.1, hb.2.le⟩
        have hden :=
          two_mul_sqrt_disp_le_sqrt_fputDenominatorPlus (x₀ : T) ((2 * Real.pi - b : ℝ) : T)
        rw [fputResonantWeight_def]
        have hnum : fputDispersion (x₀ : T) *
            fputDispersion (fputResonantMap (x₀ : T) ((2 * Real.pi - b : ℝ) : T)) *
            fputDispersion ((2 * Real.pi - b : ℝ) : T) *
            fputDispersion (fputFourthFreq (x₀ : T) ((2 * Real.pi - b : ℝ) : T)) ≤
            15 * Real.sqrt (fputDispersion (x₀ : T) * fputDispersion ((2 * Real.pi - b : ℝ) : T)) *
              (x₀ ^ (3 / 2 : ℝ) * b ^ (-(1 / 2 : ℝ))) := by
          have h13 : fputDispersion (fputResonantMap (x₀ : T) ((2 * Real.pi - b : ℝ) : T)) *
              fputDispersion (fputFourthFreq (x₀ : T) ((2 * Real.pi - b : ℝ) : T)) ≤
              30 * (x₀ / b) := by
            have := mul_le_mul hω₁_bd hω₃_bd (fputDispersion_nonneg _)
              (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
            rwa [show 5 * Real.sqrt (x₀ / b) * (6 * Real.sqrt (x₀ / b)) =
              30 * (Real.sqrt (x₀ / b) * Real.sqrt (x₀ / b)) by ring,
              Real.mul_self_sqrt (div_nonneg hx₀.1.le hb_pos.le)] at this
          have hrt_02 :
              Real.sqrt (fputDispersion (x₀ : T) * fputDispersion ((2 * Real.pi - b : ℝ) : T)) ≤
                Real.sqrt (x₀ * b) / 2 := by
            have hmul := mul_le_mul hω₀_le hω₂_le hω₂_pos.le (div_nonneg hx₀.1.le zero_le_two)
            rw [show x₀ / 2 * (b / 2) = (x₀ * b) / 4 by ring] at hmul
            refine (Real.sqrt_le_sqrt hmul).trans_eq ?_
            rw [Real.sqrt_div (mul_nonneg hx₀.1.le hb_pos.le),
              show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
          have hprod : Real.sqrt (x₀ * b) / 2 * (30 * (x₀ / b)) =
              15 * x₀ ^ (3 / 2 : ℝ) * b ^ (-(1 / 2 : ℝ)) := by
            have hx32 : x₀ ^ (1 / 2 : ℝ) * x₀ = x₀ ^ (3 / 2 : ℝ) := by
              rw [← Real.rpow_add_one hx₀.1.ne']; norm_num
            have hb12 : b ^ (1 / 2 : ℝ) * b⁻¹ = b ^ (-(1 / 2 : ℝ)) := by
              rw [← Real.rpow_neg_one, ← Real.rpow_add hb_pos]; norm_num
            calc Real.sqrt (x₀ * b) / 2 * (30 * (x₀ / b))
                = (Real.sqrt x₀ * Real.sqrt b) / 2 * (30 * (x₀ / b)) := by
                  rw [Real.sqrt_mul hx₀.1.le]
              _ = 15 * (x₀ ^ (1 / 2 : ℝ) * x₀) * (b ^ (1 / 2 : ℝ) * b⁻¹) := by
                  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]; ring
              _ = 15 * x₀ ^ (3 / 2 : ℝ) * b ^ (-(1 / 2 : ℝ)) := by rw [hx32, hb12]
          calc fputDispersion (x₀ : T) *
                fputDispersion (fputResonantMap (x₀ : T) ((2 * Real.pi - b : ℝ) : T)) *
                fputDispersion ((2 * Real.pi - b : ℝ) : T) *
                fputDispersion (fputFourthFreq (x₀ : T) ((2 * Real.pi - b : ℝ) : T))
              = (fputDispersion (x₀ : T) * fputDispersion ((2 * Real.pi - b : ℝ) : T)) *
                  (fputDispersion (fputResonantMap (x₀ : T) ((2 * Real.pi - b : ℝ) : T)) *
                    fputDispersion (fputFourthFreq (x₀ : T) ((2 * Real.pi - b : ℝ) : T))) := by ring
            _ = (Real.sqrt (fputDispersion (x₀ : T) * fputDispersion ((2 * Real.pi - b : ℝ) : T)) *
                  Real.sqrt (fputDispersion (x₀ : T) *
                    fputDispersion ((2 * Real.pi - b : ℝ) : T))) *
                  (fputDispersion (fputResonantMap (x₀ : T) ((2 * Real.pi - b : ℝ) : T)) *
                    fputDispersion (fputFourthFreq (x₀ : T) ((2 * Real.pi - b : ℝ) : T))) := by
                  rw [Real.mul_self_sqrt (mul_nonneg hω₀_pos.le hω₂_pos.le)]
            _ ≤ (Real.sqrt (fputDispersion (x₀ : T) * fputDispersion ((2 * Real.pi - b : ℝ) : T)) *
                  (Real.sqrt (x₀ * b) / 2)) * (30 * (x₀ / b)) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hrt_02 (Real.sqrt_nonneg _)) h13
                    (mul_nonneg (fputDispersion_nonneg _) (fputDispersion_nonneg _))
                    (mul_nonneg (Real.sqrt_nonneg _) (div_nonneg (Real.sqrt_nonneg _) zero_le_two))
            _ = Real.sqrt (fputDispersion (x₀ : T) * fputDispersion ((2 * Real.pi - b : ℝ) : T)) *
                  (Real.sqrt (x₀ * b) / 2 * (30 * (x₀ / b))) := by ring
            _ = 15 *
                  Real.sqrt (fputDispersion (x₀ : T) * fputDispersion ((2 * Real.pi - b : ℝ) : T)) *
                  (x₀ ^ (3 / 2 : ℝ) * b ^ (-(1 / 2 : ℝ))) := by
                  rw [hprod]; ring
        have hdiv : fputDispersion (x₀ : T) *
            fputDispersion (fputResonantMap (x₀ : T) ((2 * Real.pi - b : ℝ) : T)) *
            fputDispersion ((2 * Real.pi - b : ℝ) : T) *
            fputDispersion (fputFourthFreq (x₀ : T) ((2 * Real.pi - b : ℝ) : T)) /
            Real.sqrt (fputDenominatorPlus (x₀ : T) ((2 * Real.pi - b : ℝ) : T)) ≤
            (15 / 2 : ℝ) * (x₀ ^ (3 / 2 : ℝ) * b ^ (-(1 / 2 : ℝ))) := by
          refine (div_le_div₀ (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
              (mul_nonneg (Real.rpow_nonneg hx₀.1.le _) (Real.rpow_nonneg hb_pos.le _))) hnum
              (mul_pos zero_lt_two (Real.sqrt_pos.2 (mul_pos hω₀_pos hω₂_pos))) hden).trans_eq ?_
          have hrt_pos : 0 < Real.sqrt (fputDispersion (x₀ : T) *
              fputDispersion ((2 * Real.pi - b : ℝ) : T)) :=
            Real.sqrt_pos.2 (mul_pos hω₀_pos hω₂_pos)
          field_simp [hrt_pos.ne']
        have hnn : 0 ≤ x₀ ^ (3 / 2 : ℝ) * b ^ (-(1 / 2 : ℝ)) :=
          mul_nonneg (Real.rpow_nonneg hx₀.1.le _) (Real.rpow_nonneg hb_pos.le _)
        linarith only [hdiv, hnn]
      calc _ ≤ ∫⁻ b in Ioo (2 * x₀) b₀,
              ENNReal.ofReal (15 * x₀ ^ (3 / 2 : ℝ)) * ENNReal.ofReal (b ^ (-(1 / 2 : ℝ)))
              ∂volume :=
            setLIntegral_mono_ae' measurableSet_Ioo (ae_of_all _ fun b hb ↦ by
              rw [← ENNReal.ofReal_mul (mul_nonneg (by norm_num) (Real.rpow_nonneg hx₀.1.le _))]
              exact ENNReal.ofReal_le_ofReal (hpt b hb))
        _ = ENNReal.ofReal (15 * x₀ ^ (3 / 2 : ℝ)) *
              ∫⁻ b in Ioo (2 * x₀) b₀, ENNReal.ofReal (b ^ (-(1 / 2 : ℝ))) ∂volume :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal (15 * x₀ ^ (3 / 2 : ℝ)) *
              ENNReal.ofReal (b₀ ^ (-(1 / 2 : ℝ) + 1) / (-(1 / 2 : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left (setLIntegral_Ioo_rpow_cfa (by linarith [hx₀.1])
              (by dsimp only [b₀]; linarith [hx₀.1, hx₀_le_rpow]) (by norm_num)) zero_le
        _ = ENNReal.ofReal (30 * x₀ ^ (5 / 3 : ℝ)) := by
            rw [← ENNReal.ofReal_mul (mul_nonneg (by norm_num) (Real.rpow_nonneg hx₀.1.le _))]
            congr 1
            have hpow : x₀ ^ (3 / 2 : ℝ) * b₀ ^ (1 / 2 : ℝ) = x₀ ^ (5 / 3 : ℝ) := by
              dsimp only [b₀]
              rw [← Real.rpow_mul hx₀.1.le, ← Real.rpow_add hx₀.1]; norm_num
            rw [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, div_div_eq_mul_div, div_one]
            calc 15 * x₀ ^ (3 / 2 : ℝ) * (b₀ ^ (1 / 2 : ℝ) * 2)
                = 30 * (x₀ ^ (3 / 2 : ℝ) * b₀ ^ (1 / 2 : ℝ)) := by ring
              _ = 30 * x₀ ^ (5 / 3 : ℝ) := by rw [hpow]
    have h_p3 : ∫⁻ b in Ioo b₀ Real.pi,
          ENNReal.ofReal (fputResonantWeight (x₀ : T) ((2 * Real.pi - b : ℝ) : T)) ∂volume ≤
        ENNReal.ofReal (4 * Real.pi ^ 2 * x₀ ^ (5 / 3 : ℝ)) := by
      have hb₀_pos : 0 < b₀ := Real.rpow_pos_of_pos hx₀.1 _
      have hb₀_lt_pi : b₀ ≤ Real.pi := hx₀_rpow_le.trans (by linarith [two_le_pi_cfa])
      have hpt : ∀ b ∈ Ioo b₀ Real.pi,
          fputResonantWeight (x₀ : T) ((2 * Real.pi - b : ℝ) : T) ≤
            4 * Real.pi ^ 2 * x₀ ^ 2 * b ^ (-(2 : ℝ)) := fun b hb ↦ by
        have hbx : 0 < b - x₀ := by linarith [hb.1, hx₀_le_rpow, hx₀.1]
        have hb_half : b / 2 ≤ b - x₀ := by linarith [hb.1, hx₀_le_rpow]
        have hcos := abs_cos_sub_cos_ge_cfa ⟨hx₀.1, hx₀_lt_pi⟩ ⟨hb₀_pos.trans hb.1, hb.2⟩
        have hF_ge : (1 / (4 * Real.pi ^ 2)) * b ^ 2 ≤
            Real.sqrt (fputDenominatorPlus (x₀ : T) ((2 * Real.pi - b : ℝ) : T)) := by
          have h1 : fputDenominatorPlus (x₀ : T) ((2 * Real.pi - b : ℝ) : T) ≥
              (Real.cos (x₀ / 2) - Real.cos (b / 2)) ^ 2 := by
            rw [fputDenominatorPlus_reflect_eq hx₀_mem ⟨hb₀_pos.trans hb.1,
              hb.2.le.trans (by linarith [Real.pi_pos])⟩]
            have hs0 : 0 ≤ Real.sin (x₀ / 2) :=
              Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hx₀.1]) (by linarith [hx₀_lt_pi])
            have hsb : 0 ≤ Real.sin (b / 2) :=
              Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hb₀_pos, hb.1])
                (by linarith [hb.2, Real.pi_pos])
            linarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hs0) hsb]
          have h2 : (1 / (4 * Real.pi ^ 2)) * b ^ 2 ≤ |Real.cos (x₀ / 2) - Real.cos (b / 2)| := by
            refine hcos.trans' ?_
            rw [abs_of_pos hbx]
            calc (1 / (4 * Real.pi ^ 2)) * b ^ 2 = (1 / (2 * Real.pi ^ 2)) * b * (b / 2) := by ring
              _ ≤ (1 / (2 * Real.pi ^ 2)) * (x₀ + b) * (b - x₀) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left (by linarith [hx₀.1]) (by positivity))
                    hb_half (by linarith [hb₀_pos, hb.1])
                    (mul_nonneg (by positivity) (by linarith [hx₀.1, hb₀_pos, hb.1]))
          have hrt := Real.sqrt_le_sqrt h1
          rw [Real.sqrt_sq_eq_abs] at hrt
          exact h2.trans hrt
        have hnum : fputDispersion (x₀ : T) *
            fputDispersion (fputResonantMap (x₀ : T) ((2 * Real.pi - b : ℝ) : T)) *
            fputDispersion ((2 * Real.pi - b : ℝ) : T) *
            fputDispersion (fputFourthFreq (x₀ : T) ((2 * Real.pi - b : ℝ) : T)) ≤ x₀ ^ 2 := by
          have htri := fputDispersion_triple_le (x₀ : T) ((2 * Real.pi - b : ℝ) : T)
          have hsq : fputDispersion (x₀ : T) ^ 2 ≤ x₀ ^ 2 / 4 := by
            nlinarith [fputDispersion_nonneg (x₀ : T), hω₀_le]
          nlinarith [fputDispersion_nonneg (x₀ : T)]
        rw [fputResonantWeight_def]
        refine (div_le_div₀ (sq_nonneg x₀) hnum
            (mul_pos (div_pos zero_lt_one (mul_pos (by norm_num) (sq_pos_of_pos Real.pi_pos)))
              (sq_pos_of_pos (hb₀_pos.trans hb.1))) hF_ge).trans_eq ?_
        rw [Real.rpow_neg (hb₀_pos.trans hb.1).le, Real.rpow_two]
        field_simp [Real.pi_pos.ne', (hb₀_pos.trans hb.1).ne']
      calc _ ≤ ∫⁻ b in Ioo b₀ Real.pi,
              ENNReal.ofReal (4 * Real.pi ^ 2 * x₀ ^ 2) * ENNReal.ofReal (b ^ (-(2 : ℝ))) ∂volume :=
            setLIntegral_mono_ae' measurableSet_Ioo (ae_of_all _ fun b hb ↦ by
              rw [← ENNReal.ofReal_mul (by positivity)]; exact ENNReal.ofReal_le_ofReal (hpt b hb))
        _ = ENNReal.ofReal (4 * Real.pi ^ 2 * x₀ ^ 2) *
              ∫⁻ b in Ioo b₀ Real.pi, ENNReal.ofReal (b ^ (-(2 : ℝ))) ∂volume :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal (4 * Real.pi ^ 2 * x₀ ^ 2) * ENNReal.ofReal (b₀ ^ (-(1 : ℝ))) := by
            refine mul_le_mul_of_nonneg_left ?_ zero_le
            have hle :=
              setLIntegral_Ioo_rpow_neg_cfa hb₀_pos hb₀_lt_pi (by norm_num : -(2 : ℝ) < -1)
            rw [show -(2 : ℝ) + 1 = -1 by norm_num,
              show -(-(2 : ℝ)) - 1 = 1 by norm_num, div_one] at hle
            exact hle
        _ = ENNReal.ofReal (4 * Real.pi ^ 2 * x₀ ^ (5 / 3 : ℝ)) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1
            have hpow : x₀ ^ 2 * b₀ ^ (-(1 : ℝ)) = x₀ ^ (5 / 3 : ℝ) := by
              dsimp only [b₀]; rw [← Real.rpow_mul hx₀.1.le, ← Real.rpow_natCast x₀ 2,
                ← Real.rpow_add hx₀.1]; norm_num
            rw [mul_assoc, hpow]
    refine (lintegral_mono_set hsub_b).trans ((lintegral_union_le _ _ _).trans ?_)
    have h2 : ∫⁻ b in ({2 * x₀} : Set ℝ) ∪ (Ioo (2 * x₀) b₀ ∪ ({b₀} ∪ Ioo b₀ Real.pi)),
          ENNReal.ofReal (fputResonantWeight (x₀ : T) ((2 * Real.pi - b : ℝ) : T)) ∂volume ≤
        ENNReal.ofReal (30 * x₀ ^ (5 / 3 : ℝ)) +
          ENNReal.ofReal (4 * Real.pi ^ 2 * x₀ ^ (5 / 3 : ℝ)) := by
      refine (lintegral_union_le _ _ _).trans ?_
      rw [Measure.restrict_singleton', lintegral_zero_measure, zero_add]
      refine (lintegral_union_le _ _ _).trans (add_le_add h_p2 ?_)
      refine (lintegral_union_le _ _ _).trans ?_
      rw [Measure.restrict_singleton', lintegral_zero_measure, zero_add]
      exact h_p3
    refine (add_le_add h_p1 h2).trans ?_
    have hnn1 : 0 ≤ 4 * Real.pi * x₀ ^ (5 / 3 : ℝ) :=
      mul_nonneg (by positivity) (Real.rpow_nonneg hx₀.1.le _)
    have hnn2 : 0 ≤ 30 * x₀ ^ (5 / 3 : ℝ) :=
      mul_nonneg (by norm_num) (Real.rpow_nonneg hx₀.1.le _)
    have hnn3 : 0 ≤ 4 * Real.pi ^ 2 * x₀ ^ (5 / 3 : ℝ) :=
      mul_nonneg (by positivity) (Real.rpow_nonneg hx₀.1.le _)
    rw [← ENNReal.ofReal_add hnn2 hnn3, ← ENNReal.ofReal_add hnn1 (add_nonneg hnn2 hnn3)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hpi2 := two_le_pi_cfa
    have hpi4 := Real.pi_lt_four
    have hc_le : 4 * Real.pi + 30 + 4 * Real.pi ^ 2 ≤ 100 * Real.pi ^ 2 := by nlinarith
    have hmul := mul_le_mul_of_nonneg_right hc_le (Real.rpow_nonneg hx₀.1.le (5 / 3 : ℝ))
    linarith
  have h_rest : ∫⁻ x₂ in ({Real.pi} : Set ℝ) ∪ Ioo Real.pi (2 * Real.pi),
        ENNReal.ofReal (fputResonantWeight (x₀ : T) (x₂ : T)) ∂volume ≤
      ENNReal.ofReal (100 * Real.pi ^ 2 * x₀ ^ (5 / 3 : ℝ)) :=
    (lintegral_union_le _ _ _).trans (by
      rw [Measure.restrict_singleton', lintegral_zero_measure, zero_add, href_int]
      exact h_right)
  calc ∫⁻ x₂ in Ioo 0 (2 * Real.pi),
        ENNReal.ofReal (fputResonantWeight (x₀ : T) (x₂ : T)) ∂volume
      ≤ ∫⁻ x₂ in Ioo 0 Real.pi ∪ ({Real.pi} ∪ Ioo Real.pi (2 * Real.pi)),
          ENNReal.ofReal (fputResonantWeight (x₀ : T) (x₂ : T)) ∂volume :=
        lintegral_mono_set hsplit1
    _ ≤ ∫⁻ x₂ in Ioo 0 Real.pi,
          ENNReal.ofReal (fputResonantWeight (x₀ : T) (x₂ : T)) ∂volume +
        ∫⁻ x₂ in ({Real.pi} : Set ℝ) ∪ Ioo Real.pi (2 * Real.pi),
          ENNReal.ofReal (fputResonantWeight (x₀ : T) (x₂ : T)) ∂volume :=
        lintegral_union_le _ _ _
    _ ≤ ENNReal.ofReal (4 * Real.sqrt 2 * Real.pi * x₀ ^ (5 / 3 : ℝ)) +
        ENNReal.ofReal (100 * Real.pi ^ 2 * x₀ ^ (5 / 3 : ℝ)) := add_le_add h_left h_rest
    _ = ENNReal.ofReal ((4 * Real.sqrt 2 * Real.pi + 100 * Real.pi ^ 2) * x₀ ^ (5 / 3 : ℝ)) := by
        rw [← ENNReal.ofReal_add (mul_nonneg (by positivity) (Real.rpow_nonneg hx₀.1.le _))
          (mul_nonneg (by positivity) (Real.rpow_nonneg hx₀.1.le _))]
        congr 1; ring

/-- Sharp two-sided asymptotics `a(ξ) ~ |sin(ξ/2)|^{5/3}` for `fputCollisionFreq`
(Section 8.3, Lemma 8.3 `\label{asymptoticsmultiplier}`). -/
theorem exists_fputCollisionFreq_asymptotics {β γ : ℝ}
    (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ ξ : AddCircle (2 * Real.pi),
      c * fputDispersion ξ ^ (5 / 3 : ℝ) ≤ fputCollisionFreq β γ ξ ∧
        fputCollisionFreq β γ ξ ≤ C * fputDispersion ξ ^ (5 / 3 : ℝ) := by
  obtain ⟨cf, Cf, hcf, hle, hfb⟩ := exists_bounds_rayleighJeans_fput hpos
  have hCf : 0 < Cf := hcf.trans_le hle
  obtain ⟨Ca_bdd, hCa_bdd, ha_bdd⟩ := exists_bound_fputCollisionFreq hpos
  set K_bulk : Set T := (fun x : ℝ ↦ (x : T)) '' Icc (1 / 64 : ℝ) Real.pi
  have hK_cpct : IsCompact K_bulk := isCompact_Icc.image QuotientAddGroup.continuous_mk
  have hK_ne : K_bulk.Nonempty :=
    ⟨(Real.pi : T), Real.pi, ⟨by linarith [two_le_pi_cfa], le_rfl⟩, rfl⟩
  obtain ⟨ξ_min, hξ_min_mem, hξ_min⟩ :=
    hK_cpct.exists_isMinOn hK_ne (fputCollisionFreq_continuous hpos).continuousOn
  have hξ_min_ne : ξ_min ≠ 0 := by
    rcases hξ_min_mem with ⟨x, hx, rfl⟩
    rw [← toIcoTwoPi_pos_iff, toIcoTwoPi_coe_of_mem ⟨by linarith [hx.1],
      hx.2.trans_lt (by linarith [Real.pi_pos])⟩]
    linarith [hx.1]
  set c_bulk : ℝ := fputCollisionFreq β γ ξ_min
  have hc_bulk_pos : 0 < c_bulk := fputCollisionFreq_pos hpos hξ_min_ne
  set C_edge : ℝ := (Cf ^ 3 / cf) * (4 * Real.sqrt 2 * Real.pi + 100 * Real.pi ^ 2) *
    Real.pi ^ (5 / 3 : ℝ)
  set c_edge : ℝ := (cf ^ 3 / Cf) * (1 / (20000 * Real.pi ^ 2)) * (2 : ℝ) ^ (5 / 3 : ℝ)
  have hsin128 : 0 < Real.sin (1 / 128) :=
    Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [two_le_pi_cfa])
  set c : ℝ := min c_bulk c_edge
  set C : ℝ := max (max c C_edge) (Ca_bdd / Real.sin (1 / 128) ^ (5 / 3 : ℝ))
  have hc_pos : 0 < c := lt_min hc_bulk_pos (by positivity)
  have hc_le_C : c ≤ C := (le_max_left c C_edge).trans (le_max_left _ _)
  have hIoc_pi : ∀ x₀ ∈ Ioc 0 Real.pi,
      c * fputDispersion (x₀ : T) ^ (5 / 3 : ℝ) ≤ fputCollisionFreq β γ (x₀ : T) ∧
        fputCollisionFreq β γ (x₀ : T) ≤ C * fputDispersion (x₀ : T) ^ (5 / 3 : ℝ) := by
    intro x₀ hx₀
    have hω₀_nn : 0 ≤ fputDispersion (x₀ : T) := fputDispersion_nonneg _
    have hω₀_le1 : fputDispersion (x₀ : T) ≤ 1 := fputDispersion_le_one _
    rcases lt_or_ge x₀ (1 / 64 : ℝ) with h_edge | h_bulk
    · have hx₀_edge : x₀ ∈ Ioo 0 (1 / 64 : ℝ) := ⟨hx₀.1, h_edge⟩
      obtain ⟨hlow_I, hupp_I⟩ := lintegral_fputResonantWeight_edge_asymptotics hx₀_edge
      have hω₀_ge : x₀ / Real.pi ≤ fputDispersion (x₀ : T) := by
        rw [fputDispersion_coe_Ioo ⟨hx₀.1, hx₀.2.trans_lt (by linarith [Real.pi_pos])⟩]
        exact disp_ge_linear_Icc ⟨hx₀.1.le, hx₀.2⟩
      have hω₀_le : fputDispersion (x₀ : T) ≤ x₀ / 2 := by
        rw [fputDispersion_coe_Ioo ⟨hx₀.1, hx₀.2.trans_lt (by linarith [Real.pi_pos])⟩]
        exact Real.sin_le (by linarith [hx₀.1])
      have hpow_le_x0 :
          x₀ ^ (5 / 3 : ℝ) ≤ Real.pi ^ (5 / 3 : ℝ) * fputDispersion (x₀ : T) ^ (5 / 3 : ℝ) := by
        have h1 : (x₀ / Real.pi) ^ (5 / 3 : ℝ) ≤ fputDispersion (x₀ : T) ^ (5 / 3 : ℝ) :=
          Real.rpow_le_rpow (div_nonneg hx₀.1.le Real.pi_pos.le) hω₀_ge (by norm_num)
        rw [Real.div_rpow hx₀.1.le Real.pi_pos.le] at h1
        have := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg Real.pi_pos.le (5 / 3 : ℝ))
        rwa [mul_div_cancel₀ _ (Real.rpow_pos_of_pos Real.pi_pos _).ne'] at this
      have hx0_ge_pow :
          (2 : ℝ) ^ (5 / 3 : ℝ) * fputDispersion (x₀ : T) ^ (5 / 3 : ℝ) ≤ x₀ ^ (5 / 3 : ℝ) := by
        have h1 : (2 * fputDispersion (x₀ : T)) ^ (5 / 3 : ℝ) ≤ x₀ ^ (5 / 3 : ℝ) :=
          Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
        rwa [Real.mul_rpow zero_le_two hω₀_nn] at h1
      set F_int : T → ℝ := fun ξ₂ ↦ fputResonantWeight (x₀ : T) ξ₂ *
        (rayleighJeans fputDispersion β γ (fputResonantMap (x₀ : T) ξ₂) *
          rayleighJeans fputDispersion β γ ξ₂ *
          rayleighJeans fputDispersion β γ (fputFourthFreq (x₀ : T) ξ₂))
      have hF_nn : ∀ ξ₂, 0 ≤ F_int ξ₂ := fun ξ₂ ↦
        mul_nonneg (fputResonantWeight_nonneg _ _) (mul_nonneg (mul_nonneg
          (rayleighJeans_fput_pos hpos _).le (rayleighJeans_fput_pos hpos _).le)
          (rayleighJeans_fput_pos hpos _).le)
      have ha_eq : fputCollisionFreq β γ (x₀ : T) =
          (rayleighJeans fputDispersion β γ (x₀ : T))⁻¹ * ∫ ξ₂, F_int ξ₂ ∂brillouinMeasure := by
        rw [fputCollisionFreq_def]; dsimp only
        rw [div_eq_mul_inv, mul_comm (fputDispersion (x₀ : T)), mul_assoc, ← integral_const_mul]
        congr 1; exact integral_congr_ae (Eventually.of_forall fun ξ₂ ↦ by
          dsimp only [F_int]; rw [fputResonantWeight_def]; ring)
      have hF_m : Measurable F_int := by
        have h1m := measurable_fputResonantMap_fst (x₀ : T)
        have h3m : Measurable (fputFourthFreq (x₀ : T)) :=
          (show fputFourthFreq (x₀ : T) = fun ξ₂ ↦ (x₀ : T) + fputResonantMap (x₀ : T) ξ₂ - ξ₂ from
            funext (fputFourthFreq_def _)) ▸ ((measurable_const.add h1m).sub measurable_id)
        have hf_m := (rayleighJeans_fput_continuous hpos).measurable
        have hwm := measurable_fputResonantWeight_fst (x₀ : T)
        change Measurable fun ξ₂ ↦ fputResonantWeight (x₀ : T) ξ₂ * _
        exact hwm.mul (((hf_m.comp h1m).mul hf_m).mul (hf_m.comp h3m))
      have hF_le : ∀ ξ₂, F_int ξ₂ ≤ Cf ^ 3 * fputResonantWeight (x₀ : T) ξ₂ := fun ξ₂ ↦ by
        dsimp only [F_int]
        have hf1 := hfb (fputResonantMap (x₀ : T) ξ₂); have hf2 := hfb ξ₂
        have hf3 := hfb (fputFourthFreq (x₀ : T) ξ₂)
        have hprod : rayleighJeans fputDispersion β γ (fputResonantMap (x₀ : T) ξ₂) *
            rayleighJeans fputDispersion β γ ξ₂ *
            rayleighJeans fputDispersion β γ (fputFourthFreq (x₀ : T) ξ₂) ≤ Cf ^ 3 :=
          (mul_le_mul (mul_le_mul hf1.2 hf2.2 (hcf.trans_le hf2.1).le hCf.le) hf3.2
            (hcf.trans_le hf3.1).le (mul_nonneg hCf.le hCf.le)).trans_eq (by ring)
        rw [mul_comm (Cf ^ 3)]
        exact mul_le_mul_of_nonneg_left hprod (fputResonantWeight_nonneg _ _)
      have hF_ge : ∀ ξ₂, cf ^ 3 * fputResonantWeight (x₀ : T) ξ₂ ≤ F_int ξ₂ := fun ξ₂ ↦ by
        dsimp only [F_int]
        have hf1 := hfb (fputResonantMap (x₀ : T) ξ₂); have hf2 := hfb ξ₂
        have hf3 := hfb (fputFourthFreq (x₀ : T) ξ₂)
        have hprod : cf ^ 3 ≤ rayleighJeans fputDispersion β γ (fputResonantMap (x₀ : T) ξ₂) *
            rayleighJeans fputDispersion β γ ξ₂ *
            rayleighJeans fputDispersion β γ (fputFourthFreq (x₀ : T) ξ₂) :=
          (mul_le_mul (mul_le_mul hf1.1 hf2.1 hcf.le (hcf.trans_le hf1.1).le) hf3.1 hcf.le
            (mul_nonneg (hcf.trans_le hf1.1).le (hcf.trans_le hf2.1).le)).trans_eq' (by ring)
        rw [mul_comm (cf ^ 3)]
        exact mul_le_mul_of_nonneg_left hprod (fputResonantWeight_nonneg _ _)
      have hint_W_lt :
          ∫⁻ ξ₂, ENNReal.ofReal (fputResonantWeight (x₀ : T) ξ₂) ∂brillouinMeasure < ⊤ :=
        hupp_I.trans_lt ENNReal.ofReal_lt_top
      have hW_int : Integrable (fputResonantWeight (x₀ : T)) brillouinMeasure :=
        ⟨(measurable_fputResonantWeight_fst (x₀ : T)).aestronglyMeasurable, by
          simpa only [HasFiniteIntegral, Real.eNorm_eq_ofReal_abs,
            abs_of_nonneg (fputResonantWeight_nonneg (x₀ : T) _)] using hint_W_lt⟩
      have hF_int : Integrable F_int brillouinMeasure :=
        (hW_int.const_mul (Cf ^ 3)).mono' hF_m.aestronglyMeasurable
          (Eventually.of_forall fun ξ₂ ↦ by rw [Real.norm_of_nonneg (hF_nn ξ₂)]; exact hF_le ξ₂)
      have hW_eq_toReal : ∫ ξ₂, fputResonantWeight (x₀ : T) ξ₂ ∂brillouinMeasure =
          (∫⁻ ξ₂, ENNReal.ofReal (fputResonantWeight (x₀ : T) ξ₂) ∂brillouinMeasure).toReal :=
        integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (fputResonantWeight_nonneg _))
          (measurable_fputResonantWeight_fst _).aestronglyMeasurable
      have hW_ge_real : (1 / (20000 * Real.pi ^ 2)) * x₀ ^ (5 / 3 : ℝ) ≤
          ∫ ξ₂, fputResonantWeight (x₀ : T) ξ₂ ∂brillouinMeasure := by
        rw [hW_eq_toReal]
        exact (ENNReal.toReal_ofReal
          (mul_nonneg (by positivity) (Real.rpow_nonneg hx₀.1.le _))).symm.trans_le
          (ENNReal.toReal_mono hint_W_lt.ne hlow_I)
      have hW_le_real : ∫ ξ₂, fputResonantWeight (x₀ : T) ξ₂ ∂brillouinMeasure ≤
          (4 * Real.sqrt 2 * Real.pi + 100 * Real.pi ^ 2) * x₀ ^ (5 / 3 : ℝ) := by
        rw [hW_eq_toReal]
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hupp_I).trans_eq
          (ENNReal.toReal_ofReal (mul_nonneg (by positivity) (Real.rpow_nonneg hx₀.1.le _)))
      have ha_lb : c * fputDispersion (x₀ : T) ^ (5 / 3 : ℝ) ≤ fputCollisionFreq β γ (x₀ : T) := by
        have hc_le : c ≤ c_edge := min_le_right _ _
        have h1 : cf ^ 3 * ∫ ξ₂, fputResonantWeight (x₀ : T) ξ₂ ∂brillouinMeasure ≤
            ∫ ξ₂, F_int ξ₂ ∂brillouinMeasure := by
          rw [← integral_const_mul]
          exact integral_mono (hW_int.const_mul _) hF_int hF_ge
        have h2 : Cf⁻¹ ≤ (rayleighJeans fputDispersion β γ (x₀ : T))⁻¹ :=
          inv_anti₀ (rayleighJeans_fput_pos hpos _) (hfb (x₀ : T)).2
        calc c * fputDispersion (x₀ : T) ^ (5 / 3 : ℝ)
            ≤ c_edge * fputDispersion (x₀ : T) ^ (5 / 3 : ℝ) := by gcongr
          _ = (cf ^ 3 / Cf) * (1 / (20000 * Real.pi ^ 2)) *
                ((2 : ℝ) ^ (5 / 3 : ℝ) * fputDispersion (x₀ : T) ^ (5 / 3 : ℝ)) := by
              dsimp only [c_edge]; ring
          _ ≤ (cf ^ 3 / Cf) * (1 / (20000 * Real.pi ^ 2)) * x₀ ^ (5 / 3 : ℝ) := by gcongr
          _ = Cf⁻¹ * (cf ^ 3 * ((1 / (20000 * Real.pi ^ 2)) * x₀ ^ (5 / 3 : ℝ))) := by ring
          _ ≤ (rayleighJeans fputDispersion β γ (x₀ : T))⁻¹ *
                ∫ ξ₂, F_int ξ₂ ∂brillouinMeasure := by
              refine mul_le_mul h2 ?_
                (mul_nonneg (pow_nonneg hcf.le 3)
                  (mul_nonneg (by positivity) (Real.rpow_nonneg hx₀.1.le _)))
                (inv_nonneg.2 (rayleighJeans_fput_pos hpos _).le)
              exact h1.trans' (mul_le_mul_of_nonneg_left hW_ge_real (by positivity))
          _ = fputCollisionFreq β γ (x₀ : T) := ha_eq.symm
      have ha_ub : fputCollisionFreq β γ (x₀ : T) ≤ C * fputDispersion (x₀ : T) ^ (5 / 3 : ℝ) := by
        have hC_ge : C_edge ≤ C := (le_max_right c C_edge).trans (le_max_left _ _)
        have h1 : ∫ ξ₂, F_int ξ₂ ∂brillouinMeasure ≤
            Cf ^ 3 * ∫ ξ₂, fputResonantWeight (x₀ : T) ξ₂ ∂brillouinMeasure := by
          rw [← integral_const_mul]; exact integral_mono hF_int (hW_int.const_mul _) hF_le
        have h2 : (rayleighJeans fputDispersion β γ (x₀ : T))⁻¹ ≤ cf⁻¹ :=
          inv_anti₀ hcf (hfb (x₀ : T)).1
        rw [ha_eq]
        calc (rayleighJeans fputDispersion β γ (x₀ : T))⁻¹ * ∫ ξ₂, F_int ξ₂ ∂brillouinMeasure
            ≤ cf⁻¹ * (Cf ^ 3 * ((4 * Real.sqrt 2 * Real.pi + 100 * Real.pi ^ 2) *
                x₀ ^ (5 / 3 : ℝ))) := by
              refine mul_le_mul h2 (h1.trans (mul_le_mul_of_nonneg_left hW_le_real (by positivity)))
                (integral_nonneg fun _ ↦ hF_nn _) (inv_nonneg.2 hcf.le)
          _ ≤ cf⁻¹ * (Cf ^ 3 * ((4 * Real.sqrt 2 * Real.pi + 100 * Real.pi ^ 2) *
                (Real.pi ^ (5 / 3 : ℝ) * fputDispersion (x₀ : T) ^ (5 / 3 : ℝ)))) := by gcongr
          _ = C_edge * fputDispersion (x₀ : T) ^ (5 / 3 : ℝ) := by dsimp only [C_edge]; ring
          _ ≤ C * fputDispersion (x₀ : T) ^ (5 / 3 : ℝ) := by gcongr
      exact ⟨ha_lb, ha_ub⟩
    · have hK_mem : (x₀ : T) ∈ K_bulk := ⟨x₀, ⟨h_bulk, hx₀.2⟩, rfl⟩
      have hω₀_ge : Real.sin (1 / 128) ≤ fputDispersion (x₀ : T) := by
        rw [fputDispersion_coe_Ioo ⟨hx₀.1, hx₀.2.trans_lt (by linarith [Real.pi_pos])⟩]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
          (by linarith [hx₀.2]) (by linarith)
      have hpow_ge : Real.sin (1 / 128) ^ (5 / 3 : ℝ) ≤ fputDispersion (x₀ : T) ^ (5 / 3 : ℝ) :=
        Real.rpow_le_rpow hsin128.le hω₀_ge (by norm_num)
      have hpow_le1 : fputDispersion (x₀ : T) ^ (5 / 3 : ℝ) ≤ 1 :=
        Real.rpow_le_one hω₀_nn hω₀_le1 (by norm_num)
      refine ⟨?_, ?_⟩
      · calc c * fputDispersion (x₀ : T) ^ (5 / 3 : ℝ)
            ≤ c_bulk * 1 := mul_le_mul (min_le_left _ _) hpow_le1 (Real.rpow_nonneg hω₀_nn _)
                hc_bulk_pos.le
          _ = c_bulk := mul_one _
          _ ≤ fputCollisionFreq β γ (x₀ : T) := hξ_min hK_mem
      · calc fputCollisionFreq β γ (x₀ : T)
            ≤ Ca_bdd := ha_bdd (x₀ : T)
          _ = (Ca_bdd / Real.sin (1 / 128) ^ (5 / 3 : ℝ)) * Real.sin (1 / 128) ^ (5 / 3 : ℝ) := by
              field_simp [(Real.rpow_pos_of_pos hsin128 (5 / 3 : ℝ)).ne']
          _ ≤ C * fputDispersion (x₀ : T) ^ (5 / 3 : ℝ) :=
              mul_le_mul (le_max_right _ _) hpow_ge (by positivity)
                ((div_pos hCa_bdd (Real.rpow_pos_of_pos hsin128 _)).le.trans (le_max_right _ _))
  refine ⟨c, C, hc_pos, hc_le_C, fun ξ ↦ ?_⟩
  by_cases h₀ : ξ = 0
  · subst h₀; simp [Real.zero_rpow (by norm_num : (5 / 3 : ℝ) ≠ 0)]
  · set x := toIcoTwoPi ξ; have hx_pos : 0 < x := (toIcoTwoPi_pos_iff ξ).2 h₀
    rcases le_or_gt x Real.pi with hpi | hpi
    · have h := hIoc_pi x ⟨hx_pos, hpi⟩; rwa [coe_toIcoTwoPi] at h
    · have h_eq : ((2 * Real.pi - x : ℝ) : T) = -ξ := by
        rw [QuotientAddGroup.mk_sub, AddCircle.coe_period, zero_sub, coe_toIcoTwoPi]
      have h := hIoc_pi (2 * Real.pi - x) ⟨by linarith [toIcoTwoPi_lt_two_pi ξ], by linarith⟩
      rwa [h_eq, fputCollisionFreq_neg, fputDispersion_neg] at h

/-- Corollary of `exists_fputCollisionFreq_asymptotics` under the explicit paper hypotheses
`β > 0, γ > 0` (Section 8.3, Lemma 8.3 `\label{asymptoticsmultiplier}`). -/
theorem exists_fputCollisionFreq_asymptotics_pos {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ ξ : AddCircle (2 * Real.pi),
      c * fputDispersion ξ ^ (5 / 3 : ℝ) ≤ fputCollisionFreq β γ ξ ∧
        fputCollisionFreq β γ ξ ≤ C * fputDispersion ξ ^ (5 / 3 : ℝ) :=
  exists_fputCollisionFreq_asymptotics fun ξ ↦
    add_pos_of_nonneg_of_pos (mul_nonneg hβ.le (fputDispersion_nonneg ξ)) hγ

end CollisionFreqAsymptotics

end Papers.arxiv_2606_01358

end
end
