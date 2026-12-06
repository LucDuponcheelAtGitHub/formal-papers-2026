module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amirmohammad Farzaneh, Osvaldo Simeone,
   "Post-Selection Distributional Model Evaluation", arXiv:2603.23055 (v4),
   https://arxiv.org/abs/2603.23055. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.LambertLower
public import Papers.arxiv_2603_23055.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Width Comparison, Vovk--Sellke Bound, and Optimal Power Calibrators

Formalization of the power e-calibrator verification (Section 3.2, Eq. `eq:power_e-calibrator`),
Lemma 2 (`lemma:compare_ps_dme_split`, Eq. `eq:compare_width_general_vs_split_rho`), the
Vovk--Sellke upper bound (`eq:fvs`), non-integrability of `vovkSellkeBound`, exact inverse
`calibratorInv_vovkSellkeBound` (`eq:vs_proof`), and Corollary 2 (`cor:vs_condition`,
Eq. `eq:vs_condition`, Eq. `eq:optimal_calibrator`) of Farzaneh and Simeone,
*Post-Selection Distributional Model Evaluation* (`arXiv:2603.23055v4`), together with an explicit
counterexample for the Appendix E argmax typo in Eq. `eq:tau_argmax`
(`erratum_tau_argmax_counterexample`, `not_eq_tau_argmax`).

All declarations in this module are proved under standard Lean axioms.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Finset NNReal Topology

namespace Papers.arxiv_2603_23055

/-! ### Section 3.2: Power E-Calibrators (`eq:power_e-calibrator`) -/

section PowerCalibrator

/-- For `τ ∈ [0, 1]`, the power calibrator `powerCalibrator τ` is nonincreasing on `[0, 1]`. -/
lemma powerCalibrator_antitoneOn {τ : ℝ} (hτ₀ : 0 ≤ τ) (hτ₁ : τ ≤ 1) :
    AntitoneOn (powerCalibrator τ) (Icc (0 : ℝ) 1) := by
  rcases eq_or_lt_of_le hτ₁ with rfl | hτ₁
  · intro u₁ hu₁ u₂ hu₂ hle
    rcases eq_or_lt_of_le hu₁.1 with hzero | hpos₁
    · rw [← hzero, powerCalibrator_zero]
      exact le_top
    · have hpos₂ : 0 < u₂ := hpos₁.trans_le hle
      rw [powerCalibrator_of_mem_Ioc 1 ⟨hpos₁, hu₁.2⟩,
        powerCalibrator_of_mem_Ioc 1 ⟨hpos₂, hu₂.2⟩]
      simp
  · have hfun : powerCalibrator τ = PaperLib.ProbabilityTheory.powerPToECalibrator (1 - τ) :=
      funext (powerCalibrator_def τ)
    rw [hfun]
    exact PaperLib.ProbabilityTheory.antitoneOn_powerPToECalibrator
      ⟨sub_pos.mpr hτ₁, sub_le_self 1 hτ₀⟩

/-- For every `τ : ℝ`, `powerCalibrator τ` is upper semicontinuous on `[0, 1]`. -/
lemma powerCalibrator_upperSemicontinuousOn (τ : ℝ) :
    UpperSemicontinuousOn (powerCalibrator τ) (Icc (0 : ℝ) 1) := by
  intro x hx
  rcases eq_or_lt_of_le hx.1 with hzero | hpos
  · intro y hy
    rw [← hzero, powerCalibrator_zero] at hy
    exact absurd hy not_top_lt
  · have hcont : ContinuousWithinAt
        (fun p : ℝ ↦ ENNReal.ofReal ((1 - τ) * p ^ (-τ))) (Icc (0 : ℝ) 1) x := by
      refine (ENNReal.continuous_ofReal.continuousAt.comp ?_).continuousWithinAt
      refine continuousAt_const.mul ?_
      exact Real.continuousAt_rpow_const x (-τ) (Or.inl hpos.ne')
    have hnhds : Ioi (0 : ℝ) ∈ 𝓝[Icc (0 : ℝ) 1] x :=
      nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hpos)
    have hev : (fun p : ℝ ↦ ENNReal.ofReal ((1 - τ) * p ^ (-τ)))
        =ᶠ[𝓝[Icc (0 : ℝ) 1] x] powerCalibrator τ := by
      filter_upwards [hnhds, self_mem_nhdsWithin] with p hp₀ hpIcc
      exact (powerCalibrator_of_mem_Ioc τ ⟨hp₀, hpIcc.2⟩).symm
    have hcont' : ContinuousWithinAt (powerCalibrator τ) (Icc (0 : ℝ) 1) x :=
      hcont.congr_of_eventuallyEq hev.symm (powerCalibrator_of_mem_Ioc τ ⟨hpos, hx.2⟩)
    exact hcont'.upperSemicontinuousWithinAt

/-- Exact integral of `powerCalibrator τ` on `[0, 1]` for `τ < 1`. -/
lemma lintegral_powerCalibrator {τ : ℝ} (hτ₁ : τ < 1) :
    ∫⁻ u in Icc (0 : ℝ) 1, powerCalibrator τ u ∂volume = 1 := by
  rw [← setLIntegral_congr Ioo_ae_eq_Icc]
  have hfun : powerCalibrator τ = PaperLib.ProbabilityTheory.powerPToECalibrator (1 - τ) :=
    funext (powerCalibrator_def τ)
  rw [hfun]
  exact PaperLib.ProbabilityTheory.setLIntegral_powerPToECalibrator_Ioo (sub_pos.mpr hτ₁)

/-- Every member of the power family (Eq. `eq:power_e-calibrator`) with `τ ∈ (0, 1)` is a valid
e-calibrator in the sense of Definition 1. -/
theorem isECalibrator_powerCalibrator {τ : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ < 1) :
    IsECalibrator (powerCalibrator τ) where
  antitoneOn := powerCalibrator_antitoneOn hτ₀.le hτ₁.le
  upperSemicontinuousOn := powerCalibrator_upperSemicontinuousOn τ
  lintegral_le_one := (lintegral_powerCalibrator hτ₁).le

/-- Exact generalized inverse of `powerCalibrator τ` at level `y ≥ 1` for `τ ∈ (0, 1)`. -/
theorem calibratorInv_powerCalibrator {τ y : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ < 1) (hy : 1 ≤ y) :
    calibratorInv (powerCalibrator τ) (ENNReal.ofReal y) = ((1 - τ) / y) ^ (1 / τ) := by
  set c : ℝ := ((1 - τ) / y) ^ (1 / τ)
  have hy₀ : 0 < y := zero_lt_one.trans_le hy
  have h1τ : 0 < 1 - τ := sub_pos.mpr hτ₁
  have hdiv_pos : 0 < (1 - τ) / y := div_pos h1τ hy₀
  have hdiv_le : (1 - τ) / y ≤ 1 := (div_le_one hy₀).mpr (by linarith)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hdiv_pos _
  have hc_le : c ≤ 1 := Real.rpow_le_one hdiv_pos.le hdiv_le (by positivity)
  have hc_val : (1 - τ) * c ^ (-τ) = y := by
    have hrpow : c ^ (-τ) = ((1 - τ) / y) ^ (-1 : ℝ) := by
      dsimp [c]
      rw [← Real.rpow_mul hdiv_pos.le]
      congr 1
      field_simp [hτ₀.ne']
    rw [hrpow, Real.rpow_neg_one, inv_div]
    field_simp [h1τ.ne']
  have hc_mem : c ∈ {u : ℝ | u ∈ Icc (0 : ℝ) 1 ∧ ENNReal.ofReal y ≤ powerCalibrator τ u} := by
    refine ⟨⟨hc_pos.le, hc_le⟩, ?_⟩
    rw [powerCalibrator_of_mem_Ioc τ ⟨hc_pos, hc_le⟩, hc_val]
  rw [calibratorInv_def]
  refine le_antisymm ?_ (le_csSup ⟨1, fun _ hu ↦ hu.1.2⟩ hc_mem)
  refine csSup_le ⟨c, hc_mem⟩ fun u hu ↦ ?_
  rcases eq_or_lt_of_le hu.1.1 with hzero | hpos
  · linarith
  · have hle : y ≤ (1 - τ) * u ^ (-τ) := by
      have hof := hu.2
      rw [powerCalibrator_of_mem_Ioc τ ⟨hpos, hu.1.2⟩] at hof
      have hnn : 0 ≤ (1 - τ) * u ^ (-τ) := mul_nonneg h1τ.le (Real.rpow_nonneg hpos.le _)
      exact (ENNReal.ofReal_le_ofReal_iff hnn).mp hof
    have hurpow : u ^ τ ≤ (1 - τ) / y := by
      rw [Real.rpow_neg hpos.le, ← div_eq_mul_inv] at hle
      exact (le_div_iff₀' hy₀).mpr ((le_div_iff₀ (Real.rpow_pos_of_pos hpos τ)).mp hle)
    have hpow :=
      Real.rpow_le_rpow (Real.rpow_nonneg hpos.le τ) hurpow (by positivity : 0 ≤ 1 / τ)
    have hsimp : (u ^ τ) ^ (1 / τ) = u := by
      rw [← Real.rpow_mul hpos.le, mul_one_div_cancel hτ₀.ne', Real.rpow_one]
    exact hsimp ▸ hpow

/-- Positivity of `calibratorInv (powerCalibrator τ) (ENNReal.ofReal y)` for `τ ∈ (0, 1)` and
`y ≥ 1`. -/
lemma calibratorInv_powerCalibrator_pos {τ y : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ < 1) (hy : 1 ≤ y) :
    0 < calibratorInv (powerCalibrator τ) (ENNReal.ofReal y) := by
  rw [calibratorInv_powerCalibrator hτ₀ hτ₁ hy]
  have hy₀ : 0 < y := zero_lt_one.trans_le hy
  exact Real.rpow_pos_of_pos (div_pos (sub_pos.mpr hτ₁) hy₀) _

end PowerCalibrator

/-! ### Section 3.3: Comparing SS-DME and PS-DME (`lemma:compare_ps_dme_split`) -/

section WidthComparisonLemma

private lemma arg_gt_one {K kCard : ℕ} (hkCard : 1 ≤ kCard) (hkK : kCard ≤ K)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    1 < (K : ℝ) / (δ * (kCard : ℝ)) := by
  have hk_pos : (0 : ℝ) < (kCard : ℝ) := by exact_mod_cast hkCard
  have hle : (kCard : ℝ) ≤ (K : ℝ) := by exact_mod_cast hkK
  have hden : 0 < δ * (kCard : ℝ) := mul_pos hδ₀ hk_pos
  rw [one_lt_div hden]
  calc
    δ * (kCard : ℝ) < 1 * (kCard : ℝ) := mul_lt_mul_of_pos_right hδ₁ hk_pos
    _ = (kCard : ℝ) := one_mul _
    _ ≤ (K : ℝ) := hle

private lemma log_two_div_delta_pos {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    0 < Real.log (2 / δ) := by
  have h2 : 1 < 2 / δ := by
    rw [one_lt_div hδ₀]
    linarith
  exact Real.log_pos h2

private lemma ssWidth_pos {nEval : ℕ} (hnEval : 0 < nEval) {δ : ℝ}
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    0 < ssWidth nEval δ := by
  rw [ssWidth_def]
  refine Real.sqrt_pos.mpr ?_
  have hn : (0 : ℝ) < (nEval : ℝ) := by exact_mod_cast hnEval
  exact mul_pos (by positivity) (log_two_div_delta_pos hδ₀ hδ₁)

/-- Lemma 2 (`lemma:compare_ps_dme_split`, Eq. `eq:compare_width_general_vs_split_rho`):
for an e-calibrator `f` with `f⁻¹(K / (δ |K|)) > 0`, PS-DME achieves a strictly smaller width
than SS-DME if and only if `n_k^eval / n_k < log(2 / δ) / log(2 / f⁻¹(K / (δ |K|)))`. -/
theorem psWidthReal_lt_ssWidth_iff {f : ℝ → ℝ≥0∞} (hf : IsECalibrator f)
    {nEval nFull K kCard : ℕ} (hnEval : 0 < nEval) (hnFull : 0 < nFull)
    (hkCard : 1 ≤ kCard) (hkK : kCard ≤ K) {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hinv : 0 < calibratorInv f (ENNReal.ofReal ((K : ℝ) / (δ * (kCard : ℝ))))) :
    psWidthReal f nFull K kCard δ < ssWidth nEval δ ↔
      (nEval : ℝ) / (nFull : ℝ) <
        Real.log (2 / δ) /
          Real.log (2 / calibratorInv f (ENNReal.ofReal ((K : ℝ) / (δ * (kCard : ℝ))))) := by
  set y : ℝ := (K : ℝ) / (δ * (kCard : ℝ))
  set c : ℝ := calibratorInv f (ENNReal.ofReal y)
  have hy₁ : 1 < y := arg_gt_one hkCard hkK hδ₀ hδ₁
  have hy₀ : 0 < y := zero_lt_one.trans hy₁
  have hc_le : c ≤ 1 / y := hf.calibratorInv_le_inv hy₀
  have hc_lt1 : c < 1 := hc_le.trans_lt ((div_lt_one hy₀).mpr hy₁)
  have h2c_gt : 2 < 2 / c := by
    rw [lt_div_iff₀ hinv]
    linarith
  have hlog_c_pos : 0 < Real.log (2 / c) := Real.log_pos (by linarith)
  have hlog_A_pos : 0 < Real.log (2 / δ) := log_two_div_delta_pos hδ₀ hδ₁
  have hnE : (0 : ℝ) < (nEval : ℝ) := by exact_mod_cast hnEval
  have hnF : (0 : ℝ) < (nFull : ℝ) := by exact_mod_cast hnFull
  rw [psWidthReal_def, ssWidth_def, Real.sqrt_lt_sqrt_iff (by positivity)]
  have hmul :
      (1 / (2 * (nFull : ℝ)) * Real.log (2 / c) <
          1 / (2 * (nEval : ℝ)) * Real.log (2 / δ)) ↔
        (nEval : ℝ) * Real.log (2 / c) < (nFull : ℝ) * Real.log (2 / δ) := by
    have h1 : 1 / (2 * (nFull : ℝ)) * Real.log (2 / c) =
        ((nEval : ℝ) * Real.log (2 / c)) / (2 * (nEval : ℝ) * (nFull : ℝ)) := by
      field_simp [hnE.ne', hnF.ne']
    have h2 : 1 / (2 * (nEval : ℝ)) * Real.log (2 / δ) =
        ((nFull : ℝ) * Real.log (2 / δ)) / (2 * (nEval : ℝ) * (nFull : ℝ)) := by
      field_simp [hnE.ne', hnF.ne']
    rw [h1, h2, div_lt_div_iff_of_pos_right (by positivity)]
  rw [hmul, div_lt_div_iff₀ hnF hlog_c_pos, mul_comm (Real.log _) (nFull : ℝ)]

/-- Extended-real version of Lemma 2 (`lemma:compare_ps_dme_split`): holds without assuming
positivity of `calibratorInv f (ENNReal.ofReal (K / (δ |K|)))`, explicitly requiring positivity
on the right-hand side so that `calibratorInv = 0` yields `false ↔ false`. -/
theorem psWidth_lt_ofReal_ssWidth_iff {f : ℝ → ℝ≥0∞} (hf : IsECalibrator f)
    {nEval nFull K kCard : ℕ} (hnEval : 0 < nEval) (hnFull : 0 < nFull)
    (hkCard : 1 ≤ kCard) (hkK : kCard ≤ K) {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    psWidth f nFull K kCard δ < ENNReal.ofReal (ssWidth nEval δ) ↔
      0 < calibratorInv f (ENNReal.ofReal ((K : ℝ) / (δ * (kCard : ℝ)))) ∧
        (nEval : ℝ) / (nFull : ℝ) <
          Real.log (2 / δ) /
            Real.log (2 / calibratorInv f (ENNReal.ofReal ((K : ℝ) / (δ * (kCard : ℝ))))) := by
  set t : ℝ≥0∞ := ENNReal.ofReal ((K : ℝ) / (δ * (kCard : ℝ)))
  rcases eq_or_lt_of_le (calibratorInv_nonneg f t) with hzero | hpos
  · have hzero' : calibratorInv f t = 0 := hzero.symm
    have hps : psWidth f nFull K kCard δ = ⊤ := by simp [psWidth_def, t, hzero']
    simp [hps, hzero']
  · simp only [hpos, true_and]
    rw [psWidth_of_pos hpos, ENNReal.ofReal_lt_ofReal_iff (ssWidth_pos hnEval hδ₀ hδ₁)]
    exact psWidthReal_lt_ssWidth_iff hf hnEval hnFull hkCard hkK hδ₀ hδ₁ hpos

end WidthComparisonLemma

/-! ### Appendix E: Vovk--Sellke Upper Bound (`eq:fvs`, `eq:tau_argmax`, `eq:vs_proof`) -/

section VovkSellke

/-- Auxiliary inequality: for `τ ∈ (0, 1)` and `p ∈ (0, exp (-1)]`,
`(1 - τ) * p ^ (-τ) ≤ -exp (-1) / (p * log p)`. -/
private lemma powerCalibrator_real_le_vs {τ p : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ < 1)
    (hp₀ : 0 < p) (hp₁ : p ≤ Real.exp (-1)) :
    (1 - τ) * p ^ (-τ) ≤ -Real.exp (-1) / (p * Real.log p) := by
  have hlog_le : Real.log p ≤ -1 := by
    simpa [Real.log_exp] using Real.log_le_log hp₀ hp₁
  have hneglog_pos : 0 < -Real.log p := by linarith
  have h1τ : 0 < 1 - τ := sub_pos.mpr hτ₁
  set x : ℝ := (1 - τ) * (-Real.log p)
  have hexp_ge : x ≤ Real.exp (x - 1) := by
    linarith [Real.add_one_le_exp (x - 1)]
  have hexp_eq : Real.exp (x - 1) = p⁻¹ * Real.exp (-1) * (p ^ (-τ))⁻¹ := by
    have hsplit : x - 1 = (-Real.log p + (-1)) + (-(-τ * Real.log p)) := by
      dsimp [x]
      ring
    rw [hsplit, Real.exp_add, Real.exp_add, Real.exp_neg, Real.exp_log hp₀,
      Real.rpow_def_of_pos hp₀ (-τ), mul_comm (Real.log p) (-τ), ← Real.exp_neg]
  rw [hexp_eq] at hexp_ge
  have hrpow_pos : 0 < p ^ (-τ) := Real.rpow_pos_of_pos hp₀ (-τ)
  have hmul : (1 - τ) * (-Real.log p) * p ^ (-τ) ≤ p⁻¹ * Real.exp (-1) := by
    calc
      (1 - τ) * (-Real.log p) * p ^ (-τ)
        ≤ (p⁻¹ * Real.exp (-1) * (p ^ (-τ))⁻¹) * p ^ (-τ) :=
          mul_le_mul_of_nonneg_right hexp_ge hrpow_pos.le
      _ = p⁻¹ * Real.exp (-1) := by field_simp [hrpow_pos.ne']
  have hdiv : (1 - τ) * p ^ (-τ) ≤ (p⁻¹ * Real.exp (-1)) / (-Real.log p) := by
    rw [le_div_iff₀ hneglog_pos]
    linarith
  refine hdiv.trans_eq ?_
  field_simp [hp₀.ne', hneglog_pos.ne']

/-- Pointwise Vovk--Sellke upper bound (Eq. `eq:f_tau`): for every `τ ∈ (0, 1)` and `p ∈ [0, 1]`,
`powerCalibrator τ p ≤ vovkSellkeBound p`. -/
theorem powerCalibrator_le_vovkSellkeBound {τ p : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ < 1)
    (hp : p ∈ Icc (0 : ℝ) 1) :
    powerCalibrator τ p ≤ vovkSellkeBound p := by
  rcases eq_or_lt_of_le hp.1 with hzero | hp₀
  · rw [← hzero, powerCalibrator_zero, vovkSellkeBound_zero]
  · rw [powerCalibrator_of_mem_Ioc τ ⟨hp₀, hp.2⟩]
    by_cases hp_le : p ≤ Real.exp (-1)
    · rw [vovkSellkeBound_of_Ioc hp₀ hp_le]
      exact ENNReal.ofReal_le_ofReal (powerCalibrator_real_le_vs hτ₀ hτ₁ hp₀ hp_le)
    · have hp_gt : Real.exp (-1) < p := lt_of_not_ge hp_le
      rw [vovkSellkeBound_of_gt hp_gt, ← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      have hlog_ge : -1 ≤ Real.log p := by
        simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos (-1)) hp_gt.le
      have hrpow_le : p ^ (-τ) ≤ Real.exp τ := by
        rw [Real.rpow_def_of_pos hp₀]
        refine Real.exp_le_exp.mpr ?_
        have : (-τ) * Real.log p ≤ (-τ) * (-1) :=
          mul_le_mul_of_nonpos_left hlog_ge (neg_nonpos.mpr hτ₀.le)
        linarith
      have h1τ_le : 1 - τ ≤ Real.exp (-τ) := by
        linarith [Real.add_one_le_exp (-τ)]
      calc
        (1 - τ) * p ^ (-τ) ≤ Real.exp (-τ) * Real.exp τ :=
          mul_le_mul h1τ_le hrpow_le (Real.rpow_nonneg hp₀.le _) (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

/-- Repaired Eq. `eq:tau_argmax`: for every `p ∈ (0, e⁻¹)`, the optimal exponent
`τ* = 1 + 1 / log p` lies in `(0, 1)` and achieves `powerCalibrator τ* p = vovkSellkeBound p`. -/
theorem powerCalibrator_optimal_tau_eq_vovkSellkeBound {p : ℝ}
    (hp : p ∈ Ioo (0 : ℝ) (Real.exp (-1))) :
    1 + 1 / Real.log p ∈ Ioo (0 : ℝ) 1 ∧
      powerCalibrator (1 + 1 / Real.log p) p = vovkSellkeBound p := by
  have hlog_lt : Real.log p < -1 := by
    simpa [Real.log_exp] using Real.log_lt_log hp.1 hp.2
  have hlog_neg : Real.log p < 0 := by linarith
  have hdiv_lt : 1 / Real.log p < 0 := one_div_neg.mpr hlog_neg
  have hdiv_gt : -1 < 1 / Real.log p := by
    rw [lt_div_iff_of_neg hlog_neg]
    linarith
  refine ⟨⟨by linarith, by linarith⟩, ?_⟩
  have hp_le1 : p ≤ 1 := hp.2.le.trans (Real.exp_le_one_iff.mpr (by norm_num))
  rw [powerCalibrator_of_mem_Ioc _ ⟨hp.1, hp_le1⟩, vovkSellkeBound_of_Ioc hp.1 hp.2.le]
  congr 1
  have hrpow : p ^ (-(1 + 1 / Real.log p)) = p⁻¹ * Real.exp (-1) := by
    rw [Real.rpow_def_of_pos hp.1]
    have hmul : Real.log p * (-(1 + 1 / Real.log p)) = -Real.log p + (-1) := by
      rw [mul_neg, mul_add, mul_one, mul_one_div_cancel hlog_neg.ne]
      ring
    rw [hmul, Real.exp_add, Real.exp_neg, Real.exp_log hp.1]
  rw [hrpow]
  field_simp [hp.1.ne', hlog_neg.ne]
  ring

/-- Strict uniqueness of the repaired maximizer `τ* = 1 + 1 / log p` on `(0, e⁻¹)`: any other
`τ ∈ (0, 1)` gives strictly smaller `powerCalibrator τ p < vovkSellkeBound p`. -/
theorem powerCalibrator_lt_vovkSellkeBound_of_ne {τ p : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ < 1)
    (hp : p ∈ Ioo (0 : ℝ) (Real.exp (-1))) (hne : τ ≠ 1 + 1 / Real.log p) :
    powerCalibrator τ p < vovkSellkeBound p := by
  have hlog_lt : Real.log p < -1 := by
    simpa [Real.log_exp] using Real.log_lt_log hp.1 hp.2
  have hlog_neg : Real.log p < 0 := by linarith
  have hneglog_pos : 0 < -Real.log p := by linarith
  set x : ℝ := (1 - τ) * (-Real.log p)
  have hx1 : x - 1 ≠ 0 := by
    intro hzero
    apply hne
    have hprod : (1 - τ) * Real.log p = -1 := by
      have : (1 - τ) * (-Real.log p) = 1 := sub_eq_zero.mp hzero
      linarith
    have hsub : 1 - τ = -1 / Real.log p := (eq_div_iff hlog_neg.ne).mpr hprod
    rw [neg_div] at hsub
    linarith
  have hexp_lt : x < Real.exp (x - 1) := by
    linarith [Real.add_one_lt_exp hx1]
  have hexp_eq : Real.exp (x - 1) = p⁻¹ * Real.exp (-1) * (p ^ (-τ))⁻¹ := by
    have hsplit : x - 1 = (-Real.log p + (-1)) + (-(-τ * Real.log p)) := by
      dsimp [x]
      ring
    rw [hsplit, Real.exp_add, Real.exp_add, Real.exp_neg, Real.exp_log hp.1,
      Real.rpow_def_of_pos hp.1 (-τ), mul_comm (Real.log p) (-τ), ← Real.exp_neg]
  rw [hexp_eq] at hexp_lt
  have hrpow_pos : 0 < p ^ (-τ) := Real.rpow_pos_of_pos hp.1 (-τ)
  have hmul : (1 - τ) * (-Real.log p) * p ^ (-τ) < p⁻¹ * Real.exp (-1) := by
    calc
      (1 - τ) * (-Real.log p) * p ^ (-τ)
        < (p⁻¹ * Real.exp (-1) * (p ^ (-τ))⁻¹) * p ^ (-τ) :=
          mul_lt_mul_of_pos_right hexp_lt hrpow_pos
      _ = p⁻¹ * Real.exp (-1) := by field_simp [hrpow_pos.ne']
  have hstrict : (1 - τ) * p ^ (-τ) < -Real.exp (-1) / (p * Real.log p) := by
    have hid : (p⁻¹ * Real.exp (-1)) / (-Real.log p) = -Real.exp (-1) / (p * Real.log p) := by
      field_simp [hp.1.ne', hneglog_pos.ne']
    rw [← hid, lt_div_iff₀ hneglog_pos]
    linarith
  have hp_le1 : p ≤ 1 := hp.2.le.trans (Real.exp_le_one_iff.mpr (by norm_num))
  rw [powerCalibrator_of_mem_Ioc τ ⟨hp.1, hp_le1⟩, vovkSellkeBound_of_Ioc hp.1 hp.2.le]
  have hvs_pos : 0 < -Real.exp (-1) / (p * Real.log p) :=
    div_pos_of_neg_of_neg (neg_lt_zero.mpr (Real.exp_pos (-1)))
      (mul_neg_of_pos_of_neg hp.1 hlog_neg)
  exact (ENNReal.ofReal_lt_ofReal_iff hvs_pos).mpr hstrict

/-- Full-domain supremum characterization of the Vovk--Sellke upper bound (Eq. `eq:fvs`): for
every `p ∈ [0, 1]`, `⨆ τ : Ioo (0 : ℝ) 1, powerCalibrator τ.1 p = vovkSellkeBound p`. -/
theorem iSup_powerCalibrator_eq_vovkSellkeBound {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    ⨆ τ : Ioo (0 : ℝ) 1, powerCalibrator τ.1 p = vovkSellkeBound p := by
  refine le_antisymm ?_ ?_
  · exact iSup_le fun τ ↦ powerCalibrator_le_vovkSellkeBound τ.2.1 τ.2.2 hp
  · rcases eq_or_lt_of_le hp.1 with rfl | hp₀
    · rw [vovkSellkeBound_zero]
      have hτ : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
      calc
        (⊤ : ℝ≥0∞) = powerCalibrator (1 / 2 : ℝ) 0 := (powerCalibrator_zero _).symm
        _ ≤ ⨆ τ : Ioo (0 : ℝ) 1, powerCalibrator τ.1 0 :=
          le_iSup (fun τ : Ioo (0 : ℝ) 1 ↦ powerCalibrator τ.1 0) ⟨1 / 2, hτ⟩
    · by_cases hp_lt : p < Real.exp (-1)
      · obtain ⟨hτ_mem, hτ_eq⟩ := powerCalibrator_optimal_tau_eq_vovkSellkeBound ⟨hp₀, hp_lt⟩
        rw [← hτ_eq]
        exact le_iSup (fun τ : Ioo (0 : ℝ) 1 ↦ powerCalibrator τ.1 p)
          ⟨1 + 1 / Real.log p, hτ_mem⟩
      · have hp_ge : Real.exp (-1) ≤ p := le_of_not_gt hp_lt
        have hvs1 : vovkSellkeBound p = 1 := by
          rcases eq_or_lt_of_le hp_ge with h_eq | hp_gt
          · rw [← h_eq, vovkSellkeBound_of_Ioc (Real.exp_pos (-1)) le_rfl, Real.log_exp]
            have hnum : -Real.exp (-1) / (Real.exp (-1) * -1) = 1 := by
              have hexp : Real.exp (-1) ≠ 0 := (Real.exp_pos (-1)).ne'
              field_simp [hexp]
            rw [hnum, ENNReal.ofReal_one]
          · exact vovkSellkeBound_of_gt hp_gt
        rw [hvs1]
        refine le_of_forall_lt fun a ha ↦ ?_
        have ha_top : a ≠ ⊤ := (ha.trans ENNReal.one_lt_top).ne
        have ha_real : a.toReal < 1 := (ENNReal.toReal_lt_of_lt_ofReal (by simpa using ha))
        set τ : ℝ := (1 - a.toReal) / 2
        have hτ_pos : 0 < τ := by
          dsimp [τ]
          linarith
        have hτ_lt : τ < 1 := by
          have ha_nn : 0 ≤ a.toReal := ENNReal.toReal_nonneg
          dsimp [τ]
          linarith
        have hlog_np : Real.log p ≤ 0 := Real.log_nonpos hp₀.le hp.2
        have hrpow_ge : 1 ≤ p ^ (-τ) := by
          rw [Real.rpow_def_of_pos hp₀, Real.one_le_exp_iff]
          exact mul_nonneg_of_nonpos_of_nonpos hlog_np (neg_nonpos.mpr hτ_pos.le)
        have h1τ_nn : 0 ≤ 1 - τ := by linarith
        have hval_ge : 1 - τ ≤ (1 - τ) * p ^ (-τ) := by
          simpa using mul_le_mul_of_nonneg_left hrpow_ge h1τ_nn
        have ha_lt_1τ : a.toReal < 1 - τ := by
          dsimp [τ]
          linarith
        have hval_pos : 0 < (1 - τ) * p ^ (-τ) :=
          lt_of_le_of_lt ENNReal.toReal_nonneg (ha_lt_1τ.trans_le hval_ge)
        have ha_lt_sup : a < powerCalibrator τ p := by
          rw [powerCalibrator_of_mem_Ioc τ ⟨hp₀, hp.2⟩, ← ENNReal.ofReal_toReal ha_top]
          exact (ENNReal.ofReal_lt_ofReal_iff hval_pos).mpr (ha_lt_1τ.trans_le hval_ge)
        exact ha_lt_sup.trans_le
          (le_iSup (fun τ' : Ioo (0 : ℝ) 1 ↦ powerCalibrator τ'.1 p) ⟨τ, ⟨hτ_pos, hτ_lt⟩⟩)

/-- No single `τ ∈ (0, 1)` maximizes `powerCalibrator τ p` uniformly over all `p ∈ [0, 1]`
(Section 3.2). -/
theorem not_exists_tau_forall_powerCalibrator_ge :
    ¬ ∃ τ ∈ Ioo (0 : ℝ) 1, ∀ p ∈ Icc (0 : ℝ) 1, ∀ τ' ∈ Ioo (0 : ℝ) 1,
      powerCalibrator τ' p ≤ powerCalibrator τ p := by
  rintro ⟨τ, hτ, hmax⟩
  set p₁ : ℝ := Real.exp (-2)
  set p₂ : ℝ := Real.exp (-3)
  have hp₁_Ioo : p₁ ∈ Ioo (0 : ℝ) (Real.exp (-1)) :=
    ⟨Real.exp_pos (-2), Real.exp_lt_exp.mpr (by norm_num)⟩
  have hp₂_Ioo : p₂ ∈ Ioo (0 : ℝ) (Real.exp (-1)) :=
    ⟨Real.exp_pos (-3), Real.exp_lt_exp.mpr (by norm_num)⟩
  have hexp_lt1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hp₁_Icc : p₁ ∈ Icc (0 : ℝ) 1 := ⟨hp₁_Ioo.1.le, hp₁_Ioo.2.le.trans hexp_lt1.le⟩
  have hp₂_Icc : p₂ ∈ Icc (0 : ℝ) 1 := ⟨hp₂_Ioo.1.le, hp₂_Ioo.2.le.trans hexp_lt1.le⟩
  obtain ⟨hτ₁_mem, hτ₁_eq⟩ := powerCalibrator_optimal_tau_eq_vovkSellkeBound hp₁_Ioo
  obtain ⟨hτ₂_mem, hτ₂_eq⟩ := powerCalibrator_optimal_tau_eq_vovkSellkeBound hp₂_Ioo
  have hlog₁ : 1 + 1 / Real.log p₁ = (1 / 2 : ℝ) := by
    dsimp [p₁]
    rw [Real.log_exp]
    norm_num
  have hlog₂ : 1 + 1 / Real.log p₂ = (2 / 3 : ℝ) := by
    dsimp [p₂]
    rw [Real.log_exp]
    norm_num
  by_cases hne₁ : τ ≠ 1 + 1 / Real.log p₁
  · have hlt := powerCalibrator_lt_vovkSellkeBound_of_ne hτ.1 hτ.2 hp₁_Ioo hne₁
    rw [← hτ₁_eq] at hlt
    exact not_lt_of_ge (hmax p₁ hp₁_Icc _ hτ₁_mem) hlt
  · have heq₁ : τ = 1 + 1 / Real.log p₁ := not_not.mp hne₁
    have hne₂ : τ ≠ 1 + 1 / Real.log p₂ := by
      rw [heq₁, hlog₁, hlog₂]
      norm_num
    have hlt := powerCalibrator_lt_vovkSellkeBound_of_ne hτ.1 hτ.2 hp₂_Ioo hne₂
    rw [← hτ₂_eq] at hlt
    exact not_lt_of_ge (hmax p₂ hp₂_Icc _ hτ₂_mem) hlt

/-- The Vovk--Sellke upper bound has infinite Lebesgue integral on `[0, 1]`. -/
theorem lintegral_vovkSellkeBound_eq_top :
    ∫⁻ u in Icc (0 : ℝ) 1, vovkSellkeBound u ∂volume = ⊤ := by
  rw [eq_top_iff]
  refine le_of_forall_lt fun x hx ↦ ?_
  set C : ℝ := max x.toReal 0 + 1
  have hC₁ : 1 ≤ C := by
    have : 0 ≤ max x.toReal 0 := le_max_right _ _
    linarith
  have hx_lt_C : x < ENNReal.ofReal C := by
    rw [← ENNReal.ofReal_toReal hx.ne]
    refine (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr ?_
    have : x.toReal ≤ max x.toReal 0 := le_max_left _ _
    linarith
  set b : ℝ := Real.exp (-1)
  set a : ℝ := Real.exp (-Real.exp (C * Real.exp 1))
  have he₁ : 2 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hCe : 1 < C * Real.exp 1 := by nlinarith
  have hexp_Ce : 1 < Real.exp (C * Real.exp 1) := Real.one_lt_exp_iff.mpr (by linarith)
  have ha_pos : 0 < a := Real.exp_pos _
  have hab : a < b := Real.exp_lt_exp.mpr (by linarith)
  have hb_lt1 : b < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  let F : ℝ → ℝ := fun u ↦ -Real.exp (-1) * Real.log (-Real.log u)
  let f : ℝ → ℝ := fun u ↦ -Real.exp (-1) / (u * Real.log u)
  have hderiv : ∀ u ∈ uIcc a b, HasDerivAt F (f u) u := by
    intro u hu
    rw [uIcc_of_le hab.le] at hu
    have hu₀ : u ≠ 0 := (ha_pos.trans_le hu.1).ne'
    have hlog_le : Real.log u ≤ -1 := by
      simpa [b, Real.log_exp] using Real.log_le_log (ha_pos.trans_le hu.1) hu.2
    have hneglog_ne : -Real.log u ≠ 0 := by linarith
    have h1 : HasDerivAt (fun t : ℝ ↦ -Real.log t) (-u⁻¹) u := (Real.hasDerivAt_log hu₀).neg
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.log (-Real.log t)) ((-Real.log u)⁻¹ * (-u⁻¹)) u := by
      simpa [Function.comp_def] using (Real.hasDerivAt_log hneglog_ne).comp u h1
    have h3 : HasDerivAt F (-Real.exp (-1) * ((-Real.log u)⁻¹ * (-u⁻¹))) u :=
      h2.const_mul (-Real.exp (-1))
    refine h3.congr_deriv ?_
    dsimp [f]
    field_simp [hu₀, hneglog_ne]
  have hcont : ContinuousOn f (uIcc a b) := by
    rw [uIcc_of_le hab.le]
    refine continuousOn_const.div ?_ ?_
    · refine continuousOn_id.mul (Real.continuousOn_log.mono fun u hu ↦ ?_)
      exact (ha_pos.trans_le hu.1).ne'
    · intro u hu
      have hu₀ : 0 < u := ha_pos.trans_le hu.1
      have hlog_le : Real.log u ≤ -1 := by
        simpa [b, Real.log_exp] using Real.log_le_log hu₀ hu.2
      exact mul_ne_zero hu₀.ne' (by linarith)
  have hint : IntervalIntegrable f volume a b := hcont.intervalIntegrable
  have hint_val : ∫ u in a..b, f u = C := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hFb : F b = 0 := by
      dsimp [F, b]
      simp
    have hFa : F a = -C := by
      dsimp [F, a]
      rw [Real.log_exp, neg_neg, Real.log_exp]
      have h1 : Real.exp (-1) * Real.exp 1 = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      calc
        -Real.exp (-1) * (C * Real.exp 1)
          = -C * (Real.exp (-1) * Real.exp 1) := by ring
        _ = -C := by rw [h1, mul_one]
    rw [hFb, hFa, zero_sub, neg_neg]
  have hintOn : IntegrableOn f (Ioc a b) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mp hint
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc a b)] f := by
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦ ?_
    have hu₀ : 0 < u := ha_pos.trans hu.1
    have hlog_le : Real.log u ≤ -1 := by
      simpa [b, Real.log_exp] using Real.log_le_log hu₀ hu.2
    exact div_nonneg_of_nonpos (neg_nonpos.mpr (Real.exp_pos (-1)).le)
      (mul_nonpos_of_nonneg_of_nonpos hu₀.le (by linarith))
  have hle_lint : ENNReal.ofReal C ≤ ∫⁻ u in Icc (0 : ℝ) 1, vovkSellkeBound u ∂volume := by
    calc
      ENNReal.ofReal C = ENNReal.ofReal (∫ u in a..b, f u) := by rw [hint_val]
      _ = ENNReal.ofReal (∫ u in Ioc a b, f u ∂volume) := by
          rw [intervalIntegral.integral_of_le hab.le]
      _ = ∫⁻ u in Ioc a b, ENNReal.ofReal (f u) ∂volume :=
          ofReal_integral_eq_lintegral_ofReal hintOn hnn
      _ = ∫⁻ u in Ioc a b, vovkSellkeBound u ∂volume := by
          refine setLIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
          exact (vovkSellkeBound_of_Ioc (ha_pos.trans hu.1) hu.2).symm
      _ ≤ ∫⁻ u in Icc (0 : ℝ) 1, vovkSellkeBound u ∂volume := by
          refine lintegral_mono_set fun u hu ↦ ?_
          exact ⟨(ha_pos.trans hu.1).le, hu.2.trans hb_lt1.le⟩
  exact hx_lt_C.trans_le hle_lint

/-- The Vovk--Sellke bound `vovkSellkeBound` is NOT a valid e-calibrator (Appendix E). -/
theorem not_isECalibrator_vovkSellkeBound : ¬ IsECalibrator vovkSellkeBound := by
  intro h
  have hle := h.lintegral_le_one
  rw [lintegral_vovkSellkeBound_eq_top] at hle
  exact ENNReal.top_ne_one (le_antisymm hle le_top)

/-- Exact generalized inverse of `vovkSellkeBound` at level `y > 1` (Eq. `eq:vs_proof`). -/
theorem calibratorInv_vovkSellkeBound {y : ℝ} (hy : 1 < y) :
    calibratorInv vovkSellkeBound (ENNReal.ofReal y) =
      Real.exp (Real.lambertWLower (-1 / (Real.exp 1 * y))) := by
  set c : ℝ := Real.exp (-1) / y
  have hy₀ : 0 < y := zero_lt_one.trans hy
  have hc_mem : c ∈ Ioc (0 : ℝ) (Real.exp (-1)) := by
    refine ⟨div_pos (Real.exp_pos (-1)) hy₀, ?_⟩
    exact div_le_self (Real.exp_pos (-1)).le hy.le
  have hc_lt : c < Real.exp (-1) :=
    (div_lt_iff₀ hy₀).mpr (lt_mul_of_one_lt_right (Real.exp_pos (-1)) hy)
  have hnegc_eq : -c = -1 / (Real.exp 1 * y) := by
    dsimp [c]
    rw [Real.exp_neg]
    field_simp [(Real.exp_pos 1).ne', hy₀.ne']
  have hnegc_mem : -c ∈ Ioo (-Real.exp (-1)) 0 := ⟨neg_lt_neg hc_lt, neg_lt_zero.mpr hc_mem.1⟩
  have hW_lt : Real.lambertWLower (-c) < -1 := Real.lambertWLower_lt_neg_one hnegc_mem
  set uStar : ℝ := Real.exp (Real.lambertWLower (-c))
  have huStar_pos : 0 < uStar := Real.exp_pos _
  have huStar_lt : uStar < Real.exp (-1) := Real.exp_lt_exp.mpr hW_lt
  have huStar_le1 : uStar ≤ 1 := huStar_lt.le.trans (Real.exp_le_one_iff.mpr (by norm_num))
  have huStar_mem :
      uStar ∈ {u : ℝ | u ∈ Icc (0 : ℝ) 1 ∧ ENNReal.ofReal y ≤ vovkSellkeBound u} := by
    refine ⟨⟨huStar_pos.le, huStar_le1⟩, ?_⟩
    rw [vovkSellkeBound_of_Ioc huStar_pos huStar_lt.le]
    refine ENNReal.ofReal_le_ofReal ?_
    set t : ℝ := -Real.log uStar
    have ht1 : 1 ≤ t := by
      dsimp [t, uStar]
      rw [Real.log_exp]
      linarith
    have hroot : t * Real.exp (-t) = c := by
      refine (Real.neg_mul_exp_neg_eq_iff ht1 hc_mem).mpr ?_
      dsimp [t, uStar]
      rw [Real.log_exp]
    have hsimp :
        -Real.exp (-1) / (uStar * Real.log uStar) = Real.exp (-1) / (t * Real.exp (-t)) := by
      have hexp_t : Real.exp (-t) = uStar := by
        dsimp [t]
        rw [neg_neg, Real.exp_log huStar_pos]
      rw [hexp_t]
      have hlog_neg : Real.log uStar ≠ 0 :=
        (Real.log_neg huStar_pos (huStar_lt.trans (Real.exp_lt_one_iff.mpr (by norm_num)))).ne
      dsimp [t]
      field_simp [huStar_pos.ne', hlog_neg]
    rw [hsimp, hroot]
    dsimp [c]
    have hexp_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)
    field_simp [hexp_pos.ne', hy₀.ne']
    rfl
  rw [← hnegc_eq, calibratorInv_def]
  refine le_antisymm ?_ (le_csSup ⟨1, fun _ hx ↦ hx.1.2⟩ huStar_mem)
  refine csSup_le ⟨uStar, huStar_mem⟩ fun u hu ↦ ?_
  rcases eq_or_lt_of_le hu.1.1 with hzero | hu₀
  · linarith [huStar_pos]
  · by_cases hu_exp : u ≤ Real.exp (-1)
    · have hle_real : y ≤ -Real.exp (-1) / (u * Real.log u) := by
        have hof := hu.2
        rw [vovkSellkeBound_of_Ioc hu₀ hu_exp] at hof
        have hlog_neg : Real.log u < 0 := by
          have : Real.log u ≤ -1 := by simpa [Real.log_exp] using Real.log_le_log hu₀ hu_exp
          linarith
        have hpos_rhs : 0 ≤ -Real.exp (-1) / (u * Real.log u) :=
          div_nonneg_of_nonpos (neg_nonpos.mpr (Real.exp_pos (-1)).le)
            (mul_nonpos_of_nonneg_of_nonpos hu₀.le hlog_neg.le)
        exact (ENNReal.ofReal_le_ofReal_iff hpos_rhs).mp hof
      set t : ℝ := -Real.log u
      have ht1 : 1 ≤ t := by
        have hlog_le : Real.log u ≤ -1 := by
          simpa [Real.log_exp] using Real.log_le_log hu₀ hu_exp
        dsimp [t]
        linarith
      have hexp_t : Real.exp (-t) = u := by
        dsimp [t]
        rw [neg_neg, Real.exp_log hu₀]
      have hte_pos : 0 < t * Real.exp (-t) := mul_pos (by linarith) (Real.exp_pos (-t))
      have hte_le : t * Real.exp (-t) ≤ c := by
        have hrewrite :
            -Real.exp (-1) / (u * Real.log u) = Real.exp (-1) / (t * Real.exp (-t)) := by
          rw [hexp_t]
          dsimp [t]
          field_simp [hu₀.ne', (by linarith : Real.log u ≠ 0)]
        rw [hrewrite, le_div_iff₀ hte_pos] at hle_real
        dsimp [c]
        rw [le_div_iff₀ hy₀]
        linarith
      have hW_le : -Real.lambertWLower (-c) ≤ t :=
        (Real.neg_mul_exp_neg_le_iff ht1 hc_mem).mp hte_le
      have hlog_le : Real.log u ≤ Real.lambertWLower (-c) := by
        dsimp [t] at hW_le
        linarith
      simpa [uStar, Real.exp_log hu₀] using Real.exp_le_exp.mpr hlog_le
    · have hu_gt : Real.exp (-1) < u := lt_of_not_ge hu_exp
      have hof := hu.2
      rw [vovkSellkeBound_of_gt hu_gt] at hof
      have hy_le : y ≤ 1 := by
        rw [← ENNReal.ofReal_one] at hof
        exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp hof
      exact absurd hy (not_lt.mpr hy_le)

/-- At `y ≤ 1`, `calibratorInv vovkSellkeBound (ENNReal.ofReal y) = 1` because `vovkSellkeBound`
equals `1` on `[e⁻¹, 1]`. -/
theorem calibratorInv_vovkSellkeBound_of_le_one {y : ℝ} (hy : y ≤ 1) :
    calibratorInv vovkSellkeBound (ENNReal.ofReal y) = 1 := by
  have h1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hmem : (1 : ℝ) ∈ {u : ℝ | u ∈ Icc (0 : ℝ) 1 ∧ ENNReal.ofReal y ≤ vovkSellkeBound u} := by
    refine ⟨⟨zero_le_one, le_rfl⟩, ?_⟩
    rw [vovkSellkeBound_of_gt h1, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hy
  refine le_antisymm (calibratorInv_le_one vovkSellkeBound (ENNReal.ofReal y)) ?_
  rw [calibratorInv_def]
  exact le_csSup ⟨1, fun _ hx ↦ hx.1.2⟩ hmem

end VovkSellke

/-! ### Section 3.3 / Corollary 2: Necessary and Sufficient Condition (`cor:vs_condition`) -/

section CorollaryTwo

/-- Optimal power-calibrator parameter `τ* = 1 + 1 / W_{-1}(-δ|K| / (e K))`
(Eq. `eq:optimal_calibrator` in Corollary 2). -/
def tauOptimal (K kCard : ℕ) (δ : ℝ) : ℝ :=
  1 + 1 / Real.lambertWLower (-(δ * (kCard : ℝ)) / (Real.exp 1 * (K : ℝ)))

lemma tauOptimal_def (K kCard : ℕ) (δ : ℝ) :
    tauOptimal K kCard δ =
      1 + 1 / Real.lambertWLower (-(δ * (kCard : ℝ)) / (Real.exp 1 * (K : ℝ))) := by
  rfl

private lemma arg_neg_mem_Ioo {K kCard : ℕ} (hkCard : 1 ≤ kCard) (hkK : kCard ≤ K)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    -(δ * (kCard : ℝ)) / (Real.exp 1 * (K : ℝ)) ∈ Ioo (-Real.exp (-1)) 0 := by
  have hk_pos : (0 : ℝ) < (kCard : ℝ) := by exact_mod_cast hkCard
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (hkCard.trans hkK)
  have hle : (kCard : ℝ) ≤ (K : ℝ) := by exact_mod_cast hkK
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hneg : -(δ * (kCard : ℝ)) / (Real.exp 1 * (K : ℝ)) < 0 :=
    div_neg_of_neg_of_pos (neg_lt_zero.mpr (mul_pos hδ₀ hk_pos)) (mul_pos he_pos hK_pos)
  have hgt : -Real.exp (-1) < -(δ * (kCard : ℝ)) / (Real.exp 1 * (K : ℝ)) := by
    rw [Real.exp_neg, neg_div, neg_lt_neg_iff, inv_eq_one_div,
      div_lt_div_iff₀ (mul_pos he_pos hK_pos) he_pos]
    have hlt : δ * (kCard : ℝ) < (K : ℝ) := by
      calc
        δ * (kCard : ℝ) < 1 * (kCard : ℝ) := mul_lt_mul_of_pos_right hδ₁ hk_pos
        _ = (kCard : ℝ) := one_mul _
        _ ≤ (K : ℝ) := hle
    nlinarith
  exact ⟨hgt, hneg⟩

private lemma arg_neg_eq {K kCard : ℕ} (hkCard : 1 ≤ kCard) (hkK : kCard ≤ K)
    {δ : ℝ} (hδ₀ : 0 < δ) :
    -(δ * (kCard : ℝ)) / (Real.exp 1 * (K : ℝ)) =
      -1 / (Real.exp 1 * ((K : ℝ) / (δ * (kCard : ℝ)))) := by
  have hk_pos : (0 : ℝ) < (kCard : ℝ) := by exact_mod_cast hkCard
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (hkCard.trans hkK)
  field_simp [hδ₀.ne', hk_pos.ne', hK_pos.ne', (Real.exp_pos 1).ne']

/-- Corollary 2 (`cor:vs_condition`, Eq. `eq:vs_condition`), necessity: if some power
e-calibrator `powerCalibrator τ` (`τ ∈ (0, 1)`) gives a strictly smaller PS-DME width than
SS-DME, then `(nEval : ℝ) / nFull < log(2 / δ) / (log 2 - W_{-1}(-δ|K|/(eK)))`. -/
theorem cor_vs_condition_necessary {nEval nFull K kCard : ℕ}
    (hnEval : 0 < nEval) (hnFull : 0 < nFull) (hkCard : 1 ≤ kCard) (hkK : kCard ≤ K)
    {δ τ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hτ₀ : 0 < τ) (hτ₁ : τ < 1)
    (hwidth : psWidthReal (powerCalibrator τ) nFull K kCard δ < ssWidth nEval δ) :
    (nEval : ℝ) / (nFull : ℝ) <
      Real.log (2 / δ) /
        (Real.log 2 - Real.lambertWLower (-(δ * (kCard : ℝ)) / (Real.exp 1 * (K : ℝ)))) := by
  set y : ℝ := (K : ℝ) / (δ * (kCard : ℝ))
  have hy₁ : 1 < y := arg_gt_one hkCard hkK hδ₀ hδ₁
  have hcal : IsECalibrator (powerCalibrator τ) := isECalibrator_powerCalibrator hτ₀ hτ₁
  have hinv_pos : 0 < calibratorInv (powerCalibrator τ) (ENNReal.ofReal y) :=
    calibratorInv_powerCalibrator_pos hτ₀ hτ₁ hy₁.le
  have hlemma2 := (psWidthReal_lt_ssWidth_iff hcal hnEval hnFull hkCard hkK hδ₀ hδ₁ hinv_pos).mp
    hwidth
  have hmono : calibratorInv (powerCalibrator τ) (ENNReal.ofReal y) ≤
      calibratorInv vovkSellkeBound (ENNReal.ofReal y) :=
    calibratorInv_mono_fun (fun p hp ↦ powerCalibrator_le_vovkSellkeBound hτ₀ hτ₁ hp) _
  rw [calibratorInv_vovkSellkeBound hy₁, ← arg_neg_eq hkCard hkK hδ₀] at hmono
  set w : ℝ := Real.lambertWLower (-(δ * (kCard : ℝ)) / (Real.exp 1 * (K : ℝ)))
  have hlog_eq : Real.log (2 / Real.exp w) = Real.log 2 - w := by
    rw [Real.log_div two_ne_zero (Real.exp_ne_zero w), Real.log_exp]
  have hden_pos : 0 < Real.log 2 - w := by
    have hw_neg : w < -1 := Real.lambertWLower_lt_neg_one (arg_neg_mem_Ioo hkCard hkK hδ₀ hδ₁)
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    linarith
  have hlog_le : Real.log 2 - w ≤
      Real.log (2 / calibratorInv (powerCalibrator τ) (ENNReal.ofReal y)) := by
    rw [← hlog_eq]
    refine Real.log_le_log (div_pos two_pos (Real.exp_pos w)) ?_
    exact div_le_div_of_nonneg_left zero_le_two hinv_pos hmono
  have hlogA_pos : 0 < Real.log (2 / δ) := log_two_div_delta_pos hδ₀ hδ₁
  have hquot_le :
      Real.log (2 / δ) /
          Real.log (2 / calibratorInv (powerCalibrator τ) (ENNReal.ofReal y)) ≤
        Real.log (2 / δ) / (Real.log 2 - w) :=
    div_le_div_of_nonneg_left hlogA_pos.le hden_pos hlog_le
  exact hlemma2.trans_le hquot_le

/-- For `1 ≤ kCard ≤ K` and `δ ∈ (0, 1)`, the optimal parameter `tauOptimal K kCard δ`
belongs to `(0, 1)`. -/
theorem tauOptimal_mem_Ioo {K kCard : ℕ} (hkCard : 1 ≤ kCard) (hkK : kCard ≤ K)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    tauOptimal K kCard δ ∈ Ioo (0 : ℝ) 1 := by
  rw [tauOptimal_def]
  have hw : Real.lambertWLower (-(δ * (kCard : ℝ)) / (Real.exp 1 * (K : ℝ))) < -1 :=
    Real.lambertWLower_lt_neg_one (arg_neg_mem_Ioo hkCard hkK hδ₀ hδ₁)
  have hw_neg : Real.lambertWLower (-(δ * (kCard : ℝ)) / (Real.exp 1 * (K : ℝ))) < 0 := by
    linarith
  have hdiv_neg : 1 / Real.lambertWLower (-(δ * (kCard : ℝ)) / (Real.exp 1 * (K : ℝ))) < 0 :=
    one_div_neg.mpr hw_neg
  have hdiv_gt : -1 < 1 / Real.lambertWLower (-(δ * (kCard : ℝ)) / (Real.exp 1 * (K : ℝ))) := by
    rw [lt_div_iff_of_neg hw_neg]
    linarith
  exact ⟨by linarith, by linarith⟩

/-- At the optimal parameter `tauOptimal K kCard δ`, the generalized inverse of
`powerCalibrator (tauOptimal K kCard δ)` equals the generalized inverse of `vovkSellkeBound`
at `y = K / (δ |K|)`. -/
theorem calibratorInv_powerCalibrator_tauOptimal {K kCard : ℕ}
    (hkCard : 1 ≤ kCard) (hkK : kCard ≤ K) {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    calibratorInv (powerCalibrator (tauOptimal K kCard δ))
        (ENNReal.ofReal ((K : ℝ) / (δ * (kCard : ℝ)))) =
      calibratorInv vovkSellkeBound (ENNReal.ofReal ((K : ℝ) / (δ * (kCard : ℝ)))) := by
  set y : ℝ := (K : ℝ) / (δ * (kCard : ℝ))
  have hy₁ : 1 < y := arg_gt_one hkCard hkK hδ₀ hδ₁
  have hy₀ : 0 < y := zero_lt_one.trans hy₁
  have hτ_mem : tauOptimal K kCard δ ∈ Ioo (0 : ℝ) 1 := tauOptimal_mem_Ioo hkCard hkK hδ₀ hδ₁
  rw [calibratorInv_powerCalibrator hτ_mem.1 hτ_mem.2 hy₁.le, calibratorInv_vovkSellkeBound hy₁,
    ← arg_neg_eq hkCard hkK hδ₀]
  set x : ℝ := -(δ * (kCard : ℝ)) / (Real.exp 1 * (K : ℝ))
  set w : ℝ := Real.lambertWLower x
  have hx_mem : x ∈ Ico (-Real.exp (-1)) 0 := by
    have hIoo := arg_neg_mem_Ioo hkCard hkK hδ₀ hδ₁
    exact ⟨hIoo.1.le, hIoo.2⟩
  have hw_lt : w < -1 := Real.lambertWLower_lt_neg_one (arg_neg_mem_Ioo hkCard hkK hδ₀ hδ₁)
  have hw0 : w ≠ 0 := by linarith
  have hw1 : w + 1 ≠ 0 := by linarith
  have hmul_exp : w * Real.exp w = x := Real.lambertWLower_mul_exp hx_mem
  have hx_val : x = -1 / (Real.exp 1 * y) := arg_neg_eq hkCard hkK hδ₀
  have hbase : (1 - tauOptimal K kCard δ) / y = Real.exp (w + 1) := by
    rw [tauOptimal_def]
    change (1 - (1 + 1 / w)) / y = Real.exp (w + 1)
    rw [Real.exp_add]
    have hexp_eq : Real.exp 1 * Real.exp w = -1 / (w * y) := by
      have h1 : w * (Real.exp 1 * Real.exp w) = Real.exp 1 * (w * Real.exp w) := by ring
      rw [hmul_exp, hx_val] at h1
      have h2 : w * (Real.exp 1 * Real.exp w) = -1 / y := by
        rw [h1]
        field_simp [(Real.exp_pos 1).ne', hy₀.ne']
      calc
        Real.exp 1 * Real.exp w = (w * (Real.exp 1 * Real.exp w)) / w := by field_simp [hw0]
        _ = (-1 / y) / w := by rw [h2]
        _ = -1 / (w * y) := by field_simp [hw0, hy₀.ne']
    rw [mul_comm (Real.exp w) (Real.exp 1), hexp_eq]
    field_simp [hw0, hy₀.ne']
    ring
  have hexp_pow : 1 / tauOptimal K kCard δ = w / (w + 1) := by
    rw [tauOptimal_def]
    change 1 / (1 + 1 / w) = w / (w + 1)
    field_simp [hw0, hw1]
  rw [hbase, hexp_pow, ← Real.exp_mul]
  congr 1
  field_simp [hw1]

/-- Exact optimality among all power calibrators: for every `τ ∈ (0, 1)` and `0 < nFull`,
`tauOptimal K kCard δ` achieves the smallest PS-DME band width. -/
theorem psWidthReal_tauOptimal_le {nFull K kCard : ℕ} (hnFull : 0 < nFull)
    (hkCard : 1 ≤ kCard) (hkK : kCard ≤ K) {δ τ : ℝ}
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hτ₀ : 0 < τ) (hτ₁ : τ < 1) :
    psWidthReal (powerCalibrator (tauOptimal K kCard δ)) nFull K kCard δ ≤
      psWidthReal (powerCalibrator τ) nFull K kCard δ := by
  set y : ℝ := (K : ℝ) / (δ * (kCard : ℝ))
  have hy₁ : 1 < y := arg_gt_one hkCard hkK hδ₀ hδ₁
  have hc_pos : 0 < calibratorInv (powerCalibrator τ) (ENNReal.ofReal y) :=
    calibratorInv_powerCalibrator_pos hτ₀ hτ₁ hy₁.le
  have hc_le : calibratorInv (powerCalibrator τ) (ENNReal.ofReal y) ≤
      calibratorInv (powerCalibrator (tauOptimal K kCard δ)) (ENNReal.ofReal y) := by
    rw [calibratorInv_powerCalibrator_tauOptimal hkCard hkK hδ₀ hδ₁]
    exact calibratorInv_mono_fun (fun p hp ↦ powerCalibrator_le_vovkSellkeBound hτ₀ hτ₁ hp) _
  have h2_le : 2 / calibratorInv (powerCalibrator (tauOptimal K kCard δ)) (ENNReal.ofReal y) ≤
      2 / calibratorInv (powerCalibrator τ) (ENNReal.ofReal y) :=
    div_le_div_of_nonneg_left zero_le_two hc_pos hc_le
  have h2_pos :
      0 < 2 / calibratorInv (powerCalibrator (tauOptimal K kCard δ)) (ENNReal.ofReal y) :=
    div_pos two_pos (hc_pos.trans_le hc_le)
  have hnF : (0 : ℝ) < (nFull : ℝ) := by exact_mod_cast hnFull
  rw [psWidthReal_def, psWidthReal_def]
  refine Real.sqrt_le_sqrt ?_
  refine mul_le_mul_of_nonneg_left (Real.log_le_log h2_pos h2_le) ?_
  exact one_div_nonneg.mpr (mul_pos two_pos hnF).le

/-- Corollary 2 (`cor:vs_condition`), sufficiency (using Eq. `eq:optimal_calibrator`
`tauOptimal K kCard δ = 1 + 1 / W_{-1}(-δ|K|/(eK))`): whenever condition `eq:vs_condition` holds,
`powerCalibrator (tauOptimal K kCard δ)` achieves strictly narrower PS-DME width than SS-DME. -/
theorem cor_vs_condition_sufficient {nEval nFull K kCard : ℕ}
    (hnEval : 0 < nEval) (hnFull : 0 < nFull) (hkCard : 1 ≤ kCard) (hkK : kCard ≤ K)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hcond :
      (nEval : ℝ) / (nFull : ℝ) <
        Real.log (2 / δ) /
          (Real.log 2 - Real.lambertWLower (-(δ * (kCard : ℝ)) / (Real.exp 1 * (K : ℝ))))) :
    psWidthReal (powerCalibrator (tauOptimal K kCard δ)) nFull K kCard δ <
      ssWidth nEval δ := by
  set y : ℝ := (K : ℝ) / (δ * (kCard : ℝ))
  have hy₁ : 1 < y := arg_gt_one hkCard hkK hδ₀ hδ₁
  have hτ_mem : tauOptimal K kCard δ ∈ Ioo (0 : ℝ) 1 := tauOptimal_mem_Ioo hkCard hkK hδ₀ hδ₁
  have hcal : IsECalibrator (powerCalibrator (tauOptimal K kCard δ)) :=
    isECalibrator_powerCalibrator hτ_mem.1 hτ_mem.2
  have hinv_pos : 0 < calibratorInv (powerCalibrator (tauOptimal K kCard δ)) (ENNReal.ofReal y) :=
    calibratorInv_powerCalibrator_pos hτ_mem.1 hτ_mem.2 hy₁.le
  rw [psWidthReal_lt_ssWidth_iff hcal hnEval hnFull hkCard hkK hδ₀ hδ₁ hinv_pos,
    calibratorInv_powerCalibrator_tauOptimal hkCard hkK hδ₀ hδ₁,
    calibratorInv_vovkSellkeBound hy₁, ← arg_neg_eq hkCard hkK hδ₀]
  have hlog :
      Real.log (2 / Real.exp (Real.lambertWLower (-(δ * (kCard : ℝ)) / (Real.exp 1 * (K : ℝ))))) =
        Real.log 2 - Real.lambertWLower (-(δ * (kCard : ℝ)) / (Real.exp 1 * (K : ℝ))) := by
    rw [Real.log_div two_ne_zero (Real.exp_ne_zero _), Real.log_exp]
  rwa [hlog]

/-- Exact characterization of Corollary 2 (`cor:vs_condition`) at the optimal parameter
`tauOptimal K kCard δ`. -/
theorem cor_vs_condition_iff {nEval nFull K kCard : ℕ}
    (hnEval : 0 < nEval) (hnFull : 0 < nFull) (hkCard : 1 ≤ kCard) (hkK : kCard ≤ K)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    psWidthReal (powerCalibrator (tauOptimal K kCard δ)) nFull K kCard δ <
        ssWidth nEval δ ↔
      (nEval : ℝ) / (nFull : ℝ) <
        Real.log (2 / δ) /
          (Real.log 2 - Real.lambertWLower (-(δ * (kCard : ℝ)) / (Real.exp 1 * (K : ℝ)))) := by
  have hτ_mem := tauOptimal_mem_Ioo hkCard hkK hδ₀ hδ₁
  exact ⟨cor_vs_condition_necessary hnEval hnFull hkCard hkK hδ₀ hδ₁ hτ_mem.1 hτ_mem.2,
    cor_vs_condition_sufficient hnEval hnFull hkCard hkK hδ₀ hδ₁⟩

/-- Existential characterization of Corollary 2 (`cor:vs_condition`, Eq. `eq:vs_condition`):
there exists a power e-calibrator `τ ∈ (0, 1)` giving strictly narrower PS-DME width than SS-DME
if and only if `nEval / nFull < log(2 / δ) / (log 2 - W_{-1}(-δ|K|/(eK)))`. -/
theorem cor_vs_condition_exists_iff {nEval nFull K kCard : ℕ}
    (hnEval : 0 < nEval) (hnFull : 0 < nFull) (hkCard : 1 ≤ kCard) (hkK : kCard ≤ K)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    (∃ τ ∈ Ioo (0 : ℝ) 1,
        psWidthReal (powerCalibrator τ) nFull K kCard δ < ssWidth nEval δ) ↔
      (nEval : ℝ) / (nFull : ℝ) <
        Real.log (2 / δ) /
          (Real.log 2 - Real.lambertWLower (-(δ * (kCard : ℝ)) / (Real.exp 1 * (K : ℝ)))) := by
  constructor
  · rintro ⟨τ, hτ, hlt⟩
    exact cor_vs_condition_necessary hnEval hnFull hkCard hkK hδ₀ hδ₁ hτ.1 hτ.2 hlt
  · intro hcond
    exact ⟨tauOptimal K kCard δ, tauOptimal_mem_Ioo hkCard hkK hδ₀ hδ₁,
      cor_vs_condition_sufficient hnEval hnFull hkCard hkK hδ₀ hδ₁ hcond⟩

end CorollaryTwo

/-! ### Explicit Counterexample for Appendix E Eq. `eq:tau_argmax` -/

section ErratumCounterexamples

/-- Counterexample to Appendix E Eq. `eq:tau_argmax` (`-1 / log p`): at `p = exp (-3) ∈ (0, e⁻¹)`,
the printed `-1 / log p = 1/3` gives strictly smaller calibrator value than the exact maximizer
`1 + 1 / log p = 2/3`, which attains `vovkSellkeBound p`. -/
theorem erratum_tau_argmax_counterexample :
    let p : ℝ := Real.exp (-3)
    p ∈ Ioo (0 : ℝ) (Real.exp (-1)) ∧
      -1 / Real.log p = (1 / 3 : ℝ) ∧
      1 + 1 / Real.log p = (2 / 3 : ℝ) ∧
      powerCalibrator (-1 / Real.log p) p < powerCalibrator (1 + 1 / Real.log p) p ∧
      powerCalibrator (1 + 1 / Real.log p) p = vovkSellkeBound p := by
  intro p
  have hp_mem : p ∈ Ioo (0 : ℝ) (Real.exp (-1)) :=
    ⟨Real.exp_pos (-3), Real.exp_lt_exp.mpr (by norm_num)⟩
  have hlog : Real.log p = -3 := Real.log_exp (-3)
  have h1 : -1 / Real.log p = (1 / 3 : ℝ) := by
    rw [hlog]
    norm_num
  have h2 : 1 + 1 / Real.log p = (2 / 3 : ℝ) := by
    rw [hlog]
    norm_num
  have hopt := (powerCalibrator_optimal_tau_eq_vovkSellkeBound hp_mem).2
  have hstrict : powerCalibrator (-1 / Real.log p) p < vovkSellkeBound p := by
    rw [h1]
    refine powerCalibrator_lt_vovkSellkeBound_of_ne (by norm_num) (by norm_num) hp_mem ?_
    rw [h2]
    norm_num
  exact ⟨hp_mem, h1, h2, hopt.symm ▸ hstrict, hopt⟩

/-- Direct refutation of Appendix E Eq. `eq:tau_argmax`: the printed formula `-1 / log p` fails
to maximize `powerCalibrator τ p` over `τ ∈ (0, 1)` on `(0, e⁻¹)`, deduced from
`erratum_tau_argmax_counterexample`. -/
theorem not_eq_tau_argmax :
    ¬ ∀ p ∈ Ioo (0 : ℝ) (Real.exp (-1)), ∀ τ ∈ Ioo (0 : ℝ) 1,
      powerCalibrator τ p ≤ powerCalibrator (-1 / Real.log p) p := by
  intro h
  rcases erratum_tau_argmax_counterexample with ⟨hp_mem, -, -, hlt, -⟩
  have hτ_mem := (powerCalibrator_optimal_tau_eq_vovkSellkeBound hp_mem).1
  exact not_lt_of_ge (h (Real.exp (-3)) hp_mem _ hτ_mem) hlt

end ErratumCounterexamples

end Papers.arxiv_2603_23055
