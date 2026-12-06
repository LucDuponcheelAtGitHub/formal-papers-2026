module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yassine El Gantouh, Jun Zheng, Guchuan Zhu,
   Dingshi Li, "A Spectral-based ISS small-gain theorem for boundary control systems with
   infinite couplings", arXiv:2604.11031v1, https://arxiv.org/abs/2604.11031. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2604_11031.KineticNetworkWellPosedness

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.VectorMeasure.SetIntegral

/-!
# Kinetic Transport Networks: Repaired Corollary 5.1 (Explicit ISS Gain Bounds)

This module establishes the quantitative ISS bounds of Corollary 5.1 (eqs. `(5.18)`,
`(5.19)`, `(5.17)`) in `arXiv:2604.11031v1`
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. Mass-conservation feedback bound `norm_boundaryFeedbackCLM_zero_le_of_mass_conservation`,
2. Repaired Dirichlet bound `norm_dirichletNetworkCLM_zero_le` (with sharpness witness
   `exists_dirichletNetworkCLM_zero_norm_gt_exp` showing the missing `lSup`/`rSup` factor
   in eq. `(5.19)`),
3. Unconditional explicit ISS gain bounds `network_iss_estimate_of_hasGrowthBound` and
   `network_iss_of_mass_conservation` across all `p ∈ [1, ∞]` proved directly via the
   large-`λ` resolvent estimate without Appendix Lemma A.1's unachievable constant `c`.

## Main declarations

* `Papers.arxiv_2604_11031.norm_boundaryFeedbackCLM_zero_le_of_mass_conservation`,
  `Papers.arxiv_2604_11031.norm_dirichletNetworkCLM_zero_le`,
  `Papers.arxiv_2604_11031.exists_dirichletNetworkCLM_zero_norm_gt_exp`
* `Papers.arxiv_2604_11031.network_iss_estimate_of_hasGrowthBound`,
  `Papers.arxiv_2604_11031.network_iss_of_mass_conservation`

## Source correspondence

* `Yassine_ISS.tex`, Section 5 (Corollary 5.1, lines
  1124–1167, eqs. `(5.15)`–`(5.19)`).

## Formalization notes

* Eq. `(5.19)` omits the `lSup`/`rSup` measure-length factor in `‖D_0‖` (witnessed by
  `exists_dirichletNetworkCLM_zero_norm_gt_exp`), and `(5.17)` uses the refuted Appendix
  Lemma A.1 lower-bound constant `c`. `network_iss_of_mass_conservation` derives the
  explicit ISS gain estimate unconditionally from `norm_dirichletNetworkCLM_le_of_gt`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology ContinuousLinearMap TauCeti.Semigroups
open scoped ENNReal NNReal Papers.arxiv_2604_11031

namespace Papers.arxiv_2604_11031

/-! ### 1. Private Helpers -/

private lemma norm_exp_conv_le_checkCp_one {U : Type*} [NormedAddCommGroup U]
    {a : ℝ} (ha : 0 < a) {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : Lp U p posRayMeasure)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ s in Set.Ioc 0 t, Real.exp (-a * (t - s)) * ‖(u : ℝ → U) s‖ ≤
      checkCp 1 a 1 p * ‖u‖ := by
  rcases eq_or_lt_of_le (Fact.out : (1 : ℝ≥0∞) ≤ p) with rfl | hp1
  · rw [checkCp_one, div_one, one_mul]
    have hint1 : Integrable (fun s ↦ (u : ℝ → U) s) (intervalMeasure t) :=
      memLp_one_iff_integrable.mp ((lp_memLpLoc u).memLp_intervalMeasure t)
    have hexp_le : ∫ s in Set.Ioc 0 t, Real.exp (-a * (t - s)) * ‖(u : ℝ → U) s‖ ≤
        ∫ s in Set.Ioc 0 t, ‖(u : ℝ → U) s‖ := by
      refine MeasureTheory.setIntegral_mono_on ?_ hint1.norm measurableSet_Ioc fun s hs ↦ ?_
      · refine hint1.norm.mono' ((Real.continuous_exp.comp
          (continuous_const.mul (continuous_const.sub continuous_id))).aestronglyMeasurable.mul
          hint1.norm.aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))]
        have hle0 : -a * (t - s) ≤ 0 := by nlinarith [hs.2, ha]
        exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr hle0)
      · have hle0 : -a * (t - s) ≤ 0 := by nlinarith [hs.2, ha]
        exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr hle0)
    have hnorm1 : ∫ s in Set.Ioc 0 t, ‖(u : ℝ → U) s‖ = lpNormOn 1 t u := by
      have he1 : eLpNorm (u : ℝ → U) 1 (intervalMeasure t) =
          ENNReal.ofReal (∫ s in Set.Ioc 0 t, ‖(u : ℝ → U) s‖) := by
        rw [eLpNorm_one_eq_lintegral_eNorm hint1.aestronglyMeasurable,
          ← ofReal_integral_norm_eq_lintegral_eNorm hint1, intervalMeasure_def]
      rw [lpNormOn_def, he1,
        ENNReal.toReal_ofReal (MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _)]
    exact hexp_le.trans (hnorm1 ▸ lpNormOn_coe_lp_le t u)
  · rcases eq_or_lt_of_le (le_top : p ≤ ⊤) with rfl | hptop
    · rw [checkCp_top, mul_one]
      have hae_bd : ∀ᵐ s ∂(intervalMeasure t), ‖(u : ℝ → U) s‖ ≤ ‖u‖ := by
        rw [intervalMeasure_eq_posRayMeasure_restrict]
        have h_ae : ∀ᵐ s ∂posRayMeasure, ‖(u : ℝ → U) s‖ ≤ ‖u‖ := by
          have hle := ae_le_eLpNormEssSup (f := (u : ℝ → U)) (μ := posRayMeasure)
          filter_upwards [hle] with s hs
          have hnorm_top : ‖u‖ = (eLpNormEssSup (u : ℝ → U) posRayMeasure).toReal := by
            rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable u)]
          rw [hnorm_top]
          have hfin : eLpNormEssSup (u : ℝ → U) posRayMeasure ≠ ⊤ := by
            have hlt := (Lp.memLp u).eLpNorm_lt_top
            rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable u)] at hlt
            exact hlt.ne
          rw [← ofReal_norm] at hs
          have h1 := ENNReal.toReal_mono hfin hs
          rwa [ENNReal.toReal_ofReal (norm_nonneg _)] at h1
        exact ae_restrict_of_ae h_ae
      have hint_exp : ∫ s in Set.Ioc 0 t, Real.exp (-a * (t - s)) =
          (1 - Real.exp (-a * t)) / a := by
        rw [← intervalIntegral.integral_of_le ht]
        have hderiv : ∀ s ∈ Set.uIcc 0 t,
            HasDerivAt (fun s ↦ a⁻¹ * Real.exp (-a * (t - s)))
              (Real.exp (-a * (t - s))) s := fun s _ ↦ by
          have h1 : HasDerivAt (fun s ↦ -a * (t - s)) a s := by
            have := ((hasDerivAt_id s).const_sub t).const_mul (-a)
            simpa [neg_mul, neg_neg] using this
          have h2 : HasDerivAt (fun s ↦ a⁻¹ * Real.exp (-a * (t - s)))
              (a⁻¹ * (Real.exp (-a * (t - s)) * a)) s := by
            simpa only [mul_comm a⁻¹ _] using (h1.exp).const_mul a⁻¹
          convert h2 using 1
          field_simp [ha.ne']
        have hc_int : IntervalIntegrable (fun s ↦ Real.exp (-a * (t - s))) volume 0 t :=
          (Real.continuous_exp.comp
            (continuous_const.mul (continuous_const.sub continuous_id))).intervalIntegrable 0 t
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hc_int]
        simp only [sub_self, mul_zero, Real.exp_zero, mul_one, sub_zero]
        field_simp [ha.ne']
      have hu_int : IntegrableOn (fun s ↦ ‖(u : ℝ → U) s‖) (Set.Ioc 0 t) volume :=
        ((lp_memLpLoc u).integrableOn_Ioc t).norm
      have hexp_bd : ∫ s in Set.Ioc 0 t, Real.exp (-a * (t - s)) * ‖(u : ℝ → U) s‖ ≤
          ((1 - Real.exp (-a * t)) / a) * ‖u‖ := by
        rw [← hint_exp, ← MeasureTheory.integral_mul_const]
        refine MeasureTheory.setIntegral_mono_ae_restrict ?_ ?_ ?_
        · refine hu_int.mono' ((Real.continuous_exp.comp
            (continuous_const.mul (continuous_const.sub continuous_id))).aestronglyMeasurable.mul
            hu_int.aestronglyMeasurable) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))]
          have hle0 : -a * (t - s) ≤ 0 := by nlinarith [hs.2, ha]
          exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr hle0)
        · exact ((Real.continuous_exp.comp
            (continuous_const.mul
              (continuous_const.sub continuous_id))).integrableOn_Ioc).mul_const _
        · rw [← intervalMeasure_def]
          filter_upwards [hae_bd] with s hs
          exact mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le
      have h1_le : (1 - Real.exp (-a * t)) / a ≤ 1 / a := by
        gcongr; linarith [Real.exp_pos (-a * t)]
      exact hexp_bd.trans (mul_le_mul_of_nonneg_right h1_le (norm_nonneg u))
    · rw [checkCp_of_one_lt_of_lt_top 1 a 1 hp1 hptop, div_one, one_mul]
      let p₀ : ℝ := p.toReal
      have hp₀_gt : 1 < p₀ := by
        dsimp [p₀]; simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hptop.ne).mpr hp1
      have hp₀_pos : 0 < p₀ := by linarith
      let q₀ : ℝ := p₀ / (p₀ - 1)
      have hq₀_pos : 0 < q₀ := div_pos hp₀_pos (sub_pos.mpr hp₀_gt)
      have hpq : q₀.HolderConjugate p₀ := by
        rw [Real.holderConjugate_iff]
        refine ⟨by dsimp [q₀]; rw [lt_div_iff₀ (sub_pos.mpr hp₀_gt)]; linarith, ?_⟩
        dsimp [q₀]; field_simp [(sub_pos.mpr hp₀_gt).ne']; ring
      let f_exp : ℝ → ℝ := (Set.Ioc 0 t).indicator fun s ↦ Real.exp (-a * (t - s))
      have hmem_exp : MemLp f_exp (ENNReal.ofReal q₀) (intervalMeasure t) := by
        rw [intervalMeasure_def]
        refine MemLp.of_bound ?_ 1 ?_
        · exact ((Real.continuous_exp.comp (continuous_const.mul
            (continuous_const.sub continuous_id))).aestronglyMeasurable.indicator
            measurableSet_Ioc)
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          dsimp [f_exp]; rw [Set.indicator_of_mem hs]
          exact Real.norm_of_nonneg (Real.exp_pos _).le |>.trans_le
            (Real.exp_le_one_iff.mpr (by nlinarith [hs.2, ha]))
      have hmem_normU : MemLp (fun s ↦ ‖(u : ℝ → U) s‖) (ENNReal.ofReal p₀)
          (intervalMeasure t) := by
        have hp_eq : ENNReal.ofReal p₀ = p := ENNReal.ofReal_toReal hptop.ne
        rw [hp_eq]
        exact ((lp_memLpLoc u).memLp_intervalMeasure t).norm
      have hholder_real := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hpq
        (Eventually.of_forall fun s ↦ by
          by_cases hs : s ∈ Set.Ioc 0 t
          · dsimp [f_exp]; rw [Set.indicator_of_mem hs]; exact (Real.exp_pos _).le
          · dsimp [f_exp]; rw [Set.indicator_of_notMem hs])
        (Eventually.of_forall fun s ↦ norm_nonneg _)
        hmem_exp hmem_normU
      have h_lhs_eq : ∫ s in Set.Ioc 0 t, Real.exp (-a * (t - s)) * ‖(u : ℝ → U) s‖ =
          ∫ s, f_exp s * ‖(u : ℝ → U) s‖ ∂(intervalMeasure t) := by
        rw [intervalMeasure_def]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
        dsimp [f_exp]; rw [Set.indicator_of_mem hs]
      have h_exp_int_eq : ∫ s, (f_exp s) ^ q₀ ∂(intervalMeasure t) =
          (1 - Real.exp (-q₀ * a * t)) / (q₀ * a) := by
        rw [intervalMeasure_def]
        have hcongr : ∫ s in Set.Ioc 0 t, (f_exp s) ^ q₀ =
            ∫ s in Set.Ioc 0 t, Real.exp (-q₀ * a * (t - s)) := by
          refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
          dsimp [f_exp]; rw [Set.indicator_of_mem hs, ← Real.exp_mul]; ring_nf
        rw [hcongr, ← intervalIntegral.integral_of_le ht]
        have hqa_pos : 0 < q₀ * a := mul_pos hq₀_pos ha
        have hderiv : ∀ s ∈ Set.uIcc 0 t,
            HasDerivAt (fun s ↦ (q₀ * a)⁻¹ * Real.exp (-q₀ * a * (t - s)))
              (Real.exp (-q₀ * a * (t - s))) s := fun s _ ↦ by
          have h1 : HasDerivAt (fun s ↦ -q₀ * a * (t - s)) (q₀ * a) s := by
            have := ((hasDerivAt_id s).const_sub t).const_mul (-q₀ * a)
            simpa [neg_mul, neg_neg] using this
          have h2 : HasDerivAt (fun s ↦ (q₀ * a)⁻¹ * Real.exp (-q₀ * a * (t - s)))
              ((q₀ * a)⁻¹ * (Real.exp (-q₀ * a * (t - s)) * (q₀ * a))) s := by
            simpa only [mul_comm (q₀ * a)⁻¹ _] using (h1.exp).const_mul (q₀ * a)⁻¹
          convert h2 using 1
          field_simp [hqa_pos.ne']
        have hc_int : IntervalIntegrable (fun s ↦ Real.exp (-q₀ * a * (t - s))) volume 0 t :=
          (Real.continuous_exp.comp
            (continuous_const.mul (continuous_const.sub continuous_id))).intervalIntegrable 0 t
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hc_int]
        simp only [sub_self, mul_zero, Real.exp_zero, mul_one, sub_zero]
        field_simp [hqa_pos.ne']
      have h_exp_rpow_le : (∫ s, (f_exp s) ^ q₀ ∂(intervalMeasure t)) ^ (1 / q₀) ≤
          ((p₀ - 1) / (p₀ * a)) ^ ((p₀ - 1) / p₀) := by
        rw [h_exp_int_eq]
        have hqa_eq : (q₀ * a)⁻¹ = (p₀ - 1) / (p₀ * a) := by
          dsimp [q₀]; field_simp [hp₀_pos.ne', ha.ne', (sub_pos.mpr hp₀_gt).ne']
        have hexp_eq : 1 / q₀ = (p₀ - 1) / p₀ := by
          dsimp [q₀]; field_simp [hp₀_pos.ne', (sub_pos.mpr hp₀_gt).ne']
        have hbase_le : (1 - Real.exp (-q₀ * a * t)) / (q₀ * a) ≤ (p₀ - 1) / (p₀ * a) := by
          rw [← hqa_eq, div_eq_mul_inv]
          refine mul_le_of_le_one_left (inv_nonneg.mpr (mul_pos hq₀_pos ha).le) ?_
          linarith [Real.exp_pos (-q₀ * a * t)]
        rw [← hexp_eq]
        refine Real.rpow_le_rpow ?_ hbase_le (by positivity)
        have hneg : -q₀ * a * t ≤ 0 := by nlinarith [mul_pos hq₀_pos ha, ht]
        exact div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr hneg)) (mul_pos hq₀_pos ha).le
      have h_u_int_eq : (∫ s, ‖(u : ℝ → U) s‖ ^ p₀ ∂(intervalMeasure t)) ^ (1 / p₀) =
          lpNormOn p t u := by
        have hp_ne0 : p ≠ 0 := by positivity
        have hmem_u : MemLp (u : ℝ → U) p (intervalMeasure t) :=
          (lp_memLpLoc u).memLp_intervalMeasure t
        have he := hmem_u.eLpNorm_eq_integral_rpow_norm hp_ne0 hptop.ne
        rw [lpNormOn_def, he, ENNReal.toReal_ofReal (Real.rpow_nonneg
          (MeasureTheory.integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _),
          one_div]
      rw [h_lhs_eq]
      calc ∫ s, f_exp s * ‖(u : ℝ → U) s‖ ∂(intervalMeasure t)
          ≤ (∫ s, (f_exp s) ^ q₀ ∂(intervalMeasure t)) ^ (1 / q₀) *
              (∫ s, ‖(u : ℝ → U) s‖ ^ p₀ ∂(intervalMeasure t)) ^ (1 / p₀) := hholder_real
        _ ≤ ((p₀ - 1) / (p₀ * a)) ^ ((p₀ - 1) / p₀) * lpNormOn p t u := by
            rw [h_u_int_eq]
            exact mul_le_mul_of_nonneg_right h_exp_rpow_le (lpNormOn_nonneg p t u)
        _ ≤ ((p₀ - 1) / (p₀ * a)) ^ ((p₀ - 1) / p₀) * ‖u‖ := by
            refine mul_le_mul_of_nonneg_left (lpNormOn_coe_lp_le t u) ?_
            exact Real.rpow_nonneg (div_nonneg (sub_nonneg.mpr hp₀_gt.le) (by positivity)) _

private lemma norm_stieltjesExpCLM_le_of_nonneg_iss {J : Type*} {r : J → ℝ} {vmin vmax : ℝ}
    (hr : ∀ j : J, 0 < r j)
    {η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax)}
    (hη : DelayMeasureAssumptions r vmin vmax η)
    (hvar_bdd : BddAbove (Set.range fun j : J ↦
      (eVariationOn (η j) (Set.Icc (-(r j)) 0)).toReal))
    (j : J) {lam : ℝ} (hlam : 0 ≤ lam) :
    ‖stieltjesExpCLM η r j lam‖ ≤ varSup η r := by
  let L := VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax
  have hBl : ‖(lsmul ℝ ℝ : ℝ →L[ℝ] L →L[ℝ] L)‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun c ↦ ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun T ↦ by simp [norm_smul]
  have : IsFiniteMeasure (delayVectorMeasure η r j).variation :=
    instIsFiniteMeasureVariationDelayVectorMeasure η r j
  have hvar_j : (delayVectorMeasure η r j).variation.real (Set.Icc (-(r j)) 0) ≤ varSup η r :=
    ((ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (subset_univ _))).trans
      (ENNReal.toReal_mono (hη.bv j)
        (variation_delayVectorMeasure_univ_le (hr j).le (hη.bv j)))).trans
      (le_varSup hvar_bdd j)
  rw [stieltjesExpCLM_def]
  refine (VectorMeasure.norm_setIntegral_le_of_norm_le_const
    (μ := delayVectorMeasure η r j) (B := lsmul ℝ ℝ) (s := Set.Icc (-(r j)) 0)
    (C := 1) fun θ hθ ↦ by
      rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
      exact mul_nonpos_of_nonneg_of_nonpos hlam hθ.2).trans ?_
  calc 1 * ‖(lsmul ℝ ℝ : ℝ →L[ℝ] L →L[ℝ] L)‖ *
          (delayVectorMeasure η r j).variation.real (Set.Icc (-(r j)) 0)
      ≤ 1 * 1 * varSup η r := mul_le_mul (mul_le_mul_of_nonneg_left hBl zero_le_one) hvar_j
          ENNReal.toReal_nonneg (mul_nonneg zero_le_one zero_le_one)
    _ = varSup η r := by ring


/-! ### 2. Repaired Corollary 5.1 (eqs. `(5.17)`–`(5.19)`)
-/

section Corollary52

/-- Explicit transit attenuation norm bound on `xiEndCLM` in terms of uniform bounds `γ₁ ≤ q ≤ γ₂`
for every `0 ≤ lam`. -/
theorem norm_xiEndCLM_le_of_bounds {J : Type*} {l : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin)
    (hl : ∀ j : J, 0 < l j) (hl_bdd : BddAbove (Set.range l))
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β)
    {γ₁ γ₂ : ℝ} (hq_bounds : ∀ j : J, ∀ᵐ p ∂(edgeMeasure (l j) vmin vmax),
      γ₁ ≤ q j p ∧ q j p ≤ γ₂)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    ‖xiEndCLM hvmin hl hl_bdd hcoeff lam‖ ≤
      Real.exp (lSup l * max |γ₁| |γ₂| / vmin - lam * lInf l / vmax) := by
  let γbar : ℝ := max |γ₁| |γ₂|
  let B_exp : ℝ := Real.exp (lSup l * γbar / vmin - lam * lInf l / vmax)
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_nonneg _) fun g ↦ ?_
  have hg_sum : HasSum (fun j : J ↦ ‖g j‖) ‖g‖ := by
    simpa [ENNReal.toReal_one] using lp.hasSum_norm (by simp : 0 < (1 : ℝ≥0∞).toReal) g
  have hxi_sum : HasSum (fun j : J ↦ ‖xiEndCLM hvmin hl hl_bdd hcoeff lam g j‖)
      ‖xiEndCLM hvmin hl hl_bdd hcoeff lam g‖ := by
    simpa [ENNReal.toReal_one] using lp.hasSum_norm (by simp : 0 < (1 : ℝ≥0∞).toReal)
      (xiEndCLM hvmin hl hl_bdd hcoeff lam g)
  refine hasSum_le_of_le hxi_sum (hg_sum.mul_left B_exp) fun j ↦ ?_
  have hqv : ∀ᵐ v ∂(velocityMeasure vmin vmax),
      ∀ᵐ y ∂(volume.restrict (Set.Ioo 0 (l j))), γ₁ ≤ q j (y, v) ∧ q j (y, v) ≤ γ₂ :=
    Measure.ae_ae_of_ae_prod
      (Measure.measurePreserving_swap.quasiMeasurePreserving.ae (hq_bounds j))
  let γ₁₀ := Classical.choose hcoeff.q_bounded
  let γ₂₀ := Classical.choose (Classical.choose_spec hcoeff.q_bounded)
  have hq_int : Integrable (fun p : ℝ × ℝ ↦ (lam + q j p) / p.2) (edgeMeasure (l j) vmin vmax) :=
    (integrable_const ((|lam| + max |γ₁₀| |γ₂₀|) / vmin)).mono'
      (damping_rate_meas_and_bdd hvmin hcoeff lam j).1
      ((damping_rate_meas_and_bdd hvmin hcoeff lam j).2.mono fun _ hp ↦ by
        rwa [Real.norm_eq_abs])
  have hkernel_ae : ∀ᵐ v ∂(velocityMeasure vmin vmax),
      Real.exp (-∫ y in Set.Ioc 0 (l j), (lam + q j (y, v)) / v) ≤ B_exp := by
    filter_upwards [hqv, hq_int.prod_left_ae, ae_restrict_mem measurableSet_Icc]
      with v hq hv_int hv_in
    have hv_pos : 0 < v := hvmin.trans_le hv_in.1
    have hv_int_ioc : IntegrableOn (fun y ↦ (lam + q j (y, v)) / v) (Set.Ioc 0 (l j)) volume := by
      rw [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      exact hv_int
    refine Real.exp_le_exp.mpr ?_
    have hlb_ae : ∀ᵐ y ∂(volume.restrict (Set.Ioc 0 (l j))),
        (lam - γbar) / v ≤ (lam + q j (y, v)) / v := by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      refine hq.mono fun y hy ↦ div_le_div_of_nonneg_right ?_ hv_pos.le
      have : -γbar ≤ γ₁ := by
        linarith [le_abs_self (-γ₁), abs_neg γ₁, le_max_left |γ₁| |γ₂|]
      linarith [hy.1]
    have hlb_int : (lam - γbar) / v * l j ≤ ∫ y in Set.Ioc 0 (l j), (lam + q j (y, v)) / v := by
      have hconst : (∫ _ in Set.Ioc 0 (l j), (lam - γbar) / v) = (lam - γbar) / v * l j := by
        rw [setIntegral_const, Measure.real_def, Real.volume_Ioc, sub_zero,
          ENNReal.toReal_ofReal (hl j).le, smul_eq_mul, mul_comm]
      rw [← hconst]
      exact integral_mono_ae (integrableOn_const (hs := measure_Ioc_lt_top.ne)) hv_int_ioc hlb_ae
    have h1 : -∫ y in Set.Ioc 0 (l j), (lam + q j (y, v)) / v ≤ (γbar - lam) / v * l j := by
      rw [show (γbar - lam) / v * l j = -((lam - γbar) / v * l j) by ring]
      linarith
    have hsplit : (γbar - lam) / v * l j = l j * γbar / v - lam * l j / v := by ring
    have hγbar_nn : 0 ≤ γbar := le_max_of_le_left (abs_nonneg _)
    have hl_sup_nn : 0 ≤ lSup l := by rw [lSup_def]; exact Real.iSup_nonneg fun k ↦ (hl k).le
    have hterm1 : l j * γbar / v ≤ lSup l * γbar / vmin :=
      div_le_div₀ (mul_nonneg hl_sup_nn hγbar_nn)
        (mul_le_mul_of_nonneg_right (le_lSup hl_bdd j) hγbar_nn) hvmin hv_in.1
    have hterm2 : lam * lInf l / vmax ≤ lam * l j / v := by
      have hl_inf_le : lInf l ≤ l j := lInf_le (fun k ↦ (hl k).le) j
      have hl_inf_nn : 0 ≤ lInf l := by rw [lInf_def]; exact Real.iInf_nonneg fun k ↦ (hl k).le
      exact div_le_div₀ (mul_nonneg hlam (hl j).le)
        (mul_le_mul_of_nonneg_left hl_inf_le hlam) hv_pos hv_in.2
    linarith
  have hnorm_eq : ‖xiEndCLM hvmin hl hl_bdd hcoeff lam g j‖ =
      ∫ v, ‖Real.exp (-∫ y in Set.Ioc 0 (l j), (lam + q j (y, v)) / v) * g j v‖
        ∂(velocityMeasure vmin vmax) := by
    rw [Lp.norm_def,
      eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _),
      ← integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable _)]
    exact integral_congr_ae ((xiEndCLM_coeFn hvmin hl hl_bdd hcoeff lam g j).mono
      fun v hv_eq ↦ congrArg norm hv_eq)
  rw [hnorm_eq]
  have hint_rhs : Integrable (fun v ↦ B_exp * ‖g j v‖) (velocityMeasure vmin vmax) :=
    (L1.integrable_coeFn (g j)).norm.const_mul B_exp
  have hint_lhs : Integrable (fun v ↦
      ‖Real.exp (-∫ y in Set.Ioc 0 (l j), (lam + q j (y, v)) / v) * g j v‖)
      (velocityMeasure vmin vmax) :=
    (L1.integrable_coeFn (xiEndCLM hvmin hl hl_bdd hcoeff lam g j)).norm.congr
      ((xiEndCLM_coeFn hvmin hl hl_bdd hcoeff lam g j).mono fun v hv_eq ↦ congrArg norm hv_eq)
  calc ∫ v, ‖Real.exp (-∫ y in Set.Ioc 0 (l j), (lam + q j (y, v)) / v) * g j v‖
          ∂(velocityMeasure vmin vmax)
      ≤ ∫ v, B_exp * ‖g j v‖ ∂(velocityMeasure vmin vmax) := by
        refine integral_mono_ae hint_lhs hint_rhs (hkernel_ae.mono fun v hv_le ↦ ?_)
        dsimp only
        rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
        exact mul_le_mul_of_nonneg_right hv_le (norm_nonneg _)
    _ = B_exp * ‖g j‖ := by
        rw [integral_const_mul,
          integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable (g j)),
          ← eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable (g j)), ← Lp.norm_def]

/-- Explicit norm bound on `routingXiCLM` for all `0 ≤ lam`. -/
theorem norm_routingXiCLM_le_of_bounds {J : Type*} {l : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin)
    (hl : ∀ j : J, 0 < l j) (hl_bdd : BddAbove (Set.range l))
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β)
    {γ₁ γ₂ : ℝ} (hq_bounds : ∀ j : J, ∀ᵐ p ∂(edgeMeasure (l j) vmin vmax),
      γ₁ ≤ q j p ∧ q j p ≤ γ₂)
    {M : J → J → ℝ} (hM : HasColumnL1Bound M) {lam : ℝ} (hlam : 0 ≤ lam) :
    ‖routingXiCLM hvmin hl hl_bdd hcoeff hM lam‖ ≤
      Real.exp (lSup l * max |γ₁| |γ₂| / vmin - lam * lInf l / vmax) * colNormSup M := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (Real.exp_nonneg _) (colNormSup_nonneg M hM)) fun g ↦ ?_
  rw [routingXiCLM_apply]
  have h1 := ((routingCLM vmin vmax M hM).le_opNorm
    (xiEndCLM hvmin hl hl_bdd hcoeff lam g)).trans
    (mul_le_mul_of_nonneg_right (norm_routingCLM_le vmin vmax M hM) (norm_nonneg _))
  have h2 := ((xiEndCLM hvmin hl hl_bdd hcoeff lam).le_opNorm g).trans
    (mul_le_mul_of_nonneg_right
      (norm_xiEndCLM_le_of_bounds hvmin hl hl_bdd hcoeff hq_bounds hlam) (norm_nonneg g))
  calc ‖routingCLM vmin vmax M hM (xiEndCLM hvmin hl hl_bdd hcoeff lam g)‖
      ≤ colNormSup M * ‖xiEndCLM hvmin hl hl_bdd hcoeff lam g‖ := h1
    _ ≤ colNormSup M * (Real.exp (lSup l * max |γ₁| |γ₂| / vmin - lam * lInf l / vmax) * ‖g‖) :=
        mul_le_mul_of_nonneg_left h2 (colNormSup_nonneg M hM)
    _ = (Real.exp (lSup l * max |γ₁| |γ₂| / vmin - lam * lInf l / vmax) * colNormSup M) * ‖g‖ := by
        ring

/-- Mass-conservation norm bound on `delayExpCLM` for all `0 ≤ lam`:
`‖L e_lam‖ ≤ (vmax / vmin) * varSup η r`. -/
theorem norm_delayExpCLM_le_of_mass_conservation {J : Type*} {r : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hv : vmin ≤ vmax) (hr : ∀ j : J, 0 < r j)
    (hr_bdd : BddAbove (Set.range r))
    {β : J → ℝ × ℝ → ℝ} (hβ : ∀ j : J, MemLp (β j) ⊤ (velocityPairMeasure vmin vmax))
    (hβ_nn : ∀ j : J, ∀ᵐ p ∂(velocityPairMeasure vmin vmax), 0 ≤ β j p)
    (hβ_bdd : BddAbove (Set.range fun j : J ↦
      (eLpNorm (β j) ⊤ (velocityPairMeasure vmin vmax)).toReal))
    {η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax)}
    (hη : DelayMeasureAssumptions r vmin vmax η)
    (hvar_bdd : BddAbove (Set.range fun j : J ↦
      (eVariationOn (η j) (Set.Icc (-(r j)) 0)).toReal))
    (hmass : ∀ j : J, ∀ᵐ v' ∂(velocityMeasure vmin vmax),
      (∫ v, β j (v, v') ∂(velocityMeasure vmin vmax)) = 1)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    ‖delayExpCLM hvmin hv hr hr_bdd hβ hβ_bdd hη hvar_bdd lam‖ ≤
      (vmax / vmin) * varSup η r := by
  have hvar_nn : 0 ≤ varSup η r := by
    rw [varSup_def]; exact Real.iSup_nonneg fun _ ↦ ENNReal.toReal_nonneg
  have hvratio_nn : 0 ≤ vmax / vmin := div_nonneg (hvmin.le.trans hv) hvmin.le
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hvratio_nn hvar_nn) fun h ↦ ?_
  have hh_sum : HasSum (fun j : J ↦ ‖h j‖) ‖h‖ := by
    simpa [ENNReal.toReal_one] using lp.hasSum_norm (by simp : 0 < (1 : ℝ≥0∞).toReal) h
  have hd_sum : HasSum
      (fun j : J ↦ ‖delayExpCLM hvmin hv hr hr_bdd hβ hβ_bdd hη hvar_bdd lam h j‖)
      ‖delayExpCLM hvmin hv hr hr_bdd hβ hβ_bdd hη hvar_bdd lam h‖ := by
    simpa [ENNReal.toReal_one] using lp.hasSum_norm (by simp : 0 < (1 : ℝ≥0∞).toReal)
      (delayExpCLM hvmin hv hr hr_bdd hβ hβ_bdd hη hvar_bdd lam h)
  refine hasSum_le_of_le hd_sum (hh_sum.mul_left ((vmax / vmin) * varSup η r)) fun j ↦ ?_
  rw [delayExpCLM_apply]
  have hst := norm_stieltjesExpCLM_le_of_nonneg_iss hr hη hvar_bdd j hlam
  have hfs := norm_fluxScatterCLM_le_of_mass_conservation hvmin hv hβ hβ_nn j (hmass j)
  have hmid :
      ‖stieltjesExpCLM η r j lam (fluxScatterCLM hvmin hv hβ j (h j))‖ ≤
        varSup η r * (vmax * ‖h j‖) :=
    ((stieltjesExpCLM η r j lam).le_opNorm _).trans
      (mul_le_mul hst
        (((fluxScatterCLM hvmin hv hβ j).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right hfs (norm_nonneg _)))
        (norm_nonneg _) hvar_nn)
  calc ‖invVelCLM hvmin hv (stieltjesExpCLM η r j lam (fluxScatterCLM hvmin hv hβ j (h j)))‖
      ≤ ‖invVelCLM hvmin hv‖ *
          ‖stieltjesExpCLM η r j lam (fluxScatterCLM hvmin hv hβ j (h j))‖ :=
        (invVelCLM hvmin hv).le_opNorm _
    _ ≤ vmin⁻¹ * (varSup η r * (vmax * ‖h j‖)) :=
        mul_le_mul (norm_invVelCLM_le hvmin hv) hmid (norm_nonneg _) (inv_nonneg.mpr hvmin.le)
    _ = ((vmax / vmin) * varSup η r) * ‖h j‖ := by ring

/-- Uniform-for-`0 ≤ lam` mass-conservation bound on `‖boundaryFeedbackCLM ... lam‖`. -/
theorem norm_boundaryFeedbackCLM_le_of_mass_conservation {J : Type*} {l r : J → ℝ}
    {vmin vmax : ℝ} (hvmin : 0 < vmin) (hv : vmin ≤ vmax)
    (hl : ∀ j : J, 0 < l j) (hl_bdd : BddAbove (Set.range l))
    (hr : ∀ j : J, 0 < r j) (hr_bdd : BddAbove (Set.range r))
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β)
    (hβ_bdd : BddAbove (Set.range fun j : J ↦
      (eLpNorm (β j) ⊤ (velocityPairMeasure vmin vmax)).toReal))
    {η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax)}
    (hη : DelayMeasureAssumptions r vmin vmax η)
    (hvar_bdd : BddAbove (Set.range fun j : J ↦
      (eVariationOn (η j) (Set.Icc (-(r j)) 0)).toReal))
    {M : J → J → ℝ} (hM : HasColumnL1Bound M)
    {γ₁ γ₂ : ℝ} (hq_bounds : ∀ j : J, ∀ᵐ p ∂(edgeMeasure (l j) vmin vmax),
      γ₁ ≤ q j p ∧ q j p ≤ γ₂)
    (hmass : ∀ j : J, ∀ᵐ v' ∂(velocityMeasure vmin vmax),
      (∫ v, β j (v, v') ∂(velocityMeasure vmin vmax)) = 1)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    ‖boundaryFeedbackCLM hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη hvar_bdd hM lam‖ ≤
      max ((vmax / vmin) * varSup η r)
        (Real.exp (lSup l * max |γ₁| |γ₂| / vmin) * colNormSup M) := by
  have heq : boundaryFeedbackCLM hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη hvar_bdd hM lam =
      blockAntiDiag
        (delayExpCLM hvmin hv hr hr_bdd hcoeff.β_memLp_top hβ_bdd hη hvar_bdd lam)
        (routingXiCLM hvmin hl hl_bdd hcoeff hM lam) :=
    ContinuousLinearMap.ext fun y ↦ boundaryFeedbackCLM_apply _ _ _ _ _ _ _ _ _ _ _ _ _
  rw [heq, norm_blockAntiDiag]
  refine max_le
    ((norm_delayExpCLM_le_of_mass_conservation hvmin hv hr hr_bdd hcoeff.β_memLp_top
      hcoeff.β_nonneg hβ_bdd hη hvar_bdd hmass hlam).trans (le_max_left _ _)) ?_
  have hl_inf_nn : 0 ≤ lInf l := by rw [lInf_def]; exact Real.iInf_nonneg fun k ↦ (hl k).le
  have hexp_le : Real.exp (lSup l * max |γ₁| |γ₂| / vmin - lam * lInf l / vmax) ≤
      Real.exp (lSup l * max |γ₁| |γ₂| / vmin) :=
    Real.exp_le_exp.mpr <| sub_le_self _
      (div_nonneg (mul_nonneg hlam hl_inf_nn) (hvmin.le.trans hv))
  exact ((norm_routingXiCLM_le_of_bounds hvmin hl hl_bdd hcoeff hq_bounds hM hlam).trans
    (mul_le_mul_of_nonneg_right hexp_le (colNormSup_nonneg M hM))).trans (le_max_right _ _)

/-- **Eq. `(5.18)`**: under mass conservation,
`‖P D_0‖ ≤ max ((vmax / vmin) * varSup η r) (exp(lSup l * γbar / vmin) * colNormSup M)`. -/
theorem norm_boundaryFeedbackCLM_zero_le_of_mass_conservation {J : Type*} {l r : J → ℝ}
    {vmin vmax : ℝ} (hvmin : 0 < vmin) (hv : vmin ≤ vmax)
    (hl : ∀ j : J, 0 < l j) (hl_bdd : BddAbove (Set.range l))
    (hr : ∀ j : J, 0 < r j) (hr_bdd : BddAbove (Set.range r))
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β)
    (hβ_bdd : BddAbove (Set.range fun j : J ↦
      (eLpNorm (β j) ⊤ (velocityPairMeasure vmin vmax)).toReal))
    {η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax)}
    (hη : DelayMeasureAssumptions r vmin vmax η)
    (hvar_bdd : BddAbove (Set.range fun j : J ↦
      (eVariationOn (η j) (Set.Icc (-(r j)) 0)).toReal))
    {M : J → J → ℝ} (hM : HasColumnL1Bound M)
    {γ₁ γ₂ : ℝ} (hq_bounds : ∀ j : J, ∀ᵐ p ∂(edgeMeasure (l j) vmin vmax),
      γ₁ ≤ q j p ∧ q j p ≤ γ₂)
    (hmass : ∀ j : J, ∀ᵐ v' ∂(velocityMeasure vmin vmax),
      (∫ v, β j (v, v') ∂(velocityMeasure vmin vmax)) = 1) :
    ‖boundaryFeedbackCLM hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη hvar_bdd hM 0‖ ≤
      max ((vmax / vmin) * varSup η r)
        (Real.exp (lSup l * max |γ₁| |γ₂| / vmin) * colNormSup M) :=
  norm_boundaryFeedbackCLM_le_of_mass_conservation hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη
    hvar_bdd hM hq_bounds hmass le_rfl

/-- Repaired Dirichlet bound on `XiCLM ... 0`: includes the edge-length factor `lSup l`. -/
theorem norm_XiCLM_zero_le_of_bounds {J : Type*} {l : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hl : ∀ j : J, 0 < l j) (hl_bdd : BddAbove (Set.range l))
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β)
    {γ₁ γ₂ : ℝ} (hq_bounds : ∀ j : J, ∀ᵐ p ∂(edgeMeasure (l j) vmin vmax),
      γ₁ ≤ q j p ∧ q j p ≤ γ₂) :
    ‖XiCLM hvmin (fun j ↦ (hl j).le) hl_bdd hcoeff 0‖ ≤
      lSup l * Real.exp (lSup l * max |γ₁| |γ₂| / vmin) := by
  let γbar : ℝ := max |γ₁| |γ₂|
  have hl_sup_nn : 0 ≤ lSup l := by rw [lSup_def]; exact Real.iSup_nonneg fun k ↦ (hl k).le
  have hγbar_nn : 0 ≤ γbar := le_max_of_le_left (abs_nonneg _)
  let B_xi : ℝ := lSup l * Real.exp (lSup l * γbar / vmin)
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hl_sup_nn (Real.exp_nonneg _))
    fun g ↦ ?_
  have hg_sum : HasSum (fun j : J ↦ ‖g j‖) ‖g‖ := by
    simpa [ENNReal.toReal_one] using lp.hasSum_norm (by simp : 0 < (1 : ℝ≥0∞).toReal) g
  have hxi_sum : HasSum
      (fun j : J ↦ ‖XiCLM hvmin (fun k ↦ (hl k).le) hl_bdd hcoeff 0 g j‖)
      ‖XiCLM hvmin (fun k ↦ (hl k).le) hl_bdd hcoeff 0 g‖ := by
    simpa [ENNReal.toReal_one] using lp.hasSum_norm (by simp : 0 < (1 : ℝ≥0∞).toReal)
      (XiCLM hvmin (fun k ↦ (hl k).le) hl_bdd hcoeff 0 g)
  refine hasSum_le_of_le hxi_sum (hg_sum.mul_left B_xi) fun j ↦ ?_
  have hqv : ∀ᵐ v ∂(velocityMeasure vmin vmax),
      ∀ᵐ y ∂(volume.restrict (Set.Ioo 0 (l j))), γ₁ ≤ q j (y, v) ∧ q j (y, v) ≤ γ₂ :=
    Measure.ae_ae_of_ae_prod
      (Measure.measurePreserving_swap.quasiMeasurePreserving.ae (hq_bounds j))
  let γ₁₀ := Classical.choose hcoeff.q_bounded
  let γ₂₀ := Classical.choose (Classical.choose_spec hcoeff.q_bounded)
  have hq_int : Integrable (fun p : ℝ × ℝ ↦ (0 + q j p) / p.2) (edgeMeasure (l j) vmin vmax) :=
    (integrable_const ((|0| + max |γ₁₀| |γ₂₀|) / vmin)).mono'
      (damping_rate_meas_and_bdd hvmin hcoeff 0 j).1
      ((damping_rate_meas_and_bdd hvmin hcoeff 0 j).2.mono fun _ hp ↦ by
        rwa [Real.norm_eq_abs])
  have hXi_int : Integrable (fun p : ℝ × ℝ ↦
      Real.exp (-∫ y in Set.Ioc 0 p.1, (0 + q j (y, p.2)) / p.2) * g j p.2)
      (edgeMeasure (l j) vmin vmax) :=
    (L1.integrable_coeFn (XiCLM hvmin (fun k ↦ (hl k).le) hl_bdd hcoeff 0 g j)).congr
      (XiCLM_coeFn hvmin (fun k ↦ (hl k).le) hl_bdd hcoeff 0 g j)
  have hnorm_eq : ‖XiCLM hvmin (fun k ↦ (hl k).le) hl_bdd hcoeff 0 g j‖ =
      ∫ v, (∫ x in Set.Ioo 0 (l j),
        Real.exp (-∫ y in Set.Ioc 0 x, (0 + q j (y, v)) / v)) * ‖g j v‖
        ∂(velocityMeasure vmin vmax) := by
    rw [Lp.norm_def,
      eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _),
      ← integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable _)]
    calc ∫ p, ‖XiCLM hvmin (fun k ↦ (hl k).le) hl_bdd hcoeff 0 g j p‖
            ∂(edgeMeasure (l j) vmin vmax)
        = ∫ p, Real.exp (-∫ y in Set.Ioc 0 p.1, (0 + q j (y, p.2)) / p.2) * ‖g j p.2‖
            ∂(edgeMeasure (l j) vmin vmax) := by
          refine integral_congr_ae
            ((XiCLM_coeFn hvmin (fun k ↦ (hl k).le) hl_bdd hcoeff 0 g j).mono fun p hp ↦ ?_)
          dsimp only; rw [hp, norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
      _ = ∫ v, (∫ x in Set.Ioo 0 (l j),
            Real.exp (-∫ y in Set.Ioc 0 x, (0 + q j (y, v)) / v) * ‖g j v‖)
            ∂(velocityMeasure vmin vmax) := by
          rw [integral_prod_symm _ (by
            refine hXi_int.norm.congr (Eventually.of_forall fun p ↦ ?_)
            dsimp only; rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)])]
      _ = ∫ v, (∫ x in Set.Ioo 0 (l j),
            Real.exp (-∫ y in Set.Ioc 0 x, (0 + q j (y, v)) / v)) * ‖g j v‖
            ∂(velocityMeasure vmin vmax) :=
          integral_congr_ae (Eventually.of_forall fun v ↦ integral_mul_const _ _)
  have hv_bound : ∀ᵐ v ∂(velocityMeasure vmin vmax),
      (∫ x in Set.Ioo 0 (l j), Real.exp (-∫ y in Set.Ioc 0 x, (0 + q j (y, v)) / v)) ≤ B_xi := by
    filter_upwards [hqv, hq_int.prod_left_ae, ae_restrict_mem measurableSet_Icc]
      with v hq hv_int hv_in
    have hv_pos : 0 < v := hvmin.trans_le hv_in.1
    have hv_int_ioc : IntegrableOn (fun y ↦ (0 + q j (y, v)) / v) (Set.Ioc 0 (l j)) volume := by
      rw [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      exact hv_int
    have hpt : ∀ x ∈ Set.Ioo 0 (l j),
        Real.exp (-∫ y in Set.Ioc 0 x, (0 + q j (y, v)) / v) ≤
          Real.exp (lSup l * γbar / vmin) := fun x hx ↦ by
      refine Real.exp_le_exp.mpr ?_
      have hlb_ae : ∀ᵐ y ∂(volume.restrict (Set.Ioc 0 x)),
          -(γbar / vmin) ≤ (0 + q j (y, v)) / v := by
        rw [restrict_eq_restrict_Ioo_of_subset_Icc measurableSet_Ioc
          (fun _ hy ↦ ⟨hy.1.le, hy.2.trans hx.2.le⟩)]
        refine ae_restrict_of_ae (hq.mono fun y hy ↦ ?_)
        have h1 : -(γbar / vmin) ≤ -(γbar / v) :=
          neg_le_neg (div_le_div_of_nonneg_left hγbar_nn hvmin hv_in.1)
        have h2 : -(γbar / v) ≤ (0 + q j (y, v)) / v := by
          rw [← neg_div]
          refine div_le_div_of_nonneg_right ?_ hv_pos.le
          have : -γbar ≤ γ₁ := by
            linarith [le_abs_self (-γ₁), abs_neg γ₁, le_max_left |γ₁| |γ₂|]
          linarith [hy.1]
        exact h1.trans h2
      have hsub_int : IntegrableOn (fun y ↦ (0 + q j (y, v)) / v) (Set.Ioc 0 x) volume :=
        hv_int_ioc.mono_set (Ioc_subset_Ioc_right hx.2.le)
      have hconst : (∫ _ in Set.Ioc 0 x, -(γbar / vmin)) = -(γbar / vmin) * x := by
        rw [setIntegral_const, Measure.real_def, Real.volume_Ioc, sub_zero,
          ENNReal.toReal_ofReal hx.1.le, smul_eq_mul, mul_comm]
      have hint_ge := integral_mono_ae (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        hsub_int hlb_ae
      have hbound_x : γbar / vmin * x ≤ lSup l * γbar / vmin := by
        rw [show γbar / vmin * x = x * γbar / vmin by ring]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hx.2.le.trans (le_lSup hl_bdd j)) hγbar_nn) hvmin.le
      linarith
    have hint_exp : IntegrableOn (fun x : ℝ ↦
        Real.exp (-∫ y in Set.Ioc 0 x, (0 + q j (y, v)) / v)) (Set.Ioo 0 (l j)) volume := by
      have hv_int_ii : IntervalIntegrable (fun y ↦ (0 + q j (y, v)) / v) volume 0 (l j) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le (hl j).le).mpr hv_int_ioc
      have hcont_A : ContinuousOn (fun x : ℝ ↦
          Real.exp (-∫ y in (0 : ℝ)..x, (0 + q j (y, v)) / v)) (Set.Icc 0 (l j)) :=
        Real.continuous_exp.comp_continuousOn
          ((hv_int_ii.absolutelyContinuousOnInterval_intervalIntegral
              (c := 0) (by rw [uIcc_of_le (hl j).le]; exact ⟨le_rfl, (hl j).le⟩)
              ).continuousOn.mono (by rw [uIcc_of_le (hl j).le]) |>.neg)
      have hcont_int := (hcont_A.integrableOn_Icc (μ := volume)).mono_set Ioo_subset_Icc_self
      refine hcont_int.congr_fun (fun x hx ↦ ?_) isOpen_Ioo.measurableSet
      dsimp only; rw [intervalIntegral.integral_of_le hx.1.le]
    calc ∫ x in Set.Ioo 0 (l j), Real.exp (-∫ y in Set.Ioc 0 x, (0 + q j (y, v)) / v)
        ≤ ∫ _ in Set.Ioo 0 (l j), Real.exp (lSup l * γbar / vmin) :=
          setIntegral_mono_on hint_exp
            ((integrableOn_const (by simp : volume (Set.Ioo 0 (l j)) ≠ ⊤)))
            isOpen_Ioo.measurableSet hpt
      _ = l j * Real.exp (lSup l * γbar / vmin) := by
          rw [setIntegral_const, Measure.real_def, Real.volume_Ioo, sub_zero,
            ENNReal.toReal_ofReal (hl j).le, smul_eq_mul]
      _ ≤ B_xi := mul_le_mul_of_nonneg_right (le_lSup hl_bdd j) (Real.exp_nonneg _)
  rw [hnorm_eq]
  have hint_lhs : Integrable (fun v ↦
      (∫ x in Set.Ioo 0 (l j), Real.exp (-∫ y in Set.Ioc 0 x, (0 + q j (y, v)) / v)) *
        ‖g j v‖) (velocityMeasure vmin vmax) := by
    refine hXi_int.norm.integral_prod_right.congr (Eventually.of_forall fun v ↦ ?_)
    have hfn : (fun x ↦ ‖Real.exp (-∫ y in Set.Ioc 0 x, (0 + q j (y, v)) / v) * g j v‖) =
        fun x ↦ Real.exp (-∫ y in Set.Ioc 0 x, (0 + q j (y, v)) / v) * ‖g j v‖ :=
      funext fun _ ↦ by rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    change (∫ x in Set.Ioo 0 (l j),
        ‖Real.exp (-∫ y in Set.Ioc 0 x, (0 + q j (y, v)) / v) * g j v‖) = _
    rw [hfn, integral_mul_const]
  have hint_rhs : Integrable (fun v ↦ B_xi * ‖g j v‖) (velocityMeasure vmin vmax) :=
    (L1.integrable_coeFn (g j)).norm.const_mul B_xi
  calc ∫ v, (∫ x in Set.Ioo 0 (l j),
          Real.exp (-∫ y in Set.Ioc 0 x, (0 + q j (y, v)) / v)) * ‖g j v‖
          ∂(velocityMeasure vmin vmax)
      ≤ ∫ v, B_xi * ‖g j v‖ ∂(velocityMeasure vmin vmax) :=
        integral_mono_ae hint_lhs hint_rhs (hv_bound.mono fun v hv_le ↦
          mul_le_mul_of_nonneg_right hv_le (norm_nonneg _))
    _ = B_xi * ‖g j‖ := by
        rw [integral_const_mul,
          integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable (g j)),
          ← eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable (g j)), ← Lp.norm_def]

/-- Exact norm bound `‖expLiftCLM ... 0‖ ≤ rSup r`. -/
theorem norm_expLiftCLM_zero_le {J : Type*} {r : J → ℝ} {vmin vmax : ℝ}
    (hr : ∀ j : J, 0 < r j) (hr_bdd : BddAbove (Set.range r)) :
    ‖expLiftCLM (vmin := vmin) (vmax := vmax) (fun j ↦ (hr j).le) hr_bdd 0‖ ≤ rSup r := by
  have hr_sup_nn : 0 ≤ rSup r := by rw [rSup_def]; exact Real.iSup_nonneg fun k ↦ (hr k).le
  refine ContinuousLinearMap.opNorm_le_bound _ hr_sup_nn fun h ↦ ?_
  have hh_sum : HasSum (fun j : J ↦ ‖h j‖) ‖h‖ := by
    simpa [ENNReal.toReal_one] using lp.hasSum_norm (by simp : 0 < (1 : ℝ≥0∞).toReal) h
  have he_sum : HasSum
      (fun j : J ↦ ‖expLiftCLM (vmin := vmin) (vmax := vmax) (fun k ↦ (hr k).le) hr_bdd 0 h j‖)
      ‖expLiftCLM (vmin := vmin) (vmax := vmax) (fun k ↦ (hr k).le) hr_bdd 0 h‖ := by
    simpa [ENNReal.toReal_one] using lp.hasSum_norm (by simp : 0 < (1 : ℝ≥0∞).toReal)
      (expLiftCLM (vmin := vmin) (vmax := vmax) (fun k ↦ (hr k).le) hr_bdd 0 h)
  refine hasSum_le_of_le he_sum (hh_sum.mul_left (rSup r)) fun j ↦ ?_
  have hnorm_eq :
      ‖expLiftCLM (vmin := vmin) (vmax := vmax) (fun k ↦ (hr k).le) hr_bdd 0 h j‖ =
        r j * ‖h j‖ := by
    rw [Lp.norm_def,
      eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _),
      ← integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable _)]
    calc ∫ p, ‖expLiftCLM (vmin := vmin) (vmax := vmax) (fun k ↦ (hr k).le) hr_bdd 0 h j p‖
            ∂(historyMeasure (r j) vmin vmax)
        = ∫ p, Real.exp ((0 : ℝ) * p.1) * ‖h j p.2‖ ∂(historyMeasure (r j) vmin vmax) := by
          refine integral_congr_ae ((expLiftCLM_coeFn (fun k ↦ (hr k).le) hr_bdd 0 h j).mono
            fun p hp ↦ ?_)
          dsimp only; rw [hp, norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
      _ = (∫ θ in Set.Ioo (-(r j)) 0, (1 : ℝ)) * ∫ v, ‖h j v‖ ∂(velocityMeasure vmin vmax) := by
          simp only [zero_mul, Real.exp_zero]
          exact integral_prod_mul (fun _ : ℝ ↦ (1 : ℝ)) (fun v : ℝ ↦ ‖h j v‖)
      _ = r j * ‖h j‖ := by
          rw [setIntegral_const, Measure.real_def, Real.volume_Ioo, sub_neg_eq_add, zero_add,
            ENNReal.toReal_ofReal (hr j).le, smul_eq_mul, mul_one,
            integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable (h j)),
            ← eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable (h j)), ← Lp.norm_def]
  rw [hnorm_eq]
  exact mul_le_mul_of_nonneg_right (le_rSup hr_bdd j) (norm_nonneg _)

/-- **Repaired Eq. `(5.19)`**: sound operator norm bound on `D_0`
incorporating the measure-length factors `lSup l` and `rSup r` on `X^{\mathsf{e}}` and `X^o`. -/
theorem norm_dirichletNetworkCLM_zero_le {J : Type*} {l r : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin)
    (hl : ∀ j : J, 0 < l j) (hl_bdd : BddAbove (Set.range l))
    (hr : ∀ j : J, 0 < r j) (hr_bdd : BddAbove (Set.range r))
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β)
    {γ₁ γ₂ : ℝ} (hq_bounds : ∀ j : J, ∀ᵐ p ∂(edgeMeasure (l j) vmin vmax),
      γ₁ ≤ q j p ∧ q j p ≤ γ₂) :
    ‖dirichletNetworkCLM hvmin (fun j ↦ (hl j).le) hl_bdd (fun j ↦ (hr j).le) hr_bdd
        hcoeff 0‖ ≤
      max (lSup l * Real.exp (lSup l * max |γ₁| |γ₂| / vmin)) (rSup r) := by
  have hl_sup_nn : 0 ≤ lSup l := by rw [lSup_def]; exact Real.iSup_nonneg fun k ↦ (hl k).le
  have hr_sup_nn : 0 ≤ rSup r := by rw [rSup_def]; exact Real.iSup_nonneg fun k ↦ (hr k).le
  let M_D : ℝ := max (lSup l * Real.exp (lSup l * max |γ₁| |γ₂| / vmin)) (rSup r)
  refine ContinuousLinearMap.opNorm_le_bound _ (le_max_of_le_right hr_sup_nn) fun y ↦ ?_
  rw [dirichletNetworkCLM_apply, WithLp.prod_norm_eq_of_L1, WithLp.toLp_fst, WithLp.toLp_snd]
  have h1 := ((XiCLM hvmin (fun j ↦ (hl j).le) hl_bdd hcoeff 0).le_opNorm y.fst).trans
    (mul_le_mul_of_nonneg_right (norm_XiCLM_zero_le_of_bounds hvmin hl hl_bdd hcoeff hq_bounds)
      (norm_nonneg _))
  have h2 := ((expLiftCLM (vmin := vmin) (vmax := vmax) (fun j ↦ (hr j).le) hr_bdd 0).le_opNorm
    y.snd).trans (mul_le_mul_of_nonneg_right (norm_expLiftCLM_zero_le hr hr_bdd) (norm_nonneg _))
  calc ‖XiCLM hvmin (fun j ↦ (hl j).le) hl_bdd hcoeff 0 y.fst‖ +
          ‖expLiftCLM (vmin := vmin) (vmax := vmax) (fun j ↦ (hr j).le) hr_bdd 0 y.snd‖
      ≤ M_D * ‖y.fst‖ + M_D * ‖y.snd‖ :=
        add_le_add (h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
          (h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))
    _ = M_D * ‖y‖ := by rw [← mul_add, WithLp.prod_norm_eq_of_L1]

/-- **Sharpness counterexample for the unamended bound `(5.19)` on `J = ℕ`**: with
`vmin = 1`, `vmax = 2`, `l_j = 1`, `r_j = 2`, `q_j = 0`, mass-preserving `β_j ≡ 1`, strictly
positive routing matrix `M_{ij} = (1/16)(1/2)^{i+j+2}` (satisfying `HasColumnL1Bound M` and
row-sum $\ell^1$ summability), and positive BV delay family
`η_j(θ) = ((θ + 2)/8) • I_V` (`varSup η r ≤ 1/4`), every Corollary 5.1 hypothesis holds
including mass conservation and `C < 1`, and `Real.exp (lSup l * 0 / vmin) = 1`, whereas
`2 ≤ ‖D_0‖` due to the omitted delay length factor `rSup r = 2`. -/
theorem exists_dirichletNetworkCLM_zero_norm_gt_exp :
    let vmin : ℝ := 1
    let vmax : ℝ := 2
    let l : ℕ → ℝ := fun _ ↦ 1
    let r : ℕ → ℝ := fun _ ↦ 2
    let q : ℕ → ℝ × ℝ → ℝ := fun _ _ ↦ 0
    let β : ℕ → ℝ × ℝ → ℝ := fun _ _ ↦ 1
    let M : ℕ → ℕ → ℝ := fun i j ↦ (1 / 16 : ℝ) * (1 / 2 : ℝ) ^ (i + j + 2)
    let η : ℕ → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax) :=
      fun _ θ ↦ ((θ + 2) / 8 : ℝ) • ContinuousLinearMap.id ℝ (VelocitySpace vmin vmax)
    (∀ j : ℕ, 0 < l j) ∧ 0 < lInf l ∧ BddAbove (Set.range l) ∧
      (∀ j : ℕ, 0 < r j) ∧ BddAbove (Set.range r) ∧
      ∃ hcoeff : KineticCoeffAssumptions l vmin vmax q β,
        BddAbove (Set.range fun j : ℕ ↦
          (eLpNorm (β j) ⊤ (velocityPairMeasure vmin vmax)).toReal) ∧
        DelayMeasureAssumptions r vmin vmax η ∧
        IsPositiveStieltjesFamily η r ∧
        BddAbove (Set.range fun j : ℕ ↦
          (eVariationOn (η j) (Set.Icc (-(r j)) 0)).toReal) ∧
        (∀ i j : ℕ, 0 < M i j) ∧ HasColumnL1Bound M ∧
        (∀ i : ℕ, Summable (fun j : ℕ ↦ M i j)) ∧
        Summable (fun i : ℕ ↦ |∑' j : ℕ, M i j|) ∧
        (∀ j : ℕ, ∀ᵐ p ∂(edgeMeasure (l j) vmin vmax), (0 : ℝ) ≤ q j p ∧ q j p ≤ 0) ∧
        (∀ j : ℕ, ∀ᵐ v' ∂(velocityMeasure vmin vmax),
          (∫ v, β j (v, v') ∂(velocityMeasure vmin vmax)) = 1) ∧
        max ((vmax / vmin) * varSup η r)
          (Real.exp (lSup l * max |(0 : ℝ)| |(0 : ℝ)| / vmin) * colNormSup M) < 1 ∧
        (1 : ℝ) = Real.exp (lSup l * (0 : ℝ) / vmin) ∧
        (2 : ℝ) ≤ ‖dirichletNetworkCLM (l := l) (r := r)
          (by simp [vmin] : (0 : ℝ) < vmin) (fun _ ↦ by simp [l])
          ⟨1, by rintro _ ⟨_, rfl⟩; simp [l]⟩ (fun _ ↦ by simp [r])
          ⟨2, by rintro _ ⟨_, rfl⟩; simp [r]⟩ hcoeff 0‖ := by
  intro vmin vmax l r q β M η
  have hl_pos : ∀ j : ℕ, 0 < l j := fun _ ↦ one_pos
  have hl_inf : 0 < lInf l := by rw [lInf_def]; simp [l]
  have hl_bdd : BddAbove (Set.range l) := ⟨1, by rintro _ ⟨_, rfl⟩; simp [l]⟩
  have hr_pos : ∀ j : ℕ, 0 < r j := fun _ ↦ by simp [r]
  have hr_bdd : BddAbove (Set.range r) := ⟨2, by rintro _ ⟨_, rfl⟩; simp [r]⟩
  have hcoeff : KineticCoeffAssumptions l vmin vmax q β :=
    { q_measurable := fun _ ↦ aestronglyMeasurable_const
      q_bounded := ⟨0, 0, fun _ ↦ Eventually.of_forall fun _ ↦ ⟨le_rfl, le_rfl⟩⟩
      β_measurable := fun _ ↦ aestronglyMeasurable_const
      β_nonneg := fun _ ↦ Eventually.of_forall fun _ ↦ zero_le_one
      β_memLp_top := fun _ ↦ memLp_top_const (1 : ℝ) }
  have hβ_le : ∀ j : ℕ, (eLpNorm (β j) ⊤ (velocityPairMeasure vmin vmax)).toReal ≤ 1 := fun j ↦ by
    have h1 : eLpNorm (β j) ⊤ (velocityPairMeasure vmin vmax) ≤ 1 := by
      change eLpNorm (fun _ : ℝ × ℝ ↦ (1 : ℝ)) ⊤ (velocityPairMeasure vmin vmax) ≤ 1
      rw [eLpNorm_exponent_top aestronglyMeasurable_const, ← ENNReal.ofReal_one]
      exact eLpNormEssSup_le_of_ae_bound (Eventually.of_forall fun _ ↦ (norm_one (α := ℝ)).le)
    exact (ENNReal.toReal_mono ENNReal.one_ne_top h1).trans_eq ENNReal.toReal_one
  have hβ_bdd : BddAbove (Set.range fun j : ℕ ↦
      (eLpNorm (β j) ⊤ (velocityPairMeasure vmin vmax)).toReal) :=
    ⟨1, by rintro _ ⟨j, rfl⟩; exact hβ_le j⟩
  have hvar_le : ∀ j : ℕ, eVariationOn (η j) (Set.Icc (-(r j)) 0) ≤ ENNReal.ofReal (1 / 4) := by
    intro j
    have hid_enorm : ‖ContinuousLinearMap.id ℝ (VelocitySpace vmin vmax)‖ₑ ≤ 1 := by
      rw [eNorm_eq_nnNorm]
      exact_mod_cast ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := VelocitySpace vmin vmax)
    have hη_mono : ∀ θ₁ θ₂ : ℝ, θ₁ ≤ θ₂ →
        edist (η j θ₁) (η j θ₂) ≤ ENNReal.ofReal ((θ₂ - θ₁) / 8) := fun θ₁ θ₂ h12 ↦ by
      rw [edist_comm, eDist_eq_eNorm_sub]
      have hsub : η j θ₂ - η j θ₁ =
          ((θ₂ - θ₁) / 8 : ℝ) • ContinuousLinearMap.id ℝ (VelocitySpace vmin vmax) := by
        dsimp [η]
        rw [← sub_smul]
        congr 1; ring
      rw [hsub, eNorm_smul, Real.eNorm_eq_ofReal_abs,
        abs_of_nonneg (div_nonneg (sub_nonneg.mpr h12) (by norm_num))]
      exact (mul_le_mul_of_nonneg_left hid_enorm (by positivity)).trans_eq (mul_one _)
    simp only [eVariationOn, iSup_le_iff, Prod.forall, Subtype.forall]
    rintro n u ⟨hu, hu_mem⟩
    have htele : ∀ k : ℕ,
        (∑ i ∈ Finset.range k, edist (η j (u (i + 1))) (η j (u i))) ≤
          ENNReal.ofReal ((u k - u 0) / 8) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, edist_comm]
        have hstep := hη_mono (u k) (u (k + 1)) (hu (Nat.le_succ k))
        have hsum := add_le_add ih hstep
        have hnonneg1 : 0 ≤ (u k - u 0) / 8 :=
          div_nonneg (sub_nonneg.mpr (hu (Nat.zero_le k))) (by norm_num)
        have hnonneg2 : 0 ≤ (u (k + 1) - u k) / 8 :=
          div_nonneg (sub_nonneg.mpr (hu (Nat.le_succ k))) (by norm_num)
        rw [← ENNReal.ofReal_add hnonneg1 hnonneg2] at hsum
        refine hsum.trans_eq (congrArg ENNReal.ofReal (by ring))
    refine (htele n).trans (ENNReal.ofReal_le_ofReal ?_)
    have hu0 : (-2 : ℝ) ≤ u 0 := by simpa [r] using (hu_mem 0).1
    have hun : u n ≤ 0 := (hu_mem n).2
    linarith
  have hη : DelayMeasureAssumptions r vmin vmax η :=
    { bv := fun j ↦ ((hvar_le j).trans_lt ENNReal.ofReal_lt_top).ne
      left_continuous := fun j θ₀ _ ↦
        ((((continuous_id.add continuous_const).div_const 8).smul
          continuous_const).continuousAt).continuousWithinAt }
  have hη_pos : IsPositiveStieltjesFamily η r := by
    rw [isPositiveStieltjesFamily_def]
    intro j θ₁ θ₂ _ h12 _ w hw
    rw [sub_apply]
    change 0 ≤ (((θ₂ + 2) / 8 : ℝ) • ContinuousLinearMap.id ℝ _ w -
      ((θ₁ + 2) / 8 : ℝ) • ContinuousLinearMap.id ℝ _ w)
    rw [← sub_smul, ContinuousLinearMap.id_apply]
    refine smul_nonneg ?_ hw
    linarith
  have hvar_toReal_le : ∀ j : ℕ,
      (eVariationOn (η j) (Set.Icc (-(r j)) 0)).toReal ≤ (1 / 4 : ℝ) := fun j ↦ by
    simpa [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 4)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top (hvar_le j)
  have hvar_bdd : BddAbove (Set.range fun j : ℕ ↦
      (eVariationOn (η j) (Set.Icc (-(r j)) 0)).toReal) :=
    ⟨1 / 4, by rintro _ ⟨j, rfl⟩; exact hvar_toReal_le j⟩
  have hvar_sup : varSup η r ≤ (1 / 4 : ℝ) := by
    rw [varSup_def]
    exact Real.iSup_le hvar_toReal_le (by norm_num)
  have hhalf_sum : HasSum (fun i : ℕ ↦ (1 / 2 : ℝ) ^ (i + 1)) 1 := by
    simpa only [pow_succ', show (1 / 2 : ℝ) * 2 = 1 by norm_num] using
      hasSum_geometric_two.mul_left (1 / 2 : ℝ)
  have hM_pos : ∀ i j : ℕ, 0 < M i j := fun i j ↦ by dsimp [M]; positivity
  have hcol : ∀ j : ℕ,
      HasSum (fun i : ℕ ↦ |M i j|) ((1 / 16 : ℝ) * (1 / 2 : ℝ) ^ (j + 1)) := fun j ↦ by
    have heq : (fun i : ℕ ↦ |M i j|) =
        fun i : ℕ ↦ ((1 / 16 : ℝ) * (1 / 2 : ℝ) ^ (j + 1)) * (1 / 2 : ℝ) ^ (i + 1) := by
      ext i
      dsimp [M]
      rw [abs_of_pos (by positivity), show i + j + 2 = (j + 1) + (i + 1) by omega, pow_add]
      ring
    rw [heq]
    simpa only [mul_one] using hhalf_sum.mul_left ((1 / 16 : ℝ) * (1 / 2 : ℝ) ^ (j + 1))
  have hM : HasColumnL1Bound M := by
    rw [hasColumnL1Bound_def]
    refine ⟨1 / 32, by norm_num, fun j ↦ ⟨(hcol j).summable, ?_⟩⟩
    rw [(hcol j).tsum_eq]
    have hpow : (1 / 2 : ℝ) ^ (j + 1) ≤ (1 / 2 : ℝ) ^ (1 : ℕ) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    linarith
  have hcol_le : colNormSup M ≤ (1 / 32 : ℝ) := by
    rw [colNormSup_def]
    refine Real.iSup_le (fun j ↦ ?_) (by norm_num)
    rw [(hcol j).tsum_eq]
    have hpow : (1 / 2 : ℝ) ^ (j + 1) ≤ (1 / 2 : ℝ) ^ (1 : ℕ) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    linarith
  have hrow : ∀ i : ℕ, HasSum (fun j : ℕ ↦ M i j) ((1 / 16 : ℝ) * (1 / 2 : ℝ) ^ (i + 1)) :=
    fun i ↦ by
      have heq : (fun j : ℕ ↦ M i j) =
          fun j : ℕ ↦ ((1 / 16 : ℝ) * (1 / 2 : ℝ) ^ (i + 1)) * (1 / 2 : ℝ) ^ (j + 1) := by
        ext j
        dsimp [M]
        rw [show i + j + 2 = (i + 1) + (j + 1) by omega, pow_add]
        ring
      rw [heq]
      simpa only [mul_one] using hhalf_sum.mul_left ((1 / 16 : ℝ) * (1 / 2 : ℝ) ^ (i + 1))
  have hrow_outer : HasSum (fun i : ℕ ↦ |∑' j : ℕ, M i j|) (1 / 16 : ℝ) := by
    have heq : (fun i : ℕ ↦ |∑' j : ℕ, M i j|) =
        fun i : ℕ ↦ (1 / 16 : ℝ) * (1 / 2 : ℝ) ^ (i + 1) := by
      ext i
      rw [(hrow i).tsum_eq, abs_of_pos (by positivity)]
    rw [heq]
    simpa only [mul_one] using hhalf_sum.mul_left (1 / 16 : ℝ)
  have hq_bounds : ∀ j : ℕ, ∀ᵐ p ∂(edgeMeasure (l j) vmin vmax),
      (0 : ℝ) ≤ q j p ∧ q j p ≤ 0 := fun _ ↦ Eventually.of_forall fun _ ↦ ⟨le_rfl, le_rfl⟩
  have hmass : ∀ j : ℕ, ∀ᵐ v' ∂(velocityMeasure vmin vmax),
      (∫ v, β j (v, v') ∂(velocityMeasure vmin vmax)) = 1 := fun _ ↦
    Eventually.of_forall fun _ ↦ by
      dsimp [β]
      rw [velocityMeasure_def, integral_const, Measure.real_def, Measure.restrict_apply_univ,
        Real.volume_Icc, show vmax - vmin = 1 by norm_num [vmin, vmax],
        ENNReal.toReal_ofReal zero_le_one, smul_eq_mul, mul_one]
  have hl_sup : lSup l = 1 := by rw [lSup_def]; simp [l]
  have hC_lt : max ((vmax / vmin) * varSup η r)
      (Real.exp (lSup l * max |(0 : ℝ)| |(0 : ℝ)| / vmin) * colNormSup M) < 1 := by
    rw [hl_sup]
    have h1 : (vmax / vmin) * varSup η r < 1 := by
      have : (vmax / vmin) * varSup η r ≤ (2 / 1 : ℝ) * (1 / 4 : ℝ) := by
        dsimp [vmin, vmax]; gcongr
      linarith
    have h2 : Real.exp ((1 : ℝ) * max |(0 : ℝ)| |(0 : ℝ)| / vmin) * colNormSup M < 1 := by
      simp only [abs_zero, max_self, mul_zero, zero_div, Real.exp_zero, one_mul]
      linarith
    exact max_lt h1 h2
  refine ⟨hl_pos, hl_inf, hl_bdd, hr_pos, hr_bdd, hcoeff, hβ_bdd, hη, hη_pos, hvar_bdd,
    hM_pos, hM, fun i ↦ (hrow i).summable, hrow_outer.summable, hq_bounds, hmass, hC_lt,
    by simp [hl_sup], ?_⟩
  have hmem_w : MemLp (fun _ : ℝ ↦ (1 : ℝ)) 1 (velocityMeasure vmin vmax) := memLp_const 1
  let w₀ : VelocitySpace vmin vmax := hmem_w.toLp (fun _ ↦ (1 : ℝ))
  have hw₀_norm : ‖w₀‖ = 1 := by
    rw [Lp.norm_toLp, eLpNorm_one_eq_lintegral_eNorm hmem_w.aestronglyMeasurable,
      velocityMeasure_def]
    simp [vmin, vmax]; norm_num
  let h₀ : JunctionSpace ℕ vmin vmax :=
    lp.single (E := fun _ : ℕ ↦ VelocitySpace vmin vmax) 1 0 w₀
  have hh₀_norm : ‖h₀‖ = 1 := by rw [lp.norm_single zero_lt_one, hw₀_norm]
  let y : NetworkBoundarySpace ℕ vmin vmax := WithLp.toLp 1 (0, h₀)
  have hy_norm : ‖y‖ = 1 := by
    dsimp [y]; rw [WithLp.prod_norm_eq_of_L1, WithLp.toLp_fst, WithLp.toLp_snd, norm_zero,
      zero_add, hh₀_norm]
  let D0 := dirichletNetworkCLM (l := l) (r := r)
    (by simp [vmin] : (0 : ℝ) < vmin) (fun j ↦ (hl_pos j).le) hl_bdd
    (fun j ↦ (hr_pos j).le) hr_bdd hcoeff 0
  have hD0y_norm : ‖D0 y‖ = 2 := by
    dsimp only [D0, y]
    rw [dirichletNetworkCLM_apply]
    simp only [WithLp.prod_norm_eq_of_L1, WithLp.toLp_fst, WithLp.toLp_snd, map_zero, norm_zero,
      zero_add]
    have hcomp_norm : ∀ j : ℕ,
        ‖expLiftCLM (vmin := vmin) (vmax := vmax) (fun k ↦ (hr_pos k).le) hr_bdd 0 h₀ j‖ =
          r j * ‖h₀ j‖ := by
      intro j
      rw [Lp.norm_def, eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _),
        ← integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable _)]
      calc ∫ p, ‖expLiftCLM (vmin := vmin) (vmax := vmax) (fun k ↦ (hr_pos k).le)
              hr_bdd 0 h₀ j p‖ ∂(historyMeasure (r j) vmin vmax)
          = ∫ p, Real.exp ((0 : ℝ) * p.1) * ‖h₀ j p.2‖ ∂(historyMeasure (r j) vmin vmax) := by
            refine integral_congr_ae ((expLiftCLM_coeFn (fun k ↦ (hr_pos k).le)
              hr_bdd 0 h₀ j).mono fun p hp ↦ ?_)
            dsimp only; rw [hp, norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
        _ = (∫ θ in Set.Ioo (-(r j)) 0, (1 : ℝ)) *
              ∫ v, ‖h₀ j v‖ ∂(velocityMeasure vmin vmax) := by
            simp only [zero_mul, Real.exp_zero]
            exact integral_prod_mul (fun _ : ℝ ↦ (1 : ℝ)) (fun v : ℝ ↦ ‖h₀ j v‖)
        _ = r j * ‖h₀ j‖ := by
            rw [setIntegral_const, Measure.real_def, Real.volume_Ioo, sub_neg_eq_add, zero_add,
              ENNReal.toReal_ofReal (hr_pos j).le, smul_eq_mul, mul_one,
              integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable (h₀ j)),
              ← eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable (h₀ j)), ← Lp.norm_def]
    have hsum :
        ‖expLiftCLM (vmin := vmin) (vmax := vmax) (fun k ↦ (hr_pos k).le) hr_bdd 0 h₀‖ =
          ∑' j : ℕ, ‖expLiftCLM (vmin := vmin) (vmax := vmax) (fun k ↦ (hr_pos k).le)
            hr_bdd 0 h₀ j‖ := by
      simpa [ENNReal.toReal_one] using
        (lp.hasSum_norm (by simp : 0 < (1 : ℝ≥0∞).toReal)
          (expLiftCLM (vmin := vmin) (vmax := vmax) (fun k ↦ (hr_pos k).le)
            hr_bdd 0 h₀)).tsum_eq.symm
    rw [hsum]
    simp_rw [hcomp_norm]
    rw [tsum_eq_single 0]
    · simp [h₀, hw₀_norm, r]
    · intro j hj
      simp [h₀, hj]
  calc (2 : ℝ) = ‖D0 y‖ := hD0y_norm.symm
    _ ≤ ‖D0‖ * ‖y‖ := D0.le_opNorm y
    _ = ‖D0‖ := by rw [hy_norm, mul_one]

/-- **K-polymorphic unconditional ISS estimate for fixed growth bound `HasGrowthBound (-a) N`**:
for any Banach input space `U` and bounded input operator `K : U →L[ℝ] NetworkBoundarySpace J vmin
vmax`, under mass conservation and
`C := max ((vmax / vmin) * varSup η r) (exp(lSup l * γbar / vmin) * colNormSup M) < 1`, every
`u : Lp U p posRayMeasure` (`p ∈ [1, ∞]`) satisfies the explicit ISS estimate with gain
`‖K‖ * (max vmax 1 / (1 - C)) * checkCp N a 1 p`. -/
theorem network_mildSolution_iss_estimate_of_hasGrowthBound {J U : Type*} {l r : J → ℝ}
    {vmin vmax : ℝ} (hvmin : 0 < vmin) (hv : vmin ≤ vmax)
    (hl : ∀ j : J, 0 < l j) (hl_inf : 0 < lInf l) (hl_bdd : BddAbove (Set.range l))
    (hr : ∀ j : J, 0 < r j) (hr_bdd : BddAbove (Set.range r))
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β)
    (hβ_bdd : BddAbove (Set.range fun j : J ↦
      (eLpNorm (β j) ⊤ (velocityPairMeasure vmin vmax)).toReal))
    {η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax)}
    (hη : DelayMeasureAssumptions r vmin vmax η) (hη_pos : IsPositiveStieltjesFamily η r)
    (hvar_bdd : BddAbove (Set.range fun j : J ↦
      (eVariationOn (η j) (Set.Icc (-(r j)) 0)).toReal))
    {M : J → J → ℝ} (hM : HasColumnL1Bound M) (hM_pos : ∀ i j : J, 0 ≤ M i j)
    {γ₁ γ₂ : ℝ} (hq_bounds : ∀ j : J, ∀ᵐ p ∂(edgeMeasure (l j) vmin vmax),
      γ₁ ≤ q j p ∧ q j p ≤ γ₂)
    (hmass : ∀ j : J, ∀ᵐ v' ∂(velocityMeasure vmin vmax),
      (∫ v, β j (v, v') ∂(velocityMeasure vmin vmax)) = 1)
    (hC_lt : max ((vmax / vmin) * varSup η r)
      (Real.exp (lSup l * max |γ₁| |γ₂| / vmin) * colNormSup M) < 1)
    {N a : ℝ} (ha : 0 < a)
    (hb : (networkCoupledSemigroup hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos
      hvar_bdd hM hM_pos).HasGrowthBound (-a) N)
    [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
    (K : U →L[ℝ] NetworkBoundarySpace J vmin vmax)
    (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f₀ : EdgeSpace J l vmin vmax) (φ₀ : HistorySpace J r vmin vmax)
    (u : Lp U p posRayMeasure) {t : ℝ} (ht : 0 ≤ t) :
    let hadmK := isLpAdmissible_comp_right
      (isLpAdmissible_networkBoundaryControlB hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd
        hη hη_pos hvar_bdd hM hM_pos p) K
    let ζ := mildSolution hadmK (WithLp.toLp 1 (f₀, φ₀)) (lp_memLpLoc u)
    let C := max ((vmax / vmin) * varSup η r)
      (Real.exp (lSup l * max |γ₁| |γ₂| / vmin) * colNormSup M)
    ‖(ζ t).fst‖ ≤ ‖ζ t‖ ∧
      ‖ζ t‖ ≤ N * Real.exp (-a * t) * (‖f₀‖ + ‖φ₀‖) +
        (‖K‖ * (max vmax 1 / (1 - C))) * checkCp N a 1 p * ‖u‖ := by
  let C : ℝ := max ((vmax / vmin) * varSup η r)
    (Real.exp (lSup l * max |γ₁| |γ₂| / vmin) * colNormSup M)
  let T := networkCoupledSemigroup hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos
    hvar_bdd hM hM_pos
  let B := networkBoundaryControlB hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos
    hvar_bdd hM hM_pos
  have hden_pos : 0 < 1 - C := sub_pos.mpr hC_lt
  have hPD_le : ∀ lam : ℝ, 0 ≤ lam →
      ‖boundaryFeedbackCLM hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη hvar_bdd hM lam‖ ≤ C :=
    fun _ hlam ↦ norm_boundaryFeedbackCLM_le_of_mass_conservation hvmin hv hl hl_bdd hr hr_bdd
      hcoeff hβ_bdd hη hvar_bdd hM hq_bounds hmass hlam
  let γ₁₀ := Classical.choose hcoeff.q_bounded
  let γ₂₀ := Classical.choose (Classical.choose_spec hcoeff.q_bounded)
  let γbar₀ : ℝ := max |γ₁₀| |γ₂₀|
  have hγbar₀_nn : 0 ≤ γbar₀ := le_max_of_le_left (abs_nonneg _)
  have hvmax_pos : 0 < vmax := hvmin.trans_le hv
  let hadmK := isLpAdmissible_comp_right
    (isLpAdmissible_networkBoundaryControlB hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη
      hη_pos hvar_bdd hM hM_pos p) K
  let hadmB := isLpAdmissible_networkBoundaryControlB hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff
    hβ_bdd hη hη_pos hvar_bdd hM hM_pos p
  have hKu_mem : MemLp (fun s ↦ K (u s)) p posRayMeasure := by
    have hae : AEStronglyMeasurable (fun s ↦ K (u s)) posRayMeasure :=
      K.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u)
    refine ((Lp.memLp u).const_smul ‖K‖).of_le hae (Eventually.of_forall fun s ↦ ?_)
    rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (norm_nonneg K)]
    exact K.le_opNorm (u s)
  have hKu_loc : MemLpLoc p (fun s ↦ K (u s)) := fun τ hτ ↦
    (hKu_mem.restrict _).mono_measure (by
      rw [intervalMeasure_eq_posRayMeasure_restrict])
  have hconv_bound : ‖liftedInputMap hadmK t (lp_memLpLoc u)‖ ≤
      (N * (max vmax 1 / (1 - C))) *
        ∫ s in Set.Ioc 0 t, Real.exp (-a * (t - s)) * ‖K (u s)‖ := by
    let I : ℝ := ∫ s in Set.Ioc 0 t, Real.exp (-a * (t - s)) * ‖K (u s)‖
    have hI_nn : 0 ≤ I := setIntegral_nonneg measurableSet_Ioc fun _ _ ↦
      mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)
    have hN_nn : 0 ≤ N := zero_le_one.trans hb.one_le
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let δ : ℝ := min 1 (ε / (N * (1 - C)⁻¹ * I + 1))
    have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity))
    let K_B : ℝ := (max vmax 1 + δ) / (1 - C)
    have hK_B_nn : 0 ≤ K_B := by positivity
    let lam₁ : ℝ := max (γbar₀ + 1) (γbar₀ * (vmax / δ + 1) + 1)
    have hres_ub : ∀ lam : ℝ, lam₁ ≤ lam → 0 < lam →
        ∃ hlam : lam ∈ T.generator.resolventSet,
          ‖(ExtrapolationSpace.resolventEquiv T lam hlam).toContinuousLinearMap.comp B‖ ≤
            K_B / lam := by
      intro lam hlam hlam_pos
      have hlam_gt₀ : max 0 γbar₀ < lam := by
        have h1 : γbar₀ + 1 ≤ lam := (le_max_left _ _).trans hlam
        exact max_lt hlam_pos (by linarith)
      have hr_lt : gelfandRadius (boundaryFeedbackCLM hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd
          hη hvar_bdd hM lam) < 1 :=
        (gelfandRadius_le_norm _).trans_lt ((hPD_le lam hlam_pos.le).trans_lt hC_lt)
      have hlam_res : lam ∈ T.generator.resolventSet := by
        rw [networkCoupledSemigroup_generator]
        exact mem_resolventSet_kineticCoupledOp hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη
          hvar_bdd hM hr_lt
      refine ⟨hlam_res, ?_⟩
      rw [resolventEquiv_comp_networkBoundaryControlB hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff
        hβ_bdd hη hη_pos hvar_bdd hM hM_pos hr_lt hlam_res]
      have hD_le : ‖dirichletNetworkCLM hvmin (fun j ↦ (hl j).le) hl_bdd
          (fun j ↦ (hr j).le) hr_bdd hcoeff lam‖ ≤ (max vmax 1 + δ) / lam := by
        refine (norm_dirichletNetworkCLM_le_of_gt hvmin hv hl hl_bdd hr hr_bdd hcoeff
          hlam_gt₀).trans ?_
        refine max_le ?_ (div_le_div_of_nonneg_right
          (by linarith [le_max_right vmax 1]) hlam_pos.le)
        have hsub_pos : 0 < lam - γbar₀ := by
          have : γbar₀ + 1 ≤ lam := (le_max_left _ _).trans hlam
          linarith
        have h2 : γbar₀ * (vmax / δ + 1) < lam := by
          have : γbar₀ * (vmax / δ + 1) + 1 ≤ lam := (le_max_right _ _).trans hlam
          linarith
        have hmul : lam * vmax ≤ (vmax + δ) * (lam - γbar₀) := by
          have h3 : γbar₀ * vmax ≤ δ * (lam - γbar₀) := by
            have h4 : γbar₀ * (vmax / δ) ≤ lam - γbar₀ := by nlinarith
            calc γbar₀ * vmax = δ * (γbar₀ * (vmax / δ)) := by field_simp [hδ_pos.ne']
              _ ≤ δ * (lam - γbar₀) := mul_le_mul_of_nonneg_left h4 hδ_pos.le
          nlinarith
        rw [div_le_div_iff₀ hsub_pos hlam_pos]
        calc vmax * lam = lam * vmax := mul_comm _ _
          _ ≤ (vmax + δ) * (lam - γbar₀) := hmul
          _ ≤ (max vmax 1 + δ) * (lam - γbar₀) :=
              mul_le_mul_of_nonneg_right (by linarith [le_max_left vmax 1]) hsub_pos.le
      have hinv_le : ‖invOneSub (boundaryFeedbackCLM hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd
          hη hvar_bdd hM lam)‖ ≤ (1 - C)⁻¹ := by
        refine (norm_invOneSub_le_of_norm_lt_one
          ((hPD_le lam hlam_pos.le).trans_lt hC_lt)).trans ?_
        rw [inv_le_inv₀ (sub_pos.mpr ((hPD_le lam hlam_pos.le).trans_lt hC_lt)) hden_pos]
        exact sub_le_sub_left (hPD_le lam hlam_pos.le) 1
      calc ‖(dirichletNetworkCLM hvmin (fun j ↦ (hl j).le) hl_bdd (fun j ↦ (hr j).le) hr_bdd
              hcoeff lam).comp
              (invOneSub (boundaryFeedbackCLM hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη
                hvar_bdd hM lam))‖
          ≤ ‖dirichletNetworkCLM hvmin (fun j ↦ (hl j).le) hl_bdd (fun j ↦ (hr j).le) hr_bdd
                hcoeff lam‖ *
              ‖invOneSub (boundaryFeedbackCLM hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη
                hvar_bdd hM lam)‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ((max vmax 1 + δ) / lam) * (1 - C)⁻¹ :=
            mul_le_mul hD_le hinv_le (norm_nonneg _) (by positivity)
        _ = K_B / lam := by dsimp [K_B]; ring
    have heq_lifted : liftedInputMap hadmK t (lp_memLpLoc u) = liftedInputMap hadmB t hKu_loc :=
      ExtrapolationSpace.embed_injective T <| by
        rw [embed_liftedInputMap, embed_liftedInputMap]; rfl
    have hbd_delta :=
      heq_lifted ▸ norm_liftedInputMap_le_of_resolvent_mul_le hadmB hb hres_ub t hKu_loc
    have herr_le : N * (1 - C)⁻¹ * I * δ ≤ ε := by
      have hδ_le : δ ≤ ε / (N * (1 - C)⁻¹ * I + 1) := min_le_right _ _
      calc N * (1 - C)⁻¹ * I * δ
          ≤ N * (1 - C)⁻¹ * I * (ε / (N * (1 - C)⁻¹ * I + 1)) :=
            mul_le_mul_of_nonneg_left hδ_le (by positivity)
        _ ≤ (N * (1 - C)⁻¹ * I + 1) * (ε / (N * (1 - C)⁻¹ * I + 1)) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = ε := mul_div_cancel₀ _ (by positivity)
    calc ‖liftedInputMap hadmK t (lp_memLpLoc u)‖
        ≤ N * K_B * I := hbd_delta
      _ = N * (max vmax 1 / (1 - C)) * I + N * (1 - C)⁻¹ * I * δ := by dsimp [K_B]; ring
      _ ≤ N * (max vmax 1 / (1 - C)) * I + ε := add_le_add_right herr_le _
  have hKu_int : IntegrableOn (fun s ↦ Real.exp (-a * (t - s)) * ‖K (u s)‖) (Set.Ioc 0 t)
      volume := by
    have hint_u : IntegrableOn (fun s ↦ ‖(u : ℝ → U) s‖) (Set.Ioc 0 t) volume :=
      ((lp_memLpLoc u).integrableOn_Ioc t).norm
    refine (hint_u.const_mul ‖K‖).mono'
      ((Continuous.aestronglyMeasurable (by fun_prop)).mul
        ((K.continuous.comp_aestronglyMeasurable
          ((lp_memLpLoc u).integrableOn_Ioc t).aestronglyMeasurable).norm)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))]
    have hexp1 : Real.exp (-a * (t - s)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hs.2, ha])
    calc Real.exp (-a * (t - s)) * ‖K (u s)‖
        ≤ 1 * (‖K‖ * ‖u s‖) :=
          mul_le_mul hexp1 (K.le_opNorm _) (norm_nonneg _) zero_le_one
      _ = ‖K‖ * ‖u s‖ := one_mul _
  have hu_int :
      IntegrableOn (fun s ↦ Real.exp (-a * (t - s)) * ‖(u : ℝ → U) s‖)
        (Set.Ioc 0 t) volume := by
    have hint_u : IntegrableOn (fun s ↦ ‖(u : ℝ → U) s‖) (Set.Ioc 0 t) volume :=
      ((lp_memLpLoc u).integrableOn_Ioc t).norm
    refine hint_u.mono'
      ((Continuous.aestronglyMeasurable (by fun_prop)).mul
        (((lp_memLpLoc u).integrableOn_Ioc t).aestronglyMeasurable.norm)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (Real.exp_le_one_iff.mpr (by nlinarith [hs.2, ha]))
  have hint_Ku_le :
      ∫ s in Set.Ioc 0 t, Real.exp (-a * (t - s)) * ‖K (u s)‖ ≤
        ‖K‖ * ∫ s in Set.Ioc 0 t, Real.exp (-a * (t - s)) * ‖u s‖ := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on hKu_int (hu_int.const_mul ‖K‖) measurableSet_Ioc
      fun s _ ↦ ?_
    calc Real.exp (-a * (t - s)) * ‖K (u s)‖
        ≤ Real.exp (-a * (t - s)) * (‖K‖ * ‖u s‖) :=
          mul_le_mul_of_nonneg_left (K.le_opNorm _) (Real.exp_pos _).le
      _ = ‖K‖ * (Real.exp (-a * (t - s)) * ‖u s‖) := by ring
  have hN_pos : 0 < N := lt_of_lt_of_le zero_lt_one hb.one_le
  have hcheck : checkCp N a 1 p = N * checkCp 1 a 1 p := by
    rcases eq_or_lt_of_le (Fact.out : (1 : ℝ≥0∞) ≤ p) with rfl | hp1
    · simp [checkCp_one]
    · rcases eq_or_lt_of_le (le_top : p ≤ ⊤) with rfl | hptop
      · simp [checkCp_top]; ring
      · simp [checkCp_of_one_lt_of_lt_top _ _ _ hp1 hptop]
  have hbound_u :
      ‖liftedInputMap hadmK t (lp_memLpLoc u)‖ ≤
        (‖K‖ * (max vmax 1 / (1 - C))) * checkCp N a 1 p * ‖u‖ := by
    calc ‖liftedInputMap hadmK t (lp_memLpLoc u)‖
        ≤ (N * (max vmax 1 / (1 - C))) *
            ∫ s in Set.Ioc 0 t, Real.exp (-a * (t - s)) * ‖K (u s)‖ := hconv_bound
      _ ≤ (N * (max vmax 1 / (1 - C))) *
            (‖K‖ * ∫ s in Set.Ioc 0 t, Real.exp (-a * (t - s)) * ‖u s‖) :=
          mul_le_mul_of_nonneg_left hint_Ku_le (by positivity)
      _ ≤ (N * (max vmax 1 / (1 - C))) * (‖K‖ * (checkCp 1 a 1 p * ‖u‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (norm_exp_conv_le_checkCp_one ha u ht) (norm_nonneg K))
            (by positivity)
      _ = (‖K‖ * (max vmax 1 / (1 - C))) * (N * checkCp 1 a 1 p) * ‖u‖ := by ring
      _ = (‖K‖ * (max vmax 1 / (1 - C))) * checkCp N a 1 p * ‖u‖ := by rw [hcheck]
  let z₀ : NetworkStateSpace J l r vmin vmax := WithLp.toLp 1 (f₀, φ₀)
  let ζ := mildSolution hadmK z₀ (lp_memLpLoc u)
  have hfst_le : ‖(ζ t).fst‖ ≤ ‖ζ t‖ := by
    rw [WithLp.prod_norm_eq_of_L1]
    linarith [norm_nonneg (ζ t).snd]
  have hz₀_norm : ‖z₀‖ = ‖f₀‖ + ‖φ₀‖ := by
    dsimp [z₀]; rw [WithLp.prod_norm_eq_of_L1, WithLp.toLp_fst, WithLp.toLp_snd]
  refine ⟨hfst_le, ?_⟩
  change ‖mildSolution hadmK z₀ (lp_memLpLoc u) t‖ ≤ _
  rw [mildSolution_def]
  calc ‖T.realOperator t z₀ + liftedInputMap hadmK t (lp_memLpLoc u)‖
      ≤ ‖T.realOperator t z₀‖ + ‖liftedInputMap hadmK t (lp_memLpLoc u)‖ := norm_add_le _ _
    _ ≤ N * Real.exp (-a * t) * ‖z₀‖ +
          (‖K‖ * (max vmax 1 / (1 - C))) * checkCp N a 1 p * ‖u‖ :=
        add_le_add (((T.realOperator t).le_opNorm z₀).trans
          (mul_le_mul_of_nonneg_right (hb.bound t ht) (norm_nonneg z₀))) hbound_u
    _ = N * Real.exp (-a * t) * (‖f₀‖ + ‖φ₀‖) +
          (‖K‖ * (max vmax 1 / (1 - C))) * checkCp N a 1 p * ‖u‖ := by
        rw [hz₀_norm]

/-- **Explicit unconditional ISS estimate for fixed growth bound `HasGrowthBound (-a) N`**:
under mass conservation and `C := max ((vmax / vmin) * varSup η r) (exp(lSup l * γbar / vmin) *
colNormSup M) < 1`, for every `p ∈ [1, ∞]`, `f₀ : X^{\mathsf{e}}`, `φ₀ : X^o`, and
`u : Lp (JunctionSpace J vmin vmax) p posRayMeasure`,
`‖z(t)‖ ≤ ‖ζ(t)‖ ≤ N e^{-at}(‖f₀‖ + ‖φ₀‖) + (colNormSup M * (max vmax 1 / (1 - C))) *`
`checkCp N a 1 p * ‖u‖`
without using Appendix Lemma A.1's unachievable resolvent lower bound `c`. -/
theorem network_iss_estimate_of_hasGrowthBound {J : Type*} {l r : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hv : vmin ≤ vmax)
    (hl : ∀ j : J, 0 < l j) (hl_inf : 0 < lInf l) (hl_bdd : BddAbove (Set.range l))
    (hr : ∀ j : J, 0 < r j) (hr_bdd : BddAbove (Set.range r))
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β)
    (hβ_bdd : BddAbove (Set.range fun j : J ↦
      (eLpNorm (β j) ⊤ (velocityPairMeasure vmin vmax)).toReal))
    {η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax)}
    (hη : DelayMeasureAssumptions r vmin vmax η) (hη_pos : IsPositiveStieltjesFamily η r)
    (hvar_bdd : BddAbove (Set.range fun j : J ↦
      (eVariationOn (η j) (Set.Icc (-(r j)) 0)).toReal))
    {M : J → J → ℝ} (hM : HasColumnL1Bound M) (hM_pos : ∀ i j : J, 0 ≤ M i j)
    {γ₁ γ₂ : ℝ} (hq_bounds : ∀ j : J, ∀ᵐ p ∂(edgeMeasure (l j) vmin vmax),
      γ₁ ≤ q j p ∧ q j p ≤ γ₂)
    (hmass : ∀ j : J, ∀ᵐ v' ∂(velocityMeasure vmin vmax),
      (∫ v, β j (v, v') ∂(velocityMeasure vmin vmax)) = 1)
    (hC_lt : max ((vmax / vmin) * varSup η r)
      (Real.exp (lSup l * max |γ₁| |γ₂| / vmin) * colNormSup M) < 1)
    {N a : ℝ} (ha : 0 < a)
    (hb : (networkCoupledSemigroup hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos
      hvar_bdd hM hM_pos).HasGrowthBound (-a) N)
    (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f₀ : EdgeSpace J l vmin vmax) (φ₀ : HistorySpace J r vmin vmax)
    (u : Lp (JunctionSpace J vmin vmax) p posRayMeasure) {t : ℝ} (ht : 0 ≤ t) :
    let C := max ((vmax / vmin) * varSup η r)
      (Real.exp (lSup l * max |γ₁| |γ₂| / vmin) * colNormSup M)
    ‖networkEdgeSolution hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos hvar_bdd hM
        hM_pos p f₀ φ₀ (lp_memLpLoc u) t‖ ≤
      ‖networkMildState hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos hvar_bdd hM
        hM_pos p f₀ φ₀ (lp_memLpLoc u) t‖ ∧
      ‖networkMildState hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos hvar_bdd hM
          hM_pos p f₀ φ₀ (lp_memLpLoc u) t‖ ≤
        N * Real.exp (-a * t) * (‖f₀‖ + ‖φ₀‖) +
          (colNormSup M * (max vmax 1 / (1 - C))) * checkCp N a 1 p * ‖u‖ := by
  have h := network_mildSolution_iss_estimate_of_hasGrowthBound hvmin hv hl hl_inf hl_bdd hr hr_bdd
    hcoeff hβ_bdd hη hη_pos hvar_bdd hM hM_pos hq_bounds hmass hC_lt ha hb
    (networkInputK vmin vmax M hM) p f₀ φ₀ u ht
  refine ⟨h.1, h.2.trans ?_⟩
  have hC_pos : 0 < 1 - max ((vmax / vmin) * varSup η r)
      (Real.exp (lSup l * max |γ₁| |γ₂| / vmin) * colNormSup M) := sub_pos.mpr hC_lt
  have hK_le := norm_networkInputK_le vmin vmax M hM
  have hcp_nn : 0 ≤ checkCp N a 1 p :=
    (checkCp_pos (lt_of_lt_of_le zero_lt_one hb.one_le) ha zero_lt_one).le
  gcongr

/-- **Corollary 5.1 (repaired eq. `(5.17)`)**: under mass
conservation and `C := max ((vmax / vmin) * varSup η r) (exp(lSup l * γbar / vmin) *
colNormSup M) < 1`, we have:
1. `‖P D_0‖ ≤ C < 1`,
2. `gelfandRadius Λ ≤ C < 1` (by `(Λ g) = (P D_0)^2 (g, 0)` on the first block, or `r(P D_0) < 1`),
3. exponential $L^p$-ISS for every `p ∈ [1, ∞]`, and
4. explicit unconditional exponential decay and $L^p$/$L^\infty$ ISS gain bounds on both
   `networkMildState` and `networkEdgeSolution` (without Appendix Lemma A.1's unachievable `c`). -/
theorem network_iss_of_mass_conservation {J : Type*} {l r : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hv : vmin ≤ vmax)
    (hl : ∀ j : J, 0 < l j) (hl_inf : 0 < lInf l) (hl_bdd : BddAbove (Set.range l))
    (hr : ∀ j : J, 0 < r j) (hr_bdd : BddAbove (Set.range r))
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β)
    (hβ_bdd : BddAbove (Set.range fun j : J ↦
      (eLpNorm (β j) ⊤ (velocityPairMeasure vmin vmax)).toReal))
    {η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax)}
    (hη : DelayMeasureAssumptions r vmin vmax η) (hη_pos : IsPositiveStieltjesFamily η r)
    (hvar_bdd : BddAbove (Set.range fun j : J ↦
      (eVariationOn (η j) (Set.Icc (-(r j)) 0)).toReal))
    {M : J → J → ℝ} (hM : HasColumnL1Bound M) (hM_pos : ∀ i j : J, 0 ≤ M i j)
    {γ₁ γ₂ : ℝ} (hq_bounds : ∀ j : J, ∀ᵐ p ∂(edgeMeasure (l j) vmin vmax),
      γ₁ ≤ q j p ∧ q j p ≤ γ₂)
    (hmass : ∀ j : J, ∀ᵐ v' ∂(velocityMeasure vmin vmax),
      (∫ v, β j (v, v') ∂(velocityMeasure vmin vmax)) = 1)
    (hC_lt : max ((vmax / vmin) * varSup η r)
      (Real.exp (lSup l * max |γ₁| |γ₂| / vmin) * colNormSup M) < 1) :
    let C := max ((vmax / vmin) * varSup η r)
      (Real.exp (lSup l * max |γ₁| |γ₂| / vmin) * colNormSup M)
    let T := networkCoupledSemigroup hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos
      hvar_bdd hM hM_pos
    let B := networkBoundaryControlB hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos
      hvar_bdd hM hM_pos
    let K := networkInputK vmin vmax M hM
    ‖boundaryFeedbackCLM hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη hvar_bdd hM 0‖ ≤ C ∧
    gelfandRadius
      (transmissionOp hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη hvar_bdd hM) < 1 ∧
    (∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], IsExpLpISS T B K p) ∧
    ∃ N a : ℝ, 0 < N ∧ 0 < a ∧ T.HasGrowthBound (-a) N ∧
      (∀ (p : ℝ≥0∞) [Fact (1 ≤ p)] (f₀ : EdgeSpace J l vmin vmax)
          (φ₀ : HistorySpace J r vmin vmax) (u : Lp (JunctionSpace J vmin vmax) p posRayMeasure)
          {t : ℝ}, 0 ≤ t →
        ‖networkEdgeSolution hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos hvar_bdd
            hM hM_pos p f₀ φ₀ (lp_memLpLoc u) t‖ ≤
          ‖networkMildState hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos hvar_bdd
            hM hM_pos p f₀ φ₀ (lp_memLpLoc u) t‖ ∧
        ‖networkMildState hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos hvar_bdd hM
            hM_pos p f₀ φ₀ (lp_memLpLoc u) t‖ ≤
          N * Real.exp (-a * t) * (‖f₀‖ + ‖φ₀‖) +
            (colNormSup M * (max vmax 1 / (1 - C))) * checkCp N a 1 p * ‖u‖) ∧
      (∀ (f₀ : EdgeSpace J l vmin vmax) (φ₀ : HistorySpace J r vmin vmax)
          (u : Lp (JunctionSpace J vmin vmax) ⊤ posRayMeasure) {t : ℝ}, 0 ≤ t →
        ‖networkEdgeSolution hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos hvar_bdd
            hM hM_pos ⊤ f₀ φ₀ (lp_memLpLoc u) t‖ ≤
          N * Real.exp (-a * t) * (‖f₀‖ + ‖φ₀‖) +
            (N * colNormSup M * max vmax 1 / (a * (1 - C))) * ‖u‖) := by
  intro C T B K
  have hPD0_le : ‖boundaryFeedbackCLM hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη hvar_bdd
      hM 0‖ ≤ C :=
    norm_boundaryFeedbackCLM_zero_le_of_mass_conservation hvmin hv hl hl_bdd hr hr_bdd hcoeff
      hβ_bdd hη hvar_bdd hM hq_bounds hmass
  have hr_PD0 : gelfandRadius (boundaryFeedbackCLM hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη
      hvar_bdd hM 0) < 1 := (gelfandRadius_le_norm _).trans_lt (hPD0_le.trans_lt hC_lt)
  have hr_lam : gelfandRadius (transmissionOp hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη
      hvar_bdd hM) < 1 :=
    (gelfandRadius_boundaryFeedbackCLM_zero_lt_one_iff hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd
      hη hvar_bdd hM).mp hr_PD0
  have hiss_all : ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], IsExpLpISS T B K p := fun p _ ↦
    (network_isExpLpISS_iff hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos hvar_bdd
      hM hM_pos p).mpr hr_lam
  have hω : T.growthBound < 0 :=
    (networkCoupledSemigroup_growthBound_lt_zero_iff_transmissionOp hvmin hv hl hl_inf hl_bdd hr
      hr_bdd hcoeff hβ_bdd hη hη_pos hvar_bdd hM hM_pos).mpr hr_lam
  have hstab := T.isUniformlyExponentiallyStable_iff_growthBound_lt_zero.mpr hω
  obtain ⟨a, ha, N, hb⟩ := T.isUniformlyExponentiallyStable_iff.mp hstab
  refine ⟨hPD0_le, hr_lam, hiss_all, N, a, lt_of_lt_of_le zero_lt_one hb.one_le, ha, hb, ?_, ?_⟩
  · intro p _ f₀ φ₀ u t ht
    exact network_iss_estimate_of_hasGrowthBound hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd
      hη hη_pos hvar_bdd hM hM_pos hq_bounds hmass hC_lt ha hb p f₀ φ₀ u ht
  · intro f₀ φ₀ u t ht
    obtain ⟨h1, h2⟩ := network_iss_estimate_of_hasGrowthBound hvmin hv hl hl_inf hl_bdd hr hr_bdd
      hcoeff hβ_bdd hη hη_pos hvar_bdd hM hM_pos hq_bounds hmass hC_lt ha hb ⊤ f₀ φ₀ u ht
    refine h1.trans (h2.trans_eq ?_)
    rw [checkCp_top, mul_one]
    have ha_ne : a ≠ 0 := ha.ne'
    have hden_ne : (1 - C) ≠ 0 := (sub_pos.mpr hC_lt).ne'
    dsimp only [C] at hden_ne ⊢
    field_simp [ha_ne, hden_ne]

end Corollary52

end Papers.arxiv_2604_11031

end
