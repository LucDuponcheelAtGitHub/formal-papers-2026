module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viktor Khamzin, Mikhail Lifshits,
   "Estimates of $mm$-entropy of a stable Lévy process", arXiv:2605.28204v1,
   https://arxiv.org/abs/2605.28204. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_28204.SmallJumpsMeas

import TauCeti.Probability.PointProcess.Poisson.Independence
import TauCeti.Probability.PointProcess.Poisson.Law

/-!
# Probabilistic Tail Bounds for Stopping-Time Discretization (`Section 4.3`)

This module formalizes the two probabilistic tail estimates of Section 4.3 of Khamzin and Lifshits
(`arXiv:2605.28204v1`) for the unit-truncated Lévy process
$X_1(t) = \int_0^t \int_{|u| \le 1} u\,N(du, ds)$ (`unitTruncProcess`) and its recursive exit
times $(\tau_j)$:

1. **Step count bound (Eq. (22), `mm_stable_J0C_260626.tex:861`, `prob_tau_le_bound`)**:
   By Markov's inequality and Campbell's formula on the total variation of $X_1$ over
   $[0, 2\varepsilon^{-\alpha}]$, $\mathbb{P}(\tau_M \le 2\varepsilon^{-\alpha}) \le \delta / 6$.
2. **Short-step bound (Eq. (24), `mm_stable_J0C_260626.tex:892`, `prob_tau_sub_le_bound`)**:
   By dyadic right-approximation of $\tau_j$, independence of disjoint Poisson restrictions,
   Etemadi's maximal inequality (`measureReal_sSup_Icc_gt_three_mul_le_of_isCadlag`), and Markov's
   inequality, $\mathbb{P}(\tau_{j+1} \le T,\, \tau_{j+1} - \tau_j \le h) \le
   36 \frac{d_1 + d_2}{1 - \alpha} h$.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped unitInterval ENNReal NNReal

namespace Papers.arxiv_2605_28204

public section

section SmallJumpTailBounds

private lemma measurableSet_abs_le_one : MeasurableSet {u : ℝ | |u| ≤ 1} :=
  measurableSet_le continuous_abs.measurable measurable_const

private lemma isCadlag_unitTruncProcess (ω : Measure (ℝ × ℝ)) :
    IsCadlag (fun t : ℝ≥0 ↦ unitTruncProcess (t : ℝ) ω) := by
  simpa only [unitTruncProcess_apply] using isCadlag_fvPrmProcess 0 {u : ℝ | |u| ≤ 1} ω

private lemma tendsto_toNNReal_nhdsGE {u : ℕ → ℝ} {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hlim : Tendsto u atTop (𝓝 t₀)) (hge : ∀ n, t₀ ≤ u n) :
    Tendsto (fun n ↦ Real.toNNReal (u n)) atTop (𝓝[≥] Real.toNNReal t₀) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨continuous_real_toNNReal.continuousAt.tendsto.comp hlim, Eventually.of_forall fun n ↦ ?_⟩
  exact (Real.toNNReal_le_toNNReal_iff (ht₀.trans (hge n))).mpr (hge n)

/-- Step 2 (Eq. (22), `mm_stable_J0C_260626.tex:861`): Markov's inequality on total variation over
`[0, 2 * ε ^ (-α)]` bounds `P(τ_M ≤ 2 * ε ^ (-α)) ≤ δ / 6`. -/
lemma prob_tau_le_bound {α d₁ d₂ ε δ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂)
    (hε : 0 < ε) (hδ : 0 < δ) {M : ℕ} (hM_pos : 1 ≤ M)
    (hM : (24 * (d₁ + d₂) / ((1 - α) * δ)) * ε ^ (-α) ≤ (M : ℝ)) :
    (fvStableLaw α d₁ d₂).real
        {ω : Measure (ℝ × ℝ) | tau (unitTruncProcess · ω) (2 * ε ^ (-α)) M ≤ 2 * ε ^ (-α)} ≤
      δ / 6 := by
  let P := fvStableLaw α d₁ d₂
  let S : Set ℝ := {u : ℝ | |u| ≤ 1}
  let T : ℝ := 2 * ε ^ (-α)
  have hT : 0 < T := by positivity
  have hS : MeasurableSet S := measurableSet_abs_le_one
  have hfv := isFiniteVariationLevyMeasure_twoSidedStableLevyMeasure hα0 hα1 hd₁ hd₂
  let V (ω : Measure (ℝ × ℝ)) : ℝ≥0∞ := ∫⁻ p in Ioc (0 : ℝ) T ×ˢ S, ENNReal.ofReal |p.2| ∂ω
  have hV_ge : ∀ ω, fvPrmGood ω → tau (unitTruncProcess · ω) T M ≤ T →
      ENNReal.ofReal ((M : ℝ) * (1 / 2)) ≤ V ω := by
    intro ω hω htauM
    have hcad := isCadlag_unitTruncProcess ω
    have hmono := tau_strictMono (f := (unitTruncProcess · ω)) hcad T
    have hterm : ∀ j ∈ Finset.range M,
        ENNReal.ofReal (1 / 2) ≤
          ∫⁻ p in
              Ioc (tau (unitTruncProcess · ω) T j) (tau (unitTruncProcess · ω) T (j + 1)) ×ˢ S,
            ENNReal.ofReal |p.2| ∂ω := by
      intro j hj
      have hjM : j < M := Finset.mem_range.mp hj
      have ht_j0 : 0 ≤ tau (unitTruncProcess · ω) T j := tau_nonneg _ T j
      have ht_j1 : tau (unitTruncProcess · ω) T j ≤ tau (unitTruncProcess · ω) T (j + 1) :=
        (hmono (Nat.lt_succ_self j)).le
      have ht_le_T : tau (unitTruncProcess · ω) T (j + 1) ≤ T :=
        (hmono.monotone (Nat.succ_le_of_lt hjM)).trans htauM
      have hhalf : 1 / 2 ≤ |fvPrmProcess 0 S (tau (unitTruncProcess · ω) T (j + 1)) ω -
          fvPrmProcess 0 S (tau (unitTruncProcess · ω) T j) ω| := by
        simpa only [unitTruncProcess_apply] using
          abs_sub_tau_ge_half_of_le_hor hcad ht_le_T
      have hsub_eq := fvPrmProcess_sub_eq_restrict_time 0 hS ht_j0 ht_j1 hω
      rw [zero_mul, zero_add] at hsub_eq
      have habs_le := abs_fvPrmProcess_zero_le_lintegral hS (ht_j0.trans ht_j1)
        (ω.restrict
          (Ioc (tau (unitTruncProcess · ω) T j) (tau (unitTruncProcess · ω) T (j + 1)) ×ˢ
            Set.univ))
      rw [← hsub_eq] at habs_le
      refine (ENNReal.ofReal_le_ofReal hhalf).trans (habs_le.trans ?_)
      rw [Measure.restrict_restrict (measurableSet_Ioc.prod hS)]
      refine lintegral_mono_set ?_
      rintro ⟨s, u⟩ ⟨⟨hs1, hs2⟩, hu⟩
      exact ⟨hu.1, hs2⟩
    let A (j : ℕ) : Set (ℝ × ℝ) :=
      Ioc (tau (unitTruncProcess · ω) T j) (tau (unitTruncProcess · ω) T (j + 1)) ×ˢ S
    have hdisj : Pairwise fun i j ↦ Disjoint (A i) (A j) := by
      intro i j hij
      wlog hlt : i < j generalizing i j
      · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
      exact Set.disjoint_prod.mpr (Or.inl (disjoint_left.mpr fun _ h1 h2 ↦
        not_lt_of_ge (h1.2.trans (hmono.monotone (Nat.succ_le_of_lt hlt))) h2.1))
    have hmeasA : ∀ j, MeasurableSet (A j) := fun _ ↦ measurableSet_Ioc.prod hS
    calc ENNReal.ofReal ((M : ℝ) * (1 / 2))
        = ∑ _j ∈ Finset.range M, ENNReal.ofReal (1 / 2) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            ENNReal.ofReal_mul (Nat.cast_nonneg M), ENNReal.ofReal_natCast]
      _ ≤ ∑ j ∈ Finset.range M, ∫⁻ p in A j, ENNReal.ofReal |p.2| ∂ω :=
          Finset.sum_le_sum hterm
      _ = ∫⁻ p in ⋃ j ∈ Finset.range M, A j, ENNReal.ofReal |p.2| ∂ω :=
          (lintegral_biUnion_finset (fun _ _ _ _ hij ↦ hdisj hij) (fun j _ ↦ hmeasA j) _).symm
      _ ≤ V ω := by
          refine lintegral_mono_set ?_
          rintro p hp
          obtain ⟨j, hj, hpA⟩ := mem_iUnion₂.mp hp
          have hjM : j < M := Finset.mem_range.mp hj
          have ht_j0 : 0 ≤ tau (unitTruncProcess · ω) T j := tau_nonneg _ T j
          have ht_le_T : tau (unitTruncProcess · ω) T (j + 1) ≤ T :=
            (hmono.monotone (Nat.succ_le_of_lt hjM)).trans htauM
          exact ⟨⟨ht_j0.trans_lt hpA.1.1, hpA.1.2.trans ht_le_T⟩, hpA.2⟩
  have hEV : ∫⁻ ω, V ω ∂P = ENNReal.ofReal (T * ((d₁ + d₂) / (1 - α))) := by
    let g : ℝ × ℝ → ℝ≥0∞ := (Ioc (0 : ℝ) T ×ˢ S).indicator (fun p ↦ ENNReal.ofReal |p.2|)
    have hg : Measurable g := (ENNReal.measurable_ofReal.comp
      (continuous_abs.measurable.comp measurable_snd)).indicator (measurableSet_Ioc.prod hS)
    calc ∫⁻ ω, V ω ∂P
        = ∫⁻ ω, ∫⁻ p, g p ∂ω ∂(fvStableLaw α d₁ d₂) := lintegral_congr fun ω ↦
            (lintegral_indicator (measurableSet_Ioc.prod hS) _).symm
      _ = ∫⁻ p, g p ∂fvStableIntensity α d₁ d₂ := by
            rw [fvStableLaw_def, fvPrmLaw_def, ← Measure.lintegral_join hg.aemeasurable,
              Measure.join_poissonLaw, fvStableIntensity_def]
      _ = ENNReal.ofReal T *
            ∫⁻ u in S, ENNReal.ofReal |u| ∂(twoSidedStableLevyMeasure α d₁ d₂) := by
            rw [lintegral_indicator (measurableSet_Ioc.prod hS), fvStableIntensity_def,
              fvPrmIntensity_def, ← Measure.prod_restrict,
              lintegral_prod (fun p : ℝ × ℝ ↦ ENNReal.ofReal |p.2|) (by fun_prop)]
            dsimp only
            rw [mul_comm, lintegral_const, Measure.restrict_apply_univ,
              Measure.restrict_apply measurableSet_Ioc, Ioc_inter_Ioi, max_self (0 : ℝ),
              Real.volume_Ioc, sub_zero]
      _ = ENNReal.ofReal (T * ((d₁ + d₂) / (1 - α))) := by
            rw [lintegral_abs_Icc_twoSidedStableLevyMeasure hα0 hα1 hd₁ hd₂ zero_le_one,
              Real.one_rpow, mul_one, ← ENNReal.ofReal_mul hT.le]
  let E_good : Set (Measure (ℝ × ℝ)) := {ω | fvPrmGood ω}
  let E_bad : Set (Measure (ℝ × ℝ)) := {ω | tau (unitTruncProcess · ω) T M ≤ T}
  have hP_good : P E_goodᶜ = 0 := ae_iff.mp (ae_fvPrmGood hfv)
  have hP_eq : P E_bad = P (E_bad ∩ E_good) := by
    refine le_antisymm ?_ (measure_mono inter_subset_left)
    calc P E_bad ≤ P ((E_bad ∩ E_good) ∪ E_goodᶜ) :=
          measure_mono fun ω hω ↦ by
            by_cases hg : fvPrmGood ω
            · exact Or.inl ⟨hω, hg⟩
            · exact Or.inr hg
      _ ≤ P (E_bad ∩ E_good) + P E_goodᶜ := measure_union_le _ _
      _ = P (E_bad ∩ E_good) := by rw [hP_good, add_zero]
  have hVm : Measurable V := by
    have h1 := Measure.measurable_lintegral
      ((ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp measurable_snd)).indicator
        ((measurableSet_Ioc : MeasurableSet (Ioc (0 : ℝ) T)).prod hS))
    convert h1 using 1
    ext ω
    exact (lintegral_indicator (measurableSet_Ioc.prod hS) _).symm
  have hM_real : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
  have hmarkov : ENNReal.ofReal ((M : ℝ) * (1 / 2)) * P (E_bad ∩ E_good) ≤
      ∫⁻ ω, V ω ∂P := by
    calc ENNReal.ofReal ((M : ℝ) * (1 / 2)) * P (E_bad ∩ E_good)
        ≤ ENNReal.ofReal ((M : ℝ) * (1 / 2)) *
            P {ω | ENNReal.ofReal ((M : ℝ) * (1 / 2)) ≤ V ω} := by
          gcongr
          rintro ω ⟨h1, h2⟩
          exact hV_ge ω h2 h1
      _ ≤ ∫⁻ ω, V ω ∂P := mul_meas_ge_le_lintegral hVm _
  rw [hEV, ← hP_eq] at hmarkov
  have hcoeff_pos : 0 < (M : ℝ) * (1 / 2) := by positivity
  have h_le_div : P E_bad ≤
      ENNReal.ofReal (T * ((d₁ + d₂) / (1 - α))) / ENNReal.ofReal ((M : ℝ) * (1 / 2)) :=
    (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hcoeff_pos).ne')
      (Or.inl ENNReal.ofReal_ne_top)).mpr (by simpa [mul_comm] using hmarkov)
  rw [← ENNReal.ofReal_div_of_pos hcoeff_pos] at h_le_div
  have hreal_le : P.real E_bad ≤ (T * ((d₁ + d₂) / (1 - α))) / ((M : ℝ) * (1 / 2)) := by
    rw [measureReal_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h_le_div).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  refine hreal_le.trans ?_
  rw [div_le_div_iff₀ hcoeff_pos (by norm_num)]
  have h1α : 0 < 1 - α := by linarith
  have hM' : 24 * (d₁ + d₂) * ε ^ (-α) ≤ (M : ℝ) * ((1 - α) * δ) := by
    have := (div_le_iff₀ (mul_pos h1α hδ)).mp (by
      simpa only [div_mul_eq_mul_div] using hM)
    linarith
  have hT_eq : T * ((d₁ + d₂) / (1 - α)) * 6 = 12 * (d₁ + d₂) * ε ^ (-α) / (1 - α) := by
    dsimp only [T]; ring
  rw [hT_eq, div_le_iff₀ h1α]
  nlinarith

/-- Etemadi + Markov bound for the supremum of `|X₁(s)|` on `[0, h]`. -/
private lemma prob_sup_unitTruncProcess_gt_quarter_le {α d₁ d₂ h : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) (hh : 0 ≤ h) :
    (fvStableLaw α d₁ d₂).real
        {ω : Measure (ℝ × ℝ) | 1 / 4 < sSup ((fun s ↦ |unitTruncProcess s ω|) '' Icc 0 h)} ≤
      36 * ((d₁ + d₂) / (1 - α)) * h := by
  let P := fvStableLaw α d₁ d₂
  let S : Set ℝ := {u : ℝ | |u| ≤ 1}
  have hS : MeasurableSet S := measurableSet_abs_le_one
  simp_rw [unitTruncProcess_apply]
  have hLevy := isLevyProcess_fvPrmProcess_fvStableLaw hα0 hα1 hd₁ hd₂ 0 hS
  have hetemadi := measureReal_sSup_Icc_gt_three_mul_le_of_isCadlag
    (X := fvPrmProcess 0 S) (P := P) hh hLevy.hasIndepIncrements
    (fun t _ ↦ (measurable_fvPrmProcess 0 S t).aemeasurable)
    (fun ω ↦ fvPrmProcess_zero 0 S ω)
    (fun ω ↦ isCadlag_fvPrmProcess 0 S ω) (α := 1 / 12) (by norm_num)
  have hquarter : 3 * (1 / 12 : ℝ) = 1 / 4 := by norm_num
  rw [hquarter] at hetemadi
  have hpt : ∀ t ∈ Icc (0 : ℝ) h,
      P.real {ω | 1 / 12 < |fvPrmProcess 0 S t ω|} ≤ 12 * ((d₁ + d₂) / (1 - α)) * h := by
    intro t ⟨ht0, hth⟩
    have hint := integrable_fvPrmProcess_small_fvStableLaw hα0 hα1 hd₁ hd₂ zero_le_one ht0
    have hmarkov :=
      mul_meas_ge_le_lintegral (μ := P) (measurable_fvPrmProcess 0 S t).eNorm (1 / 12 : ℝ≥0∞)
    have hL1 := integral_abs_fvPrmProcess_small_le_fvStableLaw hα0 hα1 hd₁ hd₂ zero_le_one ht0
    rw [Real.one_rpow, mul_one] at hL1
    have h1α : 0 < 1 - α := by linarith
    have hc_nn : 0 ≤ (d₁ + d₂) / (1 - α) := div_nonneg (add_nonneg hd₁ hd₂) h1α.le
    have hsub : {ω | (1 / 12 : ℝ) < |fvPrmProcess 0 S t ω|} ⊆
        {ω | (1 / 12 : ℝ≥0∞) ≤ ‖fvPrmProcess 0 S t ω‖ₑ} := by
      intro ω hω
      dsimp only [mem_ofPred_eq] at hω ⊢
      rw [Real.eNorm_eq_ofReal_abs, show (1 / 12 : ℝ≥0∞) = ENNReal.ofReal (1 / 12) by simp]
      exact ENNReal.ofReal_le_ofReal hω.le
    have hP_le : (1 / 12 : ℝ≥0∞) * P {ω | (1 / 12 : ℝ) < |fvPrmProcess 0 S t ω|} ≤
        ENNReal.ofReal (∫ ω, |fvPrmProcess 0 S t ω| ∂P) := by
      calc (1 / 12 : ℝ≥0∞) * P {ω | (1 / 12 : ℝ) < |fvPrmProcess 0 S t ω|}
          ≤ (1 / 12 : ℝ≥0∞) * P {ω | (1 / 12 : ℝ≥0∞) ≤ ‖fvPrmProcess 0 S t ω‖ₑ} :=
            mul_le_mul_right (measure_mono hsub) (1 / 12 : ℝ≥0∞)
        _ ≤ ∫⁻ ω, ‖fvPrmProcess 0 S t ω‖ₑ ∂P := hmarkov
        _ = ENNReal.ofReal (∫ ω, |fvPrmProcess 0 S t ω| ∂P) :=
            (ofReal_integral_norm_eq_lintegral_eNorm hint).symm
    have hP_real : P.real {ω | (1 / 12 : ℝ) < |fvPrmProcess 0 S t ω|} ≤
        12 * ∫ ω, |fvPrmProcess 0 S t ω| ∂P := by
      have h1 : P {ω | (1 / 12 : ℝ) < |fvPrmProcess 0 S t ω|} ≤
          ENNReal.ofReal (12 * ∫ ω, |fvPrmProcess 0 S t ω| ∂P) := by
        rw [ENNReal.ofReal_mul (by norm_num)]
        have hmul :
            (12 : ℝ≥0∞) * ((1 / 12 : ℝ≥0∞) * P {ω | (1 / 12 : ℝ) < |fvPrmProcess 0 S t ω|}) ≤
              12 * ENNReal.ofReal (∫ ω, |fvPrmProcess 0 S t ω| ∂P) :=
          mul_le_mul_right hP_le (12 : ℝ≥0∞)
        have h12 : (12 : ℝ≥0∞) * (1 / 12) = 1 := by
          rw [one_div]
          exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
        rw [← mul_assoc, h12, one_mul] at hmul
        simpa using hmul
      rw [measureReal_def]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h1).trans_eq
        (ENNReal.toReal_ofReal (by positivity))
    calc P.real {ω | 1 / 12 < |fvPrmProcess 0 S t ω|}
        ≤ 12 * ∫ ω, |fvPrmProcess 0 S t ω| ∂P := hP_real
      _ ≤ 12 * (t * ((d₁ + d₂) / (1 - α))) := mul_le_mul_of_nonneg_left hL1 (by norm_num)
      _ ≤ 12 * (h * ((d₁ + d₂) / (1 - α))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hth hc_nn) (by norm_num)
      _ = 12 * ((d₁ + d₂) / (1 - α)) * h := by ring
  have h1α : 0 < 1 - α := by linarith
  have hsup_le : (⨆ t ∈ Icc (0 : ℝ) h, P.real {ω | 1 / 12 < |fvPrmProcess 0 S t ω|}) ≤
      12 * ((d₁ + d₂) / (1 - α)) * h := by
    refine ciSup_le fun t ↦ ?_
    by_cases ht : t ∈ Icc (0 : ℝ) h
    · simpa [ht] using hpt t ht
    · have h0 : (0 : ℝ) ≤ 12 * ((d₁ + d₂) / (1 - α)) * h := by positivity
      simpa [ht] using h0
  calc P.real {ω | 1 / 4 < sSup ((fun s ↦ |fvPrmProcess 0 S s ω|) '' Icc 0 h)}
      ≤ 3 * ⨆ t ∈ Icc (0 : ℝ) h, P.real {ω | 1 / 12 < |fvPrmProcess 0 S t ω|} := hetemadi
    _ ≤ 3 * (12 * ((d₁ + d₂) / (1 - α)) * h) := mul_le_mul_of_nonneg_left hsup_le (by norm_num)
    _ = 36 * ((d₁ + d₂) / (1 - α)) * h := by ring

/-- Dyadic strong-Markov bound for a single step `τ_{j+1} ≤ T_hor` and `τ_{j+1} - τ_j ≤ h`
(Eq. (24), `mm_stable_J0C_260626.tex:892`). -/
lemma prob_tau_sub_le_bound {α d₁ d₂ h : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂)
    (hh0 : 0 < h) (hh1 : h < 1) (T_hor : ℝ) (j : ℕ) :
    (fvStableLaw α d₁ d₂).real
        {ω : Measure (ℝ × ℝ) |
          tau (unitTruncProcess · ω) T_hor (j + 1) ≤ T_hor ∧
          tau (unitTruncProcess · ω) T_hor (j + 1) - tau (unitTruncProcess · ω) T_hor j ≤ h} ≤
      36 * ((d₁ + d₂) / (1 - α)) * h := by
  let P := fvStableLaw α d₁ d₂
  let S : Set ℝ := {u : ℝ | |u| ≤ 1}
  have hS : MeasurableSet S := measurableSet_abs_le_one
  have hfv := isFiniteVariationLevyMeasure_twoSidedStableLevyMeasure hα0 hα1 hd₁ hd₂
  let E_good : Set (Measure (ℝ × ℝ)) := {ω | fvPrmGood ω}
  have hP_good : P E_goodᶜ = 0 := ae_iff.mp (ae_fvPrmGood hfv)
  have hlint_fin : ∀ {μ : Measure (ℝ × ℝ)}, fvPrmGood μ → ∀ T_end : ℝ,
      (∫⁻ p in Ioc (0 : ℝ) T_end ×ˢ S, ENNReal.ofReal |p.2| ∂μ) ≠ ∞ := by
    intro μ hμ T_end
    have hpos := hμ.pos_lintegral_lt_top (S := S) (t := T_end)
    have hneg := hμ.neg_lintegral_lt_top (S := S) (t := T_end)
    have hsub : Ioc (0 : ℝ) T_end ×ˢ S ⊆
        (Ioc (0 : ℝ) T_end ×ˢ (S ∩ Ioi 0)) ∪ (Ioc (0 : ℝ) T_end ×ˢ (S ∩ Iio 0)) ∪
          (Ioc (0 : ℝ) T_end ×ˢ {0}) := by
      rintro ⟨a, b⟩ ⟨ha, hb⟩
      rcases lt_trichotomy b 0 with hlt | rfl | hgt
      · exact Or.inl (Or.inr ⟨ha, hb, hlt⟩)
      · exact Or.inr ⟨ha, rfl⟩
      · exact Or.inl (Or.inl ⟨ha, hb, hgt⟩)
    have h0_zero :
        ∫⁻ p in Ioc (0 : ℝ) T_end ×ˢ ({0} : Set ℝ), ENNReal.ofReal |p.2| ∂μ = 0 := by
      rw [setLIntegral_congr_fun (measurableSet_Ioc.prod (measurableSet_singleton 0))
        (g := fun _ ↦ 0)
        (fun p hp ↦ by
          simp only [mem_prod, mem_singleton_iff] at hp
          simp [hp.2])]
      simp only [lintegral_zero]
    have hle_sum : ∫⁻ p in Ioc (0 : ℝ) T_end ×ˢ S, ENNReal.ofReal |p.2| ∂μ ≤
        (∫⁻ p in Ioc (0 : ℝ) T_end ×ˢ (S ∩ Ioi 0), ENNReal.ofReal p.2 ∂μ) +
        (∫⁻ p in Ioc (0 : ℝ) T_end ×ˢ (S ∩ Iio 0), ENNReal.ofReal (-p.2) ∂μ) := by
      calc ∫⁻ p in Ioc (0 : ℝ) T_end ×ˢ S, ENNReal.ofReal |p.2| ∂μ
          ≤ ∫⁻ p in (Ioc (0 : ℝ) T_end ×ˢ (S ∩ Ioi 0)) ∪ (Ioc (0 : ℝ) T_end ×ˢ (S ∩ Iio 0)) ∪
              (Ioc (0 : ℝ) T_end ×ˢ {0}), ENNReal.ofReal |p.2| ∂μ := lintegral_mono_set hsub
        _ ≤ (∫⁻ p in Ioc (0 : ℝ) T_end ×ˢ (S ∩ Ioi 0), ENNReal.ofReal |p.2| ∂μ) +
            (∫⁻ p in Ioc (0 : ℝ) T_end ×ˢ (S ∩ Iio 0), ENNReal.ofReal |p.2| ∂μ) +
            (∫⁻ p in Ioc (0 : ℝ) T_end ×ˢ {0}, ENNReal.ofReal |p.2| ∂μ) := by
            refine (lintegral_union_le _ _ _).trans ?_
            gcongr
            exact lintegral_union_le _ _ _
        _ = (∫⁻ p in Ioc (0 : ℝ) T_end ×ˢ (S ∩ Ioi 0), ENNReal.ofReal p.2 ∂μ) +
            (∫⁻ p in Ioc (0 : ℝ) T_end ×ˢ (S ∩ Iio 0), ENNReal.ofReal (-p.2) ∂μ) := by
            rw [h0_zero, add_zero,
              setLIntegral_congr_fun (measurableSet_Ioc.prod (hS.inter measurableSet_Ioi))
                (fun p hp ↦ by rw [abs_of_pos hp.2.2]),
              setLIntegral_congr_fun (measurableSet_Ioc.prod (hS.inter measurableSet_Iio))
                (fun p hp ↦ by rw [abs_of_neg hp.2.2])]
    exact (hle_sum.trans_lt (ENNReal.add_lt_top.mpr ⟨hpos, hneg⟩)).ne
  let B_root : Set (Measure (ℝ × ℝ)) :=
    {ω | 1 / 4 < sSup ((fun s ↦ |unitTruncProcess s ω|) '' Icc 0 h)}
  have hp₀_bd : P.real B_root ≤ 36 * ((d₁ + d₂) / (1 - α)) * h :=
    prob_sup_unitTruncProcess_gt_quarter_le hα0 hα1 hd₁ hd₂ hh0.le
  let gridPt (n k : ℕ) : ℝ := (k : ℝ) * (1 / 2 : ℝ) ^ n
  let supInc (t : ℝ) (ω : Measure (ℝ × ℝ)) : ℝ :=
    sSup ((fun s ↦ |unitTruncProcess (t + s) ω - unitTruncProcess t ω|) '' Icc 0 h)
  let En (n : ℕ) : Set (Measure (ℝ × ℝ)) :=
    {ω | fvPrmGood ω ∧ tau (unitTruncProcess · ω) T_hor j < T_hor ∧
      let k := ⌊(2 : ℝ) ^ n * tau (unitTruncProcess · ω) T_hor j⌋₊ + 1
      1 / 4 < supInc (gridPt n k) ω}
  have hEn_le : ∀ n : ℕ, P (En n) ≤ P B_root := by
    intro n
    let Ank (k : ℕ) : Set (Measure (ℝ × ℝ)) :=
      {ω | fvPrmGood ω ∧ gridPt n k ≤ T_hor + 1 ∧
        ⌊(2 : ℝ) ^ n * tau (unitTruncProcess · ω) T_hor j⌋₊ + 1 = k}
    let Bnk (k : ℕ) : Set (Measure (ℝ × ℝ)) :=
      {ω | fvPrmGood ω ∧ 1 / 4 < supInc (gridPt n k) ω}
    let pastMap (k : ℕ) (ω : Measure (ℝ × ℝ)) : Measure (ℝ × ℝ) :=
      ω.restrict (Ioc (0 : ℝ) (gridPt n k) ×ˢ Set.univ)
    let A_det (k : ℕ) : Set (Measure (ℝ × ℝ)) :=
      if gridPt n k ≤ T_hor + 1 then
        {μ | validLt T_hor (gridPt n k) μ j ∧
          ⌊(2 : ℝ) ^ n * min (tau (unitTruncProcess · μ) T_hor j) (gridPt n k)⌋₊ + 1 = k}
      else ∅
    have hA_det_m : ∀ k, MeasurableSet (A_det k) := by
      intro k
      dsimp only [A_det]
      by_cases hk_hor : gridPt n k ≤ T_hor + 1
      · simp only [hk_hor, ↓reduceIte]
        have htk0 : 0 ≤ gridPt n k := by dsimp only [gridPt]; positivity
        have hm : Measurable (fun μ ↦ (2 : ℝ) ^ n * min (tau (unitTruncProcess · μ) T_hor j)
            (gridPt n k)) := measurable_const.mul (measurable_min_tau T_hor htk0 j)
        have hfl_eq :
            {μ | ⌊(2 : ℝ) ^ n * min (tau (unitTruncProcess · μ) T_hor j) (gridPt n k)⌋₊ + 1 = k} =
            if k = 0 then ∅
            else {μ | ((k - 1 : ℕ) : ℝ) ≤
                (2 : ℝ) ^ n * min (tau (unitTruncProcess · μ) T_hor j) (gridPt n k)} ∩
              {μ | (2 : ℝ) ^ n * min (tau (unitTruncProcess · μ) T_hor j) (gridPt n k) <
                ((k - 1 : ℕ) : ℝ) + 1} := by
          ext μ
          have hnn :
              0 ≤ (2 : ℝ) ^ n * min (tau (unitTruncProcess · μ) T_hor j) (gridPt n k) := by
            have : 0 ≤ min (tau (unitTruncProcess · μ) T_hor j) (gridPt n k) :=
              le_min (tau_nonneg _ T_hor j) htk0
            positivity
          split_ifs with hk0
          · subst hk0; simp
          · simp only [mem_ofPred_eq, mem_inter_iff]
            rw [show ⌊(2 : ℝ) ^ n * min (tau (unitTruncProcess · μ) T_hor j) (gridPt n k)⌋₊ + 1 =
              k ↔ ⌊(2 : ℝ) ^ n * min (tau (unitTruncProcess · μ) T_hor j) (gridPt n k)⌋₊ =
                k - 1 by omega]
            exact Nat.floor_eq_iff hnn
        have hfl_m : MeasurableSet
            {μ | ⌊(2 : ℝ) ^ n * min (tau (unitTruncProcess · μ) T_hor j) (gridPt n k)⌋₊ + 1 =
              k} := by
          rw [hfl_eq]
          split_ifs
          · exact MeasurableSet.empty
          · exact (measurableSet_le measurable_const hm).inter
              (measurableSet_lt hm measurable_const)
        exact (measurableSet_validLt T_hor htk0 j).inter hfl_m
      · simp only [hk_hor, ↓reduceIte]
        exact MeasurableSet.empty
    have hAnk_sub : ∀ k, Ank k ⊆ pastMap k ⁻¹' A_det k := by
      intro k ω ⟨hω, htk_hor, hk_eq⟩
      let tk := gridPt n k
      have htk0 : 0 ≤ tk := by dsimp only [tk, gridPt]; positivity
      have htau_lt : tau (unitTruncProcess · ω) T_hor j < tk := by
        by_cases hk0 : k = 0
        · omega
        · have hfl' : (2 : ℝ) ^ n * tau (unitTruncProcess · ω) T_hor j < (k : ℝ) := by
            have : (⌊(2 : ℝ) ^ n * tau (unitTruncProcess · ω) T_hor j⌋₊ + 1 : ℕ) = k := hk_eq
            have hlt1 : (2 : ℝ) ^ n * tau (unitTruncProcess · ω) T_hor j <
                ((⌊(2 : ℝ) ^ n * tau (unitTruncProcess · ω) T_hor j⌋₊ + 1 : ℕ) : ℝ) := by
              push_cast; exact Nat.lt_floor_add_one _
            exact_mod_cast (this ▸ hlt1)
          have hmul := mul_lt_mul_of_pos_right hfl' (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ n)
          have hpow : (2 : ℝ) ^ n * tau (unitTruncProcess · ω) T_hor j * (1 / 2 : ℝ) ^ n =
              tau (unitTruncProcess · ω) T_hor j := by
            rw [mul_comm ((2 : ℝ) ^ n) _, mul_assoc, ← mul_pow]; norm_num
          dsimp only [tk, gridPt]
          linarith
      dsimp only [A_det]
      rw [mem_preimage]
      split_ifs
      refine ⟨(validLt_iff_tau_lt T_hor htk0 htk_hor hω j).mpr htau_lt, ?_⟩
      change ⌊(2 : ℝ) ^ n *
          min (tau (unitTruncProcess · (ω.restrict (Ioc (0 : ℝ) tk ×ˢ Set.univ))) T_hor j)
            tk⌋₊ + 1 = k
      rw [← tau_eq_restrict_Ioc_of_lt T_hor htk0 j hω htau_lt, min_eq_left htau_lt.le, hk_eq]
    have hpre_sub : ∀ k, (pastMap k ⁻¹' A_det k) ∩ E_good ⊆ Ank k := by
      intro k ω ⟨hpre, hω⟩
      let tk := gridPt n k
      have htk0 : 0 ≤ tk := by dsimp only [tk, gridPt]; positivity
      rw [mem_preimage] at hpre
      dsimp only [A_det] at hpre
      split_ifs at hpre with htk_hor
      · have htau_lt : tau (unitTruncProcess · ω) T_hor j < tk :=
          (validLt_iff_tau_lt T_hor htk0 htk_hor hω j).mp hpre.1
        have hpre' : ⌊(2 : ℝ) ^ n *
            min (tau (unitTruncProcess · (ω.restrict (Ioc (0 : ℝ) tk ×ˢ Set.univ))) T_hor j)
              tk⌋₊ + 1 = k := hpre.2
        rw [← tau_eq_restrict_Ioc_of_lt T_hor htk0 j hω htau_lt, min_eq_left htau_lt.le] at hpre'
        exact ⟨hω, htk_hor, hpre'⟩
      · exact False.elim hpre
    have hP_pre_eq : ∀ k, P (pastMap k ⁻¹' A_det k) = P (Ank k) := by
      intro k
      refine le_antisymm ?_ (measure_mono (hAnk_sub k))
      calc P (pastMap k ⁻¹' A_det k)
          ≤ P (((pastMap k ⁻¹' A_det k) ∩ E_good) ∪ E_goodᶜ) :=
            measure_mono fun ω hω ↦ by
              by_cases hg : fvPrmGood ω
              · exact Or.inl ⟨hω, hg⟩
              · exact Or.inr hg
        _ ≤ P ((pastMap k ⁻¹' A_det k) ∩ E_good) + P E_goodᶜ := measure_union_le _ _
        _ ≤ P (Ank k) + 0 := add_le_add (measure_mono (hpre_sub k)) (le_of_eq hP_good)
        _ = P (Ank k) := add_zero _
    have hdisj_A : Pairwise (fun k₁ k₂ ↦ Disjoint (Ank k₁) (Ank k₂)) := fun k₁ k₂ hne ↦
      disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.2.2.symm.trans h2.2.2)
    have hterm_le : ∀ k : ℕ, P (Ank k ∩ Bnk k) ≤ P (Ank k) * P B_root := by
      intro k
      let tk := gridPt n k
      have htk0 : 0 ≤ tk := by dsimp only [tk, gridPt]; positivity
      let shift (p : ℝ × ℝ) : ℝ × ℝ := (p.1 - tk, p.2)
      let futureMap (ω : Measure (ℝ × ℝ)) : Measure (ℝ × ℝ) :=
        (ω.restrict (Ioi tk ×ˢ Set.univ)).map shift
      have hdisj_sets : Disjoint (Ioc (0 : ℝ) tk ×ˢ (Set.univ : Set ℝ)) (Ioi tk ×ˢ Set.univ) :=
        Set.disjoint_prod.mpr (Or.inl (disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2))
      have hindep_res : IndepFun (pastMap k) futureMap P := by
        have hres := TauCeti.Probability.IsPoissonRandomMeasure.indepFun_restrict
          (isPoissonRandomMeasure_fvStableLaw α d₁ d₂)
          (measurableSet_Ioc.prod MeasurableSet.univ)
          (measurableSet_Ioi.prod MeasurableSet.univ) hdisj_sets
        have hshift_m : Measurable (Measure.map shift) :=
          Measure.measurable_map shift ((measurable_fst.sub_const tk).prodMk measurable_snd)
        exact hres.comp measurable_id hshift_m
      have hB_bdd : ∀ μ : Measure (ℝ × ℝ),
          BddAbove ((fun s ↦ |unitTruncProcess s μ|) '' Icc 0 h) := by
        intro μ
        by_cases hμ : fvPrmGood μ
        · refine ⟨(∫⁻ p in Ioc (0 : ℝ) h ×ˢ S, ENNReal.ofReal |p.2| ∂μ).toReal, ?_⟩
          rintro _ ⟨s, ⟨hs0, hsh⟩, rfl⟩
          have h1 := abs_fvPrmProcess_zero_le_lintegral hS hs0 μ
          rw [← unitTruncProcess_apply] at h1
          have h2 : ∫⁻ p in Ioc (0 : ℝ) s ×ˢ S, ENNReal.ofReal |p.2| ∂μ ≤
              ∫⁻ p in Ioc (0 : ℝ) h ×ˢ S, ENNReal.ofReal |p.2| ∂μ :=
            lintegral_mono_set (Set.prod_mono (Ioc_subset_Ioc_right hsh) Subset.rfl)
          exact (ENNReal.ofReal_le_iff_le_toReal (hlint_fin hμ h)).mp (h1.trans h2)
        · refine ⟨0, ?_⟩
          rintro _ ⟨s, _, rfl⟩
          simp [unitTruncProcess_apply, fvPrmProcess_of_not_good _ _ _ hμ]
      have hB_m : MeasurableSet B_root := by
        let D_rat : Set ℝ := (Rat.cast '' {q : ℚ | 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ h}) ∪ {0, h}
        have hD_sub : D_rat ⊆ Icc 0 h := by
          rintro x (⟨q, hq, rfl⟩ | rfl | rfl)
          · exact hq
          · exact left_mem_Icc.mpr hh0.le
          · exact right_mem_Icc.mpr hh0.le
        have hD_count : D_rat.Countable :=
          ((Set.to_countable _).image _).union ((Set.countable_singleton h).insert 0)
        have hsup_eq : ∀ μ : Measure (ℝ × ℝ),
            sSup ((fun s ↦ |unitTruncProcess s μ|) '' Icc 0 h) =
              sSup ((fun s ↦ |unitTruncProcess s μ|) '' D_rat) := by
          intro μ
          have hbdd_D : BddAbove ((fun s ↦ |unitTruncProcess s μ|) '' D_rat) :=
            (hB_bdd μ).mono (Set.image_mono hD_sub)
          refine le_antisymm ?_ ?_
          · refine csSup_le (Set.Nonempty.image _ ⟨0, left_mem_Icc.mpr hh0.le⟩) ?_
            rintro _ ⟨s, ⟨hs0, hsh⟩, rfl⟩
            rcases eq_or_lt_of_le hsh with hs_eq | hslt
            · exact le_csSup hbdd_D ⟨h, Or.inr (Or.inr rfl), by rw [hs_eq]⟩
            · have hcont : ContinuousWithinAt (fun t ↦ |unitTruncProcess t μ|) (Ici s) s := by
                simpa using continuousWithinAt_abs_unitTruncProcess_sub μ 0 hs0
              refine le_of_forall_pos_le_add fun ε hε ↦ ?_
              rcases Metric.continuousWithinAt_iff.mp hcont ε hε with ⟨δ, hδ, hclose⟩
              obtain ⟨q, hsq, hqmin⟩ := exists_rat_btwn (lt_min hslt (show s < s + δ by linarith))
              have hq_mem : (q : ℝ) ∈ D_rat :=
                Or.inl ⟨q, ⟨hs0.trans hsq.le, (lt_min_iff.mp hqmin).1.le⟩, rfl⟩
              have hcl := hclose hsq.le (by
                rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hsq.le)]
                linarith [(lt_min_iff.mp hqmin).2])
              rw [Real.dist_eq, abs_lt] at hcl
              have hle_sup := le_csSup hbdd_D ⟨(q : ℝ), hq_mem, rfl⟩
              dsimp only
              linarith
          · refine csSup_le (Set.Nonempty.image _ ⟨0, Or.inr (Or.inl rfl)⟩) ?_
            rintro _ ⟨s, hsD, rfl⟩
            exact le_csSup (hB_bdd μ) ⟨s, (hD_sub hsD : s ∈ Icc 0 h), rfl⟩
        have hB_eq : B_root = ⋃ d ∈ D_rat, {μ | 1 / 4 < |unitTruncProcess d μ|} := by
          ext μ
          simp only [B_root, mem_ofPred_eq, hsup_eq μ, mem_iUnion, exists_prop]
          have hbdd_D : BddAbove ((fun s ↦ |unitTruncProcess s μ|) '' D_rat) :=
            (hB_bdd μ).mono (Set.image_mono hD_sub)
          have hne_D : ((fun s ↦ |unitTruncProcess s μ|) '' D_rat).Nonempty :=
            ⟨|unitTruncProcess 0 μ|, 0, Or.inr (Or.inl rfl), rfl⟩
          rw [lt_csSup_iff hbdd_D hne_D]
          exact ⟨fun ⟨_, ⟨d, hd, rfl⟩, hlt⟩ ↦ ⟨d, hd, hlt⟩,
            fun ⟨d, hd, hlt⟩ ↦ ⟨|unitTruncProcess d μ|, ⟨d, hd, rfl⟩, hlt⟩⟩
        rw [hB_eq]
        refine MeasurableSet.biUnion hD_count fun d _ ↦
          measurableSet_lt measurable_const (continuous_abs.measurable.comp ?_)
        have hm_d : Measurable (unitTruncProcess d) := by
          rw [show unitTruncProcess d = fvPrmProcess 0 S d from funext (unitTruncProcess_apply d)]
          exact measurable_fvPrmProcess 0 S d
        exact hm_d
      have hBnk_sub : Bnk k ⊆ futureMap ⁻¹' B_root := by
        intro ω ⟨hω, hsup⟩
        dsimp only [B_root, futureMap, mem_preimage, mem_ofPred_eq]
        have hshift_eq : ∀ s ≥ 0,
            unitTruncProcess s ((ω.restrict (Ioi tk ×ˢ Set.univ)).map shift) =
              unitTruncProcess (tk + s) ω - unitTruncProcess tk ω := by
          intro s hs0
          have hsub := fvPrmProcess_sub_eq_restrict_time 0 hS htk0 (le_add_of_nonneg_right hs0) hω
          rw [zero_mul, zero_add] at hsub
          have hω_res1 : fvPrmGood (ω.restrict (Ioc tk (tk + s) ×ˢ Set.univ)) :=
            hω.restrict (Ioc tk (tk + s) ×ˢ Set.univ)
          have hshift_m : Measurable shift := (measurable_fst.sub_const tk).prodMk measurable_snd
          have hB_ioi : MeasurableSet (Ioi tk ×ˢ (Set.univ : Set ℝ)) :=
            measurableSet_Ioi.prod MeasurableSet.univ
          have hω_res2 : fvPrmGood ((ω.restrict (Ioi tk ×ˢ Set.univ)).map shift) := by
            have hbound : ∀ {U : Set ℝ} {g : ℝ → ℝ≥0∞}, MeasurableSet U → Measurable g →
                ∀ m : ℕ, (∫⁻ p in Ioc (0 : ℝ) ((⌊tk⌋₊ + m + 1 : ℕ) : ℝ) ×ˢ U, g p.2 ∂ω) < ∞ →
                (∫⁻ p in Ioc (0 : ℝ) (m : ℝ) ×ˢ U, g p.2
                  ∂((ω.restrict (Ioi tk ×ˢ Set.univ)).map shift)) < ∞ := by
              intro U g hU hg m hfin
              have hA : MeasurableSet (Ioc (0 : ℝ) (m : ℝ) ×ˢ U) := measurableSet_Ioc.prod hU
              have hA_big :
                  MeasurableSet (Ioc (0 : ℝ) ((⌊tk⌋₊ + m + 1 : ℕ) : ℝ) ×ˢ U) :=
                measurableSet_Ioc.prod hU
              have hm_ind :
                  Measurable ((Ioc (0 : ℝ) (m : ℝ) ×ˢ U).indicator (fun p : ℝ × ℝ ↦ g p.2)) :=
                (hg.comp measurable_snd).indicator hA
              rw [← lintegral_indicator hA, lintegral_map hm_ind hshift_m,
                ← lintegral_indicator hB_ioi]
              rw [← lintegral_indicator hA_big] at hfin
              refine (lintegral_mono fun ⟨a, b⟩ ↦ ?_).trans_lt hfin
              dsimp only [shift]
              by_cases hmem :
                  (a, b) ∈ Ioi tk ×ˢ (Set.univ : Set ℝ) ∧ (a - tk, b) ∈ Ioc (0 : ℝ) (m : ℝ) ×ˢ U
              · have hfl : tk < (⌊tk⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one tk
                have ha_big : (a, b) ∈ Ioc (0 : ℝ) ((⌊tk⌋₊ + m + 1 : ℕ) : ℝ) ×ˢ U := by
                  refine ⟨⟨htk0.trans_lt hmem.1.1, ?_⟩, hmem.2.2⟩
                  push_cast
                  linarith [hmem.2.1.2]
                rw [Set.indicator_of_mem hmem.1, Set.indicator_of_mem hmem.2,
                  Set.indicator_of_mem ha_big]
              · have hlhs : (Ioi tk ×ˢ (Set.univ : Set ℝ)).indicator
                    (fun p ↦ (Ioc (0 : ℝ) (m : ℝ) ×ˢ U).indicator (fun q ↦ g q.2) (shift p))
                    (a, b) = 0 := by
                  by_cases h1 : (a, b) ∈ Ioi tk ×ˢ (Set.univ : Set ℝ)
                  · have h2 : (a - tk, b) ∉ Ioc (0 : ℝ) (m : ℝ) ×ˢ U := fun h ↦ hmem ⟨h1, h⟩
                    rw [Set.indicator_of_mem h1, Set.indicator_of_notMem h2]
                  · rw [Set.indicator_of_notMem h1]
                rw [hlhs]
                exact bot_le
            exact ⟨fun m ↦ hbound measurableSet_Ioi ENNReal.measurable_ofReal
                m (hω.1 (⌊tk⌋₊ + m + 1)),
              fun m ↦ hbound measurableSet_Iio (ENNReal.measurable_ofReal.comp measurable_neg)
                m (hω.2 (⌊tk⌋₊ + m + 1))⟩
          simp only [unitTruncProcess_apply]
          rw [hsub, fvPrmProcess_pos (a := 0) hS (add_nonneg htk0 hs0) hω_res1,
            fvPrmProcess_pos (a := 0) hS hs0 hω_res2]
          simp only [zero_mul, zero_add]
          have hint_gen : ∀ {U : Set ℝ} {g : ℝ → ℝ≥0∞}, MeasurableSet U → Measurable g →
              ∫⁻ p in Ioc (0 : ℝ) s ×ˢ (S ∩ U), g p.2
                ∂((ω.restrict (Ioi tk ×ˢ Set.univ)).map shift) =
              ∫⁻ p in Ioc (0 : ℝ) (tk + s) ×ˢ (S ∩ U), g p.2
                ∂(ω.restrict (Ioc tk (tk + s) ×ˢ Set.univ)) := by
            intro U g hU hg
            have hA : MeasurableSet (Ioc (0 : ℝ) s ×ˢ (S ∩ U)) :=
              measurableSet_Ioc.prod (hS.inter hU)
            have hA' : MeasurableSet (Ioc (0 : ℝ) (tk + s) ×ˢ (S ∩ U)) :=
              measurableSet_Ioc.prod (hS.inter hU)
            have hB' : MeasurableSet (Ioc tk (tk + s) ×ˢ (Set.univ : Set ℝ)) :=
              measurableSet_Ioc.prod MeasurableSet.univ
            have hm_ind :
                Measurable ((Ioc (0 : ℝ) s ×ˢ (S ∩ U)).indicator (fun p : ℝ × ℝ ↦ g p.2)) :=
              (hg.comp measurable_snd).indicator hA
            rw [← lintegral_indicator hA, lintegral_map hm_ind hshift_m,
              ← lintegral_indicator hB_ioi, ← lintegral_indicator hA', ← lintegral_indicator hB']
            refine lintegral_congr fun ⟨a, b⟩ ↦ ?_
            dsimp only [shift]
            by_cases h1 : (a, b) ∈ Ioi tk ×ˢ (Set.univ : Set ℝ)
            · have ha_gt : tk < a := h1.1
              have ha0 : 0 < a := htk0.trans_lt ha_gt
              have hiff : (a - tk, b) ∈ Ioc (0 : ℝ) s ×ˢ (S ∩ U) ↔
                  (a, b) ∈ Ioc tk (tk + s) ×ˢ (Set.univ : Set ℝ) ∧
                  (a, b) ∈ Ioc (0 : ℝ) (tk + s) ×ˢ (S ∩ U) := by
                simp only [mem_prod, mem_Ioc, mem_univ, and_true]
                exact ⟨fun ⟨⟨_, hle⟩, hb⟩ ↦ ⟨⟨ha_gt, by linarith⟩, ⟨⟨ha0, by linarith⟩, hb⟩⟩,
                  fun ⟨⟨_, hle⟩, ⟨_, hb⟩⟩ ↦ ⟨⟨by linarith, by linarith⟩, hb⟩⟩
              by_cases h2 : (a - tk, b) ∈ Ioc (0 : ℝ) s ×ˢ (S ∩ U)
              · obtain ⟨hB_mem, hA'_mem⟩ := hiff.mp h2
                rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2,
                  Set.indicator_of_mem hB_mem, Set.indicator_of_mem hA'_mem]
              · have hnot : ¬ ((a, b) ∈ Ioc tk (tk + s) ×ˢ (Set.univ : Set ℝ) ∧
                    (a, b) ∈ Ioc (0 : ℝ) (tk + s) ×ˢ (S ∩ U)) := fun h ↦ h2 (hiff.mpr h)
                rw [Set.indicator_of_mem h1, Set.indicator_of_notMem h2]
                by_cases hB_mem : (a, b) ∈ Ioc tk (tk + s) ×ˢ (Set.univ : Set ℝ)
                · have hA'_not : (a, b) ∉ Ioc (0 : ℝ) (tk + s) ×ˢ (S ∩ U) :=
                    fun h ↦ hnot ⟨hB_mem, h⟩
                  rw [Set.indicator_of_mem hB_mem, Set.indicator_of_notMem hA'_not]
                · rw [Set.indicator_of_notMem hB_mem]
            · have hnotB : (a, b) ∉ Ioc tk (tk + s) ×ˢ (Set.univ : Set ℝ) :=
                fun h ↦ h1 ⟨h.1.1, trivial⟩
              rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem hnotB]
          rw [hint_gen (g := fun u ↦ ENNReal.ofReal u) measurableSet_Ioi ENNReal.measurable_ofReal,
            hint_gen (g := fun u ↦ ENNReal.ofReal (-u)) measurableSet_Iio
              (ENNReal.measurable_ofReal.comp measurable_neg)]
        have himg : ((fun s ↦ |unitTruncProcess s ((ω.restrict (Ioi tk ×ˢ Set.univ)).map shift)|) ''
            Icc 0 h) =
            ((fun s ↦ |unitTruncProcess (tk + s) ω - unitTruncProcess tk ω|) '' Icc 0 h) := by
          ext y
          simp only [mem_image, mem_Icc]
          exact ⟨fun ⟨s, hs, hy⟩ ↦ ⟨s, hs, hshift_eq s hs.1 ▸ hy⟩,
            fun ⟨s, hs, hy⟩ ↦ ⟨s, hs, (hshift_eq s hs.1).symm ▸ hy⟩⟩
        change 1 / 4 <
          sSup ((fun s ↦ |unitTruncProcess s ((ω.restrict (Ioi tk ×ˢ Set.univ)).map shift)|) ''
            Icc 0 h)
        rw [himg]
        exact hsup
      have hmap_fut : P.map futureMap = P := by
        let ν := twoSidedStableLevyMeasure α d₁ d₂
        have hshift_m : Measurable shift := (measurable_fst.sub_const tk).prodMk measurable_snd
        have hmp : MeasurePreserving shift
            ((fvStableIntensity α d₁ d₂).restrict (Ioi tk ×ˢ Set.univ))
            (fvStableIntensity α d₁ d₂) := by
          refine ⟨hshift_m, ?_⟩
          rw [fvStableIntensity_def, fvPrmIntensity_def, ← Measure.prod_restrict,
            Measure.restrict_univ, Measure.restrict_restrict measurableSet_Ioi,
            inter_eq_self_of_subset_left (Ioi_subset_Ioi htk0)]
          have hprod :
              ((volume.restrict (Ioi tk)).prod ν).map (Prod.map (fun x ↦ x - tk) id) =
              ((volume.restrict (Ioi tk)).map (fun x ↦ x - tk)).prod (ν.map id) :=
            (Measure.map_prod_map (volume.restrict (Ioi tk)) ν (measurable_sub_const tk)
              measurable_id).symm
          have hvol :
              (volume.restrict (Ioi tk)).map (fun x ↦ x - tk) = volume.restrict (Ioi 0) := by
            ext U hU
            rw [Measure.map_apply (measurable_sub_const tk) hU,
              Measure.restrict_apply ((measurable_sub_const tk) hU), Measure.restrict_apply hU,
              show ((fun x ↦ x - tk) ⁻¹' U) ∩ Ioi tk = (fun x ↦ x - tk) ⁻¹' (U ∩ Ioi 0) by
                ext x; simp]
            simpa only [sub_eq_add_neg] using
              (measurePreserving_add_right (volume : Measure ℝ) (-tk)).measure_preimage
                (hU.inter measurableSet_Ioi).nullMeasurableSet
          rw [show shift = Prod.map (fun x ↦ x - tk) id from rfl, hprod, hvol, Measure.map_id]
        have hPRM_fut : TauCeti.Probability.IsPoissonRandomMeasure P futureMap
            (fvStableIntensity α d₁ d₂) := by
          have h1 := ((isPoissonRandomMeasure_fvStableLaw α d₁ d₂).restrict
            (s := Ioi tk ×ˢ Set.univ) (measurableSet_Ioi.prod MeasurableSet.univ)).map hshift_m
          simpa only [futureMap, shift, id_eq, hmp.map_eq] using h1
        exact (hPRM_fut.identDistrib (isPoissonRandomMeasure_fvStableLaw α d₁ d₂)).map_eq.trans
          Measure.map_id
      have hindep_sets := hindep_res.measure_inter_preimage_eq_mul (A_det k) B_root
        (hA_det_m k) hB_m
      have hfut_m : Measurable futureMap := by
        have hshift_m : Measurable shift := (measurable_fst.sub_const tk).prodMk measurable_snd
        exact (Measure.measurable_map shift hshift_m).comp
          (Measure.measurable_measure.mpr fun U hU ↦ by
            simpa only [Measure.restrict_apply hU] using
              Measure.measurable_coe (hU.inter (measurableSet_Ioi.prod MeasurableSet.univ)))
      rw [← Measure.map_apply hfut_m hB_m, hmap_fut, hP_pre_eq k] at hindep_sets
      exact (measure_mono (Set.inter_subset_inter (hAnk_sub k) hBnk_sub)).trans_eq hindep_sets
    have hEn_sub : En n ⊆ ⋃ k : ℕ, (Ank k ∩ Bnk k) := by
      intro ω ⟨hω, htau_lt, hsup⟩
      let k := ⌊(2 : ℝ) ^ n * tau (unitTruncProcess · ω) T_hor j⌋₊ + 1
      have htk_hor : gridPt n k ≤ T_hor + 1 := by
        have hfl : ((⌊(2 : ℝ) ^ n * tau (unitTruncProcess · ω) T_hor j⌋₊ : ℕ) : ℝ) ≤
            (2 : ℝ) ^ n * tau (unitTruncProcess · ω) T_hor j :=
          Nat.floor_le (mul_nonneg (by positivity) (tau_nonneg _ T_hor j))
        have hpow_le : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        have hmul := mul_le_mul_of_nonneg_right (add_le_add_right hfl 1)
          (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n)
        have hpow : ((2 : ℝ) ^ n * tau (unitTruncProcess · ω) T_hor j + 1) * (1 / 2 : ℝ) ^ n =
            tau (unitTruncProcess · ω) T_hor j + (1 / 2 : ℝ) ^ n := by
          rw [add_mul, one_mul, mul_comm ((2 : ℝ) ^ n) _, mul_assoc, ← mul_pow]; norm_num
        dsimp only [gridPt, k]
        push_cast
        linarith
      exact mem_iUnion.mpr ⟨k, ⟨hω, htk_hor, rfl⟩, ⟨hω, hsup⟩⟩
    have hsum_Ank : ∑' k : ℕ, P (Ank k) ≤ 1 := by
      have h1 : ∑' k : ℕ, P (Ank k) = ∑' k : ℕ, P (pastMap k ⁻¹' A_det k) :=
        tsum_congr fun k ↦ (hP_pre_eq k).symm
      rw [h1]
      have hmeas_Ank : ∀ k, NullMeasurableSet (Ank k) P := by
        intro k
        refine ⟨pastMap k ⁻¹' A_det k, ?_, ?_⟩
        · have hpast_m : Measurable (pastMap k) :=
            Measure.measurable_measure.mpr fun U hU ↦ by
              dsimp only [pastMap]
              simpa only [Measure.restrict_apply hU] using
                Measure.measurable_coe (hU.inter (measurableSet_Ioc.prod MeasurableSet.univ))
          exact hpast_m (hA_det_m k)
        · rw [ae_eq_set]
          refine ⟨measure_mono_null (Set.sdiff_eq_empty.mpr (hAnk_sub k)).subset (by simp), ?_⟩
          refine measure_mono_null (fun ω ⟨hpre, hnot⟩ ↦ ?_) hP_good
          exact fun hg ↦ hnot (hpre_sub k ⟨hpre, hg⟩)
      have htsum_eq : ∑' k : ℕ, P (Ank k) = P (⋃ k : ℕ, Ank k) :=
        (measure_iUnion₀ (fun k₁ k₂ hne ↦ (hdisj_A hne).aedisjoint) hmeas_Ank).symm
      rw [← h1, htsum_eq]
      exact (measure_mono (subset_univ _)).trans_eq measure_univ
    calc P (En n)
        ≤ P (⋃ k : ℕ, (Ank k ∩ Bnk k)) := measure_mono hEn_sub
      _ ≤ ∑' k : ℕ, P (Ank k ∩ Bnk k) := measure_iUnion_le _
      _ ≤ ∑' k : ℕ, P (Ank k) * P B_root := tsum_le_tsum hterm_le
      _ = (∑' k : ℕ, P (Ank k)) * P B_root := ENNReal.tsum_mul_right
      _ ≤ 1 * P B_root := mul_le_mul_of_nonneg_right hsum_Ank zero_le
      _ = P B_root := one_mul _
  let E_step : Set (Measure (ℝ × ℝ)) :=
    {ω | tau (unitTruncProcess · ω) T_hor (j + 1) ≤ T_hor ∧
      tau (unitTruncProcess · ω) T_hor (j + 1) - tau (unitTruncProcess · ω) T_hor j ≤ h}
  have hsub_lim : E_step ∩ E_good ⊆ ⋃ N : ℕ, ⋂ n ≥ N, En n := by
    intro ω ⟨⟨htau1_hor, hstep⟩, hω⟩
    have hcad := isCadlag_unitTruncProcess ω
    have htau0_lt_hor : tau (unitTruncProcess · ω) T_hor j < T_hor :=
      (tau_lt_succ hcad T_hor j).trans_le htau1_hor
    have hstep_lt1 : tau (unitTruncProcess · ω) T_hor (j + 1) -
        tau (unitTruncProcess · ω) T_hor j < 1 := hstep.trans_lt hh1
    have hhalf : 1 / 2 ≤ |unitTruncProcess (tau (unitTruncProcess · ω) T_hor (j + 1)) ω -
        unitTruncProcess (tau (unitTruncProcess · ω) T_hor j) ω| := by
      have hex : ∃ t ≥ tau (unitTruncProcess · ω) T_hor j,
          1 < |unitTruncProcess t ω -
            (roundHalf (unitTruncProcess (tau (unitTruncProcess · ω) T_hor j) ω) : ℝ)| := by
        by_contra hno
        have heq : tau (unitTruncProcess · ω) T_hor (j + 1) =
            max (tau (unitTruncProcess · ω) T_hor j + 1) (T_hor + 1) := by
          rw [tau_succ]
          exact nextExit_eq_max hno
        have hgt1 : tau (unitTruncProcess · ω) T_hor j + 1 ≤
            tau (unitTruncProcess · ω) T_hor (j + 1) := heq ▸ le_max_left _ _
        linarith
      let K : ℝ := (roundHalf (unitTruncProcess (tau (unitTruncProcess · ω) T_hor j) ω) : ℝ)
      let S_ex : Set ℝ := {t ≥ tau (unitTruncProcess · ω) T_hor j | 1 < |unitTruncProcess t ω - K|}
      have hS_ne : S_ex.Nonempty := by rcases hex with ⟨w, hw1, hw2⟩; exact ⟨w, hw1, hw2⟩
      have htau1_eq : tau (unitTruncProcess · ω) T_hor (j + 1) = sInf S_ex := by
        rw [tau_succ]; exact nextExit_eq_sInf hex
      have h1_ge : 1 ≤ |unitTruncProcess (tau (unitTruncProcess · ω) T_hor (j + 1)) ω - K| := by
        by_contra! hlt
        have hcont1 := continuousWithinAt_abs_unitTruncProcess_sub ω K
          (tau_nonneg (unitTruncProcess · ω) T_hor (j + 1))
        rcases Metric.continuousWithinAt_iff.mp hcont1
          ((1 - |unitTruncProcess (tau (unitTruncProcess · ω) T_hor (j + 1)) ω - K|) / 2)
          (by linarith) with ⟨δ, hδ, hclose⟩
        have hlt_inf : sInf S_ex < sInf S_ex + δ := by linarith
        obtain ⟨u, huS, hu_lt⟩ := exists_lt_of_csInf_lt hS_ne hlt_inf
        have hu_ge : sInf S_ex ≤ u :=
          csInf_le ⟨tau (unitTruncProcess · ω) T_hor j, fun _ ht ↦ ht.1⟩ huS
        have hdist : dist u (tau (unitTruncProcess · ω) T_hor (j + 1)) < δ := by
          rw [Real.dist_eq, abs_of_nonneg (by linarith [htau1_eq])]
          linarith [htau1_eq]
        have hcl := hclose (htau1_eq ▸ hu_ge) hdist
        rw [Real.dist_eq, abs_lt] at hcl
        linarith [huS.2]
      have h2 := abs_sub_roundHalf_le (unitTruncProcess (tau (unitTruncProcess · ω) T_hor j) ω)
      have htri : |unitTruncProcess (tau (unitTruncProcess · ω) T_hor (j + 1)) ω - K| ≤
          |unitTruncProcess (tau (unitTruncProcess · ω) T_hor (j + 1)) ω -
            unitTruncProcess (tau (unitTruncProcess · ω) T_hor j) ω| +
          |unitTruncProcess (tau (unitTruncProcess · ω) T_hor j) ω - K| := by
        simpa [sub_add_sub_cancel] using abs_add_le
          (unitTruncProcess (tau (unitTruncProcess · ω) T_hor (j + 1)) ω -
            unitTruncProcess (tau (unitTruncProcess · ω) T_hor j) ω)
          (unitTruncProcess (tau (unitTruncProcess · ω) T_hor j) ω - K)
      linarith
    let t₀ := tau (unitTruncProcess · ω) T_hor j
    let t₁ := tau (unitTruncProcess · ω) T_hor (j + 1)
    let tn (n : ℕ) : ℝ := gridPt n (⌊(2 : ℝ) ^ n * t₀⌋₊ + 1)
    let sn (n : ℕ) : ℝ := max 0 (t₁ - tn n)
    have ht₀_nn : 0 ≤ t₀ := tau_nonneg _ T_hor j
    have ht₁_nn : 0 ≤ t₁ := tau_nonneg _ T_hor (j + 1)
    have htn_gt : ∀ n, t₀ < tn n := by
      intro n
      have hfl : (2 : ℝ) ^ n * t₀ < ((⌊(2 : ℝ) ^ n * t₀⌋₊ + 1 : ℕ) : ℝ) := by
        push_cast; exact Nat.lt_floor_add_one _
      have hmul := mul_lt_mul_of_pos_right hfl (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ n)
      have hpow : (2 : ℝ) ^ n * t₀ * (1 / 2 : ℝ) ^ n = t₀ := by
        rw [mul_comm ((2 : ℝ) ^ n) t₀, mul_assoc, ← mul_pow]; norm_num
      dsimp only [tn, gridPt]
      linarith
    have htn_le : ∀ n, tn n ≤ t₀ + (1 / 2 : ℝ) ^ n := by
      intro n
      have hfl : ((⌊(2 : ℝ) ^ n * t₀⌋₊ : ℕ) : ℝ) ≤ (2 : ℝ) ^ n * t₀ :=
        Nat.floor_le (by positivity)
      dsimp only [tn, gridPt]
      push_cast
      have hmul := mul_le_mul_of_nonneg_right (add_le_add_right hfl 1)
        (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n)
      have hpow : ((2 : ℝ) ^ n * t₀ + 1) * (1 / 2 : ℝ) ^ n = t₀ + (1 / 2 : ℝ) ^ n := by
        rw [add_mul, one_mul, mul_comm ((2 : ℝ) ^ n) t₀, mul_assoc, ← mul_pow]; norm_num
      linarith
    have hsn_mem : ∀ n, sn n ∈ Icc 0 h := by
      intro n
      refine ⟨le_max_left _ _, max_le hh0.le ?_⟩
      have := htn_gt n
      linarith [show t₁ - t₀ ≤ h from hstep]
    have hlim_tn : Tendsto tn atTop (𝓝 t₀) := by
      refine tendsto_order.mpr ⟨fun a ha ↦ Eventually.of_forall fun n ↦
          lt_trans (show a < t₀ from ha) (htn_gt n),
        fun b hb ↦ ?_⟩
      have hlim0 : Tendsto (fun n : ℕ ↦ t₀ + (1 / 2 : ℝ) ^ n) atTop (𝓝 t₀) := by
        simpa using tendsto_const_nhds.add
          (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
      obtain ⟨N, hN⟩ := (hlim0.eventually (gt_mem_nhds hb)).exists
      filter_upwards [eventually_ge_atTop N] with n hn
      have hpow_anti : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ N :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
      linarith [htn_le n]
    have hlim_tsn : Tendsto (fun n ↦ tn n + sn n) atTop (𝓝 t₁) := by
      refine tendsto_order.mpr ⟨fun a ha ↦ Eventually.of_forall fun n ↦
          lt_of_lt_of_le (show a < t₁ from ha) (by
            dsimp only [sn]
            have hmax : t₁ - tn n ≤ max 0 (t₁ - tn n) := le_max_right 0 (t₁ - tn n)
            linarith), fun b hb ↦ ?_⟩
      have hlim0 : Tendsto (fun n : ℕ ↦ t₁ + (1 / 2 : ℝ) ^ n) atTop (𝓝 t₁) := by
        simpa using tendsto_const_nhds.add
          (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
      obtain ⟨N, hN⟩ := (hlim0.eventually (gt_mem_nhds hb)).exists
      filter_upwards [eventually_ge_atTop N] with n hn
      have hpow_anti : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ N :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
      have hlt1 : t₀ < t₁ := tau_lt_succ hcad T_hor j
      dsimp only [sn]
      rcases le_total (t₁ - tn n) 0 with hle0 | hge0
      · rw [max_eq_left hle0, add_zero]
        linarith [htn_le n]
      · rw [max_eq_right hge0]
        linarith
    have hrc0 := continuousWithinAt_Ioi_iff_Ici.mp (hcad.1 (Real.toNNReal t₀))
    have hrc1 := continuousWithinAt_Ioi_iff_Ici.mp (hcad.1 (Real.toNNReal t₁))
    have hlim_X0 : Tendsto (fun n ↦ unitTruncProcess (tn n) ω) atTop
        (𝓝 (unitTruncProcess t₀ ω)) := by
      have hc := hrc0.tendsto.comp
        (tendsto_toNNReal_nhdsGE ht₀_nn hlim_tn fun n ↦ (htn_gt n).le)
      rw [Real.coe_toNNReal _ ht₀_nn] at hc
      refine hc.congr' ?_
      filter_upwards with n
      have hnn : 0 ≤ tn n := ht₀_nn.trans (htn_gt n).le
      dsimp only [Function.comp_def]
      rw [Real.coe_toNNReal _ hnn]
    have hlim_X1 : Tendsto (fun n ↦ unitTruncProcess (tn n + sn n) ω) atTop
        (𝓝 (unitTruncProcess t₁ ω)) := by
      have hc := hrc1.tendsto.comp (tendsto_toNNReal_nhdsGE ht₁_nn hlim_tsn fun n ↦ by
        dsimp only [sn]; linarith [le_max_right (0 : ℝ) (t₁ - tn n)])
      rw [Real.coe_toNNReal _ ht₁_nn] at hc
      refine hc.congr' ?_
      filter_upwards with n
      have hnn : 0 ≤ tn n + sn n := ht₀_nn.trans ((htn_gt n).le.trans (le_add_of_nonneg_right
        (le_max_left _ _)))
      dsimp only [Function.comp_def]
      rw [Real.coe_toNNReal _ hnn]
    have hdiff_lim :
        Tendsto (fun n ↦ |unitTruncProcess (tn n + sn n) ω - unitTruncProcess (tn n) ω|)
          atTop (𝓝 |unitTruncProcess t₁ ω - unitTruncProcess t₀ ω|) :=
      (continuous_abs.tendsto _).comp (hlim_X1.sub hlim_X0)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hdiff_lim.eventually (lt_mem_nhds (by
      linarith : 1 / 4 < |unitTruncProcess t₁ ω - unitTruncProcess t₀ ω|)))
    refine mem_iUnion.mpr ⟨N, mem_iInter.mpr fun n ↦ mem_iInter.mpr fun hn ↦
      ⟨hω, htau0_lt_hor, ?_⟩⟩
    have hbdd_n :
        BddAbove ((fun s ↦ |unitTruncProcess (tn n + s) ω - unitTruncProcess (tn n) ω|) ''
          Icc 0 h) := by
      refine ⟨2 * (∫⁻ p in Ioc (0 : ℝ) (tn n + h) ×ˢ S, ENNReal.ofReal |p.2| ∂ω).toReal, ?_⟩
      rintro _ ⟨s, ⟨hs0, hsh⟩, rfl⟩
      have hfin := hlint_fin hω (tn n + h)
      have htn0 : 0 ≤ tn n := ht₀_nn.trans (htn_gt n).le
      have h1 := (ENNReal.ofReal_le_iff_le_toReal hfin).mp
        ((abs_fvPrmProcess_zero_le_lintegral hS (add_nonneg htn0 hs0) ω).trans
          (lintegral_mono_set (Set.prod_mono (Ioc_subset_Ioc_right (by linarith)) Subset.rfl)))
      have h2 := (ENNReal.ofReal_le_iff_le_toReal hfin).mp
        ((abs_fvPrmProcess_zero_le_lintegral hS htn0 ω).trans
          (lintegral_mono_set (Set.prod_mono (Ioc_subset_Ioc_right (by linarith)) Subset.rfl)))
      have htri : |unitTruncProcess (tn n + s) ω - unitTruncProcess (tn n) ω| ≤
          |unitTruncProcess (tn n + s) ω| + |unitTruncProcess (tn n) ω| := abs_sub _ _
      simp only [unitTruncProcess_apply] at htri ⊢
      linarith
    exact (hN n hn).trans_le (le_csSup hbdd_n ⟨sn n, hsn_mem n, rfl⟩)
  let FN (N : ℕ) : Set (Measure (ℝ × ℝ)) := ⋂ n ≥ N, En n
  have hFN_mono : Monotone FN := fun a b hab ↦
    iInter₂_mono' fun n hn ↦ ⟨n, hab.trans hn, Subset.rfl⟩
  have hlim_meas : P (⋃ N : ℕ, FN N) ≤ P B_root := by
    have htend := tendsto_measure_iUnion_atTop (μ := P) (s := FN) hFN_mono
    refine le_of_tendsto htend (Eventually.of_forall fun N ↦ ?_)
    exact (measure_mono (iInter₂_subset N le_rfl)).trans (hEn_le N)
  have hP_step : P E_step ≤ P B_root := by
    calc P E_step
        ≤ P ((E_step ∩ E_good) ∪ E_goodᶜ) :=
          measure_mono fun ω hω ↦ by
            by_cases hg : fvPrmGood ω
            · exact Or.inl ⟨hω, hg⟩
            · exact Or.inr hg
      _ ≤ P (E_step ∩ E_good) + P E_goodᶜ := measure_union_le _ _
      _ ≤ P (⋃ N : ℕ, FN N) + 0 := add_le_add (measure_mono hsub_lim) (le_of_eq hP_good)
      _ ≤ P B_root := by rw [add_zero]; exact hlim_meas
  have hreal_step : P.real E_step ≤ P.real B_root := by
    rw [measureReal_def, measureReal_def]
    exact ENNReal.toReal_mono (measure_ne_top P B_root) hP_step
  exact hreal_step.trans hp₀_bd

end SmallJumpTailBounds

end

end Papers.arxiv_2605_28204
