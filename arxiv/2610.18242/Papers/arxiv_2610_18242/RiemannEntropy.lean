module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Bagagiolo, Andrea Corli, Stefan
   Moreti, Massimiliano D. Rosini, "One-way pressure-independent valves with hysteresis and
   chattering", arXiv:2610.18242 (v1), https://arxiv.org/abs/2610.18242. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_18242.EntropyDissipation
public import Papers.arxiv_2610_18242.RiemannTraces

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Standard Riemann Solver Weak and Entropy Solution Theorems

Trajectory regularity, distributional weak solution verification, and Lax-Kružkov entropy
solution verification for the self-similar standard Riemann solver $\mathcal{RS}_{\mathrm{s}}$
(`\rss`), formalized under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2610.18242».isContinuousBVLocTrajectory_of_selfSimilar`: general
  $\mathbf{C^0}([0, +\infty); \mathbf{BV}_{\mathrm{loc}}(\mathbb{R}; \Omega))$ and space-time
  local integrability criterion for bounded-variation self-similar fields.
* `Papers.«arxiv-2610.18242».isContinuousBVLocTrajectory_standardRiemannEvolution`,
  `Papers.«arxiv-2610.18242».isWeakSolution_standardRiemannEvolution`,
  `Papers.«arxiv-2610.18242».isEntropySolution_standardRiemannEvolution`: trajectory regularity,
  distributional weak solution, and Lax-Kružkov entropy solution for $\mathcal{RS}_{\mathrm{s}}$.

## Source correspondence

* `arXiv:2610.18242v1`, Section 2.3 (`\label{s:basic}`): L405 (`\rss` weak and entropy solution).

## Formalization notes

* None.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_18242

open MeasureTheory Set Filter Topology TopologicalSpace
open scoped ContDiff

/-! ### Section 1: Measurability, Bounds, and Trajectory Continuity for `standardRiemannSolver` -/

private lemma measurable_ite_lt {α : Type*} [MeasurableSpace α] (c : ℝ)
    {f g : ℝ → α} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun ξ : ℝ ↦ if ξ < c then f ξ else g ξ) :=
  Measurable.ite (measurableSet_lt measurable_id measurable_const) hf hg

/-- Measurability of the right-continuous standard Riemann solver profile. -/
theorem measurable_standardRiemannSolver (a : ℝ) (uL uR : ℝ × ℝ) :
    Measurable (standardRiemannSolver a uL uR) := by
  have h1c : Continuous (rarefactionFan1State a uL) := by
    rw [show rarefactionFan1State a uL = fun ξ ↦
        (uL.1 * Real.exp ((velocity uL - a - ξ) / a),
          (ξ + a) * (uL.1 * Real.exp ((velocity uL - a - ξ) / a))) from
      funext fun ξ ↦ by rw [rarefactionFan1State_def, rarefactionFan1Rho_def]]
    fun_prop
  have h2c : Continuous (rarefactionFan2State a uR) := by
    rw [show rarefactionFan2State a uR = fun ξ ↦
        (uR.1 * Real.exp ((ξ - velocity uR - a) / a),
          (ξ - a) * (uR.1 * Real.exp ((ξ - velocity uR - a) / a))) from
      funext fun ξ ↦ by rw [rarefactionFan2State_def, rarefactionFan2Rho_def]]
    fun_prop
  have hw2 : Measurable (standardRiemannWave2 a (laxIntersectionState a uL uR) uR) := by
    rw [show standardRiemannWave2 a (laxIntersectionState a uL uR) uR =
        fun ξ ↦ if (laxIntersectionState a uL uR).1 ≤ uR.1 then
          if ξ < charSpeed a 2 (laxIntersectionState a uL uR) then laxIntersectionState a uL uR
          else if ξ < charSpeed a 2 uR then rarefactionFan2State a uR ξ else uR
        else if ξ < shockSpeed a 2 (laxIntersectionState a uL uR) uR.1 then
          laxIntersectionState a uL uR
        else uR from funext (standardRiemannWave2_def a (laxIntersectionState a uL uR) uR)]
    by_cases h : (laxIntersectionState a uL uR).1 ≤ uR.1
    · simp only [h, ↓reduceIte]
      exact measurable_ite_lt _ measurable_const
        (measurable_ite_lt _ h2c.measurable measurable_const)
    · simp only [h, ↓reduceIte]
      exact measurable_ite_lt _ measurable_const measurable_const
  rw [show standardRiemannSolver a uL uR = fun ξ ↦
      if (laxIntersectionState a uL uR).1 ≤ uL.1 then
        if ξ < charSpeed a 1 uL then uL
        else if ξ < charSpeed a 1 (laxIntersectionState a uL uR) then rarefactionFan1State a uL ξ
        else standardRiemannWave2 a (laxIntersectionState a uL uR) uR ξ
      else if ξ < shockSpeed a 1 uL (laxIntersectionState a uL uR).1 then uL
      else standardRiemannWave2 a (laxIntersectionState a uL uR) uR ξ from
    funext (standardRiemannSolver_def a uL uR)]
  by_cases h : (laxIntersectionState a uL uR).1 ≤ uL.1
  · simp only [h, ↓reduceIte]
    exact measurable_ite_lt _ measurable_const (measurable_ite_lt _ h1c.measurable hw2)
  · simp only [h, ↓reduceIte]
    exact measurable_ite_lt _ measurable_const hw2

/-- Positive lower density bound and uniform norm bound for `standardRiemannSolver`. -/
theorem exists_rho_norm_bounds_standardRiemannSolver {a : ℝ} (ha : 0 < a) {uL uR : ℝ × ℝ}
    (huL : uL ∈ stateDomain) (huR : uR ∈ stateDomain) :
    ∃ ρMin > 0, ∃ C > 0, ∀ ξ, ρMin ≤ (standardRiemannSolver a uL uR ξ).1 ∧
      ‖standardRiemannSolver a uL uR ξ‖ ≤ C := by
  obtain ⟨M, hM, hlt, hge⟩ := exists_bound_standardRiemannSolver_const ha huL huR
  have h1c : Continuous (rarefactionFan1State a uL) := by
    rw [show rarefactionFan1State a uL = fun ξ ↦
        (uL.1 * Real.exp ((velocity uL - a - ξ) / a),
          (ξ + a) * (uL.1 * Real.exp ((velocity uL - a - ξ) / a))) from
      funext fun ξ ↦ by rw [rarefactionFan1State_def, rarefactionFan1Rho_def]]
    fun_prop
  have h2c : Continuous (rarefactionFan2State a uR) := by
    rw [show rarefactionFan2State a uR = fun ξ ↦
        (uR.1 * Real.exp ((ξ - velocity uR - a) / a),
          (ξ - a) * (uR.1 * Real.exp ((ξ - velocity uR - a) / a))) from
      funext fun ξ ↦ by rw [rarefactionFan2State_def, rarefactionFan2Rho_def]]
    fun_prop
  obtain ⟨ξ₁, _, hmin1⟩ := isCompact_Icc.exists_isMinOn
    (⟨0, by linarith, by linarith⟩ : (Icc (-M) M).Nonempty)
    (continuous_fst.comp h1c).continuousOn
  obtain ⟨ξ₂, _, hmin2⟩ := isCompact_Icc.exists_isMinOn
    (⟨0, by linarith, by linarith⟩ : (Icc (-M) M).Nonempty)
    (continuous_fst.comp h2c).continuousOn
  obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-M) M)
    h1c.continuousOn
  obtain ⟨C₂, hC₂⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-M) M)
    h2c.continuousOn
  set m := laxIntersectionState a uL uR
  have hm_pos : 0 < m.1 := mem_stateDomain_iff.mp (laxIntersectionState_mem_stateDomain ha huL huR)
  have huL_pos : 0 < uL.1 := mem_stateDomain_iff.mp huL
  have huR_pos : 0 < uR.1 := mem_stateDomain_iff.mp huR
  have hr1_pos : 0 < (rarefactionFan1State a uL ξ₁).1 :=
    mem_stateDomain_iff.mp (rarefactionFan1State_mem_stateDomain huL ξ₁)
  have hr2_pos : 0 < (rarefactionFan2State a uR ξ₂).1 :=
    mem_stateDomain_iff.mp (rarefactionFan2State_mem_stateDomain huR ξ₂)
  set ρMin := min (min uL.1 (min m.1 uR.1))
    (min (rarefactionFan1State a uL ξ₁).1 (rarefactionFan2State a uR ξ₂).1)
  set C := max (max ‖uL‖ (max ‖m‖ ‖uR‖)) (max C₁ C₂) + 1
  have hρMin : 0 < ρMin :=
    lt_min (lt_min huL_pos (lt_min hm_pos huR_pos)) (lt_min hr1_pos hr2_pos)
  have hmin_uL : ρMin ≤ uL.1 := (min_le_left _ _).trans (min_le_left _ _)
  have hmin_m : ρMin ≤ m.1 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hmin_uR : ρMin ≤ uR.1 :=
    (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hbd_uL : ‖uL‖ ≤ C := (le_max_left _ _).trans ((le_max_left _ _).trans (by linarith))
  have hbd_m : ‖m‖ ≤ C :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans ((le_max_left _ _).trans (by linarith))
  have hbd_uR : ‖uR‖ ≤ C :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans ((le_max_left _ _).trans (by linarith))
  refine ⟨ρMin, hρMin, C, by positivity, fun ξ ↦ ?_⟩
  by_cases hIcc : ξ ∈ Icc (-M) M
  · have hρ1 : ρMin ≤ (rarefactionFan1State a uL ξ).1 :=
      (min_le_right _ _).trans ((min_le_left _ _).trans (hmin1 hIcc))
    have hρ2 : ρMin ≤ (rarefactionFan2State a uR ξ).1 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (hmin2 hIcc))
    have hnorm1 : ‖rarefactionFan1State a uL ξ‖ ≤ C :=
      (hC₁ ξ hIcc).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (by linarith)))
    have hnorm2 : ‖rarefactionFan2State a uR ξ‖ ≤ C :=
      (hC₂ ξ hIcc).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (by linarith)))
    rw [standardRiemannSolver_def]; dsimp only; rw [standardRiemannWave2_def]
    split_ifs <;> first
      | exact ⟨hmin_uL, hbd_uL⟩ | exact ⟨hmin_m, hbd_m⟩ | exact ⟨hmin_uR, hbd_uR⟩
      | exact ⟨hρ1, hnorm1⟩ | exact ⟨hρ2, hnorm2⟩
  · rw [mem_Icc, not_and_or, not_le, not_le] at hIcc
    rcases hIcc with h | h
    · rw [hlt ξ h]; exact ⟨hmin_uL, hbd_uL⟩
    · rw [hge ξ h.le]; exact ⟨hmin_uR, hbd_uR⟩

/-- Composition of a `ContinuousOn` map on `stateDomain` with a measurable state profile is
measurable. -/
theorem measurable_comp_stateDomain {α : Type*} [MeasurableSpace α] [TopologicalSpace α]
    [BorelSpace α] {f : ℝ × ℝ → α} (hf : ContinuousOn f stateDomain)
    {g : ℝ → ℝ × ℝ} (hg_m : Measurable g) (hg_dom : ∀ ξ, g ξ ∈ stateDomain) :
    Measurable (fun ξ ↦ f (g ξ)) := by
  have hg_sub : Measurable (fun ξ ↦ (⟨g ξ, hg_dom ξ⟩ : stateDomain)) :=
    hg_m.subtype_mk (h := hg_dom)
  exact (continuousOn_iff_continuous_domRestrict.mp hf).measurable.comp hg_sub

/-- Uniform bound on a `ContinuousOn` observable composed with a state profile bounded away from
vacuum and infinity. -/
theorem exists_comp_bound_stateDomain {F : ℝ → ℝ × ℝ} {ρMin C₀ : ℝ}
    (hρMin : 0 < ρMin) (hbd : ∀ ξ, ρMin ≤ (F ξ).1 ∧ ‖F ξ‖ ≤ C₀)
    {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f stateDomain) :
    ∃ Cf ≥ 0, ∀ ξ, |f (F ξ)| ≤ Cf := by
  let K : Set (ℝ × ℝ) := Icc ρMin C₀ ×ˢ Icc (-C₀) C₀
  have hK_sub : K ⊆ stateDomain := fun u hu ↦ mem_stateDomain_iff.mpr (hρMin.trans_le hu.1.1)
  obtain ⟨Cf, hCf⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact K).exists_bound_of_continuousOn
    (hf.mono hK_sub)
  refine ⟨max Cf 0, le_max_right _ _, fun ξ ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hbd ξ
  have h1_le : (F ξ).1 ≤ C₀ := (le_abs_self _).trans ((norm_fst_le (F ξ)).trans h2)
  have h2_le : |(F ξ).2| ≤ C₀ := (Real.norm_eq_abs _).symm.trans_le ((norm_snd_le (F ξ)).trans h2)
  exact (hCf (F ξ) ⟨⟨h1, h1_le⟩, abs_le.mp h2_le⟩).trans (le_max_left _ _)

/-- Uniform norm bounds for `standardRiemannSolver` and its Euler flux. -/
theorem exists_eulerFlux_bound_standardRiemannSolver {a : ℝ} (ha : 0 < a) {uL uR : ℝ × ℝ}
    (huL : uL ∈ stateDomain) (huR : uR ∈ stateDomain) :
    ∃ C > 0, (∀ ξ, ‖standardRiemannSolver a uL uR ξ‖ ≤ C) ∧
      (∀ ξ, ‖eulerFlux a (standardRiemannSolver a uL uR ξ)‖ ≤ C) := by
  obtain ⟨ρMin, hρMin, C₀, hC₀, hbd⟩ :=
    exists_rho_norm_bounds_standardRiemannSolver ha huL huR
  have hP : ContinuousOn (dynamicPressure a) stateDomain := by
    rw [show dynamicPressure a = fun u : ℝ × ℝ ↦ u.2 ^ 2 / u.1 + a ^ 2 * u.1 from
      funext (dynamicPressure_apply a)]
    exact ((continuousOn_snd.pow 2).div continuousOn_fst fun u hu ↦
      (mem_stateDomain_iff.mp hu).ne').add (continuousOn_const.mul continuousOn_fst)
  obtain ⟨Cf, hCf0, hCf⟩ := exists_comp_bound_stateDomain hρMin hbd hP
  refine ⟨max C₀ Cf + 1, by positivity, fun ξ ↦ (hbd ξ).2.trans (by linarith [le_max_left C₀ Cf]),
    fun ξ ↦ ?_⟩
  rw [Prod.norm_def, max_le_iff, eulerFlux_fst, eulerFlux_snd, Real.norm_eq_abs, Real.norm_eq_abs]
  exact ⟨(Real.norm_eq_abs _ ▸ (norm_snd_le _).trans (hbd ξ).2).trans
    (by linarith [le_max_left C₀ Cf]), (hCf ξ).trans (by linarith [le_max_right C₀ Cf])⟩

/-- Any global bounded-variation self-similar profile produces spatial slices in
$\mathbf{BV}_{\mathrm{loc}}(\mathbb{R}; \Omega)$ for all $t \ge 0$. -/
theorem isBVLocState_selfSimilar {F : ℝ → ℝ × ℝ}
    (hBV : BoundedVariationOn F univ) (hdom : ∀ ξ, F ξ ∈ stateDomain)
    (uL uR : ℝ × ℝ) (huL : uL ∈ stateDomain) (huR : uR ∈ stateDomain) :
    let u : ℝ → ℝ → ℝ × ℝ := fun t x ↦ if t ≤ 0 then riemannInitialDatum uL uR x else F (x / t)
    ∀ t ≥ 0, IsBVLocState (u t) := by
  intro u t ht
  rw [isBVLocState_iff]
  rcases eq_or_lt_of_le ht with rfl | hpos
  · let φ : ℝ → ℝ := fun x ↦ if x < 0 then 0 else 1
    let g : ℝ → ℝ × ℝ := fun s ↦ if s < 1 then uL else uR
    refine ⟨fun a b _ _ ↦ ne_top_of_le_ne_top (edist_ne_top (g 0) (g 1)) ?_, fun x ↦ ?_⟩
    · have heq : EqOn (u 0) (g ∘ φ) (univ ∩ Icc a b) := fun x _ ↦ by
        dsimp [u, g, φ]; rw [ite_eq_left le_rfl, riemannInitialDatum_def]
        by_cases h : x < 0 <;> simp [h]
      rw [eVariationOn.congr heq]
      exact (eVariationOn.comp_le_of_monotoneOn g φ
        (fun _ _ _ _ _ ↦ by dsimp [φ]; split_ifs <;> linarith)
        (fun _ _ ↦ by dsimp [φ]; split_ifs <;> simp)).trans_eq (eVariationOn.pair g 0 1)
    · dsimp [u]; rw [ite_eq_left le_rfl, riemannInitialDatum_def]
      split_ifs; exacts [huL, huR]
  · refine ⟨fun a b _ _ ↦ ne_top_of_le_ne_top hBV ?_, fun x ↦ by
        dsimp [u]; rw [ite_eq_right hpos.not_ge]; exact hdom _⟩
    have heq : EqOn (u t) (F ∘ fun x ↦ x / t) (univ ∩ Icc a b) := fun x _ ↦ by
      dsimp [u]; rw [ite_eq_right hpos.not_ge]
    rw [eVariationOn.congr heq]
    exact (eVariationOn.comp_le_of_monotoneOn F (fun x ↦ x / t)
      (fun _ _ _ _ hxy ↦ div_le_div_of_nonneg_right hxy hpos.le)
      (fun _ _ ↦ mem_univ _)).trans (eVariationOn.mono _ (subset_univ _))

private lemma tendsto_selfSimilar_zero {F : ℝ → ℝ × ℝ} {uL uR : ℝ × ℝ} {M C : ℝ}
    (hM : 0 < M) (hbd : ∀ ξ, ‖F ξ‖ ≤ C)
    (hlt : ∀ ξ < -M, F ξ = uL) (hge : ∀ ξ ≥ M, F ξ = uR)
    (hF_m : Measurable F) (hC : 0 ≤ C) (R : ℝ) (hR : 0 < R) :
    let u : ℝ → ℝ → ℝ × ℝ := fun t x ↦ if t ≤ 0 then riemannInitialDatum uL uR x else F (x / t)
    Tendsto (fun t ↦ ∫ x in -R..R, ‖u t x - u 0 x‖) (𝓝[Ici 0] 0) (𝓝 0) := by
  intro u
  have hC0 : ‖uL‖ ≤ C := by simpa [hlt (-M - 1) (by linarith)] using hbd (-M - 1)
  have hC1 : ‖uR‖ ≤ C := by simpa [hge M le_rfl] using hbd M
  have hbound : ∀ t ∈ Ici (0 : ℝ),
      (∫ x in -R..R, ‖u t x - u 0 x‖) ≤ 4 * C * M * t := by
    intro t ht
    rcases eq_or_lt_of_le ht with rfl | ht0
    · simp
    · have hum : Measurable (fun x ↦ ‖u t x - u 0 x‖) := by
        have hm1 : Measurable (u t) := by
          dsimp [u]; simp only [ite_eq_right ht0.not_ge]
          exact hF_m.comp (measurable_id.div_const t)
        have hm2 : Measurable (u 0) := by
          rw [show u 0 = fun x ↦ if x < 0 then uL else uR from
            funext fun x ↦ by simp [u, riemannInitialDatum_def]]
          exact measurable_ite_lt (0 : ℝ) measurable_const measurable_const
        exact (hm1.sub hm2).norm
      have hint1 : IntegrableOn (fun x ↦ ‖u t x - u 0 x‖) (Ioc (-R) R) volume := by
        refine IntegrableOn.of_bound (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)
          hum.aestronglyMeasurable (2 * C) (ae_of_all _ fun x ↦ ?_)
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        refine (norm_sub_le _ _).trans ?_
        have hbt : ‖u t x‖ ≤ C := by
          dsimp [u]; rw [ite_eq_right ht0.not_ge]; exact hbd _
        have hb0 : ‖u 0 x‖ ≤ C := by
          dsimp [u]; rw [ite_eq_left le_rfl, riemannInitialDatum_def]; split_ifs <;> assumption
        linarith
      let g : ℝ → ℝ := (Icc (-M * t) (M * t)).indicator (fun _ ↦ 2 * C)
      have hintg : Integrable g volume :=
        (integrable_indicator_iff measurableSet_Icc).mpr
          (integrableOn_const (hs := by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne))
      have hle_g : ∀ x, ‖u t x - u 0 x‖ ≤ g x := fun x ↦ by
        by_cases hx : x ∈ Icc (-M * t) (M * t)
        · rw [show g x = 2 * C from indicator_of_mem hx _]
          refine (norm_sub_le _ _).trans ?_
          have hbt : ‖u t x‖ ≤ C := by
            dsimp [u]; rw [ite_eq_right ht0.not_ge]; exact hbd _
          have hb0 : ‖u 0 x‖ ≤ C := by
            dsimp [u]; rw [ite_eq_left le_rfl, riemannInitialDatum_def]; split_ifs <;> assumption
          linarith
        · rw [show g x = 0 from indicator_of_notMem hx _, norm_le_zero_iff, sub_eq_zero]
          rw [mem_Icc, not_and_or, not_le, not_le] at hx
          dsimp [u]; rw [ite_eq_right ht0.not_ge, ite_eq_left le_rfl]
          rcases hx with hxL | hxR
          · rw [hlt (x / t) ((div_lt_iff₀ ht0).mpr (by linarith)),
              riemannInitialDatum_of_lt (by nlinarith)]
          · rw [hge (x / t) ((le_div_iff₀ ht0).mpr (by linarith)),
              riemannInitialDatum_of_nonneg (by nlinarith)]
      rw [intervalIntegral.integral_of_le (by linarith)]
      calc ∫ x in Ioc (-R) R, ‖u t x - u 0 x‖
          ≤ ∫ x in Ioc (-R) R, g x := setIntegral_mono_on hint1 hintg.integrableOn
            measurableSet_Ioc fun x _ ↦ hle_g x
        _ ≤ ∫ x, g x := setIntegral_le_integral hintg
            (Eventually.of_forall fun _ ↦ indicator_nonneg (fun _ _ ↦ by linarith) _)
        _ = 4 * C * M * t := by
            simp only [g, integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
              Real.volume_real_Icc]
            rw [max_eq_left (by nlinarith)]; ring
  refine squeeze_zero' (Eventually.of_forall fun t ↦ intervalIntegral.integral_nonneg (by linarith)
    fun _ _ ↦ norm_nonneg _) (eventually_of_mem self_mem_nhdsWithin hbound) ?_
  have ht0 : Tendsto (fun t : ℝ ↦ 4 * C * M * t) (𝓝[Ici 0] 0) (𝓝 (4 * C * M * 0)) :=
    (tendsto_const_nhds.mul continuousWithinAt_id)
  simpa using ht0

private lemma tendsto_selfSimilar_pos {F : ℝ → ℝ × ℝ} {uL uR : ℝ × ℝ} {C : ℝ}
    (hbd : ∀ ξ, ‖F ξ‖ ≤ C) (hF_m : Measurable F) {S : Set ℝ} (hS_closed : IsClosed S)
    (hS_null : volume S = 0) (hF_cont : ContinuousOn F Sᶜ) {t₀ : ℝ} (ht₀ : 0 < t₀)
    (R : ℝ) (hR : 0 < R) :
    let u : ℝ → ℝ → ℝ × ℝ := fun t x ↦ if t ≤ 0 then riemannInitialDatum uL uR x else F (x / t)
    Tendsto (fun t ↦ ∫ x in -R..R, ‖u t x - u t₀ x‖) (𝓝[Ici 0] t₀) (𝓝 0) := by
  intro u
  have hS_pre : volume ((fun x : ℝ ↦ x / t₀) ⁻¹' S) = 0 := by
    have hinv := Real.volume_preimage_mul_left (inv_ne_zero ht₀.ne') S
    rw [hS_null, mul_zero] at hinv
    simpa only [div_eq_inv_mul] using hinv
  have hmem_nhds : Ioi (0 : ℝ) ∈ 𝓝[Ici 0] t₀ := nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds ht₀)
  have hlim : Tendsto (fun t ↦ ∫ x in Ioc (-R) R, ‖u t x - u t₀ x‖) (𝓝[Ici 0] t₀)
      (𝓝 (∫ _ in Ioc (-R) R, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ 2 * C)
      (eventually_of_mem hmem_nhds fun t ht ↦ ?_)
      (eventually_of_mem hmem_nhds fun t ht ↦ ae_of_all _ fun x ↦ ?_)
      (integrableOn_const (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)) ?_
    · have ht0 : 0 < t := ht
      have hm1 : Measurable (u t) := by
        dsimp [u]; simp only [ite_eq_right ht0.not_ge]
        exact hF_m.comp (measurable_id.div_const t)
      have hm2 : Measurable (u t₀) := by
        dsimp [u]; simp only [ite_eq_right ht₀.not_ge]
        exact hF_m.comp (measurable_id.div_const t₀)
      exact (hm1.sub hm2).norm.aestronglyMeasurable
    · rw [Real.norm_of_nonneg (norm_nonneg _)]
      refine (norm_sub_le _ _).trans ?_
      dsimp [u]; rw [ite_eq_right (Set.mem_Ioi.mp ht).not_ge, ite_eq_right ht₀.not_ge]
      linarith [hbd (x / t), hbd (x / t₀)]
    · rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [compl_mem_ae_iff.mpr hS_pre] with x hx _
      have hcont_at : ContinuousAt F (x / t₀) :=
        (hF_cont (x / t₀) hx).continuousAt ((isOpen_compl_iff.mpr hS_closed).mem_nhds hx)
      have ht_div : Tendsto (fun t : ℝ ↦ x / t) (𝓝[Ici 0] t₀) (𝓝 (x / t₀)) :=
        (tendsto_const_nhds.div continuousWithinAt_id ht₀.ne')
      have hF_lim : Tendsto (fun t ↦ F (x / t)) (𝓝[Ici 0] t₀) (𝓝 (F (x / t₀))) :=
        hcont_at.tendsto.comp ht_div
      have hu_lim : Tendsto (fun t ↦ ‖u t x - u t₀ x‖) (𝓝[Ici 0] t₀) (𝓝 0) := by
        have h0 := (hF_lim.sub (tendsto_const_nhds (x := F (x / t₀)))).norm
        rw [sub_self, norm_zero] at h0
        refine h0.congr' ?_
        filter_upwards [hmem_nhds] with t ht
        dsimp [u]; rw [ite_eq_right (Set.mem_Ioi.mp ht).not_ge, ite_eq_right ht₀.not_ge]
      exact hu_lim
  simp only [integral_zero] at hlim
  exact hlim.congr fun t ↦ (intervalIntegral.integral_of_le (by linarith)).symm

/-- Any bounded measurable self-similar field $u(t, x) = F(x / t)$ ($t > 0$) of global bounded
variation, constant outside $[-M, M]$, and continuous away from a finite set $S$ belongs to
$\mathbf{C^0}([0, +\infty); \mathbf{BV}_{\mathrm{loc}}(\mathbb{R}; \Omega))$ and is locally
integrable with its flux on $[0, +\infty) \times \mathbb{R}$. -/
theorem isContinuousBVLocTrajectory_of_selfSimilar {a : ℝ} {F : ℝ → ℝ × ℝ} {uL uR : ℝ × ℝ}
    (huL : uL ∈ stateDomain) (huR : uR ∈ stateDomain) (hF_m : Measurable F)
    (hBV : BoundedVariationOn F univ) (hdom : ∀ ξ, F ξ ∈ stateDomain)
    {M C : ℝ} (hM : 0 < M) (hC : 0 ≤ C) (hbd_u : ∀ ξ, ‖F ξ‖ ≤ C)
    (hbd_f : ∀ ξ, ‖eulerFlux a (F ξ)‖ ≤ C) (hlt : ∀ ξ < -M, F ξ = uL)
    (hge : ∀ ξ ≥ M, F ξ = uR) {S : Set ℝ} (hS_fin : S.Finite) (hF_cont : ContinuousOn F Sᶜ) :
    let u : ℝ → ℝ → ℝ × ℝ := fun t x ↦ if t ≤ 0 then riemannInitialDatum uL uR x else F (x / t)
    IsContinuousBVLocTrajectory a u := by
  intro u
  have hf_m : Measurable (fun ξ ↦ eulerFlux a (F ξ)) := by
    refine measurable_comp_stateDomain ?_ hF_m hdom
    rw [show eulerFlux a = fun v : ℝ × ℝ ↦ (v.2, dynamicPressure a v) from
      funext (eulerFlux_def a)]
    refine continuousOn_snd.prodMk ?_
    rw [show dynamicPressure a = fun v : ℝ × ℝ ↦ v.2 ^ 2 / v.1 + a ^ 2 * v.1 from
      funext (dynamicPressure_apply a)]
    exact ((continuousOn_snd.pow 2).div continuousOn_fst fun v hv ↦
      (mem_stateDomain_iff.mp hv).ne').add (continuousOn_const.mul continuousOn_fst)
  rw [isContinuousBVLocTrajectory_def]
  refine ⟨isBVLocState_selfSimilar hBV hdom uL uR huL huR, fun t₀ ht₀ R hR ↦ ?_,
    locallyIntegrableOn_of_selfSimilar (u := u) hF_m ⟨C, hbd_u⟩
      (fun _ ht _ ↦ by dsimp [u]; exact ite_eq_right ht.not_ge),
    locallyIntegrableOn_of_selfSimilar (u := fun t x ↦ eulerFlux a (u t x)) hf_m ⟨C, hbd_f⟩
      fun _ ht _ ↦ by dsimp [u]; rw [ite_eq_right ht.not_ge]⟩
  rcases eq_or_lt_of_le (Set.mem_Ici.mp ht₀) with rfl | ht_pos
  · exact tendsto_selfSimilar_zero hM hbd_u hlt hge hF_m hC R hR
  · exact tendsto_selfSimilar_pos hbd_u hF_m hS_fin.isClosed (hS_fin.measure_zero volume)
      hF_cont ht_pos R hR

/-- The self-similar standard Riemann evolution belongs to
$\mathbf{C^0}([0, +\infty); \mathbf{BV}_{\mathrm{loc}}(\mathbb{R}; \Omega))$ and is locally
integrable with its flux on $[0, +\infty) \times \mathbb{R}$. -/
theorem isContinuousBVLocTrajectory_standardRiemannEvolution {a : ℝ} (ha : 0 < a)
    {uL uR : ℝ × ℝ} (huL : uL ∈ stateDomain) (huR : uR ∈ stateDomain) :
    IsContinuousBVLocTrajectory a (standardRiemannEvolution a uL uR) := by
  obtain ⟨M, hM, hlt, hge⟩ := exists_bound_standardRiemannSolver_const ha huL huR
  obtain ⟨C, hC, hbd_u, hbd_f⟩ := exists_eulerFlux_bound_standardRiemannSolver ha huL huR
  let S : Set ℝ := {shockSpeed a 1 uL (laxIntersectionState a uL uR).1,
    shockSpeed a 2 (laxIntersectionState a uL uR) uR.1}
  have hu_eq : standardRiemannEvolution a uL uR = fun t x ↦
      if t ≤ 0 then riemannInitialDatum uL uR x else standardRiemannSolver a uL uR (x / t) :=
    funext fun t ↦ funext fun x ↦ standardRiemannEvolution_def a uL uR t x
  rw [hu_eq]
  exact isContinuousBVLocTrajectory_of_selfSimilar huL huR
    (measurable_standardRiemannSolver a uL uR)
    (boundedVariationOn_standardRiemannSolver ha huL huR)
    (standardRiemannSolver_mem_stateDomain ha huL huR) hM hC.le hbd_u hbd_f hlt hge
    ((Set.finite_singleton _).insert _) (standardRiemannSolver_continuousOn_compl ha huL huR)

/-! ### Section 2: Piecewise Self-Similar FTC, Weak Solution, and Entropy Solution -/

/-- Mass conservation pair $(\rho, q)$ as an entropy-flux pair. -/
theorem isEntropyPair_mass (a : ℝ) : IsEntropyPair a Prod.fst Prod.snd := by
  rw [isEntropyPair_def]
  refine ⟨contDiffOn_fst, contDiffOn_snd, fun u hu ↦ ?_⟩
  rw [(hasFDerivAt_eulerFlux a hu).fderiv,
    (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := u)).fderiv,
    (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := u)).fderiv]
  refine ContinuousLinearMap.ext fun ⟨dρ, dq⟩ ↦ by simp

/-- Momentum conservation pair $(q, P(\rho, q))$ as an entropy-flux pair. -/
theorem isEntropyPair_momentum (a : ℝ) :
    IsEntropyPair a Prod.snd (dynamicPressure a) := by
  rw [isEntropyPair_def]
  have hP : ContDiffOn ℝ 1 (dynamicPressure a) stateDomain := by
    rw [show dynamicPressure a = fun u : ℝ × ℝ ↦ u.2 ^ 2 / u.1 + a ^ 2 * u.1 from
      funext (dynamicPressure_apply a)]
    exact ((contDiffOn_snd.pow 2).div contDiffOn_fst fun u hu ↦
      (mem_stateDomain_iff.mp hu).ne').add (contDiffOn_const.mul contDiffOn_fst)
  refine ⟨contDiffOn_snd, hP, fun u hu ↦ ?_⟩
  have hf := hasFDerivAt_eulerFlux a hu
  have hPf : HasFDerivAt (dynamicPressure a)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod
          ((a ^ 2 - velocity u ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
            (2 * velocity u) • ContinuousLinearMap.snd ℝ ℝ ℝ))) u :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp u hf).congr_of_eventuallyEq
      (Eventually.of_forall fun v ↦ (eulerFlux_snd a v).symm)
  rw [hPf.fderiv, hf.fderiv, (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := u)).fderiv]

private lemma shock1_speed_lt_velocity_mid {a : ℝ} (ha : 0 < a) {uL uR : ℝ × ℝ}
    (huL : uL ∈ stateDomain) (huR : uR ∈ stateDomain)
    (hlt : uL.1 < (laxIntersectionState a uL uR).1) :
    shockSpeed a 1 uL (laxIntersectionState a uL uR).1 <
      velocity (laxIntersectionState a uL uR) := by
  set m := laxIntersectionState a uL uR
  have hm := (mem_forwardLaxGraph_iff _ _ _ _).mp
    (laxIntersectionState_mem_forwardLaxGraph ha huL huR)
  rw [forwardLaxCurve_one, ite_eq_right hlt.not_ge, shockCurve_def, pow_one] at hm
  have hv : velocity m = shockSpeed a 1 uL m.1 + a * Real.sqrt (uL.1 / m.1) := by
    rw [velocity_def, hm.2, mul_div_cancel_right₀ _ hm.1.ne', shockSpeed_def, pow_one]; ring
  have hr : 0 < a * Real.sqrt (uL.1 / m.1) :=
    mul_pos ha (Real.sqrt_pos.mpr (div_pos (mem_stateDomain_iff.mp huL) hm.1))
  linarith

private lemma velocity_mid_lt_shock2_speed {a : ℝ} (ha : 0 < a) {uL uR : ℝ × ℝ}
    (huL : uL ∈ stateDomain) (huR : uR ∈ stateDomain)
    (_hlt : uR.1 < (laxIntersectionState a uL uR).1) :
    velocity (laxIntersectionState a uL uR) <
      shockSpeed a 2 (laxIntersectionState a uL uR) uR.1 := by
  set m := laxIntersectionState a uL uR
  have hm_pos : 0 < m.1 := mem_stateDomain_iff.mp (laxIntersectionState_mem_stateDomain ha huL huR)
  rw [shockSpeed_def, neg_one_sq, one_mul]
  linarith [mul_pos ha (Real.sqrt_pos.mpr (div_pos (mem_stateDomain_iff.mp huR) hm_pos))]

/-- Interval integrability of the self-similar entropy-flux test integrand for bounded
measurable profiles. -/
theorem intervalIntegrable_entropy_integrand {E Q : ℝ × ℝ → ℝ} {S : ℝ → ℝ × ℝ}
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) (hEm : Measurable (fun ξ ↦ E (S ξ)))
    (hQm : Measurable (fun ξ ↦ Q (S ξ))) {C : ℝ}
    (hE_bd : ∀ ξ, |E (S ξ)| ≤ C) (hQ_bd : ∀ ξ, |Q (S ξ)| ≤ C) (a₀ b₀ : ℝ) :
    IntervalIntegrable (fun ξ ↦ (Q (S ξ) - ξ * E (S ξ)) * deriv ψ ξ - E (S ξ) * ψ ξ)
      volume a₀ b₀ := by
  have hcont_ψd : Continuous (deriv ψ) := hψ.continuous_deriv le_rfl
  obtain ⟨M₁, hM₁⟩ := (isCompact_uIcc (a := a₀) (b := b₀)).exists_bound_of_continuousOn
    hcont_ψd.continuousOn
  obtain ⟨M₂, hM₂⟩ := (isCompact_uIcc (a := a₀) (b := b₀)).exists_bound_of_continuousOn
    hψ.continuous.continuousOn
  have hm : Measurable (fun ξ ↦ (Q (S ξ) - ξ * E (S ξ)) * deriv ψ ξ - E (S ξ) * ψ ξ) :=
    ((hQm.sub (measurable_id.mul hEm)).mul hcont_ψd.measurable).sub
      (hEm.mul hψ.continuous.measurable)
  set K₀ : ℝ := max |a₀| |b₀|
  refine intervalIntegrable_iff.mpr ?_
  rw [show uIoc a₀ b₀ = Ioc (min a₀ b₀) (max a₀ b₀) from rfl]
  refine IntegrableOn.of_bound (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)
    hm.aestronglyMeasurable ((C + K₀ * C) * max M₁ 0 + C * max M₂ 0)
    (ae_restrict_of_forall_mem measurableSet_Ioc fun ξ hξ ↦ ?_)
  have hIcc : ξ ∈ uIcc a₀ b₀ := ⟨hξ.1.le, hξ.2⟩
  have ha_ge : -K₀ ≤ a₀ := by linarith [neg_abs_le a₀, le_max_left |a₀| |b₀|]
  have hb_ge : -K₀ ≤ b₀ := by linarith [neg_abs_le b₀, le_max_right |a₀| |b₀|]
  have ha_le : a₀ ≤ K₀ := by linarith [le_abs_self a₀, le_max_left |a₀| |b₀|]
  have hb_le : b₀ ≤ K₀ := by linarith [le_abs_self b₀, le_max_right |a₀| |b₀|]
  have hξ_le : |ξ| ≤ K₀ :=
    abs_le.mpr ⟨(le_min ha_ge hb_ge).trans hξ.1.le, hξ.2.trans (max_le ha_le hb_le)⟩
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hE_bd ξ)
  have hd1 : |deriv ψ ξ| ≤ max M₁ 0 := (hM₁ ξ hIcc).trans (le_max_left _ _)
  have hd2 : |ψ ξ| ≤ max M₂ 0 := (hM₂ ξ hIcc).trans (le_max_left _ _)
  rw [Real.norm_eq_abs]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_mul ((abs_sub _ _).trans (add_le_add (hQ_bd ξ)
      (by rw [abs_mul]; exact mul_le_mul hξ_le (hE_bd ξ) (abs_nonneg _) (by positivity))))
      hd1 (abs_nonneg _) (by positivity)
  · rw [abs_mul]; exact mul_le_mul (hE_bd ξ) hd2 (abs_nonneg _) hC0

/-- Self-similar integration-by-parts evaluation on a constant interval $(a_0, b_0)$. -/
theorem integral_const_piece {E Q : ℝ × ℝ → ℝ} {S : ℝ → ℝ × ℝ} {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ 1 ψ) {a₀ b₀ : ℝ} (hle : a₀ ≤ b₀) {c : ℝ × ℝ}
    (hS : ∀ ξ ∈ Ioo a₀ b₀, S ξ = c) :
    ∫ ξ in a₀..b₀, ((Q (S ξ) - ξ * E (S ξ)) * deriv ψ ξ - E (S ξ) * ψ ξ) =
      (Q c - b₀ * E c) * ψ b₀ - (Q c - a₀ * E c) * ψ a₀ := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · simp
  · have hψ_d : ∀ ξ : ℝ, HasDerivAt ψ (deriv ψ ξ) ξ :=
      fun ξ ↦ (hψ.differentiable one_ne_zero ξ).hasDerivAt
    have hd : ∀ ξ : ℝ, HasDerivAt (fun r ↦ (Q c - r * E c) * ψ r)
        ((Q c - ξ * E c) * deriv ψ ξ - E c * ψ ξ) ξ := fun ξ ↦ by
      have h1 : HasDerivAt (fun r ↦ Q c - r * E c) (-E c) ξ :=
        ((hasDerivAt_const ξ (Q c)).sub ((hasDerivAt_id' ξ).mul_const (E c))).congr_deriv (by ring)
      exact (h1.mul (hψ_d ξ)).congr_deriv (by ring)
    have hcont : Continuous fun ξ ↦ (Q c - ξ * E c) * deriv ψ ξ - E c * ψ ξ := by
      have hψd_c : Continuous (deriv ψ) := hψ.continuous_deriv le_rfl
      fun_prop
    have hcongr : ∫ ξ in a₀..b₀, ((Q (S ξ) - ξ * E (S ξ)) * deriv ψ ξ - E (S ξ) * ψ ξ) =
        ∫ ξ in a₀..b₀, ((Q c - ξ * E c) * deriv ψ ξ - E c * ψ ξ) := by
      refine intervalIntegral.integral_congr_ae ?_
      rw [uIoc_of_le hlt.le]
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton b₀)] with ξ hne hmem
      rw [hS ξ ⟨hmem.1, lt_of_le_of_ne hmem.2 hne⟩]
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun ξ _ ↦ hd ξ)
      hcont.continuousOn.intervalIntegrable]

/-- Self-similar integration-by-parts evaluation on a rarefaction interval $(a_0, b_0)$. -/
theorem integral_raref_piece {a : ℝ} {E Q : ℝ × ℝ → ℝ} {S rf : ℝ → ℝ × ℝ} {ψ : ℝ → ℝ}
    (hEQ : IsEntropyPair a E Q) (hψ : ContDiff ℝ 1 ψ) {a₀ b₀ : ℝ} (hle : a₀ ≤ b₀)
    (hrf_c : Continuous rf) (hrf_dom : ∀ ξ, rf ξ ∈ stateDomain)
    (hderiv : ∀ ξ, HasDerivAt (fun r ↦ Q (rf r) - r * E (rf r)) (-E (rf ξ)) ξ)
    (hS : ∀ ξ ∈ Ioo a₀ b₀, S ξ = rf ξ) :
    ∫ ξ in a₀..b₀, ((Q (S ξ) - ξ * E (S ξ)) * deriv ψ ξ - E (S ξ) * ψ ξ) =
      (Q (rf b₀) - b₀ * E (rf b₀)) * ψ b₀ - (Q (rf a₀) - a₀ * E (rf a₀)) * ψ a₀ := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · simp
  · have hEp := (isEntropyPair_def a E Q).mp hEQ
    have hEc : Continuous (fun ξ ↦ E (rf ξ)) := hEp.1.continuousOn.comp_continuous hrf_c hrf_dom
    have hQc : Continuous (fun ξ ↦ Q (rf ξ)) := hEp.2.1.continuousOn.comp_continuous hrf_c hrf_dom
    have hψd_c : Continuous (deriv ψ) := hψ.continuous_deriv le_rfl
    have hcont : Continuous fun ξ ↦ (Q (rf ξ) - ξ * E (rf ξ)) * deriv ψ ξ - E (rf ξ) * ψ ξ :=
      ((hQc.sub (continuous_id.mul hEc)).mul hψd_c).sub (hEc.mul hψ.continuous)
    have hd : ∀ ξ : ℝ, HasDerivAt (fun r ↦ (Q (rf r) - r * E (rf r)) * ψ r)
        ((Q (rf ξ) - ξ * E (rf ξ)) * deriv ψ ξ - E (rf ξ) * ψ ξ) ξ := fun ξ ↦
      ((hderiv ξ).mul (hψ.differentiable one_ne_zero ξ).hasDerivAt).congr_deriv (by ring)
    have hcongr : ∫ ξ in a₀..b₀, ((Q (S ξ) - ξ * E (S ξ)) * deriv ψ ξ - E (S ξ) * ψ ξ) =
        ∫ ξ in a₀..b₀, ((Q (rf ξ) - ξ * E (rf ξ)) * deriv ψ ξ - E (rf ξ) * ψ ξ) := by
      refine intervalIntegral.integral_congr_ae ?_
      rw [uIoc_of_le hlt.le]
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton b₀)] with ξ hne hmem
      rw [hS ξ ⟨hmem.1, lt_of_le_of_ne hmem.2 hne⟩]
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun ξ _ ↦ hd ξ)
      hcont.continuousOn.intervalIntegrable]

/-- Exact entropy-flux integral of `standardRiemannSolver` against a test slice $\psi$, expressing
the result as the shock-jump residuals at the 1-shock and 2-shock speeds. -/
theorem standardRiemannSolver_entropy_integral {a : ℝ} (ha : 0 < a) {uL uR : ℝ × ℝ}
    (huL : uL ∈ stateDomain) (huR : uR ∈ stateDomain) {E Q : ℝ × ℝ → ℝ}
    (hEQ : IsEntropyPair a E Q) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hcψ : HasCompactSupport ψ) :
    let m := laxIntersectionState a uL uR
    ∫ ξ : ℝ, ((Q (standardRiemannSolver a uL uR ξ) -
        ξ * E (standardRiemannSolver a uL uR ξ)) * deriv ψ ξ -
        E (standardRiemannSolver a uL uR ξ) * ψ ξ) =
      (if uL.1 < m.1 then
        ((Q uL - shockSpeed a 1 uL m.1 * E uL) - (Q m - shockSpeed a 1 uL m.1 * E m)) *
          ψ (shockSpeed a 1 uL m.1) else 0) +
      (if uR.1 < m.1 then
        ((Q m - shockSpeed a 2 m uR.1 * E m) - (Q uR - shockSpeed a 2 m uR.1 * E uR)) *
          ψ (shockSpeed a 2 m uR.1) else 0) := by
  intro m
  set S := standardRiemannSolver a uL uR
  set v₀ := velocity m
  let w₁R : ℝ := if m.1 ≤ uL.1 then charSpeed a 1 m else shockSpeed a 1 uL m.1
  let w₂L : ℝ := if m.1 ≤ uR.1 then charSpeed a 2 m else shockSpeed a 2 m uR.1
  have hw₁R_lt : w₁R < v₀ := by
    dsimp [w₁R, v₀]; split_ifs with h
    · rw [charSpeed_one]; linarith
    · exact shock1_speed_lt_velocity_mid ha huL huR (not_le.mp h)
  have hw₂L_gt : v₀ < w₂L := by
    dsimp [w₂L, v₀]; split_ifs with h
    · rw [charSpeed_two]; linarith
    · exact velocity_mid_lt_shock2_speed ha huL huR (not_le.mp h)
  let w₁L : ℝ := if m.1 ≤ uL.1 then charSpeed a 1 uL else shockSpeed a 1 uL m.1
  let w₂R : ℝ := if m.1 ≤ uR.1 then charSpeed a 2 uR else shockSpeed a 2 m uR.1
  have hw₁ : w₁L ≤ w₁R := by
    dsimp [w₁L, w₁R]; split_ifs with h
    · exact ((laxWave1_speed_sep ha huL huR).1 h).1
    · exact le_rfl
  have hw₂ : w₂L ≤ w₂R := by
    dsimp [w₂L, w₂R]; split_ifs with h
    · exact ((laxWave2_speed_sep ha huL huR).1 h).1
    · exact le_rfl
  obtain ⟨R, _, hR⟩ := hcψ.isCompact.isBounded.subset_closedBall_lt 0 (0 : ℝ)
  set K : ℝ := max |R| (max |w₁L| |w₂R|) + 1
  have hK1 : -K < w₁L := by
    linarith [neg_abs_le w₁L, le_max_left |w₁L| |w₂R|, le_max_right |R| (max |w₁L| |w₂R|)]
  have hK2 : w₂R < K := by
    linarith [le_abs_self w₂R, le_max_right |w₁L| |w₂R|, le_max_right |R| (max |w₁L| |w₂R|)]
  have hRK : R < K := by linarith [le_abs_self R, le_max_left |R| (max |w₁L| |w₂R|)]
  have hψ_out : ∀ ξ ∉ Ioo (-K) K, ψ ξ = 0 ∧ deriv ψ ξ = 0 := fun ξ hξ ↦ by
    have hnorm : R < ‖ξ‖ := by
      rw [Real.norm_eq_abs]; rw [mem_Ioo, not_and_or, not_lt, not_lt] at hξ
      rcases hξ with h | h
      · exact hRK.trans_le (by linarith [neg_abs_le ξ])
      · exact hRK.trans_le (h.trans (le_abs_self ξ))
    have hev := notMem_tsupport_iff_eventuallyEq.mp
      fun hm ↦ hnorm.not_ge (mem_closedBall_zero_iff.mp (hR hm))
    exact ⟨hev.eq_of_nhds, hev.deriv_eq.trans (by simp)⟩
  obtain ⟨ρMin, hρMin, C₀, _, hbd⟩ := exists_rho_norm_bounds_standardRiemannSolver ha huL huR
  have hEp := (isEntropyPair_def a E Q).mp hEQ
  have hSm := measurable_standardRiemannSolver a uL uR
  have hSdom := standardRiemannSolver_mem_stateDomain ha huL huR
  obtain ⟨CE, _, hCE⟩ := exists_comp_bound_stateDomain hρMin hbd hEp.1.continuousOn
  obtain ⟨CQ, _, hCQ⟩ := exists_comp_bound_stateDomain hρMin hbd hEp.2.1.continuousOn
  have hII : ∀ a₀ b₀ : ℝ, IntervalIntegrable
      (fun ξ ↦ (Q (S ξ) - ξ * E (S ξ)) * deriv ψ ξ - E (S ξ) * ψ ξ) volume a₀ b₀ :=
    intervalIntegrable_entropy_integrand hψ
      (measurable_comp_stateDomain hEp.1.continuousOn hSm hSdom)
      (measurable_comp_stateDomain hEp.2.1.continuousOn hSm hSdom)
      (fun ξ ↦ (hCE ξ).trans (le_max_left CE CQ)) (fun ξ ↦ (hCQ ξ).trans (le_max_right CE CQ))
  have hfull : ∫ ξ : ℝ, ((Q (S ξ) - ξ * E (S ξ)) * deriv ψ ξ - E (S ξ) * ψ ξ) =
      (∫ ξ in (-K)..v₀, ((Q (S ξ) - ξ * E (S ξ)) * deriv ψ ξ - E (S ξ) * ψ ξ)) +
        ∫ ξ in v₀..K, ((Q (S ξ) - ξ * E (S ξ)) * deriv ψ ξ - E (S ξ) * ψ ξ) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc (-K) K) fun ξ hξ ↦ by
        obtain ⟨h0, hd0⟩ := hψ_out ξ fun hm ↦ hξ (Ioo_subset_Ioc_self hm)
        simp [h0, hd0],
      ← intervalIntegral.integral_of_le (by linarith : -K ≤ K),
      intervalIntegral.integral_add_adjacent_intervals (hII (-K) v₀) (hII v₀ K)]
  have hS_lt_w2 : ∀ ξ < w₂L, S ξ = if m.1 ≤ uL.1 then
      if ξ < charSpeed a 1 uL then uL
      else if ξ < charSpeed a 1 m then rarefactionFan1State a uL ξ else m
    else if ξ < shockSpeed a 1 uL m.1 then uL else m := fun ξ hξ ↦
    standardRiemannSolver_of_lt_wave2Start ha huL huR hξ
  have hS_ge_w1 : ∀ ξ ≥ w₁R, S ξ = standardRiemannWave2 a m uR ξ := fun ξ hξ ↦
    standardRiemannSolver_eq_wave2 ha huL huR hξ
  have hL : ∫ ξ in (-K)..v₀, ((Q (S ξ) - ξ * E (S ξ)) * deriv ψ ξ - E (S ξ) * ψ ξ) =
      (Q m - v₀ * E m) * ψ v₀ +
      (if uL.1 < m.1 then
        ((Q uL - shockSpeed a 1 uL m.1 * E uL) - (Q m - shockSpeed a 1 uL m.1 * E m)) *
          ψ (shockSpeed a 1 uL m.1) else 0) := by
    by_cases h1 : m.1 ≤ uL.1
    · have hw1L_eq : w₁L = charSpeed a 1 uL := ite_eq_left h1
      have hw1R_eq : w₁R = charSpeed a 1 m := ite_eq_left h1
      have hr1_c : Continuous (rarefactionFan1State a uL) := by
        rw [show rarefactionFan1State a uL = fun ξ ↦
            (uL.1 * Real.exp ((velocity uL - a - ξ) / a),
              (ξ + a) * (uL.1 * Real.exp ((velocity uL - a - ξ) / a))) from
          funext fun ξ ↦ by rw [rarefactionFan1State_def, rarefactionFan1Rho_def]]
        fun_prop
      have hI1 := integral_const_piece (E := E) (Q := Q) (S := S) hψ hK1.le (c := uL) fun ξ hξ ↦ by
        rw [hS_lt_w2 ξ (lt_trans (lt_of_lt_of_le hξ.2 hw₁) (lt_trans hw₁R_lt hw₂L_gt)),
          ite_eq_left h1, ite_eq_left (by rw [← hw1L_eq]; exact hξ.2)]
      have hI2 := integral_raref_piece hEQ hψ hw₁ hr1_c (rarefactionFan1State_mem_stateDomain huL)
        (hasDerivAt_rarefactionFan1_entropy_sub ha huL hEQ) (S := S) fun ξ hξ ↦ by
        rw [hS_lt_w2 ξ (hξ.2.trans (hw₁R_lt.trans hw₂L_gt)), ite_eq_left h1,
          ite_eq_right (by rw [← hw1L_eq]; exact hξ.1.not_gt),
          ite_eq_left (by rw [← hw1R_eq]; exact hξ.2)]
      have hI3 := integral_const_piece (E := E) (Q := Q) (S := S) hψ hw₁R_lt.le (c := m)
        fun ξ hξ ↦ by
          rw [hS_lt_w2 ξ (hξ.2.trans hw₂L_gt), ite_eq_left h1,
            ite_eq_right (by rw [← hw1L_eq]; exact (hw₁.trans hξ.1.le).not_gt),
            ite_eq_right (by rw [← hw1R_eq]; exact hξ.1.not_gt)]
      rw [hw1L_eq, rarefactionFan1State_charSpeed_left a huL,
        hw1R_eq, rarefactionFan1State_charSpeed_mid ha huL huR h1] at hI2
      rw [← hw1L_eq, ← hw1R_eq] at hI2
      rw [← intervalIntegral.integral_add_adjacent_intervals (hII (-K) w₁R) (hII w₁R v₀),
        ← intervalIntegral.integral_add_adjacent_intervals (hII (-K) w₁L) (hII w₁L w₁R),
        hI1, hI2, hI3, ite_eq_right h1.not_gt, (hψ_out (-K) (by simp)).1]; ring
    · push Not at h1
      have hw1_eq : w₁L = shockSpeed a 1 uL m.1 := ite_eq_right h1.not_ge
      have hw1R_eq : w₁R = shockSpeed a 1 uL m.1 := ite_eq_right h1.not_ge
      have hI1 := integral_const_piece (E := E) (Q := Q) (S := S) hψ hK1.le (c := uL) fun ξ hξ ↦ by
        rw [hS_lt_w2 ξ (lt_trans (lt_of_lt_of_le hξ.2 hw₁) (lt_trans hw₁R_lt hw₂L_gt)),
          ite_eq_right h1.not_ge, ite_eq_left (hw1_eq ▸ hξ.2)]
      have hI2 := integral_const_piece (E := E) (Q := Q) (S := S) hψ (hw₁.trans_lt hw₁R_lt).le
        (c := m) fun ξ hξ ↦ by
          rw [hS_lt_w2 ξ (hξ.2.trans hw₂L_gt), ite_eq_right h1.not_ge,
            ite_eq_right (hw1_eq ▸ hξ.1.not_gt)]
      rw [← intervalIntegral.integral_add_adjacent_intervals (hII (-K) w₁L) (hII w₁L v₀),
        hI1, hI2, ite_eq_left h1, (hψ_out (-K) (by simp)).1, hw1_eq]; ring
  have hR' : ∫ ξ in v₀..K, ((Q (S ξ) - ξ * E (S ξ)) * deriv ψ ξ - E (S ξ) * ψ ξ) =
      -((Q m - v₀ * E m) * ψ v₀) +
      (if uR.1 < m.1 then
        ((Q m - shockSpeed a 2 m uR.1 * E m) - (Q uR - shockSpeed a 2 m uR.1 * E uR)) *
          ψ (shockSpeed a 2 m uR.1) else 0) := by
    by_cases h2 : m.1 ≤ uR.1
    · have hw2L_eq : w₂L = charSpeed a 2 m := ite_eq_left h2
      have hw2R_eq : w₂R = charSpeed a 2 uR := ite_eq_left h2
      have hr2_c : Continuous (rarefactionFan2State a uR) := by
        rw [show rarefactionFan2State a uR = fun ξ ↦
            (uR.1 * Real.exp ((ξ - velocity uR - a) / a),
              (ξ - a) * (uR.1 * Real.exp ((ξ - velocity uR - a) / a))) from
          funext fun ξ ↦ by rw [rarefactionFan2State_def, rarefactionFan2Rho_def]]
        fun_prop
      have hI1 := integral_const_piece (E := E) (Q := Q) (S := S) hψ hw₂L_gt.le (c := m)
        fun ξ hξ ↦ by
          rw [hS_ge_w1 ξ (hw₁R_lt.le.trans hξ.1.le), standardRiemannWave2_def, ite_eq_left h2,
            ite_eq_left (hw2L_eq ▸ hξ.2)]
      have hI2 := integral_raref_piece hEQ hψ hw₂ hr2_c (rarefactionFan2State_mem_stateDomain huR)
        (hasDerivAt_rarefactionFan2_entropy_sub ha huR hEQ) (S := S) fun ξ hξ ↦ by
        rw [hS_ge_w1 ξ (hw₁R_lt.le.trans (hw₂L_gt.le.trans hξ.1.le)), standardRiemannWave2_def,
          ite_eq_left h2, ite_eq_right (hw2L_eq ▸ hξ.1.not_gt), ite_eq_left (hw2R_eq ▸ hξ.2)]
      have hI3 := integral_const_piece (E := E) (Q := Q) (S := S) hψ hK2.le (c := uR) fun ξ hξ ↦ by
        rw [hS_ge_w1 ξ (hw₁R_lt.le.trans (hw₂L_gt.le.trans (hw₂.trans hξ.1.le))),
          standardRiemannWave2_def, ite_eq_left h2,
          ite_eq_right (hw2L_eq ▸ (hw₂.trans hξ.1.le).not_gt),
          ite_eq_right (hw2R_eq ▸ hξ.1.not_gt)]
      rw [hw2L_eq, rarefactionFan2State_charSpeed_mid ha huL huR h2,
        hw2R_eq, rarefactionFan2State_charSpeed_right a huR] at hI2
      rw [← hw2L_eq, ← hw2R_eq] at hI2
      rw [← intervalIntegral.integral_add_adjacent_intervals (hII v₀ w₂R) (hII w₂R K),
        ← intervalIntegral.integral_add_adjacent_intervals (hII v₀ w₂L) (hII w₂L w₂R),
        hI1, hI2, hI3, ite_eq_right h2.not_gt, (hψ_out K (by simp)).1]; ring
    · push Not at h2
      have hw2_eq : w₂L = shockSpeed a 2 m uR.1 := ite_eq_right h2.not_ge
      have hI1 := integral_const_piece (E := E) (Q := Q) (S := S) hψ hw₂L_gt.le (c := m)
        fun ξ hξ ↦ by
          rw [hS_ge_w1 ξ (hw₁R_lt.le.trans hξ.1.le), standardRiemannWave2_def,
            ite_eq_right h2.not_ge, ite_eq_left (hw2_eq ▸ hξ.2)]
      have hI2 := integral_const_piece (E := E) (Q := Q) (S := S) hψ (hw₂.trans_lt hK2).le
        (c := uR) fun ξ hξ ↦ by
          rw [hS_ge_w1 ξ (hw₁R_lt.le.trans (hw₂L_gt.le.trans hξ.1.le)), standardRiemannWave2_def,
            ite_eq_right h2.not_ge, ite_eq_right (hw2_eq ▸ hξ.1.not_gt)]
      rw [← intervalIntegral.integral_add_adjacent_intervals (hII v₀ w₂L) (hII w₂L K),
        hI1, hI2, ite_eq_left h2, (hψ_out K (by simp)).1, hw2_eq]; ring
  rw [hfull, hL, hR']; ring

/-- Vanishing of the Rankine-Hugoniot strip integral of `standardRiemannSolver` for mass and
momentum pairs. -/
theorem standardRiemannSolver_strip_rhs_eq_zero {a : ℝ} (ha : 0 < a) {uL uR : ℝ × ℝ}
    (huL : uL ∈ stateDomain) (huR : uR ∈ stateDomain) {E Q : ℝ × ℝ → ℝ}
    (hEQ : IsEntropyPair a E Q) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hcψ : HasCompactSupport ψ)
    (hRH : (E = Prod.fst ∧ Q = Prod.snd) ∨ (E = Prod.snd ∧ Q = dynamicPressure a)) :
    ∫ ξ : ℝ, ((Q (standardRiemannSolver a uL uR ξ) -
        ξ * E (standardRiemannSolver a uL uR ξ)) * deriv ψ ξ -
        E (standardRiemannSolver a uL uR ξ) * ψ ξ) = 0 := by
  rw [standardRiemannSolver_entropy_integral ha huL huR hEQ hψ hcψ]
  set m := laxIntersectionState a uL uR
  have hm_dom := laxIntersectionState_mem_stateDomain ha huL huR
  have hm_fl := (mem_forwardLaxGraph_iff _ _ _ _).mp
    (laxIntersectionState_mem_forwardLaxGraph ha huL huR)
  have hJ1 : (if uL.1 < m.1 then
      ((Q uL - shockSpeed a 1 uL m.1 * E uL) - (Q m - shockSpeed a 1 uL m.1 * E m)) *
        ψ (shockSpeed a 1 uL m.1) else 0) = 0 := by
    split_ifs with hlt
    · rw [forwardLaxCurve_one, ite_eq_right hlt.not_ge] at hm_fl
      have hrh := (rankineHugoniot_iff a uL (m.1, shockCurve a 1 uL m.1) (shockSpeed a 1 uL m.1)).mp
        (rankineHugoniot_shockCurve huL hm_fl.1)
      rw [← hm_fl.2] at hrh
      rcases hRH with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have h0 : (uL.2 - shockSpeed a 1 uL m.1 * uL.1) -
            (m.2 - shockSpeed a 1 uL m.1 * m.1) = 0 := by linarith [hrh.1]
        rw [h0, zero_mul]
      · have h0 : (dynamicPressure a uL - shockSpeed a 1 uL m.1 * uL.2) -
            (dynamicPressure a m - shockSpeed a 1 uL m.1 * m.2) = 0 := by linarith [hrh.2]
        rw [h0, zero_mul]
    · rfl
  have hJ2 : (if uR.1 < m.1 then
      ((Q m - shockSpeed a 2 m uR.1 * E m) - (Q uR - shockSpeed a 2 m uR.1 * E uR)) *
        ψ (shockSpeed a 2 m uR.1) else 0) = 0 := by
    split_ifs with hlt
    · obtain ⟨hsg, _⟩ := shockSpeed_two_symm huR
        (laxIntersectionState_mem_backwardLaxGraph ha huL huR) hlt
      rw [mem_shockGraph_iff] at hsg
      have hrh := (rankineHugoniot_iff a m (uR.1, shockCurve a 2 m uR.1) (shockSpeed a 2 m uR.1)).mp
        (rankineHugoniot_shockCurve hm_dom hsg.1)
      rw [← hsg.2] at hrh
      rcases hRH with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have h0 : (m.2 - shockSpeed a 2 m uR.1 * m.1) -
            (uR.2 - shockSpeed a 2 m uR.1 * uR.1) = 0 := by linarith [hrh.1]
        rw [h0, zero_mul]
      · have h0 : (dynamicPressure a m - shockSpeed a 2 m uR.1 * m.2) -
            (dynamicPressure a uR - shockSpeed a 2 m uR.1 * uR.2) = 0 := by linarith [hrh.2]
        rw [h0, zero_mul]
    · rfl
  rw [hJ1, hJ2, add_zero]

private lemma standardRiemannSolver_strip_rhs_nonneg {a : ℝ} (ha : 0 < a) {uL uR : ℝ × ℝ}
    (huL : uL ∈ stateDomain) (huR : uR ∈ stateDomain) {E Q : ℝ × ℝ → ℝ}
    (hEQ : IsConvexEntropyPair a E Q) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hcψ : HasCompactSupport ψ) (hψ_nn : ∀ ξ, 0 ≤ ψ ξ) :
    0 ≤ ∫ ξ : ℝ, ((Q (standardRiemannSolver a uL uR ξ) -
        ξ * E (standardRiemannSolver a uL uR ξ)) * deriv ψ ξ -
        E (standardRiemannSolver a uL uR ξ) * ψ ξ) := by
  rw [standardRiemannSolver_entropy_integral ha huL huR
    ((isConvexEntropyPair_iff a E Q).mp hEQ).1 hψ hcψ]
  set m := laxIntersectionState a uL uR
  have hm_dom := laxIntersectionState_mem_stateDomain ha huL huR
  have hm_fl := (mem_forwardLaxGraph_iff _ _ _ _).mp
    (laxIntersectionState_mem_forwardLaxGraph ha huL huR)
  refine add_nonneg ?_ ?_
  · split_ifs with hlt
    · rw [forwardLaxCurve_one, ite_eq_right hlt.not_ge] at hm_fl
      have hd := shock1_entropy_dissipation ha hEQ huL hlt.le
      rw [← hm_fl.2] at hd
      exact mul_nonneg hd (hψ_nn _)
    · exact le_rfl
  · split_ifs with hlt
    · obtain ⟨hsg, _⟩ := shockSpeed_two_symm huR
        (laxIntersectionState_mem_backwardLaxGraph ha huL huR) hlt
      rw [mem_shockGraph_iff] at hsg
      have hd := shock2_entropy_dissipation ha hEQ hm_dom (mem_stateDomain_iff.mp huR) hlt.le
      rw [← hsg.2] at hd
      exact mul_nonneg hd (hψ_nn _)
    · exact le_rfl

private lemma deriv_fst_eq' {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (p : ℝ × ℝ) :
    deriv (fun t ↦ φ (t, p.2)) p.1 = fderiv ℝ φ p (1, 0) :=
  ((hφ.differentiable one_ne_zero p).hasFDerivAt.comp_hasDerivAt p.1
    (((hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2)).congr_deriv (by simp))).deriv

private lemma deriv_snd_eq' {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (p : ℝ × ℝ) :
    deriv (fun x ↦ φ (p.1, x)) p.2 = fderiv ℝ φ p (0, 1) :=
  ((hφ.differentiable one_ne_zero p).hasFDerivAt.comp_hasDerivAt p.2
    (((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2)).congr_deriv (by simp))).deriv

private lemma integrable_div_mul_fderiv' {F : ℝ → ℝ} (hF_m : Measurable F) {C : ℝ}
    (hF_b : ∀ ξ, |F ξ| ≤ C) {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hcφ : HasCompactSupport φ) (v : ℝ × ℝ) :
    Integrable (fun p : ℝ × ℝ ↦ F (p.2 / p.1) * fderiv ℝ φ p v) volume := by
  obtain ⟨R, _, hR⟩ := hcφ.isCompact.isBounded.subset_closedBall_lt 0 (0 : ℝ × ℝ)
  have hd : Continuous fun p : ℝ × ℝ ↦ fderiv ℝ φ p v :=
    (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  obtain ⟨M, hM⟩ :=
    (isCompact_closedBall (0 : ℝ × ℝ) R).exists_bound_of_continuousOn hd.continuousOn
  have hf_m : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ F (p.2 / p.1) * fderiv ℝ φ p v)
      (volume.restrict (Metric.closedBall 0 R)) :=
    ((hF_m.comp (measurable_snd.div measurable_fst)).mul hd.measurable).aestronglyMeasurable
  refine ((integrable_indicator_iff measurableSet_closedBall).mpr
    (IntegrableOn.of_bound (isCompact_closedBall (0 : ℝ × ℝ) R).measure_lt_top hf_m
      (max C 0 * max M 0) (ae_restrict_of_forall_mem measurableSet_closedBall fun p hp ↦ ?_))).congr
    (Eventually.of_forall fun p ↦ ?_)
  · rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul ((hF_b _).trans (le_max_left _ _))
      ((hM p hp).trans (le_max_left _ _)) (abs_nonneg _) (le_max_right _ _)
  · by_cases hp : p ∈ Metric.closedBall (0 : ℝ × ℝ) R
    · simp [hp]
    · dsimp only
      rw [indicator_of_notMem hp,
        (notMem_tsupport_iff_eventuallyEq.mp fun hm ↦ hp (hR hm)).fderiv_eq]
      simp

/-- Smoothness and compact support of a self-similar spatial slice $s \mapsto \varphi(t, t s)$
for $t > 0$. -/
theorem comp_slice_contDiff_compact {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hcφ : HasCompactSupport φ) {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ 1 (fun s ↦ φ (t, t * s)) ∧ HasCompactSupport (fun s ↦ φ (t, t * s)) := by
  obtain ⟨R, _, hR⟩ := hcφ.isCompact.isBounded.subset_closedBall_lt 0 (0 : ℝ × ℝ)
  refine ⟨(hφ.comp (contDiff_const.prodMk (contDiff_const.mul contDiff_id))).of_le (by simp),
    .of_support_subset_isCompact (isCompact_Icc (a := -(|R| / t)) (b := |R| / t)) fun s hs ↦ ?_⟩
  by_contra hns
  have hlt : |R| / t < |s| := by by_contra hle; exact hns (abs_le.mp (not_lt.mp hle))
  have hnorm : R < ‖(t, t * s)‖ := calc
    R ≤ |R| := le_abs_self R
    _ = t * (|R| / t) := by field_simp [ht.ne']
    _ < t * |s| := mul_lt_mul_of_pos_left hlt ht
    _ = |t * s| := by rw [abs_mul, abs_of_pos ht]
    _ ≤ ‖(t, t * s)‖ := le_max_right _ _
  exact hs (notMem_tsupport_iff_eventuallyEq.mp
    (fun hm ↦ hnorm.not_ge (mem_closedBall_zero_iff.mp (hR hm)))).eq_of_nhds

/-- Distributional divergence identity for any bounded self-similar field $u(t, x) = F(x / t)$
whose strip integral concentrates at $\xi = 0$ with jump coefficient $c$. -/
theorem selfSimilar_weak_component_eq {F u₀ : ℝ → ℝ × ℝ} {a : ℝ} {E Q : ℝ × ℝ → ℝ}
    (hEQ : IsEntropyPair a E Q) (hF_m : Measurable F) (hF_dom : ∀ ξ, F ξ ∈ stateDomain)
    {M ρMin C₀ : ℝ} (hM : 0 < M) (hρMin : 0 < ρMin)
    (hbd : ∀ ξ, ρMin ≤ (F ξ).1 ∧ ‖F ξ‖ ≤ C₀)
    {uL uR : ℝ × ℝ} (hlt : ∀ ξ < -M, F ξ = uL) (hge : ∀ ξ ≥ M, F ξ = uR)
    (hu₀_lt : ∀ x < 0, u₀ x = uL) (hu₀_ge : ∀ x ≥ 0, u₀ x = uR)
    {u : ℝ → ℝ → ℝ × ℝ} (hu : ∀ t x, u t x = if t ≤ 0 then u₀ x else F (x / t))
    {c : ℝ}
    (hc : ∀ ψ : ℝ → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
      ∫ ξ : ℝ, ((Q (F ξ) - ξ * E (F ξ)) * deriv ψ ξ - E (F ξ) * ψ ξ) = c * ψ 0)
    {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcφ : HasCompactSupport φ) :
    (∫ p in Ici (0 : ℝ) ×ˢ (univ : Set ℝ),
        (E (u p.1 p.2) * deriv (fun t ↦ φ (t, p.2)) p.1 +
          Q (u p.1 p.2) * deriv (fun x ↦ φ (p.1, x)) p.2)) +
      (∫ x : ℝ, E (u₀ x) * φ (0, x)) = c * ∫ t in Ioi (0 : ℝ), φ (t, 0) := by
  have hEp := (isEntropyPair_def a E Q).mp hEQ
  obtain ⟨CE, _, hCE⟩ := exists_comp_bound_stateDomain hρMin hbd hEp.1.continuousOn
  obtain ⟨CQ, _, hCQ⟩ := exists_comp_bound_stateDomain hρMin hbd hEp.2.1.continuousOn
  set C := max CE CQ
  have hEm : Measurable (fun ξ ↦ E (F ξ)) :=
    measurable_comp_stateDomain hEp.1.continuousOn hF_m hF_dom
  have hQm : Measurable (fun ξ ↦ Q (F ξ)) :=
    measurable_comp_stateDomain hEp.2.1.continuousOn hF_m hF_dom
  have hEbd : ∀ ξ, |E (F ξ)| ≤ C := fun ξ ↦ (hCE ξ).trans (le_max_left _ _)
  have hQbd : ∀ ξ, |Q (F ξ)| ≤ C := fun ξ ↦ (hCQ ξ).trans (le_max_right _ _)
  obtain ⟨R, hRpos, hR⟩ := hcφ.isCompact.isBounded.subset_closedBall_lt 0 (0 : ℝ × ℝ)
  set T : ℝ := R + 1
  have hT_pos : 0 < T := by positivity
  have hφ_top : ∀ t ≥ T, ∀ x, φ (t, x) = 0 := fun t ht x ↦
    notMem_tsupport_iff_eventuallyEq.mp (fun hm ↦
      have h1 : ‖(t, x)‖ ≤ R := mem_closedBall_zero_iff.mp (hR hm)
      have h2 : t ≤ R := (le_abs_self t).trans ((le_max_left _ _).trans h1)
      by linarith) |>.eq_of_nhds
  have hstrip : ∀ ε ∈ Ioo (0 : ℝ) T,
      ∫ p in Ioo ε T ×ˢ (univ : Set ℝ),
          (E (F (p.2 / p.1)) * deriv (fun t ↦ φ (t, p.2)) p.1 +
            Q (F (p.2 / p.1)) * deriv (fun x ↦ φ (p.1, x)) p.2) =
        (∫ t in Ioo ε T, c * φ (t, 0)) - (∫ x : ℝ, E (F (x / ε)) * φ (ε, x)) := fun ε hε ↦ by
    have hEq := integral_strip_selfSimilar_eq hEm hQm ⟨C, hEbd, hQbd⟩ hε.1 hε.2
      (hφ.of_le (by simp)) hcφ
    have hinner : ∀ t ∈ Ioo ε T, ∫ ξ : ℝ,
        ((Q (F ξ) - ξ * E (F ξ)) * deriv (fun s ↦ φ (t, t * s)) ξ - E (F ξ) * φ (t, t * ξ)) =
        c * φ (t, 0) := fun t ht ↦ by
      obtain ⟨hψc, hψs⟩ := comp_slice_contDiff_compact hφ hcφ (hε.1.trans ht.1)
      simpa using hc (fun s ↦ φ (t, t * s)) hψc hψs
    rw [setIntegral_congr_fun measurableSet_Ioo (fun t ht ↦ hinner t ht)] at hEq
    have hT0 : ∀ ξ : ℝ, T * E (F ξ) * φ (T, T * ξ) = 0 := fun ξ ↦ by
      rw [hφ_top T le_rfl (T * ξ), mul_zero]
    simp_rw [hT0, zero_sub] at hEq
    have hc_mul := Measure.integral_comp_mul_left (fun x : ℝ ↦ E (F (x / ε)) * φ (ε, x)) ε
    rw [abs_of_pos (inv_pos.mpr hε.1), smul_eq_mul] at hc_mul
    have hc' : ∫ ξ : ℝ, -(ε * E (F ξ) * φ (ε, ε * ξ)) = -(∫ x : ℝ, E (F (x / ε)) * φ (ε, x)) := by
      have hmul := congrArg (ε * ·) hc_mul
      rw [← mul_assoc, mul_inv_cancel₀ hε.1.ne', one_mul] at hmul
      rw [integral_neg, ← hmul, ← integral_const_mul]
      refine congrArg Neg.neg (integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_))
      dsimp only; rw [mul_div_cancel_left₀ _ hε.1.ne']; ring
    rw [hEq, hc']; ring
  let I : ℝ × ℝ → ℝ := fun p ↦
    E (F (p.2 / p.1)) * deriv (fun t ↦ φ (t, p.2)) p.1 +
      Q (F (p.2 / p.1)) * deriv (fun x ↦ φ (p.1, x)) p.2
  have hI_int : Integrable I volume := by
    have hφ1 := hφ.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)
    simp_rw [I, deriv_fst_eq' hφ1, deriv_snd_eq' hφ1]
    exact (integrable_div_mul_fderiv' hEm hEbd hφ1 hcφ (1, 0)).add
      (integrable_div_mul_fderiv' hQm hQbd hφ1 hcφ (0, 1))
  have hLHS_lim : Tendsto (fun ε : ℝ ↦ ∫ p in Ioo ε T ×ˢ (univ : Set ℝ), I p) (𝓝[>] 0)
      (𝓝 (∫ p in Ici (0 : ℝ) ×ˢ (univ : Set ℝ), I p)) := by
    have hlim : Tendsto (fun ε : ℝ ↦
        ∫ p : ℝ × ℝ, (Ioo ε T ×ˢ (univ : Set ℝ)).indicator I p) (𝓝[>] 0)
        (𝓝 (∫ p : ℝ × ℝ, (Ici (0 : ℝ) ×ˢ (univ : Set ℝ)).indicator I p)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun p ↦ ‖I p‖)
        (Eventually.of_forall fun ε ↦
          hI_int.aestronglyMeasurable.indicator (measurableSet_Ioo.prod MeasurableSet.univ))
        (Eventually.of_forall fun ε ↦ Eventually.of_forall fun p ↦
          norm_indicator_le_norm_self I p)
        hI_int.norm ?_
      have h0T : volume (({(0 : ℝ), T} : Set ℝ) ×ˢ (univ : Set ℝ)) = 0 := by
        rw [Measure.volume_eq_prod, Measure.prod_prod,
          ((Set.finite_singleton _).insert _).measure_zero, zero_mul]
      filter_upwards [compl_mem_ae_iff.mpr h0T] with p hp
      by_cases hI : p ∈ Ici (0 : ℝ) ×ˢ (univ : Set ℝ)
      · have hp0 : 0 < p.1 := lt_of_le_of_ne hI.1 fun h ↦ hp ⟨Or.inl h.symm, mem_univ _⟩
        have hneT : p.1 ≠ T := fun h ↦ hp ⟨Or.inr h, mem_univ _⟩
        rcases lt_or_gt_of_ne hneT with hpT | hpT
        · have hev_m : ∀ᶠ ε in 𝓝[>] (0 : ℝ), p ∈ Ioo ε T ×ˢ (univ : Set ℝ) := by
            filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hp0)] with ε hε
            exact ⟨⟨Set.mem_Iio.mp hε, hpT⟩, mem_univ _⟩
          exact tendsto_const_nhds.congr' (hev_m.mono fun ε hε ↦ by
            simp [indicator_of_mem hI, indicator_of_mem hε])
        · have hev0 : φ =ᶠ[𝓝 p] 0 := notMem_tsupport_iff_eventuallyEq.mp fun hm ↦
            have h1 : ‖p‖ ≤ R := mem_closedBall_zero_iff.mp (hR hm)
            have h2 : p.1 ≤ R := (le_abs_self p.1).trans ((le_max_left _ _).trans h1)
            by linarith
          have hdt : deriv (fun t ↦ φ (t, p.2)) p.1 = 0 := by
            have h1 : (fun t ↦ φ (t, p.2)) =ᶠ[𝓝 p.1] 0 :=
              hev0.comp_tendsto (continuous_id.prodMk continuous_const).continuousAt
            exact h1.deriv_eq.trans (by simp)
          have hdx : deriv (fun x ↦ φ (p.1, x)) p.2 = 0 := by
            have h1 : (fun x ↦ φ (p.1, x)) =ᶠ[𝓝 p.2] 0 :=
              hev0.comp_tendsto (continuous_const.prodMk continuous_id).continuousAt
            exact h1.deriv_eq.trans (by simp)
          have hI0 : I p = 0 := by simp [I, hdt, hdx]
          exact tendsto_const_nhds.congr' (Eventually.of_forall fun ε ↦ by
            simp [indicator_of_mem hI, hI0, indicator_of_notMem (fun hm : p ∈ Ioo ε T ×ˢ univ ↦
              hpT.not_ge hm.1.2.le)])
      · have hp0 : p.1 < 0 := not_le.mp fun h ↦ hI ⟨h, mem_univ _⟩
        have hev_not : ∀ᶠ ε in 𝓝[>] (0 : ℝ), p ∉ Ioo ε T ×ˢ (univ : Set ℝ) := by
          filter_upwards [self_mem_nhdsWithin] with ε hε hm
          exact hp0.not_gt ((Set.mem_Ioi.mp hε).trans hm.1.1)
        exact tendsto_const_nhds.congr' (hev_not.mono fun ε hε ↦ by
          simp [indicator_of_notMem hI, indicator_of_notMem hε])
    rw [integral_indicator (measurableSet_Ici.prod MeasurableSet.univ)] at hlim
    exact hlim.congr fun ε ↦ integral_indicator (measurableSet_Ioo.prod MeasurableSet.univ)
  obtain ⟨Mφ, hMφ⟩ := (isCompact_closedBall (0 : ℝ × ℝ) R).exists_bound_of_continuousOn
    hφ.continuous.continuousOn
  have hφ_bd : ∀ q : ℝ × ℝ, |φ q| ≤ max Mφ 0 := fun q ↦ by
    by_cases hq : q ∈ Metric.closedBall (0 : ℝ × ℝ) R
    · exact (hMφ q hq).trans (le_max_left _ _)
    · have h0 : φ q = 0 := notMem_tsupport_iff_eventuallyEq.mp (fun hm ↦ hq (hR hm)) |>.eq_of_nhds
      rw [h0, abs_zero]; exact le_max_right _ _
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hEbd 0)
  let g_bd : ℝ → ℝ := (Icc (-R) R).indicator (fun _ ↦ C * max Mφ 0)
  have hg_int : Integrable g_bd volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const (hs := by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne))
  have hRHS_lim : Tendsto (fun ε : ℝ ↦ -(∫ x : ℝ, E (F (x / ε)) * φ (ε, x))) (𝓝[>] 0)
      (𝓝 (-(∫ x : ℝ, E (u₀ x) * φ (0, x)))) := by
    refine Tendsto.neg (tendsto_integral_filter_of_dominated_convergence g_bd ?_ ?_ hg_int ?_)
    · filter_upwards [self_mem_nhdsWithin] with ε _
      have hφm : Measurable fun x : ℝ ↦ φ (ε, x) :=
        (hφ.continuous.comp (continuous_const.prodMk continuous_id)).measurable
      exact ((hEm.comp (measurable_id.div_const ε)).mul hφm).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε _
      refine Eventually.of_forall fun x ↦ ?_
      rw [Real.norm_eq_abs, abs_mul]
      by_cases hx : x ∈ Icc (-R) R
      · dsimp [g_bd]; rw [indicator_of_mem hx]
        exact mul_le_mul (hEbd _) (hφ_bd _) (abs_nonneg _) hC0
      · have hnorm : R < ‖(ε, x)‖ := by
          rw [mem_Icc, not_and_or, not_le, not_le] at hx
          rcases hx with hxL | hxR
          · exact (by linarith : R < -x).trans_le ((neg_le_abs x).trans (le_max_right _ _))
          · exact hxR.trans_le ((le_abs_self x).trans (le_max_right _ _))
        have h0 : φ (ε, x) = 0 := notMem_tsupport_iff_eventuallyEq.mp
          (fun hm ↦ hnorm.not_ge (mem_closedBall_zero_iff.mp (hR hm))) |>.eq_of_nhds
        rw [h0, abs_zero, mul_zero]
        exact indicator_nonneg (fun _ _ ↦ by positivity) _
    · filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with x hx
      have hφ_lim : Tendsto (fun ε : ℝ ↦ φ (ε, x)) (𝓝[>] 0) (𝓝 (φ (0, x))) :=
        (hφ.continuous.comp (continuous_id.prodMk continuous_const)).continuousWithinAt
      have hev_S : ∀ᶠ ε in 𝓝[>] (0 : ℝ), F (x / ε) = u₀ x := by
        rcases lt_or_gt_of_ne hx with hxL | hxR
        · have hδ : 0 < (-x) / (M + 1) := div_pos (neg_pos.mpr hxL) (by positivity)
          filter_upwards [inter_mem self_mem_nhdsWithin
            (nhdsWithin_le_nhds (Iio_mem_nhds hδ))] with ε ⟨hε0, hεd⟩
          have hε_pos : 0 < ε := Set.mem_Ioi.mp hε0
          have hmul : ε * (M + 1) < -x := (lt_div_iff₀ (by positivity : 0 < M + 1)).mp hεd
          rw [hlt (x / ε) ((div_lt_iff₀ hε_pos).mpr (by linarith)), hu₀_lt x hxL]
        · have hδ : 0 < x / (M + 1) := div_pos hxR (by positivity)
          filter_upwards [inter_mem self_mem_nhdsWithin
            (nhdsWithin_le_nhds (Iio_mem_nhds hδ))] with ε ⟨hε0, hεd⟩
          have hε_pos : 0 < ε := Set.mem_Ioi.mp hε0
          have hmul : ε * (M + 1) < x := (lt_div_iff₀ (by positivity : 0 < M + 1)).mp hεd
          rw [hge (x / ε) ((le_div_iff₀ hε_pos).mpr (by linarith)), hu₀_ge x hxR.le]
      have hE_lim : Tendsto (fun ε : ℝ ↦ E (F (x / ε))) (𝓝[>] 0) (𝓝 (E (u₀ x))) :=
        tendsto_const_nhds.congr' (hev_S.mono fun ε hε ↦ congrArg E hε.symm)
      exact hE_lim.mul hφ_lim
  let g_t : ℝ → ℝ := (Icc 0 R).indicator (fun _ ↦ |c| * max Mφ 0)
  have hg_t_int : Integrable g_t volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const (hs := by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne))
  have hLine_lim : Tendsto (fun ε : ℝ ↦ ∫ t in Ioo ε T, c * φ (t, 0)) (𝓝[>] 0)
      (𝓝 (∫ t in Ioi (0 : ℝ), c * φ (t, 0))) := by
    have hφ0_c : Continuous fun t : ℝ ↦ c * φ (t, 0) :=
      continuous_const.mul (hφ.continuous.comp (continuous_id.prodMk continuous_const))
    have hlim : Tendsto (fun ε : ℝ ↦ ∫ t : ℝ, (Ioo ε T).indicator (fun s ↦ c * φ (s, 0)) t)
        (𝓝[>] 0) (𝓝 (∫ t : ℝ, (Ioi (0 : ℝ)).indicator (fun s ↦ c * φ (s, 0)) t)) := by
      refine tendsto_integral_filter_of_dominated_convergence g_t ?_ ?_ hg_t_int ?_
      · filter_upwards [self_mem_nhdsWithin] with ε _
        exact (hφ0_c.measurable.indicator measurableSet_Ioo).aestronglyMeasurable
      · filter_upwards [self_mem_nhdsWithin] with ε _
        refine Eventually.of_forall fun t ↦ ?_
        rw [Real.norm_eq_abs]
        by_cases ht_mem : t ∈ Ioo ε T
        · rw [indicator_of_mem ht_mem, abs_mul]
          by_cases htR : t ∈ Icc (0 : ℝ) R
          · dsimp [g_t]; rw [indicator_of_mem htR]
            exact mul_le_mul_of_nonneg_left (hφ_bd _) (abs_nonneg _)
          · rw [mem_Icc, not_and_or, not_le, not_le] at htR
            rcases htR with ht0 | htR
            · exact absurd ((Set.mem_Ioi.mp ‹_›).trans ht_mem.1) ht0.not_gt
            · have h0 : φ (t, 0) = 0 := notMem_tsupport_iff_eventuallyEq.mp (fun hm ↦ by
                have h1 : ‖(t, (0 : ℝ))‖ ≤ R := mem_closedBall_zero_iff.mp (hR hm)
                have h2 : t ≤ R := (le_abs_self t).trans ((le_max_left _ _).trans h1)
                linarith) |>.eq_of_nhds
              rw [h0, abs_zero, mul_zero]
              exact indicator_nonneg (fun _ _ ↦ by positivity) _
        · rw [indicator_of_notMem ht_mem, abs_zero]
          exact indicator_nonneg (fun _ _ ↦ by positivity) _
      · have h0T : volume ({(0 : ℝ), T} : Set ℝ) = 0 :=
          ((Set.finite_singleton _).insert _).measure_zero volume
        filter_upwards [compl_mem_ae_iff.mpr h0T] with t ht
        rcases lt_or_gt_of_ne (fun h ↦ ht (Or.inl h)) with ht0 | ht0
        · have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), t ∉ Ioo ε T := by
            filter_upwards [self_mem_nhdsWithin] with ε hε hm
            exact ht0.not_gt ((Set.mem_Ioi.mp hε).trans hm.1)
          exact tendsto_const_nhds.congr' (hev.mono fun ε hε ↦ by
            simp [indicator_of_notMem (Set.mem_Ioi.not.mpr ht0.not_gt), indicator_of_notMem hε])
        · rcases lt_or_gt_of_ne (fun h ↦ ht (Or.inr h)) with htT | htT
          · have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), t ∈ Ioo ε T := by
              filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds ht0)] with ε hε
              exact ⟨Set.mem_Iio.mp hε, htT⟩
            exact tendsto_const_nhds.congr' (hev.mono fun ε hε ↦ by
              simp [indicator_of_mem (Set.mem_Ioi.mpr ht0), indicator_of_mem hε])
          · have h0 : φ (t, 0) = 0 := hφ_top t htT.le 0
            exact tendsto_const_nhds.congr' (Eventually.of_forall fun ε ↦ by
              simp [indicator_of_mem (Set.mem_Ioi.mpr ht0), h0,
                indicator_of_notMem (fun hm : t ∈ Ioo ε T ↦ htT.not_ge hm.2.le)])
    rw [integral_indicator measurableSet_Ioi] at hlim
    exact hlim.congr fun ε ↦ integral_indicator measurableSet_Ioo
  have hev_strip : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∫ p in Ioo ε T ×ˢ (univ : Set ℝ), I p =
        (∫ t in Ioo ε T, c * φ (t, 0)) - (∫ x : ℝ, E (F (x / ε)) * φ (ε, x)) :=
    eventually_of_mem (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hT_pos)))
      fun ε hε ↦ hstrip ε hε
  have hLHS_eq : ∫ p in Ici (0 : ℝ) ×ˢ (univ : Set ℝ), I p =
      (∫ t in Ioi (0 : ℝ), c * φ (t, 0)) - (∫ x : ℝ, E (u₀ x) * φ (0, x)) := by
    refine tendsto_nhds_unique (hLHS_lim.congr' hev_strip) ?_
    simpa [sub_eq_add_neg] using hLine_lim.add hRHS_lim
  have hz0 : volume ({(0 : ℝ)} ×ˢ (univ : Set ℝ)) = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, measure_singleton, zero_mul]
  have hcongr : ∫ p in Ici (0 : ℝ) ×ˢ (univ : Set ℝ),
      (E (u p.1 p.2) * deriv (fun t ↦ φ (t, p.2)) p.1 +
        Q (u p.1 p.2) * deriv (fun x ↦ φ (p.1, x)) p.2) =
      ∫ p in Ici (0 : ℝ) ×ˢ (univ : Set ℝ), I p := by
    refine setIntegral_congr_ae (measurableSet_Ici.prod MeasurableSet.univ) ?_
    filter_upwards [compl_mem_ae_iff.mpr hz0] with p hp hmem
    have hp0 : 0 < p.1 := lt_of_le_of_ne hmem.1 fun h ↦ hp ⟨h.symm, mem_univ _⟩
    dsimp [I]; rw [hu p.1 p.2, ite_eq_right hp0.not_ge]
  rw [hcongr, hLHS_eq, sub_add_cancel, integral_const_mul]

private lemma standardRiemannEvolution_weak_component {a : ℝ} (ha : 0 < a) {uL uR : ℝ × ℝ}
    (huL : uL ∈ stateDomain) (huR : uR ∈ stateDomain) {E Q : ℝ × ℝ → ℝ}
    (hEQ : IsEntropyPair a E Q)
    (hRH : (E = Prod.fst ∧ Q = Prod.snd) ∨ (E = Prod.snd ∧ Q = dynamicPressure a))
    {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcφ : HasCompactSupport φ) :
    let u := standardRiemannEvolution a uL uR
    let u₀ := riemannInitialDatum uL uR
    (∫ p in Ici (0 : ℝ) ×ˢ (univ : Set ℝ),
        (E (u p.1 p.2) * deriv (fun t ↦ φ (t, p.2)) p.1 +
          Q (u p.1 p.2) * deriv (fun x ↦ φ (p.1, x)) p.2)) +
      (∫ x : ℝ, E (u₀ x) * φ (0, x)) = 0 := by
  obtain ⟨ρMin, hρMin, _, _, hbd⟩ := exists_rho_norm_bounds_standardRiemannSolver ha huL huR
  obtain ⟨M, hM, hlt, hge⟩ := exists_bound_standardRiemannSolver_const ha huL huR
  simpa using selfSimilar_weak_component_eq hEQ (measurable_standardRiemannSolver a uL uR)
    (standardRiemannSolver_mem_stateDomain ha huL huR) hM hρMin hbd hlt hge
    (fun _ hx ↦ riemannInitialDatum_of_lt hx) (fun _ hx ↦ riemannInitialDatum_of_nonneg hx)
    (standardRiemannEvolution_def a uL uR) (c := 0)
    (fun ψ hψ hcψ ↦ by
      simpa using standardRiemannSolver_strip_rhs_eq_zero ha huL huR hEQ hψ hcψ hRH)
    hφ hcφ

/-- Every self-similar standard Riemann evolution $(t, x) \mapsto
\mathcal{RS}_{\mathrm{s}}[u_\ell, u_r](x / t)$ is a distributional weak solution of the
isothermal Euler Cauchy problem in $[0, +\infty) \times \mathbb{R}$. -/
theorem isWeakSolution_standardRiemannEvolution {a : ℝ} (ha : 0 < a)
    {uL uR : ℝ × ℝ} (huL : uL ∈ stateDomain) (huR : uR ∈ stateDomain) :
    IsWeakSolution a (riemannInitialDatum uL uR) (standardRiemannEvolution a uL uR) := by
  rw [isWeakSolution_def]
  refine ⟨isContinuousBVLocTrajectory_standardRiemannEvolution ha huL huR,
    fun x ↦ by rw [standardRiemannEvolution_def, ite_eq_left le_rfl],
    fun φ hφ hcφ ↦ ⟨?_, ?_⟩⟩
  · simpa using standardRiemannEvolution_weak_component ha huL huR (isEntropyPair_mass a)
      (Or.inl ⟨rfl, rfl⟩) hφ hcφ
  · simpa using standardRiemannEvolution_weak_component ha huL huR (isEntropyPair_momentum a)
      (Or.inr ⟨rfl, rfl⟩) hφ hcφ

/-- Every self-similar standard Riemann evolution $(t, x) \mapsto
\mathcal{RS}_{\mathrm{s}}[u_\ell, u_r](x / t)$ is an entropy solution of the isothermal Euler
Cauchy problem in $[0, +\infty) \times \mathbb{R}$. -/
theorem isEntropySolution_standardRiemannEvolution {a : ℝ} (ha : 0 < a)
    {uL uR : ℝ × ℝ} (huL : uL ∈ stateDomain) (huR : uR ∈ stateDomain) :
    IsEntropySolution a (riemannInitialDatum uL uR) (standardRiemannEvolution a uL uR) := by
  rw [isEntropySolution_def]
  refine ⟨isWeakSolution_standardRiemannEvolution ha huL huR,
    fun E Q hEQ φ hφ hcφ hsupp hnn ↦ ?_⟩
  set S := standardRiemannSolver a uL uR
  obtain ⟨ρMin, hρMin, _, _, hbd⟩ := exists_rho_norm_bounds_standardRiemannSolver ha huL huR
  have hEp := (isEntropyPair_def a E Q).mp ((isConvexEntropyPair_iff a E Q).mp hEQ).1
  have hSm := measurable_standardRiemannSolver a uL uR
  have hSdom := standardRiemannSolver_mem_stateDomain ha huL huR
  obtain ⟨CE, _, hCE⟩ := exists_comp_bound_stateDomain hρMin hbd hEp.1.continuousOn
  obtain ⟨CQ, _, hCQ⟩ := exists_comp_bound_stateDomain hρMin hbd hEp.2.1.continuousOn
  set C := max CE CQ
  have hEm : Measurable (fun ξ ↦ E (S ξ)) :=
    measurable_comp_stateDomain hEp.1.continuousOn hSm hSdom
  have hQm : Measurable (fun ξ ↦ Q (S ξ)) :=
    measurable_comp_stateDomain hEp.2.1.continuousOn hSm hSdom
  have hEbd : ∀ ξ, |E (S ξ)| ≤ C := fun ξ ↦ (hCE ξ).trans (le_max_left _ _)
  have hQbd : ∀ ξ, |Q (S ξ)| ≤ C := fun ξ ↦ (hCQ ξ).trans (le_max_right _ _)
  let I : ℝ × ℝ → ℝ := fun p ↦
    E (S (p.2 / p.1)) * deriv (fun t ↦ φ (t, p.2)) p.1 +
      Q (S (p.2 / p.1)) * deriv (fun x ↦ φ (p.1, x)) p.2
  have hI_int : Integrable I volume := by
    have hφ1 := hφ.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)
    simp_rw [I, deriv_fst_eq' hφ1, deriv_snd_eq' hφ1]
    exact (integrable_div_mul_fderiv' hEm hEbd hφ1 hcφ (1, 0)).add
      (integrable_div_mul_fderiv' hQm hQbd hφ1 hcφ (0, 1))
  have hcongr_pos : Set.EqOn (fun p : ℝ × ℝ ↦
      E (standardRiemannEvolution a uL uR p.1 p.2) * deriv (fun t ↦ φ (t, p.2)) p.1 +
        Q (standardRiemannEvolution a uL uR p.1 p.2) * deriv (fun x ↦ φ (p.1, x)) p.2)
      I (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) := fun p hp ↦ by
    dsimp [I]
    rw [standardRiemannEvolution_def, ite_eq_right (Set.mem_Ioi.mp hp.1).not_ge]
  refine ⟨hI_int.integrableOn.congr_fun hcongr_pos.symm (measurableSet_Ioi.prod MeasurableSet.univ),
    ?_⟩
  rw [setIntegral_congr_fun (measurableSet_Ioi.prod MeasurableSet.univ) hcongr_pos]
  by_cases hne : (tsupport φ).Nonempty
  · obtain ⟨p_min, hp_min_mem, hp_min⟩ := hcφ.isCompact.exists_isMinOn hne continuousOn_fst
    obtain ⟨R, _, hR⟩ := hcφ.isCompact.isBounded.subset_closedBall_lt 0 (0 : ℝ × ℝ)
    have hp_pos : 0 < p_min.1 := (hsupp hp_min_mem).1
    set ε : ℝ := p_min.1 / 2
    set T : ℝ := R + 1
    have hε_pos : 0 < ε := half_pos hp_pos
    have hεT : ε < T := by
      have hpR : p_min.1 ≤ R :=
        (le_abs_self p_min.1).trans ((le_max_left _ _).trans (mem_closedBall_zero_iff.mp
          (hR hp_min_mem)))
      dsimp [ε, T]; linarith
    have hsupp_box : ∀ {p : ℝ × ℝ}, p ∈ tsupport φ → p.1 ∈ Ioo ε T := fun {p} hp ↦ by
      have h1 : p_min.1 ≤ p.1 := hp_min hp
      have h2 : p.1 ≤ R := (le_abs_self p.1).trans ((le_max_left _ _).trans
        (mem_closedBall_zero_iff.mp (hR hp)))
      exact ⟨by dsimp [ε]; linarith, by dsimp [T]; linarith⟩
    have hI0_compl : ∀ p ∉ Ioo ε T ×ˢ (univ : Set ℝ), I p = 0 := fun p hp ↦ by
      have hev0 : φ =ᶠ[𝓝 p] 0 := notMem_tsupport_iff_eventuallyEq.mp
        fun hm ↦ hp ⟨hsupp_box hm, mem_univ _⟩
      have hdt : deriv (fun t ↦ φ (t, p.2)) p.1 = 0 :=
        (hev0.comp_tendsto (continuous_id.prodMk continuous_const).continuousAt).deriv_eq.trans
          (by simp)
      have hdx : deriv (fun x ↦ φ (p.1, x)) p.2 = 0 :=
        (hev0.comp_tendsto (continuous_const.prodMk continuous_id).continuousAt).deriv_eq.trans
          (by simp)
      simp [I, hdt, hdx]
    have hsub : Ioo ε T ×ˢ (univ : Set ℝ) ⊆ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) :=
      prod_mono_left fun _ ht ↦ hε_pos.trans ht.1
    have hint_eq : ∫ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), I p =
        ∫ p in Ioo ε T ×ˢ (univ : Set ℝ), I p :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp ↦
        hI0_compl p fun hm ↦ hp (hsub hm)).trans
        (setIntegral_eq_integral_of_forall_compl_eq_zero hI0_compl).symm
    rw [hint_eq]
    have hEq := integral_strip_selfSimilar_eq hEm hQm ⟨C, hEbd, hQbd⟩ hε_pos hεT
      (hφ.of_le (by simp)) hcφ
    have hφ0_bdry : ∀ t ∉ Ioo ε T, ∀ x, φ (t, x) = 0 := fun t ht x ↦
      notMem_tsupport_iff_eventuallyEq.mp (fun hm ↦ ht (hsupp_box hm)) |>.eq_of_nhds
    have hbdry0 : ∀ ξ : ℝ,
        T * E (S ξ) * φ (T, T * ξ) - ε * E (S ξ) * φ (ε, ε * ξ) = 0 := fun ξ ↦ by
      rw [hφ0_bdry T (fun h ↦ lt_irrefl T h.2) (T * ξ),
        hφ0_bdry ε (fun h ↦ lt_irrefl ε h.1) (ε * ξ), mul_zero, mul_zero, sub_zero]
    simp_rw [hbdry0, integral_zero, zero_add] at hEq
    rw [hEq]
    refine setIntegral_nonneg measurableSet_Ioo fun t ht ↦ ?_
    obtain ⟨hψc, hψs⟩ := comp_slice_contDiff_compact hφ hcφ (hε_pos.trans ht.1)
    exact standardRiemannSolver_strip_rhs_nonneg ha huL huR hEQ hψc hψs fun ξ ↦ hnn _
  · have hφ0 : φ = 0 := funext fun p ↦ (notMem_tsupport_iff_eventuallyEq.mp
      (by simp [Set.not_nonempty_iff_eq_empty.mp hne])).eq_of_nhds
    have hI0 : ∀ p, I p = 0 := fun p ↦ by simp [I, hφ0]
    simp [hI0]

end Papers.arxiv_2610_18242

end
