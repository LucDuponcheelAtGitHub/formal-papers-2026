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

public import Papers.arxiv_2610_18242.RiemannEntropy
public import TauCeti.Topology.EMetricSpace.BoundedVariation

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Coupled Riemann Solver, Global c-Solutions, and Coherence

Wave decomposition, BV regularity, spatial traces, distributional mass/momentum balances,
global c-solution verification, and coherence fixed-point characterizations for coupling
functions $C$ and coupled Riemann solvers $\mathcal{RS}_{\mathrm{c}}$ (`arXiv:2610.18242v1`,
Section 3.2: Remark 3.4(i) and Definition 3.5), formalized under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2610.18242».isCouplingFunction_props`, `cRiemannSolver_fst_eq_add_sub`,
  `boundedVariationOn_cRiemannSolver`, `cRiemannSolver_continuousOn_compl`,
  `tendsto_cRiemannSolver_traces`, `isContinuousBVLocTrajectory_cRiemannFluidEvolution`.
* `Papers.«arxiv-2610.18242».cRiemannSolver_entropy_integral`,
  `cRiemannFluidEvolution_weak_mass`, `cRiemannFluidEvolution_weak_momentum_eq`,
  `cRiemannFluidEvolution_not_isWeakSolution_of_pressure_ne`,
  `isGlobalCSolution_cRiemannEvolution`.
* `Papers.«arxiv-2610.18242».isCoherentAt_iff_fixedPoint`,
  `cRiemannSolver_eq_step_of_isCoherentAt`, `isCoherentCSolution_cRiemannEvolution_iff`.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_18242

open MeasureTheory Set Filter Topology TopologicalSpace
open scoped ContDiff

/-! ### Section 1: Coupling Properties, Wave Decomposition, Regularity, and Traces -/

/-- Unpacked trace memberships, momentum conservation, and closed-valve no-flow conditions for
any coupling function satisfying `IsCouplingFunction a C`. -/
theorem isCouplingFunction_props {a : ℝ}
    {C : (ℝ × ℝ) × (ℝ × ℝ) × ℝ → (ℝ × ℝ) × (ℝ × ℝ) × ℝ} (hC : IsCouplingFunction a C)
    {uL uR : ℝ × ℝ} (huL : uL ∈ stateDomain) (huR : uR ∈ stateDomain)
    {h₀ : ℝ} (hh₀ : h₀ ∈ valveModes) :
    (C (uL, uR, h₀)).1 ∈ gammaMinus a uL ∧ (C (uL, uR, h₀)).1 ∈ stateDomain ∧
      (C (uL, uR, h₀)).2.1 ∈ gammaPlus a uR ∧ (C (uL, uR, h₀)).2.1 ∈ stateDomain ∧
      (C (uL, uR, h₀)).1.2 = (C (uL, uR, h₀)).2.1.2 ∧
      (C (uL, uR, h₀)).1.2 ∈ Icc 0 (demandFlow a uL) ∧
      (C (uL, uR, h₀)).2.2 ∈ valveModes ∧
      ((C (uL, uR, h₀)).2.2 = 0 → (C (uL, uR, h₀)).1.2 = 0) := by
  obtain ⟨ρcMinus, ρcPlus, qcZero, hc, hspec⟩ := (isCouplingFunction_def a C).mp hC
  obtain ⟨hmPos, hpPos, hMode, hEq, hmGam, hqc, hpGam, hClosed⟩ :=
    hspec uL huL uR huR h₀ hh₀
  rw [hEq]
  exact ⟨hmGam, mem_stateDomain_iff.mpr hmPos, hpGam, mem_stateDomain_iff.mpr hpPos, rfl, hqc,
    hMode, hClosed⟩

/-- Exact pointwise decomposition of the fluid component of `cRiemannSolver` as the sum of left
and right standard Riemann solvers minus the central stationary jump at $\xi = 0$. -/
theorem cRiemannSolver_fst_eq_add_sub {a : ℝ} (ha : 0 < a)
    {C : (ℝ × ℝ) × (ℝ × ℝ) × ℝ → (ℝ × ℝ) × (ℝ × ℝ) × ℝ} (hC : IsCouplingFunction a C)
    {uL uR : ℝ × ℝ} (huL : uL ∈ stateDomain) (huR : uR ∈ stateDomain)
    {h₀ : ℝ} (hh₀ : h₀ ∈ valveModes) (ξ : ℝ) :
    let ucMinus := (C (uL, uR, h₀)).1
    let ucPlus := (C (uL, uR, h₀)).2.1
    (cRiemannSolver a C uL uR h₀ ξ).1 =
      standardRiemannSolver a uL ucMinus ξ + standardRiemannSolver a ucPlus uR ξ -
        (if ξ < 0 then ucPlus else ucMinus) := by
  dsimp only
  obtain ⟨hmGam, _, hpGam, _, _⟩ := isCouplingFunction_props hC huL huR hh₀
  have hSL := (standardRiemannSolver_leftTrace_of_mem_gammaMinus ha huL hmGam).2
  have hSR := (standardRiemannSolver_rightTrace_of_mem_gammaPlus ha huR hpGam).2
  by_cases hξ : ξ < 0
  · rw [cRiemannSolver_of_lt hξ, hSR ξ hξ]; simp [hξ]
  · have hge : 0 ≤ ξ := not_lt.mp hξ
    rw [cRiemannSolver_of_nonneg hge, hSL ξ hge]; simp [hξ]

/-- Measurability of the fluid profile of `cRiemannSolver`. -/
theorem cRiemannSolver_fst_measurable (a : ℝ)
    (C : (ℝ × ℝ) × (ℝ × ℝ) × ℝ → (ℝ × ℝ) × (ℝ × ℝ) × ℝ) (uL uR : ℝ × ℝ) (h₀ : ℝ) :
    Measurable fun ξ ↦ (cRiemannSolver a C uL uR h₀ ξ).1 := by
  have heq : (fun ξ ↦ (cRiemannSolver a C uL uR h₀ ξ).1) = fun ξ ↦
      if ξ < 0 then standardRiemannSolver a uL (C (uL, uR, h₀)).1 ξ
      else standardRiemannSolver a (C (uL, uR, h₀)).2.1 uR ξ := by
    funext ξ; rw [cRiemannSolver_def]; split_ifs <;> rfl
  rw [heq]
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const)
    (measurable_standardRiemannSolver a uL _) (measurable_standardRiemannSolver a _ uR)

/-- Every value of the fluid profile of `cRiemannSolver` lies in $\Omega$. -/
theorem cRiemannSolver_fst_mem_stateDomain {a : ℝ} (ha : 0 < a)
    {C : (ℝ × ℝ) × (ℝ × ℝ) × ℝ → (ℝ × ℝ) × (ℝ × ℝ) × ℝ} (hC : IsCouplingFunction a C)
    {uL uR : ℝ × ℝ} (huL : uL ∈ stateDomain) (huR : uR ∈ stateDomain)
    {h₀ : ℝ} (hh₀ : h₀ ∈ valveModes) (ξ : ℝ) :
    (cRiemannSolver a C uL uR h₀ ξ).1 ∈ stateDomain := by
  obtain ⟨_, hmDom, _, hpDom, _⟩ := isCouplingFunction_props hC huL huR hh₀
  by_cases hξ : ξ < 0
  · rw [cRiemannSolver_of_lt hξ]; exact standardRiemannSolver_mem_stateDomain ha huL hmDom ξ
  · rw [cRiemannSolver_of_nonneg (not_lt.mp hξ)]
    exact standardRiemannSolver_mem_stateDomain ha hpDom huR ξ

/-- Positive lower density bound and uniform norm bound for `cRiemannSolver`. -/
theorem exists_rho_norm_bounds_cRiemannSolver {a : ℝ} (ha : 0 < a)
    {C : (ℝ × ℝ) × (ℝ × ℝ) × ℝ → (ℝ × ℝ) × (ℝ × ℝ) × ℝ} (hC : IsCouplingFunction a C)
    {uL uR : ℝ × ℝ} (huL : uL ∈ stateDomain) (huR : uR ∈ stateDomain)
    {h₀ : ℝ} (hh₀ : h₀ ∈ valveModes) :
    ∃ ρMin > 0, ∃ B > 0, ∀ ξ,
      ρMin ≤ (cRiemannSolver a C uL uR h₀ ξ).1.1 ∧
        ‖(cRiemannSolver a C uL uR h₀ ξ).1‖ ≤ B := by
  obtain ⟨_, hmDom, _, hpDom, _⟩ := isCouplingFunction_props hC huL huR hh₀
  obtain ⟨ρL, hρL, BL, hBL, hbdL⟩ := exists_rho_norm_bounds_standardRiemannSolver ha huL hmDom
  obtain ⟨ρR, hρR, BR, hBR, hbdR⟩ := exists_rho_norm_bounds_standardRiemannSolver ha hpDom huR
  refine ⟨min ρL ρR, lt_min hρL hρR, max BL BR, lt_max_of_lt_left hBL, fun ξ ↦ ?_⟩
  by_cases hξ : ξ < 0
  · rw [cRiemannSolver_of_lt hξ]
    exact ⟨(min_le_left _ _).trans (hbdL ξ).1, (hbdL ξ).2.trans (le_max_left _ _)⟩
  · rw [cRiemannSolver_of_nonneg (not_lt.mp hξ)]
    exact ⟨(min_le_right _ _).trans (hbdR ξ).1, (hbdR ξ).2.trans (le_max_right _ _)⟩

/-- Uniform norm bounds for `cRiemannSolver` and its Euler flux. -/
theorem exists_eulerFlux_bound_cRiemannSolver {a : ℝ} (ha : 0 < a)
    {C : (ℝ × ℝ) × (ℝ × ℝ) × ℝ → (ℝ × ℝ) × (ℝ × ℝ) × ℝ} (hC : IsCouplingFunction a C)
    {uL uR : ℝ × ℝ} (huL : uL ∈ stateDomain) (huR : uR ∈ stateDomain)
    {h₀ : ℝ} (hh₀ : h₀ ∈ valveModes) :
    ∃ B > 0, (∀ ξ, ‖(cRiemannSolver a C uL uR h₀ ξ).1‖ ≤ B) ∧
      (∀ ξ, ‖eulerFlux a (cRiemannSolver a C uL uR h₀ ξ).1‖ ≤ B) := by
  obtain ⟨_, hmDom, _, hpDom, _⟩ := isCouplingFunction_props hC huL huR hh₀
  obtain ⟨BL, hBL, hbdLu, hbdLf⟩ := exists_eulerFlux_bound_standardRiemannSolver ha huL hmDom
  obtain ⟨BR, _, hbdRu, hbdRf⟩ := exists_eulerFlux_bound_standardRiemannSolver ha hpDom huR
  refine ⟨max BL BR, lt_max_of_lt_left hBL, fun ξ ↦ ?_, fun ξ ↦ ?_⟩
  · by_cases hξ : ξ < 0
    · rw [cRiemannSolver_of_lt hξ]; exact (hbdLu ξ).trans (le_max_left _ _)
    · rw [cRiemannSolver_of_nonneg (not_lt.mp hξ)]; exact (hbdRu ξ).trans (le_max_right _ _)
  · by_cases hξ : ξ < 0
    · rw [cRiemannSolver_of_lt hξ]; exact (hbdLf ξ).trans (le_max_left _ _)
    · rw [cRiemannSolver_of_nonneg (not_lt.mp hξ)]; exact (hbdRf ξ).trans (le_max_right _ _)

/-- Outside a bounded interval `[-M, M]`, the fluid component of `cRiemannSolver` equals `uL` or
`uR`. -/
theorem exists_bound_cRiemannSolver_const {a : ℝ} (ha : 0 < a)
    {C : (ℝ × ℝ) × (ℝ × ℝ) × ℝ → (ℝ × ℝ) × (ℝ × ℝ) × ℝ} (hC : IsCouplingFunction a C)
    {uL uR : ℝ × ℝ} (huL : uL ∈ stateDomain) (huR : uR ∈ stateDomain)
    {h₀ : ℝ} (hh₀ : h₀ ∈ valveModes) :
    ∃ M > 0, (∀ ξ < -M, (cRiemannSolver a C uL uR h₀ ξ).1 = uL) ∧
      (∀ ξ ≥ M, (cRiemannSolver a C uL uR h₀ ξ).1 = uR) := by
  obtain ⟨_, hmDom, _, hpDom, _⟩ := isCouplingFunction_props hC huL huR hh₀
  obtain ⟨ML, hML, hltL, _⟩ := exists_bound_standardRiemannSolver_const ha huL hmDom
  obtain ⟨MR, hMR, _, hgeR⟩ := exists_bound_standardRiemannSolver_const ha hpDom huR
  refine ⟨max ML MR, lt_max_of_lt_left hML, fun ξ hξ ↦ ?_, fun ξ hξ ↦ ?_⟩
  · have hltM : ξ < -ML := hξ.trans_le (neg_le_neg (le_max_left _ _))
    rw [cRiemannSolver_of_lt (hltM.trans (neg_lt_zero.mpr hML))]; exact hltL ξ hltM
  · have hgeM : MR ≤ ξ := (le_max_right ML MR).trans hξ
    rw [cRiemannSolver_of_nonneg (hMR.le.trans hgeM)]; exact hgeR ξ hgeM

private lemma boundedVariationOn_step (c : ℝ) (u₁ u₂ : ℝ × ℝ) :
    BoundedVariationOn (fun x ↦ if x < c then u₁ else u₂) univ := by
  let φ : ℝ → ℝ := fun x ↦ if x < c then 0 else 1
  let g : ℝ → ℝ × ℝ := fun t ↦ if t < 1 then u₁ else u₂
  rw [BoundedVariationOn, show (fun x ↦ if x < c then u₁ else u₂) = g ∘ φ from
    funext fun x ↦ by dsimp [g, φ]; by_cases h : x < c <;> simp [h]]
  exact ne_top_of_le_ne_top (edist_ne_top (g 0) (g 1)) ((eVariationOn.comp_le_of_monotoneOn g φ
    (fun _ _ _ _ _ ↦ by dsimp [φ]; split_ifs <;> linarith)
    (fun _ _ ↦ by dsimp [φ]; split_ifs <;> simp)).trans_eq (eVariationOn.pair g 0 1))

/-- Global bounded variation of the fluid component of `cRiemannSolver` on $\mathbb{R}$. -/
theorem boundedVariationOn_cRiemannSolver {a : ℝ} (ha : 0 < a)
    {C : (ℝ × ℝ) × (ℝ × ℝ) × ℝ → (ℝ × ℝ) × (ℝ × ℝ) × ℝ} (hC : IsCouplingFunction a C)
    {uL uR : ℝ × ℝ} (huL : uL ∈ stateDomain) (huR : uR ∈ stateDomain)
    {h₀ : ℝ} (hh₀ : h₀ ∈ valveModes) :
    BoundedVariationOn (fun ξ ↦ (cRiemannSolver a C uL uR h₀ ξ).1) univ := by
  obtain ⟨_, hmDom, _, hpDom, _⟩ := isCouplingFunction_props hC huL huR hh₀
  set ucMinus := (C (uL, uR, h₀)).1
  set ucPlus := (C (uL, uR, h₀)).2.1
  exact (((boundedVariationOn_standardRiemannSolver ha huL hmDom).add
    (boundedVariationOn_standardRiemannSolver ha hpDom huR)).sub
    (boundedVariationOn_step 0 ucPlus ucMinus)).congr
    fun ξ _ ↦ (cRiemannSolver_fst_eq_add_sub ha hC huL huR hh₀ ξ).symm

private lemma continuousOn_standardRiemannSolver_compl_of_mem_gammaPlus {a : ℝ} (ha : 0 < a)
    {ucPlus uR : ℝ × ℝ} (hpDom : ucPlus ∈ stateDomain) (huR : uR ∈ stateDomain)
    (hpGam : ucPlus ∈ gammaPlus a uR) :
    ContinuousOn (standardRiemannSolver a ucPlus uR)
      ({shockSpeed a 2 (laxIntersectionState a ucPlus uR) uR.1, 0}ᶜ) := by
  intro ξ hξ
  simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hξ
  refine ContinuousWithinAt.mono (ContinuousAt.continuousWithinAt ?_) (subset_univ _)
  by_cases h1 : ξ = shockSpeed a 1 ucPlus (laxIntersectionState a ucPlus uR).1
  · rcases lt_or_gt_of_ne hξ.2 with hlt | hgt
    · have hconst := (standardRiemannSolver_rightTrace_of_mem_gammaPlus ha huR hpGam).2
      exact continuousAt_const.congr
        (eventually_of_mem (Iio_mem_nhds hlt) fun y hy ↦ (hconst y hy).symm)
    · rw [gammaPlus_def, mem_sep_iff] at hpGam
      rcases hpGam.2 with ⟨hIcc, hbl⟩ | ⟨hsonic, hq⟩
      · have hmid := (gammaPlus_wave_structure ha hpDom huR).1 hIcc hbl
        have hvel := ((prop_loathe_iff ha huR hpDom).mpr
          (by rw [gammaPlus_def, mem_sep_iff]; exact ⟨hpDom, Or.inl ⟨hIcc, hbl⟩⟩)).2
        have hsh_le : shockSpeed a 1 ucPlus (laxIntersectionState a ucPlus uR).1 ≤ 0 := by
          rw [hmid.1, shockSpeed_def, pow_one, div_self (mem_stateDomain_iff.mp hpDom).ne',
            Real.sqrt_one, neg_one_mul, mul_one]; linarith [hvel.2]
        exact absurd hgt (h1 ▸ hsh_le).not_gt
      · have hw := (gammaPlus_wave_structure ha hpDom huR).2.1 hsonic hq
        set m := laxIntersectionState a ucPlus uR
        have hm_pos : 0 < m.1 := mem_stateDomain_iff.mp
          (laxIntersectionState_mem_stateDomain ha hpDom huR)
        have hp_pos : 0 < ucPlus.1 := mem_stateDomain_iff.mp hpDom
        have hvel : velocity ucPlus = a := by
          rw [velocity_def, hq, mul_div_cancel_right₀ _ hp_pos.ne']
        have hcs_zero : charSpeed a 1 ucPlus = 0 := by rw [charSpeed_one, hvel, sub_self]
        have hm_fl := (mem_forwardLaxGraph_iff _ _ _ _).mp
          (laxIntersectionState_mem_forwardLaxGraph ha hpDom huR)
        have hm1 : (laxIntersectionState a ucPlus uR).1 ≤ ucPlus.1 := by
          rw [laxIntersectionState_fst]; exact hw.2.1.le
        have hm1_lt : m.1 < ucPlus.1 := by
          dsimp only [m]; rw [laxIntersectionState_fst]; exact hw.2.1
        rw [forwardLaxCurve_one] at hm_fl
        simp only [hm1, ↓reduceIte, rarefactionCurve_def, pow_one, hvel] at hm_fl
        let r : ℝ := Real.sqrt (m.1 / ucPlus.1)
        have hr_pos : 0 < r := Real.sqrt_pos.mpr (div_pos hm_pos hp_pos)
        have hm2 : m.2 = (a + -1 * a * Real.log (m.1 / ucPlus.1)) * m.1 := hm_fl.2
        have hcs_mid : charSpeed a 1 m = -2 * a * Real.log r := by
          have hr2 : m.1 / ucPlus.1 = r ^ 2 := by
            dsimp [r]; rw [Real.sq_sqrt (div_pos hm_pos hp_pos).le]
          rw [charSpeed_one, velocity_def, hm2, mul_div_cancel_right₀ _ hm_pos.ne', hr2,
            Real.log_pow]
          push_cast; ring
        have hsh_lt_cs : ξ < charSpeed a 1 m := by
          have hr_lt : r < 1 := Real.sqrt_one ▸
            Real.sqrt_lt_sqrt (div_pos hm_pos hp_pos).le ((div_lt_one hp_pos).mpr hm1_lt)
          have hsh_eq : shockSpeed a 1 ucPlus m.1 = a * (1 - r) := by
            rw [shockSpeed_def, pow_one, hvel]; dsimp [r]; ring
          rw [h1, hsh_eq, hcs_mid]; nlinarith [Real.log_le_sub_one_of_pos hr_pos]
        have hrf_c : Continuous (rarefactionFan1State a ucPlus) := by
          rw [show rarefactionFan1State a ucPlus = fun y ↦
              (ucPlus.1 * Real.exp ((velocity ucPlus - a - y) / a),
                (y + a) * (ucPlus.1 * Real.exp ((velocity ucPlus - a - y) / a))) from
            funext fun y ↦ by rw [rarefactionFan1State_def, rarefactionFan1Rho_def]]
          fun_prop
        refine hrf_c.continuousAt.congr
          (eventually_of_mem (Ioo_mem_nhds hgt hsh_lt_cs) fun y hy ↦ ?_)
        have hy2 : y < charSpeed a 1 (laxIntersectionState a ucPlus uR) := hy.2
        rw [standardRiemannSolver_def]; dsimp only
        simp only [hm1, ↓reduceIte, hcs_zero, hy.1.not_gt, hy2]
  · have hopen : IsOpen ({shockSpeed a 1 ucPlus (laxIntersectionState a ucPlus uR).1,
        shockSpeed a 2 (laxIntersectionState a ucPlus uR) uR.1}ᶜ : Set ℝ) :=
      ((Set.finite_singleton _).insert _).isClosed.isOpen_compl
    have hmem : ξ ∈ ({shockSpeed a 1 ucPlus (laxIntersectionState a ucPlus uR).1,
        shockSpeed a 2 (laxIntersectionState a ucPlus uR) uR.1}ᶜ : Set ℝ) := by
      simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]; exact ⟨h1, hξ.1⟩
    exact (standardRiemannSolver_continuousOn_compl ha hpDom huR ξ hmem).continuousAt
      (hopen.mem_nhds hmem)

/-- Continuity of the fluid component of `cRiemannSolver` away from the exterior shock speeds and
the valve interface $\xi = 0$. -/
theorem cRiemannSolver_continuousOn_compl {a : ℝ} (ha : 0 < a)
    {C : (ℝ × ℝ) × (ℝ × ℝ) × ℝ → (ℝ × ℝ) × (ℝ × ℝ) × ℝ} (hC : IsCouplingFunction a C)
    {uL uR : ℝ × ℝ} (huL : uL ∈ stateDomain) (huR : uR ∈ stateDomain)
    {h₀ : ℝ} (hh₀ : h₀ ∈ valveModes) :
    let ucMinus := (C (uL, uR, h₀)).1
    let ucPlus := (C (uL, uR, h₀)).2.1
    ContinuousOn (fun ξ ↦ (cRiemannSolver a C uL uR h₀ ξ).1)
      ({shockSpeed a 1 uL (laxIntersectionState a uL ucMinus).1,
        shockSpeed a 2 (laxIntersectionState a ucPlus uR) uR.1, 0}ᶜ) := by
  intro ucMinus ucPlus ξ hξ
  simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hξ
  obtain ⟨hsh1, hsh2, hne0⟩ := hξ
  obtain ⟨hmGam, hmDom, hpGam, hpDom, _⟩ := isCouplingFunction_props hC huL huR hh₀
  refine ContinuousWithinAt.mono (ContinuousAt.continuousWithinAt ?_) (subset_univ _)
  rcases lt_or_gt_of_ne hne0 with hlt | hgt
  · have hopen : IsOpen ({shockSpeed a 1 uL (laxIntersectionState a uL ucMinus).1,
        shockSpeed a 2 (laxIntersectionState a uL ucMinus) ucMinus.1}ᶜ : Set ℝ) :=
      ((Set.finite_singleton _).insert _).isClosed.isOpen_compl
    have hsh2_pos : 0 < shockSpeed a 2 (laxIntersectionState a uL ucMinus) ucMinus.1 := by
      have hmid := (gammaMinus_wave_structure ha huL hmDom hmGam).1
      have hvel := ((prop_korn_iff ha huL hmDom).mpr hmGam).2
      rw [hmid, shockSpeed_def, neg_one_sq, one_mul, div_self (mem_stateDomain_iff.mp hmDom).ne',
        Real.sqrt_one, mul_one]; linarith
    have hmem : ξ ∈ ({shockSpeed a 1 uL (laxIntersectionState a uL ucMinus).1,
        shockSpeed a 2 (laxIntersectionState a uL ucMinus) ucMinus.1}ᶜ : Set ℝ) := by
      simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
      exact ⟨hsh1, (hlt.trans hsh2_pos).ne⟩
    have hca := (standardRiemannSolver_continuousOn_compl ha huL hmDom ξ hmem).continuousAt
      (hopen.mem_nhds hmem)
    exact hca.congr (eventually_of_mem (Iio_mem_nhds hlt) fun y hy ↦ by
      dsimp only; rw [cRiemannSolver_of_lt hy])
  · have hopen : IsOpen ({shockSpeed a 2 (laxIntersectionState a ucPlus uR) uR.1, 0}ᶜ : Set ℝ) :=
      ((Set.finite_singleton _).insert _).isClosed.isOpen_compl
    have hmem : ξ ∈ ({shockSpeed a 2 (laxIntersectionState a ucPlus uR) uR.1, 0}ᶜ : Set ℝ) := by
      simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]; exact ⟨hsh2, hne0⟩
    have hca := (continuousOn_standardRiemannSolver_compl_of_mem_gammaPlus ha hpDom huR hpGam
      ξ hmem).continuousAt (hopen.mem_nhds hmem)
    exact hca.congr (eventually_of_mem (Ioi_mem_nhds hgt) fun y hy ↦ by
      dsimp only; rw [cRiemannSolver_of_nonneg (Set.mem_Ioi.mp hy).le])

/-- Spatial trace convergence and exact left/right trace values of `cRiemannSolver` at
$\xi = 0$. -/
theorem tendsto_cRiemannSolver_traces {a : ℝ} (ha : 0 < a)
    {C : (ℝ × ℝ) × (ℝ × ℝ) × ℝ → (ℝ × ℝ) × (ℝ × ℝ) × ℝ} (hC : IsCouplingFunction a C)
    {uL uR : ℝ × ℝ} (huL : uL ∈ stateDomain) (huR : uR ∈ stateDomain)
    {h₀ : ℝ} (hh₀ : h₀ ∈ valveModes) :
    let S : ℝ → ℝ × ℝ := fun ξ ↦ (cRiemannSolver a C uL uR h₀ ξ).1
    Tendsto S (𝓝[Iio 0] 0) (𝓝 (C (uL, uR, h₀)).1) ∧
      leftTrace S 0 = (C (uL, uR, h₀)).1 ∧
      Tendsto S (𝓝[Ioi 0] 0) (𝓝 (C (uL, uR, h₀)).2.1) ∧
      rightTrace S 0 = (C (uL, uR, h₀)).2.1 := by
  intro S
  obtain ⟨hmGam, hmDom, hpGam, hpDom, _⟩ := isCouplingFunction_props hC huL huR hh₀
  have hL_tend : Tendsto (standardRiemannSolver a uL (C (uL, uR, h₀)).1) (𝓝[Iio 0] 0)
      (𝓝 (C (uL, uR, h₀)).1) := by
    have h := tendsto_standardRiemannSolver_leftTrace ha huL hmDom 0
    rw [(standardRiemannSolver_leftTrace_of_mem_gammaMinus ha huL hmGam).1] at h; exact h.1
  have hR_tend : Tendsto (standardRiemannSolver a (C (uL, uR, h₀)).2.1 uR) (𝓝[Ioi 0] 0)
      (𝓝 (C (uL, uR, h₀)).2.1) := by
    have h := tendsto_standardRiemannSolver_rightTrace ha hpDom huR 0
    rw [(standardRiemannSolver_rightTrace_of_mem_gammaPlus ha huR hpGam).1] at h; exact h.1
  have hSL : Tendsto S (𝓝[Iio 0] 0) (𝓝 (C (uL, uR, h₀)).1) := hL_tend.congr'
    (eventually_of_mem self_mem_nhdsWithin fun ξ hξ ↦
      (congrArg Prod.fst (cRiemannSolver_of_lt hξ)).symm)
  have hSR : Tendsto S (𝓝[Ioi 0] 0) (𝓝 (C (uL, uR, h₀)).2.1) := hR_tend.congr'
    (eventually_of_mem self_mem_nhdsWithin fun ξ hξ ↦
      (congrArg Prod.fst (cRiemannSolver_of_nonneg (Set.mem_Ioi.mp hξ).le)).symm)
  exact ⟨hSL, by rw [leftTrace_def]; exact hSL.limUnder_eq,
    hSR, by rw [rightTrace_def]; exact hSR.limUnder_eq⟩

/-- Spatial trace convergence and exact left/right trace values at $x = 0$ for
`cRiemannFluidEvolution` at every positive time $t > 0$. -/
theorem tendsto_cRiemannFluidEvolution_traces {a : ℝ} (ha : 0 < a)
    {C : (ℝ × ℝ) × (ℝ × ℝ) × ℝ → (ℝ × ℝ) × (ℝ × ℝ) × ℝ} (hC : IsCouplingFunction a C)
    {uL uR : ℝ × ℝ} (huL : uL ∈ stateDomain) (huR : uR ∈ stateDomain)
    {h₀ : ℝ} (hh₀ : h₀ ∈ valveModes) {t : ℝ} (ht : 0 < t) :
    let u := cRiemannFluidEvolution a C uL uR h₀
    Tendsto (u t) (𝓝[Iio 0] 0) (𝓝 (C (uL, uR, h₀)).1) ∧
      leftTrace (u t) 0 = (C (uL, uR, h₀)).1 ∧
      Tendsto (u t) (𝓝[Ioi 0] 0) (𝓝 (C (uL, uR, h₀)).2.1) ∧
      rightTrace (u t) 0 = (C (uL, uR, h₀)).2.1 := by
  intro u
  obtain ⟨hSL, _, hSR, _⟩ := tendsto_cRiemannSolver_traces ha hC huL huR hh₀
  have hdiv0 : Tendsto (fun x : ℝ ↦ x / t) (𝓝 0) (𝓝 0) := by
    simpa using ((continuous_id.div_const t).continuousAt (x := (0 : ℝ))).tendsto
  have hdiv_lt : Tendsto (fun x : ℝ ↦ x / t) (𝓝[Iio 0] 0) (𝓝[Iio 0] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hdiv0.mono_left nhdsWithin_le_nhds,
      eventually_of_mem self_mem_nhdsWithin fun x hx ↦ div_neg_of_neg_of_pos hx ht⟩
  have hdiv_gt : Tendsto (fun x : ℝ ↦ x / t) (𝓝[Ioi 0] 0) (𝓝[Ioi 0] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hdiv0.mono_left nhdsWithin_le_nhds,
      eventually_of_mem self_mem_nhdsWithin fun x hx ↦ div_pos hx ht⟩
  have heq : ∀ x, (cRiemannSolver a C uL uR h₀ (x / t)).1 = u t x := fun x ↦ by
    dsimp [u]; rw [cRiemannFluidEvolution_def]; simp only [ht.not_ge, ↓reduceIte]
  have huL' : Tendsto (u t) (𝓝[Iio 0] 0) (𝓝 (C (uL, uR, h₀)).1) :=
    (hSL.comp hdiv_lt).congr heq
  have huR' : Tendsto (u t) (𝓝[Ioi 0] 0) (𝓝 (C (uL, uR, h₀)).2.1) :=
    (hSR.comp hdiv_gt).congr heq
  exact ⟨huL', by rw [leftTrace_def]; exact huL'.limUnder_eq,
    huR', by rw [rightTrace_def]; exact huR'.limUnder_eq⟩

/-- Trajectory regularity `IsContinuousBVLocTrajectory` for `cRiemannFluidEvolution`. -/
theorem isContinuousBVLocTrajectory_cRiemannFluidEvolution {a : ℝ} (ha : 0 < a)
    {C : (ℝ × ℝ) × (ℝ × ℝ) × ℝ → (ℝ × ℝ) × (ℝ × ℝ) × ℝ} (hC : IsCouplingFunction a C)
    {uL uR : ℝ × ℝ} (huL : uL ∈ stateDomain) (huR : uR ∈ stateDomain)
    {h₀ : ℝ} (hh₀ : h₀ ∈ valveModes) :
    IsContinuousBVLocTrajectory a (cRiemannFluidEvolution a C uL uR h₀) := by
  obtain ⟨M, hM, hlt, hge⟩ := exists_bound_cRiemannSolver_const ha hC huL huR hh₀
  obtain ⟨B, hB, hbd_u, hbd_f⟩ := exists_eulerFlux_bound_cRiemannSolver ha hC huL huR hh₀
  rw [show cRiemannFluidEvolution a C uL uR h₀ = fun t x ↦ if t ≤ 0 then
      riemannInitialDatum uL uR x else (cRiemannSolver a C uL uR h₀ (x / t)).1 from
    funext fun t ↦ funext fun x ↦ cRiemannFluidEvolution_def a C uL uR h₀ t x]
  exact isContinuousBVLocTrajectory_of_selfSimilar huL huR
    (cRiemannSolver_fst_measurable a C uL uR h₀)
    (boundedVariationOn_cRiemannSolver ha hC huL huR hh₀)
    (cRiemannSolver_fst_mem_stateDomain ha hC huL huR hh₀) hM hB.le hbd_u hbd_f hlt hge
    (((Set.finite_singleton _).insert _).insert _)
    (cRiemannSolver_continuousOn_compl ha hC huL huR hh₀)

/-! ### Section 2: Remark 3.4(i) — Distributional Balances and Global c-Solution -/

/-- Exact entropy-flux strip integral identity for `cRiemannSolver` against a test slice $\psi$:
the integral splits into the left and right standard Riemann solver integrals plus the stationary
valve flux jump $(\mathcal{Q}(u_{\mathrm{c}}^-) - \mathcal{Q}(u_{\mathrm{c}}^+)) \psi(0)$. -/
theorem cRiemannSolver_entropy_integral {a : ℝ} (ha : 0 < a)
    {C : (ℝ × ℝ) × (ℝ × ℝ) × ℝ → (ℝ × ℝ) × (ℝ × ℝ) × ℝ} (hC : IsCouplingFunction a C)
    {uL uR : ℝ × ℝ} (huL : uL ∈ stateDomain) (huR : uR ∈ stateDomain)
    {h₀ : ℝ} (hh₀ : h₀ ∈ valveModes) {E Q : ℝ × ℝ → ℝ} (hEQ : IsEntropyPair a E Q)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) (hcψ : HasCompactSupport ψ) :
    let ucMinus := (C (uL, uR, h₀)).1
    let ucPlus := (C (uL, uR, h₀)).2.1
    let S : ℝ → ℝ × ℝ := fun ξ ↦ (cRiemannSolver a C uL uR h₀ ξ).1
    let SL := standardRiemannSolver a uL ucMinus
    let SR := standardRiemannSolver a ucPlus uR
    ∫ ξ : ℝ, ((Q (S ξ) - ξ * E (S ξ)) * deriv ψ ξ - E (S ξ) * ψ ξ) =
      (∫ ξ : ℝ, ((Q (SL ξ) - ξ * E (SL ξ)) * deriv ψ ξ - E (SL ξ) * ψ ξ)) +
        (∫ ξ : ℝ, ((Q (SR ξ) - ξ * E (SR ξ)) * deriv ψ ξ - E (SR ξ) * ψ ξ)) +
        (Q ucMinus - Q ucPlus) * ψ 0 := by
  intro ucMinus ucPlus S SL SR
  obtain ⟨hmGam, hmDom, hpGam, hpDom, _⟩ := isCouplingFunction_props hC huL huR hh₀
  have hEp := (isEntropyPair_def a E Q).mp hEQ
  obtain ⟨R, _, hR⟩ := hcψ.isCompact.isBounded.subset_closedBall_lt 0 (0 : ℝ)
  set K : ℝ := |R| + 1
  have hRK : R < K := by linarith [le_abs_self R]
  have hψ_out : ∀ ξ ∉ Ioo (-K) K, ψ ξ = 0 ∧ deriv ψ ξ = 0 := fun ξ hξ ↦ by
    have hnorm : R < ‖ξ‖ := by
      rw [Real.norm_eq_abs]; rw [mem_Ioo, not_and_or, not_lt, not_lt] at hξ
      exact hξ.elim (fun h ↦ hRK.trans_le (by linarith [neg_abs_le ξ]))
        (fun h ↦ hRK.trans_le (h.trans (le_abs_self ξ)))
    have hev := notMem_tsupport_iff_eventuallyEq.mp
      fun hm ↦ hnorm.not_ge (mem_closedBall_zero_iff.mp (hR hm))
    exact ⟨hev.eq_of_nhds, hev.deriv_eq.trans (by simp)⟩
  let g : (ℝ → ℝ × ℝ) → ℝ → ℝ :=
    fun F ξ ↦ (Q (F ξ) - ξ * E (F ξ)) * deriv ψ ξ - E (F ξ) * ψ ξ
  let J : ℝ → ℝ × ℝ := fun ξ ↦ if ξ < 0 then ucPlus else ucMinus
  have hInt_of : ∀ {F : ℝ → ℝ × ℝ}, Measurable F → (∀ ξ, F ξ ∈ stateDomain) →
      (∃ ρMin > 0, ∃ B > 0, ∀ ξ, ρMin ≤ (F ξ).1 ∧ ‖F ξ‖ ≤ B) → Integrable (g F) volume :=
    fun {F} hFm hFdom ⟨ρMin, hρMin, _, _, hbd⟩ ↦ by
      obtain ⟨CE, _, hCE⟩ := exists_comp_bound_stateDomain hρMin hbd hEp.1.continuousOn
      obtain ⟨CQ, _, hCQ⟩ := exists_comp_bound_stateDomain hρMin hbd hEp.2.1.continuousOn
      have hII := (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : -K ≤ K)).mp
        (intervalIntegrable_entropy_integrand hψ
          (measurable_comp_stateDomain hEp.1.continuousOn hFm hFdom)
          (measurable_comp_stateDomain hEp.2.1.continuousOn hFm hFdom)
          (fun ξ ↦ (hCE ξ).trans (le_max_left CE CQ))
          (fun ξ ↦ (hCQ ξ).trans (le_max_right CE CQ)) (-K) K)
      refine ((integrable_indicator_iff measurableSet_Ioc).mpr hII).congr
        (Eventually.of_forall fun ξ ↦ ?_)
      by_cases hξ : ξ ∈ Ioc (-K) K
      · rw [indicator_of_mem hξ]
      · obtain ⟨h0, hd0⟩ := hψ_out ξ (fun hm ↦ hξ (Ioo_subset_Ioc_self hm))
        simp [g, indicator_of_notMem hξ, h0, hd0]
  have hSL_int : Integrable (g SL) volume := hInt_of
    (measurable_standardRiemannSolver a uL ucMinus)
    (standardRiemannSolver_mem_stateDomain ha huL hmDom)
    (exists_rho_norm_bounds_standardRiemannSolver ha huL hmDom)
  have hSR_int : Integrable (g SR) volume := hInt_of
    (measurable_standardRiemannSolver a ucPlus uR)
    (standardRiemannSolver_mem_stateDomain ha hpDom huR)
    (exists_rho_norm_bounds_standardRiemannSolver ha hpDom huR)
  have hJ_int : Integrable (g J) volume := hInt_of
    (Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
      measurable_const)
    (fun ξ ↦ by dsimp [J]; split_ifs <;> assumption)
    ⟨min ucPlus.1 ucMinus.1, lt_min (mem_stateDomain_iff.mp hpDom) (mem_stateDomain_iff.mp hmDom),
      max ‖ucPlus‖ ‖ucMinus‖ + 1, by positivity, fun ξ ↦ by
        dsimp [J]; split_ifs
        · exact ⟨min_le_left _ _, (le_max_left _ _).trans (by linarith)⟩
        · exact ⟨min_le_right _ _, (le_max_right _ _).trans (by linarith)⟩⟩
  have hg_eq : g S = fun ξ ↦ (g SL ξ + g SR ξ) - g J ξ := funext fun ξ ↦ by
    by_cases hξ : ξ < 0
    · have h1 : S ξ = SL ξ := congrArg Prod.fst (cRiemannSolver_of_lt hξ)
      have h2 : SR ξ = ucPlus :=
        (standardRiemannSolver_rightTrace_of_mem_gammaPlus ha huR hpGam).2 ξ hξ
      have h3 : J ξ = ucPlus := by simp [J, hξ]
      simp [g, h1, h2, h3]
    · have hge : 0 ≤ ξ := not_lt.mp hξ
      have h1 : S ξ = SR ξ := congrArg Prod.fst (cRiemannSolver_of_nonneg hge)
      have h2 : SL ξ = ucMinus :=
        (standardRiemannSolver_leftTrace_of_mem_gammaMinus ha huL hmGam).2 ξ hge
      have h3 : J ξ = ucMinus := by simp [J, hξ]
      simp [g, h1, h2, h3]
  have hJ_val : ∫ ξ : ℝ, g J ξ = (Q ucPlus - Q ucMinus) * ψ 0 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc (-K) K) fun ξ hξ ↦ by
        obtain ⟨h0, hd0⟩ := hψ_out ξ (fun hm ↦ hξ (Ioo_subset_Ioc_self hm))
        simp [g, h0, hd0],
      ← intervalIntegral.integral_of_le (by linarith : -K ≤ K),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hJ_int.intervalIntegrable (a := -K) (b := 0))
        (hJ_int.intervalIntegrable (a := 0) (b := K))]
    have hJ1 := integral_const_piece (E := E) (Q := Q) (S := J) hψ (by linarith : -K ≤ 0)
      (c := ucPlus) fun ξ hξ ↦ by simp [J, hξ.2]
    have hJ2 := integral_const_piece (E := E) (Q := Q) (S := J) hψ (by linarith : 0 ≤ K)
      (c := ucMinus) fun ξ hξ ↦ by simp [J, hξ.1.not_gt]
    dsimp [g]; rw [hJ1, hJ2, (hψ_out (-K) (by simp)).1, (hψ_out K (by simp)).1]; ring
  change ∫ ξ : ℝ, g S ξ = (∫ ξ : ℝ, g SL ξ) + (∫ ξ : ℝ, g SR ξ) + (Q ucMinus - Q ucPlus) * ψ 0
  rw [hg_eq]; dsimp only
  rw [integral_sub (f := fun ξ ↦ g SL ξ + g SR ξ) (hSL_int.add hSR_int) hJ_int,
    integral_add hSL_int hSR_int, hJ_val]
  ring

private lemma cRiemannSolver_strip_rhs_eq {a : ℝ} (ha : 0 < a)
    {C : (ℝ × ℝ) × (ℝ × ℝ) × ℝ → (ℝ × ℝ) × (ℝ × ℝ) × ℝ} (hC : IsCouplingFunction a C)
    {uL uR : ℝ × ℝ} (huL : uL ∈ stateDomain) (huR : uR ∈ stateDomain)
    {h₀ : ℝ} (hh₀ : h₀ ∈ valveModes) {E Q : ℝ × ℝ → ℝ} (hEQ : IsEntropyPair a E Q)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) (hcψ : HasCompactSupport ψ)
    (hRH : (E = Prod.fst ∧ Q = Prod.snd) ∨ (E = Prod.snd ∧ Q = dynamicPressure a)) :
    let ucMinus := (C (uL, uR, h₀)).1
    let ucPlus := (C (uL, uR, h₀)).2.1
    let S : ℝ → ℝ × ℝ := fun ξ ↦ (cRiemannSolver a C uL uR h₀ ξ).1
    ∫ ξ : ℝ, ((Q (S ξ) - ξ * E (S ξ)) * deriv ψ ξ - E (S ξ) * ψ ξ) =
      (Q ucMinus - Q ucPlus) * ψ 0 := by
  intro ucMinus ucPlus S
  obtain ⟨_, hmDom, _, hpDom, _⟩ := isCouplingFunction_props hC huL huR hh₀
  rw [cRiemannSolver_entropy_integral ha hC huL huR hh₀ hEQ hψ hcψ,
    standardRiemannSolver_strip_rhs_eq_zero ha huL hmDom hEQ hψ hcψ hRH,
    standardRiemannSolver_strip_rhs_eq_zero ha hpDom huR hEQ hψ hcψ hRH]
  ring

/-- Global distributional mass conservation for `cRiemannFluidEvolution` on
$[0, +\infty) \times \mathbb{R}$, holding across $x = 0$ because $q_{\mathrm{c}}^- =
q_{\mathrm{c}}^+$. -/
theorem cRiemannFluidEvolution_weak_mass {a : ℝ} (ha : 0 < a)
    {C : (ℝ × ℝ) × (ℝ × ℝ) × ℝ → (ℝ × ℝ) × (ℝ × ℝ) × ℝ} (hC : IsCouplingFunction a C)
    {uL uR : ℝ × ℝ} (huL : uL ∈ stateDomain) (huR : uR ∈ stateDomain)
    {h₀ : ℝ} (hh₀ : h₀ ∈ valveModes)
    {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcφ : HasCompactSupport φ) :
    let u := cRiemannFluidEvolution a C uL uR h₀
    let u₀ := riemannInitialDatum uL uR
    (∫ p in Ici (0 : ℝ) ×ˢ (univ : Set ℝ),
        ((u p.1 p.2).1 * deriv (fun t ↦ φ (t, p.2)) p.1 +
          (u p.1 p.2).2 * deriv (fun x ↦ φ (p.1, x)) p.2)) +
      (∫ x : ℝ, (u₀ x).1 * φ (0, x)) = 0 := by
  obtain ⟨ρMin, hρMin, _, _, hbd⟩ := exists_rho_norm_bounds_cRiemannSolver ha hC huL huR hh₀
  obtain ⟨M, hM, hlt, hge⟩ := exists_bound_cRiemannSolver_const ha hC huL huR hh₀
  have hq := (isCouplingFunction_props hC huL huR hh₀).2.2.2.2.1
  simpa using selfSimilar_weak_component_eq (isEntropyPair_mass a)
    (cRiemannSolver_fst_measurable a C uL uR h₀)
    (cRiemannSolver_fst_mem_stateDomain ha hC huL huR hh₀) hM hρMin hbd hlt hge
    (fun _ hx ↦ riemannInitialDatum_of_lt hx) (fun _ hx ↦ riemannInitialDatum_of_nonneg hx)
    (cRiemannFluidEvolution_def a C uL uR h₀) (c := 0)
    (fun ψ hψ hcψ ↦ by
      have h := cRiemannSolver_strip_rhs_eq ha hC huL huR hh₀ (isEntropyPair_mass a) hψ hcψ
        (Or.inl ⟨rfl, rfl⟩)
      dsimp only at h; rw [hq, sub_self, zero_mul] at h; simpa using h)
    hφ hcφ

/-- Global distributional momentum balance for `cRiemannFluidEvolution` on
$[0, +\infty) \times \mathbb{R}$: the momentum residual equals the dynamic-pressure jump
$P(u_{\mathrm{c}}^-) - P(u_{\mathrm{c}}^+)$ integrated along $\{x = 0, t > 0\}$. -/
theorem cRiemannFluidEvolution_weak_momentum_eq {a : ℝ} (ha : 0 < a)
    {C : (ℝ × ℝ) × (ℝ × ℝ) × ℝ → (ℝ × ℝ) × (ℝ × ℝ) × ℝ} (hC : IsCouplingFunction a C)
    {uL uR : ℝ × ℝ} (huL : uL ∈ stateDomain) (huR : uR ∈ stateDomain)
    {h₀ : ℝ} (hh₀ : h₀ ∈ valveModes)
    {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcφ : HasCompactSupport φ) :
    let u := cRiemannFluidEvolution a C uL uR h₀
    let u₀ := riemannInitialDatum uL uR
    let ucMinus := (C (uL, uR, h₀)).1
    let ucPlus := (C (uL, uR, h₀)).2.1
    (∫ p in Ici (0 : ℝ) ×ˢ (univ : Set ℝ),
        ((u p.1 p.2).2 * deriv (fun t ↦ φ (t, p.2)) p.1 +
          dynamicPressure a (u p.1 p.2) * deriv (fun x ↦ φ (p.1, x)) p.2)) +
      (∫ x : ℝ, (u₀ x).2 * φ (0, x)) =
        (dynamicPressure a ucMinus - dynamicPressure a ucPlus) *
          ∫ t in Ioi (0 : ℝ), φ (t, 0) := by
  obtain ⟨ρMin, hρMin, _, _, hbd⟩ := exists_rho_norm_bounds_cRiemannSolver ha hC huL huR hh₀
  obtain ⟨M, hM, hlt, hge⟩ := exists_bound_cRiemannSolver_const ha hC huL huR hh₀
  exact selfSimilar_weak_component_eq (isEntropyPair_momentum a)
    (cRiemannSolver_fst_measurable a C uL uR h₀)
    (cRiemannSolver_fst_mem_stateDomain ha hC huL huR hh₀) hM hρMin hbd hlt hge
    (fun _ hx ↦ riemannInitialDatum_of_lt hx) (fun _ hx ↦ riemannInitialDatum_of_nonneg hx)
    (cRiemannFluidEvolution_def a C uL uR h₀)
    (c := dynamicPressure a (C (uL, uR, h₀)).1 - dynamicPressure a (C (uL, uR, h₀)).2.1)
    (fun ψ hψ hcψ ↦ cRiemannSolver_strip_rhs_eq ha hC huL huR hh₀
      (isEntropyPair_momentum a) hψ hcψ (Or.inr ⟨rfl, rfl⟩))
    hφ hcφ

/-- Remark 3.4(i): if the dynamic pressures across the valve differ
($P(u_{\mathrm{c}}^-) \ne P(u_{\mathrm{c}}^+)$), then `cRiemannFluidEvolution` fails to be a
distributional weak solution on $[0, +\infty) \times \mathbb{R}$. -/
theorem cRiemannFluidEvolution_not_isWeakSolution_of_pressure_ne {a : ℝ} (ha : 0 < a)
    {C : (ℝ × ℝ) × (ℝ × ℝ) × ℝ → (ℝ × ℝ) × (ℝ × ℝ) × ℝ} (hC : IsCouplingFunction a C)
    {uL uR : ℝ × ℝ} (huL : uL ∈ stateDomain) (huR : uR ∈ stateDomain)
    {h₀ : ℝ} (hh₀ : h₀ ∈ valveModes)
    (hne : dynamicPressure a (C (uL, uR, h₀)).1 ≠
      dynamicPressure a (C (uL, uR, h₀)).2.1) :
    ¬ IsWeakSolution a (riemannInitialDatum uL uR) (cRiemannFluidEvolution a C uL uR h₀) := by
  intro hw
  let α : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let φ : ℝ × ℝ → ℝ := fun p ↦ α (p.1 - 1) * α p.2
  have hα_cd : ContDiff ℝ ∞ (α : ℝ → ℝ) := α.contDiff
  have hφ_cd : ContDiff ℝ ∞ φ :=
    (hα_cd.comp (contDiff_fst.sub contDiff_const)).mul (hα_cd.comp contDiff_snd)
  have hα_zero : ∀ s : ℝ, 1 ≤ |s| → α s = 0 := fun s hs ↦
    α.zero_of_le_dist (by simpa [Real.dist_eq] using hs)
  have hφ_supp : HasCompactSupport φ :=
    .of_support_subset_isCompact (isCompact_Icc.prod isCompact_Icc :
      IsCompact (Icc (0 : ℝ) 2 ×ˢ Icc (-1 : ℝ) 1)) fun p hp ↦ by
      have h1 : |p.1 - 1| < 1 := by
        by_contra hle; exact hp (by simp [φ, hα_zero _ (not_lt.mp hle)])
      have h2 : |p.2| < 1 := by
        by_contra hle; exact hp (by simp [φ, hα_zero _ (not_lt.mp hle)])
      exact ⟨⟨by linarith [(abs_lt.mp h1).1], by linarith [(abs_lt.mp h1).2]⟩, abs_le.mp h2.le⟩
  have hmom := ((isWeakSolution_def _ _ _).mp hw).2.2 φ hφ_cd hφ_supp |>.2
  have heq := cRiemannFluidEvolution_weak_momentum_eq ha hC huL huR hh₀ hφ_cd hφ_supp
  dsimp only at heq; rw [hmom] at heq
  have hα0 : α 0 = 1 :=
    α.one_of_mem_closedBall (by rw [Metric.mem_closedBall, dist_self]; norm_num)
  have hφ_axis : (fun t : ℝ ↦ φ (t, 0)) = fun t ↦ α (t - 1) :=
    funext fun t ↦ by simp [φ, hα0]
  have hα_supp : HasCompactSupport (fun t : ℝ ↦ α (t - 1)) :=
    .of_support_subset_isCompact (isCompact_Icc (a := (0 : ℝ)) (b := 2)) fun t ht ↦ by
      by_contra hnot
      rw [mem_Icc, not_and_or, not_le, not_le] at hnot
      refine ht (hα_zero _ (hnot.elim (fun _ ↦ ?_) (fun _ ↦ ?_)))
      · exact (by linarith : (1 : ℝ) ≤ 1 - t).trans (by linarith [neg_le_abs (t - 1)])
      · exact (by linarith : (1 : ℝ) ≤ t - 1).trans (le_abs_self (t - 1))
  have hInt : IntegrableOn (fun t : ℝ ↦ φ (t, 0)) (Ioi 0) volume := by
    rw [hφ_axis]
    exact (α.continuous.comp (continuous_id.sub continuous_const)).integrable_of_hasCompactSupport
      hα_supp |>.integrableOn
  have hcon : EqOn (fun t : ℝ ↦ φ (t, 0)) (fun _ ↦ 1) (Ioo (1 / 2 : ℝ) (3 / 2)) :=
    fun t ht ↦ by
      rw [hφ_axis]
      exact α.one_of_mem_closedBall (by
        dsimp [α]; rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le]
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have hpos : (1 : ℝ) ≤ ∫ t in Ioi (0 : ℝ), φ (t, 0) := calc
    (1 : ℝ) = ∫ t in Ioo (1 / 2 : ℝ) (3 / 2), φ (t, 0) := by
          rw [setIntegral_congr_fun measurableSet_Ioo hcon, setIntegral_const, smul_eq_mul,
            mul_one, Real.volume_real_Ioo]; norm_num
    _ ≤ ∫ t in Ioi (0 : ℝ), φ (t, 0) := setIntegral_mono_set hInt
          (ae_of_all _ fun _ ↦ mul_nonneg α.nonneg α.nonneg)
          (ae_of_all _ fun _ h ↦ lt_trans (by norm_num) h.1)
  rcases mul_eq_zero.mp heq.symm with hdiff | hint0
  · exact hne (sub_eq_zero.mp hdiff)
  · linarith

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
    · dsimp only [m] at hlt; rw [forwardLaxCurve_one] at hm_fl
      simp only [hlt.not_ge, ↓reduceIte] at hm_fl
      have hd := shock1_entropy_dissipation ha hEQ huL hlt.le
      rw [← hm_fl.2] at hd; exact mul_nonneg hd (hψ_nn _)
    · exact le_rfl
  · split_ifs with hlt
    · obtain ⟨hsg, _⟩ := shockSpeed_two_symm huR
        (laxIntersectionState_mem_backwardLaxGraph ha huL huR) hlt
      rw [mem_shockGraph_iff] at hsg
      have hd := shock2_entropy_dissipation ha hEQ hm_dom (mem_stateDomain_iff.mp huR) hlt.le
      rw [← hsg.2] at hd; exact mul_nonneg hd (hψ_nn _)
    · exact le_rfl

private lemma deriv_fst_eq'' {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (p : ℝ × ℝ) :
    deriv (fun t ↦ φ (t, p.2)) p.1 = fderiv ℝ φ p (1, 0) := by
  have hl : HasFDerivAt (fun t : ℝ ↦ (t, p.2)) ((ContinuousLinearMap.id ℝ ℝ).prod 0) p.1 :=
    (hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1)
  have h1 : deriv (fun t ↦ φ (t, p.2)) p.1 =
      ((fderiv ℝ φ p).comp ((ContinuousLinearMap.id ℝ ℝ).prod 0)) 1 :=
    ((hφ.differentiable one_ne_zero p).hasFDerivAt.comp p.1 hl).hasDerivAt.deriv
  simpa using h1

private lemma deriv_snd_eq'' {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (p : ℝ × ℝ) :
    deriv (fun x ↦ φ (p.1, x)) p.2 = fderiv ℝ φ p (0, 1) := by
  have hl : HasFDerivAt (fun x : ℝ ↦ (p.1, x))
      ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)) p.2 :=
    (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
  have h1 : deriv (fun x ↦ φ (p.1, x)) p.2 =
      ((fderiv ℝ φ p).comp ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ))) 1 :=
    ((hφ.differentiable one_ne_zero p).hasFDerivAt.comp p.2 hl).hasDerivAt.deriv
  simpa using h1

private lemma integrable_div_mul_fderiv'' {F : ℝ → ℝ} (hF_m : Measurable F) {C : ℝ}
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
  refine ((integrable_indicator_iff measurableSet_closedBall).mpr (IntegrableOn.of_bound
    (isCompact_closedBall (0 : ℝ × ℝ) R).measure_lt_top hf_m (max C 0 * max M 0)
    (ae_restrict_of_forall_mem measurableSet_closedBall fun p hp ↦ ?_))).congr
    (Eventually.of_forall fun p ↦ ?_)
  · rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul ((hF_b _).trans (le_max_left _ _))
      ((hM p hp).trans (le_max_left _ _)) (abs_nonneg _) (le_max_right _ _)
  · by_cases hp : p ∈ Metric.closedBall (0 : ℝ × ℝ) R
    · simp [hp]
    · dsimp only
      rw [indicator_of_notMem hp,
        (notMem_tsupport_iff_eventuallyEq.mp fun hm ↦ hp (hR hm)).fderiv_eq]; simp

private lemma deriv_eq_zero_of_notMem_tsupport' {φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hp : p ∉ tsupport φ) :
    deriv (fun t ↦ φ (t, p.2)) p.1 = 0 ∧ deriv (fun x ↦ φ (p.1, x)) p.2 = 0 := by
  have hev0 : φ =ᶠ[𝓝 p] 0 := notMem_tsupport_iff_eventuallyEq.mp hp
  exact ⟨(hev0.comp_tendsto (continuous_id.prodMk continuous_const).continuousAt).deriv_eq.trans
      (by simp),
    (hev0.comp_tendsto (continuous_const.prodMk continuous_id).continuousAt).deriv_eq.trans
      (by simp)⟩

/-- Remark 3.4(i): for every coupling function $C$ satisfying `IsCouplingFunction a C`, the
coupled Riemann evolution $(u_{\mathrm{c}}, h_{\mathrm{c}})$ is a global c-solution of the
coupled Cauchy problem in the sense of Definition 3.1. -/
theorem isGlobalCSolution_cRiemannEvolution {a : ℝ} (ha : 0 < a)
    {C : (ℝ × ℝ) × (ℝ × ℝ) × ℝ → (ℝ × ℝ) × (ℝ × ℝ) × ℝ} (hC : IsCouplingFunction a C)
    {uL uR : ℝ × ℝ} (huL : uL ∈ stateDomain) (huR : uR ∈ stateDomain)
    {h₀ : ℝ} (hh₀ : h₀ ∈ valveModes) :
    IsGlobalCSolution a (riemannInitialDatum uL uR) h₀
      (cRiemannFluidEvolution a C uL uR h₀) (cRiemannModeEvolution C uL uR h₀) := by
  set u := cRiemannFluidEvolution a C uL uR h₀
  set h := cRiemannModeEvolution C uL uR h₀
  set S : ℝ → ℝ × ℝ := fun ξ ↦ (cRiemannSolver a C uL uR h₀ ξ).1
  obtain ⟨_, hmDom, _, hpDom, hqEq, _, _, hClosed⟩ := isCouplingFunction_props hC huL huR hh₀
  obtain ⟨hBVt, _, hLocU, hLocF⟩ := (isContinuousBVLocTrajectory_def a u).mp
    (isContinuousBVLocTrajectory_cRiemannFluidEvolution ha hC huL huR hh₀)
  have hu0 : u 0 = riemannInitialDatum uL uR := funext fun x ↦ by
    dsimp [u]; rw [cRiemannFluidEvolution_def]; simp
  have hSm := cRiemannSolver_fst_measurable a C uL uR h₀
  have hSdom := cRiemannSolver_fst_mem_stateDomain ha hC huL huR hh₀
  obtain ⟨M, hM, hlt, hge⟩ := exists_bound_cRiemannSolver_const ha hC huL huR hh₀
  obtain ⟨ρMin, hρMin, _, _, hbd⟩ := exists_rho_norm_bounds_cRiemannSolver ha hC huL huR hh₀
  have hu_pos : ∀ t > 0, ∀ x, u t x = S (x / t) := fun t ht x ↦ by
    dsimp [u, S]; rw [cRiemannFluidEvolution_def]; simp only [ht.not_ge, ↓reduceIte]
  have hBV2D : IsBV2DLocOnPosTime u := by
    refine isBV2DLocOnPosTime_of_selfSimilar hu_pos
      (boundedVariationOn_cRiemannSolver ha hC huL huR hh₀) hSm ⟨M + 1, by positivity, ?_, ?_⟩
    · intro ξ hξ; dsimp [S]; rw [hlt ξ (by linarith), hlt (-(M + 1)) (by linarith)]
    · intro ξ hξ; dsimp [S]; rw [hge ξ (by linarith), hge (M + 1) (by linarith)]
  have hMemLp : MemLp h ⊤ (volume.restrict (Ici (0 : ℝ))) := by
    have hm_h : Measurable h := by
      rw [show h = fun t ↦ if t ≤ 0 then h₀ else (C (uL, uR, h₀)).2.2 from
        funext fun t ↦ cRiemannModeEvolution_def C uL uR h₀ t]
      exact Measurable.ite (measurableSet_le measurable_id measurable_const)
        measurable_const measurable_const
    refine memLp_top_of_bound hm_h.aestronglyMeasurable 1 (Eventually.of_forall fun t ↦ ?_)
    have hval : h t ∈ valveModes := by
      dsimp [h]; rw [cRiemannModeEvolution_def]; split_ifs <;> assumption
    rw [mem_valveModes_iff] at hval; rcases hval with hval | hval <;> simp [hval]
  have hWeak : ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ (univ : Set ℝ) ×ˢ ({0} : Set ℝ)ᶜ →
        (∫ p in Ici (0 : ℝ) ×ˢ (univ : Set ℝ),
            ((u p.1 p.2).1 * deriv (fun t ↦ φ (t, p.2)) p.1 +
              (u p.1 p.2).2 * deriv (fun x ↦ φ (p.1, x)) p.2)) +
          (∫ x : ℝ, (riemannInitialDatum uL uR x).1 * φ (0, x)) = 0 ∧
        (∫ p in Ici (0 : ℝ) ×ˢ (univ : Set ℝ),
            ((u p.1 p.2).2 * deriv (fun t ↦ φ (t, p.2)) p.1 +
              dynamicPressure a (u p.1 p.2) * deriv (fun x ↦ φ (p.1, x)) p.2)) +
          (∫ x : ℝ, (riemannInitialDatum uL uR x).2 * φ (0, x)) = 0 :=
    fun φ hφ hcφ hsupp ↦ by
      refine ⟨cRiemannFluidEvolution_weak_mass ha hC huL huR hh₀ hφ hcφ, ?_⟩
      have heq := cRiemannFluidEvolution_weak_momentum_eq ha hC huL huR hh₀ hφ hcφ
      have h0 : ∀ t : ℝ, φ (t, 0) = 0 := fun t ↦
        image_eq_zero_of_notMem_tsupport fun hm ↦ (hsupp hm).2 (by simp)
      simp only [h0, integral_zero, mul_zero] at heq; exact heq
  have hEnt : ∀ E Q : ℝ × ℝ → ℝ, IsConvexEntropyPair a E Q →
      ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioi (0 : ℝ) ×ˢ ({0} : Set ℝ)ᶜ → (∀ p, 0 ≤ φ p) →
          IntegrableOn (fun p : ℝ × ℝ ↦ E (u p.1 p.2) * deriv (fun t ↦ φ (t, p.2)) p.1 +
              Q (u p.1 p.2) * deriv (fun x ↦ φ (p.1, x)) p.2)
            (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) volume ∧
          0 ≤ ∫ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ),
            (E (u p.1 p.2) * deriv (fun t ↦ φ (t, p.2)) p.1 +
              Q (u p.1 p.2) * deriv (fun x ↦ φ (p.1, x)) p.2) :=
    fun E Q hEQ φ hφ hcφ hsupp hnn ↦ by
      have hEp := (isEntropyPair_def a E Q).mp ((isConvexEntropyPair_iff a E Q).mp hEQ).1
      obtain ⟨CE, _, hCE⟩ := exists_comp_bound_stateDomain hρMin hbd hEp.1.continuousOn
      obtain ⟨CQ, _, hCQ⟩ := exists_comp_bound_stateDomain hρMin hbd hEp.2.1.continuousOn
      set Kbd := max CE CQ
      have hEm : Measurable (fun ξ ↦ E (S ξ)) :=
        measurable_comp_stateDomain hEp.1.continuousOn hSm hSdom
      have hQm : Measurable (fun ξ ↦ Q (S ξ)) :=
        measurable_comp_stateDomain hEp.2.1.continuousOn hSm hSdom
      have hEbd : ∀ ξ, |E (S ξ)| ≤ Kbd := fun ξ ↦ (hCE ξ).trans (le_max_left _ _)
      have hQbd : ∀ ξ, |Q (S ξ)| ≤ Kbd := fun ξ ↦ (hCQ ξ).trans (le_max_right _ _)
      let I : ℝ × ℝ → ℝ := fun p ↦ E (S (p.2 / p.1)) * deriv (fun t ↦ φ (t, p.2)) p.1 +
        Q (S (p.2 / p.1)) * deriv (fun x ↦ φ (p.1, x)) p.2
      have hI_int : Integrable I volume := by
        have hφ1 := hφ.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)
        simp_rw [I, deriv_fst_eq'' hφ1, deriv_snd_eq'' hφ1]
        exact (integrable_div_mul_fderiv'' hEm hEbd hφ1 hcφ (1, 0)).add
          (integrable_div_mul_fderiv'' hQm hQbd hφ1 hcφ (0, 1))
      have hcongr_pos : EqOn (fun p : ℝ × ℝ ↦
          E (u p.1 p.2) * deriv (fun t ↦ φ (t, p.2)) p.1 +
            Q (u p.1 p.2) * deriv (fun x ↦ φ (p.1, x)) p.2)
          I (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) := fun p hp ↦ by
        dsimp [I]; rw [hu_pos p.1 (Set.mem_Ioi.mp hp.1) p.2]
      refine ⟨hI_int.integrableOn.congr_fun hcongr_pos.symm
          (measurableSet_Ioi.prod MeasurableSet.univ), ?_⟩
      rw [setIntegral_congr_fun (measurableSet_Ioi.prod MeasurableSet.univ) hcongr_pos]
      by_cases hne : (tsupport φ).Nonempty
      · obtain ⟨p_min, hp_min_mem, hp_min⟩ := hcφ.isCompact.exists_isMinOn hne continuousOn_fst
        obtain ⟨R, _, hR⟩ := hcφ.isCompact.isBounded.subset_closedBall_lt 0 (0 : ℝ × ℝ)
        set ε : ℝ := p_min.1 / 2; set T : ℝ := R + 1
        have hε_pos : 0 < ε := half_pos (hsupp hp_min_mem).1
        have hεT : ε < T := by
          have hpR : p_min.1 ≤ R := (le_abs_self p_min.1).trans
            ((le_max_left _ _).trans (mem_closedBall_zero_iff.mp (hR hp_min_mem)))
          dsimp [ε, T]; linarith
        have hsupp_box : ∀ {p : ℝ × ℝ}, p ∈ tsupport φ → p.1 ∈ Ioo ε T := fun {p} hp ↦ by
          have hp_pos : 0 < p_min.1 := (hsupp hp_min_mem).1
          have h1 : p_min.1 ≤ p.1 := hp_min hp
          have hpR : p.1 ≤ R := (le_abs_self p.1).trans
            ((le_max_left _ _).trans (mem_closedBall_zero_iff.mp (hR hp)))
          exact ⟨by dsimp [ε]; linarith, by dsimp [T]; linarith⟩
        have hI0_compl : ∀ p ∉ Ioo ε T ×ˢ (univ : Set ℝ), I p = 0 := fun p hp ↦ by
          obtain ⟨hdt, hdx⟩ := deriv_eq_zero_of_notMem_tsupport'
            fun hm ↦ hp ⟨hsupp_box hm, mem_univ _⟩
          simp [I, hdt, hdx]
        have hsub : Ioo ε T ×ˢ (univ : Set ℝ) ⊆ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) :=
          prod_mono_left fun _ ht ↦ hε_pos.trans ht.1
        have hint_eq : ∫ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), I p =
            ∫ p in Ioo ε T ×ˢ (univ : Set ℝ), I p :=
          (setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp ↦
            hI0_compl p fun hm ↦ hp (hsub hm)).trans
            (setIntegral_eq_integral_of_forall_compl_eq_zero hI0_compl).symm
        have hEq := integral_strip_selfSimilar_eq hEm hQm ⟨Kbd, hEbd, hQbd⟩ hε_pos hεT
          (hφ.of_le (by simp)) hcφ
        have hφ0_bdry : ∀ t ∉ Ioo ε T, ∀ x, φ (t, x) = 0 := fun t ht x ↦
          image_eq_zero_of_notMem_tsupport fun hm ↦ ht (hsupp_box hm)
        have hbdry0 : ∀ ξ : ℝ,
            T * E (S ξ) * φ (T, T * ξ) - ε * E (S ξ) * φ (ε, ε * ξ) = 0 := fun ξ ↦ by
          rw [hφ0_bdry T (fun hm ↦ lt_irrefl T hm.2) (T * ξ),
            hφ0_bdry ε (fun hm ↦ lt_irrefl ε hm.1) (ε * ξ), mul_zero, mul_zero, sub_zero]
        simp_rw [hbdry0, integral_zero, zero_add] at hEq
        rw [hint_eq, hEq]
        refine setIntegral_nonneg measurableSet_Ioo fun t ht ↦ ?_
        obtain ⟨hψc, hψs⟩ := comp_slice_contDiff_compact hφ hcφ (hε_pos.trans ht.1)
        have hstrip := cRiemannSolver_entropy_integral ha hC huL huR hh₀
          ((isConvexEntropyPair_iff a E Q).mp hEQ).1 hψc hψs
        have hψ0 : φ (t, t * 0) = 0 := by
          rw [mul_zero]; exact image_eq_zero_of_notMem_tsupport fun hm ↦ (hsupp hm).2 (by simp)
        dsimp only at hstrip; rw [hψ0, mul_zero, add_zero] at hstrip; rw [hstrip]
        exact add_nonneg
          (standardRiemannSolver_strip_rhs_nonneg ha huL hmDom hEQ hψc hψs fun ξ ↦ hnn _)
          (standardRiemannSolver_strip_rhs_nonneg ha hpDom huR hEQ hψc hψs fun ξ ↦ hnn _)
      · have hφ0 : φ = 0 := funext fun p ↦ (notMem_tsupport_iff_eventuallyEq.mp
          (by simp [Set.not_nonempty_iff_eq_empty.mp hne])).eq_of_nhds
        simp [I, hφ0]
  have hTraces : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
      (∃ uMinus ∈ stateDomain, Tendsto (u t) (𝓝[Iio 0] 0) (𝓝 uMinus)) ∧
      (∃ uPlus ∈ stateDomain, Tendsto (u t) (𝓝[Ioi 0] 0) (𝓝 uPlus)) ∧
      (leftTrace (u t) 0).2 = (rightTrace (u t) 0).2 ∧
      (h t = 0 → (leftTrace (u t) 0).2 = 0) := by
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_
    obtain ⟨htL, hl, htR, hr⟩ :=
      tendsto_cRiemannFluidEvolution_traces ha hC huL huR hh₀ (Set.mem_Ioi.mp ht)
    refine ⟨⟨(C (uL, uR, h₀)).1, hmDom, htL⟩, ⟨(C (uL, uR, h₀)).2.1, hpDom, htR⟩,
      by rw [hl, hr, hqEq], fun h0 ↦ ?_⟩
    have hht : h t = (C (uL, uR, h₀)).2.2 := by
      dsimp [h]; rw [cRiemannModeEvolution_def]
      simp only [(Set.mem_Ioi.mp ht).not_ge, ↓reduceIte]
    rw [hl]; exact hClosed (hht ▸ h0)
  rw [isGlobalCSolution_def]
  exact ⟨hu0 ▸ hBVt 0 le_rfl, hh₀, fun t ht x ↦ ((isBVLocState_iff _).mp (hBVt t ht)).2 x,
    hBV2D, hLocU, hLocF, hMemLp,
    fun t _ ↦ by dsimp [h]; rw [cRiemannModeEvolution_def]; split_ifs <;> assumption,
    fun x ↦ congrFun hu0 x, by dsimp [h]; rw [cRiemannModeEvolution_def]; simp,
    hWeak, hEnt, hTraces⟩

/-! ### Section 3: Definition 3.5 — Coherence and Fixed-Point Characterizations -/

/-- Definition 3.5 (`d:coherent`): `IsCoherentAt a C uL uR h₀` holds if and only if the coupling
output $(u_{\mathrm{c}}^-, u_{\mathrm{c}}^+, h_{\mathrm{c}}) = C(u_\ell, u_r, h_o)$ satisfies
$(u_{\mathrm{c}}^-, u_{\mathrm{c}}^+) \in \mathsf{D}$ and is a fixed point of $C$. -/
theorem isCoherentAt_iff_fixedPoint {a : ℝ} (ha : 0 < a)
    {C : (ℝ × ℝ) × (ℝ × ℝ) × ℝ → (ℝ × ℝ) × (ℝ × ℝ) × ℝ} (hC : IsCouplingFunction a C)
    {uL uR : ℝ × ℝ} (huL : uL ∈ stateDomain) (huR : uR ∈ stateDomain)
    {h₀ : ℝ} (hh₀ : h₀ ∈ valveModes) :
    IsCoherentAt a C uL uR h₀ ↔
      let (ucm, ucp, hc) := C (uL, uR, h₀)
      (ucm, ucp) ∈ riemannDomain ∧ C (ucm, ucp, hc) = (ucm, ucp, hc) := by
  obtain ⟨_, hl, _, hr⟩ := tendsto_cRiemannSolver_traces ha hC huL huR hh₀
  rw [isCoherentAt_def]; dsimp only; rw [hl, hr]

private lemma standardRiemannSolver_self {a : ℝ} {u : ℝ × ℝ} (hu : u ∈ stateDomain)
    (ha : 0 < a) (ξ : ℝ) : standardRiemannSolver a u u ξ = u := by
  have hmid : laxIntersectionState a u u = u := by
    refine (laxIntersectionState_unique ha hu hu ?_ ?_).symm
    · rw [mem_forwardLaxGraph_iff]
      exact ⟨mem_stateDomain_iff.mp hu, (forwardLaxCurve_eq_self hu).symm⟩
    · rw [mem_backwardLaxGraph_iff]
      exact ⟨mem_stateDomain_iff.mp hu, (backwardLaxCurve_eq_self hu).symm⟩
  rw [standardRiemannSolver_def]; dsimp only
  rw [hmid]; simp only [le_rfl, ↓reduceIte]
  split_ifs
  · rfl
  · rw [standardRiemannWave2_def]; simp only [le_rfl, ↓reduceIte]; split_ifs <;> rfl

/-- When `cRiemannSolver` is coherent at $(u_\ell, u_r, h_o)$, applying $\mathcal{RS}_{\mathrm{c}}$
to $(u_{\mathrm{c}}^-, u_{\mathrm{c}}^+, h_{\mathrm{c}})$ yields the stationary c-wave step
function taking $(u_{\mathrm{c}}^-, h_{\mathrm{c}})$ for $\xi < 0$ and
$(u_{\mathrm{c}}^+, h_{\mathrm{c}})$ for $\xi \ge 0$. -/
theorem cRiemannSolver_eq_step_of_isCoherentAt {a : ℝ} (ha : 0 < a)
    {C : (ℝ × ℝ) × (ℝ × ℝ) × ℝ → (ℝ × ℝ) × (ℝ × ℝ) × ℝ} (hC : IsCouplingFunction a C)
    {uL uR : ℝ × ℝ} (huL : uL ∈ stateDomain) (huR : uR ∈ stateDomain)
    {h₀ : ℝ} (hh₀ : h₀ ∈ valveModes) (hcoh : IsCoherentAt a C uL uR h₀) (ξ : ℝ) :
    let (ucm, ucp, hc) := C (uL, uR, h₀)
    cRiemannSolver a C ucm ucp hc ξ = if ξ < 0 then (ucm, hc) else (ucp, hc) := by
  dsimp only
  obtain ⟨_, hmDom, _, hpDom, _⟩ := isCouplingFunction_props hC huL huR hh₀
  have hfp := ((isCoherentAt_iff_fixedPoint ha hC huL huR hh₀).mp hcoh).2
  rw [cRiemannSolver_def]; dsimp only; rw [hfp]; dsimp only
  rw [standardRiemannSolver_self hmDom ha ξ, standardRiemannSolver_self hpDom ha ξ]

/-- Equivalence between `IsCoherentCSolution` for the self-similar coupled Riemann evolution and
`IsCoherentAt` for the underlying Riemann datum. -/
theorem isCoherentCSolution_cRiemannEvolution_iff {a : ℝ} (ha : 0 < a)
    {C : (ℝ × ℝ) × (ℝ × ℝ) × ℝ → (ℝ × ℝ) × (ℝ × ℝ) × ℝ} (hC : IsCouplingFunction a C)
    {uL uR : ℝ × ℝ} (huL : uL ∈ stateDomain) (huR : uR ∈ stateDomain)
    {h₀ : ℝ} (hh₀ : h₀ ∈ valveModes) :
    IsCoherentCSolution a C (riemannInitialDatum uL uR) h₀
      (cRiemannFluidEvolution a C uL uR h₀) (cRiemannModeEvolution C uL uR h₀) ↔
        IsCoherentAt a C uL uR h₀ := by
  rw [isCoherentCSolution_def, isCoherentAt_iff_fixedPoint ha hC huL huR hh₀]
  dsimp only
  constructor
  · rintro ⟨_, hae⟩
    have : (ae (volume.restrict (Ioi (0 : ℝ)))).NeBot := ae_neBot.mpr
      (mt Measure.restrict_eq_zero.mp (by rw [Real.volume_Ioi]; exact ENNReal.top_ne_zero))
    obtain ⟨t, htP, ht⟩ := (hae.and (ae_restrict_mem measurableSet_Ioi)).exists
    obtain ⟨_, hl, _, hr⟩ :=
      tendsto_cRiemannFluidEvolution_traces ha hC huL huR hh₀ (Set.mem_Ioi.mp ht)
    have hht : cRiemannModeEvolution C uL uR h₀ t = (C (uL, uR, h₀)).2.2 := by
      rw [cRiemannModeEvolution_def]; simp only [(Set.mem_Ioi.mp ht).not_ge, ↓reduceIte]
    rwa [hl, hr, hht] at htP
  · intro hfp
    refine ⟨isGlobalCSolution_cRiemannEvolution ha hC huL huR hh₀,
      ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_⟩
    obtain ⟨_, hl, _, hr⟩ :=
      tendsto_cRiemannFluidEvolution_traces ha hC huL huR hh₀ (Set.mem_Ioi.mp ht)
    have hht : cRiemannModeEvolution C uL uR h₀ t = (C (uL, uR, h₀)).2.2 := by
      rw [cRiemannModeEvolution_def]; simp only [(Set.mem_Ioi.mp ht).not_ge, ↓reduceIte]
    rwa [hl, hr, hht]

end Papers.arxiv_2610_18242

end
