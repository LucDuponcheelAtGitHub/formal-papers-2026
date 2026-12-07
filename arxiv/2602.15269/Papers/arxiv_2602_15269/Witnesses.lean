module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arian Andam, Hossein Hashemi Doulabi,
   "Operating room planning with pooling downstream beds among specialties: A stochastic
   programming approach", arXiv:2602.15269, https://arxiv.org/abs/2602.15269v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_15269.PoolingAndSensitivity
public import Papers.arxiv_2602_15269.SpecializedAlgorithm

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fin.VecNotation
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Multi-Specialty Hospital Witnesses for Strict Pooling Improvement and Positive VSS

Concrete intended-domain hospital witnesses for Arian Andam and Hossein Hashemi Doulabi,
*Operating room planning with pooling downstream beds among specialties: A stochastic programming
approach* (`arXiv:2602.15269v1`), proved under standard Lean axioms.

## Main declarations

- **Strict bed-pooling improvement (Section 1 line 309, Section 5.2, and Section 6)**:
  `exists_strict_bedPooling_policy_improvement` constructing a non-degenerate 2-specialty,
  2-surgery, 2-room, 2-recovery-unit (`ICU` and `ward`) hospital instance under symmetric Bernoulli
  length-of-stay uncertainty where `FullSharing < MidlevelSharing < NoSharing` holds strictly for
  both stochastic `trueOptimalVal` and SAA `saaOptimalVal`, with strictly positive percentage
  improvements `0 < Imp(Midlevel) < Imp(Full)`.
- **Strict Value of Stochastic Solution (Section 5.4 and Section 6)**:
  `exists_strict_positive_orVSS` constructing a non-degenerate 2-specialty, 2-unit hospital
  instance with an optimal Expected Value Problem solution `dEVP` (`totalScenarioCost dEVP
  (meanScenario μ ξRV) = evpOptimalVal`) achieving strictly positive `orVSS` and `orVSSPercent`.

## Source correspondence

- **Section 1 (`Operating_room_planning_with_pooling_downstream_beds_among_specialties.tex`,
  line 309), Section 5.2 (lines 733–740), and Section 6 (line 1127)**:
  `exists_strict_bedPooling_policy_improvement`.
- **Section 5.4 (line 878 and line 964) and Section 6 (line 1129)**:
  `exists_strict_positive_orVSS`.

## Formalization Notes

None.
-/

public section

open Finset MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2602_15269

/-! ### 1. Strict three-level pooling policy improvement (`Full < Midlevel < NoSharing`) -/

section StrictPoolingImprovement

private noncomputable def poolHospital : ORPlanningProblem (Fin 2) (Fin 2) (Fin 1) (Fin 2) 2 :=
  { mandatory := {0, 1}
    allowedDays := fun _ ↦ {0}
    allowedRooms := fun i ↦ {i}
    totalBeds := ![6, 4]
    sharedFrac := ![1 / 2, 1 / 2]
    dailyWaitCost := ![100, 100]
    earliestDay := ![0, 0]
    dayIndex := fun _ ↦ 0
    specialtyOf := fun i ↦ i
    postponeCost := ![1500, 1500]
    orOpenCost := 400
    minRooms := ![1, 1]
    maxRooms := ![1, 1]
    surgeBedCost := ![100, 50]
    overtimeCost := 10
    regularTime := 480
    maxOvertime := 180 }

private def poolScenario (ω : Bool) : Scenario (Fin 2) (Fin 2) (Fin 1) 2 :=
  { surgeryDur := ![150, 150]
    los := ![![1, 1], ![1, 1]]
    existingBeds := fun s h _ ↦
      if h = 0 then (if ω then (if s = 0 then 4 else 0) else (if s = 0 then 0 else 4)) else 0 }

private def poolBaseD1 (u0 u1 : ℕ) : FirstStageDecision (Fin 2) (Fin 2) (Fin 1) (Fin 2) 2 :=
  { x := fun i r _ ↦ if i = r then 1 else 0
    xPostpone := fun _ ↦ 0
    y := fun _ _ ↦ 1
    z := fun s r _ ↦ if s = r then 1 else 0
    u := ![![u0, 1], ![u1, 1]] }

private lemma poolHospital_firstStage_forced {α : Fin 2 → ℝ}
    {d1 : FirstStageDecision (Fin 2) (Fin 2) (Fin 1) (Fin 2) 2}
    (hf : (poolHospital.withSharedFrac α).IsFirstStageFeasible d1)
    (hc : (poolHospital.withSharedFrac α).IsCanonicalFirstStage d1) :
    d1.x = (fun i r _ ↦ if i = r then 1 else 0) ∧
      d1.xPostpone = (fun _ ↦ 0) ∧
      d1.y = (fun _ _ ↦ 1) ∧
      (poolHospital.withSharedFrac α).firstStageCost d1 = 800 := by
  rcases (isFirstStageFeasible_iff (poolHospital.withSharedFrac α) d1).mp hf with
    ⟨h2, _, h4, h5, _, _, _, _, h10, _⟩
  rcases (isCanonicalFirstStage_iff (poolHospital.withSharedFrac α) d1).mp hc with ⟨hcanX, hcanP⟩
  have hx_diag : ∀ i : Fin 2, d1.x i i 0 = 1 := fun i ↦ by
    have hi : i ∈ (poolHospital.withSharedFrac α).mandatory := by
      simp only [ORPlanningProblem.withSharedFrac_mandatory, poolHospital]
      fin_cases i <;> decide
    simpa [poolHospital] using h2 i hi
  have hx : d1.x = fun i r _ ↦ if i = r then 1 else 0 := by
    ext i r d
    have hd0 : d = 0 := Subsingleton.elim d 0
    subst hd0
    by_cases hir : i = r
    · subst hir; simp [hx_diag i]
    · have hnot : r ∉ (poolHospital.withSharedFrac α).allowedRooms i := by
        simp only [ORPlanningProblem.withSharedFrac_allowedRooms, poolHospital]
        fin_cases i <;> fin_cases r <;> simp at hir ⊢
      simpa [hir] using hcanX i r 0 (Or.inl hnot)
  have hxP : d1.xPostpone = fun _ ↦ 0 := by
    ext i
    have hi : i ∈ (poolHospital.withSharedFrac α).mandatory := by
      simp only [ORPlanningProblem.withSharedFrac_mandatory, poolHospital]
      fin_cases i <;> decide
    exact hcanP i hi
  have hz_diag : ∀ s : Fin 2, 1 ≤ d1.z s s 0 := fun s ↦ by
    have h5s := h5 s s (by simp [poolHospital]) 0 (by simp [poolHospital])
    have hspec : (poolHospital.withSharedFrac α).specialtyOf s = s := by simp [poolHospital]
    rw [hx_diag s, hspec] at h5s
    exact h5s
  have hy : d1.y = fun _ _ ↦ 1 := by
    ext r d
    have hd0 : d = 0 := Subsingleton.elim d 0
    subst hd0
    rcases eq_or_ne r 0 with rfl | hr0
    · have hsum : d1.z 0 0 0 + d1.z 1 0 0 = d1.y 0 0 := by simpa [Fin.sum_univ_two] using h4 0 0
      have hy1 := h10 0 0
      have hz0 := hz_diag 0
      omega
    · obtain rfl : r = 1 := Fin.ext (by omega)
      have hsum : d1.z 0 1 0 + d1.z 1 1 0 = d1.y 1 0 := by simpa [Fin.sum_univ_two] using h4 1 0
      have hy1 := h10 1 0
      have hz1 := hz_diag 1
      omega
  have hcost : (poolHospital.withSharedFrac α).firstStageCost d1 = 800 := by
    rw [firstStageCost_withSharedFrac, firstStageCost_apply, hx, hxP, hy]
    simp [waitingCost_apply, poolHospital, Fin.sum_univ_two]
    norm_num
  exact ⟨hx, hxP, hy, hcost⟩

private lemma poolHospital_feasible_poolBaseD1 {α : Fin 2 → ℝ} {u0 u1 : ℕ}
    (hu0 : (u0 : ℝ) + (u1 : ℝ) ≤ (⌈(1 - α 0) * 6⌉ : ℝ))
    (hu1 : (2 : ℝ) ≤ (⌈(1 - α 1) * 4⌉ : ℝ)) :
    poolBaseD1 u0 u1 ∈ (poolHospital.withSharedFrac α).feasibleFirstStageFinset := by
  rw [mem_feasibleFirstStageFinset_iff]
  refine ⟨?_, ?_⟩
  · rw [isFirstStageFeasible_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i _
      simp only [ORPlanningProblem.withSharedFrac_allowedDays,
        ORPlanningProblem.withSharedFrac_allowedRooms, poolHospital, poolBaseD1]
      fin_cases i <;> decide
    · intro i hi; exfalso
      have hmem : i ∈ (poolHospital.withSharedFrac α).mandatory := by
        simp only [ORPlanningProblem.withSharedFrac_mandatory, poolHospital]
        fin_cases i <;> decide
      exact (mem_optional_iff _ i).mp hi hmem
    · intro r d; fin_cases r <;> fin_cases d <;> simp [poolBaseD1]
    · intro i r hr d _; fin_cases i <;> fin_cases r <;>
        simp [poolHospital, poolBaseD1] at hr ⊢
    · intro s
      simp only [ORPlanningProblem.withSharedFrac_minRooms,
        ORPlanningProblem.withSharedFrac_maxRooms, poolHospital, poolBaseD1]
      fin_cases s <;> decide
    · intro h
      fin_cases h
      · simpa [Fin.sum_univ_two, poolHospital, poolBaseD1] using hu0
      · simpa [Fin.sum_univ_two, poolHospital, poolBaseD1] using (by norm_num; exact hu1 :
          (1 : ℝ) + 1 ≤ (⌈(1 - α 1) * 4⌉ : ℝ))
    · intro i r _ _; fin_cases i <;> fin_cases r <;> simp [poolBaseD1]
    · intro _ _; simp [poolBaseD1]
    · intro _ _; simp [poolBaseD1]
    · intro s r _; fin_cases s <;> fin_cases r <;> simp [poolBaseD1]
  · rw [isCanonicalFirstStage_iff]
    refine ⟨fun i r d hnot ↦ ?_, fun _ _ ↦ rfl⟩
    fin_cases i <;> fin_cases r <;> fin_cases d <;>
      simp [poolHospital, poolBaseD1] at hnot ⊢

private lemma poolHospital_recourse_eq {α : Fin 2 → ℝ} (hα : ∀ h, 0 ≤ α h)
    {d1 : FirstStageDecision (Fin 2) (Fin 2) (Fin 1) (Fin 2) 2}
    (hd1 : d1 ∈ (poolHospital.withSharedFrac α).feasibleFirstStageFinset) (ω : Bool) :
    (poolHospital.withSharedFrac α).recourseValue d1 (poolScenario ω) =
      100 * max (max ((if ω then 5 else 1) - (d1.u 0 0 : ℝ)) 0 +
          max ((if ω then 1 else 5) - (d1.u 1 0 : ℝ)) 0 -
          (⌊α 0 * 6⌋ : ℝ)) 0 +
        50 * max (max (0 - (d1.u 0 1 : ℝ)) 0 + max (0 - (d1.u 1 1 : ℝ)) 0 -
          (⌊α 1 * 4⌋ : ℝ)) 0 := by
  rcases (mem_feasibleFirstStageFinset_iff _ _).mp hd1 with ⟨hf, hc⟩
  obtain ⟨hx, _, _, _⟩ := poolHospital_firstStage_forced hf hc
  have hspec : ∀ s : Fin 2, poolHospital.specialtySurgeries s = {s} := fun s ↦ by
    ext i; fin_cases s <;> fin_cases i <;> simp [poolHospital]
  have hor0 : ∀ r d, (poolHospital.withSharedFrac α).orDuration d1 (poolScenario ω) r d = 150 :=
    fun r d ↦ by
      rw [orDuration_withSharedFrac, orDuration_apply, hx]
      fin_cases r <;> fin_cases d <;> simp [poolHospital, poolScenario]
  have hor_le : ∀ r d, (poolHospital.withSharedFrac α).orDuration d1 (poolScenario ω) r d ≤
      (poolHospital.withSharedFrac α).regularTime +
        (poolHospital.withSharedFrac α).maxOvertime := fun r d ↦ by
    rw [hor0 r d]; simp [poolHospital]; norm_num
  let σ : Fin 2 → Fin 1 → Fin 2 ≃ Fin 2 := fun _ _ ↦ Equiv.refl (Fin 2)
  have hbed : ∀ h, 0 ≤ (poolHospital.withSharedFrac α).surgeBedCost h := fun h ↦ by
    simp only [ORPlanningProblem.withSharedFrac_surgeBedCost]
    fin_cases h <;> norm_num [poolHospital]
  have hot : 0 ≤ (poolHospital.withSharedFrac α).overtimeCost := by
    simp only [ORPlanningProblem.withSharedFrac_overtimeCost]; norm_num [poolHospital]
  have hotMax : 0 ≤ (poolHospital.withSharedFrac α).maxOvertime := by
    simp only [ORPlanningProblem.withSharedFrac_maxOvertime]; norm_num [poolHospital]
  have hshared : ∀ h, 0 ≤ (poolHospital.withSharedFrac α).sharedFrac h := fun h ↦ by
    simp only [ORPlanningProblem.withSharedFrac_sharedFrac]; exact hα h
  rw [(poolHospital.withSharedFrac α).recourseValue_eq_specializedSecondStageSol σ
      hbed hot hotMax hshared hor_le,
    (poolHospital.withSharedFrac α).secondStageObj_specializedSecondStageSol_eq d1
      (poolScenario ω) σ hshared]
  have hot_zero : (∑ d : Fin 1, ∑ r : Fin 2,
      (poolHospital.withSharedFrac α).overtimeCost *
        max ((poolHospital.withSharedFrac α).orDuration d1 (poolScenario ω) r d -
          (poolHospital.withSharedFrac α).regularTime) 0) = 0 := by
    refine sum_eq_zero fun d _ ↦ sum_eq_zero fun r _ ↦ ?_
    rw [hor0 r d]; simp [poolHospital]; norm_num
  rw [hot_zero, add_zero, Fin.sum_univ_two]
  have hlos0 : ∀ i : Fin 2, (poolScenario ω).los i 0 = 1 := fun i ↦ by
    fin_cases i <;> rfl
  have hocc0 : ∀ i : Fin 2, poolHospital.isOccupying (poolScenario ω) i 0 0 0 := fun i ↦ by
    simp [isOccupying_iff, hlos0 i, poolHospital]
  have hocc1 : ∀ i : Fin 2, ¬ poolHospital.isOccupying (poolScenario ω) i 0 1 0 := fun i ↦ by
    simp [isOccupying_iff, hlos0 i, poolHospital]
  have har : ∀ i : Fin 2, poolHospital.allowedRooms i = {i} := fun _ ↦ rfl
  have had : ∀ i : Fin 2, poolHospital.allowedDays i = {0} := fun _ ↦ rfl
  have hdem00 : (poolHospital.withSharedFrac α).patientDemand d1 (poolScenario ω) 0 0 0 =
      if ω then 5 else 1 := by
    rw [patientDemand_withSharedFrac, patientDemand_apply, newPatientDemand_apply, hspec 0,
      Finset.sum_singleton, har 0, Finset.sum_singleton, had 0, Finset.sum_singleton,
      ite_eq_left (hocc0 0), hx]
    cases ω <;> simp [poolScenario]; norm_num
  have hdem10 : (poolHospital.withSharedFrac α).patientDemand d1 (poolScenario ω) 1 0 0 =
      if ω then 1 else 5 := by
    rw [patientDemand_withSharedFrac, patientDemand_apply, newPatientDemand_apply, hspec 1,
      Finset.sum_singleton, har 1, Finset.sum_singleton, had 1, Finset.sum_singleton,
      ite_eq_left (hocc0 1), hx]
    cases ω <;> simp [poolScenario]; norm_num
  have hdem01 : (poolHospital.withSharedFrac α).patientDemand d1 (poolScenario ω) 0 1 0 = 0 := by
    rw [patientDemand_withSharedFrac, patientDemand_apply, newPatientDemand_apply, hspec 0,
      Finset.sum_singleton, har 0, Finset.sum_singleton, had 0, Finset.sum_singleton,
      ite_eq_right (hocc1 0)]
    cases ω <;> simp [poolScenario]
  have hdem11 : (poolHospital.withSharedFrac α).patientDemand d1 (poolScenario ω) 1 1 0 = 0 := by
    rw [patientDemand_withSharedFrac, patientDemand_apply, newPatientDemand_apply, hspec 1,
      Finset.sum_singleton, har 1, Finset.sum_singleton, had 1, Finset.sum_singleton,
      ite_eq_right (hocc1 1)]
    cases ω <;> simp [poolScenario]
  simp only [Fin.sum_univ_one, Fin.sum_univ_two, netBedShortage_apply, sharedPoolBudget_apply,
    hdem00, hdem10, hdem01, hdem11, ORPlanningProblem.withSharedFrac_surgeBedCost,
    ORPlanningProblem.withSharedFrac_sharedFrac, ORPlanningProblem.withSharedFrac_totalBeds]
  simp [poolHospital]

/-- **Strict pooling improvement witness**: on a 2-specialty, 2-surgery, 2-room, 2-unit (`ICU` and
`ward`) hospital instance under symmetric Bernoulli scenario uncertainty (and on its 2-scenario
sample), full bed sharing strictly outperforms midlevel bed sharing, which strictly outperforms no
bed sharing (`800 < 850 < 1000`), yielding strictly positive percentage improvements
`0 < Imp(Midlevel) < Imp(Full)`. -/
theorem exists_strict_bedPooling_policy_improvement :
    ∃ (P : ORPlanningProblem (Fin 2) (Fin 2) (Fin 1) (Fin 2) 2)
      (μ : Measure Bool) (_ : IsProbabilityMeasure μ)
      (ξRV : Bool → Scenario (Fin 2) (Fin 2) (Fin 1) 2)
      (ξSamp : Fin 2 → Scenario (Fin 2) (Fin 2) (Fin 1) 2)
      (hNeNoT : ((P.withSharedFrac noSharingFrac).trueFeasibleFirstStageFinset μ ξRV).Nonempty)
      (hNeMidT :
        ((P.withSharedFrac midlevelSharingFrac).trueFeasibleFirstStageFinset μ ξRV).Nonempty)
      (hNeFullT :
        ((P.withSharedFrac fullSharingFrac).trueFeasibleFirstStageFinset μ ξRV).Nonempty)
      (hNeNoS : ((P.withSharedFrac noSharingFrac).saaFeasibleFirstStageFinset ξSamp).Nonempty)
      (hNeMidS :
        ((P.withSharedFrac midlevelSharingFrac).saaFeasibleFirstStageFinset ξSamp).Nonempty)
      (hNeFullS : ((P.withSharedFrac fullSharingFrac).saaFeasibleFirstStageFinset ξSamp).Nonempty),
      (∀ ω, (ξRV ω).IsNonnegIntegralScenario) ∧
      (P.withSharedFrac fullSharingFrac).trueOptimalVal μ ξRV hNeFullT <
        (P.withSharedFrac midlevelSharingFrac).trueOptimalVal μ ξRV hNeMidT ∧
      (P.withSharedFrac midlevelSharingFrac).trueOptimalVal μ ξRV hNeMidT <
        (P.withSharedFrac noSharingFrac).trueOptimalVal μ ξRV hNeNoT ∧
      (P.withSharedFrac fullSharingFrac).saaOptimalVal ξSamp hNeFullS <
        (P.withSharedFrac midlevelSharingFrac).saaOptimalVal ξSamp hNeMidS ∧
      (P.withSharedFrac midlevelSharingFrac).saaOptimalVal ξSamp hNeMidS <
        (P.withSharedFrac noSharingFrac).saaOptimalVal ξSamp hNeNoS ∧
      0 < policyImprovementPercent
        ((P.withSharedFrac noSharingFrac).trueOptimalVal μ ξRV hNeNoT)
        ((P.withSharedFrac midlevelSharingFrac).trueOptimalVal μ ξRV hNeMidT) ∧
      policyImprovementPercent
        ((P.withSharedFrac noSharingFrac).trueOptimalVal μ ξRV hNeNoT)
        ((P.withSharedFrac midlevelSharingFrac).trueOptimalVal μ ξRV hNeMidT) <
      policyImprovementPercent
        ((P.withSharedFrac noSharingFrac).trueOptimalVal μ ξRV hNeNoT)
        ((P.withSharedFrac fullSharingFrac).trueOptimalVal μ ξRV hNeFullT) := by
  let pHalf : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
  let μHalf : Measure Bool := ProbabilityTheory.bernoulliMeasure true false pHalf
  let ξSamp : Fin 2 → Scenario (Fin 2) (Fin 2) (Fin 1) 2 :=
    fun n ↦ poolScenario (if n = 0 then true else false)
  have hscen : ∀ ω, (poolScenario ω).IsNonnegIntegralScenario := fun ω ↦ by
    rw [isNonnegIntegralScenario_iff]
    intro s h d
    by_cases hh : h = 0
    · cases ω
      · by_cases hs : s = 0
        · exact ⟨0, by simp [poolScenario, hh, hs]⟩
        · exact ⟨4, by simp [poolScenario, hh, hs]⟩
      · by_cases hs : s = 0
        · exact ⟨4, by simp [poolScenario, hh, hs]⟩
        · exact ⟨0, by simp [poolScenario, hh, hs]⟩
    · exact ⟨0, by simp [poolScenario, hh]⟩
  have hdNo : poolBaseD1 3 3 ∈
      (poolHospital.withSharedFrac noSharingFrac).feasibleFirstStageFinset :=
    poolHospital_feasible_poolBaseD1 (by rw [noSharingFrac_apply]; norm_num)
      (by rw [noSharingFrac_apply]; norm_num)
  have hdMid : poolBaseD1 2 1 ∈
      (poolHospital.withSharedFrac midlevelSharingFrac).feasibleFirstStageFinset :=
    poolHospital_feasible_poolBaseD1
      (by rw [midlevelSharingFrac_apply]; norm_num)
      (by rw [midlevelSharingFrac_apply]; norm_num)
  have hdFull : ({ poolBaseD1 0 0 with u := fun _ _ ↦ 0 } :
      FirstStageDecision (Fin 2) (Fin 2) (Fin 1) (Fin 2) 2) ∈
      (poolHospital.withSharedFrac fullSharingFrac).feasibleFirstStageFinset := by
    rw [mem_feasibleFirstStageFinset_iff]
    refine ⟨?_, ?_⟩
    · rw [isFirstStageFeasible_iff]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro i _
        simp only [poolHospital, poolBaseD1, ORPlanningProblem.withSharedFrac_allowedDays,
          ORPlanningProblem.withSharedFrac_allowedRooms]
        fin_cases i <;> decide
      · intro i hi; exfalso
        have hmem : i ∈ (poolHospital.withSharedFrac fullSharingFrac).mandatory := by
          rw [ORPlanningProblem.withSharedFrac_mandatory]; fin_cases i <;> decide
        exact (mem_optional_iff _ i).mp hi hmem
      · intro r d; fin_cases r <;> fin_cases d <;> simp [poolBaseD1]
      · intro i r hr _ _; fin_cases i <;> fin_cases r <;>
          simp [poolHospital, poolBaseD1] at hr ⊢
      · intro s
        simp only [poolHospital, poolBaseD1, ORPlanningProblem.withSharedFrac_minRooms,
          ORPlanningProblem.withSharedFrac_maxRooms]
        fin_cases s <;> decide
      · intro h; fin_cases h <;> simp [poolHospital]
      · intro i r _ _; fin_cases i <;> fin_cases r <;> simp [poolBaseD1]
      · intro _ _; simp [poolBaseD1]
      · intro _ _; simp [poolBaseD1]
      · intro s r _; fin_cases s <;> fin_cases r <;> simp [poolBaseD1]
    · rw [isCanonicalFirstStage_iff]
      refine ⟨fun i r d hnot ↦ ?_, fun _ _ ↦ rfl⟩
      fin_cases i <;> fin_cases r <;> fin_cases d <;>
        simp [poolHospital, poolBaseD1] at hnot ⊢
  have hNeNoT :
      ((poolHospital.withSharedFrac noSharingFrac).trueFeasibleFirstStageFinset μHalf
        poolScenario).Nonempty := by
    refine ⟨poolBaseD1 3 3, (mem_trueFeasibleFirstStageFinset_iff _ _ _ _).mpr ⟨hdNo, ?_⟩⟩
    exact Filter.Eventually.of_forall fun ω ↦ by
      rw [exists_isSecondStageFeasible_iff]
      refine ⟨fun h _ ↦ (poolHospital.withSharedFrac noSharingFrac).sharedPoolBudget_nonneg
          (by rw [ORPlanningProblem.withSharedFrac_sharedFrac, noSharingFrac_apply]),
        fun r d ↦ ⟨by norm_num [poolHospital], ?_⟩⟩
      rw [orDuration_withSharedFrac, orDuration_apply]
      fin_cases r <;> fin_cases d <;> simp [poolHospital, poolBaseD1, poolScenario] <;> norm_num
  have hNeMidT :
      ((poolHospital.withSharedFrac midlevelSharingFrac).trueFeasibleFirstStageFinset μHalf
        poolScenario).Nonempty := by
    refine ⟨poolBaseD1 2 1, (mem_trueFeasibleFirstStageFinset_iff _ _ _ _).mpr ⟨hdMid, ?_⟩⟩
    exact Filter.Eventually.of_forall fun ω ↦ by
      rw [exists_isSecondStageFeasible_iff]
      refine ⟨fun h _ ↦ (poolHospital.withSharedFrac midlevelSharingFrac).sharedPoolBudget_nonneg
          (by
            rw [ORPlanningProblem.withSharedFrac_sharedFrac, midlevelSharingFrac_apply]
            norm_num),
        fun r d ↦ ⟨by norm_num [poolHospital], ?_⟩⟩
      rw [orDuration_withSharedFrac, orDuration_apply]
      fin_cases r <;> fin_cases d <;> simp [poolHospital, poolBaseD1, poolScenario] <;> norm_num
  have hNeFullT :
      ((poolHospital.withSharedFrac fullSharingFrac).trueFeasibleFirstStageFinset μHalf
        poolScenario).Nonempty := by
    refine ⟨{ poolBaseD1 0 0 with u := fun _ _ ↦ 0 },
      (mem_trueFeasibleFirstStageFinset_iff _ _ _ _).mpr ⟨hdFull, ?_⟩⟩
    exact Filter.Eventually.of_forall fun ω ↦ by
      rw [exists_isSecondStageFeasible_iff]
      refine ⟨fun h _ ↦ (poolHospital.withSharedFrac fullSharingFrac).sharedPoolBudget_nonneg
          (by rw [ORPlanningProblem.withSharedFrac_sharedFrac, fullSharingFrac_apply]; norm_num),
        fun r d ↦ ⟨by norm_num [poolHospital], ?_⟩⟩
      rw [orDuration_withSharedFrac, orDuration_apply]
      fin_cases r <;> fin_cases d <;> simp [poolHospital, poolBaseD1, poolScenario] <;> norm_num
  have hNeNoS :
      ((poolHospital.withSharedFrac noSharingFrac).saaFeasibleFirstStageFinset ξSamp).Nonempty := by
    refine ⟨poolBaseD1 3 3, (mem_saaFeasibleFirstStageFinset_iff _ _ _).mpr ⟨hdNo, fun n ↦ ?_⟩⟩
    rw [exists_isSecondStageFeasible_iff]
    refine ⟨fun h _ ↦ (poolHospital.withSharedFrac noSharingFrac).sharedPoolBudget_nonneg
        (by rw [ORPlanningProblem.withSharedFrac_sharedFrac, noSharingFrac_apply]),
      fun r d ↦ ⟨by norm_num [poolHospital], ?_⟩⟩
    rw [orDuration_withSharedFrac, orDuration_apply]
    fin_cases r <;> fin_cases d <;>
      simp [ξSamp, poolHospital, poolBaseD1, poolScenario] <;> norm_num
  have hNeMidS :
      ((poolHospital.withSharedFrac midlevelSharingFrac).saaFeasibleFirstStageFinset
        ξSamp).Nonempty := by
    refine ⟨poolBaseD1 2 1, (mem_saaFeasibleFirstStageFinset_iff _ _ _).mpr ⟨hdMid, fun n ↦ ?_⟩⟩
    rw [exists_isSecondStageFeasible_iff]
    refine ⟨fun h _ ↦ (poolHospital.withSharedFrac midlevelSharingFrac).sharedPoolBudget_nonneg
        (by rw [ORPlanningProblem.withSharedFrac_sharedFrac, midlevelSharingFrac_apply]; norm_num),
      fun r d ↦ ⟨by norm_num [poolHospital], ?_⟩⟩
    rw [orDuration_withSharedFrac, orDuration_apply]
    fin_cases r <;> fin_cases d <;>
      simp [ξSamp, poolHospital, poolBaseD1, poolScenario] <;> norm_num
  have hNeFullS :
      ((poolHospital.withSharedFrac fullSharingFrac).saaFeasibleFirstStageFinset
        ξSamp).Nonempty := by
    refine ⟨{ poolBaseD1 0 0 with u := fun _ _ ↦ 0 },
      (mem_saaFeasibleFirstStageFinset_iff _ _ _).mpr ⟨hdFull, fun n ↦ ?_⟩⟩
    rw [exists_isSecondStageFeasible_iff]
    refine ⟨fun h _ ↦ (poolHospital.withSharedFrac fullSharingFrac).sharedPoolBudget_nonneg
        (by rw [ORPlanningProblem.withSharedFrac_sharedFrac, fullSharingFrac_apply]; norm_num),
      fun r d ↦ ⟨by norm_num [poolHospital], ?_⟩⟩
    rw [orDuration_withSharedFrac, orDuration_apply]
    fin_cases r <;> fin_cases d <;>
      simp [ξSamp, poolHospital, poolBaseD1, poolScenario] <;> norm_num
  have htrue_eq_feas : ∀ (α : Fin 2 → ℝ), (∀ h, 0 ≤ α h) →
      (poolHospital.withSharedFrac α).trueFeasibleFirstStageFinset μHalf poolScenario =
        (poolHospital.withSharedFrac α).feasibleFirstStageFinset := fun α hα ↦ by
    ext d1
    rw [mem_trueFeasibleFirstStageFinset_iff]
    refine ⟨fun h ↦ h.1, fun hd1 ↦ ⟨hd1, Filter.Eventually.of_forall fun ω ↦ ?_⟩⟩
    rw [exists_isSecondStageFeasible_iff]
    refine ⟨fun h _ ↦ (poolHospital.withSharedFrac α).sharedPoolBudget_nonneg
        (by rw [ORPlanningProblem.withSharedFrac_sharedFrac]; exact hα h),
      fun r d ↦ ⟨by norm_num [poolHospital], ?_⟩⟩
    obtain ⟨hx, _, _, _⟩ := poolHospital_firstStage_forced
      ((mem_feasibleFirstStageFinset_iff _ _).mp hd1).1
      ((mem_feasibleFirstStageFinset_iff _ _).mp hd1).2
    rw [orDuration_withSharedFrac, orDuration_apply, hx]
    fin_cases r <;> fin_cases d <;> simp [poolHospital, poolScenario] <;> norm_num
  have hsaa_eq_feas : ∀ (α : Fin 2 → ℝ), (∀ h, 0 ≤ α h) →
      (poolHospital.withSharedFrac α).saaFeasibleFirstStageFinset ξSamp =
        (poolHospital.withSharedFrac α).feasibleFirstStageFinset := fun α hα ↦ by
    ext d1
    rw [mem_saaFeasibleFirstStageFinset_iff]
    refine ⟨fun h ↦ h.1, fun hd1 ↦ ⟨hd1, fun n ↦ ?_⟩⟩
    rw [exists_isSecondStageFeasible_iff]
    refine ⟨fun h _ ↦ (poolHospital.withSharedFrac α).sharedPoolBudget_nonneg
        (by rw [ORPlanningProblem.withSharedFrac_sharedFrac]; exact hα h),
      fun r d ↦ ⟨by norm_num [poolHospital], ?_⟩⟩
    obtain ⟨hx, _, _, _⟩ := poolHospital_firstStage_forced
      ((mem_feasibleFirstStageFinset_iff _ _).mp hd1).1
      ((mem_feasibleFirstStageFinset_iff _ _).mp hd1).2
    rw [orDuration_withSharedFrac, orDuration_apply, hx]
    fin_cases r <;> fin_cases d <;> simp [ξSamp, poolHospital, poolScenario] <;> norm_num
  have hexp_eq_saa : ∀ (α : Fin 2 → ℝ)
      (d1 : FirstStageDecision (Fin 2) (Fin 2) (Fin 1) (Fin 2) 2),
      (poolHospital.withSharedFrac α).expectedTotalCost μHalf poolScenario d1 =
        (poolHospital.withSharedFrac α).saaTotalCost ξSamp d1 := fun α d1 ↦ by
    rw [expectedTotalCost_apply, expectedSecondStageCost_apply,
      ProbabilityTheory.integral_bernoulliMeasure, saaTotalCost_apply, Fintype.card_fin,
      Fin.sum_univ_two, totalScenarioCost_apply, totalScenarioCost_apply]
    simp only [pHalf, ξSamp, ↓reduceIte, Fin.one_eq_zero_iff]
    norm_num
    ring
  have hvalFull : (poolHospital.withSharedFrac fullSharingFrac).trueOptimalVal
      μHalf poolScenario hNeFullT = 800 := by
    have hα : ∀ h : Fin 2, 0 ≤ (fullSharingFrac : Fin 2 → ℝ) h := fun h ↦ by
      rw [fullSharingFrac_apply]; norm_num
    have hdFullT : { poolBaseD1 0 0 with u := fun _ _ ↦ 0 } ∈
        (poolHospital.withSharedFrac fullSharingFrac).trueFeasibleFirstStageFinset μHalf
          poolScenario := by
      rw [htrue_eq_feas _ hα]; exact hdFull
    refine le_antisymm ?_ ?_
    · rw [trueOptimalVal_apply]
      refine (inf'_le _ hdFullT).trans ?_
      rw [expectedTotalCost_apply, expectedSecondStageCost_apply,
        ProbabilityTheory.integral_bernoulliMeasure]
      have hrT := poolHospital_recourse_eq hα hdFull true
      have hrF := poolHospital_recourse_eq hα hdFull false
      have hc1 := (poolHospital_firstStage_forced
        ((mem_feasibleFirstStageFinset_iff _ _).mp hdFull).1
        ((mem_feasibleFirstStageFinset_iff _ _).mp hdFull).2).2.2.2
      rw [hc1, hrT, hrF]
      simp [pHalf]; norm_num
    · rw [trueOptimalVal_apply, le_inf'_iff]
      intro d1 hd1T
      have hd1 : d1 ∈ (poolHospital.withSharedFrac fullSharingFrac).feasibleFirstStageFinset :=
        (poolHospital.withSharedFrac fullSharingFrac).mem_feasibleFirstStageFinset_of_mem_true hd1T
      have hc1 := (poolHospital_firstStage_forced
        ((mem_feasibleFirstStageFinset_iff _ _).mp hd1).1
        ((mem_feasibleFirstStageFinset_iff _ _).mp hd1).2).2.2.2
      rw [expectedTotalCost_apply, expectedSecondStageCost_apply,
        ProbabilityTheory.integral_bernoulliMeasure, hc1]
      have hfeas_all : ∀ ω, ∃ d2,
          (poolHospital.withSharedFrac fullSharingFrac).IsSecondStageFeasible d1
            (poolScenario ω) d2 := fun ω ↦ by
        rw [exists_isSecondStageFeasible_iff]
        refine ⟨fun h _ ↦ (poolHospital.withSharedFrac fullSharingFrac).sharedPoolBudget_nonneg
            (by rw [ORPlanningProblem.withSharedFrac_sharedFrac]; exact hα h),
          fun r d ↦ ⟨by norm_num [poolHospital], ?_⟩⟩
        obtain ⟨hx, _, _, _⟩ := poolHospital_firstStage_forced
          ((mem_feasibleFirstStageFinset_iff _ _).mp hd1).1
          ((mem_feasibleFirstStageFinset_iff _ _).mp hd1).2
        rw [orDuration_withSharedFrac, orDuration_apply, hx]
        fin_cases r <;> fin_cases d <;> simp [poolHospital, poolScenario] <;> norm_num
      have hrecT : 0 ≤ (poolHospital.withSharedFrac fullSharingFrac).recourseValue d1
          (poolScenario true) :=
        (poolHospital.withSharedFrac fullSharingFrac).recourseValue_nonneg d1 _
          (fun h ↦ by
            rw [ORPlanningProblem.withSharedFrac_surgeBedCost]
            fin_cases h <;> norm_num [poolHospital])
          (by rw [ORPlanningProblem.withSharedFrac_overtimeCost]; norm_num [poolHospital])
          (hfeas_all true)
      have hrecF : 0 ≤ (poolHospital.withSharedFrac fullSharingFrac).recourseValue d1
          (poolScenario false) :=
        (poolHospital.withSharedFrac fullSharingFrac).recourseValue_nonneg d1 _
          (fun h ↦ by
            rw [ORPlanningProblem.withSharedFrac_surgeBedCost]
            fin_cases h <;> norm_num [poolHospital])
          (by rw [ORPlanningProblem.withSharedFrac_overtimeCost]; norm_num [poolHospital])
          (hfeas_all false)
      simp only [pHalf, smul_eq_mul]
      linarith
  have hvalMid : (poolHospital.withSharedFrac midlevelSharingFrac).trueOptimalVal
      μHalf poolScenario hNeMidT = 850 := by
    have hα : ∀ h : Fin 2, 0 ≤ (midlevelSharingFrac : Fin 2 → ℝ) h := fun h ↦ by
      rw [midlevelSharingFrac_apply]; norm_num
    have hdMidT : poolBaseD1 2 1 ∈
        (poolHospital.withSharedFrac midlevelSharingFrac).trueFeasibleFirstStageFinset μHalf
          poolScenario := by
      rw [htrue_eq_feas _ hα]; exact hdMid
    have hfl3 : ⌊(midlevelSharingFrac : Fin 2 → ℝ) 0 * 6⌋ = 3 := by
      rw [midlevelSharingFrac_apply]; norm_num
    have hfl2_1 : ⌊(midlevelSharingFrac : Fin 2 → ℝ) 1 * 4⌋ = 2 := by
      rw [midlevelSharingFrac_apply]; norm_num
    refine le_antisymm ?_ ?_
    · rw [trueOptimalVal_apply]
      refine (inf'_le _ hdMidT).trans ?_
      rw [expectedTotalCost_apply, expectedSecondStageCost_apply,
        ProbabilityTheory.integral_bernoulliMeasure]
      have hrT := poolHospital_recourse_eq hα hdMid true
      have hrF := poolHospital_recourse_eq hα hdMid false
      have hc1 := (poolHospital_firstStage_forced
        ((mem_feasibleFirstStageFinset_iff _ _).mp hdMid).1
        ((mem_feasibleFirstStageFinset_iff _ _).mp hdMid).2).2.2.2
      rw [hc1, hrT, hrF, hfl3, hfl2_1]
      simp [poolBaseD1, pHalf]
      norm_num
    · rw [trueOptimalVal_apply, le_inf'_iff]
      intro d1 hd1T
      have hd1 : d1 ∈ (poolHospital.withSharedFrac midlevelSharingFrac).feasibleFirstStageFinset :=
        (poolHospital.withSharedFrac midlevelSharingFrac).mem_feasibleFirstStageFinset_of_mem_true
          hd1T
      rcases (mem_feasibleFirstStageFinset_iff _ _).mp hd1 with ⟨hf, hc⟩
      have hc1 := (poolHospital_firstStage_forced hf hc).2.2.2
      have h7 := ((isFirstStageFeasible_iff _ _).mp hf).2.2.2.2.2.1 0
      have hceil3 : ⌈(1 - (midlevelSharingFrac : Fin 2 → ℝ) 0) *
          ((poolHospital.withSharedFrac midlevelSharingFrac).totalBeds 0 : ℝ)⌉ = 3 := by
        rw [midlevelSharingFrac_apply]; simp [poolHospital]; norm_num
      rw [ORPlanningProblem.withSharedFrac_sharedFrac, hceil3, Fin.sum_univ_two] at h7
      have hu_sum : d1.u 0 0 + d1.u 1 0 ≤ 3 := by exact_mod_cast h7
      rw [expectedTotalCost_apply, expectedSecondStageCost_apply,
        ProbabilityTheory.integral_bernoulliMeasure, hc1,
        poolHospital_recourse_eq hα hd1 true, poolHospital_recourse_eq hα hd1 false, hfl3, hfl2_1]
      simp only [pHalf, smul_eq_mul, ↓reduceIte, Bool.false_eq_true]
      have hw0 : 0 ≤ 50 * max (max (0 - (d1.u 0 1 : ℝ)) 0 + max (0 - (d1.u 1 1 : ℝ)) 0 - 2) 0 :=
        mul_nonneg (by norm_num) (le_max_right _ 0)
      have hsum_rec : 100 ≤
          100 * max (max (5 - (d1.u 0 0 : ℝ)) 0 + max (1 - (d1.u 1 0 : ℝ)) 0 - 3) 0 +
          100 * max (max (1 - (d1.u 0 0 : ℝ)) 0 + max (5 - (d1.u 1 0 : ℝ)) 0 - 3) 0 := by
        have hu0_le : d1.u 0 0 ≤ 3 := by omega
        have hu1_le : d1.u 1 0 ≤ 3 := by omega
        interval_cases h0 : d1.u 0 0 <;> interval_cases h1 : d1.u 1 0
        all_goals first | omega | norm_num
      linarith
  have hvalNo : (poolHospital.withSharedFrac noSharingFrac).trueOptimalVal
      μHalf poolScenario hNeNoT = 1000 := by
    have hα : ∀ h : Fin 2, 0 ≤ (noSharingFrac : Fin 2 → ℝ) h := fun h ↦ by
      rw [noSharingFrac_apply]
    have hdNoT : poolBaseD1 3 3 ∈
        (poolHospital.withSharedFrac noSharingFrac).trueFeasibleFirstStageFinset μHalf
          poolScenario := by
      rw [htrue_eq_feas _ hα]; exact hdNo
    have hfl0 : ⌊(noSharingFrac : Fin 2 → ℝ) 0 * 6⌋ = 0 := by simp
    have hfl0_1 : ⌊(noSharingFrac : Fin 2 → ℝ) 1 * 4⌋ = 0 := by simp
    refine le_antisymm ?_ ?_
    · rw [trueOptimalVal_apply]
      refine (inf'_le _ hdNoT).trans ?_
      rw [expectedTotalCost_apply, expectedSecondStageCost_apply,
        ProbabilityTheory.integral_bernoulliMeasure]
      have hrT := poolHospital_recourse_eq hα hdNo true
      have hrF := poolHospital_recourse_eq hα hdNo false
      have hc1 := (poolHospital_firstStage_forced
        ((mem_feasibleFirstStageFinset_iff _ _).mp hdNo).1
        ((mem_feasibleFirstStageFinset_iff _ _).mp hdNo).2).2.2.2
      rw [hc1, hrT, hrF, hfl0, hfl0_1]
      simp [poolBaseD1, pHalf]
      norm_num
    · rw [trueOptimalVal_apply, le_inf'_iff]
      intro d1 hd1T
      have hd1 : d1 ∈ (poolHospital.withSharedFrac noSharingFrac).feasibleFirstStageFinset :=
        (poolHospital.withSharedFrac noSharingFrac).mem_feasibleFirstStageFinset_of_mem_true hd1T
      rcases (mem_feasibleFirstStageFinset_iff _ _).mp hd1 with ⟨hf, hc⟩
      have hc1 := (poolHospital_firstStage_forced hf hc).2.2.2
      have h7 := ((isFirstStageFeasible_iff _ _).mp hf).2.2.2.2.2.1 0
      have hceil6 : ⌈(1 - (noSharingFrac : Fin 2 → ℝ) 0) *
          ((poolHospital.withSharedFrac noSharingFrac).totalBeds 0 : ℝ)⌉ = 6 := by
        simp [poolHospital]
      rw [ORPlanningProblem.withSharedFrac_sharedFrac, hceil6, Fin.sum_univ_two] at h7
      have hu_sum : d1.u 0 0 + d1.u 1 0 ≤ 6 := by exact_mod_cast h7
      rw [expectedTotalCost_apply, expectedSecondStageCost_apply,
        ProbabilityTheory.integral_bernoulliMeasure, hc1,
        poolHospital_recourse_eq hα hd1 true, poolHospital_recourse_eq hα hd1 false, hfl0, hfl0_1]
      simp only [pHalf, smul_eq_mul, ↓reduceIte, Bool.false_eq_true]
      have hw0 : 0 ≤ 50 * max (max (0 - (d1.u 0 1 : ℝ)) 0 + max (0 - (d1.u 1 1 : ℝ)) 0 - 0) 0 :=
        mul_nonneg (by norm_num) (le_max_right _ 0)
      have hsum_rec : 400 ≤
          100 * max (max (5 - (d1.u 0 0 : ℝ)) 0 + max (1 - (d1.u 1 0 : ℝ)) 0 - 0) 0 +
          100 * max (max (1 - (d1.u 0 0 : ℝ)) 0 + max (5 - (d1.u 1 0 : ℝ)) 0 - 0) 0 := by
        have hu0_le : d1.u 0 0 ≤ 6 := by omega
        have hu1_le : d1.u 1 0 ≤ 6 := by omega
        interval_cases h0 : d1.u 0 0 <;> interval_cases h1 : d1.u 1 0
        all_goals first | omega | norm_num
      linarith
  have hsaa_eq : ∀ (α : Fin 2 → ℝ) (hα : ∀ h, 0 ≤ α h)
      (hNeS : ((poolHospital.withSharedFrac α).saaFeasibleFirstStageFinset ξSamp).Nonempty)
      (hNeT : ((poolHospital.withSharedFrac α).trueFeasibleFirstStageFinset μHalf
        poolScenario).Nonempty),
      (poolHospital.withSharedFrac α).saaOptimalVal ξSamp hNeS =
        (poolHospital.withSharedFrac α).trueOptimalVal μHalf poolScenario hNeT :=
    fun α hα hNeS hNeT ↦ by
      rw [saaOptimalVal_apply, trueOptimalVal_apply]
      exact inf'_congr hNeS ((hsaa_eq_feas α hα).trans (htrue_eq_feas α hα).symm)
        fun d1 _ ↦ (hexp_eq_saa α d1).symm
  refine ⟨poolHospital, μHalf, inferInstance, poolScenario, ξSamp, hNeNoT, hNeMidT, hNeFullT,
    hNeNoS, hNeMidS, hNeFullS, hscen, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hvalFull, hvalMid]; norm_num
  · rw [hvalMid, hvalNo]; norm_num
  · rw [hsaa_eq _ (fun h ↦ by rw [fullSharingFrac_apply]; norm_num) hNeFullS hNeFullT,
      hsaa_eq _ (fun h ↦ by rw [midlevelSharingFrac_apply]; norm_num) hNeMidS hNeMidT,
      hvalFull, hvalMid]
    norm_num
  · rw [hsaa_eq _ (fun h ↦ by rw [midlevelSharingFrac_apply]; norm_num) hNeMidS hNeMidT,
      hsaa_eq _ (fun h ↦ by rw [noSharingFrac_apply]) hNeNoS hNeNoT,
      hvalMid, hvalNo]
    norm_num
  · rw [policyImprovementPercent_apply, hvalNo, hvalMid]; norm_num
  · rw [policyImprovementPercent_apply, policyImprovementPercent_apply, hvalNo, hvalMid, hvalFull]
    norm_num

end StrictPoolingImprovement

/-! ### 2. Strict positive Value of Stochastic Solution (`orVSS > 0`, Section 5.4) -/

section StrictPositiveVSS

private noncomputable def vssHospital : ORPlanningProblem (Fin 2) (Fin 2) (Fin 1) (Fin 2) 2 :=
  { mandatory := {0}
    allowedDays := fun _ ↦ {0}
    allowedRooms := fun i ↦ {i}
    totalBeds := ![4, 4]
    sharedFrac := ![1 / 2, 1 / 2]
    dailyWaitCost := ![100, 100]
    earliestDay := ![0, 0]
    dayIndex := fun _ ↦ 0
    specialtyOf := fun i ↦ i
    postponeCost := ![1000, 180]
    orOpenCost := 50
    minRooms := ![1, 0]
    maxRooms := ![1, 1]
    surgeBedCost := ![400, 100]
    overtimeCost := 10
    regularTime := 480
    maxOvertime := 180 }

private def vssScenario (ω : Bool) : Scenario (Fin 2) (Fin 2) (Fin 1) 2 :=
  { surgeryDur := ![150, 150]
    los := ![![1, 1], ![1, 1]]
    existingBeds := fun s h _ ↦ if h = 0 ∧ s = 1 then (if ω then 3 else 1) else 0 }

private def vssOperateD1 : FirstStageDecision (Fin 2) (Fin 2) (Fin 1) (Fin 2) 2 :=
  { x := fun i r _ ↦ if i = r then 1 else 0
    xPostpone := fun _ ↦ 0
    y := fun _ _ ↦ 1
    z := fun s r _ ↦ if s = r then 1 else 0
    u := ![![1, 1], ![1, 0]] }

private def vssPostponeD1 : FirstStageDecision (Fin 2) (Fin 2) (Fin 1) (Fin 2) 2 :=
  { x := fun i r _ ↦ if i = 0 ∧ r = 0 then 1 else 0
    xPostpone := fun i ↦ if i = 1 then 1 else 0
    y := fun r _ ↦ if r = 0 then 1 else 0
    z := fun s r _ ↦ if s = 0 ∧ r = 0 then 1 else 0
    u := ![![1, 1], ![1, 0]] }

private lemma vssOperateD1_mem : vssOperateD1 ∈ vssHospital.feasibleFirstStageFinset := by
  have hceil : ∀ h : Fin 2, ⌈(1 - vssHospital.sharedFrac h) * (vssHospital.totalBeds h : ℝ)⌉ = 2 :=
    fun h ↦ by fin_cases h <;> rw [Int.ceil_eq_iff] <;> simp [vssHospital] <;> norm_num
  rw [mem_feasibleFirstStageFinset_iff]
  refine ⟨?_, ?_⟩
  · rw [isFirstStageFeasible_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi; obtain rfl : i = 0 := Finset.mem_singleton.mp hi
      simp only [vssHospital, vssOperateD1]; decide
    · intro i hi; have hne : i ≠ 0 := by simpa [vssHospital] using hi
      have hi1 : i = 1 := by omega
      subst hi1; simp only [vssHospital, vssOperateD1]; decide
    · intro r d; fin_cases r <;> fin_cases d <;> simp [vssOperateD1]
    · intro i r hr _ _; fin_cases i <;> fin_cases r <;>
        simp [vssHospital, vssOperateD1] at hr ⊢
    · intro s; fin_cases s <;> (simp only [vssHospital, vssOperateD1]; decide)
    · intro h; rw [hceil h]; fin_cases h <;> simp [vssOperateD1]; norm_num
    · intro i r _ _; fin_cases i <;> fin_cases r <;> simp [vssOperateD1]
    · intro _ _; simp [vssOperateD1]
    · intro _ _; simp [vssOperateD1]
    · intro s r _; fin_cases s <;> fin_cases r <;> simp [vssOperateD1]
  · rw [isCanonicalFirstStage_iff]
    refine ⟨fun i r d hnot ↦ ?_, fun _ _ ↦ rfl⟩
    fin_cases i <;> fin_cases r <;> fin_cases d <;>
      simp [vssHospital, vssOperateD1] at hnot ⊢

private lemma vssPostponeD1_mem : vssPostponeD1 ∈ vssHospital.feasibleFirstStageFinset := by
  have hceil : ∀ h : Fin 2, ⌈(1 - vssHospital.sharedFrac h) * (vssHospital.totalBeds h : ℝ)⌉ = 2 :=
    fun h ↦ by fin_cases h <;> rw [Int.ceil_eq_iff] <;> simp [vssHospital] <;> norm_num
  rw [mem_feasibleFirstStageFinset_iff]
  refine ⟨?_, ?_⟩
  · rw [isFirstStageFeasible_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi; obtain rfl : i = 0 := Finset.mem_singleton.mp hi
      simp only [vssHospital, vssPostponeD1]; decide
    · intro i hi; have hne : i ≠ 0 := by simpa [vssHospital] using hi
      have hi1 : i = 1 := by omega
      subst hi1; simp only [vssHospital, vssPostponeD1]; decide
    · intro r d; fin_cases r <;> fin_cases d <;> simp [vssPostponeD1]
    · intro i r hr _ _; fin_cases i <;> fin_cases r <;>
        simp [vssHospital, vssPostponeD1] at hr ⊢
    · intro s; fin_cases s <;> (simp only [vssHospital, vssPostponeD1]; decide)
    · intro h; rw [hceil h]; fin_cases h <;> simp [vssPostponeD1]; norm_num
    · intro i r _ _; fin_cases i <;> fin_cases r <;> simp [vssPostponeD1]
    · intro i _; fin_cases i <;> simp [vssPostponeD1]
    · intro r _; fin_cases r <;> simp [vssPostponeD1]
    · intro s r _; fin_cases s <;> fin_cases r <;> simp [vssPostponeD1]
  · rw [isCanonicalFirstStage_iff]
    refine ⟨fun i r d hnot ↦ ?_, fun i hi ↦ ?_⟩
    · fin_cases i <;> fin_cases r <;> fin_cases d <;>
        simp [vssHospital, vssPostponeD1] at hnot ⊢
    · obtain rfl : i = 0 := Finset.mem_singleton.mp hi; rfl

private lemma vssHospital_orDuration_le
    (d1 : FirstStageDecision (Fin 2) (Fin 2) (Fin 1) (Fin 2) 2)
    (ξ : Scenario (Fin 2) (Fin 2) (Fin 1) 2) (hdur : ∀ i, ξ.surgeryDur i = 150)
    (hd1 : d1 ∈ vssHospital.feasibleFirstStageFinset) (r : Fin 2) (d : Fin 1) :
    vssHospital.orDuration d1 ξ r d ≤ vssHospital.regularTime + vssHospital.maxOvertime := by
  rcases (mem_feasibleFirstStageFinset_iff _ _).mp hd1 with ⟨hf, hc⟩
  rcases (isFirstStageFeasible_iff _ _).mp hf with ⟨_, _, _, _, _, _, h8, _, _, _⟩
  rcases (isCanonicalFirstStage_iff _ _).mp hc with ⟨hcanX, _⟩
  have hd0 : d = 0 := Subsingleton.elim d 0; subst hd0
  have hx_le : ∀ i : Fin 2, (d1.x i r 0 : ℝ) ≤ 1 := fun i ↦ by
    by_cases hr : r ∈ vssHospital.allowedRooms i
    · exact_mod_cast h8 i r hr 0 (by simp [vssHospital])
    · rw [hcanX i r 0 (Or.inl hr)]; norm_num
  have hor_300 : vssHospital.orDuration d1 ξ r 0 ≤ 300 := by
    rw [orDuration_apply, Fin.sum_univ_two, hdur 0, hdur 1]
    rcases eq_or_ne r 0 with rfl | hr0
    · simp [vssHospital]; linarith [hx_le 0]
    · obtain rfl : r = 1 := Fin.ext (by omega)
      simp [vssHospital]; linarith [hx_le 1]
  have hreg : vssHospital.regularTime = 480 := rfl
  have hmax : vssHospital.maxOvertime = 180 := rfl
  linarith

private lemma vssHospital_recourse_closedForm
    (d1 : FirstStageDecision (Fin 2) (Fin 2) (Fin 1) (Fin 2) 2)
    (ξ : Scenario (Fin 2) (Fin 2) (Fin 1) 2)
    (hlos : ∀ i h, ξ.los i h = 1) (hdur : ∀ i, ξ.surgeryDur i = 150)
    (hd1 : d1 ∈ vssHospital.feasibleFirstStageFinset) :
    vssHospital.recourseValue d1 ξ =
      400 * max (max (ξ.existingBeds 0 0 0 + (d1.x 0 0 0 : ℝ) - (d1.u 0 0 : ℝ)) 0 +
          max (ξ.existingBeds 1 0 0 + (d1.x 1 1 0 : ℝ) - (d1.u 1 0 : ℝ)) 0 - 2) 0 +
        100 * max (max (ξ.existingBeds 0 1 0 - (d1.u 0 1 : ℝ)) 0 +
          max (ξ.existingBeds 1 1 0 - (d1.u 1 1 : ℝ)) 0 - 2) 0 := by
  rcases (mem_feasibleFirstStageFinset_iff _ _).mp hd1 with ⟨hf, hc⟩
  rcases (isFirstStageFeasible_iff _ _).mp hf with ⟨_, _, _, _, _, _, h8, _, _, _⟩
  rcases (isCanonicalFirstStage_iff _ _).mp hc with ⟨hcanX, _⟩
  have hspec : ∀ s : Fin 2, vssHospital.specialtySurgeries s = {s} := fun s ↦ by
    ext i; fin_cases s <;> fin_cases i <;> simp [vssHospital]
  have hor_300 : ∀ r d, vssHospital.orDuration d1 ξ r d ≤ 300 := fun r d ↦ by
    have hd0 : d = 0 := Subsingleton.elim d 0; subst hd0
    have hx_le : ∀ i : Fin 2, (d1.x i r 0 : ℝ) ≤ 1 := fun i ↦ by
      by_cases hr : r ∈ vssHospital.allowedRooms i
      · exact_mod_cast h8 i r hr 0 (by simp [vssHospital])
      · rw [hcanX i r 0 (Or.inl hr)]; norm_num
    rw [orDuration_apply, Fin.sum_univ_two, hdur 0, hdur 1]
    rcases eq_or_ne r 0 with rfl | hr0
    · simp [vssHospital]; linarith [hx_le 0]
    · obtain rfl : r = 1 := Fin.ext (by omega)
      simp [vssHospital]; linarith [hx_le 1]
  have hor_le : ∀ r d, vssHospital.orDuration d1 ξ r d ≤
      vssHospital.regularTime + vssHospital.maxOvertime :=
    fun r d ↦ vssHospital_orDuration_le d1 ξ hdur hd1 r d
  have hor_sub : ∀ r d, max (vssHospital.orDuration d1 ξ r d - vssHospital.regularTime) 0 = 0 :=
    fun r d ↦ max_eq_right (by
      have hor := hor_300 r d
      have hreg : vssHospital.regularTime = 480 := rfl
      linarith)
  let σ : Fin 2 → Fin 1 → Fin 2 ≃ Fin 2 := fun _ _ ↦ Equiv.refl (Fin 2)
  have hbed : ∀ h, 0 ≤ vssHospital.surgeBedCost h := fun h ↦ by
    fin_cases h <;> norm_num [vssHospital]
  have hshared : ∀ h, 0 ≤ vssHospital.sharedFrac h := fun h ↦ by
    fin_cases h <;> norm_num [vssHospital]
  rw [vssHospital.recourseValue_eq_specializedSecondStageSol σ hbed
      (by norm_num [vssHospital]) (by norm_num [vssHospital]) hshared hor_le,
    vssHospital.secondStageObj_specializedSecondStageSol_eq d1 ξ σ hshared]
  have hot_zero : (∑ d : Fin 1, ∑ r : Fin 2,
      vssHospital.overtimeCost *
        max (vssHospital.orDuration d1 ξ r d - vssHospital.regularTime) 0) = 0 := by
    refine sum_eq_zero fun d _ ↦ sum_eq_zero fun r _ ↦ ?_
    rw [hor_sub r d, mul_zero]
  have hfl : ∀ h : Fin 2, vssHospital.sharedPoolBudget h = 2 := fun h ↦ by
    rw [sharedPoolBudget_apply]
    have hfl_int : ⌊vssHospital.sharedFrac h * (vssHospital.totalBeds h : ℝ)⌋ = 2 := by
      fin_cases h <;> rw [Int.floor_eq_iff] <;> simp [vssHospital] <;> norm_num
    rw [hfl_int]; norm_num
  have hocc0 : ∀ i : Fin 2, vssHospital.isOccupying ξ i 0 0 0 := fun i ↦ by
    simp [isOccupying_iff, hlos i 0, vssHospital]
  have hocc1 : ∀ i : Fin 2, ¬ vssHospital.isOccupying ξ i 0 1 0 := fun i ↦ by
    simp [isOccupying_iff, hlos i 0, vssHospital]
  have har : ∀ i : Fin 2, vssHospital.allowedRooms i = {i} := fun _ ↦ rfl
  have had : ∀ i : Fin 2, vssHospital.allowedDays i = {0} := fun _ ↦ rfl
  have hdem0 : ∀ s : Fin 2, vssHospital.patientDemand d1 ξ s 0 0 =
      ξ.existingBeds s 0 0 + (d1.x s s 0 : ℝ) := fun s ↦ by
    rw [patientDemand_apply, newPatientDemand_apply, hspec s, Finset.sum_singleton, har s,
      Finset.sum_singleton, had s, Finset.sum_singleton, ite_eq_left (hocc0 s)]
  have hdem1 : ∀ s : Fin 2, vssHospital.patientDemand d1 ξ s 1 0 = ξ.existingBeds s 1 0 :=
    fun s ↦ by
      rw [patientDemand_apply, newPatientDemand_apply, hspec s, Finset.sum_singleton, har s,
        Finset.sum_singleton, had s, Finset.sum_singleton, ite_eq_right (hocc1 s), Nat.cast_zero,
        add_zero]
  rw [hot_zero, add_zero, Fin.sum_univ_two]
  simp only [Fin.sum_univ_one, Fin.sum_univ_two, netBedShortage_apply, hfl, hdem0, hdem1]
  simp [vssHospital]

/-- **Strict positive VSS witness**: on a 2-specialty, 2-unit (`ICU` and `ward`) hospital instance
under symmetric Bernoulli downstream occupancy uncertainty, `vssOperateD1` is an exact Expected
Value Problem minimizer (`totalScenarioCost dEVP (meanScenario μ ξRV) = evpOptimalVal = 100`), yet
its stochastic evaluation `eevCost = 300` is strictly worse than the stochastic optimum
`trueOptimalVal ≤ 230`, yielding `0 < orVSS` and `0 < orVSSPercent`. -/
theorem exists_strict_positive_orVSS :
    ∃ (P : ORPlanningProblem (Fin 2) (Fin 2) (Fin 1) (Fin 2) 2)
      (μ : Measure Bool) (_ : IsProbabilityMeasure μ)
      (ξRV : Bool → Scenario (Fin 2) (Fin 2) (Fin 1) 2)
      (hNeTrue : (P.trueFeasibleFirstStageFinset μ ξRV).Nonempty)
      (hNeEVP : (P.evpFeasibleFirstStageFinset (meanScenario μ ξRV)).Nonempty)
      (dEVP : FirstStageDecision (Fin 2) (Fin 2) (Fin 1) (Fin 2) 2),
      (∀ ω, (ξRV ω).IsNonnegIntegralScenario) ∧
      dEVP ∈ P.evpFeasibleFirstStageFinset (meanScenario μ ξRV) ∧
      dEVP ∈ P.trueFeasibleFirstStageFinset μ ξRV ∧
      P.totalScenarioCost dEVP (meanScenario μ ξRV) = P.evpOptimalVal μ ξRV hNeEVP ∧
      0 < P.orVSS μ ξRV hNeTrue dEVP ∧
      0 < P.orVSSPercent μ ξRV hNeTrue dEVP := by
  let pHalf : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
  let μHalf : Measure Bool := ProbabilityTheory.bernoulliMeasure true false pHalf
  have hscen : ∀ ω, (vssScenario ω).IsNonnegIntegralScenario := fun ω ↦ by
    rw [isNonnegIntegralScenario_iff]
    intro s h d
    by_cases hh : h = 0 ∧ s = 1
    · cases ω
      · exact ⟨1, by simp [vssScenario, hh]⟩
      · exact ⟨3, by simp [vssScenario, hh]⟩
    · exact ⟨0, by simp [vssScenario, hh]⟩
  have hmean_los : ∀ i h, (meanScenario μHalf vssScenario).los i h = 1 := fun i h ↦ by
    rw [meanScenario_los, ProbabilityTheory.integral_bernoulliMeasure]
    fin_cases i <;> fin_cases h <;> simp [vssScenario, pHalf]
  have hmean_dur : ∀ i, (meanScenario μHalf vssScenario).surgeryDur i = 150 := fun i ↦ by
    rw [meanScenario_surgeryDur, ProbabilityTheory.integral_bernoulliMeasure]
    fin_cases i <;> (simp [vssScenario, pHalf]; norm_num)
  have hmean_eb00 : (meanScenario μHalf vssScenario).existingBeds 0 0 0 = 0 := by
    rw [meanScenario_existingBeds, ProbabilityTheory.integral_bernoulliMeasure]
    simp [vssScenario, pHalf]
  have hmean_eb10 : (meanScenario μHalf vssScenario).existingBeds 1 0 0 = 2 := by
    rw [meanScenario_existingBeds, ProbabilityTheory.integral_bernoulliMeasure]
    simp [vssScenario, pHalf]
    norm_num
  have hmean_eb01 : (meanScenario μHalf vssScenario).existingBeds 0 1 0 = 0 := by
    rw [meanScenario_existingBeds, ProbabilityTheory.integral_bernoulliMeasure]
    simp [vssScenario, pHalf]
  have hmean_eb11 : (meanScenario μHalf vssScenario).existingBeds 1 1 0 = 0 := by
    rw [meanScenario_existingBeds, ProbabilityTheory.integral_bernoulliMeasure]
    simp [vssScenario, pHalf]
  have hshared_nn : ∀ h : Fin 2, 0 ≤ vssHospital.sharedFrac h := fun h ↦ by
    fin_cases h <;> norm_num [vssHospital]
  have hlos_vss : ∀ ω i h, (vssScenario ω).los i h = 1 := fun ω i h ↦ by
    fin_cases i <;> fin_cases h <;> rfl
  have hdur_vss : ∀ ω i, (vssScenario ω).surgeryDur i = 150 := fun ω i ↦ by
    fin_cases i <;> rfl
  have htrue_eq_feas :
      vssHospital.trueFeasibleFirstStageFinset μHalf vssScenario =
        vssHospital.feasibleFirstStageFinset := by
    ext d1
    rw [mem_trueFeasibleFirstStageFinset_iff]
    refine ⟨fun h ↦ h.1, fun hd1 ↦ ⟨hd1, Filter.Eventually.of_forall fun ω ↦ ?_⟩⟩
    rw [exists_isSecondStageFeasible_iff]
    exact ⟨fun h _ ↦ vssHospital.sharedPoolBudget_nonneg (hshared_nn h),
      fun r d ↦ ⟨by norm_num [vssHospital],
        vssHospital_orDuration_le d1 (vssScenario ω) (hdur_vss ω) hd1 r d⟩⟩
  have hevp_eq_feas :
      vssHospital.evpFeasibleFirstStageFinset (meanScenario μHalf vssScenario) =
        vssHospital.feasibleFirstStageFinset := by
    ext d1
    rw [mem_evpFeasibleFirstStageFinset_iff]
    refine ⟨fun h ↦ h.1, fun hd1 ↦ ⟨hd1, ?_⟩⟩
    rw [exists_isSecondStageFeasible_iff]
    exact ⟨fun h _ ↦ vssHospital.sharedPoolBudget_nonneg (hshared_nn h),
      fun r d ↦ ⟨by norm_num [vssHospital],
        vssHospital_orDuration_le d1 (meanScenario μHalf vssScenario) hmean_dur hd1 r d⟩⟩
  have hOpT : vssOperateD1 ∈ vssHospital.trueFeasibleFirstStageFinset μHalf vssScenario := by
    rw [htrue_eq_feas]; exact vssOperateD1_mem
  have hPostT : vssPostponeD1 ∈ vssHospital.trueFeasibleFirstStageFinset μHalf vssScenario := by
    rw [htrue_eq_feas]; exact vssPostponeD1_mem
  have hOpEVP :
      vssOperateD1 ∈ vssHospital.evpFeasibleFirstStageFinset (meanScenario μHalf vssScenario) := by
    rw [hevp_eq_feas]; exact vssOperateD1_mem
  let hNeTrue : (vssHospital.trueFeasibleFirstStageFinset μHalf vssScenario).Nonempty :=
    ⟨vssOperateD1, hOpT⟩
  let hNeEVP :
      (vssHospital.evpFeasibleFirstStageFinset (meanScenario μHalf vssScenario)).Nonempty :=
    ⟨vssOperateD1, hOpEVP⟩
  have hopt_set : vssHospital.optional = {1} := by
    ext i; fin_cases i <;> simp [vssHospital]
  have hw_zero_all : ∀ d1 : FirstStageDecision (Fin 2) (Fin 2) (Fin 1) (Fin 2) 2,
      (∑ i : Fin 2, ∑ d ∈ vssHospital.allowedDays i,
        ∑ r ∈ vssHospital.allowedRooms i, vssHospital.waitingCost i d * (d1.x i r d : ℝ)) = 0 :=
    fun d1 ↦ sum_eq_zero fun i _ ↦ sum_eq_zero fun d _ ↦ sum_eq_zero fun r _ ↦ by
      have hd0 : d = 0 := Subsingleton.elim d 0; subst hd0
      fin_cases i <;> simp [waitingCost_apply, vssHospital]
  have hopt_evp_val :
      vssHospital.totalScenarioCost vssOperateD1 (meanScenario μHalf vssScenario) = 100 := by
    rw [totalScenarioCost_apply,
      vssHospital_recourse_closedForm vssOperateD1 _ hmean_los hmean_dur vssOperateD1_mem,
      hmean_eb00, hmean_eb10, hmean_eb01, hmean_eb11, firstStageCost_apply, hw_zero_all, hopt_set,
      Finset.sum_singleton, Fin.sum_univ_two]
    simp [vssHospital, vssOperateD1]
    norm_num
  have hevp_min : vssHospital.evpOptimalVal μHalf vssScenario hNeEVP = 100 := by
    refine le_antisymm ?_ ?_
    · rw [evpOptimalVal_apply]
      exact (inf'_le _ hOpEVP).trans hopt_evp_val.le
    rw [evpOptimalVal_apply, le_inf'_iff]
    intro d1 hd1EVP
    have hd1 : d1 ∈ vssHospital.feasibleFirstStageFinset :=
      vssHospital.mem_feasibleFirstStageFinset_of_mem_evp hd1EVP
    rcases (mem_feasibleFirstStageFinset_iff _ _).mp hd1 with ⟨hf, _⟩
    rcases (isFirstStageFeasible_iff _ _).mp hf with ⟨_, h3, h4, h5, _, _, _, _, _, _⟩
    have hx1_post : d1.x 1 1 0 + d1.xPostpone 1 = 1 := by
      have h3_1 := h3 1 (by rw [hopt_set]; simp)
      simpa [vssHospital] using h3_1
    have hy0 : 1 ≤ d1.y 0 0 := by
      have hz0 := h5 0 0 (by simp [vssHospital]) 0 (by simp [vssHospital])
      have h4_0 : d1.z 0 0 0 + d1.z 1 0 0 = d1.y 0 0 := by
        simpa [Fin.sum_univ_two] using h4 0 0
      simp only [vssHospital] at hz0
      have h2 := ((isFirstStageFeasible_iff _ _).mp hf).1 0 (by simp [vssHospital])
      have hx0 : d1.x 0 0 0 = 1 := by simpa [vssHospital] using h2
      omega
    have hy1_ge : d1.x 1 1 0 ≤ d1.y 1 0 := by
      have hz1 := h5 1 1 (by simp [vssHospital]) 0 (by simp [vssHospital])
      have h4_1 : d1.z 0 1 0 + d1.z 1 1 0 = d1.y 1 0 := by
        simpa [Fin.sum_univ_two] using h4 1 0
      simp only [vssHospital] at hz1; omega
    have hfeas_mean : ∃ d2,
        vssHospital.IsSecondStageFeasible d1 (meanScenario μHalf vssScenario) d2 := by
      rw [exists_isSecondStageFeasible_iff]
      exact ⟨fun h _ ↦ vssHospital.sharedPoolBudget_nonneg (hshared_nn h),
        fun r d ↦ ⟨by norm_num [vssHospital],
          vssHospital_orDuration_le d1 (meanScenario μHalf vssScenario) hmean_dur hd1 r d⟩⟩
    have hrec_nn : 0 ≤ vssHospital.recourseValue d1 (meanScenario μHalf vssScenario) :=
      vssHospital.recourseValue_nonneg d1 _ (fun h ↦ by fin_cases h <;> norm_num [vssHospital])
        (by norm_num [vssHospital]) hfeas_mean
    have hx1_post_r : (d1.x 1 1 0 : ℝ) + (d1.xPostpone 1 : ℝ) = 1 := by exact_mod_cast hx1_post
    have hx1_le_r : (d1.x 1 1 0 : ℝ) ≤ 1 := by
      have : (0 : ℝ) ≤ d1.xPostpone 1 := Nat.cast_nonneg _
      linarith
    have hy0_r : (1 : ℝ) ≤ d1.y 0 0 := by exact_mod_cast hy0
    have hy1_r : (d1.x 1 1 0 : ℝ) ≤ d1.y 1 0 := by exact_mod_cast hy1_ge
    have hpost1 : vssHospital.postponeCost 1 = 180 := by norm_num [vssHospital]
    have horc : vssHospital.orOpenCost = 50 := rfl
    rw [totalScenarioCost_apply, firstStageCost_apply, hw_zero_all, zero_add, hopt_set,
      Finset.sum_singleton, Fin.sum_univ_two]
    simp only [Fin.sum_univ_one, hpost1, horc]
    linarith
  have heev_val : vssHospital.eevCost μHalf vssScenario vssOperateD1 = 300 := by
    rw [eevCost_apply, expectedTotalCost_apply, expectedSecondStageCost_apply,
      ProbabilityTheory.integral_bernoulliMeasure,
      vssHospital_recourse_closedForm vssOperateD1 (vssScenario true)
        (hlos_vss true) (hdur_vss true) vssOperateD1_mem,
      vssHospital_recourse_closedForm vssOperateD1 (vssScenario false)
        (hlos_vss false) (hdur_vss false) vssOperateD1_mem,
      firstStageCost_apply, hw_zero_all, hopt_set, Finset.sum_singleton, Fin.sum_univ_two]
    simp [vssHospital, vssOperateD1, vssScenario, pHalf]
    norm_num
  have hpost_val : vssHospital.expectedTotalCost μHalf vssScenario vssPostponeD1 = 230 := by
    rw [expectedTotalCost_apply, expectedSecondStageCost_apply,
      ProbabilityTheory.integral_bernoulliMeasure,
      vssHospital_recourse_closedForm vssPostponeD1 (vssScenario true)
        (hlos_vss true) (hdur_vss true) vssPostponeD1_mem,
      vssHospital_recourse_closedForm vssPostponeD1 (vssScenario false)
        (hlos_vss false) (hdur_vss false) vssPostponeD1_mem,
      firstStageCost_apply, hw_zero_all, hopt_set, Finset.sum_singleton, Fin.sum_univ_two]
    simp [vssHospital, vssPostponeD1, vssScenario, pHalf]
    norm_num
  have htrue_le : vssHospital.trueOptimalVal μHalf vssScenario hNeTrue ≤ 230 := by
    rw [trueOptimalVal_apply]
    exact (inf'_le _ hPostT).trans hpost_val.le
  have hvss_pos : 0 < vssHospital.orVSS μHalf vssScenario hNeTrue vssOperateD1 := by
    rw [orVSS_apply, heev_val]
    linarith
  have hvss_pct_pos : 0 < vssHospital.orVSSPercent μHalf vssScenario hNeTrue vssOperateD1 := by
    rw [orVSSPercent_apply, heev_val]
    linarith
  exact ⟨vssHospital, μHalf, inferInstance, vssScenario, hNeTrue, hNeEVP, vssOperateD1, hscen,
    hOpEVP, hOpT, hopt_evp_val.trans hevp_min.symm, hvss_pos, hvss_pct_pos⟩

end StrictPositiveVSS

end Papers.arxiv_2602_15269
