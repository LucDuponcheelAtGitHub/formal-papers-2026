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

public import PaperLib.Optimization.LinearProgramming.CapacityPooling
public import Papers.arxiv_2602_15269.SampleAverage

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Bed-Pooling Policy Monotonicity and Parameter Sensitivity Scaling

Formalization of downstream bed-sharing policy monotonicity (Section 5.2 and Section 6) and
sensitivity analysis parameter scaling (Section 5.5) for Arian Andam and Hossein Hashemi Doulabi,
*Operating room planning with pooling downstream beds among specialties: A stochastic programming
approach* (`arXiv:2602.15269v1`), proved under standard Lean axioms.

## Main declarations

- **Bed-sharing policies & monotonicity (Sections 5.2 and 6)**:
  `ORPlanningProblem.withSharedFrac`, `noSharingFrac`, `midlevelSharingFrac`, `fullSharingFrac`,
  `policyImprovementPercent`, `policyImprovementPercent_nonneg`,
  `policyImprovementPercent_le_of_le`, `ORPlanningProblem.exists_transfer_of_sharedFrac_le`,
  `ORPlanningProblem.recourseValue_transfer_of_sharedFrac_le`,
  `ORPlanningProblem.feasibleFirstStageFinset_nonempty_of_sharedFrac_le`,
  `ORPlanningProblem.trueFeasibleFirstStageFinset_nonempty_of_sharedFrac_le`,
  `ORPlanningProblem.saaFeasibleFirstStageFinset_nonempty_of_sharedFrac_le`,
  `ORPlanningProblem.trueOptimalVal_antitone_sharedFrac`,
  `ORPlanningProblem.saaOptimalVal_antitone_sharedFrac`,
  `ORPlanningProblem.trueOptimalVal_pooling_policy_chain`,
  `ORPlanningProblem.saaOptimalVal_pooling_policy_chain`,
  `ORPlanningProblem.policyImprovementPercent_midlevel_le_full`,
  `ORPlanningProblem.saaPolicyImprovementPercent_midlevel_le_full`.
- **Sensitivity scaling (Section 5.5)**: `ORPlanningProblem.scaleCosts`,
  `Scenario.scaleUncertainty`, `Scenario.cumLos_scaleUncertainty`,
  `ORPlanningProblem.orDuration_scaleUncertainty`,
  `ORPlanningProblem.orDuration_scaleUncertainty_mono`,
  `ORPlanningProblem.firstStageCost_scaleCosts_mono`,
  `ORPlanningProblem.secondStageObj_scaleCosts_mono`,
  `ORPlanningProblem.expectedTotalCost_scaleCosts_uniform`.

## Source correspondence

- **Section 5.2 (`Operating_room_planning_with_pooling_downstream_beds_among_specialties.tex`,
  lines 733–740) and Section 6 (line 1127)**: `withSharedFrac`, `noSharingFrac`,
  `midlevelSharingFrac`, `fullSharingFrac`, `policyImprovementPercent`,
  `exists_transfer_of_sharedFrac_le`, `recourseValue_transfer_of_sharedFrac_le`,
  `trueOptimalVal_antitone_sharedFrac`, `saaOptimalVal_antitone_sharedFrac`,
  `trueOptimalVal_pooling_policy_chain`, `saaOptimalVal_pooling_policy_chain`,
  `policyImprovementPercent_midlevel_le_full`, `saaPolicyImprovementPercent_midlevel_le_full`.
- **Section 5.5 (lines 1028 and 1083)**: `scaleCosts`, `scaleUncertainty`,
  `cumLos_scaleUncertainty`, `orDuration_scaleUncertainty`, `orDuration_scaleUncertainty_mono`,
  `firstStageCost_scaleCosts_mono`, `secondStageObj_scaleCosts_mono`,
  `expectedTotalCost_scaleCosts_uniform`.

## Formalization Notes

None.
-/

public section

open Finset MeasureTheory Set
open scoped Pointwise

namespace Papers.arxiv_2602_15269

/-! ### Bed-sharing policies, transfer lemma, and pooling monotonicity (Sections 5.2 & 6) -/

section PoolingPolicies

variable {ℐ 𝒮 𝒟 ℛ : Type*} {H : ℕ}

/-- Replaces `P.sharedFrac` with `α` while keeping all other planning parameters unchanged. -/
def ORPlanningProblem.withSharedFrac (P : ORPlanningProblem ℐ 𝒮 𝒟 ℛ H) (α : Fin H → ℝ) :
    ORPlanningProblem ℐ 𝒮 𝒟 ℛ H :=
  { P with sharedFrac := α }

namespace ORPlanningProblem

section WithSharedFracSimp

variable (P : ORPlanningProblem ℐ 𝒮 𝒟 ℛ H) (α : Fin H → ℝ)

lemma withSharedFrac_def : P.withSharedFrac α = { P with sharedFrac := α } := by rfl

@[simp] lemma withSharedFrac_mandatory : (P.withSharedFrac α).mandatory = P.mandatory := by rfl
@[simp] lemma withSharedFrac_allowedDays : (P.withSharedFrac α).allowedDays = P.allowedDays := by
  rfl
@[simp] lemma withSharedFrac_allowedRooms :
    (P.withSharedFrac α).allowedRooms = P.allowedRooms := by rfl
@[simp] lemma withSharedFrac_totalBeds : (P.withSharedFrac α).totalBeds = P.totalBeds := by rfl
@[simp] lemma withSharedFrac_sharedFrac : (P.withSharedFrac α).sharedFrac = α := by rfl
@[simp] lemma withSharedFrac_dailyWaitCost :
    (P.withSharedFrac α).dailyWaitCost = P.dailyWaitCost := by rfl
@[simp] lemma withSharedFrac_earliestDay : (P.withSharedFrac α).earliestDay = P.earliestDay := by
  rfl
@[simp] lemma withSharedFrac_dayIndex : (P.withSharedFrac α).dayIndex = P.dayIndex := by rfl
@[simp] lemma withSharedFrac_specialtyOf : (P.withSharedFrac α).specialtyOf = P.specialtyOf := by
  rfl
@[simp] lemma withSharedFrac_postponeCost :
    (P.withSharedFrac α).postponeCost = P.postponeCost := by rfl
@[simp] lemma withSharedFrac_orOpenCost : (P.withSharedFrac α).orOpenCost = P.orOpenCost := by rfl
@[simp] lemma withSharedFrac_minRooms : (P.withSharedFrac α).minRooms = P.minRooms := by rfl
@[simp] lemma withSharedFrac_maxRooms : (P.withSharedFrac α).maxRooms = P.maxRooms := by rfl
@[simp] lemma withSharedFrac_surgeBedCost :
    (P.withSharedFrac α).surgeBedCost = P.surgeBedCost := by rfl
@[simp] lemma withSharedFrac_overtimeCost :
    (P.withSharedFrac α).overtimeCost = P.overtimeCost := by rfl
@[simp] lemma withSharedFrac_regularTime : (P.withSharedFrac α).regularTime = P.regularTime := by
  rfl
@[simp] lemma withSharedFrac_maxOvertime : (P.withSharedFrac α).maxOvertime = P.maxOvertime := by
  rfl

@[simp] lemma optional_withSharedFrac [Fintype ℐ] :
    (P.withSharedFrac α).optional = P.optional := by
  ext i; simp [mem_optional_iff]

@[simp] lemma specialtySurgeries_withSharedFrac [Fintype ℐ] (s : 𝒮) :
    (P.withSharedFrac α).specialtySurgeries s = P.specialtySurgeries s := by
  ext i; simp [mem_specialtySurgeries_iff]

lemma waitingCost_withSharedFrac (i : ℐ) (d : 𝒟) :
    (P.withSharedFrac α).waitingCost i d = P.waitingCost i d := by
  simp only [waitingCost_apply, withSharedFrac_dailyWaitCost, withSharedFrac_dayIndex,
    withSharedFrac_earliestDay]

lemma firstStageCost_withSharedFrac [Fintype ℐ] [Fintype 𝒟] [Fintype ℛ]
    (d1 : FirstStageDecision ℐ 𝒮 𝒟 ℛ H) :
    (P.withSharedFrac α).firstStageCost d1 = P.firstStageCost d1 := by
  simp only [firstStageCost_apply, withSharedFrac_allowedDays, withSharedFrac_allowedRooms,
    waitingCost_withSharedFrac, optional_withSharedFrac, withSharedFrac_postponeCost,
    withSharedFrac_orOpenCost]

lemma isOccupying_withSharedFrac (ξ : Scenario ℐ 𝒮 𝒟 H) (i : ℐ) (d' : 𝒟) (h : Fin H)
    (d : 𝒟) : (P.withSharedFrac α).isOccupying ξ i d' h d ↔ P.isOccupying ξ i d' h d := by
  simp only [isOccupying_iff, withSharedFrac_dayIndex]

lemma newPatientDemand_withSharedFrac [Fintype ℐ] (d1 : FirstStageDecision ℐ 𝒮 𝒟 ℛ H)
    (ξ : Scenario ℐ 𝒮 𝒟 H) (s : 𝒮) (h : Fin H) (d : 𝒟) :
    (P.withSharedFrac α).newPatientDemand d1 ξ s h d = P.newPatientDemand d1 ξ s h d := by
  classical
  simp only [newPatientDemand_apply, specialtySurgeries_withSharedFrac, withSharedFrac_allowedRooms,
    withSharedFrac_allowedDays]
  exact sum_congr rfl fun i _ ↦ sum_congr rfl fun r _ ↦ sum_congr rfl fun d' _ ↦
    if_congr (P.isOccupying_withSharedFrac α ξ i d' h d) rfl rfl

lemma patientDemand_withSharedFrac [Fintype ℐ] (d1 : FirstStageDecision ℐ 𝒮 𝒟 ℛ H)
    (ξ : Scenario ℐ 𝒮 𝒟 H) (s : 𝒮) (h : Fin H) (d : 𝒟) :
    (P.withSharedFrac α).patientDemand d1 ξ s h d = P.patientDemand d1 ξ s h d := by
  simp only [patientDemand_apply, newPatientDemand_withSharedFrac]

lemma orDuration_withSharedFrac [Fintype ℐ] (d1 : FirstStageDecision ℐ 𝒮 𝒟 ℛ H)
    (ξ : Scenario ℐ 𝒮 𝒟 H) (r : ℛ) (d : 𝒟) :
    (P.withSharedFrac α).orDuration d1 ξ r d = P.orDuration d1 ξ r d := by
  rw [orDuration_apply, orDuration_apply]
  refine sum_congr rfl fun i _ ↦ ?_
  by_cases h : d ∈ P.allowedDays i ∧ r ∈ P.allowedRooms i
  · have h' : d ∈ (P.withSharedFrac α).allowedDays i ∧ r ∈ (P.withSharedFrac α).allowedRooms i := h
    rw [ite_eq_left h', ite_eq_left h]
  · have h' :
      ¬ (d ∈ (P.withSharedFrac α).allowedDays i ∧ r ∈ (P.withSharedFrac α).allowedRooms i) := h
    rw [ite_eq_right h', ite_eq_right h]

lemma secondStageObj_withSharedFrac [Fintype 𝒮] [Fintype 𝒟] [Fintype ℛ]
    (d2 : SecondStageDecision 𝒮 𝒟 ℛ H) :
    (P.withSharedFrac α).secondStageObj d2 = P.secondStageObj d2 := by
  simp only [secondStageObj_apply, withSharedFrac_surgeBedCost, withSharedFrac_overtimeCost]

end WithSharedFracSimp

end ORPlanningProblem

/-- No-sharing bed-pooling policy `\alpha_h^{shared} = 0` (Section 5.2, line 734). -/
def noSharingFrac {H : ℕ} : Fin H → ℝ := fun _ ↦ 0

/-- Midlevel-sharing bed-pooling policy `\alpha_h^{shared} = 1/2` (Section 5.2, line 734). -/
noncomputable def midlevelSharingFrac {H : ℕ} : Fin H → ℝ := fun _ ↦ 1 / 2

/-- Full-sharing bed-pooling policy `\alpha_h^{shared} = 1` (Section 5.2, line 734). -/
def fullSharingFrac {H : ℕ} : Fin H → ℝ := fun _ ↦ 1

@[simp, grind =] lemma noSharingFrac_apply {H : ℕ} (h : Fin H) :
    (noSharingFrac : Fin H → ℝ) h = 0 := by rfl

@[simp, grind =] lemma midlevelSharingFrac_apply {H : ℕ} (h : Fin H) :
    (midlevelSharingFrac : Fin H → ℝ) h = 1 / 2 := by rfl

@[simp, grind =] lemma fullSharingFrac_apply {H : ℕ} (h : Fin H) :
    (fullSharingFrac : Fin H → ℝ) h = 1 := by rfl

/-- Percentage improvement `100 * (objBase - objPolicy) / objBase` (Section 5.2, line 738),
expressed via `Optimization.relativeOptimalityGap`. -/
noncomputable def policyImprovementPercent (objBase objPolicy : ℝ) : ℝ :=
  100 * Optimization.relativeOptimalityGap objBase objPolicy

lemma policyImprovementPercent_def (objBase objPolicy : ℝ) :
    policyImprovementPercent objBase objPolicy =
      100 * Optimization.relativeOptimalityGap objBase objPolicy := by rfl

@[simp, grind =] lemma policyImprovementPercent_apply (objBase objPolicy : ℝ) :
    policyImprovementPercent objBase objPolicy = 100 * (objBase - objPolicy) / objBase := by
  rw [policyImprovementPercent_def, Optimization.relativeOptimalityGap_apply, mul_div_assoc]

/-- When `0 < objBase` and `objPolicy ≤ objBase`, `policyImprovementPercent` is nonnegative. -/
theorem policyImprovementPercent_nonneg {objBase objPolicy : ℝ} (hbase : 0 < objBase)
    (hle : objPolicy ≤ objBase) : 0 ≤ policyImprovementPercent objBase objPolicy := by
  rw [policyImprovementPercent_def]
  exact mul_nonneg (by norm_num) (Optimization.relativeOptimalityGap_nonneg hbase hle)

/-- Lower policy objective yields higher percentage improvement when `0 < objBase`. -/
theorem policyImprovementPercent_le_of_le {objBase obj₁ obj₂ : ℝ} (hbase : 0 < objBase)
    (hle : obj₂ ≤ obj₁) :
    policyImprovementPercent objBase obj₁ ≤ policyImprovementPercent objBase obj₂ := by
  rw [policyImprovementPercent_apply, policyImprovementPercent_apply]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by norm_num))
    hbase.le

namespace ORPlanningProblem

section PoolingMonotonicity

variable [Fintype ℐ] [Fintype 𝒮] [Fintype 𝒟] [Fintype ℛ] (P : ORPlanningProblem ℐ 𝒮 𝒟 ℛ H)

private lemma natCeil_one_sub_cast_eq {α : ℝ} (hα : α ≤ 1) (M : ℕ) :
    ((⌈(1 - α) * (M : ℝ)⌉₊ : ℕ) : ℝ) = ((⌈(1 - α) * (M : ℝ)⌉ : ℤ) : ℝ) :=
  mod_cast Int.natCast_ceil_eq_ceil (mul_nonneg (sub_nonneg.mpr hα) (Nat.cast_nonneg M))

private lemma natFloor_cast_eq {α : ℝ} (hα : 0 ≤ α) (M : ℕ) :
    ((⌊α * (M : ℝ)⌋₊ : ℕ) : ℝ) = ((⌊α * (M : ℝ)⌋ : ℤ) : ℝ) :=
  mod_cast Int.natCast_floor_eq_floor (mul_nonneg hα (Nat.cast_nonneg M))

private lemma exists_d1_transfer {α₁ α₂ : Fin H → ℝ}
    (hα : ∀ h, 0 ≤ α₁ h ∧ α₁ h ≤ α₂ h ∧ α₂ h ≤ 1)
    {d1 : FirstStageDecision ℐ 𝒮 𝒟 ℛ H} (hd1 : (P.withSharedFrac α₁).IsFirstStageFeasible d1) :
    ∃ u' : 𝒮 → Fin H → ℕ, (∀ s h, u' s h ≤ d1.u s h) ∧
      (∀ h, ∑ s : 𝒮, d1.u s h + ⌊α₁ h * (P.totalBeds h : ℝ)⌋₊ ≤
        ∑ s : 𝒮, u' s h + ⌊α₂ h * (P.totalBeds h : ℝ)⌋₊) ∧
      FirstStageDecision.canonicalize (P.withSharedFrac α₂) { d1 with u := u' } ∈
        (P.withSharedFrac α₂).feasibleFirstStageFinset ∧
      (P.withSharedFrac α₂).firstStageCost
          (FirstStageDecision.canonicalize (P.withSharedFrac α₂) { d1 with u := u' }) =
        (P.withSharedFrac α₁).firstStageCost d1 := by
  choose u_h hu_le hu_sum using (fun h ↦ by
    obtain ⟨u_h, hle, _, hsum⟩ := Optimization.exists_nat_le_sum_eq_min_of_finset Finset.univ
      (fun s ↦ d1.u s h) ⌈(1 - α₂ h) * (P.totalBeds h : ℝ)⌉₊
    exact ⟨u_h, fun s ↦ hle s (mem_univ s), hsum⟩ :
      ∀ h : Fin H, ∃ u_h : 𝒮 → ℕ, (∀ s, u_h s ≤ d1.u s h) ∧ ∑ s : 𝒮, u_h s =
        min (∑ s : 𝒮, d1.u s h) ⌈(1 - α₂ h) * (P.totalBeds h : ℝ)⌉₊)
  let u' : 𝒮 → Fin H → ℕ := fun s h ↦ u_h h s
  have hcap : ∀ h, ∑ s : 𝒮, d1.u s h + ⌊α₁ h * (P.totalBeds h : ℝ)⌋₊ ≤
      ∑ s : 𝒮, u' s h + ⌊α₂ h * (P.totalBeds h : ℝ)⌋₊ := fun h ↦ by
    have h7 := (isFirstStageFeasible_iff (P.withSharedFrac α₁) d1).mp hd1 |>.2.2.2.2.2.1 h
    rw [withSharedFrac_sharedFrac, withSharedFrac_totalBeds,
      ← natCeil_one_sub_cast_eq ((hα h).2.1.trans (hα h).2.2) _, ← Nat.cast_sum] at h7
    have hK₁ := Nat.cast_le.mp h7
    have h1 := Optimization.natCeil_one_sub_mul_add_natFloor_mul (hα h).1
      ((hα h).2.1.trans (hα h).2.2) (P.totalBeds h)
    have h2 := Optimization.natCeil_one_sub_mul_add_natFloor_mul ((hα h).1.trans (hα h).2.1)
      (hα h).2.2 (P.totalBeds h)
    have hQ12 := Nat.floor_mono
      (mul_le_mul_of_nonneg_right (hα h).2.1 (Nat.cast_nonneg (P.totalBeds h)))
    dsimp only [u']; rw [hu_sum h]
    rcases le_total (∑ s : 𝒮, d1.u s h) ⌈(1 - α₂ h) * (P.totalBeds h : ℝ)⌉₊ with hle | hge
    · rw [min_eq_left hle]; omega
    · rw [min_eq_right hge]; omega
  have hf2 : (P.withSharedFrac α₂).IsFirstStageFeasible
      (FirstStageDecision.canonicalize (P.withSharedFrac α₂) { d1 with u := u' }) := by
    refine isFirstStageFeasible_canonicalize _ ?_
    rcases (isFirstStageFeasible_iff (P.withSharedFrac α₁) d1).mp hd1 with
      ⟨h2, h3, h4, h5, h6, _, h8, h9, h10, h11⟩
    simp only [withSharedFrac_mandatory, withSharedFrac_allowedDays, withSharedFrac_allowedRooms,
      optional_withSharedFrac, withSharedFrac_specialtyOf, withSharedFrac_minRooms,
      withSharedFrac_maxRooms] at h2 h3 h5 h6 h8 h9
    rw [isFirstStageFeasible_iff]
    simp only [withSharedFrac_mandatory, withSharedFrac_allowedDays, withSharedFrac_allowedRooms,
      optional_withSharedFrac, withSharedFrac_specialtyOf, withSharedFrac_minRooms,
      withSharedFrac_maxRooms]
    refine ⟨h2, h3, h4, h5, h6, fun h ↦ ?_, h8, h9, h10, h11⟩
    rw [withSharedFrac_sharedFrac, withSharedFrac_totalBeds,
      ← natCeil_one_sub_cast_eq (hα h).2.2 _, ← Nat.cast_sum]
    exact Nat.cast_le.mpr (by dsimp only [u']; rw [hu_sum h]; exact min_le_right _ _)
  refine ⟨u', fun s h ↦ hu_le h s, hcap, (mem_feasibleFirstStageFinset_iff _ _).mpr
    ⟨hf2, isCanonicalFirstStage_canonicalize _ _⟩, ?_⟩
  rw [firstStageCost_canonicalize, firstStageCost_withSharedFrac, firstStageCost_withSharedFrac]
  simp only [firstStageCost_apply]

private lemma transferred_secondStage_feasible {α₁ α₂ : Fin H → ℝ}
    (hα : ∀ h, 0 ≤ α₁ h ∧ α₁ h ≤ α₂ h ∧ α₂ h ≤ 1)
    {d1 : FirstStageDecision ℐ 𝒮 𝒟 ℛ H} {u' : 𝒮 → Fin H → ℕ} (hle : ∀ s h, u' s h ≤ d1.u s h)
    (hcap : ∀ h, ∑ s : 𝒮, d1.u s h + ⌊α₁ h * (P.totalBeds h : ℝ)⌋₊ ≤
      ∑ s : 𝒮, u' s h + ⌊α₂ h * (P.totalBeds h : ℝ)⌋₊)
    {ξ : Scenario ℐ 𝒮 𝒟 H} {d2 : SecondStageDecision 𝒮 𝒟 ℛ H}
    (hd2 : (P.withSharedFrac α₁).IsSecondStageFeasible d1 ξ d2) :
    let d1' := FirstStageDecision.canonicalize (P.withSharedFrac α₂) { d1 with u := u' }
    let d2' : SecondStageDecision 𝒮 𝒟 ℛ H :=
      { overtime := d2.overtime, surgeBeds := d2.surgeBeds
        sharedBeds := fun s h d ↦ d2.sharedBeds s h d + ((d1.u s h : ℝ) - (u' s h : ℝ)) }
    (P.withSharedFrac α₂).IsSecondStageFeasible d1' ξ d2' ∧
      (P.withSharedFrac α₂).secondStageObj d2' = (P.withSharedFrac α₁).secondStageObj d2 := by
  intro d1' d2'
  have hpd : ∀ s h d, P.patientDemand { d1 with u := u' } ξ s h d = P.patientDemand d1 ξ s h d :=
    fun s h d ↦ by simp only [patientDemand_apply, newPatientDemand_apply]
  have hor : ∀ r d, P.orDuration { d1 with u := u' } ξ r d = P.orDuration d1 ξ r d :=
    fun r d ↦ by simp only [orDuration_apply]
  rw [isSecondStageFeasible_canonicalize, isSecondStageFeasible_iff]
  rcases (isSecondStageFeasible_iff (P.withSharedFrac α₁) d1 ξ d2).mp hd2 with
    ⟨h14, h15, h16, h17, h18, h19⟩
  simp only [patientDemand_withSharedFrac, orDuration_withSharedFrac, withSharedFrac_regularTime,
    withSharedFrac_maxOvertime] at h14 h16 h17 ⊢
  refine ⟨⟨fun s h d ↦ ?_, fun h d ↦ ?_, fun r d ↦ ?_, h17, fun s h d ↦ ?_, h19⟩, ?_⟩
  · rw [hpd s h d]; dsimp only [d2']; linarith [h14 s h d]
  · have h15h := h15 h d
    rw [withSharedFrac_sharedFrac, withSharedFrac_totalBeds, ← natFloor_cast_eq (hα h).1 _]
      at h15h
    rw [withSharedFrac_sharedFrac, withSharedFrac_totalBeds,
      ← natFloor_cast_eq ((hα h).1.trans (hα h).2.1) _]
    have hcap_r : ((∑ s : 𝒮, d1.u s h : ℕ) : ℝ) + (⌊α₁ h * (P.totalBeds h : ℝ)⌋₊ : ℝ) ≤
        ((∑ s : 𝒮, u' s h : ℕ) : ℝ) + (⌊α₂ h * (P.totalBeds h : ℝ)⌋₊ : ℝ) := by
      exact_mod_cast hcap h
    have hsum_eq : ∑ s : 𝒮, d2'.sharedBeds s h d = (∑ s : 𝒮, d2.sharedBeds s h d) +
        ((∑ s : 𝒮, d1.u s h : ℕ) : ℝ) - ((∑ s : 𝒮, u' s h : ℕ) : ℝ) := by
      dsimp only [d2']; simp only [sum_add_distrib, sum_sub_distrib, Nat.cast_sum]; ring
    linarith
  · rw [hor r d]; exact h16 r d
  · dsimp only [d2']; linarith [h18 s h d, (Nat.cast_le (α := ℝ)).mpr (hle s h)]
  · rw [secondStageObj_withSharedFrac, secondStageObj_withSharedFrac]
    simp only [secondStageObj_apply, d2']

/-- Pointwise feasibility and objective transfer under increased bed-sharing `0 ≤ α₁ ≤ α₂ ≤ 1`. -/
theorem exists_transfer_of_sharedFrac_le {α₁ α₂ : Fin H → ℝ}
    (hα : ∀ h, 0 ≤ α₁ h ∧ α₁ h ≤ α₂ h ∧ α₂ h ≤ 1) {d1 : FirstStageDecision ℐ 𝒮 𝒟 ℛ H}
    {ξ : Scenario ℐ 𝒮 𝒟 H} {d2 : SecondStageDecision 𝒮 𝒟 ℛ H}
    (hd1 : (P.withSharedFrac α₁).IsFirstStageFeasible d1)
    (hd2 : (P.withSharedFrac α₁).IsSecondStageFeasible d1 ξ d2) :
    ∃ (d1' : FirstStageDecision ℐ 𝒮 𝒟 ℛ H) (d2' : SecondStageDecision 𝒮 𝒟 ℛ H),
      d1' ∈ (P.withSharedFrac α₂).feasibleFirstStageFinset ∧
      (P.withSharedFrac α₂).firstStageCost d1' = (P.withSharedFrac α₁).firstStageCost d1 ∧
      (P.withSharedFrac α₂).IsSecondStageFeasible d1' ξ d2' ∧
      (P.withSharedFrac α₂).secondStageObj d2' = (P.withSharedFrac α₁).secondStageObj d2 := by
  obtain ⟨u', hle, hcap, hmem, hcost1⟩ := P.exists_d1_transfer hα hd1
  obtain ⟨hd2', hcost2⟩ := P.transferred_secondStage_feasible hα hle hcap hd2
  exact ⟨_, _, hmem, hcost1, hd2', hcost2⟩

omit [Fintype 𝒟] [Fintype ℛ] in
private lemma exists_secondStage_of_transferred {α₁ α₂ : Fin H → ℝ}
    (hα : ∀ h, 0 ≤ α₁ h ∧ α₁ h ≤ α₂ h ∧ α₂ h ≤ 1) {d1 : FirstStageDecision ℐ 𝒮 𝒟 ℛ H}
    {u' : 𝒮 → Fin H → ℕ} {ξ : Scenario ℐ 𝒮 𝒟 H} {d2' : SecondStageDecision 𝒮 𝒟 ℛ H}
    (hd2' : (P.withSharedFrac α₂).IsSecondStageFeasible
      (FirstStageDecision.canonicalize (P.withSharedFrac α₂) { d1 with u := u' }) ξ d2') :
    ∃ d2 : SecondStageDecision 𝒮 𝒟 ℛ H, (P.withSharedFrac α₁).IsSecondStageFeasible d1 ξ d2 := by
  have hor : ∀ r d, P.orDuration { d1 with u := u' } ξ r d = P.orDuration d1 ξ r d :=
    fun r d ↦ by simp only [orDuration_apply]
  rw [isSecondStageFeasible_canonicalize, isSecondStageFeasible_iff] at hd2'
  rcases hd2' with ⟨_, _, h16, h17, _, _⟩
  simp only [orDuration_withSharedFrac, withSharedFrac_regularTime, withSharedFrac_maxOvertime,
    hor] at h16 h17
  let v : 𝒮 → Fin H → 𝒟 → ℝ :=
    fun s h d ↦ max ((P.withSharedFrac α₁).patientDemand d1 ξ s h d - (d1.u s h : ℝ)) 0
  refine ⟨{ overtime := d2'.overtime, sharedBeds := fun _ _ _ ↦ 0, surgeBeds := v }, ?_⟩
  rw [isSecondStageFeasible_iff]
  simp only [orDuration_withSharedFrac, withSharedFrac_regularTime, withSharedFrac_maxOvertime]
  refine ⟨fun s h d ↦ ?_, fun h d ↦ ?_, h16, h17, fun _ _ _ ↦ le_rfl, fun _ _ _ ↦ le_max_right _ _⟩
  · linarith [le_max_left ((P.withSharedFrac α₁).patientDemand d1 ξ s h d - (d1.u s h : ℝ)) 0]
  · rw [sum_const_zero, withSharedFrac_sharedFrac, withSharedFrac_totalBeds]
    exact_mod_cast Int.floor_nonneg.mpr (mul_nonneg (hα h).1 (Nat.cast_nonneg _))

private lemma recourseValue_transfer_with_feas {α₁ α₂ : Fin H → ℝ}
    (hα : ∀ h, 0 ≤ α₁ h ∧ α₁ h ≤ α₂ h ∧ α₂ h ≤ 1)
    {d1 : FirstStageDecision ℐ 𝒮 𝒟 ℛ H} (hd1 : (P.withSharedFrac α₁).IsFirstStageFeasible d1) :
    ∃ d1' ∈ (P.withSharedFrac α₂).feasibleFirstStageFinset,
      (P.withSharedFrac α₂).firstStageCost d1' = (P.withSharedFrac α₁).firstStageCost d1 ∧
      ∀ ξ : Scenario ℐ 𝒮 𝒟 H,
        (∃ d2, (P.withSharedFrac α₁).IsSecondStageFeasible d1 ξ d2) →
          ∃ d2', (P.withSharedFrac α₂).IsSecondStageFeasible d1' ξ d2' := by
  obtain ⟨u', hle, hcap, hmem, hcost1⟩ := P.exists_d1_transfer hα hd1
  refine ⟨_, hmem, hcost1, fun ξ ⟨d2, hd2⟩ ↦ ?_⟩
  exact ⟨_, (P.transferred_secondStage_feasible hα hle hcap hd2).1⟩

/-- Uniform first-stage transfer under `0 ≤ α₁ ≤ α₂ ≤ 1`: constructs a single canonical feasible
`d1'` independent of `ξ` with identical first-stage cost and smaller `recourseValue` for all `ξ`. -/
theorem recourseValue_transfer_of_sharedFrac_le (hbed : ∀ h, 0 ≤ P.surgeBedCost h)
    (hot : 0 ≤ P.overtimeCost) {α₁ α₂ : Fin H → ℝ} (hα : ∀ h, 0 ≤ α₁ h ∧ α₁ h ≤ α₂ h ∧ α₂ h ≤ 1)
    {d1 : FirstStageDecision ℐ 𝒮 𝒟 ℛ H} (hd1 : (P.withSharedFrac α₁).IsFirstStageFeasible d1) :
    ∃ d1' ∈ (P.withSharedFrac α₂).feasibleFirstStageFinset,
      (P.withSharedFrac α₂).firstStageCost d1' = (P.withSharedFrac α₁).firstStageCost d1 ∧
      (∀ ξ : Scenario ℐ 𝒮 𝒟 H,
        (∃ d2, (P.withSharedFrac α₁).IsSecondStageFeasible d1 ξ d2) →
          ∃ d2', (P.withSharedFrac α₂).IsSecondStageFeasible d1' ξ d2') ∧
      ∀ ξ : Scenario ℐ 𝒮 𝒟 H,
        (P.withSharedFrac α₂).recourseValue d1' ξ ≤ (P.withSharedFrac α₁).recourseValue d1 ξ := by
  obtain ⟨u', hle, hcap, hmem, hcost1⟩ := P.exists_d1_transfer hα hd1
  let d1' := FirstStageDecision.canonicalize (P.withSharedFrac α₂) { d1 with u := u' }
  refine ⟨d1', hmem, hcost1, fun ξ ⟨d2, hd2⟩ ↦
      ⟨_, (P.transferred_secondStage_feasible hα hle hcap hd2).1⟩, fun ξ ↦ ?_⟩
  rw [recourseValue_apply, recourseValue_apply]
  by_cases hne : ∃ d2, (P.withSharedFrac α₁).IsSecondStageFeasible d1 ξ d2
  · obtain ⟨d2₀, hd2₀⟩ := hne
    refine csInf_le_csInf ((P.withSharedFrac α₂).bddBelow_secondStageObj d1' ξ hbed hot)
      ⟨_, d2₀, hd2₀, rfl⟩ fun y ⟨d2, hd2, hy⟩ ↦ ?_
    obtain ⟨hd2', hcost2⟩ := P.transferred_secondStage_feasible hα hle hcap hd2
    exact ⟨_, hd2', hy ▸ hcost2⟩
  · have hne2 : ¬ ∃ d2', (P.withSharedFrac α₂).IsSecondStageFeasible d1' ξ d2' :=
      fun ⟨d2', hd2'⟩ ↦ hne (P.exists_secondStage_of_transferred hα hd2')
    have hs1 : (fun d2 ↦ (P.withSharedFrac α₁).secondStageObj d2) ''
        {d2 | (P.withSharedFrac α₁).IsSecondStageFeasible d1 ξ d2} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨d2, hd2, _⟩ ↦ hne ⟨d2, hd2⟩
    have hs2 : (fun d2' ↦ (P.withSharedFrac α₂).secondStageObj d2') ''
        {d2' | (P.withSharedFrac α₂).IsSecondStageFeasible d1' ξ d2'} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨d2', hd2', _⟩ ↦ hne2 ⟨d2', hd2'⟩
    rw [hs1, hs2]

/-- Increased downstream bed sharing preserves nonemptiness of `feasibleFirstStageFinset`. -/
theorem feasibleFirstStageFinset_nonempty_of_sharedFrac_le
    {α₁ α₂ : Fin H → ℝ} (hα : ∀ h, 0 ≤ α₁ h ∧ α₁ h ≤ α₂ h ∧ α₂ h ≤ 1)
    (hNe₁ : (P.withSharedFrac α₁).feasibleFirstStageFinset.Nonempty) :
    (P.withSharedFrac α₂).feasibleFirstStageFinset.Nonempty := by
  obtain ⟨d1, hd1⟩ := hNe₁
  obtain ⟨u', _, _, hmem, _⟩ :=
    P.exists_d1_transfer hα ((mem_feasibleFirstStageFinset_iff (P.withSharedFrac α₁) d1).mp hd1).1
  exact ⟨FirstStageDecision.canonicalize (P.withSharedFrac α₂) { d1 with u := u' }, hmem⟩

/-- Increased downstream bed sharing preserves nonemptiness of `trueFeasibleFirstStageFinset`. -/
theorem trueFeasibleFirstStageFinset_nonempty_of_sharedFrac_le
    {α₁ α₂ : Fin H → ℝ} (hα : ∀ h, 0 ≤ α₁ h ∧ α₁ h ≤ α₂ h ∧ α₂ h ≤ 1)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (ξRV : Ω → Scenario ℐ 𝒮 𝒟 H)
    (hNe₁ : ((P.withSharedFrac α₁).trueFeasibleFirstStageFinset μ ξRV).Nonempty) :
    ((P.withSharedFrac α₂).trueFeasibleFirstStageFinset μ ξRV).Nonempty := by
  obtain ⟨d1, hd1⟩ := hNe₁
  rw [mem_trueFeasibleFirstStageFinset_iff] at hd1
  obtain ⟨d1', hd1', _, hfeas⟩ := P.recourseValue_transfer_with_feas hα
    ((mem_feasibleFirstStageFinset_iff (P.withSharedFrac α₁) d1).mp hd1.1).1
  refine ⟨d1', (mem_trueFeasibleFirstStageFinset_iff (P.withSharedFrac α₂) μ ξRV d1').mpr
    ⟨hd1', ?_⟩⟩
  filter_upwards [hd1.2] with ω hω
  exact hfeas (ξRV ω) hω

/-- Increased downstream bed sharing preserves nonemptiness of `saaFeasibleFirstStageFinset`. -/
theorem saaFeasibleFirstStageFinset_nonempty_of_sharedFrac_le
    {α₁ α₂ : Fin H → ℝ} (hα : ∀ h, 0 ≤ α₁ h ∧ α₁ h ≤ α₂ h ∧ α₂ h ≤ 1)
    {ι : Type*} (ξSamp : ι → Scenario ℐ 𝒮 𝒟 H)
    (hNe₁ : ((P.withSharedFrac α₁).saaFeasibleFirstStageFinset ξSamp).Nonempty) :
    ((P.withSharedFrac α₂).saaFeasibleFirstStageFinset ξSamp).Nonempty := by
  obtain ⟨d1, hd1⟩ := hNe₁
  rw [mem_saaFeasibleFirstStageFinset_iff] at hd1
  obtain ⟨d1', hd1', _, hfeas⟩ := P.recourseValue_transfer_with_feas hα
    ((mem_feasibleFirstStageFinset_iff (P.withSharedFrac α₁) d1).mp hd1.1).1
  exact ⟨d1', (mem_saaFeasibleFirstStageFinset_iff (P.withSharedFrac α₂) ξSamp d1').mpr
    ⟨hd1', fun n ↦ hfeas (ξSamp n) (hd1.2 n)⟩⟩

/-- **Stochastic bed-pooling monotonicity theorem**: increasing `α₁ ≤ α₂` on `[0, 1]` does not
increase `trueOptimalVal`. -/
theorem trueOptimalVal_antitone_sharedFrac (hbed : ∀ h, 0 ≤ P.surgeBedCost h)
    (hot : 0 ≤ P.overtimeCost) {α₁ α₂ : Fin H → ℝ} (hα : ∀ h, 0 ≤ α₁ h ∧ α₁ h ≤ α₂ h ∧ α₂ h ≤ 1)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (ξRV : Ω → Scenario ℐ 𝒮 𝒟 H)
    (hNe₁ : ((P.withSharedFrac α₁).trueFeasibleFirstStageFinset μ ξRV).Nonempty)
    (hNe₂ : ((P.withSharedFrac α₂).trueFeasibleFirstStageFinset μ ξRV).Nonempty)
    (hint₁ : ∀ d1 ∈ (P.withSharedFrac α₁).trueFeasibleFirstStageFinset μ ξRV,
      Integrable (fun ω ↦ (P.withSharedFrac α₁).recourseValue d1 (ξRV ω)) μ)
    (hint₂ : ∀ d1 ∈ (P.withSharedFrac α₂).trueFeasibleFirstStageFinset μ ξRV,
      Integrable (fun ω ↦ (P.withSharedFrac α₂).recourseValue d1 (ξRV ω)) μ) :
    (P.withSharedFrac α₂).trueOptimalVal μ ξRV hNe₂ ≤
      (P.withSharedFrac α₁).trueOptimalVal μ ξRV hNe₁ := by
  rw [trueOptimalVal_apply, trueOptimalVal_apply, le_inf'_iff]; intro d1 hd1
  have hd1' := (mem_trueFeasibleFirstStageFinset_iff (P.withSharedFrac α₁) μ ξRV d1).mp hd1
  obtain ⟨d1', hd1'F, hcost1, hfeas, hrec⟩ := P.recourseValue_transfer_of_sharedFrac_le hbed hot hα
    ((mem_feasibleFirstStageFinset_iff (P.withSharedFrac α₁) d1).mp hd1'.1).1
  have hd1'T : d1' ∈ (P.withSharedFrac α₂).trueFeasibleFirstStageFinset μ ξRV := by
    rw [mem_trueFeasibleFirstStageFinset_iff]
    refine ⟨hd1'F, ?_⟩
    filter_upwards [hd1'.2] with ω hω
    exact hfeas (ξRV ω) hω
  refine (inf'_le ((P.withSharedFrac α₂).expectedTotalCost μ ξRV) hd1'T).trans ?_
  rw [expectedTotalCost_apply, expectedTotalCost_apply, expectedSecondStageCost_apply,
    expectedSecondStageCost_apply, hcost1]
  exact add_le_add_right (integral_mono (hint₂ d1' hd1'T) (hint₁ d1 hd1) fun ω ↦ hrec (ξRV ω)) _

/-- **Finite-sample SAA bed-pooling monotonicity theorem**: increasing `α₁ ≤ α₂` on `[0, 1]` does
not increase `saaOptimalVal`. -/
theorem saaOptimalVal_antitone_sharedFrac (hbed : ∀ h, 0 ≤ P.surgeBedCost h)
    (hot : 0 ≤ P.overtimeCost) {α₁ α₂ : Fin H → ℝ} (hα : ∀ h, 0 ≤ α₁ h ∧ α₁ h ≤ α₂ h ∧ α₂ h ≤ 1)
    {ι : Type*} [Fintype ι] (ξSamp : ι → Scenario ℐ 𝒮 𝒟 H)
    (hNe₁ : ((P.withSharedFrac α₁).saaFeasibleFirstStageFinset ξSamp).Nonempty)
    (hNe₂ : ((P.withSharedFrac α₂).saaFeasibleFirstStageFinset ξSamp).Nonempty) :
    (P.withSharedFrac α₂).saaOptimalVal ξSamp hNe₂ ≤
      (P.withSharedFrac α₁).saaOptimalVal ξSamp hNe₁ := by
  rw [saaOptimalVal_apply, saaOptimalVal_apply, le_inf'_iff]; intro d1 hd1
  have hd1' := (mem_saaFeasibleFirstStageFinset_iff (P.withSharedFrac α₁) ξSamp d1).mp hd1
  obtain ⟨d1', hd1'F, hcost1, hfeas, hrec⟩ := P.recourseValue_transfer_of_sharedFrac_le hbed hot hα
    ((mem_feasibleFirstStageFinset_iff (P.withSharedFrac α₁) d1).mp hd1'.1).1
  have hd1'S : d1' ∈ (P.withSharedFrac α₂).saaFeasibleFirstStageFinset ξSamp :=
    (mem_saaFeasibleFirstStageFinset_iff (P.withSharedFrac α₂) ξSamp d1').mpr
      ⟨hd1'F, fun n ↦ hfeas (ξSamp n) (hd1'.2 n)⟩
  refine (inf'_le (fun d ↦ (P.withSharedFrac α₂).saaTotalCost ξSamp d) hd1'S).trans ?_
  rw [saaTotalCost_apply, saaTotalCost_apply]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun n _ ↦ ?_) (by positivity)
  rw [totalScenarioCost_apply, totalScenarioCost_apply, hcost1]
  exact add_le_add_right (hrec (ξSamp n)) _

private lemma no_le_mid (h : Fin H) : 0 ≤ (noSharingFrac : Fin H → ℝ) h ∧
    (noSharingFrac : Fin H → ℝ) h ≤ (midlevelSharingFrac : Fin H → ℝ) h ∧
    (midlevelSharingFrac : Fin H → ℝ) h ≤ 1 := by
  simp only [noSharingFrac_apply, midlevelSharingFrac_apply]; constructor <;> norm_num

private lemma mid_le_full (h : Fin H) : 0 ≤ (midlevelSharingFrac : Fin H → ℝ) h ∧
    (midlevelSharingFrac : Fin H → ℝ) h ≤ (fullSharingFrac : Fin H → ℝ) h ∧
    (fullSharingFrac : Fin H → ℝ) h ≤ 1 := by
  simp only [midlevelSharingFrac_apply, fullSharingFrac_apply]; constructor <;> norm_num

/-- **Pooling policy ordering (stochastic)**: `Opt(FullSharing) ≤ Opt(MidlevelSharing) ≤
Opt(NoSharing)` (Section 5.2, Table 2; Section 6, line 1127). -/
theorem trueOptimalVal_pooling_policy_chain (hbed : ∀ h, 0 ≤ P.surgeBedCost h)
    (hot : 0 ≤ P.overtimeCost) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ξRV : Ω → Scenario ℐ 𝒮 𝒟 H)
    (hNeNo : ((P.withSharedFrac noSharingFrac).trueFeasibleFirstStageFinset μ ξRV).Nonempty)
    (hNeMid : ((P.withSharedFrac midlevelSharingFrac).trueFeasibleFirstStageFinset μ ξRV).Nonempty)
    (hNeFull : ((P.withSharedFrac fullSharingFrac).trueFeasibleFirstStageFinset μ ξRV).Nonempty)
    (hintNo : ∀ d1 ∈ (P.withSharedFrac noSharingFrac).trueFeasibleFirstStageFinset μ ξRV,
      Integrable (fun ω ↦ (P.withSharedFrac noSharingFrac).recourseValue d1 (ξRV ω)) μ)
    (hintMid : ∀ d1 ∈ (P.withSharedFrac midlevelSharingFrac).trueFeasibleFirstStageFinset μ ξRV,
      Integrable (fun ω ↦ (P.withSharedFrac midlevelSharingFrac).recourseValue d1 (ξRV ω)) μ)
    (hintFull : ∀ d1 ∈ (P.withSharedFrac fullSharingFrac).trueFeasibleFirstStageFinset μ ξRV,
      Integrable (fun ω ↦ (P.withSharedFrac fullSharingFrac).recourseValue d1 (ξRV ω)) μ) :
    (P.withSharedFrac fullSharingFrac).trueOptimalVal μ ξRV hNeFull ≤
        (P.withSharedFrac midlevelSharingFrac).trueOptimalVal μ ξRV hNeMid ∧
      (P.withSharedFrac midlevelSharingFrac).trueOptimalVal μ ξRV hNeMid ≤
        (P.withSharedFrac noSharingFrac).trueOptimalVal μ ξRV hNeNo :=
  ⟨P.trueOptimalVal_antitone_sharedFrac hbed hot mid_le_full μ ξRV hNeMid hNeFull hintMid hintFull,
    P.trueOptimalVal_antitone_sharedFrac hbed hot no_le_mid μ ξRV hNeNo hNeMid hintNo hintMid⟩

/-- **Pooling policy ordering (SAA)**: `SAA_Opt(FullSharing) ≤ SAA_Opt(MidlevelSharing) ≤
SAA_Opt(NoSharing)` for any finite scenario sample `ξSamp` (Section 5.2). -/
theorem saaOptimalVal_pooling_policy_chain (hbed : ∀ h, 0 ≤ P.surgeBedCost h)
    (hot : 0 ≤ P.overtimeCost) {ι : Type*} [Fintype ι] (ξSamp : ι → Scenario ℐ 𝒮 𝒟 H)
    (hNeNo : ((P.withSharedFrac noSharingFrac).saaFeasibleFirstStageFinset ξSamp).Nonempty)
    (hNeMid : ((P.withSharedFrac midlevelSharingFrac).saaFeasibleFirstStageFinset ξSamp).Nonempty)
    (hNeFull : ((P.withSharedFrac fullSharingFrac).saaFeasibleFirstStageFinset ξSamp).Nonempty) :
    (P.withSharedFrac fullSharingFrac).saaOptimalVal ξSamp hNeFull ≤
        (P.withSharedFrac midlevelSharingFrac).saaOptimalVal ξSamp hNeMid ∧
      (P.withSharedFrac midlevelSharingFrac).saaOptimalVal ξSamp hNeMid ≤
        (P.withSharedFrac noSharingFrac).saaOptimalVal ξSamp hNeNo :=
  ⟨P.saaOptimalVal_antitone_sharedFrac hbed hot mid_le_full ξSamp hNeMid hNeFull,
    P.saaOptimalVal_antitone_sharedFrac hbed hot no_le_mid ξSamp hNeNo hNeMid⟩

/-- Full-sharing achieves at least as large a stochastic percentage improvement over no-sharing as
midlevel-sharing whenever the no-sharing optimum is positive (Section 5.2, line 740). -/
theorem policyImprovementPercent_midlevel_le_full (hbed : ∀ h, 0 ≤ P.surgeBedCost h)
    (hot : 0 ≤ P.overtimeCost) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ξRV : Ω → Scenario ℐ 𝒮 𝒟 H)
    (hNeNo : ((P.withSharedFrac noSharingFrac).trueFeasibleFirstStageFinset μ ξRV).Nonempty)
    (hNeMid : ((P.withSharedFrac midlevelSharingFrac).trueFeasibleFirstStageFinset μ ξRV).Nonempty)
    (hNeFull : ((P.withSharedFrac fullSharingFrac).trueFeasibleFirstStageFinset μ ξRV).Nonempty)
    (hintNo : ∀ d1 ∈ (P.withSharedFrac noSharingFrac).trueFeasibleFirstStageFinset μ ξRV,
      Integrable (fun ω ↦ (P.withSharedFrac noSharingFrac).recourseValue d1 (ξRV ω)) μ)
    (hintMid : ∀ d1 ∈ (P.withSharedFrac midlevelSharingFrac).trueFeasibleFirstStageFinset μ ξRV,
      Integrable (fun ω ↦ (P.withSharedFrac midlevelSharingFrac).recourseValue d1 (ξRV ω)) μ)
    (hintFull : ∀ d1 ∈ (P.withSharedFrac fullSharingFrac).trueFeasibleFirstStageFinset μ ξRV,
      Integrable (fun ω ↦ (P.withSharedFrac fullSharingFrac).recourseValue d1 (ξRV ω)) μ)
    (hpos : 0 < (P.withSharedFrac noSharingFrac).trueOptimalVal μ ξRV hNeNo) :
    policyImprovementPercent
        ((P.withSharedFrac noSharingFrac).trueOptimalVal μ ξRV hNeNo)
        ((P.withSharedFrac midlevelSharingFrac).trueOptimalVal μ ξRV hNeMid) ≤
      policyImprovementPercent
        ((P.withSharedFrac noSharingFrac).trueOptimalVal μ ξRV hNeNo)
        ((P.withSharedFrac fullSharingFrac).trueOptimalVal μ ξRV hNeFull) :=
  policyImprovementPercent_le_of_le hpos
    (P.trueOptimalVal_pooling_policy_chain hbed hot μ ξRV hNeNo hNeMid hNeFull
      hintNo hintMid hintFull).1

/-- Full-sharing achieves at least as large an SAA percentage improvement over no-sharing as
midlevel-sharing whenever the SAA no-sharing optimum is positive (Section 5.2, line 740). -/
theorem saaPolicyImprovementPercent_midlevel_le_full (hbed : ∀ h, 0 ≤ P.surgeBedCost h)
    (hot : 0 ≤ P.overtimeCost) {ι : Type*} [Fintype ι] (ξSamp : ι → Scenario ℐ 𝒮 𝒟 H)
    (hNeNo : ((P.withSharedFrac noSharingFrac).saaFeasibleFirstStageFinset ξSamp).Nonempty)
    (hNeMid : ((P.withSharedFrac midlevelSharingFrac).saaFeasibleFirstStageFinset ξSamp).Nonempty)
    (hNeFull : ((P.withSharedFrac fullSharingFrac).saaFeasibleFirstStageFinset ξSamp).Nonempty)
    (hpos : 0 < (P.withSharedFrac noSharingFrac).saaOptimalVal ξSamp hNeNo) :
    policyImprovementPercent
        ((P.withSharedFrac noSharingFrac).saaOptimalVal ξSamp hNeNo)
        ((P.withSharedFrac midlevelSharingFrac).saaOptimalVal ξSamp hNeMid) ≤
      policyImprovementPercent
        ((P.withSharedFrac noSharingFrac).saaOptimalVal ξSamp hNeNo)
        ((P.withSharedFrac fullSharingFrac).saaOptimalVal ξSamp hNeFull) :=
  policyImprovementPercent_le_of_le hpos
    (P.saaOptimalVal_pooling_policy_chain hbed hot ξSamp hNeNo hNeMid hNeFull).1

end PoolingMonotonicity

end ORPlanningProblem

end PoolingPolicies

/-! ### Sensitivity analysis scaling (Section 5.5, lines 1028 and 1083) -/

section SensitivityScaling

variable {ℐ 𝒮 𝒟 ℛ : Type*} {H : ℕ}

/-- Scales `(dailyWaitCost, orOpenCost, surgeBedCost, postponeCost, overtimeCost)` by
`(αWait, αOR, αSurge, αPostpone, αOvertime)` (Section 5.5, line 1028). -/
def ORPlanningProblem.scaleCosts (P : ORPlanningProblem ℐ 𝒮 𝒟 ℛ H)
    (αWait αOR αSurge αPostpone αOvertime : ℝ) : ORPlanningProblem ℐ 𝒮 𝒟 ℛ H :=
  { P with
    dailyWaitCost := fun i ↦ αWait * P.dailyWaitCost i
    orOpenCost := αOR * P.orOpenCost
    surgeBedCost := fun h ↦ αSurge * P.surgeBedCost h
    postponeCost := fun i ↦ αPostpone * P.postponeCost i
    overtimeCost := αOvertime * P.overtimeCost }

/-- Scales `surgeryDur` by `αDur` and `los` by `αLOS` (Section 5.5, line 1083). -/
def Scenario.scaleUncertainty (ξ : Scenario ℐ 𝒮 𝒟 H) (αDur αLOS : ℝ) : Scenario ℐ 𝒮 𝒟 H :=
  { ξ with surgeryDur := fun i ↦ αDur * ξ.surgeryDur i, los := fun i h ↦ αLOS * ξ.los i h }

namespace Scenario

variable (ξ : Scenario ℐ 𝒮 𝒟 H) (αDur αLOS : ℝ)

lemma scaleUncertainty_def : ξ.scaleUncertainty αDur αLOS =
    { ξ with surgeryDur := fun i ↦ αDur * ξ.surgeryDur i, los := fun i h ↦ αLOS * ξ.los i h } := by
  rfl

@[simp] lemma scaleUncertainty_surgeryDur (i : ℐ) :
    (ξ.scaleUncertainty αDur αLOS).surgeryDur i = αDur * ξ.surgeryDur i := by rfl

@[simp] lemma scaleUncertainty_los (i : ℐ) (h : Fin H) :
    (ξ.scaleUncertainty αDur αLOS).los i h = αLOS * ξ.los i h := by rfl

@[simp] lemma scaleUncertainty_existingBeds (s : 𝒮) (h : Fin H) (d : 𝒟) :
    (ξ.scaleUncertainty αDur αLOS).existingBeds s h d = ξ.existingBeds s h d := by rfl

/-- Scaling `los` by `αLOS` scales cumulative length of stay `cumLos` by `αLOS`. -/
@[simp] theorem cumLos_scaleUncertainty (i : ℐ) (h : ℕ) :
    (ξ.scaleUncertainty αDur αLOS).cumLos i h = αLOS * ξ.cumLos i h := by
  simp only [cumLos_def, scaleUncertainty_los, mul_sum]
  exact sum_congr rfl fun h' _ ↦ by split_ifs <;> ring

end Scenario

export Scenario (scaleUncertainty scaleUncertainty_def scaleUncertainty_surgeryDur
  scaleUncertainty_los scaleUncertainty_existingBeds cumLos_scaleUncertainty)

namespace ORPlanningProblem

section ScaleSimp

variable (P : ORPlanningProblem ℐ 𝒮 𝒟 ℛ H) (αWait αOR αSurge αPostpone αOvertime : ℝ)

lemma scaleCosts_def : P.scaleCosts αWait αOR αSurge αPostpone αOvertime =
    { P with
      dailyWaitCost := fun i ↦ αWait * P.dailyWaitCost i
      orOpenCost := αOR * P.orOpenCost
      surgeBedCost := fun h ↦ αSurge * P.surgeBedCost h
      postponeCost := fun i ↦ αPostpone * P.postponeCost i
      overtimeCost := αOvertime * P.overtimeCost } := by rfl

@[simp] lemma scaleCosts_mandatory :
    (P.scaleCosts αWait αOR αSurge αPostpone αOvertime).mandatory = P.mandatory := by rfl
@[simp] lemma scaleCosts_allowedDays :
    (P.scaleCosts αWait αOR αSurge αPostpone αOvertime).allowedDays = P.allowedDays := by rfl
@[simp] lemma scaleCosts_allowedRooms :
    (P.scaleCosts αWait αOR αSurge αPostpone αOvertime).allowedRooms = P.allowedRooms := by rfl
@[simp] lemma scaleCosts_totalBeds :
    (P.scaleCosts αWait αOR αSurge αPostpone αOvertime).totalBeds = P.totalBeds := by rfl
@[simp] lemma scaleCosts_sharedFrac :
    (P.scaleCosts αWait αOR αSurge αPostpone αOvertime).sharedFrac = P.sharedFrac := by rfl
@[simp] lemma scaleCosts_dailyWaitCost (i : ℐ) :
    (P.scaleCosts αWait αOR αSurge αPostpone αOvertime).dailyWaitCost i =
      αWait * P.dailyWaitCost i := by rfl
@[simp] lemma scaleCosts_earliestDay :
    (P.scaleCosts αWait αOR αSurge αPostpone αOvertime).earliestDay = P.earliestDay := by rfl
@[simp] lemma scaleCosts_dayIndex :
    (P.scaleCosts αWait αOR αSurge αPostpone αOvertime).dayIndex = P.dayIndex := by rfl
@[simp] lemma scaleCosts_specialtyOf :
    (P.scaleCosts αWait αOR αSurge αPostpone αOvertime).specialtyOf = P.specialtyOf := by rfl
@[simp] lemma scaleCosts_postponeCost (i : ℐ) :
    (P.scaleCosts αWait αOR αSurge αPostpone αOvertime).postponeCost i =
      αPostpone * P.postponeCost i := by rfl
@[simp] lemma scaleCosts_orOpenCost :
    (P.scaleCosts αWait αOR αSurge αPostpone αOvertime).orOpenCost = αOR * P.orOpenCost := by rfl
@[simp] lemma scaleCosts_surgeBedCost (h : Fin H) :
    (P.scaleCosts αWait αOR αSurge αPostpone αOvertime).surgeBedCost h =
      αSurge * P.surgeBedCost h := by rfl
@[simp] lemma scaleCosts_overtimeCost :
    (P.scaleCosts αWait αOR αSurge αPostpone αOvertime).overtimeCost =
      αOvertime * P.overtimeCost := by rfl
@[simp] lemma scaleCosts_regularTime :
    (P.scaleCosts αWait αOR αSurge αPostpone αOvertime).regularTime = P.regularTime := by rfl
@[simp] lemma scaleCosts_maxOvertime :
    (P.scaleCosts αWait αOR αSurge αPostpone αOvertime).maxOvertime = P.maxOvertime := by rfl

@[simp] lemma optional_scaleCosts [Fintype ℐ] :
    (P.scaleCosts αWait αOR αSurge αPostpone αOvertime).optional = P.optional := by
  ext i; simp [mem_optional_iff]

@[simp] lemma specialtySurgeries_scaleCosts [Fintype ℐ] (s : 𝒮) :
    (P.scaleCosts αWait αOR αSurge αPostpone αOvertime).specialtySurgeries s =
      P.specialtySurgeries s := by
  ext i; simp [mem_specialtySurgeries_iff]

lemma isOccupying_scaleCosts (ξ : Scenario ℐ 𝒮 𝒟 H) (i : ℐ) (d' : 𝒟) (h : Fin H)
    (d : 𝒟) :
    (P.scaleCosts αWait αOR αSurge αPostpone αOvertime).isOccupying ξ i d' h d ↔
      P.isOccupying ξ i d' h d := by
  simp only [isOccupying_iff, scaleCosts_dayIndex]

lemma newPatientDemand_scaleCosts [Fintype ℐ] (d1 : FirstStageDecision ℐ 𝒮 𝒟 ℛ H)
    (ξ : Scenario ℐ 𝒮 𝒟 H) (s : 𝒮) (h : Fin H) (d : 𝒟) :
    (P.scaleCosts αWait αOR αSurge αPostpone αOvertime).newPatientDemand d1 ξ s h d =
      P.newPatientDemand d1 ξ s h d := by
  classical
  simp only [newPatientDemand_apply, specialtySurgeries_scaleCosts, scaleCosts_allowedRooms,
    scaleCosts_allowedDays]
  exact sum_congr rfl fun i _ ↦ sum_congr rfl fun r _ ↦ sum_congr rfl fun d' _ ↦
    if_congr (P.isOccupying_scaleCosts αWait αOR αSurge αPostpone αOvertime ξ i d' h d) rfl rfl

lemma patientDemand_scaleCosts [Fintype ℐ] (d1 : FirstStageDecision ℐ 𝒮 𝒟 ℛ H)
    (ξ : Scenario ℐ 𝒮 𝒟 H) (s : 𝒮) (h : Fin H) (d : 𝒟) :
    (P.scaleCosts αWait αOR αSurge αPostpone αOvertime).patientDemand d1 ξ s h d =
      P.patientDemand d1 ξ s h d := by
  simp only [patientDemand_apply, newPatientDemand_scaleCosts]

lemma orDuration_scaleCosts [Fintype ℐ] (d1 : FirstStageDecision ℐ 𝒮 𝒟 ℛ H)
    (ξ : Scenario ℐ 𝒮 𝒟 H) (r : ℛ) (d : 𝒟) :
    (P.scaleCosts αWait αOR αSurge αPostpone αOvertime).orDuration d1 ξ r d =
      P.orDuration d1 ξ r d := by
  rw [orDuration_apply, orDuration_apply]
  refine sum_congr rfl fun i _ ↦ ?_
  by_cases h : d ∈ P.allowedDays i ∧ r ∈ P.allowedRooms i
  · have h' :
      d ∈ (P.scaleCosts αWait αOR αSurge αPostpone αOvertime).allowedDays i ∧
        r ∈ (P.scaleCosts αWait αOR αSurge αPostpone αOvertime).allowedRooms i := h
    rw [ite_eq_left h', ite_eq_left h]
  · have h' :
      ¬ (d ∈ (P.scaleCosts αWait αOR αSurge αPostpone αOvertime).allowedDays i ∧
          r ∈ (P.scaleCosts αWait αOR αSurge αPostpone αOvertime).allowedRooms i) := h
    rw [ite_eq_right h', ite_eq_right h]

lemma waitingCost_scaleCosts (i : ℐ) (d : 𝒟) :
    (P.scaleCosts αWait αOR αSurge αPostpone αOvertime).waitingCost i d =
      αWait * P.waitingCost i d := by
  simp only [waitingCost_apply, scaleCosts_dailyWaitCost, scaleCosts_dayIndex,
    scaleCosts_earliestDay]
  exact mul_assoc αWait _ _

lemma isSecondStageFeasible_scaleCosts [Fintype ℐ] [Fintype 𝒮]
    (d1 : FirstStageDecision ℐ 𝒮 𝒟 ℛ H) (ξ : Scenario ℐ 𝒮 𝒟 H)
    (d2 : SecondStageDecision 𝒮 𝒟 ℛ H) :
    (P.scaleCosts αWait αOR αSurge αPostpone αOvertime).IsSecondStageFeasible d1 ξ d2 ↔
      P.IsSecondStageFeasible d1 ξ d2 := by
  rw [isSecondStageFeasible_iff _ _ _ d2, isSecondStageFeasible_iff _ _ _ d2]
  simp only [patientDemand_scaleCosts, scaleCosts_sharedFrac,
    scaleCosts_totalBeds, orDuration_scaleCosts, scaleCosts_regularTime, scaleCosts_maxOvertime]

/-- Scaling surgical durations by `αDur` scales `orDuration` by `αDur`. -/
theorem orDuration_scaleUncertainty [Fintype ℐ] (d1 : FirstStageDecision ℐ 𝒮 𝒟 ℛ H)
    (ξ : Scenario ℐ 𝒮 𝒟 H) (αDur αLOS : ℝ) (r : ℛ) (d : 𝒟) :
    P.orDuration d1 (ξ.scaleUncertainty αDur αLOS) r d = αDur * P.orDuration d1 ξ r d := by
  classical
  simp only [orDuration_apply, scaleUncertainty_surgeryDur, mul_sum]
  exact sum_congr rfl fun i _ ↦ by split_ifs <;> ring

/-- Under nonnegative surgical durations, increasing `αDur₁ ≤ αDur₂` increases `orDuration`. -/
theorem orDuration_scaleUncertainty_mono [Fintype ℐ] (d1 : FirstStageDecision ℐ 𝒮 𝒟 ℛ H)
    {ξ : Scenario ℐ 𝒮 𝒟 H} (hξ : ∀ i, 0 ≤ ξ.surgeryDur i) {αDur₁ αDur₂ : ℝ}
    (hα : αDur₁ ≤ αDur₂) (αLOS₁ αLOS₂ : ℝ) (r : ℛ) (d : 𝒟) :
    P.orDuration d1 (ξ.scaleUncertainty αDur₁ αLOS₁) r d ≤
      P.orDuration d1 (ξ.scaleUncertainty αDur₂ αLOS₂) r d := by
  classical
  rw [orDuration_scaleUncertainty, orDuration_scaleUncertainty]
  refine mul_le_mul_of_nonneg_right hα ?_
  rw [orDuration_apply]
  exact sum_nonneg fun i _ ↦ by
    split_ifs
    · exact mul_nonneg (hξ i) (Nat.cast_nonneg _)
    · exact le_rfl

end ScaleSimp

section ScaleFirstStage

variable [Fintype ℐ] [Fintype 𝒟] [Fintype ℛ] (P : ORPlanningProblem ℐ 𝒮 𝒟 ℛ H)

/-- Monotonicity of first-stage cost under independent scaling of waiting, OR opening, and
postponement cost multipliers when base unit costs are nonnegative. -/
theorem firstStageCost_scaleCosts_mono
    (hwait : ∀ i, ∀ d ∈ P.allowedDays i, 0 ≤ P.waitingCost i d)
    (hpost : ∀ i ∈ P.optional, 0 ≤ P.postponeCost i) (hor : 0 ≤ P.orOpenCost)
    {αWait₁ αWait₂ αOR₁ αOR₂ αSurge₁ αSurge₂ αPostpone₁ αPostpone₂ αOvertime₁ αOvertime₂ : ℝ}
    (hw : αWait₁ ≤ αWait₂) (ho : αOR₁ ≤ αOR₂) (hp : αPostpone₁ ≤ αPostpone₂)
    (d1 : FirstStageDecision ℐ 𝒮 𝒟 ℛ H) :
    (P.scaleCosts αWait₁ αOR₁ αSurge₁ αPostpone₁ αOvertime₁).firstStageCost d1 ≤
      (P.scaleCosts αWait₂ αOR₂ αSurge₂ αPostpone₂ αOvertime₂).firstStageCost d1 := by
  simp only [firstStageCost_apply, scaleCosts_allowedDays, scaleCosts_allowedRooms,
    waitingCost_scaleCosts, optional_scaleCosts, scaleCosts_postponeCost, scaleCosts_orOpenCost]
  refine add_le_add (add_le_add (sum_le_sum fun i _ ↦ sum_le_sum fun d hd ↦
    sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hw (hwait i d hd)) (Nat.cast_nonneg _))
    (sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hp (hpost i hi)) (Nat.cast_nonneg _)))
    (sum_le_sum fun r _ ↦ sum_le_sum fun d _ ↦ mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ho hor) (Nat.cast_nonneg _))

private lemma firstStageCost_scaleCosts_uniform (lam : ℝ) (d1 : FirstStageDecision ℐ 𝒮 𝒟 ℛ H) :
    (P.scaleCosts lam lam lam lam lam).firstStageCost d1 = lam * P.firstStageCost d1 := by
  simp only [firstStageCost_apply, scaleCosts_allowedDays, scaleCosts_allowedRooms,
    waitingCost_scaleCosts, optional_scaleCosts, scaleCosts_postponeCost, scaleCosts_orOpenCost,
    mul_sum, mul_add]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·)
    (sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring)
    (sum_congr rfl fun _ _ ↦ by ring))
    (sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring)

end ScaleFirstStage

section ScaleSecondStageObj

variable [Fintype 𝒮] [Fintype 𝒟] [Fintype ℛ] (P : ORPlanningProblem ℐ 𝒮 𝒟 ℛ H)

private lemma secondStageObj_scaleCosts_uniform (lam : ℝ) (d2 : SecondStageDecision 𝒮 𝒟 ℛ H) :
    (P.scaleCosts lam lam lam lam lam).secondStageObj d2 = lam * P.secondStageObj d2 := by
  simp only [secondStageObj_apply, scaleCosts_surgeBedCost, scaleCosts_overtimeCost, mul_sum,
    mul_add]
  refine congrArg₂ (· + ·) (sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ sum_congr rfl
    fun _ _ ↦ by ring)
    (sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring)

end ScaleSecondStageObj

section ScaleSecondStage

variable [Fintype ℐ] [Fintype 𝒮] [Fintype 𝒟] [Fintype ℛ] (P : ORPlanningProblem ℐ 𝒮 𝒟 ℛ H)

/-- Monotonicity of second-stage objective cost under independent scaling of surge bed and overtime
cost multipliers when base unit costs are nonnegative and `d2` is second-stage feasible. -/
theorem secondStageObj_scaleCosts_mono (hbed : ∀ h, 0 ≤ P.surgeBedCost h)
    (hot : 0 ≤ P.overtimeCost) {d1 : FirstStageDecision ℐ 𝒮 𝒟 ℛ H} {ξ : Scenario ℐ 𝒮 𝒟 H}
    {d2 : SecondStageDecision 𝒮 𝒟 ℛ H} (hd2 : P.IsSecondStageFeasible d1 ξ d2)
    {αWait₁ αWait₂ αOR₁ αOR₂ αSurge₁ αSurge₂ αPostpone₁ αPostpone₂ αOvertime₁ αOvertime₂ : ℝ}
    (hs : αSurge₁ ≤ αSurge₂) (hov : αOvertime₁ ≤ αOvertime₂) :
    (P.scaleCosts αWait₁ αOR₁ αSurge₁ αPostpone₁ αOvertime₁).secondStageObj d2 ≤
      (P.scaleCosts αWait₂ αOR₂ αSurge₂ αPostpone₂ αOvertime₂).secondStageObj d2 := by
  rcases (isSecondStageFeasible_iff P d1 ξ d2).mp hd2 with ⟨_, _, _, h17, _, h19⟩
  simp only [secondStageObj_apply, scaleCosts_surgeBedCost, scaleCosts_overtimeCost]
  exact add_le_add (sum_le_sum fun s _ ↦ sum_le_sum fun h _ ↦ sum_le_sum fun d _ ↦
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs (hbed h)) (h19 s h d))
    (sum_le_sum fun d _ ↦ sum_le_sum fun r _ ↦
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hov hot) (h17 r d).1)

private lemma recourseValue_scaleCosts_uniform {lam : ℝ} (hlam : 0 ≤ lam)
    (d1 : FirstStageDecision ℐ 𝒮 𝒟 ℛ H) (ξ : Scenario ℐ 𝒮 𝒟 H) :
    (P.scaleCosts lam lam lam lam lam).recourseValue d1 ξ = lam * P.recourseValue d1 ξ := by
  rw [recourseValue_apply, recourseValue_apply]
  let S : Set ℝ := (fun d2 ↦ P.secondStageObj d2) '' {d2 | P.IsSecondStageFeasible d1 ξ d2}
  have hS : (fun d2 ↦ (P.scaleCosts lam lam lam lam lam).secondStageObj d2) ''
      {d2 | (P.scaleCosts lam lam lam lam lam).IsSecondStageFeasible d1 ξ d2} = lam • S := by
    ext y; simp only [S, mem_image, mem_ofPred_eq, isSecondStageFeasible_scaleCosts,
      secondStageObj_scaleCosts_uniform, mem_smul_set, smul_eq_mul]
    exact ⟨by rintro ⟨d2, hd2, rfl⟩; exact ⟨P.secondStageObj d2, ⟨d2, hd2, rfl⟩, rfl⟩,
      by rintro ⟨_, ⟨d2, hd2, rfl⟩, rfl⟩; exact ⟨d2, hd2, rfl⟩⟩
  rw [hS]; exact Real.sInf_smul_of_nonneg hlam S

/-- Positive homogeneity of expected total cost under uniform nonnegative scaling of all cost
parameters by `λ ≥ 0`. -/
theorem expectedTotalCost_scaleCosts_uniform {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ξRV : Ω → Scenario ℐ 𝒮 𝒟 H) {lam : ℝ} (hlam : 0 ≤ lam) (d1 : FirstStageDecision ℐ 𝒮 𝒟 ℛ H) :
    (P.scaleCosts lam lam lam lam lam).expectedTotalCost μ ξRV d1 =
      lam * P.expectedTotalCost μ ξRV d1 := by
  rw [expectedTotalCost_apply, expectedTotalCost_apply, firstStageCost_scaleCosts_uniform,
    expectedSecondStageCost_apply, expectedSecondStageCost_apply,
    show (fun ω ↦ (P.scaleCosts lam lam lam lam lam).recourseValue d1 (ξRV ω)) =
      fun ω ↦ lam * P.recourseValue d1 (ξRV ω) from
    funext fun ω ↦ P.recourseValue_scaleCosts_uniform hlam d1 (ξRV ω), integral_const_mul, mul_add]

end ScaleSecondStage

end ORPlanningProblem

end SensitivityScaling

export ORPlanningProblem (withSharedFrac withSharedFrac_def firstStageCost_withSharedFrac
  patientDemand_withSharedFrac orDuration_withSharedFrac
  secondStageObj_withSharedFrac exists_transfer_of_sharedFrac_le
  recourseValue_transfer_of_sharedFrac_le feasibleFirstStageFinset_nonempty_of_sharedFrac_le
  trueFeasibleFirstStageFinset_nonempty_of_sharedFrac_le
  saaFeasibleFirstStageFinset_nonempty_of_sharedFrac_le
  trueOptimalVal_antitone_sharedFrac saaOptimalVal_antitone_sharedFrac
  trueOptimalVal_pooling_policy_chain saaOptimalVal_pooling_policy_chain
  policyImprovementPercent_midlevel_le_full saaPolicyImprovementPercent_midlevel_le_full
  scaleCosts scaleCosts_def orDuration_scaleUncertainty orDuration_scaleUncertainty_mono
  firstStageCost_scaleCosts_mono secondStageObj_scaleCosts_mono
  expectedTotalCost_scaleCosts_uniform)

end Papers.arxiv_2602_15269
