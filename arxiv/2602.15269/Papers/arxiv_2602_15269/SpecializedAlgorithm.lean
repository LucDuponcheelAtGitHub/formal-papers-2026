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
public import Papers.arxiv_2602_15269.Recourse

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Worst-Case Duration Cut and Specialized Second-Stage Algorithm

Formalization of the bed-conservation identity (Section 3.2), the worst-case operating room
duration cut for complete recourse (Section 4.1), and the specialized greedy second-stage algorithm
with optimality, permutation invariance, and integrality guarantees (Section 4.2) from Arian
Andam and Hossein Hashemi Doulabi, *Operating room planning with pooling downstream beds among
specialties: A stochastic programming approach* (`arXiv:2602.15269v1`), proved under standard Lean
axioms.

## Main declarations

- **Bed conservation (Section 3.2)**: `ORPlanningProblem.total_reserved_add_shared_eq`,
  `ORPlanningProblem.total_reserved_add_shared_nat_eq`.
- **Worst-case OR duration cut & complete recourse (Section 4.1)**:
  `ORPlanningProblem.WorstCaseDurationCut`, `ORPlanningProblem.cutFeasibleFirstStageFinset`,
  `ORPlanningProblem.mem_cutFeasibleFirstStageFinset_iff`,
  `ORPlanningProblem.orDuration_le_of_worstCaseDurationCut`,
  `ORPlanningProblem.exists_isSecondStageFeasible_iff`,
  `ORPlanningProblem.isSecondStageFeasible_of_worstCaseDurationCut`.
- **Specialized greedy second-stage solution (Section 4.2)**:
  `ORPlanningProblem.netBedShortage`, `ORPlanningProblem.sharedPoolBudget`,
  `ORPlanningProblem.sharedPoolBudget_nonneg`, `ORPlanningProblem.specializedOvertime`,
  `ORPlanningProblem.specializedOvertime_nonneg`, `ORPlanningProblem.specializedSharedBeds`,
  `ORPlanningProblem.specializedSurgeBeds`, `ORPlanningProblem.specializedSecondStageSol`,
  `ORPlanningProblem.specializedSharedBeds_apply_eq_ite`,
  `ORPlanningProblem.isSecondStageFeasible_specializedSecondStageSol`,
  `ORPlanningProblem.secondStageObj_specializedSecondStageSol_eq`,
  `ORPlanningProblem.specializedSecondStageSol_isOptimal`,
  `ORPlanningProblem.recourseValue_eq_specializedSecondStageSol`,
  `ORPlanningProblem.specializedSecondStageSol_perm_invariant`.
- **Integrality & non-vacuity (Sections 3.2 and 4.2)**:
  `ORPlanningProblem.specializedSharedBeds_exists_natCast`,
  `ORPlanningProblem.specializedSurgeBeds_exists_natCast`,
  `ORPlanningProblem.exists_integral_optimal_secondStage`,
  `ORPlanningProblem.exists_integral_optimal_secondStage_of_cut`,
  `exists_cut_and_integral_optimal_secondStage`.

## Source correspondence

- **Section 3.2 (`Operating_room_planning_with_pooling_downstream_beds_among_specialties.tex`,
  line 524, Constraints (7) and (15))**: `total_reserved_add_shared_eq`,
  `total_reserved_add_shared_nat_eq`.
- **Section 4.1 (lines 636–644)**: `WorstCaseDurationCut`, `cutFeasibleFirstStageFinset`,
  `orDuration_le_of_worstCaseDurationCut`, `exists_isSecondStageFeasible_iff`,
  `isSecondStageFeasible_of_worstCaseDurationCut`.
- **Section 4.2 (lines 646–692)**: `netBedShortage`, `sharedPoolBudget`, `specializedOvertime`,
  `specializedSharedBeds`, `specializedSurgeBeds`, `specializedSecondStageSol`,
  `specializedSharedBeds_apply_eq_ite`, `isSecondStageFeasible_specializedSecondStageSol`,
  `secondStageObj_specializedSecondStageSol_eq`, `specializedSecondStageSol_isOptimal`,
  `recourseValue_eq_specializedSecondStageSol`, `specializedSecondStageSol_perm_invariant`,
  `specializedSharedBeds_exists_natCast`, `specializedSurgeBeds_exists_natCast`,
  `exists_integral_optimal_secondStage`.

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2602_15269/Errata.lean`: in the
Section 4.2 display equation (lines 660–669) and prose (line 677), the available shared-bed
capacity is written as the unfloored product `\alpha_h^{shared} M_h` rather than the floored
budget `\lfloor \alpha_h^{shared} M_h \rfloor` of Constraint (15) (line 510), line 666 writes
unsubscripted `b_{shd\omega}` and `u_{sh}` in place of `b_{s_k h d \omega}` and `u_{s_k h}`, and
line 684 writes `b_{shd\omega}` in place of `b_{s_k h d \omega}`. Here `sharedPoolBudget` uses
`\lfloor P.sharedFrac h * (P.totalBeds h : ℝ) \rfloor` and `netBedShortage` indexes specialty
`s_k` consistently.
-/

public section

namespace Papers.arxiv_2602_15269

namespace ORPlanningProblem

/-! ### Bed conservation (Section 3.2) -/

section BedConservation

variable {ℐ 𝒮 𝒟 ℛ : Type*} {H : ℕ} (P : ORPlanningProblem ℐ 𝒮 𝒟 ℛ H)

/-- Bed conservation in unit `h` (Constraints (7) and (15)): the ceiling of non-shared beds and
the floor of shared beds sum to the total integer bed capacity `P.totalBeds h`. -/
theorem total_reserved_add_shared_eq (h : Fin H) :
    ⌈(1 - P.sharedFrac h) * (P.totalBeds h : ℝ)⌉ +
      ⌊P.sharedFrac h * (P.totalBeds h : ℝ)⌋ = (P.totalBeds h : ℤ) := by
  simpa only [Int.cast_natCast] using
    Optimization.ceil_one_sub_mul_add_floor_mul (P.sharedFrac h) (P.totalBeds h : ℤ)

/-- Natural-number bed conservation in unit `h` under `0 ≤ P.sharedFrac h ≤ 1`. -/
theorem total_reserved_add_shared_nat_eq {h : Fin H}
    (h0 : 0 ≤ P.sharedFrac h) (h1 : P.sharedFrac h ≤ 1) :
    ⌈(1 - P.sharedFrac h) * (P.totalBeds h : ℝ)⌉₊ +
      ⌊P.sharedFrac h * (P.totalBeds h : ℝ)⌋₊ = P.totalBeds h :=
  Optimization.natCeil_one_sub_mul_add_natFloor_mul h0 h1 (P.totalBeds h)

end BedConservation

/-! ### Shared-bed budget and worst-case OR duration cut (Sections 3.2 and 4.1) -/

section SpecializedDefs

variable {ℐ 𝒮 𝒟 ℛ : Type*} {H : ℕ} (P : ORPlanningProblem ℐ 𝒮 𝒟 ℛ H)

/-- Shared-bed capacity budget `\lfloor \alpha_h^{shared} M_h \rfloor` in downstream unit `h`
(Constraint (15)). -/
noncomputable def sharedPoolBudget (h : Fin H) : ℝ :=
  (⌊P.sharedFrac h * (P.totalBeds h : ℝ)⌋ : ℝ)

lemma sharedPoolBudget_def (h : Fin H) :
    P.sharedPoolBudget h = (⌊P.sharedFrac h * (P.totalBeds h : ℝ)⌋ : ℝ) := by rfl

@[simp, grind =] lemma sharedPoolBudget_apply (h : Fin H) :
    P.sharedPoolBudget h = (⌊P.sharedFrac h * (P.totalBeds h : ℝ)⌋ : ℝ) := by rfl

/-- When `0 ≤ P.sharedFrac h`, the floored shared-bed budget `P.sharedPoolBudget h` is nonnegative.
-/
theorem sharedPoolBudget_nonneg {h : Fin H} (hshared : 0 ≤ P.sharedFrac h) :
    0 ≤ P.sharedPoolBudget h := by
  rw [sharedPoolBudget_apply]
  exact Int.cast_nonneg (Int.floor_nonneg.mpr (mul_nonneg hshared (Nat.cast_nonneg _)))

end SpecializedDefs

section WorstCaseDurationCut

variable {ℐ 𝒮 𝒟 ℛ : Type*} {H : ℕ} [Fintype ℐ] (P : ORPlanningProblem ℐ 𝒮 𝒟 ℛ H)

/-- Worst-case operating room duration cut added to the lower-bound SAA model (Section 4.1,
line 639): using upper bounds `tMax i` on surgical durations, the total scheduled surgery time in
every room `r` and day `d` does not exceed `P.regularTime + P.maxOvertime`. -/
def WorstCaseDurationCut (tMax : ℐ → ℝ) (d1 : FirstStageDecision ℐ 𝒮 𝒟 ℛ H) : Prop :=
  ∀ r d, let _ := Classical.propDecidable
    (∑ i : ℐ, if d ∈ P.allowedDays i ∧ r ∈ P.allowedRooms i then
      tMax i * (d1.x i r d : ℝ) else 0) ≤ P.regularTime + P.maxOvertime

lemma worstCaseDurationCut_def (tMax : ℐ → ℝ) (d1 : FirstStageDecision ℐ 𝒮 𝒟 ℛ H) :
    P.WorstCaseDurationCut tMax d1 = (∀ r d, let _ := Classical.propDecidable
      (∑ i : ℐ, if d ∈ P.allowedDays i ∧ r ∈ P.allowedRooms i then
        tMax i * (d1.x i r d : ℝ) else 0) ≤ P.regularTime + P.maxOvertime) := by rfl

@[simp, grind =] lemma worstCaseDurationCut_iff (tMax : ℐ → ℝ)
    (d1 : FirstStageDecision ℐ 𝒮 𝒟 ℛ H) :
    P.WorstCaseDurationCut tMax d1 ↔ (∀ r d, let _ := Classical.propDecidable
      (∑ i : ℐ, if d ∈ P.allowedDays i ∧ r ∈ P.allowedRooms i then
        tMax i * (d1.x i r d : ℝ) else 0) ≤ P.regularTime + P.maxOvertime) := by rfl

/-- Canonicalization preserves `WorstCaseDurationCut`. -/
theorem worstCaseDurationCut_canonicalize {tMax : ℐ → ℝ} {d1 : FirstStageDecision ℐ 𝒮 𝒟 ℛ H} :
    P.WorstCaseDurationCut tMax (FirstStageDecision.canonicalize P d1) ↔
      P.WorstCaseDurationCut tMax d1 := by
  let _ := Classical.propDecidable
  simp only [worstCaseDurationCut_iff]
  refine forall_congr' fun r ↦ forall_congr' fun d ↦ ?_
  have hsum : (∑ i : ℐ, if d ∈ P.allowedDays i ∧ r ∈ P.allowedRooms i then
        tMax i * ((FirstStageDecision.canonicalize P d1).x i r d : ℝ) else 0) =
      ∑ i : ℐ, if d ∈ P.allowedDays i ∧ r ∈ P.allowedRooms i then
        tMax i * (d1.x i r d : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with hmem <;> [simp [hmem.2, hmem.1]; rfl]
  rw [hsum]

/-- Finite set of canonical feasible first-stage decisions additionally satisfying the Section 4.1
worst-case OR duration cut `P.WorstCaseDurationCut tMax`. -/
noncomputable def cutFeasibleFirstStageFinset [Fintype 𝒮] [Fintype 𝒟] [Fintype ℛ]
    (tMax : ℐ → ℝ) : Finset (FirstStageDecision ℐ 𝒮 𝒟 ℛ H) :=
  let _ := Classical.propDecidable
  P.feasibleFirstStageFinset.filter fun d1 ↦ P.WorstCaseDurationCut tMax d1

lemma cutFeasibleFirstStageFinset_def [Fintype 𝒮] [Fintype 𝒟] [Fintype ℛ] (tMax : ℐ → ℝ) :
    P.cutFeasibleFirstStageFinset tMax =
      let _ := Classical.propDecidable
      P.feasibleFirstStageFinset.filter fun d1 ↦ P.WorstCaseDurationCut tMax d1 := by rfl

@[simp, grind =] theorem mem_cutFeasibleFirstStageFinset_iff [Fintype 𝒮] [Fintype 𝒟] [Fintype ℛ]
    (tMax : ℐ → ℝ) (d1 : FirstStageDecision ℐ 𝒮 𝒟 ℛ H) :
    d1 ∈ P.cutFeasibleFirstStageFinset tMax ↔
      P.IsFirstStageFeasible d1 ∧ P.IsCanonicalFirstStage d1 ∧ P.WorstCaseDurationCut tMax d1 := by
  classical
  rw [cutFeasibleFirstStageFinset_def, Finset.mem_filter, mem_feasibleFirstStageFinset_iff,
    and_assoc]

/-- Every member of `P.cutFeasibleFirstStageFinset tMax` belongs to `P.feasibleFirstStageFinset`. -/
theorem mem_feasibleFirstStageFinset_of_mem_cut [Fintype 𝒮] [Fintype 𝒟] [Fintype ℛ]
    {tMax : ℐ → ℝ} {d1 : FirstStageDecision ℐ 𝒮 𝒟 ℛ H}
    (hd1 : d1 ∈ P.cutFeasibleFirstStageFinset tMax) :
    d1 ∈ P.feasibleFirstStageFinset := by
  rw [mem_cutFeasibleFirstStageFinset_iff] at hd1
  exact (mem_feasibleFirstStageFinset_iff P d1).mpr ⟨hd1.1, hd1.2.1⟩

/-- Whenever realized surgical durations are bounded above by `tMax` and `d1` satisfies
`WorstCaseDurationCut tMax`, realized operating room duration never exceeds
`regularTime + maxOvertime`. -/
theorem orDuration_le_of_worstCaseDurationCut {tMax : ℐ → ℝ}
    {d1 : FirstStageDecision ℐ 𝒮 𝒟 ℛ H} {ξ : Scenario ℐ 𝒮 𝒟 H}
    (hcut : P.WorstCaseDurationCut tMax d1)
    (hdur : ∀ i, ξ.surgeryDur i ≤ tMax i) (r : ℛ) (d : 𝒟) :
    P.orDuration d1 ξ r d ≤ P.regularTime + P.maxOvertime := by
  rw [orDuration_apply]
  have hle : (let _ := Classical.propDecidable
      ∑ i : ℐ, if d ∈ P.allowedDays i ∧ r ∈ P.allowedRooms i then
        ξ.surgeryDur i * (d1.x i r d : ℝ) else 0) ≤
      (let _ := Classical.propDecidable
      ∑ i : ℐ, if d ∈ P.allowedDays i ∧ r ∈ P.allowedRooms i then
        tMax i * (d1.x i r d : ℝ) else 0) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    split_ifs
    · exact mul_le_mul_of_nonneg_right (hdur i) (Nat.cast_nonneg _)
    · exact le_rfl
  exact hle.trans ((worstCaseDurationCut_iff P tMax d1).mp hcut r d)

/-- Exact characterization of second-stage feasibility: since downstream surge capacity is
unbounded above, a feasible second-stage decision exists if and only if the shared-bed floor budget
is nonnegative on every `(h, d)` and every `(r, d)` satisfies `0 ≤ maxOvertime` and
`orDuration ≤ regularTime + maxOvertime`. -/
theorem exists_isSecondStageFeasible_iff [Fintype 𝒮]
    (d1 : FirstStageDecision ℐ 𝒮 𝒟 ℛ H) (ξ : Scenario ℐ 𝒮 𝒟 H) :
    (∃ d2 : SecondStageDecision 𝒮 𝒟 ℛ H, P.IsSecondStageFeasible d1 ξ d2) ↔
      (∀ h : Fin H, ∀ _ : 𝒟, 0 ≤ P.sharedPoolBudget h) ∧
        ∀ r d, 0 ≤ P.maxOvertime ∧ P.orDuration d1 ξ r d ≤ P.regularTime + P.maxOvertime := by
  constructor
  · rintro ⟨d2, hd2⟩
    rcases (isSecondStageFeasible_iff P d1 ξ d2).mp hd2 with ⟨_, h15, h16, h17, h18, _⟩
    refine ⟨fun h d ↦ ?_, fun r d ↦
      ⟨(h17 r d).1.trans (h17 r d).2, by linarith [h16 r d, (h17 r d).2]⟩⟩
    rw [sharedPoolBudget_apply]
    exact (Finset.sum_nonneg fun s _ ↦ h18 s h d).trans (h15 h d)
  · rintro ⟨hpool, hor⟩
    refine ⟨{
      overtime := fun r d ↦ max (P.orDuration d1 ξ r d - P.regularTime) 0
      sharedBeds := fun _ _ _ ↦ 0
      surgeBeds := fun s h d ↦ max (P.patientDemand d1 ξ s h d - (d1.u s h : ℝ)) 0
    }, ?_⟩
    rw [isSecondStageFeasible_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro s h d; dsimp only
      linarith [le_max_left (P.patientDemand d1 ξ s h d - (d1.u s h : ℝ)) 0]
    · intro h d; simp only [Finset.sum_const_zero, ← sharedPoolBudget_apply]
      exact hpool h d
    · intro r d; dsimp only
      linarith [le_max_left (P.orDuration d1 ξ r d - P.regularTime) 0]
    · intro r d; dsimp only
      exact ⟨le_max_right _ 0, max_le (by linarith [(hor r d).2]) (hor r d).1⟩
    · intro _ _ _; exact le_rfl
    · intro _ _ _; exact le_max_right _ 0

/-- Complete second-stage recourse under the worst-case OR duration cut: assuming nonnegative
`maxOvertime` and `sharedFrac`, every scenario with `ξ.surgeryDur i ≤ tMax i` admits a feasible
second-stage decision. -/
theorem isSecondStageFeasible_of_worstCaseDurationCut [Fintype 𝒮] {tMax : ℐ → ℝ}
    {d1 : FirstStageDecision ℐ 𝒮 𝒟 ℛ H} {ξ : Scenario ℐ 𝒮 𝒟 H}
    (hotMax : 0 ≤ P.maxOvertime) (hshared : ∀ h, 0 ≤ P.sharedFrac h)
    (hcut : P.WorstCaseDurationCut tMax d1)
    (hdur : ∀ i, ξ.surgeryDur i ≤ tMax i) :
    ∃ d2 : SecondStageDecision 𝒮 𝒟 ℛ H, P.IsSecondStageFeasible d1 ξ d2 := by
  rw [exists_isSecondStageFeasible_iff]
  exact ⟨fun h _ ↦ P.sharedPoolBudget_nonneg (hshared h),
    fun r d ↦ ⟨hotMax, P.orDuration_le_of_worstCaseDurationCut hcut hdur r d⟩⟩

end WorstCaseDurationCut

/-! ### Specialized second-stage greedy algorithm (Section 4.2) -/

section SpecializedAlgoDefs

variable {ℐ 𝒮 𝒟 ℛ : Type*} {H : ℕ} [Fintype ℐ] (P : ORPlanningProblem ℐ 𝒮 𝒟 ℛ H)

/-- Net bed shortage `patientDemand - u_{sh}` of specialty `s` in downstream unit `h` on day `d`.
-/
noncomputable def netBedShortage (d1 : FirstStageDecision ℐ 𝒮 𝒟 ℛ H) (ξ : Scenario ℐ 𝒮 𝒟 H)
    (s : 𝒮) (h : Fin H) (d : 𝒟) : ℝ :=
  P.patientDemand d1 ξ s h d - (d1.u s h : ℝ)

lemma netBedShortage_def (d1 : FirstStageDecision ℐ 𝒮 𝒟 ℛ H) (ξ : Scenario ℐ 𝒮 𝒟 H)
    (s : 𝒮) (h : Fin H) (d : 𝒟) :
    P.netBedShortage d1 ξ s h d = P.patientDemand d1 ξ s h d - (d1.u s h : ℝ) := by rfl

@[simp, grind =] lemma netBedShortage_apply (d1 : FirstStageDecision ℐ 𝒮 𝒟 ℛ H)
    (ξ : Scenario ℐ 𝒮 𝒟 H) (s : 𝒮) (h : Fin H) (d : 𝒟) :
    P.netBedShortage d1 ξ s h d = P.patientDemand d1 ξ s h d - (d1.u s h : ℝ) := by rfl

/-- Optimal second-stage overtime `max (orDuration - regularTime) 0` in room `r` on day `d`. -/
noncomputable def specializedOvertime (d1 : FirstStageDecision ℐ 𝒮 𝒟 ℛ H) (ξ : Scenario ℐ 𝒮 𝒟 H)
    (r : ℛ) (d : 𝒟) : ℝ :=
  max (P.orDuration d1 ξ r d - P.regularTime) 0

lemma specializedOvertime_def (d1 : FirstStageDecision ℐ 𝒮 𝒟 ℛ H) (ξ : Scenario ℐ 𝒮 𝒟 H)
    (r : ℛ) (d : 𝒟) :
    P.specializedOvertime d1 ξ r d = max (P.orDuration d1 ξ r d - P.regularTime) 0 := by rfl

@[simp, grind =] lemma specializedOvertime_apply (d1 : FirstStageDecision ℐ 𝒮 𝒟 ℛ H)
    (ξ : Scenario ℐ 𝒮 𝒟 H) (r : ℛ) (d : 𝒟) :
    P.specializedOvertime d1 ξ r d = max (P.orDuration d1 ξ r d - P.regularTime) 0 := by rfl

/-- Specialized overtime is always nonnegative. -/
theorem specializedOvertime_nonneg (d1 : FirstStageDecision ℐ 𝒮 𝒟 ℛ H) (ξ : Scenario ℐ 𝒮 𝒟 H)
    (r : ℛ) (d : 𝒟) : 0 ≤ P.specializedOvertime d1 ξ r d := by
  rw [specializedOvertime_apply]
  exact le_max_right _ 0

/-- Shared beds allocated to specialty `s` in unit `h` on day `d` by the greedy algorithm along
ordering `σ h d : Fin n ≃ 𝒮` under the floored shared capacity budget `P.sharedPoolBudget h`. -/
noncomputable def specializedSharedBeds {n : ℕ} (d1 : FirstStageDecision ℐ 𝒮 𝒟 ℛ H)
    (ξ : Scenario ℐ 𝒮 𝒟 H) (σ : Fin H → 𝒟 → Fin n ≃ 𝒮) (s : 𝒮) (h : Fin H) (d : 𝒟) : ℝ :=
  Optimization.greedyPool (fun s' ↦ P.netBedShortage d1 ξ s' h d) (P.sharedPoolBudget h)
    (σ h d) s

lemma specializedSharedBeds_def {n : ℕ} (d1 : FirstStageDecision ℐ 𝒮 𝒟 ℛ H)
    (ξ : Scenario ℐ 𝒮 𝒟 H) (σ : Fin H → 𝒟 → Fin n ≃ 𝒮) (s : 𝒮) (h : Fin H) (d : 𝒟) :
    P.specializedSharedBeds d1 ξ σ s h d =
      Optimization.greedyPool (fun s' ↦ P.netBedShortage d1 ξ s' h d) (P.sharedPoolBudget h)
        (σ h d) s := by rfl

@[simp, grind =] lemma specializedSharedBeds_apply {n : ℕ} (d1 : FirstStageDecision ℐ 𝒮 𝒟 ℛ H)
    (ξ : Scenario ℐ 𝒮 𝒟 H) (σ : Fin H → 𝒟 → Fin n ≃ 𝒮) (s : 𝒮) (h : Fin H) (d : 𝒟) :
    P.specializedSharedBeds d1 ξ σ s h d =
      Optimization.greedyPool (fun s' ↦ P.netBedShortage d1 ξ s' h d) (P.sharedPoolBudget h)
        (σ h d) s := by rfl

/-- Residual surge capacity used by specialty `s` in unit `h` on day `d` under the greedy shared-bed
allocation along `σ h d`. -/
noncomputable def specializedSurgeBeds {n : ℕ} (d1 : FirstStageDecision ℐ 𝒮 𝒟 ℛ H)
    (ξ : Scenario ℐ 𝒮 𝒟 H) (σ : Fin H → 𝒟 → Fin n ≃ 𝒮) (s : 𝒮) (h : Fin H) (d : 𝒟) : ℝ :=
  Optimization.greedySurge (fun s' ↦ P.netBedShortage d1 ξ s' h d) (P.sharedPoolBudget h)
    (σ h d) s

lemma specializedSurgeBeds_def {n : ℕ} (d1 : FirstStageDecision ℐ 𝒮 𝒟 ℛ H)
    (ξ : Scenario ℐ 𝒮 𝒟 H) (σ : Fin H → 𝒟 → Fin n ≃ 𝒮) (s : 𝒮) (h : Fin H) (d : 𝒟) :
    P.specializedSurgeBeds d1 ξ σ s h d =
      Optimization.greedySurge (fun s' ↦ P.netBedShortage d1 ξ s' h d) (P.sharedPoolBudget h)
        (σ h d) s := by rfl

@[simp, grind =] lemma specializedSurgeBeds_apply {n : ℕ} (d1 : FirstStageDecision ℐ 𝒮 𝒟 ℛ H)
    (ξ : Scenario ℐ 𝒮 𝒟 H) (σ : Fin H → 𝒟 → Fin n ≃ 𝒮) (s : 𝒮) (h : Fin H) (d : 𝒟) :
    P.specializedSurgeBeds d1 ξ σ s h d =
      Optimization.greedySurge (fun s' ↦ P.netBedShortage d1 ξ s' h d) (P.sharedPoolBudget h)
        (σ h d) s := by rfl

/-- Complete second-stage recourse decision produced by the specialized greedy algorithm along
specialty orderings `σ : Fin H → 𝒟 → Fin n ≃ 𝒮`. -/
noncomputable def specializedSecondStageSol {n : ℕ} (d1 : FirstStageDecision ℐ 𝒮 𝒟 ℛ H)
    (ξ : Scenario ℐ 𝒮 𝒟 H) (σ : Fin H → 𝒟 → Fin n ≃ 𝒮) : SecondStageDecision 𝒮 𝒟 ℛ H :=
  { overtime := P.specializedOvertime d1 ξ
    sharedBeds := fun s h d ↦ P.specializedSharedBeds d1 ξ σ s h d
    surgeBeds := fun s h d ↦ P.specializedSurgeBeds d1 ξ σ s h d }

lemma specializedSecondStageSol_def {n : ℕ} (d1 : FirstStageDecision ℐ 𝒮 𝒟 ℛ H)
    (ξ : Scenario ℐ 𝒮 𝒟 H) (σ : Fin H → 𝒟 → Fin n ≃ 𝒮) :
    P.specializedSecondStageSol d1 ξ σ =
      { overtime := P.specializedOvertime d1 ξ
        sharedBeds := fun s h d ↦ P.specializedSharedBeds d1 ξ σ s h d
        surgeBeds := fun s h d ↦ P.specializedSurgeBeds d1 ξ σ s h d } := by rfl

@[simp, grind =] lemma specializedSecondStageSol_overtime {n : ℕ}
    (d1 : FirstStageDecision ℐ 𝒮 𝒟 ℛ H) (ξ : Scenario ℐ 𝒮 𝒟 H) (σ : Fin H → 𝒟 → Fin n ≃ 𝒮)
    (r : ℛ) (d : 𝒟) :
    (P.specializedSecondStageSol d1 ξ σ).overtime r d = P.specializedOvertime d1 ξ r d := by rfl

@[simp, grind =] lemma specializedSecondStageSol_sharedBeds {n : ℕ}
    (d1 : FirstStageDecision ℐ 𝒮 𝒟 ℛ H) (ξ : Scenario ℐ 𝒮 𝒟 H) (σ : Fin H → 𝒟 → Fin n ≃ 𝒮)
    (s : 𝒮) (h : Fin H) (d : 𝒟) :
    (P.specializedSecondStageSol d1 ξ σ).sharedBeds s h d =
      P.specializedSharedBeds d1 ξ σ s h d := by rfl

@[simp, grind =] lemma specializedSecondStageSol_surgeBeds {n : ℕ}
    (d1 : FirstStageDecision ℐ 𝒮 𝒟 ℛ H) (ξ : Scenario ℐ 𝒮 𝒟 H) (σ : Fin H → 𝒟 → Fin n ≃ 𝒮)
    (s : 𝒮) (h : Fin H) (d : 𝒟) :
    (P.specializedSecondStageSol d1 ξ σ).surgeBeds s h d =
      P.specializedSurgeBeds d1 ξ σ s h d := by rfl

/-- Explicit recursive formula matching the repaired Section 4.2 display equation (lines 660–669):
greedy shared-bed allocation along ordering `σ h d` with floored shared capacity budget
`P.sharedPoolBudget h` and specialty indices `σ h d k`. -/
theorem specializedSharedBeds_apply_eq_ite {n : ℕ} (d1 : FirstStageDecision ℐ 𝒮 𝒟 ℛ H)
    (ξ : Scenario ℐ 𝒮 𝒟 H) (σ : Fin H → 𝒟 → Fin n ≃ 𝒮) (h : Fin H) (d : 𝒟) (k : Fin n) :
    P.specializedSharedBeds d1 ξ σ (σ h d k) h d =
      if P.sharedPoolBudget h -
          ∑ j : Fin n with j < k, P.specializedSharedBeds d1 ξ σ (σ h d j) h d ≤ 0 then 0
      else min (max (P.netBedShortage d1 ξ (σ h d k) h d) 0)
        (P.sharedPoolBudget h -
          ∑ j : Fin n with j < k, P.specializedSharedBeds d1 ξ σ (σ h d j) h d) := by
  have hite := Optimization.greedyPool_apply_eq_ite
    (fun s' ↦ P.netBedShortage d1 ξ s' h d) (P.sharedPoolBudget h) (σ h d) k
  simp only [Optimization.excessDemand_apply] at hite
  simp only [specializedSharedBeds_apply]
  exact hite

end SpecializedAlgoDefs

section SpecializedOptimality

variable {ℐ 𝒮 𝒟 ℛ : Type*} {H : ℕ} [Fintype ℐ] [Fintype 𝒮] (P : ORPlanningProblem ℐ 𝒮 𝒟 ℛ H)

private lemma isPoolingFeasible_of_isSecondStageFeasible {d1 : FirstStageDecision ℐ 𝒮 𝒟 ℛ H}
    {ξ : Scenario ℐ 𝒮 𝒟 H} {d2 : SecondStageDecision 𝒮 𝒟 ℛ H}
    (hd2 : P.IsSecondStageFeasible d1 ξ d2) (h : Fin H) (d : 𝒟) :
    Optimization.IsPoolingFeasible (fun s ↦ P.netBedShortage d1 ξ s h d) (P.sharedPoolBudget h)
      (fun s ↦ d2.sharedBeds s h d) (fun s ↦ d2.surgeBeds s h d) := by
  rcases (isSecondStageFeasible_iff P d1 ξ d2).mp hd2 with ⟨h14, h15, _, _, h18, h19⟩
  rw [Optimization.isPoolingFeasible_iff]
  refine ⟨fun s ↦ h18 s h d, fun s ↦ h19 s h d, fun s ↦ ?_, ?_⟩
  · rw [netBedShortage_apply]
    linarith [h14 s h d]
  · rw [sharedPoolBudget_apply]
    exact h15 h d

/-- Second-stage feasibility of the specialized greedy solution `P.specializedSecondStageSol d1 ξ σ`
under nonnegative `maxOvertime`, nonnegative `sharedFrac`, and the realized OR duration bound. -/
theorem isSecondStageFeasible_specializedSecondStageSol {n : ℕ}
    {d1 : FirstStageDecision ℐ 𝒮 𝒟 ℛ H} {ξ : Scenario ℐ 𝒮 𝒟 H} (σ : Fin H → 𝒟 → Fin n ≃ 𝒮)
    (hotMax : 0 ≤ P.maxOvertime) (hshared : ∀ h, 0 ≤ P.sharedFrac h)
    (hor : ∀ r d, P.orDuration d1 ξ r d ≤ P.regularTime + P.maxOvertime) :
    P.IsSecondStageFeasible d1 ξ (P.specializedSecondStageSol d1 ξ σ) := by
  rw [isSecondStageFeasible_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s h d
    rw [specializedSecondStageSol_sharedBeds, specializedSecondStageSol_surgeBeds,
      specializedSharedBeds_apply, specializedSurgeBeds_apply]
    have hcov := Optimization.greedyPool_add_greedySurge_ge
      (fun s' ↦ P.netBedShortage d1 ξ s' h d) (P.sharedPoolBudget h) (σ h d) s
    rw [netBedShortage_apply] at hcov
    linarith
  · intro h d
    have hpool := Optimization.isPoolingFeasible_greedyPool
      (fun s' ↦ P.netBedShortage d1 ξ s' h d) (P.sharedPoolBudget_nonneg (hshared h)) (σ h d)
    simpa only [specializedSecondStageSol_sharedBeds, specializedSharedBeds_apply,
      sharedPoolBudget_apply] using hpool.sum_pool_le
  · intro r d
    rw [specializedSecondStageSol_overtime, specializedOvertime_apply]
    linarith [le_max_left (P.orDuration d1 ξ r d - P.regularTime) 0]
  · intro r d
    rw [specializedSecondStageSol_overtime, specializedOvertime_apply]
    exact ⟨le_max_right _ 0, max_le (by linarith [hor r d]) hotMax⟩
  · intro s h d
    rw [specializedSecondStageSol_sharedBeds, specializedSharedBeds_apply]
    exact Optimization.greedyPool_nonneg _ _ _ _
  · intro s h d
    rw [specializedSecondStageSol_surgeBeds, specializedSurgeBeds_apply]
    exact Optimization.greedySurge_nonneg _ _ _ _

/-- Closed-form second-stage objective value of `P.specializedSecondStageSol d1 ξ σ`, independent
of the specialty ordering family `σ`. -/
theorem secondStageObj_specializedSecondStageSol_eq [Fintype 𝒟] [Fintype ℛ] {n : ℕ}
    (d1 : FirstStageDecision ℐ 𝒮 𝒟 ℛ H) (ξ : Scenario ℐ 𝒮 𝒟 H)
    (σ : Fin H → 𝒟 → Fin n ≃ 𝒮) (hshared : ∀ h, 0 ≤ P.sharedFrac h) :
    P.secondStageObj (P.specializedSecondStageSol d1 ξ σ) =
      (∑ h : Fin H, ∑ d : 𝒟, P.surgeBedCost h *
        max ((∑ s : 𝒮, max (P.netBedShortage d1 ξ s h d) 0) - P.sharedPoolBudget h) 0) +
        ∑ d : 𝒟, ∑ r : ℛ, P.overtimeCost * max (P.orDuration d1 ξ r d - P.regularTime) 0 := by
  rw [secondStageObj_apply]
  refine congrArg₂ (· + ·) ?_ ?_
  · calc
      ∑ s : 𝒮, ∑ h : Fin H, ∑ d : 𝒟,
          P.surgeBedCost h * (P.specializedSecondStageSol d1 ξ σ).surgeBeds s h d
          = ∑ h : Fin H, ∑ s : 𝒮, ∑ d : 𝒟,
              P.surgeBedCost h * P.specializedSurgeBeds d1 ξ σ s h d := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun s _ ↦
                Finset.sum_congr rfl fun d _ ↦ by rw [specializedSecondStageSol_surgeBeds]
      _ = ∑ h : Fin H, ∑ d : 𝒟, ∑ s : 𝒮,
            P.surgeBedCost h * P.specializedSurgeBeds d1 ξ σ s h d :=
            Finset.sum_congr rfl fun h _ ↦ Finset.sum_comm
      _ = ∑ h : Fin H, ∑ d : 𝒟, P.surgeBedCost h *
            max ((∑ s : 𝒮, max (P.netBedShortage d1 ξ s h d) 0) - P.sharedPoolBudget h) 0 := by
            refine Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
            rw [← Finset.mul_sum]
            congr 1
            simpa only [specializedSurgeBeds_apply, Optimization.excessDemand_apply] using
              Optimization.sum_greedySurge_eq (fun s' ↦ P.netBedShortage d1 ξ s' h d)
                (P.sharedPoolBudget_nonneg (hshared h)) (σ h d)
  · exact Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun r _ ↦ by
      rw [specializedSecondStageSol_overtime, specializedOvertime_apply]

/-- Global optimality of `P.specializedSecondStageSol d1 ξ σ`: under nonnegative surge bed costs,
overtime cost, and shared fractions, its objective value does not exceed that of any feasible
second-stage decision `d2`. -/
theorem specializedSecondStageSol_isOptimal [Fintype 𝒟] [Fintype ℛ] {n : ℕ}
    {d1 : FirstStageDecision ℐ 𝒮 𝒟 ℛ H} {ξ : Scenario ℐ 𝒮 𝒟 H} (σ : Fin H → 𝒟 → Fin n ≃ 𝒮)
    {d2 : SecondStageDecision 𝒮 𝒟 ℛ H} (hbed : ∀ h, 0 ≤ P.surgeBedCost h)
    (hot : 0 ≤ P.overtimeCost) (hshared : ∀ h, 0 ≤ P.sharedFrac h)
    (hd2 : P.IsSecondStageFeasible d1 ξ d2) :
    P.secondStageObj (P.specializedSecondStageSol d1 ξ σ) ≤ P.secondStageObj d2 := by
  rw [secondStageObj_apply, secondStageObj_apply]
  refine add_le_add ?_ ?_
  · have hswap₁ :
        (∑ s : 𝒮, ∑ h : Fin H, ∑ d : 𝒟,
          P.surgeBedCost h * (P.specializedSecondStageSol d1 ξ σ).surgeBeds s h d) =
          ∑ h : Fin H, ∑ d : 𝒟, ∑ s : 𝒮,
            P.surgeBedCost h * P.specializedSurgeBeds d1 ξ σ s h d := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun s _ ↦ by
        rw [specializedSecondStageSol_surgeBeds]
    have hswap₂ :
        (∑ s : 𝒮, ∑ h : Fin H, ∑ d : 𝒟, P.surgeBedCost h * d2.surgeBeds s h d) =
          ∑ h : Fin H, ∑ d : 𝒟, ∑ s : 𝒮, P.surgeBedCost h * d2.surgeBeds s h d := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun h _ ↦ Finset.sum_comm
    rw [hswap₁, hswap₂]
    refine Finset.sum_le_sum fun h _ ↦ Finset.sum_le_sum fun d _ ↦ ?_
    simpa only [specializedSurgeBeds_apply] using
      Optimization.greedyPool_isOptimal (fun s' ↦ P.netBedShortage d1 ξ s' h d)
        (P.sharedPoolBudget_nonneg (hshared h)) (σ h d) (hbed h)
        (P.isPoolingFeasible_of_isSecondStageFeasible hd2 h d)
  · rcases (isSecondStageFeasible_iff P d1 ξ d2).mp hd2 with ⟨_, _, h16, h17, _, _⟩
    refine Finset.sum_le_sum fun d _ ↦ Finset.sum_le_sum fun r _ ↦
      mul_le_mul_of_nonneg_left ?_ hot
    rw [specializedSecondStageSol_overtime, specializedOvertime_apply]
    exact max_le (by linarith [h16 r d]) (h17 r d).1

/-- Exact recourse identity: under nonnegative costs, nonnegative `maxOvertime`, nonnegative
`sharedFrac`, and the realized OR duration bound, `P.recourseValue d1 ξ` equals the objective of
`P.specializedSecondStageSol d1 ξ σ` for any specialty ordering `σ`. -/
theorem recourseValue_eq_specializedSecondStageSol [Fintype 𝒟] [Fintype ℛ] {n : ℕ}
    {d1 : FirstStageDecision ℐ 𝒮 𝒟 ℛ H} {ξ : Scenario ℐ 𝒮 𝒟 H} (σ : Fin H → 𝒟 → Fin n ≃ 𝒮)
    (hbed : ∀ h, 0 ≤ P.surgeBedCost h) (hot : 0 ≤ P.overtimeCost)
    (hotMax : 0 ≤ P.maxOvertime) (hshared : ∀ h, 0 ≤ P.sharedFrac h)
    (hor : ∀ r d, P.orDuration d1 ξ r d ≤ P.regularTime + P.maxOvertime) :
    P.recourseValue d1 ξ = P.secondStageObj (P.specializedSecondStageSol d1 ξ σ) :=
  P.recourseValue_eq_of_isMin
    (P.isSecondStageFeasible_specializedSecondStageSol σ hotMax hshared hor)
    fun _ hd2 ↦ P.specializedSecondStageSol_isOptimal σ hbed hot hshared hd2

/-- Permutation invariance of the specialized second-stage objective across any two specialty
ordering families `σ₁ σ₂`. -/
theorem specializedSecondStageSol_perm_invariant [Fintype 𝒟] [Fintype ℛ] {n : ℕ}
    (d1 : FirstStageDecision ℐ 𝒮 𝒟 ℛ H) (ξ : Scenario ℐ 𝒮 𝒟 H)
    (hshared : ∀ h, 0 ≤ P.sharedFrac h) (σ₁ σ₂ : Fin H → 𝒟 → Fin n ≃ 𝒮) :
    P.secondStageObj (P.specializedSecondStageSol d1 ξ σ₁) =
      P.secondStageObj (P.specializedSecondStageSol d1 ξ σ₂) := by
  rw [P.secondStageObj_specializedSecondStageSol_eq d1 ξ σ₁ hshared,
    P.secondStageObj_specializedSecondStageSol_eq d1 ξ σ₂ hshared]

end SpecializedOptimality

/-! ### Integrality of specialized recourse solutions (Sections 3.2 and 4.2) -/

section Integrality

variable {ℐ 𝒮 𝒟 ℛ : Type*} {H : ℕ} [Fintype ℐ] (P : ORPlanningProblem ℐ 𝒮 𝒟 ℛ H)

private lemma netBedShortage_exists_intCast {d1 : FirstStageDecision ℐ 𝒮 𝒟 ℛ H}
    {ξ : Scenario ℐ 𝒮 𝒟 H} (hξ : ξ.IsIntegralScenario) (s : 𝒮) (h : Fin H) (d : 𝒟) :
    ∃ z : ℤ, P.netBedShortage d1 ξ s h d = z := by
  obtain ⟨z, hz⟩ := (isIntegralScenario_iff ξ).mp hξ s h d
  refine ⟨z + (P.newPatientDemand d1 ξ s h d : ℤ) - (d1.u s h : ℤ), ?_⟩
  rw [netBedShortage_apply, patientDemand_apply, hz]
  push_cast
  ring

/-- Under an integral scenario and `0 ≤ P.sharedFrac h`, every greedy shared-bed allocation
`P.specializedSharedBeds d1 ξ σ s h d` is a natural number. -/
theorem specializedSharedBeds_exists_natCast {n : ℕ} (d1 : FirstStageDecision ℐ 𝒮 𝒟 ℛ H)
    {ξ : Scenario ℐ 𝒮 𝒟 H} (hξ : ξ.IsIntegralScenario) (σ : Fin H → 𝒟 → Fin n ≃ 𝒮)
    (s : 𝒮) (h : Fin H) (hshared : ∀ h', 0 ≤ P.sharedFrac h') (d : 𝒟) :
    ∃ k : ℕ, P.specializedSharedBeds d1 ξ σ s h d = k := by
  rw [specializedSharedBeds_apply]
  exact Optimization.greedyPool_exists_natCast
    (fun s' ↦ P.netBedShortage_exists_intCast hξ s' h d)
    (P.sharedPoolBudget_nonneg (hshared h)) ⟨_, by rw [sharedPoolBudget_apply]⟩ (σ h d) s

/-- Under an integral scenario and `0 ≤ P.sharedFrac h`, every greedy surge allocation
`P.specializedSurgeBeds d1 ξ σ s h d` is a natural number. -/
theorem specializedSurgeBeds_exists_natCast {n : ℕ} (d1 : FirstStageDecision ℐ 𝒮 𝒟 ℛ H)
    {ξ : Scenario ℐ 𝒮 𝒟 H} (hξ : ξ.IsIntegralScenario) (σ : Fin H → 𝒟 → Fin n ≃ 𝒮)
    (s : 𝒮) (h : Fin H) (hshared : ∀ h', 0 ≤ P.sharedFrac h') (d : 𝒟) :
    ∃ k : ℕ, P.specializedSurgeBeds d1 ξ σ s h d = k := by
  rw [specializedSurgeBeds_apply]
  exact Optimization.greedySurge_exists_natCast
    (fun s' ↦ P.netBedShortage_exists_intCast hξ s' h d)
    (P.sharedPoolBudget_nonneg (hshared h)) ⟨_, by rw [sharedPoolBudget_apply]⟩ (σ h d) s

/-- Existence of an optimal integral second-stage bed allocation: for any integral scenario, under
nonnegative costs, nonnegative `maxOvertime`, nonnegative `sharedFrac`, and the realized OR duration
bound, there exists a feasible second-stage solution attaining `P.recourseValue d1 ξ` with integer
`sharedBeds` and `surgeBeds` (Section 3.2 line 524 and Section 4.2 line 691). -/
theorem exists_integral_optimal_secondStage [Fintype 𝒮] [Fintype 𝒟] [Fintype ℛ]
    {d1 : FirstStageDecision ℐ 𝒮 𝒟 ℛ H} {ξ : Scenario ℐ 𝒮 𝒟 H} (hξ : ξ.IsIntegralScenario)
    (hbed : ∀ h, 0 ≤ P.surgeBedCost h) (hot : 0 ≤ P.overtimeCost)
    (hotMax : 0 ≤ P.maxOvertime) (hshared : ∀ h, 0 ≤ P.sharedFrac h)
    (hor : ∀ r d, P.orDuration d1 ξ r d ≤ P.regularTime + P.maxOvertime) :
    ∃ d2 : SecondStageDecision 𝒮 𝒟 ℛ H,
      P.IsSecondStageFeasible d1 ξ d2 ∧
      P.recourseValue d1 ξ = P.secondStageObj d2 ∧
      ∀ s h d, (∃ k : ℕ, d2.sharedBeds s h d = k) ∧ (∃ k : ℕ, d2.surgeBeds s h d = k) := by
  classical
  let σ : Fin H → 𝒟 → Fin (Fintype.card 𝒮) ≃ 𝒮 := fun _ _ ↦ (Fintype.equivFin 𝒮).symm
  refine ⟨P.specializedSecondStageSol d1 ξ σ,
    P.isSecondStageFeasible_specializedSecondStageSol σ hotMax hshared hor,
    P.recourseValue_eq_specializedSecondStageSol σ hbed hot hotMax hshared hor,
    fun s h d ↦ ⟨?_, ?_⟩⟩
  · rw [specializedSecondStageSol_sharedBeds]
    exact P.specializedSharedBeds_exists_natCast d1 hξ σ s h hshared d
  · rw [specializedSecondStageSol_surgeBeds]
    exact P.specializedSurgeBeds_exists_natCast d1 hξ σ s h hshared d

/-- Existence of an optimal integral second-stage bed allocation directly from the worst-case OR
duration cut `P.WorstCaseDurationCut tMax d1` and `∀ i, ξ.surgeryDur i ≤ tMax i`. -/
theorem exists_integral_optimal_secondStage_of_cut [Fintype 𝒮] [Fintype 𝒟] [Fintype ℛ]
    {tMax : ℐ → ℝ} {d1 : FirstStageDecision ℐ 𝒮 𝒟 ℛ H} {ξ : Scenario ℐ 𝒮 𝒟 H}
    (hξ : ξ.IsIntegralScenario) (hbed : ∀ h, 0 ≤ P.surgeBedCost h) (hot : 0 ≤ P.overtimeCost)
    (hotMax : 0 ≤ P.maxOvertime) (hshared : ∀ h, 0 ≤ P.sharedFrac h)
    (hcut : P.WorstCaseDurationCut tMax d1)
    (hdur : ∀ i, ξ.surgeryDur i ≤ tMax i) :
    ∃ d2 : SecondStageDecision 𝒮 𝒟 ℛ H,
      P.IsSecondStageFeasible d1 ξ d2 ∧
      P.recourseValue d1 ξ = P.secondStageObj d2 ∧
      ∀ s h d, (∃ k : ℕ, d2.sharedBeds s h d = k) ∧ (∃ k : ℕ, d2.surgeBeds s h d = k) :=
  P.exists_integral_optimal_secondStage hξ hbed hot hotMax hshared
    fun r d ↦ P.orDuration_le_of_worstCaseDurationCut hcut hdur r d

end Integrality

end ORPlanningProblem

export ORPlanningProblem (total_reserved_add_shared_eq total_reserved_add_shared_nat_eq
  sharedPoolBudget sharedPoolBudget_def sharedPoolBudget_apply sharedPoolBudget_nonneg
  WorstCaseDurationCut worstCaseDurationCut_def worstCaseDurationCut_iff
  worstCaseDurationCut_canonicalize cutFeasibleFirstStageFinset cutFeasibleFirstStageFinset_def
  mem_cutFeasibleFirstStageFinset_iff mem_feasibleFirstStageFinset_of_mem_cut
  orDuration_le_of_worstCaseDurationCut exists_isSecondStageFeasible_iff
  isSecondStageFeasible_of_worstCaseDurationCut netBedShortage netBedShortage_def
  netBedShortage_apply specializedOvertime specializedOvertime_def specializedOvertime_apply
  specializedOvertime_nonneg specializedSharedBeds specializedSharedBeds_def
  specializedSharedBeds_apply specializedSurgeBeds specializedSurgeBeds_def
  specializedSurgeBeds_apply specializedSecondStageSol specializedSecondStageSol_def
  specializedSecondStageSol_overtime specializedSecondStageSol_sharedBeds
  specializedSecondStageSol_surgeBeds specializedSharedBeds_apply_eq_ite
  isSecondStageFeasible_specializedSecondStageSol secondStageObj_specializedSecondStageSol_eq
  specializedSecondStageSol_isOptimal recourseValue_eq_specializedSecondStageSol
  specializedSecondStageSol_perm_invariant specializedSharedBeds_exists_natCast
  specializedSurgeBeds_exists_natCast exists_integral_optimal_secondStage
  exists_integral_optimal_secondStage_of_cut)

/-! ### Non-vacuity witness -/

section Witness

private noncomputable def cutWitnessProblem : ORPlanningProblem (Fin 2) (Fin 2) (Fin 2) (Fin 2) 2 :=
  { mandatory := {0}, allowedDays := fun i ↦ if i = 0 then {0, 1} else {1}
    allowedRooms := fun i ↦ if i = 0 then {0} else {0, 1}, totalBeds := ![3, 4]
    sharedFrac := ![1 / 2, 1 / 2], dailyWaitCost := ![100, 150], earliestDay := ![0, 0]
    dayIndex := fun d ↦ (d.1 : ℝ), specialtyOf := fun i ↦ i, postponeCost := ![1500, 1200]
    orOpenCost := 400, minRooms := ![1, 0], maxRooms := ![2, 2], surgeBedCost := ![110, 60]
    overtimeCost := 12, regularTime := 480, maxOvertime := 180 }

private def cutWitnessScenario : Scenario (Fin 2) (Fin 2) (Fin 2) 2 :=
  { surgeryDur := ![500, 120], los := ![![1, 1], ![0, 2]]
    existingBeds := fun s h d ↦ if s = 0 ∧ h = 0 ∧ d = 0 then 2 else 0 }

private def cutWitnessD1 : FirstStageDecision (Fin 2) (Fin 2) (Fin 2) (Fin 2) 2 :=
  { x := fun i r d ↦ if i = 0 ∧ r = 0 ∧ d = 0 then 1 else 0
    xPostpone := fun i ↦ if i = 1 then 1 else 0, y := fun r d ↦ if r = 0 ∧ d = 0 then 1 else 0
    z := fun s r d ↦ if s = 0 ∧ r = 0 ∧ d = 0 then 1 else 0, u := ![![1, 1], ![1, 1]] }

private def cutWitnessTMax : Fin 2 → ℝ := ![600, 200]

/-- Non-vacuity witness: a 2-specialty, 2-unit instance with fractional bed pooling
(`sharedFrac = ![1 / 2, 1 / 2]`, `totalBeds = ![3, 4]`) admitting a canonical feasible first-stage
decision satisfying `WorstCaseDurationCut` and an integral scenario yielding strictly positive
recourse attained by an integral optimal second-stage bed allocation. -/
theorem exists_cut_and_integral_optimal_secondStage :
    ∃ (P : ORPlanningProblem (Fin 2) (Fin 2) (Fin 2) (Fin 2) 2)
      (ξ : Scenario (Fin 2) (Fin 2) (Fin 2) 2)
      (tMax : Fin 2 → ℝ)
      (d1 : FirstStageDecision (Fin 2) (Fin 2) (Fin 2) (Fin 2) 2)
      (d2 : SecondStageDecision (Fin 2) (Fin 2) (Fin 2) 2),
      ξ.IsIntegralScenario ∧ d1 ∈ P.cutFeasibleFirstStageFinset tMax ∧
        (∀ i, ξ.surgeryDur i ≤ tMax i) ∧
        P.IsSecondStageFeasible d1 ξ d2 ∧ P.recourseValue d1 ξ = P.secondStageObj d2 ∧
        0 < P.recourseValue d1 ξ ∧
        ∀ s h d, (∃ k : ℕ, d2.sharedBeds s h d = k) ∧ (∃ k : ℕ, d2.surgeBeds s h d = k) := by
  have hscen : cutWitnessScenario.IsIntegralScenario := by
    rw [isIntegralScenario_iff]
    intro s h d
    by_cases hs : s = 0 ∧ h = 0 ∧ d = 0 <;>
      [exact ⟨2, by simp [cutWitnessScenario, hs]⟩; exact ⟨0, by simp [cutWitnessScenario, hs]⟩]
  have hceil : ∀ h : Fin 2,
      ⌈(1 - cutWitnessProblem.sharedFrac h) * (cutWitnessProblem.totalBeds h : ℝ)⌉ = 2 :=
    fun h ↦ by fin_cases h <;> rw [Int.ceil_eq_iff] <;> simp [cutWitnessProblem] <;> norm_num
  have hf1 : cutWitnessProblem.IsFirstStageFeasible cutWitnessD1 := by
    rw [isFirstStageFeasible_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi; obtain rfl : i = 0 := Finset.mem_singleton.mp hi
      simp only [cutWitnessProblem, cutWitnessD1, Fin.isValue, ↓reduceIte]; decide
    · intro i hi; have hne : i ≠ 0 := by simpa [cutWitnessProblem] using hi
      have hi1 : i = 1 := by omega
      subst hi1; simp only [cutWitnessProblem, cutWitnessD1, Fin.isValue]; decide
    · intro r d; fin_cases r <;> fin_cases d <;> simp [cutWitnessD1]
    · intro i r hr d hd; fin_cases i <;> fin_cases r <;> fin_cases d <;>
        simp [cutWitnessProblem, cutWitnessD1] at hr hd ⊢
    · intro s; fin_cases s <;> (simp only [cutWitnessProblem, cutWitnessD1]; decide)
    · intro h; rw [hceil h]; fin_cases h <;> simp [cutWitnessD1] <;> norm_num
    · intro i r hr d hd; fin_cases i <;> fin_cases r <;> fin_cases d <;> simp [cutWitnessD1]
    · intro i hi; fin_cases i <;> simp [cutWitnessD1]
    · intro r d; fin_cases r <;> fin_cases d <;> simp [cutWitnessD1]
    · intro s r d; fin_cases s <;> fin_cases r <;> fin_cases d <;> simp [cutWitnessD1]
  have hcan : cutWitnessProblem.IsCanonicalFirstStage cutWitnessD1 := by
    rw [isCanonicalFirstStage_iff]
    refine ⟨fun i r d hnot ↦ ?_, fun i hi ↦ ?_⟩
    · fin_cases i <;> fin_cases r <;> fin_cases d <;>
        simp [cutWitnessProblem, cutWitnessD1] at hnot ⊢
    · obtain rfl : i = 0 := Finset.mem_singleton.mp hi; simp [cutWitnessD1]
  have hcut : cutWitnessProblem.WorstCaseDurationCut cutWitnessTMax cutWitnessD1 := by
    rw [worstCaseDurationCut_iff]
    intro r d; fin_cases r <;> fin_cases d <;>
      simp [cutWitnessProblem, cutWitnessTMax, cutWitnessD1] <;> norm_num
  have hdur : ∀ i, cutWitnessScenario.surgeryDur i ≤ cutWitnessTMax i := fun i ↦ by
    fin_cases i <;> simp [cutWitnessScenario, cutWitnessTMax] <;> norm_num
  have hbed : ∀ h, 0 ≤ cutWitnessProblem.surgeBedCost h := fun h ↦ by
    fin_cases h <;> norm_num [cutWitnessProblem]
  have hshared : ∀ h, 0 ≤ cutWitnessProblem.sharedFrac h := fun h ↦ by
    fin_cases h <;> norm_num [cutWitnessProblem]
  obtain ⟨d2, hd2, hrec, hint⟩ := cutWitnessProblem.exists_integral_optimal_secondStage_of_cut
    hscen hbed (by norm_num [cutWitnessProblem]) (by norm_num [cutWitnessProblem])
    hshared hcut hdur
  have hpos : 0 < cutWitnessProblem.recourseValue cutWitnessD1 cutWitnessScenario := by
    have hor0 : cutWitnessProblem.orDuration cutWitnessD1 cutWitnessScenario 0 0 = 500 := by
      simp [orDuration_apply, cutWitnessProblem, cutWitnessD1, cutWitnessScenario]
    have hge : 12 * 20 ≤ cutWitnessProblem.secondStageObj d2 := by
      rcases (isSecondStageFeasible_iff cutWitnessProblem cutWitnessD1 cutWitnessScenario d2).mp
        hd2 with ⟨_, _, h16, h17, _, h19⟩
      have hov : 20 ≤ d2.overtime 0 0 := by
        have h16_0 := h16 0 0
        rw [hor0] at h16_0
        norm_num [cutWitnessProblem] at h16_0
        linarith
      have hot_nonneg : ∀ d r, 0 ≤ cutWitnessProblem.overtimeCost * d2.overtime r d :=
        fun d r ↦ mul_nonneg (by norm_num [cutWitnessProblem]) (h17 r d).1
      rw [secondStageObj_apply]
      have hbeds_nonneg : 0 ≤ ∑ s : Fin 2, ∑ h : Fin 2, ∑ d : Fin 2,
          cutWitnessProblem.surgeBedCost h * d2.surgeBeds s h d :=
        Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun h _ ↦ Finset.sum_nonneg fun d _ ↦
          mul_nonneg (hbed h) (h19 s h d)
      have hot_le : cutWitnessProblem.overtimeCost * d2.overtime 0 0 ≤
          ∑ d : Fin 2, ∑ r : Fin 2, cutWitnessProblem.overtimeCost * d2.overtime r d := by
        have hr0 : cutWitnessProblem.overtimeCost * d2.overtime 0 0 ≤
            ∑ r : Fin 2, cutWitnessProblem.overtimeCost * d2.overtime r 0 :=
          Finset.single_le_sum (fun r _ ↦ hot_nonneg 0 r) (Finset.mem_univ 0)
        exact hr0.trans (Finset.single_le_sum
          (fun d _ ↦ Finset.sum_nonneg fun r _ ↦ hot_nonneg d r) (Finset.mem_univ 0))
      have hmul : 12 * 20 ≤ cutWitnessProblem.overtimeCost * d2.overtime 0 0 := by
        norm_num [cutWitnessProblem]; linarith
      linarith
    linarith
  exact ⟨cutWitnessProblem, cutWitnessScenario, cutWitnessTMax, cutWitnessD1, d2,
    hscen, (mem_cutFeasibleFirstStageFinset_iff _ _ _).mpr ⟨hf1, hcan, hcut⟩,
    hdur, hd2, hrec, hpos, hint⟩

end Witness

end Papers.arxiv_2602_15269
