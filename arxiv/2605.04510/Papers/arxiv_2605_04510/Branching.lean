module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonard Boussioux, Alexandre Jacquillat,
   Ryne Reger, Jacob Wachspress, "Predictive and Prescriptive AI toward Optimizing Wildfire
   Suppression", arXiv:2605.04510 (v2), https://arxiv.org/abs/2605.04510v2. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Probability.Moments.MeanStdRisk
public import Papers.arxiv_2605_04510.SetPartition

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Fire-Demand and Crew-Supply Branching Rules and Dual-Aware Selection

Formalizes the fire-demand and crew-supply branching disjunctions, master node interval and
equality constraints, pricing digraph arc filtering, maximum-variance branching (Lemma EC.3
and Proposition 4), and dual-aware perturbed maximum-variance selection (`arXiv:2605.04510v2`,
Section 5.3 and Appendix B.8 (EC.2.8)) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2605_04510.PrimalSolution`
- `Papers.arxiv_2605_04510.fireBranchSum`,
  `Papers.arxiv_2605_04510.FireDemandDisjunction`,
  `Papers.arxiv_2605_04510.crewBranchSum`,
  `Papers.arxiv_2605_04510.CrewSupplyDisjunction`
- `Papers.arxiv_2605_04510.fireDemandDisjunction_of_IP`,
  `Papers.arxiv_2605_04510.crewSupplyDisjunction_of_IP`,
  `Papers.arxiv_2605_04510.setPartitionIPFeasibleSet_partition_fire`,
  `Papers.arxiv_2605_04510.setPartitionIPFeasibleSet_partition_crew`
- `Papers.arxiv_2605_04510.FireIntervalConstraint`,
  `Papers.arxiv_2605_04510.CrewEqualityConstraint`,
  `Papers.arxiv_2605_04510.FireArcRespectsInterval`,
  `Papers.arxiv_2605_04510.CrewArcRespectsBranch`
- `Papers.arxiv_2605_04510.fireDemandVar`, `Papers.arxiv_2605_04510.crewSupplyVar`,
  `Papers.arxiv_2605_04510.exists_support_le_and_gt_floor_of_fireDemandVar_pos`,
  `Papers.arxiv_2605_04510.exists_support_le_and_gt_floor_of_crewSupplyVar_pos`,
  `Papers.arxiv_2605_04510.not_fireDemandDisjunction_of_fireDemandVar_pos`,
  `Papers.arxiv_2605_04510.not_crewSupplyDisjunction_of_crewSupplyVar_pos`,
  `Papers.arxiv_2605_04510.exists_ip_le_of_zero_variance`
- `Papers.arxiv_2605_04510.dualFireDemandVar`,
  `Papers.arxiv_2605_04510.dualCrewSupplyVar`,
  `Papers.arxiv_2605_04510.dualAware_min_var_fire`,
  `Papers.arxiv_2605_04510.dualAware_min_var_crew`,
  `Papers.arxiv_2605_04510.perturbedDual_min_var`

## Source correspondence

Corresponds to Section 5.3 (Equations (11)–(12), Proposition 4, and dual-aware variable
selection) and Appendix B.8 (EC.2.8: Lemma EC.3 and Proof of Proposition 4) of `main.tex`
(`arXiv:2605.04510v2`).

## Formalization notes

None.
-/

public section
namespace Papers.arxiv_2605_04510
open Finset ProbabilityTheory TauCeti

/-- Primal solution pair `(z, y)` of crew route weights and fire suppression plan weights. -/
abbrev PrimalSolution {T J : ℕ} {G : Type*} (crews : Fin J → CrewSpec T G)
    (fires : G → FireSpec T J) : Type _ :=
  (∀ j : Fin J, CrewRoute (crews j) → ℝ) × (∀ g : G, FirePlan (fires g) → ℝ)

/-- Weighted sum of a `{0, 1}` indicator vanishes iff every positive-weight point fails `P`. -/
theorem sum_ite_one_mul_eq_zero_iff {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P]
    {w : α → ℝ} (hw0 : ∀ a, 0 ≤ w a) :
    (∑ a, (if P a then (1 : ℝ) else 0) * w a = 0) ↔ ∀ a, 0 < w a → ¬P a := by
  rw [sum_eq_zero_iff_of_nonneg fun a _ ↦ mul_nonneg (by split_ifs <;> norm_num) (hw0 a)]
  refine ⟨fun h a _ hP ↦ by have h0 := h a (mem_univ a); simp [hP] at h0; linarith,
    fun h a _ ↦ ?_⟩
  by_cases ha : 0 < w a
  · simp [h a ha]
  · rw [le_antisymm (not_lt.mp ha) (hw0 a), mul_zero]

/-- Weighted sum of a `{0, 1}` indicator over a probability vector equals `1` iff every
positive-weight point satisfies `P`. -/
theorem sum_ite_one_mul_eq_one_iff {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P]
    {w : α → ℝ} (hw0 : ∀ a, 0 ≤ w a) (hw1 : ∑ a, w a = 1) :
    (∑ a, (if P a then (1 : ℝ) else 0) * w a = 1) ↔ ∀ a, 0 < w a → P a := by
  have hsp : (∑ a, (if P a then (1 : ℝ) else 0) * w a) +
      (∑ a, (if ¬P a then (1 : ℝ) else 0) * w a) = 1 :=
    (sum_add_distrib.symm.trans (sum_congr rfl fun _ _ ↦ by split_ifs <;> ring)).trans hw1
  have hz := sum_ite_one_mul_eq_zero_iff (fun a ↦ ¬P a) hw0
  exact ⟨fun h1 a ha ↦ not_not.mp (hz.mp (by linarith) a ha),
    fun hall ↦ by have := hz.mpr fun a ha hn ↦ hn (hall a ha); linarith⟩

/-! ### 1. Branching Disjunctions, Master Node Constraints, and Pricing Arc Filtering -/

section Disjunctions
variable {T J : ℕ} {G : Type*}

/-- Aggregate weight `∑_{q ∈ Q_g} 1[B_{qt} > d] y_{gq}` of plans exceeding demand `d`. -/
noncomputable def fireBranchSum {fires : G → FireSpec T J} (y : ∀ g : G, FirePlan (fires g) → ℝ)
    (g : G) (t d : ℕ) : ℝ := ∑ q, (if d < fireDemand q t then (1 : ℝ) else 0) * y g q

/-- Definitional formula for `fireBranchSum`. -/
theorem fireBranchSum_def {fires : G → FireSpec T J} (y : ∀ g : G, FirePlan (fires g) → ℝ)
    (g : G) (t d : ℕ) : fireBranchSum y g t d =
      ∑ q : FirePlan (fires g), (if d < fireDemand q t then (1 : ℝ) else 0) * y g q := by rfl

/-- Disjunctive fire-demand branching condition `fireBranchSum y g t d ∈ {0, 1}`. -/
def FireDemandDisjunction (fires : G → FireSpec T J) (y : ∀ g : G, FirePlan (fires g) → ℝ)
    (g : G) (t d : ℕ) : Prop := fireBranchSum y g t d = 0 ∨ fireBranchSum y g t d = 1

/-- Simp characterization of `FireDemandDisjunction`. -/
@[simp] theorem fireDemandDisjunction_iff {fires : G → FireSpec T J}
    {y : ∀ g : G, FirePlan (fires g) → ℝ} {g : G} {t d : ℕ} :
    FireDemandDisjunction fires y g t d ↔
      fireBranchSum y g t d = 0 ∨ fireBranchSum y g t d = 1 := by exact Iff.rfl

/-- Aggregate weight `∑_{p ∈ P_j} 1[A_{pgt} = 1] z_{jp}` of routes working on fire `g` at `t`. -/
noncomputable def crewBranchSum {crews : Fin J → CrewSpec T G}
    (z : ∀ j : Fin J, CrewRoute (crews j) → ℝ) (j : Fin J) (g : G) (t : ℕ) : ℝ :=
  ∑ p, (if crewAssign p g t = 1 then (1 : ℝ) else 0) * z j p

/-- Definitional formula for `crewBranchSum`. -/
theorem crewBranchSum_def {crews : Fin J → CrewSpec T G}
    (z : ∀ j : Fin J, CrewRoute (crews j) → ℝ) (j : Fin J) (g : G) (t : ℕ) :
    crewBranchSum z j g t =
      ∑ p : CrewRoute (crews j), (if crewAssign p g t = 1 then (1 : ℝ) else 0) * z j p := by rfl

/-- Disjunctive crew-supply branching condition `crewBranchSum z j g t ∈ {0, 1}`. -/
def CrewSupplyDisjunction (crews : Fin J → CrewSpec T G)
    (z : ∀ j : Fin J, CrewRoute (crews j) → ℝ) (j : Fin J) (g : G) (t : ℕ) : Prop :=
  crewBranchSum z j g t = 0 ∨ crewBranchSum z j g t = 1

/-- Simp characterization of `CrewSupplyDisjunction`. -/
@[simp] theorem crewSupplyDisjunction_iff {crews : Fin J → CrewSpec T G}
    {z : ∀ j : Fin J, CrewRoute (crews j) → ℝ} {j : Fin J} {g : G} {t : ℕ} :
    CrewSupplyDisjunction crews z j g t ↔
      crewBranchSum z j g t = 0 ∨ crewBranchSum z j g t = 1 := by exact Iff.rfl

private theorem ind_zo {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] (w : α → ℝ)
    (hs : ∑ a, w a = 1) (hi : ∀ a, w a = 0 ∨ w a = 1) :
    (∑ a, (if P a then (1 : ℝ) else 0) * w a = 0) ∨
      (∑ a, (if P a then (1 : ℝ) else 0) * w a = 1) := by
  obtain ⟨a₀, ha₀, hz⟩ := exists_unique_one_of_sum_eq_one w hs hi
  rw [sum_eq_single a₀ (fun a _ h ↦ by rw [hz a h, mul_zero])
    (fun h ↦ absurd (mem_univ a₀) h), ha₀, mul_one]; split_ifs <;> simp

/-- Every integer-feasible set-partitioning solution satisfies the fire-demand disjunction. -/
theorem fireDemandDisjunction_of_IP {crews : Fin J → CrewSpec T G} {fires : G → FireSpec T J}
    {z : ∀ j : Fin J, CrewRoute (crews j) → ℝ} {y : ∀ g : G, FirePlan (fires g) → ℝ}
    (h : IsSetPartitionIPFeasible crews fires z y) (g : G) (t d : ℕ) :
    FireDemandDisjunction fires y g t d := by
  rw [isSetPartitionIPFeasible_def, isSetPartitionLPFeasible_def] at h
  exact ind_zo _ _ (h.1.1 g) (h.2.2 g)

/-- Every integer-feasible set-partitioning solution satisfies the crew-supply disjunction. -/
theorem crewSupplyDisjunction_of_IP {crews : Fin J → CrewSpec T G} {fires : G → FireSpec T J}
    {z : ∀ j : Fin J, CrewRoute (crews j) → ℝ} {y : ∀ g : G, FirePlan (fires g) → ℝ}
    (h : IsSetPartitionIPFeasible crews fires z y) (j : Fin J) (g : G) (t : ℕ) :
    CrewSupplyDisjunction crews z j g t := by
  rw [isSetPartitionIPFeasible_def, isSetPartitionLPFeasible_def] at h
  exact ind_zo _ _ (h.1.2.1 j) (h.2.1 j)

private theorem set_part_zo {α : Type*} (S : Set α) (f : α → ℝ) (hf : ∀ x ∈ S, f x = 0 ∨ f x = 1) :
    S = ({x ∈ S | f x = 0} ∪ {x ∈ S | f x = 1}) ∧ Disjoint {x ∈ S | f x = 0} {x ∈ S | f x = 1} :=
  ⟨Set.ext fun x ↦ ⟨fun hx ↦ (hf x hx).elim (fun h ↦ Or.inl ⟨hx, h⟩) (fun h ↦ Or.inr ⟨hx, h⟩),
    fun hx ↦ hx.elim And.left And.left⟩,
   Set.disjoint_left.mpr fun _ h0 h1 ↦ by linarith [h0.2, h1.2]⟩

/-- The two fire-demand child constraints partition `setPartitionIPFeasibleSet crews fires`. -/
theorem setPartitionIPFeasibleSet_partition_fire (crews : Fin J → CrewSpec T G)
    (fires : G → FireSpec T J) (g : G) (t d : ℕ) : setPartitionIPFeasibleSet crews fires =
      ({x ∈ setPartitionIPFeasibleSet crews fires | fireBranchSum x.2 g t d = 0} ∪
       {x ∈ setPartitionIPFeasibleSet crews fires | fireBranchSum x.2 g t d = 1}) ∧
    Disjoint {x ∈ setPartitionIPFeasibleSet crews fires | fireBranchSum x.2 g t d = 0}
      {x ∈ setPartitionIPFeasibleSet crews fires | fireBranchSum x.2 g t d = 1} :=
  set_part_zo _ _ fun _ hx ↦ fireDemandDisjunction_iff.mp
    (fireDemandDisjunction_of_IP (mem_setPartitionIPFeasibleSet.mp hx) g t d)

/-- The two crew-supply child constraints partition `setPartitionIPFeasibleSet crews fires`. -/
theorem setPartitionIPFeasibleSet_partition_crew (crews : Fin J → CrewSpec T G)
    (fires : G → FireSpec T J) (j : Fin J) (g : G) (t : ℕ) : setPartitionIPFeasibleSet crews fires =
      ({x ∈ setPartitionIPFeasibleSet crews fires | crewBranchSum x.1 j g t = 0} ∪
       {x ∈ setPartitionIPFeasibleSet crews fires | crewBranchSum x.1 j g t = 1}) ∧
    Disjoint {x ∈ setPartitionIPFeasibleSet crews fires | crewBranchSum x.1 j g t = 0}
      {x ∈ setPartitionIPFeasibleSet crews fires | crewBranchSum x.1 j g t = 1} :=
  set_part_zo _ _ fun _ hx ↦ crewSupplyDisjunction_iff.mp
    (crewSupplyDisjunction_of_IP (mem_setPartitionIPFeasibleSet.mp hx) j g t)

/-- Master interval constraint `∑_{q ∈ Q_g} 1[d₁ < B_{qt} ≤ d₂] y_{gq} = 1`. -/
def FireIntervalConstraint (fires : G → FireSpec T J) (y : ∀ g : G, FirePlan (fires g) → ℝ)
    (g : G) (t : ℕ) (d₁ d₂ : ℤ) : Prop :=
  ∑ q, (if d₁ < (fireDemand q t : ℤ) ∧ (fireDemand q t : ℤ) ≤ d₂ then (1 : ℝ) else 0) * y g q = 1

/-- Definitional characterization of `FireIntervalConstraint`. -/
theorem fireIntervalConstraint_def (fires : G → FireSpec T J)
    (y : ∀ g : G, FirePlan (fires g) → ℝ) (g : G) (t : ℕ) (d₁ d₂ : ℤ) :
    FireIntervalConstraint fires y g t d₁ d₂ ↔ ∑ q : FirePlan (fires g),
      (if d₁ < (fireDemand q t : ℤ) ∧ (fireDemand q t : ℤ) ≤ d₂ then (1 : ℝ) else 0) * y g q =
        1 :=
  by exact Iff.rfl

/-- Master crew-assignment equality constraint `∑_{p ∈ P_j} 1[A_{pgt} = k] z_{jp} = 1`. -/
def CrewEqualityConstraint (crews : Fin J → CrewSpec T G)
    (z : ∀ j : Fin J, CrewRoute (crews j) → ℝ) (j : Fin J) (g : G) (t k : ℕ) : Prop :=
  ∑ p, (if crewAssign p g t = k then (1 : ℝ) else 0) * z j p = 1

/-- Definitional characterization of `CrewEqualityConstraint`. -/
theorem crewEqualityConstraint_def (crews : Fin J → CrewSpec T G)
    (z : ∀ j : Fin J, CrewRoute (crews j) → ℝ) (j : Fin J) (g : G) (t k : ℕ) :
    CrewEqualityConstraint crews z j g t k ↔ ∑ p : CrewRoute (crews j),
      (if crewAssign p g t = k then (1 : ℝ) else 0) * z j p = 1 := by exact Iff.rfl

/-- Equivalence between the two fire-demand child constraints and `FireIntervalConstraint`. -/
theorem fireBranchSum_iff_interval {fires : G → FireSpec T J}
    {y : ∀ g : G, FirePlan (fires g) → ℝ} {g : G} (t d : ℕ) (hy0 : ∀ q, 0 ≤ y g q)
    (hy1 : ∑ q, y g q = 1) :
    (fireBranchSum y g t d = 0 ↔ FireIntervalConstraint fires y g t (-1) (d : ℤ)) ∧
    (fireBranchSum y g t d = 1 ↔ FireIntervalConstraint fires y g t (d : ℤ) (J : ℤ)) := by
  rw [fireBranchSum_def, fireIntervalConstraint_def, fireIntervalConstraint_def,
    sum_ite_one_mul_eq_zero_iff _ hy0, sum_ite_one_mul_eq_one_iff _ hy0 hy1,
    sum_ite_one_mul_eq_one_iff _ hy0 hy1, sum_ite_one_mul_eq_one_iff _ hy0 hy1]
  exact ⟨⟨fun h q hq ↦ by have := not_lt.mp (h q hq); omega,
      fun h q hq ↦ by have := h q hq; omega⟩,
    ⟨fun h q hq ↦ by have := h q hq; have := fireDemand_le q t; omega,
     fun h q hq ↦ by have := h q hq; omega⟩⟩

/-- Equivalence between the two crew-supply child constraints and `CrewEqualityConstraint`. -/
theorem crewBranchSum_iff_equality {crews : Fin J → CrewSpec T G}
    {z : ∀ j : Fin J, CrewRoute (crews j) → ℝ} {j : Fin J} (g : G) (t : ℕ)
    (hz0 : ∀ p, 0 ≤ z j p) (hz1 : ∑ p, z j p = 1) :
    (crewBranchSum z j g t = 0 ↔ CrewEqualityConstraint crews z j g t 0) ∧
    (crewBranchSum z j g t = 1 ↔ CrewEqualityConstraint crews z j g t 1) := by
  rw [crewBranchSum_def, crewEqualityConstraint_def, crewEqualityConstraint_def,
    sum_ite_one_mul_eq_zero_iff _ hz0, sum_ite_one_mul_eq_one_iff _ hz0 hz1]
  exact ⟨⟨fun h p hp ↦ (crewAssign_mem_zero_one p g t).resolve_right (h p hp),
    fun h p hp h1 ↦ by linarith [h p hp]⟩, Iff.rfl⟩

/-- Pricing arc filter on `fireDigraph spec` enforcing `d₁ < x_a ≤ d₂` at departure time `t`. -/
def FireArcRespectsInterval {spec : FireSpec T J} (t : ℕ) (d₁ d₂ : ℤ) {n₁ n₂ : FireNode spec}
    (h : (fireDigraph spec).Adj n₁ n₂) : Prop :=
  n₁.time = t → d₁ < (fireArcReqCrews h : ℤ) ∧ (fireArcReqCrews h : ℤ) ≤ d₂

/-- Pricing arc filter on `crewDigraph spec` enforcing `A_{pgt} = 1` (`k = true`) or `A_{pgt} = 0`
(`k = false`) by removing violating arcs at period `t`. -/
def CrewArcRespectsBranch (spec : CrewSpec T G) (k : Bool) (g : G) (t : ℕ)
    (n₁ n₂ : CrewNode spec) : Prop :=
  if k then (n₁.time ≤ t ∧ t < n₂.time) → IsCrewWorkingArc spec n₁ n₂ g t
  else ¬IsCrewWorkingArc spec n₁ n₂ g t

/-- Removing violating arcs at `t ∈ {1, ..., T}` filters fire plans to `d₁ < B_{qt} ≤ d₂`. -/
theorem firePlan_respects_interval_iff {spec : FireSpec T J} (q : FirePlan spec) {t : ℕ}
    (ht : t ∈ Icc 1 T) (d₁ d₂ : ℤ) :
    (∀ a ∈ q.walk.arrows, FireArcRespectsInterval t d₁ d₂ a.2.2.down) ↔
      d₁ < (fireDemand q t : ℤ) ∧ (fireDemand q t : ℤ) ≤ d₂ := by
  rw [mem_Icc] at ht
  have hat : ∀ {n₁ n₂ : FireNode spec} (w : ArrowWalk (fireDigraph spec).AdjHom n₁ n₂),
      n₁.time ≤ t → t < n₂.time → ∃ a ∈ w.arrows, a.1.time = t := fun w h1 h2 ↦ by
    induction w with
    | nil => omega
    | @cons y z _ e ih =>
      have := e.down.1; by_cases hty : t = y.time; · exact ⟨⟨y, z, e⟩, by simp, hty.symm⟩
      · obtain ⟨a, ha, hta⟩ := ih (by omega); exact ⟨a, by simp [ha], hta⟩
  obtain ⟨a₀, ha₀, ht₀⟩ := hat q.walk (FireNode.time_start ▸ ht.1) (by rw [q.target_time]; omega)
  exact ⟨fun hall ↦ fireDemand_eq_of_mem_arrows q ha₀ ht₀ ▸ hall a₀ ha₀ ht₀,
    fun hdem a ha hta ↦ fireDemand_eq_of_mem_arrows q ha hta ▸ hdem⟩

/-- Removing violating arcs at `t ∈ {1, ..., T}` filters crew routes to `A_{pgt} ∈ {0, 1}`. -/
theorem crewRoute_respects_branch_iff {spec : CrewSpec T G} (p : CrewRoute spec) (k : Bool)
    (g : G) {t : ℕ} (ht : t ∈ Icc 1 T) :
    (∀ a ∈ p.walk.arrows, CrewArcRespectsBranch spec k g t a.1 a.2.1) ↔
      crewAssign p g t = (if k then 1 else 0) := by
  rw [mem_Icc] at ht; cases k
  · simp only [CrewArcRespectsBranch, Bool.false_eq_true, ↓reduceIte, crewAssign_eq_zero_iff]
    push Not; exact Iff.rfl
  · simp only [CrewArcRespectsBranch, ↓reduceIte, crewAssign_eq_one_iff]; refine ⟨fun hall ↦ ?_, ?_⟩
    · have hsp : ∀ {n₁ n₂ : CrewNode spec} (w : ArrowWalk (crewDigraph spec).AdjHom n₁ n₂),
          n₁.time ≤ t → t < n₂.time → ∃ a ∈ w.arrows, a.1.time ≤ t ∧ t < a.2.1.time :=
        fun w h1 h2 ↦ by
          induction w with
          | nil => omega
          | @cons y z _ e ih =>
            by_cases hty : y.time ≤ t; · exact ⟨⟨y, z, e⟩, by simp, hty, h2⟩
            · obtain ⟨a, ha, hs⟩ := ih (by omega); exact ⟨a, by simp [ha], hs⟩
      obtain ⟨a₀, ha₀, hs⟩ :=
        hsp p.walk (CrewNode.time_start ▸ ht.1) (by rw [p.target_time]; omega)
      exact ⟨a₀, ha₀, hall a₀ ha₀ hs⟩
    · rintro ⟨a₀, ha₀, hw⟩ a ha hs
      have hs₀ : a₀.1.time ≤ t ∧ t < a₀.2.1.time :=
        ⟨hw.2.2.le, hw.2.2 ▸ crewDigraph_time_lt a₀.2.2.down⟩
      have huniq : ∀ {n₁ n₂ : CrewNode spec} (w : ArrowWalk (crewDigraph spec).AdjHom n₁ n₂)
          {a₁ a₂ : Σ u v, (crewDigraph spec).AdjHom u v}, a₁ ∈ w.arrows → a₂ ∈ w.arrows →
          (a₁.1.time ≤ t ∧ t < a₁.2.1.time) → (a₂.1.time ≤ t ∧ t < a₂.2.1.time) → a₁ = a₂ := by
        intro n₁ n₂ w; induction w with
        | nil => intro _ _ h; simp at h
        | @cons y z _ _ ih =>
          intro a₁ a₂ ha₁ ha₂ h₁ h₂
          rw [ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton] at ha₁ ha₂
          rcases ha₁ with ha₁ | rfl <;> rcases ha₂ with ha₂ | rfl
          · exact ih ha₁ ha₂ h₁ h₂
          · obtain ⟨_, p₂, _⟩ := ArrowWalk.exists_eq_comp_cons_comp_of_mem_arrows ha₁
            have h1 : a₁.2.1.time ≤ y.time := crewWalk_time_le p₂
            have h2 : t < a₁.2.1.time := h₁.2; have h3 : y.time ≤ t := h₂.1; omega
          · obtain ⟨_, p₂, _⟩ := ArrowWalk.exists_eq_comp_cons_comp_of_mem_arrows ha₂
            have h1 : a₂.2.1.time ≤ y.time := crewWalk_time_le p₂
            have h2 : t < a₂.2.1.time := h₂.2; have h3 : y.time ≤ t := h₁.1; omega
          · rfl
      rwa [huniq p.walk ha ha₀ hs hs₀]
end Disjunctions

/-! ### 2. Maximum-Variance Branching, Lemma `lem:cut feasible`, and Proposition `prop:min_var` -/

section MaxVariance
variable {T J : ℕ} {G : Type*}

/-- Fire-demand variance `v(g, t) = (∑_q B_{qt}^2 y_{gq}) - (∑_q B_{qt} y_{gq})^2`. -/
noncomputable def fireDemandVar {fires : G → FireSpec T J}
    (y : ∀ g : G, FirePlan (fires g) → ℝ) (g : G) (t : ℕ) : ℝ :=
  (∑ q, ((fireDemand q t : ℝ) ^ 2) * y g q) - (∑ q, (fireDemand q t : ℝ) * y g q) ^ 2

/-- Definitional formula for `fireDemandVar`. -/
theorem fireDemandVar_def {fires : G → FireSpec T J}
    (y : ∀ g : G, FirePlan (fires g) → ℝ) (g : G) (t : ℕ) : fireDemandVar y g t =
      (∑ q : FirePlan (fires g), ((fireDemand q t : ℝ) ^ 2) * y g q) -
        (∑ q : FirePlan (fires g), (fireDemand q t : ℝ) * y g q) ^ 2 := by rfl

/-- Crew-supply variance `w(j, g, t) = (∑_p A_{pgt}^2 z_{jp}) - (∑_p A_{pgt} z_{jp})^2`. -/
noncomputable def crewSupplyVar {crews : Fin J → CrewSpec T G}
    (z : ∀ j : Fin J, CrewRoute (crews j) → ℝ) (j : Fin J) (g : G) (t : ℕ) : ℝ :=
  (∑ p, ((crewAssign p g t : ℝ) ^ 2) * z j p) - (∑ p, (crewAssign p g t : ℝ) * z j p) ^ 2

/-- Definitional formula for `crewSupplyVar`. -/
theorem crewSupplyVar_def {crews : Fin J → CrewSpec T G}
    (z : ∀ j : Fin J, CrewRoute (crews j) → ℝ) (j : Fin J) (g : G) (t : ℕ) :
    crewSupplyVar z j g t = (∑ p : CrewRoute (crews j), ((crewAssign p g t : ℝ) ^ 2) * z j p) -
      (∑ p : CrewRoute (crews j), (crewAssign p g t : ℝ) * z j p) ^ 2 := by rfl

/-- Exact identity between `fireDemandVar` and `ProbabilityTheory.finVariance`. -/
theorem fireDemandVar_eq_finVariance {fires : G → FireSpec T J}
    {y : ∀ g : G, FirePlan (fires g) → ℝ} {g : G} (hy1 : ∑ q : FirePlan (fires g), y g q = 1)
    (t : ℕ) : fireDemandVar y g t = finVariance (y g) (fun q ↦ (fireDemand q t : ℝ)) := by
  rw [fireDemandVar_def, finVariance_eq_sub_sq hy1, finMean_def]
  congr 1 <;> [exact sum_congr rfl fun _ _ ↦ mul_comm _ _;
    exact congrArg (· ^ 2) (sum_congr rfl fun _ _ ↦ mul_comm _ _)]

/-- Exact identity between `crewSupplyVar` and `ProbabilityTheory.finVariance`. -/
theorem crewSupplyVar_eq_finVariance {crews : Fin J → CrewSpec T G}
    {z : ∀ j : Fin J, CrewRoute (crews j) → ℝ} {j : Fin J}
    (hz1 : ∑ p : CrewRoute (crews j), z j p = 1) (g : G) (t : ℕ) :
    crewSupplyVar z j g t = finVariance (z j) (fun p ↦ (crewAssign p g t : ℝ)) := by
  rw [crewSupplyVar_def, finVariance_eq_sub_sq hz1, finMean_def]
  congr 1 <;> [exact sum_congr rfl fun _ _ ↦ mul_comm _ _;
    exact congrArg (· ^ 2) (sum_congr rfl fun _ _ ↦ mul_comm _ _)]

/-- Nonnegativity of `fireDemandVar` on the probability simplex. -/
theorem fireDemandVar_nonneg {fires : G → FireSpec T J} {y : ∀ g : G, FirePlan (fires g) → ℝ}
    {g : G} (hy0 : ∀ q, 0 ≤ y g q) (hy1 : ∑ q, y g q = 1) (t : ℕ) : 0 ≤ fireDemandVar y g t :=
  fireDemandVar_eq_finVariance hy1 t ▸ finVariance_nonneg hy0 _

/-- Nonnegativity of `crewSupplyVar` on the probability simplex. -/
theorem crewSupplyVar_nonneg {crews : Fin J → CrewSpec T G}
    {z : ∀ j : Fin J, CrewRoute (crews j) → ℝ} {j : Fin J} (hz0 : ∀ p, 0 ≤ z j p)
    (hz1 : ∑ p, z j p = 1) (g : G) (t : ℕ) : 0 ≤ crewSupplyVar z j g t :=
  crewSupplyVar_eq_finVariance hz1 g t ▸ finVariance_nonneg hz0 _

private theorem exists_pos_one {ι : Type*} [Fintype ι] {w : ι → ℝ}
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) : ∃ i₀ : ι, 0 < w i₀ := by
  by_contra h; push Not at h
  linarith [sum_eq_zero (s := univ) fun i _ ↦ le_antisymm (h i) (hw0 i)]

private theorem finVar_zero_const {ι : Type*} [Fintype ι] {w : ι → ℝ} (hw0 : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) (X : ι → ℕ) :
    finVariance w (fun i ↦ (X i : ℝ)) = 0 ↔ ∃ c : ℕ, ∀ i, 0 < w i → X i = c := by
  rw [finVariance_def]; refine ⟨fun h0 ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
  · have ht := (sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_nonneg (hw0 i) (sq_nonneg _)).mp h0
    obtain ⟨i₀, hi₀⟩ := exists_pos_one hw0 hw1
    have heq : ∀ i, 0 < w i → (X i : ℝ) = finMean w (fun j ↦ (X j : ℝ)) := fun i hi ↦
      sub_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp
        ((mul_eq_zero.mp (ht i (mem_univ i))).resolve_left hi.ne'))
    exact ⟨X i₀, fun i hi ↦ Nat.cast_inj (R := ℝ).mp ((heq i hi).trans (heq i₀ hi₀).symm)⟩
  · have hm : finMean w (fun i ↦ (X i : ℝ)) = (c : ℝ) := by
      rw [finMean_def, show (∑ i, w i * (X i : ℝ)) = ∑ i, w i * (c : ℝ) from
          sum_congr rfl fun i _ ↦ by
            by_cases hi : 0 < w i
            · rw [hc i hi]
            · rw [le_antisymm (not_lt.mp hi) (hw0 i), zero_mul, zero_mul],
        ← sum_mul, hw1, one_mul]
    exact hm ▸ sum_eq_zero fun i _ ↦ by
      by_cases hi : 0 < w i
      · rw [hc i hi, sub_self, sq, mul_zero, mul_zero]
      · rw [le_antisymm (not_lt.mp hi) (hw0 i), zero_mul]

private theorem finVar_straddle {ι : Type*} [Fintype ι] {w : ι → ℝ} (hw0 : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) (X : ι → ℕ) (hpos : 0 < finVariance w (fun i ↦ (X i : ℝ))) :
    let μ := ∑ i, (X i : ℝ) * w i
    Int.floor μ = (Nat.floor μ : ℤ) ∧
    (∃ i_lo, 0 < w i_lo ∧ X i_lo ≤ Nat.floor μ ∧ (X i_lo : ℤ) ≤ Int.floor μ) ∧
    (∃ i_hi, 0 < w i_hi ∧ Nat.floor μ < X i_hi ∧ Int.floor μ < (X i_hi : ℤ)) := by
  let μ := ∑ i, (X i : ℝ) * w i
  have hμ0 : 0 ≤ μ := sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (hw0 i)
  have hnegw : ∀ {f : ι → ℝ}, (∑ i, w i * f i = 0) → (∃ i, 0 < w i ∧ f i ≠ 0) →
      ∃ i, 0 < w i ∧ f i < 0 := fun {f} hs ⟨i, hi, hfi⟩ ↦ by
    by_contra hno; push Not at hno
    have hall := (sum_eq_zero_iff_of_nonneg fun k _ ↦ by
      by_cases hk : 0 < w k <;> [exact mul_nonneg (hw0 k) (hno k hk);
        rw [le_antisymm (not_lt.mp hk) (hw0 k), zero_mul]]).mp hs
    exact hfi ((mul_eq_zero.mp (hall i (mem_univ i))).resolve_left hi.ne')
  have hc : ∑ i, w i * ((X i : ℝ) - μ) = 0 := by
    simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, hw1, one_mul]
    exact sub_eq_zero.mpr (sum_congr rfl fun _ _ ↦ mul_comm _ _)
  have hne : ∃ i, 0 < w i ∧ (X i : ℝ) - μ ≠ 0 := by
    by_contra hall; push Not at hall; obtain ⟨i₀, hi₀⟩ := exists_pos_one hw0 hw1
    exact hpos.ne' ((finVar_zero_const hw0 hw1 X).mpr ⟨X i₀, fun i hi ↦ Nat.cast_inj (R := ℝ).mp
      ((sub_eq_zero.mp (hall i hi)).trans (sub_eq_zero.mp (hall i₀ hi₀)).symm)⟩)
  obtain ⟨i_lo, hlo1, hlo2⟩ := hnegw hc hne
  have hneg : ∑ i, w i * (μ - (X i : ℝ)) = 0 := by
    rw [show (∑ i, w i * (μ - (X i : ℝ))) = -(∑ i, w i * ((X i : ℝ) - μ)) by
      rw [← sum_neg_distrib]; exact sum_congr rfl fun _ _ ↦ by ring, hc, neg_zero]
  obtain ⟨i_hi, hhi1, hhi2⟩ := hnegw hneg ⟨i_lo, hlo1, by linarith⟩
  have hlo : X i_lo ≤ ⌊μ⌋₊ := Nat.le_floor (by linarith)
  have hhi : ⌊μ⌋₊ < X i_hi := Nat.cast_lt.mp ((Nat.floor_le hμ0).trans_lt (by linarith))
  have hfleq : Int.floor μ = (⌊μ⌋₊ : ℤ) := Int.floor_eq_iff.mpr
    ⟨by exact_mod_cast Nat.floor_le hμ0, by exact_mod_cast Nat.lt_floor_add_one μ⟩
  exact ⟨hfleq, ⟨i_lo, hlo1, hlo, hfleq ▸ Nat.cast_le.mpr hlo⟩,
    ⟨i_hi, hhi1, hhi, hfleq ▸ Nat.cast_lt.mpr hhi⟩⟩

/-- Positive fire-demand variance yields positive-support plans `q_-` and `q_+` straddling
`⌊∑_q B_{qt} y_{gq}⌋₊ < J` (and equivalently `Int.floor`). -/
theorem exists_support_le_and_gt_floor_of_fireDemandVar_pos
    {fires : G → FireSpec T J} {y : ∀ g : G, FirePlan (fires g) → ℝ} {g : G} {t : ℕ}
    (hy0 : ∀ q, 0 ≤ y g q) (hy1 : ∑ q, y g q = 1) (hpos : 0 < fireDemandVar y g t) :
    let μ := ∑ q : FirePlan (fires g), (fireDemand q t : ℝ) * y g q
    Nat.floor μ < J ∧ Int.floor μ = (Nat.floor μ : ℤ) ∧
    (∃ q_lo : FirePlan (fires g), 0 < y g q_lo ∧ fireDemand q_lo t ≤ Nat.floor μ ∧
      (fireDemand q_lo t : ℤ) ≤ Int.floor μ) ∧
    (∃ q_hi : FirePlan (fires g), 0 < y g q_hi ∧ Nat.floor μ < fireDemand q_hi t ∧
      Int.floor μ < (fireDemand q_hi t : ℤ)) := by
  rw [fireDemandVar_eq_finVariance hy1] at hpos
  obtain ⟨hf, ql, ⟨qh, hyh, hh, hhZ⟩⟩ := finVar_straddle hy0 hy1 (fun q ↦ fireDemand q t) hpos
  exact ⟨hh.trans_le (fireDemand_le qh t), hf, ql, ⟨qh, hyh, hh, hhZ⟩⟩

/-- Positive crew-supply variance implies `⌊∑_p A_{pgt} z_{jp}⌋₊ = 0` (`Int.floor = 0`) and yields
positive-support routes `p_-` with `A = 0` and `p_+` with `A = 1`. -/
theorem exists_support_le_and_gt_floor_of_crewSupplyVar_pos
    {crews : Fin J → CrewSpec T G} {z : ∀ j : Fin J, CrewRoute (crews j) → ℝ}
    {j : Fin J} {g : G} {t : ℕ} (hz0 : ∀ p, 0 ≤ z j p) (hz1 : ∑ p, z j p = 1)
    (hpos : 0 < crewSupplyVar z j g t) :
    let μ := ∑ p : CrewRoute (crews j), (crewAssign p g t : ℝ) * z j p
    Nat.floor μ = 0 ∧ Int.floor μ = 0 ∧
    (∃ p_lo : CrewRoute (crews j), 0 < z j p_lo ∧ crewAssign p_lo g t = 0 ∧
      crewAssign p_lo g t ≤ Nat.floor μ) ∧
    (∃ p_hi : CrewRoute (crews j), 0 < z j p_hi ∧ crewAssign p_hi g t = 1 ∧
      Nat.floor μ < crewAssign p_hi g t) := by
  rw [crewSupplyVar_eq_finVariance hz1] at hpos
  obtain ⟨hf, ⟨pl, hzl, hl, -⟩, ⟨ph, hzh, hh, -⟩⟩ :=
    finVar_straddle hz0 hz1 (fun p ↦ crewAssign p g t) hpos
  have h1 : crewAssign ph g t ≤ 1 := by rcases crewAssign_mem_zero_one ph g t with h | h <;> omega
  have hd0 : ⌊∑ p, (crewAssign p g t : ℝ) * z j p⌋₊ = 0 := by omega
  exact ⟨hd0, by rw [hf, hd0]; rfl, ⟨pl, hzl, by omega, hl⟩, ⟨ph, hzh, by omega, hh⟩⟩

private theorem indSum_Ioo {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P]
    {w : α → ℝ} (hw0 : ∀ a, 0 ≤ w a) (hw1 : ∑ a, w a = 1) {a_lo a_hi : α} (hlo : 0 < w a_lo)
    (hnP : ¬P a_lo) (hhi : 0 < w a_hi) (hP : P a_hi) :
    0 < ∑ a : α, (if P a then (1 : ℝ) else 0) * w a ∧
      ∑ a : α, (if P a then (1 : ℝ) else 0) * w a < 1 := by
  have hle := single_le_sum (f := fun a ↦ (if P a then (1 : ℝ) else 0) * w a)
    (fun a _ ↦ mul_nonneg (by split_ifs <;> norm_num) (hw0 a)) (mem_univ a_hi)
  simp only [hP, ↓reduceIte, one_mul] at hle; refine ⟨hhi.trans_le hle, ?_⟩; by_contra hge
  have h1 : ∑ a, (if P a then (1 : ℝ) else 0) * w a ≤ 1 :=
    (sum_le_sum fun a _ ↦ by split_ifs <;> linarith [hw0 a]).trans_eq hw1
  exact hnP ((sum_ite_one_mul_eq_one_iff P hw0 hw1).mp (le_antisymm h1 (not_lt.mp hge)) a_lo hlo)

/-- Positive fire-demand variance eliminates `y` from both child nodes at `d = ⌊E[B]⌋₊ < J`. -/
theorem not_fireDemandDisjunction_of_fireDemandVar_pos
    {fires : G → FireSpec T J} {y : ∀ g : G, FirePlan (fires g) → ℝ} {g : G} {t : ℕ}
    (hy0 : ∀ q, 0 ≤ y g q) (hy1 : ∑ q, y g q = 1) (hpos : 0 < fireDemandVar y g t) :
    let d := Nat.floor (∑ q : FirePlan (fires g), (fireDemand q t : ℝ) * y g q)
    d < J ∧ 0 < fireBranchSum y g t d ∧ fireBranchSum y g t d < 1 ∧
    ¬FireDemandDisjunction fires y g t d := by
  obtain ⟨hdJ, _, ⟨ql, hyl, hl, -⟩, ⟨qh, hyh, hh, -⟩⟩ :=
    exists_support_le_and_gt_floor_of_fireDemandVar_pos hy0 hy1 hpos
  have hIoo := indSum_Ioo (fun q ↦ _ < fireDemand q t) hy0 hy1 hyl (not_lt_of_ge hl) hyh hh
  rw [← fireBranchSum_def] at hIoo
  exact ⟨hdJ, hIoo.1, hIoo.2, by rw [fireDemandDisjunction_iff]; rintro (h0 | h1) <;> linarith⟩

/-- Positive crew-supply variance eliminates `z` from both child nodes at `(j, g, t)`. -/
theorem not_crewSupplyDisjunction_of_crewSupplyVar_pos
    {crews : Fin J → CrewSpec T G} {z : ∀ j : Fin J, CrewRoute (crews j) → ℝ}
    {j : Fin J} {g : G} {t : ℕ} (hz0 : ∀ p, 0 ≤ z j p) (hz1 : ∑ p, z j p = 1)
    (hpos : 0 < crewSupplyVar z j g t) :
    0 < crewBranchSum z j g t ∧ crewBranchSum z j g t < 1 ∧
    ¬CrewSupplyDisjunction crews z j g t := by
  obtain ⟨_, _, ⟨pl, hzl, hl, -⟩, ⟨ph, hzh, hh, -⟩⟩ :=
    exists_support_le_and_gt_floor_of_crewSupplyVar_pos hz0 hz1 hpos
  have hIoo := indSum_Ioo (fun p ↦ crewAssign p g t = 1) hz0 hz1 hzl (by omega) hzh hh
  rw [← crewBranchSum_def] at hIoo
  exact ⟨hIoo.1, hIoo.2, by rw [crewSupplyDisjunction_iff]; rintro (h0 | h1) <;> linarith⟩

/-- On the simplex, `fireDemandVar y g t = 0` iff `fireDemand q t` is constant on `supp(y g)`. -/
theorem fireDemandVar_eq_zero_iff {fires : G → FireSpec T J}
    {y : ∀ g : G, FirePlan (fires g) → ℝ} {g : G} {t : ℕ}
    (hy0 : ∀ q, 0 ≤ y g q) (hy1 : ∑ q, y g q = 1) : fireDemandVar y g t = 0 ↔
      ∃ β : ℕ, ∀ q : FirePlan (fires g), 0 < y g q → fireDemand q t = β :=
  fireDemandVar_eq_finVariance hy1 t ▸ finVar_zero_const hy0 hy1 _

/-- On the simplex, `crewSupplyVar z j g t = 0` iff `crewAssign p g t` is binary-constant on
`supp(z j)`. -/
theorem crewSupplyVar_eq_zero_iff {crews : Fin J → CrewSpec T G}
    {z : ∀ j : Fin J, CrewRoute (crews j) → ℝ} {j : Fin J} {g : G} {t : ℕ}
    (hz0 : ∀ p, 0 ≤ z j p) (hz1 : ∑ p, z j p = 1) :
    crewSupplyVar z j g t = 0 ↔ ∃ α : ℕ, (α = 0 ∨ α = 1) ∧
      ∀ p : CrewRoute (crews j), 0 < z j p → crewAssign p g t = α := by
  rw [crewSupplyVar_eq_finVariance hz1, finVar_zero_const hz0 hz1]
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun ⟨α, _, hα⟩ ↦ ⟨α, hα⟩⟩
  obtain ⟨p₀, hp₀⟩ := exists_pos_one hz0 hz1
  exact ⟨c, hc p₀ hp₀ ▸ crewAssign_mem_zero_one p₀ g t, hc⟩

private theorem min_cost_pos {α : Type*} [Fintype α] (cost w : α → ℝ) (hw0 : ∀ a, 0 ≤ w a)
    (hw1 : ∑ a, w a = 1) : ∃ a₀ : α, 0 < w a₀ ∧ cost a₀ ≤ ∑ a, cost a * w a := by
  classical
  obtain ⟨i₀, hi₀⟩ := exists_pos_one hw0 hw1
  obtain ⟨a₀, ha₀, hmin⟩ := exists_min_image (univ.filter (fun a ↦ 0 < w a)) cost
    ⟨i₀, mem_filter.mpr ⟨mem_univ i₀, hi₀⟩⟩
  refine ⟨a₀, (mem_filter.mp ha₀).2, (by rw [← mul_sum, hw1, mul_one] :
    cost a₀ = ∑ a, cost a₀ * w a).trans_le (sum_le_sum fun a _ ↦ ?_)⟩
  by_cases ha : 0 < w a
  · exact mul_le_mul_of_nonneg_right (hmin a (mem_filter.mpr ⟨mem_univ a, ha⟩)) (hw0 a)
  · rw [le_antisymm (not_lt.mp ha) (hw0 a), mul_zero, mul_zero]

private theorem sum_ind_const {α : Type*} [Fintype α] [DecidableEq α] (f w : α → ℝ) (a₀ : α)
    (c : ℝ) (hw0 : ∀ a, 0 ≤ w a) (hw1 : ∑ a, w a = 1) (hfc : ∀ a, 0 < w a → f a = c)
    (ha₀ : 0 < w a₀) : (∑ a, f a * (if a = a₀ then (1 : ℝ) else 0)) = ∑ a, f a * w a := by
  have h2 : (∑ a, f a * w a) = c * ∑ a, w a := by
    rw [mul_sum]; exact sum_congr rfl fun a _ ↦ by
      by_cases ha : 0 < w a
      · rw [hfc a ha]
      · rw [le_antisymm (not_lt.mp ha) (hw0 a), mul_zero, mul_zero]
  simp [hfc a₀ ha₀, h2, hw1]

/-- Any LP-feasible solution `(z, y)` with zero variance on `{1, ..., T}` converts into an
integer-feasible solution `(z_int, y_int)` supported inside `supp(z), supp(y)` with cost
`≤ setPartitionObj crews fires z y`. -/
theorem exists_ip_le_of_zero_variance [Fintype G]
    {crews : Fin J → CrewSpec T G} {fires : G → FireSpec T J}
    {z : ∀ j : Fin J, CrewRoute (crews j) → ℝ} {y : ∀ g : G, FirePlan (fires g) → ℝ}
    (hLP : IsSetPartitionLPFeasible crews fires z y)
    (hFireVar : ∀ g : G, ∀ t ∈ Icc 1 T, fireDemandVar y g t = 0)
    (hCrewVar : ∀ j : Fin J, ∀ g : G, ∀ t ∈ Icc 1 T, crewSupplyVar z j g t = 0) :
    ∃ (z_int : ∀ j : Fin J, CrewRoute (crews j) → ℝ) (y_int : ∀ g : G, FirePlan (fires g) → ℝ),
      IsSetPartitionIPFeasible crews fires z_int y_int ∧
      (∀ j p, 0 < z_int j p → 0 < z j p) ∧ (∀ g q, 0 < y_int g q → 0 < y g q) ∧
      setPartitionObj crews fires z_int y_int ≤ setPartitionObj crews fires z y := by
  classical
  rw [isSetPartitionLPFeasible_def] at hLP; rcases hLP with ⟨hy1, hz1, hlink, hz0, hy0⟩
  choose pS hpS hpSc using fun j ↦ min_cost_pos crewRouteCost (z j) (hz0 j) (hz1 j)
  choose qS hqS hqSc using fun g ↦ min_cost_pos firePlanCost (y g) (hy0 g) (hy1 g)
  let zi : ∀ j, CrewRoute (crews j) → ℝ := fun j p ↦ if p = pS j then 1 else 0
  let yi : ∀ g, FirePlan (fires g) → ℝ := fun g q ↦ if q = qS g then 1 else 0
  refine ⟨zi, yi, ?_, fun j p hp ↦ ?_, fun g q hq ↦ ?_, ?_⟩
  · rw [isSetPartitionIPFeasible_def, isSetPartitionLPFeasible_def]
    refine ⟨⟨fun g ↦ by simp [yi], fun j ↦ by simp [zi], fun g t ht1 htT ↦ ?_,
      fun j p ↦ by simp only [zi]; split_ifs <;> norm_num,
      fun g q ↦ by simp only [yi]; split_ifs <;> norm_num⟩,
      fun j p ↦ by simp only [zi]; split_ifs <;> simp,
      fun g q ↦ by simp only [yi]; split_ifs <;> simp⟩
    have ht : t ∈ Icc 1 T := mem_Icc.mpr ⟨ht1, htT⟩
    obtain ⟨β, hβ⟩ := (fireDemandVar_eq_zero_iff (hy0 g) (hy1 g)).mp (hFireVar g t ht)
    have hdem := sum_ind_const (fun q ↦ (fireDemand q t : ℝ)) (y g) (qS g) (β : ℝ) (hy0 g) (hy1 g)
      (fun q hq ↦ by exact_mod_cast hβ q hq) (hqS g)
    have hsup : (∑ j : Fin J, ∑ p, (crewAssign p g t : ℝ) * zi j p) =
        ∑ j : Fin J, ∑ p, (crewAssign p g t : ℝ) * z j p := sum_congr rfl fun j _ ↦ by
      obtain ⟨α, -, hα⟩ := (crewSupplyVar_eq_zero_iff (hz0 j) (hz1 j)).mp (hCrewVar j g t ht)
      exact sum_ind_const (fun p ↦ (crewAssign p g t : ℝ)) (z j) (pS j) (α : ℝ) (hz0 j) (hz1 j)
        (fun p hp ↦ by exact_mod_cast hα p hp) (hpS j)
    exact (hdem.trans_le (hlink g t ht1 htT)).trans_eq hsup.symm
  · simp only [zi] at hp; split_ifs at hp with h <;> [exact h ▸ hpS j; linarith]
  · simp only [yi] at hq; split_ifs at hq with h <;> [exact h ▸ hqS g; linarith]
  · rw [setPartitionObj_def, setPartitionObj_def]
    exact add_le_add (sum_le_sum fun j _ ↦ by simpa [zi] using hpSc j)
      (sum_le_sum fun g _ ↦ by simpa [yi] using hqSc g)
end MaxVariance

/-! ### 3. Dual-Aware Maximum-Variance Branching (`Section 5.3`) -/

section DualVariance
variable {T J : ℕ} {G : Type*}

/-- Dual-weighted fire-demand variance
`v_ρ(g, t) = (∑_q (B_{qt} ρ_{gt})^2 y_{gq}) - (∑_q B_{qt} ρ_{gt} y_{gq})^2`. -/
noncomputable def dualFireDemandVar {fires : G → FireSpec T J}
    (ρ : G → ℕ → ℝ) (y : ∀ g : G, FirePlan (fires g) → ℝ) (g : G) (t : ℕ) : ℝ :=
  (∑ q, ((fireDemand q t : ℝ) * ρ g t) ^ 2 * y g q) -
    (∑ q, (fireDemand q t : ℝ) * ρ g t * y g q) ^ 2

/-- Definitional formula for `dualFireDemandVar`. -/
theorem dualFireDemandVar_def {fires : G → FireSpec T J}
    (ρ : G → ℕ → ℝ) (y : ∀ g : G, FirePlan (fires g) → ℝ) (g : G) (t : ℕ) :
    dualFireDemandVar ρ y g t =
      (∑ q : FirePlan (fires g), ((fireDemand q t : ℝ) * ρ g t) ^ 2 * y g q) -
        (∑ q : FirePlan (fires g), (fireDemand q t : ℝ) * ρ g t * y g q) ^ 2 := by rfl

/-- Dual-weighted crew-supply variance
`w_ρ(j, g, t) = (∑_p (A_{pgt} ρ_{gt})^2 z_{jp}) - (∑_p A_{pgt} ρ_{gt} z_{jp})^2`. -/
noncomputable def dualCrewSupplyVar {crews : Fin J → CrewSpec T G}
    (ρ : G → ℕ → ℝ) (z : ∀ j : Fin J, CrewRoute (crews j) → ℝ) (j : Fin J) (g : G) (t : ℕ) : ℝ :=
  (∑ p, ((crewAssign p g t : ℝ) * ρ g t) ^ 2 * z j p) -
    (∑ p, (crewAssign p g t : ℝ) * ρ g t * z j p) ^ 2

/-- Definitional formula for `dualCrewSupplyVar`. -/
theorem dualCrewSupplyVar_def {crews : Fin J → CrewSpec T G}
    (ρ : G → ℕ → ℝ) (z : ∀ j : Fin J, CrewRoute (crews j) → ℝ) (j : Fin J) (g : G) (t : ℕ) :
    dualCrewSupplyVar ρ z j g t =
      (∑ p : CrewRoute (crews j), ((crewAssign p g t : ℝ) * ρ g t) ^ 2 * z j p) -
        (∑ p : CrewRoute (crews j), (crewAssign p g t : ℝ) * ρ g t * z j p) ^ 2 := by rfl

private theorem sq_mul_raw {α : Type*} [Fintype α] (r : ℝ) (f w : α → ℝ) :
    (∑ a, (f a * r) ^ 2 * w a) - (∑ a, f a * r * w a) ^ 2 =
      r ^ 2 * ((∑ a, f a ^ 2 * w a) - (∑ a, f a * w a) ^ 2) := by
  have h1 : (∑ a, (f a * r) ^ 2 * w a) = r ^ 2 * ∑ a, f a ^ 2 * w a := by
    rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
  have h2 : (∑ a, f a * r * w a) = r * ∑ a, f a * w a := by
    rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
  rw [h1, h2]; ring

/-- Quadratic dual-price scaling `dualFireDemandVar ρ y g t = (ρ g t)^2 * fireDemandVar y g t`. -/
theorem dualFireDemandVar_eq_sq_mul {fires : G → FireSpec T J}
    (ρ : G → ℕ → ℝ) (y : ∀ g : G, FirePlan (fires g) → ℝ) (g : G) (t : ℕ) :
    dualFireDemandVar ρ y g t = (ρ g t) ^ 2 * fireDemandVar y g t := by
  rw [dualFireDemandVar_def, fireDemandVar_def]; exact sq_mul_raw _ _ _

/-- Quadratic scaling `dualCrewSupplyVar ρ z j g t = (ρ g t)^2 * crewSupplyVar z j g t`. -/
theorem dualCrewSupplyVar_eq_sq_mul {crews : Fin J → CrewSpec T G}
    (ρ : G → ℕ → ℝ) (z : ∀ j : Fin J, CrewRoute (crews j) → ℝ) (j : Fin J) (g : G) (t : ℕ) :
    dualCrewSupplyVar ρ z j g t = (ρ g t) ^ 2 * crewSupplyVar z j g t := by
  rw [dualCrewSupplyVar_def, crewSupplyVar_def]; exact sq_mul_raw _ _ _

/-- Child-infeasibility and zero-variance constancy for `dualFireDemandVar` when `ρ g t > 0`. -/
theorem dualAware_min_var_fire {fires : G → FireSpec T J} {ρ : G → ℕ → ℝ}
    {y : ∀ g : G, FirePlan (fires g) → ℝ} {g : G} {t : ℕ} (hρ : 0 < ρ g t)
    (hy0 : ∀ q, 0 ≤ y g q) (hy1 : ∑ q, y g q = 1) :
    (0 < dualFireDemandVar ρ y g t →
      let d := Nat.floor (∑ q : FirePlan (fires g), (fireDemand q t : ℝ) * y g q)
      d < J ∧ ¬FireDemandDisjunction fires y g t d) ∧
    (dualFireDemandVar ρ y g t = 0 ↔
      ∃ β : ℕ, ∀ q : FirePlan (fires g), 0 < y g q → fireDemand q t = β) := by
  rw [dualFireDemandVar_eq_sq_mul]; have hsq := sq_pos_of_pos hρ
  refine ⟨fun hp ↦ ?_,
    by rw [mul_eq_zero, or_iff_right hsq.ne']; exact fireDemandVar_eq_zero_iff hy0 hy1⟩
  have h := not_fireDemandDisjunction_of_fireDemandVar_pos hy0 hy1 (pos_of_mul_pos_right hp hsq.le)
  exact ⟨h.1, h.2.2.2⟩

/-- Child-infeasibility and zero-variance constancy for `dualCrewSupplyVar` when `ρ g t > 0`. -/
theorem dualAware_min_var_crew {crews : Fin J → CrewSpec T G} {ρ : G → ℕ → ℝ}
    {z : ∀ j : Fin J, CrewRoute (crews j) → ℝ} {j : Fin J} {g : G} {t : ℕ}
    (hρ : 0 < ρ g t) (hz0 : ∀ p, 0 ≤ z j p) (hz1 : ∑ p, z j p = 1) :
    (0 < dualCrewSupplyVar ρ z j g t → ¬CrewSupplyDisjunction crews z j g t) ∧
    (dualCrewSupplyVar ρ z j g t = 0 ↔ ∃ α : ℕ, (α = 0 ∨ α = 1) ∧
      ∀ p : CrewRoute (crews j), 0 < z j p → crewAssign p g t = α) := by
  rw [dualCrewSupplyVar_eq_sq_mul]; have hsq := sq_pos_of_pos hρ
  exact ⟨fun h ↦ (not_crewSupplyDisjunction_of_crewSupplyVar_pos hz0 hz1
      (pos_of_mul_pos_right h hsq.le)).2.2,
    by rw [mul_eq_zero, or_iff_right hsq.ne']; exact crewSupplyVar_eq_zero_iff hz0 hz1⟩

/-- For `0 ≤ ρ g t` and `0 < ε`, the perturbed weights `ρ' g t = ρ g t + ε` retain positive
variance child elimination and zero-variance support constancy. -/
theorem perturbedDual_min_var {crews : Fin J → CrewSpec T G} {fires : G → FireSpec T J}
    {ρ : G → ℕ → ℝ} {ε : ℝ} (hε : 0 < ε)
    {z : ∀ j : Fin J, CrewRoute (crews j) → ℝ} {y : ∀ g : G, FirePlan (fires g) → ℝ}
    {j : Fin J} {g : G} {t : ℕ} (hρ : 0 ≤ ρ g t)
    (hy0 : ∀ q, 0 ≤ y g q) (hy1 : ∑ q, y g q = 1) (hz0 : ∀ p, 0 ≤ z j p) (hz1 : ∑ p, z j p = 1) :
    let ρ' : G → ℕ → ℝ := fun g' t' ↦ ρ g' t' + ε
    ((0 < dualFireDemandVar ρ' y g t → ¬FireDemandDisjunction fires y g t
          (Nat.floor (∑ q : FirePlan (fires g), (fireDemand q t : ℝ) * y g q))) ∧
      (dualFireDemandVar ρ' y g t = 0 ↔
        ∃ β : ℕ, ∀ q : FirePlan (fires g), 0 < y g q → fireDemand q t = β)) ∧
    ((0 < dualCrewSupplyVar ρ' z j g t → ¬CrewSupplyDisjunction crews z j g t) ∧
      (dualCrewSupplyVar ρ' z j g t = 0 ↔ ∃ α : ℕ, (α = 0 ∨ α = 1) ∧
        ∀ p : CrewRoute (crews j), 0 < z j p → crewAssign p g t = α)) := by
  have hp : 0 < ρ g t + ε := by linarith
  have hf := dualAware_min_var_fire (fires := fires)
    (ρ := fun g' t' ↦ ρ g' t' + ε) (y := y) hp hy0 hy1
  exact ⟨⟨fun h ↦ (hf.1 h).2, hf.2⟩,
    dualAware_min_var_crew (crews := crews)
      (ρ := fun g' t' ↦ ρ g' t' + ε) (z := z) (j := j) hp hz0 hz1⟩
end DualVariance

end Papers.arxiv_2605_04510
