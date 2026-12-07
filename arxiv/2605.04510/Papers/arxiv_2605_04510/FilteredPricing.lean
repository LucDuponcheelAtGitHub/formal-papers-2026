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

public import Papers.arxiv_2605_04510.Branching
public import Papers.arxiv_2605_04510.CuttingPlanes

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Branching Rules, Capped Node Admissibility, and Filtered Pricing Digraphs

Formalizes elementary fire-demand and crew-supply branching rules (`BranchRule`,
`BranchConstraint`, `SatisfiesBranchConstraint`, `TriggersBranchRule`, `unbranchedRules`), node
and capped-node LP feasibility (`IsNodeLPFeasible`, `IsCappedNodeCutLPFeasible`,
`isCappedNodeCutLPFeasible_iff_admissible`), and branch- and capacity-filtered time-expanded
pricing digraphs (`filteredCrewDigraph`, `filteredFireDigraph`) with exact walk-to-admissible-column
correspondence for `arXiv:2605.04510v2` under standard Lean axioms.

## Main definitions

- `Papers.arxiv_2605_04510.BranchRule`, `Papers.arxiv_2605_04510.BranchConstraint`,
  `Papers.arxiv_2605_04510.SatisfiesBranchConstraint`,
  `Papers.arxiv_2605_04510.TriggersBranchRule`, `Papers.arxiv_2605_04510.unbranchedRules`,
  `Papers.arxiv_2605_04510.IsNodeLPFeasible`
- `Papers.arxiv_2605_04510.crewBranchAdmissible`,
  `Papers.arxiv_2605_04510.fireBranchCapAdmissible`,
  `Papers.arxiv_2605_04510.IsCappedNodeCutLPFeasible`
- `Papers.arxiv_2605_04510.filteredCrewDigraph`,
  `Papers.arxiv_2605_04510.filteredFireDigraph`,
  `Papers.arxiv_2605_04510.crewWalkOfFiltered`,
  `Papers.arxiv_2605_04510.fireWalkOfFiltered`

## Main results

- `Papers.arxiv_2605_04510.card_branchRule`,
  `Papers.arxiv_2605_04510.satisfiesBranchConstraint_false_or_true_of_IP`,
  `Papers.arxiv_2605_04510.active_branch_floor_and_var_bounds`,
  `Papers.arxiv_2605_04510.not_triggersBranchRule_of_satisfiesBranchConstraint`,
  `Papers.arxiv_2605_04510.triggersBranchRule_inl_iff`,
  `Papers.arxiv_2605_04510.triggersBranchRule_inr_iff`,
  `Papers.arxiv_2605_04510.satisfiesBranchConstraint_inl_iff`,
  `Papers.arxiv_2605_04510.satisfiesBranchConstraint_inr_iff`,
  `Papers.arxiv_2605_04510.unbranchedRules_nil_card`,
  `Papers.arxiv_2605_04510.unbranchedRules_card_lt_of_triggers`
- `Papers.arxiv_2605_04510.isCappedNodeCutLPFeasible_iff_admissible`
- `Papers.arxiv_2605_04510.crewRoute_admissible_of_filteredWalk`,
  `Papers.arxiv_2605_04510.exists_filteredWalk_of_crewBranchAdmissible`,
  `Papers.arxiv_2605_04510.firePlan_admissible_of_filteredWalk`,
  `Papers.arxiv_2605_04510.exists_filteredWalk_of_fireBranchCapAdmissible`

## Source correspondence

Corresponds to Section 5.3, Section 5.5 (`Algorithm 2`), and Appendix B.1 (filtered pricing
subproblem networks)
of `main.tex` (`arXiv:2605.04510v2`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2605_04510

open Finset TauCeti

/-! ### 1. Branching Rules and Capped Node Admissibility -/

/-- Finite type of elementary fire-demand and crew-supply branching rules over `(G, T, J)`. -/
abbrev BranchRule (G : Type*) (T J : ℕ) : Type _ := (G × Fin T × Fin J) ⊕ (Fin J × G × Fin T)

/-- Exact cardinality `2 * J * Fintype.card G * T` of `BranchRule G T J`. -/
theorem card_branchRule {G : Type*} [Fintype G] (T J : ℕ) :
    Fintype.card (BranchRule G T J) = 2 * J * Fintype.card G * T := by
  simp only [BranchRule, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; ring

/-- Directed child branching constraint `(rule, side)` (`false` for `= 0`, `true` for `= 1`). -/
abbrev BranchConstraint (G : Type*) (T J : ℕ) : Type _ := BranchRule G T J × Bool

/-- Satisfaction of a single branching constraint `c` by `(z, y)`. -/
def SatisfiesBranchConstraint {T J : ℕ} {G : Type*}
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J) (c : BranchConstraint G T J)
    (z : ∀ j : Fin J, CrewRoute (crews j) → ℝ) (y : ∀ g : G, FirePlan (fires g) → ℝ) : Prop :=
  match c.1 with
  | .inl (g, t, d) => fireBranchSum y g (t.val + 1) d.val = if c.2 then 1 else 0
  | .inr (j, g, t) => crewBranchSum z j g (t.val + 1) = if c.2 then 1 else 0

/-- Every integer-feasible solution satisfies either child of any `BranchRule`. -/
theorem satisfiesBranchConstraint_false_or_true_of_IP {T J : ℕ} {G : Type*}
    {crews : Fin J → CrewSpec T G} {fires : G → FireSpec T J}
    {z : ∀ j : Fin J, CrewRoute (crews j) → ℝ} {y : ∀ g : G, FirePlan (fires g) → ℝ}
    (h : IsSetPartitionIPFeasible crews fires z y) (r : BranchRule G T J) :
    SatisfiesBranchConstraint crews fires (r, false) z y ∨
      SatisfiesBranchConstraint crews fires (r, true) z y := by
  rcases r with ⟨g, t, d⟩ | ⟨j, g, t⟩
  · simpa [SatisfiesBranchConstraint] using fireDemandDisjunction_of_IP h g (t.val + 1) d.val
  · simpa [SatisfiesBranchConstraint] using crewSupplyDisjunction_of_IP h j g (t.val + 1)

/-- Condition under which an LP solution `(z, y)` triggers `r : BranchRule G T J`. -/
def TriggersBranchRule {T J : ℕ} {G : Type*}
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J)
    (z : ∀ j : Fin J, CrewRoute (crews j) → ℝ) (y : ∀ g : G, FirePlan (fires g) → ℝ)
    (r : BranchRule G T J) : Prop :=
  match r with
  | .inl (g, t, d) => 0 < fireDemandVar y g (t.val + 1) ∧
      d.val = Nat.floor (∑ q : FirePlan (fires g), (fireDemand q (t.val + 1) : ℝ) * y g q)
  | .inr (j, g, t) => 0 < crewSupplyVar z j g (t.val + 1)

/-- Floor and variance bounds under active branching constraints. -/
theorem active_branch_floor_and_var_bounds {T J : ℕ} {G : Type*}
    {crews : Fin J → CrewSpec T G} {fires : G → FireSpec T J}
    {z : ∀ j : Fin J, CrewRoute (crews j) → ℝ} {y : ∀ g : G, FirePlan (fires g) → ℝ}
    (hLP : IsSetPartitionLPFeasible crews fires z y) :
    (∀ j g (t : Fin T) side,
      SatisfiesBranchConstraint crews fires (.inr (j, g, t), side) z y →
      crewSupplyVar z j g (t.val + 1) = 0) ∧
    (∀ g (t : Fin T) (d : Fin J),
      SatisfiesBranchConstraint crews fires (.inl (g, t, d), false) z y →
      0 < fireDemandVar y g (t.val + 1) →
      Nat.floor (∑ q : FirePlan (fires g), (fireDemand q (t.val + 1) : ℝ) * y g q) < d.val) ∧
    (∀ g (t : Fin T) (d : Fin J),
      SatisfiesBranchConstraint crews fires (.inl (g, t, d), true) z y →
      d.val < Nat.floor (∑ q : FirePlan (fires g), (fireDemand q (t.val + 1) : ℝ) * y g q)) := by
  rw [isSetPartitionLPFeasible_def] at hLP; rcases hLP with ⟨hy1, hz1, _, hz0, hy0⟩
  refine ⟨fun j g t side hs ↦ ?_, fun g t d hs hp ↦ ?_, fun g t d hs ↦ ?_⟩
  · by_contra hne
    have h := not_crewSupplyDisjunction_of_crewSupplyVar_pos (hz0 j) (hz1 j)
      (lt_of_le_of_ne (crewSupplyVar_nonneg (hz0 j) (hz1 j) g (t.val + 1)) (Ne.symm hne))
    cases side <;> simp only [SatisfiesBranchConstraint, Bool.false_eq_true, ↓reduceIte] at hs <;>
      linarith [h.1, h.2.1]
  · simp only [SatisfiesBranchConstraint, Bool.false_eq_true, ↓reduceIte, fireBranchSum_def,
      sum_ite_one_mul_eq_zero_iff _ (hy0 g)] at hs
    obtain ⟨_, _, _, ⟨qh, hyh, hh, -⟩⟩ :=
      exists_support_le_and_gt_floor_of_fireDemandVar_pos (hy0 g) (hy1 g) hp
    exact hh.trans_le (not_lt.mp (hs qh hyh))
  · simp only [SatisfiesBranchConstraint, ↓reduceIte, fireBranchSum_def,
      sum_ite_one_mul_eq_one_iff _ (hy0 g) (hy1 g)] at hs
    refine Nat.lt_of_succ_le (Nat.le_floor ?_)
    have h1 : ((d.val + 1 : ℕ) : ℝ) = ∑ q, ((d.val + 1 : ℕ) : ℝ) * y g q := by
      rw [← mul_sum, hy1 g, mul_one]
    exact h1 ▸ sum_le_sum fun q _ ↦ by
      by_cases hq : 0 < y g q
      · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hs q hq)) (hy0 g q)
      · rw [le_antisymm (not_lt.mp hq) (hy0 g q), mul_zero, mul_zero]

/-- Root-to-leaf non-duplication of branching rules: no LP-feasible solution satisfying
`(r, side)` can trigger `r` again. -/
theorem not_triggersBranchRule_of_satisfiesBranchConstraint {T J : ℕ} {G : Type*}
    {crews : Fin J → CrewSpec T G} {fires : G → FireSpec T J}
    {z : ∀ j : Fin J, CrewRoute (crews j) → ℝ} {y : ∀ g : G, FirePlan (fires g) → ℝ}
    (hLP : IsSetPartitionLPFeasible crews fires z y) {r : BranchRule G T J} {side : Bool}
    (hsat : SatisfiesBranchConstraint crews fires (r, side) z y) :
    ¬TriggersBranchRule crews fires z y r := by
  have hb := active_branch_floor_and_var_bounds hLP; rcases r with ⟨g, t, d⟩ | ⟨j, g, t⟩
  · rintro ⟨hp, hd⟩; cases side <;> [exact absurd hd (ne_of_gt (hb.2.1 g t d hsat hp));
      exact absurd hd (ne_of_lt (hb.2.2 g t d hsat))]
  · intro hp; simp only [TriggersBranchRule] at hp; linarith [hb.1 j g t side hsat]

/-- Definitional fire-demand branching rule condition. -/
theorem triggersBranchRule_inl_iff {T J : ℕ} {G : Type*}
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J)
    (z : ∀ j : Fin J, CrewRoute (crews j) → ℝ) (y : ∀ g : G, FirePlan (fires g) → ℝ)
    (g : G) (t : Fin T) (d : Fin J) :
    TriggersBranchRule crews fires z y (.inl (g, t, d)) ↔
      0 < fireDemandVar y g (t.val + 1) ∧
        d.val = Nat.floor (∑ q : FirePlan (fires g), (fireDemand q (t.val + 1) : ℝ) * y g q) := by
  exact Iff.rfl

/-- Definitional crew-supply branching rule condition. -/
theorem triggersBranchRule_inr_iff {T J : ℕ} {G : Type*}
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J)
    (z : ∀ j : Fin J, CrewRoute (crews j) → ℝ) (y : ∀ g : G, FirePlan (fires g) → ℝ)
    (j : Fin J) (g : G) (t : Fin T) :
    TriggersBranchRule crews fires z y (.inr (j, g, t)) ↔
      0 < crewSupplyVar z j g (t.val + 1) := by
  exact Iff.rfl

/-- Definitional fire-demand branching constraint satisfaction. -/
theorem satisfiesBranchConstraint_inl_iff {T J : ℕ} {G : Type*}
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J)
    (g : G) (t : Fin T) (d : Fin J) (side : Bool)
    (z : ∀ j : Fin J, CrewRoute (crews j) → ℝ) (y : ∀ g : G, FirePlan (fires g) → ℝ) :
    SatisfiesBranchConstraint crews fires (.inl (g, t, d), side) z y ↔
      fireBranchSum y g (t.val + 1) d.val = if side then 1 else 0 := by
  exact Iff.rfl

/-- Definitional crew-supply branching constraint satisfaction. -/
theorem satisfiesBranchConstraint_inr_iff {T J : ℕ} {G : Type*}
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J)
    (j : Fin J) (g : G) (t : Fin T) (side : Bool)
    (z : ∀ j : Fin J, CrewRoute (crews j) → ℝ) (y : ∀ g : G, FirePlan (fires g) → ℝ) :
    SatisfiesBranchConstraint crews fires (.inr (j, g, t), side) z y ↔
      crewBranchSum z j g (t.val + 1) = if side then 1 else 0 := by
  exact Iff.rfl

/-- Set of elementary `BranchRule`s not yet branched on in ancestor constraint list `B`. -/
def unbranchedRules {G : Type*} [Fintype G] [DecidableEq G] {T J : ℕ}
    (B : List (BranchConstraint G T J)) : Finset (BranchRule G T J) :=
  univ.filter (fun r ↦ ∀ c ∈ B, c.1 ≠ r)

/-- At the root (`B = []`), all `2 * J * Fintype.card G * T` rules are unbranched. -/
theorem unbranchedRules_nil_card {G : Type*} [Fintype G] [DecidableEq G] (T J : ℕ) :
    (unbranchedRules ([] : List (BranchConstraint G T J))).card = 2 * J * Fintype.card G * T := by
  rw [show unbranchedRules ([] : List (BranchConstraint G T J)) = univ by
    ext; simp [unbranchedRules], card_univ, card_branchRule]

/-- Every branching step strictly decreases the number of remaining unbranched rules by `1`. -/
theorem unbranchedRules_card_lt_of_triggers {T J : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
    {crews : Fin J → CrewSpec T G} {fires : G → FireSpec T J} {B : List (BranchConstraint G T J)}
    {z : ∀ j : Fin J, CrewRoute (crews j) → ℝ} {y : ∀ g : G, FirePlan (fires g) → ℝ}
    (hLP : IsSetPartitionLPFeasible crews fires z y)
    (hB : ∀ c ∈ B, SatisfiesBranchConstraint crews fires c z y)
    {r : BranchRule G T J} (htrig : TriggersBranchRule crews fires z y r) (side : Bool) :
    (unbranchedRules ((r, side) :: B)).card + 1 = (unbranchedRules B).card := by
  have hm : r ∈ unbranchedRules B := mem_filter.mpr ⟨mem_univ r, fun c hc heq ↦
    not_triggersBranchRule_of_satisfiesBranchConstraint hLP
      (heq ▸ hB c hc : SatisfiesBranchConstraint crews fires (r, c.2) z y) htrig⟩
  rw [show unbranchedRules ((r, side) :: B) = (unbranchedRules B).erase r by
    ext; simp [unbranchedRules, ne_comm], card_erase_add_one hm]

/-- Node LP feasibility under active cut pool `U` and branching constraints `B`. -/
def IsNodeLPFeasible {T J : ℕ} {G ι : Type*} (crews : Fin J → CrewSpec T G)
    (fires : G → FireSpec T J) (U : Finset ι)
    (cutEval : ι → (∀ j : Fin J, CrewRoute (crews j) → ℝ) →
      (∀ g : G, FirePlan (fires g) → ℝ) → ℝ) (cutRhs : ι → ℝ)
    (B : List (BranchConstraint G T J))
    (z : ∀ j : Fin J, CrewRoute (crews j) → ℝ) (y : ∀ g : G, FirePlan (fires g) → ℝ) : Prop :=
  IsSetPartitionLPFeasible crews fires z y ∧
  (∀ u ∈ U, cutEval u z y ≤ cutRhs u) ∧ (∀ c ∈ B, SatisfiesBranchConstraint crews fires c z y)

/-- Admissibility of crew route `p` for crew `j` under node branching constraints `B`. -/
def crewBranchAdmissible {T J : ℕ} {G : Type*} (crews : Fin J → CrewSpec T G)
    (B : List (BranchConstraint G T J)) (j : Fin J) (p : CrewRoute (crews j)) : Prop :=
  ∀ c ∈ B, match c with
    | (.inr (j', g, t), k) => j = j' → crewAssign p g (t.val + 1) = (if k then 1 else 0)
    | _ => True

/-- Admissibility of fire plan `q` for fire `g` under branching constraints `B` and demand caps
`cap`. -/
def fireBranchCapAdmissible {T J : ℕ} {G : Type*} (fires : G → FireSpec T J)
    (B : List (BranchConstraint G T J)) (cap : G → ℕ → ℕ) (g : G)
    (q : FirePlan (fires g)) : Prop :=
  (∀ t ∈ Icc 1 T, fireDemand q t ≤ cap g t) ∧
  ∀ c ∈ B, match c with
    | (.inl (g', t, d), side) => g = g' →
        (if side then d.val < fireDemand q (t.val + 1) else fireDemand q (t.val + 1) ≤ d.val)
    | _ => True

/-- Feasibility of a capped node LP relaxation augmented with robust cuts `U`, branching
constraints `B`, and period-wise demand caps `cap`. -/
def IsCappedNodeCutLPFeasible {T J : ℕ} {G : Type*} [Fintype G]
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J)
    (B : List (BranchConstraint G T J)) (cap : G → ℕ → ℕ) (U : Finset (RobustCut G J))
    (z : ∀ j : Fin J, CrewRoute (crews j) → ℝ) (y : ∀ g : G, FirePlan (fires g) → ℝ) : Prop :=
  IsSetPartitionLPFeasible crews fires z y ∧ (∀ u ∈ U, u.eval crews fires z y ≤ u.rhs) ∧
  (∀ c ∈ B, SatisfiesBranchConstraint crews fires c z y) ∧
  (∀ g : G, ∀ t ∈ Icc 1 T, ∑ q : FirePlan (fires g),
    (if fireDemand q t ≤ cap g t then (1 : ℝ) else 0) * y g q = 1)

/-- Definitional characterization of `IsCappedNodeCutLPFeasible`. -/
theorem isCappedNodeCutLPFeasible_def {T J : ℕ} {G : Type*} [Fintype G]
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J)
    (B : List (BranchConstraint G T J)) (cap : G → ℕ → ℕ) (U : Finset (RobustCut G J))
    (z : ∀ j : Fin J, CrewRoute (crews j) → ℝ) (y : ∀ g : G, FirePlan (fires g) → ℝ) :
    IsCappedNodeCutLPFeasible crews fires B cap U z y ↔
      IsSetPartitionLPFeasible crews fires z y ∧ (∀ u ∈ U, u.eval crews fires z y ≤ u.rhs) ∧
      (∀ c ∈ B, SatisfiesBranchConstraint crews fires c z y) ∧
      (∀ g : G, ∀ t ∈ Icc 1 T, ∑ q : FirePlan (fires g),
        (if fireDemand q t ≤ cap g t then (1 : ℝ) else 0) * y g q = 1) := by exact Iff.rfl

/-- Characterization of capped node LP feasibility in terms of positive-support column
admissibility. -/
theorem isCappedNodeCutLPFeasible_iff_admissible {T J : ℕ} {G : Type*} [Fintype G]
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J)
    (B : List (BranchConstraint G T J)) (cap : G → ℕ → ℕ) (U : Finset (RobustCut G J))
    (z : ∀ j : Fin J, CrewRoute (crews j) → ℝ) (y : ∀ g : G, FirePlan (fires g) → ℝ) :
    IsCappedNodeCutLPFeasible crews fires B cap U z y ↔
      IsSetPartitionLPFeasible crews fires z y ∧ (∀ u ∈ U, u.eval crews fires z y ≤ u.rhs) ∧
      (∀ (j : Fin J) (p : CrewRoute (crews j)), 0 < z j p → crewBranchAdmissible crews B j p) ∧
      (∀ (g : G) (q : FirePlan (fires g)),
        0 < y g q → fireBranchCapAdmissible fires B cap g q) := by
  classical
  rw [isCappedNodeCutLPFeasible_def]
  constructor
  · rintro ⟨hLP, hU, hB, hCap⟩
    have hLP' := hLP; rw [isSetPartitionLPFeasible_def] at hLP'
    rcases hLP' with ⟨hy1, hz1, _, hz0, hy0⟩
    refine ⟨hLP, hU, fun j p hzp c hc ↦ ?_, fun g q hyq ↦ ⟨fun t ht ↦ ?_, fun c hc ↦ ?_⟩⟩
    · rcases c with ⟨⟨g, t, d⟩ | ⟨j', g, t⟩, k⟩
      · trivial
      · rintro rfl
        have hs := hB (.inr (j, g, t), k) hc
        cases k <;> simp only [SatisfiesBranchConstraint, Bool.false_eq_true, ↓reduceIte,
          crewBranchSum_def] at hs
        · rw [sum_ite_one_mul_eq_zero_iff _ (hz0 j)] at hs
          exact (crewAssign_mem_zero_one p g (t.val + 1)).resolve_right (hs p hzp)
        · rw [sum_ite_one_mul_eq_one_iff _ (hz0 j) (hz1 j)] at hs
          exact hs p hzp
    · have hc := hCap g t ht
      rw [sum_ite_one_mul_eq_one_iff _ (hy0 g) (hy1 g)] at hc
      exact hc q hyq
    · rcases c with ⟨⟨g', t, d⟩ | ⟨j, g', t⟩, side⟩
      · rintro rfl
        have hs := hB (.inl (g, t, d), side) hc
        cases side <;> simp only [SatisfiesBranchConstraint, Bool.false_eq_true, ↓reduceIte,
          fireBranchSum_def] at hs
        · rw [sum_ite_one_mul_eq_zero_iff _ (hy0 g)] at hs
          exact not_lt.mp (hs q hyq)
        · rw [sum_ite_one_mul_eq_one_iff _ (hy0 g) (hy1 g)] at hs
          exact hs q hyq
      · trivial
  · rintro ⟨hLP, hU, hza, hya⟩
    have hLP' := hLP; rw [isSetPartitionLPFeasible_def] at hLP'
    rcases hLP' with ⟨hy1, hz1, _, hz0, hy0⟩
    refine ⟨hLP, hU, fun c hc ↦ ?_, fun g t ht ↦ ?_⟩
    · rcases c with ⟨⟨g, t, d⟩ | ⟨j, g, t⟩, side⟩
      · cases side <;> simp only [SatisfiesBranchConstraint, Bool.false_eq_true, ↓reduceIte,
          fireBranchSum_def]
        · rw [sum_ite_one_mul_eq_zero_iff _ (hy0 g)]
          intro q hq; exact not_lt.mpr (by simpa using (hya g q hq).2 _ hc rfl)
        · rw [sum_ite_one_mul_eq_one_iff _ (hy0 g) (hy1 g)]
          intro q hq; simpa using (hya g q hq).2 _ hc rfl
      · cases side <;> simp only [SatisfiesBranchConstraint, Bool.false_eq_true, ↓reduceIte,
          crewBranchSum_def]
        · rw [sum_ite_one_mul_eq_zero_iff _ (hz0 j)]
          intro p hp h1; have h0 := hza j p hp _ hc rfl; simp only [Bool.false_eq_true,
            ↓reduceIte] at h0; omega
        · rw [sum_ite_one_mul_eq_one_iff _ (hz0 j) (hz1 j)]
          intro p hp; simpa using hza j p hp _ hc rfl
    · rw [sum_ite_one_mul_eq_one_iff _ (hy0 g) (hy1 g)]
      intro q hq; exact (hya g q hq).1 t ht

/-! ### 2. Filtered Crew and Fire Pricing Digraphs -/

/-- Filtered crew pricing digraph removing arcs violating branching constraints `B` for crew `j`. -/
def filteredCrewDigraph {T J : ℕ} {G : Type*} (spec : CrewSpec T G)
    (B : List (BranchConstraint G T J)) (j : Fin J) : Digraph (CrewNode spec) where
  Adj n₁ n₂ := (crewDigraph spec).Adj n₁ n₂ ∧
    ∀ c ∈ B, match c with
      | (.inr (j', g, t), k) => j = j' → CrewArcRespectsBranch spec k g (t.val + 1) n₁ n₂
      | _ => True

/-- Adjacency characterization for `filteredCrewDigraph`. -/
theorem filteredCrewDigraph_adj {T J : ℕ} {G : Type*} {spec : CrewSpec T G}
    {B : List (BranchConstraint G T J)} {j : Fin J} {n₁ n₂ : CrewNode spec} :
    (filteredCrewDigraph spec B j).Adj n₁ n₂ ↔
      (crewDigraph spec).Adj n₁ n₂ ∧
      ∀ c ∈ B, match c with
        | (.inr (j', g, t), k) => j = j' → CrewArcRespectsBranch spec k g (t.val + 1) n₁ n₂
        | _ => True := by exact Iff.rfl

/-- Every arc of `filteredCrewDigraph spec B j` strictly increases node timestamp. -/
theorem filteredCrewDigraph_time_lt {T J : ℕ} {G : Type*} {spec : CrewSpec T G}
    {B : List (BranchConstraint G T J)} {j : Fin J} {n₁ n₂ : CrewNode spec}
    (h : (filteredCrewDigraph spec B j).Adj n₁ n₂) : n₁.time < n₂.time :=
  crewDigraph_time_lt h.1

/-- Filtered fire pricing digraph removing arcs violating `cap` or branching constraints `B` for
fire `g`. -/
def filteredFireDigraph {T J : ℕ} {G : Type*} (spec : FireSpec T J)
    (B : List (BranchConstraint G T J)) (cap : ℕ → ℕ) (g : G) : Digraph (FireNode spec) where
  Adj n₁ n₂ := ∃ h : (fireDigraph spec).Adj n₁ n₂,
    (n₁.time ∈ Icc 1 T → fireArcReqCrews h ≤ cap n₁.time) ∧
    ∀ c ∈ B, match c with
      | (.inl (g', t, d), side) => g = g' → FireArcRespectsInterval (t.val + 1)
          (if side then (d.val : ℤ) else -1) (if side then (J : ℤ) else (d.val : ℤ)) h
      | _ => True

/-- Adjacency characterization for `filteredFireDigraph`. -/
theorem filteredFireDigraph_adj {T J : ℕ} {G : Type*} {spec : FireSpec T J}
    {B : List (BranchConstraint G T J)} {cap : ℕ → ℕ} {g : G} {n₁ n₂ : FireNode spec} :
    (filteredFireDigraph spec B cap g).Adj n₁ n₂ ↔
      ∃ h : (fireDigraph spec).Adj n₁ n₂,
        (n₁.time ∈ Icc 1 T → fireArcReqCrews h ≤ cap n₁.time) ∧
        ∀ c ∈ B, match c with
          | (.inl (g', t, d), side) => g = g' → FireArcRespectsInterval (t.val + 1)
              (if side then (d.val : ℤ) else -1) (if side then (J : ℤ) else (d.val : ℤ)) h
          | _ => True := by exact Iff.rfl

/-- Every arc of `filteredFireDigraph spec B cap g` strictly increases node timestamp. -/
theorem filteredFireDigraph_time_lt {T J : ℕ} {G : Type*} {spec : FireSpec T J}
    {B : List (BranchConstraint G T J)} {cap : ℕ → ℕ} {g : G} {n₁ n₂ : FireNode spec}
    (h : (filteredFireDigraph spec B cap g).Adj n₁ n₂) : n₁.time < n₂.time :=
  fireDigraph_time_lt h.1

/-- Project a filtered crew walk back to a walk in `crewDigraph spec`. -/
def crewWalkOfFiltered {T J : ℕ} {G : Type*} {spec : CrewSpec T G}
    {B : List (BranchConstraint G T J)} {j : Fin J} :
    ∀ {u v : CrewNode spec}, ArrowWalk (filteredCrewDigraph spec B j).AdjHom u v →
      ArrowWalk (crewDigraph spec).AdjHom u v
  | _, _, .nil u => .nil u
  | _, _, .cons p e => (crewWalkOfFiltered p).cons ⟨e.down.1⟩

/-- Projection of the empty filtered crew walk is the empty walk in `crewDigraph spec`. -/
@[simp]
theorem crewWalkOfFiltered_nil {T J : ℕ} {G : Type*} {spec : CrewSpec T G}
    {B : List (BranchConstraint G T J)} {j : Fin J} (u : CrewNode spec) :
    crewWalkOfFiltered (ArrowWalk.nil u : ArrowWalk (filteredCrewDigraph spec B j).AdjHom u u) =
      ArrowWalk.nil u := by
  rw [crewWalkOfFiltered]

/-- Projection of an extended filtered crew walk extends the projected walk by the underlying arc.
-/
@[simp]
theorem crewWalkOfFiltered_cons {T J : ℕ} {G : Type*} {spec : CrewSpec T G}
    {B : List (BranchConstraint G T J)} {j : Fin J} {u x v : CrewNode spec}
    (p : ArrowWalk (filteredCrewDigraph spec B j).AdjHom u x)
    (e : (filteredCrewDigraph spec B j).AdjHom x v) :
    crewWalkOfFiltered (p.cons e) =
      (crewWalkOfFiltered p).cons ⟨(filteredCrewDigraph_adj.mp e.down).1⟩ := by
  rw [crewWalkOfFiltered]

/-- Arrow-cost sum preservation under `crewWalkOfFiltered`. -/
theorem arrows_sum_crewWalkOfFiltered {T J : ℕ} {G : Type*} {spec : CrewSpec T G}
    {B : List (BranchConstraint G T J)} {j : Fin J}
    (c : ∀ {u v : CrewNode spec}, (crewDigraph spec).Adj u v → ℝ)
    {u v : CrewNode spec} (w : ArrowWalk (filteredCrewDigraph spec B j).AdjHom u v) :
    (w.arrows.map (fun a ↦ c (filteredCrewDigraph_adj.mp a.2.2.down).1)).sum =
      ((crewWalkOfFiltered w).arrows.map (fun a ↦ c a.2.2.down)).sum := by
  induction w with
  | nil => simp
  | cons p e ih =>
    change ((ArrowWalk.cons p e).arrows.map
        (fun a ↦ c (filteredCrewDigraph_adj.mp a.2.2.down).1)).sum =
      ((crewWalkOfFiltered (ArrowWalk.cons p e)).arrows.map (fun a ↦ c a.2.2.down)).sum
    rw [crewWalkOfFiltered_cons, ArrowWalk.arrows_cons, ArrowWalk.arrows_cons,
      List.map_append, List.map_append, List.sum_append, List.sum_append, ih]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]

private theorem crewArrows_of_filtered {T J : ℕ} {G : Type*} {spec : CrewSpec T G}
    {B : List (BranchConstraint G T J)} {j : Fin J} :
    ∀ {u v : CrewNode spec} (w : ArrowWalk (filteredCrewDigraph spec B j).AdjHom u v)
      {a : Σ x y, (crewDigraph spec).AdjHom x y},
      a ∈ (crewWalkOfFiltered w).arrows →
      ∀ c ∈ B, match c with
        | (.inr (j', g, t), k) =>
          j = j' → CrewArcRespectsBranch spec k g (t.val + 1) a.1 a.2.1
        | _ => True
  | _, _, .nil _, _, ha => by simp at ha
  | _, _, .cons p e, a, ha => by
    rw [crewWalkOfFiltered_cons, ArrowWalk.arrows_cons, List.mem_append,
      List.mem_singleton] at ha
    rcases ha with ha | rfl
    · exact crewArrows_of_filtered p ha
    · exact e.down.2

/-- Every sink-reaching walk in `filteredCrewDigraph` yields a `crewBranchAdmissible` crew route. -/
theorem crewRoute_admissible_of_filteredWalk {T J : ℕ} {G : Type*}
    (crews : Fin J → CrewSpec T G) (B : List (BranchConstraint G T J)) (j : Fin J)
    {target : CrewNode (crews j)} (htarg : target.time = T + 1)
    (w : ArrowWalk (filteredCrewDigraph (crews j) B j).AdjHom .start target) :
    let p : CrewRoute (crews j) := ⟨target, htarg, crewWalkOfFiltered w⟩
    crewBranchAdmissible crews B j p := by
  intro p c hc; rcases c with ⟨⟨g, t, d⟩ | ⟨j', g, t⟩, k⟩
  · trivial
  · rintro rfl
    have ht : t.val + 1 ∈ Icc 1 T := mem_Icc.mpr ⟨by omega, by omega⟩
    exact (crewRoute_respects_branch_iff p k g ht).mp fun a ha ↦
      crewArrows_of_filtered w ha _ hc rfl

private theorem liftFilteredCrewWalk {T J : ℕ} {G : Type*} {spec : CrewSpec T G}
    {B : List (BranchConstraint G T J)} {j : Fin J} :
    ∀ {u v : CrewNode spec} (w : ArrowWalk (crewDigraph spec).AdjHom u v),
      (∀ a ∈ w.arrows, ∀ c ∈ B, match c with
        | (.inr (j', g, t), k) =>
          j = j' → CrewArcRespectsBranch spec k g (t.val + 1) a.1 a.2.1
        | _ => True) →
      ∃ w' : ArrowWalk (filteredCrewDigraph spec B j).AdjHom u v, crewWalkOfFiltered w' = w
  | u, _, .nil _, _ => ⟨ArrowWalk.nil u, by simp⟩
  | _, _, .cons p e, hw => by
    have hprev : ∀ a ∈ p.arrows, ∀ c ∈ B, match c with
        | (.inr (j', g, t), k) =>
          j = j' → CrewArcRespectsBranch spec k g (t.val + 1) a.1 a.2.1
        | _ => True := fun a ha ↦ hw a (by simp [ha])
    have he := hw ⟨_, _, e⟩ (by simp)
    obtain ⟨p', hp'⟩ := liftFilteredCrewWalk p hprev
    exact ⟨p'.cons ⟨e.down, he⟩, by rw [crewWalkOfFiltered_cons, hp']⟩

/-- Every `crewBranchAdmissible` crew route lifts to a walk in `filteredCrewDigraph`. -/
theorem exists_filteredWalk_of_crewBranchAdmissible {T J : ℕ} {G : Type*}
    (crews : Fin J → CrewSpec T G) (B : List (BranchConstraint G T J)) (j : Fin J)
    (p : CrewRoute (crews j)) (hadm : crewBranchAdmissible crews B j p) :
    ∃ w : ArrowWalk (filteredCrewDigraph (crews j) B j).AdjHom .start p.target,
      crewWalkOfFiltered w = p.walk := by
  have hw : ∀ a ∈ p.walk.arrows, ∀ c ∈ B, match c with
      | (.inr (j', g, t), k) =>
        j = j' → CrewArcRespectsBranch (crews j) k g (t.val + 1) a.1 a.2.1
      | _ => True := fun a ha c hc ↦ by
    rcases c with ⟨⟨g, t, d⟩ | ⟨j', g, t⟩, k⟩
    · trivial
    · rintro rfl
      have ht : t.val + 1 ∈ Icc 1 T := mem_Icc.mpr ⟨by omega, by omega⟩
      exact (crewRoute_respects_branch_iff p k g ht).mpr (hadm _ hc rfl) a ha
  exact liftFilteredCrewWalk (B := B) (j := j) p.walk hw

/-- Project a filtered fire walk back to a walk in `fireDigraph spec`. -/
def fireWalkOfFiltered {T J : ℕ} {G : Type*} {spec : FireSpec T J}
    {B : List (BranchConstraint G T J)} {cap : ℕ → ℕ} {g : G} :
    ∀ {u v : FireNode spec}, ArrowWalk (filteredFireDigraph spec B cap g).AdjHom u v →
      ArrowWalk (fireDigraph spec).AdjHom u v
  | _, _, .nil u => .nil u
  | _, _, .cons p e => (fireWalkOfFiltered p).cons ⟨e.down.1⟩

/-- Projection of the empty filtered fire walk is the empty walk in `fireDigraph spec`. -/
@[simp]
theorem fireWalkOfFiltered_nil {T J : ℕ} {G : Type*} {spec : FireSpec T J}
    {B : List (BranchConstraint G T J)} {cap : ℕ → ℕ} {g : G} (u : FireNode spec) :
    fireWalkOfFiltered (ArrowWalk.nil u :
      ArrowWalk (filteredFireDigraph spec B cap g).AdjHom u u) = ArrowWalk.nil u := by
  rw [fireWalkOfFiltered]

/-- Projection of an extended filtered fire walk extends the projected walk by the underlying arc.
-/
@[simp]
theorem fireWalkOfFiltered_cons {T J : ℕ} {G : Type*} {spec : FireSpec T J}
    {B : List (BranchConstraint G T J)} {cap : ℕ → ℕ} {g : G} {u x v : FireNode spec}
    (p : ArrowWalk (filteredFireDigraph spec B cap g).AdjHom u x)
    (e : (filteredFireDigraph spec B cap g).AdjHom x v) :
    fireWalkOfFiltered (p.cons e) =
      (fireWalkOfFiltered p).cons ⟨(filteredFireDigraph_adj.mp e.down).choose⟩ := by
  rw [fireWalkOfFiltered]

/-- Arrow-cost sum preservation under `fireWalkOfFiltered`. -/
theorem arrows_sum_fireWalkOfFiltered {T J : ℕ} {G : Type*} {spec : FireSpec T J}
    {B : List (BranchConstraint G T J)} {cap : ℕ → ℕ} {g : G}
    (c : ∀ {u v : FireNode spec}, (fireDigraph spec).Adj u v → ℝ)
    {u v : FireNode spec} (w : ArrowWalk (filteredFireDigraph spec B cap g).AdjHom u v) :
    (w.arrows.map (fun a ↦ c (filteredFireDigraph_adj.mp a.2.2.down).choose)).sum =
      ((fireWalkOfFiltered w).arrows.map (fun a ↦ c a.2.2.down)).sum := by
  induction w with
  | nil => simp
  | cons p e ih =>
    change ((ArrowWalk.cons p e).arrows.map
        (fun a ↦ c (filteredFireDigraph_adj.mp a.2.2.down).choose)).sum =
      ((fireWalkOfFiltered (ArrowWalk.cons p e)).arrows.map (fun a ↦ c a.2.2.down)).sum
    rw [fireWalkOfFiltered_cons, ArrowWalk.arrows_cons, ArrowWalk.arrows_cons,
      List.map_append, List.map_append, List.sum_append, List.sum_append, ih]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]

private theorem fireArrows_of_filtered {T J : ℕ} {G : Type*} {spec : FireSpec T J}
    {B : List (BranchConstraint G T J)} {cap : ℕ → ℕ} {g : G} :
    ∀ {u v : FireNode spec} (w : ArrowWalk (filteredFireDigraph spec B cap g).AdjHom u v)
      {a : Σ x y, (fireDigraph spec).AdjHom x y},
      a ∈ (fireWalkOfFiltered w).arrows →
      (a.1.time ∈ Icc 1 T → fireArcReqCrews a.2.2.down ≤ cap a.1.time) ∧
      ∀ c ∈ B, match c with
        | (.inl (g', t, d), side) => g = g' → FireArcRespectsInterval (t.val + 1)
            (if side then (d.val : ℤ) else -1) (if side then (J : ℤ) else (d.val : ℤ))
            a.2.2.down
        | _ => True
  | _, _, .nil _, _, ha => by simp at ha
  | _, _, .cons p e, a, ha => by
    rw [fireWalkOfFiltered_cons, ArrowWalk.arrows_cons, List.mem_append,
      List.mem_singleton] at ha
    rcases ha with ha | rfl
    · exact fireArrows_of_filtered p ha
    · exact e.down.2

/-- Every sink-reaching walk in `filteredFireDigraph` yields a `fireBranchCapAdmissible` fire plan.
-/
theorem firePlan_admissible_of_filteredWalk {T J : ℕ} {G : Type*}
    (fires : G → FireSpec T J) (B : List (BranchConstraint G T J)) (cap : G → ℕ → ℕ) (g : G)
    {target : FireNode (fires g)} (htarg : target.time = T + 1)
    (w : ArrowWalk (filteredFireDigraph (fires g) B (cap g) g).AdjHom .start target) :
    let q : FirePlan (fires g) := ⟨target, htarg, fireWalkOfFiltered w⟩
    fireBranchCapAdmissible fires B cap g q := by
  intro q; refine ⟨fun t ht ↦ ?_, fun c hc ↦ ?_⟩
  · rw [mem_Icc] at ht
    obtain ⟨a, ha, hat⟩ := fireWalk_exists_arrow_at_time q.walk
      (FireNode.time_start ▸ ht.1) (by rw [q.target_time]; omega)
    rw [fireDemand_eq_of_mem_arrows q ha hat, ← hat]
    exact (fireArrows_of_filtered w ha).1 (hat ▸ mem_Icc.mpr ht)
  · rcases c with ⟨⟨g', t, d⟩ | ⟨j, g', t⟩, side⟩
    · rintro rfl
      have ht : t.val + 1 ∈ Icc 1 T := mem_Icc.mpr ⟨by omega, by omega⟩
      have hInt := (firePlan_respects_interval_iff q ht
        (if side then (d.val : ℤ) else -1) (if side then (J : ℤ) else (d.val : ℤ))).mp
        fun a ha ↦ (fireArrows_of_filtered w ha).2 _ hc rfl
      cases side <;> simp only [Bool.false_eq_true, ↓reduceIte] at hInt ⊢ <;> omega
    · trivial

private theorem liftFilteredFireWalk {T J : ℕ} {G : Type*} {spec : FireSpec T J}
    {B : List (BranchConstraint G T J)} {cap : ℕ → ℕ} {g : G} :
    ∀ {u v : FireNode spec} (w : ArrowWalk (fireDigraph spec).AdjHom u v),
      (∀ a ∈ w.arrows, (a.1.time ∈ Icc 1 T → fireArcReqCrews a.2.2.down ≤ cap a.1.time) ∧
        ∀ c ∈ B, match c with
          | (.inl (g', t, d), side) => g = g' → FireArcRespectsInterval (t.val + 1)
              (if side then (d.val : ℤ) else -1) (if side then (J : ℤ) else (d.val : ℤ))
              a.2.2.down
          | _ => True) →
      ∃ w' : ArrowWalk (filteredFireDigraph spec B cap g).AdjHom u v, fireWalkOfFiltered w' = w
  | u, _, .nil _, _ => ⟨ArrowWalk.nil u, by simp⟩
  | _, _, .cons p e, hw => by
    have hprev : ∀ a ∈ p.arrows,
        (a.1.time ∈ Icc 1 T → fireArcReqCrews a.2.2.down ≤ cap a.1.time) ∧
        ∀ c ∈ B, match c with
          | (.inl (g', t, d), side) => g = g' → FireArcRespectsInterval (t.val + 1)
              (if side then (d.val : ℤ) else -1) (if side then (J : ℤ) else (d.val : ℤ))
              a.2.2.down
          | _ => True := fun a ha ↦ hw a (by simp [ha])
    have he := hw ⟨_, _, e⟩ (by simp)
    obtain ⟨p', hp'⟩ := liftFilteredFireWalk p hprev
    exact ⟨p'.cons ⟨e.down, he⟩, by rw [fireWalkOfFiltered_cons, hp']⟩

/-- Every `fireBranchCapAdmissible` fire plan lifts to a walk in `filteredFireDigraph`. -/
theorem exists_filteredWalk_of_fireBranchCapAdmissible {T J : ℕ} {G : Type*}
    (fires : G → FireSpec T J) (B : List (BranchConstraint G T J)) (cap : G → ℕ → ℕ) (g : G)
    (q : FirePlan (fires g)) (hadm : fireBranchCapAdmissible fires B cap g q) :
    ∃ w : ArrowWalk (filteredFireDigraph (fires g) B (cap g) g).AdjHom .start q.target,
      fireWalkOfFiltered w = q.walk := by
  have hw : ∀ a ∈ q.walk.arrows,
      (a.1.time ∈ Icc 1 T → fireArcReqCrews a.2.2.down ≤ cap g a.1.time) ∧
      ∀ c ∈ B, match c with
        | (.inl (g', t, d), side) => g = g' → FireArcRespectsInterval (t.val + 1)
            (if side then (d.val : ℤ) else -1) (if side then (J : ℤ) else (d.val : ℤ))
            a.2.2.down
        | _ => True := by
    intro a ha; refine ⟨fun ht ↦ ?_, fun c hc ↦ ?_⟩
    · rw [← fireDemand_eq_of_mem_arrows q ha rfl]; exact hadm.1 a.1.time ht
    · rcases c with ⟨⟨g', t, d⟩ | ⟨j, g', t⟩, side⟩
      · rintro rfl
        have ht : t.val + 1 ∈ Icc 1 T := mem_Icc.mpr ⟨by omega, by omega⟩
        have hsat := hadm.2 _ hc rfl
        refine (firePlan_respects_interval_iff q ht _ _).mpr ?_ a ha
        have hdJ := fireDemand_le q (t.val + 1)
        cases side <;> simp only [Bool.false_eq_true, ↓reduceIte] at hsat ⊢ <;> omega
      · trivial
  exact liftFilteredFireWalk (B := B) (cap := cap g) (g := g) q.walk hw

end Papers.arxiv_2605_04510
