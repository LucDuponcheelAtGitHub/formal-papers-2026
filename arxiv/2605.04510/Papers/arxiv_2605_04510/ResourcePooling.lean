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

public import Papers.arxiv_2605_04510.SetPartition

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Inter-GACC Resource Pooling and Jurisdiction Monotonicity

This module formalizes centralized multi-region resource pooling, crew jurisdiction expansion
monotonicity, and strict inter-GACC coordination savings for the two-sided set partitioning
wildfire suppression model under standard Lean axioms:

1. **Two-region resource pooling**: specification lifts (`mapCrewSpec`, `liftFireSpecBudget`,
   `poolCrews`, `poolFires`) and solution lifts (`poolCrewLP`, `poolFireLP`) combining regional
   instances on `(Fin J₁, G₁)` and `(Fin J₂, G₂)` into `(Fin (J₁ + J₂), G₁ ⊕ G₂)`, preserving LP
   and `{0, 1}` IP feasibility, summing objectives (`setPartitionObj_pool`), and proving optimal
   value sub-additivity (`setPartitionLPVal_pool_le`, `setPartitionIPVal_pool_le`).
2. **Jurisdiction monotonicity and inter-GACC dominance**: monotonicity under accessible-fire
   expansion `(crews j).fires ⊆ (crews' j).fires` (`setPartitionLPVal_le_of_jurisdiction_subset`,
   `setPartitionIPVal_le_of_jurisdiction_subset`) and inter-GACC coordination dominance
   (`setPartitionLPVal_interGACC_le`, `setPartitionIPVal_interGACC_le`).
3. **Strict inter-GACC coordination gain**: concrete two-region wildfire suppression witness
   (`exists_interGACC_strict_cost_reduction`) where centralized inter-GACC crew sharing strictly
   reduces both optimal LP cost and optimal IP cost relative to isolated intra-GACC allocation.

## Main declarations

- `Papers.arxiv_2605_04510.mapCrewSpec`, `Papers.arxiv_2605_04510.liftFireSpecBudget`,
  `Papers.arxiv_2605_04510.poolCrews`, `Papers.arxiv_2605_04510.poolFires`,
  `Papers.arxiv_2605_04510.poolCrewLP`, `Papers.arxiv_2605_04510.poolFireLP`
- `Papers.arxiv_2605_04510.setPartitionObj_pool`,
  `Papers.arxiv_2605_04510.isSetPartitionLPFeasible_pool`,
  `Papers.arxiv_2605_04510.isSetPartitionIPFeasible_pool`,
  `Papers.arxiv_2605_04510.setPartitionLPVal_pool_le`,
  `Papers.arxiv_2605_04510.setPartitionIPVal_pool_le`
- `Papers.arxiv_2605_04510.exists_setPartitionLP_of_jurisdiction_subset`,
  `Papers.arxiv_2605_04510.exists_setPartitionIP_of_jurisdiction_subset`,
  `Papers.arxiv_2605_04510.setPartitionLPVal_le_of_jurisdiction_subset`,
  `Papers.arxiv_2605_04510.setPartitionIPVal_le_of_jurisdiction_subset`,
  `Papers.arxiv_2605_04510.setPartitionLPVal_interGACC_le`,
  `Papers.arxiv_2605_04510.setPartitionIPVal_interGACC_le`,
  `Papers.arxiv_2605_04510.exists_interGACC_strict_cost_reduction`

## Source correspondence

Corresponds to Section 7.2 / Table 7 and Section 4.3 (`Problem (1)`) of `main.tex`
(`arXiv:2605.04510v2`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2605_04510

open Finset TauCeti

/-! ### 1. Two-Region Specification and Solution Pooling -/

private noncomputable def fireSubEquivOfInj {G₁ G₂ : Type*} (s : Finset G₁)
    (φ : G₁ → G₂) (hinj : Function.Injective φ) :
    {g : G₁ // g ∈ s} ≃ {g : G₂ // g ∈ s.map ⟨φ, hinj⟩} where
  toFun g := ⟨φ g.1, Finset.mem_map_of_mem ⟨φ, hinj⟩ g.2⟩
  invFun g := let h := Finset.mem_map.mp g.2; ⟨Classical.choose h, (Classical.choose_spec h).1⟩
  left_inv g := Subtype.ext
    (hinj (Classical.choose_spec (Finset.mem_map.mp (Finset.mem_map_of_mem ⟨φ, hinj⟩ g.2))).2)
  right_inv g := Subtype.ext (Classical.choose_spec (Finset.mem_map.mp g.2)).2

/-- Lift a crew specification from fire type `G₁` to `G₂` along an injection `φ : G₁ → G₂`. -/
noncomputable def mapCrewSpec {T : ℕ} {G₁ G₂ : Type*} (spec : CrewSpec T G₁)
    (φ : G₁ → G₂) (hinj : Function.Injective φ) : CrewSpec T G₂ :=
  let e := fireSubEquivOfInj spec.fires φ hinj
  { fires := spec.fires.map ⟨φ, hinj⟩, initLoc := spec.initLoc.map e,
    travelTime := fun l₁ l₂ ↦ spec.travelTime (l₁.map e.symm) (l₂.map e.symm),
    travelCost := fun l₁ l₂ ↦ spec.travelCost (l₁.map e.symm) (l₂.map e.symm),
    workCost := fun g t r ↦ spec.workCost (e.symm g) t r,
    baseCost := spec.baseCost, restCost := spec.restCost,
    lastRest := spec.lastRest, restFreq := spec.restFreq, restDur := spec.restDur,
    restFreq_pos := spec.restFreq_pos, restDur_pos := spec.restDur_pos }

/-- Accessible fire set of `mapCrewSpec`. -/
@[simp]
theorem mapCrewSpec_fires {T : ℕ} {G₁ G₂ : Type*} (spec : CrewSpec T G₁)
    (φ : G₁ → G₂) (hinj : Function.Injective φ) :
    (mapCrewSpec spec φ hinj).fires = spec.fires.map ⟨φ, hinj⟩ := by rfl

/-- Lift a fire specification from crew budget `J` to a crew budget `J'`. -/
@[expose]
def liftFireSpecBudget {T J : ℕ} (spec : FireSpec T J) (J' : ℕ) : FireSpec T J' :=
  { states := spec.states, states_nonempty := spec.states_nonempty,
    initState := spec.initState, initState_mem := spec.initState_mem,
    transition := spec.transition, stageCost := spec.stageCost,
    terminalCost := spec.terminalCost }

/-- Definitional formula for `liftFireSpecBudget`. -/
theorem liftFireSpecBudget_def {T J : ℕ} (spec : FireSpec T J) (J' : ℕ) :
    liftFireSpecBudget spec J' =
      { states := spec.states, states_nonempty := spec.states_nonempty,
        initState := spec.initState, initState_mem := spec.initState_mem,
        transition := spec.transition, stageCost := spec.stageCost,
        terminalCost := spec.terminalCost } := rfl

@[simp] private theorem liftFireSpecBudget_states {T J : ℕ} (spec : FireSpec T J) (J' : ℕ) :
    (liftFireSpecBudget spec J').states = spec.states := rfl
@[simp] private theorem liftFireSpecBudget_initState {T J : ℕ} (spec : FireSpec T J) (J' : ℕ) :
    (liftFireSpecBudget spec J').initState = spec.initState := rfl
@[simp] private theorem liftFireSpecBudget_transition {T J : ℕ} (spec : FireSpec T J) (J' : ℕ) :
    (liftFireSpecBudget spec J').transition = spec.transition := rfl
@[simp] private theorem liftFireSpecBudget_stageCost {T J : ℕ} (spec : FireSpec T J) (J' : ℕ) :
    (liftFireSpecBudget spec J').stageCost = spec.stageCost := rfl
@[simp] private theorem liftFireSpecBudget_terminalCost {T J : ℕ} (spec : FireSpec T J) (J' : ℕ) :
    (liftFireSpecBudget spec J').terminalCost = spec.terminalCost := rfl

/-- Pooled crew specifications on `Fin (J₁ + J₂)` and `G₁ ⊕ G₂` combining two regions. -/
noncomputable def poolCrews {T J₁ J₂ : ℕ} {G₁ G₂ : Type*}
    (crews₁ : Fin J₁ → CrewSpec T G₁) (crews₂ : Fin J₂ → CrewSpec T G₂)
    (j : Fin (J₁ + J₂)) : CrewSpec T (G₁ ⊕ G₂) :=
  if h : (j : ℕ) < J₁ then mapCrewSpec (crews₁ ⟨j, h⟩) Sum.inl Sum.inl_injective
  else mapCrewSpec (crews₂ ⟨j - J₁, by omega⟩) Sum.inr Sum.inr_injective

/-- Definitional formula for `poolCrews`. -/
theorem poolCrews_def {T J₁ J₂ : ℕ} {G₁ G₂ : Type*}
    (crews₁ : Fin J₁ → CrewSpec T G₁) (crews₂ : Fin J₂ → CrewSpec T G₂) (j : Fin (J₁ + J₂)) :
    poolCrews crews₁ crews₂ j =
      if h : (j : ℕ) < J₁ then mapCrewSpec (crews₁ ⟨j, h⟩) Sum.inl Sum.inl_injective
      else mapCrewSpec (crews₂ ⟨j - J₁, by omega⟩) Sum.inr Sum.inr_injective := by rfl

/-- Evaluation of `poolCrews` on the first region (`Fin.castAdd J₂ j₁`). -/
@[simp]
theorem poolCrews_castAdd {T J₁ J₂ : ℕ} {G₁ G₂ : Type*}
    (crews₁ : Fin J₁ → CrewSpec T G₁) (crews₂ : Fin J₂ → CrewSpec T G₂) (j₁ : Fin J₁) :
    poolCrews crews₁ crews₂ (Fin.castAdd J₂ j₁) =
      mapCrewSpec (crews₁ j₁) Sum.inl Sum.inl_injective := by
  simp only [poolCrews, Fin.val_castAdd]; split_ifs with h <;> [rfl; exact absurd j₁.isLt h]

/-- Evaluation of `poolCrews` on the second region (`Fin.natAdd J₁ j₂`). -/
@[simp]
theorem poolCrews_natAdd {T J₁ J₂ : ℕ} {G₁ G₂ : Type*}
    (crews₁ : Fin J₁ → CrewSpec T G₁) (crews₂ : Fin J₂ → CrewSpec T G₂) (j₂ : Fin J₂) :
    poolCrews crews₁ crews₂ (Fin.natAdd J₁ j₂) =
      mapCrewSpec (crews₂ j₂) Sum.inr Sum.inr_injective := by
  simp only [poolCrews, Fin.val_natAdd]
  split_ifs with h
  · omega
  · exact congrArg (fun k ↦ mapCrewSpec (crews₂ k) Sum.inr Sum.inr_injective)
      (Fin.ext (Nat.add_sub_cancel_left J₁ j₂.1))

/-- Pooled fire specifications on `G₁ ⊕ G₂` lifting both regions' budgets to `J₁ + J₂`. -/
@[expose]
def poolFires {T J₁ J₂ : ℕ} {G₁ G₂ : Type*}
    (fires₁ : G₁ → FireSpec T J₁) (fires₂ : G₂ → FireSpec T J₂) :
    G₁ ⊕ G₂ → FireSpec T (J₁ + J₂)
  | .inl g₁ => liftFireSpecBudget (fires₁ g₁) (J₁ + J₂)
  | .inr g₂ => liftFireSpecBudget (fires₂ g₂) (J₁ + J₂)

/-- Evaluation of `poolFires` on a left-region fire `Sum.inl g₁`. -/
@[simp]
theorem poolFires_inl {T J₁ J₂ : ℕ} {G₁ G₂ : Type*}
    (fires₁ : G₁ → FireSpec T J₁) (fires₂ : G₂ → FireSpec T J₂) (g₁ : G₁) :
    poolFires fires₁ fires₂ (.inl g₁) = liftFireSpecBudget (fires₁ g₁) (J₁ + J₂) := rfl

/-- Evaluation of `poolFires` on a right-region fire `Sum.inr g₂`. -/
@[simp]
theorem poolFires_inr {T J₁ J₂ : ℕ} {G₁ G₂ : Type*}
    (fires₁ : G₁ → FireSpec T J₁) (fires₂ : G₂ → FireSpec T J₂) (g₂ : G₂) :
    poolFires fires₁ fires₂ (.inr g₂) = liftFireSpecBudget (fires₂ g₂) (J₁ + J₂) := rfl

private def mapCrewLoc {T : ℕ} {G₁ G₂ : Type*} {spec₁ : CrewSpec T G₁} {spec₂ : CrewSpec T G₂}
    (φ : G₁ → G₂) (hmap : ∀ g ∈ spec₁.fires, φ g ∈ spec₂.fires) : CrewLoc spec₁ → CrewLoc spec₂ :=
  Option.map (fun g ↦ ⟨φ g.1, hmap g.1 g.2⟩)

private theorem mapCrewLoc_injective {T : ℕ} {G₁ G₂ : Type*} {spec₁ : CrewSpec T G₁}
    {spec₂ : CrewSpec T G₂} {φ : G₁ → G₂} (hinj : Function.Injective φ)
    (hmap : ∀ g ∈ spec₁.fires, φ g ∈ spec₂.fires) :
    Function.Injective (mapCrewLoc (spec₂ := spec₂) φ hmap) := by
  intro l₁ l₂ h; cases l₁ <;> cases l₂ <;>
    simp only [mapCrewLoc, Option.map_none, Option.map_some, Option.some.injEq,
      Subtype.mk.injEq, reduceCtorEq] at h ⊢
  exact Subtype.ext (hinj h)

private def mapCrewNode {T : ℕ} {G₁ G₂ : Type*} {spec₁ : CrewSpec T G₁} {spec₂ : CrewSpec T G₂}
    (φ : G₁ → G₂) (hmap : ∀ g ∈ spec₁.fires, φ g ∈ spec₂.fires) : CrewNode spec₁ → CrewNode spec₂
  | .start => .start
  | .later l t r => .later (mapCrewLoc φ hmap l) t r

private theorem mapCrewNode_injective {T : ℕ} {G₁ G₂ : Type*} {spec₁ : CrewSpec T G₁}
    {spec₂ : CrewSpec T G₂} {φ : G₁ → G₂} (hinj : Function.Injective φ)
    (hmap : ∀ g ∈ spec₁.fires, φ g ∈ spec₂.fires) :
    Function.Injective (mapCrewNode (spec₂ := spec₂) φ hmap) := by
  intro n₁ n₂ h; cases n₁ <;> cases n₂ <;> simp only [mapCrewNode, reduceCtorEq,
    CrewNode.later.injEq] at h ⊢
  rcases h with ⟨hl, rfl, rfl⟩; exact ⟨mapCrewLoc_injective hinj hmap hl, rfl, rfl⟩

private theorem mapCrewNode_loc {T : ℕ} {G₁ G₂ : Type*} {spec₁ : CrewSpec T G₁}
    {spec₂ : CrewSpec T G₂} (φ : G₁ → G₂) (hmap : ∀ g ∈ spec₁.fires, φ g ∈ spec₂.fires)
    (hinit : spec₂.initLoc = mapCrewLoc φ hmap spec₁.initLoc) (n : CrewNode spec₁) :
    (mapCrewNode φ hmap n).loc = mapCrewLoc φ hmap n.loc := by cases n <;> simp [mapCrewNode, hinit]

@[simp] private theorem mapCrewNode_time {T : ℕ} {G₁ G₂ : Type*} {spec₁ : CrewSpec T G₁}
    {spec₂ : CrewSpec T G₂} (φ : G₁ → G₂) (hmap : ∀ g ∈ spec₁.fires, φ g ∈ spec₂.fires)
    (n : CrewNode spec₁) : (mapCrewNode φ hmap n).time = n.time := by cases n <;> rfl

@[simp] private theorem mapCrewNode_rested {T : ℕ} {G₁ G₂ : Type*} {spec₁ : CrewSpec T G₁}
    {spec₂ : CrewSpec T G₂} (φ : G₁ → G₂) (hmap : ∀ g ∈ spec₁.fires, φ g ∈ spec₂.fires)
    (n : CrewNode spec₁) : (mapCrewNode φ hmap n).rested = n.rested := by cases n <;> rfl

/-- Internal parameter-compatibility bundle embedding `CrewSpec T G₁` into `CrewSpec T G₂`. -/
private structure CrewSpecEmbedding {T : ℕ} {G₁ G₂ : Type*}
    (spec₁ : CrewSpec T G₁) (spec₂ : CrewSpec T G₂) where
  toFun : G₁ → G₂
  inj : Function.Injective toFun
  fires_mem : ∀ g ∈ spec₁.fires, toFun g ∈ spec₂.fires
  initLoc_eq : spec₂.initLoc = mapCrewLoc toFun fires_mem spec₁.initLoc
  travelTime_eq : ∀ l₁ l₂, spec₂.travelTime (mapCrewLoc toFun fires_mem l₁)
    (mapCrewLoc toFun fires_mem l₂) = spec₁.travelTime l₁ l₂
  travelCost_eq : ∀ l₁ l₂, spec₂.travelCost (mapCrewLoc toFun fires_mem l₁)
    (mapCrewLoc toFun fires_mem l₂) = spec₁.travelCost l₁ l₂
  workCost_eq : ∀ g t r, spec₂.workCost ⟨toFun g.1, fires_mem g.1 g.2⟩ t r = spec₁.workCost g t r
  baseCost_eq : spec₂.baseCost = spec₁.baseCost
  restCost_eq : spec₂.restCost = spec₁.restCost
  lastRest_eq : spec₂.lastRest = spec₁.lastRest
  restFreq_eq : spec₂.restFreq = spec₁.restFreq
  restDur_eq : spec₂.restDur = spec₁.restDur

namespace CrewSpecEmbedding
variable {T : ℕ} {G₁ G₂ : Type*} {spec₁ : CrewSpec T G₁} {spec₂ : CrewSpec T G₂}

private theorem mapNode_adj (E : CrewSpecEmbedding spec₁ spec₂) {n₁ n₂ : CrewNode spec₁}
    (h : (crewDigraph spec₁).Adj n₁ n₂) : (crewDigraph spec₂).Adj
      (mapCrewNode E.toFun E.fires_mem n₁) (mapCrewNode E.toFun E.fires_mem n₂) := by
  have hcan : n₁.CanDepart spec₁ → (mapCrewNode E.toFun E.fires_mem n₁).CanDepart spec₂ := by
    rw [CrewNode.canDepart_iff, CrewNode.canDepart_iff, CrewSpec.restDeadline_def,
      CrewSpec.restDeadline_def, mapCrewNode_time, mapCrewNode_rested, E.lastRest_eq, E.restFreq_eq]
    exact id
  rcases h with ⟨hlne, hreq, hdep, hceil⟩ | ⟨g, hl1, hl2, hreq, hdep, ht⟩ |
      ⟨hl1, hl2, hr1, hr2, hdur⟩ | ⟨hl1, hl2, hreq, ht⟩
  · refine Or.inl ⟨?_, by simp [hreq], hcan hdep, ?_⟩
    · rw [mapCrewNode_loc E.toFun E.fires_mem E.initLoc_eq,
        mapCrewNode_loc E.toFun E.fires_mem E.initLoc_eq]
      exact fun h ↦ hlne (mapCrewLoc_injective E.inj E.fires_mem h)
    · rw [mapCrewNode_loc E.toFun E.fires_mem E.initLoc_eq,
        mapCrewNode_loc E.toFun E.fires_mem E.initLoc_eq, E.travelTime_eq]
      simpa using hceil
  · exact Or.inr (Or.inl ⟨⟨E.toFun g.1, E.fires_mem g.1 g.2⟩,
      by rw [mapCrewNode_loc E.toFun E.fires_mem E.initLoc_eq, hl1]; rfl,
      by rw [mapCrewNode_loc E.toFun E.fires_mem E.initLoc_eq, hl2]; rfl,
      by simp [hreq], hcan hdep, by simp [ht]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨
      by rw [mapCrewNode_loc E.toFun E.fires_mem E.initLoc_eq, hl1]; rfl,
      by rw [mapCrewNode_loc E.toFun E.fires_mem E.initLoc_eq, hl2]; rfl,
      by simp [hr1], by simp [hr2],
      by rw [mapCrewNode_time, mapCrewNode_time, E.restDur_eq]; exact hdur⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨
      by rw [mapCrewNode_loc E.toFun E.fires_mem E.initLoc_eq, hl1]; rfl,
      by rw [mapCrewNode_loc E.toFun E.fires_mem E.initLoc_eq, hl2]; rfl,
      by simp [hreq], by simp [ht]⟩))

private theorem mapNode_arcCost (E : CrewSpecEmbedding spec₁ spec₂) {n₁ n₂ : CrewNode spec₁}
    (h₁ : (crewDigraph spec₁).Adj n₁ n₂) (h₂ : (crewDigraph spec₂).Adj
      (mapCrewNode E.toFun E.fires_mem n₁) (mapCrewNode E.toFun E.fires_mem n₂)) :
    crewArcCost spec₂ h₂ = crewArcCost spec₁ h₁ := by
  by_cases hl : n₁.loc = n₂.loc
  · have hl' : (mapCrewNode E.toFun E.fires_mem n₁).loc =
        (mapCrewNode E.toFun E.fires_mem n₂).loc := by
      rw [mapCrewNode_loc E.toFun E.fires_mem E.initLoc_eq,
        mapCrewNode_loc E.toFun E.fires_mem E.initLoc_eq, hl]
    cases hn : n₁.loc with
    | none =>
      have hm₁ : (mapCrewNode E.toFun E.fires_mem n₁).loc = none := by
        rw [mapCrewNode_loc E.toFun E.fires_mem E.initLoc_eq, hn]; rfl
      rw [crewArcCost_of_loc_eq_none spec₂ h₂ hm₁ (hl'.symm.trans hm₁),
        crewArcCost_of_loc_eq_none spec₁ h₁ hn (hl.symm.trans hn), mapCrewNode_time,
        mapCrewNode_time, mapCrewNode_rested, mapCrewNode_rested, E.restCost_eq, E.baseCost_eq]
    | some g =>
      have hm₁ : (mapCrewNode E.toFun E.fires_mem n₁).loc =
          some ⟨E.toFun g.1, E.fires_mem g.1 g.2⟩ := by
        rw [mapCrewNode_loc E.toFun E.fires_mem E.initLoc_eq, hn]; rfl
      rw [crewArcCost_of_loc_eq_some spec₂ h₂ hl' hm₁, crewArcCost_of_loc_eq_some spec₁ h₁ hl hn,
        mapCrewNode_time, mapCrewNode_rested, E.workCost_eq]
  · have hl' : (mapCrewNode E.toFun E.fires_mem n₁).loc ≠
        (mapCrewNode E.toFun E.fires_mem n₂).loc := by
      rw [mapCrewNode_loc E.toFun E.fires_mem E.initLoc_eq,
        mapCrewNode_loc E.toFun E.fires_mem E.initLoc_eq]
      exact fun h ↦ hl (mapCrewLoc_injective E.inj E.fires_mem h)
    rw [crewArcCost_of_loc_ne spec₂ h₂ hl', crewArcCost_of_loc_ne spec₁ h₁ hl,
      mapCrewNode_loc E.toFun E.fires_mem E.initLoc_eq,
      mapCrewNode_loc E.toFun E.fires_mem E.initLoc_eq, E.travelCost_eq]

private def mapWalk (E : CrewSpecEmbedding spec₁ spec₂) :
    ∀ {v : CrewNode spec₁}, ArrowWalk (crewDigraph spec₁).AdjHom .start v →
      ArrowWalk (crewDigraph spec₂).AdjHom .start (mapCrewNode E.toFun E.fires_mem v)
  | _, @Quiver.Path.nil _ .(_) _ => .nil CrewNode.start
  | _, @Quiver.Path.cons _ .(_) _ _ _ w e => (E.mapWalk w).cons ⟨E.mapNode_adj e.down⟩

private theorem mapWalk_vertices (E : CrewSpecEmbedding spec₁ spec₂) {v : CrewNode spec₁}
    (w : ArrowWalk (crewDigraph spec₁).AdjHom .start v) :
    (E.mapWalk w).vertices = w.vertices.map (mapCrewNode E.toFun E.fires_mem) := by
  induction w with
  | nil => rfl
  | cons w e ih => simp only [mapWalk, ArrowWalk.vertices_cons, List.map_concat]; rw [ih]

private theorem mapWalk_cost (E : CrewSpecEmbedding spec₁ spec₂) {v : CrewNode spec₁}
    (w : ArrowWalk (crewDigraph spec₁).AdjHom .start v) :
    ((E.mapWalk w).arrows.map (fun a ↦ crewArcCost spec₂ a.2.2.down)).sum =
      (w.arrows.map (fun a ↦ crewArcCost spec₁ a.2.2.down)).sum := by
  induction w with
  | nil =>
    rw [show (E.mapWalk (ArrowWalk.nil CrewNode.start)).arrows = [] from ArrowWalk.arrows_nil _,
      show ArrowWalk.arrows _ = [] from ArrowWalk.arrows_nil _]; rfl
  | cons w e ih =>
    simp only [mapWalk, ArrowWalk.arrows_cons, List.map_append, List.map_cons,
      List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero]
    rw [ih, E.mapNode_arcCost e.down _]

private theorem mapWalk_working_iff (E : CrewSpecEmbedding spec₁ spec₂) {v : CrewNode spec₁}
    (w : ArrowWalk (crewDigraph spec₁).AdjHom .start v) (g₂ : G₂) (t : ℕ) :
    (∃ b ∈ (E.mapWalk w).arrows, IsCrewWorkingArc spec₂ b.1 b.2.1 g₂ t) ↔
      ∃ g₁ : G₁, E.toFun g₁ = g₂ ∧ ∃ a ∈ w.arrows, IsCrewWorkingArc spec₁ a.1 a.2.1 g₁ t := by
  simp_rw [isCrewWorkingArc_iff]
  induction w with
  | nil =>
    rw [show (E.mapWalk (ArrowWalk.nil CrewNode.start)).arrows = [] from ArrowWalk.arrows_nil _,
      show ArrowWalk.arrows _ = [] from ArrowWalk.arrows_nil _]; simp
  | @cons y z w e ih =>
    simp only [mapWalk, ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨b, hb | rfl, hbw⟩
      · obtain ⟨g₁, rfl, a, ha, haw⟩ := ih.mp ⟨b, hb, hbw⟩; exact ⟨g₁, rfl, a, Or.inl ha, haw⟩
      · rcases hbw with ⟨_, ⟨_, hl1, hl2⟩, ht⟩; dsimp only at hl1 hl2 ht
        rw [mapCrewNode_loc E.toFun E.fires_mem E.initLoc_eq] at hl1 hl2
        rw [mapCrewNode_time] at ht
        cases hy : y.loc with
        | none => rw [hy] at hl1; simp [mapCrewLoc] at hl1
        | some gy =>
          rw [hy] at hl1
          simp only [mapCrewLoc, Option.map_some, Option.some.injEq, Subtype.mk.injEq] at hl1
          have hz : z.loc = some gy := by
            cases hz' : z.loc with
            | none => rw [hz'] at hl2; simp [mapCrewLoc] at hl2
            | some gz =>
              rw [hz'] at hl2
              simp only [mapCrewLoc, Option.map_some, Option.some.injEq, Subtype.mk.injEq] at hl2
              exact congrArg some (Subtype.ext (E.inj (hl2.trans hl1.symm)))
          exact ⟨gy.1, hl1, ⟨y, z, e⟩, Or.inr rfl, e.down, ⟨gy.2, hy, hz⟩, ht⟩
    · rintro ⟨g₁, rfl, a, ha | rfl, hadj₁, ⟨hg₁, hl1, hl2⟩, ht⟩
      · obtain ⟨b, hb, hbw⟩ := ih.mpr ⟨g₁, rfl, a, ha, hadj₁, ⟨hg₁, hl1, hl2⟩, ht⟩
        exact ⟨b, Or.inl hb, hbw⟩
      · dsimp only at hadj₁ hl1 hl2 ht
        exact ⟨⟨mapCrewNode E.toFun E.fires_mem y, mapCrewNode E.toFun E.fires_mem z,
          ⟨E.mapNode_adj hadj₁⟩⟩, Or.inr rfl, E.mapNode_adj hadj₁, ⟨E.fires_mem g₁ hg₁,
          by dsimp only; rw [mapCrewNode_loc E.toFun E.fires_mem E.initLoc_eq, hl1]; rfl,
          by dsimp only; rw [mapCrewNode_loc E.toFun E.fires_mem E.initLoc_eq, hl2]; rfl⟩,
          (mapCrewNode_time E.toFun E.fires_mem y).trans ht⟩

private def mapRoute (E : CrewSpecEmbedding spec₁ spec₂) (p : CrewRoute spec₁) : CrewRoute spec₂ :=
  ⟨mapCrewNode E.toFun E.fires_mem p.target,
    (mapCrewNode_time E.toFun E.fires_mem p.target).trans p.target_time, E.mapWalk p.walk⟩

private theorem mapRoute_injective (E : CrewSpecEmbedding spec₁ spec₂) :
    Function.Injective E.mapRoute := by
  intro p₁ p₂ hp
  have hverts : p₁.walk.vertices = p₂.walk.vertices := by
    have hv := congrArg (fun r : CrewRoute spec₂ ↦ r.walk.vertices) hp
    dsimp only [mapRoute] at hv; rw [E.mapWalk_vertices, E.mapWalk_vertices] at hv
    exact List.map_injective_iff.mpr (mapCrewNode_injective E.inj E.fires_mem) hv
  have htarg : p₁.target = p₂.target := by
    have h1 := p₁.walk.vertices_getLast?; have h2 := p₂.walk.vertices_getLast?
    rw [hverts, h2] at h1; exact Option.some.inj h1.symm
  cases p₁ with | mk _ _ _ => cases p₂ with | mk _ _ _ =>
    subst htarg; congr 1; exact ArrowWalk.vertices_injective hverts

private theorem mapRoute_cost (E : CrewSpecEmbedding spec₁ spec₂) (p : CrewRoute spec₁) :
    crewRouteCost (E.mapRoute p) = crewRouteCost p := by
  rw [crewRouteCost_def, crewRouteCost_def]; exact E.mapWalk_cost p.walk

private theorem mapRoute_assign_apply (E : CrewSpecEmbedding spec₁ spec₂)
    (p : CrewRoute spec₁) (g₁ : G₁) (t : ℕ) :
    crewAssign (E.mapRoute p) (E.toFun g₁) t = crewAssign p g₁ t := by
  have hex : (∃ b ∈ (E.mapRoute p).walk.arrows, IsCrewWorkingArc spec₂ b.1 b.2.1 (E.toFun g₁) t) ↔
      ∃ a ∈ p.walk.arrows, IsCrewWorkingArc spec₁ a.1 a.2.1 g₁ t := by
    dsimp only [mapRoute]; rw [E.mapWalk_working_iff]
    exact ⟨fun ⟨_, hg₁', a, ha, haw⟩ ↦ E.inj hg₁' ▸ ⟨a, ha, haw⟩,
      fun ⟨a, ha, haw⟩ ↦ ⟨g₁, rfl, a, ha, haw⟩⟩
  by_cases h : ∃ a ∈ p.walk.arrows, IsCrewWorkingArc spec₁ a.1 a.2.1 g₁ t
  · rw [crewAssign_eq_one_iff.mpr h, crewAssign_eq_one_iff.mpr (hex.mpr h)]
  · rw [crewAssign_eq_zero_iff.mpr h, crewAssign_eq_zero_iff.mpr (fun hb ↦ h (hex.mp hb))]

private theorem mapRoute_assign_not_mem_range (E : CrewSpecEmbedding spec₁ spec₂)
    (p : CrewRoute spec₁) {g₂ : G₂} (hg₂ : g₂ ∉ Set.range E.toFun) (t : ℕ) :
    crewAssign (E.mapRoute p) g₂ t = 0 := by
  rw [crewAssign_eq_zero_iff]; dsimp only [mapRoute]; rw [E.mapWalk_working_iff]
  rintro ⟨g₁, hg₁, _⟩; exact hg₂ ⟨g₁, hg₁⟩

end CrewSpecEmbedding

private noncomputable def extendByZero {α β : Type*} [Fintype α]
    (f : α → β) (x : α → ℝ) (b : β) : ℝ := by
  classical exact ∑ a : α, if f a = b then x a else 0
private theorem extendByZero_nonneg {α β : Type*} [Fintype α]
    (f : α → β) {x : α → ℝ} (hx : ∀ a, 0 ≤ x a) (b : β) : 0 ≤ extendByZero f x b := by
  classical exact Finset.sum_nonneg fun a _ ↦ by split_ifs <;> [exact hx a; exact le_rfl]
private theorem extendByZero_zero_or_one {α β : Type*} [Fintype α] {f : α → β}
    (hf : Function.Injective f) {x : α → ℝ} (hx : ∀ a, x a = 0 ∨ x a = 1) (b : β) :
    extendByZero f x b = 0 ∨ extendByZero f x b = 1 := by
  classical
  by_cases hex : ∃ a₀ : α, f a₀ = b
  · obtain ⟨a₀, rfl⟩ := hex
    have heq : extendByZero f x (f a₀) = x a₀ := by
      rw [extendByZero, Finset.sum_eq_single a₀]
      · simp
      · intro a _ ha; split_ifs with h <;> [exact absurd (hf h) ha; rfl]
      · intro ha; exact absurd (Finset.mem_univ a₀) ha
    rw [heq]; exact hx a₀
  · push Not at hex; left; rw [extendByZero]
    exact Finset.sum_eq_zero fun a _ ↦ by split_ifs with h <;> [exact absurd h (hex a); rfl]
private theorem sum_mul_extendByZero {α β : Type*} [Fintype α] [Fintype β]
    (f : α → β) (w : β → ℝ) (x : α → ℝ) :
    (∑ b : β, w b * extendByZero f x b) = ∑ a : α, w (f a) * x a := by
  classical
  simp_rw [extendByZero, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have h : ∀ b : β, w b * (if f a = b then x a else 0) =
      if b = f a then w (f a) * x a else 0 := fun b ↦ by
    by_cases hb : b = f a
    · subst hb; simp
    · split_ifs with h' <;> [exact absurd h'.symm hb; simp]
  simp_rw [h, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
private theorem sum_mul_extendByZero_eq {α β : Type*} [Fintype α] [Fintype β]
    (f : α → β) (w : β → ℝ) (u : α → ℝ) (x : α → ℝ) (hw : ∀ a, w (f a) = u a) :
    (∑ b : β, w b * extendByZero f x b) = ∑ a : α, u a * x a := by
  rw [sum_mul_extendByZero]; exact Finset.sum_congr rfl fun a _ ↦ by rw [hw a]
private theorem sum_mul_extendByZero_zero {α β : Type*} [Fintype α] [Fintype β]
    (f : α → β) (w : β → ℝ) (x : α → ℝ) (hw : ∀ a, w (f a) = 0) :
    (∑ b : β, w b * extendByZero f x b) = 0 := by
  rw [sum_mul_extendByZero]; exact Finset.sum_eq_zero fun a _ ↦ by simp [hw a]
private theorem sum_extendByZero {α β : Type*} [Fintype α] [Fintype β]
    (f : α → β) (x : α → ℝ) : (∑ b : β, extendByZero f x b) = ∑ a : α, x a := by
  simpa using sum_mul_extendByZero f (fun _ ↦ 1) x

private def liftFireNode {T J : ℕ} (spec : FireSpec T J) (J' : ℕ) :
    FireNode spec → FireNode (liftFireSpecBudget spec J')
  | .start => .start
  | .later s t => .later s t
private theorem liftFireNode_injective {T J : ℕ} (spec : FireSpec T J) (J' : ℕ) :
    Function.Injective (liftFireNode spec J') := by
  intro n₁ n₂ h
  cases n₁ with
  | start => cases n₂ <;> simp only [liftFireNode, reduceCtorEq] at h ⊢
  | later s₁ t₁ =>
    cases n₂ with
    | start => simp only [liftFireNode, reduceCtorEq] at h
    | later s₂ t₂ =>
      injection h with hs ht; subst ht
      exact congrArg (fun s ↦ FireNode.later s t₁) (Subtype.ext (Subtype.mk.inj hs))
@[simp] private theorem liftFireNode_state {T J : ℕ} (spec : FireSpec T J) (J' : ℕ)
    (n : FireNode spec) : (liftFireNode spec J' n).state = n.state := by
  cases n with
  | start => exact liftFireSpecBudget_initState spec J'
  | later _ _ => rfl
@[simp] private theorem liftFireNode_time {T J : ℕ} (spec : FireSpec T J) (J' : ℕ)
    (n : FireNode spec) : (liftFireNode spec J' n).time = n.time := by
  cases n with
  | start => rw [show liftFireNode spec J' .start = .start from rfl]; rfl
  | later _ _ => rfl
private theorem liftFireNode_adj {T J : ℕ} (spec : FireSpec T J) {J' : ℕ} (hJ : J ≤ J')
    {n₁ n₂ : FireNode spec} (h : (fireDigraph spec).Adj n₁ n₂) :
    (fireDigraph (liftFireSpecBudget spec J')).Adj
      (liftFireNode spec J' n₁) (liftFireNode spec J' n₂) := by
  rcases h with ⟨ht, x, hxJ, hceil⟩; exact ⟨by simp [ht], x, hxJ.trans hJ, by simpa using hceil⟩
private theorem liftFireNode_reqCrews {T J : ℕ} (spec : FireSpec T J) {J' : ℕ}
    {n₁ n₂ : FireNode spec} (h₁ : (fireDigraph spec).Adj n₁ n₂)
    (h₂ : (fireDigraph (liftFireSpecBudget spec J')).Adj
      (liftFireNode spec J' n₁) (liftFireNode spec J' n₂)) :
    fireArcReqCrews h₂ = fireArcReqCrews h₁ := by
  have hs₁ := fireArcReqCrews_spec h₁; have hs₂ := fireArcReqCrews_spec h₂
  exact le_antisymm (hs₂.2.2 _ (by simpa using hs₁.2.1)) (hs₁.2.2 _ (by simpa using hs₂.2.1))
private theorem liftFireNode_arcCost {T J : ℕ} (spec : FireSpec T J) {J' : ℕ}
    {n₁ n₂ : FireNode spec} (h₁ : (fireDigraph spec).Adj n₁ n₂)
    (h₂ : (fireDigraph (liftFireSpecBudget spec J')).Adj
      (liftFireNode spec J' n₁) (liftFireNode spec J' n₂)) :
    fireArcCost h₂ = fireArcCost h₁ := by
  rw [fireArcCost_def, fireArcCost_def, liftFireNode_time, liftFireNode_state,
    liftFireNode_state, liftFireNode_reqCrews spec h₁ h₂, liftFireSpecBudget_stageCost,
    liftFireSpecBudget_terminalCost]
private def liftFireWalk {T J : ℕ} (spec : FireSpec T J) {J' : ℕ} (hJ : J ≤ J') :
    ∀ {v : FireNode spec}, ArrowWalk (fireDigraph spec).AdjHom .start v →
      ArrowWalk (fireDigraph (liftFireSpecBudget spec J')).AdjHom .start (liftFireNode spec J' v)
  | _, @Quiver.Path.nil _ .(_) _ => .nil FireNode.start
  | _, @Quiver.Path.cons _ .(_) _ _ _ w e =>
    (liftFireWalk spec hJ w).cons ⟨liftFireNode_adj spec hJ e.down⟩
private theorem liftFireWalk_vertices {T J : ℕ} (spec : FireSpec T J) {J' : ℕ} (hJ : J ≤ J')
    {v : FireNode spec} (w : ArrowWalk (fireDigraph spec).AdjHom .start v) :
    (liftFireWalk spec hJ w).vertices = w.vertices.map (liftFireNode spec J') := by
  induction w with
  | nil => rfl
  | cons w e ih => simp only [liftFireWalk, ArrowWalk.vertices_cons, List.map_concat]; rw [ih]
private theorem liftFireWalk_cost {T J : ℕ} (spec : FireSpec T J) {J' : ℕ} (hJ : J ≤ J')
    {v : FireNode spec} (w : ArrowWalk (fireDigraph spec).AdjHom .start v) :
    ((liftFireWalk spec hJ w).arrows.map (fun a ↦ fireArcCost a.2.2.down)).sum =
      (w.arrows.map (fun a ↦ fireArcCost a.2.2.down)).sum := by
  induction w with
  | nil =>
    rw [show (liftFireWalk spec hJ (ArrowWalk.nil FireNode.start)).arrows = [] from
        ArrowWalk.arrows_nil _, show ArrowWalk.arrows _ = [] from ArrowWalk.arrows_nil _]; rfl
  | cons w e ih =>
    simp only [liftFireWalk, ArrowWalk.arrows_cons, List.map_append, List.map_cons,
      List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero]
    rw [ih, liftFireNode_arcCost spec e.down _]
private theorem liftFireWalk_demand {T J : ℕ} (spec : FireSpec T J) {J' : ℕ} (hJ : J ≤ J')
    {v : FireNode spec} (w : ArrowWalk (fireDigraph spec).AdjHom .start v) (t : ℕ) :
    (((liftFireWalk spec hJ w).arrows.filter (fun a ↦ a.1.time = t)).map
        (fun a ↦ fireArcReqCrews a.2.2.down)).sum =
      ((w.arrows.filter (fun a ↦ a.1.time = t)).map (fun a ↦ fireArcReqCrews a.2.2.down)).sum := by
  induction w with
  | nil =>
    rw [show (liftFireWalk spec hJ (ArrowWalk.nil FireNode.start)).arrows = [] from
        ArrowWalk.arrows_nil _, show ArrowWalk.arrows _ = [] from ArrowWalk.arrows_nil _]; rfl
  | @cons y z w e ih =>
    simp only [liftFireWalk, ArrowWalk.arrows_cons, List.filter_append, List.map_append,
      List.sum_append]; rw [ih]; congr 1
    by_cases ht : y.time = t
    · simp [ht, liftFireNode_reqCrews spec e.down _]
    · simp [ht]
private def liftFirePlan {T J : ℕ} (spec : FireSpec T J) {J' : ℕ} (hJ : J ≤ J')
    (q : FirePlan spec) : FirePlan (liftFireSpecBudget spec J') :=
  ⟨liftFireNode spec J' q.target,
    (liftFireNode_time spec J' q.target).trans q.target_time, liftFireWalk spec hJ q.walk⟩
private theorem liftFirePlan_injective {T J : ℕ} (spec : FireSpec T J) {J' : ℕ} (hJ : J ≤ J') :
    Function.Injective (liftFirePlan spec hJ) := by
  intro q₁ q₂ hq
  have hverts : q₁.walk.vertices = q₂.walk.vertices := by
    have hv := congrArg (fun r : FirePlan (liftFireSpecBudget spec J') ↦ r.walk.vertices) hq
    dsimp only [liftFirePlan] at hv; rw [liftFireWalk_vertices, liftFireWalk_vertices] at hv
    exact List.map_injective_iff.mpr (liftFireNode_injective spec J') hv
  have htarg : q₁.target = q₂.target := by
    have h1 := q₁.walk.vertices_getLast?; have h2 := q₂.walk.vertices_getLast?
    rw [hverts, h2] at h1; exact Option.some.inj h1.symm
  cases q₁ with | mk _ _ _ => cases q₂ with | mk _ _ _ =>
    subst htarg; congr 1; exact ArrowWalk.vertices_injective hverts
private theorem liftFirePlan_cost {T J : ℕ} (spec : FireSpec T J) {J' : ℕ} (hJ : J ≤ J')
    (q : FirePlan spec) : firePlanCost (liftFirePlan spec hJ q) = firePlanCost q := by
  rw [firePlanCost_def, firePlanCost_def]; exact liftFireWalk_cost spec hJ q.walk
private theorem liftFirePlan_demand {T J : ℕ} (spec : FireSpec T J) {J' : ℕ} (hJ : J ≤ J')
    (q : FirePlan spec) (t : ℕ) : fireDemand (liftFirePlan spec hJ q) t = fireDemand q t := by
  rw [fireDemand_def, fireDemand_def]; exact liftFireWalk_demand spec hJ q.walk t

private def castCrewRoute {T : ℕ} {G : Type*} {spec₁ spec₂ : CrewSpec T G}
    (h : spec₁ = spec₂) : CrewRoute spec₁ ≃ CrewRoute spec₂ := by subst h; exact Equiv.refl _
private theorem castCrewRoute_cost {T : ℕ} {G : Type*} {spec₁ spec₂ : CrewSpec T G}
    (h : spec₁ = spec₂) (p : CrewRoute spec₁) :
    crewRouteCost (castCrewRoute h p) = crewRouteCost p := by subst h; rfl
private theorem castCrewRoute_assign {T : ℕ} {G : Type*} {spec₁ spec₂ : CrewSpec T G}
    (h : spec₁ = spec₂) (p : CrewRoute spec₁) (g : G) (t : ℕ) :
    crewAssign (castCrewRoute h p) g t = crewAssign p g t := by subst h; rfl
private theorem mapCrewSpec_map_symm {T : ℕ} {G₁ G₂ : Type*} (spec : CrewSpec T G₁)
    (φ : G₁ → G₂) (hinj : Function.Injective φ) (l : CrewLoc spec) :
    (mapCrewLoc (spec₂ := mapCrewSpec spec φ hinj) φ
      (fun _ hg ↦ Finset.mem_map_of_mem ⟨φ, hinj⟩ hg) l).map
      (fireSubEquivOfInj spec.fires φ hinj).symm = l := by
  cases l with
  | none => rfl
  | some g => exact congrArg some ((fireSubEquivOfInj spec.fires φ hinj).left_inv g)
private noncomputable def mapCrewSpecEmbedding {T : ℕ} {G₁ G₂ : Type*}
    (spec : CrewSpec T G₁) (φ : G₁ → G₂) (hinj : Function.Injective φ) :
    CrewSpecEmbedding spec (mapCrewSpec spec φ hinj) where
  toFun := φ; inj := hinj
  fires_mem := fun _ hg ↦ Finset.mem_map_of_mem ⟨φ, hinj⟩ hg
  initLoc_eq := by
    cases h : spec.initLoc <;>
      simp only [mapCrewSpec, mapCrewLoc, h, Option.map_none, Option.map_some]
    rfl
  travelTime_eq l₁ l₂ := by
    change spec.travelTime _ _ = spec.travelTime l₁ l₂
    rw [mapCrewSpec_map_symm, mapCrewSpec_map_symm]
  travelCost_eq l₁ l₂ := by
    change spec.travelCost _ _ = spec.travelCost l₁ l₂
    rw [mapCrewSpec_map_symm, mapCrewSpec_map_symm]
  workCost_eq g t r :=
    congrArg (fun x ↦ spec.workCost x t r) ((fireSubEquivOfInj spec.fires φ hinj).left_inv g)
  baseCost_eq := rfl; restCost_eq := rfl; lastRest_eq := rfl; restFreq_eq := rfl; restDur_eq := rfl
private noncomputable def castMapCrewRoute {T : ℕ} {G₁ G₂ : Type*}
    (spec : CrewSpec T G₁) {spec' : CrewSpec T G₂} (φ : G₁ → G₂) (hinj : Function.Injective φ)
    (h : spec' = mapCrewSpec spec φ hinj) (p : CrewRoute spec) : CrewRoute spec' :=
  castCrewRoute h.symm ((mapCrewSpecEmbedding spec φ hinj).mapRoute p)
private theorem castMapCrewRoute_injective {T : ℕ} {G₁ G₂ : Type*}
    (spec : CrewSpec T G₁) {spec' : CrewSpec T G₂} (φ : G₁ → G₂) (hinj : Function.Injective φ)
    (h : spec' = mapCrewSpec spec φ hinj) :
    Function.Injective (castMapCrewRoute spec φ hinj h) := fun _ _ hp ↦
  (mapCrewSpecEmbedding spec φ hinj).mapRoute_injective ((castCrewRoute _).injective hp)
private theorem castMapCrewRoute_cost {T : ℕ} {G₁ G₂ : Type*}
    (spec : CrewSpec T G₁) {spec' : CrewSpec T G₂} (φ : G₁ → G₂) (hinj : Function.Injective φ)
    (h : spec' = mapCrewSpec spec φ hinj) (p : CrewRoute spec) :
    crewRouteCost (castMapCrewRoute spec φ hinj h p) = crewRouteCost p :=
  (castCrewRoute_cost _ _).trans ((mapCrewSpecEmbedding spec φ hinj).mapRoute_cost p)
private theorem castMapCrewRoute_assign_apply {T : ℕ} {G₁ G₂ : Type*}
    (spec : CrewSpec T G₁) {spec' : CrewSpec T G₂} (φ : G₁ → G₂) (hinj : Function.Injective φ)
    (h : spec' = mapCrewSpec spec φ hinj) (p : CrewRoute spec) (g₁ : G₁) (t : ℕ) :
    crewAssign (castMapCrewRoute spec φ hinj h p) (φ g₁) t = crewAssign p g₁ t :=
  (castCrewRoute_assign _ _ _ _).trans
    ((mapCrewSpecEmbedding spec φ hinj).mapRoute_assign_apply p g₁ t)
private theorem castMapCrewRoute_assign_zero {T : ℕ} {G₁ G₂ : Type*}
    (spec : CrewSpec T G₁) {spec' : CrewSpec T G₂} (φ : G₁ → G₂) (hinj : Function.Injective φ)
    (h : spec' = mapCrewSpec spec φ hinj) (p : CrewRoute spec) {g₂ : G₂}
    (hg₂ : g₂ ∉ Set.range φ) (t : ℕ) :
    crewAssign (castMapCrewRoute spec φ hinj h p) g₂ t = 0 :=
  (castCrewRoute_assign _ _ _ _).trans
    ((mapCrewSpecEmbedding spec φ hinj).mapRoute_assign_not_mem_range p hg₂ t)

private noncomputable def poolCrewRouteLeft {T J₁ J₂ : ℕ} {G₁ G₂ : Type*}
    (crews₁ : Fin J₁ → CrewSpec T G₁) (crews₂ : Fin J₂ → CrewSpec T G₂) (j₁ : Fin J₁) :
    CrewRoute (crews₁ j₁) → CrewRoute (poolCrews crews₁ crews₂ (Fin.castAdd J₂ j₁)) :=
  castMapCrewRoute (crews₁ j₁) Sum.inl Sum.inl_injective (poolCrews_castAdd crews₁ crews₂ j₁)
private noncomputable def poolCrewRouteRight {T J₁ J₂ : ℕ} {G₁ G₂ : Type*}
    (crews₁ : Fin J₁ → CrewSpec T G₁) (crews₂ : Fin J₂ → CrewSpec T G₂) (j₂ : Fin J₂) :
    CrewRoute (crews₂ j₂) → CrewRoute (poolCrews crews₁ crews₂ (Fin.natAdd J₁ j₂)) :=
  castMapCrewRoute (crews₂ j₂) Sum.inr Sum.inr_injective (poolCrews_natAdd crews₁ crews₂ j₂)
private noncomputable def poolCrewRightAux {T J₁ J₂ : ℕ} {G₁ G₂ : Type*}
    (crews₁ : Fin J₁ → CrewSpec T G₁) (crews₂ : Fin J₂ → CrewSpec T G₂)
    (z₂ : ∀ j₂ : Fin J₂, CrewRoute (crews₂ j₂) → ℝ)
    (j : Fin (J₁ + J₂)) (j₂' : Fin J₂) (hj : j = Fin.natAdd J₁ j₂') :
    CrewRoute (poolCrews crews₁ crews₂ j) → ℝ :=
  fun p ↦ extendByZero (poolCrewRouteRight crews₁ crews₂ j₂') (z₂ j₂')
    (castCrewRoute (congrArg (poolCrews crews₁ crews₂) hj) p)
private theorem poolCrewRightAux_natAdd {T J₁ J₂ : ℕ} {G₁ G₂ : Type*}
    (crews₁ : Fin J₁ → CrewSpec T G₁) (crews₂ : Fin J₂ → CrewSpec T G₂)
    (z₂ : ∀ j₂ : Fin J₂, CrewRoute (crews₂ j₂) → ℝ)
    (j₂ j₂' : Fin J₂) (h : j₂' = j₂) (hj : Fin.natAdd J₁ j₂ = Fin.natAdd J₁ j₂') :
    poolCrewRightAux crews₁ crews₂ z₂ (Fin.natAdd J₁ j₂) j₂' hj =
      extendByZero (poolCrewRouteRight crews₁ crews₂ j₂) (z₂ j₂) := by subst h; rfl

/-- Lift regional crew route variables `z₁` and `z₂` into the pooled problem on
`Fin (J₁ + J₂)`. -/
noncomputable def poolCrewLP {T J₁ J₂ : ℕ} {G₁ G₂ : Type*}
    (crews₁ : Fin J₁ → CrewSpec T G₁) (crews₂ : Fin J₂ → CrewSpec T G₂)
    (z₁ : ∀ j₁ : Fin J₁, CrewRoute (crews₁ j₁) → ℝ)
    (z₂ : ∀ j₂ : Fin J₂, CrewRoute (crews₂ j₂) → ℝ)
    (j : Fin (J₁ + J₂)) : CrewRoute (poolCrews crews₁ crews₂ j) → ℝ :=
  if h : (j : ℕ) < J₁ then
    fun p ↦ extendByZero (poolCrewRouteLeft crews₁ crews₂ ⟨j, h⟩) (z₁ ⟨j, h⟩)
      (castCrewRoute (congrArg (poolCrews crews₁ crews₂) (Fin.ext rfl)) p)
  else poolCrewRightAux crews₁ crews₂ z₂ j ⟨j - J₁, by omega⟩
    (Fin.ext (by simp only [Fin.val_natAdd]; omega))

private def poolFirePlanLeft {T J₁ J₂ : ℕ} {G₁ G₂ : Type*}
    (fires₁ : G₁ → FireSpec T J₁) (fires₂ : G₂ → FireSpec T J₂) (g₁ : G₁) :
    FirePlan (fires₁ g₁) → FirePlan (poolFires fires₁ fires₂ (.inl g₁)) :=
  liftFirePlan (fires₁ g₁) (Nat.le_add_right J₁ J₂)
private def poolFirePlanRight {T J₁ J₂ : ℕ} {G₁ G₂ : Type*}
    (fires₁ : G₁ → FireSpec T J₁) (fires₂ : G₂ → FireSpec T J₂) (g₂ : G₂) :
    FirePlan (fires₂ g₂) → FirePlan (poolFires fires₁ fires₂ (.inr g₂)) :=
  liftFirePlan (fires₂ g₂) (Nat.le_add_left J₂ J₁)

/-- Lift regional fire plan variables `y₁` and `y₂` into the pooled problem on `G₁ ⊕ G₂`. -/
noncomputable def poolFireLP {T J₁ J₂ : ℕ} {G₁ G₂ : Type*}
    (fires₁ : G₁ → FireSpec T J₁) (fires₂ : G₂ → FireSpec T J₂)
    (y₁ : ∀ g₁ : G₁, FirePlan (fires₁ g₁) → ℝ) (y₂ : ∀ g₂ : G₂, FirePlan (fires₂ g₂) → ℝ) :
    ∀ g : G₁ ⊕ G₂, FirePlan (poolFires fires₁ fires₂ g) → ℝ
  | .inl g₁ => extendByZero (poolFirePlanLeft fires₁ fires₂ g₁) (y₁ g₁)
  | .inr g₂ => extendByZero (poolFirePlanRight fires₁ fires₂ g₂) (y₂ g₂)

@[simp] private theorem poolCrewLP_castAdd {T J₁ J₂ : ℕ} {G₁ G₂ : Type*}
    (crews₁ : Fin J₁ → CrewSpec T G₁) (crews₂ : Fin J₂ → CrewSpec T G₂)
    (z₁ : ∀ j₁ : Fin J₁, CrewRoute (crews₁ j₁) → ℝ)
    (z₂ : ∀ j₂ : Fin J₂, CrewRoute (crews₂ j₂) → ℝ) (j₁ : Fin J₁) :
    poolCrewLP crews₁ crews₂ z₁ z₂ (Fin.castAdd J₂ j₁) =
      extendByZero (poolCrewRouteLeft crews₁ crews₂ j₁) (z₁ j₁) := by
  simp only [poolCrewLP, Fin.val_castAdd]; split_ifs with h <;> [rfl; exact absurd j₁.isLt h]
@[simp] private theorem poolCrewLP_natAdd {T J₁ J₂ : ℕ} {G₁ G₂ : Type*}
    (crews₁ : Fin J₁ → CrewSpec T G₁) (crews₂ : Fin J₂ → CrewSpec T G₂)
    (z₁ : ∀ j₁ : Fin J₁, CrewRoute (crews₁ j₁) → ℝ)
    (z₂ : ∀ j₂ : Fin J₂, CrewRoute (crews₂ j₂) → ℝ) (j₂ : Fin J₂) :
    poolCrewLP crews₁ crews₂ z₁ z₂ (Fin.natAdd J₁ j₂) =
      extendByZero (poolCrewRouteRight crews₁ crews₂ j₂) (z₂ j₂) := by
  simp only [poolCrewLP, Fin.val_natAdd]; split_ifs with h
  · omega
  · exact poolCrewRightAux_natAdd crews₁ crews₂ z₂ j₂ _ (Fin.ext (by dsimp only; omega)) _

/-- Pooling two regional solutions sums their objective values. -/
theorem setPartitionObj_pool {T J₁ J₂ : ℕ} {G₁ G₂ : Type*} [Fintype G₁] [Fintype G₂]
    (crews₁ : Fin J₁ → CrewSpec T G₁) (fires₁ : G₁ → FireSpec T J₁)
    (crews₂ : Fin J₂ → CrewSpec T G₂) (fires₂ : G₂ → FireSpec T J₂)
    (z₁ : ∀ j₁ : Fin J₁, CrewRoute (crews₁ j₁) → ℝ) (y₁ : ∀ g₁ : G₁, FirePlan (fires₁ g₁) → ℝ)
    (z₂ : ∀ j₂ : Fin J₂, CrewRoute (crews₂ j₂) → ℝ) (y₂ : ∀ g₂ : G₂, FirePlan (fires₂ g₂) → ℝ) :
    setPartitionObj (poolCrews crews₁ crews₂) (poolFires fires₁ fires₂)
      (poolCrewLP crews₁ crews₂ z₁ z₂) (poolFireLP fires₁ fires₂ y₁ y₂) =
      setPartitionObj crews₁ fires₁ z₁ y₁ + setPartitionObj crews₂ fires₂ z₂ y₂ := by
  rw [setPartitionObj_def, setPartitionObj_def, setPartitionObj_def,
    Fin.sum_univ_add, Fintype.sum_sum_type]
  have hc1 : (∑ j₁ : Fin J₁, ∑ p, crewRouteCost p *
      poolCrewLP crews₁ crews₂ z₁ z₂ (Fin.castAdd J₂ j₁) p) =
      ∑ j₁ : Fin J₁, ∑ p, crewRouteCost p * z₁ j₁ p := Finset.sum_congr rfl fun j₁ _ ↦ by
    rw [poolCrewLP_castAdd]; exact sum_mul_extendByZero_eq _ _ _ (z₁ j₁)
      (castMapCrewRoute_cost (crews₁ j₁) Sum.inl Sum.inl_injective _)
  have hc2 : (∑ j₂ : Fin J₂, ∑ p, crewRouteCost p *
      poolCrewLP crews₁ crews₂ z₁ z₂ (Fin.natAdd J₁ j₂) p) =
      ∑ j₂ : Fin J₂, ∑ p, crewRouteCost p * z₂ j₂ p := Finset.sum_congr rfl fun j₂ _ ↦ by
    rw [poolCrewLP_natAdd]; exact sum_mul_extendByZero_eq _ _ _ (z₂ j₂)
      (castMapCrewRoute_cost (crews₂ j₂) Sum.inr Sum.inr_injective _)
  have hf1 : (∑ g₁ : G₁, ∑ q, firePlanCost q * poolFireLP fires₁ fires₂ y₁ y₂ (.inl g₁) q) =
      ∑ g₁ : G₁, ∑ q, firePlanCost q * y₁ g₁ q := Finset.sum_congr rfl fun g₁ _ ↦
    sum_mul_extendByZero_eq (poolFirePlanLeft fires₁ fires₂ g₁) _ _ (y₁ g₁)
      (liftFirePlan_cost (fires₁ g₁) _)
  have hf2 : (∑ g₂ : G₂, ∑ q, firePlanCost q * poolFireLP fires₁ fires₂ y₁ y₂ (.inr g₂) q) =
      ∑ g₂ : G₂, ∑ q, firePlanCost q * y₂ g₂ q := Finset.sum_congr rfl fun g₂ _ ↦
    sum_mul_extendByZero_eq (poolFirePlanRight fires₁ fires₂ g₂) _ _ (y₂ g₂)
      (liftFirePlan_cost (fires₂ g₂) _)
  rw [hc1, hc2, hf1, hf2]; ring

/-- Two-region pooling preserves set-partitioning LP feasibility. -/
theorem isSetPartitionLPFeasible_pool {T J₁ J₂ : ℕ} {G₁ G₂ : Type*}
    {crews₁ : Fin J₁ → CrewSpec T G₁} {fires₁ : G₁ → FireSpec T J₁}
    {crews₂ : Fin J₂ → CrewSpec T G₂} {fires₂ : G₂ → FireSpec T J₂}
    {z₁ : ∀ j₁ : Fin J₁, CrewRoute (crews₁ j₁) → ℝ} {y₁ : ∀ g₁ : G₁, FirePlan (fires₁ g₁) → ℝ}
    {z₂ : ∀ j₂ : Fin J₂, CrewRoute (crews₂ j₂) → ℝ} {y₂ : ∀ g₂ : G₂, FirePlan (fires₂ g₂) → ℝ}
    (h₁ : IsSetPartitionLPFeasible crews₁ fires₁ z₁ y₁)
    (h₂ : IsSetPartitionLPFeasible crews₂ fires₂ z₂ y₂) :
    IsSetPartitionLPFeasible (poolCrews crews₁ crews₂) (poolFires fires₁ fires₂)
      (poolCrewLP crews₁ crews₂ z₁ z₂) (poolFireLP fires₁ fires₂ y₁ y₂) := by
  rw [isSetPartitionLPFeasible_def] at h₁ h₂ ⊢
  rcases h₁ with ⟨hy₁_sum, hz₁_sum, hlink₁, hz₁0, hy₁0⟩
  rcases h₂ with ⟨hy₂_sum, hz₂_sum, hlink₂, hz₂0, hy₂0⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro (g₁ | g₂) <;> dsimp only [poolFireLP] <;> rw [sum_extendByZero]
    · exact hy₁_sum g₁
    · exact hy₂_sum g₂
  · intro j; refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j
    · rw [poolCrewLP_castAdd, sum_extendByZero]; exact hz₁_sum j₁
    · rw [poolCrewLP_natAdd, sum_extendByZero]; exact hz₂_sum j₂
  · rintro (g₁ | g₂) t ht1 htT
    · dsimp only [poolFireLP]
      rw [sum_mul_extendByZero_eq (poolFirePlanLeft fires₁ fires₂ g₁) _ _ (y₁ g₁)
          (fun q ↦ congrArg Nat.cast (liftFirePlan_demand (fires₁ g₁) _ q t)), Fin.sum_univ_add]
      have hl : (∑ j₁ : Fin J₁, ∑ p, (crewAssign p (.inl g₁) t : ℝ) *
          poolCrewLP crews₁ crews₂ z₁ z₂ (Fin.castAdd J₂ j₁) p) =
          ∑ j₁ : Fin J₁, ∑ p, (crewAssign p g₁ t : ℝ) * z₁ j₁ p :=
        Finset.sum_congr rfl fun j₁ _ ↦ by
          rw [poolCrewLP_castAdd]; exact sum_mul_extendByZero_eq _ _ _ (z₁ j₁) fun p ↦
            congrArg Nat.cast
              (castMapCrewRoute_assign_apply (crews₁ j₁) Sum.inl Sum.inl_injective _ p g₁ t)
      have hr : (∑ j₂ : Fin J₂, ∑ p, (crewAssign p (.inl g₁) t : ℝ) *
          poolCrewLP crews₁ crews₂ z₁ z₂ (Fin.natAdd J₁ j₂) p) = 0 :=
        Finset.sum_eq_zero fun j₂ _ ↦ by
          rw [poolCrewLP_natAdd]; dsimp only [poolCrewRouteRight]
          exact sum_mul_extendByZero_zero _ _ (z₂ j₂) fun p ↦ Nat.cast_eq_zero.mpr
            (castMapCrewRoute_assign_zero (crews₂ j₂) Sum.inr Sum.inr_injective _ p
              (g₂ := .inl g₁) (by rintro ⟨_, ⟨⟩⟩) t)
      rw [hl, hr, add_zero]; exact hlink₁ g₁ t ht1 htT
    · dsimp only [poolFireLP]
      rw [sum_mul_extendByZero_eq (poolFirePlanRight fires₁ fires₂ g₂) _ _ (y₂ g₂)
          (fun q ↦ congrArg Nat.cast (liftFirePlan_demand (fires₂ g₂) _ q t)), Fin.sum_univ_add]
      have hl : (∑ j₁ : Fin J₁, ∑ p, (crewAssign p (.inr g₂) t : ℝ) *
          poolCrewLP crews₁ crews₂ z₁ z₂ (Fin.castAdd J₂ j₁) p) = 0 :=
        Finset.sum_eq_zero fun j₁ _ ↦ by
          rw [poolCrewLP_castAdd]; dsimp only [poolCrewRouteLeft]
          exact sum_mul_extendByZero_zero _ _ (z₁ j₁) fun p ↦ Nat.cast_eq_zero.mpr
            (castMapCrewRoute_assign_zero (crews₁ j₁) Sum.inl Sum.inl_injective _ p
              (g₂ := .inr g₂) (by rintro ⟨_, ⟨⟩⟩) t)
      have hr : (∑ j₂ : Fin J₂, ∑ p, (crewAssign p (.inr g₂) t : ℝ) *
          poolCrewLP crews₁ crews₂ z₁ z₂ (Fin.natAdd J₁ j₂) p) =
          ∑ j₂ : Fin J₂, ∑ p, (crewAssign p g₂ t : ℝ) * z₂ j₂ p :=
        Finset.sum_congr rfl fun j₂ _ ↦ by
          rw [poolCrewLP_natAdd]; exact sum_mul_extendByZero_eq _ _ _ (z₂ j₂) fun p ↦
            congrArg Nat.cast
              (castMapCrewRoute_assign_apply (crews₂ j₂) Sum.inr Sum.inr_injective _ p g₂ t)
      rw [hl, hr, zero_add]; exact hlink₂ g₂ t ht1 htT
  · intro j; refine Fin.addCases (fun j₁ p ↦ ?_) (fun j₂ p ↦ ?_) j
    · rw [poolCrewLP_castAdd]; exact extendByZero_nonneg _ (hz₁0 j₁) p
    · rw [poolCrewLP_natAdd]; exact extendByZero_nonneg _ (hz₂0 j₂) p
  · rintro (g₁ | g₂) q
    · exact extendByZero_nonneg _ (hy₁0 g₁) q
    · exact extendByZero_nonneg _ (hy₂0 g₂) q

/-- Two-region pooling preserves set-partitioning `{0, 1}` IP feasibility. -/
theorem isSetPartitionIPFeasible_pool {T J₁ J₂ : ℕ} {G₁ G₂ : Type*}
    {crews₁ : Fin J₁ → CrewSpec T G₁} {fires₁ : G₁ → FireSpec T J₁}
    {crews₂ : Fin J₂ → CrewSpec T G₂} {fires₂ : G₂ → FireSpec T J₂}
    {z₁ : ∀ j₁ : Fin J₁, CrewRoute (crews₁ j₁) → ℝ} {y₁ : ∀ g₁ : G₁, FirePlan (fires₁ g₁) → ℝ}
    {z₂ : ∀ j₂ : Fin J₂, CrewRoute (crews₂ j₂) → ℝ} {y₂ : ∀ g₂ : G₂, FirePlan (fires₂ g₂) → ℝ}
    (h₁ : IsSetPartitionIPFeasible crews₁ fires₁ z₁ y₁)
    (h₂ : IsSetPartitionIPFeasible crews₂ fires₂ z₂ y₂) :
    IsSetPartitionIPFeasible (poolCrews crews₁ crews₂) (poolFires fires₁ fires₂)
      (poolCrewLP crews₁ crews₂ z₁ z₂) (poolFireLP fires₁ fires₂ y₁ y₂) := by
  rw [isSetPartitionIPFeasible_def] at h₁ h₂ ⊢
  rcases h₁ with ⟨hlp₁, hz₁bin, hy₁bin⟩; rcases h₂ with ⟨hlp₂, hz₂bin, hy₂bin⟩
  refine ⟨isSetPartitionLPFeasible_pool hlp₁ hlp₂, ?_, ?_⟩
  · intro j; refine Fin.addCases (fun j₁ p ↦ ?_) (fun j₂ p ↦ ?_) j
    · rw [poolCrewLP_castAdd]; exact extendByZero_zero_or_one
        (castMapCrewRoute_injective (crews₁ j₁) Sum.inl Sum.inl_injective _) (hz₁bin j₁) p
    · rw [poolCrewLP_natAdd]; exact extendByZero_zero_or_one
        (castMapCrewRoute_injective (crews₂ j₂) Sum.inr Sum.inr_injective _) (hz₂bin j₂) p
  · rintro (g₁ | g₂) q
    · exact extendByZero_zero_or_one
        (liftFirePlan_injective (fires₁ g₁) (Nat.le_add_right J₁ J₂)) (hy₁bin g₁) q
    · exact extendByZero_zero_or_one
        (liftFirePlan_injective (fires₂ g₂) (Nat.le_add_left J₂ J₁)) (hy₂bin g₂) q

private theorem sInf_add_le_of_forall_mem {S S₁ S₂ : Set ℝ}
    (hB : BddBelow S) (h₁ : S₁.Nonempty) (h₂ : S₂.Nonempty)
    (hadd : ∀ v₁ ∈ S₁, ∀ v₂ ∈ S₂, v₁ + v₂ ∈ S) : sInf S ≤ sInf S₁ + sInf S₂ := by
  have hle₁ : ∀ v₁ ∈ S₁, sInf S - v₁ ≤ sInf S₂ := fun v₁ hv₁ ↦
    le_csInf h₂ fun v₂ hv₂ ↦ by linarith [csInf_le hB (hadd v₁ hv₁ v₂ hv₂)]
  have hle₂ : sInf S - sInf S₂ ≤ sInf S₁ := le_csInf h₁ fun v₁ hv₁ ↦ by linarith [hle₁ v₁ hv₁]
  linarith

/-- **Sub-additivity of two-region LP optimal cost**: pooling two feasible regional LP instances
yields an optimal LP cost at most the sum of the two regional LP optimal costs. -/
theorem setPartitionLPVal_pool_le {T J₁ J₂ : ℕ} {G₁ G₂ : Type*} [Fintype G₁] [Fintype G₂]
    {crews₁ : Fin J₁ → CrewSpec T G₁} {fires₁ : G₁ → FireSpec T J₁}
    {crews₂ : Fin J₂ → CrewSpec T G₂} {fires₂ : G₂ → FireSpec T J₂}
    (h₁ : ∃ z₁ y₁, IsSetPartitionLPFeasible crews₁ fires₁ z₁ y₁)
    (h₂ : ∃ z₂ y₂, IsSetPartitionLPFeasible crews₂ fires₂ z₂ y₂) :
    setPartitionLPVal (poolCrews crews₁ crews₂) (poolFires fires₁ fires₂) ≤
      setPartitionLPVal crews₁ fires₁ + setPartitionLPVal crews₂ fires₂ := by
  obtain ⟨z₁₀, y₁₀, hz₁₀⟩ := h₁; obtain ⟨z₂₀, y₂₀, hz₂₀⟩ := h₂
  rw [setPartitionLPVal_def, setPartitionLPVal_def, setPartitionLPVal_def]
  refine sInf_add_le_of_forall_mem
    (bddBelow_setPartitionLPValSet (poolCrews crews₁ crews₂) (poolFires fires₁ fires₂))
    ⟨_, z₁₀, y₁₀, hz₁₀, rfl⟩ ⟨_, z₂₀, y₂₀, hz₂₀, rfl⟩ ?_
  rintro _ ⟨z₁, y₁, hf₁, rfl⟩ _ ⟨z₂, y₂, hf₂, rfl⟩
  exact ⟨_, _, isSetPartitionLPFeasible_pool hf₁ hf₂,
    setPartitionObj_pool crews₁ fires₁ crews₂ fires₂ z₁ y₁ z₂ y₂⟩

/-- **Sub-additivity of two-region IP optimal cost**: pooling two feasible regional IP instances
yields an optimal IP cost at most the sum of the two regional IP optimal costs. -/
theorem setPartitionIPVal_pool_le {T J₁ J₂ : ℕ} {G₁ G₂ : Type*} [Fintype G₁] [Fintype G₂]
    {crews₁ : Fin J₁ → CrewSpec T G₁} {fires₁ : G₁ → FireSpec T J₁}
    {crews₂ : Fin J₂ → CrewSpec T G₂} {fires₂ : G₂ → FireSpec T J₂}
    (h₁ : ∃ z₁ y₁, IsSetPartitionIPFeasible crews₁ fires₁ z₁ y₁)
    (h₂ : ∃ z₂ y₂, IsSetPartitionIPFeasible crews₂ fires₂ z₂ y₂) :
    setPartitionIPVal (poolCrews crews₁ crews₂) (poolFires fires₁ fires₂) ≤
      setPartitionIPVal crews₁ fires₁ + setPartitionIPVal crews₂ fires₂ := by
  obtain ⟨z₁₀, y₁₀, hz₁₀⟩ := h₁; obtain ⟨z₂₀, y₂₀, hz₂₀⟩ := h₂
  rw [setPartitionIPVal_def, setPartitionIPVal_def, setPartitionIPVal_def]
  refine sInf_add_le_of_forall_mem
    (bddBelow_setPartitionIPValSet (poolCrews crews₁ crews₂) (poolFires fires₁ fires₂))
    ⟨_, z₁₀, y₁₀, hz₁₀, rfl⟩ ⟨_, z₂₀, y₂₀, hz₂₀, rfl⟩ ?_
  rintro _ ⟨z₁, y₁, hf₁, rfl⟩ _ ⟨z₂, y₂, hf₂, rfl⟩
  exact ⟨_, _, isSetPartitionIPFeasible_pool hf₁ hf₂,
    setPartitionObj_pool crews₁ fires₁ crews₂ fires₂ z₁ y₁ z₂ y₂⟩

/-! ### 2. Jurisdiction Expansion Monotonicity and Inter-GACC Coordination -/

private theorem exists_jurisdiction_lift_of_embeddings {T J : ℕ} {G : Type*}
    {crews crews' : Fin J → CrewSpec T G} {fires : G → FireSpec T J}
    (E : ∀ j : Fin J, CrewSpecEmbedding (crews j) (crews' j))
    (hId : ∀ (j : Fin J) (g : G), (E j).toFun g = g)
    {z : ∀ j : Fin J, CrewRoute (crews j) → ℝ} {y : ∀ g : G, FirePlan (fires g) → ℝ}
    (h : IsSetPartitionLPFeasible crews fires z y) :
    let z' : ∀ j : Fin J, CrewRoute (crews' j) → ℝ := fun j ↦ extendByZero (E j).mapRoute (z j)
    IsSetPartitionLPFeasible crews' fires z' y ∧
      ((∀ j p, z j p = 0 ∨ z j p = 1) → ∀ j p, z' j p = 0 ∨ z' j p = 1) ∧
      ∀ [Fintype G], setPartitionObj crews' fires z' y = setPartitionObj crews fires z y := by
  rw [isSetPartitionLPFeasible_def] at h
  rcases h with ⟨hy_sum, hz_sum, hlink, hz0, hy0⟩; intro z'
  refine ⟨(isSetPartitionLPFeasible_def crews' fires z' y).mpr ⟨hy_sum, ?_, ?_, ?_, hy0⟩,
    fun hzbin j p ↦ extendByZero_zero_or_one (E j).mapRoute_injective (hzbin j) p, ?_⟩
  · intro j; dsimp only [z']; rw [sum_extendByZero]; exact hz_sum j
  · intro g t ht1 htT
    have hrhs : (∑ j : Fin J, ∑ p : CrewRoute (crews' j), (crewAssign p g t : ℝ) * z' j p) =
        ∑ j : Fin J, ∑ p : CrewRoute (crews j), (crewAssign p g t : ℝ) * z j p :=
      Finset.sum_congr rfl fun j _ ↦ sum_mul_extendByZero_eq (E j).mapRoute _ _ (z j) fun p ↦ by
        have hass := (E j).mapRoute_assign_apply p g t; rw [hId j g] at hass; simp [hass]
    rw [hrhs]; exact hlink g t ht1 htT
  · exact fun j p ↦ extendByZero_nonneg _ (hz0 j) p
  · intro _; rw [setPartitionObj_def, setPartitionObj_def]; congr 1
    exact Finset.sum_congr rfl fun j _ ↦
      sum_mul_extendByZero_eq (E j).mapRoute _ _ (z j) (E j).mapRoute_cost

/-- Expanding crew fire jurisdictions `(crews j).fires ⊆ (crews' j).fires` (with matching routing
and rest parameters) preserves set-partitioning LP feasibility and objective value. -/
theorem exists_setPartitionLP_of_jurisdiction_subset {T J : ℕ} {G : Type*} [Fintype G]
    {crews crews' : Fin J → CrewSpec T G} {fires : G → FireSpec T J}
    (hsub : ∀ j, (crews j).fires ⊆ (crews' j).fires)
    (hinit : ∀ j, (crews' j).initLoc = (crews j).initLoc.map (fun g ↦ ⟨g.1, hsub j g.2⟩))
    (htt : ∀ j l₁ l₂, (crews' j).travelTime (l₁.map (fun g ↦ ⟨g.1, hsub j g.2⟩))
      (l₂.map (fun g ↦ ⟨g.1, hsub j g.2⟩)) = (crews j).travelTime l₁ l₂)
    (htc : ∀ j l₁ l₂, (crews' j).travelCost (l₁.map (fun g ↦ ⟨g.1, hsub j g.2⟩))
      (l₂.map (fun g ↦ ⟨g.1, hsub j g.2⟩)) = (crews j).travelCost l₁ l₂)
    (hwc : ∀ j g t r, (crews' j).workCost ⟨g.1, hsub j g.2⟩ t r = (crews j).workCost g t r)
    (hbc : ∀ j, (crews' j).baseCost = (crews j).baseCost)
    (hrc : ∀ j, (crews' j).restCost = (crews j).restCost)
    (hlr : ∀ j, (crews' j).lastRest = (crews j).lastRest)
    (hrf : ∀ j, (crews' j).restFreq = (crews j).restFreq)
    (hrd : ∀ j, (crews' j).restDur = (crews j).restDur)
    {z : ∀ j : Fin J, CrewRoute (crews j) → ℝ} {y : ∀ g : G, FirePlan (fires g) → ℝ}
    (h : IsSetPartitionLPFeasible crews fires z y) :
    ∃ z' : ∀ j : Fin J, CrewRoute (crews' j) → ℝ, IsSetPartitionLPFeasible crews' fires z' y ∧
      setPartitionObj crews' fires z' y = setPartitionObj crews fires z y := by
  let E : ∀ j : Fin J, CrewSpecEmbedding (crews j) (crews' j) := fun j ↦
    { toFun := id, inj := Function.injective_id, fires_mem := hsub j, initLoc_eq := hinit j,
      travelTime_eq := htt j, travelCost_eq := htc j, workCost_eq := hwc j, baseCost_eq := hbc j,
      restCost_eq := hrc j, lastRest_eq := hlr j, restFreq_eq := hrf j, restDur_eq := hrd j }
  obtain ⟨hlp', _, hobj⟩ := exists_jurisdiction_lift_of_embeddings E (fun _ _ ↦ rfl) h
  exact ⟨_, hlp', hobj⟩

/-- Expanding crew fire jurisdictions preserves set-partitioning `{0, 1}` IP feasibility and
objective value. -/
theorem exists_setPartitionIP_of_jurisdiction_subset {T J : ℕ} {G : Type*} [Fintype G]
    {crews crews' : Fin J → CrewSpec T G} {fires : G → FireSpec T J}
    (hsub : ∀ j, (crews j).fires ⊆ (crews' j).fires)
    (hinit : ∀ j, (crews' j).initLoc = (crews j).initLoc.map (fun g ↦ ⟨g.1, hsub j g.2⟩))
    (htt : ∀ j l₁ l₂, (crews' j).travelTime (l₁.map (fun g ↦ ⟨g.1, hsub j g.2⟩))
      (l₂.map (fun g ↦ ⟨g.1, hsub j g.2⟩)) = (crews j).travelTime l₁ l₂)
    (htc : ∀ j l₁ l₂, (crews' j).travelCost (l₁.map (fun g ↦ ⟨g.1, hsub j g.2⟩))
      (l₂.map (fun g ↦ ⟨g.1, hsub j g.2⟩)) = (crews j).travelCost l₁ l₂)
    (hwc : ∀ j g t r, (crews' j).workCost ⟨g.1, hsub j g.2⟩ t r = (crews j).workCost g t r)
    (hbc : ∀ j, (crews' j).baseCost = (crews j).baseCost)
    (hrc : ∀ j, (crews' j).restCost = (crews j).restCost)
    (hlr : ∀ j, (crews' j).lastRest = (crews j).lastRest)
    (hrf : ∀ j, (crews' j).restFreq = (crews j).restFreq)
    (hrd : ∀ j, (crews' j).restDur = (crews j).restDur)
    {z : ∀ j : Fin J, CrewRoute (crews j) → ℝ} {y : ∀ g : G, FirePlan (fires g) → ℝ}
    (h : IsSetPartitionIPFeasible crews fires z y) :
    ∃ z' : ∀ j : Fin J, CrewRoute (crews' j) → ℝ, IsSetPartitionIPFeasible crews' fires z' y ∧
      setPartitionObj crews' fires z' y = setPartitionObj crews fires z y := by
  rw [isSetPartitionIPFeasible_def] at h; rcases h with ⟨hlp, hzbin, hybin⟩
  let E : ∀ j : Fin J, CrewSpecEmbedding (crews j) (crews' j) := fun j ↦
    { toFun := id, inj := Function.injective_id, fires_mem := hsub j, initLoc_eq := hinit j,
      travelTime_eq := htt j, travelCost_eq := htc j, workCost_eq := hwc j, baseCost_eq := hbc j,
      restCost_eq := hrc j, lastRest_eq := hlr j, restFreq_eq := hrf j, restDur_eq := hrd j }
  obtain ⟨hlp', hbin', hobj⟩ := exists_jurisdiction_lift_of_embeddings E (fun _ _ ↦ rfl) hlp
  exact ⟨_, (isSetPartitionIPFeasible_def crews' fires _ y).mpr ⟨hlp', hbin' hzbin, hybin⟩, hobj⟩

/-- **Jurisdiction expansion monotonicity (LP)**: expanding crew fire jurisdictions weakly
decreases the optimal LP cost. -/
theorem setPartitionLPVal_le_of_jurisdiction_subset {T J : ℕ} {G : Type*} [Fintype G]
    {crews crews' : Fin J → CrewSpec T G} {fires : G → FireSpec T J}
    (hsub : ∀ j, (crews j).fires ⊆ (crews' j).fires)
    (hinit : ∀ j, (crews' j).initLoc = (crews j).initLoc.map (fun g ↦ ⟨g.1, hsub j g.2⟩))
    (htt : ∀ j l₁ l₂, (crews' j).travelTime (l₁.map (fun g ↦ ⟨g.1, hsub j g.2⟩))
      (l₂.map (fun g ↦ ⟨g.1, hsub j g.2⟩)) = (crews j).travelTime l₁ l₂)
    (htc : ∀ j l₁ l₂, (crews' j).travelCost (l₁.map (fun g ↦ ⟨g.1, hsub j g.2⟩))
      (l₂.map (fun g ↦ ⟨g.1, hsub j g.2⟩)) = (crews j).travelCost l₁ l₂)
    (hwc : ∀ j g t r, (crews' j).workCost ⟨g.1, hsub j g.2⟩ t r = (crews j).workCost g t r)
    (hbc : ∀ j, (crews' j).baseCost = (crews j).baseCost)
    (hrc : ∀ j, (crews' j).restCost = (crews j).restCost)
    (hlr : ∀ j, (crews' j).lastRest = (crews j).lastRest)
    (hrf : ∀ j, (crews' j).restFreq = (crews j).restFreq)
    (hrd : ∀ j, (crews' j).restDur = (crews j).restDur)
    (hfeas : ∃ z y, IsSetPartitionLPFeasible crews fires z y) :
    setPartitionLPVal crews' fires ≤ setPartitionLPVal crews fires := by
  obtain ⟨z₀, y₀, hz₀⟩ := hfeas; rw [setPartitionLPVal_def, setPartitionLPVal_def]
  refine csInf_le_csInf (bddBelow_setPartitionLPValSet crews' fires) ⟨_, z₀, y₀, hz₀, rfl⟩ ?_
  rintro _ ⟨z, y, h, rfl⟩
  obtain ⟨z', h', hobj⟩ := exists_setPartitionLP_of_jurisdiction_subset
    hsub hinit htt htc hwc hbc hrc hlr hrf hrd h
  exact ⟨z', y, h', hobj⟩

/-- **Jurisdiction expansion monotonicity (IP)**: expanding crew fire jurisdictions weakly
decreases the optimal integer programming cost. -/
theorem setPartitionIPVal_le_of_jurisdiction_subset {T J : ℕ} {G : Type*} [Fintype G]
    {crews crews' : Fin J → CrewSpec T G} {fires : G → FireSpec T J}
    (hsub : ∀ j, (crews j).fires ⊆ (crews' j).fires)
    (hinit : ∀ j, (crews' j).initLoc = (crews j).initLoc.map (fun g ↦ ⟨g.1, hsub j g.2⟩))
    (htt : ∀ j l₁ l₂, (crews' j).travelTime (l₁.map (fun g ↦ ⟨g.1, hsub j g.2⟩))
      (l₂.map (fun g ↦ ⟨g.1, hsub j g.2⟩)) = (crews j).travelTime l₁ l₂)
    (htc : ∀ j l₁ l₂, (crews' j).travelCost (l₁.map (fun g ↦ ⟨g.1, hsub j g.2⟩))
      (l₂.map (fun g ↦ ⟨g.1, hsub j g.2⟩)) = (crews j).travelCost l₁ l₂)
    (hwc : ∀ j g t r, (crews' j).workCost ⟨g.1, hsub j g.2⟩ t r = (crews j).workCost g t r)
    (hbc : ∀ j, (crews' j).baseCost = (crews j).baseCost)
    (hrc : ∀ j, (crews' j).restCost = (crews j).restCost)
    (hlr : ∀ j, (crews' j).lastRest = (crews j).lastRest)
    (hrf : ∀ j, (crews' j).restFreq = (crews j).restFreq)
    (hrd : ∀ j, (crews' j).restDur = (crews j).restDur)
    (hfeas : ∃ z y, IsSetPartitionIPFeasible crews fires z y) :
    setPartitionIPVal crews' fires ≤ setPartitionIPVal crews fires := by
  obtain ⟨z₀, y₀, hz₀⟩ := hfeas; rw [setPartitionIPVal_def, setPartitionIPVal_def]
  refine csInf_le_csInf (bddBelow_setPartitionIPValSet crews' fires) ⟨_, z₀, y₀, hz₀, rfl⟩ ?_
  rintro _ ⟨z, y, h, rfl⟩
  obtain ⟨z', h', hobj⟩ := exists_setPartitionIP_of_jurisdiction_subset
    hsub hinit htt htc hwc hbc hrc hlr hrf hrd h
  exact ⟨z', y, h', hobj⟩

/-- **Inter-GACC resource sharing monotonicity (LP)**: pooling two feasible regional LP instances
and expanding crew jurisdictions across regions yields an optimal LP cost at most the sum of the
intra-GACC regional optimal LP costs. -/
theorem setPartitionLPVal_interGACC_le {T J₁ J₂ : ℕ} {G₁ G₂ : Type*} [Fintype G₁] [Fintype G₂]
    {crews₁ : Fin J₁ → CrewSpec T G₁} {fires₁ : G₁ → FireSpec T J₁}
    {crews₂ : Fin J₂ → CrewSpec T G₂} {fires₂ : G₂ → FireSpec T J₂}
    {crewsShared : Fin (J₁ + J₂) → CrewSpec T (G₁ ⊕ G₂)}
    (hsub : ∀ j, (poolCrews crews₁ crews₂ j).fires ⊆ (crewsShared j).fires)
    (hinit : ∀ j, (crewsShared j).initLoc =
      (poolCrews crews₁ crews₂ j).initLoc.map (fun g ↦ ⟨g.1, hsub j g.2⟩))
    (htt : ∀ j l₁ l₂, (crewsShared j).travelTime (l₁.map (fun g ↦ ⟨g.1, hsub j g.2⟩))
      (l₂.map (fun g ↦ ⟨g.1, hsub j g.2⟩)) = (poolCrews crews₁ crews₂ j).travelTime l₁ l₂)
    (htc : ∀ j l₁ l₂, (crewsShared j).travelCost (l₁.map (fun g ↦ ⟨g.1, hsub j g.2⟩))
      (l₂.map (fun g ↦ ⟨g.1, hsub j g.2⟩)) = (poolCrews crews₁ crews₂ j).travelCost l₁ l₂)
    (hwc : ∀ j g t r, (crewsShared j).workCost ⟨g.1, hsub j g.2⟩ t r =
      (poolCrews crews₁ crews₂ j).workCost g t r)
    (hbc : ∀ j, (crewsShared j).baseCost = (poolCrews crews₁ crews₂ j).baseCost)
    (hrc : ∀ j, (crewsShared j).restCost = (poolCrews crews₁ crews₂ j).restCost)
    (hlr : ∀ j, (crewsShared j).lastRest = (poolCrews crews₁ crews₂ j).lastRest)
    (hrf : ∀ j, (crewsShared j).restFreq = (poolCrews crews₁ crews₂ j).restFreq)
    (hrd : ∀ j, (crewsShared j).restDur = (poolCrews crews₁ crews₂ j).restDur)
    (h₁ : ∃ z₁ y₁, IsSetPartitionLPFeasible crews₁ fires₁ z₁ y₁)
    (h₂ : ∃ z₂ y₂, IsSetPartitionLPFeasible crews₂ fires₂ z₂ y₂) :
    setPartitionLPVal crewsShared (poolFires fires₁ fires₂) ≤
      setPartitionLPVal crews₁ fires₁ + setPartitionLPVal crews₂ fires₂ := by
  obtain ⟨z₁, y₁, hz₁⟩ := h₁; obtain ⟨z₂, y₂, hz₂⟩ := h₂
  exact (setPartitionLPVal_le_of_jurisdiction_subset hsub hinit htt htc hwc hbc hrc hlr hrf hrd
    ⟨_, _, isSetPartitionLPFeasible_pool hz₁ hz₂⟩).trans
      (setPartitionLPVal_pool_le ⟨z₁, y₁, hz₁⟩ ⟨z₂, y₂, hz₂⟩)

/-- **Inter-GACC resource sharing monotonicity (IP)**: pooling two feasible regional IP instances
and expanding crew jurisdictions across regions yields an optimal IP cost at most the sum of the
intra-GACC regional optimal IP costs. -/
theorem setPartitionIPVal_interGACC_le {T J₁ J₂ : ℕ} {G₁ G₂ : Type*} [Fintype G₁] [Fintype G₂]
    {crews₁ : Fin J₁ → CrewSpec T G₁} {fires₁ : G₁ → FireSpec T J₁}
    {crews₂ : Fin J₂ → CrewSpec T G₂} {fires₂ : G₂ → FireSpec T J₂}
    {crewsShared : Fin (J₁ + J₂) → CrewSpec T (G₁ ⊕ G₂)}
    (hsub : ∀ j, (poolCrews crews₁ crews₂ j).fires ⊆ (crewsShared j).fires)
    (hinit : ∀ j, (crewsShared j).initLoc =
      (poolCrews crews₁ crews₂ j).initLoc.map (fun g ↦ ⟨g.1, hsub j g.2⟩))
    (htt : ∀ j l₁ l₂, (crewsShared j).travelTime (l₁.map (fun g ↦ ⟨g.1, hsub j g.2⟩))
      (l₂.map (fun g ↦ ⟨g.1, hsub j g.2⟩)) = (poolCrews crews₁ crews₂ j).travelTime l₁ l₂)
    (htc : ∀ j l₁ l₂, (crewsShared j).travelCost (l₁.map (fun g ↦ ⟨g.1, hsub j g.2⟩))
      (l₂.map (fun g ↦ ⟨g.1, hsub j g.2⟩)) = (poolCrews crews₁ crews₂ j).travelCost l₁ l₂)
    (hwc : ∀ j g t r, (crewsShared j).workCost ⟨g.1, hsub j g.2⟩ t r =
      (poolCrews crews₁ crews₂ j).workCost g t r)
    (hbc : ∀ j, (crewsShared j).baseCost = (poolCrews crews₁ crews₂ j).baseCost)
    (hrc : ∀ j, (crewsShared j).restCost = (poolCrews crews₁ crews₂ j).restCost)
    (hlr : ∀ j, (crewsShared j).lastRest = (poolCrews crews₁ crews₂ j).lastRest)
    (hrf : ∀ j, (crewsShared j).restFreq = (poolCrews crews₁ crews₂ j).restFreq)
    (hrd : ∀ j, (crewsShared j).restDur = (poolCrews crews₁ crews₂ j).restDur)
    (h₁ : ∃ z₁ y₁, IsSetPartitionIPFeasible crews₁ fires₁ z₁ y₁)
    (h₂ : ∃ z₂ y₂, IsSetPartitionIPFeasible crews₂ fires₂ z₂ y₂) :
    setPartitionIPVal crewsShared (poolFires fires₁ fires₂) ≤
      setPartitionIPVal crews₁ fires₁ + setPartitionIPVal crews₂ fires₂ := by
  obtain ⟨z₁, y₁, hz₁⟩ := h₁; obtain ⟨z₂, y₂, hz₂⟩ := h₂
  exact (setPartitionIPVal_le_of_jurisdiction_subset hsub hinit htt htc hwc hbc hrc hlr hrf hrd
    ⟨_, _, isSetPartitionIPFeasible_pool hz₁ hz₂⟩).trans
      (setPartitionIPVal_pool_le ⟨z₁, y₁, hz₁⟩ ⟨z₂, y₂, hz₂⟩)

/-! ### 3. Concrete Strict-Gain Witness for Inter-GACC Coordination -/

private noncomputable def strictRegCrewSpec : CrewSpec 2 Unit :=
  { fires := {()}, initLoc := none, travelTime := fun _ _ ↦ 1, travelCost := fun _ _ ↦ 2,
    workCost := fun _ _ _ ↦ 3, baseCost := fun _ _ ↦ 1, restCost := fun _ _ ↦ 1, lastRest := 0,
    restFreq := 4, restDur := 1, restFreq_pos := Nat.succ_pos _, restDur_pos := Nat.succ_pos _ }
private noncomputable def strictFireSpec1 : FireSpec 2 1 :=
  { states := {0, 100}, states_nonempty := ⟨100, by simp⟩, initState := 100,
    initState_mem := by simp, transition := fun t _ x ↦ if t = 1 ∨ x < 2 then 100 else 0,
    stageCost := fun _ _ _ ↦ 0, terminalCost := fun s ↦ s }
private noncomputable def strictFireSpec2 : FireSpec 2 1 :=
  { states := {10}, states_nonempty := ⟨10, by simp⟩, initState := 10, initState_mem := by simp,
    transition := fun _ s _ ↦ s, stageCost := fun _ _ _ ↦ 0, terminalCost := fun s ↦ s }
private noncomputable def strictSharedCrewSpec : CrewSpec 2 (Unit ⊕ Unit) :=
  { fires := {Sum.inl (), Sum.inr ()}, initLoc := none, travelTime := fun _ _ ↦ 1,
    travelCost := fun _ _ ↦ 2, workCost := fun _ _ _ ↦ 3, baseCost := fun _ _ ↦ 1,
    restCost := fun _ _ ↦ 1, lastRest := 0, restFreq := 4, restDur := 1,
    restFreq_pos := Nat.succ_pos _, restDur_pos := Nat.succ_pos _ }
private theorem ceilState_eq_self_of_mem {S : Finset ℝ} (hS : S.Nonempty) (σ : ℝ) (hσ : σ ∈ S) :
    ceilState S hS σ = σ :=
  le_antisymm (ceilState_le_of_mem hS hσ le_rfl) (le_ceilState_of_le_max hS (Finset.le_max' S σ hσ))
private theorem strictRegCrew_cost_nonneg (p : CrewRoute strictRegCrewSpec) :
    0 ≤ crewRouteCost p := by
  rw [crewRouteCost_def]; refine List.sum_nonneg fun x hx ↦ ?_
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
  by_cases hl : a.1.loc = a.2.1.loc
  · cases hn : a.1.loc with
    | none =>
      rw [crewArcCost_of_loc_eq_none strictRegCrewSpec a.2.2.down hn (hl.symm.trans hn)]
      split_ifs <;> simp [strictRegCrewSpec]
    | some g =>
      rw [crewArcCost_of_loc_eq_some strictRegCrewSpec a.2.2.down hl hn]; simp [strictRegCrewSpec]
  · rw [crewArcCost_of_loc_ne strictRegCrewSpec a.2.2.down hl]; simp [strictRegCrewSpec]
private theorem strictFire_planCost_ge {spec : FireSpec 2 1} (B : ℝ)
    (hst : ∀ t s x, spec.stageCost t s x = 0) (hterm : ∀ s, spec.terminalCost s = s)
    (hstates0 : ∀ s ∈ spec.states, 0 ≤ s)
    (hend : ∀ (y tgt : FireNode spec), (fireDigraph spec).Adj y tgt → y.time = 2 → B ≤ tgt.state)
    (q : FirePlan spec) : B ≤ firePlanCost q := by
  obtain ⟨tgt, htgt, w⟩ := q; rw [firePlanCost_def]; dsimp only
  cases w with
  | nil => simp at htgt
  | @cons y _ w₁ e₂ =>
    have hy_time : y.time = 2 := by have := e₂.down.1; omega
    have hprev : 0 ≤ ((ArrowWalk.arrows w₁).map (fun a ↦ fireArcCost a.2.2.down)).sum := by
      refine List.sum_nonneg fun r hr ↦ ?_
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hr; rw [fireArcCost_def, hst, hterm]
      have ht := hstates0 a.2.1.state a.2.1.state_mem; split_ifs <;> linarith
    have hlast : fireArcCost e₂.down = tgt.state := by
      rw [fireArcCost_def, hst, hterm, hy_time]; simp
    have hB := hend y tgt e₂.down hy_time
    simp only [ArrowWalk.arrows_cons, List.map_append, List.map_cons, List.map_nil,
      List.sum_append, List.sum_cons, List.sum_nil, add_zero, hlast]; linarith
private theorem strictRegion_zero_plan (fspec : FireSpec 2 1)
    (htr : ∀ t, ceilState fspec.states fspec.states_nonempty
      (fspec.transition t fspec.initState 0) = fspec.initState)
    (hst : ∀ t s x, fspec.stageCost t s x = 0) :
    ∃ q₀ : FirePlan fspec, (∀ t, t = 1 ∨ t = 2 → fireDemand q₀ t = 0) ∧
      firePlanCost q₀ = fspec.terminalCost fspec.initState ∧
      ∃ (z : Fin 1 → CrewRoute strictRegCrewSpec → ℝ) (y : Unit → FirePlan fspec → ℝ),
        IsSetPartitionIPFeasible (fun _ ↦ strictRegCrewSpec) (fun _ ↦ fspec) z y := by
  classical
  let b₁ : CrewNode strictRegCrewSpec := .later none ⟨0, by omega⟩ false
  let b₂ : CrewNode strictRegCrewSpec := .later none ⟨1, by omega⟩ false
  have ca₁ : (crewDigraph strictRegCrewSpec).Adj .start b₁ :=
    Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, by simp [b₁]⟩))
  have ca₂ : (crewDigraph strictRegCrewSpec).Adj b₁ b₂ :=
    Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, by simp [b₁, b₂]⟩))
  let p₀ : CrewRoute strictRegCrewSpec :=
    ⟨b₂, by simp [b₂],
      ((ArrowWalk.nil (CrewNode.start : CrewNode strictRegCrewSpec)).cons ⟨ca₁⟩).cons ⟨ca₂⟩⟩
  let s₀ : {s : ℝ // s ∈ fspec.states} := ⟨fspec.initState, fspec.initState_mem⟩
  let m₁ : FireNode fspec := .later s₀ ⟨0, by omega⟩
  let m₂ : FireNode fspec := .later s₀ ⟨1, by omega⟩
  have fa₁ : (fireDigraph fspec).Adj .start m₁ := ⟨by simp [m₁], 0, by omega, htr 1⟩
  have fa₂ : (fireDigraph fspec).Adj m₁ m₂ := ⟨by simp [m₁, m₂], 0, by omega, htr 2⟩
  let q₀ : FirePlan fspec :=
    ⟨m₂, by simp [m₂], ((ArrowWalk.nil (FireNode.start : FireNode fspec)).cons ⟨fa₁⟩).cons ⟨fa₂⟩⟩
  have hdem : ∀ t, t = 1 ∨ t = 2 → fireDemand q₀ t = 0 := by
    rintro t (rfl | rfl)
    · have ha₁ : (⟨.start, m₁, ⟨fa₁⟩⟩ : Σ u v, (fireDigraph fspec).AdjHom u v) ∈ q₀.walk.arrows :=
        by simp [q₀]
      rw [fireDemand_eq_of_mem_arrows q₀ ha₁ (by rfl)]
      exact Nat.eq_zero_of_le_zero ((fireArcReqCrews_spec fa₁).2.2 0 (htr 1))
    · have ha₂ : (⟨m₁, m₂, ⟨fa₂⟩⟩ : Σ u v, (fireDigraph fspec).AdjHom u v) ∈ q₀.walk.arrows :=
        by simp [q₀]
      rw [fireDemand_eq_of_mem_arrows q₀ ha₂ (by simp [m₁])]
      exact Nat.eq_zero_of_le_zero ((fireArcReqCrews_spec fa₂).2.2 0 (htr 2))
  have hcost : firePlanCost q₀ = fspec.terminalCost fspec.initState := by
    rw [firePlanCost_def]
    simp only [q₀, ArrowWalk.arrows_cons, ArrowWalk.arrows_nil, List.nil_append, List.map_append,
      List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero]
    rw [fireArcCost_def, fireArcCost_def]; simp [m₁, m₂, s₀, hst]
  refine ⟨q₀, hdem, hcost, fun _ p ↦ if p = p₀ then 1 else 0,
    fun _ q ↦ if q = q₀ then 1 else 0, ?_⟩
  rw [isSetPartitionIPFeasible_def, isSetPartitionLPFeasible_def]
  refine ⟨⟨fun _ ↦ by simp, fun _ ↦ by simp, fun _ t ht1 ht2 ↦ ?_,
    fun _ _ ↦ by split_ifs <;> norm_num, fun _ _ ↦ by split_ifs <;> norm_num⟩,
    fun _ _ ↦ by split_ifs <;> simp, fun _ _ ↦ by split_ifs <;> simp⟩
  have hd0 : fireDemand q₀ t = 0 := hdem t (by omega)
  simp only [ite_true, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, hd0,
    Nat.cast_zero]; exact Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
private theorem strictReg_lp_ge (fspec : FireSpec 2 1) (B : ℝ)
    (hfeas : ∃ z y, IsSetPartitionIPFeasible (fun _ : Fin 1 ↦ strictRegCrewSpec)
      (fun _ : Unit ↦ fspec) z y) (hB : ∀ q : FirePlan fspec, B ≤ firePlanCost q) :
    B ≤ setPartitionLPVal (fun _ : Fin 1 ↦ strictRegCrewSpec) (fun _ : Unit ↦ fspec) := by
  obtain ⟨z₀, y₀, hz₀⟩ := hfeas; rw [setPartitionLPVal_def]
  refine le_csInf ⟨_, z₀, y₀, isSetPartitionLPFeasible_of_IP hz₀, rfl⟩ ?_
  rintro _ ⟨z, y, hlp, rfl⟩; rw [isSetPartitionLPFeasible_def] at hlp
  rcases hlp with ⟨hy_sum, _, _, hz0, hy0⟩; rw [setPartitionObj_def]
  have hc : 0 ≤ ∑ j : Fin 1, ∑ p : CrewRoute strictRegCrewSpec, crewRouteCost p * z j p :=
    Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun p _ ↦
      mul_nonneg (strictRegCrew_cost_nonneg p) (hz0 j p)
  have hf : B ≤ ∑ g : Unit, ∑ q : FirePlan fspec, firePlanCost q * y g q := by
    rw [Fintype.sum_unique]
    calc B = B * ∑ q : FirePlan fspec, y () q := by rw [hy_sum (), mul_one]
      _ = ∑ q : FirePlan fspec, B * y () q := by rw [Finset.mul_sum]
      _ ≤ ∑ q : FirePlan fspec, firePlanCost q * y () q :=
        Finset.sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_right (hB q) (hy0 () q)
  linarith

/-- **Strict benefit of inter-GACC coordination**: there exist two feasible regional wildfire
suppression instances `(crews₁, fires₁)` and `(crews₂, fires₂)` together with an inter-GACC
jurisdiction-expanded crew family `crewsShared` satisfying all compatibility hypotheses of
`setPartitionLPVal_interGACC_le` and `setPartitionIPVal_interGACC_le` such that centralized
inter-GACC coordination strictly reduces both the optimal LP cost and the optimal IP cost
compared to isolated intra-GACC allocation. -/
theorem exists_interGACC_strict_cost_reduction :
    ∃ (crews₁ : Fin 1 → CrewSpec 2 Unit) (fires₁ : Unit → FireSpec 2 1)
      (crews₂ : Fin 1 → CrewSpec 2 Unit) (fires₂ : Unit → FireSpec 2 1)
      (crewsShared : Fin (1 + 1) → CrewSpec 2 (Unit ⊕ Unit)),
      (∃ z₁ y₁, IsSetPartitionIPFeasible crews₁ fires₁ z₁ y₁) ∧
      (∃ z₂ y₂, IsSetPartitionIPFeasible crews₂ fires₂ z₂ y₂) ∧
      (∃ hsub : ∀ j, (poolCrews crews₁ crews₂ j).fires ⊆ (crewsShared j).fires,
        (∀ j, (crewsShared j).initLoc =
          (poolCrews crews₁ crews₂ j).initLoc.map (fun g ↦ ⟨g.1, hsub j g.2⟩)) ∧
        (∀ j l₁ l₂, (crewsShared j).travelTime (l₁.map (fun g ↦ ⟨g.1, hsub j g.2⟩))
          (l₂.map (fun g ↦ ⟨g.1, hsub j g.2⟩)) = (poolCrews crews₁ crews₂ j).travelTime l₁ l₂) ∧
        (∀ j l₁ l₂, (crewsShared j).travelCost (l₁.map (fun g ↦ ⟨g.1, hsub j g.2⟩))
          (l₂.map (fun g ↦ ⟨g.1, hsub j g.2⟩)) = (poolCrews crews₁ crews₂ j).travelCost l₁ l₂) ∧
        (∀ j g t r, (crewsShared j).workCost ⟨g.1, hsub j g.2⟩ t r =
          (poolCrews crews₁ crews₂ j).workCost g t r) ∧
        (∀ j, (crewsShared j).baseCost = (poolCrews crews₁ crews₂ j).baseCost) ∧
        (∀ j, (crewsShared j).restCost = (poolCrews crews₁ crews₂ j).restCost) ∧
        (∀ j, (crewsShared j).lastRest = (poolCrews crews₁ crews₂ j).lastRest) ∧
        (∀ j, (crewsShared j).restFreq = (poolCrews crews₁ crews₂ j).restFreq) ∧
        (∀ j, (crewsShared j).restDur = (poolCrews crews₁ crews₂ j).restDur)) ∧
      setPartitionLPVal crewsShared (poolFires fires₁ fires₂) <
        setPartitionLPVal crews₁ fires₁ + setPartitionLPVal crews₂ fires₂ ∧
      setPartitionIPVal crewsShared (poolFires fires₁ fires₂) <
        setPartitionIPVal crews₁ fires₁ + setPartitionIPVal crews₂ fires₂ := by
  classical
  let crews₁ : Fin 1 → CrewSpec 2 Unit := fun _ ↦ strictRegCrewSpec
  let fires₁ : Unit → FireSpec 2 1 := fun _ ↦ strictFireSpec1
  let crews₂ : Fin 1 → CrewSpec 2 Unit := fun _ ↦ strictRegCrewSpec
  let fires₂ : Unit → FireSpec 2 1 := fun _ ↦ strictFireSpec2
  let crewsShared : Fin (1 + 1) → CrewSpec 2 (Unit ⊕ Unit) := fun _ ↦ strictSharedCrewSpec
  obtain ⟨_, _, _, hfeas₁⟩ := strictRegion_zero_plan strictFireSpec1 (fun _ ↦ by
    simpa [strictFireSpec1] using ceilState_eq_self_of_mem strictFireSpec1.states_nonempty 100
      (by simp [strictFireSpec1])) (fun _ _ _ ↦ rfl)
  obtain ⟨q₂, hq₂_dem, hq₂_cost, hfeas₂⟩ := strictRegion_zero_plan strictFireSpec2
    (fun _ ↦ ceilState_eq_self_of_mem strictFireSpec2.states_nonempty 10
      (by simp [strictFireSpec2])) (fun _ _ _ ↦ rfl)
  have hsub : ∀ j : Fin (1 + 1), (poolCrews crews₁ crews₂ j).fires ⊆ (crewsShared j).fires := by
    intro _ x _; rcases x with ⟨⟩ | ⟨⟩ <;> simp [crewsShared, strictSharedCrewSpec]
  have hpool : ∀ j : Fin (1 + 1), (poolCrews crews₁ crews₂ j).initLoc = none ∧
      (∀ l₁ l₂, (poolCrews crews₁ crews₂ j).travelTime l₁ l₂ = 1) ∧
      (∀ l₁ l₂, (poolCrews crews₁ crews₂ j).travelCost l₁ l₂ = 2) ∧
      (∀ g t r, (poolCrews crews₁ crews₂ j).workCost g t r = 3) ∧
      (poolCrews crews₁ crews₂ j).baseCost = (fun _ _ ↦ 1) ∧
      (poolCrews crews₁ crews₂ j).restCost = (fun _ _ ↦ 1) ∧
      (poolCrews crews₁ crews₂ j).lastRest = 0 ∧ (poolCrews crews₁ crews₂ j).restFreq = 4 ∧
      (poolCrews crews₁ crews₂ j).restDur = 1 := fun j ↦
    Fin.addCases (fun _ ↦ by rw [poolCrews_castAdd]; simp [crews₁, mapCrewSpec, strictRegCrewSpec])
      (fun _ ↦ by rw [poolCrews_natAdd]; simp [crews₂, mapCrewSpec, strictRegCrewSpec]) j
  have hcompat : (∀ j, (crewsShared j).initLoc =
        (poolCrews crews₁ crews₂ j).initLoc.map (fun g ↦ ⟨g.1, hsub j g.2⟩)) ∧
      (∀ j l₁ l₂, (crewsShared j).travelTime (l₁.map (fun g ↦ ⟨g.1, hsub j g.2⟩))
        (l₂.map (fun g ↦ ⟨g.1, hsub j g.2⟩)) = (poolCrews crews₁ crews₂ j).travelTime l₁ l₂) ∧
      (∀ j l₁ l₂, (crewsShared j).travelCost (l₁.map (fun g ↦ ⟨g.1, hsub j g.2⟩))
        (l₂.map (fun g ↦ ⟨g.1, hsub j g.2⟩)) = (poolCrews crews₁ crews₂ j).travelCost l₁ l₂) ∧
      (∀ j g t r, (crewsShared j).workCost ⟨g.1, hsub j g.2⟩ t r =
        (poolCrews crews₁ crews₂ j).workCost g t r) ∧
      (∀ j, (crewsShared j).baseCost = (poolCrews crews₁ crews₂ j).baseCost) ∧
      (∀ j, (crewsShared j).restCost = (poolCrews crews₁ crews₂ j).restCost) ∧
      (∀ j, (crewsShared j).lastRest = (poolCrews crews₁ crews₂ j).lastRest) ∧
      (∀ j, (crewsShared j).restFreq = (poolCrews crews₁ crews₂ j).restFreq) ∧
      (∀ j, (crewsShared j).restDur = (poolCrews crews₁ crews₂ j).restDur) :=
    ⟨fun j ↦ by rw [(hpool j).1]; rfl, fun j _ _ ↦ by rw [(hpool j).2.1]; rfl,
     fun j _ _ ↦ by rw [(hpool j).2.2.1]; rfl, fun j _ _ _ ↦ by rw [(hpool j).2.2.2.1]; rfl,
     fun j ↦ (hpool j).2.2.2.2.1.symm, fun j ↦ (hpool j).2.2.2.2.2.1.symm,
     fun j ↦ (hpool j).2.2.2.2.2.2.1.symm, fun j ↦ (hpool j).2.2.2.2.2.2.2.1.symm,
     fun j ↦ (hpool j).2.2.2.2.2.2.2.2.symm⟩
  have hLP1 : 100 ≤ setPartitionLPVal crews₁ fires₁ :=
    strictReg_lp_ge strictFireSpec1 100 hfeas₁ (strictFire_planCost_ge 100 (fun _ _ _ ↦ rfl)
      (fun _ ↦ rfl) (fun s hs ↦ by
        simp only [strictFireSpec1, Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl <;> norm_num)
      fun y tgt ⟨_, k, _, heq⟩ _ ↦ by
        have htr : strictFireSpec1.transition y.time y.state k = 100 :=
          ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr (by omega)) h
        rw [← heq, htr, ceilState_eq_self_of_mem strictFireSpec1.states_nonempty 100
          (by simp [strictFireSpec1])])
  have hLP2 : 10 ≤ setPartitionLPVal crews₂ fires₂ :=
    strictReg_lp_ge strictFireSpec2 10 hfeas₂ (strictFire_planCost_ge 10 (fun _ _ _ ↦ rfl)
      (fun _ ↦ rfl) (fun s hs ↦ by rw [Finset.mem_singleton.mp hs]; norm_num)
      fun _ tgt _ _ ↦ by rw [Finset.mem_singleton.mp tgt.state_mem])
  have hIP1 : 100 ≤ setPartitionIPVal crews₁ fires₁ :=
    hLP1.trans (setPartitionLPVal_le_setPartitionIPVal hfeas₁)
  have hIP2 : 10 ≤ setPartitionIPVal crews₂ fires₂ :=
    hLP2.trans (setPartitionLPVal_le_setPartitionIPVal hfeas₂)
  have hSharedIP : setPartitionIPVal crewsShared (poolFires fires₁ fires₂) ≤ 20 := by
    let g₀ : {g : Unit ⊕ Unit // g ∈ strictSharedCrewSpec.fires} :=
      ⟨Sum.inl (), by simp [strictSharedCrewSpec]⟩
    let c₁ : CrewNode strictSharedCrewSpec := .later (some g₀) ⟨0, by omega⟩ false
    let c₂ : CrewNode strictSharedCrewSpec := .later (some g₀) ⟨1, by omega⟩ false
    have ca₁ : (crewDigraph strictSharedCrewSpec).Adj .start c₁ :=
      Or.inl ⟨by simp [c₁, strictSharedCrewSpec], rfl, (CrewNode.canDepart_iff _ .start).mpr
        (Or.inl (by rw [CrewSpec.restDeadline_def]; simp [strictSharedCrewSpec])),
        by simp [c₁, strictSharedCrewSpec, ceilTime_eq_some_iff]⟩
    have ca₂ : (crewDigraph strictSharedCrewSpec).Adj c₁ c₂ :=
      Or.inr (Or.inl ⟨g₀, rfl, rfl, rfl, (CrewNode.canDepart_iff _ c₁).mpr
        (Or.inl (by rw [CrewSpec.restDeadline_def]; simp [c₁, strictSharedCrewSpec])),
        by simp [c₁, c₂]⟩)
    let p₀ : CrewRoute strictSharedCrewSpec :=
      ⟨c₂, by simp [c₂],
        ((ArrowWalk.nil (CrewNode.start : CrewNode strictSharedCrewSpec)).cons ⟨ca₁⟩).cons ⟨ca₂⟩⟩
    have hp₀_assign : crewAssign p₀ (Sum.inl ()) 2 = 1 :=
      crewAssign_eq_one_iff.mpr ⟨⟨c₁, c₂, ⟨ca₂⟩⟩, by simp [p₀],
        isCrewWorkingArc_iff.mpr ⟨ca₂, ⟨g₀.2, rfl, rfl⟩, by simp [c₁]⟩⟩
    have hp₀_cost : crewRouteCost p₀ = 5 := by
      rw [crewRouteCost_def]
      simp only [p₀, ArrowWalk.arrows_cons, ArrowWalk.arrows_nil, List.nil_append, List.map_append,
        List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero]
      have hc1 : crewArcCost strictSharedCrewSpec ca₁ = 2 := by
        rw [crewArcCost_of_loc_ne _ ca₁ (by simp [c₁, strictSharedCrewSpec])]; rfl
      have hc2 : crewArcCost strictSharedCrewSpec ca₂ = 3 := by
        rw [crewArcCost_of_loc_eq_some _ ca₂ rfl (g := g₀) rfl]; rfl
      linarith
    let fspecL := poolFires fires₁ fires₂ (Sum.inl ())
    let s₁₀₀ : {s : ℝ // s ∈ fspecL.states} := ⟨100, by simp [fspecL, fires₁, strictFireSpec1]⟩
    let s₀ : {s : ℝ // s ∈ fspecL.states} := ⟨0, by simp [fspecL, fires₁, strictFireSpec1]⟩
    let fl₁ : FireNode fspecL := .later s₁₀₀ ⟨0, by omega⟩
    let fl₂ : FireNode fspecL := .later s₀ ⟨1, by omega⟩
    have htrL1 : ceilState fspecL.states fspecL.states_nonempty
        (fspecL.transition (FireNode.start : FireNode fspecL).time
          (FireNode.start : FireNode fspecL).state 0) = fl₁.state := by
      change ceilState strictFireSpec1.states _ (strictFireSpec1.transition 1 100 0) = 100
      rw [show strictFireSpec1.transition 1 100 0 = 100 from rfl]
      exact ceilState_eq_self_of_mem strictFireSpec1.states_nonempty 100 (by simp [strictFireSpec1])
    have htrL2 : ceilState fspecL.states fspecL.states_nonempty
        (fspecL.transition fl₁.time fl₁.state 2) = fl₂.state := by
      change ceilState strictFireSpec1.states _ (strictFireSpec1.transition 2 100 2) = 0
      rw [show strictFireSpec1.transition 2 100 2 = 0 from rfl]
      exact ceilState_eq_self_of_mem strictFireSpec1.states_nonempty 0 (by simp [strictFireSpec1])
    have faL1 : (fireDigraph fspecL).Adj .start fl₁ := ⟨by simp [fl₁], 0, by omega, htrL1⟩
    have faL2 : (fireDigraph fspecL).Adj fl₁ fl₂ := ⟨by simp [fl₁, fl₂], 2, le_rfl, htrL2⟩
    let qL : FirePlan (poolFires fires₁ fires₂ (Sum.inl ())) :=
      ⟨fl₂, rfl, ((ArrowWalk.nil (FireNode.start : FireNode fspecL)).cons ⟨faL1⟩).cons ⟨faL2⟩⟩
    have hqL_dem1 : fireDemand qL 1 = 0 := by
      have ha₁ : (⟨.start, fl₁, ⟨faL1⟩⟩ : Σ u v, (fireDigraph fspecL).AdjHom u v) ∈
          qL.walk.arrows := by
        simp only [qL, ArrowWalk.arrows_cons, ArrowWalk.arrows_nil, List.nil_append,
          List.mem_append, List.mem_singleton]; exact Or.inl trivial
      exact (fireDemand_eq_of_mem_arrows qL ha₁ rfl).trans
        (Nat.eq_zero_of_le_zero ((fireArcReqCrews_spec faL1).2.2 0 htrL1))
    have hqL_cost : firePlanCost qL = 0 := by
      rw [firePlanCost_def]
      simp only [qL, ArrowWalk.arrows_cons, ArrowWalk.arrows_nil, List.nil_append, List.map_append,
        List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero]
      rw [fireArcCost_def, fireArcCost_def]
      dsimp only [fspecL, poolFires, fires₁, strictFireSpec1, fl₁, fl₂, s₁₀₀, s₀]
      simp only [FireNode.time_start, FireNode.state_start, liftFireSpecBudget_initState,
        liftFireSpecBudget_states, Fin.zero_eta, Fin.isValue, liftFireSpecBudget_stageCost,
        OfNat.one_ne_ofNat, ↓reduceIte, add_zero, Fin.mk_one, liftFireSpecBudget_terminalCost,
        zero_add]; exact ite_eq_right_iff.mpr fun _ ↦ rfl
    let qR : FirePlan (poolFires fires₁ fires₂ (Sum.inr ())) :=
      poolFirePlanRight fires₁ fires₂ () q₂
    have hqR_cost : firePlanCost qR = 10 := by
      change firePlanCost (liftFirePlan (fires₂ ()) _ q₂) = 10
      rw [liftFirePlan_cost, hq₂_cost]; rfl
    let zS : ∀ j : Fin (1 + 1), CrewRoute (crewsShared j) → ℝ := fun _ p ↦ if p = p₀ then 1 else 0
    let yS : ∀ g : Unit ⊕ Unit, FirePlan (poolFires fires₁ fires₂ g) → ℝ
      | .inl () => fun q ↦ if q = qL then 1 else 0
      | .inr () => fun q ↦ if q = qR then 1 else 0
    have hipS : IsSetPartitionIPFeasible crewsShared (poolFires fires₁ fires₂) zS yS := by
      rw [isSetPartitionIPFeasible_def, isSetPartitionLPFeasible_def]
      refine ⟨⟨?_, fun _ ↦ by simp [zS], ?_,
        fun _ _ ↦ by dsimp only [zS]; split_ifs <;> norm_num, ?_⟩,
        fun _ _ ↦ by dsimp only [zS]; split_ifs <;> simp, ?_⟩
      · rintro (u | u) <;> cases u <;> dsimp only [yS] <;>
          simp_rw [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      · rintro (u | u) t ht1 ht2 <;> cases u
        · rw [show (∑ q, (fireDemand q t : ℝ) * yS (Sum.inl ()) q) = (fireDemand qL t : ℝ) by
              dsimp only [yS]; simp_rw [mul_boole, Finset.sum_ite_eq', Finset.mem_univ, ite_true],
            show (∑ j : Fin (1 + 1), ∑ p : CrewRoute (crewsShared j),
              (crewAssign p (Sum.inl ()) t : ℝ) * zS j p) =
              2 * (crewAssign p₀ (Sum.inl ()) t : ℝ) by
              simp [zS, mul_ite, Fin.sum_univ_two, two_mul]]
          rcases (by omega : t = 1 ∨ t = 2) with rfl | rfl
          · rw [hqL_dem1]; simp
          · have hd2 : (fireDemand qL 2 : ℝ) ≤ 2 := by exact_mod_cast fireDemand_le qL 2
            have hp2 : (crewAssign p₀ (Sum.inl ()) 2 : ℝ) = 1 := by exact_mod_cast hp₀_assign
            linarith
        · have hd0 : fireDemand qR t = 0 := by
            change fireDemand (liftFirePlan (fires₂ ()) _ q₂) t = 0
            rw [liftFirePlan_demand]; exact hq₂_dem t (by omega)
          rw [show (∑ q, (fireDemand q t : ℝ) * yS (Sum.inr ()) q) = 0 by
            dsimp only [yS]; simp_rw [mul_boole, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
            exact Nat.cast_eq_zero.mpr hd0]
          exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
            mul_nonneg (Nat.cast_nonneg _) (by dsimp only [zS]; split_ifs <;> norm_num)
      · rintro (u | u) _ <;> cases u <;> dsimp only [yS] <;> split_ifs <;> norm_num
      · rintro (u | u) _ <;> cases u <;> dsimp only [yS] <;> split_ifs <;> simp
    have hobjS : setPartitionObj crewsShared (poolFires fires₁ fires₂) zS yS = 20 := by
      rw [setPartitionObj_def]
      have hc : (∑ j : Fin (1 + 1), ∑ p : CrewRoute (crewsShared j), crewRouteCost p * zS j p) =
          10 := by
        rw [Fin.sum_univ_two]
        dsimp only [zS]
        simp only [Fin.isValue, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte, mul_one, hp₀_cost]
        norm_num
      have hf : (∑ g : Unit ⊕ Unit, ∑ q, firePlanCost q * yS g q) = 10 := by
        rw [Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit), Fintype.sum_unique (ι := Unit)]
        change (∑ q, firePlanCost q * yS (.inl ()) q) + (∑ q, firePlanCost q * yS (.inr ()) q) = 10
        dsimp only [yS]; simp_rw [mul_boole, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        linarith
      linarith
    exact (setPartitionIPVal_le_of_feasible hipS).trans_eq hobjS
  have hSharedLP : setPartitionLPVal crewsShared (poolFires fires₁ fires₂) ≤ 20 := by
    obtain ⟨z₁, y₁, hz₁⟩ := hfeas₁; obtain ⟨z₂, y₂, hz₂⟩ := hfeas₂
    obtain ⟨z', hz', _⟩ := exists_setPartitionIP_of_jurisdiction_subset hsub hcompat.1 hcompat.2.1
      hcompat.2.2.1 hcompat.2.2.2.1 hcompat.2.2.2.2.1 hcompat.2.2.2.2.2.1 hcompat.2.2.2.2.2.2.1
      hcompat.2.2.2.2.2.2.2.1 hcompat.2.2.2.2.2.2.2.2 (isSetPartitionIPFeasible_pool hz₁ hz₂)
    exact (setPartitionLPVal_le_setPartitionIPVal ⟨z', _, hz'⟩).trans hSharedIP
  exact ⟨crews₁, fires₁, crews₂, fires₂, crewsShared, hfeas₁, hfeas₂, ⟨hsub, hcompat⟩,
    by linarith, by linarith⟩

end Papers.arxiv_2605_04510
