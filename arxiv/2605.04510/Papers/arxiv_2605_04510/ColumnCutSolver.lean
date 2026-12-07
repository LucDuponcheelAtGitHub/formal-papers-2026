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

public import Papers.arxiv_2605_04510.FilteredPricing
public import Papers.arxiv_2605_04510.MasterLP
public import Papers.arxiv_2605_04510.TopologicalPricing

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Topological Pricing, Two-Sided Column Generation, and Step-1 Column-and-Cut Solver

Formalizes branch- and capacity-filtered topological shortest-path pricing with Proposition 2
robust-cut arc weights and Farkas dual-ray pricing (`priceCrewNegReducedCost`,
`priceFireNegReducedCost`, `priceCrewRayViol`, `priceFireRayViol`), literal two-sided column
generation (`twoSidedCG`, `twoSidedCG_none_iff`, Algorithm 1), and the alternating Step-1
column-and-cut loop (`step1CGAndCuts`, `step1CGAndCuts_none_iff`, Algorithm 2 Steps 1.a–1.b) for
`arXiv:2605.04510v2` under standard Lean axioms.

## Main definitions

- `Papers.arxiv_2605_04510.priceCrewNegReducedCost`,
  `Papers.arxiv_2605_04510.priceFireNegReducedCost`,
  `Papers.arxiv_2605_04510.priceCrewRayViol`,
  `Papers.arxiv_2605_04510.priceFireRayViol`
- `Papers.arxiv_2605_04510.CgOptSol`, `Papers.arxiv_2605_04510.twoSidedCG`
- `Papers.arxiv_2605_04510.Step1CutSol`, `Papers.arxiv_2605_04510.step1CGAndCuts`

## Main results

- `Papers.arxiv_2605_04510.priceCrewNegReducedCost_eq_none_iff`,
  `Papers.arxiv_2605_04510.priceFireNegReducedCost_eq_none_iff`,
  `Papers.arxiv_2605_04510.priceCrewRayViol_eq_none_iff`,
  `Papers.arxiv_2605_04510.priceFireRayViol_eq_none_iff`
- `Papers.arxiv_2605_04510.twoSidedCG_none_iff`
- `Papers.arxiv_2605_04510.step1CGAndCuts_none_iff`

## Source correspondence

Corresponds to Section 5.1 (Algorithm 1), Section 5.2, Section 5.5 (Algorithm 2 Steps 1.a and
1.b), and Appendix B.1 (Algorithms 3–5) of `main.tex` (`arXiv:2605.04510v2`).

## Formalization notes

`twoSidedCG` implements Algorithm 1 using exact Farkas dual-ray pricing (`priceCrewRayViol` and
`priceFireRayViol` over `RmpCutDualRayWitness` from `MasterLP`) rather than Algorithm 1's finite
`Big-M'` scaling heuristic; sufficient-scale finite-`M'` ray-scaling progress is proved separately
in `ColumnGeneration.lean`.
-/

public section

namespace Papers.arxiv_2605_04510

open Finset TauCeti

/-! ### 1. Topological Shortest-Path Pricing with Robust Cut Arc Weights -/

section TopologicalPricingHelpers

private theorem walkCost_crewWalkOfFiltered' {T J : ℕ} {G : Type*} {spec : CrewSpec T G}
    {B : List (BranchConstraint G T J)} {j : Fin J}
    (c : ∀ {u v : CrewNode spec}, (crewDigraph spec).Adj u v → ℝ)
    {u v : CrewNode spec} (w : ArrowWalk (filteredCrewDigraph spec B j).AdjHom u v) :
    walkCost (fun {x y} (h : (filteredCrewDigraph spec B j).Adj x y) ↦
      c (filteredCrewDigraph_adj.mp h).1) w = walkCost c (crewWalkOfFiltered w) := by
  rw [walkCost_def, walkCost_def]; exact arrows_sum_crewWalkOfFiltered c w

private theorem walkCost_fireWalkOfFiltered' {T J : ℕ} {G : Type*} {spec : FireSpec T J}
    {B : List (BranchConstraint G T J)} {cap : ℕ → ℕ} {g : G}
    (c : ∀ {u v : FireNode spec}, (fireDigraph spec).Adj u v → ℝ)
    {u v : FireNode spec} (w : ArrowWalk (filteredFireDigraph spec B cap g).AdjHom u v) :
    walkCost (fun {x y} (h : (filteredFireDigraph spec B cap g).Adj x y) ↦
      c (filteredFireDigraph_adj.mp h).choose) w = walkCost c (fireWalkOfFiltered w) := by
  rw [walkCost_def, walkCost_def]; exact arrows_sum_fireWalkOfFiltered c w

private noncomputable def dagMinDistWithOffset {V : Type*} [Fintype V] (T : ℕ)
    (D : Digraph V) (τ : V → ℕ) (c : ∀ {u v}, D.Adj u v → ℝ) (s : V)
    (sinkPred : V → Prop) (offset : ℝ) : WithTop ℝ := by
  classical
  exact WithTop.map (· + offset)
    ((Finset.univ.filter sinkPred).inf fun v ↦ topologicalScan D τ c s (T + 1) v)

private theorem exists_walk_lt_zero_of_dagMinDist_lt {V : Type*} [Fintype V] (T : ℕ)
    (D : Digraph V) (τ : V → ℕ) (hτ : ∀ u v, D.Adj u v → τ u < τ v)
    (hτ_le : ∀ v, τ v ≤ T + 1) (c : ∀ {u v}, D.Adj u v → ℝ) (s : V)
    (sinkPred : V → Prop) (offset : ℝ)
    (hneg : dagMinDistWithOffset T D τ c s sinkPred offset < (0 : ℝ)) :
    ∃ (v : V), sinkPred v ∧ ∃ w : ArrowWalk D.AdjHom s v, walkCost c w + offset < 0 := by
  classical
  let sinks := Finset.univ.filter sinkPred
  let dist := fun v ↦ topologicalScan D τ c s (T + 1) v
  have hlt : sinks.inf dist < ⊤ := by
    cases hinf : sinks.inf dist with
    | top =>
      have hneg' : WithTop.map (· + offset) (sinks.inf dist) < (0 : ℝ) := hneg
      rw [hinf] at hneg'; simp at hneg'
    | coe r => exact WithTop.coe_lt_top r
  have hne : sinks.Nonempty := by
    by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have htop : sinks.inf dist = ⊤ := by simp [hempty]
    exact lt_irrefl (⊤ : WithTop ℝ) (htop ▸ hlt)
  obtain ⟨v, hv_mem, hv_eq⟩ := Finset.exists_mem_eq_inf sinks hne dist
  have hscan : dist v = topologicalShortestDist D τ hτ c s v :=
    topologicalScan_eq_topologicalShortestDist D τ hτ c s (T + 1) (hτ_le v)
  obtain ⟨w, hw⟩ := exists_walk_eq_topologicalShortestDist D τ hτ c s v
    (by rw [← hscan, ← hv_eq]; exact hlt)
  refine ⟨v, (Finset.mem_filter.mp hv_mem).2, w, ?_⟩
  have hmap : WithTop.map (· + offset) (walkCost c w : WithTop ℝ) < ((0 : ℝ) : WithTop ℝ) := by
    rw [← hw, ← hscan, ← hv_eq]; exact hneg
  simpa only [WithTop.map_coe, WithTop.coe_lt_coe] using hmap

private theorem zero_le_walkCost_of_not_dagMinDist_lt {V : Type*} [Fintype V] (T : ℕ)
    (D : Digraph V) (τ : V → ℕ) (hτ : ∀ u v, D.Adj u v → τ u < τ v)
    (hτ_le : ∀ v, τ v ≤ T + 1) (c : ∀ {u v}, D.Adj u v → ℝ) (s : V)
    (sinkPred : V → Prop) (offset : ℝ)
    (hnneg : ¬dagMinDistWithOffset T D τ c s sinkPred offset < (0 : ℝ))
    {v : V} (hv : sinkPred v) (w : ArrowWalk D.AdjHom s v) :
    0 ≤ walkCost c w + offset := by
  classical
  let sinks := Finset.univ.filter sinkPred
  let dist := fun v ↦ topologicalScan D τ c s (T + 1) v
  have hle_walk : sinks.inf dist ≤ (walkCost c w : WithTop ℝ) := by
    refine (Finset.inf_le (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩)).trans ?_
    dsimp only [dist]; rw [topologicalScan_eq_topologicalShortestDist D τ hτ c s (T + 1) (hτ_le v)]
    exact topologicalShortestDist_le_walkCost D τ hτ c w
  have hmap_le : WithTop.map (· + offset) (sinks.inf dist) ≤
      ((walkCost c w + offset : ℝ) : WithTop ℝ) := by
    cases hinf : sinks.inf dist with
    | top => rw [hinf] at hle_walk; exact absurd hle_walk (not_le_of_gt (WithTop.coe_lt_top _))
    | coe r =>
      rw [hinf, WithTop.coe_le_coe] at hle_walk
      simp only [WithTop.map_coe, WithTop.coe_le_coe]; linarith
  exact WithTop.coe_le_coe.mp ((not_lt.mp hnneg).trans hmap_le)

private noncomputable def priceDagMinLt {V : Type*} [Fintype V] (T : ℕ)
    (D : Digraph V) (τ : V → ℕ) (hτ : ∀ u v, D.Adj u v → τ u < τ v)
    (hτ_le : ∀ v, τ v ≤ T + 1) (c : ∀ {u v}, D.Adj u v → ℝ) (s : V)
    (sinkPred : V → Prop) (offset : ℝ) :
    Option {v : V // sinkPred v ∧ ∃ w : ArrowWalk D.AdjHom s v, walkCost c w + offset < 0} := by
  classical
  exact if hneg : dagMinDistWithOffset T D τ c s sinkPred offset < (0 : ℝ) then
    let hex := exists_walk_lt_zero_of_dagMinDist_lt T D τ hτ hτ_le c s sinkPred offset hneg
    some ⟨Classical.choose hex, Classical.choose_spec hex⟩
  else none

private theorem priceDagMinLt_eq_none_iff {V : Type*} [Fintype V] (T : ℕ)
    (D : Digraph V) (τ : V → ℕ) (hτ : ∀ u v, D.Adj u v → τ u < τ v)
    (hτ_le : ∀ v, τ v ≤ T + 1) (c : ∀ {u v}, D.Adj u v → ℝ) (s : V)
    (sinkPred : V → Prop) (offset : ℝ) :
    priceDagMinLt T D τ hτ hτ_le c s sinkPred offset = none ↔
      ∀ {v : V}, sinkPred v → ∀ w : ArrowWalk D.AdjHom s v, 0 ≤ walkCost c w + offset := by
  classical
  rw [priceDagMinLt]; split_ifs with hneg
  · refine ⟨fun h ↦ (by cases h), fun hall ↦ ?_⟩
    obtain ⟨_, hv, w, hlt⟩ :=
      exists_walk_lt_zero_of_dagMinDist_lt T D τ hτ hτ_le c s sinkPred offset hneg
    exact absurd (hall hv w) (not_le_of_gt hlt)
  · exact ⟨fun _ _ hv w ↦
      zero_le_walkCost_of_not_dagMinDist_lt T D τ hτ hτ_le c s sinkPred offset hneg hv w,
      fun _ ↦ rfl⟩

private theorem list_sum_map_add_local {α : Type*} (l : List α) (f g : α → ℝ) :
    (l.map (fun x ↦ f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with | nil => simp | cons _ _ ih => simp [ih]; ring

private theorem list_sum_map_sub_local {α : Type*} (l : List α) (f g : α → ℝ) :
    (l.map (fun x ↦ f x - g x)).sum = (l.map f).sum - (l.map g).sum := by
  induction l with | nil => simp | cons _ _ ih => simp [ih]; ring

private theorem list_sum_map_const_mul {α : Type*} (l : List α) (r : ℝ) (f : α → ℝ) :
    (l.map (fun x ↦ r * f x)).sum = r * (l.map f).sum := by
  induction l with | nil => simp | cons _ _ ih => simp [ih]; ring

private noncomputable def crewPricingArcCostZeroBase {T : ℕ} {G : Type*} (spec : CrewSpec T G)
    (ρ : G → ℕ → ℝ) {n₁ n₂ : CrewNode spec} (_h : (crewDigraph spec).Adj n₁ n₂) : ℝ := by
  classical
  exact if hg : ∃ g : G, IsCrewWorkingArc spec n₁ n₂ g n₁.time then
    -ρ (Classical.choose hg) n₁.time else 0

private theorem crewPricingArcCostZeroBase_eq {T : ℕ} {G : Type*} (spec : CrewSpec T G)
    (ρ : G → ℕ → ℝ) {n₁ n₂ : CrewNode spec} (h : (crewDigraph spec).Adj n₁ n₂) :
    crewPricingArcCostZeroBase spec ρ h = crewPricingArcCost spec ρ h - crewArcCost spec h := by
  classical rw [crewPricingArcCostZeroBase, crewPricingArcCost_def]; split_ifs <;> ring

private noncomputable def crewFilteredArcCost {T J : ℕ} {G : Type*} [Fintype G]
    (spec : CrewSpec T G) (U : Finset (RobustCut G J)) (ρ : G → ℕ → ℝ)
    (α : RobustCut G J → ℝ) (j : Fin J) (baseScale : ℝ)
    {n₁ n₂ : CrewNode spec} (h : (crewDigraph spec).Adj n₁ n₂) : ℝ := by
  classical
  exact baseScale * crewArcCost spec h + crewPricingArcCostZeroBase spec ρ h +
    ∑ u ∈ U, ∑ g : G, @ite ℝ (IsCrewWorkingArc spec n₁ n₂ g u.time)
      (Classical.propDecidable _) (α u * (u.crewCoeff g j 1 - u.crewCoeff g j 0)) 0

private noncomputable def crewCutOffset {J : ℕ} {G : Type*} [Fintype G]
    (U : Finset (RobustCut G J)) (α : RobustCut G J → ℝ) (j : Fin J) (π : Fin J → ℝ) : ℝ :=
  (∑ u ∈ U, α u * ∑ g : G, u.crewCoeff g j 0) - π j

private noncomputable def crewFilteredCost {T J : ℕ} {G : Type*} [Fintype G]
    (crews : Fin J → CrewSpec T G) (U : Finset (RobustCut G J))
    (ρ : G → ℕ → ℝ) (π : Fin J → ℝ) (α : RobustCut G J → ℝ) (j : Fin J)
    (baseScale : ℝ) (p : CrewRoute (crews j)) : ℝ :=
  baseScale * crewRouteCost p -
    ∑ g : G, ∑ t ∈ Icc 1 T, (crewAssign p g t : ℝ) * ρ g t +
    ∑ u ∈ U, α u * u.crewTerm j p - π j

private theorem walkCost_crewFilteredArcCost_eq {T J : ℕ} {G : Type*} [Fintype G]
    (crews : Fin J → CrewSpec T G) (U : Finset (RobustCut G J))
    (ρ : G → ℕ → ℝ) (π : Fin J → ℝ) (α : RobustCut G J → ℝ) (j : Fin J) (baseScale : ℝ)
    (p : CrewRoute (crews j)) :
    walkCost (crewFilteredArcCost (crews j) U ρ α j baseScale) p.walk +
        crewCutOffset U α j π = crewFilteredCost crews U ρ π α j baseScale p := by
  classical
  let spec := crews j
  have h1 : walkCost (crewFilteredArcCost spec U ρ α j baseScale) p.walk =
      baseScale * crewRouteCost p +
        (walkCost (crewPricingArcCost spec ρ) p.walk - crewRouteCost p) +
        (p.walk.arrows.map (fun a ↦ ∑ u ∈ U, ∑ g : G,
          @ite ℝ (IsCrewWorkingArc spec a.1 a.2.1 g u.time) (Classical.propDecidable _)
            (α u * (u.crewCoeff g j 1 - u.crewCoeff g j 0)) 0)).sum := by
    rw [walkCost_def]; simp_rw [crewFilteredArcCost]
    rw [list_sum_map_add_local, list_sum_map_add_local, list_sum_map_const_mul, ← crewRouteCost_def]
    congr 1; congr 1; simp_rw [crewPricingArcCostZeroBase_eq]
    rw [list_sum_map_sub_local, ← walkCost_def, ← crewRouteCost_def]
  have h2 := walkCost_crewPricingArcCost_eq crews ρ π j p; rw [crewReducedCost_def] at h2
  have h3 := robustCut_crew_pricing_cost_identity U id α j p; dsimp only [id_eq] at h3
  have h4 : (p.walk.arrows.map (fun a ↦ crewArcCost spec a.2.2.down +
      ∑ u ∈ U, ∑ g : G, @ite ℝ (IsCrewWorkingArc spec a.1 a.2.1 g u.time)
        (Classical.propDecidable _) (α u * (u.crewCoeff g j 1 - u.crewCoeff g j 0)) 0)).sum =
      crewRouteCost p + (p.walk.arrows.map (fun a ↦ ∑ u ∈ U, ∑ g : G,
        @ite ℝ (IsCrewWorkingArc spec a.1 a.2.1 g u.time) (Classical.propDecidable _)
          (α u * (u.crewCoeff g j 1 - u.crewCoeff g j 0)) 0)).sum := by
    rw [list_sum_map_add_local, ← crewRouteCost_def]
  rw [h4] at h3; dsimp [crewCutOffset, crewFilteredCost]; linarith

private noncomputable def fireFilteredArcCost {T J : ℕ} {G : Type*}
    (spec : FireSpec T J) (U : Finset (RobustCut G J)) (ρ : ℕ → ℝ)
    (α : RobustCut G J → ℝ) (g : G) (baseScale : ℝ)
    {n₁ n₂ : FireNode spec} (h : (fireDigraph spec).Adj n₁ n₂) : ℝ := by
  classical
  exact baseScale * fireArcCost h + (fireArcReqCrews h : ℝ) * ρ n₁.time +
    ∑ u ∈ U.filter (fun u ↦ 1 ≤ u.time ∧ u.time ≤ T),
      if u.time = n₁.time then α u * u.fireCoeff g (fireArcReqCrews h) else 0

private noncomputable def fireCutOffset {J : ℕ} {G : Type*} (T : ℕ)
    (U : Finset (RobustCut G J)) (α : RobustCut G J → ℝ) (g : G) (σ : G → ℝ) : ℝ := by
  classical
  exact (∑ u ∈ U.filter (fun u ↦ ¬(1 ≤ u.time ∧ u.time ≤ T)), α u * u.fireCoeff g 0) - σ g

private noncomputable def fireFilteredCost {T J : ℕ} {G : Type*}
    (fires : G → FireSpec T J) (U : Finset (RobustCut G J))
    (ρ : G → ℕ → ℝ) (σ : G → ℝ) (α : RobustCut G J → ℝ) (g : G)
    (baseScale : ℝ) (q : FirePlan (fires g)) : ℝ :=
  baseScale * firePlanCost q +
    ∑ t ∈ Icc 1 T, (fireDemand q t : ℝ) * ρ g t +
    ∑ u ∈ U, α u * u.fireTerm g q - σ g

private theorem walkCost_fireFilteredArcCost_eq {T J : ℕ} {G : Type*}
    (fires : G → FireSpec T J) (U : Finset (RobustCut G J))
    (ρ : G → ℕ → ℝ) (σ : G → ℝ) (α : RobustCut G J → ℝ) (g : G) (baseScale : ℝ)
    (q : FirePlan (fires g)) :
    walkCost (fireFilteredArcCost (fires g) U (ρ g) α g baseScale) q.walk +
        fireCutOffset T U α g σ = fireFilteredCost fires U ρ σ α g baseScale q := by
  classical
  let spec := fires g
  let Uin := U.filter (fun u ↦ 1 ≤ u.time ∧ u.time ≤ T)
  let Uout := U.filter (fun u ↦ ¬(1 ≤ u.time ∧ u.time ≤ T))
  have h1 : walkCost (fireFilteredArcCost spec U (ρ g) α g baseScale) q.walk =
      baseScale * firePlanCost q +
        (walkCost (firePricingArcCost spec (ρ g)) q.walk - firePlanCost q) +
        (q.walk.arrows.map (fun a ↦ ∑ u ∈ Uin,
          if u.time = a.1.time then
            α u * u.fireCoeff g (fireArcReqCrews a.2.2.down) else 0)).sum := by
    rw [walkCost_def]; simp_rw [fireFilteredArcCost]
    rw [list_sum_map_add_local, list_sum_map_add_local, list_sum_map_const_mul, ← firePlanCost_def]
    congr 1; congr 1
    have hsub : (q.walk.arrows.map (fun a ↦ (fireArcReqCrews a.2.2.down : ℝ) * ρ g a.1.time)).sum =
        (q.walk.arrows.map (fun a ↦ firePricingArcCost spec (ρ g) a.2.2.down -
          fireArcCost a.2.2.down)).sum :=
      congrArg List.sum (List.map_congr_left fun a _ ↦ by rw [firePricingArcCost_def]; ring)
    rw [hsub, list_sum_map_sub_local, ← walkCost_def, ← firePlanCost_def]
  have h2 := walkCost_firePricingArcCost_eq fires ρ σ g q; rw [fireReducedCost_def] at h2
  have h3 := robustCut_fire_pricing_cost_identity Uin id
    (fun u hu ↦ (mem_filter.mp hu).2) α g q; dsimp only [id_eq] at h3
  have h4 : (q.walk.arrows.map (fun a ↦ fireArcCost a.2.2.down +
      ∑ u ∈ Uin, if u.time = a.1.time then
        α u * u.fireCoeff g (fireArcReqCrews a.2.2.down) else 0)).sum =
      firePlanCost q + (q.walk.arrows.map (fun a ↦ ∑ u ∈ Uin,
        if u.time = a.1.time then
          α u * u.fireCoeff g (fireArcReqCrews a.2.2.down) else 0)).sum := by
    rw [list_sum_map_add_local, ← firePlanCost_def]
  rw [h4] at h3
  have hout : ∑ u ∈ Uout, α u * u.fireTerm g q = ∑ u ∈ Uout, α u * u.fireCoeff g 0 :=
    Finset.sum_congr rfl fun u hu ↦ by
      rw [robustCut_fireTerm_eq, fireDemand_eq_zero_of_not_mem_Icc q (by
        have hnot := (mem_filter.mp hu).2; simp only [Set.mem_Icc]; omega)]
  have hsplit : ∑ u ∈ U, α u * u.fireTerm g q =
      (∑ u ∈ Uin, α u * u.fireTerm g q) + ∑ u ∈ Uout, α u * u.fireTerm g q :=
    (Finset.sum_filter_add_sum_filter_not U (fun u ↦ 1 ≤ u.time ∧ u.time ≤ T)
      (fun u ↦ α u * u.fireTerm g q)).symm
  dsimp [fireCutOffset, fireFilteredCost]; linarith

private noncomputable def priceCrewWithBase {T J : ℕ} {G : Type*} [Fintype G]
    (crews : Fin J → CrewSpec T G) (B : List (BranchConstraint G T J))
    (U : Finset (RobustCut G J)) (ρ : G → ℕ → ℝ) (π : Fin J → ℝ)
    (α : RobustCut G J → ℝ) (j : Fin J) (baseScale : ℝ) :
    Option {p : CrewRoute (crews j) //
      crewBranchAdmissible crews B j p ∧ crewFilteredCost crews U ρ π α j baseScale p < 0} :=
  let c : ∀ {u v : CrewNode (crews j)}, (filteredCrewDigraph (crews j) B j).Adj u v → ℝ :=
    fun h ↦ crewFilteredArcCost (crews j) U ρ α j baseScale (filteredCrewDigraph_adj.mp h).1
  (priceDagMinLt T (filteredCrewDigraph (crews j) B j) CrewNode.time
    (fun _ _ h ↦ filteredCrewDigraph_time_lt h) CrewNode.time_le_succ c .start
    (fun v ↦ v.time = T + 1) (crewCutOffset U α j π)).map fun ⟨v, hv, hex⟩ ↦
      let w := Classical.choose hex; let hw := Classical.choose_spec hex
      let p : CrewRoute (crews j) := ⟨v, hv, crewWalkOfFiltered w⟩
      ⟨p, crewRoute_admissible_of_filteredWalk crews B j hv w, by
        have := walkCost_crewWalkOfFiltered' (crewFilteredArcCost (crews j) U ρ α j baseScale) w
        have := walkCost_crewFilteredArcCost_eq crews U ρ π α j baseScale p; linarith⟩

private theorem priceCrewWithBase_eq_none_iff {T J : ℕ} {G : Type*} [Fintype G]
    (crews : Fin J → CrewSpec T G) (B : List (BranchConstraint G T J))
    (U : Finset (RobustCut G J)) (ρ : G → ℕ → ℝ) (π : Fin J → ℝ)
    (α : RobustCut G J → ℝ) (j : Fin J) (baseScale : ℝ) :
    priceCrewWithBase crews B U ρ π α j baseScale = none ↔
      ∀ p : CrewRoute (crews j), crewBranchAdmissible crews B j p →
        0 ≤ crewFilteredCost crews U ρ π α j baseScale p := by
  rw [priceCrewWithBase, Option.map_eq_none_iff, priceDagMinLt_eq_none_iff]
  refine ⟨fun h p hadm ↦ ?_, fun h {v} hv w ↦ ?_⟩
  · obtain ⟨w, hw⟩ := exists_filteredWalk_of_crewBranchAdmissible crews B j p hadm
    have := h p.target_time w
    have := walkCost_crewWalkOfFiltered' (crewFilteredArcCost (crews j) U ρ α j baseScale) w
    have := walkCost_crewFilteredArcCost_eq crews U ρ π α j baseScale p
    rw [hw] at *; linarith
  · let p : CrewRoute (crews j) := ⟨v, hv, crewWalkOfFiltered w⟩
    have := h p (crewRoute_admissible_of_filteredWalk crews B j hv w)
    have := walkCost_crewWalkOfFiltered' (crewFilteredArcCost (crews j) U ρ α j baseScale) w
    have := walkCost_crewFilteredArcCost_eq crews U ρ π α j baseScale p; linarith

private noncomputable def priceFireWithBase {T J : ℕ} {G : Type*}
    (fires : G → FireSpec T J) (B : List (BranchConstraint G T J)) (cap : G → ℕ → ℕ)
    (U : Finset (RobustCut G J)) (ρ : G → ℕ → ℝ) (σ : G → ℝ)
    (α : RobustCut G J → ℝ) (g : G) (baseScale : ℝ) :
    Option {q : FirePlan (fires g) //
      fireBranchCapAdmissible fires B cap g q ∧
      fireFilteredCost fires U ρ σ α g baseScale q < 0} :=
  let c : ∀ {u v : FireNode (fires g)}, (filteredFireDigraph (fires g) B (cap g) g).Adj u v → ℝ :=
    fun h ↦ fireFilteredArcCost (fires g) U (ρ g) α g baseScale
      (filteredFireDigraph_adj.mp h).choose
  (priceDagMinLt T (filteredFireDigraph (fires g) B (cap g) g) FireNode.time
    (fun _ _ h ↦ filteredFireDigraph_time_lt h) FireNode.time_le_succ c .start
    (fun v ↦ v.time = T + 1) (fireCutOffset T U α g σ)).map fun ⟨v, hv, hex⟩ ↦
      let w := Classical.choose hex; let hw := Classical.choose_spec hex
      let q : FirePlan (fires g) := ⟨v, hv, fireWalkOfFiltered w⟩
      ⟨q, firePlan_admissible_of_filteredWalk fires B cap g hv w, by
        have := walkCost_fireWalkOfFiltered'
          (fireFilteredArcCost (fires g) U (ρ g) α g baseScale) w
        have := walkCost_fireFilteredArcCost_eq fires U ρ σ α g baseScale q; linarith⟩

private theorem priceFireWithBase_eq_none_iff {T J : ℕ} {G : Type*}
    (fires : G → FireSpec T J) (B : List (BranchConstraint G T J)) (cap : G → ℕ → ℕ)
    (U : Finset (RobustCut G J)) (ρ : G → ℕ → ℝ) (σ : G → ℝ)
    (α : RobustCut G J → ℝ) (g : G) (baseScale : ℝ) :
    priceFireWithBase fires B cap U ρ σ α g baseScale = none ↔
      ∀ q : FirePlan (fires g), fireBranchCapAdmissible fires B cap g q →
        0 ≤ fireFilteredCost fires U ρ σ α g baseScale q := by
  rw [priceFireWithBase, Option.map_eq_none_iff, priceDagMinLt_eq_none_iff]
  refine ⟨fun h q hadm ↦ ?_, fun h {v} hv w ↦ ?_⟩
  · obtain ⟨w, hw⟩ := exists_filteredWalk_of_fireBranchCapAdmissible fires B cap g q hadm
    have := h q.target_time w
    have := walkCost_fireWalkOfFiltered'
      (fireFilteredArcCost (fires g) U (ρ g) α g baseScale) w
    have := walkCost_fireFilteredArcCost_eq fires U ρ σ α g baseScale q
    rw [hw] at *; linarith
  · let q : FirePlan (fires g) := ⟨v, hv, fireWalkOfFiltered w⟩
    have := h q (firePlan_admissible_of_filteredWalk fires B cap g hv w)
    have := walkCost_fireWalkOfFiltered'
      (fireFilteredArcCost (fires g) U (ρ g) α g baseScale) w
    have := walkCost_fireFilteredArcCost_eq fires U ρ σ α g baseScale q; linarith

end TopologicalPricingHelpers

/-- Topological shortest-path crew pricing subproblem with robust-cut arc weights: returns an
admissible crew route of strictly negative `cutCrewReducedCost`, or `none` when all admissible
routes have nonnegative reduced cost. -/
noncomputable def priceCrewNegReducedCost {T J : ℕ} {G : Type*} [Fintype G]
    (crews : Fin J → CrewSpec T G) (B : List (BranchConstraint G T J))
    (U : Finset (RobustCut G J)) (ρ : G → ℕ → ℝ) (π : Fin J → ℝ)
    (α : RobustCut G J → ℝ) (j : Fin J) :
    Option {p : CrewRoute (crews j) //
      crewBranchAdmissible crews B j p ∧ cutCrewReducedCost crews U ρ π α j p < 0} :=
  (priceCrewWithBase crews B U ρ π α j 1).map fun ⟨p, hadm, hneg⟩ ↦
    ⟨p, hadm, by
      rw [crewFilteredCost, one_mul] at hneg
      rw [cutCrewReducedCost_def, crewReducedCost_def]; linarith⟩

/-- Characterization of `priceCrewNegReducedCost = none`: all admissible crew routes have
nonnegative cut-augmented reduced cost. -/
theorem priceCrewNegReducedCost_eq_none_iff {T J : ℕ} {G : Type*} [Fintype G]
    (crews : Fin J → CrewSpec T G) (B : List (BranchConstraint G T J))
    (U : Finset (RobustCut G J)) (ρ : G → ℕ → ℝ) (π : Fin J → ℝ)
    (α : RobustCut G J → ℝ) (j : Fin J) :
    priceCrewNegReducedCost crews B U ρ π α j = none ↔
      ∀ p : CrewRoute (crews j), crewBranchAdmissible crews B j p →
        0 ≤ cutCrewReducedCost crews U ρ π α j p := by
  rw [priceCrewNegReducedCost, Option.map_eq_none_iff, priceCrewWithBase_eq_none_iff]
  simp_rw [crewFilteredCost, one_mul, cutCrewReducedCost_def, crewReducedCost_def,
    add_sub_right_comm]

/-- Topological shortest-path fire pricing subproblem with capacity filter and robust-cut arc
weights: returns an admissible fire plan of strictly negative `cutFireReducedCost`, or `none`
when all admissible plans have nonnegative reduced cost. -/
noncomputable def priceFireNegReducedCost {T J : ℕ} {G : Type*}
    (fires : G → FireSpec T J) (B : List (BranchConstraint G T J)) (cap : G → ℕ → ℕ)
    (U : Finset (RobustCut G J)) (ρ : G → ℕ → ℝ) (σ : G → ℝ)
    (α : RobustCut G J → ℝ) (g : G) :
    Option {q : FirePlan (fires g) //
      fireBranchCapAdmissible fires B cap g q ∧ cutFireReducedCost fires U ρ σ α g q < 0} :=
  (priceFireWithBase fires B cap U ρ σ α g 1).map fun ⟨q, hadm, hneg⟩ ↦
    ⟨q, hadm, by
      rw [fireFilteredCost, one_mul] at hneg
      rw [cutFireReducedCost_def, fireReducedCost_def]; linarith⟩

/-- Characterization of `priceFireNegReducedCost = none`: all admissible fire plans have
nonnegative cut-augmented reduced cost. -/
theorem priceFireNegReducedCost_eq_none_iff {T J : ℕ} {G : Type*}
    (fires : G → FireSpec T J) (B : List (BranchConstraint G T J)) (cap : G → ℕ → ℕ)
    (U : Finset (RobustCut G J)) (ρ : G → ℕ → ℝ) (σ : G → ℝ)
    (α : RobustCut G J → ℝ) (g : G) :
    priceFireNegReducedCost fires B cap U ρ σ α g = none ↔
      ∀ q : FirePlan (fires g), fireBranchCapAdmissible fires B cap g q →
        0 ≤ cutFireReducedCost fires U ρ σ α g q := by
  rw [priceFireNegReducedCost, Option.map_eq_none_iff, priceFireWithBase_eq_none_iff]
  simp_rw [fireFilteredCost, one_mul, cutFireReducedCost_def, fireReducedCost_def,
    add_sub_right_comm]

/-- Topological shortest-path dual-ray crew pricing (zero base arc cost): returns an admissible
crew route violating the homogeneous dual-ray inequality (`0 < rayLHS`), or `none` certifying `≤ 0`
across all admissible crew routes. -/
noncomputable def priceCrewRayViol {T J : ℕ} {G : Type*} [Fintype G]
    (crews : Fin J → CrewSpec T G) (B : List (BranchConstraint G T J))
    (U : Finset (RobustCut G J)) (ρ : G → ℕ → ℝ) (π : Fin J → ℝ)
    (α : RobustCut G J → ℝ) (j : Fin J) :
    Option {p : CrewRoute (crews j) //
      crewBranchAdmissible crews B j p ∧
      0 < ∑ g : G, ∑ t ∈ Icc 1 T, (crewAssign p g t : ℝ) * ρ g t -
        ∑ u ∈ U, α u * u.crewTerm j p + π j} :=
  (priceCrewWithBase crews B U ρ π α j 0).map fun ⟨p, hadm, hneg⟩ ↦
    ⟨p, hadm, by rw [crewFilteredCost, zero_mul] at hneg; linarith⟩

/-- Characterization of `priceCrewRayViol = none`: all admissible crew routes satisfy the
homogeneous dual-ray inequality `≤ 0`. -/
theorem priceCrewRayViol_eq_none_iff {T J : ℕ} {G : Type*} [Fintype G]
    (crews : Fin J → CrewSpec T G) (B : List (BranchConstraint G T J))
    (U : Finset (RobustCut G J)) (ρ : G → ℕ → ℝ) (π : Fin J → ℝ)
    (α : RobustCut G J → ℝ) (j : Fin J) :
    priceCrewRayViol crews B U ρ π α j = none ↔
      ∀ p : CrewRoute (crews j), crewBranchAdmissible crews B j p →
        ∑ g : G, ∑ t ∈ Icc 1 T, (crewAssign p g t : ℝ) * ρ g t -
          ∑ u ∈ U, α u * u.crewTerm j p + π j ≤ 0 := by
  rw [priceCrewRayViol, Option.map_eq_none_iff, priceCrewWithBase_eq_none_iff]
  simp_rw [crewFilteredCost, zero_mul]
  exact ⟨fun h p hp ↦ by linarith [h p hp], fun h p hp ↦ by linarith [h p hp]⟩

/-- Topological shortest-path dual-ray fire pricing (zero base arc cost): returns an admissible
fire plan violating the homogeneous dual-ray inequality (`0 < rayLHS`), or `none` certifying `≤ 0`
across all admissible fire plans. -/
noncomputable def priceFireRayViol {T J : ℕ} {G : Type*}
    (fires : G → FireSpec T J) (B : List (BranchConstraint G T J)) (cap : G → ℕ → ℕ)
    (U : Finset (RobustCut G J)) (ρ : G → ℕ → ℝ) (σ : G → ℝ)
    (α : RobustCut G J → ℝ) (g : G) :
    Option {q : FirePlan (fires g) //
      fireBranchCapAdmissible fires B cap g q ∧
      0 < -∑ t ∈ Icc 1 T, (fireDemand q t : ℝ) * ρ g t -
        ∑ u ∈ U, α u * u.fireTerm g q + σ g} :=
  (priceFireWithBase fires B cap U ρ σ α g 0).map fun ⟨q, hadm, hneg⟩ ↦
    ⟨q, hadm, by rw [fireFilteredCost, zero_mul] at hneg; linarith⟩

/-- Characterization of `priceFireRayViol = none`: all admissible fire plans satisfy the
homogeneous dual-ray inequality `≤ 0`. -/
theorem priceFireRayViol_eq_none_iff {T J : ℕ} {G : Type*}
    (fires : G → FireSpec T J) (B : List (BranchConstraint G T J)) (cap : G → ℕ → ℕ)
    (U : Finset (RobustCut G J)) (ρ : G → ℕ → ℝ) (σ : G → ℝ)
    (α : RobustCut G J → ℝ) (g : G) :
    priceFireRayViol fires B cap U ρ σ α g = none ↔
      ∀ q : FirePlan (fires g), fireBranchCapAdmissible fires B cap g q →
        -∑ t ∈ Icc 1 T, (fireDemand q t : ℝ) * ρ g t -
          ∑ u ∈ U, α u * u.fireTerm g q + σ g ≤ 0 := by
  rw [priceFireRayViol, Option.map_eq_none_iff, priceFireWithBase_eq_none_iff]
  simp_rw [fireFilteredCost, zero_mul]
  exact ⟨fun h q hq ↦ by linarith [h q hq], fun h q hq ↦ by linarith [h q hq]⟩

/-! ### 2. Literal Two-Sided Column Generation (`Algorithm 1`) -/

/-- Optimal primal-dual solution witness produced by two-sided column generation on a
branch-constrained, demand-capped node LP with robust cuts `U`. -/
structure CgOptSol {T J : ℕ} {G : Type*} [Fintype G]
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J)
    (B : List (BranchConstraint G T J)) (cap : G → ℕ → ℕ) (U : Finset (RobustCut G J))
    (P_init : ∀ j : Fin J, Finset (CrewRoute (crews j)))
    (Q_init : ∀ g : G, Finset (FirePlan (fires g))) where
  /-- Optimal crew route primal weights `z*`. -/
  z : ∀ j : Fin J, CrewRoute (crews j) → ℝ
  /-- Optimal fire suppression plan primal weights `y*`. -/
  y : ∀ g : G, FirePlan (fires g) → ℝ
  /-- Optimal linking constraint dual multipliers `ρ* ≥ 0`. -/
  ρ : G → ℕ → ℝ
  /-- Optimal fire convexity dual multipliers `σ*`. -/
  σ : G → ℝ
  /-- Optimal crew convexity dual multipliers `π*`. -/
  π : Fin J → ℝ
  /-- Optimal robust cut dual multipliers `α* ≥ 0`. -/
  α : RobustCut G J → ℝ
  /-- Final generated crew route column pool `P'`. -/
  P' : ∀ j : Fin J, Finset (CrewRoute (crews j))
  /-- Final generated fire plan column pool `Q'`. -/
  Q' : ∀ g : G, Finset (FirePlan (fires g))
  /-- Monotonicity of generated crew columns relative to `P_init`. -/
  P'_init_sub : ∀ j, P_init j ⊆ P' j
  /-- Monotonicity of generated fire columns relative to `Q_init`. -/
  Q'_init_sub : ∀ g, Q_init g ⊆ Q' g
  /-- Branch admissibility of every crew column in `P'`. -/
  P'_adm : ∀ j, ∀ p ∈ P' j, crewBranchAdmissible crews B j p
  /-- Branch and demand-cap admissibility of every fire column in `Q'`. -/
  Q'_adm : ∀ g, ∀ q ∈ Q' g, fireBranchCapAdmissible fires B cap g q
  /-- Primal feasibility of `(z*, y*)` for the full capped node cut LP over `U`. -/
  primal_feas : IsCappedNodeCutLPFeasible crews fires B cap U z y
  /-- Primal feasibility of `(z*, y*)` in the restricted master LP `RMP(P', Q', U)`. -/
  rmp_feas : IsRmpCutLPFeasible crews fires P' Q' U z y
  /-- Nonnegativity of linking dual multipliers `ρ*` on active periods `1, …, T`. -/
  dual_ρ_nonneg : ∀ g, ∀ t ∈ Icc 1 T, 0 ≤ ρ g t
  /-- Nonnegativity of robust-cut dual multipliers `α*` on active cuts `U`. -/
  dual_α_nonneg : ∀ u ∈ U, 0 ≤ α u
  /-- Nonnegativity of cut-adjusted reduced costs over all admissible crew routes. -/
  crew_rc_nonneg : ∀ j p, crewBranchAdmissible crews B j p →
    0 ≤ cutCrewReducedCost crews U ρ π α j p
  /-- Nonnegativity of cut-adjusted reduced costs over all admissible fire plans. -/
  fire_rc_nonneg : ∀ g q, fireBranchCapAdmissible fires B cap g q →
    0 ≤ cutFireReducedCost fires U ρ σ α g q
  /-- Strong-duality objective equality `obj(z*, y*) = ∑ σ + ∑ π - ∑ α_u R_u`. -/
  gap_eq : setPartitionObj crews fires z y =
    ∑ g : G, σ g + ∑ j : Fin J, π j - ∑ u ∈ U, α u * u.rhs
  /-- Global primal optimality of `(z*, y*)` over the capped node cut LP on `U`. -/
  optimal : ∀ z' y', IsCappedNodeCutLPFeasible crews fires B cap U z' y' →
    setPartitionObj crews fires z y ≤ setPartitionObj crews fires z' y'

section ColumnGenerationLoop

private theorem isCappedNodeCutLPFeasible_of_rmpCut {T J : ℕ} {G : Type*} [Fintype G]
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J)
    (B : List (BranchConstraint G T J)) (cap : G → ℕ → ℕ) (U : Finset (RobustCut G J))
    (P' : ∀ j : Fin J, Finset (CrewRoute (crews j)))
    (Q' : ∀ g : G, Finset (FirePlan (fires g)))
    (hPadm : ∀ j, ∀ p ∈ P' j, crewBranchAdmissible crews B j p)
    (hQadm : ∀ g, ∀ q ∈ Q' g, fireBranchCapAdmissible fires B cap g q)
    {z : ∀ j : Fin J, CrewRoute (crews j) → ℝ} {y : ∀ g : G, FirePlan (fires g) → ℝ}
    (hrmp : IsRmpCutLPFeasible crews fires P' Q' U z y) :
    IsCappedNodeCutLPFeasible crews fires B cap U z y := by
  rw [isCappedNodeCutLPFeasible_iff_admissible]; rw [isRmpCutLPFeasible_def] at hrmp
  rcases hrmp with ⟨hRmp, hCuts⟩; rw [isRmpFeasible_def] at hRmp
  rcases hRmp with ⟨hLP, hzout, hyout⟩
  refine ⟨hLP, hCuts, fun j p hp ↦ ?_, fun g q hq ↦ ?_⟩
  · by_contra hnot; linarith [hzout j p fun hm ↦ hnot (hPadm j p hm)]
  · by_contra hnot; linarith [hyout g q fun hm ↦ hnot (hQadm g q hm)]

private theorem cappedNode_weak_duality {T J : ℕ} {G : Type*} [Fintype G]
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J)
    (B : List (BranchConstraint G T J)) (cap : G → ℕ → ℕ) (U : Finset (RobustCut G J))
    (z : ∀ j : Fin J, CrewRoute (crews j) → ℝ) (y : ∀ g : G, FirePlan (fires g) → ℝ)
    (ρ : G → ℕ → ℝ) (σ : G → ℝ) (π : Fin J → ℝ) (α : RobustCut G J → ℝ)
    (hFeas : IsCappedNodeCutLPFeasible crews fires B cap U z y)
    (hρ : ∀ g, ∀ t ∈ Icc 1 T, 0 ≤ ρ g t) (hα : ∀ u ∈ U, 0 ≤ α u)
    (hCrew : ∀ j p, crewBranchAdmissible crews B j p →
      0 ≤ cutCrewReducedCost crews U ρ π α j p)
    (hFire : ∀ g q, fireBranchCapAdmissible fires B cap g q →
      0 ≤ cutFireReducedCost fires U ρ σ α g q) :
    ∑ g : G, σ g + ∑ j : Fin J, π j - ∑ u ∈ U, α u * u.rhs ≤
      setPartitionObj crews fires z y := by
  rw [isCappedNodeCutLPFeasible_iff_admissible] at hFeas
  rcases hFeas with ⟨hLP, hCuts, hza, hya⟩; have hlink := hLP.linking_sub_nonneg
  rw [isSetPartitionLPFeasible_def] at hLP; rcases hLP with ⟨hy1, hz1, _, hz0, hy0⟩
  have hid := cutReducedCost_lagrangian_identity crews fires U z y ρ σ π α
  have hσ : (∑ g : G, σ g * ∑ q, y g q) = ∑ g : G, σ g :=
    Finset.sum_congr rfl fun g _ ↦ by rw [hy1 g, mul_one]
  have hπ : (∑ j : Fin J, π j * ∑ p, z j p) = ∑ j : Fin J, π j :=
    Finset.sum_congr rfl fun j _ ↦ by rw [hz1 j, mul_one]
  have hsl : 0 ≤ ∑ g : G, ∑ t ∈ Icc 1 T, ρ g t *
      (∑ j : Fin J, ∑ p, (crewAssign p g t : ℝ) * z j p - ∑ q, (fireDemand q t : ℝ) * y g q) :=
    Finset.sum_nonneg fun g _ ↦ Finset.sum_nonneg fun t ht ↦ mul_nonneg (hρ g t ht) (hlink g ht)
  have hcut : ∑ u ∈ U, α u * u.eval crews fires z y ≤ ∑ u ∈ U, α u * u.rhs :=
    Finset.sum_le_sum fun u hu ↦ mul_le_mul_of_nonneg_left (hCuts u hu) (hα u hu)
  have hrc : 0 ≤ ∑ j : Fin J, ∑ p, cutCrewReducedCost crews U ρ π α j p * z j p +
      ∑ g : G, ∑ q, cutFireReducedCost fires U ρ σ α g q * y g q :=
    add_nonneg (Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun p _ ↦ by
      by_cases hp : 0 < z j p
      · exact mul_nonneg (hCrew j p (hza j p hp)) (hz0 j p)
      · rw [le_antisymm (not_lt.mp hp) (hz0 j p), mul_zero])
      (Finset.sum_nonneg fun g _ ↦ Finset.sum_nonneg fun q _ ↦ by
        by_cases hq : 0 < y g q
        · exact mul_nonneg (hFire g q (hya g q hq)) (hy0 g q)
        · rw [le_antisymm (not_lt.mp hq) (hy0 g q), mul_zero])
  rw [hσ, hπ] at hid; linarith

private theorem cappedNode_infeasible_of_dual_ray {T J : ℕ} {G : Type*} [Fintype G]
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J)
    (B : List (BranchConstraint G T J)) (cap : G → ℕ → ℕ) (U : Finset (RobustCut G J))
    (ρ : G → ℕ → ℝ) (σ : G → ℝ) (π : Fin J → ℝ) (α : RobustCut G J → ℝ)
    (hρ : ∀ g, ∀ t ∈ Icc 1 T, 0 ≤ ρ g t) (hα : ∀ u ∈ U, 0 ≤ α u)
    (hCrew : ∀ j p, crewBranchAdmissible crews B j p →
      ∑ g : G, ∑ t ∈ Icc 1 T, (crewAssign p g t : ℝ) * ρ g t -
        ∑ u ∈ U, α u * u.crewTerm j p + π j ≤ 0)
    (hFire : ∀ g q, fireBranchCapAdmissible fires B cap g q →
      -∑ t ∈ Icc 1 T, (fireDemand q t : ℝ) * ρ g t -
        ∑ u ∈ U, α u * u.fireTerm g q + σ g ≤ 0)
    (hPos : 0 < ∑ g : G, σ g + ∑ j : Fin J, π j - ∑ u ∈ U, α u * u.rhs) :
    ¬∃ z y, IsCappedNodeCutLPFeasible crews fires B cap U z y := by
  rintro ⟨z, y, hFeas⟩; rw [isCappedNodeCutLPFeasible_iff_admissible] at hFeas
  rcases hFeas with ⟨hLP, hCuts, hza, hya⟩; have hlink := hLP.linking_sub_nonneg
  rw [isSetPartitionLPFeasible_def] at hLP; rcases hLP with ⟨hy1, hz1, _, hz0, hy0⟩
  have hid := cutReducedCost_lagrangian_identity crews fires U z y ρ σ π α
  have hc : (∑ j : Fin J, ∑ p, cutCrewReducedCost crews U ρ π α j p * z j p) =
      (∑ j : Fin J, ∑ p, crewRouteCost p * z j p) -
      ∑ j : Fin J, ∑ p, (∑ g : G, ∑ t ∈ Icc 1 T, (crewAssign p g t : ℝ) * ρ g t -
        ∑ u ∈ U, α u * u.crewTerm j p + π j) * z j p := by
    simp_rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun p _ ↦ by rw [cutCrewReducedCost_def, crewReducedCost_def]; ring
  have hf : (∑ g : G, ∑ q, cutFireReducedCost fires U ρ σ α g q * y g q) =
      (∑ g : G, ∑ q, firePlanCost q * y g q) -
      ∑ g : G, ∑ q, (-∑ t ∈ Icc 1 T, (fireDemand q t : ℝ) * ρ g t -
        ∑ u ∈ U, α u * u.fireTerm g q + σ g) * y g q := by
    simp_rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun g _ ↦
      Finset.sum_congr rfl fun q _ ↦ by rw [cutFireReducedCost_def, fireReducedCost_def]; ring
  have hσ : (∑ g : G, σ g * ∑ q, y g q) = ∑ g : G, σ g :=
    Finset.sum_congr rfl fun g _ ↦ by rw [hy1 g, mul_one]
  have hπ : (∑ j : Fin J, π j * ∑ p, z j p) = ∑ j : Fin J, π j :=
    Finset.sum_congr rfl fun j _ ↦ by rw [hz1 j, mul_one]
  have hsl : 0 ≤ ∑ g : G, ∑ t ∈ Icc 1 T, ρ g t *
      (∑ j : Fin J, ∑ p, (crewAssign p g t : ℝ) * z j p - ∑ q, (fireDemand q t : ℝ) * y g q) :=
    Finset.sum_nonneg fun g _ ↦ Finset.sum_nonneg fun t ht ↦ mul_nonneg (hρ g t ht) (hlink g ht)
  have hcut : ∑ u ∈ U, α u * u.eval crews fires z y ≤ ∑ u ∈ U, α u * u.rhs :=
    Finset.sum_le_sum fun u hu ↦ mul_le_mul_of_nonneg_left (hCuts u hu) (hα u hu)
  have hrhs : ∑ j : Fin J, ∑ p, (∑ g : G, ∑ t ∈ Icc 1 T, (crewAssign p g t : ℝ) * ρ g t -
        ∑ u ∈ U, α u * u.crewTerm j p + π j) * z j p +
      ∑ g : G, ∑ q, (-∑ t ∈ Icc 1 T, (fireDemand q t : ℝ) * ρ g t -
        ∑ u ∈ U, α u * u.fireTerm g q + σ g) * y g q ≤ 0 :=
    add_nonpos (Finset.sum_nonpos fun j _ ↦ Finset.sum_nonpos fun p _ ↦ by
      by_cases hp : 0 < z j p
      · exact mul_nonpos_of_nonpos_of_nonneg (hCrew j p (hza j p hp)) (hz0 j p)
      · rw [le_antisymm (not_lt.mp hp) (hz0 j p), mul_zero])
      (Finset.sum_nonpos fun g _ ↦ Finset.sum_nonpos fun q _ ↦ by
        by_cases hq : 0 < y g q
        · exact mul_nonpos_of_nonpos_of_nonneg (hFire g q (hya g q hq)) (hy0 g q)
        · rw [le_antisymm (not_lt.mp hq) (hy0 g q), mul_zero])
  rw [hc, hf, hσ, hπ, setPartitionObj_def] at hid; linarith

private noncomputable def insertSomeCol {I : Type*} {Col : I → Type*} {P : ∀ i, Col i → Prop}
    (S : ∀ i, Finset (Col i)) (f : ∀ i, Option {x : Col i // P i x}) (i : I) : Finset (Col i) := by
  classical
  exact match f i with | some x => insert x.1 (S i) | none => S i

private theorem subset_insertSomeCol {I : Type*} {Col : I → Type*} {P : ∀ i, Col i → Prop}
    (S : ∀ i, Finset (Col i)) (f : ∀ i, Option {x : Col i // P i x}) (i : I) :
    S i ⊆ insertSomeCol S f i := by
  classical
  dsimp only [insertSomeCol]
  cases f i with | none => exact Subset.rfl | some x => exact Finset.subset_insert x.1 (S i)

private theorem mem_insertSomeCol {I : Type*} {Col : I → Type*} {P : ∀ i, Col i → Prop}
    {S : ∀ i, Finset (Col i)} {f : ∀ i, Option {x : Col i // P i x}} {i : I} {x : Col i}
    (hx : x ∈ insertSomeCol S f i) : x ∈ S i ∨ P i x := by
  classical
  dsimp only [insertSomeCol] at hx
  cases hf : f i with
  | none => rw [hf] at hx; exact Or.inl hx
  | some y =>
    rw [hf] at hx; rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact Or.inr y.2
    · exact Or.inl hx'

private theorem totalRestrictedCols_lt_insertSome {T J : ℕ} {G : Type*} [Fintype G]
    {crews : Fin J → CrewSpec T G} {fires : G → FireSpec T J}
    {PC : ∀ j : Fin J, CrewRoute (crews j) → Prop} {PF : ∀ g : G, FirePlan (fires g) → Prop}
    (P' : ∀ j : Fin J, Finset (CrewRoute (crews j))) (Q' : ∀ g : G, Finset (FirePlan (fires g)))
    (fC : ∀ j : Fin J, Option {p : CrewRoute (crews j) // PC j p})
    (fF : ∀ g : G, Option {q : FirePlan (fires g) // PF g q})
    (hCnew : ∀ j x, fC j = some x → x.1 ∉ P' j) (hFnew : ∀ g x, fF g = some x → x.1 ∉ Q' g)
    (hne : ¬((∀ j, fC j = none) ∧ (∀ g, fF g = none))) :
    totalRestrictedCols P' Q' <
      totalRestrictedCols (insertSomeCol P' fC) (insertSomeCol Q' fF) := by
  classical
  simp only [totalRestrictedCols_def]
  have hCle : ∀ j, (P' j).card ≤ (insertSomeCol P' fC j).card :=
    fun j ↦ Finset.card_le_card (subset_insertSomeCol P' fC j)
  have hFle : ∀ g, (Q' g).card ≤ (insertSomeCol Q' fF g).card :=
    fun g ↦ Finset.card_le_card (subset_insertSomeCol Q' fF g)
  rw [not_and_or] at hne
  rcases hne with hC | hF
  · push Not at hC; obtain ⟨j₀, hj₀⟩ := hC; obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp hj₀
    refine Nat.add_lt_add_of_lt_of_le (Finset.sum_lt_sum (fun j _ ↦ hCle j)
      ⟨j₀, Finset.mem_univ j₀, ?_⟩) (Finset.sum_le_sum fun g _ ↦ hFle g)
    dsimp only [insertSomeCol]; rw [hx]
    exact Finset.card_lt_card (Finset.ssubset_insert (hCnew j₀ x hx))
  · push Not at hF; obtain ⟨g₀, hg₀⟩ := hF; obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp hg₀
    refine Nat.add_lt_add_of_le_of_lt (Finset.sum_le_sum fun j _ ↦ hCle j)
      (Finset.sum_lt_sum (fun g _ ↦ hFle g) ⟨g₀, Finset.mem_univ g₀, ?_⟩)
    dsimp only [insertSomeCol]; rw [hx]
    exact Finset.card_lt_card (Finset.ssubset_insert (hFnew g₀ x hx))

private noncomputable def twoSidedCGLoop {T J : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J)
    (B : List (BranchConstraint G T J)) (cap : G → ℕ → ℕ) (U : Finset (RobustCut G J))
    (P_init : ∀ j : Fin J, Finset (CrewRoute (crews j)))
    (Q_init : ∀ g : G, Finset (FirePlan (fires g))) :
    (fuel : ℕ) → (P' : ∀ j, Finset (CrewRoute (crews j))) →
    (Q' : ∀ g, Finset (FirePlan (fires g))) →
    (∀ j, P_init j ⊆ P' j) → (∀ g, Q_init g ⊆ Q' g) →
    (∀ j, ∀ p ∈ P' j, crewBranchAdmissible crews B j p) →
    (∀ g, ∀ q ∈ Q' g, fireBranchCapAdmissible fires B cap g q) →
    totalFullCols crews fires < totalRestrictedCols P' Q' + fuel →
    Option (CgOptSol crews fires B cap U P_init Q_init)
  | 0, P', Q', _, _, _, _, hfuel =>
    False.elim (absurd hfuel (not_lt.mpr (totalRestrictedCols_le_totalFullCols crews fires P' Q')))
  | k + 1, P', Q', hPsub, hQsub, hPadm, hQadm, hfuel => by
    classical
    exact match solveRmpCutLP crews fires P' Q' U with
      | Sum.inr ray =>
        let fC := fun j ↦ priceCrewRayViol crews B U ray.ρ ray.π ray.α j
        let fF := fun g ↦ priceFireRayViol fires B cap U ray.ρ ray.σ ray.α g
        if hAll : (∀ j, fC j = none) ∧ (∀ g, fF g = none) then none
        else
          have hray := (isRmpCutDualRay_def _ _ _ _ _ _ _ _ _).mp ray.ray_feas
          have hlt := totalRestrictedCols_lt_insertSome P' Q' fC fF
            (fun j x _ hmem ↦ by linarith [hray.2.2.1 j x.1 hmem, x.2.2])
            (fun g x _ hmem ↦ by linarith [hray.2.2.2 g x.1 hmem, x.2.2]) hAll
          twoSidedCGLoop crews fires B cap U P_init Q_init k
            (insertSomeCol P' fC) (insertSomeCol Q' fF)
            (fun j ↦ (hPsub j).trans (subset_insertSomeCol P' fC j))
            (fun g ↦ (hQsub g).trans (subset_insertSomeCol Q' fF g))
            (fun j p hp ↦ (mem_insertSomeCol hp).elim (hPadm j p) fun hx ↦ hx.1)
            (fun g q hq ↦ (mem_insertSomeCol hq).elim (hQadm g q) fun hx ↦ hx.1) (by omega)
      | Sum.inl opt =>
        let fC := fun j ↦ priceCrewNegReducedCost crews B U opt.ρ opt.π opt.α j
        let fF := fun g ↦ priceFireNegReducedCost fires B cap U opt.ρ opt.σ opt.α g
        have hdual := (isRmpCutDualFeasible_def _ _ _ _ _ _ _ _ _).mp opt.dual_feas
        if hAll : (∀ j, fC j = none) ∧ (∀ g, fF g = none) then
          have hCrew : ∀ j p, crewBranchAdmissible crews B j p →
              0 ≤ cutCrewReducedCost crews U opt.ρ opt.π opt.α j p :=
            fun j ↦ (priceCrewNegReducedCost_eq_none_iff _ _ _ _ _ _ j).mp (hAll.1 j)
          have hFire : ∀ g q, fireBranchCapAdmissible fires B cap g q →
              0 ≤ cutFireReducedCost fires U opt.ρ opt.σ opt.α g q :=
            fun g ↦ (priceFireNegReducedCost_eq_none_iff _ _ _ _ _ _ _ g).mp (hAll.2 g)
          some ⟨opt.z, opt.y, opt.ρ, opt.σ, opt.π, opt.α, P', Q', hPsub, hQsub, hPadm, hQadm,
            isCappedNodeCutLPFeasible_of_rmpCut crews fires B cap U P' Q' hPadm hQadm
              opt.primal_feas, opt.primal_feas, hdual.1, hdual.2.1, hCrew, hFire, opt.gap_eq,
            fun z' y' hz' ↦ by
              rw [opt.gap_eq]
              exact cappedNode_weak_duality crews fires B cap U z' y' opt.ρ opt.σ opt.π opt.α
                hz' hdual.1 hdual.2.1 hCrew hFire⟩
        else
          have hlt := totalRestrictedCols_lt_insertSome P' Q' fC fF
            (fun j x _ hmem ↦ by linarith [hdual.2.2.1 j x.1 hmem, x.2.2])
            (fun g x _ hmem ↦ by linarith [hdual.2.2.2 g x.1 hmem, x.2.2]) hAll
          twoSidedCGLoop crews fires B cap U P_init Q_init k
            (insertSomeCol P' fC) (insertSomeCol Q' fF)
            (fun j ↦ (hPsub j).trans (subset_insertSomeCol P' fC j))
            (fun g ↦ (hQsub g).trans (subset_insertSomeCol Q' fF g))
            (fun j p hp ↦ (mem_insertSomeCol hp).elim (hPadm j p) fun hx ↦ hx.1)
            (fun g q hq ↦ (mem_insertSomeCol hq).elim (hQadm g q) fun hx ↦ hx.1) (by omega)

private theorem twoSidedCGLoop_eq_none_imp {T J : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J)
    (B : List (BranchConstraint G T J)) (cap : G → ℕ → ℕ) (U : Finset (RobustCut G J))
    (P_init : ∀ j : Fin J, Finset (CrewRoute (crews j)))
    (Q_init : ∀ g : G, Finset (FirePlan (fires g))) :
    ∀ (fuel : ℕ) (P' : ∀ j, Finset (CrewRoute (crews j)))
      (Q' : ∀ g, Finset (FirePlan (fires g)))
      (hPsub : ∀ j, P_init j ⊆ P' j) (hQsub : ∀ g, Q_init g ⊆ Q' g)
      (hPadm : ∀ j, ∀ p ∈ P' j, crewBranchAdmissible crews B j p)
      (hQadm : ∀ g, ∀ q ∈ Q' g, fireBranchCapAdmissible fires B cap g q)
      (hfuel : totalFullCols crews fires < totalRestrictedCols P' Q' + fuel),
      twoSidedCGLoop crews fires B cap U P_init Q_init fuel P' Q' hPsub hQsub hPadm hQadm hfuel =
        none → ¬∃ z y, IsCappedNodeCutLPFeasible crews fires B cap U z y
  | 0, P', Q', _, _, _, _, hfuel, _ =>
    False.elim (absurd hfuel (not_lt.mpr (totalRestrictedCols_le_totalFullCols crews fires P' Q')))
  | k + 1, P', Q', hPsub, hQsub, hPadm, hQadm, hfuel, hnone => by
    classical
    dsimp only [twoSidedCGLoop] at hnone
    rcases hsolve : solveRmpCutLP crews fires P' Q' U with opt | ray
    · rw [hsolve] at hnone; dsimp only at hnone; split_ifs at hnone with hAll
      exact twoSidedCGLoop_eq_none_imp crews fires B cap U P_init Q_init k _ _ _ _ _ _ _ hnone
    · rw [hsolve] at hnone; dsimp only at hnone; split_ifs at hnone with hAll
      · have hray := (isRmpCutDualRay_def _ _ _ _ _ _ _ _ _).mp ray.ray_feas
        exact cappedNode_infeasible_of_dual_ray crews fires B cap U ray.ρ ray.σ ray.π ray.α
          hray.1 hray.2.1 (fun j ↦ (priceCrewRayViol_eq_none_iff _ _ _ _ _ _ j).mp (hAll.1 j))
          (fun g ↦ (priceFireRayViol_eq_none_iff _ _ _ _ _ _ _ g).mp (hAll.2 g)) ray.ray_pos
      · exact twoSidedCGLoop_eq_none_imp crews fires B cap U P_init Q_init k _ _ _ _ _ _ _ hnone

end ColumnGenerationLoop

/-- Literal two-sided column generation solving the capped, branch-constrained node LP with
robust cuts `U` from admissible initial pools `(P_init, Q_init)`. -/
noncomputable def twoSidedCG {T J : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J)
    (B : List (BranchConstraint G T J)) (cap : G → ℕ → ℕ) (U : Finset (RobustCut G J))
    (P_init : ∀ j : Fin J, Finset (CrewRoute (crews j)))
    (Q_init : ∀ g : G, Finset (FirePlan (fires g)))
    (hPadm : ∀ j, ∀ p ∈ P_init j, crewBranchAdmissible crews B j p)
    (hQadm : ∀ g, ∀ q ∈ Q_init g, fireBranchCapAdmissible fires B cap g q) :
    Option (CgOptSol crews fires B cap U P_init Q_init) :=
  twoSidedCGLoop crews fires B cap U P_init Q_init (totalFullCols crews fires + 1)
    P_init Q_init (fun _ ↦ Subset.rfl) (fun _ ↦ Subset.rfl) hPadm hQadm (by omega)

/-- Exact infeasibility characterization of `twoSidedCG`: returns `none` if and only if the
capped, branch-constrained node cut LP is infeasible. -/
theorem twoSidedCG_none_iff {T J : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J)
    (B : List (BranchConstraint G T J)) (cap : G → ℕ → ℕ) (U : Finset (RobustCut G J))
    (P_init : ∀ j : Fin J, Finset (CrewRoute (crews j)))
    (Q_init : ∀ g : G, Finset (FirePlan (fires g)))
    (hPadm : ∀ j, ∀ p ∈ P_init j, crewBranchAdmissible crews B j p)
    (hQadm : ∀ g, ∀ q ∈ Q_init g, fireBranchCapAdmissible fires B cap g q) :
    twoSidedCG crews fires B cap U P_init Q_init hPadm hQadm = none ↔
      ¬∃ z y, IsCappedNodeCutLPFeasible crews fires B cap U z y := by
  refine ⟨fun hnone ↦ twoSidedCGLoop_eq_none_imp crews fires B cap U P_init Q_init
      (totalFullCols crews fires + 1) P_init Q_init (fun _ ↦ Subset.rfl) (fun _ ↦ Subset.rfl)
      hPadm hQadm (by omega) hnone, fun hinf ↦ ?_⟩
  cases hres : twoSidedCG crews fires B cap U P_init Q_init hPadm hQadm with
  | none => rfl
  | some sol => exact absurd ⟨sol.z, sol.y, sol.primal_feas⟩ hinf

/-! ### 3. Alternating Step-1 Column-and-Cut Loop (`Algorithm 2`, Steps 1.a & 1.b) -/

/-- Optimal primal-dual solution witness returned by the Step-1 column-and-cut loop over cut pool
`U_pool`. -/
structure Step1CutSol {T J : ℕ} {G : Type*} [Fintype G]
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J)
    (B : List (BranchConstraint G T J)) (cap : G → ℕ → ℕ)
    (U_pool U_init : Finset (RobustCut G J))
    (P_init : ∀ j : Fin J, Finset (CrewRoute (crews j)))
    (Q_init : ∀ g : G, Finset (FirePlan (fires g))) where
  /-- Optimal crew route primal weights `z*`. -/
  z : ∀ j : Fin J, CrewRoute (crews j) → ℝ
  /-- Optimal fire suppression plan primal weights `y*`. -/
  y : ∀ g : G, FirePlan (fires g) → ℝ
  /-- Optimal linking constraint dual multipliers `ρ* ≥ 0`. -/
  ρ : G → ℕ → ℝ
  /-- Optimal fire convexity dual multipliers `σ*`. -/
  σ : G → ℝ
  /-- Optimal crew convexity dual multipliers `π*`. -/
  π : Fin J → ℝ
  /-- Optimal robust cut dual multipliers `α* ≥ 0`. -/
  α : RobustCut G J → ℝ
  /-- Final generated crew route column pool `P'`. -/
  P' : ∀ j : Fin J, Finset (CrewRoute (crews j))
  /-- Final generated fire plan column pool `Q'`. -/
  Q' : ∀ g : G, Finset (FirePlan (fires g))
  /-- Final active robust cut set `U` separated from `U_pool`. -/
  U : Finset (RobustCut G J)
  /-- Monotonicity of generated crew columns relative to `P_init`. -/
  P'_init_sub : ∀ j, P_init j ⊆ P' j
  /-- Monotonicity of generated fire columns relative to `Q_init`. -/
  Q'_init_sub : ∀ g, Q_init g ⊆ Q' g
  /-- Branch admissibility of every crew column in `P'`. -/
  P'_adm : ∀ j, ∀ p ∈ P' j, crewBranchAdmissible crews B j p
  /-- Branch and demand-cap admissibility of every fire column in `Q'`. -/
  Q'_adm : ∀ g, ∀ q ∈ Q' g, fireBranchCapAdmissible fires B cap g q
  /-- Monotonicity of active cuts relative to `U_init`. -/
  U_init_sub : U_init ⊆ U
  /-- Inclusion of active cuts `U` in the ambient cut pool `U_pool`. -/
  U_sub : U ⊆ U_pool
  /-- Primal feasibility of `(z*, y*)` for the full capped node cut LP over `U_pool`. -/
  primal_feas : IsCappedNodeCutLPFeasible crews fires B cap U_pool z y
  /-- Primal feasibility of `(z*, y*)` in the restricted master LP `RMP(P', Q', U)`. -/
  rmp_feas : IsRmpCutLPFeasible crews fires P' Q' U z y
  /-- Nonnegativity of linking dual multipliers `ρ*` on active periods `1, …, T`. -/
  dual_ρ_nonneg : ∀ g, ∀ t ∈ Icc 1 T, 0 ≤ ρ g t
  /-- Nonnegativity of robust-cut dual multipliers `α*` on active cuts `U`. -/
  dual_α_nonneg : ∀ u ∈ U, 0 ≤ α u
  /-- Nonnegativity of cut-adjusted reduced costs over all admissible crew routes. -/
  crew_rc_nonneg : ∀ j p, crewBranchAdmissible crews B j p →
    0 ≤ cutCrewReducedCost crews U ρ π α j p
  /-- Nonnegativity of cut-adjusted reduced costs over all admissible fire plans. -/
  fire_rc_nonneg : ∀ g q, fireBranchCapAdmissible fires B cap g q →
    0 ≤ cutFireReducedCost fires U ρ σ α g q
  /-- Strong-duality objective equality `obj(z*, y*) = ∑ σ + ∑ π - ∑ α_u R_u`. -/
  gap_eq : setPartitionObj crews fires z y =
    ∑ g : G, σ g + ∑ j : Fin J, π j - ∑ u ∈ U, α u * u.rhs
  /-- Global primal optimality of `(z*, y*)` over the capped node cut LP on `U_pool`. -/
  optimal : ∀ z' y', IsCappedNodeCutLPFeasible crews fires B cap U_pool z' y' →
    setPartitionObj crews fires z y ≤ setPartitionObj crews fires z' y'

section Step1Loop

private theorem isCappedNodeCutLPFeasible_mono_cuts {T J : ℕ} {G : Type*} [Fintype G]
    {crews : Fin J → CrewSpec T G} {fires : G → FireSpec T J}
    {B : List (BranchConstraint G T J)} {cap : G → ℕ → ℕ} {U U' : Finset (RobustCut G J)}
    (hsub : U ⊆ U') {z : ∀ j : Fin J, CrewRoute (crews j) → ℝ}
    {y : ∀ g : G, FirePlan (fires g) → ℝ}
    (hfeas : IsCappedNodeCutLPFeasible crews fires B cap U' z y) :
    IsCappedNodeCutLPFeasible crews fires B cap U z y := by
  rw [isCappedNodeCutLPFeasible_def] at hfeas ⊢
  exact ⟨hfeas.1, fun u hu ↦ hfeas.2.1 u (hsub hu), hfeas.2.2⟩

private noncomputable def step1Loop {T J : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J)
    (B : List (BranchConstraint G T J)) (cap : G → ℕ → ℕ)
    (U_pool U_init : Finset (RobustCut G J))
    (P_init : ∀ j : Fin J, Finset (CrewRoute (crews j)))
    (Q_init : ∀ g : G, Finset (FirePlan (fires g))) :
    (fuel : ℕ) → (P' : ∀ j, Finset (CrewRoute (crews j))) →
    (Q' : ∀ g, Finset (FirePlan (fires g))) → (U : Finset (RobustCut G J)) →
    (∀ j, P_init j ⊆ P' j) → (∀ g, Q_init g ⊆ Q' g) →
    (∀ j, ∀ p ∈ P' j, crewBranchAdmissible crews B j p) →
    (∀ g, ∀ q ∈ Q' g, fireBranchCapAdmissible fires B cap g q) →
    U_init ⊆ U → U ⊆ U_pool → U_pool.card < U.card + fuel →
    Option (Step1CutSol crews fires B cap U_pool U_init P_init Q_init)
  | 0, _, _, U, _, _, _, _, _, hUsub, hfuel =>
    False.elim (absurd hfuel (not_lt.mpr (Finset.card_le_card hUsub)))
  | k + 1, P', Q', U, hPsub, hQsub, hPadm, hQadm, hUinit, hUsub, hfuel => by
    classical
    exact match twoSidedCG crews fires B cap U P' Q' hPadm hQadm with
      | none => none
      | some cg =>
        let viol := U_pool.filter (fun u ↦ u.rhs < u.eval crews fires cg.z cg.y)
        if hviol : viol = ∅ then
          have hPool : ∀ u ∈ U_pool, u.eval crews fires cg.z cg.y ≤ u.rhs := fun u hu ↦ by
            by_contra hlt; push Not at hlt
            have hm : u ∈ viol := Finset.mem_filter.mpr ⟨hu, hlt⟩
            rw [hviol] at hm; exact Finset.notMem_empty u hm
          have hfeas0 := (isCappedNodeCutLPFeasible_def _ _ _ _ _ _ _).mp cg.primal_feas
          have hfeasPool : IsCappedNodeCutLPFeasible crews fires B cap U_pool cg.z cg.y :=
            (isCappedNodeCutLPFeasible_def _ _ _ _ _ _ _).mpr ⟨hfeas0.1, hPool, hfeas0.2.2⟩
          some {
            z := cg.z
            y := cg.y
            ρ := cg.ρ
            σ := cg.σ
            π := cg.π
            α := cg.α
            P' := cg.P'
            Q' := cg.Q'
            U := U
            P'_init_sub := fun j ↦ (hPsub j).trans (cg.P'_init_sub j)
            Q'_init_sub := fun g ↦ (hQsub g).trans (cg.Q'_init_sub g)
            P'_adm := cg.P'_adm
            Q'_adm := cg.Q'_adm
            U_init_sub := hUinit
            U_sub := hUsub
            primal_feas := hfeasPool
            rmp_feas := cg.rmp_feas
            dual_ρ_nonneg := cg.dual_ρ_nonneg
            dual_α_nonneg := cg.dual_α_nonneg
            crew_rc_nonneg := cg.crew_rc_nonneg
            fire_rc_nonneg := cg.fire_rc_nonneg
            gap_eq := cg.gap_eq
            optimal := fun z' y' hz' ↦
              cg.optimal z' y' (isCappedNodeCutLPFeasible_mono_cuts hUsub hz')
          }
        else
          have hne : viol.Nonempty := Finset.nonempty_of_ne_empty hviol
          have hlt : U.card < (U ∪ viol).card := Finset.card_lt_card <| by
            rw [Finset.ssubset_iff_of_subset Finset.subset_union_left]
            obtain ⟨u₀, hu₀⟩ := hne; have hu₀' := Finset.mem_filter.mp hu₀
            have hcgU := ((isCappedNodeCutLPFeasible_def _ _ _ _ _ _ _).mp cg.primal_feas).2.1
            exact ⟨u₀, Finset.mem_union_right U hu₀, fun hm ↦
              absurd (hcgU u₀ hm) (not_le_of_gt hu₀'.2)⟩
          have hU'sub : U ∪ viol ⊆ U_pool :=
            Finset.union_subset hUsub (Finset.filter_subset _ U_pool)
          step1Loop crews fires B cap U_pool U_init P_init Q_init k cg.P' cg.Q' (U ∪ viol)
            (fun j ↦ (hPsub j).trans (cg.P'_init_sub j))
            (fun g ↦ (hQsub g).trans (cg.Q'_init_sub g))
            cg.P'_adm cg.Q'_adm (hUinit.trans Finset.subset_union_left) hU'sub (by omega)

private theorem step1Loop_eq_none_imp {T J : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J)
    (B : List (BranchConstraint G T J)) (cap : G → ℕ → ℕ)
    (U_pool U_init : Finset (RobustCut G J))
    (P_init : ∀ j : Fin J, Finset (CrewRoute (crews j)))
    (Q_init : ∀ g : G, Finset (FirePlan (fires g))) :
    ∀ (fuel : ℕ) (P' : ∀ j, Finset (CrewRoute (crews j)))
      (Q' : ∀ g, Finset (FirePlan (fires g))) (U : Finset (RobustCut G J))
      (hPsub : ∀ j, P_init j ⊆ P' j) (hQsub : ∀ g, Q_init g ⊆ Q' g)
      (hPadm : ∀ j, ∀ p ∈ P' j, crewBranchAdmissible crews B j p)
      (hQadm : ∀ g, ∀ q ∈ Q' g, fireBranchCapAdmissible fires B cap g q)
      (hUinit : U_init ⊆ U) (hUsub : U ⊆ U_pool) (hfuel : U_pool.card < U.card + fuel),
      step1Loop crews fires B cap U_pool U_init P_init Q_init
        fuel P' Q' U hPsub hQsub hPadm hQadm hUinit hUsub hfuel = none →
      ¬∃ z y, IsCappedNodeCutLPFeasible crews fires B cap U_pool z y
  | 0, _, _, U, _, _, _, _, _, hUsub, hfuel, _ =>
    False.elim (absurd hfuel (not_lt.mpr (Finset.card_le_card hUsub)))
  | k + 1, P', Q', U, hPsub, hQsub, hPadm, hQadm, hUinit, hUsub, hfuel, hnone => by
    classical
    dsimp only [step1Loop] at hnone
    rcases hcg : twoSidedCG crews fires B cap U P' Q' hPadm hQadm with _ | cg
    · have hinfU := (twoSidedCG_none_iff crews fires B cap U P' Q' hPadm hQadm).mp hcg
      rintro ⟨z, y, hfeas⟩; exact hinfU ⟨z, y, isCappedNodeCutLPFeasible_mono_cuts hUsub hfeas⟩
    · rw [hcg] at hnone; dsimp only at hnone; split_ifs at hnone with hviol
      exact step1Loop_eq_none_imp crews fires B cap U_pool U_init P_init Q_init
        k _ _ _ _ _ _ _ _ _ _ hnone

end Step1Loop

/-- Alternating column-and-cut loop: alternates `twoSidedCG` over active cuts `U` and exact cut
separation against `U_pool` until optimality or infeasibility. -/
noncomputable def step1CGAndCuts {T J : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J)
    (B : List (BranchConstraint G T J)) (cap : G → ℕ → ℕ)
    (U_pool U_init : Finset (RobustCut G J))
    (P_init : ∀ j : Fin J, Finset (CrewRoute (crews j)))
    (Q_init : ∀ g : G, Finset (FirePlan (fires g)))
    (hUinit : U_init ⊆ U_pool)
    (hPadm : ∀ j, ∀ p ∈ P_init j, crewBranchAdmissible crews B j p)
    (hQadm : ∀ g, ∀ q ∈ Q_init g, fireBranchCapAdmissible fires B cap g q) :
    Option (Step1CutSol crews fires B cap U_pool U_init P_init Q_init) :=
  step1Loop crews fires B cap U_pool U_init P_init Q_init (U_pool.card + 1)
    P_init Q_init U_init (fun _ ↦ Subset.rfl) (fun _ ↦ Subset.rfl)
    hPadm hQadm Subset.rfl hUinit (by omega)

/-- Exact infeasibility characterization of `step1CGAndCuts`: returns `none` if and only if the
capped, branch-constrained node LP over `U_pool` is infeasible. -/
theorem step1CGAndCuts_none_iff {T J : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J)
    (B : List (BranchConstraint G T J)) (cap : G → ℕ → ℕ)
    (U_pool U_init : Finset (RobustCut G J))
    (P_init : ∀ j : Fin J, Finset (CrewRoute (crews j)))
    (Q_init : ∀ g : G, Finset (FirePlan (fires g)))
    (hUinit : U_init ⊆ U_pool)
    (hPadm : ∀ j, ∀ p ∈ P_init j, crewBranchAdmissible crews B j p)
    (hQadm : ∀ g, ∀ q ∈ Q_init g, fireBranchCapAdmissible fires B cap g q) :
    step1CGAndCuts crews fires B cap U_pool U_init P_init Q_init hUinit hPadm hQadm = none ↔
      ¬∃ z y, IsCappedNodeCutLPFeasible crews fires B cap U_pool z y := by
  refine ⟨fun hnone ↦ step1Loop_eq_none_imp crews fires B cap U_pool U_init P_init Q_init
      (U_pool.card + 1) P_init Q_init U_init (fun _ ↦ Subset.rfl) (fun _ ↦ Subset.rfl)
      hPadm hQadm Subset.rfl hUinit (by omega) hnone, fun hinf ↦ ?_⟩
  cases hres : step1CGAndCuts crews fires B cap U_pool U_init P_init Q_init hUinit hPadm hQadm with
  | none => rfl
  | some sol => exact absurd ⟨sol.z, sol.y, sol.primal_feas⟩ hinf

end Papers.arxiv_2605_04510
