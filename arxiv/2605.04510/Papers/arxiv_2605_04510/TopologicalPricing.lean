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

public import Mathlib.Order.WithBot
public import Papers.arxiv_2605_04510.ColumnGeneration

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Topological Shortest-Path and Dynamic-Programming Pricing

This module formalizes the topological label-setting shortest-path algorithm and dynamic
programming cost-to-go recursions for the crew and wildfire pricing subproblems of Boussioux,
Jacquillat, Reger, and Wachspress (`arXiv:2605.04510v2`, Section 5.1 and Appendix B.1), proved
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2605_04510.walkCost`,
  `Papers.arxiv_2605_04510.topologicalShortestDist`,
  `Papers.arxiv_2605_04510.topologicalUpdate`,
  `Papers.arxiv_2605_04510.topologicalScan`,
  `Papers.arxiv_2605_04510.topologicalScan_eq_topologicalShortestDist`
- `Papers.arxiv_2605_04510.crewPricingArcCost`,
  `Papers.arxiv_2605_04510.crewShortestReducedCost`,
  `Papers.arxiv_2605_04510.walkCost_crewPricingArcCost_eq`,
  `Papers.arxiv_2605_04510.crewShortestReducedCost_eq_inf`
- `Papers.arxiv_2605_04510.firePricingArcCost`,
  `Papers.arxiv_2605_04510.fireShortestReducedCost`,
  `Papers.arxiv_2605_04510.walkCost_firePricingArcCost_eq`,
  `Papers.arxiv_2605_04510.fireShortestReducedCost_eq_inf`
- `Papers.arxiv_2605_04510.minReqCrews`,
  `Papers.arxiv_2605_04510.fireCostToGo`,
  `Papers.arxiv_2605_04510.fireCostToGo_eq_inf_fireReducedCost`,
  `Papers.arxiv_2605_04510.fireCostToGo_eq_fireShortestReducedCost`
- `Papers.arxiv_2605_04510.fireActionCostToGo`,
  `Papers.arxiv_2605_04510.fireActionCostToGo_le_fireCostToGo`,
  `Papers.arxiv_2605_04510.fireActionCostToGo_eq_fireCostToGo`

## Source correspondence

Corresponds to Section 5.1 (solving the pricing subproblems, cost-to-go `J_{gt}(S_{gt})`) and
Appendix B.1 (EC.2.1, Algorithm 3, Algorithm 4, and Algorithm 5) of `main.tex`
(`arXiv:2605.04510v2`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2605_04510

open Finset TauCeti

/-! ### 1. Generic Topological Shortest-Path Algorithm (Algorithm 3) -/

/-- Total arc cost along a directed walk `p` in digraph `D` with arc weights `c`. -/
noncomputable def walkCost {V : Type*} {D : Digraph V}
    (c : ∀ {u v}, D.Adj u v → ℝ) {u v : V} (p : ArrowWalk D.AdjHom u v) : ℝ :=
  (p.arrows.map (fun a ↦ c a.2.2.down)).sum

/-- Definitional formula for `walkCost`. -/
theorem walkCost_def {V : Type*} {D : Digraph V}
    (c : ∀ {u v}, D.Adj u v → ℝ) {u v : V} (p : ArrowWalk D.AdjHom u v) :
    walkCost c p = (p.arrows.map (fun a ↦ c a.2.2.down)).sum := by rfl

@[simp] theorem walkCost_nil {V : Type*} {D : Digraph V} (c : ∀ {u v}, D.Adj u v → ℝ) (u : V) :
    walkCost c (ArrowWalk.nil u : ArrowWalk D.AdjHom u u) = 0 := by simp [walkCost_def]

@[simp] theorem walkCost_cons {V : Type*} {D : Digraph V} (c : ∀ {u v}, D.Adj u v → ℝ)
    {s u v : V} (p : ArrowWalk D.AdjHom s u) (e : D.AdjHom u v) :
    walkCost c (p.cons e) = walkCost c p + c e.down := by simp [walkCost_def]

@[simp] theorem walkCost_comp {V : Type*} {D : Digraph V} (c : ∀ {u v}, D.Adj u v → ℝ)
    {s u v : V} (p : ArrowWalk D.AdjHom s u) (q : ArrowWalk D.AdjHom u v) :
    walkCost c (p.comp q) = walkCost c p + walkCost c q := by simp [walkCost_def]

/-- Topological shortest-path distance from `s` to `v` in a finite digraph `D` with strictly
increasing topological rank `τ : V → ℕ`, valued in `WithTop ℝ` (`⊤` represents `∞`). -/
noncomputable def topologicalShortestDist {V : Type*} [Fintype V]
    (D : Digraph V) (τ : V → ℕ) (hτ : ∀ u v, D.Adj u v → τ u < τ v)
    (c : ∀ {u v}, D.Adj u v → ℝ) (s v : V) : WithTop ℝ :=
  min (@ite (WithTop ℝ) (v = s) (Classical.propDecidable _) (0 : ℝ) ⊤)
    (Finset.univ.attach.inf fun u ↦
      @dite (WithTop ℝ) (D.Adj u.1 v) (Classical.propDecidable _)
        (fun huv ↦ topologicalShortestDist D τ hτ c s u.1 + (c huv : WithTop ℝ))
        (fun _ ↦ ⊤))
termination_by τ v
decreasing_by exact hτ u.1 v huv

/-- Unfolding characterization of `topologicalShortestDist` over incoming arcs. -/
theorem topologicalShortestDist_def {V : Type*} [Fintype V]
    (D : Digraph V) (τ : V → ℕ) (hτ : ∀ u v, D.Adj u v → τ u < τ v)
    (c : ∀ {u v}, D.Adj u v → ℝ) (s v : V) :
    topologicalShortestDist D τ hτ c s v =
      min (@ite (WithTop ℝ) (v = s) (Classical.propDecidable _) (0 : ℝ) ⊤)
        (Finset.univ.inf fun u : V ↦
          @dite (WithTop ℝ) (D.Adj u v) (Classical.propDecidable _)
            (fun huv ↦ topologicalShortestDist D τ hτ c s u + (c huv : WithTop ℝ))
            (fun _ ↦ ⊤)) := by
  have h := Finset.inf_attach (Finset.univ : Finset V) (fun u : V ↦
    @dite (WithTop ℝ) (D.Adj u v) (Classical.propDecidable _)
      (fun huv ↦ topologicalShortestDist D τ hτ c s u + (c huv : WithTop ℝ)) (fun _ ↦ ⊤))
  rw [topologicalShortestDist]; exact congrArg _ h

/-- Topological shortest distance from `s` to itself is at most `0`. -/
theorem topologicalShortestDist_le_self {V : Type*} [Fintype V]
    (D : Digraph V) (τ : V → ℕ) (hτ : ∀ u v, D.Adj u v → τ u < τ v)
    (c : ∀ {u v}, D.Adj u v → ℝ) (s : V) :
    topologicalShortestDist D τ hτ c s s ≤ (0 : ℝ) := by
  rw [topologicalShortestDist_def]
  have h0 : @ite (WithTop ℝ) (s = s) (Classical.propDecidable _) (0 : ℝ) ⊤ =
      ((0 : ℝ) : WithTop ℝ) := by simp only [↓reduceIte]
  rw [h0]; exact min_le_left _ _

/-- One-step triangle inequality for `topologicalShortestDist`. -/
theorem topologicalShortestDist_le_step {V : Type*} [Fintype V]
    (D : Digraph V) (τ : V → ℕ) (hτ : ∀ u v, D.Adj u v → τ u < τ v)
    (c : ∀ {u v}, D.Adj u v → ℝ) (s : V) {u v : V} (huv : D.Adj u v) :
    topologicalShortestDist D τ hτ c s v ≤
      topologicalShortestDist D τ hτ c s u + (c huv : WithTop ℝ) := by
  rw [topologicalShortestDist_def]; refine (min_le_right _ _).trans ?_
  have hle := Finset.inf_le (f := fun x : V ↦
    @dite (WithTop ℝ) (D.Adj x v) (Classical.propDecidable _)
      (fun hxv ↦ topologicalShortestDist D τ hτ c s x + (c hxv : WithTop ℝ))
      (fun _ ↦ ⊤)) (Finset.mem_univ u)
  simp only [huv, ↓reduceDIte] at hle
  exact hle

/-- Every directed walk from `s` to `v` has cost at least `topologicalShortestDist D τ hτ c s v`.
-/
theorem topologicalShortestDist_le_walkCost {V : Type*} [Fintype V]
    (D : Digraph V) (τ : V → ℕ) (hτ : ∀ u v, D.Adj u v → τ u < τ v)
    (c : ∀ {u v}, D.Adj u v → ℝ) {s v : V} (p : ArrowWalk D.AdjHom s v) :
    topologicalShortestDist D τ hτ c s v ≤ (walkCost c p : WithTop ℝ) := by
  induction p with
  | nil => rw [walkCost_nil]; exact topologicalShortestDist_le_self D τ hτ c s
  | @cons y z p e ih =>
    rw [walkCost_cons]; refine (topologicalShortestDist_le_step D τ hτ c s e.down).trans ?_
    rw [WithTop.coe_add]
    exact add_le_add_left ih (c e.down : WithTop ℝ)

/-- Every finite (`< ⊤`) topological shortest distance is attained by an explicit directed walk
from `s` to `v`. -/
theorem exists_walk_eq_topologicalShortestDist {V : Type*} [Fintype V]
    (D : Digraph V) (τ : V → ℕ) (hτ : ∀ u v, D.Adj u v → τ u < τ v)
    (c : ∀ {u v}, D.Adj u v → ℝ) (s v : V)
    (hfin : topologicalShortestDist D τ hτ c s v < ⊤) :
    ∃ p : ArrowWalk D.AdjHom s v,
      topologicalShortestDist D τ hτ c s v = (walkCost c p : WithTop ℝ) := by
  classical
  have hmain : ∀ n : ℕ, ∀ v : V, τ v = n → topologicalShortestDist D τ hτ c s v < ⊤ →
      ∃ p : ArrowWalk D.AdjHom s v,
        topologicalShortestDist D τ hτ c s v = (walkCost c p : WithTop ℝ) := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro v htv hvfin; rw [topologicalShortestDist_def] at hvfin ⊢
      let initV : WithTop ℝ := @ite (WithTop ℝ) (v = s) (Classical.propDecidable _) (0 : ℝ) ⊤
      let infPred : WithTop ℝ := Finset.univ.inf fun u : V ↦
        @dite (WithTop ℝ) (D.Adj u v) (Classical.propDecidable _)
          (fun huv ↦ topologicalShortestDist D τ hτ c s u + (c huv : WithTop ℝ)) (fun _ ↦ ⊤)
      change min initV infPred < ⊤ at hvfin
      change ∃ p, min initV infPred = (walkCost c p : WithTop ℝ)
      rcases le_total initV infPred with hle | hle
      · rw [min_eq_left hle] at hvfin ⊢
        by_cases hvs : v = s
        · subst hvs; exact ⟨ArrowWalk.nil v, by simp [initV]⟩
        · exfalso; simp [initV, hvs] at hvfin
      · rw [min_eq_right hle] at hvfin ⊢
        obtain ⟨u, _, hu_eq⟩ := Finset.exists_mem_eq_inf (Finset.univ : Finset V)
          ⟨v, Finset.mem_univ v⟩ (fun u : V ↦ @dite (WithTop ℝ) (D.Adj u v)
            (Classical.propDecidable _)
            (fun huv ↦ topologicalShortestDist D τ hτ c s u + (c huv : WithTop ℝ)) (fun _ ↦ ⊤))
        change infPred = _ at hu_eq; rw [hu_eq] at hvfin ⊢
        by_cases huv : D.Adj u v
        · simp only [huv, ↓reduceDIte] at hvfin ⊢
          have hufin : topologicalShortestDist D τ hτ c s u < ⊤ := by
            by_contra htop; rw [not_lt, top_le_iff] at htop
            rw [htop, WithTop.top_add] at hvfin; exact lt_irrefl ⊤ hvfin
          obtain ⟨p, hp⟩ := ih (τ u) (htv ▸ hτ u v huv) u rfl hufin
          exact ⟨p.cons ⟨huv⟩, by rw [hp, walkCost_cons, WithTop.coe_add]⟩
        · simp [huv] at hvfin
  exact hmain (τ v) v rfl hfin

/-- Single ascending-rank label-setting update step at rank `t`. -/
noncomputable def topologicalUpdate {V : Type*} [Fintype V]
    (D : Digraph V) (τ : V → ℕ) (c : ∀ {u v}, D.Adj u v → ℝ)
    (t : ℕ) (dist : V → WithTop ℝ) (v : V) : WithTop ℝ := by
  classical
  exact if τ v = t then
    min (dist v) (Finset.univ.inf fun u : V ↦
      if huv : D.Adj u v then dist u + (c huv : WithTop ℝ) else ⊤)
  else dist v

/-- Definitional formula for `topologicalUpdate`. -/
theorem topologicalUpdate_def {V : Type*} [Fintype V]
    (D : Digraph V) (τ : V → ℕ) (c : ∀ {u v}, D.Adj u v → ℝ)
    (t : ℕ) (dist : V → WithTop ℝ) (v : V) :
    topologicalUpdate D τ c t dist v =
      if τ v = t then
        min (dist v) (Finset.univ.inf fun u : V ↦
          @dite (WithTop ℝ) (D.Adj u v) (Classical.propDecidable _)
            (fun huv ↦ dist u + (c huv : WithTop ℝ)) (fun _ ↦ ⊤))
      else dist v := by
  classical rfl

/-- Iterative ascending-rank label-setting scan over ranks `0, 1, ..., k`. -/
noncomputable def topologicalScan {V : Type*} [Fintype V]
    (D : Digraph V) (τ : V → ℕ) (c : ∀ {u v}, D.Adj u v → ℝ) (s : V) : ℕ → V → WithTop ℝ
  | 0, v => topologicalUpdate D τ c 0 (fun w ↦ by classical exact if w = s then (0 : ℝ) else ⊤) v
  | k + 1, v => topologicalUpdate D τ c (k + 1) (topologicalScan D τ c s k) v

@[simp]
theorem topologicalScan_zero {V : Type*} [Fintype V]
    (D : Digraph V) (τ : V → ℕ) (c : ∀ {u v}, D.Adj u v → ℝ) (s v : V) :
    topologicalScan D τ c s 0 v =
      topologicalUpdate D τ c 0
        (fun w ↦ @ite (WithTop ℝ) (w = s) (Classical.propDecidable _) (0 : ℝ) ⊤) v := by rfl

@[simp]
theorem topologicalScan_succ {V : Type*} [Fintype V]
    (D : Digraph V) (τ : V → ℕ) (c : ∀ {u v}, D.Adj u v → ℝ) (s : V) (k : ℕ) (v : V) :
    topologicalScan D τ c s (k + 1) v =
      topologicalUpdate D τ c (k + 1) (topologicalScan D τ c s k) v := by rfl

private theorem topologicalScan_of_gt {V : Type*} [Fintype V]
    (D : Digraph V) (τ : V → ℕ) (c : ∀ {u v}, D.Adj u v → ℝ)
    (s : V) (k : ℕ) {v : V} (hgt : k < τ v) :
    topologicalScan D τ c s k v =
      @ite (WithTop ℝ) (v = s) (Classical.propDecidable _) (0 : ℝ) ⊤ := by
  classical
  induction k with
  | zero =>
    have hne : τ v ≠ 0 := by omega
    rw [topologicalScan_zero, topologicalUpdate_def]; simp only [hne, ↓reduceIte]
  | succ k ih =>
    have hne : τ v ≠ k + 1 := by omega
    rw [topologicalScan_succ, topologicalUpdate_def]; simp only [hne, ↓reduceIte]
    exact ih (by omega)

/-- After scanning up to rank `k`, every vertex `v` with `τ v ≤ k` has exact topological
shortest distance `topologicalShortestDist D τ hτ c s v`. -/
theorem topologicalScan_eq_topologicalShortestDist {V : Type*} [Fintype V]
    (D : Digraph V) (τ : V → ℕ) (hτ : ∀ u v, D.Adj u v → τ u < τ v)
    (c : ∀ {u v}, D.Adj u v → ℝ) (s : V) (k : ℕ) {v : V} (hle : τ v ≤ k) :
    topologicalScan D τ c s k v = topologicalShortestDist D τ hτ c s v := by
  classical
  induction k generalizing v with
  | zero =>
    have hv0 : τ v = 0 := by omega
    rw [topologicalScan_zero, topologicalUpdate_def, topologicalShortestDist_def]
    have hinf1 : (Finset.univ.inf fun u : V ↦ if huv : D.Adj u v then
        (@ite (WithTop ℝ) (u = s) (Classical.propDecidable _) (0 : ℝ) ⊤) + (c huv : WithTop ℝ)
        else ⊤) = ⊤ := top_le_iff.mp (Finset.le_inf fun u _ ↦ by
      have hnot : ¬D.Adj u v := fun huv ↦ by have := hτ u v huv; omega
      simp [hnot])
    have hinf2 : (Finset.univ.inf fun u : V ↦
        @dite (WithTop ℝ) (D.Adj u v) (Classical.propDecidable _)
          (fun huv ↦ topologicalShortestDist D τ hτ c s u + (c huv : WithTop ℝ))
          (fun _ ↦ ⊤)) = ⊤ := top_le_iff.mp (Finset.le_inf fun u _ ↦ by
      have hnot : ¬D.Adj u v := fun huv ↦ by have := hτ u v huv; omega
      simp [hnot])
    simp only [hv0, ↓reduceIte, hinf1, hinf2, min_top_right]
  | succ k ih =>
    rw [topologicalScan_succ, topologicalUpdate_def]
    by_cases hk : τ v = k + 1
    · simp only [hk, ↓reduceIte]
      rw [topologicalScan_of_gt D τ c s k (by omega), topologicalShortestDist_def]
      congr 1; refine Finset.inf_congr rfl fun u _ ↦ ?_
      by_cases huv : D.Adj u v
      · simp only [huv, ↓reduceDIte]
        exact congrArg (· + (c huv : WithTop ℝ)) (ih (by have := hτ u v huv; omega))
      · simp only [huv, ↓reduceDIte]
    · simp only [hk, ↓reduceIte]; exact ih (by omega)

/-! ### 2. Crew and Fire Shortest-Path Pricing (Algorithms 4 and 5) -/

/-- Adjusted arc cost for crew pricing: subtracts `ρ g τ(n₁)` on working arcs `(n₁, n₂)`. -/
noncomputable def crewPricingArcCost {T : ℕ} {G : Type*} (spec : CrewSpec T G)
    (ρ : G → ℕ → ℝ) {n₁ n₂ : CrewNode spec} (h : (crewDigraph spec).Adj n₁ n₂) : ℝ := by
  classical
  exact if hg : ∃ g : G, IsCrewWorkingArc spec n₁ n₂ g n₁.time then
    crewArcCost spec h - ρ (Classical.choose hg) n₁.time
  else crewArcCost spec h

/-- Definitional formula for `crewPricingArcCost`. -/
theorem crewPricingArcCost_def {T : ℕ} {G : Type*} (spec : CrewSpec T G)
    (ρ : G → ℕ → ℝ) {n₁ n₂ : CrewNode spec} (h : (crewDigraph spec).Adj n₁ n₂) :
    crewPricingArcCost spec ρ h =
      @dite ℝ (∃ g : G, IsCrewWorkingArc spec n₁ n₂ g n₁.time) (Classical.propDecidable _)
        (fun hg ↦ crewArcCost spec h - ρ (Classical.choose hg) n₁.time)
        (fun _ ↦ crewArcCost spec h) := by rfl

/-- Minimum crew reduced cost computed via topological shortest path over `crewDigraph (crews j)`.
-/
noncomputable def crewShortestReducedCost {T J : ℕ} {G : Type*}
    (crews : Fin J → CrewSpec T G) (ρ : G → ℕ → ℝ) (π : Fin J → ℝ) (j : Fin J) :
    WithTop ℝ :=
  WithTop.map (· - π j)
    ((Finset.univ.filter (fun v : CrewNode (crews j) ↦ v.time = T + 1)).inf
      (fun v ↦ topologicalShortestDist (crewDigraph (crews j)) CrewNode.time
        (fun _ _ h ↦ crewDigraph_time_lt h) (crewPricingArcCost (crews j) ρ) .start v))

/-- Definitional formula for `crewShortestReducedCost`. -/
theorem crewShortestReducedCost_def {T J : ℕ} {G : Type*}
    (crews : Fin J → CrewSpec T G) (ρ : G → ℕ → ℝ) (π : Fin J → ℝ) (j : Fin J) :
    crewShortestReducedCost crews ρ π j =
      WithTop.map (· - π j)
        ((Finset.univ.filter (fun v : CrewNode (crews j) ↦ v.time = T + 1)).inf
          (fun v ↦ topologicalShortestDist (crewDigraph (crews j)) CrewNode.time
            (fun _ _ h ↦ crewDigraph_time_lt h) (crewPricingArcCost (crews j) ρ) .start v)) := by
  rfl

private theorem list_sum_map_sub {α : Type*} (l : List α) (f g : α → ℝ) :
    (l.map (fun x ↦ f x - g x)).sum = (l.map f).sum - (l.map g).sum := by
  induction l with | nil => simp | cons x xs ih => simp [ih]; ring

private theorem list_sum_map_add {α : Type*} (l : List α) (f g : α → ℝ) :
    (l.map (fun x ↦ f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with | nil => simp | cons x xs ih => simp [ih]; ring

private theorem list_sum_map_swap_finset {α β : Type*} (l : List α) (s : Finset β)
    (f : α → β → ℝ) :
    (l.map (fun x ↦ ∑ b ∈ s, f x b)).sum = ∑ b ∈ s, (l.map (fun x ↦ f x b)).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, ← Finset.sum_add_distrib]

private theorem crewWalk_sum_ite_time {T : ℕ} {G : Type*} {spec : CrewSpec T G}
    (τ₀ : ℕ) (P : (Σ u v, (crewDigraph spec).AdjHom u v) → Prop) [DecidablePred P]
    (htP : ∀ a, P a → a.1.time = τ₀) (r : ℝ) (s : CrewNode spec) :
    ∀ {t : CrewNode spec} (p : ArrowWalk (crewDigraph spec).AdjHom s t),
      (p.arrows.map (fun a ↦ if P a then r else 0)).sum =
        if ∃ a ∈ p.arrows, P a then r else 0 := by
  intro t p; induction p with
  | nil => simp
  | @cons y z q e ih =>
    have ih' : ((ArrowWalk.arrows q).map (fun a ↦ if P a then r else 0)).sum =
        if ∃ a ∈ ArrowWalk.arrows q, P a then r else 0 := ih
    change ((ArrowWalk.cons q e).arrows.map (fun a ↦ if P a then r else 0)).sum = _
    rw [ArrowWalk.arrows_cons, List.map_append, List.sum_append, ih']
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    by_cases he : P ⟨y, z, e⟩
    · have hnone : ¬∃ a ∈ ArrowWalk.arrows q, P a := by
        rintro ⟨a, ha, hpa⟩
        obtain ⟨_, q₂, _⟩ := ArrowWalk.exists_eq_comp_cons_comp_of_mem_arrows ha
        have h1 := htP a hpa; have h2 := htP ⟨y, z, e⟩ he
        have hlt : a.1.time < a.2.1.time := crewDigraph_time_lt a.2.2.down
        have hle : a.2.1.time ≤ y.time := crewWalk_time_le q₂
        change a.1.time = τ₀ at h1; change y.time = τ₀ at h2; omega
      have hex : ∃ a ∈ ArrowWalk.arrows q ++ [⟨y, z, e⟩], P a :=
        ⟨⟨y, z, e⟩, List.mem_append.mpr (Or.inr (List.mem_singleton_self _)), he⟩
      simp only [hex, hnone, he, ↓reduceIte]; ring
    · have heqv : (∃ a ∈ ArrowWalk.arrows q ++ [⟨y, z, e⟩], P a) ↔
          (∃ a ∈ ArrowWalk.arrows q, P a) := by simp [he]
      simp only [heqv, he, ↓reduceIte, add_zero]

/-- Exact walk-cost identity for `crewPricingArcCost`: subtracting `π j` from the adjusted walk
cost of any crew route `p` yields `crewReducedCost crews ρ π j p`. -/
theorem walkCost_crewPricingArcCost_eq {T J : ℕ} {G : Type*} [Fintype G]
    (crews : Fin J → CrewSpec T G) (ρ : G → ℕ → ℝ) (π : Fin J → ℝ)
    (j : Fin J) (p : CrewRoute (crews j)) :
    walkCost (crewPricingArcCost (crews j) ρ) p.walk - π j =
      crewReducedCost crews ρ π j p := by
  classical
  let spec := crews j
  let reward : (Σ u v, (crewDigraph spec).AdjHom u v) → ℝ := fun a ↦
    @dite ℝ (∃ g : G, IsCrewWorkingArc spec a.1 a.2.1 g a.1.time) (Classical.propDecidable _)
      (fun hg ↦ ρ (Classical.choose hg) a.1.time) (fun _ ↦ 0)
  have harc : ∀ a : Σ u v, (crewDigraph spec).AdjHom u v,
      crewPricingArcCost spec ρ a.2.2.down = crewArcCost spec a.2.2.down - reward a := by
    intro a; rw [crewPricingArcCost_def]; dsimp only [reward]; split_ifs <;> ring
  have hwalk : walkCost (crewPricingArcCost spec ρ) p.walk =
      crewRouteCost p - (p.walk.arrows.map reward).sum := by
    rw [walkCost_def, crewRouteCost_def, ← list_sum_map_sub]
    exact congrArg List.sum (List.map_congr_left fun a _ ↦ harc a)
  have hreward_eq : (p.walk.arrows.map reward).sum =
      ∑ g : G, ∑ t ∈ Finset.Icc 1 T, (crewAssign p g t : ℝ) * ρ g t := by
    have hterm : ∀ a ∈ p.walk.arrows,
        reward a = ∑ g : G, ∑ t ∈ Finset.Icc 1 T,
          @ite ℝ (IsCrewWorkingArc spec a.1 a.2.1 g t) (Classical.propDecidable _) (ρ g t) 0 := by
      intro a ha
      obtain ⟨_, p₂, _⟩ := ArrowWalk.exists_eq_comp_cons_comp_of_mem_arrows ha
      have ha1 : 1 ≤ a.1.time := CrewNode.one_le_time a.1
      have ha_le : a.2.1.time ≤ p.target.time := crewWalk_time_le p₂
      have ha2 : a.1.time < a.2.1.time := crewDigraph_time_lt a.2.2.down
      have haT : a.1.time ≤ T := by have := p.target_time; omega
      have hat_mem : a.1.time ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨ha1, haT⟩
      dsimp only [reward]
      split_ifs with hg
      · set g₀ := Classical.choose hg
        have hg₀ : IsCrewWorkingArc spec a.1 a.2.1 g₀ a.1.time := Classical.choose_spec hg
        rw [Finset.sum_eq_single g₀]
        · rw [Finset.sum_eq_single a.1.time]
          · split_ifs; rfl
          · intro t _ ht; split_ifs with hw
            · exact absurd (isCrewWorkingArc_unique_fire hw hg₀).2 ht
            · rfl
          · exact fun h ↦ absurd hat_mem h
        · intro g _ hne; exact Finset.sum_eq_zero fun t _ ↦ by
            split_ifs with hw
            · exact absurd (isCrewWorkingArc_unique_fire hw hg₀).1 hne
            · rfl
        · exact fun h ↦ absurd (Finset.mem_univ g₀) h
      · symm; exact Finset.sum_eq_zero fun g _ ↦ Finset.sum_eq_zero fun t _ ↦ by
          split_ifs with hw
          · have ht : t = a.1.time := (isCrewWorkingArc_iff.mp hw).2.2.symm
            subst ht; exact absurd ⟨g, hw⟩ hg
          · rfl
    rw [List.map_congr_left hterm, list_sum_map_swap_finset]
    refine Finset.sum_congr rfl fun g _ ↦ ?_; rw [list_sum_map_swap_finset]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [crewWalk_sum_ite_time t (fun a ↦ IsCrewWorkingArc spec a.1 a.2.1 g t)
      (fun a hw ↦ (isCrewWorkingArc_iff.mp hw).2.2) (ρ g t) .start p.walk]
    rcases crewAssign_mem_zero_one p g t with h0 | h1
    · have hnone := crewAssign_eq_zero_iff.mp h0
      rw [h0]; split_ifs with hex <;> first | exact absurd hex hnone | simp
    · have hex := crewAssign_eq_one_iff.mp h1
      rw [h1]; split_ifs with hno
      · simp
      · exact absurd hex hno
  rw [hwalk, hreward_eq, crewReducedCost_def]

private theorem pricing_inf_eq_sinks_inf {V : Type*} [Fintype V]
    (D : Digraph V) (τ : V → ℕ) (hτ : ∀ u v, D.Adj u v → τ u < τ v)
    (c : ∀ {u v}, D.Adj u v → ℝ) (s : V) (P : V → Prop) [DecidablePred P]
    {W : Type*} [Fintype W] (toTarget : W → V)
    (toWalk : ∀ w : W, ArrowWalk D.AdjHom s (toTarget w))
    (hP : ∀ w : W, P (toTarget w)) (ofWalk : ∀ v : V, P v → ArrowWalk D.AdjHom s v → W)
    (hof_cost : ∀ v (hv : P v) (p : ArrowWalk D.AdjHom s v),
      walkCost c (toWalk (ofWalk v hv p)) = walkCost c p) (dual : ℝ) :
    WithTop.map (· - dual) ((Finset.univ.filter P).inf (topologicalShortestDist D τ hτ c s)) =
      Finset.univ.inf (fun w : W ↦ ((walkCost c (toWalk w) - dual : ℝ) : WithTop ℝ)) := by
  let sinks := Finset.univ.filter P; let dist := topologicalShortestDist D τ hτ c s
  have hinf_walk : sinks.inf dist =
      Finset.univ.inf (fun w : W ↦ (walkCost c (toWalk w) : WithTop ℝ)) := by
    apply le_antisymm
    · refine Finset.le_inf fun w _ ↦ ?_
      exact (Finset.inf_le (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP w⟩)).trans
        (topologicalShortestDist_le_walkCost D τ hτ c (toWalk w))
    · by_cases htop : sinks.inf dist = ⊤
      · rw [htop]; exact le_top
      · have hne : sinks.Nonempty := by
          by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
          exact htop (by simp [hempty])
        obtain ⟨v, hv_mem, hv_eq⟩ := Finset.exists_mem_eq_inf sinks hne dist
        have hv_lt : dist v < ⊤ := lt_top_iff_ne_top.mpr (hv_eq ▸ htop)
        obtain ⟨p, hp⟩ := exists_walk_eq_topologicalShortestDist D τ hτ c s v hv_lt
        have hvP : P v := (Finset.mem_filter.mp hv_mem).2
        refine (Finset.inf_le (Finset.mem_univ (ofWalk v hvP p))).trans_eq ?_
        dsimp only [dist] at hv_eq; rw [hof_cost v hvP p, ← hp, ← hv_eq]
  change WithTop.map (· - dual) (sinks.inf dist) = _; rw [hinf_walk]
  apply le_antisymm
  · refine Finset.le_inf fun w _ ↦ ?_
    have hle := Finset.inf_le (f := fun r : W ↦ (walkCost c (toWalk r) : WithTop ℝ))
      (Finset.mem_univ w)
    cases h : Finset.univ.inf (fun r : W ↦ (walkCost c (toWalk r) : WithTop ℝ)) with
    | top => rw [h] at hle; exact absurd hle (not_le_of_gt (WithTop.coe_lt_top _))
    | coe r =>
      rw [h, WithTop.coe_le_coe] at hle
      simp only [WithTop.map_coe, WithTop.coe_le_coe]; linarith
  · by_cases htop : (Finset.univ.inf fun r : W ↦ (walkCost c (toWalk r) : WithTop ℝ)) = ⊤
    · rw [htop]; simp
    · have hne : (Finset.univ : Finset W).Nonempty := by
        by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
        exact htop (by simp [hempty])
      obtain ⟨w, _, hw_eq⟩ := Finset.exists_mem_eq_inf (Finset.univ : Finset W) hne
        (fun r : W ↦ (walkCost c (toWalk r) : WithTop ℝ))
      refine (Finset.inf_le (Finset.mem_univ w)).trans_eq ?_; rw [hw_eq]; rfl

/-- Exact equivalence between `crewShortestReducedCost` and the minimum crew reduced cost. -/
theorem crewShortestReducedCost_eq_inf {T J : ℕ} {G : Type*} [Fintype G]
    (crews : Fin J → CrewSpec T G) (ρ : G → ℕ → ℝ) (π : Fin J → ℝ) (j : Fin J) :
    crewShortestReducedCost crews ρ π j =
      Finset.univ.inf (fun p : CrewRoute (crews j) ↦
        (crewReducedCost crews ρ π j p : WithTop ℝ)) := by
  classical
  have h := pricing_inf_eq_sinks_inf (crewDigraph (crews j)) CrewNode.time
    (fun _ _ e ↦ crewDigraph_time_lt e) (crewPricingArcCost (crews j) ρ) .start
    (fun v : CrewNode (crews j) ↦ v.time = T + 1)
    (fun p : CrewRoute (crews j) ↦ p.target) (fun p ↦ p.walk) (fun p ↦ p.target_time)
    (fun v hv w ↦ ⟨v, hv, w⟩) (fun _ _ _ ↦ rfl) (π j)
  rw [crewShortestReducedCost_def, h]
  refine Finset.inf_congr rfl fun p _ ↦ ?_; rw [walkCost_crewPricingArcCost_eq]

/-- Adjusted arc cost for fire pricing: adds `x_a * ρ_{τ(n₁)}` to each arc `(n₁, n₂)`. -/
noncomputable def firePricingArcCost {T J : ℕ} (spec : FireSpec T J)
    (ρ : ℕ → ℝ) {n₁ n₂ : FireNode spec} (h : (fireDigraph spec).Adj n₁ n₂) : ℝ :=
  fireArcCost h + (fireArcReqCrews h : ℝ) * ρ n₁.time

/-- Definitional formula for `firePricingArcCost`. -/
theorem firePricingArcCost_def {T J : ℕ} (spec : FireSpec T J)
    (ρ : ℕ → ℝ) {n₁ n₂ : FireNode spec} (h : (fireDigraph spec).Adj n₁ n₂) :
    firePricingArcCost spec ρ h = fireArcCost h + (fireArcReqCrews h : ℝ) * ρ n₁.time := by rfl

/-- Minimum fire reduced cost computed via topological shortest path over `fireDigraph (fires g)`.
-/
noncomputable def fireShortestReducedCost {T J : ℕ} {G : Type*}
    (fires : G → FireSpec T J) (ρ : G → ℕ → ℝ) (σ : G → ℝ) (g : G) : WithTop ℝ :=
  WithTop.map (· - σ g)
    ((Finset.univ.filter (fun v : FireNode (fires g) ↦ v.time = T + 1)).inf
      (fun v ↦ topologicalShortestDist (fireDigraph (fires g)) FireNode.time
        (fun _ _ h ↦ fireDigraph_time_lt h) (firePricingArcCost (fires g) (ρ g)) .start v))

/-- Definitional formula for `fireShortestReducedCost`. -/
theorem fireShortestReducedCost_def {T J : ℕ} {G : Type*}
    (fires : G → FireSpec T J) (ρ : G → ℕ → ℝ) (σ : G → ℝ) (g : G) :
    fireShortestReducedCost fires ρ σ g =
      WithTop.map (· - σ g)
        ((Finset.univ.filter (fun v : FireNode (fires g) ↦ v.time = T + 1)).inf
          (fun v ↦ topologicalShortestDist (fireDigraph (fires g)) FireNode.time
            (fun _ _ h ↦ fireDigraph_time_lt h) (firePricingArcCost (fires g) (ρ g)) .start v)) :=
  by rfl

/-- Exact walk-cost identity for `firePricingArcCost`. -/
theorem walkCost_firePricingArcCost_eq {T J : ℕ} {G : Type*}
    (fires : G → FireSpec T J) (ρ : G → ℕ → ℝ) (σ : G → ℝ) (g : G) (q : FirePlan (fires g)) :
    walkCost (firePricingArcCost (fires g) (ρ g)) q.walk - σ g =
      fireReducedCost fires ρ σ g q := by
  classical
  let spec := fires g
  have hwalk : walkCost (firePricingArcCost spec (ρ g)) q.walk = firePlanCost q +
      (q.walk.arrows.map (fun a ↦ (fireArcReqCrews a.2.2.down : ℝ) * ρ g a.1.time)).sum := by
    rw [walkCost_def, firePlanCost_def, ← list_sum_map_add]; rfl
  have hdem : (q.walk.arrows.map (fun a ↦ (fireArcReqCrews a.2.2.down : ℝ) * ρ g a.1.time)).sum =
      ∑ t ∈ Finset.Icc 1 T, (fireDemand q t : ℝ) * ρ g t := by
    have hterm : ∀ a ∈ q.walk.arrows,
        (fireArcReqCrews a.2.2.down : ℝ) * ρ g a.1.time =
          ∑ t ∈ Finset.Icc 1 T,
            if a.1.time = t then (fireArcReqCrews a.2.2.down : ℝ) * ρ g t else 0 := by
      intro a ha
      obtain ⟨_, p₂, _⟩ := ArrowWalk.exists_eq_comp_cons_comp_of_mem_arrows ha
      have ha1 : 1 ≤ a.1.time := FireNode.one_le_time a.1
      have ha_le : a.2.1.time ≤ q.target.time := fireWalk_time_le p₂
      have ha2 : a.1.time < a.2.1.time := fireDigraph_time_lt a.2.2.down
      have haT : a.1.time ≤ T := by have := q.target_time; omega
      have hat_mem : a.1.time ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨ha1, haT⟩
      rw [Finset.sum_eq_single a.1.time]
      · simp
      · intro t _ hne; simp [hne.symm]
      · exact fun h ↦ absurd hat_mem h
    rw [List.map_congr_left hterm, list_sum_map_swap_finset]
    refine Finset.sum_congr rfl fun t _ ↦ ?_; rw [fireDemand_def]
    induction q.walk.arrows with
    | nil => simp
    | cons a l ih =>
      rw [List.map_cons, List.sum_cons, List.filter_cons]
      by_cases hat : a.1.time = t
      · simp only [hat, ↓reduceIte, decide_true, List.map_cons, List.sum_cons, Nat.cast_add]
        rw [add_mul, ih]
      · simp only [hat, ↓reduceIte, decide_false, Bool.false_eq_true, zero_add]; exact ih
  rw [hwalk, hdem, fireReducedCost_def]

/-- Exact equivalence between `fireShortestReducedCost` and the minimum fire reduced cost. -/
theorem fireShortestReducedCost_eq_inf {T J : ℕ} {G : Type*}
    (fires : G → FireSpec T J) (ρ : G → ℕ → ℝ) (σ : G → ℝ) (g : G) :
    fireShortestReducedCost fires ρ σ g =
      Finset.univ.inf (fun q : FirePlan (fires g) ↦
        (fireReducedCost fires ρ σ g q : WithTop ℝ)) := by
  classical
  have h := pricing_inf_eq_sinks_inf (fireDigraph (fires g)) FireNode.time
    (fun _ _ e ↦ fireDigraph_time_lt e) (firePricingArcCost (fires g) (ρ g)) .start
    (fun v : FireNode (fires g) ↦ v.time = T + 1)
    (fun q : FirePlan (fires g) ↦ q.target) (fun q ↦ q.walk) (fun q ↦ q.target_time)
    (fun v hv w ↦ ⟨v, hv, w⟩) (fun _ _ _ ↦ rfl) (σ g)
  rw [fireShortestReducedCost_def, h]
  refine Finset.inf_congr rfl fun q _ ↦ ?_; rw [walkCost_firePricingArcCost_eq]

/-! ### 3. Dynamic Programming Cost-to-Go Formulations -/

/-- Minimum required crews for a transition from state `s` at time `t` to discretized state `s'`.
-/
noncomputable def minReqCrews {T J : ℕ} (spec : FireSpec T J) (t : ℕ) (s s' : ℝ) : ℕ := by
  classical
  exact if h : ∃ x : ℕ, x ≤ J ∧
      ceilState spec.states spec.states_nonempty (spec.transition t s x) = s' then
    Nat.find h
  else 0

/-- Specification of `minReqCrews` whenever `s'` is reachable within budget `J`. -/
theorem minReqCrews_spec {T J : ℕ} (spec : FireSpec T J) (t : ℕ) (s s' : ℝ)
    (h : ∃ x : ℕ, x ≤ J ∧
      ceilState spec.states spec.states_nonempty (spec.transition t s x) = s') :
    minReqCrews spec t s s' ≤ J ∧
      ceilState spec.states spec.states_nonempty
        (spec.transition t s (minReqCrews spec t s s')) = s' ∧
      ∀ x : ℕ, x ≤ J →
        ceilState spec.states spec.states_nonempty (spec.transition t s x) = s' →
        minReqCrews spec t s s' ≤ x := by
  classical
  rw [minReqCrews]; simp only [h, ↓reduceDIte]
  exact ⟨(Nat.find_spec h).1, (Nat.find_spec h).2, fun x hxJ hx ↦ Nat.find_min' h ⟨hxJ, hx⟩⟩

private theorem fireArcReqCrews_eq_minReqCrews {T J : ℕ} {spec : FireSpec T J}
    {n₁ n₂ : FireNode spec} (h : (fireDigraph spec).Adj n₁ n₂) :
    fireArcReqCrews h = minReqCrews spec n₁.time n₁.state n₂.state := by
  classical
  have hsp := fireArcReqCrews_spec h
  have hex : ∃ x : ℕ, x ≤ J ∧
      ceilState spec.states spec.states_nonempty (spec.transition n₁.time n₁.state x) =
        n₂.state := ⟨fireArcReqCrews h, hsp.1, hsp.2.1⟩
  rw [minReqCrews]; simp only [hex, ↓reduceDIte]
  exact le_antisymm (hsp.2.2 _ (Nat.find_spec hex).2) (Nat.find_min' hex ⟨hsp.1, hsp.2.1⟩)

/-- Dynamic programming cost-to-go function `J_t(s)` for the fire pricing subproblem over
periods `t = 1, ..., T + 1` with terminal value `h(s) - σ` at `t = T + 1`. -/
noncomputable def fireCostToGo {T J : ℕ} (spec : FireSpec T J) (ρ : ℕ → ℝ) (σ : ℝ) :
    ℕ → ℝ → ℝ
  | t, s =>
    if t ≤ T then
      let succStates := (Finset.range (J + 1)).image
        (fun x ↦ ceilState spec.states spec.states_nonempty (spec.transition t s x))
      have hne : succStates.Nonempty :=
        ⟨_, Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.zero_lt_succ J))⟩
      succStates.inf' hne fun s' ↦
        let x := minReqCrews spec t s s'
        spec.stageCost t s x + (x : ℝ) * ρ t + fireCostToGo spec ρ σ (t + 1) s'
    else spec.terminalCost s - σ
termination_by t _ => T + 1 - t

/-- Terminal condition of `fireCostToGo` at `t = T + 1`. -/
@[simp]
theorem fireCostToGo_terminal {T J : ℕ} (spec : FireSpec T J) (ρ : ℕ → ℝ) (σ : ℝ) (s : ℝ) :
    fireCostToGo spec ρ σ (T + 1) s = spec.terminalCost s - σ :=
  show fireCostToGo spec ρ σ (T + 1) s = _ from by
    have hnot : ¬ (T + 1 ≤ T) := by omega
    rw [fireCostToGo]; simp only [hnot, ↓reduceIte]

/-- One-step Bellman equation for `fireCostToGo` at periods `t ≤ T`. -/
theorem fireCostToGo_step {T J : ℕ} (spec : FireSpec T J)
    (ρ : ℕ → ℝ) (σ : ℝ) {t : ℕ} (ht : t ≤ T) (s : ℝ) :
    fireCostToGo spec ρ σ t s =
      ((Finset.range (J + 1)).image
        (fun x ↦ ceilState spec.states spec.states_nonempty (spec.transition t s x))).inf'
        ⟨_, Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.zero_lt_succ J))⟩
        (fun s' ↦ let x := minReqCrews spec t s s'
          spec.stageCost t s x + (x : ℝ) * ρ t + fireCostToGo spec ρ σ (t + 1) s') := by
  rw [fireCostToGo]; simp only [ht, ↓reduceIte]

private theorem arrowWalk_cons_or_nil {V : Type*} {Q : V → V → Type*} {s t : V}
    (w : ArrowWalk Q s t) :
    (∃ h : s = t, w = h ▸ ArrowWalk.nil s) ∨
    (∃ (mid : V) (e : Q s mid) (w' : ArrowWalk Q mid t),
      w = ((ArrowWalk.nil s).cons e).comp w') := by
  induction w with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | @cons y z p e ih =>
    rcases ih with ⟨rfl, rfl⟩ | ⟨mid, e₀, p', rfl⟩
    · exact Or.inr ⟨z, e, ArrowWalk.nil z, rfl⟩
    · exact Or.inr ⟨mid, e₀, p'.cons e, rfl⟩

private theorem fireCostToGo_step_attains {T J : ℕ} (spec : FireSpec T J)
    (ρ : ℕ → ℝ) (σ : ℝ) (n : FireNode spec) (hn1 : 1 ≤ n.time) (hnT : n.time ≤ T) :
    ∃ (mid : FireNode spec) (hadj : (fireDigraph spec).Adj n mid), mid.time = n.time + 1 ∧
      fireCostToGo spec ρ σ n.time n.state =
        spec.stageCost n.time n.state (fireArcReqCrews hadj) +
          (fireArcReqCrews hadj : ℝ) * ρ n.time + fireCostToGo spec ρ σ mid.time mid.state := by
  let succStates := (Finset.range (J + 1)).image
    (fun x ↦ ceilState spec.states spec.states_nonempty (spec.transition n.time n.state x))
  have hne : succStates.Nonempty :=
    ⟨_, Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.zero_lt_succ J))⟩
  obtain ⟨s', hs'_mem, hs'_eq⟩ := Finset.exists_mem_eq_inf' hne (fun s' ↦
    let x := minReqCrews spec n.time n.state s'
    spec.stageCost n.time n.state x + (x : ℝ) * ρ n.time + fireCostToGo spec ρ σ (n.time + 1) s')
  obtain ⟨x, hxlt, hxceil⟩ := Finset.mem_image.mp hs'_mem; rw [Finset.mem_range] at hxlt
  have hs'_states : s' ∈ spec.states := hxceil ▸ ceilState_mem spec.states spec.states_nonempty _
  let mid : FireNode spec := .later ⟨s', hs'_states⟩ ⟨n.time - 1, by omega⟩
  have hmid_time : mid.time = n.time + 1 := by simp [mid]; omega
  have hadj : (fireDigraph spec).Adj n mid :=
    ⟨hmid_time, x, by omega, by simp [mid, hxceil]⟩
  refine ⟨mid, hadj, hmid_time, ?_⟩
  rw [fireCostToGo_step spec ρ σ hnT, hmid_time, fireArcReqCrews_eq_minReqCrews hadj]
  dsimp only [succStates] at hs'_eq; exact hs'_eq

private theorem fireCostToGo_node_eq {T J : ℕ} (spec : FireSpec T J) (ρ : ℕ → ℝ) (σ : ℝ) :
    ∀ (k : ℕ) (n : FireNode spec), 1 ≤ n.time → n.time ≤ T → T - n.time = k →
      (∀ (target : FireNode spec) (_ : target.time = T + 1)
          (w : ArrowWalk (fireDigraph spec).AdjHom n target),
        fireCostToGo spec ρ σ n.time n.state ≤ walkCost (firePricingArcCost spec ρ) w - σ) ∧
      (∃ (target : FireNode spec) (_ : target.time = T + 1)
          (w : ArrowWalk (fireDigraph spec).AdjHom n target),
        fireCostToGo spec ρ σ n.time n.state = walkCost (firePricingArcCost spec ρ) w - σ) := by
  intro k; induction k with
  | zero =>
    intro n hn1 hnT hk; have hn_eq : n.time = T := by omega
    refine ⟨fun target htarget w ↦ ?_, ?_⟩
    · rcases arrowWalk_cons_or_nil w with ⟨rfl, rfl⟩ | ⟨mid, e, w', rfl⟩
      · omega
      · have hmid_time : mid.time = T + 1 := by have := e.down.1; omega
        rcases arrowWalk_cons_or_nil w' with ⟨rfl, rfl⟩ | ⟨mid2, e2, _, rfl⟩
        · simp only [walkCost_comp, walkCost_cons, walkCost_nil, zero_add, add_zero]
          rw [firePricingArcCost_def, fireArcCost_def, fireArcReqCrews_eq_minReqCrews e.down]
          have hmem : mid.state ∈ (Finset.range (J + 1)).image
              (fun x ↦ ceilState spec.states spec.states_nonempty
                (spec.transition n.time n.state x)) := by
            obtain ⟨x, hxJ, hxceil⟩ := e.down.2
            exact Finset.mem_image.mpr ⟨x, Finset.mem_range.mpr (by omega), hxceil⟩
          rw [fireCostToGo_step spec ρ σ hnT]
          refine (Finset.inf'_le _ hmem).trans_eq ?_
          rw [hn_eq, fireCostToGo_terminal]; simp only [↓reduceIte]; ring
        · have := e2.down.1; have := fireWalk_time_le ‹_›; omega
    · obtain ⟨target, hadj, htarget_time, hstep⟩ := fireCostToGo_step_attains spec ρ σ n hn1 hnT
      refine ⟨target, by omega, (ArrowWalk.nil n).cons ⟨hadj⟩, ?_⟩
      rw [hstep, htarget_time, hn_eq, fireCostToGo_terminal]
      simp only [walkCost_cons, walkCost_nil, zero_add, firePricingArcCost_def, fireArcCost_def]
      rw [fireArcReqCrews_eq_minReqCrews hadj]; simp only [hn_eq, ↓reduceIte]; ring
  | succ k ih =>
    intro n hn1 hnT hk; have hn_lt : n.time < T := by omega
    refine ⟨fun target htarget w ↦ ?_, ?_⟩
    · rcases arrowWalk_cons_or_nil w with ⟨rfl, rfl⟩ | ⟨mid, e, w', rfl⟩
      · omega
      · have hmid_time : mid.time = n.time + 1 := e.down.1
        have hih := (ih mid (by omega) (by omega) (by omega)).1 target htarget w'
        have hmem : mid.state ∈ (Finset.range (J + 1)).image
            (fun x ↦ ceilState spec.states spec.states_nonempty
              (spec.transition n.time n.state x)) := by
          obtain ⟨x, hxJ, hxceil⟩ := e.down.2
          exact Finset.mem_image.mpr ⟨x, Finset.mem_range.mpr (by omega), hxceil⟩
        rw [fireCostToGo_step spec ρ σ hnT]; refine (Finset.inf'_le _ hmem).trans ?_
        rw [← hmid_time, walkCost_comp, walkCost_cons, walkCost_nil, zero_add,
          firePricingArcCost_def, fireArcCost_def, fireArcReqCrews_eq_minReqCrews e.down]
        simp only [hn_lt.ne, ↓reduceIte]; linarith
    · obtain ⟨mid, hadj, hmid_time, hstep⟩ := fireCostToGo_step_attains spec ρ σ n hn1 hnT
      obtain ⟨target, htarget_time, w', hw'⟩ := (ih mid (by omega) (by omega) (by omega)).2
      refine ⟨target, htarget_time, ((ArrowWalk.nil n).cons ⟨hadj⟩).comp w', ?_⟩
      rw [hstep, hw', walkCost_comp, walkCost_cons, walkCost_nil, zero_add,
        firePricingArcCost_def, fireArcCost_def]
      rw [fireArcReqCrews_eq_minReqCrews hadj]; simp only [hn_lt.ne, ↓reduceIte]; ring

/-- Exact equivalence between `fireCostToGo` and the minimum fire reduced cost. -/
theorem fireCostToGo_eq_inf_fireReducedCost {T J : ℕ} {G : Type*}
    (fires : G → FireSpec T J) (ρ : G → ℕ → ℝ) (σ : G → ℝ) (g : G) (hT : 0 < T) :
    (fireCostToGo (fires g) (ρ g) (σ g) 1 (fires g).initState : WithTop ℝ) =
      Finset.univ.inf (fun q : FirePlan (fires g) ↦
        (fireReducedCost fires ρ σ g q : WithTop ℝ)) := by
  let spec := fires g
  have hmain := fireCostToGo_node_eq spec (ρ g) (σ g) (T - 1) .start (by simp) hT rfl
  apply le_antisymm
  · refine Finset.le_inf fun q _ ↦ ?_
    have hle := hmain.1 q.target q.target_time q.walk
    rw [walkCost_firePricingArcCost_eq fires ρ σ g q] at hle; exact WithTop.coe_le_coe.mpr hle
  · obtain ⟨target, htarget, w, heq⟩ := hmain.2
    let q : FirePlan spec := ⟨target, htarget, w⟩
    refine (Finset.inf_le (Finset.mem_univ q)).trans_eq ?_
    rw [← walkCost_firePricingArcCost_eq fires ρ σ g q, ← heq]; rfl

/-- Exact equality between `fireCostToGo` and `fireShortestReducedCost` for `0 < T`. -/
theorem fireCostToGo_eq_fireShortestReducedCost {T J : ℕ} {G : Type*}
    (fires : G → FireSpec T J) (ρ : G → ℕ → ℝ) (σ : G → ℝ) (g : G) (hT : 0 < T) :
    (fireCostToGo (fires g) (ρ g) (σ g) 1 (fires g).initState : WithTop ℝ) =
      fireShortestReducedCost fires ρ σ g := by
  exact (fireCostToGo_eq_inf_fireReducedCost fires ρ σ g hT).trans
    (fireShortestReducedCost_eq_inf fires ρ σ g).symm

/-- Action-minimizing dynamic programming cost-to-go recursion over crew levels `x ≤ J` with
terminal value `h(s) - σ` at `t = T + 1`. -/
noncomputable def fireActionCostToGo {T J : ℕ} (spec : FireSpec T J) (ρ : ℕ → ℝ) (σ : ℝ) :
    ℕ → ℝ → ℝ
  | t, s =>
    if t ≤ T then
      (Finset.range (J + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ J)⟩ fun x ↦
        spec.stageCost t s x + (x : ℝ) * ρ t +
          fireActionCostToGo spec ρ σ (t + 1)
            (ceilState spec.states spec.states_nonempty (spec.transition t s x))
    else spec.terminalCost s - σ
termination_by t _ => T + 1 - t
decreasing_by exact Nat.sub_lt_sub_left (by omega) (Nat.lt_succ_self t)

/-- Terminal condition of `fireActionCostToGo` at `t = T + 1`. -/
@[simp]
theorem fireActionCostToGo_terminal {T J : ℕ} (spec : FireSpec T J) (ρ : ℕ → ℝ) (σ : ℝ) (s : ℝ) :
    fireActionCostToGo spec ρ σ (T + 1) s = spec.terminalCost s - σ :=
  show fireActionCostToGo spec ρ σ (T + 1) s = _ from by
    have hnot : ¬ (T + 1 ≤ T) := by omega
    rw [fireActionCostToGo]; simp only [hnot, ↓reduceIte]

/-- One-step Bellman equation for `fireActionCostToGo` at periods `t ≤ T`. -/
theorem fireActionCostToGo_step {T J : ℕ} (spec : FireSpec T J)
    (ρ : ℕ → ℝ) (σ : ℝ) {t : ℕ} (ht : t ≤ T) (s : ℝ) :
    fireActionCostToGo spec ρ σ t s =
      (Finset.range (J + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ J)⟩ fun x ↦
        spec.stageCost t s x + (x : ℝ) * ρ t +
          fireActionCostToGo spec ρ σ (t + 1)
            (ceilState spec.states spec.states_nonempty (spec.transition t s x)) :=
  show fireActionCostToGo spec ρ σ t s = _ from by
    rw [fireActionCostToGo]; simp only [ht, ↓reduceIte]

/-- Action-minimizing cost-to-go is always at most `fireCostToGo`. -/
theorem fireActionCostToGo_le_fireCostToGo {T J : ℕ} (spec : FireSpec T J) (ρ : ℕ → ℝ) (σ : ℝ) :
    ∀ (k : ℕ) (t : ℕ) (s : ℝ), T + 1 - t = k →
      fireActionCostToGo spec ρ σ t s ≤ fireCostToGo spec ρ σ t s := by
  classical
  intro k; induction k with
  | zero =>
    intro t s hk; have ht : ¬ t ≤ T := by omega
    rw [fireActionCostToGo, fireCostToGo]; simp only [ht, ↓reduceIte]; exact le_rfl
  | succ k ih =>
    intro t s hk; have ht : t ≤ T := by omega
    rw [fireActionCostToGo_step spec ρ σ ht, fireCostToGo_step spec ρ σ ht]
    refine Finset.le_inf' _ _ fun s' hs' ↦ ?_
    obtain ⟨x, hxlt, hxceil⟩ := Finset.mem_image.mp hs'; rw [Finset.mem_range] at hxlt
    have hex : ∃ y : ℕ, y ≤ J ∧
        ceilState spec.states spec.states_nonempty (spec.transition t s y) = s' :=
      ⟨x, by omega, hxceil⟩
    set xMin := minReqCrews spec t s s'
    have hxMin_eq : xMin = Nat.find hex := by simp only [xMin, minReqCrews, hex, ↓reduceDIte]
    have hxMin_spec := hxMin_eq ▸ Nat.find_spec hex
    refine (Finset.inf'_le _ (Finset.mem_range.mpr (by omega : xMin < J + 1))).trans ?_
    have hih := ih (t + 1) s' (by omega); rw [hxMin_spec.2]; linarith

/-- When one-period stage plus dual cost is monotone in `x ≤ J`, `fireActionCostToGo` agrees
identically with `fireCostToGo`. -/
theorem fireActionCostToGo_eq_fireCostToGo {T J : ℕ} (spec : FireSpec T J) (ρ : ℕ → ℝ) (σ : ℝ)
    (hMono : ∀ t ∈ Finset.Icc 1 T, ∀ s : ℝ,
      MonotoneOn (fun x : ℕ ↦ spec.stageCost t s x + (x : ℝ) * ρ t) {x : ℕ | x ≤ J}) :
    ∀ (k : ℕ) (t : ℕ) (s : ℝ), 1 ≤ t → T + 1 - t = k →
      fireActionCostToGo spec ρ σ t s = fireCostToGo spec ρ σ t s := by
  classical
  intro k; induction k with
  | zero =>
    intro t s _ hk; have ht : ¬ t ≤ T := by omega
    rw [fireActionCostToGo, fireCostToGo]; simp only [ht, ↓reduceIte]
  | succ k ih =>
    intro t s ht1 hk; have ht : t ≤ T := by omega
    apply le_antisymm (fireActionCostToGo_le_fireCostToGo spec ρ σ (k + 1) t s hk)
    rw [fireActionCostToGo_step spec ρ σ ht, fireCostToGo_step spec ρ σ ht]
    refine Finset.le_inf' _ _ fun x hx ↦ ?_
    have hxJ : x ≤ J := by rw [Finset.mem_range] at hx; omega
    let s' := ceilState spec.states spec.states_nonempty (spec.transition t s x)
    have hs'_mem : s' ∈ (Finset.range (J + 1)).image
        (fun y ↦ ceilState spec.states spec.states_nonempty (spec.transition t s y)) :=
      Finset.mem_image.mpr ⟨x, hx, rfl⟩
    refine (Finset.inf'_le _ hs'_mem).trans ?_
    have hex : ∃ y : ℕ, y ≤ J ∧
        ceilState spec.states spec.states_nonempty (spec.transition t s y) = s' :=
      ⟨x, hxJ, rfl⟩
    set xMin := minReqCrews spec t s s'
    have hxMin_eq : xMin = Nat.find hex := by simp only [xMin, minReqCrews, hex, ↓reduceDIte]
    have hxMin_le : xMin ≤ x := hxMin_eq ▸ Nat.find_min' hex ⟨hxJ, rfl⟩
    have hcost_le := hMono t (Finset.mem_Icc.mpr ⟨ht1, ht⟩) s (hxMin_le.trans hxJ) hxJ hxMin_le
    have hih := ih (t + 1) s' (by omega) (by omega); linarith

end Papers.arxiv_2605_04510
