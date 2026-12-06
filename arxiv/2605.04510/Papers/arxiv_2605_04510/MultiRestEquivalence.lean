module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonard Boussioux, Alexandre Jacquillat,
   Ryne Reger, Jacob Wachspress, "Predictive and Prescriptive AI toward Optimizing Wildfire
   Suppression", arXiv:2605.04510 (v1), https://arxiv.org/abs/2605.04510v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2605_04510.SetPartition

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Multi-State Crew Time-Space-Rest Network Equivalence

This module formalizes the `(φ + 1)`-rest-state crew time-space-rest network and establishes its
exact trajectory, working-arc, travel-arc, assignment, and cost equivalence with the binary-rest
crew network of `Networks.lean` under the short-horizon assumption `T ≤ φ + γ` (and `T < φ + γ`),
together with a sharpness counterexample at `T = φ + γ + 1 = 3` (`φ = 1`, `γ = 1`).

## Main definitions

- `Papers.arxiv_2605_04510.MultiRestCrewNode`,
  `Papers.arxiv_2605_04510.MultiRestCrewArcAdj`,
  `Papers.arxiv_2605_04510.multiRestCrewDigraph`,
  `Papers.arxiv_2605_04510.MultiRestCrewRoute`
- `Papers.arxiv_2605_04510.multiRestCrewArcCost`,
  `Papers.arxiv_2605_04510.MultiRestIsCrewWorkingArc`,
  `Papers.arxiv_2605_04510.multiRestCrewAssign`
- `Papers.arxiv_2605_04510.crewWalkCost`,
  `Papers.arxiv_2605_04510.multiRestWalkCost`,
  `Papers.arxiv_2605_04510.multiRestCrewRouteCost`
- `Papers.arxiv_2605_04510.crewWalkTravelArcs`,
  `Papers.arxiv_2605_04510.multiRestWalkTravelArcs`

## Main results

- `Papers.arxiv_2605_04510.MultiRestCrewNode.card_eq`: exact node count
  `1 + |ℒ_j| * T * (φ + 1)` for the `(φ + 1)`-rest-state network.
- `Papers.arxiv_2605_04510.exists_multiRestWalk_of_crewWalk_of_le` and
  `Papers.arxiv_2605_04510.exists_multiRestWalk_of_crewWalk`: forward walk correspondence under
  `T ≤ φ + γ` and `T < φ + γ`, preserving `(loc, time)` trajectories,
  working arcs, travel-arc sequences, and walk costs (for rest-independent work and base costs).
- `Papers.arxiv_2605_04510.exists_multiRestRoute_of_crewRoute_of_le` and
  `Papers.arxiv_2605_04510.exists_multiRestRoute_of_crewRoute`: route-level forward
  correspondence preserving `multiRestCrewAssign`, travel arcs, and route costs.
- `Papers.arxiv_2605_04510.exists_crewWalk_of_multiRestWalk` and
  `Papers.arxiv_2605_04510.exists_crewRoute_of_multiRestRoute`: backward correspondence when
  `r_j^0 ≤ 0`, replacing repeated rests in the `(φ + 1)`-state network with short base-stay
  chains while preserving working arcs, crew assignments, travel arcs, and route costs (when work
  costs are rest-independent and base and rest costs vanish).
- `Papers.arxiv_2605_04510.exists_multiRestRoute_not_equiv_when_horizon_eq_add_one`: sharpness
  separation at `T = φ + γ + 1 = 3` (`φ = 1`, `γ = 1`).

## Source correspondence

Corresponds to Section 4.1 (`Assumption 1`, `Remark 1`) and Appendix A.2 of `main.tex`
(`arXiv:2605.04510v1`), proved under standard Lean axioms.

## Formalization notes

Both `crewDigraph` and `multiRestCrewDigraph` use uniform `1`-based timestamps on `{1, ..., T + 1}`,
initial elapsed time `min(φ, (-r_j^0)^+)` at `.start`, and resting arcs requiring `t' - t ≥ γ`
(harmonizing the mixed `0`-based/sign conventions in Section 4.1 and Appendix A.2). Cost-preserving
forward equivalence assumes rest-independent work and base costs; converse route equivalence
additionally assumes `r_j^0 ≤ 0` and vanishing base and rest costs (`baseCost = 0`, `restCost = 0`,
matching the paper's zero-crew-cost implementation). Under these conventions, the forward embedding
holds for `T ≤ φ + γ`, whereas the `T = φ + γ + 1 = 3` (`φ = 1`, `γ = 1`) witness separates the
two networks because resting at `t = 2` (`elapsed = 0`) followed by traveling to fire at `t = 3`
(`elapsed = 1 = φ`) blocks working at `t = 3 → 4` in `multiRestCrewDigraph` while `crewDigraph`
allows it via `rested = true`.
-/

public section

namespace Papers.arxiv_2605_04510

open Finset TauCeti

/-! ### 1. Multi-State Crew Network Nodes, Arcs, and Routes -/

/-- Nodes `𝒩_j = (ℒ_j × {2, ..., T + 1} × {0, ..., φ}) ∪ {(ℓ_j^1, 1, ν₀)}` of the
`(φ + 1)`-rest-state time-space-rest network, tracking exact elapsed time since last rest capped at
`φ`. -/
inductive MultiRestCrewNode {T : ℕ} {G : Type*} (spec : CrewSpec T G) : Type _
  | start : MultiRestCrewNode spec
  | later (loc : CrewLoc spec) (time : Fin T) (elapsed : Fin (spec.restFreq + 1)) :
      MultiRestCrewNode spec
  deriving DecidableEq

namespace MultiRestCrewNode

variable {T : ℕ} {G : Type*} {spec : CrewSpec T G}

/-- Location `λ(n)` in `MultiRestCrewNode spec`. -/
@[expose] def loc : MultiRestCrewNode spec → CrewLoc spec
  | start => spec.initLoc
  | later l _ _ => l

/-- Discrete timestamp `τ(n) ∈ {1, ..., T + 1}` in `MultiRestCrewNode spec`. -/
@[expose] def time : MultiRestCrewNode spec → ℕ
  | start => 1
  | later _ t _ => t.val + 2

/-- Elapsed periods since last rest (capped at `φ`), initialized at `min(φ, (-r_j^0)^+)`. -/
@[expose] def elapsed : MultiRestCrewNode spec → ℕ
  | start => min spec.restFreq (-spec.lastRest).toNat
  | later _ _ e => e.val

@[simp] theorem loc_start : (start : MultiRestCrewNode spec).loc = spec.initLoc := rfl
@[simp] theorem loc_later (l : CrewLoc spec) (t : Fin T) (e : Fin (spec.restFreq + 1)) :
    (later l t e).loc = l := rfl
@[simp] theorem time_start : (start : MultiRestCrewNode spec).time = 1 := rfl
@[simp] theorem time_later (l : CrewLoc spec) (t : Fin T) (e : Fin (spec.restFreq + 1)) :
    (later l t e).time = t.val + 2 := rfl
@[simp] theorem elapsed_start :
    (start : MultiRestCrewNode spec).elapsed = min spec.restFreq (-spec.lastRest).toNat := rfl
@[simp] theorem elapsed_later (l : CrewLoc spec) (t : Fin T) (e : Fin (spec.restFreq + 1)) :
    (later l t e).elapsed = e.val := rfl

/-- Equivalence between `MultiRestCrewNode spec` and
`Unit ⊕ (CrewLoc spec × Fin T × Fin (spec.restFreq + 1))`. -/
@[expose] def sumEquiv (spec : CrewSpec T G) :
    MultiRestCrewNode spec ≃ Unit ⊕ (CrewLoc spec × Fin T × Fin (spec.restFreq + 1)) where
  toFun | start => Sum.inl () | later l t e => Sum.inr (l, t, e)
  invFun | Sum.inl () => start | Sum.inr (l, t, e) => later l t e
  left_inv n := by cases n <;> rfl
  right_inv x := by rcases x with ⟨⟩ | ⟨l, t, e⟩ <;> rfl

end MultiRestCrewNode

/-- Finite-type instance on `MultiRestCrewNode spec` via `MultiRestCrewNode.sumEquiv`. -/
scoped instance MultiRestCrewNode.instFintype {T : ℕ} {G : Type*} (spec : CrewSpec T G) :
    Fintype (MultiRestCrewNode spec) :=
  Fintype.ofEquiv _ (MultiRestCrewNode.sumEquiv spec).symm

/-- Exact node count `1 + |ℒ_j| * T * (φ + 1)` for the `(φ + 1)`-rest-state network. -/
theorem MultiRestCrewNode.card_eq {T : ℕ} {G : Type*} (spec : CrewSpec T G) :
    Fintype.card (MultiRestCrewNode spec) =
      1 + Fintype.card (CrewLoc spec) * T * (spec.restFreq + 1) := by
  rw [Fintype.card_congr (MultiRestCrewNode.sumEquiv spec), Fintype.card_sum, Fintype.card_unit,
    Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_assoc]

/-- Directed arc relation in the `(φ + 1)`-rest-state network (Appendix A.2):
1. Traveling arcs between `ℓ₁ ≠ ℓ₂` when `n₁.elapsed < φ`, updating elapsed time to
   `min(φ, n₁.elapsed + (τ(n₂) - τ(n₁)))` with `⌈tt(ℓ₁, ℓ₂)⌉_T = τ(n₂) - τ(n₁)`.
2. Working arcs at fire `g ∈ 𝒢_j` when `n₁.elapsed < φ`, updating elapsed time to
   `min(φ, n₁.elapsed + 1)` and timestamp to `τ(n₁) + 1`.
3. Resting arcs at base `b_j` resetting `n₂.elapsed = 0` with `τ(n₂) - τ(n₁) ≥ γ`.
4. Short base-stay arcs at base `b_j` updating `n₂.elapsed = min(φ, n₁.elapsed + 1)` with
   `τ(n₂) = τ(n₁) + 1`. -/
@[expose] def MultiRestCrewArcAdj {T : ℕ} {G : Type*} (spec : CrewSpec T G)
    (n₁ n₂ : MultiRestCrewNode spec) : Prop :=
  (n₁.loc ≠ n₂.loc ∧ n₁.elapsed < spec.restFreq ∧
      n₂.elapsed = min spec.restFreq (n₁.elapsed + (n₂.time - n₁.time)) ∧
      ceilTime T (spec.travelTime n₁.loc n₂.loc) = some (n₂.time - n₁.time)) ∨
  (∃ g : {g : G // g ∈ spec.fires}, n₁.loc = some g ∧ n₂.loc = some g ∧
      n₁.elapsed < spec.restFreq ∧ n₂.elapsed = min spec.restFreq (n₁.elapsed + 1) ∧
      n₂.time = n₁.time + 1) ∨
  (n₁.loc = none ∧ n₂.loc = none ∧ n₂.elapsed = 0 ∧
      n₁.time + spec.restDur ≤ n₂.time) ∨
  (n₁.loc = none ∧ n₂.loc = none ∧
      n₂.elapsed = min spec.restFreq (n₁.elapsed + 1) ∧ n₂.time = n₁.time + 1)

/-- Multi-state time-space-rest digraph for crew `spec`. -/
@[expose] def multiRestCrewDigraph {T : ℕ} {G : Type*} (spec : CrewSpec T G) :
    Digraph (MultiRestCrewNode spec) where
  Adj := MultiRestCrewArcAdj spec

/-- Routes in the `(φ + 1)`-rest-state network from `start` to timestamp `T + 1`. -/
@[ext]
structure MultiRestCrewRoute {T : ℕ} {G : Type*} (spec : CrewSpec T G) where
  /-- Terminal sink node at timestamp `T + 1`. -/
  target : MultiRestCrewNode spec
  /-- Terminal timestamp equals `T + 1`. -/
  target_time : target.time = T + 1
  /-- Directed walk from `start` to `target`. -/
  walk : ArrowWalk (multiRestCrewDigraph spec).AdjHom .start target

/-- Every arc in `multiRestCrewDigraph spec` goes strictly forward in time: `τ(u) < τ(v)`. -/
theorem multiRest_time_lt {T : ℕ} {G : Type*} {spec : CrewSpec T G}
    {u v : MultiRestCrewNode spec} (h : (multiRestCrewDigraph spec).Adj u v) :
    u.time < v.time := by
  rcases h with ⟨-, -, -, hceil⟩ | ⟨_, -, -, -, -, ht⟩ | ⟨-, -, -, ht⟩ | ⟨-, -, -, ht⟩
  · have h1 := (ceilTime_mem_Icc hceil).1
    omega
  · omega
  · have := spec.restDur_pos
    omega
  · omega

/-- Every multi-state crew node timestamp is at least `1`. -/
theorem multiRest_one_le_time {T : ℕ} {G : Type*} {spec : CrewSpec T G}
    (n : MultiRestCrewNode spec) : 1 ≤ n.time := by
  cases n <;> simp

/-- Every multi-state crew node timestamp is at most `T + 1`. -/
theorem multiRest_time_le_succ {T : ℕ} {G : Type*} {spec : CrewSpec T G}
    (n : MultiRestCrewNode spec) : n.time ≤ T + 1 := by
  cases n with
  | start => simp
  | later _ t _ =>
    simp only [MultiRestCrewNode.time_later]
    omega

/-- Along any walk in `multiRestCrewDigraph spec`, start timestamp is at most target timestamp. -/
theorem multiRestWalk_time_le {T : ℕ} {G : Type*} {spec : CrewSpec T G}
    {n₁ n₂ : MultiRestCrewNode spec}
    (q : ArrowWalk (multiRestCrewDigraph spec).AdjHom n₁ n₂) :
    n₁.time ≤ n₂.time := by
  induction q with
  | nil => exact le_rfl
  | @cons _ _ q e ih => exact ih.trans (multiRest_time_lt e.down).le

/-! ### 2. Canonical Arc Costs, Working Arcs, Assignments, Walk Costs, and Travel Arcs -/

/-- Cost of an arc `(n₁, n₂)` in `multiRestCrewDigraph spec`. Resting arcs always set
`n₂.elapsed = 0`, whereas short base-stay arcs set `n₂.elapsed = min φ (n₁.elapsed + 1) ≥ 1`
(since `0 < φ`), cleanly distinguishing the two types of base arcs. -/
noncomputable def multiRestCrewArcCost {T : ℕ} {G : Type*} (spec : CrewSpec T G)
    {n₁ n₂ : MultiRestCrewNode spec} (_h : (multiRestCrewDigraph spec).Adj n₁ n₂) : ℝ := by
  classical
  exact if n₁.loc ≠ n₂.loc then spec.travelCost n₁.loc n₂.loc
  else match n₁.loc with
  | some g => spec.workCost g n₁.time false
  | none =>
      if n₂.elapsed = 0 then spec.restCost n₁.time n₂.time
      else spec.baseCost n₁.time false

/-- Evaluation of `multiRestCrewArcCost` on a traveling arc (`n₁.loc ≠ n₂.loc`). -/
theorem multiRestCrewArcCost_of_loc_ne {T : ℕ} {G : Type*} (spec : CrewSpec T G)
    {n₁ n₂ : MultiRestCrewNode spec} (h : (multiRestCrewDigraph spec).Adj n₁ n₂)
    (hne : n₁.loc ≠ n₂.loc) :
    multiRestCrewArcCost spec h = spec.travelCost n₁.loc n₂.loc :=
  show multiRestCrewArcCost spec h = _ from by
    classical rw [multiRestCrewArcCost]; split_ifs; rfl

/-- Evaluation of `multiRestCrewArcCost` on a working arc (`n₁.loc = n₂.loc = some g`). -/
theorem multiRestCrewArcCost_of_loc_eq_some {T : ℕ} {G : Type*} (spec : CrewSpec T G)
    {n₁ n₂ : MultiRestCrewNode spec} (h : (multiRestCrewDigraph spec).Adj n₁ n₂)
    (heq : n₁.loc = n₂.loc) {g : {g : G // g ∈ spec.fires}} (hg : n₁.loc = some g) :
    multiRestCrewArcCost spec h = spec.workCost g n₁.time false :=
  show multiRestCrewArcCost spec h = _ from by
    classical rw [multiRestCrewArcCost, ite_eq_right_iff.mpr (fun hne ↦ absurd heq hne), hg]

/-- Evaluation of `multiRestCrewArcCost` on a base arc (`n₁.loc = none`, `n₂.loc = none`). -/
theorem multiRestCrewArcCost_of_loc_eq_none {T : ℕ} {G : Type*} (spec : CrewSpec T G)
    {n₁ n₂ : MultiRestCrewNode spec} (h : (multiRestCrewDigraph spec).Adj n₁ n₂)
    (h₁ : n₁.loc = none) (h₂ : n₂.loc = none) :
    multiRestCrewArcCost spec h =
      if n₂.elapsed = 0 then spec.restCost n₁.time n₂.time else spec.baseCost n₁.time false :=
  show multiRestCrewArcCost spec h = _ from by
    classical
    rw [multiRestCrewArcCost, ite_eq_right_iff.mpr (fun hne ↦ absurd (h₁.trans h₂.symm) hne), h₁]

/-- Predicate selecting arcs in `multiRestCrewDigraph spec` working on fire `g : G` at time
`t : ℕ`. -/
@[expose] def MultiRestIsCrewWorkingArc {T : ℕ} {G : Type*} (spec : CrewSpec T G)
    (n₁ n₂ : MultiRestCrewNode spec) (g : G) (t : ℕ) : Prop :=
  (multiRestCrewDigraph spec).Adj n₁ n₂ ∧
    (∃ hg : g ∈ spec.fires, n₁.loc = some ⟨g, hg⟩ ∧ n₂.loc = some ⟨g, hg⟩) ∧
    n₁.time = t

/-- Definitional characterization of `MultiRestIsCrewWorkingArc`. -/
theorem multiRestIsCrewWorkingArc_iff {T : ℕ} {G : Type*} {spec : CrewSpec T G}
    {n₁ n₂ : MultiRestCrewNode spec} {g : G} {t : ℕ} :
    MultiRestIsCrewWorkingArc spec n₁ n₂ g t ↔
      (multiRestCrewDigraph spec).Adj n₁ n₂ ∧
        (∃ hg : g ∈ spec.fires, n₁.loc = some ⟨g, hg⟩ ∧ n₂.loc = some ⟨g, hg⟩) ∧
        n₁.time = t := by
  exact Iff.rfl

/-- Binary crew assignment indicator for a route `q` in the `(φ + 1)`-rest-state network. -/
noncomputable def multiRestCrewAssign {T : ℕ} {G : Type*} {spec : CrewSpec T G}
    (q : MultiRestCrewRoute spec) (g : G) (t : ℕ) : ℕ :=
  @ite ℕ (∃ a ∈ q.walk.arrows, MultiRestIsCrewWorkingArc spec a.1 a.2.1 g t)
    (Classical.propDecidable _) 1 0

/-- Definitional formula for `multiRestCrewAssign`. -/
theorem multiRestCrewAssign_def {T : ℕ} {G : Type*} {spec : CrewSpec T G}
    (q : MultiRestCrewRoute spec) (g : G) (t : ℕ) :
    multiRestCrewAssign q g t =
      @ite ℕ (∃ a ∈ q.walk.arrows, MultiRestIsCrewWorkingArc spec a.1 a.2.1 g t)
        (Classical.propDecidable _) 1 0 := by rfl

/-- Characterization of `multiRestCrewAssign q g t = 1`. -/
@[grind =]
theorem multiRestCrewAssign_eq_one_iff {T : ℕ} {G : Type*} {spec : CrewSpec T G}
    {q : MultiRestCrewRoute spec} {g : G} {t : ℕ} :
    multiRestCrewAssign q g t = 1 ↔
      ∃ a ∈ q.walk.arrows, MultiRestIsCrewWorkingArc spec a.1 a.2.1 g t := by
  classical rw [multiRestCrewAssign_def]; split_ifs with h <;> simp [h]

/-- Characterization of `multiRestCrewAssign q g t = 0`. -/
@[grind =]
theorem multiRestCrewAssign_eq_zero_iff {T : ℕ} {G : Type*} {spec : CrewSpec T G}
    {q : MultiRestCrewRoute spec} {g : G} {t : ℕ} :
    multiRestCrewAssign q g t = 0 ↔
      ¬∃ a ∈ q.walk.arrows, MultiRestIsCrewWorkingArc spec a.1 a.2.1 g t := by
  classical rw [multiRestCrewAssign_def]; split_ifs with h <;> simp [h]

/-- Binary indicator bound: `multiRestCrewAssign q g t ∈ {0, 1}`. -/
theorem multiRestCrewAssign_mem_zero_one {T : ℕ} {G : Type*} {spec : CrewSpec T G}
    (q : MultiRestCrewRoute spec) (g : G) (t : ℕ) :
    multiRestCrewAssign q g t = 0 ∨ multiRestCrewAssign q g t = 1 := by
  classical rw [multiRestCrewAssign_def q g t]; split_ifs <;> simp

/-- Total cost of a directed walk in the binary-rest crew digraph `crewDigraph spec`. -/
noncomputable def crewWalkCost {T : ℕ} {G : Type*} {spec : CrewSpec T G}
    {n₁ n₂ : CrewNode spec} (p : ArrowWalk (crewDigraph spec).AdjHom n₁ n₂) : ℝ :=
  (p.arrows.map (fun a ↦ crewArcCost spec a.2.2.down)).sum

/-- Definitional formula for `crewWalkCost`. -/
theorem crewWalkCost_def {T : ℕ} {G : Type*} {spec : CrewSpec T G}
    {n₁ n₂ : CrewNode spec} (p : ArrowWalk (crewDigraph spec).AdjHom n₁ n₂) :
    crewWalkCost p = (p.arrows.map (fun a ↦ crewArcCost spec a.2.2.down)).sum := by rfl

/-- The cost of an empty crew walk is `0`. -/
@[simp]
theorem crewWalkCost_nil {T : ℕ} {G : Type*} {spec : CrewSpec T G} (n : CrewNode spec) :
    crewWalkCost (ArrowWalk.nil n : ArrowWalk (crewDigraph spec).AdjHom n n) = 0 := by
  simp only [crewWalkCost, ArrowWalk.arrows_nil, List.map_nil, List.sum_nil]

/-- Appending an arc to a crew walk adds the arc cost. -/
@[simp]
theorem crewWalkCost_cons {T : ℕ} {G : Type*} {spec : CrewSpec T G}
    {n₁ n₂ n₃ : CrewNode spec} (p : ArrowWalk (crewDigraph spec).AdjHom n₁ n₂)
    (e : (crewDigraph spec).AdjHom n₂ n₃) :
    crewWalkCost (p.cons e) = crewWalkCost p + crewArcCost spec e.down := by
  rw [crewWalkCost, crewWalkCost, ArrowWalk.arrows_cons, List.map_append, List.map_singleton,
    List.sum_append, List.sum_cons, List.sum_nil, add_zero]

/-- Concatenating two crew walks adds their costs. -/
@[simp]
theorem crewWalkCost_comp {T : ℕ} {G : Type*} {spec : CrewSpec T G}
    {n₁ n₂ n₃ : CrewNode spec} (p : ArrowWalk (crewDigraph spec).AdjHom n₁ n₂)
    (p' : ArrowWalk (crewDigraph spec).AdjHom n₂ n₃) :
    crewWalkCost (p.comp p') = crewWalkCost p + crewWalkCost p' := by
  simp only [crewWalkCost, ArrowWalk.arrows_comp, List.map_append, List.sum_append]

/-- `crewRouteCost p` equals `crewWalkCost p.walk`. -/
theorem crewRouteCost_eq_crewWalkCost {T : ℕ} {G : Type*} {spec : CrewSpec T G}
    (p : CrewRoute spec) :
    crewRouteCost p = crewWalkCost p.walk := by
  rw [crewRouteCost_def p, crewWalkCost]

/-- Total cost of a directed walk in the multi-state crew digraph `multiRestCrewDigraph spec`. -/
noncomputable def multiRestWalkCost {T : ℕ} {G : Type*} {spec : CrewSpec T G}
    {n₁ n₂ : MultiRestCrewNode spec}
    (q : ArrowWalk (multiRestCrewDigraph spec).AdjHom n₁ n₂) : ℝ :=
  (q.arrows.map (fun a ↦ multiRestCrewArcCost spec a.2.2.down)).sum

/-- Definitional formula for `multiRestWalkCost`. -/
theorem multiRestWalkCost_def {T : ℕ} {G : Type*} {spec : CrewSpec T G}
    {n₁ n₂ : MultiRestCrewNode spec}
    (q : ArrowWalk (multiRestCrewDigraph spec).AdjHom n₁ n₂) :
    multiRestWalkCost q =
      (q.arrows.map (fun a ↦ multiRestCrewArcCost spec a.2.2.down)).sum := by rfl

/-- The cost of an empty multi-state crew walk is `0`. -/
@[simp]
theorem multiRestWalkCost_nil {T : ℕ} {G : Type*} {spec : CrewSpec T G}
    (n : MultiRestCrewNode spec) :
    multiRestWalkCost
      (ArrowWalk.nil n : ArrowWalk (multiRestCrewDigraph spec).AdjHom n n) = 0 := by
  simp only [multiRestWalkCost, ArrowWalk.arrows_nil, List.map_nil, List.sum_nil]

/-- Appending an arc to a multi-state crew walk adds the arc cost. -/
@[simp]
theorem multiRestWalkCost_cons {T : ℕ} {G : Type*} {spec : CrewSpec T G}
    {n₁ n₂ n₃ : MultiRestCrewNode spec}
    (q : ArrowWalk (multiRestCrewDigraph spec).AdjHom n₁ n₂)
    (e : (multiRestCrewDigraph spec).AdjHom n₂ n₃) :
    multiRestWalkCost (q.cons e) =
      multiRestWalkCost q + multiRestCrewArcCost spec e.down := by
  rw [multiRestWalkCost, multiRestWalkCost, ArrowWalk.arrows_cons, List.map_append,
    List.map_singleton, List.sum_append, List.sum_cons, List.sum_nil, add_zero]

/-- Concatenating two multi-state crew walks adds their costs. -/
@[simp]
theorem multiRestWalkCost_comp {T : ℕ} {G : Type*} {spec : CrewSpec T G}
    {n₁ n₂ n₃ : MultiRestCrewNode spec}
    (q : ArrowWalk (multiRestCrewDigraph spec).AdjHom n₁ n₂)
    (q' : ArrowWalk (multiRestCrewDigraph spec).AdjHom n₂ n₃) :
    multiRestWalkCost (q.comp q') = multiRestWalkCost q + multiRestWalkCost q' := by
  simp only [multiRestWalkCost, ArrowWalk.arrows_comp, List.map_append, List.sum_append]

/-- Total cost of a route in the `(φ + 1)`-rest-state network. -/
noncomputable def multiRestCrewRouteCost {T : ℕ} {G : Type*} {spec : CrewSpec T G}
    (q : MultiRestCrewRoute spec) : ℝ :=
  multiRestWalkCost q.walk

/-- Definitional formula for `multiRestCrewRouteCost`. -/
theorem multiRestCrewRouteCost_def {T : ℕ} {G : Type*} {spec : CrewSpec T G}
    (q : MultiRestCrewRoute spec) :
    multiRestCrewRouteCost q = multiRestWalkCost q.walk := by rfl

/-- Ordered sequence `(loc₁, loc₂, t₁, t₂)` of traveling arcs traversed by a walk in
`crewDigraph spec`. -/
noncomputable def crewWalkTravelArcs {T : ℕ} {G : Type*} {spec : CrewSpec T G}
    {n₁ n₂ : CrewNode spec} (p : ArrowWalk (crewDigraph spec).AdjHom n₁ n₂) :
    List (CrewLoc spec × CrewLoc spec × ℕ × ℕ) := by
  classical
  exact p.arrows.filterMap fun a ↦
    if a.1.loc ≠ a.2.1.loc then some (a.1.loc, a.2.1.loc, a.1.time, a.2.1.time) else none

/-- An empty crew walk has no traveling arcs. -/
@[simp]
theorem crewWalkTravelArcs_nil {T : ℕ} {G : Type*} {spec : CrewSpec T G} (n : CrewNode spec) :
    crewWalkTravelArcs (ArrowWalk.nil n : ArrowWalk (crewDigraph spec).AdjHom n n) = [] := by
  simp only [crewWalkTravelArcs, ArrowWalk.arrows_nil, List.filterMap_nil]

/-- Appending a traveling arc to a crew walk appends `(loc₁, loc₂, t₁, t₂)`. -/
theorem crewWalkTravelArcs_cons_of_ne {T : ℕ} {G : Type*} {spec : CrewSpec T G}
    {n₁ n₂ n₃ : CrewNode spec} (p : ArrowWalk (crewDigraph spec).AdjHom n₁ n₂)
    (e : (crewDigraph spec).AdjHom n₂ n₃) (hne : n₂.loc ≠ n₃.loc) :
    crewWalkTravelArcs (p.cons e) =
      crewWalkTravelArcs p ++ [(n₂.loc, n₃.loc, n₂.time, n₃.time)] := by
  classical
  rw [crewWalkTravelArcs, crewWalkTravelArcs, ArrowWalk.arrows_cons, List.filterMap_append,
    List.filterMap_cons]
  simp [hne]

/-- Appending a non-traveling arc to a crew walk leaves its travel-arc sequence unchanged. -/
theorem crewWalkTravelArcs_cons_of_eq {T : ℕ} {G : Type*} {spec : CrewSpec T G}
    {n₁ n₂ n₃ : CrewNode spec} (p : ArrowWalk (crewDigraph spec).AdjHom n₁ n₂)
    (e : (crewDigraph spec).AdjHom n₂ n₃) (heq : n₂.loc = n₃.loc) :
    crewWalkTravelArcs (p.cons e) = crewWalkTravelArcs p := by
  classical
  rw [crewWalkTravelArcs, crewWalkTravelArcs, ArrowWalk.arrows_cons, List.filterMap_append,
    List.filterMap_cons]
  simp [heq]

/-- General `cons` characterization for `crewWalkTravelArcs`. -/
theorem crewWalkTravelArcs_cons {T : ℕ} {G : Type*} {spec : CrewSpec T G}
    {n₁ n₂ n₃ : CrewNode spec} (p : ArrowWalk (crewDigraph spec).AdjHom n₁ n₂)
    (e : (crewDigraph spec).AdjHom n₂ n₃) :
    crewWalkTravelArcs (p.cons e) =
      crewWalkTravelArcs p ++
        @ite (List (CrewLoc spec × CrewLoc spec × ℕ × ℕ)) (n₂.loc ≠ n₃.loc)
          (Classical.propDecidable _) [(n₂.loc, n₃.loc, n₂.time, n₃.time)] [] := by
  by_cases h : n₂.loc ≠ n₃.loc
  · rw [crewWalkTravelArcs_cons_of_ne p e h]; simp [h]
  · rw [crewWalkTravelArcs_cons_of_eq p e (Classical.byContradiction fun hne ↦ h hne)]
    simp [h]

/-- Concatenating two crew walks appends their travel-arc sequences. -/
@[simp]
theorem crewWalkTravelArcs_comp {T : ℕ} {G : Type*} {spec : CrewSpec T G}
    {n₁ n₂ n₃ : CrewNode spec} (p : ArrowWalk (crewDigraph spec).AdjHom n₁ n₂)
    (p' : ArrowWalk (crewDigraph spec).AdjHom n₂ n₃) :
    crewWalkTravelArcs (p.comp p') = crewWalkTravelArcs p ++ crewWalkTravelArcs p' := by
  simp only [crewWalkTravelArcs, ArrowWalk.arrows_comp, List.filterMap_append]

/-- Ordered sequence `(loc₁, loc₂, t₁, t₂)` of traveling arcs traversed by a walk in
`multiRestCrewDigraph spec`. -/
noncomputable def multiRestWalkTravelArcs {T : ℕ} {G : Type*} {spec : CrewSpec T G}
    {n₁ n₂ : MultiRestCrewNode spec}
    (q : ArrowWalk (multiRestCrewDigraph spec).AdjHom n₁ n₂) :
    List (CrewLoc spec × CrewLoc spec × ℕ × ℕ) := by
  classical
  exact q.arrows.filterMap fun a ↦
    if a.1.loc ≠ a.2.1.loc then some (a.1.loc, a.2.1.loc, a.1.time, a.2.1.time) else none

/-- An empty multi-state crew walk has no traveling arcs. -/
@[simp]
theorem multiRestWalkTravelArcs_nil {T : ℕ} {G : Type*} {spec : CrewSpec T G}
    (n : MultiRestCrewNode spec) :
    multiRestWalkTravelArcs
      (ArrowWalk.nil n : ArrowWalk (multiRestCrewDigraph spec).AdjHom n n) = [] := by
  simp only [multiRestWalkTravelArcs, ArrowWalk.arrows_nil, List.filterMap_nil]

/-- Appending a traveling arc to a multi-state crew walk appends `(loc₁, loc₂, t₁, t₂)`. -/
theorem multiRestWalkTravelArcs_cons_of_ne {T : ℕ} {G : Type*} {spec : CrewSpec T G}
    {n₁ n₂ n₃ : MultiRestCrewNode spec}
    (q : ArrowWalk (multiRestCrewDigraph spec).AdjHom n₁ n₂)
    (e : (multiRestCrewDigraph spec).AdjHom n₂ n₃) (hne : n₂.loc ≠ n₃.loc) :
    multiRestWalkTravelArcs (q.cons e) =
      multiRestWalkTravelArcs q ++ [(n₂.loc, n₃.loc, n₂.time, n₃.time)] := by
  classical
  rw [multiRestWalkTravelArcs, multiRestWalkTravelArcs, ArrowWalk.arrows_cons,
    List.filterMap_append, List.filterMap_cons]
  simp [hne]

/-- Appending a non-traveling arc to a multi-state crew walk leaves its travel-arc sequence
unchanged. -/
theorem multiRestWalkTravelArcs_cons_of_eq {T : ℕ} {G : Type*} {spec : CrewSpec T G}
    {n₁ n₂ n₃ : MultiRestCrewNode spec}
    (q : ArrowWalk (multiRestCrewDigraph spec).AdjHom n₁ n₂)
    (e : (multiRestCrewDigraph spec).AdjHom n₂ n₃) (heq : n₂.loc = n₃.loc) :
    multiRestWalkTravelArcs (q.cons e) = multiRestWalkTravelArcs q := by
  classical
  rw [multiRestWalkTravelArcs, multiRestWalkTravelArcs, ArrowWalk.arrows_cons,
    List.filterMap_append, List.filterMap_cons]
  simp [heq]

/-- General `cons` characterization for `multiRestWalkTravelArcs`. -/
theorem multiRestWalkTravelArcs_cons {T : ℕ} {G : Type*} {spec : CrewSpec T G}
    {n₁ n₂ n₃ : MultiRestCrewNode spec}
    (q : ArrowWalk (multiRestCrewDigraph spec).AdjHom n₁ n₂)
    (e : (multiRestCrewDigraph spec).AdjHom n₂ n₃) :
    multiRestWalkTravelArcs (q.cons e) =
      multiRestWalkTravelArcs q ++
        @ite (List (CrewLoc spec × CrewLoc spec × ℕ × ℕ)) (n₂.loc ≠ n₃.loc)
          (Classical.propDecidable _) [(n₂.loc, n₃.loc, n₂.time, n₃.time)] [] := by
  by_cases h : n₂.loc ≠ n₃.loc
  · rw [multiRestWalkTravelArcs_cons_of_ne q e h]; simp [h]
  · rw [multiRestWalkTravelArcs_cons_of_eq q e (Classical.byContradiction fun hne ↦ h hne)]
    simp [h]

/-- Concatenating two multi-state crew walks appends their travel-arc sequences. -/
@[simp]
theorem multiRestWalkTravelArcs_comp {T : ℕ} {G : Type*} {spec : CrewSpec T G}
    {n₁ n₂ n₃ : MultiRestCrewNode spec}
    (q : ArrowWalk (multiRestCrewDigraph spec).AdjHom n₁ n₂)
    (q' : ArrowWalk (multiRestCrewDigraph spec).AdjHom n₂ n₃) :
    multiRestWalkTravelArcs (q.comp q') =
      multiRestWalkTravelArcs q ++ multiRestWalkTravelArcs q' := by
  simp only [multiRestWalkTravelArcs, ArrowWalk.arrows_comp, List.filterMap_append]

/-! ### 3. Forward and Backward Equivalence Theorems -/

private def multiRestMkNode {T : ℕ} {G : Type*} (spec : CrewSpec T G)
    (l : CrewLoc spec) (t : ℕ) (ht1 : 2 ≤ t) (ht2 : t ≤ T + 1)
    (e : Fin (spec.restFreq + 1)) : MultiRestCrewNode spec :=
  .later l ⟨t - 2, by omega⟩ e

@[simp]
private theorem multiRestMkNode_loc {T : ℕ} {G : Type*} (spec : CrewSpec T G)
    (l : CrewLoc spec) (t : ℕ) (ht1 : 2 ≤ t) (ht2 : t ≤ T + 1)
    (e : Fin (spec.restFreq + 1)) :
    (multiRestMkNode spec l t ht1 ht2 e).loc = l := rfl

@[simp]
private theorem multiRestMkNode_time {T : ℕ} {G : Type*} (spec : CrewSpec T G)
    (l : CrewLoc spec) (t : ℕ) (ht1 : 2 ≤ t) (ht2 : t ≤ T + 1)
    (e : Fin (spec.restFreq + 1)) :
    (multiRestMkNode spec l t ht1 ht2 e).time = t := by
  simp [multiRestMkNode]; omega

@[simp]
private theorem multiRestMkNode_elapsed {T : ℕ} {G : Type*} (spec : CrewSpec T G)
    (l : CrewLoc spec) (t : ℕ) (ht1 : 2 ≤ t) (ht2 : t ≤ T + 1)
    (e : Fin (spec.restFreq + 1)) :
    (multiRestMkNode spec l t ht1 ht2 e).elapsed = e.val := rfl

private theorem min_add_sub_eq (φ e y z r₀ : ℤ)
    (he : e = min φ (y - 1 - r₀)) (hyz : y ≤ z) :
    min φ (e + (z - y)) = min φ (z - 1 - r₀) := by
  rcases le_total φ (y - 1 - r₀) with h | h <;>
    rcases le_total φ (z - 1 - r₀) with h' | h'
  · rw [min_eq_left h] at he
    rw [min_eq_left h', min_eq_left (by omega)]
  · rw [min_eq_left h] at he; omega
  · rw [min_eq_right h] at he
    rw [min_eq_left h', min_eq_left (by omega)]
  · rw [min_eq_right h] at he
    rw [min_eq_right h', min_eq_right (by omega)]
    omega

private theorem min_add_one_eq (φ e y z r₀ : ℤ)
    (he : e = min φ (y - 1 - r₀)) (hz : z = y + 1) :
    min φ (e + 1) = min φ (z - 1 - r₀) := by
  have h1 : e + 1 = e + (z - y) := by omega
  rw [h1]
  exact min_add_sub_eq φ e y z r₀ he (by omega)

private theorem multiRest_elapsed_start {T : ℕ} {G : Type*} (spec : CrewSpec T G)
    (hInit : spec.lastRest ≤ 0) :
    ((MultiRestCrewNode.start : MultiRestCrewNode spec).elapsed : ℤ) =
      min (spec.restFreq : ℤ) ((1 : ℤ) - 1 - spec.lastRest) := by
  have hInitNat : ((-spec.lastRest).toNat : ℤ) = -spec.lastRest :=
    Int.toNat_of_nonneg (by omega)
  simp only [MultiRestCrewNode.elapsed_start]
  rcases le_total spec.restFreq (-spec.lastRest).toNat with h | h <;>
    rcases le_total (spec.restFreq : ℤ) ((1 : ℤ) - 1 - spec.lastRest) with h' | h'
  · rw [min_eq_left h, min_eq_left h']
  · omega
  · omega
  · rw [min_eq_right h, min_eq_right h']
    omega

/-- Short-horizon network equivalence: under `T ≤ φ + γ` and `r_j^0 ≤ 0`, every walk in the
binary-rest network from `start` maps to a walk in the `(φ + 1)`-rest-state network reaching the
same location and timestamp, preserving the full `(loc, time)` vertex sequence, working arcs,
travel-arc sequence, and walk cost (when work and base costs are rest-independent). -/
theorem exists_multiRestWalk_of_crewWalk_of_le {T : ℕ} {G : Type*} (spec : CrewSpec T G)
    (hAssump : T ≤ spec.restFreq + spec.restDur)
    (hInit : spec.lastRest ≤ 0)
    {n : CrewNode spec} (p : ArrowWalk (crewDigraph spec).AdjHom .start n) :
    ∃ (n' : MultiRestCrewNode spec)
      (q : ArrowWalk (multiRestCrewDigraph spec).AdjHom .start n'),
      n'.loc = n.loc ∧ n'.time = n.time ∧
      (n.rested = false →
        (n'.elapsed : ℤ) = min (spec.restFreq : ℤ) ((n.time : ℤ) - 1 - spec.lastRest)) ∧
      (n.rested = true →
        n'.elapsed + (spec.restDur + 1) ≤ n.time) ∧
      q.vertices.map (fun m ↦ (m.loc, m.time)) = p.vertices.map (fun m ↦ (m.loc, m.time)) ∧
      (∀ g t, (∃ a ∈ q.arrows, MultiRestIsCrewWorkingArc spec a.1 a.2.1 g t) ↔
        (∃ a ∈ p.arrows, IsCrewWorkingArc spec a.1 a.2.1 g t)) ∧
      multiRestWalkTravelArcs q = crewWalkTravelArcs p ∧
      ((∀ g t r, spec.workCost g t r = spec.workCost g t false) →
        (∀ t r, spec.baseCost t r = spec.baseCost t false) →
        multiRestWalkCost q = crewWalkCost p) := by
  induction p with
  | nil =>
    refine ⟨.start, .nil _, rfl, rfl, fun _ ↦ ?_, fun h ↦ by simp at h, ?_, ?_, ?_, ?_⟩
    · rw [CrewNode.time_start, Nat.cast_one]
      exact multiRest_elapsed_start spec hInit
    · rw [ArrowWalk.vertices_nil, ArrowWalk.vertices_nil, List.map_singleton, List.map_singleton]
      rfl
    · intro g t; simp [ArrowWalk.arrows_nil]
    · rw [multiRestWalkTravelArcs_nil, crewWalkTravelArcs_nil]
    · intro _ _; rw [multiRestWalkCost_nil, crewWalkCost_nil]
  | @cons y z p arc ih =>
    obtain ⟨y', qy, hyloc, hytime, hfalse, htrue, hverts, hwork, htrav, hcost⟩ := ih
    have hyz_lt : y.time < z.time := crewDigraph_time_lt arc.down
    have hy1 : 1 ≤ y.time := CrewNode.one_le_time y
    have hz_le : z.time ≤ T + 1 := CrewNode.time_le_succ z
    have hy_le_T : y.time ≤ T := by omega
    have h2z : 2 ≤ z.time := by omega
    have hlt_freq : y.CanDepart spec → y'.elapsed < spec.restFreq := by
      intro hcan
      cases hyr : y.rested
      · rcases hcan with hdl | htr
        · have hdl' : (y.time : ℤ) ≤ (spec.restFreq : ℤ) + spec.lastRest :=
            hdl.trans (min_le_left _ _)
          have hey := hfalse hyr
          rcases le_total (spec.restFreq : ℤ) ((y.time : ℤ) - 1 - spec.lastRest) with h | h
          · omega
          · rw [min_eq_right h] at hey; omega
        · rw [hyr] at htr; cases htr
      · have hty' := htrue hyr; omega
    have htrue_step : ∀ {step : ℕ}, y.rested = z.rested → step ≤ z.time - y.time →
        z.rested = true → min spec.restFreq (y'.elapsed + step) + (spec.restDur + 1) ≤ z.time := by
      intro step hr_eq hle hrz
      have hex_le := htrue (hr_eq.trans hrz)
      have hmin := min_le_right spec.restFreq (y'.elapsed + step); omega
    rcases arc.down with
        ⟨hlne, hr_eq, hcan, hceil⟩ |
        ⟨g₀, hyl, hzl, hr_eq, hcan, ht_eq⟩ |
        ⟨hyl, hzl, hyr, hzr, hdur⟩ |
        ⟨hyl, hzl, hr_eq, ht_eq⟩
    · -- Traveling arc
      have hyel := hlt_freq hcan
      let ez : Fin (spec.restFreq + 1) :=
        ⟨min spec.restFreq (y'.elapsed + (z.time - y.time)), Nat.lt_succ_of_le (min_le_left _ _)⟩
      let z' := multiRestMkNode spec z.loc z.time h2z hz_le ez
      let arc' : (multiRestCrewDigraph spec).AdjHom y' z' :=
        ⟨Or.inl ⟨by simpa [z', hyloc] using hlne, hyel, by simp [z', ez, hytime],
          by simpa [z', hyloc, hytime] using hceil⟩⟩
      have hl' : y'.loc ≠ z'.loc := by simpa [z', hyloc] using hlne
      refine ⟨z', qy.cons arc', rfl, by simp [z'], ?_,
        fun hrz ↦ htrue_step hr_eq le_rfl hrz, ?_, ?_, ?_, ?_⟩
      · intro hrz; have hey := hfalse (hr_eq.trans hrz)
        simp only [z', multiRestMkNode_elapsed, ez]; zify [hyz_lt.le]
        exact min_add_sub_eq spec.restFreq y'.elapsed y.time z.time spec.lastRest hey (by omega)
      · rw [ArrowWalk.vertices_cons, ArrowWalk.vertices_cons, List.concat_eq_append,
          List.concat_eq_append, List.map_append, List.map_append, hverts,
          List.map_singleton, List.map_singleton]
        simp [z']
      · intro g t
        rw [ArrowWalk.arrows_cons, ArrowWalk.arrows_cons]
        simp only [List.mem_append, List.mem_singleton]
        constructor
        · rintro ⟨a, ha | rfl, hwa⟩
          · obtain ⟨b, hb, hwb⟩ := (hwork g t).mp ⟨a, ha, hwa⟩
            exact ⟨b, Or.inl hb, hwb⟩
          · rcases hwa with ⟨_, ⟨_, h1, h2⟩, _⟩
            exact absurd (h1.trans h2.symm) hl'
        · rintro ⟨a, ha | rfl, hwa⟩
          · obtain ⟨b, hb, hwb⟩ := (hwork g t).mpr ⟨a, ha, hwa⟩
            exact ⟨b, Or.inl hb, hwb⟩
          · rcases hwa with ⟨_, ⟨_, h1, h2⟩, _⟩
            exact absurd (h1.trans h2.symm) hlne
      · rw [multiRestWalkTravelArcs_cons_of_ne qy arc' hl',
          crewWalkTravelArcs_cons_of_ne p arc hlne, htrav]
        simp [z', hyloc, hytime]
      · intro hw_indep hb_indep
        rw [multiRestWalkCost_cons, crewWalkCost_cons]
        have hstep : multiRestCrewArcCost spec arc'.down = crewArcCost spec arc.down := by
          rw [multiRestCrewArcCost_of_loc_ne spec arc'.down hl',
            crewArcCost_of_loc_ne spec arc.down hlne]
          simp [z', hyloc]
        linarith [hcost hw_indep hb_indep, hstep]
    · -- Working arc
      have hyel := hlt_freq hcan
      let ez : Fin (spec.restFreq + 1) :=
        ⟨min spec.restFreq (y'.elapsed + 1), Nat.lt_succ_of_le (min_le_left _ _)⟩
      let z' := multiRestMkNode spec z.loc z.time h2z hz_le ez
      let arc' : (multiRestCrewDigraph spec).AdjHom y' z' :=
        ⟨Or.inr (Or.inl ⟨g₀, hyloc.trans hyl, by simpa [z'] using hzl, hyel, by simp [z', ez],
          by simpa [z', hytime] using ht_eq⟩)⟩
      have hz'l : z'.loc = some g₀ := by simpa [z'] using hzl
      have hy'l : y'.loc = some g₀ := hyloc.trans hyl
      refine ⟨z', qy.cons arc', rfl, by simp [z'], ?_,
        fun hrz ↦ htrue_step hr_eq (by omega) hrz, ?_, ?_, ?_, ?_⟩
      · intro hrz; have hey := hfalse (hr_eq.trans hrz)
        simp only [z', multiRestMkNode_elapsed, ez]; zify
        exact min_add_one_eq spec.restFreq y'.elapsed y.time z.time spec.lastRest hey (by omega)
      · rw [ArrowWalk.vertices_cons, ArrowWalk.vertices_cons, List.concat_eq_append,
          List.concat_eq_append, List.map_append, List.map_append, hverts,
          List.map_singleton, List.map_singleton]
        simp [z']
      · intro g t
        rw [ArrowWalk.arrows_cons, ArrowWalk.arrows_cons]
        simp only [List.mem_append, List.mem_singleton]
        constructor
        · rintro ⟨a, ha | rfl, hwa⟩
          · obtain ⟨b, hb, hwb⟩ := (hwork g t).mp ⟨a, ha, hwa⟩
            exact ⟨b, Or.inl hb, hwb⟩
          · rcases hwa with ⟨_, ⟨hg, h1, _⟩, ht⟩
            have heq : some g₀ = some ⟨g, hg⟩ := hy'l.symm.trans h1
            exact ⟨⟨y, z, arc⟩, Or.inr rfl, arc.down,
              ⟨hg, hyl.trans heq, hzl.trans heq⟩, hytime.symm.trans ht⟩
        · rintro ⟨a, ha | rfl, hwa⟩
          · obtain ⟨b, hb, hwb⟩ := (hwork g t).mpr ⟨a, ha, hwa⟩
            exact ⟨b, Or.inl hb, hwb⟩
          · rcases hwa with ⟨_, ⟨hg, h1, _⟩, ht⟩
            have heq : some g₀ = some ⟨g, hg⟩ := hyl.symm.trans h1
            exact ⟨⟨y', z', arc'⟩, Or.inr rfl, arc'.down,
              ⟨hg, hy'l.trans heq, hz'l.trans heq⟩, hytime.trans ht⟩
      · rw [multiRestWalkTravelArcs_cons_of_eq qy arc' (hy'l.trans hz'l.symm),
          crewWalkTravelArcs_cons_of_eq p arc (hyl.trans hzl.symm), htrav]
      · intro hw_indep hb_indep
        rw [multiRestWalkCost_cons, crewWalkCost_cons, hcost hw_indep hb_indep,
          multiRestCrewArcCost_of_loc_eq_some spec arc'.down (hy'l.trans hz'l.symm) hy'l,
          crewArcCost_of_loc_eq_some spec arc.down (hyl.trans hzl.symm) hyl,
          hw_indep g₀ y.time y.rested, hytime]
    · -- Resting arc
      let ez : Fin (spec.restFreq + 1) := ⟨0, Nat.zero_lt_succ _⟩
      let z' := multiRestMkNode spec z.loc z.time h2z hz_le ez
      let arc' : (multiRestCrewDigraph spec).AdjHom y' z' :=
        ⟨Or.inr (Or.inr (Or.inl ⟨hyloc.trans hyl, by simpa [z'] using hzl, rfl,
          by simpa [z', hytime] using hdur⟩))⟩
      have hz'l : z'.loc = none := by simpa [z'] using hzl
      have hy'l : y'.loc = none := hyloc.trans hyl
      refine ⟨z', qy.cons arc', rfl, by simp [z'], fun h ↦ absurd (hzr.symm.trans h) (by decide),
        ?_, ?_, ?_, ?_, ?_⟩
      · intro _; simp only [z', multiRestMkNode_elapsed, ez]; omega
      · rw [ArrowWalk.vertices_cons, ArrowWalk.vertices_cons, List.concat_eq_append,
          List.concat_eq_append, List.map_append, List.map_append, hverts,
          List.map_singleton, List.map_singleton]
        simp [z']
      · intro g t
        rw [ArrowWalk.arrows_cons, ArrowWalk.arrows_cons]
        simp only [List.mem_append, List.mem_singleton]
        constructor
        · rintro ⟨a, ha | rfl, hwa⟩
          · obtain ⟨b, hb, hwb⟩ := (hwork g t).mp ⟨a, ha, hwa⟩
            exact ⟨b, Or.inl hb, hwb⟩
          · rcases hwa with ⟨_, ⟨_, h1, _⟩, _⟩
            rw [hy'l] at h1; cases h1
        · rintro ⟨a, ha | rfl, hwa⟩
          · obtain ⟨b, hb, hwb⟩ := (hwork g t).mpr ⟨a, ha, hwa⟩
            exact ⟨b, Or.inl hb, hwb⟩
          · rcases hwa with ⟨_, ⟨_, h1, _⟩, _⟩
            rw [hyl] at h1; cases h1
      · rw [multiRestWalkTravelArcs_cons_of_eq qy arc' (hy'l.trans hz'l.symm),
          crewWalkTravelArcs_cons_of_eq p arc (hyl.trans hzl.symm), htrav]
      · intro hw_indep hb_indep
        rw [multiRestWalkCost_cons, crewWalkCost_cons, hcost hw_indep hb_indep,
          multiRestCrewArcCost_of_loc_eq_none spec arc'.down hy'l hz'l,
          crewArcCost_of_loc_eq_none spec arc.down hyl hzl]
        have hze : z'.elapsed = 0 := by simp [z', ez]
        simp [hze, hyr, hzr, hytime, z']
    · -- Short base-stay arc
      let ez : Fin (spec.restFreq + 1) :=
        ⟨min spec.restFreq (y'.elapsed + 1), Nat.lt_succ_of_le (min_le_left _ _)⟩
      let z' := multiRestMkNode spec z.loc z.time h2z hz_le ez
      let arc' : (multiRestCrewDigraph spec).AdjHom y' z' :=
        ⟨Or.inr (Or.inr (Or.inr ⟨hyloc.trans hyl, by simpa [z'] using hzl, rfl,
          by simpa [z', hytime] using ht_eq⟩))⟩
      have hz'l : z'.loc = none := by simpa [z'] using hzl
      have hy'l : y'.loc = none := hyloc.trans hyl
      refine ⟨z', qy.cons arc', rfl, by simp [z'], ?_,
        fun hrz ↦ htrue_step hr_eq (by omega) hrz, ?_, ?_, ?_, ?_⟩
      · intro hrz; have hey := hfalse (hr_eq.trans hrz)
        simp only [z', multiRestMkNode_elapsed, ez]; zify
        exact min_add_one_eq spec.restFreq y'.elapsed y.time z.time spec.lastRest hey (by omega)
      · rw [ArrowWalk.vertices_cons, ArrowWalk.vertices_cons, List.concat_eq_append,
          List.concat_eq_append, List.map_append, List.map_append, hverts,
          List.map_singleton, List.map_singleton]
        simp [z']
      · intro g t
        rw [ArrowWalk.arrows_cons, ArrowWalk.arrows_cons]
        simp only [List.mem_append, List.mem_singleton]
        constructor
        · rintro ⟨a, ha | rfl, hwa⟩
          · obtain ⟨b, hb, hwb⟩ := (hwork g t).mp ⟨a, ha, hwa⟩
            exact ⟨b, Or.inl hb, hwb⟩
          · rcases hwa with ⟨_, ⟨_, h1, _⟩, _⟩
            rw [hy'l] at h1; cases h1
        · rintro ⟨a, ha | rfl, hwa⟩
          · obtain ⟨b, hb, hwb⟩ := (hwork g t).mpr ⟨a, ha, hwa⟩
            exact ⟨b, Or.inl hb, hwb⟩
          · rcases hwa with ⟨_, ⟨_, h1, _⟩, _⟩
            rw [hyl] at h1; cases h1
      · rw [multiRestWalkTravelArcs_cons_of_eq qy arc' (hy'l.trans hz'l.symm),
          crewWalkTravelArcs_cons_of_eq p arc (hyl.trans hzl.symm), htrav]
      · intro hw_indep hb_indep
        rw [multiRestWalkCost_cons, crewWalkCost_cons, hcost hw_indep hb_indep,
          multiRestCrewArcCost_of_loc_eq_none spec arc'.down hy'l hz'l,
          crewArcCost_of_loc_eq_none spec arc.down hyl hzl]
        have hne0 : z'.elapsed ≠ 0 := by
          have hlt : 0 < min spec.restFreq (y'.elapsed + 1) :=
            lt_min spec.restFreq_pos (Nat.succ_pos _)
          simpa [z', ez] using Nat.ne_of_gt hlt
        have hnot : ¬(y.rested = false ∧ z.rested = true) := by
          rintro ⟨h1, h2⟩; rw [h1, h2] at hr_eq; cases hr_eq
        rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hne0),
          ite_eq_right_iff.mpr (fun hc ↦ absurd hc hnot),
          hb_indep y.time y.rested, hytime]

/-- Specialization of `exists_multiRestWalk_of_crewWalk_of_le` under `T < φ + γ`. -/
theorem exists_multiRestWalk_of_crewWalk {T : ℕ} {G : Type*} (spec : CrewSpec T G)
    (hAssump : T < spec.restFreq + spec.restDur) (hInit : spec.lastRest ≤ 0)
    {n : CrewNode spec} (p : ArrowWalk (crewDigraph spec).AdjHom .start n) :
    ∃ (n' : MultiRestCrewNode spec)
      (q : ArrowWalk (multiRestCrewDigraph spec).AdjHom .start n'),
      n'.loc = n.loc ∧ n'.time = n.time ∧
      (n.rested = false →
        (n'.elapsed : ℤ) = min (spec.restFreq : ℤ) ((n.time : ℤ) - 1 - spec.lastRest)) ∧
      (n.rested = true →
        n'.elapsed + (spec.restDur + 1) ≤ n.time) ∧
      q.vertices.map (fun m ↦ (m.loc, m.time)) = p.vertices.map (fun m ↦ (m.loc, m.time)) ∧
      (∀ g t, (∃ a ∈ q.arrows, MultiRestIsCrewWorkingArc spec a.1 a.2.1 g t) ↔
        (∃ a ∈ p.arrows, IsCrewWorkingArc spec a.1 a.2.1 g t)) ∧
      multiRestWalkTravelArcs q = crewWalkTravelArcs p ∧
      ((∀ g t r, spec.workCost g t r = spec.workCost g t false) →
        (∀ t r, spec.baseCost t r = spec.baseCost t false) →
        multiRestWalkCost q = crewWalkCost p) :=
  exists_multiRestWalk_of_crewWalk_of_le spec hAssump.le hInit p

/-- Route-level forward equivalence under `T ≤ φ + γ` and `r_j^0 ≤ 0`: every `CrewRoute` lifts
to a `MultiRestCrewRoute` with the same terminal location, `(loc, time)` trajectory, crew
assignments, travel-arc sequence, and route cost (when work and base costs are
rest-independent). -/
theorem exists_multiRestRoute_of_crewRoute_of_le {T : ℕ} {G : Type*} (spec : CrewSpec T G)
    (hAssump : T ≤ spec.restFreq + spec.restDur) (hInit : spec.lastRest ≤ 0)
    (p : CrewRoute spec) :
    ∃ q : MultiRestCrewRoute spec,
      q.target.loc = p.target.loc ∧
      q.walk.vertices.map (fun m ↦ (m.loc, m.time)) =
        p.walk.vertices.map (fun m ↦ (m.loc, m.time)) ∧
      (∀ g t, multiRestCrewAssign q g t = crewAssign p g t) ∧
      multiRestWalkTravelArcs q.walk = crewWalkTravelArcs p.walk ∧
      ((∀ g t r, spec.workCost g t r = spec.workCost g t false) →
        (∀ t r, spec.baseCost t r = spec.baseCost t false) →
        multiRestCrewRouteCost q = crewRouteCost p) := by
  obtain ⟨n', qwalk, hloc, htime, -, -, hverts, hwork, htrav, hcost⟩ :=
    exists_multiRestWalk_of_crewWalk_of_le spec hAssump hInit p.walk
  let q : MultiRestCrewRoute spec := ⟨n', htime.trans p.target_time, qwalk⟩
  refine ⟨q, hloc, hverts, fun g t ↦ ?_, htrav, fun hw hb ↦ ?_⟩
  · rcases multiRestCrewAssign_mem_zero_one q g t with h0 | h1
    · rw [h0]
      symm
      rw [crewAssign_eq_zero_iff, ← hwork g t]
      exact multiRestCrewAssign_eq_zero_iff.mp h0
    · rw [h1]
      symm
      rw [crewAssign_eq_one_iff, ← hwork g t]
      exact multiRestCrewAssign_eq_one_iff.mp h1
  · rw [multiRestCrewRouteCost_def, crewRouteCost_eq_crewWalkCost]
    exact hcost hw hb

/-- Route-level forward equivalence under `T < φ + γ` and
`r_j^0 ≤ 0`. -/
theorem exists_multiRestRoute_of_crewRoute {T : ℕ} {G : Type*} (spec : CrewSpec T G)
    (hAssump : T < spec.restFreq + spec.restDur) (hInit : spec.lastRest ≤ 0)
    (p : CrewRoute spec) :
    ∃ q : MultiRestCrewRoute spec,
      q.target.loc = p.target.loc ∧
      q.walk.vertices.map (fun m ↦ (m.loc, m.time)) =
        p.walk.vertices.map (fun m ↦ (m.loc, m.time)) ∧
      (∀ g t, multiRestCrewAssign q g t = crewAssign p g t) ∧
      multiRestWalkTravelArcs q.walk = crewWalkTravelArcs p.walk ∧
      ((∀ g t r, spec.workCost g t r = spec.workCost g t false) →
        (∀ t r, spec.baseCost t r = spec.baseCost t false) →
        multiRestCrewRouteCost q = crewRouteCost p) :=
  exists_multiRestRoute_of_crewRoute_of_le spec hAssump.le hInit p

private def crewMkNode {T : ℕ} {G : Type*} (spec : CrewSpec T G)
    (l : CrewLoc spec) (t : ℕ) (ht1 : 2 ≤ t) (ht2 : t ≤ T + 1) (r : Bool) : CrewNode spec :=
  .later l ⟨t - 2, by omega⟩ r

@[simp]
private theorem crewMkNode_loc {T : ℕ} {G : Type*} (spec : CrewSpec T G)
    (l : CrewLoc spec) (t : ℕ) (ht1 : 2 ≤ t) (ht2 : t ≤ T + 1) (r : Bool) :
    (crewMkNode spec l t ht1 ht2 r).loc = l := rfl

@[simp]
private theorem crewMkNode_time {T : ℕ} {G : Type*} (spec : CrewSpec T G)
    (l : CrewLoc spec) (t : ℕ) (ht1 : 2 ≤ t) (ht2 : t ≤ T + 1) (r : Bool) :
    (crewMkNode spec l t ht1 ht2 r).time = t := by
  simp [crewMkNode]; omega

@[simp]
private theorem crewMkNode_rested {T : ℕ} {G : Type*} (spec : CrewSpec T G)
    (l : CrewLoc spec) (t : ℕ) (ht1 : 2 ≤ t) (ht2 : t ≤ T + 1) (r : Bool) :
    (crewMkNode spec l t ht1 ht2 r).rested = r := rfl

private def crewBaseStayChain {T : ℕ} {G : Type*} (spec : CrewSpec T G) :
    ∀ (k : ℕ) {t₀ : ℕ} (ht₀ : 2 ≤ t₀) (htk : t₀ + k ≤ T + 1) (r : Bool),
      ArrowWalk (crewDigraph spec).AdjHom
        (crewMkNode spec none t₀ ht₀ (by omega) r)
        (crewMkNode spec none (t₀ + k) (by omega) htk r)
  | 0, _, _, _, _ => .nil _
  | k + 1, t₀, ht₀, htk, r =>
    (crewBaseStayChain spec k ht₀ (by omega) r).cons
      ⟨Or.inr (Or.inr (Or.inr ⟨by simp, by simp, by simp, by simp [crewMkNode_time]; omega⟩))⟩

private theorem crewBaseStayChain_arrows {T : ℕ} {G : Type*} (spec : CrewSpec T G) :
    ∀ (k : ℕ) {t₀ : ℕ} (ht₀ : 2 ≤ t₀) (htk : t₀ + k ≤ T + 1) (r : Bool)
      {a : Σ u v, (crewDigraph spec).AdjHom u v},
      a ∈ (crewBaseStayChain spec k ht₀ htk r).arrows →
      a.1.loc = none ∧ a.2.1.loc = none ∧ a.1.rested = a.2.1.rested
  | 0, _, _, _, _, _, ha => by simp [crewBaseStayChain] at ha
  | k + 1, t₀, ht₀, htk, r, a, ha => by
    rw [crewBaseStayChain, ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton] at ha
    rcases ha with ha | rfl
    · exact crewBaseStayChain_arrows spec k ht₀ (by omega) r ha
    · exact ⟨by simp, by simp, by simp⟩

private theorem crewWalkTravelArcs_eq_nil_of_loc_none {T : ℕ} {G : Type*}
    {spec : CrewSpec T G} {u v : CrewNode spec}
    (w : ArrowWalk (crewDigraph spec).AdjHom u v)
    (hw : ∀ a ∈ w.arrows, a.1.loc = none ∧ a.2.1.loc = none) :
    crewWalkTravelArcs w = [] := by
  classical
  rw [crewWalkTravelArcs, List.filterMap_eq_nil_iff]
  intro a ha
  obtain ⟨h1, h2⟩ := hw a ha
  simp [h1, h2]

private theorem crewWalkCost_eq_zero_of_baseStay {T : ℕ} {G : Type*} {spec : CrewSpec T G}
    {u v : CrewNode spec} (w : ArrowWalk (crewDigraph spec).AdjHom u v)
    (hw : ∀ a ∈ w.arrows, a.1.loc = none ∧ a.2.1.loc = none ∧ a.1.rested = a.2.1.rested)
    (hb0 : ∀ t r, spec.baseCost t r = 0) :
    crewWalkCost w = 0 := by
  rw [crewWalkCost]
  apply List.sum_eq_zero
  intro x hx
  rw [List.mem_map] at hx
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨h1, h2, hreq⟩ := hw a ha
  rw [crewArcCost_of_loc_eq_none spec a.2.2.down h1 h2,
    ite_eq_right_iff.mpr (fun ⟨hr1, hr2⟩ ↦ by rw [hr1, hr2] at hreq; cases hreq)]
  exact hb0 a.1.time a.1.rested

private def crewWalkCastTarget {T : ℕ} {G : Type*} {spec : CrewSpec T G}
    {s t t' : CrewNode spec} (h : t = t')
    (p : ArrowWalk (crewDigraph spec).AdjHom s t) :
    ArrowWalk (crewDigraph spec).AdjHom s t' :=
  h ▸ p

private theorem crewWalkCastTarget_arrows {T : ℕ} {G : Type*} {spec : CrewSpec T G}
    {s t t' : CrewNode spec} (h : t = t')
    (p : ArrowWalk (crewDigraph spec).AdjHom s t) :
    (crewWalkCastTarget h p).arrows = p.arrows := by
  subst h; rfl

private theorem crewWalkCastTarget_travelArcs {T : ℕ} {G : Type*} {spec : CrewSpec T G}
    {s t t' : CrewNode spec} (h : t = t')
    (p : ArrowWalk (crewDigraph spec).AdjHom s t) :
    crewWalkTravelArcs (crewWalkCastTarget h p) = crewWalkTravelArcs p := by
  subst h; rfl

private theorem crewWalkCastTarget_cost {T : ℕ} {G : Type*} {spec : CrewSpec T G}
    {s t t' : CrewNode spec} (h : t = t')
    (p : ArrowWalk (crewDigraph spec).AdjHom s t) :
    crewWalkCost (crewWalkCastTarget h p) = crewWalkCost p := by
  subst h; rfl

/-- Converse short-horizon network equivalence: every walk in the `(φ + 1)`-rest-state network
from `start` (when `r_j^0 ≤ 0`) projects to a valid walk in the binary-rest network reaching the
same location and timestamp, preserving working arcs, travel-arc sequences, and walk costs (when
work costs are rest-independent and base and rest costs vanish). -/
theorem exists_crewWalk_of_multiRestWalk {T : ℕ} {G : Type*} (spec : CrewSpec T G)
    (hInit : spec.lastRest ≤ 0)
    {m : MultiRestCrewNode spec} (q : ArrowWalk (multiRestCrewDigraph spec).AdjHom .start m) :
    ∃ (n : CrewNode spec) (p : ArrowWalk (crewDigraph spec).AdjHom .start n),
      n.loc = m.loc ∧ n.time = m.time ∧
      (m = .start → n = .start) ∧
      (n.rested = false →
        (m.elapsed : ℤ) = min (spec.restFreq : ℤ) ((m.time : ℤ) - 1 - spec.lastRest)) ∧
      (∀ g t, (∃ a ∈ p.arrows, IsCrewWorkingArc spec a.1 a.2.1 g t) ↔
        (∃ a ∈ q.arrows, MultiRestIsCrewWorkingArc spec a.1 a.2.1 g t)) ∧
      crewWalkTravelArcs p = multiRestWalkTravelArcs q ∧
      ((∀ g t r, spec.workCost g t r = spec.workCost g t false) →
        (∀ t r, spec.baseCost t r = 0) →
        (∀ t₁ t₂, spec.restCost t₁ t₂ = 0) →
        crewWalkCost p = multiRestWalkCost q) := by
  induction q with
  | nil =>
    refine ⟨.start, .nil _, rfl, rfl, fun _ ↦ rfl, fun _ ↦ ?_, ?_, ?_, ?_⟩
    · rw [MultiRestCrewNode.time_start, Nat.cast_one]
      exact multiRest_elapsed_start spec hInit
    · intro g t; simp [ArrowWalk.arrows_nil]
    · rw [crewWalkTravelArcs_nil, multiRestWalkTravelArcs_nil]
    · intro _ _ _; rw [crewWalkCost_nil, multiRestWalkCost_nil]
  | @cons y z q arc ih =>
    obtain ⟨y', py, hyloc, hytime, hystart, hry, hwork, htrav, hcost⟩ := ih
    have hyz_lt : y.time < z.time := multiRest_time_lt arc.down
    have hy1 : 1 ≤ y.time := multiRest_one_le_time y
    have hz_le : z.time ≤ T + 1 := multiRest_time_le_succ z
    have hy_le_T : y.time ≤ T := by omega
    have h2z : 2 ≤ z.time := by omega
    have hz_ne_start : z = .start → False := fun h ↦ by rw [h] at h2z; simp at h2z
    have hcan_of_lt : y.elapsed < spec.restFreq → y'.CanDepart spec := by
      intro hyel
      cases hyr : y'.rested
      · left
        have hel := hry hyr
        rw [hytime, CrewSpec.restDeadline_def, le_min_iff]
        rcases le_total (spec.restFreq : ℤ) ((y.time : ℤ) - 1 - spec.lastRest) with h | h
        · rw [min_eq_left h] at hel
          omega
        · rw [min_eq_right h] at hel
          omega
      · right
        exact hyr
    have hfalse_step : z.elapsed = min spec.restFreq (y.elapsed + 1) →
        z.time = y.time + 1 → y'.rested = false →
        (z.elapsed : ℤ) = min (spec.restFreq : ℤ) ((z.time : ℤ) - 1 - spec.lastRest) := by
      intro hez ht hrf
      have hel := hry hrf
      rw [hez]
      zify
      exact min_add_one_eq spec.restFreq y.elapsed y.time z.time spec.lastRest hel (by omega)
    rcases arc.down with
        ⟨hlne, hyel, hez, hceil⟩ |
        ⟨g₀, hyl, hzl, hyel, hez, ht_eq⟩ |
        ⟨hyl, hzl, hez, hdur⟩ |
        ⟨hyl, hzl, hez, ht_eq⟩
    · -- Traveling arc
      have hcan := hcan_of_lt hyel
      let z' := crewMkNode spec z.loc z.time h2z hz_le y'.rested
      let arc' : (crewDigraph spec).AdjHom y' z' :=
        ⟨Or.inl ⟨by simpa [z', hyloc] using hlne, by simp [z'], hcan,
          by simpa [z', hyloc, hytime] using hceil⟩⟩
      have hl' : y'.loc ≠ z'.loc := by simpa [z', hyloc] using hlne
      refine ⟨z', py.cons arc', rfl, by simp [z'], fun h ↦ absurd h hz_ne_start, ?_,
        ?_, ?_, ?_⟩
      · intro hrf
        have hel := hry hrf
        rw [hez]
        zify [hyz_lt.le]
        exact min_add_sub_eq spec.restFreq y.elapsed y.time z.time spec.lastRest hel (by omega)
      · intro g t
        rw [ArrowWalk.arrows_cons, ArrowWalk.arrows_cons]
        simp only [List.mem_append, List.mem_singleton]
        constructor
        · rintro ⟨a, ha | rfl, hwa⟩
          · obtain ⟨b, hb, hwb⟩ := (hwork g t).mp ⟨a, ha, hwa⟩
            exact ⟨b, Or.inl hb, hwb⟩
          · rcases hwa with ⟨_, ⟨_, h1, h2⟩, _⟩
            exact absurd (h1.trans h2.symm) hl'
        · rintro ⟨a, ha | rfl, hwa⟩
          · obtain ⟨b, hb, hwb⟩ := (hwork g t).mpr ⟨a, ha, hwa⟩
            exact ⟨b, Or.inl hb, hwb⟩
          · rcases hwa with ⟨_, ⟨_, h1, h2⟩, _⟩
            exact absurd (h1.trans h2.symm) hlne
      · rw [crewWalkTravelArcs_cons_of_ne py arc' hl',
          multiRestWalkTravelArcs_cons_of_ne q arc hlne, htrav]
        simp [z', hyloc, hytime]
      · intro hw_indep hb0 hr0
        rw [crewWalkCost_cons, multiRestWalkCost_cons, hcost hw_indep hb0 hr0,
          crewArcCost_of_loc_ne spec arc'.down hl',
          multiRestCrewArcCost_of_loc_ne spec arc.down hlne]
        simp [z', hyloc]
    · -- Working arc
      have hcan := hcan_of_lt hyel
      let z' := crewMkNode spec z.loc z.time h2z hz_le y'.rested
      let arc' : (crewDigraph spec).AdjHom y' z' :=
        ⟨Or.inr (Or.inl ⟨g₀, hyloc.trans hyl, by simpa [z'] using hzl, by simp [z'], hcan,
          by simpa [z', hytime] using ht_eq⟩)⟩
      have hz'l : z'.loc = some g₀ := by simpa [z'] using hzl
      have hy'l : y'.loc = some g₀ := hyloc.trans hyl
      refine ⟨z', py.cons arc', rfl, by simp [z'], fun h ↦ absurd h hz_ne_start,
        hfalse_step hez ht_eq, ?_, ?_, ?_⟩
      · intro g t
        rw [ArrowWalk.arrows_cons, ArrowWalk.arrows_cons]
        simp only [List.mem_append, List.mem_singleton]
        constructor
        · rintro ⟨a, ha | rfl, hwa⟩
          · obtain ⟨b, hb, hwb⟩ := (hwork g t).mp ⟨a, ha, hwa⟩
            exact ⟨b, Or.inl hb, hwb⟩
          · rcases hwa with ⟨_, ⟨hg, h1, _⟩, ht⟩
            have heq : some g₀ = some ⟨g, hg⟩ := hy'l.symm.trans h1
            exact ⟨⟨y, z, arc⟩, Or.inr rfl, arc.down,
              ⟨hg, hyl.trans heq, hzl.trans heq⟩, hytime.symm.trans ht⟩
        · rintro ⟨a, ha | rfl, hwa⟩
          · obtain ⟨b, hb, hwb⟩ := (hwork g t).mpr ⟨a, ha, hwa⟩
            exact ⟨b, Or.inl hb, hwb⟩
          · rcases hwa with ⟨_, ⟨hg, h1, _⟩, ht⟩
            have heq : some g₀ = some ⟨g, hg⟩ := hyl.symm.trans h1
            exact ⟨⟨y', z', arc'⟩, Or.inr rfl, arc'.down,
              ⟨hg, hy'l.trans heq, hz'l.trans heq⟩, hytime.trans ht⟩
      · rw [crewWalkTravelArcs_cons_of_eq py arc' (hy'l.trans hz'l.symm),
          multiRestWalkTravelArcs_cons_of_eq q arc (hyl.trans hzl.symm), htrav]
      · intro hw_indep hb0 hr0
        rw [crewWalkCost_cons, multiRestWalkCost_cons, hcost hw_indep hb0 hr0,
          crewArcCost_of_loc_eq_some spec arc'.down (hy'l.trans hz'l.symm) hy'l,
          multiRestCrewArcCost_of_loc_eq_some spec arc.down (hyl.trans hzl.symm) hyl,
          hw_indep g₀ y'.time y'.rested, hytime]
    · -- Resting arc
      cases hyr : y'.rested
      · let z' := crewMkNode spec z.loc z.time h2z hz_le true
        let arc' : (crewDigraph spec).AdjHom y' z' :=
          ⟨Or.inr (Or.inr (Or.inl ⟨hyloc.trans hyl, by simpa [z'] using hzl, hyr, rfl,
            by simpa [z', hytime] using hdur⟩))⟩
        have hz'l : z'.loc = none := by simpa [z'] using hzl
        have hy'l : y'.loc = none := hyloc.trans hyl
        refine ⟨z', py.cons arc', rfl, by simp [z'], fun h ↦ absurd h hz_ne_start,
          fun h ↦ by simp [z'] at h, ?_, ?_, ?_⟩
        · intro g t
          rw [ArrowWalk.arrows_cons, ArrowWalk.arrows_cons]
          simp only [List.mem_append, List.mem_singleton]
          constructor
          · rintro ⟨a, ha | rfl, hwa⟩
            · obtain ⟨b, hb, hwb⟩ := (hwork g t).mp ⟨a, ha, hwa⟩
              exact ⟨b, Or.inl hb, hwb⟩
            · rcases hwa with ⟨_, ⟨_, h1, _⟩, _⟩
              rw [hy'l] at h1; cases h1
          · rintro ⟨a, ha | rfl, hwa⟩
            · obtain ⟨b, hb, hwb⟩ := (hwork g t).mpr ⟨a, ha, hwa⟩
              exact ⟨b, Or.inl hb, hwb⟩
            · rcases hwa with ⟨_, ⟨_, h1, _⟩, _⟩
              rw [hyl] at h1; cases h1
        · rw [crewWalkTravelArcs_cons_of_eq py arc' (hy'l.trans hz'l.symm),
            multiRestWalkTravelArcs_cons_of_eq q arc (hyl.trans hzl.symm), htrav]
        · intro hw_indep hb0 hr0
          rw [crewWalkCost_cons, multiRestWalkCost_cons, hcost hw_indep hb0 hr0,
            crewArcCost_of_loc_eq_none spec arc'.down hy'l hz'l,
            multiRestCrewArcCost_of_loc_eq_none spec arc.down hyl hzl]
          have hzt : z'.rested = true := by simp [z']
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hyr, hzt⟩ h),
            ite_eq_left_iff.mpr (fun h ↦ absurd hez h),
            hr0 y'.time z'.time, hr0 y.time z.time]
      · have h2y : 2 ≤ y.time := by
          cases y with
          | start => have := hystart rfl; subst this; simp at hyr
          | later _ ty _ => simp only [MultiRestCrewNode.time_later]; omega
        have hy_eq : y' = crewMkNode spec none y.time h2y (by omega) true := by
          have hyl' : y'.loc = none := hyloc.trans hyl
          cases y' with
          | start => cases hyr
          | later ly' ty' ry' =>
            have hly : ly' = none := hyl'
            have hry' : ry' = true := hyr
            simp only [CrewNode.time_later] at hytime
            subst hly hry'
            exact congrArg (fun t ↦ CrewNode.later none t true) (Fin.ext (by dsimp only; omega))
        let chain := crewBaseStayChain spec (z.time - y.time) h2y (by omega) true
        have hz_eq : crewMkNode spec none (y.time + (z.time - y.time)) (by omega) (by omega) true =
            crewMkNode spec z.loc z.time h2z hz_le true := by
          have hzl' : z.loc = none := hzl
          cases z with
          | start => simp at h2z
          | later lz tz ez =>
            have hlz : lz = none := hzl'
            simp only [MultiRestCrewNode.time_later] at hyz_lt
            subst hlz
            exact congrArg (fun t ↦ CrewNode.later none t true) (Fin.ext (by dsimp only; omega))
        let z' := crewMkNode spec z.loc z.time h2z hz_le true
        let pz := (crewWalkCastTarget hy_eq py).comp (crewWalkCastTarget hz_eq chain)
        refine ⟨z', pz, rfl, by simp [z'], fun h ↦ absurd h hz_ne_start,
          fun h ↦ by simp [z'] at h, ?_, ?_, ?_⟩
        · intro g t
          rw [ArrowWalk.arrows_comp, crewWalkCastTarget_arrows, crewWalkCastTarget_arrows,
            ArrowWalk.arrows_cons]
          simp only [List.mem_append, List.mem_singleton]
          constructor
          · rintro ⟨a, ha | ha, hwa⟩
            · obtain ⟨b, hb, hwb⟩ := (hwork g t).mp ⟨a, ha, hwa⟩
              exact ⟨b, Or.inl hb, hwb⟩
            · have hnone := (crewBaseStayChain_arrows spec _ h2y (by omega) true ha).1
              rcases hwa with ⟨_, ⟨_, h1, _⟩, _⟩
              rw [hnone] at h1; cases h1
          · rintro ⟨a, ha | rfl, hwa⟩
            · obtain ⟨b, hb, hwb⟩ := (hwork g t).mpr ⟨a, ha, hwa⟩
              exact ⟨b, Or.inl hb, hwb⟩
            · rcases hwa with ⟨_, ⟨_, h1, _⟩, _⟩
              rw [hyl] at h1; cases h1
        · rw [crewWalkTravelArcs_comp, crewWalkCastTarget_travelArcs,
            crewWalkCastTarget_travelArcs,
            crewWalkTravelArcs_eq_nil_of_loc_none chain
              (fun a ha ↦ ⟨(crewBaseStayChain_arrows spec _ h2y (by omega) true ha).1,
                (crewBaseStayChain_arrows spec _ h2y (by omega) true ha).2.1⟩),
            List.append_nil, multiRestWalkTravelArcs_cons_of_eq q arc (hyl.trans hzl.symm), htrav]
        · intro hw_indep hb0 hr0
          rw [crewWalkCost_comp, crewWalkCastTarget_cost, crewWalkCastTarget_cost,
            crewWalkCost_eq_zero_of_baseStay chain
              (fun a ha ↦ crewBaseStayChain_arrows spec _ h2y (by omega) true ha) hb0,
            add_zero, multiRestWalkCost_cons, hcost hw_indep hb0 hr0,
            multiRestCrewArcCost_of_loc_eq_none spec arc.down hyl hzl,
            ite_eq_left_iff.mpr (fun h ↦ absurd hez h), hr0 y.time z.time, add_zero]
    · -- Short base-stay arc
      let z' := crewMkNode spec z.loc z.time h2z hz_le y'.rested
      let arc' : (crewDigraph spec).AdjHom y' z' :=
        ⟨Or.inr (Or.inr (Or.inr ⟨hyloc.trans hyl, by simpa [z'] using hzl, by simp [z'],
          by simpa [z', hytime] using ht_eq⟩))⟩
      have hz'l : z'.loc = none := by simpa [z'] using hzl
      have hy'l : y'.loc = none := hyloc.trans hyl
      refine ⟨z', py.cons arc', rfl, by simp [z'], fun h ↦ absurd h hz_ne_start,
        hfalse_step hez ht_eq, ?_, ?_, ?_⟩
      · intro g t
        rw [ArrowWalk.arrows_cons, ArrowWalk.arrows_cons]
        simp only [List.mem_append, List.mem_singleton]
        constructor
        · rintro ⟨a, ha | rfl, hwa⟩
          · obtain ⟨b, hb, hwb⟩ := (hwork g t).mp ⟨a, ha, hwa⟩
            exact ⟨b, Or.inl hb, hwb⟩
          · rcases hwa with ⟨_, ⟨_, h1, _⟩, _⟩
            rw [hy'l] at h1; cases h1
        · rintro ⟨a, ha | rfl, hwa⟩
          · obtain ⟨b, hb, hwb⟩ := (hwork g t).mpr ⟨a, ha, hwa⟩
            exact ⟨b, Or.inl hb, hwb⟩
          · rcases hwa with ⟨_, ⟨_, h1, _⟩, _⟩
            rw [hyl] at h1; cases h1
      · rw [crewWalkTravelArcs_cons_of_eq py arc' (hy'l.trans hz'l.symm),
          multiRestWalkTravelArcs_cons_of_eq q arc (hyl.trans hzl.symm), htrav]
      · intro hw_indep hb0 hr0
        rw [crewWalkCost_cons, multiRestWalkCost_cons, hcost hw_indep hb0 hr0,
          crewArcCost_of_loc_eq_none spec arc'.down hy'l hz'l,
          multiRestCrewArcCost_of_loc_eq_none spec arc.down hyl hzl]
        have hnot : ¬(y'.rested = false ∧ z'.rested = true) := by
          have hzr' : z'.rested = y'.rested := by simp [z']
          rintro ⟨h1, h2⟩; rw [h1, h2] at hzr'; cases hzr'
        have hne0 : z.elapsed ≠ 0 := by
          have hlt : 0 < min spec.restFreq (y.elapsed + 1) :=
            lt_min spec.restFreq_pos (Nat.succ_pos _)
          simpa [hez] using Nat.ne_of_gt hlt
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hne0),
          hb0 y'.time y'.rested, hb0 y.time false]

/-- Route-level backward equivalence when `r_j^0 ≤ 0`: every `MultiRestCrewRoute` projects to
a `CrewRoute` with the same terminal location, crew assignments, travel-arc sequence, and route
cost (when work costs are rest-independent and base and rest costs vanish). -/
theorem exists_crewRoute_of_multiRestRoute {T : ℕ} {G : Type*} (spec : CrewSpec T G)
    (hInit : spec.lastRest ≤ 0) (q : MultiRestCrewRoute spec) :
    ∃ p : CrewRoute spec,
      p.target.loc = q.target.loc ∧
      (∀ g t, crewAssign p g t = multiRestCrewAssign q g t) ∧
      crewWalkTravelArcs p.walk = multiRestWalkTravelArcs q.walk ∧
      ((∀ g t r, spec.workCost g t r = spec.workCost g t false) →
        (∀ t r, spec.baseCost t r = 0) →
        (∀ t₁ t₂, spec.restCost t₁ t₂ = 0) →
        crewRouteCost p = multiRestCrewRouteCost q) := by
  obtain ⟨n, pwalk, hloc, htime, -, -, hwork, htrav, hcost⟩ :=
    exists_crewWalk_of_multiRestWalk spec hInit q.walk
  let p : CrewRoute spec := ⟨n, htime.trans q.target_time, pwalk⟩
  refine ⟨p, hloc, fun g t ↦ ?_, htrav, fun hw hb hr ↦ ?_⟩
  · rcases crewAssign_mem_zero_one p g t with h0 | h1
    · rw [h0]
      symm
      rw [multiRestCrewAssign_eq_zero_iff, ← hwork g t]
      exact crewAssign_eq_zero_iff.mp h0
    · rw [h1]
      symm
      rw [multiRestCrewAssign_eq_one_iff, ← hwork g t]
      exact crewAssign_eq_one_iff.mp h1
  · rw [crewRouteCost_eq_crewWalkCost, multiRestCrewRouteCost_def]
    exact hcost hw hb hr

/-! ### 4. Sharpness Counterexample at `T = φ + γ + 1` -/

private def sharpCrewSpec : CrewSpec 3 Unit where
  fires := {()}
  initLoc := none
  travelTime := fun _ _ ↦ 1
  travelCost := fun _ _ ↦ 0
  workCost := fun _ _ _ ↦ 0
  baseCost := fun _ _ ↦ 0
  restCost := fun _ _ ↦ 0
  lastRest := 0
  restFreq := 1
  restDur := 1
  restFreq_pos := Nat.one_pos
  restDur_pos := Nat.one_pos

private theorem sharpCrewSpec_no_base_fire_fire
    {u v w : MultiRestCrewNode sharpCrewSpec}
    (hu : u.loc = none)
    (hv : v.loc = some ⟨(), by simp [sharpCrewSpec]⟩)
    (hw : w.loc = some ⟨(), by simp [sharpCrewSpec]⟩)
    (huv : (multiRestCrewDigraph sharpCrewSpec).Adj u v)
    (hvw : (multiRestCrewDigraph sharpCrewSpec).Adj v w) : False := by
  have hvel : 1 ≤ v.elapsed := by
    rcases huv with ⟨-, -, hev, hceil⟩ | ⟨_, hlu, -⟩ | ⟨_, hlv, -⟩ | ⟨_, hlv, -⟩
    · have h1 := (ceilTime_mem_Icc hceil).1
      rcases le_total sharpCrewSpec.restFreq (u.elapsed + (v.time - u.time)) with h | h
      · rw [min_eq_left h] at hev
        exact hev.ge
      · rw [min_eq_right h] at hev
        exact hev ▸ Nat.le_add_left_of_le h1
    · rw [hu] at hlu; cases hlu
    · rw [hv] at hlv; cases hlv
    · rw [hv] at hlv; cases hlv
  rcases hvw with ⟨hlne, -⟩ | ⟨_, -, -, hyel, -⟩ | ⟨hlv, -⟩ | ⟨hlv, -⟩
  · exact hlne (hv.trans hw.symm)
  · change v.elapsed < 1 at hyel
    omega
  · rw [hv] at hlv; cases hlv
  · rw [hv] at hlv; cases hlv

/-- Sharpness of the short-horizon condition `T ≤ φ + γ` in the `1`-indexed `{1, ..., T + 1}`
network with resting rule `t' - t ≥ γ`: whereas equivalence holds up to `T ≤ φ + γ`
(`exists_multiRestWalk_of_crewWalk_of_le`), separation begins at `T = φ + γ + 1 = 3` (`φ = 1`,
`γ = 1`). There exists a crew specification whose binary-rest network admits a route
`start(1,0) → base(2,1) → fire(3,1) → fire(4,1)` that has no matching location-time walk in the
`(φ + 1)`-rest-state network, because after resting at `t = 2` (`elapsed = 0`) and traveling to
fire at `t = 3` (`elapsed = 1 = φ`), working at `t = 3 → 4` requires `elapsed < φ`, which
`multiRestCrewDigraph` forbids whereas `crewDigraph` permits because `rested = true`. -/
theorem exists_multiRestRoute_not_equiv_when_horizon_eq_add_one :
    ∃ (spec : CrewSpec 3 Unit) (g : {g : Unit // g ∈ spec.fires}),
      spec.restFreq = 1 ∧ spec.restDur = 1 ∧
      (∃ r : CrewRoute spec,
        r.walk.vertices.map CrewNode.loc = [none, none, some g, some g] ∧
        r.walk.vertices.map CrewNode.time = [1, 2, 3, 4]) ∧
      ¬∃ (target : MultiRestCrewNode spec)
          (q : ArrowWalk (multiRestCrewDigraph spec).AdjHom .start target),
        q.vertices.map MultiRestCrewNode.loc = [none, none, some g, some g] ∧
        q.vertices.map MultiRestCrewNode.time = [1, 2, 3, 4] := by
  let g₀ : {g : Unit // g ∈ sharpCrewSpec.fires} := ⟨(), by simp [sharpCrewSpec]⟩
  refine ⟨sharpCrewSpec, g₀, rfl, rfl, ?_, ?_⟩
  · let n₁ : CrewNode sharpCrewSpec := .later none ⟨0, by omega⟩ true
    let n₂ : CrewNode sharpCrewSpec := .later (some g₀) ⟨1, by omega⟩ true
    let n₃ : CrewNode sharpCrewSpec := .later (some g₀) ⟨2, by omega⟩ true
    have a₁ : (crewDigraph sharpCrewSpec).Adj .start n₁ :=
      Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, by simp [sharpCrewSpec, n₁]⟩))
    have a₂ : (crewDigraph sharpCrewSpec).Adj n₁ n₂ := by
      refine Or.inl ⟨by simp [n₁, n₂], rfl, Or.inr rfl, ?_⟩
      simp [sharpCrewSpec, n₁, n₂, ceilTime_eq_some_iff]
    have a₃ : (crewDigraph sharpCrewSpec).Adj n₂ n₃ :=
      Or.inr (Or.inl ⟨g₀, rfl, rfl, rfl, Or.inr rfl, by simp [n₂, n₃]⟩)
    let w : ArrowWalk (crewDigraph sharpCrewSpec).AdjHom .start n₃ :=
      (((ArrowWalk.nil (CrewNode.start : CrewNode sharpCrewSpec)).cons ⟨a₁⟩).cons ⟨a₂⟩).cons ⟨a₃⟩
    refine ⟨⟨n₃, rfl, w⟩, ?_, ?_⟩
    · simp [w, n₁, n₂, n₃, sharpCrewSpec]
    · simp [w, n₁, n₂, n₃]
  · rintro ⟨target, q, hloc, -⟩
    have hchain := @ArrowWalk.isChain_vertices _ (multiRestCrewDigraph sharpCrewSpec).AdjHom _ _ q
    rcases hverts : q.vertices with _ | ⟨v₀, _ | ⟨u, _ | ⟨v, _ | ⟨w, _ | _⟩⟩⟩⟩ <;>
      simp only [hverts, List.map_nil, List.map_cons, List.cons.injEq, reduceCtorEq,
        and_false, and_true] at hloc
    rcases hloc with ⟨-, hu, hv, hw⟩
    rw [hverts] at hchain
    rw [List.isChain_cons_cons] at hchain
    obtain ⟨-, hchain₁⟩ := hchain
    rw [List.isChain_cons_cons] at hchain₁
    obtain ⟨⟨huv⟩, hchain₂⟩ := hchain₁
    rw [List.isChain_cons_cons] at hchain₂
    obtain ⟨⟨hvw⟩, -⟩ := hchain₂
    exact sharpCrewSpec_no_base_fire_fire hu hv hw huv.down hvw.down

end Papers.arxiv_2605_04510
