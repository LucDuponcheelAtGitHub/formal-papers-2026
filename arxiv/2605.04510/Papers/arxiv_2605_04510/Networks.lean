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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Basic.Real.Basic
public import TauCeti.Combinatorics.Digraph.ArrowWalk

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Time-Expanded Networks for Crew Routing and Wildfire Suppression

This module formalizes the time-expanded network representations for firefighting crew routing
and deterministic wildfire dynamics:

- **Time and state discretizations**: horizon-bounded ceiling discretization `ceilTime` on
  `{1, ..., T}` and finite-grid ceiling discretization `ceilState` on `Finset ℝ`.
- **Crew time-space-rest networks**: `CrewSpec`, `CrewNode`, `crewDigraph`, and `CrewRoute`,
  tracking crew locations (home base and fires within jurisdiction), discrete time stamps in
  `{1, ..., T + 1}`, binary rest status under the planning-horizon rest assumption
  `T < φ + γ`, traveling arcs, working arcs, resting arcs, and short base-stay arcs. Includes
  the exact node-count formula `CrewNode.card_eq` and the crew-assignment bounds
  `crewAssign_mem_zero_one`, `sum_crewAssign_mem_zero_one`, and `crewAssign_and_sum_mem_zero_one`
  (the equivalence with the `(φ + 1)`-rest-state network in Remark 1 / Appendix A.2 lives in
  `MultiRestEquivalence.lean`).
- **Fire time-state networks**: `FireSpec`, `FireNode`, `fireDigraph`, and `FirePlan`, built
  from a deterministic wildfire state-transition function via `ceilState` and dominated-arc
  elimination (`fireArcReqCrews`), together with `fireDemand_le_maxArcReq`,
  `fireDemand_mem_Icc_maxArcReq`, and `fireDemand_le`.

## Main declarations

- `Papers.arxiv_2605_04510.ceilTime`, `Papers.arxiv_2605_04510.ceilState`
- `Papers.arxiv_2605_04510.CrewSpec`, `Papers.arxiv_2605_04510.CrewNode`,
  `Papers.arxiv_2605_04510.crewDigraph`, `Papers.arxiv_2605_04510.CrewRoute`
- `Papers.arxiv_2605_04510.crewAssign`, `Papers.arxiv_2605_04510.crewRouteCost`
- `Papers.arxiv_2605_04510.crewAssign_mem_zero_one`,
  `Papers.arxiv_2605_04510.sum_crewAssign_mem_zero_one`,
  `Papers.arxiv_2605_04510.crewAssign_and_sum_mem_zero_one`
- `Papers.arxiv_2605_04510.FireSpec`, `Papers.arxiv_2605_04510.FireNode`,
  `Papers.arxiv_2605_04510.fireDigraph`, `Papers.arxiv_2605_04510.FirePlan`
- `Papers.arxiv_2605_04510.fireDemand`, `Papers.arxiv_2605_04510.firePlanCost`
- `Papers.arxiv_2605_04510.fireDemand_le_maxArcReq`,
  `Papers.arxiv_2605_04510.fireDemand_mem_Icc_maxArcReq`,
  `Papers.arxiv_2605_04510.fireDemand_le`

## Source correspondence

Corresponds to Section 4.1–4.2 and Appendix A.4 (`Lemma EC.1` via
`crewAssign_and_sum_mem_zero_one`, `Lemma EC.2` via `fireDemand_mem_Icc_maxArcReq`) of
`main.tex` (`arXiv:2605.04510v1`), proved under standard Lean axioms. Remark 1 and
Appendix A.2 are formalized in `MultiRestEquivalence.lean`.

## Formalization notes

The crew and fire networks use uniform `1`-based timestamps on `{1, ..., T + 1}` matching Section
4.1 (`Table EC.1`). Remark 1 and Appendix A.2, including
the initial elapsed-time convention `min(φ, (-r_j^0)^+)`, resting arc index `t' - t ≥ γ`, and the
comparison with the `(φ + 1)`-rest-state network, live in `MultiRestEquivalence.lean`.
-/

public section

namespace Papers.arxiv_2605_04510

open Finset TauCeti

/-! ### Discretization helpers -/

/-- Horizon-bounded ceiling discretization `⌈d⌉_T = min {τ ∈ {1, ..., T} | d ≤ τ}`, returning
`none` when `d > T`. -/
noncomputable def ceilTime (T : ℕ) (d : ℝ) : Option ℕ :=
  if h : ((Finset.Icc 1 T).filter (fun k : ℕ ↦ d ≤ (k : ℝ))).Nonempty then
    some (((Finset.Icc 1 T).filter (fun k : ℕ ↦ d ≤ (k : ℝ))).min' h)
  else none

/-- Definitional formula for `ceilTime`. -/
theorem ceilTime_def (T : ℕ) (d : ℝ) :
    ceilTime T d =
      if h : ((Finset.Icc 1 T).filter (fun k : ℕ ↦ d ≤ (k : ℝ))).Nonempty then
        some (((Finset.Icc 1 T).filter (fun k : ℕ ↦ d ≤ (k : ℝ))).min' h)
      else none :=
  by rfl

/-- Characterization of `ceilTime T d = some k`. -/
@[grind =]
theorem ceilTime_eq_some_iff {T k : ℕ} {d : ℝ} :
    ceilTime T d = some k ↔
      1 ≤ k ∧ k ≤ T ∧ d ≤ (k : ℝ) ∧ ∀ m : ℕ, 1 ≤ m → m ≤ T → d ≤ (m : ℝ) → k ≤ m := by
  classical
  rw [ceilTime_def]
  split_ifs with hs
  · constructor
    · intro hk
      injection hk with hk'
      subst hk'
      have hmem := Finset.mem_filter.mp (Finset.min'_mem _ hs)
      have hIcc := Finset.mem_Icc.mp hmem.1
      refine ⟨hIcc.1, hIcc.2, hmem.2, fun m hm1 hmT hdm ↦ ?_⟩
      exact Finset.min'_le _ m (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, hmT⟩, hdm⟩)
    · rintro ⟨hk1, hkT, hdk, hmin⟩
      congr 1
      apply le_antisymm
      · exact Finset.min'_le _ k (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk1, hkT⟩, hdk⟩)
      · have hmem := Finset.mem_filter.mp (Finset.min'_mem _ hs)
        have hIcc := Finset.mem_Icc.mp hmem.1
        exact hmin _ hIcc.1 hIcc.2 hmem.2
  · constructor
    · intro h
      cases h
    · rintro ⟨hk1, hkT, hdk, _⟩
      exfalso
      exact hs ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk1, hkT⟩, hdk⟩⟩

/-- Every value returned by `ceilTime` lies in `{1, ..., T}`. -/
theorem ceilTime_mem_Icc {T k : ℕ} {d : ℝ} (h : ceilTime T d = some k) :
    1 ≤ k ∧ k ≤ T :=
  ⟨(ceilTime_eq_some_iff.mp h).1, (ceilTime_eq_some_iff.mp h).2.1⟩

/-- Finite-grid ceiling discretization `⌈y⌉_S = min {σ ∈ S | y ≤ σ}`, capped at `S.max' hS` if
`y` exceeds all grid values. -/
noncomputable def ceilState (S : Finset ℝ) (hS : S.Nonempty) (y : ℝ) : ℝ :=
  if h : (S.filter (fun σ ↦ y ≤ σ)).Nonempty then
    (S.filter (fun σ ↦ y ≤ σ)).min' h
  else S.max' hS

/-- Definitional formula for `ceilState`. -/
theorem ceilState_def (S : Finset ℝ) (hS : S.Nonempty) (y : ℝ) :
    ceilState S hS y =
      if h : (S.filter (fun σ ↦ y ≤ σ)).Nonempty then
        (S.filter (fun σ ↦ y ≤ σ)).min' h
      else S.max' hS :=
  by rfl

/-- `ceilState S hS y` always belongs to `S`. -/
@[simp]
theorem ceilState_mem (S : Finset ℝ) (hS : S.Nonempty) (y : ℝ) :
    ceilState S hS y ∈ S := by
  classical
  rw [ceilState_def]
  split_ifs with h
  · exact (Finset.mem_filter.mp (Finset.min'_mem _ h)).1
  · exact Finset.max'_mem S hS

/-- Whenever `y` is at most the maximum grid element, `y ≤ ceilState S hS y`. -/
theorem le_ceilState_of_le_max {S : Finset ℝ} (hS : S.Nonempty) {y : ℝ}
    (hy : y ≤ S.max' hS) : y ≤ ceilState S hS y := by
  classical
  rw [ceilState_def]
  have hne : (S.filter (fun σ ↦ y ≤ σ)).Nonempty :=
    ⟨S.max' hS, Finset.mem_filter.mpr ⟨Finset.max'_mem S hS, hy⟩⟩
  split_ifs
  exact (Finset.mem_filter.mp (Finset.min'_mem _ _)).2

/-- `ceilState S hS y` is at most any grid element `σ ∈ S` satisfying `y ≤ σ`. -/
theorem ceilState_le_of_mem {S : Finset ℝ} (hS : S.Nonempty) {y σ : ℝ}
    (hσ : σ ∈ S) (hy : y ≤ σ) : ceilState S hS y ≤ σ := by
  classical
  rw [ceilState_def]
  have hne : (S.filter (fun x ↦ y ≤ x)).Nonempty :=
    ⟨σ, Finset.mem_filter.mpr ⟨hσ, hy⟩⟩
  split_ifs
  exact Finset.min'_le _ σ (Finset.mem_filter.mpr ⟨hσ, hy⟩)

/-! ### Crew Time-Space-Rest Networks -/

/-- Specification of a firefighting crew `j` over planning horizon `T` and fire index type `G`.
Locations in `ℒ_j` are represented by `Option {g : G // g ∈ fires}`, where `none` denotes the
crew's home base `b_j` and `some g` denotes fire `g ∈ 𝒢_j`. -/
structure CrewSpec (T : ℕ) (G : Type*) where
  /-- Fires within the crew's jurisdiction `𝒢_j`. -/
  fires : Finset G
  /-- Initial location `ℓ_j^1` at period `1`. -/
  initLoc : Option {g : G // g ∈ fires}
  /-- Travel time `tt(ℓ₁, ℓ₂)` between locations in `ℒ_j`. -/
  travelTime : Option {g : G // g ∈ fires} → Option {g : G // g ∈ fires} → ℝ
  /-- Travel cost `tc(ℓ₁, ℓ₂)` between locations in `ℒ_j`. -/
  travelCost : Option {g : G // g ∈ fires} → Option {g : G // g ∈ fires} → ℝ
  /-- Suppression/fatigue cost on working arc `(g, t, r) → (g, t + 1, r)`. -/
  workCost : {g : G // g ∈ fires} → ℕ → Bool → ℝ
  /-- Cost of a single-period stay at base `(b_j, t, r) → (b_j, t + 1, r)`. -/
  baseCost : ℕ → Bool → ℝ
  /-- Cost of a resting arc `(b_j, t, 0) → (b_j, t', 1)` with `t' - t ≥ γ`. -/
  restCost : ℕ → ℕ → ℝ
  /-- Last rest completion timestamp `r_j^0` (typically `≤ 0`). -/
  lastRest : ℤ
  /-- Maximum number of periods `φ` between rests (`φ ≥ 1`). -/
  restFreq : ℕ
  /-- Minimum rest duration `γ` (`γ ≥ 1`). -/
  restDur : ℕ
  /-- Positivity of `restFreq`. -/
  restFreq_pos : 0 < restFreq
  /-- Positivity of `restDur`. -/
  restDur_pos : 0 < restDur

/-- Location type `ℒ_j = {b_j} ∪ 𝒢_j` for crew specification `spec`. -/
abbrev CrewLoc {T : ℕ} {G : Type*} (spec : CrewSpec T G) : Type _ :=
  Option {g : G // g ∈ spec.fires}

/-- Nodes `𝒩_j = (ℒ_j × {2, ..., T + 1} × {0, 1}) ∪ {(ℓ_j^1, 1, 0)}` of the binary-rest
time-space-rest network for crew `spec`. -/
inductive CrewNode {T : ℕ} {G : Type*} (spec : CrewSpec T G) : Type _
  | start : CrewNode spec
  | later (loc : CrewLoc spec) (time : Fin T) (rested : Bool) : CrewNode spec
  deriving DecidableEq

namespace CrewNode

variable {T : ℕ} {G : Type*} {spec : CrewSpec T G}

/-- Location `λ(n) ∈ ℒ_j` of a node `n ∈ 𝒩_j`. -/
@[expose] def loc : CrewNode spec → CrewLoc spec
  | start => spec.initLoc
  | later l _ _ => l

/-- Discrete time stamp `τ(n) ∈ {1, ..., T + 1}` of a node `n ∈ 𝒩_j`. -/
@[expose] def time : CrewNode spec → ℕ
  | start => 1
  | later _ t _ => t.val + 2

/-- Binary rest indicator `ν(n) ∈ Bool` (`false` = not rested, `true` = rested). -/
@[expose] def rested : CrewNode spec → Bool
  | start => false
  | later _ _ r => r

@[simp] theorem loc_start : (start : CrewNode spec).loc = spec.initLoc := rfl
@[simp] theorem loc_later (l : CrewLoc spec) (t : Fin T) (r : Bool) : (later l t r).loc = l := rfl
@[simp] theorem time_start : (start : CrewNode spec).time = 1 := rfl
@[simp] theorem time_later (l : CrewLoc spec) (t : Fin T) (r : Bool) :
    (later l t r).time = t.val + 2 := rfl
@[simp] theorem rested_start : (start : CrewNode spec).rested = false := rfl
@[simp] theorem rested_later (l : CrewLoc spec) (t : Fin T) (r : Bool) :
    (later l t r).rested = r := rfl

/-- Every node timestamp lies in `{1, ..., T + 1}`. -/
theorem one_le_time (n : CrewNode spec) : 1 ≤ n.time := by
  cases n <;> simp

/-- Every node timestamp is at most `T + 1`. -/
theorem time_le_succ (n : CrewNode spec) : n.time ≤ T + 1 := by
  cases n with
  | start => simp
  | later _ t _ => simp only [time_later]; omega

/-- Equivalence between `CrewNode spec` and `Unit ⊕ (CrewLoc spec × Fin T × Bool)`. -/
@[expose] def sumEquiv (spec : CrewSpec T G) :
    CrewNode spec ≃ Unit ⊕ (CrewLoc spec × Fin T × Bool) where
  toFun | start => Sum.inl () | later l t r => Sum.inr (l, t, r)
  invFun | Sum.inl () => start | Sum.inr (l, t, r) => later l t r
  left_inv n := by cases n <;> rfl
  right_inv x := by rcases x with ⟨⟩ | ⟨l, t, r⟩ <;> rfl

end CrewNode

/-- Finite-type instance on `CrewNode spec` via `CrewNode.sumEquiv`. -/
scoped instance instFintypeCrewNode {T : ℕ} {G : Type*} (spec : CrewSpec T G) :
    Fintype (CrewNode spec) :=
  Fintype.ofEquiv _ (CrewNode.sumEquiv spec).symm

/-- Exact node count `|𝒩_j| = 1 + |ℒ_j| * T * 2`. -/
theorem CrewNode.card_eq {T : ℕ} {G : Type*} (spec : CrewSpec T G) :
    Fintype.card (CrewNode spec) = 1 + Fintype.card (CrewLoc spec) * T * 2 := by
  rw [Fintype.card_congr (CrewNode.sumEquiv spec), Fintype.card_sum, Fintype.card_unit,
    Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_assoc]

/-- Latest possible rest time `R_j = min(φ + r_j^0, T)` for crew `spec`. -/
@[expose] def CrewSpec.restDeadline {T : ℕ} {G : Type*} (spec : CrewSpec T G) : ℤ :=
  min ((spec.restFreq : ℤ) + spec.lastRest) (T : ℤ)

/-- Definitional formula for `CrewSpec.restDeadline`. -/
theorem CrewSpec.restDeadline_def {T : ℕ} {G : Type*} (spec : CrewSpec T G) :
    spec.restDeadline = min ((spec.restFreq : ℤ) + spec.lastRest) (T : ℤ) := rfl

/-- Rest feasibility for departing on a traveling or working arc from node `n`:
either `τ(n) ≤ R_j` or `ν(n) = true`. -/
@[expose] def CrewNode.CanDepart {T : ℕ} {G : Type*} (spec : CrewSpec T G) (n : CrewNode spec) :
    Prop :=
  (n.time : ℤ) ≤ spec.restDeadline ∨ n.rested = true

/-- Characterization of `CrewNode.CanDepart`. -/
theorem CrewNode.canDepart_iff {T : ℕ} {G : Type*} (spec : CrewSpec T G)
    (n : CrewNode spec) :
    n.CanDepart spec ↔ (n.time : ℤ) ≤ spec.restDeadline ∨ n.rested = true :=
  ⟨fun (h : n.CanDepart spec) ↦ h, fun h ↦ h⟩

/-- Directed arc relation `𝒜_j ⊆ 𝒩_j × 𝒩_j` for the binary-rest time-space-rest network:
1. Traveling arcs between distinct locations `ℓ₁ ≠ ℓ₂` preserving `r`, when `CanDepart` holds
   and `⌈tt(ℓ₁, ℓ₂)⌉_T = τ(n₂) - τ(n₁)`.
2. Working arcs at fire `g ∈ 𝒢_j` from `(g, t, r)` to `(g, t + 1, r)`, when `CanDepart` holds.
3. Resting arcs at base `b_j` from `(b_j, t, 0)` to `(b_j, t', 1)` with `t' - t ≥ γ`.
4. Short base-stay arcs at base `b_j` from `(b_j, t, r)` to `(b_j, t + 1, r)`. -/
@[expose] def CrewArcAdj {T : ℕ} {G : Type*} (spec : CrewSpec T G) (n₁ n₂ : CrewNode spec) :
    Prop :=
  (n₁.loc ≠ n₂.loc ∧ n₁.rested = n₂.rested ∧ n₁.CanDepart spec ∧
      ceilTime T (spec.travelTime n₁.loc n₂.loc) = some (n₂.time - n₁.time)) ∨
  (∃ g : {g : G // g ∈ spec.fires}, n₁.loc = some g ∧ n₂.loc = some g ∧
      n₁.rested = n₂.rested ∧ n₁.CanDepart spec ∧ n₂.time = n₁.time + 1) ∨
  (n₁.loc = none ∧ n₂.loc = none ∧ n₁.rested = false ∧ n₂.rested = true ∧
      n₁.time + spec.restDur ≤ n₂.time) ∨
  (n₁.loc = none ∧ n₂.loc = none ∧ n₁.rested = n₂.rested ∧ n₂.time = n₁.time + 1)

/-- Time-space-rest digraph `(𝒩_j, 𝒜_j)` for crew `spec`. -/
@[expose] def crewDigraph {T : ℕ} {G : Type*} (spec : CrewSpec T G) : Digraph (CrewNode spec) where
  Adj := CrewArcAdj spec

/-- Every arc in `crewDigraph spec` goes strictly forward in time: `τ(n₁) < τ(n₂)`. -/
theorem crewDigraph_time_lt {T : ℕ} {G : Type*} {spec : CrewSpec T G}
    {n₁ n₂ : CrewNode spec} (h : (crewDigraph spec).Adj n₁ n₂) : n₁.time < n₂.time := by
  rcases h with ⟨-, -, -, hceil⟩ | ⟨_, -, -, -, -, ht⟩ | ⟨-, -, -, -, ht⟩ | ⟨-, -, -, ht⟩
  · have := (ceilTime_mem_Icc hceil).1; omega
  · omega
  · have := spec.restDur_pos; omega
  · omega

/-- Along any walk in `crewDigraph spec`, timestamps strictly increase from start to end. -/
theorem crewWalk_time_lt_of_arrows_ne_nil {T : ℕ} {G : Type*} {spec : CrewSpec T G}
    {n₁ n₂ : CrewNode spec} (p : ArrowWalk (crewDigraph spec).AdjHom n₁ n₂)
    (hp : p.arrows ≠ []) : n₁.time < n₂.time := by
  induction p with
  | nil => simp at hp
  | @cons y z p e ih =>
    cases p with
    | nil => exact crewDigraph_time_lt e.down
    | @cons _ _ _ _ => exact (ih (by simp)).trans (crewDigraph_time_lt e.down)

/-- Along any walk in `crewDigraph spec`, start timestamp is at most target timestamp. -/
theorem crewWalk_time_le {T : ℕ} {G : Type*} {spec : CrewSpec T G}
    {n₁ n₂ : CrewNode spec} (p : ArrowWalk (crewDigraph spec).AdjHom n₁ n₂) :
    n₁.time ≤ n₂.time := by
  cases p with
  | nil => exact le_rfl
  | @cons y z p e => exact (crewWalk_time_lt_of_arrows_ne_nil (.cons p e) (by simp)).le

/-- Cost `c_a` of an arc `(n₁, n₂) ∈ 𝒜_j` in `crewDigraph spec`. -/
noncomputable def crewArcCost {T : ℕ} {G : Type*} (spec : CrewSpec T G)
    {n₁ n₂ : CrewNode spec} (_h : (crewDigraph spec).Adj n₁ n₂) : ℝ := by
  classical
  exact if n₁.loc ≠ n₂.loc then spec.travelCost n₁.loc n₂.loc
  else match n₁.loc with
  | some g => spec.workCost g n₁.time n₁.rested
  | none =>
      if n₁.rested = false ∧ n₂.rested = true then spec.restCost n₁.time n₂.time
      else spec.baseCost n₁.time n₁.rested

/-- Evaluation of `crewArcCost` on a traveling arc (`n₁.loc ≠ n₂.loc`). -/
theorem crewArcCost_of_loc_ne {T : ℕ} {G : Type*} (spec : CrewSpec T G)
    {n₁ n₂ : CrewNode spec} (h : (crewDigraph spec).Adj n₁ n₂) (hne : n₁.loc ≠ n₂.loc) :
    crewArcCost spec h = spec.travelCost n₁.loc n₂.loc :=
  show crewArcCost spec h = _ from by
    classical rw [crewArcCost]; split_ifs; rfl

/-- Evaluation of `crewArcCost` on a working arc (`n₁.loc = n₂.loc = some g`). -/
theorem crewArcCost_of_loc_eq_some {T : ℕ} {G : Type*} (spec : CrewSpec T G)
    {n₁ n₂ : CrewNode spec} (h : (crewDigraph spec).Adj n₁ n₂) (heq : n₁.loc = n₂.loc)
    {g : {g : G // g ∈ spec.fires}} (hg : n₁.loc = some g) :
    crewArcCost spec h = spec.workCost g n₁.time n₁.rested :=
  show crewArcCost spec h = _ from by
    classical rw [crewArcCost, ite_eq_right_iff.mpr (fun hne ↦ absurd heq hne), hg]

/-- Evaluation of `crewArcCost` on a base arc (`n₁.loc = none`, `n₂.loc = none`). -/
theorem crewArcCost_of_loc_eq_none {T : ℕ} {G : Type*} (spec : CrewSpec T G)
    {n₁ n₂ : CrewNode spec} (h : (crewDigraph spec).Adj n₁ n₂)
    (h₁ : n₁.loc = none) (h₂ : n₂.loc = none) :
    crewArcCost spec h = if n₁.rested = false ∧ n₂.rested = true then
      spec.restCost n₁.time n₂.time else spec.baseCost n₁.time n₁.rested :=
  show crewArcCost spec h = _ from by
    classical rw [crewArcCost, ite_eq_right_iff.mpr (fun hne ↦ absurd (h₁.trans h₂.symm) hne), h₁]

/-- If all travel, work, base, and rest costs vanish on `spec`, every crew arc has cost `0`. -/
theorem crewArcCost_eq_zero {T : ℕ} {G : Type*} {spec : CrewSpec T G}
    {n₁ n₂ : CrewNode spec} (h : (crewDigraph spec).Adj n₁ n₂)
    (ht : ∀ l₁ l₂, spec.travelCost l₁ l₂ = 0) (hw : ∀ g t r, spec.workCost g t r = 0)
    (hb : ∀ t r, spec.baseCost t r = 0) (hr : ∀ t₁ t₂, spec.restCost t₁ t₂ = 0) :
    crewArcCost spec h = 0 := by
  classical rw [crewArcCost]; split_ifs
  · exact ht _ _
  · rcases n₁.loc with _ | g <;> [exact hr _ _; exact hw _ _ _]
  · rcases n₁.loc with _ | g <;> [exact hb _ _; exact hw _ _ _]

/-- Predicate selecting arcs working on fire `g : G` at time `t : ℕ` (corresponding to `𝒜_j^{gt}`).
An arc `(n₁, n₂)` works on fire `g` at time `t` when both endpoints are at fire `g` and
`τ(n₁) = t` (so `τ(n₂) = t + 1`). -/
@[expose] def IsCrewWorkingArc {T : ℕ} {G : Type*} (spec : CrewSpec T G)
    (n₁ n₂ : CrewNode spec) (g : G) (t : ℕ) : Prop :=
  (crewDigraph spec).Adj n₁ n₂ ∧
    (∃ hg : g ∈ spec.fires, n₁.loc = some ⟨g, hg⟩ ∧ n₂.loc = some ⟨g, hg⟩) ∧
    n₁.time = t

/-- Definitional characterization of `IsCrewWorkingArc`. -/
theorem isCrewWorkingArc_iff {T : ℕ} {G : Type*} {spec : CrewSpec T G}
    {n₁ n₂ : CrewNode spec} {g : G} {t : ℕ} :
    IsCrewWorkingArc spec n₁ n₂ g t ↔
      (crewDigraph spec).Adj n₁ n₂ ∧
        (∃ hg : g ∈ spec.fires, n₁.loc = some ⟨g, hg⟩ ∧ n₂.loc = some ⟨g, hg⟩) ∧
        n₁.time = t := Iff.rfl

/-- If an arc works on both `g₁` and `g₂`, then `g₁ = g₂`. -/
theorem isCrewWorkingArc_unique_fire {T : ℕ} {G : Type*} {spec : CrewSpec T G}
    {n₁ n₂ : CrewNode spec} {g₁ g₂ : G} {t₁ t₂ : ℕ}
    (h₁ : IsCrewWorkingArc spec n₁ n₂ g₁ t₁) (h₂ : IsCrewWorkingArc spec n₁ n₂ g₂ t₂) :
    g₁ = g₂ ∧ t₁ = t₂ := by
  rcases h₁ with ⟨_, ⟨hg₁, hl₁, -⟩, ht₁⟩; rcases h₂ with ⟨_, ⟨hg₂, hl₂, -⟩, ht₂⟩
  have hloc : (some ⟨g₁, hg₁⟩ : CrewLoc spec) = some ⟨g₂, hg₂⟩ := hl₁.symm.trans hl₂
  injection hloc with hsub; exact ⟨congrArg Subtype.val hsub, ht₁.symm.trans ht₂⟩

/-- Feasible crew route `p ∈ 𝒫_j`: a directed walk in `crewDigraph spec` starting at
`(ℓ_j^1, 1, 0)` (`CrewNode.start`) and ending at a sink node with timestamp `T + 1`. -/
@[ext]
structure CrewRoute {T : ℕ} {G : Type*} (spec : CrewSpec T G) where
  /-- Terminal sink node at timestamp `T + 1`. -/
  target : CrewNode spec
  /-- Terminal node timestamp equals `T + 1`. -/
  target_time : target.time = T + 1
  /-- Directed walk along `crewDigraph spec` from `start` to `target`. -/
  walk : ArrowWalk (crewDigraph spec).AdjHom .start target

namespace CrewRoute

variable {T : ℕ} {G : Type*} {spec : CrewSpec T G}

private theorem walk_vertices_length_le {n₁ n₂ : CrewNode spec}
    (p : ArrowWalk (crewDigraph spec).AdjHom n₁ n₂) :
    n₁.time + p.vertices.length ≤ n₂.time + 1 := by
  induction p with
  | nil => simp
  | @cons y z p e ih =>
    have := crewDigraph_time_lt e.down; rw [ArrowWalk.vertices_cons, List.length_concat]; omega

/-- Every crew route traverses at most `T` arcs, hence visits at most `T + 1` vertices. -/
theorem vertices_length_le (r : CrewRoute spec) : r.walk.vertices.length ≤ T + 1 := by
  have hlen := walk_vertices_length_le r.walk
  rw [CrewNode.time_start, r.target_time] at hlen; omega

end CrewRoute

/-- Finite-type instance on `CrewRoute spec` via vertex sequences of length at most `T + 1`. -/
noncomputable scoped instance instFintypeCrewRoute {T : ℕ} {G : Type*} (spec : CrewSpec T G) :
    Fintype (CrewRoute spec) := by
  refine Fintype.ofInjective
    (fun (r : CrewRoute spec) (i : Fin (T + 1)) ↦ r.walk.vertices[i.val]?) fun r₁ r₂ h ↦ ?_
  have hverts : r₁.walk.vertices = r₂.walk.vertices := List.ext_getElem? fun n ↦ by
    by_cases hn : n < T + 1
    · exact congrFun h ⟨n, hn⟩
    · rw [List.getElem?_eq_none ((CrewRoute.vertices_length_le r₁).trans (by omega)),
        List.getElem?_eq_none ((CrewRoute.vertices_length_le r₂).trans (by omega))]
  have htarg : r₁.target = r₂.target := by
    have h1 := r₁.walk.vertices_getLast?; have h2 := r₂.walk.vertices_getLast?
    rw [hverts, h2] at h1; exact Option.some.inj h1.symm
  rcases r₁ with ⟨t₁, ht₁, w₁⟩; rcases r₂ with ⟨t₂, ht₂, w₂⟩
  subst htarg; congr 1; exact ArrowWalk.vertices_injective hverts

/-- Binary crew assignment indicator `A_{pgt} ∈ {0, 1}` (`1` if crew route `p` works on fire
`g` at time `t`, `0` otherwise). -/
noncomputable def crewAssign {T : ℕ} {G : Type*} {spec : CrewSpec T G}
    (p : CrewRoute spec) (g : G) (t : ℕ) : ℕ :=
  @ite ℕ (∃ a ∈ p.walk.arrows, IsCrewWorkingArc spec a.1 a.2.1 g t)
    (Classical.propDecidable _) 1 0

/-- Definitional formula for `crewAssign`. -/
theorem crewAssign_def {T : ℕ} {G : Type*} {spec : CrewSpec T G}
    (p : CrewRoute spec) (g : G) (t : ℕ) :
    crewAssign p g t =
      @ite ℕ (∃ a ∈ p.walk.arrows, IsCrewWorkingArc spec a.1 a.2.1 g t)
        (Classical.propDecidable _) 1 0 := by rfl

/-- Characterization of `crewAssign p g t = 1`. -/
@[grind =]
theorem crewAssign_eq_one_iff {T : ℕ} {G : Type*} {spec : CrewSpec T G}
    {p : CrewRoute spec} {g : G} {t : ℕ} :
    crewAssign p g t = 1 ↔ ∃ a ∈ p.walk.arrows, IsCrewWorkingArc spec a.1 a.2.1 g t := by
  classical rw [crewAssign_def]; split_ifs with h <;> simp [h]

/-- Characterization of `crewAssign p g t = 0`. -/
@[grind =]
theorem crewAssign_eq_zero_iff {T : ℕ} {G : Type*} {spec : CrewSpec T G}
    {p : CrewRoute spec} {g : G} {t : ℕ} :
    crewAssign p g t = 0 ↔ ¬∃ a ∈ p.walk.arrows, IsCrewWorkingArc spec a.1 a.2.1 g t := by
  classical rw [crewAssign_def]; split_ifs with h <;> simp [h]

/-- Binary indicator bound: `A_{pgt} ∈ {0, 1}` for all crews, routes, fires, and times. -/
theorem crewAssign_mem_zero_one {T : ℕ} {G : Type*} {spec : CrewSpec T G}
    (p : CrewRoute spec) (g : G) (t : ℕ) :
    crewAssign p g t = 0 ∨ crewAssign p g t = 1 := by
  classical rw [crewAssign_def p g t]; split_ifs <;> simp

private theorem walk_mem_arrows_target_le {T : ℕ} {G : Type*} {spec : CrewSpec T G}
    {n₁ n₂ : CrewNode spec} {p : ArrowWalk (crewDigraph spec).AdjHom n₁ n₂}
    {a : Σ u v, (crewDigraph spec).AdjHom u v} (ha : a ∈ p.arrows) :
    a.2.1.time ≤ n₂.time := by
  obtain ⟨_, p₂, _⟩ := ArrowWalk.exists_eq_comp_cons_comp_of_mem_arrows ha
  exact crewWalk_time_le p₂

private theorem walk_arrows_unique_time {T : ℕ} {G : Type*} {spec : CrewSpec T G}
    {n₁ n₂ : CrewNode spec} (p : ArrowWalk (crewDigraph spec).AdjHom n₁ n₂)
    {a₁ a₂ : Σ u v, (crewDigraph spec).AdjHom u v}
    (ha₁ : a₁ ∈ p.arrows) (ha₂ : a₂ ∈ p.arrows) (ht : a₁.1.time = a₂.1.time) : a₁ = a₂ := by
  induction p with
  | nil => simp at ha₁
  | @cons y z p e ih =>
    rw [ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton] at ha₁ ha₂
    rcases ha₁ with ha₁ | rfl <;> rcases ha₂ with ha₂ | rfl
    · exact ih ha₁ ha₂
    · have := walk_mem_arrows_target_le ha₁; have := crewDigraph_time_lt a₁.2.2.down
      change a₁.1.time = y.time at ht; omega
    · have := walk_mem_arrows_target_le ha₂; have := crewDigraph_time_lt a₂.2.2.down
      change y.time = a₂.1.time at ht; omega
    · rfl

/-- At most one fire `g : G` can have `crewAssign p g t = 1` at a given time `t`. -/
theorem crewAssign_unique_fire {T : ℕ} {G : Type*} {spec : CrewSpec T G}
    (p : CrewRoute spec) {g₁ g₂ : G} {t : ℕ}
    (h₁ : crewAssign p g₁ t = 1) (h₂ : crewAssign p g₂ t = 1) : g₁ = g₂ := by
  obtain ⟨a₁, ha₁, hw₁⟩ := crewAssign_eq_one_iff.mp h₁
  obtain ⟨a₂, ha₂, hw₂⟩ := crewAssign_eq_one_iff.mp h₂
  obtain rfl : a₁ = a₂ := walk_arrows_unique_time p.walk ha₁ ha₂ (hw₁.2.2.trans hw₂.2.2.symm)
  exact (isCrewWorkingArc_unique_fire hw₁ hw₂).1

/-- Generalized upper-bound constraint: `∑_{g ∈ 𝒢} A_{pgt} ≤ 1` for every crew route `p` and time
`t`. -/
theorem sum_crewAssign_le_one {T : ℕ} {G : Type*} [Fintype G] {spec : CrewSpec T G}
    (p : CrewRoute spec) (t : ℕ) : ∑ g : G, crewAssign p g t ≤ 1 := by
  classical
  let s := Finset.univ.filter (fun g : G ↦ crewAssign p g t = 1)
  have hsum : ∑ g : G, crewAssign p g t = s.card := by
    rw [Finset.card_filter]; refine Finset.sum_congr rfl fun g _ ↦ ?_
    rcases crewAssign_mem_zero_one p g t with hg | hg <;> simp [hg]
  rw [hsum, Finset.card_le_one]; intro g₁ hg₁ g₂ hg₂
  exact crewAssign_unique_fire p (Finset.mem_filter.mp hg₁).2 (Finset.mem_filter.mp hg₂).2

/-- Binary crew-route assignment aggregate: `∑_{g ∈ 𝒢} A_{pgt} ∈ {0, 1}` for every crew route `p`
and time `t`. -/
theorem sum_crewAssign_mem_zero_one {T : ℕ} {G : Type*} [Fintype G] {spec : CrewSpec T G}
    (p : CrewRoute spec) (t : ℕ) :
    ∑ g : G, crewAssign p g t = 0 ∨ ∑ g : G, crewAssign p g t = 1 := by
  have := sum_crewAssign_le_one p t; omega

/-- Combined binary crew-route assignment bounds: `A_{pgt} ∈ {0, 1}`
and `∑_{g ∈ 𝒢} A_{pgt} ∈ {0, 1}`. -/
theorem crewAssign_and_sum_mem_zero_one {T : ℕ} {G : Type*} [Fintype G] {spec : CrewSpec T G}
    (p : CrewRoute spec) (g : G) (t : ℕ) :
    (crewAssign p g t = 0 ∨ crewAssign p g t = 1) ∧
      (∑ g' : G, crewAssign p g' t = 0 ∨ ∑ g' : G, crewAssign p g' t = 1) :=
  ⟨crewAssign_mem_zero_one p g t, sum_crewAssign_mem_zero_one p t⟩

/-- Cost `c_p = ∑_{a ∈ 𝒜_j^p} c_a` of a crew route `p ∈ 𝒫_j`. -/
noncomputable def crewRouteCost {T : ℕ} {G : Type*} {spec : CrewSpec T G}
    (p : CrewRoute spec) : ℝ :=
  (p.walk.arrows.map (fun a ↦ crewArcCost spec a.2.2.down)).sum

/-- Definitional formula for `crewRouteCost`. -/
theorem crewRouteCost_def {T : ℕ} {G : Type*} {spec : CrewSpec T G} (p : CrewRoute spec) :
    crewRouteCost p = (p.walk.arrows.map (fun a ↦ crewArcCost spec a.2.2.down)).sum := by rfl

/-! ### Fire Time-State Networks -/

/-- Specification of a deterministic wildfire dynamical system for fire `g` over planning horizon
`T` and crew budget `J`. -/
structure FireSpec (T J : ℕ) where
  /-- Discretized state space `𝒮_g ⊆ ℝ`. -/
  states : Finset ℝ
  /-- Nonemptiness of `𝒮_g`. -/
  states_nonempty : states.Nonempty
  /-- Initial state `s_g^1 ∈ 𝒮_g` at period `1`. -/
  initState : ℝ
  /-- Membership of initial state in `𝒮_g`. -/
  initState_mem : initState ∈ states
  /-- Deterministic fire-spread transition `f_{g,t}(s, x)` given current state `s` and `x` crews.
  -/
  transition : ℕ → ℝ → ℕ → ℝ
  /-- Stage cost `d_{g,t}(s, x)` for `t ∈ {1, ..., T}`. -/
  stageCost : ℕ → ℝ → ℕ → ℝ
  /-- Terminal cost `h_g(s)` at sink period `T + 1`. -/
  terminalCost : ℝ → ℝ

/-- Nodes `𝒩_g = (𝒮_g × {2, ..., T + 1}) ∪ {(s_g^1, 1)}` of the time-state network for fire
`spec`. -/
inductive FireNode {T J : ℕ} (spec : FireSpec T J) : Type
  | start : FireNode spec
  | later (state : {s : ℝ // s ∈ spec.states}) (time : Fin T) : FireNode spec

namespace FireNode

variable {T J : ℕ} {spec : FireSpec T J}

/-- Fire state `s ∈ 𝒮_g` at node `n ∈ 𝒩_g`. -/
@[expose] def state : FireNode spec → ℝ
  | start => spec.initState
  | later s _ => s.val

/-- Membership of `n.state` in `spec.states`. -/
theorem state_mem (n : FireNode spec) : n.state ∈ spec.states := by
  cases n with
  | start => exact spec.initState_mem
  | later s _ => exact s.prop

/-- Discrete timestamp `τ(n) ∈ {1, ..., T + 1}` of node `n ∈ 𝒩_g`. -/
@[expose] def time : FireNode spec → ℕ
  | start => 1
  | later _ t => t.val + 2

@[simp] theorem state_start : (start : FireNode spec).state = spec.initState := rfl
@[simp] theorem state_later (s : {s : ℝ // s ∈ spec.states}) (t : Fin T) :
    (later s t).state = s.val := rfl
@[simp] theorem time_start : (start : FireNode spec).time = 1 := rfl
@[simp] theorem time_later (s : {s : ℝ // s ∈ spec.states}) (t : Fin T) :
    (later s t).time = t.val + 2 := rfl

/-- Equivalence between `FireNode spec` and `Unit ⊕ ({s : ℝ // s ∈ spec.states} × Fin T)`. -/
@[expose] def sumEquiv (spec : FireSpec T J) :
    FireNode spec ≃ Unit ⊕ ({s : ℝ // s ∈ spec.states} × Fin T) where
  toFun | start => Sum.inl () | later s t => Sum.inr (s, t)
  invFun | Sum.inl () => start | Sum.inr (s, t) => later s t
  left_inv n := by cases n <;> rfl
  right_inv x := by rcases x with ⟨⟩ | ⟨s, t⟩ <;> rfl

end FireNode

/-- Finite-type instance on `FireNode spec` via `FireNode.sumEquiv`. -/
scoped instance instFintypeFireNode {T J : ℕ} (spec : FireSpec T J) : Fintype (FireNode spec) :=
  Fintype.ofEquiv _ (FireNode.sumEquiv spec).symm

/-- Exact node count `|𝒩_g| = 1 + |𝒮_g| * T`. -/
theorem FireNode.card_eq {T J : ℕ} (spec : FireSpec T J) :
    Fintype.card (FireNode spec) = 1 + Fintype.card {s : ℝ // s ∈ spec.states} * T := by
  rw [Fintype.card_congr (FireNode.sumEquiv spec), Fintype.card_sum, Fintype.card_unit,
    Fintype.card_prod, Fintype.card_fin]

/-- Directed arc relation `ℬ_g ⊆ 𝒩_g × 𝒩_g` in the time-state network: an arc connects
`n₁` to `n₂` iff `τ(n₂) = τ(n₁) + 1` and there exists `x ≤ J` such that
`⌈f_{g, τ(n₁)}(s(n₁), x)⌉_{𝒮_g} = s(n₂)`. -/
@[expose] def FireArcAdj {T J : ℕ} (spec : FireSpec T J) (n₁ n₂ : FireNode spec) : Prop :=
  n₂.time = n₁.time + 1 ∧
    ∃ x : ℕ, x ≤ J ∧
      ceilState spec.states spec.states_nonempty (spec.transition n₁.time n₁.state x) = n₂.state

/-- Time-state digraph `(𝒩_g, ℬ_g)` for fire `spec`. -/
@[expose] def fireDigraph {T J : ℕ} (spec : FireSpec T J) : Digraph (FireNode spec) where
  Adj := FireArcAdj spec

/-- Minimum number of crews `x_a` required to traverse arc `a = (n₁, n₂) ∈ ℬ_g`. -/
noncomputable def fireArcReqCrews {T J : ℕ} {spec : FireSpec T J}
    {n₁ n₂ : FireNode spec} (h : (fireDigraph spec).Adj n₁ n₂) : ℕ := by
  classical
  exact Nat.find h.2

/-- Specification of `fireArcReqCrews`: `x_a ≤ J`, it achieves `n₂.state`, and it is minimal. -/
theorem fireArcReqCrews_spec {T J : ℕ} {spec : FireSpec T J}
    {n₁ n₂ : FireNode spec} (h : (fireDigraph spec).Adj n₁ n₂) :
    fireArcReqCrews h ≤ J ∧
      ceilState spec.states spec.states_nonempty
        (spec.transition n₁.time n₁.state (fireArcReqCrews h)) = n₂.state ∧
      ∀ x : ℕ,
        ceilState spec.states spec.states_nonempty (spec.transition n₁.time n₁.state x) =
          n₂.state →
        fireArcReqCrews h ≤ x := by
  classical
  have hspec := Nat.find_spec h.2
  refine ⟨hspec.1, hspec.2, fun x hx ↦ ?_⟩
  by_cases hxJ : x ≤ J
  · exact Nat.find_min' h.2 ⟨hxJ, hx⟩
  · exact hspec.1.trans (by omega)

/-- Cost `d_a` of traversing arc `a = (n₁, n₂) ∈ ℬ_g`:
`d_{g, t}(s₁, x_a)` if `t < T`, and `d_{g, T}(s₁, x_a) + h_g(s₂)` if `t = T`. -/
noncomputable def fireArcCost {T J : ℕ} {spec : FireSpec T J}
    {n₁ n₂ : FireNode spec} (h : (fireDigraph spec).Adj n₁ n₂) : ℝ :=
  spec.stageCost n₁.time n₁.state (fireArcReqCrews h) +
    if n₁.time = T then spec.terminalCost n₂.state else 0

/-- Definitional formula for `fireArcCost`. -/
theorem fireArcCost_def {T J : ℕ} {spec : FireSpec T J}
    {n₁ n₂ : FireNode spec} (h : (fireDigraph spec).Adj n₁ n₂) :
    fireArcCost h = spec.stageCost n₁.time n₁.state (fireArcReqCrews h) +
      if n₁.time = T then spec.terminalCost n₂.state else 0 := by rfl

/-- Every arc in `fireDigraph spec` goes strictly forward in time: `τ(n₁) < τ(n₂)`. -/
theorem fireDigraph_time_lt {T J : ℕ} {spec : FireSpec T J}
    {n₁ n₂ : FireNode spec} (h : (fireDigraph spec).Adj n₁ n₂) : n₁.time < n₂.time := by
  have := h.1; omega

/-- Along any walk in `fireDigraph spec`, start timestamp is at most target timestamp. -/
theorem fireWalk_time_le {T J : ℕ} {spec : FireSpec T J}
    {n₁ n₂ : FireNode spec} (p : ArrowWalk (fireDigraph spec).AdjHom n₁ n₂) :
    n₁.time ≤ n₂.time := by
  induction p with
  | nil => exact le_rfl
  | @cons _ _ _ e ih => exact ih.trans (fireDigraph_time_lt e.down).le

/-- Feasible fire suppression plan `q ∈ 𝒬_g`: a directed walk in `fireDigraph spec` starting at
`(s_g^1, 1)` (`FireNode.start`) and ending at a sink node with timestamp `T + 1`. -/
@[ext]
structure FirePlan {T J : ℕ} (spec : FireSpec T J) where
  /-- Terminal sink node at timestamp `T + 1`. -/
  target : FireNode spec
  /-- Terminal node timestamp equals `T + 1`. -/
  target_time : target.time = T + 1
  /-- Directed walk along `fireDigraph spec` from `start` to `target`. -/
  walk : ArrowWalk (fireDigraph spec).AdjHom .start target

namespace FirePlan

variable {T J : ℕ} {spec : FireSpec T J}

private theorem walk_vertices_length_le {n₁ n₂ : FireNode spec}
    (p : ArrowWalk (fireDigraph spec).AdjHom n₁ n₂) :
    n₁.time + p.vertices.length ≤ n₂.time + 1 := by
  induction p with
  | nil => simp
  | @cons _ _ p e ih =>
    have := fireDigraph_time_lt e.down; rw [ArrowWalk.vertices_cons, List.length_concat]; omega

/-- Every fire plan visits at most `T + 1` vertices. -/
theorem vertices_length_le (q : FirePlan spec) : q.walk.vertices.length ≤ T + 1 := by
  have hlen := walk_vertices_length_le q.walk
  rw [FireNode.time_start, q.target_time] at hlen; omega

end FirePlan

/-- Finite-type instance on `FirePlan spec` via vertex sequences of length at most `T + 1`. -/
noncomputable scoped instance instFintypeFirePlan {T J : ℕ} (spec : FireSpec T J) :
    Fintype (FirePlan spec) := by
  refine Fintype.ofInjective
    (fun (q : FirePlan spec) (i : Fin (T + 1)) ↦ q.walk.vertices[i.val]?) fun q₁ q₂ h ↦ ?_
  have hverts : q₁.walk.vertices = q₂.walk.vertices := List.ext_getElem? fun n ↦ by
    by_cases hn : n < T + 1
    · exact congrFun h ⟨n, hn⟩
    · rw [List.getElem?_eq_none ((FirePlan.vertices_length_le q₁).trans (by omega)),
        List.getElem?_eq_none ((FirePlan.vertices_length_le q₂).trans (by omega))]
  have htarg : q₁.target = q₂.target := by
    have h1 := q₁.walk.vertices_getLast?; have h2 := q₂.walk.vertices_getLast?
    rw [hverts, h2] at h1; exact Option.some.inj h1.symm
  rcases q₁ with ⟨t₁, ht₁, w₁⟩; rcases q₂ with ⟨t₂, ht₂, w₂⟩
  subst htarg; congr 1; exact ArrowWalk.vertices_injective hverts

/-- Number of crews `B_{qt}` required by suppression plan `q ∈ 𝒬_g` at time `t ∈ 𝒯`. -/
noncomputable def fireDemand {T J : ℕ} {spec : FireSpec T J}
    (q : FirePlan spec) (t : ℕ) : ℕ :=
  ((q.walk.arrows.filter (fun a ↦ a.1.time = t)).map
    (fun a ↦ fireArcReqCrews a.2.2.down)).sum

/-- Definitional formula for `fireDemand`. -/
theorem fireDemand_def {T J : ℕ} {spec : FireSpec T J} (q : FirePlan spec) (t : ℕ) :
    fireDemand q t = ((q.walk.arrows.filter (fun a ↦ a.1.time = t)).map
      (fun a ↦ fireArcReqCrews a.2.2.down)).sum := by rfl

private theorem fireWalk_mem_arrows_target_le {T J : ℕ} {spec : FireSpec T J}
    {n₁ n₂ : FireNode spec} {p : ArrowWalk (fireDigraph spec).AdjHom n₁ n₂}
    {a : Σ u v, (fireDigraph spec).AdjHom u v} (ha : a ∈ p.arrows) :
    a.2.1.time ≤ n₂.time := by
  obtain ⟨_, p₂, _⟩ := ArrowWalk.exists_eq_comp_cons_comp_of_mem_arrows ha
  exact fireWalk_time_le p₂

private theorem fireWalk_arrows_unique_time {T J : ℕ} {spec : FireSpec T J}
    {n₁ n₂ : FireNode spec} (p : ArrowWalk (fireDigraph spec).AdjHom n₁ n₂)
    {a₁ a₂ : Σ u v, (fireDigraph spec).AdjHom u v}
    (ha₁ : a₁ ∈ p.arrows) (ha₂ : a₂ ∈ p.arrows) (ht : a₁.1.time = a₂.1.time) : a₁ = a₂ := by
  induction p with
  | nil => simp at ha₁
  | @cons y z p e ih =>
    rw [ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton] at ha₁ ha₂
    rcases ha₁ with ha₁ | rfl <;> rcases ha₂ with ha₂ | rfl
    · exact ih ha₁ ha₂
    · have := fireWalk_mem_arrows_target_le ha₁; have := fireDigraph_time_lt a₁.2.2.down
      change a₁.1.time = y.time at ht; omega
    · have := fireWalk_mem_arrows_target_le ha₂; have := fireDigraph_time_lt a₂.2.2.down
      change y.time = a₂.1.time at ht; omega
    · rfl

private theorem fireWalk_arrows_nodup {T J : ℕ} {spec : FireSpec T J}
    {n₁ n₂ : FireNode spec} (p : ArrowWalk (fireDigraph spec).AdjHom n₁ n₂) : p.arrows.Nodup := by
  induction p with
  | nil => simp
  | @cons y z p e ih =>
    rw [ArrowWalk.arrows_cons, List.nodup_append]
    refine ⟨ih, List.nodup_singleton _, fun a ha b hb hab ↦ ?_⟩
    rw [List.mem_singleton] at hb; subst hb
    have := fireWalk_mem_arrows_target_le ha; have := fireDigraph_time_lt a.2.2.down
    have htime : a.1.time = y.time := by rw [hab]
    omega

/-- If `a ∈ q.walk.arrows` departs at `t`, then `fireDemand q t = fireArcReqCrews a.2.2.down`. -/
theorem fireDemand_eq_of_mem_arrows {T J : ℕ} {spec : FireSpec T J}
    (q : FirePlan spec) {a : Σ u v, (fireDigraph spec).AdjHom u v} {t : ℕ}
    (ha : a ∈ q.walk.arrows) (ht : a.1.time = t) :
    fireDemand q t = fireArcReqCrews a.2.2.down := by
  classical
  rw [fireDemand_def]
  have hnodup : q.walk.arrows.Nodup := fireWalk_arrows_nodup q.walk
  have ha_filt : a ∈ q.walk.arrows.filter (fun x ↦ x.1.time = t) :=
    List.mem_filter.mpr ⟨ha, decide_eq_true ht⟩
  have huniq : ∀ x ∈ q.walk.arrows.filter (fun x ↦ x.1.time = t), x = a := by
    intro x hx
    rw [List.mem_filter, decide_eq_true_eq] at hx
    exact fireWalk_arrows_unique_time q.walk hx.1 ha (hx.2.trans ht.symm)
  have hfilt : q.walk.arrows.filter (fun x ↦ x.1.time = t) = [a] := by
    cases h : q.walk.arrows.filter (fun x ↦ x.1.time = t) with
    | nil => exact absurd ha_filt (by simp [h])
    | cons x xs =>
      have hxa : x = a := huniq x (h ▸ List.mem_cons_self)
      have hxs : xs = [] := by
        by_contra hne
        obtain ⟨y, ys, rfl⟩ := List.exists_cons_of_ne_nil hne
        have hya : y = a := huniq y (h ▸ List.mem_cons_of_mem _ List.mem_cons_self)
        have hnd := h ▸ (hnodup.filter _)
        rw [List.nodup_cons, hxa, hya] at hnd
        exact hnd.1 List.mem_cons_self
      rw [hxa, hxs]
  simp [hfilt]

/-- Maximum arc crew requirement `max_{a ∈ ℬ_g^t} x_a` at time `t` (with default `0` if empty). -/
noncomputable def maxArcReq {T J : ℕ} (spec : FireSpec T J) (t : ℕ) : ℕ := by
  classical
  exact (Finset.univ : Finset (Σ u v : FireNode spec, PLift ((fireDigraph spec).Adj u v))).sup
    (fun a ↦ if a.1.time = t then fireArcReqCrews a.2.2.down else 0)

private theorem fireDemand_eq_zero_of_not_mem {T J : ℕ} {spec : FireSpec T J}
    (q : FirePlan spec) (t : ℕ) (hex : ¬∃ a ∈ q.walk.arrows, a.1.time = t) :
    fireDemand q t = 0 := by
  push Not at hex
  have hfilt : q.walk.arrows.filter (fun a ↦ a.1.time = t) = [] :=
    List.filter_eq_nil_iff.mpr fun a ha ↦ by simpa using hex a ha
  rw [fireDemand_def, hfilt]
  simp

/-- Maximum-arc crew bound: `B_{qt} ≤ max_{a ∈ ℬ_g^t} x_a` for every fire plan `q` and time `t`. -/
theorem fireDemand_le_maxArcReq {T J : ℕ} {spec : FireSpec T J}
    (q : FirePlan spec) (t : ℕ) :
    fireDemand q t ≤ maxArcReq spec t := by
  classical
  by_cases hex : ∃ a ∈ q.walk.arrows, a.1.time = t
  · obtain ⟨a, ha, ht⟩ := hex
    rw [fireDemand_eq_of_mem_arrows q ha ht, maxArcReq]
    let elem : Σ u v : FireNode spec, PLift ((fireDigraph spec).Adj u v) :=
      ⟨a.1, a.2.1, ⟨a.2.2.down⟩⟩
    have hle := Finset.le_sup
      (f := fun x : Σ u v : FireNode spec, PLift ((fireDigraph spec).Adj u v) ↦
        if x.1.time = t then fireArcReqCrews x.2.2.down else 0)
      (Finset.mem_univ elem)
    simpa [elem, ht] using hle
  · rw [fireDemand_eq_zero_of_not_mem q t hex]
    exact Nat.zero_le _

/-- Fire-plan crew demand lies in `{0, ..., max_{a ∈ ℬ_g^t} x_a}`. -/
theorem fireDemand_mem_Icc_maxArcReq {T J : ℕ} {spec : FireSpec T J}
    (q : FirePlan spec) (t : ℕ) :
    fireDemand q t ∈ Finset.Icc 0 (maxArcReq spec t) :=
  Finset.mem_Icc.mpr ⟨Nat.zero_le _, fireDemand_le_maxArcReq q t⟩

/-- Global crew-budget bound: `B_{qt} ≤ J` for every fire plan `q ∈ 𝒬_g` and time `t`. -/
theorem fireDemand_le {T J : ℕ} {spec : FireSpec T J} (q : FirePlan spec) (t : ℕ) :
    fireDemand q t ≤ J := by
  by_cases hex : ∃ a ∈ q.walk.arrows, a.1.time = t
  · obtain ⟨a, ha, ht⟩ := hex
    rw [fireDemand_eq_of_mem_arrows q ha ht]
    exact (fireArcReqCrews_spec a.2.2.down).1
  · rw [fireDemand_eq_zero_of_not_mem q t hex]
    exact Nat.zero_le _

/-- Cost `d_q = ∑_{a ∈ ℬ_g^q} d_a` of a fire suppression plan `q ∈ 𝒬_g`. -/
noncomputable def firePlanCost {T J : ℕ} {spec : FireSpec T J} (q : FirePlan spec) : ℝ :=
  (q.walk.arrows.map (fun a ↦ fireArcCost a.2.2.down)).sum

/-- Definitional formula for `firePlanCost`. -/
theorem firePlanCost_def {T J : ℕ} {spec : FireSpec T J} (q : FirePlan spec) :
    firePlanCost q = (q.walk.arrows.map (fun a ↦ fireArcCost a.2.2.down)).sum := by rfl

private noncomputable def benchFireSpec : FireSpec 2 2 where
  states := {0, 1, 3}
  states_nonempty := ⟨3, by simp⟩
  initState := 3
  initState_mem := by simp
  transition := fun _ s x ↦ s - (x : ℝ)
  stageCost := fun _ s x ↦ s + (x : ℝ)
  terminalCost := fun s ↦ 2 * s

private theorem ceilState_eq_of_mem {S : Finset ℝ} (hS : S.Nonempty) {σ : ℝ} (hσ : σ ∈ S) :
    ceilState S hS σ = σ :=
  le_antisymm (ceilState_le_of_mem hS hσ le_rfl)
    (le_ceilState_of_le_max hS (Finset.le_max' S σ hσ))

private theorem benchFire_ceil_ge {y : ℝ} (hy : y ≤ 3) :
    y ≤ ceilState benchFireSpec.states benchFireSpec.states_nonempty y :=
  le_ceilState_of_le_max benchFireSpec.states_nonempty
    (hy.trans (Finset.le_max' benchFireSpec.states 3 (by simp [benchFireSpec])))

/-- Benchmark instantiation of `FireSpec`, `FireNode`, `FirePlan`, and `fireDemand` on a
two-period, two-crew wildfire suppression model (`B_{q,1} = 2`, `B_{q,2} = 1`). -/
theorem exists_benchmarkFirePlan :
    ∃ (spec : FireSpec 2 2) (q : FirePlan spec),
      fireDemand q 1 = 2 ∧ fireDemand q 2 = 1 := by
  let s₁ : {s : ℝ // s ∈ benchFireSpec.states} := ⟨1, by simp [benchFireSpec]⟩
  let s₀ : {s : ℝ // s ∈ benchFireSpec.states} := ⟨0, by simp [benchFireSpec]⟩
  let st : FireNode benchFireSpec := .start
  let m₁ : FireNode benchFireSpec := .later s₁ ⟨0, by omega⟩
  let m₂ : FireNode benchFireSpec := .later s₀ ⟨1, by omega⟩
  have h1 : ceilState benchFireSpec.states benchFireSpec.states_nonempty
      (benchFireSpec.transition st.time st.state 2) = m₁.state :=
    (show benchFireSpec.transition st.time st.state 2 = 1 by simp [st, benchFireSpec]; norm_num) ▸
      ceilState_eq_of_mem benchFireSpec.states_nonempty s₁.prop
  have h2 : ceilState benchFireSpec.states benchFireSpec.states_nonempty
      (benchFireSpec.transition m₁.time m₁.state 1) = m₂.state :=
    (show benchFireSpec.transition m₁.time m₁.state 1 = 0 by simp [benchFireSpec, m₁, s₁]) ▸
      ceilState_eq_of_mem benchFireSpec.states_nonempty s₀.prop
  have a₁ : (fireDigraph benchFireSpec).Adj st m₁ := ⟨by simp [st, m₁], 2, le_rfl, h1⟩
  have a₂ : (fireDigraph benchFireSpec).Adj m₁ m₂ := ⟨by simp [m₁, m₂], 1, by omega, h2⟩
  let q : FirePlan benchFireSpec := ⟨m₂, by simp [m₂], ((ArrowWalk.nil st).cons ⟨a₁⟩).cons ⟨a₂⟩⟩
  refine ⟨benchFireSpec, q, ?_, ?_⟩
  · have ha₁ : (⟨st, m₁, ⟨a₁⟩⟩ : Σ u v, (fireDigraph benchFireSpec).AdjHom u v) ∈ q.walk.arrows :=
      by simp [q]
    rw [fireDemand_eq_of_mem_arrows q ha₁ (by simp [st])]
    have hsp := fireArcReqCrews_spec a₁; have hle2 : fireArcReqCrews a₁ ≤ 2 := hsp.2.2 2 h1
    by_contra hne
    have hle1 : (fireArcReqCrews a₁ : ℝ) ≤ 1 := by
      exact_mod_cast Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hle2 hne)
    have hge := benchFire_ceil_ge (y := benchFireSpec.transition st.time st.state
      (fireArcReqCrews a₁)) (by simp only [benchFireSpec, st, FireNode.state_start]; linarith)
    have heq := hsp.2.1; generalize fireArcReqCrews a₁ = k at hle1 hge heq
    simp only [benchFireSpec, st, m₁, s₁, FireNode.state_start, FireNode.state_later] at heq hge
    linarith
  · have ha₂ : (⟨m₁, m₂, ⟨a₂⟩⟩ : Σ u v, (fireDigraph benchFireSpec).AdjHom u v) ∈ q.walk.arrows :=
      by simp [q]
    rw [fireDemand_eq_of_mem_arrows q ha₂ (by simp [m₁])]
    have hsp := fireArcReqCrews_spec a₂; have hle1 : fireArcReqCrews a₂ ≤ 1 := hsp.2.2 1 h2
    by_contra hne
    have h0 : fireArcReqCrews a₂ = 0 := by omega
    have heq := hsp.2.1; rw [h0] at heq
    have h1eq : ceilState {0, 1, 3} benchFireSpec.states_nonempty 1 = 1 :=
      ceilState_eq_of_mem benchFireSpec.states_nonempty s₁.prop
    simp only [benchFireSpec, m₁, m₂, s₁, s₀, FireNode.state_later, Nat.cast_zero, sub_zero] at heq
    rw [h1eq] at heq; norm_num at heq

end Papers.arxiv_2605_04510
