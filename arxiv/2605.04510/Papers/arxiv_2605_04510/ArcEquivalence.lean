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
public import TauCeti.Combinatorics.Network.Acyclic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Polynomial Arc-Based Formulation and LP/IP Equivalence

This module formalizes the polynomial-size arc-based wildfire suppression formulation on
time-expanded crew and fire networks and proves its exact linear relaxation and integer
programming equivalence with the path-based two-sided set partitioning formulation under
standard Lean axioms:

1. **Polynomial arc-based formulation**:
   - Working-arc crew supply `crewArcWorkingFlow` and fire-arc crew demand `fireArcCrewDemand`
     on `TauCeti.Assignment` flows over `crewDigraph` and `fireDigraph`.
   - Arc-based objective `arcObj`, LP relaxation feasibility `IsArcLPFeasible`, `{0, 1}` IP
     feasibility `IsArcIPFeasible`, and optimal values `arcLPVal` and `arcIPVal`.
2. **Forward and backward equivalence maps**:
   - Forward aggregation maps `arcOfCrewRouteLP` and `arcOfFirePlanLP` preserving crew supply,
     fire demand, LP/IP feasibility, and exact objective value (`arcObj_of_setPartition`).
   - Acyclicity of all flows on `crewDigraph` and `fireDigraph` (`crewDigraph_isAcyclic`,
     `fireDigraph_isAcyclic`) and backward path-decomposition maps via
     `TauCeti.nonempty_pathCycleDecomposition` and `TauCeti.exists_pathCycleDecomposition` over
     `AddSubgroup.zmultiples (1 : ℝ)`.
   - Exact LP/IP feasibility equivalence (`exists_setPartitionLP_iff_exists_arcLP`,
     `exists_setPartitionIP_iff_exists_arcIP`) and optimal value equality
     (`setPartitionLPVal_eq_arcLPVal`, `setPartitionIPVal_eq_arcIPVal`) for `1 ≤ T`, plus a
     concrete non-degenerate benchmark instantiation (`exists_benchmarkSetPartitionIP_and_arcIP`).

## Main declarations

- `Papers.arxiv_2605_04510.crewArcWorkingFlow`, `Papers.arxiv_2605_04510.fireArcCrewDemand`
- `Papers.arxiv_2605_04510.arcObj`, `Papers.arxiv_2605_04510.IsArcLPFeasible`,
  `Papers.arxiv_2605_04510.IsArcIPFeasible`, `Papers.arxiv_2605_04510.arcLPVal`,
  `Papers.arxiv_2605_04510.arcIPVal`
- `Papers.arxiv_2605_04510.arcOfCrewRouteLP`, `Papers.arxiv_2605_04510.arcOfFirePlanLP`,
  `Papers.arxiv_2605_04510.arcObj_of_setPartition`,
  `Papers.arxiv_2605_04510.isArcLPFeasible_of_setPartitionLP`,
  `Papers.arxiv_2605_04510.isArcIPFeasible_of_setPartitionIP`
- `Papers.arxiv_2605_04510.crewDigraph_isAcyclic`,
  `Papers.arxiv_2605_04510.fireDigraph_isAcyclic`,
  `Papers.arxiv_2605_04510.exists_setPartitionLP_of_arcLP`,
  `Papers.arxiv_2605_04510.exists_setPartitionIP_of_arcIP`
- `Papers.arxiv_2605_04510.exists_setPartitionLP_iff_exists_arcLP`,
  `Papers.arxiv_2605_04510.exists_setPartitionIP_iff_exists_arcIP`,
  `Papers.arxiv_2605_04510.setPartitionLPVal_eq_arcLPVal`,
  `Papers.arxiv_2605_04510.setPartitionIPVal_eq_arcIPVal`,
  `Papers.arxiv_2605_04510.exists_benchmarkSetPartitionIP_and_arcIP`

## Source correspondence

Corresponds to Appendix A.3 (Problem `(EC.1)`, `(EC.1a)–(EC.1h)`, `Proposition EC.1`) and
Section 4.3 (Problem `(1)`, `(1a)–(1f)`) of `main.tex` (`arXiv:2605.04510v1`).

## Formalization notes

Both `crewDigraph` and `fireDigraph` use uniform `1`-based node timestamps in `{1, ..., T + 1}`
(matching Section 4.1–4.2 and Appendix A.1 `Table EC.1`):
Appendix A.3's `0`-based intermediate condition `0 < τ(n) < T` corresponds to `1 < τ(n) < T + 1`
(`excessAt _ n = 0`), and its start-node constraint written with `δ^-(start)` corresponds to unit
outgoing flow `arrowSum _ {.start} Finset.univ = 1` on `δ^+(start)` (since all network arcs
strictly increase timestamp and `.start` has no incoming arcs).
-/

public section

namespace Papers.arxiv_2605_04510

open Finset TauCeti

/-- Finite-type instance on crew network arrows between any two crew nodes. -/
noncomputable scoped instance instFintypeCrewAdjHom {T : ℕ} {G : Type*} (spec : CrewSpec T G)
    (n₁ n₂ : CrewNode spec) : Fintype ((crewDigraph spec).AdjHom n₁ n₂) := by
  classical infer_instance

/-- Finite-type instance on fire network arrows between any two fire nodes. -/
noncomputable scoped instance instFintypeFireAdjHom {T J : ℕ} (spec : FireSpec T J)
    (n₁ n₂ : FireNode spec) : Fintype ((fireDigraph spec).AdjHom n₁ n₂) := by
  classical infer_instance

/-! ### 1. Polynomial Arc-Based Formulation -/

/-- Total crew flow on arcs working on fire `g` at time `t` under arc assignment `z`. -/
noncomputable def crewArcWorkingFlow {T : ℕ} {G : Type*} (spec : CrewSpec T G)
    (z : Assignment (crewDigraph spec).AdjHom ℝ) (g : G) (t : ℕ) : ℝ := by
  classical
  exact ∑ n₁ : CrewNode spec, ∑ n₂ : CrewNode spec, ∑ e : (crewDigraph spec).AdjHom n₁ n₂,
    if IsCrewWorkingArc spec n₁ n₂ g t then z e else 0

/-- Definitional formula for `crewArcWorkingFlow`. -/
theorem crewArcWorkingFlow_def {T : ℕ} {G : Type*} (spec : CrewSpec T G)
    (z : Assignment (crewDigraph spec).AdjHom ℝ) (g : G) (t : ℕ) :
    crewArcWorkingFlow spec z g t = by
      classical
      exact ∑ n₁ : CrewNode spec, ∑ n₂ : CrewNode spec, ∑ e : (crewDigraph spec).AdjHom n₁ n₂,
        if IsCrewWorkingArc spec n₁ n₂ g t then z e else 0 := by rfl

/-- Total crew demand induced at time `t` by fire arc assignment `y`. -/
noncomputable def fireArcCrewDemand {T J : ℕ} (spec : FireSpec T J)
    (y : Assignment (fireDigraph spec).AdjHom ℝ) (t : ℕ) : ℝ := by
  classical
  exact ∑ n₁ : FireNode spec, ∑ n₂ : FireNode spec, ∑ e : (fireDigraph spec).AdjHom n₁ n₂,
    if n₁.time = t ∧ 0 < fireArcReqCrews e.down then (fireArcReqCrews e.down : ℝ) * y e else 0

/-- Definitional formula for `fireArcCrewDemand`. -/
theorem fireArcCrewDemand_def {T J : ℕ} (spec : FireSpec T J)
    (y : Assignment (fireDigraph spec).AdjHom ℝ) (t : ℕ) :
    fireArcCrewDemand spec y t = by
      classical
      exact ∑ n₁ : FireNode spec, ∑ n₂ : FireNode spec, ∑ e : (fireDigraph spec).AdjHom n₁ n₂,
        if n₁.time = t ∧ 0 < fireArcReqCrews e.down then
          (fireArcReqCrews e.down : ℝ) * y e else 0 := by rfl

/-- Objective value of the polynomial arc-based formulation across all crew and fire network
arcs. -/
noncomputable def arcObj {T J : ℕ} {G : Type*} [Fintype G]
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J)
    (z : ∀ j : Fin J, Assignment (crewDigraph (crews j)).AdjHom ℝ)
    (y : ∀ g : G, Assignment (fireDigraph (fires g)).AdjHom ℝ) : ℝ :=
  (∑ j : Fin J, ∑ n₁ : CrewNode (crews j), ∑ n₂ : CrewNode (crews j),
    ∑ e : (crewDigraph (crews j)).AdjHom n₁ n₂, crewArcCost (crews j) e.down * z j e) +
  (∑ g : G, ∑ n₁ : FireNode (fires g), ∑ n₂ : FireNode (fires g),
    ∑ e : (fireDigraph (fires g)).AdjHom n₁ n₂, fireArcCost e.down * y g e)

/-- Definitional formula for `arcObj`. -/
theorem arcObj_def {T J : ℕ} {G : Type*} [Fintype G]
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J)
    (z : ∀ j : Fin J, Assignment (crewDigraph (crews j)).AdjHom ℝ)
    (y : ∀ g : G, Assignment (fireDigraph (fires g)).AdjHom ℝ) :
    arcObj crews fires z y =
      (∑ j : Fin J, ∑ n₁ : CrewNode (crews j), ∑ n₂ : CrewNode (crews j),
        ∑ e : (crewDigraph (crews j)).AdjHom n₁ n₂, crewArcCost (crews j) e.down * z j e) +
      (∑ g : G, ∑ n₁ : FireNode (fires g), ∑ n₂ : FireNode (fires g),
        ∑ e : (fireDigraph (fires g)).AdjHom n₁ n₂, fireArcCost e.down * y g e) := by rfl

/-- Linear relaxation feasibility for the polynomial arc-based formulation, enforcing flow
conservation at intermediate timestamps `1 < τ(n) < T + 1`, unit outgoing flow from `.start`,
fire-crew linking across `t ∈ {1, ..., T}`, and nonnegativity `z ≥ 0`, `y ≥ 0`. -/
def IsArcLPFeasible {T J : ℕ} {G : Type*}
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J)
    (z : ∀ j : Fin J, Assignment (crewDigraph (crews j)).AdjHom ℝ)
    (y : ∀ g : G, Assignment (fireDigraph (fires g)).AdjHom ℝ) : Prop :=
  (∀ j : Fin J, ∀ n : CrewNode (crews j), 1 < n.time → n.time < T + 1 → excessAt (z j) n = 0) ∧
  (∀ j : Fin J, arrowSum (z j) {.start} Finset.univ = 1) ∧
  (∀ g : G, ∀ n : FireNode (fires g), 1 < n.time → n.time < T + 1 → excessAt (y g) n = 0) ∧
  (∀ g : G, arrowSum (y g) {.start} Finset.univ = 1) ∧
  (∀ g : G, ∀ t : ℕ, 1 ≤ t → t ≤ T →
    fireArcCrewDemand (fires g) (y g) t ≤ ∑ j : Fin J, crewArcWorkingFlow (crews j) (z j) g t) ∧
  (∀ j : Fin J, 0 ≤ z j) ∧ (∀ g : G, 0 ≤ y g)

/-- Definitional characterization of `IsArcLPFeasible`. -/
theorem isArcLPFeasible_def {T J : ℕ} {G : Type*}
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J)
    (z : ∀ j : Fin J, Assignment (crewDigraph (crews j)).AdjHom ℝ)
    (y : ∀ g : G, Assignment (fireDigraph (fires g)).AdjHom ℝ) :
    IsArcLPFeasible crews fires z y ↔
      (∀ j : Fin J, ∀ n : CrewNode (crews j), 1 < n.time → n.time < T + 1 →
        excessAt (z j) n = 0) ∧
      (∀ j : Fin J, arrowSum (z j) {.start} Finset.univ = 1) ∧
      (∀ g : G, ∀ n : FireNode (fires g), 1 < n.time → n.time < T + 1 → excessAt (y g) n = 0) ∧
      (∀ g : G, arrowSum (y g) {.start} Finset.univ = 1) ∧
      (∀ g : G, ∀ t : ℕ, 1 ≤ t → t ≤ T → fireArcCrewDemand (fires g) (y g) t ≤
        ∑ j : Fin J, crewArcWorkingFlow (crews j) (z j) g t) ∧
      (∀ j : Fin J, 0 ≤ z j) ∧ (∀ g : G, 0 ≤ y g) := by exact Iff.rfl

/-- Integer programming feasibility for the polynomial arc-based formulation. -/
def IsArcIPFeasible {T J : ℕ} {G : Type*}
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J)
    (z : ∀ j : Fin J, Assignment (crewDigraph (crews j)).AdjHom ℝ)
    (y : ∀ g : G, Assignment (fireDigraph (fires g)).AdjHom ℝ) : Prop :=
  IsArcLPFeasible crews fires z y ∧
  (∀ (j : Fin J) (n₁ n₂ : CrewNode (crews j)) (e : (crewDigraph (crews j)).AdjHom n₁ n₂),
    z j e = 0 ∨ z j e = 1) ∧
  (∀ (g : G) (n₁ n₂ : FireNode (fires g)) (e : (fireDigraph (fires g)).AdjHom n₁ n₂),
    y g e = 0 ∨ y g e = 1)

/-- Definitional characterization of `IsArcIPFeasible`. -/
theorem isArcIPFeasible_def {T J : ℕ} {G : Type*}
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J)
    (z : ∀ j : Fin J, Assignment (crewDigraph (crews j)).AdjHom ℝ)
    (y : ∀ g : G, Assignment (fireDigraph (fires g)).AdjHom ℝ) :
    IsArcIPFeasible crews fires z y ↔
      IsArcLPFeasible crews fires z y ∧
      (∀ (j : Fin J) (n₁ n₂ : CrewNode (crews j)) (e : (crewDigraph (crews j)).AdjHom n₁ n₂),
        z j e = 0 ∨ z j e = 1) ∧
      (∀ (g : G) (n₁ n₂ : FireNode (fires g)) (e : (fireDigraph (fires g)).AdjHom n₁ n₂),
        y g e = 0 ∨ y g e = 1) := by exact Iff.rfl

/-- Every integer-feasible solution to the arc-based formulation is LP-feasible. -/
theorem isArcLPFeasible_of_IP {T J : ℕ} {G : Type*}
    {crews : Fin J → CrewSpec T G} {fires : G → FireSpec T J}
    {z : ∀ j : Fin J, Assignment (crewDigraph (crews j)).AdjHom ℝ}
    {y : ∀ g : G, Assignment (fireDigraph (fires g)).AdjHom ℝ}
    (h : IsArcIPFeasible crews fires z y) : IsArcLPFeasible crews fires z y := h.1

/-- Optimal objective value of the polynomial arc-based LP relaxation. -/
noncomputable def arcLPVal {T J : ℕ} {G : Type*} [Fintype G]
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J) : ℝ :=
  sInf {v : ℝ | ∃ z y, IsArcLPFeasible crews fires z y ∧ arcObj crews fires z y = v}

/-- Definitional formula for `arcLPVal`. -/
theorem arcLPVal_def {T J : ℕ} {G : Type*} [Fintype G]
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J) :
    arcLPVal crews fires =
      sInf {v : ℝ | ∃ z y, IsArcLPFeasible crews fires z y ∧ arcObj crews fires z y = v} := by rfl

/-- Optimal objective value of the polynomial arc-based integer program. -/
noncomputable def arcIPVal {T J : ℕ} {G : Type*} [Fintype G]
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J) : ℝ :=
  sInf {v : ℝ | ∃ z y, IsArcIPFeasible crews fires z y ∧ arcObj crews fires z y = v}

/-- Definitional formula for `arcIPVal`. -/
theorem arcIPVal_def {T J : ℕ} {G : Type*} [Fintype G]
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J) :
    arcIPVal crews fires =
      sInf {v : ℝ | ∃ z y, IsArcIPFeasible crews fires z y ∧ arcObj crews fires z y = v} := by rfl

/-! ### 2. Forward Maps from Set Partitioning to Arc Flows -/

/-- Map a crew-route weight vector `z : CrewRoute spec → ℝ` to an arc flow on
`crewDigraph spec`. -/
noncomputable def arcOfCrewRouteLP {T : ℕ} {G : Type*} {spec : CrewSpec T G}
    (z : CrewRoute spec → ℝ) : Assignment (crewDigraph spec).AdjHom ℝ :=
  ∑ p : CrewRoute spec, walkAssignment p.walk (z p)

/-- Definitional formula for `arcOfCrewRouteLP`. -/
theorem arcOfCrewRouteLP_def {T : ℕ} {G : Type*} {spec : CrewSpec T G} (z : CrewRoute spec → ℝ) :
    arcOfCrewRouteLP z = ∑ p : CrewRoute spec, walkAssignment p.walk (z p) := by rfl

/-- Map a fire-plan weight vector `y : FirePlan spec → ℝ` to an arc flow on
`fireDigraph spec`. -/
noncomputable def arcOfFirePlanLP {T J : ℕ} {spec : FireSpec T J}
    (y : FirePlan spec → ℝ) : Assignment (fireDigraph spec).AdjHom ℝ :=
  ∑ q : FirePlan spec, walkAssignment q.walk (y q)

/-- Definitional formula for `arcOfFirePlanLP`. -/
theorem arcOfFirePlanLP_def {T J : ℕ} {spec : FireSpec T J} (y : FirePlan spec → ℝ) :
    arcOfFirePlanLP y = ∑ q : FirePlan spec, walkAssignment q.walk (y q) := by rfl

private theorem sum_cost_mul_single {V : Type*} {Q : V → V → Type*}
    [Fintype V] [∀ x y, Fintype (Q x y)]
    (cost : ∀ ⦃x y : V⦄, Q x y → ℝ) {u v : V} (a : Q u v) (c : ℝ) :
    (∑ x : V, ∑ y : V, ∑ e : Q x y, cost e * Assignment.single a c e) = cost a * c := by
  classical
  have h : ∀ (x y : V) (e : Q x y),
      cost e * Assignment.single a c e = Assignment.single a (cost a * c) e := by
    intro x y e; rw [Assignment.single_apply, Assignment.single_apply]
    split_ifs with he
    · obtain ⟨rfl, rfl, rfl⟩ := he; rfl
    · ring
  simp_rw [h, TauCeti.sum_sum_single_out]; simp

private theorem sum_cost_mul_walkAssignment {V : Type*} {Q : V → V → Type*}
    [Fintype V] [∀ x y, Fintype (Q x y)]
    (cost : ∀ ⦃x y : V⦄, Q x y → ℝ) {s t : V} (w : ArrowWalk Q s t) (c : ℝ) :
    (∑ x : V, ∑ y : V, ∑ e : Q x y, cost e * walkAssignment w c e) =
      (w.arrows.map (fun a ↦ cost a.2.2)).sum * c := by
  induction w with
  | nil => simp
  | @cons y z w e ih =>
    simp only [walkAssignment_cons, Pi.add_apply, mul_add, Finset.sum_add_distrib, ih,
      sum_cost_mul_single, ArrowWalk.arrows_cons, List.map_append, List.map_cons,
      List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero, add_mul]

private theorem sum_cost_mul_sum_walkAssignment {V ι : Type*} {Q : V → V → Type*}
    [Fintype V] [∀ x y, Fintype (Q x y)] [Fintype ι]
    (cost : ∀ ⦃x y : V⦄, Q x y → ℝ) (s t : ι → V)
    (w : ∀ i : ι, ArrowWalk Q (s i) (t i)) (c : ι → ℝ) :
    (∑ x : V, ∑ y : V, ∑ e : Q x y, cost e * (∑ i : ι, walkAssignment (w i) (c i)) e) =
      ∑ i : ι, ((w i).arrows.map (fun a ↦ cost a.2.2)).sum * c i := by
  have key : ∀ S : Finset ι,
      (∑ x : V, ∑ y : V, ∑ e : Q x y, cost e * (∑ i ∈ S, walkAssignment (w i) (c i)) e) =
        ∑ i ∈ S, ((w i).arrows.map (fun a ↦ cost a.2.2)).sum * c i := by
    intro S
    induction S using Finset.cons_induction with
    | empty => simp
    | cons i S hi ih =>
      simp only [Finset.sum_cons hi, Pi.add_apply, mul_add, Finset.sum_add_distrib,
        sum_cost_mul_walkAssignment, ih]
  exact key Finset.univ

private theorem sum_ite_mul_sum_walkAssignment {V ι : Type*} {Q : V → V → Type*}
    [Fintype V] [∀ x y, Fintype (Q x y)] [Fintype ι]
    (P : ∀ ⦃x y : V⦄, Q x y → Prop) [∀ x y, DecidablePred (@P x y)]
    (cost : ∀ ⦃x y : V⦄, Q x y → ℝ) (s t : ι → V)
    (w : ∀ i : ι, ArrowWalk Q (s i) (t i)) (c : ι → ℝ) :
    (∑ x : V, ∑ y : V, ∑ e : Q x y,
      if P e then cost e * (∑ i : ι, walkAssignment (w i) (c i)) e else 0) =
      ∑ i : ι, ((w i).arrows.map (fun a ↦ if P a.2.2 then cost a.2.2 else 0)).sum * c i := by
  have h1 := sum_cost_mul_sum_walkAssignment (fun {x y} e ↦ if P e then cost e else 0) s t w c
  have h2 : (∑ x : V, ∑ y : V, ∑ e : Q x y,
      (if P e then cost e else 0) * (∑ i : ι, walkAssignment (w i) (c i)) e) =
      ∑ x : V, ∑ y : V, ∑ e : Q x y,
        if P e then cost e * (∑ i : ι, walkAssignment (w i) (c i)) e else 0 :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
  exact h2 ▸ h1

private theorem list_map_ite_nat_cast_eq_filter {α : Type*} (l : List α)
    (P : α → Prop) [DecidablePred P] (f : α → ℕ) :
    (l.map (fun a ↦ if P a then (f a : ℝ) else 0)).sum =
      (((l.filter (fun a ↦ decide (P a))).map f).sum : ℝ) := by
  induction l with
  | nil => simp
  | cons a l ih => by_cases ha : P a <;> simp [ha, ih]

private theorem list_filter_unique_eq_len_one {α : Type*} (l : List α) (hl : l.Nodup)
    (P : α → Prop) [DecidablePred P] (huniq : ∀ a ∈ l, ∀ b ∈ l, P a → P b → a = b) :
    (l.filter (fun a ↦ decide (P a))).length = if ∃ a ∈ l, P a then 1 else 0 := by
  classical
  split_ifs with hex
  · obtain ⟨a, ha, hPa⟩ := hex
    have hmem : a ∈ l.filter (fun x ↦ decide (P x)) :=
      List.mem_filter.mpr ⟨ha, decide_eq_true hPa⟩
    have hnd : (l.filter (fun x ↦ decide (P x))).Nodup := hl.filter _
    cases hfilt : l.filter (fun x ↦ decide (P x)) with
    | nil => rw [hfilt] at hmem; simp at hmem
    | cons x xs =>
      have hxa : x = a := by
        have hx := List.mem_filter.mp (hfilt ▸ List.mem_cons_self)
        exact huniq x hx.1 a ha (decide_eq_true_eq.mp hx.2) hPa
      have hxs : xs = [] := by
        by_contra hne; obtain ⟨y, ys, rfl⟩ := List.exists_cons_of_ne_nil hne
        have hy := List.mem_filter.mp (hfilt ▸ List.mem_cons_of_mem _ List.mem_cons_self)
        have hya : y = a := huniq y hy.1 a ha (decide_eq_true_eq.mp hy.2) hPa
        rw [hfilt, List.nodup_cons, hxa, hya] at hnd; exact hnd.1 List.mem_cons_self
      simp [hxs]
  · rw [List.filter_eq_nil_iff.mpr (fun a ha hPa ↦ hex ⟨a, ha, decide_eq_true_eq.mp hPa⟩)]; simp

/-- Under `arcOfCrewRouteLP z`, the working arc flow on fire `g` at time `t` equals the set
partitioning crew assignment sum `∑ p, (crewAssign p g t : ℝ) * z p`. -/
theorem crewArcWorkingFlow_arcOfCrewRouteLP {T : ℕ} {G : Type*} {spec : CrewSpec T G}
    (z : CrewRoute spec → ℝ) (g : G) (t : ℕ) :
    crewArcWorkingFlow spec (arcOfCrewRouteLP z) g t =
      ∑ p : CrewRoute spec, (crewAssign p g t : ℝ) * z p := by
  classical
  rw [crewArcWorkingFlow_def, arcOfCrewRouteLP_def]
  have h1 := sum_ite_mul_sum_walkAssignment
    (V := CrewNode spec) (Q := (crewDigraph spec).AdjHom)
    (fun {x y} _ ↦ IsCrewWorkingArc spec x y g t) (fun _ _ _ ↦ 1)
    (fun _ ↦ .start) (fun p ↦ p.target) (fun p ↦ p.walk) z
  simp only [one_mul] at h1; rw [h1]
  refine Finset.sum_congr rfl fun p _ ↦ ?_; congr 1
  have hmap := list_map_ite_nat_cast_eq_filter p.walk.arrows
    (fun a ↦ IsCrewWorkingArc spec a.1 a.2.1 g t) (fun _ ↦ 1)
  simp only [Nat.cast_one] at hmap; rw [hmap]
  simp only [List.map_const', List.sum_replicate, smul_eq_mul, mul_one]
  rw [list_filter_unique_eq_len_one p.walk.arrows (crewWalk_arrows_nodup p.walk)]
  · by_cases hex : ∃ a ∈ p.walk.arrows, IsCrewWorkingArc spec a.1 a.2.1 g t
    · simp [hex, crewAssign_eq_one_iff.mpr hex]
    · simp [hex, crewAssign_eq_zero_iff.mpr hex]
  · intro a₁ ha₁ a₂ ha₂ hw₁ hw₂
    rw [isCrewWorkingArc_iff] at hw₁ hw₂
    exact crewWalk_arrows_unique_time p.walk ha₁ ha₂ (hw₁.2.2.trans hw₂.2.2.symm)

/-- Under `arcOfFirePlanLP y`, the arc crew demand at time `t` equals the set partitioning fire
demand sum `∑ q, (fireDemand q t : ℝ) * y q`. -/
theorem fireArcCrewDemand_arcOfFirePlanLP {T J : ℕ} {spec : FireSpec T J}
    (y : FirePlan spec → ℝ) (t : ℕ) :
    fireArcCrewDemand spec (arcOfFirePlanLP y) t =
      ∑ q : FirePlan spec, (fireDemand q t : ℝ) * y q := by
  classical
  rw [fireArcCrewDemand_def, arcOfFirePlanLP_def, sum_ite_mul_sum_walkAssignment
    (V := FireNode spec) (Q := (fireDigraph spec).AdjHom)
    (fun {x _} e ↦ x.time = t ∧ 0 < fireArcReqCrews e.down)
    (fun {_ _} e ↦ (fireArcReqCrews e.down : ℝ))
    (fun _ ↦ .start) (fun q ↦ q.target) (fun q ↦ q.walk) y]
  refine Finset.sum_congr rfl fun q _ ↦ ?_; congr 1
  have hrew : (q.walk.arrows.map (fun a ↦
      if a.1.time = t ∧ 0 < fireArcReqCrews a.2.2.down then
        (fireArcReqCrews a.2.2.down : ℝ) else 0)) =
      q.walk.arrows.map (fun a ↦
        if a.1.time = t then (fireArcReqCrews a.2.2.down : ℝ) else 0) :=
    List.map_congr_left fun a _ ↦ by
      by_cases ht : a.1.time = t <;> by_cases hpos : 0 < fireArcReqCrews a.2.2.down <;>
        simp [ht, hpos, show ¬(0 < fireArcReqCrews a.2.2.down) → fireArcReqCrews a.2.2.down = 0 by
          omega]
  rw [hrew, list_map_ite_nat_cast_eq_filter q.walk.arrows
    (fun a ↦ a.1.time = t) (fun a ↦ fireArcReqCrews a.2.2.down), fireDemand_def]

/-- Forward objective identity: `arcOfCrewRouteLP` and `arcOfFirePlanLP` preserve the exact
objective value (`arcObj = setPartitionObj`). -/
theorem arcObj_of_setPartition {T J : ℕ} {G : Type*} [Fintype G]
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J)
    (z : ∀ j : Fin J, CrewRoute (crews j) → ℝ) (y : ∀ g : G, FirePlan (fires g) → ℝ) :
    arcObj crews fires (fun j ↦ arcOfCrewRouteLP (z j)) (fun g ↦ arcOfFirePlanLP (y g)) =
      setPartitionObj crews fires z y := by
  rw [arcObj_def, setPartitionObj_def]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [arcOfCrewRouteLP_def, sum_cost_mul_sum_walkAssignment (V := CrewNode (crews j))
      (Q := (crewDigraph (crews j)).AdjHom) (fun {_ _} e ↦ crewArcCost (crews j) e.down)
      (fun _ ↦ .start) (fun p ↦ p.target) (fun p ↦ p.walk) (z j)]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [← crewRouteCost_def]
  · refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [arcOfFirePlanLP_def, sum_cost_mul_sum_walkAssignment (V := FireNode (fires g))
      (Q := (fireDigraph (fires g)).AdjHom)
      (fun {_ _} e ↦ fireArcCost (spec := fires g) e.down)
      (fun _ ↦ .start) (fun q ↦ q.target) (fun q ↦ q.walk) (y g)]
    exact Finset.sum_congr rfl fun q _ ↦ by rw [← firePlanCost_def]

private theorem arrowSum_eq_zero_of_isEmpty {V : Type*} {Q : V → V → Type*}
    [∀ v w, Fintype (Q v w)] (f : Assignment Q ℝ) (S T : Finset V)
    (h : ∀ v ∈ S, ∀ w ∈ T, IsEmpty (Q v w)) : arrowSum f S T = 0 := by
  rw [arrowSum_def]
  refine Finset.sum_eq_zero fun v hv ↦ Finset.sum_eq_zero fun w hw ↦ ?_
  have := h v hv w hw
  simp

private theorem arrowSum_univ_start_eq_zero_of_time {V : Type*} {Q : V → V → Type*}
    [Fintype V] [∀ v w, Fintype (Q v w)] (time : V → ℕ) (start : V) (ht_start : time start = 1)
    (h1 : ∀ v, 1 ≤ time v) (hlt : ∀ ⦃u v⦄, Q u v → time u < time v) (f : Assignment Q ℝ) :
    arrowSum f Finset.univ {start} = 0 := by
  refine arrowSum_eq_zero_of_isEmpty f Finset.univ {start} fun u _ v hv ↦ ?_
  obtain rfl : v = start := Finset.mem_singleton.mp hv
  exact ⟨fun e ↦ by have := h1 u; have := hlt e; omega⟩

private theorem arrowSum_sink_univ_eq_zero_of_time {V : Type*} {Q : V → V → Type*}
    [Fintype V] [∀ v w, Fintype (Q v w)] (T : ℕ) (time : V → ℕ) (h2 : ∀ v, time v ≤ T + 1)
    (hlt : ∀ ⦃u v⦄, Q u v → time u < time v) (f : Assignment Q ℝ) {n : V} (hn : time n = T + 1) :
    arrowSum f {n} Finset.univ = 0 := by
  refine arrowSum_eq_zero_of_isEmpty f {n} Finset.univ fun u hu v _ ↦ ?_
  obtain rfl : u = n := Finset.mem_singleton.mp hu
  exact ⟨fun e ↦ by have := hlt e; have := h2 v; omega⟩

private theorem arrowSum_sum_walkAssignment_start {V ι : Type*} {Q : V → V → Type*}
    [Fintype V] [∀ v w, Fintype (Q v w)] [Fintype ι] {T : ℕ} (hT : 1 ≤ T)
    (time : V → ℕ) (start : V) (ht_start : time start = 1) (h1 : ∀ v, 1 ≤ time v)
    (hlt : ∀ ⦃u v⦄, Q u v → time u < time v) (tgt : ι → V) (htgt : ∀ i, time (tgt i) = T + 1)
    (w : ∀ i, ArrowWalk Q start (tgt i)) (c : ι → ℝ) :
    arrowSum (∑ i : ι, walkAssignment (w i) (c i)) {start} Finset.univ = ∑ i : ι, c i := by
  classical
  rw [arrowSum_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hex := excessAt_eq_arrowSum_sub (walkAssignment (w i) (c i)) start
  rw [arrowSum_univ_start_eq_zero_of_time time start ht_start h1 hlt, zero_sub] at hex
  have hne : start ≠ tgt i := fun h ↦ by have := htgt i; rw [← h, ht_start] at this; omega
  rw [excessAt_walkAssignment] at hex; simp only [hne, ↓reduceIte, zero_sub, neg_inj] at hex
  exact hex.symm

private theorem arrowSum_arcOfCrewRouteLP_start {T : ℕ} {G : Type*} {spec : CrewSpec T G}
    (hT : 1 ≤ T) (z : CrewRoute spec → ℝ) :
    arrowSum (arcOfCrewRouteLP z) {.start} Finset.univ = ∑ p : CrewRoute spec, z p :=
  arcOfCrewRouteLP_def z ▸ arrowSum_sum_walkAssignment_start hT CrewNode.time .start
    CrewNode.time_start CrewNode.one_le_time (fun _ _ e ↦ crewDigraph_time_lt e.down)
    CrewRoute.target CrewRoute.target_time CrewRoute.walk z

private theorem arrowSum_arcOfFirePlanLP_start {T J : ℕ} {spec : FireSpec T J}
    (hT : 1 ≤ T) (y : FirePlan spec → ℝ) :
    arrowSum (arcOfFirePlanLP y) {.start} Finset.univ = ∑ q : FirePlan spec, y q :=
  arcOfFirePlanLP_def y ▸ arrowSum_sum_walkAssignment_start hT FireNode.time .start
    FireNode.time_start FireNode.one_le_time (fun _ _ e ↦ fireDigraph_time_lt e.down)
    FirePlan.target FirePlan.target_time FirePlan.walk y

/-- The forward maps preserve LP feasibility whenever `1 ≤ T`. -/
theorem isArcLPFeasible_of_setPartitionLP {T J : ℕ} {G : Type*}
    (hT : 1 ≤ T) {crews : Fin J → CrewSpec T G} {fires : G → FireSpec T J}
    {z : ∀ j : Fin J, CrewRoute (crews j) → ℝ} {y : ∀ g : G, FirePlan (fires g) → ℝ}
    (h : IsSetPartitionLPFeasible crews fires z y) :
    IsArcLPFeasible crews fires
      (fun j ↦ arcOfCrewRouteLP (z j)) (fun g ↦ arcOfFirePlanLP (y g)) := by
  classical
  rw [isSetPartitionLPFeasible_def] at h
  rcases h with ⟨hy_sum, hz_sum, hlink, hz0, hy0⟩
  rw [isArcLPFeasible_def]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j n hn1 hn2
    rw [arcOfCrewRouteLP_def, ← excessHom_apply, map_sum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    have hns : n ≠ .start := fun h ↦ by rw [h, CrewNode.time_start] at hn1; omega
    have hnt : n ≠ p.target := fun h ↦ by rw [h, p.target_time] at hn2; omega
    rw [excessHom_apply, excessAt_walkAssignment]
    simp [hnt, hns]
  · intro j; rw [arrowSum_arcOfCrewRouteLP_start hT, hz_sum j]
  · intro g n hn1 hn2
    rw [arcOfFirePlanLP_def, ← excessHom_apply, map_sum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    have hns : n ≠ .start := fun h ↦ by rw [h, FireNode.time_start] at hn1; omega
    have hnt : n ≠ q.target := fun h ↦ by rw [h, q.target_time] at hn2; omega
    rw [excessHom_apply, excessAt_walkAssignment]
    simp [hnt, hns]
  · intro g; rw [arrowSum_arcOfFirePlanLP_start hT, hy_sum g]
  · intro g t ht1 htT; rw [fireArcCrewDemand_arcOfFirePlanLP]
    simp_rw [crewArcWorkingFlow_arcOfCrewRouteLP]; exact hlink g t ht1 htT
  · intro j; rw [arcOfCrewRouteLP_def]
    exact Finset.sum_nonneg fun p _ ↦ walkAssignment_nonneg p.walk (hz0 j p)
  · intro g; rw [arcOfFirePlanLP_def]
    exact Finset.sum_nonneg fun q _ ↦ walkAssignment_nonneg q.walk (hy0 g q)

/-- The forward maps preserve `{0, 1}` IP feasibility whenever `1 ≤ T`. -/
theorem isArcIPFeasible_of_setPartitionIP {T J : ℕ} {G : Type*}
    (hT : 1 ≤ T) {crews : Fin J → CrewSpec T G} {fires : G → FireSpec T J}
    {z : ∀ j : Fin J, CrewRoute (crews j) → ℝ} {y : ∀ g : G, FirePlan (fires g) → ℝ}
    (h : IsSetPartitionIPFeasible crews fires z y) :
    IsArcIPFeasible crews fires
      (fun j ↦ arcOfCrewRouteLP (z j)) (fun g ↦ arcOfFirePlanLP (y g)) := by
  classical
  rw [isSetPartitionIPFeasible_def] at h
  rcases h with ⟨hlp, hzbin, hybin⟩
  have hlp' := (isSetPartitionLPFeasible_def crews fires z y).mp hlp
  rw [isArcIPFeasible_def]
  refine ⟨isArcLPFeasible_of_setPartitionLP hT hlp, ?_, ?_⟩
  · intro j n₁ n₂ e
    obtain ⟨p₀, hp₀1, hp₀0⟩ := exists_unique_one_of_sum_eq_one (z j) (hlp'.2.1 j) (hzbin j)
    have harc : arcOfCrewRouteLP (z j) = walkAssignment p₀.walk (1 : ℝ) := by
      rw [arcOfCrewRouteLP_def, Finset.sum_eq_single p₀]
      · rw [hp₀1]
      · intro p _ hp; rw [hp₀0 p hp, walkAssignment_zero]
      · intro hp; exact absurd (Finset.mem_univ p₀) hp
    rw [harc]
    by_cases he : (⟨n₁, n₂, e⟩ : Σ u v, (crewDigraph (crews j)).AdjHom u v) ∈ p₀.walk.arrows
    · right; exact walkAssignment_eq_of_mem (crewWalk_arrows_nodup p₀.walk) 1 he
    · left; exact walkAssignment_eq_zero_of_notMem p₀.walk 1 he
  · intro g n₁ n₂ e
    obtain ⟨q₀, hq₀1, hq₀0⟩ := exists_unique_one_of_sum_eq_one (y g) (hlp'.1 g) (hybin g)
    have harc : arcOfFirePlanLP (y g) = walkAssignment q₀.walk (1 : ℝ) := by
      rw [arcOfFirePlanLP_def, Finset.sum_eq_single q₀]
      · rw [hq₀1]
      · intro q _ hq; rw [hq₀0 q hq, walkAssignment_zero]
      · intro hq; exact absurd (Finset.mem_univ q₀) hq
    rw [harc]
    by_cases he : (⟨n₁, n₂, e⟩ : Σ u v, (fireDigraph (fires g)).AdjHom u v) ∈ q₀.walk.arrows
    · right; exact walkAssignment_eq_of_mem (fireWalk_arrows_nodup q₀.walk) 1 he
    · left; exact walkAssignment_eq_zero_of_notMem q₀.walk 1 he

/-! ### 3. Backward Maps via Acyclic Path–Cycle Decomposition -/

private theorem transGen_time_lt {V : Type*} (time : V → ℕ) (R : V → V → Prop)
    (hR : ∀ ⦃u v⦄, R u v → time u < time v) {u v : V} (h : Relation.TransGen R u v) :
    time u < time v := by
  induction h with
  | single huv => exact hR huv
  | tail _ hvw ih => exact ih.trans (hR hvw)

/-- Every assignment on `crewDigraph spec` is acyclic because all arcs strictly increase time. -/
theorem crewDigraph_isAcyclic {T : ℕ} {G : Type*} {spec : CrewSpec T G}
    (f : Assignment (crewDigraph spec).AdjHom ℝ) : f.IsAcyclic := by
  rw [Assignment.isAcyclic_iff_forall_not_transGen]; intro v hv
  exact lt_irrefl v.time
    (transGen_time_lt CrewNode.time _ (fun _ _ ⟨e, _⟩ ↦ crewDigraph_time_lt e.down) hv)

/-- Every assignment on `fireDigraph spec` is acyclic because all arcs strictly increase time. -/
theorem fireDigraph_isAcyclic {T J : ℕ} {spec : FireSpec T J}
    (f : Assignment (fireDigraph spec).AdjHom ℝ) : f.IsAcyclic := by
  rw [Assignment.isAcyclic_iff_forall_not_transGen]; intro v hv
  exact lt_irrefl v.time
    (transGen_time_lt FireNode.time _ (fun _ _ ⟨e, _⟩ ↦ fireDigraph_time_lt e.down) hv)

private noncomputable def toCrewRouteOption {T : ℕ} {G : Type*} {spec : CrewSpec T G}
    (p : WeightedWalk (crewDigraph spec).AdjHom ℝ) : Option (CrewRoute spec) := by
  classical
  exact if h : p.source = .start ∧ p.target.time = T + 1 then
    some ⟨p.target, h.2, h.1 ▸ p.walk⟩ else none

private noncomputable def toFirePlanOption {T J : ℕ} {spec : FireSpec T J}
    (q : WeightedWalk (fireDigraph spec).AdjHom ℝ) : Option (FirePlan spec) := by
  classical
  exact if h : q.source = .start ∧ q.target.time = T + 1 then
    some ⟨q.target, h.2, h.1 ▸ q.walk⟩ else none

private noncomputable def routeWeightsOfDecomp {T : ℕ} {G : Type*} {spec : CrewSpec T G}
    {f : Assignment (crewDigraph spec).AdjHom ℝ} (D : PathCycleDecomposition f)
    (r : CrewRoute spec) : ℝ := by
  classical exact ((D.paths.filter (fun p ↦ decide (toCrewRouteOption p = some r))).map
    WeightedWalk.weight).sum

private noncomputable def planWeightsOfDecomp {T J : ℕ} {spec : FireSpec T J}
    {f : Assignment (fireDigraph spec).AdjHom ℝ} (D : PathCycleDecomposition f)
    (r : FirePlan spec) : ℝ := by
  classical exact ((D.paths.filter (fun q ↦ decide (toFirePlanOption q = some r))).map
    WeightedWalk.weight).sum

private theorem walkAssignment_cast_source {V : Type*} {Q : V → V → Type*} {K : Type*}
    [AddMonoid K] {s s' t : V} (h : s = s') (w : ArrowWalk Q s t) (c : K) :
    walkAssignment (h ▸ w) c = walkAssignment w c := by subst h; rfl

private theorem walkAssignment_add_weight {V : Type*} {Q : V → V → Type*} {K : Type*}
    [AddCommMonoid K] {s t : V} (w : ArrowWalk Q s t) (c₁ c₂ : K) :
    walkAssignment w (c₁ + c₂) = walkAssignment w c₁ + walkAssignment w c₂ := by
  classical funext x y e; simp [walkAssignment_apply]

private theorem crewWeightedWalk_assignment_eq {T : ℕ} {G : Type*} {spec : CrewSpec T G}
    {p : WeightedWalk (crewDigraph spec).AdjHom ℝ} {r : CrewRoute spec}
    (h : toCrewRouteOption p = some r) : p.assignment = walkAssignment r.walk p.weight := by
  classical rw [toCrewRouteOption] at h; split_ifs at h with hp; injection h with hr; subst hr
  rw [WeightedWalk.assignment_def, walkAssignment_cast_source hp.1 p.walk p.weight]

private theorem fireWeightedWalk_assignment_eq {T J : ℕ} {spec : FireSpec T J}
    {q : WeightedWalk (fireDigraph spec).AdjHom ℝ} {r : FirePlan spec}
    (h : toFirePlanOption q = some r) : q.assignment = walkAssignment r.walk q.weight := by
  classical rw [toFirePlanOption] at h; split_ifs at h with hq; injection h with hr; subst hr
  rw [WeightedWalk.assignment_def, walkAssignment_cast_source hq.1 q.walk q.weight]

private theorem list_sum_partition_option {α β M : Type*} [Fintype β] [DecidableEq β]
    [AddCommMonoid M] (l : List α) (g : α → Option β) (f : α → M)
    (hg : ∀ a ∈ l, ∃ b, g a = some b) :
    (∑ b : β, ((l.filter (fun a ↦ decide (g a = some b))).map f).sum) = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨b₀, hb₀⟩ := hg a List.mem_cons_self
    have hih := ih fun x hx ↦ hg x (List.mem_cons_of_mem _ hx)
    simp only [List.map_cons, List.sum_cons, ← hih]
    have hsplit : (∑ b : β, ((List.filter (fun x ↦ decide (g x = some b)) (a :: l)).map f).sum) =
        (∑ b : β, if b = b₀ then f a else 0) +
          ∑ b : β, ((List.filter (fun x ↦ decide (g x = some b)) l).map f).sum := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      by_cases hb : b = b₀
      · subst hb; simp [hb₀]
      · have hne : g a ≠ some b := by rw [hb₀]; simp [Ne.symm hb]
        simp [hne, hb]
    rw [hsplit]; simp

private theorem list_map_weightedWalk_assignment_sum {V : Type*} {Q : V → V → Type*}
    {s t : V} (w : ArrowWalk Q s t) (l : List (WeightedWalk Q ℝ))
    (hl : ∀ p ∈ l, p.assignment = walkAssignment w p.weight) :
    (l.map WeightedWalk.assignment).sum = walkAssignment w (l.map WeightedWalk.weight).sum := by
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [List.map_cons, List.sum_cons, hl p List.mem_cons_self,
      ih fun x hx ↦ hl x (List.mem_cons_of_mem _ hx), walkAssignment_add_weight]

private theorem timeDag_decomposition_endpoints {V : Type*} {Q : V → V → Type*}
    [Fintype V] [∀ u v, Fintype (Q u v)] (T : ℕ) (time : V → ℕ) (start : V)
    (ht_start : time start = 1) (heq_start : ∀ v, time v = 1 → v = start)
    (h1 : ∀ v, 1 ≤ time v) (h2 : ∀ v, time v ≤ T + 1)
    (hlt : ∀ ⦃u v⦄, Q u v → time u < time v)
    {f : Assignment Q ℝ} (hconserve : ∀ n, 1 < time n → time n < T + 1 → excessAt f n = 0)
    (hstart : arrowSum f {start} Finset.univ = 1) (hf₀ : 0 ≤ f)
    (D : PathCycleDecomposition f) :
    ∀ p ∈ D.paths, p.source = start ∧ time p.target = T + 1 := by
  have hex_start : excessAt f start = -1 := by
    rw [excessAt_eq_arrowSum_sub,
      arrowSum_univ_start_eq_zero_of_time time start ht_start h1 hlt, hstart, zero_sub]
  intro p hp
  have hsrc : p.source = start := by
    have := h1 p.source; have := h2 p.source
    by_cases ht1 : time p.source = 1
    · exact heq_start p.source ht1
    · by_cases ht2 : time p.source < T + 1
      · exact absurd rfl (D.source_ne_of_mem_paths hp (hconserve p.source (by omega) ht2).ge)
      · have hex_sink : 0 ≤ excessAt f p.source := by
          rw [excessAt_eq_arrowSum_sub,
            arrowSum_sink_univ_eq_zero_of_time T time h2 hlt f (n := p.source) (by omega), sub_zero]
          exact arrowSum_nonneg hf₀ _ _
        exact absurd rfl (D.source_ne_of_mem_paths hp hex_sink)
  have htgt : time p.target = T + 1 := by
    have := h1 p.target; have := h2 p.target
    by_cases ht1 : time p.target = 1
    · exact absurd (heq_start p.target ht1)
        (D.target_ne_of_mem_paths hp (by linarith : excessAt f start ≤ 0))
    · by_cases ht2 : time p.target < T + 1
      · exact absurd rfl (D.target_ne_of_mem_paths hp (hconserve p.target (by omega) ht2).le)
      · omega
  exact ⟨hsrc, htgt⟩

private theorem timeDag_decomposition_reconstruct {V R : Type*} {Q : V → V → Type*}
    [Fintype V] [∀ u v, Fintype (Q u v)] [Fintype R] [DecidableEq R]
    (T : ℕ) (time : V → ℕ) (start : V)
    (ht_start : time start = 1) (heq_start : ∀ v, time v = 1 → v = start)
    (h1 : ∀ v, 1 ≤ time v) (h2 : ∀ v, time v ≤ T + 1)
    (hlt : ∀ ⦃u v⦄, Q u v → time u < time v)
    (toOpt : WeightedWalk Q ℝ → Option R) (targetOf : R → V)
    (walkOf : ∀ r : R, ArrowWalk Q start (targetOf r))
    (hopt : ∀ p : WeightedWalk Q ℝ, p.source = start → time p.target = T + 1 →
      ∃ r, toOpt p = some r)
    (hwlk : ∀ (p : WeightedWalk Q ℝ) (r : R), toOpt p = some r →
      p.assignment = walkAssignment (walkOf r) p.weight)
    {f : Assignment Q ℝ} (hacyc : f.IsAcyclic)
    (hconserve : ∀ n, 1 < time n → time n < T + 1 → excessAt f n = 0)
    (hstart : arrowSum f {start} Finset.univ = 1) (hf₀ : 0 ≤ f)
    (D : PathCycleDecomposition f) :
    let w : R → ℝ := fun r ↦
      ((D.paths.filter (fun p ↦ decide (toOpt p = some r))).map WeightedWalk.weight).sum
    (∀ r, 0 ≤ w r) ∧ (∑ r, w r = 1) ∧
      ((D.paths.map WeightedWalk.weight).sum = 1) ∧
      (∑ r : R, walkAssignment (walkOf r) (w r)) = f := by
  classical
  intro w
  have hend := timeDag_decomposition_endpoints T time start ht_start heq_start h1 h2 hlt
    hconserve hstart hf₀ D
  have hopt' : ∀ p ∈ D.paths, ∃ r, toOpt p = some r :=
    fun p hp ↦ hopt p (hend p hp).1 (hend p hp).2
  have hfilt : (D.paths.filter fun p ↦ p.source = start) = D.paths :=
    List.filter_eq_self.mpr fun p hp ↦ decide_eq_true (hend p hp).1
  have hsupp := D.sum_weight_filter_source_eq_negPart start; rw [hfilt] at hsupp
  have hex_start : excessAt f start = -1 := by
    rw [excessAt_eq_arrowSum_sub,
      arrowSum_univ_start_eq_zero_of_time time start ht_start h1 hlt, hstart, zero_sub]
  have hneg1 : (-1 : ℝ)⁻ = 1 := by simp
  rw [hex_start, hneg1] at hsupp
  refine ⟨?_, ?_, hsupp, ?_⟩
  · intro r; refine List.sum_nonneg fun x hx ↦ ?_
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact (D.weight_pos_of_mem_paths p (List.mem_filter.mp hp).1).le
  · exact (list_sum_partition_option D.paths toOpt WeightedWalk.weight hopt').trans hsupp
  · have hcongr : (∑ r : R, walkAssignment (walkOf r) (w r)) =
        ∑ r : R, ((D.paths.filter (fun p ↦
          decide (toOpt p = some r))).map WeightedWalk.assignment).sum := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_; dsimp only [w]
      exact (list_map_weightedWalk_assignment_sum (walkOf r) _ fun p hp ↦
        hwlk p r (decide_eq_true_eq.mp (List.mem_filter.mp hp).2)).symm
    rw [hcongr, list_sum_partition_option D.paths toOpt WeightedWalk.assignment hopt']
    have hpa := D.pathAssignment_eq_of_isAcyclic hacyc
    rw [PathCycleDecomposition.pathAssignment_def] at hpa; exact hpa

private theorem list_eq_singleton_one_of_sum_eq_one (L : List ℝ)
    (hge : ∀ x ∈ L, 1 ≤ x) (hsum : L.sum = 1) : L = [1] := by
  cases L with
  | nil => simp at hsum
  | cons x xs =>
    have hx1 := hge x List.mem_cons_self
    have hxs0 := List.sum_nonneg fun y hy ↦ by linarith [hge y (List.mem_cons_of_mem _ hy)]
    simp only [List.sum_cons] at hsum
    have hx : x = 1 := by linarith
    have hxs : xs.sum = 0 := by linarith
    cases xs with
    | nil => simp [hx]
    | cons y ys =>
      have hy1 := hge y (List.mem_cons_of_mem _ List.mem_cons_self)
      have hys0 := List.sum_nonneg fun z hz ↦
        by linarith [hge z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz))]
      simp only [List.sum_cons] at hxs; linarith

private theorem mem_zmultiples_of_zero_or_one {x : ℝ} (hx : x = 0 ∨ x = 1) :
    x ∈ AddSubgroup.zmultiples (1 : ℝ) := by
  rcases hx with rfl | rfl <;> [exact zero_mem _; exact AddSubgroup.mem_zmultiples 1]

private theorem one_le_of_pos_of_mem_zmultiples {w : ℝ} (hw : 0 < w)
    (hz : w ∈ AddSubgroup.zmultiples (1 : ℝ)) : 1 ≤ w := by
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hz
  simp only [zsmul_eq_mul, mul_one] at hk; rw [← hk] at hw ⊢
  have hkpos : 0 < k := Int.cast_pos.mp hw
  exact_mod_cast (by omega : (1 : ℤ) ≤ k)

private theorem zero_or_one_of_zmultiples_decomposition {V : Type*} {Q : V → V → Type*}
    [Fintype V] [∀ x y, Fintype (Q x y)] {f : Assignment Q ℝ}
    (D : PathCycleDecomposition f)
    (hmem : ∀ p ∈ D.paths, p.weight ∈ AddSubgroup.zmultiples (1 : ℝ))
    (hsum : (D.paths.map WeightedWalk.weight).sum = 1)
    {β : Type*} [DecidableEq β] (g : WeightedWalk Q ℝ → Option β) (b : β) :
    ((D.paths.filter (fun p ↦ decide (g p = some b))).map WeightedWalk.weight).sum = 0 ∨
      ((D.paths.filter (fun p ↦ decide (g p = some b))).map WeightedWalk.weight).sum = 1 := by
  have hlist : D.paths.map WeightedWalk.weight = [1] := by
    refine list_eq_singleton_one_of_sum_eq_one _ (fun x hx ↦ ?_) hsum
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact one_le_of_pos_of_mem_zmultiples (D.weight_pos_of_mem_paths p hp) (hmem p hp)
  obtain ⟨p₀, hp₀⟩ := List.length_eq_one_iff.mp (by simpa using congrArg List.length hlist)
  have hw1 : p₀.weight = 1 := by simpa [hp₀] using hlist
  rw [hp₀]; by_cases hb : g p₀ = some b <;> simp [hb, hw1]

private theorem setPartitionLP_of_decompositions {T J : ℕ} {G : Type*}
    {crews : Fin J → CrewSpec T G} {fires : G → FireSpec T J}
    {z : ∀ j : Fin J, Assignment (crewDigraph (crews j)).AdjHom ℝ}
    {y : ∀ g : G, Assignment (fireDigraph (fires g)).AdjHom ℝ}
    (h : IsArcLPFeasible crews fires z y)
    (Dz : ∀ j : Fin J, PathCycleDecomposition (z j))
    (Dy : ∀ g : G, PathCycleDecomposition (y g)) :
    IsSetPartitionLPFeasible crews fires
        (fun j ↦ routeWeightsOfDecomp (Dz j)) (fun g ↦ planWeightsOfDecomp (Dy g)) ∧
      (∀ j, ((Dz j).paths.map WeightedWalk.weight).sum = 1) ∧
      (∀ g, ((Dy g).paths.map WeightedWalk.weight).sum = 1) ∧
      (∀ j, arcOfCrewRouteLP (routeWeightsOfDecomp (Dz j)) = z j) ∧
      (∀ g, arcOfFirePlanLP (planWeightsOfDecomp (Dy g)) = y g) := by
  classical
  rw [isArcLPFeasible_def] at h
  rcases h with ⟨hz_cons, hz_start, hy_cons, hy_start, hlink, hz0, hy0⟩
  have hz_rec : ∀ j, (∀ r, 0 ≤ routeWeightsOfDecomp (Dz j) r) ∧
      (∑ r, routeWeightsOfDecomp (Dz j) r = 1) ∧
      ((Dz j).paths.map WeightedWalk.weight).sum = 1 ∧
      arcOfCrewRouteLP (routeWeightsOfDecomp (Dz j)) = z j := fun j ↦ by
    simpa [routeWeightsOfDecomp, arcOfCrewRouteLP_def] using
      timeDag_decomposition_reconstruct T CrewNode.time
        .start CrewNode.time_start (fun _ ↦ CrewNode.eq_start_of_time_eq_one)
        CrewNode.one_le_time CrewNode.time_le_succ (fun _ _ e ↦ crewDigraph_time_lt e.down)
        toCrewRouteOption CrewRoute.target CrewRoute.walk
        (fun p hs ht ↦ ⟨⟨p.target, ht, hs ▸ p.walk⟩, by simp [toCrewRouteOption, hs, ht]⟩)
        (fun p r hr ↦ crewWeightedWalk_assignment_eq hr)
        (crewDigraph_isAcyclic (z j)) (hz_cons j) (hz_start j) (hz0 j) (Dz j)
  have hy_rec : ∀ g, (∀ r, 0 ≤ planWeightsOfDecomp (Dy g) r) ∧
      (∑ r, planWeightsOfDecomp (Dy g) r = 1) ∧
      ((Dy g).paths.map WeightedWalk.weight).sum = 1 ∧
      arcOfFirePlanLP (planWeightsOfDecomp (Dy g)) = y g := fun g ↦ by
    simpa [planWeightsOfDecomp, arcOfFirePlanLP_def] using
      timeDag_decomposition_reconstruct T FireNode.time
        .start FireNode.time_start (fun _ ↦ FireNode.eq_start_of_time_eq_one)
        FireNode.one_le_time FireNode.time_le_succ (fun _ _ e ↦ fireDigraph_time_lt e.down)
        toFirePlanOption FirePlan.target FirePlan.walk
        (fun q hs ht ↦ ⟨⟨q.target, ht, hs ▸ q.walk⟩, by simp [toFirePlanOption, hs, ht]⟩)
        (fun q r hr ↦ fireWeightedWalk_assignment_eq hr)
        (fireDigraph_isAcyclic (y g)) (hy_cons g) (hy_start g) (hy0 g) (Dy g)
  have hz_eq : ∀ j, arcOfCrewRouteLP (routeWeightsOfDecomp (Dz j)) = z j :=
    fun j ↦ (hz_rec j).2.2.2
  have hy_eq : ∀ g, arcOfFirePlanLP (planWeightsOfDecomp (Dy g)) = y g :=
    fun g ↦ (hy_rec g).2.2.2
  refine ⟨(isSetPartitionLPFeasible_def crews fires _ _).mpr
    ⟨fun g ↦ (hy_rec g).2.1, fun j ↦ (hz_rec j).2.1, ?_,
      fun j r ↦ (hz_rec j).1 r, fun g r ↦ (hy_rec g).1 r⟩,
    fun j ↦ (hz_rec j).2.2.1, fun g ↦ (hy_rec g).2.2.1, hz_eq, hy_eq⟩
  intro g t ht1 htT; have hl := hlink g t ht1 htT
  rw [← hy_eq g, fireArcCrewDemand_arcOfFirePlanLP] at hl
  simp_rw [← hz_eq _, crewArcWorkingFlow_arcOfCrewRouteLP] at hl; exact hl

private theorem exists_setPartitionLP_of_arcLP_aux {T J : ℕ} {G : Type*}
    {crews : Fin J → CrewSpec T G} {fires : G → FireSpec T J}
    {z : ∀ j : Fin J, Assignment (crewDigraph (crews j)).AdjHom ℝ}
    {y : ∀ g : G, Assignment (fireDigraph (fires g)).AdjHom ℝ}
    (h : IsArcLPFeasible crews fires z y) :
    ∃ (z' : ∀ j : Fin J, CrewRoute (crews j) → ℝ) (y' : ∀ g : G, FirePlan (fires g) → ℝ),
      IsSetPartitionLPFeasible crews fires z' y' ∧
      (∀ j, arcOfCrewRouteLP (z' j) = z j) ∧ (∀ g, arcOfFirePlanLP (y' g) = y g) := by
  have h' := (isArcLPFeasible_def crews fires z y).mp h
  let Dz := fun j ↦ Classical.choice (TauCeti.nonempty_pathCycleDecomposition (h'.2.2.2.2.2.1 j))
  let Dy := fun g ↦ Classical.choice (TauCeti.nonempty_pathCycleDecomposition (h'.2.2.2.2.2.2 g))
  obtain ⟨hlp, _, _, hz_eq, hy_eq⟩ := setPartitionLP_of_decompositions h Dz Dy
  exact ⟨_, _, hlp, hz_eq, hy_eq⟩

private theorem exists_setPartitionIP_of_arcIP_aux {T J : ℕ} {G : Type*}
    {crews : Fin J → CrewSpec T G} {fires : G → FireSpec T J}
    {z : ∀ j : Fin J, Assignment (crewDigraph (crews j)).AdjHom ℝ}
    {y : ∀ g : G, Assignment (fireDigraph (fires g)).AdjHom ℝ}
    (h : IsArcIPFeasible crews fires z y) :
    ∃ (z' : ∀ j : Fin J, CrewRoute (crews j) → ℝ) (y' : ∀ g : G, FirePlan (fires g) → ℝ),
      IsSetPartitionIPFeasible crews fires z' y' ∧
      (∀ j, arcOfCrewRouteLP (z' j) = z j) ∧ (∀ g, arcOfFirePlanLP (y' g) = y g) := by
  classical
  rw [isArcIPFeasible_def] at h
  rcases h with ⟨hlp, hzbin, hybin⟩
  have hlp_def := (isArcLPFeasible_def crews fires z y).mp hlp
  choose Dz hzDz _ using fun j ↦ TauCeti.exists_pathCycleDecomposition
    (AddSubgroup.zmultiples (1 : ℝ)) (hlp_def.2.2.2.2.2.1 j)
    fun _ _ e ↦ mem_zmultiples_of_zero_or_one (hzbin j _ _ e)
  choose Dy hyDy _ using fun g ↦ TauCeti.exists_pathCycleDecomposition
    (AddSubgroup.zmultiples (1 : ℝ)) (hlp_def.2.2.2.2.2.2 g)
    fun _ _ e ↦ mem_zmultiples_of_zero_or_one (hybin g _ _ e)
  obtain ⟨hlp', hzsum, hysum, hz_eq, hy_eq⟩ := setPartitionLP_of_decompositions hlp Dz Dy
  exact ⟨_, _, (isSetPartitionIPFeasible_def crews fires _ _).mpr ⟨hlp',
    fun j r ↦ zero_or_one_of_zmultiples_decomposition (Dz j) (hzDz j) (hzsum j)
      toCrewRouteOption r,
    fun g r ↦ zero_or_one_of_zmultiples_decomposition (Dy g) (hyDy g) (hysum g)
      toFirePlanOption r⟩, hz_eq, hy_eq⟩

/-- Backward LP map from a feasible arc flow to set-partitioning variables, preserving
feasibility and objective value. -/
theorem exists_setPartitionLP_of_arcLP {T J : ℕ} {G : Type*} [Fintype G]
    {crews : Fin J → CrewSpec T G} {fires : G → FireSpec T J}
    {z : ∀ j : Fin J, Assignment (crewDigraph (crews j)).AdjHom ℝ}
    {y : ∀ g : G, Assignment (fireDigraph (fires g)).AdjHom ℝ}
    (h : IsArcLPFeasible crews fires z y) :
    ∃ (z' : ∀ j : Fin J, CrewRoute (crews j) → ℝ) (y' : ∀ g : G, FirePlan (fires g) → ℝ),
      IsSetPartitionLPFeasible crews fires z' y' ∧
      setPartitionObj crews fires z' y' = arcObj crews fires z y := by
  obtain ⟨z', y', hlp, hz_eq, hy_eq⟩ := exists_setPartitionLP_of_arcLP_aux h
  have hobj := arcObj_of_setPartition crews fires z' y'
  simp_rw [hz_eq, hy_eq] at hobj; exact ⟨z', y', hlp, hobj.symm⟩

/-- Backward IP map from a feasible `{0, 1}` arc flow to set-partitioning `{0, 1}` variables,
preserving feasibility and objective value. -/
theorem exists_setPartitionIP_of_arcIP {T J : ℕ} {G : Type*} [Fintype G]
    {crews : Fin J → CrewSpec T G} {fires : G → FireSpec T J}
    {z : ∀ j : Fin J, Assignment (crewDigraph (crews j)).AdjHom ℝ}
    {y : ∀ g : G, Assignment (fireDigraph (fires g)).AdjHom ℝ}
    (h : IsArcIPFeasible crews fires z y) :
    ∃ (z' : ∀ j : Fin J, CrewRoute (crews j) → ℝ) (y' : ∀ g : G, FirePlan (fires g) → ℝ),
      IsSetPartitionIPFeasible crews fires z' y' ∧
      setPartitionObj crews fires z' y' = arcObj crews fires z y := by
  obtain ⟨z', y', hip, hz_eq, hy_eq⟩ := exists_setPartitionIP_of_arcIP_aux h
  have hobj := arcObj_of_setPartition crews fires z' y'
  simp_rw [hz_eq, hy_eq] at hobj; exact ⟨z', y', hip, hobj.symm⟩

/-! ### 4. LP and IP Formulation Equivalence -/

/-- **LP feasibility equivalence**: when `1 ≤ T`, the two-sided set partitioning LP relaxation is
feasible if and only if the polynomial arc-based LP relaxation is feasible. -/
theorem exists_setPartitionLP_iff_exists_arcLP {T J : ℕ} {G : Type*}
    (hT : 1 ≤ T) (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J) :
    (∃ z y, IsSetPartitionLPFeasible crews fires z y) ↔
      ∃ z y, IsArcLPFeasible crews fires z y :=
  ⟨fun ⟨_, _, h⟩ ↦ ⟨_, _, isArcLPFeasible_of_setPartitionLP hT h⟩,
   fun ⟨_, _, h⟩ ↦ let ⟨z', y', hlp, _, _⟩ := exists_setPartitionLP_of_arcLP_aux h; ⟨z', y', hlp⟩⟩

/-- **IP feasibility equivalence**: when `1 ≤ T`, the two-sided set partitioning integer program
is feasible if and only if the polynomial arc-based integer program is feasible. -/
theorem exists_setPartitionIP_iff_exists_arcIP {T J : ℕ} {G : Type*}
    (hT : 1 ≤ T) (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J) :
    (∃ z y, IsSetPartitionIPFeasible crews fires z y) ↔
      ∃ z y, IsArcIPFeasible crews fires z y :=
  ⟨fun ⟨_, _, h⟩ ↦ ⟨_, _, isArcIPFeasible_of_setPartitionIP hT h⟩,
   fun ⟨_, _, h⟩ ↦ let ⟨z', y', hip, _, _⟩ := exists_setPartitionIP_of_arcIP_aux h; ⟨z', y', hip⟩⟩

/-- When `1 ≤ T`, the set of achievable LP objective values is identical in the set partitioning
and arc-based formulations. -/
theorem setPartitionLPValSet_eq_arcLPValSet {T J : ℕ} {G : Type*} [Fintype G]
    (hT : 1 ≤ T) (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J) :
    {v : ℝ | ∃ z y, IsSetPartitionLPFeasible crews fires z y ∧
      setPartitionObj crews fires z y = v} =
    {v : ℝ | ∃ z y, IsArcLPFeasible crews fires z y ∧ arcObj crews fires z y = v} := by
  ext v; constructor
  · rintro ⟨z, y, h, rfl⟩
    exact ⟨_, _, isArcLPFeasible_of_setPartitionLP hT h, arcObj_of_setPartition crews fires z y⟩
  · rintro ⟨_, _, h, rfl⟩
    obtain ⟨z', y', h', hobj⟩ := exists_setPartitionLP_of_arcLP h; exact ⟨z', y', h', hobj⟩

/-- When `1 ≤ T`, the set of achievable IP objective values is identical in the set partitioning
and arc-based formulations. -/
theorem setPartitionIPValSet_eq_arcIPValSet {T J : ℕ} {G : Type*} [Fintype G]
    (hT : 1 ≤ T) (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J) :
    {v : ℝ | ∃ z y, IsSetPartitionIPFeasible crews fires z y ∧
      setPartitionObj crews fires z y = v} =
    {v : ℝ | ∃ z y, IsArcIPFeasible crews fires z y ∧ arcObj crews fires z y = v} := by
  ext v; constructor
  · rintro ⟨z, y, h, rfl⟩
    exact ⟨_, _, isArcIPFeasible_of_setPartitionIP hT h, arcObj_of_setPartition crews fires z y⟩
  · rintro ⟨_, _, h, rfl⟩
    obtain ⟨z', y', h', hobj⟩ := exists_setPartitionIP_of_arcIP h; exact ⟨z', y', h', hobj⟩

/-- **LP optimal-value equivalence**: when `1 ≤ T`, the LP relaxation optimal values of the set
partitioning and arc-based formulations are equal. -/
theorem setPartitionLPVal_eq_arcLPVal {T J : ℕ} {G : Type*} [Fintype G]
    (hT : 1 ≤ T) (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J) :
    setPartitionLPVal crews fires = arcLPVal crews fires := by
  rw [setPartitionLPVal_def, arcLPVal_def, setPartitionLPValSet_eq_arcLPValSet hT]

/-- **IP optimal-value equivalence**: when `1 ≤ T`, the integer programming optimal values of the
set partitioning and arc-based formulations are equal. -/
theorem setPartitionIPVal_eq_arcIPVal {T J : ℕ} {G : Type*} [Fintype G]
    (hT : 1 ≤ T) (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J) :
    setPartitionIPVal crews fires = arcIPVal crews fires := by
  rw [setPartitionIPVal_def, arcIPVal_def, setPartitionIPValSet_eq_arcIPValSet hT]

/-- The set of achievable arc-based LP objective values is bounded below. -/
theorem bddBelow_arcLPValSet {T J : ℕ} {G : Type*} [Fintype G]
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J) :
    BddBelow {v : ℝ | ∃ z y, IsArcLPFeasible crews fires z y ∧ arcObj crews fires z y = v} := by
  refine (bddBelow_setPartitionLPValSet crews fires).mono ?_
  rintro _ ⟨_, _, h, rfl⟩
  obtain ⟨z', y', h', hobj⟩ := exists_setPartitionLP_of_arcLP h; exact ⟨z', y', h', hobj⟩

/-- The set of achievable arc-based IP objective values is bounded below. -/
theorem bddBelow_arcIPValSet {T J : ℕ} {G : Type*} [Fintype G]
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J) :
    BddBelow {v : ℝ | ∃ z y, IsArcIPFeasible crews fires z y ∧ arcObj crews fires z y = v} := by
  refine (bddBelow_arcLPValSet crews fires).mono ?_
  rintro _ ⟨z, y, h, hv⟩; exact ⟨z, y, isArcLPFeasible_of_IP h, hv⟩

/-- Every arc-LP-feasible solution achieves an objective at least `arcLPVal`. -/
theorem arcLPVal_le_of_feasible {T J : ℕ} {G : Type*} [Fintype G]
    {crews : Fin J → CrewSpec T G} {fires : G → FireSpec T J}
    {z : ∀ j : Fin J, Assignment (crewDigraph (crews j)).AdjHom ℝ}
    {y : ∀ g : G, Assignment (fireDigraph (fires g)).AdjHom ℝ}
    (h : IsArcLPFeasible crews fires z y) :
    arcLPVal crews fires ≤ arcObj crews fires z y :=
  csInf_le (bddBelow_arcLPValSet crews fires) ⟨z, y, h, rfl⟩

/-- Every arc-IP-feasible solution achieves an objective at least `arcIPVal`. -/
theorem arcIPVal_le_of_feasible {T J : ℕ} {G : Type*} [Fintype G]
    {crews : Fin J → CrewSpec T G} {fires : G → FireSpec T J}
    {z : ∀ j : Fin J, Assignment (crewDigraph (crews j)).AdjHom ℝ}
    {y : ∀ g : G, Assignment (fireDigraph (fires g)).AdjHom ℝ}
    (h : IsArcIPFeasible crews fires z y) :
    arcIPVal crews fires ≤ arcObj crews fires z y :=
  csInf_le (bddBelow_arcIPValSet crews fires) ⟨z, y, h, rfl⟩

/-- The arc-based LP relaxation value is at most the arc-based IP value when IP is feasible. -/
theorem arcLPVal_le_arcIPVal {T J : ℕ} {G : Type*} [Fintype G]
    {crews : Fin J → CrewSpec T G} {fires : G → FireSpec T J}
    (hfeas : ∃ z y, IsArcIPFeasible crews fires z y) :
    arcLPVal crews fires ≤ arcIPVal crews fires := by
  obtain ⟨z, y, h⟩ := hfeas
  refine csInf_le_csInf (bddBelow_arcLPValSet crews fires) ⟨_, z, y, h, rfl⟩ ?_
  rintro _ ⟨z', y', h', hv⟩; exact ⟨z', y', isArcLPFeasible_of_IP h', hv⟩

/-! ### 5. Benchmark Instantiation -/

private noncomputable def benchSPCrewSpec : CrewSpec 2 Unit :=
  { fires := {()}, initLoc := none, travelTime := fun _ _ ↦ 1, travelCost := fun _ _ ↦ 2,
    workCost := fun _ _ _ ↦ 3, baseCost := fun _ _ ↦ 1, restCost := fun _ _ ↦ 1,
    lastRest := 0, restFreq := 4, restDur := 1,
    restFreq_pos := Nat.succ_pos _, restDur_pos := Nat.succ_pos _ }

private noncomputable def benchSPFireSpec : FireSpec 2 2 :=
  { states := {1, 3}, states_nonempty := ⟨3, by simp⟩, initState := 3, initState_mem := by simp,
    transition := fun _ s x ↦ s - (x : ℝ), stageCost := fun _ s x ↦ s + (x : ℝ),
    terminalCost := fun s ↦ 2 * s }

private theorem benchSP_ceilState_eq_of_mem {σ : ℝ} (hσ : σ ∈ benchSPFireSpec.states) :
    ceilState benchSPFireSpec.states benchSPFireSpec.states_nonempty σ = σ :=
  le_antisymm (ceilState_le_of_mem benchSPFireSpec.states_nonempty hσ le_rfl)
    (le_ceilState_of_le_max benchSPFireSpec.states_nonempty
      (Finset.le_max' benchSPFireSpec.states σ hσ))

/-- Non-degenerate benchmark instantiation demonstrating joint satisfiability of the two-sided set
partitioning and polynomial arc-based integer and linear formulations on a two-period, two-crew
wildfire suppression instance where two crews travel from base at period `1` and jointly suppress
a wildfire at period `2`. -/
theorem exists_benchmarkSetPartitionIP_and_arcIP :
    ∃ (crews : Fin 2 → CrewSpec 2 Unit) (fires : Unit → FireSpec 2 2)
      (z : ∀ j : Fin 2, CrewRoute (crews j) → ℝ) (y : ∀ g : Unit, FirePlan (fires g) → ℝ),
      IsSetPartitionIPFeasible crews fires z y ∧
      IsArcIPFeasible crews fires
        (fun j ↦ arcOfCrewRouteLP (z j)) (fun g ↦ arcOfFirePlanLP (y g)) ∧
      arcObj crews fires (fun j ↦ arcOfCrewRouteLP (z j)) (fun g ↦ arcOfFirePlanLP (y g)) =
        setPartitionObj crews fires z y := by
  classical
  let crews : Fin 2 → CrewSpec 2 Unit := fun _ ↦ benchSPCrewSpec
  let fires : Unit → FireSpec 2 2 := fun _ ↦ benchSPFireSpec
  let g₀ : {g : Unit // g ∈ benchSPCrewSpec.fires} := ⟨(), by simp [benchSPCrewSpec]⟩
  let c₁ : CrewNode benchSPCrewSpec := .later (some g₀) ⟨0, by omega⟩ false
  let c₂ : CrewNode benchSPCrewSpec := .later (some g₀) ⟨1, by omega⟩ false
  have ca₁ : (crewDigraph benchSPCrewSpec).Adj .start c₁ :=
    Or.inl ⟨by simp [c₁, benchSPCrewSpec], rfl, (CrewNode.canDepart_iff benchSPCrewSpec .start).mpr
      (Or.inl (by rw [CrewSpec.restDeadline_def]; simp [benchSPCrewSpec])),
      by simp [benchSPCrewSpec, c₁, ceilTime_eq_some_iff]⟩
  have ca₂ : (crewDigraph benchSPCrewSpec).Adj c₁ c₂ :=
    Or.inr (Or.inl ⟨g₀, rfl, rfl, rfl, (CrewNode.canDepart_iff benchSPCrewSpec c₁).mpr
      (Or.inl (by rw [CrewSpec.restDeadline_def]; simp [benchSPCrewSpec, c₁])), by simp [c₁, c₂]⟩)
  let p₀ : CrewRoute benchSPCrewSpec :=
    ⟨c₂, by simp [c₂],
      ((ArrowWalk.nil (CrewNode.start : CrewNode benchSPCrewSpec)).cons ⟨ca₁⟩).cons ⟨ca₂⟩⟩
  have hp₀2 : crewAssign p₀ () 2 = 1 :=
    crewAssign_eq_one_iff.mpr ⟨⟨c₁, c₂, ⟨ca₂⟩⟩, by simp [p₀],
      isCrewWorkingArc_iff.mpr ⟨ca₂, ⟨g₀.2, rfl, rfl⟩, by simp [c₁]⟩⟩
  let s₃ : {s : ℝ // s ∈ benchSPFireSpec.states} := ⟨3, by simp [benchSPFireSpec]⟩
  let s₁ : {s : ℝ // s ∈ benchSPFireSpec.states} := ⟨1, by simp [benchSPFireSpec]⟩
  let f₁ : FireNode benchSPFireSpec := .later s₃ ⟨0, by omega⟩
  let f₂ : FireNode benchSPFireSpec := .later s₁ ⟨1, by omega⟩
  have htr1 : ceilState benchSPFireSpec.states benchSPFireSpec.states_nonempty
      (benchSPFireSpec.transition (FireNode.start : FireNode benchSPFireSpec).time
        (FireNode.start : FireNode benchSPFireSpec).state 0) = f₁.state :=
    (show benchSPFireSpec.transition (FireNode.start : FireNode benchSPFireSpec).time
      (FireNode.start : FireNode benchSPFireSpec).state 0 = 3 by simp [benchSPFireSpec]) ▸
      benchSP_ceilState_eq_of_mem s₃.prop
  have htr2 : ceilState benchSPFireSpec.states benchSPFireSpec.states_nonempty
      (benchSPFireSpec.transition f₁.time f₁.state 2) = f₂.state :=
    (show benchSPFireSpec.transition f₁.time f₁.state 2 = 1 by
      simp [benchSPFireSpec, f₁, s₃]; norm_num) ▸ benchSP_ceilState_eq_of_mem s₁.prop
  have fa₁ : (fireDigraph benchSPFireSpec).Adj .start f₁ := ⟨by simp [f₁], 0, by omega, htr1⟩
  have fa₂ : (fireDigraph benchSPFireSpec).Adj f₁ f₂ := ⟨by simp [f₁, f₂], 2, le_rfl, htr2⟩
  let q₀ : FirePlan benchSPFireSpec :=
    ⟨f₂, by simp [f₂],
      ((ArrowWalk.nil (FireNode.start : FireNode benchSPFireSpec)).cons ⟨fa₁⟩).cons ⟨fa₂⟩⟩
  have hdem1 : fireDemand q₀ 1 = 0 := by
    have ha₁ : (⟨.start, f₁, ⟨fa₁⟩⟩ : Σ u v, (fireDigraph benchSPFireSpec).AdjHom u v) ∈
        q₀.walk.arrows := by simp [q₀]
    rw [fireDemand_eq_of_mem_arrows q₀ ha₁ (by rfl)]
    exact Nat.eq_zero_of_le_zero ((fireArcReqCrews_spec fa₁).2.2 0 htr1)
  have hdem2 : fireDemand q₀ 2 ≤ 2 := fireDemand_le q₀ 2
  let z : ∀ j : Fin 2, CrewRoute (crews j) → ℝ := fun _ p ↦ if p = p₀ then 1 else 0
  let y : ∀ g : Unit, FirePlan (fires g) → ℝ := fun _ q ↦ if q = q₀ then 1 else 0
  have hip : IsSetPartitionIPFeasible crews fires z y := by
    rw [isSetPartitionIPFeasible_def, isSetPartitionLPFeasible_def]
    refine ⟨⟨fun _ ↦ by simp [y], fun _ ↦ by simp [z], ?_,
      fun _ _ ↦ by dsimp only [z]; split_ifs <;> norm_num,
      fun _ _ ↦ by dsimp only [y]; split_ifs <;> norm_num⟩,
      fun _ _ ↦ by dsimp only [z]; split_ifs <;> simp,
      fun _ _ ↦ by dsimp only [y]; split_ifs <;> simp⟩
    intro g t ht1 ht2
    rw [show (∑ q : FirePlan (fires g), (fireDemand q t : ℝ) * y g q) =
      (fireDemand q₀ t : ℝ) by simp [y],
      show (∑ j : Fin 2, ∑ p : CrewRoute (crews j), (crewAssign p g t : ℝ) * z j p) =
      2 * (crewAssign p₀ g t : ℝ) by simp [z, Fin.sum_univ_two, two_mul]]
    rcases (by omega : t = 1 ∨ t = 2) with rfl | rfl
    · simp [hdem1]
    · obtain ⟨rfl⟩ : g = () := rfl
      have h1 : (fireDemand q₀ 2 : ℝ) ≤ 2 := by exact_mod_cast hdem2
      rw [hp₀2]; norm_num; linarith
  exact ⟨crews, fires, z, y, hip, isArcIPFeasible_of_setPartitionIP (by omega) hip,
    arcObj_of_setPartition crews fires z y⟩

end Papers.arxiv_2605_04510
