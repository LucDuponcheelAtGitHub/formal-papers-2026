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

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Papers.arxiv_2605_04510.Networks

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Two-Sided Set Partitioning Formulation and Shared Network Helpers

This module defines the shared path-based two-sided set partitioning formulation of Boussioux,
Jacquillat, Reger, and Wachspress (`arXiv:2605.04510v1`, Section 4.3, Problem `(1)`,
`(1a)–(1f)`) and common time-support, walk-acyclicity, and integrality helper lemmas reused across
arc-equivalence, resource pooling, column generation, cutting planes, and branching.

## Main declarations

- `Papers.arxiv_2605_04510.FireNode.one_le_time`,
  `Papers.arxiv_2605_04510.FireNode.time_le_succ`
- `Papers.arxiv_2605_04510.crewAssign_eq_zero_of_not_mem_Icc`,
  `Papers.arxiv_2605_04510.fireDemand_eq_zero_of_not_mem_Icc`
- `Papers.arxiv_2605_04510.crewWalk_arrows_nodup`,
  `Papers.arxiv_2605_04510.fireWalk_arrows_nodup`,
  `Papers.arxiv_2605_04510.crewWalk_arrows_unique_time`,
  `Papers.arxiv_2605_04510.fireWalk_arrows_unique_time`
- `Papers.arxiv_2605_04510.setPartitionObj`,
  `Papers.arxiv_2605_04510.IsSetPartitionLPFeasible`,
  `Papers.arxiv_2605_04510.IsSetPartitionIPFeasible`,
  `Papers.arxiv_2605_04510.setPartitionIPFeasibleSet`,
  `Papers.arxiv_2605_04510.setPartitionLPVal`,
  `Papers.arxiv_2605_04510.setPartitionIPVal`

## Source correspondence

Corresponds to Section 4.3 (Problem `(1)`, `(1a)–(1f)`) of `main.tex` (`arXiv:2605.04510v1`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2605_04510

open Finset TauCeti

/-! ### 1. Time-Support and Network Walk Helpers -/

namespace FireNode

variable {T J : ℕ} {spec : FireSpec T J}

/-- Every fire node timestamp lies in `{1, ..., T + 1}`. -/
theorem one_le_time (n : FireNode spec) : 1 ≤ n.time := by cases n <;> simp

/-- Every fire node timestamp is at most `T + 1`. -/
theorem time_le_succ (n : FireNode spec) : n.time ≤ T + 1 := by
  cases n with
  | start => simp
  | later _ t => simp only [time_later]; omega

/-- The unique fire node with timestamp `1` is the start node. -/
theorem eq_start_of_time_eq_one {n : FireNode spec} (h : n.time = 1) : n = .start := by
  cases n with
  | start => rfl
  | later _ t => simp only [time_later] at h; omega

end FireNode

namespace CrewNode

/-- The unique crew node with timestamp `1` is the start node. -/
theorem eq_start_of_time_eq_one {T : ℕ} {G : Type*} {spec : CrewSpec T G}
    {n : CrewNode spec} (h : n.time = 1) : n = .start := by
  cases n with
  | start => rfl
  | later _ t _ => simp only [time_later] at h; omega

end CrewNode

/-- Outside `{1, ..., T}`, every crew route has zero crew assignment. -/
theorem crewAssign_eq_zero_of_not_mem_Icc {T : ℕ} {G : Type*} {spec : CrewSpec T G}
    (p : CrewRoute spec) (g : G) {t : ℕ} (ht : t ∉ Set.Icc 1 T) :
    crewAssign p g t = 0 := by
  rw [crewAssign_eq_zero_iff]
  rintro ⟨a, _, hadj, _, htime⟩
  have := CrewNode.one_le_time a.1
  have := crewDigraph_time_lt hadj
  have := CrewNode.time_le_succ a.2.1
  exact ht ⟨htime ▸ ‹1 ≤ a.1.time›, by omega⟩

/-- At time `0`, every crew route has zero crew assignment. -/
@[simp]
theorem crewAssign_zero_time {T : ℕ} {G : Type*} {spec : CrewSpec T G}
    (p : CrewRoute spec) (g : G) : crewAssign p g 0 = 0 :=
  crewAssign_eq_zero_of_not_mem_Icc p g (by simp)

/-- Strictly after horizon `T`, every crew route has zero crew assignment. -/
theorem crewAssign_eq_zero_of_gt {T : ℕ} {G : Type*} {spec : CrewSpec T G}
    (p : CrewRoute spec) (g : G) {t : ℕ} (ht : T < t) : crewAssign p g t = 0 :=
  crewAssign_eq_zero_of_not_mem_Icc p g (by simp [Set.mem_Icc]; omega)

/-- Outside `{1, ..., T}`, every fire suppression plan has zero crew demand. -/
theorem fireDemand_eq_zero_of_not_mem_Icc {T J : ℕ} {spec : FireSpec T J}
    (q : FirePlan spec) {t : ℕ} (ht : t ∉ Set.Icc 1 T) : fireDemand q t = 0 := by
  have hfilt : q.walk.arrows.filter (fun a ↦ a.1.time = t) = [] := by
    rw [List.filter_eq_nil_iff]
    intro a _ htime
    have := FireNode.one_le_time a.1
    have := fireDigraph_time_lt a.2.2.down
    have := FireNode.time_le_succ a.2.1
    rw [decide_eq_true_eq] at htime
    exact ht ⟨htime ▸ ‹1 ≤ a.1.time›, by omega⟩
  rw [fireDemand_def, hfilt]; simp

/-- At time `0`, every fire suppression plan has zero crew demand. -/
@[simp]
theorem fireDemand_zero_time {T J : ℕ} {spec : FireSpec T J} (q : FirePlan spec) :
    fireDemand q 0 = 0 :=
  fireDemand_eq_zero_of_not_mem_Icc q (by simp)

/-- Strictly after horizon `T`, every fire suppression plan has zero crew demand. -/
theorem fireDemand_eq_zero_of_gt {T J : ℕ} {spec : FireSpec T J}
    (q : FirePlan spec) {t : ℕ} (ht : T < t) : fireDemand q t = 0 :=
  fireDemand_eq_zero_of_not_mem_Icc q (by simp [Set.mem_Icc]; omega)

/-- Any walk in a strictly time-increasing quiver has duplicate-free arrows. -/
theorem walk_arrows_nodup_of_time_lt {V : Type*} {Q : V → V → Type*}
    (time : V → ℕ) (hlt : ∀ ⦃u v⦄, Q u v → time u < time v)
    (hle : ∀ {u v : V}, ArrowWalk Q u v → time u ≤ time v)
    {n₁ n₂ : V} (p : ArrowWalk Q n₁ n₂) : p.arrows.Nodup := by
  induction p with
  | nil => simp
  | @cons y z p e ih =>
    rw [ArrowWalk.arrows_cons, List.nodup_append]
    refine ⟨ih, List.nodup_singleton _, fun a ha b hb hab ↦ ?_⟩
    rw [List.mem_singleton] at hb; subst hb
    rcases a with ⟨u, v, e'⟩
    obtain ⟨_, p₂, _⟩ := ArrowWalk.exists_eq_comp_cons_comp_of_mem_arrows ha
    have h1 : time v ≤ time y := hle p₂
    have h2 : time u < time v := hlt e'
    have htime : time u = time y := congrArg (fun x ↦ time x.1) hab
    omega

/-- Any walk in a strictly time-increasing quiver has at most one arrow leaving each timestamp. -/
theorem walk_arrows_unique_time_of_time_lt {V : Type*} {Q : V → V → Type*}
    (time : V → ℕ) (hlt : ∀ ⦃u v⦄, Q u v → time u < time v)
    (hle : ∀ {u v : V}, ArrowWalk Q u v → time u ≤ time v)
    {n₁ n₂ : V} (p : ArrowWalk Q n₁ n₂) {a₁ a₂ : Σ u v, Q u v}
    (ha₁ : a₁ ∈ p.arrows) (ha₂ : a₂ ∈ p.arrows) (ht : time a₁.1 = time a₂.1) : a₁ = a₂ := by
  induction p with
  | nil => simp at ha₁
  | @cons y z p e ih =>
    rw [ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton] at ha₁ ha₂
    rcases ha₁ with ha₁ | rfl <;> rcases ha₂ with ha₂ | rfl
    · exact ih ha₁ ha₂
    · rcases a₁ with ⟨u, v, e'⟩
      obtain ⟨_, p₂, _⟩ := ArrowWalk.exists_eq_comp_cons_comp_of_mem_arrows ha₁
      have h1 : time v ≤ time y := hle p₂
      have h2 : time u < time v := hlt e'
      change time u = time y at ht; omega
    · rcases a₂ with ⟨u, v, e'⟩
      obtain ⟨_, p₂, _⟩ := ArrowWalk.exists_eq_comp_cons_comp_of_mem_arrows ha₂
      have h1 : time v ≤ time y := hle p₂
      have h2 : time u < time v := hlt e'
      change time y = time u at ht; omega
    · rfl

/-- Every crew walk has duplicate-free arrows. -/
theorem crewWalk_arrows_nodup {T : ℕ} {G : Type*} {spec : CrewSpec T G}
    {n₁ n₂ : CrewNode spec} (p : ArrowWalk (crewDigraph spec).AdjHom n₁ n₂) : p.arrows.Nodup :=
  walk_arrows_nodup_of_time_lt CrewNode.time (fun _ _ e ↦ crewDigraph_time_lt e.down)
    (fun w ↦ crewWalk_time_le w) p

/-- Every fire walk has duplicate-free arrows. -/
theorem fireWalk_arrows_nodup {T J : ℕ} {spec : FireSpec T J}
    {n₁ n₂ : FireNode spec} (p : ArrowWalk (fireDigraph spec).AdjHom n₁ n₂) : p.arrows.Nodup :=
  walk_arrows_nodup_of_time_lt FireNode.time (fun _ _ e ↦ fireDigraph_time_lt e.down)
    (fun w ↦ fireWalk_time_le w) p

/-- Every crew walk contains at most one arrow departing at any given timestamp. -/
theorem crewWalk_arrows_unique_time {T : ℕ} {G : Type*} {spec : CrewSpec T G}
    {n₁ n₂ : CrewNode spec} (p : ArrowWalk (crewDigraph spec).AdjHom n₁ n₂)
    {a₁ a₂ : Σ u v, (crewDigraph spec).AdjHom u v}
    (ha₁ : a₁ ∈ p.arrows) (ha₂ : a₂ ∈ p.arrows) (ht : a₁.1.time = a₂.1.time) : a₁ = a₂ :=
  walk_arrows_unique_time_of_time_lt CrewNode.time (fun _ _ e ↦ crewDigraph_time_lt e.down)
    (fun w ↦ crewWalk_time_le w) p ha₁ ha₂ ht

/-- Every fire walk contains at most one arrow departing at any given timestamp. -/
theorem fireWalk_arrows_unique_time {T J : ℕ} {spec : FireSpec T J}
    {n₁ n₂ : FireNode spec} (p : ArrowWalk (fireDigraph spec).AdjHom n₁ n₂)
    {a₁ a₂ : Σ u v, (fireDigraph spec).AdjHom u v}
    (ha₁ : a₁ ∈ p.arrows) (ha₂ : a₂ ∈ p.arrows) (ht : a₁.1.time = a₂.1.time) : a₁ = a₂ :=
  walk_arrows_unique_time_of_time_lt FireNode.time (fun _ _ e ↦ fireDigraph_time_lt e.down)
    (fun w ↦ fireWalk_time_le w) p ha₁ ha₂ ht

/-- A `{0, 1}`-valued weight vector summing to `1` puts weight `1` on a unique element. -/
theorem exists_unique_one_of_sum_eq_one {α : Type*} [Fintype α]
    (w : α → ℝ) (hsum : ∑ a : α, w a = 1) (hint : ∀ a : α, w a = 0 ∨ w a = 1) :
    ∃ a₀ : α, w a₀ = 1 ∧ ∀ a : α, a ≠ a₀ → w a = 0 := by
  classical
  have hex : ∃ a₀ : α, w a₀ = 1 := by
    by_contra hnone; push Not at hnone
    have h0 : (∑ a : α, w a) = 0 :=
      Finset.sum_eq_zero fun a _ ↦ (hint a).resolve_right (hnone a)
    linarith
  obtain ⟨a₀, ha₀⟩ := hex; refine ⟨a₀, ha₀, fun a hne ↦ ?_⟩; by_contra ha_ne0
  have ha1 := (hint a).resolve_left ha_ne0
  have hnonneg : ∀ x : α, 0 ≤ w x := fun x ↦ by rcases hint x with h | h <;> linarith
  have hge2 : 2 ≤ ∑ x : α, w x := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a₀),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ a⟩)]
    have hrest : 0 ≤ ∑ x ∈ (Finset.univ.erase a₀).erase a, w x :=
      Finset.sum_nonneg fun x _ ↦ hnonneg x
    linarith
  linarith

/-! ### 2. Two-Sided Set Partitioning Formulation (Problem (1)) -/

/-- Objective value of the two-sided set partitioning formulation: total crew routing cost plus
total wildfire suppression cost. -/
noncomputable def setPartitionObj {T J : ℕ} {G : Type*} [Fintype G]
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J)
    (z : ∀ j : Fin J, CrewRoute (crews j) → ℝ) (y : ∀ g : G, FirePlan (fires g) → ℝ) : ℝ :=
  ∑ j : Fin J, ∑ p : CrewRoute (crews j), crewRouteCost p * z j p +
    ∑ g : G, ∑ q : FirePlan (fires g), firePlanCost q * y g q

/-- Definitional formula for `setPartitionObj`. -/
theorem setPartitionObj_def {T J : ℕ} {G : Type*} [Fintype G]
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J)
    (z : ∀ j : Fin J, CrewRoute (crews j) → ℝ) (y : ∀ g : G, FirePlan (fires g) → ℝ) :
    setPartitionObj crews fires z y =
      ∑ j : Fin J, ∑ p : CrewRoute (crews j), crewRouteCost p * z j p +
        ∑ g : G, ∑ q : FirePlan (fires g), firePlanCost q * y g q := by rfl

/-- Linear relaxation feasibility for the two-sided set partitioning formulation with
nonnegativity constraints `z ≥ 0` and `y ≥ 0`. -/
def IsSetPartitionLPFeasible {T J : ℕ} {G : Type*}
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J)
    (z : ∀ j : Fin J, CrewRoute (crews j) → ℝ) (y : ∀ g : G, FirePlan (fires g) → ℝ) : Prop :=
  (∀ g : G, ∑ q : FirePlan (fires g), y g q = 1) ∧
  (∀ j : Fin J, ∑ p : CrewRoute (crews j), z j p = 1) ∧
  (∀ g : G, ∀ t : ℕ, 1 ≤ t → t ≤ T →
    ∑ q : FirePlan (fires g), (fireDemand q t : ℝ) * y g q ≤
      ∑ j : Fin J, ∑ p : CrewRoute (crews j), (crewAssign p g t : ℝ) * z j p) ∧
  (∀ (j : Fin J) (p : CrewRoute (crews j)), 0 ≤ z j p) ∧
  (∀ (g : G) (q : FirePlan (fires g)), 0 ≤ y g q)

/-- Definitional characterization of `IsSetPartitionLPFeasible`. -/
theorem isSetPartitionLPFeasible_def {T J : ℕ} {G : Type*}
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J)
    (z : ∀ j : Fin J, CrewRoute (crews j) → ℝ) (y : ∀ g : G, FirePlan (fires g) → ℝ) :
    IsSetPartitionLPFeasible crews fires z y ↔
      (∀ g : G, ∑ q : FirePlan (fires g), y g q = 1) ∧
      (∀ j : Fin J, ∑ p : CrewRoute (crews j), z j p = 1) ∧
      (∀ g : G, ∀ t : ℕ, 1 ≤ t → t ≤ T →
        ∑ q : FirePlan (fires g), (fireDemand q t : ℝ) * y g q ≤
          ∑ j : Fin J, ∑ p : CrewRoute (crews j), (crewAssign p g t : ℝ) * z j p) ∧
      (∀ (j : Fin J) (p : CrewRoute (crews j)), 0 ≤ z j p) ∧
      (∀ (g : G) (q : FirePlan (fires g)), 0 ≤ y g q) :=
  ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2.1, fun j p ↦ h.2.2.2.1 j p, fun g q ↦ h.2.2.2.2 g q⟩,
    fun h ↦ h⟩

/-- Linking constraint in difference form (`supply - demand ≥ 0`) on `t ∈ Finset.Icc 1 T`. -/
theorem IsSetPartitionLPFeasible.linking_sub_nonneg {T J : ℕ} {G : Type*}
    {crews : Fin J → CrewSpec T G} {fires : G → FireSpec T J}
    {z : ∀ j : Fin J, CrewRoute (crews j) → ℝ} {y : ∀ g : G, FirePlan (fires g) → ℝ}
    (h : IsSetPartitionLPFeasible crews fires z y) (g : G) {t : ℕ} (ht : t ∈ Finset.Icc 1 T) :
    ∑ j : Fin J, ∑ p : CrewRoute (crews j), (crewAssign p g t : ℝ) * z j p -
      ∑ q : FirePlan (fires g), (fireDemand q t : ℝ) * y g q ≥ 0 := by
  rw [Finset.mem_Icc] at ht
  exact sub_nonneg.mpr (h.2.2.1 g t ht.1 ht.2)

/-- Integer programming feasibility for the two-sided set partitioning formulation with binary
constraints `z ∈ {0, 1}` and `y ∈ {0, 1}`. -/
def IsSetPartitionIPFeasible {T J : ℕ} {G : Type*}
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J)
    (z : ∀ j : Fin J, CrewRoute (crews j) → ℝ) (y : ∀ g : G, FirePlan (fires g) → ℝ) : Prop :=
  IsSetPartitionLPFeasible crews fires z y ∧
  (∀ (j : Fin J) (p : CrewRoute (crews j)), z j p = 0 ∨ z j p = 1) ∧
  (∀ (g : G) (q : FirePlan (fires g)), y g q = 0 ∨ y g q = 1)

/-- Definitional characterization of `IsSetPartitionIPFeasible`. -/
theorem isSetPartitionIPFeasible_def {T J : ℕ} {G : Type*}
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J)
    (z : ∀ j : Fin J, CrewRoute (crews j) → ℝ) (y : ∀ g : G, FirePlan (fires g) → ℝ) :
    IsSetPartitionIPFeasible crews fires z y ↔
      IsSetPartitionLPFeasible crews fires z y ∧
      (∀ (j : Fin J) (p : CrewRoute (crews j)), z j p = 0 ∨ z j p = 1) ∧
      (∀ (g : G) (q : FirePlan (fires g)), y g q = 0 ∨ y g q = 1) :=
  ⟨fun h ↦ ⟨h.1, fun j p ↦ h.2.1 j p, fun g q ↦ h.2.2 g q⟩, fun h ↦ h⟩

/-- Every integer-feasible solution to the set partitioning formulation is LP-feasible. -/
theorem isSetPartitionLPFeasible_of_IP {T J : ℕ} {G : Type*}
    {crews : Fin J → CrewSpec T G} {fires : G → FireSpec T J}
    {z : ∀ j : Fin J, CrewRoute (crews j) → ℝ} {y : ∀ g : G, FirePlan (fires g) → ℝ}
    (h : IsSetPartitionIPFeasible crews fires z y) :
    IsSetPartitionLPFeasible crews fires z y := by exact h.1

/-- Feasible set `ℱ` of integer solutions `(z, y)` in the product space. -/
def setPartitionIPFeasibleSet {T J : ℕ} {G : Type*}
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J) :
    Set ((∀ j : Fin J, CrewRoute (crews j) → ℝ) × (∀ g : G, FirePlan (fires g) → ℝ)) :=
  {x | IsSetPartitionIPFeasible crews fires x.1 x.2}

/-- Membership characterization of `setPartitionIPFeasibleSet`. -/
@[simp]
theorem mem_setPartitionIPFeasibleSet {T J : ℕ} {G : Type*}
    {crews : Fin J → CrewSpec T G} {fires : G → FireSpec T J}
    {x : (∀ j : Fin J, CrewRoute (crews j) → ℝ) × (∀ g : G, FirePlan (fires g) → ℝ)} :
    x ∈ setPartitionIPFeasibleSet crews fires ↔ IsSetPartitionIPFeasible crews fires x.1 x.2 := by
  exact Iff.rfl

/-- Optimal objective value of the two-sided set partitioning LP relaxation. -/
noncomputable def setPartitionLPVal {T J : ℕ} {G : Type*} [Fintype G]
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J) : ℝ :=
  sInf {v : ℝ | ∃ z y, IsSetPartitionLPFeasible crews fires z y ∧
    setPartitionObj crews fires z y = v}

/-- Definitional formula for `setPartitionLPVal`. -/
theorem setPartitionLPVal_def {T J : ℕ} {G : Type*} [Fintype G]
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J) :
    setPartitionLPVal crews fires =
      sInf {v : ℝ | ∃ z y, IsSetPartitionLPFeasible crews fires z y ∧
        setPartitionObj crews fires z y = v} := by rfl

/-- Optimal objective value of the two-sided set partitioning integer program. -/
noncomputable def setPartitionIPVal {T J : ℕ} {G : Type*} [Fintype G]
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J) : ℝ :=
  sInf {v : ℝ | ∃ z y, IsSetPartitionIPFeasible crews fires z y ∧
    setPartitionObj crews fires z y = v}

/-- Definitional formula for `setPartitionIPVal`. -/
theorem setPartitionIPVal_def {T J : ℕ} {G : Type*} [Fintype G]
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J) :
    setPartitionIPVal crews fires =
      sInf {v : ℝ | ∃ z y, IsSetPartitionIPFeasible crews fires z y ∧
        setPartitionObj crews fires z y = v} := by rfl

private theorem neg_abs_le_mul_of_mem_Icc (a x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    -|a| ≤ a * x := by
  rcases le_total 0 a with ha | ha
  · exact (neg_nonpos.mpr (abs_nonneg a)).trans (mul_nonneg ha hx0)
  · rw [abs_of_nonpos ha, neg_neg]
    calc a = a * 1 := (mul_one a).symm
      _ ≤ a * x := mul_le_mul_of_nonpos_left hx1 ha

/-- The set of LP-feasible objective values of the set partitioning formulation is bounded below. -/
theorem bddBelow_setPartitionLPValSet {T J : ℕ} {G : Type*} [Fintype G]
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J) :
    BddBelow {v : ℝ | ∃ z y, IsSetPartitionLPFeasible crews fires z y ∧
      setPartitionObj crews fires z y = v} := by
  refine ⟨-(∑ j : Fin J, ∑ p : CrewRoute (crews j), |crewRouteCost p| +
    ∑ g : G, ∑ q : FirePlan (fires g), |firePlanCost q|), ?_⟩
  rintro v ⟨z, y, ⟨hy_sum, hz_sum, _, hz0, hy0⟩, rfl⟩
  rw [setPartitionObj_def, neg_add, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
  refine add_le_add ?_ ?_
  · refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun p _ ↦ neg_abs_le_mul_of_mem_Icc _ _ (hz0 j p)
      ((Finset.single_le_sum (fun p' _ ↦ hz0 j p') (Finset.mem_univ p)).trans_eq (hz_sum j))
  · refine Finset.sum_le_sum fun g _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun q _ ↦ neg_abs_le_mul_of_mem_Icc _ _ (hy0 g q)
      ((Finset.single_le_sum (fun q' _ ↦ hy0 g q') (Finset.mem_univ q)).trans_eq (hy_sum g))

/-- The set of IP-feasible objective values of the set partitioning formulation is bounded below. -/
theorem bddBelow_setPartitionIPValSet {T J : ℕ} {G : Type*} [Fintype G]
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J) :
    BddBelow {v : ℝ | ∃ z y, IsSetPartitionIPFeasible crews fires z y ∧
      setPartitionObj crews fires z y = v} := by
  refine (bddBelow_setPartitionLPValSet crews fires).mono ?_
  rintro _ ⟨z, y, h, hv⟩
  exact ⟨z, y, h.1, hv⟩

/-- Every LP-feasible solution achieves an objective at least `setPartitionLPVal`. -/
theorem setPartitionLPVal_le_of_feasible {T J : ℕ} {G : Type*} [Fintype G]
    {crews : Fin J → CrewSpec T G} {fires : G → FireSpec T J}
    {z : ∀ j : Fin J, CrewRoute (crews j) → ℝ} {y : ∀ g : G, FirePlan (fires g) → ℝ}
    (h : IsSetPartitionLPFeasible crews fires z y) :
    setPartitionLPVal crews fires ≤ setPartitionObj crews fires z y :=
  csInf_le (bddBelow_setPartitionLPValSet crews fires) ⟨z, y, h, rfl⟩

/-- Every IP-feasible solution achieves an objective at least `setPartitionIPVal`. -/
theorem setPartitionIPVal_le_of_feasible {T J : ℕ} {G : Type*} [Fintype G]
    {crews : Fin J → CrewSpec T G} {fires : G → FireSpec T J}
    {z : ∀ j : Fin J, CrewRoute (crews j) → ℝ} {y : ∀ g : G, FirePlan (fires g) → ℝ}
    (h : IsSetPartitionIPFeasible crews fires z y) :
    setPartitionIPVal crews fires ≤ setPartitionObj crews fires z y :=
  csInf_le (bddBelow_setPartitionIPValSet crews fires) ⟨z, y, h, rfl⟩

/-- The LP relaxation optimal value is at most the IP optimal value when IP is feasible. -/
theorem setPartitionLPVal_le_setPartitionIPVal {T J : ℕ} {G : Type*} [Fintype G]
    {crews : Fin J → CrewSpec T G} {fires : G → FireSpec T J}
    (hfeas : ∃ z y, IsSetPartitionIPFeasible crews fires z y) :
    setPartitionLPVal crews fires ≤ setPartitionIPVal crews fires := by
  obtain ⟨z, y, h⟩ := hfeas
  refine csInf_le_csInf (bddBelow_setPartitionLPValSet crews fires)
    ⟨setPartitionObj crews fires z y, z, y, h, rfl⟩ ?_
  rintro _ ⟨z', y', h', hv⟩
  exact ⟨z', y', h'.1, hv⟩

end Papers.arxiv_2605_04510
