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

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two-Sided Column Generation and Restricted Master Duality

This module formalizes the restricted master problem (RMP), crew and wildfire pricing reduced
costs, Lagrangian primal-dual identities, weak duality, optimality certificates, Farkas dual-ray
infeasibility certificates, and finite column-expansion progress for the two-sided column
generation procedure of Boussioux, Jacquillat, Reger, and Wachspress (`arXiv:2605.04510v1`,
Section 5.1), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2605_04510.IsRmpFeasible`,
  `Papers.arxiv_2605_04510.IsRmpDualFeasible`
- `Papers.arxiv_2605_04510.fireReducedCost`,
  `Papers.arxiv_2605_04510.crewReducedCost`
- `Papers.arxiv_2605_04510.reducedCost_lagrangian_identity`,
  `Papers.arxiv_2605_04510.rmp_weak_duality`,
  `Papers.arxiv_2605_04510.lp_weak_duality`
- `Papers.arxiv_2605_04510.twoSidedCG_optimal_of_nonneg_reducedCost`,
  `Papers.arxiv_2605_04510.setPartitionObj_eq_setPartitionLPVal_of_nonneg_reducedCost`
- `Papers.arxiv_2605_04510.neg_reducedCost_notMem_restricted`,
  `Papers.arxiv_2605_04510.totalRestrictedCols`,
  `Papers.arxiv_2605_04510.totalFullCols`,
  `Papers.arxiv_2605_04510.restricted_total_card_lt_of_neg_crewReducedCost`,
  `Papers.arxiv_2605_04510.restricted_total_card_lt_of_neg_fireReducedCost`
- `Papers.arxiv_2605_04510.IsRmpDualRay`,
  `Papers.arxiv_2605_04510.rmp_infeasible_of_dual_ray`,
  `Papers.arxiv_2605_04510.lp_infeasible_of_dual_ray`,
  `Papers.arxiv_2605_04510.restricted_total_card_lt_of_crew_ray_violation`,
  `Papers.arxiv_2605_04510.restricted_total_card_lt_of_fire_ray_violation`,
  `Papers.arxiv_2605_04510.restricted_total_card_lt_of_scaled_ray_crewReducedCost`,
  `Papers.arxiv_2605_04510.restricted_total_card_lt_of_scaled_ray_fireReducedCost`

## Source correspondence

Corresponds to Section 5.1 (Problem `(2)` / RMP, Equations `(3)–(4)`, and Algorithm 1) of
`main.tex` (`arXiv:2605.04510v1`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2605_04510

open Finset

/-! ### 1. Restricted Master Problem and Reduced Costs -/

/-- Restricted master problem feasibility on active route and plan subsets `(P', Q')`. -/
def IsRmpFeasible {T J : ℕ} {G : Type*}
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J)
    (P' : ∀ j : Fin J, Finset (CrewRoute (crews j)))
    (Q' : ∀ g : G, Finset (FirePlan (fires g)))
    (z : ∀ j : Fin J, CrewRoute (crews j) → ℝ)
    (y : ∀ g : G, FirePlan (fires g) → ℝ) : Prop :=
  IsSetPartitionLPFeasible crews fires z y ∧
  (∀ j : Fin J, ∀ p : CrewRoute (crews j), p ∉ P' j → z j p = 0) ∧
  (∀ g : G, ∀ q : FirePlan (fires g), q ∉ Q' g → y g q = 0)

/-- Definitional characterization of `IsRmpFeasible`. -/
theorem isRmpFeasible_def {T J : ℕ} {G : Type*}
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J)
    (P' : ∀ j : Fin J, Finset (CrewRoute (crews j)))
    (Q' : ∀ g : G, Finset (FirePlan (fires g)))
    (z : ∀ j : Fin J, CrewRoute (crews j) → ℝ)
    (y : ∀ g : G, FirePlan (fires g) → ℝ) :
    IsRmpFeasible crews fires P' Q' z y ↔
      IsSetPartitionLPFeasible crews fires z y ∧
      (∀ j : Fin J, ∀ p : CrewRoute (crews j), p ∉ P' j → z j p = 0) ∧
      (∀ g : G, ∀ q : FirePlan (fires g), q ∉ Q' g → y g q = 0) := by exact Iff.rfl

/-- Every restricted-master feasible solution is LP-feasible for the full set-partitioning
problem. -/
theorem IsRmpFeasible.toSetPartitionLPFeasible {T J : ℕ} {G : Type*}
    {crews : Fin J → CrewSpec T G} {fires : G → FireSpec T J}
    {P' : ∀ j : Fin J, Finset (CrewRoute (crews j))}
    {Q' : ∀ g : G, Finset (FirePlan (fires g))}
    {z : ∀ j : Fin J, CrewRoute (crews j) → ℝ}
    {y : ∀ g : G, FirePlan (fires g) → ℝ}
    (h : IsRmpFeasible crews fires P' Q' z y) :
    IsSetPartitionLPFeasible crews fires z y := by exact h.1

private theorem sum_subset_univ_eq {α : Type*} [Fintype α] (s : Finset α) (f : α → ℝ)
    (hzero : ∀ x, x ∉ s → f x = 0) : (∑ x ∈ s, f x) = ∑ x : α, f x :=
  Finset.sum_subset (Finset.subset_univ s) fun x _ hx ↦ hzero x hx

/-- Equivalence between `IsRmpFeasible` and the restricted-sum formulation over `P'` and `Q'`. -/
theorem isRmpFeasible_iff {T J : ℕ} {G : Type*}
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J)
    (P' : ∀ j : Fin J, Finset (CrewRoute (crews j)))
    (Q' : ∀ g : G, Finset (FirePlan (fires g)))
    (z : ∀ j : Fin J, CrewRoute (crews j) → ℝ)
    (y : ∀ g : G, FirePlan (fires g) → ℝ) :
    IsRmpFeasible crews fires P' Q' z y ↔
      (∀ g : G, ∑ q ∈ Q' g, y g q = 1) ∧ (∀ j : Fin J, ∑ p ∈ P' j, z j p = 1) ∧
      (∀ g : G, ∀ t ∈ Finset.Icc 1 T,
        ∑ j : Fin J, ∑ p ∈ P' j, (crewAssign p g t : ℝ) * z j p -
          ∑ q ∈ Q' g, (fireDemand q t : ℝ) * y g q ≥ 0) ∧
      (∀ j : Fin J, ∀ p ∈ P' j, 0 ≤ z j p) ∧ (∀ g : G, ∀ q ∈ Q' g, 0 ≤ y g q) ∧
      (∀ j : Fin J, ∀ p : CrewRoute (crews j), p ∉ P' j → z j p = 0) ∧
      (∀ g : G, ∀ q : FirePlan (fires g), q ∉ Q' g → y g q = 0) := by
  rw [isRmpFeasible_def, isSetPartitionLPFeasible_def]
  have hconv : (∀ j p, p ∉ P' j → z j p = 0) → (∀ g q, q ∉ Q' g → y g q = 0) →
      ∀ g t, (∑ j : Fin J, ∑ p ∈ P' j, (crewAssign p g t : ℝ) * z j p) =
        (∑ j : Fin J, ∑ p : CrewRoute (crews j), (crewAssign p g t : ℝ) * z j p) ∧
        (∑ q ∈ Q' g, (fireDemand q t : ℝ) * y g q) =
        (∑ q : FirePlan (fires g), (fireDemand q t : ℝ) * y g q) := fun hzout hyout g t ↦
    ⟨Finset.sum_congr rfl fun j _ ↦ sum_subset_univ_eq (P' j) _ fun p hp ↦ by
      rw [hzout j p hp, mul_zero],
     sum_subset_univ_eq (Q' g) _ fun q hq ↦ by rw [hyout g q hq, mul_zero]⟩
  constructor
  · rintro ⟨⟨hy1, hz1, hlink, hz0, hy0⟩, hzout, hyout⟩
    refine ⟨fun g ↦ (sum_subset_univ_eq (Q' g) (y g) (hyout g)).trans (hy1 g),
      fun j ↦ (sum_subset_univ_eq (P' j) (z j) (hzout j)).trans (hz1 j),
      fun g t ht ↦ ?_, fun j p _ ↦ hz0 j p, fun g q _ ↦ hy0 g q, hzout, hyout⟩
    rw [(hconv hzout hyout g t).1, (hconv hzout hyout g t).2]
    rw [Finset.mem_Icc] at ht
    exact sub_nonneg.mpr (hlink g t ht.1 ht.2)
  · rintro ⟨hy1, hz1, hlink, hz0, hy0, hzout, hyout⟩
    refine ⟨⟨fun g ↦ (sum_subset_univ_eq (Q' g) (y g) (hyout g)).symm.trans (hy1 g),
      fun j ↦ (sum_subset_univ_eq (P' j) (z j) (hzout j)).symm.trans (hz1 j),
      fun g t ht1 htT ↦ ?_, fun j p ↦ ?_, fun g q ↦ ?_⟩, hzout, hyout⟩
    · rw [← (hconv hzout hyout g t).1, ← (hconv hzout hyout g t).2]
      exact sub_nonneg.mp (hlink g t (Finset.mem_Icc.mpr ⟨ht1, htT⟩))
    · by_cases hp : p ∈ P' j <;> simp [hp, hz0, hzout]
    · by_cases hq : q ∈ Q' g <;> simp [hq, hy0, hyout]

/-- Reduced cost of fire suppression plan `q` for fire `g` under dual variables `(ρ, σ)`. -/
noncomputable def fireReducedCost {T J : ℕ} {G : Type*} (fires : G → FireSpec T J)
    (ρ : G → ℕ → ℝ) (σ : G → ℝ) (g : G) (q : FirePlan (fires g)) : ℝ :=
  firePlanCost q + ∑ t ∈ Finset.Icc 1 T, (fireDemand q t : ℝ) * ρ g t - σ g

/-- Definitional formula for `fireReducedCost`. -/
theorem fireReducedCost_def {T J : ℕ} {G : Type*} (fires : G → FireSpec T J)
    (ρ : G → ℕ → ℝ) (σ : G → ℝ) (g : G) (q : FirePlan (fires g)) :
    fireReducedCost fires ρ σ g q =
      firePlanCost q + ∑ t ∈ Finset.Icc 1 T, (fireDemand q t : ℝ) * ρ g t - σ g := by rfl

/-- Reduced cost of crew route `p` for crew `j` under dual variables `(ρ, π)`. -/
noncomputable def crewReducedCost {T J : ℕ} {G : Type*} [Fintype G]
    (crews : Fin J → CrewSpec T G) (ρ : G → ℕ → ℝ) (π : Fin J → ℝ)
    (j : Fin J) (p : CrewRoute (crews j)) : ℝ :=
  crewRouteCost p - ∑ g : G, ∑ t ∈ Finset.Icc 1 T, (crewAssign p g t : ℝ) * ρ g t - π j

/-- Definitional formula for `crewReducedCost`. -/
theorem crewReducedCost_def {T J : ℕ} {G : Type*} [Fintype G]
    (crews : Fin J → CrewSpec T G) (ρ : G → ℕ → ℝ) (π : Fin J → ℝ)
    (j : Fin J) (p : CrewRoute (crews j)) :
    crewReducedCost crews ρ π j p =
      crewRouteCost p -
        ∑ g : G, ∑ t ∈ Finset.Icc 1 T, (crewAssign p g t : ℝ) * ρ g t - π j := by rfl

/-- Dual feasibility for the restricted master problem on `(P', Q')`. -/
def IsRmpDualFeasible {T J : ℕ} {G : Type*} [Fintype G]
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J)
    (P' : ∀ j : Fin J, Finset (CrewRoute (crews j)))
    (Q' : ∀ g : G, Finset (FirePlan (fires g)))
    (ρ : G → ℕ → ℝ) (σ : G → ℝ) (π : Fin J → ℝ) : Prop :=
  (∀ g : G, ∀ t ∈ Finset.Icc 1 T, 0 ≤ ρ g t) ∧
  (∀ j : Fin J, ∀ p ∈ P' j, 0 ≤ crewReducedCost crews ρ π j p) ∧
  (∀ g : G, ∀ q ∈ Q' g, 0 ≤ fireReducedCost fires ρ σ g q)

/-- Definitional characterization of `IsRmpDualFeasible`. -/
theorem isRmpDualFeasible_def {T J : ℕ} {G : Type*} [Fintype G]
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J)
    (P' : ∀ j : Fin J, Finset (CrewRoute (crews j)))
    (Q' : ∀ g : G, Finset (FirePlan (fires g)))
    (ρ : G → ℕ → ℝ) (σ : G → ℝ) (π : Fin J → ℝ) :
    IsRmpDualFeasible crews fires P' Q' ρ σ π ↔
      (∀ g : G, ∀ t ∈ Finset.Icc 1 T, 0 ≤ ρ g t) ∧
      (∀ j : Fin J, ∀ p ∈ P' j, 0 ≤ crewReducedCost crews ρ π j p) ∧
      (∀ g : G, ∀ q ∈ Q' g, 0 ≤ fireReducedCost fires ρ σ g q) := by exact Iff.rfl

/-! ### 2. Lagrangian Identity, Weak Duality, and Optimality Certificates -/

/-- Exact Lagrangian identity relating reduced-cost sums, primal objective, dual objective, and
linking slacks. -/
theorem reducedCost_lagrangian_identity {T J : ℕ} {G : Type*} [Fintype G]
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J)
    (z : ∀ j : Fin J, CrewRoute (crews j) → ℝ) (y : ∀ g : G, FirePlan (fires g) → ℝ)
    (ρ : G → ℕ → ℝ) (σ : G → ℝ) (π : Fin J → ℝ) :
    (∑ j : Fin J, ∑ p : CrewRoute (crews j), crewReducedCost crews ρ π j p * z j p +
      ∑ g : G, ∑ q : FirePlan (fires g), fireReducedCost fires ρ σ g q * y g q) =
      setPartitionObj crews fires z y -
        ∑ g : G, σ g * (∑ q : FirePlan (fires g), y g q) -
        ∑ j : Fin J, π j * (∑ p : CrewRoute (crews j), z j p) -
        ∑ g : G, ∑ t ∈ Finset.Icc 1 T, ρ g t *
          (∑ j : Fin J, ∑ p : CrewRoute (crews j), (crewAssign p g t : ℝ) * z j p -
           ∑ q : FirePlan (fires g), (fireDemand q t : ℝ) * y g q) := by
  simp only [crewReducedCost_def, fireReducedCost_def, setPartitionObj_def, sub_mul, add_mul,
    Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hπ : (∑ j : Fin J, ∑ p : CrewRoute (crews j), π j * z j p) =
      ∑ j : Fin J, π j * (∑ p : CrewRoute (crews j), z j p) :=
    Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
  have hσ : (∑ g : G, ∑ q : FirePlan (fires g), σ g * y g q) =
      ∑ g : G, σ g * (∑ q : FirePlan (fires g), y g q) :=
    Finset.sum_congr rfl fun g _ ↦ (Finset.mul_sum _ _ _).symm
  have hcrew :
      (∑ j : Fin J, ∑ p : CrewRoute (crews j),
        (∑ g : G, ∑ t ∈ Finset.Icc 1 T, (crewAssign p g t : ℝ) * ρ g t) * z j p) =
      ∑ g : G, ∑ t ∈ Finset.Icc 1 T,
        ρ g t * (∑ j : Fin J, ∑ p : CrewRoute (crews j), (crewAssign p g t : ℝ) * z j p) := by
    have h1 : ∀ j, (∑ p : CrewRoute (crews j),
        (∑ g : G, ∑ t ∈ Finset.Icc 1 T, (crewAssign p g t : ℝ) * ρ g t) * z j p) =
        ∑ g : G, ∑ t ∈ Finset.Icc 1 T,
          ∑ p : CrewRoute (crews j), ρ g t * ((crewAssign p g t : ℝ) * z j p) := fun j ↦ by
      simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun g _ ↦ ?_; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun p _ ↦ by ring
    simp_rw [h1]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ ↦ ?_; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ ?_; simp_rw [← Finset.mul_sum]
  have hfire :
      (∑ g : G, ∑ q : FirePlan (fires g),
        (∑ t ∈ Finset.Icc 1 T, (fireDemand q t : ℝ) * ρ g t) * y g q) =
      ∑ g : G, ∑ t ∈ Finset.Icc 1 T,
        ρ g t * (∑ q : FirePlan (fires g), (fireDemand q t : ℝ) * y g q) := by
    refine Finset.sum_congr rfl fun g _ ↦ ?_; simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
  have hlink :
      (∑ g : G, ∑ t ∈ Finset.Icc 1 T, ρ g t *
        (∑ j : Fin J, ∑ p : CrewRoute (crews j), (crewAssign p g t : ℝ) * z j p -
         ∑ q : FirePlan (fires g), (fireDemand q t : ℝ) * y g q)) =
      (∑ g : G, ∑ t ∈ Finset.Icc 1 T,
        ρ g t * (∑ j : Fin J, ∑ p : CrewRoute (crews j), (crewAssign p g t : ℝ) * z j p)) -
      (∑ g : G, ∑ t ∈ Finset.Icc 1 T,
        ρ g t * (∑ q : FirePlan (fires g), (fireDemand q t : ℝ) * y g q)) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
  rw [hπ, hσ, hcrew, hfire, hlink]; ring

/-- LP weak duality for the restricted master problem. -/
theorem rmp_weak_duality {T J : ℕ} {G : Type*} [Fintype G]
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J)
    (P' : ∀ j : Fin J, Finset (CrewRoute (crews j)))
    (Q' : ∀ g : G, Finset (FirePlan (fires g)))
    (z : ∀ j : Fin J, CrewRoute (crews j) → ℝ) (y : ∀ g : G, FirePlan (fires g) → ℝ)
    (ρ : G → ℕ → ℝ) (σ : G → ℝ) (π : Fin J → ℝ)
    (hPrimal : IsRmpFeasible crews fires P' Q' z y)
    (hDual : IsRmpDualFeasible crews fires P' Q' ρ σ π) :
    ∑ g : G, σ g + ∑ j : Fin J, π j ≤ setPartitionObj crews fires z y := by
  rw [isRmpFeasible_def] at hPrimal
  rcases hPrimal with ⟨hLp, hzout, hyout⟩
  have hlink := hLp.linking_sub_nonneg
  rw [isSetPartitionLPFeasible_def] at hLp
  rcases hLp with ⟨hy1, hz1, _, hz0, hy0⟩
  rw [isRmpDualFeasible_def] at hDual
  rcases hDual with ⟨hρ, hCrew, hFire⟩
  have hid := reducedCost_lagrangian_identity crews fires z y ρ σ π
  have hσ_eq : (∑ g : G, σ g * (∑ q : FirePlan (fires g), y g q)) = ∑ g : G, σ g :=
    Finset.sum_congr rfl fun g _ ↦ by rw [hy1 g, mul_one]
  have hπ_eq : (∑ j : Fin J, π j * (∑ p : CrewRoute (crews j), z j p)) = ∑ j : Fin J, π j :=
    Finset.sum_congr rfl fun j _ ↦ by rw [hz1 j, mul_one]
  have hslack : 0 ≤ ∑ g : G, ∑ t ∈ Finset.Icc 1 T, ρ g t *
      (∑ j : Fin J, ∑ p : CrewRoute (crews j), (crewAssign p g t : ℝ) * z j p -
       ∑ q : FirePlan (fires g), (fireDemand q t : ℝ) * y g q) :=
    Finset.sum_nonneg fun g _ ↦ Finset.sum_nonneg fun t ht ↦ mul_nonneg (hρ g t ht) (hlink g ht)
  have hrc : 0 ≤ ∑ j : Fin J, ∑ p : CrewRoute (crews j), crewReducedCost crews ρ π j p * z j p +
      ∑ g : G, ∑ q : FirePlan (fires g), fireReducedCost fires ρ σ g q * y g q := by
    refine add_nonneg (Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun p _ ↦ ?_)
      (Finset.sum_nonneg fun g _ ↦ Finset.sum_nonneg fun q _ ↦ ?_)
    · by_cases hp : p ∈ P' j
      · exact mul_nonneg (hCrew j p hp) (hz0 j p)
      · rw [hzout j p hp, mul_zero]
    · by_cases hq : q ∈ Q' g
      · exact mul_nonneg (hFire g q hq) (hy0 g q)
      · rw [hyout g q hq, mul_zero]
  rw [hσ_eq, hπ_eq] at hid; linarith

/-- LP weak duality for the full two-sided set-partitioning relaxation. -/
theorem lp_weak_duality {T J : ℕ} {G : Type*} [Fintype G]
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J)
    (z : ∀ j : Fin J, CrewRoute (crews j) → ℝ) (y : ∀ g : G, FirePlan (fires g) → ℝ)
    (ρ : G → ℕ → ℝ) (σ : G → ℝ) (π : Fin J → ℝ)
    (hPrimal : IsSetPartitionLPFeasible crews fires z y)
    (hρ : ∀ g : G, ∀ t ∈ Finset.Icc 1 T, 0 ≤ ρ g t)
    (hCrew : ∀ j : Fin J, ∀ p : CrewRoute (crews j), 0 ≤ crewReducedCost crews ρ π j p)
    (hFire : ∀ g : G, ∀ q : FirePlan (fires g), 0 ≤ fireReducedCost fires ρ σ g q) :
    ∑ g : G, σ g + ∑ j : Fin J, π j ≤ setPartitionObj crews fires z y := by
  exact rmp_weak_duality crews fires (fun _ ↦ Finset.univ) (fun _ ↦ Finset.univ) z y ρ σ π
    ⟨hPrimal, fun _ _ h ↦ absurd (Finset.mem_univ _) h,
      fun _ _ h ↦ absurd (Finset.mem_univ _) h⟩
    ⟨hρ, fun j p _ ↦ hCrew j p, fun g q _ ↦ hFire g q⟩

/-- Exact two-sided column generation optimality certificate: if `(ρ, σ, π)` with `ρ ≥ 0`
achieves primal-dual objective equality with `(z, y)` and all crew and fire reduced costs are
nonnegative, then `(z, y)` achieves objective at most that of any LP-feasible solution
`(z', y')`. -/
theorem twoSidedCG_optimal_of_nonneg_reducedCost {T J : ℕ} {G : Type*} [Fintype G]
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J)
    (z : ∀ j : Fin J, CrewRoute (crews j) → ℝ) (y : ∀ g : G, FirePlan (fires g) → ℝ)
    (ρ : G → ℕ → ℝ) (σ : G → ℝ) (π : Fin J → ℝ)
    (hρ : ∀ g : G, ∀ t ∈ Finset.Icc 1 T, 0 ≤ ρ g t)
    (hObjEq : setPartitionObj crews fires z y = ∑ g : G, σ g + ∑ j : Fin J, π j)
    (hCrew : ∀ j : Fin J, ∀ p : CrewRoute (crews j), 0 ≤ crewReducedCost crews ρ π j p)
    (hFire : ∀ g : G, ∀ q : FirePlan (fires g), 0 ≤ fireReducedCost fires ρ σ g q)
    {z' : ∀ j : Fin J, CrewRoute (crews j) → ℝ}
    {y' : ∀ g : G, FirePlan (fires g) → ℝ}
    (hFeas' : IsSetPartitionLPFeasible crews fires z' y') :
    setPartitionObj crews fires z y ≤ setPartitionObj crews fires z' y' := by
  rw [hObjEq]; exact lp_weak_duality crews fires z' y' ρ σ π hFeas' hρ hCrew hFire

/-- When two-sided column generation terminates with nonnegative reduced costs and primal-dual
equality on `RMP(P', Q')`, the restricted primal solution attains `setPartitionLPVal`. -/
theorem setPartitionObj_eq_setPartitionLPVal_of_nonneg_reducedCost
    {T J : ℕ} {G : Type*} [Fintype G]
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J)
    (P' : ∀ j : Fin J, Finset (CrewRoute (crews j)))
    (Q' : ∀ g : G, Finset (FirePlan (fires g)))
    (z : ∀ j : Fin J, CrewRoute (crews j) → ℝ) (y : ∀ g : G, FirePlan (fires g) → ℝ)
    (ρ : G → ℕ → ℝ) (σ : G → ℝ) (π : Fin J → ℝ)
    (hRmp : IsRmpFeasible crews fires P' Q' z y)
    (hρ : ∀ g : G, ∀ t ∈ Finset.Icc 1 T, 0 ≤ ρ g t)
    (hObjEq : setPartitionObj crews fires z y = ∑ g : G, σ g + ∑ j : Fin J, π j)
    (hCrew : ∀ j : Fin J, ∀ p : CrewRoute (crews j), 0 ≤ crewReducedCost crews ρ π j p)
    (hFire : ∀ g : G, ∀ q : FirePlan (fires g), 0 ≤ fireReducedCost fires ρ σ g q) :
    setPartitionObj crews fires z y = setPartitionLPVal crews fires := by
  apply le_antisymm _ (setPartitionLPVal_le_of_feasible hRmp.toSetPartitionLPFeasible)
  rw [setPartitionLPVal_def]
  refine le_csInf ⟨setPartitionObj crews fires z y, z, y, hRmp.toSetPartitionLPFeasible, rfl⟩ ?_
  rintro _ ⟨z', y', hFeas', rfl⟩
  exact twoSidedCG_optimal_of_nonneg_reducedCost crews fires z y ρ σ π
    hρ hObjEq hCrew hFire hFeas'

/-! ### 3. Column Addition Progress and Finite Termination Bound -/

/-- Strict column addition progress: under RMP dual feasibility, any column with strictly negative
reduced cost cannot already belong to `P'` or `Q'`. -/
theorem neg_reducedCost_notMem_restricted {T J : ℕ} {G : Type*} [Fintype G]
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J)
    (P' : ∀ j : Fin J, Finset (CrewRoute (crews j)))
    (Q' : ∀ g : G, Finset (FirePlan (fires g)))
    (ρ : G → ℕ → ℝ) (σ : G → ℝ) (π : Fin J → ℝ)
    (hDual : IsRmpDualFeasible crews fires P' Q' ρ σ π) :
    (∀ j : Fin J, ∀ p : CrewRoute (crews j), crewReducedCost crews ρ π j p < 0 → p ∉ P' j) ∧
    (∀ g : G, ∀ q : FirePlan (fires g), fireReducedCost fires ρ σ g q < 0 → q ∉ Q' g) := by
  rw [isRmpDualFeasible_def] at hDual
  exact ⟨fun j p hneg hp ↦ absurd (hDual.2.1 j p hp) (not_le_of_gt hneg),
    fun g q hneg hq ↦ absurd (hDual.2.2 g q hq) (not_le_of_gt hneg)⟩

/-- Total number of active columns in the restricted master problem `(P', Q')`. -/
def totalRestrictedCols {T J : ℕ} {G : Type*} [Fintype G]
    {crews : Fin J → CrewSpec T G} {fires : G → FireSpec T J}
    (P' : ∀ j : Fin J, Finset (CrewRoute (crews j)))
    (Q' : ∀ g : G, Finset (FirePlan (fires g))) : ℕ :=
  (∑ j : Fin J, (P' j).card) + (∑ g : G, (Q' g).card)

/-- Definitional formula for `totalRestrictedCols`. -/
theorem totalRestrictedCols_def {T J : ℕ} {G : Type*} [Fintype G]
    {crews : Fin J → CrewSpec T G} {fires : G → FireSpec T J}
    (P' : ∀ j : Fin J, Finset (CrewRoute (crews j)))
    (Q' : ∀ g : G, Finset (FirePlan (fires g))) :
    totalRestrictedCols P' Q' = (∑ j : Fin J, (P' j).card) + (∑ g : G, (Q' g).card) := by rfl

/-- Total number of columns in the full set-partitioning formulation. -/
noncomputable def totalFullCols {T J : ℕ} {G : Type*} [Fintype G]
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J) : ℕ :=
  (∑ j : Fin J, Fintype.card (CrewRoute (crews j))) +
    (∑ g : G, Fintype.card (FirePlan (fires g)))

/-- Definitional formula for `totalFullCols`. -/
theorem totalFullCols_def {T J : ℕ} {G : Type*} [Fintype G]
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J) :
    totalFullCols crews fires =
      (∑ j : Fin J, Fintype.card (CrewRoute (crews j))) +
        (∑ g : G, Fintype.card (FirePlan (fires g))) := by rfl

/-- The active column count in any restricted master problem is bounded above by `totalFullCols`.
-/
theorem totalRestrictedCols_le_totalFullCols {T J : ℕ} {G : Type*} [Fintype G]
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J)
    (P' : ∀ j : Fin J, Finset (CrewRoute (crews j)))
    (Q' : ∀ g : G, Finset (FirePlan (fires g))) :
    totalRestrictedCols P' Q' ≤ totalFullCols crews fires := by
  rw [totalRestrictedCols_def, totalFullCols_def]
  exact Nat.add_le_add (Finset.sum_le_sum fun j _ ↦ Finset.card_le_univ (P' j))
    (Finset.sum_le_sum fun g _ ↦ Finset.card_le_univ (Q' g))

private theorem totalRestrictedCols_lt_insert_crew {T J : ℕ} {G : Type*} [Fintype G]
    {crews : Fin J → CrewSpec T G} {fires : G → FireSpec T J}
    (P' : ∀ j : Fin J, Finset (CrewRoute (crews j)))
    (Q' : ∀ g : G, Finset (FirePlan (fires g)))
    (j₀ : Fin J) [DecidableEq (CrewRoute (crews j₀))] (p₀ : CrewRoute (crews j₀))
    (hp : p₀ ∉ P' j₀) :
    totalRestrictedCols P' Q' <
      totalRestrictedCols (Function.update P' j₀ (insert p₀ (P' j₀))) Q' := by
  simp only [totalRestrictedCols_def]
  refine Nat.add_lt_add_right (Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨j₀, Finset.mem_univ j₀, ?_⟩) _
  · by_cases hj : j = j₀
    · subst hj; rw [Function.update_self, Finset.card_insert_of_notMem hp]; exact Nat.le_succ _
    · rw [Function.update_of_ne hj]
  · rw [Function.update_self, Finset.card_insert_of_notMem hp]; exact Nat.lt_succ_self _

private theorem totalRestrictedCols_lt_insert_fire {T J : ℕ} {G : Type*} [Fintype G]
    [DecidableEq G] {crews : Fin J → CrewSpec T G} {fires : G → FireSpec T J}
    (P' : ∀ j : Fin J, Finset (CrewRoute (crews j)))
    (Q' : ∀ g : G, Finset (FirePlan (fires g)))
    (g₀ : G) [DecidableEq (FirePlan (fires g₀))] (q₀ : FirePlan (fires g₀))
    (hq : q₀ ∉ Q' g₀) :
    totalRestrictedCols P' Q' <
      totalRestrictedCols P' (Function.update Q' g₀ (insert q₀ (Q' g₀))) := by
  simp only [totalRestrictedCols_def]
  refine Nat.add_lt_add_left (Finset.sum_lt_sum (fun g _ ↦ ?_) ⟨g₀, Finset.mem_univ g₀, ?_⟩) _
  · by_cases hg : g = g₀
    · subst hg; rw [Function.update_self, Finset.card_insert_of_notMem hq]; exact Nat.le_succ _
    · rw [Function.update_of_ne hg]
  · rw [Function.update_self, Finset.card_insert_of_notMem hq]; exact Nat.lt_succ_self _

/-- Inserting a negative-reduced-cost crew route strictly increases the active column count. -/
theorem restricted_total_card_lt_of_neg_crewReducedCost {T J : ℕ} {G : Type*} [Fintype G]
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J)
    (P' : ∀ j : Fin J, Finset (CrewRoute (crews j)))
    (Q' : ∀ g : G, Finset (FirePlan (fires g)))
    (ρ : G → ℕ → ℝ) (σ : G → ℝ) (π : Fin J → ℝ)
    (hDual : IsRmpDualFeasible crews fires P' Q' ρ σ π)
    (j₀ : Fin J) [DecidableEq (CrewRoute (crews j₀))] (p₀ : CrewRoute (crews j₀))
    (hneg : crewReducedCost crews ρ π j₀ p₀ < 0) :
    totalRestrictedCols P' Q' <
      totalRestrictedCols (Function.update P' j₀ (insert p₀ (P' j₀))) Q' := by
  exact totalRestrictedCols_lt_insert_crew P' Q' j₀ p₀
    ((neg_reducedCost_notMem_restricted crews fires P' Q' ρ σ π hDual).1 j₀ p₀ hneg)

/-- Inserting a negative-reduced-cost fire suppression plan strictly increases the active column
count. -/
theorem restricted_total_card_lt_of_neg_fireReducedCost {T J : ℕ} {G : Type*} [Fintype G]
    [DecidableEq G] (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J)
    (P' : ∀ j : Fin J, Finset (CrewRoute (crews j)))
    (Q' : ∀ g : G, Finset (FirePlan (fires g)))
    (ρ : G → ℕ → ℝ) (σ : G → ℝ) (π : Fin J → ℝ)
    (hDual : IsRmpDualFeasible crews fires P' Q' ρ σ π)
    (g₀ : G) [DecidableEq (FirePlan (fires g₀))] (q₀ : FirePlan (fires g₀))
    (hneg : fireReducedCost fires ρ σ g₀ q₀ < 0) :
    totalRestrictedCols P' Q' <
      totalRestrictedCols P' (Function.update Q' g₀ (insert q₀ (Q' g₀))) := by
  exact totalRestrictedCols_lt_insert_fire P' Q' g₀ q₀
    ((neg_reducedCost_notMem_restricted crews fires P' Q' ρ σ π hDual).2 g₀ q₀ hneg)

/-! ### 4. Farkas Dual Extreme Rays and Infeasibility Recovery (Algorithm 1, Step 3) -/

/-- Homogeneous dual recession-ray feasibility for `RMP(P', Q')`: `ρ ≥ 0` on `{1, ..., T}`,
`∑_{g, t} A_{pgt} ρ_{gt} + π_j ≤ 0` for `p ∈ P' j`, and `-∑_t B_{qt} ρ_{gt} + σ_g ≤ 0` for
`q ∈ Q' g`. -/
def IsRmpDualRay {T J : ℕ} {G : Type*} [Fintype G]
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J)
    (P' : ∀ j : Fin J, Finset (CrewRoute (crews j)))
    (Q' : ∀ g : G, Finset (FirePlan (fires g)))
    (ρ : G → ℕ → ℝ) (σ : G → ℝ) (π : Fin J → ℝ) : Prop :=
  (∀ g : G, ∀ t ∈ Finset.Icc 1 T, 0 ≤ ρ g t) ∧
  (∀ j : Fin J, ∀ p ∈ P' j,
    ∑ g : G, ∑ t ∈ Finset.Icc 1 T, (crewAssign p g t : ℝ) * ρ g t + π j ≤ 0) ∧
  (∀ g : G, ∀ q ∈ Q' g,
    -∑ t ∈ Finset.Icc 1 T, (fireDemand q t : ℝ) * ρ g t + σ g ≤ 0)

/-- Definitional characterization of `IsRmpDualRay`. -/
theorem isRmpDualRay_def {T J : ℕ} {G : Type*} [Fintype G]
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J)
    (P' : ∀ j : Fin J, Finset (CrewRoute (crews j)))
    (Q' : ∀ g : G, Finset (FirePlan (fires g)))
    (ρ : G → ℕ → ℝ) (σ : G → ℝ) (π : Fin J → ℝ) :
    IsRmpDualRay crews fires P' Q' ρ σ π ↔
      (∀ g : G, ∀ t ∈ Finset.Icc 1 T, 0 ≤ ρ g t) ∧
      (∀ j : Fin J, ∀ p ∈ P' j,
        ∑ g : G, ∑ t ∈ Finset.Icc 1 T, (crewAssign p g t : ℝ) * ρ g t + π j ≤ 0) ∧
      (∀ g : G, ∀ q ∈ Q' g,
        -∑ t ∈ Finset.Icc 1 T, (fireDemand q t : ℝ) * ρ g t + σ g ≤ 0) := by exact Iff.rfl

private theorem dualRay_homogeneous_identity {T J : ℕ} {G : Type*} [Fintype G]
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J)
    (z : ∀ j : Fin J, CrewRoute (crews j) → ℝ)
    (y : ∀ g : G, FirePlan (fires g) → ℝ)
    (ρ : G → ℕ → ℝ) (σ : G → ℝ) (π : Fin J → ℝ) :
    ∑ g : G, σ g * (∑ q : FirePlan (fires g), y g q) +
      ∑ j : Fin J, π j * (∑ p : CrewRoute (crews j), z j p) +
      ∑ g : G, ∑ t ∈ Finset.Icc 1 T, ρ g t *
        (∑ j : Fin J, ∑ p : CrewRoute (crews j), (crewAssign p g t : ℝ) * z j p -
         ∑ q : FirePlan (fires g), (fireDemand q t : ℝ) * y g q) =
      ∑ j : Fin J, ∑ p : CrewRoute (crews j),
        (∑ g : G, ∑ t ∈ Finset.Icc 1 T, (crewAssign p g t : ℝ) * ρ g t + π j) * z j p +
      ∑ g : G, ∑ q : FirePlan (fires g),
        (-∑ t ∈ Finset.Icc 1 T, (fireDemand q t : ℝ) * ρ g t + σ g) * y g q := by
  have hid := reducedCost_lagrangian_identity crews fires z y ρ σ π
  have hc : (∑ j : Fin J, ∑ p : CrewRoute (crews j), crewReducedCost crews ρ π j p * z j p) =
      (∑ j : Fin J, ∑ p : CrewRoute (crews j), crewRouteCost p * z j p) -
      ∑ j : Fin J, ∑ p : CrewRoute (crews j),
        (∑ g : G, ∑ t ∈ Finset.Icc 1 T, (crewAssign p g t : ℝ) * ρ g t + π j) * z j p := by
    have hp : ∀ j (p : CrewRoute (crews j)), crewReducedCost crews ρ π j p * z j p =
        crewRouteCost p * z j p -
          (∑ g : G, ∑ t ∈ Finset.Icc 1 T, (crewAssign p g t : ℝ) * ρ g t + π j) * z j p :=
      fun j p ↦ by rw [crewReducedCost_def]; ring
    simp_rw [hp, Finset.sum_sub_distrib]
  have hf : (∑ g : G, ∑ q : FirePlan (fires g), fireReducedCost fires ρ σ g q * y g q) =
      (∑ g : G, ∑ q : FirePlan (fires g), firePlanCost q * y g q) -
      ∑ g : G, ∑ q : FirePlan (fires g),
        (-∑ t ∈ Finset.Icc 1 T, (fireDemand q t : ℝ) * ρ g t + σ g) * y g q := by
    have hq : ∀ g (q : FirePlan (fires g)), fireReducedCost fires ρ σ g q * y g q =
        firePlanCost q * y g q -
          (-∑ t ∈ Finset.Icc 1 T, (fireDemand q t : ℝ) * ρ g t + σ g) * y g q := fun g q ↦ by
      rw [fireReducedCost_def]; ring
    simp_rw [hq, Finset.sum_sub_distrib]
  rw [hc, hf, setPartitionObj_def] at hid; linarith

/-- Farkas / dual-extreme-ray infeasibility certificate for the restricted master problem: if
`(ρ, σ, π)` satisfies the homogeneous dual ray inequalities on `(P', Q')` with strictly positive
dual objective `∑_g σ_g + ∑_j π_j > 0`, then `RMP(P', Q')` is infeasible. -/
theorem rmp_infeasible_of_dual_ray {T J : ℕ} {G : Type*} [Fintype G]
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J)
    (P' : ∀ j : Fin J, Finset (CrewRoute (crews j)))
    (Q' : ∀ g : G, Finset (FirePlan (fires g)))
    (ρ : G → ℕ → ℝ) (σ : G → ℝ) (π : Fin J → ℝ)
    (hRay : IsRmpDualRay crews fires P' Q' ρ σ π)
    (hPos : 0 < ∑ g : G, σ g + ∑ j : Fin J, π j) :
    ¬∃ z y, IsRmpFeasible crews fires P' Q' z y := by
  rintro ⟨z, y, hPrimal⟩
  rw [isRmpFeasible_def] at hPrimal
  rcases hPrimal with ⟨hLp, hzout, hyout⟩
  have hlink := hLp.linking_sub_nonneg
  rw [isSetPartitionLPFeasible_def] at hLp
  rcases hLp with ⟨hy1, hz1, _, hz0, hy0⟩
  rw [isRmpDualRay_def] at hRay
  rcases hRay with ⟨hρ, hCrew, hFire⟩
  have hid := dualRay_homogeneous_identity crews fires z y ρ σ π
  have hσ_eq : (∑ g : G, σ g * (∑ q : FirePlan (fires g), y g q)) = ∑ g : G, σ g :=
    Finset.sum_congr rfl fun g _ ↦ by rw [hy1 g, mul_one]
  have hπ_eq : (∑ j : Fin J, π j * (∑ p : CrewRoute (crews j), z j p)) = ∑ j : Fin J, π j :=
    Finset.sum_congr rfl fun j _ ↦ by rw [hz1 j, mul_one]
  have hslack : 0 ≤ ∑ g : G, ∑ t ∈ Finset.Icc 1 T, ρ g t *
      (∑ j : Fin J, ∑ p : CrewRoute (crews j), (crewAssign p g t : ℝ) * z j p -
       ∑ q : FirePlan (fires g), (fireDemand q t : ℝ) * y g q) :=
    Finset.sum_nonneg fun g _ ↦ Finset.sum_nonneg fun t ht ↦ mul_nonneg (hρ g t ht) (hlink g ht)
  have hrhs : ∑ j : Fin J, ∑ p : CrewRoute (crews j),
        (∑ g : G, ∑ t ∈ Finset.Icc 1 T, (crewAssign p g t : ℝ) * ρ g t + π j) * z j p +
      ∑ g : G, ∑ q : FirePlan (fires g),
        (-∑ t ∈ Finset.Icc 1 T, (fireDemand q t : ℝ) * ρ g t + σ g) * y g q ≤ 0 := by
    refine add_nonpos (Finset.sum_nonpos fun j _ ↦ Finset.sum_nonpos fun p _ ↦ ?_)
      (Finset.sum_nonpos fun g _ ↦ Finset.sum_nonpos fun q _ ↦ ?_)
    · by_cases hp : p ∈ P' j
      · exact mul_nonpos_of_nonpos_of_nonneg (hCrew j p hp) (hz0 j p)
      · rw [hzout j p hp, mul_zero]
    · by_cases hq : q ∈ Q' g
      · exact mul_nonpos_of_nonpos_of_nonneg (hFire g q hq) (hy0 g q)
      · rw [hyout g q hq, mul_zero]
  rw [hσ_eq, hπ_eq] at hid; linarith

/-- Full-problem Farkas infeasibility certificate: if an improving dual ray holds across all
crew routes and fire suppression plans, the full set-partitioning LP relaxation is infeasible. -/
theorem lp_infeasible_of_dual_ray {T J : ℕ} {G : Type*} [Fintype G]
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J)
    (ρ : G → ℕ → ℝ) (σ : G → ℝ) (π : Fin J → ℝ)
    (hρ : ∀ g : G, ∀ t ∈ Finset.Icc 1 T, 0 ≤ ρ g t)
    (hCrew : ∀ j : Fin J, ∀ p : CrewRoute (crews j),
      ∑ g : G, ∑ t ∈ Finset.Icc 1 T, (crewAssign p g t : ℝ) * ρ g t + π j ≤ 0)
    (hFire : ∀ g : G, ∀ q : FirePlan (fires g),
      -∑ t ∈ Finset.Icc 1 T, (fireDemand q t : ℝ) * ρ g t + σ g ≤ 0)
    (hPos : 0 < ∑ g : G, σ g + ∑ j : Fin J, π j) :
    ¬∃ z y, IsSetPartitionLPFeasible crews fires z y := by
  rintro ⟨z, y, hLp⟩
  exact rmp_infeasible_of_dual_ray crews fires (fun _ ↦ Finset.univ) (fun _ ↦ Finset.univ) ρ σ π
    ⟨hρ, fun j p _ ↦ hCrew j p, fun g q _ ↦ hFire g q⟩ hPos
    ⟨z, y, hLp, fun _ _ h ↦ absurd (Finset.mem_univ _) h,
      fun _ _ h ↦ absurd (Finset.mem_univ _) h⟩

/-- Any crew route violating the homogeneous dual-ray inequality cannot belong to `P' j`, so
inserting it strictly increases `totalRestrictedCols`. -/
theorem restricted_total_card_lt_of_crew_ray_violation {T J : ℕ} {G : Type*} [Fintype G]
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J)
    (P' : ∀ j : Fin J, Finset (CrewRoute (crews j)))
    (Q' : ∀ g : G, Finset (FirePlan (fires g)))
    (ρ : G → ℕ → ℝ) (σ : G → ℝ) (π : Fin J → ℝ)
    (hRay : IsRmpDualRay crews fires P' Q' ρ σ π)
    (j₀ : Fin J) [DecidableEq (CrewRoute (crews j₀))] (p₀ : CrewRoute (crews j₀))
    (hViol : 0 < ∑ g : G, ∑ t ∈ Finset.Icc 1 T, (crewAssign p₀ g t : ℝ) * ρ g t + π j₀) :
    totalRestrictedCols P' Q' <
      totalRestrictedCols (Function.update P' j₀ (insert p₀ (P' j₀))) Q' := by
  rw [isRmpDualRay_def] at hRay
  exact totalRestrictedCols_lt_insert_crew P' Q' j₀ p₀ fun hp ↦
    absurd (hRay.2.1 j₀ p₀ hp) (not_le_of_gt hViol)

/-- Any fire suppression plan violating the homogeneous dual-ray inequality cannot belong to
`Q' g`, so inserting it strictly increases `totalRestrictedCols`. -/
theorem restricted_total_card_lt_of_fire_ray_violation {T J : ℕ} {G : Type*} [Fintype G]
    [DecidableEq G] (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J)
    (P' : ∀ j : Fin J, Finset (CrewRoute (crews j)))
    (Q' : ∀ g : G, Finset (FirePlan (fires g)))
    (ρ : G → ℕ → ℝ) (σ : G → ℝ) (π : Fin J → ℝ)
    (hRay : IsRmpDualRay crews fires P' Q' ρ σ π)
    (g₀ : G) [DecidableEq (FirePlan (fires g₀))] (q₀ : FirePlan (fires g₀))
    (hViol : 0 < -∑ t ∈ Finset.Icc 1 T, (fireDemand q₀ t : ℝ) * ρ g₀ t + σ g₀) :
    totalRestrictedCols P' Q' <
      totalRestrictedCols P' (Function.update Q' g₀ (insert q₀ (Q' g₀))) := by
  rw [isRmpDualRay_def] at hRay
  exact totalRestrictedCols_lt_insert_fire P' Q' g₀ q₀ fun hq ↦
    absurd (hRay.2.2 g₀ q₀ hq) (not_le_of_gt hViol)

/-- Big-`M'` ray-scaling progress for crew pricing: if `(ρ, σ, π)` is a dual ray of `RMP(P', Q')`,
`0 < α` is any positive ray scale factor (such as `M' / ‖(σ, π, ρ)‖₁`), and a crew route `p₀`
with `0 ≤ crewRouteCost p₀` has strictly negative reduced cost under the scaled duals
`(α • ρ, α • π)`, then `p₀` violates the ray inequality and strictly expands `(P', Q')`. -/
theorem restricted_total_card_lt_of_scaled_ray_crewReducedCost {T J : ℕ} {G : Type*} [Fintype G]
    (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J)
    (P' : ∀ j : Fin J, Finset (CrewRoute (crews j)))
    (Q' : ∀ g : G, Finset (FirePlan (fires g)))
    (ρ : G → ℕ → ℝ) (σ : G → ℝ) (π : Fin J → ℝ)
    (hRay : IsRmpDualRay crews fires P' Q' ρ σ π)
    {α : ℝ} (hα : 0 < α)
    (j₀ : Fin J) [DecidableEq (CrewRoute (crews j₀))] (p₀ : CrewRoute (crews j₀))
    (hCost : 0 ≤ crewRouteCost p₀)
    (hneg : crewReducedCost crews (fun g t ↦ α * ρ g t) (fun j ↦ α * π j) j₀ p₀ < 0) :
    totalRestrictedCols P' Q' <
      totalRestrictedCols (Function.update P' j₀ (insert p₀ (P' j₀))) Q' := by
  refine restricted_total_card_lt_of_crew_ray_violation crews fires P' Q' ρ σ π hRay j₀ p₀ ?_
  rw [crewReducedCost_def] at hneg
  have hmul : (∑ g : G, ∑ t ∈ Finset.Icc 1 T, (crewAssign p₀ g t : ℝ) * (α * ρ g t)) =
      α * ∑ g : G, ∑ t ∈ Finset.Icc 1 T, (crewAssign p₀ g t : ℝ) * ρ g t := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ ↦ by ring
  rw [hmul] at hneg
  have hprod : 0 < α * (∑ g : G, ∑ t ∈ Finset.Icc 1 T, (crewAssign p₀ g t : ℝ) * ρ g t + π j₀) :=
    by linarith
  exact pos_of_mul_pos_right hprod hα.le

/-- Big-`M'` ray-scaling progress for fire pricing: if `(ρ, σ, π)` is a dual ray of `RMP(P', Q')`,
`0 < α` is any positive ray scale factor, and a fire suppression plan `q₀` with
`0 ≤ firePlanCost q₀` has strictly negative reduced cost under `(α • ρ, α • σ)`, then `q₀`
violates the ray inequality and strictly expands `(P', Q')`. -/
theorem restricted_total_card_lt_of_scaled_ray_fireReducedCost {T J : ℕ} {G : Type*} [Fintype G]
    [DecidableEq G] (crews : Fin J → CrewSpec T G) (fires : G → FireSpec T J)
    (P' : ∀ j : Fin J, Finset (CrewRoute (crews j)))
    (Q' : ∀ g : G, Finset (FirePlan (fires g)))
    (ρ : G → ℕ → ℝ) (σ : G → ℝ) (π : Fin J → ℝ)
    (hRay : IsRmpDualRay crews fires P' Q' ρ σ π)
    {α : ℝ} (hα : 0 < α)
    (g₀ : G) [DecidableEq (FirePlan (fires g₀))] (q₀ : FirePlan (fires g₀))
    (hCost : 0 ≤ firePlanCost q₀)
    (hneg : fireReducedCost fires (fun g t ↦ α * ρ g t) (fun g ↦ α * σ g) g₀ q₀ < 0) :
    totalRestrictedCols P' Q' <
      totalRestrictedCols P' (Function.update Q' g₀ (insert q₀ (Q' g₀))) := by
  refine restricted_total_card_lt_of_fire_ray_violation crews fires P' Q' ρ σ π hRay g₀ q₀ ?_
  rw [fireReducedCost_def] at hneg
  have hmul : (∑ t ∈ Finset.Icc 1 T, (fireDemand q₀ t : ℝ) * (α * ρ g₀ t)) =
      α * ∑ t ∈ Finset.Icc 1 T, (fireDemand q₀ t : ℝ) * ρ g₀ t := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ ↦ by ring
  rw [hmul] at hneg
  have hprod : 0 < α * (-∑ t ∈ Finset.Icc 1 T, (fireDemand q₀ t : ℝ) * ρ g₀ t + σ g₀) := by
    linarith
  exact pos_of_mul_pos_right hprod hα.le

end Papers.arxiv_2605_04510
