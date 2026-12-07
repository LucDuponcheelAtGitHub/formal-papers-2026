module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcel Jackiewicz, Adam Kasperski, Pawel
   Zielinski, "Recoverable robust representatives selection problem under interval continuous
   budgeted uncertainty", arXiv:2608.15836, https://arxiv.org/abs/2608.15836. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.Order.Bounds.Defs
public import TauCeti.Analysis.Convex.Polyhedron.Extreme

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Problem formulation and linear-programming polyhedra for RR-RS

Core definitions for the recoverable robust representatives selection problem under interval
continuous budgeted uncertainty (`arXiv:2608.15836`, Sections 1, 2, 3, and 5). All problem
carriers, feasible sets, uncertainty sets, objective specifications, and adversarial LP polyhedra
are parameterized over an arbitrary linearly ordered field `K` (instantiating simultaneously to `ℝ`
and `ℚ`).

## Main definitions

* `RRRSInstance`: input instance of RR-RS (`n` nonempty groups `T_i` of size `m_i ≥ 1`, recovery
  threshold `r ≤ n`, nonnegative costs `C`, `cNom`, deviations `delta`, and budget `gamma`).
* `firstStageSet`, `neighborhood`, `relaxedNeighborhood`: first-stage feasible set `X`,
  second-stage neighborhood `X(x, r)`, and its LP relaxation `X'(x, r)`.
* `inclusionNeighborhood`, `exclusionNeighborhood`, `symmDiffNeighborhood`: the three standard
  recovery neighborhoods (element-inclusion, element-exclusion, and element-symmetric difference).
* `uncertaintySet`, `unboundedUncertaintySet`: bounded (`U(Γ)`) and unbounded (`U_∞(Γ)`) interval
  continuous budgeted uncertainty sets.
* `IsIncrementalVal`, `IsAdversarialVal`, `IsRRRSVal`, `IsOptimalRRRS`: exact min/max/min
  specifications for RR-RS and its unbounded counterpart.
* `advPolyhedron`, `unboundedAdvPolyhedron`: `TauCeti.polyhedron` representations of the
  adversarial LPs (Eqs. (15)–(20) and Eqs. (50)–(55)).

## Main results

* `inclusionNeighborhood_eq`, `exclusionNeighborhood_eq`, `symmDiffNeighborhood_eq`: exact
  equivalences reducing all three standard recovery neighborhoods to `X(x, r)` with `r = n - k`
  (inclusion/exclusion) and `r = n - k / 2` (symmetric difference).
* `symmDiffNeighborhood_ne_sub_two_mul_counterexample`: concrete counterexample showing that the
  formula `r = n - 2k` stated in Section 1 for the symmetric-difference neighborhood does not match
  `X_sym(x, k)` when `n = 2`, `m_1 = m_2 = 2`, and `k = 1`.
-/

public section

namespace Papers.arxiv_2608_15836

/-- An instance of the recoverable robust representatives selection (RR-RS) problem over a scalar
type `K` (Section 1 of `arXiv:2608.15836`). -/
structure RRRSInstance (K : Type*) [LE K] [Zero K] where
  /-- Number of item groups `n ≥ 1`. -/
  n : ℕ
  /-- Standing assumption that there is at least one group. -/
  hn : 0 < n
  /-- Sizes `m_i ≥ 1` of the item groups `T_i`. -/
  m : Fin n → ℕ
  /-- Every group `T_i` is nonempty (`m_i ≥ 1`). -/
  hm : ∀ i, 0 < m i
  /-- Recovery threshold `r ∈ {0, ..., n}`. -/
  r : ℕ
  /-- Upper bound `r ≤ n`. -/
  hr : r ≤ n
  /-- First-stage item costs `C_{ij} ≥ 0`. -/
  C : ∀ i : Fin n, Fin (m i) → K
  /-- Nonnegativity of first-stage costs. -/
  hC : ∀ i j, 0 ≤ C i j
  /-- Nominal second-stage item costs `c_{ij} ≥ 0`. -/
  cNom : ∀ i : Fin n, Fin (m i) → K
  /-- Nonnegativity of nominal second-stage costs. -/
  hcNom : ∀ i j, 0 ≤ cNom i j
  /-- Maximum second-stage cost deviations `Δ_{ij} ≥ 0`. -/
  delta : ∀ i : Fin n, Fin (m i) → K
  /-- Nonnegativity of deviations. -/
  hdelta : ∀ i j, 0 ≤ delta i j
  /-- Continuous uncertainty budget `Γ ≥ 0`. -/
  gamma : K
  /-- Nonnegativity of the uncertainty budget. -/
  hgamma : 0 ≤ gamma

section BasicCarriers

variable {K : Type*} [LE K] [Zero K]

/-- Index type for all items across all groups `T_1, ..., T_n`. -/
abbrev ItemIdx (inst : RRRSInstance K) : Type :=
  Σ i : Fin inst.n, Fin (inst.m i)

/-- Total number of items `N = ∑ i, m_i`. -/
def RRRSInstance.totalItems (inst : RRRSInstance K) : ℕ :=
  ∑ i : Fin inst.n, inst.m i

/-- Maximum group size `m = max_{i ∈ [n]} m_i`. -/
def RRRSInstance.maxGroupSize (inst : RRRSInstance K) : ℕ :=
  Finset.univ.sup inst.m

/-- Minimum group size `m_min = min_{i ∈ [n]} m_i`. -/
def RRRSInstance.minGroupSize (inst : RRRSInstance K) : ℕ :=
  (Finset.univ.image inst.m).min' (by
    have : Nonempty (Fin inst.n) := ⟨⟨0, inst.hn⟩⟩
    exact Finset.univ_nonempty.image inst.m)

/-- Total number of items equals the cardinality of `ItemIdx inst`. -/
theorem card_itemIdx (inst : RRRSInstance K) :
    Fintype.card (ItemIdx inst) = inst.totalItems := by
  simp [RRRSInstance.totalItems]

/-- Every group size is bounded above by `maxGroupSize`. -/
theorem RRRSInstance.le_maxGroupSize (inst : RRRSInstance K) (i : Fin inst.n) :
    inst.m i ≤ inst.maxGroupSize :=
  Finset.le_sup (f := inst.m) (Finset.mem_univ i)

/-- `maxGroupSize` is strictly positive. -/
theorem RRRSInstance.maxGroupSize_pos (inst : RRRSInstance K) :
    0 < inst.maxGroupSize :=
  lt_of_lt_of_le (inst.hm ⟨0, inst.hn⟩) (inst.le_maxGroupSize ⟨0, inst.hn⟩)

/-- `maxGroupSize` is attained by some group `i`. -/
theorem RRRSInstance.exists_eq_maxGroupSize (inst : RRRSInstance K) :
    ∃ i : Fin inst.n, inst.m i = inst.maxGroupSize := by
  have : Nonempty (Fin inst.n) := ⟨⟨0, inst.hn⟩⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty inst.m
  exact ⟨i, hi.symm⟩

/-- `minGroupSize` is a lower bound on every group size. -/
theorem RRRSInstance.minGroupSize_le (inst : RRRSInstance K) (i : Fin inst.n) :
    inst.minGroupSize ≤ inst.m i :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem inst.m (Finset.mem_univ i))

/-- `minGroupSize` is attained by some group `i`. -/
theorem RRRSInstance.exists_eq_minGroupSize (inst : RRRSInstance K) :
    ∃ i : Fin inst.n, inst.m i = inst.minGroupSize := by
  have hmem := Finset.min'_mem (Finset.univ.image inst.m) (by
    have : Nonempty (Fin inst.n) := ⟨⟨0, inst.hn⟩⟩
    exact Finset.univ_nonempty.image inst.m)
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
  exact ⟨i, hi⟩

/-- `minGroupSize` is strictly positive. -/
theorem RRRSInstance.minGroupSize_pos (inst : RRRSInstance K) :
    0 < inst.minGroupSize := by
  obtain ⟨i, hi⟩ := inst.exists_eq_minGroupSize
  simpa [hi] using inst.hm i

/-- `minGroupSize` is at most `maxGroupSize`. -/
theorem RRRSInstance.minGroupSize_le_maxGroupSize (inst : RRRSInstance K) :
    inst.minGroupSize ≤ inst.maxGroupSize :=
  (inst.minGroupSize_le ⟨0, inst.hn⟩).trans (inst.le_maxGroupSize ⟨0, inst.hn⟩)

/-- First-stage cost vector indexed by `ItemIdx inst`. -/
def firstStageCostVec (inst : RRRSInstance K) : ItemIdx inst → K :=
  fun p ↦ inst.C p.1 p.2

/-- Nominal second-stage cost vector indexed by `ItemIdx inst`. -/
def nomCostVec (inst : RRRSInstance K) : ItemIdx inst → K :=
  fun p ↦ inst.cNom p.1 p.2

/-- Maximum deviation vector indexed by `ItemIdx inst`. -/
def devVec (inst : RRRSInstance K) : ItemIdx inst → K :=
  fun p ↦ inst.delta p.1 p.2

/-- Coordinate evaluation of `firstStageCostVec`. -/
theorem firstStageCostVec_apply (inst : RRRSInstance K) (p : ItemIdx inst) :
    firstStageCostVec inst p = inst.C p.1 p.2 := by rfl

/-- Coordinate evaluation of `nomCostVec`. -/
theorem nomCostVec_apply (inst : RRRSInstance K) (p : ItemIdx inst) :
    nomCostVec inst p = inst.cNom p.1 p.2 := by rfl

/-- Coordinate evaluation of `devVec`. -/
theorem devVec_apply (inst : RRRSInstance K) (p : ItemIdx inst) :
    devVec inst p = inst.delta p.1 p.2 := by rfl

end BasicCarriers

section FeasibleSets

variable {K : Type*} [Field K] [LinearOrder K]

/-- Inner product of two item-indexed vectors over `K`. -/
def itemDot (inst : RRRSInstance K) (a b : ItemIdx inst → K) : K :=
  ∑ p : ItemIdx inst, a p * b p

/-- Number of shared items `∑_{i, j} x_{ij} y_{ij}` between two vectors. -/
def overlap (inst : RRRSInstance K) (x y : ItemIdx inst → K) : K :=
  itemDot inst x y

/-- First-stage feasible set `X` of binary vectors selecting exactly one item per group. -/
def firstStageSet (inst : RRRSInstance K) : Set (ItemIdx inst → K) :=
  {x | (∀ p, x p = 0 ∨ x p = 1) ∧ ∀ i : Fin inst.n, ∑ j : Fin (inst.m i), x ⟨i, j⟩ = 1}

/-- Indicator vector of a choice function selecting one item per group. -/
def choiceToVec (inst : RRRSInstance K) (σ : ∀ i : Fin inst.n, Fin (inst.m i)) :
    ItemIdx inst → K :=
  fun p ↦ if p.2 = σ p.1 then 1 else 0

/-- Coordinate evaluation of `choiceToVec`. -/
theorem choiceToVec_apply (inst : RRRSInstance K) (σ : ∀ i : Fin inst.n, Fin (inst.m i))
    (p : ItemIdx inst) :
    choiceToVec inst σ p = if p.2 = σ p.1 then 1 else 0 := by rfl

/-- Every choice vector lies in `firstStageSet inst`. -/
theorem choiceToVec_mem_firstStageSet (inst : RRRSInstance K)
    (σ : ∀ i : Fin inst.n, Fin (inst.m i)) :
    choiceToVec inst σ ∈ firstStageSet inst := by
  refine ⟨fun p ↦ ?_, fun i ↦ ?_⟩
  · by_cases h : p.2 = σ p.1
    · exact Or.inr (by simp [choiceToVec, h])
    · exact Or.inl (by simp [choiceToVec, h])
  · simp [choiceToVec]

/-- `firstStageSet inst` is nonempty. -/
theorem firstStageSet_nonempty (inst : RRRSInstance K) :
    (firstStageSet inst).Nonempty :=
  ⟨choiceToVec inst (fun i ↦ ⟨0, inst.hm i⟩), choiceToVec_mem_firstStageSet inst _⟩

/-- Every vector in `firstStageSet inst` has total sum `n`. -/
theorem sum_eq_n_of_mem_firstStageSet {inst : RRRSInstance K} {x : ItemIdx inst → K}
    (hx : x ∈ firstStageSet inst) :
    ∑ p : ItemIdx inst, x p = (inst.n : K) := by
  rw [Fintype.sum_sigma]
  simp [hx.2]

/-- Second-stage binary neighborhood `X(x, r)`. -/
def neighborhood (inst : RRRSInstance K) (x : ItemIdx inst → K) (r : ℕ) :
    Set (ItemIdx inst → K) :=
  {y | y ∈ firstStageSet inst ∧ (r : K) ≤ overlap inst x y}

/-- Relaxed second-stage neighborhood `X'(x, r)` (Section 2). -/
def relaxedNeighborhood (inst : RRRSInstance K) (x : ItemIdx inst → K) (r : ℕ) :
    Set (ItemIdx inst → K) :=
  {y | (∀ p, 0 ≤ y p ∧ y p ≤ 1) ∧
    (∀ i : Fin inst.n, ∑ j : Fin (inst.m i), y ⟨i, j⟩ = 1) ∧
    (r : K) ≤ overlap inst x y}

/-- Element-inclusion neighborhood: at most `k` new items added to `x`. -/
def inclusionNeighborhood (inst : RRRSInstance K) (x : ItemIdx inst → K) (k : ℕ) :
    Set (ItemIdx inst → K) :=
  {y | y ∈ firstStageSet inst ∧ ∑ p : ItemIdx inst, (1 - x p) * y p ≤ (k : K)}

/-- Element-exclusion neighborhood: at most `k` items removed from `x`. -/
def exclusionNeighborhood (inst : RRRSInstance K) (x : ItemIdx inst → K) (k : ℕ) :
    Set (ItemIdx inst → K) :=
  {y | y ∈ firstStageSet inst ∧ ∑ p : ItemIdx inst, x p * (1 - y p) ≤ (k : K)}

/-- Element-symmetric-difference neighborhood: `x` and `y` differ in at most `k` items. -/
def symmDiffNeighborhood (inst : RRRSInstance K) (x : ItemIdx inst → K) (k : ℕ) :
    Set (ItemIdx inst → K) :=
  {y | y ∈ firstStageSet inst ∧ ∑ p : ItemIdx inst, |x p - y p| ≤ (k : K)}

/-- Interval continuous budgeted uncertainty set `U(Γ)` (Section 1). -/
def uncertaintySet (inst : RRRSInstance K) : Set (ItemIdx inst → K) :=
  {c | ∃ δ : ItemIdx inst → K,
    (∀ p, 0 ≤ δ p ∧ δ p ≤ inst.delta p.1 p.2) ∧
    (∑ p : ItemIdx inst, δ p ≤ inst.gamma) ∧
    ∀ p, c p = inst.cNom p.1 p.2 + δ p}

/-- Unbounded interval continuous budgeted uncertainty set `U_∞(Γ)` (Section 5, `Δ = ∞`). -/
def unboundedUncertaintySet (inst : RRRSInstance K) : Set (ItemIdx inst → K) :=
  {c | ∃ δ : ItemIdx inst → K,
    (∀ p, 0 ≤ δ p) ∧
    (∑ p : ItemIdx inst, δ p ≤ inst.gamma) ∧
    ∀ p, c p = inst.cNom p.1 p.2 + δ p}

/-- Nominal cost vector always belongs to `uncertaintySet inst`. -/
theorem nomCostVec_mem_uncertaintySet (inst : RRRSInstance K) :
    nomCostVec inst ∈ uncertaintySet inst :=
  ⟨0, fun p ↦ ⟨le_rfl, inst.hdelta p.1 p.2⟩, by simp [inst.hgamma], fun p ↦ by simp [nomCostVec]⟩

/-- Nominal cost vector always belongs to `unboundedUncertaintySet inst`. -/
theorem nomCostVec_mem_unboundedUncertaintySet (inst : RRRSInstance K) :
    nomCostVec inst ∈ unboundedUncertaintySet inst :=
  ⟨0, fun _ ↦ le_rfl, by simp [inst.hgamma], fun p ↦ by simp [nomCostVec]⟩

/-- Optimal value specification for the inner incremental problem `\min_{y ∈ X(x, r)} cᵀy`. -/
def IsIncrementalVal (inst : RRRSInstance K) (x c : ItemIdx inst → K) (v : K) : Prop :=
  IsLeast ((fun y ↦ itemDot inst c y) '' neighborhood inst x inst.r) v

/-- Optimal value specification for the adversarial problem `\max_{c ∈ U(Γ)} \min_{y} cᵀy`. -/
def IsAdversarialVal (inst : RRRSInstance K) (x : ItemIdx inst → K) (v : K) : Prop :=
  IsGreatest {w | ∃ c ∈ uncertaintySet inst, IsIncrementalVal inst x c w} v

/-- Optimal value specification for the three-level RR-RS problem. -/
def IsRRRSVal (inst : RRRSInstance K) (v : K) : Prop :=
  IsLeast {w | ∃ x ∈ firstStageSet inst, ∃ adv,
    IsAdversarialVal inst x adv ∧ w = itemDot inst (firstStageCostVec inst) x + adv} v

/-- Specification that `x` is an optimal first-stage solution to RR-RS with optimal value `v`. -/
def IsOptimalRRRS (inst : RRRSInstance K) (x : ItemIdx inst → K) (v : K) : Prop :=
  x ∈ firstStageSet inst ∧
  ∃ adv, IsAdversarialVal inst x adv ∧
    v = itemDot inst (firstStageCostVec inst) x + adv ∧
    IsRRRSVal inst v

/-- Optimal value specification for the unbounded adversarial problem (`Δ = ∞`, Section 5). -/
def IsUnboundedAdversarialVal (inst : RRRSInstance K) (x : ItemIdx inst → K) (v : K) : Prop :=
  IsGreatest {w | ∃ c ∈ unboundedUncertaintySet inst, IsIncrementalVal inst x c w} v

/-- Optimal value specification for the unbounded RR-RS problem (Section 5). -/
def IsUnboundedRRRSVal (inst : RRRSInstance K) (v : K) : Prop :=
  IsLeast {w | ∃ x ∈ firstStageSet inst, ∃ adv,
    IsUnboundedAdversarialVal inst x adv ∧
    w = itemDot inst (firstStageCostVec inst) x + adv} v

/-- Specification that `x` is an optimal first-stage solution to the unbounded RR-RS problem. -/
def IsOptimalUnboundedRRRS (inst : RRRSInstance K) (x : ItemIdx inst → K) (v : K) : Prop :=
  x ∈ firstStageSet inst ∧
  ∃ adv, IsUnboundedAdversarialVal inst x adv ∧
    v = itemDot inst (firstStageCostVec inst) x + adv ∧
    IsUnboundedRRRSVal inst v

end FeasibleSets

section OrderedFieldResults

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Every binary vector in `firstStageSet inst` is uniquely represented by a choice function. -/
theorem existsUnique_choice_of_mem_firstStageSet {inst : RRRSInstance K}
    {x : ItemIdx inst → K} (hx : x ∈ firstStageSet inst) :
    ∃! σ : ∀ i : Fin inst.n, Fin (inst.m i), x = choiceToVec inst σ := by
  have hex : ∀ i : Fin inst.n, ∃ j : Fin (inst.m i), x ⟨i, j⟩ = 1 := by
    intro i
    by_contra h
    push Not at h
    have hzero : ∀ j : Fin (inst.m i), x ⟨i, j⟩ = 0 := fun j ↦
      (hx.1 ⟨i, j⟩).resolve_right (h j)
    have hsum := hx.2 i
    simp [hzero] at hsum
  choose σ hσ using hex
  have huniq_in_group : ∀ i j, x ⟨i, j⟩ = 1 → j = σ i := by
    intro i j hj
    by_contra hne
    have hge : (2 : K) ≤ ∑ k : Fin (inst.m i), x ⟨i, k⟩ := by
      have hsub : ({j, σ i} : Finset (Fin (inst.m i))) ⊆ Finset.univ := Finset.subset_univ _
      have hnonneg : ∀ k ∈ (Finset.univ : Finset (Fin (inst.m i))), 0 ≤ x ⟨i, k⟩ := by
        intro k _
        rcases hx.1 ⟨i, k⟩ with h0 | h1 <;> linarith
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k hk _ ↦ hnonneg k hk)
      rw [Finset.sum_pair hne, hj, hσ i] at hle
      linarith
    linarith [hx.2 i]
  refine ⟨σ, ?_, ?_⟩
  · funext ⟨i, j⟩
    by_cases h : j = σ i
    · subst h
      simp [choiceToVec, hσ i]
    · simp only [choiceToVec, h, ↓reduceIte]
      exact (hx.1 ⟨i, j⟩).resolve_right (fun h1 ↦ h (huniq_in_group i j h1))
  · intro τ hτ
    funext i
    have h1 : x ⟨i, τ i⟩ = 1 := by simp [hτ, choiceToVec]
    exact huniq_in_group i (τ i) h1

/-- Every binary solution in `neighborhood` lies in `relaxedNeighborhood`. -/
theorem neighborhood_subset_relaxedNeighborhood (inst : RRRSInstance K)
    (x : ItemIdx inst → K) (r : ℕ) :
    neighborhood inst x r ⊆ relaxedNeighborhood inst x r := by
  intro y hy
  refine ⟨fun p ↦ ?_, hy.1.2, hy.2⟩
  rcases hy.1.1 p with h0 | h1
  · exact ⟨by linarith, by linarith⟩
  · exact ⟨by linarith, by linarith⟩

/-- Any first-stage solution belongs to its own neighborhood whenever `r ≤ n`. -/
theorem self_mem_neighborhood {inst : RRRSInstance K} {x : ItemIdx inst → K}
    (hx : x ∈ firstStageSet inst) {r : ℕ} (hr : r ≤ inst.n) :
    x ∈ neighborhood inst x r := by
  refine ⟨hx, ?_⟩
  have hsq : ∀ p, x p * x p = x p := fun p ↦ by
    rcases hx.1 p with h0 | h1
    · simp [h0]
    · simp [h1]
  have hov : overlap inst x x = (inst.n : K) := by
    simp only [overlap, itemDot, hsq]
    exact sum_eq_n_of_mem_firstStageSet hx
  rw [hov]
  exact_mod_cast hr

/-- Overlap between two binary vectors in `firstStageSet inst` is a natural number at most `n`. -/
theorem overlap_eq_natCast_of_mem_firstStageSet {inst : RRRSInstance K}
    {x y : ItemIdx inst → K} (hx : x ∈ firstStageSet inst) (hy : y ∈ firstStageSet inst) :
    ∃ s : ℕ, s ≤ inst.n ∧ overlap inst x y = (s : K) := by
  classical
  obtain ⟨σ, hσ, _⟩ := existsUnique_choice_of_mem_firstStageSet hx
  obtain ⟨τ, hτ, _⟩ := existsUnique_choice_of_mem_firstStageSet hy
  refine ⟨(Finset.univ.filter (fun i : Fin inst.n ↦ σ i = τ i)).card, ?_, ?_⟩
  · exact (Finset.card_le_univ _).trans (by simp)
  · subst hσ; subst hτ
    simp only [overlap, itemDot, Fintype.sum_sigma, choiceToVec]
    have hinner : ∀ i : Fin inst.n,
        ∑ j : Fin (inst.m i),
          (if j = σ i then (1 : K) else 0) * (if j = τ i then 1 else 0) =
          if σ i = τ i then 1 else 0 := by
      intro i
      rw [Finset.sum_eq_single (σ i)]
      · by_cases h : σ i = τ i <;> simp [h]
      · intro j _ hne
        simp [hne]
      · intro h
        exact absurd (Finset.mem_univ _) h
    simp only [hinner, Finset.sum_boole]

/-- Element-inclusion neighborhood with bound `k` equals `X(x, n - k)` (Section 1). -/
theorem inclusionNeighborhood_eq {inst : RRRSInstance K} {x : ItemIdx inst → K}
    (hx : x ∈ firstStageSet inst) (k : ℕ) :
    inclusionNeighborhood inst x k = neighborhood inst x (inst.n - k) := by
  ext y
  simp only [inclusionNeighborhood, neighborhood, Set.mem_ofPred_eq]
  constructor <;> rintro ⟨hy, hle⟩ <;> refine ⟨hy, ?_⟩
  · have hsum : ∑ p : ItemIdx inst, (1 - x p) * y p = (inst.n : K) - overlap inst x y := by
      have : ∀ p, (1 - x p) * y p = y p - x p * y p := fun p ↦ by ring
      simp only [this, Finset.sum_sub_distrib, sum_eq_n_of_mem_firstStageSet hy]
      rfl
    obtain ⟨s, _, hs⟩ := overlap_eq_natCast_of_mem_firstStageSet hx hy
    rw [hsum, hs] at hle
    rw [hs]
    have hnat : inst.n - k ≤ s := by
      have hk : (inst.n : K) ≤ (s : K) + (k : K) := by linarith
      have hkn : inst.n ≤ s + k := by exact_mod_cast hk
      omega
    exact_mod_cast hnat
  · have hsum : ∑ p : ItemIdx inst, (1 - x p) * y p = (inst.n : K) - overlap inst x y := by
      have : ∀ p, (1 - x p) * y p = y p - x p * y p := fun p ↦ by ring
      simp only [this, Finset.sum_sub_distrib, sum_eq_n_of_mem_firstStageSet hy]
      rfl
    obtain ⟨s, _, hs⟩ := overlap_eq_natCast_of_mem_firstStageSet hx hy
    rw [hs] at hle
    rw [hsum, hs]
    have hnat : inst.n - k ≤ s := by exact_mod_cast hle
    have hkn : (inst.n : K) ≤ (s : K) + (k : K) := by exact_mod_cast (by omega : inst.n ≤ s + k)
    linarith

/-- Element-exclusion neighborhood with bound `k` equals `X(x, n - k)` (Section 1). -/
theorem exclusionNeighborhood_eq {inst : RRRSInstance K} {x : ItemIdx inst → K}
    (hx : x ∈ firstStageSet inst) (k : ℕ) :
    exclusionNeighborhood inst x k = neighborhood inst x (inst.n - k) := by
  ext y
  simp only [exclusionNeighborhood, neighborhood, Set.mem_ofPred_eq]
  constructor <;> rintro ⟨hy, hle⟩ <;> refine ⟨hy, ?_⟩
  · have hsum : ∑ p : ItemIdx inst, x p * (1 - y p) = (inst.n : K) - overlap inst x y := by
      have : ∀ p, x p * (1 - y p) = x p - x p * y p := fun p ↦ by ring
      simp only [this, Finset.sum_sub_distrib, sum_eq_n_of_mem_firstStageSet hx]
      rfl
    obtain ⟨s, _, hs⟩ := overlap_eq_natCast_of_mem_firstStageSet hx hy
    rw [hsum, hs] at hle
    rw [hs]
    have hnat : inst.n - k ≤ s := by
      have hk : (inst.n : K) ≤ (s : K) + (k : K) := by linarith
      have hkn : inst.n ≤ s + k := by exact_mod_cast hk
      omega
    exact_mod_cast hnat
  · have hsum : ∑ p : ItemIdx inst, x p * (1 - y p) = (inst.n : K) - overlap inst x y := by
      have : ∀ p, x p * (1 - y p) = x p - x p * y p := fun p ↦ by ring
      simp only [this, Finset.sum_sub_distrib, sum_eq_n_of_mem_firstStageSet hx]
      rfl
    obtain ⟨s, _, hs⟩ := overlap_eq_natCast_of_mem_firstStageSet hx hy
    rw [hs] at hle
    rw [hsum, hs]
    have hnat : inst.n - k ≤ s := by exact_mod_cast hle
    have hkn : (inst.n : K) ≤ (s : K) + (k : K) := by exact_mod_cast (by omega : inst.n ≤ s + k)
    linarith

/-- Element-symmetric-difference neighborhood with bound `k` equals `X(x, n - k / 2)`
(sharpening `r = n - 2k` in Section 1 of `arXiv:2608.15836`). -/
theorem symmDiffNeighborhood_eq {inst : RRRSInstance K} {x : ItemIdx inst → K}
    (hx : x ∈ firstStageSet inst) (k : ℕ) :
    symmDiffNeighborhood inst x k = neighborhood inst x (inst.n - k / 2) := by
  ext y
  simp only [symmDiffNeighborhood, neighborhood, Set.mem_ofPred_eq]
  have habs_sum : ∀ {z : ItemIdx inst → K}, z ∈ firstStageSet inst →
      ∑ p : ItemIdx inst, |x p - z p| = 2 * ((inst.n : K) - overlap inst x z) := by
    intro z hz
    have hpt : ∀ p, |x p - z p| = x p + z p - 2 * (x p * z p) := fun p ↦ by
      rcases hx.1 p with hx0 | hx1
      · rcases hz.1 p with hz0 | hz1
        · simp [hx0, hz0]
        · simp [hx0, hz1]
      · rcases hz.1 p with hz0 | hz1
        · simp [hx1, hz0]
        · simp [hx1, hz1]; ring
    simp only [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_eq_n_of_mem_firstStageSet hx, sum_eq_n_of_mem_firstStageSet hz]
    unfold overlap itemDot
    ring
  constructor <;> rintro ⟨hy, hle⟩ <;> refine ⟨hy, ?_⟩
  · obtain ⟨s, hsn, hs⟩ := overlap_eq_natCast_of_mem_firstStageSet hx hy
    rw [habs_sum hy, hs] at hle
    rw [hs]
    have h2 : 2 * (inst.n - s) ≤ k := by
      have hcast : ((2 * (inst.n - s) : ℕ) : K) ≤ (k : K) := by
        rw [Nat.cast_mul, Nat.cast_sub hsn]
        norm_num
        linarith
      exact_mod_cast hcast
    exact_mod_cast (by omega : inst.n - k / 2 ≤ s)
  · obtain ⟨s, hsn, hs⟩ := overlap_eq_natCast_of_mem_firstStageSet hx hy
    rw [hs] at hle
    rw [habs_sum hy, hs]
    have hnat : inst.n - k / 2 ≤ s := by exact_mod_cast hle
    have h2 : 2 * (inst.n - s) ≤ k := by omega
    have hcast : ((2 * (inst.n - s) : ℕ) : K) ≤ (k : K) := by exact_mod_cast h2
    rw [Nat.cast_mul, Nat.cast_sub hsn] at hcast
    norm_num at hcast
    linarith

/-- Concrete counterexample showing that the formula `r = n - 2k` stated in Section 1 of
`arXiv:2608.15836` (line 113) for the element-symmetric-difference neighborhood fails on
`n = 2`, `m_1 = m_2 = 2`, `k = 1`: `X_sym(x, 1)` excludes solutions differing in one group
(symmetric difference `2`), whereas `X(x, 2 - 2 * 1) = X(x, 0)` includes them. -/
theorem symmDiffNeighborhood_ne_sub_two_mul_counterexample :
    ∃ (inst : RRRSInstance ℚ) (x : ItemIdx inst → ℚ),
      x ∈ firstStageSet inst ∧
      inst.n = 2 ∧
      (∀ i, inst.m i = 2) ∧
      symmDiffNeighborhood inst x 1 ≠ neighborhood inst x (inst.n - 2 * 1) := by
  let inst : RRRSInstance ℚ :=
    { n := 2
      hn := Nat.zero_lt_two
      m := fun _ ↦ 2
      hm := fun _ ↦ Nat.zero_lt_two
      r := 0
      hr := Nat.zero_le 2
      C := fun _ _ ↦ 1
      hC := fun _ _ ↦ by norm_num
      cNom := fun _ _ ↦ 1
      hcNom := fun _ _ ↦ by norm_num
      delta := fun _ _ ↦ 1
      hdelta := fun _ _ ↦ by norm_num
      gamma := 1
      hgamma := by norm_num }
  let x := choiceToVec inst (fun _ ↦ ⟨0, Nat.zero_lt_two⟩)
  let y := choiceToVec inst
    (fun i ↦ if i.val = 0 then ⟨1, Nat.one_lt_two⟩ else ⟨0, Nat.zero_lt_two⟩)
  refine ⟨inst, x, choiceToVec_mem_firstStageSet inst _, rfl, fun _ ↦ rfl, ?_⟩
  intro heq
  have hx_mem : x ∈ firstStageSet inst := choiceToVec_mem_firstStageSet inst _
  have hy_first : y ∈ firstStageSet inst := choiceToVec_mem_firstStageSet inst _
  have hy_mem : y ∈ neighborhood inst x (inst.n - 2 * 1) := by
    refine ⟨hy_first, ?_⟩
    have hzero : (inst.n - 2 * 1 : ℕ) = 0 := rfl
    rw [hzero, Nat.cast_zero]
    unfold overlap itemDot
    refine Finset.sum_nonneg fun p _ ↦ mul_nonneg ?_ ?_
    · rcases hx_mem.1 p with h0 | h1 <;> linarith
    · rcases hy_first.1 p with h0 | h1 <;> linarith
  have hy_sym : y ∈ symmDiffNeighborhood inst x 1 := heq ▸ hy_mem
  rw [symmDiffNeighborhood_eq hx_mem 1] at hy_sym
  have hov : overlap inst x y = 1 := by
    simp only [overlap, itemDot, Fintype.sum_sigma, x, y, choiceToVec, inst,
      Fin.sum_univ_two]
    norm_num
  have hge := hy_sym.2
  rw [hov] at hge
  have h2 : (inst.n - 1 / 2 : ℕ) = 2 := rfl
  rw [h2] at hge
  norm_num at hge

/-- Every scenario in `uncertaintySet inst` is nonnegative. -/
theorem nonneg_of_mem_uncertaintySet {inst : RRRSInstance K} {c : ItemIdx inst → K}
    (hc : c ∈ uncertaintySet inst) (p : ItemIdx inst) :
    0 ≤ c p := by
  obtain ⟨δ, hδ, _, hc_eq⟩ := hc
  rw [hc_eq p]
  exact add_nonneg (inst.hcNom p.1 p.2) (hδ p).1

/-- Every scenario in `unboundedUncertaintySet inst` is nonnegative. -/
theorem nonneg_of_mem_unboundedUncertaintySet {inst : RRRSInstance K} {c : ItemIdx inst → K}
    (hc : c ∈ unboundedUncertaintySet inst) (p : ItemIdx inst) :
    0 ≤ c p := by
  obtain ⟨δ, hδ, _, hc_eq⟩ := hc
  rw [hc_eq p]
  exact add_nonneg (inst.hcNom p.1 p.2) (hδ p)

end OrderedFieldResults

section MIPAndPolyhedraDefs

variable {K : Type*} [Field K] [LinearOrder K]

/-- Objective function of MIP. -/
def mipObj (inst : RRRSInstance K) (x y α : ItemIdx inst → K) (β : K) : K :=
  itemDot inst (firstStageCostVec inst) x +
  itemDot inst (nomCostVec inst) y +
  itemDot inst (devVec inst) α +
  β * inst.gamma

/-- Feasibility predicate for MIP (Eqs. (8)–(14)). -/
def MipFeasible (inst : RRRSInstance K) (x y α : ItemIdx inst → K) (β : K) : Prop :=
  x ∈ firstStageSet inst ∧
  (∀ i : Fin inst.n, ∑ j : Fin (inst.m i), y ⟨i, j⟩ = 1) ∧
  (inst.r : K) ≤ overlap inst x y ∧
  (∀ p, 0 ≤ y p ∧ y p ≤ β + α p) ∧
  (∀ p, 0 ≤ α p) ∧
  0 ≤ β

/-- Variable index type for the adversarial LP (Eqs. (15)–(20)):
`y` variables (`inl`), `α` variables (`inr (inl)`), and `β` (`inr (inr ())`). -/
abbrev AdvVar (inst : RRRSInstance K) : Type :=
  ItemIdx inst ⊕ ItemIdx inst ⊕ Unit

/-- Extract the `y` component of an adversarial LP variable vector. -/
def advY {inst : RRRSInstance K} (z : AdvVar inst → K) (p : ItemIdx inst) : K :=
  z (Sum.inl p)

/-- Extract the `α` component of an adversarial LP variable vector. -/
def advAlpha {inst : RRRSInstance K} (z : AdvVar inst → K) (p : ItemIdx inst) : K :=
  z (Sum.inr (Sum.inl p))

/-- Extract the `β` component of an adversarial LP variable vector. -/
def advBeta {inst : RRRSInstance K} (z : AdvVar inst → K) : K :=
  z (Sum.inr (Sum.inr ()))

/-- Pack `(y, α, β)` into an adversarial LP variable vector. -/
def advPack {inst : RRRSInstance K} (y α : ItemIdx inst → K) (β : K) : AdvVar inst → K
  | Sum.inl p => y p
  | Sum.inr (Sum.inl p) => α p
  | Sum.inr (Sum.inr ()) => β

@[simp]
theorem advY_pack {inst : RRRSInstance K} (y α : ItemIdx inst → K) (β : K) (p : ItemIdx inst) :
    advY (advPack y α β) p = y p := by rfl

@[simp]
theorem advAlpha_pack {inst : RRRSInstance K} (y α : ItemIdx inst → K) (β : K)
    (p : ItemIdx inst) :
    advAlpha (advPack y α β) p = α p := by rfl

@[simp]
theorem advBeta_pack {inst : RRRSInstance K} (y α : ItemIdx inst → K) (β : K) :
    advBeta (advPack y α β) = β := by rfl

@[simp]
theorem advPack_eta {inst : RRRSInstance K} (z : AdvVar inst → K) :
    advPack (advY z) (advAlpha z) (advBeta z) = z := by
  funext v
  rcases v with p | (p | ⟨⟩) <;> rfl

/-- Constraint index type for the adversarial LP (Eqs. (16)–(20))
written in `TauCeti.polyhedron` half-space form `c j ≤ f j z`. -/
inductive AdvCon (inst : RRRSInstance K) : Type
  /-- Lower half-space `1 ≤ ∑_j y_{ij}` of equality constraint. -/
  | eqPos (i : Fin inst.n)
  /-- Upper half-space `-1 ≤ -∑_j y_{ij}` of equality constraint. -/
  | eqNeg (i : Fin inst.n)
  /-- Cardinality constraint `r ≤ ∑_{ij} x_{ij} y_{ij}`. -/
  | card
  /-- Bound constraint `0 ≤ α_{ij} + β - y_{ij}`. -/
  | bound (p : ItemIdx inst)
  /-- Nonnegativity `0 ≤ y_{ij}`. -/
  | yNonneg (p : ItemIdx inst)
  /-- Nonnegativity `0 ≤ α_{ij}`. -/
  | alphaNonneg (p : ItemIdx inst)
  /-- Nonnegativity `0 ≤ β`. -/
  | betaNonneg

/-- `AdvCon inst` has decidable equality. -/
instance instDecidableEqAdvCon (inst : RRRSInstance K) : DecidableEq (AdvCon inst) := by
  let g : AdvCon inst → ℕ × ℕ × ℕ
    | AdvCon.eqPos i => (0, i.1, 0)
    | AdvCon.eqNeg i => (1, i.1, 0)
    | AdvCon.card => (2, 0, 0)
    | AdvCon.bound p => (3, p.1.1, p.2.1)
    | AdvCon.yNonneg p => (4, p.1.1, p.2.1)
    | AdvCon.alphaNonneg p => (5, p.1.1, p.2.1)
    | AdvCon.betaNonneg => (6, 0, 0)
  refine Function.Injective.decidableEq (f := g) ?_
  intro a b h
  cases a <;> cases b <;> simp only [g, Prod.mk.injEq] at h <;> try omega
  all_goals try rfl
  all_goals try (congr 1; exact Fin.ext h.2.1)
  all_goals
    rename_i p₁ p₂
    rcases p₁ with ⟨i₁, j₁⟩
    rcases p₂ with ⟨i₂, j₂⟩
    have hi : i₁ = i₂ := Fin.ext h.2.1
    subst hi
    congr 1
    exact Sigma.ext rfl (heq_of_eq (Fin.ext h.2.2))

/-- `AdvCon inst` is finite. -/
instance instFiniteAdvCon (inst : RRRSInstance K) : Finite (AdvCon inst) := by
  let f : Fin inst.n ⊕ Fin inst.n ⊕ Unit ⊕ ItemIdx inst ⊕ ItemIdx inst ⊕ ItemIdx inst ⊕ Unit →
      AdvCon inst
    | Sum.inl i => AdvCon.eqPos i
    | Sum.inr (Sum.inl i) => AdvCon.eqNeg i
    | Sum.inr (Sum.inr (Sum.inl ())) => AdvCon.card
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl p))) => AdvCon.bound p
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl p)))) => AdvCon.yNonneg p
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl p))))) => AdvCon.alphaNonneg p
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))) => AdvCon.betaNonneg
  refine Finite.of_surjective f ?_
  rintro (i | i | ⟨⟩ | p | p | p | ⟨⟩)
  · exact ⟨Sum.inl i, rfl⟩
  · exact ⟨Sum.inr (Sum.inl i), rfl⟩
  · exact ⟨Sum.inr (Sum.inr (Sum.inl ())), rfl⟩
  · exact ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inl p))), rfl⟩
  · exact ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl p)))), rfl⟩
  · exact ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl p))))), rfl⟩
  · exact ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))), rfl⟩

/-- Linear functionals defining the adversarial LP polyhedron (Eqs. (16)–(20)).
-/
def advDual (inst : RRRSInstance K) (x : ItemIdx inst → K) :
    AdvCon inst → Module.Dual K (AdvVar inst → K)
  | AdvCon.eqPos i =>
      { toFun := fun z ↦ ∑ j : Fin (inst.m i), advY z ⟨i, j⟩
        map_add' := fun z w ↦ by simp [advY, Finset.sum_add_distrib]
        map_smul' := fun c z ↦ by simp [advY, Finset.mul_sum] }
  | AdvCon.eqNeg i =>
      { toFun := fun z ↦ -(∑ j : Fin (inst.m i), advY z ⟨i, j⟩)
        map_add' := fun z w ↦ by
          simp only [advY, Pi.add_apply, Finset.sum_add_distrib]; ring
        map_smul' := fun c z ↦ by simp [advY, Finset.mul_sum] }
  | AdvCon.card =>
      { toFun := fun z ↦ ∑ p : ItemIdx inst, x p * advY z p
        map_add' := fun z w ↦ by simp [advY, mul_add, Finset.sum_add_distrib]
        map_smul' := fun c z ↦ by
          simp only [advY, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ ↦ by ring }
  | AdvCon.bound p =>
      { toFun := fun z ↦ advAlpha z p + advBeta z - advY z p
        map_add' := fun z w ↦ by simp only [advY, advAlpha, advBeta, Pi.add_apply]; ring
        map_smul' := fun c z ↦ by
          simp only [advY, advAlpha, advBeta, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  | AdvCon.yNonneg p =>
      { toFun := fun z ↦ advY z p
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  | AdvCon.alphaNonneg p =>
      { toFun := fun z ↦ advAlpha z p
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  | AdvCon.betaNonneg =>
      { toFun := fun z ↦ advBeta z
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }

@[simp]
theorem advDual_eqPos (inst : RRRSInstance K) (x : ItemIdx inst → K) (i : Fin inst.n)
    (z : AdvVar inst → K) :
    advDual inst x (AdvCon.eqPos i) z = ∑ j : Fin (inst.m i), advY z ⟨i, j⟩ := by rfl

@[simp]
theorem advDual_eqNeg (inst : RRRSInstance K) (x : ItemIdx inst → K) (i : Fin inst.n)
    (z : AdvVar inst → K) :
    advDual inst x (AdvCon.eqNeg i) z = -(∑ j : Fin (inst.m i), advY z ⟨i, j⟩) := by rfl

@[simp]
theorem advDual_card (inst : RRRSInstance K) (x : ItemIdx inst → K) (z : AdvVar inst → K) :
    advDual inst x AdvCon.card z = ∑ p : ItemIdx inst, x p * advY z p := by rfl

@[simp]
theorem advDual_bound (inst : RRRSInstance K) (x : ItemIdx inst → K) (p : ItemIdx inst)
    (z : AdvVar inst → K) :
    advDual inst x (AdvCon.bound p) z = advAlpha z p + advBeta z - advY z p := by rfl

@[simp]
theorem advDual_yNonneg (inst : RRRSInstance K) (x : ItemIdx inst → K) (p : ItemIdx inst)
    (z : AdvVar inst → K) :
    advDual inst x (AdvCon.yNonneg p) z = advY z p := by rfl

@[simp]
theorem advDual_alphaNonneg (inst : RRRSInstance K) (x : ItemIdx inst → K) (p : ItemIdx inst)
    (z : AdvVar inst → K) :
    advDual inst x (AdvCon.alphaNonneg p) z = advAlpha z p := by rfl

@[simp]
theorem advDual_betaNonneg (inst : RRRSInstance K) (x : ItemIdx inst → K) (z : AdvVar inst → K) :
    advDual inst x AdvCon.betaNonneg z = advBeta z := by rfl

/-- Right-hand-side lower bounds `c j` for the adversarial LP polyhedron. -/
def advRhs (inst : RRRSInstance K) : AdvCon inst → K
  | AdvCon.eqPos _ => 1
  | AdvCon.eqNeg _ => -1
  | AdvCon.card => (inst.r : K)
  | AdvCon.bound _ => 0
  | AdvCon.yNonneg _ => 0
  | AdvCon.alphaNonneg _ => 0
  | AdvCon.betaNonneg => 0

@[simp] theorem advRhs_eqPos (inst : RRRSInstance K) (i : Fin inst.n) :
    advRhs inst (AdvCon.eqPos i) = 1 := by rfl
@[simp] theorem advRhs_eqNeg (inst : RRRSInstance K) (i : Fin inst.n) :
    advRhs inst (AdvCon.eqNeg i) = -1 := by rfl
@[simp] theorem advRhs_card (inst : RRRSInstance K) :
    advRhs inst AdvCon.card = (inst.r : K) := by rfl
@[simp] theorem advRhs_bound (inst : RRRSInstance K) (p : ItemIdx inst) :
    advRhs inst (AdvCon.bound p) = 0 := by rfl
@[simp] theorem advRhs_yNonneg (inst : RRRSInstance K) (p : ItemIdx inst) :
    advRhs inst (AdvCon.yNonneg p) = 0 := by rfl
@[simp] theorem advRhs_alphaNonneg (inst : RRRSInstance K) (p : ItemIdx inst) :
    advRhs inst (AdvCon.alphaNonneg p) = 0 := by rfl
@[simp] theorem advRhs_betaNonneg (inst : RRRSInstance K) :
    advRhs inst AdvCon.betaNonneg = 0 := by rfl

/-- Feasible polyhedron of the adversarial LP (Eqs. (15)–(20)) as a
`TauCeti.polyhedron`. -/
def advPolyhedron (inst : RRRSInstance K) (x : ItemIdx inst → K) : Set (AdvVar inst → K) :=
  TauCeti.polyhedron (advDual inst x) (advRhs inst)

/-- Objective of the adversarial LP, including the fixed `Cᵀx` term. -/
def advObj (inst : RRRSInstance K) (x : ItemIdx inst → K) (z : AdvVar inst → K) : K :=
  mipObj inst x (advY z) (advAlpha z) (advBeta z)

/-- Second-stage part of the adversarial LP objective (excluding `Cᵀx`). -/
def advRecourseObj (inst : RRRSInstance K) (z : AdvVar inst → K) : K :=
  itemDot inst (nomCostVec inst) (advY z) +
  itemDot inst (devVec inst) (advAlpha z) +
  advBeta z * inst.gamma

/-- `advObj` decomposes as `Cᵀx + advRecourseObj`. -/
theorem advObj_eq_add (inst : RRRSInstance K) (x : ItemIdx inst → K) (z : AdvVar inst → K) :
    advObj inst x z = itemDot inst (firstStageCostVec inst) x + advRecourseObj inst z := by
  simp only [advObj, mipObj, advRecourseObj]
  ring

/-- Objective function of the unbounded MIP. -/
def unboundedMipObj (inst : RRRSInstance K) (x y : ItemIdx inst → K) (β : K) : K :=
  itemDot inst (firstStageCostVec inst) x +
  itemDot inst (nomCostVec inst) y +
  β * inst.gamma

/-- Feasibility predicate for the unbounded MIP (Eqs. (43)–(49)). -/
def UnboundedMipFeasible (inst : RRRSInstance K) (x y : ItemIdx inst → K) (β : K) : Prop :=
  x ∈ firstStageSet inst ∧
  (∀ i : Fin inst.n, ∑ j : Fin (inst.m i), y ⟨i, j⟩ = 1) ∧
  (inst.r : K) ≤ overlap inst x y ∧
  (∀ p, 0 ≤ y p ∧ y p ≤ β) ∧
  0 ≤ β

/-- Variable index type for the unbounded adversarial LP (Eqs. (50)–(55)):
`y` variables (`inl`) and `β` (`inr ()`). -/
abbrev UnboundedAdvVar (inst : RRRSInstance K) : Type :=
  ItemIdx inst ⊕ Unit

/-- Extract the `y` component of an unbounded adversarial LP vector. -/
def uadvY {inst : RRRSInstance K} (z : UnboundedAdvVar inst → K) (p : ItemIdx inst) : K :=
  z (Sum.inl p)

/-- Extract the `β` component of an unbounded adversarial LP vector. -/
def uadvBeta {inst : RRRSInstance K} (z : UnboundedAdvVar inst → K) : K :=
  z (Sum.inr ())

/-- Pack `(y, β)` into an unbounded adversarial LP vector. -/
def uadvPack {inst : RRRSInstance K} (y : ItemIdx inst → K) (β : K) :
    UnboundedAdvVar inst → K
  | Sum.inl p => y p
  | Sum.inr () => β

@[simp]
theorem uadvY_pack {inst : RRRSInstance K} (y : ItemIdx inst → K) (β : K) (p : ItemIdx inst) :
    uadvY (uadvPack y β) p = y p := by rfl

@[simp]
theorem uadvBeta_pack {inst : RRRSInstance K} (y : ItemIdx inst → K) (β : K) :
    uadvBeta (uadvPack y β) = β := by rfl

@[simp]
theorem uadvPack_eta {inst : RRRSInstance K} (z : UnboundedAdvVar inst → K) :
    uadvPack (uadvY z) (uadvBeta z) = z := by
  funext v
  rcases v with p | ⟨⟩ <;> rfl

/-- Constraint index type for the unbounded adversarial LP (Eqs. (51)–(55)).
-/
inductive UnboundedAdvCon (inst : RRRSInstance K) : Type
  /-- Lower half-space `1 ≤ ∑_j y_{ij}`. -/
  | eqPos (i : Fin inst.n)
  /-- Upper half-space `-1 ≤ -∑_j y_{ij}`. -/
  | eqNeg (i : Fin inst.n)
  /-- Cardinality constraint `r ≤ ∑_{ij} x_{ij} y_{ij}`. -/
  | card
  /-- Upper bound `0 ≤ β - y_{ij}`. -/
  | bound (p : ItemIdx inst)
  /-- Nonnegativity `0 ≤ y_{ij}`. -/
  | yNonneg (p : ItemIdx inst)
  /-- Nonnegativity `0 ≤ β`. -/
  | betaNonneg

/-- `UnboundedAdvCon inst` has decidable equality. -/
instance instDecidableEqUnboundedAdvCon (inst : RRRSInstance K) :
    DecidableEq (UnboundedAdvCon inst) := by
  let g : UnboundedAdvCon inst → ℕ × ℕ × ℕ
    | UnboundedAdvCon.eqPos i => (0, i.1, 0)
    | UnboundedAdvCon.eqNeg i => (1, i.1, 0)
    | UnboundedAdvCon.card => (2, 0, 0)
    | UnboundedAdvCon.bound p => (3, p.1.1, p.2.1)
    | UnboundedAdvCon.yNonneg p => (4, p.1.1, p.2.1)
    | UnboundedAdvCon.betaNonneg => (5, 0, 0)
  refine Function.Injective.decidableEq (f := g) ?_
  intro a b h
  cases a <;> cases b <;> simp only [g, Prod.mk.injEq] at h <;> try omega
  all_goals try rfl
  all_goals try (congr 1; exact Fin.ext h.2.1)
  all_goals
    rename_i p₁ p₂
    rcases p₁ with ⟨i₁, j₁⟩
    rcases p₂ with ⟨i₂, j₂⟩
    have hi : i₁ = i₂ := Fin.ext h.2.1
    subst hi
    congr 1
    exact Sigma.ext rfl (heq_of_eq (Fin.ext h.2.2))

/-- `UnboundedAdvCon inst` is finite. -/
instance instFiniteUnboundedAdvCon (inst : RRRSInstance K) : Finite (UnboundedAdvCon inst) := by
  let f : Fin inst.n ⊕ Fin inst.n ⊕ Unit ⊕ ItemIdx inst ⊕ ItemIdx inst ⊕ Unit →
      UnboundedAdvCon inst
    | Sum.inl i => UnboundedAdvCon.eqPos i
    | Sum.inr (Sum.inl i) => UnboundedAdvCon.eqNeg i
    | Sum.inr (Sum.inr (Sum.inl ())) => UnboundedAdvCon.card
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl p))) => UnboundedAdvCon.bound p
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl p)))) => UnboundedAdvCon.yNonneg p
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))) => UnboundedAdvCon.betaNonneg
  refine Finite.of_surjective f ?_
  rintro (i | i | ⟨⟩ | p | p | ⟨⟩)
  · exact ⟨Sum.inl i, rfl⟩
  · exact ⟨Sum.inr (Sum.inl i), rfl⟩
  · exact ⟨Sum.inr (Sum.inr (Sum.inl ())), rfl⟩
  · exact ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inl p))), rfl⟩
  · exact ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl p)))), rfl⟩
  · exact ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))), rfl⟩

/-- Linear functionals defining the unbounded adversarial LP polyhedron. -/
def unboundedAdvDual (inst : RRRSInstance K) (x : ItemIdx inst → K) :
    UnboundedAdvCon inst → Module.Dual K (UnboundedAdvVar inst → K)
  | UnboundedAdvCon.eqPos i =>
      { toFun := fun z ↦ ∑ j : Fin (inst.m i), uadvY z ⟨i, j⟩
        map_add' := fun z w ↦ by simp [uadvY, Finset.sum_add_distrib]
        map_smul' := fun c z ↦ by simp [uadvY, Finset.mul_sum] }
  | UnboundedAdvCon.eqNeg i =>
      { toFun := fun z ↦ -(∑ j : Fin (inst.m i), uadvY z ⟨i, j⟩)
        map_add' := fun z w ↦ by
          simp only [uadvY, Pi.add_apply, Finset.sum_add_distrib]; ring
        map_smul' := fun c z ↦ by simp [uadvY, Finset.mul_sum] }
  | UnboundedAdvCon.card =>
      { toFun := fun z ↦ ∑ p : ItemIdx inst, x p * uadvY z p
        map_add' := fun z w ↦ by simp [uadvY, mul_add, Finset.sum_add_distrib]
        map_smul' := fun c z ↦ by
          simp only [uadvY, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ ↦ by ring }
  | UnboundedAdvCon.bound p =>
      { toFun := fun z ↦ uadvBeta z - uadvY z p
        map_add' := fun z w ↦ by simp only [uadvY, uadvBeta, Pi.add_apply]; ring
        map_smul' := fun c z ↦ by
          simp only [uadvY, uadvBeta, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  | UnboundedAdvCon.yNonneg p =>
      { toFun := fun z ↦ uadvY z p
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  | UnboundedAdvCon.betaNonneg =>
      { toFun := fun z ↦ uadvBeta z
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }

@[simp]
theorem unboundedAdvDual_eqPos (inst : RRRSInstance K) (x : ItemIdx inst → K) (i : Fin inst.n)
    (z : UnboundedAdvVar inst → K) :
    unboundedAdvDual inst x (UnboundedAdvCon.eqPos i) z =
      ∑ j : Fin (inst.m i), uadvY z ⟨i, j⟩ := by rfl

@[simp]
theorem unboundedAdvDual_eqNeg (inst : RRRSInstance K) (x : ItemIdx inst → K) (i : Fin inst.n)
    (z : UnboundedAdvVar inst → K) :
    unboundedAdvDual inst x (UnboundedAdvCon.eqNeg i) z =
      -(∑ j : Fin (inst.m i), uadvY z ⟨i, j⟩) := by rfl

@[simp]
theorem unboundedAdvDual_card (inst : RRRSInstance K) (x : ItemIdx inst → K)
    (z : UnboundedAdvVar inst → K) :
    unboundedAdvDual inst x UnboundedAdvCon.card z =
      ∑ p : ItemIdx inst, x p * uadvY z p := by rfl

@[simp]
theorem unboundedAdvDual_bound (inst : RRRSInstance K) (x : ItemIdx inst → K) (p : ItemIdx inst)
    (z : UnboundedAdvVar inst → K) :
    unboundedAdvDual inst x (UnboundedAdvCon.bound p) z = uadvBeta z - uadvY z p := by rfl

@[simp]
theorem unboundedAdvDual_yNonneg (inst : RRRSInstance K) (x : ItemIdx inst → K) (p : ItemIdx inst)
    (z : UnboundedAdvVar inst → K) :
    unboundedAdvDual inst x (UnboundedAdvCon.yNonneg p) z = uadvY z p := by rfl

@[simp]
theorem unboundedAdvDual_betaNonneg (inst : RRRSInstance K) (x : ItemIdx inst → K)
    (z : UnboundedAdvVar inst → K) :
    unboundedAdvDual inst x UnboundedAdvCon.betaNonneg z = uadvBeta z := by rfl

/-- Right-hand-side lower bounds for the unbounded adversarial LP polyhedron. -/
def unboundedAdvRhs (inst : RRRSInstance K) : UnboundedAdvCon inst → K
  | UnboundedAdvCon.eqPos _ => 1
  | UnboundedAdvCon.eqNeg _ => -1
  | UnboundedAdvCon.card => (inst.r : K)
  | UnboundedAdvCon.bound _ => 0
  | UnboundedAdvCon.yNonneg _ => 0
  | UnboundedAdvCon.betaNonneg => 0

@[simp] theorem unboundedAdvRhs_eqPos (inst : RRRSInstance K) (i : Fin inst.n) :
    unboundedAdvRhs inst (UnboundedAdvCon.eqPos i) = 1 := by rfl
@[simp] theorem unboundedAdvRhs_eqNeg (inst : RRRSInstance K) (i : Fin inst.n) :
    unboundedAdvRhs inst (UnboundedAdvCon.eqNeg i) = -1 := by rfl
@[simp] theorem unboundedAdvRhs_card (inst : RRRSInstance K) :
    unboundedAdvRhs inst UnboundedAdvCon.card = (inst.r : K) := by rfl
@[simp] theorem unboundedAdvRhs_bound (inst : RRRSInstance K) (p : ItemIdx inst) :
    unboundedAdvRhs inst (UnboundedAdvCon.bound p) = 0 := by rfl
@[simp] theorem unboundedAdvRhs_yNonneg (inst : RRRSInstance K) (p : ItemIdx inst) :
    unboundedAdvRhs inst (UnboundedAdvCon.yNonneg p) = 0 := by rfl
@[simp] theorem unboundedAdvRhs_betaNonneg (inst : RRRSInstance K) :
    unboundedAdvRhs inst UnboundedAdvCon.betaNonneg = 0 := by rfl

/-- Feasible polyhedron of the unbounded adversarial LP (Eqs. (50)–(55)). -/
def unboundedAdvPolyhedron (inst : RRRSInstance K) (x : ItemIdx inst → K) :
    Set (UnboundedAdvVar inst → K) :=
  TauCeti.polyhedron (unboundedAdvDual inst x) (unboundedAdvRhs inst)

/-- Objective of the unbounded adversarial LP. -/
def unboundedAdvObj (inst : RRRSInstance K) (z : UnboundedAdvVar inst → K) : K :=
  itemDot inst (nomCostVec inst) (uadvY z) + uadvBeta z * inst.gamma

end MIPAndPolyhedraDefs

section PolyhedraLemmas

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Characterization of membership in `advPolyhedron inst x`. -/
theorem mem_advPolyhedron_iff {inst : RRRSInstance K} {x : ItemIdx inst → K}
    {z : AdvVar inst → K} :
    z ∈ advPolyhedron inst x ↔
      (∀ i : Fin inst.n, ∑ j : Fin (inst.m i), advY z ⟨i, j⟩ = 1) ∧
      (inst.r : K) ≤ overlap inst x (advY z) ∧
      (∀ p, advY z p ≤ advAlpha z p + advBeta z) ∧
      (∀ p, 0 ≤ advY z p) ∧
      (∀ p, 0 ≤ advAlpha z p) ∧
      0 ≤ advBeta z := by
  simp only [advPolyhedron, TauCeti.mem_polyhedron]
  constructor
  · intro hz
    refine ⟨fun i ↦ ?_, ?_, fun p ↦ ?_, fun p ↦ ?_, fun p ↦ ?_, ?_⟩
    · have h1 := hz (AdvCon.eqPos i)
      have h2 := hz (AdvCon.eqNeg i)
      simp only [advDual_eqPos, advDual_eqNeg, advRhs_eqPos, advRhs_eqNeg] at h1 h2
      linarith
    · simpa [overlap, itemDot] using hz AdvCon.card
    · have hb := hz (AdvCon.bound p)
      simp only [advDual_bound, advRhs_bound] at hb
      linarith
    · simpa using hz (AdvCon.yNonneg p)
    · simpa using hz (AdvCon.alphaNonneg p)
    · simpa using hz AdvCon.betaNonneg
  · rintro ⟨heq, hcard, hbound, hy, hα, hβ⟩ j
    cases j with
    | eqPos i => simp [heq i]
    | eqNeg i => simp [heq i]
    | card => simpa [overlap, itemDot] using hcard
    | bound p =>
      simp only [advDual_bound, advRhs_bound]
      linarith [hbound p]
    | yNonneg p => simpa using hy p
    | alphaNonneg p => simpa using hα p
    | betaNonneg => simpa using hβ

/-- `MipFeasible` is equivalent to `x ∈ firstStageSet` and `advPack y α β ∈ advPolyhedron`. -/
theorem mipFeasible_iff_advPolyhedron {inst : RRRSInstance K}
    {x y α : ItemIdx inst → K} {β : K} :
    MipFeasible inst x y α β ↔
      x ∈ firstStageSet inst ∧ advPack y α β ∈ advPolyhedron inst x := by
  rw [mem_advPolyhedron_iff]
  simp only [MipFeasible, advY_pack, advAlpha_pack, advBeta_pack]
  constructor
  · rintro ⟨hx, heq, hcard, hyb, hα, hβ⟩
    refine ⟨hx, heq, hcard, fun p ↦ ?_, fun p ↦ (hyb p).1, hα, hβ⟩
    linarith [(hyb p).2]
  · rintro ⟨hx, heq, hcard, hb, hy, hα, hβ⟩
    refine ⟨hx, heq, hcard, fun p ↦ ⟨hy p, ?_⟩, hα, hβ⟩
    linarith [hb p]

/-- Characterization of membership in `unboundedAdvPolyhedron inst x`. -/
theorem mem_unboundedAdvPolyhedron_iff {inst : RRRSInstance K} {x : ItemIdx inst → K}
    {z : UnboundedAdvVar inst → K} :
    z ∈ unboundedAdvPolyhedron inst x ↔
      (∀ i : Fin inst.n, ∑ j : Fin (inst.m i), uadvY z ⟨i, j⟩ = 1) ∧
      (inst.r : K) ≤ overlap inst x (uadvY z) ∧
      (∀ p, uadvY z p ≤ uadvBeta z) ∧
      (∀ p, 0 ≤ uadvY z p) ∧
      0 ≤ uadvBeta z := by
  simp only [unboundedAdvPolyhedron, TauCeti.mem_polyhedron]
  constructor
  · intro hz
    refine ⟨fun i ↦ ?_, ?_, fun p ↦ ?_, fun p ↦ ?_, ?_⟩
    · have h1 := hz (UnboundedAdvCon.eqPos i)
      have h2 := hz (UnboundedAdvCon.eqNeg i)
      simp only [unboundedAdvDual_eqPos, unboundedAdvDual_eqNeg,
        unboundedAdvRhs_eqPos, unboundedAdvRhs_eqNeg] at h1 h2
      linarith
    · simpa [overlap, itemDot] using hz UnboundedAdvCon.card
    · have hb := hz (UnboundedAdvCon.bound p)
      simp only [unboundedAdvDual_bound, unboundedAdvRhs_bound] at hb
      linarith
    · simpa using hz (UnboundedAdvCon.yNonneg p)
    · simpa using hz UnboundedAdvCon.betaNonneg
  · rintro ⟨heq, hcard, hbound, hy, hβ⟩ j
    cases j with
    | eqPos i => simp [heq i]
    | eqNeg i => simp [heq i]
    | card => simpa [overlap, itemDot] using hcard
    | bound p =>
      simp only [unboundedAdvDual_bound, unboundedAdvRhs_bound]
      linarith [hbound p]
    | yNonneg p => simpa using hy p
    | betaNonneg => simpa using hβ

/-- `UnboundedMipFeasible` is equivalent to `x ∈ firstStageSet` and
`uadvPack y β ∈ unboundedAdvPolyhedron`. -/
theorem unboundedMipFeasible_iff_unboundedAdvPolyhedron {inst : RRRSInstance K}
    {x y : ItemIdx inst → K} {β : K} :
    UnboundedMipFeasible inst x y β ↔
      x ∈ firstStageSet inst ∧ uadvPack y β ∈ unboundedAdvPolyhedron inst x := by
  rw [mem_unboundedAdvPolyhedron_iff]
  simp only [UnboundedMipFeasible, uadvY_pack, uadvBeta_pack]
  constructor
  · rintro ⟨hx, heq, hcard, hyb, hβ⟩
    exact ⟨hx, heq, hcard, fun p ↦ (hyb p).2, fun p ↦ (hyb p).1, hβ⟩
  · rintro ⟨hx, heq, hcard, hb, hy, hβ⟩
    exact ⟨hx, heq, hcard, fun p ↦ ⟨hy p, hb p⟩, hβ⟩

end PolyhedraLemmas

section SemanticAPI

variable {K : Type*} [Field K] [LinearOrder K]

/-- Formula for `itemDot`. -/
theorem itemDot_eq_sum (inst : RRRSInstance K) (a b : ItemIdx inst → K) :
    itemDot inst a b = ∑ p : ItemIdx inst, a p * b p := by rfl

/-- Formula for `overlap`. -/
theorem overlap_eq_sum (inst : RRRSInstance K) (x y : ItemIdx inst → K) :
    overlap inst x y = ∑ p : ItemIdx inst, x p * y p := by rfl

/-- `overlap` with a choice vector picks out the selected coordinate in each group. -/
theorem overlap_choiceToVec (inst : RRRSInstance K)
    (σ : ∀ i : Fin inst.n, Fin (inst.m i)) (y : ItemIdx inst → K) :
    overlap inst (choiceToVec inst σ) y = ∑ i : Fin inst.n, y ⟨i, σ i⟩ := by
  simp only [overlap, itemDot, Fintype.sum_sigma, choiceToVec]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single (σ i)]
  · simp
  · intro j _ h; simp [h]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Linearity of `overlap` in its second argument (addition). -/
theorem overlap_add_right (inst : RRRSInstance K) (x y z : ItemIdx inst → K) :
    overlap inst x (y + z) = overlap inst x y + overlap inst x z := by
  simp [overlap, itemDot, mul_add, Finset.sum_add_distrib]

/-- Linearity of `overlap` in its second argument (scalar multiplication). -/
theorem overlap_smul_right (inst : RRRSInstance K) (x : ItemIdx inst → K) (c : K)
    (y : ItemIdx inst → K) :
    overlap inst x (c • y) = c * overlap inst x y := by
  simp only [overlap, itemDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ by ring

/-- Membership characterization for `firstStageSet`. -/
theorem mem_firstStageSet_iff {inst : RRRSInstance K} {x : ItemIdx inst → K} :
    x ∈ firstStageSet inst ↔
      (∀ p, x p = 0 ∨ x p = 1) ∧ ∀ i : Fin inst.n, ∑ j : Fin (inst.m i), x ⟨i, j⟩ = 1 :=
  Iff.rfl

/-- Membership characterization for `neighborhood`. -/
theorem mem_neighborhood_iff {inst : RRRSInstance K} {x y : ItemIdx inst → K} {r : ℕ} :
    y ∈ neighborhood inst x r ↔ y ∈ firstStageSet inst ∧ (r : K) ≤ overlap inst x y :=
  Iff.rfl

/-- Membership characterization for `relaxedNeighborhood`. -/
theorem mem_relaxedNeighborhood_iff {inst : RRRSInstance K} {x y : ItemIdx inst → K} {r : ℕ} :
    y ∈ relaxedNeighborhood inst x r ↔
      (∀ p, 0 ≤ y p ∧ y p ≤ 1) ∧
      (∀ i : Fin inst.n, ∑ j : Fin (inst.m i), y ⟨i, j⟩ = 1) ∧
      (r : K) ≤ overlap inst x y :=
  Iff.rfl

/-- Membership characterization for `uncertaintySet`. -/
theorem mem_uncertaintySet_iff {inst : RRRSInstance K} {c : ItemIdx inst → K} :
    c ∈ uncertaintySet inst ↔
      ∃ δ : ItemIdx inst → K,
        (∀ p, 0 ≤ δ p ∧ δ p ≤ inst.delta p.1 p.2) ∧
        (∑ p : ItemIdx inst, δ p ≤ inst.gamma) ∧
        ∀ p, c p = inst.cNom p.1 p.2 + δ p :=
  Iff.rfl

/-- Membership characterization for `unboundedUncertaintySet`. -/
theorem mem_unboundedUncertaintySet_iff {inst : RRRSInstance K} {c : ItemIdx inst → K} :
    c ∈ unboundedUncertaintySet inst ↔
      ∃ δ : ItemIdx inst → K,
        (∀ p, 0 ≤ δ p) ∧
        (∑ p : ItemIdx inst, δ p ≤ inst.gamma) ∧
        ∀ p, c p = inst.cNom p.1 p.2 + δ p :=
  Iff.rfl

/-- Specification unfolding for `IsIncrementalVal`. -/
theorem isIncrementalVal_iff {inst : RRRSInstance K} {x c : ItemIdx inst → K} {v : K} :
    IsIncrementalVal inst x c v ↔
      IsLeast ((fun y ↦ itemDot inst c y) '' neighborhood inst x inst.r) v :=
  Iff.rfl

/-- Uniqueness of the incremental optimal value. -/
theorem IsIncrementalVal.unique {inst : RRRSInstance K} {x c : ItemIdx inst → K} {v w : K}
    (hv : IsIncrementalVal inst x c v) (hw : IsIncrementalVal inst x c w) : v = w :=
  IsLeast.unique hv hw

/-- Specification unfolding for `IsAdversarialVal`. -/
theorem isAdversarialVal_iff {inst : RRRSInstance K} {x : ItemIdx inst → K} {v : K} :
    IsAdversarialVal inst x v ↔
      IsGreatest {w | ∃ c ∈ uncertaintySet inst, IsIncrementalVal inst x c w} v :=
  Iff.rfl

/-- Uniqueness of the adversarial optimal value. -/
theorem IsAdversarialVal.unique {inst : RRRSInstance K} {x : ItemIdx inst → K} {v w : K}
    (hv : IsAdversarialVal inst x v) (hw : IsAdversarialVal inst x w) : v = w :=
  IsGreatest.unique hv hw

/-- Specification unfolding for `IsRRRSVal`. -/
theorem isRRRSVal_iff {inst : RRRSInstance K} {v : K} :
    IsRRRSVal inst v ↔
      IsLeast {w | ∃ x ∈ firstStageSet inst, ∃ adv,
        IsAdversarialVal inst x adv ∧ w = itemDot inst (firstStageCostVec inst) x + adv} v :=
  Iff.rfl

/-- Specification unfolding for `IsOptimalRRRS`. -/
theorem isOptimalRRRS_iff {inst : RRRSInstance K} {x : ItemIdx inst → K} {v : K} :
    IsOptimalRRRS inst x v ↔
      x ∈ firstStageSet inst ∧
      ∃ adv, IsAdversarialVal inst x adv ∧
        v = itemDot inst (firstStageCostVec inst) x + adv ∧
        IsRRRSVal inst v :=
  Iff.rfl

/-- Uniqueness of the RR-RS optimal value. -/
theorem IsRRRSVal.unique {inst : RRRSInstance K} {v w : K}
    (hv : IsRRRSVal inst v) (hw : IsRRRSVal inst w) : v = w :=
  IsLeast.unique hv hw

/-- Specification unfolding for `IsUnboundedAdversarialVal`. -/
theorem isUnboundedAdversarialVal_iff {inst : RRRSInstance K} {x : ItemIdx inst → K} {v : K} :
    IsUnboundedAdversarialVal inst x v ↔
      IsGreatest {w | ∃ c ∈ unboundedUncertaintySet inst, IsIncrementalVal inst x c w} v :=
  Iff.rfl

/-- Uniqueness of the unbounded adversarial optimal value. -/
theorem IsUnboundedAdversarialVal.unique {inst : RRRSInstance K} {x : ItemIdx inst → K} {v w : K}
    (hv : IsUnboundedAdversarialVal inst x v) (hw : IsUnboundedAdversarialVal inst x w) :
    v = w :=
  IsGreatest.unique hv hw

/-- Specification unfolding for `IsUnboundedRRRSVal`. -/
theorem isUnboundedRRRSVal_iff {inst : RRRSInstance K} {v : K} :
    IsUnboundedRRRSVal inst v ↔
      IsLeast {w | ∃ x ∈ firstStageSet inst, ∃ adv,
        IsUnboundedAdversarialVal inst x adv ∧
        w = itemDot inst (firstStageCostVec inst) x + adv} v :=
  Iff.rfl

/-- Specification unfolding for `IsOptimalUnboundedRRRS`. -/
theorem isOptimalUnboundedRRRS_iff {inst : RRRSInstance K} {x : ItemIdx inst → K} {v : K} :
    IsOptimalUnboundedRRRS inst x v ↔
      x ∈ firstStageSet inst ∧
      ∃ adv, IsUnboundedAdversarialVal inst x adv ∧
        v = itemDot inst (firstStageCostVec inst) x + adv ∧
        IsUnboundedRRRSVal inst v :=
  Iff.rfl

/-- Replacing `r` does not change `maxGroupSize`. -/
@[simp]
theorem RRRSInstance.maxGroupSize_with_r (inst : RRRSInstance K) (r' : ℕ) (hr' : r' ≤ inst.n) :
    ({ inst with r := r', hr := hr' } : RRRSInstance K).maxGroupSize = inst.maxGroupSize := by rfl

/-- Replacing `r` does not change `minGroupSize`. -/
@[simp]
theorem RRRSInstance.minGroupSize_with_r (inst : RRRSInstance K) (r' : ℕ) (hr' : r' ≤ inst.n) :
    ({ inst with r := r', hr := hr' } : RRRSInstance K).minGroupSize = inst.minGroupSize := by rfl

/-- Replacing `r` does not change `itemDot`. -/
@[simp]
theorem itemDot_with_r (inst : RRRSInstance K) (r' : ℕ) (hr' : r' ≤ inst.n)
    (a b : ItemIdx inst → K) :
    itemDot { inst with r := r', hr := hr' } a b = itemDot inst a b := by rfl

/-- Replacing `r` does not change `firstStageCostVec`. -/
@[simp]
theorem firstStageCostVec_with_r (inst : RRRSInstance K) (r' : ℕ) (hr' : r' ≤ inst.n) :
    firstStageCostVec { inst with r := r', hr := hr' } = firstStageCostVec inst := by rfl

/-- Replacing `r` does not change `firstStageSet`. -/
@[simp]
theorem firstStageSet_with_r (inst : RRRSInstance K) (r' : ℕ) (hr' : r' ≤ inst.n) :
    firstStageSet { inst with r := r', hr := hr' } = firstStageSet inst := by rfl

/-- Replacing `r` does not change `uncertaintySet`. -/
@[simp]
theorem uncertaintySet_with_r (inst : RRRSInstance K) (r' : ℕ) (hr' : r' ≤ inst.n) :
    uncertaintySet { inst with r := r', hr := hr' } = uncertaintySet inst := by rfl

/-- Replacing `r` does not change `unboundedUncertaintySet`. -/
@[simp]
theorem unboundedUncertaintySet_with_r (inst : RRRSInstance K) (r' : ℕ) (hr' : r' ≤ inst.n) :
    unboundedUncertaintySet { inst with r := r', hr := hr' } =
      unboundedUncertaintySet inst := by rfl

/-- Replacing `r` does not change `neighborhood` at any fixed threshold `s`. -/
@[simp]
theorem neighborhood_with_r (inst : RRRSInstance K) (r' : ℕ) (hr' : r' ≤ inst.n)
    (x : ItemIdx inst → K) (s : ℕ) :
    neighborhood { inst with r := r', hr := hr' } x s = neighborhood inst x s := by rfl

/-- Uniqueness of the unbounded RR-RS optimal value. -/
theorem IsUnboundedRRRSVal.unique {inst : RRRSInstance K} {v w : K}
    (hv : IsUnboundedRRRSVal inst v) (hw : IsUnboundedRRRSVal inst w) : v = w :=
  IsLeast.unique hv hw

/-- Formula for `mipObj`. -/
theorem mipObj_eq (inst : RRRSInstance K) (x y α : ItemIdx inst → K) (β : K) :
    mipObj inst x y α β =
      itemDot inst (firstStageCostVec inst) x +
      itemDot inst (nomCostVec inst) y +
      itemDot inst (devVec inst) α +
      β * inst.gamma := by rfl

/-- Formula for `advRecourseObj`. -/
theorem advRecourseObj_eq (inst : RRRSInstance K) (z : AdvVar inst → K) :
    advRecourseObj inst z =
      itemDot inst (nomCostVec inst) (advY z) +
      itemDot inst (devVec inst) (advAlpha z) +
      advBeta z * inst.gamma := by rfl

/-- Relation between `mipObj` and `advObj`. -/
theorem mipObj_eq_advObj (inst : RRRSInstance K) (x : ItemIdx inst → K) (z : AdvVar inst → K) :
    mipObj inst x (advY z) (advAlpha z) (advBeta z) = advObj inst x z := by rfl

/-- Decomposition of `mipObj` into first-stage cost plus `advRecourseObj`. -/
theorem mipObj_eq_add_advRecourseObj (inst : RRRSInstance K) (x y α : ItemIdx inst → K) (β : K) :
    mipObj inst x y α β =
      itemDot inst (firstStageCostVec inst) x + advRecourseObj inst (advPack y α β) := by
  have hy : advY (advPack y α β) = y := funext fun _ ↦ rfl
  have hα : advAlpha (advPack y α β) = α := funext fun _ ↦ rfl
  simp only [mipObj, advRecourseObj, hy, hα, advBeta_pack]
  ring

/-- Formula for `unboundedMipObj`. -/
theorem unboundedMipObj_eq (inst : RRRSInstance K) (x y : ItemIdx inst → K) (β : K) :
    unboundedMipObj inst x y β =
      itemDot inst (firstStageCostVec inst) x +
      itemDot inst (nomCostVec inst) y +
      β * inst.gamma := by rfl

/-- Formula for `unboundedAdvObj`. -/
theorem unboundedAdvObj_eq (inst : RRRSInstance K) (z : UnboundedAdvVar inst → K) :
    unboundedAdvObj inst z =
      itemDot inst (nomCostVec inst) (uadvY z) + uadvBeta z * inst.gamma := by rfl

/-- Decomposition of `unboundedMipObj` into first-stage cost plus `unboundedAdvObj`. -/
theorem unboundedMipObj_eq_add_unboundedAdvObj (inst : RRRSInstance K)
    (x y : ItemIdx inst → K) (β : K) :
    unboundedMipObj inst x y β =
      itemDot inst (firstStageCostVec inst) x + unboundedAdvObj inst (uadvPack y β) := by
  have hy : uadvY (uadvPack y β) = y := funext fun _ ↦ rfl
  simp only [unboundedMipObj, unboundedAdvObj, hy, uadvBeta_pack]
  ring

/-- Unfolding `MipFeasible`. -/
theorem mipFeasible_iff {inst : RRRSInstance K} {x y α : ItemIdx inst → K} {β : K} :
    MipFeasible inst x y α β ↔
      x ∈ firstStageSet inst ∧
      (∀ i : Fin inst.n, ∑ j : Fin (inst.m i), y ⟨i, j⟩ = 1) ∧
      (inst.r : K) ≤ overlap inst x y ∧
      (∀ p, 0 ≤ y p ∧ y p ≤ β + α p) ∧
      (∀ p, 0 ≤ α p) ∧
      0 ≤ β :=
  Iff.rfl

/-- Unfolding `UnboundedMipFeasible`. -/
theorem unboundedMipFeasible_iff {inst : RRRSInstance K} {x y : ItemIdx inst → K} {β : K} :
    UnboundedMipFeasible inst x y β ↔
      x ∈ firstStageSet inst ∧
      (∀ i : Fin inst.n, ∑ j : Fin (inst.m i), y ⟨i, j⟩ = 1) ∧
      (inst.r : K) ≤ overlap inst x y ∧
      (∀ p, 0 ≤ y p ∧ y p ≤ β) ∧
      0 ≤ β :=
  Iff.rfl

/-- Coordinate formula for `advY`. -/
theorem advY_eq_apply {inst : RRRSInstance K} (z : AdvVar inst → K) (p : ItemIdx inst) :
    advY z p = z (Sum.inl p) := by rfl

/-- Coordinate formula for `advAlpha`. -/
theorem advAlpha_eq_apply {inst : RRRSInstance K} (z : AdvVar inst → K) (p : ItemIdx inst) :
    advAlpha z p = z (Sum.inr (Sum.inl p)) := by rfl

/-- Coordinate formula for `advBeta`. -/
theorem advBeta_eq_apply {inst : RRRSInstance K} (z : AdvVar inst → K) :
    advBeta z = z (Sum.inr (Sum.inr ())) := by rfl

/-- Coordinate formula for `uadvY`. -/
theorem uadvY_eq_apply {inst : RRRSInstance K} (z : UnboundedAdvVar inst → K) (p : ItemIdx inst) :
    uadvY z p = z (Sum.inl p) := by rfl

/-- Coordinate formula for `uadvBeta`. -/
theorem uadvBeta_eq_apply {inst : RRRSInstance K} (z : UnboundedAdvVar inst → K) :
    uadvBeta z = z (Sum.inr ()) := by rfl

/-- Polyhedron representation of `advPolyhedron`. -/
theorem advPolyhedron_eq (inst : RRRSInstance K) (x : ItemIdx inst → K) :
    advPolyhedron inst x = TauCeti.polyhedron (advDual inst x) (advRhs inst) := by rfl

/-- Polyhedron representation of `unboundedAdvPolyhedron`. -/
theorem unboundedAdvPolyhedron_eq (inst : RRRSInstance K) (x : ItemIdx inst → K) :
    unboundedAdvPolyhedron inst x =
      TauCeti.polyhedron (unboundedAdvDual inst x) (unboundedAdvRhs inst) := by rfl

end SemanticAPI

end Papers.arxiv_2608_15836
