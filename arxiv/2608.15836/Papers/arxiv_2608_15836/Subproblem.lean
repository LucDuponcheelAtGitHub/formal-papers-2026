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

public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Data.Finset.Basic
public import Papers.arxiv_2608_15836.Defs
public import Papers.arxiv_2608_15836.Knapsack

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Local subproblems and `O(m^2)` evaluation of `f_i^\gamma`, `j_i^\gamma` (Section 4, Part 1)

Formalizes the per-group subproblems (Eqs. (33)–(37)), the split-variable
continuous knapsack reformulation (Eqs. (38)–(41)), and the `O(m^2)` two-pointer
prefix-sum evaluation of `f_i^\gamma` and `j_i^\gamma` from Section 4 of
`arXiv:2608.15836` over an arbitrary linearly ordered field `K`.

## Main definitions
* `GammaTag`, `gammaVal`, `gammaAInc`, `gammaBInc`: structured enumeration of candidate values
  `γ ∈ {0, β, 1 - ℓβ}` (`0 ≤ ℓ < m`).
* `SubproblemFeasible`, `subproblemObj`, `IsSubproblemVal`: LP (Eqs. (33)–(37)).
* `KnapsackFeasible`, `knapsackObj`, `IsKnapsackVal`: continuous knapsack
  (Eqs. (38)–(41)).
* `groupSubproblemCost`, `groupArcCost`, `groupArcItem`, `computeGroupArcCostsTime`: exact
  `d_{ip}^\gamma`, `f_i^\gamma`, `j_i^\gamma` and `O(m^2)` `TimeM ℕ` per-group evaluator.

## Main results
* `subproblem_eq_knapsack`: exact equivalence of (Eqs. (33)–(37)) and
  (Eqs. (38)–(41)).
* `groupSubproblemCost_isSubproblemVal`: exact optimality and reconstruction for `d_{ip}^\gamma`.
* `groupArcCost_spec`: exact specification of `f_i^\gamma` and `j_i^\gamma`.
* `computeGroupArcCostsTime_spec` and `computeGroupArcCostsTime_time_le`: exactness and `O(m^2)`
  operation-count bound for computing `f_i^\gamma` and `j_i^\gamma` across all `γ`.
-/

public section

namespace Papers.arxiv_2608_15836

open Cslib.Algorithms.Lean

section GammaTags

/-- Structured tag for the candidate values `γ ∈ {0, β, 1 - ℓβ}` (`0 ≤ ℓ < m`) from Lemma 2. -/
inductive GammaTag (m : ℕ) : Type
  /-- `γ = 0`. -/
  | zero
  /-- `γ = β`. -/
  | beta
  /-- `γ = 1 - ℓ * β` for `ℓ ∈ {0, ..., m - 1}`. -/
  | oneSub (ℓ : Fin m)
  deriving DecidableEq

/-- Value of a `GammaTag m` at parameter `β : K`. -/
def gammaVal {K : Type*} [Ring K] (β : K) {m : ℕ} : GammaTag m → K
  | GammaTag.zero => 0
  | GammaTag.beta => β
  | GammaTag.oneSub ℓ => 1 - (ℓ.1 : K) * β

@[simp] theorem gammaVal_zero {K : Type*} [Ring K] (β : K) {m : ℕ} :
    gammaVal β (GammaTag.zero : GammaTag m) = 0 := by rfl

@[simp] theorem gammaVal_beta {K : Type*} [Ring K] (β : K) {m : ℕ} :
    gammaVal β (GammaTag.beta : GammaTag m) = β := by rfl

@[simp] theorem gammaVal_oneSub {K : Type*} [Ring K] (β : K) {m : ℕ} (ℓ : Fin m) :
    gammaVal β (GammaTag.oneSub ℓ) = 1 - (ℓ.1 : K) * β := by rfl

/-- Integer part increment `Δl₁ ∈ {0, 1}` of a `GammaTag m`. -/
def gammaAInc {m : ℕ} : GammaTag m → ℕ
  | GammaTag.zero => 0
  | GammaTag.beta => 0
  | GammaTag.oneSub _ => 1

@[simp] theorem gammaAInc_zero {m : ℕ} : gammaAInc (GammaTag.zero : GammaTag m) = 0 := by rfl
@[simp] theorem gammaAInc_beta {m : ℕ} : gammaAInc (GammaTag.beta : GammaTag m) = 0 := by rfl
@[simp] theorem gammaAInc_oneSub {m : ℕ} (ℓ : Fin m) :
    gammaAInc (GammaTag.oneSub ℓ) = 1 := by rfl

/-- `β`-coefficient increment `Δ(l₂ - l₃) ∈ {-(m-1), ..., 1}` of a `GammaTag m`. -/
def gammaBInc {m : ℕ} : GammaTag m → ℤ
  | GammaTag.zero => 0
  | GammaTag.beta => 1
  | GammaTag.oneSub ℓ => -(ℓ.1 : ℤ)

@[simp] theorem gammaBInc_zero {m : ℕ} : gammaBInc (GammaTag.zero : GammaTag m) = 0 := by rfl
@[simp] theorem gammaBInc_beta {m : ℕ} : gammaBInc (GammaTag.beta : GammaTag m) = 1 := by rfl
@[simp] theorem gammaBInc_oneSub {m : ℕ} (ℓ : Fin m) :
    gammaBInc (GammaTag.oneSub ℓ) = -(ℓ.1 : ℤ) := by rfl

/-- Affine decomposition `gammaVal β tag = gammaAInc tag + gammaBInc tag * β`. -/
theorem gammaVal_eq_affine {K : Type*} [CommRing K] (β : K) {m : ℕ} (tag : GammaTag m) :
    gammaVal β tag = (gammaAInc tag : K) + (gammaBInc tag : K) * β := by
  cases tag with
  | zero => simp [gammaVal, gammaAInc, gammaBInc]
  | beta => simp [gammaVal, gammaAInc, gammaBInc]
  | oneSub ℓ =>
    simp only [gammaVal, gammaAInc, gammaBInc, Nat.cast_one, Int.cast_neg, Int.cast_natCast]
    ring

/-- Exhaustive list of all `m + 2` tags in `GammaTag m`. -/
def allGammaTags (m : ℕ) : List (GammaTag m) :=
  GammaTag.zero :: GammaTag.beta :: (List.finRange m).map GammaTag.oneSub

/-- Length of `allGammaTags m` is `m + 2`. -/
theorem allGammaTags_length (m : ℕ) : (allGammaTags m).length = m + 2 := by
  simp [allGammaTags]

/-- Every `tag : GammaTag m` belongs to `allGammaTags m`. -/
theorem mem_allGammaTags {m : ℕ} (tag : GammaTag m) : tag ∈ allGammaTags m := by
  cases tag with
  | zero => simp [allGammaTags]
  | beta => simp [allGammaTags]
  | oneSub ℓ =>
    simp only [allGammaTags, List.mem_cons, List.mem_map]
    exact Or.inr (Or.inr ⟨ℓ, List.mem_finRange ℓ, rfl⟩)

end GammaTags

section LocalSubproblem

variable {K : Type*} [Field K] [LinearOrder K]

/-- Validity condition for `γ` in group `i`: `γ ∈ [0, 1]` and if `m_i = 1` then `γ = 1`. -/
def IsValidGamma (inst : RRRSInstance K) (i : Fin inst.n) (γ : K) : Prop :=
  0 ≤ γ ∧ γ ≤ 1 ∧ (inst.m i = 1 → γ = 1)

/-- Unfolding `IsValidGamma`. -/
theorem isValidGamma_iff {inst : RRRSInstance K} {i : Fin inst.n} {γ : K} :
    IsValidGamma inst i γ ↔ 0 ≤ γ ∧ γ ≤ 1 ∧ (inst.m i = 1 → γ = 1) :=
  Iff.rfl

/-- Decidability of `IsValidGamma`. -/
instance instDecidableIsValidGamma (inst : RRRSInstance K) (i : Fin inst.n) (γ : K) :
    Decidable (IsValidGamma inst i γ) :=
  decidable_of_iff _ isValidGamma_iff.symm

/-- Feasible region of the local subproblem (Eqs. (33)–(37)) for group `i`,
selected item `p`, and fixed value `y_{ip} = γ`. -/
def SubproblemFeasible (inst : RRRSInstance K) (i : Fin inst.n) (β : K)
    (p : Fin (inst.m i)) (γ : K) (y α : Fin (inst.m i) → K) : Prop :=
  (∑ j : Fin (inst.m i), y j = 1) ∧
  (∀ j : Fin (inst.m i), y j ≤ α j + β) ∧
  (∀ j : Fin (inst.m i), 0 ≤ y j) ∧
  (∀ j : Fin (inst.m i), 0 ≤ α j) ∧
  y p = γ

/-- Unfolding `SubproblemFeasible`. -/
theorem subproblemFeasible_iff {inst : RRRSInstance K} {i : Fin inst.n} {β : K}
    {p : Fin (inst.m i)} {γ : K} {y α : Fin (inst.m i) → K} :
    SubproblemFeasible inst i β p γ y α ↔
      (∑ j : Fin (inst.m i), y j = 1) ∧
      (∀ j : Fin (inst.m i), y j ≤ α j + β) ∧
      (∀ j : Fin (inst.m i), 0 ≤ y j) ∧
      (∀ j : Fin (inst.m i), 0 ≤ α j) ∧
      y p = γ :=
  Iff.rfl

/-- Objective function of the local subproblem for group `i`. -/
def subproblemObj (inst : RRRSInstance K) (i : Fin inst.n) (y α : Fin (inst.m i) → K) : K :=
  ∑ j : Fin (inst.m i), inst.cNom i j * y j + ∑ j : Fin (inst.m i), inst.delta i j * α j

/-- Formula for `subproblemObj`. -/
theorem subproblemObj_eq (inst : RRRSInstance K) (i : Fin inst.n) (y α : Fin (inst.m i) → K) :
    subproblemObj inst i y α =
      ∑ j : Fin (inst.m i), inst.cNom i j * y j +
      ∑ j : Fin (inst.m i), inst.delta i j * α j := by rfl

/-- Exact specification of `d_{ip}^\gamma` (Eqs. (33)–(37)). -/
def IsSubproblemVal (inst : RRRSInstance K) (i : Fin inst.n) (β : K)
    (p : Fin (inst.m i)) (γ v : K) : Prop :=
  IsLeast {w | ∃ y α, SubproblemFeasible inst i β p γ y α ∧ w = subproblemObj inst i y α} v

/-- Unfolding `IsSubproblemVal`. -/
theorem isSubproblemVal_iff {inst : RRRSInstance K} {i : Fin inst.n} {β : K}
    {p : Fin (inst.m i)} {γ v : K} :
    IsSubproblemVal inst i β p γ v ↔
      IsLeast {w | ∃ y α, SubproblemFeasible inst i β p γ y α ∧ w = subproblemObj inst i y α} v :=
  Iff.rfl

/-- Feasible region of the split-variable continuous knapsack (Eqs. (38)–(41)).
-/
def KnapsackFeasible (inst : RRRSInstance K) (i : Fin inst.n) (β : K)
    (p : Fin (inst.m i)) (γ : K) (yLow yHigh : Fin (inst.m i) → K) : Prop :=
  (yLow p + yHigh p = γ) ∧
  (∑ j ∈ Finset.univ.erase p, (yLow j + yHigh j) = 1 - γ) ∧
  (∀ j : Fin (inst.m i), 0 ≤ yLow j ∧ yLow j ≤ β) ∧
  (∀ j : Fin (inst.m i), 0 ≤ yHigh j ∧ yHigh j ≤ 1 - β)

/-- Objective of the split-variable continuous knapsack. -/
def knapsackObj (inst : RRRSInstance K) (i : Fin inst.n) (yLow yHigh : Fin (inst.m i) → K) : K :=
  ∑ j : Fin (inst.m i), inst.cNom i j * yLow j +
  ∑ j : Fin (inst.m i), (inst.cNom i j + inst.delta i j) * yHigh j

/-- Exact specification of the continuous knapsack optimal value (Eqs. (38)–(41)).
-/
def IsKnapsackVal (inst : RRRSInstance K) (i : Fin inst.n) (β : K)
    (p : Fin (inst.m i)) (γ v : K) : Prop :=
  IsLeast {w | ∃ yLow yHigh, KnapsackFeasible inst i β p γ yLow yHigh ∧
    w = knapsackObj inst i yLow yHigh} v

/-- Unfolding `KnapsackFeasible`. -/
theorem knapsackFeasible_iff {inst : RRRSInstance K} {i : Fin inst.n} {β : K}
    {p : Fin (inst.m i)} {γ : K} {yLow yHigh : Fin (inst.m i) → K} :
    KnapsackFeasible inst i β p γ yLow yHigh ↔
      (yLow p + yHigh p = γ) ∧
      (∑ j ∈ Finset.univ.erase p, (yLow j + yHigh j) = 1 - γ) ∧
      (∀ j : Fin (inst.m i), 0 ≤ yLow j ∧ yLow j ≤ β) ∧
      (∀ j : Fin (inst.m i), 0 ≤ yHigh j ∧ yHigh j ≤ 1 - β) :=
  Iff.rfl

/-- Unfolding `IsKnapsackVal`. -/
theorem isKnapsackVal_iff {inst : RRRSInstance K} {i : Fin inst.n} {β : K}
    {p : Fin (inst.m i)} {γ v : K} :
    IsKnapsackVal inst i β p γ v ↔
      IsLeast {w | ∃ yLow yHigh, KnapsackFeasible inst i β p γ yLow yHigh ∧
        w = knapsackObj inst i yLow yHigh} v :=
  Iff.rfl

/-- Build the `2 * inst.m i` indexed knapsack pieces for group `i` at parameter `β`. -/
def groupRawPieces (inst : RRRSInstance K) (i : Fin inst.n) (β : K) :
    List (IndexedPiece K (inst.m i)) :=
  (List.finRange (inst.m i)).flatMap fun j ↦
    [⟨j, false, ⟨inst.cNom i j, β⟩⟩, ⟨j, true, ⟨inst.cNom i j + inst.delta i j, 1 - β⟩⟩]

/-- Length of `groupRawPieces` is `2 * inst.m i`. -/
theorem groupRawPieces_length (inst : RRRSInstance K) (i : Fin inst.n) (β : K) :
    (groupRawPieces inst i β).length = 2 * inst.m i := by
  simp [groupRawPieces, List.length_flatMap, mul_comm]

/-- Canonical sorted list of all `2 * inst.m i` pieces for group `i` at parameter `β`. -/
def groupSortedPieces (inst : RRRSInstance K) (i : Fin inst.n) (β : K) :
    List (IndexedPiece K (inst.m i)) :=
  (sortPiecesTime (groupRawPieces inst i β)).ret

/-- Sorted pieces for group `i` excluding item `p`. -/
def groupOtherPieces (inst : RRRSInstance K) (i : Fin inst.n) (β : K) (p : Fin (inst.m i)) :
    List (IndexedPiece K (inst.m i)) :=
  (groupSortedPieces inst i β).filter (fun e ↦ decide (e.idx ≠ p))

/-- Self-allocation cost on item `p` when `y_{ip} = γ`:
`cNom i p * min γ β + (cNom i p + delta i p) * max 0 (γ - β)`. -/
def selfItemCost (inst : RRRSInstance K) (i : Fin inst.n) (β γ : K) (p : Fin (inst.m i)) : K :=
  inst.cNom i p * min γ β + (inst.cNom i p + inst.delta i p) * max 0 (γ - β)

/-- Exact subproblem optimal value `d_{ip}^\gamma` (Eqs. (33)–(37)). -/
def groupSubproblemCost (inst : RRRSInstance K) (i : Fin inst.n) (β : K)
    (p : Fin (inst.m i)) (γ : K) : K :=
  selfItemCost inst i β γ p +
    greedyCost ((groupOtherPieces inst i β p).map (·.piece)) (1 - γ)

/-- Explicit formula for `groupSubproblemCost`. -/
theorem groupSubproblemCost_eq (inst : RRRSInstance K) (i : Fin inst.n) (β : K)
    (p : Fin (inst.m i)) (γ : K) :
    groupSubproblemCost inst i β p γ =
      inst.cNom i p * min γ β + (inst.cNom i p + inst.delta i p) * max 0 (γ - β) +
        greedyCost ((groupOtherPieces inst i β p).map (·.piece)) (1 - γ) := by
  unfold groupSubproblemCost selfItemCost; rfl

private theorem groupRawPieces_keys_nodup (inst : RRRSInstance K) (i : Fin inst.n) (β : K) :
    ((groupRawPieces inst i β).map (fun e ↦ (e.idx, e.isHigh))).Nodup := by
  have hmap : (groupRawPieces inst i β).map (fun e ↦ (e.idx, e.isHigh)) =
      (List.finRange (inst.m i)).flatMap (fun j ↦ [(j, false), (j, true)]) := by
    simp [groupRawPieces, List.map_flatMap]
  rw [hmap, List.nodup_flatMap]
  refine ⟨fun j _ ↦ by simp, ?_⟩
  exact (List.nodup_finRange (inst.m i)).imp fun {j₁ j₂} hne ↦ by
    intro x hx1 hx2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx1 hx2
    rcases hx1 with rfl | rfl <;> rcases hx2 with h | h <;>
      exact hne (Prod.mk.inj h).1

private theorem sum_finset_erase_eq_list_sum {inst : RRRSInstance K} {i : Fin inst.n}
    {p : Fin (inst.m i)} (f : Fin (inst.m i) → K) :
    ∑ j ∈ Finset.univ.erase p, f j =
      (((List.finRange (inst.m i)).filter (fun j ↦ decide (j ≠ p))).map f).sum := by
  have hnd := (List.nodup_finRange (inst.m i)).filter (fun j ↦ decide (j ≠ p))
  have hto : ((List.finRange (inst.m i)).filter (fun j ↦ decide (j ≠ p))).toFinset =
      Finset.univ.erase p := by
    ext j; simp
  rw [← hto, List.sum_toFinset _ hnd]

end LocalSubproblem

section SubproblemEquivalence

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Any feasible solution of the local subproblem satisfies `IsValidGamma inst i γ`. -/
theorem isValidGamma_of_subproblemFeasible {inst : RRRSInstance K} {i : Fin inst.n} {β : K}
    {p : Fin (inst.m i)} {γ : K} {y α : Fin (inst.m i) → K}
    (h : SubproblemFeasible inst i β p γ y α) :
    IsValidGamma inst i γ := by
  obtain ⟨hsum, _, hy0, _, hyp⟩ := h
  refine ⟨hyp ▸ hy0 p, ?_, ?_⟩
  · have hle := Finset.single_le_sum (fun j _ ↦ hy0 j) (Finset.mem_univ p)
    linarith
  · intro hm1
    have huniq : ∀ j : Fin (inst.m i), j = p := fun j ↦ Fin.ext (by omega)
    have hsub : (Finset.univ : Finset (Fin (inst.m i))) = {p} := by
      ext j; simp [huniq j]
    rw [hsub, Finset.sum_singleton] at hsum
    linarith

/-- Equivalence between the local subproblem (Eqs. (33)–(37)) and the
split-variable continuous knapsack (Eqs. (38)–(41)) for `β ∈ [0, 1]`. -/
theorem subproblem_eq_knapsack {inst : RRRSInstance K} {i : Fin inst.n} {β : K}
    (hβ : 0 ≤ β ∧ β ≤ 1) (p : Fin (inst.m i)) (γ v : K) :
    IsSubproblemVal inst i β p γ v ↔ IsKnapsackVal inst i β p γ v := by
  have h1 : ∀ y α, SubproblemFeasible inst i β p γ y α →
      ∃ yLow yHigh, KnapsackFeasible inst i β p γ yLow yHigh ∧
        knapsackObj inst i yLow yHigh ≤ subproblemObj inst i y α := by
    intro y α ⟨hsum, hbound, hy0, hα0, hyp⟩
    let yLow : Fin (inst.m i) → K := fun j ↦ min (y j) β
    let yHigh : Fin (inst.m i) → K := fun j ↦ y j - min (y j) β
    refine ⟨yLow, yHigh, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · simp only [yLow, yHigh]; linarith
    · have hsum_er : ∑ j ∈ Finset.univ.erase p, (yLow j + yHigh j) =
          ∑ j ∈ Finset.univ.erase p, y j := by
        refine Finset.sum_congr rfl fun j _ ↦ by simp only [yLow, yHigh]; ring
      rw [hsum_er]
      have hsplit := Finset.add_sum_erase Finset.univ y (Finset.mem_univ p)
      linarith
    · intro j; exact ⟨le_min (hy0 j) hβ.1, min_le_right _ _⟩
    · intro j
      have hy_le1 : y j ≤ 1 := by
        have := Finset.single_le_sum (fun k _ ↦ hy0 k) (Finset.mem_univ j)
        linarith
      refine ⟨sub_nonneg.mpr (min_le_left _ _), ?_⟩
      rcases le_total (y j) β with h | h
      · have : min (y j) β = y j := min_eq_left h
        simp only [yHigh, this, sub_self]; linarith [hβ.2]
      · have : min (y j) β = β := min_eq_right h
        simp only [yHigh, this]; linarith
    · have hyh_le : ∀ j, yHigh j ≤ α j := fun j ↦ by
        rcases le_total (y j) β with h | h
        · have : min (y j) β = y j := min_eq_left h
          simp only [yHigh, this, sub_self]; exact hα0 j
        · have : min (y j) β = β := min_eq_right h
          simp only [yHigh, this]; linarith [hbound j]
      have heq_obj : knapsackObj inst i yLow yHigh =
          ∑ j, inst.cNom i j * y j + ∑ j, inst.delta i j * yHigh j := by
        simp only [knapsackObj, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by simp only [yLow, yHigh]; ring
      rw [heq_obj, subproblemObj]
      have hle_sum : ∑ j, inst.delta i j * yHigh j ≤ ∑ j, inst.delta i j * α j :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hyh_le j) (inst.hdelta i j)
      linarith
  have h2 : ∀ yLow yHigh, KnapsackFeasible inst i β p γ yLow yHigh →
      ∃ y α, SubproblemFeasible inst i β p γ y α ∧
        subproblemObj inst i y α = knapsackObj inst i yLow yHigh := by
    intro yLow yHigh ⟨hp, hsum, hL, hH⟩
    let y : Fin (inst.m i) → K := fun j ↦ yLow j + yHigh j
    let α : Fin (inst.m i) → K := fun j ↦ yHigh j
    refine ⟨y, α, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
      simp only [y] at hsum ⊢
      linarith
    · intro j; simp only [y, α]; linarith [(hL j).2]
    · intro j; simp only [y]; linarith [(hL j).1, (hH j).1]
    · intro j; exact (hH j).1
    · exact hp
    · simp only [subproblemObj, knapsackObj, y, α, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
  constructor
  · rintro ⟨⟨y, α, hf, rfl⟩, hlb⟩
    obtain ⟨yLow, yHigh, hkf, hkle⟩ := h1 y α hf
    have hge : subproblemObj inst i y α ≤ knapsackObj inst i yLow yHigh := by
      obtain ⟨y', α', hf', heq⟩ := h2 yLow yHigh hkf
      rw [← heq]; exact hlb ⟨y', α', hf', rfl⟩
    have heq_val : knapsackObj inst i yLow yHigh = subproblemObj inst i y α :=
      le_antisymm hkle hge
    refine ⟨⟨yLow, yHigh, hkf, heq_val.symm⟩, ?_⟩
    rintro w ⟨yLow', yHigh', hkf', rfl⟩
    obtain ⟨y', α', hf', heq⟩ := h2 yLow' yHigh' hkf'
    rw [← heq]; exact hlb ⟨y', α', hf', rfl⟩
  · rintro ⟨⟨yLow, yHigh, hkf, rfl⟩, hlb⟩
    obtain ⟨y, α, hf, heq⟩ := h2 yLow yHigh hkf
    refine ⟨⟨y, α, hf, heq.symm⟩, ?_⟩
    rintro w ⟨y', α', hf', rfl⟩
    obtain ⟨yLow', yHigh', hkf', hkle⟩ := h1 y' α' hf'
    exact (hlb ⟨yLow', yHigh', hkf', rfl⟩).trans hkle

omit [IsStrictOrderedRing K] in
/-- `groupOtherPieces` is a permutation of the raw pieces excluding item `p`. -/
theorem groupOtherPieces_perm (inst : RRRSInstance K) (i : Fin inst.n) (β : K)
    (p : Fin (inst.m i)) :
    (groupOtherPieces inst i β p).Perm
      (((List.finRange (inst.m i)).filter (fun j ↦ decide (j ≠ p))).flatMap fun j ↦
        [⟨j, false, ⟨inst.cNom i j, β⟩⟩,
         ⟨j, true, ⟨inst.cNom i j + inst.delta i j, 1 - β⟩⟩]) := by
  have hperm := (sortPiecesTime_perm (groupRawPieces inst i β)).filter (fun e ↦ decide (e.idx ≠ p))
  refine hperm.trans ?_
  have heq : ∀ l : List (Fin (inst.m i)),
      (l.flatMap fun j ↦
        [⟨j, false, ⟨inst.cNom i j, β⟩⟩,
         ⟨j, true, ⟨inst.cNom i j + inst.delta i j, 1 - β⟩⟩]).filter
        (fun e : IndexedPiece K (inst.m i) ↦ decide (e.idx ≠ p)) =
      (l.filter (fun j ↦ decide (j ≠ p))).flatMap fun j ↦
        [⟨j, false, ⟨inst.cNom i j, β⟩⟩,
         ⟨j, true, ⟨inst.cNom i j + inst.delta i j, 1 - β⟩⟩] := by
    intro l
    induction l with
    | nil => rfl
    | cons j js ih =>
      simp only [List.flatMap_cons, List.filter_append, List.filter_cons, List.filter_nil, ih]
      by_cases h : j ≠ p
      · simp only [decide_eq_true h, ↓reduceIte, List.flatMap_cons, List.cons_append,
          List.nil_append]
      · simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte, List.nil_append]
  rw [groupRawPieces, heq]

omit [IsStrictOrderedRing K] in
/-- `groupOtherPieces` is sorted in nondecreasing order of piece cost. -/
theorem groupOtherPieces_sorted (inst : RRRSInstance K) (i : Fin inst.n) (β : K)
    (p : Fin (inst.m i)) :
    ((groupOtherPieces inst i β p).map (·.piece)).Pairwise (fun a b ↦ a.cost ≤ b.cost) := by
  have h1 := (sortPiecesTime_sorted (groupRawPieces inst i β)).filter (fun e ↦ decide (e.idx ≠ p))
  exact List.pairwise_map.mpr h1

private theorem groupOtherPieces_cap_nonneg {inst : RRRSInstance K} {i : Fin inst.n} {β : K}
    (hβ : 0 ≤ β ∧ β ≤ 1) (p : Fin (inst.m i)) :
    ∀ q ∈ (groupOtherPieces inst i β p).map (·.piece), 0 ≤ q.cap := by
  intro q hq
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hq
  have he' := (groupOtherPieces_perm inst i β p).subset he
  simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at he'
  obtain ⟨j, _, rfl | rfl⟩ := he'
  · exact hβ.1
  · linarith [hβ.2]

omit [IsStrictOrderedRing K] in
private theorem groupOtherPieces_cap_sum (inst : RRRSInstance K) (i : Fin inst.n) (β : K)
    (p : Fin (inst.m i)) :
    (((groupOtherPieces inst i β p).map (·.piece)).map (·.cap)).sum =
      ((inst.m i - 1 : ℕ) : K) := by
  have hperm := (groupOtherPieces_perm inst i β p).map (fun e ↦ e.piece.cap)
  rw [List.map_map]
  change ((groupOtherPieces inst i β p).map (fun e ↦ e.piece.cap)).sum = _
  rw [hperm.sum_eq]
  have hmap : (((List.finRange (inst.m i)).filter (fun j ↦ decide (j ≠ p))).flatMap fun j ↦
      [⟨j, false, ⟨inst.cNom i j, β⟩⟩,
       ⟨j, true, ⟨inst.cNom i j + inst.delta i j, 1 - β⟩⟩]).map
      (fun e : IndexedPiece K (inst.m i) ↦ e.piece.cap) =
      ((List.finRange (inst.m i)).filter (fun j ↦ decide (j ≠ p))).flatMap fun _ ↦ [β, 1 - β] := by
    simp [List.map_flatMap]
  rw [hmap, list_sum_flatMap]
  have hlen : ((List.finRange (inst.m i)).filter (fun j ↦ decide (j ≠ p))).length =
      inst.m i - 1 := by
    have hnd := (List.nodup_finRange (inst.m i)).filter (fun j ↦ decide (j ≠ p))
    have hto : ((List.finRange (inst.m i)).filter (fun j ↦ decide (j ≠ p))).toFinset =
        Finset.univ.erase p := by
      ext j; simp
    rw [← List.toFinset_card_of_nodup hnd, hto, Finset.card_erase_of_mem (Finset.mem_univ p),
      Finset.card_fin]
  have hβ1 : ([β, 1 - β] : List K).sum = 1 := by simp
  simp only [hβ1, List.map_const', List.sum_replicate, nsmul_eq_mul, mul_one, hlen]

/-- Exact optimality and reconstruction for `groupSubproblemCost` (`d_{ip}^\gamma`). -/
theorem groupSubproblemCost_isSubproblemVal {inst : RRRSInstance K} {i : Fin inst.n} {β : K}
    (hβ : 0 ≤ β ∧ β ≤ 1) (p : Fin (inst.m i)) {γ : K} (hγ : IsValidGamma inst i γ) :
    IsSubproblemVal inst i β p γ (groupSubproblemCost inst i β p γ) := by
  rw [subproblem_eq_knapsack hβ]
  let S := groupOtherPieces inst i β p
  let P := S.map (·.piece)
  have hP_sort : P.Pairwise (fun a b ↦ a.cost ≤ b.cost) := groupOtherPieces_sorted inst i β p
  have hP_cap : ∀ q ∈ P, 0 ≤ q.cap := groupOtherPieces_cap_nonneg hβ p
  have hrem0 : 0 ≤ 1 - γ := sub_nonneg.mpr hγ.2.1
  have hrem_le : 1 - γ ≤ (P.map (·.cap)).sum := by
    rw [groupOtherPieces_cap_sum]
    by_cases hm1 : inst.m i = 1
    · rw [hγ.2.2 hm1, sub_self, hm1]; simp
    · have hm2 : 2 ≤ inst.m i := by have := inst.hm i; omega
      have h1 : (1 : K) ≤ ((inst.m i - 1 : ℕ) : K) := by
        exact_mod_cast (by omega : 1 ≤ inst.m i - 1)
      linarith [hγ.1]
  have hnodup : (S.map (fun e ↦ (e.idx, e.isHigh))).Nodup := by
    have hperm := sortPiecesTime_perm (groupRawPieces inst i β)
    have h1 : ((groupSortedPieces inst i β).map (fun e ↦ (e.idx, e.isHigh))).Nodup :=
      (hperm.map _).nodup_iff.mpr (groupRawPieces_keys_nodup inst i β)
    exact h1.sublist ((List.filter_sublist).map _)
  have hsum_S : ∀ (g : IndexedPiece K (inst.m i) → K),
      (S.map g).sum =
        ∑ j ∈ Finset.univ.erase p,
          (g ⟨j, false, ⟨inst.cNom i j, β⟩⟩ +
           g ⟨j, true, ⟨inst.cNom i j + inst.delta i j, 1 - β⟩⟩) := by
    intro g
    rw [((groupOtherPieces_perm inst i β p).map g).sum_eq, List.map_flatMap, list_sum_flatMap,
      sum_finset_erase_eq_list_sum]
    congr 1
    refine List.map_congr_left fun j _ ↦ by simp
  obtain ⟨ha_bnd, ha_sum, ha_cost⟩ := greedyAlloc_feasible hP_cap hrem0 hrem_le
  let a := greedyAlloc P (1 - γ)
  have ha_len : a.length = S.length := by simpa [a, P] using greedyAlloc_length P (1 - γ)
  let yLow : Fin (inst.m i) → K := fun j ↦
    if j = p then min γ β else allocLookup S a j false
  let yHigh : Fin (inst.m i) → K := fun j ↦
    if j = p then max 0 (γ - β) else allocLookup S a j true
  have hlookup_eq : ∀ (k : ℕ) (hk : k < S.length),
      (if S[k].isHigh then yHigh S[k].idx else yLow S[k].idx) = a[k]'(ha_len ▸ hk) := by
    intro k hk
    have hne_p : S[k].idx ≠ p := of_decide_eq_true (List.mem_filter.mp (List.getElem_mem hk)).2
    cases h : S[k].isHigh with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, yLow, hne_p]
      simpa [h] using allocLookup_getElem hnodup ha_len k hk
    | true =>
      simp only [↓reduceIte, yHigh, hne_p]
      simpa [h] using allocLookup_getElem hnodup ha_len k hk
  have hlist_eq : S.map (fun e ↦ if e.isHigh then yHigh e.idx else yLow e.idx) = a := by
    refine List.ext_getElem (by simp [ha_len]) fun k hk1 hk2 ↦ ?_
    simp only [List.getElem_map]
    exact hlookup_eq k (by simpa using hk1)
  have hcost_list_eq : S.map (fun e ↦ e.piece.cost *
      (if e.isHigh then yHigh e.idx else yLow e.idx)) =
      List.zipWith (fun q w ↦ q.cost * w) P a := by
    refine List.ext_getElem (by simp [P, ha_len]) fun k hk1 hk2 ↦ ?_
    simp only [List.getElem_map, List.getElem_zipWith, P]
    rw [hlookup_eq k (by simpa using hk1)]
  have hkf : KnapsackFeasible inst i β p γ yLow yHigh := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [yLow, yHigh, ↓reduceIte]
      rcases le_total γ β with h | h
      · rw [min_eq_left h, max_eq_left (sub_nonpos.mpr h), add_zero]
      · rw [min_eq_right h, max_eq_right (sub_nonneg.mpr h)]; ring
    · have h1 := hsum_S (fun e ↦ if e.isHigh then yHigh e.idx else yLow e.idx)
      simp only [Bool.false_eq_true, ↓reduceIte] at h1
      rw [← h1, hlist_eq]
      exact ha_sum
    · intro j
      by_cases hjp : j = p
      · subst hjp; simp only [yLow, ↓reduceIte]; exact ⟨le_min hγ.1 hβ.1, min_le_right _ _⟩
      · simp only [yLow, hjp, ↓reduceIte]
        have hmem : (⟨j, false, ⟨inst.cNom i j, β⟩⟩ : IndexedPiece K (inst.m i)) ∈ S := by
          rw [(groupOtherPieces_perm inst i β p).mem_iff]
          simp [List.mem_finRange, hjp]
        obtain ⟨k, hk, hSk⟩ := List.mem_iff_getElem.mp hmem
        have hb := ha_bnd k (by simpa [P] using hk)
        have hget : allocLookup S a j false = a[k]'(ha_len ▸ hk) := by
          have := allocLookup_getElem hnodup ha_len k hk
          simpa [hSk] using this
        have hcap_k : P[k]'(by simpa [P] using hk) = ⟨inst.cNom i j, β⟩ := by simp [P, hSk]
        rw [hget]
        exact ⟨hb.1, by simpa [hcap_k] using hb.2⟩
    · intro j
      by_cases hjp : j = p
      · subst hjp; simp only [yHigh, ↓reduceIte]
        exact ⟨le_max_left _ _, max_le (by linarith [hβ.2]) (by linarith [hγ.2.1])⟩
      · simp only [yHigh, hjp, ↓reduceIte]
        have hmem : (⟨j, true, ⟨inst.cNom i j + inst.delta i j, 1 - β⟩⟩ :
            IndexedPiece K (inst.m i)) ∈ S := by
          rw [(groupOtherPieces_perm inst i β p).mem_iff]
          simp [List.mem_finRange, hjp]
        obtain ⟨k, hk, hSk⟩ := List.mem_iff_getElem.mp hmem
        have hb := ha_bnd k (by simpa [P] using hk)
        have hget : allocLookup S a j true = a[k]'(ha_len ▸ hk) := by
          have := allocLookup_getElem hnodup ha_len k hk
          simpa [hSk] using this
        have hcap_k : P[k]'(by simpa [P] using hk) = ⟨inst.cNom i j + inst.delta i j, 1 - β⟩ := by
          simp [P, hSk]
        rw [hget]
        exact ⟨hb.1, by simpa [hcap_k] using hb.2⟩
  have hkobj : knapsackObj inst i yLow yHigh = groupSubproblemCost inst i β p γ := by
    have hsplit : knapsackObj inst i yLow yHigh =
        (inst.cNom i p * yLow p + (inst.cNom i p + inst.delta i p) * yHigh p) +
        ∑ j ∈ Finset.univ.erase p,
          (inst.cNom i j * yLow j + (inst.cNom i j + inst.delta i j) * yHigh j) := by
      simp only [knapsackObj, ← Finset.sum_add_distrib]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
    rw [hsplit]
    have h1 := hsum_S (fun e ↦ e.piece.cost * (if e.isHigh then yHigh e.idx else yLow e.idx))
    simp only [Bool.false_eq_true, ↓reduceIte] at h1
    rw [← h1, hcost_list_eq, pieceListCost_eq_zipWith_sum P a (by simp [P, ha_len]), ha_cost]
    simp only [groupSubproblemCost, selfItemCost, yLow, yHigh, ↓reduceIte]
    rfl
  refine ⟨⟨yLow, yHigh, hkf, hkobj.symm⟩, ?_⟩
  rintro w ⟨yLow', yHigh', ⟨hp', hsum', hL', hH'⟩, rfl⟩
  let wList : List K := S.map (fun e ↦ if e.isHigh then yHigh' e.idx else yLow' e.idx)
  have hw_len : wList.length = P.length := by simp [wList, P]
  have hw_bnd : ∀ (k : ℕ) (hk : k < P.length),
      0 ≤ wList[k]'(hw_len ▸ hk) ∧ wList[k]'(hw_len ▸ hk) ≤ P[k].cap := by
    intro k hk
    have hkS : k < S.length := by simpa [P] using hk
    have hmem' := (groupOtherPieces_perm inst i β p).subset (List.getElem_mem hkS)
    simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hmem'
    obtain ⟨j, _, hj | hj⟩ := hmem'
    · simp only [wList, P, List.getElem_map, hj, Bool.false_eq_true, ↓reduceIte]; exact hL' j
    · simp only [wList, P, List.getElem_map, hj, ↓reduceIte]; exact hH' j
  have hw_sum : wList.sum = 1 - γ := by
    have h1 := hsum_S (fun e ↦ if e.isHigh then yHigh' e.idx else yLow' e.idx)
    simp only [Bool.false_eq_true, ↓reduceIte] at h1
    rw [← hsum', ← h1]
  have hw_cost : pieceListCost P wList =
      ∑ j ∈ Finset.univ.erase p,
        (inst.cNom i j * yLow' j + (inst.cNom i j + inst.delta i j) * yHigh' j) := by
    rw [← pieceListCost_eq_zipWith_sum P wList hw_len]
    have hz : List.zipWith (fun q x ↦ q.cost * x) P wList =
        S.map (fun e ↦ e.piece.cost * (if e.isHigh then yHigh' e.idx else yLow' e.idx)) := by
      refine List.ext_getElem (by simp [P, wList]) fun k hk1 hk2 ↦ by simp [P, wList]
    rw [hz]
    simpa using hsum_S (fun e ↦ e.piece.cost * (if e.isHigh then yHigh' e.idx else yLow' e.idx))
  have hgreedy_le := greedyCost_le hP_sort hP_cap hw_len hw_bnd
  rw [hw_sum, hw_cost] at hgreedy_le
  have hself_le : selfItemCost inst i β γ p ≤
      inst.cNom i p * yLow' p + (inst.cNom i p + inst.delta i p) * yHigh' p := by
    have h1 : selfItemCost inst i β γ p =
        inst.cNom i p * γ + inst.delta i p * max 0 (γ - β) := by
      simp only [selfItemCost]
      rcases le_total γ β with h | h
      · rw [min_eq_left h, max_eq_left (sub_nonpos.mpr h)]; ring
      · rw [min_eq_right h, max_eq_right (sub_nonneg.mpr h)]; ring
    have h2 : inst.cNom i p * yLow' p + (inst.cNom i p + inst.delta i p) * yHigh' p =
        inst.cNom i p * γ + inst.delta i p * yHigh' p := by rw [← hp']; ring
    rw [h1, h2]
    have hge : max 0 (γ - β) ≤ yHigh' p := max_le (hH' p).1 (by linarith [(hL' p).2, hp'])
    have hmul := mul_le_mul_of_nonneg_left hge (inst.hdelta i p)
    linarith
  have hsplit : knapsackObj inst i yLow' yHigh' =
      (inst.cNom i p * yLow' p + (inst.cNom i p + inst.delta i p) * yHigh' p) +
      ∑ j ∈ Finset.univ.erase p,
        (inst.cNom i j * yLow' j + (inst.cNom i j + inst.delta i j) * yHigh' j) := by
    simp only [knapsackObj, ← Finset.sum_add_distrib]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
  rw [groupSubproblemCost, hsplit]
  linarith

/-- Minimum total group cost `f_i^\gamma = min_{p ∈ [m_i]} (C_{ip} + d_{ip}^\gamma)`. -/
def groupArcCost (inst : RRRSInstance K) (i : Fin inst.n) (β γ : K) : K :=
  let p0 : Fin (inst.m i) := ⟨0, inst.hm i⟩
  (List.finRange (inst.m i)).foldl
    (fun best p ↦ min best (inst.C i p + groupSubproblemCost inst i β p γ))
    (inst.C i p0 + groupSubproblemCost inst i β p0 γ)

/-- Argmin item `j_i^\gamma ∈ [m_i]` attaining `f_i^\gamma`. -/
def groupArcItem (inst : RRRSInstance K) (i : Fin inst.n) (β γ : K) : Fin (inst.m i) :=
  let p0 : Fin (inst.m i) := ⟨0, inst.hm i⟩
  ((List.finRange (inst.m i)).foldl
    (fun (best : K × Fin (inst.m i)) p ↦
      let v := inst.C i p + groupSubproblemCost inst i β p γ
      if v < best.1 then (v, p) else best)
    (inst.C i p0 + groupSubproblemCost inst i β p0 γ, p0)).2

/-- Exact specification of `groupArcCost` (`f_i^\gamma`) and `groupArcItem` (`j_i^\gamma`):
attained by an optimal local allocation and a lower bound on all feasible ones. -/
theorem groupArcCost_spec {inst : RRRSInstance K} {i : Fin inst.n} {β : K}
    (hβ : 0 ≤ β ∧ β ≤ 1) {γ : K} (hγ : IsValidGamma inst i γ) :
    (∃ y α, SubproblemFeasible inst i β (groupArcItem inst i β γ) γ y α ∧
      inst.C i (groupArcItem inst i β γ) + subproblemObj inst i y α =
        groupArcCost inst i β γ) ∧
    (∀ p y α, SubproblemFeasible inst i β p γ y α →
      groupArcCost inst i β γ ≤ inst.C i p + subproblemObj inst i y α) := by
  let f : Fin (inst.m i) → K := fun p ↦ inst.C i p + groupSubproblemCost inst i β p γ
  let p0 : Fin (inst.m i) := ⟨0, inst.hm i⟩
  have hfold := foldl_min_spec f (List.finRange (inst.m i)) p0
  have hfst : groupArcCost inst i β γ = f (groupArcItem inst i β γ) := by
    rw [groupArcCost, foldl_min_eq_fst f]
    exact hfold.1
  constructor
  · obtain ⟨⟨y, α, hf, heq⟩, _⟩ :=
      groupSubproblemCost_isSubproblemVal hβ (groupArcItem inst i β γ) hγ
    refine ⟨y, α, hf, ?_⟩
    rw [hfst]; simp only [f, ← heq]
  · intro p y α hf
    have hle1 : groupArcCost inst i β γ ≤ f p := by
      rw [groupArcCost, foldl_min_eq_fst f]
      exact hfold.2.2 p (List.mem_finRange p)
    have hle2 : groupSubproblemCost inst i β p γ ≤ subproblemObj inst i y α :=
      (groupSubproblemCost_isSubproblemVal hβ p hγ).2 ⟨y, α, hf, rfl⟩
    simp only [f] at hle1
    linarith

/-- Output table of `f_i^\gamma` and `j_i^\gamma` for all candidate tags `GammaTag m` in group `i`.
-/
structure GroupArcTable (K : Type*) (m_i : ℕ) where
  /-- `(f_i^0, j_i^0)` for `γ = 0`. -/
  atZero : K × Fin m_i
  /-- `(f_i^β, j_i^β)` for `γ = β`. -/
  atBeta : K × Fin m_i
  /-- List of `(f_i^{1 - ℓβ}, j_i^{1 - ℓβ})` for `ℓ = 0, ..., m - 1`. -/
  atOneSub : List (K × Fin m_i)

/-- Look up `(f_i^\gamma, j_i^\gamma)` in a `GroupArcTable`. -/
def GroupArcTable.lookup {m_i m : ℕ} (tab : GroupArcTable K m_i) (defaultItem : Fin m_i) :
    GammaTag m → K × Fin m_i
  | GammaTag.zero => tab.atZero
  | GammaTag.beta => tab.atBeta
  | GammaTag.oneSub ℓ => tab.atOneSub.getD ℓ.1 (0, defaultItem)

omit [LinearOrder K] [IsStrictOrderedRing K] in
@[simp]
theorem GroupArcTable.lookup_zero {m_i m : ℕ} (tab : GroupArcTable K m_i)
    (defaultItem : Fin m_i) :
    tab.lookup defaultItem (GammaTag.zero : GammaTag m) = tab.atZero := by rfl

omit [LinearOrder K] [IsStrictOrderedRing K] in
@[simp]
theorem GroupArcTable.lookup_beta {m_i m : ℕ} (tab : GroupArcTable K m_i)
    (defaultItem : Fin m_i) :
    tab.lookup defaultItem (GammaTag.beta : GammaTag m) = tab.atBeta := by rfl

omit [LinearOrder K] [IsStrictOrderedRing K] in
@[simp]
theorem GroupArcTable.lookup_oneSub {m_i m : ℕ} (tab : GroupArcTable K m_i)
    (defaultItem : Fin m_i) (ℓ : Fin m) :
    tab.lookup defaultItem (GammaTag.oneSub ℓ) = tab.atOneSub.getD ℓ.1 (0, defaultItem) := by rfl

/-- Evaluate `C_{ip} + d_{ip}^\gamma` for one item `p` across all `γ ∈ {0, β, 1 - ℓβ}`
(`0 ≤ ℓ < m`) using the two-pointer prefix-sum sweep in `O(m_i + m)` time. -/
def evalItemAllGammasTime (inst : RRRSInstance K) (i : Fin inst.n) (β : K)
    (sortedPieces : List (IndexedPiece K (inst.m i))) (p : Fin (inst.m i)) :
    TimeM ℕ (K × K × List K) :=
  do
    let other ← filterOtherPiecesTime p sortedPieces
    let d0 ← greedyCostTime other 1
    let dβ ← greedyCostTime other (1 - β)
    let rems : List K := (List.range inst.maxGroupSize).map (fun ℓ : ℕ ↦ (ℓ : K) * β)
    let dList ← sweepTwoPointerTime rems other 0 0
    let c0 := inst.C i p + selfItemCost inst i β 0 p + d0
    let cβ := inst.C i p + selfItemCost inst i β β p + dβ
    let cList := (List.finRange inst.maxGroupSize).zipWith
      (fun ℓ d ↦ inst.C i p + selfItemCost inst i β (1 - (ℓ.1 : K) * β) p + d) dList
    ⟨(c0, cβ, cList), inst.maxGroupSize + 4⟩

omit [IsStrictOrderedRing K] in
private theorem evalItemAllGammasTime_len (inst : RRRSInstance K) (i : Fin inst.n) (β : K)
    (sortedPieces : List (IndexedPiece K (inst.m i))) (p : Fin (inst.m i)) :
    (evalItemAllGammasTime inst i β sortedPieces p).ret.2.2.length = inst.maxGroupSize := by
  simp only [evalItemAllGammasTime, TimeM.ret_bind, List.length_zipWith, List.length_finRange,
    sweepTwoPointerTime_length, List.length_map, List.length_range, min_self]

private theorem evalItemAllGammasTime_ret {inst : RRRSInstance K} {i : Fin inst.n} {β : K}
    (hβ : 0 ≤ β ∧ β ≤ 1) (p : Fin (inst.m i)) :
    let res := (evalItemAllGammasTime inst i β (groupSortedPieces inst i β) p).ret
    res.1 = inst.C i p + groupSubproblemCost inst i β p 0 ∧
    res.2.1 = inst.C i p + groupSubproblemCost inst i β p β ∧
    ∀ (ℓ : Fin inst.maxGroupSize),
      res.2.2[ℓ.1]'(by rw [evalItemAllGammasTime_len]; exact ℓ.2) =
        inst.C i p + groupSubproblemCost inst i β p (1 - (ℓ.1 : K) * β) := by
  have hfilt : (filterOtherPiecesTime p (groupSortedPieces inst i β)).ret =
      (groupOtherPieces inst i β p).map (·.piece) :=
    filterOtherPiecesTime_ret p (groupSortedPieces inst i β)
  have hd0 : (greedyCostTime ((groupOtherPieces inst i β p).map (·.piece)) 1).ret =
      greedyCost ((groupOtherPieces inst i β p).map (·.piece)) (1 - 0) := by
    rw [greedyCostTime_ret, sub_zero]
  have hdβ : (greedyCostTime ((groupOtherPieces inst i β p).map (·.piece)) (1 - β)).ret =
      greedyCost ((groupOtherPieces inst i β p).map (·.piece)) (1 - β) :=
    greedyCostTime_ret _ _
  have hrems_sort :
      ((List.range inst.maxGroupSize).map (fun ℓ : ℕ ↦ (ℓ : K) * β)).Pairwise (· ≤ ·) := by
    rw [List.pairwise_map]
    exact List.pairwise_lt_range.imp fun {a b} hab ↦
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hab.le) hβ.1
  have hrems_ge : ∀ r ∈ (List.range inst.maxGroupSize).map (fun ℓ : ℕ ↦ (ℓ : K) * β),
      (0 : K) ≤ r := by
    intro r hr
    obtain ⟨ℓ, _, rfl⟩ := List.mem_map.mp hr
    exact mul_nonneg (Nat.cast_nonneg ℓ) hβ.1
  have hsweep := sweepTwoPointerTime_ret
    ((List.range inst.maxGroupSize).map (fun ℓ : ℕ ↦ (ℓ : K) * β))
    ((groupOtherPieces inst i β p).map (·.piece)) 0 0 hrems_sort hrems_ge
    (groupOtherPieces_cap_nonneg hβ p)
  refine ⟨?_, ?_, fun ℓ ↦ ?_⟩
  · simp only [evalItemAllGammasTime, TimeM.ret_bind, hfilt, hd0, groupSubproblemCost]; ring
  · simp only [evalItemAllGammasTime, TimeM.ret_bind, hfilt, hdβ, groupSubproblemCost]; ring
  · have hget_zip :
        ((evalItemAllGammasTime inst i β (groupSortedPieces inst i β) p).ret.2.2)[ℓ.1]'(by
          rw [evalItemAllGammasTime_len]; exact ℓ.2) =
        inst.C i p + selfItemCost inst i β (1 - (ℓ.1 : K) * β) p +
          ((sweepTwoPointerTime
            ((List.range inst.maxGroupSize).map (fun ℓ : ℕ ↦ (ℓ : K) * β))
            (filterOtherPiecesTime p (groupSortedPieces inst i β)).ret 0 0).ret)[ℓ.1]'(by
              rw [sweepTwoPointerTime_length, List.length_map, List.length_range]; exact ℓ.2) := by
      simp [evalItemAllGammasTime]
    rw [hget_zip]
    have hsw_get :
        ((sweepTwoPointerTime
          ((List.range inst.maxGroupSize).map (fun ℓ : ℕ ↦ (ℓ : K) * β))
          (filterOtherPiecesTime p (groupSortedPieces inst i β)).ret 0 0).ret)[ℓ.1]'(by
            rw [sweepTwoPointerTime_length, List.length_map, List.length_range]; exact ℓ.2) =
        greedyCost ((groupOtherPieces inst i β p).map (·.piece)) ((ℓ.1 : K) * β) := by
      have h1 : (sweepTwoPointerTime
          ((List.range inst.maxGroupSize).map (fun ℓ : ℕ ↦ (ℓ : K) * β))
          (filterOtherPiecesTime p (groupSortedPieces inst i β)).ret 0 0).ret =
          ((List.range inst.maxGroupSize).map (fun ℓ : ℕ ↦ (ℓ : K) * β)).map
            (fun r ↦ 0 + greedyCost ((groupOtherPieces inst i β p).map (·.piece)) (r - 0)) := by
        rw [hfilt, hsweep]
      simp only [h1, List.getElem_map, List.getElem_range, sub_zero, zero_add]
    rw [hsw_get, groupSubproblemCost]
    have hsub : 1 - (1 - (ℓ.1 : K) * β) = (ℓ.1 : K) * β := by ring
    rw [hsub]; ring

omit [IsStrictOrderedRing K] in
private theorem evalItemAllGammasTime_time_le (inst : RRRSInstance K) (i : Fin inst.n) (β : K)
    (sortedPieces : List (IndexedPiece K (inst.m i)))
    (hlen : sortedPieces.length = 2 * inst.m i) (p : Fin (inst.m i)) :
    (evalItemAllGammasTime inst i β sortedPieces p).time ≤
      10 * inst.maxGroupSize + 10 := by
  simp only [evalItemAllGammasTime, TimeM.time_bind]
  have h1 := filterOtherPiecesTime_time_le p sortedPieces
  have hother_len : (filterOtherPiecesTime p sortedPieces).ret.length ≤ 2 * inst.m i := by
    rw [filterOtherPiecesTime_ret, List.length_map]
    exact (List.length_filter_le _ _).trans (le_of_eq hlen)
  have h2 := greedyCostTime_time_le (filterOtherPiecesTime p sortedPieces).ret 1
  have h3 := greedyCostTime_time_le (filterOtherPiecesTime p sortedPieces).ret (1 - β)
  have h4 := sweepTwoPointerTime_time_le
    ((List.range inst.maxGroupSize).map (fun ℓ : ℕ ↦ (ℓ : K) * β))
    (filterOtherPiecesTime p sortedPieces).ret 0 0
  simp only [List.length_map, List.length_range] at h4
  have hm := inst.le_maxGroupSize i
  omega

/-- Fold over `ps : List (Fin (inst.m i))` updating the running minimum `GroupArcTable`. -/
def foldGroupItemsTime (inst : RRRSInstance K) (i : Fin inst.n) (β : K)
    (sortedPieces : List (IndexedPiece K (inst.m i))) :
    List (Fin (inst.m i)) → GroupArcTable K (inst.m i) → TimeM ℕ (GroupArcTable K (inst.m i))
  | [], acc => ⟨acc, 1⟩
  | p :: ps, acc =>
    do
      let (c0, cβ, cList) ← evalItemAllGammasTime inst i β sortedPieces p
      let newZero := if c0 < acc.atZero.1 then (c0, p) else acc.atZero
      let newBeta := if cβ < acc.atBeta.1 then (cβ, p) else acc.atBeta
      let newOneSub ← updateMinListTime p acc.atOneSub cList
      foldGroupItemsTime inst i β sortedPieces ps ⟨newZero, newBeta, newOneSub⟩

/-- Compute the entire table of `f_i^\gamma` and `j_i^\gamma` for group `i`
across all `γ ∈ {0, β, 1 - ℓβ}` (`0 ≤ ℓ < m`) in `O(m^2)` `TimeM ℕ` operations (`main.tex:395`). -/
def computeGroupArcCostsTime (inst : RRRSInstance K) (i : Fin inst.n) (β : K) :
    TimeM ℕ (GroupArcTable K (inst.m i)) :=
  do
    let sorted ← sortPiecesTime (groupRawPieces inst i β)
    let p0 : Fin (inst.m i) := ⟨0, inst.hm i⟩
    let (c0, cβ, cList) ← evalItemAllGammasTime inst i β sorted p0
    let init : GroupArcTable K (inst.m i) :=
      ⟨(c0, p0), (cβ, p0), cList.map (fun v ↦ (v, p0))⟩
    foldGroupItemsTime inst i β sorted (List.finRange (inst.m i)) init

omit [IsStrictOrderedRing K] in
private theorem foldGroupItemsTime_len (inst : RRRSInstance K) (i : Fin inst.n) (β : K)
    (sortedPieces : List (IndexedPiece K (inst.m i)))
    (ps : List (Fin (inst.m i))) (acc : GroupArcTable K (inst.m i)) :
    (foldGroupItemsTime inst i β sortedPieces ps acc).ret.atOneSub.length =
      acc.atOneSub.length := by
  induction ps generalizing acc with
  | nil => rfl
  | cons p ps ih =>
    simp only [foldGroupItemsTime, TimeM.ret_bind]
    rw [ih, updateMinListTime_length]

private theorem foldGroupItemsTime_eq_foldl {inst : RRRSInstance K} {i : Fin inst.n} {β : K}
    (hβ : 0 ≤ β ∧ β ≤ 1) (ps : List (Fin (inst.m i))) (acc : GroupArcTable K (inst.m i))
    (hacc_len : acc.atOneSub.length = inst.maxGroupSize) :
    let res := (foldGroupItemsTime inst i β (groupSortedPieces inst i β) ps acc).ret
    res.atZero = ps.foldl (fun b p ↦
      let v := inst.C i p + groupSubproblemCost inst i β p 0
      if v < b.1 then (v, p) else b) acc.atZero ∧
    res.atBeta = ps.foldl (fun b p ↦
      let v := inst.C i p + groupSubproblemCost inst i β p β
      if v < b.1 then (v, p) else b) acc.atBeta ∧
    ∀ (ℓ : Fin inst.maxGroupSize),
      res.atOneSub[ℓ.1]'(by rw [foldGroupItemsTime_len, hacc_len]; exact ℓ.2) =
      ps.foldl (fun b p ↦
        let v := inst.C i p + groupSubproblemCost inst i β p (1 - (ℓ.1 : K) * β)
        if v < b.1 then (v, p) else b) (acc.atOneSub[ℓ.1]'(by rw [hacc_len]; exact ℓ.2)) := by
  induction ps generalizing acc with
  | nil => exact ⟨rfl, rfl, fun _ ↦ rfl⟩
  | cons p ps ih =>
    have hev := evalItemAllGammasTime_ret hβ p
    dsimp only at hev
    obtain ⟨hc0, hcβ, hcget⟩ := hev
    simp only [foldGroupItemsTime, TimeM.ret_bind]
    let resP := (evalItemAllGammasTime inst i β (groupSortedPieces inst i β) p).ret
    have hresP_len : resP.2.2.length = inst.maxGroupSize :=
      evalItemAllGammasTime_len inst i β (groupSortedPieces inst i β) p
    let acc' : GroupArcTable K (inst.m i) :=
      ⟨if resP.1 < acc.atZero.1 then (resP.1, p) else acc.atZero,
       if resP.2.1 < acc.atBeta.1 then (resP.2.1, p) else acc.atBeta,
       (updateMinListTime p acc.atOneSub resP.2.2).ret⟩
    have hupd_len : acc'.atOneSub.length = inst.maxGroupSize := by
      simp only [acc', updateMinListTime_length, hacc_len]
    have hih := ih acc' hupd_len
    refine ⟨?_, ?_, fun ℓ ↦ ?_⟩
    · change (foldGroupItemsTime inst i β (groupSortedPieces inst i β) ps acc').ret.atZero = _
      rw [hih.1]
      simp only [acc', resP, hc0, List.foldl_cons]
    · change (foldGroupItemsTime inst i β (groupSortedPieces inst i β) ps acc').ret.atBeta = _
      rw [hih.2.1]
      simp only [acc', resP, hcβ, List.foldl_cons]
    · change (foldGroupItemsTime inst i β (groupSortedPieces inst i β) ps acc').ret.atOneSub[ℓ.1]'
        (by rw [foldGroupItemsTime_len, hupd_len]; exact ℓ.2) = _
      rw [hih.2.2 ℓ]
      simp only [List.foldl_cons, acc']
      have hget := updateMinListTime_getElem p acc.atOneSub resP.2.2
        (hresP_len.trans hacc_len.symm) ℓ.1 (by rw [hacc_len]; exact ℓ.2)
      have hget_ℓ : resP.2.2[ℓ.1]'(by rw [hresP_len]; exact ℓ.2) =
          inst.C i p + groupSubproblemCost inst i β p (1 - (ℓ.1 : K) * β) := hcget ℓ
      rw [hget, hget_ℓ]

/-- Exact correctness of `computeGroupArcCostsTime`: every `GammaTag` lookup yields
`(groupArcCost, groupArcItem)`, i.e. `(f_i^\gamma, j_i^\gamma)`. -/
theorem computeGroupArcCostsTime_spec {inst : RRRSInstance K} {i : Fin inst.n} {β : K}
    (hβ : 0 ≤ β ∧ β ≤ 1) (tag : GammaTag inst.maxGroupSize) :
    (computeGroupArcCostsTime inst i β).ret.lookup ⟨0, inst.hm i⟩ tag =
      (groupArcCost inst i β (gammaVal β tag), groupArcItem inst i β (gammaVal β tag)) := by
  let p0 : Fin (inst.m i) := ⟨0, inst.hm i⟩
  have hev0 := evalItemAllGammasTime_ret (inst := inst) (i := i) hβ p0
  dsimp only at hev0
  obtain ⟨hc0, hcβ, hcget⟩ := hev0
  set res0 := (evalItemAllGammasTime inst i β (groupSortedPieces inst i β) p0).ret
  let init : GroupArcTable K (inst.m i) :=
    ⟨(res0.1, p0), (res0.2.1, p0), res0.2.2.map (fun v ↦ (v, p0))⟩
  have hinit_len : init.atOneSub.length = inst.maxGroupSize := by
    simp [init, res0, evalItemAllGammasTime_len]
  have hfold := foldGroupItemsTime_eq_foldl hβ (List.finRange (inst.m i)) init hinit_len
  have hret : (computeGroupArcCostsTime inst i β).ret =
      (foldGroupItemsTime inst i β (groupSortedPieces inst i β)
        (List.finRange (inst.m i)) init).ret := by
    simp [computeGroupArcCostsTime, groupSortedPieces, init, res0, p0]
  rw [hret]
  cases tag with
  | zero =>
    simp only [GroupArcTable.lookup, gammaVal]
    rw [hfold.1]
    have hfst := foldl_min_eq_fst
      (fun p ↦ inst.C i p + groupSubproblemCost inst i β p 0) (List.finRange (inst.m i)) p0
    exact Prod.ext (by simpa [groupArcCost, init, hc0] using hfst.symm)
      (by simp [groupArcItem, init, hc0, p0])
  | beta =>
    simp only [GroupArcTable.lookup, gammaVal]
    rw [hfold.2.1]
    have hfst := foldl_min_eq_fst
      (fun p ↦ inst.C i p + groupSubproblemCost inst i β p β) (List.finRange (inst.m i)) p0
    exact Prod.ext (by simpa [groupArcCost, init, hcβ] using hfst.symm)
      (by simp [groupArcItem, init, hcβ, p0])
  | oneSub ℓ =>
    simp only [GroupArcTable.lookup, gammaVal]
    have hlen_res : (foldGroupItemsTime inst i β (groupSortedPieces inst i β)
        (List.finRange (inst.m i)) init).ret.atOneSub.length = inst.maxGroupSize := by
      rw [foldGroupItemsTime_len, hinit_len]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
      hfold.2.2 ℓ]
    have hinit_ℓ : init.atOneSub[ℓ.1]'(by rw [hinit_len]; exact ℓ.2) =
        (inst.C i p0 + groupSubproblemCost inst i β p0 (1 - (ℓ.1 : K) * β), p0) := by
      simp only [init, List.getElem_map]
      exact Prod.ext (hcget ℓ) rfl
    rw [hinit_ℓ]
    have hfst := foldl_min_eq_fst
      (fun p ↦ inst.C i p + groupSubproblemCost inst i β p (1 - (ℓ.1 : K) * β))
      (List.finRange (inst.m i)) p0
    exact Prod.ext (by simpa [groupArcCost, p0] using hfst.symm)
      (by simp [groupArcItem, p0])

omit [IsStrictOrderedRing K] in
private theorem foldGroupItemsTime_time_le (inst : RRRSInstance K) (i : Fin inst.n) (β : K)
    (sortedPieces : List (IndexedPiece K (inst.m i)))
    (hlen : sortedPieces.length = 2 * inst.m i)
    (ps : List (Fin (inst.m i))) (acc : GroupArcTable K (inst.m i))
    (hacc : acc.atOneSub.length = inst.maxGroupSize) :
    (foldGroupItemsTime inst i β sortedPieces ps acc).time ≤
      ps.length * (11 * inst.maxGroupSize + 11) + 1 := by
  induction ps generalizing acc with
  | nil => simp [foldGroupItemsTime]
  | cons p ps ih =>
    simp only [foldGroupItemsTime, TimeM.time_bind]
    set resP := (evalItemAllGammasTime inst i β sortedPieces p).ret
    have hev := evalItemAllGammasTime_time_le inst i β sortedPieces hlen p
    have hupd := updateMinListTime_time_le p acc.atOneSub resP.2.2
    let acc' : GroupArcTable K (inst.m i) :=
      ⟨if resP.1 < acc.atZero.1 then (resP.1, p) else acc.atZero,
       if resP.2.1 < acc.atBeta.1 then (resP.2.1, p) else acc.atBeta,
       (updateMinListTime p acc.atOneSub resP.2.2).ret⟩
    have hupd_len : acc'.atOneSub.length = inst.maxGroupSize := by
      simp only [acc', updateMinListTime_length, hacc]
    have hih := ih acc' hupd_len
    simp only [List.length_cons]
    nlinarith

omit [IsStrictOrderedRing K] in
/-- Quadratic `O(m^2)` operation-count bound for computing `f_i^\gamma` and `j_i^\gamma` for all
candidate `γ` in group `i` (`main.tex:395`, `main.tex:442`). -/
theorem computeGroupArcCostsTime_time_le (inst : RRRSInstance K) (i : Fin inst.n) (β : K) :
    (computeGroupArcCostsTime inst i β).time ≤ 16 * (inst.maxGroupSize + 1) ^ 2 := by
  simp only [computeGroupArcCostsTime, TimeM.time_bind]
  set sorted := (sortPiecesTime (groupRawPieces inst i β)).ret
  have hsort := sortPiecesTime_time_le (groupRawPieces inst i β)
  rw [groupRawPieces_length] at hsort
  have hsorted_len : sorted.length = 2 * inst.m i := by
    rw [(sortPiecesTime_perm _).length_eq, groupRawPieces_length]
  let p0 : Fin (inst.m i) := ⟨0, inst.hm i⟩
  set res0 := (evalItemAllGammasTime inst i β sorted p0).ret
  have hev0 := evalItemAllGammasTime_time_le inst i β sorted hsorted_len p0
  let init : GroupArcTable K (inst.m i) :=
    ⟨(res0.1, p0), (res0.2.1, p0), res0.2.2.map (fun v ↦ (v, p0))⟩
  have hinit_len : init.atOneSub.length = inst.maxGroupSize := by
    simp only [init, List.length_map, res0, evalItemAllGammasTime_len]
  have hfold := foldGroupItemsTime_time_le inst i β sorted hsorted_len
    (List.finRange (inst.m i)) init hinit_len
  simp only [List.length_finRange] at hfold
  have hm := inst.le_maxGroupSize i
  nlinarith

end SubproblemEquivalence

end Papers.arxiv_2608_15836
