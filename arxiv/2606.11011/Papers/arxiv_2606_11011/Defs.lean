module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
George E. Andrews, Mohamed El Bachraoui, Aritram Dhar, Ankush Goswami, and Runqiao Li,
"Weighted partitions with interval restrictions: exact formulas and a bivariate master identity",
arXiv:2606.11011, https://arxiv.org/abs/2606.11011. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Interval-Restricted Weighted Partitions: Core Definitions

Foundational definitions for the interval-restricted partition families of Andrews, El Bachraoui,
Dhar, Goswami, and Li (arXiv:2606.11011).

All partition families are modeled directly on Mathlib's canonical `Nat.Partition n` type,
formalizing the families $a_2(n)$, $b_2(n)$, their signed counts $a_2''(n)$, $b_2''(n)$, the
non-compulsory-part refinements $a_2(n; r)$, $b_2(n; r)$, the bivariate generating functions
$\mathcal{A}(z, q), \mathcal{B}(z, q) \in \mathbb{Z}[z]\llbracket q \rrbracket$, the arithmetic
and periodicity sequences $\chi, \beta, \rho, \mu_u$, and small-$n$ sanity evaluations for
$n \le 6$.

## Main declarations

* **Partition predicates and finsets**: `IsIntervalWith`, `IsA2PartitionWith`,
  `IsB2PartitionWith`, `IsA2Partition`, `IsB2Partition`, `IsA2PartitionWith.unique_params`,
  `IsB2PartitionWith.unique_params`, `IsA2Partition.isB2Partition`, `partsGtOneCount`,
  `nonCompulsoryCount`, `a2Finset`, `b2Finset`, `a2RefinedFinset`, `b2RefinedFinset`,
  `a2SliceFinset`, `b2SliceFinset`.
* **Exact counting functions**: `a2Refined`, `b2Refined`, `a2`, `b2`, `a2Signed`, `b2Signed`,
  `a2Refined_eq_zero_of_lt`, `b2Refined_eq_zero_of_lt`, `a2_eq_sum_a2Refined`,
  `b2_eq_sum_b2Refined`, `a2Signed_eq_sum_a2Refined`, `b2Signed_eq_sum_b2Refined`,
  and small-$n$ evaluations for $n \le 6$.
* **Arithmetic and periodicity functions**: `chi`, `tri`, `triIndex`, `beta`, `rho`, `muU`.
* **Formal power series**: `calA`, `calB`, `genA2`, `genB2`, `genA2Signed`, `genB2Signed`,
  `genA2Refined`, `genB2Refined`, `falseThetaSeries`, `coeff_coeff_calA`, `coeff_coeff_calB`,
  `map_eval_one_calA`, `map_eval_one_calB`, `map_eval_neg_one_calA`, `map_eval_neg_one_calB`,
  `map_eval_zero_calA`, `map_eval_zero_calB`.

## Source correspondence

* Section 1 (Eqs. (1.3) and (1.5) of arXiv:2606.11011):
  `IsA2PartitionWith`, `IsB2PartitionWith`, `a2`, `b2`, `a2Signed`, `b2Signed`,
  `a2Refined`, `b2Refined`, `calA`, `calB`, `map_eval_one_calA`, `map_eval_one_calB`,
  `map_eval_neg_one_calA`, `map_eval_neg_one_calB`.
* Section 1 (Conjecture 1, Corollary 1, Corollary 4, Eq. (1.15) of arXiv:2606.11011):
  `chi`, `tri`, `beta`, `rho`, `muU`, `falseThetaSeries`.

-/

public section

namespace Papers.arxiv_2606_11011

open Finset

/-! ### Interval-restricted partition predicates -/

section PartitionPredicates

/-- Unified interval-restricted partition predicate parameterized by `hasTopOdd`: when `false`,
parts `> 1` lie in `[2k, 2l - 2]` (`a₂`); when `true`, in `[2k, 2l - 1]` (`b₂`). -/
@[expose, nolint defsWithUnderscore]
def IsIntervalWith (hasTopOdd : Bool) {n : ℕ} (l k : ℕ) (p : Nat.Partition n) : Prop :=
  2 ≤ l ∧ 1 ≤ k ∧ k ≤ l - 1 ∧ p.parts.count 1 = l - 1 ∧ 2 * k ∈ p.parts ∧
    (∀ m ∈ p.parts, 1 < m → 2 * k ≤ m ∧ m ≤ 2 * l - 2 + if hasTopOdd then 1 else 0) ∧
    (∀ m ∈ p.parts, 1 < m → Odd m → p.parts.count m = 1)

theorem isIntervalWith_def {hasTopOdd : Bool} {n l k : ℕ} {p : Nat.Partition n} :
    IsIntervalWith hasTopOdd l k p ↔
      2 ≤ l ∧ 1 ≤ k ∧ k ≤ l - 1 ∧ p.parts.count 1 = l - 1 ∧ 2 * k ∈ p.parts ∧
        (∀ m ∈ p.parts, 1 < m → 2 * k ≤ m ∧ m ≤ 2 * l - 2 + if hasTopOdd then 1 else 0) ∧
        (∀ m ∈ p.parts, 1 < m → Odd m → p.parts.count m = 1) := Iff.rfl

/-- `p` is an `a₂`-type partition of `n` with parameters `(l, k)`. -/
@[expose, nolint defsWithUnderscore]
def IsA2PartitionWith {n : ℕ} (l k : ℕ) (p : Nat.Partition n) : Prop :=
  2 ≤ l ∧ 1 ≤ k ∧ k ≤ l - 1 ∧ p.parts.count 1 = l - 1 ∧ 2 * k ∈ p.parts ∧
    (∀ m ∈ p.parts, 1 < m → 2 * k ≤ m ∧ m ≤ 2 * l - 2) ∧
    (∀ m ∈ p.parts, 1 < m → Odd m → p.parts.count m = 1)

/-- `p` is a `b₂`-type partition of `n` with parameters `(l, k)`. -/
@[expose, nolint defsWithUnderscore]
def IsB2PartitionWith {n : ℕ} (l k : ℕ) (p : Nat.Partition n) : Prop :=
  2 ≤ l ∧ 1 ≤ k ∧ k ≤ l - 1 ∧ p.parts.count 1 = l - 1 ∧ 2 * k ∈ p.parts ∧
    (∀ m ∈ p.parts, 1 < m → 2 * k ≤ m ∧ m ≤ 2 * l - 1) ∧
    (∀ m ∈ p.parts, 1 < m → Odd m → p.parts.count m = 1)

theorem isA2PartitionWith_def {n l k : ℕ} {p : Nat.Partition n} :
    IsA2PartitionWith l k p ↔
      2 ≤ l ∧ 1 ≤ k ∧ k ≤ l - 1 ∧ p.parts.count 1 = l - 1 ∧ 2 * k ∈ p.parts ∧
        (∀ m ∈ p.parts, 1 < m → 2 * k ≤ m ∧ m ≤ 2 * l - 2) ∧
        (∀ m ∈ p.parts, 1 < m → Odd m → p.parts.count m = 1) := Iff.rfl

theorem isB2PartitionWith_def {n l k : ℕ} {p : Nat.Partition n} :
    IsB2PartitionWith l k p ↔
      2 ≤ l ∧ 1 ≤ k ∧ k ≤ l - 1 ∧ p.parts.count 1 = l - 1 ∧ 2 * k ∈ p.parts ∧
        (∀ m ∈ p.parts, 1 < m → 2 * k ≤ m ∧ m ≤ 2 * l - 1) ∧
        (∀ m ∈ p.parts, 1 < m → Odd m → p.parts.count m = 1) := Iff.rfl

theorem isA2PartitionWith_iff_isIntervalWith {n l k : ℕ} {p : Nat.Partition n} :
    IsA2PartitionWith l k p ↔ IsIntervalWith false l k p := Iff.rfl

theorem isB2PartitionWith_iff_isIntervalWith {n l k : ℕ} {p : Nat.Partition n} :
    IsB2PartitionWith l k p ↔ IsIntervalWith true l k p := by
  constructor <;> rintro ⟨hl, hk1, hkl, h1, h2k, hbd, hodd⟩ <;>
    refine ⟨hl, hk1, hkl, h1, h2k, fun m hm hm1 ↦ ?_, hodd⟩
  · have hm' := hbd m hm hm1; simp only [ite_true]; omega
  · have hm' := hbd m hm hm1; simp only [ite_true] at hm'; omega

/-- `p` belongs to the `a₂`-family of partitions of `n`. -/
@[expose, nolint defsWithUnderscore]
def IsA2Partition {n : ℕ} (p : Nat.Partition n) : Prop := ∃ l k, IsA2PartitionWith l k p

/-- `p` belongs to the `b₂`-family of partitions of `n`. -/
@[expose, nolint defsWithUnderscore]
def IsB2Partition {n : ℕ} (p : Nat.Partition n) : Prop := ∃ l k, IsB2PartitionWith l k p

theorem isA2Partition_def {n : ℕ} {p : Nat.Partition n} :
    IsA2Partition p ↔ ∃ l k, IsA2PartitionWith l k p := Iff.rfl

theorem isB2Partition_def {n : ℕ} {p : Nat.Partition n} :
    IsB2Partition p ↔ ∃ l k, IsB2PartitionWith l k p := Iff.rfl

/-- Uniqueness of `(l, k)` for `IsIntervalWith`. -/
theorem isIntervalWith_unique_params {b₁ b₂ : Bool} {n l₁ k₁ l₂ k₂ : ℕ}
    {p : Nat.Partition n} (h₁ : IsIntervalWith b₁ l₁ k₁ p) (h₂ : IsIntervalWith b₂ l₂ k₂ p) :
    l₁ = l₂ ∧ k₁ = k₂ := by
  rcases h₁ with ⟨hl₁, hk₁, _, hc₁, h2k₁, hbd₁, _⟩
  rcases h₂ with ⟨hl₂, hk₂, _, hc₂, h2k₂, hbd₂, _⟩
  have hle₁ := (hbd₂ (2 * k₁) h2k₁ (by omega)).1
  have hle₂ := (hbd₁ (2 * k₂) h2k₂ (by omega)).1
  exact ⟨by omega, by omega⟩

/-- Every `a₂`-partition with parameters `(l, k)` is also a `b₂`-partition. -/
theorem IsA2PartitionWith.isB2PartitionWith {n l k : ℕ} {p : Nat.Partition n}
    (h : IsA2PartitionWith l k p) : IsB2PartitionWith l k p := by
  rcases h with ⟨hl, hk1, hkl, h1, h2k, hbd, hodd⟩
  exact ⟨hl, hk1, hkl, h1, h2k, fun m hm hm1 ↦ ⟨(hbd m hm hm1).1, by
    have hm' := (hbd m hm hm1).2; omega⟩, hodd⟩

/-- Every `a₂`-partition belongs to the `b₂`-family. -/
theorem IsA2Partition.isB2Partition {n : ℕ} {p : Nat.Partition n} (h : IsA2Partition p) :
    IsB2Partition p :=
  let ⟨l, k, hlk⟩ := h; ⟨l, k, hlk.isB2PartitionWith⟩

/-- Every `IsIntervalWith` partition belongs to the `b₂`-family. -/
theorem IsIntervalWith.isB2Partition {b : Bool} {n l k : ℕ} {p : Nat.Partition n}
    (h : IsIntervalWith b l k p) : IsB2Partition p := by
  cases b
  · exact ⟨l, k, IsA2PartitionWith.isB2PartitionWith h⟩
  · exact ⟨l, k, isB2PartitionWith_iff_isIntervalWith.mpr h⟩

/-- The parameters `(l, k)` of a `b₂`-partition are uniquely determined by the partition. -/
theorem IsB2PartitionWith.unique_params {n l₁ k₁ l₂ k₂ : ℕ} {p : Nat.Partition n}
    (h₁ : IsB2PartitionWith l₁ k₁ p) (h₂ : IsB2PartitionWith l₂ k₂ p) : l₁ = l₂ ∧ k₁ = k₂ :=
  isIntervalWith_unique_params (isB2PartitionWith_iff_isIntervalWith.mp h₁)
    (isB2PartitionWith_iff_isIntervalWith.mp h₂)

/-- The parameters `(l, k)` of an `a₂`-partition are uniquely determined by the partition. -/
theorem IsA2PartitionWith.unique_params {n l₁ k₁ l₂ k₂ : ℕ} {p : Nat.Partition n}
    (h₁ : IsA2PartitionWith l₁ k₁ p) (h₂ : IsA2PartitionWith l₂ k₂ p) : l₁ = l₂ ∧ k₁ = k₂ :=
  h₁.isB2PartitionWith.unique_params h₂.isB2PartitionWith

/-- The number `j` of parts strictly greater than `1` in a partition `p`. -/
@[expose, nolint defsWithUnderscore]
def partsGtOneCount {n : ℕ} (p : Nat.Partition n) : ℕ := (p.parts.filter (1 < ·)).card

theorem partsGtOneCount_def {n : ℕ} (p : Nat.Partition n) :
    partsGtOneCount p = (p.parts.filter (1 < ·)).card := rfl

/-- The number `r = j - 1` of non-compulsory parts strictly greater than `1` in `p`. -/
@[expose, nolint defsWithUnderscore]
def nonCompulsoryCount {n : ℕ} (p : Nat.Partition n) : ℕ := partsGtOneCount p - 1

theorem nonCompulsoryCount_def {n : ℕ} (p : Nat.Partition n) :
    nonCompulsoryCount p = partsGtOneCount p - 1 := rfl

/-- Every `b₂`-partition has at least one part strictly greater than `1` (namely `2k`). -/
theorem partsGtOneCount_pos_of_isB2 {n : ℕ} {p : Nat.Partition n} (hp : IsB2Partition p) :
    0 < partsGtOneCount p := by
  obtain ⟨l, k, _, hk1, _, _, h2k, _⟩ := hp
  rw [partsGtOneCount_def, Multiset.card_pos_iff_exists_mem]
  exact ⟨2 * k, Multiset.mem_filter.mpr ⟨h2k, by omega⟩⟩

/-- For any `b₂`-partition, `partsGtOneCount p = nonCompulsoryCount p + 1` (`j = r + 1`). -/
theorem partsGtOneCount_eq_nonCompulsoryCount_add_one {n : ℕ} {p : Nat.Partition n}
    (hp : IsB2Partition p) : partsGtOneCount p = nonCompulsoryCount p + 1 :=
  (Nat.sub_add_cancel (partsGtOneCount_pos_of_isB2 hp)).symm

/-- Sign identity `(-1) ^ nonCompulsoryCount p = (-1) ^ (partsGtOneCount p + 1)`. -/
theorem neg_one_pow_nonCompulsoryCount {n : ℕ} {p : Nat.Partition n} (hp : IsB2Partition p) :
    (-1 : ℤ) ^ nonCompulsoryCount p = (-1 : ℤ) ^ (partsGtOneCount p + 1) := by
  rw [partsGtOneCount_eq_nonCompulsoryCount_add_one hp, add_assoc, pow_add]; norm_num

@[nolint defsWithUnderscore]
instance instDecidableIsIntervalWith {b : Bool} {n l k : ℕ} {p : Nat.Partition n} :
    Decidable (IsIntervalWith b l k p) := by unfold IsIntervalWith; infer_instance

@[nolint defsWithUnderscore]
instance instDecidableIsA2PartitionWith {n l k : ℕ} {p : Nat.Partition n} :
    Decidable (IsA2PartitionWith l k p) := by unfold IsA2PartitionWith; infer_instance

@[nolint defsWithUnderscore]
instance instDecidableIsB2PartitionWith {n l k : ℕ} {p : Nat.Partition n} :
    Decidable (IsB2PartitionWith l k p) := by unfold IsB2PartitionWith; infer_instance

theorem isIntervalWith_bounded_iff {b : Bool} {n : ℕ} {p : Nat.Partition n} :
    (∃ l k, IsIntervalWith b l k p) ↔
      ∃ k ∈ Finset.Icc 1 n, IsIntervalWith b (p.parts.count 1 + 1) k p := by
  constructor
  · rintro ⟨l, k, h⟩
    have hl : l = p.parts.count 1 + 1 := by have := h.1; have := h.2.2.2.1; omega
    have h2k : 2 * k ≤ n := Nat.Partition.le_of_mem_parts h.2.2.2.2.1
    exact ⟨k, Finset.mem_Icc.mpr ⟨h.2.1, by omega⟩, hl ▸ h⟩
  · rintro ⟨k, _, h⟩; exact ⟨p.parts.count 1 + 1, k, h⟩

@[nolint defsWithUnderscore]
instance instDecidableExistsIsIntervalWith {b : Bool} {n : ℕ} :
    DecidablePred (fun p : Nat.Partition n ↦ ∃ l k, IsIntervalWith b l k p) :=
  fun p ↦ decidable_of_iff'
    (∃ k ∈ Finset.Icc 1 n, IsIntervalWith b (p.parts.count 1 + 1) k p)
    (isIntervalWith_bounded_iff (b := b) (p := p))

@[nolint defsWithUnderscore]
instance instDecidableIsA2Partition {n : ℕ} : DecidablePred (IsA2Partition (n := n)) :=
  fun p ↦ decidable_of_iff'
    (∃ k ∈ Finset.Icc 1 n, IsIntervalWith false (p.parts.count 1 + 1) k p)
    (isIntervalWith_bounded_iff (b := false) (p := p))

@[nolint defsWithUnderscore]
instance instDecidableIsB2Partition {n : ℕ} : DecidablePred (IsB2Partition (n := n)) :=
  fun p ↦ decidable_of_iff'
    (∃ k ∈ Finset.Icc 1 n, IsIntervalWith true (p.parts.count 1 + 1) k p) <| by
      simpa only [isB2Partition_def, isB2PartitionWith_iff_isIntervalWith] using
        (isIntervalWith_bounded_iff (b := true) (p := p))

private theorem isIntervalWith_compulsory_le {b : Bool} {n l k : ℕ} {p : Nat.Partition n}
    (h : IsIntervalWith b l k p) : Multiset.replicate (l - 1) 1 + {2 * k} ≤ p.parts := by
  rw [Multiset.le_iff_count]; intro a
  rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_singleton]
  rcases eq_or_ne a 1 with rfl | ha1
  · rw [ite_eq_left rfl, ite_eq_right (by have := h.2.1; omega), add_zero, h.2.2.2.1]
  · rw [ite_eq_right ha1.symm, zero_add]
    split_ifs with ha2k
    · exact Multiset.one_le_count_iff_mem.mpr (ha2k ▸ h.2.2.2.2.1)
    · exact Nat.zero_le _

/-- Parameter bounds `l ∈ [2, n]` and `k ∈ [1, l - 1]` for any `IsIntervalWith` partition. -/
theorem isIntervalWith_bounds {b : Bool} {n l k : ℕ} {p : Nat.Partition n}
    (h : IsIntervalWith b l k p) : l ∈ Finset.Icc 2 n ∧ k ∈ Finset.Icc 1 (l - 1) := by
  obtain ⟨u, hu⟩ := Multiset.le_iff_exists_add.mp (isIntervalWith_compulsory_le h)
  have hsum : (Multiset.replicate (l - 1) 1 + ({2 * k} : Multiset ℕ)).sum ≤ p.parts.sum := by
    conv_rhs => rw [hu, Multiset.sum_add]
    exact Nat.le_add_right _ _
  rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one, Multiset.sum_singleton,
    p.parts_sum] at hsum
  exact ⟨Finset.mem_Icc.mpr ⟨h.1, by have := h.2.1; omega⟩,
    Finset.mem_Icc.mpr ⟨h.2.1, h.2.2.1⟩⟩

/-- Finset of all `a₂`-partitions of `n`. -/
@[nolint defsWithUnderscore]
noncomputable def a2Finset (n : ℕ) : Finset (Nat.Partition n) := Finset.univ.filter IsA2Partition

/-- Finset of all `b₂`-partitions of `n`. -/
@[nolint defsWithUnderscore]
noncomputable def b2Finset (n : ℕ) : Finset (Nat.Partition n) := Finset.univ.filter IsB2Partition

/-- Finset of `a₂`-partitions of `n` with `r` non-compulsory parts `> 1`. -/
@[nolint defsWithUnderscore]
noncomputable def a2RefinedFinset (n r : ℕ) : Finset (Nat.Partition n) :=
  Finset.univ.filter fun p ↦ IsA2Partition p ∧ nonCompulsoryCount p = r

/-- Finset of `b₂`-partitions of `n` with `r` non-compulsory parts `> 1`. -/
@[nolint defsWithUnderscore]
noncomputable def b2RefinedFinset (n r : ℕ) : Finset (Nat.Partition n) :=
  Finset.univ.filter fun p ↦ IsB2Partition p ∧ nonCompulsoryCount p = r

/-- Finset of `a₂`-partitions of `n` with parameters `(l, k)` and `r` non-compulsory parts. -/
@[nolint defsWithUnderscore]
noncomputable def a2SliceFinset (n r l k : ℕ) : Finset (Nat.Partition n) :=
  Finset.univ.filter fun p ↦ IsA2PartitionWith l k p ∧ nonCompulsoryCount p = r

/-- Finset of `b₂`-partitions of `n` with parameters `(l, k)` and `r` non-compulsory parts. -/
@[nolint defsWithUnderscore]
noncomputable def b2SliceFinset (n r l k : ℕ) : Finset (Nat.Partition n) :=
  Finset.univ.filter fun p ↦ IsB2PartitionWith l k p ∧ nonCompulsoryCount p = r

theorem a2Finset_def (n : ℕ) :
    a2Finset n = Finset.univ.filter IsA2Partition := by unfold a2Finset; rfl
theorem b2Finset_def (n : ℕ) :
    b2Finset n = Finset.univ.filter IsB2Partition := by unfold b2Finset; rfl
theorem a2RefinedFinset_def (n r : ℕ) : a2RefinedFinset n r =
    Finset.univ.filter fun p ↦ IsA2Partition p ∧ nonCompulsoryCount p = r := by
  unfold a2RefinedFinset; rfl
theorem b2RefinedFinset_def (n r : ℕ) : b2RefinedFinset n r =
    Finset.univ.filter fun p ↦ IsB2Partition p ∧ nonCompulsoryCount p = r := by
  unfold b2RefinedFinset; rfl
theorem a2SliceFinset_def (n r l k : ℕ) : a2SliceFinset n r l k =
    Finset.univ.filter fun p ↦ IsA2PartitionWith l k p ∧ nonCompulsoryCount p = r := by
  unfold a2SliceFinset; rfl
theorem b2SliceFinset_def (n r l k : ℕ) : b2SliceFinset n r l k =
    Finset.univ.filter fun p ↦ IsB2PartitionWith l k p ∧ nonCompulsoryCount p = r := by
  unfold b2SliceFinset; rfl

@[simp] theorem mem_a2Finset {n : ℕ} {p : Nat.Partition n} :
    p ∈ a2Finset n ↔ IsA2Partition p := by simp [a2Finset_def]
@[simp] theorem mem_b2Finset {n : ℕ} {p : Nat.Partition n} :
    p ∈ b2Finset n ↔ IsB2Partition p := by simp [b2Finset_def]
@[simp] theorem mem_a2RefinedFinset {n r : ℕ} {p : Nat.Partition n} :
    p ∈ a2RefinedFinset n r ↔ IsA2Partition p ∧ nonCompulsoryCount p = r := by
  simp [a2RefinedFinset_def]
@[simp] theorem mem_b2RefinedFinset {n r : ℕ} {p : Nat.Partition n} :
    p ∈ b2RefinedFinset n r ↔ IsB2Partition p ∧ nonCompulsoryCount p = r := by
  simp [b2RefinedFinset_def]
@[simp] theorem mem_a2SliceFinset {n r l k : ℕ} {p : Nat.Partition n} :
    p ∈ a2SliceFinset n r l k ↔ IsA2PartitionWith l k p ∧ nonCompulsoryCount p = r := by
  simp [a2SliceFinset_def]
@[simp] theorem mem_b2SliceFinset {n r l k : ℕ} {p : Nat.Partition n} :
    p ∈ b2SliceFinset n r l k ↔ IsB2PartitionWith l k p ∧ nonCompulsoryCount p = r := by
  simp [b2SliceFinset_def]

end PartitionPredicates

/-! ### Exact counting functions -/

section CountingFunctions

/-- The refined partition count `a₂(n; r)`. -/
@[nolint defsWithUnderscore]
noncomputable def a2Refined (n r : ℕ) : ℕ := (a2RefinedFinset n r).card

/-- The refined partition count `b₂(n; r)`. -/
@[nolint defsWithUnderscore]
noncomputable def b2Refined (n r : ℕ) : ℕ := (b2RefinedFinset n r).card

/-- The ordinary partition count `a₂(n)`. -/
@[nolint defsWithUnderscore]
noncomputable def a2 (n : ℕ) : ℕ := (a2Finset n).card

/-- The ordinary partition count `b₂(n)`. -/
@[nolint defsWithUnderscore]
noncomputable def b2 (n : ℕ) : ℕ := (b2Finset n).card

/-- The signed partition count `a₂''(n) = ∑_{p ∈ a₂(n)} (-1)^{j(p) + 1}`. -/
@[nolint defsWithUnderscore]
noncomputable def a2Signed (n : ℕ) : ℤ :=
  ∑ p ∈ a2Finset n, (-1 : ℤ) ^ (partsGtOneCount p + 1)

/-- The signed partition count `b₂''(n) = ∑_{p ∈ b₂(n)} (-1)^{j(p) + 1}`. -/
@[nolint defsWithUnderscore]
noncomputable def b2Signed (n : ℕ) : ℤ :=
  ∑ p ∈ b2Finset n, (-1 : ℤ) ^ (partsGtOneCount p + 1)

theorem a2Refined_def (n r : ℕ) :
    a2Refined n r = (a2RefinedFinset n r).card := by unfold a2Refined; rfl
theorem b2Refined_def (n r : ℕ) :
    b2Refined n r = (b2RefinedFinset n r).card := by unfold b2Refined; rfl
theorem a2_def (n : ℕ) : a2 n = (a2Finset n).card := by unfold a2; rfl
theorem b2_def (n : ℕ) : b2 n = (b2Finset n).card := by unfold b2; rfl
theorem a2Signed_def (n : ℕ) :
    a2Signed n = ∑ p ∈ a2Finset n, (-1 : ℤ) ^ (partsGtOneCount p + 1) := by
  unfold a2Signed; rfl
theorem b2Signed_def (n : ℕ) :
    b2Signed n = ∑ p ∈ b2Finset n, (-1 : ℤ) ^ (partsGtOneCount p + 1) := by
  unfold b2Signed; rfl

private theorem multiset_two_mul_card_le_sum {s : Multiset ℕ} (hs : ∀ x ∈ s, 2 ≤ x) :
    2 * s.card ≤ s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha := hs a (Multiset.mem_cons_self a s)
    have hih := ih fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx)
    simp only [Multiset.card_cons, Multiset.sum_cons]; omega

/-- Size lower bound `2 * nonCompulsoryCount p + 3 ≤ n` for any `b₂`-partition of `n`. -/
theorem two_mul_nonCompulsoryCount_add_three_le {n : ℕ} {p : Nat.Partition n}
    (hp : IsB2Partition p) : 2 * nonCompulsoryCount p + 3 ≤ n := by
  have hj := partsGtOneCount_eq_nonCompulsoryCount_add_one hp
  obtain ⟨l, k, hl, _, _, hc1, _, _⟩ := hp
  have hsplit : p.parts = p.parts.filter (· ≤ 1) + p.parts.filter (1 < ·) := by
    simpa [not_le] using (Multiset.filter_add_not (· ≤ 1) p.parts).symm
  have hle1 : p.parts.filter (· ≤ 1) = Multiset.replicate (p.parts.count 1) 1 := by
    rw [Multiset.ext]; intro m; rw [Multiset.count_filter, Multiset.count_replicate]
    rcases eq_or_ne m 1 with rfl | hm1
    · simp
    · simp only [hm1.symm, ↓reduceIte]
      split_ifs with hm
      · have h0 : m = 0 := by omega
        subst h0; exact Multiset.count_eq_zero.mpr fun hmem ↦ (p.parts_pos hmem).ne' rfl
      · rfl
  have hsum_gt : 2 * partsGtOneCount p ≤ (p.parts.filter (1 < ·)).sum := by
    rw [partsGtOneCount_def]
    exact multiset_two_mul_card_le_sum fun x hx ↦ (Multiset.mem_filter.mp hx).2
  have hsum : n = p.parts.count 1 + (p.parts.filter (1 < ·)).sum := by
    calc n = p.parts.sum := p.parts_sum.symm
      _ = (p.parts.filter (· ≤ 1)).sum + (p.parts.filter (1 < ·)).sum := by
        conv_lhs => rw [hsplit, Multiset.sum_add]
      _ = p.parts.count 1 + (p.parts.filter (1 < ·)).sum := by simp [hle1]
  omega

/-- If `n < 2 * r + 3`, no `b₂`-partition of `n` can have `r` non-compulsory parts `> 1`. -/
theorem b2Refined_eq_zero_of_lt {n r : ℕ} (h : n < 2 * r + 3) : b2Refined n r = 0 := by
  rw [b2Refined_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro p hp; obtain ⟨hp1, hp2⟩ := mem_b2RefinedFinset.mp hp
  have hle := two_mul_nonCompulsoryCount_add_three_le hp1; omega

/-- If `n < 2 * r + 3`, no `a₂`-partition of `n` can have `r` non-compulsory parts `> 1`. -/
theorem a2Refined_eq_zero_of_lt {n r : ℕ} (h : n < 2 * r + 3) : a2Refined n r = 0 := by
  rw [a2Refined_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro p hp; obtain ⟨hp1, hp2⟩ := mem_a2RefinedFinset.mp hp
  have hle := two_mul_nonCompulsoryCount_add_three_le hp1.isB2Partition; omega

private theorem finset_card_sum_refined {n : ℕ} (S : Finset (Nat.Partition n))
    (hS : ∀ p ∈ S, IsB2Partition p) :
    S.card = ∑ r ∈ Finset.range n, (S.filter fun p ↦ nonCompulsoryCount p = r).card :=
  Finset.card_eq_sum_card_fiberwise fun p hp ↦
    Finset.mem_range.mpr (by have := two_mul_nonCompulsoryCount_add_three_le (hS p hp); omega)

private theorem finset_signed_sum_refined {n : ℕ} (S : Finset (Nat.Partition n))
    (hS : ∀ p ∈ S, IsB2Partition p) :
    ∑ p ∈ S, (-1 : ℤ) ^ (partsGtOneCount p + 1) =
      ∑ r ∈ Finset.range n,
        (-1 : ℤ) ^ r * ((S.filter fun p ↦ nonCompulsoryCount p = r).card : ℤ) := by
  have hmap : ∀ p ∈ S, nonCompulsoryCount p ∈ Finset.range n := fun p hp ↦
    Finset.mem_range.mpr (by have := two_mul_nonCompulsoryCount_add_three_le (hS p hp); omega)
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  trans ∑ _p ∈ S.filter (fun p ↦ nonCompulsoryCount p = r), (-1 : ℤ) ^ r
  · refine Finset.sum_congr rfl fun p hp ↦ ?_
    obtain ⟨hpS, hpr⟩ := Finset.mem_filter.mp hp
    rw [← neg_one_pow_nonCompulsoryCount (hS p hpS), hpr]
  · simp [mul_comm]

/-- Decomposition of `a₂(n)` by the number `r < n` of non-compulsory parts `> 1`. -/
theorem a2_eq_sum_a2Refined (n : ℕ) : a2 n = ∑ r ∈ Finset.range n, a2Refined n r := by
  rw [a2_def, finset_card_sum_refined _ fun p hp ↦ (mem_a2Finset.mp hp).isB2Partition]
  refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [a2Refined_def]; congr 1; ext p; simp

/-- Decomposition of `b₂(n)` by the number `r < n` of non-compulsory parts `> 1`. -/
theorem b2_eq_sum_b2Refined (n : ℕ) : b2 n = ∑ r ∈ Finset.range n, b2Refined n r := by
  rw [b2_def, finset_card_sum_refined _ fun p hp ↦ mem_b2Finset.mp hp]
  refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [b2Refined_def]; congr 1; ext p; simp

/-- Signed refinement expansion `a₂''(n) = ∑_{r < n} (-1)^r a₂(n; r)`. -/
theorem a2Signed_eq_sum_a2Refined (n : ℕ) :
    a2Signed n = ∑ r ∈ Finset.range n, (-1 : ℤ) ^ r * (a2Refined n r : ℤ) := by
  rw [a2Signed_def, finset_signed_sum_refined _ fun p hp ↦ (mem_a2Finset.mp hp).isB2Partition]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [a2Refined_def, show (a2Finset n).filter (fun p ↦ nonCompulsoryCount p = r) =
    a2RefinedFinset n r by ext p; simp]

/-- Signed refinement expansion `b₂''(n) = ∑_{r < n} (-1)^r b₂(n; r)`. -/
theorem b2Signed_eq_sum_b2Refined (n : ℕ) :
    b2Signed n = ∑ r ∈ Finset.range n, (-1 : ℤ) ^ r * (b2Refined n r : ℤ) := by
  rw [b2Signed_def, finset_signed_sum_refined _ fun p hp ↦ mem_b2Finset.mp hp]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [b2Refined_def, show (b2Finset n).filter (fun p ↦ nonCompulsoryCount p = r) =
    b2RefinedFinset n r by ext p; simp]

end CountingFunctions

/-! ### Arithmetic and periodicity functions -/

section ArithmeticFunctions

/-- The `4`-periodic sign sequence `χ(n)`. -/
@[expose, nolint defsWithUnderscore] def chi (n : ℕ) : ℤ := if n % 4 < 2 then -1 else 1

theorem chi_def (n : ℕ) : chi n = if n % 4 < 2 then -1 else 1 := rfl
theorem chi_add_four (n : ℕ) : chi (n + 4) = chi n := by simp [chi_def]
theorem chi_mod_four (n : ℕ) : chi n = chi (n % 4) := by simp [chi_def]
@[simp] theorem chi_zero : chi 0 = -1 := rfl
@[simp] theorem chi_one : chi 1 = -1 := rfl
@[simp] theorem chi_two : chi 2 = 1 := rfl
@[simp] theorem chi_three : chi 3 = 1 := rfl

/-- The `s`-th triangular number `T_s = (s + 1).choose 2`. -/
@[expose, nolint defsWithUnderscore] def tri (s : ℕ) : ℕ := (s + 1).choose 2

theorem tri_def (s : ℕ) : tri s = (s + 1).choose 2 := rfl
@[simp] theorem tri_zero : tri 0 = 0 := rfl

theorem tri_succ (s : ℕ) : tri (s + 1) = tri s + (s + 1) := by
  rw [tri_def, tri_def, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

theorem tri_eq_mul_div (s : ℕ) : tri s = s * (s + 1) / 2 := by
  rw [tri_def, Nat.choose_two_right, Nat.add_sub_cancel, mul_comm]

theorem tri_strictMono : StrictMono tri :=
  strictMono_nat_of_lt_succ fun s ↦ by rw [tri_succ]; omega

theorem le_tri (s : ℕ) : s ≤ tri s := by
  induction s with
  | zero => simp
  | succ s _ => rw [tri_succ]; omega

theorem tri_add_four_sub (j : ℕ) : tri (j + 4) - tri j = 4 * j + 10 := by
  rw [tri_succ, tri_succ, tri_succ, tri_succ]; omega

/-- Index `s` of the unique triangular interval `T_s < n ≤ T_{s + 1}` containing `n ≥ 1`. -/
@[expose, nolint defsWithUnderscore] def triIndex (n : ℕ) : ℕ :=
  ((Finset.range n).filter fun s ↦ tri (s + 1) < n).card

theorem triIndex_def (n : ℕ) :
    triIndex n = ((Finset.range n).filter fun s ↦ tri (s + 1) < n).card := rfl

private theorem tri_succ_lt_iff_lt_triIndex {n s : ℕ} : tri (s + 1) < n ↔ s < triIndex n := by
  have hsub :
      (Finset.range n).filter (fun k ↦ tri (k + 1) < n) = Finset.range (triIndex n) := by
    refine Finset.eq_of_subset_of_card_le (fun k hk ↦ ?_) (by simp [triIndex_def])
    rw [Finset.mem_range]; have hk' := Finset.mem_filter.mp hk
    have hsubk : Finset.range (k + 1) ⊆ (Finset.range n).filter (fun j ↦ tri (j + 1) < n) := by
      intro j hj; have hj' := Finset.mem_range.mp hj
      have htri : tri (j + 1) < n :=
        if hjk : j = k then hjk ▸ hk'.2 else (tri_strictMono (by omega)).trans hk'.2
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by have := le_tri (j + 1); omega), htri⟩
    have hcard := Finset.card_le_card hsubk
    rw [Finset.card_range, ← triIndex_def] at hcard; omega
  exact ⟨fun hs ↦ Finset.mem_range.mp (hsub ▸ Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by have := le_tri (s + 1); omega), hs⟩),
    fun hs ↦ (Finset.mem_filter.mp
      (hsub.symm ▸ Finset.mem_range.mpr hs :
        s ∈ (Finset.range n).filter (fun k ↦ tri (k + 1) < n))).2⟩

/-- Lower bound `tri (triIndex n) < n` for `0 < n`. -/
theorem tri_triIndex_lt {n : ℕ} (hn : 0 < n) : tri (triIndex n) < n := by
  cases h : triIndex n with
  | zero => simpa using hn
  | succ s => exact tri_succ_lt_iff_lt_triIndex.mpr (by omega)

/-- Upper bound `n ≤ tri (triIndex n + 1)` for all `n`. -/
theorem le_tri_triIndex_succ (n : ℕ) : n ≤ tri (triIndex n + 1) := by
  by_contra! hlt; exact (tri_succ_lt_iff_lt_triIndex.mp hlt).false

/-- Uniqueness of the triangular interval index `s` with `tri s < n ≤ tri (s + 1)`. -/
theorem triIndex_eq_of_lt_le {n s : ℕ} (h1 : tri s < n) (h2 : n ≤ tri (s + 1)) :
    triIndex n = s := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := tri_strictMono.monotone (show triIndex n + 1 ≤ s by omega)
    have := le_tri_triIndex_succ n; omega
  · exact absurd (tri_succ_lt_iff_lt_triIndex.mpr hgt) (by omega)

/-- The triangular-interval parity rule `β(n)` (`a₂''(n) = β(n)` for `n ≥ 1`). -/
@[expose, nolint defsWithUnderscore] def beta (n : ℕ) : ℤ :=
  if n = 0 then 0 else if n % 2 = triIndex n % 2 then 1 else 0

theorem beta_def (n : ℕ) :
    beta n = if n = 0 then 0 else if n % 2 = triIndex n % 2 then 1 else 0 := rfl

@[simp] theorem beta_zero : beta 0 = 0 := rfl
@[simp] theorem beta_one : beta 1 = 0 := by
  have : triIndex 1 = 0 := triIndex_eq_of_lt_le (by simp) (by simp [tri_def])
  simp [beta_def, this]
@[simp] theorem beta_two : beta 2 = 0 := by
  have : triIndex 2 = 1 := triIndex_eq_of_lt_le (by simp [tri_def]) (by simp [tri_def])
  simp [beta_def, this]

/-- Case (a) of the parity rule: on `(binom(2k, 2), binom(2k + 1, 2)]`, `β(n) = 1` iff `n` is
odd. -/
theorem beta_of_even_interval {k n : ℕ} (h1 : (2 * k).choose 2 < n)
    (h2 : n ≤ (2 * k + 1).choose 2) : beta n = if Odd n then 1 else 0 := by
  have hk : 1 ≤ k := by
    by_contra hk0; have hkzero : k = 0 := by omega
    subst hkzero; simp at h1 h2; omega
  have hidx : triIndex n = 2 * k - 1 := triIndex_eq_of_lt_le
    (by rw [tri_def, Nat.sub_add_cancel (by omega)]; exact h1)
    (by rw [tri_def, Nat.sub_add_cancel (by omega)]; exact h2)
  rw [beta_def, ite_eq_right (by omega), show triIndex n % 2 = 1 by rw [hidx]; omega]
  by_cases hn : Odd n
  · rw [ite_eq_left (Nat.odd_iff.mp hn), ite_eq_left hn]
  · rw [ite_eq_right (fun h ↦ hn (Nat.odd_iff.mpr h)), ite_eq_right hn]

/-- Case (b) of the parity rule: on `(binom(2k + 1, 2), binom(2k + 2, 2)]`, `β(n) = 1` iff `n` is
even. -/
theorem beta_of_odd_interval {k n : ℕ} (h1 : (2 * k + 1).choose 2 < n)
    (h2 : n ≤ (2 * k + 2).choose 2) : beta n = if Even n then 1 else 0 := by
  have hidx : triIndex n = 2 * k := triIndex_eq_of_lt_le h1 h2
  rw [beta_def, ite_eq_right (by omega), show triIndex n % 2 = 0 by rw [hidx]; omega]
  by_cases hn : Even n
  · rw [ite_eq_left (Nat.even_iff.mp hn), ite_eq_left hn]
  · rw [ite_eq_right (fun h ↦ hn (Nat.even_iff.mpr h)), ite_eq_right hn]

/-- The `12`-periodic function `ρ(n)` from the rational part of `B(q)`. -/
@[expose, nolint defsWithUnderscore] def rho (n : ℕ) : ℤ :=
  match n % 12 with | 1 | 2 | 5 | 10 => 1 | 6 | 9 => 2 | 4 | 7 | 8 | 11 => -1 | _ => 0

theorem rho_def (n : ℕ) : rho n =
    match n % 12 with | 1 | 2 | 5 | 10 => 1 | 6 | 9 => 2 | 4 | 7 | 8 | 11 => -1 | _ => 0 := rfl
theorem rho_add_twelve (n : ℕ) : rho (n + 12) = rho n := by simp [rho_def]
theorem rho_mod_twelve (n : ℕ) : rho n = rho (n % 12) := by simp [rho_def]
@[simp] theorem rho_zero : rho 0 = 0 := rfl
@[simp] theorem rho_one : rho 1 = 1 := rfl
@[simp] theorem rho_two : rho 2 = 1 := rfl
@[simp] theorem rho_three : rho 3 = 0 := rfl
@[simp] theorem rho_four : rho 4 = -1 := rfl
@[simp] theorem rho_five : rho 5 = 1 := rfl
@[simp] theorem rho_six : rho 6 = 2 := rfl
@[simp] theorem rho_seven : rho 7 = -1 := rfl
@[simp] theorem rho_eight : rho 8 = -1 := rfl
@[simp] theorem rho_nine : rho 9 = 2 := rfl
@[simp] theorem rho_ten : rho 10 = 1 := rfl
@[simp] theorem rho_eleven : rho 11 = -1 := rfl

/-- The multiplicity function `μ_u(n)` for `1 ≤ u ≤ 8` in the exact formula for `b₂''(n)`. -/
@[expose, nolint defsWithUnderscore] def muU (u n : ℕ) : ℤ :=
  match u with
  | 1 | 7 => (1 - (-1 : ℤ) ^ n) / 2 | 2 | 6 => 1
  | 3 | 5 => 1 + (1 + (-1 : ℤ) ^ n) / 2 | 4 => 2 | _ => 0

theorem muU_def (u n : ℕ) : muU u n =
    match u with
    | 1 | 7 => (1 - (-1 : ℤ) ^ n) / 2 | 2 | 6 => 1
    | 3 | 5 => 1 + (1 + (-1 : ℤ) ^ n) / 2 | 4 => 2 | _ => 0 := rfl
@[simp] theorem muU_one (n : ℕ) : muU 1 n = (1 - (-1 : ℤ) ^ n) / 2 := rfl
@[simp] theorem muU_two (n : ℕ) : muU 2 n = 1 := rfl
@[simp] theorem muU_three (n : ℕ) : muU 3 n = 1 + (1 + (-1 : ℤ) ^ n) / 2 := rfl
@[simp] theorem muU_four (n : ℕ) : muU 4 n = 2 := rfl
@[simp] theorem muU_five (n : ℕ) : muU 5 n = 1 + (1 + (-1 : ℤ) ^ n) / 2 := rfl
@[simp] theorem muU_six (n : ℕ) : muU 6 n = 1 := rfl
@[simp] theorem muU_seven (n : ℕ) : muU 7 n = (1 - (-1 : ℤ) ^ n) / 2 := rfl
@[simp] theorem muU_eight (n : ℕ) : muU 8 n = 0 := rfl

end ArithmeticFunctions

/-! ### Formal power series generating functions -/

section FormalPowerSeries

/-- Bivariate generating function `𝒜(z, q) = ∑_{n, r ≥ 0} a₂(n; r) z^r q^n` in `ℤ[z]⟦q⟧`. -/
@[nolint defsWithUnderscore]
noncomputable def calA : PowerSeries (Polynomial ℤ) :=
  PowerSeries.mk fun n ↦ ∑ r ∈ Finset.range n, Polynomial.monomial r (a2Refined n r : ℤ)

/-- Bivariate generating function `ℬ(z, q) = ∑_{n, r ≥ 0} b₂(n; r) z^r q^n` in `ℤ[z]⟦q⟧`. -/
@[nolint defsWithUnderscore]
noncomputable def calB : PowerSeries (Polynomial ℤ) :=
  PowerSeries.mk fun n ↦ ∑ r ∈ Finset.range n, Polynomial.monomial r (b2Refined n r : ℤ)

/-- Ordinary generating function `∑_{n ≥ 0} a₂(n) q^n` in `ℤ⟦q⟧`. -/
@[nolint defsWithUnderscore]
noncomputable def genA2 : PowerSeries ℤ := PowerSeries.mk fun n ↦ (a2 n : ℤ)

/-- Ordinary generating function `∑_{n ≥ 0} b₂(n) q^n` in `ℤ⟦q⟧`. -/
@[nolint defsWithUnderscore]
noncomputable def genB2 : PowerSeries ℤ := PowerSeries.mk fun n ↦ (b2 n : ℤ)

/-- Signed generating function `A(q) = ∑_{n ≥ 0} a₂''(n) q^n` in `ℤ⟦q⟧`. -/
@[nolint defsWithUnderscore]
noncomputable def genA2Signed : PowerSeries ℤ := PowerSeries.mk a2Signed

/-- Signed generating function `B(q) = ∑_{n ≥ 0} b₂''(n) q^n` in `ℤ⟦q⟧`. -/
@[nolint defsWithUnderscore]
noncomputable def genB2Signed : PowerSeries ℤ := PowerSeries.mk b2Signed

/-- Fixed-refinement generating function `A_r(q) = ∑_{n ≥ 0} a₂(n; r) q^n` in `ℤ⟦q⟧`. -/
@[nolint defsWithUnderscore]
noncomputable def genA2Refined (r : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun n ↦ (a2Refined n r : ℤ)

/-- Fixed-refinement generating function `B_r(q) = ∑_{n ≥ 0} b₂(n; r) q^n` in `ℤ⟦q⟧`. -/
@[nolint defsWithUnderscore]
noncomputable def genB2Refined (r : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun n ↦ (b2Refined n r : ℤ)

/-- False theta series `∑_{k ≥ 0} χ(k) q^{T_k}` in `ℤ⟦q⟧`. -/
@[nolint defsWithUnderscore]
noncomputable def falseThetaSeries : PowerSeries ℤ :=
  PowerSeries.mk fun n ↦ ∑ k ∈ Finset.range (n + 1), if tri k = n then chi k else 0

theorem calA_def : calA = PowerSeries.mk fun n ↦
    ∑ r ∈ Finset.range n, Polynomial.monomial r (a2Refined n r : ℤ) := by unfold calA; rfl
theorem calB_def : calB = PowerSeries.mk fun n ↦
    ∑ r ∈ Finset.range n, Polynomial.monomial r (b2Refined n r : ℤ) := by unfold calB; rfl
theorem genA2_def : genA2 = PowerSeries.mk fun n ↦ (a2 n : ℤ) := by unfold genA2; rfl
theorem genB2_def : genB2 = PowerSeries.mk fun n ↦ (b2 n : ℤ) := by unfold genB2; rfl
theorem genA2Signed_def : genA2Signed = PowerSeries.mk a2Signed := by unfold genA2Signed; rfl
theorem genB2Signed_def : genB2Signed = PowerSeries.mk b2Signed := by unfold genB2Signed; rfl
theorem genA2Refined_def (r : ℕ) :
    genA2Refined r = PowerSeries.mk fun n ↦ (a2Refined n r : ℤ) := by unfold genA2Refined; rfl
theorem genB2Refined_def (r : ℕ) :
    genB2Refined r = PowerSeries.mk fun n ↦ (b2Refined n r : ℤ) := by unfold genB2Refined; rfl
theorem falseThetaSeries_def : falseThetaSeries = PowerSeries.mk fun n ↦
    ∑ k ∈ Finset.range (n + 1), if tri k = n then chi k else 0 := by unfold falseThetaSeries; rfl

@[simp] theorem coeff_genA2 (n : ℕ) : PowerSeries.coeff n genA2 = (a2 n : ℤ) := by simp [genA2_def]
@[simp] theorem coeff_genB2 (n : ℕ) : PowerSeries.coeff n genB2 = (b2 n : ℤ) := by simp [genB2_def]
@[simp] theorem coeff_genA2Signed (n : ℕ) :
    PowerSeries.coeff n genA2Signed = a2Signed n := by simp [genA2Signed_def]
@[simp] theorem coeff_genB2Signed (n : ℕ) :
    PowerSeries.coeff n genB2Signed = b2Signed n := by simp [genB2Signed_def]
@[simp] theorem coeff_genA2Refined (r n : ℕ) :
    PowerSeries.coeff n (genA2Refined r) = (a2Refined n r : ℤ) := by simp [genA2Refined_def]
@[simp] theorem coeff_genB2Refined (r n : ℕ) :
    PowerSeries.coeff n (genB2Refined r) = (b2Refined n r : ℤ) := by simp [genB2Refined_def]

theorem coeff_falseThetaSeries (n : ℕ) : PowerSeries.coeff n falseThetaSeries =
    ∑ k ∈ Finset.range (n + 1), if tri k = n then chi k else 0 := by simp [falseThetaSeries_def]

@[simp] theorem coeff_falseThetaSeries_tri (k : ℕ) :
    PowerSeries.coeff (tri k) falseThetaSeries = chi k := by
  rw [coeff_falseThetaSeries, Finset.sum_eq_single k]
  · simp
  · intro j _ hjk; simp [tri_strictMono.injective.ne hjk]
  · intro hk; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le (le_tri k))) hk

theorem coeff_falseThetaSeries_of_ne_tri {n : ℕ} (hn : ∀ k, tri k ≠ n) :
    PowerSeries.coeff n falseThetaSeries = 0 := by
  rw [coeff_falseThetaSeries]; exact Finset.sum_eq_zero fun k _ ↦ ite_eq_right (hn k)

private theorem coeff_poly_range {n : ℕ} (c : ℕ → ℕ)
    (hc : ∀ r, n < 2 * r + 3 → c r = 0) (r : ℕ) :
    (∑ r' ∈ Finset.range n, Polynomial.monomial r' (c r' : ℤ)).coeff r = (c r : ℤ) := by
  rw [← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
  by_cases hr : r < n
  · rw [Finset.sum_eq_single r (fun j _ hjr ↦ by simp [hjr])
      (fun hm ↦ absurd (Finset.mem_range.mpr hr) hm), Finsupp.single_eq_same]
  · rw [hc r (by omega)]
    exact Finset.sum_eq_zero fun j hj ↦ by
      have hj' := Finset.mem_range.mp hj; simp [show j ≠ r by omega]

@[simp] theorem coeff_coeff_calA (n r : ℕ) :
    (PowerSeries.coeff n calA).coeff r = (a2Refined n r : ℤ) := by
  rw [calA_def, PowerSeries.coeff_mk]
  exact coeff_poly_range (a2Refined n) (fun _ h ↦ a2Refined_eq_zero_of_lt h) r

@[simp] theorem coeff_coeff_calB (n r : ℕ) :
    (PowerSeries.coeff n calB).coeff r = (b2Refined n r : ℤ) := by
  rw [calB_def, PowerSeries.coeff_mk]
  exact coeff_poly_range (b2Refined n) (fun _ h ↦ b2Refined_eq_zero_of_lt h) r

/-- Specializing `𝒜(z, q)` at `z = 1` gives `∑_{n ≥ 0} a₂(n) q^n`. -/
theorem map_eval_one_calA : PowerSeries.map (Polynomial.evalRingHom (1 : ℤ)) calA = genA2 := by
  ext n; simp [calA_def, map_sum, a2_eq_sum_a2Refined]

/-- Specializing `ℬ(z, q)` at `z = 1` gives `∑_{n ≥ 0} b₂(n) q^n`. -/
theorem map_eval_one_calB : PowerSeries.map (Polynomial.evalRingHom (1 : ℤ)) calB = genB2 := by
  ext n; simp [calB_def, map_sum, b2_eq_sum_b2Refined]

/-- Specializing `𝒜(z, q)` at `z = -1` gives `A(q) = ∑_{n ≥ 0} a₂''(n) q^n`. -/
theorem map_eval_neg_one_calA :
    PowerSeries.map (Polynomial.evalRingHom (-1 : ℤ)) calA = genA2Signed := by
  ext n; simp [calA_def, map_sum, a2Signed_eq_sum_a2Refined, mul_comm]

/-- Specializing `ℬ(z, q)` at `z = -1` gives `B(q) = ∑_{n ≥ 0} b₂''(n) q^n`. -/
theorem map_eval_neg_one_calB :
    PowerSeries.map (Polynomial.evalRingHom (-1 : ℤ)) calB = genB2Signed := by
  ext n; simp [calB_def, map_sum, b2Signed_eq_sum_b2Refined, mul_comm]

/-- Specializing `𝒜(z, q)` at `z = 0` gives `A_0(q) = ∑_{n ≥ 0} a₂(n; 0) q^n`. -/
theorem map_eval_zero_calA :
    PowerSeries.map (Polynomial.evalRingHom (0 : ℤ)) calA = genA2Refined 0 := by
  ext n; simp only [PowerSeries.coeff_map, Polynomial.coe_evalRingHom, coeff_genA2Refined]
  rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_coeff_calA]

/-- Specializing `ℬ(z, q)` at `z = 0` gives `B_0(q) = ∑_{n ≥ 0} b₂(n; 0) q^n`. -/
theorem map_eval_zero_calB :
    PowerSeries.map (Polynomial.evalRingHom (0 : ℤ)) calB = genB2Refined 0 := by
  ext n; simp only [PowerSeries.coeff_map, Polynomial.coe_evalRingHom, coeff_genB2Refined]
  rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_coeff_calB]

end FormalPowerSeries

/-! ### Small-`n` sanity values (`n ≤ 6`) -/

section SanityValues

private theorem small_lt_three {n : ℕ} (hn : n < 3) :
    a2 n = 0 ∧ b2 n = 0 ∧ a2Signed n = 0 ∧ b2Signed n = 0 :=
  ⟨(a2_eq_sum_a2Refined n).trans <| Finset.sum_eq_zero fun _ _ ↦ a2Refined_eq_zero_of_lt (by omega),
   (b2_eq_sum_b2Refined n).trans <| Finset.sum_eq_zero fun _ _ ↦ b2Refined_eq_zero_of_lt (by omega),
   (a2Signed_eq_sum_a2Refined n).trans <|
     Finset.sum_eq_zero fun _ _ ↦ by rw [a2Refined_eq_zero_of_lt (by omega)]; simp,
   (b2Signed_eq_sum_b2Refined n).trans <|
     Finset.sum_eq_zero fun _ _ ↦ by rw [b2Refined_eq_zero_of_lt (by omega)]; simp⟩

private theorem intervalParts_small_cases {b : Bool} {n l k : ℕ} {p : Nat.Partition n}
    (hn : n ≤ 6) (hp : IsIntervalWith b l k p) :
    (l < 7 ∧ k < 7) ∧
      ((2 * k + l - 1 = n ∧ p.parts = Multiset.replicate (l - 1) 1 + {2 * k}) ∨
       (k = 1 ∧ l + 3 = n ∧ p.parts = Multiset.replicate (l - 1) 1 + {2, 2}) ∨
       (k = 1 ∧ (b = true ∨ 3 ≤ l) ∧ l + 4 = n ∧
         p.parts = Multiset.replicate (l - 1) 1 + {2, 3})) := by
  have hbd := isIntervalWith_bounds hp
  have hl2 : 2 ≤ l := (Finset.mem_Icc.mp hbd.1).1
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hbd.2).1
  have hkl : k ≤ l - 1 := (Finset.mem_Icc.mp hbd.2).2
  have hl_le : l ≤ n := (Finset.mem_Icc.mp hbd.1).2
  obtain ⟨u, hu⟩ := Multiset.le_iff_exists_add.mp (isIntervalWith_compulsory_le hp)
  have hu1 : 1 ∉ u := by
    rw [← Multiset.count_eq_zero]
    have hcnt := congrArg (Multiset.count 1) hu
    rw [Multiset.count_add, Multiset.count_add, Multiset.count_replicate, Multiset.count_singleton,
      hp.2.2.2.1, ite_eq_left rfl, ite_eq_right (by omega)] at hcnt
    omega
  have hu2 : ∀ x ∈ u, 2 ≤ x := fun x hx ↦ by
    have h0 := p.parts_pos (hu ▸ Multiset.mem_add.mpr (Or.inr hx))
    have h1 : x ≠ 1 := fun h ↦ hu1 (h ▸ hx); omega
  have hcard : 2 * u.card ≤ u.sum := multiset_two_mul_card_le_sum hu2
  have hsum : (l - 1) + 2 * k + u.sum = n := by
    have hs := congrArg Multiset.sum hu
    rw [Multiset.sum_add, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one,
      Multiset.sum_singleton, p.parts_sum] at hs; omega
  refine ⟨⟨by omega, by omega⟩, ?_⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : u.card ≤ 1) with hu0 | hu1'
  · rw [Multiset.card_eq_zero.mp hu0, add_zero] at hu
    have hu_sum0 : u.sum = 0 := by simp [Multiset.card_eq_zero.mp hu0]
    exact Or.inl ⟨by omega, hu⟩
  · obtain ⟨x, hx_eq⟩ := Multiset.card_eq_one.mp hu1'; subst hx_eq
    have hx_mem : x ∈ p.parts := hu ▸ Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self x))
    have hx2 : 2 ≤ x := hu2 x (Multiset.mem_singleton_self x)
    have hux : ({x} : Multiset ℕ).sum = x := by simp
    rw [hux] at hsum
    have hxbd := hp.2.2.2.2.2.1 x hx_mem (by omega)
    have hkeq : k = 1 := by omega
    subst hkeq
    rcases (by omega : x = 2 ∨ x = 3) with rfl | rfl
    · exact Or.inr (Or.inl ⟨rfl, by omega, by simpa [add_assoc] using hu⟩)
    · refine Or.inr (Or.inr ⟨rfl, ?_, by omega, by simpa [add_assoc] using hu⟩)
      cases b
      · simp at hxbd; right; omega
      · left; rfl

private theorem small_interval_pair (b : Bool) (n : ℕ) (hn : n ≤ 6) (S : Finset (Multiset ℕ))
    (c : ℕ) (s : ℤ)
    (h1 : ∀ l ∈ Finset.range 7, ∀ k ∈ Finset.range 7,
      2 ≤ l → 1 ≤ k → k ≤ l - 1 → 2 * k + l - 1 = n →
        Multiset.replicate (l - 1) 1 + {2 * k} ∈ S)
    (h2 : ∀ l ∈ Finset.range 7, 2 ≤ l → l + 3 = n →
      Multiset.replicate (l - 1) 1 + {2, 2} ∈ S)
    (h3 : ∀ l ∈ Finset.range 7, 2 ≤ l → (b = true ∨ 3 ≤ l) → l + 4 = n →
      Multiset.replicate (l - 1) 1 + {2, 3} ∈ S)
    (hmem : ∀ m ∈ S, (∀ x ∈ m, 0 < x) ∧ m.sum = n ∧
      ∃ l ∈ Finset.range 7, ∃ k ∈ Finset.range 7,
        2 ≤ l ∧ 1 ≤ k ∧ k ≤ l - 1 ∧ m.count 1 = l - 1 ∧ 2 * k ∈ m ∧
        (∀ x ∈ m, 1 < x → 2 * k ≤ x ∧ x ≤ 2 * l - 2 + if b then 1 else 0) ∧
        (∀ x ∈ m, 1 < x → Odd x → m.count x = 1))
    (hc : S.card = c)
    (hs : ∑ m ∈ S, (-1 : ℤ) ^ ((m.filter (1 < ·)).card + 1) = s) :
    (if b then b2 n else a2 n) = c ∧ (if b then b2Signed n else a2Signed n) = s := by
  let F := Finset.univ.filter fun p : Nat.Partition n ↦ ∃ l k, IsIntervalWith b l k p
  have himg : F.image Nat.Partition.parts = S := by
    ext m; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, F]
    constructor
    · rintro ⟨p, ⟨l, k, hp⟩, rfl⟩
      have hbd := isIntervalWith_bounds hp
      obtain ⟨⟨hl7, hk7⟩, ⟨heq, hp'⟩ | ⟨rfl, heq, hp'⟩ | ⟨rfl, hb, heq, hp'⟩⟩ :=
        intervalParts_small_cases hn hp
      · exact hp' ▸ h1 l (Finset.mem_range.mpr hl7) k (Finset.mem_range.mpr hk7)
          (Finset.mem_Icc.mp hbd.1).1 (Finset.mem_Icc.mp hbd.2).1
          (Finset.mem_Icc.mp hbd.2).2 heq
      · exact hp' ▸ h2 l (Finset.mem_range.mpr hl7) (Finset.mem_Icc.mp hbd.1).1 heq
      · exact hp' ▸ h3 l (Finset.mem_range.mpr hl7) (Finset.mem_Icc.mp hbd.1).1 hb heq
    · intro hm
      obtain ⟨hpos, hsum, l, _, k, _, hl2, hk1, hkl, hc1, h2k, hbd, hodd⟩ := hmem m hm
      exact ⟨⟨m, fun hx ↦ hpos _ hx, hsum⟩, ⟨l, k, hl2, hk1, hkl, hc1, h2k, hbd, hodd⟩, rfl⟩
  have hinj : Set.InjOn Nat.Partition.parts (F : Set (Nat.Partition n)) :=
    fun _ _ _ _ h ↦ Nat.Partition.ext h
  have hcard : F.card = c := by rw [← hc, ← himg, Finset.card_image_of_injOn hinj]
  have hsum : ∑ p ∈ F, (-1 : ℤ) ^ (partsGtOneCount p + 1) = s := by
    rw [← hs, ← himg, Finset.sum_image hinj]; rfl
  cases b
  · simpa only [Bool.false_eq_true, ↓reduceIte, a2_def, a2Finset_def, a2Signed_def,
      isA2Partition_def, isA2PartitionWith_iff_isIntervalWith] using And.intro hcard hsum
  · simpa only [↓reduceIte, b2_def, b2Finset_def, b2Signed_def, isB2Partition_def,
      isB2PartitionWith_iff_isIntervalWith] using And.intro hcard hsum

private theorem small_a2_3 : a2 3 = 1 ∧ a2Signed 3 = 1 :=
  small_interval_pair false 3 (by decide) {({2, 1} : Multiset ℕ)} 1 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem small_a2_4 : a2 4 = 1 ∧ a2Signed 4 = 1 :=
  small_interval_pair false 4 (by decide) {({2, 1, 1} : Multiset ℕ)} 1 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem small_a2_5 : a2 5 = 2 ∧ a2Signed 5 = 0 :=
  small_interval_pair false 5 (by decide) {({2, 1, 1, 1} : Multiset ℕ), {2, 2, 1}} 2 0
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem small_a2_6 : a2 6 = 3 ∧ a2Signed 6 = 1 :=
  small_interval_pair false 6 (by decide)
    {({2, 1, 1, 1, 1} : Multiset ℕ), {4, 1, 1}, {2, 2, 1, 1}} 3 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem small_b2_3 : b2 3 = 1 ∧ b2Signed 3 = 1 :=
  small_interval_pair true 3 (by decide) {({2, 1} : Multiset ℕ)} 1 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem small_b2_4 : b2 4 = 1 ∧ b2Signed 4 = 1 :=
  small_interval_pair true 4 (by decide) {({2, 1, 1} : Multiset ℕ)} 1 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem small_b2_5 : b2 5 = 2 ∧ b2Signed 5 = 0 :=
  small_interval_pair true 5 (by decide) {({2, 1, 1, 1} : Multiset ℕ), {2, 2, 1}} 2 0
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem small_b2_6 : b2 6 = 4 ∧ b2Signed 6 = 0 :=
  small_interval_pair true 6 (by decide)
    {({2, 1, 1, 1, 1} : Multiset ℕ), {4, 1, 1}, {2, 2, 1, 1}, {3, 2, 1}} 4 0
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

@[simp] theorem a2_zero : a2 0 = 0 := (small_lt_three (by decide)).1
@[simp] theorem a2_one : a2 1 = 0 := (small_lt_three (by decide)).1
@[simp] theorem a2_two : a2 2 = 0 := (small_lt_three (by decide)).1
@[simp] theorem a2_three : a2 3 = 1 := small_a2_3.1
@[simp] theorem a2_four : a2 4 = 1 := small_a2_4.1
@[simp] theorem a2_five : a2 5 = 2 := small_a2_5.1
@[simp] theorem a2_six : a2 6 = 3 := small_a2_6.1

@[simp] theorem b2_zero : b2 0 = 0 := (small_lt_three (by decide)).2.1
@[simp] theorem b2_one : b2 1 = 0 := (small_lt_three (by decide)).2.1
@[simp] theorem b2_two : b2 2 = 0 := (small_lt_three (by decide)).2.1
@[simp] theorem b2_three : b2 3 = 1 := small_b2_3.1
@[simp] theorem b2_four : b2 4 = 1 := small_b2_4.1
@[simp] theorem b2_five : b2 5 = 2 := small_b2_5.1
@[simp] theorem b2_six : b2 6 = 4 := small_b2_6.1

@[simp] theorem a2Signed_zero : a2Signed 0 = 0 := (small_lt_three (by decide)).2.2.1
@[simp] theorem a2Signed_one : a2Signed 1 = 0 := (small_lt_three (by decide)).2.2.1
@[simp] theorem a2Signed_two : a2Signed 2 = 0 := (small_lt_three (by decide)).2.2.1
@[simp] theorem a2Signed_three : a2Signed 3 = 1 := small_a2_3.2
@[simp] theorem a2Signed_four : a2Signed 4 = 1 := small_a2_4.2
@[simp] theorem a2Signed_five : a2Signed 5 = 0 := small_a2_5.2
@[simp] theorem a2Signed_six : a2Signed 6 = 1 := small_a2_6.2

@[simp] theorem b2Signed_zero : b2Signed 0 = 0 := (small_lt_three (by decide)).2.2.2
@[simp] theorem b2Signed_one : b2Signed 1 = 0 := (small_lt_three (by decide)).2.2.2
@[simp] theorem b2Signed_two : b2Signed 2 = 0 := (small_lt_three (by decide)).2.2.2
@[simp] theorem b2Signed_three : b2Signed 3 = 1 := small_b2_3.2
@[simp] theorem b2Signed_four : b2Signed 4 = 1 := small_b2_4.2
@[simp] theorem b2Signed_five : b2Signed 5 = 0 := small_b2_5.2
@[simp] theorem b2Signed_six : b2Signed 6 = 0 := small_b2_6.2

end SanityValues

end Papers.arxiv_2606_11011
