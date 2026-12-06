module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
George E. Andrews, Mohamed El Bachraoui, Aritram Dhar, Ankush Goswami, and Runqiao Li,
"Weighted partitions with interval restrictions: exact formulas and a bivariate master identity",
arXiv:2606.11011, https://arxiv.org/abs/2606.11011. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
public import Papers.arxiv_2606_11011.CombinatorialBijectionA
public import Papers.arxiv_2606_11011.Defs

/-!
# Combinatorial Bijection for `(1 + q) z ℬ(z, q)`

Bijective proof of the rewritten bivariate generating-function closed form for `(1 + q) z ℬ(z, q)`
in Section 3.2 of `arXiv:2606.11011`, constructed directly on Mathlib's canonical `Nat.Partition`
type using the unified partition-pair infrastructure from `CombinatorialBijectionA`.

## Main declarations

* **Section 3.2 (Bijective proof of `(1 + q) z ℬ(z, q)`)**:
  `IsHPair`, `hPairFinset`, `hPairCount`, `hPairRestrictedFinset`, `IsBLhsPair`, `bLhsPairFinset`,
  `bijection_zB_closed_rewrite`, `hPairCount_zero`, `hPairCount_one`, `hPairCount_ge_two`,
  `hPairCount_eq`, `hPairSeries`, `hPairSliceSeries`, `hTerm`, `hSeries`,
  `hPairSliceSeries_mul_qPochhammer`, `hTerm_mul_qPochhammer`, `hPair_gf_eq`,
  `zB_closed_rewrite_formal`.

## Source correspondence

* Section 3.2 (Eq. (3.2) of arXiv:2606.11011): `IsHPair`, `hPairCount`,
  `bijection_zB_closed_rewrite`, `hPairCount_eq`, `hPair_gf_eq`, `zB_closed_rewrite_formal`.
-/

public section

namespace Papers.arxiv_2606_11011

open Finset

/-! ### Bijective proof of the rewritten closed form for `(1 + q) z ℬ(z, q)` -/

section Section32

/-- Partition-pair predicate for `h(n; r)`: `λ = (1^l)` (`l ≥ 0`), `μ` has parts `≤ 2l - 1`,
distinct odd parts, length `r`, and total weight `n`. -/
@[nolint defsWithUnderscore]
def IsHPair {n : ℕ} (r : ℕ) (pair : PartitionPair n) : Prop :=
  pair.2.1.parts = Multiset.replicate pair.1.1 1 ∧
  pair.2.2.parts.card = r ∧
  (∀ x ∈ pair.2.2.parts, x ≤ 2 * pair.1.1 - 1) ∧
  (∀ x ∈ pair.2.2.parts, Odd x → pair.2.2.parts.count x = 1)

theorem isHPair_def {n r : ℕ} {pair : PartitionPair n} :
    IsHPair r pair ↔
      pair.2.1.parts = Multiset.replicate pair.1.1 1 ∧ pair.2.2.parts.card = r ∧
      (∀ x ∈ pair.2.2.parts, x ≤ 2 * pair.1.1 - 1) ∧
      (∀ x ∈ pair.2.2.parts, Odd x → pair.2.2.parts.count x = 1) := by rfl

@[nolint defsWithUnderscore]
instance instDecidableIsHPair {n r : ℕ} {pair : PartitionPair n} : Decidable (IsHPair r pair) :=
  decidable_of_iff' _ isHPair_def

/-- Finset of all partition pairs counted by `h(n; r)`. -/
@[nolint defsWithUnderscore]
noncomputable def hPairFinset (n r : ℕ) : Finset (PartitionPair n) :=
  Finset.univ.filter (IsHPair r)

theorem hPairFinset_def (n r : ℕ) : hPairFinset n r = Finset.univ.filter (IsHPair r) := by rfl

@[simp] theorem mem_hPairFinset {n r : ℕ} {pair : PartitionPair n} :
    pair ∈ hPairFinset n r ↔ IsHPair r pair := by simp [hPairFinset_def]

/-- The partition-pair count `h(n; r)`. -/
@[nolint defsWithUnderscore]
noncomputable def hPairCount (n r : ℕ) : ℕ := (hPairFinset n r).card

theorem hPairCount_def (n r : ℕ) : hPairCount n r = (hPairFinset n r).card := by rfl

/-- Restricted `h(n; r)`-pair finset with `μ ≠ ∅` and `(λ, μ) ≠ ((1^l), (2l - 1))`. -/
@[nolint defsWithUnderscore]
noncomputable def hPairRestrictedFinset (n r : ℕ) : Finset (PartitionPair n) :=
  (hPairFinset n r).filter fun pair ↦ pair.2.2.parts ≠ 0 ∧ pair.2.2.parts ≠ {2 * pair.1.1 - 1}

theorem hPairRestrictedFinset_def (n r : ℕ) :
    hPairRestrictedFinset n r =
      (hPairFinset n r).filter fun pair ↦
        pair.2.2.parts ≠ 0 ∧ pair.2.2.parts ≠ {2 * pair.1.1 - 1} := by rfl

@[simp] theorem mem_hPairRestrictedFinset {n r : ℕ} {pair : PartitionPair n} :
    pair ∈ hPairRestrictedFinset n r ↔
      IsHPair r pair ∧ pair.2.2.parts ≠ 0 ∧ pair.2.2.parts ≠ {2 * pair.1.1 - 1} := by
  simp [hPairRestrictedFinset_def]

/-- LHS partition-pair predicate for `(1 + q) z ℬ(z, q)`: `λ ∈ {∅, (1)}`, `μ` is a `b₂`-partition
with `r` parts strictly greater than `1`, and total weight `n`. -/
@[nolint defsWithUnderscore]
def IsBLhsPair {n : ℕ} (r : ℕ) (pair : PartitionPair n) : Prop :=
  pair.1.1 ≤ 1 ∧ IsB2Partition pair.2.2 ∧ partsGtOneCount pair.2.2 = r

theorem isBLhsPair_def {n r : ℕ} {pair : PartitionPair n} :
    IsBLhsPair r pair ↔ pair.1.1 ≤ 1 ∧ IsB2Partition pair.2.2 ∧ partsGtOneCount pair.2.2 = r := by
  rfl

@[nolint defsWithUnderscore]
instance instDecidableIsBLhsPair {n r : ℕ} {pair : PartitionPair n} :
    Decidable (IsBLhsPair r pair) :=
  decidable_of_iff' _ isBLhsPair_def

/-- Finset of LHS partition pairs for `(1 + q) z ℬ(z, q)`. -/
@[nolint defsWithUnderscore]
noncomputable def bLhsPairFinset (n r : ℕ) : Finset (PartitionPair n) :=
  Finset.univ.filter (IsBLhsPair r)

theorem bLhsPairFinset_def (n r : ℕ) :
    bLhsPairFinset n r = Finset.univ.filter (IsBLhsPair r) := by rfl

@[simp] theorem mem_bLhsPairFinset {n r : ℕ} {pair : PartitionPair n} :
    pair ∈ bLhsPairFinset n r ↔ IsBLhsPair r pair := by simp [bLhsPairFinset_def]

/-- Explicit bijection between restricted `h(n; r)`-pairs and LHS `(1 + q) z ℬ(z, q)` pairs. -/
@[nolint defsWithUnderscore]
noncomputable def bijection_zB_closed_rewrite (n r : ℕ) :
    hPairRestrictedFinset n r ≃ bLhsPairFinset n r :=
  let e1 : hPairRestrictedFinset n r ≃ {p : PartitionPair n // IsRestrictedPair true r p} :=
    Equiv.subtypeEquivRight fun pair ↦ by
      simp only [mem_hPairRestrictedFinset, isHPair_def, isRestrictedPair_def, ↓reduceIte,
        forall_const]
      tauto
  let e2 : {p : PartitionPair n // IsLhsIntervalPair true r p} ≃ bLhsPairFinset n r :=
    Equiv.subtypeEquivRight fun pair ↦ by
      simp [isLhsIntervalPair_def, isBLhsPair_def, isB2Partition_def,
        isB2PartitionWith_iff_isIntervalWith]
  e1.trans ((pairBijectionAux true n r).trans e2)

private theorem hPairRestricted_card_eq (n r : ℕ) :
    (hPairRestrictedFinset n r).card =
      if 1 ≤ r then
        b2Refined n (r - 1) + if 1 ≤ n then b2Refined (n - 1) (r - 1) else 0
      else 0 := by
  have hbij : (hPairRestrictedFinset n r).card = (bLhsPairFinset n r).card := by
    simpa only [Fintype.card_coe] using Fintype.card_congr (bijection_zB_closed_rewrite n r)
  have h1 : bLhsPairFinset n r = Finset.univ.filter (IsLhsIntervalPair true (n := n) r) := by
    ext p; simp [bLhsPairFinset_def, isBLhsPair_def, isLhsIntervalPair_def, isB2Partition_def,
      isB2PartitionWith_iff_isIntervalWith]
  rw [hbij, h1, card_lhsIntervalPair true n r]
  by_cases hr : 1 ≤ r
  · rw [ite_eq_left hr, ite_eq_left hr]
    have hb1 : (Finset.univ.filter fun p : Nat.Partition n ↦
        (∃ l k, IsIntervalWith true l k p) ∧ nonCompulsoryCount p = r - 1).card =
        b2Refined n (r - 1) := by
      rw [b2Refined_def, b2RefinedFinset_def]
      exact congrArg Finset.card
        (by ext p; simp [isB2Partition_def, isB2PartitionWith_iff_isIntervalWith])
    rw [hb1]; by_cases hn : 1 ≤ n
    · rw [ite_eq_left hn, ite_eq_left hn, b2Refined_def (n - 1) (r - 1),
        b2RefinedFinset_def (n - 1) (r - 1)]
      exact congrArg (b2Refined n (r - 1) + Finset.card ·) (by
        ext p; simp [isB2Partition_def, isB2PartitionWith_iff_isIntervalWith])
    · rw [ite_eq_right hn, ite_eq_right hn]
  · rw [ite_eq_right hr, ite_eq_right hr]

/-- Empty-`μ` evaluation `h(n; 0) = 1` for all `n ≥ 0` (the `1 / (1 - q)` term). -/
theorem hPairCount_zero (n : ℕ) : hPairCount n 0 = 1 := by
  rw [hPairCount_def]
  let p0 : PartitionPair n := ⟨⟨n, Nat.lt_succ_self n⟩, (onesPartition n, onesPartition (n - n))⟩
  have hsing : hPairFinset n 0 = {p0} := by
    ext pair; simp only [mem_hPairFinset, Finset.mem_singleton, isHPair_def]
    constructor
    · rintro ⟨h1, hc, _, _⟩
      have hmu0 : pair.2.2.parts = 0 := Multiset.card_eq_zero.mp hc
      have hln : pair.1.1 = n := by
        have hs := pair.2.2.parts_sum; rw [hmu0] at hs; simp at hs; omega
      exact partitionPair_ext hln
        (by change pair.2.1.parts = (onesPartition n).parts; rw [onesPartition_parts, h1, hln])
        (by change pair.2.2.parts = (onesPartition (n - n)).parts
            rw [onesPartition_parts]; simp [hmu0])
    · rintro rfl; refine ⟨onesPartition_parts n, by simp [p0], ?_, ?_⟩
      · intro x hx; simp [p0] at hx
      · intro x hx _; simp [p0] at hx
  simp [hsing]

/-- Coefficient identity for `h(n; 1)`: subtracting the boundary family `((1^l), (2l - 1))`
(`z q^2 / (1 - q^3)`) yields the `r = 0` coefficient of `(1 + q) ℬ(z, q)`. -/
theorem hPairCount_one (n : ℕ) :
    hPairCount n 1 =
      (if 2 ≤ n ∧ n % 3 = 2 then 1 else 0) +
        b2Refined n 0 + (if 1 ≤ n then b2Refined (n - 1) 0 else 0) := by
  rw [hPairCount_def, finset_card_filter_add_not (hPairFinset n 1)
    (fun pair ↦ pair.2.2.parts = {2 * pair.1.1 - 1})]
  have hrest : (hPairFinset n 1).filter (fun pair ↦ ¬ pair.2.2.parts = {2 * pair.1.1 - 1}) =
      hPairRestrictedFinset n 1 := by
    ext pair; simp only [Finset.mem_filter, mem_hPairFinset, mem_hPairRestrictedFinset]
    exact ⟨fun ⟨hp, hne⟩ ↦ ⟨hp, Multiset.card_pos.mp (by rw [hp.2.1]; decide), hne⟩,
      fun ⟨hp, _, hne⟩ ↦ ⟨hp, hne⟩⟩
  rw [hrest, hPairRestricted_card_eq n 1, ite_eq_left le_rfl, Nat.sub_self, add_assoc]
  congr 1
  by_cases hcond : 2 ≤ n ∧ n % 3 = 2
  · rw [ite_eq_left hcond]; set l := (n + 1) / 3
    let mu0 : Nat.Partition (n - l) :=
      { parts := {2 * l - 1}
        parts_pos := fun hx ↦ by rw [Multiset.mem_singleton.mp hx]; omega
        parts_sum := by simp; omega }
    let p0 : PartitionPair n := ⟨⟨l, by omega⟩, (onesPartition l, mu0)⟩
    have hsing : (hPairFinset n 1).filter (fun pair ↦ pair.2.2.parts = {2 * pair.1.1 - 1}) =
        {p0} := by
      ext pair; simp only [Finset.mem_filter, mem_hPairFinset, Finset.mem_singleton, isHPair_def]
      constructor
      · rintro ⟨⟨h1, _, _, _⟩, hmu⟩
        have hs := pair.2.2.parts_sum; rw [hmu, Multiset.sum_singleton] at hs
        have hpos : 0 < 2 * pair.1.1 - 1 :=
          pair.2.2.parts_pos (hmu ▸ Multiset.mem_singleton_self _)
        have hleq : pair.1.1 = l := by omega
        exact partitionPair_ext hleq
          (by change pair.2.1.parts = (onesPartition l).parts; rw [onesPartition_parts, h1, hleq])
          (by change pair.2.2.parts = {2 * l - 1}; rw [hmu, hleq])
      · rintro rfl; refine ⟨⟨onesPartition_parts l, by simp [p0, mu0], ?_, ?_⟩, rfl⟩
        · intro x hx; dsimp [p0, mu0] at hx; rw [Multiset.mem_singleton.mp hx]
        · intro x hx _; dsimp [p0, mu0] at hx ⊢
          rw [Multiset.mem_singleton.mp hx, Multiset.count_singleton_self]
    simp [hsing]
  · rw [ite_eq_right hcond, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro pair hp; obtain ⟨_, hmu⟩ := Finset.mem_filter.mp hp
    have := pair.2.2.parts_pos (hmu ▸ Multiset.mem_singleton_self _)
    have hs := pair.2.2.parts_sum; rw [hmu, Multiset.sum_singleton] at hs
    have := pair.1.2; exact hcond ⟨by omega, by omega⟩

/-- Coefficient identity for `h(n; r)` when `2 ≤ r`. -/
theorem hPairCount_ge_two (n r : ℕ) (hr : 2 ≤ r) :
    hPairCount n r = b2Refined n (r - 1) + if 1 ≤ n then b2Refined (n - 1) (r - 1) else 0 := by
  have heq : hPairFinset n r = hPairRestrictedFinset n r := by
    ext pair; simp only [mem_hPairFinset, mem_hPairRestrictedFinset]
    refine ⟨fun hp ↦ ⟨hp, Multiset.card_pos.mp (by rw [hp.2.1]; omega), fun hs ↦ ?_⟩,
      fun hp ↦ hp.1⟩
    have hc := hp.2.1; rw [hs, Multiset.card_singleton] at hc; omega
  rw [hPairCount_def, heq, hPairRestricted_card_eq n r, ite_eq_left (by omega)]

/-- Complete coefficient identity for `h(n; r)` across all `r ≥ 0`. -/
theorem hPairCount_eq (n r : ℕ) :
    hPairCount n r =
      if r = 0 then 1
      else if r = 1 then
        (if 2 ≤ n ∧ n % 3 = 2 then 1 else 0) +
          (b2Refined n 0 + if 1 ≤ n then b2Refined (n - 1) 0 else 0)
      else b2Refined n (r - 1) + if 1 ≤ n then b2Refined (n - 1) (r - 1) else 0 := by
  rcases r with _ | _ | r
  · simp [hPairCount_zero]
  · simp [hPairCount_one, add_assoc]
  · simp [hPairCount_ge_two n (r + 2) (by omega)]

private theorem hPairCount_eq_zero_of_lt {n r : ℕ} (h : n < r) : hPairCount n r = 0 := by
  rw [hPairCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro pair hp; have := (mem_hPairFinset.mp hp).2.1; have := multiset_card_le_sum pair.2.2; omega

/-- Bivariate generating function `∑_{n, r ≥ 0} h(n; r) z^r q^n` in `ℤ[z]⟦q⟧`. -/
@[nolint defsWithUnderscore]
noncomputable def hPairSeries : PowerSeries (Polynomial ℤ) :=
  PowerSeries.mk fun n ↦ ∑ r ∈ Finset.range (n + 1), Polynomial.monomial r (hPairCount n r : ℤ)

theorem hPairSeries_def : hPairSeries =
    PowerSeries.mk fun n ↦
      ∑ r ∈ Finset.range (n + 1), Polynomial.monomial r (hPairCount n r : ℤ) := by rfl

@[simp] theorem coeff_coeff_hPairSeries (n r : ℕ) :
    (PowerSeries.coeff n hPairSeries).coeff r = (hPairCount n r : ℤ) := by
  rw [hPairSeries_def, PowerSeries.coeff_mk, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
  by_cases hr : r < n + 1
  · rw [Finset.sum_eq_single r (fun j _ hj ↦ by simp [hj])
      (fun hm ↦ absurd (Finset.mem_range.mpr hr) hm), Finsupp.single_eq_same]
  · rw [hPairCount_eq_zero_of_lt (by omega), Nat.cast_zero]
    exact Finset.sum_eq_zero fun j hj ↦ by
      have hj' := Finset.mem_range.mp hj; simp [show j ≠ r by omega]

/-- Slice of `hPairSeries` with fixed `λ = (1^l)` (`l ≥ 0`). -/
@[nolint defsWithUnderscore]
noncomputable def hPairSliceSeries (l : ℕ) : PowerSeries (Polynomial ℤ) :=
  PowerSeries.mk fun n ↦
    ∑ r ∈ Finset.range (n + 1), Polynomial.monomial r
      (((hPairFinset n r).filter fun pair ↦ pair.1.1 = l).card : ℤ)

theorem hPairSliceSeries_def (l : ℕ) : hPairSliceSeries l =
    PowerSeries.mk fun n ↦ ∑ r ∈ Finset.range (n + 1), Polynomial.monomial r
      (((hPairFinset n r).filter fun pair ↦ pair.1.1 = l).card : ℤ) := by rfl

private theorem hPairSliceSeries_eq_X_pow_mul_bounded (l : ℕ) :
    hPairSliceSeries l = PowerSeries.X ^ l * boundedSeries (l - 1) l := by
  ext n r; rw [PowerSeries.coeff_X_pow_mul', hPairSliceSeries_def, PowerSeries.coeff_mk,
    ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
  have hcard : ∀ n' r', ((hPairFinset n' r').filter fun pair ↦ pair.1.1 = l).card =
      if l ≤ n' then (boundedFinset (l - 1) l (n' - l) r').card else 0 := fun n' r' ↦ by
    by_cases hle : l ≤ n'
    · rw [ite_eq_left hle]
      refine Finset.card_bij'
        (fun pair hp ↦ ⟨pair.2.2.parts, pair.2.2.parts_pos, by
          rw [pair.2.2.parts_sum, (Finset.mem_filter.mp hp).2]⟩)
        (fun q _ ↦ ⟨⟨l, by omega⟩, (onesPartition l, q)⟩)
        (fun pair hp ↦ ?_) (fun q hq ↦ ?_) (fun pair hp ↦ ?_) (fun q _ ↦ Nat.Partition.ext rfl)
      · obtain ⟨hhp, _⟩ := Finset.mem_filter.mp hp
        obtain ⟨_, hc, hbd, hodd⟩ := isHPair_def.mp (mem_hPairFinset.mp hhp)
        refine mem_boundedFinset.mpr ⟨isBoundedOddDistinct_def.mpr ⟨fun x hx hxe ↦ ?_,
          fun x hx hxo ↦ ?_⟩, hc⟩
        · have := hbd x hx; have := pair.2.2.parts_pos hx; obtain ⟨t, rfl⟩ := hxe; omega
        · have := hbd x hx; have := pair.2.2.parts_pos hx; obtain ⟨t, rfl⟩ := hxo
          exact ⟨by omega, hodd _ hx ⟨t, rfl⟩⟩
      · obtain ⟨hbq, hc⟩ := mem_boundedFinset.mp hq
        obtain ⟨he, ho⟩ := isBoundedOddDistinct_def.mp hbq
        refine Finset.mem_filter.mpr ⟨mem_hPairFinset.mpr (isHPair_def.mpr ⟨onesPartition_parts l,
          hc, fun x hx ↦ ?_, fun x hx hxo ↦ (ho x hx hxo).2⟩), rfl⟩
        dsimp only; rcases Nat.even_or_odd x with hxe | hxo
        · have := he x hx hxe; omega
        · have := (ho x hx hxo).1; omega
      · obtain ⟨hhp, hpl⟩ := Finset.mem_filter.mp hp
        exact partitionPair_ext hpl.symm
          (by change (onesPartition l).parts = pair.2.1.parts
              rw [onesPartition_parts, (isHPair_def.mp (mem_hPairFinset.mp hhp)).1, hpl]) rfl
    · rw [ite_eq_right hle, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro pair hp; have := (Finset.mem_filter.mp hp).2; have := pair.1.2; omega
  by_cases hle : l ≤ n
  · rw [ite_eq_left hle, coeff_coeff_boundedSeries]
    by_cases hr : r < n + 1
    · rw [Finset.sum_eq_single r (fun j _ hj ↦ by simp [hj])
        (fun hm ↦ absurd (Finset.mem_range.mpr hr) hm), Finsupp.single_eq_same, hcard n r,
        ite_eq_left hle]
    · rw [boundedFinset_card_eq_zero_of_lt (by omega), Nat.cast_zero]
      exact Finset.sum_eq_zero fun j hj ↦ by
        have hj' := Finset.mem_range.mp hj; simp [show j ≠ r by omega]
  · rw [ite_eq_right hle, Polynomial.coeff_zero]
    exact Finset.sum_eq_zero fun j _ ↦ by
      by_cases hj : j = r
      · subst hj; rw [Finsupp.single_eq_same, hcard n j, ite_eq_right hle, Nat.cast_zero]
      · simp [hj]

/-- Formal cleared-denominator `q`-Pochhammer identity for the `l`-th slice of `hPairSeries`. -/
theorem hPairSliceSeries_mul_qPochhammer (l : ℕ) :
    hPairSliceSeries l *
      TauCeti.qPochhammer (PowerSeries.C Polynomial.X * PowerSeries.X ^ 2)
        (PowerSeries.X ^ 2) (l - 1) =
    PowerSeries.X ^ l *
      TauCeti.qPochhammer (-PowerSeries.C Polynomial.X * PowerSeries.X)
        (PowerSeries.X ^ 2) l := by
  rw [hPairSliceSeries_eq_X_pow_mul_bounded, mul_assoc, boundedSeries_mul_qPochhammer]

/-- The `l`-th summand `((-z q; q^2)_l / (z q^2; q^2)_{l-1}) q^l` (`l ≥ 1`) of `hSeries`. -/
@[nolint defsWithUnderscore]
noncomputable def hTerm (l : ℕ) : PowerSeries (Polynomial ℤ) :=
  PowerSeries.X ^ l *
    TauCeti.qPochhammer (-PowerSeries.C Polynomial.X * PowerSeries.X) (PowerSeries.X ^ 2) l *
    ∏ j ∈ Finset.range (l - 1), geomSeriesPow (Polynomial.X : Polynomial ℤ) (2 * (j + 1))

theorem hTerm_def (l : ℕ) : hTerm l =
    PowerSeries.X ^ l *
      TauCeti.qPochhammer (-PowerSeries.C Polynomial.X * PowerSeries.X) (PowerSeries.X ^ 2) l *
      ∏ j ∈ Finset.range (l - 1),
        geomSeriesPow (Polynomial.X : Polynomial ℤ) (2 * (j + 1)) := by rfl

theorem hTerm_mul_qPochhammer (l : ℕ) :
    hTerm l *
      TauCeti.qPochhammer (PowerSeries.C Polynomial.X * PowerSeries.X ^ 2)
        (PowerSeries.X ^ 2) (l - 1) =
    PowerSeries.X ^ l *
      TauCeti.qPochhammer (-PowerSeries.C Polynomial.X * PowerSeries.X) (PowerSeries.X ^ 2) l := by
  rw [hTerm_def, mul_assoc, prod_geomSeriesPow_mul_qPochhammer, mul_one]

/-- Formal bivariate series `1 + ∑_{l ≥ 1} ((-z q; q^2)_l / (z q^2; q^2)_{l-1}) q^l`. -/
@[nolint defsWithUnderscore]
noncomputable def hSeries : PowerSeries (Polynomial ℤ) :=
  1 + PowerSeries.mk fun n ↦ ∑ l ∈ Finset.Icc 1 n, PowerSeries.coeff n (hTerm l)

theorem hSeries_def : hSeries =
    1 + PowerSeries.mk fun n ↦ ∑ l ∈ Finset.Icc 1 n, PowerSeries.coeff n (hTerm l) := by rfl

/-- Generating-function identity `∑ h(n; r) z^r q^n = 1 + ∑_{l ≥ 1} hTerm l` in `ℤ[z]⟦q⟧`. -/
theorem hPair_gf_eq : hPairSeries = hSeries := by
  ext n r; rw [coeff_coeff_hPairSeries, hSeries_def, map_add, Polynomial.coeff_add,
    PowerSeries.coeff_mk, show (∑ l ∈ Finset.Icc 1 n, PowerSeries.coeff n (hTerm l)).coeff r =
      ∑ l ∈ Finset.Icc 1 n, (PowerSeries.coeff n (hTerm l)).coeff r by
      rw [← Polynomial.lcoeff_apply]; simp only [map_sum, Polynomial.lcoeff_apply]]
  have hfib : hPairCount n r =
      ((hPairFinset n r).filter fun pair ↦ pair.1.1 = 0).card +
        ∑ l ∈ Finset.Icc 1 n, ((hPairFinset n r).filter fun pair ↦ pair.1.1 = l).card := by
    rw [hPairCount_def, finset_card_filter_add_not (hPairFinset n r) (fun pair ↦ pair.1.1 = 0)]
    congr 1
    have hmap : ∀ pair ∈ (hPairFinset n r).filter (fun pair ↦ ¬ pair.1.1 = 0),
        pair.1.1 ∈ Finset.Icc 1 n := fun pair hp ↦
      Finset.mem_Icc.mpr ⟨by have := (Finset.mem_filter.mp hp).2; omega, by have := pair.1.2; omega⟩
    rw [Finset.card_eq_sum_card_fiberwise (f := fun pair : PartitionPair n ↦ pair.1.1) hmap]
    refine Finset.sum_congr rfl fun l hl ↦ congrArg Finset.card (by
      have hl1 := (Finset.mem_Icc.mp hl).1
      ext pair; simp only [Finset.mem_filter, mem_hPairFinset]
      exact ⟨fun ⟨⟨hp, _⟩, he⟩ ↦ ⟨hp, he⟩, fun ⟨hp, he⟩ ↦ ⟨⟨hp, by omega⟩, he⟩⟩)
  rw [hfib, Nat.cast_add, Nat.cast_sum]; congr 1
  · have hl0 : hPairSliceSeries 0 = 1 := by
      rw [hPairSliceSeries_eq_X_pow_mul_bounded 0, pow_zero, one_mul]; exact boundedSeries_zero_zero
    have hc : (PowerSeries.coeff n (hPairSliceSeries 0)).coeff r =
        (PowerSeries.coeff n (1 : PowerSeries (Polynomial ℤ))).coeff r :=
      congrArg (fun p ↦ p.coeff r) (congrArg (PowerSeries.coeff n) hl0)
    rw [← hc, hPairSliceSeries_def, PowerSeries.coeff_mk,
      ← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
    by_cases hr : r < n + 1
    · rw [Finset.sum_eq_single r (fun j _ hj ↦ by simp [hj])
        (fun hm ↦ absurd (Finset.mem_range.mpr hr) hm), Finsupp.single_eq_same]
    · have hzero : ((hPairFinset n r).filter fun pair ↦ pair.1.1 = 0).card = 0 := by
        have hsub := Finset.card_le_card
          (Finset.filter_subset (fun pair : PartitionPair n ↦ pair.1.1 = 0) (hPairFinset n r))
        have hz := hPairCount_eq_zero_of_lt (n := n) (r := r) (by omega)
        rw [hPairCount_def] at hz; omega
      rw [hzero, Nat.cast_zero]
      exact (Finset.sum_eq_zero fun j hj ↦ by
        have hj' := Finset.mem_range.mp hj; simp [show j ≠ r by omega]).symm
  · refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hslice : hTerm l = hPairSliceSeries l := by
      rw [hPairSliceSeries_eq_X_pow_mul_bounded, boundedSeries_eq_prod, hTerm_def, mul_assoc]
    rw [hslice, hPairSliceSeries_def, PowerSeries.coeff_mk, ← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
    by_cases hr : r < n + 1
    · rw [Finset.sum_eq_single r (fun j _ hj ↦ by simp [hj])
        (fun hm ↦ absurd (Finset.mem_range.mpr hr) hm), Finsupp.single_eq_same]
    · have hzero : ((hPairFinset n r).filter fun pair ↦ pair.1.1 = l).card = 0 := by
        have hsub := Finset.card_le_card
          (Finset.filter_subset (fun pair : PartitionPair n ↦ pair.1.1 = l) (hPairFinset n r))
        have hz := hPairCount_eq_zero_of_lt (n := n) (r := r) (by omega)
        rw [hPairCount_def] at hz; omega
      rw [hzero, Nat.cast_zero]
      exact (Finset.sum_eq_zero fun j hj ↦ by
        have hj' := Finset.mem_range.mp hj; simp [show j ≠ r by omega]).symm

/-- Formal cleared-denominator power series identity for `(1 + q) z ℬ(z, q)`:
`(1 - q^3) (1 + q) z ℬ(z, q) = (1 - q^3) hSeries - (1 + q + q^2) - z q^2`. -/
theorem zB_closed_rewrite_formal :
    (1 - PowerSeries.X ^ 3) * ((1 + PowerSeries.X) * PowerSeries.C Polynomial.X * calB) =
      (1 - PowerSeries.X ^ 3) * hSeries -
        (1 + PowerSeries.X + PowerSeries.X ^ 2) -
        PowerSeries.C Polynomial.X * PowerSeries.X ^ 2 := by
  rw [← hPair_gf_eq]
  let g0 : PowerSeries (Polynomial ℤ) :=
    PowerSeries.mk fun n ↦ if 0 ≤ n ∧ n % 1 = 0 % 1 then 1 else 0
  let g1 : PowerSeries (Polynomial ℤ) :=
    PowerSeries.mk fun n ↦ if 2 ≤ n ∧ n % 3 = 2 % 3 then Polynomial.X else 0
  have hg0 : (1 - PowerSeries.X) * g0 = 1 := by
    simpa only [pow_one, pow_zero, map_one, one_mul] using
      one_sub_X_pow_mul_geom (d := 1) (c := 0) le_rfl 1
  have hg0_3 : (1 - PowerSeries.X ^ 3) * g0 = 1 + PowerSeries.X + PowerSeries.X ^ 2 := by
    calc (1 - PowerSeries.X ^ 3) * g0
        = (1 + PowerSeries.X + PowerSeries.X ^ 2) * ((1 - PowerSeries.X) * g0) := by ring
      _ = 1 + PowerSeries.X + PowerSeries.X ^ 2 := by rw [hg0, mul_one]
  have hg1 : (1 - PowerSeries.X ^ 3) * g1 = PowerSeries.C Polynomial.X * PowerSeries.X ^ 2 :=
    one_sub_X_pow_mul_geom (d := 3) (c := 2) (by decide) Polynomial.X
  have hmain : hPairSeries =
      (1 + PowerSeries.X) * PowerSeries.C Polynomial.X * calB + g0 + g1 := by
    ext n r
    rw [coeff_coeff_hPairSeries, map_add, map_add, Polynomial.coeff_add, Polynomial.coeff_add,
      mul_assoc, show (1 + PowerSeries.X : PowerSeries (Polynomial ℤ)) =
        1 + PowerSeries.X ^ 1 by rw [pow_one],
      coeff_coeff_one_add_X_pow_mul 1, coeff_coeff_C_X_mul, coeff_coeff_C_X_mul]
    simp only [g0, g1, PowerSeries.coeff_mk, Nat.zero_le, Nat.mod_one, and_true, ↓reduceIte,
      show 2 % 3 = 2 by decide]
    rw [hPairCount_eq]
    rcases r with _ | _ | r
    · simp only [↓reduceIte, Nat.not_le_of_lt Nat.zero_lt_one, Polynomial.coeff_one]
      split_ifs <;> simp
    · simp only [Nat.zero_add, one_ne_zero, ↓reduceIte, le_rfl, Nat.sub_self, coeff_coeff_calB,
        Polynomial.coeff_one]
      by_cases hn : 1 ≤ n <;> by_cases hc : 2 ≤ n ∧ n % 3 = 2
      · rw [ite_eq_left hn, ite_eq_left hn, ite_eq_left hc, ite_eq_left hc,
          Polynomial.coeff_X_one]; push_cast; ring
      · rw [ite_eq_left hn, ite_eq_left hn, ite_eq_right hc, ite_eq_right hc,
          Polynomial.coeff_zero]; push_cast; ring
      · omega
      · rw [ite_eq_right hn, ite_eq_right hn, ite_eq_right hc, ite_eq_right hc,
          Polynomial.coeff_zero]; push_cast; ring
    · have hr2 : r + 2 ≠ 0 := by omega
      have hr1 : r + 2 ≠ 1 := by omega
      have hge1 : 1 ≤ r + 2 := by omega
      rw [ite_eq_right hr2, ite_eq_right hr1, ite_eq_left hge1, coeff_coeff_calB,
        Polynomial.coeff_one, ite_eq_right hr2, add_zero]
      by_cases hn : 1 ≤ n <;> by_cases hc : 2 ≤ n ∧ n % 3 = 2
      · rw [ite_eq_left hn, ite_eq_left hn, ite_eq_left hge1, coeff_coeff_calB, ite_eq_left hc,
          Polynomial.coeff_X, ite_eq_right hr1.symm, add_zero]; push_cast; rfl
      · rw [ite_eq_left hn, ite_eq_left hn, ite_eq_left hge1, coeff_coeff_calB, ite_eq_right hc,
          Polynomial.coeff_zero, add_zero]; push_cast; rfl
      · omega
      · rw [ite_eq_right hn, ite_eq_right hn, ite_eq_right hc, Polynomial.coeff_zero,
          add_zero, add_zero, add_zero]
  rw [hmain, mul_add, mul_add, hg0_3, hg1]; ring

end Section32

end Papers.arxiv_2606_11011
