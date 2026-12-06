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
public import Papers.arxiv_2606_11011.Defs

/-!
# Combinatorial Bijection for `(1 + q) z 𝒜(z, q)` and Shared Partition-Pair Infrastructure

Shared partition-pair, multiset, and bounded-part formal generating-series infrastructure for
Section 3 of `arXiv:2606.11011`, together with the unified pair bijection and the complete
bijective proof of the rewritten closed form for `(1 + q) z 𝒜(z, q)` in Section 3.1, constructed
directly on Mathlib's canonical `Nat.Partition` type.

## Main declarations

* **Shared infrastructure**: `PartitionPair`, `onesPartition`, `onesPartition_parts`,
  `partitionPair_ext`, `multiset_filter_gt_one_of_forall`, `multiset_filter_gt_one_replicate_one`,
  `multisetMin`, `geomSeriesPow`, `IsBoundedOddDistinct`, `boundedFinset`, `boundedSeries`,
  `boundedSeries_mul_qPochhammer`, `boundedSeries_eq_prod`, `IsRestrictedPair`,
  `IsLhsIntervalPair`, `pairBijectionAux`, `card_lhsIntervalPair`, `coeff_coeff_C_X_mul`.
* **Section 3.1 (`(1 + q) z 𝒜(z, q) = q F(z, q) - q / (1 - q)`)**:
  `IsFPair`, `fPairFinset`, `fPairCount`, `fPairNonemptyFinset`, `IsALhsPair`, `aLhsPairFinset`,
  `bijection_zA_closed_rewrite`, `fPairCount_zero`, `fPairNonempty_card_eq`, `fPairSeries`,
  `fPairSliceSeries`, `qFTerm`, `qFSeries`, `fPairSliceSeries_mul_qPochhammer`, `fPair_gf_eq_qF`,
  `zA_closed_rewrite_formal`.

## Source correspondence

* Section 3.1 (Eq. (3.1) of arXiv:2606.11011): `IsFPair`, `fPairCount`,
  `bijection_zA_closed_rewrite`, `fPairNonempty_card_eq`, `fPair_gf_eq_qF`,
  `zA_closed_rewrite_formal`.

-/

public section

namespace Papers.arxiv_2606_11011

open Finset

/-! ### Partition pairs and auxiliary combinatorial infrastructure -/

section Infrastructure

/-- A pair `(λ, μ)` of genuine `Nat.Partition`s whose weights sum to `n`. -/
@[nolint defsWithUnderscore]
abbrev PartitionPair (n : ℕ) : Type :=
  Σ m : Fin (n + 1), Nat.Partition m.1 × Nat.Partition (n - m.1)

/-- The unique partition of `m` into all `1`s: `(1^m)`. -/
@[nolint defsWithUnderscore]
def onesPartition (m : ℕ) : Nat.Partition m where
  parts := Multiset.replicate m 1
  parts_pos hi := by rw [(Multiset.mem_replicate.mp hi).2]; exact Nat.zero_lt_one
  parts_sum := by simp

@[simp] theorem onesPartition_parts (m : ℕ) : (onesPartition m).parts = Multiset.replicate m 1 := by
  rfl

private theorem partition_eq_ones_of_le_one {m : ℕ} (hm : m ≤ 1) (p : Nat.Partition m) :
    p = onesPartition m := by
  apply Nat.Partition.ext; rw [onesPartition_parts]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with rfl | rfl
  · simp only [Multiset.replicate_zero]; by_contra hne
    obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
    have hpos := p.parts_pos hx; have hle := Nat.Partition.le_of_mem_parts hx; omega
  · have hpos : ∀ x ∈ p.parts, x = 1 := fun x hx ↦ by
      have h1 := p.parts_pos hx; have h2 := Nat.Partition.le_of_mem_parts hx; omega
    have hcard : p.parts.card = 1 := by
      have hsum : p.parts.sum = p.parts.card := by
        calc p.parts.sum = (p.parts.map fun _ ↦ 1).sum := by
              congr 1; exact (Multiset.map_id' p.parts).symm.trans
                (Multiset.map_congr rfl fun x hx ↦ hpos x hx)
          _ = p.parts.card := by simp
      rw [p.parts_sum] at hsum; exact hsum.symm
    obtain ⟨x, hx⟩ := Multiset.card_eq_one.mp hcard
    rw [hx, hpos x (hx ▸ Multiset.mem_singleton_self x)]; rfl

/-- Decomposition of a partition's parts into its `1`s and its parts strictly greater than `1`. -/
theorem multiset_replicate_one_add_gt_one {n : ℕ} (p : Nat.Partition n) :
    p.parts = Multiset.replicate (p.parts.count 1) 1 + p.parts.filter (1 < ·) := by
  rw [Multiset.ext]; intro m
  rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_filter]
  rcases eq_or_ne m 1 with rfl | hm1
  · simp
  · rw [ite_eq_right hm1.symm, zero_add]
    split_ifs with hgt
    · rfl
    · have h0 : m = 0 := by omega
      subst h0; exact Multiset.count_eq_zero.mpr fun h ↦ (p.parts_pos h).ne' rfl

/-- Weight decomposition of a partition into parts `> 1` and copies of `1`. -/
theorem multiset_gt_one_sum {n : ℕ} (p : Nat.Partition n) :
    (p.parts.filter (1 < ·)).sum + p.parts.count 1 = n := by
  have hs := congrArg Multiset.sum (multiset_replicate_one_add_gt_one p)
  rw [p.parts_sum, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one] at hs; omega

/-- Filtering by `(1 < ·)` fixes any multiset whose elements all exceed `1`. -/
theorem multiset_filter_gt_one_of_forall {s : Multiset ℕ} (hs : ∀ x ∈ s, 1 < x) :
    s.filter (1 < ·) = s := Multiset.filter_eq_self.mpr hs

/-- Filtering `Multiset.replicate m 1` by `(1 < ·)` yields the empty multiset. -/
theorem multiset_filter_gt_one_replicate_one (m : ℕ) :
    (Multiset.replicate m 1).filter (1 < ·) = 0 :=
  Multiset.filter_eq_nil.mpr fun x hx ↦ by rw [(Multiset.mem_replicate.mp hx).2]; decide

/-- The number of parts of a partition of `n` is at most `n`. -/
theorem multiset_card_le_sum {n : ℕ} (p : Nat.Partition n) : p.parts.card ≤ n := by
  have hle : p.parts.card ≤ p.parts.sum := by
    calc p.parts.card = (p.parts.map fun _ ↦ 1).sum := by simp
      _ ≤ (p.parts.map id).sum := Multiset.sum_le_sum_of_rel_le (by
          rw [Multiset.rel_map]; exact Multiset.rel_refl_of_refl_on fun x hx ↦ p.parts_pos hx)
      _ = p.parts.sum := by simp
  rwa [p.parts_sum] at hle

/-- Minimum element of a nonempty multiset of natural numbers. -/
@[nolint defsWithUnderscore]
def multisetMin {s : Multiset ℕ} (hne : s ≠ 0) : ℕ :=
  s.toFinset.min' (let ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
    ⟨x, Multiset.mem_toFinset.mpr hx⟩)

/-- The minimum element of a nonempty multiset belongs to the multiset. -/
theorem multisetMin_mem {s : Multiset ℕ} (hne : s ≠ 0) : multisetMin hne ∈ s :=
  Multiset.mem_toFinset.mp (Finset.min'_mem _ _)

/-- Every element of a nonempty multiset is at least its minimum element. -/
theorem multisetMin_le {s : Multiset ℕ} (hne : s ≠ 0) {x : ℕ} (hx : x ∈ s) :
    multisetMin hne ≤ x := Finset.min'_le _ _ (Multiset.mem_toFinset.mpr hx)

/-- Characterization of `multisetMin` as the unique lower bound belonging to `s`. -/
theorem multisetMin_eq {s : Multiset ℕ} (hne : s ≠ 0) {m : ℕ} (hm : m ∈ s)
    (hle : ∀ x ∈ s, m ≤ x) : multisetMin hne = m :=
  le_antisymm (multisetMin_le hne hm) (hle _ (multisetMin_mem hne))

/-- Sum relation when replacing one occurrence of `a ∈ s` by `b`. -/
theorem multiset_sum_cons_erase {s : Multiset ℕ} {a b : ℕ} (ha : a ∈ s) :
    (b ::ₘ s.erase a).sum + a = s.sum + b := by
  have h := congrArg Multiset.sum (Multiset.cons_erase ha)
  simp only [Multiset.sum_cons] at h ⊢; omega

/-- Cardinality invariance when replacing one occurrence of `a ∈ s` by `b`. -/
theorem multiset_card_cons_erase {s : Multiset ℕ} {a b : ℕ} (ha : a ∈ s) :
    (b ::ₘ s.erase a).card = s.card := by
  have h := congrArg Multiset.card (Multiset.cons_erase ha)
  simp only [Multiset.card_cons] at h ⊢; omega

/-- Erasing an element of multiplicity `1` removes all occurrences of it. -/
theorem mem_erase_of_count_eq_one {s : Multiset ℕ} {a x : ℕ} (hc : s.count a = 1)
    (hx : x ∈ s.erase a) : x ∈ s ∧ x ≠ a := by
  refine ⟨Multiset.mem_of_mem_erase hx, fun hxa ↦ ?_⟩; subst hxa
  exact (Multiset.count_pos.mpr hx).ne' (by rw [Multiset.count_erase_self, hc])

/-- Filtering a multiset commutes with erasing an element. -/
theorem multiset_filter_erase {α : Type*} [DecidableEq α] (p : α → Prop) [DecidablePred p]
    (s : Multiset α) (a : α) :
    (s.erase a).filter p = (s.filter p).erase a := by
  rw [Multiset.ext]; intro x
  by_cases hxa : x = a
  · subst hxa
    by_cases hpx : p x <;> simp [hpx, Multiset.count_erase_self]
  · by_cases hpx : p x <;> simp [hpx, Multiset.count_erase_of_ne hxa]

/-- Splitting the cardinality of a finset along a decidable predicate. -/
theorem finset_card_filter_add_not {α : Type*} (s : Finset α) (p : α → Prop)
    [DecidablePred p] :
    s.card = (s.filter p).card + (s.filter fun x ↦ ¬ p x).card := by
  classical
  have hdisj : Disjoint (s.filter p) (s.filter fun x ↦ ¬ p x) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hunion : s.filter p ∪ s.filter (fun x ↦ ¬ p x) = s := by
    ext x; simp only [Finset.mem_union, Finset.mem_filter]; by_cases hp : p x <;> simp [hp]
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

/-- Extensionality for `PartitionPair n` via the first weight and both part multisets. -/
theorem partitionPair_ext {n : ℕ} {p q : PartitionPair n} (h1 : p.1.1 = q.1.1)
    (h2 : p.2.1.parts = q.2.1.parts) (h3 : p.2.2.parts = q.2.2.parts) : p = q := by
  rcases p with ⟨⟨m₁, hm₁⟩, ⟨p₁, p₂⟩⟩; rcases q with ⟨⟨m₂, hm₂⟩, ⟨q₁, q₂⟩⟩
  dsimp only at h1 h2 h3; subst h1; congr 1
  exact Prod.ext (Nat.Partition.ext h2) (Nat.Partition.ext h3)

/-! ### Formal geometric and bounded-part generating series -/

/-- Formal geometric series `∑_{k ≥ 0} a^k X^{d k}` in `R⟦X⟧`. -/
@[nolint defsWithUnderscore]
noncomputable def geomSeriesPow {R : Type*} [CommRing R] (a : R) (d : ℕ) :
    PowerSeries R :=
  PowerSeries.mk fun n ↦ if d ∣ n then a ^ (n / d) else 0

theorem geomSeriesPow_def {R : Type*} [CommRing R] (a : R) (d : ℕ) :
    geomSeriesPow a d = PowerSeries.mk fun n ↦ if d ∣ n then a ^ (n / d) else 0 := by rfl

private theorem geomSeriesPow_mul_one_sub {R : Type*} [CommRing R] (a : R) {d : ℕ} (hd : d ≠ 0) :
    geomSeriesPow a d * (1 - PowerSeries.C a * PowerSeries.X ^ d) = 1 := by
  ext n; rw [mul_sub, mul_one, map_sub, ← mul_assoc, mul_comm (geomSeriesPow a d) (PowerSeries.C a),
    mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow', geomSeriesPow_def,
    PowerSeries.coeff_mk, PowerSeries.coeff_one]
  by_cases hn : d ≤ n
  · rw [ite_eq_left hn, PowerSeries.coeff_mk, ite_eq_right (by omega : n ≠ 0)]
    have hdvd : d ∣ n ↔ d ∣ (n - d) := ⟨fun h ↦ Nat.dvd_sub h (dvd_refl d),
      fun ⟨t, ht⟩ ↦ ⟨t + 1, by rw [Nat.mul_succ, ← ht]; omega⟩⟩
    by_cases h : d ∣ (n - d)
    · rw [ite_eq_left (hdvd.mpr h), ite_eq_left h,
        Nat.div_eq_sub_div (Nat.pos_of_ne_zero hd) hn, pow_add, pow_one, mul_comm _ a, sub_self]
    · rw [ite_eq_right fun hx ↦ h (hdvd.mp hx), ite_eq_right h, mul_zero, sub_zero]
  · rw [ite_eq_right hn, mul_zero, sub_zero]
    have hn0 : d ∣ n ↔ n = 0 := ⟨fun h ↦ by
      rcases eq_or_ne n 0 with rfl | hne
      · rfl
      · exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) h) hn, fun h ↦ by simp [h]⟩
    by_cases h0 : n = 0 <;> simp [hn0, h0]

/-- Multiplicative inverse identity for the finite product of even-step geometric series against
`(z q^2; q^2)_m`. -/
theorem prod_geomSeriesPow_mul_qPochhammer (m : ℕ) :
    (∏ j ∈ Finset.range m, geomSeriesPow (Polynomial.X : Polynomial ℤ) (2 * (j + 1))) *
      TauCeti.qPochhammer (PowerSeries.C Polynomial.X * PowerSeries.X ^ 2)
        (PowerSeries.X ^ 2) m = 1 := by
  rw [TauCeti.qPochhammer_def, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun j _ ↦ ?_
  have hexp : PowerSeries.C (Polynomial.X : Polynomial ℤ) * PowerSeries.X ^ 2 *
      (PowerSeries.X ^ 2) ^ j = PowerSeries.C Polynomial.X * PowerSeries.X ^ (2 * (j + 1)) := by
    ring
  rw [hexp]; exact geomSeriesPow_mul_one_sub Polynomial.X (by omega)

/-- Partitions of `n` with even parts `≤ 2 * maxE` and distinct odd parts `< 2 * maxO`. -/
@[nolint defsWithUnderscore]
def IsBoundedOddDistinct (maxE maxO : ℕ) {n : ℕ} (p : Nat.Partition n) : Prop :=
  (∀ x ∈ p.parts, Even x → x ≤ 2 * maxE) ∧
  (∀ x ∈ p.parts, Odd x → x < 2 * maxO ∧ p.parts.count x = 1)

theorem isBoundedOddDistinct_def {maxE maxO n : ℕ} {p : Nat.Partition n} :
    IsBoundedOddDistinct maxE maxO p ↔
      (∀ x ∈ p.parts, Even x → x ≤ 2 * maxE) ∧
      (∀ x ∈ p.parts, Odd x → x < 2 * maxO ∧ p.parts.count x = 1) := by rfl

@[nolint defsWithUnderscore]
instance instDecidableIsBoundedOddDistinct {maxE maxO n : ℕ} {p : Nat.Partition n} :
    Decidable (IsBoundedOddDistinct maxE maxO p) :=
  decidable_of_iff' _ isBoundedOddDistinct_def

/-- Finset of length-`r` partitions of `n` with even parts `≤ 2 * maxE` and distinct odd parts
`< 2 * maxO`. -/
@[nolint defsWithUnderscore]
noncomputable def boundedFinset (maxE maxO n r : ℕ) : Finset (Nat.Partition n) :=
  Finset.univ.filter fun p ↦ IsBoundedOddDistinct maxE maxO p ∧ p.parts.card = r

theorem boundedFinset_def (maxE maxO n r : ℕ) :
    boundedFinset maxE maxO n r =
      Finset.univ.filter fun p ↦ IsBoundedOddDistinct maxE maxO p ∧ p.parts.card = r := by rfl

@[simp] theorem mem_boundedFinset {maxE maxO n r : ℕ} {p : Nat.Partition n} :
    p ∈ boundedFinset maxE maxO n r ↔ IsBoundedOddDistinct maxE maxO p ∧ p.parts.card = r := by
  simp [boundedFinset_def]

/-- There are no length-`r` bounded partitions of `n` when `n < r`. -/
theorem boundedFinset_card_eq_zero_of_lt {maxE maxO n r : ℕ} (h : n < r) :
    (boundedFinset maxE maxO n r).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro p hp; have := (mem_boundedFinset.mp hp).2; have := multiset_card_le_sum p; omega

/-- Bivariate generating series of partitions with even parts `≤ 2 * maxE` and distinct odd parts
`< 2 * maxO`. -/
@[nolint defsWithUnderscore]
noncomputable def boundedSeries (maxE maxO : ℕ) : PowerSeries (Polynomial ℤ) :=
  PowerSeries.mk fun n ↦
    ∑ r ∈ Finset.range (n + 1), Polynomial.monomial r ((boundedFinset maxE maxO n r).card : ℤ)

theorem boundedSeries_def (maxE maxO : ℕ) :
    boundedSeries maxE maxO =
      PowerSeries.mk fun n ↦
        ∑ r ∈ Finset.range (n + 1),
          Polynomial.monomial r ((boundedFinset maxE maxO n r).card : ℤ) := by rfl

/-- Coefficient extraction for `boundedSeries`. -/
theorem coeff_coeff_boundedSeries (maxE maxO n r : ℕ) :
    (PowerSeries.coeff n (boundedSeries maxE maxO)).coeff r =
      ((boundedFinset maxE maxO n r).card : ℤ) := by
  rw [boundedSeries_def, PowerSeries.coeff_mk, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
  by_cases hr : r < n + 1
  · rw [Finset.sum_eq_single r (fun j _ hj ↦ by simp [hj])
      (fun hm ↦ absurd (Finset.mem_range.mpr hr) hm), Finsupp.single_eq_same]
  · rw [boundedFinset_card_eq_zero_of_lt (by omega), Nat.cast_zero]
    exact Finset.sum_eq_zero fun j hj ↦ by
      have hj' := Finset.mem_range.mp hj; simp [show j ≠ r by omega]

private theorem coeff_coeff_mul_C_X_mul_X_pow (f : PowerSeries (Polynomial ℤ)) (a n r : ℕ) :
    (PowerSeries.coeff n (f * (PowerSeries.C Polynomial.X * PowerSeries.X ^ a))).coeff r =
      if a ≤ n ∧ 1 ≤ r then (PowerSeries.coeff (n - a) f).coeff (r - 1) else 0 := by
  rw [← mul_assoc, mul_comm f (PowerSeries.C Polynomial.X), mul_assoc, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_mul_X_pow']
  by_cases ha : a ≤ n
  · rw [ite_eq_left ha]; cases r with | zero => simp | succ r => simp [ha]
  · rw [ite_eq_right ha, mul_zero, Polynomial.coeff_zero, ite_eq_right (fun h ↦ ha h.1)]

/-- Base case `boundedSeries 0 0 = 1`. -/
theorem boundedSeries_zero_zero : boundedSeries 0 0 = 1 := by
  ext n r; rw [coeff_coeff_boundedSeries, PowerSeries.coeff_one]
  by_cases hn : n = 0
  · subst hn; rw [ite_eq_left rfl, Polynomial.coeff_one]
    by_cases hr : r = 0
    · subst hr; rw [ite_eq_left rfl]
      have heq : boundedFinset 0 0 0 0 = {onesPartition 0} := by
        ext p; simp only [mem_boundedFinset, Finset.mem_singleton]
        exact ⟨fun _ ↦ partition_eq_ones_of_le_one (by omega) p,
          fun h ↦ h ▸ ⟨⟨fun x hx _ ↦ by simp at hx, fun x hx _ ↦ by simp at hx⟩, rfl⟩⟩
      simp [heq]
    · rw [ite_eq_right hr]
      have hempty : boundedFinset 0 0 0 r = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro p hp
        have h0 := partition_eq_ones_of_le_one (by omega) p
        have hc := (mem_boundedFinset.mp hp).2; rw [h0] at hc; simp at hc; exact hr hc.symm
      simp [hempty]
  · rw [ite_eq_right hn, Polynomial.coeff_zero]
    have hempty : boundedFinset 0 0 n r = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro p hp
      have hpne : p.parts ≠ 0 := fun h0 ↦ hn (by rw [← p.parts_sum, h0]; simp)
      obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hpne
      have := p.parts_pos hx
      rcases Nat.even_or_odd x with hev | hodd
      · have := (mem_boundedFinset.mp hp).1.1 x hx hev; omega
      · have := ((mem_boundedFinset.mp hp).1.2 x hx hodd).1; omega
    simp [hempty]

private theorem boundedSeries_succ_step (isOdd : Bool) (maxE maxO : ℕ) :
    let a := if isOdd then 2 * maxO + 1 else 2 * (maxE + 1)
    let S' := boundedFinset (if isOdd then maxE else maxE + 1) (if isOdd then maxO + 1 else maxO)
    let S := boundedFinset maxE maxO
    ∀ n r, (S' n r).card = (S n r).card +
      if a ≤ n ∧ 1 ≤ r then ((if isOdd then S else S') (n - a) (r - 1)).card else 0 := by
  intro a S' S n r
  have ha_pos : 0 < a := by dsimp [a]; split_ifs <;> omega
  rw [finset_card_filter_add_not (S' n r) (fun p ↦ a ∉ p.parts)]
  congr 1
  · congr 1; ext p
    simp only [Finset.mem_filter, S', S, mem_boundedFinset, IsBoundedOddDistinct]
    cases isOdd <;> simp only [a, Bool.false_eq_true, ↓reduceIte] at *
    · refine ⟨fun ⟨⟨⟨he, ho⟩, hc⟩, hna⟩ ↦ ⟨⟨fun x hx hxe ↦ ?_, ho⟩, hc⟩,
        fun ⟨⟨he, ho⟩, hc⟩ ↦ ⟨⟨⟨fun x hx hxe ↦ (he x hx hxe).trans (by omega), ho⟩, hc⟩,
          fun ha ↦ by have := he (2 * (maxE + 1)) ha ⟨maxE + 1, by omega⟩; omega⟩⟩
      have := he x hx hxe; have hne : x ≠ 2 * (maxE + 1) := fun h ↦ hna (h ▸ hx)
      obtain ⟨t, rfl⟩ := hxe; omega
    · refine ⟨fun ⟨⟨⟨he, ho⟩, hc⟩, hnb⟩ ↦ ⟨⟨he, fun x hx hxo ↦ ?_⟩, hc⟩,
        fun ⟨⟨he, ho⟩, hc⟩ ↦ ⟨⟨⟨he, fun x hx hxo ↦ ⟨(ho x hx hxo).1.trans (by omega),
          (ho x hx hxo).2⟩⟩, hc⟩,
          fun hb ↦ by have := (ho (2 * maxO + 1) hb ⟨maxO, by omega⟩).1; omega⟩⟩
      have := (ho x hx hxo).1; have hne : x ≠ 2 * maxO + 1 := fun h ↦ hnb (h ▸ hx)
      obtain ⟨t, rfl⟩ := hxo; exact ⟨by omega, (ho _ hx ⟨t, rfl⟩).2⟩
  · by_cases hcond : a ≤ n ∧ 1 ≤ r
    · rw [ite_eq_left hcond]
      refine Finset.card_bij'
        (fun p hp ↦ ⟨p.parts.erase a, fun hx ↦ p.parts_pos (Multiset.mem_of_mem_erase hx), by
          have ha_mem : a ∈ p.parts := not_not.mp (Finset.mem_filter.mp hp).2
          have hs := congrArg Multiset.sum (Multiset.cons_erase ha_mem)
          rw [Multiset.sum_cons, p.parts_sum] at hs; omega⟩)
        (fun q _ ↦ ⟨a ::ₘ q.parts, fun hx ↦ by
          rcases Multiset.mem_cons.mp hx with rfl | hx'; exacts [ha_pos, q.parts_pos hx'],
          by rw [Multiset.sum_cons, q.parts_sum]; omega⟩)
        (fun p hp ↦ ?_) (fun q hq ↦ ?_) (fun p hp ↦ ?_) (fun q _ ↦ ?_)
      · have hp' := Finset.mem_filter.mp hp
        have ha_mem : a ∈ p.parts := not_not.mp hp'.2
        have hbp := mem_boundedFinset.mp hp'.1
        cases isOdd <;> simp only [S, S', a, Bool.false_eq_true, ↓reduceIte] at *
        · refine mem_boundedFinset.mpr ⟨⟨fun x hx hxe ↦ hbp.1.1 x (Multiset.mem_of_mem_erase hx)
              hxe, fun x hx hxo ↦ ?_⟩, by rw [Multiset.card_erase_of_mem ha_mem, hbp.2]; rfl⟩
          have hx' := Multiset.mem_of_mem_erase hx
          have hne : x ≠ 2 * (maxE + 1) := fun h ↦
            (Nat.not_odd_iff_even.mpr ⟨maxE + 1, by omega⟩) (h ▸ hxo)
          exact ⟨(hbp.1.2 x hx' hxo).1,
            by rw [Multiset.count_erase_of_ne hne]; exact (hbp.1.2 x hx' hxo).2⟩
        · have hcb : p.parts.count (2 * maxO + 1) = 1 :=
            (hbp.1.2 (2 * maxO + 1) ha_mem ⟨maxO, by omega⟩).2
          refine mem_boundedFinset.mpr ⟨⟨fun x hx hxe ↦ hbp.1.1 x (Multiset.mem_of_mem_erase hx)
              hxe, fun x hx hxo ↦ ?_⟩, by rw [Multiset.card_erase_of_mem ha_mem, hbp.2]; rfl⟩
          obtain ⟨hx', hne⟩ := mem_erase_of_count_eq_one hcb hx
          have := (hbp.1.2 x hx' hxo).1; obtain ⟨t, rfl⟩ := hxo
          exact ⟨by omega, by rw [Multiset.count_erase_of_ne hne]; exact (hbp.1.2 _ hx' ⟨t, rfl⟩).2⟩
      · cases isOdd <;> simp only [S, S', a, Bool.false_eq_true, ↓reduceIte] at *
        · have hbq := mem_boundedFinset.mp hq
          refine Finset.mem_filter.mpr ⟨mem_boundedFinset.mpr ⟨⟨fun x hx hxe ↦ ?_,
            fun x hx hxo ↦ ?_⟩, by rw [Multiset.card_cons, hbq.2]; omega⟩,
            not_not.mpr (Multiset.mem_cons_self _ q.parts)⟩
          · rcases Multiset.mem_cons.mp hx with rfl | hx'; exacts [le_rfl, hbq.1.1 x hx' hxe]
          · rcases Multiset.mem_cons.mp hx with rfl | hx'
            · exact absurd hxo (Nat.not_odd_iff_even.mpr ⟨maxE + 1, by omega⟩)
            · have hne : x ≠ 2 * (maxE + 1) := fun h ↦
                (Nat.not_odd_iff_even.mpr ⟨maxE + 1, by omega⟩) (h ▸ hxo)
              exact ⟨(hbq.1.2 x hx' hxo).1,
                by rw [Multiset.count_cons_of_ne hne]; exact (hbq.1.2 x hx' hxo).2⟩
        · have hbq := mem_boundedFinset.mp hq
          have hnb : 2 * maxO + 1 ∉ q.parts := fun h ↦ by
            have := (hbq.1.2 (2 * maxO + 1) h ⟨maxO, by omega⟩).1; omega
          refine Finset.mem_filter.mpr ⟨mem_boundedFinset.mpr ⟨⟨fun x hx hxe ↦ ?_,
            fun x hx hxo ↦ ?_⟩, by rw [Multiset.card_cons, hbq.2]; omega⟩,
            not_not.mpr (Multiset.mem_cons_self _ q.parts)⟩
          · rcases Multiset.mem_cons.mp hx with rfl | hx'
            · exact absurd (⟨maxO, by omega⟩ : Odd (2 * maxO + 1)) (Nat.not_odd_iff_even.mpr hxe)
            · exact hbq.1.1 x hx' hxe
          · rcases Multiset.mem_cons.mp hx with rfl | hx'
            · exact ⟨by omega, by rw [Multiset.count_cons_self, Multiset.count_eq_zero.mpr hnb]⟩
            · have hne : x ≠ 2 * maxO + 1 := fun h ↦ hnb (h ▸ hx')
              exact ⟨(hbq.1.2 x hx' hxo).1.trans (by omega),
                by rw [Multiset.count_cons_of_ne hne]; exact (hbq.1.2 x hx' hxo).2⟩
      · apply Nat.Partition.ext; exact Multiset.cons_erase (not_not.mp (Finset.mem_filter.mp hp).2)
      · apply Nat.Partition.ext; exact Multiset.erase_cons_head a q.parts
    · rw [ite_eq_right hcond, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro p hp
      have ha_mem : a ∈ p.parts := not_not.mp (Finset.mem_filter.mp hp).2
      have hle : a ≤ n := Nat.Partition.le_of_mem_parts ha_mem
      have hr : 1 ≤ r := by
        rw [← (mem_boundedFinset.mp (Finset.mem_filter.mp hp).1).2]
        exact Multiset.card_pos_iff_exists_mem.mpr ⟨a, ha_mem⟩
      exact hcond ⟨hle, hr⟩

private theorem boundedSeries_succ_even (maxE maxO : ℕ) :
    boundedSeries (maxE + 1) maxO *
      (1 - PowerSeries.C Polynomial.X * PowerSeries.X ^ (2 * (maxE + 1))) =
    boundedSeries maxE maxO := by
  ext n r
  rw [mul_sub, mul_one, map_sub, Polynomial.coeff_sub, coeff_coeff_boundedSeries,
    coeff_coeff_boundedSeries, coeff_coeff_mul_C_X_mul_X_pow]
  have hcard := boundedSeries_succ_step false maxE maxO n r
  simp only [Bool.false_eq_true, ↓reduceIte] at hcard
  split_ifs with hcond
  · rw [coeff_coeff_boundedSeries, hcard]; push_cast; rw [ite_eq_left hcond]; ring
  · rw [hcard, ite_eq_right hcond, add_zero, sub_zero]

private theorem boundedSeries_succ_odd (maxE maxO : ℕ) :
    boundedSeries maxE (maxO + 1) =
      boundedSeries maxE maxO *
        (1 + PowerSeries.C Polynomial.X * PowerSeries.X ^ (2 * maxO + 1)) := by
  ext n r
  rw [mul_add, mul_one, map_add, Polynomial.coeff_add, coeff_coeff_boundedSeries,
    coeff_coeff_boundedSeries, coeff_coeff_mul_C_X_mul_X_pow]
  have hcard := boundedSeries_succ_step true maxE maxO n r
  simp only [↓reduceIte] at hcard
  split_ifs with hcond
  · rw [coeff_coeff_boundedSeries, hcard]; push_cast
    rw [ite_eq_left hcond, ite_eq_left (rfl : true = true)]
  · rw [hcard, ite_eq_right hcond, add_zero, add_zero]

/-- Cleared-denominator `q`-Pochhammer identity for `boundedSeries maxE maxO`. -/
theorem boundedSeries_mul_qPochhammer (maxE maxO : ℕ) :
    boundedSeries maxE maxO *
      TauCeti.qPochhammer (PowerSeries.C Polynomial.X * PowerSeries.X ^ 2)
        (PowerSeries.X ^ 2) maxE =
    TauCeti.qPochhammer (-PowerSeries.C Polynomial.X * PowerSeries.X)
      (PowerSeries.X ^ 2) maxO := by
  induction maxE with
  | zero =>
    rw [TauCeti.qPochhammer_zero, mul_one]
    induction maxO with
    | zero => rw [TauCeti.qPochhammer_zero]; exact boundedSeries_zero_zero
    | succ m ih => rw [boundedSeries_succ_odd, ih, TauCeti.qPochhammer_succ]; congr 1; ring
  | succ m ih =>
    rw [TauCeti.qPochhammer_succ, ← mul_assoc]
    have hfac : 1 - PowerSeries.C (Polynomial.X : Polynomial ℤ) * PowerSeries.X ^ 2 *
        (PowerSeries.X ^ 2) ^ m =
      1 - PowerSeries.C Polynomial.X * PowerSeries.X ^ (2 * (m + 1)) := by ring
    rw [mul_right_comm, hfac, boundedSeries_succ_even, ih]

/-- Explicit product expansion of `boundedSeries maxE maxO` in `ℤ[z]⟦q⟧`. -/
theorem boundedSeries_eq_prod (maxE maxO : ℕ) :
    boundedSeries maxE maxO =
      TauCeti.qPochhammer (-PowerSeries.C Polynomial.X * PowerSeries.X) (PowerSeries.X ^ 2) maxO *
        ∏ j ∈ Finset.range maxE, geomSeriesPow (Polynomial.X : Polynomial ℤ) (2 * (j + 1)) := by
  calc boundedSeries maxE maxO
      = boundedSeries maxE maxO *
          ((∏ j ∈ Finset.range maxE, geomSeriesPow Polynomial.X (2 * (j + 1))) *
            TauCeti.qPochhammer (PowerSeries.C Polynomial.X * PowerSeries.X ^ 2)
              (PowerSeries.X ^ 2) maxE) := by rw [prod_geomSeriesPow_mul_qPochhammer, mul_one]
    _ = (boundedSeries maxE maxO *
          TauCeti.qPochhammer (PowerSeries.C Polynomial.X * PowerSeries.X ^ 2)
            (PowerSeries.X ^ 2) maxE) *
          ∏ j ∈ Finset.range maxE, geomSeriesPow Polynomial.X (2 * (j + 1)) := by ring
    _ = _ := by rw [boundedSeries_mul_qPochhammer]

/-! ### Unified pair bijection for interval-restricted partition pairs -/

/-- Unified RHS partition-pair predicate parameterized by `hasTopOdd`: `λ = (1^l)`, `μ` nonempty
of length `r` with distinct odd parts and upper bound `2l - 2` (`false`) or `2l - 1` (`true`,
excluding `μ = (2l - 1)`). -/
@[nolint defsWithUnderscore]
def IsRestrictedPair (hasTopOdd : Bool) {n : ℕ} (r : ℕ) (pair : PartitionPair n) : Prop :=
  pair.2.1.parts = Multiset.replicate pair.1.1 1 ∧
  pair.2.2.parts.card = r ∧
  pair.2.2.parts ≠ 0 ∧
  (∀ x ∈ pair.2.2.parts, x ≤ if hasTopOdd then 2 * pair.1.1 - 1 else 2 * pair.1.1 - 2) ∧
  (∀ x ∈ pair.2.2.parts, Odd x → pair.2.2.parts.count x = 1) ∧
  (hasTopOdd → pair.2.2.parts ≠ {2 * pair.1.1 - 1})

theorem isRestrictedPair_def {hasTopOdd : Bool} {n r : ℕ} {pair : PartitionPair n} :
    IsRestrictedPair hasTopOdd r pair ↔
      pair.2.1.parts = Multiset.replicate pair.1.1 1 ∧
      pair.2.2.parts.card = r ∧
      pair.2.2.parts ≠ 0 ∧
      (∀ x ∈ pair.2.2.parts, x ≤ if hasTopOdd then 2 * pair.1.1 - 1 else 2 * pair.1.1 - 2) ∧
      (∀ x ∈ pair.2.2.parts, Odd x → pair.2.2.parts.count x = 1) ∧
      (hasTopOdd → pair.2.2.parts ≠ {2 * pair.1.1 - 1}) := by rfl

/-- Unified LHS partition-pair predicate: `λ ∈ {∅, (1)}`, `μ` satisfies `IsIntervalWith hasTopOdd`,
and `μ` has `r` parts strictly greater than `1`. -/
@[nolint defsWithUnderscore]
def IsLhsIntervalPair (hasTopOdd : Bool) {n : ℕ} (r : ℕ) (pair : PartitionPair n) : Prop :=
  pair.1.1 ≤ 1 ∧ (∃ l k, IsIntervalWith hasTopOdd l k pair.2.2) ∧ partsGtOneCount pair.2.2 = r

theorem isLhsIntervalPair_def {hasTopOdd : Bool} {n r : ℕ} {pair : PartitionPair n} :
    IsLhsIntervalPair hasTopOdd r pair ↔
      pair.1.1 ≤ 1 ∧ (∃ l k, IsIntervalWith hasTopOdd l k pair.2.2) ∧
      partsGtOneCount pair.2.2 = r := by rfl

@[nolint defsWithUnderscore]
instance instDecidableIsLhsIntervalPair {b : Bool} {n r : ℕ} {pair : PartitionPair n} :
    Decidable (IsLhsIntervalPair b r pair) :=
  decidable_of_iff' _ isLhsIntervalPair_def

private theorem restrictedPair_two_le_l {b : Bool} {n r : ℕ} {pair : PartitionPair n}
    (hp : IsRestrictedPair b r pair) : 2 ≤ pair.1.1 := by
  rcases pair with ⟨⟨l, _⟩, ⟨lam, mu⟩⟩
  obtain ⟨_, _, hne, hbd, hodd, hexcl⟩ := hp; dsimp only at hne hbd hodd hexcl ⊢
  obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
  have := mu.parts_pos hx; have hxbd := hbd x hx
  cases b
  · simp at hxbd; omega
  · simp only [↓reduceIte] at hxbd; by_contra hlt
    have hl1 : l = 1 := by omega
    subst hl1
    have hall : ∀ y ∈ mu.parts, y = 1 := fun y hy ↦ by
      have := mu.parts_pos hy; have hby := hbd y hy; simp only [↓reduceIte] at hby; omega
    have hcnt : mu.parts.count 1 = 1 := hodd 1 ((by omega : x = 1) ▸ hx) odd_one
    have hsing : mu.parts = {1} := by
      rw [Multiset.ext]; intro m; rcases eq_or_ne m 1 with rfl | hm1
      · simp [hcnt]
      · simp only [Multiset.count_singleton, hm1, ↓reduceIte]
        exact Multiset.count_eq_zero.mpr fun hm ↦ hm1 (hall m hm)
    exact hexcl rfl hsing

private theorem restrictedPair_min_lt_top {b : Bool} {n r : ℕ} {pair : PartitionPair n}
    (hp : IsRestrictedPair b r pair) :
    let s := multisetMin hp.2.2.1; Odd s → s + 1 ≤ 2 * pair.1.1 - 2 := by
  have hl2 := restrictedPair_two_le_l hp
  obtain ⟨_, _, hne, hbd, hodd, hexcl⟩ := hp
  intro s hs_odd
  have hs_mem : s ∈ pair.2.2.parts := multisetMin_mem hne
  have hs_bd := hbd s hs_mem
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at hs_bd; obtain ⟨t, ht⟩ := hs_odd; omega
  · simp only [↓reduceIte] at hs_bd; by_contra hnot
    have hseq : s = 2 * pair.1.1 - 1 := by obtain ⟨t, ht⟩ := hs_odd; omega
    have hall : ∀ y ∈ pair.2.2.parts, y = s := fun y hy ↦ by
      have := multisetMin_le hne hy; have := hbd y hy; simp only [↓reduceIte] at this; omega
    have hcnt : pair.2.2.parts.count s = 1 := hodd s hs_mem hs_odd
    have hsing : pair.2.2.parts = {s} := by
      rw [Multiset.ext]; intro m; rcases eq_or_ne m s with rfl | hms
      · simp [hcnt]
      · simp only [Multiset.count_singleton, hms, ↓reduceIte]
        exact Multiset.count_eq_zero.mpr fun hm ↦ hms (hall m hm)
    exact hexcl rfl (hseq ▸ hsing)

private def restrictedToLhs (b : Bool) {n r : ℕ}
    (x : {p : PartitionPair n // IsRestrictedPair b r p}) :
    {p : PartitionPair n // IsLhsIntervalPair b r p} := by
  rcases x with ⟨⟨⟨l, hl_le⟩, ⟨lam, mu⟩⟩, hp⟩
  have hl2 : 2 ≤ l := restrictedPair_two_le_l hp
  have hne : mu.parts ≠ 0 := hp.2.2.1
  set s := multisetMin hne
  have hs_mem : s ∈ mu.parts := multisetMin_mem hne
  have hs_pos : 0 < s := mu.parts_pos hs_mem
  have hs_le : ∀ y ∈ mu.parts, s ≤ y := fun _ hy ↦ multisetMin_le hne hy
  have hmu_sum : mu.parts.sum = n - l := mu.parts_sum
  have hs_le_nl : s ≤ n - l := by have := Multiset.le_sum_of_mem hs_mem; omega
  by_cases hev : Even s
  · set k := s / 2; have hs2k : s = 2 * k := by obtain ⟨t, ht⟩ := hev; omega
    have hk1 : 1 ≤ k := by omega
    have hkl : k ≤ l - 1 := by
      have hbd := hp.2.2.2.1 s hs_mem; dsimp only at hbd; cases b <;> simp at hbd <;> omega
    let mu' : Nat.Partition (n - 1) :=
      { parts := Multiset.replicate (l - 1) 1 + mu.parts
        parts_pos := fun hx ↦ by
          rcases Multiset.mem_add.mp hx with h1 | h2
          · rw [(Multiset.mem_replicate.mp h1).2]; exact Nat.zero_lt_one
          · exact mu.parts_pos h2
        parts_sum := by
          rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one, hmu_sum]; omega }
    have hmu_gt1 : ∀ y ∈ mu.parts, 1 < y := fun y hy ↦ by have := hs_le y hy; omega
    have h1not : 1 ∉ mu.parts := fun h ↦ by have := hmu_gt1 1 h; omega
    refine ⟨⟨⟨1, by omega⟩, (onesPartition 1, mu')⟩, le_rfl,
      ⟨l, k, hl2, hk1, hkl, ?_, ?_, ?_, ?_⟩, ?_⟩
    · simp [mu', Multiset.count_eq_zero.mpr h1not]
    · exact Multiset.mem_add.mpr (Or.inr (hs2k ▸ hs_mem))
    · intro m hm hm1; rcases Multiset.mem_add.mp hm with h1 | h2
      · rw [(Multiset.mem_replicate.mp h1).2] at hm1; omega
      · exact ⟨by have := hs_le m h2; omega, by
          have := hp.2.2.2.1 m h2; dsimp only at this; cases b <;> simp at this ⊢ <;> omega⟩
    · intro m hm hm1 hodd; rcases Multiset.mem_add.mp hm with h1 | h2
      · rw [(Multiset.mem_replicate.mp h1).2] at hm1; omega
      · have hmne : m ≠ 1 := by omega
        simp only [mu', Multiset.count_add, Multiset.count_replicate, hmne.symm, ↓reduceIte,
          zero_add]
        exact hp.2.2.2.2.1 m h2 hodd
    · rw [partsGtOneCount_def]
      change ((Multiset.replicate (l - 1) 1 + mu.parts).filter (1 < ·)).card = r
      rw [Multiset.filter_add, multiset_filter_gt_one_replicate_one, zero_add,
        multiset_filter_gt_one_of_forall hmu_gt1, hp.2.1]
  · have hodd_s : Odd s := Nat.not_even_iff_odd.mp hev
    set k := (s + 1) / 2; have hs2k : s + 1 = 2 * k := by obtain ⟨t, ht⟩ := hodd_s; omega
    have hk1 : 1 ≤ k := by omega
    have hkl : k ≤ l - 1 := by
      have hlt := restrictedPair_min_lt_top hp hodd_s; dsimp only at hlt; omega
    have hcs : mu.parts.count s = 1 := hp.2.2.2.2.1 s hs_mem hodd_s
    have her_ge : ∀ y ∈ mu.parts.erase s, 2 * k ≤ y := fun y hy ↦ by
      obtain ⟨hy_mem, _⟩ := mem_erase_of_count_eq_one hcs hy; have := hs_le y hy_mem; omega
    let tail : Multiset ℕ := (s + 1) ::ₘ mu.parts.erase s
    let mu' : Nat.Partition n :=
      { parts := Multiset.replicate (l - 1) 1 + tail
        parts_pos := fun hx ↦ by
          rcases Multiset.mem_add.mp hx with h1 | h2
          · rw [(Multiset.mem_replicate.mp h1).2]; exact Nat.zero_lt_one
          · rcases Multiset.mem_cons.mp h2 with rfl | h3
            · omega
            · exact mu.parts_pos (Multiset.mem_of_mem_erase h3)
        parts_sum := by
          have hs_sum := multiset_sum_cons_erase (b := s + 1) hs_mem; rw [hmu_sum] at hs_sum
          rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]; dsimp [tail]; omega }
    have htail_gt1 : ∀ y ∈ tail, 1 < y := fun y hy ↦ by
      rcases Multiset.mem_cons.mp hy with rfl | h3; exacts [by omega, by have := her_ge y h3; omega]
    have h1not : 1 ∉ tail := fun h ↦ by have := htail_gt1 1 h; omega
    refine ⟨⟨⟨0, Nat.zero_lt_succ n⟩, (onesPartition 0, mu')⟩, Nat.zero_le 1,
      ⟨l, k, hl2, hk1, hkl, ?_, ?_, ?_, ?_⟩, ?_⟩
    · simp [mu', Multiset.count_eq_zero.mpr h1not]
    · exact Multiset.mem_add.mpr (Or.inr (hs2k ▸ Multiset.mem_cons_self (s + 1) _))
    · intro m hm hm1; rcases Multiset.mem_add.mp hm with h1 | h2
      · rw [(Multiset.mem_replicate.mp h1).2] at hm1; omega
      · rcases Multiset.mem_cons.mp h2 with rfl | h3
        · exact ⟨by omega, by cases b <;> simp <;> omega⟩
        · exact ⟨her_ge m h3, by
            have := hp.2.2.2.1 m (Multiset.mem_of_mem_erase h3)
            dsimp only at this; cases b <;> simp at this ⊢ <;> omega⟩
    · intro m hm hm1 hodd; rcases Multiset.mem_add.mp hm with h1 | h2
      · rw [(Multiset.mem_replicate.mp h1).2] at hm1; omega
      · rcases Multiset.mem_cons.mp h2 with rfl | h3
        · exact absurd hodd (Nat.not_odd_iff_even.mpr ⟨k, by omega⟩)
        · obtain ⟨hm_mem, hm_ne_s⟩ := mem_erase_of_count_eq_one hcs h3
          have hm_ne_1 : m ≠ 1 := by omega
          have hm_ne_s1 : m ≠ s + 1 := fun h ↦
            (Nat.not_odd_iff_even.mpr ⟨k, by omega⟩) (h ▸ hodd)
          change (Multiset.replicate (l - 1) 1 + ((s + 1) ::ₘ mu.parts.erase s)).count m = 1
          rw [Multiset.count_add, Multiset.count_replicate, ite_eq_right hm_ne_1.symm, zero_add,
            Multiset.count_cons_of_ne hm_ne_s1, Multiset.count_erase_of_ne hm_ne_s]
          exact hp.2.2.2.2.1 m hm_mem hodd
    · rw [partsGtOneCount_def]
      change ((Multiset.replicate (l - 1) 1 + tail).filter (1 < ·)).card = r
      rw [Multiset.filter_add, multiset_filter_gt_one_replicate_one, zero_add,
        multiset_filter_gt_one_of_forall htail_gt1, multiset_card_cons_erase hs_mem, hp.2.1]

private noncomputable def lhsParamL {b : Bool} {n r : ℕ}
    (y : {p : PartitionPair n // IsLhsIntervalPair b r p}) : ℕ :=
  Classical.choose y.2.2.1

private noncomputable def lhsParamK {b : Bool} {n r : ℕ}
    (y : {p : PartitionPair n // IsLhsIntervalPair b r p}) : ℕ :=
  Classical.choose (Classical.choose_spec y.2.2.1)

private theorem lhsParam_spec {b : Bool} {n r : ℕ}
    (y : {p : PartitionPair n // IsLhsIntervalPair b r p}) :
    IsIntervalWith b (lhsParamL y) (lhsParamK y) y.1.2.2 :=
  Classical.choose_spec (Classical.choose_spec y.2.2.1)

private noncomputable def lhsToRestricted (b : Bool) {n r : ℕ}
    (y : {p : PartitionPair n // IsLhsIntervalPair b r p}) :
    {p : PartitionPair n // IsRestrictedPair b r p} :=
  let l := lhsParamL y; let k := lhsParamK y
  have hlk := lhsParam_spec y
  have hl2 : 2 ≤ l := hlk.1; have hk1 : 1 ≤ k := hlk.2.1; have hkl : k ≤ l - 1 := hlk.2.2.1
  have hc1 : y.1.2.2.parts.count 1 = l - 1 := hlk.2.2.2.1
  have h2k : 2 * k ∈ y.1.2.2.parts := hlk.2.2.2.2.1
  have hbd := hlk.2.2.2.2.2.1; have hodd := hlk.2.2.2.2.2.2
  let gt1 := y.1.2.2.parts.filter (1 < ·)
  have h2k_gt1 : 2 * k ∈ gt1 := Multiset.mem_filter.mpr ⟨h2k, by omega⟩
  have hgt1_sum : gt1.sum + (l - 1) = n - y.1.1.1 := by
    have hs := multiset_gt_one_sum y.1.2.2
    change gt1.sum + y.1.2.2.parts.count 1 = n - y.1.1.1 at hs; omega
  have h2k_le_gt1 : 2 * k ≤ gt1.sum := Multiset.le_sum_of_mem h2k_gt1
  have hw_le' : y.1.1.1 ≤ 1 := y.2.1; have hl_le_n : l ≤ n := by omega
  if hw0 : y.1.1.1 = 1 then
    let mu : Nat.Partition (n - l) :=
      { parts := gt1
        parts_pos := fun hx ↦ by have := (Multiset.mem_filter.mp hx).2; omega
        parts_sum := by omega }
    ⟨⟨⟨l, by omega⟩, (onesPartition l, mu)⟩, rfl, y.2.2.2,
      fun h0 ↦ Multiset.notMem_zero _ (by change gt1 = 0 at h0; rw [← h0]; exact h2k_gt1),
      fun x hx ↦ by
        have := (hbd x (Multiset.mem_filter.mp hx).1 (Multiset.mem_filter.mp hx).2).2
        dsimp only; cases b <;> simp at this ⊢ <;> omega,
      fun x hx hxo ↦ by
        have hxf := Multiset.mem_filter.mp hx
        change (y.1.2.2.parts.filter (1 < ·)).count x = 1
        rw [Multiset.count_filter, ite_eq_left hxf.2]; exact hodd x hxf.1 hxf.2 hxo,
      fun _ hsing ↦ by
        have hmem : 2 * k ∈ ({2 * l - 1} : Multiset ℕ) := (hsing : gt1 = {2 * l - 1}) ▸ h2k_gt1
        rw [Multiset.mem_singleton] at hmem; omega⟩
  else
    have hwz : y.1.1.1 = 0 := by omega
    let mu : Nat.Partition (n - l) :=
      { parts := (2 * k - 1) ::ₘ gt1.erase (2 * k)
        parts_pos := fun hx ↦ by
          rcases Multiset.mem_cons.mp hx with rfl | h3
          · omega
          · have := (Multiset.mem_filter.mp (Multiset.mem_of_mem_erase h3)).2; omega
        parts_sum := by have hs := multiset_sum_cons_erase (b := 2 * k - 1) h2k_gt1; omega }
    ⟨⟨⟨l, by omega⟩, (onesPartition l, mu)⟩, rfl,
      (multiset_card_cons_erase h2k_gt1).trans y.2.2.2, Multiset.cons_ne_zero,
      fun x hx ↦ by
        rcases Multiset.mem_cons.mp hx with rfl | h3
        · dsimp only; cases b <;> simp <;> omega
        · have hxf := Multiset.mem_filter.mp (Multiset.mem_of_mem_erase h3)
          have := (hbd x hxf.1 hxf.2).2; dsimp only; cases b <;> simp at this ⊢ <;> omega,
      fun x hx hxo ↦ by
        rcases Multiset.mem_cons.mp hx with rfl | h3
        · have hnot : 2 * k - 1 ∉ gt1 := fun hmem ↦ by
            have hxf := Multiset.mem_filter.mp hmem; have := (hbd _ hxf.1 hxf.2).1; omega
          change ((2 * k - 1) ::ₘ gt1.erase (2 * k)).count (2 * k - 1) = 1
          rw [Multiset.count_cons_self,
            Multiset.count_eq_zero.mpr fun h ↦ hnot (Multiset.mem_of_mem_erase h)]
        · have hxf := Multiset.mem_filter.mp (Multiset.mem_of_mem_erase h3)
          have hge := (hbd x hxf.1 hxf.2).1
          have hne1 : x ≠ 2 * k - 1 := by omega
          have hne2 : x ≠ 2 * k := fun h ↦ (Nat.not_odd_iff_even.mpr ⟨k, by omega⟩) (h ▸ hxo)
          change ((2 * k - 1) ::ₘ gt1.erase (2 * k)).count x = 1
          rw [Multiset.count_cons_of_ne hne1, Multiset.count_erase_of_ne hne2,
            Multiset.count_filter, ite_eq_left hxf.2]
          exact hodd x hxf.1 hxf.2 hxo,
      fun _ hsing ↦ by
        have hmem : 2 * k - 1 ∈ ({2 * l - 1} : Multiset ℕ) :=
          (hsing : (2 * k - 1) ::ₘ gt1.erase (2 * k) = {2 * l - 1}) ▸
            Multiset.mem_cons_self (2 * k - 1) _
        rw [Multiset.mem_singleton] at hmem; omega⟩

private theorem restrictedToLhs_spec (b : Bool) {n r : ℕ}
    (x : {p : PartitionPair n // IsRestrictedPair b r p}) :
    let y := restrictedToLhs b x
    if Even (multisetMin x.2.2.2.1) then
      y.1.1.1 = 1 ∧ y.1.2.2.parts = Multiset.replicate (x.1.1.1 - 1) 1 + x.1.2.2.parts
    else
      y.1.1.1 = 0 ∧ y.1.2.2.parts = Multiset.replicate (x.1.1.1 - 1) 1 +
        ((multisetMin x.2.2.2.1 + 1) ::ₘ x.1.2.2.parts.erase (multisetMin x.2.2.2.1)) := by
  rcases x with ⟨⟨⟨l, hl_le⟩, ⟨lam, mu⟩⟩, hp⟩; dsimp only [restrictedToLhs]
  by_cases hev : Even (multisetMin hp.2.2.1)
  · rw [ite_eq_left hev, dite_eq_left hev]; exact ⟨rfl, rfl⟩
  · rw [ite_eq_right hev, dite_eq_right hev]; exact ⟨rfl, rfl⟩

private theorem lhsToRestricted_spec (b : Bool) {n r : ℕ}
    (y : {p : PartitionPair n // IsLhsIntervalPair b r p}) :
    let x := lhsToRestricted b y
    x.1.1.1 = lhsParamL y ∧ x.1.2.1.parts = Multiset.replicate (lhsParamL y) 1 ∧
      if y.1.1.1 = 1 then x.1.2.2.parts = y.1.2.2.parts.filter (1 < ·)
      else x.1.2.2.parts =
        (2 * lhsParamK y - 1) ::ₘ (y.1.2.2.parts.filter (1 < ·)).erase (2 * lhsParamK y) := by
  dsimp only [lhsToRestricted]
  by_cases hw0 : y.1.1.1 = 1
  · rw [ite_eq_left hw0, dite_eq_left hw0]; exact ⟨rfl, rfl, rfl⟩
  · rw [ite_eq_right hw0, dite_eq_right hw0]; exact ⟨rfl, rfl, rfl⟩

private theorem restrictedToLhs_left_inv (b : Bool) {n r : ℕ}
    (x : {p : PartitionPair n // IsRestrictedPair b r p}) :
    lhsToRestricted b (restrictedToLhs b x) = x := by
  have hy_spec := restrictedToLhs_spec b x
  have hz_spec := lhsToRestricted_spec b (restrictedToLhs b x)
  set y := restrictedToLhs b x; have hlk_y := lhsParam_spec y
  have hl2 : 2 ≤ x.1.1.1 := restrictedPair_two_le_l x.2
  have hne : x.1.2.2.parts ≠ 0 := x.2.2.2.1; set s := multisetMin hne
  have hs_mem : s ∈ x.1.2.2.parts := multisetMin_mem hne
  have hs_le : ∀ v ∈ x.1.2.2.parts, s ≤ v := fun _ hv ↦ multisetMin_le hne hv
  by_cases hev : Even s
  · rw [ite_eq_left hev] at hy_spec; obtain ⟨hy1, hy22⟩ := hy_spec
    obtain ⟨hz1, hz21, hz22⟩ := hz_spec; rw [ite_eq_left hy1] at hz22
    have hmu_gt1 : ∀ v ∈ x.1.2.2.parts, 1 < v := fun v hv ↦ by
      have := hs_le v hv; have := x.1.2.2.parts_pos hs_mem; obtain ⟨t, ht⟩ := hev; omega
    have h1not : 1 ∉ x.1.2.2.parts := fun h ↦ by have := hmu_gt1 1 h; omega
    have hcl : lhsParamL y = x.1.1.1 := by
      have hc := hlk_y.2.2.2.1
      rw [hy22, Multiset.count_add, Multiset.count_replicate, ite_eq_left rfl,
        Multiset.count_eq_zero.mpr h1not, add_zero] at hc; have := hlk_y.1; omega
    apply Subtype.ext; apply partitionPair_ext
    · exact hz1.trans hcl
    · exact hz21.trans ((congrArg (Multiset.replicate · 1) hcl).trans x.2.1.symm)
    · rw [hz22, hy22, Multiset.filter_add, multiset_filter_gt_one_replicate_one, zero_add,
        multiset_filter_gt_one_of_forall hmu_gt1]
  · rw [ite_eq_right hev] at hy_spec; obtain ⟨hy0, hy22⟩ := hy_spec
    obtain ⟨hz1, hz21, hz22⟩ := hz_spec
    rw [ite_eq_right (by omega : y.1.1.1 ≠ 1)] at hz22
    have hodd_s : Odd s := Nat.not_even_iff_odd.mp hev
    have hcs : x.1.2.2.parts.count s = 1 := x.2.2.2.2.2.1 s hs_mem hodd_s
    have htail_gt1 : ∀ v ∈ (s + 1) ::ₘ x.1.2.2.parts.erase s, 1 < v := fun v hv ↦ by
      rcases Multiset.mem_cons.mp hv with rfl | h3
      · have := x.1.2.2.parts_pos hs_mem; omega
      · obtain ⟨hv_mem, _⟩ := mem_erase_of_count_eq_one hcs h3
        have := hs_le v hv_mem; have := x.1.2.2.parts_pos hs_mem; omega
    have h1not : 1 ∉ (s + 1) ::ₘ x.1.2.2.parts.erase s := fun h ↦ by have := htail_gt1 1 h; omega
    have hcl : lhsParamL y = x.1.1.1 := by
      have hc := hlk_y.2.2.2.1
      rw [hy22, Multiset.count_add, Multiset.count_replicate, ite_eq_left rfl,
        Multiset.count_eq_zero.mpr h1not, add_zero] at hc; have := hlk_y.1; omega
    have h2k_y : 2 * lhsParamK y = s + 1 := by
      have h1 : 2 * lhsParamK y ∈ y.1.2.2.parts := hlk_y.2.2.2.2.1
      have hle1 : 2 * lhsParamK y ≤ s + 1 := (hlk_y.2.2.2.2.2.1 (s + 1)
        (hy22 ▸ Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self _ _)))
        (by have := x.1.2.2.parts_pos hs_mem; omega)).1
      have hle2 : s + 1 ≤ 2 * lhsParamK y := by
        rw [hy22] at h1; rcases Multiset.mem_add.mp h1 with h1' | h2'
        · have := (Multiset.mem_replicate.mp h1').2; have := hlk_y.2.1; omega
        · rcases Multiset.mem_cons.mp h2' with h | h3
          · omega
          · obtain ⟨hm, _⟩ := mem_erase_of_count_eq_one hcs h3; have := hs_le _ hm; omega
      omega
    apply Subtype.ext; apply partitionPair_ext
    · exact hz1.trans hcl
    · exact hz21.trans ((congrArg (Multiset.replicate · 1) hcl).trans x.2.1.symm)
    · rw [hz22, hy22, Multiset.filter_add, multiset_filter_gt_one_replicate_one, zero_add,
        multiset_filter_gt_one_of_forall htail_gt1, h2k_y, Nat.add_sub_cancel,
        Multiset.erase_cons_head, Multiset.cons_erase hs_mem]

private theorem restrictedToLhs_right_inv (b : Bool) {n r : ℕ}
    (y : {p : PartitionPair n // IsLhsIntervalPair b r p}) :
    restrictedToLhs b (lhsToRestricted b y) = y := by
  have hx_spec := lhsToRestricted_spec b y
  have hz_spec := restrictedToLhs_spec b (lhsToRestricted b y)
  set x := lhsToRestricted b y; set z := restrictedToLhs b x
  have hlk := lhsParam_spec y; have hl2 : 2 ≤ lhsParamL y := hlk.1
  have hk1 : 1 ≤ lhsParamK y := hlk.2.1
  have hc1 : y.1.2.2.parts.count 1 = lhsParamL y - 1 := hlk.2.2.2.1
  have h2k : 2 * lhsParamK y ∈ y.1.2.2.parts := hlk.2.2.2.2.1
  set gt1 := y.1.2.2.parts.filter (1 < ·)
  have h2k_gt1 : 2 * lhsParamK y ∈ gt1 := Multiset.mem_filter.mpr ⟨h2k, by omega⟩
  have hlam : y.1.2.1.parts = Multiset.replicate y.1.1.1 1 := by
    rw [partition_eq_ones_of_le_one y.2.1 y.1.2.1, onesPartition_parts]
  obtain ⟨hx1, _, hx22⟩ := hx_spec
  by_cases hw0 : y.1.1.1 = 1
  · rw [ite_eq_left hw0] at hx22
    have hmin : multisetMin x.2.2.2.1 = 2 * lhsParamK y :=
      multisetMin_eq _ (hx22 ▸ h2k_gt1) fun v hv ↦ by
        rw [hx22] at hv
        exact (hlk.2.2.2.2.2.1 v (Multiset.mem_filter.mp hv).1 (Multiset.mem_filter.mp hv).2).1
    have hev : Even (multisetMin x.2.2.2.1) := hmin ▸ ⟨lhsParamK y, by omega⟩
    rw [ite_eq_left hev] at hz_spec; obtain ⟨hz1, hz22⟩ := hz_spec
    have hzlam : z.1.2.1.parts = Multiset.replicate z.1.1.1 1 := by
      rw [partition_eq_ones_of_le_one z.2.1 z.1.2.1, onesPartition_parts]
    apply Subtype.ext; apply partitionPair_ext
    · rw [hz1, hw0]
    · rw [hzlam, hlam, hz1, hw0]
    · calc z.1.2.2.parts = Multiset.replicate (x.1.1.1 - 1) 1 + x.1.2.2.parts := hz22
        _ = Multiset.replicate (lhsParamL y - 1) 1 + gt1 :=
            congrArg₂ (· + ·) (congrArg (fun t ↦ Multiset.replicate (t - 1) 1) hx1) hx22
        _ = y.1.2.2.parts := by rw [← hc1]; exact (multiset_replicate_one_add_gt_one y.1.2.2).symm
  · have hwz : y.1.1.1 = 0 := by have := y.2.1; omega
    rw [ite_eq_right hw0] at hx22
    have hmin : multisetMin x.2.2.2.1 = 2 * lhsParamK y - 1 :=
      multisetMin_eq _ (hx22 ▸ Multiset.mem_cons_self _ _) fun v hv ↦ by
        rw [hx22] at hv; rcases Multiset.mem_cons.mp hv with rfl | h3
        · exact le_rfl
        · have hvf := Multiset.mem_filter.mp (Multiset.mem_of_mem_erase h3)
          have := (hlk.2.2.2.2.2.1 v hvf.1 hvf.2).1; omega
    have hnev : ¬ Even (multisetMin x.2.2.2.1) := by
      rw [hmin]; exact Nat.not_even_iff_odd.mpr ⟨lhsParamK y - 1, by omega⟩
    rw [ite_eq_right hnev] at hz_spec; obtain ⟨hz1, hz22⟩ := hz_spec
    have hzlam : z.1.2.1.parts = Multiset.replicate z.1.1.1 1 := by
      rw [partition_eq_ones_of_le_one z.2.1 z.1.2.1, onesPartition_parts]
    apply Subtype.ext; apply partitionPair_ext
    · rw [hz1, hwz]
    · rw [hzlam, hlam, hz1, hwz]
    · have hrep : Multiset.replicate (x.1.1.1 - 1) 1 = Multiset.replicate (lhsParamL y - 1) 1 :=
        congrArg (fun t ↦ Multiset.replicate (t - 1) 1) hx1
      have htail : (multisetMin x.2.2.2.1 + 1) ::ₘ x.1.2.2.parts.erase (multisetMin x.2.2.2.1) =
          gt1 := by
        rw [hmin, hx22, show 2 * lhsParamK y - 1 + 1 = 2 * lhsParamK y by omega,
          Multiset.erase_cons_head, Multiset.cons_erase h2k_gt1]
      calc z.1.2.2.parts
          = Multiset.replicate (x.1.1.1 - 1) 1 +
              ((multisetMin x.2.2.2.1 + 1) ::ₘ x.1.2.2.parts.erase (multisetMin x.2.2.2.1)) := hz22
        _ = Multiset.replicate (lhsParamL y - 1) 1 + gt1 := congrArg₂ (· + ·) hrep htail
        _ = y.1.2.2.parts := by rw [← hc1]; exact (multiset_replicate_one_add_gt_one y.1.2.2).symm

/-- Unified explicit bijection between restricted RHS pairs and LHS interval-partition pairs. -/
@[nolint defsWithUnderscore]
noncomputable def pairBijectionAux (b : Bool) (n r : ℕ) :
    {p : PartitionPair n // IsRestrictedPair b r p} ≃
      {p : PartitionPair n // IsLhsIntervalPair b r p} :=
  ⟨restrictedToLhs b, lhsToRestricted b, restrictedToLhs_left_inv b, restrictedToLhs_right_inv b⟩

/-- Cardinality evaluation of LHS interval-partition pairs by splitting `λ = ∅` vs `λ = (1)`. -/
theorem card_lhsIntervalPair (b : Bool) (n r : ℕ) :
    (Finset.univ.filter (IsLhsIntervalPair b (n := n) r)).card =
      if 1 ≤ r then
        (Finset.univ.filter fun p : Nat.Partition n ↦
          (∃ l k, IsIntervalWith b l k p) ∧ nonCompulsoryCount p = r - 1).card +
        if 1 ≤ n then
          (Finset.univ.filter fun p : Nat.Partition (n - 1) ↦
            (∃ l k, IsIntervalWith b l k p) ∧ nonCompulsoryCount p = r - 1).card
        else 0
      else 0 := by
  by_cases hr : 1 ≤ r
  · rw [ite_eq_left hr,
      finset_card_filter_add_not (Finset.univ.filter (IsLhsIntervalPair b (n := n) r))
        (fun pair ↦ pair.1.1 = 0)]
    congr 1
    · refine Finset.card_bij'
        (fun pair hpair ↦ ⟨pair.2.2.parts, pair.2.2.parts_pos, by
          have hw0 : pair.1.1 = 0 := (Finset.mem_filter.mp hpair).2
          rw [pair.2.2.parts_sum, hw0, Nat.sub_zero]⟩)
        (fun p _ ↦ ⟨⟨0, Nat.zero_lt_succ n⟩, (onesPartition 0, p)⟩)
        (fun pair hpair ↦ ?_) (fun p hp ↦ ?_) (fun pair hpair ↦ ?_)
        (fun p _ ↦ Nat.Partition.ext rfl)
      · have hp1 := Finset.mem_filter.mp hpair
        obtain ⟨_, ⟨l, k, hlk⟩, hrc⟩ := (Finset.mem_filter.mp hp1.1).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨l, k, hlk⟩, ?_⟩
        rw [nonCompulsoryCount_def, partsGtOneCount_def]
        change (pair.2.2.parts.filter (1 < ·)).card - 1 = r - 1; rw [← partsGtOneCount_def, hrc]
      · obtain ⟨⟨l, k, hlk⟩, hnc⟩ := (Finset.mem_filter.mp hp).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ⟨Nat.zero_le 1, ⟨l, k, hlk⟩, ?_⟩⟩, rfl⟩
        rw [partsGtOneCount_eq_nonCompulsoryCount_add_one hlk.isB2Partition, hnc]; omega
      · have hw0 : pair.1.1 = 0 := (Finset.mem_filter.mp hpair).2
        have hlam : pair.2.1.parts = Multiset.replicate pair.1.1 1 := by
          rw [partition_eq_ones_of_le_one (by omega) pair.2.1, onesPartition_parts]
        exact partitionPair_ext hw0.symm
          (by change Multiset.replicate 0 1 = pair.2.1.parts; rw [hlam, hw0]) rfl
    · by_cases hn : 1 ≤ n
      · rw [ite_eq_left hn]
        refine Finset.card_bij'
          (fun pair hpair ↦ ⟨pair.2.2.parts, pair.2.2.parts_pos, by
            have hp1 := Finset.mem_filter.mp hpair
            have hw1 : pair.1.1 = 1 := by
              have hle := (Finset.mem_filter.mp hp1.1).2.1; have hne := hp1.2; omega
            rw [pair.2.2.parts_sum, hw1]⟩)
          (fun p _ ↦ ⟨⟨1, by omega⟩, (onesPartition 1, p)⟩)
          (fun pair hpair ↦ ?_) (fun p hp ↦ ?_) (fun pair hpair ↦ ?_)
          (fun p _ ↦ Nat.Partition.ext rfl)
        · have hp1 := Finset.mem_filter.mp hpair
          obtain ⟨_, ⟨l, k, hlk⟩, hrc⟩ := (Finset.mem_filter.mp hp1.1).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨l, k, hlk⟩, ?_⟩
          rw [nonCompulsoryCount_def, partsGtOneCount_def]
          change (pair.2.2.parts.filter (1 < ·)).card - 1 = r - 1; rw [← partsGtOneCount_def, hrc]
        · obtain ⟨⟨l, k, hlk⟩, hnc⟩ := (Finset.mem_filter.mp hp).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            ⟨le_rfl, ⟨l, k, hlk⟩, ?_⟩⟩, one_ne_zero⟩
          rw [partsGtOneCount_eq_nonCompulsoryCount_add_one hlk.isB2Partition, hnc]; omega
        · have hp1 := Finset.mem_filter.mp hpair
          have hw1 : pair.1.1 = 1 := by
            have hle := (Finset.mem_filter.mp hp1.1).2.1; have hne := hp1.2; omega
          have hlam : pair.2.1.parts = Multiset.replicate pair.1.1 1 := by
            rw [partition_eq_ones_of_le_one (by omega) pair.2.1, onesPartition_parts]
          exact partitionPair_ext hw1.symm
            (by change Multiset.replicate 1 1 = pair.2.1.parts; rw [hlam, hw1]) rfl
      · rw [ite_eq_right hn, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro pair hpair; have := pair.1.2; have := (Finset.mem_filter.mp hpair).2; omega
  · rw [ite_eq_right hr, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro pair hpair; obtain ⟨_, ⟨l, k, hlk⟩, hrc⟩ := (Finset.mem_filter.mp hpair).2
    have := partsGtOneCount_pos_of_isB2 hlk.isB2Partition; omega

/-- Coefficient extraction for `(1 + q^d) * f` in `ℤ[z]⟦q⟧`. -/
theorem coeff_coeff_one_add_X_pow_mul (d : ℕ) (f : PowerSeries (Polynomial ℤ)) (n r : ℕ) :
    (PowerSeries.coeff n ((1 + PowerSeries.X ^ d) * f)).coeff r =
      (PowerSeries.coeff n f).coeff r +
        if d ≤ n then (PowerSeries.coeff (n - d) f).coeff r else 0 := by
  rw [add_mul, one_mul, map_add, Polynomial.coeff_add, PowerSeries.coeff_X_pow_mul']
  split_ifs <;> simp

/-- Coefficient extraction for `z * f` in `ℤ[z]⟦q⟧`. -/
theorem coeff_coeff_C_X_mul (f : PowerSeries (Polynomial ℤ)) (n r : ℕ) :
    (PowerSeries.coeff n (PowerSeries.C Polynomial.X * f)).coeff r =
      if 1 ≤ r then (PowerSeries.coeff n f).coeff (r - 1) else 0 := by
  rw [PowerSeries.coeff_C_mul]; cases r with | zero => simp | succ r => simp

/-- Geometric-progression clearing identity `(1 - q^d) * ∑_{m ≥ 0} p q^{c + d m} = p q^c`. -/
theorem one_sub_X_pow_mul_geom {d c : ℕ} (hd : 1 ≤ d) (p : Polynomial ℤ) :
    (1 - (PowerSeries.X : PowerSeries (Polynomial ℤ)) ^ d) *
      (PowerSeries.mk fun n ↦ if c ≤ n ∧ n % d = c % d then p else 0) =
    PowerSeries.C p * PowerSeries.X ^ c := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_mk,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  by_cases hn : d ≤ n
  · rw [ite_eq_left hn, PowerSeries.coeff_mk]
    by_cases hcn : n = c
    · subst hcn; have hnot : ¬ (n ≤ n - d ∧ (n - d) % d = n % d) := fun h ↦ by omega
      rw [ite_eq_left rfl, mul_one, ite_eq_left ⟨le_rfl, rfl⟩, ite_eq_right hnot, sub_zero]
    · rw [ite_eq_right hcn, mul_zero]
      have hiff : (c ≤ n ∧ n % d = c % d) ↔ (c ≤ n - d ∧ (n - d) % d = c % d) := by
        have hmod : n % d = (n - d) % d := by
          conv_lhs => rw [show n = (n - d) + d by omega, Nat.add_mod_right]
        rw [hmod]; refine ⟨fun ⟨h1, h2⟩ ↦ ⟨?_, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨by omega, h2⟩⟩
        by_contra hlt
        have hdvd : d ∣ (n - c) := by
          have h1' := Nat.div_add_mod n d; have h2' := Nat.div_add_mod c d
          have heq_m : n % d = c % d := hmod.trans h2
          exact ⟨n / d - c / d, by rw [Nat.mul_sub]; omega⟩
        obtain ⟨t, ht⟩ := hdvd; rcases eq_or_ne t 0 with rfl | ht0
        · simp at ht; omega
        · have : d ≤ d * t := Nat.le_mul_of_pos_right d (Nat.pos_of_ne_zero ht0); omega
      by_cases h1 : c ≤ n - d ∧ (n - d) % d = c % d
      · rw [ite_eq_left (hiff.mpr h1), ite_eq_left h1, sub_self]
      · rw [ite_eq_right (fun hx ↦ h1 (hiff.mp hx)), ite_eq_right h1, sub_zero]
  · rw [ite_eq_right hn, sub_zero]
    by_cases hcn : n = c
    · subst hcn; rw [ite_eq_left rfl, mul_one, ite_eq_left ⟨le_rfl, rfl⟩]
    · rw [ite_eq_right hcn, mul_zero]; refine ite_eq_right fun ⟨_, hmod⟩ ↦ hcn ?_
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod; exact hmod

end Infrastructure

/-! ### Bijective proof of `(1 + q) z 𝒜(z, q) = q F(z, q) - q / (1 - q)` -/

section Section31

/-- Partition-pair predicate for `f(n; r)`: `λ = (1^l)` with `l > 0`, `μ` has parts `≤ 2l - 2`,
distinct odd parts, length `r`, and total weight `n`. -/
@[nolint defsWithUnderscore]
def IsFPair {n : ℕ} (r : ℕ) (pair : PartitionPair n) : Prop :=
  0 < pair.1.1 ∧
  pair.2.1.parts = Multiset.replicate pair.1.1 1 ∧
  pair.2.2.parts.card = r ∧
  (∀ x ∈ pair.2.2.parts, x ≤ 2 * pair.1.1 - 2) ∧
  (∀ x ∈ pair.2.2.parts, Odd x → pair.2.2.parts.count x = 1)

theorem isFPair_def {n r : ℕ} {pair : PartitionPair n} :
    IsFPair r pair ↔
      0 < pair.1.1 ∧ pair.2.1.parts = Multiset.replicate pair.1.1 1 ∧
      pair.2.2.parts.card = r ∧ (∀ x ∈ pair.2.2.parts, x ≤ 2 * pair.1.1 - 2) ∧
      (∀ x ∈ pair.2.2.parts, Odd x → pair.2.2.parts.count x = 1) := by rfl

@[nolint defsWithUnderscore]
instance instDecidableIsFPair {n r : ℕ} {pair : PartitionPair n} : Decidable (IsFPair r pair) :=
  decidable_of_iff' _ isFPair_def

/-- Finset of all partition pairs counted by `f(n; r)`. -/
@[nolint defsWithUnderscore]
noncomputable def fPairFinset (n r : ℕ) : Finset (PartitionPair n) :=
  Finset.univ.filter (IsFPair r)

theorem fPairFinset_def (n r : ℕ) : fPairFinset n r = Finset.univ.filter (IsFPair r) := by rfl

@[simp] theorem mem_fPairFinset {n r : ℕ} {pair : PartitionPair n} :
    pair ∈ fPairFinset n r ↔ IsFPair r pair := by simp [fPairFinset_def]

/-- The partition-pair count `f(n; r)`. -/
@[nolint defsWithUnderscore]
noncomputable def fPairCount (n r : ℕ) : ℕ := (fPairFinset n r).card

theorem fPairCount_def (n r : ℕ) : fPairCount n r = (fPairFinset n r).card := by rfl

/-- Finset of `f(n; r)`-pairs with nonempty second partition `μ ≠ ∅`. -/
@[nolint defsWithUnderscore]
noncomputable def fPairNonemptyFinset (n r : ℕ) : Finset (PartitionPair n) :=
  (fPairFinset n r).filter fun pair ↦ pair.2.2.parts ≠ 0

theorem fPairNonemptyFinset_def (n r : ℕ) :
    fPairNonemptyFinset n r = (fPairFinset n r).filter fun pair ↦ pair.2.2.parts ≠ 0 := by rfl

@[simp] theorem mem_fPairNonemptyFinset {n r : ℕ} {pair : PartitionPair n} :
    pair ∈ fPairNonemptyFinset n r ↔ IsFPair r pair ∧ pair.2.2.parts ≠ 0 := by
  simp [fPairNonemptyFinset_def]

/-- LHS partition-pair predicate for `(1 + q) z 𝒜(z, q)`: `λ ∈ {∅, (1)}`, `μ` is an `a₂`-partition
with `r` parts strictly greater than `1`, and total weight `n`. -/
@[nolint defsWithUnderscore]
def IsALhsPair {n : ℕ} (r : ℕ) (pair : PartitionPair n) : Prop :=
  pair.1.1 ≤ 1 ∧ IsA2Partition pair.2.2 ∧ partsGtOneCount pair.2.2 = r

theorem isALhsPair_def {n r : ℕ} {pair : PartitionPair n} :
    IsALhsPair r pair ↔ pair.1.1 ≤ 1 ∧ IsA2Partition pair.2.2 ∧ partsGtOneCount pair.2.2 = r := by
  rfl

@[nolint defsWithUnderscore]
instance instDecidableIsALhsPair {n r : ℕ} {pair : PartitionPair n} :
    Decidable (IsALhsPair r pair) :=
  decidable_of_iff' _ isALhsPair_def

/-- Finset of LHS partition pairs for `(1 + q) z 𝒜(z, q)`. -/
@[nolint defsWithUnderscore]
noncomputable def aLhsPairFinset (n r : ℕ) : Finset (PartitionPair n) :=
  Finset.univ.filter (IsALhsPair r)

theorem aLhsPairFinset_def (n r : ℕ) :
    aLhsPairFinset n r = Finset.univ.filter (IsALhsPair r) := by rfl

@[simp] theorem mem_aLhsPairFinset {n r : ℕ} {pair : PartitionPair n} :
    pair ∈ aLhsPairFinset n r ↔ IsALhsPair r pair := by simp [aLhsPairFinset_def]

/-- Explicit bijection between nonempty `f(n; r)`-pairs and LHS `(1 + q) z 𝒜(z, q)` pairs. -/
@[nolint defsWithUnderscore]
noncomputable def bijection_zA_closed_rewrite (n r : ℕ) :
    fPairNonemptyFinset n r ≃ aLhsPairFinset n r :=
  let e1 : fPairNonemptyFinset n r ≃ {p : PartitionPair n // IsRestrictedPair false r p} :=
    Equiv.subtypeEquivRight fun pair ↦ by
      simp only [mem_fPairNonemptyFinset, IsFPair, IsRestrictedPair, Bool.false_eq_true,
        ↓reduceIte, IsEmpty.forall_iff, and_true]
      refine ⟨fun ⟨⟨_, h1, h2, h3, h4⟩, hne⟩ ↦ ⟨h1, h2, hne, h3, h4⟩,
        fun ⟨h1, h2, hne, h3, h4⟩ ↦ ⟨⟨?_, h1, h2, h3, h4⟩, hne⟩⟩
      obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
      have := pair.2.2.parts_pos hx; have := h3 x hx; omega
  let e2 : {p : PartitionPair n // IsLhsIntervalPair false r p} ≃ aLhsPairFinset n r :=
    Equiv.subtypeEquivRight fun pair ↦ by
      simp [IsLhsIntervalPair, IsALhsPair, isA2Partition_def, isA2PartitionWith_iff_isIntervalWith]
  e1.trans ((pairBijectionAux false n r).trans e2)

/-- Empty-`μ` evaluation of `f(n; 0)`: `f(n; 0) = 1` for `n ≥ 1`, and `f(0; 0) = 0`. -/
theorem fPairCount_zero (n : ℕ) : fPairCount n 0 = if 1 ≤ n then 1 else 0 := by
  by_cases hn : 1 ≤ n
  · rw [ite_eq_left hn, fPairCount_def]
    let p0 : PartitionPair n := ⟨⟨n, Nat.lt_succ_self n⟩, (onesPartition n, onesPartition (n - n))⟩
    have hsing : fPairFinset n 0 = {p0} := by
      ext pair; simp only [mem_fPairFinset, Finset.mem_singleton, IsFPair]
      constructor
      · rintro ⟨_, h1, hc, _, _⟩
        have hmu0 : pair.2.2.parts = 0 := Multiset.card_eq_zero.mp hc
        have hln : pair.1.1 = n := by
          have hs := pair.2.2.parts_sum; rw [hmu0] at hs; simp at hs; omega
        exact partitionPair_ext hln
          (by change pair.2.1.parts = Multiset.replicate n 1; rw [h1, hln])
          (by change pair.2.2.parts = Multiset.replicate (n - n) 1; simp [hmu0])
      · rintro rfl
        refine ⟨by dsimp [p0]; omega, rfl, by simp [p0], ?_, ?_⟩
        · intro x hx; simp [p0] at hx
        · intro x hx _; simp [p0] at hx
    simp [hsing]
  · rw [ite_eq_right hn, fPairCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro pair hp; have h1 := (mem_fPairFinset.mp hp).1; have h2 := pair.1.2; omega

/-- Coefficient identity deduced from `bijection_zA_closed_rewrite` for `r ≥ 1`. -/
theorem fPairNonempty_card_eq (n r : ℕ) (hr : 1 ≤ r) :
    fPairCount n r = a2Refined n (r - 1) + if 1 ≤ n then a2Refined (n - 1) (r - 1) else 0 := by
  have heq : fPairFinset n r = fPairNonemptyFinset n r := by
    ext pair; simp only [mem_fPairFinset, mem_fPairNonemptyFinset]
    exact ⟨fun hp ↦ ⟨hp, Multiset.card_pos.mp (by rw [hp.2.2.1]; omega)⟩, fun hp ↦ hp.1⟩
  have hbij : (fPairNonemptyFinset n r).card = (aLhsPairFinset n r).card := by
    simpa only [Fintype.card_coe] using Fintype.card_congr (bijection_zA_closed_rewrite n r)
  rw [fPairCount_def, heq, hbij]
  have h1 : aLhsPairFinset n r = Finset.univ.filter (IsLhsIntervalPair false (n := n) r) := by
    ext p; simp [aLhsPairFinset_def, IsALhsPair, IsLhsIntervalPair, isA2Partition_def,
      isA2PartitionWith_iff_isIntervalWith]
  rw [h1, card_lhsIntervalPair false n r, ite_eq_left hr]
  have ha1 : (Finset.univ.filter fun p : Nat.Partition n ↦
      (∃ l k, IsIntervalWith false l k p) ∧ nonCompulsoryCount p = r - 1).card =
      a2Refined n (r - 1) := by
    rw [a2Refined_def, a2RefinedFinset_def]
    exact congrArg Finset.card
      (by ext p; simp [isA2Partition_def, isA2PartitionWith_iff_isIntervalWith])
  rw [ha1]; by_cases hn : 1 ≤ n
  · rw [ite_eq_left hn, ite_eq_left hn, a2Refined_def (n - 1) (r - 1),
      a2RefinedFinset_def (n - 1) (r - 1)]
    exact congrArg (a2Refined n (r - 1) + Finset.card ·) (by
      ext p; simp [isA2Partition_def, isA2PartitionWith_iff_isIntervalWith])
  · rw [ite_eq_right hn, ite_eq_right hn]

private theorem fPairCount_eq_zero_of_le {n r : ℕ} (h : n ≤ r) : fPairCount n r = 0 := by
  rw [fPairCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro pair hp; obtain ⟨hl, _, hc, _, _⟩ := mem_fPairFinset.mp hp
  have := multiset_card_le_sum pair.2.2; omega

/-- Bivariate generating function `∑_{n, r ≥ 0} f(n; r) z^r q^n` in `ℤ[z]⟦q⟧`. -/
@[nolint defsWithUnderscore]
noncomputable def fPairSeries : PowerSeries (Polynomial ℤ) :=
  PowerSeries.mk fun n ↦ ∑ r ∈ Finset.range n, Polynomial.monomial r (fPairCount n r : ℤ)

theorem fPairSeries_def : fPairSeries =
    PowerSeries.mk fun n ↦
      ∑ r ∈ Finset.range n, Polynomial.monomial r (fPairCount n r : ℤ) := by rfl

@[simp] theorem coeff_coeff_fPairSeries (n r : ℕ) :
    (PowerSeries.coeff n fPairSeries).coeff r = (fPairCount n r : ℤ) := by
  rw [fPairSeries_def, PowerSeries.coeff_mk, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
  by_cases hr : r < n
  · rw [Finset.sum_eq_single r (fun j _ hj ↦ by simp [hj])
      (fun hm ↦ absurd (Finset.mem_range.mpr hr) hm), Finsupp.single_eq_same]
  · rw [fPairCount_eq_zero_of_le (by omega), Nat.cast_zero]
    exact Finset.sum_eq_zero fun j hj ↦ by
      have hj' := Finset.mem_range.mp hj; simp [show j ≠ r by omega]

/-- Slice of `fPairSeries` with fixed `λ = (1^l)` (`l ≥ 1`). -/
@[nolint defsWithUnderscore]
noncomputable def fPairSliceSeries (l : ℕ) : PowerSeries (Polynomial ℤ) :=
  PowerSeries.mk fun n ↦
    ∑ r ∈ Finset.range n, Polynomial.monomial r
      (((fPairFinset n r).filter fun pair ↦ pair.1.1 = l).card : ℤ)

theorem fPairSliceSeries_def (l : ℕ) : fPairSliceSeries l =
    PowerSeries.mk fun n ↦ ∑ r ∈ Finset.range n, Polynomial.monomial r
      (((fPairFinset n r).filter fun pair ↦ pair.1.1 = l).card : ℤ) := by rfl

private theorem fPairSliceSeries_eq_X_pow_mul_bounded {l : ℕ} (hl : 1 ≤ l) :
    fPairSliceSeries l = PowerSeries.X ^ l * boundedSeries (l - 1) (l - 1) := by
  ext n r; rw [PowerSeries.coeff_X_pow_mul', fPairSliceSeries_def, PowerSeries.coeff_mk,
    ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
  have hcard : ∀ n' r', ((fPairFinset n' r').filter fun pair ↦ pair.1.1 = l).card =
      if l ≤ n' then (boundedFinset (l - 1) (l - 1) (n' - l) r').card else 0 := fun n' r' ↦ by
    by_cases hle : l ≤ n'
    · rw [ite_eq_left hle]
      refine Finset.card_bij'
        (fun pair hp ↦ ⟨pair.2.2.parts, pair.2.2.parts_pos, by
          rw [pair.2.2.parts_sum, (Finset.mem_filter.mp hp).2]⟩)
        (fun q _ ↦ ⟨⟨l, by omega⟩, (onesPartition l, q)⟩)
        (fun pair hp ↦ ?_) (fun q hq ↦ ?_) (fun pair hp ↦ ?_) (fun q _ ↦ Nat.Partition.ext rfl)
      · obtain ⟨hfp, _⟩ := Finset.mem_filter.mp hp
        obtain ⟨_, _, hc, hbd, hodd⟩ := mem_fPairFinset.mp hfp
        refine mem_boundedFinset.mpr ⟨⟨fun x hx _ ↦ ?_, fun x hx hxo ↦ ?_⟩, hc⟩
        · have := hbd x hx; omega
        · have := hbd x hx; obtain ⟨t, rfl⟩ := hxo; exact ⟨by omega, hodd _ hx ⟨t, rfl⟩⟩
      · obtain ⟨⟨he, ho⟩, hc⟩ := mem_boundedFinset.mp hq
        refine Finset.mem_filter.mpr ⟨mem_fPairFinset.mpr ⟨by dsimp; omega, rfl, hc,
          fun x hx ↦ ?_, fun x hx hxo ↦ (ho x hx hxo).2⟩, rfl⟩
        dsimp only; rcases Nat.even_or_odd x with hxe | hxo
        · have := he x hx hxe; omega
        · have := (ho x hx hxo).1; omega
      · obtain ⟨hfp, hpl⟩ := Finset.mem_filter.mp hp
        exact partitionPair_ext hpl.symm
          (by change Multiset.replicate l 1 = pair.2.1.parts
              rw [(mem_fPairFinset.mp hfp).2.1, hpl]) rfl
    · rw [ite_eq_right hle, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro pair hp; have := (Finset.mem_filter.mp hp).2; have := pair.1.2; omega
  by_cases hle : l ≤ n
  · rw [ite_eq_left hle, coeff_coeff_boundedSeries]
    by_cases hr : r < n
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

/-- Formal cleared-denominator `q`-Pochhammer identity for the `l`-th slice of `fPairSeries`. -/
theorem fPairSliceSeries_mul_qPochhammer {l : ℕ} (hl : 1 ≤ l) :
    fPairSliceSeries l *
      TauCeti.qPochhammer (PowerSeries.C Polynomial.X * PowerSeries.X ^ 2)
        (PowerSeries.X ^ 2) (l - 1) =
    PowerSeries.X ^ l *
      TauCeti.qPochhammer (-PowerSeries.C Polynomial.X * PowerSeries.X)
        (PowerSeries.X ^ 2) (l - 1) := by
  rw [fPairSliceSeries_eq_X_pow_mul_bounded hl, mul_assoc, boundedSeries_mul_qPochhammer]

/-- The `l`-th summand `((-z q; q^2)_l / (z q^2; q^2)_l) q^{l+1}` of `q F(z, q)` in `ℤ[z]⟦q⟧`. -/
@[nolint defsWithUnderscore]
noncomputable def qFTerm (l : ℕ) : PowerSeries (Polynomial ℤ) :=
  PowerSeries.X ^ (l + 1) *
    TauCeti.qPochhammer (-PowerSeries.C Polynomial.X * PowerSeries.X) (PowerSeries.X ^ 2) l *
    ∏ j ∈ Finset.range l, geomSeriesPow (Polynomial.X : Polynomial ℤ) (2 * (j + 1))

theorem qFTerm_def (l : ℕ) : qFTerm l =
    PowerSeries.X ^ (l + 1) *
      TauCeti.qPochhammer (-PowerSeries.C Polynomial.X * PowerSeries.X) (PowerSeries.X ^ 2) l *
      ∏ j ∈ Finset.range l, geomSeriesPow (Polynomial.X : Polynomial ℤ) (2 * (j + 1)) := by rfl

theorem qFTerm_mul_qPochhammer (l : ℕ) :
    qFTerm l *
      TauCeti.qPochhammer (PowerSeries.C Polynomial.X * PowerSeries.X ^ 2) (PowerSeries.X ^ 2) l =
    PowerSeries.X ^ (l + 1) *
      TauCeti.qPochhammer (-PowerSeries.C Polynomial.X * PowerSeries.X) (PowerSeries.X ^ 2) l := by
  rw [qFTerm_def, mul_assoc, prod_geomSeriesPow_mul_qPochhammer, mul_one]

/-- Formal bivariate series `q F(z, q) = ∑_{l ≥ 0} ((-z q; q^2)_l / (z q^2; q^2)_l) q^{l+1}`. -/
@[nolint defsWithUnderscore]
noncomputable def qFSeries : PowerSeries (Polynomial ℤ) :=
  PowerSeries.mk fun n ↦ ∑ l ∈ Finset.range n, PowerSeries.coeff n (qFTerm l)

theorem qFSeries_def : qFSeries =
    PowerSeries.mk fun n ↦ ∑ l ∈ Finset.range n, PowerSeries.coeff n (qFTerm l) := by rfl

/-- Generating-function identity matching `∑ f(n; r) z^r q^n = q F(z, q)` in `ℤ[z]⟦q⟧`. -/
theorem fPair_gf_eq_qF : fPairSeries = qFSeries := by
  ext n r; rw [coeff_coeff_fPairSeries, qFSeries_def, PowerSeries.coeff_mk,
    ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply]
  have hfib : fPairCount n r =
      ∑ l ∈ Finset.range n, ((fPairFinset n r).filter fun pair ↦ pair.1.1 = l + 1).card := by
    rw [fPairCount_def]
    have hmap : ∀ pair ∈ fPairFinset n r, pair.1.1 - 1 ∈ Finset.range n := fun pair hp ↦
      Finset.mem_range.mpr (by have := (mem_fPairFinset.mp hp).1; have := pair.1.2; omega)
    rw [Finset.card_eq_sum_card_fiberwise (f := fun pair : PartitionPair n ↦ pair.1.1 - 1) hmap]
    refine Finset.sum_congr rfl fun l _ ↦ congrArg Finset.card (by
      ext pair; simp only [Finset.mem_filter, mem_fPairFinset]
      exact ⟨fun ⟨hp, he⟩ ↦ ⟨hp, by have := hp.1; omega⟩, fun ⟨hp, he⟩ ↦ ⟨hp, by omega⟩⟩)
  rw [hfib, Nat.cast_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hslice : qFTerm l = fPairSliceSeries (l + 1) := by
    rw [fPairSliceSeries_eq_X_pow_mul_bounded (by omega : 1 ≤ l + 1),
      show l + 1 - 1 = l by omega, boundedSeries_eq_prod, qFTerm_def, mul_assoc]
  rw [hslice, fPairSliceSeries_def, PowerSeries.coeff_mk, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
  by_cases hr : r < n
  · rw [Finset.sum_eq_single r (fun j _ hj ↦ by simp [hj])
      (fun hm ↦ absurd (Finset.mem_range.mpr hr) hm), Finsupp.single_eq_same]
  · have hzero : ((fPairFinset n r).filter fun pair ↦ pair.1.1 = l + 1).card = 0 := by
      have hsub := Finset.card_le_card
        (Finset.filter_subset (fun pair : PartitionPair n ↦ pair.1.1 = l + 1) (fPairFinset n r))
      have hz := fPairCount_eq_zero_of_le (n := n) (r := r) (by omega)
      rw [fPairCount_def] at hz; omega
    rw [hzero, Nat.cast_zero]
    exact (Finset.sum_eq_zero fun j hj ↦ by
      have hj' := Finset.mem_range.mp hj; simp [show j ≠ r by omega]).symm

/-- Formal cleared-denominator power series identity for `(1 + q) z 𝒜(z, q)`:
`(1 - q) (1 + q) z 𝒜(z, q) = (1 - q) (q F(z, q)) - q`. -/
theorem zA_closed_rewrite_formal :
    (1 - PowerSeries.X) * ((1 + PowerSeries.X) * PowerSeries.C Polynomial.X * calA) =
      (1 - PowerSeries.X) * qFSeries - PowerSeries.X := by
  rw [← fPair_gf_eq_qF]
  let g0 : PowerSeries (Polynomial ℤ) :=
    PowerSeries.mk fun n ↦ if 1 ≤ n ∧ n % 1 = 1 % 1 then 1 else 0
  have hg0 : (1 - PowerSeries.X) * g0 = PowerSeries.X := by
    simpa only [pow_one, map_one, one_mul] using one_sub_X_pow_mul_geom (d := 1) (c := 1) le_rfl 1
  have hmain : fPairSeries = (1 + PowerSeries.X) * PowerSeries.C Polynomial.X * calA + g0 := by
    ext n r
    rw [coeff_coeff_fPairSeries, map_add, Polynomial.coeff_add, mul_assoc,
      show (1 + PowerSeries.X : PowerSeries (Polynomial ℤ)) = 1 + PowerSeries.X ^ 1 by
        rw [pow_one],
      coeff_coeff_one_add_X_pow_mul 1, coeff_coeff_C_X_mul, coeff_coeff_C_X_mul]
    simp only [g0, PowerSeries.coeff_mk, Nat.mod_one, and_true]
    rcases eq_or_ne r 0 with rfl | hr0
    · rw [fPairCount_zero]; by_cases hn : 1 ≤ n
      · rw [ite_eq_left hn, ite_eq_left hn, ite_eq_left hn]; simp
      · rw [ite_eq_right hn, ite_eq_right hn, ite_eq_right hn]; simp
    · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
      rw [fPairNonempty_card_eq n r hr1, ite_eq_left hr1, coeff_coeff_calA]
      by_cases hn : 1 ≤ n
      · rw [ite_eq_left hn, ite_eq_left hn, ite_eq_left hn, ite_eq_left hr1, coeff_coeff_calA,
          Polynomial.coeff_one, ite_eq_right hr0, add_zero]; push_cast; rfl
      · rw [ite_eq_right hn, ite_eq_right hn, ite_eq_right hn, Polynomial.coeff_zero, add_zero,
          add_zero, add_zero]
  rw [hmain, mul_add, hg0, add_sub_cancel_right]

end Section31

end Papers.arxiv_2606_11011
