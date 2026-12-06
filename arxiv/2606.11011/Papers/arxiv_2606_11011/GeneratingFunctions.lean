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
# Interval-Restricted Weighted Partitions: Generating Functions

Combinatorial slice bijections, formal cleared-denominator `q`-Pochhammer identities, and
convergent analytic bivariate generating-function identities for `arXiv:2606.11011`.

## Main declarations

* **Slice decompositions and bijections**: `oddLenOf`, `a2Refined_eq_sum_slices`,
  `b2Refined_eq_sum_slices`, `a2SliceEquiv`, `b2SliceEquiv`, `sliceSeriesA`, `sliceSeriesB`,
  `coeff_calA_eq_sum_slices`, `coeff_calB_eq_sum_slices`, `sliceSeriesA_mul_qPochhammer`,
  `sliceSeriesB_mul_qPochhammer`.
* **Analytic `q`-series evaluations**: `calAEval`, `calBEval`, `qPochhammer_denom_ne_zero`,
  `summable_norm_calAEval`, `summable_calAEval`, `summable_norm_calBEval`, `summable_calBEval`,
  `calAEval_eq_tsum`, `calBEval_eq_tsum`, `calAEval_one`, `calBEval_one`, `calAEval_neg_one`,
  `calBEval_neg_one`, `powerSeries_int_eq_of_tsum_eq`.

## Source correspondence

* Section 1 (Eqs. (1.3) and (1.5) of arXiv:2606.11011):
  `calAEval`, `calBEval`, `calAEval_eq_tsum`, `calBEval_eq_tsum`, `calAEval_one`, `calBEval_one`,
  `calAEval_neg_one`, `calBEval_neg_one`.
* Section 3 (of arXiv:2606.11011): `a2SliceEquiv`, `b2SliceEquiv`,
  `sliceSeriesA_mul_qPochhammer`, `sliceSeriesB_mul_qPochhammer`.

-/

public section

namespace Papers.arxiv_2606_11011

open Finset

section SliceBijections

/-- Number of optional odd part slots for parameters `(l, k)`. -/
@[expose, nolint defsWithUnderscore]
def oddLenOf (hasTopOdd : Bool) (l k : ℕ) : ℕ := if hasTopOdd then l - k else l - k - 1
theorem oddLenOf_def (hasTopOdd : Bool) (l k : ℕ) :
    oddLenOf hasTopOdd l k = if hasTopOdd then l - k else l - k - 1 := rfl
@[simp] theorem oddLenOf_false (l k : ℕ) : oddLenOf false l k = l - k - 1 := rfl
@[simp] theorem oddLenOf_true (l k : ℕ) : oddLenOf true l k = l - k := rfl

private def optEvenWeight (k : ℕ) {m : ℕ} (e : Fin m → ℕ) : ℕ := ∑ j, e j * (2 * (k + j.1))
private def optOddWeight (k : ℕ) {m : ℕ} (o : Fin m → Bool) : ℕ :=
  ∑ j : Fin m, if o j then 2 * (k + j.1) + 1 else 0
private def optCount {m₁ m₂ : ℕ} (e : Fin m₁ → ℕ) (o : Fin m₂ → Bool) : ℕ :=
  (∑ j : Fin m₁, e j) + (∑ j : Fin m₂, if o j then 1 else 0)
private lemma sfi0 {m : ℕ} (P : Fin m → Prop) [DecidablePred P] (g : Fin m → ℕ) (h : ∀ j, ¬P j) :
    (∑ j : Fin m, if P j then g j else 0) = 0 := Finset.sum_eq_zero fun j _ ↦ ite_eq_right (h j)
private lemma sfi1 {m : ℕ} (P : Fin m → Prop) [DecidablePred P] (j₀ : Fin m) (g : Fin m → ℕ)
    (h₀ : P j₀) (h : ∀ j, P j → j = j₀) : (∑ j : Fin m, if P j then g j else 0) = g j₀ :=
  (Finset.sum_eq_single j₀ (fun j _ hj ↦ ite_eq_right fun hp ↦ hj (h j hp))
    (fun hm ↦ absurd (Finset.mem_univ j₀) hm)).trans (ite_eq_left h₀)

private theorem intervalRefined_eq_sum_slices (b : Bool) (n r : ℕ) :
    (Finset.univ.filter fun p : Nat.Partition n ↦ (∃ l k, IsIntervalWith b l k p) ∧
      nonCompulsoryCount p = r).card = ∑ l ∈ Finset.Icc 2 n, ∑ k ∈ Finset.Icc 1 (l - 1),
        (Finset.univ.filter fun p : Nat.Partition n ↦ IsIntervalWith b l k p ∧
          nonCompulsoryCount p = r).card := by
  have heq : (Finset.univ.filter fun p : Nat.Partition n ↦ (∃ l k, IsIntervalWith b l k p) ∧
        nonCompulsoryCount p = r) = ((Finset.Icc 2 n).sigma fun l ↦ Finset.Icc 1 (l - 1)).biUnion
        fun lk ↦ Finset.univ.filter fun p : Nat.Partition n ↦
          IsIntervalWith b lk.1 lk.2 p ∧ nonCompulsoryCount p = r := by
    ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_sigma, Finset.mem_Icc, Sigma.exists]
    refine ⟨fun ⟨⟨l, k, hlk⟩, hr⟩ ↦ ?_, fun ⟨l, k, _, hlk, hr⟩ ↦ ⟨⟨l, k, hlk⟩, hr⟩⟩
    have hb := isIntervalWith_bounds hlk; simp only [Finset.mem_Icc] at hb
    exact ⟨l, k, ⟨hb.1, hb.2⟩, hlk, hr⟩
  have hdisj : Set.PairwiseDisjoint (↑((Finset.Icc 2 n).sigma fun l ↦ Finset.Icc 1 (l - 1)) :
        Set ((_ : ℕ) × ℕ)) fun lk ↦ Finset.univ.filter fun p : Nat.Partition n ↦
        IsIntervalWith b lk.1 lk.2 p ∧ nonCompulsoryCount p = r := by
    rintro ⟨l₁, k₁⟩ _ ⟨l₂, k₂⟩ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro p hp₁ hp₂; have hu := isIntervalWith_unique_params (Finset.mem_filter.mp hp₁).2.1
      (Finset.mem_filter.mp hp₂).2.1; exact hne (by cases hu.1; cases hu.2; rfl)
  rw [heq, Finset.card_biUnion hdisj, Finset.sum_sigma]
private theorem refined_eq_sum_slices_aux (b : Bool) (n r : ℕ) (S : Finset (Nat.Partition n))
    (F : ℕ → ℕ → Finset (Nat.Partition n)) (hS : S = Finset.univ.filter fun p : Nat.Partition n ↦
      (∃ l k, IsIntervalWith b l k p) ∧ nonCompulsoryCount p = r) (hF : ∀ l k, F l k =
        Finset.univ.filter fun p : Nat.Partition n ↦ IsIntervalWith b l k p ∧
          nonCompulsoryCount p = r) :
    S.card = ∑ l ∈ Finset.Icc 2 n, ∑ k ∈ Finset.Icc 1 (l - 1), (F l k).card := by
  rw [hS, intervalRefined_eq_sum_slices b n r]
  exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by rw [hF l k]

/-- Slice decomposition of `a₂(n; r)` over parameter pairs `l ∈ [2, n]` and `k ∈ [1, l - 1]`. -/
theorem a2Refined_eq_sum_slices (n r : ℕ) : a2Refined n r =
    ∑ l ∈ Finset.Icc 2 n, ∑ k ∈ Finset.Icc 1 (l - 1), (a2SliceFinset n r l k).card := by
  rw [a2Refined_def]
  exact refined_eq_sum_slices_aux false n r (a2RefinedFinset n r) (a2SliceFinset n r)
    (by ext p; simp [a2RefinedFinset_def, isA2Partition_def, isA2PartitionWith_iff_isIntervalWith])
    (fun l k ↦ by ext p; simp [a2SliceFinset_def, isA2PartitionWith_iff_isIntervalWith])

/-- Slice decomposition of `b₂(n; r)` over parameter pairs `l ∈ [2, n]` and `k ∈ [1, l - 1]`. -/
theorem b2Refined_eq_sum_slices (n r : ℕ) : b2Refined n r =
    ∑ l ∈ Finset.Icc 2 n, ∑ k ∈ Finset.Icc 1 (l - 1), (b2SliceFinset n r l k).card := by
  rw [b2Refined_def]
  exact refined_eq_sum_slices_aux true n r (b2RefinedFinset n r) (b2SliceFinset n r)
    (by ext p; simp [b2RefinedFinset_def, isB2Partition_def, isB2PartitionWith_iff_isIntervalWith])
    (fun l k ↦ by ext p; simp [b2SliceFinset_def, isB2PartitionWith_iff_isIntervalWith])

private theorem multiset_map_sum {ι α : Type*} (s : Finset ι) (f : ι → Multiset ℕ)
    (g : Multiset ℕ → α) [AddCommMonoid α] (hg0 : g 0 = 0)
    (hga : ∀ x y, g (x + y) = g x + g y) : g (∑ i ∈ s, f i) = ∑ i ∈ s, g (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hg0]
  | insert a s ha ih => rw [Finset.sum_insert ha, hga, ih, Finset.sum_insert ha]
private noncomputable def buildParts (b : Bool) (l k : ℕ) (e : Fin (l - k) → ℕ)
    (o : Fin (oddLenOf b l k) → Bool) : Multiset ℕ :=
  Multiset.replicate (l - 1) 1 + {2 * k} + (∑ j : Fin (l - k), Multiset.replicate (e j)
    (2 * (k + j.1))) + (∑ j : Fin (oddLenOf b l k), if o j then {2 * (k + j.1) + 1} else 0)
private theorem buildParts_sum (b : Bool) (l k : ℕ) (e : Fin (l - k) → ℕ)
    (o : Fin (oddLenOf b l k) → Bool) :
    (buildParts b l k e o).sum = (l - 1) + 2 * k + optEvenWeight k e + optOddWeight k o := by
  have h1 := multiset_map_sum Finset.univ (fun j : Fin (l - k) ↦ Multiset.replicate (e j)
    (2 * (k + j.1))) Multiset.sum rfl Multiset.sum_add
  have h2 := multiset_map_sum Finset.univ (fun j : Fin (oddLenOf b l k) ↦ if o j then
    ({2 * (k + j.1) + 1} : Multiset ℕ) else 0) Multiset.sum rfl Multiset.sum_add
  simp only [buildParts, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one,
    Multiset.sum_singleton, h1, h2, optEvenWeight, optOddWeight]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ by cases o j <;> simp
private theorem buildParts_pos {b : Bool} {l k : ℕ} (hk1 : 1 ≤ k) (e : Fin (l - k) → ℕ)
    (o : Fin (oddLenOf b l k) → Bool) {m : ℕ} (hm : m ∈ buildParts b l k e o) : 0 < m := by
  simp only [buildParts, Multiset.mem_add, Multiset.mem_replicate, Multiset.mem_singleton] at hm
  rcases hm with ((⟨_, rfl⟩ | rfl) | hm) | hm
  · exact Nat.zero_lt_one
  · omega
  · obtain ⟨_, _, hj⟩ := (Multiset.mem_sum (s := Finset.univ)).mp hm
    obtain ⟨_, rfl⟩ := Multiset.mem_replicate.mp hj; omega
  · obtain ⟨j, _, hj⟩ := (Multiset.mem_sum (s := Finset.univ)).mp hm
    cases ho : o j <;> simp only [ho, Bool.false_eq_true, ↓reduceIte, Multiset.mem_singleton,
      Multiset.notMem_zero] at hj; omega
private theorem buildParts_count (b : Bool) (l k : ℕ) (e : Fin (l - k) → ℕ)
    (o : Fin (oddLenOf b l k) → Bool) (m : ℕ) : (buildParts b l k e o).count m =
      (if m = 1 then l - 1 else 0) + (if m = 2 * k then 1 else 0) + (∑ j : Fin (l - k),
        if m = 2 * (k + j.1) then e j else 0) + (∑ j : Fin (oddLenOf b l k),
          if m = 2 * (k + j.1) + 1 ∧ o j then 1 else 0) := by
  have h1 := multiset_map_sum Finset.univ (fun j : Fin (l - k) ↦ Multiset.replicate (e j)
    (2 * (k + j.1))) (Multiset.count m) rfl (fun _ _ ↦ Multiset.count_add _ _ _)
  have h2 := multiset_map_sum Finset.univ (fun j : Fin (oddLenOf b l k) ↦ if o j then
    ({2 * (k + j.1) + 1} : Multiset ℕ) else 0) (Multiset.count m) rfl
    (fun _ _ ↦ Multiset.count_add _ _ _)
  simp only [buildParts, Multiset.count_add, Multiset.count_replicate,
    Multiset.count_singleton, h1, h2]
  rw [show (if 1 = m then l - 1 else 0) = if m = 1 then l - 1 else 0 from if_congr eq_comm rfl rfl,
    show (∑ i : Fin (l - k), if 2 * (k + i.1) = m then e i else 0) = ∑ j : Fin (l - k),
      if m = 2 * (k + j.1) then e j else 0 from Finset.sum_congr rfl fun j _ ↦
        if_congr eq_comm rfl rfl, show (∑ i : Fin (oddLenOf b l k), Multiset.count m
      (if o i = true then {2 * (k + i.1) + 1} else 0)) = ∑ j : Fin (oddLenOf b l k),
      if m = 2 * (k + j.1) + 1 ∧ o j = true then 1 else 0 from Finset.sum_congr rfl fun j _ ↦ by
        by_cases hm : m = 2 * (k + j.1) + 1 <;> cases ho : o j <;> simp [hm, Ne.symm]]
private theorem buildParts_gt_one_card {b : Bool} {l k : ℕ} (hk1 : 1 ≤ k)
    (e : Fin (l - k) → ℕ) (o : Fin (oddLenOf b l k) → Bool) :
    ((buildParts b l k e o).filter (1 < ·)).card = 1 + optCount e o := by
  have h1 : (Multiset.replicate (l - 1) 1).filter (1 < ·) = 0 := by
    rw [Multiset.filter_eq_nil]; intro x hx; rw [(Multiset.mem_replicate.mp hx).2]; decide
  have h2k : ({2 * k} : Multiset ℕ).filter (1 < ·) = {2 * k} :=
    Multiset.filter_eq_self.mpr fun x hx ↦ by rw [Multiset.mem_singleton.mp hx]; omega
  have he : (∑ j : Fin (l - k), Multiset.replicate (e j) (2 * (k + j.1))).filter (1 < ·) =
      ∑ j : Fin (l - k), Multiset.replicate (e j) (2 * (k + j.1)) := by
    rw [multiset_map_sum Finset.univ _ (Multiset.filter (1 < ·)) rfl (Multiset.filter_add (1 < ·))]
    exact Finset.sum_congr rfl fun j _ ↦ Multiset.filter_eq_self.mpr fun x hx ↦ by
      rw [(Multiset.mem_replicate.mp hx).2]; omega
  have ho : (∑ j : Fin (oddLenOf b l k), if o j then ({2 * (k + j.1) + 1} : Multiset ℕ)
      else 0).filter (1 < ·) = ∑ j : Fin (oddLenOf b l k),
        if o j then {2 * (k + j.1) + 1} else 0 := by
    rw [multiset_map_sum Finset.univ _ (Multiset.filter (1 < ·)) rfl (Multiset.filter_add (1 < ·))]
    exact Finset.sum_congr rfl fun j _ ↦ Multiset.filter_eq_self.mpr fun x hx ↦ by
      split_ifs at hx <;> [rw [Multiset.mem_singleton.mp hx]; simp at hx]; omega
  have hc1 := multiset_map_sum Finset.univ (fun j : Fin (l - k) ↦
    Multiset.replicate (e j) (2 * (k + j.1))) Multiset.card rfl Multiset.card_add
  have hc2 := multiset_map_sum Finset.univ (fun j : Fin (oddLenOf b l k) ↦
    if o j then ({2 * (k + j.1) + 1} : Multiset ℕ) else 0) Multiset.card rfl Multiset.card_add
  have hco : (∑ i : Fin (oddLenOf b l k), (if o i then ({2 * (k + i.1) + 1} : Multiset ℕ)
      else 0).card) = ∑ j : Fin (oddLenOf b l k), if o j then 1 else 0 :=
    Finset.sum_congr rfl fun j _ ↦ by cases o j <;> simp
  simp only [buildParts, Multiset.filter_add, h1, h2k, he, ho, zero_add, Multiset.card_add,
    Multiset.card_singleton, hc1, hc2, Multiset.card_replicate, hco, optCount]; omega
private theorem buildParts_isIntervalWith {b : Bool} {n l k : ℕ} (hl : 2 ≤ l) (hk1 : 1 ≤ k)
    (hkl : k ≤ l - 1) (e : Fin (l - k) → ℕ) (o : Fin (oddLenOf b l k) → Bool)
    (hsum : (buildParts b l k e o).sum = n) :
    IsIntervalWith b l k ⟨buildParts b l k e o, fun hm ↦ buildParts_pos hk1 e o hm, hsum⟩ := by
  rw [isIntervalWith_def]; refine ⟨hl, hk1, hkl, ?_, ?_, ?_, ?_⟩
  · rw [buildParts_count b l k e o 1, sfi0 (fun j : Fin (l - k) ↦ 1 = 2 * (k + j.1)) e
      (fun j ↦ by omega), sfi0 (fun j : Fin (oddLenOf b l k) ↦ 1 = 2 * (k + j.1) + 1 ∧ o j = true)
      (fun _ ↦ 1) (fun j ↦ by omega)]; simp [show 1 ≠ 2 * k by omega]
  · rw [← Multiset.count_pos, buildParts_count b l k e o (2 * k), ite_eq_left rfl]; omega
  · intro m hm hm1; have hcnt := Multiset.count_pos.mpr hm
    rw [buildParts_count b l k e o m, ite_eq_right (by omega)] at hcnt
    by_cases hmk : m = 2 * k
    · subst hmk; exact ⟨le_rfl, by cases b <;> simp <;> omega⟩
    rw [ite_eq_right hmk] at hcnt; by_cases hev : ∃ j : Fin (l - k), m = 2 * (k + j.1)
    · obtain ⟨j, rfl⟩ := hev; have hj := j.2; exact ⟨by omega, by cases b <;> simp <;> omega⟩
    · rw [sfi0 (fun j ↦ m = 2 * (k + j.1)) e (fun j h ↦ hev ⟨j, h⟩), zero_add, add_zero, zero_add]
        at hcnt; obtain ⟨j, _, hj⟩ := Finset.sum_pos_iff.mp hcnt
      by_cases hoj : m = 2 * (k + j.1) + 1 ∧ o j = true
      · have hj2 := j.2; have := hoj.1; cases b <;> dsimp [oddLenOf] at hj2 ⊢ <;> omega
      · simp [hoj] at hj
  · intro m hm hm1 hodd; rw [buildParts_count b l k e o m]
    have hneq2k : m ≠ 2 * k := fun h ↦ (Nat.not_odd_iff_even.mpr ⟨k, by omega⟩) hodd
    have hs1 := sfi0 (fun j : Fin (l - k) ↦ m = 2 * (k + j.1)) e
      (fun j h ↦ (Nat.not_odd_iff_even.mpr ⟨k + j.1, by omega⟩) hodd)
    rw [ite_eq_right (by omega : m ≠ 1), ite_eq_right hneq2k, hs1, zero_add, zero_add, zero_add]
    have hcnt := Multiset.count_pos.mpr hm
    rw [buildParts_count b l k e o m, ite_eq_right (by omega : m ≠ 1), ite_eq_right hneq2k, hs1,
      zero_add, zero_add, zero_add] at hcnt; obtain ⟨j, _, hj⟩ := Finset.sum_pos_iff.mp hcnt
    have hoj : m = 2 * (k + j.1) + 1 ∧ o j = true := by by_contra hnot; simp [hnot] at hj
    exact sfi1 (fun j' ↦ m = 2 * (k + j'.1) + 1 ∧ o j' = true) j (fun _ ↦ 1) hoj
      (fun j' hj' ↦ Fin.ext (by omega))
private theorem buildParts_extract_eq_parts {b : Bool} {n l k : ℕ} (hl : 2 ≤ l) (hk1 : 1 ≤ k)
    (hkl : k ≤ l - 1) {p : Nat.Partition n} (hp : IsIntervalWith b l k p) :
    buildParts b l k (fun j : Fin (l - k) ↦ if j.1 = 0 then p.parts.count (2 * k) - 1
      else p.parts.count (2 * (k + j.1))) (fun j : Fin (oddLenOf b l k) ↦
      decide (2 * (k + j.1) + 1 ∈ p.parts)) = p.parts := by
  rw [isIntervalWith_def] at hp; let e : Fin (l - k) → ℕ := fun j ↦
    if j.1 = 0 then p.parts.count (2 * k) - 1 else p.parts.count (2 * (k + j.1))
  let o : Fin (oddLenOf b l k) → Bool := fun j ↦ decide (2 * (k + j.1) + 1 ∈ p.parts)
  rw [Multiset.ext]; intro m; rw [buildParts_count b l k e o m]
  rcases eq_or_ne m 1 with rfl | hm1
  · rw [ite_eq_left rfl, ite_eq_right (by omega), sfi0 (fun j : Fin (l - k) ↦ 1 = 2 * (k + j.1))
      e (fun j ↦ by omega), sfi0 (fun j : Fin (oddLenOf b l k) ↦ 1 = 2 * (k + j.1) + 1 ∧ o j)
      (fun _ ↦ 1) (fun j ↦ by omega), hp.2.2.2.1]; omega
  rw [ite_eq_right hm1, zero_add]; rcases eq_or_ne m 0 with rfl | hm0
  · rw [ite_eq_right (by omega), sfi0 (fun j : Fin (l - k) ↦ 0 = 2 * (k + j.1)) e
      (fun j ↦ by omega), sfi0 (fun j : Fin (oddLenOf b l k) ↦ 0 = 2 * (k + j.1) + 1 ∧ o j)
      (fun _ ↦ 1) (fun j ↦ by omega), Multiset.count_eq_zero.mpr fun h ↦ (p.parts_pos h).ne' rfl]
  have hm_gt1 : 1 < m := by omega
  by_cases hev : Even m
  · rw [sfi0 (fun j : Fin (oddLenOf b l k) ↦ m = 2 * (k + j.1) + 1 ∧ o j) (fun _ ↦ 1)
      (fun j ⟨h, _⟩ ↦ by obtain ⟨t, _⟩ := hev; omega), add_zero]
    by_cases hmk : m = 2 * k
    · subst hmk; have hcnt := Multiset.one_le_count_iff_mem.mpr hp.2.2.2.2.1
      let j0 : Fin (l - k) := ⟨0, by omega⟩
      rw [ite_eq_left rfl, sfi1 (fun j : Fin (l - k) ↦ 2 * k = 2 * (k + j.1)) j0 e (by simp [j0])
        (fun j h ↦ Fin.ext (by dsimp [j0]; omega))]; simp [e, j0]; omega
    · rw [ite_eq_right hmk, zero_add]; by_cases hmem : m ∈ p.parts
      · have hbd := hp.2.2.2.2.2.1 m hmem hm_gt1; obtain ⟨t, _⟩ := hev
        let jm : Fin (l - k) := ⟨t - k, by cases b <;> simp at hbd <;> omega⟩
        rw [sfi1 (fun j : Fin (l - k) ↦ m = 2 * (k + j.1)) jm e (by dsimp [jm]; omega)
          (fun j h ↦ Fin.ext (by dsimp [jm]; omega))]
        simp [e, jm, show jm.1 ≠ 0 by dsimp [jm]; omega, show 2 * (k + (t - k)) = m by omega]
      · rw [Multiset.count_eq_zero.mpr hmem]; exact Finset.sum_eq_zero fun j _ ↦ by
          split_ifs with h; · subst h; simp [e, show j.1 ≠ 0 from fun hj ↦ hmk (by simp [hj]),
            Multiset.count_eq_zero.mpr hmem]
          · rfl
  · have hodd := Nat.not_even_iff_odd.mp hev
    rw [ite_eq_right (fun h ↦ hev ⟨k, by omega⟩), sfi0 (fun j : Fin (l - k) ↦ m = 2 * (k + j.1))
      e (fun j h ↦ hev ⟨k + j.1, by omega⟩), zero_add, zero_add]
    by_cases hmem : m ∈ p.parts
    · have hbd := hp.2.2.2.2.2.1 m hmem hm_gt1; have hcnt1 := hp.2.2.2.2.2.2 m hmem hm_gt1 hodd
      obtain ⟨t, _⟩ := hodd
      let jm : Fin (oddLenOf b l k) := ⟨t - k, by cases b <;> simp [oddLenOf] at hbd ⊢ <;> omega⟩
      rw [sfi1 (fun j : Fin (oddLenOf b l k) ↦ m = 2 * (k + j.1) + 1 ∧ o j) jm (fun _ ↦ 1)
        ⟨by dsimp [jm]; omega, by simp [o, show 2 * (k + jm.1) + 1 = m by dsimp [jm]; omega,
          hmem]⟩ (fun j h ↦ Fin.ext (by dsimp [jm]; omega)), hcnt1]
    · rw [Multiset.count_eq_zero.mpr hmem]; exact sfi0 (fun j : Fin (oddLenOf b l k) ↦
        m = 2 * (k + j.1) + 1 ∧ o j) (fun _ ↦ 1) fun j ⟨hm_eq, ho⟩ ↦
          hmem (hm_eq ▸ of_decide_eq_true ho)

private theorem sliceEquiv_extract_eq {b : Bool} {l k : ℕ} (hk1 : 1 ≤ k) (e : Fin (l - k) → ℕ)
    (o : Fin (oddLenOf b l k) → Bool) :
    (fun j : Fin (l - k) ↦ if j.1 = 0 then (buildParts b l k e o).count (2 * k) - 1
      else (buildParts b l k e o).count (2 * (k + j.1))) = e ∧
    (fun j : Fin (oddLenOf b l k) ↦ decide (2 * (k + j.1) + 1 ∈ buildParts b l k e o)) = o := by
  constructor <;> ext j
  · have hs2 := sfi0 (fun i : Fin (oddLenOf b l k) ↦ (if j.1 = 0 then 2 * k else 2 * (k + j.1)) =
      2 * (k + i.1) + 1 ∧ o i = true) (fun _ ↦ 1) (fun i ⟨h, _⟩ ↦ by split_ifs at h <;> omega)
    have hs1 := sfi1 (fun i : Fin (l - k) ↦ (if j.1 = 0 then 2 * k else 2 * (k + j.1)) =
      2 * (k + i.1)) j e (by split_ifs with hj <;> simp [hj]) (fun i h ↦
        Fin.ext (by split_ifs at h <;> omega))
    by_cases hj0 : j.1 = 0
    · rw [ite_eq_left hj0, buildParts_count, ite_eq_right (by omega), ite_eq_left rfl]
      simp only [hj0, ↓reduceIte] at hs1 hs2; rw [hs1, hs2]; omega
    · rw [ite_eq_right hj0, buildParts_count, ite_eq_right (by omega), ite_eq_right (by omega)]
      simp only [hj0, ↓reduceIte] at hs1 hs2; rw [hs1, hs2]; omega
  · apply Bool.eq_iff_iff.mpr; rw [decide_eq_true_iff, ← Multiset.count_pos, buildParts_count]
    have hs1 := sfi0 (fun i : Fin (l - k) ↦ 2 * (k + j.1) + 1 = 2 * (k + i.1)) e (fun i ↦ by omega)
    rw [ite_eq_right (by omega), ite_eq_right (by omega), hs1, zero_add, zero_add, zero_add]
    by_cases ho : o j = true
    · rw [sfi1 (fun i : Fin (oddLenOf b l k) ↦ 2 * (k + j.1) + 1 = 2 * (k + i.1) + 1 ∧ o i)
        j (fun _ ↦ 1) ⟨rfl, ho⟩ (fun i hi ↦ Fin.ext (by omega))]; simp [ho]
    · rw [sfi0 (fun i : Fin (oddLenOf b l k) ↦ 2 * (k + j.1) + 1 = 2 * (k + i.1) + 1 ∧ o i)
        (fun _ ↦ 1) fun i ⟨h1, h2⟩ ↦ ho (by rw [show j = i from Fin.ext (by omega)]; exact h2)]
      simp [ho]
private noncomputable def sliceEquiv (b : Bool) {n l k : ℕ} (hl : 2 ≤ l) (hk1 : 1 ≤ k)
    (hkl : k ≤ l - 1) : {eo : (Fin (l - k) → ℕ) × (Fin (oddLenOf b l k) → Bool) //
      2 * k + l - 1 + optEvenWeight k eo.1 + optOddWeight k eo.2 = n} ≃
      {p : Nat.Partition n // IsIntervalWith b l k p} where
  toFun eo :=
    have hs : (buildParts b l k eo.1.1 eo.1.2).sum = n := by
      rw [buildParts_sum]; have := eo.2; omega
    ⟨⟨buildParts b l k eo.1.1 eo.1.2, fun hm ↦ buildParts_pos hk1 eo.1.1 eo.1.2 hm, hs⟩,
      buildParts_isIntervalWith hl hk1 hkl eo.1.1 eo.1.2 hs⟩
  invFun p := ⟨(fun j ↦ if j.1 = 0 then p.1.parts.count (2 * k) - 1
      else p.1.parts.count (2 * (k + j.1)), fun j ↦ decide (2 * (k + j.1) + 1 ∈ p.1.parts)),
    by have h := congrArg Multiset.sum (buildParts_extract_eq_parts hl hk1 hkl p.2)
       dsimp only; rw [buildParts_sum, p.1.parts_sum] at h; omega⟩
  left_inv eo := let ⟨he, ho⟩ := sliceEquiv_extract_eq hk1 eo.1.1 eo.1.2
    Subtype.ext (Prod.ext he ho)
  right_inv p := Subtype.ext (Nat.Partition.ext (buildParts_extract_eq_parts hl hk1 hkl p.2))
private theorem sliceEquiv_nonCompulsoryCount {b : Bool} {n l k : ℕ} (hl : 2 ≤ l) (hk1 : 1 ≤ k)
    (hkl : k ≤ l - 1) (eo : {eo : (Fin (l - k) → ℕ) × (Fin (oddLenOf b l k) → Bool) //
      2 * k + l - 1 + optEvenWeight k eo.1 + optOddWeight k eo.2 = n}) :
    nonCompulsoryCount (sliceEquiv b hl hk1 hkl eo).1 = optCount eo.1.1 eo.1.2 := by
  rw [nonCompulsoryCount_def, partsGtOneCount_def]
  change ((buildParts b l k eo.1.1 eo.1.2).filter (1 < ·)).card - 1 = optCount eo.1.1 eo.1.2
  rw [buildParts_gt_one_card hk1]; omega
private noncomputable def intervalSliceEquiv (b : Bool) {n r l k : ℕ} (hl : 2 ≤ l) (hk1 : 1 ≤ k)
    (hkl : k ≤ l - 1) : {p : Nat.Partition n // IsIntervalWith b l k p ∧ nonCompulsoryCount p = r} ≃
      {eo : (Fin (l - k) → ℕ) × (Fin (oddLenOf b l k) → Bool) //
        2 * k + l - 1 + (∑ j : Fin (l - k), eo.1 j * (2 * (k + j.1))) +
            (∑ j : Fin (oddLenOf b l k), if eo.2 j then 2 * (k + j.1) + 1 else 0) = n ∧
          (∑ j : Fin (l - k), eo.1 j) +
            (∑ j : Fin (oddLenOf b l k), if eo.2 j then 1 else 0) = r} :=
  let e1 : {p : Nat.Partition n // IsIntervalWith b l k p ∧ nonCompulsoryCount p = r} ≃
      {p : {p : Nat.Partition n // IsIntervalWith b l k p} // nonCompulsoryCount p.1 = r} :=
    ⟨fun p ↦ ⟨⟨p.1, p.2.1⟩, p.2.2⟩, fun p ↦ ⟨p.1.1, p.1.2, p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let e2 := Equiv.subtypeEquiv (p := fun p ↦ nonCompulsoryCount p.1 = r)
      (q := fun eo ↦ optCount eo.1.1 eo.1.2 = r) (sliceEquiv b hl hk1 hkl).symm fun p ↦ by
    have h := sliceEquiv_nonCompulsoryCount hl hk1 hkl ((sliceEquiv b hl hk1 hkl).symm p)
    simp only [Equiv.apply_symm_apply] at h; rw [h]
  e1.trans <| e2.trans ⟨fun x ↦ ⟨x.1.1, x.1.2, x.2⟩, fun x ↦ ⟨⟨x.1, x.2.1⟩, x.2.2⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Explicit bijection between `a2SliceFinset n r l k` and pairs `(e, o)` of optional even
multiplicities on `{2k, ..., 2l - 2}` and optional distinct odd parts in `{2k + 1, ..., 2l - 3}`.
-/
@[nolint defsWithUnderscore]
noncomputable def a2SliceEquiv {n r l k : ℕ} (hl : 2 ≤ l) (hk1 : 1 ≤ k) (hkl : k ≤ l - 1) :
    a2SliceFinset n r l k ≃
      {eo : (Fin (l - k) → ℕ) × (Fin (l - k - 1) → Bool) //
        2 * k + l - 1 + (∑ j : Fin (l - k), eo.1 j * (2 * (k + j.1))) +
            (∑ j : Fin (l - k - 1), if eo.2 j then 2 * (k + j.1) + 1 else 0) = n ∧
          (∑ j : Fin (l - k), eo.1 j) + (∑ j : Fin (l - k - 1), if eo.2 j then 1 else 0) = r} :=
  (Equiv.subtypeEquivRight fun p ↦ by simp [mem_a2SliceFinset, isA2PartitionWith_iff_isIntervalWith]
    ).trans (intervalSliceEquiv false hl hk1 hkl)

/-- Explicit bijection between `b2SliceFinset n r l k` and pairs `(e, o)` of optional even
multiplicities on `{2k, ..., 2l - 2}` and optional distinct odd parts in `{2k + 1, ..., 2l - 1}`.
-/
@[nolint defsWithUnderscore]
noncomputable def b2SliceEquiv {n r l k : ℕ} (hl : 2 ≤ l) (hk1 : 1 ≤ k) (hkl : k ≤ l - 1) :
    b2SliceFinset n r l k ≃
      {eo : (Fin (l - k) → ℕ) × (Fin (l - k) → Bool) //
        2 * k + l - 1 + (∑ j : Fin (l - k), eo.1 j * (2 * (k + j.1))) +
            (∑ j : Fin (l - k), if eo.2 j then 2 * (k + j.1) + 1 else 0) = n ∧
          (∑ j : Fin (l - k), eo.1 j) + (∑ j : Fin (l - k), if eo.2 j then 1 else 0) = r} :=
  (Equiv.subtypeEquivRight fun p ↦ by simp [mem_b2SliceFinset, isB2PartitionWith_iff_isIntervalWith]
    ).trans (intervalSliceEquiv true hl hk1 hkl)

/-- Bivariate slice generating function for `a₂`-partitions with parameters `(l, k)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def sliceSeriesA (l k : ℕ) : PowerSeries (Polynomial ℤ) := PowerSeries.mk
  fun n ↦ ∑ r ∈ Finset.range n, Polynomial.monomial r ((a2SliceFinset n r l k).card : ℤ)

/-- Bivariate slice generating function for `b₂`-partitions with parameters `(l, k)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def sliceSeriesB (l k : ℕ) : PowerSeries (Polynomial ℤ) := PowerSeries.mk
  fun n ↦ ∑ r ∈ Finset.range n, Polynomial.monomial r ((b2SliceFinset n r l k).card : ℤ)

theorem sliceSeriesA_def (l k : ℕ) : sliceSeriesA l k = PowerSeries.mk fun n ↦
    ∑ r ∈ Finset.range n, Polynomial.monomial r ((a2SliceFinset n r l k).card : ℤ) := rfl
theorem sliceSeriesB_def (l k : ℕ) : sliceSeriesB l k = PowerSeries.mk fun n ↦
    ∑ r ∈ Finset.range n, Polynomial.monomial r ((b2SliceFinset n r l k).card : ℤ) := rfl

/-- Coefficient-wise slice decomposition of `calA`. -/
theorem coeff_calA_eq_sum_slices (n : ℕ) : PowerSeries.coeff n calA =
    ∑ l ∈ Finset.Icc 2 n, ∑ k ∈ Finset.Icc 1 (l - 1), PowerSeries.coeff n (sliceSeriesA l k) := by
  rw [calA_def, PowerSeries.coeff_mk]; simp_rw [a2Refined_eq_sum_slices, Nat.cast_sum, map_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.sum_comm]; simp [sliceSeriesA_def]

/-- Coefficient-wise slice decomposition of `calB`. -/
theorem coeff_calB_eq_sum_slices (n : ℕ) : PowerSeries.coeff n calB =
    ∑ l ∈ Finset.Icc 2 n, ∑ k ∈ Finset.Icc 1 (l - 1), PowerSeries.coeff n (sliceSeriesB l k) := by
  rw [calB_def, PowerSeries.coeff_mk]; simp_rw [b2Refined_eq_sum_slices, Nat.cast_sum, map_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.sum_comm]; simp [sliceSeriesB_def]

private noncomputable def geomSeries {R : Type*} [CommRing R] (a : R) (d : ℕ) : PowerSeries R :=
  PowerSeries.mk fun n ↦ if d ∣ n then a ^ (n / d) else 0
private theorem geomSeries_mul_one_sub {R : Type*} [CommRing R] (a : R) {d : ℕ} (hd : d ≠ 0) :
    geomSeries a d * (1 - PowerSeries.C a * PowerSeries.X ^ d) = 1 := by
  ext n; rw [mul_sub, mul_one, map_sub, ← mul_assoc, mul_comm (geomSeries a d) (PowerSeries.C a),
    mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow', geomSeries,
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
private theorem coeff_geomSeries_mul {w₀ n N : ℕ} (hw : 0 < w₀) (hnN : n ≤ N)
    (B : PowerSeries (Polynomial ℤ)) : PowerSeries.coeff n (geomSeries (Polynomial.X : Polynomial ℤ)
      w₀ * B) = ∑ c ∈ Finset.range (N + 1), if c * w₀ ≤ n then
        Polynomial.X ^ c * PowerSeries.coeff (n - c * w₀) B else 0 := by
  rw [PowerSeries.coeff_mul]
  have hterm : ∀ ab ∈ Finset.antidiagonal n, PowerSeries.coeff ab.1
      (geomSeries (Polynomial.X : Polynomial ℤ) w₀) * PowerSeries.coeff ab.2 B =
      ∑ c ∈ Finset.range (N + 1), if c * w₀ = ab.1 then Polynomial.X ^ c *
        PowerSeries.coeff ab.2 B else 0 := by
    intro ab hab; have hab1 : ab.1 ≤ n := (Finset.mem_antidiagonal.mp hab) ▸ Nat.le_add_right _ _
    rw [geomSeries, PowerSeries.coeff_mk]; by_cases hdvd : w₀ ∣ ab.1
    · have hlt : ab.1 / w₀ < N + 1 := by have := Nat.div_le_self ab.1 w₀; omega
      rw [ite_eq_left hdvd, Finset.sum_eq_single (ab.1 / w₀) (fun c _ hc ↦ ite_eq_right fun h ↦
          hc ((Nat.mul_div_cancel c hw).symm.trans (congrArg (· / w₀) h)))
        (fun hm ↦ absurd (Finset.mem_range.mpr hlt) hm), ite_eq_left (Nat.div_mul_cancel hdvd)]
    · rw [ite_eq_right hdvd, zero_mul]; exact (Finset.sum_eq_zero fun c _ ↦
        ite_eq_right fun h ↦ hdvd ⟨c, by rw [← h, mul_comm]⟩).symm
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ ↦ ?_
  by_cases hle : c * w₀ ≤ n
  · rw [ite_eq_left hle, Finset.sum_eq_single (c * w₀, n - c * w₀) (fun ab hab hne ↦ ite_eq_right
        fun h ↦ hne (by have := Finset.mem_antidiagonal.mp hab; ext <;> simp at h ⊢ <;> omega))
      (fun hm ↦ absurd (Finset.mem_antidiagonal.mpr (by omega)) hm), ite_eq_left rfl]
  · rw [ite_eq_right hle]; exact Finset.sum_eq_zero fun ab hab ↦ ite_eq_right fun h ↦ by
      have hsum := Finset.mem_antidiagonal.mp hab; omega
private theorem coeff_prod_geomSeries (m : ℕ) (w : Fin m → ℕ) (hw : ∀ j, 0 < w j)
    {n N : ℕ} (hnN : n ≤ N) : PowerSeries.coeff n (∏ j : Fin m, geomSeries
      (Polynomial.X : Polynomial ℤ) (w j)) = ∑ e ∈ (Fintype.piFinset fun _ : Fin m ↦
        Finset.range (N + 1)).filter (fun e ↦ ∑ j, e j * w j = n),
          (Polynomial.X : Polynomial ℤ) ^ (∑ j, e j) := by
  induction m generalizing n with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty, PowerSeries.coeff_one]
    have hu : (Fintype.piFinset fun _ : Fin 0 ↦ Finset.range (N + 1)) = {default} := by
      ext e; simp only [Fintype.mem_piFinset, Finset.mem_singleton]
      exact iff_of_true (fun j ↦ Fin.elim0 j) (Subsingleton.elim _ _)
    rw [hu]; by_cases hn0 : n = 0 <;> simp [hn0, Ne.symm]
  | succ m ih =>
    rw [Fin.prod_univ_succ, coeff_geomSeries_mul (hw 0) hnN]
    have hinner : ∀ c ∈ Finset.range (N + 1), (if c * w 0 ≤ n then Polynomial.X ^ c *
          PowerSeries.coeff (n - c * w 0) (∏ j : Fin m, geomSeries Polynomial.X (w j.succ))
        else 0) = if c * w 0 ≤ n then ∑ e' ∈ (Fintype.piFinset fun _ : Fin m ↦
          Finset.range (N + 1)).filter (fun e' ↦ ∑ j, e' j * w j.succ = n - c * w 0),
          (Polynomial.X : Polynomial ℤ) ^ (c + ∑ j, e' j) else 0 := fun c _ ↦ by
      split_ifs with hle
      · rw [ih (fun j ↦ w j.succ) (fun j ↦ hw j.succ) (by omega), Finset.mul_sum]
        exact Finset.sum_congr rfl fun e' _ ↦ by rw [pow_add]
      · rfl
    have hlhs : (∑ c ∈ Finset.range (N + 1), if c * w 0 ≤ n then ∑ e' ∈ (Fintype.piFinset fun
          _ : Fin m ↦ Finset.range (N + 1)).filter (fun e' ↦ ∑ j, e' j * w j.succ = n - c * w 0),
          (Polynomial.X : Polynomial ℤ) ^ (c + ∑ j, e' j) else 0) =
        ∑ p ∈ ((Finset.range (N + 1)) ×ˢ (Fintype.piFinset fun _ : Fin m ↦
          Finset.range (N + 1))).filter (fun p ↦ p.1 * w 0 + ∑ j, p.2 j * w j.succ = n),
          (Polynomial.X : Polynomial ℤ) ^ (p.1 + ∑ j, p.2 j) := by
      rw [Finset.sum_filter, Finset.sum_product]; refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Finset.sum_filter]; split_ifs with hle
      · refine Finset.sum_congr rfl fun e' _ ↦ ?_; by_cases he : c * w 0 +
          ∑ j, e' j * w j.succ = n <;> simp [he, show (∑ j, e' j * w j.succ = n - c * w 0) ↔
            c * w 0 + ∑ j, e' j * w j.succ = n by omega]
      · exact (Finset.sum_eq_zero fun e' _ ↦ ite_eq_right fun h ↦ by dsimp only at h; omega).symm
    rw [Finset.sum_congr rfl hinner, hlhs]
    refine Finset.sum_bij' (fun p _ ↦ Fin.cons p.1 p.2) (fun e _ ↦ (e 0, Fin.tail e))
      (fun p hp ↦ by simp only [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset,
          Finset.mem_range] at hp ⊢; exact ⟨fun j ↦ Fin.cases hp.1.1 (fun j' ↦ hp.1.2 j') j,
          by rw [Fin.sum_univ_succ]; simpa using hp.2⟩)
      (fun e he ↦ by simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
          Finset.mem_product] at he ⊢; exact ⟨⟨he.1 0, fun j ↦ he.1 j.succ⟩,
          by rw [Fin.sum_univ_succ] at he; exact he.2⟩)
      (fun p _ ↦ by ext <;> simp) (fun e _ ↦ Fin.cons_self_tail e)
      (fun p _ ↦ by rw [Fin.sum_univ_succ]; rfl)
private theorem sum_bool_prod {R : Type*} [CommSemiring R] (m : ℕ) (f : Fin m → R) :
    ∑ o : Fin m → Bool, (∏ j : Fin m, if o j then f j else 1) = ∏ j : Fin m, (1 + f j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    let eEquiv : (Fin (m + 1) → Bool) ≃ Bool × (Fin m → Bool) := ⟨fun o ↦ (o 0, Fin.tail o),
      fun p ↦ Fin.cons p.1 p.2, Fin.cons_self_tail, fun ⟨_, _⟩ ↦ by ext <;> simp⟩
    rw [Fintype.sum_equiv eEquiv _ (fun p ↦ (if p.1 then f 0 else 1) * ∏ j : Fin m,
      if p.2 j then f j.succ else 1) (fun o ↦ by rw [Fin.prod_univ_succ]; rfl),
      Fintype.sum_prod_type, Fintype.sum_bool]
    dsimp only; simp only [↓reduceIte, Bool.false_eq_true, one_mul, ← Finset.mul_sum,
      ih (fun j ↦ f j.succ), Fin.prod_univ_succ]; ring
private theorem prod_one_add_X_pow (m : ℕ) (v : Fin m → ℕ) :
    ∏ j : Fin m, ((1 : PowerSeries (Polynomial ℤ)) + PowerSeries.C Polynomial.X *
        PowerSeries.X ^ (v j)) =
      ∑ o : Fin m → Bool, PowerSeries.monomial (∑ j, if o j then v j else 0)
        ((Polynomial.X : Polynomial ℤ) ^ (∑ j, if o j then 1 else 0)) := by
  rw [← sum_bool_prod m fun j ↦ PowerSeries.C Polynomial.X * PowerSeries.X ^ (v j)]
  refine Finset.sum_congr rfl fun o _ ↦ ?_
  have hterm : ∀ j : Fin m, (if o j then PowerSeries.C (Polynomial.X : Polynomial ℤ) *
      PowerSeries.X ^ (v j) else 1) = PowerSeries.monomial (if o j then v j else 0)
        ((Polynomial.X : Polynomial ℤ) ^ (if o j then 1 else 0)) := fun j ↦ by
    cases o j; · simp [PowerSeries.monomial_zero_eq_C]
    · ext n; simp [PowerSeries.coeff_monomial, PowerSeries.coeff_C_mul]
  simp_rw [hterm, PowerSeries.prod_monomial, Finset.prod_pow_eq_pow_sum]
private theorem qPochhammer_eq_prod_fin {R : Type*} [CommRing R] (a q : R) (m : ℕ) :
    TauCeti.qPochhammer a q m = ∏ j : Fin m, (1 - a * q ^ j.1) := by
  rw [TauCeti.qPochhammer_def, ← Fin.prod_univ_eq_prod_range (fun k ↦ 1 - a * q ^ k) m]
private theorem coeff_geom_mul_monomial (b : Bool) {l k : ℕ} (hk1 : 1 ≤ k) (d N : ℕ) (hd : d ≤ N)
    (o : Fin (oddLenOf b l k) → Bool) :
    PowerSeries.coeff d ((∏ j : Fin (l - k), geomSeries (Polynomial.X : Polynomial ℤ)
        (2 * (k + j.1))) * PowerSeries.monomial (optOddWeight k o)
          ((Polynomial.X : Polynomial ℤ) ^ (∑ j, if o j then 1 else 0))) =
      if optOddWeight k o ≤ d then ∑ e ∈ (Fintype.piFinset fun _ : Fin (l - k) ↦
        Finset.range (N + 1)).filter (fun e ↦ optEvenWeight k e = d - optOddWeight k o),
        (Polynomial.X : Polynomial ℤ) ^ (optCount e o) else 0 := by
  rw [PowerSeries.coeff_mul]; by_cases ho : optOddWeight k o ≤ d
  · rw [ite_eq_left ho, Finset.sum_eq_single (d - optOddWeight k o, optOddWeight k o)
      (fun ab hab hne ↦ by rw [PowerSeries.coeff_monomial, ite_eq_right fun h ↦ hne (by
        have := Finset.mem_antidiagonal.mp hab; ext <;> simp at h ⊢ <;> omega), mul_zero])
      (fun hm ↦ absurd (Finset.mem_antidiagonal.mpr (by omega)) hm),
      PowerSeries.coeff_monomial_same, coeff_prod_geomSeries (l - k) (fun j ↦ 2 * (k + j.1))
        (fun j ↦ by omega) (N := N) (by omega), Finset.sum_mul]
    exact Finset.sum_congr rfl fun e _ ↦ by rw [← pow_add]; rfl
  · rw [ite_eq_right ho]; exact Finset.sum_eq_zero fun ab hab ↦ by
      have := Finset.mem_antidiagonal.mp hab
      rw [PowerSeries.coeff_monomial, ite_eq_right (by intro h; apply ho; omega), mul_zero]
private theorem sliceSeries_eq_prod (b : Bool) {l k : ℕ} (hl : 2 ≤ l) (hk1 : 1 ≤ k)
    (hkl : k ≤ l - 1) : (PowerSeries.mk fun n ↦ ∑ r ∈ Finset.range n, Polynomial.monomial r
      ((Finset.univ.filter fun p : Nat.Partition n ↦
        IsIntervalWith b l k p ∧ nonCompulsoryCount p = r).card : ℤ)) =
      PowerSeries.X ^ (2 * k + l - 1) * (∏ j : Fin (l - k), geomSeries
        (Polynomial.X : Polynomial ℤ) (2 * (k + j.1))) * (∏ j : Fin (oddLenOf b l k),
          ((1 : PowerSeries (Polynomial ℤ)) + PowerSeries.C Polynomial.X *
            PowerSeries.X ^ (2 * (k + j.1) + 1))) := by
  refine PowerSeries.ext fun n ↦ ?_; rw [PowerSeries.coeff_mk, mul_assoc,
    PowerSeries.coeff_X_pow_mul']
  by_cases hbase : 2 * k + l - 1 ≤ n
  · rw [ite_eq_left hbase, prod_one_add_X_pow, Finset.mul_sum, map_sum]
    have hopt : ∀ o : Fin (oddLenOf b l k) → Bool,
        (∑ j, if o j then 2 * (k + j.1) + 1 else 0) = optOddWeight k o := fun _ ↦ rfl
    simp_rw [hopt]; rw [Finset.sum_congr rfl fun o _ ↦
      coeff_geom_mul_monomial b hk1 (n - (2 * k + l - 1)) n (by omega) o]
    have hsum_eo : (∑ o : Fin (oddLenOf b l k) → Bool, if optOddWeight k o ≤ n - (2 * k + l - 1)
          then ∑ e ∈ (Fintype.piFinset fun _ : Fin (l - k) ↦ Finset.range (n + 1)).filter
            (fun e ↦ optEvenWeight k e = n - (2 * k + l - 1) - optOddWeight k o),
            (Polynomial.X : Polynomial ℤ) ^ (optCount e o) else 0) =
        ∑ eo ∈ ((Fintype.piFinset fun _ : Fin (l - k) ↦ Finset.range (n + 1)) ×ˢ Finset.univ).filter
            (fun eo : (Fin (l - k) → ℕ) × (Fin (oddLenOf b l k) → Bool) ↦
              2 * k + l - 1 + optEvenWeight k eo.1 + optOddWeight k eo.2 = n),
          (Polynomial.X : Polynomial ℤ) ^ (optCount eo.1 eo.2) := by
      rw [Finset.sum_filter, Finset.sum_product_right]; refine Finset.sum_congr rfl fun o _ ↦ ?_
      rw [Finset.sum_filter]; split_ifs with ho
      · refine Finset.sum_congr rfl fun e _ ↦ ?_; by_cases h1 : 2 * k + l - 1 + optEvenWeight k e
          + optOddWeight k o = n <;> simp [h1, show (optEvenWeight k e = n - (2 * k + l - 1) -
            optOddWeight k o) ↔ 2 * k + l - 1 + optEvenWeight k e + optOddWeight k o = n by omega]
      · exact (Finset.sum_eq_zero fun e _ ↦ ite_eq_right fun h ↦ by dsimp only at h; omega).symm
    let S := Finset.univ.filter fun p : Nat.Partition n ↦ IsIntervalWith b l k p
    have hbij : (∑ eo ∈ ((Fintype.piFinset fun _ : Fin (l - k) ↦ Finset.range (n + 1)) ×ˢ
          Finset.univ).filter (fun eo : (Fin (l - k) → ℕ) × (Fin (oddLenOf b l k) → Bool) ↦
            2 * k + l - 1 + optEvenWeight k eo.1 + optOddWeight k eo.2 = n),
          (Polynomial.X : Polynomial ℤ) ^ (optCount eo.1 eo.2)) =
        ∑ p ∈ S, (Polynomial.X : Polynomial ℤ) ^ (nonCompulsoryCount p) := by
      refine Finset.sum_bij' (fun eo heo ↦ (sliceEquiv b hl hk1 hkl
          ⟨eo, (Finset.mem_filter.mp heo).2⟩).1)
        (fun p hp ↦ ((sliceEquiv b hl hk1 hkl).symm ⟨p, (Finset.mem_filter.mp hp).2⟩).1)
        (fun eo heo ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (sliceEquiv b hl hk1 hkl ⟨eo, (Finset.mem_filter.mp heo).2⟩).2⟩) ?_
        (fun eo heo ↦ congrArg Subtype.val ((sliceEquiv b hl hk1 hkl).left_inv
          ⟨eo, (Finset.mem_filter.mp heo).2⟩))
        (fun p hp ↦ congrArg Subtype.val ((sliceEquiv b hl hk1 hkl).right_inv
          ⟨p, (Finset.mem_filter.mp hp).2⟩))
        (fun eo heo ↦ by rw [sliceEquiv_nonCompulsoryCount hl hk1 hkl
          ⟨eo, (Finset.mem_filter.mp heo).2⟩])
      intro p hp; let x := (sliceEquiv b hl hk1 hkl).symm ⟨p, (Finset.mem_filter.mp hp).2⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩, x.2⟩
      rw [Fintype.mem_piFinset]; intro j; rw [Finset.mem_range]
      have hle : x.1.1 j * (2 * (k + j.1)) ≤ optEvenWeight k x.1.1 :=
        Finset.single_le_sum (f := fun j : Fin (l - k) ↦ x.1.1 j * (2 * (k + j.1)))
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
      have hx := x.2; have h2 : 2 ≤ 2 * (k + j.1) := by omega
      nlinarith
    rw [hsum_eo, hbij]
    have hmap : ∀ p ∈ S, nonCompulsoryCount p ∈ Finset.range n := fun p hp ↦
      Finset.mem_range.mpr <| by
        have hle := two_mul_nonCompulsoryCount_add_three_le
          (Finset.mem_filter.mp hp).2.isB2Partition
        omega
    rw [← Finset.sum_fiberwise_of_maps_to (g := nonCompulsoryCount) hmap]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hconst : (∑ p ∈ S with nonCompulsoryCount p = r, (Polynomial.X : Polynomial ℤ) ^
          nonCompulsoryCount p) = ∑ _p ∈ Finset.univ.filter (fun p : Nat.Partition n ↦
            IsIntervalWith b l k p ∧ nonCompulsoryCount p = r),
          (Polynomial.X : Polynomial ℤ) ^ r := by
      have hsub : S.filter (fun p ↦ nonCompulsoryCount p = r) = Finset.univ.filter fun p ↦
          IsIntervalWith b l k p ∧ nonCompulsoryCount p = r := by ext p; simp [S]
      rw [← hsub]; exact Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]
    rw [hconst, Finset.sum_const, nsmul_eq_mul, ← Polynomial.C_mul_X_pow_eq_monomial, map_natCast]
  · rw [ite_eq_right hbase]; refine Finset.sum_eq_zero fun r _ ↦ ?_
    have hempty : Finset.univ.filter (fun p : Nat.Partition n ↦
        IsIntervalWith b l k p ∧ nonCompulsoryCount p = r) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro p hp
      have := ((sliceEquiv b hl hk1 hkl).symm ⟨p, (Finset.mem_filter.mp hp).2.1⟩).2; omega
    simp [hempty]
private theorem sliceSeries_mul_qPochhammer (b : Bool) {l k : ℕ} (hl : 2 ≤ l) (hk1 : 1 ≤ k)
    (hkl : k ≤ l - 1) : (PowerSeries.mk fun n ↦ ∑ r ∈ Finset.range n, Polynomial.monomial r
      ((Finset.univ.filter fun p : Nat.Partition n ↦ IsIntervalWith b l k p ∧
        nonCompulsoryCount p = r).card : ℤ)) *
      TauCeti.qPochhammer (PowerSeries.C Polynomial.X * PowerSeries.X ^ (2 * k))
        (PowerSeries.X ^ 2) (l - k) = PowerSeries.X ^ (2 * k + l - 1) *
      TauCeti.qPochhammer (-PowerSeries.C Polynomial.X * PowerSeries.X ^ (2 * k + 1))
        (PowerSeries.X ^ 2) (oddLenOf b l k) := by
  rw [sliceSeries_eq_prod b hl hk1 hkl, qPochhammer_eq_prod_fin, qPochhammer_eq_prod_fin]
  have hd : ∀ j : Fin (l - k), 1 - (PowerSeries.C (Polynomial.X : Polynomial ℤ) *
      PowerSeries.X ^ (2 * k)) * (PowerSeries.X ^ 2) ^ j.1 =
      1 - PowerSeries.C Polynomial.X * PowerSeries.X ^ (2 * (k + j.1)) := fun j ↦ by
    rw [mul_assoc, ← pow_mul, ← pow_add]; congr 3; ring
  have hn : ∀ j : Fin (oddLenOf b l k), 1 - (-PowerSeries.C (Polynomial.X : Polynomial ℤ) *
      PowerSeries.X ^ (2 * k + 1)) * (PowerSeries.X ^ 2) ^ j.1 =
      1 + PowerSeries.C Polynomial.X * PowerSeries.X ^ (2 * (k + j.1) + 1) := fun j ↦ by
    rw [neg_mul, neg_mul, sub_neg_eq_add, mul_assoc, ← pow_mul, ← pow_add]; congr 3; ring
  simp_rw [hd, hn]; rw [mul_right_comm, mul_assoc (PowerSeries.X ^ (2 * k + l - 1)),
    ← Finset.prod_mul_distrib, Finset.prod_eq_one (fun j _ ↦
      geomSeries_mul_one_sub Polynomial.X (by omega)), mul_one]
private theorem sliceSeries_mk_eq (b : Bool) {l k : ℕ} (s : PowerSeries (Polynomial ℤ))
    (F : ∀ n, ℕ → Finset (Nat.Partition n)) (hdef : ∀ n, PowerSeries.coeff n s =
      ∑ r ∈ Finset.range n, Polynomial.monomial r ((F n r).card : ℤ))
    (hF : ∀ n r, F n r = Finset.univ.filter fun p : Nat.Partition n ↦
      IsIntervalWith b l k p ∧ nonCompulsoryCount p = r) : s = PowerSeries.mk fun n ↦
      ∑ r ∈ Finset.range n, Polynomial.monomial r ((Finset.univ.filter fun p : Nat.Partition n ↦
        IsIntervalWith b l k p ∧ nonCompulsoryCount p = r).card : ℤ) := by
  refine PowerSeries.ext fun n ↦ ?_; rw [hdef n, PowerSeries.coeff_mk]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [hF n r]

/-- Formal cleared-denominator `q`-Pochhammer identity for the `(l, k)` slice of `calA`. -/
theorem sliceSeriesA_mul_qPochhammer {l k : ℕ} (hl : 2 ≤ l) (hk1 : 1 ≤ k) (hkl : k ≤ l - 1) :
    sliceSeriesA l k * TauCeti.qPochhammer (PowerSeries.C Polynomial.X * PowerSeries.X ^ (2 * k))
        (PowerSeries.X ^ 2) (l - k) = PowerSeries.X ^ (2 * k + l - 1) *
      TauCeti.qPochhammer (-PowerSeries.C Polynomial.X * PowerSeries.X ^ (2 * k + 1))
        (PowerSeries.X ^ 2) (l - k - 1) := by
  rw [sliceSeries_mk_eq false (l := l) (k := k) (sliceSeriesA l k)
    (fun n r ↦ a2SliceFinset n r l k) (fun n ↦ by rw [sliceSeriesA_def, PowerSeries.coeff_mk])
    (fun n r ↦ by ext p; simp [a2SliceFinset_def, isA2PartitionWith_iff_isIntervalWith])]
  exact sliceSeries_mul_qPochhammer false hl hk1 hkl

/-- Formal cleared-denominator `q`-Pochhammer identity for the `(l, k)` slice of `calB`. -/
theorem sliceSeriesB_mul_qPochhammer {l k : ℕ} (hl : 2 ≤ l) (hk1 : 1 ≤ k) (hkl : k ≤ l - 1) :
    sliceSeriesB l k * TauCeti.qPochhammer (PowerSeries.C Polynomial.X * PowerSeries.X ^ (2 * k))
        (PowerSeries.X ^ 2) (l - k) = PowerSeries.X ^ (2 * k + l - 1) *
      TauCeti.qPochhammer (-PowerSeries.C Polynomial.X * PowerSeries.X ^ (2 * k + 1))
        (PowerSeries.X ^ 2) (l - k) := by
  rw [sliceSeries_mk_eq true (l := l) (k := k) (sliceSeriesB l k)
    (fun n r ↦ b2SliceFinset n r l k) (fun n ↦ by rw [sliceSeriesB_def, PowerSeries.coeff_mk])
    (fun n r ↦ by ext p; simp [b2SliceFinset_def, isB2PartitionWith_iff_isIntervalWith])]
  simpa only [oddLenOf_true] using sliceSeries_mul_qPochhammer true hl hk1 hkl

end SliceBijections

section Analytic

open scoped NNReal ENNReal

/-- Analytic evaluation `𝒜(z, q) = ∑_{n ≥ 0} (𝒜_n(z)) q^n` over a normed field `𝕜`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def calAEval {𝕜 : Type*} [NormedField 𝕜] (z q : 𝕜) : 𝕜 :=
  ∑' n : ℕ, (Polynomial.aeval z (PowerSeries.coeff n calA)) * q ^ n
/-- Analytic evaluation `ℬ(z, q) = ∑_{n ≥ 0} (ℬ_n(z)) q^n` over a normed field `𝕜`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def calBEval {𝕜 : Type*} [NormedField 𝕜] (z q : 𝕜) : 𝕜 :=
  ∑' n : ℕ, (Polynomial.aeval z (PowerSeries.coeff n calB)) * q ^ n
theorem calAEval_def {𝕜 : Type*} [NormedField 𝕜] (z q : 𝕜) : calAEval z q =
    ∑' n : ℕ, (Polynomial.aeval z (PowerSeries.coeff n calA)) * q ^ n := rfl
theorem calBEval_def {𝕜 : Type*} [NormedField 𝕜] (z q : 𝕜) : calBEval z q =
    ∑' n : ℕ, (Polynomial.aeval z (PowerSeries.coeff n calB)) * q ^ n := rfl

/-- Nonvanishing of `(z q^{2(k+1)}; q^2)_{m+1}` for `‖q‖ < 1` and `‖z * q ^ 2‖ < 1`. -/
theorem qPochhammer_denom_ne_zero {𝕜 : Type*} [NormedField 𝕜] {z q : 𝕜}
    (hq : ‖q‖ < 1) (hzq : ‖z * q ^ 2‖ < 1) (k m : ℕ) :
    TauCeti.qPochhammer (z * q ^ (2 * (k + 1))) (q ^ 2) (m + 1) ≠ 0 := by
  rw [TauCeti.qPochhammer_ne_zero_iff]; intro j _ hj
  have hlt : ‖z * q ^ (2 * (k + 1)) * (q ^ 2) ^ j‖ < 1 := by
    rw [show z * q ^ (2 * (k + 1)) * (q ^ 2) ^ j = (z * q ^ 2) * q ^ (2 * k + 2 * j) by ring,
      norm_mul, norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg q) hq.le)).trans_lt hzq
  rw [hj, norm_one] at hlt; exact lt_irrefl 1 hlt

private theorem hasSum_fin_prod_of_summable_norm {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (d : ℕ) (f : Fin d → ℕ → 𝕜) (hf : ∀ j, Summable fun c ↦ ‖f j c‖) :
    Summable (fun e : Fin d → ℕ ↦ ‖∏ j, f j (e j)‖) ∧
      HasSum (fun e : Fin d → ℕ ↦ ∏ j, f j (e j)) (∏ j, ∑' c, f j c) := by
  induction d with
  | zero => exact ⟨Summable.of_finite, by simp⟩
  | succ d ih =>
    let eEquiv : (Fin (d + 1) → ℕ) ≃ ℕ × (Fin d → ℕ) := ⟨fun e ↦ (e 0, Fin.tail e),
      fun p ↦ Fin.cons p.1 p.2, Fin.cons_self_tail, fun ⟨_, _⟩ ↦ by ext <;> simp⟩
    have hrec := ih (fun j ↦ f j.succ) (fun j ↦ hf j.succ)
    have hp : ∀ p : ℕ × (Fin d → ℕ), (∏ j : Fin (d + 1), f j (eEquiv.symm p j)) =
        f 0 p.1 * ∏ j : Fin d, f j.succ (p.2 j) := fun p ↦ by rw [Fin.prod_univ_succ]; rfl
    have hnorm_p : Summable fun p : ℕ × (Fin d → ℕ) ↦ ‖∏ j, f j (eEquiv.symm p j)‖ :=
      ((hf 0).mul_of_nonneg hrec.1 (fun _ ↦ norm_nonneg _)
        (fun _ ↦ norm_nonneg _)).congr fun p ↦ by rw [hp, norm_mul]
    have hhas : HasSum (fun p : ℕ × (Fin d → ℕ) ↦ f 0 p.1 * ∏ j : Fin d, f j.succ (p.2 j))
        ((∑' c, f 0 c) * (∏ j : Fin d, ∑' c, f j.succ c)) := by
      rw [← hrec.2.tsum_eq, tsum_mul_tsum_of_summable_norm (hf 0) hrec.1]
      exact (summable_mul_of_summable_norm (hf 0) hrec.1).hasSum
    refine ⟨eEquiv.symm.summable_iff.mp hnorm_p, ?_⟩
    rw [Fin.prod_univ_succ, ← eEquiv.symm.hasSum_iff]; simpa only [Function.comp_def, hp] using hhas
private theorem hasSum_prod_fintype {𝕜 α β : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] [Fintype β]
    {g : α → β → 𝕜} {S : β → 𝕜} (hg : ∀ o, HasSum (fun e ↦ g e o) (S o))
    (hgn : ∀ o, Summable fun e ↦ ‖g e o‖) :
    Summable (fun p : α × β ↦ ‖g p.1 p.2‖) ∧ HasSum (fun p : α × β ↦ g p.1 p.2) (∑ o : β, S o) := by
  classical
  let e : (Σ _ : β, α) ≃ α × β := ⟨fun p ↦ (p.2, p.1), fun p ↦ ⟨p.2, p.1⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hsn : Summable fun p : Σ _ : β, α ↦ ‖g p.2 p.1‖ :=
    (summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)).mpr ⟨hgn, Summable.of_finite⟩
  have hts : ∑' p : Σ _ : β, α, g p.2 p.1 = ∑ o : β, S o := by
    rw [hsn.of_norm.tsum_sigma' (fun o ↦ (hg o).summable)]
    simp_rw [fun o ↦ (hg o).tsum_eq, tsum_fintype]
  exact ⟨e.summable_iff.mp hsn, e.hasSum_iff.mp (hts ▸ hsn.of_norm.hasSum)⟩
private noncomputable def eoTerm {𝕜 : Type*} [NormedField 𝕜] (z q : 𝕜) (k base m₁ m₂ : ℕ)
    (eo : (Fin m₁ → ℕ) × (Fin m₂ → Bool)) : 𝕜 :=
  z ^ optCount eo.1 eo.2 * q ^ (base + optEvenWeight k eo.1 + optOddWeight k eo.2)
private theorem eoTerm_eq_prod {𝕜 : Type*} [NormedField 𝕜] (z q : 𝕜) (k base m₁ m₂ : ℕ)
    (eo : (Fin m₁ → ℕ) × (Fin m₂ → Bool)) : eoTerm z q k base m₁ m₂ eo =
      (∏ j : Fin m₁, (z * q ^ (2 * (k + j.1))) ^ eo.1 j) *
        (∏ j : Fin m₂, if eo.2 j then z * q ^ (2 * (k + j.1) + 1) else 1) * q ^ base := by
  have h1 : (∏ j : Fin m₁, (z * q ^ (2 * (k + j.1))) ^ eo.1 j) = z ^ (∑ j : Fin m₁, eo.1 j) *
      q ^ (optEvenWeight k eo.1) := by
    simp_rw [mul_pow, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum, optEvenWeight]
    congr 2; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have h2 : (∏ j : Fin m₂, if eo.2 j then z * q ^ (2 * (k + j.1) + 1) else 1) =
      z ^ (∑ j : Fin m₂, if eo.2 j then 1 else 0) * q ^ (optOddWeight k eo.2) := by
    simp_rw [show ∀ j, (if eo.2 j then z * q ^ (2 * (k + j.1) + 1) else 1) =
      (if eo.2 j then z else 1) * (if eo.2 j then q ^ (2 * (k + j.1) + 1) else 1) from
        fun j ↦ by cases eo.2 j <;> simp, Finset.prod_mul_distrib]; congr 1
    · simp_rw [show ∀ j, (if eo.2 j then z else 1) = z ^ (if eo.2 j then 1 else 0) from fun j ↦
        by cases eo.2 j <;> simp, Finset.prod_pow_eq_pow_sum]
    · simp_rw [show ∀ j, (if eo.2 j then q ^ (2 * (k + j.1) + 1) else 1) =
        q ^ (if eo.2 j then 2 * (k + j.1) + 1 else 0) from fun j ↦ by cases eo.2 j <;> simp,
        Finset.prod_pow_eq_pow_sum, optOddWeight]
  rw [h1, h2, eoTerm, optCount]; simp_rw [pow_add]; ring
private theorem hasSum_eoTerm {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {z q : 𝕜}
    (hq : ‖q‖ < 1) (hzq : ‖z * q ^ 2‖ < 1) {k : ℕ} (hk : 1 ≤ k) (base m₁ m₂ : ℕ) :
    Summable (fun eo ↦ ‖eoTerm z q k base m₁ m₂ eo‖) ∧ HasSum (eoTerm z q k base m₁ m₂)
      (TauCeti.qPochhammer (-z * q ^ (2 * k + 1)) (q ^ 2) m₂ /
        TauCeti.qPochhammer (z * q ^ (2 * k)) (q ^ 2) m₁ * q ^ base) := by
  let f : Fin m₁ → ℕ → 𝕜 := fun j c ↦ (z * q ^ (2 * (k + j.1))) ^ c
  have hf_lt : ∀ j : Fin m₁, ‖z * q ^ (2 * (k + j.1))‖ < 1 := fun j ↦ by
    rw [show z * q ^ (2 * (k + j.1)) = (z * q ^ 2) * q ^ (2 * (k - 1) + 2 * j.1) by
      rw [show 2 * (k + j.1) = 2 + (2 * (k - 1) + 2 * j.1) by omega, pow_add]; ring,
      norm_mul, norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg q) hq.le)).trans_lt hzq
  have hf_norm : ∀ j, Summable fun c ↦ ‖f j c‖ := fun j ↦ by
    simpa [f, norm_pow] using summable_geometric_of_lt_one (norm_nonneg _) (hf_lt j)
  have hf_tsum : ∀ j, ∑' c, f j c = (1 - z * q ^ (2 * (k + j.1)))⁻¹ := fun j ↦
    tsum_geometric_of_norm_lt_one (hf_lt j)
  obtain ⟨he_norm, he_has⟩ := hasSum_fin_prod_of_summable_norm m₁ f hf_norm
  rw [show (∏ j : Fin m₁, ∑' c, f j c) = (TauCeti.qPochhammer (z * q ^ (2 * k)) (q ^ 2) m₁)⁻¹ by
    simp_rw [hf_tsum]; rw [Finset.prod_inv_distrib, qPochhammer_eq_prod_fin]; congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_; rw [mul_assoc, ← pow_mul, ← pow_add]; congr 3; ring]
    at he_has
  let oVal : (Fin m₂ → Bool) → 𝕜 := fun o ↦
    (∏ j : Fin m₂, if o j then z * q ^ (2 * (k + j.1) + 1) else 1) * q ^ base
  have hgo : ∀ o, HasSum (fun e ↦ eoTerm z q k base m₁ m₂ (e, o))
      ((TauCeti.qPochhammer (z * q ^ (2 * k)) (q ^ 2) m₁)⁻¹ * oVal o) := fun o ↦
    (he_has.mul_right (oVal o)).congr_fun fun e ↦ by rw [eoTerm_eq_prod]; simp [f, oVal, mul_assoc]
  have hgon : ∀ o, Summable fun e ↦ ‖eoTerm z q k base m₁ m₂ (e, o)‖ := fun o ↦
    (he_norm.mul_right ‖oVal o‖).congr fun e ↦ by rw [eoTerm_eq_prod, mul_assoc, norm_mul]; simp [f]
  obtain ⟨hsn, hs⟩ := hasSum_prod_fintype hgo hgon; refine ⟨hsn, ?_⟩
  rwa [show (∑ o : Fin m₂ → Bool, (TauCeti.qPochhammer (z * q ^ (2 * k)) (q ^ 2) m₁)⁻¹ * oVal o) =
      TauCeti.qPochhammer (-z * q ^ (2 * k + 1)) (q ^ 2) m₂ /
        TauCeti.qPochhammer (z * q ^ (2 * k)) (q ^ 2) m₁ * q ^ base by
    rw [← Finset.mul_sum, show (∑ o : Fin m₂ → Bool, oVal o) =
        TauCeti.qPochhammer (-z * q ^ (2 * k + 1)) (q ^ 2) m₂ * q ^ base by
      simp_rw [oVal, ← Finset.sum_mul]; rw [sum_bool_prod, qPochhammer_eq_prod_fin]; congr 1
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [neg_mul, neg_mul, sub_neg_eq_add, mul_assoc, ← pow_mul, ← pow_add]; congr 3; ring,
      div_eq_inv_mul]; ring] at hs
private theorem prod_le_exp_geom {m : ℕ} (f : Fin m → ℝ) (c y : ℝ) (hc : 0 ≤ c) (hy2 : y ^ 2 < 1)
    (hf0 : ∀ j, 0 ≤ f j) (hf_le : ∀ j, f j ≤ Real.exp (c * (y ^ 2) ^ j.1)) :
    ∏ j : Fin m, f j ≤ Real.exp (c / (1 - y ^ 2)) := by
  have hind : ∀ s : Finset (Fin m), (∀ j ∈ s, 0 ≤ f j) →
      ∏ j ∈ s, f j ≤ ∏ j ∈ s, Real.exp (c * (y ^ 2) ^ j.1) := by
    classical
    intro s hs0; induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_le_mul (hf_le a) (ih fun j hj ↦ hs0 j (Finset.mem_insert_of_mem hj))
        (Finset.prod_nonneg fun j hj ↦ hs0 j (Finset.mem_insert_of_mem hj)) (Real.exp_pos _).le
  refine (hind Finset.univ fun j _ ↦ hf0 j).trans ?_
  rw [← Real.exp_sum]; refine Real.exp_le_exp.mpr
    (by rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun j ↦ (y ^ 2) ^ j) m, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left (((summable_geometric_of_lt_one (by positivity)
          hy2).sum_le_tsum (Finset.range m) (fun _ _ ↦ by positivity)).trans_eq
          (tsum_geometric_of_lt_one (by positivity) hy2)) hc)
private theorem tsum_norm_eoTerm_le {𝕜 : Type*} [NormedField 𝕜] {z q : 𝕜}
    (hq : ‖q‖ < 1) (hzq : ‖z * q ^ 2‖ < 1) {k : ℕ} (hk : 1 ≤ k) (base m₁ m₂ : ℕ) :
    ∑' eo, ‖eoTerm z q k base m₁ m₂ eo‖ ≤ Real.exp (‖z * q ^ 2‖ * ‖q‖ / (1 - ‖q‖ ^ 2) +
      ‖z * q ^ 2‖ / ((1 - ‖z * q ^ 2‖) * (1 - ‖q‖ ^ 2))) * ‖q‖ ^ base := by
  have hq' : ‖(‖q‖ : ℝ)‖ < 1 := by simpa [Real.norm_of_nonneg (norm_nonneg q)] using hq
  have hzq' : ‖‖z‖ * ‖q‖ ^ 2‖ < 1 := by
    simpa [Real.norm_of_nonneg (by positivity : 0 ≤ ‖z‖ * ‖q‖ ^ 2), ← norm_pow, ← norm_mul] using
      hzq
  obtain ⟨_, hs⟩ := hasSum_eoTerm hq' hzq' hk base m₁ m₂
  simp_rw [show ∀ eo, ‖eoTerm z q k base m₁ m₂ eo‖ = eoTerm ‖z‖ ‖q‖ k base m₁ m₂ eo from
    fun eo ↦ by simp [eoTerm, norm_mul, norm_pow], hs.tsum_eq]
  set α := ‖z * q ^ 2‖; set y := ‖q‖
  have hα0 : 0 ≤ α := norm_nonneg _; have hα1 : α < 1 := hzq
  have hy0 : 0 ≤ y := norm_nonneg _; have hy2 : y ^ 2 < 1 := pow_lt_one₀ hy0 hq two_ne_zero
  have hα_eq : ‖z‖ * y ^ 2 = α := by rw [← norm_pow, ← norm_mul]
  have hterm_eq : ∀ j : Fin m₁, ‖z‖ * y ^ (2 * k) * (y ^ 2) ^ j.1 = α * (y ^ 2) ^ j.1 *
      y ^ (2 * (k - 1)) := fun j ↦ by rw [show 2 * k = 2 + 2 * (k - 1) by omega, ← hα_eq]; ring
  have hnum : TauCeti.qPochhammer (-‖z‖ * y ^ (2 * k + 1)) (y ^ 2) m₂ ≤
      Real.exp (α * y / (1 - y ^ 2)) := by
    rw [qPochhammer_eq_prod_fin]; refine prod_le_exp_geom _ (α * y) y (by positivity) hy2
      (fun j ↦ by rw [neg_mul, neg_mul, sub_neg_eq_add]; positivity) fun j ↦ ?_
    have hle : -(-‖z‖ * y ^ (2 * k + 1)) * (y ^ 2) ^ j.1 ≤ α * y * (y ^ 2) ^ j.1 := by
      rw [show -(-‖z‖ * y ^ (2 * k + 1)) * (y ^ 2) ^ j.1 = (‖z‖ * y ^ 2) * y * (y ^ 2) ^ j.1 *
        y ^ (2 * (k - 1)) by rw [show 2 * k + 1 = 2 + 1 + 2 * (k - 1) by omega]; ring, hα_eq]
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hy0 hq.le)
    linarith [Real.add_one_le_exp (α * y * (y ^ 2) ^ j.1)]
  have hden_pos : 0 < TauCeti.qPochhammer (‖z‖ * y ^ (2 * k)) (y ^ 2) m₁ := by
    rw [qPochhammer_eq_prod_fin]; refine Finset.prod_pos fun j _ ↦ sub_pos.mpr ?_; rw [hterm_eq j]
    exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hy0 hq.le)).trans_lt
      ((mul_le_of_le_one_right hα0 (pow_le_one₀ (by positivity) hy2.le)).trans_lt hα1)
  have hden : (TauCeti.qPochhammer (‖z‖ * y ^ (2 * k)) (y ^ 2) m₁)⁻¹ ≤
      Real.exp (α / ((1 - α) * (1 - y ^ 2))) := by
    rw [qPochhammer_eq_prod_fin, ← Finset.prod_inv_distrib, show α / ((1 - α) * (1 - y ^ 2)) =
      (α / (1 - α)) / (1 - y ^ 2) by rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv, div_eq_mul_inv,
        mul_assoc]]
    refine prod_le_exp_geom _ (α / (1 - α)) y (div_nonneg hα0 (sub_pos.mpr hα1).le) hy2
      (fun j ↦ inv_nonneg.mpr (sub_nonneg.mpr <| by rw [hterm_eq j]; exact
        ((mul_le_of_le_one_right (by positivity) (pow_le_one₀ hy0 hq.le)).trans
          (mul_le_of_le_one_right hα0 (pow_le_one₀ (by positivity) hy2.le))).trans hα1.le))
      fun j ↦ ?_
    set t := ‖z‖ * y ^ (2 * k) * (y ^ 2) ^ j.1
    have htα : t ≤ α * (y ^ 2) ^ j.1 := by
      dsimp [t]; rw [hterm_eq j]
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hy0 hq.le)
    have ht_lt : t ≤ α :=
      htα.trans (mul_le_of_le_one_right hα0 (pow_le_one₀ (by positivity) hy2.le))
    have hinv : (1 - t)⁻¹ = t / (1 - t) + 1 := by
      have : 1 - t ≠ 0 := by linarith
      field_simp; ring
    have hdiv : t / (1 - t) ≤ α / (1 - α) * (y ^ 2) ^ j.1 := by
      rw [show α / (1 - α) * (y ^ 2) ^ j.1 = α * (y ^ 2) ^ j.1 / (1 - α) by ring]
      exact div_le_div₀ (by positivity) htα (by linarith) (sub_le_sub_left ht_lt 1)
    rw [hinv]; linarith [Real.add_one_le_exp (α / (1 - α) * (y ^ 2) ^ j.1)]
  rw [Real.exp_add, div_eq_mul_inv (TauCeti.qPochhammer _ _ _)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul hnum hden (inv_nonneg.mpr hden_pos.le)
    (Real.exp_pos _).le) (by positivity)

private abbrev SliceParam := {lk : ℕ × ℕ // 2 ≤ lk.1 ∧ 1 ≤ lk.2 ∧ lk.2 ≤ lk.1 - 1}
private def sliceParamEquiv : SliceParam ≃ ℕ × ℕ where
  toFun p := (p.1.2 - 1, p.1.1 - p.1.2 - 1)
  invFun km := ⟨(km.1 + km.2 + 2, km.1 + 1), by omega, by omega, by omega⟩
  left_inv p := Subtype.ext (Prod.ext (by dsimp; omega) (by dsimp; omega))
  right_inv km := Prod.ext (by dsimp) (by dsimp; omega)
private abbrev Omega (b : Bool) : Type :=
  Σ p : SliceParam, (Fin (p.1.1 - p.1.2) → ℕ) × (Fin (oddLenOf b p.1.1 p.1.2) → Bool)
private def omegaWeight {b : Bool} (ω : Omega b) : ℕ :=
  2 * ω.1.1.2 + ω.1.1.1 - 1 + optEvenWeight ω.1.1.2 ω.2.1 + optOddWeight ω.1.1.2 ω.2.2
private noncomputable def omegaTerm {𝕜 : Type*} [NormedField 𝕜] {b : Bool} (z q : 𝕜)
    (ω : Omega b) : 𝕜 := eoTerm z q ω.1.1.2 (2 * ω.1.1.2 + ω.1.1.1 - 1) (ω.1.1.1 - ω.1.1.2)
  (oddLenOf b ω.1.1.1 ω.1.1.2) ω.2
private noncomputable def omegaToPart (b : Bool) (n : ℕ) (ω : {ω : Omega b // omegaWeight ω = n}) :
    {p : Nat.Partition n // ∃ l k, IsIntervalWith b l k p} := match ω with
  | ⟨⟨⟨(l, k), hl, hk1, hkl⟩, (e, o)⟩, hw⟩ =>
    have hs : (buildParts b l k e o).sum = n := by
      rw [buildParts_sum]; dsimp only [omegaWeight] at hw; omega
    ⟨⟨buildParts b l k e o, fun hm ↦ buildParts_pos hk1 e o hm, hs⟩,
      l, k, buildParts_isIntervalWith hl hk1 hkl e o hs⟩
private theorem partToOmega_weight {b : Bool} {n l k : ℕ} {p : Nat.Partition n} (hl : 2 ≤ l)
    (hk1 : 1 ≤ k) (hkl : k ≤ l - 1) (hp : IsIntervalWith b l k p) : 2 * k + l - 1 + optEvenWeight k
      (fun j : Fin (l - k) ↦ if j.1 = 0 then p.parts.count (2 * k) - 1 else p.parts.count
        (2 * (k + j.1))) + optOddWeight k (fun j : Fin (oddLenOf b l k) ↦
        decide (2 * (k + j.1) + 1 ∈ p.parts)) = n := by
  have h := congrArg Multiset.sum (buildParts_extract_eq_parts hl hk1 hkl hp)
  rw [buildParts_sum, p.parts_sum] at h; omega
private noncomputable def partToOmega (b : Bool) (n : ℕ)
    (p : {p : Nat.Partition n // ∃ l k, IsIntervalWith b l k p}) :
    {ω : Omega b // omegaWeight ω = n} :=
  let l := Classical.choose p.2; let k := Classical.choose (Classical.choose_spec p.2)
  have hlk : IsIntervalWith b l k p.1 := Classical.choose_spec (Classical.choose_spec p.2)
  ⟨⟨⟨(l, k), hlk.1, hlk.2.1, hlk.2.2.1⟩, (fun j ↦ if j.1 = 0 then p.1.parts.count (2 * k) - 1
    else p.1.parts.count (2 * (k + j.1)), fun j ↦ decide (2 * (k + j.1) + 1 ∈ p.1.parts))⟩,
   partToOmega_weight hlk.1 hlk.2.1 hlk.2.2.1 hlk⟩
private theorem omegaFiber_heq {b : Bool} {l₁ k₁ l₂ k₂ : ℕ} (hl : l₁ = l₂) (hk : k₁ = k₂)
    (e₁ : Fin (l₁ - k₁) → ℕ) (o₁ : Fin (oddLenOf b l₁ k₁) → Bool) (e₂ : Fin (l₂ - k₂) → ℕ)
    (o₂ : Fin (oddLenOf b l₂ k₂) → Bool)
    (he : ∀ i : ℕ, (hi₁ : i < l₁ - k₁) → (hi₂ : i < l₂ - k₂) → e₁ ⟨i, hi₁⟩ = e₂ ⟨i, hi₂⟩)
    (ho : ∀ i : ℕ, (hi₁ : i < oddLenOf b l₁ k₁) → (hi₂ : i < oddLenOf b l₂ k₂) →
      o₁ ⟨i, hi₁⟩ = o₂ ⟨i, hi₂⟩) : HEq (e₁, o₁) (e₂, o₂) := by
  subst hl; subst hk
  exact heq_of_eq (Prod.ext (funext fun j ↦ he j.1 j.2 j.2) (funext fun j ↦ ho j.1 j.2 j.2))
private theorem omegaFiber_left_inv (b : Bool) (n : ℕ) (ω : {ω : Omega b // omegaWeight ω = n}) :
    partToOmega b n (omegaToPart b n ω) = ω := by
  rcases ω with ⟨⟨⟨⟨l, k⟩, hl, hk1, hkl⟩, ⟨e, o⟩⟩, hw⟩
  have hs : (buildParts b l k e o).sum = n := by
    rw [buildParts_sum]; dsimp only [omegaWeight] at hw; omega
  have hbp := buildParts_isIntervalWith hl hk1 hkl e o hs
  dsimp only [omegaToPart, partToOmega]; generalize_proofs h0 h1 h2 h3
  set ex : ∃ l' k', IsIntervalWith b l' k' _ := ⟨l, k, hbp⟩
  have hlk' : IsIntervalWith b (Classical.choose ex)
      (Classical.choose (Classical.choose_spec ex)) _ :=
    Classical.choose_spec (Classical.choose_spec ex)
  have heq := isIntervalWith_unique_params hlk' hbp
  have hsp : (⟨(Classical.choose ex, Classical.choose (Classical.choose_spec ex)),
      hlk'.1, hlk'.2.1, hlk'.2.2.1⟩ : SliceParam) = ⟨(l, k), hl, hk1, hkl⟩ :=
    Subtype.ext (Prod.ext heq.1 heq.2)
  obtain ⟨hex, hox⟩ := sliceEquiv_extract_eq (b := b) hk1 e o
  refine Subtype.ext (Sigma.ext hsp (omegaFiber_heq heq.1 heq.2 _ _ e o
    (fun i hi₁ hi₂ ↦ ?_) (fun i hi₁ hi₂ ↦ ?_)))
  · have h := congrFun hex ⟨i, hi₂⟩; dsimp only at h ⊢
    change (if i = 0 then (buildParts b l k e o).count (2 * Classical.choose h2) - 1
      else (buildParts b l k e o).count (2 * (Classical.choose h2 + i))) = e ⟨i, hi₂⟩
    rw [show Classical.choose h2 = k from heq.2]; exact h
  · have h := congrFun hox ⟨i, hi₂⟩; dsimp only at h ⊢
    change decide (2 * (Classical.choose h2 + i) + 1 ∈ buildParts b l k e o) = o ⟨i, hi₂⟩
    rw [show Classical.choose h2 = k from heq.2]; exact h
private theorem omegaFiber_right_inv (b : Bool) (n : ℕ)
    (p : {p : Nat.Partition n // ∃ l k, IsIntervalWith b l k p}) :
    omegaToPart b n (partToOmega b n p) = p := by
  dsimp only [omegaToPart, partToOmega]
  have hlk : IsIntervalWith b (Classical.choose p.2) (Classical.choose (Classical.choose_spec p.2))
      p.1 := Classical.choose_spec (Classical.choose_spec p.2)
  exact Subtype.ext (Nat.Partition.ext (buildParts_extract_eq_parts hlk.1 hlk.2.1 hlk.2.2.1 hlk))
private noncomputable def omegaFiberEquiv (b : Bool) (n : ℕ) :
    {ω : Omega b // omegaWeight ω = n} ≃ {p : Nat.Partition n // ∃ l k, IsIntervalWith b l k p} :=
  ⟨omegaToPart b n, partToOmega b n, omegaFiber_left_inv b n, omegaFiber_right_inv b n⟩
private theorem omegaTerm_eq {𝕜 : Type*} [NormedField 𝕜] (b : Bool) (z q : 𝕜) (n : ℕ)
    (p : {p : Nat.Partition n // ∃ l k, IsIntervalWith b l k p}) :
    omegaTerm z q ((omegaFiberEquiv b n).symm p).1 = z ^ nonCompulsoryCount p.1 * q ^ n := by
  set ω := (omegaFiberEquiv b n).symm p
  have hp : omegaFiberEquiv b n ω = p := (omegaFiberEquiv b n).right_inv p
  have hnc : nonCompulsoryCount p.1 = optCount ω.1.2.1 ω.1.2.2 := by
    have h1 : nonCompulsoryCount ((omegaFiberEquiv b n ω).1) = optCount ω.1.2.1 ω.1.2.2 := by
      rcases ω with ⟨⟨⟨⟨l, k⟩, hl, hk1, hkl⟩, ⟨e, o⟩⟩, hw⟩
      rw [nonCompulsoryCount_def, partsGtOneCount_def]
      change ((buildParts b l k e o).filter (1 < ·)).card - 1 = optCount e o
      rw [buildParts_gt_one_card hk1]; omega
    rwa [hp] at h1
  have hw : 2 * ω.1.1.1.2 + ω.1.1.1.1 - 1 + optEvenWeight ω.1.1.1.2 ω.1.2.1 +
      optOddWeight ω.1.1.1.2 ω.1.2.2 = n := ω.2
  rw [omegaTerm, eoTerm, hnc, hw]
private theorem summable_km_bound (C : ℝ) {qnorm : ℝ} (hq0 : 0 ≤ qnorm) (hq1 : qnorm < 1) :
    Summable fun km : ℕ × ℕ ↦ C * qnorm ^ (3 * (km.1 + 1) + km.2) := by
  have hs := ((summable_geometric_of_lt_one (by positivity) (pow_lt_one₀ hq0 hq1
    (by decide : 3 ≠ 0))).mul_of_nonneg (summable_geometric_of_lt_one hq0 hq1)
    (fun _ ↦ by positivity) (fun _ ↦ by positivity)).mul_left (C * qnorm ^ 3)
  refine hs.congr fun km ↦ ?_; rw [show 3 * (km.1 + 1) + km.2 = 3 + 3 * km.1 + km.2 by ring,
    pow_add, pow_add, pow_mul]; ring
private theorem summable_norm_omegaTerm {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] (b : Bool)
    {z q : 𝕜} (hq : ‖q‖ < 1) (hzq : ‖z * q ^ 2‖ < 1) :
    Summable fun ω : Omega b ↦ ‖omegaTerm z q ω‖ := by
  let C : ℝ := Real.exp (‖z * q ^ 2‖ * ‖q‖ / (1 - ‖q‖ ^ 2) +
    ‖z * q ^ 2‖ / ((1 - ‖z * q ^ 2‖) * (1 - ‖q‖ ^ 2)))
  have hsum_p : Summable fun p : SliceParam ↦ C * ‖q‖ ^ (2 * p.1.2 + p.1.1 - 1) := by
    rw [← sliceParamEquiv.symm.summable_iff]
    exact (summable_km_bound C (norm_nonneg q) hq).congr fun km ↦ by
      dsimp [Function.comp_def, sliceParamEquiv]; congr 2; omega
  refine summable_of_sum_le (fun _ ↦ norm_nonneg _)
    (c := ∑' p : SliceParam, C * ‖q‖ ^ (2 * p.1.2 + p.1.1 - 1)) fun s ↦ ?_
  let P : Finset SliceParam := s.image Sigma.fst
  rw [← Finset.sum_fiberwise_of_maps_to (g := Sigma.fst) (fun ω hω ↦ Finset.mem_image_of_mem _ hω)]
  calc ∑ p ∈ P, ∑ ω ∈ s with ω.1 = p, ‖omegaTerm z q ω‖
      ≤ ∑ p ∈ P, ∑' eo, ‖eoTerm z q p.1.2 (2 * p.1.2 + p.1.1 - 1) (p.1.1 - p.1.2)
          (oddLenOf b p.1.1 p.1.2) eo‖ := Finset.sum_le_sum fun p _ ↦ by
        let sp := (s.filter (fun ω ↦ ω.1 = p)).preimage (Sigma.mk p) sigma_mk_injective.injOn
        have heq : (∑ ω ∈ s with ω.1 = p, ‖omegaTerm z q ω‖) = ∑ eo ∈ sp, ‖eoTerm z q p.1.2
            (2 * p.1.2 + p.1.1 - 1) (p.1.1 - p.1.2) (oddLenOf b p.1.1 p.1.2) eo‖ := by
          refine (Finset.sum_bij (fun eo _ ↦ ⟨p, eo⟩) (fun eo heo ↦ Finset.mem_preimage.mp heo)
            (fun _ _ _ _ h ↦ by cases h; rfl) ?_ (fun _ _ ↦ rfl)).symm
          rintro ⟨p', eo⟩ hmem; obtain rfl : p' = p := (Finset.mem_filter.mp hmem).2
          exact ⟨eo, Finset.mem_preimage.mpr hmem, rfl⟩
        rw [heq]; exact (hasSum_eoTerm hq hzq p.2.2.1 _ _ _).1.sum_le_tsum sp (fun _ _ ↦
          norm_nonneg _)
    _ ≤ ∑ p ∈ P, C * ‖q‖ ^ (2 * p.1.2 + p.1.1 - 1) :=
        Finset.sum_le_sum fun p _ ↦ tsum_norm_eoTerm_le hq hzq p.2.2.1 _ _ _
    _ ≤ ∑' p : SliceParam, C * ‖q‖ ^ (2 * p.1.2 + p.1.1 - 1) :=
        hsum_p.sum_le_tsum P (fun _ _ ↦ by positivity)
private theorem aeval_coeff_cal (b : Bool) {𝕜 : Type*} [NormedField 𝕜] (z : 𝕜) (n : ℕ) :
    Polynomial.aeval z (PowerSeries.coeff n (if b then calB else calA)) =
      ∑ p ∈ Finset.univ.filter (fun p : Nat.Partition n ↦ ∃ l k, IsIntervalWith b l k p),
        z ^ (nonCompulsoryCount p) := by
  let S := Finset.univ.filter fun p : Nat.Partition n ↦ ∃ l k, IsIntervalWith b l k p
  have hmap : ∀ p ∈ S, nonCompulsoryCount p ∈ Finset.range n := fun p hp ↦ by
    obtain ⟨l, k, hlk⟩ := (Finset.mem_filter.mp hp).2
    exact Finset.mem_range.mpr
      (by have := two_mul_nonCompulsoryCount_add_three_le hlk.isB2Partition; omega)
  rw [← Finset.sum_fiberwise_of_maps_to (g := nonCompulsoryCount) hmap]
  have hcard : ∀ r ∈ Finset.range n, (S.filter fun p ↦ nonCompulsoryCount p = r).card =
      if b then b2Refined n r else a2Refined n r := fun r _ ↦ by
    cases b <;> dsimp
    · rw [a2Refined_def, a2RefinedFinset_def]; congr 1; ext p
      simp [S, isA2Partition_def, isA2PartitionWith_iff_isIntervalWith]
    · rw [b2Refined_def, b2RefinedFinset_def]; congr 1; ext p
      simp [S, isB2Partition_def, isB2PartitionWith_iff_isIntervalWith]
  rw [show PowerSeries.coeff n (if b then calB else calA) = ∑ r ∈ Finset.range n,
      Polynomial.monomial r (if b then (b2Refined n r : ℤ) else (a2Refined n r : ℤ)) by
    cases b <;> simp [calA_def, calB_def], map_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [Polynomial.aeval_monomial, algebraMap_int_eq, eq_intCast, show (if b then (b2Refined n r : ℤ)
      else (a2Refined n r : ℤ)) = ((if b then b2Refined n r else a2Refined n r : ℕ) : ℤ) by
    cases b <;> rfl, Int.cast_natCast, ← hcard r hr, show (∑ p ∈ S with nonCompulsoryCount p = r,
      z ^ nonCompulsoryCount p) = ∑ _p ∈ S.filter (fun p ↦ nonCompulsoryCount p = r), z ^ r from
    Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2], Finset.sum_const,
    nsmul_eq_mul]
private theorem sum_S_eq_tsum_fiber {α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    (b : Bool) (n : ℕ) (f : Nat.Partition n → α) (g : {ω : Omega b // omegaWeight ω = n} → α)
    (hfg : ∀ p : {p : Nat.Partition n // ∃ l k, IsIntervalWith b l k p},
      g ((omegaFiberEquiv b n).symm p) = f p.1) :
    (∑ p ∈ Finset.univ.filter (fun p : Nat.Partition n ↦ ∃ l k, IsIntervalWith b l k p), f p) =
      ∑' ω : omegaWeight (b := b) ⁻¹' {n}, g ω := by
  let S := Finset.univ.filter fun p : Nat.Partition n ↦ ∃ l k, IsIntervalWith b l k p
  have h2 : (∑ p : S, f p.1) = ∑ p : {p : Nat.Partition n // ∃ l k, IsIntervalWith b l k p},
      f p.1 := Fintype.sum_equiv (Equiv.subtypeEquivRight fun p ↦ by simp [S]) _ _ fun _ ↦ rfl
  have h3 : (∑' ω : {ω : Omega b // omegaWeight ω = n}, g ω) =
      ∑ p : {p : Nat.Partition n // ∃ l k, IsIntervalWith b l k p}, f p.1 := by
    rw [← (omegaFiberEquiv b n).symm.tsum_eq, tsum_fintype]
    exact Finset.sum_congr rfl fun p _ ↦ hfg p
  rw [(Finset.sum_coe_sort S f).symm, h2]; exact h3.symm
private theorem summable_norm_intervalEval {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (b : Bool) {z q : 𝕜} (hq : ‖q‖ < 1) (hzq : ‖z * q ^ 2‖ < 1) : Summable fun n : ℕ ↦
      ‖Polynomial.aeval z (PowerSeries.coeff n (if b then calB else calA)) * q ^ n‖ := by
  have hω := (summable_norm_omegaTerm b hq hzq).hasSum.tsum_fiberwise (omegaWeight (b := b))
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hω.summable
  rw [aeval_coeff_cal b z n, Finset.sum_mul]; refine (norm_sum_le _ _).trans_eq ?_
  exact sum_S_eq_tsum_fiber b n (fun p ↦ ‖z ^ nonCompulsoryCount p * q ^ n‖)
    (fun ω ↦ ‖omegaTerm z q ω.1‖) fun p ↦ congrArg norm (omegaTerm_eq b z q n p)
private theorem intervalEval_tsum_sliceParam {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (b : Bool) {z q : 𝕜} (hq : ‖q‖ < 1) (hzq : ‖z * q ^ 2‖ < 1) :
    (∑' n : ℕ, Polynomial.aeval z (PowerSeries.coeff n (if b then calB else calA)) * q ^ n) =
      ∑' p : SliceParam, TauCeti.qPochhammer (-z * q ^ (2 * p.1.2 + 1)) (q ^ 2)
        (oddLenOf b p.1.1 p.1.2) / TauCeti.qPochhammer (z * q ^ (2 * p.1.2)) (q ^ 2)
        (p.1.1 - p.1.2) * q ^ (2 * p.1.2 + p.1.1 - 1) := by
  have hsum_ω : Summable (omegaTerm z q : Omega b → 𝕜) := (summable_norm_omegaTerm b hq hzq).of_norm
  have hfiber : ∀ n : ℕ, Polynomial.aeval z (PowerSeries.coeff n (if b then calB else calA)) *
        q ^ n = ∑' ω : omegaWeight (b := b) ⁻¹' {n}, omegaTerm z q ω.1 := fun n ↦ by
    rw [aeval_coeff_cal b z n, Finset.sum_mul]
    exact sum_S_eq_tsum_fiber b n (fun p ↦ z ^ nonCompulsoryCount p * q ^ n)
      (fun ω ↦ omegaTerm z q ω.1) fun p ↦ omegaTerm_eq b z q n p
  have hfib_sum : ∀ p : SliceParam, Summable (fun eo ↦ omegaTerm z q ⟨p, eo⟩) := fun p ↦
    (hasSum_eoTerm hq hzq p.2.2.1 (2 * p.1.2 + p.1.1 - 1) (p.1.1 - p.1.2)
      (oddLenOf b p.1.1 p.1.2)).1.of_norm
  rw [tsum_congr hfiber, (hsum_ω.hasSum.tsum_fiberwise (omegaWeight (b := b))).tsum_eq,
    hsum_ω.tsum_sigma' hfib_sum]
  exact tsum_congr fun p ↦ (hasSum_eoTerm hq hzq p.2.2.1 (2 * p.1.2 + p.1.1 - 1)
    (p.1.1 - p.1.2) (oddLenOf b p.1.1 p.1.2)).2.tsum_eq
private theorem sliceParam_symm_term {𝕜 : Type*} [NormedField 𝕜] (b : Bool) (z q : 𝕜)
    (km : ℕ × ℕ) : let p := sliceParamEquiv.symm km
    TauCeti.qPochhammer (-z * q ^ (2 * p.1.2 + 1)) (q ^ 2) (oddLenOf b p.1.1 p.1.2) /
      TauCeti.qPochhammer (z * q ^ (2 * p.1.2)) (q ^ 2) (p.1.1 - p.1.2) *
        q ^ (2 * p.1.2 + p.1.1 - 1) =
      TauCeti.qPochhammer (-z * q ^ (2 * (km.1 + 1) + 1)) (q ^ 2) (if b then km.2 + 1 else km.2) /
        TauCeti.qPochhammer (z * q ^ (2 * (km.1 + 1))) (q ^ 2) (km.2 + 1) *
          q ^ (3 * (km.1 + 1) + km.2) := by
  change TauCeti.qPochhammer (-z * q ^ (2 * (km.1 + 1) + 1)) (q ^ 2)
      (oddLenOf b (km.1 + km.2 + 2) (km.1 + 1)) / TauCeti.qPochhammer (z * q ^ (2 * (km.1 + 1)))
      (q ^ 2) (km.1 + km.2 + 2 - (km.1 + 1)) * q ^ (2 * (km.1 + 1) + (km.1 + km.2 + 2) - 1) = _
  rw [show km.1 + km.2 + 2 - (km.1 + 1) = km.2 + 1 by omega, show oddLenOf b (km.1 + km.2 + 2)
    (km.1 + 1) = if b then km.2 + 1 else km.2 by cases b <;> simp [oddLenOf] <;> omega,
    show 2 * (km.1 + 1) + (km.1 + km.2 + 2) - 1 = 3 * (km.1 + 1) + km.2 by omega]
private theorem intervalEval_eq_tsum {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] (b : Bool)
    {z q : 𝕜} (hq : ‖q‖ < 1) (hzq : ‖z * q ^ 2‖ < 1) :
    (∑' n : ℕ, Polynomial.aeval z (PowerSeries.coeff n (if b then calB else calA)) * q ^ n) =
      ∑' k : ℕ, ∑' m : ℕ, TauCeti.qPochhammer (-z * q ^ (2 * (k + 1) + 1)) (q ^ 2)
        (if b then m + 1 else m) / TauCeti.qPochhammer (z * q ^ (2 * (k + 1))) (q ^ 2) (m + 1) *
        q ^ (3 * (k + 1) + m) := by
  rw [intervalEval_tsum_sliceParam b hq hzq]
  let F : ℕ × ℕ → 𝕜 := fun km ↦ TauCeti.qPochhammer (-z * q ^ (2 * (km.1 + 1) + 1)) (q ^ 2)
    (if b then km.2 + 1 else km.2) / TauCeti.qPochhammer (z * q ^ (2 * (km.1 + 1))) (q ^ 2)
    (km.2 + 1) * q ^ (3 * (km.1 + 1) + km.2)
  let C : ℝ := Real.exp (‖z * q ^ 2‖ * ‖q‖ / (1 - ‖q‖ ^ 2) +
    ‖z * q ^ 2‖ / ((1 - ‖z * q ^ 2‖) * (1 - ‖q‖ ^ 2)))
  have hF_norm : Summable fun km : ℕ × ℕ ↦ ‖F km‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun km ↦ ?_)
      (summable_km_bound C (norm_nonneg q) hq)
    let p := sliceParamEquiv.symm km
    have hF_eq : F km = ∑' eo, eoTerm z q p.1.2 (2 * p.1.2 + p.1.1 - 1) (p.1.1 - p.1.2)
        (oddLenOf b p.1.1 p.1.2) eo := by
      rw [(hasSum_eoTerm hq hzq p.2.2.1 (2 * p.1.2 + p.1.1 - 1) (p.1.1 - p.1.2)
        (oddLenOf b p.1.1 p.1.2)).2.tsum_eq]; exact (sliceParam_symm_term b z q km).symm
    rw [hF_eq]
    refine (norm_tsum_le_tsum_norm (hasSum_eoTerm hq hzq p.2.2.1 _ _ _).1).trans ?_
    have hle := tsum_norm_eoTerm_le hq hzq p.2.2.1 (2 * p.1.2 + p.1.1 - 1)
      (p.1.1 - p.1.2) (oddLenOf b p.1.1 p.1.2)
    have hbase : 2 * p.1.2 + p.1.1 - 1 = 3 * (km.1 + 1) + km.2 := by
      dsimp [p, sliceParamEquiv]; omega
    conv_rhs at hle => rw [hbase]
    exact hle
  rw [← sliceParamEquiv.symm.tsum_eq, tsum_congr fun km ↦ sliceParam_symm_term b z q km]
  have hF_sum : Summable F := hF_norm.of_norm
  exact hF_sum.tsum_prod' fun k ↦ hF_sum.comp_injective (fun m₁ m₂ h ↦ (Prod.mk.inj h).2)

/-- Absolute summability of `calAEval z q` for `‖q‖ < 1` and `‖z * q ^ 2‖ < 1`. -/
theorem summable_norm_calAEval {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {z q : 𝕜}
    (hq : ‖q‖ < 1) (hzq : ‖z * q ^ 2‖ < 1) :
    Summable fun n : ℕ ↦ ‖Polynomial.aeval z (PowerSeries.coeff n calA) * q ^ n‖ :=
  summable_norm_intervalEval false hq hzq

/-- Summability of `calAEval z q` for `‖q‖ < 1` and `‖z * q ^ 2‖ < 1`. -/
theorem summable_calAEval {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {z q : 𝕜}
    (hq : ‖q‖ < 1) (hzq : ‖z * q ^ 2‖ < 1) :
    Summable fun n : ℕ ↦ Polynomial.aeval z (PowerSeries.coeff n calA) * q ^ n :=
  (summable_norm_calAEval hq hzq).of_norm

/-- Absolute summability of `calBEval z q` for `‖q‖ < 1` and `‖z * q ^ 2‖ < 1`. -/
theorem summable_norm_calBEval {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {z q : 𝕜}
    (hq : ‖q‖ < 1) (hzq : ‖z * q ^ 2‖ < 1) :
    Summable fun n : ℕ ↦ ‖Polynomial.aeval z (PowerSeries.coeff n calB) * q ^ n‖ :=
  summable_norm_intervalEval true hq hzq

/-- Summability of `calBEval z q` for `‖q‖ < 1` and `‖z * q ^ 2‖ < 1`. -/
theorem summable_calBEval {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {z q : 𝕜}
    (hq : ‖q‖ < 1) (hzq : ‖z * q ^ 2‖ < 1) :
    Summable fun n : ℕ ↦ Polynomial.aeval z (PowerSeries.coeff n calB) * q ^ n :=
  (summable_norm_calBEval hq hzq).of_norm

/-- Bivariate `q`-Pochhammer series formula for `calAEval z q` (`eq zA-def`). -/
theorem calAEval_eq_tsum {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {z q : 𝕜}
    (hq : ‖q‖ < 1) (hzq : ‖z * q ^ 2‖ < 1) : calAEval z q =
      ∑' k : ℕ, ∑' m : ℕ, TauCeti.qPochhammer (-z * q ^ (2 * (k + 1) + 1)) (q ^ 2) m /
        TauCeti.qPochhammer (z * q ^ (2 * (k + 1))) (q ^ 2) (m + 1) * q ^ (3 * (k + 1) + m) :=
  intervalEval_eq_tsum false hq hzq

/-- Bivariate `q`-Pochhammer series formula for `calBEval z q` (`eq zB-def`). -/
theorem calBEval_eq_tsum {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {z q : 𝕜}
    (hq : ‖q‖ < 1) (hzq : ‖z * q ^ 2‖ < 1) : calBEval z q =
      ∑' k : ℕ, ∑' m : ℕ, TauCeti.qPochhammer (-z * q ^ (2 * (k + 1) + 1)) (q ^ 2) (m + 1) /
        TauCeti.qPochhammer (z * q ^ (2 * (k + 1))) (q ^ 2) (m + 1) * q ^ (3 * (k + 1) + m) :=
  intervalEval_eq_tsum true hq hzq

private theorem calEval_intCast {𝕜 : Type*} [NormedField 𝕜] (f : PowerSeries (Polynomial ℤ))
    (g : PowerSeries ℤ) (k : ℤ) (h : PowerSeries.map (Polynomial.evalRingHom k) f = g) (q : 𝕜) :
    (∑' n : ℕ, Polynomial.aeval (k : 𝕜) (PowerSeries.coeff n f) * q ^ n) =
      ∑' n : ℕ, ((PowerSeries.coeff n g : ℤ) : 𝕜) * q ^ n := by
  refine tsum_congr fun n ↦ ?_
  have hc : Polynomial.eval k (PowerSeries.coeff n f) = PowerSeries.coeff n g := by
    simpa only [PowerSeries.coeff_map, Polynomial.coe_evalRingHom] using congrArg
      (PowerSeries.coeff n) h
  rw [Polynomial.aeval_def, ← eq_intCast (algebraMap ℤ 𝕜) k, Polynomial.eval₂_hom, eq_intCast, hc]

/-- Specialization of `calAEval` at `z = 1`. -/
theorem calAEval_one {𝕜 : Type*} [NormedField 𝕜] (q : 𝕜) : calAEval (1 : 𝕜) q =
    ∑' n : ℕ, (a2 n : 𝕜) * q ^ n := by rw [calAEval_def, show (1 : 𝕜) = ((1 : ℤ) : 𝕜) from
  Int.cast_one.symm, calEval_intCast calA genA2 1 map_eval_one_calA q]; simp

/-- Specialization of `calBEval` at `z = 1`. -/
theorem calBEval_one {𝕜 : Type*} [NormedField 𝕜] (q : 𝕜) : calBEval (1 : 𝕜) q =
    ∑' n : ℕ, (b2 n : 𝕜) * q ^ n := by rw [calBEval_def, show (1 : 𝕜) = ((1 : ℤ) : 𝕜) from
  Int.cast_one.symm, calEval_intCast calB genB2 1 map_eval_one_calB q]; simp

/-- Specialization of `calAEval` at `z = -1`. -/
theorem calAEval_neg_one {𝕜 : Type*} [NormedField 𝕜] (q : 𝕜) : calAEval (-1 : 𝕜) q =
    ∑' n : ℕ, (a2Signed n : 𝕜) * q ^ n := by rw [calAEval_def, show (-1 : 𝕜) = ((-1 : ℤ) : 𝕜) from
  by norm_num, calEval_intCast calA genA2Signed (-1) map_eval_neg_one_calA q]; simp

/-- Specialization of `calBEval` at `z = -1`. -/
theorem calBEval_neg_one {𝕜 : Type*} [NormedField 𝕜] (q : 𝕜) : calBEval (-1 : 𝕜) q =
    ∑' n : ℕ, (b2Signed n : 𝕜) * q ^ n := by rw [calBEval_def, show (-1 : 𝕜) = ((-1 : ℤ) : 𝕜) from
  by norm_num, calEval_intCast calB genB2Signed (-1) map_eval_neg_one_calB q]; simp

/-- Uniqueness of formal `ℤ`-power series from agreement of convergent sums near `0` in `ℝ`. -/
theorem powerSeries_int_eq_of_tsum_eq {f g : PowerSeries ℤ} {r : ℝ} (hr : 0 < r)
    (hf : Summable fun n : ℕ ↦ ‖((PowerSeries.coeff n f : ℤ) : ℝ)‖ * r ^ n)
    (hg : Summable fun n : ℕ ↦ ‖((PowerSeries.coeff n g : ℤ) : ℝ)‖ * r ^ n)
    (heq : ∀ q : ℝ, |q| < r → ∑' n : ℕ, ((PowerSeries.coeff n f : ℤ) : ℝ) * q ^ n =
      ∑' n : ℕ, ((PowerSeries.coeff n g : ℤ) : ℝ) * q ^ n) : f = g := by
  let pf := FormalMultilinearSeries.ofScalars ℝ fun n ↦ ((PowerSeries.coeff n f : ℤ) : ℝ)
  let pg := FormalMultilinearSeries.ofScalars ℝ fun n ↦ ((PowerSeries.coeff n g : ℤ) : ℝ)
  have hrn : (r.toNNReal : ℝ) = r := Real.coe_toNNReal r hr.le
  have hrf : (r.toNNReal : ℝ≥0∞) ≤ pf.radius := pf.le_radius_of_summable_norm
    (by simpa [pf, hrn] using hf)
  have hrg : (r.toNNReal : ℝ≥0∞) ≤ pg.radius := pg.le_radius_of_summable_norm
    (by simpa [pg, hrn] using hg)
  have hpf := pf.hasFPowerSeriesOnBall (lt_of_lt_of_le (ENNReal.coe_pos.mpr
    (Real.toNNReal_pos.mpr hr)) hrf)
  have hpg := pg.hasFPowerSeriesOnBall (lt_of_lt_of_le (ENNReal.coe_pos.mpr
    (Real.toNNReal_pos.mpr hr)) hrg)
  have hev : ∀ᶠ q in nhds (0 : ℝ), pf.sum q = pg.sum q := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with q hq
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hq
    change FormalMultilinearSeries.ofScalarsSum _ q = FormalMultilinearSeries.ofScalarsSum _ q
    rw [FormalMultilinearSeries.ofScalars_sum_eq, FormalMultilinearSeries.ofScalars_sum_eq]
    simpa only [smul_eq_mul] using heq q hq
  have hpeq := hpf.hasFPowerSeriesAt.eq_formalMultilinearSeries_of_eventually hpg.hasFPowerSeriesAt
    hev
  ext n; exact Int.cast_injective (congrFun (FormalMultilinearSeries.ofScalars_series_injective
    ℝ ℝ hpeq) n)

end Analytic

end Papers.arxiv_2606_11011
