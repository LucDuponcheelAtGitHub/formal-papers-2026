module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasem Hamoud, Duaa Abdullah, "Analysis of
   the Density of Words under Morphism $\{a,b\}$", arXiv:2601.06150 (v2),
   https://arxiv.org/abs/2601.06150. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Vector.Defs
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.Order.Bounds.Defs
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.MetricSpace.PiNat
public import Mathlib.Topology.MetricSpace.Ultra.Basic

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Preliminaries: Partition Words, Subsequences, Generating Series, and Word Ultrametrics

This module formalizes the preliminary definitions, combinatorial identities, generating series,
and ultrametric word-space foundations from Section 2 of Jasem Hamoud and Duaa Abdullah,
*"Analysis of the Density of Words under Morphism $\{a,b\}$"* (`arXiv:2601.06150v2`), under standard
Lean axioms.

## Main declarations

- **Partition words and restricted-growth characterizations**:
  `HasOrderedFirstOccurrences`, `HasIndexUpperBound`, `IsPartitionWord`,
  `isPartitionWord_iff_restrictedGrowth`, `isPartitionWord_iff_le_prefixMax_add_one`,
  `IsPartitionWord.hasIndexUpperBound`, `partitionWordCounterexample`,
  `partitionWordCounterexample_hasIndexUpperBound`,
  `not_hasOrderedFirstOccurrences_partitionWordCounterexample`,
  `not_isPartitionWord_partitionWordCounterexample`,
  `hasOrderedFirstOccurrences_singleton`, `not_hasIndexUpperBound_singleton_two`, and
  `isPartitionWord_witness`.
- **Indexed subsequences**:
  `IsIndexedSubsequence`, `IsIndexedSubsequence.refl`, `IsIndexedSubsequence.trans`,
  `IsIndexedSubsequence.of_subset`, `isIndexedSubsequence_univ_iff`, and
  `isIndexedSubsequence_even_witness`.
- **Enumeration of finite words of fixed length**:
  `equivWordsOfLength`, `card_wordsOfLength`, `card_wordsOfLength_eq_natCard_pow`,
  `card_wordsOfLength_fin`, and `card_vector_fin`.
- **Fibonacci generating series and analytic real generating function**:
  `fibPowerSeries`, `one_sub_X_sub_X_sq_mul_fibPowerSeries`,
  `fibPowerSeries_mul_one_sub_X_sub_X_sq`, `fibPowerSeries_eq_X_mul_inv`,
  `hasSum_fib_mul_pow`, `hasSum_fib_mul_pow_nat`, and `tsum_fib_mul_pow`.
- **Infinite word ultrametric space and nested open balls**:
  `InfiniteWordSpace`, `instMetricSpaceInfiniteWordSpace`,
  `instIsUltrametricDistInfiniteWordSpace`, `instCompleteSpaceInfiniteWordSpace`,
  `isLeast_firstDiff_of_ne`, `dist_infiniteWordSpace_eq_two_zpow_of_ne`,
  `dist_infiniteWordSpace_eq_half_pow_of_ne`, `tendsto_infiniteWordSpace_iff`,
  `IsOpenWordBall`, `ball_infiniteWordSpace_inter_nonempty_iff`,
  `openWordBall_inter_nonempty_iff`, `openWordBall_inter_nonempty_witness`, and
  `openWordBall_disjoint_witness`.
- **Dynamical base-$b$ expansion coding**:
  `baseExpansionMap`, `Ico_zero_one_eq_iUnion_baseSubinterval`,
  `pairwise_disjoint_baseSubinterval`, `baseExpansionDigit`, `baseExpansionWord`,
  `baseExpansionWord_lt`, and `baseExpansionWord_eq_iff_iterate_mem`.

## Source correspondence

Corresponds to `Main.tex` (`arXiv:2601.06150v2`), Section 2
(`\label{sec2}`, lines 129–181):
- Lines 133–137 (dynamical greedy base-$b$ expansion $T_b(y) = \{by\}$ and symbolic coding):
  `baseExpansionMap`, `Ico_zero_one_eq_iUnion_baseSubinterval`,
  `pairwise_disjoint_baseSubinterval`, `baseExpansionDigit`, `baseExpansionWord`,
  `baseExpansionWord_lt`, `baseExpansionWord_eq_iff_iterate_mem`.
- Definition 1 (`\label{defpren1}`, lines 139–141): `HasOrderedFirstOccurrences`,
  `HasIndexUpperBound`, `IsPartitionWord`, `isPartitionWord_iff_restrictedGrowth`,
  `isPartitionWord_iff_le_prefixMax_add_one`, `IsPartitionWord.hasIndexUpperBound`,
  `partitionWordCounterexample`, `not_hasOrderedFirstOccurrences_partitionWordCounterexample`,
  `not_isPartitionWord_partitionWordCounterexample`, `isPartitionWord_witness`.
- Definition 2 (`\label{defpren2}`, lines 143–145): `IsIndexedSubsequence`,
  `IsIndexedSubsequence.refl`, `IsIndexedSubsequence.trans`, `isIndexedSubsequence_univ_iff`,
  `isIndexedSubsequence_even_witness`.
- Lemma 2.1 (`\label{lemmageneraten1}`, lines 149–151): `equivWordsOfLength`,
  `card_wordsOfLength`, `card_wordsOfLength_fin`, `card_vector_fin`.
- Equation (1) (`\label{eqq1lemmageneraten1}`, lines 153–157): `fibPowerSeries`,
  `one_sub_X_sub_X_sq_mul_fibPowerSeries`, `fibPowerSeries_eq_X_mul_inv`,
  `hasSum_fib_mul_pow`, `tsum_fib_mul_pow`.
- Infinite word ultrametric $(A^{\mathbb{N}}, d)$ and Lemma 2.2 (`\label{lemmageneraten2}`,
  lines 159–175): `InfiniteWordSpace`, `dist_infiniteWordSpace_eq_two_zpow_of_ne`,
  `isLeast_firstDiff_of_ne`, `IsOpenWordBall`, `ball_infiniteWordSpace_inter_nonempty_iff`,
  `openWordBall_inter_nonempty_iff`, `openWordBall_inter_nonempty_witness`,
  `openWordBall_disjoint_witness`.

## Formalization Notes

In `Main.tex` (`arXiv:2601.06150v2`), Definition 1
(`\label{defpren1}`, lines 139–141) defines a word $w = w_1 \cdots w_n$ over an ordered integer
alphabet to have ordered first occurrences (`i < j` implies the first occurrence of `i` precedes
that of `j`), and then states *"Equivalently, each letter satisfies $w_k \le k$ for all
$1 \le k \le n$."* Under the standard restricted-growth / partition-word convention of Heubach
and Mansour (2009), a partition word is a word over positive integers whose letters form an
initial segment $\{1, \dots, m\}$ with ordered first occurrences (`IsPartitionWord`), which is
equivalent to $w_1 = 1$ and $1 \le w_k \le 1 + \max_{1 \le r < k} w_r$
(`isPartitionWord_iff_le_prefixMax_add_one`). While every partition word satisfies $w_k \le k$
(`IsPartitionWord.hasIndexUpperBound`), the converse fails even for positive-integer words
surjective onto $\{1, \dots, m\}$: the word $w = [1, 1, 3, 2]$ (`partitionWordCounterexample`)
satisfies $1 \le w_k \le k$ for $1 \le k \le 4$ and has image $\{1, 2, 3\}$, yet $3$ first occurs
before $2$. Without initial-segment normalization, the singleton word $[2]$ satisfies ordered
first occurrences trivially while violating $w_1 \le 1$.
-/

@[expose] public section

namespace Papers.arxiv_2601_06150

/-! ### 1. Partition Words and Restricted-Growth Characterizations -/

/-- A finite integer word `w : List ℤ` has ordered first occurrences if whenever `i < j` both
occur in `w`, the index of the first occurrence of `i` strictly precedes that of `j`. -/
def HasOrderedFirstOccurrences (w : List ℤ) : Prop :=
  ∀ i j : ℤ, i < j → i ∈ w → j ∈ w → w.idxOf i < w.idxOf j

/-- Definitional unfolding of `HasOrderedFirstOccurrences`. -/
theorem hasOrderedFirstOccurrences_def (w : List ℤ) :
    HasOrderedFirstOccurrences w =
      (∀ i j : ℤ, i < j → i ∈ w → j ∈ w → w.idxOf i < w.idxOf j) :=
  rfl

/-- Logical characterization of `HasOrderedFirstOccurrences`. -/
@[simp, grind =]
theorem hasOrderedFirstOccurrences_iff {w : List ℤ} :
    HasOrderedFirstOccurrences w ↔
      ∀ i j : ℤ, i < j → i ∈ w → j ∈ w → w.idxOf i < w.idxOf j :=
  Iff.rfl

/-- A finite integer word `w : List ℤ` satisfies the 1-indexed position upper bound if every
0-based entry `w[k]` (`0 ≤ k < w.length`, corresponding to 1-based index `k + 1`) satisfies
`w[k] ≤ k + 1`. -/
def HasIndexUpperBound (w : List ℤ) : Prop :=
  ∀ k : ℕ, (hk : k < w.length) → w[k] ≤ (k : ℤ) + 1

/-- Definitional unfolding of `HasIndexUpperBound`. -/
theorem hasIndexUpperBound_def (w : List ℤ) :
    HasIndexUpperBound w = (∀ k : ℕ, (hk : k < w.length) → w[k] ≤ (k : ℤ) + 1) :=
  rfl

/-- Logical characterization of `HasIndexUpperBound`. -/
@[simp, grind =]
theorem hasIndexUpperBound_iff {w : List ℤ} :
    HasIndexUpperBound w ↔ ∀ k : ℕ, (hk : k < w.length) → w[k] ≤ (k : ℤ) + 1 :=
  Iff.rfl

/-- A finite integer word `w : List ℤ` is a partition word (restricted-growth word over positive
integers) if all entries are positive integers, the set of entries is downward closed in
$\mathbb{Z}_{\ge 1}$ (hence forms an initial segment $\{1, \dots, m\}$), and first occurrences of
distinct letters appear in strictly increasing numerical order. -/
def IsPartitionWord (w : List ℤ) : Prop :=
  (∀ x ∈ w, 1 ≤ x) ∧
    (∀ x ∈ w, ∀ y : ℤ, 1 ≤ y → y < x → y ∈ w) ∧
    HasOrderedFirstOccurrences w

/-- Definitional unfolding of `IsPartitionWord`. -/
theorem isPartitionWord_def (w : List ℤ) :
    IsPartitionWord w =
      ((∀ x ∈ w, 1 ≤ x) ∧
        (∀ x ∈ w, ∀ y : ℤ, 1 ≤ y → y < x → y ∈ w) ∧
        HasOrderedFirstOccurrences w) :=
  rfl

/-- Logical characterization of `IsPartitionWord`. -/
@[simp, grind =]
theorem isPartitionWord_iff {w : List ℤ} :
    IsPartitionWord w ↔
      (∀ x ∈ w, 1 ≤ x) ∧
        (∀ x ∈ w, ∀ y : ℤ, 1 ≤ y → y < x → y ∈ w) ∧
        HasOrderedFirstOccurrences w :=
  Iff.rfl

private theorem idxOf_le_of_getElem_eq {α : Type*} [BEq α] [LawfulBEq α]
    {w : List α} {k : ℕ} (hk : k < w.length) {x : α} (hx : w[k] = x) :
    w.idxOf x ≤ k := by
  induction w generalizing k with
  | nil => cases hk
  | cons a l ih =>
    rw [List.idxOf_cons]
    cases k with
    | zero =>
      simp only [List.getElem_cons_zero] at hx
      subst hx
      simp
    | succ k' =>
      simp only [List.getElem_cons_succ] at hx
      by_cases hax : (a == x) = true
      · simp [hax]
      · simp only [hax]
        exact Nat.succ_le_succ (ih (Nat.lt_of_succ_lt_succ hk) hx)

/-- Stepwise restricted-growth characterization of `IsPartitionWord`: a word `w : List ℤ` is a
partition word if and only if every entry `w[k]` is at least `1` (with `w[0] = 1` when nonempty)
and every positive integer `y < w[k]` already occurs at some strictly earlier position `r < k`. -/
theorem isPartitionWord_iff_restrictedGrowth {w : List ℤ} :
    IsPartitionWord w ↔
      ∀ k : ℕ, (hk : k < w.length) →
        (k = 0 → w[k] = 1) ∧ 1 ≤ w[k] ∧
          ∀ y : ℤ, 1 ≤ y → y < w[k] → ∃ r : ℕ, ∃ hr : r < k, w[r]'(hr.trans hk) = y := by
  constructor
  · rintro ⟨hpos, hseg, hord⟩ k hk
    have hmem : w[k] ∈ w := List.getElem_mem hk
    have h1 : 1 ≤ w[k] := hpos w[k] hmem
    have hprev :
        ∀ y : ℤ, 1 ≤ y → y < w[k] → ∃ r : ℕ, ∃ hr : r < k, w[r]'(hr.trans hk) = y := by
      intro y hy1 hyw
      have hymem : y ∈ w := hseg w[k] hmem y hy1 hyw
      have hlt : w.idxOf y < w.idxOf w[k] := hord y w[k] hyw hymem hmem
      have hwk : w.idxOf w[k] ≤ k := idxOf_le_of_getElem_eq hk rfl
      refine ⟨w.idxOf y, lt_of_lt_of_le hlt hwk, ?_⟩
      exact List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hymem)
    refine ⟨?_, h1, hprev⟩
    rintro rfl
    by_contra hne
    have hgt : 1 < w[0] := lt_of_le_of_ne h1 (Ne.symm hne)
    obtain ⟨r, hr, -⟩ := hprev 1 le_rfl hgt
    exact Nat.not_lt_zero r hr
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
      exact (h k hk).2.1
    · intro x hx y hy1 hyx
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
      obtain ⟨r, hr, rfl⟩ := (h k hk).2.2 y hy1 hyx
      exact List.getElem_mem (hr.trans hk)
    · rw [hasOrderedFirstOccurrences_iff]
      intro i j hij hi hj
      have hkj : w.idxOf j < w.length := List.idxOf_lt_length_iff.mpr hj
      have hwj : w[w.idxOf j] = j := List.getElem_idxOf hkj
      obtain ⟨ki, hki, rfl⟩ := List.getElem_of_mem hi
      have hi1 : 1 ≤ w[ki] := (h ki hki).2.1
      have hij' : w[ki] < w[w.idxOf j] := hij.trans_eq hwj.symm
      obtain ⟨r, hr, hwr⟩ := (h (w.idxOf j) hkj).2.2 w[ki] hi1 hij'
      exact lt_of_le_of_lt (idxOf_le_of_getElem_eq (hr.trans hkj) hwr) hr

private theorem le_foldr_max_zero_of_mem {l : List ℤ} {x : ℤ} (hx : x ∈ l) :
    x ≤ l.foldr max 0 := by
  induction l with
  | nil => cases hx
  | cons a t ih =>
    simp only [List.mem_cons] at hx
    simp only [List.foldr_cons]
    rcases hx with rfl | hxt
    · exact le_max_left x (t.foldr max 0)
    · exact (ih hxt).trans (le_max_right a (t.foldr max 0))

private theorem nonneg_foldr_max_zero (l : List ℤ) : 0 ≤ l.foldr max 0 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldr_cons]
    exact ih.trans (le_max_right a (t.foldr max 0))

private theorem foldr_max_zero_append_singleton (l : List ℤ) (a : ℤ) :
    (l ++ [a]).foldr max 0 = max (l.foldr max 0) a := by
  induction l with
  | nil => simp [max_comm]
  | cons b t ih =>
    simp only [List.cons_append, List.foldr_cons, ih, max_assoc]

/-- Prefix-maximum restricted-growth characterization of `IsPartitionWord`: a word `w : List ℤ` is
a partition word if and only if each entry `w[k]` satisfies `1 ≤ w[k] ≤ M_k + 1`, where
`M_k = (w.take k).foldr max 0` is the maximum of the preceding entries (or `0` when `k = 0`). -/
theorem isPartitionWord_iff_le_prefixMax_add_one {w : List ℤ} :
    IsPartitionWord w ↔
      ∀ k : ℕ, (hk : k < w.length) → 1 ≤ w[k] ∧ w[k] ≤ (w.take k).foldr max 0 + 1 := by
  rw [isPartitionWord_iff_restrictedGrowth]
  constructor
  · intro h k hk
    refine ⟨(h k hk).2.1, ?_⟩
    by_contra! hgt
    have hM0 : 0 ≤ (w.take k).foldr max 0 := nonneg_foldr_max_zero (w.take k)
    obtain ⟨r, hr, hwr⟩ :=
      (h k hk).2.2 ((w.take k).foldr max 0 + 1) (by omega) hgt
    have hlen : r < (w.take k).length := by simp [hr, hr.trans hk]
    have hmem : w[r]'(hr.trans hk) ∈ w.take k := by
      simpa using List.getElem_mem hlen
    have hle : w[r]'(hr.trans hk) ≤ (w.take k).foldr max 0 := le_foldr_max_zero_of_mem hmem
    omega
  · intro h
    have hsurj :
        ∀ k : ℕ, (hk : k ≤ w.length) → ∀ y : ℤ, 1 ≤ y → y ≤ (w.take k).foldr max 0 →
          ∃ r : ℕ, ∃ hr : r < k, w[r]'(lt_of_lt_of_le hr hk) = y := by
      intro k
      induction k with
      | zero =>
        intro _ y hy1 hy0
        simp at hy0
        omega
      | succ k ih =>
        intro hk y hy1 hyM
        have hlt : k < w.length := Nat.lt_of_succ_le hk
        have htake : w.take (k + 1) = w.take k ++ [w[k]] := (List.take_concat_get' w k hlt).symm
        rw [htake, foldr_max_zero_append_singleton] at hyM
        by_cases hyk : y ≤ (w.take k).foldr max 0
        · obtain ⟨r, hr, hwr⟩ := ih (le_of_lt hlt) y hy1 hyk
          exact ⟨r, Nat.lt_succ_of_lt hr, hwr⟩
        · have hwk_le : w[k] ≤ (w.take k).foldr max 0 + 1 := (h k hlt).2
          have hy_eq : y = w[k] := by omega
          exact ⟨k, Nat.lt_succ_self k, hy_eq.symm⟩
    intro k hk
    refine ⟨?_, (h k hk).1, ?_⟩
    · rintro rfl
      have h0 := (h 0 hk).1
      have h1 := (h 0 hk).2
      simp at h1
      omega
    · intro y hy1 hyw
      have hwk_le : w[k] ≤ (w.take k).foldr max 0 + 1 := (h k hk).2
      exact hsurj k (le_of_lt hk) y hy1 (by omega)

/-- Every partition word satisfies the pointwise upper bound `w[k] ≤ k + 1` for all
`0 ≤ k < w.length` (corresponding to $w_k \le k$ in 1-based indexing). -/
theorem IsPartitionWord.hasIndexUpperBound {w : List ℤ} (hw : IsPartitionWord w) :
    HasIndexUpperBound w := by
  have hrg := isPartitionWord_iff_restrictedGrowth.mp hw
  rw [hasIndexUpperBound_iff]
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    by_contra! hgt
    obtain ⟨r, hr, hwr⟩ := (hrg k hk).2.2 ((k : ℤ) + 1) (by omega) hgt
    have hrle : w[r]'(hr.trans hk) ≤ (r : ℤ) + 1 := ih r hr (hr.trans hk)
    omega

/-- The integer word `[1, 1, 3, 2]`, which consists of positive integers forming the initial
segment `{1, 2, 3}` and satisfies the pointwise bound $w_k \le k$, but violates ordered first
occurrences since `3` appears at 0-based index `2` before `2` appears at index `3`. -/
def partitionWordCounterexample : List ℤ := [1, 1, 3, 2]

/-- Definitional unfolding of `partitionWordCounterexample`. -/
theorem partitionWordCounterexample_def :
    partitionWordCounterexample = [1, 1, 3, 2] :=
  rfl

/-- Every entry of `partitionWordCounterexample` is a positive integer. -/
theorem partitionWordCounterexample_pos :
    ∀ x ∈ partitionWordCounterexample, 1 ≤ x := by
  decide

/-- The entries of `partitionWordCounterexample` are downward closed in $\mathbb{Z}_{\ge 1}$ (its
alphabet image is the initial segment $\{1, 2, 3\}$). -/
theorem partitionWordCounterexample_initialSegment :
    ∀ x ∈ partitionWordCounterexample, ∀ y : ℤ,
      1 ≤ y → y < x → y ∈ partitionWordCounterexample := by
  intro x hx y hy1 hyx
  simp only [partitionWordCounterexample, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
  omega

/-- The word `partitionWordCounterexample = [1, 1, 3, 2]` satisfies `w[k] ≤ k + 1` at all four
positions. -/
theorem partitionWordCounterexample_hasIndexUpperBound :
    HasIndexUpperBound partitionWordCounterexample := by
  rw [hasIndexUpperBound_iff]
  intro k hk
  simp only [partitionWordCounterexample, List.length_cons, List.length_nil] at hk
  rcases k with _ | _ | _ | _ | k
  · simp [partitionWordCounterexample]
  · simp [partitionWordCounterexample]
  · simp [partitionWordCounterexample]
  · simp [partitionWordCounterexample]
  · omega

/-- The word `partitionWordCounterexample = [1, 1, 3, 2]` does not have ordered first occurrences,
because `2 < 3` both occur while `idxOf 2 = 3` and `idxOf 3 = 2`. -/
theorem not_hasOrderedFirstOccurrences_partitionWordCounterexample :
    ¬ HasOrderedFirstOccurrences partitionWordCounterexample := by
  rw [hasOrderedFirstOccurrences_iff]
  intro h
  have h23 := h 2 3 (by omega) (by decide) (by decide)
  revert h23
  decide

/-- The word `partitionWordCounterexample = [1, 1, 3, 2]` is not a partition word despite having
positive entries onto `{1, 2, 3}` and satisfying `HasIndexUpperBound`. -/
theorem not_isPartitionWord_partitionWordCounterexample :
    ¬ IsPartitionWord partitionWordCounterexample := by
  intro h
  exact not_hasOrderedFirstOccurrences_partitionWordCounterexample h.2.2

/-- Every singleton integer word `[x]` has ordered first occurrences vacuously. -/
theorem hasOrderedFirstOccurrences_singleton (x : ℤ) :
    HasOrderedFirstOccurrences [x] := by
  rw [hasOrderedFirstOccurrences_iff]
  intro i j hij hi hj
  simp only [List.mem_singleton] at hi hj
  omega

/-- The singleton word `[2]` violates `HasIndexUpperBound` at index `0`. -/
theorem not_hasIndexUpperBound_singleton_two :
    ¬ HasIndexUpperBound [2] := by
  rw [hasIndexUpperBound_iff]
  intro h
  have h0 := h 0 (by simp)
  norm_num at h0

/-- Neither `HasOrderedFirstOccurrences` nor `HasIndexUpperBound` implies the other on general
finite integer words `List ℤ`. -/
theorem hasOrderedFirstOccurrences_incomparable_hasIndexUpperBound :
    (¬ ∀ w : List ℤ, HasIndexUpperBound w → HasOrderedFirstOccurrences w) ∧
      (¬ ∀ w : List ℤ, HasOrderedFirstOccurrences w → HasIndexUpperBound w) :=
  ⟨fun h ↦ not_hasOrderedFirstOccurrences_partitionWordCounterexample
      (h partitionWordCounterexample partitionWordCounterexample_hasIndexUpperBound),
   fun h ↦ not_hasIndexUpperBound_singleton_two
      (h [2] (hasOrderedFirstOccurrences_singleton 2))⟩

/-- Non-degenerate positive witness for `IsPartitionWord`: the length-$4$ non-constant word
`[1, 2, 1, 3]` has repeated letter `1` and three blocks `{1, 2, 3}` with ordered first
occurrences. -/
theorem isPartitionWord_witness : IsPartitionWord [1, 2, 1, 3] := by
  rw [isPartitionWord_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    omega
  · intro x hx y hy1 hyx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
    omega
  · rw [hasOrderedFirstOccurrences_iff]
    intro i j hij hi hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi hj
    rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl <;>
      first | omega | decide

/-! ### 2. Indexed Subsequences -/

/-- For sequences `a : I → α` and `b : I' → α` indexed by subsets `I, I' ⊆ ℕ`, `b` is an indexed
subsequence of `a` if there exists a strictly increasing index map `idx : I' → I` such that
`b n = a (idx n)` for every `n : I'`. -/
def IsIndexedSubsequence {α : Type*} {I I' : Set ℕ} (b : I' → α) (a : I → α) : Prop :=
  ∃ idx : I' → I, StrictMono idx ∧ ∀ n : I', b n = a (idx n)

/-- Definitional unfolding of `IsIndexedSubsequence`. -/
theorem isIndexedSubsequence_def {α : Type*} {I I' : Set ℕ} (b : I' → α) (a : I → α) :
    IsIndexedSubsequence b a = (∃ idx : I' → I, StrictMono idx ∧ ∀ n : I', b n = a (idx n)) :=
  rfl

/-- Logical characterization of `IsIndexedSubsequence`. -/
@[simp, grind =]
theorem isIndexedSubsequence_iff {α : Type*} {I I' : Set ℕ} {b : I' → α} {a : I → α} :
    IsIndexedSubsequence b a ↔ ∃ idx : I' → I, StrictMono idx ∧ ∀ n : I', b n = a (idx n) :=
  Iff.rfl

/-- Every indexed sequence is an indexed subsequence of itself. -/
theorem IsIndexedSubsequence.refl {α : Type*} {I : Set ℕ} (a : I → α) :
    IsIndexedSubsequence a a :=
  ⟨id, strictMono_id, fun _ ↦ rfl⟩

/-- The indexed subsequence relation is transitive. -/
theorem IsIndexedSubsequence.trans {α : Type*} {I I' I'' : Set ℕ}
    {c : I'' → α} {b : I' → α} {a : I → α}
    (hcb : IsIndexedSubsequence c b) (hba : IsIndexedSubsequence b a) :
    IsIndexedSubsequence c a := by
  rcases hcb with ⟨idx₁, hmono₁, heq₁⟩
  rcases hba with ⟨idx₂, hmono₂, heq₂⟩
  exact ⟨idx₂ ∘ idx₁, hmono₂.comp hmono₁, fun n ↦ (heq₁ n).trans (heq₂ (idx₁ n))⟩

/-- Restricting an indexed sequence `a : I → α` along an inclusion of index sets `I' ⊆ I` produces
an indexed subsequence. -/
theorem IsIndexedSubsequence.of_subset {α : Type*} {I I' : Set ℕ} (h : I' ⊆ I) (a : I → α) :
    IsIndexedSubsequence (fun n : I' ↦ a (Set.inclusion h n)) a :=
  ⟨Set.inclusion h, fun _ _ hlt ↦ hlt, fun _ ↦ rfl⟩

/-- On the full index set `Set.univ : Set ℕ`, `IsIndexedSubsequence` coincides with existence of a
strictly increasing reindexing `φ : ℕ → ℕ` satisfying `b n = a (φ n)` for all `n`. -/
theorem isIndexedSubsequence_univ_iff {α : Type*} {b a : ℕ → α} :
    IsIndexedSubsequence (fun n : (Set.univ : Set ℕ) ↦ b n.1)
        (fun n : (Set.univ : Set ℕ) ↦ a n.1) ↔
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n : ℕ, b n = a (φ n) := by
  rw [isIndexedSubsequence_iff]
  constructor
  · rintro ⟨idx, hmono, heq⟩
    refine ⟨fun n ↦ (idx ⟨n, trivial⟩).1, ?_, fun n ↦ heq ⟨n, trivial⟩⟩
    intro m n hmn
    exact hmono hmn
  · rintro ⟨φ, hmono, heq⟩
    refine ⟨fun n ↦ ⟨φ n.1, trivial⟩, ?_, fun n ↦ heq n.1⟩
    intro m n hmn
    exact hmono hmn

/-- Non-degenerate witness for `IsIndexedSubsequence`: the even-indexed sequence `n ↦ 2 * n` is a
strictly increasing proper subsequence of `n ↦ n` on `Set.univ : Set ℕ`. -/
theorem isIndexedSubsequence_even_witness :
    IsIndexedSubsequence (fun n : (Set.univ : Set ℕ) ↦ 2 * n.1)
      (fun n : (Set.univ : Set ℕ) ↦ n.1) :=
  (isIndexedSubsequence_univ_iff (b := fun n ↦ 2 * n) (a := fun n ↦ n)).mpr
    ⟨fun n ↦ 2 * n, fun _ _ h ↦ by dsimp only; omega, fun _ ↦ rfl⟩

/-! ### 3. Enumeration of $k$-ary Words of Length $n$ -/

/-- Canonical equivalence between finite words of length `n` over an alphabet `A` and functions
`Fin n → A`. -/
def equivWordsOfLength (A : Type*) (n : ℕ) :
    { w : List A // w.length = n } ≃ (Fin n → A) where
  toFun w i := w.1[i.1]'(i.2.trans_eq w.2.symm)
  invFun f := ⟨List.ofFn f, List.length_ofFn⟩
  left_inv := by
    rintro ⟨w, rfl⟩
    ext1
    simp
  right_inv f := by
    ext i
    simp

/-- Evaluation of `equivWordsOfLength` at position `i : Fin n`. -/
@[simp, grind =]
theorem equivWordsOfLength_apply {A : Type*} {n : ℕ}
    (w : { w : List A // w.length = n }) (i : Fin n) :
    equivWordsOfLength A n w i = w.1[i.1]'(i.2.trans_eq w.2.symm) :=
  rfl

/-- Evaluation of `(equivWordsOfLength A n).symm` on `f : Fin n → A`. -/
@[simp, grind =]
theorem equivWordsOfLength_symm_apply {A : Type*} {n : ℕ} (f : Fin n → A) :
    ((equivWordsOfLength A n).symm f).1 = List.ofFn f :=
  rfl

/-- For any alphabet `A` and length `n : ℕ`, the `Nat.card` of words of length `n` over `A` is
`(Nat.card A) ^ n`. -/
theorem card_wordsOfLength_eq_natCard_pow (A : Type*) (n : ℕ) :
    Nat.card { w : List A // w.length = n } = (Nat.card A) ^ n := by
  rw [Nat.card_congr (equivWordsOfLength A n), Nat.card_fun, Nat.card_fin]

/-- For any `Fintype` alphabet `A` and length `n : ℕ`, the number of words of length `n` over `A`
equals `(Fintype.card A) ^ n`. -/
theorem card_wordsOfLength (A : Type*) [Fintype A] (n : ℕ) :
    Nat.card { w : List A // w.length = n } = (Fintype.card A) ^ n := by
  rw [card_wordsOfLength_eq_natCard_pow, Nat.card_eq_fintype_card]

/-- The number of $k$-ary words of length `n` (over the canonical $k$-letter alphabet `Fin k`) is
`k ^ n`. -/
theorem card_wordsOfLength_fin (k n : ℕ) :
    Nat.card { w : List (Fin k) // w.length = n } = k ^ n := by
  rw [card_wordsOfLength, Fintype.card_fin]

/-- The `Fintype` cardinality of length-`n` vectors `List.Vector (Fin k) n` over `Fin k` is
`k ^ n`. -/
theorem card_vector_fin (k n : ℕ) :
    Fintype.card (List.Vector (Fin k) n) = k ^ n := by
  rw [← Nat.card_eq_fintype_card, ← card_wordsOfLength_fin k n]
  exact Nat.card_congr
    { toFun := fun v ↦ ⟨v.1, v.2⟩
      invFun := fun w ↦ ⟨w.1, w.2⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

/-! ### 4. Generating Series and Analytic Generating Function of Fibonacci Numbers -/

/-- The formal generating power series $\sum_{k \ge 0} F_k X^k = \sum_{k \ge 1} F_k X^k$ of the
Fibonacci sequence over a semiring `R` (since `Nat.fib 0 = 0`). -/
noncomputable def fibPowerSeries (R : Type*) [Semiring R] : PowerSeries R :=
  PowerSeries.mk fun k ↦ (Nat.fib k : R)

/-- Definitional unfolding of `fibPowerSeries`. -/
theorem fibPowerSeries_def (R : Type*) [Semiring R] :
    fibPowerSeries R = PowerSeries.mk fun k ↦ (Nat.fib k : R) :=
  rfl

/-- The `k`-th coefficient of `fibPowerSeries R` is `(Nat.fib k : R)`. -/
@[simp, grind =]
theorem coeff_fibPowerSeries (R : Type*) [Semiring R] (k : ℕ) :
    PowerSeries.coeff k (fibPowerSeries R) = (Nat.fib k : R) :=
  PowerSeries.coeff_mk k _

/-- The constant coefficient of `fibPowerSeries R` vanishes because `Nat.fib 0 = 0`. -/
@[simp]
theorem constantCoeff_fibPowerSeries (R : Type*) [Semiring R] :
    PowerSeries.constantCoeff (fibPowerSeries R) = 0 := by
  simp [fibPowerSeries]

/-- Over any commutative ring `R`, the Fibonacci generating series satisfies the rational
recurrence identity $(1 - X - X^2) \sum_{k \ge 1} F_k X^k = X$. -/
theorem one_sub_X_sub_X_sq_mul_fibPowerSeries (R : Type*) [CommRing R] :
    (1 - PowerSeries.X - PowerSeries.X ^ 2) * fibPowerSeries R = PowerSeries.X := by
  ext n
  have hsplit :
      (1 - PowerSeries.X - PowerSeries.X ^ 2) * fibPowerSeries R =
        fibPowerSeries R - PowerSeries.X * fibPowerSeries R -
          PowerSeries.X ^ 2 * fibPowerSeries R := by
    ring
  rw [hsplit, map_sub, map_sub]
  rcases n with _ | _ | n
  · simp [PowerSeries.coeff_X_pow_mul']
  · simp [PowerSeries.coeff_X_pow_mul']
  · rw [PowerSeries.coeff_succ_X_mul,
      show PowerSeries.coeff (n + 2) (PowerSeries.X ^ 2 * fibPowerSeries R) =
        PowerSeries.coeff n (fibPowerSeries R) from
          PowerSeries.coeff_X_pow_mul (fibPowerSeries R) 2 n]
    simp only [coeff_fibPowerSeries, Nat.fib_add_two, Nat.cast_add, PowerSeries.coeff_X]
    split_ifs with h
    · omega
    · ring

/-- Commuted form $\bigl(\sum_{k \ge 1} F_k X^k\bigr)(1 - X - X^2) = X$ over any commutative
ring `R`. -/
theorem fibPowerSeries_mul_one_sub_X_sub_X_sq (R : Type*) [CommRing R] :
    fibPowerSeries R * (1 - PowerSeries.X - PowerSeries.X ^ 2) = PowerSeries.X := by
  rw [mul_comm, one_sub_X_sub_X_sq_mul_fibPowerSeries]

/-- Over any field `K`, the formal Fibonacci generating series equals $X (1 - X - X^2)^{-1}$. -/
theorem fibPowerSeries_eq_X_mul_inv (K : Type*) [Field K] :
    fibPowerSeries K = PowerSeries.X * (1 - PowerSeries.X - PowerSeries.X ^ 2)⁻¹ := by
  rw [PowerSeries.eq_mul_inv_iff_mul_eq]
  · exact fibPowerSeries_mul_one_sub_X_sub_X_sq K
  · simp

/-- Analytic generating function of $(F_k)_{k \ge 0}$: for every real `x` within the radius of
convergence `|x| < 1 / Real.goldenRatio`, the power series $\sum_{k=0}^\infty F_k x^k$ converges
to $x / (1 - x - x^2)$. -/
theorem hasSum_fib_mul_pow_nat {x : ℝ} (hx : |x| < 1 / Real.goldenRatio) :
    HasSum (fun k : ℕ ↦ (Nat.fib k : ℝ) * x ^ k) (x / (1 - x - x ^ 2)) := by
  set φ := Real.goldenRatio
  set ψ := Real.goldenConj
  have hφ_pos : 0 < φ := Real.goldenRatio_pos
  have hφ_gt_one : 1 < φ := Real.one_lt_goldenRatio
  have hφx : ‖φ * x‖ < 1 := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hφ_pos]
    calc
      φ * |x| < φ * (1 / φ) := mul_lt_mul_of_pos_left hx hφ_pos
      _ = 1 := mul_one_div_cancel (ne_of_gt hφ_pos)
  have hψ_abs : |ψ| < 1 := by
    rw [abs_lt]
    exact ⟨Real.neg_one_lt_goldenConj, Real.goldenConj_neg.trans zero_lt_one⟩
  have hx_lt_one : |x| < 1 := hx.trans (div_lt_one hφ_pos |>.mpr hφ_gt_one)
  have hψx : ‖ψ * x‖ < 1 := by
    rw [Real.norm_eq_abs, abs_mul]
    calc
      |ψ| * |x| ≤ |ψ| * 1 :=
        mul_le_mul_of_nonneg_left (le_of_lt hx_lt_one) (abs_nonneg ψ)
      _ = |ψ| := mul_one |ψ|
      _ < 1 := hψ_abs
  have hsumφ : HasSum (fun k : ℕ ↦ (φ * x) ^ k) (1 - φ * x)⁻¹ :=
    hasSum_geometric_of_norm_lt_one hφx
  have hsumψ : HasSum (fun k : ℕ ↦ (ψ * x) ^ k) (1 - ψ * x)⁻¹ :=
    hasSum_geometric_of_norm_lt_one hψx
  have hcomb :
      HasSum (fun k : ℕ ↦ (√5)⁻¹ * (φ * x) ^ k - (√5)⁻¹ * (ψ * x) ^ k)
        ((√5)⁻¹ * (1 - φ * x)⁻¹ - (√5)⁻¹ * (1 - ψ * x)⁻¹) :=
    (hsumφ.mul_left (√5)⁻¹).sub (hsumψ.mul_left (√5)⁻¹)
  have hfun :
      (fun k : ℕ ↦ (√5)⁻¹ * (φ * x) ^ k - (√5)⁻¹ * (ψ * x) ^ k) =
        fun k : ℕ ↦ (Nat.fib k : ℝ) * x ^ k := by
    ext k
    rw [Real.coe_fib_eq, mul_pow, mul_pow]
    ring
  have hφx_sub : 1 - φ * x ≠ 0 := by
    have hlt : φ * x < 1 := (le_abs_self _).trans_lt (by simpa [Real.norm_eq_abs] using hφx)
    linarith
  have hψx_sub : 1 - ψ * x ≠ 0 := by
    have hlt : ψ * x < 1 := (le_abs_self _).trans_lt (by simpa [Real.norm_eq_abs] using hψx)
    linarith
  have hsqrt5 : (√5 : ℝ) ≠ 0 := by positivity
  have hprod : (1 - φ * x) * (1 - ψ * x) = 1 - x - x ^ 2 := by
    calc
      (1 - φ * x) * (1 - ψ * x) = 1 - (φ + ψ) * x + (φ * ψ) * x ^ 2 := by ring
      _ = 1 - 1 * x + (-1) * x ^ 2 := by
        rw [Real.goldenRatio_add_goldenConj, Real.goldenRatio_mul_goldenConj]
      _ = 1 - x - x ^ 2 := by ring
  have hdenom : 1 - x - x ^ 2 ≠ 0 := hprod ▸ mul_ne_zero hφx_sub hψx_sub
  have hval : (√5)⁻¹ * (1 - φ * x)⁻¹ - (√5)⁻¹ * (1 - ψ * x)⁻¹ = x / (1 - x - x ^ 2) := by
    rw [eq_div_iff hdenom, ← hprod]
    have hcalc :
        ((√5)⁻¹ * (1 - φ * x)⁻¹ - (√5)⁻¹ * (1 - ψ * x)⁻¹) * ((1 - φ * x) * (1 - ψ * x)) =
          (√5)⁻¹ * (((1 - φ * x) * (1 - φ * x)⁻¹) * (1 - ψ * x) -
            ((1 - ψ * x) * (1 - ψ * x)⁻¹) * (1 - φ * x)) := by
      ring
    rw [hcalc, mul_inv_cancel₀ hφx_sub, mul_inv_cancel₀ hψx_sub, one_mul, one_mul]
    have hsub : (1 - ψ * x) - (1 - φ * x) = √5 * x := by
      calc
        (1 - ψ * x) - (1 - φ * x) = (φ - ψ) * x := by ring
        _ = √5 * x := by rw [Real.goldenRatio_sub_goldenConj]
    rw [hsub, ← mul_assoc, inv_mul_cancel₀ hsqrt5, one_mul]
  rwa [hfun, hval] at hcomb

/-- Analytic generating function of $(F_k)_{k \ge 1}$: for every real `x` with
`|x| < 1 / Real.goldenRatio`, the series $\sum_{k \ge 1} F_k x^k$ (indexed over `k : ℕ` via
`k + 1`) converges to $x / (1 - x - x^2)$. -/
theorem hasSum_fib_mul_pow {x : ℝ} (hx : |x| < 1 / Real.goldenRatio) :
    HasSum (fun k : ℕ ↦ (Nat.fib (k + 1) : ℝ) * x ^ (k + 1)) (x / (1 - x - x ^ 2)) := by
  have h := (hasSum_nat_add_iff' (f := fun k : ℕ ↦ (Nat.fib k : ℝ) * x ^ k) 1).mpr
    (hasSum_fib_mul_pow_nat hx)
  simpa using h

/-- Closed-form `tsum` identity $\sum_{k=0}^\infty F_{k+1} x^{k+1} = x / (1 - x - x^2)$ for
`|x| < 1 / Real.goldenRatio`. -/
theorem tsum_fib_mul_pow {x : ℝ} (hx : |x| < 1 / Real.goldenRatio) :
    (∑' k : ℕ, (Nat.fib (k + 1) : ℝ) * x ^ (k + 1)) = x / (1 - x - x ^ 2) :=
  (hasSum_fib_mul_pow hx).tsum_eq

/-! ### 5. Infinite Word Ultrametric Space $(A^{\mathbb{N}}, d)$ and Nested Open Balls -/

/-- The space $A^{\mathbb{N}}$ of right-infinite words over an alphabet `A`, equipped with
the prefix ultrametric $d(w, z) = 2^{-\min\{i \ge 0 : w_i \ne z_i\}}$ for $w \ne z$. -/
@[ext]
structure InfiniteWordSpace (A : Type*) where
  /-- The underlying infinite sequence of letters `ℕ → A`. -/
  toFun : ℕ → A

/-- Coercion of an infinite word in `InfiniteWordSpace A` to its letter-indexing function
`ℕ → A`. -/
instance instCoeFunInfiniteWordSpace (A : Type*) :
    CoeFun (InfiniteWordSpace A) (fun _ ↦ ℕ → A) where
  coe := InfiniteWordSpace.toFun

/-- Evaluating `InfiniteWordSpace.mk f` at position `n` returns `f n`. -/
@[simp]
theorem InfiniteWordSpace.mk_toFun {A : Type*} (f : ℕ → A) :
    (InfiniteWordSpace.mk f).toFun = f :=
  rfl

/-- Prefix metric space structure on `InfiniteWordSpace A`: $d(w, w) = 0$ and
$d(w, z) = (1/2)^n = 2^{-n}$ where `n = PiNat.firstDiff w.toFun z.toFun` is the least index at
which `w` and `z` differ. -/
noncomputable instance instMetricSpaceInfiniteWordSpace (A : Type*) :
    MetricSpace (InfiniteWordSpace A) where
  dist w z := (PiNat.dist (E := fun _ : ℕ ↦ A)).dist w.toFun z.toFun
  dist_self := by
    intro w
    exact PiNat.dist_self w.toFun
  dist_comm := by
    intro w z
    exact PiNat.dist_comm w.toFun z.toFun
  dist_triangle := by
    intro w y z
    exact PiNat.dist_triangle w.toFun y.toFun z.toFun
  eq_of_dist_eq_zero := by
    intro w z h
    exact InfiniteWordSpace.ext (PiNat.eq_of_dist_eq_zero w.toFun z.toFun h)

/-- The prefix metric on `InfiniteWordSpace A` satisfies the strong (ultrametric) triangle
inequality `dist w z ≤ max (dist w y) (dist y z)`. -/
instance instIsUltrametricDistInfiniteWordSpace (A : Type*) :
    IsUltrametricDist (InfiniteWordSpace A) where
  dist_triangle_max := by
    intro w y z
    exact PiNat.dist_triangle_nonarch w.toFun y.toFun z.toFun

/-- For distinct infinite words `w ≠ z`, `PiNat.firstDiff w.toFun z.toFun` is the minimum index
`i : ℕ` where `w.toFun i ≠ z.toFun i`. -/
theorem isLeast_firstDiff_of_ne {A : Type*} {w z : InfiniteWordSpace A} (h : w ≠ z) :
    IsLeast { i : ℕ | w.toFun i ≠ z.toFun i } (PiNat.firstDiff w.toFun z.toFun) := by
  have hfun : w.toFun ≠ z.toFun := fun heq ↦ h (InfiniteWordSpace.ext heq)
  refine ⟨PiNat.apply_firstDiff_ne hfun, fun i hi ↦ ?_⟩
  by_contra! hlt
  exact hi (PiNat.apply_eq_of_lt_firstDiff hlt)

/-- For distinct infinite words `w ≠ z`, `dist w z = (1 / 2) ^ PiNat.firstDiff w.toFun z.toFun`. -/
theorem dist_infiniteWordSpace_eq_half_pow_of_ne {A : Type*} {w z : InfiniteWordSpace A}
    (h : w ≠ z) :
    dist w z = (1 / 2 : ℝ) ^ PiNat.firstDiff w.toFun z.toFun := by
  let _ : Dist (ℕ → A) := PiNat.dist
  have hfun : w.toFun ≠ z.toFun := fun heq ↦ h (InfiniteWordSpace.ext heq)
  exact PiNat.dist_eq_of_ne hfun

/-- Explicit piecewise formula for the prefix ultrametric on `InfiniteWordSpace A`. -/
theorem dist_infiniteWordSpace_def {A : Type*} (w z : InfiniteWordSpace A)
    [Decidable (w = z)] :
    dist w z = if w = z then 0 else (1 / 2 : ℝ) ^ PiNat.firstDiff w.toFun z.toFun := by
  split_ifs with h
  · subst h
    exact dist_self w
  · exact dist_infiniteWordSpace_eq_half_pow_of_ne h

/-- For distinct infinite words `w ≠ z`, `dist w z = 2 ^ (- (PiNat.firstDiff w.toFun z.toFun : ℤ))`,
matching $d(w, z) = 2^{-n}$ at the first index $n$ of disagreement. -/
theorem dist_infiniteWordSpace_eq_two_zpow_of_ne {A : Type*} {w z : InfiniteWordSpace A}
    (h : w ≠ z) :
    dist w z = (2 : ℝ) ^ (-(PiNat.firstDiff w.toFun z.toFun : ℤ)) := by
  rw [dist_infiniteWordSpace_eq_half_pow_of_ne h, one_div, inv_pow, zpow_neg, zpow_natCast]

/-- Two infinite words `w, z : InfiniteWordSpace A` satisfy `dist w z ≤ (1 / 2) ^ n` if and only
if they agree on their prefix of length `n` (`∀ i < n, w.toFun i = z.toFun i`). -/
theorem dist_infiniteWordSpace_le_half_pow_iff {A : Type*} {w z : InfiniteWordSpace A} {n : ℕ} :
    dist w z ≤ (1 / 2 : ℝ) ^ n ↔ ∀ i < n, w.toFun i = z.toFun i := by
  let _ : Dist (ℕ → A) := PiNat.dist
  change dist w.toFun z.toFun ≤ (1 / 2 : ℝ) ^ n ↔ ∀ i < n, w.toFun i = z.toFun i
  exact (PiNat.mem_cylinder_iff_dist_le (x := z.toFun) (y := w.toFun) (n := n)).symm

/-- Two infinite words `w, z : InfiniteWordSpace A` satisfy `dist w z < (1 / 2) ^ n` if and only
if they agree at all indices `i ≤ n`. -/
theorem dist_infiniteWordSpace_lt_half_pow_iff {A : Type*} {w z : InfiniteWordSpace A} {n : ℕ} :
    dist w z < (1 / 2 : ℝ) ^ n ↔ ∀ i ≤ n, w.toFun i = z.toFun i := by
  let _ : Dist (ℕ → A) := PiNat.dist
  constructor
  · intro h i hi
    exact PiNat.apply_eq_of_dist_lt (x := w.toFun) (y := z.toFun) h hi
  · intro h
    have hle : dist w z ≤ (1 / 2 : ℝ) ^ (n + 1) :=
      dist_infiniteWordSpace_le_half_pow_iff.mpr fun i hi ↦ h i (Nat.le_of_lt_succ hi)
    have hlt : (1 / 2 : ℝ) ^ (n + 1) < (1 / 2 : ℝ) ^ n :=
      pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (Nat.lt_succ_self n)
    exact hle.trans_lt hlt

/-- Prefixwise convergence characterization in `InfiniteWordSpace A`: a sequence `u` of infinite
words converges to `w` in the prefix ultrametric if and only if every finite prefix stabilizes
eventually. -/
theorem tendsto_infiniteWordSpace_iff {A : Type*} {u : ℕ → InfiniteWordSpace A}
    {w : InfiniteWordSpace A} :
    Filter.Tendsto u Filter.atTop (nhds w) ↔
      ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∀ i < k, (u n).toFun i = w.toFun i := by
  rw [Metric.tendsto_atTop]
  constructor
  · intro h k
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
    obtain ⟨N, hN⟩ := h ((1 / 2 : ℝ) ^ k) hpos
    refine ⟨N, fun n hn i hi ↦ ?_⟩
    exact (dist_infiniteWordSpace_lt_half_pow_iff.mp (hN n hn)) i (le_of_lt hi)
  · intro h ε hε
    obtain ⟨k, hk⟩ : ∃ k : ℕ, (1 / 2 : ℝ) ^ k < ε :=
      exists_pow_lt_of_lt_one hε (by norm_num)
    obtain ⟨N, hN⟩ := h (k + 1)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hle : dist (u n) w ≤ (1 / 2 : ℝ) ^ (k + 1) :=
      dist_infiniteWordSpace_le_half_pow_iff.mpr (hN n hn)
    have hpow : (1 / 2 : ℝ) ^ (k + 1) ≤ (1 / 2 : ℝ) ^ k :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ k)
    exact (hle.trans hpow).trans_lt hk

/-- For every alphabet `A`, `InfiniteWordSpace A` is a complete ultrametric space. -/
instance instCompleteSpaceInfiniteWordSpace (A : Type*) :
    CompleteSpace (InfiniteWordSpace A) := by
  refine Metric.complete_of_convergent_controlled_sequences
    (fun n ↦ (1 / 2 : ℝ) ^ n) (by simp) ?_
  intro u hu
  refine ⟨⟨fun i ↦ (u i).toFun i⟩, ?_⟩
  rw [tendsto_infiniteWordSpace_iff]
  intro k
  refine ⟨k, fun n hn i hi ↦ ?_⟩
  have hdist : dist (u i) (u n) < (1 / 2 : ℝ) ^ i :=
    hu i i n le_rfl (le_of_lt (lt_of_lt_of_le hi hn))
  exact ((dist_infiniteWordSpace_lt_half_pow_iff.mp hdist) i le_rfl).symm

/-- A subset `B` of `InfiniteWordSpace A` is an open metric ball $\mathcal{B}(w, r)$ if
`B = Metric.ball w r` for some center `w : InfiniteWordSpace A` and positive radius `0 < r`. -/
def IsOpenWordBall {A : Type*} (B : Set (InfiniteWordSpace A)) : Prop :=
  ∃ (w : InfiniteWordSpace A) (r : ℝ), 0 < r ∧ B = Metric.ball w r

/-- Definitional unfolding of `IsOpenWordBall`. -/
theorem isOpenWordBall_def {A : Type*} (B : Set (InfiniteWordSpace A)) :
    IsOpenWordBall B = (∃ (w : InfiniteWordSpace A) (r : ℝ), 0 < r ∧ B = Metric.ball w r) :=
  rfl

/-- Logical characterization of `IsOpenWordBall`. -/
@[simp, grind =]
theorem isOpenWordBall_iff {A : Type*} {B : Set (InfiniteWordSpace A)} :
    IsOpenWordBall B ↔ ∃ (w : InfiniteWordSpace A) (r : ℝ), 0 < r ∧ B = Metric.ball w r :=
  Iff.rfl

/-- Every open word ball in `InfiniteWordSpace A` is nonempty (containing its center). -/
theorem IsOpenWordBall.nonempty {A : Type*} {B : Set (InfiniteWordSpace A)}
    (hB : IsOpenWordBall B) : B.Nonempty := by
  rcases hB with ⟨w, r, hr, rfl⟩
  exact ⟨w, Metric.mem_ball_self hr⟩

/-- Every open word ball in `InfiniteWordSpace A` is both closed and open. -/
theorem IsOpenWordBall.isClopen {A : Type*} {B : Set (InfiniteWordSpace A)}
    (hB : IsOpenWordBall B) : IsClopen B := by
  rcases hB with ⟨w, r, -, rfl⟩
  exact IsUltrametricDist.isClopen_ball w r

/-- Nested intersection property of positive-radius open balls in `InfiniteWordSpace A`: two open
balls `Metric.ball w r` and `Metric.ball w' r'` (`r > 0`, `r' > 0`) have nonempty intersection if
and only if one is contained in the other. -/
theorem ball_infiniteWordSpace_inter_nonempty_iff {A : Type*}
    (w w' : InfiniteWordSpace A) {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r') :
    (Metric.ball w r ∩ Metric.ball w' r').Nonempty ↔
      Metric.ball w r ⊆ Metric.ball w' r' ∨ Metric.ball w' r' ⊆ Metric.ball w r := by
  constructor
  · intro hne
    rcases IsUltrametricDist.ball_subset_trichotomy w w' r r' with hsub | hsub | hdisj
    · exact Or.inl hsub
    · exact Or.inr hsub
    · exact False.elim (Set.not_disjoint_iff_nonempty_inter.mpr hne hdisj)
  · rintro (hsub | hsub)
    · exact ⟨w, Metric.mem_ball_self hr, hsub (Metric.mem_ball_self hr)⟩
    · exact ⟨w', hsub (Metric.mem_ball_self hr'), Metric.mem_ball_self hr'⟩

/-- Nested intersection property of open balls in $(A^{\mathbb{N}}, d)$: for any two open balls
`B, B'` in `InfiniteWordSpace A`, `(B ∩ B').Nonempty ↔ B ⊆ B' ∨ B' ⊆ B`. -/
theorem openWordBall_inter_nonempty_iff {A : Type*} {B B' : Set (InfiniteWordSpace A)}
    (hB : IsOpenWordBall B) (hB' : IsOpenWordBall B') :
    (B ∩ B').Nonempty ↔ B ⊆ B' ∨ B' ⊆ B := by
  rcases hB with ⟨w, r, hr, rfl⟩
  rcases hB' with ⟨w', r', hr', rfl⟩
  exact ball_infiniteWordSpace_inter_nonempty_iff w w' hr hr'

/-- Non-degenerate witness for `IsOpenWordBall` and `openWordBall_inter_nonempty_iff`: the open
word balls of radii `1 / 2` and `1` around the constant `false` word in `InfiniteWordSpace Bool`
are distinct open word balls with nonempty intersection and strict inclusion. -/
theorem openWordBall_inter_nonempty_witness :
    ∃ B₁ B₂ : Set (InfiniteWordSpace Bool),
      IsOpenWordBall B₁ ∧ IsOpenWordBall B₂ ∧ (B₁ ∩ B₂).Nonempty ∧ B₁ ⊂ B₂ := by
  let w₀ : InfiniteWordSpace Bool := ⟨fun _ ↦ false⟩
  refine ⟨Metric.ball w₀ (1 / 2), Metric.ball w₀ 1,
    ⟨w₀, 1 / 2, by norm_num, rfl⟩, ⟨w₀, 1, by norm_num, rfl⟩,
    ⟨w₀, Metric.mem_ball_self (by norm_num), Metric.mem_ball_self (by norm_num)⟩, ?_⟩
  rw [Set.ssubset_iff_subset_ne]
  refine ⟨Metric.ball_subset_ball (by norm_num), ?_⟩
  intro heq
  let z : InfiniteWordSpace Bool := ⟨fun i ↦ decide (i = 1)⟩
  have hz₂ : z ∈ Metric.ball w₀ 1 := by
    rw [Metric.mem_ball]
    have hlt : dist z w₀ < (1 / 2 : ℝ) ^ 0 :=
      dist_infiniteWordSpace_lt_half_pow_iff.mpr fun i hi ↦ by
        have hi0 : i = 0 := Nat.le_zero.mp hi
        subst hi0
        rfl
    simpa only [pow_zero] using hlt
  have hz₁ : z ∉ Metric.ball w₀ (1 / 2) := by
    rw [Metric.mem_ball]
    intro hlt
    have hlt' : dist z w₀ < (1 / 2 : ℝ) ^ 1 := by simpa only [pow_one] using hlt
    have h1 := (dist_infiniteWordSpace_lt_half_pow_iff.mp hlt') 1 le_rfl
    exact Bool.noConfusion h1
  exact hz₁ (heq.symm ▸ hz₂)

/-- Non-degenerate disjoint witness for `IsOpenWordBall`: the open word balls of radius `1 / 2`
around the constant `false` and `true` words in `InfiniteWordSpace Bool` are disjoint open word
balls. -/
theorem openWordBall_disjoint_witness :
    ∃ B₁ B₂ : Set (InfiniteWordSpace Bool),
      IsOpenWordBall B₁ ∧ IsOpenWordBall B₂ ∧ Disjoint B₁ B₂ := by
  let w₀ : InfiniteWordSpace Bool := ⟨fun _ ↦ false⟩
  let w₁ : InfiniteWordSpace Bool := ⟨fun _ ↦ true⟩
  refine ⟨Metric.ball w₀ (1 / 2), Metric.ball w₁ (1 / 2),
    ⟨w₀, 1 / 2, by norm_num, rfl⟩, ⟨w₁, 1 / 2, by norm_num, rfl⟩, ?_⟩
  rw [Set.disjoint_left]
  intro z hz₀ hz₁
  rw [Metric.mem_ball] at hz₀ hz₁
  have hz₀' : dist z w₀ < (1 / 2 : ℝ) ^ 1 := by simpa only [pow_one] using hz₀
  have hz₁' : dist z w₁ < (1 / 2 : ℝ) ^ 1 := by simpa only [pow_one] using hz₁
  have h0 := (dist_infiniteWordSpace_lt_half_pow_iff.mp hz₀') 0 (Nat.zero_le 1)
  have h1 := (dist_infiniteWordSpace_lt_half_pow_iff.mp hz₁') 0 (Nat.zero_le 1)
  exact Bool.noConfusion (h0.symm.trans h1)

/-! ### 6. Dynamical Base-$b$ Expansion and Symbolic Orbit Coding -/

/-- The greedy base-$b$ dynamical transformation $T_b(y) = \{b y\}$ sending $y \in \mathbb{R}$ to
the fractional part of $b y$. -/
noncomputable def baseExpansionMap (b : ℕ) (y : ℝ) : ℝ :=
  Int.fract ((b : ℝ) * y)

/-- Definitional unfolding of `baseExpansionMap`. -/
theorem baseExpansionMap_def (b : ℕ) (y : ℝ) :
    baseExpansionMap b y = Int.fract ((b : ℝ) * y) :=
  rfl

/-- Evaluation of `baseExpansionMap`. -/
@[simp, grind =]
theorem baseExpansionMap_apply (b : ℕ) (y : ℝ) :
    baseExpansionMap b y = Int.fract ((b : ℝ) * y) :=
  rfl

/-- The map `baseExpansionMap b` sends every real number into $[0, 1)$, and in particular
preserves `Set.Ico (0 : ℝ) 1`. -/
theorem baseExpansionMap_mem_Ico (b : ℕ) (y : ℝ) :
    baseExpansionMap b y ∈ Set.Ico (0 : ℝ) 1 :=
  ⟨Int.fract_nonneg ((b : ℝ) * y), Int.fract_lt_one ((b : ℝ) * y)⟩

/-- Every iterate `(baseExpansionMap b)^[i] x` of $x \in [0, 1)$ stays in $[0, 1)$. -/
theorem iterate_baseExpansionMap_mem_Ico {b : ℕ} {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) (i : ℕ) :
    (baseExpansionMap b)^[i] x ∈ Set.Ico (0 : ℝ) 1 := by
  induction i generalizing x with
  | zero => exact hx
  | succ i ih =>
    rw [Function.iterate_succ_apply]
    exact ih (baseExpansionMap_mem_Ico b x)

/-- For `b > 0`, a point `y : ℝ` lies in the subinterval $[j / b, (j + 1) / b)$ if and only if
$\lfloor b y \rfloor = j$. -/
theorem mem_baseSubinterval_iff_floor_eq {b : ℕ} (hb : 0 < b) (j : ℤ) (y : ℝ) :
    y ∈ Set.Ico ((j : ℝ) / b) (((j : ℝ) + 1) / b) ↔ ⌊(b : ℝ) * y⌋ = j := by
  have hb' : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  rw [Set.mem_Ico, div_le_iff₀ hb', lt_div_iff₀ hb', Int.floor_eq_iff, mul_comm y (b : ℝ)]

/-- For any integer base `b > 0`, the half-open unit interval $[0, 1)$ is partitioned into the `b`
disjoint subintervals $[j / b, (j + 1) / b)$ for `j : Fin b`. -/
theorem Ico_zero_one_eq_iUnion_baseSubinterval {b : ℕ} (hb : 0 < b) :
    Set.Ico (0 : ℝ) 1 = ⋃ j : Fin b, Set.Ico ((j.1 : ℝ) / b) (((j.1 : ℝ) + 1) / b) := by
  have hb' : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  ext y
  simp only [Set.mem_Ico, Set.mem_iUnion]
  constructor
  · rintro ⟨hy0, hy1⟩
    have hby0 : 0 ≤ (b : ℝ) * y := mul_nonneg (Nat.cast_nonneg b) hy0
    have hbyb : (b : ℝ) * y < b := by simpa using mul_lt_mul_of_pos_left hy1 hb'
    have hfl0 : 0 ≤ ⌊(b : ℝ) * y⌋ := Int.floor_nonneg.mpr hby0
    have hflb : ⌊(b : ℝ) * y⌋ < (b : ℤ) := Int.floor_lt.mpr hbyb
    let j0 : Fin b := ⟨⌊(b : ℝ) * y⌋.toNat, by omega⟩
    have hj0 : (j0.1 : ℝ) = (⌊(b : ℝ) * y⌋ : ℝ) := by
      have hcast : (j0.1 : ℤ) = ⌊(b : ℝ) * y⌋ := Int.toNat_of_nonneg hfl0
      exact_mod_cast hcast
    have hmem : y ∈ Set.Ico ((⌊(b : ℝ) * y⌋ : ℝ) / b) (((⌊(b : ℝ) * y⌋ : ℝ) + 1) / b) :=
      (mem_baseSubinterval_iff_floor_eq hb ⌊(b : ℝ) * y⌋ y).mpr rfl
    refine ⟨j0, ?_⟩
    rwa [hj0]
  · rintro ⟨j, hj1, hj2⟩
    refine ⟨le_trans (by positivity) hj1, hj2.trans_le ?_⟩
    rw [div_le_one hb']
    exact_mod_cast j.2

/-- For any integer base `b > 0`, the `b` subintervals $[j / b, (j + 1) / b)$ (`j : Fin b`) are
pairwise disjoint. -/
theorem pairwise_disjoint_baseSubinterval {b : ℕ} (hb : 0 < b) :
    Pairwise (Function.onFun Disjoint
      fun j : Fin b ↦ Set.Ico ((j.1 : ℝ) / b) (((j.1 : ℝ) + 1) / b)) := by
  intro j₁ j₂ hne
  rw [Function.onFun, Set.disjoint_left]
  intro y hy₁ hy₂
  have h1 : ⌊(b : ℝ) * y⌋ = (j₁.1 : ℤ) := by
    have hiff := mem_baseSubinterval_iff_floor_eq hb (j₁.1 : ℤ) y
    simp only [Int.cast_natCast] at hiff
    exact hiff.mp hy₁
  have h2 : ⌊(b : ℝ) * y⌋ = (j₂.1 : ℤ) := by
    have hiff := mem_baseSubinterval_iff_floor_eq hb (j₂.1 : ℤ) y
    simp only [Int.cast_natCast] at hiff
    exact hiff.mp hy₂
  exact hne (Fin.ext (Int.ofNat.inj (h1.symm.trans h2)))

/-- Single-step greedy base-$b$ digit function $y \mapsto \lfloor b y \rfloor$ (as a natural
number). -/
noncomputable def baseExpansionDigit (b : ℕ) (y : ℝ) : ℕ :=
  ⌊(b : ℝ) * y⌋.toNat

/-- Definitional unfolding of `baseExpansionDigit`. -/
theorem baseExpansionDigit_def (b : ℕ) (y : ℝ) :
    baseExpansionDigit b y = ⌊(b : ℝ) * y⌋.toNat :=
  rfl

/-- Evaluation of `baseExpansionDigit`. -/
@[simp, grind =]
theorem baseExpansionDigit_apply (b : ℕ) (y : ℝ) :
    baseExpansionDigit b y = ⌊(b : ℝ) * y⌋.toNat :=
  rfl

/-- Symbolic coding of the `baseExpansionMap b` orbit of `x : ℝ` as an infinite word in
`InfiniteWordSpace ℕ`. -/
noncomputable def baseExpansionWord (b : ℕ) (x : ℝ) : InfiniteWordSpace ℕ :=
  ⟨fun i ↦ baseExpansionDigit b ((baseExpansionMap b)^[i] x)⟩

/-- Definitional unfolding of `baseExpansionWord`. -/
theorem baseExpansionWord_def (b : ℕ) (x : ℝ) :
    baseExpansionWord b x = ⟨fun i ↦ baseExpansionDigit b ((baseExpansionMap b)^[i] x)⟩ :=
  rfl

/-- Evaluation of `baseExpansionWord` at position `i : ℕ`. -/
@[simp, grind =]
theorem baseExpansionWord_toFun (b : ℕ) (x : ℝ) (i : ℕ) :
    (baseExpansionWord b x).toFun i = ⌊(b : ℝ) * (baseExpansionMap b)^[i] x⌋.toNat :=
  rfl

/-- For $b > 0$ and $x \in [0, 1)$, every digit of `baseExpansionWord b x` lies in
$\{0, \dots, b - 1\}$. -/
theorem baseExpansionWord_lt {b : ℕ} (hb : 0 < b) {x : ℝ}
    (hx : x ∈ Set.Ico (0 : ℝ) 1) (i : ℕ) :
    (baseExpansionWord b x).toFun i < b := by
  have hb' : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hit : (baseExpansionMap b)^[i] x ∈ Set.Ico (0 : ℝ) 1 :=
    iterate_baseExpansionMap_mem_Ico hx i
  have hlt : ⌊(b : ℝ) * (baseExpansionMap b)^[i] x⌋ < (b : ℤ) :=
    Int.floor_lt.mpr (by simpa using mul_lt_mul_of_pos_left hit.2 hb')
  simp only [baseExpansionWord_toFun]
  omega

/-- For $b > 0$, $x \in [0, 1)$, and $j : ℕ$, the $i$-th digit of `baseExpansionWord b x` equals
`j` if and only if the $i$-th iterate $T_b^i(x)$ lies in $[j / b, (j + 1) / b)$. -/
theorem baseExpansionWord_eq_iff_iterate_mem {b : ℕ} (hb : 0 < b) {x : ℝ}
    (hx : x ∈ Set.Ico (0 : ℝ) 1) (i j : ℕ) :
    (baseExpansionWord b x).toFun i = j ↔
      (baseExpansionMap b)^[i] x ∈ Set.Ico ((j : ℝ) / b) (((j : ℝ) + 1) / b) := by
  have hit : (baseExpansionMap b)^[i] x ∈ Set.Ico (0 : ℝ) 1 :=
    iterate_baseExpansionMap_mem_Ico hx i
  have hnonneg : 0 ≤ ⌊(b : ℝ) * (baseExpansionMap b)^[i] x⌋ :=
    Int.floor_nonneg.mpr (mul_nonneg (Nat.cast_nonneg b) hit.1)
  have hiff :=
    mem_baseSubinterval_iff_floor_eq hb (j : ℤ) ((baseExpansionMap b)^[i] x)
  simp only [Int.cast_natCast] at hiff
  rw [hiff, baseExpansionWord_toFun]
  omega

end Papers.arxiv_2601_06150
