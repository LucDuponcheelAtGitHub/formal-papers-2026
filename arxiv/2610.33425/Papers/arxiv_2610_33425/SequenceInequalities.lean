module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jiachen Lu, "Noncommutative algebraic sets are not generically nc manifolds", arXiv:2610.33425
(arXiv:2610.33425v1), https://arxiv.org/abs/2610.33425. Original paper copyright (c) 2026
Jiachen Lu, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Tactic.Ring

/-!
# Pairwise, Cyclic, and Open-Chain Minimum-Sum Sequence Inequalities

This module formalizes the finite sequence inequalities for sums of pairwise minima used to bound
orbit-strata dimensions of `X Y - q Y X = 0` in `arXiv:2610.33425v1` (Section 3, Lemmas 3.3
and 3.4, and Section 4, proof of Lemma 1.2).

Using the discrete layer-cake decomposition `min a b = ∑ t < B, [t < a] · [t < b]`, the difference
between the self-minimum sums and twice the cross-minimum sum of `m : Fin k → ℕ` and
`n : Fin l → ℕ` equals `∑ t < B, (#{i | t < m i} - #{j | t < n j}) ^ 2` in `ℤ`. From this exact
sum-of-squares identity we obtain:

1. **Two-sequence inequality and equality criteria**:
   `sum_min_self_add_sum_min_self_ge`, `sum_min_self_add_sum_min_self_eq_iff`
   (equality holds iff the multisets of positive entries coincide), and
   `sum_min_self_add_sum_min_self_eq_iff_exists_equiv` (for strictly positive sequences,
   equality holds iff one sequence is a reindexing of the other).
2. **Cyclic multi-sequence inequality and strict drop**:
   `sum_cycle_min_le_sum_self`, `sum_cycle_min_eq_sum_self_iff`,
   `sum_cycle_min_lt_sum_self_of_exists_eq_zero`, and
   `sum_cycle_min_lt_sum_self_of_exists_empty`.
3. **Acyclic open-chain inequality**:
   `sum_chain_min_le_sum_self` and `sum_chain_min_lt_sum_self`, derived by padding
   an empty sequence at the end of an open chain of length `l` to form a cycle of length `l + 1`.

## Main declarations

* `sum_min_self_add_sum_min_self_ge`: two-sequence pairwise minimum inequality.
* `sum_min_self_add_sum_min_self_eq_iff`: multiset-of-positives equality criterion.
* `sum_min_self_add_sum_min_self_eq_iff_exists_equiv`: permutation criterion for positive
  sequences.
* `sum_cycle_min_le_sum_self`: cyclic multi-sequence minimum inequality.
* `sum_cycle_min_eq_sum_self_iff`: equality criterion for cyclic multi-sequence sums.
* `sum_cycle_min_lt_sum_self_of_exists_eq_zero`: strict drop when one sequence vanishes
  and another has a positive entry.
* `sum_cycle_min_lt_sum_self_of_exists_empty`: strict drop when one sequence is empty and
  another has a positive entry.
* `sum_chain_min_le_sum_self`: non-strict open-chain minimum inequality.
* `sum_chain_min_lt_sum_self`: strict open-chain minimum inequality when some entry is
  positive.

## Source correspondence

* Section 3, Lemma 3.3 (lines 195–201):
  `sum_min_self_add_sum_min_self_ge`, `sum_min_self_add_sum_min_self_eq_iff`,
  `sum_min_self_add_sum_min_self_eq_iff_exists_equiv`.
* Section 3, Lemma 3.4 (lines 231–239) and Section 4, Eq. (4.18)
  (lines 395–406): `sum_cycle_min_le_sum_self`, `sum_cycle_min_eq_sum_self_iff`,
  `sum_cycle_min_lt_sum_self_of_exists_eq_zero`,
  `sum_cycle_min_lt_sum_self_of_exists_empty`.
* Section 4, Proof of Lemma 1.2 (lines 423–425):
  `sum_chain_min_le_sum_self`, `sum_chain_min_lt_sum_self`.

## Formalization Notes

* In Lemma 3.3 (line 200 of `arXiv:2610.33425v1`), the prose states that equality
  holds only when `k = l` and `m_i = n_i` for all `i`, whereas the proof immediately notes (line
  204) that appending zeros and permuting entries leave both sides invariant. Exact equality holds
  if and only if the multisets of strictly positive entries of `m` and `n` coincide
  (`sum_min_self_add_sum_min_self_eq_iff`), which for strictly positive sequences reduces
  to `k = l` up to a permutation `Fin k ≃ Fin l`
  (`sum_min_self_add_sum_min_self_eq_iff_exists_equiv`).
-/

public section

namespace Papers.arxiv_2610_33425

open Finset

/-! ### 1. Layer-cake decomposition and two-sequence minimum inequality -/

section TwoSequences

private lemma natCast_min_eq_sum_range {a b B : ℕ} (ha : a ≤ B) :
    ((min a b : ℕ) : ℤ) =
      ∑ t ∈ range B, (if t < a then (1 : ℤ) else 0) * (if t < b then 1 else 0) := by
  have hmin : min a b ≤ B := le_trans (min_le_left a b) ha
  have hprod :
      ∑ t ∈ range B, (if t < a then (1 : ℤ) else 0) * (if t < b then 1 else 0) =
        ∑ t ∈ range B, if t < min a b then (1 : ℤ) else 0 := by
    refine sum_congr rfl fun t _ ↦ ?_
    by_cases hta : t < a <;> by_cases htb : t < b <;> simp [hta, htb]
  rw [hprod, ← sum_filter]
  have hfil : (range B).filter (· < min a b) = range (min a b) := by
    ext t
    simp only [mem_filter, mem_range]
    omega
  rw [hfil, sum_const, card_range, nsmul_eq_mul, mul_one]

private lemma sum_pair_min_eq_sum_range {k l B : ℕ} (m : Fin k → ℕ) (n : Fin l → ℕ)
    (hm : ∀ i, m i ≤ B) :
    ((∑ i : Fin k, ∑ j : Fin l, min (m i) (n j) : ℕ) : ℤ) =
      ∑ t ∈ range B,
        (∑ i : Fin k, if t < m i then (1 : ℤ) else 0) *
          (∑ j : Fin l, if t < n j then (1 : ℤ) else 0) := by
  push_cast
  calc
    (∑ i : Fin k, ∑ j : Fin l, ((min (m i) (n j) : ℕ) : ℤ))
      = ∑ i : Fin k, ∑ j : Fin l,
          ∑ t ∈ range B, (if t < m i then (1 : ℤ) else 0) * (if t < n j then 1 else 0) := by
          refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
          exact natCast_min_eq_sum_range (hm i)
    _ = ∑ i : Fin k, ∑ t ∈ range B,
          ∑ j : Fin l, (if t < m i then (1 : ℤ) else 0) * (if t < n j then 1 else 0) :=
          sum_congr rfl fun _ _ ↦ sum_comm
    _ = ∑ t ∈ range B, ∑ i : Fin k,
          ∑ j : Fin l, (if t < m i then (1 : ℤ) else 0) * (if t < n j then 1 else 0) :=
          sum_comm
    _ = ∑ t ∈ range B,
          (∑ i : Fin k, if t < m i then (1 : ℤ) else 0) *
            (∑ j : Fin l, if t < n j then (1 : ℤ) else 0) := by
          refine sum_congr rfl fun t _ ↦ ?_
          rw [sum_mul]
          refine sum_congr rfl fun i _ ↦ ?_
          rw [mul_sum]

private lemma sum_ite_lt_eq_card {k : ℕ} (m : Fin k → ℕ) (t : ℕ) :
    (∑ i : Fin k, if t < m i then (1 : ℤ) else 0) = (#{i : Fin k | t < m i} : ℤ) := by
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]

private lemma sum_min_diff_eq_sum_sq {k l B : ℕ} (m : Fin k → ℕ) (n : Fin l → ℕ)
    (hm : ∀ i, m i ≤ B) (hn : ∀ j, n j ≤ B) :
    ((∑ i : Fin k, ∑ j : Fin k, min (m i) (m j)) +
        (∑ i : Fin l, ∑ j : Fin l, min (n i) (n j)) : ℤ) -
      2 * (∑ i : Fin k, ∑ j : Fin l, min (m i) (n j) : ℕ) =
      ∑ t ∈ range B, ((#{i : Fin k | t < m i} : ℤ) - (#{j : Fin l | t < n j} : ℤ)) ^ 2 := by
  have h1 := sum_pair_min_eq_sum_range m m hm
  have h2 := sum_pair_min_eq_sum_range n n hn
  have h3 := sum_pair_min_eq_sum_range m n hm
  simp_rw [sum_ite_lt_eq_card] at h1 h2 h3
  have hcast :
      ((∑ i : Fin k, ∑ j : Fin k, min (m i) (m j)) +
          (∑ i : Fin l, ∑ j : Fin l, min (n i) (n j)) : ℤ) -
        2 * (∑ i : Fin k, ∑ j : Fin l, min (m i) (n j) : ℕ) =
      ((∑ i : Fin k, ∑ j : Fin k, min (m i) (m j) : ℕ) : ℤ) +
        ((∑ i : Fin l, ∑ j : Fin l, min (n i) (n j) : ℕ) : ℤ) -
        2 * ((∑ i : Fin k, ∑ j : Fin l, min (m i) (n j) : ℕ) : ℤ) := by
    rfl
  rw [hcast, h1, h2, h3, ← sum_add_distrib, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun t _ ↦ ?_
  ring

private lemma card_lt_eq_card_filter_pos {k : ℕ} (m : Fin k → ℕ) (t : ℕ) :
    #{i : Fin k | t < m i} =
      (((univ.val.map m).filter (0 < ·)).filter (t < ·)).card := by
  rw [Multiset.filter_filter]
  have hcongr :
      Multiset.filter (fun a : ℕ ↦ t < a ∧ 0 < a) (univ.val.map m) =
        Multiset.filter (t < ·) (univ.val.map m) :=
    Multiset.filter_congr fun a _ ↦ by omega
  rw [hcongr, Multiset.filter_map, Multiset.card_map]
  rfl

private lemma card_lt_split {k : ℕ} (m : Fin k → ℕ) (t : ℕ) :
    #{i : Fin k | t < m i} =
      #{i : Fin k | m i = t + 1} + #{i : Fin k | t + 1 < m i} := by
  rw [card_eq_sum_ones, card_eq_sum_ones, card_eq_sum_ones, sum_filter, sum_filter, sum_filter,
    ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  by_cases h1 : t < m i <;> by_cases h2 : m i = t + 1 <;> by_cases h3 : t + 1 < m i <;>
    simp [h1, h2, h3] <;> omega

private lemma count_map_univ_eq_card {k : ℕ} (m : Fin k → ℕ) (x : ℕ) :
    Multiset.count x (univ.val.map m) = #{i : Fin k | m i = x} := by
  rw [Multiset.count_eq_card_filter_eq, Multiset.filter_map, Multiset.card_map]
  have hcongr :
      Multiset.filter ((fun y ↦ x = y) ∘ m) univ.val =
        Multiset.filter (fun i : Fin k ↦ m i = x) univ.val :=
    Multiset.filter_congr fun _ _ ↦ eq_comm
  rw [hcongr]
  rfl

private lemma filter_pos_map_eq_iff_forall_card_lt {k l : ℕ} (m : Fin k → ℕ) (n : Fin l → ℕ) :
    (univ.val.map m).filter (0 < ·) = (univ.val.map n).filter (0 < ·) ↔
      ∀ t : ℕ, #{i : Fin k | t < m i} = #{j : Fin l | t < n j} := by
  constructor
  · intro heq t
    rw [card_lt_eq_card_filter_pos, card_lt_eq_card_filter_pos, heq]
  · intro hcard
    rw [Multiset.ext]
    intro x
    rcases x with _ | t
    · rw [Multiset.count_filter, Multiset.count_filter]
      simp
    · have hx : 0 < t + 1 := Nat.succ_pos t
      rw [Multiset.count_filter_of_pos hx, Multiset.count_filter_of_pos hx,
        count_map_univ_eq_card, count_map_univ_eq_card]
      have hm_split := card_lt_split m t
      have hn_split := card_lt_split n t
      have ht0 := hcard t
      have ht1 := hcard (t + 1)
      omega

private lemma int_sq_nonneg (z : ℤ) : 0 ≤ z ^ 2 := by
  rw [sq]
  rcases le_or_gt 0 z with hz | hz
  · exact Int.mul_nonneg hz hz
  · have hnz : 0 ≤ -z := by omega
    have hprod : (-z) * (-z) = z * z := by ring
    rw [← hprod]
    exact Int.mul_nonneg hnz hnz

/-- **Two-sequence pairwise minimum inequality**: for any finite sequences `m : Fin k → ℕ` and
`n : Fin l → ℕ`, twice the sum of cross-minima `min (m i) (n j)` is at most the sum of self-minima
`min (m i) (m j)` plus the sum of self-minima `min (n i) (n j)`. -/
theorem sum_min_self_add_sum_min_self_ge {k l : ℕ} (m : Fin k → ℕ) (n : Fin l → ℕ) :
    2 * ∑ i : Fin k, ∑ j : Fin l, min (m i) (n j) ≤
      (∑ i : Fin k, ∑ j : Fin k, min (m i) (m j)) +
        (∑ i : Fin l, ∑ j : Fin l, min (n i) (n j)) := by
  let B := (∑ i : Fin k, m i) + (∑ j : Fin l, n j)
  have hm : ∀ i : Fin k, m i ≤ B := fun i ↦
    le_trans (single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ i)) (Nat.le_add_right _ _)
  have hn : ∀ j : Fin l, n j ≤ B := fun j ↦
    le_trans (single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ j)) (Nat.le_add_left _ _)
  have hdiff := sum_min_diff_eq_sum_sq m n hm hn
  have hnonneg :
      (0 : ℤ) ≤
        ∑ t ∈ range B, ((#{i : Fin k | t < m i} : ℤ) - (#{j : Fin l | t < n j} : ℤ)) ^ 2 :=
    sum_nonneg fun _ _ ↦ int_sq_nonneg _
  rw [← hdiff, sub_nonneg] at hnonneg
  exact_mod_cast hnonneg

/-- **Equality characterization for the two-sequence minimum inequality**: equality holds in
`sum_min_self_add_sum_min_self_ge` if and only if `m` and `n` have the same multiset of
strictly positive entries. -/
theorem sum_min_self_add_sum_min_self_eq_iff {k l : ℕ} (m : Fin k → ℕ) (n : Fin l → ℕ) :
    2 * ∑ i : Fin k, ∑ j : Fin l, min (m i) (n j) =
      (∑ i : Fin k, ∑ j : Fin k, min (m i) (m j)) +
        (∑ i : Fin l, ∑ j : Fin l, min (n i) (n j)) ↔
      (univ.val.map m).filter (0 < ·) = (univ.val.map n).filter (0 < ·) := by
  let B := (∑ i : Fin k, m i) + (∑ j : Fin l, n j)
  have hm : ∀ i : Fin k, m i ≤ B := fun i ↦
    le_trans (single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ i)) (Nat.le_add_right _ _)
  have hn : ∀ j : Fin l, n j ≤ B := fun j ↦
    le_trans (single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ j)) (Nat.le_add_left _ _)
  have hdiff := sum_min_diff_eq_sum_sq m n hm hn
  rw [filter_pos_map_eq_iff_forall_card_lt]
  constructor
  · intro heq t
    by_cases ht : t < B
    · have hzero :
          ∑ s ∈ range B, ((#{i : Fin k | s < m i} : ℤ) - (#{j : Fin l | s < n j} : ℤ)) ^ 2 = 0 := by
        rw [← hdiff]
        omega
      have hterm :=
        (sum_eq_zero_iff_of_nonneg (fun _ _ ↦ int_sq_nonneg _)).mp hzero t (mem_range.mpr ht)
      have hsub : (#{i : Fin k | t < m i} : ℤ) - (#{j : Fin l | t < n j} : ℤ) = 0 :=
        sq_eq_zero_iff.mp hterm
      omega
    · have hm0 : #{i : Fin k | t < m i} = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]
        intro i _
        exact not_lt.mpr (le_trans (hm i) (Nat.le_of_not_lt ht))
      have hn0 : #{j : Fin l | t < n j} = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]
        intro j _
        exact not_lt.mpr (le_trans (hn j) (Nat.le_of_not_lt ht))
      rw [hm0, hn0]
  · intro hcard
    have hzero :
        ∑ s ∈ range B, ((#{i : Fin k | s < m i} : ℤ) - (#{j : Fin l | s < n j} : ℤ)) ^ 2 = 0 := by
      refine sum_eq_zero fun s _ ↦ ?_
      rw [hcard s, sub_self, sq, mul_zero]
    rw [← hdiff] at hzero
    omega

/-- **Positive-sequence equality criterion**: when every entry of `m : Fin k → ℕ` and
`n : Fin l → ℕ` is strictly positive, equality holds in `sum_min_self_add_sum_min_self_ge`
if and only if there exists a bijection `e : Fin k ≃ Fin l` such that `n (e i) = m i` for all `i`.
-/
theorem sum_min_self_add_sum_min_self_eq_iff_exists_equiv {k l : ℕ} {m : Fin k → ℕ}
    {n : Fin l → ℕ} (hm : ∀ i, 0 < m i) (hn : ∀ j, 0 < n j) :
    2 * ∑ i : Fin k, ∑ j : Fin l, min (m i) (n j) =
      (∑ i : Fin k, ∑ j : Fin k, min (m i) (m j)) +
        (∑ i : Fin l, ∑ j : Fin l, min (n i) (n j)) ↔
      ∃ e : Fin k ≃ Fin l, ∀ i, n (e i) = m i := by
  rw [sum_min_self_add_sum_min_self_eq_iff]
  have hm_fil : (univ.val.map m).filter (0 < ·) = univ.val.map m := by
    rw [Multiset.filter_eq_self]
    intro x hx
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hx
    exact hm i
  have hn_fil : (univ.val.map n).filter (0 < ·) = univ.val.map n := by
    rw [Multiset.filter_eq_self]
    intro x hx
    obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp hx
    exact hn j
  rw [hm_fil, hn_fil]
  constructor
  · intro hmap
    have hcard (x : ℕ) : Fintype.card {i : Fin k // m i = x} =
        Fintype.card {j : Fin l // n j = x} := by
      rw [Fintype.card_subtype, Fintype.card_subtype, ← count_map_univ_eq_card,
        ← count_map_univ_eq_card, hmap]
    refine ⟨Equiv.ofFiberEquiv fun x ↦ Fintype.equivOfCardEq (hcard x), fun i ↦ ?_⟩
    exact Equiv.ofFiberEquiv_map (fun x ↦ Fintype.equivOfCardEq (hcard x)) i
  · rintro ⟨e, he⟩
    have hcomp : m = n ∘ e := funext fun i ↦ (he i).symm
    rw [hcomp, ← Multiset.map_map]
    have huniv : univ.val.map e = (univ : Finset (Fin l)).val := by
      simp
    rw [huniv]

end TwoSequences

/-! ### 2. Cyclic multi-sequence minimum inequality and strict drop -/

section CyclicSequences

private lemma sum_shift_one_fin {l : ℕ} [NeZero l] {β : Type*} [AddCommMonoid β]
    (f : Fin l → β) :
    ∑ r : Fin l, f (r + 1) = ∑ r : Fin l, f r :=
  Equiv.sum_comp (Equiv.addRight (1 : Fin l)) f

private lemma const_of_succ_eq_fin {l : ℕ} [NeZero l] {α : Type*} (f : Fin l → α)
    (hstep : ∀ r : Fin l, f r = f (r + 1)) (r : Fin l) :
    f r = f 0 := by
  have hind : ∀ (n : ℕ) (hn : n < l), f ⟨n, hn⟩ = f 0 := by
    intro n
    induction n with
    | zero =>
      intro hn
      have h0 : (⟨0, hn⟩ : Fin l) = 0 := Fin.ext rfl
      rw [h0]
    | succ n ih =>
      intro hn
      have h1 : ((1 : Fin l) : ℕ) = 1 := by
        rw [Fin.val_one']
        exact Nat.mod_eq_of_lt (by omega)
      have hadd : (⟨n, by omega⟩ : Fin l) + 1 = ⟨n + 1, hn⟩ := by
        apply Fin.ext
        rw [Fin.val_add, h1, Nat.mod_eq_of_lt hn]
      rw [← hadd, ← hstep ⟨n, by omega⟩, ih (by omega)]
  exact hind r.1 r.isLt

/-- **Cyclic multi-sequence minimum inequality**: for a cyclic family of `l` finite sequences
`m r : Fin (k r) → ℕ` (`[NeZero l]`), the cyclic cross-minimum sum over `(r, r + 1)` is bounded
above by the total self-minimum sum. -/
theorem sum_cycle_min_le_sum_self {l : ℕ} [NeZero l] (k : Fin l → ℕ)
    (m : ∀ r : Fin l, Fin (k r) → ℕ) :
    ∑ r : Fin l, ∑ i : Fin (k r), ∑ j : Fin (k (r + 1)), min (m r i) (m (r + 1) j) ≤
      ∑ r : Fin l, ∑ i : Fin (k r), ∑ j : Fin (k r), min (m r i) (m r j) := by
  let selfSum (r : Fin l) : ℕ := ∑ i : Fin (k r), ∑ j : Fin (k r), min (m r i) (m r j)
  let crossSum (r : Fin l) : ℕ :=
    ∑ i : Fin (k r), ∑ j : Fin (k (r + 1)), min (m r i) (m (r + 1) j)
  have h2 : 2 * ∑ r : Fin l, crossSum r ≤ 2 * ∑ r : Fin l, selfSum r := by
    calc
      2 * ∑ r : Fin l, crossSum r
        = ∑ r : Fin l, 2 * crossSum r := mul_sum univ crossSum 2
      _ ≤ ∑ r : Fin l, (selfSum r + selfSum (r + 1)) :=
          sum_le_sum fun r _ ↦ sum_min_self_add_sum_min_self_ge (m r) (m (r + 1))
      _ = (∑ r : Fin l, selfSum r) + (∑ r : Fin l, selfSum (r + 1)) := sum_add_distrib
      _ = (∑ r : Fin l, selfSum r) + (∑ r : Fin l, selfSum r) := by rw [sum_shift_one_fin]
      _ = 2 * ∑ r : Fin l, selfSum r := (two_mul _).symm
  dsimp only [selfSum, crossSum] at h2
  omega

/-- **Equality characterization for the cyclic multi-sequence minimum inequality**: equality holds
in `sum_cycle_min_le_sum_self` if and only if all `l` sequences share the same multiset of
strictly positive entries. -/
theorem sum_cycle_min_eq_sum_self_iff {l : ℕ} [NeZero l] (k : Fin l → ℕ)
    (m : ∀ r : Fin l, Fin (k r) → ℕ) :
    (∑ r : Fin l, ∑ i : Fin (k r), ∑ j : Fin (k (r + 1)), min (m r i) (m (r + 1) j) =
      ∑ r : Fin l, ∑ i : Fin (k r), ∑ j : Fin (k r), min (m r i) (m r j)) ↔
      ∀ r : Fin l, (univ.val.map (m r)).filter (0 < ·) = (univ.val.map (m 0)).filter (0 < ·) := by
  let selfSum (r : Fin l) : ℕ := ∑ i : Fin (k r), ∑ j : Fin (k r), min (m r i) (m r j)
  let crossSum (r : Fin l) : ℕ :=
    ∑ i : Fin (k r), ∑ j : Fin (k (r + 1)), min (m r i) (m (r + 1) j)
  have hsum_rhs :
      ∑ r : Fin l, (selfSum r + selfSum (r + 1)) = 2 * ∑ r : Fin l, selfSum r := by
    rw [sum_add_distrib, sum_shift_one_fin, two_mul]
  have hle_term (r : Fin l) : 2 * crossSum r ≤ selfSum r + selfSum (r + 1) :=
    sum_min_self_add_sum_min_self_ge (m r) (m (r + 1))
  constructor
  · intro heq
    have hsum_eq : ∑ r : Fin l, 2 * crossSum r = ∑ r : Fin l, (selfSum r + selfSum (r + 1)) := by
      rw [← mul_sum]
      dsimp only [selfSum, crossSum] at hsum_rhs ⊢
      rw [heq, ← hsum_rhs]
    have hterm_eq : ∀ r : Fin l, 2 * crossSum r = selfSum r + selfSum (r + 1) := by
      intro r
      by_contra hne
      have hlt : 2 * crossSum r < selfSum r + selfSum (r + 1) :=
        lt_of_le_of_ne (hle_term r) hne
      have hsum_lt :
          ∑ s : Fin l, 2 * crossSum s < ∑ s : Fin l, (selfSum s + selfSum (s + 1)) :=
        sum_lt_sum (fun s _ ↦ hle_term s) ⟨r, mem_univ r, hlt⟩
      exact hsum_lt.ne hsum_eq
    have hstep : ∀ r : Fin l,
        (univ.val.map (m r)).filter (0 < ·) = (univ.val.map (m (r + 1))).filter (0 < ·) :=
      fun r ↦ (sum_min_self_add_sum_min_self_eq_iff (m r) (m (r + 1))).mp (hterm_eq r)
    exact const_of_succ_eq_fin (fun r ↦ (univ.val.map (m r)).filter (0 < ·)) hstep
  · intro hall
    have hterm_eq : ∀ r : Fin l, 2 * crossSum r = selfSum r + selfSum (r + 1) := fun r ↦
      (sum_min_self_add_sum_min_self_eq_iff (m r) (m (r + 1))).mpr
        ((hall r).trans (hall (r + 1)).symm)
    have hsum_eq : 2 * ∑ r : Fin l, crossSum r = 2 * ∑ r : Fin l, selfSum r := by
      rw [mul_sum, sum_congr rfl fun r _ ↦ hterm_eq r, hsum_rhs]
    dsimp only [selfSum, crossSum] at hsum_eq
    omega

/-- **Strict drop in the cyclic minimum inequality with an all-zero sequence**: if at least one
sequence `m r₀` has no positive entries and at least one sequence `m r₁` has a strictly positive
entry, then the cyclic cross-minimum sum is strictly smaller than the self-minimum sum. -/
theorem sum_cycle_min_lt_sum_self_of_exists_eq_zero {l : ℕ} [NeZero l] (k : Fin l → ℕ)
    (m : ∀ r : Fin l, Fin (k r) → ℕ) (hzero : ∃ r₀, ∀ i, m r₀ i = 0)
    (hpos : ∃ r₁ i₁, 0 < m r₁ i₁) :
    ∑ r : Fin l, ∑ i : Fin (k r), ∑ j : Fin (k (r + 1)), min (m r i) (m (r + 1) j) + 1 ≤
      ∑ r : Fin l, ∑ i : Fin (k r), ∑ j : Fin (k r), min (m r i) (m r j) := by
  have hle := sum_cycle_min_le_sum_self k m
  suffices hne :
      ∑ r : Fin l, ∑ i : Fin (k r), ∑ j : Fin (k (r + 1)), min (m r i) (m (r + 1) j) ≠
        ∑ r : Fin l, ∑ i : Fin (k r), ∑ j : Fin (k r), min (m r i) (m r j) by
    omega
  intro heq
  have hall := (sum_cycle_min_eq_sum_self_iff k m).mp heq
  obtain ⟨r₀, hr₀⟩ := hzero
  obtain ⟨r₁, i₁, hr₁⟩ := hpos
  have heq_mult :
      (univ.val.map (m r₁)).filter (0 < ·) = (univ.val.map (m r₀)).filter (0 < ·) :=
    (hall r₁).trans (hall r₀).symm
  have hmem : m r₁ i₁ ∈ (univ.val.map (m r₁)).filter (0 < ·) :=
    Multiset.mem_filter.mpr ⟨Multiset.mem_map.mpr ⟨i₁, mem_univ i₁, rfl⟩, hr₁⟩
  rw [heq_mult, Multiset.mem_filter] at hmem
  obtain ⟨i₀, _, hi₀⟩ := Multiset.mem_map.mp hmem.1
  have hlt := hmem.2
  rw [← hi₀, hr₀ i₀] at hlt
  exact lt_irrefl 0 hlt

/-- **Strict drop in the cyclic minimum inequality with an empty sequence**: if some index `r₀`
has `k r₀ = 0` and some entry `m r₁ i₁` is strictly positive, then the cyclic cross-minimum sum is
at most the self-minimum sum minus `1`. -/
theorem sum_cycle_min_lt_sum_self_of_exists_empty {l : ℕ} [NeZero l] (k : Fin l → ℕ)
    (m : ∀ r : Fin l, Fin (k r) → ℕ) (hempty : ∃ r₀, k r₀ = 0)
    (hpos : ∃ r₁ i₁, 0 < m r₁ i₁) :
    ∑ r : Fin l, ∑ i : Fin (k r), ∑ j : Fin (k (r + 1)), min (m r i) (m (r + 1) j) + 1 ≤
      ∑ r : Fin l, ∑ i : Fin (k r), ∑ j : Fin (k r), min (m r i) (m r j) := by
  obtain ⟨r₀, hr₀⟩ := hempty
  refine sum_cycle_min_lt_sum_self_of_exists_eq_zero k m ⟨r₀, fun i ↦ ?_⟩ hpos
  exact Fin.elim0 (Fin.cast hr₀ i)

end CyclicSequences

/-! ### 3. Acyclic open-chain minimum inequality -/

section OpenChain

private def padChainLen {l : ℕ} (k : Fin l → ℕ) (r : Fin (l + 1)) : ℕ :=
  if hr : (r : ℕ) < l then k ⟨r.1, hr⟩ else 0

private lemma padChainLen_of_lt {l : ℕ} (k : Fin l → ℕ) {r : Fin (l + 1)} (hr : (r : ℕ) < l) :
    padChainLen k r = k ⟨r.1, hr⟩ := by
  simp [padChainLen, hr]

private lemma padChainLen_of_not_lt {l : ℕ} (k : Fin l → ℕ) {r : Fin (l + 1)}
    (hr : ¬ (r : ℕ) < l) : padChainLen k r = 0 := by
  simp [padChainLen, hr]

private def padChainSeq {l : ℕ} (k : Fin l → ℕ) (m : ∀ r : Fin l, Fin (k r) → ℕ)
    (r : Fin (l + 1)) (i : Fin (padChainLen k r)) : ℕ :=
  if hr : (r : ℕ) < l then
    m ⟨r.1, hr⟩ (Fin.cast (padChainLen_of_lt k hr) i)
  else
    Fin.elim0 (Fin.cast (padChainLen_of_not_lt k hr) i)

private lemma padChainSeq_of_lt {l : ℕ} (k : Fin l → ℕ) (m : ∀ r : Fin l, Fin (k r) → ℕ)
    {r : Fin (l + 1)} (hr : (r : ℕ) < l) (i : Fin (k ⟨r.1, hr⟩)) :
    padChainSeq k m r (Fin.cast (padChainLen_of_lt k hr).symm i) = m ⟨r.1, hr⟩ i := by
  simp [padChainSeq, hr]

private lemma apply_fin_cast {l : ℕ} (k : Fin l → ℕ) (m : ∀ r : Fin l, Fin (k r) → ℕ)
    {u v : Fin l} (h : u = v) (j : Fin (k v)) :
    m u (Fin.cast (congrArg k h.symm) j) = m v j := by
  subst h
  rfl

private lemma sum_padChain_self {l : ℕ} (k : Fin l → ℕ) (m : ∀ r : Fin l, Fin (k r) → ℕ) :
    (∑ r : Fin (l + 1),
        ∑ i : Fin (padChainLen k r), ∑ j : Fin (padChainLen k r),
          min (padChainSeq k m r i) (padChainSeq k m r j)) =
      ∑ r : Fin l, ∑ i : Fin (k r), ∑ j : Fin (k r), min (m r i) (m r j) := by
  rw [Fin.sum_univ_castSucc]
  have hlast : padChainLen k (Fin.last l) = 0 := padChainLen_of_not_lt k (lt_irrefl l)
  have hlast_sum :
      (∑ i : Fin (padChainLen k (Fin.last l)),
          ∑ j : Fin (padChainLen k (Fin.last l)),
            min (padChainSeq k m (Fin.last l) i) (padChainSeq k m (Fin.last l) j)) = 0 := by
    refine sum_eq_zero fun i _ ↦ ?_
    exact Fin.elim0 (Fin.cast hlast i)
  rw [hlast_sum, add_zero]
  refine sum_congr rfl fun r _ ↦ ?_
  have hr : ((r.castSucc : Fin (l + 1)) : ℕ) < l := r.isLt
  have hlen : padChainLen k r.castSucc = k r := padChainLen_of_lt k hr
  refine (Equiv.sum_comp (finCongr hlen.symm) _).symm.trans ?_
  refine sum_congr rfl fun i _ ↦ ?_
  refine (Equiv.sum_comp (finCongr hlen.symm) _).symm.trans ?_
  refine sum_congr rfl fun j _ ↦ ?_
  exact congrArg₂ min (padChainSeq_of_lt k m hr i) (padChainSeq_of_lt k m hr j)

private lemma sum_padChain_cycle {l : ℕ} (hl : 0 < l) (k : Fin l → ℕ)
    (m : ∀ r : Fin l, Fin (k r) → ℕ) :
    (∑ r : Fin (l + 1),
        ∑ i : Fin (padChainLen k r), ∑ j : Fin (padChainLen k (r + 1)),
          min (padChainSeq k m r i) (padChainSeq k m (r + 1) j)) =
      ∑ r : Fin l,
        if hr : (r : ℕ) + 1 < l then
          ∑ i : Fin (k r), ∑ j : Fin (k ⟨r.1 + 1, hr⟩), min (m r i) (m ⟨r.1 + 1, hr⟩ j)
        else 0 := by
  rw [Fin.sum_univ_castSucc]
  have hlast : padChainLen k (Fin.last l) = 0 := padChainLen_of_not_lt k (lt_irrefl l)
  have hlast_sum :
      (∑ i : Fin (padChainLen k (Fin.last l)),
          ∑ j : Fin (padChainLen k (Fin.last l + 1)),
            min (padChainSeq k m (Fin.last l) i) (padChainSeq k m (Fin.last l + 1) j)) = 0 := by
    refine sum_eq_zero fun i _ ↦ ?_
    exact Fin.elim0 (Fin.cast hlast i)
  rw [hlast_sum, add_zero]
  have h1val : ((1 : Fin (l + 1)) : ℕ) = 1 := by
    rw [Fin.val_one']
    exact Nat.mod_eq_of_lt (by omega)
  refine sum_congr rfl fun r _ ↦ ?_
  have hr0 : ((r.castSucc : Fin (l + 1)) : ℕ) < l := r.isLt
  have hsucc_val : ((r.castSucc + 1 : Fin (l + 1)) : ℕ) = (r : ℕ) + 1 := by
    rw [Fin.val_add, Fin.val_castSucc, h1val, Nat.mod_eq_of_lt (by omega)]
  by_cases hr1 : (r : ℕ) + 1 < l
  · simp only [hr1, ↓reduceDIte]
    have hr1' : ((r.castSucc + 1 : Fin (l + 1)) : ℕ) < l := by omega
    have hidx : (⟨(r.castSucc + 1 : Fin (l + 1)).1, hr1'⟩ : Fin l) = ⟨r.1 + 1, hr1⟩ :=
      Fin.ext hsucc_val
    have hlen0 : padChainLen k r.castSucc = k r := padChainLen_of_lt k hr0
    have hlen1 : padChainLen k (r.castSucc + 1) = k ⟨r.1 + 1, hr1⟩ :=
      (padChainLen_of_lt k hr1').trans (congrArg k hidx)
    refine (Equiv.sum_comp (finCongr hlen0.symm) _).symm.trans ?_
    refine sum_congr rfl fun i _ ↦ ?_
    refine (Equiv.sum_comp (finCongr hlen1.symm) _).symm.trans ?_
    refine sum_congr rfl fun j _ ↦ ?_
    have hm0 : padChainSeq k m r.castSucc (finCongr hlen0.symm i) = m r i :=
      padChainSeq_of_lt k m hr0 i
    have hm1 :
        padChainSeq k m (r.castSucc + 1) (finCongr hlen1.symm j) = m ⟨r.1 + 1, hr1⟩ j := by
      have hcast :
          finCongr hlen1.symm j =
            Fin.cast (padChainLen_of_lt k hr1').symm (Fin.cast (congrArg k hidx.symm) j) := by
        rfl
      rw [hcast, padChainSeq_of_lt k m hr1', apply_fin_cast k m hidx j]
    rw [hm0, hm1]
  · simp only [hr1, ↓reduceDIte]
    have hr1' : ¬ ((r.castSucc + 1 : Fin (l + 1)) : ℕ) < l := by omega
    have hlen1 : padChainLen k (r.castSucc + 1) = 0 := padChainLen_of_not_lt k hr1'
    refine sum_eq_zero fun i _ ↦ sum_eq_zero fun j _ ↦ ?_
    exact Fin.elim0 (Fin.cast hlen1 j)

/-- **Non-strict open-chain minimum inequality**: for an open chain of `l` finite sequences
`m r : Fin (k r) → ℕ` without cyclic wraparound, the sum of adjacent cross-minima is at most the
total self-minimum sum. -/
theorem sum_chain_min_le_sum_self {l : ℕ} (k : Fin l → ℕ) (m : ∀ r : Fin l, Fin (k r) → ℕ) :
    (∑ r : Fin l,
        if hr : (r : ℕ) + 1 < l then
          ∑ i : Fin (k r), ∑ j : Fin (k ⟨r.1 + 1, hr⟩), min (m r i) (m ⟨r.1 + 1, hr⟩ j)
        else 0) ≤
      ∑ r : Fin l, ∑ i : Fin (k r), ∑ j : Fin (k r), min (m r i) (m r j) := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · simp
  · rw [← sum_padChain_cycle hl k m, ← sum_padChain_self k m]
    exact sum_cycle_min_le_sum_self (padChainLen k) (padChainSeq k m)

/-- **Strict open-chain minimum inequality**: for an open chain of `l` finite sequences
`m r : Fin (k r) → ℕ` (with no wraparound from `l - 1` to `0`) containing at least one strictly
positive entry `0 < m r i`, the sum of adjacent cross-minima is strictly smaller than the total
self-minimum sum. -/
theorem sum_chain_min_lt_sum_self {l : ℕ} (k : Fin l → ℕ) (m : ∀ r : Fin l, Fin (k r) → ℕ)
    (hpos : ∃ r i, 0 < m r i) :
    (∑ r : Fin l,
        if hr : (r : ℕ) + 1 < l then
          ∑ i : Fin (k r), ∑ j : Fin (k ⟨r.1 + 1, hr⟩), min (m r i) (m ⟨r.1 + 1, hr⟩ j)
        else 0) + 1 ≤
      ∑ r : Fin l, ∑ i : Fin (k r), ∑ j : Fin (k r), min (m r i) (m r j) := by
  obtain ⟨r₁, i₁, hr₁⟩ := hpos
  have hl : 0 < l := lt_of_le_of_lt (Nat.zero_le _) r₁.isLt
  rw [← sum_padChain_cycle hl k m, ← sum_padChain_self k m]
  have hempty : ∃ r₀ : Fin (l + 1), padChainLen k r₀ = 0 :=
    ⟨Fin.last l, padChainLen_of_not_lt k (lt_irrefl l)⟩
  have hr₁_lt : ((r₁.castSucc : Fin (l + 1)) : ℕ) < l := r₁.isLt
  have hpos' : ∃ (r : Fin (l + 1)) (i : Fin (padChainLen k r)), 0 < padChainSeq k m r i := by
    refine ⟨r₁.castSucc, Fin.cast (padChainLen_of_lt k hr₁_lt).symm i₁, ?_⟩
    rw [padChainSeq_of_lt k m hr₁_lt i₁]
    exact hr₁
  exact sum_cycle_min_lt_sum_self_of_exists_empty (padChainLen k) (padChainSeq k m) hempty hpos'

end OpenChain

end Papers.arxiv_2610_33425
