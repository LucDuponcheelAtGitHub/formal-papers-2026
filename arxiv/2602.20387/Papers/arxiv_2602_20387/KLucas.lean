module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Herbert Batte, "On Wagstaff primes in the
   $k$-Lucas number sequence", arXiv:2602.20387, https://arxiv.org/abs/2602.20387. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Wagstaff Primes and the $k$-Generalized Lucas Sequence

This module formalizes the foundational definitions, recurrence properties, closed forms,
upper bounds, fast computable evaluation, and small-index Diophantine solution classification
for Wagstaff primes in the $k$-generalized Lucas number sequence from Herbert Batte,
"On Wagstaff primes in the $k$-Lucas number sequence" (`arXiv:2602.20387v1`).

## Main declarations

- `IsWagstaffNumber`, `IsWagstaffPrime`, `isWagstaffNumber_def`, `isWagstaffNumber_iff`,
  `isWagstaffPrime_def`, `isWagstaffPrime_iff`: predicates characterizing Wagstaff numbers
  `(2 ^ p + 1) / 3` and Wagstaff primes for odd primes `p ≥ 3`, with witnesses at
  `1, 2, 3, 11, 43`.
- `kLucas`, `kLucas_def`, `kLucas_of_neg`, `kLucas_zero`, `kLucas_one`, `kLucas_two`,
  `kLucas_of_two_le`, `kLucas_nonneg`, `kLucasNat`, `coe_kLucasNat`, `kLucasNat_of_two_le`:
  the $k$-generalized Lucas sequence `(L_n^{(k)})_{n ≥ 2 - k}` on `ℤ` and `ℕ`.
- `kLucas_eq_three_mul_two_pow`, `kLucasNat_eq_three_mul_two_pow`: closed form
  `L_n^{(k)} = 3 * 2 ^ (n - 2)` for `2 ≤ n ≤ k`.
- `kLucas_succ_eq`, `kLucasNat_succ_eq`, `kLucas_lt_three_mul_two_pow`,
  `kLucasNat_lt_three_mul_two_pow`: boundary value `L_{k+1}^{(k)} = 3 * 2 ^ (k - 1) - 2` and
  strict upper bound `L_n^{(k)} < 3 * 2 ^ (n - 2)` for `n ≥ k + 1`.
- `kLucasFast`, `kLucasFast_eq_kLucasNat`: linear-time sliding-window evaluator for `kLucasNat`.
- `eq_nk_of_le_k`, `solution_of_le_k`: complete classification of solutions to
  `3 * L_n^{(k)} = 2 ^ p + 1` in the regime `2 ≤ k`, `n ≤ k`, and odd prime `p ≥ 3`.

## Source correspondence

- `Wagstaff_k-Lucas_numbers.tex` (Section 1.1, Eq. (1.1),
  Theorem 1.1): `IsWagstaffNumber`, `IsWagstaffPrime`, `kLucas`, `kLucasNat`, and concrete
  witnesses `kLucasNat_two_eq_three`, `kLucasNat_two_five_eq_eleven`,
  `kLucasNat_four_six_eq_fortyThree`.
- `Wagstaff_k-Lucas_numbers.tex` (Section 2.1, Eq. (2.1)):
  `kLucas_eq_three_mul_two_pow` and `kLucasNat_eq_three_mul_two_pow`.
- `Wagstaff_k-Lucas_numbers.tex` (Section 2.1, Eq. (2.2)):
  `kLucas_succ_eq`, `kLucasNat_succ_eq`, `kLucas_lt_three_mul_two_pow`, and
  `kLucasNat_lt_three_mul_two_pow`.
- `Wagstaff_k-Lucas_numbers.tex` (Section 3.1, Eq. (3.1)):
  `eq_nk_of_le_k` and `solution_of_le_k`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2602_20387

/-! ### 1. Wagstaff Numbers and Wagstaff Primes -/

/-- A natural number `w` is a **Wagstaff number** if `3 * w = 2 ^ p + 1` for some odd prime
`p ≥ 3`. -/
@[expose] def IsWagstaffNumber (w : ℕ) : Prop :=
  ∃ p : ℕ, Nat.Prime p ∧ 3 ≤ p ∧ 3 * w = 2 ^ p + 1

/-- Definitional equality for `IsWagstaffNumber`. -/
lemma isWagstaffNumber_def (w : ℕ) :
    IsWagstaffNumber w = (∃ p : ℕ, Nat.Prime p ∧ 3 ≤ p ∧ 3 * w = 2 ^ p + 1) :=
  rfl

/-- Unfolding characterization of `IsWagstaffNumber`. -/
@[simp, grind =]
theorem isWagstaffNumber_iff (w : ℕ) :
    IsWagstaffNumber w ↔ ∃ p : ℕ, Nat.Prime p ∧ 3 ≤ p ∧ 3 * w = 2 ^ p + 1 :=
  Iff.rfl

/-- A natural number `w` is a **Wagstaff prime** if `w` is prime and `w = (2 ^ p + 1) / 3` for
some odd prime `p ≥ 3`. -/
@[expose] def IsWagstaffPrime (w : ℕ) : Prop :=
  Nat.Prime w ∧ IsWagstaffNumber w

/-- Definitional equality for `IsWagstaffPrime`. -/
lemma isWagstaffPrime_def (w : ℕ) :
    IsWagstaffPrime w = (Nat.Prime w ∧ IsWagstaffNumber w) :=
  rfl

/-- Unfolding characterization of `IsWagstaffPrime`. -/
@[simp, grind =]
theorem isWagstaffPrime_iff (w : ℕ) :
    IsWagstaffPrime w ↔ Nat.Prime w ∧ IsWagstaffNumber w :=
  Iff.rfl

/-- Every Wagstaff prime is prime. -/
theorem IsWagstaffPrime.prime {w : ℕ} (hw : IsWagstaffPrime w) : Nat.Prime w :=
  hw.1

/-- Every Wagstaff prime is a Wagstaff number. -/
theorem IsWagstaffPrime.isWagstaffNumber {w : ℕ} (hw : IsWagstaffPrime w) : IsWagstaffNumber w :=
  hw.2

/-- `3 = (2 ^ 3 + 1) / 3` is a Wagstaff prime. -/
theorem isWagstaffPrime_three : IsWagstaffPrime 3 :=
  ⟨by norm_num, 3, by norm_num, le_rfl, by norm_num⟩

/-- `11 = (2 ^ 5 + 1) / 3` is a Wagstaff prime. -/
theorem isWagstaffPrime_eleven : IsWagstaffPrime 11 :=
  ⟨by norm_num, 5, by norm_num, by norm_num, by norm_num⟩

/-- `43 = (2 ^ 7 + 1) / 3` is a Wagstaff prime. -/
theorem isWagstaffPrime_fortyThree : IsWagstaffPrime 43 :=
  ⟨by norm_num, 7, by norm_num, by norm_num, by norm_num⟩

/-- `1` is not a Wagstaff prime. -/
theorem not_isWagstaffPrime_one : ¬ IsWagstaffPrime 1 :=
  fun hw ↦ Nat.not_prime_one hw.prime

/-- `2` is prime, but `3 * 2 = 6` is not of the form `2 ^ p + 1` with `p ≥ 3`, so `2` is not a
Wagstaff prime. -/
theorem not_isWagstaffPrime_two : ¬ IsWagstaffPrime 2 := by
  rintro ⟨_, p, _, hp3, h⟩
  obtain ⟨d, rfl⟩ : ∃ d, p = d + 1 := ⟨p - 1, by omega⟩
  rw [pow_succ'] at h
  omega

/-! ### 2. The $k$-Generalized Lucas Sequence -/

/-- The $k$-generalized Lucas number `L_n^{(k)}` indexed by `n : ℤ`: zero for `n < 0` (in
particular for `2 - k ≤ n ≤ -1`), `L_0^{(k)} = 2`, `L_1^{(k)} = 1`, and
`L_n^{(k)} = ∑_{j=1}^k L_{n-j}^{(k)}` for `n ≥ 2`. -/
def kLucas (k : ℕ) : ℤ → ℤ
  | Int.ofNat 0 => 2
  | Int.ofNat 1 => 1
  | Int.ofNat (m + 2) =>
    ∑ j ∈ (Finset.Icc 1 k).attach,
      if h : j.1 ≤ m + 2 then kLucas k (Int.ofNat (m + 2 - j.1)) else 0
  | Int.negSucc _ => 0
termination_by n => n.natAbs
decreasing_by
  have hj1 : 1 ≤ j.1 := (Finset.mem_Icc.mp j.2).1
  change m + 2 - j.1 < m + 2
  omega

/-- For `n < 0`, `kLucas k n = 0`. -/
@[simp]
theorem kLucas_of_neg (k : ℕ) {n : ℤ} (hn : n < 0) : kLucas k n = 0 := by
  cases n with
  | ofNat m =>
    have hnonneg : (0 : ℤ) ≤ Int.ofNat m := Int.natCast_nonneg m
    omega
  | negSucc m => simp [kLucas.eq_def]

/-- Initial value `L_0^{(k)} = 2`. -/
@[simp]
theorem kLucas_zero (k : ℕ) : kLucas k 0 = 2 := by
  simp [kLucas.eq_def]

/-- Initial value `L_1^{(k)} = 1`. -/
@[simp]
theorem kLucas_one (k : ℕ) : kLucas k 1 = 1 := by
  simp [kLucas.eq_def]

private lemma kLucas_ofNat_add_two (k m : ℕ) :
    kLucas k ((m + 2 : ℕ) : ℤ) =
      ∑ j ∈ Finset.Icc 1 k, kLucas k (((m + 2 : ℕ) : ℤ) - (j : ℤ)) := by
  change kLucas k (Int.ofNat (m + 2)) = _
  rw [kLucas.eq_def]
  simp only []
  rw [← Finset.sum_attach (Finset.Icc 1 k)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with hjm
  · have hsub : (((m + 2 : ℕ) : ℤ) - (j.1 : ℤ)) = ((m + 2 - j.1 : ℕ) : ℤ) := by omega
    rw [hsub]
    rfl
  · exact (kLucas_of_neg k (by omega)).symm

/-- Recurrence relation `L_n^{(k)} = ∑_{j=1}^k L_{n-j}^{(k)}` for all `n ≥ 2`. -/
theorem kLucas_of_two_le (k : ℕ) {n : ℤ} (hn : 2 ≤ n) :
    kLucas k n = ∑ j ∈ Finset.Icc 1 k, kLucas k (n - (j : ℤ)) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = ((m + 2 : ℕ) : ℤ) := ⟨(n - 2).toNat, by omega⟩
  exact kLucas_ofNat_add_two k m

/-- Definitional piecewise unfolding of `kLucas k n`. -/
lemma kLucas_def (k : ℕ) (n : ℤ) :
    kLucas k n =
      if n < 0 then 0
      else if n = 0 then 2
      else if n = 1 then 1
      else ∑ j ∈ Finset.Icc 1 k, kLucas k (n - (j : ℤ)) := by
  split_ifs with hn0 h0 h1
  · exact kLucas_of_neg k hn0
  · subst h0; exact kLucas_zero k
  · subst h1; exact kLucas_one k
  · exact kLucas_of_two_le k (by omega)

/-- For `k ≥ 2`, `L_2^{(k)} = 3`. -/
@[simp]
theorem kLucas_two {k : ℕ} (hk : 2 ≤ k) : kLucas k 2 = 3 := by
  rw [kLucas_of_two_le k (by decide : (2 : ℤ) ≤ 2),
    ← Finset.sum_subset (Finset.Icc_subset_Icc_right hk)]
  · rw [show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
    norm_num
  · intro j hj hnot
    rw [Finset.mem_Icc] at hj hnot
    exact kLucas_of_neg k (by omega)

/-- Every term of the $k$-generalized Lucas sequence is non-negative. -/
@[simp]
theorem kLucas_nonneg (k : ℕ) (n : ℤ) : 0 ≤ kLucas k n := by
  cases n with
  | negSucc m => rw [kLucas_of_neg k (Int.negSucc_lt_zero m)]
  | ofNat m =>
    change 0 ≤ kLucas k (m : ℤ)
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      rcases m with _ | _ | m
      · rw [Nat.cast_zero, kLucas_zero]; norm_num
      · rw [Nat.cast_add, Nat.cast_zero, zero_add, Nat.cast_one, kLucas_one]; norm_num
      · rw [kLucas_ofNat_add_two]
        refine Finset.sum_nonneg fun j hj ↦ ?_
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        by_cases hjm : j ≤ m + 2
        · rw [show (((m + 2 : ℕ) : ℤ) - (j : ℤ)) = ((m + 2 - j : ℕ) : ℤ) by omega]
          exact ih (m + 2 - j) (by omega)
        · rw [kLucas_of_neg k (by omega)]

/-- Natural-number version of the $k$-generalized Lucas sequence for non-negative indices `n`. -/
@[expose] def kLucasNat (k n : ℕ) : ℕ :=
  (kLucas k (n : ℤ)).toNat

/-- Definitional equality for `kLucasNat`. -/
lemma kLucasNat_def (k n : ℕ) : kLucasNat k n = (kLucas k (n : ℤ)).toNat :=
  rfl

/-- Casting `kLucasNat k n` to `ℤ` recovers `kLucas k n`. -/
@[simp]
theorem coe_kLucasNat (k n : ℕ) : (kLucasNat k n : ℤ) = kLucas k (n : ℤ) :=
  Int.toNat_of_nonneg (kLucas_nonneg k n)

/-- Initial value `L_0^{(k)} = 2` on `ℕ`. -/
@[simp]
theorem kLucasNat_zero (k : ℕ) : kLucasNat k 0 = 2 :=
  Nat.cast_injective (R := ℤ) (by simp)

/-- Initial value `L_1^{(k)} = 1` on `ℕ`. -/
@[simp]
theorem kLucasNat_one (k : ℕ) : kLucasNat k 1 = 1 :=
  Nat.cast_injective (R := ℤ) (by simp)

/-- For `k ≥ 2`, `L_2^{(k)} = 3` on `ℕ`. -/
@[simp]
theorem kLucasNat_two {k : ℕ} (hk : 2 ≤ k) : kLucasNat k 2 = 3 :=
  Nat.cast_injective (R := ℤ) (by simpa using kLucas_two hk)

/-- General recurrence `L_n^{(k)} = ∑_{j=1}^{\min(k, n)} L_{n-j}^{(k)}` on `ℕ` for `n ≥ 2`. -/
theorem kLucasNat_of_two_le (k : ℕ) {n : ℕ} (hn : 2 ≤ n) :
    kLucasNat k n = ∑ j ∈ Finset.Icc 1 (min k n), kLucasNat k (n - j) := by
  apply Nat.cast_injective (R := ℤ)
  rw [coe_kLucasNat, kLucas_of_two_le k (by exact_mod_cast hn), Nat.cast_sum]
  have hsub : Finset.Icc 1 (min k n) ⊆ Finset.Icc 1 k :=
    Finset.Icc_subset_Icc_right (Nat.min_le_left k n)
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjn : j ≤ n := (Finset.mem_Icc.mp hj).2.trans (Nat.min_le_right k n)
    have hcast : ((n : ℤ) - (j : ℤ)) = ((n - j : ℕ) : ℤ) := by omega
    rw [coe_kLucasNat, hcast]
  · intro j hj hnot
    rw [Finset.mem_Icc] at hj hnot
    exact kLucas_of_neg k (by omega)

/-- When `2 ≤ n` and `k ≤ n`, `L_n^{(k)} = ∑_{j=1}^k L_{n-j}^{(k)}` on `ℕ`. -/
theorem kLucasNat_of_k_le {k n : ℕ} (h2 : 2 ≤ n) (hk : k ≤ n) :
    kLucasNat k n = ∑ j ∈ Finset.Icc 1 k, kLucasNat k (n - j) := by
  rw [kLucasNat_of_two_le k h2, Nat.min_eq_left hk]

/-! ### 3. Closed Forms and Upper Bounds -/

private lemma sum_Icc_two_pow_sub (m : ℕ) :
    ∑ j ∈ Finset.Icc 1 (m + 1), (2 : ℤ) ^ (m + 1 - j) = (2 : ℤ) ^ (m + 1) - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 2)]
    have hshift :
        ∑ j ∈ Finset.Icc 1 (m + 1), (2 : ℤ) ^ (m + 2 - j) =
          2 * ∑ j ∈ Finset.Icc 1 (m + 1), (2 : ℤ) ^ (m + 1 - j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjm : j ≤ m + 1 := (Finset.mem_Icc.mp hj).2
      have hidx : m + 2 - j = (m + 1 - j) + 1 := by omega
      rw [hidx, pow_succ']
    rw [hshift, ih]
    simp only [Nat.sub_self, pow_zero]
    ring

/-- Closed form for `2 ≤ n ≤ k`: `L_n^{(k)} = 3 * 2 ^ (n - 2)`. -/
theorem kLucas_eq_three_mul_two_pow {k n : ℕ} (h2 : 2 ≤ n) (hnk : n ≤ k) :
    kLucas k (n : ℤ) = 3 * (2 : ℤ) ^ (n - 2) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    rcases m with _ | m
    · simpa using kLucas_two (h2.trans hnk)
    · rw [kLucas_of_two_le k (by omega : (2 : ℤ) ≤ ((m + 3 : ℕ) : ℤ))]
      have hsub : Finset.Icc 1 (m + 3) ⊆ Finset.Icc 1 k := Finset.Icc_subset_Icc_right hnk
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 3),
          Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 2)]
        have hmain :
            ∑ j ∈ Finset.Icc 1 (m + 1), kLucas k (((m + 3 : ℕ) : ℤ) - (j : ℤ)) =
              3 * ∑ j ∈ Finset.Icc 1 (m + 1), (2 : ℤ) ^ (m + 1 - j) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [Finset.mem_Icc] at hj
          have hcast : (((m + 3 : ℕ) : ℤ) - (j : ℤ)) = ((m + 3 - j : ℕ) : ℤ) := by omega
          rw [hcast, ih (m + 3 - j) (by omega) (by omega) (by omega)]
          have hidx : m + 3 - j - 2 = m + 1 - j := by omega
          rw [hidx]
        have h1 : (((m + 3 : ℕ) : ℤ) - ((m + 2 : ℕ) : ℤ)) = 1 := by omega
        have h0 : (((m + 3 : ℕ) : ℤ) - ((m + 3 : ℕ) : ℤ)) = 0 := by omega
        rw [hmain, sum_Icc_two_pow_sub, h1, h0, kLucas_one, kLucas_zero]
        have hidx2 : m + 3 - 2 = m + 1 := by omega
        rw [hidx2]
        ring
      · intro j hj hnot
        rw [Finset.mem_Icc] at hj hnot
        exact kLucas_of_neg k (by omega)

/-- Natural-number version of `kLucas_eq_three_mul_two_pow`: `L_n^{(k)} = 3 * 2 ^ (n - 2)` for
all `2 ≤ n ≤ k`. -/
theorem kLucasNat_eq_three_mul_two_pow {k n : ℕ} (h2 : 2 ≤ n) (hnk : n ≤ k) :
    kLucasNat k n = 3 * 2 ^ (n - 2) := by
  apply Nat.cast_injective (R := ℤ)
  rw [coe_kLucasNat, kLucas_eq_three_mul_two_pow h2 hnk]
  push_cast
  rfl

/-- Boundary identity `L_{k+1}^{(k)} = 3 * 2 ^ (k - 1) - 2` for `k ≥ 2`. -/
theorem kLucas_succ_eq {k : ℕ} (hk : 2 ≤ k) :
    kLucas k ((k + 1 : ℕ) : ℤ) = 3 * (2 : ℤ) ^ (k - 1) - 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  rw [kLucas_of_two_le (m + 2) (by omega : (2 : ℤ) ≤ ((m + 3 : ℕ) : ℤ)),
    Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 2)]
  have hmain :
      ∑ j ∈ Finset.Icc 1 (m + 1), kLucas (m + 2) (((m + 3 : ℕ) : ℤ) - (j : ℤ)) =
        3 * ∑ j ∈ Finset.Icc 1 (m + 1), (2 : ℤ) ^ (m + 1 - j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    have hcast : (((m + 3 : ℕ) : ℤ) - (j : ℤ)) = ((m + 3 - j : ℕ) : ℤ) := by omega
    rw [hcast, kLucas_eq_three_mul_two_pow (by omega) (by omega)]
    have hidx : m + 3 - j - 2 = m + 1 - j := by omega
    rw [hidx]
  have h1 : (((m + 3 : ℕ) : ℤ) - ((m + 2 : ℕ) : ℤ)) = 1 := by omega
  rw [hmain, sum_Icc_two_pow_sub, h1, kLucas_one]
  have hidx2 : m + 2 - 1 = m + 1 := by omega
  rw [hidx2]
  ring

/-- Natural-number boundary identity `L_{k+1}^{(k)} = 3 * 2 ^ (k - 1) - 2` for `k ≥ 2`. -/
theorem kLucasNat_succ_eq {k : ℕ} (hk : 2 ≤ k) :
    kLucasNat k (k + 1) = 3 * 2 ^ (k - 1) - 2 := by
  apply Nat.cast_injective (R := ℤ)
  have hpow : (1 : ℕ) ≤ 2 ^ (k - 1) := Nat.one_le_two_pow
  rw [coe_kLucasNat, kLucas_succ_eq hk, Nat.cast_sub (by omega)]
  push_cast
  rfl

private lemma sum_Icc_two_pow_lt (k n : ℕ) (hk : 2 ≤ k) (hn : k + 2 ≤ n) :
    ∑ j ∈ Finset.Icc 1 k, (2 : ℤ) ^ (n - j - 2) < (2 : ℤ) ^ (n - 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  have hfactor :
      ∑ j ∈ Finset.Icc 1 (m + 2), (2 : ℤ) ^ (n - j - 2) =
        (2 : ℤ) ^ (n - (m + 4)) * ∑ j ∈ Finset.Icc 1 (m + 2), (2 : ℤ) ^ (m + 2 - j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hjm : j ≤ m + 2 := (Finset.mem_Icc.mp hj).2
    rw [Nat.sub_sub]
    have hexp : n - (j + 2) = (n - (m + 4)) + (m + 2 - j) := by omega
    rw [hexp, pow_add]
  rw [hfactor, sum_Icc_two_pow_sub (m + 1)]
  have hpos : (0 : ℤ) < (2 : ℤ) ^ (n - (m + 4)) := pow_pos (by decide) _
  have hlt : (2 : ℤ) ^ (m + 2) - 1 < (2 : ℤ) ^ (m + 2) := by omega
  calc
    (2 : ℤ) ^ (n - (m + 4)) * ((2 : ℤ) ^ (m + 2) - 1)
      < (2 : ℤ) ^ (n - (m + 4)) * (2 : ℤ) ^ (m + 2) := mul_lt_mul_of_pos_left hlt hpos
    _ = (2 : ℤ) ^ (n - 2) := by
      rw [← pow_add]
      congr 1
      omega

/-- Strict upper bound for `k ≥ 2` and `n ≥ k + 1`: `L_n^{(k)} < 3 * 2 ^ (n - 2)`. -/
theorem kLucas_lt_three_mul_two_pow {k n : ℕ} (hk : 2 ≤ k) (hn : k + 1 ≤ n) :
    kLucas k (n : ℤ) < 3 * (2 : ℤ) ^ (n - 2) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_lt_of_le hn with rfl | hgt
    · rw [kLucas_succ_eq hk]
      have hidx : k + 1 - 2 = k - 1 := by omega
      rw [hidx]
      omega
    · rw [kLucas_of_two_le k (by omega : (2 : ℤ) ≤ (n : ℤ))]
      have hsum :
          ∑ j ∈ Finset.Icc 1 k, kLucas k ((n : ℤ) - (j : ℤ)) ≤
            3 * ∑ j ∈ Finset.Icc 1 k, (2 : ℤ) ^ (n - j - 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j hj ↦ ?_
        rw [Finset.mem_Icc] at hj
        have hcast : ((n : ℤ) - (j : ℤ)) = ((n - j : ℕ) : ℤ) := by omega
        rw [hcast]
        by_cases hnj : n - j ≤ k
        · rw [kLucas_eq_three_mul_two_pow (by omega) hnj]
        · exact le_of_lt (ih (n - j) (by omega) (by omega))
      exact hsum.trans_lt (mul_lt_mul_of_pos_left (sum_Icc_two_pow_lt k n hk hgt) (by decide))

/-- Natural-number version of `kLucas_lt_three_mul_two_pow`: `L_n^{(k)} < 3 * 2 ^ (n - 2)` for
all `k ≥ 2` and `n ≥ k + 1`. -/
theorem kLucasNat_lt_three_mul_two_pow {k n : ℕ} (hk : 2 ≤ k) (hn : k + 1 ≤ n) :
    kLucasNat k n < 3 * 2 ^ (n - 2) := by
  have h := kLucas_lt_three_mul_two_pow hk hn
  rw [← coe_kLucasNat] at h
  exact_mod_cast h

/-! ### 4. Fast Computable Evaluation and Small-Index Solutions -/

private def specWindow (k m : ℕ) : List ℕ :=
  List.ofFn fun i : Fin k ↦ (kLucas k ((m : ℤ) - (i.1 : ℤ))).toNat

private lemma sum_ofFn_nat (k : ℕ) (f : ℕ → ℕ) :
    (List.ofFn fun i : Fin k ↦ f i.1).sum = ∑ i ∈ Finset.range k, f i := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    simp only [List.ofFn_succ, List.sum_cons, Fin.val_zero, Fin.val_succ,
      Finset.sum_range_succ']
    rw [ih (fun i ↦ f (i + 1)), add_comm]

private lemma specWindow_one (k : ℕ) :
    specWindow (k + 2) 1 = 1 :: 2 :: List.replicate k 0 := by
  apply List.ext_getElem
  · simp [specWindow]
  · intro i hi1 hi2
    simp only [specWindow, List.length_ofFn] at hi1
    rcases i with _ | _ | i
    · simp [specWindow]
    · simp [specWindow]
    · simp only [specWindow, List.getElem_ofFn, List.getElem_cons_succ, List.getElem_replicate]
      rw [kLucas_of_neg (k + 2) (by omega)]
      rfl

private lemma step_specWindow {k m : ℕ} (hm : 1 ≤ m) :
    (((specWindow (k + 2) m).sum :: specWindow (k + 2) m).take (k + 2)) =
      specWindow (k + 2) (m + 1) := by
  apply List.ext_getElem
  · simp [specWindow]
  · intro i hi1 hi2
    simp only [specWindow, List.length_ofFn] at hi2
    rcases i with _ | i
    · simp only [List.getElem_take, List.getElem_cons_zero, specWindow, List.getElem_ofFn,
        Nat.cast_zero, sub_zero]
      apply Nat.cast_injective (R := ℤ)
      rw [Int.toNat_of_nonneg (kLucas_nonneg _ _),
        kLucas_of_two_le (k + 2) (by omega : (2 : ℤ) ≤ ((m + 1 : ℕ) : ℤ)),
        sum_ofFn_nat (k + 2) (fun j ↦ (kLucas (k + 2) ((m : ℤ) - (j : ℤ))).toNat),
        Nat.cast_sum]
      refine Finset.sum_bij (fun x _ ↦ x + 1)
        (fun x hx ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hx; omega⟩)
        (fun _ _ _ _ h ↦ by omega)
        (fun j hj ↦ ⟨j - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega),
          by have := Finset.mem_Icc.mp hj; omega⟩)
        (fun x _ ↦ ?_)
      rw [Int.toNat_of_nonneg (kLucas_nonneg _ _)]
      congr 1
      omega
    · simp only [List.getElem_take, List.getElem_cons_succ, specWindow, List.getElem_ofFn]
      congr 2
      omega

private lemma iter_step_specWindow (k steps : ℕ) :
    Nat.iterate (fun w ↦ (w.sum :: w).take (k + 2)) steps (1 :: 2 :: List.replicate k 0) =
      specWindow (k + 2) (steps + 1) := by
  induction steps with
  | zero => simpa using (specWindow_one k).symm
  | succ s ih =>
    rw [Function.iterate_succ_apply', ih, step_specWindow (by omega)]

/-- Linear-time sliding-window evaluator for `kLucasNat k n`. -/
@[expose] def kLucasFast (k n : ℕ) : ℕ :=
  match k with
  | 0 => match n with | 0 => 2 | 1 => 1 | _ + 2 => 0
  | 1 => match n with | 0 => 2 | _ + 1 => 1
  | k' + 2 =>
    match n with
    | 0 => 2
    | 1 => 1
    | m + 2 =>
      (Nat.iterate (fun w ↦ (w.sum :: w).take (k' + 2)) (m + 1)
        (1 :: 2 :: List.replicate k' 0)).headD 0

/-- `kLucasFast k n` agrees identically with `kLucasNat k n` for all `k, n : ℕ`. -/
theorem kLucasFast_eq_kLucasNat (k n : ℕ) : kLucasFast k n = kLucasNat k n := by
  rcases k with _ | _ | k'
  · rcases n with _ | _ | m
    · exact (kLucasNat_zero 0).symm
    · exact (kLucasNat_one 0).symm
    · apply Nat.cast_injective (R := ℤ)
      rw [coe_kLucasNat, kLucas_of_two_le 0 (by omega)]
      simp [kLucasFast]
  · induction n with
    | zero => exact (kLucasNat_zero 1).symm
    | succ n ih =>
      rcases n with _ | m
      · exact (kLucasNat_one 1).symm
      · apply Nat.cast_injective (R := ℤ)
        rw [coe_kLucasNat, kLucas_of_two_le 1 (by omega)]
        have h1 : (((m + 2 : ℕ) : ℤ) - 1) = ((m + 1 : ℕ) : ℤ) := by omega
        simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, h1, ← coe_kLucasNat]
        rw [← ih]
        rfl
  · rcases n with _ | _ | m
    · exact (kLucasNat_zero (k' + 2)).symm
    · exact (kLucasNat_one (k' + 2)).symm
    · change (Nat.iterate (fun w ↦ (w.sum :: w).take (k' + 2)) (m + 1)
        (1 :: 2 :: List.replicate k' 0)).headD 0 = kLucasNat (k' + 2) (m + 2)
      rw [iter_step_specWindow, specWindow, kLucasNat]
      simp only [List.ofFn_succ, Fin.val_zero, Nat.cast_zero, sub_zero, List.headD_cons]

/-- Concrete evaluation: `L_2^{(k)} = 3` for all `k ≥ 2`. -/
theorem kLucasNat_two_eq_three {k : ℕ} (hk : 2 ≤ k) : kLucasNat k 2 = 3 :=
  kLucasNat_two hk

/-- Concrete evaluation: `L_5^{(2)} = 11`. -/
theorem kLucasNat_two_five_eq_eleven : kLucasNat 2 5 = 11 :=
  kLucasFast_eq_kLucasNat 2 5 ▸ (by decide : kLucasFast 2 5 = 11)

/-- Concrete evaluation: `L_6^{(4)} = 43`. -/
theorem kLucasNat_four_six_eq_fortyThree : kLucasNat 4 6 = 43 :=
  kLucasFast_eq_kLucasNat 4 6 ▸ (by decide : kLucasFast 4 6 = 43)

/-- `L_2^{(k)} = 3` is a Wagstaff prime for every `k ≥ 2`. -/
theorem isWagstaffPrime_kLucasNat_two {k : ℕ} (hk : 2 ≤ k) : IsWagstaffPrime (kLucasNat k 2) :=
  kLucasNat_two hk ▸ isWagstaffPrime_three

/-- `L_5^{(2)} = 11` is a Wagstaff prime. -/
theorem isWagstaffPrime_kLucasNat_two_five : IsWagstaffPrime (kLucasNat 2 5) :=
  kLucasNat_two_five_eq_eleven ▸ isWagstaffPrime_eleven

/-- `L_6^{(4)} = 43` is a Wagstaff prime. -/
theorem isWagstaffPrime_kLucasNat_four_six : IsWagstaffPrime (kLucasNat 4 6) :=
  kLucasNat_four_six_eq_fortyThree ▸ isWagstaffPrime_fortyThree

/-- When `2 ≤ n ≤ k`, the Diophantine equation `3 * L_n^{(k)} = 2 ^ p + 1` reduces to
`9 * 2 ^ (n - 2) = 2 ^ p + 1`. -/
theorem eq_nk_of_le_k {k n p : ℕ} (h2 : 2 ≤ n) (hnk : n ≤ k) :
    3 * kLucasNat k n = 2 ^ p + 1 ↔ 9 * 2 ^ (n - 2) = 2 ^ p + 1 := by
  rw [kLucasNat_eq_three_mul_two_pow h2 hnk]
  ring_nf

/-- Classification for `n ≤ k`: for `2 ≤ k`, `n ≤ k`, and an odd prime `p ≥ 3`,
`3 * L_n^{(k)} = 2 ^ p + 1` holds if and only if `n = 2` and `p = 3`. -/
theorem solution_of_le_k {k n p : ℕ} (hk : 2 ≤ k) (hnk : n ≤ k)
    (hp : Nat.Prime p) (hp3 : 3 ≤ p) :
    3 * kLucasNat k n = 2 ^ p + 1 ↔ n = 2 ∧ p = 3 := by
  constructor
  · intro h
    obtain ⟨d, rfl⟩ : ∃ d, p = d + 1 := ⟨p - 1, by omega⟩
    rcases n with _ | _ | _ | m
    · rw [kLucasNat_zero, pow_succ'] at h
      omega
    · rw [kLucasNat_one] at h
      have h8 : 8 ≤ 2 ^ (d + 1) :=
        le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) hp3)
      omega
    · rw [kLucasNat_two hk] at h
      have hpow : 2 ^ (d + 1) = 2 ^ 3 := by omega
      exact ⟨rfl, Nat.pow_right_injective (by decide : 1 < 2) hpow⟩
    · rw [eq_nk_of_le_k (by omega) hnk] at h
      have hidx : m + 3 - 2 = m + 1 := by omega
      rw [hidx, pow_succ', pow_succ'] at h
      omega
  · rintro ⟨rfl, rfl⟩
    rw [kLucasNat_two hk]
    norm_num

end Papers.arxiv_2602_20387
