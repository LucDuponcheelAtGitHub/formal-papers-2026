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

public import Mathlib.Data.Rat.Cast.Defs
public import Papers.arxiv_2602_20387.KLucas

import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Papers.arxiv_2602_20387.SmallKReduction

/-!
# Main Result: Wagstaff Primes in the $k$-Lucas Number Sequence

This module establishes Theorem 1.1 of Herbert Batte, "On Wagstaff primes in
the $k$-Lucas number sequence" (`arXiv:2602.20387v1`).

## Main declarations

- `theorem_1_1`: for `k ≥ 2`, `n : ℕ`, and prime `p ≥ 3`,
  `3 * kLucasNat k n = 2 ^ p + 1` holds if and only if
  `(n = 5 ∧ k = 2 ∧ p = 5) ∨ (n = 6 ∧ k = 4 ∧ p = 7) ∨ (n = 2 ∧ p = 3)`.
- `theorem_1_1_rat`: equivalent rational formulation matching Eq. (1.1) verbatim,
  `(kLucasNat k n : ℚ) = ((2 : ℚ) ^ p + 1) / 3`.
- `theorem_1_1_int`: equivalent integer formulation on the two-sided sequence `kLucas k (n : ℤ)`.
- `theorem_1_1_wagstaffPrime`: for `k ≥ 2` and `n : ℕ`, `IsWagstaffPrime (kLucasNat k n)` holds
  if and only if `(n = 5 ∧ k = 2) ∨ (n = 6 ∧ k = 4) ∨ n = 2`.
- `wagstaff_primes_in_kLucas`: the only Wagstaff primes appearing as $k$-generalized Lucas
  numbers `kLucasNat k n` (with `k ≥ 2`) are `3`, `11`, and `43`.

## Source correspondence

- `Wagstaff_k-Lucas_numbers.tex` (Section 1.2, Theorem 1.1; Section 1.1, Eq. (1.1)):
  `theorem_1_1`, `theorem_1_1_rat`, `theorem_1_1_int`,
  `theorem_1_1_wagstaffPrime`, `wagstaff_primes_in_kLucas`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2602_20387

/-- Cleared-denominator classification of Wagstaff primes in $k$-generalized Lucas sequences:
for `n : ℕ`, `k ≥ 2`, and prime `p ≥ 3`, the Diophantine equation `3 * L_n^{(k)} = 2 ^ p + 1`
holds if and only if `(n, k, p) ∈ {(5, 2, 5), (6, 4, 7)} ∪ {(2, k, 3) : k ≥ 2}`. -/
theorem theorem_1_1 {n k p : ℕ} (hk : 2 ≤ k) (hp : Nat.Prime p) (hp3 : 3 ≤ p) :
    3 * kLucasNat k n = 2 ^ p + 1 ↔
      (n = 5 ∧ k = 2 ∧ p = 5) ∨ (n = 6 ∧ k = 4 ∧ p = 7) ∨ (n = 2 ∧ p = 3) := by
  constructor
  · intro hsol
    by_cases hnk : n ≤ k
    · obtain ⟨hn2, hp_eq⟩ := (solution_of_le_k hk hnk hp hp3).mp hsol
      exact Or.inr (Or.inr ⟨hn2, hp_eq⟩)
    · rcases solutions_of_gt_k hk (by omega) hp hp3 hsol with h525 | h647
      · exact Or.inl h525
      · exact Or.inr (Or.inl h647)
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rw [kLucasNat_two_five_eq_eleven]; rfl
    · rw [kLucasNat_four_six_eq_fortyThree]; rfl
    · rw [kLucasNat_two_eq_three hk]; rfl

/-- Rational classification of Wagstaff primes in $k$-generalized Lucas sequences: for `n : ℕ`,
`k ≥ 2`, and prime `p ≥ 3`, `(L_n^{(k)} : ℚ) = (2 ^ p + 1) / 3` holds if and only if
`(n, k, p) ∈ {(5, 2, 5), (6, 4, 7)} ∪ {(2, k, 3) : k ≥ 2}`. -/
theorem theorem_1_1_rat {n k p : ℕ} (hk : 2 ≤ k) (hp : Nat.Prime p) (hp3 : 3 ≤ p) :
    (kLucasNat k n : ℚ) = ((2 : ℚ) ^ p + 1) / 3 ↔
      (n = 5 ∧ k = 2 ∧ p = 5) ∨ (n = 6 ∧ k = 4 ∧ p = 7) ∨ (n = 2 ∧ p = 3) := by
  have hiff : (kLucasNat k n : ℚ) = ((2 : ℚ) ^ p + 1) / 3 ↔ 3 * kLucasNat k n = 2 ^ p + 1 := by
    constructor
    · intro h
      have hq : (3 : ℚ) * (kLucasNat k n : ℚ) = (2 : ℚ) ^ p + 1 := by linarith
      exact_mod_cast hq
    · intro h
      have hq : (3 : ℚ) * (kLucasNat k n : ℚ) = (2 : ℚ) ^ p + 1 := by exact_mod_cast h
      linarith
  exact hiff.trans (theorem_1_1 hk hp hp3)

/-- Two-sided integer formulation of the Diophantine classification on `kLucas k (n : ℤ)` for
`n ≥ 0`, `k ≥ 2`, and prime `p ≥ 3`. -/
theorem theorem_1_1_int {n k p : ℕ} (hk : 2 ≤ k) (hp : Nat.Prime p) (hp3 : 3 ≤ p) :
    3 * kLucas k (n : ℤ) = (2 : ℤ) ^ p + 1 ↔
      (n = 5 ∧ k = 2 ∧ p = 5) ∨ (n = 6 ∧ k = 4 ∧ p = 7) ∨ (n = 2 ∧ p = 3) := by
  rw [← coe_kLucasNat]
  have hiff : (3 : ℤ) * (kLucasNat k n : ℤ) = (2 : ℤ) ^ p + 1 ↔
      3 * kLucasNat k n = 2 ^ p + 1 := by
    constructor <;> intro h <;> exact_mod_cast h
  exact hiff.trans (theorem_1_1 hk hp hp3)

/-- Index classification of Wagstaff primes in the $k$-generalized Lucas sequences: for `k ≥ 2`
and `n : ℕ`, `L_n^{(k)}` is a Wagstaff prime if and only if `(n, k) = (5, 2)`, `(n, k) = (6, 4)`,
or `n = 2`. -/
theorem theorem_1_1_wagstaffPrime {n k : ℕ} (hk : 2 ≤ k) :
    IsWagstaffPrime (kLucasNat k n) ↔ (n = 5 ∧ k = 2) ∨ (n = 6 ∧ k = 4) ∨ n = 2 := by
  constructor
  · rintro ⟨_, p, hp, hp_odd, hsol⟩
    have hp3 : 3 ≤ p := by
      have hp2 : 2 ≤ p := hp.two_le
      rcases Nat.eq_or_lt_of_le hp2 with rfl | hgt
      · exact absurd hp_odd (by decide)
      · omega
    rcases (theorem_1_1 hk hp hp3).mp hsol with ⟨hn, hk2, _⟩ | ⟨hn, hk4, _⟩ | ⟨hn, _⟩
    · exact Or.inl ⟨hn, hk2⟩
    · exact Or.inr (Or.inl ⟨hn, hk4⟩)
    · exact Or.inr (Or.inr hn)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | rfl)
    · exact isWagstaffPrime_kLucasNat_two_five
    · exact isWagstaffPrime_kLucasNat_four_six
    · exact isWagstaffPrime_kLucasNat_two hk

/-- Value classification of Wagstaff primes in $k$-generalized Lucas sequences: the only
Wagstaff primes occurring in any sequence `(L_n^{(k)})_{n \ge 0}` with `k ≥ 2` are `3`, `11`,
and `43`. -/
theorem wagstaff_primes_in_kLucas (W : ℕ) :
    (∃ k n : ℕ, 2 ≤ k ∧ kLucasNat k n = W ∧ IsWagstaffPrime W) ↔
      W = 3 ∨ W = 11 ∨ W = 43 := by
  constructor
  · rintro ⟨k, n, hk, rfl, hW⟩
    rcases (theorem_1_1_wagstaffPrime hk).mp hW with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | rfl
    · exact Or.inr (Or.inl kLucasNat_two_five_eq_eleven)
    · exact Or.inr (Or.inr kLucasNat_four_six_eq_fortyThree)
    · exact Or.inl (kLucasNat_two_eq_three hk)
  · rintro (rfl | rfl | rfl)
    · exact ⟨2, 2, le_rfl, kLucasNat_two_eq_three le_rfl, isWagstaffPrime_three⟩
    · exact ⟨2, 5, le_rfl, kLucasNat_two_five_eq_eleven, isWagstaffPrime_eleven⟩
    · exact ⟨4, 6, by decide, kLucasNat_four_six_eq_fortyThree, isWagstaffPrime_fortyThree⟩

end Papers.arxiv_2602_20387
