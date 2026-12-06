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

public import Papers.arxiv_2602_20387.KLucas

import Papers.arxiv_2602_20387.GrowthAndBinet
import Papers.arxiv_2602_20387.LogCert
import Papers.arxiv_2602_20387.MatveevBound
import Papers.arxiv_2602_20387.SmallKCertsHigh
import Papers.arxiv_2602_20387.SmallKCertsLow

/-!
# Small-$k$ Baker–Davenport Reduction and Exhaustive Finite Search (`n > k`)

This module completes the `n > k` case of Section 3.2 of Herbert Batte, "On Wagstaff primes in
the $k$-Lucas number sequence" (`arXiv:2602.20387v1`).

For `k ≥ 87`, `no_solution_of_ge_87` (from `MatveevBound.lean`) already eliminates all solutions
with `n > k`. For `2 ≤ k ≤ 86`, Lemma 3.1 gives `n - 1 ≤ 10 ^ 25`, and applying the certified
Baker–Davenport reduction certificates from `SmallKCertsLow` and `SmallKCertsHigh` reduces:
- `10 ≤ k ≤ 86` to `n ≤ 100`, where `10 * n + 14 ≤ 1014 ≤ 2 ^ k` triggers
  `no_solution_of_ten_le_k_and_small_n`;
- `2 ≤ k ≤ 9` first to `n ≤ 140` (for `k ≤ 3`) or `n ≤ 100` (for `4 ≤ k ≤ 9`), and in a second
  reduction round to `n ≤ 25`.

A kernel-verified exhaustive search using the verified linear-time recurrence evaluator
`kLucasFast` over `2 ≤ k ≤ 9`, `k < n ≤ 25`, and `3 ≤ p ≤ 26` then proves that the only
solutions with `n > k` are `(n, k, p) = (5, 2, 5)` and `(6, 4, 7)`.

## Main declarations

- `no_solution_of_ten_le_k_le_86`: eliminates all solutions with `10 ≤ k ≤ 86` and `k < n`.
- `index_le_25_of_le_nine`: reduces every solution with `2 ≤ k ≤ 9` and `k < n` to `n ≤ 25`.
- `solutions_of_le_nine_and_le_25`: kernel-verified exhaustive check for `2 ≤ k ≤ 9`,
  `k < n ≤ 25`.
- `solutions_of_gt_k`: complete classification of all solutions to `3 * kLucasNat k n = 2 ^ p + 1`
  with `2 ≤ k`, `k < n`, and prime `p ≥ 3`.

## Source correspondence

- `Wagstaff_k-Lucas_numbers.tex` (Section 3.2.3, small-$k$
  reduction and finite search): `no_solution_of_ten_le_k_le_86`, `index_le_25_of_le_nine`,
  `solutions_of_le_nine_and_le_25`, `solutions_of_gt_k`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2602_20387

/-- Eliminates all integer solutions to `3 * L_n^{(k)} = 2 ^ p + 1` with `10 ≤ k ≤ 86`, `k < n`,
and prime `p ≥ 3`, combining the Matveev upper bound, Round-1 Baker–Davenport reduction to
`n ≤ 100`, and the `2 ^ k`-proximity contradiction `no_solution_of_ten_le_k_and_small_n`. -/
theorem no_solution_of_ten_le_k_le_86 {k n p : ℕ} (hk10 : 10 ≤ k) (hk86 : k ≤ 86) (hnk : k < n)
    (hp : Nat.Prime p) (hp3 : 3 ≤ p) (hsol : 3 * kLucasNat k n = 2 ^ p + 1) : False := by
  have hk2 : 2 ≤ k := by omega
  have hn5 : 5 ≤ n := by omega
  have hnM : n - 1 ≤ 10 ^ 25 :=
    index_sub_one_le_ten_pow_twentyFive_of_le_86 hk2 hk86 hnk hp hp3 hsol
  have hlin := abs_linearForm_div_log_two_lt hk2 hn5 hp3 hsol
  have hn100 : n ≤ 100 := by
    by_cases hk44 : k ≤ 44
    · obtain ⟨c, hcert, hck, hcM, hcN⟩ := exists_round1Cert_low hk2 hk44
      have hk3 : ¬ k ≤ 3 := by omega
      simp only [hk3, ↓reduceIte] at hcN
      have hbd := baker_davenport_of_verifySmallKCert c hcert
        (by omega : n - 1 ≤ c.M) (by rwa [hck])
      omega
    · obtain ⟨c, hcert, hck, hcM, hcN⟩ := exists_round1Cert_high (by omega) hk86
      have hbd := baker_davenport_of_verifySmallKCert c hcert
        (by omega : n - 1 ≤ c.M) (by rwa [hck])
      omega
  have h2pow : 1024 ≤ 2 ^ k :=
    le_trans (by decide : 1024 ≤ 2 ^ 10) (Nat.pow_le_pow_right (by decide) hk10)
  exact no_solution_of_ten_le_k_and_small_n hk10 hnk hsol (by omega)

/-- Two-round Baker–Davenport reduction for `2 ≤ k ≤ 9`: any solution to
`3 * L_n^{(k)} = 2 ^ p + 1` with `k < n` and prime `p ≥ 3` satisfies `n ≤ 25`. -/
theorem index_le_25_of_le_nine {k n p : ℕ} (hk2 : 2 ≤ k) (hk9 : k ≤ 9) (hnk : k < n)
    (hp : Nat.Prime p) (hp3 : 3 ≤ p) (hsol : 3 * kLucasNat k n = 2 ^ p + 1) :
    n ≤ 25 := by
  by_cases hn5 : 5 ≤ n
  · have hnM1 : n - 1 ≤ 10 ^ 25 :=
      index_sub_one_le_ten_pow_twentyFive_of_le_86 hk2 (by omega) hnk hp hp3 hsol
    have hlin := abs_linearForm_div_log_two_lt hk2 hn5 hp3 hsol
    obtain ⟨c1, hcert1, hc1k, hc1M, hc1N⟩ := exists_round1Cert_low hk2 (by omega)
    have hn_r1 : n ≤ (if k ≤ 3 then 140 else 100) := by
      have hbd1 := baker_davenport_of_verifySmallKCert c1 hcert1
        (by omega : n - 1 ≤ c1.M) (by rwa [hc1k])
      omega
    obtain ⟨c2, hcert2, hc2k, hc2M, hc2N⟩ := exists_round2Cert hk2 hk9
    have hbd2 := baker_davenport_of_verifySmallKCert c2 hcert2
      (by omega : n - 1 ≤ c2.M) (by rwa [hc2k])
    omega
  · omega

private def checkSmallRange : Bool :=
  (List.range' 2 8).all fun k ↦
    (List.range' (k + 1) (25 - k)).all fun n ↦
      (List.range' 3 24).all fun p ↦
        !(3 * kLucasFast k n == 2 ^ p + 1) ||
          (n == 5 && k == 2 && p == 5) ||
          (n == 6 && k == 4 && p == 7)

private lemma checkSmallRange_eq_true : checkSmallRange = true := by
  decide +kernel

/-- Exhaustive finite search for `2 ≤ k ≤ 9`, `k < n ≤ 25`, and prime `p ≥ 3`: the only
solutions to `3 * L_n^{(k)} = 2 ^ p + 1` in this box are `(5, 2, 5)` and `(6, 4, 7)`. -/
theorem solutions_of_le_nine_and_le_25 {k n p : ℕ} (hk2 : 2 ≤ k) (hk9 : k ≤ 9) (hnk : k < n)
    (hn25 : n ≤ 25) (hp3 : 3 ≤ p) (hsol : 3 * kLucasNat k n = 2 ^ p + 1) :
    (n = 5 ∧ k = 2 ∧ p = 5) ∨ (n = 6 ∧ k = 4 ∧ p = 7) := by
  have hp_lt : p < n + 2 := prime_lt_add_two_of_k_lt hk2 hnk hsol
  have hfast : 3 * kLucasFast k n = 2 ^ p + 1 := by
    rw [kLucasFast_eq_kLucasNat]; exact hsol
  have hk_mem : k ∈ List.range' 2 8 := by
    rw [List.mem_range']; exact ⟨k - 2, by omega, by omega⟩
  have hn_mem : n ∈ List.range' (k + 1) (25 - k) := by
    rw [List.mem_range']; exact ⟨n - (k + 1), by omega, by omega⟩
  have hp_mem : p ∈ List.range' 3 24 := by
    rw [List.mem_range']; exact ⟨p - 3, by omega, by omega⟩
  have h1 := List.all_eq_true.mp checkSmallRange_eq_true k hk_mem
  have h2 := List.all_eq_true.mp h1 n hn_mem
  have h3 := List.all_eq_true.mp h2 p hp_mem
  simp only [Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, Bool.and_eq_true,
    beq_iff_eq] at h3
  rcases h3 with (hne | h525) | h647
  · exact absurd hfast hne
  · exact Or.inl ⟨h525.1.1, h525.1.2, h525.2⟩
  · exact Or.inr ⟨h647.1.1, h647.1.2, h647.2⟩

/-- Complete classification for the case `n > k`: for `k ≥ 2`, `k < n`, and prime `p ≥ 3`,
`3 * L_n^{(k)} = 2 ^ p + 1` holds only for `(n, k, p) ∈ {(5, 2, 5), (6, 4, 7)}`. -/
theorem solutions_of_gt_k {k n p : ℕ} (hk : 2 ≤ k) (hnk : k < n) (hp : Nat.Prime p)
    (hp3 : 3 ≤ p) (hsol : 3 * kLucasNat k n = 2 ^ p + 1) :
    (n = 5 ∧ k = 2 ∧ p = 5) ∨ (n = 6 ∧ k = 4 ∧ p = 7) := by
  by_cases hk86 : k ≤ 86
  · by_cases hk9 : k ≤ 9
    · have hn25 := index_le_25_of_le_nine hk hk9 hnk hp hp3 hsol
      exact solutions_of_le_nine_and_le_25 hk hk9 hnk hn25 hp3 hsol
    · exact False.elim (no_solution_of_ten_le_k_le_86 (by omega) hk86 hnk hp hp3 hsol)
  · exact False.elim (no_solution_of_ge_87 (by omega) hnk hp hp3 hsol)

end Papers.arxiv_2602_20387
