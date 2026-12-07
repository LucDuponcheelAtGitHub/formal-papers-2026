module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Pedro Fernando Fernández Espinosa, Maritza Liliana Arciniegas Torres, and Camilo Andrés Acevedo
Cadena, "On Some Properties of Matrices with Entries Defined by Products of k-Fibonacci and
k-Lucas Numbers", arXiv:2601.12644 (v2), https://arxiv.org/abs/2601.12644. Original paper
copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2601_12644.Generic

/-!
# Source Discrepancies, Counterexamples, and Repaired Statements (`arXiv:2601.12644v2`)

This module formalizes compiling counterexamples on `batailleMatrix` and `fibLucasMatrix`
(plus the sharp repaired identities) for the four statement and proof-display discrepancies in
`main.tex` (`arXiv:2601.12644v2`):

1. **Trace proof running index (Section 3.2, proof of Theorem 3.3, line 577)**:
   line 577 writes `∑_{i=1}^n F_{4n - 1} + n · F_1` with fixed `4n - 1` rather than the running
   index `4i - 1`. At `n = 2`, `(batailleMatrix ℚ 2).trace = 17` while the literal RHS evaluates
   to `28`. The repaired identity is proved in `batailleMatrix_trace_eq_sum_fib_four_mul_sub_one`.
2. **Omitted grouping parentheses in Lemma 3.5 (Section 3.3, line 604)**:
   line 604 writes `-(2 - λ)^(n - 1) * (λ - ∑_{i=1}^{n-1} F_{2i} L_{2i - 1} + F_{2n - 1} L_{2n})`
   without parentheses grouping the subtracted sum and `F_{2n - 1} L_{2n}`. At `n = 2`, `λ = 0`,
   `(batailleMatrix ℚ 2 - 0 • 1).det = 30` while the literal RHS evaluates to `-26`. The
   repaired identity is `batailleMatrix_det_sub_smul` in `Generic.lean`.
3. **Upper summation limit in the proof of Theorem 3.6 (Section 3.3, lines 825, 837)**:
   lines 825 and 837 write `λ₂ = ∑_{i=1}^n F_{2i} L_{2i - 1} + F_{2n - 1} L_{2n}` with upper limit
   `n` instead of `n - 1`. At `n = 2`, `batailleEigenvalue₂ ℚ 2 = 15` while the literal sum
   evaluates to `27`. The repaired identity is `batailleEigenvalue₂_eq_sum_pred_add`.
4. **Omitted `+` operator in Theorem 4.9 (Section 4.4, line 1203)**:
   line 1203 writes `2^m I_n ((λ₂^m - 2^m) / (λ₂ - 2)) · 1 v^T` without `+` between `2^m I_n`
   and the rank-one term. At `k = 1, n = 2, m = 1`, `(fibLucasMatrix ℚ 1 2 ^ 1) 0 0 = 3` while
   the literal matrix product has `(0, 0)`-entry `2`. The repaired formulas are
   `fibLucasMatrix_pow` (`General.lean`) and `batailleMatrix_pow` (`Generic.lean`).

## Main declarations

* `Papers.arxiv_2601_12644.batailleMatrix_trace_literal_eval`,
  `Papers.arxiv_2601_12644.not_forall_batailleMatrix_trace_literal`,
  `Papers.arxiv_2601_12644.batailleMatrix_trace_eq_sum_fib_four_mul_sub_one`
* `Papers.arxiv_2601_12644.batailleMatrix_det_sub_smul_literal_eval`,
  `Papers.arxiv_2601_12644.not_forall_batailleMatrix_det_sub_smul_literal`
* `Papers.arxiv_2601_12644.batailleEigenvalue₂_literal_sum_top_n_eval`,
  `Papers.arxiv_2601_12644.not_forall_batailleEigenvalue₂_literal_sum_top_n`,
  `Papers.arxiv_2601_12644.batailleEigenvalue₂_eq_sum_pred_add`
* `Papers.arxiv_2601_12644.fibLucasMatrix_pow_literal_eval`,
  `Papers.arxiv_2601_12644.not_forall_fibLucasMatrix_pow_literal`

## Source correspondence

* `main.tex` (`arXiv:2601.12644v2`), lines 577, 604, 825, 837,
  and 1203; paired with `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2601_12644

private lemma errata_fib_vals :
    Nat.fib 1 = 1 ∧ Nat.fib 2 = 1 ∧ Nat.fib 3 = 2 ∧ Nat.fib 4 = 3 ∧ Nat.fib 7 = 13 := by
  have f0 : Nat.fib 0 = 0 := Nat.fib_zero
  have f1 : Nat.fib 1 = 1 := Nat.fib_one
  have f2 : Nat.fib 2 = 1 := Nat.fib_two
  have f3 : Nat.fib 3 = 2 := by rw [Nat.fib_add_two, f1, f2]
  have f4 : Nat.fib 4 = 3 := by rw [Nat.fib_add_two, f2, f3]
  have f5 : Nat.fib 5 = 5 := by rw [Nat.fib_add_two, f3, f4]
  have f6 : Nat.fib 6 = 8 := by rw [Nat.fib_add_two, f4, f5]
  have f7 : Nat.fib 7 = 13 := by rw [Nat.fib_add_two, f5, f6]
  exact ⟨f1, f2, f3, f4, f7⟩

private lemma errata_lucas_vals :
    Nat.lucas 1 = 1 ∧ Nat.lucas 2 = 3 ∧ Nat.lucas 3 = 4 ∧ Nat.lucas 4 = 7 := by
  have l1 : Nat.lucas 1 = 1 := Nat.lucas_one
  have l2 : Nat.lucas 2 = 3 := Nat.lucas_two
  have l3 : Nat.lucas 3 = 4 := by rw [Nat.lucas_add_two, l1, l2]
  have l4 : Nat.lucas 4 = 7 := by rw [Nat.lucas_add_two, l2, l3]
  exact ⟨l1, l2, l3, l4⟩

/-! ### 1. Trace Proof Index at Line 577 (Theorem 3.3) -/

/-- At `n = 2`, `(batailleMatrix ℚ 2).trace = 17`, whereas the literal display
`∑ i ∈ Icc 1 2, F_{4 * 2 - 1} + 2 * F_1` from `main.tex:577` evaluates to `28`. -/
theorem batailleMatrix_trace_literal_eval :
    (batailleMatrix ℚ 2).trace = 17 ∧
      (∑ _i ∈ Finset.Icc 1 2, (Nat.fib (4 * 2 - 1) : ℚ) + (2 : ℚ) * (Nat.fib 1 : ℚ)) = 28 := by
  have ⟨hf1, _, _, _, hf7⟩ := errata_fib_vals
  refine ⟨batailleMatrix_trace_examples.2.1, ?_⟩
  have hcard : (Finset.Icc 1 2).card = 2 := by decide
  rw [Finset.sum_const, hcard, nsmul_eq_mul]
  norm_num [hf1, hf7]

/-- Disproof of the literal display at `main.tex:577` with fixed `4n - 1` inside the sum. -/
theorem not_forall_batailleMatrix_trace_literal :
    ¬ ∀ n : ℕ, 1 ≤ n →
        (batailleMatrix ℚ n).trace =
          ∑ _i ∈ Finset.Icc 1 n, (Nat.fib (4 * n - 1) : ℚ) + (n : ℚ) * (Nat.fib 1 : ℚ) := by
  intro h
  have h2 := h 2 (by omega)
  have ⟨hl, hr⟩ := batailleMatrix_trace_literal_eval
  norm_num at h2 hr
  rw [hl, hr] at h2
  norm_num at h2

/-- Repaired trace identity corresponding to `main.tex:577`: for all `n : ℕ` over any commutative
semiring `R`, `Tr(A_n) = ∑ i ∈ Icc 1 n, F_{4i - 1} + n * F_1`. -/
theorem batailleMatrix_trace_eq_sum_fib_four_mul_sub_one (R : Type*) [CommSemiring R] (n : ℕ) :
    (batailleMatrix R n).trace =
      ∑ i ∈ Finset.Icc 1 n, (Nat.fib (4 * i - 1) : R) + (n : R) * (Nat.fib 1 : R) := by
  rw [batailleMatrix_trace_eq_sum]
  have hcongr :
      ∑ j ∈ Finset.Icc 1 n, ((Nat.fib (2 * j - 1) * Nat.lucas (2 * j) : ℕ) : R) =
        ∑ j ∈ Finset.Icc 1 n, ((Nat.fib (4 * j - 1) : R) + 1) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hid := kFib_two_mul_sub_one_mul_kLucas_two_mul 1 hj1
    simp only [kFib_one_eq_fib, kLucas_one_eq_lucas] at hid
    simpa only [Nat.cast_add, Nat.cast_one] using congrArg (Nat.cast (R := R)) hid
  rw [hcongr, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
    show n + 1 - 1 = n by omega, nsmul_eq_mul, mul_one, Nat.fib_one, Nat.cast_one, mul_one]

/-! ### 2. Omitted Grouping Parentheses in Lemma 3.5 (Line 604) -/

/-- At `n = 2` and `lam = 0`, `det(A_2 - 0 * I_2) = 30`, whereas the unparenthesized literal
formula from `main.tex:604` evaluates to `-26`. -/
theorem batailleMatrix_det_sub_smul_literal_eval :
    (batailleMatrix ℚ 2 - (0 : ℚ) • (1 : Matrix (Fin 2) (Fin 2) ℚ)).det = 30 ∧
      -(2 - (0 : ℚ)) ^ (2 - 1) *
        ((0 : ℚ) -
          ∑ i ∈ Finset.Icc 1 (2 - 1), (Nat.fib (2 * i) : ℚ) * (Nat.lucas (2 * i - 1) : ℚ) +
          (Nat.fib (2 * 2 - 1) : ℚ) * (Nat.lucas (2 * 2) : ℚ)) = -26 := by
  have ⟨hf1, hf2, hf3, _, _⟩ := errata_fib_vals
  have ⟨hl1, _, _, hl4⟩ := errata_lucas_vals
  refine ⟨?_, ?_⟩
  · rw [zero_smul, sub_zero]
    exact batailleMatrix_det_examples.2.1
  · simp only [Finset.Icc_self, Finset.sum_singleton]
    norm_num [hf2, hl1, hf3, hl4]

/-- Disproof of the unparenthesized literal formula in Lemma 3.5 (`main.tex:604`)
even when restricted to `n ≥ 2`. The repaired statement is `batailleMatrix_det_sub_smul`. -/
theorem not_forall_batailleMatrix_det_sub_smul_literal :
    ¬ ∀ n : ℕ, 2 ≤ n → ∀ lam : ℚ,
        (batailleMatrix ℚ n - lam • (1 : Matrix (Fin n) (Fin n) ℚ)).det =
          -(2 - lam) ^ (n - 1) *
            (lam -
              ∑ i ∈ Finset.Icc 1 (n - 1), (Nat.fib (2 * i) : ℚ) * (Nat.lucas (2 * i - 1) : ℚ) +
              (Nat.fib (2 * n - 1) : ℚ) * (Nat.lucas (2 * n) : ℚ)) := by
  intro h
  have h2 := h 2 le_rfl 0
  have ⟨hl, hr⟩ := batailleMatrix_det_sub_smul_literal_eval
  rw [hl, hr] at h2
  norm_num at h2

/-! ### 3. Summation Upper Limit in the Proof of Theorem 3.6 (Lines 825, 837) -/

/-- At `n = 2`, `batailleEigenvalue₂ ℚ 2 = 15`, whereas the literal expression with upper limit `n`
in `main.tex:825, 837` evaluates to `27`. -/
theorem batailleEigenvalue₂_literal_sum_top_n_eval :
    batailleEigenvalue₂ ℚ 2 = 15 ∧
      (∑ i ∈ Finset.Icc 1 2, (Nat.fib (2 * i) : ℚ) * (Nat.lucas (2 * i - 1) : ℚ) +
        (Nat.fib (2 * 2 - 1) : ℚ) * (Nat.lucas (2 * 2) : ℚ)) = 27 := by
  have ⟨_, hf2, hf3, hf4, _⟩ := errata_fib_vals
  have ⟨hl1, _, hl3, hl4⟩ := errata_lucas_vals
  refine ⟨batailleEigenvalue₂_examples.2.1, ?_⟩
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  rw [hIcc, Finset.sum_pair (by decide)]
  norm_num [hf2, hl1, hf4, hl3, hf3, hl4]

/-- Disproof of the literal upper summation limit `n` in `main.tex:825, 837`. -/
theorem not_forall_batailleEigenvalue₂_literal_sum_top_n :
    ¬ ∀ n : ℕ, 2 ≤ n →
        batailleEigenvalue₂ ℚ n =
          ∑ i ∈ Finset.Icc 1 n, (Nat.fib (2 * i) : ℚ) * (Nat.lucas (2 * i - 1) : ℚ) +
            (Nat.fib (2 * n - 1) : ℚ) * (Nat.lucas (2 * n) : ℚ) := by
  intro h
  have h2 := h 2 le_rfl
  have ⟨hl, hr⟩ := batailleEigenvalue₂_literal_sum_top_n_eval
  rw [hl, hr] at h2
  norm_num at h2

/-- Repaired expression for `batailleEigenvalue₂` over any characteristic-zero field `K` and
`n ≥ 1`, using the upper summation limit `n - 1`:
`λ₂ = ∑_{i=1}^{n-1} F_{2i} L_{2i - 1} + F_{2n - 1} L_{2n}`. -/
theorem batailleEigenvalue₂_eq_sum_pred_add {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (hn : 1 ≤ n) :
    batailleEigenvalue₂ K n =
      (∑ i ∈ Finset.Icc 1 (n - 1), (Nat.fib (2 * i) : K) * (Nat.lucas (2 * i - 1) : K)) +
        (Nat.fib (2 * n - 1) : K) * (Nat.lucas (2 * n) : K) := by
  rw [batailleEigenvalue₂_eq_fibLucasEigenvalue₂,
    ← two_add_dotProduct_ones_fibLucasOffVec_eq le_rfl hn, dotProduct_ones_fibLucasOffVec]
  simp only [kFib_one_eq_fib, kLucas_one_eq_lucas, Nat.cast_mul]
  exact (sum_fib_mul_lucas_add_eq_ring (R := K) hn).symm

/-! ### 4. Omitted `+` Operator in Theorem 4.9 (Section 4.4, Line 1203) -/

/-- At `k = 1, n = 2, m = 1`, `(fibLucasMatrix ℚ 1 2 ^ 1) 0 0 = 3`, whereas the literal
multiplicative expression from `main.tex:1203` has `(0, 0)`-entry `2`. -/
theorem fibLucasMatrix_pow_literal_eval :
    (fibLucasMatrix ℚ 1 2 ^ 1) 0 0 = 3 ∧
      (((2 : ℚ) ^ 1 • (1 : Matrix (Fin 2) (Fin 2) ℚ)) *
          (((fibLucasEigenvalue₂ ℚ 1 2 ^ 1 - (2 : ℚ) ^ 1) /
            (fibLucasEigenvalue₂ ℚ 1 2 - 2)) • fibLucasRankOne ℚ 1 2)) 0 0 = 2 := by
  have ⟨hf1, hf2, _, _, _⟩ := errata_fib_vals
  have ⟨hl1, hl2, _, _⟩ := errata_lucas_vals
  have hlam : fibLucasEigenvalue₂ ℚ 1 2 = 15 := by
    rw [← batailleEigenvalue₂_eq_fibLucasEigenvalue₂]
    exact batailleEigenvalue₂_examples.2.1
  refine ⟨?_, ?_⟩
  · rw [pow_one, fibLucasMatrix_apply, fibLucasMatrixNat_apply]
    simp only [↓reduceIte, Fin.val_zero, zero_add, Nat.mul_one, show 2 - 1 = 1 by rfl,
      kFib_one_eq_fib, kLucas_one_eq_lucas, Nat.cast_mul]
    norm_num [hf1, hl2]
  · rw [hlam]
    have hfrac : (((15 : ℚ) ^ 1 - (2 : ℚ) ^ 1) / ((15 : ℚ) - 2)) = 1 := by norm_num
    rw [hfrac, one_smul, pow_one, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply,
      fibLucasRankOne_apply, fibLucasOffVec_apply, fibLucasOffVecNat_apply]
    simp only [Fin.val_zero, zero_add, Nat.mul_one, show 2 - 1 = 1 by rfl, kFib_one_eq_fib,
      kLucas_one_eq_lucas, Nat.cast_mul, smul_eq_mul]
    norm_num [hf2, hl1]

/-- Disproof of the literal multiplicative formula at `main.tex:1203` even for `k ≥ 1`, `n ≥ 2`,
and `m ≥ 1`. The repaired additive statements are `fibLucasMatrix_pow` and `batailleMatrix_pow`. -/
theorem not_forall_fibLucasMatrix_pow_literal :
    ¬ ∀ k n m : ℕ, 1 ≤ k → 2 ≤ n → 1 ≤ m →
        fibLucasMatrix ℚ k n ^ m =
          ((2 : ℚ) ^ m • (1 : Matrix (Fin n) (Fin n) ℚ)) *
            (((fibLucasEigenvalue₂ ℚ k n ^ m - (2 : ℚ) ^ m) /
              (fibLucasEigenvalue₂ ℚ k n - 2)) • fibLucasRankOne ℚ k n) := by
  intro h
  have h121 := h 1 2 1 le_rfl (by omega) le_rfl
  have hentry := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ ↦ M 0 0) h121
  have ⟨hl, hr⟩ := fibLucasMatrix_pow_literal_eval
  rw [hl, hr] at hentry
  norm_num at hentry

end Papers.arxiv_2601_12644
