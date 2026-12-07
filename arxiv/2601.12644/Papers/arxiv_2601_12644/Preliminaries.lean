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

public import PaperLib.Algebra.LinearRecurrence.Horadam
public import PaperLib.Data.Nat.Zeckendorf

/-!
# Preliminaries on `k`-Fibonacci and `k`-Lucas Numbers

This file formalizes Section 2 of `arXiv:2601.12644v2`, introducing the
`k`-Fibonacci sequence `kFib` and the `k`-Lucas sequence `kLucas` as specializations of
`LinearRecurrence.horadam`, bridging them to `LinearRecurrence.lucasU`, `LinearRecurrence.lucasV`,
`Nat.fib`, and `Nat.lucas`. It establishes the initial polynomial tables, OEIS value checks,
Falcon's linear and Simson relations, product identities, and the closed-form summation formulas
used for the Fibonacci--Lucas and `k`-Fibonacci--`k`-Lucas matrix families.

## Main declarations

* `Papers.arxiv_2601_12644.kFib`, `Papers.arxiv_2601_12644.kFib_cast_eq_horadam`,
  `Papers.arxiv_2601_12644.kFib_cast_eq_lucasU`, `Papers.arxiv_2601_12644.kFib_one_eq_fib`,
  `Papers.arxiv_2601_12644.kFib_pos`, `Papers.arxiv_2601_12644.kFib_two` ..
  `Papers.arxiv_2601_12644.kFib_eight`, `Papers.arxiv_2601_12644.kFib_oeis_examples`:
  the `k`-Fibonacci sequence, its identification with `horadam 0 1 k 1`, `lucasU k (-1)`, and
  `Nat.fib`, positivity, initial polynomial values, and OEIS checks.
* `Papers.arxiv_2601_12644.kLucas`, `Papers.arxiv_2601_12644.kLucas_cast_eq_horadam`,
  `Papers.arxiv_2601_12644.kLucas_cast_eq_lucasV`,
  `Papers.arxiv_2601_12644.kLucas_one_eq_lucas`, `Papers.arxiv_2601_12644.kLucas_pos`,
  `Papers.arxiv_2601_12644.kLucas_two` .. `Papers.arxiv_2601_12644.kLucas_seven`,
  `Papers.arxiv_2601_12644.kLucas_oeis_examples`:
  the `k`-Lucas sequence, its identification with `horadam 2 k k 1`, `lucasV k (-1)`, and
  `Nat.lucas`, positivity, initial polynomial values, and OEIS checks.
* `Papers.arxiv_2601_12644.kLucas_succ_eq_kFib_add`, `Papers.arxiv_2601_12644.kFib_simson`:
  Falcon's linear identity `L_{k, n + 1} = F_{k, n} + F_{k, n + 2}` and the Simson identity.
* `Papers.arxiv_2601_12644.kFib_mul_kLucas_sub_kFib_mul_kLucas`,
  `Papers.arxiv_2601_12644.kFib_two_mul_sub_one_mul_kLucas_two_mul_sub`,
  `Papers.arxiv_2601_12644.kFib_two_mul_sub_one_mul_kLucas_two_mul_eq`,
  `Papers.arxiv_2601_12644.fib_mul_lucas_sub_fib_mul_lucas`:
  the constant-difference identity `F_{k, 2n + 1} L_{k, 2n + 2} - F_{k, 2n + 2} L_{k, 2n + 1} = 2`
  and its classical `k = 1` specialization.
* `Papers.arxiv_2601_12644.sum_fib_mul_lucas_add_eq`,
  `Papers.arxiv_2601_12644.sum_fib_mul_lucas_add_eq_ring`:
  the classical partial-sum shift identity.
* `Papers.arxiv_2601_12644.kFib_two_mul_mul_kLucas_two_mul_sub_one`,
  `Papers.arxiv_2601_12644.kFib_two_mul_sub_one_mul_kLucas_two_mul`,
  `Papers.arxiv_2601_12644.kFib_add_four_add`:
  product-to-index-`4j - 1` identities and the step-`4` linear recurrence.
* `Papers.arxiv_2601_12644.mul_sum_kFib_mul_kLucas_add`,
  `Papers.arxiv_2601_12644.sum_kFib_mul_kLucas_eq`,
  `Papers.arxiv_2601_12644.sum_kFib_mul_kLucas_pos`,
  `Papers.arxiv_2601_12644.lucas_eq_fib_add_two_sub_fib_sub_two`,
  `Papers.arxiv_2601_12644.sum_kFib_one_mul_kLucas_eq`,
  `Papers.arxiv_2601_12644.sum_kFib_two_mul_sub_one_mul_kLucas_eq`:
  division-free and field-valued closed forms for the `k`-Fibonacci--`k`-Lucas product sums,
  positivity, and their `k = 1` and trace specializations.

## Source correspondence

* `main.tex` (Section 2):
  * Definition of `F_{k,n}`, Table `\label{tab1}`, and OEIS sequences (`kFib`,
    `kFib_one_eq_fib`, `kFib_two` .. `kFib_eight`, `kFib_oeis_examples`)
  * Definition of `L_{k,n}`, Table `\label{tab2}`, and OEIS sequences (`kLucas`,
    `kLucas_one_eq_lucas`, `kLucas_two` .. `kLucas_seven`, `kLucas_oeis_examples`)
  * Theorem `\label{restagen}` (`kFib_mul_kLucas_sub_kFib_mul_kLucas`,
    `kFib_two_mul_sub_one_mul_kLucas_two_mul_sub`,
    `kFib_two_mul_sub_one_mul_kLucas_two_mul_eq`)
  * Corollary `\label{aux1}` (`fib_mul_lucas_sub_fib_mul_lucas`)
  * Theorem `\label{aux2}` (`sum_fib_mul_lucas_add_eq`, `sum_fib_mul_lucas_add_eq_ring`)
  * Theorem `\label{sumgen}` (`mul_sum_kFib_mul_kLucas_add`, `sum_kFib_mul_kLucas_eq`)

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_12644

open LinearRecurrence

/-! ### `k`-Fibonacci sequence -/

/-- The `k`-Fibonacci sequence `F_{k, n}`, defined via `LinearRecurrence.horadam 0 1 k 1 n` so
that `F_{k, 0} = 0`, `F_{k, 1} = 1`, and `F_{k, n + 2} = k * F_{k, n + 1} + F_{k, n}`. -/
def kFib (k n : ℕ) : ℕ :=
  horadam 0 1 k 1 n

/-- Recursive unfolding equation for `kFib`. -/
theorem kFib_def (k n : ℕ) :
    kFib k n = match n with
      | 0 => 0
      | 1 => 1
      | n + 2 => k * kFib k (n + 1) + kFib k n := by
  cases n with
  | zero => rfl
  | succ n =>
    cases n with
    | zero => rfl
    | succ m =>
      change horadam 0 1 k 1 (m + 2) = k * horadam 0 1 k 1 (m + 1) + horadam 0 1 k 1 m
      rw [horadam_add_two, one_mul]

@[simp, grind =]
theorem kFib_zero (k : ℕ) : kFib k 0 = 0 := by
  rfl

@[simp, grind =]
theorem kFib_one (k : ℕ) : kFib k 1 = 1 := by
  rfl

@[simp, grind =]
theorem kFib_add_two (k n : ℕ) :
    kFib k (n + 2) = k * kFib k (n + 1) + kFib k n := by
  simp only [kFib, horadam_add_two, one_mul]

/-- Casting `kFib k n` into any semiring `R` yields `LinearRecurrence.horadam 0 1 (k : R) 1 n`. -/
theorem kFib_cast_eq_horadam {R : Type*} [Semiring R] (k n : ℕ) :
    (kFib k n : R) = horadam 0 1 (k : R) 1 n := by
  have h := horadam_map (Nat.castRingHom R) 0 1 k 1 n
  simpa [kFib] using h

/-- Casting `kFib k n` into any commutative ring `R` yields
`LinearRecurrence.lucasU (k : R) (-1) n`. -/
theorem kFib_cast_eq_lucasU {R : Type*} [CommRing R] (k n : ℕ) :
    (kFib k n : R) = lucasU (k : R) (-1) n := by
  rw [kFib_cast_eq_horadam, horadam_zero_one_eq_lucasU]

/-- At `k = 1`, the `k`-Fibonacci sequence coincides with `Nat.fib`. -/
@[simp]
theorem kFib_one_eq_fib (n : ℕ) : kFib 1 n = Nat.fib n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    rw [kFib_add_two, Nat.fib_add_two, ih0, ih1]
    ring

/-- For `k ≥ 1` and `n ≥ 1`, the `k`-Fibonacci number `kFib k n` is strictly positive. -/
theorem kFib_pos {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) : 0 < kFib k n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show m + 1 + 1 = m + 2 by omega, kFib_add_two]
    have hpos : 0 < kFib k (m + 1) := ih (by omega)
    nlinarith

/-- Explicit formula `F_{k, 2} = k`. -/
theorem kFib_two (k : ℕ) : kFib k 2 = k := by
  rw [kFib_add_two, kFib_one, kFib_zero]
  ring

/-- Explicit formula `F_{k, 3} = k ^ 2 + 1`. -/
theorem kFib_three (k : ℕ) : kFib k 3 = k ^ 2 + 1 := by
  rw [kFib_add_two, kFib_two, kFib_one]
  ring

/-- Explicit formula `F_{k, 4} = k ^ 3 + 2 * k`. -/
theorem kFib_four (k : ℕ) : kFib k 4 = k ^ 3 + 2 * k := by
  rw [kFib_add_two, kFib_three, kFib_two]
  ring

/-- Explicit formula `F_{k, 5} = k ^ 4 + 3 * k ^ 2 + 1`. -/
theorem kFib_five (k : ℕ) : kFib k 5 = k ^ 4 + 3 * k ^ 2 + 1 := by
  rw [kFib_add_two, kFib_four, kFib_three]
  ring

/-- Explicit formula `F_{k, 6} = k ^ 5 + 4 * k ^ 3 + 3 * k`. -/
theorem kFib_six (k : ℕ) : kFib k 6 = k ^ 5 + 4 * k ^ 3 + 3 * k := by
  rw [kFib_add_two, kFib_five, kFib_four]
  ring

/-- Explicit formula `F_{k, 7} = k ^ 6 + 5 * k ^ 4 + 6 * k ^ 2 + 1`. -/
theorem kFib_seven (k : ℕ) : kFib k 7 = k ^ 6 + 5 * k ^ 4 + 6 * k ^ 2 + 1 := by
  rw [kFib_add_two, kFib_six, kFib_five]
  ring

/-- Explicit formula `F_{k, 8} = k ^ 7 + 6 * k ^ 5 + 10 * k ^ 3 + 4 * k`. -/
theorem kFib_eight (k : ℕ) : kFib k 8 = k ^ 7 + 6 * k ^ 5 + 10 * k ^ 3 + 4 * k := by
  rw [kFib_add_two, kFib_seven, kFib_six]
  ring

/-- OEIS numerical checks for `kFib 1` (Fibonacci A000045), `kFib 2` (Pell A000129), and
`kFib 3` (A006190). -/
theorem kFib_oeis_examples :
    [0, 1, 2, 3, 4, 5, 6].map (kFib 1) = [0, 1, 1, 2, 3, 5, 8] ∧
      [0, 1, 2, 3, 4, 5].map (kFib 2) = [0, 1, 2, 5, 12, 29] ∧
      [0, 1, 2, 3, 4, 5].map (kFib 3) = [0, 1, 3, 10, 33, 109] := by
  simp only [List.map_cons, List.map_nil, kFib_zero, kFib_one, kFib_two, kFib_three, kFib_four,
    kFib_five, kFib_six]
  norm_num

/-! ### `k`-Lucas and classical Lucas sequences -/

/-- The `k`-Lucas sequence `L_{k, n}`, defined via `LinearRecurrence.horadam 2 k k 1 n` so that
`L_{k, 0} = 2`, `L_{k, 1} = k`, and `L_{k, n + 2} = k * L_{k, n + 1} + L_{k, n}`. -/
def kLucas (k n : ℕ) : ℕ :=
  horadam 2 k k 1 n

/-- Recursive unfolding equation for `kLucas`. -/
theorem kLucas_def (k n : ℕ) :
    kLucas k n = match n with
      | 0 => 2
      | 1 => k
      | n + 2 => k * kLucas k (n + 1) + kLucas k n := by
  cases n with
  | zero => rfl
  | succ n =>
    cases n with
    | zero => rfl
    | succ m =>
      change horadam 2 k k 1 (m + 2) = k * horadam 2 k k 1 (m + 1) + horadam 2 k k 1 m
      rw [horadam_add_two, one_mul]

@[simp, grind =]
theorem kLucas_zero (k : ℕ) : kLucas k 0 = 2 := by
  rfl

@[simp, grind =]
theorem kLucas_one (k : ℕ) : kLucas k 1 = k := by
  rfl

@[simp, grind =]
theorem kLucas_add_two (k n : ℕ) :
    kLucas k (n + 2) = k * kLucas k (n + 1) + kLucas k n := by
  simp only [kLucas, horadam_add_two, one_mul]

/-- Casting `kLucas k n` into any semiring `R` yields
`LinearRecurrence.horadam 2 (k : R) (k : R) 1 n`. -/
theorem kLucas_cast_eq_horadam {R : Type*} [Semiring R] (k n : ℕ) :
    (kLucas k n : R) = horadam 2 (k : R) (k : R) 1 n := by
  have h := horadam_map (Nat.castRingHom R) 2 k k 1 n
  simpa [kLucas] using h

/-- Casting `kLucas k n` into any commutative ring `R` yields
`LinearRecurrence.lucasV (k : R) (-1) n`. -/
theorem kLucas_cast_eq_lucasV {R : Type*} [CommRing R] (k n : ℕ) :
    (kLucas k n : R) = lucasV (k : R) (-1) n := by
  rw [kLucas_cast_eq_horadam, horadam_two_eq_lucasV]

/-- At `k = 1`, the `k`-Lucas sequence coincides with `Nat.lucas`. -/
@[simp]
theorem kLucas_one_eq_lucas (n : ℕ) : kLucas 1 n = Nat.lucas n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    rw [kLucas_add_two, Nat.lucas_add_two, ih0, ih1, one_mul, add_comm]

/-- Explicit formula `L_{k, 2} = k ^ 2 + 2`. -/
theorem kLucas_two (k : ℕ) : kLucas k 2 = k ^ 2 + 2 := by
  rw [kLucas_add_two, kLucas_one, kLucas_zero]
  ring

/-- Explicit formula `L_{k, 3} = k ^ 3 + 3 * k`. -/
theorem kLucas_three (k : ℕ) : kLucas k 3 = k ^ 3 + 3 * k := by
  rw [kLucas_add_two, kLucas_two, kLucas_one]
  ring

/-- Explicit formula `L_{k, 4} = k ^ 4 + 4 * k ^ 2 + 2`. -/
theorem kLucas_four (k : ℕ) : kLucas k 4 = k ^ 4 + 4 * k ^ 2 + 2 := by
  rw [kLucas_add_two, kLucas_three, kLucas_two]
  ring

/-- Explicit formula `L_{k, 5} = k ^ 5 + 5 * k ^ 3 + 5 * k`. -/
theorem kLucas_five (k : ℕ) : kLucas k 5 = k ^ 5 + 5 * k ^ 3 + 5 * k := by
  rw [kLucas_add_two, kLucas_four, kLucas_three]
  ring

/-- Explicit formula `L_{k, 6} = k ^ 6 + 6 * k ^ 4 + 9 * k ^ 2 + 2`. -/
theorem kLucas_six (k : ℕ) : kLucas k 6 = k ^ 6 + 6 * k ^ 4 + 9 * k ^ 2 + 2 := by
  rw [kLucas_add_two, kLucas_five, kLucas_four]
  ring

/-- Explicit formula `L_{k, 7} = k ^ 7 + 7 * k ^ 5 + 14 * k ^ 3 + 7 * k`. -/
theorem kLucas_seven (k : ℕ) : kLucas k 7 = k ^ 7 + 7 * k ^ 5 + 14 * k ^ 3 + 7 * k := by
  rw [kLucas_add_two, kLucas_six, kLucas_five]
  ring

/-- OEIS numerical checks for `kLucas 1 = Nat.lucas` (Lucas A000032), `kLucas 2` (Pell--Lucas
A002203), and `kLucas 3` (A006497). -/
theorem kLucas_oeis_examples :
    [0, 1, 2, 3, 4, 5, 6, 7].map (kLucas 1) = [2, 1, 3, 4, 7, 11, 18, 29] ∧
      [0, 1, 2, 3, 4, 5, 6, 7].map (kLucas 2) = [2, 2, 6, 14, 34, 82, 198, 478] ∧
      [0, 1, 2, 3, 4, 5, 6, 7].map (kLucas 3) = [2, 3, 11, 36, 119, 393, 1298, 4287] := by
  simp only [List.map_cons, List.map_nil, kLucas_zero, kLucas_one, kLucas_two, kLucas_three,
    kLucas_four, kLucas_five, kLucas_six, kLucas_seven]
  norm_num

/-- For `k ≥ 1` and every `n : ℕ`, the `k`-Lucas number `kLucas k n` is strictly positive. -/
theorem kLucas_pos {k : ℕ} (hk : 1 ≤ k) (n : ℕ) : 0 < kLucas k n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [kLucas_one]
    omega
  | more n ih0 ih1 =>
    rw [kLucas_add_two]
    nlinarith

/-- For `k ≥ 1`, `2 < L_{k, 4}`. -/
theorem two_lt_kLucas_four {k : ℕ} (hk : 1 ≤ k) : 2 < kLucas k 4 := by
  rw [kLucas_four]
  have hk2 : 1 ≤ k ^ 2 := by nlinarith
  have hk4 : 1 ≤ k ^ 4 := by nlinarith
  omega

/-- Explicit formula `L_{k, 4} - 2 = k ^ 4 + 4 * k ^ 2` in `ℕ`. -/
theorem kLucas_four_sub_two_eq (k : ℕ) : kLucas k 4 - 2 = k ^ 4 + 4 * k ^ 2 := by
  rw [kLucas_four]
  omega

private lemma fib_five_cast (R : Type*) [Semiring R] : (Nat.fib 5 : R) = 5 := by
  have h : Nat.fib 5 = 5 := by
    rw [← kFib_one_eq_fib, kFib_five]
    norm_num
  rw [h]
  norm_num

private lemma lucas_four_cast (R : Type*) [Semiring R] : (Nat.lucas 4 : R) = 7 := by
  have h : Nat.lucas 4 = 7 := by
    rw [← kLucas_one_eq_lucas, kLucas_four]
    norm_num
  rw [h]
  norm_num

/-! ### Fundamental identities and difference laws -/

/-- For all `k, n : ℕ`, `L_{k, n + 1} = F_{k, n} + F_{k, n + 2}`. -/
theorem kLucas_succ_eq_kFib_add (k n : ℕ) :
    kLucas k (n + 1) = kFib k n + kFib k (n + 2) := by
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [kLucas_one, kFib_zero, kFib_two, zero_add]
  | one =>
    rw [kLucas_two, kFib_one, kFib_three]
    ring
  | more n ih0 ih1 =>
    have hL : kLucas k (n + 2 + 1) = k * kLucas k (n + 1 + 1) + kLucas k (n + 1) :=
      kLucas_add_two k (n + 1)
    have hF : kFib k (n + 2 + 2) = k * kFib k (n + 1 + 2) + kFib k (n + 2) :=
      kFib_add_two k (n + 2)
    rw [hL, ih0, ih1, hF, kFib_add_two k n]
    ring

/-- **Simson identity for `k`-Fibonacci numbers.** Over any commutative ring `R`,
`F_{k, n} * F_{k, n + 2} - F_{k, n + 1} ^ 2 = (-1) ^ (n + 1)`. -/
theorem kFib_simson {R : Type*} [CommRing R] (k n : ℕ) :
    (kFib k n : R) * (kFib k (n + 2) : R) - (kFib k (n + 1) : R) ^ 2 = (-1 : R) ^ (n + 1) := by
  have h := lucasU_sq_sub_mul (k : R) (-1) n
  rw [← kFib_cast_eq_lucasU, ← kFib_cast_eq_lucasU, ← kFib_cast_eq_lucasU] at h
  calc
    (kFib k n : R) * (kFib k (n + 2) : R) - (kFib k (n + 1) : R) ^ 2
      = -((kFib k (n + 1) : R) ^ 2 - (kFib k (n + 2) : R) * (kFib k n : R)) := by ring
    _ = -((-1 : R) ^ n) := by rw [h]
    _ = (-1 : R) ^ (n + 1) := by rw [pow_succ]; ring

/-- Over any commutative ring `R`, for all `k, n : ℕ`,
`F_{k, 2n + 1} * L_{k, 2n + 2} - F_{k, 2n + 2} * L_{k, 2n + 1} = 2`. -/
theorem kFib_mul_kLucas_sub_kFib_mul_kLucas {R : Type*} [CommRing R] (k n : ℕ) :
    (kFib k (2 * n + 1) : R) * (kLucas k (2 * n + 2) : R) -
      (kFib k (2 * n + 2) : R) * (kLucas k (2 * n + 1) : R) = 2 := by
  have hL2 : (kLucas k (2 * n + 2) : R) = (kFib k (2 * n + 1) : R) + (kFib k (2 * n + 3) : R) := by
    have h := congrArg (Nat.cast (R := R)) (kLucas_succ_eq_kFib_add k (2 * n + 1))
    simpa [Nat.cast_add] using h
  have hL1 : (kLucas k (2 * n + 1) : R) = (kFib k (2 * n) : R) + (kFib k (2 * n + 2) : R) := by
    have h := congrArg (Nat.cast (R := R)) (kLucas_succ_eq_kFib_add k (2 * n))
    simpa [Nat.cast_add] using h
  have hS1 := kFib_simson (R := R) k (2 * n + 1)
  have hS0 := kFib_simson (R := R) k (2 * n)
  have heven : (-1 : R) ^ (2 * n + 2) = 1 := by
    rw [show 2 * n + 2 = 2 * (n + 1) by omega, pow_mul]
    norm_num
  have hodd : (-1 : R) ^ (2 * n + 1) = -1 := by
    rw [pow_succ, pow_mul]
    norm_num
  calc
    (kFib k (2 * n + 1) : R) * (kLucas k (2 * n + 2) : R) -
        (kFib k (2 * n + 2) : R) * (kLucas k (2 * n + 1) : R)
      = ((kFib k (2 * n + 1) : R) * (kFib k (2 * n + 3) : R) - (kFib k (2 * n + 2) : R) ^ 2) -
          ((kFib k (2 * n) : R) * (kFib k (2 * n + 2) : R) - (kFib k (2 * n + 1) : R) ^ 2) := by
        rw [hL2, hL1]
        ring
    _ = (-1 : R) ^ (2 * n + 2) - (-1 : R) ^ (2 * n + 1) := by
        rw [show 2 * n + 1 + 2 = 2 * n + 3 by omega,
          show 2 * n + 1 + 1 = 2 * n + 2 by omega] at hS1
        rw [hS1, hS0]
    _ = 2 := by
        rw [heven, hodd]
        ring

/-- Shifted constant-difference identity over a commutative ring `R`: for `1 ≤ j`,
`F_{k, 2j - 1} * L_{k, 2j} - F_{k, 2j} * L_{k, 2j - 1} = 2`. -/
theorem kFib_two_mul_sub_one_mul_kLucas_two_mul_sub {R : Type*} [CommRing R] (k : ℕ) {j : ℕ}
    (hj : 1 ≤ j) :
    (kFib k (2 * j - 1) : R) * (kLucas k (2 * j) : R) -
      (kFib k (2 * j) : R) * (kLucas k (2 * j - 1) : R) = 2 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hj
  simpa [show 2 * (n + 1) - 1 = 2 * n + 1 by omega, show 2 * (n + 1) = 2 * n + 2 by omega] using
    kFib_mul_kLucas_sub_kFib_mul_kLucas (R := R) k n

/-- Natural-number form of the shifted constant-difference identity: for `1 ≤ j`,
`F_{k, 2j - 1} * L_{k, 2j} = F_{k, 2j} * L_{k, 2j - 1} + 2`. -/
theorem kFib_two_mul_sub_one_mul_kLucas_two_mul_eq (k : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    kFib k (2 * j - 1) * kLucas k (2 * j) = kFib k (2 * j) * kLucas k (2 * j - 1) + 2 := by
  have h := kFib_two_mul_sub_one_mul_kLucas_two_mul_sub (R := ℤ) k hj
  omega

/-- Classical `k = 1` specialization of the constant-difference identity: over any commutative
ring `R`, `F_{2n + 1} * L_{2n + 2} - F_{2n + 2} * L_{2n + 1} = 2`. -/
theorem fib_mul_lucas_sub_fib_mul_lucas {R : Type*} [CommRing R] (n : ℕ) :
    (Nat.fib (2 * n + 1) : R) * (Nat.lucas (2 * n + 2) : R) -
      (Nat.fib (2 * n + 2) : R) * (Nat.lucas (2 * n + 1) : R) = 2 := by
  have h := kFib_mul_kLucas_sub_kFib_mul_kLucas (R := R) 1 n
  simpa only [kFib_one_eq_fib, kLucas_one_eq_lucas] using h

/-- Partial-sum shift identity in `ℕ` for Fibonacci--Lucas products: for `1 ≤ n`,
`(∑ i ∈ Icc 1 (n - 1), F_{2i} L_{2i - 1}) + F_{2n - 1} L_{2n}
  = 2 + ∑ i ∈ Icc 1 n, F_{2i} L_{2i - 1}`. -/
theorem sum_fib_mul_lucas_add_eq {n : ℕ} (hn : 1 ≤ n) :
    (∑ i ∈ Finset.Icc 1 (n - 1), Nat.fib (2 * i) * Nat.lucas (2 * i - 1)) +
        Nat.fib (2 * n - 1) * Nat.lucas (2 * n) =
      2 + ∑ i ∈ Finset.Icc 1 n, Nat.fib (2 * i) * Nat.lucas (2 * i - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel, Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
  have hdiff : Nat.fib (2 * (m + 1) - 1) * Nat.lucas (2 * (m + 1)) =
      Nat.fib (2 * (m + 1)) * Nat.lucas (2 * (m + 1) - 1) + 2 := by
    simpa using kFib_two_mul_sub_one_mul_kLucas_two_mul_eq 1 (by omega : 1 ≤ m + 1)
  omega

/-- Ring-cast form of `sum_fib_mul_lucas_add_eq` over any commutative ring `R`. -/
theorem sum_fib_mul_lucas_add_eq_ring {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    (∑ i ∈ Finset.Icc 1 (n - 1), (Nat.fib (2 * i) : R) * (Nat.lucas (2 * i - 1) : R)) +
        (Nat.fib (2 * n - 1) : R) * (Nat.lucas (2 * n) : R) =
      2 + ∑ i ∈ Finset.Icc 1 n, (Nat.fib (2 * i) : R) * (Nat.lucas (2 * i - 1) : R) := by
  have h := congrArg (Nat.cast (R := R)) (sum_fib_mul_lucas_add_eq hn)
  simpa [Nat.cast_sum, Nat.cast_mul] using h

/-! ### Product and step-`4` identities -/

/-- For all `k : ℕ` and `1 ≤ j`, `F_{k, 2j} * L_{k, 2j - 1} + 1 = F_{k, 4j - 1}`. -/
theorem kFib_two_mul_mul_kLucas_two_mul_sub_one (k : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    kFib k (2 * j) * kLucas k (2 * j - 1) + 1 = kFib k (4 * j - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
  have hidx1 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
  have hidx2 : 2 * (m + 1) = 2 * m + 2 := by omega
  have hidx4 : 4 * (m + 1) - 1 = (2 * m + 1) + (2 * m + 1) + 1 := by omega
  rw [hidx1, hidx2, hidx4]
  have hadd := lucasU_add_one (k : ℤ) (-1) (2 * m + 1) (2 * m + 1)
  rw [← kFib_cast_eq_lucasU, ← kFib_cast_eq_lucasU, ← kFib_cast_eq_lucasU] at hadd
  have hL : (kLucas k (2 * m + 1) : ℤ) = (kFib k (2 * m) : ℤ) + (kFib k (2 * m + 2) : ℤ) := by
    exact_mod_cast kLucas_succ_eq_kFib_add k (2 * m)
  have hS := kFib_simson (R := ℤ) k (2 * m)
  have hodd : (-1 : ℤ) ^ (2 * m + 1) = -1 := by
    rw [pow_succ, pow_mul]
    norm_num
  rw [hodd] at hS
  zify
  rw [hL, hadd]
  linarith

/-- For all `k : ℕ` and `1 ≤ j`, `F_{k, 2j - 1} * L_{k, 2j} = F_{k, 4j - 1} + 1`. -/
theorem kFib_two_mul_sub_one_mul_kLucas_two_mul (k : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    kFib k (2 * j - 1) * kLucas k (2 * j) = kFib k (4 * j - 1) + 1 := by
  have h1 := kFib_two_mul_sub_one_mul_kLucas_two_mul_eq k hj
  have h2 := kFib_two_mul_mul_kLucas_two_mul_sub_one k hj
  omega

/-- Step-`4` linear recurrence for `kFib`: for all `k, n : ℕ`,
`F_{k, n + 8} + F_{k, n} = L_{k, 4} * F_{k, n + 4}`. -/
theorem kFib_add_four_add (k n : ℕ) :
    kFib k (n + 8) + kFib k n = kLucas k 4 * kFib k (n + 4) := by
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [zero_add, zero_add, kFib_eight, kFib_zero, kLucas_four, kFib_four]
    ring
  | one =>
    rw [show 1 + 8 = 7 + 2 by omega, kFib_add_two, kFib_eight, kFib_seven, kFib_one,
      kLucas_four, kFib_five]
    ring
  | more n ih0 ih1 =>
    have h1 : n + 2 + 8 = (n + 8) + 2 := by omega
    have h2 : n + 2 + 4 = (n + 4) + 2 := by omega
    rw [h1, h2, kFib_add_two, kFib_add_two k n, kFib_add_two k (n + 4)]
    have h3 : n + 8 + 1 = n + 1 + 8 := by omega
    have h4 : n + 4 + 1 = n + 1 + 4 := by omega
    rw [h3, h4]
    calc
      k * kFib k (n + 1 + 8) + kFib k (n + 8) + (k * kFib k (n + 1) + kFib k n)
        = k * (kFib k (n + 1 + 8) + kFib k (n + 1)) + (kFib k (n + 8) + kFib k n) := by ring
      _ = k * (kLucas k 4 * kFib k (n + 1 + 4)) + kLucas k 4 * kFib k (n + 4) := by rw [ih0, ih1]
      _ = kLucas k 4 * (k * kFib k (n + 1 + 4) + kFib k (n + 4)) := by ring

/-! ### Closed-form summation formulas -/

/-- Division-free form of the `k`-Fibonacci--`k`-Lucas product summation identity over any
commutative ring `R`: for `1 ≤ n`,
`(L_{k, 4} - 2) * (∑ j ∈ Icc 1 n, F_{k, 2j} L_{k, 2j - 1} + 1 + n)
  = F_{k, 4n + 3} - F_{k, 4n - 1} + F_{k, 5} - 1`. -/
theorem mul_sum_kFib_mul_kLucas_add {R : Type*} [CommRing R] (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ((kLucas k 4 : R) - 2) *
        ((∑ j ∈ Finset.Icc 1 n, ((kFib k (2 * j) * kLucas k (2 * j - 1) : ℕ) : R)) +
          1 + (n : R)) =
      (kFib k (4 * n + 3) : R) - (kFib k (4 * n - 1) : R) + (kFib k 5 : R) - 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction m with
  | zero =>
    simp only [zero_add, Finset.Icc_self, Finset.sum_singleton, mul_one, Nat.cast_one]
    have hL4 : (kLucas k 4 : R) = (k : R) ^ 4 + 4 * (k : R) ^ 2 + 2 := by
      simpa using congrArg (Nat.cast (R := R)) (kLucas_four k)
    have hL1 : (kLucas k 1 : R) = (k : R) := by
      simp
    have hF2 : (kFib k 2 : R) = (k : R) := by
      rw [kFib_two]
    have hF3 : (kFib k 3 : R) = (k : R) ^ 2 + 1 := by
      simpa using congrArg (Nat.cast (R := R)) (kFib_three k)
    have hF5 : (kFib k 5 : R) = (k : R) ^ 4 + 3 * (k : R) ^ 2 + 1 := by
      simpa using congrArg (Nat.cast (R := R)) (kFib_five k)
    have hF7 : (kFib k 7 : R) = (k : R) ^ 6 + 5 * (k : R) ^ 4 + 6 * (k : R) ^ 2 + 1 := by
      simpa using congrArg (Nat.cast (R := R)) (kFib_seven k)
    simp only [Nat.cast_mul]
    rw [hL4, hL1, hF2, hF3, hF5, hF7]
    ring
  | succ m ih =>
    have hm : 1 ≤ m + 1 := by omega
    have hih := ih hm
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1 + 1)]
    have hprod : ((kFib k (2 * (m + 1 + 1)) * kLucas k (2 * (m + 1 + 1) - 1) : ℕ) : R) + 1 =
        (kFib k (4 * (m + 1) + 3) : R) := by
      have h := kFib_two_mul_mul_kLucas_two_mul_sub_one k (by omega : 1 ≤ m + 1 + 1)
      rw [show 4 * (m + 1 + 1) - 1 = 4 * (m + 1) + 3 by omega] at h
      simpa [Nat.cast_add, Nat.cast_one] using congrArg (Nat.cast (R := R)) h
    have hstep : (kFib k (4 * (m + 1 + 1) + 3) : R) + (kFib k (4 * (m + 1) - 1) : R) =
        (kLucas k 4 : R) * (kFib k (4 * (m + 1) + 3) : R) := by
      have h := kFib_add_four_add k (4 * (m + 1) - 1)
      rw [show 4 * (m + 1) - 1 + 8 = 4 * (m + 1 + 1) + 3 by omega,
        show 4 * (m + 1) - 1 + 4 = 4 * (m + 1) + 3 by omega] at h
      simpa [Nat.cast_add, Nat.cast_mul] using congrArg (Nat.cast (R := R)) h
    have hsub : 4 * (m + 1 + 1) - 1 = 4 * (m + 1) + 3 := by omega
    rw [hsub]
    calc
      ((kLucas k 4 : R) - 2) *
          ((∑ j ∈ Finset.Icc 1 (m + 1),
              ((kFib k (2 * j) * kLucas k (2 * j - 1) : ℕ) : R)) +
            ((kFib k (2 * (m + 1 + 1)) * kLucas k (2 * (m + 1 + 1) - 1) : ℕ) : R) +
            1 + ((m + 1 + 1 : ℕ) : R))
        = ((kLucas k 4 : R) - 2) *
            ((∑ j ∈ Finset.Icc 1 (m + 1),
                ((kFib k (2 * j) * kLucas k (2 * j - 1) : ℕ) : R)) +
              1 + ((m + 1 : ℕ) : R)) +
          ((kLucas k 4 : R) - 2) *
            (((kFib k (2 * (m + 1 + 1)) * kLucas k (2 * (m + 1 + 1) - 1) : ℕ) : R) + 1) := by
          push_cast
          ring
      _ = ((kFib k (4 * (m + 1) + 3) : R) - (kFib k (4 * (m + 1) - 1) : R) +
            (kFib k 5 : R) - 1) +
          ((kLucas k 4 : R) - 2) * (kFib k (4 * (m + 1) + 3) : R) := by
          rw [hih, hprod]
      _ = (kLucas k 4 : R) * (kFib k (4 * (m + 1) + 3) : R) -
            (kFib k (4 * (m + 1) - 1) : R) - (kFib k (4 * (m + 1) + 3) : R) +
            (kFib k 5 : R) - 1 := by
          ring
      _ = ((kFib k (4 * (m + 1 + 1) + 3) : R) + (kFib k (4 * (m + 1) - 1) : R)) -
            (kFib k (4 * (m + 1) - 1) : R) - (kFib k (4 * (m + 1) + 3) : R) +
            (kFib k 5 : R) - 1 := by
          rw [← hstep]
      _ = (kFib k (4 * (m + 1 + 1) + 3) : R) - (kFib k (4 * (m + 1) + 3) : R) +
            (kFib k 5 : R) - 1 := by
          ring

/-- Closed-form summation identity over a characteristic-zero field `K`: for `k ≥ 1` and `n ≥ 1`,
`∑ j ∈ Icc 1 n, F_{k, 2j} L_{k, 2j - 1}
  = (F_{k, 4n + 3} - F_{k, 4n - 1} + F_{k, 5} - 1) / (L_{k, 4} - 2) - 1 - n`. -/
theorem sum_kFib_mul_kLucas_eq {K : Type*} [Field K] [CharZero K] {k n : ℕ} (hk : 1 ≤ k)
    (hn : 1 ≤ n) :
    (∑ j ∈ Finset.Icc 1 n, ((kFib k (2 * j) * kLucas k (2 * j - 1) : ℕ) : K)) =
      ((kFib k (4 * n + 3) : K) - (kFib k (4 * n - 1) : K) + (kFib k 5 : K) - 1) /
        ((kLucas k 4 : K) - 2) - 1 - (n : K) := by
  have hden : (kLucas k 4 : K) - 2 ≠ 0 := by
    have hgt : 2 < kLucas k 4 := two_lt_kLucas_four hk
    exact sub_ne_zero.mpr (by exact_mod_cast hgt.ne')
  have hmul := mul_sum_kFib_mul_kLucas_add (R := K) k hn
  have hdiv :
      (∑ j ∈ Finset.Icc 1 n, ((kFib k (2 * j) * kLucas k (2 * j - 1) : ℕ) : K)) + 1 + (n : K) =
        ((kFib k (4 * n + 3) : K) - (kFib k (4 * n - 1) : K) + (kFib k 5 : K) - 1) /
          ((kLucas k 4 : K) - 2) := by
    rw [eq_div_iff hden, mul_comm]
    exact hmul
  rw [← hdiv]
  ring

/-- For `k ≥ 1` and `n ≥ 1`, the sum `∑ j ∈ Icc 1 n, F_{k, 2j} * L_{k, 2j - 1}` is strictly
positive. -/
theorem sum_kFib_mul_kLucas_pos {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    0 < ∑ j ∈ Finset.Icc 1 n, kFib k (2 * j) * kLucas k (2 * j - 1) := by
  refine Finset.sum_pos (fun j hj ↦ ?_) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  exact Nat.mul_pos (kFib_pos hk (by omega)) (kLucas_pos hk (2 * j - 1))

/-- Classical identity linking `Nat.lucas` to step-`4` Fibonacci differences over any commutative
ring `R`: for `2 ≤ m`, `L_m = F_{m + 2} - F_{m - 2}`. -/
theorem lucas_eq_fib_add_two_sub_fib_sub_two {R : Type*} [CommRing R] {m : ℕ} (hm : 2 ≤ m) :
    (Nat.lucas m : R) = (Nat.fib (m + 2) : R) - (Nat.fib (m - 2) : R) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hnat : Nat.lucas (r + 2) + Nat.fib r = Nat.fib (r + 4) := by
    have hL : Nat.lucas (r + 2) = Nat.fib (r + 1) + Nat.fib (r + 3) := by
      simpa [show r + 1 + 2 = r + 3 by omega] using Nat.lucas_succ_eq_fib_add_fib_add_two (r + 1)
    have hF4 : Nat.fib (r + 4) = Nat.fib (r + 2) + Nat.fib (r + 3) := by
      simpa [show r + 2 + 2 = r + 4 by omega] using Nat.fib_add_two (n := r + 2)
    have hF2 : Nat.fib (r + 2) = Nat.fib r + Nat.fib (r + 1) :=
      Nat.fib_add_two (n := r)
    omega
  have hcast : (Nat.lucas (r + 2) : R) + (Nat.fib r : R) = (Nat.fib (r + 4) : R) := by
    simpa [Nat.cast_add] using congrArg (Nat.cast (R := R)) hnat
  rw [Nat.add_sub_cancel, show r + 2 + 2 = r + 4 by omega, ← hcast]
  ring

/-- Classical `k = 1` specialization of the product summation formula over a characteristic-zero
field `K`: for `n ≥ 1`,
`∑ j ∈ Icc 1 n, F_{2j} L_{2j - 1} = (F_{4n + 3} - F_{4n - 1} + 4) / 5 - 1 - n`. -/
theorem sum_kFib_one_mul_kLucas_eq {K : Type*} [Field K] [CharZero K] {n : ℕ} (hn : 1 ≤ n) :
    (∑ j ∈ Finset.Icc 1 n, ((Nat.fib (2 * j) * Nat.lucas (2 * j - 1) : ℕ) : K)) =
      ((Nat.fib (4 * n + 3) : K) - (Nat.fib (4 * n - 1) : K) + 4) / 5 - 1 - (n : K) := by
  have h := sum_kFib_mul_kLucas_eq (K := K) (k := 1) (n := n) le_rfl hn
  simp only [kFib_one_eq_fib, kLucas_one_eq_lucas] at h
  rw [fib_five_cast, lucas_four_cast] at h
  rw [h]
  ring

/-- Trace-sum formula for general `k ≥ 1` and `n ≥ 1` over a characteristic-zero field `K`:
`∑ j ∈ Icc 1 n, F_{k, 2j - 1} L_{k, 2j}
  = (F_{k, 4n + 3} - F_{k, 4n - 1} + F_{k, 5} - 1) / (L_{k, 4} - 2) + n - 1`. -/
theorem sum_kFib_two_mul_sub_one_mul_kLucas_eq {K : Type*} [Field K] [CharZero K] {k n : ℕ}
    (hk : 1 ≤ k) (hn : 1 ≤ n) :
    (∑ j ∈ Finset.Icc 1 n, ((kFib k (2 * j - 1) * kLucas k (2 * j) : ℕ) : K)) =
      ((kFib k (4 * n + 3) : K) - (kFib k (4 * n - 1) : K) + (kFib k 5 : K) - 1) /
        ((kLucas k 4 : K) - 2) + (n : K) - 1 := by
  have hsum :
      (∑ j ∈ Finset.Icc 1 n, ((kFib k (2 * j - 1) * kLucas k (2 * j) : ℕ) : K)) =
        (∑ j ∈ Finset.Icc 1 n, ((kFib k (2 * j) * kLucas k (2 * j - 1) : ℕ) : K)) +
          2 * (n : K) := by
    have hcongr :
        (∑ j ∈ Finset.Icc 1 n, ((kFib k (2 * j - 1) * kLucas k (2 * j) : ℕ) : K)) =
          ∑ j ∈ Finset.Icc 1 n, (((kFib k (2 * j) * kLucas k (2 * j - 1) : ℕ) : K) + 2) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      exact_mod_cast kFib_two_mul_sub_one_mul_kLucas_two_mul_eq k hj1
    rw [hcongr, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
      show n + 1 - 1 = n by omega, nsmul_eq_mul]
    ring
  rw [hsum, sum_kFib_mul_kLucas_eq hk hn]
  ring

end Papers.arxiv_2601_12644
