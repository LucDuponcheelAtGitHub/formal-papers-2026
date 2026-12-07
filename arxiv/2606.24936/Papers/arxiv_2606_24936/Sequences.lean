module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammet Karagöz, Nihal Özgür, "A
   Matrix-Based Polyalphabetic Algorithm for Information Encoding and Decoding Using Number
   Sequences", arXiv:2606.24936 (v1), https://arxiv.org/abs/2606.24936v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.FibonacciPolynomial.Lucas
public import PaperLib.NumberTheory.LucasLehmer.LucasNumber
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import PaperLib.NumberTheory.FibonacciPolynomial.JacobsthalIdentities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Fibonacci, Lucas, Leonardo, and Jacobsthal Sequences and the Leonardo Q-Matrix

This module formalizes the four integer sequences of Section 1 of Karagöz and Özgür
(`arXiv:2606.24936v1`), reusing `Nat.fib` from Mathlib and `Nat.lucas`, `Nat.jacobsthal` from
`PaperLib`, defining the Leonardo sequence `leonardo` (OEIS A001595), and establishing their linear
relations, closed forms, Cassini identity, and the $3 \times 3$ Leonardo $Q$-matrix power and
invertibility formulas.

## Main declarations

- `Papers.arxiv_2606_24936.leonardo`: the Leonardo sequence $\mathcal{L}_0 = 1$,
  $\mathcal{L}_1 = 1$, $\mathcal{L}_{k+2} = \mathcal{L}_{k+1} + \mathcal{L}_k + 1$.
- `Papers.arxiv_2606_24936.jacobsthal_lt_jacobsthal_iff`: strict monotonicity equivalence for
  `Nat.jacobsthal` on indices $m, n \ge 2$.
- `Papers.arxiv_2606_24936.leonardo_eq_two_mul_fib_succ_sub_one`: the linear bridge
  $\mathcal{L}_n = 2 F_{n+1} - 1$.
- `Papers.arxiv_2606_24936.five_mul_leonardo_add_five_eq`,
  `Papers.arxiv_2606_24936.two_mul_lucas_eq_leonardo`: linear bridges between Leonardo and Lucas
  numbers.
- `Papers.arxiv_2606_24936.leonardo_cassini`: the Leonardo Cassini identity
  $\mathcal{L}_n^2 - \mathcal{L}_{n-1}\mathcal{L}_{n+1} =
  \mathcal{L}_{n-1} - \mathcal{L}_{n-2} + 4(-1)^n$ for $n \ge 2$.
- `Papers.arxiv_2606_24936.leonardoQ`, `Papers.arxiv_2606_24936.det_leonardoQ`,
  `Papers.arxiv_2606_24936.two_smul_leonardoQ_pow`,
  `Papers.arxiv_2606_24936.isUnit_leonardoQMod_pow`: the $3 \times 3$ Leonardo $Q$-matrix,
  its determinant $-1$, the closed form for $2 Q^n$ ($n \ge 2$), and invertibility of
  $Q^n \bmod P$ for every $P, n \in \mathbb{N}$.

## Source correspondence

`Karagoz-Ozgur.tex`:
- Eq. (1.1): `Nat.fib`, `Nat.fib_zero`, `Nat.fib_one`, `Nat.fib_add_two`
- Eq. (1.2): `Nat.lucas`, `Nat.lucas_zero`, `Nat.lucas_one`, `Nat.lucas_add_two`
- Eq. (1.3): `leonardo`, `leonardo_zero`, `leonardo_one`, `leonardo_add_two`
- Eq. (1.4): `Nat.jacobsthal`, `Nat.jacobsthal_zero`, `Nat.jacobsthal_one`,
  `Nat.jacobsthal_add_two`, `Nat.three_mul_cast_jacobsthal_eq`
- Eq. (1.5): `lucas_eq_fib_sub_one_add_fib_succ`
- Eq. (1.6): `five_mul_leonardo_add_five_eq`, `leonardo_rat_eq_lucas`
- Eq. (1.7): `two_mul_lucas_eq_leonardo`, `lucas_rat_eq_leonardo`
- Eq. (1.8): `leonardo_eq_two_mul_fib_succ_sub_one`, `leonardo_add_one_eq_two_mul_fib_succ`
- Eq. (1.9) (Cassini identity): `leonardo_cassini`
- Section 1 $Q$-matrix displays: `leonardoQ`, `det_leonardoQ`, `det_leonardoQ_pow`,
  `two_smul_leonardoQ_pow`, `leonardoQMod`, `isUnit_leonardoQMod_pow`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_24936

/-! ### Leonardo sequence (OEIS A001595) -/

/-- The Leonardo sequence defined by $\mathcal{L}_0 = 1$, $\mathcal{L}_1 = 1$, and
$\mathcal{L}_{k+2} = \mathcal{L}_{k+1} + \mathcal{L}_k + 1$. -/
@[expose] def leonardo : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | k + 2 => leonardo (k + 1) + leonardo k + 1

/-- Definitional equation for `leonardo`. -/
theorem leonardo_def (k : ℕ) :
    leonardo k = match k with
      | 0 => 1
      | 1 => 1
      | m + 2 => leonardo (m + 1) + leonardo m + 1 := by
  cases k with
  | zero => rfl
  | succ m => cases m <;> rfl

/-- Base value $\mathcal{L}_0 = 1$. -/
@[simp, grind =]
theorem leonardo_zero : leonardo 0 = 1 := rfl

/-- Base value $\mathcal{L}_1 = 1$. -/
@[simp, grind =]
theorem leonardo_one : leonardo 1 = 1 := rfl

/-- Two-step recurrence $\mathcal{L}_{k+2} = \mathcal{L}_{k+1} + \mathcal{L}_k + 1$. -/
@[simp, grind =]
theorem leonardo_add_two (k : ℕ) :
    leonardo (k + 2) = leonardo (k + 1) + leonardo k + 1 := rfl

/-- Concrete evaluation $\mathcal{L}_2 = 3$. -/
theorem leonardo_two : leonardo 2 = 3 := rfl

/-- Concrete evaluation $\mathcal{L}_3 = 5$. -/
theorem leonardo_three : leonardo 3 = 5 := rfl

/-- Concrete evaluation $\mathcal{L}_4 = 9$. -/
theorem leonardo_four : leonardo 4 = 9 := rfl

/-- Concrete evaluation $\mathcal{L}_5 = 15$. -/
theorem leonardo_five : leonardo 5 = 15 := rfl

/-- Positivity $\mathcal{L}_n > 0$ for every $n \in \mathbb{N}$. -/
theorem leonardo_pos (n : ℕ) : 0 < leonardo n := by
  cases n with
  | zero => decide
  | succ m =>
    cases m with
    | zero => decide
    | succ k =>
      rw [leonardo_add_two]
      omega

/-- One-step strict increase $\mathcal{L}_n < \mathcal{L}_{n+1}$ for every $n \ge 1$. -/
theorem leonardo_lt_leonardo_succ {n : ℕ} (hn : 1 ≤ n) : leonardo n < leonardo (n + 1) := by
  cases n with
  | zero => omega
  | succ k =>
    rw [leonardo_add_two]
    have hpos := leonardo_pos k
    omega

/-- Strict order equivalence $\mathcal{L}_m < \mathcal{L}_n \iff m < n$ for $m, n \ge 1$. -/
theorem leonardo_lt_leonardo_iff {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    leonardo m < leonardo n ↔ m < n := by
  have hlt : ∀ a b : ℕ, 1 ≤ a → a < b → leonardo a < leonardo b := by
    intro a b ha hab
    induction b, hab using Nat.le_induction with
    | base => exact leonardo_lt_leonardo_succ ha
    | succ k hle ih =>
      exact ih.trans (leonardo_lt_leonardo_succ (ha.trans (Nat.le_of_lt hle)))
  constructor
  · intro h
    by_contra! hge
    rcases eq_or_lt_of_le hge with rfl | hgt
    · exact lt_irrefl _ h
    · exact (hlt n m hn hgt).not_gt h
  · exact hlt m n hm

/-- Monotonicity $\mathcal{L}_m \le \mathcal{L}_n$ for $1 \le m \le n$. -/
theorem leonardo_le_leonardo {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    leonardo m ≤ leonardo n := by
  rcases eq_or_lt_of_le hmn with rfl | hlt
  · exact le_rfl
  · exact ((leonardo_lt_leonardo_iff hm (hm.trans hmn)).mpr hlt).le

/-! ### Jacobsthal sequence (reusing `Nat.jacobsthal` from `PaperLib`) -/

/-- The Jacobsthal sequence defined by $J_0 = 0$, $J_1 = 1$, and
$J_{m+2} = J_{m+1} + 2 J_m$, reusing `Nat.jacobsthal` from `PaperLib`. -/
abbrev jacobsthal : ℕ → ℕ := Nat.jacobsthal

/-- Definitional equation for `jacobsthal`. -/
theorem jacobsthal_def (m : ℕ) :
    jacobsthal m = match m with
      | 0 => 0
      | 1 => 1
      | k + 2 => jacobsthal (k + 1) + 2 * jacobsthal k :=
  Nat.jacobsthal_def m

/-- Base value $J_0 = 0$. -/
theorem jacobsthal_zero : jacobsthal 0 = 0 := Nat.jacobsthal_zero

/-- Base value $J_1 = 1$. -/
theorem jacobsthal_one : jacobsthal 1 = 1 := Nat.jacobsthal_one

/-- Two-step recurrence $J_{m+2} = J_{m+1} + 2 J_m$. -/
theorem jacobsthal_add_two (m : ℕ) :
    jacobsthal (m + 2) = jacobsthal (m + 1) + 2 * jacobsthal m :=
  Nat.jacobsthal_add_two m

/-- Concrete evaluation $J_2 = 1$. -/
theorem jacobsthal_two : jacobsthal 2 = 1 := rfl

/-- Concrete evaluation $J_3 = 3$. -/
theorem jacobsthal_three : jacobsthal 3 = 3 := rfl

/-- Concrete evaluation $J_4 = 5$. -/
theorem jacobsthal_four : jacobsthal 4 = 5 := rfl

/-- Concrete evaluation $J_5 = 11$. -/
theorem jacobsthal_five : jacobsthal 5 = 11 := rfl

/-- Concrete evaluation $J_6 = 21$. -/
theorem jacobsthal_six : jacobsthal 6 = 21 := rfl

/-- Concrete evaluation $J_7 = 43$. -/
theorem jacobsthal_seven : jacobsthal 7 = 43 := rfl

/-- Positivity $J_m > 0$ for every $m \ge 1$. -/
theorem jacobsthal_pos {m : ℕ} (hm : 1 ≤ m) : 0 < jacobsthal m :=
  Nat.zero_lt_jacobsthal hm

/-- One-step strict increase $J_m < J_{m+1}$ for every $m \ge 2$. -/
theorem jacobsthal_lt_jacobsthal_succ {m : ℕ} (hm : 2 ≤ m) :
    Nat.jacobsthal m < Nat.jacobsthal (m + 1) := by
  cases m with
  | zero => omega
  | succ k =>
    cases k with
    | zero => omega
    | succ r =>
      have hpos : 0 < Nat.jacobsthal (r + 1) := Nat.zero_lt_jacobsthal (by omega)
      have hrec : Nat.jacobsthal (r + 3) =
          Nat.jacobsthal (r + 2) + 2 * Nat.jacobsthal (r + 1) :=
        Nat.jacobsthal_add_two (r + 1)
      have heq1 : Nat.jacobsthal (r + 1 + 1) = Nat.jacobsthal (r + 2) := rfl
      have heq2 : Nat.jacobsthal (r + 1 + 1 + 1) = Nat.jacobsthal (r + 3) := rfl
      omega

/-- Strict order equivalence $J_m < J_n \iff m < n$ for $m, n \ge 2$. -/
theorem jacobsthal_lt_jacobsthal_iff {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    Nat.jacobsthal m < Nat.jacobsthal n ↔ m < n := by
  have hlt : ∀ a b : ℕ, 2 ≤ a → a < b → Nat.jacobsthal a < Nat.jacobsthal b := by
    intro a b ha hab
    induction b, hab using Nat.le_induction with
    | base => exact jacobsthal_lt_jacobsthal_succ ha
    | succ k hle ih =>
      exact ih.trans (jacobsthal_lt_jacobsthal_succ (ha.trans (Nat.le_of_lt hle)))
  constructor
  · intro h
    by_contra! hge
    rcases eq_or_lt_of_le hge with rfl | hgt
    · exact lt_irrefl _ h
    · exact (hlt n m hn hgt).not_gt h
  · exact hlt m n hm

/-- Monotonicity $J_m \le J_n$ for $2 \le m \le n$. -/
theorem jacobsthal_le_jacobsthal {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    jacobsthal m ≤ jacobsthal n := by
  rcases eq_or_lt_of_le hmn with rfl | hlt
  · exact le_rfl
  · exact ((jacobsthal_lt_jacobsthal_iff hm (hm.trans hmn)).mpr hlt).le

/-- Closed-form integer identity $3 J_m = 2^m - (-1)^m$ for all $m \in \mathbb{N}$. -/
theorem three_mul_jacobsthal_intCast (m : ℕ) :
    (3 : ℤ) * jacobsthal m = (2 : ℤ) ^ m - (-1 : ℤ) ^ m := by
  simpa using Nat.three_mul_cast_jacobsthal_eq ℤ m

/-! ### Identities connecting Fibonacci, Lucas, and Leonardo sequences -/

/-- Lucas--Fibonacci relation $L_k = F_{k-1} + F_{k+1}$ for every $k \ge 1$. -/
theorem lucas_eq_fib_sub_one_add_fib_succ {k : ℕ} (hk : 1 ≤ k) :
    Nat.lucas k = Nat.fib (k - 1) + Nat.fib (k + 1) :=
  PaperLib.Nat.lucas_eq_fib_sub_one_add_fib_succ hk

/-- Shifted Leonardo--Fibonacci bridge $\mathcal{L}_n + 1 = 2 F_{n+1}$ for every $n \in \mathbb{N}$.
-/
theorem leonardo_add_one_eq_two_mul_fib_succ (n : ℕ) :
    leonardo n + 1 = 2 * Nat.fib (n + 1) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih0 ih1 =>
    rw [leonardo_add_two, Nat.fib_add_two (n := k + 1)]
    omega

/-- Linear Leonardo--Fibonacci relation $\mathcal{L}_n = 2 F_{n+1} - 1$ for every
$n \in \mathbb{N}$. -/
theorem leonardo_eq_two_mul_fib_succ_sub_one (n : ℕ) :
    leonardo n = 2 * Nat.fib (n + 1) - 1 := by
  have h := leonardo_add_one_eq_two_mul_fib_succ n
  omega

/-- Integer-cast Leonardo--Fibonacci relation $\mathcal{L}_n = 2 F_{n+1} - 1$ in $\mathbb{Z}$. -/
theorem leonardo_intCast_eq (n : ℕ) :
    (leonardo n : ℤ) = 2 * (Nat.fib (n + 1) : ℤ) - 1 := by
  have h := leonardo_add_one_eq_two_mul_fib_succ n
  have hint : (leonardo n : ℤ) + 1 = 2 * (Nat.fib (n + 1) : ℤ) := by exact_mod_cast h
  linarith

/-- Integer Leonardo--Lucas identity $5 (\mathcal{L}_k + 1) = 2 (L_k + L_{k+2})$ for every
$k \in \mathbb{N}$. -/
theorem five_mul_leonardo_add_five_eq (k : ℕ) :
    5 * (leonardo k + 1) = 2 * (Nat.lucas k + Nat.lucas (k + 2)) := by
  rw [leonardo_add_one_eq_two_mul_fib_succ,
    ← PaperLib.Nat.five_mul_fib_succ_eq_lucas_add_lucas]
  ring

/-- Rational Leonardo--Lucas identity $\mathcal{L}_k = \frac{2}{5}(L_k + L_{k+2}) - 1$ for every
$k \in \mathbb{N}$. -/
theorem leonardo_rat_eq_lucas (k : ℕ) :
    (leonardo k : ℚ) = (2 / 5 : ℚ) * ((Nat.lucas k : ℚ) + Nat.lucas (k + 2)) - 1 := by
  have h : (5 : ℚ) * ((leonardo k : ℚ) + 1) = 2 * ((Nat.lucas k : ℚ) + Nat.lucas (k + 2)) := by
    exact_mod_cast five_mul_leonardo_add_five_eq k
  linarith

/-- Integer Lucas--Leonardo identity $2 L_k = \mathcal{L}_{k-2} + \mathcal{L}_k + 2$ for every
$k \ge 2$. -/
theorem two_mul_lucas_eq_leonardo {k : ℕ} (hk : 2 ≤ k) :
    2 * Nat.lucas k = leonardo (k - 2) + leonardo k + 2 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Nat.add_sub_cancel_right]
  have hL : Nat.lucas (j + 2) = Nat.fib (j + 1) + Nat.fib (j + 1 + 2) :=
    PaperLib.Nat.lucas_succ_eq_fib_add_fib (j + 1)
  have hF3 : Nat.fib (j + 1 + 2) = Nat.fib (j + 1) + Nat.fib (j + 2) :=
    Nat.fib_add_two (n := j + 1)
  have hL0 := leonardo_add_one_eq_two_mul_fib_succ j
  have hL2 := leonardo_add_one_eq_two_mul_fib_succ (j + 2)
  have heq : Nat.fib (j + 2 + 1) = Nat.fib (j + 1 + 2) := rfl
  omega

/-- Rational Lucas--Leonardo identity $L_k = \frac{\mathcal{L}_{k-2} + \mathcal{L}_k + 2}{2}$ for
every $k \ge 2$. -/
theorem lucas_rat_eq_leonardo {k : ℕ} (hk : 2 ≤ k) :
    (Nat.lucas k : ℚ) = ((leonardo (k - 2) : ℚ) + leonardo k + 2) / 2 := by
  have h : (2 : ℚ) * Nat.lucas k = (leonardo (k - 2) : ℚ) + leonardo k + 2 := by
    exact_mod_cast two_mul_lucas_eq_leonardo hk
  linarith

private lemma fib_succ_sq_sub_fib_mul (n : ℕ) :
    (Nat.fib (n + 1) : ℤ) ^ 2 - (Nat.fib n : ℤ) * Nat.fib (n + 2) = (-1 : ℤ) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h1 : (Nat.fib (k + 2) : ℤ) = Nat.fib k + Nat.fib (k + 1) := by
      exact_mod_cast Nat.fib_add_two (n := k)
    have h2 : (Nat.fib (k + 3) : ℤ) = Nat.fib (k + 1) + Nat.fib (k + 2) := by
      exact_mod_cast Nat.fib_add_two (n := k + 1)
    have hstep : (Nat.fib (k + 2) : ℤ) ^ 2 - (Nat.fib (k + 1) : ℤ) * Nat.fib (k + 3) =
        -((Nat.fib (k + 1) : ℤ) ^ 2 - (Nat.fib k : ℤ) * Nat.fib (k + 2)) := by
      rw [h2, h1]
      ring
    rw [hstep, ih, pow_succ]
    ring

/-- **Cassini identity for Leonardo numbers**: for every $n \ge 2$,
$\mathcal{L}_n^2 - \mathcal{L}_{n-1}\mathcal{L}_{n+1} =
\mathcal{L}_{n-1} - \mathcal{L}_{n-2} + 4(-1)^n$. -/
theorem leonardo_cassini {n : ℕ} (hn : 2 ≤ n) :
    (leonardo n : ℤ) ^ 2 - (leonardo (n - 1) : ℤ) * leonardo (n + 1) =
      (leonardo (n - 1) : ℤ) - leonardo (n - 2) + 4 * (-1 : ℤ) ^ n := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show j + 2 - 1 = j + 1 by omega, Nat.add_sub_cancel_right]
  have hcass := fib_succ_sq_sub_fib_mul (j + 1)
  have hF3 : (Nat.fib (j + 3) : ℤ) = Nat.fib (j + 1) + Nat.fib (j + 2) := by
    exact_mod_cast Nat.fib_add_two (n := j + 1)
  have hF4 : (Nat.fib (j + 4) : ℤ) = Nat.fib (j + 2) + Nat.fib (j + 3) := by
    exact_mod_cast Nat.fib_add_two (n := j + 2)
  rw [leonardo_intCast_eq (j + 2), leonardo_intCast_eq (j + 1),
    leonardo_intCast_eq (j + 3), leonardo_intCast_eq j]
  have hexp : (2 * (Nat.fib (j + 3) : ℤ) - 1) ^ 2 -
      (2 * (Nat.fib (j + 2) : ℤ) - 1) * (2 * (Nat.fib (j + 4) : ℤ) - 1) =
      -4 * ((Nat.fib (j + 2) : ℤ) ^ 2 - (Nat.fib (j + 1) : ℤ) * Nat.fib (j + 3)) +
        (2 * (Nat.fib (j + 2) : ℤ) - 1) - (2 * (Nat.fib (j + 1) : ℤ) - 1) := by
    rw [hF4, hF3]
    ring
  rw [hexp, hcass, pow_succ (-1 : ℤ) (j + 1)]
  ring

/-! ### The $3 \times 3$ Leonardo $Q$-matrix -/

/-- The $3 \times 3$ Leonardo $Q$-matrix
$$Q = \begin{pmatrix} 2 & 1 & 0 \\ 0 & 0 & 1 \\ -1 & 0 & 0 \end{pmatrix}.$$ -/
@[expose] def leonardoQ : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 2
    | 0, 1 => 1
    | 0, 2 => 0
    | 1, 0 => 0
    | 1, 1 => 0
    | 1, 2 => 1
    | 2, 0 => -1
    | 2, 1 => 0
    | 2, 2 => 0

/-- The determinant of the Leonardo $Q$-matrix is $-1$. -/
theorem det_leonardoQ : leonardoQ.det = -1 := by
  rw [Matrix.det_fin_three]
  rfl

/-- For every $n \in \mathbb{N}$, $\det(Q^n) = (-1)^n$. -/
theorem det_leonardoQ_pow (n : ℕ) : (leonardoQ ^ n).det = (-1 : ℤ) ^ n := by
  rw [Matrix.det_pow, det_leonardoQ]

/-- Closed-form matrix identity for $2 Q^n$ ($n \ge 2$) in terms of Leonardo numbers:
$$2 Q^n = \begin{pmatrix}
\mathcal{L}_{n+2}-1 & \mathcal{L}_{n+1}-1 & \mathcal{L}_n-1 \\
1-\mathcal{L}_n & 1-\mathcal{L}_{n-1} & 1-\mathcal{L}_{n-2} \\
1-\mathcal{L}_{n+1} & 1-\mathcal{L}_n & 1-\mathcal{L}_{n-1}
\end{pmatrix}.$$ -/
theorem two_smul_leonardoQ_pow {n : ℕ} (hn : 2 ≤ n) :
    (2 : ℤ) • (leonardoQ ^ n) = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => (leonardo (n + 2) : ℤ) - 1
      | 0, 1 => (leonardo (n + 1) : ℤ) - 1
      | 0, 2 => (leonardo n : ℤ) - 1
      | 1, 0 => 1 - (leonardo n : ℤ)
      | 1, 1 => 1 - (leonardo (n - 1) : ℤ)
      | 1, 2 => 1 - (leonardo (n - 2) : ℤ)
      | 2, 0 => 1 - (leonardo (n + 1) : ℤ)
      | 2, 1 => 1 - (leonardo n : ℤ)
      | 2, 2 => 1 - (leonardo (n - 1) : ℤ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show k + 2 - 1 = k + 1 by omega, Nat.add_sub_cancel_right]
  induction k with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  | succ m ih =>
    have hpow : (2 : ℤ) • (leonardoQ ^ (m + 1 + 2)) =
        ((2 : ℤ) • (leonardoQ ^ (m + 2))) * leonardoQ := by
      rw [show m + 1 + 2 = (m + 2) + 1 by omega, pow_succ, smul_mul_assoc]
    rw [hpow, ih (by omega)]
    have hL2 : (leonardo (m + 2) : ℤ) = leonardo (m + 1) + leonardo m + 1 := by
      exact_mod_cast leonardo_add_two m
    have hL3 : (leonardo (m + 3) : ℤ) = leonardo (m + 2) + leonardo (m + 1) + 1 := by
      exact_mod_cast leonardo_add_two (m + 1)
    have hL4 : (leonardo (m + 4) : ℤ) = leonardo (m + 3) + leonardo (m + 2) + 1 := by
      exact_mod_cast leonardo_add_two (m + 2)
    have hL5 : (leonardo (m + 5) : ℤ) = leonardo (m + 4) + leonardo (m + 3) + 1 := by
      exact_mod_cast leonardo_add_two (m + 3)
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply, leonardoQ,
      show m + 1 + 2 = m + 3 by omega, show m + 3 + 2 = m + 5 by omega,
      show m + 3 + 1 = m + 4 by omega]
    fin_cases i <;> fin_cases j <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      linarith

/-- The Leonardo $Q$-matrix reduced modulo $P$. -/
@[expose] def leonardoQMod (P : ℕ) : Matrix (Fin 3) (Fin 3) (ZMod P) :=
  leonardoQ.map (Int.castRingHom (ZMod P))

/-- Determinant of $Q^n \bmod P$ in `ZMod P`: $\det((Q \bmod P)^n) = (-1)^n$. -/
theorem det_leonardoQMod_pow (P n : ℕ) :
    (leonardoQMod P ^ n).det = (-1 : ZMod P) ^ n := by
  rw [Matrix.det_pow, leonardoQMod]
  change ((Int.castRingHom (ZMod P)).mapMatrix leonardoQ).det ^ n = (-1 : ZMod P) ^ n
  rw [← RingHom.map_det, det_leonardoQ, map_neg, map_one]

/-- For every modulus $P \in \mathbb{N}$ and exponent $n \in \mathbb{N}$, the power
$(Q \bmod P)^n$ is invertible in $M_3(\mathbb{Z}/P\mathbb{Z})$. -/
theorem isUnit_leonardoQMod_pow (P n : ℕ) : IsUnit (leonardoQMod P ^ n) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_leonardoQMod_pow]
  exact isUnit_neg_one.pow n

end Papers.arxiv_2606_24936
