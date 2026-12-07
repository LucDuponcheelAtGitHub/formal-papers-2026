module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guglielmo Vesco, "Why Is Nicomachus'
   Identity Special?", arXiv:2608.15294 (v2), https://arxiv.org/abs/2608.15294. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Intervals

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Nicomachus' Odd-Number Pattern and Triangular Numbers

This module formalizes Section 2 of Guglielmo Vesco, *"Why Is Nicomachus' Identity Special?"*
(`arXiv:2608.15294v2`), deriving Nicomachus' sum-of-cubes identity from Nicomachus' partition of
positive odd integers into consecutive blocks of lengths $1, 2, \dots, n$, as well as the standard
telescoping proof via consecutive triangular squares.

## Main declarations

- `Papers.«arxiv-2608.15294».triangular`: the $n$-th triangular number $T_n = n(n+1)/2$.
- `Papers.«arxiv-2608.15294».oddBlockSum`: the sum $\sum_{j=a+1}^{b} (2j - 1)$ of consecutive
  positive odd integers.
- `Papers.«arxiv-2608.15294».nicomachusOddBlock`: the $k$-th block of $k$ consecutive odd integers
  in Nicomachus' pattern.
- `Papers.«arxiv-2608.15294».sum_first_odds`: the sum of the first $m$ positive odd integers is
  $m^2$.
- `Papers.«arxiv-2608.15294».nicomachusOddBlock_eq_cube`: for every $k \ge 1$, the $k$-th odd
  block sums to $k^3$.
- `Papers.«arxiv-2608.15294».sum_cubes_eq_triangular_sq`: $\sum_{k=1}^n k^3 = T_n^2$ via
  Nicomachus' odd-number block decomposition.
- `Papers.«arxiv-2608.15294».nicomachus_identity` and
  `Papers.«arxiv-2608.15294».nicomachus_identity_closed_form`:
  $\sum_{k=1}^n k^3 = \left(\sum_{k=1}^n k\right)^2 = (n(n+1)/2)^2$.
- `Papers.«arxiv-2608.15294».triangular_sq_sub_pred_sq` and
  `Papers.«arxiv-2608.15294».sum_cubes_telescoping`: the telescoping identity
  $T_k^2 - T_{k-1}^2 = k^3$ and its summation $\sum_{k=1}^n k^3 = T_n^2$.

## Source correspondence

- `final_version_arxiv2.tex`, Section 2 (lines 188–269), Equations (1)–(2) and (5)–(13).
-/

namespace Papers.arxiv_2608_15294

open Finset

public section

/-- The $n$-th triangular number $T_n = n(n+1)/2$, with $T_0 = 0$. -/
@[expose] def triangular (n : ℕ) : ℕ := n * (n + 1) / 2

/-- Unfolding lemma for `triangular`. -/
theorem triangular_def (n : ℕ) : triangular n = n * (n + 1) / 2 := rfl

@[simp]
theorem triangular_zero : triangular 0 = 0 := rfl

@[simp]
theorem triangular_one : triangular 1 = 1 := rfl

/-- Twice the $n$-th triangular number equals $n(n+1)$. -/
theorem two_mul_triangular (n : ℕ) : 2 * triangular n = n * (n + 1) := by
  rw [triangular_def]
  exact Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd

/-- Recurrence $T_{n+1} = T_n + (n + 1)$. -/
@[simp]
theorem triangular_succ (n : ℕ) : triangular (n + 1) = triangular n + (n + 1) := by
  have h1 := two_mul_triangular (n + 1)
  have h2 := two_mul_triangular n
  linarith [show (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) by ring]

/-- Consecutive triangular numbers satisfy $T_n - T_{n-1} = n$ for $n \ge 1$. -/
theorem triangular_sub_pred {n : ℕ} (hn : 1 ≤ n) :
    triangular n - triangular (n - 1) = n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simp

/-- Monotonicity of triangular numbers. -/
theorem triangular_mono : Monotone triangular := by
  intro a b hab
  induction hab with
  | refl => exact le_rfl
  | step _ ih =>
    rw [triangular_succ]
    exact le_trans ih (Nat.le_add_right _ _)

/-- Strict monotonicity of triangular numbers. -/
theorem triangular_strictMono : StrictMono triangular := by
  intro a b hab
  induction hab with
  | refl =>
    rw [triangular_succ]
    omega
  | step _ ih =>
    rw [triangular_succ]
    exact lt_of_lt_of_le ih (Nat.le_add_right _ _)

/-- Closed-form expression $T_n = \sum_{k=1}^{n} k$. -/
theorem sum_Icc_id_eq_triangular (n : ℕ) :
    ∑ k ∈ Icc 1 n, k = triangular n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hIcc : Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) := by
      ext x
      simp only [mem_Icc, mem_insert]
      omega
    rw [hIcc, sum_insert (by simp), ih, triangular_succ]
    ring

/-- The sum of consecutive positive odd integers $(2a + 1) + (2a + 3) + \cdots + (2b - 1)$,
indexed by $j \in \{a + 1, \dots, b\}$. -/
@[expose] def oddBlockSum (a b : ℕ) : ℕ := ∑ j ∈ Icc (a + 1) b, (2 * j - 1)

/-- Unfolding lemma for `oddBlockSum`. -/
theorem oddBlockSum_def (a b : ℕ) :
    oddBlockSum a b = ∑ j ∈ Icc (a + 1) b, (2 * j - 1) := rfl

@[simp]
theorem oddBlockSum_self (a : ℕ) : oddBlockSum a a = 0 := by
  rw [oddBlockSum_def]
  simp

/-- Additivity of consecutive odd-integer blocks over contiguous intervals. -/
theorem oddBlockSum_add {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    oddBlockSum a b + oddBlockSum b c = oddBlockSum a c := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hbc
  induction d with
  | zero => simp
  | succ d ih =>
    have hbc' : Icc (b + 1) (b + (d + 1)) = insert (b + (d + 1)) (Icc (b + 1) (b + d)) := by
      ext x
      simp only [mem_Icc, mem_insert]
      omega
    have hac' : Icc (a + 1) (b + (d + 1)) = insert (b + (d + 1)) (Icc (a + 1) (b + d)) := by
      ext x
      simp only [mem_Icc, mem_insert]
      omega
    simp only [oddBlockSum_def, hbc', hac']
    rw [sum_insert (by simp only [mem_Icc]; omega), sum_insert (by simp only [mem_Icc]; omega)]
    have ih' := ih (Nat.le_add_right b d)
    simp only [oddBlockSum_def] at ih'
    linarith

/-- The sum of the first $m$ positive odd integers equals $m^2$ (Equation (8)). -/
theorem sum_first_odds (m : ℕ) :
    ∑ j ∈ Icc 1 m, (2 * j - 1) = m ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hIcc : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
      ext x
      simp only [mem_Icc, mem_insert]
      omega
    rw [hIcc, sum_insert (by simp), ih]
    zify [show 1 ≤ 2 * (m + 1) by omega]
    ring

/-- Evaluating `oddBlockSum 0 m` recovers $m^2$. -/
@[simp]
theorem oddBlockSum_zero_left (m : ℕ) : oddBlockSum 0 m = m ^ 2 := by
  rw [oddBlockSum_def, zero_add]
  exact sum_first_odds m

/-- Every difference of squares $b^2 - a^2$ ($a \le b$) equals the sum of the $b - a$ consecutive
odd integers $(2a + 1) + (2a + 3) + \cdots + (2b - 1)$ (Equation (18)). -/
theorem oddBlockSum_eq_sub_sq {a b : ℕ} (hab : a ≤ b) :
    oddBlockSum a b = b ^ 2 - a ^ 2 := by
  have hadd := oddBlockSum_add (Nat.zero_le a) hab
  rw [oddBlockSum_zero_left, oddBlockSum_zero_left] at hadd
  omega

/-- The number of odd terms in `oddBlockSum a b` is $b - a$ (Equation (20)). -/
theorem oddBlockSum_card {a b : ℕ} (hab : a ≤ b) :
    (Icc (a + 1) b).card = b - a := by
  rw [Nat.card_Icc]
  omega

/-- The $k$-th block of $k$ consecutive odd integers in Nicomachus' pattern, running from
$2T_{k-1} + 1$ to $2T_k - 1$. -/
@[expose] def nicomachusOddBlock (k : ℕ) : ℕ :=
  oddBlockSum (triangular (k - 1)) (triangular k)

/-- Unfolding lemma for `nicomachusOddBlock`. -/
theorem nicomachusOddBlock_def (k : ℕ) :
    nicomachusOddBlock k = oddBlockSum (triangular (k - 1)) (triangular k) := rfl

/-- Telescoping difference of consecutive triangular squares: $T_k^2 - T_{k-1}^2 = k^3$
for $k \ge 1$ (Equations (2) and (12)). -/
theorem triangular_sq_sub_pred_sq {k : ℕ} (hk : 1 ≤ k) :
    (triangular k) ^ 2 - (triangular (k - 1)) ^ 2 = k ^ 3 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [add_comm 1 m, Nat.add_sub_cancel_right]
  have hm := two_mul_triangular m
  have hsucc : triangular (m + 1) = triangular m + (m + 1) := triangular_succ m
  have hle : triangular m ≤ triangular (m + 1) := by omega
  have hsq : (triangular (m + 1)) ^ 2 ≥ (triangular m) ^ 2 := Nat.pow_le_pow_left hle 2
  zify [hsq]
  rw [hsucc]
  push_cast
  have hmZ : (2 : ℤ) * (triangular m : ℤ) = (m : ℤ) * ((m : ℤ) + 1) := by exact_mod_cast hm
  nlinarith

/-- In Nicomachus' pattern, the $k$-th block of $k$ consecutive odd integers sums to $k^3$
for every $k \ge 1$ (Section 2, Equation (5) general law). -/
theorem nicomachusOddBlock_eq_cube {k : ℕ} (hk : 1 ≤ k) :
    nicomachusOddBlock k = k ^ 3 := by
  rw [nicomachusOddBlock_def, oddBlockSum_eq_sub_sq (triangular_mono (by omega))]
  exact triangular_sq_sub_pred_sq hk

/-- Concrete verification of Nicomachus' first four odd-number blocks (Equation (5)). -/
theorem nicomachus_initial_blocks :
    nicomachusOddBlock 1 = 1 ^ 3 ∧
    nicomachusOddBlock 2 = 2 ^ 3 ∧
    nicomachusOddBlock 3 = 3 ^ 3 ∧
    nicomachusOddBlock 4 = 4 ^ 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> exact nicomachusOddBlock_eq_cube (by decide)

/-- Partitioning the first $T_n$ positive odd integers into Nicomachus' $n$ consecutive blocks
gives $\sum_{k=1}^n k^3 = \sum_{j=1}^{T_n} (2j - 1)$ (Equation (9), first equality). -/
theorem sum_cubes_eq_sum_first_odds (n : ℕ) :
    ∑ k ∈ Icc 1 n, k ^ 3 = ∑ j ∈ Icc 1 (triangular n), (2 * j - 1) := by
  rw [← zero_add 1, ← oddBlockSum_def]
  induction n with
  | zero => simp
  | succ n ih =>
    have hIcc : Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) := by
      ext x
      simp only [mem_Icc, mem_insert]
      omega
    rw [hIcc, sum_insert (by simp), ih, add_comm]
    have hblock : (n + 1) ^ 3 = oddBlockSum (triangular n) (triangular (n + 1)) := by
      have h := nicomachusOddBlock_eq_cube (k := n + 1) (by omega)
      rw [nicomachusOddBlock_def, Nat.add_sub_cancel_right] at h
      exact h.symm
    rw [hblock]
    exact oddBlockSum_add (Nat.zero_le _) (triangular_mono (Nat.le_succ n))

/-- The sum of the first $n$ cubes equals $T_n^2$ via Nicomachus' odd-number block partition
(Equation (9)). -/
theorem sum_cubes_eq_triangular_sq (n : ℕ) :
    ∑ k ∈ Icc 1 n, k ^ 3 = (triangular n) ^ 2 := by
  rw [sum_cubes_eq_sum_first_odds, sum_first_odds]

/-- Modern form of Nicomachus' identity: $\sum_{k=1}^n k^3 = \left(\sum_{k=1}^n k\right)^2$
(Equations (1) and (10)). -/
theorem nicomachus_identity (n : ℕ) :
    ∑ k ∈ Icc 1 n, k ^ 3 = (∑ k ∈ Icc 1 n, k) ^ 2 := by
  rw [sum_cubes_eq_triangular_sq, sum_Icc_id_eq_triangular]

/-- Closed form of Nicomachus' identity: $\sum_{k=1}^n k^3 = (n(n+1)/2)^2$ (Equation (11)). -/
theorem nicomachus_identity_closed_form (n : ℕ) :
    ∑ k ∈ Icc 1 n, k ^ 3 = (n * (n + 1) / 2) ^ 2 := by
  rw [sum_cubes_eq_triangular_sq, triangular_def]

/-- Telescoping derivation of $\sum_{k=1}^n k^3 = T_n^2$ via consecutive triangular squares
(Equation (13)). -/
theorem sum_cubes_telescoping (n : ℕ) :
    ∑ k ∈ Icc 1 n, k ^ 3 =
      ∑ k ∈ Icc 1 n, ((triangular k) ^ 2 - (triangular (k - 1)) ^ 2) := by
  refine sum_congr rfl fun k hk ↦ ?_
  rw [mem_Icc] at hk
  exact (triangular_sq_sub_pred_sq hk.1).symm

end

end Papers.arxiv_2608_15294
