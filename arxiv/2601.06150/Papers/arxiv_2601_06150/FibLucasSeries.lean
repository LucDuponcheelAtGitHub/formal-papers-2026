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

public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lucas Numbers and Fibonacci–Lucas Dyadic Telescoping Series

This module formalizes the classical Lucas sequence, its Binet and doubling identities via
`LucasSequence.lucasV`, the refutation of the literal Fibonacci–Lucas series identity stated in
Theorem 4.2 of `Main.tex`, and two sharp convergent dyadic
telescoping series, all under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2601_06150.lucasNum`, `Papers.arxiv_2601_06150.coe_lucasNum_eq_lucasV`,
  `Papers.arxiv_2601_06150.coe_lucasNum_eq`,
  `Papers.arxiv_2601_06150.fib_two_mul_eq_mul_lucasNum`,
  `Papers.arxiv_2601_06150.coe_lucasNum_two_mul_of_even`,
  `Papers.arxiv_2601_06150.coe_lucasNum_sq_sub_four_of_even`.
* `Papers.arxiv_2601_06150.paperFibLucasTerm`, `Papers.arxiv_2601_06150.paperFibLucasTele`,
  `Papers.arxiv_2601_06150.paperFibLucasTerm_one_one_ne_sub`,
  `Papers.arxiv_2601_06150.tendsto_paperFibLucasTerm_atTop`,
  `Papers.arxiv_2601_06150.not_summable_paperFibLucasTerm`,
  `Papers.arxiv_2601_06150.not_hasSum_paperFibLucasTerm`,
  `Papers.arxiv_2601_06150.exists_pos_nat_not_hasSum_paperFibLucasTerm`.
* `Papers.arxiv_2601_06150.repairedFibLucasTerm`,
  `Papers.arxiv_2601_06150.repairedFibLucasTele`,
  `Papers.arxiv_2601_06150.hasSum_repairedFibLucasTerm`,
  `Papers.arxiv_2601_06150.tsum_repairedFibLucasTerm`.
* `Papers.arxiv_2601_06150.repairedLucasPowTwoTerm`,
  `Papers.arxiv_2601_06150.hasSum_repairedLucasPowTwoTerm`,
  `Papers.arxiv_2601_06150.tsum_repairedLucasPowTwoTerm`.

## Source correspondence

Corresponds to Theorem 4.2 of
`Main.tex` (`arXiv:2601.06150v2`, lines 700–751):
* Classical Lucas sequence and doubling identities: `lucasNum`, `coe_lucasNum_eq_lucasV`,
  `intCast_lucasNum_eq_lucasV`, `coe_lucasNum_eq`, `one_le_lucasNum`, `three_le_lucasNum`,
  `fib_two_mul_eq_mul_lucasNum`, `coe_lucasNum_two_mul_of_even`,
  `coe_lucasNum_sq_sub_four_of_even`.
* Refutation of the literal Theorem 4.2 identity and standing-hypothesis non-vacuity:
  `paperFibLucasTerm`, `paperFibLucasTele`, `paperFibLucasTerm_one_one_ne_sub`,
  `tendsto_paperFibLucasTerm_atTop`, `not_summable_paperFibLucasTerm`,
  `not_hasSum_paperFibLucasTerm`, `exists_pos_nat_not_hasSum_paperFibLucasTerm`.
* Sharp convergent dyadic telescoping companions: `repairedFibLucasTerm`, `repairedFibLucasTele`,
  `repairedFibLucasTerm_eq_sub`, `sum_Icc_repairedFibLucasTerm`,
  `tendsto_repairedFibLucasTele_zero`, `hasSum_repairedFibLucasTerm`, `tsum_repairedFibLucasTerm`,
  `repairedLucasPowTwoTerm`, `repairedLucasPowTwoTerm_eq_div_fib_sq`,
  `repairedLucasPowTwoTerm_eq_sub`, `hasSum_repairedLucasPowTwoTerm`,
  `tsum_repairedLucasPowTwoTerm`.

## Formalization Notes

In `\label{fiblucasn1}` and `\label{eq0fiblucasn1}` (`Main.tex:710–748`), for every $m \ge 1$ the
literal summands $a_k = 2^k F_{2^k m} / (L_{2^k m} + L_{2^k m}^{-1})$ satisfy $a_k \to +\infty$
rather than $a_k = T_k - T_{k+1}$ (at $m = 1$, $a_1 = 3/5 \ne -1 = T_1 - T_2$), so the literal
series is not summable and does not converge to $2 F_{2m} / (L_{2m} - L_{2m}^{-1})$
(`not_summable_paperFibLucasTerm`, `not_hasSum_paperFibLucasTerm`, witnessed at $m = 1$ by
`exists_pos_nat_not_hasSum_paperFibLucasTerm`). Using $F_{2n} = F_n L_n$ and
$L_{2n} = L_n^2 - 2$, we prove both convergent dyadic telescoping series
$\sum_{k=1}^\infty \frac{L_{2^k m} + 2 L_{2^k m}^{-1}}{2^{k+1} F_{2^k m}} = \frac{L_{2m}}{2 F_{2m}}$
and $\sum_{k=1}^\infty \frac{2^k}{L_{2^k m} - 4 L_{2^k m}^{-1}} = \frac{2}{L_{2m} - 2}$ for all
$m \ge 1$.
-/

public section

namespace LucasSequence

@[expose] def lucasU {R : Type*} [CommRing R] (P Q : R) : ℕ → R
  | 0 => 0
  | 1 => 1
  | n + 2 => P * lucasU P Q (n + 1) - Q * lucasU P Q n

@[expose] def lucasV {R : Type*} [CommRing R] (P Q : R) : ℕ → R
  | 0 => 2
  | 1 => P
  | n + 2 => P * lucasV P Q (n + 1) - Q * lucasV P Q n

private lemma lucasU_add_two {R : Type*} [CommRing R] (P Q : R) (n : ℕ) :
    lucasU P Q (n + 2) = P * lucasU P Q (n + 1) - Q * lucasU P Q n := rfl

@[simp] private lemma lucasV_zero {R : Type*} [CommRing R] (P Q : R) : lucasV P Q 0 = 2 := rfl

@[simp] private lemma lucasV_one {R : Type*} [CommRing R] (P Q : R) : lucasV P Q 1 = P := rfl

private lemma lucasV_add_two {R : Type*} [CommRing R] (P Q : R) (n : ℕ) :
    lucasV P Q (n + 2) = P * lucasV P Q (n + 1) - Q * lucasV P Q n := rfl

private lemma lucasV_eq_add_pow {R : Type*} [CommRing R] (α β : R) (n : ℕ) :
    lucasV (α + β) (α * β) n = α ^ n + β ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp; ring
  | one => simp
  | more k ih0 ih1 => rw [lucasV_add_two, ih1, ih0]; ring

private lemma lucasU_one_neg_one_eq_fib {R : Type*} [CommRing R] (n : ℕ) :
    lucasU (1 : R) (-1) n = (Nat.fib n : R) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [lucasU]
  | one => simp [lucasU]
  | more k ih0 ih1 => rw [lucasU_add_two, ih1, ih0, Nat.fib_add_two, Nat.cast_add]; ring

private lemma lucasU_add_succ {R : Type*} [CommRing R] (P Q : R) (m n : ℕ) :
    lucasU P Q (m + n + 1) =
      lucasU P Q (m + 1) * lucasU P Q (n + 1) - Q * lucasU P Q m * lucasU P Q n := by
  induction m using Nat.twoStepInduction with
  | zero => simp [lucasU]
  | one =>
    have h2 : lucasU P Q (1 + 1) = P := by simp [lucasU]
    have h1 : lucasU P Q 1 = 1 := rfl
    rw [show 1 + n + 1 = n + 2 by omega, lucasU_add_two, h2, h1]; ring
  | more k ih0 ih1 =>
    rw [show k + 2 + n + 1 = (k + n + 1) + 2 by omega, lucasU_add_two,
      show k + n + 1 + 1 = k + 1 + n + 1 by omega, ih1, ih0,
      show k + 1 + 1 = k + 2 by omega, show k + 2 + 1 = (k + 1) + 2 by omega,
      lucasU_add_two, lucasU_add_two, show k + 1 + 1 = k + 2 by omega, lucasU_add_two]
    ring

private lemma lucasV_eq_two_mul_lucasU_succ_sub {R : Type*} [CommRing R] (P Q : R) (n : ℕ) :
    lucasV P Q n = 2 * lucasU P Q (n + 1) - P * lucasU P Q n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [lucasU, lucasV]
  | one => simp [lucasU, lucasV]; ring
  | more k ih0 ih1 =>
    rw [lucasV_add_two, ih1, ih0, show k + 1 + 1 = k + 2 by omega,
      show k + 2 + 1 = (k + 1) + 2 by omega, lucasU_add_two, lucasU_add_two,
      show k + 1 + 1 = k + 2 by omega, lucasU_add_two]
    ring

private lemma lucasU_two_mul {R : Type*} [CommRing R] (P Q : R) (n : ℕ) :
    lucasU P Q (2 * n) = lucasU P Q n * lucasV P Q n := by
  cases n with
  | zero => simp [lucasU]
  | succ k =>
    rw [show 2 * (k + 1) = k + (k + 1) + 1 by omega, lucasU_add_succ,
      lucasV_eq_two_mul_lucasU_succ_sub, lucasU_add_two]
    ring

private lemma lucasU_sq_sub {R : Type*} [CommRing R] (P Q : R) (n : ℕ) :
    lucasU P Q (n + 1) ^ 2 - P * lucasU P Q (n + 1) * lucasU P Q n + Q * lucasU P Q n ^ 2 =
      Q ^ n := by
  induction n with
  | zero => simp [lucasU]
  | succ k ih =>
    rw [lucasU_add_two, pow_succ Q k, ← ih]
    ring

private lemma lucasV_two_mul {R : Type*} [CommRing R] (P Q : R) (n : ℕ) :
    lucasV P Q (2 * n) = lucasV P Q n ^ 2 - 2 * Q ^ n := by
  cases n with
  | zero => simp [lucasV]; ring
  | succ k =>
    rw [lucasV_eq_two_mul_lucasU_succ_sub, lucasV_eq_two_mul_lucasU_succ_sub,
      ← lucasU_sq_sub P Q (k + 1), show 2 * (k + 1) + 1 = (k + 1) + (k + 1) + 1 by omega,
      lucasU_add_succ, lucasU_two_mul, lucasV_eq_two_mul_lucasU_succ_sub]
    ring

private lemma lucasV_sq_sub_disc_mul_lucasU_sq {R : Type*} [CommRing R] (P Q : R) (n : ℕ) :
    lucasV P Q n ^ 2 - (P ^ 2 - 4 * Q) * lucasU P Q n ^ 2 = 4 * Q ^ n := by
  rw [lucasV_eq_two_mul_lucasU_succ_sub, ← lucasU_sq_sub P Q n]
  ring

end LucasSequence

namespace Papers.arxiv_2601_06150

/-! ### 1. Classical Lucas sequence and doubling identities -/

/-- The classical Lucas sequence $(L_n)_{n \ge 0}$, defined by $L_0 = 2$, $L_1 = 1$, and
$L_{n+2} = L_{n+1} + L_n$. -/
@[expose] def lucasNum : ℕ → ℕ
  | 0 => 2
  | 1 => 1
  | n + 2 => lucasNum (n + 1) + lucasNum n

/-- Recursive unfolding equation for `lucasNum`. -/
theorem lucasNum_def (n : ℕ) :
    lucasNum n = match n with
      | 0 => 2 | 1 => 1 | k + 2 => lucasNum (k + 1) + lucasNum k := by
  cases n with | zero => rfl | succ k => cases k <;> rfl

/-- Initial Lucas number $L_0 = 2$. -/
@[simp, grind =] theorem lucasNum_zero : lucasNum 0 = 2 := rfl

/-- Initial Lucas number $L_1 = 1$. -/
@[simp, grind =] theorem lucasNum_one : lucasNum 1 = 1 := rfl

/-- Two-step recurrence $L_{n+2} = L_{n+1} + L_n$. -/
@[simp, grind =] theorem lucasNum_add_two (n : ℕ) :
    lucasNum (n + 2) = lucasNum (n + 1) + lucasNum n := rfl

/-- Identification of `(lucasNum n : R)` with the second-kind Lucas sequence
`LucasSequence.lucasV 1 (-1) n` over any commutative ring `R`. -/
@[simp]
theorem coe_lucasNum_eq_lucasV {R : Type*} [CommRing R] (n : ℕ) :
    (lucasNum n : R) = LucasSequence.lucasV (1 : R) (-1) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih0 ih1 =>
    rw [lucasNum_add_two, Nat.cast_add, LucasSequence.lucasV_add_two, ih1, ih0]; ring

/-- Bridge from `(lucasNum n : ℤ)` to `LucasSequence.lucasV 1 (-1) n`. -/
theorem intCast_lucasNum_eq_lucasV (n : ℕ) :
    (lucasNum n : ℤ) = LucasSequence.lucasV 1 (-1) n := coe_lucasNum_eq_lucasV n

/-- Binet's formula for Lucas numbers: $L_n = \varphi^n + \bar{\varphi}^n$. -/
theorem coe_lucasNum_eq (n : ℕ) :
    (lucasNum n : ℝ) = Real.goldenRatio ^ n + Real.goldenConj ^ n := by
  have hbinet := LucasSequence.lucasV_eq_add_pow Real.goldenRatio Real.goldenConj n
  rw [Real.goldenRatio_add_goldenConj, Real.goldenRatio_mul_goldenConj] at hbinet
  rw [coe_lucasNum_eq_lucasV, hbinet]

/-- Every Lucas number is at least `1`. -/
theorem one_le_lucasNum (n : ℕ) : 1 ≤ lucasNum n := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more k ih0 ih1 => rw [lucasNum_add_two]; omega

/-- For $n \ge 2$, the $n$-th Lucas number satisfies $3 \le L_n$. -/
theorem three_le_lucasNum {n : ℕ} (hn : 2 ≤ n) : 3 ≤ lucasNum n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction k with
  | zero => decide
  | succ m _ =>
    rcases m with _ | j
    · decide
    · rw [show 2 + (j + 1 + 1) = (2 + j) + 2 by omega, lucasNum_add_two,
        show (2 + j) + 1 = 2 + (j + 1) by omega]
      have := one_le_lucasNum (2 + j); omega

/-- Fibonacci–Lucas doubling identity $F_{2n} = F_n L_n$ for all $n \in \mathbb{N}$. -/
theorem fib_two_mul_eq_mul_lucasNum (n : ℕ) : Nat.fib (2 * n) = Nat.fib n * lucasNum n := by
  have h := LucasSequence.lucasU_two_mul (1 : ℤ) (-1) n
  rw [LucasSequence.lucasU_one_neg_one_eq_fib, LucasSequence.lucasU_one_neg_one_eq_fib,
    ← coe_lucasNum_eq_lucasV] at h
  exact_mod_cast h

/-- Even-index Lucas doubling identity: if $n$ is even, then $L_{2n} = L_n^2 - 2$ in
$\mathbb{R}$. -/
theorem coe_lucasNum_two_mul_of_even {n : ℕ} (hn : Even n) :
    (lucasNum (2 * n) : ℝ) = (lucasNum n : ℝ) ^ 2 - 2 := by
  rw [coe_lucasNum_eq_lucasV, coe_lucasNum_eq_lucasV, LucasSequence.lucasV_two_mul,
    hn.neg_one_pow, mul_one]

/-- Even-index Lucas–Fibonacci discriminant identity: if $n$ is even, then
$L_n^2 - 4 = 5 F_n^2$ in $\mathbb{R}$. -/
theorem coe_lucasNum_sq_sub_four_of_even {n : ℕ} (hn : Even n) :
    (lucasNum n : ℝ) ^ 2 - 4 = 5 * (Nat.fib n : ℝ) ^ 2 := by
  have h := LucasSequence.lucasV_sq_sub_disc_mul_lucasU_sq (1 : ℝ) (-1) n
  rw [← coe_lucasNum_eq_lucasV, LucasSequence.lucasU_one_neg_one_eq_fib, hn.neg_one_pow] at h
  linarith

/-! ### 2. Divergence of the literal Fibonacci–Lucas series -/

/-- Literal series term $a_k = \frac{2^k F_{2^k m}}{L_{2^k m} + L_{2^k m}^{-1}}$ printed in
the source statement of the Fibonacci–Lucas telescoping theorem. -/
noncomputable def paperFibLucasTerm (m k : ℕ) : ℝ :=
  (2 : ℝ) ^ k * (Nat.fib (2 ^ k * m) : ℝ) /
    ((lucasNum (2 ^ k * m) : ℝ) + ((lucasNum (2 ^ k * m) : ℝ))⁻¹)

/-- Definitional unfolding of `paperFibLucasTerm`. -/
theorem paperFibLucasTerm_def (m k : ℕ) :
    paperFibLucasTerm m k = (2 : ℝ) ^ k * (Nat.fib (2 ^ k * m) : ℝ) /
      ((lucasNum (2 ^ k * m) : ℝ) + ((lucasNum (2 ^ k * m) : ℝ))⁻¹) := by rfl

/-- Literal candidate telescoping term $T_k = \frac{2^k F_{2^k m}}{L_{2^k m} - L_{2^k m}^{-1}}$
printed in the source proof of the Fibonacci–Lucas telescoping theorem. -/
noncomputable def paperFibLucasTele (m k : ℕ) : ℝ :=
  (2 : ℝ) ^ k * (Nat.fib (2 ^ k * m) : ℝ) /
    ((lucasNum (2 ^ k * m) : ℝ) - ((lucasNum (2 ^ k * m) : ℝ))⁻¹)

/-- Definitional unfolding of `paperFibLucasTele`. -/
theorem paperFibLucasTele_def (m k : ℕ) :
    paperFibLucasTele m k = (2 : ℝ) ^ k * (Nat.fib (2 ^ k * m) : ℝ) /
      ((lucasNum (2 ^ k * m) : ℝ) - ((lucasNum (2 ^ k * m) : ℝ))⁻¹) := by rfl

/-- At $m = 1, k = 1$, `paperFibLucasTerm 1 1 = 3 / 5`. -/
theorem paperFibLucasTerm_one_one : paperFibLucasTerm 1 1 = 3 / 5 := by
  rw [paperFibLucasTerm_def, show 2 ^ 1 * 1 = 2 from rfl, show lucasNum 2 = 3 from rfl,
    show Nat.fib 2 = 1 from rfl]; norm_num

/-- At $m = 1, k = 2$, `paperFibLucasTerm 1 2 = 42 / 25`. -/
theorem paperFibLucasTerm_one_two : paperFibLucasTerm 1 2 = 42 / 25 := by
  rw [paperFibLucasTerm_def, show 2 ^ 2 * 1 = 4 from rfl, show lucasNum 4 = 7 from rfl,
    show Nat.fib 4 = 3 from rfl]; norm_num

/-- At $m = 1, k = 1$, `paperFibLucasTele 1 1 = 3 / 4`. -/
theorem paperFibLucasTele_one_one : paperFibLucasTele 1 1 = 3 / 4 := by
  rw [paperFibLucasTele_def, show 2 ^ 1 * 1 = 2 from rfl, show lucasNum 2 = 3 from rfl,
    show Nat.fib 2 = 1 from rfl]; norm_num

/-- At $m = 1, k = 2$, `paperFibLucasTele 1 2 = 7 / 4`. -/
theorem paperFibLucasTele_one_two : paperFibLucasTele 1 2 = 7 / 4 := by
  rw [paperFibLucasTele_def, show 2 ^ 2 * 1 = 4 from rfl, show lucasNum 4 = 7 from rfl,
    show Nat.fib 4 = 3 from rfl]; norm_num

/-- Counterexample to the telescoping relation $a_k = T_k - T_{k+1}$ at $m = 1, k = 1$:
$a_1 = 3/5$ whereas $T_1 - T_2 = -1$. -/
theorem paperFibLucasTerm_one_one_ne_sub :
    paperFibLucasTerm 1 1 ≠ paperFibLucasTele 1 1 - paperFibLucasTele 1 2 := by
  rw [paperFibLucasTerm_one_one, paperFibLucasTele_one_one, paperFibLucasTele_one_two]; norm_num

private lemma two_le_pow_mul {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) : 2 ≤ 2 ^ k * m := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  exact le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right 1 j))
    (Nat.le_mul_of_pos_right _ hm)

private lemma even_pow_mul {m k : ℕ} (hk : 1 ≤ k) : Even (2 ^ k * m) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [pow_add, pow_one, mul_assoc]; exact even_two_mul _

/-- For every positive integer $m \ge 1$, the literal sequence $k \mapsto a_{k+1}$ tends to
$+\infty$. -/
theorem tendsto_paperFibLucasTerm_atTop {m : ℕ} (hm : 1 ≤ m) :
    Filter.Tendsto (fun k : ℕ ↦ paperFibLucasTerm m (k + 1)) Filter.atTop Filter.atTop := by
  have hbound : ∀ k : ℕ, (2 : ℝ) ^ (k + 1) / 5 ≤ paperFibLucasTerm m (k + 1) := fun k ↦ by
    set N := 2 ^ (k + 1) * m
    have hL3 : (3 : ℝ) ≤ (lucasNum N : ℝ) :=
      by exact_mod_cast three_le_lucasNum (two_le_pow_mul hm (by omega))
    have hLpos : (0 : ℝ) < (lucasNum N : ℝ) := by linarith
    have hdisc := coe_lucasNum_sq_sub_four_of_even (n := N) (even_pow_mul (by omega))
    have h5LF : (lucasNum N : ℝ) + ((lucasNum N : ℝ))⁻¹ ≤ 5 * (Nat.fib N : ℝ) := by
      have hsq : ((lucasNum N : ℝ) * ((lucasNum N : ℝ) + ((lucasNum N : ℝ))⁻¹)) ^ 2 ≤
          ((lucasNum N : ℝ) * (5 * (Nat.fib N : ℝ))) ^ 2 := by
        rw [show (lucasNum N : ℝ) * ((lucasNum N : ℝ) + ((lucasNum N : ℝ))⁻¹) =
          (lucasNum N : ℝ) ^ 2 + 1 by field_simp [hLpos.ne']]; nlinarith
      exact le_of_mul_le_mul_left (le_of_sq_le_sq hsq (by positivity)) hLpos
    rw [paperFibLucasTerm_def, div_le_div_iff₀ (by norm_num) (by positivity)]
    have : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
    nlinarith
  have hgeom : Filter.Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ (k + 1) / 5) Filter.atTop Filter.atTop :=
    (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2 / 5)
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).congr fun k ↦ by ring
  exact Filter.tendsto_atTop_mono hbound hgeom

/-- For every positive integer $m \ge 1$, the literal series $\sum_{k=0}^\infty a_{k+1}$ is not
summable. -/
theorem not_summable_paperFibLucasTerm {m : ℕ} (hm : 1 ≤ m) :
    ¬ Summable (fun k : ℕ ↦ paperFibLucasTerm m (k + 1)) := fun hsum ↦
  not_tendsto_nhds_of_tendsto_atTop (tendsto_paperFibLucasTerm_atTop hm) 0 hsum.tendsto_atTop_zero

/-- For every positive integer $m \ge 1$, the literal series $\sum_{k=0}^\infty a_{k+1}$ does not
have the claimed sum $\frac{2 F_{2m}}{L_{2m} - L_{2m}^{-1}}$. -/
theorem not_hasSum_paperFibLucasTerm {m : ℕ} (hm : 1 ≤ m) :
    ¬ HasSum (fun k : ℕ ↦ paperFibLucasTerm m (k + 1))
      (2 * (Nat.fib (2 * m) : ℝ) / ((lucasNum (2 * m) : ℝ) - ((lucasNum (2 * m) : ℝ))⁻¹)) :=
  fun h ↦ not_summable_paperFibLucasTerm hm h.summable

/-- Standing-hypothesis non-vacuity witness for the refutation of the literal Fibonacci–Lucas
series claim at $m = 1$. -/
theorem exists_pos_nat_not_hasSum_paperFibLucasTerm :
    ∃ m : ℕ, 1 ≤ m ∧ ¬ Summable (fun k : ℕ ↦ paperFibLucasTerm m (k + 1)) ∧
      ¬ HasSum (fun k : ℕ ↦ paperFibLucasTerm m (k + 1))
        (2 * (Nat.fib (2 * m) : ℝ) / ((lucasNum (2 * m) : ℝ) - ((lucasNum (2 * m) : ℝ))⁻¹)) :=
  ⟨1, le_rfl, not_summable_paperFibLucasTerm le_rfl, not_hasSum_paperFibLucasTerm le_rfl⟩

/-! ### 3. Convergent dyadic Fibonacci–Lucas telescoping series -/

/-- First sharp dyadic Fibonacci–Lucas telescoping summand:
$\frac{L_{2^k m} + 2 L_{2^k m}^{-1}}{2^{k+1} F_{2^k m}}$. -/
noncomputable def repairedFibLucasTerm (m k : ℕ) : ℝ :=
  ((lucasNum (2 ^ k * m) : ℝ) + 2 * ((lucasNum (2 ^ k * m) : ℝ))⁻¹) /
    ((2 : ℝ) ^ (k + 1) * (Nat.fib (2 ^ k * m) : ℝ))

/-- Definitional unfolding of `repairedFibLucasTerm`. -/
theorem repairedFibLucasTerm_def (m k : ℕ) :
    repairedFibLucasTerm m k =
      ((lucasNum (2 ^ k * m) : ℝ) + 2 * ((lucasNum (2 ^ k * m) : ℝ))⁻¹) /
        ((2 : ℝ) ^ (k + 1) * (Nat.fib (2 ^ k * m) : ℝ)) := by rfl

/-- Telescoping potential $\widetilde{T}_k = \frac{L_{2^k m}}{2^k F_{2^k m}}$ for
`repairedFibLucasTerm`. -/
noncomputable def repairedFibLucasTele (m k : ℕ) : ℝ :=
  (lucasNum (2 ^ k * m) : ℝ) / ((2 : ℝ) ^ k * (Nat.fib (2 ^ k * m) : ℝ))

/-- Definitional unfolding of `repairedFibLucasTele`. -/
theorem repairedFibLucasTele_def (m k : ℕ) :
    repairedFibLucasTele m k =
      (lucasNum (2 ^ k * m) : ℝ) / ((2 : ℝ) ^ k * (Nat.fib (2 ^ k * m) : ℝ)) := by rfl

/-- Exact telescoping identity
`repairedFibLucasTerm m k = repairedFibLucasTele m k - repairedFibLucasTele m (k + 1)`
for all $m \ge 1$ and $k \ge 1$. -/
theorem repairedFibLucasTerm_eq_sub {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    repairedFibLucasTerm m k = repairedFibLucasTele m k - repairedFibLucasTele m (k + 1) := by
  rw [repairedFibLucasTerm_def, repairedFibLucasTele_def, repairedFibLucasTele_def,
    show 2 ^ (k + 1) * m = 2 * (2 ^ k * m) by rw [pow_succ']; ring]
  generalize hN : 2 ^ k * m = N
  have hNpos : 0 < N := hN ▸ Nat.mul_pos (Nat.pos_of_ne_zero (by positivity)) hm
  have hNeven : Even N := hN ▸ even_pow_mul hk
  have hFpos : (Nat.fib N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.fib_pos.mpr hNpos).ne'
  have hLpos : (lucasNum N : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.pos_of_ne_zero (by have := one_le_lucasNum N; omega)).ne'
  have hF2 : (Nat.fib (2 * N) : ℝ) = (Nat.fib N : ℝ) * (lucasNum N : ℝ) :=
    by exact_mod_cast fib_two_mul_eq_mul_lucasNum N
  have hL2 := coe_lucasNum_two_mul_of_even hNeven
  have hpow : (2 : ℝ) ^ k ≠ 0 := by positivity
  rw [hF2, hL2, pow_succ' (2 : ℝ) k]; field_simp [hFpos, hLpos, hpow]; ring

/-- Unconditional finite partial-sum telescoping identity for `repairedFibLucasTerm` when
$1 \le n$. -/
theorem sum_Icc_repairedFibLucasTerm {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, repairedFibLucasTerm m k =
      repairedFibLucasTele m 1 - repairedFibLucasTele m (n + 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn; clear hn
  induction j with
  | zero => simp [repairedFibLucasTerm_eq_sub hm le_rfl]
  | succ j ih =>
    have hIcc : Finset.Icc 1 (1 + (j + 1)) = insert (1 + (j + 1)) (Finset.Icc 1 (1 + j)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), ih, show 1 + (j + 1) = 1 + j + 1 by omega,
      repairedFibLucasTerm_eq_sub hm (by omega)]; ring

/-- The telescoping potential `repairedFibLucasTele m` tends to `0` as $k \to \infty$ for every
$m \ge 1$. -/
theorem tendsto_repairedFibLucasTele_zero {m : ℕ} (hm : 1 ≤ m) :
    Filter.Tendsto (repairedFibLucasTele m) Filter.atTop (nhds 0) := by
  have hmaj : Filter.Tendsto (fun k : ℕ ↦ 3 * (1 / 2 : ℝ) ^ k) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
      (by norm_num) (by norm_num)).const_mul 3
  refine squeeze_zero' (Filter.Eventually.of_forall fun k ↦ by
      rw [repairedFibLucasTele_def]; positivity) ?_ hmaj
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  rw [repairedFibLucasTele_def]
  set N := 2 ^ k * m
  have hN2 : 2 ≤ N := two_le_pow_mul hm hk
  have hFpos : (0 : ℝ) < (Nat.fib N : ℝ) := Nat.cast_pos.mpr (Nat.fib_pos.mpr (by omega))
  have hdisc := coe_lucasNum_sq_sub_four_of_even (n := N) (even_pow_mul hk)
  have hLF : (lucasNum N : ℝ) ≤ 3 * (Nat.fib N : ℝ) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have : (1 : ℝ) ≤ (Nat.fib N : ℝ) := Nat.one_le_cast.mpr (Nat.fib_pos.mpr (by omega))
    nlinarith
  calc (lucasNum N : ℝ) / ((2 : ℝ) ^ k * (Nat.fib N : ℝ))
    _ ≤ (3 * (Nat.fib N : ℝ)) / ((2 : ℝ) ^ k * (Nat.fib N : ℝ)) :=
      div_le_div_of_nonneg_right hLF (by positivity)
    _ = 3 * (1 / 2 : ℝ) ^ k := by rw [one_div, inv_pow]; field_simp [hFpos.ne']

/-- Convergent reciprocal dyadic Fibonacci–Lucas telescoping series: for every $m \ge 1$,
$\sum_{k=0}^\infty \frac{L_{2^{k+1} m} + 2 L_{2^{k+1} m}^{-1}}{2^{k+2} F_{2^{k+1} m}}
= \frac{L_{2m}}{2 F_{2m}}$. -/
theorem hasSum_repairedFibLucasTerm {m : ℕ} (hm : 1 ≤ m) :
    HasSum (fun k : ℕ ↦ repairedFibLucasTerm m (k + 1))
      ((lucasNum (2 * m) : ℝ) / (2 * (Nat.fib (2 * m) : ℝ))) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ by rw [repairedFibLucasTerm_def]; positivity)]
  have htele : ∀ n : ℕ, ∑ k ∈ Finset.range n, repairedFibLucasTerm m (k + 1) =
      repairedFibLucasTele m 1 - repairedFibLucasTele m (n + 1) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih, repairedFibLucasTerm_eq_sub hm (by omega)]; ring
  have hT1 : repairedFibLucasTele m 1 =
      (lucasNum (2 * m) : ℝ) / (2 * (Nat.fib (2 * m) : ℝ)) := by simp [repairedFibLucasTele_def]
  have hlim : Filter.Tendsto
      (fun n : ℕ ↦ repairedFibLucasTele m 1 - repairedFibLucasTele m (n + 1))
      Filter.atTop (nhds ((lucasNum (2 * m) : ℝ) / (2 * (Nat.fib (2 * m) : ℝ)))) := by
    simpa [hT1] using (tendsto_const_nhds (x := repairedFibLucasTele m 1)).sub
      ((tendsto_repairedFibLucasTele_zero hm).comp (Filter.tendsto_add_atTop_nat 1))
  exact hlim.congr fun n ↦ (htele n).symm

/-- Closed-form infinite sum `∑' k, repairedFibLucasTerm m (k + 1)` for every $m \ge 1$. -/
theorem tsum_repairedFibLucasTerm {m : ℕ} (hm : 1 ≤ m) :
    (∑' k : ℕ, repairedFibLucasTerm m (k + 1)) =
      (lucasNum (2 * m) : ℝ) / (2 * (Nat.fib (2 * m) : ℝ)) :=
  (hasSum_repairedFibLucasTerm hm).tsum_eq

/-- Second sharp dyadic Lucas–Fibonacci telescoping summand with $2^k$ numerator:
$\frac{2^k}{L_{2^k m} - 4 L_{2^k m}^{-1}}$. -/
noncomputable def repairedLucasPowTwoTerm (m k : ℕ) : ℝ :=
  (2 : ℝ) ^ k / ((lucasNum (2 ^ k * m) : ℝ) - 4 * ((lucasNum (2 ^ k * m) : ℝ))⁻¹)

/-- Definitional unfolding of `repairedLucasPowTwoTerm`. -/
theorem repairedLucasPowTwoTerm_def (m k : ℕ) :
    repairedLucasPowTwoTerm m k =
      (2 : ℝ) ^ k / ((lucasNum (2 ^ k * m) : ℝ) - 4 * ((lucasNum (2 ^ k * m) : ℝ))⁻¹) := by rfl

/-- Equivalent Fibonacci-denominator representation
$\frac{2^k}{L_{2^k m} - 4 L_{2^k m}^{-1}} = \frac{2^k L_{2^k m}}{5 F_{2^k m}^2}$
for all $m \ge 1$ and $k \ge 1$. -/
theorem repairedLucasPowTwoTerm_eq_div_fib_sq {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    repairedLucasPowTwoTerm m k =
      (2 : ℝ) ^ k * (lucasNum (2 ^ k * m) : ℝ) / (5 * (Nat.fib (2 ^ k * m) : ℝ) ^ 2) := by
  rw [repairedLucasPowTwoTerm_def]
  generalize hN : 2 ^ k * m = N
  have hN2 : 2 ≤ N := hN ▸ two_le_pow_mul hm hk
  have hNeven : Even N := hN ▸ even_pow_mul hk
  have hL3 : (3 : ℝ) ≤ (lucasNum N : ℝ) := by exact_mod_cast three_le_lucasNum hN2
  have hLne : (lucasNum N : ℝ) ≠ 0 := by linarith
  have hFne : (Nat.fib N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.fib_pos.mpr (by omega)).ne'
  have hden : (lucasNum N : ℝ) - 4 * ((lucasNum N : ℝ))⁻¹ =
      (5 * (Nat.fib N : ℝ) ^ 2) / (lucasNum N : ℝ) := by
    rw [← coe_lucasNum_sq_sub_four_of_even hNeven]; field_simp [hLne]
  rw [hden]; field_simp [hLne, hFne]

/-- Exact dyadic telescoping identity
$\frac{2^k}{L_{2^k m} - 4 L_{2^k m}^{-1}}
= \frac{2^k}{L_{2^k m} - 2} - \frac{2^{k+1}}{L_{2^{k+1} m} - 2}$
for all $m \ge 1$ and $k \ge 1$. -/
theorem repairedLucasPowTwoTerm_eq_sub {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    repairedLucasPowTwoTerm m k =
      (2 : ℝ) ^ k / ((lucasNum (2 ^ k * m) : ℝ) - 2) -
        (2 : ℝ) ^ (k + 1) / ((lucasNum (2 ^ (k + 1) * m) : ℝ) - 2) := by
  rw [repairedLucasPowTwoTerm_def, show 2 ^ (k + 1) * m = 2 * (2 ^ k * m) by rw [pow_succ']; ring]
  generalize hN : 2 ^ k * m = N
  have hN2 : 2 ≤ N := hN ▸ two_le_pow_mul hm hk
  have hNeven : Even N := hN ▸ even_pow_mul hk
  have hL3 : (3 : ℝ) ≤ (lucasNum N : ℝ) := by exact_mod_cast three_le_lucasNum hN2
  have hLne : (lucasNum N : ℝ) ≠ 0 := by linarith
  have hLm2 : (lucasNum N : ℝ) - 2 ≠ 0 := by linarith
  have hLp2 : (lucasNum N : ℝ) + 2 ≠ 0 := by linarith
  have hL2m2 : (lucasNum (2 * N) : ℝ) - 2 = ((lucasNum N : ℝ) - 2) * ((lucasNum N : ℝ) + 2) := by
    rw [coe_lucasNum_two_mul_of_even hNeven]; ring
  rw [hL2m2, pow_succ' (2 : ℝ) k, show (lucasNum N : ℝ) - 4 * ((lucasNum N : ℝ))⁻¹ =
    (((lucasNum N : ℝ) - 2) * ((lucasNum N : ℝ) + 2)) / (lucasNum N : ℝ) by
    field_simp [hLne]; ring]; field_simp [hLne, hLm2, hLp2]; ring

/-- Convergent $2^k$-numerator Lucas–Fibonacci telescoping series: for every $m \ge 1$,
$\sum_{k=0}^\infty \frac{2^{k+1}}{L_{2^{k+1} m} - 4 L_{2^{k+1} m}^{-1}}
= \frac{2}{L_{2m} - 2}$. -/
theorem hasSum_repairedLucasPowTwoTerm {m : ℕ} (hm : 1 ≤ m) :
    HasSum (fun k : ℕ ↦ repairedLucasPowTwoTerm m (k + 1))
      (2 / ((lucasNum (2 * m) : ℝ) - 2)) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg fun k ↦ by
    rw [repairedLucasPowTwoTerm_eq_div_fib_sq hm (by omega)]; positivity]
  set U : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ k / ((lucasNum (2 ^ k * m) : ℝ) - 2)
  have htele : ∀ n : ℕ, ∑ k ∈ Finset.range n, repairedLucasPowTwoTerm m (k + 1) =
      U 1 - U (n + 1) := fun n ↦ by
    induction n with
    | zero => simp [U]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, repairedLucasPowTwoTerm_eq_sub hm (by omega)]; dsimp [U]; ring
  have hlow : ∀ j : ℕ, (3 : ℝ) ^ j + 2 ≤ (lucasNum (2 ^ (j + 1) * m) : ℝ) := fun j ↦ by
    induction j with
    | zero =>
      have h3 : (3 : ℝ) ≤ (lucasNum (2 ^ 1 * m) : ℝ) :=
        by exact_mod_cast three_le_lucasNum (two_le_pow_mul hm le_rfl)
      norm_num at h3 ⊢; linarith
    | succ j ih =>
      rw [show 2 ^ (j + 2) * m = 2 * (2 ^ (j + 1) * m) by rw [pow_succ' 2 (j + 1)]; ring,
        coe_lucasNum_two_mul_of_even (even_pow_mul (by omega)), pow_succ']
      have : (1 : ℝ) ≤ (3 : ℝ) ^ j := one_le_pow₀ (by norm_num)
      have := pow_le_pow_left₀ (by positivity) ih 2; nlinarith
  have hmaj : Filter.Tendsto (fun n : ℕ ↦ (2 / 3 : ℝ) ^ n * 2) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 / 3 : ℝ))
      (by norm_num) (by norm_num)).mul_const 2
  have hU0 : Filter.Tendsto (fun n : ℕ ↦ U (n + 1)) Filter.atTop (nhds 0) := by
    refine squeeze_zero' (Filter.Eventually.of_forall fun n ↦ ?_)
      (Filter.Eventually.of_forall fun n ↦ ?_) hmaj
    · have := hlow n; have : (0 : ℝ) < (3 : ℝ) ^ n := by positivity
      exact div_nonneg (by positivity) (by linarith)
    · have := hlow n; have hpos3 : (0 : ℝ) < (3 : ℝ) ^ n := by positivity
      calc (2 : ℝ) ^ (n + 1) / ((lucasNum (2 ^ (n + 1) * m) : ℝ) - 2)
        _ ≤ (2 : ℝ) ^ (n + 1) / (3 : ℝ) ^ n :=
          div_le_div_of_nonneg_left (by positivity) hpos3 (by linarith)
        _ = (2 / 3 : ℝ) ^ n * 2 := by rw [pow_succ, div_pow]; field_simp [hpos3.ne']
  have hU1 : U 1 = 2 / ((lucasNum (2 * m) : ℝ) - 2) := by simp [U]
  have hlim : Filter.Tendsto (fun n : ℕ ↦ U 1 - U (n + 1)) Filter.atTop
      (nhds (2 / ((lucasNum (2 * m) : ℝ) - 2))) := by
    simpa [hU1] using (tendsto_const_nhds (x := U 1)).sub hU0
  exact hlim.congr fun n ↦ (htele n).symm

/-- Closed-form infinite sum `∑' k, repairedLucasPowTwoTerm m (k + 1)` for every $m \ge 1$. -/
theorem tsum_repairedLucasPowTwoTerm {m : ℕ} (hm : 1 ≤ m) :
    (∑' k : ℕ, repairedLucasPowTwoTerm m (k + 1)) = 2 / ((lucasNum (2 * m) : ℝ) - 2) :=
  (hasSum_repairedLucasPowTwoTerm hm).tsum_eq

end Papers.arxiv_2601_06150
