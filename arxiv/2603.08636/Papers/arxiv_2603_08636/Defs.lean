module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitaly M. Khamitov, Dmitriy Dmitrishin,
   Alexander Stokolos, Daniel Gray, "Convolved Numbers of $k$-sections of the Fibonacci
   Sequence: Properties, Consequences", arXiv:2603.08636v2, https://arxiv.org/abs/2603.08636.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Data.Nat.Zeckendorf
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# Core Definitions for Convolved $k$-Sections of the Fibonacci Sequence

This module defines the $k$-sections $\Phi_{n,k} = F_{nk}/F_k$ of the Fibonacci sequence,
the convolved Fibonacci numbers $F_n^{(s)}$, and the convolved $k$-sections $\Phi_{n,k}^{(s)}$
on top of `Nat.fib` and `Nat.lucas`, together with their foundational recurrences, initial
values, Binet-type formulas, and numerical tables.

## Main declarations

- `Papers.arxiv_2603_08636.coe_lucas_eq`: Binet's formula
  $(L_n : \mathbb{R}) = \varphi^n + \psi^n$ for `Nat.lucas`.
- `Papers.arxiv_2603_08636.fibSection`: the $k$-section $\Phi_{n,k} = F_{nk} / F_k$.
- `Papers.arxiv_2603_08636.fibSection_add_two`: the second-order recurrence
  $\Phi_{n+2,k} = L_k \Phi_{n+1,k} - (-1)^k \Phi_{n,k}$ for $k \ge 1$.
- `Papers.arxiv_2603_08636.convolvedFib`: the $s$-fold convolved Fibonacci numbers $F_n^{(s)}$.
- `Papers.arxiv_2603_08636.convolvedFibSection`: the $s$-fold convolved $k$-sections
  $\Phi_{n,k}^{(s)}$.

## Source correspondence

Formalizes Section 2 (`\eqref{eq1}`, `\eqref{eq2}`, `\eqref{eq4}`, `\eqref{eq5}`, and Tables
1–2), the Lucas Binet formula (`\eqref{eq7}` in Section 3), and Table 3 of `arXiv:2603.08636v2`
(`Sequences__1_.tex`).

## Formalization Notes

- Equation `\eqref{eq7}` (`Sequences__1_.tex:231`) prints $L_n = \varphi^n - (-\varphi)^{-n}$ with a
  minus sign; `coe_lucas_eq` formalizes the corrected identity $L_n = \varphi^n + (-\varphi)^{-n}$.
- Inline text at `Sequences__1_.tex:421` prints $1476$ for $\Phi_{5,3}^{(1)}$; Table 3
  (`Sequences__1_.tex:443`) and `convolvedFibSection_table3_s1` verify the exact value $1475$.
-/

public section

namespace Papers.arxiv_2603_08636

open scoped goldenRatio

/-! ### Lucas sequence Binet formula -/

/-- Binet's formula for the Lucas sequence: $(L_n : \mathbb{R}) = \varphi^n + \psi^n$. -/
theorem coe_lucas_eq (n : ℕ) :
    (Nat.lucas n : ℝ) = Real.goldenRatio ^ n + Real.goldenConj ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num
  | one =>
    rw [Nat.lucas_one]
    push_cast
    rw [pow_one, pow_one, Real.goldenRatio_add_goldenConj]
  | more n ih1 ih2 =>
    rw [Nat.lucas_add_two]
    push_cast
    rw [ih1, ih2]
    have h1 : Real.goldenRatio ^ (n + 2) = Real.goldenRatio ^ n + Real.goldenRatio ^ (n + 1) := by
      rw [pow_add, Real.goldenRatio_sq]
      ring
    have h2 : Real.goldenConj ^ (n + 2) = Real.goldenConj ^ n + Real.goldenConj ^ (n + 1) := by
      rw [pow_add, Real.goldenConj_sq]
      ring
    linarith

/-- Binet's formula for Lucas numbers written in terms of $\varphi$ and $(-\varphi)^{-1}$. -/
theorem coe_lucas_eq_inv_goldenRatio (n : ℕ) :
    (Nat.lucas n : ℝ) = Real.goldenRatio ^ n + (-Real.goldenRatio)⁻¹ ^ n := by
  have hconj : Real.goldenConj = (-Real.goldenRatio)⁻¹ := by
    rw [inv_neg, Real.inv_goldenRatio, neg_neg]
  rw [coe_lucas_eq, hconj]

/-! ### $k$-sections of the Fibonacci sequence -/

/-- The $k$-section of the Fibonacci sequence, $\Phi_{n,k} = F_{nk} / F_k$. -/
def fibSection (n k : ℕ) : ℕ := Nat.fib (n * k) / Nat.fib k

/-- Unfolding equation for `fibSection`. -/
theorem fibSection_def (n k : ℕ) : fibSection n k = Nat.fib (n * k) / Nat.fib k := by
  rw [fibSection]

@[simp]
theorem fibSection_zero (k : ℕ) : fibSection 0 k = 0 := by simp [fibSection]

@[simp]
theorem fibSection_one {k : ℕ} (hk : 1 ≤ k) : fibSection 1 k = 1 := by
  rw [fibSection, one_mul, Nat.div_self (Nat.fib_pos.mpr (by omega))]

@[simp]
theorem fibSection_one_right (n : ℕ) : fibSection n 1 = Nat.fib n := by
  simp [fibSection]

/-- Exact divisibility identity $\Phi_{n,k} F_k = F_{nk}$. -/
theorem fibSection_mul_fib (n k : ℕ) :
    fibSection n k * Nat.fib k = Nat.fib (n * k) := by
  rw [fibSection]
  exact Nat.div_mul_cancel (Nat.fib_dvd k (n * k) (dvd_mul_left k n))

/-- Exact division identity $(\Phi_{n,k} : R) = (F_{nk} : R) / (F_k : R)$ in any
characteristic-zero semifield for $k \ge 1$. -/
theorem coe_fibSection_eq_div {R : Type*} [Semifield R] [CharZero R] (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (fibSection n k : R) = (Nat.fib (n * k) : R) / (Nat.fib k : R) := by
  have hfk : (Nat.fib k : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.fib_pos.mpr (by omega)).ne'
  rw [eq_div_iff hfk]
  exact_mod_cast fibSection_mul_fib n k

@[simp]
theorem fibSection_two {k : ℕ} (hk : 1 ≤ k) : fibSection 2 k = Nat.lucas k := by
  have hfk : 0 < Nat.fib k := Nat.fib_pos.mpr (by omega)
  rw [fibSection, Nat.fib_two_mul_eq_fib_mul_lucas, Nat.mul_div_cancel_left _ hfk]

/-- The $2$-section $\Phi_{n,2}$ equals $F_{2n}$. -/
theorem fibSection_two_right (n : ℕ) : fibSection n 2 = Nat.fib (2 * n) := by
  simp [fibSection, mul_comm]

/-- The $3$-section $\Phi_{n,3}$ equals $F_{3n} / 2$. -/
theorem fibSection_three_right (n : ℕ) : fibSection n 3 = Nat.fib (3 * n) / 2 := by
  have h3 : Nat.fib 3 = 2 := rfl
  simp [fibSection, h3, mul_comm]

/-- Second-order linear recurrence for the $k$-section $\Phi_{n,k}$ (`\eqref{eq2}`):
$\Phi_{n+2,k} = L_k \Phi_{n+1,k} - (-1)^k \Phi_{n,k}$ for all $k \ge 1$. -/
theorem fibSection_add_two (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (fibSection (n + 2) k : ℤ) =
      (Nat.lucas k : ℤ) * (fibSection (n + 1) k : ℤ) - (-1 : ℤ) ^ k * (fibSection n k : ℤ) := by
  have hfk : (Nat.fib k : ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr (Nat.fib_pos.mpr (by omega)).ne'
  apply mul_right_cancel₀ hfk
  have h0 : (fibSection n k : ℤ) * (Nat.fib k : ℤ) = (Nat.fib (n * k) : ℤ) := by
    exact_mod_cast fibSection_mul_fib n k
  have h1 : (fibSection (n + 1) k : ℤ) * (Nat.fib k : ℤ) = (Nat.fib ((n + 1) * k) : ℤ) := by
    exact_mod_cast fibSection_mul_fib (n + 1) k
  have h2 : (fibSection (n + 2) k : ℤ) * (Nat.fib k : ℤ) = (Nat.fib ((n + 2) * k) : ℤ) := by
    exact_mod_cast fibSection_mul_fib (n + 2) k
  rw [h2, sub_mul, mul_assoc, h1, mul_assoc, h0]
  apply Int.cast_injective (α := ℝ)
  push_cast
  simp only [Real.coe_fib_eq, coe_lucas_eq]
  have h5 : (√5 : ℝ) ≠ 0 := by positivity
  field_simp [h5]
  have hmul : φ ^ k * ψ ^ k = (-1 : ℝ) ^ k := by
    rw [← mul_pow, Real.goldenRatio_mul_goldenConj]
  have hp1 : φ ^ ((n + 1) * k) = φ ^ (n * k) * φ ^ k := by
    rw [← pow_add]; congr 1; ring
  have hp2 : φ ^ ((n + 2) * k) = φ ^ (n * k) * φ ^ k * φ ^ k := by
    rw [← pow_add, ← pow_add]; congr 1; ring
  have hq1 : ψ ^ ((n + 1) * k) = ψ ^ (n * k) * ψ ^ k := by
    rw [← pow_add]; congr 1; ring
  have hq2 : ψ ^ ((n + 2) * k) = ψ ^ (n * k) * ψ ^ k * ψ ^ k := by
    rw [← pow_add, ← pow_add]; congr 1; ring
  rw [hp1, hp2, hq1, hq2, ← hmul]
  ring

/-! ### Table 1 recurrences and initial values -/

/-- Table 1 row 3 recurrence for $F_{2n}$ (OEIS A001906): $F_{2(n+2)} = 3 F_{2(n+1)} - F_{2n}$. -/
theorem fib_two_mul_add_four (n : ℕ) :
    Nat.fib (2 * (n + 2)) = 3 * Nat.fib (2 * (n + 1)) - Nat.fib (2 * n) := by
  have h := fibSection_add_two n (k := 2) (by omega)
  have hl2 : Nat.lucas 2 = 3 := Nat.lucas_two
  simp only [fibSection_two_right, hl2] at h
  norm_num at h
  omega

/-- Table 1 row 4 recurrence for $F_{2n-1}$ (OEIS A001519):
$F_{2(n+2)-1} = 3 F_{2(n+1)-1} - F_{2n-1}$ for $n \ge 1$. -/
theorem fib_two_mul_sub_one_add_four {n : ℕ} (hn : 1 ≤ n) :
    Nat.fib (2 * (n + 2) - 1) = 3 * Nat.fib (2 * (n + 1) - 1) - Nat.fib (2 * n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show 2 * (1 + m + 2) - 1 = 2 * m + 5 by omega,
      show 2 * (1 + m + 1) - 1 = 2 * m + 3 by omega,
      show 2 * (1 + m) - 1 = 2 * m + 1 by omega]
  have h3 : Nat.fib (2 * m + 3) = Nat.fib (2 * m + 1) + Nat.fib (2 * m + 2) :=
    Nat.fib_add_two (n := 2 * m + 1)
  have h4 : Nat.fib (2 * m + 4) = Nat.fib (2 * m + 2) + Nat.fib (2 * m + 3) :=
    Nat.fib_add_two (n := 2 * m + 2)
  have h5 : Nat.fib (2 * m + 5) = Nat.fib (2 * m + 3) + Nat.fib (2 * m + 4) :=
    Nat.fib_add_two (n := 2 * m + 3)
  omega

/-- Table 1 row 5 recurrence for the $3$-section $\Phi_{n,3}$ (OEIS A001076):
$\Phi_{n+2,3} = 4 \Phi_{n+1,3} + \Phi_{n,3}$. -/
theorem fibSection_three_add_two (n : ℕ) :
    fibSection (n + 2) 3 = 4 * fibSection (n + 1) 3 + fibSection n 3 := by
  have h := fibSection_add_two n (k := 3) (by omega)
  have hl3 : Nat.lucas 3 = 4 := by simp [Nat.lucas_add_two]
  rw [hl3] at h
  norm_num at h
  omega

/-- Numerical verification of all five sequence rows ($n = 1, \dots, 10$) in Table 1: Fibonacci
(A000045), Lucas (A000032), $F_{2n}$ (A001906), $F_{2n-1}$ (A001519),
and the $3$-section $\Phi_{n,3}$ (A001076). -/
theorem table1_values :
    (List.range 10).map (fun i => Nat.fib (i + 1)) = [1, 1, 2, 3, 5, 8, 13, 21, 34, 55] ∧
    (List.range 10).map (fun i => Nat.lucas (i + 1)) = [1, 3, 4, 7, 11, 18, 29, 47, 76, 123] ∧
    (List.range 10).map (fun i => Nat.fib (2 * (i + 1))) =
      [1, 3, 8, 21, 55, 144, 377, 987, 2584, 6765] ∧
    (List.range 10).map (fun i => Nat.fib (2 * (i + 1) - 1)) =
      [1, 2, 5, 13, 34, 89, 233, 610, 1597, 4181] ∧
    (List.range 10).map (fun i => fibSection (i + 1) 3) =
      [1, 4, 17, 72, 305, 1292, 5473, 23184, 98209, 416020] := by
  refine ⟨by decide, ?_, by decide, by decide, by decide⟩
  simp [List.range_succ, Nat.lucas_one, Nat.lucas_add_two]

/-! ### Convolved Fibonacci numbers and convolved $k$-sections -/

/-- The $s$-fold convolved Fibonacci numbers $F_n^{(s)}$ (`\eqref{eq4}`), with $F_n^{(0)} = F_n$
and $F_n^{(s+1)} = \sum_{j=0}^{n-1} F_{j+1} F_{n-j}^{(s)}$. -/
def convolvedFib : ℕ → ℕ → ℕ
  | n, 0 => Nat.fib n
  | n, s + 1 => ∑ j ∈ Finset.range n, Nat.fib (j + 1) * convolvedFib (n - j) s

/-- Unfolding equation for `convolvedFib`. -/
theorem convolvedFib_def : convolvedFib = fun n s =>
    match s with
    | 0 => Nat.fib n
    | s + 1 => ∑ j ∈ Finset.range n, Nat.fib (j + 1) * convolvedFib (n - j) s := by
  ext n s; cases s <;> simp [convolvedFib]

@[simp]
theorem convolvedFib_zero_left (s : ℕ) : convolvedFib 0 s = 0 := by
  cases s <;> simp [convolvedFib]

@[simp]
theorem convolvedFib_zero_right (n : ℕ) : convolvedFib n 0 = Nat.fib n := by
  simp [convolvedFib]

/-- Recursive step $F_n^{(s+1)} = \sum_{j=0}^{n-1} F_{j+1} F_{n-j}^{(s)}$. -/
theorem convolvedFib_succ_right (n s : ℕ) :
    convolvedFib n (s + 1) = ∑ j ∈ Finset.range n, Nat.fib (j + 1) * convolvedFib (n - j) s := by
  simp [convolvedFib]

@[simp]
theorem convolvedFib_one_left (s : ℕ) : convolvedFib 1 s = 1 := by
  induction s with
  | zero => simp
  | succ s ih => simp [convolvedFib_succ_right, ih]

@[simp]
theorem convolvedFib_two_left (s : ℕ) : convolvedFib 2 s = s + 1 := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [convolvedFib_succ_right, Finset.sum_range_succ, Finset.sum_range_one]
    simp [ih]

/-- The $s$-fold convolved $k$-sections $\Phi_{n,k}^{(s)}$ (`\eqref{eq5}`), with
$\Phi_{n,k}^{(0)} = \Phi_{n,k}$ and
$\Phi_{n,k}^{(s+1)} = \sum_{j=0}^{n-1} \Phi_{j+1,k} \Phi_{n-j,k}^{(s)}$. -/
def convolvedFibSection (n k : ℕ) : ℕ → ℕ
  | 0 => fibSection n k
  | s + 1 => ∑ j ∈ Finset.range n, fibSection (j + 1) k * convolvedFibSection (n - j) k s

/-- Unfolding equation for `convolvedFibSection`. -/
theorem convolvedFibSection_def : convolvedFibSection = fun n k s =>
    match s with
    | 0 => fibSection n k
    | s + 1 => ∑ j ∈ Finset.range n, fibSection (j + 1) k * convolvedFibSection (n - j) k s := by
  ext n k s; cases s <;> simp [convolvedFibSection]

@[simp]
theorem convolvedFibSection_zero_left (k s : ℕ) : convolvedFibSection 0 k s = 0 := by
  cases s <;> simp [convolvedFibSection]

@[simp]
theorem convolvedFibSection_zero_right (n k : ℕ) :
    convolvedFibSection n k 0 = fibSection n k := by
  simp [convolvedFibSection]

/-- Recursive step $\Phi_{n,k}^{(s+1)} = \sum_{j=0}^{n-1} \Phi_{j+1,k} \Phi_{n-j,k}^{(s)}$. -/
theorem convolvedFibSection_succ_right (n k s : ℕ) :
    convolvedFibSection n k (s + 1) =
      ∑ j ∈ Finset.range n, fibSection (j + 1) k * convolvedFibSection (n - j) k s := by
  simp [convolvedFibSection]

@[simp]
theorem convolvedFibSection_one_mid (n s : ℕ) :
    convolvedFibSection n 1 s = convolvedFib n s := by
  induction s generalizing n with
  | zero => simp
  | succ s ih =>
    simp only [convolvedFibSection_succ_right, convolvedFib_succ_right, fibSection_one_right, ih]

@[simp]
theorem convolvedFibSection_one_left {k : ℕ} (hk : 1 ≤ k) (s : ℕ) :
    convolvedFibSection 1 k s = 1 := by
  induction s with
  | zero => simp [hk]
  | succ s ih => simp [convolvedFibSection_succ_right, hk, ih]

@[simp]
theorem convolvedFibSection_two_left {k : ℕ} (hk : 1 ≤ k) (s : ℕ) :
    convolvedFibSection 2 k s = (s + 1) * Nat.lucas k := by
  induction s with
  | zero => simp [hk]
  | succ s ih =>
    rw [convolvedFibSection_succ_right, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [zero_add, Nat.sub_zero, Nat.reduceSubDiff, fibSection_one hk, ih, one_mul,
      fibSection_two hk, convolvedFibSection_one_left hk, mul_one]
    ring

/-! ### Numerical verification of Tables 2 and 3 -/

/-- Table 2 row $s = 1$ (OEIS A001629): first ten terms of $F_n^{(1)}$. -/
theorem convolvedFib_table2_s1 :
    (List.range 10).map (fun i => convolvedFib (i + 1) 1) =
      [1, 2, 5, 10, 20, 38, 71, 130, 235, 420] := by
  decide

/-- Table 2 row $s = 2$ (OEIS A001628): first ten terms of $F_n^{(2)}$. -/
theorem convolvedFib_table2_s2 :
    (List.range 10).map (fun i => convolvedFib (i + 1) 2) =
      [1, 3, 9, 22, 51, 111, 233, 474, 942, 1836] := by
  decide

/-- Table 2 row $s = 3$ (OEIS A001872): first ten terms of $F_n^{(3)}$. -/
theorem convolvedFib_table2_s3 :
    (List.range 10).map (fun i => convolvedFib (i + 1) 3) =
      [1, 4, 14, 40, 105, 256, 594, 1324, 2860, 6020] := by
  decide

/-- Table 2 row $s = 4$ (OEIS A001873): first ten terms of $F_n^{(4)}$. -/
theorem convolvedFib_table2_s4 :
    (List.range 10).map (fun i => convolvedFib (i + 1) 4) =
      [1, 5, 20, 65, 190, 511, 1295, 3130, 7285, 16435] := by
  decide

/-- Table 3 row $s = 1$: first ten terms of $\Phi_{n,3}^{(1)}$
(confirming $\Phi_{5,3}^{(1)} = 1475$). -/
theorem convolvedFibSection_table3_s1 :
    (List.range 10).map (fun i => convolvedFibSection (i + 1) 3 1) =
      [1, 8, 50, 280, 1475, 7472, 36836, 178000, 847045, 3982200] := by
  decide

/-- Table 3 row $s = 2$: first ten terms of $\Phi_{n,3}^{(2)}$. -/
theorem convolvedFibSection_table3_s2 :
    (List.range 10).map (fun i => convolvedFibSection (i + 1) 3 2) =
      [1, 12, 99, 688, 4326, 25464, 143018, 775536, 4092207, 21126564] := by
  decide

/-- Table 3 row $s = 3$: first ten terms of $\Phi_{n,3}^{(3)}$. -/
theorem convolvedFibSection_table3_s3 :
    (List.range 10).map (fun i => convolvedFibSection (i + 1) 3 3) =
      [1, 16, 164, 1360, 9930, 66544, 419124, 2518576, 14585635, 81987680] := by
  decide

end Papers.arxiv_2603_08636
