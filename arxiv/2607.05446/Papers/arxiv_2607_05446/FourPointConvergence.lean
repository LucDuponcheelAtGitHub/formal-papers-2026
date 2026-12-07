module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hassan Ugail, Alfonso Carriazo, "A
   Heisenberg Subdivision Scheme with Central Smoothness Loss", arXiv:2607.05446 (v1),
   https://arxiv.org/abs/2607.05446. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.UniformSpace.Basic
public import Papers.arxiv_2607_05446.FourPointScheme

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Contractivity of $D_2(1/16)$ and $C^1$ Convergence of $L_4(1/16)$

This module formalizes Section 2 of `arXiv:2607.05446v1` (Theorem 2.1, Eq. (6)–(9)),
establishing:

1. Explicit $4 \times 4$ transition matrices $A_0$ (`transMat0`) and $A_1$ (`transMat1`) for the
   second-difference scheme $D_2(1/16)$, together with exact rational $\ell^\infty$ row-sum and
   $\ell^1$ column-sum norms of all length-$1$, length-$2$, and length-$3$ matrix products
   (`11 / 8`, `71 / 64`, and `13 / 16 < (934 / 1000) ^ 3 < 1`).
2. Connection between the $4$-element reversed window `win` and `diff2Op (1 / 16)` via
   `transMat0` and `transMat1`, three-step contraction (`≤ 1 / 2` and `≤ 13 / 16`), and
   general-$k$ geometric contraction `diff2Op_one_sixteenth_contractive`.
3. Global uniform $C^1$ convergence `fourPoint_one_sixteenth_c1_convergence` of iterated
   four-point subdivision `(fourPointOp (1 / 16))^[k] u⁰` and uniform convergence of scaled first
   differences `2 ^ k * fwdDiff ((fourPointOp (1 / 16))^[k] u⁰)` to the derivative of the limit.

## Main declarations

* `Papers.arxiv_2607_05446.transMat0`, `Papers.arxiv_2607_05446.transMat1`: transition matrices
  $A_0, A_1 \in M_4(\mathbb{R})$ of $D_2(1/16)$.
* `Papers.arxiv_2607_05446.matInfNorm`, `Papers.arxiv_2607_05446.matOneNorm`: induced
  $\ell^\infty$ and $\ell^1$ norms on $M_4(\mathbb{R})$.
* `Papers.arxiv_2607_05446.diff2Op_one_sixteenth_contractive`: geometric $\ell^\infty$ decay
  of `(diff2Op (1 / 16))^[k]`.
* `Papers.arxiv_2607_05446.fourPoint_one_sixteenth_c1_convergence`: global uniform $C^1$
  convergence of `fourPointOp (1 / 16)` and uniform convergence of scaled first differences.

## Source correspondence

* `UgaileatlHeisenbergSubdivision.tex` (`arXiv:2607.05446v1`, Section 2):
  Theorem 2.1, Eq. (6)–(9).
-/

public section

namespace Papers.arxiv_2607_05446

open Filter Topology MeasureTheory intervalIntegral

noncomputable section

/-! ### Transition matrices and matrix norms for $D_2(1/16)$ -/

/-- First $4 \times 4$ transition matrix $A_0$ of $D_2(1/16)$. -/
def transMat0 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => 1 / 4
    | 0, 1 => -(1 / 8)
    | 1, 0 => 1 / 4
    | 1, 1 => 3 / 4
    | 1, 2 => 1 / 4
    | 1, 3 => -(1 / 8)
    | 2, 1 => -(1 / 8)
    | 2, 2 => 1 / 4
    | 2, 3 => 3 / 4
    | 3, 3 => -(1 / 8)
    | _, _ => 0

/-- Second $4 \times 4$ transition matrix $A_1$ of $D_2(1/16)$. -/
def transMat1 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => 3 / 4
    | 0, 1 => 1 / 4
    | 0, 2 => -(1 / 8)
    | 1, 0 => -(1 / 8)
    | 1, 1 => 1 / 4
    | 1, 2 => 3 / 4
    | 1, 3 => 1 / 4
    | 2, 2 => -(1 / 8)
    | 2, 3 => 1 / 4
    | _, _ => 0

@[simp] private lemma transMat0_00 : transMat0 0 0 = 1 / 4 := rfl
@[simp] private lemma transMat0_01 : transMat0 0 1 = -(1 / 8) := rfl
@[simp] private lemma transMat0_02 : transMat0 0 2 = 0 := rfl
@[simp] private lemma transMat0_03 : transMat0 0 3 = 0 := rfl
@[simp] private lemma transMat0_10 : transMat0 1 0 = 1 / 4 := rfl
@[simp] private lemma transMat0_11 : transMat0 1 1 = 3 / 4 := rfl
@[simp] private lemma transMat0_12 : transMat0 1 2 = 1 / 4 := rfl
@[simp] private lemma transMat0_13 : transMat0 1 3 = -(1 / 8) := rfl
@[simp] private lemma transMat0_20 : transMat0 2 0 = 0 := rfl
@[simp] private lemma transMat0_21 : transMat0 2 1 = -(1 / 8) := rfl
@[simp] private lemma transMat0_22 : transMat0 2 2 = 1 / 4 := rfl
@[simp] private lemma transMat0_23 : transMat0 2 3 = 3 / 4 := rfl
@[simp] private lemma transMat0_30 : transMat0 3 0 = 0 := rfl
@[simp] private lemma transMat0_31 : transMat0 3 1 = 0 := rfl
@[simp] private lemma transMat0_32 : transMat0 3 2 = 0 := rfl
@[simp] private lemma transMat0_33 : transMat0 3 3 = -(1 / 8) := rfl

@[simp] private lemma transMat1_00 : transMat1 0 0 = 3 / 4 := rfl
@[simp] private lemma transMat1_01 : transMat1 0 1 = 1 / 4 := rfl
@[simp] private lemma transMat1_02 : transMat1 0 2 = -(1 / 8) := rfl
@[simp] private lemma transMat1_03 : transMat1 0 3 = 0 := rfl
@[simp] private lemma transMat1_10 : transMat1 1 0 = -(1 / 8) := rfl
@[simp] private lemma transMat1_11 : transMat1 1 1 = 1 / 4 := rfl
@[simp] private lemma transMat1_12 : transMat1 1 2 = 3 / 4 := rfl
@[simp] private lemma transMat1_13 : transMat1 1 3 = 1 / 4 := rfl
@[simp] private lemma transMat1_20 : transMat1 2 0 = 0 := rfl
@[simp] private lemma transMat1_21 : transMat1 2 1 = 0 := rfl
@[simp] private lemma transMat1_22 : transMat1 2 2 = -(1 / 8) := rfl
@[simp] private lemma transMat1_23 : transMat1 2 3 = 1 / 4 := rfl
@[simp] private lemma transMat1_30 : transMat1 3 0 = 0 := rfl
@[simp] private lemma transMat1_31 : transMat1 3 1 = 0 := rfl
@[simp] private lemma transMat1_32 : transMat1 3 2 = 0 := rfl
@[simp] private lemma transMat1_33 : transMat1 3 3 = 0 := rfl

/-- Induced $\ell^\infty$ (maximum absolute row-sum) norm on $4 \times 4$ real matrices. -/
def matInfNorm (A : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  Finset.sup' Finset.univ Finset.univ_nonempty fun i ↦ ∑ j : Fin 4, |A i j|

/-- Induced $\ell^1$ (maximum absolute column-sum) norm on $4 \times 4$ real matrices. -/
def matOneNorm (A : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  Finset.sup' Finset.univ Finset.univ_nonempty fun j ↦ ∑ i : Fin 4, |A i j|

/-- Characterization of upper bounds on `matInfNorm`. -/
theorem matInfNorm_le_iff {A : Matrix (Fin 4) (Fin 4) ℝ} {B : ℝ} :
    matInfNorm A ≤ B ↔ ∀ i : Fin 4, ∑ j : Fin 4, |A i j| ≤ B := by
  simp [matInfNorm]

/-- Characterization of upper bounds on `matOneNorm`. -/
theorem matOneNorm_le_iff {A : Matrix (Fin 4) (Fin 4) ℝ} {B : ℝ} :
    matOneNorm A ≤ B ↔ ∀ j : Fin 4, ∑ i : Fin 4, |A i j| ≤ B := by
  simp [matOneNorm]

/-- Row-sum lower bound for `matInfNorm`. -/
theorem sum_abs_row_le_matInfNorm (A : Matrix (Fin 4) (Fin 4) ℝ) (i : Fin 4) :
    ∑ j : Fin 4, |A i j| ≤ matInfNorm A :=
  Finset.le_sup' (fun r ↦ ∑ j : Fin 4, |A r j|) (Finset.mem_univ i)

/-- Column-sum lower bound for `matOneNorm`. -/
theorem sum_abs_col_le_matOneNorm (A : Matrix (Fin 4) (Fin 4) ℝ) (j : Fin 4) :
    ∑ i : Fin 4, |A i j| ≤ matOneNorm A :=
  Finset.le_sup' (fun c ↦ ∑ i : Fin 4, |A i c|) (Finset.mem_univ j)

/-- Exact $\ell^\infty$ norm $\|A_0\|_\infty = 11 / 8$. -/
theorem matInfNorm_transMat0 : matInfNorm transMat0 = 11 / 8 := by
  apply le_antisymm
  · rw [matInfNorm_le_iff]
    intro i
    fin_cases i <;> simp [Fin.sum_univ_four] <;> norm_num
  · have hrow := sum_abs_row_le_matInfNorm transMat0 1
    simp [Fin.sum_univ_four] at hrow
    linarith

/-- Exact $\ell^\infty$ norm $\|A_1\|_\infty = 11 / 8$. -/
theorem matInfNorm_transMat1 : matInfNorm transMat1 = 11 / 8 := by
  apply le_antisymm
  · rw [matInfNorm_le_iff]
    intro i
    fin_cases i <;> simp [Fin.sum_univ_four] <;> norm_num
  · have hrow := sum_abs_row_le_matInfNorm transMat1 1
    simp [Fin.sum_univ_four] at hrow
    linarith

/-- Maximum single-step $\ell^\infty$ norm $\max_\theta \|A_\theta\|_\infty = 11 / 8$. -/
theorem max_matInfNorm_transMat :
    max (matInfNorm transMat0) (matInfNorm transMat1) = 11 / 8 := by
  rw [matInfNorm_transMat0, matInfNorm_transMat1, max_self]

/-- Exact $\ell^\infty$ norms of the four length-2 products of $\{A_0, A_1\}$. -/
theorem matInfNorm_transMat_prod2 :
    matInfNorm (transMat0 * transMat0) = 71 / 64 ∧
      matInfNorm (transMat0 * transMat1) = 70 / 64 ∧
      matInfNorm (transMat1 * transMat0) = 57 / 64 ∧
      matInfNorm (transMat1 * transMat1) = 59 / 64 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply le_antisymm
    · rw [matInfNorm_le_iff]; intro i
      fin_cases i <;> simp [Fin.sum_univ_four, Matrix.mul_apply] <;> norm_num
    · have hrow := sum_abs_row_le_matInfNorm (transMat0 * transMat0) 1
      simp [Fin.sum_univ_four, Matrix.mul_apply] at hrow
      norm_num at hrow
      linarith
  · apply le_antisymm
    · rw [matInfNorm_le_iff]; intro i
      fin_cases i <;> simp [Fin.sum_univ_four, Matrix.mul_apply] <;> norm_num
    · have hrow := sum_abs_row_le_matInfNorm (transMat0 * transMat1) 1
      simp [Fin.sum_univ_four, Matrix.mul_apply] at hrow
      norm_num at hrow
      linarith
  · apply le_antisymm
    · rw [matInfNorm_le_iff]; intro i
      fin_cases i <;> simp [Fin.sum_univ_four, Matrix.mul_apply] <;> norm_num
    · have hrow := sum_abs_row_le_matInfNorm (transMat1 * transMat0) 1
      simp [Fin.sum_univ_four, Matrix.mul_apply] at hrow
      norm_num at hrow
      linarith
  · apply le_antisymm
    · rw [matInfNorm_le_iff]; intro i
      fin_cases i <;> simp [Fin.sum_univ_four, Matrix.mul_apply] <;> norm_num
    · have hrow := sum_abs_row_le_matInfNorm (transMat1 * transMat1) 0
      simp [Fin.sum_univ_four, Matrix.mul_apply] at hrow
      norm_num at hrow
      linarith

/-- Maximum length-2 $\ell^\infty$ norm
$\max_{\theta_1,\theta_2} \|A_{\theta_1} A_{\theta_2}\|_\infty = 71 / 64$. -/
theorem max_matInfNorm_transMat_prod2 :
    max (max (matInfNorm (transMat0 * transMat0)) (matInfNorm (transMat0 * transMat1)))
      (max (matInfNorm (transMat1 * transMat0)) (matInfNorm (transMat1 * transMat1))) =
      71 / 64 := by
  rcases matInfNorm_transMat_prod2 with ⟨h00, h01, h10, h11⟩
  rw [h00, h01, h10, h11]
  norm_num

/-- Length-3 $\ell^\infty$ norms of all eight products $A_{\theta_1} A_{\theta_2} A_{\theta_3}$:
each is at most $13 / 16$, and $A_0^2 A_1$ attains $13 / 16$. -/
theorem matInfNorm_transMat_prod3 :
    matInfNorm (transMat0 * transMat0 * transMat0) ≤ 13 / 16 ∧
      matInfNorm (transMat0 * transMat0 * transMat1) = 13 / 16 ∧
      matInfNorm (transMat0 * transMat1 * transMat0) ≤ 13 / 16 ∧
      matInfNorm (transMat0 * transMat1 * transMat1) ≤ 13 / 16 ∧
      matInfNorm (transMat1 * transMat0 * transMat0) ≤ 13 / 16 ∧
      matInfNorm (transMat1 * transMat0 * transMat1) ≤ 13 / 16 ∧
      matInfNorm (transMat1 * transMat1 * transMat0) ≤ 13 / 16 ∧
      matInfNorm (transMat1 * transMat1 * transMat1) ≤ 13 / 16 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [matInfNorm_le_iff]; intro i
    fin_cases i <;> simp [Fin.sum_univ_four, Matrix.mul_apply] <;> norm_num
  · apply le_antisymm
    · rw [matInfNorm_le_iff]; intro i
      fin_cases i <;> simp [Fin.sum_univ_four, Matrix.mul_apply] <;> norm_num
    · have hrow := sum_abs_row_le_matInfNorm (transMat0 * transMat0 * transMat1) 1
      simp [Fin.sum_univ_four, Matrix.mul_apply] at hrow
      norm_num at hrow
      linarith
  · rw [matInfNorm_le_iff]; intro i
    fin_cases i <;> simp [Fin.sum_univ_four, Matrix.mul_apply] <;> norm_num
  · rw [matInfNorm_le_iff]; intro i
    fin_cases i <;> simp [Fin.sum_univ_four, Matrix.mul_apply] <;> norm_num
  · rw [matInfNorm_le_iff]; intro i
    fin_cases i <;> simp [Fin.sum_univ_four, Matrix.mul_apply] <;> norm_num
  · rw [matInfNorm_le_iff]; intro i
    fin_cases i <;> simp [Fin.sum_univ_four, Matrix.mul_apply] <;> norm_num
  · rw [matInfNorm_le_iff]; intro i
    fin_cases i <;> simp [Fin.sum_univ_four, Matrix.mul_apply] <;> norm_num
  · rw [matInfNorm_le_iff]; intro i
    fin_cases i <;> simp [Fin.sum_univ_four, Matrix.mul_apply] <;> norm_num

/-- Strict contraction certificate `(13 / 16 : ℝ) < (934 / 1000) ^ 3 < 1` matching `0.933`
in Eq. (8) and Eq. (9). -/
theorem thirteen_sixteenths_lt_cube :
    (13 / 16 : ℝ) < (934 / 1000) ^ 3 ∧ (934 / 1000 : ℝ) ^ 3 < 1 := by
  constructor <;> norm_num

/-- Every length-3 product $A_{\theta_1} A_{\theta_2} A_{\theta_3}$ has $\ell^1$ norm
at most $1 / 2$ (hence at most $13 / 16$). -/
theorem matOneNorm_transMat_prod3_le_half :
    matOneNorm (transMat0 * transMat0 * transMat0) ≤ 1 / 2 ∧
      matOneNorm (transMat0 * transMat0 * transMat1) ≤ 1 / 2 ∧
      matOneNorm (transMat0 * transMat1 * transMat0) ≤ 1 / 2 ∧
      matOneNorm (transMat0 * transMat1 * transMat1) ≤ 1 / 2 ∧
      matOneNorm (transMat1 * transMat0 * transMat0) ≤ 1 / 2 ∧
      matOneNorm (transMat1 * transMat0 * transMat1) ≤ 1 / 2 ∧
      matOneNorm (transMat1 * transMat1 * transMat0) ≤ 1 / 2 ∧
      matOneNorm (transMat1 * transMat1 * transMat1) ≤ 1 / 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [matOneNorm_le_iff]; intro j
    fin_cases j <;> simp [Fin.sum_univ_four, Matrix.mul_apply] <;> norm_num
  · rw [matOneNorm_le_iff]; intro j
    fin_cases j <;> simp [Fin.sum_univ_four, Matrix.mul_apply] <;> norm_num
  · rw [matOneNorm_le_iff]; intro j
    fin_cases j <;> simp [Fin.sum_univ_four, Matrix.mul_apply] <;> norm_num
  · rw [matOneNorm_le_iff]; intro j
    fin_cases j <;> simp [Fin.sum_univ_four, Matrix.mul_apply] <;> norm_num
  · rw [matOneNorm_le_iff]; intro j
    fin_cases j <;> simp [Fin.sum_univ_four, Matrix.mul_apply] <;> norm_num
  · rw [matOneNorm_le_iff]; intro j
    fin_cases j <;> simp [Fin.sum_univ_four, Matrix.mul_apply] <;> norm_num
  · rw [matOneNorm_le_iff]; intro j
    fin_cases j <;> simp [Fin.sum_univ_four, Matrix.mul_apply] <;> norm_num
  · rw [matOneNorm_le_iff]; intro j
    fin_cases j <;> simp [Fin.sum_univ_four, Matrix.mul_apply] <;> norm_num

/-! ### Four-element reversed window and contraction of $D_2(1/16)$ -/

/-- Reversed four-element window `(h m, h (m - 1), h (m - 2), h (m - 3))` of a sequence. -/
def win (h : ℤ → ℝ) (m : ℤ) (i : Fin 4) : ℝ :=
  h (m - (i.val : ℤ))

/-- Exact right-multiplication action of `transMat0` on `win h m` giving `win (D₂ h) (2 * m)`. -/
theorem win_diff2Op_even (h : ℤ → ℝ) (m : ℤ) (j : Fin 4) :
    win (diff2Op (1 / 16) h) (2 * m) j = ∑ i : Fin 4, win h m i * transMat0 i j := by
  fin_cases j
  · simp only [win, Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero,
      Nat.cast_one, Nat.cast_ofNat, sub_zero, transMat0, Matrix.of_apply, diff2Op_even]
    ring
  · have h1 : 2 * m - 1 = 2 * (m - 1) + 1 := by ring
    have h1a : m - 1 - 1 = m - 2 := by ring
    have h1b : m - 1 + 1 = m := by ring
    simp only [win, Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero,
      Nat.cast_one, Nat.cast_ofNat, sub_zero, transMat0, Matrix.of_apply]
    rw [h1, diff2Op_odd, h1a, h1b]
    ring
  · have h2 : 2 * m - 2 = 2 * (m - 1) := by ring
    have h2a : m - 1 - 1 = m - 2 := by ring
    simp only [win, Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero,
      Nat.cast_one, Nat.cast_ofNat, sub_zero, transMat0, Matrix.of_apply]
    rw [h2, diff2Op_even, h2a]
    ring
  · have h3 : 2 * m - 3 = 2 * (m - 2) + 1 := by ring
    have h3a : m - 2 - 1 = m - 3 := by ring
    have h3b : m - 2 + 1 = m - 1 := by ring
    have h3n : (3 : Fin 4).val = 3 := rfl
    simp only [win, Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two, h3n, Nat.cast_zero,
      Nat.cast_one, Nat.cast_ofNat, sub_zero, transMat0, Matrix.of_apply]
    rw [h3, diff2Op_odd, h3a, h3b]
    ring

/-- Right-multiplication action of `transMat1` on `win h m` matches `win (D₂ h) (2 * m + 1)`
on components `j ∈ {1, 2, 3}`. -/
theorem win_diff2Op_odd_of_ne_zero (h : ℤ → ℝ) (m : ℤ) {j : Fin 4} (hj : j ≠ 0) :
    win (diff2Op (1 / 16) h) (2 * m + 1) j = ∑ i : Fin 4, win h m i * transMat1 i j := by
  fin_cases j
  · exact absurd rfl hj
  · have h1 : 2 * m + 1 - 1 = 2 * m := by ring
    simp only [win, Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero,
      Nat.cast_one, Nat.cast_ofNat, sub_zero, transMat1, Matrix.of_apply]
    rw [h1, diff2Op_even]
    ring
  · have h2 : 2 * m + 1 - 2 = 2 * (m - 1) + 1 := by ring
    have h2a : m - 1 - 1 = m - 2 := by ring
    have h2b : m - 1 + 1 = m := by ring
    simp only [win, Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero,
      Nat.cast_one, Nat.cast_ofNat, sub_zero, transMat1, Matrix.of_apply]
    rw [h2, diff2Op_odd, h2a, h2b]
    ring
  · have h3 : 2 * m + 1 - 3 = 2 * (m - 1) := by ring
    have h3a : m - 1 - 1 = m - 2 := by ring
    simp only [win, Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero,
      Nat.cast_one, Nat.cast_ofNat, sub_zero, transMat1, Matrix.of_apply]
    rw [h3, diff2Op_even, h3a]
    ring

/-- Boundary decomposition of `win (D₂ h) (2 * m + 1) 0` via `transMat1`. -/
theorem win_diff2Op_odd_zero (h : ℤ → ℝ) (m : ℤ) :
    win (diff2Op (1 / 16) h) (2 * m + 1) 0 =
      -(1 / 8) * h (m + 1) + ∑ i : Fin 4, win h m i * transMat1 i 0 := by
  simp only [win, Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero,
    Nat.cast_one, Nat.cast_ofNat, sub_zero, transMat1, Matrix.of_apply, diff2Op_odd]
  ring

private lemma iterate_two_apply {α : Type*} (f : α → α) (x : α) : f^[2] x = f (f x) := rfl

private lemma abs_iterate_diff2Op_two_mod_four {h : ℤ → ℝ} {B : ℝ} (hh : ∀ i, |h i| ≤ B) (k : ℤ) :
    |((diff2Op (1 / 16))^[2] h) (4 * k)| ≤ (5 / 16) * B ∧
      |((diff2Op (1 / 16))^[2] h) (4 * k + 1)| ≤ (1 / 4) * B ∧
      |((diff2Op (1 / 16))^[2] h) (4 * k + 2)| ≤ (5 / 16) * B ∧
      |((diff2Op (1 / 16))^[2] h) (4 * k + 3)| ≤ (3 / 4) * B := by
  have h40 : 4 * k = 2 * (2 * k) := by ring
  have h40m : 2 * k - 1 = 2 * (k - 1) + 1 := by ring
  have h41 : 4 * k + 1 = 2 * (2 * k) + 1 := by ring
  have h42 : 4 * k + 2 = 2 * (2 * k + 1) := by ring
  have h42m : 2 * k + 1 - 1 = 2 * k := by ring
  have h43 : 4 * k + 3 = 2 * (2 * k + 1) + 1 := by ring
  have h43p : 2 * k + 1 + 1 = 2 * (k + 1) := by ring
  have hk1 : k - 1 - 1 = k - 2 := by ring
  have hk2 : k - 1 + 1 = k := by ring
  have hk3 : k + 1 - 1 = k := by ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · have heq : ((diff2Op (1 / 16))^[2] h) (4 * k) =
        -(1 / 32) * h (k - 2) + (1 / 4) * h (k - 1) + (1 / 32) * h k := by
      rw [iterate_two_apply, h40, diff2Op_even, h40m, diff2Op_odd, diff2Op_even, hk1, hk2]
      ring
    rw [heq]
    calc
      |-(1 / 32 : ℝ) * h (k - 2) + (1 / 4) * h (k - 1) + (1 / 32) * h k|
        ≤ |-(1 / 32 : ℝ) * h (k - 2) + (1 / 4) * h (k - 1)| + |(1 / 32) * h k| := abs_add_le _ _
      _ ≤ |-(1 / 32 : ℝ) * h (k - 2)| + |(1 / 4) * h (k - 1)| + |(1 / 32) * h k| := by
        linarith [abs_add_le (-(1 / 32 : ℝ) * h (k - 2)) ((1 / 4) * h (k - 1))]
      _ = (1 / 32) * |h (k - 2)| + (1 / 4) * |h (k - 1)| + (1 / 32) * |h k| := by
        simp [abs_mul]
      _ ≤ (1 / 32) * B + (1 / 4) * B + (1 / 32) * B := by
        linarith [hh (k - 2), hh (k - 1), hh k]
      _ = (5 / 16) * B := by ring
  · have heq : ((diff2Op (1 / 16))^[2] h) (4 * k + 1) =
        (1 / 64) * h (k - 2) + (7 / 64) * h (k - 1) + (7 / 64) * h k + (1 / 64) * h (k + 1) := by
      rw [iterate_two_apply, h41, diff2Op_odd, h40m, diff2Op_odd, diff2Op_even, diff2Op_odd,
        hk1, hk2]
      ring
    rw [heq]
    calc
      |(1 / 64 : ℝ) * h (k - 2) + (7 / 64) * h (k - 1) + (7 / 64) * h k + (1 / 64) * h (k + 1)|
        ≤ |(1 / 64 : ℝ) * h (k - 2) + (7 / 64) * h (k - 1) + (7 / 64) * h k| +
            |(1 / 64) * h (k + 1)| := abs_add_le _ _
      _ ≤ |(1 / 64 : ℝ) * h (k - 2) + (7 / 64) * h (k - 1)| + |(7 / 64) * h k| +
            |(1 / 64) * h (k + 1)| := by
        linarith [abs_add_le ((1 / 64 : ℝ) * h (k - 2) + (7 / 64) * h (k - 1)) ((7 / 64) * h k)]
      _ ≤ |(1 / 64 : ℝ) * h (k - 2)| + |(7 / 64) * h (k - 1)| + |(7 / 64) * h k| +
            |(1 / 64) * h (k + 1)| := by
        linarith [abs_add_le ((1 / 64 : ℝ) * h (k - 2)) ((7 / 64) * h (k - 1))]
      _ = (1 / 64) * |h (k - 2)| + (7 / 64) * |h (k - 1)| + (7 / 64) * |h k| +
            (1 / 64) * |h (k + 1)| := by
        simp [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 7 / 64)]
      _ ≤ (1 / 64) * B + (7 / 64) * B + (7 / 64) * B + (1 / 64) * B := by
        linarith [hh (k - 2), hh (k - 1), hh k, hh (k + 1)]
      _ = (1 / 4) * B := by ring
  · have heq : ((diff2Op (1 / 16))^[2] h) (4 * k + 2) =
        (1 / 32) * h (k - 1) + (1 / 4) * h k - (1 / 32) * h (k + 1) := by
      rw [iterate_two_apply, h42, diff2Op_even, h42m, diff2Op_even, diff2Op_odd]
      ring
    rw [heq]
    calc
      |(1 / 32 : ℝ) * h (k - 1) + (1 / 4) * h k - (1 / 32) * h (k + 1)|
        ≤ |(1 / 32 : ℝ) * h (k - 1) + (1 / 4) * h k| + |(1 / 32) * h (k + 1)| := abs_sub _ _
      _ ≤ |(1 / 32 : ℝ) * h (k - 1)| + |(1 / 4) * h k| + |(1 / 32) * h (k + 1)| := by
        linarith [abs_add_le ((1 / 32 : ℝ) * h (k - 1)) ((1 / 4) * h k)]
      _ = (1 / 32) * |h (k - 1)| + (1 / 4) * |h k| + (1 / 32) * |h (k + 1)| := by
        simp [abs_mul]
      _ ≤ (1 / 32) * B + (1 / 4) * B + (1 / 32) * B := by
        linarith [hh (k - 1), hh k, hh (k + 1)]
      _ = (5 / 16) * B := by ring
  · have heq : ((diff2Op (1 / 16))^[2] h) (4 * k + 3) =
        -(1 / 8) * h (k - 1) + (1 / 2) * h k - (1 / 8) * h (k + 1) := by
      rw [iterate_two_apply, h43, diff2Op_odd, h42m, h43p, diff2Op_even, diff2Op_odd, diff2Op_even,
        hk3]
      ring
    rw [heq]
    calc
      |-(1 / 8 : ℝ) * h (k - 1) + (1 / 2) * h k - (1 / 8) * h (k + 1)|
        ≤ |-(1 / 8 : ℝ) * h (k - 1) + (1 / 2) * h k| + |(1 / 8) * h (k + 1)| := abs_sub _ _
      _ ≤ |-(1 / 8 : ℝ) * h (k - 1)| + |(1 / 2) * h k| + |(1 / 8) * h (k + 1)| := by
        linarith [abs_add_le (-(1 / 8 : ℝ) * h (k - 1)) ((1 / 2) * h k)]
      _ = (1 / 8) * |h (k - 1)| + (1 / 2) * |h k| + (1 / 8) * |h (k + 1)| := by
        simp [abs_mul]
      _ ≤ (1 / 8) * B + (1 / 2) * B + (1 / 8) * B := by
        linarith [hh (k - 1), hh k, hh (k + 1)]
      _ = (3 / 4) * B := by ring

/-- Three-step $\ell^\infty$ contraction of $D_2(1/16)$ with sharp factor $1 / 2$. -/
theorem abs_iterate_diff2Op_three_le {h : ℤ → ℝ} {B : ℝ} (hh : ∀ i, |h i| ≤ B) (n : ℤ) :
    |((diff2Op (1 / 16))^[3] h) n| ≤ (1 / 2) * B := by
  have hB : 0 ≤ B := le_trans (abs_nonneg (h 0)) (hh 0)
  have hstep : ((diff2Op (1 / 16))^[3] h) n = diff2Op (1 / 16) ((diff2Op (1 / 16))^[2] h) n := by
    rw [Function.iterate_succ_apply']
  rw [hstep]
  rcases Int.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rw [diff2Op_even]
    have hsplit : ∃ k : ℤ, m = 4 * k ∨ m = 4 * k + 1 ∨ m = 4 * k + 2 ∨ m = 4 * k + 3 := by
      refine ⟨m / 4, ?_⟩; omega
    rcases hsplit with ⟨k, rfl | rfl | rfl | rfl⟩
    · have hm1 : 4 * k - 1 = 4 * (k - 1) + 3 := by ring
      have hb1 := (abs_iterate_diff2Op_two_mod_four hh (k - 1)).2.2.2
      have hb2 := (abs_iterate_diff2Op_two_mod_four hh k).1
      calc
        |4 * (1 / 16 : ℝ) * ((diff2Op (1 / 16))^[2] h) (4 * k - 1) +
            4 * (1 / 16) * ((diff2Op (1 / 16))^[2] h) (4 * k)|
          ≤ |4 * (1 / 16 : ℝ) * ((diff2Op (1 / 16))^[2] h) (4 * k - 1)| +
              |4 * (1 / 16) * ((diff2Op (1 / 16))^[2] h) (4 * k)| := abs_add_le _ _
        _ = (1 / 4) * |((diff2Op (1 / 16))^[2] h) (4 * (k - 1) + 3)| +
              (1 / 4) * |((diff2Op (1 / 16))^[2] h) (4 * k)| := by
          rw [hm1, abs_mul, abs_mul]; norm_num
        _ ≤ (1 / 4) * ((3 / 4) * B) + (1 / 4) * ((5 / 16) * B) := by linarith
        _ ≤ (1 / 2) * B := by linarith
    · have hm1 : 4 * k + 1 - 1 = 4 * k := by ring
      have hb1 := (abs_iterate_diff2Op_two_mod_four hh k).1
      have hb2 := (abs_iterate_diff2Op_two_mod_four hh k).2.1
      calc
        |4 * (1 / 16 : ℝ) * ((diff2Op (1 / 16))^[2] h) (4 * k + 1 - 1) +
            4 * (1 / 16) * ((diff2Op (1 / 16))^[2] h) (4 * k + 1)|
          ≤ |4 * (1 / 16 : ℝ) * ((diff2Op (1 / 16))^[2] h) (4 * k + 1 - 1)| +
              |4 * (1 / 16) * ((diff2Op (1 / 16))^[2] h) (4 * k + 1)| := abs_add_le _ _
        _ = (1 / 4) * |((diff2Op (1 / 16))^[2] h) (4 * k)| +
              (1 / 4) * |((diff2Op (1 / 16))^[2] h) (4 * k + 1)| := by
          rw [hm1, abs_mul, abs_mul]; norm_num
        _ ≤ (1 / 4) * ((5 / 16) * B) + (1 / 4) * ((1 / 4) * B) := by linarith
        _ ≤ (1 / 2) * B := by linarith
    · have hm1 : 4 * k + 2 - 1 = 4 * k + 1 := by ring
      have hb1 := (abs_iterate_diff2Op_two_mod_four hh k).2.1
      have hb2 := (abs_iterate_diff2Op_two_mod_four hh k).2.2.1
      calc
        |4 * (1 / 16 : ℝ) * ((diff2Op (1 / 16))^[2] h) (4 * k + 2 - 1) +
            4 * (1 / 16) * ((diff2Op (1 / 16))^[2] h) (4 * k + 2)|
          ≤ |4 * (1 / 16 : ℝ) * ((diff2Op (1 / 16))^[2] h) (4 * k + 2 - 1)| +
              |4 * (1 / 16) * ((diff2Op (1 / 16))^[2] h) (4 * k + 2)| := abs_add_le _ _
        _ = (1 / 4) * |((diff2Op (1 / 16))^[2] h) (4 * k + 1)| +
              (1 / 4) * |((diff2Op (1 / 16))^[2] h) (4 * k + 2)| := by
          rw [hm1, abs_mul, abs_mul]; norm_num
        _ ≤ (1 / 4) * ((1 / 4) * B) + (1 / 4) * ((5 / 16) * B) := by linarith
        _ ≤ (1 / 2) * B := by linarith
    · have hm1 : 4 * k + 3 - 1 = 4 * k + 2 := by ring
      have hb1 := (abs_iterate_diff2Op_two_mod_four hh k).2.2.1
      have hb2 := (abs_iterate_diff2Op_two_mod_four hh k).2.2.2
      calc
        |4 * (1 / 16 : ℝ) * ((diff2Op (1 / 16))^[2] h) (4 * k + 3 - 1) +
            4 * (1 / 16) * ((diff2Op (1 / 16))^[2] h) (4 * k + 3)|
          ≤ |4 * (1 / 16 : ℝ) * ((diff2Op (1 / 16))^[2] h) (4 * k + 3 - 1)| +
              |4 * (1 / 16) * ((diff2Op (1 / 16))^[2] h) (4 * k + 3)| := abs_add_le _ _
        _ = (1 / 4) * |((diff2Op (1 / 16))^[2] h) (4 * k + 2)| +
              (1 / 4) * |((diff2Op (1 / 16))^[2] h) (4 * k + 3)| := by
          rw [hm1, abs_mul, abs_mul]; norm_num
        _ ≤ (1 / 4) * ((5 / 16) * B) + (1 / 4) * ((3 / 4) * B) := by linarith
        _ ≤ (1 / 2) * B := by linarith
  · rw [diff2Op_odd]
    have hsplit : ∃ k : ℤ, m = 4 * k ∨ m = 4 * k + 1 ∨ m = 4 * k + 2 ∨ m = 4 * k + 3 := by
      refine ⟨m / 4, ?_⟩; omega
    rcases hsplit with ⟨k, rfl | rfl | rfl | rfl⟩
    · have hm1 : 4 * k - 1 = 4 * (k - 1) + 3 := by ring
      have hb1 := (abs_iterate_diff2Op_two_mod_four hh (k - 1)).2.2.2
      have hb2 := (abs_iterate_diff2Op_two_mod_four hh k).1
      have hb3 := (abs_iterate_diff2Op_two_mod_four hh k).2.1
      calc
        |(-2) * (1 / 16 : ℝ) * ((diff2Op (1 / 16))^[2] h) (4 * k - 1) +
            (1 - 4 * (1 / 16)) * ((diff2Op (1 / 16))^[2] h) (4 * k) -
            2 * (1 / 16) * ((diff2Op (1 / 16))^[2] h) (4 * k + 1)|
          ≤ |(-2) * (1 / 16 : ℝ) * ((diff2Op (1 / 16))^[2] h) (4 * k - 1) +
              (1 - 4 * (1 / 16)) * ((diff2Op (1 / 16))^[2] h) (4 * k)| +
              |2 * (1 / 16) * ((diff2Op (1 / 16))^[2] h) (4 * k + 1)| := abs_sub _ _
        _ ≤ |(-2) * (1 / 16 : ℝ) * ((diff2Op (1 / 16))^[2] h) (4 * k - 1)| +
              |(1 - 4 * (1 / 16)) * ((diff2Op (1 / 16))^[2] h) (4 * k)| +
              |2 * (1 / 16) * ((diff2Op (1 / 16))^[2] h) (4 * k + 1)| := by
          linarith [abs_add_le ((-2) * (1 / 16 : ℝ) * ((diff2Op (1 / 16))^[2] h) (4 * k - 1))
            ((1 - 4 * (1 / 16)) * ((diff2Op (1 / 16))^[2] h) (4 * k))]
        _ = (1 / 8) * |((diff2Op (1 / 16))^[2] h) (4 * (k - 1) + 3)| +
              (3 / 4) * |((diff2Op (1 / 16))^[2] h) (4 * k)| +
              (1 / 8) * |((diff2Op (1 / 16))^[2] h) (4 * k + 1)| := by
          rw [hm1, abs_mul, abs_mul, abs_mul]; norm_num
        _ ≤ (1 / 8) * ((3 / 4) * B) + (3 / 4) * ((5 / 16) * B) + (1 / 8) * ((1 / 4) * B) := by
          linarith
        _ ≤ (1 / 2) * B := by linarith
    · have hm1 : 4 * k + 1 - 1 = 4 * k := by ring
      have hp1 : 4 * k + 1 + 1 = 4 * k + 2 := by ring
      have hb1 := (abs_iterate_diff2Op_two_mod_four hh k).1
      have hb2 := (abs_iterate_diff2Op_two_mod_four hh k).2.1
      have hb3 := (abs_iterate_diff2Op_two_mod_four hh k).2.2.1
      calc
        |(-2) * (1 / 16 : ℝ) * ((diff2Op (1 / 16))^[2] h) (4 * k + 1 - 1) +
            (1 - 4 * (1 / 16)) * ((diff2Op (1 / 16))^[2] h) (4 * k + 1) -
            2 * (1 / 16) * ((diff2Op (1 / 16))^[2] h) (4 * k + 1 + 1)|
          ≤ |(-2) * (1 / 16 : ℝ) * ((diff2Op (1 / 16))^[2] h) (4 * k + 1 - 1) +
              (1 - 4 * (1 / 16)) * ((diff2Op (1 / 16))^[2] h) (4 * k + 1)| +
              |2 * (1 / 16) * ((diff2Op (1 / 16))^[2] h) (4 * k + 1 + 1)| := abs_sub _ _
        _ ≤ |(-2) * (1 / 16 : ℝ) * ((diff2Op (1 / 16))^[2] h) (4 * k + 1 - 1)| +
              |(1 - 4 * (1 / 16)) * ((diff2Op (1 / 16))^[2] h) (4 * k + 1)| +
              |2 * (1 / 16) * ((diff2Op (1 / 16))^[2] h) (4 * k + 1 + 1)| := by
          linarith [abs_add_le ((-2) * (1 / 16 : ℝ) * ((diff2Op (1 / 16))^[2] h) (4 * k + 1 - 1))
            ((1 - 4 * (1 / 16)) * ((diff2Op (1 / 16))^[2] h) (4 * k + 1))]
        _ = (1 / 8) * |((diff2Op (1 / 16))^[2] h) (4 * k)| +
              (3 / 4) * |((diff2Op (1 / 16))^[2] h) (4 * k + 1)| +
              (1 / 8) * |((diff2Op (1 / 16))^[2] h) (4 * k + 2)| := by
          rw [hm1, hp1, abs_mul, abs_mul, abs_mul]; norm_num
        _ ≤ (1 / 8) * ((5 / 16) * B) + (3 / 4) * ((1 / 4) * B) + (1 / 8) * ((5 / 16) * B) := by
          linarith
        _ ≤ (1 / 2) * B := by linarith
    · have hm1 : 4 * k + 2 - 1 = 4 * k + 1 := by ring
      have hp1 : 4 * k + 2 + 1 = 4 * k + 3 := by ring
      have hb1 := (abs_iterate_diff2Op_two_mod_four hh k).2.1
      have hb2 := (abs_iterate_diff2Op_two_mod_four hh k).2.2.1
      have hb3 := (abs_iterate_diff2Op_two_mod_four hh k).2.2.2
      calc
        |(-2) * (1 / 16 : ℝ) * ((diff2Op (1 / 16))^[2] h) (4 * k + 2 - 1) +
            (1 - 4 * (1 / 16)) * ((diff2Op (1 / 16))^[2] h) (4 * k + 2) -
            2 * (1 / 16) * ((diff2Op (1 / 16))^[2] h) (4 * k + 2 + 1)|
          ≤ |(-2) * (1 / 16 : ℝ) * ((diff2Op (1 / 16))^[2] h) (4 * k + 2 - 1) +
              (1 - 4 * (1 / 16)) * ((diff2Op (1 / 16))^[2] h) (4 * k + 2)| +
              |2 * (1 / 16) * ((diff2Op (1 / 16))^[2] h) (4 * k + 2 + 1)| := abs_sub _ _
        _ ≤ |(-2) * (1 / 16 : ℝ) * ((diff2Op (1 / 16))^[2] h) (4 * k + 2 - 1)| +
              |(1 - 4 * (1 / 16)) * ((diff2Op (1 / 16))^[2] h) (4 * k + 2)| +
              |2 * (1 / 16) * ((diff2Op (1 / 16))^[2] h) (4 * k + 2 + 1)| := by
          linarith [abs_add_le ((-2) * (1 / 16 : ℝ) * ((diff2Op (1 / 16))^[2] h) (4 * k + 2 - 1))
            ((1 - 4 * (1 / 16)) * ((diff2Op (1 / 16))^[2] h) (4 * k + 2))]
        _ = (1 / 8) * |((diff2Op (1 / 16))^[2] h) (4 * k + 1)| +
              (3 / 4) * |((diff2Op (1 / 16))^[2] h) (4 * k + 2)| +
              (1 / 8) * |((diff2Op (1 / 16))^[2] h) (4 * k + 3)| := by
          rw [hm1, hp1, abs_mul, abs_mul, abs_mul]; norm_num
        _ ≤ (1 / 8) * ((1 / 4) * B) + (3 / 4) * ((5 / 16) * B) + (1 / 8) * ((3 / 4) * B) := by
          linarith
        _ ≤ (1 / 2) * B := by linarith
    · have hm1 : 4 * k + 3 - 1 = 4 * k + 2 := by ring
      have hp1 : 4 * k + 3 + 1 = 4 * (k + 1) := by ring
      have h42 : 4 * k + 2 = 2 * (2 * k + 1) := by ring
      have h43 : 4 * k + 3 = 2 * (2 * k + 1) + 1 := by ring
      have h44 : 4 * (k + 1) = 2 * (2 * (k + 1)) := by ring
      have hev : ∀ r : ℤ, ((diff2Op (1 / 16))^[2] h) (2 * r) =
          (1 / 4) * diff2Op (1 / 16) h (r - 1) + (1 / 4) * diff2Op (1 / 16) h r := by
        intro r; rw [iterate_two_apply, diff2Op_even]; ring
      have hodd : ∀ r : ℤ, ((diff2Op (1 / 16))^[2] h) (2 * r + 1) =
          -(1 / 8) * diff2Op (1 / 16) h (r - 1) + (3 / 4) * diff2Op (1 / 16) h r -
            (1 / 8) * diff2Op (1 / 16) h (r + 1) := by
        intro r; rw [iterate_two_apply, diff2Op_odd]; ring
      have h42m : 2 * k + 1 - 1 = 2 * k := by ring
      have h43p : 2 * k + 1 + 1 = 2 * (k + 1) := by ring
      have h44m : 2 * (k + 1) - 1 = 2 * k + 1 := by ring
      have hk1 : k + 1 - 1 = k := by ring
      have heq : (-2) * (1 / 16 : ℝ) * ((diff2Op (1 / 16))^[2] h) (4 * k + 3 - 1) +
            (1 - 4 * (1 / 16)) * ((diff2Op (1 / 16))^[2] h) (4 * k + 3) -
            2 * (1 / 16) * ((diff2Op (1 / 16))^[2] h) (4 * k + 3 + 1) =
          -(3 / 32) * h (k - 1) + (5 / 16) * h k - (3 / 32) * h (k + 1) := by
        rw [hm1, hp1, h42, h43, h44, hev, hodd, hev, h42m, h43p, h44m,
          diff2Op_even, diff2Op_odd, diff2Op_even, hk1]
        ring
      rw [heq]
      calc
        |-(3 / 32 : ℝ) * h (k - 1) + (5 / 16) * h k - (3 / 32) * h (k + 1)|
          ≤ |-(3 / 32 : ℝ) * h (k - 1) + (5 / 16) * h k| + |(3 / 32) * h (k + 1)| := abs_sub _ _
        _ ≤ |-(3 / 32 : ℝ) * h (k - 1)| + |(5 / 16) * h k| + |(3 / 32) * h (k + 1)| := by
          linarith [abs_add_le (-(3 / 32 : ℝ) * h (k - 1)) ((5 / 16) * h k)]
        _ = (3 / 32) * |h (k - 1)| + (5 / 16) * |h k| + (3 / 32) * |h (k + 1)| := by
          simp [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 32),
            abs_of_pos (by norm_num : (0 : ℝ) < 5 / 16)]
        _ ≤ (3 / 32) * B + (5 / 16) * B + (3 / 32) * B := by
          linarith [hh (k - 1), hh k, hh (k + 1)]
        _ = (1 / 2) * B := by ring

/-- Three-step $\ell^\infty$ contraction of $D_2(1/16)$ with the JSR-certified factor $13 / 16$. -/
theorem abs_iterate_diff2Op_three_le_thirteen_sixteenths {h : ℤ → ℝ} {B : ℝ}
    (hh : ∀ i, |h i| ≤ B) (n : ℤ) :
    |((diff2Op (1 / 16))^[3] h) n| ≤ (13 / 16) * B := by
  have hB : 0 ≤ B := le_trans (abs_nonneg (h 0)) (hh 0)
  linarith [abs_iterate_diff2Op_three_le hh n]

/-- Constructive contraction rate $\mu = 934 / 1000 \in (0, 1)$ for $D_2(1/16)$. -/
def dglContractRate : ℝ := 934 / 1000

/-- Constructive contraction prefactor $C_D = \mu^{-2} \ge 1$ for $D_2(1/16)$. -/
def dglContractConst : ℝ := 1 / dglContractRate ^ 2

/-- `dglContractRate` lies in `(0, 1)`. -/
theorem dglContractRate_mem_Ioo : dglContractRate ∈ Set.Ioo (0 : ℝ) 1 := by
  dsimp [dglContractRate]; constructor <;> norm_num

/-- `dglContractConst` is at least `1`. -/
theorem one_le_dglContractConst : 1 ≤ dglContractConst := by
  dsimp [dglContractConst, dglContractRate]; norm_num

/-- Geometric $\ell^\infty$ contraction of $D_2(1/16)$ (Eq. (6) and the second
part of Theorem 2.1): `‖D_2^k h‖_∞ ≤ C_D * μ^k * B` for all `k : ℕ`. -/
theorem diff2Op_one_sixteenth_contractive {h : ℤ → ℝ} {B : ℝ} (hh : ∀ i, |h i| ≤ B)
    (k : ℕ) (n : ℤ) :
    |((diff2Op (1 / 16))^[k] h) n| ≤ dglContractConst * dglContractRate ^ k * B := by
  have hB : 0 ≤ B := le_trans (abs_nonneg (h 0)) (hh 0)
  have hrate_pos : 0 < dglContractRate := dglContractRate_mem_Ioo.1
  have hrate_le : dglContractRate ≤ 1 := dglContractRate_mem_Ioo.2.le
  have hthree_rate : (13 / 16 : ℝ) ≤ dglContractRate ^ 3 :=
    (thirteen_sixteenths_lt_cube.1).le
  have h3q : ∀ q : ℕ, ∀ m : ℤ,
      |((diff2Op (1 / 16))^[3 * q] h) m| ≤ dglContractRate ^ (3 * q) * B := by
    intro q
    induction q with
    | zero =>
      intro m; simpa using hh m
    | succ q ih =>
      intro m
      have hcomp : 3 * (q + 1) = 3 + 3 * q := by ring
      rw [hcomp, Function.iterate_add_apply]
      calc
        |((diff2Op (1 / 16))^[3] ((diff2Op (1 / 16))^[3 * q] h)) m|
          ≤ (13 / 16) * (dglContractRate ^ (3 * q) * B) :=
          abs_iterate_diff2Op_three_le_thirteen_sixteenths ih m
        _ ≤ dglContractRate ^ 3 * (dglContractRate ^ (3 * q) * B) :=
          mul_le_mul_of_nonneg_right hthree_rate (by positivity)
        _ = dglContractRate ^ (3 + 3 * q) * B := by
          rw [pow_add]; ring
  have hk_div : 3 * (k / 3) + k % 3 = k := Nat.div_add_mod k 3
  have hrem : ∀ r : ℕ, ∀ m : ℤ,
      |((diff2Op (1 / 16))^[3 * (k / 3) + r] h) m| ≤ dglContractRate ^ (3 * (k / 3)) * B := by
    intro r
    induction r with
    | zero =>
      intro m; simpa using h3q (k / 3) m
    | succ r ihr =>
      intro m
      have hsucc : 3 * (k / 3) + (r + 1) = (3 * (k / 3) + r) + 1 := by ring
      rw [hsucc, Function.iterate_succ_apply']
      exact abs_diff2Op_one_sixteenth_le ihr m
  have hpow_le : dglContractRate ^ (3 * (k / 3)) ≤ dglContractConst * dglContractRate ^ k := by
    have hr_le2 : k % 3 ≤ 2 := by omega
    have hpow_r : dglContractRate ^ (k % 3) ≥ dglContractRate ^ 2 :=
      pow_le_pow_of_le_one hrate_pos.le hrate_le hr_le2
    have hmul : dglContractRate ^ 2 * dglContractRate ^ (3 * (k / 3)) ≤ dglContractRate ^ k := by
      calc
        dglContractRate ^ 2 * dglContractRate ^ (3 * (k / 3))
          ≤ dglContractRate ^ (k % 3) * dglContractRate ^ (3 * (k / 3)) :=
          mul_le_mul_of_nonneg_right hpow_r (by positivity)
        _ = dglContractRate ^ (3 * (k / 3) + k % 3) := by rw [← pow_add, add_comm]
        _ = dglContractRate ^ k := by rw [hk_div]
    have hsq_pos : 0 < dglContractRate ^ 2 := by positivity
    dsimp [dglContractConst]
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hsq_pos, mul_comm]
    exact hmul
  calc
    |((diff2Op (1 / 16))^[k] h) n|
      = |((diff2Op (1 / 16))^[3 * (k / 3) + k % 3] h) n| := by rw [hk_div]
    _ ≤ dglContractRate ^ (3 * (k / 3)) * B := hrem (k % 3) n
    _ ≤ (dglContractConst * dglContractRate ^ k) * B :=
      mul_le_mul_of_nonneg_right hpow_le hB

/-! ### Global uniform $C^1$ convergence of $L_4(1/16)$ -/

private lemma tendstoUniformly_of_geom_step {f : ℕ → ℝ → ℝ} {M r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hstep : ∀ k : ℕ, ∀ t : ℝ, |f (k + 1) t - f k t| ≤ M * r ^ k) :
    ∃ V : ℝ → ℝ, TendstoUniformly f V atTop ∧
      (∀ k : ℕ, ∀ t : ℝ, |V t - f k t| ≤ M * r ^ k / (1 - r)) ∧
      (∀ k : ℕ, ∀ t : ℝ, |f k t - f 0 t| ≤ M / (1 - r)) := by
  have hM : 0 ≤ M := by
    have h0 := hstep 0 0
    simp only [pow_zero, mul_one] at h0
    exact le_trans (abs_nonneg _) h0
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hdist : ∀ k : ℕ, ∀ t : ℝ, dist (f k t) (f (k + 1) t) ≤ M * r ^ k := by
    intro k t
    rw [Real.dist_eq, abs_sub_comm]
    exact hstep k t
  have hlim_ex : ∀ t : ℝ, ∃ y : ℝ, Tendsto (fun k ↦ f k t) atTop (𝓝 y) := by
    intro t
    exact cauchySeq_tendsto_of_complete
      (cauchySeq_of_le_geometric r M hr1 fun k ↦ hdist k t)
  choose V hV using hlim_ex
  have hstep_sum : ∀ k q : ℕ, ∀ t : ℝ,
      |f (k + (q + 1)) t - f k t| ≤ M * r ^ k * ∑ j ∈ Finset.range (q + 1), r ^ j := by
    intro k q t
    induction q with
    | zero =>
      have h0 : k + (0 + 1) = k + 1 := by ring
      rw [h0]
      simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one]
      exact hstep k t
    | succ p ihp =>
      have hadd : k + (p + 1 + 1) = k + (p + 1) + 1 := by ring
      rw [hadd, Finset.sum_range_succ]
      calc
        |f (k + (p + 1) + 1) t - f k t|
          ≤ |f (k + (p + 1) + 1) t - f (k + (p + 1)) t| + |f (k + (p + 1)) t - f k t| := by
          have hsub : f (k + (p + 1) + 1) t - f k t =
              (f (k + (p + 1) + 1) t - f (k + (p + 1)) t) +
                (f (k + (p + 1)) t - f k t) := by ring
          rw [hsub]; exact abs_add_le _ _
        _ ≤ M * r ^ (k + (p + 1)) + M * r ^ k * ∑ j ∈ Finset.range (p + 1), r ^ j := by
          linarith [hstep (k + (p + 1)) t, ihp]
        _ = M * r ^ k * ((∑ j ∈ Finset.range (p + 1), r ^ j) + r ^ (p + 1)) := by
          rw [pow_add]; ring
  have hdiff_le : ∀ k m : ℕ, ∀ t : ℝ, |f (k + m) t - f k t| ≤ M * r ^ k / (1 - r) := by
    intro k m t
    cases m with
    | zero =>
      simp only [add_zero, sub_self, abs_zero]
      positivity
    | succ q =>
      have hsum_geom : ∑ j ∈ Finset.range (q + 1), r ^ j ≤ 1 / (1 - r) := by
        calc
          ∑ j ∈ Finset.range (q + 1), r ^ j = (r ^ (q + 1) - 1) / (r - 1) :=
            geom_sum_eq hr1.ne (q + 1)
          _ = (1 - r ^ (q + 1)) / (1 - r) := by
            rw [← neg_sub r 1, ← neg_sub (r ^ (q + 1)) 1, neg_div_neg_eq]
          _ ≤ 1 / (1 - r) := by
            apply div_le_div_of_nonneg_right _ h1r.le
            linarith [pow_nonneg hr0 (q + 1)]
      calc
        |f (k + (q + 1)) t - f k t|
          ≤ M * r ^ k * ∑ j ∈ Finset.range (q + 1), r ^ j := hstep_sum k q t
        _ ≤ M * r ^ k * (1 / (1 - r)) :=
          mul_le_mul_of_nonneg_left hsum_geom (by positivity)
        _ = M * r ^ k / (1 - r) := by ring
  have htail : ∀ k : ℕ, ∀ t : ℝ, |V t - f k t| ≤ M * r ^ k / (1 - r) := by
    intro k t
    have hcomp : (fun m : ℕ ↦ |f (k + m) t - f k t|) =
        (fun x : ℕ ↦ |((fun n ↦ f n t) ∘ fun a ↦ a + k) x - f k t|) := by
      ext m; simp [Nat.add_comm]
    have ht_shift : Tendsto (fun m ↦ |f (k + m) t - f k t|) atTop (𝓝 |V t - f k t|) := by
      rw [hcomp]
      exact ((hV t).comp (tendsto_add_atTop_nat k)).sub_const (f k t) |>.abs
    exact le_of_tendsto' ht_shift fun m ↦ hdiff_le k m t
  have hzero : ∀ k : ℕ, ∀ t : ℝ, |f k t - f 0 t| ≤ M / (1 - r) := by
    intro k t
    have h0 := hdiff_le 0 k t
    simpa only [zero_add, pow_zero, mul_one] using h0
  refine ⟨V, ?_, htail, hzero⟩
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have htend : Tendsto (fun k : ℕ ↦ M * r ^ k / (1 - r)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun k : ℕ ↦ r ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
    simpa using (h0.const_mul M).div_const (1 - r)
  filter_upwards [(tendsto_order.mp htend).2 ε hε] with k hk t
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (htail k t) hk

private lemma integral_cell_sub_const_le {V : ℝ → ℝ} (hV : Continuous V) {k : ℕ} (j : ℤ)
    {c δ : ℝ} (hδ : ∀ s ∈ Set.Icc ((j : ℝ) * (2 : ℝ)⁻¹ ^ k)
      (((j + 1 : ℤ) : ℝ) * (2 : ℝ)⁻¹ ^ k), |c - V s| ≤ δ) :
    |c * (2 : ℝ)⁻¹ ^ k -
        ∫ s in ((j : ℝ) * (2 : ℝ)⁻¹ ^ k)..(((j + 1 : ℤ) : ℝ) * (2 : ℝ)⁻¹ ^ k), V s| ≤
      δ * (2 : ℝ)⁻¹ ^ k := by
  set a : ℝ := (j : ℝ) * (2 : ℝ)⁻¹ ^ k
  set b : ℝ := ((j + 1 : ℤ) : ℝ) * (2 : ℝ)⁻¹ ^ k
  have hinv_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ k := by positivity
  have hab : a ≤ b := by
    dsimp [a, b]
    exact mul_le_mul_of_nonneg_right (by push_cast; linarith) hinv_pos.le
  have hba : b - a = (2 : ℝ)⁻¹ ^ k := by
    dsimp [a, b]; push_cast; ring
  have hconst : ∫ _ in a..b, c = c * (2 : ℝ)⁻¹ ^ k := by
    rw [intervalIntegral.integral_const, smul_eq_mul, hba, mul_comm]
  have hint_c : IntervalIntegrable (fun _ : ℝ ↦ c) volume a b :=
    continuous_const.intervalIntegrable a b
  have hint_V : IntervalIntegrable V volume a b := hV.intervalIntegrable a b
  rw [← hconst, ← intervalIntegral.integral_sub hint_c hint_V]
  calc
    |∫ s in a..b, (c - V s)|
      ≤ ∫ s in a..b, |c - V s| :=
      intervalIntegral.abs_integral_le_integral_abs hab
    _ ≤ ∫ _ in a..b, δ :=
      intervalIntegral.integral_mono_on hab (hint_c.sub hint_V).abs
        (continuous_const.intervalIntegrable a b) (fun s hs ↦ hδ s hs)
    _ = δ * (2 : ℝ)⁻¹ ^ k := by
      rw [intervalIntegral.integral_const, smul_eq_mul, hba, mul_comm]

/-- Two-step $\ell^\infty$ contraction of $D_2(\omega)$ for every $\omega \in (0, 1/8)$. -/
private lemma diff2Op_two_step_le_of_mem_Ioo {ω : ℝ} (hω : ω ∈ Set.Ioo (0 : ℝ) (1 / 8))
    {h : ℤ → ℝ} {B : ℝ} (hB : ∀ i : ℤ, |h i| ≤ B) :
    (∀ i : ℤ, |diff2Op ω h i| ≤ B) ∧
      (∀ i : ℤ, |((diff2Op ω)^[2] h) i| ≤ max (4 * ω * (1 + 8 * ω)) (1 - 4 * ω) * B) := by
  have hω0 : 0 < ω := hω.1
  have hω1 : ω < 1 / 8 := hω.2
  have hB0 : 0 ≤ B := le_trans (abs_nonneg (h 0)) (hB 0)
  have hstep1 : ∀ i : ℤ, |diff2Op ω h i| ≤ B := by
    intro i
    rcases Int.even_or_odd' i with ⟨r, rfl | rfl⟩
    · rw [diff2Op_even]
      have htri := abs_add_le (4 * ω * h (r - 1)) (4 * ω * h r)
      simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos hω0] at htri
      have hsum : 4 * ω * |h (r - 1)| + 4 * ω * |h r| ≤ (8 * ω) * B := by
        nlinarith [hB (r - 1), hB r]
      exact le_trans htri (le_trans hsum (by nlinarith))
    · rw [diff2Op_odd]
      have htri := abs_sub ((-2) * ω * h (r - 1) + (1 - 4 * ω) * h r) (2 * ω * h (r + 1))
      have htri2 := abs_add_le ((-2) * ω * h (r - 1)) ((1 - 4 * ω) * h r)
      simp only [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hω0,
        abs_of_pos (by linarith : 0 < 1 - 4 * ω)] at htri htri2
      nlinarith [hB (r - 1), hB r, hB (r + 1)]
  have hstep1_even : ∀ r : ℤ, |diff2Op ω h (2 * r)| ≤ (8 * ω) * B := by
    intro r
    rw [diff2Op_even]
    have htri := abs_add_le (4 * ω * h (r - 1)) (4 * ω * h r)
    simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos hω0] at htri
    nlinarith [hB (r - 1), hB r]
  refine ⟨hstep1, fun n ↦ ?_⟩
  rw [Function.iterate_succ_apply', Function.iterate_one]
  rcases Int.even_or_odd' n with ⟨m, rfl | rfl⟩ <;> rcases Int.even_or_odd' m with ⟨i, rfl | rfl⟩
  · rw [diff2Op_even]
    have hm1 : 2 * i - 1 = 2 * (i - 1) + 1 := by ring
    have htri := abs_add_le (4 * ω * diff2Op ω h (2 * i - 1)) (4 * ω * diff2Op ω h (2 * i))
    simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos hω0] at htri
    have h1 := hstep1 (2 * i - 1)
    have h2 := hstep1_even i
    have hbd : 4 * ω * |diff2Op ω h (2 * i - 1)| + 4 * ω * |diff2Op ω h (2 * i)| ≤
        4 * ω * (1 + 8 * ω) * B := by
      nlinarith
    exact le_trans htri (le_trans hbd (mul_le_mul_of_nonneg_right (le_max_left _ _) hB0))
  · rw [diff2Op_even]
    have hadd : 2 * i + 1 - 1 = 2 * i := by ring
    rw [hadd]
    have htri := abs_add_le (4 * ω * diff2Op ω h (2 * i)) (4 * ω * diff2Op ω h (2 * i + 1))
    simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos hω0] at htri
    have h1 := hstep1_even i
    have h2 := hstep1 (2 * i + 1)
    have hbd : 4 * ω * |diff2Op ω h (2 * i)| + 4 * ω * |diff2Op ω h (2 * i + 1)| ≤
        4 * ω * (1 + 8 * ω) * B := by
      nlinarith
    exact le_trans htri (le_trans hbd (mul_le_mul_of_nonneg_right (le_max_left _ _) hB0))
  · rw [diff2Op_odd]
    have hm1 : 2 * i - 1 = 2 * (i - 1) + 1 := by ring
    rw [hm1, diff2Op_odd, diff2Op_even, diff2Op_odd]
    have hid :
        (-2) * ω * ((-2) * ω * h (i - 1 - 1) + (1 - 4 * ω) * h (i - 1) - 2 * ω * h (i - 1 + 1)) +
        (1 - 4 * ω) * (4 * ω * h (i - 1) + 4 * ω * h i) -
        2 * ω * ((-2) * ω * h (i - 1) + (1 - 4 * ω) * h i - 2 * ω * h (i + 1)) =
        (4 * ω ^ 2) * h (i - 2) + (2 * ω - 4 * ω ^ 2) * h (i - 1) +
          (2 * ω - 4 * ω ^ 2) * h i + (4 * ω ^ 2) * h (i + 1) := by
      have h1 : i - 1 + 1 = i := by ring
      have h2 : i - 1 - 1 = i - 2 := by ring
      rw [h1, h2]; ring
    rw [hid]
    have hc1 : 0 ≤ 4 * ω ^ 2 := by positivity
    have hc2 : 0 ≤ 2 * ω - 4 * ω ^ 2 := by nlinarith
    have htri1 := abs_add_le
      ((4 * ω ^ 2) * h (i - 2) + (2 * ω - 4 * ω ^ 2) * h (i - 1) + (2 * ω - 4 * ω ^ 2) * h i)
      ((4 * ω ^ 2) * h (i + 1))
    have htri2 := abs_add_le
      ((4 * ω ^ 2) * h (i - 2) + (2 * ω - 4 * ω ^ 2) * h (i - 1)) ((2 * ω - 4 * ω ^ 2) * h i)
    have htri3 := abs_add_le ((4 * ω ^ 2) * h (i - 2)) ((2 * ω - 4 * ω ^ 2) * h (i - 1))
    simp only [abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos hω0,
      abs_of_nonneg hc2] at htri1 htri2 htri3
    have hbd : 4 * ω ^ 2 * |h (i - 2)| + (2 * ω - 4 * ω ^ 2) * |h (i - 1)| +
        (2 * ω - 4 * ω ^ 2) * |h i| + 4 * ω ^ 2 * |h (i + 1)| ≤ (1 - 4 * ω) * B := by
      have h4w : 4 * ω ≤ 1 - 4 * ω := by linarith
      nlinarith [hB (i - 2), hB (i - 1), hB i, hB (i + 1)]
    exact le_trans htri1 (le_trans (by linarith)
      (le_trans hbd (mul_le_mul_of_nonneg_right (le_max_right _ _) hB0)))
  · rw [diff2Op_odd]
    have hadd1 : 2 * i + 1 - 1 = 2 * i := by ring
    have hadd2 : 2 * i + 1 + 1 = 2 * (i + 1) := by ring
    rw [hadd1, hadd2, diff2Op_even, diff2Op_odd, diff2Op_even]
    have hid : (-2) * ω * (4 * ω * h (i - 1) + 4 * ω * h i) +
        (1 - 4 * ω) * ((-2) * ω * h (i - 1) + (1 - 4 * ω) * h i - 2 * ω * h (i + 1)) -
        2 * ω * (4 * ω * h (i + 1 - 1) + 4 * ω * h (i + 1)) =
        (-2 * ω) * h (i - 1) + (1 - 8 * ω) * h i + (-2 * ω) * h (i + 1) := by
      have h1 : i + 1 - 1 = i := by ring
      rw [h1]; ring
    rw [hid]
    have htri1 := abs_add_le ((-2 * ω) * h (i - 1) + (1 - 8 * ω) * h i) ((-2 * ω) * h (i + 1))
    have htri2 := abs_add_le ((-2 * ω) * h (i - 1)) ((1 - 8 * ω) * h i)
    simp only [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hω0,
      abs_of_pos (by linarith : 0 < 1 - 8 * ω)] at htri1 htri2
    have hbd : 2 * ω * |h (i - 1)| + (1 - 8 * ω) * |h i| + 2 * ω * |h (i + 1)| ≤
        (1 - 4 * ω) * B := by
      nlinarith [hB (i - 1), hB i, hB (i + 1)]
    exact le_trans htri1 (le_trans (by linarith)
      (le_trans hbd (mul_le_mul_of_nonneg_right (le_max_right _ _) hB0)))

/-- Geometric $\ell^\infty$ contraction of $D_2(\omega)$ for every $\omega \in (0, 1/8)$. -/
theorem diff2Op_contractive_of_mem_Ioo {ω : ℝ} (hω : ω ∈ Set.Ioo (0 : ℝ) (1 / 8)) :
    ∃ (C_D μ : ℝ), 1 ≤ C_D ∧ 0 ≤ μ ∧ μ < 1 ∧
      ∀ {h : ℤ → ℝ} {B : ℝ}, (∀ i : ℤ, |h i| ≤ B) →
        ∀ (k : ℕ) (i : ℤ), |((diff2Op ω)^[k] h) i| ≤ C_D * μ ^ k * B := by
  have hω0 : 0 < ω := hω.1
  have hω1 : ω < 1 / 8 := hω.2
  let ρ : ℝ := max (4 * ω * (1 + 8 * ω)) (1 - 4 * ω)
  have hρ_pos : 0 < ρ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hρ_lt : ρ < 1 := by
    refine max_lt ?_ (by linarith)
    have hfac : 1 - 4 * ω * (1 + 8 * ω) = (1 - 8 * ω) * (1 + 4 * ω) := by ring
    have hpos : 0 < (1 - 8 * ω) * (1 + 4 * ω) := mul_pos (by linarith) (by linarith)
    linarith
  let μ : ℝ := Real.sqrt ρ
  let C_D : ℝ := 1 / μ
  have hμ_pos : 0 < μ := Real.sqrt_pos.mpr hρ_pos
  have hμ_lt : μ < 1 := Real.sqrt_lt' (by norm_num) |>.mpr (by simpa using hρ_lt)
  have hCD : 1 ≤ C_D := (one_le_div hμ_pos).mpr hμ_lt.le
  refine ⟨C_D, μ, hCD, hμ_pos.le, hμ_lt, ?_⟩
  intro h B hB k i
  have hB0 : 0 ≤ B := le_trans (abs_nonneg (h 0)) (hB 0)
  have h2q : ∀ q : ℕ, ∀ j : ℤ, |((diff2Op ω)^[2 * q] h) j| ≤ ρ ^ q * B := by
    intro q
    induction q with
    | zero => intro j; simpa using hB j
    | succ q ih =>
      intro j
      have hmul : 2 * (q + 1) = 2 + 2 * q := by ring
      rw [hmul, Function.iterate_add_apply]
      have htwo := (diff2Op_two_step_le_of_mem_Ioo hω ih).2 j
      have hid : ρ * (ρ ^ q * B) = ρ ^ (q + 1) * B := by rw [pow_succ']; ring
      linarith
  have hμ2 : μ ^ 2 = ρ := Real.sq_sqrt hρ_pos.le
  rcases Nat.even_or_odd' k with ⟨q, rfl | rfl⟩
  · have h1 := h2q q i
    have hpow : ρ ^ q = μ ^ (2 * q) := by rw [pow_mul, hμ2]
    rw [hpow] at h1
    calc
      |((diff2Op ω)^[2 * q] h) i| ≤ 1 * (μ ^ (2 * q) * B) := by linarith
      _ ≤ C_D * (μ ^ (2 * q) * B) := mul_le_mul_of_nonneg_right hCD (by positivity)
      _ = C_D * μ ^ (2 * q) * B := by ring
  · have hadd : 2 * q + 1 = 1 + 2 * q := by ring
    rw [hadd, Function.iterate_add_apply, Function.iterate_one]
    have h1 := (diff2Op_two_step_le_of_mem_Ioo hω (h2q q)).1 i
    have hpow : ρ ^ q = μ ^ (2 * q) := by rw [pow_mul, hμ2]
    rw [hpow] at h1
    have hCμ : C_D * μ ^ (2 * q + 1) = μ ^ (2 * q) := by
      dsimp [C_D]
      rw [pow_succ', one_div, ← mul_assoc, inv_mul_cancel₀ hμ_pos.ne', one_mul]
    rw [← hadd, hCμ]
    exact h1

private lemma fourPoint_c1_convergence_aux {ω : ℝ} (hω : ω ∈ Set.Ioo (0 : ℝ) (1 / 8))
    {C_D μ : ℝ} (hCD : 1 ≤ C_D) (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    (hcontr : ∀ {h : ℤ → ℝ} {B : ℝ}, (∀ i : ℤ, |h i| ≤ B) →
      ∀ (k : ℕ) (i : ℤ), |((diff2Op ω)^[k] h) i| ≤ C_D * μ ^ k * B)
    {u₀ : ℤ → ℝ} (hu₀ : ∃ B₀ : ℝ, ∀ i, |u₀ i| ≤ B₀) :
    ∃ (V U : ℝ → ℝ),
      Continuous V ∧
      TendstoUniformly
        (fun k ↦ dyadicInterp k
          (fun i ↦ (2 : ℝ) ^ k * fwdDiff ((fourPointOp ω)^[k] u₀) i))
        V atTop ∧
      TendstoUniformly
        (fun k (t : ℝ) ↦
          (2 : ℝ) ^ k * fwdDiff ((fourPointOp ω)^[k] u₀) ⌊t * (2 : ℝ) ^ k⌋)
        V atTop ∧
      (∀ t : ℝ, U t = u₀ 0 + ∫ s in (0 : ℝ)..t, V s) ∧
      ContDiff ℝ 1 U ∧
      (∀ t : ℝ, deriv U t = V t) ∧
      (∃ B_U : ℝ, ∀ t : ℝ, |U t| ≤ B_U) ∧
      TendstoUniformly (fun k ↦ dyadicInterp k ((fourPointOp ω)^[k] u₀)) U atTop ∧
      (∀ ε > 0, ∃ K : ℕ, ∀ k ≥ K, ∀ i : ℤ,
        |((fourPointOp ω)^[k] u₀) i - U ((i : ℝ) * (2 : ℝ)⁻¹ ^ k)| < ε) := by
  have hω0 : 0 < ω := hω.1
  have hω1 : ω < 1 / 8 := hω.2
  rcases hu₀ with ⟨B₀, hB₀⟩
  have hB₀_nonneg : 0 ≤ B₀ := le_trans (abs_nonneg (u₀ 0)) (hB₀ 0)
  let u : ℕ → ℤ → ℝ := fun k ↦ (fourPointOp ω)^[k] u₀
  let e : ℕ → ℤ → ℝ := fun k i ↦ (2 : ℝ) ^ k * fwdDiff (u k) i
  let h : ℕ → ℤ → ℝ := fun k ↦ fwdDiff (e k)
  have he_succ : ∀ k : ℕ, e (k + 1) = scaledDerivOp ω (e k) := by
    intro k; ext n
    exact scaled_fwdDiff_iterate_fourPointOp ω k u₀ n
  have hh_iter : ∀ k : ℕ, h k = (diff2Op ω)^[k] (h 0) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ← ih]
      ext n
      change fwdDiff (e (k + 1)) n = diff2Op ω (fwdDiff (e k)) n
      rw [he_succ k, fwdDiff_scaledDerivOp]
  have he0_bound : ∀ i : ℤ, |e 0 i| ≤ 2 * B₀ := by
    intro i
    dsimp [e, u]
    simp only [pow_zero, one_mul]
    rw [fwdDiff_apply]
    calc
      |u₀ (i + 1) - u₀ i| ≤ |u₀ (i + 1)| + |u₀ i| := abs_sub _ _
      _ ≤ B₀ + B₀ := add_le_add (hB₀ (i + 1)) (hB₀ i)
      _ = 2 * B₀ := by ring
  have hh0_bound : ∀ i : ℤ, |h 0 i| ≤ 4 * B₀ := by
    intro i
    dsimp [h]
    rw [fwdDiff_apply]
    calc
      |e 0 (i + 1) - e 0 i| ≤ |e 0 (i + 1)| + |e 0 i| := abs_sub _ _
      _ ≤ 2 * B₀ + 2 * B₀ := add_le_add (he0_bound (i + 1)) (he0_bound i)
      _ = 4 * B₀ := by ring
  set C_h : ℝ := C_D * (4 * B₀)
  have hC_h_nonneg : 0 ≤ C_h := by positivity
  have hh_bound : ∀ k : ℕ, ∀ i : ℤ, |h k i| ≤ C_h * μ ^ k := by
    intro k i
    rw [hh_iter k]
    calc
      |((diff2Op ω)^[k] (h 0)) i|
        ≤ C_D * μ ^ k * (4 * B₀) := hcontr hh0_bound k i
      _ = C_h * μ ^ k := by dsimp [C_h]; ring
  have he_interp_step : ∀ k : ℕ, ∀ t : ℝ,
      |dyadicInterp (k + 1) (e (k + 1)) t - dyadicInterp k (e k) t| ≤
        ((1 / 2) * C_h) * μ ^ k := by
    intro k t
    refine abs_dyadicInterp_succ_sub_le (fun i ↦ ?_) (fun i ↦ ?_) t
    · rw [he_succ k, scaledDerivOp_even]
      have heq : 2 * ω * e k (i - 1) + e k i - 2 * ω * e k (i + 1) - e k i =
          -(2 * ω) * h k i - (2 * ω) * h k (i - 1) := by
        have hi : i - 1 + 1 = i := by ring
        simp only [h, fwdDiff_apply, hi]; ring
      rw [heq]
      calc
        |-(2 * ω) * h k i - (2 * ω) * h k (i - 1)|
          ≤ |-(2 * ω) * h k i| + |(2 * ω) * h k (i - 1)| := abs_sub _ _
        _ = (2 * ω) * |h k i| + (2 * ω) * |h k (i - 1)| := by
          simp only [abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2), abs_of_pos hω0]
        _ ≤ (2 * ω) * (C_h * μ ^ k) + (2 * ω) * (C_h * μ ^ k) := by
          nlinarith [hh_bound k i, hh_bound k (i - 1)]
        _ ≤ ((1 / 2) * C_h) * μ ^ k := by
          have : 0 ≤ C_h * μ ^ k := mul_nonneg hC_h_nonneg (pow_nonneg hμ0 k)
          nlinarith
    · rw [he_succ k, scaledDerivOp_odd]
      have heq : (-2) * ω * e k (i - 1) + e k i + 2 * ω * e k (i + 1) -
            (e k i + e k (i + 1)) / 2 =
          (2 * ω) * h k (i - 1) - (1 / 2 - 2 * ω) * h k i := by
        have hi : i - 1 + 1 = i := by ring
        simp only [h, fwdDiff_apply, hi]; ring
      rw [heq]
      calc
        |(2 * ω) * h k (i - 1) - (1 / 2 - 2 * ω) * h k i|
          ≤ |(2 * ω) * h k (i - 1)| + |(1 / 2 - 2 * ω) * h k i| := abs_sub _ _
        _ = (2 * ω) * |h k (i - 1)| + (1 / 2 - 2 * ω) * |h k i| := by
          simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hω0,
            abs_of_pos (by linarith : 0 < 1 / 2 - 2 * ω)]
        _ ≤ (2 * ω) * (C_h * μ ^ k) + (1 / 2 - 2 * ω) * (C_h * μ ^ k) := by
          nlinarith [hh_bound k (i - 1), hh_bound k i]
        _ = ((1 / 2) * C_h) * μ ^ k := by ring
  rcases tendstoUniformly_of_geom_step (f := fun k t ↦ dyadicInterp k (e k) t)
    (M := (1 / 2) * C_h) hμ0 hμ1
    he_interp_step with ⟨V, hV_unif, hV_tail, he_zero⟩
  have hV_cont : Continuous V :=
    hV_unif.continuous
      (Filter.Eventually.of_forall fun k ↦ continuous_dyadicInterp k (e k)).frequently
  let δ : ℕ → ℝ := fun k ↦
    C_h * μ ^ k + (1 / 2) * C_h * μ ^ k / (1 - μ)
  have hδ_tend : Tendsto δ atTop (𝓝 0) := by
    have h0 : Tendsto (fun k : ℕ ↦ μ ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hμ0 hμ1
    simpa [δ] using (h0.const_mul C_h).add ((h0.const_mul ((1 / 2) * C_h)).div_const _)
  have he_floor_bound : ∀ k : ℕ, ∀ t : ℝ, |e k ⌊t * (2 : ℝ) ^ k⌋ - V t| ≤ δ k := by
    intro k t
    calc
      |e k ⌊t * (2 : ℝ) ^ k⌋ - V t|
        ≤ |e k ⌊t * (2 : ℝ) ^ k⌋ - dyadicInterp k (e k) t| + |dyadicInterp k (e k) t - V t| := by
        have hsub : e k ⌊t * (2 : ℝ) ^ k⌋ - V t =
            (e k ⌊t * (2 : ℝ) ^ k⌋ - dyadicInterp k (e k) t) + (dyadicInterp k (e k) t - V t) := by
          ring
        rw [hsub]; exact abs_add_le _ _
      _ ≤ δ k := by
        dsimp [δ]
        rw [abs_sub_comm (e k ⌊t * (2 : ℝ) ^ k⌋) (dyadicInterp k (e k) t),
          abs_sub_comm (dyadicInterp k (e k) t) (V t)]
        exact add_le_add (abs_dyadicInterp_sub_floor_le (hh_bound k) t) (hV_tail k t)
  have he_floor_unif : TendstoUniformly (fun k (t : ℝ) ↦ e k ⌊t * (2 : ℝ) ^ k⌋) V atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [(tendsto_order.mp hδ_tend).2 ε hε] with k hk t
    rw [Real.dist_eq, abs_sub_comm]
    exact lt_of_le_of_lt (he_floor_bound k t) hk
  set B_e : ℝ := 2 * B₀ + (1 / 2) * C_h / (1 - μ)
  have h1r_pos : 0 < 1 - μ := sub_pos.mpr hμ1
  have hB_e_nonneg : 0 ≤ B_e := by dsimp [B_e]; positivity
  have he_unif_bound : ∀ k : ℕ, ∀ i : ℤ, |e k i| ≤ B_e := by
    intro k i
    have hnode : e k i = dyadicInterp k (e k) ((i : ℝ) * (2 : ℝ)⁻¹ ^ k) :=
      (dyadicInterp_node k (e k) i).symm
    rw [hnode]
    calc
      |dyadicInterp k (e k) ((i : ℝ) * (2 : ℝ)⁻¹ ^ k)|
        ≤ |dyadicInterp k (e k) ((i : ℝ) * (2 : ℝ)⁻¹ ^ k) -
            dyadicInterp 0 (e 0) ((i : ℝ) * (2 : ℝ)⁻¹ ^ k)| +
            |dyadicInterp 0 (e 0) ((i : ℝ) * (2 : ℝ)⁻¹ ^ k)| := by
        linarith [abs_sub_abs_le_abs_sub
          (dyadicInterp k (e k) ((i : ℝ) * (2 : ℝ)⁻¹ ^ k))
          (dyadicInterp 0 (e 0) ((i : ℝ) * (2 : ℝ)⁻¹ ^ k))]
      _ ≤ (1 / 2) * C_h / (1 - μ) + 2 * B₀ :=
        add_le_add (he_zero k _) (abs_dyadicInterp_le he0_bound _)
      _ = B_e := by dsimp [B_e]; ring
  have hu_interp_step : ∀ k : ℕ, ∀ t : ℝ,
      |dyadicInterp (k + 1) (u (k + 1)) t - dyadicInterp k (u k) t| ≤
        (2 * ω * B_e) * (2 : ℝ)⁻¹ ^ k := by
    intro k t
    refine abs_dyadicInterp_succ_sub_le (fun i ↦ ?_) (fun i ↦ ?_) t
    · have hu_even : u (k + 1) (2 * i) = u k i :=
        iterate_fourPointOp_succ_two_mul ω k u₀ i
      rw [hu_even, sub_self, abs_zero]
      positivity
    · have hu_odd : u (k + 1) (2 * i + 1) = fourPointOp ω (u k) (2 * i + 1) :=
        congrFun (Function.iterate_succ_apply' (fourPointOp ω) k u₀) (2 * i + 1)
      rw [hu_odd, fourPointOp_odd]
      have heq : (-ω) * u k (i - 1) + (1 / 2 + ω) * u k i +
            (1 / 2 + ω) * u k (i + 1) - ω * u k (i + 2) -
            (u k i + u k (i + 1)) / 2 =
          ω * fwdDiff (u k) (i - 1) - ω * fwdDiff (u k) (i + 1) := by
        have h1 : i - 1 + 1 = i := by ring
        have h2 : i + 1 + 1 = i + 2 := by ring
        simp only [fwdDiff_apply, h1, h2]; ring
      have hfd : ∀ j : ℤ, |fwdDiff (u k) j| ≤ B_e * (2 : ℝ)⁻¹ ^ k := by
        intro j
        have hrel : fwdDiff (u k) j = e k j * (2 : ℝ)⁻¹ ^ k := by
          dsimp [e]
          rw [mul_comm ((2 : ℝ) ^ k), mul_assoc, ← mul_pow,
            mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow, mul_one]
        have hpow_nn : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ k := by positivity
        rw [hrel, abs_mul, abs_of_nonneg hpow_nn]
        exact mul_le_mul_of_nonneg_right (he_unif_bound k j) hpow_nn
      rw [heq]
      calc
        |ω * fwdDiff (u k) (i - 1) - ω * fwdDiff (u k) (i + 1)|
          ≤ |ω * fwdDiff (u k) (i - 1)| + |ω * fwdDiff (u k) (i + 1)| :=
          abs_sub _ _
        _ = ω * |fwdDiff (u k) (i - 1)| + ω * |fwdDiff (u k) (i + 1)| := by
          rw [abs_mul, abs_mul, abs_of_pos hω0]
        _ ≤ ω * (B_e * (2 : ℝ)⁻¹ ^ k) + ω * (B_e * (2 : ℝ)⁻¹ ^ k) := by
          nlinarith [hfd (i - 1), hfd (i + 1)]
        _ = (2 * ω * B_e) * (2 : ℝ)⁻¹ ^ k := by ring
  rcases tendstoUniformly_of_geom_step (f := fun k t ↦ dyadicInterp k (u k) t)
    (M := 2 * ω * B_e) (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)
    (by norm_num : (2 : ℝ)⁻¹ < 1) hu_interp_step with ⟨U_lim, hU_lim_unif, hU_lim_tail, _⟩
  have hU_lim_cont : Continuous U_lim :=
    hU_lim_unif.continuous
      (Filter.Eventually.of_forall fun k ↦ continuous_dyadicInterp k (u k)).frequently
  let U : ℝ → ℝ := fun t ↦ u₀ 0 + ∫ s in (0 : ℝ)..t, V s
  have hU_hasDeriv : ∀ t : ℝ, HasDerivAt U (V t) t := by
    intro t
    have hint : IntervalIntegrable V volume 0 t := hV_cont.intervalIntegrable 0 t
    have hftc := intervalIntegral.integral_hasDerivAt_right hint
      (hV_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hV_cont.continuousAt
    exact hftc.const_add (u₀ 0)
  have hU_deriv : ∀ t : ℝ, deriv U t = V t := fun t ↦ (hU_hasDeriv t).deriv
  have hU_c1 : ContDiff ℝ 1 U := by
    refine contDiff_one_iff_deriv.mpr ⟨fun t ↦ (hU_hasDeriv t).differentiableAt, ?_⟩
    have hderiv_eq : deriv U = V := funext hU_deriv
    rw [hderiv_eq]
    exact hV_cont
  have hcell_bound : ∀ k : ℕ, ∀ j : ℤ,
      |u k (j + 1) - u k j -
          ∫ s in ((j : ℝ) * (2 : ℝ)⁻¹ ^ k)..(((j + 1 : ℤ) : ℝ) * (2 : ℝ)⁻¹ ^ k), V s| ≤
        δ k * (2 : ℝ)⁻¹ ^ k := by
    intro k j
    have hdiff : u k (j + 1) - u k j = e k j * (2 : ℝ)⁻¹ ^ k := by
      dsimp [e]
      rw [← fwdDiff_apply, mul_comm ((2 : ℝ) ^ k), mul_assoc, ← mul_pow,
        mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow, mul_one]
    rw [hdiff]
    refine integral_cell_sub_const_le hV_cont j fun s hs ↦ ?_
    set a : ℝ := (j : ℝ) * (2 : ℝ)⁻¹ ^ k
    set b : ℝ := ((j + 1 : ℤ) : ℝ) * (2 : ℝ)⁻¹ ^ k
    have hinv_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ k := by positivity
    have hab_lt : a < b :=
      mul_lt_mul_of_pos_right (by exact_mod_cast Int.lt_succ j) hinv_pos
    have hopen : ∀ x ∈ Set.Ioo a b, |e k j - V x| ≤ δ k := by
      intro x hx
      have hfl : ⌊x * (2 : ℝ) ^ k⌋ = j := by
        rw [Int.floor_eq_iff]
        constructor
        · have h1 := mul_le_mul_of_nonneg_right hx.1.le (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k)
          rwa [mul_assoc, ← mul_pow, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0),
            one_pow, mul_one] at h1
        · have h2 := mul_lt_mul_of_pos_right hx.2 (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)
          rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0),
            one_pow, mul_one] at h2
          push_cast at h2; exact h2
      rw [← hfl]
      exact he_floor_bound k x
    have hcl_eq : closure (Set.Ioo a b) = Set.Icc a b := closure_Ioo hab_lt.ne
    have hclosed : IsClosed {x : ℝ | |e k j - V x| ≤ δ k} :=
      isClosed_le (continuous_const.sub hV_cont).abs continuous_const
    have hsub : Set.Icc a b ⊆ {x : ℝ | |e k j - V x| ≤ δ k} := by
      rw [← hcl_eq]
      exact hclosed.closure_subset_iff.mpr hopen
    exact hsub hs
  have hncell_bound : ∀ k : ℕ, ∀ n : ℕ, ∀ j : ℤ,
      |u k (j + n) - u k j -
          ∫ s in ((j : ℝ) * (2 : ℝ)⁻¹ ^ k)..(((j + n : ℤ) : ℝ) * (2 : ℝ)⁻¹ ^ k), V s| ≤
        (n : ℝ) * (2 : ℝ)⁻¹ ^ k * δ k := by
    intro k n
    induction n with
    | zero =>
      intro j
      simp only [Nat.cast_zero, add_zero, sub_self, intervalIntegral.integral_same, abs_zero,
        zero_mul, le_refl]
    | succ n ih =>
      intro j
      set a : ℝ := (j : ℝ) * (2 : ℝ)⁻¹ ^ k
      set b : ℝ := ((j + n : ℤ) : ℝ) * (2 : ℝ)⁻¹ ^ k
      set c : ℝ := ((j + (n + 1 : ℕ) : ℤ) : ℝ) * (2 : ℝ)⁻¹ ^ k
      have hjn : j + ((n + 1 : ℕ) : ℤ) = (j + (n : ℤ)) + 1 := by push_cast; ring
      have hint_split : ∫ s in a..c, V s = (∫ s in a..b, V s) + (∫ s in b..c, V s) :=
        (intervalIntegral.integral_add_adjacent_intervals
          (hV_cont.intervalIntegrable a b) (hV_cont.intervalIntegrable b c)).symm
      rw [hint_split]
      have hsplit_eq : u k (j + ((n + 1 : ℕ) : ℤ)) - u k j -
            ((∫ s in a..b, V s) + (∫ s in b..c, V s)) =
          (u k (j + (n : ℤ)) - u k j - ∫ s in a..b, V s) +
            (u k ((j + (n : ℤ)) + 1) - u k (j + (n : ℤ)) - ∫ s in b..c, V s) := by
        rw [hjn]; ring
      rw [hsplit_eq]
      have hcell_bc : |u k ((j + (n : ℤ)) + 1) - u k (j + (n : ℤ)) - ∫ s in b..c, V s| ≤
          δ k * (2 : ℝ)⁻¹ ^ k := by
        simpa only [b, c, hjn] using hcell_bound k (j + (n : ℤ))
      calc
        |(u k (j + (n : ℤ)) - u k j - ∫ s in a..b, V s) +
            (u k ((j + (n : ℤ)) + 1) - u k (j + (n : ℤ)) - ∫ s in b..c, V s)|
          ≤ |u k (j + (n : ℤ)) - u k j - ∫ s in a..b, V s| +
              |u k ((j + (n : ℤ)) + 1) - u k (j + (n : ℤ)) - ∫ s in b..c, V s| := abs_add_le _ _
        _ ≤ (n : ℝ) * (2 : ℝ)⁻¹ ^ k * δ k + δ k * (2 : ℝ)⁻¹ ^ k :=
          add_le_add (ih j) hcell_bc
        _ = ((n + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ k * δ k := by
          push_cast; ring
  have hU_dyadic : ∀ k : ℕ, ∀ i : ℤ,
      U_lim ((i : ℝ) * (2 : ℝ)⁻¹ ^ k) = U ((i : ℝ) * (2 : ℝ)⁻¹ ^ k) := by
    intro k i
    have h1 : Tendsto (fun m : ℕ ↦ u (k + m) (i * (2 : ℤ) ^ m)) atTop
        (𝓝 (U_lim ((i : ℝ) * (2 : ℝ)⁻¹ ^ k))) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hgeo : Tendsto (fun m : ℕ ↦ (2 * ω * B_e) * (2 : ℝ)⁻¹ ^ (k + m) / (1 - (2 : ℝ)⁻¹))
          atTop (𝓝 0) := by
        have h0 : Tendsto (fun m : ℕ ↦ (2 : ℝ)⁻¹ ^ m) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
        have h1' : Tendsto (fun m : ℕ ↦ (2 * ω * B_e) * ((2 : ℝ)⁻¹ ^ k * (2 : ℝ)⁻¹ ^ m) /
            (1 - (2 : ℝ)⁻¹)) atTop (𝓝 0) := by
          simpa using ((h0.const_mul ((2 : ℝ)⁻¹ ^ k)).const_mul (2 * ω * B_e)).div_const _
        simpa only [pow_add] using h1'
      rcases (tendsto_order.mp hgeo).2 ε hε |> Filter.eventually_atTop.mp with ⟨M, hM⟩
      refine ⟨M, fun m hm ↦ ?_⟩
      have hcoord : ((i * (2 : ℤ) ^ m : ℤ) : ℝ) * (2 : ℝ)⁻¹ ^ (k + m) =
          (i : ℝ) * (2 : ℝ)⁻¹ ^ k := by
        rw [pow_add]; push_cast
        calc
          (i : ℝ) * (2 : ℝ) ^ m * ((2 : ℝ)⁻¹ ^ k * (2 : ℝ)⁻¹ ^ m)
            = (i : ℝ) * (2 : ℝ)⁻¹ ^ k * ((2 : ℝ) * (2 : ℝ)⁻¹) ^ m := by
              rw [mul_pow]; ring
          _ = (i : ℝ) * (2 : ℝ)⁻¹ ^ k := by
            rw [mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow, mul_one]
      rw [Real.dist_eq, ← hcoord, ← dyadicInterp_node (k + m) (u (k + m)) (i * (2 : ℤ) ^ m),
        abs_sub_comm]
      exact lt_of_le_of_lt (hU_lim_tail (k + m) _) (hM m hm)
    have h2 : Tendsto (fun m : ℕ ↦ u (k + m) (i * (2 : ℤ) ^ m)) atTop
        (𝓝 (U ((i : ℝ) * (2 : ℝ)⁻¹ ^ k))) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      set T : ℝ := |(i : ℝ) * (2 : ℝ)⁻¹ ^ k|
      have hT : 0 ≤ T := abs_nonneg _
      have hgeo : Tendsto (fun m : ℕ ↦ T * δ (k + m)) atTop (𝓝 0) := by
        have hcomp_δ : (fun m : ℕ ↦ T * δ (k + m)) =
            (fun x : ℕ ↦ T * (δ ∘ fun a ↦ a + k) x) := by
          ext m; simp [Nat.add_comm]
        rw [hcomp_δ]
        simpa using (hδ_tend.comp (tendsto_add_atTop_nat k)).const_mul T
      rcases (tendsto_order.mp hgeo).2 ε hε |> Filter.eventually_atTop.mp with ⟨M, hM⟩
      refine ⟨M, fun m hm ↦ ?_⟩
      rw [Real.dist_eq]
      have hcoord : ((i * (2 : ℤ) ^ m : ℤ) : ℝ) * (2 : ℝ)⁻¹ ^ (k + m) =
          (i : ℝ) * (2 : ℝ)⁻¹ ^ k := by
        rw [pow_add]; push_cast
        calc
          (i : ℝ) * (2 : ℝ) ^ m * ((2 : ℝ)⁻¹ ^ k * (2 : ℝ)⁻¹ ^ m)
            = (i : ℝ) * (2 : ℝ)⁻¹ ^ k * ((2 : ℝ) * (2 : ℝ)⁻¹) ^ m := by
              rw [mul_pow]; ring
          _ = (i : ℝ) * (2 : ℝ)⁻¹ ^ k := by
            rw [mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow, mul_one]
      have huk0 : u (k + m) 0 = u₀ 0 := iterate_fourPointOp_zero ω (k + m) u₀
      have hbound_m : |u (k + m) (i * (2 : ℤ) ^ m) - U ((i : ℝ) * (2 : ℝ)⁻¹ ^ k)| ≤
          T * δ (k + m) := by
        rcases le_or_gt 0 i with hi | hi
        · set n : ℕ := (i * (2 : ℤ) ^ m).toNat
          have hn : (n : ℤ) = i * (2 : ℤ) ^ m :=
            Int.toNat_of_nonneg (mul_nonneg hi (by positivity))
          have hb := hncell_bound (k + m) n 0
          simp only [zero_add, Int.cast_zero, zero_mul] at hb
          rw [hn, huk0, hcoord] at hb
          have hT_eq : (n : ℝ) * (2 : ℝ)⁻¹ ^ (k + m) = T := by
            have h1 : (n : ℝ) * (2 : ℝ)⁻¹ ^ (k + m) = (i : ℝ) * (2 : ℝ)⁻¹ ^ k := by
              have : (n : ℝ) = ((i * (2 : ℤ) ^ m : ℤ) : ℝ) := by exact_mod_cast hn
              rw [this, hcoord]
            rw [h1, eq_comm]
            exact abs_of_nonneg (mul_nonneg (by exact_mod_cast hi) (by positivity))
          have hsub_eq : u (k + m) (i * (2 : ℤ) ^ m) -
                (u₀ 0 + ∫ s in (0 : ℝ)..((i : ℝ) * (2 : ℝ)⁻¹ ^ k), V s) =
              u (k + m) (i * (2 : ℤ) ^ m) - u₀ 0 -
                ∫ s in (0 : ℝ)..((i : ℝ) * (2 : ℝ)⁻¹ ^ k), V s := by ring
          dsimp [U]
          rw [hsub_eq]
          rwa [hT_eq] at hb
        · set n : ℕ := (-(i * (2 : ℤ) ^ m)).toNat
          have hn : (n : ℤ) = -(i * (2 : ℤ) ^ m) := by
            apply Int.toNat_of_nonneg
            have : i * (2 : ℤ) ^ m ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hi.le (by positivity)
            omega
          have hjn0 : i * (2 : ℤ) ^ m + (n : ℤ) = 0 := by omega
          have hb := hncell_bound (k + m) n (i * (2 : ℤ) ^ m)
          rw [hjn0, huk0, Int.cast_zero, zero_mul, hcoord] at hb
          have hT_eq : (n : ℝ) * (2 : ℝ)⁻¹ ^ (k + m) = T := by
            have h1 : (n : ℝ) * (2 : ℝ)⁻¹ ^ (k + m) = -((i : ℝ) * (2 : ℝ)⁻¹ ^ k) := by
              have : (n : ℝ) = -((i * (2 : ℤ) ^ m : ℤ) : ℝ) := by exact_mod_cast hn
              rw [this, neg_mul, hcoord]
            rw [h1, eq_comm]
            exact abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hi.le)
              (by positivity))
          have hswap : |u (k + m) (i * (2 : ℤ) ^ m) - U ((i : ℝ) * (2 : ℝ)⁻¹ ^ k)| =
              |u₀ 0 - u (k + m) (i * (2 : ℤ) ^ m) -
                ∫ s in ((i : ℝ) * (2 : ℝ)⁻¹ ^ k)..0, V s| := by
            dsimp [U]
            rw [intervalIntegral.integral_symm 0 ((i : ℝ) * (2 : ℝ)⁻¹ ^ k), ← abs_neg]
            congr 1; ring
          rw [hswap]
          rwa [hT_eq] at hb
      exact lt_of_le_of_lt hbound_m (hM m hm)
    exact tendsto_nhds_unique h1 h2
  have hU_eq : U_lim = U := by
    ext t
    have hgrid : Tendsto (fun k : ℕ ↦ (⌊t * (2 : ℝ) ^ k⌋ : ℝ) * (2 : ℝ)⁻¹ ^ k) atTop (𝓝 t) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have h0 : Tendsto (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ k) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      rcases (tendsto_order.mp h0).2 ε hε |> Filter.eventually_atTop.mp with ⟨M, hM⟩
      refine ⟨M, fun k hk ↦ ?_⟩
      rw [Real.dist_eq]
      have hinv_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ k := by positivity
      have hle1 : (⌊t * (2 : ℝ) ^ k⌋ : ℝ) * (2 : ℝ)⁻¹ ^ k ≤ t := by
        have h1 := mul_le_mul_of_nonneg_right (Int.floor_le (t * (2 : ℝ) ^ k)) hinv_pos.le
        rwa [mul_assoc, ← mul_pow, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0),
          one_pow, mul_one] at h1
      have hle2 : t ≤ (⌊t * (2 : ℝ) ^ k⌋ : ℝ) * (2 : ℝ)⁻¹ ^ k + (2 : ℝ)⁻¹ ^ k := by
        have hfl : t * (2 : ℝ) ^ k ≤ (⌊t * (2 : ℝ) ^ k⌋ : ℝ) + 1 :=
          (Int.lt_floor_add_one (t * (2 : ℝ) ^ k)).le
        have h2 := mul_le_mul_of_nonneg_right hfl hinv_pos.le
        rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0),
          one_pow, mul_one, add_mul, one_mul] at h2
        exact h2
      rw [abs_of_nonpos (by linarith)]
      linarith [hM k hk]
    have hL1 : Tendsto (fun k : ℕ ↦ U_lim ((⌊t * (2 : ℝ) ^ k⌋ : ℝ) * (2 : ℝ)⁻¹ ^ k))
        atTop (𝓝 (U_lim t)) := hU_lim_cont.continuousAt.tendsto.comp hgrid
    have hL2 : Tendsto (fun k : ℕ ↦ U ((⌊t * (2 : ℝ) ^ k⌋ : ℝ) * (2 : ℝ)⁻¹ ^ k))
        atTop (𝓝 (U t)) := hU_c1.continuous.continuousAt.tendsto.comp hgrid
    have hL1' : Tendsto (fun k : ℕ ↦ U ((⌊t * (2 : ℝ) ^ k⌋ : ℝ) * (2 : ℝ)⁻¹ ^ k))
        atTop (𝓝 (U_lim t)) := by
      simpa only [hU_dyadic] using hL1
    exact tendsto_nhds_unique hL1' hL2
  rw [hU_eq] at hU_lim_unif hU_lim_tail
  refine ⟨V, U, hV_cont, hV_unif, he_floor_unif, fun _ ↦ rfl, hU_c1, hU_deriv, ?_, hU_lim_unif, ?_⟩
  · refine ⟨B₀ + (2 * ω * B_e) / (1 - (2 : ℝ)⁻¹), fun t ↦ ?_⟩
    calc
      |U t| ≤ |U t - dyadicInterp 0 (u 0) t| + |dyadicInterp 0 (u 0) t| := by
        linarith [abs_sub_abs_le_abs_sub (U t) (dyadicInterp 0 (u 0) t)]
      _ ≤ (2 * ω * B_e) / (1 - (2 : ℝ)⁻¹) + B₀ := by
        have h0 := hU_lim_tail 0 t
        simp only [pow_zero, mul_one] at h0
        exact add_le_add h0 (abs_dyadicInterp_le hB₀ t)
      _ = B₀ + (2 * ω * B_e) / (1 - (2 : ℝ)⁻¹) := by ring
  · intro ε hε
    have hgeo : Tendsto (fun k : ℕ ↦ (2 * ω * B_e) * (2 : ℝ)⁻¹ ^ k / (1 - (2 : ℝ)⁻¹))
        atTop (𝓝 0) := by
      have h0 : Tendsto (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ k) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa using (h0.const_mul (2 * ω * B_e)).div_const _
    rcases (tendsto_order.mp hgeo).2 ε hε |> Filter.eventually_atTop.mp with ⟨K, hK⟩
    refine ⟨K, fun k hk i ↦ ?_⟩
    have hnode : u k i = dyadicInterp k (u k) ((i : ℝ) * (2 : ℝ)⁻¹ ^ k) :=
      (dyadicInterp_node k (u k) i).symm
    change |u k i - U ((i : ℝ) * (2 : ℝ)⁻¹ ^ k)| < ε
    rw [hnode, abs_sub_comm]
    exact lt_of_le_of_lt (hU_lim_tail k _) (hK k hk)

/-- $C^1$ convergence of the classical four-point subdivision scheme $L_4(\omega)$ for every
$\omega \in (0, 1/8)$: for any bounded initial sequence $u^0 : \mathbb{Z} \to \mathbb{R}$,
the dyadic interpolants of $u^k = L_4(\omega)^k u^0$ converge uniformly on $\mathbb{R}$ to a
bounded $C^1$ function $U$, and the scaled first differences $e^k_i = 2^k \Delta u^k_i$ converge
uniformly on $\mathbb{R}$ to $V = U'$. -/
theorem fourPoint_c1_convergence_of_mem_Ioo {ω : ℝ} (hω : ω ∈ Set.Ioo (0 : ℝ) (1 / 8))
    {u₀ : ℤ → ℝ} (hu₀ : ∃ B₀ : ℝ, ∀ i, |u₀ i| ≤ B₀) :
    ∃ (V U : ℝ → ℝ),
      Continuous V ∧
      TendstoUniformly
        (fun k ↦ dyadicInterp k
          (fun i ↦ (2 : ℝ) ^ k * fwdDiff ((fourPointOp ω)^[k] u₀) i))
        V atTop ∧
      TendstoUniformly
        (fun k (t : ℝ) ↦
          (2 : ℝ) ^ k * fwdDiff ((fourPointOp ω)^[k] u₀) ⌊t * (2 : ℝ) ^ k⌋)
        V atTop ∧
      (∀ t : ℝ, U t = u₀ 0 + ∫ s in (0 : ℝ)..t, V s) ∧
      ContDiff ℝ 1 U ∧
      (∀ t : ℝ, deriv U t = V t) ∧
      (∃ B_U : ℝ, ∀ t : ℝ, |U t| ≤ B_U) ∧
      TendstoUniformly (fun k ↦ dyadicInterp k ((fourPointOp ω)^[k] u₀)) U atTop ∧
      (∀ ε > 0, ∃ K : ℕ, ∀ k ≥ K, ∀ i : ℤ,
        |((fourPointOp ω)^[k] u₀) i - U ((i : ℝ) * (2 : ℝ)⁻¹ ^ k)| < ε) := by
  obtain ⟨C_D, μ, hCD, hμ0, hμ1, hcontr⟩ := diff2Op_contractive_of_mem_Ioo hω
  exact fourPoint_c1_convergence_aux hω hCD hμ0 hμ1 hcontr hu₀

/-- $C^1$ convergence of the classical four-point subdivision scheme $L_4(1/16)$
(Theorem 2.1, first half, and Proposition 5.1):
for any bounded initial sequence $u^0 : \mathbb{Z} \to \mathbb{R}$, the dyadic interpolants of
$u^k = L_4(1/16)^k u^0$ converge uniformly on $\mathbb{R}$ to a bounded $C^1$ function $U$, and
the scaled first differences $e^k_i = 2^k \Delta u^k_i$ converge uniformly on $\mathbb{R}$ to
$V = U'$. -/
theorem fourPoint_one_sixteenth_c1_convergence {u₀ : ℤ → ℝ} (hu₀ : ∃ B₀ : ℝ, ∀ i, |u₀ i| ≤ B₀) :
    ∃ (V U : ℝ → ℝ),
      Continuous V ∧
      TendstoUniformly
        (fun k ↦ dyadicInterp k
          (fun i ↦ (2 : ℝ) ^ k * fwdDiff ((fourPointOp (1 / 16))^[k] u₀) i))
        V atTop ∧
      TendstoUniformly
        (fun k (t : ℝ) ↦
          (2 : ℝ) ^ k * fwdDiff ((fourPointOp (1 / 16))^[k] u₀) ⌊t * (2 : ℝ) ^ k⌋)
        V atTop ∧
      (∀ t : ℝ, U t = u₀ 0 + ∫ s in (0 : ℝ)..t, V s) ∧
      ContDiff ℝ 1 U ∧
      (∀ t : ℝ, deriv U t = V t) ∧
      (∃ B_U : ℝ, ∀ t : ℝ, |U t| ≤ B_U) ∧
      TendstoUniformly (fun k ↦ dyadicInterp k ((fourPointOp (1 / 16))^[k] u₀)) U atTop ∧
      (∀ ε > 0, ∃ K : ℕ, ∀ k ≥ K, ∀ i : ℤ,
        |((fourPointOp (1 / 16))^[k] u₀) i - U ((i : ℝ) * (2 : ℝ)⁻¹ ^ k)| < ε) :=
  fourPoint_c1_convergence_aux (by norm_num) one_le_dglContractConst
    dglContractRate_mem_Ioo.1.le dglContractRate_mem_Ioo.2
    (fun hB k i ↦ diff2Op_one_sixteenth_contractive hB k i) hu₀

end

end Papers.arxiv_2607_05446
