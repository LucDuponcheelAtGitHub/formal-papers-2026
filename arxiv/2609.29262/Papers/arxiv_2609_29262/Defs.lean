module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yair Lavi, "The Marcus-Minc Transform
   Inequality", arXiv:2609.29262, https://arxiv.org/abs/2609.29262v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.MarcusRee
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Permanent

import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions and Elementary Identities for the Marcus–Minc Transform

This module defines the fundamental objects, constants, and subpermanent functionals used in the
proof of the Marcus–Minc transform inequality on doubly stochastic matrices:

- `Papers.arxiv_2609_29262.uniformMatrix`: the uniform $n \times n$ doubly stochastic matrix
  $J_n = \frac{1}{n} \mathbf{1}\mathbf{1}^{\mathsf T}$.
- `Papers.arxiv_2609_29262.marcusMincTransform`: the Marcus–Minc transform
  $\tau_n(A) = \frac{n J_n - A}{n - 1}$.
- `Papers.arxiv_2609_29262.vdwConstant`, `Papers.arxiv_2609_29262.lowerCoeff`,
  `Papers.arxiv_2609_29262.upperPoly`, `Papers.arxiv_2609_29262.upperCoeff`,
  `Papers.arxiv_2609_29262.marcusMincGap`, `Papers.arxiv_2609_29262.quantGapCoeff`:
  the van der Waerden constant $d_n = n!/n^n$, lower exponent $a_n = \frac{1}{2n} + \frac{1}{3n^2}$,
  truncated exponential polynomial $T_n(t)$, upper coefficient $\beta_n$, permanent gap
  $G_n(A) = \mathrm{per}\,A - \mathrm{per}\,\tau_n(A)$, and explicit quantitative gap coefficient
  $\epsilon_n$.
- `Papers.arxiv_2609_29262.HasZeroMargins`, `Papers.arxiv_2609_29262.zeroSumProj`,
  `Papers.arxiv_2609_29262.submatrixOfFinset`, `Papers.arxiv_2609_29262.subpermanentSum`:
  zero-margin matrices, the orthogonal projection $Q = I_n - J_n$ onto $\mathbf{1}^\perp$, and
  $k \times k$ subpermanent sums $\sigma_k(X)$.

## Source correspondence

Corresponds to `marcus-minc-transform-inequality.tex`,
Section 1 (equations `(1.1)`–`(1.5)`, `(1.8)`) and Section 3 (equation `(3.1)`).

## Formalization Notes

None.
-/

@[expose] public section

open Finset Matrix

namespace Matrix

abbrev frobNormSq {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) : ℝ :=
  PaperLib.Matrix.frobNormSq A

end Matrix

namespace Papers.arxiv_2609_29262

/-! ### 1. Uniform Matrix and Marcus–Minc Transform -/

/-- The uniform $n \times n$ doubly stochastic matrix
$J_n = \frac{1}{n} \mathbf{1}\mathbf{1}^{\mathsf T}$ with every entry equal to $1 / n$. -/
noncomputable def uniformMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun _ _ ↦ (1 : ℝ) / (n : ℝ)

/-- Definitional expansion of `uniformMatrix`. -/
theorem uniformMatrix_def (n : ℕ) :
    uniformMatrix n = Matrix.of fun _ _ : Fin n ↦ (1 : ℝ) / (n : ℝ) :=
  rfl

@[simp, grind =]
theorem uniformMatrix_apply (n : ℕ) (i j : Fin n) :
    uniformMatrix n i j = (1 : ℝ) / (n : ℝ) :=
  rfl

@[simp]
theorem uniformMatrix_transpose (n : ℕ) : (uniformMatrix n)ᵀ = uniformMatrix n := by
  ext i j; simp

/-- For `1 ≤ n`, `uniformMatrix n` is doubly stochastic. -/
theorem uniformMatrix_mem_doublyStochastic {n : ℕ} (hn : 1 ≤ n) :
    uniformMatrix n ∈ doublyStochastic ℝ (Fin n) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨fun _ _ ↦ by simp, fun i ↦ ?_, fun j ↦ ?_⟩
  · simp [hn_pos.ne']
  · simp [hn_pos.ne']

/-- For `1 ≤ n`, `uniformMatrix n` is idempotent: `J_n * J_n = J_n`. -/
theorem uniformMatrix_mul_uniformMatrix {n : ℕ} (hn : 1 ≤ n) :
    uniformMatrix n * uniformMatrix n = uniformMatrix n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  ext i j
  simp [Matrix.mul_apply, hn_pos.ne']

/-- Right multiplication by `uniformMatrix n` on a matrix with all row sums equal to `1` returns
`uniformMatrix n`. -/
theorem mul_uniformMatrix_of_rowSum {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hrow : ∀ i, ∑ j, A i j = 1) :
    A * uniformMatrix n = uniformMatrix n := by
  ext i j
  simp [Matrix.mul_apply, ← Finset.sum_mul, hrow i]

/-- Left multiplication by `uniformMatrix n` on a matrix with all column sums equal to `1` returns
`uniformMatrix n`. -/
theorem uniformMatrix_mul_of_colSum {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hcol : ∀ j, ∑ i, A i j = 1) :
    uniformMatrix n * A = uniformMatrix n := by
  ext i j
  simp [Matrix.mul_apply, ← Finset.mul_sum, hcol j]

/-- The Marcus–Minc transform $\tau_n(A) = \frac{n J_n - A}{n - 1}$. -/
noncomputable def marcusMincTransform {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  ((1 : ℝ) / ((n : ℝ) - 1)) • ((n : ℝ) • uniformMatrix n - A)

/-- Definitional expansion of `marcusMincTransform`. -/
theorem marcusMincTransform_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    marcusMincTransform A = ((1 : ℝ) / ((n : ℝ) - 1)) • ((n : ℝ) • uniformMatrix n - A) :=
  rfl

@[simp, grind =]
theorem marcusMincTransform_apply {n : ℕ} (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) :
    marcusMincTransform A i j = (1 - A i j) / ((n : ℝ) - 1) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [marcusMincTransform_def, Matrix.smul_apply, Matrix.sub_apply,
    uniformMatrix_apply, smul_eq_mul]
  rw [mul_one_div_cancel hn_ne, one_div, div_eq_inv_mul]

/-- The Marcus–Minc transform fixes `uniformMatrix n` for `2 ≤ n`. -/
theorem marcusMincTransform_uniformMatrix {n : ℕ} (hn : 2 ≤ n) :
    marcusMincTransform (uniformMatrix n) = uniformMatrix n := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : n ≠ 1))
  ext i j
  rw [marcusMincTransform_apply (by omega), uniformMatrix_apply]
  field_simp [hn_ne, hn1_ne]

/-- For `2 ≤ n`, the Marcus–Minc transform maps doubly stochastic matrices to doubly stochastic
matrices. -/
theorem marcusMincTransform_mem_doublyStochastic {n : ℕ} (hn : 2 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A ∈ doublyStochastic ℝ (Fin n)) :
    marcusMincTransform A ∈ doublyStochastic ℝ (Fin n) := by
  have hn1 : 1 ≤ n := by omega
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · rw [marcusMincTransform_apply hn1]
    exact div_nonneg (sub_nonneg.mpr (le_one_of_mem_doublyStochastic hA)) hn1_pos.le
  · simp_rw [marcusMincTransform_apply hn1, ← Finset.sum_div, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one,
      sum_row_of_mem_doublyStochastic hA, div_self hn1_pos.ne']
  · simp_rw [marcusMincTransform_apply hn1, ← Finset.sum_div, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one,
      sum_col_of_mem_doublyStochastic hA, div_self hn1_pos.ne']

/-- Centering identity $\tau_n(A) = J_n - \frac{1}{n - 1} (A - J_n)$ for `2 ≤ n`. -/
theorem marcusMincTransform_eq_sub_smul {n : ℕ} (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ) :
    marcusMincTransform A =
      uniformMatrix n - ((1 : ℝ) / ((n : ℝ) - 1)) • (A - uniformMatrix n) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : n ≠ 1))
  ext i j
  rw [marcusMincTransform_apply (by omega)]
  simp only [Matrix.sub_apply, Matrix.smul_apply, uniformMatrix_apply, smul_eq_mul]
  field_simp [hn_ne, hn1_ne]
  ring

/-! ### 2. Constants, Polynomials, and Quantitative Gap -/

/-- The van der Waerden constant $d_n = n! / n^n$. -/
noncomputable def vdwConstant (n : ℕ) : ℝ :=
  (n.factorial : ℝ) / (n : ℝ) ^ n

/-- Definitional expansion of `vdwConstant`. -/
theorem vdwConstant_def (n : ℕ) : vdwConstant n = (n.factorial : ℝ) / (n : ℝ) ^ n :=
  rfl

/-- For every `n`, `0 < vdwConstant n`. -/
theorem vdwConstant_pos (n : ℕ) : 0 < vdwConstant n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · norm_num [vdwConstant_def]
  · rw [vdwConstant_def]
    positivity

/-- Recurrence $d_{n-1} (1 - 1/n)^{n-1} = d_n$, written for `n` and `n + 1`. -/
theorem vdwConstant_mul_one_sub_inv_pow (n : ℕ) :
    vdwConstant n * ((1 : ℝ) - 1 / ((n : ℝ) + 1)) ^ n = vdwConstant (n + 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · norm_num [vdwConstant_def]
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [vdwConstant_def, vdwConstant_def, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one, pow_succ']
    have hsub : (1 : ℝ) - 1 / ((n : ℝ) + 1) = (n : ℝ) / ((n : ℝ) + 1) := by
      field_simp; ring
    rw [hsub, div_pow]
    field_simp [hn_pos.ne']

/-- Permanent of the uniform matrix `uniformMatrix n`. -/
theorem permanent_uniformMatrix (n : ℕ) :
    (uniformMatrix n).permanent = vdwConstant n := by
  rw [Matrix.permanent]
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      (∏ i : Fin n, uniformMatrix n (σ i) i) = ((1 : ℝ) / (n : ℝ)) ^ n := fun σ ↦ by
    simp
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, one_div, inv_pow, ← div_eq_mul_inv, vdwConstant_def]

/-- Lower-bound exponent coefficient $a_n = \frac{1}{2n} + \frac{1}{3n^2}$. -/
noncomputable def lowerCoeff (n : ℕ) : ℝ :=
  1 / (2 * (n : ℝ)) + 1 / (3 * (n : ℝ) ^ 2)

/-- Definitional expansion of `lowerCoeff`. -/
theorem lowerCoeff_def (n : ℕ) :
    lowerCoeff n = 1 / (2 * (n : ℝ)) + 1 / (3 * (n : ℝ) ^ 2) :=
  rfl

/-- Strict comparison $\frac{1}{2n} < a_n$ for `1 ≤ n`. -/
theorem one_div_two_mul_lt_lowerCoeff {n : ℕ} (hn : 1 ≤ n) :
    1 / (2 * (n : ℝ)) < lowerCoeff n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [lowerCoeff_def]
  linarith [show (0 : ℝ) < 1 / (3 * (n : ℝ) ^ 2) by positivity]

/-- Positivity of $a_n$ for `1 ≤ n`. -/
theorem lowerCoeff_pos {n : ℕ} (hn : 1 ≤ n) : 0 < lowerCoeff n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  exact lt_trans (by positivity) (one_div_two_mul_lt_lowerCoeff hn)

/-- The polynomial $T_n(t) = \sum_{k=0}^n \frac{(nt)^k (1 - t)^{n-k}}{k!}$. -/
noncomputable def upperPoly (n : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), ((n : ℝ) * t) ^ k * (1 - t) ^ (n - k) / (k.factorial : ℝ)

/-- Definitional expansion of `upperPoly`. -/
theorem upperPoly_def (n : ℕ) (t : ℝ) :
    upperPoly n t =
      ∑ k ∈ Finset.range (n + 1), ((n : ℝ) * t) ^ k * (1 - t) ^ (n - k) / (k.factorial : ℝ) :=
  rfl

@[simp]
theorem upperPoly_zero (n : ℕ) : upperPoly n 0 = 1 := by
  rw [upperPoly_def, Finset.sum_eq_single 0]
  · simp
  · intro k _ hk
    simp [hk]
  · intro h
    exact (h (Finset.mem_range.mpr (Nat.zero_lt_succ n))).elim

/-- Upper-bound coefficient $\beta_n = \frac{T_n(1/(n-1)) - 1}{n - 1}$. -/
noncomputable def upperCoeff (n : ℕ) : ℝ :=
  (upperPoly n (1 / ((n : ℝ) - 1)) - 1) / ((n : ℝ) - 1)

/-- Definitional expansion of `upperCoeff`. -/
theorem upperCoeff_def (n : ℕ) :
    upperCoeff n = (upperPoly n (1 / ((n : ℝ) - 1)) - 1) / ((n : ℝ) - 1) :=
  rfl

/-- The Marcus–Minc permanent gap $G_n(A) = \mathrm{per}\,A - \mathrm{per}\,\tau_n(A)$. -/
noncomputable def marcusMincGap {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  A.permanent - (marcusMincTransform A).permanent

/-- Definitional expansion of `marcusMincGap`. -/
theorem marcusMincGap_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    marcusMincGap A = A.permanent - (marcusMincTransform A).permanent :=
  rfl

@[simp]
theorem marcusMincGap_uniformMatrix {n : ℕ} (hn : 2 ≤ n) :
    marcusMincGap (uniformMatrix n) = 0 := by
  rw [marcusMincGap_def, marcusMincTransform_uniformMatrix hn, sub_self]

/-- The explicit quantitative gap coefficient $\epsilon_n$ for `n ≥ 4`:
$\epsilon_4 = 71 / 3888$, and for $n \ge 5$,
$\epsilon_n = \frac{1}{2n} - \frac{n}{(n - 1)(2(n - 2)^2 - n)}$. -/
noncomputable def quantGapCoeff (n : ℕ) : ℝ :=
  if n = 4 then 71 / 3888
  else 1 / (2 * (n : ℝ)) - (n : ℝ) / (((n : ℝ) - 1) * (2 * ((n : ℝ) - 2) ^ 2 - (n : ℝ)))

/-- Definitional expansion of `quantGapCoeff`. -/
theorem quantGapCoeff_def (n : ℕ) :
    quantGapCoeff n =
      if n = 4 then 71 / 3888
      else 1 / (2 * (n : ℝ)) - (n : ℝ) / (((n : ℝ) - 1) * (2 * ((n : ℝ) - 2) ^ 2 - (n : ℝ))) :=
  rfl

@[simp]
theorem quantGapCoeff_four : quantGapCoeff 4 = 71 / 3888 := by
  rw [quantGapCoeff_def]
  simp

theorem quantGapCoeff_of_five_le {n : ℕ} (hn : 5 ≤ n) :
    quantGapCoeff n =
      1 / (2 * (n : ℝ)) - (n : ℝ) / (((n : ℝ) - 1) * (2 * ((n : ℝ) - 2) ^ 2 - (n : ℝ))) := by
  rw [quantGapCoeff_def, ite_eq_right]
  intro h4
  omega

/-! ### 3. Zero-Margin Matrices, Projection $Q$, and Subpermanents -/

/-- A square real matrix has **zero margins** if every row sum and every column sum is zero. -/
def HasZeroMargins {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i, ∑ j, X i j = 0) ∧ (∀ j, ∑ i, X i j = 0)

/-- Definitional characterization of `HasZeroMargins`. -/
theorem hasZeroMargins_def {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    HasZeroMargins X ↔ (∀ i, ∑ j, X i j = 0) ∧ (∀ j, ∑ i, X i j = 0) :=
  Iff.rfl

@[grind =]
theorem hasZeroMargins_iff {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    HasZeroMargins X ↔ (∀ i, ∑ j, X i j = 0) ∧ (∀ j, ∑ i, X i j = 0) :=
  Iff.rfl

/-- For `1 ≤ n` and $A \in \Omega_n$, the centered matrix $B = A - J_n$ has zero margins. -/
theorem hasZeroMargins_sub_uniformMatrix {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A ∈ doublyStochastic ℝ (Fin n)) :
    HasZeroMargins (A - uniformMatrix n) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · simp [sum_row_of_mem_doublyStochastic hA i, hn_pos.ne']
  · simp [sum_col_of_mem_doublyStochastic hA j, hn_pos.ne']

/-- The orthogonal projection matrix $Q = I_n - J_n$ onto $\mathbf{1}^\perp$. -/
noncomputable def zeroSumProj (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  1 - uniformMatrix n

/-- Definitional expansion of `zeroSumProj`. -/
theorem zeroSumProj_def (n : ℕ) : zeroSumProj n = 1 - uniformMatrix n :=
  rfl

@[simp, grind =]
theorem zeroSumProj_apply (n : ℕ) (i j : Fin n) :
    zeroSumProj n i j = (if i = j then 1 else 0) - (1 : ℝ) / (n : ℝ) := by
  simp [zeroSumProj_def, Matrix.one_apply]

@[simp]
theorem zeroSumProj_transpose (n : ℕ) : (zeroSumProj n)ᵀ = zeroSumProj n := by
  simp [zeroSumProj_def]

/-- For `1 ≤ n`, `zeroSumProj n` is idempotent: `Q * Q = Q`. -/
theorem zeroSumProj_mul_self {n : ℕ} (hn : 1 ≤ n) :
    zeroSumProj n * zeroSumProj n = zeroSumProj n := by
  simp [zeroSumProj_def, sub_mul, mul_sub, uniformMatrix_mul_uniformMatrix hn]

/-- For `1 ≤ n`, `zeroSumProj n` has zero margins. -/
theorem hasZeroMargins_zeroSumProj {n : ℕ} (hn : 1 ≤ n) :
    HasZeroMargins (zeroSumProj n) := by
  simpa [zeroSumProj_def] using
    hasZeroMargins_sub_uniformMatrix hn (Submonoid.one_mem _)

/-- Left multiplication by `zeroSumProj n` fixes any matrix with zero margins. -/
theorem zeroSumProj_mul_of_hasZeroMargins {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : HasZeroMargins X) :
    zeroSumProj n * X = X := by
  rw [zeroSumProj_def, sub_mul, Matrix.one_mul]
  ext i j
  simp [Matrix.mul_apply, ← Finset.mul_sum, hX.2 j]

/-- Right multiplication by `zeroSumProj n` fixes any matrix with zero margins. -/
theorem mul_zeroSumProj_of_hasZeroMargins {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : HasZeroMargins X) :
    X * zeroSumProj n = X := by
  rw [zeroSumProj_def, mul_sub, Matrix.mul_one]
  ext i j
  simp [Matrix.mul_apply, ← Finset.sum_mul, hX.1 i]

/-- If $A \in \Omega_n$, then $A - J_n = A Q$. -/
theorem sub_uniformMatrix_eq_mul_zeroSumProj {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A ∈ doublyStochastic ℝ (Fin n)) :
    A - uniformMatrix n = A * zeroSumProj n := by
  rw [zeroSumProj_def, mul_sub, Matrix.mul_one,
    mul_uniformMatrix_of_rowSum (sum_row_of_mem_doublyStochastic hA)]

/-- Canonical $k \times k$ submatrix `X[S, T]` indexed by `Fin k` via the order-preserving
enumerations of `S` and `T`. -/
noncomputable def submatrixOfFinset {n k : ℕ} (X : Matrix (Fin n) (Fin n) ℝ)
    (S T : Finset (Fin n)) (hS : S.card = k) (hT : T.card = k) :
    Matrix (Fin k) (Fin k) ℝ :=
  X.submatrix (fun i : Fin k ↦ (S.orderIsoOfFin hS i : Fin n))
    (fun j : Fin k ↦ (T.orderIsoOfFin hT j : Fin n))

/-- Definitional expansion of `submatrixOfFinset`. -/
theorem submatrixOfFinset_def {n k : ℕ} (X : Matrix (Fin n) (Fin n) ℝ)
    (S T : Finset (Fin n)) (hS : S.card = k) (hT : T.card = k) :
    submatrixOfFinset X S T hS hT =
      X.submatrix (fun i : Fin k ↦ (S.orderIsoOfFin hS i : Fin n))
        (fun j : Fin k ↦ (T.orderIsoOfFin hT j : Fin n)) :=
  rfl

@[simp, grind =]
theorem submatrixOfFinset_apply {n k : ℕ} (X : Matrix (Fin n) (Fin n) ℝ)
    (S T : Finset (Fin n)) (hS : S.card = k) (hT : T.card = k) (i j : Fin k) :
    submatrixOfFinset X S T hS hT i j =
      X (S.orderIsoOfFin hS i : Fin n) (T.orderIsoOfFin hT j : Fin n) :=
  rfl

/-- The permanent of `submatrixOfFinset X S T hS hT` agrees with the permanent computed with respect
to any pair of bijections `eS : Fin k ≃ S` and `eT : Fin k ≃ T`. -/
theorem permanent_submatrixOfFinset_eq {n k : ℕ} (X : Matrix (Fin n) (Fin n) ℝ)
    {S T : Finset (Fin n)} (hS : S.card = k) (hT : T.card = k)
    (eS : Fin k ≃ S) (eT : Fin k ≃ T) :
    (submatrixOfFinset X S T hS hT).permanent =
      (X.submatrix (fun i : Fin k ↦ (eS i : Fin n))
        (fun j : Fin k ↦ (eT j : Fin n))).permanent := by
  let M : Matrix (Fin k) (Fin k) ℝ :=
    X.submatrix (fun i : Fin k ↦ (eS i : Fin n)) (fun j : Fin k ↦ (eT j : Fin n))
  let σ : Equiv.Perm (Fin k) := (S.orderIsoOfFin hS).toEquiv.trans eS.symm
  let τ : Equiv.Perm (Fin k) := (T.orderIsoOfFin hT).toEquiv.trans eT.symm
  have hsub : submatrixOfFinset X S T hS hT = (M.submatrix σ id).submatrix id τ := by
    ext i j
    simp [M, σ, τ]
  rw [hsub, Matrix.permanent_permute_rows, Matrix.permanent_permute_cols]

/-- The sum $\sigma_k(X) = \sum_{|S|=|T|=k} \mathrm{per}\,X[S, T]$ of all $k \times k$
subpermanents of $X$. -/
noncomputable def subpermanentSum {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) : ℝ :=
  ∑ S ∈ ((Finset.univ : Finset (Fin n)).powersetCard k).attach,
    ∑ T ∈ ((Finset.univ : Finset (Fin n)).powersetCard k).attach,
      (submatrixOfFinset X S.1 T.1
        (Finset.mem_powersetCard.mp S.2).2
        (Finset.mem_powersetCard.mp T.2).2).permanent

/-- Definitional expansion of `subpermanentSum`. -/
theorem subpermanentSum_def {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    subpermanentSum X k =
      ∑ S ∈ ((Finset.univ : Finset (Fin n)).powersetCard k).attach,
        ∑ T ∈ ((Finset.univ : Finset (Fin n)).powersetCard k).attach,
          (submatrixOfFinset X S.1 T.1
            (Finset.mem_powersetCard.mp S.2).2
            (Finset.mem_powersetCard.mp T.2).2).permanent :=
  rfl

/-- For any matrix `X`, $\sigma_0(X) = 1$. -/
@[simp]
theorem subpermanentSum_zero {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    subpermanentSum X 0 = 1 := by
  rw [subpermanentSum_def]
  have hempty : ∀ S ∈ ((Finset.univ : Finset (Fin n)).powersetCard 0).attach,
      S = ⟨∅, Finset.mem_powersetCard.mpr ⟨Finset.empty_subset _, rfl⟩⟩ := fun S _ ↦ by
    ext1
    exact Finset.card_eq_zero.mp (Finset.mem_powersetCard.mp S.2).2
  rw [Finset.sum_eq_single ⟨∅, Finset.mem_powersetCard.mpr ⟨Finset.empty_subset _, rfl⟩⟩]
  · rw [Finset.sum_eq_single ⟨∅, Finset.mem_powersetCard.mpr ⟨Finset.empty_subset _, rfl⟩⟩]
    · exact Matrix.permanent_isEmpty
    · intro T hT hne
      exact (hne (hempty T hT)).elim
    · intro h
      exact (h (Finset.mem_attach _ _)).elim
  · intro S hS hne
    exact (hne (hempty S hS)).elim
  · intro h
    exact (h (Finset.mem_attach _ _)).elim

/-- Scaling a matrix by `c` scales `subpermanentSum X k` by `c ^ k`. -/
theorem subpermanentSum_smul {n : ℕ} (c : ℝ) (X : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    subpermanentSum (c • X) k = c ^ k * subpermanentSum X k := by
  rw [subpermanentSum_def, subpermanentSum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  have hsub : submatrixOfFinset (c • X) S.1 T.1
      (Finset.mem_powersetCard.mp S.2).2 (Finset.mem_powersetCard.mp T.2).2 =
      c • submatrixOfFinset X S.1 T.1
        (Finset.mem_powersetCard.mp S.2).2 (Finset.mem_powersetCard.mp T.2).2 := by
    ext i j
    simp
  rw [hsub, Matrix.permanent_smul, Fintype.card_fin]

/-- If $X$ has zero margins, then $\sigma_1(X) = 0$. -/
theorem subpermanentSum_one_of_hasZeroMargins {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : HasZeroMargins X) :
    subpermanentSum X 1 = 0 := by
  have hsum_all : ∑ i : Fin n, ∑ j : Fin n, X i j = 0 :=
    Finset.sum_eq_zero fun i _ ↦ hX.1 i
  have hbij :
      subpermanentSum X 1 = ∑ i : Fin n, ∑ j : Fin n, X i j := by
    rw [subpermanentSum_def]
    let f : Fin n →
        {S : Finset (Fin n) // S ∈ (Finset.univ : Finset (Fin n)).powersetCard 1} :=
      fun i ↦ ⟨{i}, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_singleton i⟩⟩
    have hf_bij : ∀ (g : {S : Finset (Fin n) //
        S ∈ (Finset.univ : Finset (Fin n)).powersetCard 1} → ℝ),
        (∑ S ∈ ((Finset.univ : Finset (Fin n)).powersetCard 1).attach, g S) =
          ∑ i : Fin n, g (f i) := fun g ↦ by
      refine (Finset.sum_bij (fun i _ ↦ f i) (fun i _ ↦ Finset.mem_attach _ _)
        (fun i₁ i₂ _ _ h ↦ Finset.singleton_injective (congrArg Subtype.val h))
        (fun S _ ↦ ?_) (fun _ _ ↦ rfl)).symm
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp (Finset.mem_powersetCard.mp S.2).2
      exact ⟨i, Finset.mem_univ _, Subtype.ext hi.symm⟩
    rw [hf_bij]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hf_bij]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.permanent_unique]
    have hi0 : ((f i).1.orderIsoOfFin
        (Finset.mem_powersetCard.mp (f i).2).2 0 : Fin n) = i :=
      Finset.mem_singleton.mp ((f i).1.orderIsoOfFin _ 0).2
    have hj0 : ((f j).1.orderIsoOfFin
        (Finset.mem_powersetCard.mp (f j).2).2 0 : Fin n) = j :=
      Finset.mem_singleton.mp ((f j).1.orderIsoOfFin _ 0).2
    simp [f, hi0, hj0]
  rw [hbij, hsum_all]

/-- For any $n \times n$ matrix `X`, $\sigma_n(X) = \mathrm{per}\,X$. -/
theorem subpermanentSum_self {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    subpermanentSum X n = X.permanent := by
  rw [subpermanentSum_def]
  have hcard : (Finset.univ : Finset (Fin n)).card = n := Finset.card_fin n
  have huniv : ∀ S ∈ ((Finset.univ : Finset (Fin n)).powersetCard n).attach,
      S = ⟨Finset.univ, Finset.mem_powersetCard.mpr ⟨le_rfl, hcard⟩⟩ := fun S _ ↦ by
    ext1
    exact Finset.eq_univ_of_card S.1
      (by simpa using (Finset.mem_powersetCard.mp S.2).2)
  rw [Finset.sum_eq_single ⟨Finset.univ, Finset.mem_powersetCard.mpr ⟨le_rfl, hcard⟩⟩]
  · rw [Finset.sum_eq_single ⟨Finset.univ, Finset.mem_powersetCard.mpr ⟨le_rfl, hcard⟩⟩]
    · have hperm := permanent_submatrixOfFinset_eq X
        (S := Finset.univ) (T := Finset.univ) hcard hcard
        ⟨fun i ↦ ⟨i, Finset.mem_univ i⟩, fun x ↦ x.1, fun _ ↦ rfl, fun x ↦ by ext; rfl⟩
        ⟨fun i ↦ ⟨i, Finset.mem_univ i⟩, fun x ↦ x.1, fun _ ↦ rfl, fun x ↦ by ext; rfl⟩
      have hsub_id : X.submatrix (fun i : Fin n ↦ i) (fun j : Fin n ↦ j) = X := rfl
      simpa [hsub_id] using hperm
    · intro T hT hne
      exact (hne (huniv T hT)).elim
    · intro h
      exact (h (Finset.mem_attach _ _)).elim
  · intro S hS hne
    exact (hne (huniv S hS)).elim
  · intro h
    exact (h (Finset.mem_attach _ _)).elim

end Papers.arxiv_2609_29262
