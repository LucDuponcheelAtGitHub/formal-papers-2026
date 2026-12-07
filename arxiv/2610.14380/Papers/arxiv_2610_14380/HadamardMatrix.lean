module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huck Bennett, Minki Hhan, Zihan Li, and
   Noah Stephens-Davidowitz, "Lattices with Large Kissing Number from Local Density",
   arXiv:2610.14380 (2026-10-09), https://arxiv.org/abs/2610.14380. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix

/-!
# Sylvester Hadamard Matrices and $\ell_p$-Norm Bounds

This module formalizes the recursively defined Sylvester Hadamard matrices $H_{2^k}$ over
$\mathbb{Z}$ and $\mathbb{R}$, their Hadamard orthogonality and invertibility properties, the
standard $\ell_p$--$\ell_2$ norm conversion inequality for $p \ge 2$, and the resulting
$\ell_p$-norm lower bounds on $H_{2^k} x$.

## Main declarations

* `powTwoSumEquiv`: canonical block-index equivalence
  `Fin (2 ^ k) ⊕ Fin (2 ^ k) ≃ Fin (2 ^ (k + 1))`.
* `sylvesterHadamardInt`: recursive Sylvester Hadamard matrix
  $H_{2^k} \in \mathbb{Z}^{2^k \times 2^k}$.
* `sylvesterHadamard`: real Sylvester Hadamard matrix
  $H_{2^k} \in \mathbb{R}^{2^k \times 2^k}$ obtained by casting `sylvesterHadamardInt`.
* `isHadamard_sylvesterHadamardInt`, `isHadamard_sylvesterHadamard`:
  verification that $H_{2^k}$ satisfies `Matrix.IsHadamard`.
* `sylvesterHadamard_transpose_mul_self`, `sylvesterHadamard_det_ne_zero`,
  `sylvesterHadamard_mulVec_injective`, `sum_sq_sylvesterHadamard_mulVec`,
  `sum_abs_rpow_sylvesterHadamard_single`: orthogonality, invertibility, Euclidean
  scaling, and column $\ell_p$-norm identities.
* `norm_conversion_lp_ge_l2`: the inequality
  $\|x\|_p \ge m^{1/p - 1/2} \|x\|_2$ for $p \ge 2$ and $x \in \mathbb{R}^m$.
* `hadamard_lp_norm_ge`, `hadamard_lp_norm_rpow_ge`: the inequalities
  $\|H_{2^k} x\|_p \ge (2^k)^{1/p} \|x\|_2$ and its $p$-th power form for $p \ge 2$.

## Source correspondence

* Definition 2.4: `sylvesterHadamardInt`, `sylvesterHadamard`.
* Fact 2.5: `isHadamard_sylvesterHadamardInt`, `isHadamard_sylvesterHadamard`,
  `sylvesterHadamard_transpose_mul_self`, `sylvesterHadamard_det_ne_zero`,
  `sylvesterHadamard_mulVec_injective`, `sum_sq_sylvesterHadamard_mulVec`,
  `sum_abs_rpow_sylvesterHadamard_single`.
* Fact 2.1: `norm_conversion_lp_ge_l2`.
* Lemma 2.6: `hadamard_lp_norm_ge`, `hadamard_lp_norm_rpow_ge`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_14380

open Matrix

/-- Equivalence between `Fin (2 ^ k) ⊕ Fin (2 ^ k)` and `Fin (2 ^ (k + 1))` realizing the
two-halves block partition `2 ^ (k + 1) = 2 ^ k + 2 ^ k`. -/
def powTwoSumEquiv (k : ℕ) : Fin (2 ^ k) ⊕ Fin (2 ^ k) ≃ Fin (2 ^ (k + 1)) :=
  finSumFinEquiv.trans (finCongr (by rw [pow_succ, mul_two]))

private lemma powTwoSumEquiv_symm_zero (k : ℕ) :
    (powTwoSumEquiv k).symm 0 = Sum.inl 0 := by
  apply (powTwoSumEquiv k).injective
  simp only [Equiv.apply_symm_apply, powTwoSumEquiv, Equiv.trans_apply,
    finSumFinEquiv_apply_left]
  ext
  simp

/-- The recursively defined Sylvester Hadamard matrix $H_{2^k} \in \{\pm 1\}^{2^k \times 2^k}$ over
$\mathbb{Z}$, with $H_1 = [1]$ and
$H_{2^{k+1}} = \begin{pmatrix} H_{2^k} & H_{2^k} \\ H_{2^k} & -H_{2^k} \end{pmatrix}$. -/
def sylvesterHadamardInt : (k : ℕ) → Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℤ
  | 0 => Matrix.of (fun _ _ ↦ 1)
  | k + 1 =>
      let H := sylvesterHadamardInt k
      Matrix.reindex (powTwoSumEquiv k) (powTwoSumEquiv k) (Matrix.fromBlocks H H H (-H))

/-- Base case equation for `sylvesterHadamardInt` at `k = 0`. -/
lemma sylvesterHadamardInt_zero_def :
    sylvesterHadamardInt 0 = Matrix.of (fun _ _ ↦ (1 : ℤ)) := by
  unfold sylvesterHadamardInt; rfl

/-- Entrywise evaluation of `sylvesterHadamardInt 0`. -/
@[simp]
lemma sylvesterHadamardInt_zero_apply (i j : Fin (2 ^ 0)) :
    sylvesterHadamardInt 0 i j = 1 := by
  unfold sylvesterHadamardInt; rfl

/-- Recursive block description of `sylvesterHadamardInt (k + 1)`. -/
lemma sylvesterHadamardInt_succ_def (k : ℕ) :
    sylvesterHadamardInt (k + 1) =
      Matrix.reindex (powTwoSumEquiv k) (powTwoSumEquiv k)
        (Matrix.fromBlocks (sylvesterHadamardInt k) (sylvesterHadamardInt k)
          (sylvesterHadamardInt k) (-sylvesterHadamardInt k)) := by
  conv_lhs => rw [sylvesterHadamardInt]

/-- The real Sylvester Hadamard matrix $H_{2^k} \in \mathbb{R}^{2^k \times 2^k}$, obtained by
casting `sylvesterHadamardInt k` entrywise to $\mathbb{R}$. -/
def sylvesterHadamard (k : ℕ) : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℝ :=
  (sylvesterHadamardInt k).map Int.cast

/-- Definitional equation for `sylvesterHadamard`. -/
lemma sylvesterHadamard_def (k : ℕ) :
    sylvesterHadamard k = (sylvesterHadamardInt k).map Int.cast := by
  unfold sylvesterHadamard; rfl

/-- Entrywise evaluation of `sylvesterHadamard`. -/
lemma sylvesterHadamard_apply (k : ℕ) (i j : Fin (2 ^ k)) :
    sylvesterHadamard k i j = ((sylvesterHadamardInt k i j : ℤ) : ℝ) := by
  unfold sylvesterHadamard; rfl

/-- Base case entrywise evaluation of `sylvesterHadamard 0`. -/
@[simp]
lemma sylvesterHadamard_zero_apply (i j : Fin (2 ^ 0)) :
    sylvesterHadamard 0 i j = 1 := by
  simp [sylvesterHadamard_apply]

/-- The integer Sylvester Hadamard matrix is symmetric. -/
@[simp]
theorem sylvesterHadamardInt_transpose (k : ℕ) :
    (sylvesterHadamardInt k)ᵀ = sylvesterHadamardInt k := by
  induction k with
  | zero =>
    ext i j
    rfl
  | succ k ih =>
    rw [sylvesterHadamardInt_succ_def, Matrix.reindex_apply, Matrix.transpose_submatrix,
      Matrix.fromBlocks_transpose, Matrix.transpose_neg, ih]

/-- The real Sylvester Hadamard matrix is symmetric. -/
@[simp]
theorem sylvesterHadamard_transpose (k : ℕ) :
    (sylvesterHadamard k)ᵀ = sylvesterHadamard k := by
  ext i j
  simp only [Matrix.transpose_apply, sylvesterHadamard_apply]
  have h := congr_fun (congr_fun (sylvesterHadamardInt_transpose k) i) j
  simpa [Matrix.transpose_apply] using congrArg (Int.cast (R := ℝ)) h

/-- Every entry of `sylvesterHadamardInt k` is `1` or `-1`. -/
theorem sylvesterHadamardInt_eq_one_or_neg_one (k : ℕ) (i j : Fin (2 ^ k)) :
    sylvesterHadamardInt k i j = 1 ∨ sylvesterHadamardInt k i j = -1 := by
  induction k with
  | zero =>
    exact Or.inl rfl
  | succ k ih =>
    rw [sylvesterHadamardInt_succ_def]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
    cases h1 : (powTwoSumEquiv k).symm i <;> cases h2 : (powTwoSumEquiv k).symm j
    · exact ih _ _
    · exact ih _ _
    · exact ih _ _
    · simp only [Matrix.fromBlocks_apply₂₂, Matrix.neg_apply]
      rcases ih _ _ with h | h
      · exact Or.inr (by rw [h])
      · exact Or.inl (by rw [h]; norm_num)

/-- Every entry of `sylvesterHadamard k` has absolute value `1`. -/
@[simp]
theorem abs_sylvesterHadamard_apply (k : ℕ) (i j : Fin (2 ^ k)) :
    |sylvesterHadamard k i j| = 1 := by
  rw [sylvesterHadamard_apply]
  rcases sylvesterHadamardInt_eq_one_or_neg_one k i j with h | h <;> simp [h]

/-- The `0`-th column of `sylvesterHadamardInt k` is the all-ones vector. -/
@[simp]
lemma sylvesterHadamardInt_apply_zero_right (k : ℕ) (i : Fin (2 ^ k)) :
    sylvesterHadamardInt k i 0 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [sylvesterHadamardInt_succ_def]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, powTwoSumEquiv_symm_zero]
    cases h1 : (powTwoSumEquiv k).symm i with
    | inl i' => simpa [Matrix.fromBlocks] using ih i'
    | inr i' => simpa [Matrix.fromBlocks] using ih i'

/-- The `0`-th column of `sylvesterHadamard k` is the all-ones vector. -/
@[simp]
theorem sylvesterHadamard_apply_zero_right (k : ℕ) (i : Fin (2 ^ k)) :
    sylvesterHadamard k i 0 = 1 := by
  simp [sylvesterHadamard_apply]

/-- Multiplying `sylvesterHadamard k` by the `0`-th standard basis vector yields the all-ones
vector. -/
theorem sylvesterHadamard_mulVec_single_zero (k : ℕ) :
    sylvesterHadamard k *ᵥ Pi.single 0 (1 : ℝ) = fun _ ↦ 1 := by
  ext i
  simp [Matrix.mulVec_single]

private lemma sylvesterHadamardInt_mul_self (k : ℕ) :
    sylvesterHadamardInt k * sylvesterHadamardInt k = ((2 ^ k : ℕ) : ℤ) • (1 : Matrix _ _ ℤ) := by
  induction k with
  | zero =>
    ext i j
    have hi : i = 0 := Fin.ext (by omega)
    have hj : j = 0 := Fin.ext (by omega)
    subst hi; subst hj
    simp [Matrix.mul_apply]
  | succ k ih =>
    rw [sylvesterHadamardInt_succ_def]
    have hblock :
        let H := sylvesterHadamardInt k
        Matrix.fromBlocks H H H (-H) * Matrix.fromBlocks H H H (-H) =
          ((2 ^ (k + 1) : ℕ) : ℤ) • (1 : Matrix (Fin (2 ^ k) ⊕ Fin (2 ^ k)) _ ℤ) := by
      intro H
      rw [Matrix.fromBlocks_multiply]
      have hH2 : H * H = ((2 ^ k : ℕ) : ℤ) • (1 : Matrix _ _ ℤ) := ih
      have h2k : ((2 ^ (k + 1) : ℕ) : ℤ) = ((2 ^ k : ℕ) : ℤ) + ((2 ^ k : ℕ) : ℤ) := by
        push_cast
        ring
      ext (i | i) (j | j)
      · simp only [Matrix.fromBlocks_apply₁₁, Matrix.add_apply, hH2, Matrix.smul_apply,
          Matrix.one_apply, smul_eq_mul, Sum.inl.injEq, h2k]
        split_ifs <;> ring
      · simp only [Matrix.fromBlocks_apply₁₂, Matrix.add_apply, Matrix.mul_neg, Matrix.neg_apply,
          Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, reduceCtorEq, ↓reduceIte, mul_zero]
        ring
      · simp only [Matrix.fromBlocks_apply₂₁, Matrix.add_apply, Matrix.neg_mul, Matrix.neg_apply,
          Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, reduceCtorEq, ↓reduceIte, mul_zero]
        ring
      · simp only [Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.neg_mul, Matrix.mul_neg,
          neg_neg, hH2, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Sum.inr.injEq, h2k]
        split_ifs <;> ring
    calc
      Matrix.reindex (powTwoSumEquiv k) (powTwoSumEquiv k)
          (Matrix.fromBlocks (sylvesterHadamardInt k) (sylvesterHadamardInt k)
            (sylvesterHadamardInt k) (-sylvesterHadamardInt k)) *
        Matrix.reindex (powTwoSumEquiv k) (powTwoSumEquiv k)
          (Matrix.fromBlocks (sylvesterHadamardInt k) (sylvesterHadamardInt k)
            (sylvesterHadamardInt k) (-sylvesterHadamardInt k))
          = Matrix.reindex (powTwoSumEquiv k) (powTwoSumEquiv k)
              (Matrix.fromBlocks (sylvesterHadamardInt k) (sylvesterHadamardInt k)
                (sylvesterHadamardInt k) (-sylvesterHadamardInt k) *
              Matrix.fromBlocks (sylvesterHadamardInt k) (sylvesterHadamardInt k)
                (sylvesterHadamardInt k) (-sylvesterHadamardInt k)) := by
            simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
      _ = Matrix.reindex (powTwoSumEquiv k) (powTwoSumEquiv k)
            (((2 ^ (k + 1) : ℕ) : ℤ) • (1 : Matrix (Fin (2 ^ k) ⊕ Fin (2 ^ k)) _ ℤ)) := by
            rw [hblock]
      _ = ((2 ^ (k + 1) : ℕ) : ℤ) • (1 : Matrix (Fin (2 ^ (k + 1))) _ ℤ) := by
            ext i j
            simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.smul_apply,
              Matrix.one_apply, smul_eq_mul, EmbeddingLike.apply_eq_iff_eq]

/-- The integer Sylvester Hadamard matrix satisfies `Matrix.IsHadamard`. -/
theorem isHadamard_sylvesterHadamardInt (k : ℕ) :
    (sylvesterHadamardInt k).IsHadamard where
  apply_mem i j := by
    rw [Unitary.mem_iff_eq_one_or_eq_neg_one]
    exact sylvesterHadamardInt_eq_one_or_neg_one k i j
  mul_conjTranspose := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, sylvesterHadamardInt_transpose,
      sylvesterHadamardInt_mul_self]
    simp
  conjTranspose_mul := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, sylvesterHadamardInt_transpose,
      sylvesterHadamardInt_mul_self]
    simp

/-- Orthogonality of the real Sylvester Hadamard matrix: $H_{2^k}^\top H_{2^k} = 2^k I_{2^k}$. -/
theorem sylvesterHadamard_transpose_mul_self (k : ℕ) :
    (sylvesterHadamard k)ᵀ * sylvesterHadamard k = ((2 ^ k : ℕ) : ℝ) • (1 : Matrix _ _ ℝ) := by
  rw [sylvesterHadamard_transpose]
  ext i j
  have h := congr_fun (congr_fun (sylvesterHadamardInt_mul_self k) i) j
  simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at h ⊢
  have hc := congrArg (Int.cast (R := ℝ)) h
  simp only [sylvesterHadamard_apply]
  push_cast at hc ⊢
  simpa only [apply_ite (Int.cast (R := ℝ)), Int.cast_one, Int.cast_zero] using hc

/-- The real Sylvester Hadamard matrix satisfies `Matrix.IsHadamard`. -/
theorem isHadamard_sylvesterHadamard (k : ℕ) :
    (sylvesterHadamard k).IsHadamard where
  apply_mem i j := by
    rw [Unitary.mem_iff_eq_one_or_eq_neg_one, sylvesterHadamard_apply]
    rcases sylvesterHadamardInt_eq_one_or_neg_one k i j with h | h <;> simp [h]
  mul_conjTranspose := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, sylvesterHadamard_transpose]
    simpa [sylvesterHadamard_transpose] using sylvesterHadamard_transpose_mul_self k
  conjTranspose_mul := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    simpa using sylvesterHadamard_transpose_mul_self k

/-- The real Sylvester Hadamard matrix is nonsingular: $\det(H_{2^k}) \ne 0$. -/
theorem sylvesterHadamard_det_ne_zero (k : ℕ) :
    (sylvesterHadamard k).det ≠ 0 := by
  refine (isHadamard_sylvesterHadamard k).det_ne_zero ?_
  simp

/-- Left multiplication by `sylvesterHadamard k` is injective on $\mathbb{R}^{2^k}$. -/
theorem sylvesterHadamard_mulVec_injective (k : ℕ) :
    Function.Injective (sylvesterHadamard k).mulVec := by
  intro x y hxy
  have h1 := congrArg (sylvesterHadamard k)ᵀ.mulVec hxy
  simp only [Matrix.mulVec_mulVec, sylvesterHadamard_transpose_mul_self,
    Matrix.smul_mulVec, Matrix.one_mulVec] at h1
  have hne : ((2 ^ k : ℕ) : ℝ) ≠ 0 := by positivity
  exact smul_right_injective (Fin (2 ^ k) → ℝ) hne h1

/-- Euclidean norm scaling of `sylvesterHadamard k`:
$\sum_i (H_{2^k} x)_i^2 = 2^k \sum_i x_i^2$. -/
theorem sum_sq_sylvesterHadamard_mulVec (k : ℕ) (x : Fin (2 ^ k) → ℝ) :
    ∑ i, (sylvesterHadamard k *ᵥ x) i ^ 2 = (2 ^ k : ℝ) * ∑ i, x i ^ 2 := by
  have hdot :
      (sylvesterHadamard k *ᵥ x) ⬝ᵥ (sylvesterHadamard k *ᵥ x) =
        ((2 ^ k : ℕ) : ℝ) * (x ⬝ᵥ x) := by
    calc
      (sylvesterHadamard k *ᵥ x) ⬝ᵥ (sylvesterHadamard k *ᵥ x)
          = x ⬝ᵥ ((sylvesterHadamard k)ᵀ *ᵥ (sylvesterHadamard k *ᵥ x)) := by
            symm
            rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      _ = x ⬝ᵥ (((sylvesterHadamard k)ᵀ * sylvesterHadamard k) *ᵥ x) := by
            rw [Matrix.mulVec_mulVec]
      _ = x ⬝ᵥ ((((2 ^ k : ℕ) : ℝ) • (1 : Matrix _ _ ℝ)) *ᵥ x) := by
            rw [sylvesterHadamard_transpose_mul_self]
      _ = ((2 ^ k : ℕ) : ℝ) * (x ⬝ᵥ x) := by
            rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  simpa [dotProduct, sq] using hdot

/-- For any $p \in \mathbb{R}$ and any standard basis vector $e_j$,
$\left(\sum_i |(H_{2^k} e_j)_i|^p\right)^{1/p} = (2^k)^{1/p}$. -/
theorem sum_abs_rpow_sylvesterHadamard_single (p : ℝ) (k : ℕ) (j : Fin (2 ^ k)) :
    (∑ i, |(sylvesterHadamard k *ᵥ Pi.single j (1 : ℝ)) i| ^ p) ^ (1 / p) =
      ((2 ^ k : ℕ) : ℝ) ^ (1 / p) := by
  simp [Matrix.mulVec_single]

/-- Standard $\ell_p$--$\ell_2$ norm conversion inequality: for $2 \le p$ and $x \in \mathbb{R}^m$,
$m^{1/p - 1/2} \|x\|_2 \le \|x\|_p$. -/
theorem norm_conversion_lp_ge_l2 {m : ℕ} {p : ℝ} (hp : 2 ≤ p) (x : Fin m → ℝ) :
    ((m : ℝ) ^ (1 / p - 1 / 2)) * (∑ i, |x i| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) ≤
      (∑ i, |x i| ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  have hq : 1 ≤ p / 2 := by linarith
  have hsum := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (s := Finset.univ)
    (f := fun i : Fin m ↦ |x i| ^ (2 : ℝ)) hq (fun i _ ↦ by positivity)
  have hrhs : ∑ i : Fin m, (|x i| ^ (2 : ℝ)) ^ (p / 2) = ∑ i : Fin m, |x i| ^ p := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Real.rpow_mul (abs_nonneg (x i))]
    congr 1
    ring
  rw [hrhs, Finset.card_univ, Fintype.card_fin] at hsum
  have hsum_nonneg : 0 ≤ (∑ i : Fin m, |x i| ^ (2 : ℝ)) ^ (p / 2) :=
    Real.rpow_nonneg (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _
  have hpow := Real.rpow_le_rpow hsum_nonneg hsum (by positivity : 0 ≤ 1 / p)
  have hleft :
      ((∑ i : Fin m, |x i| ^ (2 : ℝ)) ^ (p / 2)) ^ (1 / p) =
        (∑ i : Fin m, |x i| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
    rw [← Real.rpow_mul (Finset.sum_nonneg fun i _ ↦ by positivity)]
    congr 1
    field_simp
  have hright :
      ((m : ℝ) ^ (p / 2 - 1) * ∑ i : Fin m, |x i| ^ p) ^ (1 / p) =
        (m : ℝ) ^ (1 / 2 - 1 / p) * (∑ i : Fin m, |x i| ^ p) ^ (1 / p) := by
    rw [Real.mul_rpow (by positivity) (Finset.sum_nonneg fun i _ ↦ by positivity),
      ← Real.rpow_mul (Nat.cast_nonneg m)]
    congr 2
    field_simp
  rw [hleft, hright] at hpow
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [Real.rpow_nonneg]
  · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hmul := mul_le_mul_of_nonneg_left hpow
      (Real.rpow_nonneg hm_pos.le (1 / p - 1 / 2))
    refine hmul.trans_eq ?_
    rw [← mul_assoc, ← Real.rpow_add hm_pos]
    have hexp : 1 / p - 1 / 2 + (1 / 2 - 1 / p) = 0 := by ring
    rw [hexp, Real.rpow_zero, one_mul]

/-- Lower bound on the $\ell_p$-norm of $H_{2^k} x$: for $2 \le p$ and $x \in \mathbb{R}^{2^k}$,
$(2^k)^{1/p} \|x\|_2 \le \|H_{2^k} x\|_p$. -/
theorem hadamard_lp_norm_ge {p : ℝ} (hp : 2 ≤ p) (k : ℕ) (x : Fin (2 ^ k) → ℝ) :
    ((2 ^ k : ℕ) : ℝ) ^ (1 / p) * (∑ i, |x i| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) ≤
      (∑ i, |(sylvesterHadamard k *ᵥ x) i| ^ p) ^ (1 / p) := by
  have hconv := norm_conversion_lp_ge_l2 hp (sylvesterHadamard k *ᵥ x)
  have h2k_pos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
  have hl2 :
      (∑ i, |(sylvesterHadamard k *ᵥ x) i| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) =
        ((2 ^ k : ℕ) : ℝ) ^ (1 / (2 : ℝ)) * (∑ i, |x i| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
    have hsq : ∀ y : Fin (2 ^ k) → ℝ, ∑ i, |y i| ^ (2 : ℝ) = ∑ i, y i ^ 2 := fun y ↦ by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
    rw [hsq, hsq, sum_sq_sylvesterHadamard_mulVec]
    rw [show (2 ^ k : ℝ) = ((2 ^ k : ℕ) : ℝ) by norm_cast,
      Real.mul_rpow h2k_pos.le (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
  rw [hl2, ← mul_assoc, ← Real.rpow_add h2k_pos] at hconv
  have hexp : 1 / p - 1 / 2 + 1 / (2 : ℝ) = 1 / p := by ring
  simpa [hexp] using hconv

/-- $p$-th power form of the $\ell_p$--$\ell_2$ lower bound on $H_{2^k} x$: for $2 \le p$ and
$x \in \mathbb{R}^{2^k}$,
$(2^k)^{1 - p/2} \left(\sum_i (H_{2^k} x)_i^2\right)^{p/2} \le \sum_i |(H_{2^k} x)_i|^p$. -/
theorem hadamard_lp_norm_rpow_ge {p : ℝ} (hp : 2 ≤ p) (k : ℕ) (x : Fin (2 ^ k) → ℝ) :
    ((2 ^ k : ℕ) : ℝ) ^ (1 - p / 2) * (∑ i, (sylvesterHadamard k *ᵥ x) i ^ 2) ^ (p / 2) ≤
      ∑ i, |(sylvesterHadamard k *ᵥ x) i| ^ p := by
  have h2k_pos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
  have hq : 1 ≤ p / 2 := by linarith
  have hsum := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (s := Finset.univ)
    (f := fun i : Fin (2 ^ k) ↦ (sylvesterHadamard k *ᵥ x) i ^ 2) hq
    (fun i _ ↦ sq_nonneg _)
  have hrhs :
      ∑ i : Fin (2 ^ k), ((sylvesterHadamard k *ᵥ x) i ^ 2) ^ (p / 2) =
        ∑ i : Fin (2 ^ k), |(sylvesterHadamard k *ᵥ x) i| ^ p := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← sq_abs, show |(sylvesterHadamard k *ᵥ x) i| ^ 2 =
        |(sylvesterHadamard k *ᵥ x) i| ^ (2 : ℝ) by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast],
      ← Real.rpow_mul (abs_nonneg _)]
    congr 1
    ring
  rw [hrhs, Finset.card_univ, Fintype.card_fin] at hsum
  have hmul := mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg h2k_pos.le (1 - p / 2))
  refine hmul.trans_eq ?_
  rw [← mul_assoc, ← Real.rpow_add h2k_pos]
  have hexp : 1 - p / 2 + (p / 2 - 1) = 0 := by ring
  rw [hexp, Real.rpow_zero, one_mul]

end Papers.arxiv_2610_14380
