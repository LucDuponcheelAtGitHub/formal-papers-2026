module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenxuan Guo, Panos Toulis, Yuhao Wang,
   "Finite-sample Valid Permutation Inference under Multi-way Clustering", arXiv:2601.08610
   (v2), https://arxiv.org/abs/2601.08610. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Notation

/-!
# Dyadic Regression Model, Stacking, and Double Exchangeability

This module formalizes the dyadic linear regression stacking operator, two-way row/column
permutation actions and permutation matrices, and Assumption 1 (double exchangeability of
array-valued errors, together with the two-way random-effects model) from Sections 2 and 3 of
Guo, Toulis, and Wang (2026), *Finite-sample Valid Permutation Inference under Multi-way
Clustering* (`arXiv:2601.08610v2`).

## Main declarations

* `dyadicIdxEquiv`: Lexicographic equivalence `Fin n × Fin n ≃ Fin (n ^ 2)` mapping cell
  `(i, j)` to row `i * n + j`.
* `dyadicStackVec`, `dyadicUnstackVec`, `dyadicStackMatrix`: Lexicographic stacking of $n \times n$
  scalar and $n \times n \times p$ covariate arrays.
* `dyadicOutcomeVec`, `dyadicStackVec_cellModel_eq_dyadicOutcomeVec`: Matrix-form dyadic
  regression outcome vector $\mathbf{y} = \mathbf{X}\gamma + \mathbf{D}\beta +
  \boldsymbol{\varepsilon}$.
* `dyadicIndexPerm`, `dyadicPermVec`, `dyadicPermMatrix`, `dyadicPermMat`,
  `trace_dyadicPermMat`: Two-way permutation action $(\pi, \sigma) \in S_n \times S_n$,
  orthogonality identities, and fixed-point trace formula.
* `IsDoublyExchangeable`, `IsDoublyExchangeableStacked`, `RandomEffectsSpace`,
  `randomEffectsMeasure`, `randomEffectsError`, `isDoublyExchangeable_randomEffectsError`:
  Assumption 1 (double exchangeability) and verification for the random-effects error model.

## Source correspondence

* Section 2: Equations (1) and (2).
* Section 3: Equation (7); Assumption 1.
* Appendix G.1 (line 1494): Zero-trace property of derangement
  permutation matrices.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_08610

open MeasureTheory Matrix
open scoped Matrix

/-! ### 1. Dyadic Stacking and Two-Way Permutations -/

/-- Lexicographic equivalence `Fin n × Fin n ≃ Fin (n ^ 2)` mapping cell `(i, j)` to stacked row
index `i.val * n + j.val` (Section 3, line 237). -/
def dyadicIdxEquiv (n : ℕ) : Fin n × Fin n ≃ Fin (n ^ 2) :=
  finProdFinEquiv.trans (finCongr (sq n).symm)

theorem dyadicIdxEquiv_def (n : ℕ) :
    dyadicIdxEquiv n = finProdFinEquiv.trans (finCongr (sq n).symm) := by rfl

@[simp, grind =]
theorem coe_dyadicIdxEquiv (n : ℕ) (p : Fin n × Fin n) :
    (dyadicIdxEquiv n p : ℕ) = p.1.val * n + p.2.val := by
  simp only [dyadicIdxEquiv, Equiv.trans_apply, finCongr_apply, Fin.val_cast,
    finProdFinEquiv_apply_val]
  ring

theorem dyadicIdxEquiv_symm_apply (n : ℕ) (r : Fin (n ^ 2)) :
    (dyadicIdxEquiv n).symm r =
      (r.cast (sq n) |>.divNat, r.cast (sq n) |>.modNat) := by rfl

/-- Stack an $n \times n$ array of real observations into a vector of length $n^2$ in lexicographic
order (Section 3, lines 232–237). -/
def dyadicStackVec {n : ℕ} (y : Fin n → Fin n → ℝ) : Fin (n ^ 2) → ℝ :=
  fun r ↦ y ((dyadicIdxEquiv n).symm r).1 ((dyadicIdxEquiv n).symm r).2

theorem dyadicStackVec_def {n : ℕ} (y : Fin n → Fin n → ℝ) :
    dyadicStackVec y =
      fun r ↦ y ((dyadicIdxEquiv n).symm r).1 ((dyadicIdxEquiv n).symm r).2 := by rfl

@[simp, grind =]
theorem dyadicStackVec_apply {n : ℕ} (y : Fin n → Fin n → ℝ) (r : Fin (n ^ 2)) :
    dyadicStackVec y r = y ((dyadicIdxEquiv n).symm r).1 ((dyadicIdxEquiv n).symm r).2 := by rfl

/-- Evaluating `dyadicStackVec y` at `dyadicIdxEquiv n (i, j)` recovers `y i j`. -/
theorem dyadicStackVec_dyadicIdxEquiv {n : ℕ} (y : Fin n → Fin n → ℝ) (i j : Fin n) :
    dyadicStackVec y (dyadicIdxEquiv n (i, j)) = y i j := by simp [dyadicStackVec]

/-- Unstack a vector of length $n^2$ back into an $n \times n$ array of real observations. -/
def dyadicUnstackVec {n : ℕ} (v : Fin (n ^ 2) → ℝ) : Fin n → Fin n → ℝ :=
  fun i j ↦ v (dyadicIdxEquiv n (i, j))

theorem dyadicUnstackVec_def {n : ℕ} (v : Fin (n ^ 2) → ℝ) :
    dyadicUnstackVec v = fun i j ↦ v (dyadicIdxEquiv n (i, j)) := by rfl

@[simp, grind =]
theorem dyadicUnstackVec_apply {n : ℕ} (v : Fin (n ^ 2) → ℝ) (i j : Fin n) :
    dyadicUnstackVec v i j = v (dyadicIdxEquiv n (i, j)) := by rfl

@[simp, grind =]
theorem dyadicUnstackVec_dyadicStackVec {n : ℕ} (y : Fin n → Fin n → ℝ) :
    dyadicUnstackVec (dyadicStackVec y) = y := by ext i j; simp [dyadicUnstackVec]

@[simp, grind =]
theorem dyadicStackVec_dyadicUnstackVec {n : ℕ} (v : Fin (n ^ 2) → ℝ) :
    dyadicStackVec (dyadicUnstackVec v) = v := by ext r; simp [dyadicStackVec, dyadicUnstackVec]

/-- Stack an $n \times n$ array of $p$-dimensional covariate vectors into an $n^2 \times p$ design
matrix in lexicographic order (Section 3, lines 232–237). -/
def dyadicStackMatrix {n p : ℕ} (x : Fin n → Fin n → Fin p → ℝ) :
    Matrix (Fin (n ^ 2)) (Fin p) ℝ :=
  Matrix.of fun r l ↦ x ((dyadicIdxEquiv n).symm r).1 ((dyadicIdxEquiv n).symm r).2 l

theorem dyadicStackMatrix_def {n p : ℕ} (x : Fin n → Fin n → Fin p → ℝ) :
    dyadicStackMatrix x =
      Matrix.of fun r l ↦ x ((dyadicIdxEquiv n).symm r).1 ((dyadicIdxEquiv n).symm r).2 l := by rfl

@[simp, grind =]
theorem dyadicStackMatrix_apply {n p : ℕ} (x : Fin n → Fin n → Fin p → ℝ)
    (r : Fin (n ^ 2)) (l : Fin p) :
    dyadicStackMatrix x r l =
      x ((dyadicIdxEquiv n).symm r).1 ((dyadicIdxEquiv n).symm r).2 l := by rfl

/-- Evaluating `dyadicStackMatrix x` at row `dyadicIdxEquiv n (i, j)` and column `l` recovers
`x i j l`. -/
theorem dyadicStackMatrix_dyadicIdxEquiv {n p : ℕ} (x : Fin n → Fin n → Fin p → ℝ)
    (i j : Fin n) (l : Fin p) :
    dyadicStackMatrix x (dyadicIdxEquiv n (i, j)) l = x i j l := by simp [dyadicStackMatrix]

/-- Stacked dyadic linear regression outcome vector
$\mathbf{y} = \mathbf{X}\gamma + \mathbf{D}\beta + \boldsymbol{\varepsilon}$. -/
def dyadicOutcomeVec {n p d : ℕ}
    (X : Matrix (Fin (n ^ 2)) (Fin p) ℝ) (D : Matrix (Fin (n ^ 2)) (Fin d) ℝ)
    (γ : Fin p → ℝ) (β : Fin d → ℝ) (ε : Fin (n ^ 2) → ℝ) : Fin (n ^ 2) → ℝ :=
  X.mulVec γ + D.mulVec β + ε

theorem dyadicOutcomeVec_def {n p d : ℕ}
    (X : Matrix (Fin (n ^ 2)) (Fin p) ℝ) (D : Matrix (Fin (n ^ 2)) (Fin d) ℝ)
    (γ : Fin p → ℝ) (β : Fin d → ℝ) (ε : Fin (n ^ 2) → ℝ) :
    dyadicOutcomeVec X D γ β ε = X.mulVec γ + D.mulVec β + ε := by rfl

@[simp, grind =]
theorem dyadicOutcomeVec_apply {n p d : ℕ}
    (X : Matrix (Fin (n ^ 2)) (Fin p) ℝ) (D : Matrix (Fin (n ^ 2)) (Fin d) ℝ)
    (γ : Fin p → ℝ) (β : Fin d → ℝ) (ε : Fin (n ^ 2) → ℝ) (r : Fin (n ^ 2)) :
    dyadicOutcomeVec X D γ β ε r = X.mulVec γ r + D.mulVec β r + ε r := by rfl

@[simp, grind =]
theorem dyadicOutcomeVec_zero_beta {n p d : ℕ}
    (X : Matrix (Fin (n ^ 2)) (Fin p) ℝ) (D : Matrix (Fin (n ^ 2)) (Fin d) ℝ)
    (γ : Fin p → ℝ) (ε : Fin (n ^ 2) → ℝ) :
    dyadicOutcomeVec X D γ 0 ε = X.mulVec γ + ε := by simp [dyadicOutcomeVec]

@[simp, grind =]
theorem dyadicOutcomeVec_sub_mulVec {n p d : ℕ}
    (X : Matrix (Fin (n ^ 2)) (Fin p) ℝ) (D : Matrix (Fin (n ^ 2)) (Fin d) ℝ)
    (γ : Fin p → ℝ) (β : Fin d → ℝ) (ε : Fin (n ^ 2) → ℝ) :
    dyadicOutcomeVec X D γ β ε - D.mulVec β = X.mulVec γ + ε := by
  ext r; simp only [Pi.sub_apply, dyadicOutcomeVec_apply, Pi.add_apply]; ring

/-- Stacking the cell-wise dyadic regression model
$y_{ij} = x_{ij}^\top \gamma + d_{ij}^\top \beta + \varepsilon_{ij}$ yields
the matrix model $\mathbf{y} = \mathbf{X}\gamma + \mathbf{D}\beta + \boldsymbol{\varepsilon}$. -/
theorem dyadicStackVec_cellModel_eq_dyadicOutcomeVec {n p d : ℕ}
    (x : Fin n → Fin n → Fin p → ℝ) (dCov : Fin n → Fin n → Fin d → ℝ)
    (γ : Fin p → ℝ) (β : Fin d → ℝ) (ε : Fin n → Fin n → ℝ) :
    dyadicStackVec (fun i j ↦ (∑ l : Fin p, x i j l * γ l) +
        (∑ m : Fin d, dCov i j m * β m) + ε i j) =
      dyadicOutcomeVec (dyadicStackMatrix x) (dyadicStackMatrix dCov)
        γ β (dyadicStackVec ε) := by
  ext r; simp [dyadicOutcomeVec, Matrix.mulVec, dotProduct]

/-- Permutation on stacked indices `Fin (n ^ 2)` induced by a row permutation `π` and column
permutation `σ` on `Fin n` (Section 3.1, line 273). -/
def dyadicIndexPerm {n : ℕ} (π σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n ^ 2)) :=
  (dyadicIdxEquiv n).symm.trans ((Equiv.prodCongr π σ).trans (dyadicIdxEquiv n))

theorem dyadicIndexPerm_def {n : ℕ} (π σ : Equiv.Perm (Fin n)) :
    dyadicIndexPerm π σ =
      (dyadicIdxEquiv n).symm.trans ((Equiv.prodCongr π σ).trans (dyadicIdxEquiv n)) := by rfl

@[simp, grind =]
theorem dyadicIdxEquiv_symm_dyadicIndexPerm {n : ℕ} (π σ : Equiv.Perm (Fin n))
    (r : Fin (n ^ 2)) :
    (dyadicIdxEquiv n).symm (dyadicIndexPerm π σ r) =
      (π ((dyadicIdxEquiv n).symm r).1, σ ((dyadicIdxEquiv n).symm r).2) := by
  simp only [dyadicIndexPerm, Equiv.trans_apply, Equiv.symm_apply_apply]; rfl

@[simp, grind =]
theorem dyadicIndexPerm_dyadicIdxEquiv {n : ℕ} (π σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    dyadicIndexPerm π σ (dyadicIdxEquiv n (i, j)) = dyadicIdxEquiv n (π i, σ j) := by
  simp [dyadicIndexPerm]

@[simp, grind =]
theorem dyadicIndexPerm_one_one {n : ℕ} :
    dyadicIndexPerm (1 : Equiv.Perm (Fin n)) (1 : Equiv.Perm (Fin n)) = 1 := by
  refine Equiv.ext fun r ↦ ?_; simp [dyadicIndexPerm]

/-- Composition of `dyadicIndexPerm` via `Equiv.trans` acts componentwise on row and column
permutations. -/
theorem dyadicIndexPerm_trans {n : ℕ} (π₁ π₂ σ₁ σ₂ : Equiv.Perm (Fin n)) :
    (dyadicIndexPerm π₁ σ₁).trans (dyadicIndexPerm π₂ σ₂) =
      dyadicIndexPerm (π₁.trans π₂) (σ₁.trans σ₂) := by
  refine Equiv.ext fun r ↦ ?_
  simp only [dyadicIndexPerm, Equiv.trans_apply, Equiv.symm_apply_apply]; rfl

/-- Group multiplication of `dyadicIndexPerm` acts componentwise on row and column permutations. -/
theorem dyadicIndexPerm_mul {n : ℕ} (π₁ π₂ σ₁ σ₂ : Equiv.Perm (Fin n)) :
    dyadicIndexPerm (π₁ * π₂) (σ₁ * σ₂) =
      dyadicIndexPerm π₁ σ₁ * dyadicIndexPerm π₂ σ₂ := by
  refine Equiv.ext fun r ↦ ?_
  simp only [dyadicIndexPerm, Equiv.Perm.coe_mul, Function.comp_apply,
    Equiv.trans_apply, Equiv.symm_apply_apply]; rfl

/-- Inverse of `dyadicIndexPerm π σ` is `dyadicIndexPerm π.symm σ.symm`. -/
theorem dyadicIndexPerm_symm {n : ℕ} (π σ : Equiv.Perm (Fin n)) :
    (dyadicIndexPerm π σ).symm = dyadicIndexPerm π.symm σ.symm := by
  refine Equiv.ext fun r ↦ ?_; simp [dyadicIndexPerm]

/-- Two-way permuted vector $\mathbf{v}_{\pi,\sigma}$ whose $(i,j)$-th stacked entry equals
$v_{\pi(i),\sigma(j)}$ (Section 3.1, line 273). -/
def dyadicPermVec {n : ℕ} (π σ : Equiv.Perm (Fin n)) (v : Fin (n ^ 2) → ℝ) :
    Fin (n ^ 2) → ℝ :=
  fun r ↦ v (dyadicIndexPerm π σ r)

theorem dyadicPermVec_def {n : ℕ} (π σ : Equiv.Perm (Fin n)) (v : Fin (n ^ 2) → ℝ) :
    dyadicPermVec π σ v = fun r ↦ v (dyadicIndexPerm π σ r) := by rfl

@[simp, grind =]
theorem dyadicPermVec_apply {n : ℕ} (π σ : Equiv.Perm (Fin n)) (v : Fin (n ^ 2) → ℝ)
    (r : Fin (n ^ 2)) :
    dyadicPermVec π σ v r = v (dyadicIndexPerm π σ r) := by rfl

@[simp, grind =]
theorem dyadicPermVec_dyadicStackVec {n : ℕ} (π σ : Equiv.Perm (Fin n))
    (y : Fin n → Fin n → ℝ) :
    dyadicPermVec π σ (dyadicStackVec y) = dyadicStackVec (fun i j ↦ y (π i) (σ j)) := by
  ext r; simp [dyadicPermVec, dyadicStackVec]

@[simp, grind =]
theorem dyadicPermVec_one_one {n : ℕ} (v : Fin (n ^ 2) → ℝ) :
    dyadicPermVec (1 : Equiv.Perm (Fin n)) (1 : Equiv.Perm (Fin n)) v = v := by
  ext r; simp [dyadicPermVec]

/-- Two-way permuted design matrix $\mathbf{X}_{\pi,\sigma}$ obtained by permuting row clusters by
`π` and column clusters by `σ` (Section 3.1, line 273). -/
def dyadicPermMatrix {n p : ℕ} (π σ : Equiv.Perm (Fin n))
    (X : Matrix (Fin (n ^ 2)) (Fin p) ℝ) : Matrix (Fin (n ^ 2)) (Fin p) ℝ :=
  X.submatrix (dyadicIndexPerm π σ) id

theorem dyadicPermMatrix_def {n p : ℕ} (π σ : Equiv.Perm (Fin n))
    (X : Matrix (Fin (n ^ 2)) (Fin p) ℝ) :
    dyadicPermMatrix π σ X = X.submatrix (dyadicIndexPerm π σ) id := by rfl

@[simp, grind =]
theorem dyadicPermMatrix_apply {n p : ℕ} (π σ : Equiv.Perm (Fin n))
    (X : Matrix (Fin (n ^ 2)) (Fin p) ℝ) (r : Fin (n ^ 2)) (l : Fin p) :
    dyadicPermMatrix π σ X r l = X (dyadicIndexPerm π σ r) l := by rfl

@[simp, grind =]
theorem dyadicPermMatrix_dyadicStackMatrix {n p : ℕ} (π σ : Equiv.Perm (Fin n))
    (x : Fin n → Fin n → Fin p → ℝ) :
    dyadicPermMatrix π σ (dyadicStackMatrix x) =
      dyadicStackMatrix (fun i j l ↦ x (π i) (σ j) l) := by
  ext r l; simp [dyadicPermMatrix, dyadicStackMatrix]

/-- The $n^2 \times n^2$ permutation matrix $P_{\pi,\sigma}$ representing the two-way permutation
$(\pi, \sigma)$ on stacked vectors and matrices (Appendix G.1, line 1360). -/
def dyadicPermMat {n : ℕ} (π σ : Equiv.Perm (Fin n)) :
    Matrix (Fin (n ^ 2)) (Fin (n ^ 2)) ℝ :=
  Matrix.of fun r s ↦ if s = dyadicIndexPerm π σ r then 1 else 0

theorem dyadicPermMat_def {n : ℕ} (π σ : Equiv.Perm (Fin n)) :
    dyadicPermMat π σ = Matrix.of fun r s ↦ if s = dyadicIndexPerm π σ r then 1 else 0 := by rfl

@[simp, grind =]
theorem dyadicPermMat_apply {n : ℕ} (π σ : Equiv.Perm (Fin n)) (r s : Fin (n ^ 2)) :
    dyadicPermMat π σ r s = if s = dyadicIndexPerm π σ r then 1 else 0 := by rfl

@[simp, grind =]
theorem dyadicPermMat_mulVec {n : ℕ} (π σ : Equiv.Perm (Fin n)) (v : Fin (n ^ 2) → ℝ) :
    (dyadicPermMat π σ).mulVec v = dyadicPermVec π σ v := by
  ext r; simp [dyadicPermMat, Matrix.mulVec, dotProduct, dyadicPermVec]

@[simp, grind =]
theorem dyadicPermMat_mul {n p : ℕ} (π σ : Equiv.Perm (Fin n))
    (X : Matrix (Fin (n ^ 2)) (Fin p) ℝ) :
    dyadicPermMat π σ * X = dyadicPermMatrix π σ X := by
  ext r l; simp [dyadicPermMat, Matrix.mul_apply, dyadicPermMatrix]

/-- Transpose of the two-way permutation matrix `dyadicPermMat π σ`. -/
theorem dyadicPermMat_transpose {n : ℕ} (π σ : Equiv.Perm (Fin n)) :
    (dyadicPermMat π σ)ᵀ = dyadicPermMat π.symm σ.symm := by
  ext r s
  simp only [transpose_apply, dyadicPermMat_apply, ← dyadicIndexPerm_symm]
  by_cases h : r = dyadicIndexPerm π σ s
  · have h' : s = (dyadicIndexPerm π σ).symm r := by rw [h, Equiv.symm_apply_apply]
    rw [ite_eq_left h, ite_eq_left h']
  · have h' : s ≠ (dyadicIndexPerm π σ).symm r :=
      fun hs ↦ h (by rw [hs, Equiv.apply_symm_apply])
    rw [ite_eq_right h, ite_eq_right h']

@[simp, grind =]
theorem dyadicPermMat_transpose_mul_self {n : ℕ} (π σ : Equiv.Perm (Fin n)) :
    (dyadicPermMat π σ)ᵀ * dyadicPermMat π σ = 1 := by
  ext r s
  simp only [Matrix.mul_apply, transpose_apply, dyadicPermMat_apply, Matrix.one_apply]
  have hsum : (∑ k : Fin (n ^ 2), (if r = dyadicIndexPerm π σ k then (1 : ℝ) else 0) *
      (if s = dyadicIndexPerm π σ k then 1 else 0)) =
      ∑ k : Fin (n ^ 2), if k = (dyadicIndexPerm π σ).symm r then
        (if s = r then (1 : ℝ) else 0) else 0 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : k = (dyadicIndexPerm π σ).symm r
    · subst hk
      rw [ite_eq_left rfl, Equiv.apply_symm_apply, ite_eq_left rfl, one_mul]
    · have hr : r ≠ dyadicIndexPerm π σ k := fun hr ↦ hk (by rw [hr, Equiv.symm_apply_apply])
      rw [ite_eq_right hr, ite_eq_right hk, zero_mul]
  rw [hsum, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
  by_cases hrs : r = s
  · subst hrs; simp
  · have hsr : s ≠ r := Ne.symm hrs
    rw [ite_eq_right hsr, ite_eq_right hrs]

/-- Right-multiplying `dyadicPermMat π σ` by its transpose yields the identity matrix. -/
theorem dyadicPermMat_mul_transpose_self {n : ℕ} (π σ : Equiv.Perm (Fin n)) :
    dyadicPermMat π σ * (dyadicPermMat π σ)ᵀ = 1 := by
  ext r s; simp [Matrix.mul_apply, dyadicPermMat, Matrix.one_apply, eq_comm]

/-- The trace of the two-way permutation matrix $P_{\pi,\sigma}$ equals the product of the numbers
of fixed points of $\pi$ and $\sigma$. -/
theorem trace_dyadicPermMat {n : ℕ} (π σ : Equiv.Perm (Fin n)) :
    (dyadicPermMat π σ).trace =
      ((Finset.univ.filter fun i : Fin n ↦ π i = i).card : ℝ) *
      ((Finset.univ.filter fun j : Fin n ↦ σ j = j).card : ℝ) := by
  simp only [Matrix.trace, Matrix.diag_apply]
  have hsum := Equiv.sum_comp (dyadicIdxEquiv n)
    (fun r : Fin (n ^ 2) ↦ dyadicPermMat π σ r r)
  rw [← hsum, Fintype.sum_prod_type]
  have hterm : ∀ i j : Fin n,
      dyadicPermMat π σ (dyadicIdxEquiv n (i, j)) (dyadicIdxEquiv n (i, j)) =
        (if π i = i then (1 : ℝ) else 0) * (if σ j = j then 1 else 0) := by
    intro i j
    simp only [dyadicPermMat_apply, dyadicIndexPerm_dyadicIdxEquiv,
      (dyadicIdxEquiv n).injective.eq_iff, Prod.mk.injEq, @eq_comm _ i, @eq_comm _ j]
    by_cases h1 : π i = i <;> by_cases h2 : σ j = j <;> simp [h1, h2]
  simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_boole]

/-- If the row permutation $\pi$ has no fixed points, then $\mathrm{tr}(P_{\pi,\sigma}) = 0$
(Appendix G.1, line 1494). -/
theorem trace_dyadicPermMat_eq_zero_of_row_derangement {n : ℕ}
    {π σ : Equiv.Perm (Fin n)} (hπ : ∀ i : Fin n, π i ≠ i) :
    (dyadicPermMat π σ).trace = 0 := by
  rw [trace_dyadicPermMat]
  have hempty : (Finset.univ.filter fun i : Fin n ↦ π i = i) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun i _ ↦ hπ i
  simp [hempty]

/-- If the column permutation $\sigma$ has no fixed points, then
$\mathrm{tr}(P_{\pi,\sigma}) = 0$ (Appendix G.1, line 1494). -/
theorem trace_dyadicPermMat_eq_zero_of_col_derangement {n : ℕ}
    {π σ : Equiv.Perm (Fin n)} (hσ : ∀ j : Fin n, σ j ≠ j) :
    (dyadicPermMat π σ).trace = 0 := by
  rw [trace_dyadicPermMat]
  have hempty : (Finset.univ.filter fun j : Fin n ↦ σ j = j) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun j _ ↦ hσ j
  simp [hempty]

/-! ### 2. Assumption 1: Double Exchangeability and Two-Way Random-Effects Model -/

/-- Assumption 1: an $n \times n$ error array
$(\varepsilon_{ij})_{i,j \in \mathrm{Fin}\,n}$ is doubly exchangeable under $\mu$ (representing the
conditional law given covariates $\mathbf{X}, \mathbf{D}$) if its distribution is invariant under
all row and column permutations $\pi, \sigma \in S_n$. -/
def IsDoublyExchangeable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {n : ℕ}
    (ε : Ω → Fin n → Fin n → ℝ) : Prop :=
  ∀ (π σ : Equiv.Perm (Fin n)),
    Measure.map (fun ω i j ↦ ε ω (π i) (σ j)) μ = Measure.map ε μ

theorem isDoublyExchangeable_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {n : ℕ}
    (ε : Ω → Fin n → Fin n → ℝ) :
    IsDoublyExchangeable μ ε =
      ∀ (π σ : Equiv.Perm (Fin n)),
        Measure.map (fun ω i j ↦ ε ω (π i) (σ j)) μ = Measure.map ε μ := by rfl

@[simp, grind =]
theorem isDoublyExchangeable_iff {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {n : ℕ}
    (ε : Ω → Fin n → Fin n → ℝ) :
    IsDoublyExchangeable μ ε ↔
      ∀ (π σ : Equiv.Perm (Fin n)),
        Measure.map (fun ω i j ↦ ε ω (π i) (σ j)) μ = Measure.map ε μ := Iff.rfl

/-- Double exchangeability in stacked-vector form: the stacked error
vector $\boldsymbol{\varepsilon} : \Omega \to \mathrm{Fin}(n^2) \to \mathbb{R}$ has the same
distribution under $\mu$ as $\boldsymbol{\varepsilon}_{\pi,\sigma}$ for all
$\pi, \sigma \in S_n$. -/
def IsDoublyExchangeableStacked {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {n : ℕ}
    (ε : Ω → Fin (n ^ 2) → ℝ) : Prop :=
  ∀ (π σ : Equiv.Perm (Fin n)),
    Measure.map (fun ω ↦ dyadicPermVec π σ (ε ω)) μ = Measure.map ε μ

theorem isDoublyExchangeableStacked_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {n : ℕ}
    (ε : Ω → Fin (n ^ 2) → ℝ) :
    IsDoublyExchangeableStacked μ ε =
      ∀ (π σ : Equiv.Perm (Fin n)),
        Measure.map (fun ω ↦ dyadicPermVec π σ (ε ω)) μ = Measure.map ε μ := by rfl

@[simp, grind =]
theorem isDoublyExchangeableStacked_iff {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {n : ℕ}
    (ε : Ω → Fin (n ^ 2) → ℝ) :
    IsDoublyExchangeableStacked μ ε ↔
      ∀ (π σ : Equiv.Perm (Fin n)),
        Measure.map (fun ω ↦ dyadicPermVec π σ (ε ω)) μ = Measure.map ε μ := Iff.rfl

/-- Measurability of `dyadicStackVec`. -/
theorem measurable_dyadicStackVec (n : ℕ) : Measurable (dyadicStackVec (n := n)) :=
  Measurable.of_eval fun r ↦
    (measurable_pi_apply ((dyadicIdxEquiv n).symm r).2).comp
      (measurable_pi_apply ((dyadicIdxEquiv n).symm r).1)

/-- Measurability of `dyadicUnstackVec`. -/
theorem measurable_dyadicUnstackVec (n : ℕ) : Measurable (dyadicUnstackVec (n := n)) :=
  Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
    measurable_pi_apply (dyadicIdxEquiv n (i, j))

/-- Measurability of `dyadicPermVec π σ`. -/
theorem measurable_dyadicPermVec {n : ℕ} (π σ : Equiv.Perm (Fin n)) :
    Measurable (dyadicPermVec π σ) :=
  Measurable.of_eval fun r ↦ measurable_pi_apply (dyadicIndexPerm π σ r)

/-- Stacking preserves and reflects double exchangeability. -/
theorem isDoublyExchangeableStacked_dyadicStackVec_iff
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {n : ℕ}
    {ε : Ω → Fin n → Fin n → ℝ} (hε : Measurable ε) :
    IsDoublyExchangeableStacked μ (fun ω ↦ dyadicStackVec (ε ω)) ↔
      IsDoublyExchangeable μ ε := by
  have hperm_meas : ∀ π σ : Equiv.Perm (Fin n),
      Measurable (fun y : Fin n → Fin n → ℝ ↦ fun i j ↦ y (π i) (σ j)) := fun π σ ↦
    Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
      (measurable_pi_apply (σ j)).comp (measurable_pi_apply (π i))
  constructor
  · intro h π σ
    have hinner : Measurable (fun ω ↦ dyadicPermVec π σ (dyadicStackVec (ε ω))) :=
      (measurable_dyadicPermVec π σ).comp ((measurable_dyadicStackVec n).comp hε)
    have hstack : Measurable (fun ω ↦ dyadicStackVec (ε ω)) :=
      (measurable_dyadicStackVec n).comp hε
    have hmap := congrArg (Measure.map (dyadicUnstackVec (n := n))) (h π σ)
    rw [Measure.map_map (measurable_dyadicUnstackVec n) hinner,
      Measure.map_map (measurable_dyadicUnstackVec n) hstack] at hmap
    simpa [Function.comp_def] using hmap
  · intro h π σ
    have hperm_ε : Measurable (fun ω i j ↦ ε ω (π i) (σ j)) := (hperm_meas π σ).comp hε
    have h1 : (fun ω ↦ dyadicPermVec π σ (dyadicStackVec (ε ω))) =
        dyadicStackVec ∘ (fun ω i j ↦ ε ω (π i) (σ j)) := by ext ω r; simp
    rw [h1, ← Measure.map_map (measurable_dyadicStackVec n) hperm_ε, h π σ,
      Measure.map_map (measurable_dyadicStackVec n) hε]
    rfl

/-- Uniform additive shift $\varepsilon_{ij} - c$ preserves double exchangeability
(Section 3, line 258). -/
theorem IsDoublyExchangeable.sub_const
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ}
    {ε : Ω → Fin n → Fin n → ℝ} (h : IsDoublyExchangeable μ ε)
    (hε : Measurable ε) (c : ℝ) :
    IsDoublyExchangeable μ (fun ω i j ↦ ε ω i j - c) := by
  intro π σ
  let shift : (Fin n → Fin n → ℝ) → (Fin n → Fin n → ℝ) := fun y i j ↦ y i j - c
  have hshift : Measurable shift :=
    Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ by
      have hij : Measurable (fun y : Fin n → Fin n → ℝ ↦ y i j) :=
        (measurable_pi_apply j).comp (measurable_pi_apply i)
      exact hij.sub measurable_const
  have hperm : Measurable (fun ω i j ↦ ε ω (π i) (σ j)) :=
    Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ by
      have hij : Measurable (fun y : Fin n → Fin n → ℝ ↦ y (π i) (σ j)) :=
        (measurable_pi_apply (σ j)).comp (measurable_pi_apply (π i))
      exact hij.comp hε
  change Measure.map (shift ∘ fun ω i j ↦ ε ω (π i) (σ j)) μ = Measure.map (shift ∘ ε) μ
  rw [← Measure.map_map hshift hperm, h π σ, Measure.map_map hshift hε]

/-- Canonical sample space for the two-way random-effects model
$\varepsilon_{ij} = \eta_i + \xi_j + u_{ij}$. -/
abbrev RandomEffectsSpace (n : ℕ) : Type :=
  (Fin n → ℝ) × (Fin n → ℝ) × (Fin n × Fin n → ℝ)

/-- Canonical product law for independent i.i.d. row effects $\eta_i \sim \mu_\eta$, column effects
$\xi_j \sim \mu_\xi$, and cell disturbances $u_{ij} \sim \mu_u$. -/
noncomputable def randomEffectsMeasure {n : ℕ} (μ_η μ_ξ μ_u : Measure ℝ) :
    Measure (RandomEffectsSpace n) :=
  (Measure.pi fun _ : Fin n ↦ μ_η).prod
    ((Measure.pi fun _ : Fin n ↦ μ_ξ).prod
      (Measure.pi fun _ : Fin n × Fin n ↦ μ_u))

theorem randomEffectsMeasure_def {n : ℕ} (μ_η μ_ξ μ_u : Measure ℝ) :
    randomEffectsMeasure (n := n) μ_η μ_ξ μ_u =
      (Measure.pi fun _ : Fin n ↦ μ_η).prod
        ((Measure.pi fun _ : Fin n ↦ μ_ξ).prod
          (Measure.pi fun _ : Fin n × Fin n ↦ μ_u)) := by rfl

/-- Product probability measure instance for `randomEffectsMeasure`. -/
instance instIsProbabilityMeasureRandomEffectsMeasure {n : ℕ}
    (μ_η μ_ξ μ_u : Measure ℝ)
    [IsProbabilityMeasure μ_η] [IsProbabilityMeasure μ_ξ] [IsProbabilityMeasure μ_u] :
    IsProbabilityMeasure (randomEffectsMeasure (n := n) μ_η μ_ξ μ_u) := by
  unfold randomEffectsMeasure; infer_instance

/-- Two-way random-effects error array $\varepsilon_{ij}(\omega) = \eta_i + \xi_j + u_{ij}$. -/
def randomEffectsError (n : ℕ) (ω : RandomEffectsSpace n) (i j : Fin n) : ℝ :=
  ω.1 i + ω.2.1 j + ω.2.2 (i, j)

theorem randomEffectsError_def (n : ℕ) (ω : RandomEffectsSpace n) (i j : Fin n) :
    randomEffectsError n ω i j = ω.1 i + ω.2.1 j + ω.2.2 (i, j) := by rfl

@[simp, grind =]
theorem randomEffectsError_apply (n : ℕ) (ω : RandomEffectsSpace n) (i j : Fin n) :
    randomEffectsError n ω i j = ω.1 i + ω.2.1 j + ω.2.2 (i, j) := by rfl

/-- Measurability of `randomEffectsError n`. -/
theorem measurable_randomEffectsError (n : ℕ) : Measurable (randomEffectsError n) :=
  Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
    (((measurable_pi_apply i).comp measurable_fst).add
      ((measurable_pi_apply j).comp (measurable_fst.comp measurable_snd))).add
      ((measurable_pi_apply (i, j)).comp (measurable_snd.comp measurable_snd))

/-- Reindexing an i.i.d. finite product measure by a permutation is measure-preserving. -/
theorem measurePreserving_pi_comp_perm {ι : Type*} [Fintype ι]
    (ν : Measure ℝ) [SigmaFinite ν] (e : Equiv.Perm ι) :
    MeasurePreserving (fun (g : ι → ℝ) (i : ι) ↦ g (e i))
      (Measure.pi fun _ : ι ↦ ν) (Measure.pi fun _ : ι ↦ ν) := by
  convert measurePreserving_piCongrLeft (α := fun _ : ι ↦ ℝ) (fun _ : ι ↦ ν) e.symm
  simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, Equiv.piCongrLeft']

/-- The two-way random-effects model $\varepsilon_{ij} = \eta_i + \xi_j + u_{ij}$ with i.i.d.
components satisfies Assumption 1. -/
theorem isDoublyExchangeable_randomEffectsError {n : ℕ}
    (μ_η μ_ξ μ_u : Measure ℝ) [SigmaFinite μ_η] [SigmaFinite μ_ξ] [SigmaFinite μ_u] :
    IsDoublyExchangeable (randomEffectsMeasure (n := n) μ_η μ_ξ μ_u)
      (randomEffectsError n) := by
  intro π σ
  have h1 := measurePreserving_pi_comp_perm μ_η π
  have h2 := measurePreserving_pi_comp_perm μ_ξ σ
  have h3 := measurePreserving_pi_comp_perm μ_u (Equiv.prodCongr π σ)
  have hprod := h1.prod (h2.prod h3)
  have hcomp :
      (fun ω : RandomEffectsSpace n ↦ fun i j : Fin n ↦ randomEffectsError n ω (π i) (σ j)) =
      randomEffectsError n ∘
        Prod.map (fun (g : Fin n → ℝ) (i : Fin n) ↦ g (π i))
          (Prod.map (fun (g : Fin n → ℝ) (j : Fin n) ↦ g (σ j))
            (fun (g : Fin n × Fin n → ℝ) (p : Fin n × Fin n) ↦
              g (Equiv.prodCongr π σ p))) := by rfl
  rw [hcomp, ← Measure.map_map (measurable_randomEffectsError n) hprod.measurable]
  dsimp [randomEffectsMeasure]
  rw [hprod.map_eq]

end Papers.arxiv_2601_08610
