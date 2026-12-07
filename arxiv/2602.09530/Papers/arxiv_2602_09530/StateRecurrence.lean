module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zihang Liu, Oleg Balabanov, Yaoqing Yang, Michael W. Mahoney, "Learning to Discover Iterative
Spectral Algorithms", arXiv:2602.09530 (v1), https://arxiv.org/abs/2602.09530. Original paper
copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.LinearAlgebra.Matrix.Diagonalizable
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.Basic
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Papers.arxiv_2602_09530.Defs

/-!
# State-Transition Recurrences, Polynomial Bases, and Invariance Properties

This module establishes the algebraic theory of the three-block state-transition parameterization
in `AutoSpec` (`arXiv:2602.09530v2`, Section 3, Section 4.3, Appendix A.1, and Appendix G):

1. **Block extraction and polynomial evaluation equivalence**:
   component recurrences for `(polyStateA, polyStateB, polyStateC)` and `(blockStateA, blockStateB,
   blockStateC)`, unconditional agreement of `initTransitionBlock`, matrix-state iterations, and
   matrix-free vector-state iterations with polynomial evaluation `aeval X (threeTermPoly c d)` on
   arbitrary square matrices, and the matrix-transpose identity
   `(fromCols (fromCols A_k B_k) C_k)ᵀ = V_k` on symmetric matrices.
2. **Affine three-term recurrence (`prop_affine_three_term`) and Chebyshev specialization**:
   when `ρ_k = 0` for `1 ≤ k ≤ d`, the accumulator remains `1` and `C_k` satisfies the affine
   three-term recursion `C_{k+1} = γ_k I + η_k C_{k-1} + α_k C_k + β_k X C_k`, recovering the
   Chebyshev polynomials of the first kind `Polynomial.Chebyshev.T R` at
   `(γ_k, η_k, α_k, β_k) = (0, -1, 0, 2)`.
3. **Learned basis expansion (`prop_basis_expansion`) and source notation witness**:
   when `γ_k = 0` for `1 ≤ k < d` and `η_d = α_d = β_d = 0`, `C_k = blockStateC c X k` satisfies
   the homogeneous three-term recursion and the terminal output
   `V_{d+1} = threeTermMatrixOutput c d X` expands as `γ_d I + γ_d ∑_{k=1}^{d-1} ρ_k C_k`,
   together with a positive-definite `2 × 2` witness showing that `C_d` itself does not equal this
   terminal sum.
4. **Degree bounds, leading coefficients, similarity/spectral invariance, normalization, and
   extensions**: degree bounds and exact product formula `∏_{j=1}^d β_j` for the top coefficient,
   affine-window leading-coefficient scaling, diagonal reduction and spectrum invariance on
   diagonalizable operators, scale-invariant state normalization, and properties of quadratic,
   rational resolvent, heavy-ball, and Nesterov transitions.

## Main declarations

- Polynomial & block state components: `polyStateA`, `polyStateB`, `polyStateC`, `blockStateA`,
  `blockStateB`, `blockStateC`, `polyStateA_succ`, `polyStateB_succ`, `polyStateC_succ`,
  `stateTransitionBlock_mul_fromRows`, `readoutTransitionBlock_mul_fromRows`,
  `initTransitionBlock_eq_fromRows_aeval`, `blockStateIterate_eq_fromRows_aeval`,
  `fromCols_blockState_transpose_eq_blockStateIterate_of_isSymm`,
  `threeTermMatrixOutput_eq_aeval`, `blockVecIterate_eq_mulVec`, `blockVecReadout_eq_aeval_mulVec`.
- Specializations: `polyStateA_eq_one_of_rho_eq_zero`, `prop_affine_three_term`,
  `prop_affine_three_term_matrix`, `polyStateC_chebyshev`, `threeTermPoly_chebyshev`,
  `polyStateA_eq_one_add_sum`, `prop_basis_expansion`, `prop_basis_expansion_matrix`,
  `prop_basis_expansion_lhs_notation_counterexample`.
- Degree & leading coefficient: `natDegree_polyStateA_le`, `natDegree_polyStateB_le`,
  `natDegree_polyStateC_le`, `natDegree_threeTermPoly_le`,
  `natDegree_threeTermPoly_le_of_beta_eq_zero`, `coeff_polyStateC_self`,
  `coeff_threeTermPoly_succ`, `natDegree_threeTermPoly_eq`, `leadingCoeff_threeTermPoly`,
  `leadingCoeff_threeTermPoly_comp_affine`.
- Diagonalization, spectrum & normalization: `threeTermMatrixOutput_diagonal`,
  `aeval_threeTermPoly_conj_diagonal`, `threeTermMatrixOutput_conj_diagonal`,
  `isConj_aeval_of_isConj`, `spectrum_aeval_eq_of_isConj`,
  `spectrum_aeval_of_isDiagonalizable`, `spectrum_aeval_eq_of_isDiagonalizable_of_spectrum_eq`,
  `normalizedStateIterate_eq_smul`, `blockStateIterate_eq_prod_smul_normalizedStateIterate`,
  `readoutTransitionBlock_mul_normalizedStateIterate`.
- Extensions: `quadraticBlockUpdate_diagonal`, `quadraticBlockUpdate_conj_orthogonal`,
  `quadraticBlockUpdate_smul_right`, `rationalResolventStep_diagonal`,
  `rationalResolventStep_conj`, `nesterovStep_zero_eq_heavyBallStep`,
  `heavyBallStep_zero_eq_gradStep`, `nesterovStep_linear`.

## Source correspondence

- `sections/problem_setup.tex`:
  `polyStateA`, `polyStateB`, `polyStateC`, `blockStateA`, `blockStateB`, `blockStateC`,
  `initTransitionBlock_eq_fromRows_aeval`, `blockStateIterate_eq_fromRows_aeval`,
  `fromCols_blockState_transpose_eq_blockStateIterate_of_isSymm`,
  `threeTermMatrixOutput_eq_aeval`, `blockVecIterate_eq_mulVec`, `blockVecReadout_eq_aeval_mulVec`.
- `sections/problem_setup.tex`:
  `polyStateA_eq_one_of_rho_eq_zero`, `prop_affine_three_term`, `prop_affine_three_term_matrix`,
  `polyStateC_chebyshev`, `threeTermPoly_chebyshev`.
- `sections/problem_setup.tex`:
  `polyStateA_eq_one_add_sum`, `prop_basis_expansion`, `prop_basis_expansion_matrix`,
  `prop_basis_expansion_lhs_notation_counterexample`.
- `sections/methodology.tex`:
  `threeTermMatrixOutput_diagonal`, `aeval_threeTermPoly_conj_diagonal`,
  `threeTermMatrixOutput_conj_diagonal`, `isConj_aeval_of_isConj`, `spectrum_aeval_eq_of_isConj`,
  `spectrum_aeval_eq_of_isDiagonalizable_of_spectrum_eq`, `normalizedStateIterate_eq_smul`,
  `readoutTransitionBlock_mul_normalizedStateIterate`.
- `sections/appendix.tex`: `natDegree_threeTermPoly_le`, `coeff_threeTermPoly_succ`,
  `leadingCoeff_threeTermPoly`, `leadingCoeff_threeTermPoly_comp_affine`,
  `quadraticBlockUpdate_diagonal`, `rationalResolventStep_diagonal`,
  `nesterovStep_zero_eq_heavyBallStep`.

## Formalization Notes

In `sections/problem_setup.tex`, the unnumbered display writes
`\mathbf{C}_d` on the left-hand side of `\gamma_d \mathbf{I} + \gamma_d \sum_{k=1}^{d-1} \rho_k
\mathbf{C}_k` in place of the terminal readout `\mathbf{V}_{d+1} = \mathbf{M}_d \mathbf{V}_d =
P(\mathbf{X})`. Because `\mathbf{C}_d` is determined prior to applying `\mathbf{M}_d`, it is
independent of `\gamma_d` and `\rho_k`; `prop_basis_expansion_matrix` proves the expansion for
`threeTermMatrixOutput c d X`, and `prop_basis_expansion_lhs_notation_counterexample` exhibits a
positive-definite `2 × 2` real matrix witnessing `\mathbf{C}_d ≠ \mathbf{V}_{d+1}`.
-/

namespace Papers.arxiv_2602_09530

open Matrix Polynomial

public section

/-! ### 1. Polynomial State Components and Block-Matrix Equivalence -/

section PolyState

variable {R : Type*} [Semiring R]

/-- First polynomial state component `A_k ∈ R[X]` (accumulator polynomial) of the three-term
state recurrence. -/
noncomputable def polyStateA (c : ThreeTermCoeffs R) (k : ℕ) : R[X] :=
  (polyStateRecurrence c k).1

/-- Second polynomial state component `B_k ∈ R[X]` (one-step delay polynomial) of the three-term
state recurrence. -/
noncomputable def polyStateB (c : ThreeTermCoeffs R) (k : ℕ) : R[X] :=
  (polyStateRecurrence c k).2.1

/-- Third polynomial state component `C_k ∈ R[X]` (active polynomial state), initialized by
`C_0 = 1` and matching `(polyStateRecurrence c k).2.2` for `k ≥ 1` (`C_1 = X`). -/
noncomputable def polyStateC (c : ThreeTermCoeffs R) : ℕ → R[X]
  | 0 => 1
  | k + 1 => (polyStateRecurrence c (k + 1)).2.2

/-- Definitional unfolding of `polyStateA`. -/
theorem polyStateA_def (c : ThreeTermCoeffs R) (k : ℕ) :
    polyStateA c k = (polyStateRecurrence c k).1 := by
  rfl

/-- Definitional unfolding of `polyStateB`. -/
theorem polyStateB_def (c : ThreeTermCoeffs R) (k : ℕ) :
    polyStateB c k = (polyStateRecurrence c k).2.1 := by
  rfl

/-- Definitional unfolding of `polyStateC` for positive indices. -/
theorem polyStateC_succ_def (c : ThreeTermCoeffs R) (k : ℕ) :
    polyStateC c (k + 1) = (polyStateRecurrence c (k + 1)).2.2 := by
  rfl

@[simp]
theorem polyStateA_zero (c : ThreeTermCoeffs R) : polyStateA c 0 = 1 := by
  rw [polyStateA_def, polyStateRecurrence_zero]

@[simp]
theorem polyStateA_one (c : ThreeTermCoeffs R) : polyStateA c 1 = 1 := by
  rw [polyStateA_def, polyStateRecurrence_one]

@[simp]
theorem polyStateB_zero (c : ThreeTermCoeffs R) : polyStateB c 0 = 1 := by
  rw [polyStateB_def, polyStateRecurrence_zero]

@[simp]
theorem polyStateB_one (c : ThreeTermCoeffs R) : polyStateB c 1 = 1 := by
  rw [polyStateB_def, polyStateRecurrence_one]

@[simp]
theorem polyStateC_zero (c : ThreeTermCoeffs R) : polyStateC c 0 = 1 := by
  rfl

@[simp]
theorem polyStateC_one (c : ThreeTermCoeffs R) : polyStateC c 1 = Polynomial.X := by
  rw [polyStateC_succ_def, polyStateRecurrence_one]

/-- For `k ≥ 1`, the triple `(polyStateA c k, polyStateB c k, polyStateC c k)` coincides with
`polyStateRecurrence c k`. -/
theorem polyState_tuple_eq (c : ThreeTermCoeffs R) {k : ℕ} (hk : 1 ≤ k) :
    (polyStateA c k, polyStateB c k, polyStateC c k) = polyStateRecurrence c k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rfl

/-- Accumulator polynomial step: for `k ≥ 1`, `A_{k+1} = A_k + ρ_k C_k`. -/
theorem polyStateA_succ (c : ThreeTermCoeffs R) {k : ℕ} (hk : 1 ≤ k) :
    polyStateA c (k + 1) = polyStateA c k + Polynomial.C (c.ρ k) * polyStateC c k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [polyStateA_def, polyStateRecurrence_succ_succ, polyStateA_def, polyStateC_succ_def]

/-- Delay polynomial step: for `k ≥ 1`, `B_{k+1} = C_k`. -/
theorem polyStateB_succ (c : ThreeTermCoeffs R) {k : ℕ} (hk : 1 ≤ k) :
    polyStateB c (k + 1) = polyStateC c k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [polyStateB_def, polyStateRecurrence_succ_succ, polyStateC_succ_def]

/-- One-step delay characterization: for all `k ≥ 1`, `B_k = C_{k-1}`. -/
theorem polyStateB_eq_polyStateC_sub_one (c : ThreeTermCoeffs R) {k : ℕ} (hk : 1 ≤ k) :
    polyStateB c k = polyStateC c (k - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rcases m with _ | m
  · simp
  · simpa using polyStateB_succ c (Nat.succ_pos m)

/-- Active polynomial step: for `k ≥ 1`,
`C_{k+1} = γ_k A_k + η_k B_k + (α_k + β_k X) C_k`. -/
theorem polyStateC_succ (c : ThreeTermCoeffs R) {k : ℕ} (hk : 1 ≤ k) :
    polyStateC c (k + 1) =
      Polynomial.C (c.γ k) * polyStateA c k + Polynomial.C (c.η k) * polyStateB c k +
        (Polynomial.C (c.α k) + Polynomial.C (c.β k) * Polynomial.X) * polyStateC c k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [polyStateC_succ_def, polyStateRecurrence_succ_succ, polyStateA_def, polyStateB_def,
    polyStateC_succ_def]

/-- For `d ≥ 1`, the readout polynomial `threeTermPoly c d` equals
`γ_d A_d + η_d B_d + (α_d + β_d X) C_d`. -/
theorem threeTermPoly_eq (c : ThreeTermCoeffs R) {d : ℕ} (hd : 1 ≤ d) :
    threeTermPoly c d =
      Polynomial.C (c.γ d) * polyStateA c d + Polynomial.C (c.η d) * polyStateB c d +
        (Polynomial.C (c.α d) + Polynomial.C (c.β d) * Polynomial.X) * polyStateC c d := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
  rw [threeTermPoly_succ, polyStateA_def, polyStateB_def, polyStateC_succ_def]

/-- For `d ≥ 1`, the terminal readout polynomial `threeTermPoly c d` coincides with
`polyStateC c (d + 1)`. -/
theorem threeTermPoly_eq_polyStateC_succ (c : ThreeTermCoeffs R) {d : ℕ} (hd : 1 ≤ d) :
    threeTermPoly c d = polyStateC c (d + 1) := by
  rw [threeTermPoly_eq c hd, polyStateC_succ c hd]

end PolyState

section BlockEquivalence

private lemma fromRows_add_fromRows {m₁ m₂ n R : Type*} [Add R]
    (A₁ B₁ : Matrix m₁ n R) (A₂ B₂ : Matrix m₂ n R) :
    Matrix.fromRows A₁ A₂ + Matrix.fromRows B₁ B₂ = Matrix.fromRows (A₁ + B₁) (A₂ + B₂) := by
  ext (i | i) j <;> rfl

/-- First `n × n` block row `A_k` extracted from `blockStateIterate c X k`. -/
def blockStateA {n R : Type*} [Fintype n] [DecidableEq n] [Semiring R]
    (c : ThreeTermCoeffs R) (X : Matrix n n R) (k : ℕ) : Matrix n n R :=
  (blockStateIterate c X k).toRows₁.toRows₁

/-- Second `n × n` block row `B_k` extracted from `blockStateIterate c X k`. -/
def blockStateB {n R : Type*} [Fintype n] [DecidableEq n] [Semiring R]
    (c : ThreeTermCoeffs R) (X : Matrix n n R) (k : ℕ) : Matrix n n R :=
  (blockStateIterate c X k).toRows₁.toRows₂

/-- Third `n × n` block row `C_k` extracted from `blockStateIterate c X k` for `k ≥ 1`, with
`C_0 = 1`. -/
def blockStateC {n R : Type*} [Fintype n] [DecidableEq n] [Semiring R]
    (c : ThreeTermCoeffs R) (X : Matrix n n R) : ℕ → Matrix n n R
  | 0 => 1
  | k + 1 => (blockStateIterate c X (k + 1)).toRows₂

/-- Definitional unfolding of `blockStateA`. -/
theorem blockStateA_def {n R : Type*} [Fintype n] [DecidableEq n] [Semiring R]
    (c : ThreeTermCoeffs R) (X : Matrix n n R) (k : ℕ) :
    blockStateA c X k = (blockStateIterate c X k).toRows₁.toRows₁ := by
  rfl

/-- Definitional unfolding of `blockStateB`. -/
theorem blockStateB_def {n R : Type*} [Fintype n] [DecidableEq n] [Semiring R]
    (c : ThreeTermCoeffs R) (X : Matrix n n R) (k : ℕ) :
    blockStateB c X k = (blockStateIterate c X k).toRows₁.toRows₂ := by
  rfl

/-- Definitional unfolding of `blockStateC` for positive indices. -/
theorem blockStateC_succ_def {n R : Type*} [Fintype n] [DecidableEq n] [Semiring R]
    (c : ThreeTermCoeffs R) (X : Matrix n n R) (k : ℕ) :
    blockStateC c X (k + 1) = (blockStateIterate c X (k + 1)).toRows₂ := by
  rfl

@[simp]
theorem blockStateA_one {n R : Type*} [Fintype n] [DecidableEq n] [Semiring R]
    (c : ThreeTermCoeffs R) (X : Matrix n n R) :
    blockStateA c X 1 = 1 := by
  rw [blockStateA_def, blockStateIterate_one, initTransitionBlock_def, toRows₁_fromRows,
    toRows₁_fromRows]

@[simp]
theorem blockStateB_one {n R : Type*} [Fintype n] [DecidableEq n] [Semiring R]
    (c : ThreeTermCoeffs R) (X : Matrix n n R) :
    blockStateB c X 1 = 1 := by
  rw [blockStateB_def, blockStateIterate_one, initTransitionBlock_def, toRows₁_fromRows,
    toRows₂_fromRows]

@[simp]
theorem blockStateC_zero {n R : Type*} [Fintype n] [DecidableEq n] [Semiring R]
    (c : ThreeTermCoeffs R) (X : Matrix n n R) :
    blockStateC c X 0 = 1 := by
  rfl

@[simp]
theorem blockStateC_one {n R : Type*} [Fintype n] [DecidableEq n] [Semiring R]
    (c : ThreeTermCoeffs R) (X : Matrix n n R) :
    blockStateC c X 1 = X := by
  rw [blockStateC_succ_def, blockStateIterate_one, initTransitionBlock_def, toRows₂_fromRows]

/-- Every state `blockStateIterate c X k` (`k ≥ 1`) decomposes into the vertical stack of its
three `n × n` row blocks `blockStateA c X k`, `blockStateB c X k`, and `blockStateC c X k`. -/
theorem blockStateIterate_eq_fromRows {n R : Type*} [Fintype n] [DecidableEq n] [Semiring R]
    (c : ThreeTermCoeffs R) (X : Matrix n n R) {k : ℕ} (hk : 1 ≤ k) :
    blockStateIterate c X k =
      Matrix.fromRows (Matrix.fromRows (blockStateA c X k) (blockStateB c X k))
        (blockStateC c X k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [blockStateA_def, blockStateB_def, blockStateC_succ_def, fromRows_toRows, fromRows_toRows]

/-- Multiplying `stateTransitionBlock c k X` by `fromRows (fromRows A B) C_k` yields the stacked
three-block update with row blocks `A + ρ_k C_k`, `C_k`, and `γ_k A + η_k B + (α_k I + β_k X) C_k`.
-/
theorem stateTransitionBlock_mul_fromRows {n R : Type*} [Fintype n] [DecidableEq n] [Semiring R]
    (c : ThreeTermCoeffs R) (k : ℕ) (X A B Ck : Matrix n n R) :
    stateTransitionBlock c k X * Matrix.fromRows (Matrix.fromRows A B) Ck =
      Matrix.fromRows
        (Matrix.fromRows (A + c.ρ k • Ck) Ck)
        (c.γ k • A + c.η k • B + (c.α k • (1 : Matrix n n R) + c.β k • X) * Ck) := by
  rw [stateTransitionBlock_def, Matrix.fromBlocks3_def, Matrix.fromBlocks_mul_fromRows,
    Matrix.fromBlocks_mul_fromRows, Matrix.fromRows_mul, Matrix.fromCols_mul_fromRows]
  simp only [Matrix.one_mul, Matrix.zero_mul, Matrix.smul_mul, add_zero, zero_add,
    fromRows_add_fromRows]

/-- Multiplying `readoutTransitionBlock c d X` by `fromRows (fromRows A B) C_d` extracts the linear
combination `γ_d A + η_d B + (α_d I + β_d X) C_d`. -/
theorem readoutTransitionBlock_mul_fromRows {n R : Type*} [Fintype n] [DecidableEq n] [Semiring R]
    (c : ThreeTermCoeffs R) (d : ℕ) (X A B Cd : Matrix n n R) :
    readoutTransitionBlock c d X * Matrix.fromRows (Matrix.fromRows A B) Cd =
      c.γ d • A + c.η d • B + (c.α d • (1 : Matrix n n R) + c.β d • X) * Cd := by
  rw [readoutTransitionBlock_def, Matrix.fromCols_mul_fromRows, Matrix.fromCols_mul_fromRows]
  simp only [Matrix.smul_mul, Matrix.one_mul]

/-- Exact matrix-free vector-state equivalence: for every `z : n → R` and step `k : ℕ`,
`blockVecIterate c X z k = blockStateIterate c X k *ᵥ z`. -/
theorem blockVecIterate_eq_mulVec {n R : Type*} [Fintype n] [DecidableEq n] [Semiring R]
    (c : ThreeTermCoeffs R) (X : Matrix n n R) (z : n → R) (k : ℕ) :
    blockVecIterate c X z k = blockStateIterate c X k *ᵥ z := by
  match k with
  | 0 => rfl
  | 1 => rfl
  | k' + 2 =>
    rw [blockVecIterate_succ_succ, blockStateIterate_succ_succ,
      blockVecIterate_eq_mulVec c X z (k' + 1), Matrix.mulVec_mulVec]

/-- Exact matrix-free readout equivalence: for every `z : n → R` and horizon `d : ℕ`,
`blockVecReadout c d X z = threeTermMatrixOutput c d X *ᵥ z`. -/
theorem blockVecReadout_eq_mulVec {n R : Type*} [Fintype n] [DecidableEq n] [Semiring R]
    (c : ThreeTermCoeffs R) (d : ℕ) (X : Matrix n n R) (z : n → R) :
    blockVecReadout c d X z = threeTermMatrixOutput c d X *ᵥ z := by
  cases d with
  | zero => simp
  | succ d' =>
    rw [blockVecReadout_succ, threeTermMatrixOutput_succ, blockVecIterate_eq_mulVec,
      Matrix.mulVec_mulVec]

private lemma aeval_C_mul_matrix {n R : Type*} [Fintype n] [DecidableEq n] [CommSemiring R]
    (X : Matrix n n R) (r : R) (p : R[X]) :
    aeval X (Polynomial.C r * p) = r • aeval X p := by
  rw [map_mul, aeval_C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]

/-- The initial block state `initTransitionBlock X` agrees unconditionally with the stacked
polynomial evaluation `fromRows (fromRows (A_1(X)) (B_1(X))) (C_1(X))` for every square matrix `X`.
-/
theorem initTransitionBlock_eq_fromRows_aeval {n R : Type*} [Fintype n] [DecidableEq n]
    [CommSemiring R] (c : ThreeTermCoeffs R) (X : Matrix n n R) :
    initTransitionBlock X =
      Matrix.fromRows
        (Matrix.fromRows (aeval X (polyStateA c 1)) (aeval X (polyStateB c 1)))
        (aeval X (polyStateC c 1)) := by
  rw [initTransitionBlock_def, polyStateA_one, polyStateB_one, polyStateC_one, map_one, aeval_X]

/-- For every square matrix `X`, the block state `blockStateIterate c X k` (`k ≥ 1`) equals
`fromRows (fromRows (A_k(X)) (B_k(X))) (C_k(X))` where `(A_k, B_k, C_k)` is the scalar polynomial
recurrence. -/
theorem blockStateIterate_eq_fromRows_aeval {n R : Type*} [Fintype n] [DecidableEq n]
    [CommSemiring R] (c : ThreeTermCoeffs R) (X : Matrix n n R) {k : ℕ} (hk : 1 ≤ k) :
    blockStateIterate c X k =
      Matrix.fromRows
        (Matrix.fromRows (aeval X (polyStateA c k)) (aeval X (polyStateB c k)))
        (aeval X (polyStateC c k)) := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [blockStateIterate_one]
    exact initTransitionBlock_eq_fromRows_aeval c X
  | succ k hk ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [blockStateIterate_succ_succ, ih, stateTransitionBlock_mul_fromRows,
      polyStateA_succ c (Nat.succ_pos m), polyStateB_succ c (Nat.succ_pos m),
      polyStateC_succ c (Nat.succ_pos m)]
    simp only [map_add, map_mul, aeval_C, aeval_X,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]

/-- For every square matrix `X`, `blockStateA c X k = aeval X (polyStateA c k)` for `k ≥ 1`. -/
theorem blockStateA_eq_aeval {n R : Type*} [Fintype n] [DecidableEq n] [CommSemiring R]
    (c : ThreeTermCoeffs R) (X : Matrix n n R) {k : ℕ} (hk : 1 ≤ k) :
    blockStateA c X k = aeval X (polyStateA c k) := by
  rw [blockStateA_def, blockStateIterate_eq_fromRows_aeval c X hk, toRows₁_fromRows,
    toRows₁_fromRows]

/-- For every square matrix `X`, `blockStateB c X k = aeval X (polyStateB c k)` for `k ≥ 1`. -/
theorem blockStateB_eq_aeval {n R : Type*} [Fintype n] [DecidableEq n] [CommSemiring R]
    (c : ThreeTermCoeffs R) (X : Matrix n n R) {k : ℕ} (hk : 1 ≤ k) :
    blockStateB c X k = aeval X (polyStateB c k) := by
  rw [blockStateB_def, blockStateIterate_eq_fromRows_aeval c X hk, toRows₁_fromRows,
    toRows₂_fromRows]

/-- For every square matrix `X`, `blockStateC c X k = aeval X (polyStateC c k)` for all `k : ℕ`. -/
theorem blockStateC_eq_aeval {n R : Type*} [Fintype n] [DecidableEq n] [CommSemiring R]
    (c : ThreeTermCoeffs R) (X : Matrix n n R) (k : ℕ) :
    blockStateC c X k = aeval X (polyStateC c k) := by
  cases k with
  | zero => simp
  | succ m =>
    rw [blockStateC_succ_def, blockStateIterate_eq_fromRows_aeval c X (Nat.succ_pos m),
      toRows₂_fromRows]

private lemma isSymm_pow {n R : Type*} [Fintype n] [DecidableEq n] [CommSemiring R]
    {X : Matrix n n R} (hX : X.IsSymm) : ∀ m : ℕ, (X ^ m).IsSymm
  | 0 => by simp [Matrix.IsSymm]
  | m + 1 => by
    rw [Matrix.IsSymm, pow_succ, Matrix.transpose_mul, hX.eq, (isSymm_pow hX m).eq, ← pow_succ',
      ← pow_succ]

private lemma isSymm_aeval {n R : Type*} [Fintype n] [DecidableEq n] [CommSemiring R]
    {X : Matrix n n R} (hX : X.IsSymm) (p : R[X]) : (aeval X p).IsSymm := by
  refine Polynomial.induction_on' p (fun q₁ q₂ hq₁ hq₂ ↦ ?_) (fun m r ↦ ?_)
  · rw [map_add, Matrix.IsSymm, Matrix.transpose_add, hq₁.eq, hq₂.eq]
  · rw [← Polynomial.C_mul_X_pow_eq_monomial, aeval_C_mul_matrix, map_pow, aeval_X,
      Matrix.IsSymm, Matrix.transpose_smul, (isSymm_pow hX m).eq]

/-- When `X` is symmetric (`X.IsSymm`), each polynomial block `A_k(X)`, `B_k(X)`, `C_k(X)` is
symmetric, so the matrix transpose of the horizontal block row `[A_k, B_k, C_k]` equals
`blockStateIterate c X k` for `k ≥ 1`. -/
theorem fromCols_blockState_transpose_eq_blockStateIterate_of_isSymm {n R : Type*} [Fintype n]
    [DecidableEq n] [CommSemiring R] (c : ThreeTermCoeffs R) {X : Matrix n n R} (hX : X.IsSymm)
    {k : ℕ} (hk : 1 ≤ k) :
    (Matrix.fromCols (Matrix.fromCols (blockStateA c X k) (blockStateB c X k))
        (blockStateC c X k))ᵀ =
      blockStateIterate c X k := by
  have hAt : (blockStateA c X k)ᵀ = blockStateA c X k := by
    rw [blockStateA_eq_aeval c X hk]
    exact isSymm_aeval hX (polyStateA c k)
  have hBt : (blockStateB c X k)ᵀ = blockStateB c X k := by
    rw [blockStateB_eq_aeval c X hk]
    exact isSymm_aeval hX (polyStateB c k)
  have hCt : (blockStateC c X k)ᵀ = blockStateC c X k := by
    rw [blockStateC_eq_aeval c X k]
    exact isSymm_aeval hX (polyStateC c k)
  have htr :
      (Matrix.fromCols (Matrix.fromCols (blockStateA c X k) (blockStateB c X k))
          (blockStateC c X k))ᵀ =
        Matrix.fromRows (Matrix.fromRows (blockStateA c X k)ᵀ (blockStateB c X k)ᵀ)
          (blockStateC c X k)ᵀ := by
    ext ((i | i) | i) j <;> rfl
  rw [htr, hAt, hBt, hCt, ← blockStateIterate_eq_fromRows c X hk]

/-- For every square matrix `X` and horizon `d : ℕ`, the terminal block-matrix readout
`threeTermMatrixOutput c d X` equals `aeval X (threeTermPoly c d)`. -/
theorem threeTermMatrixOutput_eq_aeval {n R : Type*} [Fintype n] [DecidableEq n] [CommSemiring R]
    (c : ThreeTermCoeffs R) (d : ℕ) (X : Matrix n n R) :
    threeTermMatrixOutput c d X = aeval X (threeTermPoly c d) := by
  cases d with
  | zero => simp
  | succ d' =>
    rw [threeTermMatrixOutput_succ, blockStateIterate_eq_fromRows_aeval c X (Nat.succ_pos d'),
      readoutTransitionBlock_mul_fromRows, threeTermPoly_eq c (Nat.succ_pos d')]
    simp only [map_add, map_mul, aeval_C, aeval_X,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]

/-- Matrix-free vector readout on any square matrix `X` computes the polynomial action
`aeval X (threeTermPoly c d) *ᵥ z` without forming `P(X)`. -/
theorem blockVecReadout_eq_aeval_mulVec {n R : Type*} [Fintype n] [DecidableEq n] [CommSemiring R]
    (c : ThreeTermCoeffs R) (d : ℕ) (X : Matrix n n R) (z : n → R) :
    blockVecReadout c d X z = aeval X (threeTermPoly c d) *ᵥ z := by
  rw [blockVecReadout_eq_mulVec, threeTermMatrixOutput_eq_aeval c d X]

end BlockEquivalence

/-! ### 2. Affine Three-Term Polynomial Recurrence -/

section AffineThreeTerm

/-- When `ρ_j = 0` for all `1 ≤ j < k`, the accumulator polynomial `polyStateA c k` equals `1`. -/
theorem polyStateA_eq_one_of_rho_eq_zero {R : Type*} [Semiring R] (c : ThreeTermCoeffs R)
    {k : ℕ} (hρ : ∀ j, 1 ≤ j → j < k → c.ρ j = 0) :
    polyStateA c k = 1 := by
  cases k with
  | zero => exact polyStateA_zero c
  | succ m =>
    induction m with
    | zero => exact polyStateA_one c
    | succ m ih =>
      have hm_pos : 1 ≤ m + 1 := Nat.succ_pos m
      rw [polyStateA_succ c hm_pos,
        ih (fun j hj1 hjm ↦ hρ j hj1 (Nat.lt_succ_of_lt hjm)),
        hρ (m + 1) hm_pos (Nat.lt_succ_self (m + 1)), map_zero, zero_mul, add_zero]

/-- Affine three-term polynomial recurrence: if `ρ_k = 0` for all `1 ≤ k ≤ d`, then `C_0 = 1`,
`C_1 = X`, every step `1 ≤ k ≤ d` satisfies
`C_{k+1} = γ_k + η_k C_{k-1} + α_k C_k + β_k X C_k`, and for `d ≥ 1` the terminal polynomial
`threeTermPoly c d` satisfies the same formula at `k = d`. -/
theorem prop_affine_three_term {R : Type*} [Semiring R] (c : ThreeTermCoeffs R) {d : ℕ}
    (hρ : ∀ k, 1 ≤ k → k ≤ d → c.ρ k = 0) :
    polyStateC c 0 = 1 ∧
      polyStateC c 1 = Polynomial.X ∧
      (∀ k, 1 ≤ k → k ≤ d →
        polyStateC c (k + 1) =
          Polynomial.C (c.γ k) + Polynomial.C (c.η k) * polyStateC c (k - 1) +
            Polynomial.C (c.α k) * polyStateC c k +
            Polynomial.C (c.β k) * Polynomial.X * polyStateC c k) ∧
      (1 ≤ d →
        threeTermPoly c d =
          Polynomial.C (c.γ d) + Polynomial.C (c.η d) * polyStateC c (d - 1) +
            Polynomial.C (c.α d) * polyStateC c d +
            Polynomial.C (c.β d) * Polynomial.X * polyStateC c d) := by
  have hstep : ∀ k, 1 ≤ k → k ≤ d →
      polyStateC c (k + 1) =
        Polynomial.C (c.γ k) + Polynomial.C (c.η k) * polyStateC c (k - 1) +
          Polynomial.C (c.α k) * polyStateC c k +
          Polynomial.C (c.β k) * Polynomial.X * polyStateC c k := by
    intro k hk1 hkd
    have hA : polyStateA c k = 1 :=
      polyStateA_eq_one_of_rho_eq_zero c (fun j hj1 hjk ↦ hρ j hj1 (hjk.le.trans hkd))
    rw [polyStateC_succ c hk1, hA, mul_one, polyStateB_eq_polyStateC_sub_one c hk1, add_mul,
      ← add_assoc]
  refine ⟨polyStateC_zero c, polyStateC_one c, hstep, fun hd ↦ ?_⟩
  rw [threeTermPoly_eq_polyStateC_succ c hd]
  exact hstep d hd le_rfl

/-- Matrix-level affine three-term recurrence: if `ρ_k = 0` for `1 ≤ k ≤ d`, then the active block
`C_k = blockStateC c X k` satisfies `C_0 = 1`, `C_1 = X`, and
`C_{k+1} = γ_k • 1 + η_k • C_{k-1} + α_k • C_k + β_k • (X * C_k)` for `1 ≤ k ≤ d`, with terminal
output `threeTermMatrixOutput c d X = C_{d+1}` when `d ≥ 1`. -/
theorem prop_affine_three_term_matrix {n R : Type*} [Fintype n] [DecidableEq n] [CommSemiring R]
    (c : ThreeTermCoeffs R) {d : ℕ} (X : Matrix n n R)
    (hρ : ∀ k, 1 ≤ k → k ≤ d → c.ρ k = 0) :
    blockStateC c X 0 = 1 ∧
      blockStateC c X 1 = X ∧
      (∀ k, 1 ≤ k → k ≤ d →
        blockStateC c X (k + 1) =
          c.γ k • (1 : Matrix n n R) + c.η k • blockStateC c X (k - 1) +
            c.α k • blockStateC c X k + c.β k • (X * blockStateC c X k)) ∧
      (1 ≤ d →
        threeTermMatrixOutput c d X =
          c.γ d • (1 : Matrix n n R) + c.η d • blockStateC c X (d - 1) +
            c.α d • blockStateC c X d + c.β d • (X * blockStateC c X d)) := by
  obtain ⟨_, _, hpoly, -⟩ := prop_affine_three_term c hρ
  have hmat : ∀ k, 1 ≤ k → k ≤ d →
      blockStateC c X (k + 1) =
        c.γ k • (1 : Matrix n n R) + c.η k • blockStateC c X (k - 1) +
          c.α k • blockStateC c X k + c.β k • (X * blockStateC c X k) := by
    intro k hk1 hkd
    simp only [blockStateC_eq_aeval c X, hpoly k hk1 hkd, map_add, map_mul,
      aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one, mul_assoc, smul_mul_assoc, one_mul]
  refine ⟨blockStateC_zero c X, blockStateC_one c X, hmat, fun hd ↦ ?_⟩
  rw [threeTermMatrixOutput_eq_aeval c d X, threeTermPoly_eq_polyStateC_succ c hd,
    ← blockStateC_eq_aeval c X (d + 1)]
  exact hmat d hd le_rfl

/-- Under the Chebyshev specialization `(ρ_j, γ_j, η_j, α_j, β_j) = (0, 0, -1, 0, 2)` for
`1 ≤ j < k`, the active polynomial `polyStateC c k` equals the `k`-th Chebyshev polynomial of the
first kind `Polynomial.Chebyshev.T R k`. -/
theorem polyStateC_chebyshev {R : Type*} [CommRing R] (c : ThreeTermCoeffs R) {k : ℕ}
    (hc : ∀ j, 1 ≤ j → j < k →
      c.ρ j = 0 ∧ c.γ j = 0 ∧ c.η j = -1 ∧ c.α j = 0 ∧ c.β j = 2) :
    polyStateC c k = Polynomial.Chebyshev.T R k := by
  match k with
  | 0 => simp
  | 1 => simp
  | m + 2 =>
    have hm_pos : 1 ≤ m + 1 := Nat.succ_pos m
    have hrec :=
      (prop_affine_three_term c (d := m + 1)
        (fun j hj1 hjm ↦ (hc j hj1 (Nat.lt_succ_of_le hjm)).1)).2.2.1
        (m + 1) hm_pos le_rfl
    obtain ⟨_, hγ, hη, hα, hβ⟩ := hc (m + 1) hm_pos (Nat.lt_succ_self (m + 1))
    have ihm : polyStateC c m = Polynomial.Chebyshev.T R m :=
      polyStateC_chebyshev c (fun j hj1 hjm ↦ hc j hj1 (by omega))
    have ihm1 : polyStateC c (m + 1) = Polynomial.Chebyshev.T R (m + 1) :=
      polyStateC_chebyshev c (fun j hj1 hjm ↦ hc j hj1 (Nat.lt_succ_of_lt hjm))
    rw [hrec, Nat.add_sub_cancel, hγ, hη, hα, hβ, ihm, ihm1]
    push_cast
    rw [Polynomial.Chebyshev.T_add_two]
    simp only [map_zero, map_neg, map_one, map_ofNat]
    ring

/-- Under the Chebyshev specialization `(ρ_k, γ_k, η_k, α_k, β_k) = (0, 0, -1, 0, 2)` for
`1 ≤ k ≤ d` (`1 ≤ d`), the terminal polynomial `threeTermPoly c d` equals the `(d + 1)`-st
Chebyshev polynomial of the first kind `Polynomial.Chebyshev.T R (d + 1)`. -/
theorem threeTermPoly_chebyshev {R : Type*} [CommRing R] (c : ThreeTermCoeffs R) {d : ℕ}
    (hd : 1 ≤ d)
    (hc : ∀ k, 1 ≤ k → k ≤ d →
      c.ρ k = 0 ∧ c.γ k = 0 ∧ c.η k = -1 ∧ c.α k = 0 ∧ c.β k = 2) :
    threeTermPoly c d = Polynomial.Chebyshev.T R (d + 1) := by
  rw [threeTermPoly_eq_polyStateC_succ c hd]
  exact_mod_cast polyStateC_chebyshev c (k := d + 1)
    (fun j hj1 hjd ↦ hc j hj1 (Nat.lt_succ_iff.mp hjd))

end AffineThreeTerm

/-! ### 3. Expansion in a Learned Three-Term Basis and Source Notation Witness -/

section BasisExpansion

private lemma Ico_one_succ_insert {d : ℕ} (hd : 1 ≤ d) :
    Finset.Ico 1 (d + 1) = insert d (Finset.Ico 1 d) := by
  ext k
  simp only [Finset.mem_Ico, Finset.mem_insert]
  omega

/-- Accumulator expansion identity: for `d ≥ 1`,
`polyStateA c d = 1 + ∑_{k=1}^{d-1} ρ_k C_k`. -/
theorem polyStateA_eq_one_add_sum {R : Type*} [Semiring R] (c : ThreeTermCoeffs R)
    {d : ℕ} (hd : 1 ≤ d) :
    polyStateA c d = 1 + ∑ k ∈ Finset.Ico 1 d, Polynomial.C (c.ρ k) * polyStateC c k := by
  induction d, hd using Nat.le_induction with
  | base => simp
  | succ d hd ih =>
    rw [polyStateA_succ c hd, ih, Ico_one_succ_insert hd,
      Finset.sum_insert (by simp), add_comm (Polynomial.C (c.ρ d) * polyStateC c d), add_assoc]

/-- Expansion in a learned three-term basis (polynomial form): when `γ_k = 0` for `1 ≤ k < d`
and `η_d = α_d = β_d = 0` (`d ≥ 1`), `polyStateC` satisfies the homogeneous three-term recurrence
for `1 ≤ k < d` and `threeTermPoly c d = γ_d + γ_d ∑_{k=1}^{d-1} ρ_k C_k`. -/
theorem prop_basis_expansion {R : Type*} [Semiring R] (c : ThreeTermCoeffs R)
    {d : ℕ} (hd : 1 ≤ d) (hγ : ∀ k, 1 ≤ k → k < d → c.γ k = 0)
    (hη : c.η d = 0) (hα : c.α d = 0) (hβ : c.β d = 0) :
    polyStateC c 0 = 1 ∧
      polyStateC c 1 = Polynomial.X ∧
      (∀ k, 1 ≤ k → k < d →
        polyStateC c (k + 1) =
          Polynomial.C (c.η k) * polyStateC c (k - 1) +
            Polynomial.C (c.α k) * polyStateC c k +
            Polynomial.C (c.β k) * Polynomial.X * polyStateC c k) ∧
      threeTermPoly c d =
        Polynomial.C (c.γ d) +
          Polynomial.C (c.γ d) * ∑ k ∈ Finset.Ico 1 d, Polynomial.C (c.ρ k) * polyStateC c k := by
  refine ⟨polyStateC_zero c, polyStateC_one c, ?_, ?_⟩
  · intro k hk1 hkd
    rw [polyStateC_succ c hk1, hγ k hk1 hkd, map_zero, zero_mul, zero_add,
      polyStateB_eq_polyStateC_sub_one c hk1, add_mul, ← add_assoc]
  · rw [threeTermPoly_eq c hd, hη, hα, hβ]
    simp only [map_zero, zero_mul, add_zero, polyStateA_eq_one_add_sum c hd,
      mul_add, mul_one]

/-- Expansion in a learned three-term basis (matrix form): when `γ_k = 0` for `1 ≤ k < d` and
`η_d = α_d = β_d = 0` (`d ≥ 1`), the state blocks `C_k = blockStateC c X k` satisfy `C_0 = 1`,
`C_1 = X`, and the homogeneous three-term recurrence for `1 ≤ k < d`, while the terminal output
equals `γ_d • 1 + γ_d • ∑_{k=1}^{d-1} ρ_k • C_k`. -/
theorem prop_basis_expansion_matrix {n R : Type*} [Fintype n] [DecidableEq n] [CommSemiring R]
    (c : ThreeTermCoeffs R) {d : ℕ} (hd : 1 ≤ d) (X : Matrix n n R)
    (hγ : ∀ k, 1 ≤ k → k < d → c.γ k = 0)
    (hη : c.η d = 0) (hα : c.α d = 0) (hβ : c.β d = 0) :
    blockStateC c X 0 = 1 ∧
      blockStateC c X 1 = X ∧
      (∀ k, 1 ≤ k → k < d →
        blockStateC c X (k + 1) =
          c.η k • blockStateC c X (k - 1) +
            c.α k • blockStateC c X k +
            c.β k • (X * blockStateC c X k)) ∧
      threeTermMatrixOutput c d X =
        c.γ d • (1 : Matrix n n R) +
          c.γ d • ∑ k ∈ Finset.Ico 1 d, c.ρ k • blockStateC c X k := by
  obtain ⟨_, _, hrec, hout⟩ := prop_basis_expansion c hd hγ hη hα hβ
  refine ⟨blockStateC_zero c X, blockStateC_one c X, ?_, ?_⟩
  · intro k hk1 hkd
    simp only [blockStateC_eq_aeval c X, hrec k hk1 hkd, map_add, map_mul, aeval_C, aeval_X,
      Algebra.algebraMap_eq_smul_one, mul_assoc, smul_mul_assoc, one_mul]
  · rw [threeTermMatrixOutput_eq_aeval c d X, hout, map_add, aeval_C_mul_matrix, aeval_C,
      Algebra.algebraMap_eq_smul_one, map_sum]
    simp only [aeval_C_mul_matrix, blockStateC_eq_aeval c X]

/-- Positive-definite `2 × 2` real witness (`d = 2`, `X = diag(1, 2)`) satisfying all hypotheses
of the basis-expansion specialization and demonstrating that the terminal output
`threeTermMatrixOutput c 2 X` equals `γ_2 I + γ_2 ∑_{k=1}^1 ρ_k C_k(X)` whereas the state block
`blockStateC c X 2 = aeval X (polyStateC c 2)` does not. -/
theorem prop_basis_expansion_lhs_notation_counterexample :
    ∃ (X : Matrix (Fin 2) (Fin 2) ℝ) (c : ThreeTermCoeffs ℝ),
      X.PosDef ∧ X.IsSymm ∧ X.IsDiagonalizable ∧
      (∀ k, 1 ≤ k → k < 2 → c.γ k = 0) ∧ c.η 2 = 0 ∧ c.α 2 = 0 ∧ c.β 2 = 0 ∧
      blockStateC c X 2 ≠
        c.γ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
          c.γ 2 • ∑ k ∈ Finset.Ico 1 2, c.ρ k • blockStateC c X k ∧
      aeval X (polyStateC c 2) ≠
        c.γ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
          c.γ 2 • ∑ k ∈ Finset.Ico 1 2, c.ρ k • aeval X (polyStateC c k) ∧
      threeTermMatrixOutput c 2 X =
        c.γ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
          c.γ 2 • ∑ k ∈ Finset.Ico 1 2, c.ρ k • blockStateC c X k := by
  let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
  let c : ThreeTermCoeffs ℝ :=
    { ρ := fun _ ↦ 1
      γ := fun k ↦ if k = 2 then 1 else 0
      η := fun _ ↦ 0
      α := fun _ ↦ 0
      β := fun k ↦ if k = 1 then 1 else 0 }
  have hpos : X.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hsymm : X.IsSymm := Matrix.diagonal_transpose ![1, 2]
  have hγ : ∀ k, 1 ≤ k → k < 2 → c.γ k = 0 := by
    intro k hk1 hk2
    have hk : k = 1 := by omega
    simp [c, hk]
  have hout :=
    (prop_basis_expansion_matrix c (by decide : 1 ≤ 2) X hγ rfl rfl (by simp [c])).2.2.2
  have hne :
      aeval X (polyStateC c 2) ≠
        c.γ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
          c.γ 2 • ∑ k ∈ Finset.Ico 1 2, c.ρ k • aeval X (polyStateC c k) := by
    intro hEq
    have h00 := congr_fun₂ hEq 0 0
    have hIco : Finset.Ico 1 2 = {1} := by decide
    rw [polyStateC_succ c (by decide : 1 ≤ 1), polyStateA_one, polyStateB_one, polyStateC_one,
      hIco, Finset.sum_singleton, polyStateC_one] at h00
    simp [X, c] at h00
  have hne_block :
      blockStateC c X 2 ≠
        c.γ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
          c.γ 2 • ∑ k ∈ Finset.Ico 1 2, c.ρ k • blockStateC c X k := by
    intro hEq
    apply hne
    simpa only [blockStateC_eq_aeval c X] using hEq
  exact ⟨X, c, hpos, hsymm, Matrix.isDiagonalizable_diagonal _, hγ, rfl, rfl, by simp [c],
    hne_block, hne, hout⟩

end BasisExpansion

/-! ### 4. Polynomial Degree Bounds and Leading Coefficients -/

section DegreeAndLeadingCoeff

private lemma polyState_natDegree_bounds {R : Type*} [Semiring R] (c : ThreeTermCoeffs R) :
    ∀ k : ℕ,
      (polyStateA c k).natDegree ≤ k - 1 ∧
      (polyStateB c k).natDegree ≤ k - 1 ∧
      (polyStateC c k).natDegree ≤ k
  | 0 => by simp
  | 1 => by simp [Polynomial.natDegree_X_le]
  | m + 2 => by
    obtain ⟨hA, hB, hC⟩ := polyState_natDegree_bounds c (m + 1)
    have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
    refine ⟨?_, ?_, ?_⟩
    · rw [polyStateA_succ c hm1]
      exact (Polynomial.natDegree_add_le _ _).trans
        (max_le (hA.trans (by omega)) (Polynomial.natDegree_C_mul_le _ _ |>.trans hC))
    · rw [polyStateB_succ c hm1]
      exact hC
    · rw [polyStateC_succ c hm1, add_mul, mul_assoc]
      have h1 : (Polynomial.C (c.γ (m + 1)) * polyStateA c (m + 1)).natDegree ≤ m + 2 :=
        (Polynomial.natDegree_C_mul_le _ _).trans (hA.trans (by omega))
      have h2 : (Polynomial.C (c.η (m + 1)) * polyStateB c (m + 1)).natDegree ≤ m + 2 :=
        (Polynomial.natDegree_C_mul_le _ _).trans (hB.trans (by omega))
      have h3 : (Polynomial.C (c.α (m + 1)) * polyStateC c (m + 1)).natDegree ≤ m + 2 :=
        (Polynomial.natDegree_C_mul_le _ _).trans (hC.trans (by omega))
      have h4 :
          (Polynomial.C (c.β (m + 1)) * (Polynomial.X * polyStateC c (m + 1))).natDegree ≤ m + 2 :=
        (Polynomial.natDegree_C_mul_le _ _).trans
          ((Polynomial.natDegree_mul_le.trans
            (Nat.add_le_add Polynomial.natDegree_X_le hC)).trans (by omega))
      exact (Polynomial.natDegree_add_le _ _).trans
        (max_le ((Polynomial.natDegree_add_le _ _).trans (max_le h1 h2))
          ((Polynomial.natDegree_add_le _ _).trans (max_le h3 h4)))

/-- For every `k : ℕ`, `(polyStateA c k).natDegree ≤ k - 1`. -/
theorem natDegree_polyStateA_le {R : Type*} [Semiring R] (c : ThreeTermCoeffs R) (k : ℕ) :
    (polyStateA c k).natDegree ≤ k - 1 :=
  (polyState_natDegree_bounds c k).1

/-- For every `k : ℕ`, `(polyStateB c k).natDegree ≤ k - 1`. -/
theorem natDegree_polyStateB_le {R : Type*} [Semiring R] (c : ThreeTermCoeffs R) (k : ℕ) :
    (polyStateB c k).natDegree ≤ k - 1 :=
  (polyState_natDegree_bounds c k).2.1

/-- For every `k : ℕ`, `(polyStateC c k).natDegree ≤ k`. -/
theorem natDegree_polyStateC_le {R : Type*} [Semiring R] (c : ThreeTermCoeffs R) (k : ℕ) :
    (polyStateC c k).natDegree ≤ k :=
  (polyState_natDegree_bounds c k).2.2

/-- For every `d : ℕ`, `(threeTermPoly c d).natDegree ≤ d + 1`. -/
theorem natDegree_threeTermPoly_le {R : Type*} [Semiring R] (c : ThreeTermCoeffs R) (d : ℕ) :
    (threeTermPoly c d).natDegree ≤ d + 1 := by
  cases d with
  | zero => simp
  | succ m =>
    rw [threeTermPoly_eq_polyStateC_succ c (Nat.succ_pos m)]
    exact natDegree_polyStateC_le c (m + 2)

/-- When the terminal readout satisfies `c.β d = 0`, `(threeTermPoly c d).natDegree ≤ d`. -/
theorem natDegree_threeTermPoly_le_of_beta_eq_zero {R : Type*} [Semiring R]
    (c : ThreeTermCoeffs R) (d : ℕ) (hβ : c.β d = 0) :
    (threeTermPoly c d).natDegree ≤ d := by
  cases d with
  | zero => simp
  | succ m =>
    rw [threeTermPoly_eq c (Nat.succ_pos m), hβ, map_zero, zero_mul, add_zero]
    have h1 : (Polynomial.C (c.γ (m + 1)) * polyStateA c (m + 1)).natDegree ≤ m + 1 :=
      (Polynomial.natDegree_C_mul_le _ _).trans
        ((natDegree_polyStateA_le c (m + 1)).trans (by omega))
    have h2 : (Polynomial.C (c.η (m + 1)) * polyStateB c (m + 1)).natDegree ≤ m + 1 :=
      (Polynomial.natDegree_C_mul_le _ _).trans
        ((natDegree_polyStateB_le c (m + 1)).trans (by omega))
    have h3 : (Polynomial.C (c.α (m + 1)) * polyStateC c (m + 1)).natDegree ≤ m + 1 :=
      (Polynomial.natDegree_C_mul_le _ _).trans (natDegree_polyStateC_le c (m + 1))
    exact (Polynomial.natDegree_add_le _ _).trans
      (max_le ((Polynomial.natDegree_add_le _ _).trans (max_le h1 h2)) h3)

private lemma Ico_succ_eq_Icc (a b : ℕ) : Finset.Ico a (b + 1) = Finset.Icc a b := by
  ext x
  simp only [Finset.mem_Ico, Finset.mem_Icc]
  omega

/-- For `k ≥ 1`, the degree-`k` coefficient of `polyStateC c k` equals `∏_{j=1}^{k-1} β_j`. -/
theorem coeff_polyStateC_self {R : Type*} [CommSemiring R] (c : ThreeTermCoeffs R)
    {k : ℕ} (hk : 1 ≤ k) :
    (polyStateC c k).coeff k = ∏ j ∈ Finset.Ico 1 k, c.β j := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [polyStateC_succ c hk, add_mul, mul_assoc]
    have hA0 : (Polynomial.C (c.γ k) * polyStateA c k).coeff (k + 1) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt
        ((Polynomial.natDegree_C_mul_le _ _).trans_lt
          ((natDegree_polyStateA_le c k).trans_lt (by omega)))
    have hB0 : (Polynomial.C (c.η k) * polyStateB c k).coeff (k + 1) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt
        ((Polynomial.natDegree_C_mul_le _ _).trans_lt
          ((natDegree_polyStateB_le c k).trans_lt (by omega)))
    have hC0 : (Polynomial.C (c.α k) * polyStateC c k).coeff (k + 1) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt
        ((Polynomial.natDegree_C_mul_le _ _).trans_lt
          ((natDegree_polyStateC_le c k).trans_lt (by omega)))
    rw [Polynomial.coeff_add, Polynomial.coeff_add, hA0, hB0, add_zero, zero_add,
      Polynomial.coeff_add, hC0, zero_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul, ih,
      Ico_one_succ_insert hk, Finset.prod_insert (by simp)]

/-- For `d ≥ 1`, the degree-`(d + 1)` coefficient of `threeTermPoly c d` equals
`∏_{j=1}^d β_j`. -/
theorem coeff_threeTermPoly_succ {R : Type*} [CommSemiring R] (c : ThreeTermCoeffs R)
    {d : ℕ} (hd : 1 ≤ d) :
    (threeTermPoly c d).coeff (d + 1) = ∏ j ∈ Finset.Icc 1 d, c.β j := by
  rw [threeTermPoly_eq_polyStateC_succ c hd, coeff_polyStateC_self c (by omega : 1 ≤ d + 1),
    Ico_succ_eq_Icc]

/-- When `∏_{j=1}^d β_j ≠ 0` (`d ≥ 1`), `threeTermPoly c d` has exact degree `d + 1`. -/
theorem natDegree_threeTermPoly_eq {R : Type*} [CommSemiring R] (c : ThreeTermCoeffs R)
    {d : ℕ} (hd : 1 ≤ d) (hβ : ∏ j ∈ Finset.Icc 1 d, c.β j ≠ 0) :
    (threeTermPoly c d).natDegree = d + 1 := by
  refine le_antisymm (natDegree_threeTermPoly_le c d) (Polynomial.le_natDegree_of_ne_zero ?_)
  rwa [coeff_threeTermPoly_succ c hd]

/-- When `∏_{j=1}^d β_j ≠ 0` (`d ≥ 1`), the leading coefficient of `threeTermPoly c d` equals
`∏_{j=1}^d β_j`. -/
theorem leadingCoeff_threeTermPoly {R : Type*} [CommSemiring R] (c : ThreeTermCoeffs R)
    {d : ℕ} (hd : 1 ≤ d) (hβ : ∏ j ∈ Finset.Icc 1 d, c.β j ≠ 0) :
    (threeTermPoly c d).leadingCoeff = ∏ j ∈ Finset.Icc 1 d, c.β j := by
  rw [Polynomial.leadingCoeff, natDegree_threeTermPoly_eq c hd hβ, coeff_threeTermPoly_succ c hd]

/-- Over a nontrivial domain (or commutative ring without zero divisors), if `β_j ≠ 0` for all
`1 ≤ j ≤ d` (`d ≥ 1`), then `threeTermPoly c d` has degree `d + 1` and leading coefficient
`∏_{j=1}^d β_j`. -/
theorem natDegree_and_leadingCoeff_threeTermPoly_of_ne_zero {R : Type*} [CommSemiring R]
    [NoZeroDivisors R] [Nontrivial R] (c : ThreeTermCoeffs R) {d : ℕ} (hd : 1 ≤ d)
    (hβ : ∀ j, 1 ≤ j → j ≤ d → c.β j ≠ 0) :
    (threeTermPoly c d).natDegree = d + 1 ∧
      (threeTermPoly c d).leadingCoeff = ∏ j ∈ Finset.Icc 1 d, c.β j := by
  have hprod : ∏ j ∈ Finset.Icc 1 d, c.β j ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j hj ↦
      hβ j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2
  exact ⟨natDegree_threeTermPoly_eq c hd hprod, leadingCoeff_threeTermPoly c hd hprod⟩

/-- Affine-window leading-coefficient scaling: composing `threeTermPoly c d` (`d ≥ 1`) with an
affine window `c₁ X + c₂` (`c₁ ≠ 0`) scales the leading coefficient by `c₁ ^ (d + 1)`. -/
theorem leadingCoeff_threeTermPoly_comp_affine {R : Type*} [CommRing R] [NoZeroDivisors R]
    [Nontrivial R] (c : ThreeTermCoeffs R) {d : ℕ} (hd : 1 ≤ d)
    (hβ : ∀ j, 1 ≤ j → j ≤ d → c.β j ≠ 0) {c₁ : R} (hc₁ : c₁ ≠ 0) (c₂ : R) :
    ((threeTermPoly c d).comp (Polynomial.C c₁ * Polynomial.X + Polynomial.C c₂)).leadingCoeff =
      (∏ j ∈ Finset.Icc 1 d, c.β j) * c₁ ^ (d + 1) := by
  obtain ⟨hdeg, hlc⟩ := natDegree_and_leadingCoeff_threeTermPoly_of_ne_zero c hd hβ
  have hlin_deg : (Polynomial.C c₁ * Polynomial.X + Polynomial.C c₂).natDegree = 1 := by
    compute_degree!
  have hlin_lc : (Polynomial.C c₁ * Polynomial.X + Polynomial.C c₂).leadingCoeff = c₁ := by
    rw [Polynomial.leadingCoeff, hlin_deg]
    simp
  rw [Polynomial.leadingCoeff_comp (by rw [hlin_deg]; exact one_ne_zero), hlc, hdeg, hlin_lc]

end DegreeAndLeadingCoeff

/-! ### 5. Diagonal Reduction, Similarity Invariance, and State Normalization -/

section DiagonalAndNormalization

/-- Evaluating `threeTermMatrixOutput c d` on a diagonal matrix `diagonal lam` applies the scalar
polynomial `threeTermPoly c d` entrywise along the diagonal. -/
theorem threeTermMatrixOutput_diagonal {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (c : ThreeTermCoeffs R) (d : ℕ) (lam : n → R) :
    threeTermMatrixOutput c d (Matrix.diagonal lam) =
      Matrix.diagonal (fun i ↦ (threeTermPoly c d).eval (lam i)) := by
  rw [threeTermMatrixOutput_eq_aeval c d (Matrix.diagonal lam)]
  simpa using Matrix.aeval_conj_diagonal (V := (1 : Matrix n n R)) isUnit_one lam (by simp)
    (threeTermPoly c d)

/-- If `X = V * diagonal lam * V⁻¹` with `IsUnit V`, then `aeval X (threeTermPoly c d)` equals
`V * diagonal (fun i ↦ (threeTermPoly c d).eval (lam i)) * V⁻¹`. -/
theorem aeval_threeTermPoly_conj_diagonal {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (c : ThreeTermCoeffs R) (d : ℕ) {V X : Matrix n n R} (hV : IsUnit V) (lam : n → R)
    (hX : X = V * Matrix.diagonal lam * V⁻¹) :
    aeval X (threeTermPoly c d) =
      V * Matrix.diagonal (fun i ↦ (threeTermPoly c d).eval (lam i)) * V⁻¹ :=
  Matrix.aeval_conj_diagonal hV lam hX (threeTermPoly c d)

/-- For a diagonalizable matrix `X = V * diagonal lam * V⁻¹` (`IsUnit V`),
`threeTermMatrixOutput c d X = V * diagonal (fun i ↦ (threeTermPoly c d).eval (lam i)) * V⁻¹`. -/
theorem threeTermMatrixOutput_conj_diagonal {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (c : ThreeTermCoeffs R) (d : ℕ) {V X : Matrix n n R} (hV : IsUnit V)
    (lam : n → R) (hX : X = V * Matrix.diagonal lam * V⁻¹) :
    threeTermMatrixOutput c d X =
      V * Matrix.diagonal (fun i ↦ (threeTermPoly c d).eval (lam i)) * V⁻¹ := by
  rw [threeTermMatrixOutput_eq_aeval c d X, aeval_threeTermPoly_conj_diagonal c d hV lam hX]

private def conjUnitsAlgEquiv {n R : Type*} [Fintype n] [DecidableEq n] [CommSemiring R]
    (u : (Matrix n n R)ˣ) : Matrix n n R ≃ₐ[R] Matrix n n R where
  toFun M := (u : Matrix n n R) * M * (↑u⁻¹ : Matrix n n R)
  invFun M := (↑u⁻¹ : Matrix n n R) * M * (u : Matrix n n R)
  left_inv M := by simp [Matrix.mul_assoc, ← Matrix.mul_assoc (↑u⁻¹ : Matrix n n R)]
  right_inv M := by
    calc (u : Matrix n n R) * ((↑u⁻¹ : Matrix n n R) * M * (u : Matrix n n R)) *
          (↑u⁻¹ : Matrix n n R)
        = ((u : Matrix n n R) * (↑u⁻¹ : Matrix n n R)) * M *
            ((u : Matrix n n R) * (↑u⁻¹ : Matrix n n R)) := by simp [Matrix.mul_assoc]
      _ = M := by simp
  map_mul' M N := by
    calc (u : Matrix n n R) * (M * N) * (↑u⁻¹ : Matrix n n R)
        = (u : Matrix n n R) * M * ((↑u⁻¹ : Matrix n n R) * (u : Matrix n n R)) * N *
            (↑u⁻¹ : Matrix n n R) := by simp [Matrix.mul_assoc]
      _ = ((u : Matrix n n R) * M * (↑u⁻¹ : Matrix n n R)) *
            ((u : Matrix n n R) * N * (↑u⁻¹ : Matrix n n R)) := by simp [Matrix.mul_assoc]
  map_add' M N := by simp [Matrix.mul_add, Matrix.add_mul]
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Units.mul_inv]

/-- Similarity conjugation (`IsConj X Y`) in `Matrix n n R` is preserved by polynomial evaluation
`P ↦ aeval · P`. -/
theorem isConj_aeval_of_isConj {n R : Type*} [Fintype n] [DecidableEq n] [CommSemiring R]
    {X Y : Matrix n n R} (hXY : IsConj X Y) (P : R[X]) :
    IsConj (aeval X P) (aeval Y P) := by
  obtain ⟨u, hu⟩ := hXY
  have huY : (u : Matrix n n R) * X * (↑u⁻¹ : Matrix n n R) = Y := by
    rw [hu.eq, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  have hmap : (u : Matrix n n R) * aeval X P * (↑u⁻¹ : Matrix n n R) = aeval Y P := by
    simpa [conjUnitsAlgEquiv, huY] using
      (Polynomial.aeval_algHom_apply (conjUnitsAlgEquiv u).toAlgHom X P).symm
  refine ⟨u, ?_⟩
  rw [SemiconjBy, ← hmap]
  simp [Matrix.mul_assoc]

/-- Similar square matrices `X` and `Y` (`IsConj X Y`) yield polynomial evaluations `aeval X P`
and `aeval Y P` with identical spectra. -/
theorem spectrum_aeval_eq_of_isConj {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    {X Y : Matrix n n R} (hXY : IsConj X Y) (P : R[X]) :
    spectrum R (aeval X P) = spectrum R (aeval Y P) := by
  obtain ⟨u, hu⟩ := isConj_aeval_of_isConj hXY P
  have hconj : (u : Matrix n n R) * aeval X P * (↑u⁻¹ : Matrix n n R) = aeval Y P := by
    rw [hu.eq, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  rw [← hconj, spectrum.units_conjugate]

private lemma spectrum_diagonal_eq_range {n K : Type*} [Fintype n] [DecidableEq n] [Field K]
    (d : n → K) :
    spectrum K (Matrix.diagonal d) = Set.range d := by
  ext μ
  simp only [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Set.mem_range]
  have hsub : μ • (1 : Matrix n n K) - Matrix.diagonal d = Matrix.diagonal (fun i ↦ μ - d i) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [hsub, Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, isUnit_iff_ne_zero, not_not,
    Finset.prod_eq_zero_iff]
  simp only [Finset.mem_univ, true_and, sub_eq_zero]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, hi.symm⟩, fun ⟨i, hi⟩ ↦ ⟨i, hi.symm⟩⟩

/-- Spectral mapping theorem for diagonalizable matrices over a field: if `X.IsDiagonalizable`,
then `spectrum K (aeval X P) = (fun μ ↦ P.eval μ) '' spectrum K X`. -/
theorem spectrum_aeval_of_isDiagonalizable {n K : Type*} [Fintype n] [DecidableEq n] [Field K]
    {X : Matrix n n K} (hX : X.IsDiagonalizable) (P : K[X]) :
    spectrum K (aeval X P) = (fun μ ↦ P.eval μ) '' spectrum K X := by
  obtain ⟨d, hd⟩ := Matrix.isDiagonalizable_iff_exists_isConj.mp hX
  have hspecX : spectrum K X = Set.range d := by
    obtain ⟨u, hu⟩ := hd
    have hconj : (u : Matrix n n K) * X * (↑u⁻¹ : Matrix n n K) = Matrix.diagonal d := by
      rw [hu.eq, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
    rw [← spectrum_diagonal_eq_range d, ← hconj, spectrum.units_conjugate]
  rw [spectrum_aeval_eq_of_isConj hd P,
    Matrix.aeval_conj_diagonal (V := (1 : Matrix n n K)) isUnit_one d (by simp) P,
    Matrix.one_mul, inv_one, Matrix.mul_one, spectrum_diagonal_eq_range, hspecX,
    ← Set.range_comp]
  rfl

/-- Dimension-independent spectral invariance: if two diagonalizable matrices `X : Matrix n n K`
and `Y : Matrix m m K` (possibly of different dimensions) share the same spectrum, then `aeval X P`
and `aeval Y P` share the same spectrum for every polynomial `P`. -/
theorem spectrum_aeval_eq_of_isDiagonalizable_of_spectrum_eq {n m K : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Field K]
    {X : Matrix n n K} {Y : Matrix m m K}
    (hX : X.IsDiagonalizable) (hY : Y.IsDiagonalizable)
    (hspec : spectrum K X = spectrum K Y) (P : K[X]) :
    spectrum K (aeval X P) = spectrum K (aeval Y P) := by
  rw [spectrum_aeval_of_isDiagonalizable hX P, spectrum_aeval_of_isDiagonalizable hY P, hspec]

/-- Exact rescaling recovery: when every normalization factor `s_j` (`1 ≤ j < k`) is nonzero,
multiplying `normalizedStateIterate c s X k` by `∏_{j=1}^{k-1} s_j` recovers
`blockStateIterate c X k`. -/
theorem blockStateIterate_eq_prod_smul_normalizedStateIterate {n R : Type*}
    [Fintype n] [DecidableEq n] [Field R] (c : ThreeTermCoeffs R) (s : ℕ → R)
    (X : Matrix n n R) {k : ℕ} (hk : 1 ≤ k) (hs : ∀ j, 1 ≤ j → j < k → s j ≠ 0) :
    blockStateIterate c X k =
      (∏ j ∈ Finset.Ico 1 k, s j) • normalizedStateIterate c s X k := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    have hsm : s (m + 1) ≠ 0 := hs (m + 1) (Nat.succ_pos m) (Nat.lt_succ_self (m + 1))
    rw [blockStateIterate_succ_succ,
      ih (fun j hj1 hjm ↦ hs j hj1 (Nat.lt_succ_of_lt hjm)),
      Matrix.mul_smul, normalizedStateIterate_succ_succ, Ico_one_succ_insert (Nat.succ_pos m),
      Finset.prod_insert (by simp), mul_comm (s (m + 1)), mul_smul,
      smul_smul (s (m + 1)) (s (m + 1))⁻¹, mul_inv_cancel₀ hsm, one_smul]

/-- Scale-invariant state normalization: when `s_j ≠ 0` for all `1 ≤ j < k` (`k ≥ 1`),
`normalizedStateIterate c s X k = (∏_{j=1}^{k-1} s_j)⁻¹ • blockStateIterate c X k`. -/
theorem normalizedStateIterate_eq_smul {n R : Type*} [Fintype n] [DecidableEq n] [Field R]
    (c : ThreeTermCoeffs R) (s : ℕ → R) (X : Matrix n n R) {k : ℕ} (hk : 1 ≤ k)
    (hs : ∀ j, 1 ≤ j → j < k → s j ≠ 0) :
    normalizedStateIterate c s X k =
      (∏ j ∈ Finset.Ico 1 k, s j)⁻¹ • blockStateIterate c X k := by
  have hprod : ∏ j ∈ Finset.Ico 1 k, s j ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j hj ↦
      hs j (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2
  rw [blockStateIterate_eq_prod_smul_normalizedStateIterate c s X hk hs, smul_smul,
    inv_mul_cancel₀ hprod, one_smul]

/-- Applying the terminal readout `readoutTransitionBlock c d X` to the normalized state
`normalizedStateIterate c s X d` (`d ≥ 1`, `s_j ≠ 0` for `1 ≤ j < d`) yields `threeTermMatrixOutput
c d X` scaled by `(∏_{j=1}^{d-1} s_j)⁻¹`. -/
theorem readoutTransitionBlock_mul_normalizedStateIterate {n R : Type*}
    [Fintype n] [DecidableEq n] [Field R] (c : ThreeTermCoeffs R) (s : ℕ → R)
    (X : Matrix n n R) {d : ℕ} (hd : 1 ≤ d) (hs : ∀ j, 1 ≤ j → j < d → s j ≠ 0) :
    readoutTransitionBlock c d X * normalizedStateIterate c s X d =
      (∏ j ∈ Finset.Ico 1 d, s j)⁻¹ • threeTermMatrixOutput c d X := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
  rw [normalizedStateIterate_eq_smul c s X (Nat.succ_pos m) hs, Matrix.mul_smul,
    threeTermMatrixOutput_succ]

end DiagonalAndNormalization

/-! ### 6. Higher-Order, Rational Resolvent, and Gradient-Driven Extensions -/

section Extensions

/-- Scaling the state `V` by `r` scales `quadraticBlockUpdate Ik Jk Kk V` quadratically by
`r ^ 2`. -/
theorem quadraticBlockUpdate_smul_right {m n R : Type*} [Fintype m] [Fintype n] [CommRing R]
    (Ik : Matrix m m R) (Jk : Matrix n n R) (Kk : Matrix m m R) (r : R) (V : Matrix m n R) :
    quadraticBlockUpdate Ik Jk Kk (r • V) = (r ^ 2) • quadraticBlockUpdate Ik Jk Kk V := by
  rw [quadraticBlockUpdate_def, quadraticBlockUpdate_def, Matrix.transpose_smul]
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, sq]

/-- Diagonal reduction for `quadraticBlockUpdate` when all coefficient and state matrices are
diagonal. -/
theorem quadraticBlockUpdate_diagonal {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (dI dJ dK dV : n → R) :
    quadraticBlockUpdate (Matrix.diagonal dI) (Matrix.diagonal dJ)
      (Matrix.diagonal dK) (Matrix.diagonal dV) =
      Matrix.diagonal (fun i ↦ dI i * dV i * dJ i * dV i * dK i) := by
  rw [quadraticBlockUpdate_def, Matrix.diagonal_transpose]
  simp only [Matrix.diagonal_mul_diagonal]

/-- Orthogonal conjugation equivariance of `quadraticBlockUpdate`: if `Uᵀ * U = 1`, conjugating
all blocks and state by `M ↦ U * M * Uᵀ` conjugates the quadratic update. -/
theorem quadraticBlockUpdate_conj_orthogonal {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    {U : Matrix n n R} (hU : Uᵀ * U = 1) (Ik Jk Kk V : Matrix n n R) :
    quadraticBlockUpdate (U * Ik * Uᵀ) (U * Jk * Uᵀ) (U * Kk * Uᵀ) (U * V * Uᵀ) =
      U * quadraticBlockUpdate Ik Jk Kk V * Uᵀ := by
  have hVt : (U * V * Uᵀ)ᵀ = U * Vᵀ * Uᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [quadraticBlockUpdate_def, quadraticBlockUpdate_def, hVt]
  calc U * Ik * Uᵀ * (U * V * Uᵀ) * (U * Jk * Uᵀ) * (U * Vᵀ * Uᵀ) * (U * Kk * Uᵀ)
      = U * Ik * (Uᵀ * U) * V * (Uᵀ * U) * Jk * (Uᵀ * U) * Vᵀ * (Uᵀ * U) * Kk * Uᵀ := by
        simp only [Matrix.mul_assoc]
    _ = U * (Ik * V * Jk * Vᵀ * Kk) * Uᵀ := by
        rw [hU]
        simp only [Matrix.mul_one, Matrix.mul_assoc]

/-- On diagonal matrices over a field, when `α_k + β_k λ_i ≠ 0` for all `i`, the shifted operator
`α_k I + β_k diag(λ)` is invertible and `rationalResolventStep` acts entrywise along the
diagonal. -/
theorem rationalResolventStep_diagonal {n K : Type*} [Fintype n] [DecidableEq n] [Field K]
    (c : ThreeTermCoeffs K) (k : ℕ) (lam dA dB dC : n → K)
    (hshift : ∀ i, c.α k + c.β k * lam i ≠ 0) :
    IsUnit (c.α k • (1 : Matrix n n K) + c.β k • Matrix.diagonal lam) ∧
      rationalResolventStep c k (Matrix.diagonal lam)
        (Matrix.diagonal dA) (Matrix.diagonal dB) (Matrix.diagonal dC) =
        (Matrix.diagonal (fun i ↦ dA i + c.ρ k * dC i),
          Matrix.diagonal dC,
          Matrix.diagonal
            (fun i ↦ c.γ k * dA i + c.η k * dB i + (c.α k + c.β k * lam i)⁻¹ * dC i)) := by
  have hdiag :
      c.α k • (1 : Matrix n n K) + c.β k • Matrix.diagonal lam =
        Matrix.diagonal (fun i ↦ c.α k + c.β k * lam i) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  have hmul :
      Matrix.diagonal (fun i ↦ (c.α k + c.β k * lam i)⁻¹) *
        Matrix.diagonal (fun i ↦ c.α k + c.β k * lam i) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one (n := n) (α := K) with i
    exact inv_mul_cancel₀ (hshift i)
  have hinv :
      (Matrix.diagonal (fun i ↦ c.α k + c.β k * lam i))⁻¹ =
        Matrix.diagonal (fun i ↦ (c.α k + c.β k * lam i)⁻¹) :=
    Matrix.inv_eq_left_inv hmul
  have hunit : IsUnit (Matrix.diagonal (fun i ↦ c.α k + c.β k * lam i)) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hshift i)
  rw [rationalResolventStep_def, hdiag]
  refine ⟨hunit, Prod.ext ?_ (Prod.ext rfl ?_)⟩
  · ext i j
    by_cases hij : i = j <;> simp [hij]
  · rw [hinv, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j <;> simp [hij]

/-- Similarity equivariance of `rationalResolventStep`: if `IsUnit V` and `IsUnit (α_k I + β_k X)`,
conjugating `X, A, B, C_k` by `M ↦ V * M * V⁻¹` conjugates all three output blocks. -/
theorem rationalResolventStep_conj {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (c : ThreeTermCoeffs R) (k : ℕ) {V X : Matrix n n R} (hV : IsUnit V)
    (hshift : IsUnit (c.α k • (1 : Matrix n n R) + c.β k • X)) (A B Ck : Matrix n n R) :
    rationalResolventStep c k (V * X * V⁻¹)
      (V * A * V⁻¹) (V * B * V⁻¹) (V * Ck * V⁻¹) =
      let out := rationalResolventStep c k X A B Ck
      (V * out.1 * V⁻¹, V * out.2.1 * V⁻¹, V * out.2.2 * V⁻¹) := by
  have hdetV : IsUnit V.det := V.isUnit_iff_isUnit_det.mp hV
  have hVV : V * V⁻¹ = 1 := Matrix.mul_nonsing_inv V hdetV
  have hVinV : V⁻¹ * V = 1 := Matrix.nonsing_inv_mul V hdetV
  set S : Matrix n n R := c.α k • (1 : Matrix n n R) + c.β k • X
  have hdetS : IsUnit S.det := S.isUnit_iff_isUnit_det.mp hshift
  have hSinvS : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hdetS
  have hshift_conj :
      c.α k • (1 : Matrix n n R) + c.β k • (V * X * V⁻¹) = V * S * V⁻¹ := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hVV,
      Matrix.mul_smul, Matrix.smul_mul]
  have hinv_conj : (V * S * V⁻¹)⁻¹ = V * S⁻¹ * V⁻¹ := by
    apply Matrix.inv_eq_left_inv
    calc (V * S⁻¹ * V⁻¹) * (V * S * V⁻¹)
        = V * S⁻¹ * (V⁻¹ * V) * S * V⁻¹ := by simp only [Matrix.mul_assoc]
      _ = V * (S⁻¹ * S) * V⁻¹ := by rw [hVinV, Matrix.mul_one, Matrix.mul_assoc V]
      _ = 1 := by rw [hSinvS, Matrix.mul_one, hVV]
  dsimp only
  rw [rationalResolventStep_def, rationalResolventStep_def, hshift_conj, hinv_conj]
  refine Prod.ext ?_ (Prod.ext rfl ?_)
  · simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  · have hmul : (V * S⁻¹ * V⁻¹) * (V * Ck * V⁻¹) = V * (S⁻¹ * Ck) * V⁻¹ := by
      calc (V * S⁻¹ * V⁻¹) * (V * Ck * V⁻¹)
          = V * S⁻¹ * (V⁻¹ * V) * Ck * V⁻¹ := by simp only [Matrix.mul_assoc]
        _ = V * (S⁻¹ * Ck) * V⁻¹ := by rw [hVinV, Matrix.mul_one, Matrix.mul_assoc V]
    rw [hmul]
    simp only [S, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]

/-- Setting the extrapolation parameter `γ = 0` in `nesterovStep` recovers `heavyBallStep`. -/
@[simp]
theorem nesterovStep_zero_eq_heavyBallStep {E R : Type*} [AddCommGroup E] [Ring R] [Module R E]
    (gradF : E → E) (α β : R) (state : E × E) :
    nesterovStep gradF α β 0 state = heavyBallStep gradF α β state := by
  rw [nesterovStep_def, heavyBallStep_def, zero_smul, add_zero]

/-- Setting the momentum parameter `β = 0` in `heavyBallStep` recovers standard gradient descent
on the primary iterate. -/
@[simp]
theorem heavyBallStep_zero_eq_gradStep {E R : Type*} [AddCommGroup E] [Ring R] [Module R E]
    (gradF : E → E) (α : R) (state : E × E) :
    heavyBallStep gradF α 0 state = (state.1 - α • gradF state.1, gradF state.1) := by
  rw [heavyBallStep_def, zero_smul, zero_add]

/-- When the gradient oracle is a linear operator `L : E →ₗ[R] E`, `nesterovStep` realizes an
explicit linear two-block state transition on `E × E`. -/
theorem nesterovStep_linear {E R : Type*} [AddCommGroup E] [CommRing R] [Module R E]
    (L : E →ₗ[R] E) (α β γ : R) (θ m : E) :
    nesterovStep L α β γ (θ, m) =
      (θ - α • L θ - (α * β) • m - (α * γ) • L m, L θ + β • m + γ • L m) := by
  rw [nesterovStep_def]
  simp only [map_add, map_smul, smul_add, mul_smul]
  ext <;> abel_nf

end Extensions

end

end Papers.arxiv_2602_09530
