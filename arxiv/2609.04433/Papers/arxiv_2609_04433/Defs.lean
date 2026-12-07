module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alicia Cordero, Juan R. Torregrosa,
   "Improving the efficiency of a Hyperpower method for approximating inverse matrices",
   arXiv:2609.04433 (v1), https://arxiv.org/abs/2609.04433v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Unbundled.AlgebraNorm
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Core Definitions for the CTM Matrix Inversion Scheme

This module defines the iterative matrix inversion methods, residuals, scalar norm-type
accelerator, Ostrowski efficiency indices, and scalar dynamical test maps studied in Cordero and
Torregrosa, *Improving the efficiency of a Hyperpower method for approximating inverse matrices*
(`arXiv:2609.04433v1`).

## Main declarations

- `Papers.arxiv_2609_04433.newtonSchulzStep`, `Papers.arxiv_2609_04433.newtonSchulzSeq`:
  the classical second-order Newton–Schulz iteration.
- `Papers.arxiv_2609_04433.hyperpowerStep`, `Papers.arxiv_2609_04433.hyperpowerSeq`:
  the standard `p`-th order Hyperpower matrix inversion iteration.
- `Papers.arxiv_2609_04433.ctmPredictor`, `Papers.arxiv_2609_04433.ctmAccel`,
  `Papers.arxiv_2609_04433.ctmStep`, `Papers.arxiv_2609_04433.ctmSeq`:
  the two-step CTM matrix inversion scheme with scalar norm-type accelerator parameterized by
  an arbitrary submultiplicative matrix algebra norm `N : AlgebraNorm ℂ (Matrix n n ℂ)`.
- `Papers.arxiv_2609_04433.linftyAlgebraNorm` and
  `Papers.arxiv_2609_04433.frobeniusAlgebraNorm`: canonical `ℓ_∞` operator and Frobenius
  matrix algebra norms on `Matrix n n ℂ`.
- `Papers.arxiv_2609_04433.ostrowskiEfficiencyIndex`,
  `Papers.arxiv_2609_04433.hyperpowerEfficiencyIndex`,
  `Papers.arxiv_2609_04433.ctmEfficiencyIndex`,
  `Papers.arxiv_2609_04433.ctmUnconditionalEfficiencyIndex`: Ostrowski efficiency indices.
- `Papers.arxiv_2609_04433.ctmRationalMap`, `Papers.arxiv_2609_04433.ctmComplexMap`,
  `Papers.arxiv_2609_04433.ctmInversionMap`: scalar dynamical test operators.

## Source correspondence

- Eq. `(1.1)` (`ex_article.tex:62-64`): `newtonSchulzStep`, `newtonSchulzSeq`.
- Eq. `(1.2)` (`ex_article.tex:70-72`): `hyperpowerStep`, `hyperpowerSeq`.
- Eq. `(1.4)` (`ex_article.tex:89-93`): `ctmPredictor`, `ctmAccel`, `ctmStep`, `ctmSeq`.
- Section 3 (`ex_article.tex:177-201`): `ostrowskiEfficiencyIndex`, `hyperpowerEfficiencyIndex`,
  `newtonSchulzEfficiencyIndex`, `ctmEfficiencyIndex`, `ctmUnconditionalEfficiencyIndex`.
- Eq. `(4.1)` (`ex_article.tex:230-232`) and proof of Theorem 4.2 (`ex_article.tex:235-251`):
  `ctmRationalMap`, `ctmComplexMap`, `ctmInversionMap`.

## Formalization Notes

- `ctmEfficiencyIndex = 6^(1 / 4)` reflects the source formula Eq. `(3.3)` (`ex_article.tex:193`),
  which assumes the conditional sixth-order convergence rate (`ν_k I = R_k²`). For general matrix
  dimension `n ≥ 2`, the unconditional convergence order is `p = 4`, yielding unconditional
  efficiency index `4^(1 / 4) = √2` (`ctmUnconditionalEfficiencyIndex`). See
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2609_04433

section MatrixIterations

variable {n : Type*} [Fintype n] [DecidableEq n]

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra in
/-- Canonical `ℓ_∞` operator algebra norm on `Matrix n n ℂ`. -/
@[expose] noncomputable def linftyAlgebraNorm : AlgebraNorm ℂ (Matrix n n ℂ) :=
  { NormedRing.toRingNorm (Matrix n n ℂ) with
    smul' := norm_smul }

attribute [local instance] Matrix.frobeniusNormedRing Matrix.frobeniusNormedAlgebra in
/-- Canonical Frobenius algebra norm on `Matrix n n ℂ`. -/
@[expose] noncomputable def frobeniusAlgebraNorm : AlgebraNorm ℂ (Matrix n n ℂ) :=
  { NormedRing.toRingNorm (Matrix n n ℂ) with
    smul' := norm_smul }

/-- One step `X ↦ X (2I - A X)` of the classical second-order Newton–Schulz iteration for
approximating the inverse of a square complex matrix `A`. -/
@[expose] def newtonSchulzStep (A X : Matrix n n ℂ) : Matrix n n ℂ :=
  X * ((2 : ℂ) • (1 : Matrix n n ℂ) - A * X)

/-- Unfolding lemma for `newtonSchulzStep`. -/
theorem newtonSchulzStep_def (A X : Matrix n n ℂ) :
    newtonSchulzStep A X = X * ((2 : ℂ) • (1 : Matrix n n ℂ) - A * X) := rfl

/-- The `k`-th iterate of the Newton–Schulz method starting from `X₀`. -/
@[expose] def newtonSchulzSeq (A X₀ : Matrix n n ℂ) (k : ℕ) : Matrix n n ℂ :=
  (newtonSchulzStep A)^[k] X₀

@[simp]
theorem newtonSchulzSeq_zero (A X₀ : Matrix n n ℂ) :
    newtonSchulzSeq A X₀ 0 = X₀ := rfl

@[simp]
theorem newtonSchulzSeq_succ (A X₀ : Matrix n n ℂ) (k : ℕ) :
    newtonSchulzSeq A X₀ (k + 1) = newtonSchulzStep A (newtonSchulzSeq A X₀ k) :=
  Function.iterate_succ_apply' (newtonSchulzStep A) k X₀

/-- One step `X ↦ X ∑_{j=0}^{p-1} (I - A X)^j` of the `p`-th order Hyperpower method. -/
@[expose] def hyperpowerStep (A : Matrix n n ℂ) (p : ℕ) (X : Matrix n n ℂ) : Matrix n n ℂ :=
  X * ∑ j ∈ Finset.range p, (1 - A * X) ^ j

/-- Unfolding lemma for `hyperpowerStep`. -/
theorem hyperpowerStep_def (A : Matrix n n ℂ) (p : ℕ) (X : Matrix n n ℂ) :
    hyperpowerStep A p X = X * ∑ j ∈ Finset.range p, (1 - A * X) ^ j := rfl

/-- The `k`-th iterate of the `p`-th order Hyperpower method starting from `X₀`. -/
@[expose] def hyperpowerSeq (A : Matrix n n ℂ) (p : ℕ) (X₀ : Matrix n n ℂ) (k : ℕ) :
    Matrix n n ℂ :=
  (hyperpowerStep A p)^[k] X₀

@[simp]
theorem hyperpowerSeq_zero (A : Matrix n n ℂ) (p : ℕ) (X₀ : Matrix n n ℂ) :
    hyperpowerSeq A p X₀ 0 = X₀ := rfl

@[simp]
theorem hyperpowerSeq_succ (A : Matrix n n ℂ) (p : ℕ) (X₀ : Matrix n n ℂ) (k : ℕ) :
    hyperpowerSeq A p X₀ (k + 1) = hyperpowerStep A p (hyperpowerSeq A p X₀ k) :=
  Function.iterate_succ_apply' (hyperpowerStep A p) k X₀

/-- First (Newton–Schulz predictor) half-step `Y = X (2I - A X)` of the CTM method. -/
@[expose] def ctmPredictor (A X : Matrix n n ℂ) : Matrix n n ℂ :=
  X * ((2 : ℂ) • (1 : Matrix n n ℂ) - A * X)

/-- Unfolding lemma for `ctmPredictor`. -/
theorem ctmPredictor_def (A X : Matrix n n ℂ) :
    ctmPredictor A X = X * ((2 : ℂ) • (1 : Matrix n n ℂ) - A * X) := rfl

/-- Residual matrix `R = I - A X` of an approximate inverse `X` for `A`. -/
@[expose] def ctmResidual (A X : Matrix n n ℂ) : Matrix n n ℂ :=
  1 - A * X

/-- Unfolding lemma for `ctmResidual`. -/
theorem ctmResidual_def (A X : Matrix n n ℂ) :
    ctmResidual A X = 1 - A * X := rfl

/-- Predictor residual `R^Y = I - A Y` after the first half-step `Y = ctmPredictor A X`. -/
@[expose] def ctmPredictorResidual (A X : Matrix n n ℂ) : Matrix n n ℂ :=
  ctmResidual A (ctmPredictor A X)

/-- Unfolding lemma for `ctmPredictorResidual`. -/
theorem ctmPredictorResidual_def (A X : Matrix n n ℂ) :
    ctmPredictorResidual A X = ctmResidual A (ctmPredictor A X) := rfl

/-- Scalar norm-type accelerator `ν = N(I - A Y)² / N(I - A X)²` for any submultiplicative
matrix algebra norm `N : AlgebraNorm ℂ (Matrix n n ℂ)`. By Lean's real division totalization
(`a / 0 = 0`), `ν = 0` when `I - A X = 0`. -/
@[expose] noncomputable def ctmAccel (N : AlgebraNorm ℂ (Matrix n n ℂ)) (A X : Matrix n n ℂ) : ℝ :=
  N (ctmPredictorResidual A X) ^ 2 / N (ctmResidual A X) ^ 2

/-- Unfolding lemma for `ctmAccel`. -/
theorem ctmAccel_def (N : AlgebraNorm ℂ (Matrix n n ℂ)) (A X : Matrix n n ℂ) :
    ctmAccel N A X = N (ctmPredictorResidual A X) ^ 2 / N (ctmResidual A X) ^ 2 := rfl

/-- One full iteration step `X ↦ Y ((2 + ν)I - (1 + ν) A Y)` of the CTM scheme. -/
@[expose] noncomputable def ctmStep (N : AlgebraNorm ℂ (Matrix n n ℂ)) (A X : Matrix n n ℂ) :
    Matrix n n ℂ :=
  let Y := ctmPredictor A X
  let ν : ℂ := (ctmAccel N A X : ℂ)
  Y * ((2 + ν) • (1 : Matrix n n ℂ) - (1 + ν) • (A * Y))

/-- Unfolding lemma for `ctmStep`. -/
theorem ctmStep_def (N : AlgebraNorm ℂ (Matrix n n ℂ)) (A X : Matrix n n ℂ) :
    ctmStep N A X =
      ctmPredictor A X *
        ((2 + (ctmAccel N A X : ℂ)) • (1 : Matrix n n ℂ) -
          (1 + (ctmAccel N A X : ℂ)) • (A * ctmPredictor A X)) := rfl

/-- The `k`-th iterate of the CTM matrix inversion scheme starting from `X₀`. -/
@[expose] noncomputable def ctmSeq (N : AlgebraNorm ℂ (Matrix n n ℂ))
    (A X₀ : Matrix n n ℂ) (k : ℕ) :
    Matrix n n ℂ :=
  (ctmStep N A)^[k] X₀

@[simp]
theorem ctmSeq_zero (N : AlgebraNorm ℂ (Matrix n n ℂ)) (A X₀ : Matrix n n ℂ) :
    ctmSeq N A X₀ 0 = X₀ := rfl

@[simp]
theorem ctmSeq_succ (N : AlgebraNorm ℂ (Matrix n n ℂ)) (A X₀ : Matrix n n ℂ) (k : ℕ) :
    ctmSeq N A X₀ (k + 1) = ctmStep N A (ctmSeq N A X₀ k) :=
  Function.iterate_succ_apply' (ctmStep N A) k X₀

/-- Error matrix `e = A⁻¹ - X` for a nonsingular matrix `A` (`hu : IsUnit A`). -/
@[expose] noncomputable def ctmError (A : Matrix n n ℂ) (hu : IsUnit A) (X : Matrix n n ℂ) :
    Matrix n n ℂ :=
  (hu.unit⁻¹ : Matrix n n ℂ) - X

/-- Unfolding lemma for `ctmError`. -/
theorem ctmError_def (A : Matrix n n ℂ) (hu : IsUnit A) (X : Matrix n n ℂ) :
    ctmError A hu X = (hu.unit⁻¹ : Matrix n n ℂ) - X := rfl

end MatrixIterations

section EfficiencyAndDynamics

/-- Ostrowski efficiency index `EI = p^(1 / M)` for local convergence order `p` and cost `M`
matrix-matrix multiplications per step. -/
@[expose] noncomputable def ostrowskiEfficiencyIndex (p M : ℝ) : ℝ :=
  p ^ (1 / M)

/-- Unfolding lemma for `ostrowskiEfficiencyIndex`. -/
theorem ostrowskiEfficiencyIndex_def (p M : ℝ) :
    ostrowskiEfficiencyIndex p M = p ^ (1 / M) := rfl

/-- Ostrowski efficiency index `p^(1 / p)` of the standard `p`-th order Hyperpower method. -/
@[expose] noncomputable def hyperpowerEfficiencyIndex (p : ℕ) : ℝ :=
  ostrowskiEfficiencyIndex p p

/-- Unfolding lemma for `hyperpowerEfficiencyIndex`. -/
theorem hyperpowerEfficiencyIndex_def (p : ℕ) :
    hyperpowerEfficiencyIndex p = ostrowskiEfficiencyIndex p p := rfl

/-- Ostrowski efficiency index `2^(1 / 2)` of the classical Newton–Schulz method. -/
@[expose] noncomputable def newtonSchulzEfficiencyIndex : ℝ :=
  hyperpowerEfficiencyIndex 2

/-- Unfolding lemma for `newtonSchulzEfficiencyIndex`. -/
theorem newtonSchulzEfficiencyIndex_def :
    newtonSchulzEfficiencyIndex = hyperpowerEfficiencyIndex 2 := rfl

/-- Ostrowski efficiency index `6^(1 / 4)` of the CTM scheme from Eq. `(3.3)`
(`ex_article.tex:193`, assuming the conditional sixth-order convergence rate `p = 6` with
`M = 4` matrix-matrix products). For general matrix dimension `n ≥ 2`, the unconditional
convergence order is `p = 4` (see `ctmUnconditionalEfficiencyIndex`). -/
@[expose] noncomputable def ctmEfficiencyIndex : ℝ :=
  ostrowskiEfficiencyIndex 6 4

/-- Unfolding lemma for `ctmEfficiencyIndex`. -/
theorem ctmEfficiencyIndex_def :
    ctmEfficiencyIndex = ostrowskiEfficiencyIndex 6 4 := rfl

/-- Unconditional matrix Ostrowski efficiency index `4^(1 / 4) = √2` of the CTM scheme
for general dimension `n ≥ 2`, where unconditional convergence order is `p = 4` at cost
`M = 4` matrix-matrix products. -/
@[expose] noncomputable def ctmUnconditionalEfficiencyIndex : ℝ :=
  ostrowskiEfficiencyIndex 4 4

/-- Unfolding lemma for `ctmUnconditionalEfficiencyIndex`. -/
theorem ctmUnconditionalEfficiencyIndex_def :
    ctmUnconditionalEfficiencyIndex = ostrowskiEfficiencyIndex 4 4 := rfl

/-- Real scalar rational test operator `T(x) = -((-2 + x) x (3 - 6x + 7x² - 4x³ + x⁴))`
obtained from applying the inverse iteration to `f(x) = 1/x - 1`. -/
@[expose] def ctmRationalMap (x : ℝ) : ℝ :=
  -((-2 + x) * x * (3 - 6 * x + 7 * x ^ 2 - 4 * x ^ 3 + x ^ 4))

/-- Unfolding lemma for `ctmRationalMap`. -/
theorem ctmRationalMap_def (x : ℝ) :
    ctmRationalMap x = -((-2 + x) * x * (3 - 6 * x + 7 * x ^ 2 - 4 * x ^ 3 + x ^ 4)) := rfl

/-- Complex extension `T(z) = -((-2 + z) z (3 - 6z + 7z² - 4z³ + z⁴))` of the scalar test map. -/
@[expose] def ctmComplexMap (z : ℂ) : ℂ :=
  -((-2 + z) * z * (3 - 6 * z + 7 * z ^ 2 - 4 * z ^ 3 + z ^ 4))

/-- Unfolding lemma for `ctmComplexMap`. -/
theorem ctmComplexMap_def (z : ℂ) :
    ctmComplexMap z = -((-2 + z) * z * (3 - 6 * z + 7 * z ^ 2 - 4 * z ^ 3 + z ^ 4)) := rfl

/-- Auxiliary chart `In(x) = x⁶ / (x⁶ - (x - 1)⁶)` conjugate to `T` via `x ↦ 1 / x`,
extending `x ↦ 1 / T(1 / x)` smoothly across `x = 0` to analyze the point at infinity. -/
@[expose] noncomputable def ctmInversionMap (x : ℝ) : ℝ :=
  x ^ 6 / (x ^ 6 - (x - 1) ^ 6)

/-- Unfolding lemma for `ctmInversionMap`. -/
theorem ctmInversionMap_def (x : ℝ) :
    ctmInversionMap x = x ^ 6 / (x ^ 6 - (x - 1) ^ 6) := rfl

end EfficiencyAndDynamics

end Papers.arxiv_2609_04433
