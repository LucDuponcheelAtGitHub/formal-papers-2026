module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilya Archakov, Peter Reinhard Hansen, "Fast
   inversion of the generalized Fisher transformation of correlation matrices", arXiv:2609.19028
   (v2), https://arxiv.org/abs/2609.19028v2. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Matrix.Exponential.Log

import Mathlib.Data.Fintype.Prod
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Generalized Fisher Transformation: Core Definitions and Matrix Operators

Core definitions and basic API for the generalized Fisher transformation $\gamma(C) = \vecl(\log C)$
on non-singular $n \times n$ real correlation matrices $\mathcal{C}_n$, the symmetric matrix
reconstruction $A[x; z]$ with prescribed strictly lower-triangular vector $z \in \mathbb{R}^d$
($d = n(n-1)/2$) and diagonal $x \in \mathbb{R}^n$, the variational objective
$f(x) = \mathrm{tr}(e^{A[x; z]}) - \mathbf{1}' x$, the log-diagonal residual
$\ell(x) = \log \mathrm{diag}(e^{A[x; z]})$, and the integral Hessian
$H(x) = \int_0^1 e^{s A[x; z]} \circ e^{(1-s) A[x; z]} \, ds$.

## Main declarations

- `CorrMat`: structure of $n \times n$ real symmetric positive definite matrices with unit diagonal.
- `strictLowerDim`, `StrictLowerIdx`, `strictLowerEquiv`: strictly below-diagonal index space of
  dimension $d = n(n-1)/2$.
- `vecl`, `symmWithDiag`: extraction of strictly lower-triangular entries and symmetric matrix
  assembly $A[x; z]$ from off-diagonal entries $z$ and diagonal $x$.
- `matExp`, `matLog`, `bijective_matExp_symm`: matrix exponential and logarithm on symmetric and
  positive definite matrices.
- `gft`: generalized Fisher transformation $\gamma : \mathcal{C}_n \to \mathbb{R}^d$.
- `varObj`, `logDiagResidual`, `hessianMat`, `descentLyapunov`: variational objective $f$,
  log-diagonal residual $\ell$, Hessian $H$, and Bregman-type Lyapunov decrease $V$.

## Source correspondence

- `arXiv:2609.19028v2`, Section 2 (lines 60–79): `CorrMat`, `vecl`,
  `symmWithDiag`, `bijective_matExp_symm`, `gft`, `varObj`, `hessianMat`.
- `arXiv:2609.19028v2`, Section 4 (lines 277, 400): `logDiagResidual`,
  `descentLyapunov`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_19028

open scoped Matrix

/-! ### Strictly Lower-Triangular Indexing -/

/-- Dimension $d = n(n-1)/2$ of the strictly lower-triangular part of an $n \times n$ matrix. -/
@[expose] def strictLowerDim (n : ℕ) : ℕ := n * (n - 1) / 2

/-- Definitional expansion of `strictLowerDim`. -/
theorem strictLowerDim_def (n : ℕ) : strictLowerDim n = n * (n - 1) / 2 := rfl

/-- Subtype of strictly below-diagonal index pairs $(i, j)$ with $j < i$ in `Fin n`. -/
abbrev StrictLowerIdx (n : ℕ) : Type := {p : Fin n × Fin n // p.2 < p.1}

/-- The number of strictly below-diagonal index pairs $(i, j)$ with $j < i$ in `Fin n` is
$n(n-1)/2$. -/
theorem card_strictLowerIdx (n : ℕ) : Fintype.card (StrictLowerIdx n) = strictLowerDim n := by
  classical
  rw [Fintype.card_subtype, strictLowerDim_def]
  have hcard : (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.2 < p.1)).card =
      (Finset.univ.sigma (fun i : Fin n ↦ Finset.univ.filter (fun j : Fin n ↦ j < i))).card := by
    refine Finset.card_bij (fun p _ ↦ ⟨p.1, p.2⟩) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp [hp]
    · intro p₁ _ p₂ _ h
      have h1 : p₁.1 = p₂.1 := congrArg Sigma.fst h
      cases p₁; cases p₂; cases h1; cases h; rfl
    · rintro ⟨i, j⟩ hij
      simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter] at hij
      exact ⟨(i, j), by simp [hij], rfl⟩
  rw [hcard, Finset.card_sigma]
  have hrow (i : Fin n) : (Finset.univ.filter (fun j : Fin n ↦ j < i)).card = i.1 := by
    rw [← Finset.card_range i.1]
    refine Finset.card_bij (fun (j : Fin n) _ ↦ j.1) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact Finset.mem_range.mpr hj
    · intro j₁ _ j₂ _ h
      exact Fin.ext h
    · intro k hk
      have hkn : k < n := lt_trans (Finset.mem_range.mp hk) i.2
      exact ⟨⟨k, hkn⟩, by simp [Fin.mk_lt_mk.mpr (Finset.mem_range.mp hk)], rfl⟩
  simp_rw [hrow]
  rw [Fin.sum_univ_eq_sum_range (f := fun k ↦ k), Finset.sum_range_id]

/-- Canonical equivalence between strictly below-diagonal index pairs and `Fin (n(n-1)/2)`. -/
def strictLowerEquiv (n : ℕ) : StrictLowerIdx n ≃ Fin (strictLowerDim n) :=
  Fintype.equivFinOfCardEq (card_strictLowerIdx n)

/-! ### Correlation Matrices and Symmetric Matrix Parametrization -/

/-- The manifold $\mathcal{C}_n$ of non-singular $n \times n$ real correlation matrices: symmetric
positive definite matrices with all diagonal entries equal to $1$. -/
@[ext] structure CorrMat (n : ℕ) : Type where
  /-- Underlying $n \times n$ real matrix. -/
  val : Matrix (Fin n) (Fin n) ℝ
  /-- Positive definiteness of the correlation matrix. -/
  posDef : val.PosDef
  /-- Unit diagonal condition $\mathrm{diag}(C) = \mathbf{1}$. -/
  diag_eq_one : ∀ i, val i i = 1

attribute [local simp] CorrMat.diag_eq_one

/-- A correlation matrix is symmetric. -/
theorem CorrMat.isSymm {n : ℕ} (C : CorrMat n) : C.val.IsSymm := C.posDef.isHermitian

/-- The $n \times n$ identity matrix is a correlation matrix. -/
@[expose] def CorrMat.one (n : ℕ) : CorrMat n where
  val := 1
  posDef := Matrix.PosDef.one
  diag_eq_one i := by simp

@[simp] theorem CorrMat.val_one (n : ℕ) : (CorrMat.one n).val = 1 := rfl

/-- Half-vectorization operator $\vecl(A) \in \mathbb{R}^{n(n-1)/2}$ extracting the strictly
below-diagonal entries of an $n \times n$ real matrix. -/
@[expose] def vecl {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Fin (strictLowerDim n) → ℝ :=
  fun k ↦ A ((strictLowerEquiv n).symm k).1.1 ((strictLowerEquiv n).symm k).1.2

/-- Definitional expansion of `vecl`. -/
theorem vecl_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    vecl A = fun k ↦ A ((strictLowerEquiv n).symm k).1.1 ((strictLowerEquiv n).symm k).1.2 :=
  rfl

/-- Coordinate evaluation of `vecl`. -/
@[simp] theorem vecl_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k : Fin (strictLowerDim n)) :
    vecl A k = A ((strictLowerEquiv n).symm k).1.1 ((strictLowerEquiv n).symm k).1.2 :=
  rfl

@[simp] theorem vecl_zero (n : ℕ) : vecl (0 : Matrix (Fin n) (Fin n) ℝ) = 0 := by
  ext k; simp

@[simp] theorem vecl_add {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    vecl (A + B) = vecl A + vecl B := by
  ext k; simp

@[simp] theorem vecl_sub {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    vecl (A - B) = vecl A - vecl B := by
  ext k; simp

@[simp] theorem vecl_smul {n : ℕ} (c : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    vecl (c • A) = c • vecl A := by
  ext k; simp

/-- Symmetric matrix reconstruction $A[x; z]$ with strictly lower-triangular vector
$z \in \mathbb{R}^{n(n-1)/2}$ and diagonal vector $x \in \mathbb{R}^n$. -/
@[expose] def symmWithDiag {n : ℕ} (z : Fin (strictLowerDim n) → ℝ) (x : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if hij : j < i then z (strictLowerEquiv n ⟨(i, j), hij⟩)
    else if hji : i < j then z (strictLowerEquiv n ⟨(j, i), hji⟩)
    else x i

/-- Definitional expansion of `symmWithDiag`. -/
theorem symmWithDiag_def {n : ℕ} (z : Fin (strictLowerDim n) → ℝ) (x : Fin n → ℝ) :
    symmWithDiag z x = Matrix.of fun i j ↦
      if hij : j < i then z (strictLowerEquiv n ⟨(i, j), hij⟩)
      else if hji : i < j then z (strictLowerEquiv n ⟨(j, i), hji⟩)
      else x i :=
  rfl

/-- Diagonal entry of `symmWithDiag z x`. -/
@[simp] theorem symmWithDiag_apply_diag {n : ℕ} (z : Fin (strictLowerDim n) → ℝ) (x : Fin n → ℝ)
    (i : Fin n) : symmWithDiag z x i i = x i := by
  simp [symmWithDiag]

/-- Strictly below-diagonal entry of `symmWithDiag z x`. -/
@[simp] theorem symmWithDiag_apply_of_lt {n : ℕ} (z : Fin (strictLowerDim n) → ℝ) (x : Fin n → ℝ)
    {i j : Fin n} (hij : j < i) :
    symmWithDiag z x i j = z (strictLowerEquiv n ⟨(i, j), hij⟩) := by
  simp [symmWithDiag, hij]

/-- Strictly above-diagonal entry of `symmWithDiag z x`. -/
@[simp] theorem symmWithDiag_apply_of_gt {n : ℕ} (z : Fin (strictLowerDim n) → ℝ) (x : Fin n → ℝ)
    {i j : Fin n} (hji : i < j) :
    symmWithDiag z x i j = z (strictLowerEquiv n ⟨(j, i), hji⟩) := by
  have hij : ¬ (j < i) := not_lt_of_gt hji
  simp [symmWithDiag, hij, hji]

/-- The matrix $A[x; z]$ is symmetric for all $z$ and $x$. -/
theorem isSymm_symmWithDiag {n : ℕ} (z : Fin (strictLowerDim n) → ℝ) (x : Fin n → ℝ) :
    (symmWithDiag z x).IsSymm := by
  ext i j
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [symmWithDiag_apply_of_gt z x hij, symmWithDiag_apply_of_lt z x hij]
  · simp
  · simp [symmWithDiag_apply_of_lt z x hji, symmWithDiag_apply_of_gt z x hji]

/-- Extracting $\vecl(A[x; z])$ recovers $z$. -/
@[simp] theorem vecl_symmWithDiag {n : ℕ} (z : Fin (strictLowerDim n) → ℝ) (x : Fin n → ℝ) :
    vecl (symmWithDiag z x) = z := by
  ext k
  have hk := ((strictLowerEquiv n).symm k).2
  rw [vecl_apply, symmWithDiag_apply_of_lt z x hk, Equiv.apply_symm_apply]

/-- Every symmetric real matrix $A$ decomposes uniquely as $A[\mathrm{diag}(A); \vecl(A)]$. -/
theorem symmWithDiag_vecl_diag {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) :
    symmWithDiag (vecl A) A.diag = A := by
  ext i j
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [symmWithDiag_apply_of_gt _ _ hij, vecl_apply]
    have hsym : A j i = A i j := congrFun (congrFun hA i) j
    simpa using hsym
  · simp
  · rw [symmWithDiag_apply_of_lt _ _ hji, vecl_apply]
    simp

/-- Two matrices $A[x_1; z_1]$ and $A[x_2; z_2]$ are equal iff $z_1 = z_2$ and $x_1 = x_2$. -/
theorem symmWithDiag_eq_iff {n : ℕ} {z₁ z₂ : Fin (strictLowerDim n) → ℝ} {x₁ x₂ : Fin n → ℝ} :
    symmWithDiag z₁ x₁ = symmWithDiag z₂ x₂ ↔ z₁ = z₂ ∧ x₁ = x₂ := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · simpa using congrArg vecl h
    · ext i
      simpa using congrFun (congrFun h i) i
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Shifting the diagonal by $u$ adds $\mathrm{diag}(u)$ to $A[x; z]$. -/
theorem symmWithDiag_add_diagonal {n : ℕ} (z : Fin (strictLowerDim n) → ℝ) (x u : Fin n → ℝ) :
    symmWithDiag z (x + u) = symmWithDiag z x + Matrix.diagonal u := by
  ext i j
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [hij, ne_of_lt hij]
  · simp
  · simp [hji, ne_of_gt hji]

/-- Shifting the diagonal by a constant $c \mathbf{1}$ adds $c I$ to $A[x; z]$. -/
theorem symmWithDiag_add_const {n : ℕ} (z : Fin (strictLowerDim n) → ℝ) (x : Fin n → ℝ) (c : ℝ) :
    symmWithDiag z (x + fun _ ↦ c) = symmWithDiag z x + c • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  rw [symmWithDiag_add_diagonal]
  congr 1
  ext i j
  by_cases hij : i = j <;> simp [hij]

/-- `symmWithDiag` is $\mathbb{R}$-linear in $(z, x)$. -/
theorem isLinearMap_symmWithDiag (n : ℕ) :
    IsLinearMap ℝ (fun p : (Fin (strictLowerDim n) → ℝ) × (Fin n → ℝ) ↦ symmWithDiag p.1 p.2) where
  map_add p q := by
    ext i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [hij]
    · simp
    · simp [hji]
  map_smul c p := by
    ext i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [hij]
    · simp
    · simp [hji]

/-- Linear map packaging of `symmWithDiag`. -/
@[expose] def symmWithDiagLinearMap (n : ℕ) :
    ((Fin (strictLowerDim n) → ℝ) × (Fin n → ℝ)) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  (isLinearMap_symmWithDiag n).mk' _

@[simp] theorem symmWithDiagLinearMap_apply (n : ℕ)
    (p : (Fin (strictLowerDim n) → ℝ) × (Fin n → ℝ)) :
    symmWithDiagLinearMap n p = symmWithDiag p.1 p.2 :=
  rfl

/-! ### Matrix Exponential, Matrix Logarithm, and the Generalized Fisher Transformation -/

/-- Matrix exponential $\exp(A)$ on $n \times n$ real matrices. -/
@[expose] def matExp {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  NormedSpace.exp A

/-- Definitional expansion of `matExp`. -/
theorem matExp_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : matExp A = NormedSpace.exp A := rfl

/-- Matrix logarithm $\log(C)$ on $n \times n$ real matrices via continuous functional calculus. -/
@[expose] def matLog {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  cfc Real.log C

/-- Definitional expansion of `matLog`. -/
theorem matLog_def {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) : matLog C = cfc Real.log C := rfl

/-- The exponential of a symmetric real matrix is symmetric. -/
theorem isSymm_matExp {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) :
    (matExp A).IsSymm := by
  have hH : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
  exact Matrix.isHermitian_iff_isSymm.mp hH.posDef_exp.isHermitian

/-- The exponential of a symmetric real matrix is positive definite. -/
theorem posDef_matExp {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) :
    (matExp A).PosDef :=
  (Matrix.isHermitian_iff_isSymm.mpr hA).posDef_exp

/-- The matrix logarithm of a positive definite real matrix is symmetric. -/
theorem isSymm_matLog {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} (_hC : C.PosDef) :
    (matLog C).IsSymm := by
  have hsa : IsSelfAdjoint (cfc Real.log C) := cfc_predicate Real.log C
  exact Matrix.isHermitian_iff_isSymm.mp (Matrix.isHermitian_iff_isSelfAdjoint.mpr hsa)

/-- $\log(\exp(A)) = A$ for symmetric real matrices $A$. -/
theorem matLog_matExp {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) :
    matLog (matExp A) = A :=
  (Matrix.isHermitian_iff_isSymm.mpr hA).cfc_log_exp

/-- $\exp(\log(C)) = C$ for positive definite real matrices $C$. -/
theorem matExp_matLog {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.PosDef) :
    matExp (matLog C) = C :=
  hC.exp_cfc_log

/-- The matrix exponential is a bijection from real symmetric matrices $\mathbb{S}_n$ onto real
positive definite matrices $\mathbb{S}_n^{++}$. -/
theorem bijective_matExp_symm (n : ℕ) :
    Function.Bijective
      (fun A : {A : Matrix (Fin n) (Fin n) ℝ // A.IsSymm} ↦
        (⟨matExp A.1, posDef_matExp A.2⟩ : {C : Matrix (Fin n) (Fin n) ℝ // C.PosDef})) := by
  refine ⟨?_, ?_⟩
  · intro A B h
    have h1 : matExp A.1 = matExp B.1 := congrArg Subtype.val h
    ext i j
    have h2 := congrArg matLog h1
    rw [matLog_matExp A.2, matLog_matExp B.2] at h2
    exact congrFun (congrFun h2 i) j
  · intro C
    refine ⟨⟨matLog C.1, isSymm_matLog C.2⟩, ?_⟩
    ext i j
    have h2 := matExp_matLog C.2
    exact congrFun (congrFun h2 i) j

/-- Every diagonal entry of $\exp(A)$ is strictly positive for symmetric $A$. -/
theorem matExp_diag_pos {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) (i : Fin n) :
    0 < (matExp A) i i := by
  have hpd := posDef_matExp hA
  exact hpd.diag_pos

/-- The generalized Fisher transformation $\gamma : \mathcal{C}_n \to \mathbb{R}^{n(n-1)/2}$,
$\gamma(C) = \vecl(\log C)$. -/
@[expose] def gft {n : ℕ} (C : CorrMat n) : Fin (strictLowerDim n) → ℝ :=
  vecl (matLog C.val)

/-- Definitional expansion of `gft`. -/
theorem gft_def {n : ℕ} (C : CorrMat n) : gft C = vecl (matLog C.val) := rfl

/-! ### Variational Objective, Log-Diagonal Residual, and Integral Hessian -/

/-- Variational objective $f(x) = \mathrm{tr}(e^{A[x; z]}) - \mathbf{1}' x$. -/
@[expose] def varObj {n : ℕ} (z : Fin (strictLowerDim n) → ℝ) (x : Fin n → ℝ) : ℝ :=
  (matExp (symmWithDiag z x)).trace - ∑ i, x i

/-- Definitional expansion of `varObj`. -/
theorem varObj_def {n : ℕ} (z : Fin (strictLowerDim n) → ℝ) (x : Fin n → ℝ) :
    varObj z x = (matExp (symmWithDiag z x)).trace - ∑ i, x i :=
  rfl

/-- Log-diagonal residual $\ell(x) = \log \mathrm{diag}(e^{A[x; z]})$. -/
@[expose] def logDiagResidual {n : ℕ} (z : Fin (strictLowerDim n) → ℝ) (x : Fin n → ℝ) :
    Fin n → ℝ :=
  fun i ↦ Real.log ((matExp (symmWithDiag z x)) i i)

/-- Definitional expansion of `logDiagResidual`. -/
theorem logDiagResidual_def {n : ℕ} (z : Fin (strictLowerDim n) → ℝ) (x : Fin n → ℝ) :
    logDiagResidual z x = fun i ↦ Real.log ((matExp (symmWithDiag z x)) i i) :=
  rfl

/-- Coordinate evaluation of `logDiagResidual`. -/
@[simp] theorem logDiagResidual_apply {n : ℕ} (z : Fin (strictLowerDim n) → ℝ) (x : Fin n → ℝ)
    (i : Fin n) :
    logDiagResidual z x i = Real.log ((matExp (symmWithDiag z x)) i i) :=
  rfl

/-- Exponentiating $\ell_i(x)$ recovers $(e^{A[x; z]})_{ii}$. -/
theorem exp_logDiagResidual_apply {n : ℕ} (z : Fin (strictLowerDim n) → ℝ) (x : Fin n → ℝ)
    (i : Fin n) :
    Real.exp (logDiagResidual z x i) = (matExp (symmWithDiag z x)) i i :=
  Real.exp_log (matExp_diag_pos (isSymm_symmWithDiag z x) i)

/-- $\ell(x) = 0$ if and only if $\mathrm{diag}(e^{A[x; z]}) = \mathbf{1}$. -/
theorem logDiagResidual_eq_zero_iff {n : ℕ} (z : Fin (strictLowerDim n) → ℝ) (x : Fin n → ℝ) :
    logDiagResidual z x = 0 ↔ ∀ i, (matExp (symmWithDiag z x)) i i = 1 := by
  constructor
  · intro h i
    have hi : logDiagResidual z x i = 0 := congrFun h i
    rw [← exp_logDiagResidual_apply z x i, hi, Real.exp_zero]
  · intro h
    ext i
    simp [logDiagResidual_apply, h i]

/-- Integral representation of the Hessian
$H(x) = \int_0^1 e^{s A[x; z]} \circ e^{(1-s) A[x; z]} \, ds$. -/
@[expose] def hessianMat {n : ℕ} (z : Fin (strictLowerDim n) → ℝ) (x : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    ∫ s in (0 : ℝ)..1, (matExp (s • symmWithDiag z x)) i j *
      (matExp ((1 - s) • symmWithDiag z x)) i j

/-- Definitional expansion of `hessianMat`. -/
theorem hessianMat_def {n : ℕ} (z : Fin (strictLowerDim n) → ℝ) (x : Fin n → ℝ) :
    hessianMat z x = Matrix.of fun i j ↦
      ∫ s in (0 : ℝ)..1, (matExp (s • symmWithDiag z x)) i j *
        (matExp ((1 - s) • symmWithDiag z x)) i j :=
  rfl

/-- Entrywise evaluation of `hessianMat`. -/
@[simp] theorem hessianMat_apply {n : ℕ} (z : Fin (strictLowerDim n) → ℝ) (x : Fin n → ℝ)
    (i j : Fin n) :
    hessianMat z x i j =
      ∫ s in (0 : ℝ)..1, (matExp (s • symmWithDiag z x)) i j *
        (matExp ((1 - s) • symmWithDiag z x)) i j :=
  rfl

/-- The Hessian matrix $H(x)$ is symmetric. -/
theorem isSymm_hessianMat {n : ℕ} (z : Fin (strictLowerDim n) → ℝ) (x : Fin n → ℝ) :
    (hessianMat z x).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, hessianMat_apply]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  have hs1 : (matExp (s • symmWithDiag z x)).IsSymm :=
    isSymm_matExp ((isSymm_symmWithDiag z x).smul s)
  have hs2 : (matExp ((1 - s) • symmWithDiag z x)).IsSymm :=
    isSymm_matExp ((isSymm_symmWithDiag z x).smul (1 - s))
  rw [hs1.apply i j, hs2.apply i j]

/-- Bregman-type Lyapunov decrease functional
$V(x) = \sum_{i=1}^n (e^{\ell_i(x)} - 1 - \ell_i(x))$. -/
@[expose] def descentLyapunov {n : ℕ} (z : Fin (strictLowerDim n) → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i, (Real.exp (logDiagResidual z x i) - 1 - logDiagResidual z x i)

/-- Definitional expansion of `descentLyapunov`. -/
theorem descentLyapunov_def {n : ℕ} (z : Fin (strictLowerDim n) → ℝ) (x : Fin n → ℝ) :
    descentLyapunov z x = ∑ i, (Real.exp (logDiagResidual z x i) - 1 - logDiagResidual z x i) :=
  rfl

/-- $V(x) \ge 0$ for all $x \in \mathbb{R}^n$. -/
theorem descentLyapunov_nonneg {n : ℕ} (z : Fin (strictLowerDim n) → ℝ) (x : Fin n → ℝ) :
    0 ≤ descentLyapunov z x := by
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have h := Real.add_one_le_exp (logDiagResidual z x i)
  linarith

/-- $V(x) = 0$ if and only if $\mathrm{diag}(e^{A[x; z]}) = \mathbf{1}$. -/
theorem descentLyapunov_eq_zero_iff {n : ℕ} (z : Fin (strictLowerDim n) → ℝ) (x : Fin n → ℝ) :
    descentLyapunov z x = 0 ↔ ∀ i, (matExp (symmWithDiag z x)) i i = 1 := by
  rw [← logDiagResidual_eq_zero_iff, descentLyapunov_def,
    Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ by
      have h := Real.add_one_le_exp (logDiagResidual z x i); linarith]
  constructor
  · intro h
    ext i
    have hi := h i (Finset.mem_univ i)
    have hle := Real.add_one_le_exp (logDiagResidual z x i)
    by_contra hne
    have hlt : logDiagResidual z x i + 1 < Real.exp (logDiagResidual z x i) :=
      lt_of_le_of_ne hle (fun heq ↦ hne (by
        have hsq : Real.exp (logDiagResidual z x i) = logDiagResidual z x i + 1 := heq.symm
        by_contra hne0
        have hstrict := Real.add_one_lt_exp hne0
        linarith))
    linarith
  · intro h i _
    have hi : logDiagResidual z x i = 0 := congrFun h i
    rw [hi]
    simp

end Papers.arxiv_2609_19028
