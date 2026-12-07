module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Collin Wittenstein, Vincent Marks, Mario
   Ricchiuto, Hendrik Ranocha, "GPU-Accelerated Energy-Conserving Methods for the
   Two-Dimensional Hyperbolized Serre-Green-Naghdi Equations", arXiv:2601.02540 (v2),
   https://arxiv.org/abs/2601.02540. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.SummationByParts.Operator
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.LinearAlgebra.Matrix.PosDef.Kronecker

import Mathlib.Tactic.Ring

/-!
# Summation-by-Parts Operators in One and Multiple Space Dimensions

Formalization of Section 2.2 of `arXiv:2601.02540v2`:

1. **One-dimensional derivative accuracy and SBP operators**
   (`Hyp_SGN_2D__arXiv.tex:391-422`, Definition 2.1 and Definition 2.2):
   monomial accuracy of order $p$ for $i$-th derivative matrices (`IsAccurateDerivMatrix`),
   consistency (`IsConsistentDerivMatrix`), endpoint vectors $\boldsymbol{e}_L, \boldsymbol{e}_R$
   and boundary matrix $\boldsymbol{e}_R \boldsymbol{e}_R^T - \boldsymbol{e}_L \boldsymbol{e}_L^T$
   bridged to `NumericalAnalysis.SummationByParts.sbpBoundaryOp`, non-periodic and periodic
   first-derivative SBP operators (`IsFirstDerivSBPOperator`, `IsPeriodicFirstDerivSBPOperator`),
   discrete integration by parts, and compatibility with
   `NumericalAnalysis.SummationByParts.IsFSBPOperator`.
2. **Multidimensional and Kronecker tensor-product SBP operators**
   (`Hyp_SGN_2D__arXiv.tex:428-471`, Definition 2.3):
   multidimensional SBP operators on $\Omega \subseteq \mathbb{R}^d$ (`IsMultidimSBPOperator`),
   discrete divergence identity, one-dimensional specialization on $[x_{\min}, x_{\max}]$, and
   two-dimensional periodic SBP operator tuples (`IsPeriodic2DSBPOperator`) with Kronecker
   tensor-product liftings from 1D operators.

## Main declarations

- `Papers.arxiv_2601_02540.IsAccurateDerivMatrix`,
  `Papers.arxiv_2601_02540.IsConsistentDerivMatrix`
- `Papers.arxiv_2601_02540.leftEndpointVec`, `Papers.arxiv_2601_02540.rightEndpointVec`,
  `Papers.arxiv_2601_02540.sbpEndpointMatrix`,
  `Papers.arxiv_2601_02540.sbpEndpointMatrix_eq_sbpBoundaryOp`
- `Papers.arxiv_2601_02540.IsFirstDerivSBPOperator`,
  `Papers.arxiv_2601_02540.IsPeriodicFirstDerivSBPOperator`
- `Papers.arxiv_2601_02540.IsMultidimSBPOperator`,
  `Papers.arxiv_2601_02540.IsPeriodic2DSBPOperator`
- `Papers.arxiv_2601_02540.kronecker_sbp_first`,
  `Papers.arxiv_2601_02540.kronecker_sbp_second`,
  `Papers.arxiv_2601_02540.isPeriodic2DSBPOperator_kronecker`

## Source correspondence

- `Hyp_SGN_2D__arXiv.tex:391-397` (Definition 2.1): `IsAccurateDerivMatrix`,
  `IsConsistentDerivMatrix`, `isAccurateDerivMatrix_iff_polynomial`,
  `isConsistentDerivMatrix_one_iff`.
- `Hyp_SGN_2D__arXiv.tex:399-422` (Definition 2.2): `leftEndpointVec`,
  `rightEndpointVec`, `sbpEndpointMatrix`, `sbpEndpointMatrix_eq_sbpBoundaryOp`,
  `IsFirstDerivSBPOperator`, `IsPeriodicFirstDerivSBPOperator`,
  `IsFirstDerivSBPOperator.discrete_ibp`, `IsPeriodicFirstDerivSBPOperator.discrete_ibp`,
  `isFirstDerivSBPOperator_of_isFSBPOperator`.
- `Hyp_SGN_2D__arXiv.tex:428-471` (Definition 2.3): `IsMultidimSBPOperator`,
  `IsMultidimSBPOperator.discrete_divergence`, `multidim_1D_boundary_reduction`,
  `IsPeriodic2DSBPOperator`, `kronecker_sbp_first`, `kronecker_sbp_second`,
  `isPeriodic2DSBPOperator_kronecker`.
-/

public section

namespace Papers.arxiv_2601_02540

open Matrix MeasureTheory
open scoped Kronecker
open NumericalAnalysis.SummationByParts (boundaryMatrix boundaryRestriction
  IsFSBPOperator sbpBoundaryOp)

/-! ### Section 2.2: Derivative Accuracy and 1D Summation-by-Parts Operators -/

/-- A matrix $D^{(i)} \in \mathbb{R}^{N \times N}$ is a $p$-th order accurate $i$-th derivative
matrix on a grid $x \in \mathbb{R}^N$ if for every integer $k \in \{0, \dots, p\}$,
$D^{(i)} x^k = k(k - 1)\cdots(k - i + 1) x^{k - i}$ with $x^0 = \mathbf{1}$ and
$0 \cdot x^{k - i} = \mathbf{0}$. -/
def IsAccurateDerivMatrix {N : ℕ} (x : Fin N → ℝ) (i p : ℕ) (D : Matrix (Fin N) (Fin N) ℝ) :
    Prop :=
  ∀ k ≤ p, D *ᵥ (fun j ↦ (x j) ^ k) = fun j ↦ (Nat.descFactorial k i : ℝ) * (x j) ^ (k - i)

@[simp, grind =]
theorem isAccurateDerivMatrix_iff {N : ℕ} (x : Fin N → ℝ) (i p : ℕ)
    (D : Matrix (Fin N) (Fin N) ℝ) :
    IsAccurateDerivMatrix x i p D ↔
      ∀ k ≤ p,
        D *ᵥ (fun j ↦ (x j) ^ k) = fun j ↦ (Nat.descFactorial k i : ℝ) * (x j) ^ (k - i) := by
  rfl

/-- Lowering the polynomial accuracy threshold preserves `IsAccurateDerivMatrix`. -/
theorem IsAccurateDerivMatrix.mono {N : ℕ} {x : Fin N → ℝ} {i p q : ℕ}
    {D : Matrix (Fin N) (Fin N) ℝ} (h : IsAccurateDerivMatrix x i p D) (hq : q ≤ p) :
    IsAccurateDerivMatrix x i q D := by
  exact fun k hk ↦ h k (hk.trans hq)

/-- Monomial accuracy of order $p$ for the $i$-th derivative coincides with exactness on the
iterated polynomial derivative $\partial_X^i (X^k)$ for all $k \le p$. -/
theorem isAccurateDerivMatrix_iff_polynomial {N : ℕ} (x : Fin N → ℝ) (i p : ℕ)
    (D : Matrix (Fin N) (Fin N) ℝ) :
    IsAccurateDerivMatrix x i p D ↔
      ∀ k ≤ p, D *ᵥ (fun j ↦ (x j) ^ k) =
        fun j ↦ (Polynomial.derivative^[i] (Polynomial.X ^ k : Polynomial ℝ)).eval (x j) := by
  simp only [isAccurateDerivMatrix_iff, Polynomial.iterate_derivative_X_pow_eq_natCast_mul,
    Polynomial.eval_mul, Polynomial.eval_natCast, Polynomial.eval_pow, Polynomial.eval_X]

/-- An $i$-th derivative matrix $D^{(i)}$ on a grid $x$ is consistent if it is $p$-th order
accurate for some $p \in \mathbb{N}$ ($p \ge 0$). -/
def IsConsistentDerivMatrix {N : ℕ} (x : Fin N → ℝ) (i : ℕ) (D : Matrix (Fin N) (Fin N) ℝ) :
    Prop :=
  ∃ p : ℕ, IsAccurateDerivMatrix x i p D

@[simp, grind =]
theorem isConsistentDerivMatrix_iff {N : ℕ} (x : Fin N → ℝ) (i : ℕ)
    (D : Matrix (Fin N) (Fin N) ℝ) :
    IsConsistentDerivMatrix x i D ↔ ∃ p : ℕ, IsAccurateDerivMatrix x i p D := by
  rfl

/-- Any $p$-th order accurate $i$-th derivative matrix is consistent. -/
theorem IsAccurateDerivMatrix.isConsistentDerivMatrix {N : ℕ} {x : Fin N → ℝ} {i p : ℕ}
    {D : Matrix (Fin N) (Fin N) ℝ} (h : IsAccurateDerivMatrix x i p D) :
    IsConsistentDerivMatrix x i D := by
  exact ⟨p, h⟩

/-- Consistency of $D^{(i)}$ is equivalent to $0$-th order monomial accuracy. -/
theorem isConsistentDerivMatrix_iff_zero {N : ℕ} (x : Fin N → ℝ) (i : ℕ)
    (D : Matrix (Fin N) (Fin N) ℝ) :
    IsConsistentDerivMatrix x i D ↔ IsAccurateDerivMatrix x i 0 D := by
  exact ⟨fun ⟨p, hp⟩ ↦ hp.mono (Nat.zero_le p), fun h0 ↦ ⟨0, h0⟩⟩

/-- For a first-derivative matrix ($i = 1$), consistency holds iff $D \mathbf{1} = 0$. -/
theorem isConsistentDerivMatrix_one_iff {N : ℕ} (x : Fin N → ℝ)
    (D : Matrix (Fin N) (Fin N) ℝ) :
    IsConsistentDerivMatrix x 1 D ↔ D *ᵥ 1 = 0 := by
  rw [isConsistentDerivMatrix_iff_zero, isAccurateDerivMatrix_iff]
  constructor
  · intro h
    simpa [Pi.one_def, Pi.zero_def] using h 0 le_rfl
  · intro h k hk
    obtain rfl : k = 0 := Nat.le_zero.mp hk
    simpa [Pi.one_def, Pi.zero_def] using h

/-- Left boundary indicator vector $\boldsymbol{e}_L = (1, 0, \dots, 0)^T \in \mathbb{R}^N$. -/
def leftEndpointVec (N : ℕ) : Fin N → ℝ :=
  fun j ↦ if j.1 = 0 then 1 else 0

@[simp, grind =]
theorem leftEndpointVec_apply (N : ℕ) (j : Fin N) :
    leftEndpointVec N j = if j.1 = 0 then 1 else 0 := by rfl

/-- Right boundary indicator vector $\boldsymbol{e}_R = (0, \dots, 0, 1)^T \in \mathbb{R}^N$. -/
def rightEndpointVec (N : ℕ) : Fin N → ℝ :=
  fun j ↦ if j.1 = N - 1 then 1 else 0

@[simp, grind =]
theorem rightEndpointVec_apply (N : ℕ) (j : Fin N) :
    rightEndpointVec N j = if j.1 = N - 1 then 1 else 0 := by rfl

/-- One-dimensional SBP boundary matrix
$\boldsymbol{e}_R \boldsymbol{e}_R^T - \boldsymbol{e}_L \boldsymbol{e}_L^T \in
\mathbb{R}^{N \times N}$. -/
def sbpEndpointMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  vecMulVec (rightEndpointVec N) (rightEndpointVec N) -
    vecMulVec (leftEndpointVec N) (leftEndpointVec N)

@[simp, grind =]
theorem sbpEndpointMatrix_apply (N : ℕ) (i j : Fin N) :
    sbpEndpointMatrix N i j =
      rightEndpointVec N i * rightEndpointVec N j - leftEndpointVec N i * leftEndpointVec N j := by
  rfl

/-- Exact bridge between $\boldsymbol{e}_R \boldsymbol{e}_R^T - \boldsymbol{e}_L \boldsymbol{e}_L^T$
and `NumericalAnalysis.SummationByParts.sbpBoundaryOp` on any $N$-node grid. -/
theorem sbpEndpointMatrix_eq_sbpBoundaryOp (N : ℕ) :
    sbpEndpointMatrix N = sbpBoundaryOp N := by
  ext i j
  rw [sbpEndpointMatrix_apply, NumericalAnalysis.SummationByParts.sbpBoundaryOp_def,
    Matrix.mul_apply, Fin.sum_univ_two]
  simp [Matrix.mul_apply, Fin.sum_univ_two]
  split_ifs <;> ring

/-- The 1D SBP boundary matrix
$\boldsymbol{e}_R \boldsymbol{e}_R^T - \boldsymbol{e}_L \boldsymbol{e}_L^T$
is diagonal for every $N \in \mathbb{N}$. -/
theorem sbpEndpointMatrix_isDiag (N : ℕ) : (sbpEndpointMatrix N).IsDiag := by
  intro i j hij
  simp only [sbpEndpointMatrix_apply, rightEndpointVec_apply, leftEndpointVec_apply]
  have hval : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
  split_ifs <;> first | omega | ring

/-- A non-periodic one-dimensional first-derivative SBP operator consists of a monotone grid $x$,
a consistent first-derivative matrix $D$, and a symmetric positive-definite mass matrix $M$
satisfying
$M D + D^T M = \boldsymbol{e}_R \boldsymbol{e}_R^T - \boldsymbol{e}_L \boldsymbol{e}_L^T$. -/
def IsFirstDerivSBPOperator {N : ℕ} (x : Fin N → ℝ) (D M : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  Monotone x ∧ IsConsistentDerivMatrix x 1 D ∧ M.IsSymm ∧ M.PosDef ∧
    M * D + Dᵀ * M = sbpEndpointMatrix N

@[simp, grind =]
theorem isFirstDerivSBPOperator_iff {N : ℕ} (x : Fin N → ℝ) (D M : Matrix (Fin N) (Fin N) ℝ) :
    IsFirstDerivSBPOperator x D M ↔
      Monotone x ∧ IsConsistentDerivMatrix x 1 D ∧ M.IsSymm ∧ M.PosDef ∧
        M * D + Dᵀ * M = sbpEndpointMatrix N := by rfl

theorem IsFirstDerivSBPOperator.monotone {N : ℕ} {x : Fin N → ℝ}
    {D M : Matrix (Fin N) (Fin N) ℝ} (h : IsFirstDerivSBPOperator x D M) : Monotone x := by
  exact h.1

theorem IsFirstDerivSBPOperator.consistent {N : ℕ} {x : Fin N → ℝ}
    {D M : Matrix (Fin N) (Fin N) ℝ} (h : IsFirstDerivSBPOperator x D M) :
    IsConsistentDerivMatrix x 1 D := by exact h.2.1

theorem IsFirstDerivSBPOperator.isSymm {N : ℕ} {x : Fin N → ℝ}
    {D M : Matrix (Fin N) (Fin N) ℝ} (h : IsFirstDerivSBPOperator x D M) : M.IsSymm := by
  exact h.2.2.1

theorem IsFirstDerivSBPOperator.posDef {N : ℕ} {x : Fin N → ℝ}
    {D M : Matrix (Fin N) (Fin N) ℝ} (h : IsFirstDerivSBPOperator x D M) : M.PosDef := by
  exact h.2.2.2.1

theorem IsFirstDerivSBPOperator.sbp_eq {N : ℕ} {x : Fin N → ℝ}
    {D M : Matrix (Fin N) (Fin N) ℝ} (h : IsFirstDerivSBPOperator x D M) :
    M * D + Dᵀ * M = sbpEndpointMatrix N := by exact h.2.2.2.2

/-- Discrete integration-by-parts identity
$u^T M D v + u^T D^T M v = u_N v_N - u_1 v_1$ for a 1D first-derivative SBP operator. -/
theorem IsFirstDerivSBPOperator.discrete_ibp {N : ℕ} {x : Fin N → ℝ}
    {D M : Matrix (Fin N) (Fin N) ℝ} (h : IsFirstDerivSBPOperator x D M) (hN : 0 < N)
    (u v : Fin N → ℝ) :
    u ⬝ᵥ (M *ᵥ (D *ᵥ v)) + u ⬝ᵥ (Dᵀ *ᵥ (M *ᵥ v)) =
      u ⟨N - 1, by omega⟩ * v ⟨N - 1, by omega⟩ - u ⟨0, hN⟩ * v ⟨0, hN⟩ := by
  have lhs_eq :
      u ⬝ᵥ (M *ᵥ (D *ᵥ v)) + u ⬝ᵥ (Dᵀ *ᵥ (M *ᵥ v)) =
        u ⬝ᵥ ((M * D + Dᵀ * M) *ᵥ v) := by
    rw [Matrix.add_mulVec, dotProduct_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  rw [lhs_eq, h.sbp_eq, sbpEndpointMatrix_eq_sbpBoundaryOp,
    NumericalAnalysis.SummationByParts.sbpBoundaryOp_dotProduct_mulVec,
    NumericalAnalysis.SummationByParts.boundary_bilinear_eq hN]

/-- Every diagonal-norm function-space SBP operator `IsFSBPOperator` on a monotone grid whose
function space contains constants is a 1D first-derivative SBP operator with mass matrix
`Matrix.diagonal p`. -/
theorem isFirstDerivSBPOperator_of_isFSBPOperator {N : ℕ} {F : Submodule ℝ (ℝ → ℝ)}
    {x p : Fin N → ℝ} {D : Matrix (Fin N) (Fin N) ℝ} (hx : Monotone x)
    (hF : IsFSBPOperator F x p D) (h1 : (fun _ : ℝ ↦ (1 : ℝ)) ∈ F) :
    IsFirstDerivSBPOperator x D (Matrix.diagonal p) := by
  refine ⟨hx, ?_, Matrix.isSymm_diagonal p, Matrix.posDef_diagonal_iff.mpr hF.weight_pos, ?_⟩
  · rw [isConsistentDerivMatrix_one_iff]
    exact hF.mulVec_one_eq_zero h1
  · have hsbp := hF.sbp_eq
    rw [NumericalAnalysis.SummationByParts.stiffnessMatrix_def] at hsbp
    rw [Matrix.transpose_mul, Matrix.diagonal_transpose] at hsbp
    rw [sbpEndpointMatrix_eq_sbpBoundaryOp]
    exact hsbp

/-- A periodic one-dimensional first-derivative SBP operator consists of a monotone grid $x$,
a consistent first-derivative matrix $D$, and a symmetric positive-definite mass matrix $M$
satisfying $M D + D^T M = 0$. -/
def IsPeriodicFirstDerivSBPOperator {N : ℕ} (x : Fin N → ℝ)
    (D M : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  Monotone x ∧ IsConsistentDerivMatrix x 1 D ∧ M.IsSymm ∧ M.PosDef ∧ M * D + Dᵀ * M = 0

@[simp, grind =]
theorem isPeriodicFirstDerivSBPOperator_iff {N : ℕ} (x : Fin N → ℝ)
    (D M : Matrix (Fin N) (Fin N) ℝ) :
    IsPeriodicFirstDerivSBPOperator x D M ↔
      Monotone x ∧ IsConsistentDerivMatrix x 1 D ∧ M.IsSymm ∧ M.PosDef ∧ M * D + Dᵀ * M = 0 := by
  rfl

theorem IsPeriodicFirstDerivSBPOperator.monotone {N : ℕ} {x : Fin N → ℝ}
    {D M : Matrix (Fin N) (Fin N) ℝ} (h : IsPeriodicFirstDerivSBPOperator x D M) : Monotone x := by
  exact h.1

theorem IsPeriodicFirstDerivSBPOperator.consistent {N : ℕ} {x : Fin N → ℝ}
    {D M : Matrix (Fin N) (Fin N) ℝ} (h : IsPeriodicFirstDerivSBPOperator x D M) :
    IsConsistentDerivMatrix x 1 D := by exact h.2.1

theorem IsPeriodicFirstDerivSBPOperator.isSymm {N : ℕ} {x : Fin N → ℝ}
    {D M : Matrix (Fin N) (Fin N) ℝ} (h : IsPeriodicFirstDerivSBPOperator x D M) : M.IsSymm := by
  exact h.2.2.1

theorem IsPeriodicFirstDerivSBPOperator.posDef {N : ℕ} {x : Fin N → ℝ}
    {D M : Matrix (Fin N) (Fin N) ℝ} (h : IsPeriodicFirstDerivSBPOperator x D M) : M.PosDef := by
  exact h.2.2.2.1

theorem IsPeriodicFirstDerivSBPOperator.sbp_eq {N : ℕ} {x : Fin N → ℝ}
    {D M : Matrix (Fin N) (Fin N) ℝ} (h : IsPeriodicFirstDerivSBPOperator x D M) :
    M * D + Dᵀ * M = 0 := by exact h.2.2.2.2

/-- Discrete periodic integration-by-parts identity $u^T M D v + u^T D^T M v = 0$. -/
theorem IsPeriodicFirstDerivSBPOperator.discrete_ibp {N : ℕ} {x : Fin N → ℝ}
    {D M : Matrix (Fin N) (Fin N) ℝ} (h : IsPeriodicFirstDerivSBPOperator x D M)
    (u v : Fin N → ℝ) :
    u ⬝ᵥ (M *ᵥ (D *ᵥ v)) + u ⬝ᵥ (Dᵀ *ᵥ (M *ᵥ v)) = 0 := by
  have lhs_eq :
      u ⬝ᵥ (M *ᵥ (D *ᵥ v)) + u ⬝ᵥ (Dᵀ *ᵥ (M *ᵥ v)) =
        u ⬝ᵥ ((M * D + Dᵀ * M) *ᵥ v) := by
    rw [Matrix.add_mulVec, dotProduct_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  rw [lhs_eq, h.sbp_eq, Matrix.zero_mulVec, dotProduct_zero]

/-! ### Section 2.2: Multidimensional and 2D Tensor-Product SBP Operators -/

/-- A multidimensional SBP operator of polynomial order $p \in \mathbb{N}$ on a domain
$\Omega \subseteq \mathbb{R}^d$ with boundary surface measure $\sigma$ and outer unit normal field
$n_{\mathrm{out}}$ consists of volume nodes $X$, boundary nodes $X_B$ with unit normals $n_B$,
directional derivative matrices $D_j$, volume mass matrix $M$, boundary restriction/interpolation
matrix $R$, boundary mass matrix $B$, and boundary normal multiplication matrices $N_j$ satisfying:
1. $X_k \in \Omega$, $X_{B,b} \in \partial\Omega$, and $\sigma((\partial\Omega)^c) = 0$;
2. $D_j$ differentiates all $d$-variate polynomials of total degree $\le p$ exactly at $X$;
3. $M$ and $B$ are symmetric positive-definite;
4. $N_j = \mathrm{diag}(n_{B,\cdot,j})$ with $\|n_{B,b}\|_2^2 = 1$ and
   $\|n_{\mathrm{out}}\|_2^2 = 1$ $\sigma$-almost everywhere;
5. the boundary bilinear form $u^T R^T B N_j R v$ equals $\int_{\partial\Omega} u v n_j\,d\sigma$
   whenever $\deg(u v) \le p$;
6. the multidimensional SBP identity $M D_j + D_j^T M = R^T B N_j R$ holds for all $j$. -/
def IsMultidimSBPOperator {d : ℕ} {ι ιB : Type*} [Fintype ι]
    [Fintype ιB] [DecidableEq ιB]
    (Ω : Set (Fin d → ℝ)) (σ : Measure (Fin d → ℝ)) (nOut : (Fin d → ℝ) → Fin d → ℝ)
    (p : ℕ) (X : ι → Fin d → ℝ) (XB : ιB → Fin d → ℝ) (nB : ιB → Fin d → ℝ)
    (D : Fin d → Matrix ι ι ℝ) (M : Matrix ι ι ℝ) (R : Matrix ιB ι ℝ)
    (B : Matrix ιB ιB ℝ) (NB : Fin d → Matrix ιB ιB ℝ) : Prop :=
  (∀ k, X k ∈ Ω) ∧
  (∀ b, XB b ∈ frontier Ω) ∧
  σ (frontier Ω)ᶜ = 0 ∧
  (∀ (j : Fin d) (φ : MvPolynomial (Fin d) ℝ), φ.totalDegree ≤ p →
    D j *ᵥ (fun k ↦ MvPolynomial.eval (X k) φ) =
      fun k ↦ MvPolynomial.eval (X k) (MvPolynomial.pderiv j φ)) ∧
  M.IsSymm ∧ M.PosDef ∧
  B.IsSymm ∧ B.PosDef ∧
  (∀ b, ∑ j : Fin d, (nB b j) ^ 2 = 1) ∧
  (∀ᵐ q ∂σ, ∑ j : Fin d, (nOut q j) ^ 2 = 1) ∧
  (∀ j : Fin d, NB j = Matrix.diagonal (fun b ↦ nB b j)) ∧
  (∀ (j : Fin d) (φ ψ : MvPolynomial (Fin d) ℝ),
    (φ * ψ).totalDegree ≤ p →
      (fun k ↦ MvPolynomial.eval (X k) φ) ⬝ᵥ
          ((Rᵀ * B * NB j * R) *ᵥ (fun k ↦ MvPolynomial.eval (X k) ψ)) =
        ∫ q, MvPolynomial.eval q φ * MvPolynomial.eval q ψ * nOut q j ∂σ) ∧
  (∀ j : Fin d, M * D j + (D j)ᵀ * M = Rᵀ * B * NB j * R)

@[simp, grind =]
theorem isMultidimSBPOperator_iff {d : ℕ} {ι ιB : Type*} [Fintype ι]
    [Fintype ιB] [DecidableEq ιB]
    (Ω : Set (Fin d → ℝ)) (σ : Measure (Fin d → ℝ)) (nOut : (Fin d → ℝ) → Fin d → ℝ)
    (p : ℕ) (X : ι → Fin d → ℝ) (XB : ιB → Fin d → ℝ) (nB : ιB → Fin d → ℝ)
    (D : Fin d → Matrix ι ι ℝ) (M : Matrix ι ι ℝ) (R : Matrix ιB ι ℝ)
    (B : Matrix ιB ιB ℝ) (NB : Fin d → Matrix ιB ιB ℝ) :
    IsMultidimSBPOperator Ω σ nOut p X XB nB D M R B NB ↔
      (∀ k, X k ∈ Ω) ∧
      (∀ b, XB b ∈ frontier Ω) ∧
      σ (frontier Ω)ᶜ = 0 ∧
      (∀ (j : Fin d) (φ : MvPolynomial (Fin d) ℝ), φ.totalDegree ≤ p →
        D j *ᵥ (fun k ↦ MvPolynomial.eval (X k) φ) =
          fun k ↦ MvPolynomial.eval (X k) (MvPolynomial.pderiv j φ)) ∧
      M.IsSymm ∧ M.PosDef ∧
      B.IsSymm ∧ B.PosDef ∧
      (∀ b, ∑ j : Fin d, (nB b j) ^ 2 = 1) ∧
      (∀ᵐ q ∂σ, ∑ j : Fin d, (nOut q j) ^ 2 = 1) ∧
      (∀ j : Fin d, NB j = Matrix.diagonal (fun b ↦ nB b j)) ∧
      (∀ (j : Fin d) (φ ψ : MvPolynomial (Fin d) ℝ),
        (φ * ψ).totalDegree ≤ p →
          (fun k ↦ MvPolynomial.eval (X k) φ) ⬝ᵥ
              ((Rᵀ * B * NB j * R) *ᵥ (fun k ↦ MvPolynomial.eval (X k) ψ)) =
            ∫ q, MvPolynomial.eval q φ * MvPolynomial.eval q ψ * nOut q j ∂σ) ∧
      (∀ j : Fin d, M * D j + (D j)ᵀ * M = Rᵀ * B * NB j * R) := by rfl

theorem IsMultidimSBPOperator.isSymm_M {d : ℕ} {ι ιB : Type*} [Fintype ι]
    [Fintype ιB] [DecidableEq ιB]
    {Ω : Set (Fin d → ℝ)} {σ : Measure (Fin d → ℝ)} {nOut : (Fin d → ℝ) → Fin d → ℝ}
    {p : ℕ} {X : ι → Fin d → ℝ} {XB : ιB → Fin d → ℝ} {nB : ιB → Fin d → ℝ}
    {D : Fin d → Matrix ι ι ℝ} {M : Matrix ι ι ℝ} {R : Matrix ιB ι ℝ}
    {B : Matrix ιB ιB ℝ} {NB : Fin d → Matrix ιB ιB ℝ}
    (h : IsMultidimSBPOperator Ω σ nOut p X XB nB D M R B NB) : M.IsSymm := by
  exact h.2.2.2.2.1

theorem IsMultidimSBPOperator.posDef_M {d : ℕ} {ι ιB : Type*} [Fintype ι]
    [Fintype ιB] [DecidableEq ιB]
    {Ω : Set (Fin d → ℝ)} {σ : Measure (Fin d → ℝ)} {nOut : (Fin d → ℝ) → Fin d → ℝ}
    {p : ℕ} {X : ι → Fin d → ℝ} {XB : ιB → Fin d → ℝ} {nB : ιB → Fin d → ℝ}
    {D : Fin d → Matrix ι ι ℝ} {M : Matrix ι ι ℝ} {R : Matrix ιB ι ℝ}
    {B : Matrix ιB ιB ℝ} {NB : Fin d → Matrix ιB ιB ℝ}
    (h : IsMultidimSBPOperator Ω σ nOut p X XB nB D M R B NB) : M.PosDef := by
  exact h.2.2.2.2.2.1

theorem IsMultidimSBPOperator.sbp_eq {d : ℕ} {ι ιB : Type*} [Fintype ι]
    [Fintype ιB] [DecidableEq ιB]
    {Ω : Set (Fin d → ℝ)} {σ : Measure (Fin d → ℝ)} {nOut : (Fin d → ℝ) → Fin d → ℝ}
    {p : ℕ} {X : ι → Fin d → ℝ} {XB : ιB → Fin d → ℝ} {nB : ιB → Fin d → ℝ}
    {D : Fin d → Matrix ι ι ℝ} {M : Matrix ι ι ℝ} {R : Matrix ιB ι ℝ}
    {B : Matrix ιB ιB ℝ} {NB : Fin d → Matrix ιB ιB ℝ}
    (h : IsMultidimSBPOperator Ω σ nOut p X XB nB D M R B NB) (j : Fin d) :
    M * D j + (D j)ᵀ * M = Rᵀ * B * NB j * R := by
  exact h.2.2.2.2.2.2.2.2.2.2.2.2 j

/-- Discrete divergence theorem
$u^T M D_j v + u^T D_j^T M v = u^T R^T B N_j R v$ for any multidimensional SBP operator. -/
theorem IsMultidimSBPOperator.discrete_divergence {d : ℕ} {ι ιB : Type*}
    [Fintype ι] [Fintype ιB] [DecidableEq ιB]
    {Ω : Set (Fin d → ℝ)} {σ : Measure (Fin d → ℝ)} {nOut : (Fin d → ℝ) → Fin d → ℝ}
    {p : ℕ} {X : ι → Fin d → ℝ} {XB : ιB → Fin d → ℝ} {nB : ιB → Fin d → ℝ}
    {D : Fin d → Matrix ι ι ℝ} {M : Matrix ι ι ℝ} {R : Matrix ιB ι ℝ}
    {B : Matrix ιB ιB ℝ} {NB : Fin d → Matrix ιB ιB ℝ}
    (h : IsMultidimSBPOperator Ω σ nOut p X XB nB D M R B NB) (j : Fin d) (u v : ι → ℝ) :
    u ⬝ᵥ (M *ᵥ (D j *ᵥ v)) + u ⬝ᵥ ((D j)ᵀ *ᵥ (M *ᵥ v)) =
      u ⬝ᵥ ((Rᵀ * B * NB j * R) *ᵥ v) := by
  have lhs_eq :
      u ⬝ᵥ (M *ᵥ (D j *ᵥ v)) + u ⬝ᵥ ((D j)ᵀ *ᵥ (M *ᵥ v)) =
        u ⬝ᵥ ((M * D j + (D j)ᵀ * M) *ᵥ v) := by
    rw [Matrix.add_mulVec, dotProduct_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  rw [lhs_eq, h.sbp_eq j]

/-- In one space dimension, taking $B = \mathrm{diag}(1, 1) = I_2$,
$N = \mathrm{diag}(-1, 1)$, and $R = (\boldsymbol{e}_L, \boldsymbol{e}_R)^T$ yields
$B N = \mathrm{diag}(-1, 1)$ and $R^T B N R = \boldsymbol{e}_R \boldsymbol{e}_R^T -
\boldsymbol{e}_L \boldsymbol{e}_L^T$. -/
theorem multidim_1D_boundary_reduction (N : ℕ) :
    (1 : Matrix (Fin 2) (Fin 2) ℝ) * boundaryMatrix = boundaryMatrix ∧
      (boundaryRestriction N)ᵀ * (1 : Matrix (Fin 2) (Fin 2) ℝ) * boundaryMatrix *
        boundaryRestriction N = sbpEndpointMatrix N := by
  refine ⟨Matrix.one_mul _, ?_⟩
  rw [Matrix.mul_one, sbpEndpointMatrix_eq_sbpBoundaryOp,
    NumericalAnalysis.SummationByParts.sbpBoundaryOp_def]

/-- Two-dimensional periodic first-derivative SBP operator tuple $(D_x, D_y, M)$ with diagonal
symmetric positive-definite mass/norm matrix $M$, consistent directional derivatives
$D_x \mathbf{1} = 0$, $D_y \mathbf{1} = 0$, and periodic SBP identities
$M D_x + D_x^T M = 0$ and $M D_y + D_y^T M = 0$. -/
def IsPeriodic2DSBPOperator {ι : Type*} [Fintype ι]
    (Dx Dy M : Matrix ι ι ℝ) : Prop :=
  Dx *ᵥ 1 = 0 ∧ Dy *ᵥ 1 = 0 ∧ M.IsDiag ∧ M.IsSymm ∧ M.PosDef ∧
    M * Dx + Dxᵀ * M = 0 ∧ M * Dy + Dyᵀ * M = 0

@[simp, grind =]
theorem isPeriodic2DSBPOperator_iff {ι : Type*} [Fintype ι]
    (Dx Dy M : Matrix ι ι ℝ) :
    IsPeriodic2DSBPOperator Dx Dy M ↔
      Dx *ᵥ 1 = 0 ∧ Dy *ᵥ 1 = 0 ∧ M.IsDiag ∧ M.IsSymm ∧ M.PosDef ∧
        M * Dx + Dxᵀ * M = 0 ∧ M * Dy + Dyᵀ * M = 0 := by rfl

theorem IsPeriodic2DSBPOperator.isDiag {ι : Type*} [Fintype ι]
    {Dx Dy M : Matrix ι ι ℝ} (h : IsPeriodic2DSBPOperator Dx Dy M) : M.IsDiag := by
  exact h.2.2.1

theorem IsPeriodic2DSBPOperator.isSymm {ι : Type*} [Fintype ι]
    {Dx Dy M : Matrix ι ι ℝ} (h : IsPeriodic2DSBPOperator Dx Dy M) : M.IsSymm := by
  exact h.2.2.2.1

theorem IsPeriodic2DSBPOperator.posDef {ι : Type*} [Fintype ι]
    {Dx Dy M : Matrix ι ι ℝ} (h : IsPeriodic2DSBPOperator Dx Dy M) : M.PosDef := by
  exact h.2.2.2.2.1

theorem IsPeriodic2DSBPOperator.sbp_x {ι : Type*} [Fintype ι]
    {Dx Dy M : Matrix ι ι ℝ} (h : IsPeriodic2DSBPOperator Dx Dy M) :
    M * Dx + Dxᵀ * M = 0 := by
  exact h.2.2.2.2.2.1

theorem IsPeriodic2DSBPOperator.sbp_y {ι : Type*} [Fintype ι]
    {Dx Dy M : Matrix ι ι ℝ} (h : IsPeriodic2DSBPOperator Dx Dy M) :
    M * Dy + Dyᵀ * M = 0 := by
  exact h.2.2.2.2.2.2

private lemma transpose_kronecker {α β : Type*} (A : Matrix α α ℝ) (B : Matrix β β ℝ) :
    (A ⊗ₖ B)ᵀ = Aᵀ ⊗ₖ Bᵀ := by
  ext ⟨i1, i2⟩ ⟨j1, j2⟩
  rfl

/-- Kronecker SBP commutator identity along the first coordinate:
$(M_x \otimes M_y)(D_x \otimes I_y) + (D_x \otimes I_y)^T(M_x \otimes M_y) =
(M_x D_x + D_x^T M_x) \otimes M_y$. -/
theorem kronecker_sbp_first {Nx Ny : ℕ}
    (Dx Mx : Matrix (Fin Nx) (Fin Nx) ℝ) (My : Matrix (Fin Ny) (Fin Ny) ℝ) :
    (Mx ⊗ₖ My) * (Dx ⊗ₖ (1 : Matrix (Fin Ny) (Fin Ny) ℝ)) +
      (Dx ⊗ₖ (1 : Matrix (Fin Ny) (Fin Ny) ℝ))ᵀ * (Mx ⊗ₖ My) =
      (Mx * Dx + Dxᵀ * Mx) ⊗ₖ My := by
  rw [← Matrix.mul_kronecker_mul, transpose_kronecker, Matrix.transpose_one,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, ← Matrix.add_kronecker]

/-- Kronecker SBP commutator identity along the second coordinate:
$(M_x \otimes M_y)(I_x \otimes D_y) + (I_x \otimes D_y)^T(M_x \otimes M_y) =
M_x \otimes (M_y D_y + D_y^T M_y)$. -/
theorem kronecker_sbp_second {Nx Ny : ℕ}
    (Mx : Matrix (Fin Nx) (Fin Nx) ℝ) (Dy My : Matrix (Fin Ny) (Fin Ny) ℝ) :
    (Mx ⊗ₖ My) * ((1 : Matrix (Fin Nx) (Fin Nx) ℝ) ⊗ₖ Dy) +
      ((1 : Matrix (Fin Nx) (Fin Nx) ℝ) ⊗ₖ Dy)ᵀ * (Mx ⊗ₖ My) =
      Mx ⊗ₖ (My * Dy + Dyᵀ * My) := by
  rw [← Matrix.mul_kronecker_mul, transpose_kronecker, Matrix.transpose_one,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, ← Matrix.kronecker_add]

/-- Kronecker tensor-product extension of two 1D periodic first-derivative SBP operators with
diagonal mass matrices yields a 2D periodic SBP operator $(D_x \otimes I_y, I_x \otimes D_y,
M_x \otimes M_y)$. -/
theorem isPeriodic2DSBPOperator_kronecker {Nx Ny : ℕ}
    {x : Fin Nx → ℝ} {y : Fin Ny → ℝ}
    {Dx Mx : Matrix (Fin Nx) (Fin Nx) ℝ} {Dy My : Matrix (Fin Ny) (Fin Ny) ℝ}
    (hx : IsPeriodicFirstDerivSBPOperator x Dx Mx) (hMx : Mx.IsDiag)
    (hy : IsPeriodicFirstDerivSBPOperator y Dy My) (hMy : My.IsDiag) :
    IsPeriodic2DSBPOperator
      (Dx ⊗ₖ (1 : Matrix (Fin Ny) (Fin Ny) ℝ))
      ((1 : Matrix (Fin Nx) (Fin Nx) ℝ) ⊗ₖ Dy)
      (Mx ⊗ₖ My) := by
  have hDx1 : Dx *ᵥ 1 = 0 := (isConsistentDerivMatrix_one_iff x Dx).mp hx.consistent
  have hDy1 : Dy *ᵥ 1 = 0 := (isConsistentDerivMatrix_one_iff y Dy).mp hy.consistent
  refine ⟨?_, ?_, hMx.kronecker hMy, hx.isSymm.kronecker hy.isSymm,
    hx.posDef.kronecker hy.posDef, ?_, ?_⟩
  · ext ⟨ix, iy⟩
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Pi.one_apply, Pi.zero_apply, mul_one]
    have hrow : ∑ jx : Fin Nx, Dx ix jx = 0 := by
      simpa [Matrix.mulVec, dotProduct] using congr_fun hDx1 ix
    calc ∑ jx : Fin Nx, ∑ jy : Fin Ny, Dx ix jx * (if iy = jy then (1 : ℝ) else 0)
        = ∑ jx : Fin Nx, Dx ix jx := by simp
      _ = 0 := hrow
  · ext ⟨ix, iy⟩
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Pi.one_apply, Pi.zero_apply, mul_one]
    have hrow : ∑ jy : Fin Ny, Dy iy jy = 0 := by
      simpa [Matrix.mulVec, dotProduct] using congr_fun hDy1 iy
    calc ∑ jx : Fin Nx, ∑ jy : Fin Ny, (if ix = jx then (1 : ℝ) else 0) * Dy iy jy
        = ∑ jy : Fin Ny, Dy iy jy := by simp
      _ = 0 := hrow
  · rw [kronecker_sbp_first, hx.sbp_eq, Matrix.zero_kronecker]
  · rw [kronecker_sbp_second, hy.sbp_eq, Matrix.kronecker_zero]

end Papers.arxiv_2601_02540
