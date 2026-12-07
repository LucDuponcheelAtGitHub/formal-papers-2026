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

public import Papers.arxiv_2601_02540.PeriodicConservation

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Concrete Finite-Difference SBP Operators, SAT Evaluations, and Auxiliary Initialization

Formalization of the concrete second-order finite-difference summation-by-parts (FD-SBP)
operators, simultaneous approximation term (SAT) boundary evaluations, and discrete auxiliary
variable initialization of `arXiv:2601.02540v2` under standard Lean axioms: uniform 1D closed
grids, Fornberg 1D/2D periodic FD-SBP operators, Mattsson--Nordstrom reflecting FD-SBP operators
and 1D/2D boundary SAT evaluations, discrete auxiliary initialization, and a concrete $4 \times 4$
periodic non-stationary mass- and energy-conserving trajectory witness.

## Main declarations

- `Papers.arxiv_2601_02540.uniformGrid`, `Papers.arxiv_2601_02540.strictMono_uniformGrid`,
  `Papers.arxiv_2601_02540.isClosedGrid_uniformGrid`
- `Papers.arxiv_2601_02540.fornbergPeriodicDiff`,
  `Papers.arxiv_2601_02540.fornbergPeriodicMass`,
  `Papers.arxiv_2601_02540.fornbergPeriodic_sbp_eq`,
  `Papers.arxiv_2601_02540.isPeriodicFirstDerivSBPOperator_fornberg`,
  `Papers.arxiv_2601_02540.fornbergPeriodicDiff_interior_quadratic_exact`,
  `Papers.arxiv_2601_02540.isPeriodic2DSBPOperator_fornberg2D`
- `Papers.arxiv_2601_02540.mattssonNordstromDiff`,
  `Papers.arxiv_2601_02540.mattssonNordstromWeights`,
  `Papers.arxiv_2601_02540.mattssonNordstromMass`,
  `Papers.arxiv_2601_02540.isAccurateDerivMatrix_mattssonNordstrom`,
  `Papers.arxiv_2601_02540.mattssonNordstromDiff_interior_quadratic_exact`,
  `Papers.arxiv_2601_02540.mattssonNordstrom_sbp_eq`,
  `Papers.arxiv_2601_02540.isFirstDerivSBPOperator_mattssonNordstrom`,
  `Papers.arxiv_2601_02540.mattssonNordstrom2D_reflectingSAT_x_apply`,
  `Papers.arxiv_2601_02540.mattssonNordstrom2D_reflectingSAT_y_apply`
- `Papers.arxiv_2601_02540.initializedAuxiliaryW`,
  `Papers.arxiv_2601_02540.nonHydrostaticMomSplit_self`,
  `Papers.arxiv_2601_02540.exists_fornberg2D_periodic_sgn_trajectory`,
  `Papers.arxiv_2601_02540.exists_concrete_4x4_periodic_sgn_solution`

## Source correspondence

- `Hyp_SGN_2D__arXiv.tex:881-932` (Remark 4.4): `uniformGrid`,
  `fornbergPeriodicDiff`, `fornbergPeriodicMass`, `isPeriodicFirstDerivSBPOperator_fornberg`,
  `isPeriodic2DSBPOperator_fornberg2D`, `mattssonNordstromDiff`, `mattssonNordstromWeights`,
  `mattssonNordstromMass`, `isFirstDerivSBPOperator_mattssonNordstrom`,
  `mattssonNordstrom2D_reflectingSAT_x_apply`, `mattssonNordstrom2D_reflectingSAT_y_apply`.
- `Hyp_SGN_2D__arXiv.tex:1063-1065` (Eq. (6.1)): `initializedAuxiliaryW`,
  `sgnPressure_self`, `dEdeta_self`, `nonHydrostaticMomSplit_self`,
  `exists_fornberg2D_periodic_sgn_trajectory`, `exists_concrete_4x4_periodic_sgn_solution`.
-/

public section

namespace Papers.arxiv_2601_02540

open Matrix
open scoped Kronecker
open NumericalAnalysis.SummationByParts (boundaryMatrix boundaryRestriction IsClosedGrid
  sbpBoundaryOp)

/-! ### Uniform One-Dimensional Grids -/

/-- Uniform one-dimensional $N$-node grid $x_i = x_{\min} + i \Delta x$ for $i \in \{0, \dots,
N - 1\}$. -/
def uniformGrid (xMin dx : ℝ) (N : ℕ) : Fin N → ℝ := fun i ↦ xMin + (i.1 : ℝ) * dx

theorem uniformGrid_def (xMin dx : ℝ) (N : ℕ) :
    uniformGrid xMin dx N = fun i ↦ xMin + (i.1 : ℝ) * dx := by rfl

@[simp, grind =]
theorem uniformGrid_apply (xMin dx : ℝ) (N : ℕ) (i : Fin N) :
    uniformGrid xMin dx N i = xMin + (i.1 : ℝ) * dx := by rfl

/-- Strict monotonicity of `uniformGrid xMin dx N` for positive grid spacing $\Delta x > 0$. -/
theorem strictMono_uniformGrid {xMin dx : ℝ} (hdx : 0 < dx) (N : ℕ) :
    StrictMono (uniformGrid xMin dx N) := fun i j hij ↦ by
  simp only [uniformGrid_apply]
  linarith [mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij : (i.1 : ℝ) < (j.1 : ℝ)) hdx]

/-- Monotonicity of `uniformGrid xMin dx N` for nonnegative grid spacing $\Delta x \ge 0$. -/
theorem monotone_uniformGrid {xMin dx : ℝ} (hdx : 0 ≤ dx) (N : ℕ) :
    Monotone (uniformGrid xMin dx N) := fun i j hij ↦ by
  simp only [uniformGrid_apply]
  linarith [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij : (i.1 : ℝ) ≤ (j.1 : ℝ)) hdx]

/-- On $N \ge 2$ nodes with $\Delta x > 0$, `uniformGrid xMin dx N` forms a closed SBP grid on
$[x_{\min}, x_{\min} + (N - 1)\Delta x]$. -/
theorem isClosedGrid_uniformGrid (xMin : ℝ) {dx : ℝ} {N : ℕ} (hN : 2 ≤ N) (hdx : 0 < dx) :
    IsClosedGrid xMin (xMin + ((N - 1 : ℕ) : ℝ) * dx) (uniformGrid xMin dx N) :=
  (NumericalAnalysis.SummationByParts.isClosedGrid_iff _ _ _).mpr
    ⟨hN, strictMono_uniformGrid hdx N, by simp [uniformGrid_apply], by simp [uniformGrid_apply]⟩

private lemma sum_eq_add_of_pair {α : Type*} [Fintype α] (f : α → ℝ)
    (a b : α) (hab : a ≠ b) (hzero : ∀ x, x ≠ a → x ≠ b → f x = 0) :
    ∑ x : α, f x = f a + f b := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ {a, b}), Finset.sum_pair hab]
  intro x _ hx
  rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
  exact hzero x hx.1 hx.2

private lemma add_one_mod_eq {N a : ℕ} (ha : a < N) :
    (a + 1) % N = if a + 1 = N then 0 else a + 1 := by
  split_ifs with h
  · rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

private def periodicPrev {N : ℕ} (hN : 1 ≤ N) (i : Fin N) : Fin N :=
  ⟨if i.1 = 0 then N - 1 else i.1 - 1, by
    split_ifs
    · omega
    · exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩

/-! ### Concrete Second-Order Periodic FD-SBP Operator (Fornberg) -/

/-- Second-order accurate central finite-difference periodic first-derivative matrix on $N$
uniformly spaced nodes with spacing $\Delta x$, having entries $\pm \frac{1}{2\Delta x}$ on the
cyclic super- and sub-diagonals. -/
noncomputable def fornbergPeriodicDiff (N : ℕ) (dx : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    if (i.1 + 1) % N = j.1 then 1 / (2 * dx)
    else if (j.1 + 1) % N = i.1 then -(1 / (2 * dx)) else 0

theorem fornbergPeriodicDiff_def (N : ℕ) (dx : ℝ) :
    fornbergPeriodicDiff N dx = Matrix.of fun i j ↦
      if (i.1 + 1) % N = j.1 then 1 / (2 * dx)
      else if (j.1 + 1) % N = i.1 then -(1 / (2 * dx)) else 0 := by rfl

@[simp, grind =]
theorem fornbergPeriodicDiff_apply (N : ℕ) (dx : ℝ) (i j : Fin N) :
    fornbergPeriodicDiff N dx i j =
      if (i.1 + 1) % N = j.1 then 1 / (2 * dx)
      else if (j.1 + 1) % N = i.1 then -(1 / (2 * dx)) else 0 := by rfl

/-- Uniform periodic mass matrix $M = \Delta x \, \mathrm{diag}(1, \dots, 1)$ associated with
`fornbergPeriodicDiff`. -/
def fornbergPeriodicMass (N : ℕ) (dx : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal (fun _ : Fin N ↦ dx)

theorem fornbergPeriodicMass_def (N : ℕ) (dx : ℝ) :
    fornbergPeriodicMass N dx = Matrix.diagonal (fun _ : Fin N ↦ dx) := by rfl

@[simp, grind =]
theorem fornbergPeriodicMass_apply (N : ℕ) (dx : ℝ) (i j : Fin N) :
    fornbergPeriodicMass N dx i j = if i = j then dx else 0 := by
  simp [fornbergPeriodicMass, Matrix.diagonal_apply]

/-- `fornbergPeriodicMass` is a diagonal matrix. -/
theorem fornbergPeriodicMass_isDiag (N : ℕ) (dx : ℝ) : (fornbergPeriodicMass N dx).IsDiag :=
  Matrix.isDiag_diagonal _

/-- `fornbergPeriodicMass` is a symmetric matrix. -/
theorem fornbergPeriodicMass_isSymm (N : ℕ) (dx : ℝ) : (fornbergPeriodicMass N dx).IsSymm :=
  Matrix.isSymm_diagonal _

/-- `fornbergPeriodicMass N dx` is positive-definite whenever $\Delta x > 0$. -/
theorem fornbergPeriodicMass_posDef (N : ℕ) {dx : ℝ} (hdx : 0 < dx) :
    (fornbergPeriodicMass N dx).PosDef := Matrix.posDef_diagonal_iff.mpr fun _ ↦ hdx

private lemma fornberg_step_disjoint {N : ℕ} (hN : 3 ≤ N) (i j : Fin N) :
    ¬ ((i.1 + 1) % N = j.1 ∧ (j.1 + 1) % N = i.1) := by
  rw [add_one_mod_eq i.2, add_one_mod_eq j.2]; have hi := i.2; have hj := j.2; split_ifs <;> omega

/-- Every diagonal entry of `fornbergPeriodicDiff N dx` vanishes when $N \ge 2$. -/
theorem fornbergPeriodicDiff_diag {N : ℕ} (hN : 2 ≤ N) (dx : ℝ) (i : Fin N) :
    fornbergPeriodicDiff N dx i i = 0 := by
  rw [fornbergPeriodicDiff_apply, add_one_mod_eq i.2]; have hi := i.2
  split_ifs <;> first | omega | rfl

/-- Skew-symmetry $D_x^T = -D_x$ of `fornbergPeriodicDiff N dx` for $N \ge 3$. -/
theorem fornbergPeriodicDiff_transpose {N : ℕ} (hN : 3 ≤ N) (dx : ℝ) :
    (fornbergPeriodicDiff N dx)ᵀ = -fornbergPeriodicDiff N dx := by
  ext i j; simp only [Matrix.transpose_apply, Matrix.neg_apply, fornbergPeriodicDiff_apply]
  have hdisj := fornberg_step_disjoint hN i j
  split_ifs with h1 h2
  · exact absurd ⟨h2, h1⟩ hdisj
  all_goals ring

private lemma fornbergPeriodicDiff_mulVec_apply {N : ℕ} (hN : 3 ≤ N) (dx : ℝ)
    (u : Fin N → ℝ) (i : Fin N) :
    (fornbergPeriodicDiff N dx *ᵥ u) i =
      (1 / (2 * dx)) * u ⟨(i.1 + 1) % N, Nat.mod_lt _ (by omega)⟩ -
        (1 / (2 * dx)) * u (periodicPrev (by omega) i) := by
  let jPos : Fin N := ⟨(i.1 + 1) % N, Nat.mod_lt _ (by omega)⟩
  let jNeg : Fin N := periodicPrev (by omega) i
  have hjPos : (i.1 + 1) % N = jPos.1 := rfl
  have hjNeg : (jNeg.1 + 1) % N = i.1 := by
    rw [add_one_mod_eq jNeg.2]; dsimp [jNeg, periodicPrev]; have hi := i.2; split_ifs <;> omega
  have hne : jPos ≠ jNeg := fun hEq ↦
    fornberg_step_disjoint hN i jPos ⟨hjPos, by simpa [hEq] using hjNeg⟩
  simp only [Matrix.mulVec, dotProduct]; rw [sum_eq_add_of_pair _ jPos jNeg hne]
  · have h1 : fornbergPeriodicDiff N dx i jPos = 1 / (2 * dx) := by
      rw [fornbergPeriodicDiff_apply, ite_eq_left_iff.mpr fun h ↦ absurd hjPos h]
    have h2 : fornbergPeriodicDiff N dx i jNeg = -(1 / (2 * dx)) := by
      have hnot : (i.1 + 1) % N ≠ jNeg.1 := fun h ↦ fornberg_step_disjoint hN i jNeg ⟨h, hjNeg⟩
      rw [fornbergPeriodicDiff_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hnot,
        ite_eq_left_iff.mpr fun h ↦ absurd hjNeg h]
    rw [h1, h2]; ring
  · intro x hxPos hxNeg
    have hnot1 : (i.1 + 1) % N ≠ x.1 := fun h ↦ hxPos (Fin.ext h.symm)
    have hnot2 : (x.1 + 1) % N ≠ i.1 := by
      intro h; apply hxNeg; ext; rw [add_one_mod_eq x.2] at h
      dsimp [jNeg, periodicPrev]; have hx := x.2; split_ifs at h ⊢ <;> omega
    rw [fornbergPeriodicDiff_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hnot1,
      ite_eq_right_iff.mpr fun h ↦ absurd h hnot2, zero_mul]

/-- `fornbergPeriodicDiff N dx` annihilates the constant ones vector for $N \ge 3$. -/
theorem fornbergPeriodicDiff_mulVec_one {N : ℕ} (hN : 3 ≤ N) (dx : ℝ) :
    fornbergPeriodicDiff N dx *ᵥ 1 = 0 := by ext i; rw [fornbergPeriodicDiff_mulVec_apply hN]; simp

/-- Periodic SBP identity $M D_x + D_x^T M = 0$ for `fornbergPeriodicMass` and
`fornbergPeriodicDiff` on $N \ge 3$ nodes. -/
theorem fornbergPeriodic_sbp_eq {N : ℕ} (hN : 3 ≤ N) (dx : ℝ) :
    fornbergPeriodicMass N dx * fornbergPeriodicDiff N dx +
      (fornbergPeriodicDiff N dx)ᵀ * fornbergPeriodicMass N dx = 0 := by
  rw [fornbergPeriodicMass_def, ← Matrix.smul_eq_diagonal_mul, ← Matrix.smul_eq_mul_diagonal,
    fornbergPeriodicDiff_transpose hN, smul_neg, add_neg_cancel]

/-- On $N \ge 3$ uniform nodes with spacing $\Delta x > 0$, `fornbergPeriodicDiff` and
`fornbergPeriodicMass` form a 1D periodic first-derivative SBP operator. -/
theorem isPeriodicFirstDerivSBPOperator_fornberg (xMin : ℝ) {N : ℕ} {dx : ℝ}
    (hN : 3 ≤ N) (hdx : 0 < dx) :
    IsPeriodicFirstDerivSBPOperator (uniformGrid xMin dx N)
      (fornbergPeriodicDiff N dx) (fornbergPeriodicMass N dx) :=
  (isPeriodicFirstDerivSBPOperator_iff _ _ _).mpr ⟨monotone_uniformGrid hdx.le N,
    (isConsistentDerivMatrix_one_iff _ _).mpr (fornbergPeriodicDiff_mulVec_one hN dx),
    fornbergPeriodicMass_isSymm N dx, fornbergPeriodicMass_posDef N hdx,
    fornbergPeriodic_sbp_eq hN dx⟩

private lemma central_stencil_quadratic_exact (xMin : ℝ) {dx : ℝ} (hdx : dx ≠ 0)
    (m : ℕ) (hm : 1 ≤ m) {k : ℕ} (hk : k ≤ 2) :
    (1 / (2 * dx)) *
        ((xMin + ((m + 1 : ℕ) : ℝ) * dx) ^ k - (xMin + ((m - 1 : ℕ) : ℝ) * dx) ^ k) =
      (Nat.descFactorial k 1 : ℝ) * (xMin + (m : ℝ) * dx) ^ (k - 1) := by
  have hm_sub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm, Nat.cast_one]
  have hm_add : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by rw [Nat.cast_add, Nat.cast_one]
  rw [hm_sub, hm_add]
  rcases k with _ | _ | _ | k
  · simp
  · simp; field_simp [hdx]; ring
  · have hd : Nat.descFactorial 2 1 = 2 := by decide
    rw [hd]; simp; field_simp [hdx]; ring
  · omega

/-- Second-order interior polynomial exactness of `fornbergPeriodicDiff`: at every interior node
$0 < i < N - 1$ with $\Delta x \ne 0$, `fornbergPeriodicDiff` differentiates $1, x, x^2$
($k \le 2$) without error. -/
theorem fornbergPeriodicDiff_interior_quadratic_exact (xMin : ℝ) {N : ℕ} {dx : ℝ}
    (hdx : dx ≠ 0) {i : Fin N} (hi0 : 0 < i.1) (hiN : i.1 + 1 < N) {k : ℕ} (hk : k ≤ 2) :
    (fornbergPeriodicDiff N dx *ᵥ fun j ↦ (uniformGrid xMin dx N j) ^ k) i =
      (Nat.descFactorial k 1 : ℝ) * (uniformGrid xMin dx N i) ^ (k - 1) := by
  have hN : 3 ≤ N := by omega
  rw [fornbergPeriodicDiff_mulVec_apply hN]
  have hpos_idx : (⟨(i.1 + 1) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) = ⟨i.1 + 1, hiN⟩ :=
    Fin.ext (Nat.mod_eq_of_lt hiN)
  have hneg_idx : periodicPrev (by omega) i = ⟨i.1 - 1, by omega⟩ := by
    ext; simp [periodicPrev, hi0.ne']
  rw [hpos_idx, hneg_idx, ← mul_sub]
  simpa only [uniformGrid_apply] using central_stencil_quadratic_exact xMin hdx i.1 hi0 hk

/-- Kronecker tensor-product 2D periodic SBP operator constructed from two 1D Fornberg periodic
operators on $N_x \ge 3$ and $N_y \ge 3$ uniform nodes with positive spacings $\Delta x, \Delta y
> 0$. -/
theorem isPeriodic2DSBPOperator_fornberg2D {Nx Ny : ℕ} {dx dy : ℝ}
    (hNx : 3 ≤ Nx) (hNy : 3 ≤ Ny) (hdx : 0 < dx) (hdy : 0 < dy) :
    IsPeriodic2DSBPOperator
      (fornbergPeriodicDiff Nx dx ⊗ₖ (1 : Matrix (Fin Ny) (Fin Ny) ℝ))
      ((1 : Matrix (Fin Nx) (Fin Nx) ℝ) ⊗ₖ fornbergPeriodicDiff Ny dy)
      (fornbergPeriodicMass Nx dx ⊗ₖ fornbergPeriodicMass Ny dy) :=
  isPeriodic2DSBPOperator_kronecker
    (isPeriodicFirstDerivSBPOperator_fornberg 0 hNx hdx) (fornbergPeriodicMass_isDiag Nx dx)
    (isPeriodicFirstDerivSBPOperator_fornberg 0 hNy hdy) (fornbergPeriodicMass_isDiag Ny dy)

/-! ### Concrete Second-Order Reflecting FD-SBP Operator (Mattsson--Nordstrom) and SATs -/

/-- Second-order interior / first-order boundary finite-difference first-derivative SBP matrix on
$N$ uniform nodes with spacing $\Delta x$ for non-periodic reflecting boundaries. -/
noncomputable def mattssonNordstromDiff (N : ℕ) (dx : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ (1 / (2 * dx)) *
    if i.1 = 0 then (if j.1 = 0 then -2 else if j.1 = 1 then 2 else 0)
    else if i.1 + 1 = N then (if j.1 + 2 = N then -2 else if j.1 + 1 = N then 2 else 0)
    else (if j.1 + 1 = i.1 then -1 else if i.1 + 1 = j.1 then 1 else 0)

theorem mattssonNordstromDiff_def (N : ℕ) (dx : ℝ) :
    mattssonNordstromDiff N dx = Matrix.of fun i j ↦ (1 / (2 * dx)) *
      if i.1 = 0 then (if j.1 = 0 then -2 else if j.1 = 1 then 2 else 0)
      else if i.1 + 1 = N then (if j.1 + 2 = N then -2 else if j.1 + 1 = N then 2 else 0)
      else (if j.1 + 1 = i.1 then -1 else if i.1 + 1 = j.1 then 1 else 0) := by rfl

@[simp, grind =]
theorem mattssonNordstromDiff_apply (N : ℕ) (dx : ℝ) (i j : Fin N) :
    mattssonNordstromDiff N dx i j = (1 / (2 * dx)) *
      if i.1 = 0 then (if j.1 = 0 then -2 else if j.1 = 1 then 2 else 0)
      else if i.1 + 1 = N then (if j.1 + 2 = N then -2 else if j.1 + 1 = N then 2 else 0)
      else (if j.1 + 1 = i.1 then -1 else if i.1 + 1 = j.1 then 1 else 0) := by rfl

/-- Trapezoidal quadrature weights $(\frac{\Delta x}{2}, \Delta x, \dots, \Delta x,
\frac{\Delta x}{2})$ associated with `mattssonNordstromDiff`. -/
noncomputable def mattssonNordstromWeights (N : ℕ) (dx : ℝ) : Fin N → ℝ :=
  fun i ↦ if i.1 = 0 ∨ i.1 + 1 = N then dx / 2 else dx

theorem mattssonNordstromWeights_def (N : ℕ) (dx : ℝ) :
    mattssonNordstromWeights N dx = fun i ↦ if i.1 = 0 ∨ i.1 + 1 = N then dx / 2 else dx := by rfl

@[simp, grind =]
theorem mattssonNordstromWeights_apply (N : ℕ) (dx : ℝ) (i : Fin N) :
    mattssonNordstromWeights N dx i = if i.1 = 0 ∨ i.1 + 1 = N then dx / 2 else dx := by rfl

/-- Diagonal trapezoidal mass matrix $M = \Delta x \, \mathrm{diag}(\frac{1}{2}, 1, \dots, 1,
\frac{1}{2})$ associated with `mattssonNordstromDiff`. -/
noncomputable def mattssonNordstromMass (N : ℕ) (dx : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal (mattssonNordstromWeights N dx)

theorem mattssonNordstromMass_def (N : ℕ) (dx : ℝ) :
    mattssonNordstromMass N dx = Matrix.diagonal (mattssonNordstromWeights N dx) := by rfl

@[simp, grind =]
theorem mattssonNordstromMass_apply (N : ℕ) (dx : ℝ) (i j : Fin N) :
    mattssonNordstromMass N dx i j = if i = j then mattssonNordstromWeights N dx i else 0 := by
  simp [mattssonNordstromMass, Matrix.diagonal_apply]

/-- `mattssonNordstromMass` is a diagonal matrix. -/
theorem mattssonNordstromMass_isDiag (N : ℕ) (dx : ℝ) : (mattssonNordstromMass N dx).IsDiag :=
  Matrix.isDiag_diagonal _

/-- `mattssonNordstromMass` is a symmetric matrix. -/
theorem mattssonNordstromMass_isSymm (N : ℕ) (dx : ℝ) : (mattssonNordstromMass N dx).IsSymm :=
  Matrix.isSymm_diagonal _

/-- `mattssonNordstromMass N dx` is positive-definite whenever $\Delta x > 0$. -/
theorem mattssonNordstromMass_posDef (N : ℕ) {dx : ℝ} (hdx : 0 < dx) :
    (mattssonNordstromMass N dx).PosDef := by
  rw [mattssonNordstromMass_def, Matrix.posDef_diagonal_iff]
  intro i; rw [mattssonNordstromWeights_apply]; split_ifs <;> linarith

private lemma mattssonNordstromDiff_mulVec_zero {N : ℕ} (hN : 2 ≤ N) (dx : ℝ)
    (u : Fin N → ℝ) {i : Fin N} (hi0 : i.1 = 0) :
    (mattssonNordstromDiff N dx *ᵥ u) i =
      (1 / (2 * dx)) * (-2 * u ⟨0, by omega⟩ + 2 * u ⟨1, by omega⟩) := by
  let j0 : Fin N := ⟨0, by omega⟩; let j1 : Fin N := ⟨1, by omega⟩
  have hne : j0 ≠ j1 := fun h ↦ by simpa [j0, j1] using congr_arg Fin.val h
  simp only [Matrix.mulVec, dotProduct]; rw [sum_eq_add_of_pair _ j0 j1 hne]
  · simp [mattssonNordstromDiff_apply, hi0, j0, j1]; ring
  · intro x hx0 hx1
    have h0 : x.1 ≠ 0 := fun h ↦ hx0 (Fin.ext h); have h1 : x.1 ≠ 1 := fun h ↦ hx1 (Fin.ext h)
    simp [mattssonNordstromDiff_apply, hi0, h0, h1]

private lemma mattssonNordstromDiff_mulVec_last {N : ℕ} (hN : 2 ≤ N) (dx : ℝ)
    (u : Fin N → ℝ) {i : Fin N} (hiN : i.1 + 1 = N) :
    (mattssonNordstromDiff N dx *ᵥ u) i =
      (1 / (2 * dx)) * (-2 * u ⟨N - 2, by omega⟩ + 2 * u ⟨N - 1, by omega⟩) := by
  let jL : Fin N := ⟨N - 2, by omega⟩; let jR : Fin N := ⟨N - 1, by omega⟩
  have hne : jL ≠ jR := fun h ↦ by have hv := congr_arg Fin.val h; dsimp [jL, jR] at hv; omega
  have hi0 : i.1 ≠ 0 := by omega
  simp only [Matrix.mulVec, dotProduct]; rw [sum_eq_add_of_pair _ jL jR hne]
  · have hL : jL.1 + 2 = N := by dsimp [jL]; omega
    have hR2 : jR.1 + 2 ≠ N := by dsimp [jR]; omega
    have hR1 : jR.1 + 1 = N := by dsimp [jR]; omega
    simp [mattssonNordstromDiff_apply, hi0, hiN, hL, hR2, hR1]; ring
  · intro x hxL hxR
    have hL : x.1 + 2 ≠ N := fun h ↦ hxL (Fin.ext (by dsimp [jL]; omega))
    have hR : x.1 + 1 ≠ N := fun h ↦ hxR (Fin.ext (by dsimp [jR]; omega))
    simp [mattssonNordstromDiff_apply, hi0, hiN, hL, hR]

private lemma mattssonNordstromDiff_mulVec_interior {N : ℕ} (dx : ℝ)
    (u : Fin N → ℝ) {i : Fin N} (hi0 : 0 < i.1) (hiN : i.1 + 1 < N) :
    (mattssonNordstromDiff N dx *ᵥ u) i =
      (1 / (2 * dx)) * (u ⟨i.1 + 1, hiN⟩ - u ⟨i.1 - 1, by omega⟩) := by
  let jNeg : Fin N := ⟨i.1 - 1, by omega⟩; let jPos : Fin N := ⟨i.1 + 1, hiN⟩
  have hne : jNeg ≠ jPos := fun h ↦ by
    have hv := congr_arg Fin.val h; dsimp [jNeg, jPos] at hv; omega
  have hi0' : i.1 ≠ 0 := hi0.ne'; have hiN' : i.1 + 1 ≠ N := hiN.ne
  simp only [Matrix.mulVec, dotProduct]; rw [sum_eq_add_of_pair _ jNeg jPos hne]
  · rw [mattssonNordstromDiff_apply, mattssonNordstromDiff_apply]
    simp only [hi0', hiN', ↓reduceIte]
    have hNeg1 : jNeg.1 + 1 = i.1 := by dsimp [jNeg]; omega
    have hPos1 : jPos.1 + 1 ≠ i.1 := by dsimp [jPos]; omega
    simp only [hNeg1, hPos1, show i.1 + 1 = jPos.1 from rfl, ↓reduceIte]; ring
  · intro x hxNeg hxPos
    have h1 : x.1 + 1 ≠ i.1 := fun h ↦ hxNeg (Fin.ext (by dsimp [jNeg]; omega))
    have h2 : i.1 + 1 ≠ x.1 := fun h ↦ hxPos (Fin.ext h.symm)
    rw [mattssonNordstromDiff_apply]; simp [hi0', hiN', h1, h2]

/-- Global first-order polynomial accuracy of `mattssonNordstromDiff`: on $N \ge 2$ uniform nodes
with $\Delta x \ne 0$, `mattssonNordstromDiff` differentiates $\{1, x\}$ ($k \le 1$) without
error at every node including both boundaries. -/
theorem isAccurateDerivMatrix_mattssonNordstrom (xMin : ℝ) {N : ℕ} {dx : ℝ}
    (hN : 2 ≤ N) (hdx : dx ≠ 0) :
    IsAccurateDerivMatrix (uniformGrid xMin dx N) 1 1 (mattssonNordstromDiff N dx) := by
  rw [isAccurateDerivMatrix_iff]; intro k hk; ext i
  by_cases hi0 : i.1 = 0
  · rw [mattssonNordstromDiff_mulVec_zero hN dx _ hi0]
    rcases k with _ | _ | k
    · simp
    · simp [uniformGrid_apply]; field_simp [hdx]; ring
    · omega
  · by_cases hiN : i.1 + 1 = N
    · rw [mattssonNordstromDiff_mulVec_last hN dx _ hiN]
      have hN2 : ((N - 2 : ℕ) : ℝ) = (N : ℝ) - 2 := by rw [Nat.cast_sub hN, Nat.cast_ofNat]
      have hN1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
      rcases k with _ | _ | k
      · simp
      · simp [uniformGrid_apply, hN2, hN1]; field_simp [hdx]; ring
      · omega
    · have hi0_pos : 0 < i.1 := Nat.pos_of_ne_zero hi0
      have hiN_lt : i.1 + 1 < N := by have := i.2; omega
      rw [mattssonNordstromDiff_mulVec_interior dx _ hi0_pos hiN_lt]
      simpa only [uniformGrid_apply] using
        central_stencil_quadratic_exact xMin hdx i.1 hi0_pos (hk.trans (by decide))

/-- Second-order interior polynomial exactness of `mattssonNordstromDiff`: at every interior node
$0 < i < N - 1$ with $\Delta x \ne 0$, `mattssonNordstromDiff` differentiates $1, x, x^2$
($k \le 2$) without error. -/
theorem mattssonNordstromDiff_interior_quadratic_exact (xMin : ℝ) {N : ℕ} {dx : ℝ}
    (hdx : dx ≠ 0) {i : Fin N} (hi0 : 0 < i.1) (hiN : i.1 + 1 < N) {k : ℕ} (hk : k ≤ 2) :
    (mattssonNordstromDiff N dx *ᵥ fun j ↦ (uniformGrid xMin dx N j) ^ k) i =
      (Nat.descFactorial k 1 : ℝ) * (uniformGrid xMin dx N i) ^ (k - 1) := by
  rw [mattssonNordstromDiff_mulVec_interior dx _ hi0 hiN]
  simpa only [uniformGrid_apply] using central_stencil_quadratic_exact xMin hdx i.1 hi0 hk

private lemma mattssonNordstrom_stiffness_apply {N : ℕ} (hN : 2 ≤ N) {dx : ℝ} (hdx : dx ≠ 0)
    (i j : Fin N) :
    (mattssonNordstromMass N dx * mattssonNordstromDiff N dx) i j =
      (if i.1 = 0 ∧ j.1 = 0 then -(1 / 2 : ℝ)
       else if i.1 + 1 = N ∧ j.1 + 1 = N then (1 / 2 : ℝ) else 0) +
      (if i.1 + 1 = j.1 then (1 / 2 : ℝ) else if j.1 + 1 = i.1 then -(1 / 2 : ℝ) else 0) := by
  rw [mattssonNordstromMass_def, Matrix.diagonal_mul, mattssonNordstromWeights_apply,
    mattssonNordstromDiff_apply]
  have hi := i.2; have hj := j.2; split_ifs <;> first | omega | (field_simp [hdx]; ring)

/-- SBP identity $M D_x + D_x^T M = \boldsymbol{e}_R \boldsymbol{e}_R^T -
\boldsymbol{e}_L \boldsymbol{e}_L^T$ for `mattssonNordstromMass` and `mattssonNordstromDiff` on
$N \ge 2$ nodes with $\Delta x \ne 0$. -/
theorem mattssonNordstrom_sbp_eq {N : ℕ} (hN : 2 ≤ N) {dx : ℝ} (hdx : dx ≠ 0) :
    mattssonNordstromMass N dx * mattssonNordstromDiff N dx +
      (mattssonNordstromDiff N dx)ᵀ * mattssonNordstromMass N dx = sbpEndpointMatrix N := by
  have htr : (mattssonNordstromDiff N dx)ᵀ * mattssonNordstromMass N dx =
      (mattssonNordstromMass N dx * mattssonNordstromDiff N dx)ᵀ := by
    rw [Matrix.transpose_mul, (mattssonNordstromMass_isSymm N dx).eq]
  rw [htr, sbpEndpointMatrix_eq_sbpBoundaryOp]; ext i j
  rw [Matrix.add_apply, Matrix.transpose_apply, mattssonNordstrom_stiffness_apply hN hdx i j,
    mattssonNordstrom_stiffness_apply hN hdx j i,
    NumericalAnalysis.SummationByParts.sbpBoundaryOp_apply_of_two_le hN i j]
  simp only [Fin.ext_iff]; have hi := i.2; have hj := j.2; split_ifs <;> first | omega | ring

/-- On $N \ge 2$ uniform nodes with spacing $\Delta x > 0$, `mattssonNordstromDiff` and
`mattssonNordstromMass` form a 1D non-periodic first-derivative SBP operator. -/
theorem isFirstDerivSBPOperator_mattssonNordstrom (xMin : ℝ) {N : ℕ} {dx : ℝ}
    (hN : 2 ≤ N) (hdx : 0 < dx) :
    IsFirstDerivSBPOperator (uniformGrid xMin dx N)
      (mattssonNordstromDiff N dx) (mattssonNordstromMass N dx) :=
  (isFirstDerivSBPOperator_iff _ _ _).mpr ⟨monotone_uniformGrid hdx.le N,
    (isAccurateDerivMatrix_mattssonNordstrom xMin hN hdx.ne').isConsistentDerivMatrix,
    mattssonNordstromMass_isSymm N dx, mattssonNordstromMass_posDef N hdx,
    mattssonNordstrom_sbp_eq hN hdx.ne'⟩

private lemma mattssonNordstromWeights_ne_zero {N : ℕ} {dx : ℝ} (hdx : dx ≠ 0) (i : Fin N) :
    mattssonNordstromWeights N dx i ≠ 0 := by
  rw [mattssonNordstromWeights_apply]; split_ifs
  · exact div_ne_zero hdx two_ne_zero
  · exact hdx

private lemma inv_diagonal_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℝ}
    (hd : ∀ k, d k ≠ 0) :
    (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun k ↦ (d k)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_; rw [Matrix.diagonal_mul_diagonal]; ext k l
  by_cases hkl : k = l
  · subst hkl; simp [mul_inv_cancel₀ (hd k)]
  · simp [hkl]

/-- Pointwise evaluation of the 1D reflecting-wall SAT penalty
$M^{-1} R^T B N R(\boldsymbol{f})$ for `mattssonNordstromMass` on $N \ge 2$ nodes with
$\Delta x \ne 0$. -/
theorem mattssonNordstrom_reflectingSAT_1D_apply {N : ℕ} (hN : 2 ≤ N) {dx : ℝ} (hdx : dx ≠ 0)
    (flux : Fin N → ℝ) (i : Fin N) :
    reflectingSAT (mattssonNordstromMass N dx) (boundaryRestriction N) 1 boundaryMatrix flux i =
      if i.1 = 0 then -(2 / dx) * flux ⟨0, by omega⟩
      else if i.1 + 1 = N then (2 / dx) * flux ⟨N - 1, by omega⟩ else 0 := by
  rw [reflectingSAT_def, (multidim_1D_boundary_reduction N).2, mattssonNordstromMass_def,
    inv_diagonal_eq (mattssonNordstromWeights_ne_zero hdx), sbpEndpointMatrix_eq_sbpBoundaryOp,
    NumericalAnalysis.SummationByParts.sbpBoundaryOp_eq_diagonal hN, Matrix.diagonal_mul_diagonal,
    Matrix.mulVec_diagonal, mattssonNordstromWeights_apply]
  have hi := i.2
  by_cases hi0 : i.1 = 0
  · rw [congr_arg flux (Fin.ext hi0 : i = ⟨0, by omega⟩)]
    simp only [hi0, true_or, ↓reduceIte]; field_simp [hdx]
  · have hlast_iff : i.1 = N - 1 ↔ i.1 + 1 = N := by omega
    simp only [hlast_iff]
    by_cases hiN : i.1 + 1 = N
    · rw [congr_arg flux (Fin.ext (by dsimp; omega) : i = ⟨N - 1, by omega⟩)]
      simp only [hi0, hiN, or_true, ↓reduceIte]; field_simp [hdx]
    · simp [hi0, hiN]

private lemma mattssonNordstromMass2D_inv {Nx Ny : ℕ} {dx dy : ℝ} (hdx : dx ≠ 0) (hdy : dy ≠ 0) :
    (mattssonNordstromMass Nx dx ⊗ₖ mattssonNordstromMass Ny dy)⁻¹ =
      Matrix.diagonal (fun p : Fin Nx × Fin Ny ↦
        (mattssonNordstromWeights Nx dx p.1 * mattssonNordstromWeights Ny dy p.2)⁻¹) := by
  rw [mattssonNordstromMass_def, mattssonNordstromMass_def, Matrix.diagonal_kronecker_diagonal]
  exact inv_diagonal_eq fun p ↦ mul_ne_zero
    (mattssonNordstromWeights_ne_zero hdx p.1) (mattssonNordstromWeights_ne_zero hdy p.2)

/-- Pointwise evaluation of the 2D $x$-direction reflecting-wall SAT penalty
$(M^{-1} R^T B N_x R(\boldsymbol{h}\boldsymbol{u}))_{i, j}$ for $M = M_x \otimes M_y$, acting at
the left ($i = 0$) and right ($i = N_x - 1$) boundary nodes with factor $\mp \frac{2}{\Delta x}$. -/
theorem mattssonNordstrom2D_reflectingSAT_x_apply {Nx Ny : ℕ} {ιB : Type*} [Fintype ιB]
    (hNx : 2 ≤ Nx) {dx dy : ℝ} (hdx : dx ≠ 0) (hdy : dy ≠ 0)
    {R : Matrix ιB (Fin Nx × Fin Ny) ℝ} {B NxMat : Matrix ιB ιB ℝ}
    (hBx : Rᵀ * B * NxMat * R = sbpEndpointMatrix Nx ⊗ₖ mattssonNordstromMass Ny dy)
    (flux : Fin Nx × Fin Ny → ℝ) (i : Fin Nx) (j : Fin Ny) :
    reflectingSAT (mattssonNordstromMass Nx dx ⊗ₖ mattssonNordstromMass Ny dy)
        R B NxMat flux (i, j) =
      if i.1 = 0 then -(2 / dx) * flux (⟨0, by omega⟩, j)
      else if i.1 + 1 = Nx then (2 / dx) * flux (⟨Nx - 1, by omega⟩, j) else 0 := by
  rw [reflectingSAT_def, hBx, mattssonNordstromMass2D_inv hdx hdy,
    sbpEndpointMatrix_eq_sbpBoundaryOp,
    NumericalAnalysis.SummationByParts.sbpBoundaryOp_eq_diagonal hNx, mattssonNordstromMass_def,
    Matrix.diagonal_kronecker_diagonal, Matrix.diagonal_mul_diagonal, Matrix.mulVec_diagonal]
  dsimp only
  have hwy : mattssonNordstromWeights Ny dy j ≠ 0 := mattssonNordstromWeights_ne_zero hdy j
  rw [mattssonNordstromWeights_apply Nx dx i]; have hi := i.2
  by_cases hi0 : i.1 = 0
  · rw [congr_arg flux (Prod.ext (Fin.ext hi0) rfl : (i, j) = (⟨0, by omega⟩, j))]
    simp only [hi0, true_or, ↓reduceIte]; field_simp [hdx, hwy]
  · have hlast_iff : i.1 = Nx - 1 ↔ i.1 + 1 = Nx := by omega
    simp only [hlast_iff]
    by_cases hiN : i.1 + 1 = Nx
    · rw [congr_arg flux (Prod.ext (Fin.ext (by dsimp; omega)) rfl :
        (i, j) = (⟨Nx - 1, by omega⟩, j))]
      simp only [hi0, hiN, or_true, ↓reduceIte]; field_simp [hdx, hwy]
    · simp [hi0, hiN]

/-- Pointwise evaluation of the 2D $y$-direction reflecting-wall SAT penalty
$(M^{-1} R^T B N_y R(\boldsymbol{h}\boldsymbol{v}))_{i, j}$ for $M = M_x \otimes M_y$, acting at
the bottom ($j = 0$) and top ($j = N_y - 1$) boundary nodes with factor $\mp \frac{2}{\Delta y}$. -/
theorem mattssonNordstrom2D_reflectingSAT_y_apply {Nx Ny : ℕ} {ιB : Type*} [Fintype ιB]
    (hNy : 2 ≤ Ny) {dx dy : ℝ} (hdx : dx ≠ 0) (hdy : dy ≠ 0)
    {R : Matrix ιB (Fin Nx × Fin Ny) ℝ} {B NyMat : Matrix ιB ιB ℝ}
    (hBy : Rᵀ * B * NyMat * R = mattssonNordstromMass Nx dx ⊗ₖ sbpEndpointMatrix Ny)
    (flux : Fin Nx × Fin Ny → ℝ) (i : Fin Nx) (j : Fin Ny) :
    reflectingSAT (mattssonNordstromMass Nx dx ⊗ₖ mattssonNordstromMass Ny dy)
        R B NyMat flux (i, j) =
      if j.1 = 0 then -(2 / dy) * flux (i, ⟨0, by omega⟩)
      else if j.1 + 1 = Ny then (2 / dy) * flux (i, ⟨Ny - 1, by omega⟩) else 0 := by
  rw [reflectingSAT_def, hBy, mattssonNordstromMass2D_inv hdx hdy, mattssonNordstromMass_def,
    sbpEndpointMatrix_eq_sbpBoundaryOp,
    NumericalAnalysis.SummationByParts.sbpBoundaryOp_eq_diagonal hNy,
    Matrix.diagonal_kronecker_diagonal, Matrix.diagonal_mul_diagonal, Matrix.mulVec_diagonal]
  dsimp only
  have hwx : mattssonNordstromWeights Nx dx i ≠ 0 := mattssonNordstromWeights_ne_zero hdx i
  rw [mattssonNordstromWeights_apply Ny dy j]; have hj := j.2
  by_cases hj0 : j.1 = 0
  · rw [congr_arg flux (Prod.ext rfl (Fin.ext hj0) : (i, j) = (i, ⟨0, by omega⟩))]
    simp only [hj0, true_or, ↓reduceIte]; field_simp [hdy, hwx]
  · have hlast_iff : j.1 = Ny - 1 ↔ j.1 + 1 = Ny := by omega
    simp only [hlast_iff]
    by_cases hjN : j.1 + 1 = Ny
    · rw [congr_arg flux (Prod.ext rfl (Fin.ext (by dsimp; omega)) :
        (i, j) = (i, ⟨Ny - 1, by omega⟩))]
      simp only [hj0, hjN, or_true, ↓reduceIte]; field_simp [hdy, hwx]
    · simp [hj0, hjN]

/-! ### Discrete Auxiliary Variable Initialization and Concrete 2D Periodic Non-Vacuity -/

/-- Discrete initialization formula $\boldsymbol{w} = -\boldsymbol{h} \cdot (D_x \boldsymbol{u} +
D_y \boldsymbol{v}) + \frac{3}{2}(\boldsymbol{u} D_x \boldsymbol{b} + \boldsymbol{v} D_y
\boldsymbol{b})$ for the auxiliary vertical velocity of the hyperbolic SGN approximation. -/
noncomputable def initializedAuxiliaryW {ι : Type*} [Fintype ι]
    (Dx Dy : Matrix ι ι ℝ) (b h u v : ι → ℝ) : ι → ℝ :=
  -(h * (Dx *ᵥ u + Dy *ᵥ v)) + (3 / 2 : ℝ) • (u * (Dx *ᵥ b) + v * (Dy *ᵥ b))

theorem initializedAuxiliaryW_def {ι : Type*} [Fintype ι]
    (Dx Dy : Matrix ι ι ℝ) (b h u v : ι → ℝ) :
    initializedAuxiliaryW Dx Dy b h u v =
      -(h * (Dx *ᵥ u + Dy *ᵥ v)) + (3 / 2 : ℝ) • (u * (Dx *ᵥ b) + v * (Dy *ᵥ b)) := by rfl

@[simp, grind =]
theorem initializedAuxiliaryW_apply {ι : Type*} [Fintype ι]
    (Dx Dy : Matrix ι ι ℝ) (b h u v : ι → ℝ) (i : ι) :
    initializedAuxiliaryW Dx Dy b h u v i = -(h i * ((Dx *ᵥ u) i + (Dy *ᵥ v) i)) +
      (3 / 2 : ℝ) * (u i * (Dx *ᵥ b) i + v i * (Dy *ᵥ b) i) := by
  simp [initializedAuxiliaryW]; ring

/-- At initialized $\eta = h$ ($h \ne 0$), the non-hydrostatic pressure $p(h, h)$ vanishes. -/
theorem sgnPressure_self (lam : ℝ) {h : ℝ} (hh : h ≠ 0) : sgnPressure lam h h = 0 := by
  rw [sgnPressure_def, div_self hh, sub_self, mul_zero]

/-- At initialized $\boldsymbol{\eta} = \boldsymbol{h}$ ($h_i \ne 0$ for all $i$), the partial
derivative $\partial_{\boldsymbol{\eta}} \boldsymbol{E}$ vanishes identically. -/
theorem dEdeta_self {ι : Type*} (lam : ℝ) {h : ι → ℝ} (hh : ∀ i, h i ≠ 0) :
    dEdeta lam h h = 0 := by
  ext i; rw [dEdeta_apply, div_self (hh i), sub_self, mul_zero, Pi.zero_apply]

/-- At initialized $\boldsymbol{\eta} = \boldsymbol{h}$ ($h_i \ne 0$ for all $i$), the
non-hydrostatic momentum split operator `nonHydrostaticMomSplit lam D b h h` vanishes. -/
theorem nonHydrostaticMomSplit_self {ι : Type*} [Fintype ι] (lam : ℝ) (D : Matrix ι ι ℝ)
    (b : ι → ℝ) {h : ι → ℝ} (hh : ∀ i, h i ≠ 0) :
    nonHydrostaticMomSplit lam D b h h = 0 := by
  have hsq_div : h ^ 2 / h = h := by
    ext j; simp only [Pi.div_apply, Pi.pow_apply]; have hj := hh j; field_simp [hj]
  ext i
  rw [nonHydrostaticMomSplit_apply, hsq_div, div_self (pow_ne_zero 2 (hh i)), div_self (hh i)]
  simp only [Pi.zero_apply]; ring

/-- At initialized $\eta = h$ ($h \ne 0$), the specific internal energy reduces to
$\frac{1}{6} w^2 + \frac{g}{2}(h + 2b)$ with zero $\lambda$-relaxation penalty. -/
theorem sgnInternalEnergy_self (g lam b : ℝ) {h : ℝ} (hh : h ≠ 0) (w : ℝ) :
    sgnInternalEnergy g lam b h w h = (1 / 6 : ℝ) * w ^ 2 + (g / 2) * (h + 2 * b) := by
  rw [sgnInternalEnergy_def, div_self hh, sub_self]; ring

/-- Compatibility $\boldsymbol{w} - \mathrm{etaTransportSplit}(\boldsymbol{h}) =
-\mathrm{periodicContSplit}(\boldsymbol{h}, \boldsymbol{u}, \boldsymbol{v})$ at
$\boldsymbol{\eta} = \boldsymbol{h}$, ensuring $\boldsymbol{\eta}_t = \boldsymbol{h}_t$ at $t=0$. -/
theorem initializedAuxiliaryW_sub_etaTransportSplit {ι : Type*} [Fintype ι]
    (Dx Dy : Matrix ι ι ℝ) (b h u v : ι → ℝ) :
    initializedAuxiliaryW Dx Dy b h u v - etaTransportSplit Dx Dy b u v h =
      -periodicContSplit Dx Dy h u v := by
  ext i
  simp only [Pi.sub_apply, Pi.neg_apply, initializedAuxiliaryW_apply, etaTransportSplit_apply,
    periodicContSplit_apply]; ring

/-- End-to-end concrete 2D periodic trajectory existence and discrete mass/energy conservation for
the Fornberg Kronecker FD-SBP semidiscretization on `Fin Nx × Fin Ny` ($N_x, N_y \ge 3$,
$\Delta x, \Delta y > 0$) with bathymetry $b$ and positive initial water depth $h_0 > 0$. -/
theorem exists_fornberg2D_periodic_sgn_trajectory (g lam : ℝ) {Nx Ny : ℕ} {dx dy : ℝ}
    (hNx : 3 ≤ Nx) (hNy : 3 ≤ Ny) (hdx : 0 < dx) (hdy : 0 < dy)
    (b h₀ u₀ v₀ w₀ η₀ : Fin Nx × Fin Ny → ℝ) (hh₀ : ∀ p, 0 < h₀ p) :
    let Dx2D := fornbergPeriodicDiff Nx dx ⊗ₖ (1 : Matrix (Fin Ny) (Fin Ny) ℝ)
    let Dy2D := (1 : Matrix (Fin Nx) (Fin Nx) ℝ) ⊗ₖ fornbergPeriodicDiff Ny dy
    let M2D := fornbergPeriodicMass Nx dx ⊗ₖ fornbergPeriodicMass Ny dy
    IsPeriodic2DSBPOperator Dx2D Dy2D M2D ∧
      ∃ ε > 0, ∃ h u v w η ht ut vt wt ηt : ℝ → Fin Nx × Fin Ny → ℝ,
        (h 0 = h₀ ∧ u 0 = u₀ ∧ v 0 = v₀ ∧ w 0 = w₀ ∧ η 0 = η₀) ∧
        (∀ t ∈ Set.Icc (-ε) ε, ∀ p, 0 < h t p) ∧
        (∀ t ∈ Set.Icc (-ε) ε,
          (∀ p, HasDerivWithinAt (fun τ ↦ h τ p) (ht t p) (Set.Icc (-ε) ε) t) ∧
          (∀ p, HasDerivWithinAt (fun τ ↦ u τ p) (ut t p) (Set.Icc (-ε) ε) t) ∧
          (∀ p, HasDerivWithinAt (fun τ ↦ v τ p) (vt t p) (Set.Icc (-ε) ε) t) ∧
          (∀ p, HasDerivWithinAt (fun τ ↦ w τ p) (wt t p) (Set.Icc (-ε) ε) t) ∧
          (∀ p, HasDerivWithinAt (fun τ ↦ η τ p) (ηt t p) (Set.Icc (-ε) ε) t) ∧
          SatisfiesPeriodicSGNAt g lam Dx2D Dy2D b (h t) (u t) (v t) (w t) (η t)
            (ht t) (ut t) (vt t) (wt t) (ηt t)) ∧
        (∀ t₁ ∈ Set.Icc (-ε) ε, ∀ t₂ ∈ Set.Icc (-ε) ε,
          discreteMass M2D (h t₂) = discreteMass M2D (h t₁) ∧
          discreteEnergy g lam M2D b (h t₂) (u t₂) (v t₂) (w t₂) (η t₂) =
            discreteEnergy g lam M2D b (h t₁) (u t₁) (v t₁) (w t₁) (η t₁)) := by
  intro Dx2D Dy2D M2D
  have hSBP : IsPeriodic2DSBPOperator Dx2D Dy2D M2D :=
    isPeriodic2DSBPOperator_fornberg2D hNx hNy hdx hdy
  obtain ⟨ε, hε, h, u, v, w, η, ht, ut, vt, wt, ηt, hinit, hpos, hsol, _⟩ :=
    exists_periodic_sgn_trajectory (g := g) (lam := lam) hSBP b h₀ u₀ v₀ w₀ η₀ hh₀
  refine ⟨hSBP, ε, hε, h, u, v, w, η, ht, ut, vt, wt, ηt, hinit, hpos, hsol,
    fun t₁ ht₁ t₂ ht₂ ↦ splitform_2D_SGN_periodic hSBP (convex_Icc (-ε) ε)
      (fun t ht_mem ↦ (hsol t ht_mem).1) (fun t ht_mem ↦ (hsol t ht_mem).2.1)
      (fun t ht_mem ↦ (hsol t ht_mem).2.2.1) (fun t ht_mem ↦ (hsol t ht_mem).2.2.2.1)
      (fun t ht_mem ↦ (hsol t ht_mem).2.2.2.2.1) (fun t ht_mem ↦ (hsol t ht_mem).2.2.2.2.2)
      (fun t ht_mem p ↦ (hpos t ht_mem p).ne') ht₁ ht₂⟩

private lemma kronecker_left_mulVec_apply {Nx Ny : ℕ} (Dx : Matrix (Fin Nx) (Fin Nx) ℝ)
    (u : Fin Nx × Fin Ny → ℝ) (ix : Fin Nx) (iy : Fin Ny) :
    ((Dx ⊗ₖ (1 : Matrix (Fin Ny) (Fin Ny) ℝ)) *ᵥ u) (ix, iy) =
      (Dx *ᵥ fun jx ↦ u (jx, iy)) ix := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply]
  refine Finset.sum_congr rfl fun jx _ ↦ Finset.sum_eq_single iy
    (fun jy _ hjy ↦ by simp [hjy.symm]) (fun hiy ↦ absurd (Finset.mem_univ iy) hiy) |>.trans
    (by simp)

private lemma kronecker_right_mulVec_apply {Nx Ny : ℕ} (Dy : Matrix (Fin Ny) (Fin Ny) ℝ)
    (u : Fin Nx × Fin Ny → ℝ) (ix : Fin Nx) (iy : Fin Ny) :
    (((1 : Matrix (Fin Nx) (Fin Nx) ℝ) ⊗ₖ Dy) *ᵥ u) (ix, iy) =
      (Dy *ᵥ fun jy ↦ u (ix, jy)) iy := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply]
  exact (Finset.sum_eq_single ix (fun jx _ hjx ↦ by simp [hjx.symm])
    (fun hix ↦ absurd (Finset.mem_univ ix) hix)).trans (by simp)

/-- Concrete non-vacuity and joint-satisfiability theorem on a $4 \times 4$ periodic grid with
$g = 9.81$, $\lambda = 500$, non-constant bathymetry $b$, positive depth $h_0 > 0$, non-zero
velocities $(u_0, v_0)$, initialized auxiliary variables $(\eta_0, w_0)$, genuinely non-stationary
time evolution ($h_t(0) \ne 0$), and exact conservation of discrete mass and energy. -/
theorem exists_concrete_4x4_periodic_sgn_solution :
    let Dx2D := fornbergPeriodicDiff 4 (1 / 2) ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℝ)
    let Dy2D := (1 : Matrix (Fin 4) (Fin 4) ℝ) ⊗ₖ fornbergPeriodicDiff 4 (1 / 2)
    let M2D := fornbergPeriodicMass 4 (1 / 2) ⊗ₖ fornbergPeriodicMass 4 (1 / 2)
    let b : Fin 4 × Fin 4 → ℝ := fun p ↦ (p.1.1 : ℝ) / 10 + (p.2.1 : ℝ) / 20
    let h₀ : Fin 4 × Fin 4 → ℝ := fun p ↦ 2 + (p.1.1 : ℝ)
    let u₀ : Fin 4 × Fin 4 → ℝ := fun p ↦ 1 + (p.1.1 : ℝ)
    let v₀ : Fin 4 × Fin 4 → ℝ := fun p ↦ 1 + (p.2.1 : ℝ)
    let w₀ : Fin 4 × Fin 4 → ℝ := initializedAuxiliaryW Dx2D Dy2D b h₀ u₀ v₀
    IsPeriodic2DSBPOperator Dx2D Dy2D M2D ∧ b (0, 0) ≠ b (1, 0) ∧
      (∃ ε > 0, ∃ h u v w η ht ut vt wt ηt : ℝ → Fin 4 × Fin 4 → ℝ,
        (h 0 = h₀ ∧ u 0 = u₀ ∧ v 0 = v₀ ∧ w 0 = w₀ ∧ η 0 = h₀) ∧ ht 0 ≠ 0 ∧ ηt 0 = ht 0 ∧
        (∀ t ∈ Set.Icc (-ε) ε, ∀ p, 0 < h t p) ∧
        (∀ t ∈ Set.Icc (-ε) ε,
          (∀ p, HasDerivWithinAt (fun τ ↦ h τ p) (ht t p) (Set.Icc (-ε) ε) t) ∧
          (∀ p, HasDerivWithinAt (fun τ ↦ u τ p) (ut t p) (Set.Icc (-ε) ε) t) ∧
          (∀ p, HasDerivWithinAt (fun τ ↦ v τ p) (vt t p) (Set.Icc (-ε) ε) t) ∧
          (∀ p, HasDerivWithinAt (fun τ ↦ w τ p) (wt t p) (Set.Icc (-ε) ε) t) ∧
          (∀ p, HasDerivWithinAt (fun τ ↦ η τ p) (ηt t p) (Set.Icc (-ε) ε) t) ∧
          SatisfiesPeriodicSGNAt (981 / 100) 500 Dx2D Dy2D b (h t) (u t) (v t) (w t) (η t)
            (ht t) (ut t) (vt t) (wt t) (ηt t)) ∧
        (∀ t₁ ∈ Set.Icc (-ε) ε, ∀ t₂ ∈ Set.Icc (-ε) ε,
          discreteMass M2D (h t₂) = discreteMass M2D (h t₁) ∧
          discreteEnergy (981 / 100) 500 M2D b (h t₂) (u t₂) (v t₂) (w t₂) (η t₂) =
            discreteEnergy (981 / 100) 500 M2D b (h t₁) (u t₁) (v t₁) (w t₁) (η t₁))) := by
  intro Dx2D Dy2D M2D b h₀ u₀ v₀ w₀
  obtain ⟨hSBP, ε, hε, h, u, v, w, η, ht, ut, vt, wt, ηt, hinit, hpos, hsol, hcons⟩ :=
    exists_fornberg2D_periodic_sgn_trajectory (981 / 100) 500 (by decide : 3 ≤ 4)
      (by decide : 3 ≤ 4) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
      b h₀ u₀ v₀ w₀ h₀ (fun p ↦ by dsimp [h₀]; positivity)
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-ε) ε := ⟨by linarith, by linarith⟩
  rcases (satisfiesPeriodicSGNAt_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp
    (hsol 0 h0_mem).2.2.2.2.2 with ⟨h1, _, _, _, h5⟩
  rcases hinit with ⟨hh0_eq, hu0_eq, hv0_eq, hw0_eq, hη0_eq⟩
  refine ⟨hSBP, by dsimp [b]; norm_num, ε, hε, h, u, v, w, η, ht, ut, vt, wt, ηt,
    ⟨hh0_eq, hu0_eq, hv0_eq, hw0_eq, hη0_eq⟩, ?_, ?_, hpos, hsol, hcons⟩
  · intro hht0; rw [hh0_eq, hu0_eq, hv0_eq, hht0, zero_add] at h1
    have hp11 := congr_fun h1 (1, 1); rw [Pi.zero_apply, periodicContSplit_apply] at hp11
    have hp_next : (⟨((1 : Fin 4).1 + 1) % 4, Nat.mod_lt _ (by omega)⟩ : Fin 4) = 2 := by decide
    have hp_prev : periodicPrev (by omega) (1 : Fin 4) = 0 := by decide
    rw [kronecker_left_mulVec_apply, kronecker_left_mulVec_apply, kronecker_right_mulVec_apply,
      kronecker_right_mulVec_apply] at hp11
    simp only [fornbergPeriodicDiff_mulVec_apply (by decide : 3 ≤ 4), hp_next, hp_prev] at hp11
    norm_num [h₀, u₀, v₀] at hp11
  · rw [hh0_eq, hu0_eq, hv0_eq] at h1; rw [hu0_eq, hv0_eq, hw0_eq, hη0_eq] at h5
    have hsub := initializedAuxiliaryW_sub_etaTransportSplit Dx2D Dy2D b h₀ u₀ v₀
    ext p; have e1 := congr_fun h1 p; have e5 := congr_fun h5 p; have es := congr_fun hsub p
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.zero_apply] at e1 e5 es; linarith

end Papers.arxiv_2601_02540
