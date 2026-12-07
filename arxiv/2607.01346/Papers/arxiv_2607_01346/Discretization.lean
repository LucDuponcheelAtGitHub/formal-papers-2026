module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caleb A. Shaw, Dmitriy Y. Anistratov,
   "Hybrid Two-Level Transport Method with Solution Decomposition in Macro and Micro
   Components", arXiv:2607.01346v2, https://arxiv.org/abs/2607.01346. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Spatial Discretization and Discrete Micro-Macro LOQD Equations

This module formalizes Section 3 (Spatial Discretization of Equations) of Shaw and Anistratov
(`arXiv:2607.01346v2`), developing the 1D finite-volume low-order quasidiffusion (LOQD)
discretization, its well-posedness, the discrete $P_1$ macro-component approximation, and the
resulting micro-component residual source:

1. **1D spatial mesh and cell averages**: `IsSlabMesh`, `cellWidth`, `maxCellWidth`,
   `cellAverage`, strict positivity of cell widths, telescoping sums to the slab thickness $X$,
   and exact affine cell averages.
2. **Discrete finite-volume LOQD system**: `IsDiscreteLOQDSolution`, global particle conservation
   (`discrete_global_balance`), full-cell first-moment elimination (`discrete_full_cell_moment`),
   exactness of the cell-averaged continuous balance law (`discrete_balance_of_continuous`), the
   homogeneous discrete energy identity (`discreteLOQD_energy_identity`), uniqueness of
   homogeneous solutions (`discreteLOQD_eq_zero_of_homog`), and existence and uniqueness for
   arbitrary sources and boundary data (`existsUnique_discreteLOQD`) via finite-dimensional
   injectivity-to-bijectivity.
3. **Discrete $P_1$ macro component and micro residual source**: `macroEdgeP1`, `macroCellAvgP1`,
   `discreteMicroSource`, exact zeroth, first, and second angular moments on $[-1, 1]$,
   conservation vanishing under cell balance (`integral_discreteMicroSource_eq_zero_of_balance`),
   first-moment vanishing under $P_1$ Eddington factors
   (`integral_mul_discreteMicroSource_eq_zero_of_moment`), and continuous-to-discrete residual
   source equivalence (`discreteMicroSource_eq_cellAverage`).
4. **Non-vacuity and source-discrepancy witnesses**: concrete two-cell isotropic (`Φ = 2, J = 0`)
   and non-constant linear-flux (`J = 1`) solutions verifying joint satisfiability of all mesh,
   positivity, and boundary hypotheses, together with a smooth counterexample illustrating the
   balance-equation index shift in the source text.

## Main declarations

* `Papers.arxiv_2607_01346.IsSlabMesh`, `Papers.arxiv_2607_01346.cellWidth`,
  `Papers.arxiv_2607_01346.maxCellWidth`, `Papers.arxiv_2607_01346.cellAverage`,
  `Papers.arxiv_2607_01346.cellAverage_eq_midpoint_of_affineOn`.
* `Papers.arxiv_2607_01346.IsDiscreteLOQDSolution`,
  `Papers.arxiv_2607_01346.discrete_global_balance`,
  `Papers.arxiv_2607_01346.discrete_full_cell_moment`,
  `Papers.arxiv_2607_01346.discrete_balance_of_continuous`,
  `Papers.arxiv_2607_01346.discreteLOQD_energy_identity`,
  `Papers.arxiv_2607_01346.discreteLOQD_eq_zero_of_homog`,
  `Papers.arxiv_2607_01346.existsUnique_discreteLOQD`.
* `Papers.arxiv_2607_01346.macroEdgeP1`, `Papers.arxiv_2607_01346.macroCellAvgP1`,
  `Papers.arxiv_2607_01346.discreteMicroSource`,
  `Papers.arxiv_2607_01346.integral_macroEdgeP1`,
  `Papers.arxiv_2607_01346.integral_mul_macroEdgeP1`,
  `Papers.arxiv_2607_01346.integral_sq_mul_macroEdgeP1`,
  `Papers.arxiv_2607_01346.integral_macroCellAvgP1`,
  `Papers.arxiv_2607_01346.integral_mul_macroCellAvgP1`,
  `Papers.arxiv_2607_01346.integral_sq_mul_macroCellAvgP1`,
  `Papers.arxiv_2607_01346.integral_discreteMicroSource`,
  `Papers.arxiv_2607_01346.integral_discreteMicroSource_eq_zero_of_balance`,
  `Papers.arxiv_2607_01346.integral_mul_discreteMicroSource`,
  `Papers.arxiv_2607_01346.integral_mul_discreteMicroSource_eq_zero_of_moment`,
  `Papers.arxiv_2607_01346.discreteMicroSource_eq_cellAverage`,
  `Papers.arxiv_2607_01346.discreteMicroSource_eq_cellAverage_of_affineOn`.
* `Papers.arxiv_2607_01346.exists_nonvacuous_discreteLOQDSolution`,
  `Papers.arxiv_2607_01346.section3_balance_index_discrepancy`.

## Source correspondence

* `Shaw-Anistratov-HTLT-method-MM-decomposition-2026-arXiv-v2.tex`,
  Section 3 (Spatial Discretization of Equations, lines 201--254): finite-volume LOQD equations
  Eqs. (15a)--(15c) and boundary conditions Eq. (16) (lines 212--227), discrete $P_1$
  approximations Eqs. (17a)--(17b) (lines 241--248), and discrete micro residual source Eq. (18)
  (lines 251--254).

## Formalization Notes

* **Balance equation node indices (Section 3, Eq. (15a), line 214)**: for 1-based cell index
  $i = 1, \dots, I$ on cell $\omega_i = [x_{i-1}, x_i]$, the source writes $J_{i+1} - J_i$ in the
  cell balance equation while writing $E_{i-1}, \Phi_{i-1}, J_{i-1}$ and $E_i, \Phi_i, J_i$ in the
  half-cell moment equations Eqs. (15b)--(15c) (lines 217--220) and $\Psi_i - \Psi_{i-1}$ in the
  discrete micro source Eq. (18) (line 252). At $i = I$ the index $J_{I+1}$ lies outside the node
  array $\{J_0, \dots, J_I\}$, and on interior cells $[x_{i-1}, x_i]$ the literal shift
  $J_{i+1} - J_i$ disagrees with integrating the continuous balance equation over $[x_{i-1}, x_i]$
  (see `section3_balance_index_discrepancy`). In 0-based indexing `i : Fin I` for cell
  `[x i.castSucc, x i.succ]`, `IsDiscreteLOQDSolution` uses the repaired cell-edge difference
  `J i.succ - J i.castSucc`.
-/

public section

namespace Papers.arxiv_2607_01346

open MeasureTheory Set

/-! ### 1. 1D Spatial Mesh and Cell Averages -/

section Mesh

private lemma sum_Iio_fin_succ_sub_castSucc {N : ℕ} {M : Type*} [AddCommGroup M]
    (f : Fin (N + 1) → M) (k : Fin (N + 1)) :
    (∑ α : Fin N with α.val < k.val, (f α.succ - f α.castSucc)) = f k - f 0 := by
  induction k using Fin.induction with
  | zero => simp
  | succ j ih =>
    have hfilt : Finset.univ.filter (fun α : Fin N ↦ α.val < j.succ.val) =
        insert j (Finset.univ.filter (fun α : Fin N ↦ α.val < j.castSucc.val)) := by
      ext α
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]
      omega
    have hnot : j ∉ Finset.univ.filter (fun α : Fin N ↦ α.val < j.castSucc.val) := by simp
    rw [hfilt, Finset.sum_insert hnot, ih]
    abel

private lemma sum_fin_succ_sub_castSucc {N : ℕ} {M : Type*} [AddCommGroup M]
    (f : Fin (N + 1) → M) :
    (∑ α : Fin N, (f α.succ - f α.castSucc)) = f (Fin.last N) - f 0 := by
  have h := sum_Iio_fin_succ_sub_castSucc f (Fin.last N)
  rwa [show Finset.univ.filter (fun α : Fin N ↦ α.val < (Fin.last N).val) = Finset.univ by
    ext α; simp] at h

/-- Predicate asserting that `x : Fin (I + 1) → ℝ` defines a valid 1D spatial mesh on `[0, X]`
with at least one cell (`1 ≤ I`), strictly increasing nodes, `x 0 = 0`, and `x (Fin.last I) = X`. -/
@[expose] def IsSlabMesh {I : ℕ} (X : ℝ) (x : Fin (I + 1) → ℝ) : Prop :=
  1 ≤ I ∧ StrictMono x ∧ x 0 = 0 ∧ x (Fin.last I) = X

/-- Definitional equality for `IsSlabMesh`. -/
theorem isSlabMesh_def {I : ℕ} (X : ℝ) (x : Fin (I + 1) → ℝ) :
    IsSlabMesh X x = (1 ≤ I ∧ StrictMono x ∧ x 0 = 0 ∧ x (Fin.last I) = X) :=
  rfl

/-- Characterization of `IsSlabMesh`. -/
@[simp, grind =] theorem isSlabMesh_iff {I : ℕ} (X : ℝ) (x : Fin (I + 1) → ℝ) :
    IsSlabMesh X x ↔ 1 ≤ I ∧ StrictMono x ∧ x 0 = 0 ∧ x (Fin.last I) = X :=
  Iff.rfl

/-- A valid slab mesh has at least one cell (`1 ≤ I`). -/
theorem IsSlabMesh.one_le {I : ℕ} {X : ℝ} {x : Fin (I + 1) → ℝ} (hx : IsSlabMesh X x) :
    1 ≤ I :=
  hx.1

/-- A valid slab mesh has a strictly positive number of cells (`0 < I`). -/
theorem IsSlabMesh.pos {I : ℕ} {X : ℝ} {x : Fin (I + 1) → ℝ} (hx : IsSlabMesh X x) :
    0 < I :=
  hx.1

/-- Mesh node coordinates of a valid slab mesh are strictly increasing. -/
theorem IsSlabMesh.strictMono {I : ℕ} {X : ℝ} {x : Fin (I + 1) → ℝ} (hx : IsSlabMesh X x) :
    StrictMono x :=
  hx.2.1

/-- The leftmost node of a valid slab mesh lies at `0`. -/
theorem IsSlabMesh.left_eq {I : ℕ} {X : ℝ} {x : Fin (I + 1) → ℝ} (hx : IsSlabMesh X x) :
    x 0 = 0 :=
  hx.2.2.1

/-- The rightmost node of a valid slab mesh lies at `X`. -/
theorem IsSlabMesh.right_eq {I : ℕ} {X : ℝ} {x : Fin (I + 1) → ℝ} (hx : IsSlabMesh X x) :
    x (Fin.last I) = X :=
  hx.2.2.2

/-- Total slab thickness `X` is strictly positive on any valid slab mesh. -/
theorem IsSlabMesh.X_pos {I : ℕ} {X : ℝ} {x : Fin (I + 1) → ℝ} (hx : IsSlabMesh X x) :
    0 < X := by
  have hlt : (0 : Fin (I + 1)) < Fin.last I := by
    change (0 : ℕ) < I
    exact hx.pos
  calc
    (0 : ℝ) = x 0 := hx.left_eq.symm
    _ < x (Fin.last I) := hx.strictMono hlt
    _ = X := hx.right_eq

/-- Every interior or left mesh node `j < Fin.last I` satisfies `x j < X`. -/
theorem IsSlabMesh.lt_X {I : ℕ} {X : ℝ} {x : Fin (I + 1) → ℝ} (hx : IsSlabMesh X x)
    {j : Fin (I + 1)} (hj : j < Fin.last I) : x j < X :=
  (hx.strictMono hj).trans_eq hx.right_eq

/-- Every mesh node coordinate satisfies `0 ≤ x j`. -/
theorem IsSlabMesh.nonneg {I : ℕ} {X : ℝ} {x : Fin (I + 1) → ℝ} (hx : IsSlabMesh X x)
    (j : Fin (I + 1)) : 0 ≤ x j :=
  hx.left_eq.symm.trans_le (hx.strictMono.monotone (Fin.zero_le j))

/-- Every mesh node coordinate satisfies `x j ≤ X`. -/
theorem IsSlabMesh.le_X {I : ℕ} {X : ℝ} {x : Fin (I + 1) → ℝ} (hx : IsSlabMesh X x)
    (j : Fin (I + 1)) : x j ≤ X :=
  (hx.strictMono.monotone (Fin.le_last j)).trans_eq hx.right_eq

/-- Spatial width $\Delta x_i = x_{i+1} - x_i$ of cell `i` (0-indexed). -/
@[expose] def cellWidth {I : ℕ} (x : Fin (I + 1) → ℝ) (i : Fin I) : ℝ :=
  x i.succ - x i.castSucc

/-- Definitional unfolding of `cellWidth`. -/
theorem cellWidth_def {I : ℕ} (x : Fin (I + 1) → ℝ) (i : Fin I) :
    cellWidth x i = x i.succ - x i.castSucc :=
  rfl

/-- Strict monotonicity of the mesh nodes ensures positive cell widths. -/
theorem cellWidth_pos {I : ℕ} {x : Fin (I + 1) → ℝ} (hx : StrictMono x) (i : Fin I) :
    0 < cellWidth x i :=
  sub_pos.mpr (hx (Fin.castSucc_lt_succ (i := i)))

/-- Strict monotonicity of the mesh nodes ensures nonzero cell widths. -/
theorem cellWidth_ne_zero {I : ℕ} {x : Fin (I + 1) → ℝ} (hx : StrictMono x) (i : Fin I) :
    cellWidth x i ≠ 0 :=
  (cellWidth_pos hx i).ne'

/-- Telescoping sum of cell widths across the mesh equals `x (Fin.last I) - x 0`. -/
theorem sum_cellWidth {I : ℕ} (x : Fin (I + 1) → ℝ) :
    ∑ i : Fin I, cellWidth x i = x (Fin.last I) - x 0 := by
  simpa [cellWidth_def] using sum_fin_succ_sub_castSucc x

/-- On a slab mesh of `[0, X]`, the cell widths sum to `X`. -/
theorem sum_cellWidth_eq_X {I : ℕ} {X : ℝ} {x : Fin (I + 1) → ℝ} (hx : IsSlabMesh X x) :
    ∑ i : Fin I, cellWidth x i = X := by
  rw [sum_cellWidth, hx.right_eq, hx.left_eq, sub_zero]

/-- Maximum spatial cell width $\Delta x_{\max} = \max_{i} \Delta x_i$ on a nonempty mesh. -/
@[expose] noncomputable def maxCellWidth {I : ℕ} (x : Fin (I + 1) → ℝ) (hI : 0 < I) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hI⟩, Finset.mem_univ _⟩ (cellWidth x)

/-- Definitional unfolding of `maxCellWidth`. -/
theorem maxCellWidth_def {I : ℕ} (x : Fin (I + 1) → ℝ) (hI : 0 < I) :
    maxCellWidth x hI = Finset.univ.sup' ⟨⟨0, hI⟩, Finset.mem_univ _⟩ (cellWidth x) := rfl

/-- Every cell width is bounded above by `maxCellWidth`. -/
theorem cellWidth_le_maxCellWidth {I : ℕ} (x : Fin (I + 1) → ℝ) (hI : 0 < I) (i : Fin I) :
    cellWidth x i ≤ maxCellWidth x hI :=
  Finset.le_sup' (cellWidth x) (Finset.mem_univ i)

/-- On any valid slab mesh, `maxCellWidth` is strictly positive. -/
theorem maxCellWidth_pos {I : ℕ} {X : ℝ} {x : Fin (I + 1) → ℝ} (hx : IsSlabMesh X x) :
    0 < maxCellWidth x hx.pos :=
  (cellWidth_pos hx.strictMono ⟨0, hx.pos⟩).trans_le (cellWidth_le_maxCellWidth x hx.pos _)

/-- If every cell has width `w`, then `maxCellWidth` equals `w`. -/
theorem maxCellWidth_eq_of_const {I : ℕ} (x : Fin (I + 1) → ℝ) (hI : 0 < I) {w : ℝ}
    (hw : ∀ i : Fin I, cellWidth x i = w) :
    maxCellWidth x hI = w := by
  refine le_antisymm ?_ ((hw ⟨0, hI⟩).symm.trans_le (cellWidth_le_maxCellWidth x hI ⟨0, hI⟩))
  exact Finset.sup'_le _ _ fun i _ ↦ (hw i).le

/-- Spatial cell average $\bar f_i = (\Delta x_i)^{-1} \int_{x_i}^{x_{i+1}} f(t)\,dt$. -/
@[expose] noncomputable def cellAverage {I : ℕ} (f : ℝ → ℝ) (x : Fin (I + 1) → ℝ)
    (i : Fin I) : ℝ :=
  (cellWidth x i)⁻¹ * ∫ t in x i.castSucc..x i.succ, f t

/-- Definitional unfolding of `cellAverage`. -/
theorem cellAverage_def {I : ℕ} (f : ℝ → ℝ) (x : Fin (I + 1) → ℝ) (i : Fin I) :
    cellAverage f x i = (cellWidth x i)⁻¹ * ∫ t in x i.castSucc..x i.succ, f t :=
  rfl

/-- Multiplying the cell average by a nonzero cell width recovers the cell integral. -/
theorem cellWidth_mul_cellAverage {I : ℕ} (f : ℝ → ℝ) {x : Fin (I + 1) → ℝ} {i : Fin I}
    (hdx : cellWidth x i ≠ 0) :
    cellWidth x i * cellAverage f x i = ∫ t in x i.castSucc..x i.succ, f t := by
  rw [cellAverage_def, ← mul_assoc, mul_inv_cancel₀ hdx, one_mul]

/-- The cell average of a constant function equals that constant when `cellWidth x i ≠ 0`. -/
theorem cellAverage_const {I : ℕ} (c : ℝ) {x : Fin (I + 1) → ℝ} {i : Fin I}
    (hdx : cellWidth x i ≠ 0) :
    cellAverage (fun _ ↦ c) x i = c := by
  rw [cellAverage_def, intervalIntegral.integral_const, smul_eq_mul, ← cellWidth_def,
    ← mul_assoc, inv_mul_cancel₀ hdx, one_mul]

/-- The cell average of an affine function `t ↦ a * t + b` equals its midpoint endpoint average. -/
theorem cellAverage_affine {I : ℕ} (a b : ℝ) {x : Fin (I + 1) → ℝ} {i : Fin I}
    (hdx : cellWidth x i ≠ 0) :
    cellAverage (fun t ↦ a * t + b) x i =
      ((a * x i.succ + b) + (a * x i.castSucc + b)) / 2 := by
  have hint :
      (∫ t in x i.castSucc..x i.succ, (a * t + b)) =
        cellWidth x i * (((a * x i.succ + b) + (a * x i.castSucc + b)) / 2) := by
    have had : ∀ t ∈ uIcc (x i.castSucc) (x i.succ),
        HasDerivAt (fun u : ℝ ↦ (a / 2) * u ^ 2 + b * u) (a * t + b) t := fun t _ ↦ by
      have h1 : HasDerivAt (fun u : ℝ ↦ (a / 2) * u ^ 2) ((a / 2) * (2 * t)) t := by
        simpa using ((hasDerivAt_pow 2 t).const_mul (a / 2))
      have h2 : HasDerivAt (fun u : ℝ ↦ b * u) (b * 1) t := (hasDerivAt_id t).const_mul b
      convert h1.add h2 using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt had
      ((continuous_const.mul continuous_id |>.add continuous_const).intervalIntegrable _ _),
      cellWidth_def]
    ring
  rw [cellAverage_def, hint, ← mul_assoc, inv_mul_cancel₀ hdx, one_mul]

/-- If `J` agrees with an affine function `t ↦ a * t + b` on cell `[x i.castSucc, x i.succ]`
with `x i.castSucc < x i.succ`, then `cellAverage J x i = (J (x i.succ) + J (x i.castSucc)) / 2`. -/
theorem cellAverage_eq_midpoint_of_affineOn {I : ℕ} {x : Fin (I + 1) → ℝ} {i : Fin I}
    (hlt : x i.castSucc < x i.succ) {J : ℝ → ℝ} (a b : ℝ)
    (haff : ∀ t ∈ Icc (x i.castSucc) (x i.succ), J t = a * t + b) :
    cellAverage J x i = (J (x i.succ) + J (x i.castSucc)) / 2 := by
  have hdx : cellWidth x i ≠ 0 := (sub_pos.mpr hlt).ne'
  have hcongr : ∫ t in x i.castSucc..x i.succ, J t =
      ∫ t in x i.castSucc..x i.succ, (a * t + b) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hlt.le] at ht
    exact haff t ht
  rw [cellAverage_def, hcongr, ← cellAverage_def, cellAverage_affine a b hdx,
    haff (x i.succ) (right_mem_Icc.mpr hlt.le),
    haff (x i.castSucc) (left_mem_Icc.mpr hlt.le)]

end Mesh

/-! ### 2. Discrete Finite-Volume LOQD System -/

section DiscreteLOQD

/-- Predicate asserting that `(Φ, ΦBar, J)` solves the finite-volume discrete low-order
quasidiffusion (LOQD) system with total and scattering cross sections `σt`, `σs`, distributed
source `q`, Eddington factors `EBar` and `E`, and boundary data `C_L`, `C_R`, `φInPos`, `jInPos`,
`φInNeg`, `jInNeg` on the 0-indexed cells `[x i.castSucc, x i.succ]`. -/
@[expose] def IsDiscreteLOQDSolution {I : ℕ} (x : Fin (I + 1) → ℝ) (σt σs q EBar : Fin I → ℝ)
    (E : Fin (I + 1) → ℝ) (C_L C_R φInPos jInPos φInNeg jInNeg : ℝ)
    (Φ J : Fin (I + 1) → ℝ) (ΦBar : Fin I → ℝ) : Prop :=
  (∀ i : Fin I,
    J i.succ - J i.castSucc + (σt i - σs i) * cellWidth x i * ΦBar i = q i * cellWidth x i) ∧
  (∀ i : Fin I,
    EBar i * ΦBar i - E i.castSucc * Φ i.castSucc +
      (1 / 2 : ℝ) * σt i * cellWidth x i * J i.castSucc = 0) ∧
  (∀ i : Fin I,
    E i.succ * Φ i.succ - EBar i * ΦBar i +
      (1 / 2 : ℝ) * σt i * cellWidth x i * J i.succ = 0) ∧
  J 0 = C_L * (Φ 0 - φInPos) + jInPos ∧
  J (Fin.last I) = C_R * (Φ (Fin.last I) - φInNeg) + jInNeg

/-- Definitional equality for `IsDiscreteLOQDSolution`. -/
theorem isDiscreteLOQDSolution_def {I : ℕ} (x : Fin (I + 1) → ℝ) (σt σs q EBar : Fin I → ℝ)
    (E : Fin (I + 1) → ℝ) (C_L C_R φInPos jInPos φInNeg jInNeg : ℝ)
    (Φ J : Fin (I + 1) → ℝ) (ΦBar : Fin I → ℝ) :
    IsDiscreteLOQDSolution x σt σs q EBar E C_L C_R φInPos jInPos φInNeg jInNeg Φ J ΦBar =
      ((∀ i : Fin I,
        J i.succ - J i.castSucc + (σt i - σs i) * cellWidth x i * ΦBar i = q i * cellWidth x i) ∧
      (∀ i : Fin I,
        EBar i * ΦBar i - E i.castSucc * Φ i.castSucc +
          (1 / 2 : ℝ) * σt i * cellWidth x i * J i.castSucc = 0) ∧
      (∀ i : Fin I,
        E i.succ * Φ i.succ - EBar i * ΦBar i +
          (1 / 2 : ℝ) * σt i * cellWidth x i * J i.succ = 0) ∧
      J 0 = C_L * (Φ 0 - φInPos) + jInPos ∧
      J (Fin.last I) = C_R * (Φ (Fin.last I) - φInNeg) + jInNeg) :=
  rfl

/-- Characterization of `IsDiscreteLOQDSolution`. -/
@[simp, grind =] theorem isDiscreteLOQDSolution_iff {I : ℕ} (x : Fin (I + 1) → ℝ)
    (σt σs q EBar : Fin I → ℝ) (E : Fin (I + 1) → ℝ)
    (C_L C_R φInPos jInPos φInNeg jInNeg : ℝ)
    (Φ J : Fin (I + 1) → ℝ) (ΦBar : Fin I → ℝ) :
    IsDiscreteLOQDSolution x σt σs q EBar E C_L C_R φInPos jInPos φInNeg jInNeg Φ J ΦBar ↔
      (∀ i : Fin I,
        J i.succ - J i.castSucc + (σt i - σs i) * cellWidth x i * ΦBar i = q i * cellWidth x i) ∧
      (∀ i : Fin I,
        EBar i * ΦBar i - E i.castSucc * Φ i.castSucc +
          (1 / 2 : ℝ) * σt i * cellWidth x i * J i.castSucc = 0) ∧
      (∀ i : Fin I,
        E i.succ * Φ i.succ - EBar i * ΦBar i +
          (1 / 2 : ℝ) * σt i * cellWidth x i * J i.succ = 0) ∧
      J 0 = C_L * (Φ 0 - φInPos) + jInPos ∧
      J (Fin.last I) = C_R * (Φ (Fin.last I) - φInNeg) + jInNeg :=
  Iff.rfl

/-- Cellwise discrete balance equation for a discrete LOQD solution. -/
theorem IsDiscreteLOQDSolution.balance {I : ℕ} {x : Fin (I + 1) → ℝ} {σt σs q EBar : Fin I → ℝ}
    {E : Fin (I + 1) → ℝ} {C_L C_R φInPos jInPos φInNeg jInNeg : ℝ}
    {Φ J : Fin (I + 1) → ℝ} {ΦBar : Fin I → ℝ}
    (h : IsDiscreteLOQDSolution x σt σs q EBar E C_L C_R φInPos jInPos φInNeg jInNeg Φ J ΦBar)
    (i : Fin I) :
    J i.succ - J i.castSucc + (σt i - σs i) * cellWidth x i * ΦBar i = q i * cellWidth x i :=
  h.1 i

/-- Left half-cell first-moment equation for a discrete LOQD solution. -/
theorem IsDiscreteLOQDSolution.left_moment {I : ℕ} {x : Fin (I + 1) → ℝ}
    {σt σs q EBar : Fin I → ℝ} {E : Fin (I + 1) → ℝ}
    {C_L C_R φInPos jInPos φInNeg jInNeg : ℝ} {Φ J : Fin (I + 1) → ℝ} {ΦBar : Fin I → ℝ}
    (h : IsDiscreteLOQDSolution x σt σs q EBar E C_L C_R φInPos jInPos φInNeg jInNeg Φ J ΦBar)
    (i : Fin I) :
    EBar i * ΦBar i - E i.castSucc * Φ i.castSucc +
      (1 / 2 : ℝ) * σt i * cellWidth x i * J i.castSucc = 0 :=
  h.2.1 i

/-- Right half-cell first-moment equation for a discrete LOQD solution. -/
theorem IsDiscreteLOQDSolution.right_moment {I : ℕ} {x : Fin (I + 1) → ℝ}
    {σt σs q EBar : Fin I → ℝ} {E : Fin (I + 1) → ℝ}
    {C_L C_R φInPos jInPos φInNeg jInNeg : ℝ} {Φ J : Fin (I + 1) → ℝ} {ΦBar : Fin I → ℝ}
    (h : IsDiscreteLOQDSolution x σt σs q EBar E C_L C_R φInPos jInPos φInNeg jInNeg Φ J ΦBar)
    (i : Fin I) :
    E i.succ * Φ i.succ - EBar i * ΦBar i +
      (1 / 2 : ℝ) * σt i * cellWidth x i * J i.succ = 0 :=
  h.2.2.1 i

/-- Left slab boundary condition for a discrete LOQD solution. -/
theorem IsDiscreteLOQDSolution.left_bc {I : ℕ} {x : Fin (I + 1) → ℝ} {σt σs q EBar : Fin I → ℝ}
    {E : Fin (I + 1) → ℝ} {C_L C_R φInPos jInPos φInNeg jInNeg : ℝ}
    {Φ J : Fin (I + 1) → ℝ} {ΦBar : Fin I → ℝ}
    (h : IsDiscreteLOQDSolution x σt σs q EBar E C_L C_R φInPos jInPos φInNeg jInNeg Φ J ΦBar) :
    J 0 = C_L * (Φ 0 - φInPos) + jInPos :=
  h.2.2.2.1

/-- Right slab boundary condition for a discrete LOQD solution. -/
theorem IsDiscreteLOQDSolution.right_bc {I : ℕ} {x : Fin (I + 1) → ℝ} {σt σs q EBar : Fin I → ℝ}
    {E : Fin (I + 1) → ℝ} {C_L C_R φInPos jInPos φInNeg jInNeg : ℝ}
    {Φ J : Fin (I + 1) → ℝ} {ΦBar : Fin I → ℝ}
    (h : IsDiscreteLOQDSolution x σt σs q EBar E C_L C_R φInPos jInPos φInNeg jInNeg Φ J ΦBar) :
    J (Fin.last I) = C_R * (Φ (Fin.last I) - φInNeg) + jInNeg :=
  h.2.2.2.2

/-- Summing the discrete cell-balance equations telescopes the boundary currents to yield global
particle balance across the slab. -/
theorem discrete_global_balance {I : ℕ} {x : Fin (I + 1) → ℝ} {σt σs q EBar : Fin I → ℝ}
    {E : Fin (I + 1) → ℝ} {C_L C_R φInPos jInPos φInNeg jInNeg : ℝ}
    {Φ J : Fin (I + 1) → ℝ} {ΦBar : Fin I → ℝ}
    (h : IsDiscreteLOQDSolution x σt σs q EBar E C_L C_R φInPos jInPos φInNeg jInNeg Φ J ΦBar) :
    J (Fin.last I) - J 0 + ∑ i : Fin I, (σt i - σs i) * cellWidth x i * ΦBar i =
      ∑ i : Fin I, q i * cellWidth x i := by
  have hsum : (∑ i : Fin I, (J i.succ - J i.castSucc + (σt i - σs i) * cellWidth x i * ΦBar i)) =
      ∑ i : Fin I, q i * cellWidth x i :=
    Finset.sum_congr rfl fun i _ ↦ h.balance i
  rw [Finset.sum_add_distrib, sum_fin_succ_sub_castSucc J] at hsum
  exact hsum

/-- Adding the left and right half-cell moment equations eliminates $\bar E_i \bar\Phi_i$ and yields
the full-cell first-moment equation. -/
theorem discrete_full_cell_moment {I : ℕ} {x : Fin (I + 1) → ℝ} {σt σs q EBar : Fin I → ℝ}
    {E : Fin (I + 1) → ℝ} {C_L C_R φInPos jInPos φInNeg jInNeg : ℝ}
    {Φ J : Fin (I + 1) → ℝ} {ΦBar : Fin I → ℝ}
    (h : IsDiscreteLOQDSolution x σt σs q EBar E C_L C_R φInPos jInPos φInNeg jInNeg Φ J ΦBar)
    (i : Fin I) :
    E i.succ * Φ i.succ - E i.castSucc * Φ i.castSucc +
      (1 / 2 : ℝ) * σt i * cellWidth x i * (J i.castSucc + J i.succ) = 0 := by
  linarith [h.left_moment i, h.right_moment i]

private lemma intervalIntegral_eq_sub_of_hasDerivWithinAt_Icc {f f' : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : ∀ t ∈ Icc a b, HasDerivWithinAt f (f' t) (Icc a b) t)
    (hf' : ContinuousOn f' (Icc a b)) :
    ∫ t in a..b, f' t = f b - f a := by
  have hcont : ContinuousOn f (Icc a b) := fun t ht ↦ (hf t ht).continuousWithinAt
  have hderiv : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t := fun t ht ↦
    (hf t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont hderiv
    (hf'.intervalIntegrable_of_Icc hab)

/-- Integrating the continuous steady-state balance law over cell `[x i.castSucc, x i.succ]`
produces the exact discrete cell-balance equation for `cellAverage φ x i`. -/
theorem discrete_balance_of_continuous {I : ℕ} {x : Fin (I + 1) → ℝ} {σt σs q : Fin I → ℝ}
    {J J' φ : ℝ → ℝ} (i : Fin I) (hle : x i.castSucc ≤ x i.succ)
    (hJ : ∀ t ∈ Icc (x i.castSucc) (x i.succ),
      HasDerivWithinAt J (J' t) (Icc (x i.castSucc) (x i.succ)) t)
    (hJ' : ContinuousOn J' (Icc (x i.castSucc) (x i.succ)))
    (hφ : ContinuousOn φ (Icc (x i.castSucc) (x i.succ)))
    (hbal : ∀ t ∈ Icc (x i.castSucc) (x i.succ), J' t + (σt i - σs i) * φ t = q i) :
    J (x i.succ) - J (x i.castSucc) + (σt i - σs i) * cellWidth x i * cellAverage φ x i =
      q i * cellWidth x i := by
  rcases hle.eq_or_lt with heq | hlt
  · have hdx : cellWidth x i = 0 := by rw [cellWidth_def, heq, sub_self]
    rw [heq, hdx]
    ring
  · have hdx : cellWidth x i ≠ 0 := (sub_pos.mpr hlt).ne'
    have hftc : ∫ t in x i.castSucc..x i.succ, J' t = J (x i.succ) - J (x i.castSucc) :=
      intervalIntegral_eq_sub_of_hasDerivWithinAt_Icc hle hJ hJ'
    have hint_J' : IntervalIntegrable J' volume (x i.castSucc) (x i.succ) :=
      hJ'.intervalIntegrable_of_Icc hle
    have hint_φ : IntervalIntegrable (fun t ↦ (σt i - σs i) * φ t) volume
        (x i.castSucc) (x i.succ) :=
      (continuousOn_const.mul hφ).intervalIntegrable_of_Icc hle
    have heq_int : ∫ t in x i.castSucc..x i.succ, (J' t + (σt i - σs i) * φ t) =
        ∫ t in x i.castSucc..x i.succ, q i := by
      refine intervalIntegral.integral_congr_ae ?_
      refine Filter.Eventually.of_forall fun t ht ↦ ?_
      rw [Set.uIoc_of_le hle] at ht
      exact hbal t (Ioc_subset_Icc_self ht)
    rw [intervalIntegral.integral_add hint_J' hint_φ, intervalIntegral.integral_const_mul,
      hftc, intervalIntegral.integral_const, smul_eq_mul, ← cellWidth_def,
      ← cellWidth_mul_cellAverage φ hdx] at heq_int
    linarith

/-- Discrete energy identity for the homogeneous finite-volume LOQD system (`q = 0` and zero
incoming boundary data). -/
theorem discreteLOQD_energy_identity {I : ℕ} {x : Fin (I + 1) → ℝ} {σt σs EBar : Fin I → ℝ}
    {E : Fin (I + 1) → ℝ} {C_L C_R : ℝ} {Φ J : Fin (I + 1) → ℝ} {ΦBar : Fin I → ℝ}
    (h : IsDiscreteLOQDSolution x σt σs 0 EBar E C_L C_R 0 0 0 0 Φ J ΦBar) :
    E (Fin.last I) * C_R * (Φ (Fin.last I)) ^ 2 - E 0 * C_L * (Φ 0) ^ 2 +
      ∑ i : Fin I,
        ((1 / 2 : ℝ) * σt i * cellWidth x i * ((J i.castSucc) ^ 2 + (J i.succ) ^ 2) +
          (σt i - σs i) * cellWidth x i * EBar i * (ΦBar i) ^ 2) = 0 := by
  have hcell : ∀ i : Fin I,
      (E i.succ * Φ i.succ * J i.succ - E i.castSucc * Φ i.castSucc * J i.castSucc) +
        ((1 / 2 : ℝ) * σt i * cellWidth x i * ((J i.castSucc) ^ 2 + (J i.succ) ^ 2) +
          (σt i - σs i) * cellWidth x i * EBar i * (ΦBar i) ^ 2) = 0 := fun i ↦ by
    have hb : J i.succ - J i.castSucc + (σt i - σs i) * cellWidth x i * ΦBar i = 0 := by
      simpa using h.balance i
    have hl : EBar i * ΦBar i - E i.castSucc * Φ i.castSucc +
        (1 / 2 : ℝ) * σt i * cellWidth x i * J i.castSucc = 0 := h.left_moment i
    have hr : E i.succ * Φ i.succ - EBar i * ΦBar i +
        (1 / 2 : ℝ) * σt i * cellWidth x i * J i.succ = 0 := h.right_moment i
    linear_combination (EBar i * ΦBar i) * hb + (J i.castSucc) * hl + (J i.succ) * hr
  have hsum := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦ hcell i
  rw [Finset.sum_const_zero, Finset.sum_add_distrib,
    sum_fin_succ_sub_castSucc (fun j ↦ E j * Φ j * J j)] at hsum
  have hL : J 0 = C_L * Φ 0 := by simpa using h.left_bc
  have hR : J (Fin.last I) = C_R * Φ (Fin.last I) := by simpa using h.right_bc
  rw [hL, hR] at hsum
  linear_combination hsum

/-- Uniqueness of the homogeneous discrete LOQD solution under standard positivity assumptions on
cell widths, cross sections, Eddington factors, and boundary signs `C_L < 0 < C_R`. -/
theorem discreteLOQD_eq_zero_of_homog {I : ℕ} {x : Fin (I + 1) → ℝ} {σt σs EBar : Fin I → ℝ}
    {E : Fin (I + 1) → ℝ} {C_L C_R : ℝ} {Φ J : Fin (I + 1) → ℝ} {ΦBar : Fin I → ℝ}
    (h : IsDiscreteLOQDSolution x σt σs 0 EBar E C_L C_R 0 0 0 0 Φ J ΦBar)
    (hdx : ∀ i : Fin I, 0 < cellWidth x i) (hσt : ∀ i : Fin I, 0 < σt i)
    (hσs : ∀ i : Fin I, σs i ≤ σt i) (hE : ∀ j : Fin (I + 1), 0 < E j)
    (hEBar : ∀ i : Fin I, 0 < EBar i) (hCL : C_L < 0) (hCR : 0 < C_R) :
    Φ = 0 ∧ ΦBar = 0 ∧ J = 0 := by
  have henergy := discreteLOQD_energy_identity h
  have hterm_nonneg : ∀ i : Fin I,
      0 ≤ (1 / 2 : ℝ) * σt i * cellWidth x i * ((J i.castSucc) ^ 2 + (J i.succ) ^ 2) +
        (σt i - σs i) * cellWidth x i * EBar i * (ΦBar i) ^ 2 := fun i ↦ by
    have h1 : 0 ≤ (1 / 2 : ℝ) * σt i * cellWidth x i * ((J i.castSucc) ^ 2 + (J i.succ) ^ 2) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (hσt i).le) (hdx i).le)
        (add_nonneg (sq_nonneg _) (sq_nonneg _))
    have h2 : 0 ≤ (σt i - σs i) * cellWidth x i * EBar i * (ΦBar i) ^ 2 :=
      mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr (hσs i)) (hdx i).le) (hEBar i).le)
        (sq_nonneg _)
    exact add_nonneg h1 h2
  have hsum_nonneg : 0 ≤ ∑ i : Fin I,
      ((1 / 2 : ℝ) * σt i * cellWidth x i * ((J i.castSucc) ^ 2 + (J i.succ) ^ 2) +
        (σt i - σs i) * cellWidth x i * EBar i * (ΦBar i) ^ 2) :=
    Finset.sum_nonneg fun i _ ↦ hterm_nonneg i
  have hR_nonneg : 0 ≤ E (Fin.last I) * C_R * (Φ (Fin.last I)) ^ 2 :=
    mul_nonneg (mul_nonneg (hE _).le hCR.le) (sq_nonneg _)
  have hL_nonneg : 0 ≤ -(E 0 * C_L * (Φ 0) ^ 2) := by
    have hneg : 0 ≤ E 0 * (-C_L) * (Φ 0) ^ 2 :=
      mul_nonneg (mul_nonneg (hE 0).le (neg_pos.mpr hCL).le) (sq_nonneg _)
    linarith
  have hR_zero : E (Fin.last I) * C_R * (Φ (Fin.last I)) ^ 2 = 0 := by linarith
  have hL_zero : -(E 0 * C_L * (Φ 0) ^ 2) = 0 := by linarith
  have hsum_zero : ∑ i : Fin I,
      ((1 / 2 : ℝ) * σt i * cellWidth x i * ((J i.castSucc) ^ 2 + (J i.succ) ^ 2) +
        (σt i - σs i) * cellWidth x i * EBar i * (ΦBar i) ^ 2) = 0 := by linarith
  have hΦ0 : Φ 0 = 0 := by
    have hprod : (E 0 * (-C_L)) * (Φ 0) ^ 2 = 0 := by linarith
    rcases mul_eq_zero.mp hprod with hcoeff | hsq
    · exact absurd hcoeff (mul_pos (hE 0) (neg_pos.mpr hCL)).ne'
    · exact sq_eq_zero_iff.mp hsq
  have hcell_zero : ∀ i : Fin I,
      (1 / 2 : ℝ) * σt i * cellWidth x i * ((J i.castSucc) ^ 2 + (J i.succ) ^ 2) +
        (σt i - σs i) * cellWidth x i * EBar i * (ΦBar i) ^ 2 = 0 :=
    fun i ↦ (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ hterm_nonneg j)).mp hsum_zero i
      (Finset.mem_univ i)
  have hJ_cell : ∀ i : Fin I, J i.castSucc = 0 ∧ J i.succ = 0 := fun i ↦ by
    have h1 : 0 ≤ (1 / 2 : ℝ) * σt i * cellWidth x i * ((J i.castSucc) ^ 2 + (J i.succ) ^ 2) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (hσt i).le) (hdx i).le)
        (add_nonneg (sq_nonneg _) (sq_nonneg _))
    have h2 : 0 ≤ (σt i - σs i) * cellWidth x i * EBar i * (ΦBar i) ^ 2 :=
      mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr (hσs i)) (hdx i).le) (hEBar i).le)
        (sq_nonneg _)
    have hzero1 : (1 / 2 : ℝ) * σt i * cellWidth x i * ((J i.castSucc) ^ 2 + (J i.succ) ^ 2) = 0 :=
      by linarith [hcell_zero i]
    have hcoeff_pos : 0 < (1 / 2 : ℝ) * σt i * cellWidth x i :=
      mul_pos (mul_pos (by norm_num) (hσt i)) (hdx i)
    have hsq_sum : (J i.castSucc) ^ 2 + (J i.succ) ^ 2 = 0 :=
      (mul_eq_zero.mp hzero1).resolve_left hcoeff_pos.ne'
    exact ⟨sq_eq_zero_iff.mp (by linarith [sq_nonneg (J i.castSucc), sq_nonneg (J i.succ)]),
      sq_eq_zero_iff.mp (by linarith [sq_nonneg (J i.castSucc), sq_nonneg (J i.succ)])⟩
  have hJ0 : J 0 = 0 := by simpa [hΦ0] using h.left_bc
  have hJ : J = 0 := by
    ext j
    induction j using Fin.induction with
    | zero => exact hJ0
    | succ i _ => exact (hJ_cell i).2
  have hEΦ_zero : ∀ j : Fin (I + 1), E j * Φ j = 0 := by
    intro j
    induction j using Fin.induction with
    | zero => simp [hΦ0]
    | succ i ih =>
      have hl : EBar i * ΦBar i - E i.castSucc * Φ i.castSucc = 0 := by
        have hJi : J i.castSucc = 0 := by simp [hJ]
        simpa [hJi] using h.left_moment i
      have hr : E i.succ * Φ i.succ - EBar i * ΦBar i = 0 := by
        have hJi : J i.succ = 0 := by simp [hJ]
        simpa [hJi] using h.right_moment i
      have ih' : E i.castSucc * Φ i.castSucc = 0 := ih
      linarith
  have hΦ : Φ = 0 := by
    ext j
    exact (mul_eq_zero.mp (hEΦ_zero j)).resolve_left (hE j).ne'
  have hΦBar : ΦBar = 0 := by
    ext i
    have hl : EBar i * ΦBar i - E i.castSucc * Φ i.castSucc = 0 := by
      have hJi : J i.castSucc = 0 := by simp [hJ]
      simpa [hJi] using h.left_moment i
    have hprod : EBar i * ΦBar i = 0 := by
      have hΦi : Φ i.castSucc = 0 := by simp [hΦ]
      rw [hΦi, mul_zero, sub_zero] at hl
      exact hl
    exact (mul_eq_zero.mp hprod).resolve_left (hEBar i).ne'
  exact ⟨hΦ, hΦBar, hJ⟩

/-- Linear operator encoding the discrete finite-volume LOQD equations from
`(Fin (I + 1) → ℝ) × (Fin I → ℝ) × (Fin (I + 1) → ℝ)` to
`(Fin I → ℝ) × (Fin I → ℝ) × (Fin I → ℝ) × ℝ × ℝ`. -/
private noncomputable def discreteLOQDOp {I : ℕ} (x : Fin (I + 1) → ℝ)
    (σt σs EBar : Fin I → ℝ) (E : Fin (I + 1) → ℝ) (C_L C_R : ℝ) :
    ((Fin (I + 1) → ℝ) × (Fin I → ℝ) × (Fin (I + 1) → ℝ)) →ₗ[ℝ]
      ((Fin I → ℝ) × (Fin I → ℝ) × (Fin I → ℝ) × ℝ × ℝ) where
  toFun s :=
    (fun i ↦ s.2.2 i.succ - s.2.2 i.castSucc + (σt i - σs i) * cellWidth x i * s.2.1 i,
     fun i ↦ EBar i * s.2.1 i - E i.castSucc * s.1 i.castSucc +
       (1 / 2 : ℝ) * σt i * cellWidth x i * s.2.2 i.castSucc,
     fun i ↦ E i.succ * s.1 i.succ - EBar i * s.2.1 i +
       (1 / 2 : ℝ) * σt i * cellWidth x i * s.2.2 i.succ,
     s.2.2 0 - C_L * s.1 0,
     s.2.2 (Fin.last I) - C_R * s.1 (Fin.last I))
  map_add' s t := by
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply] <;> ring
  map_smul' c s := by
    ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply] <;> ring

private lemma discreteLOQDOp_eq_iff {I : ℕ} (x : Fin (I + 1) → ℝ) (σt σs q EBar : Fin I → ℝ)
    (E : Fin (I + 1) → ℝ) (C_L C_R φInPos jInPos φInNeg jInNeg : ℝ)
    (sol : (Fin (I + 1) → ℝ) × (Fin I → ℝ) × (Fin (I + 1) → ℝ)) :
    discreteLOQDOp x σt σs EBar E C_L C_R sol =
      (fun i ↦ q i * cellWidth x i, 0, 0, jInPos - C_L * φInPos, jInNeg - C_R * φInNeg) ↔
      IsDiscreteLOQDSolution x σt σs q EBar E C_L C_R φInPos jInPos φInNeg jInNeg
        sol.1 sol.2.2 sol.2.1 := by
  simp only [discreteLOQDOp, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk.injEq, funext_iff,
    Pi.zero_apply, isDiscreteLOQDSolution_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, h2, h3, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, h2, h3, by linarith, by linarith⟩

/-- Existence and uniqueness of the discrete finite-volume LOQD solution `(Φ, ΦBar, J)` for
arbitrary distributed source and incoming boundary data under positive widths, cross sections
`0 < σt` with `σs ≤ σt`, positive Eddington factors, and `C_L < 0 < C_R`. -/
theorem existsUnique_discreteLOQD {I : ℕ} (x : Fin (I + 1) → ℝ)
    (σt σs q EBar : Fin I → ℝ) (E : Fin (I + 1) → ℝ)
    (C_L C_R φInPos jInPos φInNeg jInNeg : ℝ)
    (hdx : ∀ i : Fin I, 0 < cellWidth x i) (hσt : ∀ i : Fin I, 0 < σt i)
    (hσs : ∀ i : Fin I, σs i ≤ σt i) (hE : ∀ j : Fin (I + 1), 0 < E j)
    (hEBar : ∀ i : Fin I, 0 < EBar i) (hCL : C_L < 0) (hCR : 0 < C_R) :
    ∃! sol : (Fin (I + 1) → ℝ) × (Fin I → ℝ) × (Fin (I + 1) → ℝ),
      IsDiscreteLOQDSolution x σt σs q EBar E C_L C_R φInPos jInPos φInNeg jInNeg
        sol.1 sol.2.2 sol.2.1 := by
  let L := discreteLOQDOp x σt σs EBar E C_L C_R
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro s hs
    have hsol : IsDiscreteLOQDSolution x σt σs 0 EBar E C_L C_R 0 0 0 0 s.1 s.2.2 s.2.1 := by
      have hs' : L s = (fun i : Fin I ↦ (0 : ℝ) * cellWidth x i, 0, 0,
          0 - C_L * 0, 0 - C_R * 0) := by
        rw [hs]
        ext <;> simp
      exact (discreteLOQDOp_eq_iff x σt σs 0 EBar E C_L C_R 0 0 0 0 s).mp hs'
    obtain ⟨hΦ, hΦBar, hJ⟩ := discreteLOQD_eq_zero_of_homog hsol hdx hσt hσs hE hEBar hCL hCR
    exact Prod.ext hΦ (Prod.ext hΦBar hJ)
  have hdim : Module.finrank ℝ ((Fin (I + 1) → ℝ) × (Fin I → ℝ) × (Fin (I + 1) → ℝ)) =
      Module.finrank ℝ ((Fin I → ℝ) × (Fin I → ℝ) × (Fin I → ℝ) × ℝ × ℝ) := by
    simp only [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_self]
    omega
  have hbij : Function.Bijective L :=
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩
  let rhs : (Fin I → ℝ) × (Fin I → ℝ) × (Fin I → ℝ) × ℝ × ℝ :=
    (fun i ↦ q i * cellWidth x i, 0, 0, jInPos - C_L * φInPos, jInNeg - C_R * φInNeg)
  obtain ⟨sol, hsol, huniq⟩ := hbij.existsUnique rhs
  refine ⟨sol, ?_, fun sol' hsol' ↦ ?_⟩
  · exact (discreteLOQDOp_eq_iff x σt σs q EBar E C_L C_R φInPos jInPos φInNeg jInNeg sol).mp hsol
  · exact huniq sol'
      ((discreteLOQDOp_eq_iff x σt σs q EBar E C_L C_R φInPos jInPos φInNeg jInNeg sol').mpr hsol')

end DiscreteLOQD

/-! ### 3. Discrete Macro Component and Micro Residual Source -/

section MacroMicroDiscrete

/-- Cell-edge $P_1$ discrete macro component
$\Psi_j(\mu) = \frac{1}{2}(\Phi_j + 3\mu J_j)$. -/
@[expose] noncomputable def macroEdgeP1 {I : ℕ} (Φ J : Fin (I + 1) → ℝ) (j : Fin (I + 1))
    (μ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (Φ j + 3 * μ * J j)

/-- Definitional unfolding of `macroEdgeP1`. -/
theorem macroEdgeP1_def {I : ℕ} (Φ J : Fin (I + 1) → ℝ) (j : Fin (I + 1)) (μ : ℝ) :
    macroEdgeP1 Φ J j μ = (1 / 2 : ℝ) * (Φ j + 3 * μ * J j) :=
  rfl

/-- Cell-average $P_1$ discrete macro component
$\bar\Psi_i(\mu) = \frac{1}{2}(\bar\Phi_i + \frac{3}{2}\mu(J_{i+1} + J_i))$. -/
@[expose] noncomputable def macroCellAvgP1 {I : ℕ} (ΦBar : Fin I → ℝ) (J : Fin (I + 1) → ℝ)
    (i : Fin I) (μ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (ΦBar i + (3 / 2 : ℝ) * μ * (J i.succ + J i.castSucc))

/-- Definitional unfolding of `macroCellAvgP1`. -/
theorem macroCellAvgP1_def {I : ℕ} (ΦBar : Fin I → ℝ) (J : Fin (I + 1) → ℝ) (i : Fin I) (μ : ℝ) :
    macroCellAvgP1 ΦBar J i μ =
      (1 / 2 : ℝ) * (ΦBar i + (3 / 2 : ℝ) * μ * (J i.succ + J i.castSucc)) :=
  rfl

/-- Cell-averaged discrete micro-component source $\bar Q_{\Psi,i}(\mu)$ driven by the discrete
macro component. -/
@[expose] noncomputable def discreteMicroSource {I : ℕ} (x : Fin (I + 1) → ℝ)
    (σt σs q ΦBar : Fin I → ℝ) (Φ J : Fin (I + 1) → ℝ) (i : Fin I) (μ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * σs i * ΦBar i + (1 / 2 : ℝ) * q i -
    (μ / cellWidth x i) * (macroEdgeP1 Φ J i.succ μ - macroEdgeP1 Φ J i.castSucc μ) -
    σt i * macroCellAvgP1 ΦBar J i μ

/-- Definitional unfolding of `discreteMicroSource`. -/
theorem discreteMicroSource_def {I : ℕ} (x : Fin (I + 1) → ℝ) (σt σs q ΦBar : Fin I → ℝ)
    (Φ J : Fin (I + 1) → ℝ) (i : Fin I) (μ : ℝ) :
    discreteMicroSource x σt σs q ΦBar Φ J i μ =
      (1 / 2 : ℝ) * σs i * ΦBar i + (1 / 2 : ℝ) * q i -
        (μ / cellWidth x i) * (macroEdgeP1 Φ J i.succ μ - macroEdgeP1 Φ J i.castSucc μ) -
        σt i * macroCellAvgP1 ΦBar J i μ :=
  rfl

private lemma integral_cubic_neg_one_one (a b c d : ℝ) :
    (∫ μ in (-1 : ℝ)..1, (a + b * μ + c * μ ^ 2 + d * μ ^ 3)) = 2 * a + (2 / 3 : ℝ) * c := by
  have hint : ∀ k : ℕ, IntervalIntegrable (fun μ : ℝ ↦ μ ^ k) volume (-1 : ℝ) 1 := fun k ↦
    (continuous_pow k).intervalIntegrable _ _
  have hc0 : IntervalIntegrable (fun _ : ℝ ↦ a) volume (-1 : ℝ) 1 := intervalIntegrable_const
  have hc1 : IntervalIntegrable (fun μ : ℝ ↦ b * μ) volume (-1 : ℝ) 1 :=
    (continuous_const.mul continuous_id).intervalIntegrable _ _
  have hc2 : IntervalIntegrable (fun μ : ℝ ↦ c * μ ^ 2) volume (-1 : ℝ) 1 :=
    (hint 2).const_mul c
  have hc3 : IntervalIntegrable (fun μ : ℝ ↦ d * μ ^ 3) volume (-1 : ℝ) 1 :=
    (hint 3).const_mul d
  rw [intervalIntegral.integral_add ((hc0.add hc1).add hc2) hc3,
    intervalIntegral.integral_add (hc0.add hc1) hc2,
    intervalIntegral.integral_add hc0 hc1,
    intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  have hp1 : (∫ μ in (-1 : ℝ)..1, μ) = 0 := by simp
  have hp2 : (∫ μ in (-1 : ℝ)..1, μ ^ 2) = 2 / 3 := by
    rw [integral_pow]
    norm_num
  have hp3 : (∫ μ in (-1 : ℝ)..1, μ ^ 3) = 0 := by
    rw [integral_pow]
    norm_num
  rw [hp1, hp2, hp3]
  ring

/-- Zeroth angular moment of the cell-edge discrete macro component `macroEdgeP1`. -/
theorem integral_macroEdgeP1 {I : ℕ} (Φ J : Fin (I + 1) → ℝ) (j : Fin (I + 1)) :
    (∫ μ in (-1 : ℝ)..1, macroEdgeP1 Φ J j μ) = Φ j := by
  have hfun : (fun μ ↦ macroEdgeP1 Φ J j μ) =
      fun μ ↦ (1 / 2 : ℝ) * Φ j + ((3 / 2 : ℝ) * J j) * μ + 0 * μ ^ 2 + 0 * μ ^ 3 := by
    funext μ
    rw [macroEdgeP1_def]
    ring
  rw [hfun, integral_cubic_neg_one_one]
  ring

/-- First angular moment of the cell-edge discrete macro component `macroEdgeP1`. -/
theorem integral_mul_macroEdgeP1 {I : ℕ} (Φ J : Fin (I + 1) → ℝ) (j : Fin (I + 1)) :
    (∫ μ in (-1 : ℝ)..1, μ * macroEdgeP1 Φ J j μ) = J j := by
  have hfun : (fun μ ↦ μ * macroEdgeP1 Φ J j μ) =
      fun μ ↦ 0 + ((1 / 2 : ℝ) * Φ j) * μ + ((3 / 2 : ℝ) * J j) * μ ^ 2 + 0 * μ ^ 3 := by
    funext μ
    rw [macroEdgeP1_def]
    ring
  rw [hfun, integral_cubic_neg_one_one]
  ring

/-- Second angular moment of the cell-edge discrete macro component `macroEdgeP1`. -/
theorem integral_sq_mul_macroEdgeP1 {I : ℕ} (Φ J : Fin (I + 1) → ℝ) (j : Fin (I + 1)) :
    (∫ μ in (-1 : ℝ)..1, μ ^ 2 * macroEdgeP1 Φ J j μ) = (1 / 3 : ℝ) * Φ j := by
  have hfun : (fun μ ↦ μ ^ 2 * macroEdgeP1 Φ J j μ) =
      fun μ ↦ 0 + 0 * μ + ((1 / 2 : ℝ) * Φ j) * μ ^ 2 + ((3 / 2 : ℝ) * J j) * μ ^ 3 := by
    funext μ
    rw [macroEdgeP1_def]
    ring
  rw [hfun, integral_cubic_neg_one_one]
  ring

/-- Zeroth angular moment of the cell-average discrete macro component `macroCellAvgP1`. -/
theorem integral_macroCellAvgP1 {I : ℕ} (ΦBar : Fin I → ℝ) (J : Fin (I + 1) → ℝ) (i : Fin I) :
    (∫ μ in (-1 : ℝ)..1, macroCellAvgP1 ΦBar J i μ) = ΦBar i := by
  have hfun : (fun μ ↦ macroCellAvgP1 ΦBar J i μ) =
      fun μ ↦ (1 / 2 : ℝ) * ΦBar i + ((3 / 4 : ℝ) * (J i.succ + J i.castSucc)) * μ +
        0 * μ ^ 2 + 0 * μ ^ 3 := by
    funext μ
    rw [macroCellAvgP1_def]
    ring
  rw [hfun, integral_cubic_neg_one_one]
  ring

/-- First angular moment of the cell-average discrete macro component `macroCellAvgP1`. -/
theorem integral_mul_macroCellAvgP1 {I : ℕ} (ΦBar : Fin I → ℝ) (J : Fin (I + 1) → ℝ)
    (i : Fin I) :
    (∫ μ in (-1 : ℝ)..1, μ * macroCellAvgP1 ΦBar J i μ) =
      (1 / 2 : ℝ) * (J i.succ + J i.castSucc) := by
  have hfun : (fun μ ↦ μ * macroCellAvgP1 ΦBar J i μ) =
      fun μ ↦ 0 + ((1 / 2 : ℝ) * ΦBar i) * μ +
        ((3 / 4 : ℝ) * (J i.succ + J i.castSucc)) * μ ^ 2 + 0 * μ ^ 3 := by
    funext μ
    rw [macroCellAvgP1_def]
    ring
  rw [hfun, integral_cubic_neg_one_one]
  ring

/-- Second angular moment of the cell-average discrete macro component `macroCellAvgP1`. -/
theorem integral_sq_mul_macroCellAvgP1 {I : ℕ} (ΦBar : Fin I → ℝ) (J : Fin (I + 1) → ℝ)
    (i : Fin I) :
    (∫ μ in (-1 : ℝ)..1, μ ^ 2 * macroCellAvgP1 ΦBar J i μ) = (1 / 3 : ℝ) * ΦBar i := by
  have hfun : (fun μ ↦ μ ^ 2 * macroCellAvgP1 ΦBar J i μ) =
      fun μ ↦ 0 + 0 * μ + ((1 / 2 : ℝ) * ΦBar i) * μ ^ 2 +
        ((3 / 4 : ℝ) * (J i.succ + J i.castSucc)) * μ ^ 3 := by
    funext μ
    rw [macroCellAvgP1_def]
    ring
  rw [hfun, integral_cubic_neg_one_one]
  ring

/-- Zeroth angular moment of the discrete micro-component source `discreteMicroSource`. -/
theorem integral_discreteMicroSource {I : ℕ} (x : Fin (I + 1) → ℝ) (σt σs q ΦBar : Fin I → ℝ)
    (Φ J : Fin (I + 1) → ℝ) (i : Fin I) :
    (∫ μ in (-1 : ℝ)..1, discreteMicroSource x σt σs q ΦBar Φ J i μ) =
      σs i * ΦBar i + q i - (J i.succ - J i.castSucc) / cellWidth x i - σt i * ΦBar i := by
  have hfun : (fun μ ↦ discreteMicroSource x σt σs q ΦBar Φ J i μ) =
      fun μ ↦ ((1 / 2 : ℝ) * σs i * ΦBar i + (1 / 2 : ℝ) * q i - (1 / 2 : ℝ) * σt i * ΦBar i) +
        (-(1 / (2 * cellWidth x i)) * (Φ i.succ - Φ i.castSucc) -
          (3 / 4 : ℝ) * σt i * (J i.succ + J i.castSucc)) * μ +
        (-(3 / (2 * cellWidth x i)) * (J i.succ - J i.castSucc)) * μ ^ 2 + 0 * μ ^ 3 := by
    funext μ
    rw [discreteMicroSource_def, macroEdgeP1_def, macroEdgeP1_def, macroCellAvgP1_def]
    ring
  rw [hfun, integral_cubic_neg_one_one]
  ring

/-- Conservation property: the zeroth angular moment of `discreteMicroSource` vanishes on cell `i`
whenever the discrete cell-balance equation holds and `cellWidth x i ≠ 0`. -/
theorem integral_discreteMicroSource_eq_zero_of_balance {I : ℕ} {x : Fin (I + 1) → ℝ}
    {σt σs q ΦBar : Fin I → ℝ} {Φ J : Fin (I + 1) → ℝ} {i : Fin I} (hdx : cellWidth x i ≠ 0)
    (hbal : J i.succ - J i.castSucc + (σt i - σs i) * cellWidth x i * ΦBar i =
      q i * cellWidth x i) :
    (∫ μ in (-1 : ℝ)..1, discreteMicroSource x σt σs q ΦBar Φ J i μ) = 0 := by
  rw [integral_discreteMicroSource]
  field_simp
  linarith

/-- First angular moment of the discrete micro-component source `discreteMicroSource`. -/
theorem integral_mul_discreteMicroSource {I : ℕ} (x : Fin (I + 1) → ℝ) (σt σs q ΦBar : Fin I → ℝ)
    (Φ J : Fin (I + 1) → ℝ) (i : Fin I) :
    (∫ μ in (-1 : ℝ)..1, μ * discreteMicroSource x σt σs q ΦBar Φ J i μ) =
      -((1 / 3 : ℝ) * (Φ i.succ - Φ i.castSucc) / cellWidth x i +
        (1 / 2 : ℝ) * σt i * (J i.succ + J i.castSucc)) := by
  have hfun : (fun μ ↦ μ * discreteMicroSource x σt σs q ΦBar Φ J i μ) =
      fun μ ↦ 0 +
        ((1 / 2 : ℝ) * σs i * ΦBar i + (1 / 2 : ℝ) * q i - (1 / 2 : ℝ) * σt i * ΦBar i) * μ +
        (-(1 / (2 * cellWidth x i)) * (Φ i.succ - Φ i.castSucc) -
          (3 / 4 : ℝ) * σt i * (J i.succ + J i.castSucc)) * μ ^ 2 +
        (-(3 / (2 * cellWidth x i)) * (J i.succ - J i.castSucc)) * μ ^ 3 := by
    funext μ
    rw [discreteMicroSource_def, macroEdgeP1_def, macroEdgeP1_def, macroCellAvgP1_def]
    ring
  rw [hfun, integral_cubic_neg_one_one]
  ring

/-- When the Eddington factors take the $P_1$ value `1 / 3` and the half-cell moment equations hold
with `cellWidth x i ≠ 0`, the first angular moment of `discreteMicroSource` vanishes. -/
theorem integral_mul_discreteMicroSource_eq_zero_of_moment {I : ℕ} {x : Fin (I + 1) → ℝ}
    {σt σs q EBar ΦBar : Fin I → ℝ} {E Φ J : Fin (I + 1) → ℝ} {i : Fin I}
    (hdx : cellWidth x i ≠ 0) (hEl : E i.castSucc = 1 / 3) (hEr : E i.succ = 1 / 3)
    (hEBar : EBar i = 1 / 3)
    (hl : EBar i * ΦBar i - E i.castSucc * Φ i.castSucc +
      (1 / 2 : ℝ) * σt i * cellWidth x i * J i.castSucc = 0)
    (hr : E i.succ * Φ i.succ - EBar i * ΦBar i +
      (1 / 2 : ℝ) * σt i * cellWidth x i * J i.succ = 0) :
    (∫ μ in (-1 : ℝ)..1, μ * discreteMicroSource x σt σs q ΦBar Φ J i μ) = 0 := by
  rw [integral_mul_discreteMicroSource]
  rw [hEl, hEBar] at hl
  rw [hEr, hEBar] at hr
  have hfull : (1 / 3 : ℝ) * (Φ i.succ - Φ i.castSucc) +
      (1 / 2 : ℝ) * σt i * cellWidth x i * (J i.succ + J i.castSucc) = 0 := by
    linarith
  field_simp
  linarith

/-- On cell `[x i.castSucc, x i.succ]`, `discreteMicroSource` equals the cell average of the
continuous micro residual source $Q_\Psi(t, \mu)$ whenever `φ` and `J` are continuously
differentiable on the cell and `J` has the trapezoidal cell average `(J(x_{i+1}) + J(x_i)) / 2`
(for example, when `J` is piecewise linear). -/
theorem discreteMicroSource_eq_cellAverage {I : ℕ} (x : Fin (I + 1) → ℝ)
    (σt σs q : Fin I → ℝ) {φ φ' J J' : ℝ → ℝ} (i : Fin I) (μ : ℝ)
    (hlt : x i.castSucc < x i.succ)
    (hφ : ∀ t ∈ Icc (x i.castSucc) (x i.succ),
      HasDerivWithinAt φ (φ' t) (Icc (x i.castSucc) (x i.succ)) t)
    (hφ' : ContinuousOn φ' (Icc (x i.castSucc) (x i.succ)))
    (hJ : ∀ t ∈ Icc (x i.castSucc) (x i.succ),
      HasDerivWithinAt J (J' t) (Icc (x i.castSucc) (x i.succ)) t)
    (hJ' : ContinuousOn J' (Icc (x i.castSucc) (x i.succ)))
    (hJavg : cellAverage J x i = (J (x i.succ) + J (x i.castSucc)) / 2) :
    discreteMicroSource x σt σs q (fun k ↦ cellAverage φ x k)
        (fun j ↦ φ (x j)) (fun j ↦ J (x j)) i μ =
      (cellWidth x i)⁻¹ * ∫ t in x i.castSucc..x i.succ,
        ((1 / 2 : ℝ) * (σs i * φ t + q i) - μ * ((1 / 2 : ℝ) * (φ' t + 3 * μ * J' t)) -
          σt i * ((1 / 2 : ℝ) * (φ t + 3 * μ * J t))) := by
  have hle : x i.castSucc ≤ x i.succ := hlt.le
  have hdx : cellWidth x i ≠ 0 := (sub_pos.mpr hlt).ne'
  have hφ_cont : ContinuousOn φ (Icc (x i.castSucc) (x i.succ)) := fun t ht ↦
    (hφ t ht).continuousWithinAt
  have hJ_cont : ContinuousOn J (Icc (x i.castSucc) (x i.succ)) := fun t ht ↦
    (hJ t ht).continuousWithinAt
  have hint_φ : IntervalIntegrable φ volume (x i.castSucc) (x i.succ) :=
    hφ_cont.intervalIntegrable_of_Icc hle
  have hint_J : IntervalIntegrable J volume (x i.castSucc) (x i.succ) :=
    hJ_cont.intervalIntegrable_of_Icc hle
  have hint_φ' : IntervalIntegrable φ' volume (x i.castSucc) (x i.succ) :=
    hφ'.intervalIntegrable_of_Icc hle
  have hint_J' : IntervalIntegrable J' volume (x i.castSucc) (x i.succ) :=
    hJ'.intervalIntegrable_of_Icc hle
  have hftc_φ : ∫ t in x i.castSucc..x i.succ, φ' t = φ (x i.succ) - φ (x i.castSucc) :=
    intervalIntegral_eq_sub_of_hasDerivWithinAt_Icc hle hφ hφ'
  have hftc_J : ∫ t in x i.castSucc..x i.succ, J' t = J (x i.succ) - J (x i.castSucc) :=
    intervalIntegral_eq_sub_of_hasDerivWithinAt_Icc hle hJ hJ'
  have hterm1 : IntervalIntegrable (fun t ↦ (1 / 2 : ℝ) * (σs i * φ t + q i))
      volume (x i.castSucc) (x i.succ) :=
    ((hint_φ.const_mul _).add intervalIntegrable_const).const_mul _
  have hterm2 : IntervalIntegrable (fun t ↦ μ * ((1 / 2 : ℝ) * (φ' t + 3 * μ * J' t)))
      volume (x i.castSucc) (x i.succ) :=
    ((hint_φ'.add (hint_J'.const_mul _)).const_mul _).const_mul _
  have hterm3 : IntervalIntegrable (fun t ↦ σt i * ((1 / 2 : ℝ) * (φ t + 3 * μ * J t)))
      volume (x i.castSucc) (x i.succ) :=
    ((hint_φ.add (hint_J.const_mul _)).const_mul _).const_mul _
  rw [intervalIntegral.integral_sub (hterm1.sub hterm2) hterm3,
    intervalIntegral.integral_sub hterm1 hterm2]
  have hi1 : (∫ t in x i.castSucc..x i.succ, (1 / 2 : ℝ) * (σs i * φ t + q i)) =
      (1 / 2 : ℝ) * (σs i * (cellWidth x i * cellAverage φ x i) + q i * cellWidth x i) := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hint_φ.const_mul _) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
      ← cellWidth_def, ← cellWidth_mul_cellAverage φ hdx]
    ring
  have hi2 : (∫ t in x i.castSucc..x i.succ, μ * ((1 / 2 : ℝ) * (φ' t + 3 * μ * J' t))) =
      μ * ((1 / 2 : ℝ) * ((φ (x i.succ) - φ (x i.castSucc)) +
        3 * μ * (J (x i.succ) - J (x i.castSucc)))) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add hint_φ' (hint_J'.const_mul _),
      intervalIntegral.integral_const_mul, hftc_φ, hftc_J]
  have hi3 : (∫ t in x i.castSucc..x i.succ, σt i * ((1 / 2 : ℝ) * (φ t + 3 * μ * J t))) =
      σt i * ((1 / 2 : ℝ) * (cellWidth x i * cellAverage φ x i +
        3 * μ * (cellWidth x i * cellAverage J x i))) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add hint_φ (hint_J.const_mul _),
      intervalIntegral.integral_const_mul, ← cellWidth_mul_cellAverage φ hdx,
      ← cellWidth_mul_cellAverage J hdx]
  rw [hi1, hi2, hi3, hJavg, discreteMicroSource_def, macroEdgeP1_def, macroEdgeP1_def,
    macroCellAvgP1_def]
  field_simp
  ring

/-- Specialization of `discreteMicroSource_eq_cellAverage` to a piecewise-linear current `J`
agreeing with `t ↦ a * t + b` on cell `[x i.castSucc, x i.succ]`. -/
theorem discreteMicroSource_eq_cellAverage_of_affineOn {I : ℕ} (x : Fin (I + 1) → ℝ)
    (σt σs q : Fin I → ℝ) {φ φ' J : ℝ → ℝ} (i : Fin I) (μ a b : ℝ)
    (hlt : x i.castSucc < x i.succ)
    (hφ : ∀ t ∈ Icc (x i.castSucc) (x i.succ),
      HasDerivWithinAt φ (φ' t) (Icc (x i.castSucc) (x i.succ)) t)
    (hφ' : ContinuousOn φ' (Icc (x i.castSucc) (x i.succ)))
    (hJaff : ∀ t ∈ Icc (x i.castSucc) (x i.succ), J t = a * t + b) :
    discreteMicroSource x σt σs q (fun k ↦ cellAverage φ x k)
        (fun j ↦ φ (x j)) (fun j ↦ J (x j)) i μ =
      (cellWidth x i)⁻¹ * ∫ t in x i.castSucc..x i.succ,
        ((1 / 2 : ℝ) * (σs i * φ t + q i) - μ * ((1 / 2 : ℝ) * (φ' t + 3 * μ * a)) -
          σt i * ((1 / 2 : ℝ) * (φ t + 3 * μ * J t))) := by
  have hJ : ∀ t ∈ Icc (x i.castSucc) (x i.succ),
      HasDerivWithinAt J a (Icc (x i.castSucc) (x i.succ)) t := fun t ht ↦ by
    have had : HasDerivWithinAt (fun u : ℝ ↦ a * u + b) a (Icc (x i.castSucc) (x i.succ)) t := by
      simpa using ((hasDerivAt_id t).const_mul a |>.add_const b).hasDerivWithinAt
    exact had.congr (fun u hu ↦ hJaff u hu) (hJaff t ht)
  exact discreteMicroSource_eq_cellAverage x σt σs q i μ hlt hφ hφ' hJ continuousOn_const
    (cellAverage_eq_midpoint_of_affineOn hlt a b hJaff)

end MacroMicroDiscrete

/-! ### 4. Non-Vacuity and Source-Errata Witnesses -/

section Witnesses

/-- Uniform 2-cell mesh `0 < 1 < 2` on `[0, 2]`. -/
@[expose] noncomputable def uniformTwoCellMesh : Fin 3 → ℝ :=
  fun j ↦ (j : ℝ)

/-- `uniformTwoCellMesh` is a valid slab mesh on `[0, 2]`. -/
theorem isSlabMesh_uniformTwoCellMesh : IsSlabMesh 2 uniformTwoCellMesh := by
  refine ⟨by norm_num, ?_, ?_, ?_⟩
  · intro a b hab
    exact Nat.cast_lt.mpr hab
  · simp [uniformTwoCellMesh]
  · norm_num [uniformTwoCellMesh]

/-- Concrete isotropic constant solution (`Φ = 2`, `ΦBar = 2`, `J = 0`, `E = EBar = 1 / 3`,
`C_L = -1 / 2`, `C_R = 1 / 2`, `σt = 1`, `σs = 1 / 2`, `q = 1`, `φInPos = φInNeg = 1`,
`jInPos = 1 / 2`, `jInNeg = -1 / 2`) of the discrete LOQD system on `uniformTwoCellMesh`. -/
theorem isDiscreteLOQDSolution_isotropicTwoCell :
    IsDiscreteLOQDSolution uniformTwoCellMesh (fun _ ↦ 1) (fun _ ↦ 1 / 2) (fun _ ↦ 1)
      (fun _ ↦ 1 / 3) (fun _ ↦ 1 / 3) (-1 / 2) (1 / 2) 1 (1 / 2) 1 (-1 / 2)
      (fun _ ↦ 2) 0 (fun _ ↦ 2) := by
  have hcw : ∀ i : Fin 2, cellWidth uniformTwoCellMesh i = 1 := fun i ↦ by
    fin_cases i <;> norm_num [cellWidth_def, uniformTwoCellMesh]
  rw [isDiscreteLOQDSolution_iff]
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, ?_, ?_⟩
  · rw [hcw i]
    norm_num
  · rw [hcw i]
    norm_num
  · rw [hcw i]
    norm_num
  · norm_num
  · norm_num

/-- On the isotropic constant solution, the discrete micro source vanishes identically. -/
theorem discreteMicroSource_isotropicTwoCell (i : Fin 2) (μ : ℝ) :
    discreteMicroSource uniformTwoCellMesh (fun _ ↦ 1) (fun _ ↦ 1 / 2) (fun _ ↦ 1)
      (fun _ ↦ 2) (fun _ ↦ 2) 0 i μ = 0 := by
  have hcw : cellWidth uniformTwoCellMesh i = 1 := by
    fin_cases i <;> norm_num [cellWidth_def, uniformTwoCellMesh]
  rw [discreteMicroSource_def, macroEdgeP1_def, macroEdgeP1_def, macroCellAvgP1_def, hcw]
  norm_num

/-- Joint non-vacuity witness showing that a valid slab mesh, all positivity and stability
hypotheses of `existsUnique_discreteLOQD`, and a discrete LOQD solution coexist on a nontrivial
2-cell problem. -/
theorem exists_nonvacuous_discreteLOQDSolution :
    ∃ (I : ℕ) (X : ℝ) (x : Fin (I + 1) → ℝ) (σt σs q EBar : Fin I → ℝ)
      (E : Fin (I + 1) → ℝ) (C_L C_R φInPos jInPos φInNeg jInNeg : ℝ)
      (Φ J : Fin (I + 1) → ℝ) (ΦBar : Fin I → ℝ),
      IsSlabMesh X x ∧
      (∀ i : Fin I, 0 < cellWidth x i) ∧
      (∀ i : Fin I, 0 < σt i) ∧
      (∀ i : Fin I, σs i ≤ σt i) ∧
      (∀ j : Fin (I + 1), 0 < E j) ∧
      (∀ i : Fin I, 0 < EBar i) ∧
      C_L < 0 ∧ 0 < C_R ∧
      IsDiscreteLOQDSolution x σt σs q EBar E C_L C_R φInPos jInPos φInNeg jInNeg Φ J ΦBar := by
  refine ⟨2, 2, uniformTwoCellMesh, (fun _ ↦ 1), (fun _ ↦ 1 / 2), (fun _ ↦ 1),
    (fun _ ↦ 1 / 3), (fun _ ↦ 1 / 3), (-1 / 2), (1 / 2), 1, (1 / 2), 1, (-1 / 2),
    (fun _ ↦ 2), 0, (fun _ ↦ 2), isSlabMesh_uniformTwoCellMesh,
    fun i ↦ cellWidth_pos isSlabMesh_uniformTwoCellMesh.strictMono i,
    fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ ↦ by norm_num,
    by norm_num, by norm_num, isDiscreteLOQDSolution_isotropicTwoCell⟩

/-- Concrete non-constant, nonzero-current discrete LOQD solution on `uniformTwoCellMesh`:
purely scattering medium (`σt = σs = 1`, `q = 0`) with `J ≡ 1`, `Φ = ![8, 5, 2]`, and
`ΦBar = ![13 / 2, 7 / 2]`. -/
theorem isDiscreteLOQDSolution_linearCurrentTwoCell :
    IsDiscreteLOQDSolution uniformTwoCellMesh (fun _ ↦ 1) (fun _ ↦ 1) 0
      (fun _ ↦ 1 / 3) (fun _ ↦ 1 / 3) (-1 / 2) (1 / 2) 9 (1 / 2) 0 0
      ![8, 5, 2] (fun _ ↦ 1) ![13 / 2, 7 / 2] := by
  have hcw : ∀ i : Fin 2, cellWidth uniformTwoCellMesh i = 1 := fun i ↦ by
    fin_cases i <;> norm_num [cellWidth_def, uniformTwoCellMesh]
  rw [isDiscreteLOQDSolution_iff]
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, ?_, ?_⟩
  · fin_cases i <;> simp [hcw]
  · fin_cases i <;> · rw [hcw _]; norm_num
  · fin_cases i <;> · rw [hcw _]; norm_num
  · norm_num
  · norm_num

/-- Counterexample demonstrating the Section 3 balance-equation index discrepancy on a nonuniform
2-cell mesh `[0, 1, 3]` with smooth solution `J(t) = t`, `φ(t) = 1`, `σt = 1`, `σs = 0`, `q = 2`:
while the integrated continuous balance law holds on cell `0` with `J(x 1) - J(x 0)`, the shifted
index difference `J(x 2) - J(x 1)` violates cell-0 balance (`3 ≠ 2`). -/
theorem section3_balance_index_discrepancy :
    let x : Fin 3 → ℝ := ![0, 1, 3]
    let σt : Fin 2 → ℝ := fun _ ↦ 1
    let σs : Fin 2 → ℝ := fun _ ↦ 0
    let q : Fin 2 → ℝ := fun _ ↦ 2
    let J : ℝ → ℝ := id
    let φ : ℝ → ℝ := fun _ ↦ 1
    IsSlabMesh 3 x ∧
    (∀ i : Fin 2, ∀ t ∈ Icc (x i.castSucc) (x i.succ),
      (1 : ℝ) + (σt i - σs i) * φ t = q i) ∧
    (J (x 1) - J (x 0) + (σt 0 - σs 0) * cellWidth x 0 * cellAverage φ x 0 =
      q 0 * cellWidth x 0) ∧
    (J (x 2) - J (x 1) + (σt 0 - σs 0) * cellWidth x 0 * cellAverage φ x 0 ≠
      q 0 * cellWidth x 0) := by
  intro x σt σs q J φ
  have hsm : StrictMono x := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | norm_num [x]
  have hmesh : IsSlabMesh 3 x := ⟨by norm_num, hsm, by norm_num [x], by norm_num [x]⟩
  have hcw0 : cellWidth x 0 = 1 := by norm_num [cellWidth_def, x]
  have havg0 : cellAverage φ x 0 = 1 := cellAverage_const 1 (by rw [hcw0]; norm_num)
  refine ⟨hmesh, fun i t _ ↦ by norm_num [σt, σs, φ, q], ?_, ?_⟩
  · rw [hcw0, havg0]
    norm_num [J, x, σt, σs, q]
  · rw [hcw0, havg0]
    norm_num [J, x, σt, σs, q]

end Witnesses

end Papers.arxiv_2607_01346
