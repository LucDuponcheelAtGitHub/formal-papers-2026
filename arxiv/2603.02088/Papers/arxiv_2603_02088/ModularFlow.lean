module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clayton Shonkwiler, "Looping Animations
   Using the Modular Flow and Elliptic Functions", arXiv:2603.02088 (v2),
   https://arxiv.org/abs/2603.02088. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.Algebra.Module.ZLattice.Basic

/-!
# The Modular Flow on Planar Lattices

This module formalizes Section "The Modular Flow" of Clayton Shonkwiler's paper
*"Looping Animations Using the Modular Flow and Elliptic Functions"* (`arXiv:2603.02088v2`).

## Main declarations

* `Papers.arxiv_2603_02088.scaleAction`: the multiplicative action of `ℝˣ` on `ℝ²` (`Fin 2 → ℝ`)
  given by `s • (x, y) = (s x, s⁻¹ y)` and the hyperbolic orbit invariant `x * y = c`.
* `Papers.arxiv_2603_02088.modularMatrix`, `Papers.arxiv_2603_02088.modularSL2`,
  `Papers.arxiv_2603_02088.modularFlowVec`, `Papers.arxiv_2603_02088.modularFlowLattice`:
  the additive `ℝ`-action `t • (x, y) = (e^t x, e^{-t} y)` on `ℝ²` and on planar `ℤ`-lattices.
* `Papers.arxiv_2603_02088.covolume_modularFlowLattice`: area preservation of the modular flow
  on fundamental domains (`ZLattice.covolume`).
* `Papers.arxiv_2603_02088.modularOrbitMatrixEq`: the periodic orbit equation
  `U B = diag(e^{t₀}, e^{-t₀}) U` for `B ∈ SL(2, ℤ)` and its equivalence with
  `t₀ • Λ = Λ`.
* `Papers.arxiv_2603_02088.modularOrbitMatrixEq_iff_transpose`,
  `Papers.arxiv_2603_02088.modularOrbitMatrixEq_of_eigenvectors`,
  `Papers.arxiv_2603_02088.exists_periodic_unitArea_of_trace_gt_two`: the general eigenvector
  characterization via `Bᵀ` and construction of periodic unit-area lattices for every hyperbolic
  matrix `B ∈ SL(2, ℤ)` with `2 < B.trace`.

## Source correspondence

* `main-revision.tex`, Section "The Modular Flow" (lines 86–106,
  126), including Equation `\eqref{eq:basic equation}` (lines 102–104).
* See `README.md#formalization-notes` and `Examples.lean` regarding the row-eigenvector
  matrix transpose distinction (`Bᵀ` vs `B`) and determinant sign/normalization conventions at
  lines 95, 107, and 126.
-/

public section

noncomputable section

open Matrix Module Polynomial Submodule
open scoped MatrixGroups

namespace Papers.arxiv_2603_02088

/-! ### Action of `ℝˣ` on `ℝ²` and Hyperbolic Orbits -/

/-- Multiplicative action of `ℝˣ` on `ℝ²` given by `s • (x, y) = (s x, s⁻¹ y)`. -/
def scaleAction (s : ℝˣ) (v : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![(s : ℝ) * v 0, ((s⁻¹ : ℝˣ) : ℝ) * v 1]

/-- Definitional unfolding of `scaleAction`. -/
theorem scaleAction_def (s : ℝˣ) (v : Fin 2 → ℝ) :
    scaleAction s v = ![(s : ℝ) * v 0, ((s⁻¹ : ℝˣ) : ℝ) * v 1] :=
  (rfl)

@[simp]
theorem scaleAction_zero_apply (s : ℝˣ) (v : Fin 2 → ℝ) :
    scaleAction s v 0 = (s : ℝ) * v 0 :=
  (rfl)

@[simp]
theorem scaleAction_one_apply (s : ℝˣ) (v : Fin 2 → ℝ) :
    scaleAction s v 1 = (s : ℝ)⁻¹ * v 1 := by
  simp [scaleAction]

@[simp]
theorem scaleAction_one (v : Fin 2 → ℝ) : scaleAction 1 v = v := by
  ext i
  fin_cases i <;> simp

@[simp]
theorem scaleAction_mul (s₁ s₂ : ℝˣ) (v : Fin 2 → ℝ) :
    scaleAction (s₁ * s₂) v = scaleAction s₁ (scaleAction s₂ v) := by
  ext i
  fin_cases i <;> simp [mul_assoc, mul_comm]

/-- The hyperbolic product `x * y` is invariant under the `ℝˣ`-action. -/
theorem scaleAction_coord_mul (s : ℝˣ) (v : Fin 2 → ℝ) :
    scaleAction s v 0 * scaleAction s v 1 = v 0 * v 1 := by
  simp only [scaleAction_zero_apply, scaleAction_one_apply]
  calc
    (s : ℝ) * v 0 * ((s : ℝ)⁻¹ * v 1)
        = ((s : ℝ) * (s : ℝ)⁻¹) * (v 0 * v 1) := by ring
    _ = v 0 * v 1 := by simp

/-- For `c = v 0 * v 1 ≠ 0`, the `ℝˣ`-orbit of `v` is the hyperbola `{w | w 0 * w 1 = c}`. -/
theorem exists_scaleAction_eq_iff_of_mul_ne_zero {v w : Fin 2 → ℝ} (hv : v 0 * v 1 ≠ 0) :
    (∃ s : ℝˣ, scaleAction s v = w) ↔ w 0 * w 1 = v 0 * v 1 := by
  refine ⟨fun ⟨s, hs⟩ ↦ hs ▸ scaleAction_coord_mul s v, fun hw ↦ ?_⟩
  have hv0 : v 0 ≠ 0 := left_ne_zero_of_mul hv
  have hw0 : w 0 ≠ 0 := left_ne_zero_of_mul (hw.symm ▸ hv)
  let s : ℝˣ := Units.mk0 (w 0 / v 0) (div_ne_zero hw0 hv0)
  refine ⟨s, ?_⟩
  ext i
  fin_cases i
  · change scaleAction s v 0 = w 0
    simp [s, div_mul_cancel₀ _ hv0]
  · change scaleAction s v 1 = w 1
    rw [scaleAction_one_apply]
    simp only [Units.val_mk0, s, inv_div]
    calc
      v 0 / w 0 * v 1 = (v 0 * v 1) / w 0 := by ring
      _ = (w 0 * w 1) / w 0 := by rw [hw]
      _ = w 1 := mul_div_cancel_left₀ _ hw0

/-! ### Modular Flow on `ℝ²` and on Planar Lattices -/

/-- The diagonal flow matrix `diag(e^t, e^{-t})`. -/
def modularMatrix (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![Real.exp t, Real.exp (-t)]

/-- Definitional unfolding of `modularMatrix`. -/
theorem modularMatrix_def (t : ℝ) :
    modularMatrix t = Matrix.diagonal ![Real.exp t, Real.exp (-t)] :=
  (rfl)

@[simp]
theorem modularMatrix_zero : modularMatrix 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [modularMatrix]

theorem modularMatrix_add (t₁ t₂ : ℝ) :
    modularMatrix (t₁ + t₂) = modularMatrix t₁ * modularMatrix t₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [modularMatrix, Matrix.mul_apply, Fin.sum_univ_two, ← Real.exp_add, add_comm]

@[simp]
theorem det_modularMatrix (t : ℝ) : (modularMatrix t).det = 1 := by
  simp [modularMatrix, Matrix.det_diagonal, Fin.prod_univ_two, ← Real.exp_add]

/-- The diagonal modular flow matrix as an element of `SL(2, ℝ)`. -/
def modularSL2 (t : ℝ) : SL(2, ℝ) :=
  ⟨modularMatrix t, det_modularMatrix t⟩

@[simp]
theorem coe_modularSL2 (t : ℝ) : (modularSL2 t : Matrix (Fin 2) (Fin 2) ℝ) = modularMatrix t :=
  (rfl)

@[simp]
theorem modularSL2_zero : modularSL2 0 = 1 :=
  Subtype.ext (by simp [modularSL2, modularMatrix_zero])

theorem modularSL2_add (t₁ t₂ : ℝ) : modularSL2 (t₁ + t₂) = modularSL2 t₁ * modularSL2 t₂ :=
  Subtype.ext (by
    rw [Matrix.SpecialLinearGroup.coe_mul, coe_modularSL2, coe_modularSL2, coe_modularSL2,
      modularMatrix_add])

/-- Action of the modular flow at time `t : ℝ` on `v : Fin 2 → ℝ`, namely
`t • (x, y) = (e^t x, e^{-t} y)`. -/
def modularFlowVec (t : ℝ) (v : Fin 2 → ℝ) : Fin 2 → ℝ :=
  modularMatrix t *ᵥ v

/-- Explicit coordinate formula for `modularFlowVec`. -/
theorem modularFlowVec_eq (t : ℝ) (v : Fin 2 → ℝ) :
    modularFlowVec t v = ![Real.exp t * v 0, Real.exp (-t) * v 1] := by
  ext i
  fin_cases i <;> simp [modularFlowVec, modularMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

@[simp]
theorem modularFlowVec_zero_apply (t : ℝ) (v : Fin 2 → ℝ) :
    modularFlowVec t v 0 = Real.exp t * v 0 := by
  rw [modularFlowVec_eq]; rfl

@[simp]
theorem modularFlowVec_one_apply (t : ℝ) (v : Fin 2 → ℝ) :
    modularFlowVec t v 1 = Real.exp (-t) * v 1 := by
  rw [modularFlowVec_eq]; rfl

theorem modularFlowVec_eq_scaleAction (t : ℝ) (v : Fin 2 → ℝ) :
    modularFlowVec t v = scaleAction (Units.mk0 (Real.exp t) (Real.exp_ne_zero t)) v := by
  ext i
  fin_cases i <;> simp [Real.exp_neg]

@[simp]
theorem modularFlowVec_zero (v : Fin 2 → ℝ) : modularFlowVec 0 v = v := by
  simp [modularFlowVec]

theorem modularFlowVec_add (t₁ t₂ : ℝ) (v : Fin 2 → ℝ) :
    modularFlowVec (t₁ + t₂) v = modularFlowVec t₁ (modularFlowVec t₂ v) := by
  simp [modularFlowVec, modularMatrix_add, Matrix.mulVec_mulVec]

/-- The modular flow at time `t` as an `ℝ`-linear automorphism of `Fin 2 → ℝ`. -/
def modularFlowLinearEquiv (t : ℝ) : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) :=
  (modularSL2 t).toLin'

@[simp]
theorem modularFlowLinearEquiv_apply (t : ℝ) (v : Fin 2 → ℝ) :
    modularFlowLinearEquiv t v = modularFlowVec t v :=
  (rfl)

@[simp]
theorem modularFlowLinearEquiv_symm (t : ℝ) :
    (modularFlowLinearEquiv t).symm = modularFlowLinearEquiv (-t) := by
  apply LinearEquiv.ext
  intro v
  rw [LinearEquiv.symm_apply_eq]
  simp [← modularFlowVec_add]

/-- The modular flow at time `t` as a continuous `ℝ`-linear automorphism of `Fin 2 → ℝ`. -/
def modularFlowCLE (t : ℝ) : (Fin 2 → ℝ) ≃L[ℝ] (Fin 2 → ℝ) :=
  (modularFlowLinearEquiv t).toContinuousLinearEquiv

@[simp]
theorem coe_modularFlowCLE (t : ℝ) : ⇑(modularFlowCLE t) = modularFlowVec t :=
  (rfl)

/-- Image of a planar `ℤ`-lattice `L ⊆ ℝ²` under the modular flow at time `t : ℝ`. -/
def modularFlowLattice (t : ℝ) (L : Submodule ℤ (Fin 2 → ℝ)) : Submodule ℤ (Fin 2 → ℝ) :=
  L.map ((modularFlowLinearEquiv t).toLinearMap.restrictScalars ℤ)

/-- Definitional unfolding of `modularFlowLattice`. -/
theorem modularFlowLattice_def (t : ℝ) (L : Submodule ℤ (Fin 2 → ℝ)) :
    modularFlowLattice t L = L.map ((modularFlowLinearEquiv t).toLinearMap.restrictScalars ℤ) :=
  (rfl)

@[simp]
theorem mem_modularFlowLattice_iff {t : ℝ} {L : Submodule ℤ (Fin 2 → ℝ)} {v : Fin 2 → ℝ} :
    v ∈ modularFlowLattice t L ↔ modularFlowVec (-t) v ∈ L := by
  simp only [modularFlowLattice, Submodule.mem_map, LinearMap.coe_restrictScalars,
    LinearEquiv.coe_coe, modularFlowLinearEquiv_apply]
  refine ⟨fun ⟨w, hw, hweq⟩ ↦ ?_, fun hv ↦ ⟨modularFlowVec (-t) v, hv, ?_⟩⟩
  · have h1 : modularFlowVec (-t) (modularFlowVec t w) = w := by
      rw [← modularFlowVec_add, neg_add_cancel, modularFlowVec_zero]
    rwa [← hweq, h1]
  · rw [← modularFlowVec_add, add_neg_cancel, modularFlowVec_zero]

@[simp]
theorem modularFlowLattice_zero (L : Submodule ℤ (Fin 2 → ℝ)) :
    modularFlowLattice 0 L = L := by
  ext v
  simp

theorem modularFlowLattice_add (t₁ t₂ : ℝ) (L : Submodule ℤ (Fin 2 → ℝ)) :
    modularFlowLattice (t₁ + t₂) L = modularFlowLattice t₁ (modularFlowLattice t₂ L) := by
  ext v
  simp only [mem_modularFlowLattice_iff]
  have h1 : modularFlowVec (-(t₁ + t₂)) v = modularFlowVec (-t₂) (modularFlowVec (-t₁) v) := by
    rw [← modularFlowVec_add]
    ring_nf
  rw [h1]

theorem modularFlowLattice_span {s : Set (Fin 2 → ℝ)} (t : ℝ) :
    modularFlowLattice t (Submodule.span ℤ s) =
      Submodule.span ℤ (modularFlowVec t '' s) := by
  rw [modularFlowLattice_def, Submodule.map_span]
  rfl

theorem discreteTopology_modularFlowLattice (t : ℝ) (L : Submodule ℤ (Fin 2 → ℝ))
    [DiscreteTopology L] : DiscreteTopology (modularFlowLattice t L) := by
  have hcomap : modularFlowLattice t L = ZLattice.comap ℝ L (modularFlowCLE (-t)).toLinearMap := by
    ext v
    simp [ZLattice.mem_comap]
  rw [hcomap]
  infer_instance

theorem isZLattice_modularFlowLattice (t : ℝ) (L : Submodule ℤ (Fin 2 → ℝ))
    [DiscreteTopology L] [IsZLattice ℝ L] [DiscreteTopology (modularFlowLattice t L)] :
    IsZLattice ℝ (modularFlowLattice t L) := by
  have hcomap : modularFlowLattice t L = ZLattice.comap ℝ L (modularFlowCLE (-t)).toLinearMap := by
    ext v
    simp [ZLattice.mem_comap]
  refine ⟨?_⟩
  have htop :=
    (inferInstance : IsZLattice ℝ (ZLattice.comap ℝ L (modularFlowCLE (-t)).toLinearMap)).span_top
  simpa [← hcomap] using htop

/-- **Area preservation**: the modular flow preserves the covolume (fundamental-domain area) of
every planar `ℤ`-lattice `L ⊆ ℝ²`. -/
theorem covolume_modularFlowLattice (t : ℝ) (L : Submodule ℤ (Fin 2 → ℝ))
    [DiscreteTopology L] [IsZLattice ℝ L] :
    ZLattice.covolume (modularFlowLattice t L) = ZLattice.covolume L := by
  have : DiscreteTopology (modularFlowLattice t L) := discreteTopology_modularFlowLattice t L
  have : IsZLattice ℝ (modularFlowLattice t L) := isZLattice_modularFlowLattice t L
  let bL : Basis (Fin 2) ℤ L := IsZLattice.basis L
  let e : L ≃ₗ[ℤ] modularFlowLattice t L :=
    { toFun := fun x ↦ ⟨modularFlowVec t x.1, by
        rw [mem_modularFlowLattice_iff, ← modularFlowVec_add, neg_add_cancel, modularFlowVec_zero]
        exact x.2⟩
      invFun := fun y ↦ ⟨modularFlowVec (-t) y.1, mem_modularFlowLattice_iff.mp y.2⟩
      map_add' := fun x y ↦ by ext i; simp [modularFlowVec_eq, mul_add]
      map_smul' := fun c x ↦ by ext i; simp [modularFlowVec_eq, zsmul_eq_mul, mul_left_comm]
      left_inv := fun x ↦ by
        ext i; simp [← modularFlowVec_add]
      right_inv := fun y ↦ by
        ext i; simp [← modularFlowVec_add] }
  let bt : Basis (Fin 2) ℤ (modularFlowLattice t L) := bL.map e
  rw [ZLattice.covolume_eq_det L bL, ZLattice.covolume_eq_det (modularFlowLattice t L) bt]
  have hmat : Matrix.of ((↑) ∘ ⇑bt) = (Matrix.of ((↑) ∘ ⇑bL)) * (modularMatrix t)ᵀ := by
    ext i j
    fin_cases j <;>
      simp [bt, e, modularFlowVec_eq, Matrix.mul_apply, Fin.sum_univ_two, modularMatrix] <;> ring
  rw [hmat, Matrix.det_mul, Matrix.det_transpose, det_modularMatrix, mul_one]

/-! ### Column Matrices, `SL(2, ℤ)` Basis Changes, and Periodic Orbits -/

/-- The `2 × 2` matrix whose columns are `u₀, u₁ : Fin 2 → ℝ`. -/
def colMatrix (u₀ u₁ : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.transpose (Matrix.of ![u₀, u₁])

/-- Definitional unfolding of `colMatrix`. -/
theorem colMatrix_def (u₀ u₁ : Fin 2 → ℝ) :
    colMatrix u₀ u₁ = Matrix.transpose (Matrix.of ![u₀, u₁]) :=
  (rfl)

@[simp]
theorem colMatrix_apply_zero (u₀ u₁ : Fin 2 → ℝ) (i : Fin 2) :
    colMatrix u₀ u₁ i 0 = u₀ i := by
  rw [colMatrix_def, Matrix.transpose_apply]
  fin_cases i <;> rfl

@[simp]
theorem colMatrix_apply_one (u₀ u₁ : Fin 2 → ℝ) (i : Fin 2) :
    colMatrix u₀ u₁ i 1 = u₁ i := by
  rw [colMatrix_def, Matrix.transpose_apply]
  fin_cases i <;> rfl

theorem colMatrix_col_zero (u₀ u₁ : Fin 2 → ℝ) :
    (fun i ↦ colMatrix u₀ u₁ i 0) = u₀ :=
  funext (colMatrix_apply_zero u₀ u₁)

theorem colMatrix_col_one (u₀ u₁ : Fin 2 → ℝ) :
    (fun i ↦ colMatrix u₀ u₁ i 1) = u₁ :=
  funext (colMatrix_apply_one u₀ u₁)

/-- The `ℤ`-lattice spanned by the columns of a `2 × 2` real matrix `U`. -/
def colLattice (U : Matrix (Fin 2) (Fin 2) ℝ) : Submodule ℤ (Fin 2 → ℝ) :=
  Submodule.span ℤ (Set.range fun j i ↦ U i j)

/-- Definitional unfolding of `colLattice`. -/
theorem colLattice_def (U : Matrix (Fin 2) (Fin 2) ℝ) :
    colLattice U = Submodule.span ℤ (Set.range fun j i ↦ U i j) :=
  (rfl)

theorem colLattice_colMatrix (u₀ u₁ : Fin 2 → ℝ) :
    colLattice (colMatrix u₀ u₁) = Submodule.span ℤ {u₀, u₁} := by
  rw [colLattice_def]
  congr 1
  ext v
  simp only [Set.mem_range, Fin.exists_fin_two, colMatrix_col_zero, colMatrix_col_one,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

private noncomputable def basisOfDetNeZero {U : Matrix (Fin 2) (Fin 2) ℝ} (hU : U.det ≠ 0) :
    Basis (Fin 2) ℝ (Fin 2 → ℝ) :=
  let hu : IsUnit U.det := isUnit_iff_ne_zero.mpr hU
  let e := Matrix.toLin'OfInv (Matrix.nonsing_inv_mul U hu) (Matrix.mul_nonsing_inv U hu)
  (Pi.basisFun ℝ (Fin 2)).map e

private lemma basisOfDetNeZero_apply {U : Matrix (Fin 2) (Fin 2) ℝ} (hU : U.det ≠ 0) (j i : Fin 2) :
    basisOfDetNeZero hU j i = U i j := by
  fin_cases j <;> simp [basisOfDetNeZero, Matrix.toLin'OfInv, Matrix.toLin'_apply,
    Matrix.mulVec, dotProduct]

private lemma span_basisOfDetNeZero {U : Matrix (Fin 2) (Fin 2) ℝ} (hU : U.det ≠ 0) :
    Submodule.span ℤ (Set.range (basisOfDetNeZero hU)) = colLattice U := by
  rw [colLattice_def]
  congr 1
  ext v
  refine exists_congr fun j ↦ ?_
  simp [funext_iff, basisOfDetNeZero_apply]

theorem discreteTopology_colLattice {U : Matrix (Fin 2) (Fin 2) ℝ} (hU : U.det ≠ 0) :
    DiscreteTopology (colLattice U) := by
  rw [← span_basisOfDetNeZero hU]
  infer_instance

theorem isZLattice_colLattice {U : Matrix (Fin 2) (Fin 2) ℝ} (hU : U.det ≠ 0)
    [DiscreteTopology (colLattice U)] :
    IsZLattice ℝ (colLattice U) := by
  refine ⟨?_⟩
  have htop :=
    (inferInstance : IsZLattice ℝ (Submodule.span ℤ (Set.range (basisOfDetNeZero hU)))).span_top
  simpa [span_basisOfDetNeZero hU] using htop

theorem covolume_colLattice {U : Matrix (Fin 2) (Fin 2) ℝ} (hU : U.det ≠ 0)
    [DiscreteTopology (colLattice U)] [IsZLattice ℝ (colLattice U)] :
    ZLattice.covolume (colLattice U) = |U.det| := by
  let bR := basisOfDetNeZero hU
  let e : Submodule.span ℤ (Set.range bR) ≃ₗ[ℤ] colLattice U :=
    LinearEquiv.ofEq _ _ (span_basisOfDetNeZero hU)
  let bZ : Basis (Fin 2) ℤ (colLattice U) :=
    (Basis.span (bR.linearIndependent.restrict_scalars' ℤ)).map e
  have hcol : Matrix.of ((↑) ∘ ⇑bZ) = Uᵀ := by
    ext j i
    simp [bZ, e, bR, Basis.span_apply, basisOfDetNeZero_apply]
  rw [ZLattice.covolume_eq_det (colLattice U) bZ, hcol, Matrix.det_transpose]

/-- The columns of `modularMatrix t * U` are the modular-flow images of the columns of `U`,
so they span `modularFlowLattice t (colLattice U)` and preserve `det U`. -/
theorem colLattice_modularMatrix_mul (t : ℝ) (U : Matrix (Fin 2) (Fin 2) ℝ) :
    colLattice (modularMatrix t * U) = modularFlowLattice t (colLattice U) := by
  rw [colLattice_def, colLattice_def, modularFlowLattice_span]
  have hcol : ∀ j : Fin 2,
      (fun i ↦ (modularMatrix t * U) i j) = modularFlowVec t (fun i ↦ U i j) := by
    intro j; ext i
    simp [modularFlowVec, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  congr 1
  ext v
  simp only [Set.mem_range, Set.mem_image, exists_exists_eq_and]
  refine exists_congr fun j ↦ ?_
  rw [hcol j]

theorem det_modularMatrix_mul (t : ℝ) (U : Matrix (Fin 2) (Fin 2) ℝ) :
    (modularMatrix t * U).det = U.det := by
  rw [Matrix.det_mul, det_modularMatrix, one_mul]

/-- Right multiplication of a column matrix `U` by an integer matrix `B` forms integer linear
combinations of the columns of `U`; when `B ∈ SL(2, ℤ)`, the columns span the exact same lattice
and preserve `det U`. -/
theorem col_mul_intMatrix (U : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 2) ℤ)
    (j : Fin 2) :
    (fun i ↦ (U * B.map (Int.castRingHom ℝ)) i j) =
      B 0 j • (fun i ↦ U i 0) + B 1 j • (fun i ↦ U i 1) := by
  ext i
  simp [Matrix.mul_apply, Fin.sum_univ_two, zsmul_eq_mul, mul_comm]

theorem colLattice_mul_SL2Z (U : Matrix (Fin 2) (Fin 2) ℝ) (B : SL(2, ℤ)) :
    colLattice (U * (B : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) = colLattice U := by
  apply le_antisymm
  · rw [colLattice_def, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    dsimp only
    rw [col_mul_intMatrix U (B : Matrix (Fin 2) (Fin 2) ℤ) j]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  · have hinv : U = (U * (B : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) *
        ((B⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ) := by
      rw [Matrix.mul_assoc, ← Matrix.map_mul]
      change U = U * ((B * B⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)
      simp
    conv_lhs => rw [hinv]
    rw [colLattice_def, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    dsimp only
    rw [col_mul_intMatrix _ ((B⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) j]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))

theorem det_mul_SL2Z (U : Matrix (Fin 2) (Fin 2) ℝ) (B : SL(2, ℤ)) :
    (U * (B : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)).det = U.det := by
  rw [Matrix.det_mul]
  have hB : ((B : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)).det = 1 := by
    have hmap := (RingHom.map_det (Int.castRingHom ℝ) (B : Matrix (Fin 2) (Fin 2) ℤ)).symm
    rw [RingHom.mapMatrix_apply] at hmap
    rw [hmap, B.prop, map_one]
  rw [hB, mul_one]

/-- The **periodic orbit matrix equation** `\eqref{eq:basic equation}`:
`U B = diag(e^{t₀}, e^{-t₀}) U` for `B ∈ SL(2, ℤ)`. -/
def modularOrbitMatrixEq (U : Matrix (Fin 2) (Fin 2) ℝ) (B : SL(2, ℤ)) (t₀ : ℝ) : Prop :=
  U * (B : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ) = modularMatrix t₀ * U

/-- Definitional unfolding of `modularOrbitMatrixEq`. -/
theorem modularOrbitMatrixEq_def (U : Matrix (Fin 2) (Fin 2) ℝ) (B : SL(2, ℤ)) (t₀ : ℝ) :
    modularOrbitMatrixEq U B t₀ =
      (U * (B : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ) = modularMatrix t₀ * U) :=
  (rfl)

/-- Unfolding equivalence for `modularOrbitMatrixEq`. -/
@[simp, grind =]
theorem modularOrbitMatrixEq_iff (U : Matrix (Fin 2) (Fin 2) ℝ) (B : SL(2, ℤ)) (t₀ : ℝ) :
    modularOrbitMatrixEq U B t₀ ↔
      U * (B : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ) = modularMatrix t₀ * U :=
  (Iff.rfl)

/-- Any solution `U B = diag(e^{t₀}, e^{-t₀}) U` induces a `t₀`-periodic lattice `colLattice U`
under the modular flow. -/
theorem modularFlowLattice_eq_self_of_matrixEq {U : Matrix (Fin 2) (Fin 2) ℝ} {B : SL(2, ℤ)}
    {t₀ : ℝ} (h : modularOrbitMatrixEq U B t₀) :
    modularFlowLattice t₀ (colLattice U) = colLattice U := by
  rw [modularOrbitMatrixEq_iff] at h
  rw [← colLattice_modularMatrix_mul, ← h, colLattice_mul_SL2Z]

/-- **Converse periodic orbit characterization**: if `U` has nonzero determinant and
`t₀ • colLattice U = colLattice U`, then there exists `B ∈ SL(2, ℤ)` solving
`U B = diag(e^{t₀}, e^{-t₀}) U`. -/
theorem exists_SL2Z_matrixEq_of_modularFlowLattice_eq_self {U : Matrix (Fin 2) (Fin 2) ℝ}
    (hU : U.det ≠ 0) {t₀ : ℝ} (hper : modularFlowLattice t₀ (colLattice U) = colLattice U) :
    ∃ B : SL(2, ℤ), modularOrbitMatrixEq U B t₀ := by
  have hcol (j : Fin 2) :
      (fun i ↦ (modularMatrix t₀ * U) i j) ∈ colLattice U := by
    rw [← hper, ← colLattice_modularMatrix_mul, colLattice_def]
    exact Submodule.subset_span ⟨j, rfl⟩
  have hmem (j : Fin 2) :
      ∃ m n : ℤ, (fun i ↦ (modularMatrix t₀ * U) i j) =
        m • (fun i ↦ U i 0) + n • (fun i ↦ U i 1) := by
    have h := hcol j
    rw [colLattice_def] at h
    have hpair : Set.range (fun k i ↦ U i k) = {(fun i ↦ U i 0), (fun i ↦ U i 1)} := by
      ext v; simp [Fin.exists_fin_two]; tauto
    rw [hpair, Submodule.mem_span_pair] at h
    obtain ⟨m, n, hmn⟩ := h
    exact ⟨m, n, hmn.symm⟩
  choose m n hmn using hmem
  let Bmat : Matrix (Fin 2) (Fin 2) ℤ := ![![m 0, m 1], ![n 0, n 1]]
  have hmul : U * Bmat.map (Int.castRingHom ℝ) = modularMatrix t₀ * U := by
    ext i j
    fin_cases j
    · have hcolj := congrFun (hmn 0) i
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Pi.add_apply, zsmul_eq_mul,
        Pi.mul_apply, Pi.intCast_apply] at hcolj
      simp only [Bmat, Matrix.mul_apply, Fin.sum_univ_two, Int.coe_castRingHom]
      change U i 0 * (m 0 : ℝ) + U i 1 * (n 0 : ℝ) =
        modularMatrix t₀ i 0 * U 0 0 + modularMatrix t₀ i 1 * U 1 0
      linarith [hcolj]
    · have hcolj := congrFun (hmn 1) i
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Pi.add_apply, zsmul_eq_mul,
        Pi.mul_apply, Pi.intCast_apply] at hcolj
      simp only [Bmat, Matrix.mul_apply, Fin.sum_univ_two, Int.coe_castRingHom]
      change U i 0 * (m 1 : ℝ) + U i 1 * (n 1 : ℝ) =
        modularMatrix t₀ i 0 * U 0 1 + modularMatrix t₀ i 1 * U 1 1
      linarith [hcolj]
  have hdet_eq : U.det * ((Bmat.det : ℤ) : ℝ) = U.det := by
    have hdet := congrArg Matrix.det hmul
    have hmap := (RingHom.map_det (Int.castRingHom ℝ) Bmat).symm
    rw [RingHom.mapMatrix_apply] at hmap
    rw [Matrix.det_mul, hmap, det_modularMatrix_mul] at hdet
    exact hdet
  have hBdet_real : ((Bmat.det : ℤ) : ℝ) = 1 := by
    have : U.det * (((Bmat.det : ℤ) : ℝ) - 1) = 0 := by linear_combination hdet_eq
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hU)
  have hBdet : Bmat.det = 1 := by exact_mod_cast hBdet_real
  exact ⟨⟨Bmat, hBdet⟩, hmul⟩

/-! ### Transpose and Row-Eigenvector Characterization -/

/-- Taking the transpose of `U B = diag(e^{t₀}, e^{-t₀}) U` shows that the rows of `U` satisfy
the eigenvector equations for `Bᵀ` with eigenvalues `e^{t₀}` and `e^{-t₀}`. -/
theorem modularOrbitMatrixEq_iff_transpose (U : Matrix (Fin 2) (Fin 2) ℝ) (B : SL(2, ℤ))
    (t₀ : ℝ) :
    modularOrbitMatrixEq U B t₀ ↔
      ((B : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ))ᵀ *ᵥ (U 0) =
          Real.exp t₀ • (U 0) ∧
        ((B : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ))ᵀ *ᵥ (U 1) =
          Real.exp (-t₀) • (U 1) := by
  rw [modularOrbitMatrixEq_iff]
  constructor
  · intro h
    have ht := congrArg Matrix.transpose h
    rw [Matrix.transpose_mul, Matrix.transpose_mul, modularMatrix_def, Matrix.diagonal_transpose]
      at ht
    constructor <;> ext i
    · have := congrFun (congrFun ht i) 0
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.diagonal,
        mul_comm] using this
    · have := congrFun (congrFun ht i) 1
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.diagonal,
        mul_comm] using this
  · rintro ⟨h0, h1⟩
    ext i j
    fin_cases i
    · have := congrFun h0 j
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, modularMatrix,
        Matrix.diagonal, mul_comm] using this
    · have := congrFun h1 j
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, modularMatrix,
        Matrix.diagonal, mul_comm] using this

/-- Given `B ∈ SL(2, ℤ)` and a positive real eigenvalue `lam₁ > 0` with corresponding
`Bᵀ`-eigenvectors `r₀` (for `lam₁`) and `r₁` (for `lam₁⁻¹`), the row-matrix `U = ![r₀, r₁]` and
period `t₀ = ln(lam₁)` solve `U B = diag(e^{t₀}, e^{-t₀}) U`. -/
theorem modularOrbitMatrixEq_of_eigenvectors {B : SL(2, ℤ)} {lam₁ : ℝ} (hlam : 0 < lam₁)
    {r₀ r₁ : Fin 2 → ℝ}
    (hr₀ : ((B : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ))ᵀ *ᵥ r₀ = lam₁ • r₀)
    (hr₁ : ((B : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ))ᵀ *ᵥ r₁ = lam₁⁻¹ • r₁) :
    modularOrbitMatrixEq (Matrix.of ![r₀, r₁]) B (Real.log lam₁) := by
  rw [modularOrbitMatrixEq_iff_transpose]
  refine ⟨?_, ?_⟩
  · change ((B : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ))ᵀ *ᵥ r₀ =
      Real.exp (Real.log lam₁) • r₀
    simpa [Real.exp_log hlam] using hr₀
  · change ((B : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ))ᵀ *ᵥ r₁ =
      Real.exp (-Real.log lam₁) • r₁
    simpa [Real.exp_neg, Real.exp_log hlam] using hr₁

/-- Every hyperbolic matrix `B ∈ SL(2, ℤ)` with `2 < B.trace` admits an explicit positive period
`t₀ > 0` and unit-determinant matrix `U` (`det U = 1`) solving `U B = diag(e^{t₀}, e^{-t₀}) U`. -/
theorem exists_periodic_unitArea_of_trace_gt_two {B : SL(2, ℤ)}
    (htr : 2 < (B : Matrix (Fin 2) (Fin 2) ℤ).trace) :
    ∃ (t₀ : ℝ) (U : Matrix (Fin 2) (Fin 2) ℝ),
      0 < t₀ ∧ U.det = 1 ∧ modularOrbitMatrixEq U B t₀ ∧
        modularFlowLattice t₀ (colLattice U) = colLattice U := by
  set a : ℝ := ((B 0 0 : ℤ) : ℝ)
  set b : ℝ := ((B 0 1 : ℤ) : ℝ)
  set c : ℝ := ((B 1 0 : ℤ) : ℝ)
  set d : ℝ := ((B 1 1 : ℤ) : ℝ)
  have hdet : a * d - b * c = 1 := by
    have h := congrArg (Int.cast (R := ℝ)) B.prop
    rw [Matrix.det_fin_two] at h
    push_cast at h
    exact h
  have htr_real : (2 : ℝ) < a + d := by
    have h : (2 : ℤ) < B 0 0 + B 1 1 := by simpa [Matrix.trace_fin_two] using htr
    have h' : ((2 : ℤ) : ℝ) < ((B 0 0 + B 1 1 : ℤ) : ℝ) := Int.cast_lt.mpr h
    push_cast at h'
    exact h'
  have hdisc_pos : 0 < (a + d) ^ 2 - 4 := by nlinarith
  set disc : ℝ := Real.sqrt ((a + d) ^ 2 - 4)
  have hdisc_sq : disc ^ 2 = (a + d) ^ 2 - 4 := Real.sq_sqrt hdisc_pos.le
  have hdisc_gt : 0 < disc := Real.sqrt_pos.mpr hdisc_pos
  set lam₁ : ℝ := ((a + d) + disc) / 2
  set lam₂ : ℝ := ((a + d) - disc) / 2
  have hlam₁_gt_one : 1 < lam₁ := by
    change 1 < ((a + d) + disc) / 2
    linarith
  have hlam₁_pos : 0 < lam₁ := by linarith
  have hlam_mul : lam₁ * lam₂ = 1 := by
    calc
      lam₁ * lam₂ = ((a + d) ^ 2 - disc ^ 2) / 4 := by ring
      _ = ((a + d) ^ 2 - ((a + d) ^ 2 - 4)) / 4 := by rw [hdisc_sq]
      _ = 1 := by ring
  have hlam₂_eq : lam₂ = lam₁⁻¹ := by
    field_simp [hlam₁_pos.ne']
    linarith [hlam_mul]
  have hlam₁_root : lam₁ ^ 2 - (a + d) * lam₁ + 1 = 0 := by
    have h2 : (2 * lam₁ - (a + d)) ^ 2 = disc ^ 2 := by
      have : 2 * lam₁ - (a + d) = disc := by ring
      rw [this]
    rw [hdisc_sq] at h2
    linarith
  have hlam₂_root : lam₂ ^ 2 - (a + d) * lam₂ + 1 = 0 := by
    have h2 : (2 * lam₂ - (a + d)) ^ 2 = disc ^ 2 := by
      have : 2 * lam₂ - (a + d) = -disc := by ring
      rw [this, neg_sq]
    rw [hdisc_sq] at h2
    linarith
  have hfact₁ : (a - lam₁) * (d - lam₁) = b * c := by linarith [hdet, hlam₁_root]
  have hfact₂ : (a - lam₂) * (d - lam₂) = b * c := by linarith [hdet, hlam₂_root]
  have heig (μ : ℝ) (hμ : (a - μ) * (d - μ) = b * c) :
      ∃ r : Fin 2 → ℝ, r ≠ 0 ∧
        ((B : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ))ᵀ *ᵥ r = μ • r := by
    by_cases hv1 : c ≠ 0 ∨ μ - a ≠ 0
    · refine ⟨![c, μ - a], ?_, ?_⟩
      · intro h0
        rcases hv1 with hc | hma
        · exact hc (by simpa using congrFun h0 0)
        · exact hma (by simpa using congrFun h0 1)
      · ext i
        fin_cases i
        · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply,
            Matrix.map_apply, Int.coe_castRingHom, Matrix.cons_val_zero,
            Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul]
          change a * c + c * (μ - a) = μ * c
          ring
        · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply,
            Matrix.map_apply, Int.coe_castRingHom, Matrix.cons_val_zero,
            Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul]
          change b * c + d * (μ - a) = μ * (μ - a)
          linear_combination -hμ
    · push Not at hv1
      have hmd : μ - d ≠ 0 ∨ b ≠ 0 := by
        by_contra h
        push Not at h
        have ha : a = μ := by linarith [hv1.2]
        have hd : d = μ := by linarith [h.1]
        have hc0 : c = 0 := hv1.1
        have hb0 : b = 0 := h.2
        have hsq : μ * μ = 1 := by
          calc
            μ * μ = a * d := by rw [ha, hd]
            _ = (a * d - b * c) + b * c := by ring
            _ = 1 + 0 * 0 := by rw [hdet, hb0, hc0]
            _ = 1 := by ring
        have hmu : μ = 1 ∨ μ = -1 := mul_self_eq_one_iff.mp hsq
        rcases hmu with rfl | rfl <;> linarith
      refine ⟨![μ - d, b], ?_, ?_⟩
      · intro h0
        rcases hmd with hmd' | hb
        · exact hmd' (by simpa using congrFun h0 0)
        · exact hb (by simpa using congrFun h0 1)
      · ext i
        fin_cases i
        · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply,
            Matrix.map_apply, Int.coe_castRingHom, Matrix.cons_val_zero,
            Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul]
          change a * (μ - d) + c * b = μ * (μ - d)
          linear_combination -hμ
        · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply,
            Matrix.map_apply, Int.coe_castRingHom, Matrix.cons_val_zero,
            Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul]
          change b * (μ - d) + d * b = μ * b
          ring
  obtain ⟨r₀, hr₀_ne, hr₀⟩ := heig lam₁ hfact₁
  obtain ⟨r₁, hr₁_ne, hr₁⟩ := heig lam₂ hfact₂
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![r₀, r₁]
  have hM_det : M.det ≠ 0 := by
    intro hdet0
    have hdet0' : r₀ 0 * r₁ 1 - r₀ 1 * r₁ 0 = 0 := by
      simpa [M, Matrix.det_fin_two] using hdet0
    have hex_scale : ∃ s : ℝ, r₀ = s • r₁ := by
      by_cases h10 : r₁ 0 ≠ 0
      · refine ⟨r₀ 0 / r₁ 0, ?_⟩
        ext i; fin_cases i
        · simp [div_mul_cancel₀ _ h10]
        · dsimp only [Fin.mk_one]
          simp only [Pi.smul_apply, smul_eq_mul]
          field_simp [h10]
          linarith [hdet0']
      · push Not at h10
        have h11 : r₁ 1 ≠ 0 := by
          intro h11
          apply hr₁_ne
          ext i; fin_cases i <;> simp [h10, h11]
        refine ⟨r₀ 1 / r₁ 1, ?_⟩
        ext i; fin_cases i
        · dsimp only [Fin.zero_eta]
          simp only [Pi.smul_apply, smul_eq_mul, h10, mul_zero]
          have h00 : r₀ 0 * r₁ 1 = 0 := by
            have hz := hdet0'
            rw [h10, mul_zero, sub_zero] at hz
            exact hz
          exact (mul_eq_zero.mp h00).resolve_right h11
        · simp [div_mul_cancel₀ _ h11]
    obtain ⟨s, rfl⟩ := hex_scale
    have h1 : lam₁ • (s • r₁) = lam₂ • (s • r₁) := by
      calc
        lam₁ • (s • r₁) =
            ((B : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ))ᵀ *ᵥ (s • r₁) :=
          hr₀.symm
        _ = s • (((B : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ))ᵀ *ᵥ r₁) :=
          Matrix.mulVec_smul _ s r₁
        _ = s • (lam₂ • r₁) := by rw [hr₁]
        _ = lam₂ • (s • r₁) := smul_comm s lam₂ r₁
    have hdiff : (lam₁ - lam₂) • (s • r₁) = 0 := by
      rw [sub_smul, sub_eq_zero]
      exact h1
    have hlam_ne : lam₁ - lam₂ ≠ 0 := by
      have : lam₂ < 1 := by
        rw [hlam₂_eq]
        exact inv_lt_one_of_one_lt₀ hlam₁_gt_one
      linarith
    exact hr₀_ne ((smul_eq_zero.mp hdiff).resolve_left hlam_ne)
  let r₀' : Fin 2 → ℝ := M.det⁻¹ • r₀
  let U : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![r₀', r₁]
  have hr₀' :
      ((B : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ))ᵀ *ᵥ r₀' = lam₁ • r₀' := by
    calc
      ((B : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ))ᵀ *ᵥ (M.det⁻¹ • r₀)
          = M.det⁻¹ • (((B : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ))ᵀ *ᵥ r₀) :=
        Matrix.mulVec_smul _ _ _
      _ = M.det⁻¹ • (lam₁ • r₀) := by rw [hr₀]
      _ = lam₁ • (M.det⁻¹ • r₀) := smul_comm _ _ _
  have hr₁' : ((B : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ))ᵀ *ᵥ r₁ = lam₁⁻¹ • r₁ :=
    hlam₂_eq ▸ hr₁
  have hU_det : U.det = 1 := by
    simp only [U, M, r₀', Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul]
    field_simp [show (r₀ 0 * r₁ 1 - r₀ 1 * r₁ 0) ≠ 0 by
      simpa [M, Matrix.det_fin_two] using hM_det]
  have hU_eq : modularOrbitMatrixEq U B (Real.log lam₁) :=
    modularOrbitMatrixEq_of_eigenvectors hlam₁_pos hr₀' hr₁'
  exact ⟨Real.log lam₁, U, Real.log_pos hlam₁_gt_one, hU_det, hU_eq,
    modularFlowLattice_eq_self_of_matrixEq hU_eq⟩

end Papers.arxiv_2603_02088
