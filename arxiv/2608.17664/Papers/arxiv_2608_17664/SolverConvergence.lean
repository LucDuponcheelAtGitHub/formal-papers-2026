module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroaki Nishikawa, "On Robust Alpha-Damping
   Viscous Scheme", arXiv:2608.17664, https://arxiv.org/abs/2608.17664. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian
public import Papers.arxiv_2608_17664.MixedElementMesh
public import Papers.arxiv_2608_17664.OneDimFourierStability

import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite-Volume Consistency and Multi-Step Implicit Solver Convergence

This module connects the spatial alpha-damping discretizations of `arXiv:2608.17664` (Sections 2,
3, and 5) with multi-step implicit defect-correction dynamics and matrix invertibility:

1. **Two-dimensional FVM residuals and affine consistency**: `scalarDiffusionFVMResidual` and
   `scalarDiffusionUnreconFVMResidual`, universal affine exactness on closed unstructured grids for
   both face-centroid and edge-midpoint alpha-damping variants
   (`scalarDiffusionFVMResidual_affine_eq_zero`), and `Θ(1/h)` zeroth-order inconsistency of the
   unreconstructed jump scheme on rescaled 2D mixed-element grids
   (`mixed2DMeshScaled_unrecon_res_eq`, `mixed2DMeshScaled_unrecon_blowup`).
2. **One-dimensional multi-step trajectories and Jacobian matrix invertibility**:
   `IsDefectCorrectionFluxStep1D`, `DefectCorrectionIter1D`, multi-step Fourier convergence,
   divergence, and stagnation trajectories (`α = 4/3, α_Jac = 4/3, 5, 3/5`, `α = 0`, quadratic
   stabilization, and unreconstructed `α = 1`), and unique invertibility of the `(N - 4) × (N - 4)`
   tridiagonal 1D Jacobian matrix (`N ≥ 5`, including `N = 16`) via
   `Matrix.posDef_dirichletLaplacian1D`.

## Main declarations

* `Papers.arxiv_2608_17664.scalarDiffusionFVMResidual`,
  `Papers.arxiv_2608_17664.scalarDiffusionUnreconFVMResidual`,
  `scalarDiffusionFVMResidual_affine_eq_zero`, `Papers.arxiv_2608_17664.mixed2DMeshScaled`,
  `mixed2DMeshScaled_isCellClosed`, `mixed2DMeshScaled_unrecon_res_eq`,
  `mixed2DMeshScaled_unrecon_blowup`.
* `Papers.arxiv_2608_17664.IsDefectCorrectionFluxStep1D`,
  `isDefectCorrectionFluxStep1D_iff_sub`, `isDefectCorrectionFluxStep1D_fixedPoint_iff`,
  `Papers.arxiv_2608_17664.DefectCorrectionIter1D`, `defectCorrectionIter1D_fourierMode_re`,
  `defectCorrectionIter1D_fourierMode_re_tendsto_zero`, `oneDim_linear_iter_benchmarks`,
  `oneDim_quadratic_stabilization_iter`, `oneDim_unreconNoGrad_iter_benchmarks`,
  `Papers.arxiv_2608_17664.jacobianMatrix1D`, `isUnit_jacobianMatrix1D`,
  `Papers.arxiv_2608_17664.oneDimLinearization`, `oneDimLinearization_step_exists_unique`,
  `oneDimLinearization_N16_exists_unique`, `not_isDefectCorrectionStep1D_N5_impulse`,
  `not_isDefectCorrectionStep1D_fixed_of_res_ne_zero`,
  `oneDimLinearization_step_iff_isDefectCorrectionStep1D`.

## Source correspondence

`main.tex` (`arXiv:2608.17664`):
* Section 2 and Section 5 bridges: affine exactness of FC/EM alpha-damping residuals on arbitrary
  closed meshes and 2D failure of consistency (`Θ(1/h)` blowup) for the unreconstructed jump
  scheme.
* Section 3 bridges: 1D multi-step defect-correction trajectories for linear, quadratic,
  zero-damping, and unreconstructed schemes, plus direct tridiagonal inversion for `N = 16` and
  step equivalence to `IsDefectCorrectionStep1D`.
-/

public section

open Filter Set InnerProductSpace
open scoped Matrix Topology RealInnerProductSpace

namespace Papers.arxiv_2608_17664

/-! ### 1. Two-Dimensional FVM Residuals, Affine Exactness, and Unreconstructed Blowup -/

/-- Scalar finite-volume diffusion residual on `g : CellCenteredGrid d` using the reconstructed
alpha-damping face gradient evaluated at `xEval f`. -/
noncomputable def scalarDiffusionFVMResidual {d : ℕ} (g : CellCenteredGrid d) (α : ℝ)
    (u : g.Cell → ℝ) (gradU : g.Cell → EuclideanSpace ℝ (Fin d))
    (xEval : g.IntFace → EuclideanSpace ℝ (Fin d))
    (bndFlux : g.BndFace → ℝ) (j : g.Cell) : ℝ :=
  fvmCellResidual g (m := 1) 0
    (fun f _ ↦ ⟪alphaDampingFaceGrad α (g.cellCenter (g.leftCell f))
      (g.cellCenter (g.rightCell f)) (g.intUnitNormal f)
      (u (g.leftCell f)) (u (g.rightCell f))
      (gradU (g.leftCell f)) (gradU (g.rightCell f)) (xEval f), g.intUnitNormal f⟫)
    (fun b _ ↦ bndFlux b) j 0

theorem scalarDiffusionFVMResidual_def {d : ℕ} (g : CellCenteredGrid d) (α : ℝ)
    (u : g.Cell → ℝ) (gradU : g.Cell → EuclideanSpace ℝ (Fin d))
    (xEval : g.IntFace → EuclideanSpace ℝ (Fin d)) (bndFlux : g.BndFace → ℝ) (j : g.Cell) :
    scalarDiffusionFVMResidual g α u gradU xEval bndFlux j =
      fvmCellResidual g (m := 1) 0
        (fun f _ ↦ ⟪alphaDampingFaceGrad α (g.cellCenter (g.leftCell f))
          (g.cellCenter (g.rightCell f)) (g.intUnitNormal f)
          (u (g.leftCell f)) (u (g.rightCell f))
          (gradU (g.leftCell f)) (gradU (g.rightCell f)) (xEval f), g.intUnitNormal f⟫)
        (fun b _ ↦ bndFlux b) j 0 := by rfl

@[simp, grind =]
theorem scalarDiffusionFVMResidual_apply {d : ℕ} (g : CellCenteredGrid d) (α : ℝ)
    (u : g.Cell → ℝ) (gradU : g.Cell → EuclideanSpace ℝ (Fin d))
    (xEval : g.IntFace → EuclideanSpace ℝ (Fin d)) (bndFlux : g.BndFace → ℝ) (j : g.Cell) :
    scalarDiffusionFVMResidual g α u gradU xEval bndFlux j =
      fvmCellResidual g (m := 1) 0
        (fun f _ ↦ ⟪alphaDampingFaceGrad α (g.cellCenter (g.leftCell f))
          (g.cellCenter (g.rightCell f)) (g.intUnitNormal f)
          (u (g.leftCell f)) (u (g.rightCell f))
          (gradU (g.leftCell f)) (gradU (g.rightCell f)) (xEval f), g.intUnitNormal f⟫)
        (fun b _ ↦ bndFlux b) j 0 := by rfl

/-- Scalar finite-volume diffusion residual on `g : CellCenteredGrid d` using the unreconstructed
alpha-damping face gradient `alphaDampingUnreconFaceGrad`. -/
noncomputable def scalarDiffusionUnreconFVMResidual {d : ℕ} (g : CellCenteredGrid d) (α : ℝ)
    (u : g.Cell → ℝ) (gradU : g.Cell → EuclideanSpace ℝ (Fin d))
    (bndFlux : g.BndFace → ℝ) (j : g.Cell) : ℝ :=
  fvmCellResidual g (m := 1) 0
    (fun f _ ↦ ⟪alphaDampingUnreconFaceGrad α (g.cellCenter (g.leftCell f))
      (g.cellCenter (g.rightCell f)) (g.intUnitNormal f)
      (u (g.leftCell f)) (u (g.rightCell f))
      (gradU (g.leftCell f)) (gradU (g.rightCell f)), g.intUnitNormal f⟫)
    (fun b _ ↦ bndFlux b) j 0

theorem scalarDiffusionUnreconFVMResidual_def {d : ℕ} (g : CellCenteredGrid d) (α : ℝ)
    (u : g.Cell → ℝ) (gradU : g.Cell → EuclideanSpace ℝ (Fin d))
    (bndFlux : g.BndFace → ℝ) (j : g.Cell) :
    scalarDiffusionUnreconFVMResidual g α u gradU bndFlux j =
      fvmCellResidual g (m := 1) 0
        (fun f _ ↦ ⟪alphaDampingUnreconFaceGrad α (g.cellCenter (g.leftCell f))
          (g.cellCenter (g.rightCell f)) (g.intUnitNormal f)
          (u (g.leftCell f)) (u (g.rightCell f))
          (gradU (g.leftCell f)) (gradU (g.rightCell f)), g.intUnitNormal f⟫)
        (fun b _ ↦ bndFlux b) j 0 := by rfl

@[simp, grind =]
theorem scalarDiffusionUnreconFVMResidual_apply {d : ℕ} (g : CellCenteredGrid d) (α : ℝ)
    (u : g.Cell → ℝ) (gradU : g.Cell → EuclideanSpace ℝ (Fin d))
    (bndFlux : g.BndFace → ℝ) (j : g.Cell) :
    scalarDiffusionUnreconFVMResidual g α u gradU bndFlux j =
      fvmCellResidual g (m := 1) 0
        (fun f _ ↦ ⟪alphaDampingUnreconFaceGrad α (g.cellCenter (g.leftCell f))
          (g.cellCenter (g.rightCell f)) (g.intUnitNormal f)
          (u (g.leftCell f)) (u (g.rightCell f))
          (gradU (g.leftCell f)) (gradU (g.rightCell f)), g.intUnitNormal f⟫)
        (fun b _ ↦ bndFlux b) j 0 := by rfl

/-- Affine exactness of `scalarDiffusionFVMResidual` for ANY closed cell (`isCellClosed`) and ANY
damping evaluation point assignment `xEval` (in particular both `g.faceCentroid` and
`g.edgeMidpoint`): affine harmonic functions `u(x) = u₀ + ⟪v, x⟫` yield zero cell residual. -/
theorem scalarDiffusionFVMResidual_affine_eq_zero {d : ℕ} (g : CellCenteredGrid d) (α u₀ : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) (xEval : g.IntFace → EuclideanSpace ℝ (Fin d))
    (j : g.Cell) (hj : g.isCellClosed j) :
    scalarDiffusionFVMResidual g α (fun c ↦ u₀ + ⟪v, g.cellCenter c⟫) (fun _ ↦ v)
      xEval (fun b ↦ ⟪v, g.bndUnitNormal b⟫) j = 0 := by
  let _ := g.cellDecidableEq; let _ := g.intFaceFintype; let _ := g.bndFaceFintype
  have hclosed :=
    congrFun (fvmCellResidual_constFlux_eq_zero_of_closed g j hj (m := 1) (fun _ ↦ v)) 0
  have hzero_rhs : ∀ c : g.Cell,
      fvmCellResidual g (m := 1) (fun f _ ↦ ⟪v, g.intUnitNormal f⟫) 0
        (fun b _ ↦ ⟪v, g.bndUnitNormal b⟫) c 0 =
      scalarDiffusionFVMResidual g α (fun c ↦ u₀ + ⟪v, g.cellCenter c⟫) (fun _ ↦ v)
        xEval (fun b ↦ ⟪v, g.bndUnitNormal b⟫) c := fun c ↦ by
    rw [scalarDiffusionFVMResidual_apply, fvmCellResidual_apply, fvmCellResidual_apply]
    simp only [Pi.zero_apply, add_zero, zero_add, alphaDampingFaceGrad_affine_eq]
  rw [← hzero_rhs j, hclosed, Pi.zero_apply]

/-- Uniformly rescaled `mixed2DMesh` at positive length scale `h > 0`, preserving cell-normal
closure and proper orientation while scaling centroids by `h`, face normals by `h`, and 2D cell
areas by `h ^ 2`. -/
noncomputable abbrev mixed2DMeshScaled {h : ℝ} (hh : 0 < h) : CellCenteredGrid 2 where
  Cell := mixed2DMesh.Cell
  IntFace := mixed2DMesh.IntFace
  BndFace := mixed2DMesh.BndFace
  cellFintype := mixed2DMesh.cellFintype
  cellDecidableEq := mixed2DMesh.cellDecidableEq
  cellNonempty := mixed2DMesh.cellNonempty
  intFaceFintype := mixed2DMesh.intFaceFintype
  bndFaceFintype := mixed2DMesh.bndFaceFintype
  cellCenter j := h • mixed2DMesh.cellCenter j
  cellVolume j := h ^ 2 * mixed2DMesh.cellVolume j
  cellVolume_ne_zero j := mul_ne_zero (pow_ne_zero 2 hh.ne') (mixed2DMesh.cellVolume_ne_zero j)
  intFace f :=
    { leftCell := (mixed2DMesh.intFace f).leftCell
      rightCell := (mixed2DMesh.intFace f).rightCell
      leftCell_ne_rightCell := (mixed2DMesh.intFace f).leftCell_ne_rightCell
      scaledNormal := h • (mixed2DMesh.intFace f).scaledNormal
      scaledNormal_ne_zero := smul_ne_zero hh.ne' (mixed2DMesh.intFace f).scaledNormal_ne_zero
      faceCentroid := h • (mixed2DMesh.intFace f).faceCentroid }
  bndFace b :=
    { ownerCell := (mixed2DMesh.bndFace b).ownerCell
      scaledNormal := h • (mixed2DMesh.bndFace b).scaledNormal
      scaledNormal_ne_zero := smul_ne_zero hh.ne' (mixed2DMesh.bndFace b).scaledNormal_ne_zero
      faceCentroid := h • (mixed2DMesh.bndFace b).faceCentroid }

/-- Every cell of the uniformly rescaled grid `mixed2DMeshScaled hh` satisfies discrete normal
closure (`isCellClosed`). -/
theorem mixed2DMeshScaled_isCellClosed {h : ℝ} (hh : 0 < h) (j : (mixed2DMeshScaled hh).Cell) :
    (mixed2DMeshScaled hh).isCellClosed j := by
  have hj := mixed2DMesh_isCellClosed j
  rw [CellCenteredGrid.isCellClosed_iff] at hj ⊢
  dsimp only at hj ⊢
  have heq :
      (∑ f : (mixed2DMeshScaled hh).IntFace,
        ((if (mixed2DMeshScaled hh).leftCell f = j then
            (mixed2DMeshScaled hh).scaledNormal f else 0) -
         (if (mixed2DMeshScaled hh).rightCell f = j then
            (mixed2DMeshScaled hh).scaledNormal f else 0))) +
      (∑ b : (mixed2DMeshScaled hh).BndFace,
        if (mixed2DMeshScaled hh).bndOwner b = j then
          (mixed2DMeshScaled hh).bndScaledNormal b else 0) =
      h • ((∑ f : mixed2DMesh.IntFace,
        ((if mixed2DMesh.leftCell f = j then mixed2DMesh.scaledNormal f else 0) -
         (if mixed2DMesh.rightCell f = j then mixed2DMesh.scaledNormal f else 0))) +
      (∑ b : mixed2DMesh.BndFace,
        if mixed2DMesh.bndOwner b = j then mixed2DMesh.bndScaledNormal b else 0)) := by
    rw [smul_add, Finset.smul_sum, Finset.smul_sum]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun f _ ↦ ?_)
      (Finset.sum_congr rfl fun b _ ↦ ?_)
    · rw [CellCenteredGrid.leftCell_def, CellCenteredGrid.rightCell_def,
        CellCenteredGrid.scaledNormal_def, CellCenteredGrid.leftCell_def,
        CellCenteredGrid.rightCell_def, CellCenteredGrid.scaledNormal_def]
      dsimp only
      rw [smul_sub]
      congr 1 <;> split_ifs <;> simp
    · rw [CellCenteredGrid.bndOwner_def, CellCenteredGrid.bndScaledNormal_def,
        CellCenteredGrid.bndOwner_def, CellCenteredGrid.bndScaledNormal_def]
      dsimp only
      split_ifs <;> simp
  rw [heq, hj, smul_zero]

/-- Two-dimensional inconsistency of the unreconstructed alpha-damping scheme: on
`mixed2DMeshScaled`, even for an exact linear function `u(x) = x₁` (`Δu = 0`) with exact cell
gradients `e₁ = (0, 1)`, the cell-0 `scalarDiffusionUnreconFVMResidual` equals `(8 * α / 15) / h`
and diverges as `1 / h` when `α > 0` (`h → 0⁺`). -/
theorem mixed2DMeshScaled_unrecon_res_eq {α h : ℝ} (hh : 0 < h) :
    let g := mixed2DMeshScaled hh
    let v : EuclideanSpace ℝ (Fin 2) := !₂[(0 : ℝ), 1]
    scalarDiffusionUnreconFVMResidual g α (fun c ↦ ⟪v, g.cellCenter c⟫) (fun _ ↦ v)
      (fun b ↦ ⟪v, g.bndUnitNormal b⟫) 0 = (8 * α / 15) / h := by
  intro g v
  have hclosed0 := mixed2DMeshScaled_isCellClosed hh 0
  have hcf := congrFun (fvmCellResidual_constFlux_eq_zero_of_closed g 0 hclosed0 (m := 1)
    (fun _ ↦ v)) 0
  rw [Pi.zero_apply] at hcf
  have hdiff :
      scalarDiffusionUnreconFVMResidual g α (fun c ↦ ⟪v, g.cellCenter c⟫) (fun _ ↦ v)
        (fun b ↦ ⟪v, g.bndUnitNormal b⟫) 0 -
      fvmCellResidual g (m := 1) (fun f _ ↦ ⟪v, g.intUnitNormal f⟫) 0
        (fun b _ ↦ ⟪v, g.bndUnitNormal b⟫) 0 0 =
      (1 / g.cellVolume 0) * (‖g.scaledNormal 0‖ *
        ((α / |⟪g.cellCenter (g.rightCell 0) - g.cellCenter (g.leftCell 0),
          g.intUnitNormal 0⟫|) * ⟪v, g.cellCenter (g.rightCell 0) - g.cellCenter (g.leftCell 0)⟫ *
          ⟪g.intUnitNormal 0, g.intUnitNormal 0⟫)) := by
    rw [scalarDiffusionUnreconFVMResidual_apply, fvmCellResidual_apply, fvmCellResidual_apply]
    simp only [Pi.zero_apply, zero_add, add_zero]
    have hsum1 : ∀ F : g.IntFace → ℝ, ∑ f : g.IntFace, F f = F 0 := fun F ↦
      Fin.sum_univ_one F
    rw [hsum1, hsum1]
    have h0_eq :
        ⟪alphaDampingUnreconFaceGrad α (g.cellCenter (g.leftCell 0)) (g.cellCenter (g.rightCell 0))
          (g.intUnitNormal 0) ⟪v, g.cellCenter (g.leftCell 0)⟫
          ⟪v, g.cellCenter (g.rightCell 0)⟫ v v, g.intUnitNormal 0⟫ =
        ⟪v, g.intUnitNormal 0⟫ +
          ((α / |⟪g.cellCenter (g.rightCell 0) - g.cellCenter (g.leftCell 0),
            g.intUnitNormal 0⟫|) *
            ⟪v, g.cellCenter (g.rightCell 0) - g.cellCenter (g.leftCell 0)⟫) *
          ⟪g.intUnitNormal 0, g.intUnitNormal 0⟫ := by
      simpa only [zero_add, smul_eq_mul, inner_add_left, real_inner_smul_left] using
        congrArg (⟪·, g.intUnitNormal 0⟫)
          (alphaDampingUnreconFaceGrad_affine_eq α 0 (g.cellCenter (g.leftCell 0))
            (g.cellCenter (g.rightCell 0)) (g.intUnitNormal 0) v)
    have hleft0 : g.leftCell 0 = 0 := by rw [CellCenteredGrid.leftCell_def]
    have hright0 : g.rightCell 0 = 1 := by rw [CellCenteredGrid.rightCell_def]
    have h01 : (1 : Fin 2) ≠ 0 := by decide
    rw [h0_eq]
    simp only [hleft0, hright0, ite_true, ite_eq_right h01]
    ring
  have hsc : g.scaledNormal 0 = h • !₂[(3 : ℝ), 0] := by
    rw [CellCenteredGrid.scaledNormal_def]
  have hnorm0 : ‖g.scaledNormal 0‖ = 3 * h := by
    rw [hsc, norm_smul, Real.norm_eq_abs, abs_of_pos hh]
    have hn3 : ‖(!₂[(3 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))‖ = 3 := by
      have hsq : ‖(!₂[(3 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 9 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num
      nlinarith [norm_nonneg (!₂[(3 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))]
    rw [hn3]; ring
  have hunit0 : g.intUnitNormal 0 = !₂[(1 : ℝ), 0] := by
    rw [CellCenteredGrid.intUnitNormal_def, MeshFace.unitNormal_def, unitNormal_def,
      ← CellCenteredGrid.scaledNormal_def, hnorm0, hsc, smul_smul]
    ext i; fin_cases i <;> simp; field_simp [hh.ne']
  have hvol0 : g.cellVolume 0 = (9 / 2 : ℝ) * h ^ 2 := by
    dsimp only [g]
    norm_num
    ring
  have hdx : g.cellCenter (g.rightCell 0) - g.cellCenter (g.leftCell 0) =
      h • !₂[(5 / 2 : ℝ), 2] := by
    have hr : g.cellCenter (g.rightCell 0) = h • !₂[(3 / 2 : ℝ), 3] := by
      rw [CellCenteredGrid.rightCell_def]; rfl
    have hl : g.cellCenter (g.leftCell 0) = h • !₂[(-1 : ℝ), 1] := by
      rw [CellCenteredGrid.leftCell_def]; rfl
    rw [hr, hl, ← smul_sub]
    ext i; fin_cases i <;> norm_num
  have hdot_n : ⟪g.cellCenter (g.rightCell 0) - g.cellCenter (g.leftCell 0),
      g.intUnitNormal 0⟫ = (5 / 2 : ℝ) * h := by
    rw [hdx, hunit0, real_inner_smul_left, PiLp.inner_apply, Fin.sum_univ_two]; norm_num; ring
  have hdot_v : ⟪v, g.cellCenter (g.rightCell 0) - g.cellCenter (g.leftCell 0)⟫ = 2 * h := by
    rw [hdx, real_inner_smul_right, PiLp.inner_apply, Fin.sum_univ_two]; norm_num [v]; ring
  have hnn : ⟪g.intUnitNormal 0, g.intUnitNormal 0⟫ = 1 := by
    rw [hunit0, PiLp.inner_apply, Fin.sum_univ_two]; norm_num
  rw [hcf, sub_zero] at hdiff
  rw [hdiff, hvol0, hnorm0, hdot_n, abs_of_pos (mul_pos (by norm_num) hh), hdot_v, hnn]
  field_simp [hh.ne']
  ring

/-- The unreconstructed scheme fails even zeroth-order consistency in 2D (`|res(h)| → ∞` as
`h → 0⁺`) on `mixed2DMeshScaled` for any `α > 0`. -/
theorem mixed2DMeshScaled_unrecon_blowup {α : ℝ} (hα : 0 < α) :
    let v : EuclideanSpace ℝ (Fin 2) := !₂[(0 : ℝ), 1]
    Tendsto (fun h : ℝ ↦ if hh : 0 < h then
        scalarDiffusionUnreconFVMResidual (mixed2DMeshScaled hh) α
          (fun c ↦ ⟪v, (mixed2DMeshScaled hh).cellCenter c⟫) (fun _ ↦ v)
          (fun b ↦ ⟪v, (mixed2DMeshScaled hh).bndUnitNormal b⟫) 0
      else 0) (𝓝[>] 0) atTop := by
  intro v
  have hc_pos : 0 < 8 * α / 15 := by positivity
  have htend : Tendsto (fun h : ℝ ↦ (8 * α / 15) * h⁻¹) (𝓝[>] 0) atTop :=
    Tendsto.const_mul_atTop hc_pos tendsto_inv_nhdsGT_zero
  refine htend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  rw [dite_eq_left hh, mixed2DMeshScaled_unrecon_res_eq hh, div_eq_mul_inv]
  ring

/-! ### 2. One-Dimensional Multi-Step Trajectories and Matrix Invertibility -/

/-- One step of the 1D implicit defect-correction solver on `3 ≤ j ≤ N - 2` with an arbitrary
numerical flux operator `flux` and `uNext k = u k + du k` for all `k : ℤ` (`du = 0` at
`k = 2, N - 1` for fixed BCs, and `du k = (s - 1) * u k` across `ℤ` for Fourier modes). -/
def IsDefectCorrectionFluxStep1D (α_Jac : ℝ) (N : ℕ) (f : ℝ → ℝ)
    (flux : (ℤ → ℝ) → ℤ → ℝ) (u uNext : ℤ → ℝ) : Prop :=
  ∃ du : ℤ → ℝ,
    (∀ k : ℤ, uNext k = u k + du k) ∧
      ∀ j : ℤ, 3 ≤ j → j ≤ (N : ℤ) - 2 →
        jacobianOp1D α_Jac (gridStep1D N) du j =
          -residual1D f flux (fun k : ℤ ↦ ((k : ℝ) - 1 / 2) * gridStep1D N)
            (gridStep1D N) u j

theorem isDefectCorrectionFluxStep1D_def (α_Jac : ℝ) (N : ℕ) (f : ℝ → ℝ)
    (flux : (ℤ → ℝ) → ℤ → ℝ) (u uNext : ℤ → ℝ) :
    IsDefectCorrectionFluxStep1D α_Jac N f flux u uNext =
      ∃ du : ℤ → ℝ,
        (∀ k : ℤ, uNext k = u k + du k) ∧
          ∀ j : ℤ, 3 ≤ j → j ≤ (N : ℤ) - 2 →
            jacobianOp1D α_Jac (gridStep1D N) du j =
              -residual1D f flux (fun k : ℤ ↦ ((k : ℝ) - 1 / 2) * gridStep1D N)
                (gridStep1D N) u j := by rfl

theorem isDefectCorrectionFluxStep1D_iff (α_Jac : ℝ) (N : ℕ) (f : ℝ → ℝ)
    (flux : (ℤ → ℝ) → ℤ → ℝ) (u uNext : ℤ → ℝ) :
    IsDefectCorrectionFluxStep1D α_Jac N f flux u uNext ↔
      ∃ du : ℤ → ℝ,
        (∀ k : ℤ, uNext k = u k + du k) ∧
          ∀ j : ℤ, 3 ≤ j → j ≤ (N : ℤ) - 2 →
            jacobianOp1D α_Jac (gridStep1D N) du j =
              -residual1D f flux (fun k : ℤ ↦ ((k : ℝ) - 1 / 2) * gridStep1D N)
                (gridStep1D N) u j := Iff.rfl

/-- Subtraction form of `IsDefectCorrectionFluxStep1D`. -/
theorem isDefectCorrectionFluxStep1D_iff_sub (α_Jac : ℝ) (N : ℕ) (f : ℝ → ℝ)
    (flux : (ℤ → ℝ) → ℤ → ℝ) (u uNext : ℤ → ℝ) :
    IsDefectCorrectionFluxStep1D α_Jac N f flux u uNext ↔
      ∀ j : ℤ, 3 ≤ j → j ≤ (N : ℤ) - 2 →
        jacobianOp1D α_Jac (gridStep1D N) (fun k ↦ uNext k - u k) j =
          -residual1D f flux (fun k : ℤ ↦ ((k : ℝ) - 1 / 2) * gridStep1D N)
            (gridStep1D N) u j :=
  ⟨fun ⟨du, hdu, hjac⟩ ↦ (funext fun k ↦ eq_sub_of_add_eq' (hdu k).symm :
      du = fun k ↦ uNext k - u k) ▸ hjac,
    fun h ↦ ⟨fun k ↦ uNext k - u k, fun _ ↦ (add_sub_cancel _ _).symm, h⟩⟩

/-- Fixed-point characterization of `IsDefectCorrectionFluxStep1D`. -/
theorem isDefectCorrectionFluxStep1D_fixedPoint_iff (α_Jac : ℝ) (N : ℕ) (f : ℝ → ℝ)
    (flux : (ℤ → ℝ) → ℤ → ℝ) (u : ℤ → ℝ) :
    IsDefectCorrectionFluxStep1D α_Jac N f flux u u ↔
      ∀ j : ℤ, 3 ≤ j → j ≤ (N : ℤ) - 2 →
        residual1D f flux (fun k : ℤ ↦ ((k : ℝ) - 1 / 2) * gridStep1D N)
          (gridStep1D N) u j = 0 := by
  rw [isDefectCorrectionFluxStep1D_iff_sub]
  refine forall₃_congr fun _ _ _ ↦ ?_
  simp only [jacobianOp1D_apply, sub_self, mul_zero, add_zero, zero_eq_neg]

/-- `IsDefectCorrectionFluxStep1D` specializes identically to `IsDefectCorrectionStep1D` for the
linear alpha-damping flux `alphaFlux1D α (gridStep1D N)`. -/
theorem isDefectCorrectionFluxStep1D_alphaFlux_iff (α α_Jac : ℝ) (N : ℕ) (f : ℝ → ℝ)
    (u uNext : ℤ → ℝ) :
    IsDefectCorrectionFluxStep1D α_Jac N f (alphaFlux1D α (gridStep1D N)) u uNext ↔
      IsDefectCorrectionStep1D α α_Jac N f u uNext := by
  rw [isDefectCorrectionFluxStep1D_iff, isDefectCorrectionStep1D_iff]

/-- Multi-step sequence predicate for repeated iterations of `IsDefectCorrectionStep1D`. -/
def DefectCorrectionIter1D (α α_Jac : ℝ) (N : ℕ) (f : ℝ → ℝ) (seq : ℕ → ℤ → ℝ) : Prop :=
  ∀ n : ℕ, IsDefectCorrectionStep1D α α_Jac N f (seq n) (seq (n + 1))

theorem defectCorrectionIter1D_def (α α_Jac : ℝ) (N : ℕ) (f : ℝ → ℝ) (seq : ℕ → ℤ → ℝ) :
    DefectCorrectionIter1D α α_Jac N f seq =
      ∀ n : ℕ, IsDefectCorrectionStep1D α α_Jac N f (seq n) (seq (n + 1)) := by rfl

@[simp, grind =]
theorem defectCorrectionIter1D_iff (α α_Jac : ℝ) (N : ℕ) (f : ℝ → ℝ) (seq : ℕ → ℤ → ℝ) :
    DefectCorrectionIter1D α α_Jac N f seq ↔
      ∀ n : ℕ, IsDefectCorrectionStep1D α α_Jac N f (seq n) (seq (n + 1)) := Iff.rfl

private lemma fluxDiff_fourierMode_re_step (N : ℕ) (hN : N ≠ 0) {α_Jac β R s : ℝ}
    (hJac : α_Jac ≠ 0) (hβ : β ∈ Set.Ioc 0 Real.pi) (U0 : ℂ) (fluxC : (ℤ → ℂ) → ℤ → ℂ)
    (fluxR : (ℤ → ℝ) → ℤ → ℝ)
    (hRe : ∀ (w : ℤ → ℂ) (j : ℤ), (fluxC w j).re =
      fluxR (fun k ↦ (w k).re) j - fluxR (fun k ↦ (w k).re) (j - 1))
    (hEig : ∀ j : ℤ, fluxC (fourierMode1D U0 β) j = (R : ℂ) * fourierMode1D U0 β j)
    (hs : 1 - R / lambdaLHS α_Jac (gridStep1D N) β = s) :
    let u : ℤ → ℝ := fun k ↦ (fourierMode1D U0 β k).re
    IsDefectCorrectionFluxStep1D α_Jac N (fun _ ↦ 0) fluxR u (fun k ↦ s * u k) := by
  intro u
  let du : ℤ → ℝ := fun k ↦ (fourierMode1D (((s : ℂ) - 1) * U0) β k).re
  have hh : gridStep1D N ≠ 0 := gridStep1D_ne_zero hN
  have hLHS : lambdaLHS α_Jac (gridStep1D N) β ≠ 0 := lambdaLHS_ne_zero hJac hh hβ
  have hm1 : ∀ k : ℤ, fourierMode1D (((s : ℂ) - 1) * U0) β k =
      ((s - 1 : ℝ) : ℂ) * fourierMode1D U0 β k := fun k ↦ by
    simp only [fourierMode1D_apply]; push_cast; ring
  have hstep : lambdaLHS α_Jac (gridStep1D N) β * (s - 1) = -R := by
    have hs' : R / lambdaLHS α_Jac (gridStep1D N) β = 1 - s := by linarith
    calc lambdaLHS α_Jac (gridStep1D N) β * (s - 1)
        = -(lambdaLHS α_Jac (gridStep1D N) β * (R / lambdaLHS α_Jac (gridStep1D N) β)) := by
          rw [hs']; ring
      _ = -R := by rw [mul_div_cancel₀ _ hLHS]
  refine ⟨du, fun k ↦ ?_, fun j _ _ ↦ ?_⟩
  · dsimp only [u, du]
    rw [hm1 k, Complex.re_ofReal_mul]
    ring
  · have hj : jacobianOp1D α_Jac (gridStep1D N) du j =
        (jacobianOp1DC α_Jac (gridStep1D N) (fourierMode1D (((s : ℂ) - 1) * U0) β) j).re :=
      (jacobianOp1DC_re α_Jac (gridStep1D N) _ j).symm
    have hf : (fluxC (fourierMode1D U0 β) j).re =
        residual1D (fun _ ↦ 0) fluxR (fun k : ℤ ↦ ((k : ℝ) - 1 / 2) * gridStep1D N)
          (gridStep1D N) u j := by
      rw [hRe, residual1D_apply, zero_mul, sub_zero]
    rw [hj, jacobianOp1DC_fourierMode, ← hf, hEig j, hm1 j, ← mul_assoc,
      ← Complex.ofReal_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul, hstep, neg_mul]

private lemma fourierMode1D_re_mul_pow (U0 : ℂ) (β c : ℝ) (m : ℕ) (k : ℤ) :
    (fourierMode1D (U0 * ((c : ℝ) : ℂ) ^ m) β k).re =
      c ^ m * (fourierMode1D U0 β k).re := by
  simp only [fourierMode1D_apply]
  rw [mul_right_comm U0 (((c : ℝ) : ℂ) ^ m), mul_comm (U0 * _),
    ← Complex.ofReal_pow, Complex.re_ofReal_mul]

private lemma fourierMode_geom_step {d_amp : ℝ} {U0 : ℂ} {β : ℝ} (n : ℕ) (k : ℤ) :
    d_amp * (d_amp ^ n * (fourierMode1D U0 β k).re) =
      d_amp ^ (n + 1) * (fourierMode1D U0 β k).re := by
  rw [pow_succ]; ring

/-- Multi-step geometric Fourier trajectory for the linear-reconstruction scheme: the sequence
`n ↦ ampLin^n * Re(U_0 e^{i k β})` satisfies `DefectCorrectionIter1D` at every step `n`. -/
theorem defectCorrectionIter1D_fourierMode_re (α : ℝ) {α_Jac β : ℝ} {N : ℕ}
    (hN : N ≠ 0) (hJac : α_Jac ≠ 0) (hβ : β ∈ Set.Ioc 0 Real.pi) (U0 : ℂ) :
    DefectCorrectionIter1D α α_Jac N (fun _ ↦ 0)
      (fun n k ↦ (ampLin α α_Jac β) ^ n * (fourierMode1D U0 β k).re) := by
  intro n
  have h1 := isDefectCorrectionStep1D_fourierMode_re α hN hJac hβ
    (U0 * ((ampLin α α_Jac β : ℝ) : ℂ) ^ n)
  have heq : ∀ m : ℕ,
      (fun k : ℤ ↦ (fourierMode1D (U0 * ((ampLin α α_Jac β : ℝ) : ℂ) ^ m) β k).re) =
      (fun k : ℤ ↦ (ampLin α α_Jac β) ^ m * (fourierMode1D U0 β k).re) := fun m ↦
    funext (fourierMode1D_re_mul_pow U0 β (ampLin α α_Jac β) m)
  rw [heq n] at h1
  convert h1 using 2 with k
  exact (fourierMode_geom_step n k).symm

/-- Whenever `0 < α`, `1 / 2 ≤ α_Jac`, `α / 2 < α_Jac`, and `β ∈ (0, π]`, every real Fourier mode
under `defectCorrectionIter1D_fourierMode_re` converges exponentially to zero. -/
theorem defectCorrectionIter1D_fourierMode_re_tendsto_zero {α α_Jac β : ℝ}
    (hα : 0 < α) (hJac1 : 1 / 2 ≤ α_Jac) (hJac2 : α / 2 < α_Jac)
    (hβ : β ∈ Set.Ioc 0 Real.pi) (U0 : ℂ) (k : ℤ) :
    Tendsto (fun n : ℕ ↦ (ampLin α α_Jac β) ^ n * (fourierMode1D U0 β k).re) atTop (𝓝 0) := by
  have hJac_pos : 0 < α_Jac := by linarith
  have hlt : |ampLin α α_Jac β| < 1 :=
    (stable_ampLin_Ioc_iff hα hJac_pos).mpr ⟨hJac1, hJac2⟩ β hβ
  simpa using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hlt).mul_const (fourierMode1D U0 β k).re

/-- Concrete 1D linear-reconstruction Fourier stability benchmarks: at `α = 4/3, α_Jac = 4/3`, the
iterate decays as `(1 / 4) ^ n * |(fourierMode1D U0 π k).re|`; at `α = 4/3, α_Jac = 5`, it decays
more slowly as `(4 / 5) ^ n`; at `α = 4/3, α_Jac = 3/5`, `β = π`, it diverges as
`(11 / 9) ^ n → ∞`; and at `α = 0, α_Jac = 4/3`, `β = π`, the checkerboard mode stagnates at
`(fourierMode1D U0 π k).re`. -/
theorem oneDim_linear_iter_benchmarks {N : ℕ} (hN : N ≠ 0) (U0 : ℂ) :
    let trajStable :=
      fun n k ↦ (ampLin (4 / 3) (4 / 3) Real.pi) ^ n * (fourierMode1D U0 Real.pi k).re
    let trajSlow := fun n k ↦ (ampLin (4 / 3) 5 (Real.pi / 2)) ^ n *
      (fourierMode1D U0 (Real.pi / 2) k).re
    let trajUnstable := fun n k ↦ (ampLin (4 / 3) (3 / 5) Real.pi) ^ n *
      (fourierMode1D U0 Real.pi k).re
    let trajStag := fun n k ↦ (ampLin 0 (4 / 3) Real.pi) ^ n * (fourierMode1D U0 Real.pi k).re
    DefectCorrectionIter1D (4 / 3) (4 / 3) N (fun _ ↦ 0) trajStable ∧
      (∀ n k, |trajStable n k| ≤ (1 / 4 : ℝ) ^ n * |(fourierMode1D U0 Real.pi k).re|) ∧
      DefectCorrectionIter1D (4 / 3) 5 N (fun _ ↦ 0) trajSlow ∧
      (∀ n k, |trajSlow n k| ≤ (4 / 5 : ℝ) ^ n * |(fourierMode1D U0 (Real.pi / 2) k).re|) ∧
      DefectCorrectionIter1D (4 / 3) (3 / 5) N (fun _ ↦ 0) trajUnstable ∧
      (U0.re ≠ 0 → Tendsto (fun n : ℕ ↦ |trajUnstable n 0|) atTop atTop) ∧
      DefectCorrectionIter1D 0 (4 / 3) N (fun _ ↦ 0) trajStag ∧
      (∀ n k, trajStag n k = (fourierMode1D U0 Real.pi k).re) := by
  intro trajStable trajSlow trajUnstable trajStag
  have hpi : Real.pi ∈ Set.Ioc 0 Real.pi := ⟨Real.pi_pos, le_rfl⟩
  have hpi2 : Real.pi / 2 ∈ Set.Ioc 0 Real.pi := ⟨by positivity, by linarith [Real.pi_pos]⟩
  refine ⟨defectCorrectionIter1D_fourierMode_re (4 / 3) hN (by norm_num) hpi U0, fun n k ↦ ?_,
    defectCorrectionIter1D_fourierMode_re (4 / 3) hN (by norm_num) hpi2 U0, fun n k ↦ ?_,
    defectCorrectionIter1D_fourierMode_re (4 / 3) hN (by norm_num) hpi U0, fun hU ↦ ?_,
    defectCorrectionIter1D_fourierMode_re 0 hN (by norm_num) hpi U0, fun n k ↦ ?_⟩
  · dsimp only [trajStable]; rw [abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg _) (ampLin_four_thirds_four_thirds_le.1 Real.pi) n)
      (abs_nonneg _)
  · dsimp only [trajSlow]; rw [abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg _) (ampLin_four_thirds_five_le.1 (Real.pi / 2)) n)
      (abs_nonneg _)
  · dsimp only [trajUnstable]
    simp_rw [ampLin_four_thirds_three_fifths_pi.1, abs_mul, abs_pow, abs_neg,
      abs_of_pos (by norm_num : (0 : ℝ) < 11 / 9)]
    exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).atTop_mul_const
      (abs_pos.mpr (by simp [fourierMode1D_apply, hU]))
  · dsimp only [trajStag]; rw [ampLin_pi]; norm_num

/-- Multi-step quadratic stabilization trajectory: at `α = 4/3, α_Jac = 3/5`, quadratic
reconstruction yields `IsDefectCorrectionFluxStep1D` steps whose iterates decay geometrically at
rate `(2 / 3) ^ n → 0` for all `β ∈ (0, π]`. -/
theorem oneDim_quadratic_stabilization_iter {N : ℕ} (hN : N ≠ 0) {β : ℝ}
    (hβ : β ∈ Set.Ioc 0 Real.pi) (U0 : ℂ) :
    let trajQuad := fun n k ↦ (ampQuad (4 / 3) (3 / 5) β) ^ n * (fourierMode1D U0 β k).re
    (∀ n : ℕ, IsDefectCorrectionFluxStep1D (3 / 5) N (fun _ ↦ 0)
        (alphaFluxQuad1D (4 / 3) (gridStep1D N)) (trajQuad n) (trajQuad (n + 1))) ∧
      (∀ n k, |trajQuad n k| ≤ (2 / 3 : ℝ) ^ n * |(fourierMode1D U0 β k).re|) ∧
      (∀ k, Tendsto (fun n ↦ trajQuad n k) atTop (𝓝 0)) := by
  intro trajQuad
  have hh : gridStep1D N ≠ 0 := gridStep1D_ne_zero hN
  have hRe : ∀ (w : ℤ → ℂ) (j : ℤ),
      (fluxDiffQuad1DC (4 / 3) (gridStep1D N) w j).re =
        alphaFluxQuad1D (4 / 3) (gridStep1D N) (fun k ↦ (w k).re) j -
        alphaFluxQuad1D (4 / 3) (gridStep1D N) (fun k ↦ (w k).re) (j - 1) := by
    intro w j
    have hq_re := fluxDiff1DC_re ((4 / 3 : ℝ) / 2) (gridStep1D N) w j
    have heqC : fluxDiffQuad1DC (4 / 3) (gridStep1D N) w j =
        fluxDiff1DC ((4 / 3 : ℝ) / 2) (gridStep1D N) w j := by
      rw [fluxDiffQuad1DC_eq_h_smul_symmetricDiffComb, fluxDiff1DC_eq_h_smul_symmetricDiffComb,
        alphaQuadWeights_eq_alphaLinearWeights]
    have heqR : ∀ t : ℤ, alphaFluxQuad1D (4 / 3) (gridStep1D N) (fun k ↦ (w k).re) t =
        alphaFlux1D ((4 / 3 : ℝ) / 2) (gridStep1D N) (fun k ↦ (w k).re) t := fun t ↦
      alphaFluxQuad1D_eq_alphaFlux1D (4 / 3) hh _ t
    rw [heqC, hq_re, heqR j, heqR (j - 1)]
  refine ⟨fun n ↦ ?_, fun n k ↦ ?_, fun k ↦ ?_⟩
  · have hs := one_sub_div_lambdaLHS_eq_ampQuad (4 / 3) hβ hh (by norm_num : (3 / 5 : ℝ) ≠ 0)
    have hstep := fluxDiff_fourierMode_re_step N hN (by norm_num : (3 / 5 : ℝ) ≠ 0) hβ
      (U0 * ((ampQuad (4 / 3) (3 / 5) β : ℝ) : ℂ) ^ n)
      (fluxDiffQuad1DC (4 / 3) (gridStep1D N))
      (alphaFluxQuad1D (4 / 3) (gridStep1D N))
      hRe (fun j ↦ fluxDiffQuad1DC_fourierMode (4 / 3) (gridStep1D N) _ β j) hs
    have heq : ∀ m : ℕ,
        (fun k : ℤ ↦
          (fourierMode1D (U0 * ((ampQuad (4 / 3) (3 / 5) β : ℝ) : ℂ) ^ m) β k).re) =
        trajQuad m := fun m ↦ funext (fourierMode1D_re_mul_pow U0 β (ampQuad (4 / 3) (3 / 5) β) m)
    rw [heq n] at hstep
    convert hstep using 2 with k
    exact (fourierMode_geom_step n k).symm
  · dsimp only [trajQuad]; rw [abs_mul, abs_pow]
    have hle := ampQuad_four_thirds_three_fifths_le.1 β ⟨hβ.1.le, hβ.2⟩
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hle n) (abs_nonneg _)
  · have hlt := ampQuad_four_thirds_three_fifths_le.2.1 β ⟨hβ.1.le, hβ.2⟩
    simpa [trajQuad] using
      (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hlt).mul_const (fourierMode1D U0 β k).re

/-- Multi-step unreconstructed no-gradient trajectories at `α = 1`: diverging at `α_Jac = 2 / 5`
with rate `(3 / 2) ^ n` and converging at `α_Jac = 3 / 2` with rate `(1 / 3) ^ n`. -/
theorem oneDim_unreconNoGrad_iter_benchmarks {N : ℕ} (hN : N ≠ 0) {β : ℝ}
    (hβ : β ∈ Set.Ioc 0 Real.pi) (U0 : ℂ) :
    let trajDiv := fun n k ↦ (ampUnreconNoGrad 1 (2 / 5)) ^ n * (fourierMode1D U0 β k).re
    let trajConv := fun n k ↦ (ampUnreconNoGrad 1 (3 / 2)) ^ n * (fourierMode1D U0 β k).re
    (∀ n : ℕ, IsDefectCorrectionFluxStep1D (2 / 5) N (fun _ ↦ 0)
        (alphaFluxUnreconNoGrad1D 1 (gridStep1D N)) (trajDiv n) (trajDiv (n + 1))) ∧
      (∀ k, (fourierMode1D U0 β k).re ≠ 0 →
        Tendsto (fun n : ℕ ↦ |trajDiv n k|) atTop atTop) ∧
      (∀ n : ℕ, IsDefectCorrectionFluxStep1D (3 / 2) N (fun _ ↦ 0)
        (alphaFluxUnreconNoGrad1D 1 (gridStep1D N)) (trajConv n) (trajConv (n + 1))) ∧
      (∀ k, Tendsto (fun n ↦ trajConv n k) atTop (𝓝 0)) := by
  intro trajDiv trajConv
  have hh : gridStep1D N ≠ 0 := gridStep1D_ne_zero hN
  have hRe : ∀ (w : ℤ → ℂ) (j : ℤ),
      (fluxDiffUnreconNoGrad1DC 1 (gridStep1D N) w j).re =
        alphaFluxUnreconNoGrad1D 1 (gridStep1D N) (fun k ↦ (w k).re) j -
        alphaFluxUnreconNoGrad1D 1 (gridStep1D N) (fun k ↦ (w k).re) (j - 1) := by
    intro w j
    have heqC : fluxDiffUnreconNoGrad1DC 1 (gridStep1D N) w j =
        jacobianOp1DC 1 (gridStep1D N) w j :=
      fluxDiffUnreconNoGrad1DC_eq_jacobianOp1DC 1 (gridStep1D N) w j
    have heqR : jacobianOp1D 1 (gridStep1D N) (fun k ↦ (w k).re) j =
        alphaFluxUnreconNoGrad1D 1 (gridStep1D N) (fun k ↦ (w k).re) j -
        alphaFluxUnreconNoGrad1D 1 (gridStep1D N) (fun k ↦ (w k).re) (j - 1) :=
      jacobianOp1D_eq_alphaFluxUnreconNoGrad_diff 1 (gridStep1D N) (fun k ↦ (w k).re) j
    rw [heqC, jacobianOp1DC_re, heqR]
  have hmk : ∀ (α_Jac : ℝ) (hJac : α_Jac ≠ 0) (n : ℕ),
      IsDefectCorrectionFluxStep1D α_Jac N (fun _ ↦ 0)
        (alphaFluxUnreconNoGrad1D 1 (gridStep1D N))
        (fun k ↦ (ampUnreconNoGrad 1 α_Jac) ^ n * (fourierMode1D U0 β k).re)
        (fun k ↦ (ampUnreconNoGrad 1 α_Jac) ^ (n + 1) * (fourierMode1D U0 β k).re) :=
    fun α_Jac hJac n ↦ by
      have hs := one_sub_div_lambdaLHS_eq_ampUnreconNoGrad 1 hβ hh hJac
      have hstep := fluxDiff_fourierMode_re_step N hN hJac hβ
        (U0 * ((ampUnreconNoGrad 1 α_Jac : ℝ) : ℂ) ^ n)
        (fluxDiffUnreconNoGrad1DC 1 (gridStep1D N))
        (alphaFluxUnreconNoGrad1D 1 (gridStep1D N))
        hRe (fun j ↦ fluxDiffUnreconNoGrad1DC_fourierMode 1 (gridStep1D N) _ β j) hs
      have heq : ∀ m : ℕ,
          (fun k : ℤ ↦
            (fourierMode1D (U0 * ((ampUnreconNoGrad 1 α_Jac : ℝ) : ℂ) ^ m) β k).re) =
          (fun k ↦ (ampUnreconNoGrad 1 α_Jac) ^ m * (fourierMode1D U0 β k).re) := fun m ↦
        funext (fourierMode1D_re_mul_pow U0 β (ampUnreconNoGrad 1 α_Jac) m)
      rw [heq n] at hstep
      convert hstep using 2 with k
      exact (fourierMode_geom_step n k).symm
  refine ⟨fun n ↦ hmk (2 / 5) (by norm_num) n, fun k hk ↦ ?_,
    fun n ↦ hmk (3 / 2) (by norm_num) n, fun k ↦ ?_⟩
  · dsimp only [trajDiv]
    simp_rw [abs_mul, abs_pow, ampUnreconNoGrad_one_two_fifths.1, abs_neg,
      abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
    exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).atTop_mul_const (abs_pos.mpr hk)
  · dsimp only [trajConv]
    simpa using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one
      ampUnreconNoGrad_one_three_halves.2).mul_const (fourierMode1D U0 β k).re

/-- Direct `(m × m)` tridiagonal 1D Jacobian matrix `- (α_Jac / h) • T_m` acting on the interior
unknowns `j = 3, ..., N - 2` (`m = N - 4`) in the 1D implicit defect-correction solver. -/
noncomputable def jacobianMatrix1D (α_Jac h : ℝ) (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  -(α_Jac / h) • Matrix.poissonTridiag m

theorem jacobianMatrix1D_def (α_Jac h : ℝ) (m : ℕ) :
    jacobianMatrix1D α_Jac h m = -(α_Jac / h) • Matrix.poissonTridiag m := by rfl

@[simp, grind =]
theorem jacobianMatrix1D_apply (α_Jac h : ℝ) (m : ℕ) (i j : Fin m) :
    jacobianMatrix1D α_Jac h m i j =
      if i.1 = j.1 then -(2 * α_Jac / h)
      else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then α_Jac / h
      else 0 := by
  rw [jacobianMatrix1D_def, Matrix.smul_apply, smul_eq_mul, Matrix.poissonTridiag_apply]
  split_ifs <;> ring

/-- Bridge from `jacobianMatrix1D` to the scaled Dirichlet Laplacian
`Matrix.dirichletLaplacian1D`. -/
theorem jacobianMatrix1D_eq_smul_dirichletLaplacian1D (α_Jac : ℝ) {h : ℝ} (hh : h ≠ 0) (m : ℕ) :
    jacobianMatrix1D α_Jac h m = (-α_Jac * h) • Matrix.dirichletLaplacian1D m h := by
  ext i j
  rw [jacobianMatrix1D_def, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
    Matrix.dirichletLaplacian1D_apply]
  field_simp [hh]

/-- Action of `jacobianMatrix1D α_Jac h m` on an interior vector `v : Fin m → ℝ` coincides with
the stencil operator `jacobianOp1D α_Jac h` on the zero-extended sequence `duExt` (`duExt 2 = 0`,
`duExt (m + 3) = 0`) at every interior index `i + 3`. -/
theorem jacobianMatrix1D_mulVec_eq_jacobianOp1D (α_Jac h : ℝ) (m : ℕ) (v : Fin m → ℝ) (i : Fin m) :
    let duExt : ℤ → ℝ := fun k ↦
      if hk : 3 ≤ k ∧ k < (m : ℤ) + 3 then v ⟨(k - 3).toNat, by omega⟩ else 0
    (jacobianMatrix1D α_Jac h m *ᵥ v) i = jacobianOp1D α_Jac h duExt ((i.1 : ℤ) + 3) := by
  intro duExt
  have hsum : (jacobianMatrix1D α_Jac h m *ᵥ v) i =
      (if hi0 : 0 < i.1 then (α_Jac / h) * v ⟨i.1 - 1, by omega⟩ else 0) -
      (2 * α_Jac / h) * v i +
      (if him : i.1 + 1 < m then (α_Jac / h) * v ⟨i.1 + 1, him⟩ else 0) := by
    dsimp only [Matrix.mulVec, dotProduct]
    have hsplit : ∀ j : Fin m,
        jacobianMatrix1D α_Jac h m i j * v j =
          (if j = i then -(2 * α_Jac / h) * v i else 0) +
          (if j.1 + 1 = i.1 then (α_Jac / h) * v j else 0) +
          (if i.1 + 1 = j.1 then (α_Jac / h) * v j else 0) := fun j ↦ by
      rw [jacobianMatrix1D_apply]
      by_cases hij : i = j
      · subst hij; simp
      · have hval_ne : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
        have hji : j ≠ i := Ne.symm hij
        by_cases h1 : i.1 + 1 = j.1
        · have h2 : j.1 + 1 ≠ i.1 := by omega
          simp [hval_ne, hji, h1, h2]
        · by_cases h2 : j.1 + 1 = i.1
          · simp [hval_ne, hji, h1, h2]
          · simp [hval_ne, hji, h1, h2]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hprev :
        ∑ x : Fin m, (if x.1 + 1 = i.1 then (α_Jac / h) * v x else 0) =
          if hi0 : 0 < i.1 then (α_Jac / h) * v ⟨i.1 - 1, by omega⟩ else 0 := by
      split_ifs with hi0
      · rw [Finset.sum_eq_single ⟨i.1 - 1, by omega⟩]
        · simp [show i.1 - 1 + 1 = i.1 by omega]
        · intro b _ hne
          have hbv : b.1 + 1 ≠ i.1 := fun heq ↦ hne (Fin.ext (by simp; omega))
          simp [hbv]
        · intro hmem; exact (hmem (Finset.mem_univ _)).elim
      · refine Finset.sum_eq_zero fun b _ ↦ ?_
        have hbv : b.1 + 1 ≠ i.1 := by omega
        simp [hbv]
    have hnext :
        ∑ x : Fin m, (if i.1 + 1 = x.1 then (α_Jac / h) * v x else 0) =
          if him : i.1 + 1 < m then (α_Jac / h) * v ⟨i.1 + 1, him⟩ else 0 := by
      split_ifs with him
      · rw [Finset.sum_eq_single ⟨i.1 + 1, him⟩]
        · simp
        · intro b _ hne
          have hbv : i.1 + 1 ≠ b.1 := fun heq ↦ hne (Fin.ext heq.symm)
          simp [hbv]
        · intro hmem; exact (hmem (Finset.mem_univ _)).elim
      · refine Finset.sum_eq_zero fun b _ ↦ ?_
        have hbv : i.1 + 1 ≠ b.1 := by omega
        simp [hbv]
    rw [hprev, hnext]; ring
  rw [hsum, jacobianOp1D_apply]
  have hcur : duExt ((i.1 : ℤ) + 3) = v i := by
    dsimp only [duExt]
    rw [dite_eq_left (by omega : 3 ≤ (i.1 : ℤ) + 3 ∧ (i.1 : ℤ) + 3 < (m : ℤ) + 3)]
    simp
  have hprev : duExt ((i.1 : ℤ) + 3 - 1) =
      if hi0 : 0 < i.1 then v ⟨i.1 - 1, by omega⟩ else 0 := by
    dsimp only [duExt]
    split_ifs with hk hi0 hi0 <;> first | omega | rfl | (congr 1; apply Fin.ext; simp; omega)
  have hnext : duExt ((i.1 : ℤ) + 3 + 1) =
      if him : i.1 + 1 < m then v ⟨i.1 + 1, him⟩ else 0 := by
    dsimp only [duExt]
    split_ifs with hk him him <;> first | omega | rfl | (congr 1; apply Fin.ext; simp; omega)
  rw [hcur, hprev, hnext]
  split_ifs <;> ring

/-- Direct invertibility of the `(m × m)` tridiagonal 1D Jacobian matrix for all `α_Jac ≠ 0`,
`h ≠ 0`, proved via `Matrix.posDef_dirichletLaplacian1D`. -/
theorem isUnit_jacobianMatrix1D {α_Jac h : ℝ} (hJac : α_Jac ≠ 0) (hh : h ≠ 0) (m : ℕ) :
    IsUnit (jacobianMatrix1D α_Jac h m) := by
  have hpd : (Matrix.dirichletLaplacian1D m h).PosDef := Matrix.posDef_dirichletLaplacian1D m hh
  have hdet_pos : 0 < (Matrix.dirichletLaplacian1D m h).det := hpd.det_pos
  have hc_ne : (-α_Jac * h) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hJac) hh
  have hdet_ne : (jacobianMatrix1D α_Jac h m).det ≠ 0 := by
    rw [jacobianMatrix1D_eq_smul_dirichletLaplacian1D α_Jac hh, Matrix.det_smul]
    exact mul_ne_zero (by simpa [Fintype.card_fin] using pow_ne_zero m hc_ne) hdet_pos.ne'
  exact (Matrix.isUnit_iff_isUnit_det _).mpr hdet_ne.isUnit

/-- Interior `DefectCorrectionLinearization (N - 4)` for the 1D steady diffusion problem on a
uniform grid of `N ≥ 5` cells with fixed boundary values `uBnd` at `j = 1, 2, N - 1, N`. -/
noncomputable def oneDimLinearization (α α_Jac : ℝ) (N : ℕ) (f : ℝ → ℝ) (uBnd : ℤ → ℝ) :
    DefectCorrectionLinearization (N - 4) where
  residual uInt i :=
    let uFull : ℤ → ℝ := fun k ↦
      if hk : 3 ≤ k ∧ k ≤ (N : ℤ) - 2 then uInt ⟨(k - 3).toNat, by omega⟩ else uBnd k
    residual1D f (alphaFlux1D α (gridStep1D N))
      (fun k : ℤ ↦ ((k : ℝ) - 1 / 2) * gridStep1D N) (gridStep1D N) uFull ((i.1 : ℤ) + 3)
  lowOrderJacobian _ := jacobianMatrix1D α_Jac (gridStep1D N) (N - 4)

theorem oneDimLinearization_def (α α_Jac : ℝ) (N : ℕ) (f : ℝ → ℝ) (uBnd : ℤ → ℝ) :
    oneDimLinearization α α_Jac N f uBnd =
      { residual := fun uInt i ↦
          let uFull : ℤ → ℝ := fun k ↦
            if hk : 3 ≤ k ∧ k ≤ (N : ℤ) - 2 then uInt ⟨(k - 3).toNat, by omega⟩ else uBnd k
          residual1D f (alphaFlux1D α (gridStep1D N))
            (fun k : ℤ ↦ ((k : ℝ) - 1 / 2) * gridStep1D N) (gridStep1D N) uFull ((i.1 : ℤ) + 3)
        lowOrderJacobian := fun _ ↦ jacobianMatrix1D α_Jac (gridStep1D N) (N - 4) } := by rfl

@[simp, grind =]
theorem oneDimLinearization_lowOrderJacobian (α α_Jac : ℝ) (N : ℕ) (f : ℝ → ℝ)
    (uBnd : ℤ → ℝ) (uInt : Fin (N - 4) → ℝ) :
    (oneDimLinearization α α_Jac N f uBnd).lowOrderJacobian uInt =
      jacobianMatrix1D α_Jac (gridStep1D N) (N - 4) := by rfl

/-- Unique solvability of each 1D defect-correction step for any `N ≥ 5` and `α_Jac ≠ 0`. -/
theorem oneDimLinearization_step_exists_unique (α : ℝ) {α_Jac : ℝ} (hJac : α_Jac ≠ 0)
    {N : ℕ} (hN : 5 ≤ N) (f : ℝ → ℝ) (uBnd : ℤ → ℝ) (uInt : Fin (N - 4) → ℝ) :
    ∃! uNext : Fin (N - 4) → ℝ,
      (oneDimLinearization α α_Jac N f uBnd).step uInt uNext := by
  have hh : gridStep1D N ≠ 0 := gridStep1D_ne_zero (by omega)
  exact (oneDimLinearization α α_Jac N f uBnd).step_exists_of_isUnit
    (by rw [oneDimLinearization_lowOrderJacobian]; exact isUnit_jacobianMatrix1D hJac hh (N - 4))

/-- Direct invertibility and unique step solvability for the `N = 16` (`12 × 12` interior)
uniform-grid 1D defect-correction system whenever `α_Jac ≠ 0`. -/
theorem oneDimLinearization_N16_exists_unique (α : ℝ) {α_Jac : ℝ} (hJac : α_Jac ≠ 0)
    (f : ℝ → ℝ) (uBnd : ℤ → ℝ) (uInt : Fin 12 → ℝ) :
    ∃! uNext : Fin 12 → ℝ,
      (oneDimLinearization α α_Jac 16 f uBnd).step uInt uNext :=
  oneDimLinearization_step_exists_unique α hJac (by decide : 5 ≤ 16) f uBnd uInt

/-- Sanity check on `N = 5`: a single interior unit impulse at `j = 3` from `u = 0` cannot
satisfy `IsDefectCorrectionStep1D` when `α_Jac ≠ 0`, since constraining `du` on all `ℤ` forces
`du 2 = du 4 = 0` and `jacobianOp1D α_Jac (gridStep1D 5) du 3 = -(10 * α_Jac) ≠ 0`. -/
theorem not_isDefectCorrectionStep1D_N5_impulse {α α_Jac : ℝ} (hJac : α_Jac ≠ 0) :
    ¬ IsDefectCorrectionStep1D α α_Jac 5 (fun _ ↦ 0) (fun _ ↦ 0)
      (fun k ↦ if k = 3 then 1 else 0) := by
  rw [isDefectCorrectionStep1D_iff_sub]
  intro h
  have h3 := h 3 (by decide) (by decide)
  simp only [jacobianOp1D_apply, residual1D_apply, alphaFlux1D_apply, linReconJump1D_apply,
    linReconRight1D_apply, linReconLeft1D_apply, centralDiffGrad1D_apply, gridStep1D_apply] at h3
  norm_num at h3
  exact hJac (by linarith)

/-- Fixed-point soundness for any grid size `N` (including `N = 16`): if an interior cell
`3 ≤ j ≤ N - 2` has nonzero residual, then `u` is not a fixed point of
`IsDefectCorrectionStep1D`. -/
theorem not_isDefectCorrectionStep1D_fixed_of_res_ne_zero {α : ℝ} (α_Jac : ℝ) {N : ℕ}
    {f : ℝ → ℝ} {u : ℤ → ℝ} {j : ℤ} (hj3 : 3 ≤ j) (hjN : j ≤ (N : ℤ) - 2)
    (hres : residual1D f (alphaFlux1D α (gridStep1D N))
      (fun k : ℤ ↦ ((k : ℝ) - 1 / 2) * gridStep1D N) (gridStep1D N) u j ≠ 0) :
    ¬ IsDefectCorrectionStep1D α α_Jac N f u u := by
  rw [← isDefectCorrectionFluxStep1D_alphaFlux_iff, isDefectCorrectionFluxStep1D_fixedPoint_iff]
  exact fun h ↦ hres (h j hj3 hjN)

/-- Equivalence between a single matrix defect-correction step of `oneDimLinearization` on the
interior unknowns `Fin (N - 4)` and the global stencil relation `IsDefectCorrectionStep1D` on
boundary-extended grid functions (`uBnd` outside `3 ≤ k ≤ N - 2`) for any `N ≥ 5`. -/
theorem oneDimLinearization_step_iff_isDefectCorrectionStep1D (α α_Jac : ℝ) {N : ℕ} (hN : 5 ≤ N)
    (f : ℝ → ℝ) (uBnd : ℤ → ℝ) (uInt uNextInt : Fin (N - 4) → ℝ) :
    let uFull : ℤ → ℝ := fun k ↦
      if hk : 3 ≤ k ∧ k ≤ (N : ℤ) - 2 then uInt ⟨(k - 3).toNat, by omega⟩ else uBnd k
    let uNextFull : ℤ → ℝ := fun k ↦
      if hk : 3 ≤ k ∧ k ≤ (N : ℤ) - 2 then uNextInt ⟨(k - 3).toNat, by omega⟩ else uBnd k
    (oneDimLinearization α α_Jac N f uBnd).step uInt uNextInt ↔
      IsDefectCorrectionStep1D α α_Jac N f uFull uNextFull := by
  intro uFull uNextFull
  have hsub :
      (fun k : ℤ ↦ uNextFull k - uFull k) =
        fun k : ℤ ↦ if hk : 3 ≤ k ∧ k < ((N - 4 : ℕ) : ℤ) + 3 then
          (uNextInt - uInt) ⟨(k - 3).toNat, by omega⟩ else 0 := by
    ext k
    dsimp only [uFull, uNextFull]
    split_ifs with h1 h2 h2
    · rfl
    · omega
    · omega
    · exact sub_self _
  rw [DefectCorrectionLinearization.step_iff, defectCorrectionStep_iff,
    isDefectCorrectionStep1D_iff_sub, oneDimLinearization_lowOrderJacobian]
  constructor
  · rintro ⟨duInt, hJ, hnext⟩ j hj3 hjN
    have hdu : duInt = uNextInt - uInt := funext fun idx ↦ by
      have hi := congrFun hnext idx
      dsimp only [Pi.add_apply, Pi.sub_apply] at hi ⊢
      linarith
    subst hdu
    let i : Fin (N - 4) := ⟨(j - 3).toNat, by omega⟩
    have hi_eq : (i.1 : ℤ) + 3 = j := by dsimp [i]; omega
    have hJi := congrFun hJ i
    dsimp only [oneDimLinearization, Pi.neg_apply] at hJi
    rw [jacobianMatrix1D_mulVec_eq_jacobianOp1D, ← hsub, hi_eq] at hJi
    exact hJi
  · intro h
    refine ⟨uNextInt - uInt, funext fun i ↦ ?_, funext fun i ↦ ?_⟩
    · have hi3 : 3 ≤ (i.1 : ℤ) + 3 := by omega
      have hiN : (i.1 : ℤ) + 3 ≤ (N : ℤ) - 2 := by omega
      have hJi := h ((i.1 : ℤ) + 3) hi3 hiN
      dsimp only [oneDimLinearization, Pi.neg_apply]
      rw [jacobianMatrix1D_mulVec_eq_jacobianOp1D, ← hsub]
      exact hJi
    · dsimp only [Pi.add_apply, Pi.sub_apply]; ring

attribute [nolint defsWithUnderscore] scalarDiffusionFVMResidual scalarDiffusionUnreconFVMResidual
  mixed2DMeshScaled IsDefectCorrectionFluxStep1D DefectCorrectionIter1D jacobianMatrix1D
  oneDimLinearization

end Papers.arxiv_2608_17664
