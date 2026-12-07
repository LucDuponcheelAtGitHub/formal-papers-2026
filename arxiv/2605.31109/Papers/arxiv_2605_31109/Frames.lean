module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabin-Viorel Anton, Bernardo Sousa Alves,
   Christian Siemes, Jose van den IJssel, Pieter N. A. M. Visser, "An extended scattering kernel
   formalism for multi-scale gas-surface dynamics", arXiv:2605.31109 (v2),
   https://arxiv.org/abs/2605.31109. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import PaperLib.Analysis.KineticTransport.SphericalTurnOperator

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases

/-!
# Reference Frames, SO(3) Transformations, and Maxwell-Boltzmann Distribution

Global and local right-handed orthonormal frames, `SO(3)` global-to-local rotation matrices,
Euclidean `LinearIsometryEquiv` frame maps (preserving Lebesgue volume), and the three-dimensional
Maxwell-Boltzmann equilibrium velocity distribution.

## Main declarations

- Cross product & `SO(3)` conversions: `euclidCross`, `so3ToLinearIsometryEquiv`,
  `so3_measurePreserving`, `RightHandedFrame`.
- Global frame (`def:global_frame`): `HasGlobalNormalAvg`, `HasTimeAvgVelocity`,
  `globalRefVec`, `globalFrameX`, `globalFrameY`, `globalFrame`.
- Local frame (`def:local_frame`, `pp2:eq:global_local_vector_trans`): `sphericalNormal`,
  `rotZ`, `rotY`, `localTransformMatrix`, `localTransformMatrix_mem_SO3`, `localFrameIso`,
  `localFrameX`, `localFrameY`, `localFrameOfUnitNormal`, `localFrameIsoOfNormal`,
  `localFrameXRaw`, `localFrameYRaw`.
- Maxwell-Boltzmann PDF (`def:MaxwellBoltzmann`): `maxwellBoltzmann`, `maxwellBoltzmann_neg`,
  `maxwellBoltzmann_map_isometry`.

## Source correspondence

- `sn-article.tex` (`arXiv:2605.31109v2`):
  `\label{def:MaxwellBoltzmann}`,
  `\label{fig:coordinate_systems}`.

## Formalization Notes

- In `\label{def:global_frame}`, the area-averaged normal limit is not normalized by its Euclidean
  norm, so `‖n_G‖ = 1` fails in general on curved surfaces; `globalFrame` explicitly takes a
  unit normal `‖z_G‖ = 1`.
- In `\label{def:local_frame}`, the literal tangent basis formulas `localFrameXRaw` and
  `localFrameYRaw` produce a left-handed frame (`det = -1`) and negate the first row of
  `T_y(θ_{n_1}) T_z(θ_{n_2})`; `localFrameX` and `localFrameY` record the right-handed form
  matching `T_y(θ_{n_1}) T_z(θ_{n_2}) ∈ SO(3)`.
-/

public section

namespace Papers.arxiv_2605_31109

open Filter MeasureTheory
open scoped Matrix InnerProductSpace

noncomputable section

/-- Standard basis vector `e₀ = [1, 0, 0]^T` in `EuclideanSpace ℝ (Fin 3)`. -/
def stdE0 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1

/-- Standard basis vector `e₁ = [0, 1, 0]^T` in `EuclideanSpace ℝ (Fin 3)`. -/
def stdE1 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1

/-- Standard basis vector `e₂ = [0, 0, 1]^T` in `EuclideanSpace ℝ (Fin 3)`. -/
def stdE2 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1

theorem stdE0_def : stdE0 = EuclideanSpace.single 0 (1 : ℝ) := by rw [stdE0]

theorem stdE1_def : stdE1 = EuclideanSpace.single 1 (1 : ℝ) := by rw [stdE1]

theorem stdE2_def : stdE2 = EuclideanSpace.single 2 (1 : ℝ) := by rw [stdE2]

@[simp]
theorem stdE0_apply (i : Fin 3) : stdE0 i = if i = 0 then 1 else 0 := by
  fin_cases i <;> simp [stdE0]

@[simp]
theorem stdE1_apply (i : Fin 3) : stdE1 i = if i = 1 then 1 else 0 := by
  fin_cases i <;> simp [stdE1]

@[simp]
theorem stdE2_apply (i : Fin 3) : stdE2 i = if i = 2 then 1 else 0 := by
  fin_cases i <;> simp [stdE2]

@[simp]
theorem norm_stdE0 : ‖stdE0‖ = 1 := by
  simp [stdE0, PiLp.norm_single]

@[simp]
theorem norm_stdE1 : ‖stdE1‖ = 1 := by
  simp [stdE1, PiLp.norm_single]

@[simp]
theorem norm_stdE2 : ‖stdE2‖ = 1 := by
  simp [stdE2, PiLp.norm_single]

/-- Euclidean cross product on `EuclideanSpace ℝ (Fin 3)`. -/
def euclidCross (u v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (u.ofLp ⨯₃ v.ofLp)

theorem euclidCross_def (u v : EuclideanSpace ℝ (Fin 3)) :
    euclidCross u v = WithLp.toLp 2 (u.ofLp ⨯₃ v.ofLp) := by
  rw [euclidCross]

@[simp]
theorem euclidCross_ofLp (u v : EuclideanSpace ℝ (Fin 3)) :
    (euclidCross u v).ofLp = u.ofLp ⨯₃ v.ofLp := by
  rw [euclidCross, WithLp.ofLp_toLp]

@[simp]
theorem euclidCross_apply (u v : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    euclidCross u v i = (u.ofLp ⨯₃ v.ofLp) i := by
  rw [euclidCross_ofLp]

@[simp]
theorem euclidCross_anticomm (u v : EuclideanSpace ℝ (Fin 3)) :
    -(euclidCross u v) = euclidCross v u := by
  ext i
  change -(euclidCross u v i) = euclidCross v u i
  fin_cases i <;> simp [euclidCross_apply, cross_apply] <;> ring

@[simp]
theorem euclidCross_self (u : EuclideanSpace ℝ (Fin 3)) : euclidCross u u = 0 := by
  ext i
  simp [euclidCross_apply]

private theorem inner_euclid_eq_dotProduct (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, v⟫_ℝ = u.ofLp ⬝ᵥ v.ofLp := by
  simp [PiLp.inner_apply, dotProduct, mul_comm]

@[simp]
theorem inner_euclidCross_left (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, euclidCross u v⟫_ℝ = 0 := by
  rw [inner_euclid_eq_dotProduct, euclidCross_ofLp, dot_self_cross]

@[simp]
theorem inner_euclidCross_right (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪v, euclidCross u v⟫_ℝ = 0 := by
  rw [inner_euclid_eq_dotProduct, euclidCross_ofLp, dot_cross_self]

theorem euclidCross_inner_left (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪euclidCross u v, u⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_euclidCross_left]

theorem euclidCross_inner_right (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪euclidCross u v, v⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_euclidCross_right]

theorem triple_product_euclid_eq_det (u v w : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, euclidCross v w⟫_ℝ = Matrix.det ![u.ofLp, v.ofLp, w.ofLp] := by
  rw [inner_euclid_eq_dotProduct, euclidCross_ofLp, triple_product_eq_det]

theorem norm_euclidCross_sq (u v : EuclideanSpace ℝ (Fin 3)) :
    ‖euclidCross u v‖ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫_ℝ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_euclid_eq_dotProduct, euclidCross_ofLp,
    cross_dot_cross, dotProduct_comm v.ofLp u.ofLp,
    ← inner_euclid_eq_dotProduct, ← inner_euclid_eq_dotProduct,
    ← inner_euclid_eq_dotProduct, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  ring

theorem euclidCross_cross_right (u v w : EuclideanSpace ℝ (Fin 3)) :
    euclidCross u (euclidCross v w) = ⟪u, w⟫_ℝ • v - ⟪u, v⟫_ℝ • w := by
  ext i
  rw [euclidCross_apply, euclidCross_ofLp, cross_cross_eq_smul_sub_smul',
    dotProduct_comm v.ofLp u.ofLp,
    ← inner_euclid_eq_dotProduct, ← inner_euclid_eq_dotProduct]
  rfl

theorem euclidCross_cross_left (u v w : EuclideanSpace ℝ (Fin 3)) :
    euclidCross (euclidCross u v) w = ⟪u, w⟫_ℝ • v - ⟪v, w⟫_ℝ • u := by
  ext i
  rw [euclidCross_apply, euclidCross_ofLp, cross_cross_eq_smul_sub_smul,
    ← inner_euclid_eq_dotProduct, ← inner_euclid_eq_dotProduct]
  rfl

theorem norm_euclidCross_of_orthonormal {u v : EuclideanSpace ℝ (Fin 3)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℝ = 0) :
    ‖euclidCross u v‖ = 1 := by
  have hsq : ‖euclidCross u v‖ ^ 2 = 1 := by
    rw [norm_euclidCross_sq, hu, hv, huv]
    ring
  nlinarith [norm_nonneg (euclidCross u v)]

/-- Convert a matrix `M ∈ SO(3)` to a linear isometry equivalence of `EuclideanSpace ℝ (Fin 3)`. -/
def so3ToLinearIsometryEquiv (M : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toLinearMap := M.1.toEuclideanLin
  invFun := M.1ᵀ.toEuclideanLin
  left_inv x := by
    have hmul : M.1ᵀ * M.1 = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp M.2.1
    change M.1ᵀ.toEuclideanLin (M.1.toEuclideanLin x) = x
    rw [Matrix.toLpLin_apply, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec_mulVec, hmul,
      Matrix.one_mulVec, WithLp.toLp_ofLp]
  right_inv x := by
    have hmul : M.1 * M.1ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp M.2.1
    change M.1.toEuclideanLin (M.1ᵀ.toEuclideanLin x) = x
    rw [Matrix.toLpLin_apply, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec_mulVec, hmul,
      Matrix.one_mulVec, WithLp.toLp_ofLp]
  norm_map' x := by
    have hmul : M.1ᵀ * M.1 = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp M.2.1
    change ‖M.1.toEuclideanLin x‖ = ‖x‖
    have hsq : ‖M.1.toEuclideanLin x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
      rw [inner_euclid_eq_dotProduct, inner_euclid_eq_dotProduct]
      rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp]
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hmul,
        Matrix.one_mulVec]
    nlinarith [norm_nonneg (M.1.toEuclideanLin x), norm_nonneg x]

@[simp]
theorem so3ToLinearIsometryEquiv_apply (M : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    so3ToLinearIsometryEquiv M x = M.1.toEuclideanLin x := by
  rw [so3ToLinearIsometryEquiv]
  rfl

@[simp]
theorem so3ToLinearIsometryEquiv_symm_apply (M : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    (so3ToLinearIsometryEquiv M).symm x = M.1ᵀ.toEuclideanLin x := by
  rw [so3ToLinearIsometryEquiv]
  rfl

/-- Every `SO(3)` rotation preserves Lebesgue volume on `EuclideanSpace ℝ (Fin 3)`. -/
theorem so3_measurePreserving (M : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    MeasurePreserving (so3ToLinearIsometryEquiv M) volume volume :=
  (so3ToLinearIsometryEquiv M).measurePreserving

/-- A right-handed orthonormal basis `{xAxis, yAxis, zAxis}` of `EuclideanSpace ℝ (Fin 3)`. -/
@[ext]
structure RightHandedFrame where
  /-- First orthonormal basis vector (`x`-axis). -/
  xAxis : EuclideanSpace ℝ (Fin 3)
  /-- Second orthonormal basis vector (`y`-axis). -/
  yAxis : EuclideanSpace ℝ (Fin 3)
  /-- Third orthonormal basis vector (`z`-axis, aligned with the surface normal). -/
  zAxis : EuclideanSpace ℝ (Fin 3)
  /-- Unit norm of `xAxis`. -/
  norm_x : ‖xAxis‖ = 1
  /-- Unit norm of `yAxis`. -/
  norm_y : ‖yAxis‖ = 1
  /-- Unit norm of `zAxis`. -/
  norm_z : ‖zAxis‖ = 1
  /-- Orthogonality of `xAxis` and `yAxis`. -/
  inner_xy : ⟪xAxis, yAxis⟫_ℝ = 0
  /-- Orthogonality of `xAxis` and `zAxis`. -/
  inner_xz : ⟪xAxis, zAxis⟫_ℝ = 0
  /-- Orthogonality of `yAxis` and `zAxis`. -/
  inner_yz : ⟪yAxis, zAxis⟫_ℝ = 0
  /-- Right-handed orientation `xAxis × yAxis = zAxis`. -/
  right_handed : euclidCross xAxis yAxis = zAxis

/-- Cyclic cross-product relation `yAxis = zAxis × xAxis`. -/
theorem RightHandedFrame.y_eq_z_cross_x (F : RightHandedFrame) :
    F.yAxis = euclidCross F.zAxis F.xAxis := by
  have hxy : ⟪F.yAxis, F.xAxis⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact F.inner_xy
  rw [← F.right_handed, euclidCross_cross_left, hxy, zero_smul, sub_zero,
    real_inner_self_eq_norm_sq, F.norm_x, one_pow, one_smul]

/-- Cyclic cross-product relation `xAxis = yAxis × zAxis`. -/
theorem RightHandedFrame.x_eq_y_cross_z (F : RightHandedFrame) :
    F.xAxis = euclidCross F.yAxis F.zAxis := by
  have hxy : ⟪F.yAxis, F.xAxis⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact F.inner_xy
  rw [← F.right_handed, euclidCross_cross_right, hxy, zero_smul, sub_zero]
  have h1 : ⟪F.yAxis, F.yAxis⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, F.norm_y, one_pow]
  rw [h1, one_smul]

/-- Row matrix of a `RightHandedFrame`, mapping standard coordinates to frame coordinates. -/
def RightHandedFrame.toMatrix (F : RightHandedFrame) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![F.xAxis.ofLp, F.yAxis.ofLp, F.zAxis.ofLp]

private lemma RightHandedFrame.toMatrix_mul_transpose_entry (F : RightHandedFrame) (i j : Fin 3) :
    (F.toMatrix * F.toMatrixᵀ) i j = if i = j then 1 else 0 := by
  change F.toMatrix i ⬝ᵥ F.toMatrix j = if i = j then 1 else 0
  fin_cases i <;> fin_cases j <;> dsimp [RightHandedFrame.toMatrix] <;>
    rw [← inner_euclid_eq_dotProduct]
  · simp [F.norm_x]
  · simp [F.inner_xy]
  · simp [F.inner_xz]
  · simp [real_inner_comm, F.inner_xy]
  · simp [F.norm_y]
  · simp [F.inner_yz]
  · simp [real_inner_comm, F.inner_xz]
  · simp [real_inner_comm, F.inner_yz]
  · simp [F.norm_z]

/-- The row matrix of a right-handed orthonormal frame belongs to `SO(3)`. -/
theorem RightHandedFrame.toMatrix_mem_SO3 (F : RightHandedFrame) :
    F.toMatrix ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  refine ⟨?_, ?_⟩
  · ext i j
    rw [F.toMatrix_mul_transpose_entry, Matrix.one_apply]
  · rw [RightHandedFrame.toMatrix, ← triple_product_euclid_eq_det, ← F.x_eq_y_cross_z,
      real_inner_self_eq_norm_sq, F.norm_x, one_pow]

/-- The `SO(3)` element induced by `F : RightHandedFrame`. -/
def RightHandedFrame.toSO3 (F : RightHandedFrame) :
    Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  ⟨F.toMatrix, F.toMatrix_mem_SO3⟩

/-- Linear isometry equivalence transforming standard global vectors into frame `F`. -/
def RightHandedFrame.toLinearIsometryEquiv (F : RightHandedFrame) :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  so3ToLinearIsometryEquiv F.toSO3

theorem RightHandedFrame.toMatrix_def (F : RightHandedFrame) :
    F.toMatrix = ![F.xAxis.ofLp, F.yAxis.ofLp, F.zAxis.ofLp] := by
  rw [RightHandedFrame.toMatrix]

theorem RightHandedFrame.toSO3_coe (F : RightHandedFrame) :
    (F.toSO3 : Matrix (Fin 3) (Fin 3) ℝ) = F.toMatrix := by
  rw [RightHandedFrame.toSO3]

theorem RightHandedFrame.toLinearIsometryEquiv_def (F : RightHandedFrame) :
    F.toLinearIsometryEquiv = so3ToLinearIsometryEquiv F.toSO3 := by
  rw [RightHandedFrame.toLinearIsometryEquiv]

private lemma RightHandedFrame.toLinearIsometryEquiv_apply_coord (F : RightHandedFrame)
    (v : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    F.toLinearIsometryEquiv v i = F.toMatrix i ⬝ᵥ v.ofLp := by
  rw [RightHandedFrame.toLinearIsometryEquiv, so3ToLinearIsometryEquiv_apply]
  rw [show F.toSO3.1 = F.toMatrix from rfl]
  rw [Matrix.toLpLin_apply]
  rfl

theorem RightHandedFrame.toLinearIsometryEquiv_apply_zero (F : RightHandedFrame)
    (v : EuclideanSpace ℝ (Fin 3)) :
    F.toLinearIsometryEquiv v 0 = ⟪F.xAxis, v⟫_ℝ := by
  rw [F.toLinearIsometryEquiv_apply_coord, inner_euclid_eq_dotProduct]
  rfl

theorem RightHandedFrame.toLinearIsometryEquiv_apply_one (F : RightHandedFrame)
    (v : EuclideanSpace ℝ (Fin 3)) :
    F.toLinearIsometryEquiv v 1 = ⟪F.yAxis, v⟫_ℝ := by
  rw [F.toLinearIsometryEquiv_apply_coord, inner_euclid_eq_dotProduct]
  rfl

theorem RightHandedFrame.toLinearIsometryEquiv_apply_two (F : RightHandedFrame)
    (v : EuclideanSpace ℝ (Fin 3)) :
    F.toLinearIsometryEquiv v 2 = ⟪F.zAxis, v⟫_ℝ := by
  rw [F.toLinearIsometryEquiv_apply_coord, inner_euclid_eq_dotProduct]
  rfl

@[simp]
theorem RightHandedFrame.toLinearIsometryEquiv_xAxis (F : RightHandedFrame) :
    F.toLinearIsometryEquiv F.xAxis = stdE0 := by
  ext i
  rw [F.toLinearIsometryEquiv_apply_coord, stdE0_apply]
  fin_cases i
  · simp [RightHandedFrame.toMatrix, ← inner_euclid_eq_dotProduct, F.norm_x]
  · simp [RightHandedFrame.toMatrix, ← inner_euclid_eq_dotProduct, real_inner_comm, F.inner_xy]
  · simp [RightHandedFrame.toMatrix, ← inner_euclid_eq_dotProduct, real_inner_comm, F.inner_xz]

@[simp]
theorem RightHandedFrame.toLinearIsometryEquiv_yAxis (F : RightHandedFrame) :
    F.toLinearIsometryEquiv F.yAxis = stdE1 := by
  ext i
  rw [F.toLinearIsometryEquiv_apply_coord, stdE1_apply]
  fin_cases i
  · simp [RightHandedFrame.toMatrix, ← inner_euclid_eq_dotProduct, F.inner_xy]
  · simp [RightHandedFrame.toMatrix, ← inner_euclid_eq_dotProduct, F.norm_y]
  · simp [RightHandedFrame.toMatrix, ← inner_euclid_eq_dotProduct, real_inner_comm, F.inner_yz]

@[simp]
theorem RightHandedFrame.toLinearIsometryEquiv_zAxis (F : RightHandedFrame) :
    F.toLinearIsometryEquiv F.zAxis = stdE2 := by
  ext i
  rw [F.toLinearIsometryEquiv_apply_coord, stdE2_apply]
  fin_cases i
  · simp [RightHandedFrame.toMatrix, ← inner_euclid_eq_dotProduct, F.inner_xz]
  · simp [RightHandedFrame.toMatrix, ← inner_euclid_eq_dotProduct, F.inner_yz]
  · simp [RightHandedFrame.toMatrix, ← inner_euclid_eq_dotProduct, F.norm_z]

theorem RightHandedFrame.measurePreserving_toLinearIsometryEquiv (F : RightHandedFrame) :
    MeasurePreserving F.toLinearIsometryEquiv volume volume :=
  so3_measurePreserving F.toSO3

/-! ### Global reference frame (`def:global_frame`) -/

/-- Space-time surface-averaged normal ratio predicate for `def:global_frame`. -/
def HasGlobalNormalAvg (num : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) (den : ℝ → ℝ → ℝ)
    (nG : EuclideanSpace ℝ (Fin 3)) : Prop :=
  Tendsto (fun p : ℝ × ℝ ↦ (den p.1 p.2)⁻¹ • num p.1 p.2) (atTop ×ˢ atTop) (nhds nG)

theorem HasGlobalNormalAvg_def (num : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) (den : ℝ → ℝ → ℝ)
    (nG : EuclideanSpace ℝ (Fin 3)) :
    HasGlobalNormalAvg num den nG =
      Tendsto (fun p : ℝ × ℝ ↦ (den p.1 p.2)⁻¹ • num p.1 p.2) (atTop ×ˢ atTop) (nhds nG) := by
  rw [HasGlobalNormalAvg]

/-- Time-averaged incident velocity predicate for `def:global_frame`. -/
def HasTimeAvgVelocity (v_i : ℝ → EuclideanSpace ℝ (Fin 3))
    (vbar : EuclideanSpace ℝ (Fin 3)) : Prop :=
  Tendsto (fun T : ℝ ↦ T⁻¹ • ∫ t in (0 : ℝ)..T, v_i t) atTop (nhds vbar)

/-- Fallback reference vector `e` of `def:global_frame`. -/
def globalRefVec (zG : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  if euclidCross zG stdE0 ≠ 0 then stdE0 else stdE1

theorem globalRefVec_cross_ne_zero {zG : EuclideanSpace ℝ (Fin 3)} (hz : zG ≠ 0) :
    euclidCross zG (globalRefVec zG) ≠ 0 := by
  unfold globalRefVec
  split_ifs with h
  · exact h
  · intro h1
    have h0' : euclidCross zG stdE0 = 0 := not_not.mp h
    have hz0 : zG 0 = 0 := by
      have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h1
      simpa [euclidCross_apply, cross_apply] using hc
    have hz1 : zG 1 = 0 := by
      have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h0'
      simpa [euclidCross_apply, cross_apply] using hc
    have hz2 : zG 2 = 0 := by
      have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h1
      simpa [euclidCross_apply, cross_apply] using hc
    apply hz
    ext i
    fin_cases i <;> simp [hz0, hz1, hz2]

private noncomputable def perpNormalized (w z : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  let p := w - ⟪w, z⟫_ℝ • z
  ‖p‖⁻¹ • p

private theorem perpNormalized_norm {w z : EuclideanSpace ℝ (Fin 3)}
    (hcross : euclidCross w z ≠ 0) :
    ‖perpNormalized w z‖ = 1 := by
  dsimp only [perpNormalized]
  have hp : w - ⟪w, z⟫_ℝ • z ≠ 0 := by
    intro hzero
    have hw : w = ⟪w, z⟫_ℝ • z := sub_eq_zero.mp hzero
    apply hcross
    ext i
    rw [hw]
    simp [euclidCross_apply, mul_comm]
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hp)]

private theorem perpNormalized_inner {w z : EuclideanSpace ℝ (Fin 3)} (hz : ‖z‖ = 1) :
    ⟪perpNormalized w z, z⟫_ℝ = 0 := by
  dsimp only [perpNormalized]
  rw [inner_smul_left, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, hz]
  simp

/-- Global frame `x_G` axis of `def:global_frame`. -/
def globalFrameX (vbar zG : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  if euclidCross vbar zG ≠ 0 then perpNormalized vbar zG
  else perpNormalized (globalRefVec zG) zG

/-- Global frame `y_G = z_G × x_G` axis of `def:global_frame`. -/
def globalFrameY (vbar zG : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  euclidCross zG (globalFrameX vbar zG)

theorem globalFrameX_norm {vbar zG : EuclideanSpace ℝ (Fin 3)} (hz : ‖zG‖ = 1) :
    ‖globalFrameX vbar zG‖ = 1 := by
  unfold globalFrameX
  split_ifs with h
  · exact perpNormalized_norm h
  · have hne : zG ≠ 0 := fun h0 ↦ by simp [h0] at hz
    have hcr : euclidCross (globalRefVec zG) zG ≠ 0 := by
      rw [← euclidCross_anticomm, neg_ne_zero]
      exact globalRefVec_cross_ne_zero hne
    exact perpNormalized_norm hcr

theorem globalFrameX_inner_z {vbar zG : EuclideanSpace ℝ (Fin 3)} (hz : ‖zG‖ = 1) :
    ⟪globalFrameX vbar zG, zG⟫_ℝ = 0 := by
  unfold globalFrameX
  split_ifs
  · exact perpNormalized_inner hz
  · exact perpNormalized_inner hz

/-- Global right-handed orthonormal frame `{x_G, y_G, z_G}` of `def:global_frame`. -/
def globalFrame (vbar zG : EuclideanSpace ℝ (Fin 3)) (hz : ‖zG‖ = 1) :
    RightHandedFrame where
  xAxis := globalFrameX vbar zG
  yAxis := globalFrameY vbar zG
  zAxis := zG
  norm_x := globalFrameX_norm hz
  norm_y := by
    rw [globalFrameY]
    exact norm_euclidCross_of_orthonormal hz (globalFrameX_norm hz)
      (by rw [real_inner_comm]; exact globalFrameX_inner_z hz)
  norm_z := hz
  inner_xy := by
    rw [globalFrameY]
    exact inner_euclidCross_right zG (globalFrameX vbar zG)
  inner_xz := globalFrameX_inner_z hz
  inner_yz := by
    rw [globalFrameY]
    exact euclidCross_inner_left zG (globalFrameX vbar zG)
  right_handed := by
    rw [globalFrameY, euclidCross_cross_right, globalFrameX_inner_z hz, zero_smul, sub_zero,
      real_inner_self_eq_norm_sq, globalFrameX_norm hz, one_pow, one_smul]

/-! ### Local reference frame and `SO(3)` rotation (`def:local_frame`) -/

/-- Local normal parameterized by spherical angles `(θ₁, θ₂)` (`def:local_frame`). -/
def sphericalNormal (θ₁ θ₂ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2
    ![Real.sin θ₁ * Real.cos θ₂, Real.sin θ₁ * Real.sin θ₂, Real.cos θ₁]

@[simp]
theorem sphericalNormal_apply (θ₁ θ₂ : ℝ) :
    (sphericalNormal θ₁ θ₂).ofLp =
      ![Real.sin θ₁ * Real.cos θ₂, Real.sin θ₁ * Real.sin θ₂, Real.cos θ₁] := by
  rw [sphericalNormal, WithLp.ofLp_toLp]

theorem norm_sphericalNormal (θ₁ θ₂ : ℝ) : ‖sphericalNormal θ₁ θ₂‖ = 1 := by
  have hsq : ‖sphericalNormal θ₁ θ₂‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_euclid_eq_dotProduct, sphericalNormal_apply]
    simp only [Matrix.vec3_dotProduct, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two]
    calc
      (Real.sin θ₁ * Real.cos θ₂) * (Real.sin θ₁ * Real.cos θ₂) +
          (Real.sin θ₁ * Real.sin θ₂) * (Real.sin θ₁ * Real.sin θ₂) +
          Real.cos θ₁ * Real.cos θ₁
        = Real.sin θ₁ ^ 2 * (Real.cos θ₂ ^ 2 + Real.sin θ₂ ^ 2) + Real.cos θ₁ ^ 2 := by ring
      _ = Real.sin θ₁ ^ 2 * 1 + Real.cos θ₁ ^ 2 := by rw [Real.cos_sq_add_sin_sq]
      _ = 1 := by rw [mul_one, Real.sin_sq_add_cos_sq]
  nlinarith [norm_nonneg (sphericalNormal θ₁ θ₂)]

/-- Elementary rotation matrix `T_z(θ)` around the `z`-axis (`pp2:eq:global_local_vector_trans`). -/
def rotZ (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => Real.cos θ
    | 0, 1 => Real.sin θ
    | 0, 2 => 0
    | 1, 0 => -Real.sin θ
    | 1, 1 => Real.cos θ
    | 1, 2 => 0
    | 2, 0 => 0
    | 2, 1 => 0
    | 2, 2 => 1

/-- Elementary rotation matrix `T_y(θ)` around the `y`-axis (`pp2:eq:global_local_vector_trans`). -/
def rotY (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => Real.cos θ
    | 0, 1 => 0
    | 0, 2 => -Real.sin θ
    | 1, 0 => 0
    | 1, 1 => 1
    | 1, 2 => 0
    | 2, 0 => Real.sin θ
    | 2, 1 => 0
    | 2, 2 => Real.cos θ

theorem rotZ_mem_SO3 (θ : ℝ) : rotZ θ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rotZ, Matrix.mul_apply, Fin.sum_univ_three]
    · nlinarith [Real.cos_sq_add_sin_sq θ]
    · ring
    · ring
    · nlinarith [Real.sin_sq_add_cos_sq θ]
  · rw [rotZ, Matrix.det_fin_three]
    simp
    nlinarith [Real.sin_sq_add_cos_sq θ]

theorem rotY_mem_SO3 (θ : ℝ) : rotY θ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rotY, Matrix.mul_apply, Fin.sum_univ_three]
    · nlinarith [Real.cos_sq_add_sin_sq θ]
    · ring
    · ring
    · nlinarith [Real.sin_sq_add_cos_sq θ]
  · rw [rotY, Matrix.det_fin_three]
    simp
    nlinarith [Real.sin_sq_add_cos_sq θ]

/-- Global-to-local rotation matrix `T_y(θ₁) T_z(θ₂)` (`pp2:eq:global_local_vector_trans`). -/
def localTransformMatrix (θ₁ θ₂ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  rotY θ₁ * rotZ θ₂

theorem localTransformMatrix_mem_SO3 (θ₁ θ₂ : ℝ) :
    localTransformMatrix θ₁ θ₂ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  Submonoid.mul_mem _ (rotY_mem_SO3 θ₁) (rotZ_mem_SO3 θ₂)

/-- `SO(3)` rotation element `T_y(θ₁) T_z(θ₂)`. -/
def localTransformSO3 (θ₁ θ₂ : ℝ) : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  ⟨localTransformMatrix θ₁ θ₂, localTransformMatrix_mem_SO3 θ₁ θ₂⟩

/-- Global-to-local `LinearIsometryEquiv` induced by `T_y(θ₁) T_z(θ₂)`. -/
def localFrameIso (θ₁ θ₂ : ℝ) :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  so3ToLinearIsometryEquiv (localTransformSO3 θ₁ θ₂)

theorem localFrameIso_measurePreserving (θ₁ θ₂ : ℝ) :
    MeasurePreserving (localFrameIso θ₁ θ₂) volume volume :=
  so3_measurePreserving (localTransformSO3 θ₁ θ₂)

theorem localFrameIso_sphericalNormal (θ₁ θ₂ : ℝ) :
    localFrameIso θ₁ θ₂ (sphericalNormal θ₁ θ₂) = stdE2 := by
  ext i
  simp only [localFrameIso, localTransformSO3, localTransformMatrix, so3ToLinearIsometryEquiv_apply,
    Matrix.toLpLin_apply, WithLp.ofLp_toLp, sphericalNormal_apply, rotY, rotZ, stdE2_apply]
  fin_cases i
  · simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    linear_combination (Real.cos θ₁ * Real.sin θ₁) * (Real.cos_sq_add_sin_sq θ₂)
  · simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring
  · simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    linear_combination
      (Real.sin θ₁ ^ 2) * (Real.cos_sq_add_sin_sq θ₂) + Real.sin_sq_add_cos_sq θ₁

/-- Literal `x_L` formula from `def:local_frame` (pointing toward `z_G`). -/
def localFrameXRaw (nL : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  if euclidCross nL stdE2 ≠ 0 then perpNormalized stdE2 nL else stdE0

theorem localFrameXRaw_def (nL : EuclideanSpace ℝ (Fin 3)) :
    localFrameXRaw nL = if euclidCross nL stdE2 ≠ 0 then
      ‖stdE2 - ⟪stdE2, nL⟫_ℝ • nL‖⁻¹ • (stdE2 - ⟪stdE2, nL⟫_ℝ • nL) else stdE0 := by
  rw [localFrameXRaw]; rfl

/-- Literal `y_L = x_L × z_L` formula from `def:local_frame` (left-handed with `localFrameXRaw`). -/
def localFrameYRaw (nL : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  euclidCross (localFrameXRaw nL) nL

theorem localFrameYRaw_def (nL : EuclideanSpace ℝ (Fin 3)) :
    localFrameYRaw nL = euclidCross (localFrameXRaw nL) nL := by
  rw [localFrameYRaw]

/-- Repaired right-handed local `x_L` axis matching the first row of `T_y(θ₁) T_z(θ₂)`. -/
def localFrameX (nL : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  if euclidCross nL stdE2 ≠ 0 then -(perpNormalized stdE2 nL) else stdE0

theorem localFrameX_def (nL : EuclideanSpace ℝ (Fin 3)) :
    localFrameX nL = if euclidCross nL stdE2 ≠ 0 then
      -(‖stdE2 - ⟪stdE2, nL⟫_ℝ • nL‖⁻¹ • (stdE2 - ⟪stdE2, nL⟫_ℝ • nL)) else stdE0 := by
  rw [localFrameX]; rfl

/--
Repaired right-handed local `y_L = z_L × x_L` axis matching the second row of `T_y(θ₁) T_z(θ₂)`.
-/
def localFrameY (nL : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  euclidCross nL (localFrameX nL)

theorem localFrameY_def (nL : EuclideanSpace ℝ (Fin 3)) :
    localFrameY nL = euclidCross nL (localFrameX nL) := by
  rw [localFrameY]

theorem localFrameX_norm (nL : KineticTransport.UnitSphere 3) :
    ‖localFrameX nL.1‖ = 1 := by
  unfold localFrameX
  split_ifs with h
  · rw [norm_neg]
    exact perpNormalized_norm (by rw [← euclidCross_anticomm, neg_ne_zero]; exact h)
  · exact norm_stdE0

theorem localFrameX_inner_self (nL : KineticTransport.UnitSphere 3) :
    ⟪localFrameX nL.1, nL.1⟫_ℝ = 0 := by
  have hn : ‖nL.1‖ = 1 := mem_sphere_zero_iff_norm.mp nL.2
  unfold localFrameX
  split_ifs with h
  · rw [inner_neg_left, perpNormalized_inner hn, neg_zero]
  · have hzero : euclidCross nL.1 stdE2 = 0 := not_not.mp h
    have h0 : nL.1 0 = 0 := by
      have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hzero
      simpa [euclidCross_apply, cross_apply, stdE2_apply] using hc
    rw [inner_euclid_eq_dotProduct]
    simp [Matrix.vec3_dotProduct, stdE0_apply, h0]

/-- Repaired right-handed local frame `{x_L, y_L, n_L}` for an arbitrary unit normal `n_L`. -/
def localFrameOfUnitNormal (nL : KineticTransport.UnitSphere 3) : RightHandedFrame where
  xAxis := localFrameX nL.1
  yAxis := localFrameY nL.1
  zAxis := nL.1
  norm_x := localFrameX_norm nL
  norm_y := by
    have hn : ‖nL.1‖ = 1 := mem_sphere_zero_iff_norm.mp nL.2
    rw [localFrameY]
    exact norm_euclidCross_of_orthonormal hn (localFrameX_norm nL)
      (by rw [real_inner_comm]; exact localFrameX_inner_self nL)
  norm_z := mem_sphere_zero_iff_norm.mp nL.2
  inner_xy := by
    rw [localFrameY]
    exact inner_euclidCross_right nL.1 (localFrameX nL.1)
  inner_xz := localFrameX_inner_self nL
  inner_yz := by
    rw [localFrameY]
    exact euclidCross_inner_left nL.1 (localFrameX nL.1)
  right_handed := by
    rw [localFrameY, euclidCross_cross_right, localFrameX_inner_self nL, zero_smul, sub_zero,
      real_inner_self_eq_norm_sq, localFrameX_norm nL, one_pow, one_smul]

@[simp]
theorem localFrameOfUnitNormal_xAxis (nL : KineticTransport.UnitSphere 3) :
    (localFrameOfUnitNormal nL).xAxis = localFrameX nL.1 := by
  rw [localFrameOfUnitNormal]

@[simp]
theorem localFrameOfUnitNormal_yAxis (nL : KineticTransport.UnitSphere 3) :
    (localFrameOfUnitNormal nL).yAxis = localFrameY nL.1 := by
  rw [localFrameOfUnitNormal]

@[simp]
theorem localFrameOfUnitNormal_zAxis (nL : KineticTransport.UnitSphere 3) :
    (localFrameOfUnitNormal nL).zAxis = nL.1 := by
  rw [localFrameOfUnitNormal]

theorem localFrameOfUnitNormal_toMatrix (nL : KineticTransport.UnitSphere 3) :
    (localFrameOfUnitNormal nL).toMatrix =
      ![(localFrameX nL.1).ofLp, (localFrameY nL.1).ofLp, nL.1.ofLp] := by
  rw [RightHandedFrame.toMatrix_def, localFrameOfUnitNormal_xAxis,
    localFrameOfUnitNormal_yAxis, localFrameOfUnitNormal_zAxis]

/-- Canonical `SO(3)` global-to-local linear isometry equivalence for any unit normal `n_L ∈ S²`. -/
def localFrameIsoOfNormal (nL : KineticTransport.UnitSphere 3) :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (localFrameOfUnitNormal nL).toLinearIsometryEquiv

theorem localFrameIsoOfNormal_def (nL : KineticTransport.UnitSphere 3) :
    localFrameIsoOfNormal nL = (localFrameOfUnitNormal nL).toLinearIsometryEquiv := by
  rw [localFrameIsoOfNormal]

@[simp]
theorem localFrameIsoOfNormal_apply_zero (nL : KineticTransport.UnitSphere 3)
    (v : EuclideanSpace ℝ (Fin 3)) :
    localFrameIsoOfNormal nL v 0 = ⟪localFrameX nL.1, v⟫_ℝ := by
  rw [localFrameIsoOfNormal_def, RightHandedFrame.toLinearIsometryEquiv_apply_zero,
    localFrameOfUnitNormal_xAxis]

@[simp]
theorem localFrameIsoOfNormal_apply_one (nL : KineticTransport.UnitSphere 3)
    (v : EuclideanSpace ℝ (Fin 3)) :
    localFrameIsoOfNormal nL v 1 = ⟪localFrameY nL.1, v⟫_ℝ := by
  rw [localFrameIsoOfNormal_def, RightHandedFrame.toLinearIsometryEquiv_apply_one,
    localFrameOfUnitNormal_yAxis]

@[simp]
theorem localFrameIsoOfNormal_apply_two (nL : KineticTransport.UnitSphere 3)
    (v : EuclideanSpace ℝ (Fin 3)) :
    localFrameIsoOfNormal nL v 2 = ⟪nL.1, v⟫_ℝ := by
  rw [localFrameIsoOfNormal_def, RightHandedFrame.toLinearIsometryEquiv_apply_two,
    localFrameOfUnitNormal_zAxis]

@[simp]
theorem localFrameIsoOfNormal_apply_self (nL : KineticTransport.UnitSphere 3) :
    localFrameIsoOfNormal nL nL.1 = stdE2 :=
  (localFrameOfUnitNormal nL).toLinearIsometryEquiv_zAxis

theorem localFrameIsoOfNormal_measurePreserving (nL : KineticTransport.UnitSphere 3) :
    MeasurePreserving (localFrameIsoOfNormal nL) volume volume :=
  (localFrameOfUnitNormal nL).measurePreserving_toLinearIsometryEquiv

/-- In `(0, π/2)`, the repaired local frame matrix equals `T_y(θ₁) T_z(θ₂)`. -/
theorem localFrame_toMatrix_eq_localTransformMatrix {θ₁ θ₂ : ℝ}
    (h1 : 0 < θ₁) (h2 : θ₁ < Real.pi / 2) :
    let nL : KineticTransport.UnitSphere 3 :=
      ⟨sphericalNormal θ₁ θ₂, mem_sphere_zero_iff_norm.mpr (norm_sphericalNormal θ₁ θ₂)⟩
    (localFrameOfUnitNormal nL).toMatrix = localTransformMatrix θ₁ θ₂ := by
  intro nL
  have hs : 0 < Real.sin θ₁ := Real.sin_pos_of_pos_of_lt_pi h1 (by linarith [Real.pi_pos])
  have hcross : euclidCross nL.1 stdE2 ≠ 0 := by
    intro hz
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hz
    have h1' := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hz
    simp only [euclidCross_apply, nL, sphericalNormal_apply, stdE2_apply, cross_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, PiLp.zero_apply] at h0 h1'
    have hsin : Real.sin θ₁ * Real.sin θ₂ = 0 := by simpa using h0
    have hcos : Real.sin θ₁ * Real.cos θ₂ = 0 := by
      have h' : -(Real.sin θ₁ * Real.cos θ₂) = 0 := by simpa using h1'
      linarith
    have hs2 : Real.sin θ₂ = 0 := (mul_eq_zero.mp hsin).resolve_left hs.ne'
    have hc2 : Real.cos θ₂ = 0 := (mul_eq_zero.mp hcos).resolve_left hs.ne'
    have hsc := Real.sin_sq_add_cos_sq θ₂
    rw [hs2, hc2] at hsc
    norm_num at hsc
  have hinner_p : ⟪stdE2, nL.1⟫_ℝ = Real.cos θ₁ := by
    rw [stdE2, EuclideanSpace.inner_single_left]
    simp [nL, sphericalNormal_apply]
  have hnorm_p : ‖stdE2 - ⟪stdE2, nL.1⟫_ℝ • nL.1‖ = Real.sin θ₁ := by
    have hsq : ‖stdE2 - Real.cos θ₁ • nL.1‖ ^ 2 = Real.sin θ₁ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
        inner_sub_right, inner_smul_left, inner_smul_right, inner_smul_left,
        inner_smul_right, real_inner_self_eq_norm_sq, norm_stdE2, real_inner_self_eq_norm_sq,
        norm_sphericalNormal]
      rw [show ⟪nL.1, stdE2⟫_ℝ = Real.cos θ₁ by rw [real_inner_comm]; exact hinner_p, hinner_p]
      simp only [conj_trivial]
      nlinarith [Real.sin_sq_add_cos_sq θ₁]
    rw [hinner_p]
    nlinarith [norm_nonneg (stdE2 - Real.cos θ₁ • nL.1), hs]
  have hx_eq : localFrameX nL.1 = -(perpNormalized stdE2 nL.1) := by
    simp [localFrameX, hcross]
  have hx0 : localFrameX nL.1 0 = Real.cos θ₁ * Real.cos θ₂ := by
    rw [hx_eq]
    dsimp only [perpNormalized]
    rw [PiLp.neg_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.smul_apply, hnorm_p, hinner_p]
    simp [nL, sphericalNormal_apply, stdE2_apply]
    field_simp [hs.ne']
  have hx1 : localFrameX nL.1 1 = Real.cos θ₁ * Real.sin θ₂ := by
    rw [hx_eq]
    dsimp only [perpNormalized]
    rw [PiLp.neg_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.smul_apply, hnorm_p, hinner_p]
    simp [nL, sphericalNormal_apply, stdE2_apply]
    field_simp [hs.ne']
  have hx2 : localFrameX nL.1 2 = -Real.sin θ₁ := by
    rw [hx_eq]
    dsimp only [perpNormalized]
    rw [PiLp.neg_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.smul_apply, hnorm_p, hinner_p]
    simp [nL, sphericalNormal_apply, stdE2_apply]
    field_simp [hs.ne']
    nlinarith [Real.sin_sq_add_cos_sq θ₁]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [RightHandedFrame.toMatrix, localFrameOfUnitNormal, localTransformMatrix, rotY, rotZ,
      Matrix.mul_apply, Fin.sum_univ_three, localFrameY, cross_apply, hx0, hx1, hx2, nL,
      sphericalNormal_apply]
  · linear_combination (-Real.sin θ₂) * (Real.sin_sq_add_cos_sq θ₁)
  · linear_combination (Real.cos θ₂) * (Real.sin_sq_add_cos_sq θ₁)
  · ring

/-! ### Maxwell-Boltzmann equilibrium distribution (`def:MaxwellBoltzmann`) -/

/-- Three-dimensional Maxwell-Boltzmann velocity PDF (`def:MaxwellBoltzmann`). -/
def maxwellBoltzmann (T μ gasR : ℝ) (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (μ / (2 * Real.pi * gasR * T)) ^ ((3 : ℝ) / 2) * Real.exp (-(μ * ‖v‖ ^ 2) / (2 * gasR * T))

theorem maxwellBoltzmann_def (T μ gasR : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    maxwellBoltzmann T μ gasR v =
      (μ / (2 * Real.pi * gasR * T)) ^ ((3 : ℝ) / 2) *
        Real.exp (-(μ * ‖v‖ ^ 2) / (2 * gasR * T)) := by
  rw [maxwellBoltzmann]

theorem maxwellBoltzmann_nonneg {T μ gasR : ℝ} (hT : 0 ≤ T) (hμ : 0 ≤ μ) (hR : 0 ≤ gasR)
    (v : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ maxwellBoltzmann T μ gasR v := by
  rw [maxwellBoltzmann_def]
  positivity

theorem maxwellBoltzmann_pos {T μ gasR : ℝ} (hT : 0 < T) (hμ : 0 < μ) (hR : 0 < gasR)
    (v : EuclideanSpace ℝ (Fin 3)) :
    0 < maxwellBoltzmann T μ gasR v := by
  rw [maxwellBoltzmann_def]
  positivity

@[simp]
theorem maxwellBoltzmann_neg (T μ gasR : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    maxwellBoltzmann T μ gasR (-v) = maxwellBoltzmann T μ gasR v := by
  simp [maxwellBoltzmann_def]

@[simp]
theorem maxwellBoltzmann_map_isometry (T μ gasR : ℝ)
    (e : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (v : EuclideanSpace ℝ (Fin 3)) :
    maxwellBoltzmann T μ gasR (e v) = maxwellBoltzmann T μ gasR v := by
  simp [maxwellBoltzmann_def]

end

end Papers.arxiv_2605_31109

end
