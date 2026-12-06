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

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Cell-Centered Finite-Volume Formulation and Alpha-Damping Viscous Scheme

This module formalizes the second-order cell-centered finite-volume framework, alpha-damping
viscous face-gradient discretization, Sutherland viscosity averaging, and implicit defect-correction
solver linearization for unstructured mixed-element grids in Lean with standard Lean axioms.

## Main declarations

* Steady compressible Navier--Stokes PDE: `Papers.arxiv_2608_17664.spatialDiv`,
  `Papers.arxiv_2608_17664.steadyConservationPDE`, `spatialDiv_id`, `gradient_affine`,
  `steadyConservationPDE_const`, `steadyConservationPDE_pureDiffusion_affine`,
  `steadyConservationPDE_neg_vis`.
* Unstructured cell-centered mixed-element grid and FVM residual:
  `Papers.arxiv_2608_17664.MeshFace`, `Papers.arxiv_2608_17664.BoundaryFace`,
  `Papers.arxiv_2608_17664.CellCenteredGrid`, `Papers.arxiv_2608_17664.fvmCellResidual`,
  `sum_cellVolume_smul_fvmCellResidual`, `fvmCellResidual_constFlux_eq_zero_of_closed`.
* Linear reconstruction and alpha-damping face gradient:
  `Papers.arxiv_2608_17664.linearReconstruction`, `Papers.arxiv_2608_17664.solutionJumpAt`,
  `Papers.arxiv_2608_17664.faceCentroidJump`, `Papers.arxiv_2608_17664.edgeMidpointJump`,
  `Papers.arxiv_2608_17664.unreconstructedJump`, `Papers.arxiv_2608_17664.alphaDampingFaceGrad`,
  `Papers.arxiv_2608_17664.alphaDampingUnreconFaceGrad`, `defaultDampingCoeff`,
  `classicalDampingCoeff`, `linearReconstruction_affine`, `solutionJumpAt_affine_eq_zero`,
  `alphaDampingFaceGrad_affine_eq`, `alphaDampingUnreconFaceGrad_affine_eq`,
  `alphaDampingUnreconFaceGrad_not_affine_exact`.
* Viscosity averaging and implicit defect-correction solver:
  `Papers.arxiv_2608_17664.arithAvgTemp`, `Papers.arxiv_2608_17664.sutherlandViscosity`,
  `sutherlandViscosity_pos`, `Papers.arxiv_2608_17664.defectCorrectionStep`,
  `Papers.arxiv_2608_17664.DefectCorrectionLinearization`,
  `defectCorrectionStep_exists_of_isUnit`.

## Source correspondence

Corresponds to `arXiv:2608.17664` ("On Robust Alpha-Damping Viscous Scheme"):
* Section 2 (Second-Order Finite-Volume Solver): steady conservation PDE (Eq. (2.1),
  `main.tex:308`), cell-centered finite-volume residual (Eq. (2.2), `main.tex:314`), linear face
  reconstruction (`main.tex:320-324`), alpha-damping face gradient (Eq. (2.4), `main.tex:330-337`)
  with `α = 4/3`, Sutherland viscosity law with arithmetic temperature averaging (`main.tex:340`),
  implicit defect-correction linearization (Eqs. (2.5)--(2.6), `main.tex:346-353`), and the
  unreconstructed jump scheme.

## Formalization Notes

`steadyConservationPDE` adopts the `+ F_vis` sign of `main.tex` Eq. (2.1) (`main.tex:308`),
matching the discrete flux sum `Φ_inv + Φ_vis` in Eq. (2.2) (`main.tex:314`);
`steadyConservationPDE_neg_vis` records the equivalence to the `- F_vis` convention under negating
`F_vis`. Differentiability of the state `w` and total flux at `x` is required explicitly in
`steadyConservationPDE` so `fderiv` cannot vanish by totalization on non-differentiable data.
-/

public section

noncomputable section

open InnerProductSpace

open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2608_17664

/-! ### 1. Steady Compressible Navier--Stokes PDE -/

/-- Spatial divergence `div F(x) = ∑ i, ∂(F_i)/∂x_i(x)` of a vector field `F : ℝ^d → ℝ^d`. -/
def spatialDiv {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, fderiv ℝ (fun y ↦ F y i) x (EuclideanSpace.single i (1 : ℝ))

/-- Unfolding definition for `spatialDiv`. -/
theorem spatialDiv_def {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    spatialDiv F x = ∑ i : Fin d, fderiv ℝ (fun y ↦ F y i) x (EuclideanSpace.single i (1 : ℝ)) :=
  by rfl

/-- Simp normal form for `spatialDiv`. -/
@[simp, grind =]
theorem spatialDiv_apply {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    spatialDiv F x = ∑ i : Fin d, fderiv ℝ (fun y ↦ F y i) x (EuclideanSpace.single i (1 : ℝ)) :=
  by rfl

/-- Divergence of a constant vector field vanishes identically. -/
theorem spatialDiv_const {d : ℕ} (c x : EuclideanSpace ℝ (Fin d)) :
    spatialDiv (fun _ ↦ c) x = 0 := by
  simp [spatialDiv]

/-- Divergence is additive on componentwise differentiable vector fields. -/
theorem spatialDiv_add {d : ℕ}
    {F G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)}
    (hF : ∀ i : Fin d, DifferentiableAt ℝ (fun y ↦ F y i) x)
    (hG : ∀ i : Fin d, DifferentiableAt ℝ (fun y ↦ G y i) x) :
    spatialDiv (fun y ↦ F y + G y) x = spatialDiv F x + spatialDiv G x := by
  simp only [spatialDiv, PiLp.add_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hadd : HasFDerivAt (fun y ↦ F y i + G y i)
      (fderiv ℝ (fun y ↦ F y i) x + fderiv ℝ (fun y ↦ G y i) x) x :=
    (hF i).hasFDerivAt.add (hG i).hasFDerivAt
  rw [hadd.fderiv, add_apply]

/-- Divergence scales linearly on componentwise differentiable vector fields. -/
theorem spatialDiv_smul {d : ℕ} (a : ℝ)
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)}
    (hF : ∀ i : Fin d, DifferentiableAt ℝ (fun y ↦ F y i) x) :
    spatialDiv (fun y ↦ a • F y) x = a * spatialDiv F x := by
  simp only [spatialDiv, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsm : HasFDerivAt (fun y ↦ a * F y i) (a • fderiv ℝ (fun y ↦ F y i) x) x :=
    (hF i).hasFDerivAt.const_smul a
  rw [hsm.fderiv, smul_apply, smul_eq_mul]

private lemma hasFDerivAt_coord {d : ℕ} (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ y i)
      (toDual ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace.single i (1 : ℝ))) x := by
  have heq : (fun y : EuclideanSpace ℝ (Fin d) ↦ y i) =
      fun y ↦ toDual ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace.single i (1 : ℝ)) y := by
    ext y
    rw [toDual_apply_apply, ← EuclideanSpace.basisFun_apply (Fin d) ℝ,
      EuclideanSpace.basisFun_inner]
  rw [heq]
  exact ContinuousLinearMap.hasFDerivAt _

/-- Divergence of the identity vector field `x ↦ x` in `ℝ^d` equals the dimension `d`. -/
theorem spatialDiv_id {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : spatialDiv id x = (d : ℝ) := by
  have hid : ∀ i : Fin d,
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ y i) x (EuclideanSpace.single i (1 : ℝ)) =
        (1 : ℝ) := fun i ↦ by
    rw [(hasFDerivAt_coord i x).fderiv, toDual_apply_apply,
      ← EuclideanSpace.basisFun_apply (Fin d) ℝ, EuclideanSpace.basisFun_inner]
    simp
  simp [spatialDiv, hid]

/-- Gradient of an affine scalar field `x ↦ u₀ + ⟪v, x⟫` is everywhere equal to `v`. -/
theorem gradient_affine {d : ℕ} (u₀ : ℝ) (v x : EuclideanSpace ℝ (Fin d)) :
    gradient (fun y ↦ u₀ + ⟪v, y⟫) x = v := by
  have hf : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ u₀ + ⟪v, y⟫)
      (toDual ℝ (EuclideanSpace ℝ (Fin d)) v) x := by
    have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪v, y⟫)
        (toDual ℝ (EuclideanSpace ℝ (Fin d)) v) x := by
      have heq : (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪v, y⟫) =
          fun y ↦ toDual ℝ (EuclideanSpace ℝ (Fin d)) v y := by
        ext y; rw [toDual_apply_apply]
      rw [heq]
      exact ContinuousLinearMap.hasFDerivAt _
    exact hlin.const_add u₀
  simpa using hf.hasGradientAt.gradient

/-- Componentwise steady compressible conservation PDE `div [F_inv(w) + F_vis(w, ∇w)] = 0` at
spatial point `x`, with explicit differentiability guards on `w` and the total flux so `fderiv`
is not evaluated by totalization on non-differentiable data. -/
def steadyConservationPDE {d m : ℕ}
    (F_inv : (Fin m → ℝ) → Fin m → EuclideanSpace ℝ (Fin d))
    (F_vis : (Fin m → ℝ) → (Fin m → EuclideanSpace ℝ (Fin d)) →
      Fin m → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d) → (Fin m → ℝ))
    (x : EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ k : Fin m, DifferentiableAt ℝ (fun z ↦ w z k) x) ∧
  ∀ j : Fin m,
    DifferentiableAt ℝ (fun y ↦
      F_inv (w y) j + F_vis (w y) (fun k ↦ gradient (fun z ↦ w z k) y) j) x ∧
    spatialDiv (fun y ↦
      F_inv (w y) j + F_vis (w y) (fun k ↦ gradient (fun z ↦ w z k) y) j) x = 0

/-- Unfolding definition for `steadyConservationPDE`. -/
theorem steadyConservationPDE_def {d m : ℕ}
    (F_inv : (Fin m → ℝ) → Fin m → EuclideanSpace ℝ (Fin d))
    (F_vis : (Fin m → ℝ) → (Fin m → EuclideanSpace ℝ (Fin d)) →
      Fin m → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d) → (Fin m → ℝ)) (x : EuclideanSpace ℝ (Fin d)) :
    steadyConservationPDE F_inv F_vis w x ↔
      (∀ k : Fin m, DifferentiableAt ℝ (fun z ↦ w z k) x) ∧
      ∀ j : Fin m,
        DifferentiableAt ℝ (fun y ↦
          F_inv (w y) j + F_vis (w y) (fun k ↦ gradient (fun z ↦ w z k) y) j) x ∧
        spatialDiv (fun y ↦
          F_inv (w y) j + F_vis (w y) (fun k ↦ gradient (fun z ↦ w z k) y) j) x = 0 :=
  Iff.rfl

/-- Characterization of `steadyConservationPDE`. -/
theorem steadyConservationPDE_iff {d m : ℕ}
    (F_inv : (Fin m → ℝ) → Fin m → EuclideanSpace ℝ (Fin d))
    (F_vis : (Fin m → ℝ) → (Fin m → EuclideanSpace ℝ (Fin d)) →
      Fin m → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d) → (Fin m → ℝ)) (x : EuclideanSpace ℝ (Fin d)) :
    steadyConservationPDE F_inv F_vis w x ↔
      (∀ k : Fin m, DifferentiableAt ℝ (fun z ↦ w z k) x) ∧
      ∀ j : Fin m,
        DifferentiableAt ℝ (fun y ↦
          F_inv (w y) j + F_vis (w y) (fun k ↦ gradient (fun z ↦ w z k) y) j) x ∧
        spatialDiv (fun y ↦
          F_inv (w y) j + F_vis (w y) (fun k ↦ gradient (fun z ↦ w z k) y) j) x = 0 :=
  Iff.rfl

/-- Sign-convention equivalence for `steadyConservationPDE`: negating `F_vis` converts between
`div [F_inv(w) + F_vis(w, ∇w)] = 0` and `div [F_inv(w) - F_vis(w, ∇w)] = 0`. -/
theorem steadyConservationPDE_neg_vis {d m : ℕ}
    (F_inv : (Fin m → ℝ) → Fin m → EuclideanSpace ℝ (Fin d))
    (F_vis : (Fin m → ℝ) → (Fin m → EuclideanSpace ℝ (Fin d)) →
      Fin m → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d) → (Fin m → ℝ))
    (x : EuclideanSpace ℝ (Fin d)) :
    steadyConservationPDE F_inv (fun u g j ↦ -F_vis u g j) w x ↔
      (∀ k : Fin m, DifferentiableAt ℝ (fun z ↦ w z k) x) ∧
      ∀ j : Fin m,
        DifferentiableAt ℝ (fun y ↦
          F_inv (w y) j - F_vis (w y) (fun k ↦ gradient (fun z ↦ w z k) y) j) x ∧
        spatialDiv (fun y ↦
          F_inv (w y) j - F_vis (w y) (fun k ↦ gradient (fun z ↦ w z k) y) j) x = 0 := by
  simp only [steadyConservationPDE_def, sub_eq_add_neg]

/-- Any spatially constant primitive state solves `steadyConservationPDE` at every point. -/
theorem steadyConservationPDE_const {d m : ℕ}
    (F_inv : (Fin m → ℝ) → Fin m → EuclideanSpace ℝ (Fin d))
    (F_vis : (Fin m → ℝ) → (Fin m → EuclideanSpace ℝ (Fin d)) →
      Fin m → EuclideanSpace ℝ (Fin d))
    (w₀ : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    steadyConservationPDE F_inv F_vis (fun _ ↦ w₀) x := by
  refine ⟨fun k ↦ differentiableAt_const (w₀ k), fun j ↦ ?_⟩
  have hgrad : ∀ (y : EuclideanSpace ℝ (Fin d)) (k : Fin m),
      gradient (fun _ : EuclideanSpace ℝ (Fin d) ↦ w₀ k) y = 0 := fun y k ↦ by
    have hc : HasFDerivAt (fun _ : EuclideanSpace ℝ (Fin d) ↦ w₀ k)
        (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) y :=
      hasFDerivAt_const (𝕜 := ℝ) (w₀ k) y
    simp [hc.hasGradientAt.gradient]
  have hconst : (fun y : EuclideanSpace ℝ (Fin d) ↦
      F_inv w₀ j + F_vis w₀ (fun k ↦ gradient (fun _ ↦ w₀ k) y) j) =
      fun _ ↦ F_inv w₀ j + F_vis w₀ 0 j := by
    funext y; congr 2; funext k; exact hgrad y k
  simp only [hconst, differentiableAt_const, spatialDiv_const, and_self]

/-- For a pure-diffusion flux depending only on `∇w`, every affine state field
`w y k = w₀ k + ⟪g₀ k, y⟫` solves `steadyConservationPDE`. -/
theorem steadyConservationPDE_pureDiffusion_affine {d m : ℕ}
    (D : (Fin m → EuclideanSpace ℝ (Fin d)) → Fin m → EuclideanSpace ℝ (Fin d))
    (w₀ : Fin m → ℝ) (g₀ : Fin m → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    steadyConservationPDE (fun _ _ ↦ 0) (fun _ g ↦ D g)
      (fun y k ↦ w₀ k + ⟪g₀ k, y⟫) x := by
  refine ⟨fun k ↦ ?_, fun j ↦ ?_⟩
  · have heq : (fun z : EuclideanSpace ℝ (Fin d) ↦ w₀ k + ⟪g₀ k, z⟫) =
        fun z ↦ w₀ k + toDual ℝ (EuclideanSpace ℝ (Fin d)) (g₀ k) z := by
      ext z; rw [toDual_apply_apply]
    rw [heq]
    exact (differentiableAt_const _).add (ContinuousLinearMap.differentiableAt _)
  · have hflux : (fun y : EuclideanSpace ℝ (Fin d) ↦
        (0 : EuclideanSpace ℝ (Fin d)) +
          D (fun k ↦ gradient (fun z ↦ w₀ k + ⟪g₀ k, z⟫) y) j) =
        fun _ ↦ D g₀ j := by
      funext y; rw [zero_add]; congr 1; funext k; exact gradient_affine (w₀ k) (g₀ k) y
    simp only [hflux, differentiableAt_const, spatialDiv_const, and_self]

/-! ### 2. Unstructured Mixed-Element Cell-Centered Mesh and FVM Residual -/

/-- Unit normal vector `n̂ = ‖n‖⁻¹ • n` associated with a scaled normal vector `n`. -/
def unitNormal {d : ℕ} (n : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ‖n‖⁻¹ • n

/-- Unfolding definition for `unitNormal`. -/
theorem unitNormal_def {d : ℕ} (n : EuclideanSpace ℝ (Fin d)) :
    unitNormal n = ‖n‖⁻¹ • n := by rfl

/-- Simp normal form for `unitNormal`. -/
@[simp, grind =]
theorem unitNormal_apply {d : ℕ} (n : EuclideanSpace ℝ (Fin d)) :
    unitNormal n = ‖n‖⁻¹ • n := by rfl

/-- A nonzero scaled normal vector induces a unit normal of norm `1`. -/
theorem norm_unitNormal {d : ℕ} {n : EuclideanSpace ℝ (Fin d)} (hn : n ≠ 0) :
    ‖unitNormal n‖ = 1 := by
  rw [unitNormal_def, norm_smul, norm_inv, norm_norm]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)

/-- Scaling `unitNormal n` by `‖n‖` recovers `n`. -/
theorem norm_smul_unitNormal {d : ℕ} (n : EuclideanSpace ℝ (Fin d)) :
    ‖n‖ • unitNormal n = n := by
  by_cases hn : n = 0
  · subst hn; simp
  · rw [unitNormal_def, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hn), one_smul]

/-- Negating a scaled normal negates its unit normal. -/
theorem unitNormal_neg {d : ℕ} (n : EuclideanSpace ℝ (Fin d)) :
    unitNormal (-n) = -unitNormal n := by
  simp [unitNormal, norm_neg, smul_neg]

/-- An interior face separating two distinct cells `leftCell` and `rightCell`, equipped with its
outward scaled face-normal vector (oriented from `leftCell` to `rightCell`) and face centroid. -/
@[ext]
structure MeshFace (Cell : Type) (d : ℕ) where
  /-- Left cell `j` incident to the face. -/
  leftCell : Cell
  /-- Right neighbor cell `k` incident to the face. -/
  rightCell : Cell
  /-- Interior faces connect two distinct cells. -/
  leftCell_ne_rightCell : leftCell ≠ rightCell
  /-- Outward scaled normal vector `n_{jk}` pointing from `leftCell` toward `rightCell`. -/
  scaledNormal : EuclideanSpace ℝ (Fin d)
  /-- Face normal vectors are nonzero. -/
  scaledNormal_ne_zero : scaledNormal ≠ 0
  /-- Face centroid coordinates `x_f`. -/
  faceCentroid : EuclideanSpace ℝ (Fin d)

namespace MeshFace

/-- Unit normal vector `n̂_{jk} = ‖n_{jk}‖⁻¹ • n_{jk}` of an interior face. -/
def unitNormal {Cell : Type} {d : ℕ} (f : MeshFace Cell d) : EuclideanSpace ℝ (Fin d) :=
  Papers.arxiv_2608_17664.unitNormal f.scaledNormal

/-- Unfolding definition for `MeshFace.unitNormal`. -/
theorem unitNormal_def {Cell : Type} {d : ℕ} (f : MeshFace Cell d) :
    f.unitNormal = Papers.arxiv_2608_17664.unitNormal f.scaledNormal := by rfl

/-- Every interior face unit normal has Euclidean norm `1`. -/
theorem norm_unitNormal {Cell : Type} {d : ℕ} (f : MeshFace Cell d) :
    ‖f.unitNormal‖ = 1 :=
  Papers.arxiv_2608_17664.norm_unitNormal f.scaledNormal_ne_zero

/-- Scaling an interior face unit normal by `‖f.scaledNormal‖` recovers `f.scaledNormal`. -/
theorem norm_smul_unitNormal {Cell : Type} {d : ℕ} (f : MeshFace Cell d) :
    ‖f.scaledNormal‖ • f.unitNormal = f.scaledNormal :=
  Papers.arxiv_2608_17664.norm_smul_unitNormal f.scaledNormal

end MeshFace

/-- A boundary face belonging to a single interior cell `ownerCell`, equipped with its outward
scaled face-normal vector and face centroid. -/
@[ext]
structure BoundaryFace (Cell : Type) (d : ℕ) where
  /-- Interior cell `j` owning the boundary face. -/
  ownerCell : Cell
  /-- Outward scaled normal vector on the boundary face. -/
  scaledNormal : EuclideanSpace ℝ (Fin d)
  /-- Boundary face normal vectors are nonzero. -/
  scaledNormal_ne_zero : scaledNormal ≠ 0
  /-- Boundary face centroid coordinates. -/
  faceCentroid : EuclideanSpace ℝ (Fin d)

namespace BoundaryFace

/-- Outward unit normal vector of a boundary face. -/
def unitNormal {Cell : Type} {d : ℕ} (b : BoundaryFace Cell d) : EuclideanSpace ℝ (Fin d) :=
  Papers.arxiv_2608_17664.unitNormal b.scaledNormal

/-- Unfolding definition for `BoundaryFace.unitNormal`. -/
theorem unitNormal_def {Cell : Type} {d : ℕ} (b : BoundaryFace Cell d) :
    b.unitNormal = Papers.arxiv_2608_17664.unitNormal b.scaledNormal := by rfl

/-- Every boundary face unit normal has Euclidean norm `1`. -/
theorem norm_unitNormal {Cell : Type} {d : ℕ} (b : BoundaryFace Cell d) :
    ‖b.unitNormal‖ = 1 :=
  Papers.arxiv_2608_17664.norm_unitNormal b.scaledNormal_ne_zero

/-- Scaling a boundary face unit normal by `‖b.scaledNormal‖` recovers `b.scaledNormal`. -/
theorem norm_smul_unitNormal {Cell : Type} {d : ℕ} (b : BoundaryFace Cell d) :
    ‖b.scaledNormal‖ • b.unitNormal = b.scaledNormal :=
  Papers.arxiv_2608_17664.norm_smul_unitNormal b.scaledNormal

end BoundaryFace

/-- An unstructured cell-centered finite-volume grid in `ℝ^d` supporting arbitrary element shapes
(e.g., triangles and quadrilaterals) and possibly inverted cell volumes (`V_j ≠ 0`). -/
structure CellCenteredGrid (d : ℕ) where
  /-- Finite index type of control volumes (cells). -/
  Cell : Type
  /-- Finite index type of interior faces. -/
  IntFace : Type
  /-- Finite index type of boundary faces. -/
  BndFace : Type
  /-- Finiteness of the cell index type. -/
  cellFintype : Fintype Cell
  /-- Decidable equality on the cell index type. -/
  cellDecidableEq : DecidableEq Cell
  /-- Nonemptiness of the cell index type. -/
  cellNonempty : Nonempty Cell
  /-- Finiteness of the interior face index type. -/
  intFaceFintype : Fintype IntFace
  /-- Finiteness of the boundary face index type. -/
  bndFaceFintype : Fintype BndFace
  /-- Cell centroid coordinates `x_j`. -/
  cellCenter : Cell → EuclideanSpace ℝ (Fin d)
  /-- Signed cell volume `V_j`. -/
  cellVolume : Cell → ℝ
  /-- Cell volumes are nonzero so division by `V_j` is well-defined. -/
  cellVolume_ne_zero : ∀ j : Cell, cellVolume j ≠ 0
  /-- Geometry and incidence data of each interior face. -/
  intFace : IntFace → MeshFace Cell d
  /-- Geometry and incidence data of each boundary face. -/
  bndFace : BndFace → BoundaryFace Cell d

namespace CellCenteredGrid

/-- Left cell index of an interior face. -/
def leftCell {d : ℕ} (g : CellCenteredGrid d) (f : g.IntFace) : g.Cell := (g.intFace f).leftCell

/-- Unfolding definition for `CellCenteredGrid.leftCell`. -/
theorem leftCell_def {d : ℕ} (g : CellCenteredGrid d) (f : g.IntFace) :
    g.leftCell f = (g.intFace f).leftCell := by rfl

/-- Right neighbor cell index of an interior face. -/
def rightCell {d : ℕ} (g : CellCenteredGrid d) (f : g.IntFace) : g.Cell := (g.intFace f).rightCell

/-- Unfolding definition for `CellCenteredGrid.rightCell`. -/
theorem rightCell_def {d : ℕ} (g : CellCenteredGrid d) (f : g.IntFace) :
    g.rightCell f = (g.intFace f).rightCell := by rfl

/-- Left and right cells of an interior face are distinct. -/
theorem leftCell_ne_rightCell {d : ℕ} (g : CellCenteredGrid d) (f : g.IntFace) :
    g.leftCell f ≠ g.rightCell f := (g.intFace f).leftCell_ne_rightCell

/-- Outward scaled normal vector of an interior face (oriented from `leftCell` to `rightCell`). -/
def scaledNormal {d : ℕ} (g : CellCenteredGrid d) (f : g.IntFace) :
    EuclideanSpace ℝ (Fin d) := (g.intFace f).scaledNormal

/-- Unfolding definition for `CellCenteredGrid.scaledNormal`. -/
theorem scaledNormal_def {d : ℕ} (g : CellCenteredGrid d) (f : g.IntFace) :
    g.scaledNormal f = (g.intFace f).scaledNormal := by rfl

/-- Interior face scaled normals are nonzero. -/
theorem scaledNormal_ne_zero {d : ℕ} (g : CellCenteredGrid d) (f : g.IntFace) :
    g.scaledNormal f ≠ 0 := (g.intFace f).scaledNormal_ne_zero

/-- Centroid coordinates of an interior face. -/
def faceCentroid {d : ℕ} (g : CellCenteredGrid d) (f : g.IntFace) :
    EuclideanSpace ℝ (Fin d) := (g.intFace f).faceCentroid

/-- Unfolding definition for `CellCenteredGrid.faceCentroid`. -/
theorem faceCentroid_def {d : ℕ} (g : CellCenteredGrid d) (f : g.IntFace) :
    g.faceCentroid f = (g.intFace f).faceCentroid := by rfl

/-- Unit normal vector of an interior face. -/
def intUnitNormal {d : ℕ} (g : CellCenteredGrid d) (f : g.IntFace) :
    EuclideanSpace ℝ (Fin d) := (g.intFace f).unitNormal

/-- Unfolding definition for `CellCenteredGrid.intUnitNormal`. -/
theorem intUnitNormal_def {d : ℕ} (g : CellCenteredGrid d) (f : g.IntFace) :
    g.intUnitNormal f = (g.intFace f).unitNormal := by rfl

/-- Midpoint between the two adjacent cell centers across an interior face. -/
def edgeMidpoint {d : ℕ} (g : CellCenteredGrid d) (f : g.IntFace) :
    EuclideanSpace ℝ (Fin d) :=
  (1 / 2 : ℝ) • (g.cellCenter (g.leftCell f) + g.cellCenter (g.rightCell f))

/-- Unfolding definition for `CellCenteredGrid.edgeMidpoint`. -/
theorem edgeMidpoint_def {d : ℕ} (g : CellCenteredGrid d) (f : g.IntFace) :
    g.edgeMidpoint f =
      (1 / 2 : ℝ) • (g.cellCenter (g.leftCell f) + g.cellCenter (g.rightCell f)) := by rfl

/-- Owner cell of a boundary face. -/
def bndOwner {d : ℕ} (g : CellCenteredGrid d) (b : g.BndFace) : g.Cell := (g.bndFace b).ownerCell

/-- Unfolding definition for `CellCenteredGrid.bndOwner`. -/
theorem bndOwner_def {d : ℕ} (g : CellCenteredGrid d) (b : g.BndFace) :
    g.bndOwner b = (g.bndFace b).ownerCell := by rfl

/-- Outward scaled normal vector of a boundary face. -/
def bndScaledNormal {d : ℕ} (g : CellCenteredGrid d) (b : g.BndFace) :
    EuclideanSpace ℝ (Fin d) := (g.bndFace b).scaledNormal

/-- Unfolding definition for `CellCenteredGrid.bndScaledNormal`. -/
theorem bndScaledNormal_def {d : ℕ} (g : CellCenteredGrid d) (b : g.BndFace) :
    g.bndScaledNormal b = (g.bndFace b).scaledNormal := by rfl

/-- Centroid coordinates of a boundary face. -/
def bndFaceCentroid {d : ℕ} (g : CellCenteredGrid d) (b : g.BndFace) :
    EuclideanSpace ℝ (Fin d) := (g.bndFace b).faceCentroid

/-- Unfolding definition for `CellCenteredGrid.bndFaceCentroid`. -/
theorem bndFaceCentroid_def {d : ℕ} (g : CellCenteredGrid d) (b : g.BndFace) :
    g.bndFaceCentroid b = (g.bndFace b).faceCentroid := by rfl

/-- Outward unit normal vector of a boundary face. -/
def bndUnitNormal {d : ℕ} (g : CellCenteredGrid d) (b : g.BndFace) :
    EuclideanSpace ℝ (Fin d) := (g.bndFace b).unitNormal

/-- Unfolding definition for `CellCenteredGrid.bndUnitNormal`. -/
theorem bndUnitNormal_def {d : ℕ} (g : CellCenteredGrid d) (b : g.BndFace) :
    g.bndUnitNormal b = (g.bndFace b).unitNormal := by rfl

/-- Predicate expressing that every cell in the grid has strictly positive volume. -/
def isNonInverted {d : ℕ} (g : CellCenteredGrid d) : Prop :=
  ∀ j : g.Cell, 0 < g.cellVolume j

/-- Unfolding equivalence for `CellCenteredGrid.isNonInverted`. -/
theorem isNonInverted_iff {d : ℕ} (g : CellCenteredGrid d) :
    g.isNonInverted ↔ ∀ j : g.Cell, 0 < g.cellVolume j := by rfl

/-- Predicate expressing that the normal projection `(x_k - x_j) · n̂_{jk}` is nonzero at
interior face `f`. -/
def isFaceSkewNonzero {d : ℕ} (g : CellCenteredGrid d) (f : g.IntFace) : Prop :=
  ⟪g.cellCenter (g.rightCell f) - g.cellCenter (g.leftCell f), g.intUnitNormal f⟫ ≠ 0

/-- Unfolding equivalence for `CellCenteredGrid.isFaceSkewNonzero`. -/
theorem isFaceSkewNonzero_iff {d : ℕ} (g : CellCenteredGrid d) (f : g.IntFace) :
    g.isFaceSkewNonzero f ↔
      ⟪g.cellCenter (g.rightCell f) - g.cellCenter (g.leftCell f), g.intUnitNormal f⟫ ≠ 0 := by rfl

/-- Predicate expressing that every interior face is positively oriented from `leftCell` to
`rightCell`, i.e., `0 < ⟪x_k - x_j, n̂_{jk}⟫`. -/
def isProperlyOriented {d : ℕ} (g : CellCenteredGrid d) : Prop :=
  ∀ f : g.IntFace,
    0 < ⟪g.cellCenter (g.rightCell f) - g.cellCenter (g.leftCell f), g.intUnitNormal f⟫

/-- Unfolding equivalence for `CellCenteredGrid.isProperlyOriented`. -/
theorem isProperlyOriented_iff {d : ℕ} (g : CellCenteredGrid d) :
    g.isProperlyOriented ↔
      ∀ f : g.IntFace,
        0 < ⟪g.cellCenter (g.rightCell f) - g.cellCenter (g.leftCell f), g.intUnitNormal f⟫ :=
  by rfl

/-- Proper orientation implies nonzero face skewness denominator `⟪x_k - x_j, n̂_{jk}⟫ ≠ 0`. -/
theorem isProperlyOriented.isFaceSkewNonzero {d : ℕ} {g : CellCenteredGrid d}
    (hg : g.isProperlyOriented) (f : g.IntFace) : g.isFaceSkewNonzero f :=
  (hg f).ne'

/-- Discrete cell divergence of outward scaled face normals vanishes at cell `j` (closed cell
geometry condition). -/
def isCellClosed {d : ℕ} (g : CellCenteredGrid d) (j : g.Cell) : Prop :=
  let _ := g.cellDecidableEq; let _ := g.intFaceFintype; let _ := g.bndFaceFintype
  (∑ f : g.IntFace,
    ((if g.leftCell f = j then g.scaledNormal f else 0) -
     (if g.rightCell f = j then g.scaledNormal f else 0))) +
  (∑ b : g.BndFace, if g.bndOwner b = j then g.bndScaledNormal b else 0) = 0

/-- Unfolding equivalence for `CellCenteredGrid.isCellClosed`. -/
theorem isCellClosed_iff {d : ℕ} (g : CellCenteredGrid d) (j : g.Cell) :
    g.isCellClosed j ↔
      let _ := g.cellDecidableEq; let _ := g.intFaceFintype; let _ := g.bndFaceFintype
      (∑ f : g.IntFace,
        ((if g.leftCell f = j then g.scaledNormal f else 0) -
         (if g.rightCell f = j then g.scaledNormal f else 0))) +
      (∑ b : g.BndFace, if g.bndOwner b = j then g.bndScaledNormal b else 0) = 0 := Iff.rfl

end CellCenteredGrid

/-- Second-order cell-centered finite-volume residual `(1 / V_j) • ∑ (Φ_inv + Φ_vis) • ‖n‖` at
cell `j`, summing signed contributions from all incident interior and boundary faces. -/
def fvmCellResidual {d m : ℕ} (g : CellCenteredGrid d)
    (fluxIntInv fluxIntVis : g.IntFace → (Fin m → ℝ))
    (fluxBnd : g.BndFace → (Fin m → ℝ)) (j : g.Cell) : Fin m → ℝ :=
  let _ := g.cellDecidableEq; let _ := g.intFaceFintype; let _ := g.bndFaceFintype
  (1 / g.cellVolume j) •
    ((∑ f : g.IntFace,
      ((if g.leftCell f = j then ‖g.scaledNormal f‖ • (fluxIntInv f + fluxIntVis f) else 0) -
       (if g.rightCell f = j then ‖g.scaledNormal f‖ • (fluxIntInv f + fluxIntVis f) else 0))) +
     (∑ b : g.BndFace, if g.bndOwner b = j then ‖g.bndScaledNormal b‖ • fluxBnd b else 0))

/-- Unfolding definition for `fvmCellResidual`. -/
theorem fvmCellResidual_def {d m : ℕ} (g : CellCenteredGrid d)
    (fluxIntInv fluxIntVis : g.IntFace → (Fin m → ℝ))
    (fluxBnd : g.BndFace → (Fin m → ℝ)) (j : g.Cell) :
    fvmCellResidual g fluxIntInv fluxIntVis fluxBnd j =
      let _ := g.cellDecidableEq; let _ := g.intFaceFintype; let _ := g.bndFaceFintype
      (1 / g.cellVolume j) •
        ((∑ f : g.IntFace,
          ((if g.leftCell f = j then ‖g.scaledNormal f‖ • (fluxIntInv f + fluxIntVis f) else 0) -
           (if g.rightCell f = j then ‖g.scaledNormal f‖ • (fluxIntInv f + fluxIntVis f)
            else 0))) +
         (∑ b : g.BndFace,
          if g.bndOwner b = j then ‖g.bndScaledNormal b‖ • fluxBnd b else 0)) := by rfl

/-- Componentwise simp normal form for `fvmCellResidual`. -/
@[simp, grind =]
theorem fvmCellResidual_apply {d m : ℕ} (g : CellCenteredGrid d)
    (fluxIntInv fluxIntVis : g.IntFace → (Fin m → ℝ))
    (fluxBnd : g.BndFace → (Fin m → ℝ)) (j : g.Cell) (c : Fin m) :
    fvmCellResidual g fluxIntInv fluxIntVis fluxBnd j c =
      let _ := g.cellDecidableEq; let _ := g.intFaceFintype; let _ := g.bndFaceFintype
      (1 / g.cellVolume j) *
        ((∑ f : g.IntFace,
          ((if g.leftCell f = j then ‖g.scaledNormal f‖ * (fluxIntInv f c + fluxIntVis f c)
            else 0) -
           (if g.rightCell f = j then ‖g.scaledNormal f‖ * (fluxIntInv f c + fluxIntVis f c)
            else 0))) +
         (∑ b : g.BndFace,
          if g.bndOwner b = j then ‖g.bndScaledNormal b‖ * fluxBnd b c else 0)) := by
  let _ := g.cellDecidableEq; let _ := g.intFaceFintype; let _ := g.bndFaceFintype
  simp only [fvmCellResidual, Pi.smul_apply, smul_eq_mul, Pi.add_apply, Finset.sum_apply]
  refine congrArg ((1 / g.cellVolume j) * ·) (congrArg₂ (· + ·) ?_ ?_)
  · refine Finset.sum_congr rfl fun f _ ↦ ?_
    simp only [Pi.sub_apply]
    congr 1 <;> split_ifs <;> simp
  · refine Finset.sum_congr rfl fun b _ ↦ ?_
    split_ifs <;> simp

/-- Zero face fluxes produce zero finite-volume residual at every cell. -/
theorem fvmCellResidual_zero {d m : ℕ} (g : CellCenteredGrid d) (j : g.Cell) :
    fvmCellResidual g (0 : g.IntFace → Fin m → ℝ) 0 0 j = 0 := by
  let _ := g.cellDecidableEq; let _ := g.intFaceFintype; let _ := g.bndFaceFintype
  ext c; simp

/-- Discrete global conservation: summing `V_j • Res_j` over all cells cancels every interior
face flux pair and leaves only the boundary flux sum. -/
theorem sum_cellVolume_smul_fvmCellResidual {d m : ℕ} (g : CellCenteredGrid d)
    (fluxIntInv fluxIntVis : g.IntFace → (Fin m → ℝ))
    (fluxBnd : g.BndFace → (Fin m → ℝ)) :
    let _ := g.cellFintype; let _ := g.bndFaceFintype
    ∑ j : g.Cell, g.cellVolume j • fvmCellResidual g fluxIntInv fluxIntVis fluxBnd j =
      ∑ b : g.BndFace, ‖g.bndScaledNormal b‖ • fluxBnd b := by
  let _ := g.cellFintype; let _ := g.cellDecidableEq
  let _ := g.intFaceFintype; let _ := g.bndFaceFintype
  ext c
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, fvmCellResidual_apply]
  have hcancel : ∀ j : g.Cell,
      g.cellVolume j * ((1 / g.cellVolume j) *
        ((∑ f : g.IntFace,
          ((if g.leftCell f = j then ‖g.scaledNormal f‖ * (fluxIntInv f c + fluxIntVis f c)
            else 0) -
           (if g.rightCell f = j then ‖g.scaledNormal f‖ * (fluxIntInv f c + fluxIntVis f c)
            else 0))) +
         (∑ b : g.BndFace,
          if g.bndOwner b = j then ‖g.bndScaledNormal b‖ * fluxBnd b c else 0))) =
      (∑ f : g.IntFace,
        ((if g.leftCell f = j then ‖g.scaledNormal f‖ * (fluxIntInv f c + fluxIntVis f c)
          else 0) -
         (if g.rightCell f = j then ‖g.scaledNormal f‖ * (fluxIntInv f c + fluxIntVis f c)
          else 0))) +
      (∑ b : g.BndFace,
        if g.bndOwner b = j then ‖g.bndScaledNormal b‖ * fluxBnd b c else 0) := fun j ↦ by
    rw [← mul_assoc, mul_one_div_cancel (g.cellVolume_ne_zero j), one_mul]
  simp_rw [hcancel, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hintL :
      ∑ j : g.Cell, ∑ f : g.IntFace,
        (if g.leftCell f = j then ‖g.scaledNormal f‖ * (fluxIntInv f c + fluxIntVis f c)
          else 0) =
      ∑ f : g.IntFace, ‖g.scaledNormal f‖ * (fluxIntInv f c + fluxIntVis f c) := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun f _ ↦ by simp
  have hintR :
      ∑ j : g.Cell, ∑ f : g.IntFace,
        (if g.rightCell f = j then ‖g.scaledNormal f‖ * (fluxIntInv f c + fluxIntVis f c)
          else 0) =
      ∑ f : g.IntFace, ‖g.scaledNormal f‖ * (fluxIntInv f c + fluxIntVis f c) := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun f _ ↦ by simp
  have hbnd :
      ∑ j : g.Cell, ∑ b : g.BndFace,
        (if g.bndOwner b = j then ‖g.bndScaledNormal b‖ * fluxBnd b c else 0) =
      ∑ b : g.BndFace, ‖g.bndScaledNormal b‖ * fluxBnd b c := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ ↦ by simp
  rw [hintL, hintR, sub_self, zero_add, hbnd]

/-- Free-stream preservation: on a closed cell (`isCellClosed`), the FVM residual of any constant
flux tensor `q` vanishes identically. -/
theorem fvmCellResidual_constFlux_eq_zero_of_closed {d m : ℕ} (g : CellCenteredGrid d)
    (j : g.Cell) (hj : g.isCellClosed j) (q : Fin m → EuclideanSpace ℝ (Fin d)) :
    fvmCellResidual g
      (fun f c ↦ ⟪q c, g.intUnitNormal f⟫) 0 (fun b c ↦ ⟪q c, g.bndUnitNormal b⟫) j = 0 := by
  let _ := g.cellDecidableEq; let _ := g.intFaceFintype; let _ := g.bndFaceFintype
  ext c
  simp only [fvmCellResidual_apply, Pi.zero_apply, add_zero]
  have hnormInt : ∀ f : g.IntFace,
      ‖g.scaledNormal f‖ * ⟪q c, g.intUnitNormal f⟫ = ⟪q c, g.scaledNormal f⟫ := fun f ↦ by
    rw [CellCenteredGrid.intUnitNormal_def, CellCenteredGrid.scaledNormal_def,
      ← real_inner_smul_right, (g.intFace f).norm_smul_unitNormal]
  have hnormBnd : ∀ b : g.BndFace,
      ‖g.bndScaledNormal b‖ * ⟪q c, g.bndUnitNormal b⟫ = ⟪q c, g.bndScaledNormal b⟫ := fun b ↦ by
    rw [CellCenteredGrid.bndUnitNormal_def, CellCenteredGrid.bndScaledNormal_def,
      ← real_inner_smul_right, (g.bndFace b).norm_smul_unitNormal]
  have hsum :
      (∑ f : g.IntFace,
        ((if g.leftCell f = j then ‖g.scaledNormal f‖ * ⟪q c, g.intUnitNormal f⟫ else 0) -
         (if g.rightCell f = j then ‖g.scaledNormal f‖ * ⟪q c, g.intUnitNormal f⟫ else 0))) +
      (∑ b : g.BndFace,
        if g.bndOwner b = j then ‖g.bndScaledNormal b‖ * ⟪q c, g.bndUnitNormal b⟫ else 0) =
      ⟪q c,
        (∑ f : g.IntFace,
          ((if g.leftCell f = j then g.scaledNormal f else 0) -
           (if g.rightCell f = j then g.scaledNormal f else 0))) +
        (∑ b : g.BndFace, if g.bndOwner b = j then g.bndScaledNormal b else 0)⟫ := by
    simp_rw [hnormInt, hnormBnd, inner_add_right, inner_sum, inner_sub_right]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun f _ ↦ ?_)
      (Finset.sum_congr rfl fun b _ ↦ ?_)
    · congr 1 <;> split_ifs <;> simp
    · split_ifs <;> simp
  rw [CellCenteredGrid.isCellClosed_iff] at hj
  rw [hsum, hj, inner_zero_right, mul_zero]

/-! ### 3. Linear Reconstruction and Alpha-Damping Face Gradient -/

/-- Linearly reconstructed scalar value `u_c + ⟪x_a - x_c, g_c⟫` at `x_a`. -/
def linearReconstruction {d : ℕ} (x_a x_c : EuclideanSpace ℝ (Fin d))
    (u_c : ℝ) (g_c : EuclideanSpace ℝ (Fin d)) : ℝ :=
  u_c + ⟪x_a - x_c, g_c⟫
/-- Unfolding definition for `linearReconstruction`. -/
theorem linearReconstruction_def {d : ℕ} (x_a x_c : EuclideanSpace ℝ (Fin d))
    (u_c : ℝ) (g_c : EuclideanSpace ℝ (Fin d)) :
    linearReconstruction x_a x_c u_c g_c = u_c + ⟪x_a - x_c, g_c⟫ := by rfl
/-- Simp normal form for `linearReconstruction`. -/
@[simp, grind =]
theorem linearReconstruction_apply {d : ℕ} (x_a x_c : EuclideanSpace ℝ (Fin d))
    (u_c : ℝ) (g_c : EuclideanSpace ℝ (Fin d)) :
    linearReconstruction x_a x_c u_c g_c = u_c + ⟪x_a - x_c, g_c⟫ := by rfl

/-- Inner-product symmetry form `u_c + ⟪g_c, x_a - x_c⟫` of linear reconstruction over `ℝ`. -/
theorem linearReconstruction_comm {d : ℕ} (x_a x_c : EuclideanSpace ℝ (Fin d))
    (u_c : ℝ) (g_c : EuclideanSpace ℝ (Fin d)) :
    linearReconstruction x_a x_c u_c g_c = u_c + ⟪g_c, x_a - x_c⟫ := by
  rw [linearReconstruction_def, real_inner_comm]

/-- Linear reconstruction evaluated at the cell center `x_c` recovers `u_c`. -/
theorem linearReconstruction_self {d : ℕ} (x_c : EuclideanSpace ℝ (Fin d))
    (u_c : ℝ) (g_c : EuclideanSpace ℝ (Fin d)) :
    linearReconstruction x_c x_c u_c g_c = u_c := by simp [linearReconstruction]

/-- Linear reconstruction is exact at every `x_a` for any affine field `u(x) = u₀ + ⟪v, x⟫`. -/
theorem linearReconstruction_affine {d : ℕ} (u₀ : ℝ)
    (v x_a x_c : EuclideanSpace ℝ (Fin d)) :
    linearReconstruction x_a x_c (u₀ + ⟪v, x_c⟫) v = u₀ + ⟪v, x_a⟫ := by
  rw [linearReconstruction_comm, add_assoc, ← inner_add_right, add_sub_cancel]

/-- Componentwise linear reconstruction of a vector of primitive variables at `x_a`. -/
def stateLinearReconstruction {d m : ℕ} (x_a x_c : EuclideanSpace ℝ (Fin d))
    (w_c : Fin m → ℝ) (g_c : Fin m → EuclideanSpace ℝ (Fin d)) (k : Fin m) : ℝ :=
  linearReconstruction x_a x_c (w_c k) (g_c k)
/-- Unfolding definition for `stateLinearReconstruction`. -/
theorem stateLinearReconstruction_def {d m : ℕ} (x_a x_c : EuclideanSpace ℝ (Fin d))
    (w_c : Fin m → ℝ) (g_c : Fin m → EuclideanSpace ℝ (Fin d)) (k : Fin m) :
    stateLinearReconstruction x_a x_c w_c g_c k = linearReconstruction x_a x_c (w_c k) (g_c k) :=
  by rfl
/-- Simp normal form for `stateLinearReconstruction`. -/
@[simp, grind =]
theorem stateLinearReconstruction_apply {d m : ℕ} (x_a x_c : EuclideanSpace ℝ (Fin d))
    (w_c : Fin m → ℝ) (g_c : Fin m → EuclideanSpace ℝ (Fin d)) (k : Fin m) :
    stateLinearReconstruction x_a x_c w_c g_c k = linearReconstruction x_a x_c (w_c k) (g_c k) :=
  by rfl

/-- Solution jump `u_R - u_L` at evaluation point `x_a` between right cell `k` and left cell `j`. -/
def solutionJumpAt {d : ℕ} (x_a x_j x_k : EuclideanSpace ℝ (Fin d))
    (u_j u_k : ℝ) (g_j g_k : EuclideanSpace ℝ (Fin d)) : ℝ :=
  linearReconstruction x_a x_k u_k g_k - linearReconstruction x_a x_j u_j g_j
/-- Unfolding definition for `solutionJumpAt`. -/
theorem solutionJumpAt_def {d : ℕ} (x_a x_j x_k : EuclideanSpace ℝ (Fin d))
    (u_j u_k : ℝ) (g_j g_k : EuclideanSpace ℝ (Fin d)) :
    solutionJumpAt x_a x_j x_k u_j u_k g_j g_k =
      linearReconstruction x_a x_k u_k g_k - linearReconstruction x_a x_j u_j g_j := by rfl
/-- Simp normal form for `solutionJumpAt`. -/
@[simp, grind =]
theorem solutionJumpAt_apply {d : ℕ} (x_a x_j x_k : EuclideanSpace ℝ (Fin d))
    (u_j u_k : ℝ) (g_j g_k : EuclideanSpace ℝ (Fin d)) :
    solutionJumpAt x_a x_j x_k u_j u_k g_j g_k =
      (u_k + ⟪x_a - x_k, g_k⟫) - (u_j + ⟪x_a - x_j, g_j⟫) := by rfl

/-- Algebraic rearrangement of `solutionJumpAt` isolating `u_k - u_j`. -/
theorem solutionJumpAt_eq_sub_add_inner {d : ℕ} (x_a x_j x_k : EuclideanSpace ℝ (Fin d))
    (u_j u_k : ℝ) (g_j g_k : EuclideanSpace ℝ (Fin d)) :
    solutionJumpAt x_a x_j x_k u_j u_k g_j g_k =
      (u_k - u_j) + ⟪x_a - x_k, g_k⟫ - ⟪x_a - x_j, g_j⟫ := by simp [solutionJumpAt]; ring

/-- The linearly reconstructed solution jump vanishes identically at every point `x_a` for any
affine scalar field with exact gradients. -/
theorem solutionJumpAt_affine_eq_zero {d : ℕ} (u₀ : ℝ)
    (v x_a x_j x_k : EuclideanSpace ℝ (Fin d)) :
    solutionJumpAt x_a x_j x_k (u₀ + ⟪v, x_j⟫) (u₀ + ⟪v, x_k⟫) v v = 0 := by
  rw [solutionJumpAt_def, linearReconstruction_affine, linearReconstruction_affine, sub_self]

/-- The linearly reconstructed solution jump of `u(x) = u₀ + ⟪v, x⟫` using `gradient u` vanishes
identically at every point `x_a`. -/
theorem solutionJumpAt_affine_gradient_eq_zero {d : ℕ} (u₀ : ℝ)
    (v x_a x_j x_k : EuclideanSpace ℝ (Fin d)) :
    let u : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ u₀ + ⟪v, x⟫
    solutionJumpAt x_a x_j x_k (u x_j) (u x_k) (gradient u x_j) (gradient u x_k) = 0 := by
  dsimp only; rw [gradient_affine, gradient_affine]
  exact solutionJumpAt_affine_eq_zero u₀ v x_a x_j x_k

/-- Midpoint `(x_j + x_k) / 2` between two cell centers `x_j` and `x_k`. -/
def edgeMidpoint {d : ℕ} (x_j x_k : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (1 / 2 : ℝ) • (x_j + x_k)
/-- Unfolding definition for `edgeMidpoint`. -/
theorem edgeMidpoint_def {d : ℕ} (x_j x_k : EuclideanSpace ℝ (Fin d)) :
    edgeMidpoint x_j x_k = (1 / 2 : ℝ) • (x_j + x_k) := by rfl
/-- Simp normal form for `edgeMidpoint`. -/
@[simp, grind =]
theorem edgeMidpoint_apply {d : ℕ} (x_j x_k : EuclideanSpace ℝ (Fin d)) :
    edgeMidpoint x_j x_k = (1 / 2 : ℝ) • (x_j + x_k) := by rfl

/-- Symmetry of the edge midpoint in its two cell centers. -/
theorem edgeMidpoint_comm {d : ℕ} (x_j x_k : EuclideanSpace ℝ (Fin d)) :
    edgeMidpoint x_j x_k = edgeMidpoint x_k x_j := by
  rw [edgeMidpoint_def, edgeMidpoint_def, add_comm]

/-- Edge midpoint of a point with itself is the point. -/
theorem edgeMidpoint_self {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : edgeMidpoint x x = x := by
  rw [edgeMidpoint_def, ← two_smul ℝ x, smul_smul]; norm_num

/-- Face-centroid (FC) solution jump evaluated at the face centroid `x_f`. -/
def faceCentroidJump {d : ℕ} (x_f x_j x_k : EuclideanSpace ℝ (Fin d))
    (u_j u_k : ℝ) (g_j g_k : EuclideanSpace ℝ (Fin d)) : ℝ :=
  solutionJumpAt x_f x_j x_k u_j u_k g_j g_k
/-- Unfolding definition for `faceCentroidJump`. -/
theorem faceCentroidJump_def {d : ℕ} (x_f x_j x_k : EuclideanSpace ℝ (Fin d))
    (u_j u_k : ℝ) (g_j g_k : EuclideanSpace ℝ (Fin d)) :
    faceCentroidJump x_f x_j x_k u_j u_k g_j g_k =
      solutionJumpAt x_f x_j x_k u_j u_k g_j g_k := by rfl
/-- Simp normal form for `faceCentroidJump`. -/
@[simp, grind =]
theorem faceCentroidJump_apply {d : ℕ} (x_f x_j x_k : EuclideanSpace ℝ (Fin d))
    (u_j u_k : ℝ) (g_j g_k : EuclideanSpace ℝ (Fin d)) :
    faceCentroidJump x_f x_j x_k u_j u_k g_j g_k =
      solutionJumpAt x_f x_j x_k u_j u_k g_j g_k := by rfl

/-- Edge-midpoint (EM) solution jump evaluated at the midpoint `(x_j + x_k) / 2`. -/
def edgeMidpointJump {d : ℕ} (x_j x_k : EuclideanSpace ℝ (Fin d))
    (u_j u_k : ℝ) (g_j g_k : EuclideanSpace ℝ (Fin d)) : ℝ :=
  solutionJumpAt (edgeMidpoint x_j x_k) x_j x_k u_j u_k g_j g_k
/-- Unfolding definition for `edgeMidpointJump`. -/
theorem edgeMidpointJump_def {d : ℕ} (x_j x_k : EuclideanSpace ℝ (Fin d))
    (u_j u_k : ℝ) (g_j g_k : EuclideanSpace ℝ (Fin d)) :
    edgeMidpointJump x_j x_k u_j u_k g_j g_k =
      solutionJumpAt (edgeMidpoint x_j x_k) x_j x_k u_j u_k g_j g_k := by rfl
/-- Simp normal form for `edgeMidpointJump`. -/
@[simp, grind =]
theorem edgeMidpointJump_apply {d : ℕ} (x_j x_k : EuclideanSpace ℝ (Fin d))
    (u_j u_k : ℝ) (g_j g_k : EuclideanSpace ℝ (Fin d)) :
    edgeMidpointJump x_j x_k u_j u_k g_j g_k =
      solutionJumpAt (edgeMidpoint x_j x_k) x_j x_k u_j u_k g_j g_k := by rfl

/-- Closed-form edge-midpoint jump formula `u_k - u_j - (1 / 2) * ⟪x_k - x_j, g_j + g_k⟫`. -/
theorem edgeMidpointJump_eq {d : ℕ} (x_j x_k : EuclideanSpace ℝ (Fin d))
    (u_j u_k : ℝ) (g_j g_k : EuclideanSpace ℝ (Fin d)) :
    edgeMidpointJump x_j x_k u_j u_k g_j g_k =
      (u_k - u_j) - (1 / 2 : ℝ) * ⟪x_k - x_j, g_j + g_k⟫ := by
  have hk : edgeMidpoint x_j x_k - x_k = (-(1 / 2 : ℝ)) • (x_k - x_j) := by
    rw [edgeMidpoint_def]; ext i; simp; ring
  have hj : edgeMidpoint x_j x_k - x_j = (1 / 2 : ℝ) • (x_k - x_j) := by
    rw [edgeMidpoint_def]; ext i; simp; ring
  rw [edgeMidpointJump_def, solutionJumpAt_eq_sub_add_inner, hk, hj,
    real_inner_smul_left, real_inner_smul_left, inner_add_right]
  ring

/-- The edge-midpoint jump vanishes identically on isotropic quadratic scalar fields
`u(x) = u₀ + ⟪v, x⟫ + c * ‖x‖^2` with exact gradients `g(x) = v + (2 * c) • x`. -/
theorem edgeMidpointJump_quadratic_normSq_eq_zero {d : ℕ} (u₀ c : ℝ)
    (v x_j x_k : EuclideanSpace ℝ (Fin d)) :
    edgeMidpointJump x_j x_k (u₀ + ⟪v, x_j⟫ + c * ‖x_j‖ ^ 2)
      (u₀ + ⟪v, x_k⟫ + c * ‖x_k‖ ^ 2) (v + (2 * c) • x_j) (v + (2 * c) • x_k) = 0 := by
  rw [edgeMidpointJump_eq]
  have hnorm : ‖x_k‖ ^ 2 - ‖x_j‖ ^ 2 = ⟪x_k - x_j, x_j + x_k⟫ := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      inner_sub_left, inner_add_right, inner_add_right, real_inner_comm x_j x_k]
    ring
  have hsum : (v + (2 * c) • x_j) + (v + (2 * c) • x_k) =
      (2 : ℝ) • v + (2 * c) • (x_j + x_k) := by rw [two_smul, smul_add]; abel
  rw [hsum, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    inner_sub_left, real_inner_comm v x_k, real_inner_comm v x_j]
  have hsub : (u₀ + ⟪v, x_k⟫ + c * ‖x_k‖ ^ 2) - (u₀ + ⟪v, x_j⟫ + c * ‖x_j‖ ^ 2) =
      (⟪v, x_k⟫ - ⟪v, x_j⟫) + c * (‖x_k‖ ^ 2 - ‖x_j‖ ^ 2) := by ring
  rw [hsub, hnorm]; ring

/-- Unreconstructed (cell-center difference) solution jump `u_k - u_j`. -/
def unreconstructedJump (u_j u_k : ℝ) : ℝ := u_k - u_j
/-- Unfolding definition for `unreconstructedJump`. -/
theorem unreconstructedJump_def (u_j u_k : ℝ) : unreconstructedJump u_j u_k = u_k - u_j := by rfl
/-- Simp normal form for `unreconstructedJump`. -/
@[simp, grind =]
theorem unreconstructedJump_apply (u_j u_k : ℝ) : unreconstructedJump u_j u_k = u_k - u_j := by rfl

/-- Dropping cell gradients reduces `solutionJumpAt` to `unreconstructedJump`. -/
theorem solutionJumpAt_zero_grad {d : ℕ} (x_a x_j x_k : EuclideanSpace ℝ (Fin d))
    (u_j u_k : ℝ) :
    solutionJumpAt x_a x_j x_k u_j u_k 0 0 = unreconstructedJump u_j u_k := by
  simp [solutionJumpAt, unreconstructedJump]

/-- Default alpha-damping coefficient `α = 4 / 3` giving fourth-order accuracy for 1D diffusion. -/
def defaultDampingCoeff : ℝ := 4 / 3
/-- Unfolding lemma for `defaultDampingCoeff`. -/
theorem defaultDampingCoeff_def : defaultDampingCoeff = 4 / 3 := by rfl

/-- Classical alpha-damping coefficient `α = 1` (face-tangent / Mathur--Murthy scheme). -/
def classicalDampingCoeff : ℝ := 1
/-- Unfolding lemma for `classicalDampingCoeff`. -/
theorem classicalDampingCoeff_def : classicalDampingCoeff = 1 := by rfl

/-- Alpha-damping viscous face gradient `(g_j + g_k)/2 + (α / |⟪x_k - x_j, n̂⟫|) * Δu • n̂`
with solution jump evaluated at `x_a`. -/
def alphaDampingFaceGrad {d : ℕ} (α : ℝ)
    (x_j x_k nHat : EuclideanSpace ℝ (Fin d))
    (u_j u_k : ℝ) (g_j g_k x_a : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (1 / 2 : ℝ) • (g_j + g_k) +
    ((α / |⟪x_k - x_j, nHat⟫|) * solutionJumpAt x_a x_j x_k u_j u_k g_j g_k) • nHat
/-- Unfolding definition for `alphaDampingFaceGrad`. -/
theorem alphaDampingFaceGrad_def {d : ℕ} (α : ℝ)
    (x_j x_k nHat : EuclideanSpace ℝ (Fin d))
    (u_j u_k : ℝ) (g_j g_k x_a : EuclideanSpace ℝ (Fin d)) :
    alphaDampingFaceGrad α x_j x_k nHat u_j u_k g_j g_k x_a =
      (1 / 2 : ℝ) • (g_j + g_k) +
        ((α / |⟪x_k - x_j, nHat⟫|) * solutionJumpAt x_a x_j x_k u_j u_k g_j g_k) • nHat := by rfl
/-- Simp normal form for `alphaDampingFaceGrad`. -/
@[simp, grind =]
theorem alphaDampingFaceGrad_apply {d : ℕ} (α : ℝ)
    (x_j x_k nHat : EuclideanSpace ℝ (Fin d))
    (u_j u_k : ℝ) (g_j g_k x_a : EuclideanSpace ℝ (Fin d)) :
    alphaDampingFaceGrad α x_j x_k nHat u_j u_k g_j g_k x_a =
      (1 / 2 : ℝ) • (g_j + g_k) +
        ((α / |⟪x_k - x_j, nHat⟫|) * solutionJumpAt x_a x_j x_k u_j u_k g_j g_k) • nHat := by rfl

/-- Setting `α = 0` in `alphaDampingFaceGrad` leaves only the arithmetic average of cell
gradients. -/
theorem alphaDampingFaceGrad_zero_alpha {d : ℕ}
    (x_j x_k nHat : EuclideanSpace ℝ (Fin d))
    (u_j u_k : ℝ) (g_j g_k x_a : EuclideanSpace ℝ (Fin d)) :
    alphaDampingFaceGrad 0 x_j x_k nHat u_j u_k g_j g_k x_a = (1 / 2 : ℝ) • (g_j + g_k) := by
  simp [alphaDampingFaceGrad]

/-- Affine gradient exactness: for any affine field `u(x) = u₀ + ⟪v, x⟫` with exact gradients
`g_j = g_k = v`, `alphaDampingFaceGrad` recovers `v` exactly for every `α` and `x_a`. -/
theorem alphaDampingFaceGrad_affine_eq {d : ℕ} (α u₀ : ℝ)
    (x_j x_k nHat v x_a : EuclideanSpace ℝ (Fin d)) :
    alphaDampingFaceGrad α x_j x_k nHat (u₀ + ⟪v, x_j⟫) (u₀ + ⟪v, x_k⟫) v v x_a = v := by
  rw [alphaDampingFaceGrad_def, solutionJumpAt_affine_eq_zero, mul_zero, zero_smul, add_zero,
    ← two_smul ℝ v, smul_smul]
  norm_num

/-- Gradient-operator form of affine exactness for `alphaDampingFaceGrad`. -/
theorem alphaDampingFaceGrad_affine_gradient_eq {d : ℕ} (α u₀ : ℝ)
    (x_j x_k nHat v x_a : EuclideanSpace ℝ (Fin d)) :
    let u : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ u₀ + ⟪v, x⟫
    alphaDampingFaceGrad α x_j x_k nHat (u x_j) (u x_k) (gradient u x_j) (gradient u x_k) x_a =
      v := by
  dsimp only; rw [gradient_affine, gradient_affine]
  exact alphaDampingFaceGrad_affine_eq α u₀ x_j x_k nHat v x_a

/-- Alpha-damping face gradient using the unreconstructed cell-center jump `u_k - u_j`. -/
def alphaDampingUnreconFaceGrad {d : ℕ} (α : ℝ)
    (x_j x_k nHat : EuclideanSpace ℝ (Fin d))
    (u_j u_k : ℝ) (g_j g_k : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (1 / 2 : ℝ) • (g_j + g_k) +
    ((α / |⟪x_k - x_j, nHat⟫|) * unreconstructedJump u_j u_k) • nHat
/-- Unfolding definition for `alphaDampingUnreconFaceGrad`. -/
theorem alphaDampingUnreconFaceGrad_def {d : ℕ} (α : ℝ)
    (x_j x_k nHat : EuclideanSpace ℝ (Fin d))
    (u_j u_k : ℝ) (g_j g_k : EuclideanSpace ℝ (Fin d)) :
    alphaDampingUnreconFaceGrad α x_j x_k nHat u_j u_k g_j g_k =
      (1 / 2 : ℝ) • (g_j + g_k) +
        ((α / |⟪x_k - x_j, nHat⟫|) * unreconstructedJump u_j u_k) • nHat := by rfl
/-- Simp normal form for `alphaDampingUnreconFaceGrad`. -/
@[simp, grind =]
theorem alphaDampingUnreconFaceGrad_apply {d : ℕ} (α : ℝ)
    (x_j x_k nHat : EuclideanSpace ℝ (Fin d))
    (u_j u_k : ℝ) (g_j g_k : EuclideanSpace ℝ (Fin d)) :
    alphaDampingUnreconFaceGrad α x_j x_k nHat u_j u_k g_j g_k =
      (1 / 2 : ℝ) • (g_j + g_k) +
        ((α / |⟪x_k - x_j, nHat⟫|) * unreconstructedJump u_j u_k) • nHat := by rfl

/-- With zero cell gradients, `alphaDampingUnreconFaceGrad` coincides with `alphaDampingFaceGrad`
at any evaluation point `x_a`. -/
theorem alphaDampingUnreconFaceGrad_zero_grad_eq {d : ℕ} (α : ℝ)
    (x_j x_k nHat : EuclideanSpace ℝ (Fin d))
    (u_j u_k : ℝ) (x_a : EuclideanSpace ℝ (Fin d)) :
    alphaDampingUnreconFaceGrad α x_j x_k nHat u_j u_k 0 0 =
      alphaDampingFaceGrad α x_j x_k nHat u_j u_k 0 0 x_a := by
  simp [alphaDampingUnreconFaceGrad, alphaDampingFaceGrad]

/-- Explicit affine error formula for the unreconstructed alpha-damping face gradient with exact
cell gradients `v`: it deviates from `v` by `(α / |⟪x_k - x_j, n̂⟫|) * ⟪v, x_k - x_j⟫ • n̂`. -/
theorem alphaDampingUnreconFaceGrad_affine_eq {d : ℕ} (α u₀ : ℝ)
    (x_j x_k nHat v : EuclideanSpace ℝ (Fin d)) :
    alphaDampingUnreconFaceGrad α x_j x_k nHat (u₀ + ⟪v, x_j⟫) (u₀ + ⟪v, x_k⟫) v v =
      v + ((α / |⟪x_k - x_j, nHat⟫|) * ⟪v, x_k - x_j⟫) • nHat := by
  rw [alphaDampingUnreconFaceGrad_def, ← two_smul ℝ v, smul_smul]
  have hhalf : ((1 / 2 : ℝ) * 2) • v = v := by norm_num
  have hjump : unreconstructedJump (u₀ + ⟪v, x_j⟫) (u₀ + ⟪v, x_k⟫) = ⟪v, x_k - x_j⟫ := by
    rw [unreconstructedJump_def, inner_sub_right]; ring
  rw [hhalf, hjump]

/-- Explicit affine error formula for the zero-gradient unreconstructed alpha-damping scheme. -/
theorem alphaDampingUnreconFaceGrad_zeroGrad_affine_eq {d : ℕ} (α u₀ : ℝ)
    (x_j x_k nHat v : EuclideanSpace ℝ (Fin d)) :
    alphaDampingUnreconFaceGrad α x_j x_k nHat (u₀ + ⟪v, x_j⟫) (u₀ + ⟪v, x_k⟫) 0 0 =
      ((α / |⟪x_k - x_j, nHat⟫|) * ⟪v, x_k - x_j⟫) • nHat := by
  have hjump : unreconstructedJump (u₀ + ⟪v, x_j⟫) (u₀ + ⟪v, x_k⟫) = ⟪v, x_k - x_j⟫ := by
    rw [unreconstructedJump_def, inner_sub_right]; ring
  rw [alphaDampingUnreconFaceGrad_def, add_zero, smul_zero, zero_add, hjump]

/-- In every dimension `d ≥ 2`, there exist skewed face geometries with `‖n̂‖ = 1`,
`⟪x_k - x_j, n̂⟫ ≠ 0`, and `x_k - x_j` not parallel to `n̂`, for which the unreconstructed
alpha-damping face gradient with `α = 1` fails affine gradient exactness both with and without
the averaged cell gradient. -/
theorem alphaDampingUnreconFaceGrad_not_affine_exact {d : ℕ} (hd : 2 ≤ d) (u₀ : ℝ) :
    ∃ x_j x_k nHat v : EuclideanSpace ℝ (Fin d),
      ‖nHat‖ = 1 ∧ ⟪x_k - x_j, nHat⟫ ≠ 0 ∧ (¬ ∃ c : ℝ, x_k - x_j = c • nHat) ∧
      alphaDampingUnreconFaceGrad classicalDampingCoeff x_j x_k nHat
        (u₀ + ⟪v, x_j⟫) (u₀ + ⟪v, x_k⟫) v v ≠ v ∧
      alphaDampingUnreconFaceGrad classicalDampingCoeff x_j x_k nHat
        (u₀ + ⟪v, x_j⟫) (u₀ + ⟪v, x_k⟫) 0 0 ≠ v := by
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := fun h ↦ by have : (0 : ℕ) = 1 := congrArg Fin.val h; omega
  let e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i0 (1 : ℝ)
  let e1 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i1 (1 : ℝ)
  have he0_eq : e0 = EuclideanSpace.basisFun (Fin d) ℝ i0 :=
    (EuclideanSpace.basisFun_apply (Fin d) ℝ i0).symm
  have he1_eq : e1 = EuclideanSpace.basisFun (Fin d) ℝ i1 :=
    (EuclideanSpace.basisFun_apply (Fin d) ℝ i1).symm
  have he0_norm : ‖e0‖ = 1 := by
    rw [he0_eq]; exact (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.norm_eq_one i0
  have he0_inner : ∀ y : EuclideanSpace ℝ (Fin d), ⟪e0, y⟫ = y i0 := fun y ↦ by
    rw [he0_eq, EuclideanSpace.basisFun_inner]
  have he1_inner : ∀ y : EuclideanSpace ℝ (Fin d), ⟪e1, y⟫ = y i1 := fun y ↦ by
    rw [he1_eq, EuclideanSpace.basisFun_inner]
  have hdot0 : (e0 + e1) i0 = 1 := by simp [e0, e1, hi01]
  have hdot1 : (e0 + e1) i1 = 1 := by simp [e0, e1, hi01.symm]
  have h0e : ⟪e0 + e1, e0⟫ = 1 := by
    rw [real_inner_comm]; exact (he0_inner _).trans hdot0
  have h1e : ⟪e1, e0 + e1⟫ = 1 := (he1_inner _).trans hdot1
  refine ⟨0, e0 + e1, e0, e1, he0_norm, ?_, ?_, ?_, ?_⟩
  · rw [sub_zero, h0e]; norm_num
  · rintro ⟨c, hc⟩
    have hc1 := congrArg (fun y : EuclideanSpace ℝ (Fin d) ↦ y i1) hc
    simp [sub_zero, e0, e1, hi01.symm] at hc1
  · rw [alphaDampingUnreconFaceGrad_affine_eq, sub_zero, h0e, h1e, classicalDampingCoeff_def]
    intro heq
    have h0 := congrArg (fun y : EuclideanSpace ℝ (Fin d) ↦ y i0) heq
    simp [e0, e1, hi01] at h0
  · rw [alphaDampingUnreconFaceGrad_zeroGrad_affine_eq, sub_zero, h0e, h1e,
      classicalDampingCoeff_def]
    intro heq
    have h0 := congrArg (fun y : EuclideanSpace ℝ (Fin d) ↦ y i0) heq
    simp [e0, e1, hi01] at h0

/-! ### 4. Sutherland's Viscosity Law and Temperature Averaging -/

/-- Arithmetic average `(T_j + T_k) / 2` of two cell-center temperatures. -/
def arithAvgTemp (T_j T_k : ℝ) : ℝ := (T_j + T_k) / 2
/-- Unfolding definition for `arithAvgTemp`. -/
theorem arithAvgTemp_def (T_j T_k : ℝ) : arithAvgTemp T_j T_k = (T_j + T_k) / 2 := by rfl
/-- Simp normal form for `arithAvgTemp`. -/
@[simp, grind =]
theorem arithAvgTemp_apply (T_j T_k : ℝ) : arithAvgTemp T_j T_k = (T_j + T_k) / 2 := by rfl

/-- Symmetry of arithmetic temperature averaging. -/
theorem arithAvgTemp_comm (T_j T_k : ℝ) : arithAvgTemp T_j T_k = arithAvgTemp T_k T_j := by
  simp [arithAvgTemp, add_comm]

/-- Idempotence of arithmetic temperature averaging on equal temperatures. -/
theorem arithAvgTemp_self (T : ℝ) : arithAvgTemp T T = T := by simp [arithAvgTemp]

/-- Arithmetic average of two strictly positive temperatures is strictly positive. -/
theorem arithAvgTemp_pos {T_j T_k : ℝ} (hj : 0 < T_j) (hk : 0 < T_k) :
    0 < arithAvgTemp T_j T_k := by simp only [arithAvgTemp]; linarith

/-- Arithmetic average lies in the closed interval `[T_j, T_k]` whenever `T_j ≤ T_k`. -/
theorem arithAvgTemp_mem_Icc {T_j T_k : ℝ} (hjk : T_j ≤ T_k) :
    arithAvgTemp T_j T_k ∈ Set.Icc T_j T_k := by
  simp only [arithAvgTemp, Set.mem_Icc]; constructor <;> linarith

/-- Sutherland dynamic viscosity law `muRef * (T / T_ref)^(3/2) * (T_ref + S) / (T + S)`. -/
def sutherlandViscosity (muRef T_ref S T : ℝ) : ℝ :=
  muRef * (T / T_ref) ^ (3 / 2 : ℝ) * ((T_ref + S) / (T + S))
/-- Unfolding definition for `sutherlandViscosity`. -/
theorem sutherlandViscosity_def (muRef T_ref S T : ℝ) :
    sutherlandViscosity muRef T_ref S T =
      muRef * (T / T_ref) ^ (3 / 2 : ℝ) * ((T_ref + S) / (T + S)) := by rfl
/-- Simp normal form for `sutherlandViscosity`. -/
@[simp, grind =]
theorem sutherlandViscosity_apply (muRef T_ref S T : ℝ) :
    sutherlandViscosity muRef T_ref S T =
      muRef * (T / T_ref) ^ (3 / 2 : ℝ) * ((T_ref + S) / (T + S)) := by rfl

/-- Sutherland viscosity is strictly positive for positive parameters and temperature. -/
theorem sutherlandViscosity_pos {muRef T_ref S T : ℝ}
    (hmu : 0 < muRef) (hTref : 0 < T_ref) (hS : 0 < S) (hT : 0 < T) :
    0 < sutherlandViscosity muRef T_ref S T := by
  rw [sutherlandViscosity_def]
  exact mul_pos (mul_pos hmu (Real.rpow_pos_of_pos (div_pos hT hTref) _))
    (div_pos (add_pos hTref hS) (add_pos hT hS))

/-- Sutherland viscosity is nonnegative for `0 ≤ muRef`, `0 ≤ T`, `0 < T_ref`, `0 < S`. -/
theorem sutherlandViscosity_nonneg {muRef T_ref S T : ℝ}
    (hmu : 0 ≤ muRef) (hTref : 0 < T_ref) (hS : 0 < S) (hT : 0 ≤ T) :
    0 ≤ sutherlandViscosity muRef T_ref S T := by
  rw [sutherlandViscosity_def]
  exact mul_nonneg (mul_nonneg hmu (Real.rpow_nonneg (div_nonneg hT hTref.le) _))
    (div_nonneg (add_nonneg hTref.le hS.le) (add_pos_of_nonneg_of_pos hT hS).le)

/-- At the reference temperature `T = T_ref`, Sutherland viscosity equals `muRef`. -/
theorem sutherlandViscosity_at_ref {muRef T_ref S : ℝ}
    (hTref : 0 < T_ref) (hden : T_ref + S ≠ 0) :
    sutherlandViscosity muRef T_ref S T_ref = muRef := by
  rw [sutherlandViscosity_def, div_self hTref.ne', Real.one_rpow, div_self hden, mul_one, mul_one]

/-- Sutherland viscosity evaluated at the arithmetic average temperature is strictly positive. -/
theorem sutherlandViscosity_arithAvgTemp_pos {muRef T_ref S T_j T_k : ℝ}
    (hmu : 0 < muRef) (hTref : 0 < T_ref) (hS : 0 < S) (hj : 0 < T_j) (hk : 0 < T_k) :
    0 < sutherlandViscosity muRef T_ref S (arithAvgTemp T_j T_k) :=
  sutherlandViscosity_pos hmu hTref hS (arithAvgTemp_pos hj hk)

/-! ### 5. Implicit Defect-Correction Solver -/

/-- One step `u_next = u_n + ΔU` of the implicit defect-correction solver for `J *ᵥ ΔU = -res`. -/
def defectCorrectionStep {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ)
    (res u_n u_next : Fin n → ℝ) : Prop :=
  ∃ du : Fin n → ℝ, J *ᵥ du = -res ∧ u_next = u_n + du
/-- Unfolding definition for `defectCorrectionStep`. -/
theorem defectCorrectionStep_def {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ)
    (res u_n u_next : Fin n → ℝ) :
    defectCorrectionStep J res u_n u_next ↔
      ∃ du : Fin n → ℝ, J *ᵥ du = -res ∧ u_next = u_n + du := Iff.rfl
/-- Simp normal form for `defectCorrectionStep`. -/
@[simp, grind =]
theorem defectCorrectionStep_iff {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ)
    (res u_n u_next : Fin n → ℝ) :
    defectCorrectionStep J res u_n u_next ↔
      ∃ du : Fin n → ℝ, J *ᵥ du = -res ∧ u_next = u_n + du := Iff.rfl

/-- A state `u_n` is a fixed point of `defectCorrectionStep` if and only if `res = 0`. -/
theorem defectCorrectionStep_fixedPoint_iff {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ)
    (res u_n : Fin n → ℝ) : defectCorrectionStep J res u_n u_n ↔ res = 0 := by
  constructor
  · rintro ⟨du, hJ, hu⟩
    have hdu : du = 0 := (add_left_cancel (by simpa using hu : u_n + 0 = u_n + du)).symm
    subst hdu; rw [Matrix.mulVec_zero] at hJ; exact neg_eq_zero.mp hJ.symm
  · rintro rfl; exact ⟨0, by simp, by simp⟩

/-- When `J` is invertible (`IsUnit J`), `defectCorrectionStep` holds iff
`u_next = u_n - J⁻¹ *ᵥ res`. -/
theorem defectCorrectionStep_iff_eq_sub_inv_mulVec {n : ℕ}
    {J : Matrix (Fin n) (Fin n) ℝ} (hJ : IsUnit J) (res u_n u_next : Fin n → ℝ) :
    defectCorrectionStep J res u_n u_next ↔ u_next = u_n - J⁻¹ *ᵥ res := by
  have hdet : IsUnit J.det := (Matrix.isUnit_iff_isUnit_det J).mp hJ
  constructor
  · rintro ⟨du, hmul, rfl⟩
    have hdu : du = -(J⁻¹ *ᵥ res) := by
      calc du = (J⁻¹ * J) *ᵥ du := by rw [Matrix.nonsing_inv_mul J hdet, Matrix.one_mulVec]
        _ = J⁻¹ *ᵥ (J *ᵥ du) := by rw [Matrix.mulVec_mulVec]
        _ = J⁻¹ *ᵥ (-res) := by rw [hmul]
        _ = -(J⁻¹ *ᵥ res) := by rw [Matrix.mulVec_neg]
    rw [hdu, sub_eq_add_neg]
  · intro hu
    refine ⟨-(J⁻¹ *ᵥ res), ?_, by rw [hu, sub_eq_add_neg]⟩
    have hmul : J *ᵥ (J⁻¹ *ᵥ res) = res := by
      calc J *ᵥ (J⁻¹ *ᵥ res) = (J * J⁻¹) *ᵥ res := (Matrix.mulVec_mulVec res J J⁻¹)
        _ = 1 *ᵥ res := by rw [Matrix.mul_nonsing_inv J hdet]
        _ = res := Matrix.one_mulVec res
    rw [Matrix.mulVec_neg, hmul]

/-- When `J` is invertible, there exists a unique next iterate `u_next` satisfying
`defectCorrectionStep`. -/
theorem defectCorrectionStep_exists_of_isUnit {n : ℕ}
    {J : Matrix (Fin n) (Fin n) ℝ} (hJ : IsUnit J) (res u_n : Fin n → ℝ) :
    ∃! u_next : Fin n → ℝ, defectCorrectionStep J res u_n u_next :=
  ⟨u_n - J⁻¹ *ᵥ res, (defectCorrectionStep_iff_eq_sub_inv_mulVec hJ res u_n _).mpr rfl,
    fun y hy ↦ (defectCorrectionStep_iff_eq_sub_inv_mulVec hJ res u_n y).mp hy⟩

/-- Uniqueness of `defectCorrectionStep` when `J.det ≠ 0`. -/
theorem defectCorrectionStep_unique_of_det_ne_zero {n : ℕ}
    {J : Matrix (Fin n) (Fin n) ℝ} (hdet : J.det ≠ 0) {res u_n u_next u_next' : Fin n → ℝ}
    (h1 : defectCorrectionStep J res u_n u_next)
    (h2 : defectCorrectionStep J res u_n u_next') : u_next = u_next' := by
  have hJ : IsUnit J := (Matrix.isUnit_iff_isUnit_det J).mpr (Ne.isUnit hdet)
  rw [(defectCorrectionStep_iff_eq_sub_inv_mulVec hJ res u_n u_next).mp h1,
    (defectCorrectionStep_iff_eq_sub_inv_mulVec hJ res u_n u_next').mp h2]

/-- Pseudotime-augmented Jacobian `diag(dtInv) + J`. -/
def pseudotimeJacobian {n : ℕ} (dtInv : Fin n → ℝ) (J : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal dtInv + J
/-- Unfolding definition for `pseudotimeJacobian`. -/
theorem pseudotimeJacobian_def {n : ℕ} (dtInv : Fin n → ℝ) (J : Matrix (Fin n) (Fin n) ℝ) :
    pseudotimeJacobian dtInv J = Matrix.diagonal dtInv + J := by rfl
/-- Simp normal form for `pseudotimeJacobian`. -/
@[simp, grind =]
theorem pseudotimeJacobian_apply {n : ℕ} (dtInv : Fin n → ℝ) (J : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) :
    pseudotimeJacobian dtInv J i j = (if i = j then dtInv i else 0) + J i j := by
  simp [pseudotimeJacobian, Matrix.diagonal_apply]

/-- Zero inverse pseudotime (infinite CFL limit) leaves `J` unchanged. -/
theorem pseudotimeJacobian_zero {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) :
    pseudotimeJacobian 0 J = J := by simp [pseudotimeJacobian]

/-- Implicit defect-correction linearization pairing `Res` with low-order Jacobian
`∂(Res_bar)/∂U`. -/
@[ext]
structure DefectCorrectionLinearization (n : ℕ) where
  /-- Full discrete residual operator `Res(U)`. -/
  residual : (Fin n → ℝ) → (Fin n → ℝ)
  /-- Low-order linearized Jacobian `∂(Res_bar)/∂U` (possibly with pseudotime diagonal). -/
  lowOrderJacobian : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ

namespace DefectCorrectionLinearization

/-- One defect-correction iteration `U^{n+1} = U^n + ΔU` induced by `lin`. -/
def step {n : ℕ} (lin : DefectCorrectionLinearization n) (u_n u_next : Fin n → ℝ) : Prop :=
  defectCorrectionStep (lin.lowOrderJacobian u_n) (lin.residual u_n) u_n u_next

/-- Unfolding definition for `DefectCorrectionLinearization.step`. -/
theorem step_def {n : ℕ} (lin : DefectCorrectionLinearization n) (u_n u_next : Fin n → ℝ) :
    lin.step u_n u_next =
      defectCorrectionStep (lin.lowOrderJacobian u_n) (lin.residual u_n) u_n u_next := by rfl

/-- Unfolding equivalence for `DefectCorrectionLinearization.step`. -/
theorem step_iff {n : ℕ} (lin : DefectCorrectionLinearization n) (u_n u_next : Fin n → ℝ) :
    lin.step u_n u_next ↔
      defectCorrectionStep (lin.lowOrderJacobian u_n) (lin.residual u_n) u_n u_next := by rfl

/-- Fixed-point characterization of `DefectCorrectionLinearization.step`. -/
theorem step_fixedPoint_iff {n : ℕ} (lin : DefectCorrectionLinearization n)
    (u_n : Fin n → ℝ) : lin.step u_n u_n ↔ lin.residual u_n = 0 :=
  defectCorrectionStep_fixedPoint_iff (lin.lowOrderJacobian u_n) (lin.residual u_n) u_n

/-- Unique solvability of `DefectCorrectionLinearization.step` when `lin.lowOrderJacobian u_n`
is invertible. -/
theorem step_exists_of_isUnit {n : ℕ} (lin : DefectCorrectionLinearization n)
    {u_n : Fin n → ℝ} (hJ : IsUnit (lin.lowOrderJacobian u_n)) :
    ∃! u_next : Fin n → ℝ, lin.step u_n u_next :=
  defectCorrectionStep_exists_of_isUnit hJ (lin.residual u_n) u_n

end DefectCorrectionLinearization

attribute [nolint defsWithUnderscore] spatialDiv steadyConservationPDE unitNormal
  MeshFace.leftCell MeshFace.rightCell MeshFace.scaledNormal MeshFace.faceCentroid
  MeshFace.unitNormal BoundaryFace.ownerCell BoundaryFace.scaledNormal BoundaryFace.faceCentroid
  BoundaryFace.unitNormal CellCenteredGrid.Cell CellCenteredGrid.IntFace CellCenteredGrid.BndFace
  CellCenteredGrid.cellFintype CellCenteredGrid.cellDecidableEq CellCenteredGrid.intFaceFintype
  CellCenteredGrid.bndFaceFintype CellCenteredGrid.cellCenter CellCenteredGrid.cellVolume
  CellCenteredGrid.intFace CellCenteredGrid.bndFace CellCenteredGrid.leftCell
  CellCenteredGrid.rightCell CellCenteredGrid.scaledNormal CellCenteredGrid.faceCentroid
  CellCenteredGrid.intUnitNormal CellCenteredGrid.edgeMidpoint CellCenteredGrid.bndOwner
  CellCenteredGrid.bndScaledNormal CellCenteredGrid.bndFaceCentroid CellCenteredGrid.bndUnitNormal
  CellCenteredGrid.isNonInverted CellCenteredGrid.isFaceSkewNonzero
  CellCenteredGrid.isProperlyOriented CellCenteredGrid.isCellClosed fvmCellResidual
  linearReconstruction stateLinearReconstruction solutionJumpAt edgeMidpoint faceCentroidJump
  edgeMidpointJump unreconstructedJump defaultDampingCoeff classicalDampingCoeff
  alphaDampingFaceGrad alphaDampingUnreconFaceGrad arithAvgTemp sutherlandViscosity
  defectCorrectionStep pseudotimeJacobian DefectCorrectionLinearization.residual
  DefectCorrectionLinearization.lowOrderJacobian DefectCorrectionLinearization.step

end Papers.arxiv_2608_17664
