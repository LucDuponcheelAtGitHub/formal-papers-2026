module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoteng Zhang, Xun Wang, Zhijun Shen, Chao
   Yang, "A third-order multi-moment cell-centered Lagrangian scheme for hydrodynamics with an
   accurate 2D nodal solver", arXiv:2605.04660, https://arxiv.org/abs/2605.04660. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Polygon.Quadrilateral
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Planar Quadrilateral Cells, Bilinear Isoparametric Map, and Discrete GCL

Formalization of planar quadrilateral cell geometry on `Polygon (EuclideanSpace ℝ (Fin 2)) 4`,
the bilinear $Q_1$ isoparametric mapping $\Phi : [-1, 1]^2 \to \omega^i$, Jacobian area
integration, and the discrete geometric conservation law (GCL) from Sections 3.1 and 3.3 of
Zhang, Wang, Shen, and Yang, *"A third-order multi-moment cell-centered Lagrangian scheme for
hydrodynamics with an accurate 2D nodal solver"* (`main.tex`).

## Main declarations

- **Quadrilateral cells & normals**:
  `Papers.arxiv_2605_04660.IsoparametricMCV.QuadCell`,
  `Papers.arxiv_2605_04660.IsoparametricMCV.quadOutwardNormal`,
  `Papers.arxiv_2605_04660.IsoparametricMCV.IsPositiveQuad`,
  `Papers.arxiv_2605_04660.IsoparametricMCV.quadCell_edgeVec_eq`,
  `Papers.arxiv_2605_04660.IsoparametricMCV.quadCell_edgeLength_eq`,
  `Papers.arxiv_2605_04660.IsoparametricMCV.quadCell_edgeMidpoint_eq`,
  `Papers.arxiv_2605_04660.IsoparametricMCV.quadCell_signedArea_eq`,
  `Papers.arxiv_2605_04660.IsoparametricMCV.unitSquareQuadCell`,
  `Papers.arxiv_2605_04660.IsoparametricMCV.skewParallelogramQuadCell`,
  `Papers.arxiv_2605_04660.IsoparametricMCV.trapezoidQuadCell`.
- **Isoparametric map & discrete GCL**:
  `Papers.arxiv_2605_04660.IsoparametricMCV.refVertex`,
  `Papers.arxiv_2605_04660.IsoparametricMCV.isoShape`,
  `Papers.arxiv_2605_04660.IsoparametricMCV.isoMap`,
  `Papers.arxiv_2605_04660.IsoparametricMCV.isoJacobian`,
  `Papers.arxiv_2605_04660.IsoparametricMCV.isoJacobianCLM`,
  `Papers.arxiv_2605_04660.IsoparametricMCV.isoJacobianDet`,
  `Papers.arxiv_2605_04660.IsoparametricMCV.hasFDerivAt_isoMap`,
  `Papers.arxiv_2605_04660.IsoparametricMCV.integral_isoJacobianDet_eq_signedArea`,
  `Papers.arxiv_2605_04660.IsoparametricMCV.hasDerivAt_signedArea`,
  `Papers.arxiv_2605_04660.IsoparametricMCV.hasDerivAt_signedArea_of_differentiableAt`.

## Source correspondence

- `main.tex`: Section 3.1 (lines 358–448); Section 3.3 (lines 556–600).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_04660

namespace IsoparametricMCV

open MeasureTheory intervalIntegral EuclideanGeometry
open scoped Matrix EuclideanGeometry

private lemma inner_e2 (u v : EuclideanSpace ℝ (Fin 2)) : inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
private lemma norm_sq_e2 (u : EuclideanSpace ℝ (Fin 2)) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]; simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
private lemma norm_toLp2_swap_neg (a b : ℝ) :
    ‖WithLp.toLp 2 ![b, -a]‖ = ‖WithLp.toLp 2 ![a, b]‖ := by
  have hsq : ‖WithLp.toLp 2 ![b, -a]‖ ^ 2 = ‖WithLp.toLp 2 ![a, b]‖ ^ 2 := by
    simp only [norm_sq_e2, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  nlinarith [norm_nonneg (WithLp.toLp 2 ![b, -a]), norm_nonneg (WithLp.toLp 2 ![a, b])]
private lemma e2_eq_toLp2 (u : EuclideanSpace ℝ (Fin 2)) : u = WithLp.toLp 2 ![u 0, u 1] := by
  ext i; fin_cases i <;> rfl
private def coordCLM (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  { toFun := fun ξ ↦ ξ i, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
    cont := (continuous_apply i).comp (PiLp.continuous_ofLp 2 (fun _ : Fin 2 ↦ ℝ)) }
@[simp] private lemma coordCLM_apply (i : Fin 2) (v : EuclideanSpace ℝ (Fin 2)) :
    coordCLM i v = v i := by rfl
private lemma hasFDerivAt_coord (i : Fin 2) (ξ : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun η : EuclideanSpace ℝ (Fin 2) ↦ η i) (coordCLM i) ξ :=
  (coordCLM i).hasFDerivAt
private lemma edge_nonzero_of_coords {u v : EuclideanSpace ℝ (Fin 2)}
    (h : u 0 ≠ v 0 ∨ u 1 ≠ v 1) : 0 < ‖v - u‖ := by
  rw [norm_pos_iff]; intro heq; rcases h with h0 | h1
  · exact h0 (sub_eq_zero.mp (congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) heq)).symm
  · exact h1 (sub_eq_zero.mp (congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) heq)).symm

/-! ### Section 1: Planar Quadrilateral Geometry & Bilinear Isoparametric Map -/

/-- Planar quadrilateral cell modeled on `Polygon (EuclideanSpace ℝ (Fin 2)) 4` with four
cyclically ordered vertices in $\mathbb{R}^2$. -/
abbrev QuadCell := Polygon (EuclideanSpace ℝ (Fin 2)) 4

/-- Cyclic successor `finRotate 4 r = r + 1` on `Fin 4`. -/
theorem finRotate_four_eq_add_one (r : Fin 4) : finRotate 4 r = r + 1 := by
  fin_cases r <;> rfl

/-- Directed edge vector `x_{r+1} - x_r` via `Polygon.edgeVec`. -/
theorem quadCell_edgeVec_eq (c : QuadCell) (r : Fin 4) :
    c.edgeVec r = c (r + 1) - c r := by
  rw [Polygon.edgeVec_def, finRotate_four_eq_add_one, vsub_eq_sub]

/-- Euclidean edge length `‖x_{r+1} - x_r‖` via `Polygon.edgeLength`. -/
theorem quadCell_edgeLength_eq (c : QuadCell) (r : Fin 4) :
    c.edgeLength r = ‖c.edgeVec r‖ := c.edgeLength_eq_norm_edgeVec r

/-- Edge midpoint `\frac{1}{2}(x_r + x_{r+1})` via `Polygon.midpointPolygon ℝ`. -/
theorem quadCell_edgeMidpoint_eq (c : QuadCell) (r : Fin 4) :
    c.midpointPolygon ℝ r = (1 / 2 : ℝ) • (c r + c (r + 1)) := by
  rw [Polygon.midpointPolygon_apply, finRotate_four_eq_add_one, midpoint_eq_smul_add,
    invOf_eq_inv, one_div]

/-- Shoelace signed area `\frac{1}{2} \sum_r (x_{r,0} x_{r+1,1} - x_{r+1,0} x_{r,1})` via
`Polygon.signedArea stdPlaneOrientation`. -/
theorem quadCell_signedArea_eq (c : QuadCell) :
    c.signedArea stdPlaneOrientation =
      (1 / 2 : ℝ) * ∑ r : Fin 4, (c r 0 * c (r + 1) 1 - c (r + 1) 0 * c r 1) := by
  rw [Polygon.signedArea_stdPlaneOrientation_eq_sum_det, inv_eq_one_div]
  congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [finRotate_four_eq_add_one]; ring

/-- Unit outward normal `(\Delta y_r, -\Delta x_r) / L_r` along edge `r` (`0` if length is `0`). -/
def quadOutwardNormal (c : QuadCell) (r : Fin 4) : EuclideanSpace ℝ (Fin 2) :=
  (c.edgeLength r)⁻¹ • WithLp.toLp 2 ![c.edgeVec r 1, -c.edgeVec r 0]

theorem quadOutwardNormal_def (c : QuadCell) (r : Fin 4) :
    quadOutwardNormal c r =
      (c.edgeLength r)⁻¹ • WithLp.toLp 2 ![c.edgeVec r 1, -c.edgeVec r 0] := by rfl

/-- Scaling `quadOutwardNormal` by `edgeLength` recovers the rotated edge vector when nonzero. -/
theorem edgeLength_smul_quadOutwardNormal {c : QuadCell} {r : Fin 4} (hr : c.edgeLength r ≠ 0) :
    c.edgeLength r • quadOutwardNormal c r = WithLp.toLp 2 ![c.edgeVec r 1, -c.edgeVec r 0] := by
  rw [quadOutwardNormal_def, smul_smul, mul_inv_cancel₀ hr, one_smul]

/-- The outward normal has unit Euclidean norm whenever `c.edgeLength r ≠ 0`. -/
theorem norm_quadOutwardNormal {c : QuadCell} {r : Fin 4} (hr : c.edgeLength r ≠ 0) :
    ‖quadOutwardNormal c r‖ = 1 := by
  rw [quadOutwardNormal_def, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_nonneg (c.edgeLength_nonneg r)]
  have hnorm : ‖WithLp.toLp 2 ![c.edgeVec r 1, -c.edgeVec r 0]‖ = c.edgeLength r := by
    rw [norm_toLp2_swap_neg, ← e2_eq_toLp2 (c.edgeVec r), quadCell_edgeLength_eq]
  rw [hnorm, inv_mul_cancel₀ hr]

/-- The outward normal is orthogonal to the directed edge vector. -/
theorem inner_edgeVec_quadOutwardNormal (c : QuadCell) (r : Fin 4) :
    inner ℝ (c.edgeVec r) (quadOutwardNormal c r) = 0 := by
  rw [quadOutwardNormal_def, inner_smul_right, inner_e2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- Positivity predicate for a counterclockwise quadrilateral cell: positive signed area and
strictly positive edge lengths. -/
def IsPositiveQuad (c : QuadCell) : Prop :=
  0 < c.signedArea stdPlaneOrientation ∧ ∀ r : Fin 4, 0 < c.edgeLength r

theorem isPositiveQuad_def (c : QuadCell) :
    IsPositiveQuad c ↔
      0 < c.signedArea stdPlaneOrientation ∧ ∀ r : Fin 4, 0 < c.edgeLength r := by rfl

@[simp, grind =]
theorem isPositiveQuad_iff (c : QuadCell) :
    IsPositiveQuad c ↔
      0 < c.signedArea stdPlaneOrientation ∧ ∀ r : Fin 4, 0 < c.edgeLength r := by rfl

/-! #### Concrete Non-Degenerate Quadrilateral Witnesses -/

/-- The unit square $[0,1]^2$ as a counterclockwise `QuadCell`. -/
def unitSquareQuadCell : QuadCell :=
  ⟨![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0],
     WithLp.toLp 2 ![1, 1], WithLp.toLp 2 ![0, 1]]⟩

/-- A sheared non-orthogonal parallelogram with vertices $(0,0), (2,0), (3,1), (1,1)$. -/
def skewParallelogramQuadCell : QuadCell :=
  ⟨![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![2, 0],
     WithLp.toLp 2 ![3, 1], WithLp.toLp 2 ![1, 1]]⟩

/-- A non-affine trapezoid with vertices $(0,0), (4,0), (3,2), (1,2)$. -/
def trapezoidQuadCell : QuadCell :=
  ⟨![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![4, 0],
     WithLp.toLp 2 ![3, 2], WithLp.toLp 2 ![1, 2]]⟩

theorem signedArea_unitSquareQuadCell : unitSquareQuadCell.signedArea stdPlaneOrientation = 1 := by
  simp only [quadCell_signedArea_eq, unitSquareQuadCell, Fin.sum_univ_four,
    WithLp.ofLp_toLp, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

theorem signedArea_skewParallelogramQuadCell :
    skewParallelogramQuadCell.signedArea stdPlaneOrientation = 2 := by
  simp only [quadCell_signedArea_eq, skewParallelogramQuadCell, Fin.sum_univ_four,
    WithLp.ofLp_toLp, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

theorem signedArea_trapezoidQuadCell : trapezoidQuadCell.signedArea stdPlaneOrientation = 6 := by
  simp only [quadCell_signedArea_eq, trapezoidQuadCell, Fin.sum_univ_four,
    WithLp.ofLp_toLp, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

/-- `unitSquareQuadCell` is a positive quadrilateral. -/
theorem isPositiveQuad_unitSquareQuadCell : IsPositiveQuad unitSquareQuadCell :=
  ⟨by rw [signedArea_unitSquareQuadCell]; norm_num, fun r ↦ by
    rw [quadCell_edgeLength_eq, quadCell_edgeVec_eq]
    fin_cases r <;> (apply edge_nonzero_of_coords; simp [unitSquareQuadCell])⟩

/-- `skewParallelogramQuadCell` is a positive quadrilateral. -/
theorem isPositiveQuad_skewParallelogramQuadCell : IsPositiveQuad skewParallelogramQuadCell :=
  ⟨by rw [signedArea_skewParallelogramQuadCell]; norm_num, fun r ↦ by
    rw [quadCell_edgeLength_eq, quadCell_edgeVec_eq]
    fin_cases r <;> (apply edge_nonzero_of_coords; simp [skewParallelogramQuadCell])⟩

/-- `trapezoidQuadCell` is a positive quadrilateral. -/
theorem isPositiveQuad_trapezoidQuadCell : IsPositiveQuad trapezoidQuadCell :=
  ⟨by rw [signedArea_trapezoidQuadCell]; norm_num, fun r ↦ by
    rw [quadCell_edgeLength_eq, quadCell_edgeVec_eq]
    fin_cases r <;> (apply edge_nonzero_of_coords; simp [trapezoidQuadCell])⟩

/-! #### Reference Square & Bilinear Isoparametric Mapping -/

/-- Counterclockwise vertices of $[-1, 1]^2$: $(-1,-1), (1,-1), (1,1), (-1,1)$. -/
def refVertex : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![-1, -1], WithLp.toLp 2 ![1, -1],
    WithLp.toLp 2 ![1, 1], WithLp.toLp 2 ![-1, 1]]

@[simp] theorem refVertex_zero_0 : refVertex 0 0 = -1 := by simp [refVertex]
@[simp] theorem refVertex_zero_1 : refVertex 0 1 = -1 := by simp [refVertex]
@[simp] theorem refVertex_one_0 : refVertex 1 0 = 1 := by simp [refVertex]
@[simp] theorem refVertex_one_1 : refVertex 1 1 = -1 := by simp [refVertex]
@[simp] theorem refVertex_two_0 : refVertex 2 0 = 1 := by simp [refVertex]
@[simp] theorem refVertex_two_1 : refVertex 2 1 = 1 := by simp [refVertex]
@[simp] theorem refVertex_three_0 : refVertex 3 0 = -1 := by simp [refVertex]
@[simp] theorem refVertex_three_1 : refVertex 3 1 = 1 := by simp [refVertex]

/-- Bilinear $Q_1$ isoparametric shape function $\frac{1}{4}(1 + \xi_r \xi)(1 + \eta_r \eta)$. -/
def isoShape (r : Fin 4) (ξ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 4 : ℝ) * (1 + refVertex r 0 * ξ 0) * (1 + refVertex r 1 * ξ 1)

/-- Bilinear isoparametric mapping $\Phi(\xi, \eta) = \sum_{r=0}^3 \mathrm{isoShape}_r(\xi)\,x_r$
from $[-1, 1]^2$ to quadrilateral `c` (eq. 365). -/
def isoMap (c : QuadCell) (ξ : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  ∑ r : Fin 4, isoShape r ξ • c r

/-- $2 \times 2$ Jacobian matrix $\partial \Phi / \partial \xi$ of `isoMap c` at `ξ`. -/
def isoJacobian (c : QuadCell) (ξ : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if j = 0 then
      ∑ r : Fin 4, ((1 / 4 : ℝ) * refVertex r 0 * (1 + refVertex r 1 * ξ 1)) * c r i
    else
      ∑ r : Fin 4, ((1 / 4 : ℝ) * (1 + refVertex r 0 * ξ 0) * refVertex r 1) * c r i

/-- Continuous linear map corresponding to `isoJacobian c ξ` on `EuclideanSpace ℝ (Fin 2)`. -/
def isoJacobianCLM (c : QuadCell) (ξ : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  { toFun := fun v ↦ WithLp.toLp 2 ((isoJacobian c ξ).mulVec v.ofLp)
    map_add' := fun u v ↦ by ext i; simp [Matrix.mulVec_add]
    map_smul' := fun a v ↦ by ext i; simp [Matrix.mulVec_smul]
    cont := by
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      exact (continuous_const.mul ((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _))).add
        (continuous_const.mul ((continuous_apply 1).comp (PiLp.continuous_ofLp 2 _))) }

/-- Jacobian determinant $\det(\partial \Phi / \partial \xi)$ of `isoMap c` at `ξ`. -/
def isoJacobianDet (c : QuadCell) (ξ : EuclideanSpace ℝ (Fin 2)) : ℝ := (isoJacobian c ξ).det

theorem isoShape_def (r : Fin 4) (ξ : EuclideanSpace ℝ (Fin 2)) :
    isoShape r ξ = (1 / 4 : ℝ) * (1 + refVertex r 0 * ξ 0) * (1 + refVertex r 1 * ξ 1) := by rfl
theorem isoMap_def (c : QuadCell) (ξ : EuclideanSpace ℝ (Fin 2)) :
    isoMap c ξ = ∑ r : Fin 4, isoShape r ξ • c r := by rfl
theorem isoJacobianDet_def (c : QuadCell) (ξ : EuclideanSpace ℝ (Fin 2)) :
    isoJacobianDet c ξ = (isoJacobian c ξ).det := by rfl

theorem isoShape_refVertex (r s : Fin 4) :
    isoShape r (refVertex s) = if r = s then 1 else 0 := by
  fin_cases r <;> fin_cases s <;> simp [isoShape_def] <;> norm_num

@[simp]
theorem isoMap_refVertex (c : QuadCell) (r : Fin 4) : isoMap c (refVertex r) = c r := by
  rw [isoMap_def]; fin_cases r <;> simp [isoShape_refVertex]

@[simp]
theorem isoMap_zero (c : QuadCell) : isoMap c 0 = (1 / 4 : ℝ) • ∑ r : Fin 4, c r := by
  simp only [isoMap_def, isoShape_def, PiLp.zero_apply, mul_zero, add_zero, mul_one,
    Finset.smul_sum]

/-- `isoMap c` maps the midpoint of a reference edge to the midpoint of the physical edge. -/
theorem isoMap_edgeMidpoint (c : QuadCell) (r : Fin 4) :
    isoMap c ((1 / 2 : ℝ) • (refVertex r + refVertex (r + 1))) = c.midpointPolygon ℝ r := by
  rw [isoMap_def, quadCell_edgeMidpoint_eq]
  have h01 : (0 : Fin 4) + 1 = 1 := rfl; have h12 : (1 : Fin 4) + 1 = 2 := rfl
  have h23 : (2 : Fin 4) + 1 = 3 := rfl; have h30 : (3 : Fin 4) + 1 = 0 := rfl
  have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by fin_cases r <;> simp
  ext i; rcases hr with rfl | rfl | rfl | rfl <;>
    · simp only [h01, h12, h23, h30, Fin.sum_univ_four, isoShape_def, PiLp.smul_apply,
        PiLp.add_apply, smul_eq_mul, refVertex_zero_0, refVertex_zero_1, refVertex_one_0,
        refVertex_one_1, refVertex_two_0, refVertex_two_1, refVertex_three_0, refVertex_three_1]
      ring

private lemma hasFDerivAt_isoShape (r : Fin 4) (ξ : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (isoShape r)
      (((1 / 4 : ℝ) * refVertex r 0 * (1 + refVertex r 1 * ξ 1)) • coordCLM 0 +
       ((1 / 4 : ℝ) * (1 + refVertex r 0 * ξ 0) * refVertex r 1) • coordCLM 1) ξ := by
  have h0 := ((hasFDerivAt_coord 0 ξ).const_mul (refVertex r 0)).const_add 1
  have h1 := ((hasFDerivAt_coord 1 ξ).const_mul (refVertex r 1)).const_add 1
  convert (h0.mul h1).const_mul (1 / 4 : ℝ) using 1
  · funext η; simp only [isoShape_def, mul_assoc]; rfl
  · ext v; simp only [add_apply, smul_apply, coordCLM_apply, smul_eq_mul]; ring

/-- Fréchet differentiability of `isoMap c` at `ξ`, with derivative `isoJacobianCLM c ξ`. -/
theorem hasFDerivAt_isoMap (c : QuadCell) (ξ : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (isoMap c) (isoJacobianCLM c ξ) ξ := by
  have hsum : HasFDerivAt (isoMap c) (∑ r : Fin 4,
      (((1 / 4 : ℝ) * refVertex r 0 * (1 + refVertex r 1 * ξ 1)) • coordCLM 0 +
       ((1 / 4 : ℝ) * (1 + refVertex r 0 * ξ 0) * refVertex r 1) • coordCLM 1).smulRight
        (c r)) ξ :=
    HasFDerivAt.fun_sum fun r _ ↦ (hasFDerivAt_isoShape r ξ).smul_const (c r)
  convert hsum using 1; ext v i
  simp only [isoJacobianCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
    WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, Fin.sum_univ_two, isoJacobian, Matrix.of_apply,
    ContinuousLinearMap.smulRight_apply, add_apply, smul_apply, coordCLM_apply, smul_eq_mul,
    Fin.sum_univ_four]
  fin_cases i <;>
    · simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul]; ring

/-- Exact affine expansion of `isoJacobianDet c` in $(\xi_0, \xi_1)$: the $\xi_0 \xi_1$ term
cancels identically. -/
theorem isoJacobianDet_eq_affine (c : QuadCell) (ξ : EuclideanSpace ℝ (Fin 2)) :
    isoJacobianDet c ξ = isoJacobianDet c 0 +
      (isoJacobianDet c (WithLp.toLp 2 ![1, 0]) - isoJacobianDet c 0) * ξ 0 +
      (isoJacobianDet c (WithLp.toLp 2 ![0, 1]) - isoJacobianDet c 0) * ξ 1 := by
  simp only [isoJacobianDet_def, Matrix.det_fin_two, isoJacobian, Matrix.of_apply, Fin.isValue,
    Fin.reduceEq, ↓reduceIte, Fin.sum_univ_four, PiLp.zero_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, refVertex_zero_0, refVertex_zero_1, refVertex_one_0, refVertex_one_1,
    refVertex_two_0, refVertex_two_1, refVertex_three_0, refVertex_three_1]; ring

/-- The center Jacobian determinant satisfies $4\,J_c(0) = \mathrm{signedArea}(c)$. -/
theorem four_mul_isoJacobianDet_zero (c : QuadCell) :
    4 * isoJacobianDet c 0 = c.signedArea stdPlaneOrientation := by
  have h01 : (0 : Fin 4) + 1 = 1 := rfl; have h12 : (1 : Fin 4) + 1 = 2 := rfl
  have h23 : (2 : Fin 4) + 1 = 3 := rfl; have h30 : (3 : Fin 4) + 1 = 0 := rfl
  simp only [isoJacobianDet_def, Matrix.det_fin_two, isoJacobian, Matrix.of_apply, Fin.isValue,
    Fin.reduceEq, ↓reduceIte, Fin.sum_univ_four, PiLp.zero_apply, quadCell_signedArea_eq,
    h01, h12, h23, h30, refVertex_zero_0, refVertex_zero_1, refVertex_one_0, refVertex_one_1,
    refVertex_two_0, refVertex_two_1, refVertex_three_0, refVertex_three_1]; ring

/-- Double integral of `isoJacobianDet c` over $[-1, 1]^2$ equals
$4\,\mathrm{isoJacobianDet}(c, 0)$. -/
theorem integral_isoJacobianDet (c : QuadCell) :
    ∫ ξ in (-1 : ℝ)..1, ∫ η in (-1 : ℝ)..1, isoJacobianDet c (WithLp.toLp 2 ![ξ, η]) =
      4 * isoJacobianDet c 0 := by
  set a0 := isoJacobianDet c 0
  set a1 := isoJacobianDet c (WithLp.toLp 2 ![1, 0]) - isoJacobianDet c 0
  set a2 := isoJacobianDet c (WithLp.toLp 2 ![0, 1]) - isoJacobianDet c 0
  have hinner : ∀ ξ : ℝ,
      ∫ η in (-1 : ℝ)..1, isoJacobianDet c (WithLp.toLp 2 ![ξ, η]) = 2 * (a0 + a1 * ξ) := by
    intro ξ
    rw [show (fun η : ℝ ↦ isoJacobianDet c (WithLp.toLp 2 ![ξ, η])) = fun η ↦
        (a0 + a1 * ξ) + a2 * η from funext fun η ↦ by
      rw [isoJacobianDet_eq_affine]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, a0, a1, a2],
      integral_add intervalIntegrable_const (intervalIntegrable_id.const_mul a2),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
    norm_num
  simp_rw [hinner, intervalIntegral.integral_const_mul]
  rw [integral_add intervalIntegrable_const (intervalIntegrable_id.const_mul a1),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
  norm_num; ring

/-- Exact area integral over $[-1, 1]^2$:
$\int_{-1}^1 \int_{-1}^1 J(\xi, \eta)\,d\eta\,d\xi = \mathrm{signedArea}(c)$. -/
theorem integral_isoJacobianDet_eq_signedArea (c : QuadCell) :
    ∫ ξ in (-1 : ℝ)..1, ∫ η in (-1 : ℝ)..1, isoJacobianDet c (WithLp.toLp 2 ![ξ, η]) =
      c.signedArea stdPlaneOrientation := by
  rw [integral_isoJacobianDet, four_mul_isoJacobianDet_zero]

/-- Closed-form non-constant Jacobian determinant of `trapezoidQuadCell`. -/
theorem isoJacobianDet_trapezoidQuadCell (ξ : EuclideanSpace ℝ (Fin 2)) :
    isoJacobianDet trapezoidQuadCell ξ = 3 / 2 - (1 / 2 : ℝ) * ξ 1 := by
  simp only [isoJacobianDet_def, Matrix.det_fin_two, isoJacobian, Matrix.of_apply, Fin.isValue,
    Fin.reduceEq, ↓reduceIte, Fin.sum_univ_four, trapezoidQuadCell,
    WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, refVertex_zero_0, refVertex_zero_1,
    refVertex_one_0, refVertex_one_1, refVertex_two_0, refVertex_two_1,
    refVertex_three_0, refVertex_three_1]; norm_num; ring

/-- `trapezoidQuadCell` has genuinely non-constant Jacobian determinant. -/
theorem isoJacobianDet_trapezoidQuadCell_nonconst :
    isoJacobianDet trapezoidQuadCell (WithLp.toLp 2 ![0, 1]) ≠
      isoJacobianDet trapezoidQuadCell 0 := by simp [isoJacobianDet_trapezoidQuadCell]

/-! #### Discrete Geometric Conservation Law (GCL) -/

/-- Discrete Geometric Conservation Law (Section 3.3, eqs. 559 and 598): for any differentiable
vertex trajectory $x(s, r)$ with velocities $v_r = \dot{x}(t, r)$ and nonzero edges at $t$,
$\frac{d}{dt}\mathrm{signedArea}(x(t)) =
\frac{1}{2}\sum_{r=0}^3 L_r \langle v_r + v_{r+1}, n_r \rangle$. -/
theorem hasDerivAt_signedArea
    {x : ℝ → Fin 4 → EuclideanSpace ℝ (Fin 2)} {v : Fin 4 → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hx : ∀ r : Fin 4, HasDerivAt (fun s ↦ x s r) (v r) t)
    (hedge : ∀ r : Fin 4, (⟨x t⟩ : QuadCell).edgeLength r ≠ 0) :
    HasDerivAt (fun s ↦ (⟨x s⟩ : QuadCell).signedArea stdPlaneOrientation)
      ((1 / 2 : ℝ) * ∑ r : Fin 4, (⟨x t⟩ : QuadCell).edgeLength r *
        inner ℝ (v r + v (r + 1)) (quadOutwardNormal ⟨x t⟩ r)) t := by
  have hcoord : ∀ (r : Fin 4) (j : Fin 2), HasDerivAt (fun s ↦ x s r j) (v r j) t :=
    fun r j ↦ (coordCLM j).hasFDerivAt.comp_hasDerivAt t (hx r)
  have hterm : ∀ r : Fin 4, HasDerivAt (fun s ↦ x s r 0 * x s (r + 1) 1 - x s (r + 1) 0 * x s r 1)
      ((v r 0 * x t (r + 1) 1 + x t r 0 * v (r + 1) 1) -
        (v (r + 1) 0 * x t r 1 + x t (r + 1) 0 * v r 1)) t :=
    fun r ↦ ((hcoord r 0).mul (hcoord (r + 1) 1)).sub ((hcoord (r + 1) 0).mul (hcoord r 1))
  have hsum : HasDerivAt (fun s ↦ (⟨x s⟩ : QuadCell).signedArea stdPlaneOrientation)
      ((1 / 2 : ℝ) * ∑ r : Fin 4, ((v r 0 * x t (r + 1) 1 + x t r 0 * v (r + 1) 1) -
        (v (r + 1) 0 * x t r 1 + x t (r + 1) 0 * v r 1))) t := by
    simpa only [quadCell_signedArea_eq] using
      (HasDerivAt.fun_sum fun r _ ↦ hterm r).const_mul (1 / 2 : ℝ)
  convert hsum using 2
  have hL : ∀ r : Fin 4, (⟨x t⟩ : QuadCell).edgeLength r *
      inner ℝ (v r + v (r + 1)) (quadOutwardNormal ⟨x t⟩ r) = inner ℝ (v r + v (r + 1))
      (WithLp.toLp 2 ![(⟨x t⟩ : QuadCell).edgeVec r 1, -(⟨x t⟩ : QuadCell).edgeVec r 0]) :=
    fun r ↦ by rw [← inner_smul_right, edgeLength_smul_quadOutwardNormal (hedge r)]
  have h01 : (0 : Fin 4) + 1 = 1 := rfl; have h12 : (1 : Fin 4) + 1 = 2 := rfl
  have h23 : (2 : Fin 4) + 1 = 3 := rfl; have h30 : (3 : Fin 4) + 1 = 0 := rfl
  simp_rw [hL, inner_e2, quadCell_edgeVec_eq]
  simp only [Fin.sum_univ_four, PiLp.add_apply, PiLp.sub_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, h01, h12, h23, h30]; ring

/-- Derivative-function formulation of the Discrete Geometric Conservation Law using `deriv`. -/
theorem hasDerivAt_signedArea_of_differentiableAt {x : ℝ → Fin 4 → EuclideanSpace ℝ (Fin 2)}
    {t : ℝ} (hdiff : ∀ r : Fin 4, DifferentiableAt ℝ (fun s ↦ x s r) t)
    (hedge : ∀ r : Fin 4, (⟨x t⟩ : QuadCell).edgeLength r ≠ 0) :
    HasDerivAt (fun s ↦ (⟨x s⟩ : QuadCell).signedArea stdPlaneOrientation)
      ((1 / 2 : ℝ) * ∑ r : Fin 4, (⟨x t⟩ : QuadCell).edgeLength r *
        inner ℝ (deriv (fun s ↦ x s r) t + deriv (fun s ↦ x s (r + 1)) t)
          (quadOutwardNormal ⟨x t⟩ r)) t :=
  hasDerivAt_signedArea (fun r ↦ (hdiff r).hasDerivAt) hedge

end IsoparametricMCV

end Papers.arxiv_2605_04660

end
