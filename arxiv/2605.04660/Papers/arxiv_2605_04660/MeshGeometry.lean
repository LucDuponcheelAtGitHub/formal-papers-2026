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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2605_04660.IsoparametricCell

import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Uniformly Refined Mesh Geometry and Planar Rotations

Formalization of planar $90^\circ$ rotations, coordinate regularity helpers, and the uniformly
refined quadrilateral mesh $M_h$ on `QuadCell := Polygon (EuclideanSpace ℝ (Fin 2)) 4` from
Appendix A of Zhang, Wang, Shen, and Yang, *"A third-order multi-moment cell-centered Lagrangian
scheme for hydrodynamics with an accurate 2D nodal solver"*
(`main.tex`, lines 2431–2452).

## Main declarations

- **Coordinate projections & local regularity**:
  `Papers.arxiv_2605_04660.LagrangianMCV.coordCLM`,
  `Papers.arxiv_2605_04660.LagrangianMCV.contDiff_coord`,
  `Papers.arxiv_2605_04660.LagrangianMCV.contDiff_toLp2`,
  `Papers.arxiv_2605_04660.LagrangianMCV.contDiffAt_nbhd_ball`.
- **Planar rotations & mesh geometry**:
  `Papers.arxiv_2605_04660.LagrangianMCV.rotNeg90`,
  `Papers.arxiv_2605_04660.LagrangianMCV.rot90`,
  `Papers.arxiv_2605_04660.LagrangianMCV.meshNode`,
  `Papers.arxiv_2605_04660.LagrangianMCV.meshEdgeVecX`,
  `Papers.arxiv_2605_04660.LagrangianMCV.meshEdgeVecY`,
  `Papers.arxiv_2605_04660.LagrangianMCV.meshEdgeLenX`,
  `Papers.arxiv_2605_04660.LagrangianMCV.meshEdgeLenY`,
  `Papers.arxiv_2605_04660.LagrangianMCV.meshEdgeMidX`,
  `Papers.arxiv_2605_04660.LagrangianMCV.meshEdgeMidY`,
  `Papers.arxiv_2605_04660.LagrangianMCV.meshEdgeNormalX`,
  `Papers.arxiv_2605_04660.LagrangianMCV.meshEdgeNormalY`,
  `Papers.arxiv_2605_04660.LagrangianMCV.meshCell`,
  `Papers.arxiv_2605_04660.LagrangianMCV.norm_meshEdgeNormalX_le_one`,
  `Papers.arxiv_2605_04660.LagrangianMCV.norm_meshEdgeNormalY_le_one`,
  `Papers.arxiv_2605_04660.LagrangianMCV.meshCell_signedArea_eq_cross`.

## Source correspondence

- `main.tex`: Appendix A (lines 2431–2452).

## Formalization Notes

None (the smooth-homeomorphism singularity counterexample is in `MeshAsymptotics.lean`).
-/

public section

noncomputable section

namespace Papers.arxiv_2605_04660

namespace LagrangianMCV

open EuclideanGeometry IsoparametricMCV
open scoped ContDiff EuclideanGeometry

private lemma inner_e2 (u v : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

private lemma norm_sq_e2 (u : EuclideanSpace ℝ (Fin 2)) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]; simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

/-- Continuous linear coordinate projection on `EuclideanSpace ℝ (Fin 2)`. -/
@[expose]
def coordCLM (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).toContinuousLinearMap

@[simp] theorem coordCLM_apply (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    coordCLM i x = x i := by rfl

/-- Coordinate projections on `EuclideanSpace ℝ (Fin 2)` are $C^\infty$. -/
theorem contDiff_coord (i : Fin 2) :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) :=
  (coordCLM i).contDiff

/-- Pairwise $C^\infty$ regularity into `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_toLp2 {f₀ f₁ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf₀ : ContDiff ℝ ∞ f₀) (hf₁ : ContDiff ℝ ∞ f₁) :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 ![f₀ x, f₁ x]) := by
  have hpi : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ ![f₀ x, f₁ x]) :=
    contDiff_pi.2 fun i ↦ by fin_cases i <;> [exact hf₀; exact hf₁]
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.contDiff.comp hpi

/-- Local ball extraction from `ContDiffAt`. -/
theorem contDiffAt_nbhd_ball {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {p : E} {n : ℕ}
    (hf : ContDiffAt ℝ n f p) : ∃ r > 0, ContDiffOn ℝ n f (Metric.ball p r) := by
  obtain ⟨U, hU, hCU⟩ := hf.contDiffOn (m := n) le_rfl (by simp)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU; exact ⟨r, hr, hCU.mono hball⟩

/-! ### Section 1: Planar Rotations and Uniformly Refined Quadrilateral Mesh -/

section MeshGeometry

/-- Clockwise $90^\circ$ planar rotation `(v_0, v_1) ↦ (v_1, -v_0)` matching
`quadOutwardNormal`. -/
def rotNeg90 (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![v 1, -v 0]

/-- Counterclockwise $90^\circ$ planar rotation `(v_0, v_1) ↦ (-v_1, v_0)` inverse to
`rotNeg90`. -/
def rot90 (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-v 1, v 0]

theorem rotNeg90_def (v : EuclideanSpace ℝ (Fin 2)) :
    rotNeg90 v = WithLp.toLp 2 ![v 1, -v 0] := by rfl
theorem rot90_def (v : EuclideanSpace ℝ (Fin 2)) :
    rot90 v = WithLp.toLp 2 ![-v 1, v 0] := by rfl
@[simp, grind =] theorem rotNeg90_zero : rotNeg90 0 = 0 := by
  ext i; fin_cases i <;> simp [rotNeg90_def]
@[simp, grind =] theorem rot90_zero : rot90 0 = 0 := by
  ext i; fin_cases i <;> simp [rot90_def]
@[simp, grind =] theorem rotNeg90_neg (v : EuclideanSpace ℝ (Fin 2)) :
    rotNeg90 (-v) = -rotNeg90 v := by ext i; fin_cases i <;> simp [rotNeg90_def]
@[simp, grind =] theorem rot90_neg (v : EuclideanSpace ℝ (Fin 2)) :
    rot90 (-v) = -rot90 v := by ext i; fin_cases i <;> simp [rot90_def]
@[simp, grind =] theorem rotNeg90_add (u v : EuclideanSpace ℝ (Fin 2)) :
    rotNeg90 (u + v) = rotNeg90 u + rotNeg90 v := by
  ext i; fin_cases i <;> simp [rotNeg90_def, add_comm]
@[simp, grind =] theorem rot90_add (u v : EuclideanSpace ℝ (Fin 2)) :
    rot90 (u + v) = rot90 u + rot90 v := by
  ext i; fin_cases i <;> simp [rot90_def, add_comm]
@[simp, grind =] theorem rotNeg90_sub (u v : EuclideanSpace ℝ (Fin 2)) :
    rotNeg90 (u - v) = rotNeg90 u - rotNeg90 v := by
  ext i; fin_cases i <;> simp [rotNeg90_def, sub_eq_add_neg, add_comm]
@[simp, grind =] theorem rot90_sub (u v : EuclideanSpace ℝ (Fin 2)) :
    rot90 (u - v) = rot90 u - rot90 v := by
  ext i; fin_cases i <;> simp [rot90_def, sub_eq_add_neg, add_comm]
@[simp, grind =] theorem rotNeg90_smul (c : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    rotNeg90 (c • v) = c • rotNeg90 v := by ext i; fin_cases i <;> simp [rotNeg90_def]
@[simp, grind =] theorem rot90_smul (c : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    rot90 (c • v) = c • rot90 v := by ext i; fin_cases i <;> simp [rot90_def]
@[simp, grind =] theorem rot90_rotNeg90 (v : EuclideanSpace ℝ (Fin 2)) :
    rot90 (rotNeg90 v) = v := by ext i; fin_cases i <;> simp [rot90_def, rotNeg90_def]
@[simp, grind =] theorem rotNeg90_rot90 (v : EuclideanSpace ℝ (Fin 2)) :
    rotNeg90 (rot90 v) = v := by ext i; fin_cases i <;> simp [rot90_def, rotNeg90_def]
@[simp, grind =] theorem norm_rotNeg90 (v : EuclideanSpace ℝ (Fin 2)) :
    ‖rotNeg90 v‖ = ‖v‖ := by
  have hsq : ‖rotNeg90 v‖ ^ 2 = ‖v‖ ^ 2 := by
    simp only [norm_sq_e2, rotNeg90_def, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  nlinarith [norm_nonneg (rotNeg90 v), norm_nonneg v]
@[simp, grind =] theorem norm_rot90 (v : EuclideanSpace ℝ (Fin 2)) : ‖rot90 v‖ = ‖v‖ := by
  have hsq : ‖rot90 v‖ ^ 2 = ‖v‖ ^ 2 := by
    simp only [norm_sq_e2, rot90_def, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  nlinarith [norm_nonneg (rot90 v), norm_nonneg v]
@[simp, grind =] theorem inner_self_rotNeg90 (v : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ v (rotNeg90 v) = 0 := by
  rw [inner_e2, rotNeg90_def]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- Mesh vertex `x_{k, l} = φ(p + (k h) e₀ + (l h) e₁)` on the uniformly refined grid `M_h`. -/
@[expose]
def meshNode (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) (k l : ℤ) (h : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  φ (p + ((k : ℝ) * h) • EuclideanSpace.single 0 1 +
    ((l : ℝ) * h) • EuclideanSpace.single 1 1)
/-- Directed horizontal edge vector `x_{k+1, l} - x_{k, l}`. -/
@[expose]
def meshEdgeVecX (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) (k l : ℤ) (h : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  meshNode φ p (k + 1) l h - meshNode φ p k l h
/-- Directed vertical edge vector `x_{k, l+1} - x_{k, l}`. -/
@[expose]
def meshEdgeVecY (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) (k l : ℤ) (h : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  meshNode φ p k (l + 1) h - meshNode φ p k l h
/-- Euclidean length `L_{k+1/2, l} = ‖x_{k+1, l} - x_{k, l}‖` of a horizontal edge. -/
@[expose]
def meshEdgeLenX (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) (k l : ℤ) (h : ℝ) : ℝ :=
  ‖meshEdgeVecX φ p k l h‖
/-- Euclidean length `L_{k, l+1/2} = ‖x_{k, l+1} - x_{k, l}‖` of a vertical edge. -/
@[expose]
def meshEdgeLenY (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) (k l : ℤ) (h : ℝ) : ℝ :=
  ‖meshEdgeVecY φ p k l h‖
/-- Midpoint `x_{k+1/2, l} = (1 / 2) • (x_{k, l} + x_{k+1, l})` of a horizontal edge. -/
def meshEdgeMidX (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) (k l : ℤ) (h : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (1 / 2 : ℝ) • (meshNode φ p k l h + meshNode φ p (k + 1) l h)
/-- Midpoint `x_{k, l+1/2} = (1 / 2) • (x_{k, l} + x_{k, l+1})` of a vertical edge. -/
def meshEdgeMidY (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) (k l : ℤ) (h : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (1 / 2 : ℝ) • (meshNode φ p k l h + meshNode φ p k (l + 1) h)
/-- Unit normal `n_{k+1/2, l}` obtained by rotating `meshEdgeVecX` clockwise by $90^\circ$ and
normalizing (`0` when edge length is `0`). -/
@[expose]
def meshEdgeNormalX (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) (k l : ℤ) (h : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (meshEdgeLenX φ p k l h)⁻¹ • rotNeg90 (meshEdgeVecX φ p k l h)
/-- Unit normal `n_{k, l+1/2}` obtained by rotating `meshEdgeVecY` clockwise by $90^\circ$ and
normalizing (`0` when edge length is `0`). -/
@[expose]
def meshEdgeNormalY (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) (k l : ℤ) (h : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (meshEdgeLenY φ p k l h)⁻¹ • rotNeg90 (meshEdgeVecY φ p k l h)
/-- Quadrilateral mesh cell `ω_{k, l}(h)` with counterclockwise vertices
`x_{k, l}`, `x_{k+1, l}`, `x_{k+1, l+1}`, `x_{k, l+1}`. -/
def meshCell (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) (k l : ℤ) (h : ℝ) : QuadCell :=
  ⟨![meshNode φ p k l h, meshNode φ p (k + 1) l h,
     meshNode φ p (k + 1) (l + 1) h, meshNode φ p k (l + 1) h]⟩

theorem meshNode_def (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) (k l : ℤ) (h : ℝ) :
    meshNode φ p k l h = φ (p + ((k : ℝ) * h) • EuclideanSpace.single 0 1 +
      ((l : ℝ) * h) • EuclideanSpace.single 1 1) := by rfl
theorem meshEdgeVecX_def (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) (k l : ℤ) (h : ℝ) :
    meshEdgeVecX φ p k l h = meshNode φ p (k + 1) l h - meshNode φ p k l h := by rfl
theorem meshEdgeVecY_def (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) (k l : ℤ) (h : ℝ) :
    meshEdgeVecY φ p k l h = meshNode φ p k (l + 1) h - meshNode φ p k l h := by rfl
theorem meshEdgeLenX_def (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) (k l : ℤ) (h : ℝ) :
    meshEdgeLenX φ p k l h = ‖meshEdgeVecX φ p k l h‖ := by rfl
theorem meshEdgeLenY_def (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) (k l : ℤ) (h : ℝ) :
    meshEdgeLenY φ p k l h = ‖meshEdgeVecY φ p k l h‖ := by rfl
theorem meshEdgeMidX_def (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) (k l : ℤ) (h : ℝ) :
    meshEdgeMidX φ p k l h =
      (1 / 2 : ℝ) • (meshNode φ p k l h + meshNode φ p (k + 1) l h) := by rfl
theorem meshEdgeMidY_def (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) (k l : ℤ) (h : ℝ) :
    meshEdgeMidY φ p k l h =
      (1 / 2 : ℝ) • (meshNode φ p k l h + meshNode φ p k (l + 1) h) := by rfl
theorem meshEdgeNormalX_def (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) (k l : ℤ) (h : ℝ) :
    meshEdgeNormalX φ p k l h =
      (meshEdgeLenX φ p k l h)⁻¹ • rotNeg90 (meshEdgeVecX φ p k l h) := by rfl
theorem meshEdgeNormalY_def (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) (k l : ℤ) (h : ℝ) :
    meshEdgeNormalY φ p k l h =
      (meshEdgeLenY φ p k l h)⁻¹ • rotNeg90 (meshEdgeVecY φ p k l h) := by rfl
theorem meshCell_def (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) (k l : ℤ) (h : ℝ) :
    meshCell φ p k l h = ⟨![meshNode φ p k l h, meshNode φ p (k + 1) l h,
      meshNode φ p (k + 1) (l + 1) h, meshNode φ p k (l + 1) h]⟩ := by rfl
@[simp, grind =] theorem meshNode_zero (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) (k l : ℤ) : meshNode φ p k l 0 = φ p := by simp [meshNode_def]
@[simp, grind =] theorem meshEdgeVecX_zero
    (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) (k l : ℤ) : meshEdgeVecX φ p k l 0 = 0 := by
  simp [meshEdgeVecX_def]
@[simp, grind =] theorem meshEdgeVecY_zero
    (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) (k l : ℤ) : meshEdgeVecY φ p k l 0 = 0 := by
  simp [meshEdgeVecY_def]
@[simp, grind =] theorem meshEdgeLenX_zero
    (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) (k l : ℤ) : meshEdgeLenX φ p k l 0 = 0 := by
  simp [meshEdgeLenX_def]
@[simp, grind =] theorem meshEdgeLenY_zero
    (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) (k l : ℤ) : meshEdgeLenY φ p k l 0 = 0 := by
  simp [meshEdgeLenY_def]
@[simp, grind =] theorem meshEdgeMidX_zero
    (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) (k l : ℤ) : meshEdgeMidX φ p k l 0 = φ p := by
  simp only [meshEdgeMidX_def, meshNode_zero, ← two_smul ℝ (φ p), smul_smul]; norm_num
@[simp, grind =] theorem meshEdgeMidY_zero
    (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) (k l : ℤ) : meshEdgeMidY φ p k l 0 = φ p := by
  simp only [meshEdgeMidY_def, meshNode_zero, ← two_smul ℝ (φ p), smul_smul]; norm_num
@[simp, grind =] theorem meshEdgeNormalX_zero
    (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (p : EuclideanSpace ℝ (Fin 2))
    (k l : ℤ) : meshEdgeNormalX φ p k l 0 = 0 := by simp [meshEdgeNormalX_def]
@[simp, grind =] theorem meshEdgeNormalY_zero
    (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (p : EuclideanSpace ℝ (Fin 2))
    (k l : ℤ) : meshEdgeNormalY φ p k l 0 = 0 := by simp [meshEdgeNormalY_def]

private lemma norm_inv_smul_rotNeg90_le_one (v : EuclideanSpace ℝ (Fin 2)) :
    ‖‖v‖⁻¹ • rotNeg90 v‖ ≤ 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg v), norm_rotNeg90]
  by_cases hv : ‖v‖ = 0 <;> simp [hv]

theorem norm_meshEdgeNormalX_le_one (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) (k l : ℤ) (h : ℝ) : ‖meshEdgeNormalX φ p k l h‖ ≤ 1 := by
  simpa only [meshEdgeNormalX_def, meshEdgeLenX_def] using norm_inv_smul_rotNeg90_le_one _

theorem norm_meshEdgeNormalY_le_one (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) (k l : ℤ) (h : ℝ) : ‖meshEdgeNormalY φ p k l h‖ ≤ 1 := by
  simpa only [meshEdgeNormalY_def, meshEdgeLenY_def] using norm_inv_smul_rotNeg90_le_one _

@[simp] theorem meshCell_vertex_zero (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) (k l : ℤ) (h : ℝ) :
    (meshCell φ p k l h) 0 = meshNode φ p k l h := by rfl
@[simp] theorem meshCell_vertex_one (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) (k l : ℤ) (h : ℝ) :
    (meshCell φ p k l h) 1 = meshNode φ p (k + 1) l h := by rfl
@[simp] theorem meshCell_vertex_two (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) (k l : ℤ) (h : ℝ) :
    (meshCell φ p k l h) 2 = meshNode φ p (k + 1) (l + 1) h := by rfl
@[simp] theorem meshCell_vertex_three (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) (k l : ℤ) (h : ℝ) :
    (meshCell φ p k l h) 3 = meshNode φ p k (l + 1) h := by rfl

@[simp] theorem meshCell_edgeVec_zero (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) (k l : ℤ) (h : ℝ) :
    (meshCell φ p k l h).edgeVec 0 = meshEdgeVecX φ p k l h := by
  rw [quadCell_edgeVec_eq]; rfl
@[simp] theorem meshCell_edgeVec_one (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) (k l : ℤ) (h : ℝ) :
    (meshCell φ p k l h).edgeVec 1 = meshEdgeVecY φ p (k + 1) l h := by
  rw [quadCell_edgeVec_eq]; rfl
@[simp] theorem meshCell_edgeVec_two (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) (k l : ℤ) (h : ℝ) :
    (meshCell φ p k l h).edgeVec 2 = -meshEdgeVecX φ p k (l + 1) h := by
  rw [quadCell_edgeVec_eq, meshEdgeVecX_def]
  change meshNode φ p k (l + 1) h - meshNode φ p (k + 1) (l + 1) h =
    -(meshNode φ p (k + 1) (l + 1) h - meshNode φ p k (l + 1) h)
  abel
@[simp] theorem meshCell_edgeVec_three (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) (k l : ℤ) (h : ℝ) :
    (meshCell φ p k l h).edgeVec 3 = -meshEdgeVecY φ p k l h := by
  rw [quadCell_edgeVec_eq, meshEdgeVecY_def]
  change meshNode φ p k l h - meshNode φ p k (l + 1) h =
    -(meshNode φ p k (l + 1) h - meshNode φ p k l h)
  abel

@[simp] theorem meshCell_edgeLength_zero
    (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) (k l : ℤ) (h : ℝ) :
    (meshCell φ p k l h).edgeLength 0 = meshEdgeLenX φ p k l h := by
  rw [quadCell_edgeLength_eq, meshCell_edgeVec_zero]; rfl
@[simp] theorem meshCell_edgeLength_one (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) (k l : ℤ) (h : ℝ) :
    (meshCell φ p k l h).edgeLength 1 = meshEdgeLenY φ p (k + 1) l h := by
  rw [quadCell_edgeLength_eq, meshCell_edgeVec_one]; rfl
@[simp] theorem meshCell_edgeLength_two (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) (k l : ℤ) (h : ℝ) :
    (meshCell φ p k l h).edgeLength 2 = meshEdgeLenX φ p k (l + 1) h := by
  rw [quadCell_edgeLength_eq, meshCell_edgeVec_two, norm_neg]; rfl
@[simp] theorem meshCell_edgeLength_three
    (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) (k l : ℤ) (h : ℝ) :
    (meshCell φ p k l h).edgeLength 3 = meshEdgeLenY φ p k l h := by
  rw [quadCell_edgeLength_eq, meshCell_edgeVec_three, norm_neg]; rfl

theorem meshCell_edgeMidpoint_zero
    (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) (k l : ℤ) (h : ℝ) :
    (meshCell φ p k l h).midpointPolygon ℝ 0 = meshEdgeMidX φ p k l h := by
  rw [quadCell_edgeMidpoint_eq]; rfl
theorem meshCell_edgeMidpoint_one
    (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) (k l : ℤ) (h : ℝ) :
    (meshCell φ p k l h).midpointPolygon ℝ 1 = meshEdgeMidY φ p (k + 1) l h := by
  rw [quadCell_edgeMidpoint_eq]; rfl
theorem meshCell_edgeMidpoint_two
    (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) (k l : ℤ) (h : ℝ) :
    (meshCell φ p k l h).midpointPolygon ℝ 2 = meshEdgeMidX φ p k (l + 1) h := by
  rw [quadCell_edgeMidpoint_eq, meshEdgeMidX_def]
  change (1 / 2 : ℝ) • (meshNode φ p (k + 1) (l + 1) h + meshNode φ p k (l + 1) h) =
    (1 / 2 : ℝ) • (meshNode φ p k (l + 1) h + meshNode φ p (k + 1) (l + 1) h)
  rw [add_comm]
theorem meshCell_edgeMidpoint_three
    (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (p : EuclideanSpace ℝ (Fin 2))
    (k l : ℤ) (h : ℝ) :
    (meshCell φ p k l h).midpointPolygon ℝ 3 = meshEdgeMidY φ p k l h := by
  rw [quadCell_edgeMidpoint_eq, meshEdgeMidY_def]
  change (1 / 2 : ℝ) • (meshNode φ p k (l + 1) h + meshNode φ p k l h) =
    (1 / 2 : ℝ) • (meshNode φ p k l h + meshNode φ p k (l + 1) h)
  rw [add_comm]

@[simp] theorem meshCell_outwardNormal_zero
    (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (p : EuclideanSpace ℝ (Fin 2))
    (k l : ℤ) (h : ℝ) :
    quadOutwardNormal (meshCell φ p k l h) 0 = meshEdgeNormalX φ p k l h := by
  rw [quadOutwardNormal_def, meshCell_edgeLength_zero, meshCell_edgeVec_zero]
  rfl
@[simp] theorem meshCell_outwardNormal_one
    (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (p : EuclideanSpace ℝ (Fin 2))
    (k l : ℤ) (h : ℝ) :
    quadOutwardNormal (meshCell φ p k l h) 1 = meshEdgeNormalY φ p (k + 1) l h := by
  rw [quadOutwardNormal_def, meshCell_edgeLength_one, meshCell_edgeVec_one]
  rfl
@[simp] theorem meshCell_outwardNormal_two
    (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (p : EuclideanSpace ℝ (Fin 2))
    (k l : ℤ) (h : ℝ) :
    quadOutwardNormal (meshCell φ p k l h) 2 = -meshEdgeNormalX φ p k (l + 1) h := by
  rw [quadOutwardNormal_def, meshCell_edgeLength_two, meshCell_edgeVec_two,
    meshEdgeNormalX_def, rotNeg90_def]
  ext i; fin_cases i <;> simp
@[simp] theorem meshCell_outwardNormal_three
    (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (p : EuclideanSpace ℝ (Fin 2))
    (k l : ℤ) (h : ℝ) :
    quadOutwardNormal (meshCell φ p k l h) 3 = -meshEdgeNormalY φ p k l h := by
  rw [quadOutwardNormal_def, meshCell_edgeLength_three, meshCell_edgeVec_three,
    meshEdgeNormalY_def, rotNeg90_def]
  ext i; fin_cases i <;> simp

/-- Signed area of `meshCell` as half the sum of the cross products of its bottom-left and
top-right tangent edge pairs. -/
theorem meshCell_signedArea_eq_cross (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) (k l : ℤ) (h : ℝ) :
    (meshCell φ p k l h).signedArea stdPlaneOrientation =
      ((meshEdgeVecX φ p k l h 0 * meshEdgeVecY φ p k l h 1 -
          meshEdgeVecX φ p k l h 1 * meshEdgeVecY φ p k l h 0) +
        (meshEdgeVecX φ p k (l + 1) h 0 * meshEdgeVecY φ p (k + 1) l h 1 -
          meshEdgeVecX φ p k (l + 1) h 1 * meshEdgeVecY φ p (k + 1) l h 0)) / 2 := by
  rw [quadCell_signedArea_eq, Fin.sum_univ_four, meshEdgeVecX_def, meshEdgeVecX_def,
    meshEdgeVecY_def, meshEdgeVecY_def]
  have h01 : (0 : Fin 4) + 1 = 1 := rfl; have h12 : (1 : Fin 4) + 1 = 2 := rfl
  have h23 : (2 : Fin 4) + 1 = 3 := rfl; have h30 : (3 : Fin 4) + 1 = 0 := rfl
  simp only [h01, h12, h23, h30, meshCell_vertex_zero, meshCell_vertex_one, meshCell_vertex_two,
    meshCell_vertex_three, PiLp.sub_apply]
  ring

end MeshGeometry

end LagrangianMCV

end Papers.arxiv_2605_04660

end
