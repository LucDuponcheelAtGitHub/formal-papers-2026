module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masashi Aiki, Mitsuo Higaki, "Lyapunov
   Unstable Motion Bifurcating from a Circular Vortex Filament", arXiv:2604.15655,
   https://arxiv.org/abs/2604.15655. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Authors: Masashi Aiki and Mitsuo Higaki.
Title: "Lyapunov Unstable Motion Bifurcating from a Circular Vortex Filament",
arXiv:2604.15655 (v2), https://arxiv.org/abs/2604.15655.
Copyright © 2026 Masashi Aiki and Mitsuo Higaki, retained under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/,
https://creativecommons.org/licenses/by/4.0/legalcode).
Provided without warranties of any kind (see Section 5 of CC BY 4.0, Disclaimer of Warranties).
This file is an AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the original authors is implied.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.LinearAlgebra.CrossProduct

import Mathlib.Geometry.Euclidean.Angle.Unoriented.CrossProduct

/-!
# Axial Geometry, Cross-Product Calculus, and Frenet–Serret Algebra

This module develops the finite-dimensional $\mathbb{R}^3$ (`EuclideanSpace ℝ (Fin 3)`)
vector calculus, axial rotation group $Q_z^\alpha$, circular filament profile and Frenet–Serret
frame curves, and pointwise perturbation algebra underlying the bifurcation analysis of circular
vortex filaments under the Localized Induction Equation (`arXiv:2604.15655v2`).

## Main declarations

- **Canonical basis and continuous bilinear cross product**: `VortexFilament.basisVec1`,
  `VortexFilament.basisVec2`, `VortexFilament.basisVec3`, `VortexFilament.eq_sum_basisVec`,
  `VortexFilament.euclidCross`, `VortexFilament.euclidCross_anticomm`,
  `VortexFilament.inner_euclidCross_perm`, `VortexFilament.euclidCross_euclidCross`,
  `VortexFilament.euclidCross_self_euclidCross_of_norm_eq_one`,
  `VortexFilament.norm_euclidCross_le`, `VortexFilament.HasDerivAt.euclidCross`.
- **Axial rotation group $Q_z^\alpha$**: `VortexFilament.axialRot`,
  `VortexFilament.axialRot_zero`, `VortexFilament.axialRot_add`, `VortexFilament.axialRot_symm`,
  `VortexFilament.axialRot_basisVec3`, `VortexFilament.axialRot_euclidCross`,
  `VortexFilament.contDiff_axialRot`, `VortexFilament.hasDerivAt_axialRot`.
- **Circular profile and Frenet–Serret frame curves**: `VortexFilament.circleProfileCurve`,
  `VortexFilament.frenetTangentCurve`, `VortexFilament.frenetNormalCurve`,
  `VortexFilament.frenetBinormal`, `VortexFilament.circleProfileCurve_add_period`,
  `VortexFilament.axialRot_circleProfileCurve`, `VortexFilament.hasDerivAt_circleProfileCurve`,
  `VortexFilament.hasDerivAt_frenetTangentCurve`, `VortexFilament.hasDerivAt_frenetNormalCurve`,
  `VortexFilament.hasDerivAt_frenetExpansion`, `VortexFilament.orthonormal_frenetFrame`,
  `VortexFilament.eq_frenetFrame_expansion`.
- **Unified equation and perturbation algebra**: `VortexFilament.unified_eq_of_screw_profile`,
  `VortexFilament.screw_profile_of_unified_eq`, `VortexFilament.pertTangential`,
  `VortexFilament.pertNormal`, `VortexFilament.pertBinormal`, `VortexFilament.pertArcDefect`,
  `VortexFilament.unified_pert_eq_frenet_comb`, `VortexFilament.norm_sq_frenetPertDeriv_eq`,
  `VortexFilament.pertTangential_normal_binormal_arc_id`.

## Source correspondence

Read against `arXiv_Manuscript.tex` (`arXiv:2604.15655v2`):
- Orbit manifold `\label{def.Sigma}` and screw ansatz `\label{ansatz.screw}`:
  `VortexFilament.axialRot`, `VortexFilament.circleProfileCurve`,
  `VortexFilament.axialRot_circleProfileCurve`,
  `VortexFilament.circleProfileCurve_sub_eq_axialRot`.
- Screw profile ODE reduction `\label{lem.screw.profile}`:
  `VortexFilament.axialRot_basisVec3`, `VortexFilament.axialRot_euclidCross`,
  `VortexFilament.hasDerivAt_axialRot`.
- Unified equation equivalence `\label{prop.eq.unified}`:
  `VortexFilament.unified_eq_of_screw_profile`, `VortexFilament.inner_unified_rhs_eq_zero`,
  `VortexFilament.screw_profile_of_unified_eq`.
- Frenet–Serret frame `\label{def.frame}` and formulas `\label{eq.FS}`:
  `VortexFilament.frenetTangentCurve`, `VortexFilament.frenetNormalCurve`,
  `VortexFilament.frenetBinormal`, `VortexFilament.hasDerivAt_circleProfileCurve`,
  `VortexFilament.hasDerivAt_frenetTangentCurve`, `VortexFilament.hasDerivAt_frenetNormalCurve`,
  `VortexFilament.hasDerivAt_frenetExpansion`.
- Perturbation decomposition `\label{eq.TNB}`,
  and `\label{id.TNBC}`:
  `VortexFilament.pertTangential`, `VortexFilament.pertNormal`, `VortexFilament.pertBinormal`,
  `VortexFilament.pertArcDefect`, `VortexFilament.unified_pert_eq_frenet_comb`,
  `VortexFilament.norm_sq_frenetPertDeriv_eq`,
  `VortexFilament.pertTangential_normal_binormal_arc_id`,
  `VortexFilament.hasDerivAt_pertArcDefect`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2604_15655

namespace VortexFilament

open Real Matrix WithLp
open scoped InnerProductSpace Matrix

private lemma fin3_ext {u v : EuclideanSpace ℝ (Fin 3)}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : u = v := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-! ### 1. Canonical Basis and Continuous Bilinear Cross Product on $\mathbb{R}^3$ -/

section BasisAndCross

/-- The first canonical orthonormal basis vector $\bm{e}_1$ of $\mathbb{R}^3$. -/
def basisVec1 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1

/-- The second canonical orthonormal basis vector $\bm{e}_2$ of $\mathbb{R}^3$. -/
def basisVec2 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1

/-- The third canonical orthonormal basis vector $\bm{e}_3$ of $\mathbb{R}^3$. -/
def basisVec3 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1

/-- Definitional unfolding of `basisVec1`. -/
theorem basisVec1_def : basisVec1 = EuclideanSpace.single 0 1 := rfl

/-- Definitional unfolding of `basisVec2`. -/
theorem basisVec2_def : basisVec2 = EuclideanSpace.single 1 1 := rfl

/-- Definitional unfolding of `basisVec3`. -/
theorem basisVec3_def : basisVec3 = EuclideanSpace.single 2 1 := rfl

/-- Coordinate evaluation of `basisVec1`. -/
@[simp, grind =]
theorem basisVec1_apply (i : Fin 3) : basisVec1 i = if i = 0 then 1 else 0 := by
  simp [basisVec1_def, PiLp.single_apply]

/-- Coordinate evaluation of `basisVec2`. -/
@[simp, grind =]
theorem basisVec2_apply (i : Fin 3) : basisVec2 i = if i = 1 then 1 else 0 := by
  simp [basisVec2_def, PiLp.single_apply]

/-- Coordinate evaluation of `basisVec3`. -/
@[simp, grind =]
theorem basisVec3_apply (i : Fin 3) : basisVec3 i = if i = 2 then 1 else 0 := by
  simp [basisVec3_def, PiLp.single_apply]

/-- The norm of `basisVec1` equals `1`. -/
@[simp, grind =]
theorem norm_basisVec1 : ‖basisVec1‖ = 1 := by
  simp [basisVec1_def]

/-- The norm of `basisVec2` equals `1`. -/
@[simp, grind =]
theorem norm_basisVec2 : ‖basisVec2‖ = 1 := by
  simp [basisVec2_def]

/-- The norm of `basisVec3` equals `1`. -/
@[simp, grind =]
theorem norm_basisVec3 : ‖basisVec3‖ = 1 := by
  simp [basisVec3_def]

/-- Inner product with `basisVec1` on the left extracts coordinate `0`. -/
theorem inner_basisVec1_left (v : EuclideanSpace ℝ (Fin 3)) : ⟪basisVec1, v⟫_ℝ = v 0 := by
  simpa [basisVec1_def] using EuclideanSpace.inner_single_left (0 : Fin 3) (1 : ℝ) v

/-- Inner product with `basisVec2` on the left extracts coordinate `1`. -/
theorem inner_basisVec2_left (v : EuclideanSpace ℝ (Fin 3)) : ⟪basisVec2, v⟫_ℝ = v 1 := by
  simpa [basisVec2_def] using EuclideanSpace.inner_single_left (1 : Fin 3) (1 : ℝ) v

/-- Inner product with `basisVec3` on the left extracts coordinate `2`. -/
theorem inner_basisVec3_left (v : EuclideanSpace ℝ (Fin 3)) : ⟪basisVec3, v⟫_ℝ = v 2 := by
  simpa [basisVec3_def] using EuclideanSpace.inner_single_left (2 : Fin 3) (1 : ℝ) v

/-- Inner product with `basisVec1` on the right extracts coordinate `0`. -/
theorem inner_basisVec1_right (v : EuclideanSpace ℝ (Fin 3)) : ⟪v, basisVec1⟫_ℝ = v 0 := by
  simpa [basisVec1_def] using EuclideanSpace.inner_single_right (0 : Fin 3) (1 : ℝ) v

/-- Inner product with `basisVec2` on the right extracts coordinate `1`. -/
theorem inner_basisVec2_right (v : EuclideanSpace ℝ (Fin 3)) : ⟪v, basisVec2⟫_ℝ = v 1 := by
  simpa [basisVec2_def] using EuclideanSpace.inner_single_right (1 : Fin 3) (1 : ℝ) v

/-- Inner product with `basisVec3` on the right extracts coordinate `2`. -/
theorem inner_basisVec3_right (v : EuclideanSpace ℝ (Fin 3)) : ⟪v, basisVec3⟫_ℝ = v 2 := by
  simpa [basisVec3_def] using EuclideanSpace.inner_single_right (2 : Fin 3) (1 : ℝ) v

/-- Self-inner product of `basisVec1` equals `1`. -/
theorem inner_basisVec1_self : ⟪basisVec1, basisVec1⟫_ℝ = 1 := by
  rw [inner_basisVec1_left, basisVec1_apply]; simp

/-- Self-inner product of `basisVec2` equals `1`. -/
theorem inner_basisVec2_self : ⟪basisVec2, basisVec2⟫_ℝ = 1 := by
  rw [inner_basisVec2_left, basisVec2_apply]; simp

/-- Self-inner product of `basisVec3` equals `1`. -/
theorem inner_basisVec3_self : ⟪basisVec3, basisVec3⟫_ℝ = 1 := by
  rw [inner_basisVec3_left, basisVec3_apply]; simp

/-- Orthogonality of `basisVec1` and `basisVec2`. -/
theorem inner_basisVec1_basisVec2 : ⟪basisVec1, basisVec2⟫_ℝ = 0 := by
  rw [inner_basisVec1_left, basisVec2_apply]; simp

/-- Orthogonality of `basisVec1` and `basisVec3`. -/
theorem inner_basisVec1_basisVec3 : ⟪basisVec1, basisVec3⟫_ℝ = 0 := by
  rw [inner_basisVec1_left, basisVec3_apply]; simp

/-- Orthogonality of `basisVec2` and `basisVec1`. -/
theorem inner_basisVec2_basisVec1 : ⟪basisVec2, basisVec1⟫_ℝ = 0 := by
  rw [inner_basisVec2_left, basisVec1_apply]; simp

/-- Orthogonality of `basisVec2` and `basisVec3`. -/
theorem inner_basisVec2_basisVec3 : ⟪basisVec2, basisVec3⟫_ℝ = 0 := by
  rw [inner_basisVec2_left, basisVec3_apply]; simp

/-- Orthogonality of `basisVec3` and `basisVec1`. -/
theorem inner_basisVec3_basisVec1 : ⟪basisVec3, basisVec1⟫_ℝ = 0 := by
  rw [inner_basisVec3_left, basisVec1_apply]; simp

/-- Orthogonality of `basisVec3` and `basisVec2`. -/
theorem inner_basisVec3_basisVec2 : ⟪basisVec3, basisVec2⟫_ℝ = 0 := by
  rw [inner_basisVec3_left, basisVec2_apply]; simp

/-- The canonical triple `![basisVec1, basisVec2, basisVec3]` is orthonormal. -/
theorem orthonormal_basisVec : Orthonormal ℝ ![basisVec1, basisVec2, basisVec3] := by
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;> simp [inner_basisVec1_left, inner_basisVec2_left,
    inner_basisVec3_left]

/-- The canonical basis vectors `basisVec1`, `basisVec2`, `basisVec3` are linearly
independent over `ℝ`. -/
theorem basisVec_linearIndependent : LinearIndependent ℝ ![basisVec1, basisVec2, basisVec3] :=
  orthonormal_basisVec.linearIndependent

/-- Coordinate expansion of any vector in `EuclideanSpace ℝ (Fin 3)` along the canonical
basis `{basisVec1, basisVec2, basisVec3}`. -/
theorem eq_sum_basisVec (v : EuclideanSpace ℝ (Fin 3)) :
    v = (v 0) • basisVec1 + (v 1) • basisVec2 + (v 2) • basisVec3 := by
  refine fin3_ext ?_ ?_ ?_ <;> simp

/-- Squared norm of a vector in `EuclideanSpace ℝ (Fin 3)` as the sum of squared
coordinates. -/
theorem norm_sq_eq_sum_sq (v : EuclideanSpace ℝ (Fin 3)) :
    ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
  simp [sq]

/-- Inner product of two vectors in `EuclideanSpace ℝ (Fin 3)` in coordinates. -/
theorem inner_eq_sum_coords (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [mul_comm]

/-- Uniqueness of coordinate coefficients in the canonical basis. -/
theorem eq_zero_of_sum_basisVec {a b c : ℝ}
    (h : a • basisVec1 + b • basisVec2 + c • basisVec3 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have h0 : (a • basisVec1 + b • basisVec2 + c • basisVec3) 0 = 0 := by simp [h]
  have h1 : (a • basisVec1 + b • basisVec2 + c • basisVec3) 1 = 0 := by simp [h]
  have h2 : (a • basisVec1 + b • basisVec2 + c • basisVec3) 2 = 0 := by simp [h]
  refine ⟨?_, ?_, ?_⟩
  · simpa using h0
  · simpa using h1
  · simpa using h2

private lemma inner_eq_dot (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, v⟫_ℝ = ofLp u ⬝ᵥ ofLp v := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

/-- The continuous `ℝ`-bilinear cross product on `EuclideanSpace ℝ (Fin 3)`. -/
def euclidCross :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ]
      EuclideanSpace ℝ (Fin 3) :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun u v ↦ toLp 2 (ofLp u ⨯₃ ofLp v))
      (fun u₁ u₂ v ↦ by
        ext i
        simp [map_add])
      (fun c u v ↦ by
        ext i
        simp [map_smul])
      (fun u v₁ v₂ ↦ by
        ext i
        simp [map_add])
      (fun c u v ↦ by
        ext i
        simp [map_smul]))
    1
    (fun u v ↦ by
      change ‖toLp 2 (ofLp u ⨯₃ ofLp v)‖ ≤ 1 * ‖u‖ * ‖v‖
      rw [InnerProductGeometry.norm_ofLp_crossProduct, one_mul]
      exact mul_le_of_le_one_right (mul_nonneg (norm_nonneg u) (norm_nonneg v))
        (Real.sin_le_one _))

/-- Definitional unfolding of `euclidCross`. -/
theorem euclidCross_def (u v : EuclideanSpace ℝ (Fin 3)) :
    euclidCross u v = toLp 2 (ofLp u ⨯₃ ofLp v) := rfl

/-- Unfolding `WithLp.ofLp` of `euclidCross u v` to `crossProduct`. -/
@[simp, grind =]
theorem ofLp_euclidCross (u v : EuclideanSpace ℝ (Fin 3)) :
    ofLp (euclidCross u v) = ofLp u ⨯₃ ofLp v := rfl

/-- Zero-th coordinate of `euclidCross u v`. -/
@[simp, grind =]
theorem euclidCross_apply_zero (u v : EuclideanSpace ℝ (Fin 3)) :
    euclidCross u v 0 = u 1 * v 2 - u 2 * v 1 := rfl

/-- First coordinate of `euclidCross u v`. -/
@[simp, grind =]
theorem euclidCross_apply_one (u v : EuclideanSpace ℝ (Fin 3)) :
    euclidCross u v 1 = u 2 * v 0 - u 0 * v 2 := rfl

/-- Second coordinate of `euclidCross u v`. -/
@[simp, grind =]
theorem euclidCross_apply_two (u v : EuclideanSpace ℝ (Fin 3)) :
    euclidCross u v 2 = u 0 * v 1 - u 1 * v 0 := rfl

/-- Left additivity of `euclidCross`. -/
theorem euclidCross_add_left (u₁ u₂ v : EuclideanSpace ℝ (Fin 3)) :
    euclidCross (u₁ + u₂) v = euclidCross u₁ v + euclidCross u₂ v := by
  simp [map_add]

/-- Right additivity of `euclidCross`. -/
theorem euclidCross_add_right (u v₁ v₂ : EuclideanSpace ℝ (Fin 3)) :
    euclidCross u (v₁ + v₂) = euclidCross u v₁ + euclidCross u v₂ :=
  map_add (euclidCross u) v₁ v₂

/-- Left scalar linearity of `euclidCross`. -/
theorem euclidCross_smul_left (c : ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
    euclidCross (c • u) v = c • euclidCross u v := by
  simp [map_smul]

/-- Right scalar linearity of `euclidCross`. -/
theorem euclidCross_smul_right (c : ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
    euclidCross u (c • v) = c • euclidCross u v :=
  map_smul (euclidCross u) c v

/-- Self cross product vanishes. -/
@[simp]
theorem euclidCross_self (u : EuclideanSpace ℝ (Fin 3)) : euclidCross u u = 0 := by
  refine fin3_ext ?_ ?_ ?_ <;> simp [mul_comm]

/-- Skew-symmetry of `euclidCross`. -/
theorem euclidCross_anticomm (u v : EuclideanSpace ℝ (Fin 3)) :
    euclidCross v u = -euclidCross u v := by
  refine fin3_ext ?_ ?_ ?_ <;> simp <;> ring

/-- Orthogonality of `euclidCross u v` to `u` on the right. -/
@[simp]
theorem inner_self_euclidCross (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, euclidCross u v⟫_ℝ = 0 := by
  rw [inner_eq_dot, ofLp_euclidCross, dot_self_cross]

/-- Orthogonality of `euclidCross u v` to `v` on the right. -/
@[simp]
theorem inner_euclidCross_self (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪v, euclidCross u v⟫_ℝ = 0 := by
  rw [inner_eq_dot, ofLp_euclidCross, dot_cross_self]

/-- Orthogonality of `euclidCross u v` to `u` on the left. -/
@[simp]
theorem inner_euclidCross_left_self (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪euclidCross u v, u⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_self_euclidCross]

/-- Orthogonality of `euclidCross u v` to `v` on the left. -/
@[simp]
theorem inner_euclidCross_right_self (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪euclidCross u v, v⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_euclidCross_self]

/-- Cyclic permutation invariance of the scalar triple product `⟪u, euclidCross v w⟫_ℝ`. -/
theorem inner_euclidCross_perm (u v w : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, euclidCross v w⟫_ℝ = ⟪v, euclidCross w u⟫_ℝ := by
  simp only [inner_eq_dot, ofLp_euclidCross]
  exact triple_product_permutation (ofLp u) (ofLp v) (ofLp w)

/-- Binet–Cauchy / Lagrange inner product identity for two cross products. -/
theorem inner_euclidCross_euclidCross (u v w z : EuclideanSpace ℝ (Fin 3)) :
    ⟪euclidCross u v, euclidCross w z⟫_ℝ =
      ⟪u, w⟫_ℝ * ⟪v, z⟫_ℝ - ⟪u, z⟫_ℝ * ⟪v, w⟫_ℝ := by
  simp only [inner_eq_dot, ofLp_euclidCross, cross_dot_cross]

/-- Squared Euclidean norm of `euclidCross u v`. -/
theorem norm_sq_euclidCross (u v : EuclideanSpace ℝ (Fin 3)) :
    ‖euclidCross u v‖ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫_ℝ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_euclidCross_euclidCross,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm v u]
  ring

/-- Operator-norm bound `‖euclidCross u v‖ ≤ ‖u‖ * ‖v‖`. -/
theorem norm_euclidCross_le (u v : EuclideanSpace ℝ (Fin 3)) :
    ‖euclidCross u v‖ ≤ ‖u‖ * ‖v‖ := by
  rw [euclidCross_def, InnerProductGeometry.norm_ofLp_crossProduct]
  exact mul_le_of_le_one_right (mul_nonneg (norm_nonneg u) (norm_nonneg v)) (Real.sin_le_one _)

/-- Lagrange's vector triple product (BAC–CAB) identity:
`euclidCross a (euclidCross b c) = ⟪a, c⟫_ℝ • b - ⟪a, b⟫_ℝ • c`. -/
theorem euclidCross_euclidCross (a b c : EuclideanSpace ℝ (Fin 3)) :
    euclidCross a (euclidCross b c) = ⟪a, c⟫_ℝ • b - ⟪a, b⟫_ℝ • c := by
  ext i
  have h := congr_fun (_root_.cross_cross_eq_smul_sub_smul' (ofLp a) (ofLp b) (ofLp c)) i
  simpa [ofLp_euclidCross, inner_eq_dot, dotProduct_comm (ofLp b) (ofLp a)] using h

/-- Left-associated vector triple product identity:
`euclidCross (euclidCross a b) c = ⟪a, c⟫_ℝ • b - ⟪b, c⟫_ℝ • a`. -/
theorem euclidCross_euclidCross_left (a b c : EuclideanSpace ℝ (Fin 3)) :
    euclidCross (euclidCross a b) c = ⟪a, c⟫_ℝ • b - ⟪b, c⟫_ℝ • a := by
  ext i
  have h := congr_fun (_root_.cross_cross_eq_smul_sub_smul (ofLp a) (ofLp b) (ofLp c)) i
  simpa [ofLp_euclidCross, inner_eq_dot] using h

/-- Double cross product with an orthogonal vector to a unit vector `u` negates `v`. -/
theorem euclidCross_self_euclidCross_of_norm_eq_one {u v : EuclideanSpace ℝ (Fin 3)}
    (hu : ‖u‖ = 1) (huv : ⟪u, v⟫_ℝ = 0) :
    euclidCross u (euclidCross u v) = -v := by
  rw [euclidCross_euclidCross, huv, zero_smul, real_inner_self_eq_norm_sq, hu, one_pow,
    one_smul, zero_sub]

/-- Cross product of `basisVec1` and `basisVec2` is `basisVec3`. -/
@[simp, grind =]
theorem euclidCross_basisVec1_basisVec2 :
    euclidCross basisVec1 basisVec2 = basisVec3 := by
  refine fin3_ext ?_ ?_ ?_ <;> simp

/-- Cross product of `basisVec2` and `basisVec3` is `basisVec1`. -/
@[simp, grind =]
theorem euclidCross_basisVec2_basisVec3 :
    euclidCross basisVec2 basisVec3 = basisVec1 := by
  refine fin3_ext ?_ ?_ ?_ <;> simp

/-- Cross product of `basisVec3` and `basisVec1` is `basisVec2`. -/
@[simp, grind =]
theorem euclidCross_basisVec3_basisVec1 :
    euclidCross basisVec3 basisVec1 = basisVec2 := by
  refine fin3_ext ?_ ?_ ?_ <;> simp

/-- Cross product of `basisVec2` and `basisVec1` is `-basisVec3`. -/
theorem euclidCross_basisVec2_basisVec1 :
    euclidCross basisVec2 basisVec1 = -basisVec3 := by
  rw [euclidCross_anticomm, euclidCross_basisVec1_basisVec2]

/-- Cross product of `basisVec3` and `basisVec2` is `-basisVec1`. -/
theorem euclidCross_basisVec3_basisVec2 :
    euclidCross basisVec3 basisVec2 = -basisVec1 := by
  rw [euclidCross_anticomm, euclidCross_basisVec2_basisVec3]

/-- Cross product of `basisVec1` and `basisVec3` is `-basisVec2`. -/
theorem euclidCross_basisVec1_basisVec3 :
    euclidCross basisVec1 basisVec3 = -basisVec2 := by
  rw [euclidCross_anticomm, euclidCross_basisVec3_basisVec1]

/-- Leibniz product rule for the derivative of `t ↦ euclidCross (f t) (g t)`. -/
theorem HasDerivAt.euclidCross {f g : ℝ → EuclideanSpace ℝ (Fin 3)}
    {f' g' : EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun τ ↦ euclidCross (f τ) (g τ))
      (euclidCross f' (g t) + euclidCross (f t) g') t := by
  simpa [add_comm] using
    (VortexFilament.euclidCross.hasFDerivAt_of_bilinear
      hf.hasFDerivAt hg.hasFDerivAt).hasDerivAt

/-- Smoothness of the pointwise cross product of two `C^n` maps into `ℝ³`. -/
theorem ContDiff.euclidCross {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {f g : E → EuclideanSpace ℝ (Fin 3)}
    (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) :
    ContDiff ℝ n (fun x ↦ euclidCross (f x) (g x)) :=
  VortexFilament.euclidCross.isBoundedBilinearMap.contDiff.comp (hf.prodMk hg)

end BasisAndCross

/-! ### 2. Axial Rotation Group $Q_z^\alpha$ -/

section AxialRotation

/-- Rotation $Q_z^\alpha$ around the $\bm{e}_3$-axis by angle $\alpha \in \mathbb{R}$,
bundled as a linear isometric equivalence of `EuclideanSpace ℝ (Fin 3)`. -/
def axialRot (α : ℝ) : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  let rotMap (θ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
    (Real.cos θ * v 0 - Real.sin θ * v 1) • basisVec1 +
      (Real.sin θ * v 0 + Real.cos θ * v 1) • basisVec2 + (v 2) • basisVec3
  have hadd_angle (θ₁ θ₂ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
      rotMap (θ₁ + θ₂) v = rotMap θ₁ (rotMap θ₂ v) := by
    refine fin3_ext ?_ ?_ ?_ <;> simp [rotMap, Real.cos_add, Real.sin_add] <;> ring
  have hzero (v : EuclideanSpace ℝ (Fin 3)) : rotMap 0 v = v := by
    refine fin3_ext ?_ ?_ ?_ <;> simp [rotMap]
  { toFun := rotMap α
    map_add' := fun u v ↦ by
      refine fin3_ext ?_ ?_ ?_ <;> simp [rotMap] <;> ring
    map_smul' := fun c v ↦ by
      refine fin3_ext ?_ ?_ ?_ <;> simp [rotMap] <;> ring
    invFun := rotMap (-α)
    left_inv := fun v ↦ by
      rw [← hadd_angle, neg_add_cancel, hzero]
    right_inv := fun v ↦ by
      rw [← hadd_angle, add_neg_cancel, hzero]
    norm_map' := fun v ↦ by
      change ‖rotMap α v‖ = ‖v‖
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [norm_sq_eq_sum_sq, norm_sq_eq_sum_sq]
      have h0 : rotMap α v 0 = Real.cos α * v 0 - Real.sin α * v 1 := by simp [rotMap]
      have h1 : rotMap α v 1 = Real.sin α * v 0 + Real.cos α * v 1 := by simp [rotMap]
      have h2 : rotMap α v 2 = v 2 := by simp [rotMap]
      rw [h0, h1, h2]
      have hsq : (Real.cos α * v 0 - Real.sin α * v 1) ^ 2 +
          (Real.sin α * v 0 + Real.cos α * v 1) ^ 2 =
          (Real.cos α ^ 2 + Real.sin α ^ 2) * (v 0 ^ 2 + v 1 ^ 2) := by ring
      linear_combination hsq + (v 0 ^ 2 + v 1 ^ 2) * Real.cos_sq_add_sin_sq α }

/-- Explicit basis expansion of `axialRot α v`. -/
theorem axialRot_def (α : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    axialRot α v =
      (Real.cos α * v 0 - Real.sin α * v 1) • basisVec1 +
        (Real.sin α * v 0 + Real.cos α * v 1) • basisVec2 + (v 2) • basisVec3 := rfl

/-- Zero-th coordinate of `axialRot α v`. -/
theorem axialRot_apply_zero (α : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    axialRot α v 0 = Real.cos α * v 0 - Real.sin α * v 1 := by
  simp [axialRot_def]

/-- First coordinate of `axialRot α v`. -/
theorem axialRot_apply_one (α : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    axialRot α v 1 = Real.sin α * v 0 + Real.cos α * v 1 := by
  simp [axialRot_def]

/-- Second (vertical) coordinate of `axialRot α v` is preserved. -/
@[simp, grind =]
theorem axialRot_apply_two (α : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    axialRot α v 2 = v 2 := by
  simp [axialRot_def]

/-- Axial rotation by angle `0` is the identity linear isometry equivalence. -/
@[simp]
theorem axialRot_zero :
    axialRot 0 = LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)) := by
  ext v : 1
  refine fin3_ext ?_ ?_ ?_ <;> simp [axialRot_def]

/-- Composition law `axialRot (α + β) v = axialRot α (axialRot β v)`. -/
theorem axialRot_add (α β : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    axialRot (α + β) v = axialRot α (axialRot β v) := by
  refine fin3_ext ?_ ?_ ?_ <;>
    simp [axialRot_def, Real.cos_add, Real.sin_add] <;> ring

/-- Inverse of `axialRot α` is `axialRot (-α)`. -/
@[simp]
theorem axialRot_symm (α : ℝ) : (axialRot α).symm = axialRot (-α) := by
  ext v i
  rfl

/-- Axial rotation fixes the symmetry axis `basisVec3`. -/
@[simp, grind =]
theorem axialRot_basisVec3 (α : ℝ) : axialRot α basisVec3 = basisVec3 := by
  refine fin3_ext ?_ ?_ ?_ <;> simp [axialRot_def]

/-- Action of `axialRot α` on `basisVec1`. -/
theorem axialRot_basisVec1 (α : ℝ) :
    axialRot α basisVec1 = Real.cos α • basisVec1 + Real.sin α • basisVec2 := by
  refine fin3_ext ?_ ?_ ?_ <;> simp [axialRot_def]

/-- Action of `axialRot α` on `basisVec2`. -/
theorem axialRot_basisVec2 (α : ℝ) :
    axialRot α basisVec2 = (-Real.sin α) • basisVec1 + Real.cos α • basisVec2 := by
  refine fin3_ext ?_ ?_ ?_ <;> simp [axialRot_def]

/-- Axial rotation preserves inner products with `basisVec3`. -/
@[simp]
theorem inner_axialRot_basisVec3 (α : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    ⟪axialRot α v, basisVec3⟫_ℝ = ⟪v, basisVec3⟫_ℝ := by
  rw [inner_basisVec3_right, axialRot_apply_two, inner_basisVec3_right]

/-- $SO(3)$ equivariance: `axialRot α` preserves the Euclidean cross product. -/
theorem axialRot_euclidCross (α : ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
    axialRot α (euclidCross u v) = euclidCross (axialRot α u) (axialRot α v) := by
  refine fin3_ext ?_ ?_ ?_
  · simp only [axialRot_apply_zero, euclidCross_apply_zero, euclidCross_apply_one,
      axialRot_apply_one, axialRot_apply_two]
    ring
  · simp only [axialRot_apply_one, euclidCross_apply_zero, euclidCross_apply_one,
      axialRot_apply_zero, axialRot_apply_two]
    ring
  · simp only [axialRot_apply_two, euclidCross_apply_two, axialRot_apply_zero,
      axialRot_apply_one]
    linear_combination (u 0 * v 1 - u 1 * v 0) * (Real.cos_sq_add_sin_sq α).symm

/-- Joint smoothness of `(α, v) ↦ axialRot α v` on `ℝ × EuclideanSpace ℝ (Fin 3)`. -/
theorem contDiff_axialRot :
    ContDiff ℝ ⊤ (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ axialRot p.1 p.2) := by
  have hcos : ContDiff ℝ ⊤ (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ Real.cos p.1) :=
    Real.contDiff_cos.comp contDiff_fst
  have hsin : ContDiff ℝ ⊤ (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ Real.sin p.1) :=
    Real.contDiff_sin.comp contDiff_fst
  have h0 : ContDiff ℝ ⊤ (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ p.2 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp contDiff_snd
  have h1 : ContDiff ℝ ⊤ (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ p.2 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp contDiff_snd
  have h2 : ContDiff ℝ ⊤ (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ p.2 2) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp contDiff_snd
  have hterm1 : ContDiff ℝ ⊤ (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦
      (Real.cos p.1 * p.2 0 - Real.sin p.1 * p.2 1) • basisVec1) :=
    ((hcos.mul h0).sub (hsin.mul h1)).smul contDiff_const
  have hterm2 : ContDiff ℝ ⊤ (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦
      (Real.sin p.1 * p.2 0 + Real.cos p.1 * p.2 1) • basisVec2) :=
    ((hsin.mul h0).add (hcos.mul h1)).smul contDiff_const
  have hterm3 : ContDiff ℝ ⊤ (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦
      (p.2 2) • basisVec3) :=
    h2.smul contDiff_const
  have hfun : (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ axialRot p.1 p.2) = fun p ↦
      (Real.cos p.1 * p.2 0 - Real.sin p.1 * p.2 1) • basisVec1 +
        (Real.sin p.1 * p.2 0 + Real.cos p.1 * p.2 1) • basisVec2 + (p.2 2) • basisVec3 :=
    funext fun p ↦ axialRot_def p.1 p.2
  rw [hfun]
  exact (hterm1.add hterm2).add hterm3

/-- Time-derivative rule for a curve rotated by a time-dependent axial angle `α(t)`. -/
theorem hasDerivAt_axialRot_comp {α : ℝ → ℝ} {α' t : ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin 3)} {f' : EuclideanSpace ℝ (Fin 3)}
    (hα : HasDerivAt α α' t) (hf : HasDerivAt f f' t) :
    HasDerivAt (fun τ ↦ axialRot (α τ) (f τ))
      (α' • euclidCross basisVec3 (axialRot (α t) (f t)) + axialRot (α t) f') t := by
  have hcos : HasDerivAt (fun τ ↦ Real.cos (α τ)) (-Real.sin (α t) * α') t :=
    (Real.hasDerivAt_cos (α t)).comp t hα
  have hsin : HasDerivAt (fun τ ↦ Real.sin (α τ)) (Real.cos (α t) * α') t :=
    (Real.hasDerivAt_sin (α t)).comp t hα
  have h0 : HasDerivAt (fun τ ↦ f τ 0) (f' 0) t :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt t hf
  have h1 : HasDerivAt (fun τ ↦ f τ 1) (f' 1) t :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt t hf
  have h2 : HasDerivAt (fun τ ↦ f τ 2) (f' 2) t :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt t hf
  have hc0 := (hcos.mul h0).sub (hsin.mul h1)
  have hc1 := (hsin.mul h0).add (hcos.mul h1)
  have hsum := ((hc0.smul_const basisVec1).add (hc1.smul_const basisVec2)).add
    (h2.smul_const basisVec3)
  have hfun : (fun τ ↦ axialRot (α τ) (f τ)) = fun τ ↦
      (Real.cos (α τ) * f τ 0 - Real.sin (α τ) * f τ 1) • basisVec1 +
        (Real.sin (α τ) * f τ 0 + Real.cos (α τ) * f τ 1) • basisVec2 +
        (f τ 2) • basisVec3 := by
    funext τ
    exact axialRot_def (α τ) (f τ)
  rw [hfun]
  refine hsum.congr_deriv ?_
  refine fin3_ext ?_ ?_ ?_
  · simp [axialRot_apply_one, axialRot_apply_zero]; ring
  · simp [axialRot_apply_one, axialRot_apply_zero]; ring
  · simp [axialRot_apply_two]

/-- Angular-velocity derivative formula for `τ ↦ axialRot (Ω * τ) (f τ)`: its derivative
at `t` equals `Ω • euclidCross basisVec3 (axialRot (Ω * t) (f t)) + axialRot (Ω * t) f'`. -/
theorem hasDerivAt_axialRot (Ω t : ℝ)
    {f : ℝ → EuclideanSpace ℝ (Fin 3)} {f' : EuclideanSpace ℝ (Fin 3)}
    (hf : HasDerivAt f f' t) :
    HasDerivAt (fun τ ↦ axialRot (Ω * τ) (f τ))
      (Ω • euclidCross basisVec3 (axialRot (Ω * t) (f t)) + axialRot (Ω * t) f') t := by
  have hα : HasDerivAt (fun τ ↦ Ω * τ) Ω t := by
    simpa using (hasDerivAt_id t).const_mul Ω
  exact hasDerivAt_axialRot_comp hα hf

end AxialRotation

/-! ### 3. Circular Profile and Frenet–Serret Frame Curves -/

section FrenetSerret

/-- The stationary circular filament profile $\bm{x}_0^R(s)$ of radius $R$. -/
def circleProfileCurve (R s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (R * Real.cos (s / R)) • basisVec1 + (R * Real.sin (s / R)) • basisVec2

/-- The unit tangent vector $\bm{t}(s) = \bm{x}_{0s}^R(s)$ along the circle of radius $R$. -/
def frenetTangentCurve (R s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (-Real.sin (s / R)) • basisVec1 + (Real.cos (s / R)) • basisVec2

/-- The inward unit normal vector $\bm{n}(s) = -\frac{1}{R}\bm{x}_0^R(s)$ along the circle. -/
def frenetNormalCurve (R s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (-Real.cos (s / R)) • basisVec1 - (Real.sin (s / R)) • basisVec2

/-- The constant unit binormal vector $\bm{b} = \bm{e}_3$. -/
def frenetBinormal : EuclideanSpace ℝ (Fin 3) := basisVec3

/-- Definitional unfolding of `circleProfileCurve`. -/
theorem circleProfileCurve_def (R s : ℝ) :
    circleProfileCurve R s =
      (R * Real.cos (s / R)) • basisVec1 + (R * Real.sin (s / R)) • basisVec2 := rfl

/-- Definitional unfolding of `frenetTangentCurve`. -/
theorem frenetTangentCurve_def (R s : ℝ) :
    frenetTangentCurve R s =
      (-Real.sin (s / R)) • basisVec1 + (Real.cos (s / R)) • basisVec2 := rfl

/-- Definitional unfolding of `frenetNormalCurve`. -/
theorem frenetNormalCurve_def (R s : ℝ) :
    frenetNormalCurve R s =
      (-Real.cos (s / R)) • basisVec1 - (Real.sin (s / R)) • basisVec2 := rfl

/-- Definitional unfolding of `frenetBinormal`. -/
theorem frenetBinormal_def : frenetBinormal = basisVec3 := rfl

/-- Zero-th coordinate of `circleProfileCurve R s`. -/
@[simp, grind =]
theorem circleProfileCurve_apply_zero (R s : ℝ) :
    circleProfileCurve R s 0 = R * Real.cos (s / R) := by
  simp [circleProfileCurve_def]

/-- First coordinate of `circleProfileCurve R s`. -/
@[simp, grind =]
theorem circleProfileCurve_apply_one (R s : ℝ) :
    circleProfileCurve R s 1 = R * Real.sin (s / R) := by
  simp [circleProfileCurve_def]

/-- Second (vertical) coordinate of `circleProfileCurve R s`. -/
@[simp, grind =]
theorem circleProfileCurve_apply_two (R s : ℝ) :
    circleProfileCurve R s 2 = 0 := by
  simp [circleProfileCurve_def]

/-- Zero-th coordinate of `frenetTangentCurve R s`. -/
@[simp, grind =]
theorem frenetTangentCurve_apply_zero (R s : ℝ) :
    frenetTangentCurve R s 0 = -Real.sin (s / R) := by
  simp [frenetTangentCurve_def]

/-- First coordinate of `frenetTangentCurve R s`. -/
@[simp, grind =]
theorem frenetTangentCurve_apply_one (R s : ℝ) :
    frenetTangentCurve R s 1 = Real.cos (s / R) := by
  simp [frenetTangentCurve_def]

/-- Second coordinate of `frenetTangentCurve R s`. -/
@[simp, grind =]
theorem frenetTangentCurve_apply_two (R s : ℝ) :
    frenetTangentCurve R s 2 = 0 := by
  simp [frenetTangentCurve_def]

/-- Zero-th coordinate of `frenetNormalCurve R s`. -/
@[simp, grind =]
theorem frenetNormalCurve_apply_zero (R s : ℝ) :
    frenetNormalCurve R s 0 = -Real.cos (s / R) := by
  simp [frenetNormalCurve_def]

/-- First coordinate of `frenetNormalCurve R s`. -/
@[simp, grind =]
theorem frenetNormalCurve_apply_one (R s : ℝ) :
    frenetNormalCurve R s 1 = -Real.sin (s / R) := by
  simp [frenetNormalCurve_def]

/-- Second coordinate of `frenetNormalCurve R s`. -/
@[simp, grind =]
theorem frenetNormalCurve_apply_two (R s : ℝ) :
    frenetNormalCurve R s 2 = 0 := by
  simp [frenetNormalCurve_def]

/-- Relation `circleProfileCurve R s = (-R) • frenetNormalCurve R s`. -/
theorem circleProfileCurve_eq_neg_smul_frenetNormalCurve (R s : ℝ) :
    circleProfileCurve R s = (-R) • frenetNormalCurve R s := by
  refine fin3_ext ?_ ?_ ?_ <;> simp

/-- Relation `frenetNormalCurve R s = (-(1 / R)) • circleProfileCurve R s` for `R ≠ 0`. -/
theorem frenetNormalCurve_eq_neg_inv_smul_circleProfileCurve {R : ℝ} (hR : R ≠ 0) (s : ℝ) :
    frenetNormalCurve R s = (-(1 / R)) • circleProfileCurve R s := by
  rw [circleProfileCurve_eq_neg_smul_frenetNormalCurve, smul_smul]
  have h1 : -(1 / R) * -R = 1 := by field_simp
  rw [h1, one_smul]

/-- The Euclidean norm of `circleProfileCurve R s` equals `R` when `0 ≤ R`. -/
theorem norm_circleProfileCurve {R : ℝ} (hR : 0 ≤ R) (s : ℝ) :
    ‖circleProfileCurve R s‖ = R := by
  refine (sq_eq_sq₀ (norm_nonneg _) hR).mp ?_
  rw [norm_sq_eq_sum_sq]
  simp only [circleProfileCurve_apply_zero, circleProfileCurve_apply_one,
    circleProfileCurve_apply_two]
  linear_combination R ^ 2 * Real.cos_sq_add_sin_sq (s / R)

/-- Squared norm of `circleProfileCurve R s` equals `R ^ 2`. -/
theorem norm_sq_circleProfileCurve (R s : ℝ) :
    ‖circleProfileCurve R s‖ ^ 2 = R ^ 2 := by
  rw [norm_sq_eq_sum_sq]
  simp only [circleProfileCurve_apply_zero, circleProfileCurve_apply_one,
    circleProfileCurve_apply_two]
  linear_combination R ^ 2 * Real.cos_sq_add_sin_sq (s / R)

private lemma div_add_period {R : ℝ} (hR : R ≠ 0) (s : ℝ) :
    (s + 2 * Real.pi * R) / R = s / R + 2 * Real.pi := by
  field_simp

/-- Periodicity of `circleProfileCurve R` by `2 * π * R` for `R ≠ 0`. -/
theorem circleProfileCurve_add_period {R : ℝ} (hR : R ≠ 0) (s : ℝ) :
    circleProfileCurve R (s + 2 * Real.pi * R) = circleProfileCurve R s := by
  simp [circleProfileCurve_def, div_add_period hR]

/-- `circleProfileCurve R` is `(2 * π * R)`-periodic for `R ≠ 0`. -/
theorem periodic_circleProfileCurve {R : ℝ} (hR : R ≠ 0) :
    Function.Periodic (circleProfileCurve R) (2 * Real.pi * R) :=
  circleProfileCurve_add_period hR

/-- Periodicity of `frenetTangentCurve R` by `2 * π * R` for `R ≠ 0`. -/
theorem frenetTangentCurve_add_period {R : ℝ} (hR : R ≠ 0) (s : ℝ) :
    frenetTangentCurve R (s + 2 * Real.pi * R) = frenetTangentCurve R s := by
  simp [frenetTangentCurve_def, div_add_period hR]

/-- `frenetTangentCurve R` is `(2 * π * R)`-periodic for `R ≠ 0`. -/
theorem periodic_frenetTangentCurve {R : ℝ} (hR : R ≠ 0) :
    Function.Periodic (frenetTangentCurve R) (2 * Real.pi * R) :=
  frenetTangentCurve_add_period hR

/-- Periodicity of `frenetNormalCurve R` by `2 * π * R` for `R ≠ 0`. -/
theorem frenetNormalCurve_add_period {R : ℝ} (hR : R ≠ 0) (s : ℝ) :
    frenetNormalCurve R (s + 2 * Real.pi * R) = frenetNormalCurve R s := by
  simp [frenetNormalCurve_def, div_add_period hR]

/-- `frenetNormalCurve R` is `(2 * π * R)`-periodic for `R ≠ 0`. -/
theorem periodic_frenetNormalCurve {R : ℝ} (hR : R ≠ 0) :
    Function.Periodic (frenetNormalCurve R) (2 * Real.pi * R) :=
  frenetNormalCurve_add_period hR

/-- Rotation equivariance `axialRot α (circleProfileCurve R s) = circleProfileCurve R (s + R * α)`
for `R ≠ 0`. -/
theorem axialRot_circleProfileCurve {R : ℝ} (hR : R ≠ 0) (α s : ℝ) :
    axialRot α (circleProfileCurve R s) = circleProfileCurve R (s + R * α) := by
  have hdiv : (s + R * α) / R = s / R + α := by field_simp
  refine fin3_ext ?_ ?_ ?_
  · simp [axialRot_apply_zero, hdiv, Real.cos_add]; ring
  · simp [axialRot_apply_one, hdiv, Real.sin_add]; ring
  · simp

/-- Shift-by-rotation identity
`circleProfileCurve R (s - a) = axialRot (-a / R) (circleProfileCurve R s)` for `R ≠ 0`. -/
theorem circleProfileCurve_sub_eq_axialRot {R : ℝ} (hR : R ≠ 0) (s a : ℝ) :
    circleProfileCurve R (s - a) = axialRot (-a / R) (circleProfileCurve R s) := by
  rw [axialRot_circleProfileCurve hR]
  have h : s + R * (-a / R) = s - a := by field_simp; ring
  rw [h]

/-- Rotation equivariance
`axialRot α (frenetTangentCurve R s) = frenetTangentCurve R (s + R * α)` for `R ≠ 0`. -/
theorem axialRot_frenetTangentCurve {R : ℝ} (hR : R ≠ 0) (α s : ℝ) :
    axialRot α (frenetTangentCurve R s) = frenetTangentCurve R (s + R * α) := by
  have hdiv : (s + R * α) / R = s / R + α := by field_simp
  refine fin3_ext ?_ ?_ ?_
  · simp [axialRot_apply_zero, hdiv, Real.sin_add]; ring
  · simp [axialRot_apply_one, hdiv, Real.cos_add]; ring
  · simp

/-- Rotation equivariance
`axialRot α (frenetNormalCurve R s) = frenetNormalCurve R (s + R * α)` for `R ≠ 0`. -/
theorem axialRot_frenetNormalCurve {R : ℝ} (hR : R ≠ 0) (α s : ℝ) :
    axialRot α (frenetNormalCurve R s) = frenetNormalCurve R (s + R * α) := by
  have hdiv : (s + R * α) / R = s / R + α := by field_simp
  refine fin3_ext ?_ ?_ ?_
  · simp [axialRot_apply_zero, hdiv, Real.cos_add]; ring
  · simp [axialRot_apply_one, hdiv, Real.sin_add]; ring
  · simp

/-- Smoothness of `circleProfileCurve R` on `ℝ`. -/
theorem contDiff_circleProfileCurve (R : ℝ) :
    ContDiff ℝ ⊤ (circleProfileCurve R) := by
  have hdiv : ContDiff ℝ ⊤ (fun s : ℝ ↦ s / R) := contDiff_id.div_const R
  have h1 : ContDiff ℝ ⊤ (fun s : ℝ ↦ (R * Real.cos (s / R)) • basisVec1) :=
    (contDiff_const.mul (Real.contDiff_cos.comp hdiv)).smul contDiff_const
  have h2 : ContDiff ℝ ⊤ (fun s : ℝ ↦ (R * Real.sin (s / R)) • basisVec2) :=
    (contDiff_const.mul (Real.contDiff_sin.comp hdiv)).smul contDiff_const
  have hfun : circleProfileCurve R = fun s : ℝ ↦
      (R * Real.cos (s / R)) • basisVec1 + (R * Real.sin (s / R)) • basisVec2 :=
    funext (circleProfileCurve_def R)
  rw [hfun]
  exact h1.add h2

/-- Smoothness of `frenetTangentCurve R` on `ℝ`. -/
theorem contDiff_frenetTangentCurve (R : ℝ) :
    ContDiff ℝ ⊤ (frenetTangentCurve R) := by
  have hdiv : ContDiff ℝ ⊤ (fun s : ℝ ↦ s / R) := contDiff_id.div_const R
  have h1 : ContDiff ℝ ⊤ (fun s : ℝ ↦ (-Real.sin (s / R)) • basisVec1) :=
    (Real.contDiff_sin.comp hdiv).neg.smul contDiff_const
  have h2 : ContDiff ℝ ⊤ (fun s : ℝ ↦ (Real.cos (s / R)) • basisVec2) :=
    (Real.contDiff_cos.comp hdiv).smul contDiff_const
  have hfun : frenetTangentCurve R = fun s : ℝ ↦
      (-Real.sin (s / R)) • basisVec1 + (Real.cos (s / R)) • basisVec2 :=
    funext (frenetTangentCurve_def R)
  rw [hfun]
  exact h1.add h2

/-- Smoothness of `frenetNormalCurve R` on `ℝ`. -/
theorem contDiff_frenetNormalCurve (R : ℝ) :
    ContDiff ℝ ⊤ (frenetNormalCurve R) := by
  have hdiv : ContDiff ℝ ⊤ (fun s : ℝ ↦ s / R) := contDiff_id.div_const R
  have h1 : ContDiff ℝ ⊤ (fun s : ℝ ↦ (-Real.cos (s / R)) • basisVec1) :=
    (Real.contDiff_cos.comp hdiv).neg.smul contDiff_const
  have h2 : ContDiff ℝ ⊤ (fun s : ℝ ↦ (Real.sin (s / R)) • basisVec2) :=
    (Real.contDiff_sin.comp hdiv).smul contDiff_const
  have hfun : frenetNormalCurve R = fun s : ℝ ↦
      (-Real.cos (s / R)) • basisVec1 - (Real.sin (s / R)) • basisVec2 :=
    funext (frenetNormalCurve_def R)
  rw [hfun]
  exact h1.sub h2

/-- First derivative of `circleProfileCurve R`: $\bm{x}_{0s}^R(s) = \bm{t}(s)$ for `R ≠ 0`. -/
theorem hasDerivAt_circleProfileCurve {R : ℝ} (hR : R ≠ 0) (s : ℝ) :
    HasDerivAt (circleProfileCurve R) (frenetTangentCurve R s) s := by
  have hdiv : HasDerivAt (fun τ : ℝ ↦ τ / R) (1 / R) s := by
    simpa using (hasDerivAt_id s).div_const R
  have hcos := ((Real.hasDerivAt_cos (s / R)).comp s hdiv).const_mul R
  have hsin := ((Real.hasDerivAt_sin (s / R)).comp s hdiv).const_mul R
  have hsum := (hcos.smul_const basisVec1).add (hsin.smul_const basisVec2)
  have hfun : circleProfileCurve R = fun τ : ℝ ↦
      (R * Real.cos (τ / R)) • basisVec1 + (R * Real.sin (τ / R)) • basisVec2 :=
    funext (circleProfileCurve_def R)
  rw [hfun]
  refine hsum.congr_deriv ?_
  refine fin3_ext ?_ ?_ ?_
  · simp; field_simp
  · simp; field_simp
  · simp

/-- First Frenet–Serret formula: $\bm{t}_s(s) = \frac{1}{R}\bm{n}(s)$. -/
theorem hasDerivAt_frenetTangentCurve (R s : ℝ) :
    HasDerivAt (frenetTangentCurve R) ((1 / R) • frenetNormalCurve R s) s := by
  have hdiv : HasDerivAt (fun τ : ℝ ↦ τ / R) (1 / R) s := by
    simpa using (hasDerivAt_id s).div_const R
  have hsin := ((Real.hasDerivAt_sin (s / R)).comp s hdiv).neg
  have hcos := (Real.hasDerivAt_cos (s / R)).comp s hdiv
  have hsum := (hsin.smul_const basisVec1).add (hcos.smul_const basisVec2)
  have hfun : frenetTangentCurve R = fun τ : ℝ ↦
      (-Real.sin (τ / R)) • basisVec1 + (Real.cos (τ / R)) • basisVec2 :=
    funext (frenetTangentCurve_def R)
  rw [hfun]
  refine hsum.congr_deriv ?_
  refine fin3_ext ?_ ?_ ?_ <;> simp <;> ring

/-- Second Frenet–Serret formula: $\bm{n}_s(s) = -\frac{1}{R}\bm{t}(s)$. -/
theorem hasDerivAt_frenetNormalCurve (R s : ℝ) :
    HasDerivAt (frenetNormalCurve R) (-(1 / R) • frenetTangentCurve R s) s := by
  have hdiv : HasDerivAt (fun τ : ℝ ↦ τ / R) (1 / R) s := by
    simpa using (hasDerivAt_id s).div_const R
  have hcos := ((Real.hasDerivAt_cos (s / R)).comp s hdiv).neg
  have hsin := (Real.hasDerivAt_sin (s / R)).comp s hdiv
  have hsum := (hcos.smul_const basisVec1).sub (hsin.smul_const basisVec2)
  have hfun : frenetNormalCurve R = fun τ : ℝ ↦
      (-Real.cos (τ / R)) • basisVec1 - (Real.sin (τ / R)) • basisVec2 :=
    funext (frenetNormalCurve_def R)
  rw [hfun]
  refine hsum.congr_deriv ?_
  refine fin3_ext ?_ ?_ ?_ <;> simp <;> ring

/-- Exact `deriv` of `circleProfileCurve R` for `R ≠ 0`. -/
theorem deriv_circleProfileCurve {R : ℝ} (hR : R ≠ 0) (s : ℝ) :
    deriv (circleProfileCurve R) s = frenetTangentCurve R s :=
  (hasDerivAt_circleProfileCurve hR s).deriv

/-- Exact `deriv` of `frenetTangentCurve R`. -/
theorem deriv_frenetTangentCurve (R s : ℝ) :
    deriv (frenetTangentCurve R) s = (1 / R) • frenetNormalCurve R s :=
  (hasDerivAt_frenetTangentCurve R s).deriv

/-- Exact `deriv` of `frenetNormalCurve R`. -/
theorem deriv_frenetNormalCurve (R s : ℝ) :
    deriv (frenetNormalCurve R) s = -(1 / R) • frenetTangentCurve R s :=
  (hasDerivAt_frenetNormalCurve R s).deriv

/-- Product-rule differentiation of a curve expanded in the Frenet–Serret frame
`τ ↦ u τ • t τ + v τ • n τ + w τ • b`. -/
theorem hasDerivAt_frenetExpansion (R s : ℝ) {u v w : ℝ → ℝ} {u' v' w' : ℝ}
    (hu : HasDerivAt u u' s) (hv : HasDerivAt v v' s) (hw : HasDerivAt w w' s) :
    HasDerivAt
      (fun τ ↦
        u τ • frenetTangentCurve R τ + v τ • frenetNormalCurve R τ + w τ • frenetBinormal)
      ((u' - v s / R) • frenetTangentCurve R s +
        (v' + u s / R) • frenetNormalCurve R s + w' • frenetBinormal) s := by
  have ht := hu.smul (hasDerivAt_frenetTangentCurve R s)
  have hn := hv.smul (hasDerivAt_frenetNormalCurve R s)
  have hb := hw.smul_const frenetBinormal
  refine ((ht.add hn).add hb).congr_deriv ?_
  simp only [smul_smul, sub_smul, add_smul, div_eq_mul_inv]
  module

/-- Pointwise unit norm of `frenetTangentCurve R s`. -/
@[simp]
theorem norm_frenetTangentCurve (R s : ℝ) : ‖frenetTangentCurve R s‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [norm_sq_eq_sum_sq]
  simp only [frenetTangentCurve_apply_zero, frenetTangentCurve_apply_one,
    frenetTangentCurve_apply_two]
  linear_combination Real.sin_sq_add_cos_sq (s / R)

/-- Pointwise unit norm of `frenetNormalCurve R s`. -/
@[simp]
theorem norm_frenetNormalCurve (R s : ℝ) : ‖frenetNormalCurve R s‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [norm_sq_eq_sum_sq]
  simp only [frenetNormalCurve_apply_zero, frenetNormalCurve_apply_one,
    frenetNormalCurve_apply_two]
  linear_combination Real.cos_sq_add_sin_sq (s / R)

/-- Unit norm of `frenetBinormal`. -/
@[simp]
theorem norm_frenetBinormal : ‖frenetBinormal‖ = 1 :=
  norm_basisVec3

/-- Pointwise orthogonality of `frenetTangentCurve R s` and `frenetNormalCurve R s`. -/
@[simp]
theorem inner_frenetTangent_frenetNormal (R s : ℝ) :
    ⟪frenetTangentCurve R s, frenetNormalCurve R s⟫_ℝ = 0 := by
  rw [inner_eq_sum_coords]
  simp only [frenetTangentCurve_apply_zero, frenetTangentCurve_apply_one,
    frenetTangentCurve_apply_two, frenetNormalCurve_apply_zero, frenetNormalCurve_apply_one,
    frenetNormalCurve_apply_two]
  ring

/-- Pointwise orthogonality of `frenetNormalCurve R s` and `frenetTangentCurve R s`. -/
@[simp]
theorem inner_frenetNormal_frenetTangent (R s : ℝ) :
    ⟪frenetNormalCurve R s, frenetTangentCurve R s⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_frenetTangent_frenetNormal]

/-- Pointwise orthogonality of `frenetTangentCurve R s` and `frenetBinormal`. -/
@[simp]
theorem inner_frenetTangent_frenetBinormal (R s : ℝ) :
    ⟪frenetTangentCurve R s, frenetBinormal⟫_ℝ = 0 := by
  rw [frenetBinormal_def, inner_basisVec3_right, frenetTangentCurve_apply_two]

/-- Pointwise orthogonality of `frenetBinormal` and `frenetTangentCurve R s`. -/
@[simp]
theorem inner_frenetBinormal_frenetTangent (R s : ℝ) :
    ⟪frenetBinormal, frenetTangentCurve R s⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_frenetTangent_frenetBinormal]

/-- Pointwise orthogonality of `frenetNormalCurve R s` and `frenetBinormal`. -/
@[simp]
theorem inner_frenetNormal_frenetBinormal (R s : ℝ) :
    ⟪frenetNormalCurve R s, frenetBinormal⟫_ℝ = 0 := by
  rw [frenetBinormal_def, inner_basisVec3_right, frenetNormalCurve_apply_two]

/-- Pointwise orthogonality of `frenetBinormal` and `frenetNormalCurve R s`. -/
@[simp]
theorem inner_frenetBinormal_frenetNormal (R s : ℝ) :
    ⟪frenetBinormal, frenetNormalCurve R s⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_frenetNormal_frenetBinormal]

/-- Self-inner product of `frenetTangentCurve R s` equals `1`. -/
theorem inner_frenetTangent_self (R s : ℝ) :
    ⟪frenetTangentCurve R s, frenetTangentCurve R s⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_frenetTangentCurve, one_pow]

/-- Self-inner product of `frenetNormalCurve R s` equals `1`. -/
theorem inner_frenetNormal_self (R s : ℝ) :
    ⟪frenetNormalCurve R s, frenetNormalCurve R s⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_frenetNormalCurve, one_pow]

/-- Self-inner product of `frenetBinormal` equals `1`. -/
theorem inner_frenetBinormal_self : ⟪frenetBinormal, frenetBinormal⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_frenetBinormal, one_pow]

/-- Pointwise orthonormality of the Frenet–Serret frame `![t(s), n(s), b]`. -/
theorem orthonormal_frenetFrame (R s : ℝ) :
    Orthonormal ℝ ![frenetTangentCurve R s, frenetNormalCurve R s, frenetBinormal] := by
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;> simp

/-- Pointwise expansion of any vector `v : EuclideanSpace ℝ (Fin 3)` in the Frenet–Serret
frame `{t(s), n(s), b}`. -/
theorem eq_frenetFrame_expansion (R s : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    v = ⟪v, frenetTangentCurve R s⟫_ℝ • frenetTangentCurve R s +
      ⟪v, frenetNormalCurve R s⟫_ℝ • frenetNormalCurve R s +
      ⟪v, frenetBinormal⟫_ℝ • frenetBinormal := by
  refine fin3_ext ?_ ?_ ?_
  · simp only [inner_eq_sum_coords, frenetTangentCurve_apply_zero, frenetTangentCurve_apply_one,
      frenetTangentCurve_apply_two, frenetNormalCurve_apply_zero, frenetNormalCurve_apply_one,
      frenetNormalCurve_apply_two, frenetBinormal_def, basisVec3_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, Fin.reduceEq, ↓reduceIte, mul_zero, add_zero]
    linear_combination v 0 * (Real.sin_sq_add_cos_sq (s / R)).symm
  · simp only [inner_eq_sum_coords, frenetTangentCurve_apply_zero, frenetTangentCurve_apply_one,
      frenetTangentCurve_apply_two, frenetNormalCurve_apply_zero, frenetNormalCurve_apply_one,
      frenetNormalCurve_apply_two, frenetBinormal_def, basisVec3_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, Fin.reduceEq, ↓reduceIte, mul_zero, add_zero]
    linear_combination v 1 * (Real.sin_sq_add_cos_sq (s / R)).symm
  · simp [inner_eq_sum_coords, frenetBinormal_def]

/-- Linear independence of the Frenet–Serret frame coefficients. -/
theorem eq_zero_of_frenetFrame_sum (R s : ℝ) {a b c : ℝ}
    (h : a • frenetTangentCurve R s + b • frenetNormalCurve R s + c • frenetBinormal = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have ha : ⟪a • frenetTangentCurve R s + b • frenetNormalCurve R s + c • frenetBinormal,
      frenetTangentCurve R s⟫_ℝ = 0 := by rw [h, inner_zero_left]
  have hb : ⟪a • frenetTangentCurve R s + b • frenetNormalCurve R s + c • frenetBinormal,
      frenetNormalCurve R s⟫_ℝ = 0 := by rw [h, inner_zero_left]
  have hc : ⟪a • frenetTangentCurve R s + b • frenetNormalCurve R s + c • frenetBinormal,
      frenetBinormal⟫_ℝ = 0 := by rw [h, inner_zero_left]
  simp only [inner_add_left, inner_smul_left, starRingEnd_apply, star_trivial,
    inner_frenetTangent_self, inner_frenetNormal_self, inner_frenetBinormal_self,
    inner_frenetNormal_frenetTangent, inner_frenetBinormal_frenetTangent,
    inner_frenetTangent_frenetNormal, inner_frenetBinormal_frenetNormal,
    inner_frenetTangent_frenetBinormal, inner_frenetNormal_frenetBinormal,
    mul_one, mul_zero, add_zero, zero_add] at ha hb hc
  exact ⟨ha, hb, hc⟩

/-- Cross product $\bm{t}(s) \times \bm{n}(s) = \bm{b}$. -/
@[simp]
theorem euclidCross_frenetTangent_frenetNormal (R s : ℝ) :
    euclidCross (frenetTangentCurve R s) (frenetNormalCurve R s) = frenetBinormal := by
  refine fin3_ext ?_ ?_ ?_
  · simp [frenetBinormal_def]
  · simp [frenetBinormal_def]
  · simp only [euclidCross_apply_two, frenetTangentCurve_apply_zero, frenetTangentCurve_apply_one,
      frenetNormalCurve_apply_zero, frenetNormalCurve_apply_one, frenetBinormal_def,
      basisVec3_apply, ↓reduceIte]
    linear_combination Real.sin_sq_add_cos_sq (s / R)

/-- Cross product $\bm{t}(s) \times \bm{b} = -\bm{n}(s)$. -/
@[simp]
theorem euclidCross_frenetTangent_frenetBinormal (R s : ℝ) :
    euclidCross (frenetTangentCurve R s) frenetBinormal = -frenetNormalCurve R s := by
  refine fin3_ext ?_ ?_ ?_ <;> simp [frenetBinormal_def]

/-- Cross product $\bm{n}(s) \times \bm{b} = \bm{t}(s)$. -/
@[simp]
theorem euclidCross_frenetNormal_frenetBinormal (R s : ℝ) :
    euclidCross (frenetNormalCurve R s) frenetBinormal = frenetTangentCurve R s := by
  refine fin3_ext ?_ ?_ ?_ <;> simp [frenetBinormal_def]

/-- Cross product $\bm{x}_{0s}^R(s) \times \bm{x}_{0ss}^R(s) = \frac{1}{R}\bm{e}_3$. -/
theorem euclidCross_frenetTangent_smul_frenetNormal (R s : ℝ) :
    euclidCross (frenetTangentCurve R s) ((1 / R) • frenetNormalCurve R s) =
      (1 / R) • basisVec3 := by
  rw [map_smul, euclidCross_frenetTangent_frenetNormal, frenetBinormal_def]

/-- Identity $\bm{x}_{0s}^R(s) \times \bm{e}_3 = \frac{1}{R}\bm{x}_0^R(s)$ for `R ≠ 0`. -/
theorem euclidCross_frenetTangent_basisVec3 {R : ℝ} (hR : R ≠ 0) (s : ℝ) :
    euclidCross (frenetTangentCurve R s) basisVec3 = (1 / R) • circleProfileCurve R s := by
  rw [← frenetBinormal_def, euclidCross_frenetTangent_frenetBinormal,
    frenetNormalCurve_eq_neg_inv_smul_circleProfileCurve hR, neg_smul, neg_neg]

/-- Orthogonality of $\bm{x}_{0s}^R(s)$ and $\bm{x}_0^R(s)$. -/
theorem inner_frenetTangent_circleProfile (R s : ℝ) :
    ⟪frenetTangentCurve R s, circleProfileCurve R s⟫_ℝ = 0 := by
  rw [circleProfileCurve_eq_neg_smul_frenetNormalCurve, inner_smul_right,
    inner_frenetTangent_frenetNormal, mul_zero]

end FrenetSerret

/-! ### 4. Pointwise Algebraic Identities for the Unified Equation and Perturbation System -/

section PerturbationAlgebra

/-- Forward pointwise reduction of the screw profile equation to the unified second-order
equation: if `‖ys‖ = 1`, `⟪ys, yss⟫_ℝ = 0`, and
`ys × yss = c • ys + Ω • (e₃ × y) + V • e₃`, then
`yss = -(Ω * ⟪ys, y⟫_ℝ) • e₃ + (Ω * ⟪ys, e₃⟫_ℝ) • y - V • (ys × e₃)`. -/
theorem unified_eq_of_screw_profile {ys yss y : EuclideanSpace ℝ (Fin 3)} {c Ω V : ℝ}
    (hys : ‖ys‖ = 1) (horth : ⟪ys, yss⟫_ℝ = 0)
    (heq : euclidCross ys yss = c • ys + Ω • euclidCross basisVec3 y + V • basisVec3) :
    yss = -(Ω * ⟪ys, y⟫_ℝ) • basisVec3 + (Ω * ⟪ys, basisVec3⟫_ℝ) • y -
      V • euclidCross ys basisVec3 := by
  have hcross := congrArg (euclidCross ys) heq
  rw [euclidCross_self_euclidCross_of_norm_eq_one hys horth] at hcross
  simp only [map_add, map_smul, euclidCross_self, smul_zero, zero_add] at hcross
  rw [euclidCross_euclidCross] at hcross
  have hneg := congrArg Neg.neg hcross
  rw [neg_neg] at hneg
  rw [hneg]
  simp only [neg_add_rev, smul_sub, smul_smul, neg_smul]
  module

/-- Orthogonality identity `⟪yss, Ω • (e₃ × y) + V • e₃⟫_ℝ = 0` for any pointwise solution
of the unified equation (giving `g_s = 0` for the tangential slip function). -/
theorem inner_unified_rhs_eq_zero {ys yss y : EuclideanSpace ℝ (Fin 3)} {Ω V : ℝ}
    (heq : yss = -(Ω * ⟪ys, y⟫_ℝ) • basisVec3 + (Ω * ⟪ys, basisVec3⟫_ℝ) • y -
      V • euclidCross ys basisVec3) :
    ⟪yss, Ω • euclidCross basisVec3 y + V • basisVec3⟫_ℝ = 0 := by
  have hyss : yss = -euclidCross ys (Ω • euclidCross basisVec3 y + V • basisVec3) := by
    rw [heq, map_add, map_smul, map_smul, euclidCross_euclidCross]
    simp only [neg_add_rev, smul_sub, smul_smul, neg_smul]
    module
  rw [hyss, inner_neg_left, inner_euclidCross_right_self, neg_zero]

/-- Converse pointwise equivalence from the unified equation back to the screw profile
equation: if `‖ys‖ = 1` and `yss` solves the unified equation, then
`⟪yss, Ω • (e₃ × y) + V • e₃⟫_ℝ = 0` and
`ys × yss = (-⟪ys, Ω • (e₃ × y) + V • e₃⟫_ℝ) • ys + Ω • (e₃ × y) + V • e₃`. -/
theorem screw_profile_of_unified_eq {ys yss y : EuclideanSpace ℝ (Fin 3)} {Ω V : ℝ}
    (hys : ‖ys‖ = 1)
    (heq : yss = -(Ω * ⟪ys, y⟫_ℝ) • basisVec3 + (Ω * ⟪ys, basisVec3⟫_ℝ) • y -
      V • euclidCross ys basisVec3) :
    ⟪yss, Ω • euclidCross basisVec3 y + V • basisVec3⟫_ℝ = 0 ∧
      euclidCross ys yss =
        (-⟪ys, Ω • euclidCross basisVec3 y + V • basisVec3⟫_ℝ) • ys +
          Ω • euclidCross basisVec3 y + V • basisVec3 := by
  refine ⟨inner_unified_rhs_eq_zero heq, ?_⟩
  set w := Ω • euclidCross basisVec3 y + V • basisVec3
  have hyss : yss = -euclidCross ys w := by
    rw [heq]
    dsimp [w]
    rw [map_add, map_smul, map_smul, euclidCross_euclidCross]
    simp only [neg_add_rev, smul_sub, smul_smul, neg_smul]
    module
  rw [hyss, map_neg, euclidCross_euclidCross, real_inner_self_eq_norm_sq, hys, one_pow,
    one_smul]
  dsimp [w]
  module

/-- Tangential perturbation residual $\mathcal{T}$ in the Frenet–Serret frame. -/
def pertTangential (R Ω δV u uss vs ws : ℝ) : ℝ :=
  -uss + (1 / R) * vs + Ω * u * ws - δV * (vs + (1 / R) * u)

/-- Normal perturbation residual $\mathcal{N}$ in the Frenet–Serret frame. -/
def pertNormal (R Ω δV us v vss ws : ℝ) : ℝ :=
  -vss - (1 / R) * us - R * Ω * ws + Ω * v * ws + δV * (1 + us - (1 / R) * v)

/-- Binormal perturbation residual $\mathcal{B}$ in the Frenet–Serret frame. -/
def pertBinormal (R Ω u us v vs wss : ℝ) : ℝ :=
  -wss + R * Ω * vs - Ω * u * us - Ω * v * vs

/-- Arc-length perturbation defect $\mathcal{C}$ such that $|\bm{y}_s|^2 = 1 + 2\mathcal{C}$. -/
def pertArcDefect (R u us v vs ws : ℝ) : ℝ :=
  us - (1 / R) * v + (1 / 2) * ((us - (1 / R) * v) ^ 2 + (vs + (1 / R) * u) ^ 2 + ws ^ 2)

/-- Definitional unfolding of `pertTangential`. -/
theorem pertTangential_def (R Ω δV u uss vs ws : ℝ) :
    pertTangential R Ω δV u uss vs ws =
      -uss + (1 / R) * vs + Ω * u * ws - δV * (vs + (1 / R) * u) := rfl

/-- Definitional unfolding of `pertNormal`. -/
theorem pertNormal_def (R Ω δV us v vss ws : ℝ) :
    pertNormal R Ω δV us v vss ws =
      -vss - (1 / R) * us - R * Ω * ws + Ω * v * ws + δV * (1 + us - (1 / R) * v) := rfl

/-- Definitional unfolding of `pertBinormal`. -/
theorem pertBinormal_def (R Ω u us v vs wss : ℝ) :
    pertBinormal R Ω u us v vs wss =
      -wss + R * Ω * vs - Ω * u * us - Ω * v * vs := rfl

/-- Definitional unfolding of `pertArcDefect`. -/
theorem pertArcDefect_def (R u us v vs ws : ℝ) :
    pertArcDefect R u us v vs ws =
      us - (1 / R) * v +
        (1 / 2) * ((us - (1 / R) * v) ^ 2 + (vs + (1 / R) * u) ^ 2 + ws ^ 2) := rfl

/-- Pointwise Frenet–Serret decomposition of the unified equation around `circleProfileCurve R s`:
expressing `y`, `ys`, and `yss` in the Frenet–Serret frame `{t(s), n(s), b}` turns the
unified residual into `pertTangential • t + pertNormal • n + pertBinormal • b`. -/
theorem unified_pert_eq_frenet_comb
    {R Ω δV s u us uss v vs vss w ws wss : ℝ} (hR : R ≠ 0)
    {y ys yss : EuclideanSpace ℝ (Fin 3)}
    (hy : y = circleProfileCurve R s + u • frenetTangentCurve R s +
      v • frenetNormalCurve R s + w • frenetBinormal)
    (hys : ys = (1 + us - v / R) • frenetTangentCurve R s +
      (vs + u / R) • frenetNormalCurve R s + ws • frenetBinormal)
    (hyss : yss = (uss - (2 / R) * vs - (1 / R ^ 2) * u) • frenetTangentCurve R s +
      (1 / R + vss + (2 / R) * us - (1 / R ^ 2) * v) • frenetNormalCurve R s +
      wss • frenetBinormal) :
    -yss - (Ω * ⟪ys, y⟫_ℝ) • frenetBinormal + (Ω * ⟪ys, frenetBinormal⟫_ℝ) • y -
        (1 / R + δV) • euclidCross ys frenetBinormal =
      pertTangential R Ω δV u uss vs ws • frenetTangentCurve R s +
        pertNormal R Ω δV us v vss ws • frenetNormalCurve R s +
        pertBinormal R Ω u us v vs wss • frenetBinormal := by
  have hy' : y = u • frenetTangentCurve R s + (v - R) • frenetNormalCurve R s +
      w • frenetBinormal := by
    rw [hy, circleProfileCurve_eq_neg_smul_frenetNormalCurve, sub_smul, neg_smul]
    module
  have hinner_ys_y : ⟪ys, y⟫_ℝ = u * us + v * vs - R * vs + w * ws := by
    rw [hys, hy']
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      starRingEnd_apply, star_trivial, inner_frenetTangent_self, inner_frenetNormal_self,
      inner_frenetBinormal_self, inner_frenetTangent_frenetNormal,
      inner_frenetNormal_frenetTangent, inner_frenetTangent_frenetBinormal,
      inner_frenetBinormal_frenetTangent, inner_frenetNormal_frenetBinormal,
      inner_frenetBinormal_frenetNormal, mul_one, mul_zero, add_zero, zero_add]
    field_simp
    ring
  have hinner_ys_b : ⟪ys, frenetBinormal⟫_ℝ = ws := by
    rw [hys]
    simp only [inner_add_left, inner_smul_left, starRingEnd_apply, star_trivial,
      inner_frenetTangent_frenetBinormal, inner_frenetNormal_frenetBinormal,
      inner_frenetBinormal_self, mul_zero, mul_one, zero_add]
  have hcross_ys_b : euclidCross ys frenetBinormal =
      (vs + u / R) • frenetTangentCurve R s -
        (1 + us - v / R) • frenetNormalCurve R s := by
    rw [hys, euclidCross_add_left, euclidCross_add_left,
      euclidCross_smul_left, euclidCross_smul_left, euclidCross_smul_left,
      euclidCross_frenetTangent_frenetBinormal, euclidCross_frenetNormal_frenetBinormal,
      euclidCross_self, smul_zero, add_zero]
    module
  rw [hinner_ys_y, hinner_ys_b, hcross_ys_b, hyss, hy']
  simp only [pertTangential_def, pertNormal_def, pertBinormal_def]
  have hT : -(uss - (2 / R) * vs - (1 / R ^ 2) * u) + Ω * ws * u -
        (1 / R + δV) * (vs + u / R) =
      -uss + (1 / R) * vs + Ω * u * ws - δV * (vs + (1 / R) * u) := by
    field_simp
    ring
  have hN : -(1 / R + vss + (2 / R) * us - (1 / R ^ 2) * v) + Ω * ws * (v - R) +
        (1 / R + δV) * (1 + us - v / R) =
      -vss - (1 / R) * us - R * Ω * ws + Ω * v * ws + δV * (1 + us - (1 / R) * v) := by
    field_simp
    ring
  have hB : -wss - Ω * (u * us + v * vs - R * vs + w * ws) + Ω * ws * w =
      -wss + R * Ω * vs - Ω * u * us - Ω * v * vs := by
    ring
  rw [← hT, ← hN, ← hB]
  simp only [smul_add, smul_sub]
  module

/-- Squared Euclidean norm of the perturbed tangent vector `ys` in terms of `pertArcDefect`. -/
theorem norm_sq_frenetPertDeriv_eq {R s u us v vs ws : ℝ}
    {ys : EuclideanSpace ℝ (Fin 3)}
    (hys : ys = (1 + us - v / R) • frenetTangentCurve R s +
      (vs + u / R) • frenetNormalCurve R s + ws • frenetBinormal) :
    ‖ys‖ ^ 2 = 1 + 2 * pertArcDefect R u us v vs ws := by
  rw [← real_inner_self_eq_norm_sq, hys]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    starRingEnd_apply, star_trivial, inner_frenetTangent_self, inner_frenetNormal_self,
    inner_frenetBinormal_self, inner_frenetTangent_frenetNormal,
    inner_frenetNormal_frenetTangent, inner_frenetTangent_frenetBinormal,
    inner_frenetBinormal_frenetTangent, inner_frenetNormal_frenetBinormal,
    inner_frenetBinormal_frenetNormal]
  rw [pertArcDefect_def, div_eq_inv_mul, div_eq_inv_mul, one_div]
  ring

/-- Pointwise inner-product identity coupling `pertTangential`, `pertNormal`, `pertBinormal`
to the negative derivative of `pertArcDefect` for `R ≠ 0`. -/
theorem pertTangential_normal_binormal_arc_id {R : ℝ} (hR : R ≠ 0)
    (Ω δV u us uss v vs vss ws wss : ℝ) :
    (1 + us - v / R) * pertTangential R Ω δV u uss vs ws +
      (vs + u / R) * pertNormal R Ω δV us v vss ws +
      ws * pertBinormal R Ω u us v vs wss =
      -((1 + us - v / R) * (uss - vs / R) + (vs + u / R) * (vss + us / R) + ws * wss) := by
  simp only [pertTangential_def, pertNormal_def, pertBinormal_def]
  field_simp
  ring

/-- Derivative of `pertArcDefect` along twice-differentiable coordinate profiles `(u, v, w)`. -/
theorem hasDerivAt_pertArcDefect (R s : ℝ) {u u₁ v v₁ w₁ : ℝ → ℝ}
    {u' u'' v' v'' w'' : ℝ}
    (hu : HasDerivAt u u' s) (hu₁ : HasDerivAt u₁ u'' s)
    (hv : HasDerivAt v v' s) (hv₁ : HasDerivAt v₁ v'' s)
    (hw₁ : HasDerivAt w₁ w'' s)
    (hu_eq : u₁ s = u') (hv_eq : v₁ s = v') :
    HasDerivAt (fun τ ↦ pertArcDefect R (u τ) (u₁ τ) (v τ) (v₁ τ) (w₁ τ))
      ((1 + u₁ s - v s / R) * (u'' - v₁ s / R) +
        (v₁ s + u s / R) * (v'' + u₁ s / R) + w₁ s * w'') s := by
  have ha : HasDerivAt (fun τ ↦ u₁ τ - (1 / R) * v τ) (u'' - (1 / R) * v') s :=
    hu₁.sub (hv.const_mul (1 / R))
  have hb : HasDerivAt (fun τ ↦ v₁ τ + (1 / R) * u τ) (v'' + (1 / R) * u') s :=
    hv₁.add (hu.const_mul (1 / R))
  have hsq : HasDerivAt (fun τ ↦
      (1 / 2) * ((u₁ τ - (1 / R) * v τ) * (u₁ τ - (1 / R) * v τ) +
        (v₁ τ + (1 / R) * u τ) * (v₁ τ + (1 / R) * u τ) + w₁ τ * w₁ τ))
      ((1 / 2) *
        (((u'' - (1 / R) * v') * (u₁ s - (1 / R) * v s) +
          (u₁ s - (1 / R) * v s) * (u'' - (1 / R) * v')) +
        ((v'' + (1 / R) * u') * (v₁ s + (1 / R) * u s) +
          (v₁ s + (1 / R) * u s) * (v'' + (1 / R) * u')) +
        (w'' * w₁ s + w₁ s * w''))) s :=
    (((ha.mul ha).add (hb.mul hb)).add (hw₁.mul hw₁)).const_mul (1 / 2)
  have hfull : (fun τ ↦ pertArcDefect R (u τ) (u₁ τ) (v τ) (v₁ τ) (w₁ τ)) =
      fun τ ↦ (u₁ τ - (1 / R) * v τ) +
        (1 / 2) * ((u₁ τ - (1 / R) * v τ) * (u₁ τ - (1 / R) * v τ) +
          (v₁ τ + (1 / R) * u τ) * (v₁ τ + (1 / R) * u τ) + w₁ τ * w₁ τ) := by
    funext τ
    rw [pertArcDefect_def, sq, sq, sq]
  rw [hfull]
  refine (ha.add hsq).congr_deriv ?_
  rw [hu_eq, hv_eq]
  simp only [div_eq_inv_mul]
  ring

end PerturbationAlgebra

end VortexFilament

end Papers.arxiv_2604_15655

end
