module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masanori Nakazato, "Affine Angles via Area
   Cross Ratio and Isoptic Hyperbolas", arXiv:2603.22218, https://arxiv.org/abs/2603.22218.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Projectivization.CrossRatio
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Affine Angle Geometry

This module establishes the foundational definitions and basic algebraic identities for
Masanori Nakazato, *Affine Angles via Area Cross Ratio and Isoptic Hyperbolas*
(`arXiv:2603.22218v2`, Section 2 and Section 3).

## Main declarations

* `Papers.arxiv_2603_22218.Plane`: the real affine coordinate plane `Fin 2 → ℝ`.
* `Papers.arxiv_2603_22218.mkPt`: point constructor `![x, y] : Plane`.
* `Papers.arxiv_2603_22218.signedArea`: signed triangle area
  `[XYZ] = (1 / 2) * det(Y - X, Z - X)`.
* `Papers.arxiv_2603_22218.RefDirections`: ordered pair of linearly independent reference
  directions `(u, v)` on the line at infinity.
* `Papers.arxiv_2603_22218.TransversalLine`: auxiliary line `Λ = {X | f (X - O) = 1}`
  intersecting both reference lines `U = O + ℝ u` and `V = O + ℝ v`.
* `Papers.arxiv_2603_22218.sigmaLambda`: the `Λ`-area ratio `σ_Λ(L) = [O P_L P_U] / [O P_L P_V]`.
* `Papers.arxiv_2603_22218.areaCrossRatio`: the area cross-ratio `CR_area(L₁, L₂; R₁, R₂)` on
  `OnePoint ℝ` via `OnePoint.projCrossRatio`.
* `Papers.arxiv_2603_22218.crossRatioReal`: the finite real cross-ratio formula
  `((a - c) * (b - d)) / ((a - d) * (b - c))`.
* `Papers.arxiv_2603_22218.canonicalSlopeRatio`: the normalized slope ratio
  `σ_{u,v}(w) = det(w, u) / det(w, v)`.
* `Papers.arxiv_2603_22218.SameComponent`: predicate asserting that two directions lie in the
  same connected component of `ℙ ℝ (Fin 2 → ℝ) \ {[u], [v]}`.
* `Papers.arxiv_2603_22218.affineAngle`: the `(u, v)`-affine angle `φ_{u,v}(O; A, B)`.

## Source correspondence

Citing `affine-angles-acr.tex` (`arXiv:2603.22218v2`):

* Signed area `[XYZ]` (`affine-angles-acr.tex:242-246`): `signedArea`, `signedArea_def`.
* Definition 1 (`Λ`-Area Ratio, `affine-angles-acr.tex:249-259`): `TransversalLine`,
  `sigmaLambda`, `sigmaLambda_def`.
* Definition 2 (Area Cross Ratio, `affine-angles-acr.tex:322-336`): `crossRatioReal`,
  `areaCrossRatio`, `areaCrossRatio_def`.
* Definition 3 (Affine Angle via the Area Cross Ratio, `affine-angles-acr.tex:495-509`):
  `canonicalSlopeRatio`, `SameComponent`, `affineAngle`, `affineAngle_def`.

## Formalization notes

None in this module; see `README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2603_22218

open scoped LinearAlgebra.Projectivization

noncomputable section

/-- The real affine plane `ℝ²`, represented as `Fin 2 → ℝ` for direct compatibility with
`Projectivization.detFinTwo` and `Projectivization.crossRatio`. -/
abbrev Plane : Type := Fin 2 → ℝ

/-- Construct a point `(x, y)` in `Plane`. -/
def mkPt (x y : ℝ) : Plane := ![x, y]

/-- Defining formula for `mkPt`. -/
theorem mkPt_def (x y : ℝ) : mkPt x y = ![x, y] := by
  delta mkPt; rfl

/-- First coordinate of `mkPt x y`. -/
@[simp] theorem mkPt_zero (x y : ℝ) : mkPt x y 0 = x := by
  rw [mkPt_def]; rfl

/-- Second coordinate of `mkPt x y`. -/
@[simp] theorem mkPt_one (x y : ℝ) : mkPt x y 1 = y := by
  rw [mkPt_def]; rfl

/-- Extensionality lemma for points in `Plane`. -/
theorem plane_ext {P Q : Plane} (h0 : P 0 = Q 0) (h1 : P 1 = Q 1) : P = Q := by
  ext i
  fin_cases i <;> assumption

/-- Every point `P : Plane` equals `mkPt (P 0) (P 1)`. -/
@[simp] theorem mkPt_coords (P : Plane) : mkPt (P 0) (P 1) = P :=
  plane_ext (mkPt_zero _ _) (mkPt_one _ _)

/-- Signed area `[XYZ] = (1 / 2) * det(Y - X, Z - X)` of triangle `XYZ` in `Plane`. -/
def signedArea (X Y Z : Plane) : ℝ :=
  (1 / 2 : ℝ) * Projectivization.detFinTwo (Y - X) (Z - X)

/-- Defining formula for `signedArea`. -/
theorem signedArea_def (X Y Z : Plane) :
    signedArea X Y Z = (1 / 2 : ℝ) * Projectivization.detFinTwo (Y - X) (Z - X) := by
  delta signedArea; rfl

/-- Explicit coordinate formula for `signedArea`. -/
theorem signedArea_eq (X Y Z : Plane) :
    signedArea X Y Z =
      (1 / 2 : ℝ) * ((Y 0 - X 0) * (Z 1 - X 1) - (Y 1 - X 1) * (Z 0 - X 0)) := by
  rw [signedArea_def, Projectivization.detFinTwo_def]
  simp only [Pi.sub_apply]

/-- Signed area vanishes when the second and third vertices coincide. -/
@[simp] theorem signedArea_self_right (X Y : Plane) : signedArea X Y Y = 0 := by
  simp [signedArea_def]

/-- Swapping the second and third vertices negates `signedArea`. -/
theorem signedArea_swap_right (X Y Z : Plane) : signedArea X Z Y = -signedArea X Y Z := by
  rw [signedArea_def, signedArea_def, Projectivization.detFinTwo_swap]
  ring

/-- An affine equivalence `T : Plane ≃ᵃ[ℝ] Plane` scales `signedArea` by the determinant of its
linear part. -/
theorem signedArea_affineEquiv (T : Plane ≃ᵃ[ℝ] Plane) (X Y Z : Plane) :
    signedArea (T X) (T Y) (T Z) =
      (LinearMap.toMatrix' T.linear.toLinearMap).det * signedArea X Y Z := by
  have hXY : T Y - T X = (LinearMap.toMatrix' T.linear.toLinearMap).mulVec (Y - X) := by
    have hY : Y = (Y - X) +ᵥ X := (sub_add_cancel Y X).symm
    conv_lhs => rw [hY, T.map_vadd, vadd_eq_add, add_sub_cancel_right]
    rw [LinearMap.toMatrix'_mulVec]
    rfl
  have hXZ : T Z - T X = (LinearMap.toMatrix' T.linear.toLinearMap).mulVec (Z - X) := by
    have hZ : Z = (Z - X) +ᵥ X := (sub_add_cancel Z X).symm
    conv_lhs => rw [hZ, T.map_vadd, vadd_eq_add, add_sub_cancel_right]
    rw [LinearMap.toMatrix'_mulVec]
    rfl
  rw [signedArea_def, hXY, hXZ, Projectivization.detFinTwo_mulVec, signedArea_def]
  ring

/-- An ordered pair of linearly independent reference directions `(u, v)` in `Plane`,
representing two distinct directions on the line at infinity. -/
@[ext]
structure RefDirections where
  /-- First reference direction vector `u`. -/
  u : Plane
  /-- Second reference direction vector `v`. -/
  v : Plane
  /-- Linear independence of `u` and `v`, expressed via nonvanishing planar determinant. -/
  det_ne_zero : Projectivization.detFinTwo u v ≠ 0

/-- Standard coordinate axis directions `u = (1, 0)` and `v = (0, 1)`. -/
def RefDirections.std : RefDirections where
  u := mkPt 1 0
  v := mkPt 0 1
  det_ne_zero := by
    rw [Projectivization.detFinTwo_def]
    simp

/-- Evaluating `u` on `RefDirections.std`. -/
@[simp] theorem RefDirections.std_u : RefDirections.std.u = mkPt 1 0 := by
  delta RefDirections.std; rfl

/-- Evaluating `v` on `RefDirections.std`. -/
@[simp] theorem RefDirections.std_v : RefDirections.std.v = mkPt 0 1 := by
  delta RefDirections.std; rfl

/-- Diagonal reference directions `u = (1, 1)` and `v = (1, -1)` used in normalized isoptics. -/
def RefDirections.diag : RefDirections where
  u := mkPt 1 1
  v := mkPt 1 (-1)
  det_ne_zero := by
    rw [Projectivization.detFinTwo_def]
    norm_num

/-- Evaluating `u` on `RefDirections.diag`. -/
@[simp] theorem RefDirections.diag_u : RefDirections.diag.u = mkPt 1 1 := by
  delta RefDirections.diag; rfl

/-- Evaluating `v` on `RefDirections.diag`. -/
@[simp] theorem RefDirections.diag_v : RefDirections.diag.v = mkPt 1 (-1) := by
  delta RefDirections.diag; rfl

/-- Each reference direction `u` is nonzero. -/
theorem RefDirections.u_ne_zero (d : RefDirections) : d.u ≠ 0 := by
  intro hu
  have h := d.det_ne_zero
  rw [hu, Projectivization.detFinTwo_zero_left] at h
  exact h rfl

/-- Each reference direction `v` is nonzero. -/
theorem RefDirections.v_ne_zero (d : RefDirections) : d.v ≠ 0 := by
  intro hv
  have h := d.det_ne_zero
  rw [hv, Projectivization.detFinTwo_zero_right] at h
  exact h rfl

/-- Nonzero scalar multiples of `d.u` and `d.v` form a valid `RefDirections`. -/
def RefDirections.smul (d : RefDirections) {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) : RefDirections where
  u := a • d.u
  v := b • d.v
  det_ne_zero := by
    rw [Projectivization.detFinTwo_smul_left, Projectivization.detFinTwo_smul_right]
    exact mul_ne_zero ha (mul_ne_zero hb d.det_ne_zero)

/-- Transport `RefDirections` along a linear equivalence `e : Plane ≃ₗ[ℝ] Plane`. -/
def RefDirections.mapLinear (d : RefDirections) (e : Plane ≃ₗ[ℝ] Plane) : RefDirections where
  u := e d.u
  v := e d.v
  det_ne_zero := by
    have hu : e d.u = (LinearMap.toMatrix' e.toLinearMap).mulVec d.u := by
      rw [LinearMap.toMatrix'_mulVec]; rfl
    have hv : e d.v = (LinearMap.toMatrix' e.toLinearMap).mulVec d.v := by
      rw [LinearMap.toMatrix'_mulVec]; rfl
    rw [hu, hv, Projectivization.detFinTwo_mulVec]
    have hinv :
        (LinearMap.toMatrix' e.toLinearMap) * (LinearMap.toMatrix' e.symm.toLinearMap) = 1 := by
      rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self,
        LinearEquiv.refl_toLinearMap, LinearMap.toMatrix'_id]
    have hdet : (LinearMap.toMatrix' e.toLinearMap).det ≠ 0 := by
      intro h0
      have h1 := congrArg Matrix.det hinv
      rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
      exact zero_ne_one h1
    exact mul_ne_zero hdet d.det_ne_zero

/-- First reference direction of `d.mapLinear e`. -/
@[simp] theorem RefDirections.mapLinear_u (d : RefDirections) (e : Plane ≃ₗ[ℝ] Plane) :
    (d.mapLinear e).u = e d.u := by
  have _ := d.u; delta RefDirections.mapLinear; rfl

/-- Second reference direction of `d.mapLinear e`. -/
@[simp] theorem RefDirections.mapLinear_v (d : RefDirections) (e : Plane ≃ₗ[ℝ] Plane) :
    (d.mapLinear e).v = e d.v := by
  have _ := d.v; delta RefDirections.mapLinear; rfl

/-- An auxiliary line `Λ = {X | f (X - O) = 1}` intersecting both reference lines `U = O + ℝ u`
and `V = O + ℝ v`. -/
@[ext]
structure TransversalLine (d : RefDirections) where
  /-- Linear functional defining `Λ = {X | f (X - O) = 1}`. -/
  f : Plane →ₗ[ℝ] ℝ
  /-- `Λ` intersects `U = O + ℝ u` at a finite point `O + (f u)⁻¹ • u`. -/
  fu_ne_zero : f d.u ≠ 0
  /-- `Λ` intersects `V = O + ℝ v` at a finite point `O + (f v)⁻¹ • v`. -/
  fv_ne_zero : f d.v ≠ 0

/-- Intersection point `P_U = Λ ∩ U` for a transversal line `Λ` at vertex `O`. -/
def TransversalLine.pointU {d : RefDirections} (Λ : TransversalLine d) (O : Plane) : Plane :=
  O + (Λ.f d.u)⁻¹ • d.u

/-- Defining formula for `TransversalLine.pointU`. -/
theorem TransversalLine.pointU_def {d : RefDirections} (Λ : TransversalLine d) (O : Plane) :
    Λ.pointU O = O + (Λ.f d.u)⁻¹ • d.u := by
  delta TransversalLine.pointU; rfl

/-- Intersection point `P_V = Λ ∩ V` for a transversal line `Λ` at vertex `O`. -/
def TransversalLine.pointV {d : RefDirections} (Λ : TransversalLine d) (O : Plane) : Plane :=
  O + (Λ.f d.v)⁻¹ • d.v

/-- Defining formula for `TransversalLine.pointV`. -/
theorem TransversalLine.pointV_def {d : RefDirections} (Λ : TransversalLine d) (O : Plane) :
    Λ.pointV O = O + (Λ.f d.v)⁻¹ • d.v := by
  delta TransversalLine.pointV; rfl

/-- Intersection point `P_L = Λ ∩ L` of `Λ` with the line `L = O + ℝ w`. -/
def TransversalLine.pointDir {d : RefDirections} (Λ : TransversalLine d) (O w : Plane) : Plane :=
  O + (Λ.f w)⁻¹ • w

/-- Defining formula for `TransversalLine.pointDir`. -/
theorem TransversalLine.pointDir_def {d : RefDirections} (Λ : TransversalLine d) (O w : Plane) :
    Λ.pointDir O w = O + (Λ.f w)⁻¹ • w := by
  delta TransversalLine.pointDir; rfl

/-- The `Λ`-area ratio `σ_Λ(L) = [O P_L P_U] / [O P_L P_V]` for a line `L = O + ℝ w`. -/
def sigmaLambda {d : RefDirections} (Λ : TransversalLine d) (O w : Plane) : ℝ :=
  signedArea O (Λ.pointDir O w) (Λ.pointU O) / signedArea O (Λ.pointDir O w) (Λ.pointV O)

/-- Defining formula for `sigmaLambda`. -/
theorem sigmaLambda_def {d : RefDirections} (Λ : TransversalLine d) (O w : Plane) :
    sigmaLambda Λ O w =
      signedArea O (Λ.pointDir O w) (Λ.pointU O) / signedArea O (Λ.pointDir O w) (Λ.pointV O) := by
  delta sigmaLambda; rfl

/-- Explicit factorization of `sigmaLambda Λ O w` into a `Λ`-dependent constant and the
canonical slope ratio `det(w, u) / det(w, v)`. -/
theorem sigmaLambda_eq {d : RefDirections} (Λ : TransversalLine d) (O w : Plane)
    (hfw : Λ.f w ≠ 0) (hwv : Projectivization.detFinTwo w d.v ≠ 0) :
    sigmaLambda Λ O w =
      (Λ.f d.v / Λ.f d.u) *
        (Projectivization.detFinTwo w d.u / Projectivization.detFinTwo w d.v) := by
  have hPU : Λ.pointU O - O = (Λ.f d.u)⁻¹ • d.u := by
    rw [TransversalLine.pointU_def]; exact add_sub_cancel_left O _
  have hPV : Λ.pointV O - O = (Λ.f d.v)⁻¹ • d.v := by
    rw [TransversalLine.pointV_def]; exact add_sub_cancel_left O _
  have hPL : Λ.pointDir O w - O = (Λ.f w)⁻¹ • w := by
    rw [TransversalLine.pointDir_def]; exact add_sub_cancel_left O _
  rw [sigmaLambda_def, signedArea_def, signedArea_def, hPL, hPU, hPV]
  rw [Projectivization.detFinTwo_smul_left, Projectivization.detFinTwo_smul_right]
  rw [Projectivization.detFinTwo_smul_left, Projectivization.detFinTwo_smul_right]
  have hinv_w : (Λ.f w)⁻¹ ≠ 0 := inv_ne_zero hfw
  have hinv_u : (Λ.f d.u)⁻¹ ≠ 0 := inv_ne_zero Λ.fu_ne_zero
  have hinv_v : (Λ.f d.v)⁻¹ ≠ 0 := inv_ne_zero Λ.fv_ne_zero
  field_simp [hinv_w, hinv_u, hinv_v, Λ.fu_ne_zero, Λ.fv_ne_zero, hwv]

/-- Scaling a direction vector `w` by a nonzero scalar `c` leaves `sigmaLambda` unchanged. -/
theorem sigmaLambda_smul {d : RefDirections} (Λ : TransversalLine d) (O w : Plane)
    {c : ℝ} (hc : c ≠ 0) :
    sigmaLambda Λ O (c • w) = sigmaLambda Λ O w := by
  have hdir : Λ.pointDir O (c • w) = Λ.pointDir O w := by
    rw [TransversalLine.pointDir_def, TransversalLine.pointDir_def]
    simp only [map_smul, smul_eq_mul, mul_inv, smul_smul]
    have hmul : (c⁻¹ * (Λ.f w)⁻¹) * c = (Λ.f w)⁻¹ := by
      rw [mul_comm c⁻¹, mul_assoc, inv_mul_cancel₀ hc, mul_one]
    rw [hmul]
  rw [sigmaLambda_def, sigmaLambda_def, hdir]

/-- Real-valued cross-ratio `((a - c) * (b - d)) / ((a - d) * (b - c))` matching the paper's
convention `cr(x, y; 0, ∞) = x / y` and `OnePoint.projCrossRatio`. -/
def crossRatioReal (a b c d : ℝ) : ℝ :=
  (a - c) * (b - d) / ((a - d) * (b - c))

/-- Defining formula for `crossRatioReal`. -/
theorem crossRatioReal_def (a b c d : ℝ) :
    crossRatioReal a b c d = (a - c) * (b - d) / ((a - d) * (b - c)) := by
  delta crossRatioReal; rfl

/-- `crossRatioReal` equals `OnePoint.projCrossRatio` on distinct denominator entries. -/
theorem onePoint_crossRatio_coe_eq_crossRatioReal {a b c d : ℝ} (had : a ≠ d) (hbc : b ≠ c) :
    OnePoint.projCrossRatio (a : OnePoint ℝ) (b : OnePoint ℝ) (c : OnePoint ℝ) (d : OnePoint ℝ) =
      ((crossRatioReal a b c d : ℝ) : OnePoint ℝ) := by
  classical
  rw [OnePoint.projCrossRatio_coe had hbc, crossRatioReal_def]

/-- Area cross-ratio `CR_area(L₁, L₂; R₁, R₂)` defined via `OnePoint.projCrossRatio` of `Λ`-area
ratios, matching the paper's projective cross-ratio convention `cr(x, y; 0, ∞) = x / y`. -/
def areaCrossRatio {d : RefDirections} (Λ : TransversalLine d) (O w₁ w₂ z₁ z₂ : Plane) :
    OnePoint ℝ :=
  OnePoint.projCrossRatio
    (sigmaLambda Λ O w₁ : OnePoint ℝ)
    (sigmaLambda Λ O w₂ : OnePoint ℝ)
    (sigmaLambda Λ O z₁ : OnePoint ℝ)
    (sigmaLambda Λ O z₂ : OnePoint ℝ)

/-- Defining formula for `areaCrossRatio`. -/
theorem areaCrossRatio_def {d : RefDirections} (Λ : TransversalLine d) (O w₁ w₂ z₁ z₂ : Plane) :
    areaCrossRatio Λ O w₁ w₂ z₁ z₂ =
      OnePoint.projCrossRatio
        (sigmaLambda Λ O w₁ : OnePoint ℝ)
        (sigmaLambda Λ O w₂ : OnePoint ℝ)
        (sigmaLambda Λ O z₁ : OnePoint ℝ)
        (sigmaLambda Λ O z₂ : OnePoint ℝ) := by
  delta areaCrossRatio; rfl

/-- Canonical slope ratio `σ_{u,v}(w) = det(w, u) / det(w, v)` of a direction vector `w` with
respect to reference directions `(u, v)`. -/
def canonicalSlopeRatio (d : RefDirections) (w : Plane) : ℝ :=
  Projectivization.detFinTwo w d.u / Projectivization.detFinTwo w d.v

/-- Defining formula for `canonicalSlopeRatio`. -/
theorem canonicalSlopeRatio_def (d : RefDirections) (w : Plane) :
    canonicalSlopeRatio d w =
      Projectivization.detFinTwo w d.u / Projectivization.detFinTwo w d.v := by
  have _ := d.u; delta canonicalSlopeRatio; rfl

/-- `canonicalSlopeRatio` is invariant under nonzero scalar multiplication. -/
@[simp] theorem canonicalSlopeRatio_smul (d : RefDirections) {c : ℝ} (hc : c ≠ 0) (w : Plane) :
    canonicalSlopeRatio d (c • w) = canonicalSlopeRatio d w := by
  rw [canonicalSlopeRatio_def, canonicalSlopeRatio_def,
    Projectivization.detFinTwo_smul_left, Projectivization.detFinTwo_smul_left,
    mul_div_mul_left _ _ hc]

/-- `canonicalSlopeRatio` is nonzero whenever `w` is not parallel to `u` or `v`. -/
theorem canonicalSlopeRatio_ne_zero {d : RefDirections} {w : Plane}
    (hwu : Projectivization.detFinTwo w d.u ≠ 0) (hwv : Projectivization.detFinTwo w d.v ≠ 0) :
    canonicalSlopeRatio d w ≠ 0 := by
  rw [canonicalSlopeRatio_def]
  exact div_ne_zero hwu hwv

/-- Predicate asserting that two direction vectors `w₁, w₂` lie in the same connected component of
`ℙ ℝ (Fin 2 → ℝ) \ {[u], [v]}`, i.e., `σ_{u,v}(w₁) * σ_{u,v}(w₂) > 0`. -/
def SameComponent (d : RefDirections) (w₁ w₂ : Plane) : Prop :=
  0 < canonicalSlopeRatio d w₁ * canonicalSlopeRatio d w₂

/-- Defining equivalence for `SameComponent`. -/
theorem sameComponent_iff (d : RefDirections) (w₁ w₂ : Plane) :
    SameComponent d w₁ w₂ ↔ 0 < canonicalSlopeRatio d w₁ * canonicalSlopeRatio d w₂ := by
  have _ := d.u; delta SameComponent; rfl

/-- Symmetry of `SameComponent`. -/
theorem SameComponent.symm {d : RefDirections} {w₁ w₂ : Plane} (h : SameComponent d w₁ w₂) :
    SameComponent d w₂ w₁ := by
  rw [sameComponent_iff] at h ⊢
  rw [mul_comm]
  exact h

/-- Reflexivity of `SameComponent` on directions not parallel to `u` or `v`. -/
theorem SameComponent.refl {d : RefDirections} {w : Plane}
    (hwu : Projectivization.detFinTwo w d.u ≠ 0) (hwv : Projectivization.detFinTwo w d.v ≠ 0) :
    SameComponent d w w := by
  rw [sameComponent_iff]
  exact mul_self_pos.mpr (canonicalSlopeRatio_ne_zero hwu hwv)

/-- Transitivity of `SameComponent`. -/
theorem SameComponent.trans {d : RefDirections} {w₁ w₂ w₃ : Plane}
    (h₁₂ : SameComponent d w₁ w₂) (h₂₃ : SameComponent d w₂ w₃) :
    SameComponent d w₁ w₃ := by
  rw [sameComponent_iff] at h₁₂ h₂₃ ⊢
  have h2 : canonicalSlopeRatio d w₂ ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h₁₂
    exact lt_irrefl 0 h₁₂
  have hprod :
      0 < (canonicalSlopeRatio d w₁ * canonicalSlopeRatio d w₂) *
          (canonicalSlopeRatio d w₂ * canonicalSlopeRatio d w₃) :=
    mul_pos h₁₂ h₂₃
  have hsq : 0 < canonicalSlopeRatio d w₂ * canonicalSlopeRatio d w₂ := mul_self_pos.mpr h2
  have heq :
      (canonicalSlopeRatio d w₁ * canonicalSlopeRatio d w₂) *
        (canonicalSlopeRatio d w₂ * canonicalSlopeRatio d w₃) =
      (canonicalSlopeRatio d w₁ * canonicalSlopeRatio d w₃) *
        (canonicalSlopeRatio d w₂ * canonicalSlopeRatio d w₂) := by ring
  rw [heq] at hprod
  exact pos_of_mul_pos_left hprod (le_of_lt hsq)

/-- The `(u, v)`-affine angle `φ_{u,v}(O; A, B) = (1 / 2) * log (σ_{u,v}(A - O) / σ_{u,v}(B - O))`
for rays/lines `OA` and `OB` with vertex `O`. -/
def affineAngle (d : RefDirections) (O A B : Plane) : ℝ :=
  (1 / 2 : ℝ) * Real.log (canonicalSlopeRatio d (A - O) / canonicalSlopeRatio d (B - O))

/-- Defining formula for `affineAngle`. -/
theorem affineAngle_def (d : RefDirections) (O A B : Plane) :
    affineAngle d O A B =
      (1 / 2 : ℝ) * Real.log (canonicalSlopeRatio d (A - O) / canonicalSlopeRatio d (B - O)) := by
  have _ := d.u; delta affineAngle; rfl

/-- Concrete non-vacuity check on `RefDirections.std` at `O = (0, 0)`, `A = (1, 1)`,
`B = (1, 2)`. -/
example :
    SameComponent RefDirections.std (mkPt 1 1 - mkPt 0 0) (mkPt 1 2 - mkPt 0 0) ∧
      affineAngle RefDirections.std (mkPt 0 0) (mkPt 1 1) (mkPt 1 1) = 0 := by
  have h1 : canonicalSlopeRatio RefDirections.std (mkPt 1 1 - mkPt 0 0) = -1 := by
    rw [canonicalSlopeRatio_def, RefDirections.std_u, RefDirections.std_v,
      Projectivization.detFinTwo_def, Projectivization.detFinTwo_def]
    simp only [mkPt_def, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]
    norm_num
  have h2 : canonicalSlopeRatio RefDirections.std (mkPt 1 2 - mkPt 0 0) = -2 := by
    rw [canonicalSlopeRatio_def, RefDirections.std_u, RefDirections.std_v,
      Projectivization.detFinTwo_def, Projectivization.detFinTwo_def]
    simp only [mkPt_def, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]
    norm_num
  refine ⟨?_, ?_⟩
  · rw [sameComponent_iff, h1, h2]
    norm_num
  · rw [affineAngle_def, h1, div_self (by norm_num), Real.log_one, mul_zero]

end

end Papers.arxiv_2603_22218
