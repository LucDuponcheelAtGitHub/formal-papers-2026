module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Álvaro Castañeda, Salomón Rebollo-Perdomo,
   "A family of Hurwitz polynomial vector fields in $\mathbb{R}^3$ having non-constant periodic
   orbits", arXiv:2610.09176, https://arxiv.org/abs/2610.09176. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Álvaro Castañeda and Salomón Rebollo-Perdomo,
"A family of Hurwitz polynomial vector fields in R^3 having non-constant periodic orbits",
arXiv:2610.09176 (v2, 2026), https://arxiv.org/abs/2610.09176.
Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.MarkusYamabe.Basic
public import PaperLib.Analysis.ODE.RouthHurwitz

import PaperLib.Analysis.ODE.LocalStability

/-!
# The Two-Parameter Hurwitz Family, Periodic Circles, and Rotational Symmetry

This module defines the two-parameter polynomial vector field family
`Papers.arxiv_2610_09176.hurwitzFamilyField` on
`EuclideanSpace ℝ (Fin 3)` introduced by Castañeda and Rebollo-Perdomo (`arXiv:2610.09176v1`),
together with its multivariate polynomial representation, the two invariant periodic circles and
reduced cylindrical planar vector field, rotational equivariance around the `z`-axis, and the
explicit cubic characteristic polynomial and Routh–Hurwitz decomposition on the `{y = 0}` half-plane
slice.

## Main declarations

* `Papers.arxiv_2610_09176.hurwitzFamilyField`, `Papers.arxiv_2610_09176.hurwitzFamilyMvPoly`,
  `Papers.arxiv_2610_09176.hurwitzFamilyField_eq_mvPoly_eval`,
  `Papers.arxiv_2610_09176.contDiff_hurwitzFamilyField`: the two-parameter degree-5 polynomial
  vector field family on
  `ℝ³`, its `MvPolynomial (Fin 3) ℝ` coordinate representation, and `C^k` smoothness.
* `Papers.arxiv_2610_09176.innerPeriodicCircle`, `Papers.arxiv_2610_09176.outerPeriodicCircle`,
  `Papers.arxiv_2610_09176.innerPeriodicTrajectory`,
  `Papers.arxiv_2610_09176.outerPeriodicTrajectory`,
  `Papers.arxiv_2610_09176.range_innerPeriodicTrajectory`,
  `Papers.arxiv_2610_09176.range_outerPeriodicTrajectory`,
  `Papers.arxiv_2610_09176.reducedPlanarField`,
  `Papers.arxiv_2610_09176.contDiff_reducedPlanarField`: the periodic circles `γ₁` and `γ₂`, their
  `2π`-periodic
  parametrizations, and the reduced planar vector field `X_μ`.
* `Papers.arxiv_2610_09176.zAxisRotationMatrix`, `Papers.arxiv_2610_09176.zAxisGeneratorMatrix`,
  `Papers.arxiv_2610_09176.hasDerivAt_zAxisRotationMatrix_apply`,
  `Papers.arxiv_2610_09176.hasDerivAt_zAxisRotationMatrix`,
  `Papers.arxiv_2610_09176.zAxisRotation`, `Papers.arxiv_2610_09176.toMatrix_zAxisRotation`,
  `Papers.arxiv_2610_09176.exists_zAxisRotation_xz`: `z`-axis
  rotations as `3 × 3` matrices and linear isometry equivalences on `EuclideanSpace ℝ (Fin 3)`.
* `Papers.arxiv_2610_09176.hurwitzJacobianMatrix`,
  `Papers.arxiv_2610_09176.hasFDerivAt_hurwitzFamilyField`,
  `Papers.arxiv_2610_09176.toMatrix_fderiv_hurwitzFamilyField`,
  `Papers.arxiv_2610_09176.charpoly_fderiv_hurwitzFamilyField`: explicit
  Cartesian Jacobian matrix and characteristic polynomial bridge.
* `Papers.arxiv_2610_09176.hurwitzFamilyField_zAxisRotation`,
  `Papers.arxiv_2610_09176.fderiv_hurwitzFamilyField_zAxisRotation`,
  `Papers.arxiv_2610_09176.hurwitzJacobianMatrix_zAxisRotation`,
  `Papers.arxiv_2610_09176.charpoly_fderiv_hurwitzFamilyField_zAxisRotation`,
  `Papers.arxiv_2610_09176.forall_isHurwitzStable_fderiv_hurwitzFamilyField_iff_xz`: rotational
  equivariance of the
  vector field, conjugation of its Jacobian, invariance of its characteristic polynomial, and
  reduction of the global Hurwitz property on `ℝ³` to the plane `{y = 0}`.
* `Papers.arxiv_2610_09176.auxPolyG`, `Papers.arxiv_2610_09176.auxPolyF1`,
  `Papers.arxiv_2610_09176.auxPolyF2`, `Papers.arxiv_2610_09176.auxPolyF3`,
  `Papers.arxiv_2610_09176.auxPolyF4`,
  `Papers.arxiv_2610_09176.charCoeff2`, `Papers.arxiv_2610_09176.charCoeff1`,
  `Papers.arxiv_2610_09176.charCoeff0`, `Papers.arxiv_2610_09176.routhHurd`,
  `Papers.arxiv_2610_09176.routhDelta0`,
  `Papers.arxiv_2610_09176.routhDelta1`, `Papers.arxiv_2610_09176.routhDelta2`,
  `Papers.arxiv_2610_09176.routhDelta3`,
  `Papers.arxiv_2610_09176.charpoly_fderiv_hurwitzFamilyField_xz`,
  `Papers.arxiv_2610_09176.routhHurd_eq_delta_poly`,
  `Papers.arxiv_2610_09176.isHurwitzStable_fderiv_hurwitzFamilyField_xz_iff`: explicit
  characteristic polynomial and
  Routh–Hurwitz determinant expansion in `μ` on `{y = 0}`.

## Source correspondence

- Source file: `version-final-v2.tex` (`arXiv:2610.09176v1`).
- Equation : `Papers.arxiv_2610_09176.hurwitzFamilyField`,
  `Papers.arxiv_2610_09176.hurwitzFamilyMvPoly`,
  `Papers.arxiv_2610_09176.hurwitzFamilyField_eq_mvPoly_eval`,
  `Papers.arxiv_2610_09176.contDiff_hurwitzFamilyField`.
- Equations  and :
  `Papers.arxiv_2610_09176.innerPeriodicCircle`,
  `Papers.arxiv_2610_09176.outerPeriodicCircle`,
  `Papers.arxiv_2610_09176.innerPeriodicTrajectory`,
  `Papers.arxiv_2610_09176.outerPeriodicTrajectory`,
  `Papers.arxiv_2610_09176.range_innerPeriodicTrajectory`,
  `Papers.arxiv_2610_09176.range_outerPeriodicTrajectory`,
  `Papers.arxiv_2610_09176.reducedPlanarField`,
  `Papers.arxiv_2610_09176.contDiff_reducedPlanarField`.
- Lemma : `Papers.arxiv_2610_09176.zAxisRotationMatrix`,
  `Papers.arxiv_2610_09176.zAxisGeneratorMatrix`, `Papers.arxiv_2610_09176.zAxisRotation`,
  `Papers.arxiv_2610_09176.exists_zAxisRotation_xz`,
  `Papers.arxiv_2610_09176.hurwitzJacobianMatrix`,
  `Papers.arxiv_2610_09176.hurwitzFamilyField_zAxisRotation`,
  `Papers.arxiv_2610_09176.fderiv_hurwitzFamilyField_zAxisRotation`,
  `Papers.arxiv_2610_09176.hurwitzJacobianMatrix_zAxisRotation`,
  `Papers.arxiv_2610_09176.charpoly_fderiv_hurwitzFamilyField_zAxisRotation`,
  `Papers.arxiv_2610_09176.forall_isHurwitzStable_fderiv_hurwitzFamilyField_iff_xz`.
- Section  Routh–Hurwitz reduction on `{y = 0}`:
  `Papers.arxiv_2610_09176.auxPolyG`,
  `Papers.arxiv_2610_09176.auxPolyF1`, `Papers.arxiv_2610_09176.auxPolyF2`,
  `Papers.arxiv_2610_09176.auxPolyF3`, `Papers.arxiv_2610_09176.auxPolyF4`,
  `Papers.arxiv_2610_09176.charCoeff2`,
  `Papers.arxiv_2610_09176.charCoeff1`, `Papers.arxiv_2610_09176.charCoeff0`,
  `Papers.arxiv_2610_09176.routhHurd`, `Papers.arxiv_2610_09176.routhDelta0`,
  `Papers.arxiv_2610_09176.routhDelta1`,
  `Papers.arxiv_2610_09176.routhDelta2`, `Papers.arxiv_2610_09176.routhDelta3`,
  `Papers.arxiv_2610_09176.charpoly_fderiv_hurwitzFamilyField_xz`,
  `Papers.arxiv_2610_09176.routhHurd_eq_delta_poly`,
  `Papers.arxiv_2610_09176.isHurwitzStable_fderiv_hurwitzFamilyField_xz_iff`.

## Formalization Notes

None.
-/

@[expose] public section

open Matrix Polynomial Set ODE

namespace Papers.arxiv_2610_09176

/-! ### Euclidean Coordinate Helpers -/

section EuclideanHelpers

private noncomputable def euclCoordCLM (n : ℕ) (j : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj j).comp
    (EuclideanSpace.equiv (Fin n) ℝ : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin n → ℝ))

private lemma euclCoordCLM_apply {n : ℕ} (j : Fin n) (q : EuclideanSpace ℝ (Fin n)) :
    euclCoordCLM n j q = q j := rfl

private lemma contDiff_euclideanSpace_of_coord {n : ℕ} {k : WithTop ℕ∞}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hcoord : ∀ i : Fin n, ContDiff ℝ k (fun q : EuclideanSpace ℝ (Fin n) ↦ F q i)) :
    ContDiff ℝ k F := by
  let e := EuclideanSpace.equiv (Fin n) ℝ
  have hcomp : F = fun q ↦ e.symm (fun i ↦ F q i) := funext fun q ↦ by ext i; rfl
  rw [hcomp]
  exact e.symm.contDiff.comp (contDiff_pi.mpr hcoord)

end EuclideanHelpers

/-! ### 1. The Two-Parameter Polynomial Family and `MvPolynomial` Representation -/

section FamilyField

/-- **Castañeda–Rebollo-Perdomo two-parameter polynomial vector field** on
`EuclideanSpace ℝ (Fin 3)` with parameters `μ, e : ℝ`, mapping `q = (x, y, z)` to
`(μ x ((x² + y² - 5)(20/21 - x² - y²) - 400 z² / 21) - (1 + e (z + (x² + y²)/10)) y,
  μ y ((x² + y² - 5)(20/21 - x² - y²) - 400 z² / 21) + (1 + e (z + (x² + y²)/10)) x,
  -z - (x² + y²)/10)`. -/
noncomputable def hurwitzFamilyField (μ e : ℝ)
    (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2
    ![μ * q 0 * ((q 0 ^ 2 + q 1 ^ 2 - 5) * (20 / 21 - q 0 ^ 2 - q 1 ^ 2) - 400 * q 2 ^ 2 / 21) -
        (1 + e * (q 2 + (q 0 ^ 2 + q 1 ^ 2) / 10)) * q 1,
      μ * q 1 * ((q 0 ^ 2 + q 1 ^ 2 - 5) * (20 / 21 - q 0 ^ 2 - q 1 ^ 2) - 400 * q 2 ^ 2 / 21) +
        (1 + e * (q 2 + (q 0 ^ 2 + q 1 ^ 2) / 10)) * q 0,
      -q 2 - (q 0 ^ 2 + q 1 ^ 2) / 10]

/-- Defining equation for `Papers.arxiv_2610_09176.hurwitzFamilyField`. -/
theorem hurwitzFamilyField_def (μ e : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    hurwitzFamilyField μ e q =
      WithLp.toLp 2
        ![μ * q 0 *
            ((q 0 ^ 2 + q 1 ^ 2 - 5) * (20 / 21 - q 0 ^ 2 - q 1 ^ 2) - 400 * q 2 ^ 2 / 21) -
            (1 + e * (q 2 + (q 0 ^ 2 + q 1 ^ 2) / 10)) * q 1,
          μ * q 1 *
            ((q 0 ^ 2 + q 1 ^ 2 - 5) * (20 / 21 - q 0 ^ 2 - q 1 ^ 2) - 400 * q 2 ^ 2 / 21) +
            (1 + e * (q 2 + (q 0 ^ 2 + q 1 ^ 2) / 10)) * q 0,
          -q 2 - (q 0 ^ 2 + q 1 ^ 2) / 10] := rfl

@[simp, grind =]
theorem hurwitzFamilyField_apply_zero (μ e : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    hurwitzFamilyField μ e q 0 =
      μ * q 0 * ((q 0 ^ 2 + q 1 ^ 2 - 5) * (20 / 21 - q 0 ^ 2 - q 1 ^ 2) - 400 * q 2 ^ 2 / 21) -
        (1 + e * (q 2 + (q 0 ^ 2 + q 1 ^ 2) / 10)) * q 1 := rfl

@[simp, grind =]
theorem hurwitzFamilyField_apply_one (μ e : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    hurwitzFamilyField μ e q 1 =
      μ * q 1 * ((q 0 ^ 2 + q 1 ^ 2 - 5) * (20 / 21 - q 0 ^ 2 - q 1 ^ 2) - 400 * q 2 ^ 2 / 21) +
        (1 + e * (q 2 + (q 0 ^ 2 + q 1 ^ 2) / 10)) * q 0 := rfl

@[simp, grind =]
theorem hurwitzFamilyField_apply_two (μ e : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    hurwitzFamilyField μ e q 2 = -q 2 - (q 0 ^ 2 + q 1 ^ 2) / 10 := rfl

/-- The origin `0` is an equilibrium of `Papers.arxiv_2610_09176.hurwitzFamilyField μ e` for all
`μ, e : ℝ`. -/
@[simp, grind =]
theorem hurwitzFamilyField_zero (μ e : ℝ) : hurwitzFamilyField μ e 0 = 0 := by
  ext i; fin_cases i <;> simp

/-- Multivariate polynomial tuple representing the three coordinate components of
`Papers.arxiv_2610_09176.hurwitzFamilyField μ e` in `MvPolynomial (Fin 3) ℝ`. -/
noncomputable def hurwitzFamilyMvPoly (μ e : ℝ) : Fin 3 → MvPolynomial (Fin 3) ℝ :=
  let x : MvPolynomial (Fin 3) ℝ := MvPolynomial.X 0
  let y : MvPolynomial (Fin 3) ℝ := MvPolynomial.X 1
  let z : MvPolynomial (Fin 3) ℝ := MvPolynomial.X 2
  let r2 : MvPolynomial (Fin 3) ℝ := x ^ 2 + y ^ 2
  let rad : MvPolynomial (Fin 3) ℝ :=
    (r2 - MvPolynomial.C 5) * (MvPolynomial.C (20 / 21 : ℝ) - r2) -
      MvPolynomial.C (400 / 21 : ℝ) * z ^ 2
  let ang : MvPolynomial (Fin 3) ℝ :=
    1 + MvPolynomial.C e * (z + MvPolynomial.C (1 / 10 : ℝ) * r2)
  ![MvPolynomial.C μ * x * rad - ang * y,
    MvPolynomial.C μ * y * rad + ang * x,
    -z - MvPolynomial.C (1 / 10 : ℝ) * r2]

/-- Defining equation for `Papers.arxiv_2610_09176.hurwitzFamilyMvPoly`. -/
theorem hurwitzFamilyMvPoly_def (μ e : ℝ) :
    hurwitzFamilyMvPoly μ e =
      ![MvPolynomial.C μ * MvPolynomial.X 0 *
          ((MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 - MvPolynomial.C 5) *
            (MvPolynomial.C (20 / 21 : ℝ) - (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2)) -
            MvPolynomial.C (400 / 21 : ℝ) * MvPolynomial.X 2 ^ 2) -
          (1 + MvPolynomial.C e *
            (MvPolynomial.X 2 +
              MvPolynomial.C (1 / 10 : ℝ) * (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2))) *
            MvPolynomial.X 1,
        MvPolynomial.C μ * MvPolynomial.X 1 *
          ((MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 - MvPolynomial.C 5) *
            (MvPolynomial.C (20 / 21 : ℝ) - (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2)) -
            MvPolynomial.C (400 / 21 : ℝ) * MvPolynomial.X 2 ^ 2) +
          (1 + MvPolynomial.C e *
            (MvPolynomial.X 2 +
              MvPolynomial.C (1 / 10 : ℝ) * (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2))) *
            MvPolynomial.X 0,
        -MvPolynomial.X 2 -
          MvPolynomial.C (1 / 10 : ℝ) * (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2)] := rfl

/-- Each coordinate of `Papers.arxiv_2610_09176.hurwitzFamilyField μ e q` equals the evaluation of
the corresponding
multivariate polynomial `Papers.arxiv_2610_09176.hurwitzFamilyMvPoly μ e i` at `j ↦ q j`. -/
theorem hurwitzFamilyField_eq_mvPoly_eval (μ e : ℝ) (q : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    hurwitzFamilyField μ e q i = MvPolynomial.eval (fun j ↦ q j) (hurwitzFamilyMvPoly μ e i) := by
  fin_cases i
  · simp only [Fin.zero_eta, hurwitzFamilyField_apply_zero, hurwitzFamilyMvPoly_def,
      Matrix.cons_val_zero, map_sub, map_add, map_mul, map_pow, map_one, MvPolynomial.eval_C,
      MvPolynomial.eval_X]
    ring
  · simp only [Fin.mk_one, hurwitzFamilyField_apply_one, hurwitzFamilyMvPoly_def,
      Matrix.cons_val_one, Matrix.cons_val_zero, map_sub, map_add, map_mul, map_pow, map_one,
      MvPolynomial.eval_C, MvPolynomial.eval_X]
    ring
  · simp only [Fin.reduceFinMk, hurwitzFamilyField_apply_two, hurwitzFamilyMvPoly_def,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, map_sub, map_add, map_mul, map_neg,
      map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X]
    ring

/-- The polynomial vector field `Papers.arxiv_2610_09176.hurwitzFamilyField μ e` is smooth
(`ContDiff ℝ k` for every
`k : WithTop ℕ∞`). -/
theorem contDiff_hurwitzFamilyField (μ e : ℝ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (hurwitzFamilyField μ e) := by
  refine contDiff_euclideanSpace_of_coord fun i ↦ ?_
  have hp0 : ContDiff ℝ k (fun q : EuclideanSpace ℝ (Fin 3) ↦ q 0) := (euclCoordCLM 3 0).contDiff
  have hp1 : ContDiff ℝ k (fun q : EuclideanSpace ℝ (Fin 3) ↦ q 1) := (euclCoordCLM 3 1).contDiff
  have hp2 : ContDiff ℝ k (fun q : EuclideanSpace ℝ (Fin 3) ↦ q 2) := (euclCoordCLM 3 2).contDiff
  have hr2 : ContDiff ℝ k (fun q : EuclideanSpace ℝ (Fin 3) ↦ q 0 ^ 2 + q 1 ^ 2) :=
    (hp0.pow 2).add (hp1.pow 2)
  have hrad : ContDiff ℝ k (fun q : EuclideanSpace ℝ (Fin 3) ↦
      (q 0 ^ 2 + q 1 ^ 2 - 5) * (20 / 21 - q 0 ^ 2 - q 1 ^ 2) - 400 * q 2 ^ 2 / 21) :=
    ((hr2.sub contDiff_const).mul
      (((contDiff_const.sub (hp0.pow 2)).sub (hp1.pow 2)))).sub
      ((contDiff_const.mul (hp2.pow 2)).div_const 21)
  have hang : ContDiff ℝ k (fun q : EuclideanSpace ℝ (Fin 3) ↦
      1 + e * (q 2 + (q 0 ^ 2 + q 1 ^ 2) / 10)) :=
    contDiff_const.add (contDiff_const.mul (hp2.add (hr2.div_const 10)))
  fin_cases i
  · exact ((contDiff_const.mul hp0).mul hrad).sub (hang.mul hp1)
  · exact ((contDiff_const.mul hp1).mul hrad).add (hang.mul hp0)
  · exact hp2.neg.sub (hr2.div_const 10)

end FamilyField

/-! ### 2. Periodic Circles, Trajectories, and Reduced Planar Field -/

section PeriodicCirclesAndReduced

/-- The inner circle `γ₁ = {q ∈ ℝ³ | q₀² + q₁² = 1 ∧ q₂ = -1/10}` of radius `1` in the horizontal
plane `z = -1/10`. -/
def innerPeriodicCircle : Set (EuclideanSpace ℝ (Fin 3)) :=
  {q | q 0 ^ 2 + q 1 ^ 2 = 1 ∧ q 2 = -1 / 10}

/-- Defining equation for `Papers.arxiv_2610_09176.innerPeriodicCircle`. -/
theorem innerPeriodicCircle_def :
    innerPeriodicCircle = {q : EuclideanSpace ℝ (Fin 3) | q 0 ^ 2 + q 1 ^ 2 = 1 ∧ q 2 = -1 / 10} :=
  rfl

@[simp, grind =]
theorem mem_innerPeriodicCircle_iff (q : EuclideanSpace ℝ (Fin 3)) :
    q ∈ innerPeriodicCircle ↔ q 0 ^ 2 + q 1 ^ 2 = 1 ∧ q 2 = -1 / 10 := Iff.rfl

/-- The outer circle `γ₂ = {q ∈ ℝ³ | q₀² + q₁² = 4 ∧ q₂ = -2/5}` of radius `2` in the horizontal
plane `z = -2/5`. -/
def outerPeriodicCircle : Set (EuclideanSpace ℝ (Fin 3)) :=
  {q | q 0 ^ 2 + q 1 ^ 2 = 4 ∧ q 2 = -2 / 5}

/-- Defining equation for `Papers.arxiv_2610_09176.outerPeriodicCircle`. -/
theorem outerPeriodicCircle_def :
    outerPeriodicCircle = {q : EuclideanSpace ℝ (Fin 3) | q 0 ^ 2 + q 1 ^ 2 = 4 ∧ q 2 = -2 / 5} :=
  rfl

@[simp, grind =]
theorem mem_outerPeriodicCircle_iff (q : EuclideanSpace ℝ (Fin 3)) :
    q ∈ outerPeriodicCircle ↔ q 0 ^ 2 + q 1 ^ 2 = 4 ∧ q 2 = -2 / 5 := Iff.rfl

/-- The periodic circles `Papers.arxiv_2610_09176.innerPeriodicCircle` and
`Papers.arxiv_2610_09176.outerPeriodicCircle` are disjoint. -/
theorem disjoint_innerPeriodicCircle_outerPeriodicCircle :
    Disjoint innerPeriodicCircle outerPeriodicCircle := by
  rw [Set.disjoint_left]
  intro q h1 h2
  linarith [h1.2, h2.2]

/-- The periodic circles `Papers.arxiv_2610_09176.innerPeriodicCircle` and
`Papers.arxiv_2610_09176.outerPeriodicCircle` are distinct sets.
-/
theorem innerPeriodicCircle_ne_outerPeriodicCircle :
    innerPeriodicCircle ≠ outerPeriodicCircle := by
  intro heq
  let p : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, -1 / 10]
  have hp1 : p ∈ innerPeriodicCircle := by
    simp only [mem_innerPeriodicCircle_iff, p]; norm_num
  rw [heq, mem_outerPeriodicCircle_iff] at hp1
  norm_num [p] at hp1

/-- Standard `2π`-periodic parametrization `t ↦ (cos t, sin t, -1/10)` of
`Papers.arxiv_2610_09176.innerPeriodicCircle`.
-/
noncomputable def innerPeriodicTrajectory (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![Real.cos t, Real.sin t, -1 / 10]

/-- Defining equation for `Papers.arxiv_2610_09176.innerPeriodicTrajectory`. -/
theorem innerPeriodicTrajectory_def (t : ℝ) :
    innerPeriodicTrajectory t = WithLp.toLp 2 ![Real.cos t, Real.sin t, -1 / 10] := rfl

@[simp, grind =]
theorem innerPeriodicTrajectory_apply_zero (t : ℝ) :
    innerPeriodicTrajectory t 0 = Real.cos t := rfl

@[simp, grind =]
theorem innerPeriodicTrajectory_apply_one (t : ℝ) :
    innerPeriodicTrajectory t 1 = Real.sin t := rfl

@[simp, grind =]
theorem innerPeriodicTrajectory_apply_two (t : ℝ) :
    innerPeriodicTrajectory t 2 = -1 / 10 := rfl

/-- Standard `2π`-periodic parametrization `t ↦ (2 cos t, 2 sin t, -2/5)` of
`Papers.arxiv_2610_09176.outerPeriodicTrajectory`. -/
noncomputable def outerPeriodicTrajectory (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![2 * Real.cos t, 2 * Real.sin t, -2 / 5]

/-- Defining equation for `Papers.arxiv_2610_09176.outerPeriodicTrajectory`. -/
theorem outerPeriodicTrajectory_def (t : ℝ) :
    outerPeriodicTrajectory t = WithLp.toLp 2 ![2 * Real.cos t, 2 * Real.sin t, -2 / 5] := rfl

@[simp, grind =]
theorem outerPeriodicTrajectory_apply_zero (t : ℝ) :
    outerPeriodicTrajectory t 0 = 2 * Real.cos t := rfl

@[simp, grind =]
theorem outerPeriodicTrajectory_apply_one (t : ℝ) :
    outerPeriodicTrajectory t 1 = 2 * Real.sin t := rfl

@[simp, grind =]
theorem outerPeriodicTrajectory_apply_two (t : ℝ) :
    outerPeriodicTrajectory t 2 = -2 / 5 := rfl

private lemma exists_angle_of_sq_add_sq_eq {x y r : ℝ} (hr : 0 < r) (hxy : x ^ 2 + y ^ 2 = r ^ 2) :
    ∃ θ : ℝ, r * Real.cos θ = x ∧ r * Real.sin θ = y := by
  let w : ℂ := ⟨x, y⟩
  have hw_norm : ‖w‖ = r := by
    rw [Complex.norm_def, Complex.normSq_apply, ← sq, ← sq, hxy, Real.sqrt_sq hr.le]
  have hw_ne : w ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hw_norm
    linarith
  refine ⟨Complex.arg w, ?_, ?_⟩
  · rw [Complex.cos_arg hw_ne, hw_norm]
    exact mul_div_cancel₀ x hr.ne'
  · rw [Complex.sin_arg w, hw_norm]
    exact mul_div_cancel₀ y hr.ne'

/-- The range of `Papers.arxiv_2610_09176.innerPeriodicTrajectory` is
`Papers.arxiv_2610_09176.innerPeriodicCircle`. -/
theorem range_innerPeriodicTrajectory :
    Set.range innerPeriodicTrajectory = innerPeriodicCircle := by
  ext q
  simp only [Set.mem_range, mem_innerPeriodicCircle_iff]
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨Real.cos_sq_add_sin_sq t, rfl⟩
  · rintro ⟨hr, hz⟩
    obtain ⟨θ, hcos, hsin⟩ :=
      exists_angle_of_sq_add_sq_eq zero_lt_one (by simpa only [one_pow] using hr)
    refine ⟨θ, ?_⟩
    ext i; fin_cases i
    · simpa only [Fin.zero_eta, innerPeriodicTrajectory_apply_zero, one_mul] using hcos
    · simpa only [Fin.mk_one, innerPeriodicTrajectory_apply_one, one_mul] using hsin
    · simpa only [Fin.reduceFinMk, innerPeriodicTrajectory_apply_two] using hz.symm

/-- The range of `Papers.arxiv_2610_09176.outerPeriodicTrajectory` is
`Papers.arxiv_2610_09176.outerPeriodicCircle`. -/
theorem range_outerPeriodicTrajectory :
    Set.range outerPeriodicTrajectory = outerPeriodicCircle := by
  ext q
  simp only [Set.mem_range, mem_outerPeriodicCircle_iff]
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨?_, rfl⟩
    simp only [outerPeriodicTrajectory_apply_zero, outerPeriodicTrajectory_apply_one]
    linear_combination 4 * Real.cos_sq_add_sin_sq t
  · rintro ⟨hr, hz⟩
    have hr4 : q 0 ^ 2 + q 1 ^ 2 = 2 ^ 2 := by rw [hr]; norm_num
    obtain ⟨θ, hcos, hsin⟩ := exists_angle_of_sq_add_sq_eq two_pos hr4
    refine ⟨θ, ?_⟩
    ext i; fin_cases i
    · simpa only [Fin.zero_eta, outerPeriodicTrajectory_apply_zero] using hcos
    · simpa only [Fin.mk_one, outerPeriodicTrajectory_apply_one] using hsin
    · simpa only [Fin.reduceFinMk, outerPeriodicTrajectory_apply_two] using hz.symm

/-- **Reduced cylindrical planar vector field** `X_μ` on `EuclideanSpace ℝ (Fin 2)` in coordinates
`w = (r, z)`, defined by
`(-(μ r / 21) (21 r⁴ - 125 r² + 400 z² + 100), -z - r² / 10)`. -/
noncomputable def reducedPlanarField (μ : ℝ)
    (w : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![-(μ * w 0 / 21) * (21 * w 0 ^ 4 - 125 * w 0 ^ 2 + 400 * w 1 ^ 2 + 100),
      -w 1 - w 0 ^ 2 / 10]

/-- Defining equation for `Papers.arxiv_2610_09176.reducedPlanarField`. -/
theorem reducedPlanarField_def (μ : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    reducedPlanarField μ w =
      WithLp.toLp 2
        ![-(μ * w 0 / 21) * (21 * w 0 ^ 4 - 125 * w 0 ^ 2 + 400 * w 1 ^ 2 + 100),
          -w 1 - w 0 ^ 2 / 10] := rfl

@[simp, grind =]
theorem reducedPlanarField_apply_zero (μ : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    reducedPlanarField μ w 0 =
      -(μ * w 0 / 21) * (21 * w 0 ^ 4 - 125 * w 0 ^ 2 + 400 * w 1 ^ 2 + 100) := rfl

@[simp, grind =]
theorem reducedPlanarField_apply_one (μ : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    reducedPlanarField μ w 1 = -w 1 - w 0 ^ 2 / 10 := rfl

/-- The origin `0` is an equilibrium of `Papers.arxiv_2610_09176.reducedPlanarField μ` for every
`μ : ℝ`. -/
@[simp, grind =]
theorem reducedPlanarField_zero (μ : ℝ) : reducedPlanarField μ 0 = 0 := by
  ext i; fin_cases i <;> simp

/-- The reduced planar vector field `Papers.arxiv_2610_09176.reducedPlanarField μ` is smooth
(`ContDiff ℝ k` for every
`k : WithTop ℕ∞`). -/
theorem contDiff_reducedPlanarField (μ : ℝ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (reducedPlanarField μ) := by
  refine contDiff_euclideanSpace_of_coord fun i ↦ ?_
  have hw0 : ContDiff ℝ k (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) := (euclCoordCLM 2 0).contDiff
  have hw1 : ContDiff ℝ k (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) := (euclCoordCLM 2 1).contDiff
  fin_cases i
  · exact (((contDiff_const.mul hw0).div_const 21).neg).mul
      ((((contDiff_const.mul (hw0.pow 4)).sub (contDiff_const.mul (hw0.pow 2))).add
        (contDiff_const.mul (hw1.pow 2))).add contDiff_const)
  · exact hw1.neg.sub ((hw0.pow 2).div_const 10)

end PeriodicCirclesAndReduced

/-! ### 3. Rotational Symmetry Around the `z`-Axis and Cartesian Jacobian Conjugation -/

section RotationalSymmetry

/-- The `3 × 3` rotation matrix around the `z`-axis by angle `θ : ℝ`. -/
noncomputable def zAxisRotationMatrix (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => Real.cos θ
    | 0, 1 => -Real.sin θ
    | 1, 0 => Real.sin θ
    | 1, 1 => Real.cos θ
    | 2, 2 => 1
    | _, _ => 0

/-- Defining equation for `Papers.arxiv_2610_09176.zAxisRotationMatrix`. -/
theorem zAxisRotationMatrix_def (θ : ℝ) :
    zAxisRotationMatrix θ =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => Real.cos θ
        | 0, 1 => -Real.sin θ
        | 1, 0 => Real.sin θ
        | 1, 1 => Real.cos θ
        | 2, 2 => 1
        | _, _ => 0 := rfl

/-- Infinitesimal generator matrix of rotations around the `z`-axis (`(0, 1) ↦ -1`, `(1, 0) ↦ 1`,
and `0` elsewhere). -/
def zAxisGeneratorMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 1 => -1
    | 1, 0 => 1
    | _, _ => 0

/-- Defining equation for `Papers.arxiv_2610_09176.zAxisGeneratorMatrix`. -/
theorem zAxisGeneratorMatrix_def :
    zAxisGeneratorMatrix =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 1 => -1
        | 1, 0 => 1
        | _, _ => 0 := rfl

/-- At angle `0`, `Papers.arxiv_2610_09176.zAxisRotationMatrix 0` is the `3 × 3` identity matrix.
-/
@[simp, grind =]
theorem zAxisRotationMatrix_zero : zAxisRotationMatrix 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [zAxisRotationMatrix_def]

/-- At angle `2π`, `Papers.arxiv_2610_09176.zAxisRotationMatrix (2 * Real.pi)` is the `3 × 3`
identity matrix. -/
@[simp, grind =]
theorem zAxisRotationMatrix_two_pi : zAxisRotationMatrix (2 * Real.pi) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [zAxisRotationMatrix_def]

/-- Angle-addition homomorphism law for `Papers.arxiv_2610_09176.zAxisRotationMatrix`. -/
theorem zAxisRotationMatrix_add (θ₁ θ₂ : ℝ) :
    zAxisRotationMatrix (θ₁ + θ₂) = zAxisRotationMatrix θ₁ * zAxisRotationMatrix θ₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [zAxisRotationMatrix_def, Matrix.mul_apply, Fin.sum_univ_three, Real.cos_add,
      Real.sin_add] <;>
    ring

/-- Right inverse identity `zAxisRotationMatrix θ * zAxisRotationMatrix (-θ) = 1`. -/
@[simp, grind =]
theorem zAxisRotationMatrix_mul_neg (θ : ℝ) :
    zAxisRotationMatrix θ * zAxisRotationMatrix (-θ) = 1 := by
  rw [← zAxisRotationMatrix_add, add_neg_cancel, zAxisRotationMatrix_zero]

/-- Left inverse identity `zAxisRotationMatrix (-θ) * zAxisRotationMatrix θ = 1`. -/
@[simp, grind =]
theorem zAxisRotationMatrix_neg_mul (θ : ℝ) :
    zAxisRotationMatrix (-θ) * zAxisRotationMatrix θ = 1 := by
  rw [← zAxisRotationMatrix_add, neg_add_cancel, zAxisRotationMatrix_zero]

/-- The generator `Papers.arxiv_2610_09176.zAxisGeneratorMatrix` commutes with
`Papers.arxiv_2610_09176.zAxisRotationMatrix θ` for every
angle `θ : ℝ`. -/
theorem commute_zAxisGeneratorMatrix_zAxisRotationMatrix (θ : ℝ) :
    Commute zAxisGeneratorMatrix (zAxisRotationMatrix θ) := by
  rw [Commute, SemiconjBy]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [zAxisGeneratorMatrix_def, zAxisRotationMatrix_def, Matrix.mul_apply, Fin.sum_univ_three]

/-- Entrywise derivative of `Papers.arxiv_2610_09176.zAxisRotationMatrix` with respect to the
rotation angle `θ`. -/
theorem hasDerivAt_zAxisRotationMatrix_apply (θ : ℝ) (i j : Fin 3) :
    HasDerivAt (fun s ↦ zAxisRotationMatrix s i j)
      ((zAxisGeneratorMatrix * zAxisRotationMatrix θ) i j) θ := by
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, zAxisRotationMatrix_def,
      zAxisGeneratorMatrix_def, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_three, mul_zero,
      zero_mul, one_mul, neg_mul, add_zero, zero_add]
  · exact Real.hasDerivAt_cos θ
  · exact (Real.hasDerivAt_sin θ).neg
  · exact hasDerivAt_const θ (0 : ℝ)
  · exact Real.hasDerivAt_sin θ
  · exact Real.hasDerivAt_cos θ
  · exact hasDerivAt_const θ (0 : ℝ)
  · exact hasDerivAt_const θ (0 : ℝ)
  · exact hasDerivAt_const θ (0 : ℝ)
  · exact hasDerivAt_const θ (1 : ℝ)

/-- Matrix-level derivative `d/dθ (zAxisRotationMatrix θ) = zAxisGeneratorMatrix *
zAxisRotationMatrix θ` under `Matrix.Norms.Operator`. -/
theorem hasDerivAt_zAxisRotationMatrix (θ : ℝ) :
    open scoped Matrix.Norms.Operator in
    HasDerivAt zAxisRotationMatrix (zAxisGeneratorMatrix * zAxisRotationMatrix θ) θ := by
  open scoped Matrix.Norms.Operator in
  have hsum : HasDerivAt
      (fun s : ℝ ↦ ∑ i : Fin 3, ∑ j : Fin 3,
        zAxisRotationMatrix s i j • Matrix.single i j (1 : ℝ))
      (∑ i : Fin 3, ∑ j : Fin 3,
        (zAxisGeneratorMatrix * zAxisRotationMatrix θ) i j • Matrix.single i j (1 : ℝ)) θ :=
    HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦
      (hasDerivAt_zAxisRotationMatrix_apply θ i j).smul_const (Matrix.single i j (1 : ℝ))
  open scoped Matrix.Norms.Operator in
  have heq : ∀ M : Matrix (Fin 3) (Fin 3) ℝ,
      (∑ i : Fin 3, ∑ j : Fin 3, M i j • Matrix.single i j (1 : ℝ)) = M := fun M ↦ by
    simpa only [Matrix.smul_single, smul_eq_mul, mul_one] using (Matrix.matrix_eq_sum_single M).symm
  open scoped Matrix.Norms.Operator in
  simpa only [heq] using hsum

/-- Rotation around the `z`-axis by angle `θ : ℝ` as a linear isometry equivalence on
`EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def zAxisRotation (θ : ℝ) :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun q :=
    WithLp.toLp 2
      ![q 0 * Real.cos θ - q 1 * Real.sin θ, q 0 * Real.sin θ + q 1 * Real.cos θ, q 2]
  map_add' p q := by
    ext i; fin_cases i
    · simp only [Fin.zero_eta, PiLp.add_apply, Matrix.cons_val_zero]; ring
    · simp only [Fin.mk_one, PiLp.add_apply, Matrix.cons_val_one, Matrix.cons_val_zero]; ring
    · simp only [Fin.reduceFinMk, PiLp.add_apply, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons]
  map_smul' c q := by
    ext i; fin_cases i
    · simp only [Fin.zero_eta, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply,
        Matrix.cons_val_zero]; ring
    · simp only [Fin.mk_one, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply,
        Matrix.cons_val_one, Matrix.cons_val_zero]; ring
    · simp only [Fin.reduceFinMk, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  invFun q :=
    WithLp.toLp 2
      ![q 0 * Real.cos (-θ) - q 1 * Real.sin (-θ), q 0 * Real.sin (-θ) + q 1 * Real.cos (-θ), q 2]
  left_inv q := by
    ext i; fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one,
        Real.cos_neg, Real.sin_neg]
      linear_combination q 0 * Real.cos_sq_add_sin_sq θ
    · simp only [Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        Real.cos_neg, Real.sin_neg]
      linear_combination q 1 * Real.cos_sq_add_sin_sq θ
    · rfl
  right_inv q := by
    ext i; fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one,
        Real.cos_neg, Real.sin_neg]
      linear_combination q 0 * Real.cos_sq_add_sin_sq θ
    · simp only [Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        Real.cos_neg, Real.sin_neg]
      linear_combination q 1 * Real.cos_sq_add_sin_sq θ
    · rfl
  norm_map' q := by
    let v : EuclideanSpace ℝ (Fin 3) :=
      WithLp.toLp 2
        ![q 0 * Real.cos θ - q 1 * Real.sin θ, q 0 * Real.sin θ + q 1 * Real.cos θ, q 2]
    change ‖v‖ = ‖q‖
    rw [← sq_eq_sq₀ (norm_nonneg v) (norm_nonneg q), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
    have hv0 : v 0 = q 0 * Real.cos θ - q 1 * Real.sin θ := rfl
    have hv1 : v 1 = q 0 * Real.sin θ + q 1 * Real.cos θ := rfl
    have hv2 : v 2 = q 2 := rfl
    rw [hv0, hv1, hv2]
    linear_combination (q 0 ^ 2 + q 1 ^ 2) * Real.cos_sq_add_sin_sq θ

/-- Defining equation for `Papers.arxiv_2610_09176.zAxisRotation`. -/
theorem zAxisRotation_def (θ : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    zAxisRotation θ q =
      WithLp.toLp 2
        ![q 0 * Real.cos θ - q 1 * Real.sin θ, q 0 * Real.sin θ + q 1 * Real.cos θ, q 2] := rfl

@[simp, grind =]
theorem zAxisRotation_apply_zero (θ : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    zAxisRotation θ q 0 = q 0 * Real.cos θ - q 1 * Real.sin θ := rfl

@[simp, grind =]
theorem zAxisRotation_apply_one (θ : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    zAxisRotation θ q 1 = q 0 * Real.sin θ + q 1 * Real.cos θ := rfl

@[simp, grind =]
theorem zAxisRotation_apply_two (θ : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    zAxisRotation θ q 2 = q 2 := rfl

/-- At angle `0`, `Papers.arxiv_2610_09176.zAxisRotation 0` is the identity linear isometry
equivalence. -/
@[simp, grind =]
theorem zAxisRotation_zero :
    zAxisRotation 0 = LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)) := by
  ext q i; fin_cases i <;> simp

/-- At angle `2π`, `Papers.arxiv_2610_09176.zAxisRotation (2 * Real.pi)` is the identity linear
isometry equivalence. -/
@[simp, grind =]
theorem zAxisRotation_two_pi :
    zAxisRotation (2 * Real.pi) = LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)) := by
  ext q i; fin_cases i <;> simp

/-- Composition law `zAxisRotation (θ₁ + θ₂) = (zAxisRotation θ₂).trans (zAxisRotation θ₁)`. -/
theorem zAxisRotation_add (θ₁ θ₂ : ℝ) :
    zAxisRotation (θ₁ + θ₂) = (zAxisRotation θ₂).trans (zAxisRotation θ₁) := by
  ext q i
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, LinearIsometryEquiv.trans_apply,
      zAxisRotation_apply_zero, zAxisRotation_apply_one, zAxisRotation_apply_two,
      Real.cos_add, Real.sin_add] <;>
    ring

/-- The inverse of `Papers.arxiv_2610_09176.zAxisRotation θ` is
`Papers.arxiv_2610_09176.zAxisRotation (-θ)`. -/
@[simp, grind =]
theorem zAxisRotation_symm (θ : ℝ) : (zAxisRotation θ).symm = zAxisRotation (-θ) := by
  ext q i; fin_cases i <;> rfl

/-- Matrix representation of `Papers.arxiv_2610_09176.zAxisRotation θ` in the standard orthonormal
basis of
`EuclideanSpace ℝ (Fin 3)`. -/
theorem toMatrix_zAxisRotation (θ : ℝ) :
    LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis (zAxisRotation θ).toLinearEquiv.toLinearMap =
      zAxisRotationMatrix θ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [LinearMap.toMatrix_apply, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply,
      zAxisRotationMatrix_def]

/-- Cylindrical polar reduction to `{y = 0}`: every point `q : EuclideanSpace ℝ (Fin 3)` is the
image under `Papers.arxiv_2610_09176.zAxisRotation θ` of `(√(q₀² + q₁²), 0, q₂)`. -/
theorem exists_zAxisRotation_xz (q : EuclideanSpace ℝ (Fin 3)) :
    ∃ θ : ℝ, zAxisRotation θ (WithLp.toLp 2 ![Real.sqrt (q 0 ^ 2 + q 1 ^ 2), 0, q 2]) = q := by
  set r : ℝ := Real.sqrt (q 0 ^ 2 + q 1 ^ 2)
  rcases eq_or_lt_of_le (Real.sqrt_nonneg (q 0 ^ 2 + q 1 ^ 2)) with hr0 | hr_pos
  · have hsum0 : q 0 ^ 2 + q 1 ^ 2 = 0 :=
      (Real.sqrt_eq_zero (by positivity)).mp hr0.symm
    have hq0 : q 0 = 0 := by nlinarith [sq_nonneg (q 0), sq_nonneg (q 1)]
    have hq1 : q 1 = 0 := by nlinarith [sq_nonneg (q 0), sq_nonneg (q 1)]
    refine ⟨0, ?_⟩
    ext i; fin_cases i <;> simp [r, ← hr0, hq0, hq1]
  · have hsq : q 0 ^ 2 + q 1 ^ 2 = r ^ 2 := (Real.sq_sqrt (by positivity)).symm
    obtain ⟨θ, hcos, hsin⟩ := exists_angle_of_sq_add_sq_eq hr_pos hsq
    refine ⟨θ, ?_⟩
    ext i; fin_cases i
    · simpa only [Fin.zero_eta, zAxisRotation_apply_zero, Matrix.cons_val_zero,
        Matrix.cons_val_one, zero_mul, sub_zero] using hcos
    · simpa only [Fin.mk_one, zAxisRotation_apply_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, zero_mul, add_zero] using hsin
    · rfl

/-- Explicit `3 × 3` Cartesian Jacobian matrix `DF_{μ,e}(q)` of
`Papers.arxiv_2610_09176.hurwitzFamilyField μ e` at
`q : EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def hurwitzJacobianMatrix (μ e : ℝ)
    (q : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  let r2 := q 0 ^ 2 + q 1 ^ 2
  let rad := (r2 - 5) * (20 / 21 - r2) - 400 * q 2 ^ 2 / 21
  let drad := 2 * (125 / 21 - 2 * r2)
  let ang := 1 + e * (q 2 + r2 / 10)
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => μ * (rad + q 0 ^ 2 * drad) - e * q 0 * q 1 / 5
    | 0, 1 => μ * q 0 * q 1 * drad - ang - e * q 1 ^ 2 / 5
    | 0, 2 => -(800 * μ * q 0 * q 2 / 21) - e * q 1
    | 1, 0 => μ * q 0 * q 1 * drad + ang + e * q 0 ^ 2 / 5
    | 1, 1 => μ * (rad + q 1 ^ 2 * drad) + e * q 0 * q 1 / 5
    | 1, 2 => -(800 * μ * q 1 * q 2 / 21) + e * q 0
    | 2, 0 => -q 0 / 5
    | 2, 1 => -q 1 / 5
    | 2, 2 => -1

/-- Defining equation for `Papers.arxiv_2610_09176.hurwitzJacobianMatrix`. -/
theorem hurwitzJacobianMatrix_def (μ e : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    hurwitzJacobianMatrix μ e q =
      let r2 := q 0 ^ 2 + q 1 ^ 2
      let rad := (r2 - 5) * (20 / 21 - r2) - 400 * q 2 ^ 2 / 21
      let drad := 2 * (125 / 21 - 2 * r2)
      let ang := 1 + e * (q 2 + r2 / 10)
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => μ * (rad + q 0 ^ 2 * drad) - e * q 0 * q 1 / 5
        | 0, 1 => μ * q 0 * q 1 * drad - ang - e * q 1 ^ 2 / 5
        | 0, 2 => -(800 * μ * q 0 * q 2 / 21) - e * q 1
        | 1, 0 => μ * q 0 * q 1 * drad + ang + e * q 0 ^ 2 / 5
        | 1, 1 => μ * (rad + q 1 ^ 2 * drad) + e * q 0 * q 1 / 5
        | 1, 2 => -(800 * μ * q 1 * q 2 / 21) + e * q 0
        | 2, 0 => -q 0 / 5
        | 2, 1 => -q 1 / 5
        | 2, 2 => -1 := rfl

private lemma hasFDerivAt_hurwitzFamilyField_coord (μ e : ℝ)
    (q : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 3) ↦ hurwitzFamilyField μ e p i)
      (∑ j : Fin 3, hurwitzJacobianMatrix μ e q i j • euclCoordCLM 3 j) q := by
  let p0 := euclCoordCLM 3 0
  let p1 := euclCoordCLM 3 1
  let p2 := euclCoordCLM 3 2
  have hd0 : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 0) p0 q := p0.hasFDerivAt
  have hd1 : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 1) p1 q := p1.hasFDerivAt
  have hd2 : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 2) p2 q := p2.hasFDerivAt
  have hd0_sq : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 0 ^ 2) ((2 * q 0) • p0) q := by
    simpa only [sq, two_mul, add_smul] using hd0.fun_mul hd0
  have hd1_sq : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 1 ^ 2) ((2 * q 1) • p1) q := by
    simpa only [sq, two_mul, add_smul] using hd1.fun_mul hd1
  have hd2_sq : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 2 ^ 2) ((2 * q 2) • p2) q := by
    simpa only [sq, two_mul, add_smul] using hd2.fun_mul hd2
  have hdr2 : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 0 ^ 2 + p 1 ^ 2)
      ((2 * q 0) • p0 + (2 * q 1) • p1) q := hd0_sq.add hd1_sq
  have hda : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 0 ^ 2 + p 1 ^ 2 - 5)
      ((2 * q 0) • p0 + (2 * q 1) • p1) q :=
    hdr2.sub_const 5
  have hdb : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 3) ↦ 20 / 21 - p 0 ^ 2 - p 1 ^ 2)
      (-((2 * q 0) • p0) - (2 * q 1) • p1) q :=
    ((hd0_sq.const_sub (20 / 21 : ℝ)).sub hd1_sq)
  have hdz_term : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 3) ↦ 400 * p 2 ^ 2 / 21)
      (((400 : ℝ) / 21) • ((2 * q 2) • p2)) q := by
    have heq : (fun p : EuclideanSpace ℝ (Fin 3) ↦ 400 * p 2 ^ 2 / 21) =
        fun p ↦ ((400 : ℝ) / 21) * p 2 ^ 2 := funext fun p ↦ by ring
    rw [heq]
    exact hd2_sq.const_mul ((400 : ℝ) / 21)
  have hdrad : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 3) ↦
      (p 0 ^ 2 + p 1 ^ 2 - 5) * (20 / 21 - p 0 ^ 2 - p 1 ^ 2) - 400 * p 2 ^ 2 / 21)
      ((q 0 ^ 2 + q 1 ^ 2 - 5) • (-((2 * q 0) • p0) - (2 * q 1) • p1) +
        (20 / 21 - q 0 ^ 2 - q 1 ^ 2) • ((2 * q 0) • p0 + (2 * q 1) • p1) -
        ((400 : ℝ) / 21) • ((2 * q 2) • p2)) q :=
    (hda.fun_mul hdb).sub hdz_term
  have hdiv10 : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 3) ↦ (p 0 ^ 2 + p 1 ^ 2) / 10)
      (((1 : ℝ) / 10) • ((2 * q 0) • p0 + (2 * q 1) • p1)) q := by
    have heq : (fun p : EuclideanSpace ℝ (Fin 3) ↦ (p 0 ^ 2 + p 1 ^ 2) / 10) =
        fun p ↦ ((1 : ℝ) / 10) * (p 0 ^ 2 + p 1 ^ 2) := funext fun p ↦ by ring
    rw [heq]
    exact hdr2.const_mul ((1 : ℝ) / 10)
  have hdang : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 3) ↦
      1 + e * (p 2 + (p 0 ^ 2 + p 1 ^ 2) / 10))
      (e • (p2 + ((1 : ℝ) / 10) • ((2 * q 0) • p0 + (2 * q 1) • p1))) q :=
    ((hd2.add hdiv10).const_mul e).const_add 1
  fin_cases i
  · refine (((hd0.const_mul μ).fun_mul hdrad).sub (hdang.fun_mul hd1)).congr_fderiv ?_
    ext v
    simp only [Fin.zero_eta, Fin.sum_univ_three, hurwitzJacobianMatrix_def, Matrix.of_apply,
      add_apply, sub_apply, neg_apply, smul_apply, smul_eq_mul, p0, p1, p2, euclCoordCLM_apply]
    ring
  · refine (((hd1.const_mul μ).fun_mul hdrad).add (hdang.fun_mul hd0)).congr_fderiv ?_
    ext v
    simp only [Fin.mk_one, Fin.sum_univ_three, hurwitzJacobianMatrix_def, Matrix.of_apply,
      add_apply, sub_apply, neg_apply, smul_apply, smul_eq_mul, p0, p1, p2, euclCoordCLM_apply]
    ring
  · refine (hd2.neg.sub hdiv10).congr_fderiv ?_
    ext v
    simp only [Fin.reduceFinMk, Fin.sum_univ_three, hurwitzJacobianMatrix_def, Matrix.of_apply,
      add_apply, sub_apply, neg_apply, smul_apply, smul_eq_mul, p0, p1, p2, euclCoordCLM_apply]
    ring

/-- Explicit Fréchet derivative of `Papers.arxiv_2610_09176.hurwitzFamilyField μ e` at `q :
EuclideanSpace ℝ (Fin 3)`
in terms of `Papers.arxiv_2610_09176.hurwitzJacobianMatrix μ e q`. -/
theorem hasFDerivAt_hurwitzFamilyField (μ e : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (hurwitzFamilyField μ e)
      (((EuclideanSpace.equiv (Fin 3) ℝ).symm : (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3)).comp
        ((LinearMap.toContinuousLinearMap (hurwitzJacobianMatrix μ e q).mulVecLin).comp
          (EuclideanSpace.equiv (Fin 3) ℝ : EuclideanSpace ℝ (Fin 3) →L[ℝ] (Fin 3 → ℝ)))) q := by
  let eqv := EuclideanSpace.equiv (Fin 3) ℝ
  have hpi : HasFDerivAt
      (fun p : EuclideanSpace ℝ (Fin 3) ↦ fun i : Fin 3 ↦ hurwitzFamilyField μ e p i)
      (ContinuousLinearMap.pi fun i ↦
        ∑ j : Fin 3, hurwitzJacobianMatrix μ e q i j • euclCoordCLM 3 j) q :=
    hasFDerivAt_pi.mpr (hasFDerivAt_hurwitzFamilyField_coord μ e q)
  have hcomp := eqv.symm.hasFDerivAt.comp q hpi
  have hf_eq :
      (eqv.symm ∘ fun p : EuclideanSpace ℝ (Fin 3) ↦ fun i : Fin 3 ↦ hurwitzFamilyField μ e p i) =
        hurwitzFamilyField μ e := funext fun p ↦ by ext i; rfl
  rw [hf_eq] at hcomp
  exact hcomp.congr_fderiv (by ext v i; simp [eqv, euclCoordCLM, Matrix.mulVec, dotProduct])

/-- The matrix of `fderiv ℝ (hurwitzFamilyField μ e) q` in the standard orthonormal basis of
`EuclideanSpace ℝ (Fin 3)` equals `Papers.arxiv_2610_09176.hurwitzJacobianMatrix μ e q`. -/
theorem toMatrix_fderiv_hurwitzFamilyField (μ e : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      (fderiv ℝ (hurwitzFamilyField μ e) q).toLinearMap = hurwitzJacobianMatrix μ e q := by
  rw [(hasFDerivAt_hurwitzFamilyField μ e q).fderiv]
  ext i j
  simp [LinearMap.toMatrix_apply, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply,
    Matrix.mulVec, dotProduct]

/-- The characteristic polynomial of `fderiv ℝ (hurwitzFamilyField μ e) q` equals the matrix
characteristic polynomial `(hurwitzJacobianMatrix μ e q).charpoly`. -/
theorem charpoly_fderiv_hurwitzFamilyField (μ e : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    ((fderiv ℝ (hurwitzFamilyField μ e) q :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :
      EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)).charpoly =
      (hurwitzJacobianMatrix μ e q).charpoly := by
  rw [← LinearMap.charpoly_toMatrix _ (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
    toMatrix_fderiv_hurwitzFamilyField]

/-- **Rotational equivariance of `Papers.arxiv_2610_09176.hurwitzFamilyField`**: rotating `q`
around the `z`-axis by
angle `θ` rotates `hurwitzFamilyField μ e q` by the same angle `θ`. -/
theorem hurwitzFamilyField_zAxisRotation (μ e θ : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    hurwitzFamilyField μ e (zAxisRotation θ q) = zAxisRotation θ (hurwitzFamilyField μ e q) := by
  have hr2 : (zAxisRotation θ q 0) ^ 2 + (zAxisRotation θ q 1) ^ 2 = q 0 ^ 2 + q 1 ^ 2 := by
    simp only [zAxisRotation_apply_zero, zAxisRotation_apply_one]
    linear_combination (q 0 ^ 2 + q 1 ^ 2) * Real.cos_sq_add_sin_sq θ
  have hrad_eq :
      ((zAxisRotation θ q 0) ^ 2 + (zAxisRotation θ q 1) ^ 2 - 5) *
          (20 / 21 - (zAxisRotation θ q 0) ^ 2 - (zAxisRotation θ q 1) ^ 2) -
        400 * (zAxisRotation θ q 2) ^ 2 / 21 =
      (q 0 ^ 2 + q 1 ^ 2 - 5) * (20 / 21 - q 0 ^ 2 - q 1 ^ 2) - 400 * q 2 ^ 2 / 21 := by
    rw [zAxisRotation_apply_two, show 20 / 21 - (zAxisRotation θ q 0) ^ 2 -
        (zAxisRotation θ q 1) ^ 2 = 20 / 21 - ((zAxisRotation θ q 0) ^ 2 +
          (zAxisRotation θ q 1) ^ 2) by ring, hr2]; ring
  ext i
  fin_cases i
  · change hurwitzFamilyField μ e (zAxisRotation θ q) 0 =
        zAxisRotation θ (hurwitzFamilyField μ e q) 0
    rw [hurwitzFamilyField_apply_zero (μ := μ) (e := e) (q := zAxisRotation θ q),
      zAxisRotation_apply_zero θ (hurwitzFamilyField μ e q),
      hurwitzFamilyField_apply_zero, hurwitzFamilyField_apply_one, hrad_eq, hr2,
      zAxisRotation_apply_zero, zAxisRotation_apply_one, zAxisRotation_apply_two]
    ring
  · change hurwitzFamilyField μ e (zAxisRotation θ q) 1 =
        zAxisRotation θ (hurwitzFamilyField μ e q) 1
    rw [hurwitzFamilyField_apply_one (μ := μ) (e := e) (q := zAxisRotation θ q),
      zAxisRotation_apply_one θ (hurwitzFamilyField μ e q),
      hurwitzFamilyField_apply_zero, hurwitzFamilyField_apply_one, hrad_eq, hr2,
      zAxisRotation_apply_zero, zAxisRotation_apply_one, zAxisRotation_apply_two]
    ring
  · simp only [Fin.reduceFinMk, hurwitzFamilyField_apply_two, zAxisRotation_apply_two, hr2]

/-- **Fréchet Jacobian conjugation under `z`-axis rotations**:
`fderiv ℝ (hurwitzFamilyField μ e) (zAxisRotation θ q)` equals the conjugation of
`fderiv ℝ (hurwitzFamilyField μ e) q` by `zAxisRotation θ`. -/
theorem fderiv_hurwitzFamilyField_zAxisRotation (μ e θ : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (hurwitzFamilyField μ e) (zAxisRotation θ q) =
      ((zAxisRotation θ).toContinuousLinearEquiv :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)).comp
        ((fderiv ℝ (hurwitzFamilyField μ e) q).comp
          ((zAxisRotation (-θ)).toContinuousLinearEquiv :
            EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))) := by
  let R := (zAxisRotation θ).toContinuousLinearEquiv
  have hf_rot : HasFDerivAt (hurwitzFamilyField μ e)
      (fderiv ℝ (hurwitzFamilyField μ e) (R q)) (R q) :=
    (hasFDerivAt_hurwitzFamilyField μ e (R q)).differentiableAt.hasFDerivAt
  have hf_q : HasFDerivAt (hurwitzFamilyField μ e)
      (fderiv ℝ (hurwitzFamilyField μ e) q) q :=
    (hasFDerivAt_hurwitzFamilyField μ e q).differentiableAt.hasFDerivAt
  have h1 : HasFDerivAt (fun p ↦ hurwitzFamilyField μ e (R p))
      ((fderiv ℝ (hurwitzFamilyField μ e) (R q)).comp (R : _ →L[ℝ] _)) q :=
    hf_rot.comp q R.hasFDerivAt
  have h2 : HasFDerivAt (fun p ↦ R (hurwitzFamilyField μ e p))
      ((R : _ →L[ℝ] _).comp (fderiv ℝ (hurwitzFamilyField μ e) q)) q :=
    R.hasFDerivAt.comp q hf_q
  have heq : (fun p ↦ hurwitzFamilyField μ e (R p)) = fun p ↦ R (hurwitzFamilyField μ e p) :=
    funext (hurwitzFamilyField_zAxisRotation μ e θ)
  rw [heq] at h1
  have hcomp_eq :
      (fderiv ℝ (hurwitzFamilyField μ e) (R q)).comp (R : _ →L[ℝ] _) =
        (R : _ →L[ℝ] _).comp (fderiv ℝ (hurwitzFamilyField μ e) q) :=
    h1.unique h2
  apply ContinuousLinearMap.ext
  intro v
  have hv :
      fderiv ℝ (hurwitzFamilyField μ e) (R q) v =
        R (fderiv ℝ (hurwitzFamilyField μ e) q (R.symm v)) := by
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply] using DFunLike.congr_fun hcomp_eq (R.symm v)
  have hsymm : R.symm v = zAxisRotation (-θ) v := by
    change (zAxisRotation θ).symm v = zAxisRotation (-θ) v
    rw [zAxisRotation_symm]
  simpa only [R, hsymm, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] using hv

/-- **Cartesian Jacobian matrix conjugation under `z`-axis rotations**:
`hurwitzJacobianMatrix μ e (zAxisRotation θ q) =
  zAxisRotationMatrix θ * hurwitzJacobianMatrix μ e q * zAxisRotationMatrix (-θ)`. -/
theorem hurwitzJacobianMatrix_zAxisRotation (μ e θ : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    hurwitzJacobianMatrix μ e (zAxisRotation θ q) =
      zAxisRotationMatrix θ * hurwitzJacobianMatrix μ e q * zAxisRotationMatrix (-θ) := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  rw [← toMatrix_fderiv_hurwitzFamilyField μ e (zAxisRotation θ q),
    fderiv_hurwitzFamilyField_zAxisRotation]
  change LinearMap.toMatrix b b
      ((zAxisRotation θ).toLinearEquiv.toLinearMap.comp
        (((fderiv ℝ (hurwitzFamilyField μ e) q).toLinearMap).comp
          (zAxisRotation (-θ)).toLinearEquiv.toLinearMap)) = _
  rw [LinearMap.toMatrix_comp b b b, LinearMap.toMatrix_comp b b b, toMatrix_zAxisRotation,
    toMatrix_fderiv_hurwitzFamilyField, toMatrix_zAxisRotation, Matrix.mul_assoc]

/-- **Rotational invariance of the Jacobian characteristic polynomial**: for every `μ, e, θ : ℝ`
and `q : EuclideanSpace ℝ (Fin 3)`, `fderiv ℝ (hurwitzFamilyField μ e) (zAxisRotation θ q)` and
`fderiv ℝ (hurwitzFamilyField μ e) q` have the same characteristic polynomial. -/
theorem charpoly_fderiv_hurwitzFamilyField_zAxisRotation
    (μ e θ : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    ((fderiv ℝ (hurwitzFamilyField μ e) (zAxisRotation θ q) :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :
      EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)).charpoly =
      ((fderiv ℝ (hurwitzFamilyField μ e) q :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :
        EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)).charpoly := by
  rw [fderiv_hurwitzFamilyField_zAxisRotation]
  have hsymm :
      ((zAxisRotation (-θ)).toContinuousLinearEquiv :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) =
        (((zAxisRotation θ).toContinuousLinearEquiv).symm :
          EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) := by
    rw [← zAxisRotation_symm, LinearIsometryEquiv.toContinuousLinearEquiv_symm]
  rw [hsymm]
  exact ContinuousLinearMap.charpoly_conj (zAxisRotation θ).toContinuousLinearEquiv
    (fderiv ℝ (hurwitzFamilyField μ e) q)

/-- **Reduction of the global Hurwitz property on `ℝ³` to `{y = 0}`**: the Fréchet derivative
`fderiv ℝ (hurwitzFamilyField μ e) q` is Hurwitz stable at every `q ∈ ℝ³` if and only if it is
Hurwitz stable at every point `(x, 0, z)` in the `{y = 0}` plane. -/
theorem forall_isHurwitzStable_fderiv_hurwitzFamilyField_iff_xz (μ e : ℝ) :
    (∀ q : EuclideanSpace ℝ (Fin 3), (fderiv ℝ (hurwitzFamilyField μ e) q).IsHurwitzStable) ↔
      ∀ x z : ℝ,
        (fderiv ℝ (hurwitzFamilyField μ e) (WithLp.toLp 2 ![x, 0, z])).IsHurwitzStable := by
  refine ⟨fun h x z ↦ h (WithLp.toLp 2 ![x, 0, z]), fun hxz q ↦ ?_⟩
  obtain ⟨θ, hθ⟩ := exists_zAxisRotation_xz q
  rw [← hθ, ContinuousLinearMap.isHurwitzStable_iff,
    charpoly_fderiv_hurwitzFamilyField_zAxisRotation, ← ContinuousLinearMap.isHurwitzStable_iff]
  exact hxz (Real.sqrt (q 0 ^ 2 + q 1 ^ 2)) (q 2)

end RotationalSymmetry

/-! ### 4. Characteristic Polynomial and Routh–Hurwitz Decomposition on `{y = 0}` -/

section RouthHurwitzSlice

/-- Auxiliary polynomial `g(x, z) = e x² + 10 e z + 10` appearing in the constant and linear
coefficients of the Jacobian characteristic polynomial on `{y = 0}`. -/
def auxPolyG (e x z : ℝ) : ℝ := e * x ^ 2 + 10 * e * z + 10

/-- Defining equation for `Papers.arxiv_2610_09176.auxPolyG`. -/
theorem auxPolyG_def (e x z : ℝ) : auxPolyG e x z = e * x ^ 2 + 10 * e * z + 10 := rfl

/-- Auxiliary polynomial `f₁(x, z) = 126 x⁴ - 160 x² z - 500 x² + 800 z² + 200`. -/
def auxPolyF1 (x z : ℝ) : ℝ := 126 * x ^ 4 - 160 * x ^ 2 * z - 500 * x ^ 2 + 800 * z ^ 2 + 200

/-- Defining equation for `Papers.arxiv_2610_09176.auxPolyF1`. -/
theorem auxPolyF1_def (x z : ℝ) :
    auxPolyF1 x z = 126 * x ^ 4 - 160 * x ^ 2 * z - 500 * x ^ 2 + 800 * z ^ 2 + 200 := rfl

/-- Auxiliary polynomial `f₂(x, z) = 21 x⁴ - 75 x² + 80 z² + 20`. -/
def auxPolyF2 (x z : ℝ) : ℝ := 21 * x ^ 4 - 75 * x ^ 2 + 80 * z ^ 2 + 20

/-- Defining equation for `Papers.arxiv_2610_09176.auxPolyF2`. -/
theorem auxPolyF2_def (x z : ℝ) : auxPolyF2 x z = 21 * x ^ 4 - 75 * x ^ 2 + 80 * z ^ 2 + 20 := rfl

/-- Auxiliary polynomial `f₃(x, z) = 21 x⁴ - 125 x² + 400 z² + 100`. -/
def auxPolyF3 (x z : ℝ) : ℝ := 21 * x ^ 4 - 125 * x ^ 2 + 400 * z ^ 2 + 100

/-- Defining equation for `Papers.arxiv_2610_09176.auxPolyF3`. -/
theorem auxPolyF3_def (x z : ℝ) :
    auxPolyF3 x z = 21 * x ^ 4 - 125 * x ^ 2 + 400 * z ^ 2 + 100 := rfl

/-- Auxiliary polynomial `f₄(x, z) = 21 x⁴ - 32 x² z - 75 x² + 80 z² + 20`. -/
def auxPolyF4 (x z : ℝ) : ℝ := 21 * x ^ 4 - 32 * x ^ 2 * z - 75 * x ^ 2 + 80 * z ^ 2 + 20

/-- Defining equation for `Papers.arxiv_2610_09176.auxPolyF4`. -/
theorem auxPolyF4_def (x z : ℝ) :
    auxPolyF4 x z = 21 * x ^ 4 - 32 * x ^ 2 * z - 75 * x ^ 2 + 80 * z ^ 2 + 20 := rfl

/-- Quadratic coefficient `c₂(μ, x, z)` (negative trace) of the Jacobian characteristic polynomial
at `(x, 0, z)`. -/
noncomputable def charCoeff2 (μ x z : ℝ) : ℝ :=
  1 + μ * (6 * (x ^ 2 - 125 / 63) ^ 2 + 800 * z ^ 2 / 21 - 18650 / 1323)

/-- Defining equation for `Papers.arxiv_2610_09176.charCoeff2`. -/
theorem charCoeff2_def (μ x z : ℝ) :
    charCoeff2 μ x z = 1 + μ * (6 * (x ^ 2 - 125 / 63) ^ 2 + 800 * z ^ 2 / 21 - 18650 / 1323) := rfl

/-- Linear coefficient `c₁(μ, e, x, z)` (sum of `2 × 2` principal minors) of the Jacobian
characteristic polynomial at `(x, 0, z)`. -/
noncomputable def charCoeff1 (μ e x z : ℝ) : ℝ :=
  (1 / 100) * (2 * e * x ^ 2 + auxPolyG e x z) * auxPolyG e x z +
    (μ / 21) * auxPolyF1 x z + (5 * μ ^ 2 / 441) * auxPolyF2 x z * auxPolyF3 x z

/-- Defining equation for `Papers.arxiv_2610_09176.charCoeff1`. -/
theorem charCoeff1_def (μ e x z : ℝ) :
    charCoeff1 μ e x z =
      (1 / 100) * (2 * e * x ^ 2 + auxPolyG e x z) * auxPolyG e x z +
        (μ / 21) * auxPolyF1 x z + (5 * μ ^ 2 / 441) * auxPolyF2 x z * auxPolyF3 x z := rfl

/-- Constant coefficient `c₀(μ, e, x, z)` (negative determinant) of the Jacobian characteristic
polynomial at `(x, 0, z)`. -/
noncomputable def charCoeff0 (μ e x z : ℝ) : ℝ :=
  (1 / 100) * (auxPolyG e x z) ^ 2 + (5 * μ ^ 2 / 441) * auxPolyF3 x z * auxPolyF4 x z

/-- Defining equation for `Papers.arxiv_2610_09176.charCoeff0`. -/
theorem charCoeff0_def (μ e x z : ℝ) :
    charCoeff0 μ e x z =
      (1 / 100) * (auxPolyG e x z) ^ 2 + (5 * μ ^ 2 / 441) * auxPolyF3 x z * auxPolyF4 x z := rfl

/-- Routh–Hurwitz quantity `d(μ, e, x, z) = c₂ c₁ - c₀` for the Jacobian characteristic polynomial
at `(x, 0, z)`. -/
noncomputable def routhHurd (μ e x z : ℝ) : ℝ :=
  charCoeff2 μ x z * charCoeff1 μ e x z - charCoeff0 μ e x z

/-- Defining equation for `Papers.arxiv_2610_09176.routhHurd`. -/
theorem routhHurd_def (μ e x z : ℝ) :
    routhHurd μ e x z = charCoeff2 μ x z * charCoeff1 μ e x z - charCoeff0 μ e x z := rfl

/-- Degree-`0` coefficient `d₀(e, x, z) = (e / 50) x² g(x, z)` of
`Papers.arxiv_2610_09176.routhHurd` in powers of `μ`.
-/
noncomputable def routhDelta0 (e x z : ℝ) : ℝ :=
  (e / 50) * x ^ 2 * auxPolyG e x z

/-- Defining equation for `Papers.arxiv_2610_09176.routhDelta0`. -/
theorem routhDelta0_def (e x z : ℝ) :
    routhDelta0 e x z = (e / 50) * x ^ 2 * auxPolyG e x z := rfl

/-- Degree-`1` coefficient `d₁(e, x, z)` of `Papers.arxiv_2610_09176.routhHurd` in powers of `μ`.
-/
noncomputable def routhDelta1 (e x z : ℝ) : ℝ :=
  (1 / 21) *
    (400 + 400 * e * z + (200 * e ^ 2 + 1600) * z ^ 2 + 1600 * e * z ^ 3 + 800 * e ^ 2 * z ^ 4 +
      (80 * e - 1000) * x ^ 2 - 20 * e * (25 * e - 16) * z ^ 2 * x ^ 2 +
      (80 * e ^ 2 - 1000 * e - 160) * z * x ^ 2 + (6 * e ^ 2 - 200 * e + 252) * x ^ 4 +
      320 * e ^ 2 * z ^ 3 * x ^ 2 - 4 * e * (50 * e - 63) * z * x ^ 4 +
      150 * e ^ 2 * z ^ 2 * x ^ 4 + (252 / 5) * e ^ 2 * z * x ^ 6 -
      (3 / 5) * e * (25 * e - 84) * x ^ 6 + (189 / 50) * e ^ 2 * x ^ 8)

/-- Defining equation for `Papers.arxiv_2610_09176.routhDelta1`. -/
theorem routhDelta1_def (e x z : ℝ) :
    routhDelta1 e x z =
      (1 / 21) *
        (400 + 400 * e * z + (200 * e ^ 2 + 1600) * z ^ 2 + 1600 * e * z ^ 3 +
          800 * e ^ 2 * z ^ 4 + (80 * e - 1000) * x ^ 2 -
          20 * e * (25 * e - 16) * z ^ 2 * x ^ 2 + (80 * e ^ 2 - 1000 * e - 160) * z * x ^ 2 +
          (6 * e ^ 2 - 200 * e + 252) * x ^ 4 + 320 * e ^ 2 * z ^ 3 * x ^ 2 -
          4 * e * (50 * e - 63) * z * x ^ 4 + 150 * e ^ 2 * z ^ 2 * x ^ 4 +
          (252 / 5) * e ^ 2 * z * x ^ 6 - (3 / 5) * e * (25 * e - 84) * x ^ 6 +
          (189 / 50) * e ^ 2 * x ^ 8) := rfl

/-- Degree-`2` coefficient `d₂(x, z)` of `Papers.arxiv_2610_09176.routhHurd` in powers of `μ`. -/
noncomputable def routhDelta2 (x z : ℝ) : ℝ :=
  (1 / 441) *
    (40000 + 320000 * z ^ 2 + 640000 * z ^ 4 - 64000 * z ^ 3 * x ^ 2 -
      800000 * z ^ 2 * x ^ 2 - 16000 * z * x ^ 2 - 200000 * x ^ 2 +
      201600 * z ^ 2 * x ^ 4 + 60000 * z * x ^ 4 + 300400 * x ^ 4 -
      16800 * z * x ^ 6 - 126000 * x ^ 6 + 15876 * x ^ 8)

/-- Defining equation for `Papers.arxiv_2610_09176.routhDelta2`. -/
theorem routhDelta2_def (x z : ℝ) :
    routhDelta2 x z =
      (1 / 441) *
        (40000 + 320000 * z ^ 2 + 640000 * z ^ 4 - 64000 * z ^ 3 * x ^ 2 -
          800000 * z ^ 2 * x ^ 2 - 16000 * z * x ^ 2 - 200000 * x ^ 2 +
          201600 * z ^ 2 * x ^ 4 + 60000 * z * x ^ 4 + 300400 * x ^ 4 -
          16800 * z * x ^ 6 - 126000 * x ^ 6 + 15876 * x ^ 8) := rfl

/-- Degree-`3` coefficient
`d₃(x, z) = (10 / 9261) (63 x⁴ - 250 x² + 400 z² + 100) f₂(x, z) f₃(x, z)`
of `Papers.arxiv_2610_09176.routhHurd` in powers of `μ`. -/
noncomputable def routhDelta3 (x z : ℝ) : ℝ :=
  (10 / 9261) * ((63 * x ^ 4 - 250 * x ^ 2 + 400 * z ^ 2 + 100) * auxPolyF2 x z * auxPolyF3 x z)

/-- Defining equation for `Papers.arxiv_2610_09176.routhDelta3`. -/
theorem routhDelta3_def (x z : ℝ) :
    routhDelta3 x z =
      (10 / 9261) *
        ((63 * x ^ 4 - 250 * x ^ 2 + 400 * z ^ 2 + 100) * auxPolyF2 x z * auxPolyF3 x z) := rfl

private lemma trace_hurwitzJacobianMatrix_xz (μ e x z : ℝ) :
    -(hurwitzJacobianMatrix μ e (WithLp.toLp 2 ![x, 0, z])).trace = charCoeff2 μ x z := by
  rw [Matrix.trace_fin_three, hurwitzJacobianMatrix_def, charCoeff2_def]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons]
  ring

private lemma principalMinorSum_two_hurwitzJacobianMatrix_xz (μ e x z : ℝ) :
    (hurwitzJacobianMatrix μ e (WithLp.toLp 2 ![x, 0, z])).principalMinorSum 2 =
      charCoeff1 μ e x z := by
  rw [Matrix.principalMinorSum_two_fin_three, hurwitzJacobianMatrix_def, charCoeff1_def,
    auxPolyG_def, auxPolyF1_def, auxPolyF2_def, auxPolyF3_def]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons]
  ring

private lemma det_hurwitzJacobianMatrix_xz (μ e x z : ℝ) :
    -(hurwitzJacobianMatrix μ e (WithLp.toLp 2 ![x, 0, z])).det = charCoeff0 μ e x z := by
  rw [Matrix.det_fin_three, hurwitzJacobianMatrix_def, charCoeff0_def, auxPolyG_def,
    auxPolyF3_def, auxPolyF4_def]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons]
  ring

/-- **Explicit cubic characteristic polynomial on `{y = 0}`**: at `q = (x, 0, z)`, the
characteristic polynomial of `fderiv ℝ (hurwitzFamilyField μ e) q` is
`X³ + C (charCoeff2 μ x z) X² + C (charCoeff1 μ e x z) X + C (charCoeff0 μ e x z)`. -/
theorem charpoly_fderiv_hurwitzFamilyField_xz (μ e x z : ℝ) :
    ((fderiv ℝ (hurwitzFamilyField μ e) (WithLp.toLp 2 ![x, 0, z]) :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :
      EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)).charpoly =
      Polynomial.X ^ 3 + Polynomial.C (charCoeff2 μ x z) * Polynomial.X ^ 2 +
        Polynomial.C (charCoeff1 μ e x z) * Polynomial.X + Polynomial.C (charCoeff0 μ e x z) := by
  rw [charpoly_fderiv_hurwitzFamilyField, Matrix.charpoly_fin_three,
    ← trace_hurwitzJacobianMatrix_xz μ e x z,
    ← principalMinorSum_two_hurwitzJacobianMatrix_xz μ e x z,
    ← det_hurwitzJacobianMatrix_xz μ e x z, map_neg, map_neg]
  ring

/-- **Expansion of the Routh–Hurwitz determinant `d = c₂ c₁ - c₀` in powers of `μ`**:
`routhHurd μ e x z = routhDelta0 e x z + μ * (routhDelta1 e x z + routhDelta2 x z * μ +
  routhDelta3 x z * μ ^ 2)`. -/
theorem routhHurd_eq_delta_poly (μ e x z : ℝ) :
    routhHurd μ e x z =
      routhDelta0 e x z +
        μ * (routhDelta1 e x z + routhDelta2 x z * μ + routhDelta3 x z * μ ^ 2) := by
  rw [routhHurd_def, charCoeff2_def, charCoeff1_def, charCoeff0_def, routhDelta0_def,
    routhDelta1_def, routhDelta2_def, routhDelta3_def, auxPolyG_def, auxPolyF1_def, auxPolyF2_def,
    auxPolyF3_def, auxPolyF4_def]
  ring

/-- **Minimal Routh–Hurwitz stability criterion on `{y = 0}`**: at `(x, 0, z)`,
`fderiv ℝ (hurwitzFamilyField μ e) (x, 0, z)` is Hurwitz stable if and only if
`0 < charCoeff2 μ x z`, `0 < charCoeff0 μ e x z`, and `0 < routhHurd μ e x z`. -/
theorem isHurwitzStable_fderiv_hurwitzFamilyField_xz_iff (μ e x z : ℝ) :
    (fderiv ℝ (hurwitzFamilyField μ e) (WithLp.toLp 2 ![x, 0, z])).IsHurwitzStable ↔
      0 < charCoeff2 μ x z ∧ 0 < charCoeff0 μ e x z ∧ 0 < routhHurd μ e x z := by
  rw [ContinuousLinearMap.isHurwitzStable_iff, charpoly_fderiv_hurwitzFamilyField_xz,
    Polynomial.forall_re_neg_of_aeval_cubic_iff, routhHurd_def]
  exact ⟨fun ⟨h2, _, h0, hprod⟩ ↦ ⟨h2, h0, sub_pos.mpr hprod⟩,
    fun ⟨h2, h0, hd⟩ ↦ ⟨h2, by nlinarith, h0, sub_pos.mp hd⟩⟩

end RouthHurwitzSlice

end Papers.arxiv_2610_09176

end
