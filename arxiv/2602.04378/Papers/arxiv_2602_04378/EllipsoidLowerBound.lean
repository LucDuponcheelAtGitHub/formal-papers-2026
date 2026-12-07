module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jannis Halbey, Daniel Deza, Max Zimmer,
Christophe Roux, Bartolomeo Stellato, and Sebastian Pokutta, "Lower Bounds for Frank-Wolfe on
Strongly Convex Sets", arXiv:2602.04378 (v1), https://arxiv.org/abs/2602.04378. Original paper
copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.WeightedNorm
public import PaperLib.Geometry.Convex.JohnUniqueness
public import PaperLib.Optimization.FrankWolfe.LineSearch
public import Papers.arxiv_2602_04378.LowerBound

import PaperLib.Probability.CentralLimitTheorem.MatrixSlutsky
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Positivity

/-!
# Tight `Ω(1 / t²)` Lower Bounds for Strongly Convex Quadratics on Centered Ellipsoids

We formalize Corollary 17 of `arXiv:2602.04378v3`,
extending the Euclidean unit-ball lower bound (`Papers.arxiv_2602_04378.LowerBound`) via the
positive-definite matrix square-root equivalence `Φ = A^{1/2}` (`CFC.sqrt A`) to centered
ellipsoids `Matrix.weightedClosedBall A 0 1 = {x | ⟪x, A x⟫_ℝ ≤ 1}` (`Convex.IsEllipsoid`):

- **Ellipsoid geometry (`ellipsoidSet_eq_weightedClosedBall`, `isEllipsoid_weightedClosedBall`)**:
  equivalence `{x | ⟪x, A.toEuclideanLin x⟫_ℝ ≤ 1} = Matrix.weightedClosedBall A 0 1` and
  `Convex.IsEllipsoid (Matrix.weightedClosedBall A 0 1)` for every positive-definite matrix `A`.
- **Strongly convex quadratics (`quadraticObj`, `quadraticGrad`, `IsStronglyConvexQuadratic`)**:
  quadratic objectives `1 / 2 * ⟪x, Q x⟫_ℝ + ⟪c, x⟫_ℝ`, their gradient maps `Q x + c`, global
  `μ`-strong convexity, and global `L`-Lipschitz gradient smoothness when `Q.PosDef`.
- **Ellipsoid lower bounds (`lower_bound_quadratic_on_any_ellipsoid`,
  `exists_ellipsoid_quadratic_lower_bound`, `witness_anisotropicEllipse_fin2_horizon10`)**:
  for every `2 ≤ d`, `A.PosDef`, and `0 < α`, an aligned strongly convex quadratic achieves the
  `(9 / 7688) * α / t²` exact line-search Frank-Wolfe lower bound on
  `Matrix.weightedClosedBall A 0 1`, specializing on the anisotropic ellipsoid
  `diag(1, 2, ..., 2)` (`α = 2`) to the uniform `9 / 3844 / t²` rate, together with an explicit
  `d = 2, T = 10` non-vacuity witness.

## Main declarations

- **Ellipsoid carriers & quadratics**:
  `Papers.arxiv_2602_04378.ellipsoidSet_eq_weightedClosedBall`,
  `Papers.arxiv_2602_04378.isEllipsoid_weightedClosedBall`,
  `Papers.arxiv_2602_04378.quadraticObj`, `Papers.arxiv_2602_04378.quadraticObj_def`,
  `Papers.arxiv_2602_04378.quadraticGrad`, `Papers.arxiv_2602_04378.quadraticGrad_def`,
  `Papers.arxiv_2602_04378.IsStronglyConvexQuadratic`,
  `Papers.arxiv_2602_04378.isStronglyConvexQuadratic_def`,
  `Papers.arxiv_2602_04378.isStronglyConvexQuadratic_iff`,
  `Papers.arxiv_2602_04378.isStronglyConvexQuadratic_quadraticObj`,
  `Papers.arxiv_2602_04378.exists_strongConvexOn_quadraticObj`,
  `Papers.arxiv_2602_04378.exists_hasLipschitzGrad_quadraticObj`.
- **Ellipsoid lower bounds & witness**:
  `Papers.arxiv_2602_04378.lower_bound_quadratic_on_any_ellipsoid`,
  `Papers.arxiv_2602_04378.exists_ellipsoid_quadratic_lower_bound`,
  `Papers.arxiv_2602_04378.witness_anisotropicEllipse_fin2_horizon10`.

## Source correspondence

Anchored to `main.tex` (Section 4) and
`appendix.tex` (Appendix C):
- `\label{cor:ball_quadratic_lower_bound}`:
  `Papers.arxiv_2602_04378.ellipsoidSet_eq_weightedClosedBall`,
  `Papers.arxiv_2602_04378.isEllipsoid_weightedClosedBall`,
  `Papers.arxiv_2602_04378.quadraticObj`, `Papers.arxiv_2602_04378.quadraticGrad`,
  `Papers.arxiv_2602_04378.IsStronglyConvexQuadratic`,
  `Papers.arxiv_2602_04378.lower_bound_quadratic_on_any_ellipsoid`,
  `Papers.arxiv_2602_04378.exists_ellipsoid_quadratic_lower_bound`,
  `Papers.arxiv_2602_04378.witness_anisotropicEllipse_fin2_horizon10`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_04378

open Optimization Metric Set
open scoped InnerProductSpace RealInnerProductSpace Matrix MatrixOrder

/-! ### Positive-definite matrix square-root equivalence and centered ellipsoids -/

section EllipsoidGeometry

private lemma exists_posDef_sqrt_linearEquiv {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) :
    ∃ Φ : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d),
      (∀ x, Φ x = (CFC.sqrt A).toEuclideanLin x) ∧
      (∀ y, Φ.symm y = (CFC.sqrt A)⁻¹.toEuclideanLin y) ∧
      (∀ z u, ⟪Φ z, u⟫_ℝ = ⟪z, Φ u⟫_ℝ) ∧
      (∀ z, ⟪z, A.toEuclideanLin z⟫_ℝ = ‖Φ z‖ ^ 2) := by
  set S : Matrix (Fin d) (Fin d) ℝ := CFC.sqrt A
  have hS_pd : S.PosDef := hA.posDef_cfc_sqrt
  have hdet : IsUnit S.det := hS_pd.det_pos.ne'.isUnit
  have hleft : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hdet
  have hright : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hdet
  have htr : Sᵀ = S := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hS_pd.isHermitian.eq
  have hmul_self : Sᵀ * S = A := by
    rw [htr]
    exact CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  let Φ : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toLinearMap := S.toEuclideanLin
      invFun := S⁻¹.toEuclideanLin
      left_inv := fun x ↦ by
        change S⁻¹.toEuclideanLin (S.toEuclideanLin x) = x
        rw [← Matrix.mul_toEuclideanLin_apply, hleft, Matrix.toEuclideanLin,
          Matrix.toLpLin_one, LinearMap.id_apply]
      right_inv := fun y ↦ by
        change S.toEuclideanLin (S⁻¹.toEuclideanLin y) = y
        rw [← Matrix.mul_toEuclideanLin_apply, hright, Matrix.toEuclideanLin,
          Matrix.toLpLin_one, LinearMap.id_apply] }
  refine ⟨Φ, fun _ ↦ rfl, fun _ ↦ rfl, fun z u ↦ ?_, fun z ↦ ?_⟩
  · change ⟪S.toEuclideanLin z, u⟫_ℝ = ⟪z, S.toEuclideanLin u⟫_ℝ
    rw [Matrix.inner_toEuclideanLin_eq_inner_transpose S z u, htr]
  · change ⟪z, A.toEuclideanLin z⟫_ℝ = ‖S.toEuclideanLin z‖ ^ 2
    rw [← Matrix.weightedNorm_sq_of_posSemidef hA.posSemidef z,
      Matrix.weightedNorm_eq_norm_toEuclideanLin hmul_self z]

/-- For every positive-definite matrix `A : Matrix (Fin d) (Fin d) ℝ`, the quadratic sublevel set
`{x | ⟪x, A.toEuclideanLin x⟫_ℝ ≤ 1}` coincides with `Matrix.weightedClosedBall A 0 1`. -/
theorem ellipsoidSet_eq_weightedClosedBall {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) :
    {x : EuclideanSpace ℝ (Fin d) | ⟪x, Matrix.toEuclideanLin A x⟫_ℝ ≤ 1} =
      Matrix.weightedClosedBall A 0 1 := by
  ext x
  rw [Matrix.mem_weightedClosedBall_iff, Matrix.weightedDist_def, zero_sub, Matrix.weightedNorm_neg,
    ← sq_le_sq₀ (Matrix.weightedNorm_nonneg A x) zero_le_one, one_pow,
    Matrix.weightedNorm_sq_of_posSemidef hA.posSemidef]
  rfl

/-- For every positive-definite matrix `A : Matrix (Fin d) (Fin d) ℝ`,
`Matrix.weightedClosedBall A 0 1` is an affine ellipsoid (`Convex.IsEllipsoid`). -/
theorem isEllipsoid_weightedClosedBall {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) :
    Convex.IsEllipsoid (Matrix.weightedClosedBall A 0 1) := by
  obtain ⟨Φ, _, _, _, hnorm⟩ := exists_posDef_sqrt_linearEquiv hA
  rw [Convex.isEllipsoid_iff_exists_linearEquiv_add]
  refine ⟨Φ.symm, 0, ?_⟩
  ext x
  rw [Matrix.mem_weightedClosedBall_iff, Matrix.weightedDist_def, zero_sub, Matrix.weightedNorm_neg,
    ← sq_le_sq₀ (Matrix.weightedNorm_nonneg A x) zero_le_one, one_pow,
    Matrix.weightedNorm_sq_of_posSemidef hA.posSemidef, hnorm, mem_image]
  constructor
  · intro hx
    refine ⟨Φ x, ?_, by simp⟩
    rw [mem_closedBall_zero_iff]
    exact le_of_pow_le_pow_left₀ two_ne_zero zero_le_one (by simpa using hx)
  · rintro ⟨y, hy, rfl⟩
    rw [mem_closedBall_zero_iff] at hy
    simp only [add_zero, Φ.apply_symm_apply]
    nlinarith [norm_nonneg y]

end EllipsoidGeometry

/-! ### Strongly convex quadratic objectives and gradients -/

section QuadraticObjectives

/-- Quadratic objective `f(x) = 1 / 2 * ⟪x, Q x⟫_ℝ + ⟪c, x⟫_ℝ` on `EuclideanSpace ℝ (Fin d)`. -/
def quadraticObj {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) (c x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2 : ℝ) * ⟪x, Matrix.toEuclideanLin Q x⟫_ℝ + ⟪c, x⟫_ℝ

/-- Definitional unfolding of `quadraticObj`. -/
theorem quadraticObj_def {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ)
    (c x : EuclideanSpace ℝ (Fin d)) :
    quadraticObj Q c x = (1 / 2 : ℝ) * ⟪x, Matrix.toEuclideanLin Q x⟫_ℝ + ⟪c, x⟫_ℝ := by
  unfold quadraticObj
  rfl

/-- Gradient map `∇f(x) = Q x + c` of `quadraticObj Q c` when `Q` is symmetric. -/
def quadraticGrad {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ)
    (c x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  Matrix.toEuclideanLin Q x + c

/-- Definitional unfolding of `quadraticGrad`. -/
theorem quadraticGrad_def {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ)
    (c x : EuclideanSpace ℝ (Fin d)) :
    quadraticGrad Q c x = Matrix.toEuclideanLin Q x + c := by
  unfold quadraticGrad
  rfl

/-- Predicate characterizing strongly convex quadratic functions on `EuclideanSpace ℝ (Fin d)`. -/
def IsStronglyConvexQuadratic {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∃ (Q : Matrix (Fin d) (Fin d) ℝ) (c : EuclideanSpace ℝ (Fin d)) (c₀ : ℝ),
    Q.PosDef ∧
      ∀ x, f x = (1 / 2 : ℝ) * ⟪x, Matrix.toEuclideanLin Q x⟫_ℝ + ⟪c, x⟫_ℝ + c₀

/-- Definitional unfolding of `IsStronglyConvexQuadratic`. -/
theorem isStronglyConvexQuadratic_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsStronglyConvexQuadratic f =
      (∃ (Q : Matrix (Fin d) (Fin d) ℝ) (c : EuclideanSpace ℝ (Fin d)) (c₀ : ℝ),
        Q.PosDef ∧
          ∀ x, f x = (1 / 2 : ℝ) * ⟪x, Matrix.toEuclideanLin Q x⟫_ℝ + ⟪c, x⟫_ℝ + c₀) := by
  unfold IsStronglyConvexQuadratic
  rfl

@[simp, grind =]
theorem isStronglyConvexQuadratic_iff {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsStronglyConvexQuadratic f ↔
      ∃ (Q : Matrix (Fin d) (Fin d) ℝ) (c : EuclideanSpace ℝ (Fin d)) (c₀ : ℝ),
        Q.PosDef ∧
          ∀ x, f x = (1 / 2 : ℝ) * ⟪x, Matrix.toEuclideanLin Q x⟫_ℝ + ⟪c, x⟫_ℝ + c₀ :=
  Iff.rfl

/-- For every positive-definite `Q : Matrix (Fin d) (Fin d) ℝ`, `quadraticObj Q c` satisfies
`IsStronglyConvexQuadratic`. -/
theorem isStronglyConvexQuadratic_quadraticObj {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q.PosDef) (c : EuclideanSpace ℝ (Fin d)) :
    IsStronglyConvexQuadratic (quadraticObj Q c) :=
  ⟨Q, c, 0, hQ, fun x ↦ by simp [quadraticObj_def]⟩

/-- Every positive-definite quadratic `quadraticObj Q c` is globally `μ`-strongly convex for some
`0 < μ`. -/
theorem exists_strongConvexOn_quadraticObj {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q.PosDef) (c : EuclideanSpace ℝ (Fin d)) :
    ∃ μ : ℝ, 0 < μ ∧ StrongConvexOn Set.univ μ (quadraticObj Q c) := by
  obtain ⟨Φ, _, _, _, hnorm⟩ := exists_posDef_sqrt_linearEquiv hQ
  let L_inv : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    Φ.symm.toLinearMap.toContinuousLinearMap
  let M : ℝ := ‖L_inv‖ + 1
  have hM_pos : 0 < M := by positivity
  let μ : ℝ := M⁻¹ ^ 2
  have hμ_pos : 0 < μ := by positivity
  have hcoer : ∀ v : EuclideanSpace ℝ (Fin d), μ * ‖v‖ ^ 2 ≤ ⟪v, Q.toEuclideanLin v⟫_ℝ := fun v ↦ by
    have hv_le : ‖v‖ ≤ M * ‖Φ v‖ := by
      calc
        ‖v‖ = ‖L_inv (Φ v)‖ := by simp [L_inv]
        _ ≤ ‖L_inv‖ * ‖Φ v‖ := L_inv.le_opNorm (Φ v)
        _ ≤ M * ‖Φ v‖ := mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) (norm_nonneg _)
    have hdiv : M⁻¹ * ‖v‖ ≤ ‖Φ v‖ := by
      rw [inv_mul_le_iff₀ hM_pos]
      exact hv_le
    have hsq := pow_le_pow_left₀ (by positivity) hdiv 2
    rw [mul_pow, ← hnorm v] at hsq
    exact hsq
  refine ⟨μ, hμ_pos, ?_⟩
  rw [strongConvexOn_iff_convex]
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [quadraticObj_def, smul_eq_mul]
  have hsymm : ⟪x, Q.toEuclideanLin y⟫_ℝ = ⟪y, Q.toEuclideanLin x⟫_ℝ := by
    have htr : Qᵀ = Q := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hQ.isHermitian.eq]
    rw [Matrix.inner_toEuclideanLin_eq_inner_transpose, htr, real_inner_comm]
  have hquad_exp :
      ⟪a • x + b • y, Q.toEuclideanLin (a • x + b • y)⟫_ℝ =
        a ^ 2 * ⟪x, Q.toEuclideanLin x⟫_ℝ + 2 * a * b * ⟪x, Q.toEuclideanLin y⟫_ℝ +
          b ^ 2 * ⟪y, Q.toEuclideanLin y⟫_ℝ := by
    rw [map_add, map_smul, map_smul, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
      hsymm]
    ring
  have hsub_exp :
      ⟪x - y, Q.toEuclideanLin (x - y)⟫_ℝ =
        ⟪x, Q.toEuclideanLin x⟫_ℝ - 2 * ⟪x, Q.toEuclideanLin y⟫_ℝ +
          ⟪y, Q.toEuclideanLin y⟫_ℝ := by
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hsymm]
    ring
  have hnorm_comb :
      ‖a • x + b • y‖ ^ 2 =
        a ^ 2 * ‖x‖ ^ 2 + 2 * a * b * ⟪x, y⟫_ℝ + b ^ 2 * ‖y‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
      mul_pow, mul_pow, real_inner_smul_left, real_inner_smul_right]
    ring
  have hnorm_sub : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + ‖y‖ ^ 2 := norm_sub_sq_real x y
  have hlin_comb : ⟪c, a • x + b • y⟫_ℝ = a * ⟪c, x⟫_ℝ + b * ⟪c, y⟫_ℝ := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have hcoer_xy := hcoer (x - y)
  have hb_eq : b = 1 - a := by linarith
  have hdiff_id :
      (a * (1 / 2 * ⟪x, Q.toEuclideanLin x⟫_ℝ + ⟪c, x⟫_ℝ - μ / 2 * ‖x‖ ^ 2) +
          b * (1 / 2 * ⟪y, Q.toEuclideanLin y⟫_ℝ + ⟪c, y⟫_ℝ - μ / 2 * ‖y‖ ^ 2)) -
        (1 / 2 * (a ^ 2 * ⟪x, Q.toEuclideanLin x⟫_ℝ + 2 * a * b * ⟪x, Q.toEuclideanLin y⟫_ℝ +
            b ^ 2 * ⟪y, Q.toEuclideanLin y⟫_ℝ) + (a * ⟪c, x⟫_ℝ + b * ⟪c, y⟫_ℝ) -
          μ / 2 * (a ^ 2 * ‖x‖ ^ 2 + 2 * a * b * ⟪x, y⟫_ℝ + b ^ 2 * ‖y‖ ^ 2)) =
        (a * b / 2) *
          ((⟪x, Q.toEuclideanLin x⟫_ℝ - 2 * ⟪x, Q.toEuclideanLin y⟫_ℝ +
              ⟪y, Q.toEuclideanLin y⟫_ℝ) -
            μ * (‖x‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + ‖y‖ ^ 2)) := by
    rw [hb_eq]
    ring
  rw [hquad_exp, hlin_comb, hnorm_comb]
  have hnonneg_prod :
      0 ≤ (a * b / 2) * (⟪x - y, Q.toEuclideanLin (x - y)⟫_ℝ - μ * ‖x - y‖ ^ 2) :=
    mul_nonneg (by positivity) (by linarith)
  rw [hsub_exp, hnorm_sub] at hnonneg_prod
  linarith

/-- Every symmetric positive-definite quadratic `quadraticObj Q c` has `L`-Lipschitz gradient
`quadraticGrad Q c` for some `0 < L`. -/
theorem exists_hasLipschitzGrad_quadraticObj {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q.PosDef) (c : EuclideanSpace ℝ (Fin d)) :
    ∃ L : ℝ, 0 < L ∧ TauCeti.HasLipschitzGrad L (quadraticObj Q c) (quadraticGrad Q c) := by
  obtain ⟨Φ, hΦ, _, hadj, hnorm⟩ := exists_posDef_sqrt_linearEquiv hQ
  let A_clm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    Q.toEuclideanLin.toContinuousLinearMap
  let S_clm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    Φ.toLinearMap.toContinuousLinearMap
  let L : ℝ := ‖A_clm‖ + 1
  have hL_pos : 0 < L := by positivity
  refine ⟨L, hL_pos, ?_⟩
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨hL_pos.le, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hquad_eq : quadraticObj Q c =
        fun z ↦ (1 / 2 : ℝ) * ‖S_clm z‖ ^ 2 + innerSL ℝ c z := by
      ext z
      simp [quadraticObj_def, S_clm, hnorm z]
    rw [hquad_eq]
    have hfd_norm : HasFDerivAt (fun z ↦ ‖S_clm z‖ ^ 2)
        ((2 • innerSL ℝ (S_clm x)).comp S_clm) x :=
      ((hasStrictFDerivAt_norm_sq (S_clm x)).hasFDerivAt).comp x S_clm.hasFDerivAt
    have hfd_half := hfd_norm.const_mul (1 / 2 : ℝ)
    have hfd_sum := hfd_half.add (innerSL ℝ c).hasFDerivAt
    have hfun_sum :
        ((fun y ↦ 1 / 2 * ‖S_clm y‖ ^ 2) + ⇑(innerSL ℝ c)) =
          fun z ↦ (1 / 2 : ℝ) * ‖S_clm z‖ ^ 2 + innerSL ℝ c z := rfl
    rw [hfun_sum] at hfd_sum
    refine hfd_sum.congr_fderiv ?_
    ext z
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_eq_mul]
    have hS_sq : Φ (Φ x) = Q.toEuclideanLin x := by
      have hmul : CFC.sqrt Q * CFC.sqrt Q = Q :=
        CFC.sqrt_mul_sqrt_self Q hQ.posSemidef.nonneg
      rw [hΦ, hΦ, ← Matrix.mul_toEuclideanLin_apply, hmul]
    have hinner_S : ⟪S_clm x, S_clm z⟫_ℝ = ⟪Q.toEuclideanLin x, z⟫_ℝ := by
      calc
        ⟪S_clm x, S_clm z⟫_ℝ = ⟪Φ x, Φ z⟫_ℝ := rfl
        _ = ⟪Φ z, Φ x⟫_ℝ := real_inner_comm (Φ z) (Φ x)
        _ = ⟪z, Φ (Φ x)⟫_ℝ := hadj z (Φ x)
        _ = ⟪Φ (Φ x), z⟫_ℝ := real_inner_comm (Φ (Φ x)) z
        _ = ⟪Q.toEuclideanLin x, z⟫_ℝ := by rw [hS_sq]
    rw [hinner_S, quadraticGrad_def, inner_add_left]
    ring
  · have hdiff : quadraticGrad Q c x - quadraticGrad Q c y = A_clm (x - y) := by
      rw [quadraticGrad_def, quadraticGrad_def]
      change (Q.toEuclideanLin x + c) - (Q.toEuclideanLin y + c) = Q.toEuclideanLin (x - y)
      rw [map_sub]
      abel
    rw [hdiff]
    calc
      ‖A_clm (x - y)‖ ≤ ‖A_clm‖ * ‖x - y‖ := A_clm.le_opNorm (x - y)
      _ ≤ L * ‖x - y‖ := mul_le_mul_of_nonneg_right (by dsimp [L]; linarith) (norm_nonneg _)

end QuadraticObjectives

/-! ### `Ω(1 / t²)` lower bounds on centered ellipsoids and `d = 2` anisotropic witness -/

section EllipsoidLowerBounds

/-- **Lower bound for quadratic minimization on any centered ellipsoid.**
For every dimension `2 ≤ d`, positive-definite matrix `A : Matrix (Fin d) (Fin d) ℝ`, and curvature
scale `0 < α`, there exist `c, xStar : EuclideanSpace ℝ (Fin d)` such that `xStar` minimizes
`quadraticObj (α • A) c` over `Matrix.weightedClosedBall A 0 1`, and for every horizon `T : ℕ`,
there exists `x₀` in the ellipsoid from which an exact line-search Frank-Wolfe trajectory exists and
every exact line-search trajectory satisfies
`(9 / 7688) * α / t² ≤ quadraticObj (α • A) c (x t) - quadraticObj (α • A) c xStar` for all
`1 ≤ t ≤ T`. -/
theorem lower_bound_quadratic_on_any_ellipsoid {d : ℕ} (hd : 2 ≤ d)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) {α : ℝ} (hα : 0 < α) :
    let E_set : Set (EuclideanSpace ℝ (Fin d)) := Matrix.weightedClosedBall A 0 1
    ∃ c xStar : EuclideanSpace ℝ (Fin d),
      xStar ∈ E_set ∧
      IsMinOn (quadraticObj (α • A) c) E_set xStar ∧
      ∀ T : ℕ, ∃ x₀ ∈ E_set,
        (∃ x : ℕ → EuclideanSpace ℝ (Fin d),
          x 0 = x₀ ∧
          IsExactLineSearchFW E_set (quadraticObj (α • A) c) (quadraticGrad (α • A) c) x) ∧
        ∀ x : ℕ → EuclideanSpace ℝ (Fin d),
          x 0 = x₀ →
          IsExactLineSearchFW E_set (quadraticObj (α • A) c) (quadraticGrad (α • A) c) x →
          ∀ t : ℕ, 1 ≤ t → t ≤ T →
            (9 : ℝ) / 7688 * α / (t : ℝ) ^ 2 ≤
              quadraticObj (α • A) c (x t) - quadraticObj (α • A) c xStar := by
  intro E_set
  obtain ⟨Φ, hΦ, _, hadj, hnorm⟩ := exists_posDef_sqrt_linearEquiv hA
  have hS_sq : ∀ x : EuclideanSpace ℝ (Fin d), Φ (Φ x) = A.toEuclideanLin x := fun x ↦ by
    have hmul : CFC.sqrt A * CFC.sqrt A = A :=
      CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
    rw [hΦ, hΦ, ← Matrix.mul_toEuclideanLin_apply, hmul]
  let i₀ : Fin d := ⟨0, by omega⟩
  let pTilde : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₀ 1
  have hpTilde : ‖pTilde‖ = 1 := by simp [pTilde]
  let c : EuclideanSpace ℝ (Fin d) := -α • Φ pTilde
  let xStar : EuclideanSpace ℝ (Fin d) := Φ.symm pTilde
  have hpre : Φ ⁻¹' Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 = E_set := by
    dsimp only [E_set]
    rw [← ellipsoidSet_eq_weightedClosedBall hA]
    ext z
    simp only [mem_preimage, mem_closedBall_zero_iff, mem_ofPred_eq, hnorm z]
    exact ⟨fun h ↦ by nlinarith [norm_nonneg (Φ z)],
      fun h ↦ le_of_pow_le_pow_left₀ two_ne_zero zero_le_one (by rwa [one_pow])⟩
  have hobj_eq : ∀ z : EuclideanSpace ℝ (Fin d),
      quadraticObj (α • A) c z = (α / 2) * ballTargetObj pTilde (Φ z) - α / 2 := fun z ↦ by
    have hA_smul : (α • A).toEuclideanLin z = α • A.toEuclideanLin z := by
      simp [Matrix.toEuclideanLin]
    have hc_inner : ⟪c, z⟫_ℝ = -α * ⟪pTilde, Φ z⟫_ℝ := by
      dsimp only [c]
      rw [real_inner_smul_left, hadj pTilde z]
    have hcomm : ⟪Φ z, pTilde⟫_ℝ = ⟪pTilde, Φ z⟫_ℝ := real_inner_comm pTilde (Φ z)
    rw [quadraticObj_def, hA_smul, real_inner_smul_right, hnorm z, hc_inner, ballTargetObj_def,
      norm_sub_sq_real, hpTilde, hcomm]
    ring
  have hxStar_val : quadraticObj (α • A) c xStar = -α / 2 := by
    rw [hobj_eq xStar, Φ.apply_symm_apply, ballTargetObj_self]
    ring
  have hgrad_eq : ∀ z : EuclideanSpace ℝ (Fin d),
      quadraticGrad (α • A) c z =
        Φ.toLinearMap ((α / 2) • ballTargetGrad pTilde (Φ z)) := fun z ↦ by
    have hA_smul : (α • A).toEuclideanLin z = α • A.toEuclideanLin z := by
      simp [Matrix.toEuclideanLin]
    rw [quadraticGrad_def, hA_smul, ← hS_sq z, ballTargetGrad_def]
    dsimp only [c]
    rw [smul_smul, div_mul_cancel₀ α two_ne_zero, map_smul, map_sub]
    simp only [LinearEquiv.coe_coe]
    module
  have hxStar_mem : xStar ∈ E_set := by
    rw [← hpre, mem_preimage, Φ.apply_symm_apply]
    exact mem_closedBall_of_norm_eq_one hpTilde
  have hxStar_min : IsMinOn (quadraticObj (α • A) c) E_set xStar := by
    refine isMinOn_iff.2 fun z _ ↦ ?_
    rw [hxStar_val, hobj_eq z]
    have hnn : 0 ≤ (α / 2) * ballTargetObj pTilde (Φ z) :=
      mul_nonneg (half_pos hα).le (ballTargetObj_nonneg _ _)
    linarith
  have hexact_equiv : ∀ x : ℕ → EuclideanSpace ℝ (Fin d),
      IsExactLineSearchFW E_set (quadraticObj (α • A) c) (quadraticGrad (α • A) c) x ↔
        IsExactLineSearchFW (Metric.closedBall 0 1) (ballTargetObj pTilde)
          (ballTargetGrad pTilde) (fun t ↦ Φ (x t)) := fun x ↦ by
    let f₂ : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun u ↦ (α / 2) * ballTargetObj pTilde u + (-α / 2)
    let g₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun u ↦ (α / 2) • ballTargetGrad pTilde u
    have hf_fun : quadraticObj (α • A) c = fun z ↦ f₂ (Φ z) :=
      funext fun z ↦ by dsimp only [f₂]; linarith [hobj_eq z]
    have hg_fun : quadraticGrad (α • A) c = fun z ↦ Φ.toLinearMap (g₂ (Φ z)) :=
      funext hgrad_eq
    have hadj_lin : ∀ z u : EuclideanSpace ℝ (Fin d),
        ⟪Φ z, u⟫_ℝ = ⟪z, Φ.toLinearMap u⟫_ℝ := hadj
    rw [← hpre, hf_fun, hg_fun, isExactLineSearchFW_preimage_iff hadj_lin]
    exact isExactLineSearchFW_const_mul_add_iff (half_pos hα) (-α / 2)
  refine ⟨c, xStar, hxStar_mem, hxStar_min, fun T ↦ ?_⟩
  obtain ⟨u₀, hu₀_mem, _, _, ⟨uTraj, hu0, hu_exact, _⟩, hu_lb⟩ :=
    exists_start_unitBall_lower_bound hd hpTilde T
  let x₀ : EuclideanSpace ℝ (Fin d) := Φ.symm u₀
  have hx₀_mem : x₀ ∈ E_set := by
    rw [← hpre, mem_preimage]
    simpa [x₀] using hu₀_mem
  refine ⟨x₀, hx₀_mem, ?_, ?_⟩
  · let xTraj : ℕ → EuclideanSpace ℝ (Fin d) := fun t ↦ Φ.symm (uTraj t)
    have hx0 : xTraj 0 = x₀ := by simp [xTraj, x₀, hu0]
    have hΦ_traj : (fun t ↦ Φ (xTraj t)) = uTraj :=
      funext fun t ↦ Φ.apply_symm_apply (uTraj t)
    have hexact_x :
        IsExactLineSearchFW E_set (quadraticObj (α • A) c) (quadraticGrad (α • A) c) xTraj := by
      rw [hexact_equiv, hΦ_traj]
      exact hu_exact
    exact ⟨xTraj, hx0, hexact_x⟩
  · intro x hx0 hexact_x t ht1 htT
    have hu_init : Φ (x 0) = u₀ := by
      rw [hx0]
      exact Φ.apply_symm_apply u₀
    have hu_ex : IsExactLineSearchFW (Metric.closedBall 0 1) (ballTargetObj pTilde)
        (ballTargetGrad pTilde) (fun k ↦ Φ (x k)) :=
      (hexact_equiv x).1 hexact_x
    have hgap_u := (hu_lb (fun k ↦ Φ (x k)) hu_init (Or.inl hu_ex)).2.1 t ht1 htT
    rw [ballTargetObj_self, sub_zero] at hgap_u
    have hgap_x :
        quadraticObj (α • A) c (x t) - quadraticObj (α • A) c xStar =
          (α / 2) * ballTargetObj pTilde (Φ (x t)) := by
      rw [hobj_eq (x t), hxStar_val]
      ring
    rw [hgap_x]
    have hmul := mul_le_mul_of_nonneg_left hgap_u (half_pos hα).le
    have hconst_eq :
        (α / 2) * ((9 : ℝ) / 3844 / (t : ℝ) ^ 2) =
          (9 : ℝ) / 7688 * α / (t : ℝ) ^ 2 := by ring
    linarith

private lemma posDef_anisotropicDiag (d : ℕ) :
    (Matrix.diagonal (fun i : Fin d ↦ if i.val = 0 then (1 : ℝ) else 2)).PosDef :=
  Matrix.posDef_diagonal_iff.2 fun i ↦ by split_ifs <;> norm_num

/-- **Lower bound for strongly convex quadratic minimization on centered ellipsoids.**
There exists an absolute constant `C > 0` (`C = 9 / 3844`) such that for every dimension `2 ≤ d`
and horizon `T : ℕ`, there exist a compact convex ellipsoid
`E_set ⊆ EuclideanSpace ℝ (Fin d)` (`Convex.IsEllipsoid E_set`), a strongly convex and smooth
quadratic objective `(f, g)` minimized on `E_set` at `xStar ∈ E_set`, and a starting point
`x₀ ∈ E_set` such that an exact line-search Frank-Wolfe trajectory from `x₀` exists and every
exact line-search trajectory from `x₀` satisfies `C / t² ≤ f (x t) - f xStar` for all
`1 ≤ t ≤ T`. -/
theorem exists_ellipsoid_quadratic_lower_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ (d : ℕ), 2 ≤ d → ∀ (T : ℕ),
        ∃ (E_set : Set (EuclideanSpace ℝ (Fin d)))
          (f : EuclideanSpace ℝ (Fin d) → ℝ)
          (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
          (xStar x₀ : EuclideanSpace ℝ (Fin d)),
          Convex.IsEllipsoid E_set ∧
          IsCompact E_set ∧
          Convex ℝ E_set ∧
          IsStronglyConvexQuadratic f ∧
          (∃ μ : ℝ, 0 < μ ∧ StrongConvexOn Set.univ μ f) ∧
          (∃ L : ℝ, 0 < L ∧ TauCeti.HasLipschitzGrad L f g) ∧
          xStar ∈ E_set ∧
          IsMinOn f E_set xStar ∧
          x₀ ∈ E_set ∧
          (∃ x : ℕ → EuclideanSpace ℝ (Fin d), x 0 = x₀ ∧ IsExactLineSearchFW E_set f g x) ∧
          ∀ x : ℕ → EuclideanSpace ℝ (Fin d), x 0 = x₀ →
            IsExactLineSearchFW E_set f g x →
            ∀ t : ℕ, 1 ≤ t → t ≤ T →
              C / (t : ℝ) ^ 2 ≤ f (x t) - f xStar := by
  refine ⟨9 / 3844, by norm_num, fun d hd T ↦ ?_⟩
  let A : Matrix (Fin d) (Fin d) ℝ :=
    Matrix.diagonal (fun i : Fin d ↦ if i.val = 0 then (1 : ℝ) else 2)
  have hA : A.PosDef := posDef_anisotropicDiag d
  have h2A : ((2 : ℝ) • A).PosDef := hA.smul two_pos
  let E_set : Set (EuclideanSpace ℝ (Fin d)) := Matrix.weightedClosedBall A 0 1
  obtain ⟨c, xStar, hxStar_mem, hxStar_min, hT_all⟩ :=
    lower_bound_quadratic_on_any_ellipsoid hd hA two_pos
  obtain ⟨x₀, hx₀_mem, hex_traj, hlb⟩ := hT_all T
  refine ⟨E_set, quadraticObj ((2 : ℝ) • A) c, quadraticGrad ((2 : ℝ) • A) c, xStar, x₀,
    isEllipsoid_weightedClosedBall hA,
    Matrix.isCompact_weightedClosedBall_of_posDef hA 0 1,
    Matrix.convex_weightedClosedBall_of_posSemidef hA.posSemidef 0 1,
    isStronglyConvexQuadratic_quadraticObj h2A c,
    exists_strongConvexOn_quadraticObj h2A c,
    exists_hasLipschitzGrad_quadraticObj h2A c,
    hxStar_mem, hxStar_min, hx₀_mem, hex_traj, ?_⟩
  intro x hx0 hexact t ht1 htT
  have h := hlb x hx0 hexact t ht1 htT
  linarith [show (9 : ℝ) / 7688 * 2 / (t : ℝ) ^ 2 = 9 / 3844 / (t : ℝ) ^ 2 by ring]

/-- Concrete two-dimensional witness on the genuinely anisotropic ellipse
`{x : EuclideanSpace ℝ (Fin 2) | x 0 ^ 2 + 2 * x 1 ^ 2 ≤ 1}` at horizon `T = 10` certifying joint
satisfiability of the ellipsoid quadratic lower bound with `x 0 ≠ xStar` and
`0 < f (x 10) - f xStar`. -/
theorem witness_anisotropicEllipse_fin2_horizon10 :
    let E_set : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 ^ 2 + 2 * x 1 ^ 2 ≤ 1}
    Convex.IsEllipsoid E_set ∧
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (xStar : EuclideanSpace ℝ (Fin 2))
      (x : ℕ → EuclideanSpace ℝ (Fin 2)),
      IsStronglyConvexQuadratic f ∧
      xStar ∈ E_set ∧
      IsMinOn f E_set xStar ∧
      x 0 ∈ E_set ∧
      x 0 ≠ xStar ∧
      IsExactLineSearchFW E_set f g x ∧
      0 < f (x 10) - f xStar := by
  intro E_set
  let A : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.diagonal (fun i : Fin 2 ↦ if i.val = 0 then (1 : ℝ) else 2)
  have hA : A.PosDef := posDef_anisotropicDiag 2
  have h2A : ((2 : ℝ) • A).PosDef := hA.smul two_pos
  have hE_eq : E_set = Matrix.weightedClosedBall A 0 1 := by
    rw [← ellipsoidSet_eq_weightedClosedBall hA]
    ext x
    simp only [E_set, mem_ofPred_eq]
    have hinner : ⟪x, Matrix.toEuclideanLin A x⟫_ℝ = x 0 ^ 2 + 2 * x 1 ^ 2 := by
      have hdot : ⟪x, Matrix.toEuclideanLin A x⟫_ℝ = x.ofLp ⬝ᵥ A *ᵥ x.ofLp := by
        simpa only [Matrix.toEuclideanCLM_apply] using Matrix.inner_toEuclideanCLM A x x
      rw [hdot, dotProduct, Fin.sum_univ_two]
      simp [A, Matrix.mulVec_diagonal]
      ring
    rw [hinner]
  refine ⟨hE_eq ▸ isEllipsoid_weightedClosedBall hA, ?_⟩
  obtain ⟨c, xStar, hxStar_mem, hxStar_min, hT_all⟩ :=
    lower_bound_quadratic_on_any_ellipsoid (le_rfl : 2 ≤ 2) hA two_pos
  obtain ⟨x₀, hx₀_mem, ⟨x, hx0, hexact⟩, hlb⟩ := hT_all 10
  have h10 := hlb x hx0 hexact 10 (by decide) le_rfl
  have hpos10 : 0 < quadraticObj ((2 : ℝ) • A) c (x 10) - quadraticObj ((2 : ℝ) • A) c xStar := by
    have hpos_lhs : 0 < (9 : ℝ) / 7688 * 2 / (10 : ℝ) ^ 2 := by norm_num
    exact hpos_lhs.trans_le h10
  have hx0_ne : x 0 ≠ xStar := by
    intro h_eq
    have hmon := hexact.antitone (Nat.zero_le 10)
    dsimp only [Function.comp_def] at hmon
    rw [h_eq] at hmon
    linarith
  rw [← hE_eq] at hxStar_mem hxStar_min hx₀_mem hexact
  exact ⟨quadraticObj ((2 : ℝ) • A) c, quadraticGrad ((2 : ℝ) • A) c, xStar, x,
    isStronglyConvexQuadratic_quadraticObj h2A c, hxStar_mem, hxStar_min, hx0 ▸ hx₀_mem, hx0_ne,
    hexact, hpos10⟩

end EllipsoidLowerBounds

end Papers.arxiv_2602_04378

end

end
