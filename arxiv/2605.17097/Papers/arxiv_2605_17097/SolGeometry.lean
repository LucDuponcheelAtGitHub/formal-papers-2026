module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Belli, Rafael López, "Gauss
   curvature solitons on invariant surfaces in the homogeneous space Sol", arXiv:2605.17097,
   https://arxiv.org/abs/2605.17097. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Geometry.Manifold.Riemannian.Sol.Curvature
public import TauCeti.Geometry.Manifold.Riemannian.Sol.Isotropy
public import TauCeti.Geometry.Manifold.Riemannian.Killing.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Sectional.Basic
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-!
# Geometry of `Sol`, Killing Fields, and Parametrized Surfaces

This module builds the Section 2 foundation for the study of Gauss curvature flow solitons on
invariant surfaces in Thurston's solvable Lie group `TauCeti.Sol` (`Sol₃`):

* The left-invariant orthonormal frame `{E₁, E₂, E₃}` (`E₁ = e^{-z} ∂ₓ`, `E₂ = e^z ∂ᵧ`,
  `E₃ = ∂_z`), its Levi-Civita connection formulas (Eq. (3)), and its sectional
  curvatures (`K₁₂ = 1`, `K₁₃ = K₂₃ = -1`, and `K̄(Π) = -n₁² - n₂² + n₃²`).
* The three one-parameter left-translation isometry groups `flowF₁`, `flowF₂`, `flowF₃` and their
  infinitesimal generator Killing vector fields `F₁`, `F₂`, `F₃` (Eq. (4)), together with
  the axis-swap symmetry `Sol.axisSwap` intertwining `F₁`- and `F₂`-invariance.
* Definition 2.1 of invariant surfaces and the standard parametrizations `psiF1`, `psiF2`, `psiF3`.
* First and second fundamental forms, oriented unit normal `unitNormal`, covariant differentiation
  along curves, extrinsic Gauss curvature `extrinsicGaussCurvature`, ambient sectional curvature
  `ambientSectionalCurvature`, and intrinsic Gauss curvature `intrinsicGaussCurvature` via the
  Gauss equation.
-/

public section

noncomputable section

open Bundle Manifold CovariantDerivative VectorField Real Set
open scoped ContDiff Manifold

namespace Papers.arxiv_2605_17097

open TauCeti

/-- The coordinate model space `ℝ × ℝ × ℝ` of `TauCeti.Sol`. -/
abbrev SolCoord : Type := ℝ × ℝ × ℝ

local notation "P" => SolCoord
local notation "J" => 𝓘(ℝ, SolCoord)
local notation "∇" => leviCivitaConnection J Sol

/-! ### Left-invariant orthonormal frame `{E₁, E₂, E₃}` -/

/-- The first left-invariant orthonormal frame field `E₁ = e^{-z} ∂ₓ` on `Sol`. -/
def E₁ (p : Sol) : TangentSpace J p :=
  Sol.constantField (exp (-p.z), 0, 0) p

/-- The second left-invariant orthonormal frame field `E₂ = e^z ∂ᵧ` on `Sol`. -/
def E₂ (p : Sol) : TangentSpace J p :=
  Sol.constantField (0, exp p.z, 0) p

/-- The third left-invariant orthonormal frame field `E₃ = ∂_z` on `Sol`. -/
def E₃ (p : Sol) : TangentSpace J p :=
  Sol.constantField (0, 0, 1) p

@[simp] theorem tangentSpaceCastModel_E₁ (p : Sol) :
    tangentSpaceCastModel J p (E₁ p) = (exp (-p.z), 0, 0) := by
  simp [E₁]

@[simp] theorem tangentSpaceCastModel_E₂ (p : Sol) :
    tangentSpaceCastModel J p (E₂ p) = (0, exp p.z, 0) := by
  simp [E₂]

@[simp] theorem tangentSpaceCastModel_E₃ (p : Sol) :
    tangentSpaceCastModel J p (E₃ p) = (0, 0, 1) := by
  simp [E₃]

/-- Reading a tangent vector at `p ∈ Sol` in the left-invariant orthonormal frame `{E₁, E₂, E₃}`:
`(v₁, v₂, v₃) ↦ (e^z v₁, e^{-z} v₂, v₃)`. -/
def toFrameCoords (p : Sol) (v : TangentSpace J p) : P :=
  let c := tangentSpaceCastModel J p v
  (exp p.z * c.1, exp (-p.z) * c.2.1, c.2.2)

/-- Reconstructing a tangent vector at `p ∈ Sol` from its `{E₁, E₂, E₃}` frame coordinates. -/
def ofFrameCoords (p : Sol) (a : P) : TangentSpace J p :=
  Sol.constantField (exp (-p.z) * a.1, exp p.z * a.2.1, a.2.2) p

@[simp] theorem toFrameCoords_apply (p : Sol) (v : TangentSpace J p) :
    toFrameCoords p v =
      (exp p.z * (tangentSpaceCastModel J p v).1,
        exp (-p.z) * (tangentSpaceCastModel J p v).2.1,
        (tangentSpaceCastModel J p v).2.2) := by
  rfl

@[simp] theorem tangentSpaceCastModel_ofFrameCoords (p : Sol) (a : P) :
    tangentSpaceCastModel J p (ofFrameCoords p a) =
      (exp (-p.z) * a.1, exp p.z * a.2.1, a.2.2) := by
  simp [ofFrameCoords]

theorem toFrameCoords_ofFrameCoords (p : Sol) (a : P) :
    toFrameCoords p (ofFrameCoords p a) = a := by
  ext <;> simp [toFrameCoords, ← mul_assoc, ← exp_add]

theorem ofFrameCoords_toFrameCoords (p : Sol) (v : TangentSpace J p) :
    ofFrameCoords p (toFrameCoords p v) = v := by
  apply (tangentSpaceCastModel J p).injective
  ext <;> simp [toFrameCoords, ← mul_assoc, ← exp_add]

theorem ofFrameCoords_eq_comb (p : Sol) (a : P) :
    ofFrameCoords p a = a.1 • E₁ p + a.2.1 • E₂ p + a.2.2 • E₃ p := by
  apply (tangentSpaceCastModel J p).injective
  simp [E₁, E₂, E₃, mul_comm]

/-- Inner product of tangent vectors in `Sol` expressed in `{E₁, E₂, E₃}` frame coordinates. -/
theorem inner_eq_frameCoords (p : Sol) (v w : TangentSpace J p) :
    inner ℝ v w =
      (toFrameCoords p v).1 * (toFrameCoords p w).1 +
        (toFrameCoords p v).2.1 * (toFrameCoords p w).2.1 +
        (toFrameCoords p v).2.2 * (toFrameCoords p w).2.2 := by
  rw [Sol.inner_def]
  simp only [toFrameCoords_apply]
  have h1 : exp (2 * p.z) = exp p.z * exp p.z := by rw [← exp_add]; congr 1; ring
  have h2 : exp (-2 * p.z) = exp (-p.z) * exp (-p.z) := by rw [← exp_add]; congr 1; ring
  rw [h1, h2]
  ring

theorem inner_ofFrameCoords (p : Sol) (a b : P) :
    inner ℝ (ofFrameCoords p a) (ofFrameCoords p b) =
      a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2 := by
  rw [inner_eq_frameCoords, toFrameCoords_ofFrameCoords, toFrameCoords_ofFrameCoords]

private theorem inner_E₁_E₁ (p : Sol) : inner ℝ (E₁ p) (E₁ p) = 1 := by
  rw [inner_eq_frameCoords]; simp [← exp_add]

private theorem inner_E₂_E₂ (p : Sol) : inner ℝ (E₂ p) (E₂ p) = 1 := by
  rw [inner_eq_frameCoords]; simp [← exp_add]

private theorem inner_E₃_E₃ (p : Sol) : inner ℝ (E₃ p) (E₃ p) = 1 := by
  rw [inner_eq_frameCoords]; simp

private theorem inner_E₁_E₂ (p : Sol) : inner ℝ (E₁ p) (E₂ p) = 0 := by
  rw [inner_eq_frameCoords]; simp

private theorem inner_E₂_E₁ (p : Sol) : inner ℝ (E₂ p) (E₁ p) = 0 := by
  rw [real_inner_comm, inner_E₁_E₂]

private theorem inner_E₁_E₃ (p : Sol) : inner ℝ (E₁ p) (E₃ p) = 0 := by
  rw [inner_eq_frameCoords]; simp

private theorem inner_E₃_E₁ (p : Sol) : inner ℝ (E₃ p) (E₁ p) = 0 := by
  rw [real_inner_comm, inner_E₁_E₃]

private theorem inner_E₂_E₃ (p : Sol) : inner ℝ (E₂ p) (E₃ p) = 0 := by
  rw [inner_eq_frameCoords]; simp

private theorem inner_E₃_E₂ (p : Sol) : inner ℝ (E₃ p) (E₂ p) = 0 := by
  rw [real_inner_comm, inner_E₂_E₃]

theorem inner_E₁_right (p : Sol) (v : TangentSpace J p) :
    inner ℝ v (E₁ p) = (toFrameCoords p v).1 := by
  rw [inner_eq_frameCoords]; simp [← exp_add]

theorem inner_E₂_right (p : Sol) (v : TangentSpace J p) :
    inner ℝ v (E₂ p) = (toFrameCoords p v).2.1 := by
  rw [inner_eq_frameCoords]; simp [← exp_add]

theorem inner_E₃_right (p : Sol) (v : TangentSpace J p) :
    inner ℝ v (E₃ p) = (toFrameCoords p v).2.2 := by
  rw [inner_eq_frameCoords]; simp

/-- `{E₁, E₂, E₃}` is an orthonormal frame at every point `p ∈ Sol`. -/
theorem orthonormal_frameE (p : Sol) : Orthonormal ℝ ![E₁ p, E₂ p, E₃ p] := by
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Fin.reduceEq, ↓reduceIte, inner_E₁_E₁, inner_E₂_E₂,
      inner_E₃_E₃, inner_E₁_E₂, inner_E₂_E₁, inner_E₁_E₃, inner_E₃_E₁, inner_E₂_E₃,
      inner_E₃_E₂]

/-! ### Levi-Civita connection of `{E₁, E₂, E₃}` (Eq. (3)) -/

private theorem E₁_eq_smul :
    E₁ = (fun q : Sol ↦ exp ((-1) * q.z)) • Sol.constantField (1, 0, 0) := by
  funext q
  apply (tangentSpaceCastModel J q).injective
  simp [E₁]

private theorem E₂_eq_smul :
    E₂ = (fun q : Sol ↦ exp (1 * q.z)) • Sol.constantField (0, 1, 0) := by
  funext q
  apply (tangentSpaceCastModel J q).injective
  simp [E₂]

private theorem E₃_eq_const : E₃ = Sol.constantField (0, 0, 1) := rfl

private theorem leviCivita_smul_const (c : ℝ) (v u : P) (p : Sol) :
    tangentSpaceCastModel J p
      (∇ ((fun q : Sol ↦ exp (c * q.z)) • Sol.constantField v) p (Sol.constantField u p)) =
      (exp (c * p.z) * c * u.2.2) • v +
        exp (c * p.z) • (u.2.2 * v.1 + v.2.2 * u.1,
          -(u.2.2 * v.2.1 + v.2.2 * u.2.1),
          -exp (2 * p.z) * u.1 * v.1 + exp (-2 * p.z) * u.2.1 * v.2.1) := by
  have hdiff : MDifferentiableAt J 𝓘(ℝ) (fun q : Sol ↦ exp (c * q.z)) p :=
    Sol.mdifferentiableAt_exp_height c p
  rw [∇.isCovariantDerivativeOnUniv.leibniz (Sol.mdifferentiableAt_constantField v p) hdiff]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, map_add, map_smul]
  rw [Sol.mvfderiv_exp_height c p u, Sol.constantField_apply]
  have hv : tangentSpaceCastModel J p (Sol.constantField v p) = v := by simp
  rw [hv, Sol.leviCivitaConnection_const_apply, add_comm]

/-- `∇_{E₁} E₁ = -E₃`. -/
@[simp] theorem leviCivita_E₁_E₁ (p : Sol) : ∇ E₁ p (E₁ p) = -E₃ p := by
  apply (tangentSpaceCastModel J p).injective
  have harg : E₁ p = Sol.constantField (exp (-p.z), 0, 0) p := rfl
  rw [E₁_eq_smul, ← E₁_eq_smul, harg]
  rw [E₁_eq_smul, leviCivita_smul_const]
  have hexp : exp (-p.z) * (exp (2 * p.z) * exp (-p.z)) = 1 := by
    rw [← exp_add, ← exp_add]; simp [show -p.z + (2 * p.z + -p.z) = 0 by ring]
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, map_neg, tangentSpaceCastModel_E₃,
    Prod.neg_mk, neg_zero]
  ext <;> simp [hexp]

/-- `∇_{E₁} E₂ = 0`. -/
@[simp] theorem leviCivita_E₁_E₂ (p : Sol) : ∇ E₂ p (E₁ p) = 0 := by
  apply (tangentSpaceCastModel J p).injective
  have harg : E₁ p = Sol.constantField (exp (-p.z), 0, 0) p := rfl
  rw [E₂_eq_smul, harg, leviCivita_smul_const]
  simp

/-- `∇_{E₁} E₃ = E₁`. -/
@[simp] theorem leviCivita_E₁_E₃ (p : Sol) : ∇ E₃ p (E₁ p) = E₁ p := by
  apply (tangentSpaceCastModel J p).injective
  rw [E₃_eq_const, E₁, Sol.constantField_apply, Sol.leviCivitaConnection_const_apply]
  simp

/-- `∇_{E₂} E₁ = 0`. -/
@[simp] theorem leviCivita_E₂_E₁ (p : Sol) : ∇ E₁ p (E₂ p) = 0 := by
  apply (tangentSpaceCastModel J p).injective
  have harg : E₂ p = Sol.constantField (0, exp p.z, 0) p := rfl
  rw [E₁_eq_smul, harg, leviCivita_smul_const]
  simp

/-- `∇_{E₂} E₂ = E₃`. -/
@[simp] theorem leviCivita_E₂_E₂ (p : Sol) : ∇ E₂ p (E₂ p) = E₃ p := by
  apply (tangentSpaceCastModel J p).injective
  have harg : E₂ p = Sol.constantField (0, exp p.z, 0) p := rfl
  rw [E₂_eq_smul, ← E₂_eq_smul, harg]
  rw [E₂_eq_smul, leviCivita_smul_const]
  have hexp : exp p.z * (exp (-(2 * p.z)) * exp p.z) = 1 := by
    rw [← exp_add, ← exp_add]
    have h0 : p.z + (-(2 * p.z) + p.z) = 0 := by ring
    rw [h0, exp_zero]
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, tangentSpaceCastModel_E₃]
  ext <;> simp [hexp]

/-- `∇_{E₂} E₃ = -E₂`. -/
@[simp] theorem leviCivita_E₂_E₃ (p : Sol) : ∇ E₃ p (E₂ p) = -E₂ p := by
  apply (tangentSpaceCastModel J p).injective
  rw [E₃_eq_const, E₂, Sol.constantField_apply, Sol.leviCivitaConnection_const_apply]
  simp

/-- `∇_{E₃} E₁ = 0`. -/
@[simp] theorem leviCivita_E₃_E₁ (p : Sol) : ∇ E₁ p (E₃ p) = 0 := by
  apply (tangentSpaceCastModel J p).injective
  have harg : E₃ p = Sol.constantField (0, 0, 1) p := rfl
  rw [E₁_eq_smul, harg, leviCivita_smul_const]
  simp

/-- `∇_{E₃} E₂ = 0`. -/
@[simp] theorem leviCivita_E₃_E₂ (p : Sol) : ∇ E₂ p (E₃ p) = 0 := by
  apply (tangentSpaceCastModel J p).injective
  have harg : E₃ p = Sol.constantField (0, 0, 1) p := rfl
  rw [E₂_eq_smul, harg, leviCivita_smul_const]
  simp

/-- `∇_{E₃} E₃ = 0`. -/
@[simp] theorem leviCivita_E₃_E₃ (p : Sol) : ∇ E₃ p (E₃ p) = 0 := by
  apply (tangentSpaceCastModel J p).injective
  rw [E₃_eq_const, Sol.constantField_apply, Sol.leviCivitaConnection_const_apply]
  simp

/-! ### Ambient sectional curvature of `Sol` -/

/-- Exact formula for `⟨R(u, v) v, u⟩` in `{E₁, E₂, E₃}` frame coordinates:
if `a = toFrameCoords p u` and `b = toFrameCoords p v`, then
`⟨R(u, v) v, u⟩ = (a₁ b₂ - a₂ b₁)² - (a₁ b₃ - a₃ b₁)² - (a₂ b₃ - a₃ b₂)²`. -/
theorem inner_curvatureTensor_eq_frameCoords (p : Sol) (u v : TangentSpace J p) :
    inner ℝ (∇.curvatureTensor p u v v) u =
      ((toFrameCoords p u).1 * (toFrameCoords p v).2.1 -
          (toFrameCoords p u).2.1 * (toFrameCoords p v).1) ^ 2 -
        ((toFrameCoords p u).1 * (toFrameCoords p v).2.2 -
          (toFrameCoords p u).2.2 * (toFrameCoords p v).1) ^ 2 -
        ((toFrameCoords p u).2.1 * (toFrameCoords p v).2.2 -
          (toFrameCoords p u).2.2 * (toFrameCoords p v).2.1) ^ 2 := by
  rw [Sol.inner_def, Sol.curvatureTensor_eq]
  simp only [toFrameCoords_apply]
  have hpos : exp (2 * p.z) = exp p.z * exp p.z := by rw [← exp_add]; congr 1; ring
  have hneg : exp (-2 * p.z) = exp (-p.z) * exp (-p.z) := by rw [← exp_add]; congr 1; ring
  have hcancel : exp p.z * exp (-p.z) = 1 := by rw [← exp_add]; simp
  rw [hpos, hneg]
  set e₁ := exp p.z
  set e₂ := exp (-p.z)
  have hsq : e₁ ^ 2 * e₂ ^ 2 = 1 := by
    calc e₁ ^ 2 * e₂ ^ 2 = (e₁ * e₂) ^ 2 := by ring
    _ = 1 := by rw [hcancel, one_pow]
  set x₁ := (tangentSpaceCastModel J p u).1
  set y₁ := (tangentSpaceCastModel J p u).2.1
  set z₁ := (tangentSpaceCastModel J p u).2.2
  set x₂ := (tangentSpaceCastModel J p v).1
  set y₂ := (tangentSpaceCastModel J p v).2.1
  set z₂ := (tangentSpaceCastModel J p v).2.2
  linear_combination (x₁ * y₂ - y₁ * x₂) ^ 2 * hsq - (x₁ * y₂ - y₁ * x₂) ^ 2 * hsq

/-- Gram determinant of two tangent vectors in `Sol` in `{E₁, E₂, E₃}` frame coordinates equals
the squared Euclidean norm of their frame cross product. -/
theorem gram_det_eq_frameCoords (p : Sol) (u v : TangentSpace J p) :
    (Matrix.gram ℝ ![u, v]).det =
      ((toFrameCoords p u).2.1 * (toFrameCoords p v).2.2 -
          (toFrameCoords p u).2.2 * (toFrameCoords p v).2.1) ^ 2 +
        ((toFrameCoords p u).2.2 * (toFrameCoords p v).1 -
          (toFrameCoords p u).1 * (toFrameCoords p v).2.2) ^ 2 +
        ((toFrameCoords p u).1 * (toFrameCoords p v).2.1 -
          (toFrameCoords p u).2.1 * (toFrameCoords p v).1) ^ 2 := by
  rw [Matrix.real_det_gram_fin_two, inner_eq_frameCoords, inner_eq_frameCoords,
    inner_eq_frameCoords]
  ring

/-- The sectional curvature of the `(E₁, E₂)` plane is `K₁₂ = 1`. -/
theorem sectionalCurvature_E₁_E₂ (p : Sol) :
    ∇.sectionalCurvature (isMetricCompatible_leviCivitaConnection (I := J) (M := Sol))
      p (E₁ p) (E₂ p) = 1 := by
  rw [sectionalCurvature_apply, inner_curvatureTensor_eq_frameCoords, gram_det_eq_frameCoords]
  simp [toFrameCoords_apply, ← exp_add]

/-- The sectional curvature of the `(E₁, E₃)` plane is `K₁₃ = -1`. -/
theorem sectionalCurvature_E₁_E₃ (p : Sol) :
    ∇.sectionalCurvature (isMetricCompatible_leviCivitaConnection (I := J) (M := Sol))
      p (E₁ p) (E₃ p) = -1 := by
  rw [sectionalCurvature_apply, inner_curvatureTensor_eq_frameCoords, gram_det_eq_frameCoords]
  simp [toFrameCoords_apply, ← exp_add]

/-- The sectional curvature of the `(E₂, E₃)` plane is `K₂₃ = -1`. -/
theorem sectionalCurvature_E₂_E₃ (p : Sol) :
    ∇.sectionalCurvature (isMetricCompatible_leviCivitaConnection (I := J) (M := Sol))
      p (E₂ p) (E₃ p) = -1 := by
  rw [sectionalCurvature_apply, inner_curvatureTensor_eq_frameCoords, gram_det_eq_frameCoords]
  simp [toFrameCoords_apply, ← exp_add]

/-- Frame cross product of two triples in `ℝ³`. -/
def frameCross (a b : P) : P :=
  (a.2.1 * b.2.2 - a.2.2 * b.2.1,
    a.2.2 * b.1 - a.1 * b.2.2,
    a.1 * b.2.1 - a.2.1 * b.1)

@[simp] theorem frameCross_apply (a b : P) :
    frameCross a b =
      (a.2.1 * b.2.2 - a.2.2 * b.2.1,
        a.2.2 * b.1 - a.1 * b.2.2,
        a.1 * b.2.1 - a.2.1 * b.1) := by
  rfl

/-- Ambient sectional curvature of the plane spanned by two tangent vectors `u, v` at `p ∈ Sol`,
expressed in terms of a unit normal `N = n₁ E₁ + n₂ E₂ + n₃ E₃`:
`K̄(span{u, v}) = K₂₃ n₁² + K₁₃ n₂² + K₁₂ n₃² = -n₁² - n₂² + n₃²`. -/
theorem sectionalCurvature_eq_of_unitNormal (p : Sol) (u v N : TangentSpace J p)
    (hdet : (Matrix.gram ℝ ![u, v]).det ≠ 0)
    (hNu : inner ℝ N u = 0) (hNv : inner ℝ N v = 0) (hN : inner ℝ N N = 1) :
    ∇.sectionalCurvature (isMetricCompatible_leviCivitaConnection (I := J) (M := Sol)) p u v =
      -(inner ℝ N (E₁ p)) ^ 2 - (inner ℝ N (E₂ p)) ^ 2 + (inner ℝ N (E₃ p)) ^ 2 := by
  rw [sectionalCurvature_apply, inner_curvatureTensor_eq_frameCoords, gram_det_eq_frameCoords]
  rw [inner_E₁_right, inner_E₂_right, inner_E₃_right]
  rw [inner_eq_frameCoords] at hNu hNv hN
  rw [gram_det_eq_frameCoords] at hdet
  set a := toFrameCoords p u
  set b := toFrameCoords p v
  set n := toFrameCoords p N
  set c₁ := a.2.1 * b.2.2 - a.2.2 * b.2.1
  set c₂ := a.2.2 * b.1 - a.1 * b.2.2
  set c₃ := a.1 * b.2.1 - a.2.1 * b.1
  have h12 : c₁ * n.2.1 - c₂ * n.1 = 0 := by
    linear_combination b.2.2 * hNu - a.2.2 * hNv
  have h13 : c₁ * n.2.2 - c₃ * n.1 = 0 := by
    linear_combination -b.2.1 * hNu + a.2.1 * hNv
  have h23 : c₂ * n.2.2 - c₃ * n.2.1 = 0 := by
    linear_combination b.1 * hNu - a.1 * hNv
  have hden : c₁ ^ 2 + c₂ ^ 2 + c₃ ^ 2 ≠ 0 := hdet
  rw [div_eq_iff hden]
  have hnorm : n.1 ^ 2 + n.2.1 ^ 2 + n.2.2 ^ 2 = 1 := by
    linear_combination hN
  have hc1 : c₁ ^ 2 = (c₁ ^ 2 + c₂ ^ 2 + c₃ ^ 2) * n.1 ^ 2 := by
    linear_combination -(c₁ ^ 2 * hnorm) + (c₁ * n.2.1 + c₂ * n.1) * h12 +
      (c₁ * n.2.2 + c₃ * n.1) * h13
  have hc2 : c₂ ^ 2 = (c₁ ^ 2 + c₂ ^ 2 + c₃ ^ 2) * n.2.1 ^ 2 := by
    linear_combination -(c₂ ^ 2 * hnorm) - (c₁ * n.2.1 + c₂ * n.1) * h12 +
      (c₂ * n.2.2 + c₃ * n.2.1) * h23
  have hc3 : c₃ ^ 2 = (c₁ ^ 2 + c₂ ^ 2 + c₃ ^ 2) * n.2.2 ^ 2 := by
    linear_combination -(c₃ ^ 2 * hnorm) - (c₁ * n.2.2 + c₃ * n.1) * h13 -
      (c₂ * n.2.2 + c₃ * n.2.1) * h23
  have hsq : (a.1 * b.2.2 - a.2.2 * b.1) ^ 2 = c₂ ^ 2 := by ring
  rw [hsq]
  change c₃ ^ 2 - c₂ ^ 2 - c₁ ^ 2 = (-n.1 ^ 2 - n.2.1 ^ 2 + n.2.2 ^ 2) * (c₁ ^ 2 + c₂ ^ 2 + c₃ ^ 2)
  linear_combination hc3 - hc2 - hc1

/-! ### Killing vector fields `{F₁, F₂, F₃}` and one-parameter isometry groups -/

/-- One-parameter group of left translations along `x`: `Φ₁(t)(x, y, z) = (t + x, y, z)`. -/
def flowF₁ (t : ℝ) : Isom J Sol := Sol.toIsom (Sol.mk t 0 0)

/-- One-parameter group of left translations along `y`: `Φ₂(t)(x, y, z) = (x, t + y, z)`. -/
def flowF₂ (t : ℝ) : Isom J Sol := Sol.toIsom (Sol.mk 0 t 0)

/-- One-parameter group of scaling left translations along `z`:
`Φ₃(t)(x, y, z) = (e^{-t} x, e^t y, t + z)`. -/
def flowF₃ (t : ℝ) : Isom J Sol := Sol.toIsom (Sol.mk 0 0 t)

@[simp] theorem flowF₁_apply (t : ℝ) (p : Sol) :
    flowF₁ t p = Sol.mk (p.x + t) p.y p.z := by
  ext <;> simp [flowF₁]

@[simp] theorem flowF₂_apply (t : ℝ) (p : Sol) :
    flowF₂ t p = Sol.mk p.x (p.y + t) p.z := by
  ext <;> simp [flowF₂]

@[simp] theorem flowF₃_apply (t : ℝ) (p : Sol) :
    flowF₃ t p = Sol.mk (exp (-t) * p.x) (exp t * p.y) (t + p.z) := by
  ext <;> simp [flowF₃]

@[simp] theorem flowF₁_zero : flowF₁ 0 = 1 := by
  apply RiemannianIsometry.ext; intro p; ext <;> simp

@[simp] theorem flowF₂_zero : flowF₂ 0 = 1 := by
  apply RiemannianIsometry.ext; intro p; ext <;> simp

@[simp] theorem flowF₃_zero : flowF₃ 0 = 1 := by
  apply RiemannianIsometry.ext; intro p; ext <;> simp

/-- One-parameter group law `Φ₁(s + t) = Φ₁(s) ∘ Φ₁(t)`. -/
theorem flowF₁_add (s t : ℝ) : flowF₁ (s + t) = flowF₁ s * flowF₁ t := by
  apply RiemannianIsometry.ext; intro p
  ext <;> simp only [flowF₁_apply, RiemannianIsometry.mul_apply, Sol.x_mk, Sol.y_mk, Sol.z_mk]
  ring

/-- One-parameter group law `Φ₂(s + t) = Φ₂(s) ∘ Φ₂(t)`. -/
theorem flowF₂_add (s t : ℝ) : flowF₂ (s + t) = flowF₂ s * flowF₂ t := by
  apply RiemannianIsometry.ext; intro p
  ext <;> simp only [flowF₂_apply, RiemannianIsometry.mul_apply, Sol.x_mk, Sol.y_mk, Sol.z_mk]
  ring

/-- One-parameter group law `Φ₃(s + t) = Φ₃(s) ∘ Φ₃(t)`. -/
theorem flowF₃_add (s t : ℝ) : flowF₃ (s + t) = flowF₃ s * flowF₃ t := by
  apply RiemannianIsometry.ext; intro p
  ext
  · simp [RiemannianIsometry.mul_apply, exp_add]; ring
  · simp [RiemannianIsometry.mul_apply, exp_add]; ring
  · simp [RiemannianIsometry.mul_apply]; ring

/-- The canonical Killing vector field `F₁ = ∂ₓ = e^z E₁` of `Sol`. -/
def F₁ (p : Sol) : TangentSpace J p := Sol.constantField (1, 0, 0) p

/-- The canonical Killing vector field `F₂ = ∂ᵧ = e^{-z} E₂` of `Sol`. -/
def F₂ (p : Sol) : TangentSpace J p := Sol.constantField (0, 1, 0) p

/-- The canonical Killing vector field `F₃ = -x ∂ₓ + y ∂ᵧ + ∂_z` of `Sol`. -/
def F₃ (p : Sol) : TangentSpace J p := Sol.constantField (-p.x, p.y, 1) p

@[simp] theorem tangentSpaceCastModel_F₁ (p : Sol) :
    tangentSpaceCastModel J p (F₁ p) = (1, 0, 0) := by simp [F₁]

@[simp] theorem tangentSpaceCastModel_F₂ (p : Sol) :
    tangentSpaceCastModel J p (F₂ p) = (0, 1, 0) := by simp [F₂]

@[simp] theorem tangentSpaceCastModel_F₃ (p : Sol) :
    tangentSpaceCastModel J p (F₃ p) = (-p.x, p.y, 1) := by simp [F₃]

/-- Eq. (4): `F₁ = e^z E₁`. -/
theorem F₁_eq_frame (p : Sol) : F₁ p = exp p.z • E₁ p := by
  apply (tangentSpaceCastModel J p).injective
  simp [← exp_add]

/-- Eq. (4): `F₂ = e^{-z} E₂`. -/
theorem F₂_eq_frame (p : Sol) : F₂ p = exp (-p.z) • E₂ p := by
  apply (tangentSpaceCastModel J p).injective
  simp [← exp_add]

/-- Eq. (4): `F₃ = -x e^z E₁ + y e^{-z} E₂ + E₃`. -/
theorem F₃_eq_frame (p : Sol) :
    F₃ p = (-p.x * exp p.z) • E₁ p + (p.y * exp (-p.z)) • E₂ p + E₃ p := by
  apply (tangentSpaceCastModel J p).injective
  simp [mul_assoc, ← exp_add]

/-- `F₁` is the infinitesimal generator of `flowF₁`. -/
theorem hasDerivAt_flowF₁ (p : Sol) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ Sol.toProd (flowF₁ τ p))
      (tangentSpaceCastModel J (flowF₁ t p) (F₁ (flowF₁ t p))) t := by
  have h : (fun τ : ℝ ↦ Sol.toProd (flowF₁ τ p)) = fun τ ↦ (p.x + τ, p.y, p.z) := by
    funext τ; simp
  rw [h, tangentSpaceCastModel_F₁]
  exact ((hasDerivAt_id t).const_add p.x).prodMk
    ((hasDerivAt_const t p.y).prodMk (hasDerivAt_const t p.z))

/-- `F₂` is the infinitesimal generator of `flowF₂`. -/
theorem hasDerivAt_flowF₂ (p : Sol) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ Sol.toProd (flowF₂ τ p))
      (tangentSpaceCastModel J (flowF₂ t p) (F₂ (flowF₂ t p))) t := by
  have h : (fun τ : ℝ ↦ Sol.toProd (flowF₂ τ p)) = fun τ ↦ (p.x, p.y + τ, p.z) := by
    funext τ; simp
  rw [h, tangentSpaceCastModel_F₂]
  exact (hasDerivAt_const t p.x).prodMk
    (((hasDerivAt_id t).const_add p.y).prodMk (hasDerivAt_const t p.z))

/-- `F₃` is the infinitesimal generator of `flowF₃`. -/
theorem hasDerivAt_flowF₃ (p : Sol) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ Sol.toProd (flowF₃ τ p))
      (tangentSpaceCastModel J (flowF₃ t p) (F₃ (flowF₃ t p))) t := by
  have h : (fun τ : ℝ ↦ Sol.toProd (flowF₃ τ p)) =
      fun τ ↦ (exp (-τ) * p.x, exp τ * p.y, τ + p.z) := by
    funext τ; simp
  rw [h, tangentSpaceCastModel_F₃]
  simp only [flowF₃_apply, Sol.x_mk, Sol.y_mk]
  have hx : HasDerivAt (fun τ : ℝ ↦ exp (-τ) * p.x) (-(exp (-t) * p.x)) t := by
    simpa [mul_comm, neg_mul] using ((hasDerivAt_neg t).exp).mul_const p.x
  have hy : HasDerivAt (fun τ : ℝ ↦ exp τ * p.y) (exp t * p.y) t :=
    (hasDerivAt_exp t).mul_const p.y
  have hz : HasDerivAt (fun τ : ℝ ↦ τ + p.z) 1 t := (hasDerivAt_id t).add_const p.z
  exact hx.prodMk (hy.prodMk hz)

private theorem mdifferentiableAt_comp_toProd {f : P → ℝ} {p : Sol}
    (hf : DifferentiableAt ℝ f (Sol.toProd p)) :
    MDifferentiableAt J 𝓘(ℝ) (fun q : Sol ↦ f (Sol.toProd q)) p := by
  have hprod : MDifferentiableAt J J Sol.toProd p := by
    simpa only [Sol.coe_toProdDiffeomorph] using
      (Sol.toProdDiffeomorph.mdifferentiable (by simp)) p
  exact hf.mdifferentiableAt.comp p hprod

private theorem mvfderiv_comp_toProd {f : P → ℝ} {p : Sol}
    (hf : DifferentiableAt ℝ f (Sol.toProd p)) (u : P) :
    mvfderiv J (fun q : Sol ↦ f (Sol.toProd q)) p (Sol.constantField u p) =
      fderiv ℝ f (Sol.toProd p) u := by
  have hprod : MDifferentiableAt J J Sol.toProd p := by
    simpa only [Sol.coe_toProdDiffeomorph] using
      (Sol.toProdDiffeomorph.mdifferentiable (by simp)) p
  change mvfderiv J (f ∘ Sol.toProd) p (Sol.constantField u p) = _
  rw [mvfderiv_comp_apply p hf.mdifferentiableAt hprod, Sol.mfderiv_toProd_apply,
    Sol.constantField_apply, ContinuousLinearEquiv.apply_symm_apply, mvfderiv_eq_fderiv]
  rfl

/-- `F₁` is a Killing vector field on `Sol`. -/
theorem isKillingField_F₁ : TauCeti.Manifold.IsKillingField J F₁ := by
  rw [(isMetricCompatible_leviCivitaConnection (I := J) (M := Sol)).isKillingField_iff_inner_self
    (torsion_leviCivitaConnection_eq_zero (I := J) (M := Sol))]
  have hF1 : F₁ = Sol.constantField (1, 0, 0) := rfl
  refine ⟨Sol.contMDiff_constantField (1, 0, 0), fun p u ↦ ?_⟩
  obtain ⟨v, rfl⟩ := (tangentSpaceCastModel J p).symm.surjective u
  rw [Sol.inner_def, hF1, Sol.leviCivitaConnection_const_apply]
  simp only [ContinuousLinearEquiv.apply_symm_apply]
  ring

/-- `F₂` is a Killing vector field on `Sol`. -/
theorem isKillingField_F₂ : TauCeti.Manifold.IsKillingField J F₂ := by
  rw [(isMetricCompatible_leviCivitaConnection (I := J) (M := Sol)).isKillingField_iff_inner_self
    (torsion_leviCivitaConnection_eq_zero (I := J) (M := Sol))]
  have hF2 : F₂ = Sol.constantField (0, 1, 0) := rfl
  refine ⟨Sol.contMDiff_constantField (0, 1, 0), fun p u ↦ ?_⟩
  obtain ⟨v, rfl⟩ := (tangentSpaceCastModel J p).symm.surjective u
  rw [Sol.inner_def, hF2, Sol.leviCivitaConnection_const_apply]
  simp only [ContinuousLinearEquiv.apply_symm_apply]
  ring

/-- `F₃` is a Killing vector field on `Sol`. -/
theorem isKillingField_F₃ : TauCeti.Manifold.IsKillingField J F₃ := by
  rw [(isMetricCompatible_leviCivitaConnection (I := J) (M := Sol)).isKillingField_iff_inner_self
    (torsion_leviCivitaConnection_eq_zero (I := J) (M := Sol))]
  have hF3_eq : F₃ =
      ((fun q : Sol ↦ -(Sol.toProd q).1) • Sol.constantField (1, 0, 0) +
        (fun q : Sol ↦ (Sol.toProd q).2.1) • Sol.constantField (0, 1, 0)) +
        Sol.constantField (0, 0, 1) := by
    funext q
    apply (tangentSpaceCastModel J q).injective
    simp [F₃]
  have hsm : ContMDiff J (J).tangent ∞ (fun q : Sol ↦ (⟨q, F₃ q⟩ : TangentBundle J Sol)) := by
    rw [hF3_eq]
    have hprod : ContMDiff J J ∞ Sol.toProd := by
      simpa only [Sol.coe_toProdDiffeomorph] using Sol.toProdDiffeomorph.contMDiff
    have h1 : ContMDiff J 𝓘(ℝ) ∞ (fun q : Sol ↦ -(Sol.toProd q).1) :=
      (contDiff_fst.neg.contMDiff).comp hprod
    have h2 : ContMDiff J 𝓘(ℝ) ∞ (fun q : Sol ↦ (Sol.toProd q).2.1) :=
      ((contDiff_fst.comp contDiff_snd).contMDiff).comp hprod
    exact ((h1.smul_section (Sol.contMDiff_constantField (1, 0, 0))).add_section
      (h2.smul_section (Sol.contMDiff_constantField (0, 1, 0)))).add_section
      (Sol.contMDiff_constantField (0, 0, 1))
  refine ⟨hsm, fun p u ↦ ?_⟩
  obtain ⟨v, rfl⟩ := (tangentSpaceCastModel J p).symm.surjective u
  have hfx : DifferentiableAt ℝ (fun q : P ↦ -q.1) (Sol.toProd p) :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).differentiableAt.neg
  have hfy : DifferentiableAt ℝ (fun q : P ↦ q.2.1) (Sol.toProd p) :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).differentiableAt
  have hx := mdifferentiableAt_comp_toProd hfx
  have hy := mdifferentiableAt_comp_toProd hfy
  have hc1 := Sol.mdifferentiableAt_constantField (1, 0, 0) p
  have hc2 := Sol.mdifferentiableAt_constantField (0, 1, 0) p
  have hc3 := Sol.mdifferentiableAt_constantField (0, 0, 1) p
  have hmx : mvfderiv J (fun q : Sol ↦ -(Sol.toProd q).1) p (Sol.constantField v p) = -v.1 := by
    rw [mvfderiv_comp_toProd hfx v]
    have hf : HasFDerivAt (fun q : P ↦ -q.1)
        (-(ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))) (Sol.toProd p) :=
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.neg
    rw [hf.fderiv]; rfl
  have hmy : mvfderiv J (fun q : Sol ↦ (Sol.toProd q).2.1) p (Sol.constantField v p) = v.2.1 := by
    rw [mvfderiv_comp_toProd hfy v]
    have hf : HasFDerivAt (fun q : P ↦ q.2.1)
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) (Sol.toProd p) :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
    rw [hf.fderiv]; rfl
  have hnabla : tangentSpaceCastModel J p (∇ F₃ p ((tangentSpaceCastModel J p).symm v)) =
      (-v.1 + (-v.2.2 * p.x + v.1),
        v.2.1 + (-(v.2.2 * p.y + v.2.1)),
        exp (2 * p.z) * v.1 * p.x + exp (-2 * p.z) * v.2.1 * p.y) := by
    rw [hF3_eq,
      ∇.isCovariantDerivativeOnUniv.add
        (mdifferentiableAt_add_section (hx.smul_section hc1) (hy.smul_section hc2)) hc3,
      ∇.isCovariantDerivativeOnUniv.add (hx.smul_section hc1) (hy.smul_section hc2),
      ∇.isCovariantDerivativeOnUniv.leibniz hc1 hx,
      ∇.isCovariantDerivativeOnUniv.leibniz hc2 hy]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, map_add, map_smul]
    have hmx' : mvfderiv J (fun q : Sol ↦ -(Sol.toProd q).1) p
        ((tangentSpaceCastModel J p).symm v) = -v.1 := by
      simpa only [Sol.constantField_apply] using hmx
    have hmy' : mvfderiv J (fun q : Sol ↦ (Sol.toProd q).2.1) p
        ((tangentSpaceCastModel J p).symm v) = v.2.1 := by
      simpa only [Sol.constantField_apply] using hmy
    rw [hmx', hmy']
    simp only [Sol.constantField_apply, ContinuousLinearEquiv.apply_symm_apply,
      Sol.leviCivitaConnection_const_apply]
    ext <;> simp <;> ring
  rw [Sol.inner_def, hnabla]
  simp only [ContinuousLinearEquiv.apply_symm_apply]
  ring

/-! ### Invariant surfaces and axis-swap symmetry (Definition 2.1) -/

/-- Definition 2.1: A surface `S ⊆ Sol` is invariant under a one-parameter group of isometries
`Φ : ℝ → Isom J Sol` if `Φ t '' S = S` for all `t ∈ ℝ`. -/
def IsInvariantSurface (Φ : ℝ → Isom J Sol) (S : Set Sol) : Prop :=
  ∀ t : ℝ, Φ t '' S = S

/-- `S ⊆ Sol` is `F₁`-invariant. -/
def IsF1Invariant (S : Set Sol) : Prop := IsInvariantSurface flowF₁ S

/-- `S ⊆ Sol` is `F₂`-invariant. -/
def IsF2Invariant (S : Set Sol) : Prop := IsInvariantSurface flowF₂ S

/-- `S ⊆ Sol` is `F₃`-invariant. -/
def IsF3Invariant (S : Set Sol) : Prop := IsInvariantSurface flowF₃ S

theorem isInvariantSurface_iff (Φ : ℝ → Isom J Sol) (S : Set Sol) :
    IsInvariantSurface Φ S ↔ ∀ t : ℝ, Φ t '' S = S := by rfl

theorem isF1Invariant_iff (S : Set Sol) :
    IsF1Invariant S ↔ ∀ t : ℝ, flowF₁ t '' S = S := by rfl

theorem isF2Invariant_iff (S : Set Sol) :
    IsF2Invariant S ↔ ∀ t : ℝ, flowF₂ t '' S = S := by rfl

theorem isF3Invariant_iff (S : Set Sol) :
    IsF3Invariant S ↔ ∀ t : ℝ, flowF₃ t '' S = S := by rfl

/-- The isometry `Sol.axisSwap : (x, y, z) ↦ (y, x, -z)` conjugates `flowF₁` to `flowF₂`. -/
theorem axisSwap_flowF₁ (t : ℝ) (p : Sol) :
    Sol.axisSwap (flowF₁ t p) = flowF₂ t (Sol.axisSwap p) := by
  ext <;> simp

/-- The isometry `Sol.axisSwap : (x, y, z) ↦ (y, x, -z)` conjugates `flowF₂` to `flowF₁`. -/
theorem axisSwap_flowF₂ (t : ℝ) (p : Sol) :
    Sol.axisSwap (flowF₂ t p) = flowF₁ t (Sol.axisSwap p) := by
  ext <;> simp

/-- `Sol.axisSwap` maps `F₁`-invariant surfaces to `F₂`-invariant surfaces and vice versa. -/
theorem isF2Invariant_image_axisSwap_iff (S : Set Sol) :
    IsF2Invariant (Sol.axisSwap '' S) ↔ IsF1Invariant S := by
  constructor
  · intro h t
    have ht := h t
    have hcomm : flowF₂ t '' (Sol.axisSwap '' S) = Sol.axisSwap '' (flowF₁ t '' S) := by
      ext q
      constructor
      · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
        exact ⟨flowF₁ t p, ⟨p, hp, rfl⟩, axisSwap_flowF₁ t p⟩
      · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
        exact ⟨Sol.axisSwap p, ⟨p, hp, rfl⟩, (axisSwap_flowF₁ t p).symm⟩
    rw [hcomm] at ht
    exact Set.image_injective.mpr (EquivLike.injective Sol.axisSwap) ht
  · intro h t
    ext q
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      rw [← axisSwap_flowF₁]
      refine ⟨flowF₁ t p, ?_, rfl⟩
      rw [← h t]
      exact ⟨p, hp, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      have hp' : p ∈ flowF₁ t '' S := by rw [h t]; exact hp
      rcases hp' with ⟨r, hr, rfl⟩
      exact ⟨Sol.axisSwap r, ⟨r, hr, rfl⟩, (axisSwap_flowF₁ t r).symm⟩

/-! ### Standard parametrizations of invariant surfaces (Eqs. (5), (6)) -/

/-- Parametrization Eq. (5) of an `F₁`-invariant surface: `Ψ(s, t) = (t, y(s), z(s))`. -/
def psiF1 (y z : ℝ → ℝ) (p : ℝ × ℝ) : Sol :=
  Sol.mk p.2 (y p.1) (z p.1)

/-- Parametrization of an `F₂`-invariant surface: `Ψ(s, t) = (x(s), t, z(s))`. -/
def psiF2 (x z : ℝ → ℝ) (p : ℝ × ℝ) : Sol :=
  Sol.mk (x p.1) p.2 (z p.1)

/-- Parametrization Eq. (6) of an `F₃`-invariant surface:
`Ψ(s, t) = (x(s) e^{-t}, y(s) e^t, t)`. -/
def psiF3 (x y : ℝ → ℝ) (p : ℝ × ℝ) : Sol :=
  Sol.mk (x p.1 * exp (-p.2)) (y p.1 * exp p.2) p.2

@[simp] theorem psiF1_apply (y z : ℝ → ℝ) (s t : ℝ) :
    psiF1 y z (s, t) = Sol.mk t (y s) (z s) := by rfl

@[simp] theorem psiF2_apply (x z : ℝ → ℝ) (s t : ℝ) :
    psiF2 x z (s, t) = Sol.mk (x s) t (z s) := by rfl

@[simp] theorem psiF3_apply (x y : ℝ → ℝ) (s t : ℝ) :
    psiF3 x y (s, t) = Sol.mk (x s * exp (-t)) (y s * exp t) t := by rfl

/-- The image of `psiF1 y z` over `I ×ˢ univ` is `F₁`-invariant. -/
theorem isF1Invariant_image_psiF1 (y z : ℝ → ℝ) (I : Set ℝ) :
    IsF1Invariant (psiF1 y z '' (I ×ˢ univ)) := by
  intro τ
  ext q
  constructor
  · rintro ⟨_, ⟨⟨s, t⟩, ⟨hs, -⟩, rfl⟩, rfl⟩
    refine ⟨(s, t + τ), ⟨hs, trivial⟩, ?_⟩
    ext <;> simp
  · rintro ⟨⟨s, t⟩, ⟨hs, -⟩, rfl⟩
    refine ⟨psiF1 y z (s, t - τ), ⟨(s, t - τ), ⟨hs, trivial⟩, rfl⟩, ?_⟩
    ext <;> simp

/-- The image of `psiF2 x z` over `I ×ˢ univ` is `F₂`-invariant. -/
theorem isF2Invariant_image_psiF2 (x z : ℝ → ℝ) (I : Set ℝ) :
    IsF2Invariant (psiF2 x z '' (I ×ˢ univ)) := by
  intro τ
  ext q
  constructor
  · rintro ⟨_, ⟨⟨s, t⟩, ⟨hs, -⟩, rfl⟩, rfl⟩
    refine ⟨(s, t + τ), ⟨hs, trivial⟩, ?_⟩
    ext <;> simp
  · rintro ⟨⟨s, t⟩, ⟨hs, -⟩, rfl⟩
    refine ⟨psiF2 x z (s, t - τ), ⟨(s, t - τ), ⟨hs, trivial⟩, rfl⟩, ?_⟩
    ext <;> simp

/-- The image of `psiF3 x y` over `I ×ˢ univ` is `F₃`-invariant. -/
theorem isF3Invariant_image_psiF3 (x y : ℝ → ℝ) (I : Set ℝ) :
    IsF3Invariant (psiF3 x y '' (I ×ˢ univ)) := by
  intro τ
  ext q
  constructor
  · rintro ⟨_, ⟨⟨s, t⟩, ⟨hs, -⟩, rfl⟩, rfl⟩
    refine ⟨(s, τ + t), ⟨hs, trivial⟩, ?_⟩
    ext
    · simp [exp_add]; ring
    · simp [exp_add]; ring
    · simp
  · rintro ⟨⟨s, t⟩, ⟨hs, -⟩, rfl⟩
    refine ⟨psiF3 x y (s, t - τ), ⟨(s, t - τ), ⟨hs, trivial⟩, rfl⟩, ?_⟩
    have hc : exp (-τ) * exp τ = 1 := by rw [← exp_add]; simp
    ext
    · simp only [flowF₃_apply, psiF3_apply, Sol.x_mk, Sol.y_mk, Sol.z_mk, sub_eq_add_neg,
        neg_add, neg_neg, exp_add]
      linear_combination x s * exp (-t) * hc
    · simp only [flowF₃_apply, psiF3_apply, Sol.x_mk, Sol.y_mk, Sol.z_mk, sub_eq_add_neg,
        exp_add]
      linear_combination y s * exp t * hc
    · simp

/-! ### Covariant derivatives along curves and fundamental forms in `Sol` -/

/-- The Christoffel bilinear map `Γ_p(u, v)` of `Sol` in global coordinates `(x, y, z)`. -/
def solChristoffel (p : Sol) (u v : P) : P :=
  (u.2.2 * v.1 + v.2.2 * u.1,
    -(u.2.2 * v.2.1 + v.2.2 * u.2.1),
    -exp (2 * p.z) * u.1 * v.1 + exp (-2 * p.z) * u.2.1 * v.2.1)

@[simp] theorem solChristoffel_apply (p : Sol) (u v : P) :
    solChristoffel p u v =
      (u.2.2 * v.1 + v.2.2 * u.1,
        -(u.2.2 * v.2.1 + v.2.2 * u.2.1),
        -exp (2 * p.z) * u.1 * v.1 + exp (-2 * p.z) * u.2.1 * v.2.1) := by
  rfl

/-- Velocity vector `γ'(u) ∈ T_{γ(u)} Sol` of a curve `γ : ℝ → Sol`. -/
def curveDeriv (γ : ℝ → Sol) (u : ℝ) : TangentSpace J (γ u) :=
  Sol.constantField (deriv (fun r ↦ Sol.toProd (γ r)) u) (γ u)

/-- Covariant derivative `D/du V(u) ∈ T_{γ(u)} Sol` of a coordinate vector field `V : ℝ → ℝ³`
along a curve `γ : ℝ → Sol` with respect to the Levi-Civita connection of `Sol`. -/
def covDerivAlongCurve (γ : ℝ → Sol) (V : ℝ → P) (u : ℝ) : TangentSpace J (γ u) :=
  let v' := deriv V u
  let γ' := deriv (fun r ↦ Sol.toProd (γ r)) u
  Sol.constantField (v' + solChristoffel (γ u) γ' (V u)) (γ u)

@[simp] theorem tangentSpaceCastModel_curveDeriv (γ : ℝ → Sol) (u : ℝ) :
    tangentSpaceCastModel J (γ u) (curveDeriv γ u) = deriv (fun r ↦ Sol.toProd (γ r)) u := by
  simp [curveDeriv]

@[simp] theorem tangentSpaceCastModel_covDerivAlongCurve (γ : ℝ → Sol) (V : ℝ → P) (u : ℝ) :
    tangentSpaceCastModel J (γ u) (covDerivAlongCurve γ V u) =
      deriv V u + solChristoffel (γ u) (deriv (fun r ↦ Sol.toProd (γ r)) u) (V u) := by
  simp [covDerivAlongCurve]

/-- Compatibility with the global Levi-Civita connection: if `Y` is a smooth vector field on `Sol`
and `γ` is differentiable at `u`, then `covDerivAlongCurve` agrees with `∇_{γ'(u)} Y`. -/
theorem covDerivAlongCurve_eq_leviCivita (γ : ℝ → Sol) (Y : (p : Sol) → TangentSpace J p)
    (u : ℝ) (hγ : DifferentiableAt ℝ (fun r ↦ Sol.toProd (γ r)) u)
    (hY : DifferentiableAt ℝ (fun q : P ↦ tangentSpaceCastModel J (Sol.toProd.symm q)
      (Y (Sol.toProd.symm q))) (Sol.toProd (γ u))) :
    covDerivAlongCurve γ (fun r ↦ tangentSpaceCastModel J (γ r) (Y (γ r))) u =
      ∇ Y (γ u) (curveDeriv γ u) := by
  apply (tangentSpaceCastModel J (γ u)).injective
  rw [tangentSpaceCastModel_covDerivAlongCurve]
  set p := γ u
  set v₀ := deriv (fun r ↦ Sol.toProd (γ r)) u
  set Ycoord : P → P := fun q ↦ tangentSpaceCastModel J (Sol.toProd.symm q) (Y (Sol.toProd.symm q))
  have hYcoord_eq : ∀ q : Sol, Ycoord (Sol.toProd q) = tangentSpaceCastModel J q (Y q) := by
    intro q
    simp only [Ycoord]
    have hq : Sol.toProd.symm (Sol.toProd q) = q := Sol.toProd.symm_apply_apply q
    rw [hq]
  have hY_eq : Y =
      (fun q : Sol ↦ (Ycoord (Sol.toProd q)).1) • Sol.constantField (1, 0, 0) +
      (fun q : Sol ↦ (Ycoord (Sol.toProd q)).2.1) • Sol.constantField (0, 1, 0) +
      (fun q : Sol ↦ (Ycoord (Sol.toProd q)).2.2) • Sol.constantField (0, 0, 1) := by
    funext q
    apply (tangentSpaceCastModel J q).injective
    simp [hYcoord_eq q]
  have hf1 : DifferentiableAt ℝ (fun q : P ↦ (Ycoord q).1) (Sol.toProd p) :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).differentiableAt.comp _ hY
  have hf2 : DifferentiableAt ℝ (fun q : P ↦ (Ycoord q).2.1) (Sol.toProd p) :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).differentiableAt.comp _ hY
  have hf3 : DifferentiableAt ℝ (fun q : P ↦ (Ycoord q).2.2) (Sol.toProd p) :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).differentiableAt.comp _ hY
  have hmf1 := mdifferentiableAt_comp_toProd hf1
  have hmf2 := mdifferentiableAt_comp_toProd hf2
  have hmf3 := mdifferentiableAt_comp_toProd hf3
  have hc1 := Sol.mdifferentiableAt_constantField (1, 0, 0) p
  have hc2 := Sol.mdifferentiableAt_constantField (0, 1, 0) p
  have hc3 := Sol.mdifferentiableAt_constantField (0, 0, 1) p
  have hcomp : HasDerivAt (fun r ↦ Ycoord (Sol.toProd (γ r)))
      (fderiv ℝ Ycoord (Sol.toProd p) v₀) u := by
    simpa only [Function.comp_def] using hY.hasFDerivAt.comp_hasDerivAt u hγ.hasDerivAt
  have hderiv : deriv (fun r ↦ tangentSpaceCastModel J (γ r) (Y (γ r))) u =
      fderiv ℝ Ycoord (Sol.toProd p) v₀ := by
    have heq : (fun r ↦ tangentSpaceCastModel J (γ r) (Y (γ r))) =
        fun r ↦ Ycoord (Sol.toProd (γ r)) := by
      funext r; exact (hYcoord_eq (γ r)).symm
    rw [heq, hcomp.deriv]
  rw [hderiv, hY_eq,
    ∇.isCovariantDerivativeOnUniv.add
      (mdifferentiableAt_add_section (hmf1.smul_section hc1) (hmf2.smul_section hc2))
      (hmf3.smul_section hc3),
    ∇.isCovariantDerivativeOnUniv.add (hmf1.smul_section hc1) (hmf2.smul_section hc2),
    ∇.isCovariantDerivativeOnUniv.leibniz hc1 hmf1,
    ∇.isCovariantDerivativeOnUniv.leibniz hc2 hmf2,
    ∇.isCovariantDerivativeOnUniv.leibniz hc3 hmf3]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, map_add, map_smul]
  have hd1 : mvfderiv J (fun q : Sol ↦ (Ycoord (Sol.toProd q)).1) p (curveDeriv γ u) =
      (fderiv ℝ Ycoord (Sol.toProd p) v₀).1 := by
    change mvfderiv J (fun q : Sol ↦ (Ycoord (Sol.toProd q)).1) p (Sol.constantField v₀ p) = _
    rw [mvfderiv_comp_toProd hf1 v₀]
    have h := ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp _ hY.hasFDerivAt).fderiv
    change fderiv ℝ (⇑(ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) ∘ Ycoord) (Sol.toProd p) v₀ = _
    rw [h]; rfl
  have hd2 : mvfderiv J (fun q : Sol ↦ (Ycoord (Sol.toProd q)).2.1) p (curveDeriv γ u) =
      (fderiv ℝ Ycoord (Sol.toProd p) v₀).2.1 := by
    change mvfderiv J (fun q : Sol ↦ (Ycoord (Sol.toProd q)).2.1) p (Sol.constantField v₀ p) = _
    rw [mvfderiv_comp_toProd hf2 v₀]
    have h := (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp _ hY.hasFDerivAt).fderiv
    change fderiv ℝ (⇑((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) ∘ Ycoord) (Sol.toProd p) v₀ = _
    rw [h]; rfl
  have hd3 : mvfderiv J (fun q : Sol ↦ (Ycoord (Sol.toProd q)).2.2) p (curveDeriv γ u) =
      (fderiv ℝ Ycoord (Sol.toProd p) v₀).2.2 := by
    change mvfderiv J (fun q : Sol ↦ (Ycoord (Sol.toProd q)).2.2) p (Sol.constantField v₀ p) = _
    rw [mvfderiv_comp_toProd hf3 v₀]
    have h := (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp _ hY.hasFDerivAt).fderiv
    change fderiv ℝ (⇑((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) ∘ Ycoord) (Sol.toProd p) v₀ = _
    rw [h]; rfl
  rw [hd1, hd2, hd3]
  simp only [curveDeriv, Sol.constantField_apply, ContinuousLinearEquiv.apply_symm_apply]
  ext <;> simp [hYcoord_eq p, solChristoffel, p, v₀] <;> ring

/-- Coordinate partial derivative `Ψ_s(s, t) ∈ T_{Ψ(s,t)} Sol`. -/
def partialS (Ψ : ℝ × ℝ → Sol) (s t : ℝ) : TangentSpace J (Ψ (s, t)) :=
  curveDeriv (fun σ ↦ Ψ (σ, t)) s

/-- Coordinate partial derivative `Ψ_t(s, t) ∈ T_{Ψ(s,t)} Sol`. -/
def partialT (Ψ : ℝ × ℝ → Sol) (s t : ℝ) : TangentSpace J (Ψ (s, t)) :=
  curveDeriv (fun τ ↦ Ψ (s, τ)) t

/-- First fundamental form coefficient `E = ⟨Ψ_t, Ψ_t⟩`. -/
def firstFormE (Ψ : ℝ × ℝ → Sol) (s t : ℝ) : ℝ :=
  inner ℝ (partialT Ψ s t) (partialT Ψ s t)

/-- First fundamental form coefficient `F = ⟨Ψ_t, Ψ_s⟩`. -/
def firstFormF (Ψ : ℝ × ℝ → Sol) (s t : ℝ) : ℝ :=
  inner ℝ (partialT Ψ s t) (partialS Ψ s t)

/-- First fundamental form coefficient `G = ⟨Ψ_s, Ψ_s⟩`. -/
def firstFormG (Ψ : ℝ × ℝ → Sol) (s t : ℝ) : ℝ :=
  inner ℝ (partialS Ψ s t) (partialS Ψ s t)

/-- Area element `W = √(E G - F²)`. -/
def areaElement (Ψ : ℝ × ℝ → Sol) (s t : ℝ) : ℝ :=
  Real.sqrt (firstFormE Ψ s t * firstFormG Ψ s t - firstFormF Ψ s t ^ 2)

/-- Oriented unit normal vector field `N = (Ψ_s × Ψ_t) / W` in the orthonormal frame `{E₁, E₂, E₃}`.
This matches both Eq. (7) (for `F₁`-invariant surfaces) and Eq. (9) (for `F₃`-invariant
surfaces). -/
def unitNormal (Ψ : ℝ × ℝ → Sol) (s t : ℝ) : TangentSpace J (Ψ (s, t)) :=
  let c := frameCross (toFrameCoords (Ψ (s, t)) (partialS Ψ s t))
    (toFrameCoords (Ψ (s, t)) (partialT Ψ s t))
  (areaElement Ψ s t)⁻¹ • ofFrameCoords (Ψ (s, t)) c

theorem unitNormal_orth_partialS (Ψ : ℝ × ℝ → Sol) (s t : ℝ) :
    inner ℝ (unitNormal Ψ s t) (partialS Ψ s t) = 0 := by
  simp only [unitNormal, real_inner_smul_left, inner_eq_frameCoords, toFrameCoords_ofFrameCoords,
    frameCross_apply]
  ring

theorem unitNormal_orth_partialT (Ψ : ℝ × ℝ → Sol) (s t : ℝ) :
    inner ℝ (unitNormal Ψ s t) (partialT Ψ s t) = 0 := by
  simp only [unitNormal, real_inner_smul_left, inner_eq_frameCoords, toFrameCoords_ofFrameCoords,
    frameCross_apply]
  ring

theorem inner_unitNormal_self (Ψ : ℝ × ℝ → Sol) (s t : ℝ)
    (hW : 0 < firstFormE Ψ s t * firstFormG Ψ s t - firstFormF Ψ s t ^ 2) :
    inner ℝ (unitNormal Ψ s t) (unitNormal Ψ s t) = 1 := by
  have hsq : areaElement Ψ s t ^ 2 =
      firstFormE Ψ s t * firstFormG Ψ s t - firstFormF Ψ s t ^ 2 :=
    Real.sq_sqrt hW.le
  have hcross :
      let c := frameCross (toFrameCoords (Ψ (s, t)) (partialS Ψ s t))
        (toFrameCoords (Ψ (s, t)) (partialT Ψ s t))
      c.1 * c.1 + c.2.1 * c.2.1 + c.2.2 * c.2.2 =
        firstFormE Ψ s t * firstFormG Ψ s t - firstFormF Ψ s t ^ 2 := by
    simp only [firstFormE, firstFormF, firstFormG, inner_eq_frameCoords, frameCross_apply]
    ring
  simp only [unitNormal, real_inner_smul_left, real_inner_smul_right, inner_ofFrameCoords]
  rw [hcross, ← hsq]
  have hne : areaElement Ψ s t ≠ 0 := by
    intro h0; rw [h0] at hsq; linarith
  field_simp [hne]

/-- Second fundamental form coefficient `e = ⟨∇_{Ψ_t} Ψ_t, N⟩`. -/
def secondFormE (Ψ : ℝ × ℝ → Sol) (s t : ℝ) : ℝ :=
  inner ℝ
    (covDerivAlongCurve (fun τ ↦ Ψ (s, τ))
      (fun τ ↦ tangentSpaceCastModel J (Ψ (s, τ)) (partialT Ψ s τ)) t)
    (unitNormal Ψ s t)

/-- Second fundamental form coefficient `f = ⟨∇_{Ψ_t} Ψ_s, N⟩`. -/
def secondFormF (Ψ : ℝ × ℝ → Sol) (s t : ℝ) : ℝ :=
  inner ℝ
    (covDerivAlongCurve (fun τ ↦ Ψ (s, τ))
      (fun τ ↦ tangentSpaceCastModel J (Ψ (s, τ)) (partialS Ψ s τ)) t)
    (unitNormal Ψ s t)

/-- Second fundamental form coefficient `g = ⟨∇_{Ψ_s} Ψ_s, N⟩`. -/
def secondFormG (Ψ : ℝ × ℝ → Sol) (s t : ℝ) : ℝ :=
  inner ℝ
    (covDerivAlongCurve (fun σ ↦ Ψ (σ, t))
      (fun σ ↦ tangentSpaceCastModel J (Ψ (σ, t)) (partialS Ψ σ t)) s)
    (unitNormal Ψ s t)

/-- Extrinsic Gauss curvature `K_ext = (e g - f²) / (E G - F²)`. -/
def extrinsicGaussCurvature (Ψ : ℝ × ℝ → Sol) (s t : ℝ) : ℝ :=
  (secondFormE Ψ s t * secondFormG Ψ s t - secondFormF Ψ s t ^ 2) /
    (firstFormE Ψ s t * firstFormG Ψ s t - firstFormF Ψ s t ^ 2)

/-- Ambient sectional curvature `K̄(T_{Ψ(s,t)} Σ)` of the tangent plane of `Ψ` in `Sol`. -/
def ambientSectionalCurvature (Ψ : ℝ × ℝ → Sol) (s t : ℝ) : ℝ :=
  ∇.sectionalCurvature (isMetricCompatible_leviCivitaConnection (I := J) (M := Sol))
    (Ψ (s, t)) (partialT Ψ s t) (partialS Ψ s t)

/-- Intrinsic Gauss curvature `K_int = K_ext + K̄(T Σ)` via the Gauss equation. -/
def intrinsicGaussCurvature (Ψ : ℝ × ℝ → Sol) (s t : ℝ) : ℝ :=
  extrinsicGaussCurvature Ψ s t + ambientSectionalCurvature Ψ s t

/-- Expressing `ambientSectionalCurvature` via the unit normal `unitNormal Ψ s t`. -/
theorem ambientSectionalCurvature_eq_unitNormal (Ψ : ℝ × ℝ → Sol) (s t : ℝ)
    (hW : 0 < firstFormE Ψ s t * firstFormG Ψ s t - firstFormF Ψ s t ^ 2) :
    ambientSectionalCurvature Ψ s t =
      -(inner ℝ (unitNormal Ψ s t) (E₁ (Ψ (s, t)))) ^ 2 -
        (inner ℝ (unitNormal Ψ s t) (E₂ (Ψ (s, t)))) ^ 2 +
        (inner ℝ (unitNormal Ψ s t) (E₃ (Ψ (s, t)))) ^ 2 := by
  apply sectionalCurvature_eq_of_unitNormal
  · rw [Matrix.real_det_gram_fin_two]
    exact ne_of_gt hW
  · exact unitNormal_orth_partialT Ψ s t
  · exact unitNormal_orth_partialS Ψ s t
  · exact inner_unitNormal_self Ψ s t hW

theorem partialS_def (Ψ : ℝ × ℝ → Sol) (s t : ℝ) :
    partialS Ψ s t = curveDeriv (fun σ ↦ Ψ (σ, t)) s := by rfl

theorem partialT_def (Ψ : ℝ × ℝ → Sol) (s t : ℝ) :
    partialT Ψ s t = curveDeriv (fun τ ↦ Ψ (s, τ)) t := by rfl

@[simp] theorem tangentSpaceCastModel_partialS (Ψ : ℝ × ℝ → Sol) (s t : ℝ) :
    tangentSpaceCastModel J (Ψ (s, t)) (partialS Ψ s t) =
      deriv (fun σ ↦ Sol.toProd (Ψ (σ, t))) s :=
  tangentSpaceCastModel_curveDeriv (fun σ ↦ Ψ (σ, t)) s

@[simp] theorem tangentSpaceCastModel_partialT (Ψ : ℝ × ℝ → Sol) (s t : ℝ) :
    tangentSpaceCastModel J (Ψ (s, t)) (partialT Ψ s t) =
      deriv (fun τ ↦ Sol.toProd (Ψ (s, τ))) t :=
  tangentSpaceCastModel_curveDeriv (fun τ ↦ Ψ (s, τ)) t

theorem firstFormE_def (Ψ : ℝ × ℝ → Sol) (s t : ℝ) :
    firstFormE Ψ s t = inner ℝ (partialT Ψ s t) (partialT Ψ s t) := by rfl

theorem firstFormF_def (Ψ : ℝ × ℝ → Sol) (s t : ℝ) :
    firstFormF Ψ s t = inner ℝ (partialT Ψ s t) (partialS Ψ s t) := by rfl

theorem firstFormG_def (Ψ : ℝ × ℝ → Sol) (s t : ℝ) :
    firstFormG Ψ s t = inner ℝ (partialS Ψ s t) (partialS Ψ s t) := by rfl

theorem areaElement_def (Ψ : ℝ × ℝ → Sol) (s t : ℝ) :
    areaElement Ψ s t =
      Real.sqrt (firstFormE Ψ s t * firstFormG Ψ s t - firstFormF Ψ s t ^ 2) := by rfl

theorem unitNormal_def (Ψ : ℝ × ℝ → Sol) (s t : ℝ) :
    unitNormal Ψ s t =
      (areaElement Ψ s t)⁻¹ •
        ofFrameCoords (Ψ (s, t))
          (frameCross (toFrameCoords (Ψ (s, t)) (partialS Ψ s t))
            (toFrameCoords (Ψ (s, t)) (partialT Ψ s t))) := by rfl

theorem secondFormE_def (Ψ : ℝ × ℝ → Sol) (s t : ℝ) :
    secondFormE Ψ s t =
      inner ℝ
        (covDerivAlongCurve (fun τ ↦ Ψ (s, τ))
          (fun τ ↦ tangentSpaceCastModel J (Ψ (s, τ)) (partialT Ψ s τ)) t)
        (unitNormal Ψ s t) := by rfl

theorem secondFormF_def (Ψ : ℝ × ℝ → Sol) (s t : ℝ) :
    secondFormF Ψ s t =
      inner ℝ
        (covDerivAlongCurve (fun τ ↦ Ψ (s, τ))
          (fun τ ↦ tangentSpaceCastModel J (Ψ (s, τ)) (partialS Ψ s τ)) t)
        (unitNormal Ψ s t) := by rfl

theorem secondFormG_def (Ψ : ℝ × ℝ → Sol) (s t : ℝ) :
    secondFormG Ψ s t =
      inner ℝ
        (covDerivAlongCurve (fun σ ↦ Ψ (σ, t))
          (fun σ ↦ tangentSpaceCastModel J (Ψ (σ, t)) (partialS Ψ σ t)) s)
        (unitNormal Ψ s t) := by rfl

theorem extrinsicGaussCurvature_def (Ψ : ℝ × ℝ → Sol) (s t : ℝ) :
    extrinsicGaussCurvature Ψ s t =
      (secondFormE Ψ s t * secondFormG Ψ s t - secondFormF Ψ s t ^ 2) /
        (firstFormE Ψ s t * firstFormG Ψ s t - firstFormF Ψ s t ^ 2) := by rfl

theorem intrinsicGaussCurvature_def (Ψ : ℝ × ℝ → Sol) (s t : ℝ) :
    intrinsicGaussCurvature Ψ s t =
      extrinsicGaussCurvature Ψ s t + ambientSectionalCurvature Ψ s t := by rfl

end Papers.arxiv_2605_17097
