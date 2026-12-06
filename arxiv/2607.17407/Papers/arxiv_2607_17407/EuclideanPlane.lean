module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Azuaje, Juan Carlos Marrero, Edith
   Padrón, "Fouling maps and polynomial first integrals from symmetric tensor fields",
   arXiv:2607.17407 (v2), https://arxiv.org/abs/2607.17407. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_17407.MechanicalPolynomial

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean

/-!
# Euclidean Plane Coordinate Calculus and Symmetric Tensor Representations

This module sets up the coordinate frame, coframe, partial derivatives, covariant calculus,
mechanical Hamiltonian, and canonical symmetric `(k, 0)`-tensor basis representations on `E^2` for
Section 5 (lines 949–965) of `ReebCosy.tex` (`arXiv:2607.17407v2`). Degree 1–3
fouling characterizations live in `Papers/arxiv_2607_17407/EuclideanPlaneSystems.lean`, and
Examples 5.1–5.4 live in `Papers/arxiv_2607_17407/EuclideanPlaneExamples.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_17407

open Bundle Filter Function Set Manifold TauCeti VectorField
open SmoothForm (degreeOneEquiv degreeOneEquiv_mextDeriv_ofFunction evalVectorField
  evalVectorField_apply degreeOneEquiv_apply_apply_vec isClosed_iff_mextDerivₗ_eq_zero)
open ContravariantTensor (ext_evalForms isSymmetric_iff isSymmetric_iff_evalForms
  isSymmetric_of_le_one)
open ContMDiffSection (vectorFieldDerivation_apply_apply)
open scoped ContDiff Manifold Topology

/-! ### Coordinate frame, coframe, partial derivatives, and covariant calculus on `E^2` -/

section PlaneSetup

local notation "E²" => EuclideanSpace ℝ (Fin 2)
local notation "I₂" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
local notation "I₂c" =>
  ModelWithCorners.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
    𝓘(ℝ, EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
local notation "𝔛E²" =>
  Cₛ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)); EuclideanSpace ℝ (Fin 2),
    (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) → Type _)⟯
local notation "Ω¹E²" =>
  SmoothForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) ℝ 1
local notation "𝒯E²" =>
  ContravariantTensor 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))

/-- First standard coordinate unit vector `e_x = (1, 0)` on `ℝ^2`. -/
def eX : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)

/-- Second standard coordinate unit vector `e_y = (0, 1)` on `ℝ^2`. -/
def eY : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)

theorem eX_def : eX = EuclideanSpace.single 0 (1 : ℝ) := by rfl

theorem eY_def : eY = EuclideanSpace.single 1 (1 : ℝ) := by rfl

@[simp] theorem eX_zero : eX 0 = 1 := by simp [eX_def]
@[simp] theorem eX_one : eX 1 = 0 := by simp [eX_def]
@[simp] theorem eY_zero : eY 0 = 0 := by simp [eY_def]
@[simp] theorem eY_one : eY 1 = 1 := by simp [eY_def]

theorem eX_ne_zero : eX ≠ 0 := fun h ↦ by
  have h0 := congrArg (fun v : E² ↦ v 0) h
  simp at h0

theorem eY_ne_zero : eY ≠ 0 := fun h ↦ by
  have h1 := congrArg (fun v : E² ↦ v 1) h
  simp at h1

theorem inner_eX_left (v : E²) : inner ℝ eX v = v 0 := by
  rw [eX_def, EuclideanSpace.inner_single_left]; simp

theorem inner_eY_left (v : E²) : inner ℝ eY v = v 1 := by
  rw [eY_def, EuclideanSpace.inner_single_left]; simp

theorem vec_eq_coord (v : E²) : v = v 0 • eX + v 1 • eY := by
  ext i; fin_cases i <;> simp

/-- Constant coordinate vector field `∂_x` on `E^2`. -/
def vecX : 𝔛E² := constVectorField eX

/-- Constant coordinate vector field `∂_y` on `E^2`. -/
def vecY : 𝔛E² := constVectorField eY

theorem vecX_def : vecX = constVectorField eX := by rfl
theorem vecY_def : vecY = constVectorField eY := by rfl
theorem vecX_apply (q : E²) : (vecX q : E²) = eX := constVectorField_apply eX q
theorem vecY_apply (q : E²) : (vecY q : E²) = eY := constVectorField_apply eY q

theorem inner_vecX_left (q : E²) (v : E²) : @inner ℝ E² _ (vecX q) v = v 0 :=
  (congrArg (fun u : E² ↦ inner ℝ u v) (vecX_apply q)).trans (inner_eX_left v)

theorem inner_vecY_left (q : E²) (v : E²) : @inner ℝ E² _ (vecY q) v = v 1 :=
  (congrArg (fun u : E² ↦ inner ℝ u v) (vecY_apply q)).trans (inner_eY_left v)

@[simp] theorem mlieBracket_vecX_vecY : mlieBracket I₂ (⇑vecX) (⇑vecY) = 0 := by
  funext q
  rw [show (⇑vecX : E² → _) = fun _ ↦ eX from funext vecX_apply,
    show (⇑vecY : E² → _) = fun _ ↦ eY from funext vecY_apply]
  exact mlieBracket_const_model_space eX eY q

/-- Constant smooth function `q ↦ c` on `E^2`. -/
def constFun (c : ℝ) : C^∞⟮I₂, E²; ℝ⟯ := ⟨fun _ ↦ c, contMDiff_const⟩

theorem constFun_def (c : ℝ) : constFun c = ⟨fun _ ↦ c, contMDiff_const⟩ := by rfl

@[simp] theorem constFun_apply (c : ℝ) (q : E²) : constFun c q = c := by rfl

/-- Smooth coordinate function `x : E^2 → ℝ`. -/
def coordX : C^∞⟮I₂, E²; ℝ⟯ :=
  ⟨EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0,
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff.contMDiff⟩

/-- Smooth coordinate function `y : E^2 → ℝ`. -/
def coordY : C^∞⟮I₂, E²; ℝ⟯ :=
  ⟨EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1,
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff.contMDiff⟩

@[simp] theorem coordX_apply (q : E²) : coordX q = q 0 := by rfl
@[simp] theorem coordY_apply (q : E²) : coordY q = q 1 := by rfl

/-- Standard coordinate `1`-form `dx = ♭(∂_x)` on `E^2`. -/
def dxForm : Ω¹E² := flatVectorField euclideanMetric2 vecX

/-- Standard coordinate `1`-form `dy = ♭(∂_y)` on `E^2`. -/
def dyForm : Ω¹E² := flatVectorField euclideanMetric2 vecY

theorem dxForm_def : dxForm = flatVectorField euclideanMetric2 vecX := by rfl

theorem dyForm_def : dyForm = flatVectorField euclideanMetric2 vecY := by rfl

@[simp] theorem proj_zero_vecX (q : E²) :
    EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0 (vecX q : E²) = 1 := by
  rw [vecX_apply]; simp

@[simp] theorem proj_zero_vecY (q : E²) :
    EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0 (vecY q : E²) = 0 := by
  rw [vecY_apply]; simp

@[simp] theorem proj_one_vecX (q : E²) :
    EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1 (vecX q : E²) = 0 := by
  rw [vecX_apply]; simp

@[simp] theorem proj_one_vecY (q : E²) :
    EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1 (vecY q : E²) = 1 := by
  rw [vecY_apply]; simp

theorem degreeOneEquiv_dxForm_apply (q : E²) (v : TangentSpace I₂ q) :
    degreeOneEquiv dxForm q v = EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0 (v : E²) := by
  rw [dxForm_def, degreeOneEquiv_flatVectorField, euclideanMetric2_apply]
  exact inner_vecX_left q (v : E²)

theorem degreeOneEquiv_dyForm_apply (q : E²) (v : TangentSpace I₂ q) :
    degreeOneEquiv dyForm q v = EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1 (v : E²) := by
  rw [dyForm_def, degreeOneEquiv_flatVectorField, euclideanMetric2_apply]
  exact inner_vecY_left q (v : E²)

@[simp] theorem evalVectorField_dxForm_vecX : evalVectorField dxForm vecX = 1 := by
  ext q; rw [evalVectorField_apply, degreeOneEquiv_dxForm_apply, proj_zero_vecX]; rfl

@[simp] theorem evalVectorField_dxForm_vecY : evalVectorField dxForm vecY = 0 := by
  ext q; rw [evalVectorField_apply, degreeOneEquiv_dxForm_apply, proj_zero_vecY]; rfl

@[simp] theorem evalVectorField_dyForm_vecX : evalVectorField dyForm vecX = 0 := by
  ext q; rw [evalVectorField_apply, degreeOneEquiv_dyForm_apply, proj_one_vecX]; rfl

@[simp] theorem evalVectorField_dyForm_vecY : evalVectorField dyForm vecY = 1 := by
  ext q; rw [evalVectorField_apply, degreeOneEquiv_dyForm_apply, proj_one_vecY]; rfl

@[simp] theorem sharpOneForm_dxForm : sharpOneForm euclideanMetric2 dxForm = vecX := by
  rw [dxForm_def, sharpOneForm_flatVectorField]

@[simp] theorem sharpOneForm_dyForm : sharpOneForm euclideanMetric2 dyForm = vecY := by
  rw [dyForm_def, sharpOneForm_flatVectorField]

theorem dxForm_ne_dyForm : dxForm ≠ dyForm := fun h ↦ by
  have h1 := congrArg (fun θ ↦ evalVectorField θ vecX 0) h; simp at h1

theorem dxForm_eq_mextDeriv_coordX :
    dxForm = mextDerivₗ I₂ 0 (SmoothForm.ofFunction coordX) := by
  apply degreeOneEquiv.injective; ext q v
  rw [degreeOneEquiv_dxForm_apply, degreeOneEquiv_mextDeriv_ofFunction, mvfderiv_eq_fderiv_apply]
  change EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0 (v : E²) =
    fderiv ℝ (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0) q (v : E²)
  rw [ContinuousLinearMap.fderiv]

theorem dyForm_eq_mextDeriv_coordY :
    dyForm = mextDerivₗ I₂ 0 (SmoothForm.ofFunction coordY) := by
  apply degreeOneEquiv.injective; ext q v
  rw [degreeOneEquiv_dyForm_apply, degreeOneEquiv_mextDeriv_ofFunction, mvfderiv_eq_fderiv_apply]
  change EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1 (v : E²) =
    fderiv ℝ (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1) q (v : E²)
  rw [ContinuousLinearMap.fderiv]

/-- Standard momentum coordinate `p_x(q, p) = p(e_x)` on `T* E^2`. -/
def px : C^∞⟮I₂c, CotangentBundle I₂ E²; ℝ⟯ := linearFunction vecX

/-- Standard momentum coordinate `p_y(q, p) = p(e_y)` on `T* E^2`. -/
def py : C^∞⟮I₂c, CotangentBundle I₂ E²; ℝ⟯ := linearFunction vecY

theorem px_def : px = linearFunction vecX := by rfl

theorem py_def : py = linearFunction vecY := by rfl

@[simp] theorem px_apply (α : CotangentBundle I₂ E²) : px α = α.2 (vecX α.proj) := by
  rw [px_def, linearFunction_apply]

@[simp] theorem py_apply (α : CotangentBundle I₂ E²) : py α = α.2 (vecY α.proj) := by
  rw [py_def, linearFunction_apply]

theorem covector_eq_coord (q : E²) (ξ : TangentSpace I₂ q →L[ℝ] ℝ) :
    ξ = ξ (vecX q) • degreeOneEquiv dxForm q + ξ (vecY q) • degreeOneEquiv dyForm q := by
  ext v; let vE : E² := v
  have hv : v = vE 0 • vecX q + vE 1 • vecY q := by
    change vE = vE 0 • (vecX q : E²) + vE 1 • (vecY q : E²)
    rw [vecX_apply, vecY_apply]; exact vec_eq_coord vE
  calc ξ v = ξ (vE 0 • vecX q + vE 1 • vecY q) := congrArg ξ hv
    _ = vE 0 * ξ (vecX q) + vE 1 * ξ (vecY q) := by simp [smul_eq_mul]
    _ = (ξ (vecX q) • degreeOneEquiv dxForm q + ξ (vecY q) • degreeOneEquiv dyForm q) v := by
          simp only [add_apply, smul_apply, smul_eq_mul, degreeOneEquiv_dxForm_apply,
            degreeOneEquiv_dyForm_apply]
          change vE 0 * ξ (vecX q) + vE 1 * ξ (vecY q) =
            ξ (vecX q) * vE 0 + ξ (vecY q) * vE 1; ring

theorem euclideanMetric2_inverse_eq (q : E²) (ξ : TangentSpace I₂ q →L[ℝ] ℝ) :
    (euclideanMetric2 q).inverse ξ = ξ (vecX q) • vecX q + ξ (vecY q) • vecY q := by
  rw [← (euclideanMetric2.isInvertible q).inverse_apply_self
      (ξ (vecX q) • vecX q + ξ (vecY q) • vecY q)]
  congr 1; ext v; symm; rw [euclideanMetric2_apply]
  let vx : E² := vecX q; let vy : E² := vecY q; let vE : E² := v
  change @inner ℝ E² _ (ξ (vecX q) • vx + ξ (vecY q) • vy) vE = ξ v
  have hx : @inner ℝ E² _ vx vE = vE 0 := inner_vecX_left q v
  have hy : @inner ℝ E² _ vy vE = vE 1 := inner_vecY_left q v
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hx, hy]
  have hv := congrArg (fun η : TangentSpace I₂ q →L[ℝ] ℝ ↦ η v) (covector_eq_coord q ξ)
  simp only [add_apply, smul_apply, smul_eq_mul, degreeOneEquiv_dxForm_apply,
    degreeOneEquiv_dyForm_apply] at hv
  rw [hv]; rfl

theorem dualMetric_euclideanMetric2_apply (q : E²) (ξ η : TangentSpace I₂ q →L[ℝ] ℝ) :
    dualMetric euclideanMetric2 q ξ η = ξ (vecX q) * η (vecX q) + ξ (vecY q) * η (vecY q) := by
  rw [dualMetric_def, euclideanMetric2_inverse_eq, map_add, map_smul, map_smul, smul_eq_mul,
    smul_eq_mul, mul_comm (ξ _), mul_comm (ξ _)]

/-- Matrix entries `(g_{ij}) = I_2` of the Euclidean metric `dx^2 + dy^2`. -/
theorem euclideanMetric2_matrix_entries (q : E²) :
    euclideanMetric2 q (vecX q) (vecX q) = 1 ∧
      euclideanMetric2 q (vecX q) (vecY q) = 0 ∧
      euclideanMetric2 q (vecY q) (vecX q) = 0 ∧
      euclideanMetric2 q (vecY q) (vecY q) = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [euclideanMetric2_apply]
    exact (inner_vecX_left q (vecX q : E²)).trans (proj_zero_vecX q)
  · rw [euclideanMetric2_apply]
    exact (inner_vecX_left q (vecY q : E²)).trans (proj_zero_vecY q)
  · rw [euclideanMetric2_apply]
    exact (inner_vecY_left q (vecX q : E²)).trans (proj_one_vecX q)
  · rw [euclideanMetric2_apply]
    exact (inner_vecY_left q (vecY q : E²)).trans (proj_one_vecY q)

/-- Dual metric matrix entries `(g^{ij}) = I_2` on the coframe `(dx, dy)`. -/
theorem dualMetric_euclideanMetric2_matrix_entries (q : E²) :
    dualMetric euclideanMetric2 q (degreeOneEquiv dxForm q) (degreeOneEquiv dxForm q) = 1 ∧
      dualMetric euclideanMetric2 q (degreeOneEquiv dxForm q) (degreeOneEquiv dyForm q) = 0 ∧
      dualMetric euclideanMetric2 q (degreeOneEquiv dyForm q) (degreeOneEquiv dxForm q) = 0 ∧
      dualMetric euclideanMetric2 q (degreeOneEquiv dyForm q) (degreeOneEquiv dyForm q) = 1 := by
  simp only [dualMetric_euclideanMetric2_apply, degreeOneEquiv_dxForm_apply,
    degreeOneEquiv_dyForm_apply, proj_zero_vecX, proj_zero_vecY, proj_one_vecX, proj_one_vecY]
  norm_num

/-- Coordinate expression `K = (1 / 2)(p_x^2 + p_y^2)` of the kinetic energy on `T* E^2`. -/
theorem kineticEnergy_euclideanMetric2_apply (α : CotangentBundle I₂ E²) :
    kineticEnergy euclideanMetric2 α = (2⁻¹ : ℝ) * (px α ^ 2 + py α ^ 2) := by
  rw [kineticEnergy_apply, dualMetric_euclideanMetric2_apply, px_apply, py_apply]; ring

/-- Coordinate expression `H = (1 / 2)(p_x^2 + p_y^2) + V(x, y)` of mechanical Hamiltonians on
`T* E^2`. -/
theorem mechanicalHamiltonian_euclideanMetric2_apply (V : C^∞⟮I₂, E²; ℝ⟯)
    (α : CotangentBundle I₂ E²) :
    mechanicalHamiltonian euclideanMetric2 V α =
      (2⁻¹ : ℝ) * (px α ^ 2 + py α ^ 2) + V α.proj := by
  rw [mechanicalHamiltonian_apply, dualMetric_euclideanMetric2_apply, px_apply, py_apply]; ring

theorem oneForm_eq_coord (θ : Ω¹E²) :
    θ = evalVectorField θ vecX • dxForm + evalVectorField θ vecY • dyForm := by
  apply degreeOneEquiv.injective; ext q v
  rw [map_add, SmoothForm.degreeOneEquiv_smul_contMDiffMap,
    SmoothForm.degreeOneEquiv_smul_contMDiffMap]
  simp only [ContMDiffSection.coe_add, Pi.add_apply, add_apply, ContMDiffSection.smul_apply,
    smul_apply, smul_eq_mul, evalVectorField_apply, degreeOneEquiv_dxForm_apply,
    degreeOneEquiv_dyForm_apply]
  have hv := congrArg (fun η : TangentSpace I₂ q →L[ℝ] ℝ ↦ η v)
    (covector_eq_coord q (degreeOneEquiv θ q))
  simp only [add_apply, smul_apply, smul_eq_mul, degreeOneEquiv_dxForm_apply,
    degreeOneEquiv_dyForm_apply] at hv
  exact hv

/-- Partial derivative `∂_x f` of a smooth function `f ∈ C^∞(E^2)`. -/
def partialX (f : C^∞⟮I₂, E²; ℝ⟯) : C^∞⟮I₂, E²; ℝ⟯ :=
  evalVectorField (mextDerivₗ I₂ 0 (SmoothForm.ofFunction f)) vecX

/-- Partial derivative `∂_y f` of a smooth function `f ∈ C^∞(E^2)`. -/
def partialY (f : C^∞⟮I₂, E²; ℝ⟯) : C^∞⟮I₂, E²; ℝ⟯ :=
  evalVectorField (mextDerivₗ I₂ 0 (SmoothForm.ofFunction f)) vecY

theorem partialX_def (f : C^∞⟮I₂, E²; ℝ⟯) :
    partialX f = evalVectorField (mextDerivₗ I₂ 0 (SmoothForm.ofFunction f)) vecX := by rfl

theorem partialY_def (f : C^∞⟮I₂, E²; ℝ⟯) :
    partialY f = evalVectorField (mextDerivₗ I₂ 0 (SmoothForm.ofFunction f)) vecY := by rfl

@[simp] theorem partialX_apply (f : C^∞⟮I₂, E²; ℝ⟯) (q : E²) :
    partialX f q = fderiv ℝ (f : E² → ℝ) q eX := by
  rw [partialX_def, evalVectorField_apply, degreeOneEquiv_mextDeriv_ofFunction,
    mvfderiv_eq_fderiv_apply, vecX_apply]

@[simp] theorem partialY_apply (f : C^∞⟮I₂, E²; ℝ⟯) (q : E²) :
    partialY f q = fderiv ℝ (f : E² → ℝ) q eY := by
  rw [partialY_def, evalVectorField_apply, degreeOneEquiv_mextDeriv_ofFunction,
    mvfderiv_eq_fderiv_apply, vecY_apply]

theorem partialX_eq_vectorFieldDerivation (f : C^∞⟮I₂, E²; ℝ⟯) :
    partialX f = vectorFieldDerivation vecX f := by
  ext q
  rw [vectorFieldDerivation_apply_apply, mvfderiv_eq_fderiv_apply, partialX_apply, vecX_apply]

theorem partialY_eq_vectorFieldDerivation (f : C^∞⟮I₂, E²; ℝ⟯) :
    partialY f = vectorFieldDerivation vecY f := by
  ext q
  rw [vectorFieldDerivation_apply_apply, mvfderiv_eq_fderiv_apply, partialY_apply, vecY_apply]

theorem mextDeriv_ofFunction_eq_coord (f : C^∞⟮I₂, E²; ℝ⟯) :
    mextDerivₗ I₂ 0 (SmoothForm.ofFunction f) = partialX f • dxForm + partialY f • dyForm := by
  rw [oneForm_eq_coord (mextDerivₗ I₂ 0 (SmoothForm.ofFunction f)), ← partialX_def f,
    ← partialY_def f]

@[simp] theorem partialX_zero : partialX 0 = 0 := by
  rw [partialX_eq_vectorFieldDerivation, map_zero]
@[simp] theorem partialY_zero : partialY 0 = 0 := by
  rw [partialY_eq_vectorFieldDerivation, map_zero]
@[simp] theorem partialX_one : partialX 1 = 0 := by
  ext q; rw [partialX_apply]; change fderiv ℝ (fun _ : E² ↦ (1 : ℝ)) q eX = 0; simp
@[simp] theorem partialY_one : partialY 1 = 0 := by
  ext q; rw [partialY_apply]; change fderiv ℝ (fun _ : E² ↦ (1 : ℝ)) q eY = 0; simp
@[simp] theorem partialX_add (f g : C^∞⟮I₂, E²; ℝ⟯) :
    partialX (f + g) = partialX f + partialX g := by
  simp only [partialX_eq_vectorFieldDerivation, map_add]
@[simp] theorem partialY_add (f g : C^∞⟮I₂, E²; ℝ⟯) :
    partialY (f + g) = partialY f + partialY g := by
  simp only [partialY_eq_vectorFieldDerivation, map_add]
@[simp] theorem partialX_neg (f : C^∞⟮I₂, E²; ℝ⟯) : partialX (-f) = -partialX f := by
  simp only [partialX_eq_vectorFieldDerivation, map_neg]
@[simp] theorem partialY_neg (f : C^∞⟮I₂, E²; ℝ⟯) : partialY (-f) = -partialY f := by
  simp only [partialY_eq_vectorFieldDerivation, map_neg]
@[simp] theorem partialX_sub (f g : C^∞⟮I₂, E²; ℝ⟯) :
    partialX (f - g) = partialX f - partialX g := by
  simp only [partialX_eq_vectorFieldDerivation, map_sub]
@[simp] theorem partialY_sub (f g : C^∞⟮I₂, E²; ℝ⟯) :
    partialY (f - g) = partialY f - partialY g := by
  simp only [partialY_eq_vectorFieldDerivation, map_sub]
@[simp] theorem partialX_smul (c : ℝ) (f : C^∞⟮I₂, E²; ℝ⟯) :
    partialX (c • f) = c • partialX f := by
  ext q; simp only [partialX_apply, ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul]
  change fderiv ℝ (c • (f : E² → ℝ)) q eX = _; rw [fderiv_const_smul_field]; rfl
@[simp] theorem partialY_smul (c : ℝ) (f : C^∞⟮I₂, E²; ℝ⟯) :
    partialY (c • f) = c • partialY f := by
  ext q; simp only [partialY_apply, ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul]
  change fderiv ℝ (c • (f : E² → ℝ)) q eY = _; rw [fderiv_const_smul_field]; rfl
@[simp] theorem partialX_mul (f g : C^∞⟮I₂, E²; ℝ⟯) :
    partialX (f * g) = f * partialX g + g * partialX f := by
  simp only [partialX_eq_vectorFieldDerivation, Derivation.leibniz, smul_eq_mul]
@[simp] theorem partialY_mul (f g : C^∞⟮I₂, E²; ℝ⟯) :
    partialY (f * g) = f * partialY g + g * partialY f := by
  simp only [partialY_eq_vectorFieldDerivation, Derivation.leibniz, smul_eq_mul]
@[simp] theorem partialX_constFun (c : ℝ) : partialX (constFun c) = 0 := by
  ext q; rw [partialX_apply]; change fderiv ℝ (fun _ : E² ↦ c) q eX = 0; simp
@[simp] theorem partialY_constFun (c : ℝ) : partialY (constFun c) = 0 := by
  ext q; rw [partialY_apply]; change fderiv ℝ (fun _ : E² ↦ c) q eY = 0; simp
@[simp] theorem partialX_coordX : partialX coordX = 1 := by
  ext q; rw [partialX_apply]; change fderiv ℝ (EuclideanSpace.proj 0) q eX = 1
  rw [ContinuousLinearMap.fderiv]; simp
@[simp] theorem partialX_coordY : partialX coordY = 0 := by
  ext q; rw [partialX_apply]; change fderiv ℝ (EuclideanSpace.proj 1) q eX = 0
  rw [ContinuousLinearMap.fderiv]; simp
@[simp] theorem partialY_coordX : partialY coordX = 0 := by
  ext q; rw [partialY_apply]; change fderiv ℝ (EuclideanSpace.proj 0) q eY = 0
  rw [ContinuousLinearMap.fderiv]; simp
@[simp] theorem partialY_coordY : partialY coordY = 1 := by
  ext q; rw [partialY_apply]; change fderiv ℝ (EuclideanSpace.proj 1) q eY = 1
  rw [ContinuousLinearMap.fderiv]; simp

/-- Schwarz symmetry of mixed second partial derivatives `∂_x ∂_y f = ∂_y ∂_x f` on `E^2`. -/
theorem partialX_partialY_comm (f : C^∞⟮I₂, E²; ℝ⟯) :
    partialX (partialY f) = partialY (partialX f) := by
  ext q
  have hfc : ContDiff ℝ ∞ (f : E² → ℝ) := f.contMDiff.contDiff
  have hdiff : DifferentiableAt ℝ (fderiv ℝ (f : E² → ℝ)) q :=
    ((hfc.fderiv_right (m := 1) (by simp)).differentiable (by simp)) q
  have hsym := (hfc.contDiffAt.isSymmSndFDerivAt (x := q) (by simp)).eq eX eY
  have h1 : fderiv ℝ (fun y ↦ fderiv ℝ (f : E² → ℝ) y eY) q eX =
      fderiv ℝ (fderiv ℝ (f : E² → ℝ)) q eX eY := by
    have hf := fderiv_clm_apply hdiff (differentiableAt_const eY)
    rw [fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add] at hf
    exact congrArg (fun L : E² →L[ℝ] ℝ ↦ L eX) hf
  have h2 : fderiv ℝ (fun y ↦ fderiv ℝ (f : E² → ℝ) y eX) q eY =
      fderiv ℝ (fderiv ℝ (f : E² → ℝ)) q eY eX := by
    have hf := fderiv_clm_apply hdiff (differentiableAt_const eX)
    rw [fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add] at hf
    exact congrArg (fun L : E² →L[ℝ] ℝ ↦ L eY) hf
  have heqY : (⇑(partialY f) : E² → ℝ) = fun y ↦ fderiv ℝ (f : E² → ℝ) y eY :=
    funext (partialY_apply f)
  have heqX : (⇑(partialX f) : E² → ℝ) = fun y ↦ fderiv ℝ (f : E² → ℝ) y eX :=
    funext (partialX_apply f)
  rw [partialX_apply, partialY_apply, heqY, heqX, h1, h2, hsym]

/-- A smooth function on `E^2` is constant if and only if both partial derivatives vanish. -/
theorem exists_const_iff_partialX_partialY_eq_zero (f : C^∞⟮I₂, E²; ℝ⟯) :
    (partialX f = 0 ∧ partialY f = 0) ↔ ∃ c : ℝ, f = constFun c := by
  refine ⟨fun ⟨hx, hy⟩ ↦ ⟨f 0, ?_⟩, fun ⟨c, hc⟩ ↦ by subst hc; simp⟩
  ext q
  have hdiff : Differentiable ℝ (f : E² → ℝ) := f.contMDiff.contDiff.differentiable (by simp)
  have hf0 : ∀ y : E², fderiv ℝ (f : E² → ℝ) y = 0 := fun y ↦ by
    ext v; have hfx : fderiv ℝ (f : E² → ℝ) y eX = 0 := by simpa using congrArg (· y) hx
    have hfy : fderiv ℝ (f : E² → ℝ) y eY = 0 := by simpa using congrArg (· y) hy
    rw [vec_eq_coord v, map_add, map_smul, map_smul, hfx, hfy, smul_zero, smul_zero, add_zero]; rfl
  exact is_const_of_fderiv_eq_zero hdiff hf0 q 0

@[simp] theorem covDerivOneForm_dxForm (W : 𝔛E²) :
    covDerivOneForm euclideanMetric2 W dxForm = 0 := by
  apply degreeOneEquiv.injective; ext q v
  rw [degreeOneEquiv_covDerivOneForm, sharpOneForm_dxForm, euclideanMetric2_apply]
  have hconn : euclideanMetric2.leviCivitaConnection vecX q (W q) = 0 := by
    rw [euclideanMetric2.leviCivitaConnection_apply_eq_of_apply_eq_inner euclideanMetric2_apply
        (vecX.contMDiff.mdifferentiableAt (by simp)) (W q),
      show (⇑vecX : E² → E²) = fun _ ↦ eX from funext vecX_apply,
      TauCeti.Manifold.leviCivitaConnection_const_model_space eX q]; rfl
  rw [hconn, inner_zero_left]; simp

@[simp] theorem covDerivOneForm_dyForm (W : 𝔛E²) :
    covDerivOneForm euclideanMetric2 W dyForm = 0 := by
  apply degreeOneEquiv.injective; ext q v
  rw [degreeOneEquiv_covDerivOneForm, sharpOneForm_dyForm, euclideanMetric2_apply]
  have hconn : euclideanMetric2.leviCivitaConnection vecY q (W q) = 0 := by
    rw [euclideanMetric2.leviCivitaConnection_apply_eq_of_apply_eq_inner euclideanMetric2_apply
        (vecY.contMDiff.mdifferentiableAt (by simp)) (W q),
      show (⇑vecY : E² → E²) = fun _ ↦ eY from funext vecY_apply,
      TauCeti.Manifold.leviCivitaConnection_const_model_space eY q]; rfl
  rw [hconn, inner_zero_left]; simp

/-- Coordinate basis `1`-form selector (`false ↦ dx`, `true ↦ dy`). -/
def planeBasisForm (b : Bool) : Ω¹E² := if b then dyForm else dxForm

@[simp] theorem planeBasisForm_false : planeBasisForm false = dxForm := by rfl
@[simp] theorem planeBasisForm_true : planeBasisForm true = dyForm := by rfl

/-- Coordinate basis partial derivative selector (`false ↦ ∂_x`, `true ↦ ∂_y`). -/
def planeBasisDeriv (b : Bool) (f : C^∞⟮I₂, E²; ℝ⟯) : C^∞⟮I₂, E²; ℝ⟯ :=
  if b then partialY f else partialX f

@[simp] theorem planeBasisDeriv_false (f : C^∞⟮I₂, E²; ℝ⟯) :
    planeBasisDeriv false f = partialX f := by rfl
@[simp] theorem planeBasisDeriv_true (f : C^∞⟮I₂, E²; ℝ⟯) :
    planeBasisDeriv true f = partialY f := by rfl

theorem evalForms_covDerivTensor_basis {k : ℕ} (W : 𝔛E²) (T : 𝒯E² k) (b : Fin k → Bool) :
    evalForms (covDerivTensor euclideanMetric2 W T) (fun j ↦ planeBasisForm (b j)) =
      vectorFieldDerivation W (evalForms T (fun j ↦ planeBasisForm (b j))) := by
  rw [evalForms_covDerivTensor]
  suffices hzero : ∀ i : Fin k,
      evalForms T (Function.update (fun j ↦ planeBasisForm (b j)) i
        (covDerivOneForm euclideanMetric2 W (planeBasisForm (b i)))) = 0 by
    simp [hzero]
  intro i
  have hci : covDerivOneForm euclideanMetric2 W (planeBasisForm (b i)) = 0 := by
    cases b i <;> simp
  ext q; rw [evalForms_apply, ContMDiffMap.coe_zero, Pi.zero_apply]
  exact (T q).map_coord_zero i (by simp [hci])

theorem evalForms_foulingObstruction_basis {k : ℕ} (T : 𝒯E² (k + 1)) (b : Fin (k + 2) → Bool) :
    evalForms (foulingObstruction euclideanMetric2 T) (fun j ↦ planeBasisForm (b j)) =
      (∑ i : Fin (k + 1),
        planeBasisDeriv (b i.succ)
          (evalForms T (Function.update (Fin.tail fun j ↦ planeBasisForm (b j)) i
            (planeBasisForm (b 0))))) -
        planeBasisDeriv (b 0) (evalForms T (Fin.tail fun j ↦ planeBasisForm (b j))) := by
  have hderiv : ∀ (b₀ : Bool) (β : Fin (k + 1) → Bool),
      evalForms (covDerivTensor euclideanMetric2
        (sharpOneForm euclideanMetric2 (planeBasisForm b₀)) T) (fun j ↦ planeBasisForm (β j)) =
        planeBasisDeriv b₀ (evalForms T (fun j ↦ planeBasisForm (β j))) := fun b₀ β ↦ by
    rw [evalForms_covDerivTensor_basis _ T β]
    cases b₀ <;> simp [partialX_eq_vectorFieldDerivation, partialY_eq_vectorFieldDerivation]
  rw [evalForms_foulingObstruction]; congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    let β : Fin (k + 1) → Bool := Function.update (Fin.tail b) i (b 0)
    have hβ : Function.update (Fin.tail fun j ↦ planeBasisForm (b j)) i (planeBasisForm (b 0)) =
        fun j ↦ planeBasisForm (β j) := by
      ext j; by_cases hji : j = i
      · subst hji; simp [β]
      · simp [β, hji, Fin.tail]
    rw [hβ, hderiv (b i.succ) β]
  · exact hderiv (b 0) (Fin.tail b)

/-- Coordinate representation of `X_H` on `T* E^2` for `H = (1 / 2)(p_x^2 + p_y^2) + V(x, y)`. -/
theorem hamiltonianSection_mechanicalHamiltonian_euclideanMetric2
    (V : C^∞⟮I₂, E²; ℝ⟯) (α : CotangentBundle I₂ E²) :
    hamiltonianSection (mechanicalHamiltonian euclideanMetric2 V) α =
      ((px α • eX + py α • eY : E²),
        -((partialX V α.proj • degreeOneEquiv dxForm α.proj +
          partialY V α.proj • degreeOneEquiv dyForm α.proj : TangentSpace I₂ α.proj →L[ℝ] ℝ))) := by
  have h1 : (hamiltonianSection (mechanicalHamiltonian euclideanMetric2 V) α :
      E² × (E² →L[ℝ] ℝ)).1 = px α • eX + py α • eY := by
    have hm := mfderiv_proj_hamiltonianSection_mechanical euclideanMetric2 V α
    rw [Bundle.mfderiv_proj] at hm; refine hm.trans ?_
    rw [euclideanMetric2_inverse_eq, ← px_apply, ← py_apply]
    exact congrArg₂ (· + ·) (congrArg (px α • ·) (vecX_apply α.proj))
      (congrArg (py α • ·) (vecY_apply α.proj))
  have h2 : (hamiltonianSection (mechanicalHamiltonian euclideanMetric2 V) α :
      E² × (E² →L[ℝ] ℝ)).2 =
      -((partialX V α.proj • degreeOneEquiv dxForm α.proj +
        partialY V α.proj • degreeOneEquiv dyForm α.proj : TangentSpace I₂ α.proj →L[ℝ] ℝ)) := by
    rw [hamiltonianSection_mechanicalHamiltonian]
    have hb : (hamiltonianSection (basicFunction V) α : E² × (E² →L[ℝ] ℝ)).2 =
        -((partialX V α.proj • degreeOneEquiv dxForm α.proj +
          partialY V α.proj • degreeOneEquiv dyForm α.proj : TangentSpace I₂ α.proj →L[ℝ] ℝ)) := by
      rw [hamiltonianSection_basicFunction_apply]; change -(mvfderiv I₂ V α.proj : E² →L[ℝ] ℝ) = _
      ext v
      have hm := congrArg (fun θ : Ω¹E² ↦ (degreeOneEquiv θ α.proj : E² →L[ℝ] ℝ) v)
        (mextDeriv_ofFunction_eq_coord V)
      rw [degreeOneEquiv_mextDeriv_ofFunction] at hm
      simpa [map_add, SmoothForm.degreeOneEquiv_smul_contMDiffMap] using congrArg Neg.neg hm
    have hk : (hamiltonianSection (kineticEnergy euclideanMetric2) α :
        E² × (E² →L[ℝ] ℝ)).2 = 0 := by
      ext u
      have hnd := (CotangentBundle.isSymplectic_symplecticForm
        (I := I₂) (M := E²)).isNondegenerate
      let wu : TangentSpace I₂c α := ContinuousLinearMap.inl ℝ E² (E² →L[ℝ] ℝ) u
      have hs := hnd.eval₂_hamiltonianVectorField (kineticEnergy euclideanMetric2) α wu
      rw [CotangentBundle.eval₂_symplecticForm, ← hamiltonianSection_apply] at hs
      let vK : E² × (E² →L[ℝ] ℝ) := hamiltonianSection (kineticEnergy euclideanMetric2) α
      let wuE : E² × (E² →L[ℝ] ℝ) := wu
      change strongDualCotangentSymplecticForm vK wuE = _ at hs
      rw [strongDualCotangentSymplecticForm_apply] at hs
      have hsl : wuE.2 vK.1 - vK.2 wuE.1 = -(vK.2 u) := by
        change (0 : E² →L[ℝ] ℝ) vK.1 - vK.2 u = -(vK.2 u); simp
      have hm0 : mvfderiv I₂c (kineticEnergy euclideanMetric2) α wu = 0 := by
        let p₀ : E² →L[ℝ] ℝ := α.2
        let gq : E² → CotangentBundle I₂ E² := fun q ↦ ⟨q, p₀⟩
        have hsy : ∀ q : E²,
            (trivializationAt E² (TangentSpace I₂) α.proj).symmL ℝ q =
              ContinuousLinearMap.id ℝ E² := fun q ↦ by
          ext v; change ((trivializationAt E² (TangentSpace I₂) α.proj).symmL ℝ q v : E²) = v
          rw [TangentBundle.symmL_model_space]; rfl
        have hext : ∀ q : E²,
            (extChartAt I₂c α (gq q)).2 = p₀ := fun q ↦ by
          rw [TauCeti.CotangentBundle.extChartAt_apply, hsy q]; rfl
        have hgq_sm : ContMDiffAt I₂ I₂c ∞ gq α.proj := by
          refine Bundle.contMDiffAt_totalSpace_iff.mpr ⟨contMDiffAt_id, ?_⟩
          exact (contMDiffAt_const (I := I₂) (I' := 𝓘(ℝ, E² →L[ℝ] ℝ))
            (c := p₀)).congr_of_eventuallyEq (Filter.Eventually.of_forall hext)
        have hcomp : HasMFDerivAt I₂ I₂c gq α.proj
            (ContinuousLinearMap.inl ℝ E² (E² →L[ℝ] ℝ)) := by
          refine ⟨hgq_sm.continuousAt, ?_⟩
          have hfd : HasFDerivAt (writtenInExtChartAt I₂ I₂c α.proj gq)
              (ContinuousLinearMap.inl ℝ E² (E² →L[ℝ] ℝ)) (extChartAt I₂ α.proj α.proj) := by
            refine ((hasFDerivAt_id _).prodMk (hasFDerivAt_const p₀ _)).congr_of_eventuallyEq
              (Filter.Eventually.of_forall fun q ↦ ?_)
            simp only [writtenInExtChartAt, Function.comp_apply, extChartAt_model_space_eq_id,
              PartialEquiv.refl_symm, PartialEquiv.refl_coe, id_eq]
            have hga : gq α.proj = α := rfl
            rw [hga]
            exact Prod.ext (by simp [gq]) (hext q)
          exact hfd.hasFDerivWithinAt
        have hd := ((kineticEnergy euclideanMetric2).contMDiff.mdifferentiableAt
          (by simp) (x := α)).hasMFDerivAt.comp α.proj hcomp
        have hc : ((kineticEnergy euclideanMetric2 : CotangentBundle I₂ E² → ℝ) ∘ gq) =
            fun _ ↦ kineticEnergy euclideanMetric2 α := funext fun q ↦ by
          change kineticEnergy euclideanMetric2 (gq q) = kineticEnergy euclideanMetric2 α
          rw [kineticEnergy_apply, kineticEnergy_apply, dualMetric_euclideanMetric2_apply,
            dualMetric_euclideanMetric2_apply]
          have hx : (gq q).2 (vecX q) = α.2 (vecX α.proj) := by
            change p₀ (vecX q : E²) = p₀ (vecX α.proj : E²); rw [vecX_apply, vecX_apply]
          have hy : (gq q).2 (vecY q) = α.2 (vecY α.proj) := by
            change p₀ (vecY q : E²) = p₀ (vecY α.proj : E²); rw [vecY_apply, vecY_apply]
          rw [hx, hy]
        have hd0 : HasMFDerivAt I₂ 𝓘(ℝ, ℝ) (kineticEnergy euclideanMetric2 ∘ gq) α.proj 0 :=
          hc ▸ hasMFDerivAt_const _ _
        exact DFunLike.congr_fun (hd.mfderiv.symm.trans hd0.mfderiv) u
      rw [hsl, hm0, neg_eq_zero] at hs; exact hs
    let vK : E² × (E² →L[ℝ] ℝ) := hamiltonianSection (kineticEnergy euclideanMetric2) α
    let vB : E² × (E² →L[ℝ] ℝ) := hamiltonianSection (basicFunction V) α
    change (vK + vB).2 = _; rw [Prod.snd_add]
    exact (congrArg (· + vB.2) hk).trans ((zero_add _).trans hb)
  exact Prod.ext h1 h2

end PlaneSetup

/-! ### Symmetric contravariant tensor representations on `E^2` -/

section PlaneSymmetricTensors

local notation "E²" => EuclideanSpace ℝ (Fin 2)
local notation "I₂" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
local notation "Ω¹E²" =>
  SmoothForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) ℝ 1
local notation "𝒯E²" =>
  ContravariantTensor 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))

private def basisMonomial {k : ℕ} (s : Finset (Fin k)) :
    ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ (E² →L[ℝ] ℝ)) ℝ :=
  (ContinuousMultilinearMap.mkPiRing ℝ (Fin k) (1 : ℝ)).compContinuousLinearMap
    fun j ↦ ContinuousLinearMap.apply ℝ ℝ (if j ∈ s then eY else eX)

private theorem basisMonomial_apply {k : ℕ} (s : Finset (Fin k)) (ξ : Fin k → (E² →L[ℝ] ℝ)) :
    basisMonomial s ξ = ∏ j : Fin k, if j ∈ s then ξ j eY else ξ j eX := by
  rw [basisMonomial, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiRing_apply, smul_eq_mul, mul_one]
  refine Finset.prod_congr rfl fun j _ ↦ ?_; by_cases hj : j ∈ s <;> simp [hj]

/-- Symmetric `(k, 0)`-tensor field on `E^2` whose basis value on a `k`-tuple with `m` copies of
`dy` and `k - m` copies of `dx` is `c m`. -/
def planeSymmTensor {k : ℕ} (c : Fin (k + 1) → C^∞⟮I₂, E²; ℝ⟯) : 𝒯E² k where
  toFun q := ∑ s : Finset (Fin k),
    c ⟨s.card, Nat.lt_succ_of_le (s.card_le_univ.trans_eq (Fintype.card_fin k))⟩ q •
      basisMonomial s
  contMDiff_eval α := by
    let ξq : E² → Fin k → (E² →L[ℝ] ℝ) := fun q i ↦ degreeOneEquiv (α i) q
    have hsum : (fun q : E² ↦ (∑ s : Finset (Fin k),
        c ⟨s.card, Nat.lt_succ_of_le (s.card_le_univ.trans_eq (Fintype.card_fin k))⟩ q •
          basisMonomial s) (ξq q)) =
        fun q ↦ ∑ s : Finset (Fin k),
          c ⟨s.card, Nat.lt_succ_of_le (s.card_le_univ.trans_eq (Fintype.card_fin k))⟩ q *
            ∏ j : Fin k, (if j ∈ s then evalVectorField (α j) vecY
              else evalVectorField (α j) vecX) q := funext fun q ↦ by
      rw [_root_.sum_apply]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [_root_.smul_apply, smul_eq_mul, basisMonomial_apply]
      congr 1; refine Finset.prod_congr rfl fun j _ ↦ ?_
      by_cases hj : j ∈ s
      · simp only [hj, ↓reduceIte, ξq, evalVectorField_apply]
        exact congrArg (degreeOneEquiv (α j) q) (vecY_apply q).symm
      · simp only [hj, ↓reduceIte, ξq, evalVectorField_apply]
        exact congrArg (degreeOneEquiv (α j) q) (vecX_apply q).symm
    change ContMDiff I₂ 𝓘(ℝ, ℝ) ∞ (fun q : E² ↦ (∑ s : Finset (Fin k),
      c ⟨s.card, Nat.lt_succ_of_le (s.card_le_univ.trans_eq (Fintype.card_fin k))⟩ q •
        basisMonomial s) (ξq q))
    rw [hsum]
    refine ContMDiff.sum fun s _ ↦
      (c ⟨s.card, Nat.lt_succ_of_le
        (s.card_le_univ.trans_eq (Fintype.card_fin k))⟩).contMDiff.mul
        (ContMDiff.prod fun j _ ↦ ?_)
    by_cases hj : j ∈ s <;> simp [hj, ContMDiffMap.contMDiff]

theorem planeSymmTensor_apply {k : ℕ} (c : Fin (k + 1) → C^∞⟮I₂, E²; ℝ⟯) (q : E²)
    (ξ : Fin k → TangentSpace I₂ q →L[ℝ] ℝ) :
    planeSymmTensor c q ξ =
      ∑ s : Finset (Fin k),
        c ⟨s.card, Nat.lt_succ_of_le (s.card_le_univ.trans_eq (Fintype.card_fin k))⟩ q *
          ∏ j : Fin k, if j ∈ s then ξ j (vecY q) else ξ j (vecX q) := by
  let ξE : Fin k → (E² →L[ℝ] ℝ) := ξ
  change (∑ s : Finset (Fin k),
    c ⟨s.card, Nat.lt_succ_of_le (s.card_le_univ.trans_eq (Fintype.card_fin k))⟩ q •
      basisMonomial s) ξE = _
  rw [_root_.sum_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [_root_.smul_apply, smul_eq_mul, basisMonomial_apply]
  congr 1; refine Finset.prod_congr rfl fun j _ ↦ ?_
  by_cases hj : j ∈ s
  · simp only [hj, ↓reduceIte]; exact congrArg (ξE j) (vecY_apply q).symm
  · simp only [hj, ↓reduceIte]; exact congrArg (ξE j) (vecX_apply q).symm

/-- Every `planeSymmTensor c` is symmetric. -/
theorem isSymmetric_planeSymmTensor {k : ℕ} (c : Fin (k + 1) → C^∞⟮I₂, E²; ℝ⟯) :
    (planeSymmTensor c).IsSymmetric := by
  rw [isSymmetric_iff]; intro q σ ξ; rw [planeSymmTensor_apply, planeSymmTensor_apply]
  refine (Finset.sum_bij (fun s _ ↦ s.map σ.symm.toEmbedding)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Finset.map_injective _ h)
    (fun s _ ↦ ⟨s.map σ.toEmbedding, Finset.mem_univ _, by ext j; simp⟩) fun s _ ↦ ?_).symm
  have hcard : (s.map σ.symm.toEmbedding).card = s.card := Finset.card_map _
  congr 1
  · simp [hcard]
  · refine (Equiv.prod_comp σ fun j ↦
        if j ∈ s then ξ j (vecY q) else ξ j (vecX q)).symm.trans
      (Finset.prod_congr rfl fun j _ ↦ ?_)
    have hmem : σ j ∈ s ↔ j ∈ s.map σ.symm.toEmbedding := by simp
    by_cases hj : j ∈ s.map σ.symm.toEmbedding
    · simp [hmem.mpr hj]
    · simp [mt hmem.mp hj]

@[simp] theorem evalForms_planeSymmTensor_basis {k : ℕ} (c : Fin (k + 1) → C^∞⟮I₂, E²; ℝ⟯)
    (b : Fin k → Bool) :
    evalForms (planeSymmTensor c) (fun j ↦ planeBasisForm (b j)) =
      c ⟨(Finset.univ.filter (fun j ↦ b j = true)).card,
        Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans_eq (Fintype.card_fin k))⟩ := by
  let s₀ : Finset (Fin k) := Finset.univ.filter (fun j ↦ b j = true)
  ext q; rw [evalForms_apply, planeSymmTensor_apply]
  have hterm : ∀ s : Finset (Fin k),
      (∏ j : Fin k, if j ∈ s then degreeOneEquiv (planeBasisForm (b j)) q (vecY q)
        else degreeOneEquiv (planeBasisForm (b j)) q (vecX q)) =
        if s = s₀ then 1 else 0 := fun s ↦ by
    by_cases hs : s = s₀
    · subst hs; simp only [↓reduceIte]
      refine Finset.prod_eq_one fun j _ ↦ ?_
      cases hbj : b j <;> simp only [s₀, Finset.mem_filter, Finset.mem_univ, true_and, hbj,
        Bool.false_eq_true, ↓reduceIte, planeBasisForm_false, planeBasisForm_true,
        degreeOneEquiv_dxForm_apply, degreeOneEquiv_dyForm_apply, proj_zero_vecX, proj_one_vecY]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hs]
      have hex : ∃ j : Fin k, ¬ (j ∈ s ↔ j ∈ s₀) := by
        by_contra h; push Not at h; exact hs (Finset.ext h)
      obtain ⟨j, hj⟩ := hex
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      cases hbj : b j <;> simp only [s₀, Finset.mem_filter, Finset.mem_univ, true_and, hbj,
        Bool.false_eq_true, iff_false, iff_true, not_not] at hj ⊢ <;>
        simp only [hj, ↓reduceIte, planeBasisForm_false, planeBasisForm_true,
          degreeOneEquiv_dxForm_apply, degreeOneEquiv_dyForm_apply, proj_zero_vecY, proj_one_vecX]
  simp_rw [hterm, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]; rfl

private theorem evalForms_eq_of_eq_on_basis {k : ℕ} {S T : 𝒯E² k}
    (h : ∀ b : Fin k → Bool,
      evalForms S (fun j ↦ planeBasisForm (b j)) = evalForms T (fun j ↦ planeBasisForm (b j))) :
    S = T := by
  rw [ext_evalForms]
  suffices hrec : ∀ n ≤ k, ∀ α : Fin k → Ω¹E²,
      (∀ j : Fin k, n ≤ j.val → ∃ b : Bool, α j = planeBasisForm b) →
      evalForms S α = evalForms T α from
    fun α ↦ hrec k le_rfl α fun j hj ↦ absurd j.isLt (by omega)
  intro n; induction n with
  | zero =>
    intro _ α hα; choose b hb using fun j ↦ hα j (Nat.zero_le _)
    rw [show α = fun j ↦ planeBasisForm (b j) from funext hb]; exact h b
  | succ m ih =>
    intro hm α hα; let j₀ : Fin k := ⟨m, hm⟩
    have hex : α j₀ = evalVectorField (α j₀) vecX • dxForm +
        evalVectorField (α j₀) vecY • dyForm := oneForm_eq_coord (α j₀)
    have hupd : Function.update α j₀ (α j₀) = α := Function.update_eq_self j₀ α
    have hs : ∀ U : 𝒯E² k, evalForms U α =
        evalVectorField (α j₀) vecX * evalForms U (Function.update α j₀ dxForm) +
          evalVectorField (α j₀) vecY * evalForms U (Function.update α j₀ dyForm) := fun U ↦ by
      conv_lhs => rw [← hupd, hex]
      rw [evalForms_update_add, evalForms_update_smul_contMDiffMap,
        evalForms_update_smul_contMDiffMap]
    have h1 : ∀ j : Fin k, m ≤ j.val →
        ∃ b : Bool, Function.update α j₀ dxForm j = planeBasisForm b := fun j hj ↦ by
      by_cases hjj : j = j₀
      · subst hjj; exact ⟨false, by simp⟩
      · rw [Function.update_of_ne hjj]
        exact hα j (by have : j.val ≠ m := fun heq ↦ hjj (Fin.ext heq); omega)
    have h2 : ∀ j : Fin k, m ≤ j.val →
        ∃ b : Bool, Function.update α j₀ dyForm j = planeBasisForm b := fun j hj ↦ by
      by_cases hjj : j = j₀
      · subst hjj; exact ⟨true, by simp⟩
      · rw [Function.update_of_ne hjj]
        exact hα j (by have : j.val ≠ m := fun heq ↦ hjj (Fin.ext heq); omega)
    rw [hs S, hs T, ih (by omega) _ h1, ih (by omega) _ h2]

private theorem card_filter_canonBool {k : ℕ} (m : Fin (k + 1)) :
    (Finset.univ.filter (fun j : Fin k ↦ decide (j.val < m.val) = true)).card = m.val := by
  have h : Finset.univ.filter (fun j : Fin k ↦ decide (j.val < m.val) = true) =
      Finset.attachFin (Finset.range m.val) fun _ hx ↦
        (Finset.mem_range.mp hx).trans_le (Nat.le_of_lt_succ m.isLt) := by
    ext j; simp [Finset.mem_attachFin]
  rw [h, Finset.card_attachFin, Finset.card_range]

/-- Every symmetric `(k, 0)`-tensor field on `E^2` equals `planeSymmTensor c` for its canonical
basis coefficients `c`. -/
theorem eq_planeSymmTensor_of_isSymmetric {k : ℕ} {T : 𝒯E² k} (hT : T.IsSymmetric) :
    T = planeSymmTensor fun m : Fin (k + 1) ↦
      evalForms T (fun j : Fin k ↦ planeBasisForm (decide (j.val < m.val))) := by
  apply evalForms_eq_of_eq_on_basis; intro b; rw [evalForms_planeSymmTensor_basis]
  let s : Finset (Fin k) := Finset.univ.filter (fun j ↦ b j = true)
  let m : Fin (k + 1) :=
    ⟨s.card, Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans_eq (Fintype.card_fin k))⟩
  let t : Finset (Fin k) := Finset.univ.filter (fun j ↦ j.val < m.val)
  have ht_card : t.card = s.card := by
    simpa [t] using card_filter_canonBool m
  have e₁ : {j : Fin k // j ∈ t} ≃ {j : Fin k // j ∈ s} :=
    Fintype.equivOfCardEq (by simp [ht_card])
  have e₂ : {j : Fin k // j ∉ t} ≃ {j : Fin k // j ∉ s} :=
    Fintype.equivOfCardEq (by
      have hct : Fintype.card {j : Fin k // j ∉ t} = tᶜ.card := by
        rw [Fintype.card_subtype]; congr 1; ext j; simp
      have hcs : Fintype.card {j : Fin k // j ∉ s} = sᶜ.card := by
        rw [Fintype.card_subtype]; congr 1; ext j; simp
      rw [hct, hcs, Finset.card_compl, Finset.card_compl, Fintype.card_fin, ht_card])
  let σ : Equiv.Perm (Fin k) :=
    (Equiv.sumCompl (· ∈ t)).symm.trans ((Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl (· ∈ s)))
  have hσ : (fun j ↦ planeBasisForm (b j)) ∘ σ =
      fun j : Fin k ↦ planeBasisForm (decide (j.val < m.val)) := by
    funext j; change planeBasisForm (b (σ j)) = _
    by_cases hj : j ∈ t
    · have hj' : j.val < m.val := by simpa [t] using hj
      have hmem : σ j ∈ s := by
        have hsum : (Equiv.sumCompl (· ∈ t)).symm j = Sum.inl ⟨j, hj⟩ :=
          (Equiv.sumCompl (· ∈ t)).injective (by simp)
        simp [σ, hsum]
      simp [hj', show b (σ j) = true from by simpa [s] using hmem]
    · have hj' : ¬ j.val < m.val := by simpa [t] using hj
      have hnmem : σ j ∉ s := by
        have hsum : (Equiv.sumCompl (· ∈ t)).symm j = Sum.inr ⟨j, hj⟩ :=
          (Equiv.sumCompl (· ∈ t)).injective (by simp)
        simpa [σ, hsum] using (e₂ ⟨j, hj⟩).2
      have hdx : b (σ j) = false := by
        cases hbj : b (σ j)
        · rfl
        · exact absurd (by simp [s, hbj]) hnmem
      simp [hj', hdx]
  rw [← (isSymmetric_iff_evalForms T).mp hT σ (fun j ↦ planeBasisForm (b j)), hσ]

/-- Coefficients of `planeSymmTensor` are uniquely determined. -/
theorem planeSymmTensor_inj {k : ℕ} {c c' : Fin (k + 1) → C^∞⟮I₂, E²; ℝ⟯}
    (h : planeSymmTensor c = planeSymmTensor c') : c = c' := by
  funext m; let b : Fin k → Bool := fun j ↦ decide (j.val < m.val)
  have hev := congrArg (fun T : 𝒯E² k ↦ evalForms T (fun j ↦ planeBasisForm (b j))) h
  rw [evalForms_planeSymmTensor_basis, evalForms_planeSymmTensor_basis] at hev
  have hm : (⟨(Finset.univ.filter (fun j : Fin k ↦ b j = true)).card,
      Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans_eq (Fintype.card_fin k))⟩ :
      Fin (k + 1)) = m := Fin.ext (card_filter_canonBool m)
  simpa [hm] using hev

/-- Degree-2 symmetric `(2, 0)`-tensor field
`A₁ ∂_x⊗∂_x + B₁ (∂_x⊗∂_y + ∂_y⊗∂_x) + C₁ ∂_y⊗∂_y` on `E^2`. -/
def planeSymmTensor1 (A₁ B₁ C₁ : C^∞⟮I₂, E²; ℝ⟯) : 𝒯E² 2 :=
  planeSymmTensor ![A₁, B₁, C₁]

/-- Degree-3 symmetric `(3, 0)`-tensor field with coefficients `(A₂, B₂, C₂, D₂)` on `E^2`. -/
def planeSymmTensor2 (A₂ B₂ C₂ D₂ : C^∞⟮I₂, E²; ℝ⟯) : 𝒯E² 3 :=
  planeSymmTensor ![A₂, B₂, C₂, D₂]

/-- Degree-4 symmetric `(4, 0)`-tensor field with coefficients `(A₃, B₃, C₃, D₃, F₃)` on `E^2`. -/
def planeSymmTensor3 (A₃ B₃ C₃ D₃ F₃ : C^∞⟮I₂, E²; ℝ⟯) : 𝒯E² 4 :=
  planeSymmTensor ![A₃, B₃, C₃, D₃, F₃]

theorem planeSymmTensor1_def (A₁ B₁ C₁ : C^∞⟮I₂, E²; ℝ⟯) :
    planeSymmTensor1 A₁ B₁ C₁ = planeSymmTensor ![A₁, B₁, C₁] := by rfl
theorem planeSymmTensor2_def (A₂ B₂ C₂ D₂ : C^∞⟮I₂, E²; ℝ⟯) :
    planeSymmTensor2 A₂ B₂ C₂ D₂ = planeSymmTensor ![A₂, B₂, C₂, D₂] := by rfl
theorem planeSymmTensor3_def (A₃ B₃ C₃ D₃ F₃ : C^∞⟮I₂, E²; ℝ⟯) :
    planeSymmTensor3 A₃ B₃ C₃ D₃ F₃ = planeSymmTensor ![A₃, B₃, C₃, D₃, F₃] := by rfl

theorem isSymmetric_planeSymmTensor1 (A₁ B₁ C₁ : C^∞⟮I₂, E²; ℝ⟯) :
    (planeSymmTensor1 A₁ B₁ C₁).IsSymmetric := isSymmetric_planeSymmTensor _
theorem isSymmetric_planeSymmTensor2 (A₂ B₂ C₂ D₂ : C^∞⟮I₂, E²; ℝ⟯) :
    (planeSymmTensor2 A₂ B₂ C₂ D₂).IsSymmetric := isSymmetric_planeSymmTensor _
theorem isSymmetric_planeSymmTensor3 (A₃ B₃ C₃ D₃ F₃ : C^∞⟮I₂, E²; ℝ⟯) :
    (planeSymmTensor3 A₃ B₃ C₃ D₃ F₃).IsSymmetric := isSymmetric_planeSymmTensor _

/-- General evaluation formula on `Bool` basis tuples for `planeSymmTensor`. -/
theorem evalForms_planeSymmTensor_tuple {k : ℕ} (c : Fin (k + 1) → C^∞⟮I₂, E²; ℝ⟯)
    (b : Fin k → Bool) (α : Fin k → Ω¹E²) (hα : α = fun j ↦ planeBasisForm (b j))
    (m : Fin (k + 1)) (hm : (Finset.univ.filter (fun j ↦ b j = true)).card = m.val) :
    evalForms (planeSymmTensor c) α = c m := by
  subst hα; rw [evalForms_planeSymmTensor_basis]; congr 1; exact Fin.ext hm

private theorem planeSymmTensor_eq_iff {k : ℕ} {T : 𝒯E² k} (hT : T.IsSymmetric)
    (c : Fin (k + 1) → C^∞⟮I₂, E²; ℝ⟯) :
    T = planeSymmTensor c ↔
      ∀ m : Fin (k + 1),
        c m = evalForms T (fun j : Fin k ↦ planeBasisForm (decide (j.val < m.val))) := by
  refine ⟨fun h m ↦ ?_, fun h ↦ ?_⟩
  · subst h; rw [evalForms_planeSymmTensor_basis]
    congr 1; exact (Fin.ext (card_filter_canonBool m)).symm
  · rw [eq_planeSymmTensor_of_isSymmetric hT]; congr 1; funext m; exact (h m).symm

/-- Representation of an arbitrary `(1, 0)`-tensor field on `E^2` in `(∂_x, ∂_y)`. -/
theorem eq_planeVectorField (T₀ : 𝒯E² 1) :
    T₀ = ofVectorField (evalForms T₀ ![dxForm] • vecX + evalForms T₀ ![dyForm] • vecY) := by
  apply evalForms_eq_of_eq_on_basis; intro b; cases hb0 : b 0
  · rw [show (fun j : Fin 1 ↦ planeBasisForm (b j)) = ![dxForm] from funext fun i ↦ by
      fin_cases i; simp [hb0]]; ext q; simp
  · rw [show (fun j : Fin 1 ↦ planeBasisForm (b j)) = ![dyForm] from funext fun i ↦ by
      fin_cases i; simp [hb0]]; ext q; simp

/-- Unique coordinate representation of an arbitrary symmetric `(2, 0)`-tensor field on `E^2`. -/
theorem exists_unique_planeSymmTensor1 {T₁ : 𝒯E² 2} (hT₁ : T₁.IsSymmetric) :
    ∃! p : C^∞⟮I₂, E²; ℝ⟯ × C^∞⟮I₂, E²; ℝ⟯ × C^∞⟮I₂, E²; ℝ⟯,
      T₁ = planeSymmTensor1 p.1 p.2.1 p.2.2 := by
  refine ⟨(evalForms T₁ ![dxForm, dxForm], evalForms T₁ ![dyForm, dxForm],
      evalForms T₁ ![dyForm, dyForm]), ?_, ?_⟩
  · dsimp only; rw [planeSymmTensor1_def, planeSymmTensor_eq_iff hT₁]
    intro m; fin_cases m <;> exact congrArg (evalForms T₁) (funext fun j ↦ by fin_cases j <;> rfl)
  · rintro ⟨A, B, C⟩ hABC; rw [planeSymmTensor1_def, planeSymmTensor_eq_iff hT₁] at hABC
    exact Prod.ext
      ((hABC 0).trans (congrArg (evalForms T₁) (funext fun j ↦ by fin_cases j <;> rfl)))
      (Prod.ext
        ((hABC 1).trans (congrArg (evalForms T₁) (funext fun j ↦ by fin_cases j <;> rfl)))
        ((hABC 2).trans (congrArg (evalForms T₁) (funext fun j ↦ by fin_cases j <;> rfl))))

/-- Unique coordinate representation of an arbitrary symmetric `(3, 0)`-tensor field on `E^2`. -/
theorem exists_unique_planeSymmTensor2 {T₂ : 𝒯E² 3} (hT₂ : T₂.IsSymmetric) :
    ∃! p : C^∞⟮I₂, E²; ℝ⟯ × C^∞⟮I₂, E²; ℝ⟯ × C^∞⟮I₂, E²; ℝ⟯ × C^∞⟮I₂, E²; ℝ⟯,
      T₂ = planeSymmTensor2 p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  refine ⟨(evalForms T₂ ![dxForm, dxForm, dxForm], evalForms T₂ ![dyForm, dxForm, dxForm],
      evalForms T₂ ![dyForm, dyForm, dxForm], evalForms T₂ ![dyForm, dyForm, dyForm]), ?_, ?_⟩
  · dsimp only; rw [planeSymmTensor2_def, planeSymmTensor_eq_iff hT₂]
    intro m; fin_cases m <;> exact congrArg (evalForms T₂) (funext fun j ↦ by fin_cases j <;> rfl)
  · rintro ⟨A, B, C, D⟩ hABCD; rw [planeSymmTensor2_def, planeSymmTensor_eq_iff hT₂] at hABCD
    exact Prod.ext
      ((hABCD 0).trans (congrArg (evalForms T₂) (funext fun j ↦ by fin_cases j <;> rfl)))
      (Prod.ext
        ((hABCD 1).trans (congrArg (evalForms T₂) (funext fun j ↦ by fin_cases j <;> rfl)))
        (Prod.ext
          ((hABCD 2).trans (congrArg (evalForms T₂) (funext fun j ↦ by fin_cases j <;> rfl)))
          ((hABCD 3).trans (congrArg (evalForms T₂) (funext fun j ↦ by fin_cases j <;> rfl)))))

/-- Unique coordinate representation of an arbitrary symmetric `(4, 0)`-tensor field on `E^2`. -/
theorem exists_unique_planeSymmTensor3 {T₃ : 𝒯E² 4} (hT₃ : T₃.IsSymmetric) :
    ∃! p : C^∞⟮I₂, E²; ℝ⟯ × C^∞⟮I₂, E²; ℝ⟯ × C^∞⟮I₂, E²; ℝ⟯ ×
        C^∞⟮I₂, E²; ℝ⟯ × C^∞⟮I₂, E²; ℝ⟯,
      T₃ = planeSymmTensor3 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
  refine ⟨(evalForms T₃ ![dxForm, dxForm, dxForm, dxForm],
      evalForms T₃ ![dyForm, dxForm, dxForm, dxForm],
      evalForms T₃ ![dyForm, dyForm, dxForm, dxForm],
      evalForms T₃ ![dyForm, dyForm, dyForm, dxForm],
      evalForms T₃ ![dyForm, dyForm, dyForm, dyForm]), ?_, ?_⟩
  · dsimp only; rw [planeSymmTensor3_def, planeSymmTensor_eq_iff hT₃]
    intro m; fin_cases m <;> exact congrArg (evalForms T₃) (funext fun j ↦ by fin_cases j <;> rfl)
  · rintro ⟨A, B, C, D, F⟩ hABCDF; rw [planeSymmTensor3_def, planeSymmTensor_eq_iff hT₃] at hABCDF
    exact Prod.ext
      ((hABCDF 0).trans (congrArg (evalForms T₃) (funext fun j ↦ by fin_cases j <;> rfl)))
      (Prod.ext
        ((hABCDF 1).trans (congrArg (evalForms T₃) (funext fun j ↦ by fin_cases j <;> rfl)))
        (Prod.ext
          ((hABCDF 2).trans (congrArg (evalForms T₃) (funext fun j ↦ by fin_cases j <;> rfl)))
          (Prod.ext
            ((hABCDF 3).trans (congrArg (evalForms T₃) (funext fun j ↦ by fin_cases j <;> rfl)))
            ((hABCDF 4).trans (congrArg (evalForms T₃) (funext fun j ↦ by fin_cases j <;> rfl))))))

end PlaneSymmetricTensors

end Papers.arxiv_2607_17407
