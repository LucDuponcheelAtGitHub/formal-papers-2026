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

public import Papers.arxiv_2607_17407.TwoSphere

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.GroupTheory.Perm.Fin

/-!
# Two-Sphere Symmetric Tensor Basis and Covariant Calculus Helpers

This module develops the canonical symmetric `(k, 0)`-tensor basis on `uS2 = (0, π) × ℝ ⊂ S²`
with round metric `gS2 = dθ² + sin² θ dφ²`, coordinate calculus, and covariant derivative
machinery supporting Sections 6.1–6.3 (`ReebCosy.tex`, lines 1268–1435, `arXiv:2607.17407v2`):

1. **Coordinate frame and calculus**: `sphereBasisForm`, `sphereBasisVf`, `partialTheta` /
   `partialPhi` linearity and Leibniz rules, Schwarz symmetry `partialTheta_partialPhi_comm`, and
   constancy characterization `partialTheta_eq_zero_and_partialPhi_eq_zero_iff_exists_const`.
2. **Symmetric tensor basis `sphereSymmTensor`, `sphereSymmTensor1/2/3`**: `sphere_ext_evalForms`,
   `evalForms_sphereSymmTensor_basis`, and unique representations
   `exists_unique_sphereSymmTensor{1,2,3}` plus `eq_sphereVectorField`.
3. **Covariant derivative & ODE helpers**: general symmetric-basis formulas
   `evalForms_covDeriv_{dθ,dφ}_symm`, `evalForms_foulingObstruction_sphereBasis`, ODE integrator
   `eq_const_div_sin_pow_of_ode`, and `(pθ, pφ)` bundle-map helpers (`pθ_bundleMapOverId_apply`,
   `pφ_bundleMapOverId_apply`, `sphereSymmTensor_repeat{1,3}`).

## Source correspondence

- `ReebCosy.tex` (`arXiv:2607.17407v2`): Section 6 infrastructure
  supporting Sections 6.1–6.3 (lines 1268–1435); obstruction characterizations and polynomial
  fouling-map theorems live in `TwoSphereSystems.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_17407

open Bundle Filter Function Set Manifold TauCeti VectorField
open SmoothForm (degreeOneEquiv degreeOneEquiv_mextDeriv_ofFunction evalVectorField
  evalVectorField_apply degreeOneEquiv_apply_apply_vec isClosed_iff_mextDerivₗ_eq_zero
  isClosed_mextDerivₗ)
open ContravariantTensor (ext_evalForms isSymmetric_iff isSymmetric_iff_evalForms
  isSymmetric_of_le_one)
open ContMDiffSection (vectorFieldDerivation_apply_apply)
open scoped ContDiff Manifold Topology

section SphereBasisAndCalculus

local notation "I_S2" => 𝓘(ℝ, ℝ × ℝ)
local notation "𝔛S2" =>
  Cₛ^∞⟮𝓘(ℝ, ℝ × ℝ); ℝ × ℝ, (TangentSpace 𝓘(ℝ, ℝ × ℝ) : uS2 → Type _)⟯
local notation "Ω¹S2" => SmoothForm 𝓘(ℝ, ℝ × ℝ) uS2 ℝ 1
local notation "𝒯S2" => ContravariantTensor 𝓘(ℝ, ℝ × ℝ) uS2

/-- Constant smooth function `q ↦ c` on `uS2`. -/
def constSphere (c : ℝ) : C^∞⟮I_S2, uS2; ℝ⟯ := ⟨fun _ ↦ c, contMDiff_const⟩

theorem constSphere_def (c : ℝ) : constSphere c = ⟨fun _ ↦ c, contMDiff_const⟩ := by rfl

@[simp] theorem constSphere_apply (c : ℝ) (q : uS2) : constSphere c q = c := by rfl

/-- Smooth reciprocal `1 / sin⁴ θ` on `uS2`. -/
def invSinSqSq : C^∞⟮I_S2, uS2; ℝ⟯ := invSinSq * invSinSq

theorem invSinSqSq_def : invSinSqSq = invSinSq * invSinSq := by rfl

@[simp] theorem invSinSqSq_apply (q : uS2) : invSinSqSq q = (Real.sin q.1.1 ^ 4)⁻¹ := by
  rw [invSinSqSq_def, ContMDiffMap.coe_mul, Pi.mul_apply, invSinSq_apply, ← mul_inv]
  congr 1; ring

/-- Smooth cotangent basis `1`-form selector (`false ↦ dθ`, `true ↦ dφ`) on `uS2`. -/
def sphereBasisForm (b : Bool) : Ω¹S2 := if b then dφ else dθ

@[simp] theorem sphereBasisForm_false : sphereBasisForm false = dθ := by rfl
@[simp] theorem sphereBasisForm_true : sphereBasisForm true = dφ := by rfl

/-- Coordinate basis vector field selector (`false ↦ ∂_θ`, `true ↦ ∂_φ`) on `uS2`. -/
def sphereBasisVf (b : Bool) : 𝔛S2 := if b then dφVf else dθVf

@[simp] theorem sphereBasisVf_false : sphereBasisVf false = dθVf := by rfl
@[simp] theorem sphereBasisVf_true : sphereBasisVf true = dφVf := by rfl

/-- Coordinate basis partial derivative selector (`false ↦ ∂_θ`, `true ↦ ∂_φ`) on `uS2`. -/
def sphereBasisDeriv (b : Bool) (f : uS2 → ℝ) (q : uS2) : ℝ :=
  if b then partialPhi f q else partialTheta f q

@[simp] theorem sphereBasisDeriv_false (f : uS2 → ℝ) (q : uS2) :
    sphereBasisDeriv false f q = partialTheta f q := by rfl

@[simp] theorem sphereBasisDeriv_true (f : uS2 → ℝ) (q : uS2) :
    sphereBasisDeriv true f q = partialPhi f q := by rfl

theorem evalVectorField_dθ_sphereBasisVf (b : Bool) (q : uS2) :
    evalVectorField dθ (sphereBasisVf b) q = if b then 0 else 1 := by
  cases b <;> simp

theorem evalVectorField_dφ_sphereBasisVf (b : Bool) (q : uS2) :
    evalVectorField dφ (sphereBasisVf b) q = if b then 1 else 0 := by
  cases b <;> simp

theorem sphereBasisVf_apply (b : Bool) (q : uS2) :
    (sphereBasisVf b q : ℝ × ℝ) = if b then (0, 1) else (1, 0) := by
  cases b
  · exact dθ_vf_apply q
  · exact dφ_vf_apply q

theorem partialTheta_add {f₁ f₂ : uS2 → ℝ} (hf₁ : MDifferentiable I_S2 𝓘(ℝ, ℝ) f₁)
    (hf₂ : MDifferentiable I_S2 𝓘(ℝ, ℝ) f₂) (q : uS2) :
    partialTheta (fun y ↦ f₁ y + f₂ y) q = partialTheta f₁ q + partialTheta f₂ q := by
  have hθ : q.1.1 ∈ Ioo 0 Real.pi := (mem_U_S2_iff _).mp q.2
  have h1 := (hasDerivAt_theta_slice hf₁ hθ (φ := q.1.2)).add
    (hasDerivAt_theta_slice hf₂ hθ (φ := q.1.2))
  have heq : (fun t : ℝ ↦
      (if ht : t ∈ Ioo 0 Real.pi then f₁ ⟨(t, q.1.2), (mem_U_S2_iff _).mpr ht⟩ else 0) +
      (if ht : t ∈ Ioo 0 Real.pi then f₂ ⟨(t, q.1.2), (mem_U_S2_iff _).mpr ht⟩ else 0)) =
      fun t : ℝ ↦
        if ht : t ∈ Ioo 0 Real.pi then f₁ ⟨(t, q.1.2), (mem_U_S2_iff _).mpr ht⟩ +
          f₂ ⟨(t, q.1.2), (mem_U_S2_iff _).mpr ht⟩ else 0 := by
    funext t; split_ifs <;> simp
  exact (hasDerivAt_theta_slice (hf₁.add hf₂) hθ (φ := q.1.2)).unique (heq ▸ h1)

theorem partialTheta_sub {f₁ f₂ : uS2 → ℝ} (hf₁ : MDifferentiable I_S2 𝓘(ℝ, ℝ) f₁)
    (hf₂ : MDifferentiable I_S2 𝓘(ℝ, ℝ) f₂) (q : uS2) :
    partialTheta (fun y ↦ f₁ y - f₂ y) q = partialTheta f₁ q - partialTheta f₂ q := by
  have hθ : q.1.1 ∈ Ioo 0 Real.pi := (mem_U_S2_iff _).mp q.2
  have h1 := (hasDerivAt_theta_slice hf₁ hθ (φ := q.1.2)).sub
    (hasDerivAt_theta_slice hf₂ hθ (φ := q.1.2))
  have heq : (fun t : ℝ ↦
      (if ht : t ∈ Ioo 0 Real.pi then f₁ ⟨(t, q.1.2), (mem_U_S2_iff _).mpr ht⟩ else 0) -
      (if ht : t ∈ Ioo 0 Real.pi then f₂ ⟨(t, q.1.2), (mem_U_S2_iff _).mpr ht⟩ else 0)) =
      fun t : ℝ ↦
        if ht : t ∈ Ioo 0 Real.pi then f₁ ⟨(t, q.1.2), (mem_U_S2_iff _).mpr ht⟩ -
          f₂ ⟨(t, q.1.2), (mem_U_S2_iff _).mpr ht⟩ else 0 := by
    funext t; split_ifs <;> simp
  exact (hasDerivAt_theta_slice (hf₁.sub hf₂) hθ (φ := q.1.2)).unique (heq ▸ h1)

theorem partialTheta_smul (c : ℝ) {f : uS2 → ℝ} (hf : MDifferentiable I_S2 𝓘(ℝ, ℝ) f)
    (q : uS2) : partialTheta (fun y ↦ c * f y) q = c * partialTheta f q := by
  have hθ : q.1.1 ∈ Ioo 0 Real.pi := (mem_U_S2_iff _).mp q.2
  have h1 := (hasDerivAt_theta_slice hf hθ (φ := q.1.2)).const_mul c
  have heq : (fun t : ℝ ↦ c *
      (if ht : t ∈ Ioo 0 Real.pi then f ⟨(t, q.1.2), (mem_U_S2_iff _).mpr ht⟩ else 0)) =
      fun t : ℝ ↦
        if ht : t ∈ Ioo 0 Real.pi then c * f ⟨(t, q.1.2), (mem_U_S2_iff _).mpr ht⟩ else 0 := by
    funext t; split_ifs <;> simp
  exact (hasDerivAt_theta_slice (hf.const_smul c) hθ (φ := q.1.2)).unique (heq ▸ h1)

theorem partialPhi_add {f₁ f₂ : uS2 → ℝ} (hf₁ : MDifferentiable I_S2 𝓘(ℝ, ℝ) f₁)
    (hf₂ : MDifferentiable I_S2 𝓘(ℝ, ℝ) f₂) (q : uS2) :
    partialPhi (fun y ↦ f₁ y + f₂ y) q = partialPhi f₁ q + partialPhi f₂ q :=
  (hasDerivAt_phi_slice (hf₁.add hf₂) ((mem_U_S2_iff _).mp q.2) q.1.2).unique
    ((hasDerivAt_phi_slice hf₁ ((mem_U_S2_iff _).mp q.2) q.1.2).add
      (hasDerivAt_phi_slice hf₂ ((mem_U_S2_iff _).mp q.2) q.1.2))

theorem partialPhi_sub {f₁ f₂ : uS2 → ℝ} (hf₁ : MDifferentiable I_S2 𝓘(ℝ, ℝ) f₁)
    (hf₂ : MDifferentiable I_S2 𝓘(ℝ, ℝ) f₂) (q : uS2) :
    partialPhi (fun y ↦ f₁ y - f₂ y) q = partialPhi f₁ q - partialPhi f₂ q :=
  (hasDerivAt_phi_slice (hf₁.sub hf₂) ((mem_U_S2_iff _).mp q.2) q.1.2).unique
    ((hasDerivAt_phi_slice hf₁ ((mem_U_S2_iff _).mp q.2) q.1.2).sub
      (hasDerivAt_phi_slice hf₂ ((mem_U_S2_iff _).mp q.2) q.1.2))

theorem partialPhi_smul (c : ℝ) {f : uS2 → ℝ} (hf : MDifferentiable I_S2 𝓘(ℝ, ℝ) f)
    (q : uS2) : partialPhi (fun y ↦ c * f y) q = c * partialPhi f q :=
  (hasDerivAt_phi_slice (hf.const_smul c) ((mem_U_S2_iff _).mp q.2) q.1.2).unique
    ((hasDerivAt_phi_slice hf ((mem_U_S2_iff _).mp q.2) q.1.2).const_mul c)

theorem partialPhi_mul {f₁ f₂ : uS2 → ℝ} (hf₁ : MDifferentiable I_S2 𝓘(ℝ, ℝ) f₁)
    (hf₂ : MDifferentiable I_S2 𝓘(ℝ, ℝ) f₂) (q : uS2) :
    partialPhi (fun y ↦ f₁ y * f₂ y) q =
      f₁ q * partialPhi f₂ q + f₂ q * partialPhi f₁ q := by
  have h1 := (hasDerivAt_phi_slice hf₁ ((mem_U_S2_iff _).mp q.2) q.1.2).mul
    (hasDerivAt_phi_slice hf₂ ((mem_U_S2_iff _).mp q.2) q.1.2)
  have h2 := (hasDerivAt_phi_slice (hf₁.mul hf₂) ((mem_U_S2_iff _).mp q.2) q.1.2).unique h1
  rw [show (fun y ↦ f₁ y * f₂ y) = f₁ * f₂ from rfl]
  exact h2.trans (by ring)

theorem mextDeriv_ofFunction_eq_S2 (f : C^∞⟮I_S2, uS2; ℝ⟯) :
    mextDerivₗ I_S2 0 (SmoothForm.ofFunction f) =
      vectorFieldDerivation dθVf f • dθ + vectorFieldDerivation dφVf f • dφ := by
  rw [oneForm_eq_dθ_dφ (mextDerivₗ I_S2 0 (SmoothForm.ofFunction f))]
  congr 1 <;> congr 1 <;> ext q <;>
    rw [evalVectorField_apply, degreeOneEquiv_mextDeriv_ofFunction,
      vectorFieldDerivation_apply_apply]

private noncomputable def extToPlane (f : uS2 → ℝ) (p : ℝ × ℝ) : ℝ := by
  classical exact if hp : p ∈ uS2 then f ⟨p, hp⟩ else 0

private theorem contDiffAt_extToPlane {f : uS2 → ℝ} (hf : ContMDiff I_S2 𝓘(ℝ, ℝ) ∞ f)
    (q : uS2) : ContDiffAt ℝ ∞ (extToPlane f) q.1 := by
  classical
  have hcd := ((contMDiffAt_iff).mp (hf q)).2
  have hch : ∀ x : uS2, (chartAt (ℝ × ℝ) q) x = x.1 := fun x ↦ by
    simp [TopologicalSpace.Opens.chartAt_eq]
  have hca : ContDiffAt ℝ ∞ (f ∘ (chartAt (ℝ × ℝ) q).symm) q.1 := by
    rw [← contDiffWithinAt_univ, ← hch q]
    simpa [extChartAt, extChartAt_model_space_eq_id] using hcd
  refine hca.congr_of_eventuallyEq ?_
  filter_upwards [(chartAt (ℝ × ℝ) q).open_target.mem_nhds (mem_chart_target (ℝ × ℝ) q)]
    with p hp
  have hr : ((chartAt (ℝ × ℝ) q).symm p : ℝ × ℝ) = p := by
    have := (chartAt (ℝ × ℝ) q).right_inv hp
    rwa [hch] at this
  have hpU : p ∈ uS2 := hr ▸ ((chartAt (ℝ × ℝ) q).symm p).2
  simp only [extToPlane, hpU, ↓reduceDIte, Function.comp_apply]
  exact congrArg f (Subtype.ext hr.symm)

private theorem partialTheta_eq_fderiv_extToPlane {f : uS2 → ℝ}
    (hf : ContMDiff I_S2 𝓘(ℝ, ℝ) ∞ f) (q : uS2) :
    partialTheta f q = fderiv ℝ (extToPlane f) q.1 (1, 0) := by
  classical
  have hfc := contDiffAt_extToPlane hf q
  have hline : HasDerivAt (fun t : ℝ ↦ (t, q.1.2)) (1, 0) q.1.1 :=
    (hasDerivAt_id q.1.1).prodMk (hasDerivAt_const q.1.1 q.1.2)
  have hcomp := (hfc.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt q.1.1 hline
  have hev : (fun t : ℝ ↦ extToPlane f (t, q.1.2)) =
      fun t : ℝ ↦
        if ht : t ∈ Ioo 0 Real.pi then f ⟨(t, q.1.2), (mem_U_S2_iff _).mpr ht⟩ else 0 := by
    funext t; by_cases ht : t ∈ Ioo 0 Real.pi
    · have hp : (t, q.1.2) ∈ uS2 := (mem_U_S2_iff _).mpr ht
      simp [extToPlane, hp, ht]
    · have hp : (t, q.1.2) ∉ uS2 := fun h ↦ ht ((mem_U_S2_iff _).mp h)
      simp [extToPlane, hp, ht]
  have hθ := hasDerivAt_theta_slice (hf.mdifferentiable (by simp)) ((mem_U_S2_iff _).mp q.2)
    (φ := q.1.2)
  exact hθ.unique (hev ▸ hcomp)

private theorem partialPhi_eq_fderiv_extToPlane {f : uS2 → ℝ}
    (hf : ContMDiff I_S2 𝓘(ℝ, ℝ) ∞ f) (q : uS2) :
    partialPhi f q = fderiv ℝ (extToPlane f) q.1 (0, 1) := by
  classical
  have hfc := contDiffAt_extToPlane hf q
  have hline : HasDerivAt (fun t : ℝ ↦ (q.1.1, t)) (0, 1) q.1.2 :=
    (hasDerivAt_const q.1.2 q.1.1).prodMk (hasDerivAt_id q.1.2)
  have hcomp := (hfc.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt q.1.2 hline
  have hev : (fun t : ℝ ↦ extToPlane f (q.1.1, t)) =
      fun t : ℝ ↦ f ⟨(q.1.1, t), (mem_U_S2_iff _).mpr ((mem_U_S2_iff q.1).mp q.2)⟩ := by
    funext t
    have hp : (q.1.1, t) ∈ uS2 := (mem_U_S2_iff _).mpr ((mem_U_S2_iff q.1).mp q.2)
    simp [extToPlane, hp]
  have hφ := hasDerivAt_phi_slice (hf.mdifferentiable (by simp))
    ((mem_U_S2_iff _).mp q.2) q.1.2
  exact hφ.unique (hev ▸ hcomp)

/-- Schwarz symmetry of mixed coordinate derivatives `∂_θ ∂_φ f = ∂_φ ∂_θ f` on `uS2`. -/
theorem partialTheta_partialPhi_comm (f : C^∞⟮I_S2, uS2; ℝ⟯) (q : uS2) :
    partialTheta (partialPhi f) q = partialPhi (partialTheta f) q := by
  classical
  have hfc := contDiffAt_extToPlane f.contMDiff q
  have hsym := (hfc.isSymmSndFDerivAt (by simp)).eq (1, 0) (0, 1)
  have hdiff : DifferentiableAt ℝ (fderiv ℝ (extToPlane f)) q.1 :=
    (hfc.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have hφ_ev : extToPlane (partialPhi f) =ᶠ[𝓝 q.1]
      fun p ↦ fderiv ℝ (extToPlane f) p (0, 1) := by
    filter_upwards [uS2.isOpen.mem_nhds q.2] with p hp
    simp [extToPlane, show p ∈ uS2 from hp, partialPhi_eq_fderiv_extToPlane f.contMDiff ⟨p, hp⟩]
  have hθ_ev : extToPlane (partialTheta f) =ᶠ[𝓝 q.1]
      fun p ↦ fderiv ℝ (extToPlane f) p (1, 0) := by
    filter_upwards [uS2.isOpen.mem_nhds q.2] with p hp
    simp [extToPlane, show p ∈ uS2 from hp, partialTheta_eq_fderiv_extToPlane f.contMDiff ⟨p, hp⟩]
  have hd_φ : ContMDiff I_S2 𝓘(ℝ, ℝ) ∞ (partialPhi f) := by
    have hfun : partialPhi f = ⇑(vectorFieldDerivation dφVf f) :=
      funext (partialPhi_eq_vectorFieldDerivation f)
    rw [hfun]; exact (vectorFieldDerivation dφVf f).contMDiff
  have hd_θ : ContMDiff I_S2 𝓘(ℝ, ℝ) ∞ (partialTheta f) := by
    have hfun : partialTheta f = ⇑(vectorFieldDerivation dθVf f) :=
      funext (partialTheta_eq_vectorFieldDerivation f)
    rw [hfun]; exact (vectorFieldDerivation dθVf f).contMDiff
  have hL : partialTheta (partialPhi f) q =
      fderiv ℝ (fderiv ℝ (extToPlane f)) q.1 (1, 0) (0, 1) := by
    rw [partialTheta_eq_fderiv_extToPlane hd_φ q, hφ_ev.fderiv_eq]
    have hcl := fderiv_clm_apply hdiff (differentiableAt_const (0, 1))
    rw [fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add] at hcl
    exact congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ ↦ L (1, 0)) hcl
  have hR : partialPhi (partialTheta f) q =
      fderiv ℝ (fderiv ℝ (extToPlane f)) q.1 (0, 1) (1, 0) := by
    rw [partialPhi_eq_fderiv_extToPlane hd_θ q, hθ_ev.fderiv_eq]
    have hcl := fderiv_clm_apply hdiff (differentiableAt_const (1, 0))
    rw [fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add] at hcl
    exact congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ ↦ L (0, 1)) hcl
  rw [hL, hR, hsym]

/-- A smooth function on `uS2` is constant if and only if both `∂_θ f` and `∂_φ f` vanish. -/
theorem partialTheta_eq_zero_and_partialPhi_eq_zero_iff_exists_const (f : C^∞⟮I_S2, uS2; ℝ⟯) :
    ((∀ q : uS2, partialTheta f q = 0) ∧ (∀ q : uS2, partialPhi f q = 0)) ↔
      ∃ c : ℝ, f = constSphere c := by
  refine ⟨fun ⟨hθ, hφ⟩ ↦ ⟨f ⟨(Real.pi / 2, 0), mem_U_S2_half_pi 0⟩, ?_⟩,
    fun ⟨c, hc⟩ ↦ by subst hc; exact ⟨fun q ↦ partialTheta_const c q,
      fun q ↦ partialPhi_const c q⟩⟩
  ext q
  have hmd := f.contMDiff.mdifferentiable (by simp)
  exact (eq_of_partialTheta_eq_zero hmd hθ
      (q₁ := q) (q₂ := ⟨(Real.pi / 2, q.1.2), mem_U_S2_half_pi q.1.2⟩) rfl).trans
    (eq_const_on_half_pi_of_partialPhi_eq_zero hmd (fun φ ↦ hφ _) q.1.2)

theorem sphere_ext_evalForms {k : ℕ} {S T : 𝒯S2 k}
    (h : ∀ b : Fin k → Bool,
      evalForms S (fun j ↦ sphereBasisForm (b j)) = evalForms T (fun j ↦ sphereBasisForm (b j))) :
    S = T := by
  rw [ext_evalForms]
  suffices hrec : ∀ n ≤ k, ∀ α : Fin k → Ω¹S2,
      (∀ j : Fin k, n ≤ j.val → ∃ b : Bool, α j = sphereBasisForm b) →
      evalForms S α = evalForms T α from
    fun α ↦ hrec k le_rfl α fun j hj ↦ absurd j.isLt (by omega)
  intro n; induction n with
  | zero =>
    intro _ α hα; choose b hb using fun j ↦ hα j (Nat.zero_le _)
    rw [show α = fun j ↦ sphereBasisForm (b j) from funext hb]; exact h b
  | succ m ih =>
    intro hm α hα; let j₀ : Fin k := ⟨m, hm⟩
    have hex := oneForm_eq_dθ_dφ (α j₀)
    have hupd : Function.update α j₀ (α j₀) = α := Function.update_eq_self j₀ α
    have hs : ∀ U : 𝒯S2 k, evalForms U α =
        evalVectorField (α j₀) dθVf * evalForms U (Function.update α j₀ dθ) +
          evalVectorField (α j₀) dφVf * evalForms U (Function.update α j₀ dφ) := fun U ↦ by
      conv_lhs => rw [← hupd, hex]
      rw [evalForms_update_add, evalForms_update_smul_contMDiffMap,
        evalForms_update_smul_contMDiffMap]
    have h1 : ∀ j : Fin k, m ≤ j.val →
        ∃ b : Bool, Function.update α j₀ dθ j = sphereBasisForm b := fun j hj ↦ by
      by_cases hjj : j = j₀
      · subst hjj; exact ⟨false, by simp⟩
      · rw [Function.update_of_ne hjj]
        exact hα j (by have : j.val ≠ m := fun heq ↦ hjj (Fin.ext heq); omega)
    have h2 : ∀ j : Fin k, m ≤ j.val →
        ∃ b : Bool, Function.update α j₀ dφ j = sphereBasisForm b := fun j hj ↦ by
      by_cases hjj : j = j₀
      · subst hjj; exact ⟨true, by simp⟩
      · rw [Function.update_of_ne hjj]
        exact hα j (by have : j.val ≠ m := fun heq ↦ hjj (Fin.ext heq); omega)
    rw [hs S, hs T, ih (by omega) _ h1, ih (by omega) _ h2]

theorem sphere_evalForms_eq_zero_of_basis {k : ℕ} {T : 𝒯S2 k}
    (h : ∀ b : Fin k → Bool, evalForms T (fun j ↦ sphereBasisForm (b j)) = 0) : T = 0 :=
  sphere_ext_evalForms fun b ↦ (h b).trans (evalForms_zero _).symm

end SphereBasisAndCalculus

/-! ### Symmetric contravariant tensor representations on `uS2` -/

section SphereSymmetricTensors

local notation "I_S2" => 𝓘(ℝ, ℝ × ℝ)
local notation "𝔛S2" =>
  Cₛ^∞⟮𝓘(ℝ, ℝ × ℝ); ℝ × ℝ, (TangentSpace 𝓘(ℝ, ℝ × ℝ) : uS2 → Type _)⟯
local notation "Ω¹S2" => SmoothForm 𝓘(ℝ, ℝ × ℝ) uS2 ℝ 1
local notation "𝒯S2" => ContravariantTensor 𝓘(ℝ, ℝ × ℝ) uS2

private def sphereBasisMonomial {k : ℕ} (s : Finset (Fin k)) :
    ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ (ℝ × ℝ) →L[ℝ] ℝ) ℝ :=
  (ContinuousMultilinearMap.mkPiRing ℝ (Fin k) (1 : ℝ)).compContinuousLinearMap
    fun j ↦ ContinuousLinearMap.apply ℝ ℝ
      (if j ∈ s then ((0, 1) : ℝ × ℝ) else ((1, 0) : ℝ × ℝ))

private theorem sphereBasisMonomial_apply {k : ℕ} (s : Finset (Fin k))
    (ξ : Fin k → (ℝ × ℝ) →L[ℝ] ℝ) :
    sphereBasisMonomial s ξ =
      ∏ j : Fin k, if j ∈ s then ξ j ((0, 1) : ℝ × ℝ) else ξ j ((1, 0) : ℝ × ℝ) := by
  rw [sphereBasisMonomial, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiRing_apply, smul_eq_mul, mul_one]
  refine Finset.prod_congr rfl fun j _ ↦ ?_; by_cases hj : j ∈ s <;> simp [hj]

/-- Number of `true` entries in `b : Fin k → Bool`, as an element of `Fin (k + 1)`. -/
def countTrueS2 {k : ℕ} (b : Fin k → Bool) : Fin (k + 1) :=
  ⟨(Finset.univ.filter fun j ↦ b j = true).card,
    Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans_eq (Fintype.card_fin k))⟩

/-- Symmetric `(k, 0)`-tensor field on `uS2` whose basis value on a `k`-tuple with `m` copies
of `dφ` and `k - m` copies of `dθ` is `c m`. -/
def sphereSymmTensor {k : ℕ} (c : Fin (k + 1) → C^∞⟮I_S2, uS2; ℝ⟯) : 𝒯S2 k where
  toFun q := ∑ s : Finset (Fin k),
    c ⟨s.card, Nat.lt_succ_of_le (s.card_le_univ.trans_eq (Fintype.card_fin k))⟩ q •
      sphereBasisMonomial s
  contMDiff_eval α := by
    let ξq : uS2 → Fin k → ((ℝ × ℝ) →L[ℝ] ℝ) := fun q i ↦ degreeOneEquiv (α i) q
    have hsum : (fun q : uS2 ↦ (∑ s : Finset (Fin k),
        c ⟨s.card, Nat.lt_succ_of_le (s.card_le_univ.trans_eq (Fintype.card_fin k))⟩ q •
          sphereBasisMonomial s) (ξq q)) =
        fun q ↦ ∑ s : Finset (Fin k),
          c ⟨s.card, Nat.lt_succ_of_le (s.card_le_univ.trans_eq (Fintype.card_fin k))⟩ q *
            ∏ j : Fin k, (if j ∈ s then evalVectorField (α j) dφVf
              else evalVectorField (α j) dθVf) q := funext fun q ↦ by
      rw [_root_.sum_apply]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [_root_.smul_apply, smul_eq_mul, sphereBasisMonomial_apply]
      congr 1; refine Finset.prod_congr rfl fun j _ ↦ ?_
      by_cases hj : j ∈ s <;> simp only [hj, ↓reduceIte, ξq, evalVectorField_apply]
      · exact congrArg (degreeOneEquiv (α j) q) (dφ_vf_apply q).symm
      · exact congrArg (degreeOneEquiv (α j) q) (dθ_vf_apply q).symm
    change ContMDiff I_S2 𝓘(ℝ, ℝ) ∞ (fun q : uS2 ↦ (∑ s : Finset (Fin k),
      c ⟨s.card, Nat.lt_succ_of_le (s.card_le_univ.trans_eq (Fintype.card_fin k))⟩ q •
        sphereBasisMonomial s) (ξq q))
    rw [hsum]
    refine ContMDiff.sum fun s _ ↦
      (c ⟨s.card, Nat.lt_succ_of_le
        (s.card_le_univ.trans_eq (Fintype.card_fin k))⟩).contMDiff.mul
        (ContMDiff.prod fun j _ ↦ ?_)
    by_cases hj : j ∈ s <;> simp [hj, ContMDiffMap.contMDiff]

theorem sphereSymmTensor_apply {k : ℕ} (c : Fin (k + 1) → C^∞⟮I_S2, uS2; ℝ⟯) (q : uS2)
    (ξ : Fin k → TangentSpace I_S2 q →L[ℝ] ℝ) :
    sphereSymmTensor c q ξ =
      ∑ s : Finset (Fin k),
        c ⟨s.card, Nat.lt_succ_of_le (s.card_le_univ.trans_eq (Fintype.card_fin k))⟩ q *
          ∏ j : Fin k, if j ∈ s then ξ j (dφVf q) else ξ j (dθVf q) := by
  let ξE : Fin k → ((ℝ × ℝ) →L[ℝ] ℝ) := ξ
  change (∑ s : Finset (Fin k),
    c ⟨s.card, Nat.lt_succ_of_le (s.card_le_univ.trans_eq (Fintype.card_fin k))⟩ q •
      sphereBasisMonomial s) ξE = _
  rw [_root_.sum_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [_root_.smul_apply, smul_eq_mul, sphereBasisMonomial_apply]
  congr 1; refine Finset.prod_congr rfl fun j _ ↦ ?_
  by_cases hj : j ∈ s
  · simp only [hj, ↓reduceIte]; exact congrArg (ξE j) (dφ_vf_apply q).symm
  · simp only [hj, ↓reduceIte]; exact congrArg (ξE j) (dθ_vf_apply q).symm

/-- Every `sphereSymmTensor c` is symmetric. -/
theorem isSymmetric_sphereSymmTensor {k : ℕ} (c : Fin (k + 1) → C^∞⟮I_S2, uS2; ℝ⟯) :
    (sphereSymmTensor c).IsSymmetric := by
  rw [isSymmetric_iff]; intro q σ ξ; rw [sphereSymmTensor_apply, sphereSymmTensor_apply]
  refine (Finset.sum_bij (fun s _ ↦ s.map σ.symm.toEmbedding)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Finset.map_injective _ h)
    (fun s _ ↦ ⟨s.map σ.toEmbedding, Finset.mem_univ _, by ext j; simp⟩) fun s _ ↦ ?_).symm
  have hcard : (s.map σ.symm.toEmbedding).card = s.card := Finset.card_map _
  congr 1
  · simp [hcard]
  · refine (Equiv.prod_comp σ fun j ↦
        if j ∈ s then ξ j (dφVf q) else ξ j (dθVf q)).symm.trans
      (Finset.prod_congr rfl fun j _ ↦ ?_)
    have hmem : σ j ∈ s ↔ j ∈ s.map σ.symm.toEmbedding := by simp
    by_cases hj : j ∈ s.map σ.symm.toEmbedding
    · simp [hmem.mpr hj]
    · simp [mt hmem.mp hj]

@[simp] theorem evalForms_sphereSymmTensor_basis {k : ℕ}
    (c : Fin (k + 1) → C^∞⟮I_S2, uS2; ℝ⟯) (b : Fin k → Bool) :
    evalForms (sphereSymmTensor c) (fun j ↦ sphereBasisForm (b j)) =
      c ⟨(Finset.univ.filter fun j ↦ b j = true).card,
        Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans_eq (Fintype.card_fin k))⟩ := by
  let s₀ : Finset (Fin k) := Finset.univ.filter (fun j ↦ b j = true)
  ext q; rw [evalForms_apply, sphereSymmTensor_apply]
  have hterm : ∀ s : Finset (Fin k),
      (∏ j : Fin k, if j ∈ s then degreeOneEquiv (sphereBasisForm (b j)) q (dφVf q)
        else degreeOneEquiv (sphereBasisForm (b j)) q (dθVf q)) =
        if s = s₀ then 1 else 0 := fun s ↦ by
    by_cases hs : s = s₀
    · subst hs; simp only [↓reduceIte]
      refine Finset.prod_eq_one fun j _ ↦ ?_
      cases hbj : b j <;> simp only [s₀, Finset.mem_filter, Finset.mem_univ, true_and, hbj,
        Bool.false_eq_true, ↓reduceIte, sphereBasisForm_false, sphereBasisForm_true,
        ← evalVectorField_apply, evalVectorField_dθ_dθ_vf, evalVectorField_dφ_dφ_vf,
        ContMDiffMap.coe_one, Pi.one_apply]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hs]
      have hex : ∃ j : Fin k, ¬ (j ∈ s ↔ j ∈ s₀) := by
        by_contra h; push Not at h; exact hs (Finset.ext h)
      obtain ⟨j, hj⟩ := hex
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      cases hbj : b j <;> simp only [s₀, Finset.mem_filter, Finset.mem_univ, true_and, hbj,
        Bool.false_eq_true, iff_false, iff_true, not_not] at hj ⊢ <;>
        simp only [hj, ↓reduceIte, sphereBasisForm_false, sphereBasisForm_true,
          ← evalVectorField_apply, evalVectorField_dθ_dφ_vf, evalVectorField_dφ_dθ_vf,
          ContMDiffMap.coe_zero, Pi.zero_apply]
  simp_rw [hterm, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]; rfl

private theorem card_filter_canonBoolS2 {k : ℕ} (m : Fin (k + 1)) :
    (Finset.univ.filter (fun j : Fin k ↦ decide (j.val < m.val) = true)).card = m.val := by
  have h : Finset.univ.filter (fun j : Fin k ↦ decide (j.val < m.val) = true) =
      Finset.attachFin (Finset.range m.val) fun _ hx ↦
        (Finset.mem_range.mp hx).trans_le (Nat.le_of_lt_succ m.isLt) := by
    ext j; simp [Finset.mem_attachFin]
  rw [h, Finset.card_attachFin, Finset.card_range]

/-- Every symmetric `(k, 0)`-tensor field on `uS2` equals `sphereSymmTensor c` for its canonical
basis coefficients `c`. -/
theorem eq_sphereSymmTensor_of_isSymmetric {k : ℕ} {T : 𝒯S2 k} (hT : T.IsSymmetric) :
    T = sphereSymmTensor fun m : Fin (k + 1) ↦
      evalForms T (fun j : Fin k ↦ sphereBasisForm (decide (j.val < m.val))) := by
  apply sphere_ext_evalForms; intro b; rw [evalForms_sphereSymmTensor_basis]
  let s : Finset (Fin k) := Finset.univ.filter (fun j ↦ b j = true)
  let m : Fin (k + 1) := countTrueS2 b
  let t : Finset (Fin k) := Finset.univ.filter (fun j ↦ decide (j.val < m.val) = true)
  have ht_card : t.card = s.card := by simpa [t, m, countTrueS2] using card_filter_canonBoolS2 m
  have e₁ : {j : Fin k // j ∈ t} ≃ {j : Fin k // j ∈ s} :=
    Fintype.equivOfCardEq (by simp [ht_card])
  have e₂ : {j : Fin k // j ∉ t} ≃ {j : Fin k // j ∉ s} := Fintype.equivOfCardEq (by
    have hct : Fintype.card {j : Fin k // j ∉ t} = tᶜ.card := by
      rw [Fintype.card_subtype]; congr 1; ext j; simp
    have hcs : Fintype.card {j : Fin k // j ∉ s} = sᶜ.card := by
      rw [Fintype.card_subtype]; congr 1; ext j; simp
    rw [hct, hcs, Finset.card_compl, Finset.card_compl, Fintype.card_fin, ht_card])
  let σ : Equiv.Perm (Fin k) :=
    (Equiv.sumCompl (· ∈ t)).symm.trans ((Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl (· ∈ s)))
  have hσ : (fun j ↦ sphereBasisForm (b j)) ∘ σ =
      fun j : Fin k ↦ sphereBasisForm (decide (j.val < m.val)) := by
    funext j; change sphereBasisForm (b (σ j)) = _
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
      have hdθ : b (σ j) = false := by
        cases hbj : b (σ j)
        · rfl
        · exact absurd (by simp [s, hbj]) hnmem
      simp [hj', hdθ]
  rw [← (isSymmetric_iff_evalForms T).mp hT σ (fun j ↦ sphereBasisForm (b j)), hσ]; rfl

/-- Coefficients of `sphereSymmTensor` are uniquely determined. -/
theorem sphereSymmTensor_inj {k : ℕ} {c c' : Fin (k + 1) → C^∞⟮I_S2, uS2; ℝ⟯}
    (h : sphereSymmTensor c = sphereSymmTensor c') : c = c' := by
  funext m; let b : Fin k → Bool := fun j ↦ decide (j.val < m.val)
  have hev := congrArg (fun T : 𝒯S2 k ↦ evalForms T (fun j ↦ sphereBasisForm (b j))) h
  rw [evalForms_sphereSymmTensor_basis, evalForms_sphereSymmTensor_basis] at hev
  have hm : (⟨(Finset.univ.filter fun j : Fin k ↦ b j = true).card,
      Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans_eq (Fintype.card_fin k))⟩ :
      Fin (k + 1)) = m := Fin.ext (card_filter_canonBoolS2 m)
  simpa [hm] using hev

/-- Degree-2 symmetric `(2, 0)`-tensor field
`A₁ ∂_θ⊗∂_θ + B₁ (∂_θ⊗∂_φ + ∂_φ⊗∂_θ) + C₁ ∂_φ⊗∂_φ` on `uS2`. -/
def sphereSymmTensor1 (A₁ B₁ C₁ : C^∞⟮I_S2, uS2; ℝ⟯) : 𝒯S2 2 :=
  sphereSymmTensor ![A₁, B₁, C₁]

/-- Degree-3 symmetric `(3, 0)`-tensor field with coefficients `(A₂, B₂, C₂, D₂)` on `uS2`. -/
def sphereSymmTensor2 (A₂ B₂ C₂ D₂ : C^∞⟮I_S2, uS2; ℝ⟯) : 𝒯S2 3 :=
  sphereSymmTensor ![A₂, B₂, C₂, D₂]

/-- Degree-4 symmetric `(4, 0)`-tensor field with coefficients `(A₃, B₃, C₃, D₃, F₃)` on `uS2`. -/
def sphereSymmTensor3 (A₃ B₃ C₃ D₃ F₃ : C^∞⟮I_S2, uS2; ℝ⟯) : 𝒯S2 4 :=
  sphereSymmTensor ![A₃, B₃, C₃, D₃, F₃]

theorem sphereSymmTensor1_def (A₁ B₁ C₁ : C^∞⟮I_S2, uS2; ℝ⟯) :
    sphereSymmTensor1 A₁ B₁ C₁ = sphereSymmTensor ![A₁, B₁, C₁] := by rfl
theorem sphereSymmTensor2_def (A₂ B₂ C₂ D₂ : C^∞⟮I_S2, uS2; ℝ⟯) :
    sphereSymmTensor2 A₂ B₂ C₂ D₂ = sphereSymmTensor ![A₂, B₂, C₂, D₂] := by rfl
theorem sphereSymmTensor3_def (A₃ B₃ C₃ D₃ F₃ : C^∞⟮I_S2, uS2; ℝ⟯) :
    sphereSymmTensor3 A₃ B₃ C₃ D₃ F₃ = sphereSymmTensor ![A₃, B₃, C₃, D₃, F₃] := by rfl

theorem isSymmetric_sphereSymmTensor1 (A₁ B₁ C₁ : C^∞⟮I_S2, uS2; ℝ⟯) :
    (sphereSymmTensor1 A₁ B₁ C₁).IsSymmetric := isSymmetric_sphereSymmTensor _
theorem isSymmetric_sphereSymmTensor2 (A₂ B₂ C₂ D₂ : C^∞⟮I_S2, uS2; ℝ⟯) :
    (sphereSymmTensor2 A₂ B₂ C₂ D₂).IsSymmetric := isSymmetric_sphereSymmTensor _
theorem isSymmetric_sphereSymmTensor3 (A₃ B₃ C₃ D₃ F₃ : C^∞⟮I_S2, uS2; ℝ⟯) :
    (sphereSymmTensor3 A₃ B₃ C₃ D₃ F₃).IsSymmetric := isSymmetric_sphereSymmTensor _

private theorem sphereSymmTensor_eq_iff {k : ℕ} {T : 𝒯S2 k} (hT : T.IsSymmetric)
    (c : Fin (k + 1) → C^∞⟮I_S2, uS2; ℝ⟯) :
    T = sphereSymmTensor c ↔
      ∀ m : Fin (k + 1),
        c m = evalForms T (fun j : Fin k ↦ sphereBasisForm (decide (j.val < m.val))) := by
  refine ⟨fun h m ↦ ?_, fun h ↦ ?_⟩
  · subst h; rw [evalForms_sphereSymmTensor_basis]
    congr 1; exact (Fin.ext (card_filter_canonBoolS2 m)).symm
  · rw [eq_sphereSymmTensor_of_isSymmetric hT]; congr 1; funext m; exact (h m).symm

/-- Representation of an arbitrary `(1, 0)`-tensor field on `uS2` in `(∂_θ, ∂_φ)`. -/
theorem eq_sphereVectorField (T₀ : 𝒯S2 1) :
    T₀ = ofVectorField (evalForms T₀ ![dθ] • dθVf + evalForms T₀ ![dφ] • dφVf) := by
  apply sphere_ext_evalForms; intro b; cases hb0 : b 0
  · rw [show (fun j : Fin 1 ↦ sphereBasisForm (b j)) = ![dθ] from funext fun i ↦ by
      fin_cases i; simp [hb0]]; ext q; simp
  · rw [show (fun j : Fin 1 ↦ sphereBasisForm (b j)) = ![dφ] from funext fun i ↦ by
      fin_cases i; simp [hb0]]; ext q; simp

/-- Unique coordinate representation of an arbitrary symmetric `(2, 0)`-tensor field on `uS2`. -/
theorem exists_unique_sphereSymmTensor1 {T₁ : 𝒯S2 2} (hT₁ : T₁.IsSymmetric) :
    ∃! p : C^∞⟮I_S2, uS2; ℝ⟯ × C^∞⟮I_S2, uS2; ℝ⟯ × C^∞⟮I_S2, uS2; ℝ⟯,
      T₁ = sphereSymmTensor1 p.1 p.2.1 p.2.2 := by
  refine ⟨(evalForms T₁ ![dθ, dθ], evalForms T₁ ![dφ, dθ], evalForms T₁ ![dφ, dφ]), ?_, ?_⟩
  · dsimp only; rw [sphereSymmTensor1_def, sphereSymmTensor_eq_iff hT₁]
    intro m; fin_cases m <;> exact congrArg (evalForms T₁) (funext fun j ↦ by fin_cases j <;> rfl)
  · rintro ⟨A, B, C⟩ hABC; rw [sphereSymmTensor1_def, sphereSymmTensor_eq_iff hT₁] at hABC
    exact Prod.ext
      ((hABC 0).trans (congrArg (evalForms T₁) (funext fun j ↦ by fin_cases j <;> rfl)))
      (Prod.ext
        ((hABC 1).trans (congrArg (evalForms T₁) (funext fun j ↦ by fin_cases j <;> rfl)))
        ((hABC 2).trans (congrArg (evalForms T₁) (funext fun j ↦ by fin_cases j <;> rfl))))

/-- Unique coordinate representation of an arbitrary symmetric `(3, 0)`-tensor field on `uS2`. -/
theorem exists_unique_sphereSymmTensor2 {T₂ : 𝒯S2 3} (hT₂ : T₂.IsSymmetric) :
    ∃! p : C^∞⟮I_S2, uS2; ℝ⟯ × C^∞⟮I_S2, uS2; ℝ⟯ × C^∞⟮I_S2, uS2; ℝ⟯ × C^∞⟮I_S2, uS2; ℝ⟯,
      T₂ = sphereSymmTensor2 p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  refine ⟨(evalForms T₂ ![dθ, dθ, dθ], evalForms T₂ ![dφ, dθ, dθ],
      evalForms T₂ ![dφ, dφ, dθ], evalForms T₂ ![dφ, dφ, dφ]), ?_, ?_⟩
  · dsimp only; rw [sphereSymmTensor2_def, sphereSymmTensor_eq_iff hT₂]
    intro m; fin_cases m <;> exact congrArg (evalForms T₂) (funext fun j ↦ by fin_cases j <;> rfl)
  · rintro ⟨A, B, C, D⟩ hABCD; rw [sphereSymmTensor2_def, sphereSymmTensor_eq_iff hT₂] at hABCD
    exact Prod.ext
      ((hABCD 0).trans (congrArg (evalForms T₂) (funext fun j ↦ by fin_cases j <;> rfl)))
      (Prod.ext
        ((hABCD 1).trans (congrArg (evalForms T₂) (funext fun j ↦ by fin_cases j <;> rfl)))
        (Prod.ext
          ((hABCD 2).trans (congrArg (evalForms T₂) (funext fun j ↦ by fin_cases j <;> rfl)))
          ((hABCD 3).trans (congrArg (evalForms T₂) (funext fun j ↦ by fin_cases j <;> rfl)))))

/-- Unique coordinate representation of an arbitrary symmetric `(4, 0)`-tensor field on `uS2`. -/
theorem exists_unique_sphereSymmTensor3 {T₃ : 𝒯S2 4} (hT₃ : T₃.IsSymmetric) :
    ∃! p : C^∞⟮I_S2, uS2; ℝ⟯ × C^∞⟮I_S2, uS2; ℝ⟯ × C^∞⟮I_S2, uS2; ℝ⟯ ×
        C^∞⟮I_S2, uS2; ℝ⟯ × C^∞⟮I_S2, uS2; ℝ⟯,
      T₃ = sphereSymmTensor3 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
  refine ⟨(evalForms T₃ ![dθ, dθ, dθ, dθ], evalForms T₃ ![dφ, dθ, dθ, dθ],
      evalForms T₃ ![dφ, dφ, dθ, dθ], evalForms T₃ ![dφ, dφ, dφ, dθ],
      evalForms T₃ ![dφ, dφ, dφ, dφ]), ?_, ?_⟩
  · dsimp only; rw [sphereSymmTensor3_def, sphereSymmTensor_eq_iff hT₃]
    intro m; fin_cases m <;> exact congrArg (evalForms T₃) (funext fun j ↦ by fin_cases j <;> rfl)
  · rintro ⟨A, B, C, D, F⟩ hABCDF; rw [sphereSymmTensor3_def, sphereSymmTensor_eq_iff hT₃] at hABCDF
    exact Prod.ext
      ((hABCDF 0).trans (congrArg (evalForms T₃) (funext fun j ↦ by fin_cases j <;> rfl)))
      (Prod.ext
        ((hABCDF 1).trans (congrArg (evalForms T₃) (funext fun j ↦ by fin_cases j <;> rfl)))
        (Prod.ext
          ((hABCDF 2).trans (congrArg (evalForms T₃) (funext fun j ↦ by fin_cases j <;> rfl)))
          (Prod.ext
            ((hABCDF 3).trans (congrArg (evalForms T₃) (funext fun j ↦ by fin_cases j <;> rfl)))
            ((hABCDF 4).trans (congrArg (evalForms T₃)
              (funext fun j ↦ by fin_cases j <;> rfl))))))

end SphereSymmetricTensors

/-! ### General Covariant Derivative, ODE Helpers, & Bundle-Map Formulas on `uS2` -/

section SphereCovDerivAndBundleMaps

local notation "I_S2" => 𝓘(ℝ, ℝ × ℝ)
local notation "Ω¹S2" => SmoothForm 𝓘(ℝ, ℝ × ℝ) uS2 ℝ 1
local notation "𝒯S2" => ContravariantTensor 𝓘(ℝ, ℝ × ℝ) uS2

/-- Safely evaluate a tuple `c : Fin (k + 1) → C^∞⟮I_S2, uS2; ℝ⟯` at index `n : ℕ` and point
`q`, returning `0` when `n` is out of range. -/
def cGetS2 {k : ℕ} (c : Fin (k + 1) → C^∞⟮I_S2, uS2; ℝ⟯) (n : ℕ) (q : uS2) : ℝ :=
  if hn : n < k + 1 then c ⟨n, hn⟩ q else 0

@[simp] theorem cGetS2_lt {k : ℕ} (c : Fin (k + 1) → C^∞⟮I_S2, uS2; ℝ⟯) {n : ℕ}
    (hn : n < k + 1) (q : uS2) : cGetS2 c n q = c ⟨n, hn⟩ q := dite_eq_left hn
@[simp] theorem cGetS2_ge {k : ℕ} (c : Fin (k + 1) → C^∞⟮I_S2, uS2; ℝ⟯) {n : ℕ}
    (hn : k + 1 ≤ n) (q : uS2) : cGetS2 c n q = 0 := by
  rw [cGetS2]; split_ifs <;> [omega; rfl]

theorem evalForms_covDeriv_dθ_symm {k : ℕ}
    (c : Fin (k + 1) → C^∞⟮I_S2, uS2; ℝ⟯) (b : Fin k → Bool) (q : uS2) :
    evalForms (covDerivTensor gS2 dθVf (sphereSymmTensor c))
        (fun j ↦ sphereBasisForm (b j)) q =
      partialTheta (c (countTrueS2 b)) q +
        ((countTrueS2 b).1 : ℝ) * (Real.cos q.1.1 / Real.sin q.1.1) *
          c (countTrueS2 b) q := by
  classical
  rw [evalForms_covDerivTensor, ContMDiffMap.coe_sub, Pi.sub_apply, ContMDiffMap.coe_sum,
    Finset.sum_apply, ← partialTheta_eq_vectorFieldDerivation, evalForms_sphereSymmTensor_basis]
  let m : ℕ := (countTrueS2 b).1
  have hterm (i : Fin k) :
      evalForms (sphereSymmTensor c)
          (Function.update (fun j ↦ sphereBasisForm (b j)) i
            (covDerivOneForm gS2 dθVf (sphereBasisForm (b i)))) q =
        if b i = true then -(Real.cos q.1.1 / Real.sin q.1.1) * c (countTrueS2 b) q else 0 := by
    cases hbi : b i
    · simp only [sphereBasisForm_false, covDerivOneForm_dθ_vf_dθ, Bool.false_eq_true, ↓reduceIte,
        evalForms_apply]
      exact (sphereSymmTensor c q).map_coord_zero i (by simp [Function.update_self])
    · simp only [↓reduceIte, evalForms_apply]
      have heq : (fun j : Fin k ↦
          degreeOneEquiv (Function.update (fun j ↦ sphereBasisForm (b j)) i
            (covDerivOneForm gS2 dθVf (sphereBasisForm true)) j) q) =
          Function.update (fun j ↦ degreeOneEquiv (sphereBasisForm (b j)) q) i
            ((-(Real.cos q.1.1 / Real.sin q.1.1)) • degreeOneEquiv (sphereBasisForm true) q) := by
        ext j; by_cases hj : j = i
        · subst hj
          simp only [Function.update_self, sphereBasisForm_true, covDerivOneForm_dθ_vf_dφ]
        · simp [hj]
      rw [heq, ContinuousMultilinearMap.map_update_smul, smul_eq_mul]
      congr 1
      have hid : Function.update (fun j ↦ degreeOneEquiv (sphereBasisForm (b j)) q) i
          (degreeOneEquiv (sphereBasisForm true) q) =
          fun j ↦ degreeOneEquiv (sphereBasisForm (b j)) q := by
        ext j; by_cases hj : j = i
        · subst hj; simp [hbi]
        · simp [hj]
      rw [hid, ← evalForms_apply, evalForms_sphereSymmTensor_basis]; rfl
  simp_rw [hterm]
  have hsum : (∑ i : Fin k, if b i = true then -(Real.cos q.1.1 / Real.sin q.1.1) *
      c (countTrueS2 b) q else 0) =
      (m : ℝ) * (-(Real.cos q.1.1 / Real.sin q.1.1) * c (countTrueS2 b) q) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; rfl
  rw [hsum]; change partialTheta (c (countTrueS2 b)) q - _ = _; ring

private theorem countTrueS2_update_false_to_true {k : ℕ} (b : Fin k → Bool) (i : Fin k)
    (hi : b i = false) :
    (countTrueS2 (Function.update b i true)).1 = (countTrueS2 b).1 + 1 := by
  classical
  have hsub : Finset.univ.filter (fun j ↦ Function.update b i true j = true) =
      insert i (Finset.univ.filter (fun j ↦ b j = true)) := by
    ext j; by_cases hj : j = i <;> simp [hj, hi]
  have hni : i ∉ Finset.univ.filter (fun j ↦ b j = true) := by simp [hi]
  change (Finset.univ.filter (fun j ↦ Function.update b i true j = true)).card = _
  rw [hsub, Finset.card_insert_of_notMem hni]; rfl

private theorem countTrueS2_update_true_to_false {k : ℕ} (b : Fin k → Bool) (i : Fin k)
    (hi : b i = true) :
    (countTrueS2 (Function.update b i false)).1 + 1 = (countTrueS2 b).1 := by
  classical
  have hsub : Finset.univ.filter (fun j ↦ b j = true) =
      insert i (Finset.univ.filter (fun j ↦ Function.update b i false j = true)) := by
    ext j; by_cases hj : j = i <;> simp [hj, hi]
  have hni : i ∉ Finset.univ.filter (fun j ↦ Function.update b i false j = true) := by simp
  change _ = (Finset.univ.filter (fun j ↦ b j = true)).card
  rw [hsub, Finset.card_insert_of_notMem hni]; rfl

theorem evalForms_covDeriv_dφ_symm {k : ℕ}
    (c : Fin (k + 1) → C^∞⟮I_S2, uS2; ℝ⟯) (b : Fin k → Bool) (q : uS2) :
    evalForms (covDerivTensor gS2 dφVf (sphereSymmTensor c))
        (fun j ↦ sphereBasisForm (b j)) q =
      partialPhi (c (countTrueS2 b)) q -
        ((k - (countTrueS2 b).1 : ℕ) : ℝ) * (Real.sin q.1.1 * Real.cos q.1.1) *
          cGetS2 c ((countTrueS2 b).1 + 1) q +
        ((countTrueS2 b).1 : ℝ) * (Real.cos q.1.1 / Real.sin q.1.1) *
          cGetS2 c ((countTrueS2 b).1 - 1) q := by
  classical
  rw [evalForms_covDerivTensor, ContMDiffMap.coe_sub, Pi.sub_apply, ContMDiffMap.coe_sum,
    Finset.sum_apply, ← partialPhi_eq_vectorFieldDerivation, evalForms_sphereSymmTensor_basis]
  let m : ℕ := (countTrueS2 b).1
  have hterm (i : Fin k) :
      evalForms (sphereSymmTensor c)
          (Function.update (fun j ↦ sphereBasisForm (b j)) i
            (covDerivOneForm gS2 dφVf (sphereBasisForm (b i)))) q =
        if b i = false then
          (Real.sin q.1.1 * Real.cos q.1.1) * cGetS2 c (m + 1) q
        else -(Real.cos q.1.1 / Real.sin q.1.1) * cGetS2 c (m - 1) q := by
    cases hbi : b i
    · simp only [↓reduceIte, evalForms_apply]
      have heq : (fun j : Fin k ↦
          degreeOneEquiv (Function.update (fun j ↦ sphereBasisForm (b j)) i
            (covDerivOneForm gS2 dφVf (sphereBasisForm false)) j) q) =
          Function.update (fun j ↦ degreeOneEquiv (sphereBasisForm (b j)) q) i
            ((Real.sin q.1.1 * Real.cos q.1.1) • degreeOneEquiv (sphereBasisForm true) q) := by
        ext j; by_cases hj : j = i
        · subst hj
          simp only [Function.update_self, sphereBasisForm_false, covDerivOneForm_dφ_vf_dθ,
            sphereBasisForm_true]
        · simp [hj]
      rw [heq, ContinuousMultilinearMap.map_update_smul, smul_eq_mul]
      congr 1
      have hupd : Function.update (fun j ↦ degreeOneEquiv (sphereBasisForm (b j)) q) i
          (degreeOneEquiv (sphereBasisForm true) q) =
          fun j ↦ degreeOneEquiv (sphereBasisForm (Function.update b i true j)) q := by
        ext j; by_cases hj : j = i <;> simp [hj]
      have hlt : m + 1 < k + 1 := by
        have h := (countTrueS2 (Function.update b i true)).isLt
        rwa [countTrueS2_update_false_to_true b i hbi] at h
      rw [hupd, ← evalForms_apply, evalForms_sphereSymmTensor_basis, cGetS2_lt c hlt]
      congr 2
      exact Fin.ext (countTrueS2_update_false_to_true b i hbi)
    · simp only [Bool.true_eq_false, ↓reduceIte, evalForms_apply]
      have heq : (fun j : Fin k ↦
          degreeOneEquiv (Function.update (fun j ↦ sphereBasisForm (b j)) i
            (covDerivOneForm gS2 dφVf (sphereBasisForm true)) j) q) =
          Function.update (fun j ↦ degreeOneEquiv (sphereBasisForm (b j)) q) i
            ((-(Real.cos q.1.1 / Real.sin q.1.1)) • degreeOneEquiv (sphereBasisForm false) q) := by
        ext j; by_cases hj : j = i
        · subst hj
          simp only [Function.update_self, sphereBasisForm_true, covDerivOneForm_dφ_vf_dφ,
            sphereBasisForm_false]
        · simp [hj]
      rw [heq, ContinuousMultilinearMap.map_update_smul, smul_eq_mul]
      congr 1
      have hupd : Function.update (fun j ↦ degreeOneEquiv (sphereBasisForm (b j)) q) i
          (degreeOneEquiv (sphereBasisForm false) q) =
          fun j ↦ degreeOneEquiv (sphereBasisForm (Function.update b i false j)) q := by
        ext j; by_cases hj : j = i <;> simp [hj]
      have hsub1 : (countTrueS2 (Function.update b i false)).1 = m - 1 := by
        have h := countTrueS2_update_true_to_false b i hbi
        change _ + 1 = m at h; omega
      have hlt : m - 1 < k + 1 := hsub1 ▸ (countTrueS2 (Function.update b i false)).isLt
      rw [hupd, ← evalForms_apply, evalForms_sphereSymmTensor_basis, cGetS2_lt c hlt]
      congr 2; exact Fin.ext hsub1
  simp_rw [hterm]
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin k))
    (fun i ↦ b i = false) (fun i ↦ if b i = false then
      (Real.sin q.1.1 * Real.cos q.1.1) * cGetS2 c (m + 1) q else
      -(Real.cos q.1.1 / Real.sin q.1.1) * cGetS2 c (m - 1) q)
  have hf1 : (Finset.univ.filter fun i : Fin k ↦ b i = false).card = k - m := by
    have hcm : (Finset.univ.filter fun i : Fin k ↦ b i = false) =
        (Finset.univ.filter fun i : Fin k ↦ b i = true)ᶜ := by
      ext i; cases b i <;> simp
    rw [hcm, Finset.card_compl, Fintype.card_fin]; rfl
  have hf2 : (Finset.univ.filter fun i : Fin k ↦ ¬ b i = false).card = m := by
    have heq : (Finset.univ.filter fun i : Fin k ↦ ¬ b i = false) =
        Finset.univ.filter fun i : Fin k ↦ b i = true := by
      ext i; cases b i <;> simp
    rw [heq]; rfl
  have hs1 : (∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ b i = false),
      if b i = false then (Real.sin q.1.1 * Real.cos q.1.1) * cGetS2 c (m + 1) q
      else -(Real.cos q.1.1 / Real.sin q.1.1) * cGetS2 c (m - 1) q) =
      ((k - m : ℕ) : ℝ) * ((Real.sin q.1.1 * Real.cos q.1.1) * cGetS2 c (m + 1) q) := by
    rw [Finset.sum_congr rfl fun i hi ↦
        ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_filter.mp hi).2 h,
      Finset.sum_const, hf1, nsmul_eq_mul]
  have hs2 : (∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ ¬ b i = false),
      if b i = false then (Real.sin q.1.1 * Real.cos q.1.1) * cGetS2 c (m + 1) q
      else -(Real.cos q.1.1 / Real.sin q.1.1) * cGetS2 c (m - 1) q) =
      (m : ℝ) * (-(Real.cos q.1.1 / Real.sin q.1.1) * cGetS2 c (m - 1) q) := by
    rw [Finset.sum_congr rfl fun i hi ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_filter.mp hi).2,
      Finset.sum_const, hf2, nsmul_eq_mul]
  rw [← hsplit, hs1, hs2]
  change partialPhi (c (countTrueS2 b)) q - _ = _; ring

theorem evalForms_covDeriv_dθ_tuple {k : ℕ}
    (c : Fin (k + 1) → C^∞⟮I_S2, uS2; ℝ⟯) (b : Fin k → Bool) {m : ℕ}
    (hm : (Finset.univ.filter fun j ↦ b j = true).card = m) (hm' : m < k + 1) (q : uS2) :
    evalForms (covDerivTensor gS2 dθVf (sphereSymmTensor c))
        (fun j ↦ sphereBasisForm (b j)) q =
      partialTheta (c ⟨m, hm'⟩) q +
        (m : ℝ) * (Real.cos q.1.1 / Real.sin q.1.1) * c ⟨m, hm'⟩ q := by
  have hcnt : countTrueS2 b = ⟨m, hm'⟩ := Fin.ext hm
  rw [evalForms_covDeriv_dθ_symm, hcnt]

theorem evalForms_covDeriv_dφ_tuple {k : ℕ}
    (c : Fin (k + 1) → C^∞⟮I_S2, uS2; ℝ⟯) (b : Fin k → Bool) {m : ℕ}
    (hm : (Finset.univ.filter fun j ↦ b j = true).card = m) (hm' : m < k + 1) (q : uS2) :
    evalForms (covDerivTensor gS2 dφVf (sphereSymmTensor c))
        (fun j ↦ sphereBasisForm (b j)) q =
      partialPhi (c ⟨m, hm'⟩) q -
        ((k - m : ℕ) : ℝ) * (Real.sin q.1.1 * Real.cos q.1.1) * cGetS2 c (m + 1) q +
        (m : ℝ) * (Real.cos q.1.1 / Real.sin q.1.1) * cGetS2 c (m - 1) q := by
  have hcnt : countTrueS2 b = ⟨m, hm'⟩ := Fin.ext hm
  have h := evalForms_covDeriv_dφ_symm c b q
  rw [hcnt] at h; exact h

theorem evalForms_covDeriv_sharp_basis {k : ℕ} (T : 𝒯S2 k) (b₀ : Bool)
    (α : Fin k → Ω¹S2) (q : uS2) :
    evalForms (covDerivTensor gS2 (sharpOneForm gS2 (sphereBasisForm b₀)) T) α q =
      if b₀ then (Real.sin q.1.1 ^ 2)⁻¹ * evalForms (covDerivTensor gS2 dφVf T) α q
      else evalForms (covDerivTensor gS2 dθVf T) α q := by
  cases b₀
  · simp [sphereBasisForm_false, sharpOneForm_dθ]
  · simp [sphereBasisForm_true, sharpOneForm_dφ, covDerivTensor_smul_left]

theorem evalForms_foulingObstruction_sphereBasis {k : ℕ}
    (T : 𝒯S2 (k + 1)) (b : Fin (k + 2) → Bool) (q : uS2) :
    evalForms (foulingObstruction gS2 T) (fun j ↦ sphereBasisForm (b j)) q =
      (∑ i : Fin (k + 1), evalForms (covDerivTensor gS2 (sharpOneForm gS2 (sphereBasisForm
          (b i.succ))) T) (fun j ↦ sphereBasisForm (Function.update (Fin.tail b) i (b 0) j)) q) -
        evalForms (covDerivTensor gS2 (sharpOneForm gS2 (sphereBasisForm (b 0))) T)
          (fun j ↦ sphereBasisForm (Fin.tail b j)) q := by
  rw [evalForms_foulingObstruction, ContMDiffMap.coe_sub, Pi.sub_apply, ContMDiffMap.coe_sum,
    Finset.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hup : Function.update (Fin.tail fun j ↦ sphereBasisForm (b j)) i
      (sphereBasisForm (b 0)) =
      fun j ↦ sphereBasisForm (Function.update (Fin.tail b) i (b 0) j) := by
    ext j; by_cases hj : j = i
    · subst hj; simp
    · simp [hj, Fin.tail]
  rw [hup]

theorem partialTheta_const_mul_inv_sin_pow (a : ℝ) (m : ℕ) (q : uS2) :
    partialTheta (fun y : uS2 ↦ a * (Real.sin y.1.1 ^ m)⁻¹) q =
      -(m : ℝ) * a * Real.cos q.1.1 / Real.sin q.1.1 ^ (m + 1) := by
  have hsin := sin_ne_zero_of_mem_U_S2 q
  let F : ℝ × ℝ → ℝ := fun p ↦ a * (Real.sin p.1 ^ m)⁻¹
  have hd : HasDerivAt (fun t : ℝ ↦ a * (Real.sin t ^ m)⁻¹)
      (-(m : ℝ) * a * Real.cos q.1.1 / Real.sin q.1.1 ^ (m + 1)) q.1.1 := by
    have hs := (((hasDerivAt_pow m (Real.sin q.1.1)).comp q.1.1
      (Real.hasDerivAt_sin q.1.1)).inv (pow_ne_zero m hsin)).const_mul a
    refine hs.congr_deriv ?_
    rcases m with _ | k
    · simp
    · simp only [Function.comp_apply, Nat.add_sub_cancel]; field_simp [hsin]; ring
  have hF := hd.hasFDerivAt.comp q.1 (hasFDerivAt_fst (𝕜 := ℝ) (p := q.1))
  rw [show (fun y : uS2 ↦ a * (Real.sin y.1.1 ^ m)⁻¹) =
      ((fun t : ℝ ↦ a * (Real.sin t ^ m)⁻¹) ∘ Prod.fst) ∘ Subtype.val from rfl,
    partialTheta_of_hasFDerivAt hF]
  simp

theorem partialPhi_eq_zero_of_eq_div_sin_pow {f : uS2 → ℝ} (a : ℝ) (m : ℕ)
    (hf : ∀ y : uS2, f y = a / Real.sin y.1.1 ^ m) (q : uS2) :
    partialPhi f q = 0 := by
  have hsin := sin_ne_zero_of_mem_U_S2 q
  let F : ℝ × ℝ → ℝ := fun p ↦ a / Real.sin p.1 ^ m
  have hd : HasDerivAt (fun t : ℝ ↦ a / Real.sin t ^ m)
      (-(m : ℝ) * a * Real.cos q.1.1 / Real.sin q.1.1 ^ (m + 1)) q.1.1 := by
    have hs := (((hasDerivAt_pow m (Real.sin q.1.1)).comp q.1.1
      (Real.hasDerivAt_sin q.1.1)).inv (pow_ne_zero m hsin)).const_mul a
    have heq : (fun t : ℝ ↦ a / Real.sin t ^ m) = fun t ↦ a * (Real.sin t ^ m)⁻¹ := by
      funext t; rw [div_eq_mul_inv]
    rw [heq]; refine hs.congr_deriv ?_
    rcases m with _ | k
    · simp
    · simp only [Function.comp_apply, Nat.add_sub_cancel]; field_simp [hsin]; ring
  have hF := hd.hasFDerivAt.comp q.1 (hasFDerivAt_fst (𝕜 := ℝ) (p := q.1))
  have hfn : f = ((fun t : ℝ ↦ a / Real.sin t ^ m) ∘ Prod.fst) ∘ Subtype.val := funext hf
  rw [hfn, partialPhi_of_hasFDerivAt hF]; simp

theorem eq_const_div_sin_pow_of_ode (X : C^∞⟮I_S2, uS2; ℝ⟯) (m : ℕ)
    (hθ : ∀ q : uS2, partialTheta X q + (m : ℝ) * (Real.cos q.1.1 / Real.sin q.1.1) * X q = 0)
    (hφ : ∀ φ : ℝ, partialPhi X ⟨(Real.pi / 2, φ), mem_U_S2_half_pi φ⟩ = 0) :
    (∀ q : uS2, X q = X ⟨(Real.pi / 2, 0), mem_U_S2_half_pi 0⟩ / Real.sin q.1.1 ^ m) ∧
      (∀ q : uS2, partialPhi X q = 0) := by
  have hXd := X.contMDiff.mdifferentiable (by simp)
  have hode : ∀ q : uS2,
      X q = X ⟨(Real.pi / 2, q.1.2), mem_U_S2_half_pi q.1.2⟩ / Real.sin q.1.1 ^ m := fun q ↦
    eq_div_sin_pow_of_partialTheta_add_cot hXd m hθ q
  have hhalf : ∀ φ : ℝ,
      X ⟨(Real.pi / 2, φ), mem_U_S2_half_pi φ⟩ = X ⟨(Real.pi / 2, 0), mem_U_S2_half_pi 0⟩ :=
    eq_const_on_half_pi_of_partialPhi_eq_zero hXd hφ
  have hval : ∀ q : uS2,
      X q = X ⟨(Real.pi / 2, 0), mem_U_S2_half_pi 0⟩ / Real.sin q.1.1 ^ m := fun q ↦
    (hode q).trans (by rw [hhalf q.1.2])
  exact ⟨hval, fun q ↦ partialPhi_eq_zero_of_eq_div_sin_pow _ m hval q⟩

theorem sphereSymmTensor_zero (c : Fin 1 → C^∞⟮I_S2, uS2; ℝ⟯) (q : uS2)
    (ξ : Fin 0 → TangentSpace I_S2 q →L[ℝ] ℝ) :
    sphereSymmTensor c q ξ = c 0 q := by
  have hu : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
    ext s; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    ext i; exact Fin.elim0 i
  rw [sphereSymmTensor_apply, hu, Finset.sum_singleton]
  have h0 : (⟨(∅ : Finset (Fin 0)).card,
      Nat.lt_succ_of_le ((∅ : Finset (Fin 0)).card_le_univ.trans_eq (Fintype.card_fin 0))⟩ :
      Fin 1) = 0 := rfl
  rw [h0, Fintype.prod_empty, mul_one]

theorem sphereSymmTensor_snoc {k : ℕ} (c : Fin (k + 2) → C^∞⟮I_S2, uS2; ℝ⟯) (q : uS2)
    (ξ : Fin k → TangentSpace I_S2 q →L[ℝ] ℝ) (η : TangentSpace I_S2 q →L[ℝ] ℝ) :
    sphereSymmTensor c q (Fin.snoc (α := fun _ ↦ TangentSpace I_S2 q →L[ℝ] ℝ) ξ η) =
      sphereSymmTensor (fun m : Fin (k + 1) ↦ c ⟨m.val, by omega⟩) q ξ * η (dθVf q) +
        sphereSymmTensor (fun m : Fin (k + 1) ↦ c ⟨m.val + 1, by omega⟩) q ξ * η (dφVf q) := by
  rw [sphereSymmTensor_apply, sphereSymmTensor_apply, sphereSymmTensor_apply, Finset.sum_mul,
    Finset.sum_mul]
  let e : Fin k ↪ Fin (k + 1) := ⟨Fin.castSucc, Fin.castSucc_injective k⟩
  let ξs := Fin.snoc (α := fun _ ↦ TangentSpace I_S2 q →L[ℝ] ℝ) ξ η
  have hnot_last : ∀ t : Finset (Fin k), Fin.last k ∉ t.map e := fun t ht ↦ by
    rcases Finset.mem_map.mp ht with ⟨i, _, hi⟩; exact Fin.castSucc_ne_last i hi
  have hsplit := (Finset.sum_filter_add_sum_filter_not
    (Finset.univ : Finset (Finset (Fin (k + 1)))) (fun s ↦ Fin.last k ∉ s)
    (fun s ↦ c ⟨s.card, Nat.lt_succ_of_le (s.card_le_univ.trans_eq (Fintype.card_fin _))⟩ q *
      ∏ j : Fin (k + 1), if j ∈ s then ξs j (dφVf q) else ξs j (dθVf q))).symm
  rw [hsplit]; congr 1
  · refine (Finset.sum_bij (fun t _ ↦ t.map e)
      (fun t _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot_last t⟩)
      (fun _ _ _ _ h ↦ Finset.map_injective e h) (fun s hs ↦ ?_) fun t _ ↦ ?_).symm
    · refine ⟨s.preimage e e.injective.injOn, Finset.mem_univ _, ?_⟩
      ext j; refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · simp [(Finset.mem_filter.mp hs).2, hnot_last]
      · simp [e]
    · rw [Fin.prod_univ_castSucc, show ξs (Fin.last k) = η from Fin.snoc_last _ _]
      simp only [hnot_last t, ↓reduceIte]
      have hp : (∏ i : Fin k, if Fin.castSucc i ∈ t.map e then
          ξs (Fin.castSucc i) (dφVf q) else ξs (Fin.castSucc i) (dθVf q)) =
          ∏ i : Fin k, if i ∈ t then ξ i (dφVf q) else ξ i (dθVf q) :=
        Finset.prod_congr rfl fun i _ ↦ by
          have hm : (Fin.castSucc i ∈ t.map e) ↔ i ∈ t := by simp [e]
          have hcs : ξs (Fin.castSucc i) = ξ i := Fin.snoc_castSucc _ _ _
          simp [hm, hcs]
      have hc : c ⟨(⟨t.card,
          Nat.lt_succ_of_le (t.card_le_univ.trans_eq (Fintype.card_fin k))⟩ : Fin (k + 1)).1,
          by omega⟩ q =
          c ⟨(t.map e).card,
            Nat.lt_succ_of_le ((t.map e).card_le_univ.trans_eq (Fintype.card_fin (k + 1)))⟩ q :=
        congrArg (fun m ↦ c m q) (Fin.ext (by simp [Finset.card_map]))
      rw [hp, hc]; ring
  · refine (Finset.sum_bij (fun t _ ↦ insert (Fin.last k) (t.map e))
      (fun t _ ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, not_not.mpr (Finset.mem_insert_self _ _)⟩)
      (fun t₁ _ t₂ _ h ↦ Finset.map_injective e ?_) (fun s hs ↦ ?_) fun t _ ↦ ?_).symm
    · have h1 := Finset.erase_insert (hnot_last t₁)
      have h2 := Finset.erase_insert (hnot_last t₂)
      rw [h, h2] at h1; exact h1.symm
    · refine ⟨s.preimage e e.injective.injOn, Finset.mem_univ _, ?_⟩
      have hlast : Fin.last k ∈ s := not_not.mp (Finset.mem_filter.mp hs).2
      ext j; refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · simp [hlast]
      · simp [e, Fin.castSucc_ne_last]
    · rw [Fin.prod_univ_castSucc, show ξs (Fin.last k) = η from Fin.snoc_last _ _]
      simp only [Finset.mem_insert_self, ↓reduceIte]
      have hp : (∏ i : Fin k, if Fin.castSucc i ∈ insert (Fin.last k) (t.map e) then
          ξs (Fin.castSucc i) (dφVf q) else ξs (Fin.castSucc i) (dθVf q)) =
          ∏ i : Fin k, if i ∈ t then ξ i (dφVf q) else ξ i (dθVf q) :=
        Finset.prod_congr rfl fun i _ ↦ by
          have hm : (Fin.castSucc i ∈ insert (Fin.last k) (t.map e)) ↔ i ∈ t := by
            simp [e, Fin.castSucc_ne_last]
          have hcs : ξs (Fin.castSucc i) = ξ i := Fin.snoc_castSucc _ _ _
          simp [hm, hcs]
      have hc : c ⟨(⟨t.card,
          Nat.lt_succ_of_le (t.card_le_univ.trans_eq (Fintype.card_fin k))⟩ : Fin (k + 1)).1 + 1,
          by omega⟩ q =
          c ⟨(insert (Fin.last k) (t.map e)).card,
            Nat.lt_succ_of_le ((insert (Fin.last k) (t.map e)).card_le_univ.trans_eq
              (Fintype.card_fin (k + 1)))⟩ q :=
        congrArg (fun m ↦ c m q) (Fin.ext (by
          simp [Finset.card_insert_of_notMem (hnot_last t), Finset.card_map]))
      rw [hp, hc]; ring

theorem pθ_bundleMapOverId_apply (Ψ : BundleMapOverId I_S2 uS2)
    (α : CotangentBundle I_S2 uS2) :
    pθ (Ψ α) = Ψ.fiberMap α (dθVf α.proj) := by
  rw [pθ_apply, BundleMapOverId.proj_apply, BundleMapOverId.snd_apply]

theorem pφ_bundleMapOverId_apply (Ψ : BundleMapOverId I_S2 uS2)
    (α : CotangentBundle I_S2 uS2) :
    pφ (Ψ α) = Ψ.fiberMap α (dφVf α.proj) := by
  rw [pφ_apply, BundleMapOverId.proj_apply, BundleMapOverId.snd_apply]

theorem sphereSymmTensor_repeat1 (A B : C^∞⟮I_S2, uS2; ℝ⟯)
    (α : CotangentBundle I_S2 uS2) :
    sphereSymmTensor ![A, B] α.proj (fun _ : Fin 1 ↦ α.2) =
      A α.proj * pθ α + B α.proj * pφ α := by
  have hs : (fun _ : Fin 1 ↦ α.2) =
      Fin.snoc (α := fun _ ↦ TangentSpace I_S2 α.proj →L[ℝ] ℝ) Fin.elim0 α.2 :=
    funext fun j ↦ by fin_cases j; simp [Fin.snoc]
  rw [hs, sphereSymmTensor_snoc, sphereSymmTensor_zero, sphereSymmTensor_zero, ← pθ_apply,
    ← pφ_apply]
  rfl

private theorem sphereSymmTensor_repeat2 (A B C : C^∞⟮I_S2, uS2; ℝ⟯)
    (α : CotangentBundle I_S2 uS2) :
    sphereSymmTensor ![A, B, C] α.proj (fun _ : Fin 2 ↦ α.2) =
      A α.proj * pθ α ^ 2 + 2 * B α.proj * pθ α * pφ α + C α.proj * pφ α ^ 2 := by
  have hs : (fun _ : Fin 2 ↦ α.2) =
      Fin.snoc (α := fun _ ↦ TangentSpace I_S2 α.proj →L[ℝ] ℝ) (fun _ : Fin 1 ↦ α.2) α.2 :=
    funext fun j ↦ by fin_cases j <;> simp [Fin.snoc]
  rw [hs, sphereSymmTensor_snoc,
    show (fun m : Fin 2 ↦ ![A, B, C] ⟨m.val, by omega⟩) = ![A, B] from
      funext fun m ↦ by fin_cases m <;> rfl,
    show (fun m : Fin 2 ↦ ![A, B, C] ⟨m.val + 1, by omega⟩) = ![B, C] from
      funext fun m ↦ by fin_cases m <;> rfl,
    sphereSymmTensor_repeat1, sphereSymmTensor_repeat1, ← pθ_apply, ← pφ_apply]
  ring

theorem sphereSymmTensor_repeat3 (A B C D : C^∞⟮I_S2, uS2; ℝ⟯)
    (α : CotangentBundle I_S2 uS2) :
    sphereSymmTensor ![A, B, C, D] α.proj (fun _ : Fin 3 ↦ α.2) =
      A α.proj * pθ α ^ 3 + 3 * B α.proj * pθ α ^ 2 * pφ α +
        3 * C α.proj * pθ α * pφ α ^ 2 + D α.proj * pφ α ^ 3 := by
  have hs : (fun _ : Fin 3 ↦ α.2) =
      Fin.snoc (α := fun _ ↦ TangentSpace I_S2 α.proj →L[ℝ] ℝ) (fun _ : Fin 2 ↦ α.2) α.2 :=
    funext fun j ↦ by fin_cases j <;> simp [Fin.snoc]
  rw [hs, sphereSymmTensor_snoc,
    show (fun m : Fin 3 ↦ ![A, B, C, D] ⟨m.val, by omega⟩) = ![A, B, C] from
      funext fun m ↦ by fin_cases m <;> rfl,
    show (fun m : Fin 3 ↦ ![A, B, C, D] ⟨m.val + 1, by omega⟩) = ![B, C, D] from
      funext fun m ↦ by fin_cases m <;> rfl,
    sphereSymmTensor_repeat2, sphereSymmTensor_repeat2, ← pθ_apply, ← pφ_apply]
  ring

end SphereCovDerivAndBundleMaps

end Papers.arxiv_2607_17407
