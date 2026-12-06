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

public import Papers.arxiv_2607_17407.EuclideanPlaneSystems
public import Mathlib.LinearAlgebra.Eigenspace.Basic

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Euclidean Plane Examples (5.1–5.4)

This module formalizes Examples 5.1–5.4 (`ReebCosy.tex`, lines 1019–1221, `arXiv:2607.17407v2`)
on `(E^2, dx^2 + dy^2)`:

1. **Fiberwise derivative and trace helpers on `T* E^2`**: coordinate basis of `E^2 →L[ℝ] ℝ`,
   formula for `verticalFiberDeriv Ψ α` from fiberwise partial derivatives, explicit traces of
   `L_Ψ` and `L_Ψ^2`, constancy of `\mathrm{Tr}(L_Ψ^l)` for all `l` when `D_p Ψ` is constant,
   and coordinate `HasMFDerivAt` formulas on `T* E^2`.
2. **Example 5.1**: isotropic harmonic oscillator `V = (1/2)(x^2 + y^2)` with degree-1 fouling
   map `(x, y, xy + a_1 p_x + b_1 p_y, (1/2) x^2 + b_1 p_x + c_1 p_y)`, exactness
   `i_{X_H} ω_{Ψ_T} = dK` for the three-parameter quadratic integrals `K`, `[NOT87, CR88]`
   specialization `(a_1, b_1, c_1) = (2, -1, 1)`, and constancy of all trace invariants.
3. **Example 5.2**: non-existence of nontrivial degree-2 symmetric tensors (`T_2 = 0`) for the
   isotropic harmonic oscillator.
4. **Example 5.3**: linear potential `V(x, y) = x`, canonical and rescaled degree-2 fouling maps,
   and explicit quadratic/linear first integrals `f_1, f_2`.
5. **Example 5.4**: general degree-3 quadratic solution `(A_1, B_1, C_1)` for the isotropic
   harmonic oscillator, `[NOT87, CR88]` specialization, explicit `f_1, f_2` and eigenvalues
   `e_1, e_2` (as eigenvalues of both `D_p Ψ_T` and `L_{Ψ_T}` and as first integrals of `X_H`),
   and functional independence of `f_1, f_2` on an open dense locus in `T* E^2`.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_17407

open Bundle Filter Function Set Manifold TauCeti VectorField
open SmoothForm (degreeOneEquiv degreeOneEquiv_mextDeriv_ofFunction evalVectorField
  evalVectorField_apply degreeOneEquiv_apply_apply_vec isClosed_iff_mextDerivₗ_eq_zero)
open ContravariantTensor (ext_evalForms isSymmetric_iff isSymmetric_iff_evalForms)
open scoped ContDiff Manifold Topology

local notation "E²" => EuclideanSpace ℝ (Fin 2)
local notation "I₂" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
local notation "I₂c" =>
  ModelWithCorners.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
local notation "𝔛E²" =>
  Cₛ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)); EuclideanSpace ℝ (Fin 2),
    (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) → Type _)⟯
local notation "Ω¹E²" => SmoothForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) ℝ 1
local notation "π₀" => EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0
local notation "π₁" => EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1

/-! ### Fiberwise derivative, trace formulas, and cotangent calculus on `T* E^2` -/

section PlaneTraceHelpers

private theorem degreeOneEquiv_dxForm_eq_proj (q : E²) :
    (degreeOneEquiv dxForm q : E² →L[ℝ] ℝ) = π₀ :=
  ContinuousLinearMap.ext (degreeOneEquiv_dxForm_apply q)
private theorem degreeOneEquiv_dyForm_eq_proj (q : E²) :
    (degreeOneEquiv dyForm q : E² →L[ℝ] ℝ) = π₁ :=
  ContinuousLinearMap.ext (degreeOneEquiv_dyForm_apply q)
private theorem proj_zero_eX : π₀ eX = 1 := by simp [eX_def]
private theorem proj_zero_eY : π₀ eY = 0 := by simp [eY_def]
private theorem proj_one_eX : π₁ eX = 0 := by simp [eX_def]
private theorem proj_one_eY : π₁ eY = 1 := by simp [eY_def]

/-- Continuous linear equivalence `(E^2 →L[ℝ] ℝ) ≃L[ℝ] (Fin 2 → ℝ)`, `ξ ↦ ![ξ eX, ξ eY]`. -/
def planeCovectorCLE : (E² →L[ℝ] ℝ) ≃L[ℝ] (Fin 2 → ℝ) where
  toFun ξ := ![ξ eX, ξ eY]
  map_add' _ _ := funext fun i ↦ by fin_cases i <;> simp
  map_smul' _ _ := funext fun i ↦ by fin_cases i <;> simp
  invFun v := v 0 • π₀ + v 1 • π₁
  left_inv ξ := ContinuousLinearMap.ext fun u ↦
    (show (ξ eX • π₀ + ξ eY • π₁) u = ξ (u 0 • eX + u 1 • eY) by
      simp [map_add, map_smul, mul_comm]).trans (congrArg ξ (vec_eq_coord u).symm)
  right_inv v := funext fun i ↦ by fin_cases i <;> simp
  continuous_toFun := continuous_pi fun i ↦ by
    fin_cases i <;> exact (ContinuousLinearMap.apply ℝ ℝ _).continuous
  continuous_invFun :=
    ((continuous_apply 0).smul continuous_const).add ((continuous_apply 1).smul continuous_const)

@[simp] theorem planeCovectorCLE_apply (ξ : E² →L[ℝ] ℝ) :
    planeCovectorCLE ξ = ![ξ eX, ξ eY] := by rfl

@[simp] theorem planeCovectorCLE_symm_apply (v : Fin 2 → ℝ) :
    planeCovectorCLE.symm v = v 0 • π₀ + v 1 • π₁ := by rfl

private theorem planeCov_ext {ξ₁ ξ₂ : E² →L[ℝ] ℝ} (hx : ξ₁ eX = ξ₂ eX) (hy : ξ₁ eY = ξ₂ eY) :
    ξ₁ = ξ₂ :=
  planeCovectorCLE.injective (funext fun i ↦ by fin_cases i <;> simp [hx, hy])

/-- Standard coordinate basis `[dx, dy]` of the cotangent fiber `E^2 →L[ℝ] ℝ`. -/
def planeCovectorBasis : Module.Basis (Fin 2) ℝ (E² →L[ℝ] ℝ) :=
  (Pi.basisFun ℝ (Fin 2)).map planeCovectorCLE.symm.toLinearEquiv

theorem planeCovectorBasis_zero (q : E²) : planeCovectorBasis 0 = degreeOneEquiv dxForm q := by
  rw [planeCovectorBasis, Module.Basis.map_apply, Pi.basisFun_apply]
  change planeCovectorCLE.symm (Pi.single 0 1) = _; simp [degreeOneEquiv_dxForm_eq_proj]

theorem planeCovectorBasis_one (q : E²) : planeCovectorBasis 1 = degreeOneEquiv dyForm q := by
  rw [planeCovectorBasis, Module.Basis.map_apply, Pi.basisFun_apply]
  change planeCovectorCLE.symm (Pi.single 1 1) = _; simp [degreeOneEquiv_dyForm_eq_proj]

@[simp] theorem planeCovectorBasis_repr (ξ : E² →L[ℝ] ℝ) :
    planeCovectorBasis.repr ξ 0 = ξ eX ∧ planeCovectorBasis.repr ξ 1 = ξ eY := by
  simp [planeCovectorBasis, Module.Basis.map_repr]

/-- Fiberwise momentum linear functional `p ↦ p e_x` on `E^2 →L[ℝ] ℝ`. -/
def pxFiber : (E² →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ eX

/-- Fiberwise second momentum linear functional `p ↦ p e_y` on `E^2 →L[ℝ] ℝ`. -/
def pyFiber : (E² →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ eY

@[simp] theorem pxFiber_apply (p : E² →L[ℝ] ℝ) : pxFiber p = p eX := by rfl
@[simp] theorem pyFiber_apply (p : E² →L[ℝ] ℝ) : pyFiber p = p eY := by rfl

/-- Canonical identification `(TangentSpace I₂ q →L[ℝ] ℝ) ≃L[ℝ] (E^2 →L[ℝ] ℝ)`. -/
def tangentCovCLE (q : E²) : (TangentSpace I₂ q →L[ℝ] ℝ) ≃L[ℝ] (E² →L[ℝ] ℝ) :=
  { toFun := id, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl, invFun := id,
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
    continuous_toFun := continuous_id, continuous_invFun := continuous_id }

@[simp] theorem tangentCovCLE_apply (q : E²) (ξ : TangentSpace I₂ q →L[ℝ] ℝ) (u : E²) :
    tangentCovCLE q ξ u = ξ u := by rfl

@[simp] theorem tangentCovCLE_symm_apply (q : E²) (ξ : E² →L[ℝ] ℝ) (u : TangentSpace I₂ q) :
    (tangentCovCLE q).symm ξ u = ξ u := by rfl

/-- Cotangent bundle point `(q, p)` in `T* E^2` built from `p : E^2 →L[ℝ] ℝ`. -/
def mkPlaneCot (q : E²) (p : E² →L[ℝ] ℝ) : CotangentBundle I₂ E² :=
  TotalSpace.mk' (E² →L[ℝ] ℝ) (E := fun y : E² ↦ TangentSpace I₂ y →L[ℝ] ℝ) q
    ((tangentCovCLE q).symm p)

@[simp] theorem mkPlaneCot_proj (q : E²) (p : E² →L[ℝ] ℝ) : (mkPlaneCot q p).proj = q := by rfl

theorem px_mkPlaneCot (q : E²) (p : E² →L[ℝ] ℝ) : px (mkPlaneCot q p) = p eX := by
  rw [px_apply, mkPlaneCot]; exact congrArg p (vecX_apply q)

theorem py_mkPlaneCot (q : E²) (p : E² →L[ℝ] ℝ) : py (mkPlaneCot q p) = p eY := by
  rw [py_apply, mkPlaneCot]; exact congrArg p (vecY_apply q)

private theorem px_eq_snd (z : CotangentBundle I₂ E²) : px z = (tangentCovCLE z.proj z.2) eX := by
  rw [px_apply]; exact congrArg (tangentCovCLE z.proj z.2) (vecX_apply z.proj)

private theorem py_eq_snd (z : CotangentBundle I₂ E²) : py z = (tangentCovCLE z.proj z.2) eY := by
  rw [py_apply]; exact congrArg (tangentCovCLE z.proj z.2) (vecY_apply z.proj)

/-- Fiberwise vertical derivative `D_p Ψ(α)` viewed directly on `E^2 →L[ℝ] ℝ`. -/
def planeVerticalDeriv (Ψ : BundleMapOverId I₂ E²) (α : CotangentBundle I₂ E²) :
    (E² →L[ℝ] ℝ) →L[ℝ] (E² →L[ℝ] ℝ) :=
  fderiv ℝ (fun p : E² →L[ℝ] ℝ ↦ tangentCovCLE α.proj (Ψ.fiberMap (mkPlaneCot α.proj p)))
    (tangentCovCLE α.proj α.2)

@[simp] theorem planeVerticalDeriv_apply_eq (Ψ : BundleMapOverId I₂ E²)
    (α : CotangentBundle I₂ E²) (δp : E² →L[ℝ] ℝ) (u : E²) :
    planeVerticalDeriv Ψ α δp u = verticalFiberDeriv Ψ α ((tangentCovCLE α.proj).symm δp) u := by
  dsimp only [planeVerticalDeriv]; rw [verticalFiberDeriv_apply]; rfl

/-- Coordinate formula for `planeVerticalDeriv Ψ α` and `verticalFiberDeriv Ψ α`. -/
theorem verticalFiberDeriv_plane_of_hasFDerivAt (Ψ : BundleMapOverId I₂ E²)
    (α : CotangentBundle I₂ E²) {m00 m01 m10 m11 : ℝ}
    (hx : HasFDerivAt (fun p : E² →L[ℝ] ℝ ↦ px (Ψ (mkPlaneCot α.proj p)))
      (m00 • pxFiber + m01 • pyFiber) (tangentCovCLE α.proj α.2))
    (hy : HasFDerivAt (fun p : E² →L[ℝ] ℝ ↦ py (Ψ (mkPlaneCot α.proj p)))
      (m10 • pxFiber + m11 • pyFiber) (tangentCovCLE α.proj α.2)) :
    (∀ δp : E² →L[ℝ] ℝ,
        verticalFiberDeriv Ψ α ((tangentCovCLE α.proj).symm δp) eX =
            m00 * δp eX + m01 * δp eY ∧
          verticalFiberDeriv Ψ α ((tangentCovCLE α.proj).symm δp) eY =
            m10 * δp eX + m11 * δp eY) ∧
      (∀ δp : E² →L[ℝ] ℝ,
        planeCovectorCLE (planeVerticalDeriv Ψ α δp) =
          ![m00 * δp eX + m01 * δp eY, m10 * δp eX + m11 * δp eY]) ∧
      LinearMap.toMatrix planeCovectorBasis planeCovectorBasis
          (planeVerticalDeriv Ψ α).toLinearMap = !![m00, m01; m10, m11] := by
  have hfm :
      (fun p : E² →L[ℝ] ℝ ↦ tangentCovCLE α.proj (Ψ.fiberMap (mkPlaneCot α.proj p))) =
      fun p ↦ px (Ψ (mkPlaneCot α.proj p)) • π₀ + py (Ψ (mkPlaneCot α.proj p)) • π₁ := by
    funext p; have hc := bundleMapOverId_fiberMap_eq_coord Ψ (mkPlaneCot α.proj p)
    rw [mkPlaneCot_proj] at hc; rw [hc, map_add, map_smul, map_smul]
    exact congrArg₂ (· + ·) (congrArg (_ • ·) (degreeOneEquiv_dxForm_eq_proj α.proj))
      (congrArg (_ • ·) (degreeOneEquiv_dyForm_eq_proj α.proj))
  have hvfd : planeVerticalDeriv Ψ α = (m00 • pxFiber + m01 • pyFiber).smulRight π₀ +
      (m10 • pxFiber + m11 • pyFiber).smulRight π₁ := by
    refine HasFDerivAt.fderiv ?_; rw [hfm]; exact (hx.smul_const π₀).add (hy.smul_const π₁)
  have hpv (δp : E² →L[ℝ] ℝ) : planeVerticalDeriv Ψ α δp eX = m00 * δp eX + m01 * δp eY ∧
      planeVerticalDeriv Ψ α δp eY = m10 * δp eX + m11 * δp eY := by
    rw [congrArg (fun L : (E² →L[ℝ] ℝ) →L[ℝ] (E² →L[ℝ] ℝ) ↦ L δp) hvfd]
    constructor <;> simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
      pxFiber_apply, pyFiber_apply, smul_eq_mul, proj_zero_eX, proj_zero_eY, proj_one_eX,
      proj_one_eY] <;> ring
  refine ⟨fun δp ↦ ?_,
    fun δp ↦ by rw [planeCovectorCLE_apply, (hpv δp).1, (hpv δp).2], ?_⟩
  · rw [← planeVerticalDeriv_apply_eq, ← planeVerticalDeriv_apply_eq]; exact hpv δp
  · have h0 : planeCovectorBasis 0 = π₀ :=
      (planeCovectorBasis_zero α.proj).trans (degreeOneEquiv_dxForm_eq_proj α.proj)
    have h1 : planeCovectorBasis 1 = π₁ :=
      (planeCovectorBasis_one α.proj).trans (degreeOneEquiv_dyForm_eq_proj α.proj)
    ext i j; rw [LinearMap.toMatrix_apply]; fin_cases i <;> fin_cases j <;> dsimp
    · rw [(planeCovectorBasis_repr _).1, (hpv _).1, h0, proj_zero_eX, proj_zero_eY]; ring
    · rw [(planeCovectorBasis_repr _).1, (hpv _).1, h1, proj_one_eX, proj_one_eY]; ring
    · rw [(planeCovectorBasis_repr _).2, (hpv _).2, h0, proj_zero_eX, proj_zero_eY]; ring
    · rw [(planeCovectorBasis_repr _).2, (hpv _).2, h1, proj_one_eX, proj_one_eY]; ring

private theorem linearEquiv_conj_pow_plane {U W : Type*} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup W] [Module ℝ W] (e : U ≃ₗ[ℝ] W) (f : Module.End ℝ U) :
    ∀ m : ℕ, e.conj (f ^ m) = e.conj f ^ m
  | 0 => LinearMap.ext fun _ ↦ e.apply_symm_apply _
  | m + 1 => by
    rw [pow_succ', pow_succ', ← linearEquiv_conj_pow_plane e f m]; exact e.conj_comp _ _

private theorem trace_tangentCovEquiv_pow (Ψ : BundleMapOverId I₂ E²)
    (α : CotangentBundle I₂ E²) (l : ℕ) :
    LinearMap.trace ℝ (TangentSpace I₂ α.proj →L[ℝ] ℝ)
        ((verticalFiberDeriv Ψ α).toLinearMap ^ l) =
      LinearMap.trace ℝ (E² →L[ℝ] ℝ) ((planeVerticalDeriv Ψ α).toLinearMap ^ l) := by
  let ψF := (tangentCovCLE α.proj).toLinearEquiv
  have h1 : ψF.conj (verticalFiberDeriv Ψ α).toLinearMap =
      (planeVerticalDeriv Ψ α).toLinearMap := by
    ext p u; exact (planeVerticalDeriv_apply_eq Ψ α p u).symm
  rw [← LinearMap.trace_conj' _ ψF, linearEquiv_conj_pow_plane ψF _ l, h1]

private theorem traceCotangentEnd_pow_one (Ψ : BundleMapOverId I₂ E²)
    (α : CotangentBundle I₂ E²) :
    traceCotangentEnd (cotangentEndPow (foulingOperator Ψ) 1) α =
      traceCotangentEnd (foulingOperator Ψ) α :=
  congrArg (fun T ↦ traceCotangentEnd T α) (by ext _ _ _; rw [cotangentEndPow_one_apply])

/-- Trace formulas for `L_Ψ` (`l = 1`) and `L_Ψ^2` (`l = 2`) from the matrix of `D_p Ψ`. -/
theorem traceCotangentEnd_foulingOperator_one_two_of_toMatrix (Ψ : BundleMapOverId I₂ E²)
    (α : CotangentBundle I₂ E²) {m00 m01 m10 m11 : ℝ}
    (hmat : LinearMap.toMatrix planeCovectorBasis planeCovectorBasis
      (planeVerticalDeriv Ψ α).toLinearMap = !![m00, m01; m10, m11]) :
    traceCotangentEnd (foulingOperator Ψ) α = 2 * (m00 + m11) ∧
      traceCotangentEnd (cotangentEndPow (foulingOperator Ψ) 2) α =
        2 * (m00 ^ 2 + 2 * m01 * m10 + m11 ^ 2) := by
  have hm2 : (!![m00, m01; m10, m11] ^ 2) 0 0 = m00 * m00 + m01 * m10 ∧
      (!![m00, m01; m10, m11] ^ 2) 1 1 = m10 * m01 + m11 * m11 := by simp [sq, Matrix.mul_apply]
  rw [← traceCotangentEnd_pow_one, trace_foulingOperator_pow_eq_two_mul_trace_fderiv_pow Ψ 1 α,
    trace_foulingOperator_pow_eq_two_mul_trace_fderiv_pow Ψ 2 α, trace_tangentCovEquiv_pow Ψ α 1,
    trace_tangentCovEquiv_pow Ψ α 2, LinearMap.trace_eq_matrix_trace ℝ planeCovectorBasis,
    LinearMap.trace_eq_matrix_trace ℝ planeCovectorBasis, pow_one,
    ← LinearMap.toMatrix_pow planeCovectorBasis, hmat, Matrix.trace_fin_two, Matrix.trace_fin_two,
    hm2.1, hm2.2]
  exact ⟨by simp, by ring⟩

/-- Constancy of `\mathrm{Tr}(L_Ψ^l)` for all `l` when `planeVerticalDeriv Ψ α` is constant. -/
theorem traceCotangentEnd_foulingOperator_pow_const_of_eq (Ψ : BundleMapOverId I₂ E²)
    (L : (E² →L[ℝ] ℝ) →L[ℝ] (E² →L[ℝ] ℝ))
    (hL : ∀ α : CotangentBundle I₂ E², planeVerticalDeriv Ψ α = L)
    (l : ℕ) (α β : CotangentBundle I₂ E²) :
    traceCotangentEnd (cotangentEndPow (foulingOperator Ψ) l) α =
      traceCotangentEnd (cotangentEndPow (foulingOperator Ψ) l) β := by
  rw [trace_foulingOperator_pow_eq_two_mul_trace_fderiv_pow Ψ l α,
    trace_foulingOperator_pow_eq_two_mul_trace_fderiv_pow Ψ l β,
    trace_tangentCovEquiv_pow Ψ α l, trace_tangentCovEquiv_pow Ψ β l, hL α, hL β]

/-- Constancy of `\mathrm{Tr}(L_Ψ^l)` when the matrix of `planeVerticalDeriv Ψ α` is constant. -/
theorem traceCotangentEnd_foulingOperator_pow_const_of_matrix (Ψ : BundleMapOverId I₂ E²)
    (m00 m01 m10 m11 : ℝ)
    (hmat : ∀ α : CotangentBundle I₂ E²,
      LinearMap.toMatrix planeCovectorBasis planeCovectorBasis
        (planeVerticalDeriv Ψ α).toLinearMap = !![m00, m01; m10, m11])
    (l : ℕ) (α β : CotangentBundle I₂ E²) :
    traceCotangentEnd (cotangentEndPow (foulingOperator Ψ) l) α =
      traceCotangentEnd (cotangentEndPow (foulingOperator Ψ) l) β := by
  rw [trace_foulingOperator_pow_eq_two_mul_trace_fderiv_pow Ψ l α,
    trace_foulingOperator_pow_eq_two_mul_trace_fderiv_pow Ψ l β, trace_tangentCovEquiv_pow Ψ α l,
    trace_tangentCovEquiv_pow Ψ β l, LinearMap.trace_eq_matrix_trace ℝ planeCovectorBasis,
    LinearMap.trace_eq_matrix_trace ℝ planeCovectorBasis,
    ← LinearMap.toMatrix_pow planeCovectorBasis, ← LinearMap.toMatrix_pow planeCovectorBasis,
    hmat α, hmat β]

private theorem cotangentExtChart_eq (α z : CotangentBundle I₂ E²) :
    extChartAt I₂c α z = (z.proj, tangentCovCLE z.proj z.2) := by
  have h := TauCeti.CotangentBundle.extChartAt_apply α z
  rwa [TangentBundle.symmL_model_space] at h

/-- Canonical identification `TangentSpace I₂c α ≃L[ℝ] (E^2 × (E^2 →L[ℝ] ℝ))`. -/
def cotangentTangCLE (α : CotangentBundle I₂ E²) :
    TangentSpace I₂c α ≃L[ℝ] (E² × (E² →L[ℝ] ℝ)) :=
  { toFun := id, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl, invFun := id,
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
    continuous_toFun := continuous_id, continuous_invFun := continuous_id }

private theorem mvfderiv_cot_of_hasFDerivAt (f : C^∞⟮I₂c, CotangentBundle I₂ E²; ℝ⟯)
    (F : E² × (E² →L[ℝ] ℝ) → ℝ) {DF : (E² × (E² →L[ℝ] ℝ)) →L[ℝ] ℝ}
    (hF : ∀ z : CotangentBundle I₂ E², f z = F (z.proj, tangentCovCLE z.proj z.2))
    (α : CotangentBundle I₂ E²) (hDF : HasFDerivAt F DF (α.proj, tangentCovCLE α.proj α.2))
    (v : TangentSpace I₂c α) :
    mvfderiv I₂c f α v = DF (cotangentTangCLE α v) := by
  have hm : HasMFDerivAt I₂c 𝓘(ℝ, ℝ) f α DF := by
    refine ⟨f.contMDiff.continuous.continuousAt, ?_⟩
    have hDF' : HasFDerivAt F DF (extChartAt I₂c α α) := by rw [cotangentExtChart_eq]; exact hDF
    refine hDF'.hasFDerivWithinAt.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [extChartAt_target_mem_nhdsWithin α] with w hw
      have hrt := (extChartAt I₂c α).right_inv hw; rw [cotangentExtChart_eq] at hrt
      simp only [writtenInExtChartAt, Function.comp_apply, extChartAt_model_space_eq_id,
        PartialEquiv.refl_coe, id_eq, hF]
      exact congrArg F hrt
    · dsimp only [writtenInExtChartAt, Function.comp_apply]
      rw [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq,
        (extChartAt I₂c α).left_inv (mem_extChartAt_source α), hF, cotangentExtChart_eq]
  rw [mvfderiv_apply_eq_mfderiv_apply, hm.mfderiv]; rfl

private theorem hasFDerivAt_half_sq_add (c₁ c₂ : (E² × (E² →L[ℝ] ℝ)) →L[ℝ] ℝ)
    (z : E² × (E² →L[ℝ] ℝ)) :
    HasFDerivAt (fun w ↦ (2⁻¹ : ℝ) * (c₁ w ^ 2 + c₂ w ^ 2)) (c₁ z • c₁ + c₂ z • c₂) z := by
  have hsq (c : (E² × (E² →L[ℝ] ℝ)) →L[ℝ] ℝ) :
      HasFDerivAt (fun w ↦ c w * c w) ((2 * c z) • c) z :=
    (c.hasFDerivAt.mul c.hasFDerivAt).congr_fderiv (ContinuousLinearMap.ext fun u ↦ by
      simp only [add_apply, smul_apply, smul_eq_mul]; ring)
  refine (((hsq c₁).add (hsq c₂)).const_mul (2⁻¹ : ℝ)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun w ↦ by dsimp only; rw [Pi.add_apply]; ring)
    |>.congr_fderiv (ContinuousLinearMap.ext fun u ↦ ?_)
  change (2⁻¹ : ℝ) * ((2 * c₁ z) * c₁ u + (2 * c₂ z) * c₂ u) = c₁ z * c₁ u + c₂ z * c₂ u; ring

/-- Lift of `γ : E^2 →L[ℝ] ℝ` to a horizontal `1`-form covector on `T* E^2` at `α`. -/
def horizCotCov (α : CotangentBundle I₂ E²) (γ : E² →L[ℝ] ℝ) :
    TangentSpace I₂c α →L[ℝ] ℝ :=
  (γ.comp (ContinuousLinearMap.fst ℝ E² (E² →L[ℝ] ℝ))).comp
    (cotangentTangCLE α).toContinuousLinearMap

@[simp] theorem horizCotCov_apply (α : CotangentBundle I₂ E²) (γ : E² →L[ℝ] ℝ)
    (v : TangentSpace I₂c α) : horizCotCov α γ v = γ (cotangentTangCLE α v).1 := by rfl

theorem horizCotCov_ne_zero {α : CotangentBundle I₂ E²} {γ : E² →L[ℝ] ℝ} (hγ : γ ≠ 0) :
    horizCotCov α γ ≠ 0 := fun h ↦ hγ <| ContinuousLinearMap.ext fun u ↦ by
  simpa [horizCotCov_apply] using congrArg (fun L : TangentSpace I₂c α →L[ℝ] ℝ ↦
    L ((cotangentTangCLE α).symm (u, 0))) h

private theorem eval₂_symplecticForm_plane (α : CotangentBundle I₂ E²)
    (v w : TangentSpace I₂c α) :
    SmoothBundleForm.eval₂ (CotangentBundle.symplecticForm I₂ E²) α v w =
      (cotangentTangCLE α w).2 (cotangentTangCLE α v).1 -
        (cotangentTangCLE α v).2 (cotangentTangCLE α w).1 :=
  (CotangentBundle.eval₂_symplecticForm α v w).trans
    (strongDualCotangentSymplecticForm_apply (cotangentTangCLE α v) (cotangentTangCLE α w))

private theorem mfderiv_plane_vert (Ψ : BundleMapOverId I₂ E²) (α : CotangentBundle I₂ E²)
    (δp : E² →L[ℝ] ℝ) :
    cotangentTangCLE (Ψ α)
      (mfderiv I₂c I₂c Ψ α ((cotangentTangCLE α).symm (0, δp))) =
      (0, planeVerticalDeriv Ψ α δp) := by
  let p₀ : E² →L[ℝ] ℝ := tangentCovCLE α.proj α.2
  let ι : (E² →L[ℝ] ℝ) → CotangentBundle I₂ E² :=
    fun p ↦ TotalSpace.mk' (E² →L[ℝ] ℝ) (E := fun q ↦ TangentSpace I₂ q →L[ℝ] ℝ) α.proj p
  have hΨd : HasMFDerivAt I₂c I₂c Ψ (ι p₀) (mfderiv I₂c I₂c Ψ α) := by
    rw [show ι p₀ = α from by cases α; rfl]
    exact (Ψ.contMDiff.mdifferentiableAt (by simp) (x := α)).hasMFDerivAt
  have hcomp1 := hΨd.comp p₀ (TauCeti.CotangentBundle.hasMFDerivAt_mk (I := I₂) α.proj
    (hasMFDerivAt_id (I := 𝓘(ℝ, E² →L[ℝ] ℝ)) p₀))
  have hc_diff : DifferentiableAt ℝ
      (fun p : E² →L[ℝ] ℝ ↦ tangentCovCLE α.proj (Ψ.fiberMap (ι p))) p₀ :=
    ((by simpa [differentiableWithinAt_univ] using hcomp1.2.differentiableWithinAt :
        DifferentiableAt ℝ (writtenInExtChartAt 𝓘(ℝ, E² →L[ℝ] ℝ) I₂c p₀ (Ψ ∘ ι)) p₀
      ).snd).congr_of_eventuallyEq (Filter.Eventually.of_forall fun p ↦ by
        simp only [writtenInExtChartAt, Function.comp_apply, extChartAt_model_space_eq_id,
          PartialEquiv.refl_symm, PartialEquiv.refl_coe, id_eq]; rw [cotangentExtChart_eq])
  exact DFunLike.congr_fun (hcomp1.mfderiv.symm.trans
    (TauCeti.CotangentBundle.hasMFDerivAt_mk (I := I₂) α.proj
      hc_diff.hasFDerivAt.hasMFDerivAt).mfderiv) δp

private theorem flat_symplecticForm_inverse_horizCotCov (α : CotangentBundle I₂ E²)
    (γ : E² →L[ℝ] ℝ) :
    ((CotangentBundle.symplecticForm I₂ E²).flat α).inverse (horizCotCov α γ) =
      (cotangentTangCLE α).symm (0, -γ) := by
  have hnd := (CotangentBundle.isSymplectic_symplecticForm (I := I₂) (M := E²)).isNondegenerate
  apply (hnd.isInvertible_flat α).injective
  rw [(hnd.isInvertible_flat α).self_apply_inverse]
  refine ContinuousLinearMap.ext fun w ↦ ?_
  rw [SmoothTwoForm.flat_apply, eval₂_symplecticForm_plane, horizCotCov_apply,
    show cotangentTangCLE α ((cotangentTangCLE α).symm (0, -γ)) = (0, -γ) from rfl,
    map_zero, zero_sub, neg_apply, neg_neg]

/-- Horizontal covector action of `foulingOperator Ψ α`: `L_Ψ(π* γ) = π*(D_p Ψ(α)(γ))`. -/
theorem foulingOperator_horizCotCov (Ψ : BundleMapOverId I₂ E²)
    (α : CotangentBundle I₂ E²) (γ : E² →L[ℝ] ℝ) :
    foulingOperator Ψ α (horizCotCov α γ) = horizCotCov α (planeVerticalDeriv Ψ α γ) := by
  let D : (E² × (E² →L[ℝ] ℝ)) →L[ℝ] (E² × (E² →L[ℝ] ℝ)) := mfderiv I₂c I₂c Ψ α
  have hD_u : D (0, -γ) = (0, -planeVerticalDeriv Ψ α γ) := by
    have h := mfderiv_plane_vert Ψ α (-γ); rwa [map_neg (planeVerticalDeriv Ψ α)] at h
  apply ContinuousLinearMap.ext; intro w
  have hfst : (D (w : E² × (E² →L[ℝ] ℝ))).1 = (w : E² × (E² →L[ℝ] ℝ)).1 := by
    have hc := DFunLike.congr_fun (Bundle.mfderiv_proj_comp_mfderiv_of_proj_eq
      (Ψ.contMDiff.mdifferentiableAt (by simp)) Ψ.proj_apply) w
    rwa [ContinuousLinearMap.comp_apply, Bundle.mfderiv_proj, Bundle.mfderiv_proj] at hc
  have hflat : (pulledBackSymplecticForm Ψ).flat α
      ((cotangentTangCLE α).symm (0, -γ)) w =
      (D (w : E² × (E² →L[ℝ] ℝ))).2 (D (0, -γ)).1 -
        (D (0, -γ)).2 (D (w : E² × (E² →L[ℝ] ℝ))).1 := by
    rw [SmoothTwoForm.flat_apply, pulledBackSymplecticForm_def, SmoothForm.eval₂_mpullback,
      eval₂_symplecticForm_plane (Ψ α)]; rfl
  rw [foulingOperator_apply, ContinuousLinearMap.comp_apply,
    flat_symplecticForm_inverse_horizCotCov α γ, hflat, hD_u, hfst]
  dsimp only; rw [map_zero, zero_sub, neg_apply, neg_neg]; rfl

/-- An eigenvector of `planeVerticalDeriv Ψ α` lifts to one of `foulingOperator Ψ α`. -/
theorem hasEigenvector_foulingOperator_of_planeVerticalDeriv (Ψ : BundleMapOverId I₂ E²)
    (α : CotangentBundle I₂ E²) {γ : E² →L[ℝ] ℝ} {μ : ℝ} (hγ : γ ≠ 0)
    (heig : planeVerticalDeriv Ψ α γ = μ • γ) :
    Module.End.HasEigenvector (foulingOperator Ψ α).toLinearMap μ (horizCotCov α γ) := by
  rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff]
  refine ⟨?_, horizCotCov_ne_zero hγ⟩
  change foulingOperator Ψ α (horizCotCov α γ) = μ • horizCotCov α γ
  rw [foulingOperator_horizCotCov, heig]; ext v; simp [horizCotCov_apply]

private theorem hasFDerivAt_plane_affine (g : (E² →L[ℝ] ℝ) → ℝ) (c₀ a b : ℝ)
    (p₀ : E² →L[ℝ] ℝ) (hg : ∀ p, g p = c₀ + a * p eX + b * p eY) :
    HasFDerivAt g (a • pxFiber + b • pyFiber) p₀ :=
  (((hasFDerivAt_const c₀ p₀).add ((pxFiber.hasFDerivAt.const_mul a).add
    (pyFiber.hasFDerivAt.const_mul b))).congr_fderiv (by rw [zero_add])).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun p ↦ by
      dsimp only [Pi.add_apply]; rw [hg p, pxFiber_apply, pyFiber_apply]; ring)

private theorem hasFDerivAt_plane_quad (g : (E² →L[ℝ] ℝ) → ℝ) (c₀ a b q : ℝ)
    (p₀ : E² →L[ℝ] ℝ) (hg : ∀ p, g p = c₀ + a * p eX + b * p eY + (2⁻¹ : ℝ) * q * p eY ^ 2) :
    HasFDerivAt g (a • pxFiber + (b + q * pyFiber p₀) • pyFiber) p₀ :=
  ((((hasFDerivAt_const c₀ p₀).add ((pxFiber.hasFDerivAt.const_mul a).add
    (pyFiber.hasFDerivAt.const_mul b))).add
    ((pyFiber.hasFDerivAt.mul pyFiber.hasFDerivAt).const_mul ((2⁻¹ : ℝ) * q))).congr_fderiv
    (by ext u; simp only [add_apply, smul_apply, pxFiber_apply, pyFiber_apply, smul_eq_mul,
      zero_add]; ring)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun p ↦ by
      dsimp only [Pi.add_apply, Pi.mul_apply]; rw [hg p, pxFiber_apply, pyFiber_apply]; ring)

private theorem hasFDerivAt_plane_cubic (g : (E² →L[ℝ] ℝ) → ℝ) (f : (E² →L[ℝ] ℝ) →L[ℝ] ℝ)
    (a : ℝ) (p₀ : E² →L[ℝ] ℝ) (hg : ∀ p, g p = a * f p + (6⁻¹ : ℝ) * f p ^ 3) :
    HasFDerivAt g ((a + (2⁻¹ : ℝ) * f p₀ ^ 2) • f) p₀ :=
  (((f.hasFDerivAt.const_mul a).add
    ((f.hasFDerivAt.mul (f.hasFDerivAt.mul f.hasFDerivAt)).const_mul (6⁻¹ : ℝ))).congr_fderiv
    (ContinuousLinearMap.ext fun u ↦ by
      simp only [add_apply, smul_apply, Pi.mul_apply, smul_eq_mul]; ring)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun p ↦ by
      simp only [Pi.add_apply, Pi.mul_apply]; rw [hg p]; ring)

private theorem poissonBracket_eq_zero_of_mvfderiv_eq_zero
    (V : C^∞⟮I₂, E²; ℝ⟯) (f : C^∞⟮I₂c, CotangentBundle I₂ E²; ℝ⟯)
    (hf : ∀ α, mvfderiv I₂c f α
      (hamiltonianSection (mechanicalHamiltonian euclideanMetric2 V) α) = 0) :
    (CotangentBundle.symplecticForm I₂ E²).poissonBracket f
      (mechanicalHamiltonian euclideanMetric2 V) = 0 := by
  have hnd := (CotangentBundle.isSymplectic_symplecticForm (I := I₂) (M := E²)).isNondegenerate
  ext α; rw [hnd.poissonBracket_eq_mvfderiv, ← hamiltonianSection_apply, hf α, Pi.zero_apply]

private theorem isFirstIntegral_of_eq_trace {V : C^∞⟮I₂, E²; ℝ⟯} {Ψ : BundleMapOverId I₂ E²}
    (hΨ : IsFoulingMap (mechanicalHamiltonian euclideanMetric2 V) Ψ) (l : ℕ)
    (f : C^∞⟮I₂c, CotangentBundle I₂ E²; ℝ⟯)
    (hf : ∀ α, f α = traceCotangentEnd (cotangentEndPow (foulingOperator Ψ) l) α) (α) :
    mvfderiv I₂c f α
      (hamiltonianSection (mechanicalHamiltonian euclideanMetric2 V) α) = 0 := by
  rw [show (f : CotangentBundle I₂ E² → ℝ) =
    traceCotangentEnd (cotangentEndPow (foulingOperator Ψ) l) from funext hf]
  exact isFirstIntegral_trace_foulingOperator_pow hΨ l α

private def planeEnergyFDeriv (α : CotangentBundle I₂ E²) (k : Fin 2)
    (pk : (E² →L[ℝ] ℝ) →L[ℝ] ℝ) : (E² × (E² →L[ℝ] ℝ)) →L[ℝ] ℝ :=
  pk (tangentCovCLE α.proj α.2) • (pk.comp (ContinuousLinearMap.snd ℝ E² (E² →L[ℝ] ℝ))) +
    α.proj k • ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) k).comp
      (ContinuousLinearMap.fst ℝ E² (E² →L[ℝ] ℝ)))
private theorem planeEnergyFDeriv_apply (α : CotangentBundle I₂ E²) (k : Fin 2)
    (pk : (E² →L[ℝ] ℝ) →L[ℝ] ℝ) (w : E² × (E² →L[ℝ] ℝ)) :
    planeEnergyFDeriv α k pk w = pk (tangentCovCLE α.proj α.2) * pk w.2 + α.proj k * w.1 k := rfl
private theorem hasFDerivAt_planeEnergy (α : CotangentBundle I₂ E²) (k : Fin 2)
    (pk : (E² →L[ℝ] ℝ) →L[ℝ] ℝ) :
    HasFDerivAt (fun w : E² × (E² →L[ℝ] ℝ) ↦ (2⁻¹ : ℝ) * (pk w.2 ^ 2 + w.1 k ^ 2))
      (planeEnergyFDeriv α k pk) (α.proj, tangentCovCLE α.proj α.2) :=
  hasFDerivAt_half_sq_add (pk.comp (ContinuousLinearMap.snd ℝ E² (E² →L[ℝ] ℝ)))
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) k).comp
      (ContinuousLinearMap.fst ℝ E² (E² →L[ℝ] ℝ))) (α.proj, tangentCovCLE α.proj α.2)
private theorem hs_coords (V : C^∞⟮I₂, E²; ℝ⟯) (α : CotangentBundle I₂ E²) :
    let v := cotangentTangCLE α (hamiltonianSection (mechanicalHamiltonian euclideanMetric2 V) α)
    v.1 0 = px α ∧ v.1 1 = py α ∧ v.2 eX = -partialX V α.proj ∧ v.2 eY = -partialY V α.proj := by
  intro v; have hh := hamiltonianSection_mechanicalHamiltonian_euclideanMetric2 V α
  have hf : v.1 = px α • eX + py α • eY := by dsimp only [v]; rw [hh]; rfl
  have hs (u : E²) : v.2 u = -(partialX V α.proj * u 0 + partialY V α.proj * u 1) := by
    dsimp only [v]; rw [hh]; let uT : TangentSpace I₂ α.proj := u
    change -(partialX V α.proj * degreeOneEquiv dxForm α.proj uT +
      partialY V α.proj * degreeOneEquiv dyForm α.proj uT) = _
    rw [degreeOneEquiv_dxForm_apply, degreeOneEquiv_dyForm_apply]; rfl
  exact ⟨by rw [hf]; simp, by rw [hf]; simp, by rw [hs]; simp, by rw [hs]; simp⟩

end PlaneTraceHelpers

/-! ### Example 5.1: Isotropic harmonic oscillator (`ReebCosy.tex`, lines 1019–1039) -/

section Example5_1

/-- Isotropic harmonic oscillator potential `V(x, y) = (1/2)(x^2 + y^2)` on `E^2`. -/
def vHarmonic : C^∞⟮I₂, E²; ℝ⟯ := (2⁻¹ : ℝ) • (coordX ^ 2 + coordY ^ 2)

theorem V_harmonic_def : vHarmonic = (2⁻¹ : ℝ) • (coordX ^ 2 + coordY ^ 2) := by rfl

@[simp] theorem V_harmonic_apply (q : E²) : vHarmonic q = (2⁻¹ : ℝ) * (q 0 ^ 2 + q 1 ^ 2) := by
  simp [V_harmonic_def, smul_eq_mul]; ring

@[simp] theorem partialX_V_harmonic : partialX vHarmonic = coordX := by
  rw [V_harmonic_def, partialX_smul, partialX_add, sq, sq, partialX_mul, partialX_mul,
    partialX_coordX, partialX_coordY]; ext q; simp [smul_eq_mul]; ring

@[simp] theorem partialY_V_harmonic : partialY vHarmonic = coordY := by
  rw [V_harmonic_def, partialY_smul, partialY_add, sq, sq, partialY_mul, partialY_mul,
    partialY_coordX, partialY_coordY]; ext q; simp [smul_eq_mul]; ring

/-- Component `A_0 = x y` of Example 5.1. -/
def ex51A0 : C^∞⟮I₂, E²; ℝ⟯ := coordX * coordY

/-- Component `B_0 = (1/2) x^2` of Example 5.1. -/
def ex51B0 : C^∞⟮I₂, E²; ℝ⟯ := (2⁻¹ : ℝ) • coordX ^ 2

theorem ex5_1_A0_def : ex51A0 = coordX * coordY := by rfl
theorem ex5_1_B0_def : ex51B0 = (2⁻¹ : ℝ) • coordX ^ 2 := by rfl

@[simp] theorem ex5_1_A0_apply (q : E²) : ex51A0 q = q 0 * q 1 := by simp [ex5_1_A0_def]
@[simp] theorem ex5_1_B0_apply (q : E²) : ex51B0 q = (2⁻¹ : ℝ) * q 0 ^ 2 := by
  simp [ex5_1_B0_def, smul_eq_mul]

/-- Equation for Example 5.1: `∂_x((1/2) x^2) - ∂_y(xy) = x - x = 0`. -/
theorem ex5_1_condT0 : partialX ex51B0 - partialY ex51A0 = 0 := by
  rw [ex5_1_B0_def, ex5_1_A0_def, partialX_smul, sq, partialX_mul, partialY_mul,
    partialX_coordX, partialY_coordX, partialY_coordY]; ext q; simp [smul_eq_mul]; ring

/-- Degree-1 polynomial bundle map `Ψ_T = Ψ_{T_0} + Ψ_{T_1}` of Example 5.1. -/
def ex51BundleMap (a₁ b₁ c₁ : ℝ) : BundleMapOverId I₂ E² :=
  bundleMapOfTensor euclideanMetric2 (ofVectorField (ex51A0 • vecX + ex51B0 • vecY)) +
    bundleMapOfTensor euclideanMetric2
      (planeSymmTensor1 (constFun a₁) (constFun b₁) (constFun c₁))

theorem ex5_1_bundleMap_def (a₁ b₁ c₁ : ℝ) :
    ex51BundleMap a₁ b₁ c₁ =
      bundleMapOfTensor euclideanMetric2 (ofVectorField (ex51A0 • vecX + ex51B0 • vecY)) +
        bundleMapOfTensor euclideanMetric2
          (planeSymmTensor1 (constFun a₁) (constFun b₁) (constFun c₁)) := by rfl

/-- Coordinate formula for `ex51BundleMap` (`ReebCosy.tex`, line 1030):
`Ψ_T(x, y, p_x, p_y) = (x, y, xy + a_1 p_x + b_1 p_y, (1/2) x^2 + b_1 p_x + c_1 p_y)`. -/
theorem ex5_1_bundleMap_apply (a₁ b₁ c₁ : ℝ) (α : CotangentBundle I₂ E²) :
    (ex51BundleMap a₁ b₁ c₁ α).proj = α.proj ∧
      px (ex51BundleMap a₁ b₁ c₁ α) = α.proj 0 * α.proj 1 + a₁ * px α + b₁ * py α ∧
      py (ex51BundleMap a₁ b₁ c₁ α) = (2⁻¹ : ℝ) * α.proj 0 ^ 2 + b₁ * px α + c₁ * py α := by
  rw [ex5_1_bundleMap_def]
  simpa only [ex5_1_A0_apply, ex5_1_B0_apply] using
    plane_deg1_bundleMap_apply ex51A0 ex51B0 a₁ b₁ c₁ α

/-- **Example 5.1** (`ReebCosy.tex`, lines 1019–1039): `ex51BundleMap a₁ b₁ c₁` is a fouling map
for `H = (1/2)(p_x^2 + p_y^2) + (1/2)(x^2 + y^2)` for all `a₁, b₁, c₁ : ℝ`. -/
theorem isFoulingMap_ex5_1 (a₁ b₁ c₁ : ℝ) :
    IsFoulingMap (mechanicalHamiltonian euclideanMetric2 vHarmonic)
      (ex51BundleMap a₁ b₁ c₁) := by
  rw [ex5_1_bundleMap_def, isFoulingMap_plane_deg1_iff]
  refine ⟨ex5_1_condT0, a₁, b₁, c₁, rfl, rfl, rfl, ?_⟩
  rw [partialX_V_harmonic, partialY_V_harmonic, partialY_coordX, partialY_coordY, partialX_coordX]
  ext q; simp

/-- Quadratic first integrals `K = (a_1/2)(p_x^2 + x^2) + (c_1/2)(p_y^2 + y^2) + b_1(p_x p_y + xy)`
of the isotropic harmonic oscillator (`ReebCosy.tex`, lines 1034–1036). -/
def ex51QuadraticIntegral (a₁ b₁ c₁ : ℝ) : C^∞⟮I₂c, CotangentBundle I₂ E²; ℝ⟯ :=
  (a₁ / 2) • (px ^ 2 + basicFunction coordX ^ 2) +
    (c₁ / 2) • (py ^ 2 + basicFunction coordY ^ 2) +
    b₁ • (px * py + basicFunction coordX * basicFunction coordY)
theorem ex5_1_quadraticIntegral_def (a₁ b₁ c₁ : ℝ) :
    ex51QuadraticIntegral a₁ b₁ c₁ = (a₁ / 2) • (px ^ 2 + basicFunction coordX ^ 2) +
      (c₁ / 2) • (py ^ 2 + basicFunction coordY ^ 2) +
      b₁ • (px * py + basicFunction coordX * basicFunction coordY) := by rfl
@[simp] theorem ex5_1_quadraticIntegral_apply (a₁ b₁ c₁ : ℝ) (α : CotangentBundle I₂ E²) :
    ex51QuadraticIntegral a₁ b₁ c₁ α = (a₁ / 2) * (px α ^ 2 + α.proj 0 ^ 2) +
      (c₁ / 2) * (py α ^ 2 + α.proj 1 ^ 2) + b₁ * (px α * py α + α.proj 0 * α.proj 1) := by
  simp [ex5_1_quadraticIntegral_def, smul_eq_mul]; ring

private def ex5_1_linFiber (a₁ b₁ c₁ : ℝ) : (E² →L[ℝ] ℝ) →L[ℝ] (E² →L[ℝ] ℝ) :=
  (a₁ • pxFiber + b₁ • pyFiber).smulRight π₀ + (b₁ • pxFiber + c₁ • pyFiber).smulRight π₁
private theorem ex5_1_linFiber_apply (a₁ b₁ c₁ : ℝ) (p : E² →L[ℝ] ℝ) (q : E²) :
    ex5_1_linFiber a₁ b₁ c₁ p q =
      (a₁ * p eX + b₁ * p eY) * q 0 + (b₁ * p eX + c₁ * p eY) * q 1 := by
  simp only [ex5_1_linFiber, add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
    pxFiber_apply, pyFiber_apply, smul_eq_mul]; rfl
private theorem mextDerivₗ_ofFunction_eval (f : C^∞⟮I₂c, CotangentBundle I₂ E²; ℝ⟯)
    (α : CotangentBundle I₂ E²) (v : TangentSpace I₂c α) :
    (mextDerivₗ I₂c 0 (SmoothForm.ofFunction f)).1 α ![v] = mvfderiv I₂c f α v := by
  rw [show (mextDerivₗ I₂c 0 (SmoothForm.ofFunction f)).1 =
      (mextDerivₗ I₂c 0 (SmoothForm.ofFunction f) : RoughForm I₂c (CotangentBundle I₂ E²) ℝ 1)
    from rfl, mextDerivₗ_apply, SmoothForm.coe_ofFunction, mextDeriv_ofFunction]; rfl
private theorem ex5_1_linMap_mfderiv (a₁ b₁ c₁ : ℝ) (α : CotangentBundle I₂ E²) :
    mfderiv I₂c I₂c (bundleMapOfTensor euclideanMetric2
        (planeSymmTensor1 (constFun a₁) (constFun b₁) (constFun c₁))) α =
      ContinuousLinearMap.prodMap (ContinuousLinearMap.id ℝ E²) (ex5_1_linFiber a₁ b₁ c₁) := by
  let Ψ₁ : BundleMapOverId I₂ E² := bundleMapOfTensor euclideanMetric2
    (planeSymmTensor1 (constFun a₁) (constFun b₁) (constFun c₁))
  let L := ContinuousLinearMap.prodMap (ContinuousLinearMap.id ℝ E²) (ex5_1_linFiber a₁ b₁ c₁)
  have hchart (z : CotangentBundle I₂ E²) :
      extChartAt I₂c (Ψ₁ α) (Ψ₁ z) = L (extChartAt I₂c α z) := by
    rw [cotangentExtChart_eq, cotangentExtChart_eq]; refine Prod.ext (Ψ₁.proj_apply z) ?_
    have hxy := plane_deg1_tensor_bundleMap_px_py (constFun a₁) (constFun b₁) (constFun c₁) z
    simp only [constFun_apply] at hxy
    change tangentCovCLE z.proj (Ψ₁.fiberMap z) = ex5_1_linFiber a₁ b₁ c₁ (tangentCovCLE z.proj z.2)
    rw [bundleMapOverId_fiberMap_eq_coord Ψ₁ z, map_add, map_smul, map_smul,
      degreeOneEquiv_dxForm_eq_proj, degreeOneEquiv_dyForm_eq_proj, hxy.1, hxy.2, px_eq_snd,
      py_eq_snd]
    ext u; exact (ex5_1_linFiber_apply a₁ b₁ c₁ _ u).symm
  exact HasMFDerivAt.mfderiv ⟨Ψ₁.contMDiff.continuous.continuousAt,
    L.hasFDerivAt.hasFDerivWithinAt.congr_of_eventuallyEq
      (by filter_upwards [extChartAt_target_mem_nhdsWithin α] with y hy
          exact (hchart _).trans (congrArg L ((extChartAt I₂c α).right_inv hy)))
      ((hchart _).trans (congrArg (L ∘ extChartAt I₂c α)
        ((extChartAt I₂c α).left_inv (mem_extChartAt_source α))))⟩
private theorem eval₂_pulledBackSymplecticForm_lin (a₁ b₁ c₁ : ℝ)
    (α : CotangentBundle I₂ E²) (u w : TangentSpace I₂c α) :
    let U := cotangentTangCLE α u; let W := cotangentTangCLE α w
    (pulledBackSymplecticForm (bundleMapOfTensor euclideanMetric2
        (planeSymmTensor1 (constFun a₁) (constFun b₁) (constFun c₁)))).1 α ![u, w] =
      ((a₁ * W.2 eX + b₁ * W.2 eY) * U.1 0 + (b₁ * W.2 eX + c₁ * W.2 eY) * U.1 1) -
      ((a₁ * U.2 eX + b₁ * U.2 eY) * W.1 0 + (b₁ * U.2 eX + c₁ * U.2 eY) * W.1 1) := by
  intro U W; refine (SmoothBundleForm.eval₂_apply _ α u w).symm.trans ?_
  rw [pulledBackSymplecticForm_def, SmoothForm.eval₂_mpullback, ex5_1_linMap_mfderiv,
    eval₂_symplecticForm_plane]
  exact congrArg₂ (· - ·) (ex5_1_linFiber_apply a₁ b₁ c₁ W.2 U.1)
    (ex5_1_linFiber_apply a₁ b₁ c₁ U.2 W.1)
private theorem ex5_1_quadraticIntegral_mvfderiv (a₁ b₁ c₁ : ℝ) (α : CotangentBundle I₂ E²)
    (v : TangentSpace I₂c α) :
    let V := cotangentTangCLE α v
    mvfderiv I₂c (ex51QuadraticIntegral a₁ b₁ c₁) α v =
      (a₁ * px α + b₁ * py α) * V.2 eX + (b₁ * px α + c₁ * py α) * V.2 eY +
        (a₁ * α.proj 0 + b₁ * α.proj 1) * V.1 0 + (b₁ * α.proj 0 + c₁ * α.proj 1) * V.1 1 := by
  intro V; let snd := ContinuousLinearMap.snd ℝ E² (E² →L[ℝ] ℝ)
  let fst := ContinuousLinearMap.fst ℝ E² (E² →L[ℝ] ℝ)
  have hK := (((hasFDerivAt_planeEnergy α 0 pxFiber).const_mul a₁).add
    ((hasFDerivAt_planeEnergy α 1 pyFiber).const_mul c₁)).add
      ((((pxFiber.comp snd).hasFDerivAt.mul (pyFiber.comp snd).hasFDerivAt).add
        (((π₀).comp fst).hasFDerivAt.mul ((π₁).comp fst).hasFDerivAt)).const_mul b₁)
  rw [mvfderiv_cot_of_hasFDerivAt (ex51QuadraticIntegral a₁ b₁ c₁) _ (fun z ↦ by
      rw [ex5_1_quadraticIntegral_apply, px_eq_snd, py_eq_snd]
      simp only [Pi.add_apply, Pi.mul_apply, snd, fst, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', pxFiber_apply, pyFiber_apply,
        PiLp.proj_apply]; ring) α hK]
  simp only [V, add_apply, smul_apply, planeEnergyFDeriv_apply, snd, fst,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    pxFiber_apply, pyFiber_apply, PiLp.proj_apply, smul_eq_mul, ← px_eq_snd, ← py_eq_snd]; ring
private theorem ex5_1_pulledBackSymplecticForm_eq (a₁ b₁ c₁ : ℝ) :
    pulledBackSymplecticForm (ex51BundleMap a₁ b₁ c₁) =
      pulledBackSymplecticForm (bundleMapOfTensor euclideanMetric2
        (planeSymmTensor1 (constFun a₁) (constFun b₁) (constFun c₁))) := by
  rw [ex5_1_bundleMap_def, pulledBackSymplecticForm_add,
    (isClosed_flat_pulledBackSymplecticForm_eq_zero euclideanMetric2
      ((isClosed_flatVectorField_plane_iff _ _).mpr ex5_1_condT0)).1, zero_add]

/-- Exactness identity (`ReebCosy.tex`, line 1034):
`i_{X_H} ω_{Ψ_T} = d((a_1 / 2)(p_x^2 + x^2) + (c_1 / 2)(p_y^2 + y^2) + b_1 (p_x p_y + x y))`. -/
theorem ex5_1_interior_pulledBackSymplecticForm (a₁ b₁ c₁ : ℝ) :
    (pulledBackSymplecticForm (ex51BundleMap a₁ b₁ c₁)).interior
        (hamiltonianSection (mechanicalHamiltonian euclideanMetric2 vHarmonic)) =
      mextDerivₗ I₂c 0 (SmoothForm.ofFunction (ex51QuadraticIntegral a₁ b₁ c₁)) := by
  refine (congrArg (fun φ ↦ SmoothForm.interior φ _)
    (ex5_1_pulledBackSymplecticForm_eq a₁ b₁ c₁)).trans ?_
  ext α v; rw [show v = ![v 0] from funext fun i ↦ by fin_cases i; rfl]
  refine (SmoothForm.interior_apply _ _ α ![v 0]).trans
    ((eval₂_pulledBackSymplecticForm_lin a₁ b₁ c₁ α _ (v 0)).trans ?_)
  refine Eq.trans ?_ ((mextDerivₗ_ofFunction_eval (ex51QuadraticIntegral a₁ b₁ c₁) α (v 0)).trans
    (ex5_1_quadraticIntegral_mvfderiv a₁ b₁ c₁ α (v 0))).symm
  have hc := hs_coords vHarmonic α
  rw [partialX_V_harmonic, partialY_V_harmonic, coordX_apply, coordY_apply] at hc
  exact (fun {x y p q dx dy dp dq ux uy up uq : ℝ} (h1 : dx = p) (h2 : dy = q) (h3 : dp = -x)
      (h4 : dq = -y) ↦ (by rw [h1, h2, h3, h4]; ring :
        ((a₁ * up + b₁ * uq) * dx + (b₁ * up + c₁ * uq) * dy) -
          ((a₁ * dp + b₁ * dq) * ux + (b₁ * dp + c₁ * dq) * uy) =
        (a₁ * p + b₁ * q) * up + (b₁ * p + c₁ * q) * uq +
          (a₁ * x + b₁ * y) * ux + (b₁ * x + c₁ * y) * uy)) hc.1 hc.2.1 hc.2.2.1 hc.2.2.2

/-- Each `ex51QuadraticIntegral a₁ b₁ c₁` is a first integral of `X_H` (`ReebCosy.tex`, 1036). -/
theorem ex5_1_quadraticIntegral_mvfderiv_eq_zero (a₁ b₁ c₁ : ℝ) (α : CotangentBundle I₂ E²) :
    mvfderiv I₂c (ex51QuadraticIntegral a₁ b₁ c₁) α
      (hamiltonianSection (mechanicalHamiltonian euclideanMetric2 vHarmonic) α) = 0 := by
  let x := hamiltonianSection (mechanicalHamiltonian euclideanMetric2 vHarmonic) α
  have h := congrArg (fun φ : SmoothForm I₂c (CotangentBundle I₂ E²) ℝ 1 ↦ φ.1 α ![x])
    (ex5_1_interior_pulledBackSymplecticForm a₁ b₁ c₁)
  rw [mextDerivₗ_ofFunction_eval] at h
  refine h.symm.trans ((SmoothForm.interior_apply _ _ α ![x]).trans ?_)
  exact ((pulledBackSymplecticForm (ex51BundleMap a₁ b₁ c₁)).1 α).map_eq_zero_of_eq
    (Matrix.vecCons x ![x]) (i := (0 : Fin 2)) (j := 1) (by simp) (by decide)

/-- Each `ex51QuadraticIntegral a₁ b₁ c₁` Poisson-commutes with `H` (`ReebCosy.tex`, 1036). -/
theorem ex5_1_quadraticIntegral_poissonBracket_eq_zero (a₁ b₁ c₁ : ℝ) :
    (CotangentBundle.symplecticForm I₂ E²).poissonBracket
        (ex51QuadraticIntegral a₁ b₁ c₁) (mechanicalHamiltonian euclideanMetric2 vHarmonic) =
      0 :=
  poissonBracket_eq_zero_of_mvfderiv_eq_zero vHarmonic (ex51QuadraticIntegral a₁ b₁ c₁)
    (ex5_1_quadraticIntegral_mvfderiv_eq_zero a₁ b₁ c₁)

/-- The `[NOT87, CR88]` specialization `(a_1, b_1, c_1) = (2, -1, 1)` of Example 5.1. -/
def ex51SpecialMap : BundleMapOverId I₂ E² := ex51BundleMap 2 (-1) 1

theorem ex5_1_specialMap_def : ex51SpecialMap = ex51BundleMap 2 (-1) 1 := by rfl

/-- `ex51SpecialMap` is a fouling map for the isotropic harmonic oscillator. -/
theorem isFoulingMap_ex5_1_special :
    IsFoulingMap (mechanicalHamiltonian euclideanMetric2 vHarmonic) ex51SpecialMap :=
  isFoulingMap_ex5_1 2 (-1) 1

/-- Coordinate formula for `ex51SpecialMap`:
`(x, y, xy + 2 p_x - p_y, (1/2) x^2 - p_x + p_y)`. -/
theorem ex5_1_specialMap_apply (α : CotangentBundle I₂ E²) :
    (ex51SpecialMap α).proj = α.proj ∧
      px (ex51SpecialMap α) = α.proj 0 * α.proj 1 + 2 * px α - py α ∧
      py (ex51SpecialMap α) = (2⁻¹ : ℝ) * α.proj 0 ^ 2 - px α + py α := by
  rw [ex5_1_specialMap_def]; have h := ex5_1_bundleMap_apply 2 (-1) 1 α
  exact ⟨h.1, by rw [h.2.1]; ring, by rw [h.2.2]; ring⟩

private theorem ex5_1_verticalDeriv_facts (a₁ b₁ c₁ : ℝ) (α : CotangentBundle I₂ E²) :
    (∀ δp : E² →L[ℝ] ℝ,
        planeVerticalDeriv (ex51BundleMap a₁ b₁ c₁) α δp eX = a₁ * δp eX + b₁ * δp eY ∧
          planeVerticalDeriv (ex51BundleMap a₁ b₁ c₁) α δp eY = b₁ * δp eX + c₁ * δp eY) ∧
      LinearMap.toMatrix planeCovectorBasis planeCovectorBasis
          (planeVerticalDeriv (ex51BundleMap a₁ b₁ c₁) α).toLinearMap =
        !![a₁, b₁; b₁, c₁] := by
  have hres := verticalFiberDeriv_plane_of_hasFDerivAt (ex51BundleMap a₁ b₁ c₁) α
    (hasFDerivAt_plane_affine _ (α.proj 0 * α.proj 1) a₁ b₁ _ fun p ↦ by
      simpa only [mkPlaneCot_proj, px_mkPlaneCot, py_mkPlaneCot] using
        (ex5_1_bundleMap_apply a₁ b₁ c₁ (mkPlaneCot α.proj p)).2.1)
    (hasFDerivAt_plane_affine _ ((2⁻¹ : ℝ) * α.proj 0 ^ 2) b₁ c₁ _ fun p ↦ by
      simpa only [mkPlaneCot_proj, px_mkPlaneCot, py_mkPlaneCot] using
        (ex5_1_bundleMap_apply a₁ b₁ c₁ (mkPlaneCot α.proj p)).2.2)
  refine ⟨fun δp ↦ ?_, hres.2.2⟩
  rw [planeVerticalDeriv_apply_eq, planeVerticalDeriv_apply_eq]; exact hres.1 δp

/-- For Example 5.1, `planeVerticalDeriv (ex51BundleMap a₁ b₁ c₁) α` is independent of `α`
and equals the fixed linear endomorphism `(a₁ p_x + b₁ p_y) dx + (b₁ p_x + c₁ p_y) dy`. -/
theorem verticalFiberDeriv_ex5_1_eq (a₁ b₁ c₁ : ℝ) (α : CotangentBundle I₂ E²) :
    planeVerticalDeriv (ex51BundleMap a₁ b₁ c₁) α =
      planeCovectorCLE.symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i : Fin 2 ↦
          if i = 0 then a₁ • pxFiber + b₁ • pyFiber else b₁ • pxFiber + c₁ • pyFiber) := by
  have hact := (ex5_1_verticalDeriv_facts a₁ b₁ c₁ α).1
  ext δp u; refine congrArg (· u) (planeCov_ext ?_ ?_) <;>
    simp [(hact δp).1, (hact δp).2, smul_eq_mul]

/-- In Example 5.1, for every `l : ℕ`, the constant of motion `\mathrm{Tr}(L_{Ψ_T}^l)` is a
real constant independent of `α ∈ T* E^2`, with explicit values `2(a_1 + c_1)` (`l = 1`) and
`2(a_1^2 + 2 b_1^2 + c_1^2)` (`l = 2`) (`ReebCosy.tex`, line 1038). -/
theorem traceCotangentEnd_ex5_1_const (a₁ b₁ c₁ : ℝ) :
    (∀ (l : ℕ) (α β : CotangentBundle I₂ E²),
        traceCotangentEnd (cotangentEndPow (foulingOperator (ex51BundleMap a₁ b₁ c₁)) l) α =
          traceCotangentEnd
            (cotangentEndPow (foulingOperator (ex51BundleMap a₁ b₁ c₁)) l) β) ∧
      (∀ α : CotangentBundle I₂ E²,
        traceCotangentEnd (foulingOperator (ex51BundleMap a₁ b₁ c₁)) α = 2 * (a₁ + c₁)) ∧
      (∀ α : CotangentBundle I₂ E²,
        traceCotangentEnd (cotangentEndPow (foulingOperator (ex51BundleMap a₁ b₁ c₁)) 2) α =
          2 * (a₁ ^ 2 + 2 * b₁ ^ 2 + c₁ ^ 2)) :=
  ⟨traceCotangentEnd_foulingOperator_pow_const_of_eq _ _ (verticalFiberDeriv_ex5_1_eq a₁ b₁ c₁),
    fun α ↦ (traceCotangentEnd_foulingOperator_one_two_of_toMatrix _ α
      (ex5_1_verticalDeriv_facts a₁ b₁ c₁ α).2).1, fun α ↦ by
    rw [(traceCotangentEnd_foulingOperator_one_two_of_toMatrix _ α
      (ex5_1_verticalDeriv_facts a₁ b₁ c₁ α).2).2]; ring⟩

/-- In Example 5.1, every power trace `\mathrm{Tr}(L_{Ψ_T}^l)` is a constant of motion of `X_H`,
with specialization values `6` (`l = 1`) and `14` (`l = 2`) for `ex51SpecialMap`. -/
theorem ex5_1_constants_of_motion (a₁ b₁ c₁ : ℝ) :
    (∀ (l : ℕ) (α : CotangentBundle I₂ E²),
        mvfderiv I₂c
          (traceCotangentEnd (cotangentEndPow (foulingOperator (ex51BundleMap a₁ b₁ c₁)) l))
          α (hamiltonianSection (mechanicalHamiltonian euclideanMetric2 vHarmonic) α) = 0) ∧
      (∀ l : ℕ,
        (CotangentBundle.symplecticForm I₂ E²).poissonBracket
          (traceCotangentEnd (cotangentEndPow (foulingOperator (ex51BundleMap a₁ b₁ c₁)) l))
          (mechanicalHamiltonian euclideanMetric2 vHarmonic) = 0) ∧
      (∀ α : CotangentBundle I₂ E²,
        traceCotangentEnd (foulingOperator ex51SpecialMap) α = 6 ∧
          traceCotangentEnd (cotangentEndPow (foulingOperator ex51SpecialMap) 2) α = 14) :=
  ⟨isFirstIntegral_trace_foulingOperator_pow (isFoulingMap_ex5_1 a₁ b₁ c₁),
    poissonBracket_trace_foulingOperator_pow_eq_zero (isFoulingMap_ex5_1 a₁ b₁ c₁), fun α ↦ by
      have h := traceCotangentEnd_ex5_1_const 2 (-1) 1; rw [ex5_1_specialMap_def]
      exact ⟨by rw [h.2.1 α]; norm_num, by rw [h.2.2 α]; norm_num⟩⟩

end Example5_1

private theorem constFun_zero : constFun (0 : ℝ) = 0 := by ext q; simp

private theorem planeSymmTensor2_zero_eq_zero :
    planeSymmTensor2 (0 : C^∞⟮I₂, E²; ℝ⟯) 0 0 0 = 0 := by
  refine plane_evalForms_eq_zero_of_basis fun b ↦ ?_
  rw [planeSymmTensor2_def, evalForms_planeSymmTensor_basis]; fin_cases b <;> rfl

/-! ### Example 5.2: Non-existence of nontrivial `T_2` (`ReebCosy.tex`, lines 1091–1101) -/

section Example5_2

/-- **Example 5.2** (`ReebCosy.tex`, lines 1091–1101): for `V = (1/2)(x^2 + y^2)`, system
Eq. (5.11) reduces to `a_2 x + b_2 y = b_2 x + c_2 y = c_2 x + d_2 y = 0`, forcing
`a_2 = b_2 = c_2 = d_2 = 0`. -/
theorem ex5_2_system_eq_zero {a₂ b₂ c₂ d₂ : ℝ}
    (h1 : a₂ • partialX vHarmonic + b₂ • partialY vHarmonic = 0)
    (h2 : b₂ • partialX vHarmonic + c₂ • partialY vHarmonic = 0)
    (h3 : c₂ • partialX vHarmonic + d₂ • partialY vHarmonic = 0) :
    a₂ = 0 ∧ b₂ = 0 ∧ c₂ = 0 ∧ d₂ = 0 := by
  rw [partialX_V_harmonic, partialY_V_harmonic] at h1 h2 h3
  have ev {u v : ℝ} (h : u • coordX + v • coordY = 0) : u = 0 ∧ v = 0 :=
    ⟨by simpa [smul_eq_mul] using congrArg (· eX) h,
      by simpa [smul_eq_mul] using congrArg (· eY) h⟩
  exact ⟨(ev h1).1, (ev h2).1, (ev h3).1, (ev h3).2⟩

/-- For `vHarmonic`, any `planeSymmTensor2 A₂ B₂ C₂ D₂` satisfying `R_{T_2} = 0` and
`i_{dV} T_2 = 0` has all coefficients `0`. -/
theorem ex5_2_planeSymmTensor2_eq_zero (A₂ B₂ C₂ D₂ : C^∞⟮I₂, E²; ℝ⟯)
    (hR : foulingObstruction euclideanMetric2 (planeSymmTensor2 A₂ B₂ C₂ D₂) = 0)
    (hc : contractFirst (mextDerivₗ I₂ 0 (SmoothForm.ofFunction vHarmonic))
      (planeSymmTensor2 A₂ B₂ C₂ D₂) = 0) :
    A₂ = 0 ∧ B₂ = 0 ∧ C₂ = 0 ∧ D₂ = 0 := by
  obtain ⟨a₂, b₂, c₂, d₂, rfl, rfl, rfl, rfl⟩ :=
    (foulingObstruction_planeSymmTensor2_eq_zero_iff A₂ B₂ C₂ D₂).mp hR
  obtain ⟨h1, h2, h3⟩ :=
    (contractFirst_planeSymmTensor2_const_eq_zero_iff vHarmonic _ _ _ _).mp hc
  obtain ⟨rfl, rfl, rfl, rfl⟩ := ex5_2_system_eq_zero h1 h2 h3
  exact ⟨constFun_zero, constFun_zero, constFun_zero, constFun_zero⟩

/-- Basis-free **Example 5.2**: for `V = (1/2)(x^2 + y^2)`, any symmetric `(3, 0)`-tensor field
`T_2` satisfying `R_{T_2} = 0` and `i_{dV} T_2 = 0` vanishes identically (`T_2 = 0`). -/
theorem ex5_2_symmetric_tensor_eq_zero (T₂ : ContravariantTensor I₂ E² 3)
    (hSym : T₂.IsSymmetric) (hR : foulingObstruction euclideanMetric2 T₂ = 0)
    (hc : contractFirst (mextDerivₗ I₂ 0 (SmoothForm.ofFunction vHarmonic)) T₂ = 0) :
    T₂ = 0 := by
  obtain ⟨⟨A₂, B₂, C₂, D₂⟩, rfl, -⟩ := exists_unique_planeSymmTensor2 hSym
  obtain ⟨rfl, rfl, rfl, rfl⟩ := ex5_2_planeSymmTensor2_eq_zero A₂ B₂ C₂ D₂ hR hc
  exact planeSymmTensor2_zero_eq_zero

end Example5_2

/-! ### Example 5.3: Linear potential `V(x, y) = x` (`ReebCosy.tex`, lines 1103–1122) -/

section Example5_3

/-- Linear potential `V(x, y) = x` of Example 5.3. -/
def vLinearX : C^∞⟮I₂, E²; ℝ⟯ := coordX

theorem V_linearX_def : vLinearX = coordX := by rfl

@[simp] theorem V_linearX_apply (q : E²) : vLinearX q = q 0 := by simp [V_linearX_def]
@[simp] theorem partialX_V_linearX : partialX vLinearX = 1 := partialX_coordX
@[simp] theorem partialY_V_linearX : partialY vLinearX = 0 := partialY_coordX

/-- For `V(x, y) = x`, `R_{T_2} = 0 ∧ i_{dV} T_2 = 0` holds iff `T_2` has constant coefficients
`(0, 0, 0, d_2)`. -/
theorem ex5_3_planeSymmTensor2_iff (A₂ B₂ C₂ D₂ : C^∞⟮I₂, E²; ℝ⟯) :
    (foulingObstruction euclideanMetric2 (planeSymmTensor2 A₂ B₂ C₂ D₂) = 0 ∧
      contractFirst (mextDerivₗ I₂ 0 (SmoothForm.ofFunction vLinearX))
        (planeSymmTensor2 A₂ B₂ C₂ D₂) = 0) ↔
      ∃ d₂ : ℝ, A₂ = 0 ∧ B₂ = 0 ∧ C₂ = 0 ∧ D₂ = constFun d₂ := by
  constructor
  · rintro ⟨hR, hc⟩
    obtain ⟨a₂, b₂, c₂, d₂, rfl, rfl, rfl, rfl⟩ :=
      (foulingObstruction_planeSymmTensor2_eq_zero_iff A₂ B₂ C₂ D₂).mp hR
    obtain ⟨h1, h2, h3⟩ :=
      (contractFirst_planeSymmTensor2_const_eq_zero_iff vLinearX a₂ b₂ c₂ d₂).mp hc
    rw [partialX_V_linearX, partialY_V_linearX] at h1 h2 h3
    have ev0 : ∀ {r s : ℝ}, r • (1 : C^∞⟮I₂, E²; ℝ⟯) + s • (0 : C^∞⟮I₂, E²; ℝ⟯) = 0 → r = 0 :=
      fun h ↦ by simpa using congrArg (· (0 : E²)) h
    exact ⟨d₂, by obtain rfl := ev0 h1; exact constFun_zero,
      by obtain rfl := ev0 h2; exact constFun_zero,
      by obtain rfl := ev0 h3; exact constFun_zero, rfl⟩
  · rintro ⟨d₂, rfl, rfl, rfl, rfl⟩
    refine ⟨(foulingObstruction_planeSymmTensor2_eq_zero_iff _ _ _ _).mpr ⟨0, 0, 0, d₂,
      constFun_zero.symm, constFun_zero.symm, constFun_zero.symm, rfl⟩, ?_⟩
    rw [← constFun_zero, contractFirst_planeSymmTensor2_const_eq_zero_iff vLinearX 0 0 0 d₂,
      partialX_V_linearX, partialY_V_linearX]; simp

/-- Basis-free **Example 5.3** classification of `T_2` for `V(x, y) = x`. -/
theorem ex5_3_symmetric_tensor_iff (T₂ : ContravariantTensor I₂ E² 3) (hSym : T₂.IsSymmetric) :
    (foulingObstruction euclideanMetric2 T₂ = 0 ∧
      contractFirst (mextDerivₗ I₂ 0 (SmoothForm.ofFunction vLinearX)) T₂ = 0) ↔
      ∃ d₂ : ℝ, T₂ = planeSymmTensor2 0 0 0 (constFun d₂) := by
  obtain ⟨⟨A₂, B₂, C₂, D₂⟩, rfl, -⟩ := exists_unique_planeSymmTensor2 hSym
  rw [ex5_3_planeSymmTensor2_iff]
  refine ⟨fun ⟨d₂, h0, h1, h2, h3⟩ ↦ ⟨d₂, by rw [h0, h1, h2, h3]⟩, fun ⟨d₂, heq⟩ ↦ ?_⟩
  rw [planeSymmTensor2_def, planeSymmTensor2_def] at heq; have hinj := planeSymmTensor_inj heq
  exact ⟨d₂, congrFun hinj 0, congrFun hinj 1, congrFun hinj 2, congrFun hinj 3⟩

/-- Canonical degree-2 bundle map `Ψ_T = Ψ_{T_0} + Ψ_{T_1} + Ψ_{T_2}` for Example 5.3 with
`D_2 = constFun d_2`, giving `p_y(Ψ_T) = B_0 + b_1 p_x + c_1 p_y + (1/2) d_2 p_y^2`
(`ReebCosy.tex`, line 1114). -/
def ex53BundleMap (A₀ B₀ : C^∞⟮I₂, E²; ℝ⟯) (a₁ b₁ c₁ d₂ : ℝ) : BundleMapOverId I₂ E² :=
  bundleMapOfTensor euclideanMetric2 (ofVectorField (A₀ • vecX + B₀ • vecY)) +
    bundleMapOfTensor euclideanMetric2
      (planeSymmTensor1 (constFun a₁) (constFun b₁) (constFun c₁)) +
    bundleMapOfTensor euclideanMetric2 (planeSymmTensor2 0 0 0 (constFun d₂))

theorem ex5_3_bundleMap_def (A₀ B₀ : C^∞⟮I₂, E²; ℝ⟯) (a₁ b₁ c₁ d₂ : ℝ) :
    ex53BundleMap A₀ B₀ a₁ b₁ c₁ d₂ =
      bundleMapOfTensor euclideanMetric2 (ofVectorField (A₀ • vecX + B₀ • vecY)) +
        bundleMapOfTensor euclideanMetric2
          (planeSymmTensor1 (constFun a₁) (constFun b₁) (constFun c₁)) +
        bundleMapOfTensor euclideanMetric2 (planeSymmTensor2 0 0 0 (constFun d₂)) := by rfl

/-- Coordinate formula for `ex53BundleMap` (`ReebCosy.tex`, line 1114). -/
theorem ex5_3_bundleMap_apply (A₀ B₀ : C^∞⟮I₂, E²; ℝ⟯) (a₁ b₁ c₁ d₂ : ℝ)
    (α : CotangentBundle I₂ E²) :
    (ex53BundleMap A₀ B₀ a₁ b₁ c₁ d₂ α).proj = α.proj ∧
      px (ex53BundleMap A₀ B₀ a₁ b₁ c₁ d₂ α) = A₀ α.proj + a₁ * px α + b₁ * py α ∧
      py (ex53BundleMap A₀ B₀ a₁ b₁ c₁ d₂ α) =
        B₀ α.proj + b₁ * px α + c₁ * py α + (2⁻¹ : ℝ) * d₂ * py α ^ 2 := by
  rw [ex5_3_bundleMap_def]
  rcases plane_deg2_bundleMap_apply A₀ B₀ (constFun a₁) (constFun b₁) (constFun c₁)
    0 0 0 (constFun d₂) α with ⟨_, h1, h2⟩
  simp only [constFun_apply, ContMDiffMap.coe_zero, Pi.zero_apply, zero_mul, add_zero,
    zero_add] at h1 h2
  exact ⟨BundleMapOverId.proj_apply _ α, by rw [h1]; ring, by rw [h2]; ring⟩

/-- `ex53BundleMap` is a fouling map for `H = (1/2)(p_x^2 + p_y^2) + x` iff
`∂_x B_0 - ∂_y A_0 = 0`. -/
theorem isFoulingMap_ex5_3 (A₀ B₀ : C^∞⟮I₂, E²; ℝ⟯) (a₁ b₁ c₁ d₂ : ℝ) :
    IsFoulingMap (mechanicalHamiltonian euclideanMetric2 vLinearX)
        (ex53BundleMap A₀ B₀ a₁ b₁ c₁ d₂) ↔
      partialX B₀ - partialY A₀ = 0 := by
  rw [ex5_3_bundleMap_def, isFoulingMap_plane_deg2_iff]
  refine ⟨fun h ↦ h.1, fun h0 ↦ ⟨h0, ⟨a₁, b₁, c₁, rfl, rfl, rfl, ?_⟩,
      ⟨0, 0, 0, d₂, constFun_zero.symm, constFun_zero.symm, constFun_zero.symm, rfl,
        ?_, ?_, ?_⟩⟩⟩
  all_goals rw [partialX_V_linearX, partialY_V_linearX]; simp

/-- Linear first integral `f_1 = 2 a_1 + 2 c_1 + 2 d_2 p_y` for the canonical Example 5.3
fouling map (`D_2 = constFun d_2`, `ReebCosy.tex`, line 1120). -/
def ex53F1 (a₁ c₁ d₂ : ℝ) : C^∞⟮I₂c, CotangentBundle I₂ E²; ℝ⟯ :=
  ⟨fun α ↦ 2 * a₁ + 2 * c₁ + 2 * d₂ * py α,
    contMDiff_const.add (contMDiff_const.mul py.contMDiff)⟩

/-- Quadratic first integral `f_2 = 2 a_1^2 + 4 b_1^2 + 2 (c_1 + d_2 p_y)^2` for the canonical
Example 5.3 fouling map (`D_2 = constFun d_2`, `ReebCosy.tex`, line 1120). -/
def ex53F2 (a₁ b₁ c₁ d₂ : ℝ) : C^∞⟮I₂c, CotangentBundle I₂ E²; ℝ⟯ :=
  ⟨fun α ↦ 2 * a₁ ^ 2 + 4 * b₁ ^ 2 + 2 * (c₁ + d₂ * py α) ^ 2,
    contMDiff_const.add (contMDiff_const.mul
      ((contMDiff_const.add (contMDiff_const.mul py.contMDiff)).pow 2))⟩

@[simp] theorem ex5_3_f1_apply (a₁ c₁ d₂ : ℝ) (α : CotangentBundle I₂ E²) :
    ex53F1 a₁ c₁ d₂ α = 2 * a₁ + 2 * c₁ + 2 * d₂ * py α := by rfl

@[simp] theorem ex5_3_f2_apply (a₁ b₁ c₁ d₂ : ℝ) (α : CotangentBundle I₂ E²) :
    ex53F2 a₁ b₁ c₁ d₂ α = 2 * a₁ ^ 2 + 4 * b₁ ^ 2 + 2 * (c₁ + d₂ * py α) ^ 2 := by rfl

private theorem ex5_3_verticalDeriv_matrix (A₀ B₀ : C^∞⟮I₂, E²; ℝ⟯) (a₁ b₁ c₁ d₂ : ℝ)
    (α : CotangentBundle I₂ E²) :
    LinearMap.toMatrix planeCovectorBasis planeCovectorBasis
        (planeVerticalDeriv (ex53BundleMap A₀ B₀ a₁ b₁ c₁ d₂) α).toLinearMap =
      !![a₁, b₁; b₁, c₁ + d₂ * py α] := by
  let p₀ := tangentCovCLE α.proj α.2
  have hy := hasFDerivAt_plane_quad
    (fun p ↦ py (ex53BundleMap A₀ B₀ a₁ b₁ c₁ d₂ (mkPlaneCot α.proj p)))
    (B₀ α.proj) b₁ c₁ d₂ p₀ fun p ↦ by
      simpa only [mkPlaneCot_proj, px_mkPlaneCot, py_mkPlaneCot] using
        (ex5_3_bundleMap_apply A₀ B₀ a₁ b₁ c₁ d₂ (mkPlaneCot α.proj p)).2.2
  rw [pyFiber_apply, ← py_eq_snd] at hy
  exact (verticalFiberDeriv_plane_of_hasFDerivAt (ex53BundleMap A₀ B₀ a₁ b₁ c₁ d₂) α
    (hasFDerivAt_plane_affine _ (A₀ α.proj) a₁ b₁ p₀ fun p ↦ by
      simpa only [mkPlaneCot_proj, px_mkPlaneCot, py_mkPlaneCot] using
        (ex5_3_bundleMap_apply A₀ B₀ a₁ b₁ c₁ d₂ (mkPlaneCot α.proj p)).2.1) hy).2.2

/-- Explicit trace invariants `f_1` and `f_2` for `ex53BundleMap` (`ReebCosy.tex`, line 1120). -/
theorem ex5_3_trace_formulas (A₀ B₀ : C^∞⟮I₂, E²; ℝ⟯) (a₁ b₁ c₁ d₂ : ℝ)
    (α : CotangentBundle I₂ E²) :
    traceCotangentEnd (foulingOperator (ex53BundleMap A₀ B₀ a₁ b₁ c₁ d₂)) α =
        ex53F1 a₁ c₁ d₂ α ∧
      traceCotangentEnd
          (cotangentEndPow (foulingOperator (ex53BundleMap A₀ B₀ a₁ b₁ c₁ d₂)) 2) α =
        ex53F2 a₁ b₁ c₁ d₂ α := by
  have htr := traceCotangentEnd_foulingOperator_one_two_of_toMatrix
    (ex53BundleMap A₀ B₀ a₁ b₁ c₁ d₂) α (ex5_3_verticalDeriv_matrix A₀ B₀ a₁ b₁ c₁ d₂ α)
  exact ⟨by rw [htr.1, ex5_3_f1_apply]; ring, by rw [htr.2, ex5_3_f2_apply]; ring⟩

/-- In Example 5.3, `ex53F1` and `ex53F2` (as well as all higher trace powers) are first
integrals of `X_H` and Poisson-commute with `H = (1/2)(p_x^2 + p_y^2) + x` whenever
`∂_x B_0 - ∂_y A_0 = 0` (in particular for `A_0 = B_0 = 0`). -/
theorem ex5_3_firstIntegrals {A₀ B₀ : C^∞⟮I₂, E²; ℝ⟯} (hcond : partialX B₀ - partialY A₀ = 0)
    (a₁ b₁ c₁ d₂ : ℝ) :
    (∀ (l : ℕ) (α : CotangentBundle I₂ E²),
        mvfderiv I₂c (traceCotangentEnd
          (cotangentEndPow (foulingOperator (ex53BundleMap A₀ B₀ a₁ b₁ c₁ d₂)) l)) α
          (hamiltonianSection (mechanicalHamiltonian euclideanMetric2 vLinearX) α) = 0) ∧
      (∀ α : CotangentBundle I₂ E²,
        mvfderiv I₂c (ex53F1 a₁ c₁ d₂) α
          (hamiltonianSection (mechanicalHamiltonian euclideanMetric2 vLinearX) α) = 0 ∧
        mvfderiv I₂c (ex53F2 a₁ b₁ c₁ d₂) α
          (hamiltonianSection (mechanicalHamiltonian euclideanMetric2 vLinearX) α) = 0) ∧
      (CotangentBundle.symplecticForm I₂ E²).poissonBracket
          (ex53F1 a₁ c₁ d₂) (mechanicalHamiltonian euclideanMetric2 vLinearX) = 0 ∧
      (CotangentBundle.symplecticForm I₂ E²).poissonBracket
          (ex53F2 a₁ b₁ c₁ d₂) (mechanicalHamiltonian euclideanMetric2 vLinearX) = 0 := by
  have hΨ := (isFoulingMap_ex5_3 A₀ B₀ a₁ b₁ c₁ d₂).mpr hcond
  have hf1 := isFirstIntegral_of_eq_trace hΨ 1 (ex53F1 a₁ c₁ d₂) fun β ↦ by
    rw [traceCotangentEnd_pow_one]; exact (ex5_3_trace_formulas A₀ B₀ a₁ b₁ c₁ d₂ β).1.symm
  have hf2 := isFirstIntegral_of_eq_trace hΨ 2 (ex53F2 a₁ b₁ c₁ d₂) fun β ↦
    (ex5_3_trace_formulas A₀ B₀ a₁ b₁ c₁ d₂ β).2.symm
  exact ⟨isFirstIntegral_trace_foulingOperator_pow hΨ, fun α ↦ ⟨hf1 α, hf2 α⟩,
    poissonBracket_eq_zero_of_mvfderiv_eq_zero vLinearX _ hf1,
    poissonBracket_eq_zero_of_mvfderiv_eq_zero vLinearX _ hf2⟩

/-- Rescaled Example 5.3 map (`D_2 = constFun (2 * d_2)`), giving
`(x, y, A_0 + a_1 p_x + b_1 p_y, B_0 + c_1 p_y + b_1 p_x + d_2 p_y^2)`. -/
def ex53RescaledMap (A₀ B₀ : C^∞⟮I₂, E²; ℝ⟯) (a₁ b₁ c₁ d₂ : ℝ) : BundleMapOverId I₂ E² :=
  ex53BundleMap A₀ B₀ a₁ b₁ c₁ (2 * d₂)

theorem ex5_3_rescaledMap_def (A₀ B₀ : C^∞⟮I₂, E²; ℝ⟯) (a₁ b₁ c₁ d₂ : ℝ) :
    ex53RescaledMap A₀ B₀ a₁ b₁ c₁ d₂ = ex53BundleMap A₀ B₀ a₁ b₁ c₁ (2 * d₂) := by rfl

/-- Exact coordinate formula for `ex53RescaledMap`. -/
theorem ex5_3_rescaledMap_apply (A₀ B₀ : C^∞⟮I₂, E²; ℝ⟯) (a₁ b₁ c₁ d₂ : ℝ)
    (α : CotangentBundle I₂ E²) :
    (ex53RescaledMap A₀ B₀ a₁ b₁ c₁ d₂ α).proj = α.proj ∧
      px (ex53RescaledMap A₀ B₀ a₁ b₁ c₁ d₂ α) = A₀ α.proj + a₁ * px α + b₁ * py α ∧
      py (ex53RescaledMap A₀ B₀ a₁ b₁ c₁ d₂ α) =
        B₀ α.proj + c₁ * py α + b₁ * px α + d₂ * py α ^ 2 := by
  rw [ex5_3_rescaledMap_def]; have h := ex5_3_bundleMap_apply A₀ B₀ a₁ b₁ c₁ (2 * d₂) α
  exact ⟨h.1, h.2.1, by rw [h.2.2]; ring⟩

/-- `ex53RescaledMap` is a fouling map for `H = (1/2)(p_x^2 + p_y^2) + x` iff
`∂_x B_0 - ∂_y A_0 = 0`. -/
theorem isFoulingMap_ex5_3_rescaled (A₀ B₀ : C^∞⟮I₂, E²; ℝ⟯) (a₁ b₁ c₁ d₂ : ℝ) :
    IsFoulingMap (mechanicalHamiltonian euclideanMetric2 vLinearX)
        (ex53RescaledMap A₀ B₀ a₁ b₁ c₁ d₂) ↔
      partialX B₀ - partialY A₀ = 0 :=
  isFoulingMap_ex5_3 A₀ B₀ a₁ b₁ c₁ (2 * d₂)

/-- Exact trace invariants `f_1 = 2 a_1 + 2 c_1 + 4 d_2 p_y` and
`f_2 = 2 a_1^2 + 4 b_1^2 + 2 (c_1 + 2 d_2 p_y)^2` for `ex53RescaledMap`. -/
theorem ex5_3_rescaled_trace_formulas (A₀ B₀ : C^∞⟮I₂, E²; ℝ⟯) (a₁ b₁ c₁ d₂ : ℝ)
    (α : CotangentBundle I₂ E²) :
    traceCotangentEnd (foulingOperator (ex53RescaledMap A₀ B₀ a₁ b₁ c₁ d₂)) α =
        2 * a₁ + 2 * c₁ + 4 * d₂ * py α ∧
      traceCotangentEnd
          (cotangentEndPow (foulingOperator (ex53RescaledMap A₀ B₀ a₁ b₁ c₁ d₂)) 2) α =
        2 * a₁ ^ 2 + 4 * b₁ ^ 2 + 2 * (c₁ + 2 * d₂ * py α) ^ 2 := by
  have h := ex5_3_trace_formulas A₀ B₀ a₁ b₁ c₁ (2 * d₂) α; rw [ex5_3_rescaledMap_def]
  exact ⟨by rw [h.1, ex5_3_f1_apply]; ring, by rw [h.2, ex5_3_f2_apply]⟩

/-- First-integral and Poisson-commutativity assertions for the invariants of `ex53RescaledMap`
(including `A_0 = B_0 = 0`). -/
theorem ex5_3_rescaled_firstIntegrals {A₀ B₀ : C^∞⟮I₂, E²; ℝ⟯}
    (hcond : partialX B₀ - partialY A₀ = 0) (a₁ b₁ c₁ d₂ : ℝ) :
    (∀ α : CotangentBundle I₂ E²,
        mvfderiv I₂c (ex53F1 a₁ c₁ (2 * d₂)) α
          (hamiltonianSection (mechanicalHamiltonian euclideanMetric2 vLinearX) α) = 0 ∧
        mvfderiv I₂c (ex53F2 a₁ b₁ c₁ (2 * d₂)) α
          (hamiltonianSection (mechanicalHamiltonian euclideanMetric2 vLinearX) α) = 0) ∧
      (CotangentBundle.symplecticForm I₂ E²).poissonBracket
          (ex53F1 a₁ c₁ (2 * d₂)) (mechanicalHamiltonian euclideanMetric2 vLinearX) = 0 ∧
      (CotangentBundle.symplecticForm I₂ E²).poissonBracket
          (ex53F2 a₁ b₁ c₁ (2 * d₂)) (mechanicalHamiltonian euclideanMetric2 vLinearX) = 0 :=
  (ex5_3_firstIntegrals hcond a₁ b₁ c₁ (2 * d₂)).2

end Example5_3

/-! ### Example 5.4: Degree-3 maps, eigenvalues, independence (`ReebCosy.tex`, 1201–1221) -/

section Example5_4

/-- Quadratic coefficient `A_1 = (1/2) a_3 x^2 + b_3 xy + (1/2) c_3 y^2` of Example 5.4. -/
def ex54A1 (a₃ b₃ c₃ : ℝ) : C^∞⟮I₂, E²; ℝ⟯ :=
  ((2⁻¹ : ℝ) * a₃) • coordX ^ 2 + b₃ • (coordX * coordY) + ((2⁻¹ : ℝ) * c₃) • coordY ^ 2

/-- Quadratic coefficient `B_1 = (1/2) b_3 x^2 + c_3 xy + (1/2) d_3 y^2` of Example 5.4. -/
def ex54B1 (b₃ c₃ d₃ : ℝ) : C^∞⟮I₂, E²; ℝ⟯ :=
  ((2⁻¹ : ℝ) * b₃) • coordX ^ 2 + c₃ • (coordX * coordY) + ((2⁻¹ : ℝ) * d₃) • coordY ^ 2

/-- Quadratic coefficient `C_1 = (1/2) c_3 x^2 + d_3 xy + (1/2) f_3 y^2` of Example 5.4. -/
def ex54C1 (c₃ d₃ f₃ : ℝ) : C^∞⟮I₂, E²; ℝ⟯ :=
  ((2⁻¹ : ℝ) * c₃) • coordX ^ 2 + d₃ • (coordX * coordY) + ((2⁻¹ : ℝ) * f₃) • coordY ^ 2

@[simp] theorem ex5_4_A1_apply (a₃ b₃ c₃ : ℝ) (q : E²) :
    ex54A1 a₃ b₃ c₃ q = (2⁻¹ : ℝ) * a₃ * q 0 ^ 2 + b₃ * (q 0 * q 1) +
      (2⁻¹ : ℝ) * c₃ * q 1 ^ 2 := by simp [ex54A1, smul_eq_mul]

@[simp] theorem ex5_4_B1_apply (b₃ c₃ d₃ : ℝ) (q : E²) :
    ex54B1 b₃ c₃ d₃ q = (2⁻¹ : ℝ) * b₃ * q 0 ^ 2 + c₃ * (q 0 * q 1) +
      (2⁻¹ : ℝ) * d₃ * q 1 ^ 2 := by simp [ex54B1, smul_eq_mul]

@[simp] theorem ex5_4_C1_apply (c₃ d₃ f₃ : ℝ) (q : E²) :
    ex54C1 c₃ d₃ f₃ q = (2⁻¹ : ℝ) * c₃ * q 0 ^ 2 + d₃ * (q 0 * q 1) +
      (2⁻¹ : ℝ) * f₃ * q 1 ^ 2 := by simp [ex54C1, smul_eq_mul]

private theorem partialX_quad (u v w : ℝ) :
    partialX (((2⁻¹ : ℝ) * u) • coordX ^ 2 + v • (coordX * coordY) +
      ((2⁻¹ : ℝ) * w) • coordY ^ 2) = u • coordX + v • coordY := by
  simp only [partialX_add, partialX_smul, sq, partialX_mul, partialX_coordX, partialX_coordY]
  ext q; simp [smul_eq_mul]; ring

private theorem partialY_quad (u v w : ℝ) :
    partialY (((2⁻¹ : ℝ) * u) • coordX ^ 2 + v • (coordX * coordY) +
      ((2⁻¹ : ℝ) * w) • coordY ^ 2) = v • coordX + w • coordY := by
  simp only [partialY_add, partialY_smul, sq, partialY_mul, partialY_coordX, partialY_coordY]
  ext q; simp [smul_eq_mul]; ring

private theorem ex5_4_T1T3_pdes (a₃ b₃ c₃ d₃ f₃ : ℝ) :
    partialX (ex54A1 a₃ b₃ c₃) = a₃ • partialX vHarmonic + b₃ • partialY vHarmonic ∧
      (2 : ℝ) • partialX (ex54B1 b₃ c₃ d₃) - partialY (ex54A1 a₃ b₃ c₃) =
        b₃ • partialX vHarmonic + c₃ • partialY vHarmonic ∧
      partialY (ex54A1 a₃ b₃ c₃) = b₃ • partialX vHarmonic + c₃ • partialY vHarmonic ∧
      (2 : ℝ) • partialY (ex54B1 b₃ c₃ d₃) - partialX (ex54C1 c₃ d₃ f₃) =
        c₃ • partialX vHarmonic + d₃ • partialY vHarmonic ∧
      partialX (ex54C1 c₃ d₃ f₃) = c₃ • partialX vHarmonic + d₃ • partialY vHarmonic ∧
      partialY (ex54C1 c₃ d₃ f₃) = d₃ • partialX vHarmonic + f₃ • partialY vHarmonic := by
  rw [partialX_V_harmonic, partialY_V_harmonic]
  dsimp only [ex54A1, ex54B1, ex54C1]
  refine ⟨partialX_quad a₃ b₃ c₃, ?_, partialY_quad a₃ b₃ c₃, ?_, partialX_quad c₃ d₃ f₃,
    partialY_quad c₃ d₃ f₃⟩ <;>
    · rw [partialX_quad, partialY_quad]; ext q; simp [smul_eq_mul]; ring

/-- Coupled equation `R_{T_1} = i_{dV} T_3` (`ReebCosy.tex`, lines 1202–1204) for Example 5.4. -/
theorem ex5_4_T1T3 (a₃ b₃ c₃ d₃ f₃ : ℝ) :
    foulingObstruction euclideanMetric2
        (planeSymmTensor1 (ex54A1 a₃ b₃ c₃) (ex54B1 b₃ c₃ d₃) (ex54C1 c₃ d₃ f₃)) =
      contractFirst (mextDerivₗ I₂ 0 (SmoothForm.ofFunction vHarmonic))
        (planeSymmTensor3 (constFun a₃) (constFun b₃) (constFun c₃) (constFun d₃)
          (constFun f₃)) :=
  (foulingObstruction_planeSymmTensor1_eq_contractFirst_planeSymmTensor3_iff _ _ _ _ _ _ _ _ _).mpr
    (ex5_4_T1T3_pdes a₃ b₃ c₃ d₃ f₃)

/-- Eq. (5.19) and closedness `d(\flat(i_{dV} T_1)) = 0` (`ReebCosy.tex`, line
1205) hold for all `(a_3, b_3, c_3, d_3, f_3)`. -/
theorem ex5_4_dVT1 (a₃ b₃ c₃ d₃ f₃ : ℝ) :
    (ex54C1 c₃ d₃ f₃ - ex54A1 a₃ b₃ c₃) * partialX (partialY vHarmonic) +
        ex54B1 b₃ c₃ d₃ * (partialX (partialX vHarmonic) - partialY (partialY vHarmonic)) =
      0 ∧
      (flatTensorOne euclideanMetric2
        (contractFirst (mextDerivₗ I₂ 0 (SmoothForm.ofFunction vHarmonic))
          (planeSymmTensor1 (ex54A1 a₃ b₃ c₃) (ex54B1 b₃ c₃ d₃)
            (ex54C1 c₃ d₃ f₃)))).IsClosed := by
  have h0 : (ex54C1 c₃ d₃ f₃ - ex54A1 a₃ b₃ c₃) * partialX (partialY vHarmonic) +
      ex54B1 b₃ c₃ d₃ * (partialX (partialX vHarmonic) - partialY (partialY vHarmonic)) =
      0 := by
    rw [partialX_V_harmonic, partialY_V_harmonic, partialX_coordY, partialX_coordX,
      partialY_coordY]; ext q; simp
  refine ⟨h0, (isClosed_flat_contractFirst_planeSymmTensor1_of_compat_iff ?_ ?_).mpr h0⟩ <;>
    · dsimp only [ex54A1, ex54B1, ex54C1]; rw [partialY_quad, partialX_quad]

/-- General 5-parameter degree-3 bundle map of Example 5.4 for `V = (1/2)(x^2 + y^2)`. -/
def ex54GeneralBundleMap (A₀ B₀ : C^∞⟮I₂, E²; ℝ⟯) (a₃ b₃ c₃ d₃ f₃ : ℝ) :
    BundleMapOverId I₂ E² :=
  bundleMapOfTensor euclideanMetric2 (ofVectorField (A₀ • vecX + B₀ • vecY)) +
    bundleMapOfTensor euclideanMetric2
      (planeSymmTensor1 (ex54A1 a₃ b₃ c₃) (ex54B1 b₃ c₃ d₃) (ex54C1 c₃ d₃ f₃)) +
    bundleMapOfTensor euclideanMetric2 (planeSymmTensor2 0 0 0 0) +
    bundleMapOfTensor euclideanMetric2
      (planeSymmTensor3 (constFun a₃) (constFun b₃) (constFun c₃) (constFun d₃) (constFun f₃))

theorem ex5_4_generalBundleMap_def (A₀ B₀ : C^∞⟮I₂, E²; ℝ⟯) (a₃ b₃ c₃ d₃ f₃ : ℝ) :
    ex54GeneralBundleMap A₀ B₀ a₃ b₃ c₃ d₃ f₃ =
      bundleMapOfTensor euclideanMetric2 (ofVectorField (A₀ • vecX + B₀ • vecY)) +
        bundleMapOfTensor euclideanMetric2
          (planeSymmTensor1 (ex54A1 a₃ b₃ c₃) (ex54B1 b₃ c₃ d₃) (ex54C1 c₃ d₃ f₃)) +
        bundleMapOfTensor euclideanMetric2 (planeSymmTensor2 0 0 0 0) +
        bundleMapOfTensor euclideanMetric2 (planeSymmTensor3
          (constFun a₃) (constFun b₃) (constFun c₃) (constFun d₃) (constFun f₃)) := by rfl

/-- `ex54GeneralBundleMap` is a fouling map for `H = (1/2)(p_x^2 + p_y^2) + (1/2)(x^2 + y^2)`
iff `∂_x B_0 - ∂_y A_0 = 0`. -/
theorem isFoulingMap_ex5_4_general (A₀ B₀ : C^∞⟮I₂, E²; ℝ⟯) (a₃ b₃ c₃ d₃ f₃ : ℝ) :
    IsFoulingMap (mechanicalHamiltonian euclideanMetric2 vHarmonic)
        (ex54GeneralBundleMap A₀ B₀ a₃ b₃ c₃ d₃ f₃) ↔
      partialX B₀ - partialY A₀ = 0 := by
  rw [ex5_4_generalBundleMap_def, isFoulingMap_plane_deg3_iff]
  refine ⟨fun h ↦ h.1, fun h0 ↦ ⟨h0, (ex5_4_dVT1 a₃ b₃ c₃ d₃ f₃).1,
    ⟨0, 0, 0, 0, constFun_zero.symm, constFun_zero.symm, constFun_zero.symm, constFun_zero.symm,
      by simp, by simp, by simp⟩,
    a₃, b₃, c₃, d₃, f₃, rfl, rfl, rfl, rfl, rfl, ex5_4_T1T3_pdes a₃ b₃ c₃ d₃ f₃⟩⟩

/-- The `[NOT87, CR88]` degree-3 canonoid/fouling map (`A_0 = B_0 = 0`, `a_3 = f_3 = 1`,
`b_3 = c_3 = d_3 = 0`) of Example 5.4 (`ReebCosy.tex`, lines 1207–1211). -/
def ex54SpecialMap : BundleMapOverId I₂ E² := ex54GeneralBundleMap 0 0 1 0 0 0 1

theorem ex5_4_specialMap_def : ex54SpecialMap = ex54GeneralBundleMap 0 0 1 0 0 0 1 := by rfl

/-- Coordinate formula (`ReebCosy.tex`, line 1209):
`Ψ_T(x, y, p_x, p_y) = (x, y, (1/2) x^2 p_x + (1/6) p_x^3, (1/2) y^2 p_y + (1/6) p_y^3)`. -/
theorem ex5_4_specialMap_apply (α : CotangentBundle I₂ E²) :
    (ex54SpecialMap α).proj = α.proj ∧
      px (ex54SpecialMap α) = (2⁻¹ : ℝ) * α.proj 0 ^ 2 * px α + (6⁻¹ : ℝ) * px α ^ 3 ∧
      py (ex54SpecialMap α) = (2⁻¹ : ℝ) * α.proj 1 ^ 2 * py α + (6⁻¹ : ℝ) * py α ^ 3 := by
  rw [ex5_4_specialMap_def, ex5_4_generalBundleMap_def]
  rcases plane_deg3_bundleMap_apply 0 0 (ex54A1 1 0 0) (ex54B1 0 0 0) (ex54C1 0 0 1)
    0 0 0 0 (constFun 1) (constFun 0) (constFun 0) (constFun 0) (constFun 1) α with ⟨_, h1, h2⟩
  simp only [ex5_4_A1_apply, ex5_4_B1_apply, ex5_4_C1_apply, constFun_apply,
    ContMDiffMap.coe_zero, Pi.zero_apply] at h1 h2
  exact ⟨BundleMapOverId.proj_apply _ α, by rw [h1]; ring, by rw [h2]; ring⟩

/-- `ex54SpecialMap` is a fouling map for the isotropic harmonic oscillator. -/
theorem isFoulingMap_ex5_4_special :
    IsFoulingMap (mechanicalHamiltonian euclideanMetric2 vHarmonic) ex54SpecialMap :=
  (isFoulingMap_ex5_4_general 0 0 1 0 0 0 1).mpr (by simp)

/-- Eigenvalue `e_1 = (1/2)(p_x^2 + x^2)` (`ReebCosy.tex`, line 1219). -/
def ex54E1 : C^∞⟮I₂c, CotangentBundle I₂ E²; ℝ⟯ :=
  (2⁻¹ : ℝ) • (px ^ 2 + basicFunction coordX ^ 2)

/-- Eigenvalue `e_2 = (1/2)(p_y^2 + y^2)` (`ReebCosy.tex`, line 1219). -/
def ex54E2 : C^∞⟮I₂c, CotangentBundle I₂ E²; ℝ⟯ :=
  (2⁻¹ : ℝ) • (py ^ 2 + basicFunction coordY ^ 2)

/-- Trace invariant `f_1 = x^2 + y^2 + p_x^2 + p_y^2` (`ReebCosy.tex`, line 1215). -/
def ex54F1 : C^∞⟮I₂c, CotangentBundle I₂ E²; ℝ⟯ :=
  basicFunction coordX ^ 2 + basicFunction coordY ^ 2 + px ^ 2 + py ^ 2

/-- Trace invariant `f_2 = (1/2)(p_y^2 + y^2)^2 + (1/2)(p_x^2 + x^2)^2` (line 1215). -/
def ex54F2 : C^∞⟮I₂c, CotangentBundle I₂ E²; ℝ⟯ :=
  (2⁻¹ : ℝ) • (py ^ 2 + basicFunction coordY ^ 2) ^ 2 +
    (2⁻¹ : ℝ) • (px ^ 2 + basicFunction coordX ^ 2) ^ 2

@[simp] theorem ex5_4_e1_apply (α : CotangentBundle I₂ E²) :
    ex54E1 α = (2⁻¹ : ℝ) * (px α ^ 2 + α.proj 0 ^ 2) := by simp [ex54E1, smul_eq_mul]; ring

@[simp] theorem ex5_4_e2_apply (α : CotangentBundle I₂ E²) :
    ex54E2 α = (2⁻¹ : ℝ) * (py α ^ 2 + α.proj 1 ^ 2) := by simp [ex54E2, smul_eq_mul]; ring

@[simp] theorem ex5_4_f1_apply (α : CotangentBundle I₂ E²) :
    ex54F1 α = α.proj 0 ^ 2 + α.proj 1 ^ 2 + px α ^ 2 + py α ^ 2 := by simp [ex54F1]

@[simp] theorem ex5_4_f2_apply (α : CotangentBundle I₂ E²) :
    ex54F2 α =
      (2⁻¹ : ℝ) * (py α ^ 2 + α.proj 1 ^ 2) ^ 2 + (2⁻¹ : ℝ) * (px α ^ 2 + α.proj 0 ^ 2) ^ 2 := by
  simp [ex54F2, smul_eq_mul]

private theorem ex5_4_verticalDeriv_facts (α : CotangentBundle I₂ E²) :
    (∀ δp : E² →L[ℝ] ℝ,
        planeVerticalDeriv ex54SpecialMap α δp eX = ex54E1 α * δp eX ∧
          planeVerticalDeriv ex54SpecialMap α δp eY = ex54E2 α * δp eY) ∧
      LinearMap.toMatrix planeCovectorBasis planeCovectorBasis
          (planeVerticalDeriv ex54SpecialMap α).toLinearMap =
        !![ex54E1 α, 0; 0, ex54E2 α] := by
  let p₀ := tangentCovCLE α.proj α.2
  have hx : HasFDerivAt (fun p ↦ px (ex54SpecialMap (mkPlaneCot α.proj p)))
      (ex54E1 α • pxFiber + (0 : ℝ) • pyFiber) p₀ :=
    (hasFDerivAt_plane_cubic _ pxFiber ((2⁻¹ : ℝ) * α.proj 0 ^ 2) p₀ fun p ↦ by
      simpa only [mkPlaneCot_proj, px_mkPlaneCot, pxFiber_apply] using
        (ex5_4_specialMap_apply (mkPlaneCot α.proj p)).2.1).congr_fderiv (by
      ext u; dsimp only [p₀]; simp only [smul_apply, zero_smul, add_zero, pxFiber_apply,
        ← px_eq_snd, smul_eq_mul, ex5_4_e1_apply]; ring)
  have hy : HasFDerivAt (fun p ↦ py (ex54SpecialMap (mkPlaneCot α.proj p)))
      ((0 : ℝ) • pxFiber + ex54E2 α • pyFiber) p₀ :=
    (hasFDerivAt_plane_cubic _ pyFiber ((2⁻¹ : ℝ) * α.proj 1 ^ 2) p₀ fun p ↦ by
      simpa only [mkPlaneCot_proj, py_mkPlaneCot, pyFiber_apply] using
        (ex5_4_specialMap_apply (mkPlaneCot α.proj p)).2.2).congr_fderiv (by
      ext u; dsimp only [p₀]; simp only [smul_apply, zero_smul, zero_add, pyFiber_apply,
        ← py_eq_snd, smul_eq_mul, ex5_4_e2_apply]; ring)
  have hres := verticalFiberDeriv_plane_of_hasFDerivAt ex54SpecialMap α hx hy
  refine ⟨fun δp ↦ ?_, hres.2.2⟩
  rw [planeVerticalDeriv_apply_eq, planeVerticalDeriv_apply_eq]
  exact ⟨by rw [(hres.1 δp).1]; ring, by rw [(hres.1 δp).2]; ring⟩

/-- Trace invariants `f_1, f_2` (`ReebCosy.tex`, line 1215) for `ex54SpecialMap`. -/
theorem ex5_4_trace_formulas (α : CotangentBundle I₂ E²) :
    traceCotangentEnd (foulingOperator ex54SpecialMap) α = ex54F1 α ∧
      traceCotangentEnd (cotangentEndPow (foulingOperator ex54SpecialMap) 2) α = ex54F2 α := by
  have htr := traceCotangentEnd_foulingOperator_one_two_of_toMatrix ex54SpecialMap α
    (ex5_4_verticalDeriv_facts α).2
  exact ⟨by rw [htr.1, ex5_4_f1_apply, ex5_4_e1_apply, ex5_4_e2_apply]; ring,
    by rw [htr.2, ex5_4_f2_apply, ex5_4_e1_apply, ex5_4_e2_apply]; ring⟩

private theorem ex5_4_planeVerticalDeriv_basis (α : CotangentBundle I₂ E²) :
    planeVerticalDeriv ex54SpecialMap α π₀ = ex54E1 α • π₀ ∧
      planeVerticalDeriv ex54SpecialMap α π₁ = ex54E2 α • π₁ := by
  have h := (ex5_4_verticalDeriv_facts α).1
  exact ⟨planeCov_ext (by rw [(h _).1, proj_zero_eX, smul_apply, proj_zero_eX, smul_eq_mul])
      (by rw [(h _).2, proj_zero_eY, mul_zero, smul_apply, proj_zero_eY, smul_zero]),
    planeCov_ext (by rw [(h _).1, proj_one_eX, mul_zero, smul_apply, proj_one_eX, smul_zero])
      (by rw [(h _).2, proj_one_eY, smul_apply, proj_one_eY, smul_eq_mul])⟩

private theorem ex5_4_vert_eig (α : CotangentBundle I₂ E²) {πk : E² →L[ℝ] ℝ} {η : Ω¹E²} {v : 𝔛E²}
    {e : ℝ} (hη : (tangentCovCLE α.proj).symm πk = degreeOneEquiv η α.proj)
    (hv : degreeOneEquiv η α.proj (v α.proj) = 1)
    (heig : planeVerticalDeriv ex54SpecialMap α πk = e • πk) :
    Module.End.HasEigenvector (verticalFiberDeriv ex54SpecialMap α).toLinearMap e
      (degreeOneEquiv η α.proj) := by
  rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff]
  refine ⟨ContinuousLinearMap.ext fun u ↦ ?_, fun h0 ↦ one_ne_zero <| by
    have h1 := congrArg (· (v α.proj)) h0; rwa [hv, zero_apply] at h1⟩
  let uE : E² := u
  change verticalFiberDeriv ex54SpecialMap α (degreeOneEquiv η α.proj) uE =
    (e • degreeOneEquiv η α.proj) uE; rw [← hη, ← planeVerticalDeriv_apply_eq, heig]; rfl

/-- `e_1` and `e_2` (`ReebCosy.tex`, line 1219) are eigenvalues of `verticalFiberDeriv
ex54SpecialMap α` with explicit nonzero eigenvectors `dx` and `dy`. -/
theorem ex5_4_eigenvalues_verticalFiberDeriv (α : CotangentBundle I₂ E²) :
    Module.End.HasEigenvector (verticalFiberDeriv ex54SpecialMap α).toLinearMap (ex54E1 α)
        (degreeOneEquiv dxForm α.proj) ∧
      Module.End.HasEigenvector (verticalFiberDeriv ex54SpecialMap α).toLinearMap (ex54E2 α)
        (degreeOneEquiv dyForm α.proj) ∧
      Module.End.HasEigenvalue (verticalFiberDeriv ex54SpecialMap α).toLinearMap (ex54E1 α) ∧
      Module.End.HasEigenvalue (verticalFiberDeriv ex54SpecialMap α).toLinearMap
        (ex54E2 α) := by
  have hb := ex5_4_planeVerticalDeriv_basis α
  have hv1 := ex5_4_vert_eig α (πk := π₀)
    (by ext u; exact (degreeOneEquiv_dxForm_apply α.proj u).symm)
    (by rw [degreeOneEquiv_dxForm_apply, proj_zero_vecX]) hb.1
  have hv2 := ex5_4_vert_eig α (πk := π₁)
    (by ext u; exact (degreeOneEquiv_dyForm_apply α.proj u).symm)
    (by rw [degreeOneEquiv_dyForm_apply, proj_one_vecY]) hb.2
  exact ⟨hv1, hv2, Module.End.hasEigenvalue_of_hasEigenvector hv1,
    Module.End.hasEigenvalue_of_hasEigenvector hv2⟩

/-- `e_1` and `e_2` are eigenvalues of `foulingOperator ex54SpecialMap α` with explicit
horizontal eigenvectors `π*(dx)` and `π*(dy)`. -/
theorem ex5_4_eigenvalues_foulingOperator (α : CotangentBundle I₂ E²) :
    Module.End.HasEigenvector (foulingOperator ex54SpecialMap α).toLinearMap (ex54E1 α)
        (horizCotCov α (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0)) ∧
      Module.End.HasEigenvector (foulingOperator ex54SpecialMap α).toLinearMap (ex54E2 α)
        (horizCotCov α (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1)) ∧
      Module.End.HasEigenvalue (foulingOperator ex54SpecialMap α).toLinearMap (ex54E1 α) ∧
      Module.End.HasEigenvalue (foulingOperator ex54SpecialMap α).toLinearMap (ex54E2 α) := by
  have hp := ex5_4_planeVerticalDeriv_basis α
  have h1 := hasEigenvector_foulingOperator_of_planeVerticalDeriv ex54SpecialMap α
    (fun h ↦ one_ne_zero <| (congrArg (· eX) h).symm.trans proj_zero_eX |>.symm) hp.1
  have h2 := hasEigenvector_foulingOperator_of_planeVerticalDeriv ex54SpecialMap α
    (fun h ↦ one_ne_zero <| (congrArg (· eY) h).symm.trans proj_one_eY |>.symm) hp.2
  exact ⟨h1, h2, Module.End.hasEigenvalue_of_hasEigenvector h1,
    Module.End.hasEigenvalue_of_hasEigenvector h2⟩

/-- In Example 5.4, `f_1, f_2, e_1, e_2` (as well as every trace `\mathrm{Tr}(L_{Ψ_T}^l)`) are
first integrals of `X_H` and Poisson-commute with `H = (1/2)(p_x^2 + p_y^2) + (1/2)(x^2 + y^2)`. -/
theorem ex5_4_firstIntegrals :
    (∀ (l : ℕ) (α : CotangentBundle I₂ E²),
        mvfderiv I₂c (traceCotangentEnd (cotangentEndPow (foulingOperator ex54SpecialMap) l)) α
          (hamiltonianSection (mechanicalHamiltonian euclideanMetric2 vHarmonic) α) = 0) ∧
      (∀ α : CotangentBundle I₂ E²,
        mvfderiv I₂c ex54F1 α
            (hamiltonianSection (mechanicalHamiltonian euclideanMetric2 vHarmonic) α) = 0 ∧
          mvfderiv I₂c ex54F2 α
            (hamiltonianSection (mechanicalHamiltonian euclideanMetric2 vHarmonic) α) = 0 ∧
          mvfderiv I₂c ex54E1 α
            (hamiltonianSection (mechanicalHamiltonian euclideanMetric2 vHarmonic) α) = 0 ∧
          mvfderiv I₂c ex54E2 α
            (hamiltonianSection (mechanicalHamiltonian euclideanMetric2 vHarmonic) α) = 0) ∧
      (CotangentBundle.symplecticForm I₂ E²).poissonBracket
          ex54F1 (mechanicalHamiltonian euclideanMetric2 vHarmonic) = 0 ∧
      (CotangentBundle.symplecticForm I₂ E²).poissonBracket
          ex54F2 (mechanicalHamiltonian euclideanMetric2 vHarmonic) = 0 ∧
      (CotangentBundle.symplecticForm I₂ E²).poissonBracket
          ex54E1 (mechanicalHamiltonian euclideanMetric2 vHarmonic) = 0 ∧
      (CotangentBundle.symplecticForm I₂ E²).poissonBracket
          ex54E2 (mechanicalHamiltonian euclideanMetric2 vHarmonic) = 0 := by
  have he1 (α : CotangentBundle I₂ E²) : mvfderiv I₂c ex54E1 α
      (hamiltonianSection (mechanicalHamiltonian euclideanMetric2 vHarmonic) α) = 0 := by
    have hc := hs_coords vHarmonic α
    rw [mvfderiv_cot_of_hasFDerivAt ex54E1
      (fun w ↦ (2⁻¹ : ℝ) * (pxFiber w.2 ^ 2 + w.1 0 ^ 2))
      (fun z ↦ by rw [ex5_4_e1_apply, px_eq_snd]; rfl) α
      (hasFDerivAt_planeEnergy α 0 pxFiber), planeEnergyFDeriv_apply, pxFiber_apply,
      pxFiber_apply, ← px_eq_snd α, hc.1, hc.2.2.1, partialX_V_harmonic, coordX_apply]; ring
  have he2 (α : CotangentBundle I₂ E²) : mvfderiv I₂c ex54E2 α
      (hamiltonianSection (mechanicalHamiltonian euclideanMetric2 vHarmonic) α) = 0 := by
    have hc := hs_coords vHarmonic α
    rw [mvfderiv_cot_of_hasFDerivAt ex54E2
      (fun w ↦ (2⁻¹ : ℝ) * (pyFiber w.2 ^ 2 + w.1 1 ^ 2))
      (fun z ↦ by rw [ex5_4_e2_apply, py_eq_snd]; rfl) α
      (hasFDerivAt_planeEnergy α 1 pyFiber), planeEnergyFDeriv_apply, pyFiber_apply,
      pyFiber_apply, ← py_eq_snd α, hc.2.1, hc.2.2.2, partialY_V_harmonic, coordY_apply]; ring
  have hf1 := isFirstIntegral_of_eq_trace isFoulingMap_ex5_4_special 1 ex54F1 fun β ↦ by
    rw [traceCotangentEnd_pow_one]; exact (ex5_4_trace_formulas β).1.symm
  have hf2 := isFirstIntegral_of_eq_trace isFoulingMap_ex5_4_special 2 ex54F2 fun β ↦
    (ex5_4_trace_formulas β).2.symm
  exact ⟨isFirstIntegral_trace_foulingOperator_pow isFoulingMap_ex5_4_special,
    fun α ↦ ⟨hf1 α, hf2 α, he1 α, he2 α⟩,
    poissonBracket_eq_zero_of_mvfderiv_eq_zero vHarmonic _ hf1,
    poissonBracket_eq_zero_of_mvfderiv_eq_zero vHarmonic _ hf2,
    poissonBracket_eq_zero_of_mvfderiv_eq_zero vHarmonic _ he1,
    poissonBracket_eq_zero_of_mvfderiv_eq_zero vHarmonic _ he2⟩

/-- Open dense locus `{α | e_1(α) ≠ e_2(α) ∧ e_1(α) ≠ 0 ∧ e_2(α) ≠ 0}` for `df_1, df_2`. -/
def ex54Locus : Set (CotangentBundle I₂ E²) :=
  {α | ex54E1 α ≠ ex54E2 α ∧ ex54E1 α ≠ 0 ∧ ex54E2 α ≠ 0}

/-- `ex54Locus` is open, nonempty, and dense in `T* E^2`. -/
theorem ex5_4_locus_open_dense :
    IsOpen ex54Locus ∧ ex54Locus.Nonempty ∧ Dense ex54Locus := by
  refine ⟨?_, ?_, dense_iff_inter_open.mpr fun U hUo ⟨α₀, hα₀⟩ ↦ ?_⟩
  · exact (isOpen_ne_fun ex54E1.contMDiff.continuous ex54E2.contMDiff.continuous).inter
      ((isOpen_ne_fun ex54E1.contMDiff.continuous continuous_const).inter
        (isOpen_ne_fun ex54E2.contMDiff.continuous continuous_const))
  · let αp := mkPlaneCot 0 ((2 : ℝ) • π₀ + π₁)
    have h1 : ex54E1 αp = 2 := by
      rw [ex5_4_e1_apply, px_mkPlaneCot, mkPlaneCot_proj, add_apply, smul_apply, proj_zero_eX,
        proj_one_eX, PiLp.zero_apply, smul_eq_mul]; norm_num
    have h2 : ex54E2 αp = (2⁻¹ : ℝ) := by
      rw [ex5_4_e2_apply, py_mkPlaneCot, mkPlaneCot_proj, add_apply, smul_apply, proj_zero_eY,
        proj_one_eY, PiLp.zero_apply, smul_eq_mul]; norm_num
    exact ⟨αp, by rw [h1, h2]; norm_num, by rw [h1]; norm_num, by rw [h2]; norm_num⟩
  · let q₀ := α₀.proj; let p₀ : E² →L[ℝ] ℝ := tangentCovCLE q₀ α₀.2
    let γ : ℝ → CotangentBundle I₂ E² := fun t ↦ mkPlaneCot q₀ (p₀ + t • π₀ + (2 * t) • π₁)
    have hγ : Continuous γ := (continuous_iff_continuousAt.mpr fun p ↦
      (TauCeti.CotangentBundle.hasMFDerivAt_mk (I := I₂) q₀
        (hasMFDerivAt_id (I := 𝓘(ℝ, E² →L[ℝ] ℝ)) p)).continuousAt).comp
      ((continuous_const.add (continuous_id.smul continuous_const)).add
        ((continuous_const.mul continuous_id).smul continuous_const))
    have h0 : γ 0 = α₀ := by
      rw [show γ 0 = mkPlaneCot q₀ p₀ from congrArg (mkPlaneCot q₀) (by simp)]; cases α₀; rfl
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp ((hUo.preimage hγ).mem_nhds (h0 ▸ hα₀))
    let a := p₀ eX; let b := p₀ eY; let x₀ := q₀ 0; let y₀ := q₀ 1
    let mkQ (c₂ c₁ c₀ : ℝ) : Polynomial ℝ :=
      Polynomial.C c₂ * Polynomial.X ^ 2 + Polynomial.C c₁ * Polynomial.X + Polynomial.C c₀
    let P₁ := mkQ 1 (2 * a) (a ^ 2 + x₀ ^ 2); let P₂ := mkQ 4 (4 * b) (b ^ 2 + y₀ ^ 2)
    let P₃ := mkQ (-3) (2 * a - 4 * b) (a ^ 2 + x₀ ^ 2 - (b ^ 2 + y₀ ^ 2))
    have hc2 {c₂ c₁ c₀ : ℝ} (hc : c₂ ≠ 0) : mkQ c₂ c₁ c₀ ≠ 0 :=
      fun h ↦ hc (by simpa [mkQ] using congrArg (fun p : Polynomial ℝ ↦ p.coeff 2) h)
    have hP : P₁ * P₂ * P₃ ≠ 0 :=
      mul_ne_zero (mul_ne_zero (hc2 one_ne_zero) (hc2 (by norm_num))) (hc2 (by norm_num))
    obtain ⟨t, ht_Ioo, ht_not⟩ := ((Set.Ioo_infinite (by linarith : -ε < ε)).sdiff
      (P₁ * P₂ * P₃).roots.toFinset.finite_toSet).nonempty
    have ht_eval : P₁.eval t * P₂.eval t * P₃.eval t ≠ 0 := fun hz ↦ ht_not (Finset.mem_coe.mpr
      (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP).mpr
        (Polynomial.IsRoot.def.mpr (by simpa only [Polynomial.eval_mul] using hz)))))
    have hpx : px (γ t) = a + t := (px_mkPlaneCot q₀ _).trans (by simp [a])
    have hpy : py (γ t) = b + 2 * t := (py_mkPlaneCot q₀ _).trans (by simp [b])
    have hp (c₂ c₁ c₀ : ℝ) : (mkQ c₂ c₁ c₀).eval t = c₂ * t ^ 2 + c₁ * t + c₀ := by simp [mkQ]
    have he1 : P₁.eval t = 2 * ex54E1 (γ t) := by
      rw [ex5_4_e1_apply, hpx, show (γ t).proj = q₀ from rfl]
      dsimp only [P₁, x₀]; rw [hp]; ring
    have he2 : P₂.eval t = 2 * ex54E2 (γ t) := by
      rw [ex5_4_e2_apply, hpy, show (γ t).proj = q₀ from rfl]
      dsimp only [P₂, y₀]; rw [hp]; ring
    have he3 : P₃.eval t = 2 * (ex54E1 (γ t) - ex54E2 (γ t)) := by
      rw [ex5_4_e1_apply, ex5_4_e2_apply, hpx, hpy, show (γ t).proj = q₀ from rfl]
      dsimp only [P₃, x₀, y₀]; rw [hp]; ring
    exact ⟨γ t, hball (by simpa [Real.dist_eq, abs_lt] using ht_Ioo),
      fun h ↦ ht_eval (by simp [he3, h]),
      fun h ↦ ht_eval (by simp [he1, h]), fun h ↦ ht_eval (by simp [he2, h])⟩

/-- On `ex54Locus`, the differentials `df_1(α)` and `df_2(α)` are linearly independent. -/
theorem ex5_4_f1_f2_linearIndependent {α : CotangentBundle I₂ E²} (hα : α ∈ ex54Locus) :
    LinearIndependent ℝ ![mvfderiv I₂c ex54F1 α, mvfderiv I₂c ex54F2 α] := by
  have he1 := hasFDerivAt_planeEnergy α 0 pxFiber
  have he2 := hasFDerivAt_planeEnergy α 1 pyFiber
  have hf1 (v : TangentSpace I₂c α) : mvfderiv I₂c ex54F1 α v =
      ((2 : ℝ) • planeEnergyFDeriv α 0 pxFiber + (2 : ℝ) • planeEnergyFDeriv α 1 pyFiber)
        (cotangentTangCLE α v) :=
    mvfderiv_cot_of_hasFDerivAt ex54F1
      (fun w ↦ w.1 0 ^ 2 + w.1 1 ^ 2 + pxFiber w.2 ^ 2 + pyFiber w.2 ^ 2)
      (fun z ↦ by rw [ex5_4_f1_apply, px_eq_snd, py_eq_snd]; rfl) α
      (((he1.const_mul 2).add (he2.const_mul 2)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun w ↦ by dsimp only; rw [Pi.add_apply]; ring)) v
  have hf2 (v : TangentSpace I₂c α) : mvfderiv I₂c ex54F2 α v =
      ((4 * ex54E1 α) • planeEnergyFDeriv α 0 pxFiber +
        (4 * ex54E2 α) • planeEnergyFDeriv α 1 pyFiber) (cotangentTangCLE α v) :=
    mvfderiv_cot_of_hasFDerivAt ex54F2
      (fun w ↦ (2⁻¹ : ℝ) * (pyFiber w.2 ^ 2 + w.1 1 ^ 2) ^ 2 +
        (2⁻¹ : ℝ) * (pxFiber w.2 ^ 2 + w.1 0 ^ 2) ^ 2)
      (fun z ↦ by rw [ex5_4_f2_apply, px_eq_snd, py_eq_snd]; rfl) α
      ((((he1.mul he1).const_mul 2).add ((he2.mul he2).const_mul 2)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun w ↦ by
          dsimp only; rw [Pi.add_apply, Pi.mul_apply, Pi.mul_apply]; ring)
        |>.congr_fderiv (ContinuousLinearMap.ext fun _ ↦ by
          simp only [add_apply, smul_apply, smul_eq_mul, pxFiber_apply, pyFiber_apply,
            ← px_eq_snd, ← py_eq_snd, ex5_4_e1_apply, ex5_4_e2_apply]; ring)) v
  rw [Fintype.linearIndependent_iff]; intro c hc; rw [Fin.sum_univ_two] at hc
  have hev (w : E² × (E² →L[ℝ] ℝ)) :
      (2 * c 0 + 4 * ex54E1 α * c 1) * planeEnergyFDeriv α 0 pxFiber w +
        (2 * c 0 + 4 * ex54E2 α * c 1) * planeEnergyFDeriv α 1 pyFiber w = 0 := by
    have hw := congrArg (fun L : TangentSpace I₂c α →L[ℝ] ℝ ↦ L ((cotangentTangCLE α).symm w)) hc
    simp only [add_apply, smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
      zero_apply, hf1, hf2, ContinuousLinearEquiv.apply_symm_apply] at hw
    linarith
  have hk1 : 2 * c 0 + 4 * ex54E1 α * c 1 = 0 := by
    have hq := hev (eX, 0); have hp := hev (0, π₀)
    simp only [planeEnergyFDeriv_apply, pxFiber_apply, pyFiber_apply, zero_apply, eX_zero,
      eX_one, PiLp.zero_apply, proj_zero_eX, proj_zero_eY, mul_zero, add_zero, zero_add, mul_one,
      ← px_eq_snd] at hq hp
    by_contra hk; exact hα.2.1 (by simp [ex5_4_e1_apply,
      (mul_eq_zero.mp hq).resolve_left hk, (mul_eq_zero.mp hp).resolve_left hk])
  have hk2 : 2 * c 0 + 4 * ex54E2 α * c 1 = 0 := by
    have hq := hev (eY, 0); have hp := hev (0, π₁)
    simp only [planeEnergyFDeriv_apply, pxFiber_apply, pyFiber_apply, zero_apply, eY_zero,
      eY_one, PiLp.zero_apply, proj_one_eX, proj_one_eY, mul_zero, add_zero, zero_add, mul_one,
      ← py_eq_snd] at hq hp
    by_contra hk; exact hα.2.2 (by simp [ex5_4_e2_apply,
      (mul_eq_zero.mp hq).resolve_left hk, (mul_eq_zero.mp hp).resolve_left hk])
  have hc1 : c 1 = 0 := (mul_eq_zero.mp (by linarith :
    4 * (ex54E1 α - ex54E2 α) * c 1 = 0)).resolve_left
    (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hα.1))
  have hc0 : c 0 = 0 := by rw [hc1, mul_zero, add_zero] at hk1; linarith
  intro i; fin_cases i <;> assumption

end Example5_4

end Papers.arxiv_2607_17407
