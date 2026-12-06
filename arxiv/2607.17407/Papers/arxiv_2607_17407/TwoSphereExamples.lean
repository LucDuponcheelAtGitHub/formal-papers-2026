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

public import Papers.arxiv_2607_17407.TwoSphereSystems

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Two-Sphere Trace Helpers and Example 6.1

This module formalizes fiberwise trace/vertical-derivative helpers on `T* uS2` and Section 6
Example 6.1 (`ReebCosy.tex`, lines 1436–1477, `arXiv:2607.17407v2`) on `(uS2, gS2)`,
together with trace first integrals and functional independence on an open dense locus.
Example 6.2 and the Section 6 note on `P_φ` live in `TwoSphereExample62.lean`.

## Source correspondence

- `ReebCosy.tex` (`arXiv:2607.17407v2`): Example 6.1
  (lines 1436–1477).
-/

public section

noncomputable section

namespace Papers.arxiv_2607_17407

open Bundle Filter Function Set Manifold TauCeti VectorField
open scoped ContDiff Manifold Topology

local notation "I_S2" => 𝓘(ℝ, ℝ × ℝ)
local notation "F_S2" => (ℝ × ℝ) →L[ℝ] ℝ
local notation "T*U_S2" => CotangentBundle 𝓘(ℝ, ℝ × ℝ) uS2
local notation "I_cotS2" => ModelWithCorners.prod 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, (ℝ × ℝ) →L[ℝ] ℝ)

/-! ### Fiberwise trace, vertical derivative, and local chart helpers on `T* uS2` -/

section TraceAndIndependenceHelpers

/-- Construct a point in `T* uS2` from base point `q` and fiber covector `p`. -/
abbrev mkCotS2 (q : uS2) (p : F_S2) : T*U_S2 :=
  TotalSpace.mk' F_S2 (E := fun y : uS2 ↦ TangentSpace I_S2 y →L[ℝ] ℝ) q p

/-- Vertical curve `t ↦ (α.proj, α.2 + t • η)` in the cotangent fiber over `α.proj`. -/
abbrev mkVert (α : T*U_S2) (η : TangentSpace I_S2 α.proj →L[ℝ] ℝ) (t : ℝ) : T*U_S2 :=
  TotalSpace.mk' F_S2 (E := fun y : uS2 ↦ TangentSpace I_S2 y →L[ℝ] ℝ) α.proj (α.2 + t • η)

@[simp] theorem mkVert_zero (α : T*U_S2) (η : TangentSpace I_S2 α.proj →L[ℝ] ℝ) :
    mkVert α η 0 = α := by cases α; simp [mkVert]

/-- Continuous linear equivalence `((ℝ × ℝ) →L[ℝ] ℝ) ≃L[ℝ] ℝ × ℝ` evaluating on `(1, 0)` and
`(0, 1)`. -/
def cotangentFiberCLES2 : F_S2 ≃L[ℝ] ℝ × ℝ where
  toFun ξ := (ξ (1, 0), ξ (0, 1)); map_add' _ _ := rfl; map_smul' _ _ := rfl
  invFun v := v.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + v.2 • ContinuousLinearMap.snd ℝ ℝ ℝ
  left_inv ξ := ContinuousLinearMap.ext fun ⟨u₁, u₂⟩ ↦ by
    conv_rhs => rw [show (u₁, u₂) = u₁ • ((1 : ℝ), (0 : ℝ)) + u₂ • ((0 : ℝ), (1 : ℝ)) from by
      ext <;> simp, map_add, map_smul, map_smul]
    simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul]; ring
  right_inv _ := by ext <;> simp
  continuous_toFun := (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.prodMk
    (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).continuous
  continuous_invFun :=
    (continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)

@[simp] theorem cotangentFiberCLE_S2_apply (ξ : F_S2) :
    cotangentFiberCLES2 ξ = (ξ (1, 0), ξ (0, 1)) := by rfl

@[simp] theorem cotangentFiberCLE_S2_symm_apply (v : ℝ × ℝ) : cotangentFiberCLES2.symm v =
    v.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + v.2 • ContinuousLinearMap.snd ℝ ℝ ℝ := by rfl

/-- Linear equivalence `((ℝ × ℝ) →L[ℝ] ℝ) ≃ₗ[ℝ] Fin 2 → ℝ` sending `ξ ↦ ![ξ (1, 0), ξ (0, 1)]`. -/
def cotangentFiberEquivS2 : F_S2 ≃ₗ[ℝ] (Fin 2 → ℝ) :=
  cotangentFiberCLES2.toLinearEquiv.trans
    { toFun := fun v ↦ ![v.1, v.2], map_add' := fun _ _ ↦ funext fun i ↦ by fin_cases i <;> rfl,
      map_smul' := fun _ _ ↦ funext fun i ↦ by fin_cases i <;> rfl,
      invFun := fun w ↦ (w 0, w 1), left_inv := fun ⟨_, _⟩ ↦ rfl,
      right_inv := fun _ ↦ funext fun i ↦ by fin_cases i <;> rfl }

@[simp] theorem cotangentFiberEquivS2_apply (ξ : F_S2) :
    cotangentFiberEquivS2 ξ = ![ξ (1, 0), ξ (0, 1)] := by rfl

private def fiberCLE (q : uS2) : (TangentSpace I_S2 q →L[ℝ] ℝ) ≃L[ℝ] ℝ × ℝ := cotangentFiberCLES2

private def fiberEquivFin2 (q : uS2) :
    (TangentSpace I_S2 q →L[ℝ] ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) := cotangentFiberEquivS2

private theorem cotangentFiberCLE_eq_pθ_pφ (z : T*U_S2) :
    fiberCLE z.proj z.2 = (pθ z, pφ z) :=
  Prod.ext (by rw [pθ_apply, dθ_vf_apply]; rfl) (by rw [pφ_apply, dφ_vf_apply]; rfl)

private theorem verticalFiberDeriv_S2_eq_of_hasFDerivAt (Ψ : BundleMapOverId I_S2 uS2)
    (α : T*U_S2) {g₀ g₁ : ℝ × ℝ → ℝ} {m00 m01 m10 m11 : ℝ}
    (hpθ : ∀ p : F_S2, pθ (Ψ (mkCotS2 α.proj p)) = g₀ (p (1, 0), p (0, 1)))
    (hpφ : ∀ p : F_S2, pφ (Ψ (mkCotS2 α.proj p)) = g₁ (p (1, 0), p (0, 1)))
    (hg₀ : HasFDerivAt g₀
      (m00 • ContinuousLinearMap.fst ℝ ℝ ℝ + m01 • ContinuousLinearMap.snd ℝ ℝ ℝ) (pθ α, pφ α))
    (hg₁ : HasFDerivAt g₁
      (m10 • ContinuousLinearMap.fst ℝ ℝ ℝ + m11 • ContinuousLinearMap.snd ℝ ℝ ℝ) (pθ α, pφ α)) :
    LinearMap.toMatrix (Pi.basisFun ℝ (Fin 2)) (Pi.basisFun ℝ (Fin 2))
        ((fiberEquivFin2 α.proj).conj (verticalFiberDeriv Ψ α).toLinearMap) =
      !![m00, m01; m10, m11] := by
  let π₀ : F_S2 := ContinuousLinearMap.fst ℝ ℝ ℝ
  let π₁ : F_S2 := ContinuousLinearMap.snd ℝ ℝ ℝ
  let eCLE : F_S2 ≃L[ℝ] ℝ × ℝ := cotangentFiberCLES2
  let D₀ : F_S2 →L[ℝ] ℝ :=
    (m00 • π₀ + m01 • π₁).comp eCLE.toContinuousLinearMap
  let D₁ : F_S2 →L[ℝ] ℝ :=
    (m10 • π₀ + m11 • π₁).comp eCLE.toContinuousLinearMap
  let L_clm : F_S2 →L[ℝ] F_S2 := D₀.smulRight π₀ + D₁.smulRight π₁
  let p₀ : F_S2 := α.2
  have hpα : eCLE p₀ = (pθ α, pφ α) := cotangentFiberCLE_eq_pθ_pφ α
  have hG : HasFDerivAt (fun p : F_S2 ↦ g₀ (eCLE p) • π₀ + g₁ (eCLE p) • π₁)
      L_clm p₀ := by
    have hg₀' : HasFDerivAt (fun p : F_S2 ↦ g₀ (eCLE p)) D₀ p₀ :=
      HasFDerivAt.comp p₀ (hpα ▸ hg₀) eCLE.hasFDerivAt
    have hg₁' : HasFDerivAt (fun p : F_S2 ↦ g₁ (eCLE p)) D₁ p₀ :=
      HasFDerivAt.comp p₀ (hpα ▸ hg₁) eCLE.hasFDerivAt
    exact (hg₀'.smul_const π₀).add (hg₁'.smul_const π₁)
  have heq : (fun p : F_S2 ↦ (Ψ.fiberMap (mkCotS2 α.proj p) : F_S2)) =
      fun p : F_S2 ↦ g₀ (eCLE p) • π₀ + g₁ (eCLE p) • π₁ := by
    funext p; apply ContinuousLinearMap.ext; intro ⟨u₁, u₂⟩
    let f : F_S2 := Ψ.fiberMap (mkCotS2 α.proj p)
    have h1 : f (1, 0) = g₀ (eCLE p) := by
      have hp1 := hpθ p
      rw [pθ_bundleMapOverId_apply, dθ_vf_apply] at hp1
      exact hp1
    have h2 : f (0, 1) = g₁ (eCLE p) := by
      have hp2 := hpφ p
      rw [pφ_bundleMapOverId_apply, dφ_vf_apply] at hp2
      exact hp2
    have hv : (u₁, u₂) = u₁ • ((1 : ℝ), (0 : ℝ)) + u₂ • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    have hlhs : f (u₁, u₂) = u₁ * g₀ (eCLE p) + u₂ * g₁ (eCLE p) := by
      rw [hv, f.map_add, f.map_smul, f.map_smul, smul_eq_mul, smul_eq_mul, h1, h2]
    have hrhs : (g₀ (eCLE p) • π₀ + g₁ (eCLE p) • π₁) (u₁, u₂) =
        u₁ * g₀ (eCLE p) + u₂ * g₁ (eCLE p) := by
      simp only [π₀, π₁, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', smul_eq_mul]; ring
    exact hlhs.trans hrhs.symm
  have hvfd_eq : (verticalFiberDeriv Ψ α : F_S2 →L[ℝ] F_S2) = L_clm := by
    rw [verticalFiberDeriv_def, heq]; exact hG.fderiv
  have hbas0 : (cotangentFiberEquivS2.symm (Pi.basisFun ℝ (Fin 2) 0) : F_S2) = π₀ := by
    apply ContinuousLinearMap.ext; intro ⟨u₁, u₂⟩
    simp [cotangentFiberEquivS2, π₀]
  have hbas1 : (cotangentFiberEquivS2.symm (Pi.basisFun ℝ (Fin 2) 1) : F_S2) = π₁ := by
    apply ContinuousLinearMap.ext; intro ⟨u₁, u₂⟩
    simp [cotangentFiberEquivS2, π₁]
  have hL0 : L_clm π₀ (1, 0) = m00 ∧ L_clm π₀ (0, 1) = m10 := by
    constructor <;>
      simp [L_clm, D₀, D₁, eCLE, π₀, π₁, cotangentFiberCLE_S2_apply]
  have hL1 : L_clm π₁ (1, 0) = m01 ∧ L_clm π₁ (0, 1) = m11 := by
    constructor <;>
      simp [L_clm, D₀, D₁, eCLE, π₀, π₁, cotangentFiberCLE_S2_apply]
  have hcol0 : cotangentFiberEquivS2
      ((verticalFiberDeriv Ψ α : F_S2 →L[ℝ] F_S2)
        (cotangentFiberEquivS2.symm (Pi.basisFun ℝ (Fin 2) 0))) = ![m00, m10] := by
    have hv0 : (verticalFiberDeriv Ψ α : F_S2 →L[ℝ] F_S2) π₀ = L_clm π₀ :=
      congrArg (· π₀) hvfd_eq
    rw [hbas0, hv0, cotangentFiberEquivS2_apply, hL0.1, hL0.2]
  have hcol1 : cotangentFiberEquivS2
      ((verticalFiberDeriv Ψ α : F_S2 →L[ℝ] F_S2)
        (cotangentFiberEquivS2.symm (Pi.basisFun ℝ (Fin 2) 1))) = ![m01, m11] := by
    have hv1 : (verticalFiberDeriv Ψ α : F_S2 →L[ℝ] F_S2) π₁ = L_clm π₁ :=
      congrArg (· π₁) hvfd_eq
    rw [hbas1, hv1, cotangentFiberEquivS2_apply, hL1.1, hL1.2]
  ext i j
  rw [LinearMap.toMatrix_apply, Pi.basisFun_repr, LinearEquiv.conj_apply,
    LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
    ContinuousLinearMap.coe_coe]
  fin_cases j
  · change (cotangentFiberEquivS2
      ((verticalFiberDeriv Ψ α : F_S2 →L[ℝ] F_S2)
        (cotangentFiberEquivS2.symm (Pi.basisFun ℝ (Fin 2) 0)))) i = _
    rw [hcol0]; fin_cases i <;> rfl
  · change (cotangentFiberEquivS2
      ((verticalFiberDeriv Ψ α : F_S2 →L[ℝ] F_S2)
        (cotangentFiberEquivS2.symm (Pi.basisFun ℝ (Fin 2) 1)))) i = _
    rw [hcol1]; fin_cases i <;> rfl

/-- Trace of `foulingOperator Ψ` at `α ∈ T* uS2` via partial derivatives `(m00, m01; m10, m11)` of
the fiber map `(p_θ, p_φ)`. -/
theorem trace_foulingOperator_S2_of_hasFDerivAt (Ψ : BundleMapOverId I_S2 uS2)
    (α : T*U_S2) {g₀ g₁ : ℝ × ℝ → ℝ} {m00 m01 m10 m11 : ℝ}
    (hpθ : ∀ p : F_S2, pθ (Ψ (TotalSpace.mk' F_S2
      (E := fun y : uS2 ↦ TangentSpace I_S2 y →L[ℝ] ℝ) α.proj p)) = g₀ (p (1, 0), p (0, 1)))
    (hpφ : ∀ p : F_S2, pφ (Ψ (TotalSpace.mk' F_S2
      (E := fun y : uS2 ↦ TangentSpace I_S2 y →L[ℝ] ℝ) α.proj p)) = g₁ (p (1, 0), p (0, 1)))
    (hg₀ : HasFDerivAt g₀
      (m00 • ContinuousLinearMap.fst ℝ ℝ ℝ + m01 • ContinuousLinearMap.snd ℝ ℝ ℝ) (pθ α, pφ α))
    (hg₁ : HasFDerivAt g₁
      (m10 • ContinuousLinearMap.fst ℝ ℝ ℝ + m11 • ContinuousLinearMap.snd ℝ ℝ ℝ) (pθ α, pφ α)) :
    traceCotangentEnd (foulingOperator Ψ) α = 2 * (m00 + m11) := by
  have h1 := trace_foulingOperator_pow_eq_two_mul_trace_fderiv_pow Ψ 1 α
  rw [traceCotangentEnd_def, cotangentEndPow_one_apply, ← traceCotangentEnd_def, pow_one] at h1
  rw [h1, ← LinearMap.trace_conj' _ (fiberEquivFin2 α.proj),
    LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ (Fin 2)),
    verticalFiberDeriv_S2_eq_of_hasFDerivAt Ψ α hpθ hpφ hg₀ hg₁, Matrix.trace_fin_two]; rfl

/-- Trace of `(foulingOperator Ψ)²` at `α ∈ T* uS2` via partial derivatives `(m00, m01; m10, m11)`
of the fiber map `(p_θ, p_φ)`. -/
theorem trace_foulingOperator_sq_S2_of_hasFDerivAt (Ψ : BundleMapOverId I_S2 uS2)
    (α : T*U_S2) {g₀ g₁ : ℝ × ℝ → ℝ} {m00 m01 m10 m11 : ℝ}
    (hpθ : ∀ p : F_S2, pθ (Ψ (TotalSpace.mk' F_S2
      (E := fun y : uS2 ↦ TangentSpace I_S2 y →L[ℝ] ℝ) α.proj p)) = g₀ (p (1, 0), p (0, 1)))
    (hpφ : ∀ p : F_S2, pφ (Ψ (TotalSpace.mk' F_S2
      (E := fun y : uS2 ↦ TangentSpace I_S2 y →L[ℝ] ℝ) α.proj p)) = g₁ (p (1, 0), p (0, 1)))
    (hg₀ : HasFDerivAt g₀
      (m00 • ContinuousLinearMap.fst ℝ ℝ ℝ + m01 • ContinuousLinearMap.snd ℝ ℝ ℝ) (pθ α, pφ α))
    (hg₁ : HasFDerivAt g₁
      (m10 • ContinuousLinearMap.fst ℝ ℝ ℝ + m11 • ContinuousLinearMap.snd ℝ ℝ ℝ) (pθ α, pφ α)) :
    traceCotangentEnd (cotangentEndPow (foulingOperator Ψ) 2) α =
      2 * (m00 ^ 2 + 2 * m01 * m10 + m11 ^ 2) := by
  rw [trace_foulingOperator_pow_eq_two_mul_trace_fderiv_pow Ψ 2 α,
    ← LinearMap.trace_conj' _ (fiberEquivFin2 α.proj),
    LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ (Fin 2)),
    show (fiberEquivFin2 α.proj).conj ((verticalFiberDeriv Ψ α).toLinearMap ^ 2) =
      ((fiberEquivFin2 α.proj).conj (verticalFiberDeriv Ψ α).toLinearMap) ^ 2 from
      LinearMap.ext fun _ ↦ by simp [pow_two, LinearEquiv.conj_apply],
    ← LinearMap.toMatrix_pow, verticalFiberDeriv_S2_eq_of_hasFDerivAt Ψ α hpθ hpφ hg₀ hg₁,
    Matrix.trace_fin_two, sq, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two,
    Fin.sum_univ_two]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one,
    Matrix.cons_val_one]; ring

private theorem mvfderiv_vertical_eq_of_hasDerivAt {f : T*U_S2 → ℝ} {α : T*U_S2}
    (hf : MDifferentiableAt I_cotS2 𝓘(ℝ, ℝ) f α) (η : F_S2) {d : ℝ}
    (hd : HasDerivAt (fun t : ℝ ↦ f (mkVert α η t)) d 0) :
    mvfderiv I_cotS2 f α ((0, η) : TangentSpace I_cotS2 α) = d := by
  let _ : IsManifold I_S2 1 uS2 := IsManifold.of_le (n := ∞) (by simp)
  let p₀ : F_S2 := α.2
  have hp : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, F_S2) (fun t : ℝ ↦ p₀ + t • η) 0
      (ContinuousLinearMap.toSpanSingleton ℝ η) := hasMFDerivAt_iff_hasFDerivAt.mpr
    (((((hasDerivAt_id' (0 : ℝ)).smul_const η).add_const p₀).hasFDerivAt.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ add_comm _ _)).congr_fderiv
      (ContinuousLinearMap.ext fun _ ↦ by simp only [one_smul]; rfl))
  have h0 : mkCotS2 α.proj (p₀ + (0 : ℝ) • η) = α := by
    cases α; exact congrArg (TotalSpace.mk' _ _) (by rw [zero_smul, add_zero])
  have hcomp := ((h0.symm ▸ hf.hasMFDerivAt).comp 0
    (CotangentBundle.hasMFDerivAt_mk (I := I_S2) α.proj hp)).mfderiv
  rw [h0] at hcomp
  have hinr : (ContinuousLinearMap.inr ℝ (ℝ × ℝ) F_S2)
      ((ContinuousLinearMap.toSpanSingleton ℝ η) (1 : ℝ)) = (0, η) := by simp
  exact (mvfderiv_apply_eq_mfderiv_apply f α _).trans <|
    (congrArg (mfderiv I_cotS2 𝓘(ℝ, ℝ) f α) hinr.symm).trans <| (DFunLike.congr_fun
      (hcomp.symm.trans (hasMFDerivAt_iff_hasFDerivAt.mpr hd.hasFDerivAt).mfderiv)
      (1 : ℝ)).trans (one_smul ℝ d)

/-- Vertical `p_θ`-derivative of `f : T* uS2 → ℝ` at `α` via `t ↦ f (q, α.2 + t • dθ(q))`. -/
theorem mvfderiv_vertical_fst_S2 {f : T*U_S2 → ℝ} {α : T*U_S2}
    (hf : MDifferentiableAt I_cotS2 𝓘(ℝ, ℝ) f α) {d : ℝ}
    (hd : HasDerivAt (fun t : ℝ ↦ f (TotalSpace.mk' F_S2
      (E := fun y : uS2 ↦ TangentSpace I_S2 y →L[ℝ] ℝ) α.proj
      (α.2 + t • SmoothForm.degreeOneEquiv dθ α.proj))) d 0) :
    mvfderiv I_cotS2 f α ((0, ContinuousLinearMap.fst ℝ ℝ ℝ) : TangentSpace I_cotS2 α) = d :=
  (ContinuousLinearMap.ext fun v ↦ degreeOneEquiv_dθ α.proj v :
    (SmoothForm.degreeOneEquiv dθ α.proj : F_S2) = ContinuousLinearMap.fst ℝ ℝ ℝ) ▸
    mvfderiv_vertical_eq_of_hasDerivAt hf (SmoothForm.degreeOneEquiv dθ α.proj) hd

/-- Vertical `p_φ`-derivative of `f : T* uS2 → ℝ` at `α` via `t ↦ f (q, α.2 + t • dφ(q))`. -/
theorem mvfderiv_vertical_snd_S2 {f : T*U_S2 → ℝ} {α : T*U_S2}
    (hf : MDifferentiableAt I_cotS2 𝓘(ℝ, ℝ) f α) {d : ℝ}
    (hd : HasDerivAt (fun t : ℝ ↦ f (TotalSpace.mk' F_S2
      (E := fun y : uS2 ↦ TangentSpace I_S2 y →L[ℝ] ℝ) α.proj
      (α.2 + t • SmoothForm.degreeOneEquiv dφ α.proj))) d 0) :
    mvfderiv I_cotS2 f α ((0, ContinuousLinearMap.snd ℝ ℝ ℝ) : TangentSpace I_cotS2 α) = d :=
  (ContinuousLinearMap.ext fun v ↦ degreeOneEquiv_dφ α.proj v :
    (SmoothForm.degreeOneEquiv dφ α.proj : F_S2) = ContinuousLinearMap.snd ℝ ℝ ℝ) ▸
    mvfderiv_vertical_eq_of_hasDerivAt hf (SmoothForm.degreeOneEquiv dφ α.proj) hd

/-- Linear independence of `df₁(α), df₂(α)` from a nonvanishing Jacobian determinant on any pair of
tangent vectors `(v₁, v₂)` in `T_α(T* uS2)`. -/
theorem linearIndependent_mvfderiv_S2_of_det_ne_zero {f₁ f₂ : T*U_S2 → ℝ} {α : T*U_S2}
    (v₁ v₂ : TangentSpace I_cotS2 α) {a₁ b₁ a₂ b₂ : ℝ}
    (ha₁ : mvfderiv I_cotS2 f₁ α v₁ = a₁) (hb₁ : mvfderiv I_cotS2 f₁ α v₂ = b₁)
    (ha₂ : mvfderiv I_cotS2 f₂ α v₁ = a₂) (hb₂ : mvfderiv I_cotS2 f₂ α v₂ = b₂)
    (hdet : a₁ * b₂ - a₂ * b₁ ≠ 0) :
    LinearIndependent ℝ ![mvfderiv I_cotS2 f₁ α, mvfderiv I_cotS2 f₂ α] := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  have h1 := DFunLike.congr_fun hc v₁; have h2 := DFunLike.congr_fun hc v₂
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, add_apply, smul_apply,
    zero_apply, smul_eq_mul, ha₁, hb₁, ha₂, hb₂] at h1 h2
  intro i; fin_cases i
  · exact (mul_eq_zero.mp (by linear_combination b₂ * h1 - a₂ * h2 :
      (a₁ * b₂ - a₂ * b₁) * c 0 = 0)).resolve_left hdet
  · exact (mul_eq_zero.mp (by linear_combination -b₁ * h1 + a₁ * h2 :
      (a₁ * b₂ - a₂ * b₁) * c 1 = 0)).resolve_left hdet

theorem linIndep_vert_S2 {f₁ f₂ : T*U_S2 → ℝ} {α : T*U_S2}
    (hf₁ : MDifferentiableAt I_cotS2 𝓘(ℝ, ℝ) f₁ α) (hf₂ : MDifferentiableAt I_cotS2 𝓘(ℝ, ℝ) f₂ α)
    {a₁ b₁ a₂ b₂ : ℝ}
    (h11 : HasDerivAt (fun t ↦ f₁ (mkVert α (SmoothForm.degreeOneEquiv dθ α.proj) t)) a₁ 0)
    (h12 : HasDerivAt (fun t ↦ f₁ (mkVert α (SmoothForm.degreeOneEquiv dφ α.proj) t)) b₁ 0)
    (h21 : HasDerivAt (fun t ↦ f₂ (mkVert α (SmoothForm.degreeOneEquiv dθ α.proj) t)) a₂ 0)
    (h22 : HasDerivAt (fun t ↦ f₂ (mkVert α (SmoothForm.degreeOneEquiv dφ α.proj) t)) b₂ 0)
    (hdet : a₁ * b₂ - a₂ * b₁ ≠ 0) :
    LinearIndependent ℝ ![mvfderiv I_cotS2 f₁ α, mvfderiv I_cotS2 f₂ α] :=
  linearIndependent_mvfderiv_S2_of_det_ne_zero
    ((0, ContinuousLinearMap.fst ℝ ℝ ℝ) : TangentSpace I_cotS2 α)
    ((0, ContinuousLinearMap.snd ℝ ℝ ℝ) : TangentSpace I_cotS2 α)
    (mvfderiv_vertical_fst_S2 hf₁ h11) (mvfderiv_vertical_snd_S2 hf₁ h12)
    (mvfderiv_vertical_fst_S2 hf₂ h21) (mvfderiv_vertical_snd_S2 hf₂ h22) hdet

theorem pθ_mk (q : uS2) (p : F_S2) : pθ (mkCotS2 q p) = p (1, 0) := by
  rw [pθ_apply, dθ_vf_apply]; rfl
theorem pφ_mk (q : uS2) (p : F_S2) : pφ (mkCotS2 q p) = p (0, 1) := by
  rw [pφ_apply, dφ_vf_apply]; rfl
theorem pθ_mk_dθ (α : T*U_S2) (t : ℝ) :
    pθ (mkVert α (SmoothForm.degreeOneEquiv dθ α.proj) t) = pθ α + t := by
  rw [pθ_apply, pθ_apply]; dsimp only [mkVert, TotalSpace.mk']
  rw [add_apply, smul_apply, degreeOneEquiv_dθ, dθ_vf_apply]; simp
theorem pφ_mk_dθ (α : T*U_S2) (t : ℝ) :
    pφ (mkVert α (SmoothForm.degreeOneEquiv dθ α.proj) t) = pφ α := by
  rw [pφ_apply, pφ_apply]; dsimp only [mkVert, TotalSpace.mk']
  rw [add_apply, smul_apply, degreeOneEquiv_dθ, dφ_vf_apply]; simp
theorem pθ_mk_dφ (α : T*U_S2) (t : ℝ) :
    pθ (mkVert α (SmoothForm.degreeOneEquiv dφ α.proj) t) = pθ α := by
  rw [pθ_apply, pθ_apply]; dsimp only [mkVert, TotalSpace.mk']
  rw [add_apply, smul_apply, degreeOneEquiv_dφ, dθ_vf_apply]; simp
theorem pφ_mk_dφ (α : T*U_S2) (t : ℝ) :
    pφ (mkVert α (SmoothForm.degreeOneEquiv dφ α.proj) t) = pφ α + t := by
  rw [pφ_apply, pφ_apply]; dsimp only [mkVert, TotalSpace.mk']
  rw [add_apply, smul_apply, degreeOneEquiv_dφ, dφ_vf_apply]; simp

theorem tendsto_mkCotS2_coords {z₀ : T*U_S2} {q : ℕ → uS2} {u v : ℕ → ℝ}
    (hq : Tendsto (fun n ↦ (q n).1) atTop (𝓝 z₀.proj.1))
    (hu : Tendsto u atTop (𝓝 (pθ z₀))) (hv : Tendsto v atTop (𝓝 (pφ z₀))) :
    Tendsto (fun n ↦ mkCotS2 (q n) (u n • ContinuousLinearMap.fst ℝ ℝ ℝ +
      v n • ContinuousLinearMap.snd ℝ ℝ ℝ)) atTop (𝓝 z₀) := by
  let _ : IsManifold I_S2 1 uS2 := IsManifold.of_le (n := ∞) (by simp)
  have hext (x y : uS2) : (extChartAt I_S2 x) y = y.1 := by
    simp [extChartAt, TopologicalSpace.Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_coe]
  let L := TauCeti.Manifold.tangentSpaceOpenEquiv (I := I_S2) z₀.proj
  have hsymm_fn (r : uS2) (p : F_S2) : (extChartAt I_cotS2 z₀).symm (r.1, p) = mkCotS2 r p := by
    have htgt : r.1 ∈ (extChartAt I_S2 z₀.proj).target := hext z₀.proj r ▸
      (extChartAt I_S2 z₀.proj).map_source (by simp [TopologicalSpace.Opens.chartAt_eq])
    refine ((Subtype.ext <| by
      rw [← hext z₀.proj _, (extChartAt I_S2 z₀.proj).right_inv htgt] :
      (extChartAt I_S2 z₀.proj).symm r.1 = r) ▸
      TauCeti.CotangentBundle.extChartAt_symm_apply z₀ p htgt).trans ?_
    rw [TangentBundle.continuousLinearMapAt_trivializationAt (by
        simp [TopologicalSpace.Opens.chartAt_eq]),
      show (extChartAt I_S2 z₀.proj : uS2 → ℝ × ℝ) = Subtype.val from funext (hext z₀.proj),
      TauCeti.Manifold.mfderiv_subtype_val]
    exact congrArg (mkCotS2 r) (ContinuousLinearMap.ext fun w ↦
      congrArg p (TauCeti.Manifold.tangentSpaceOpenEquiv_apply r w))
  let p₀ : F_S2 := z₀.2
  have hself : (extChartAt I_cotS2 z₀) z₀ = (z₀.proj.1, p₀) := by
    have hsymmL : Bundle.Trivialization.symmL ℝ (trivializationAt (ℝ × ℝ)
        (TangentSpace I_S2) z₀.proj) z₀.proj = ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
      rw [← TauCeti.Manifold.inverse_mfderiv_extChartAt (I := I_S2) z₀.proj
          (mem_extChartAt_source z₀.proj),
        show (extChartAt I_S2 z₀.proj : uS2 → ℝ × ℝ) = Subtype.val from funext (hext z₀.proj),
        TauCeti.Manifold.mfderiv_subtype_val, ContinuousLinearMap.inverse_eq
          (g := L.symm.toContinuousLinearMap)
          (ContinuousLinearMap.ext fun w ↦ by
            change L (L.symm w) = w; exact L.apply_symm_apply w)
          (ContinuousLinearMap.ext fun w ↦ by
            change L.symm (L w) = w; exact L.symm_apply_apply w)]
      exact ContinuousLinearMap.ext fun w ↦
        TauCeti.Manifold.tangentSpaceOpenEquiv_symm_apply z₀.proj w
    rw [TauCeti.CotangentBundle.extChartAt_apply z₀ z₀, hext z₀.proj z₀.proj, hsymmL]
    exact Prod.ext rfl (ContinuousLinearMap.ext fun _ ↦ rfl)
  have hc := (continuousAt_extChartAt_symm (I := I_cotS2) z₀).tendsto
  rw [hself, show (extChartAt I_cotS2 z₀).symm (z₀.proj.1, p₀) =
    z₀ from hself ▸ (extChartAt I_cotS2 z₀).left_inv (mem_extChartAt_source z₀)] at hc
  have hp_eq := (cotangentFiberCLES2.symm_apply_apply p₀).symm
  rw [show cotangentFiberCLES2 p₀ = (pθ z₀, pφ z₀) from cotangentFiberCLE_eq_pθ_pφ z₀,
    cotangentFiberCLE_S2_symm_apply] at hp_eq
  exact (hc.comp (hq.prodMk_nhds
    (hp_eq ▸ (hu.smul tendsto_const_nhds).add (hv.smul tendsto_const_nhds)))).congr fun n ↦
    hsymm_fn _ _

theorem sphereSymmTensor2_zero_S2 :
    sphereSymmTensor2 (0 : C^∞⟮I_S2, uS2; ℝ⟯) 0 0 0 = 0 :=
  sphere_evalForms_eq_zero_of_basis fun _ ↦ by
    ext q; rw [sphereSymmTensor2_def, evalForms_sphereSymmTensor_basis, ContMDiffMap.coe_zero,
      Pi.zero_apply]
    exact (fun m : Fin 4 ↦ by fin_cases m <;> rfl :
      ∀ m : Fin 4, (![(0 : C^∞⟮I_S2, uS2; ℝ⟯), 0, 0, 0] m) q = 0) _

theorem isFoulingMap_S2_deg3_sharp_iff (V A₀ B₀ A₁ B₁ C₁ : C^∞⟮I_S2, uS2; ℝ⟯) (a₃ : ℝ) :
    IsFoulingMap (mechanicalHamiltonian gS2 V)
        (bundleMapOfTensor gS2 (ofVectorField (sharpOneForm gS2 (A₀ • dθ + B₀ • dφ))) +
          bundleMapOfTensor gS2 (sphereSymmTensor1 A₁ B₁ C₁) +
          bundleMapOfTensor gS2 (sphereT3 a₃)) ↔
      (∀ q : uS2, partialTheta B₀ q - partialPhi A₀ q = 0) ∧
        foulingObstruction gS2 (sphereSymmTensor1 A₁ B₁ C₁) =
          contractFirst (mextDerivₗ I_S2 0 (SmoothForm.ofFunction V)) (sphereT3 a₃) ∧
        (flatTensorOne gS2 (contractFirst (mextDerivₗ I_S2 0 (SmoothForm.ofFunction V))
          (sphereSymmTensor1 A₁ B₁ C₁))).IsClosed := by
  have hsh : sharpOneForm gS2 (A₀ • dθ + B₀ • dφ) = A₀ • dθVf + (B₀ * invSinSq) • dφVf := by
    rw [sharpOneForm_add, sharpOneForm_smul_contMDiffMap, sharpOneForm_smul_contMDiffMap,
      sharpOneForm_dθ, sharpOneForm_dφ, ← smul_assoc, smul_eq_mul]
  have hcl : (∀ q : uS2, partialPhi A₀ q -
        Real.sin q.1.1 ^ 2 * partialTheta (⇑(B₀ * invSinSq)) q -
        Real.sin (2 * q.1.1) * (B₀ * invSinSq) q = 0) ↔
      ∀ q : uS2, partialTheta B₀ q - partialPhi A₀ q = 0 := by
    rw [← isClosed_flatVectorField_S2_iff A₀ (B₀ * invSinSq), ← isClosed_dθ_dφ_iff A₀ B₀,
      ← hsh, flatVectorField_sharpOneForm]
  rw [show bundleMapOfTensor gS2 (ofVectorField (sharpOneForm gS2 (A₀ • dθ + B₀ • dφ))) +
      bundleMapOfTensor gS2 (sphereSymmTensor1 A₁ B₁ C₁) +
      bundleMapOfTensor gS2 (sphereT3 a₃) =
      bundleMapOfTensor gS2 (ofVectorField (A₀ • dθVf + (B₀ * invSinSq) • dφVf)) +
      bundleMapOfTensor gS2 (sphereSymmTensor1 A₁ B₁ C₁) +
      bundleMapOfTensor gS2 (sphereSymmTensor2 0 0 0 0) +
      bundleMapOfTensor gS2 (sphereSymmTensor3 (constSphere (3 * a₃)) 0 (a₃ • invSinSq) 0
        ((3 * a₃) • invSinSqSq)) by
      rw [hsh, sphereSymmTensor2_zero_S2, bundleMapOfTensor_zero, add_zero, ← sphereT3_def],
    isFoulingMap_S2_deg3_iff, hcl,
    foulingObstruction_sphereSymmTensor1_eq_contractFirst_sphereT3_iff,
    isClosed_flat_contractFirst_sphereSymmTensor1_iff]
  refine ⟨fun ⟨h0, _, ⟨b₃, hbA, _, _, _, _, hsys⟩, hc⟩ ↦ ?_,
    fun ⟨h0, hsys, hc⟩ ↦ ⟨h0, ⟨rfl, rfl, rfl, rfl⟩, ⟨a₃, rfl, rfl, rfl, rfl, rfl, hsys⟩, hc⟩⟩
  have hb₃ : b₃ = a₃ := by
    have h := congrArg (· ⟨(Real.pi / 2, 0), mem_U_S2_half_pi 0⟩) hbA
    simp only [constSphere_apply] at h; linarith
  subst hb₃; exact ⟨h0, hsys, hc⟩

theorem contMDiff_basic_θ : ContMDiff I_cotS2 𝓘(ℝ, ℝ) ∞ (fun α : T*U_S2 ↦ α.proj.1.1) :=
  (basicFunction θCoord).contMDiff.congr fun α ↦ by rw [basicFunction_apply, θ_coord_apply]
theorem contMDiff_basic_φ : ContMDiff I_cotS2 𝓘(ℝ, ℝ) ∞ (fun α : T*U_S2 ↦ α.proj.1.2) :=
  (basicFunction φCoord).contMDiff.congr fun α ↦ by rw [basicFunction_apply, φ_coord_apply]
theorem contMDiff_sin_θ : ContMDiff I_S2 𝓘(ℝ, ℝ) ∞ (fun q : uS2 ↦ Real.sin q.1.1) :=
  Real.contDiff_sin.contMDiff.comp (contDiff_fst.contMDiff.comp contMDiff_subtype_val)
theorem contMDiff_cos_θ : ContMDiff I_S2 𝓘(ℝ, ℝ) ∞ (fun q : uS2 ↦ Real.cos q.1.1) :=
  Real.contDiff_cos.contMDiff.comp (contDiff_fst.contMDiff.comp contMDiff_subtype_val)
theorem contMDiff_sin_φ : ContMDiff I_S2 𝓘(ℝ, ℝ) ∞ (fun q : uS2 ↦ Real.sin q.1.2) :=
  Real.contDiff_sin.contMDiff.comp (contDiff_snd.contMDiff.comp contMDiff_subtype_val)
theorem contMDiff_cos_φ : ContMDiff I_S2 𝓘(ℝ, ℝ) ∞ (fun q : uS2 ↦ Real.cos q.1.2) :=
  Real.contDiff_cos.contMDiff.comp (contDiff_snd.contMDiff.comp contMDiff_subtype_val)

theorem hasFDerivAt_sin_fst (p : ℝ × ℝ) : HasFDerivAt (fun x : ℝ × ℝ ↦ Real.sin x.1)
    (Real.cos p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
  (Real.hasDerivAt_sin p.1).comp_hasFDerivAt p (hasFDerivAt_fst (𝕜 := ℝ) (p := p))
theorem hasFDerivAt_cos_fst (p : ℝ × ℝ) : HasFDerivAt (fun x : ℝ × ℝ ↦ Real.cos x.1)
    ((-Real.sin p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
  (Real.hasDerivAt_cos p.1).comp_hasFDerivAt p (hasFDerivAt_fst (𝕜 := ℝ) (p := p))
theorem hasFDerivAt_sin_snd (p : ℝ × ℝ) : HasFDerivAt (fun x : ℝ × ℝ ↦ Real.sin x.2)
    (Real.cos p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
  (Real.hasDerivAt_sin p.2).comp_hasFDerivAt p (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
theorem hasFDerivAt_cos_snd (p : ℝ × ℝ) : HasFDerivAt (fun x : ℝ × ℝ ↦ Real.cos x.2)
    ((-Real.sin p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
  (Real.hasDerivAt_cos p.2).comp_hasFDerivAt p (hasFDerivAt_snd (𝕜 := ℝ) (p := p))

theorem hasFDerivAt_inv_sinSq_fst {p : ℝ × ℝ} (hsin : Real.sin p.1 ≠ 0) :
    HasFDerivAt (fun x : ℝ × ℝ ↦ (Real.sin x.1 ^ 2)⁻¹)
      ((-(2 * Real.cos p.1 / Real.sin p.1 ^ 3)) • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
  ((((hasDerivAt_pow 2 (Real.sin p.1)).comp p.1 (Real.hasDerivAt_sin p.1)).inv
    (pow_ne_zero 2 hsin)).comp_hasFDerivAt p (hasFDerivAt_fst (𝕜 := ℝ) (p := p))).congr_fderiv
    (ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ by simp only [smul_apply, ContinuousLinearMap.coe_fst',
      smul_eq_mul, Nat.add_one_sub_one, pow_one, Function.comp_apply]; field_simp [hsin]; ring)

theorem hasFDerivAt_cot_fst {p : ℝ × ℝ} (hsin : Real.sin p.1 ≠ 0) :
    HasFDerivAt (fun x : ℝ × ℝ ↦ Real.cos x.1 / Real.sin x.1)
      ((-(Real.sin p.1 ^ 2)⁻¹) • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
  (((Real.hasDerivAt_cos p.1).div (Real.hasDerivAt_sin p.1) hsin).comp_hasFDerivAt p
    (hasFDerivAt_fst (𝕜 := ℝ) (p := p))).congr_fderiv (ContinuousLinearMap.ext fun ⟨du, _⟩ ↦ by
      simp only [smul_apply, ContinuousLinearMap.coe_fst', smul_eq_mul]; field_simp [hsin]
      rw [show (-Real.sin p.1 ^ 2 - Real.cos p.1 ^ 2) * du =
        -(Real.sin p.1 ^ 2 + Real.cos p.1 ^ 2) * du by ring, Real.sin_sq_add_cos_sq]; ring)

private theorem hasFDerivAt_quad_S2 (s u₀ v₀ : ℝ) :
    HasFDerivAt (fun uv : ℝ × ℝ ↦ uv.1 ^ 2 + uv.2 ^ 2 / s ^ 2)
      ((2 * u₀) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (2 * v₀ / s ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ) (u₀, v₀) :=
  ((((hasFDerivAt_fst (𝕜 := ℝ) (p := (u₀, v₀))).pow 2).add
      (((hasFDerivAt_snd (𝕜 := ℝ) (p := (u₀, v₀))).pow 2).const_mul
        (s ^ 2)⁻¹)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ by simp [div_eq_mul_inv, mul_comm])).congr_fderiv
    (ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ by simp; ring)

theorem partials_of_hasFDerivAt {f : uS2 → ℝ} {F : ℝ × ℝ → ℝ}
    (hf : ∀ y : uS2, f y = F y.1) {q : uS2} {F' : (ℝ × ℝ) →L[ℝ] ℝ} (hF : HasFDerivAt F F' q.1) :
    partialTheta f q = F' (1, 0) ∧ partialPhi f q = F' (0, 1) := by
  rw [show f = F ∘ Subtype.val from funext hf, partialTheta_of_hasFDerivAt hF,
    partialPhi_of_hasFDerivAt hF]; exact ⟨rfl, rfl⟩

theorem partialTheta_zero (q : uS2) : partialTheta (⇑(0 : C^∞⟮I_S2, uS2; ℝ⟯)) q = 0 :=
  by simp only [ContMDiffMap.coe_zero]; exact partialTheta_const 0 q
theorem partialPhi_zero (q : uS2) : partialPhi (⇑(0 : C^∞⟮I_S2, uS2; ℝ⟯)) q = 0 :=
  by simp only [ContMDiffMap.coe_zero]; exact partialPhi_const 0 q
theorem partialTheta_constSphere (c : ℝ) (q : uS2) :
    partialTheta (⇑(constSphere c)) q = 0 :=
  (funext (constSphere_apply c) : (⇑(constSphere c) : uS2 → ℝ) = fun _ ↦ c) ▸
    partialTheta_const c q
private theorem partialPhi_constSphere (c : ℝ) (q : uS2) :
    partialPhi (⇑(constSphere c)) q = 0 :=
  (funext (constSphere_apply c) : (⇑(constSphere c) : uS2 → ℝ) = fun _ ↦ c) ▸
    partialPhi_const c q

theorem hasDerivAt_pθ_fst (α : T*U_S2) :
    HasDerivAt (fun t : ℝ ↦ pθ (mkVert α (SmoothForm.degreeOneEquiv dθ α.proj) t)) 1 0 := by
  simp_rw [pθ_mk_dθ]; exact (hasDerivAt_id 0).const_add (pθ α)
private theorem hasDerivAt_pφ_fst (α : T*U_S2) :
    HasDerivAt (fun t : ℝ ↦ pφ (mkVert α (SmoothForm.degreeOneEquiv dθ α.proj) t)) 0 0 := by
  simp_rw [pφ_mk_dθ]; exact hasDerivAt_const 0 (pφ α)
theorem hasDerivAt_pφ_snd (α : T*U_S2) :
    HasDerivAt (fun t : ℝ ↦ pφ (mkVert α (SmoothForm.degreeOneEquiv dφ α.proj) t)) 1 0 := by
  simp_rw [pφ_mk_dφ]; exact (hasDerivAt_id 0).const_add (pφ α)

theorem hasDerivAt_mechanicalHamiltonian_fst (V : C^∞⟮I_S2, uS2; ℝ⟯) (α : T*U_S2) :
    HasDerivAt (fun t ↦ mechanicalHamiltonian gS2 V
      (mkVert α (SmoothForm.degreeOneEquiv dθ α.proj) t)) (pθ α) 0 :=
  ((((((hasDerivAt_pθ_fst α).pow 2).add_const (pφ α ^ 2 / Real.sin α.proj.1.1 ^ 2)).const_mul
    (2⁻¹ : ℝ)).add_const (V α.proj)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by
    rw [mechanicalHamiltonian_S2_apply, pφ_mk_dθ]; rfl)).congr_deriv (by simp [mkVert_zero])

theorem hasDerivAt_mechanicalHamiltonian_snd (V : C^∞⟮I_S2, uS2; ℝ⟯) (α : T*U_S2) :
    HasDerivAt (fun t ↦ mechanicalHamiltonian gS2 V
      (mkVert α (SmoothForm.degreeOneEquiv dφ α.proj) t)) (pφ α / Real.sin α.proj.1.1 ^ 2) 0 :=
  (((((((hasDerivAt_pφ_snd α).pow 2).div_const (Real.sin α.proj.1.1 ^ 2)).const_add
    (pθ α ^ 2)).const_mul (2⁻¹ : ℝ)).add_const (V α.proj)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ by
      rw [mechanicalHamiltonian_S2_apply, pθ_mk_dφ]; rfl)).congr_deriv (by
        simp [mkVert_zero]; ring)

theorem isFirstIntegral_of_eq_trace_pow {V : C^∞⟮I_S2, uS2; ℝ⟯}
    (Ψ : BundleMapOverId I_S2 uS2) (hΨ : IsFoulingMap (mechanicalHamiltonian gS2 V) Ψ)
    (k : ℕ) {f : T*U_S2 → ℝ}
    (hf : ∀ z : T*U_S2, traceCotangentEnd (cotangentEndPow (foulingOperator Ψ) k) z = f z)
    (α : T*U_S2) :
    mvfderiv I_cotS2 f α (hamiltonianSection (mechanicalHamiltonian gS2 V) α) = 0 := by
  have heq : traceCotangentEnd (cotangentEndPow (foulingOperator Ψ) k) = f := funext hf
  simpa only [heq] using isFirstIntegral_trace_foulingOperator_pow hΨ k α

theorem poissonBracket_eq_zero_of_isFirstIntegral {V : C^∞⟮I_S2, uS2; ℝ⟯}
    {f : T*U_S2 → ℝ} (hf : ∀ α : T*U_S2,
      mvfderiv I_cotS2 f α (hamiltonianSection (mechanicalHamiltonian gS2 V) α) = 0) :
    (CotangentBundle.symplecticForm I_S2 uS2).poissonBracket
        f (mechanicalHamiltonian gS2 V) = 0 := by
  have hnd := (CotangentBundle.isSymplectic_symplecticForm (I := I_S2) (M := uS2)).isNondegenerate
  ext α; rw [hnd.poissonBracket_eq_mvfderiv, ← hamiltonianSection_apply, hf α, Pi.zero_apply]

theorem tendsto_div_add_one (c : ℝ) : Tendsto (fun n : ℕ ↦ c / (n + 1 : ℝ)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop
    (Filter.tendsto_atTop_add_const_right Filter.atTop 1 tendsto_natCast_atTop_atTop)

theorem tendsto_squeeze_div (f : ℕ → ℝ) (a k c : ℝ)
    (hc : Tendsto (fun n : ℕ ↦ c / (n + 1 : ℝ)) atTop (𝓝 0))
    (hlo : ∀ n, a ≤ f n) (hhi : ∀ n, f n ≤ a + k * (c / (n + 1 : ℝ))) : Tendsto f atTop (𝓝 a) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using tendsto_const_nhds.add ((tendsto_const_nhds (x := k)).mul hc)) hlo hhi

theorem quarter_pi_trig :
    Real.sin (Real.pi / 4) ^ 2 = 1 / 2 ∧ Real.cos (Real.pi / 4) ^ 2 = 1 / 2 ∧
      Real.sin (Real.pi / 4) * Real.cos (Real.pi / 4) = 1 / 2 ∧
      Real.cos (Real.pi / 4) / Real.sin (Real.pi / 4) = 1 := by
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  refine ⟨by rw [Real.sin_pi_div_four]; nlinarith, by rw [Real.cos_pi_div_four]; nlinarith,
    by rw [Real.sin_pi_div_four, Real.cos_pi_div_four]; nlinarith,
    by rw [Real.sin_pi_div_four, Real.cos_pi_div_four, div_self (by positivity)]⟩

theorem deg3_sharp_traces (A₀ B₀ A₁ B₁ C₁ : C^∞⟮I_S2, uS2; ℝ⟯) (a₃ : ℝ) (α : T*U_S2) :
    let s := Real.sin α.proj.1.1; let u₀ := pθ α; let v₀ := pφ α
    let m00 := A₁ α.proj + (a₃ / 2) * (3 * u₀ ^ 2 + v₀ ^ 2 / s ^ 2)
    let m01 := B₁ α.proj + (a₃ / s ^ 2) * u₀ * v₀
    let m10 := s ^ 2 * B₁ α.proj + a₃ * u₀ * v₀
    let m11 := s ^ 2 * C₁ α.proj + (a₃ / 2) * (u₀ ^ 2 + 3 * v₀ ^ 2 / s ^ 2)
    let Ψ := bundleMapOfTensor gS2 (ofVectorField (sharpOneForm gS2 (A₀ • dθ + B₀ • dφ))) +
      bundleMapOfTensor gS2 (sphereSymmTensor1 A₁ B₁ C₁) + bundleMapOfTensor gS2 (sphereT3 a₃)
    traceCotangentEnd (foulingOperator Ψ) α = 2 * (m00 + m11) ∧
      traceCotangentEnd (cotangentEndPow (foulingOperator Ψ) 2) α =
        2 * (m00 ^ 2 + 2 * m01 * m10 + m11 ^ 2) := by
  intro s u₀ v₀ m00 m01 m10 m11 Ψ
  let g₀ : ℝ × ℝ → ℝ := fun uv ↦ A₀ α.proj + (A₁ α.proj * uv.1 + B₁ α.proj * uv.2) +
    (a₃ / 2) * uv.1 * (uv.1 ^ 2 + uv.2 ^ 2 / s ^ 2)
  let g₁ : ℝ × ℝ → ℝ := fun uv ↦ B₀ α.proj + s ^ 2 * (B₁ α.proj * uv.1 + C₁ α.proj * uv.2) +
    (a₃ / 2) * uv.2 * (uv.1 ^ 2 + uv.2 ^ 2 / s ^ 2)
  have hfst := hasFDerivAt_fst (𝕜 := ℝ) (p := (u₀, v₀))
  have hsnd := hasFDerivAt_snd (𝕜 := ℝ) (p := (u₀, v₀))
  have hq := hasFDerivAt_quad_S2 s u₀ v₀
  have hpθ : ∀ p : F_S2, pθ (Ψ (mkCotS2 α.proj p)) = g₀ (p (1, 0), p (0, 1)) := fun p ↦ by
    have h := (S2_deg3_sharp_bundleMap_apply A₀ B₀ A₁ B₁ C₁ a₃ (mkCotS2 α.proj p)).2.1
    rwa [pθ_mk, pφ_mk] at h
  have hpφ : ∀ p : F_S2, pφ (Ψ (mkCotS2 α.proj p)) = g₁ (p (1, 0), p (0, 1)) := fun p ↦ by
    have h := (S2_deg3_sharp_bundleMap_apply A₀ B₀ A₁ B₁ C₁ a₃ (mkCotS2 α.proj p)).2.2
    rwa [pθ_mk, pφ_mk] at h
  have hg₀ : HasFDerivAt g₀
      (m00 • ContinuousLinearMap.fst ℝ ℝ ℝ + m01 • ContinuousLinearMap.snd ℝ ℝ ℝ) (u₀, v₀) :=
    (((hasFDerivAt_const (A₀ α.proj) (u₀, v₀)).add ((hfst.const_mul (A₁ α.proj)).add
      (hsnd.const_mul (B₁ α.proj)))).add ((hfst.const_mul (a₃ / 2)).mul hq)).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ by simp [m00, m01]; ring)
  have hg₁ : HasFDerivAt g₁
      (m10 • ContinuousLinearMap.fst ℝ ℝ ℝ + m11 • ContinuousLinearMap.snd ℝ ℝ ℝ) (u₀, v₀) :=
    (((hasFDerivAt_const (B₀ α.proj) (u₀, v₀)).add (((hfst.const_mul (B₁ α.proj)).add
      (hsnd.const_mul (C₁ α.proj))).const_mul (s ^ 2))).add
      ((hsnd.const_mul (a₃ / 2)).mul hq)).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ by simp [m10, m11]; ring)
  exact ⟨trace_foulingOperator_S2_of_hasFDerivAt Ψ α hpθ hpφ hg₀ hg₁,
    trace_foulingOperator_sq_S2_of_hasFDerivAt Ψ α hpθ hpφ hg₀ hg₁⟩

private theorem S2_vec_eq_sharpOneForm (A₀ B₀ : C^∞⟮I_S2, uS2; ℝ⟯) :
    A₀ • dθVf + B₀ • dφVf = sharpOneForm gS2 (A₀ • dθ + (B₀ * sinSq) • dφ) := by
  rw [sharpOneForm_add, sharpOneForm_smul_contMDiffMap, sharpOneForm_smul_contMDiffMap,
    sharpOneForm_dθ, sharpOneForm_dφ, ← smul_assoc, smul_eq_mul]
  congr 2; ext q
  simp only [ContMDiffMap.coe_mul, Pi.mul_apply, sinSq_apply, invSinSq_apply]
  rw [mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 (sin_ne_zero_of_mem_U_S2 q)), mul_one]

/-- Coordinate formula for `Ψ_{A₀ ∂_θ + B₀ ∂_φ} + Ψ_{T₁} + Ψ_{sphereT3 a₃}` on `T* uS2`. -/
theorem S2_deg3_vec_bundleMap_apply (A₀ B₀ A₁ B₁ C₁ : C^∞⟮I_S2, uS2; ℝ⟯) (a₃ : ℝ)
    (α : T*U_S2) :
    let Ψ := bundleMapOfTensor gS2 (ofVectorField (A₀ • dθVf + B₀ • dφVf)) +
      bundleMapOfTensor gS2 (sphereSymmTensor1 A₁ B₁ C₁) +
      bundleMapOfTensor gS2 (sphereT3 a₃)
    (Ψ α).proj = α.proj ∧
      pθ (Ψ α) = A₀ α.proj + (A₁ α.proj * pθ α + B₁ α.proj * pφ α) +
        (a₃ / 2) * pθ α * (pθ α ^ 2 + pφ α ^ 2 / Real.sin α.proj.1.1 ^ 2) ∧
      pφ (Ψ α) = Real.sin α.proj.1.1 ^ 2 * B₀ α.proj +
        Real.sin α.proj.1.1 ^ 2 * (B₁ α.proj * pθ α + C₁ α.proj * pφ α) +
        (a₃ / 2) * pφ α * (pθ α ^ 2 + pφ α ^ 2 / Real.sin α.proj.1.1 ^ 2) := by
  intro Ψ
  have hsh := S2_vec_eq_sharpOneForm A₀ B₀
  have h := S2_deg3_sharp_bundleMap_apply A₀ (B₀ * sinSq) A₁ B₁ C₁ a₃ α
  dsimp only at h; rw [← hsh] at h
  refine ⟨h.1, h.2.1, h.2.2.trans ?_⟩
  simp only [ContMDiffMap.coe_mul, Pi.mul_apply, sinSq_apply]; ring

/-- Fouling characterization for `Ψ_{A₀ ∂_θ + B₀ ∂_φ} + Ψ_{T₁} + Ψ_{sphereT3 a₃}` on `uS2`. -/
theorem isFoulingMap_S2_deg3_vec_iff (V A₀ B₀ A₁ B₁ C₁ : C^∞⟮I_S2, uS2; ℝ⟯) (a₃ : ℝ) :
    IsFoulingMap (mechanicalHamiltonian gS2 V)
        (bundleMapOfTensor gS2 (ofVectorField (A₀ • dθVf + B₀ • dφVf)) +
          bundleMapOfTensor gS2 (sphereSymmTensor1 A₁ B₁ C₁) +
          bundleMapOfTensor gS2 (sphereT3 a₃)) ↔
      (∀ q : uS2, partialPhi A₀ q - Real.sin q.1.1 ^ 2 * partialTheta B₀ q -
          Real.sin (2 * q.1.1) * B₀ q = 0) ∧
        foulingObstruction gS2 (sphereSymmTensor1 A₁ B₁ C₁) =
          contractFirst (mextDerivₗ I_S2 0 (SmoothForm.ofFunction V)) (sphereT3 a₃) ∧
        (flatTensorOne gS2 (contractFirst (mextDerivₗ I_S2 0 (SmoothForm.ofFunction V))
          (sphereSymmTensor1 A₁ B₁ C₁))).IsClosed := by
  have hsh := S2_vec_eq_sharpOneForm A₀ B₀
  have hcl : (∀ q : uS2, partialTheta (⇑(B₀ * sinSq)) q - partialPhi A₀ q = 0) ↔
      ∀ q : uS2, partialPhi A₀ q - Real.sin q.1.1 ^ 2 * partialTheta B₀ q -
        Real.sin (2 * q.1.1) * B₀ q = 0 := by
    rw [← isClosed_dθ_dφ_iff A₀ (B₀ * sinSq), ← isClosed_flatVectorField_S2_iff A₀ B₀, hsh,
      flatVectorField_sharpOneForm]
  rw [hsh, isFoulingMap_S2_deg3_sharp_iff, hcl]

/-- Trace formulas for `Ψ_{A₀ ∂_θ + B₀ ∂_φ} + Ψ_{T₁} + Ψ_{sphereT3 a₃}` on `T* uS2`. -/
theorem deg3_vec_traces (A₀ B₀ A₁ B₁ C₁ : C^∞⟮I_S2, uS2; ℝ⟯) (a₃ : ℝ) (α : T*U_S2) :
    let s := Real.sin α.proj.1.1; let u₀ := pθ α; let v₀ := pφ α
    let m00 := A₁ α.proj + (a₃ / 2) * (3 * u₀ ^ 2 + v₀ ^ 2 / s ^ 2)
    let m01 := B₁ α.proj + (a₃ / s ^ 2) * u₀ * v₀
    let m10 := s ^ 2 * B₁ α.proj + a₃ * u₀ * v₀
    let m11 := s ^ 2 * C₁ α.proj + (a₃ / 2) * (u₀ ^ 2 + 3 * v₀ ^ 2 / s ^ 2)
    let Ψ := bundleMapOfTensor gS2 (ofVectorField (A₀ • dθVf + B₀ • dφVf)) +
      bundleMapOfTensor gS2 (sphereSymmTensor1 A₁ B₁ C₁) + bundleMapOfTensor gS2 (sphereT3 a₃)
    traceCotangentEnd (foulingOperator Ψ) α = 2 * (m00 + m11) ∧
      traceCotangentEnd (cotangentEndPow (foulingOperator Ψ) 2) α =
        2 * (m00 ^ 2 + 2 * m01 * m10 + m11 ^ 2) := by
  simpa only [S2_vec_eq_sharpOneForm A₀ B₀] using deg3_sharp_traces A₀ (B₀ * sinSq) A₁ B₁ C₁ a₃ α

end TraceAndIndependenceHelpers

/-! ### Example 6.1: `V(θ, φ) = sin² θ` -/

section Example61

/-- Potential `V(θ, φ) = sin² θ` of Example 6.1. -/
def ex61Potential : C^∞⟮I_S2, uS2; ℝ⟯ := sinSq
theorem ex61Potential_def : ex61Potential = sinSq := by rfl
@[simp] theorem ex61Potential_apply (q : uS2) : ex61Potential q = Real.sin q.1.1 ^ 2 :=
  sinSq_apply q

/-- Tensor coefficient `A₁(θ, φ) = 3 a₃ sin² θ` of Example 6.1. -/
def ex61A1 (a₃ : ℝ) : C^∞⟮I_S2, uS2; ℝ⟯ := (3 * a₃) • sinSq
theorem ex61A1_def (a₃ : ℝ) : ex61A1 a₃ = (3 * a₃) • sinSq := by rfl
@[simp] theorem ex61A1_apply (a₃ : ℝ) (q : uS2) : ex61A1 a₃ q = 3 * a₃ * Real.sin q.1.1 ^ 2 := by
  rw [ex61A1_def, ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul, sinSq_apply]

/-- Tensor coefficient `C₁(θ, φ) = a₃` of Example 6.1. -/
def ex61C1 (a₃ : ℝ) : C^∞⟮I_S2, uS2; ℝ⟯ := constSphere a₃
theorem ex61C1_def (a₃ : ℝ) : ex61C1 a₃ = constSphere a₃ := by rfl
@[simp] theorem ex61C1_apply (a₃ : ℝ) (q : uS2) : ex61C1 a₃ q = a₃ := constSphere_apply a₃ q

theorem partials_ex61Potential (q : uS2) :
    partialTheta ex61Potential q = 2 * Real.sin q.1.1 * Real.cos q.1.1 ∧
      partialPhi ex61Potential q = 0 := by
  have h := partials_of_hasFDerivAt ex61Potential_apply ((hasFDerivAt_sin_fst q.1).pow 2)
  simp only [smul_apply, ContinuousLinearMap.coe_fst', smul_eq_mul, nsmul_eq_mul,
    Nat.cast_ofNat, mul_one, mul_zero] at h
  exact ⟨by rw [h.1]; simp [pow_one], h.2⟩

private theorem partials_ex61A1 (a₃ : ℝ) (q : uS2) :
    partialTheta (ex61A1 a₃) q = 6 * a₃ * Real.sin q.1.1 * Real.cos q.1.1 ∧
      partialPhi (ex61A1 a₃) q = 0 := by
  have h := partials_of_hasFDerivAt (ex61A1_apply a₃)
    (((hasFDerivAt_sin_fst q.1).pow 2).const_mul (3 * a₃))
  simp only [smul_apply, ContinuousLinearMap.coe_fst', smul_eq_mul, nsmul_eq_mul,
    Nat.cast_ofNat, mul_one, mul_zero] at h
  exact ⟨by rw [h.1]; simp [pow_one]; ring, h.2⟩

/-- Obstruction identity `R_{T₁} = i_{dV} T₃` for Example 6.1. -/
theorem foulingObstruction_ex61 (a₃ : ℝ) :
    foulingObstruction gS2 (sphereSymmTensor1 (ex61A1 a₃) 0 (ex61C1 a₃)) =
      contractFirst (mextDerivₗ I_S2 0 (SmoothForm.ofFunction ex61Potential)) (sphereT3 a₃) := by
  rw [foulingObstruction_sphereSymmTensor1_eq_contractFirst_sphereT3_iff]; intro q
  have hsin := sin_ne_zero_of_mem_U_S2 q
  obtain ⟨hVθ, hVφ⟩ := partials_ex61Potential q; obtain ⟨hAθ, hAφ⟩ := partials_ex61A1 a₃ q
  rw [partialTheta_zero, partialPhi_zero]
  simp only [ex61C1_def, hAθ, hAφ, hVθ, hVφ, partialTheta_constSphere, partialPhi_constSphere,
    ex61A1_apply, constSphere_apply, ContMDiffMap.coe_zero, Pi.zero_apply]
  refine ⟨by ring, by ring, ?_, by ring, ?_, by ring⟩ <;> field_simp [hsin] <;> ring

/-- Closedness condition `d(♭(i_{dV} T₁)) = 0` for Example 6.1. -/
theorem isClosed_flat_contractFirst_ex61 (a₃ : ℝ) :
    (flatTensorOne gS2 (contractFirst (mextDerivₗ I_S2 0 (SmoothForm.ofFunction ex61Potential))
      (sphereSymmTensor1 (ex61A1 a₃) 0 (ex61C1 a₃)))).IsClosed := by
  rw [isClosed_flat_contractFirst_sphereSymmTensor1_iff]; intro q
  have hfn1 : (fun y : uS2 ↦ (0 : C^∞⟮I_S2, uS2; ℝ⟯) y * partialTheta ex61Potential y +
      ex61C1 a₃ y * partialPhi ex61Potential y) = fun _ ↦ 0 :=
    funext fun y ↦ by simp [(partials_ex61Potential y).2]
  have hfn2 : (fun y : uS2 ↦ ex61A1 a₃ y * partialTheta ex61Potential y +
      (0 : C^∞⟮I_S2, uS2; ℝ⟯) y * partialPhi ex61Potential y) =
      fun y ↦ 6 * a₃ * Real.sin y.1.1 ^ 3 * Real.cos y.1.1 :=
    funext fun y ↦ by simp [(partials_ex61Potential y).1, (partials_ex61Potential y).2]; ring
  have hφ_g := (partials_of_hasFDerivAt (f := fun y : uS2 ↦
    6 * a₃ * Real.sin y.1.1 ^ 3 * Real.cos y.1.1) (fun _ ↦ rfl)
    ((((hasFDerivAt_sin_fst q.1).pow 3).const_mul (6 * a₃)).mul (hasFDerivAt_cos_fst q.1))).2
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', smul_eq_mul, mul_zero,
    add_zero] at hφ_g
  rw [hfn1, hfn2, partialTheta_const, hφ_g, (partials_ex61Potential q).2]; simp

/-- Canonical degree-3 bundle map `Ψ_{♯(A₀ dθ + B₀ dφ)} + Ψ_{T₁} + Ψ_{T₃}` of Example 6.1. -/
def ex61CanonMap (A₀ B₀ : C^∞⟮I_S2, uS2; ℝ⟯) (a₃ : ℝ) : BundleMapOverId I_S2 uS2 :=
  bundleMapOfTensor gS2 (ofVectorField (sharpOneForm gS2 (A₀ • dθ + B₀ • dφ))) +
    bundleMapOfTensor gS2 (sphereSymmTensor1 (ex61A1 a₃) 0 (ex61C1 a₃)) +
    bundleMapOfTensor gS2 (sphereT3 a₃)
theorem ex61CanonMap_def (A₀ B₀ : C^∞⟮I_S2, uS2; ℝ⟯) (a₃ : ℝ) : ex61CanonMap A₀ B₀ a₃ =
    bundleMapOfTensor gS2 (ofVectorField (sharpOneForm gS2 (A₀ • dθ + B₀ • dφ))) +
      bundleMapOfTensor gS2 (sphereSymmTensor1 (ex61A1 a₃) 0 (ex61C1 a₃)) +
      bundleMapOfTensor gS2 (sphereT3 a₃) := by rfl

/-- Rescaled `(1 / 3)` degree-3 bundle map of Example 6.1 (`a₁ = 0`). -/
def ex61RescaledMap (A₀ B₀ : C^∞⟮I_S2, uS2; ℝ⟯) (a₃ : ℝ) : BundleMapOverId I_S2 uS2 :=
  bundleMapOfTensor gS2 (ofVectorField (sharpOneForm gS2 (A₀ • dθ + B₀ • dφ))) +
    (3⁻¹ : ℝ) • bundleMapOfTensor gS2 (sphereSymmTensor1 (ex61A1 a₃) 0 (ex61C1 a₃)) +
    (3⁻¹ : ℝ) • bundleMapOfTensor gS2 (sphereT3 a₃)
theorem ex61RescaledMap_def (A₀ B₀ : C^∞⟮I_S2, uS2; ℝ⟯) (a₃ : ℝ) : ex61RescaledMap A₀ B₀ a₃ =
    bundleMapOfTensor gS2 (ofVectorField (sharpOneForm gS2 (A₀ • dθ + B₀ • dφ))) +
      (3⁻¹ : ℝ) • bundleMapOfTensor gS2 (sphereSymmTensor1 (ex61A1 a₃) 0 (ex61C1 a₃)) +
      (3⁻¹ : ℝ) • bundleMapOfTensor gS2 (sphereT3 a₃) := by rfl

theorem third_smul_ex61T1 (a₃ : ℝ) :
    (3⁻¹ : ℝ) • sphereSymmTensor1 (ex61A1 a₃) 0 (ex61C1 a₃) =
      sphereSymmTensor1 (ex61A1 (a₃ / 3)) 0 (ex61C1 (a₃ / 3)) :=
  sphere_ext_evalForms fun _ ↦ by
    rw [evalForms_smul, sphereSymmTensor1_def, sphereSymmTensor1_def]; ext q
    simp only [ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul, evalForms_sphereSymmTensor_basis]
    exact (fun m : Fin 3 ↦ by
      fin_cases m <;> simp [ex61A1_apply, ex61C1_apply] <;> ring :
      ∀ m : Fin 3, (3⁻¹ : ℝ) * (![ex61A1 a₃, 0, ex61C1 a₃] m) q =
        (![ex61A1 (a₃ / 3), 0, ex61C1 (a₃ / 3)] m) q) _

theorem third_smul_sphereT3 (a₃ : ℝ) : (3⁻¹ : ℝ) • sphereT3 a₃ = sphereT3 (a₃ / 3) :=
  sphere_ext_evalForms fun _ ↦ by
    rw [evalForms_smul, sphereT3_def, sphereT3_def, sphereSymmTensor3_def, sphereSymmTensor3_def]
    ext q
    simp only [ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul, evalForms_sphereSymmTensor_basis]
    exact (fun m : Fin 5 ↦ by
      fin_cases m <;> simp [constSphere_apply, invSinSq_apply, invSinSqSq_apply] <;> ring :
      ∀ m : Fin 5, (3⁻¹ : ℝ) *
        (![constSphere (3 * a₃), 0, a₃ • invSinSq, 0, (3 * a₃) • invSinSqSq] m) q =
        (![constSphere (3 * (a₃ / 3)), 0, (a₃ / 3) • invSinSq, 0,
          (3 * (a₃ / 3)) • invSinSqSq] m) q) _

theorem ex61RescaledMap_eq_ex61CanonMap_div_three (A₀ B₀ : C^∞⟮I_S2, uS2; ℝ⟯) (a₃ : ℝ) :
    ex61RescaledMap A₀ B₀ a₃ = ex61CanonMap A₀ B₀ (a₃ / 3) := by
  rw [ex61RescaledMap_def, ex61CanonMap_def, ← bundleMapOfTensor_smul, third_smul_ex61T1,
    ← bundleMapOfTensor_smul, third_smul_sphereT3]

/-- Coordinate formulas `(P_θ, P_φ)` for `ex61CanonMap A₀ B₀ a₃`. -/
theorem ex61CanonMap_coord (A₀ B₀ : C^∞⟮I_S2, uS2; ℝ⟯) (a₃ : ℝ) (α : T*U_S2) :
    (ex61CanonMap A₀ B₀ a₃ α).proj = α.proj ∧
      pθ (ex61CanonMap A₀ B₀ a₃ α) =
        A₀ α.proj + 3 * a₃ * Real.sin α.proj.1.1 ^ 2 * pθ α +
          (a₃ / 2) * pθ α * (pθ α ^ 2 + pφ α ^ 2 / Real.sin α.proj.1.1 ^ 2) ∧
      pφ (ex61CanonMap A₀ B₀ a₃ α) =
        B₀ α.proj + a₃ * Real.sin α.proj.1.1 ^ 2 * pφ α +
          (a₃ / 2) * pφ α * (pθ α ^ 2 + pφ α ^ 2 / Real.sin α.proj.1.1 ^ 2) := by
  have h := S2_deg3_sharp_bundleMap_apply A₀ B₀ (ex61A1 a₃) 0 (ex61C1 a₃) a₃ α
  dsimp only at h; rw [← ex61CanonMap_def] at h
  exact ⟨h.1, h.2.1.trans (by simp [ex61A1_apply]), h.2.2.trans (by simp [ex61C1_apply]; ring)⟩

/-- Coordinate formulas `(P_θ, P_φ)` for `ex61RescaledMap A₀ B₀ a₃`. -/
theorem ex61RescaledMap_coord (A₀ B₀ : C^∞⟮I_S2, uS2; ℝ⟯) (a₃ : ℝ) (α : T*U_S2) :
    (ex61RescaledMap A₀ B₀ a₃ α).proj = α.proj ∧
      pθ (ex61RescaledMap A₀ B₀ a₃ α) =
        A₀ α.proj + a₃ * Real.sin α.proj.1.1 ^ 2 * pθ α +
          (6⁻¹ : ℝ) * (a₃ * pθ α ^ 3 + (a₃ / Real.sin α.proj.1.1 ^ 2) * pθ α * pφ α ^ 2) ∧
      pφ (ex61RescaledMap A₀ B₀ a₃ α) =
        B₀ α.proj + (a₃ / 3) * Real.sin α.proj.1.1 ^ 2 * pφ α +
          (6⁻¹ : ℝ) * (a₃ * pθ α ^ 2 * pφ α + (a₃ / Real.sin α.proj.1.1 ^ 2) * pφ α ^ 3) := by
  rw [ex61RescaledMap_eq_ex61CanonMap_div_three]
  have h := ex61CanonMap_coord A₀ B₀ (a₃ / 3) α
  exact ⟨h.1, h.2.1.trans (by ring), h.2.2.trans (by ring)⟩

/-- Characterization of when `ex61CanonMap A₀ B₀ a₃` is a fouling map for Example 6.1. -/
theorem isFoulingMap_ex61CanonMap_iff (A₀ B₀ : C^∞⟮I_S2, uS2; ℝ⟯) (a₃ : ℝ) :
    IsFoulingMap (mechanicalHamiltonian gS2 ex61Potential) (ex61CanonMap A₀ B₀ a₃) ↔
      ∀ q : uS2, partialTheta B₀ q - partialPhi A₀ q = 0 := by
  rw [ex61CanonMap_def, isFoulingMap_S2_deg3_sharp_iff]
  exact ⟨fun ⟨h, _, _⟩ ↦ h,
    fun h ↦ ⟨h, foulingObstruction_ex61 a₃, isClosed_flat_contractFirst_ex61 a₃⟩⟩

/-- Closed-form reformulation of the fouling condition for `ex61CanonMap`. -/
theorem isFoulingMap_ex61CanonMap_iff_isClosed (A₀ B₀ : C^∞⟮I_S2, uS2; ℝ⟯) (a₃ : ℝ) :
    IsFoulingMap (mechanicalHamiltonian gS2 ex61Potential) (ex61CanonMap A₀ B₀ a₃) ↔
      (A₀ • dθ + B₀ • dφ).IsClosed :=
  (isFoulingMap_ex61CanonMap_iff A₀ B₀ a₃).trans (isClosed_dθ_dφ_iff A₀ B₀).symm

/-- Characterization of when `ex61RescaledMap A₀ B₀ a₃` is a fouling map for Example 6.1. -/
theorem isFoulingMap_ex61RescaledMap_iff (A₀ B₀ : C^∞⟮I_S2, uS2; ℝ⟯) (a₃ : ℝ) :
    IsFoulingMap (mechanicalHamiltonian gS2 ex61Potential) (ex61RescaledMap A₀ B₀ a₃) ↔
      ∀ q : uS2, partialTheta B₀ q - partialPhi A₀ q = 0 := by
  rw [ex61RescaledMap_eq_ex61CanonMap_div_three, isFoulingMap_ex61CanonMap_iff]

/-- First trace invariant `f₁ = 8 a₃ H` for `ex61CanonMap A₀ B₀ a₃`. -/
def ex61F1 (a₃ : ℝ) (α : T*U_S2) : ℝ := 8 * a₃ * mechanicalHamiltonian gS2 ex61Potential α
theorem ex61F1_def (a₃ : ℝ) :
    ex61F1 a₃ = fun α ↦ 8 * a₃ * mechanicalHamiltonian gS2 ex61Potential α := by rfl
@[simp] theorem ex61F1_apply (a₃ : ℝ) (α : T*U_S2) :
    ex61F1 a₃ α = 8 * a₃ * mechanicalHamiltonian gS2 ex61Potential α := by rfl

/-- Second trace invariant `f₂ = 20 a₃² H² - 8 a₃² p_φ²` for `ex61CanonMap` (`a₁ = 0`). -/
def ex61F2 (a₃ : ℝ) (α : T*U_S2) : ℝ :=
  20 * a₃ ^ 2 * mechanicalHamiltonian gS2 ex61Potential α ^ 2 - 8 * a₃ ^ 2 * pφ α ^ 2
theorem ex61F2_def (a₃ : ℝ) : ex61F2 a₃ = fun α ↦
    20 * a₃ ^ 2 * mechanicalHamiltonian gS2 ex61Potential α ^ 2 - 8 * a₃ ^ 2 * pφ α ^ 2 := by rfl
@[simp] theorem ex61F2_apply (a₃ : ℝ) (α : T*U_S2) : ex61F2 a₃ α =
    20 * a₃ ^ 2 * mechanicalHamiltonian gS2 ex61Potential α ^ 2 - 8 * a₃ ^ 2 * pφ α ^ 2 := by rfl

/-- First trace invariant `f₁ = (8 / 3) a₃ H` for `ex61RescaledMap A₀ B₀ a₃`. -/
def ex61RescaledF1 (a₃ : ℝ) (α : T*U_S2) : ℝ :=
  (8 / 3 : ℝ) * a₃ * mechanicalHamiltonian gS2 ex61Potential α
theorem ex61RescaledF1_def (a₃ : ℝ) : ex61RescaledF1 a₃ =
    fun α ↦ (8 / 3 : ℝ) * a₃ * mechanicalHamiltonian gS2 ex61Potential α := by rfl
@[simp] theorem ex61RescaledF1_apply (a₃ : ℝ) (α : T*U_S2) : ex61RescaledF1 a₃ α =
    (8 / 3 : ℝ) * a₃ * mechanicalHamiltonian gS2 ex61Potential α := by rfl

/-- Second trace invariant `f₂ = (20 / 9) a₃² H² - (8 / 9) a₃² p_φ²` for `ex61RescaledMap`. -/
def ex61RescaledF2 (a₃ : ℝ) (α : T*U_S2) : ℝ :=
  (20 / 9 : ℝ) * a₃ ^ 2 * mechanicalHamiltonian gS2 ex61Potential α ^ 2 -
    (8 / 9 : ℝ) * a₃ ^ 2 * pφ α ^ 2
theorem ex61RescaledF2_def (a₃ : ℝ) : ex61RescaledF2 a₃ = fun α ↦
    (20 / 9 : ℝ) * a₃ ^ 2 * mechanicalHamiltonian gS2 ex61Potential α ^ 2 -
      (8 / 9 : ℝ) * a₃ ^ 2 * pφ α ^ 2 := by rfl
@[simp] theorem ex61RescaledF2_apply (a₃ : ℝ) (α : T*U_S2) : ex61RescaledF2 a₃ α =
    (20 / 9 : ℝ) * a₃ ^ 2 * mechanicalHamiltonian gS2 ex61Potential α ^ 2 -
      (8 / 9 : ℝ) * a₃ ^ 2 * pφ α ^ 2 := by rfl

private theorem ex61RescaledF1_eq_div_three (a₃ : ℝ) : ex61RescaledF1 a₃ = ex61F1 (a₃ / 3) :=
  funext fun _ ↦ by simp only [ex61RescaledF1_apply, ex61F1_apply]; ring
private theorem ex61RescaledF2_eq_div_three (a₃ : ℝ) : ex61RescaledF2 a₃ = ex61F2 (a₃ / 3) :=
  funext fun _ ↦ by simp only [ex61RescaledF2_apply, ex61F2_apply]; ring

/-- Trace formula `\mathrm{Tr}(L_Ψ) = 8 a₃ H` for `ex61CanonMap A₀ B₀ a₃`. -/
theorem trace_foulingOperator_ex61CanonMap (A₀ B₀ : C^∞⟮I_S2, uS2; ℝ⟯) (a₃ : ℝ)
    (α : T*U_S2) :
    traceCotangentEnd (foulingOperator (ex61CanonMap A₀ B₀ a₃)) α = ex61F1 a₃ α := by
  have h := (deg3_sharp_traces A₀ B₀ (ex61A1 a₃) 0 (ex61C1 a₃) a₃ α).1
  rw [← ex61CanonMap_def] at h
  rw [h, ex61F1_apply, mechanicalHamiltonian_S2_apply, ex61Potential_apply]
  simp only [ex61A1_apply, ex61C1_apply]; ring

/-- Quadratic trace formula `\mathrm{Tr}(L_Ψ²) = 20 a₃² H² - 8 a₃² p_φ²` for
`ex61CanonMap A₀ B₀ a₃`. -/
theorem trace_foulingOperator_sq_ex61CanonMap (A₀ B₀ : C^∞⟮I_S2, uS2; ℝ⟯) (a₃ : ℝ)
    (α : T*U_S2) :
    traceCotangentEnd (cotangentEndPow (foulingOperator (ex61CanonMap A₀ B₀ a₃)) 2) α =
      ex61F2 a₃ α := by
  have h := (deg3_sharp_traces A₀ B₀ (ex61A1 a₃) 0 (ex61C1 a₃) a₃ α).2
  have hsin := sin_ne_zero_of_mem_U_S2 α.proj; rw [← ex61CanonMap_def] at h
  rw [h, ex61F2_apply, mechanicalHamiltonian_S2_apply, ex61Potential_apply]
  simp only [ex61A1_apply, ContMDiffMap.coe_zero, Pi.zero_apply, ex61C1_apply]
  field_simp [hsin]; ring

/-- Trace formula `\mathrm{Tr}(L_Ψ) = (8 / 3) a₃ H` for `ex61RescaledMap A₀ B₀ a₃`. -/
theorem trace_foulingOperator_ex61RescaledMap (A₀ B₀ : C^∞⟮I_S2, uS2; ℝ⟯) (a₃ : ℝ)
    (α : T*U_S2) :
    traceCotangentEnd (foulingOperator (ex61RescaledMap A₀ B₀ a₃)) α = ex61RescaledF1 a₃ α := by
  rw [ex61RescaledMap_eq_ex61CanonMap_div_three, ex61RescaledF1_eq_div_three]
  exact trace_foulingOperator_ex61CanonMap A₀ B₀ (a₃ / 3) α

/-- Quadratic trace formula `\mathrm{Tr}(L_Ψ²) = (20 / 9) a₃² H² - (8 / 9) a₃² p_φ²` for
`ex61RescaledMap A₀ B₀ a₃`. -/
theorem trace_foulingOperator_sq_ex61RescaledMap (A₀ B₀ : C^∞⟮I_S2, uS2; ℝ⟯) (a₃ : ℝ)
    (α : T*U_S2) :
    traceCotangentEnd (cotangentEndPow (foulingOperator (ex61RescaledMap A₀ B₀ a₃)) 2) α =
      ex61RescaledF2 a₃ α := by
  rw [ex61RescaledMap_eq_ex61CanonMap_div_three, ex61RescaledF2_eq_div_three]
  exact trace_foulingOperator_sq_ex61CanonMap A₀ B₀ (a₃ / 3) α

/-- Specialization of `trace_foulingOperator_ex61RescaledMap` to `a₃ = 1`. -/
theorem trace_foulingOperator_ex61RescaledMap_one (A₀ B₀ : C^∞⟮I_S2, uS2; ℝ⟯) (α : T*U_S2) :
    traceCotangentEnd (foulingOperator (ex61RescaledMap A₀ B₀ 1)) α =
      (8 / 3 : ℝ) * mechanicalHamiltonian gS2 ex61Potential α := by
  rw [trace_foulingOperator_ex61RescaledMap, ex61RescaledF1_apply, mul_one]

/-- Specialization of `trace_foulingOperator_sq_ex61RescaledMap` to `a₃ = 1`. -/
theorem trace_foulingOperator_sq_ex61RescaledMap_one (A₀ B₀ : C^∞⟮I_S2, uS2; ℝ⟯)
    (α : T*U_S2) :
    traceCotangentEnd (cotangentEndPow (foulingOperator (ex61RescaledMap A₀ B₀ 1)) 2) α =
      (20 / 9 : ℝ) * mechanicalHamiltonian gS2 ex61Potential α ^ 2 - (8 / 9 : ℝ) * pφ α ^ 2 := by
  rw [trace_foulingOperator_sq_ex61RescaledMap, ex61RescaledF2_apply]; ring

private theorem isFoulingMap_ex61Canon_zero (a₃ : ℝ) :
    IsFoulingMap (mechanicalHamiltonian gS2 ex61Potential) (ex61CanonMap 0 0 a₃) :=
  (isFoulingMap_ex61CanonMap_iff 0 0 a₃).mpr fun _ ↦ by
    rw [partialTheta_zero, partialPhi_zero, sub_zero]

/-- First-integral invariance `X_H(ex61F1 a₃) = 0` for Example 6.1. -/
theorem isFirstIntegral_ex61F1 (a₃ : ℝ) (α : T*U_S2) :
    mvfderiv I_cotS2 (ex61F1 a₃) α
      (hamiltonianSection (mechanicalHamiltonian gS2 ex61Potential) α) = 0 :=
  isFirstIntegral_of_eq_trace_pow _ (isFoulingMap_ex61Canon_zero a₃) 1 (fun z ↦ by
    rw [traceCotangentEnd_def, cotangentEndPow_one_apply, ← traceCotangentEnd_def]
    exact trace_foulingOperator_ex61CanonMap 0 0 a₃ z) α

/-- Poisson bracket `{ex61F1 a₃, H} = 0` for Example 6.1. -/
theorem poissonBracket_ex61F1_eq_zero (a₃ : ℝ) :
    (CotangentBundle.symplecticForm I_S2 uS2).poissonBracket
        (ex61F1 a₃) (mechanicalHamiltonian gS2 ex61Potential) = 0 :=
  poissonBracket_eq_zero_of_isFirstIntegral (isFirstIntegral_ex61F1 a₃)

/-- First-integral invariance `X_H(ex61F2 a₃) = 0` for Example 6.1. -/
theorem isFirstIntegral_ex61F2 (a₃ : ℝ) (α : T*U_S2) :
    mvfderiv I_cotS2 (ex61F2 a₃) α
        (hamiltonianSection (mechanicalHamiltonian gS2 ex61Potential) α) = 0 :=
  isFirstIntegral_of_eq_trace_pow _ (isFoulingMap_ex61Canon_zero a₃) 2
    (trace_foulingOperator_sq_ex61CanonMap 0 0 a₃) α

/-- Poisson bracket `{ex61F2 a₃, H} = 0` for Example 6.1. -/
theorem poissonBracket_ex61F2_eq_zero (a₃ : ℝ) :
    (CotangentBundle.symplecticForm I_S2 uS2).poissonBracket
        (ex61F2 a₃) (mechanicalHamiltonian gS2 ex61Potential) = 0 :=
  poissonBracket_eq_zero_of_isFirstIntegral (isFirstIntegral_ex61F2 a₃)

/-- First-integral invariance `X_H(ex61RescaledF1 a₃) = 0` for Example 6.1. -/
theorem isFirstIntegral_ex61RescaledF1 (a₃ : ℝ) (α : T*U_S2) :
    mvfderiv I_cotS2 (ex61RescaledF1 a₃) α
        (hamiltonianSection (mechanicalHamiltonian gS2 ex61Potential) α) = 0 :=
  ex61RescaledF1_eq_div_three a₃ ▸ isFirstIntegral_ex61F1 (a₃ / 3) α

/-- Poisson bracket `{ex61RescaledF1 a₃, H} = 0` for Example 6.1. -/
theorem poissonBracket_ex61RescaledF1_eq_zero (a₃ : ℝ) :
    (CotangentBundle.symplecticForm I_S2 uS2).poissonBracket
        (ex61RescaledF1 a₃) (mechanicalHamiltonian gS2 ex61Potential) = 0 :=
  ex61RescaledF1_eq_div_three a₃ ▸ poissonBracket_ex61F1_eq_zero (a₃ / 3)

/-- First-integral invariance `X_H(ex61RescaledF2 a₃) = 0` for Example 6.1. -/
theorem isFirstIntegral_ex61RescaledF2 (a₃ : ℝ) (α : T*U_S2) :
    mvfderiv I_cotS2 (ex61RescaledF2 a₃) α
        (hamiltonianSection (mechanicalHamiltonian gS2 ex61Potential) α) = 0 :=
  ex61RescaledF2_eq_div_three a₃ ▸ isFirstIntegral_ex61F2 (a₃ / 3) α

/-- Poisson bracket `{ex61RescaledF2 a₃, H} = 0` for Example 6.1. -/
theorem poissonBracket_ex61RescaledF2_eq_zero (a₃ : ℝ) :
    (CotangentBundle.symplecticForm I_S2 uS2).poissonBracket
        (ex61RescaledF2 a₃) (mechanicalHamiltonian gS2 ex61Potential) = 0 :=
  ex61RescaledF2_eq_div_three a₃ ▸ poissonBracket_ex61F2_eq_zero (a₃ / 3)

/-- Open dense functional-independence locus `{α ∈ T* uS2 | p_θ α ≠ 0 ∧ p_φ α ≠ 0}` for
Example 6.1. -/
def ex61IndepLocus : Set T*U_S2 := {α : T*U_S2 | pθ α ≠ 0 ∧ pφ α ≠ 0}

theorem isOpen_ex61IndepLocus : IsOpen ex61IndepLocus :=
  (pθ.contMDiff.continuous.isOpen_preimage _ isOpen_ne).inter
    (pφ.contMDiff.continuous.isOpen_preimage _ isOpen_ne)

theorem nonempty_ex61IndepLocus : ex61IndepLocus.Nonempty := by
  refine ⟨mkCotS2 ⟨(Real.pi / 2, 0), mem_U_S2_half_pi 0⟩
    (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ), ?_⟩
  rw [ex61IndepLocus, mem_ofPred_eq, pθ_mk, pφ_mk]; simp

theorem dense_ex61IndepLocus : Dense ex61IndepLocus := by
  intro z₀
  have htend (x : ℝ) : Tendsto (fun n : ℕ ↦ if x = 0 then 1 / (n + 1 : ℝ) else x) atTop (𝓝 x) :=
    by by_cases h : x = 0 <;> simp only [h, ↓reduceIte] <;>
      [exact tendsto_div_add_one 1; exact tendsto_const_nhds]
  refine mem_closure_of_tendsto (tendsto_mkCotS2_coords (q := fun _ ↦ z₀.proj) tendsto_const_nhds
    (htend (pθ z₀)) (htend (pφ z₀))) (Filter.Eventually.of_forall fun n ↦ ?_)
  rw [ex61IndepLocus, mem_ofPred_eq, pθ_mk, pφ_mk]
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul, mul_one, mul_zero, add_zero, zero_add]
  refine ⟨?_, ?_⟩ <;> (split_ifs with h <;> [positivity; exact h])

/-- Functional independence of `ex61F1 a₃` and `ex61F2 a₃` for `a₃ ≠ 0` on `ex61IndepLocus`. -/
theorem linearIndependent_mvfderiv_ex61Canon {a₃ : ℝ} (ha₃ : a₃ ≠ 0) {α : T*U_S2}
    (hα : α ∈ ex61IndepLocus) :
    LinearIndependent ℝ ![mvfderiv I_cotS2 (ex61F1 a₃) α, mvfderiv I_cotS2 (ex61F2 a₃) α] := by
  let H₀ := mechanicalHamiltonian gS2 ex61Potential
  have hH_md := H₀.contMDiff.mdifferentiableAt (by simp) (x := α)
  have hH1 := hasDerivAt_mechanicalHamiltonian_fst ex61Potential α
  have hH2 := hasDerivAt_mechanicalHamiltonian_snd ex61Potential α
  refine linIndep_vert_S2 (f₁ := ex61F1 a₃) (f₂ := ex61F2 a₃)
    (by rw [ex61F1_def]; exact (mdifferentiableAt_const (c := 8 * a₃)).mul hH_md)
    (by
      rw [ex61F2_def]
      exact ((mdifferentiableAt_const (c := 20 * a₃ ^ 2)).mul (hH_md.pow 2)).sub
        ((mdifferentiableAt_const (c := 8 * a₃ ^ 2)).mul
          ((pφ.contMDiff.mdifferentiableAt (by simp)).pow 2)))
    (by simpa only [ex61F1_apply] using hH1.const_mul (8 * a₃))
    (by simpa only [ex61F1_apply] using hH2.const_mul (8 * a₃))
    (a₂ := 40 * a₃ ^ 2 * H₀ α * pθ α)
    (b₂ := 40 * a₃ ^ 2 * H₀ α * (pφ α / Real.sin α.proj.1.1 ^ 2) - 16 * a₃ ^ 2 * pφ α)
    ((((hH1.pow 2).const_mul (20 * a₃ ^ 2)).sub (((hasDerivAt_pφ_fst α).pow 2).const_mul
      (8 * a₃ ^ 2))).congr_deriv (by
        simp only [Nat.add_one_sub_one, pow_one, mkVert_zero, mul_zero, sub_zero]; ring))
    ((((hH2.pow 2).const_mul (20 * a₃ ^ 2)).sub (((hasDerivAt_pφ_snd α).pow 2).const_mul
      (8 * a₃ ^ 2))).congr_deriv (by
        simp only [Nat.add_one_sub_one, pow_one, mkVert_zero, mul_one]; ring)) ?_
  rw [show (8 * a₃ * pθ α) * (40 * a₃ ^ 2 * H₀ α * (pφ α / Real.sin α.proj.1.1 ^ 2) -
        16 * a₃ ^ 2 * pφ α) -
      (40 * a₃ ^ 2 * H₀ α * pθ α) * (8 * a₃ * (pφ α / Real.sin α.proj.1.1 ^ 2)) =
      -128 * a₃ ^ 3 * pθ α * pφ α from by ring]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 ha₃)) hα.1) hα.2

/-- Functional independence of `ex61RescaledF1 a₃` and `ex61RescaledF2 a₃` for `a₃ ≠ 0` on
`ex61IndepLocus`. -/
theorem linearIndependent_mvfderiv_ex61Rescaled {a₃ : ℝ} (ha₃ : a₃ ≠ 0) {α : T*U_S2}
    (hα : α ∈ ex61IndepLocus) :
    LinearIndependent ℝ
      ![mvfderiv I_cotS2 (ex61RescaledF1 a₃) α, mvfderiv I_cotS2 (ex61RescaledF2 a₃) α] := by
  rw [ex61RescaledF1_eq_div_three, ex61RescaledF2_eq_div_three]
  exact linearIndependent_mvfderiv_ex61Canon (div_ne_zero ha₃ (by norm_num)) hα

/-! #### General `(a₁, a₃)` family of Example 6.1 (`ReebCosy.tex` v2, lines 1450–1476) -/

/-- General tensor coefficient `A₁(θ, φ) = a₁ + 3 a₃ sin² θ` of Example 6.1. -/
def ex61A1Gen (a₁ a₃ : ℝ) : C^∞⟮I_S2, uS2; ℝ⟯ := constSphere a₁ + (3 * a₃) • sinSq
theorem ex61A1Gen_def (a₁ a₃ : ℝ) :
    ex61A1Gen a₁ a₃ = constSphere a₁ + (3 * a₃) • sinSq := by rfl
@[simp] theorem ex61A1Gen_apply (a₁ a₃ : ℝ) (q : uS2) :
    ex61A1Gen a₁ a₃ q = a₁ + 3 * a₃ * Real.sin q.1.1 ^ 2 := by
  rw [ex61A1Gen_def, ContMDiffMap.coe_add, Pi.add_apply, constSphere_apply, ContMDiffMap.coe_smul,
    Pi.smul_apply, smul_eq_mul, sinSq_apply]

/-- General tensor coefficient `C₁(θ, φ) = a₁ / sin² θ + a₃` of Example 6.1. -/
def ex61C1Gen (a₁ a₃ : ℝ) : C^∞⟮I_S2, uS2; ℝ⟯ := a₁ • invSinSq + constSphere a₃
theorem ex61C1Gen_def (a₁ a₃ : ℝ) :
    ex61C1Gen a₁ a₃ = a₁ • invSinSq + constSphere a₃ := by rfl
@[simp] theorem ex61C1Gen_apply (a₁ a₃ : ℝ) (q : uS2) :
    ex61C1Gen a₁ a₃ q = a₁ / Real.sin q.1.1 ^ 2 + a₃ := by
  rw [ex61C1Gen_def, ContMDiffMap.coe_add, Pi.add_apply, ContMDiffMap.coe_smul, Pi.smul_apply,
    smul_eq_mul, invSinSq_apply, constSphere_apply, div_eq_mul_inv]

private theorem partials_ex61A1Gen (a₁ a₃ : ℝ) (q : uS2) :
    partialTheta (ex61A1Gen a₁ a₃) q = 6 * a₃ * Real.sin q.1.1 * Real.cos q.1.1 ∧
      partialPhi (ex61A1Gen a₁ a₃) q = 0 := by
  have h := partials_of_hasFDerivAt (ex61A1Gen_apply a₁ a₃)
    ((hasFDerivAt_const a₁ q.1).add (((hasFDerivAt_sin_fst q.1).pow 2).const_mul (3 * a₃)))
  simp only [smul_apply, ContinuousLinearMap.coe_fst', smul_eq_mul,
    nsmul_eq_mul, Nat.cast_ofNat, mul_one, mul_zero, zero_add] at h
  exact ⟨by rw [h.1]; simp [pow_one]; ring, h.2⟩

private theorem partials_ex61C1Gen (a₁ a₃ : ℝ) (q : uS2) :
    partialTheta (ex61C1Gen a₁ a₃) q = -2 * a₁ * Real.cos q.1.1 / Real.sin q.1.1 ^ 3 ∧
      partialPhi (ex61C1Gen a₁ a₃) q = 0 := by
  have hsin := sin_ne_zero_of_mem_U_S2 q
  have h := partials_of_hasFDerivAt (f := ⇑(ex61C1Gen a₁ a₃))
    (fun y ↦ by rw [ex61C1Gen_apply, div_eq_mul_inv]; rfl)
    (((hasFDerivAt_inv_sinSq_fst hsin).const_mul a₁).add (hasFDerivAt_const a₃ q.1))
  simp only [smul_apply, ContinuousLinearMap.coe_fst', smul_eq_mul,
    mul_one, mul_zero, add_zero] at h
  exact ⟨by rw [h.1]; ring, h.2⟩

/-- General obstruction identity `R_{T₁} = i_{dV} T₃` for Example 6.1 (`a₁, a₃ ∈ ℝ`). -/
theorem foulingObstruction_ex61Gen (a₁ a₃ : ℝ) :
    foulingObstruction gS2 (sphereSymmTensor1 (ex61A1Gen a₁ a₃) 0 (ex61C1Gen a₁ a₃)) =
      contractFirst (mextDerivₗ I_S2 0 (SmoothForm.ofFunction ex61Potential)) (sphereT3 a₃) := by
  rw [foulingObstruction_sphereSymmTensor1_eq_contractFirst_sphereT3_iff]; intro q
  have hsin := sin_ne_zero_of_mem_U_S2 q
  obtain ⟨hVθ, hVφ⟩ := partials_ex61Potential q
  obtain ⟨hAθ, hAφ⟩ := partials_ex61A1Gen a₁ a₃ q
  obtain ⟨hCθ, hCφ⟩ := partials_ex61C1Gen a₁ a₃ q
  rw [partialTheta_zero, partialPhi_zero]
  simp only [hAθ, hAφ, hCθ, hCφ, hVθ, hVφ, ex61A1Gen_apply, ex61C1Gen_apply,
    ContMDiffMap.coe_zero, Pi.zero_apply]
  refine ⟨by ring, by ring, ?_, by ring, ?_, by ring⟩ <;> field_simp [hsin] <;> ring

/-- General closedness condition `d(♭(i_{dV} T₁)) = 0` for Example 6.1 (`a₁, a₃ ∈ ℝ`). -/
theorem isClosed_flat_contractFirst_ex61Gen (a₁ a₃ : ℝ) :
    (flatTensorOne gS2 (contractFirst (mextDerivₗ I_S2 0 (SmoothForm.ofFunction ex61Potential))
      (sphereSymmTensor1 (ex61A1Gen a₁ a₃) 0 (ex61C1Gen a₁ a₃)))).IsClosed := by
  rw [isClosed_flat_contractFirst_sphereSymmTensor1_iff]; intro q
  have hfn1 : (fun y : uS2 ↦ (0 : C^∞⟮I_S2, uS2; ℝ⟯) y * partialTheta ex61Potential y +
      ex61C1Gen a₁ a₃ y * partialPhi ex61Potential y) = fun _ ↦ 0 :=
    funext fun y ↦ by simp [(partials_ex61Potential y).2]
  have hfn2 : (fun y : uS2 ↦ ex61A1Gen a₁ a₃ y * partialTheta ex61Potential y +
      (0 : C^∞⟮I_S2, uS2; ℝ⟯) y * partialPhi ex61Potential y) =
      fun y ↦ (a₁ + 3 * a₃ * Real.sin y.1.1 ^ 2) * (2 * Real.sin y.1.1 * Real.cos y.1.1) :=
    funext fun y ↦ by simp [(partials_ex61Potential y).1, (partials_ex61Potential y).2]
  have hφ_g := (partials_of_hasFDerivAt (f := fun y : uS2 ↦
      (a₁ + 3 * a₃ * Real.sin y.1.1 ^ 2) * (2 * Real.sin y.1.1 * Real.cos y.1.1)) (fun _ ↦ rfl)
    (((hasFDerivAt_const a₁ q.1).add (((hasFDerivAt_sin_fst q.1).pow 2).const_mul (3 * a₃))).mul
      (((hasFDerivAt_sin_fst q.1).const_mul 2).mul (hasFDerivAt_cos_fst q.1)))).2
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', smul_eq_mul,
    mul_zero, add_zero, zero_add] at hφ_g
  rw [hfn1, hfn2, partialTheta_const, hφ_g, (partials_ex61Potential q).2]; simp

/-- General degree-3 bundle map `Ψ_{A₀ ∂_θ + B₀ ∂_φ} + Ψ_{T₁} + Ψ_{T₃}` of Example 6.1
(vector-field `T₀` with `P_φ = sin² θ B₀ + ...`, satisfying the Eq. (6.7) fouling condition
at `ReebCosy.tex` v2, line 1466). -/
def ex61Map (A₀ B₀ : C^∞⟮I_S2, uS2; ℝ⟯) (a₁ a₃ : ℝ) : BundleMapOverId I_S2 uS2 :=
  bundleMapOfTensor gS2 (ofVectorField (A₀ • dθVf + B₀ • dφVf)) +
    bundleMapOfTensor gS2 (sphereSymmTensor1 (ex61A1Gen a₁ a₃) 0 (ex61C1Gen a₁ a₃)) +
    bundleMapOfTensor gS2 (sphereT3 a₃)
theorem ex61Map_def (A₀ B₀ : C^∞⟮I_S2, uS2; ℝ⟯) (a₁ a₃ : ℝ) : ex61Map A₀ B₀ a₁ a₃ =
    bundleMapOfTensor gS2 (ofVectorField (A₀ • dθVf + B₀ • dφVf)) +
      bundleMapOfTensor gS2 (sphereSymmTensor1 (ex61A1Gen a₁ a₃) 0 (ex61C1Gen a₁ a₃)) +
      bundleMapOfTensor gS2 (sphereT3 a₃) := by rfl

/-- General degree-3 bundle map `Ψ_{♯(A₀ dθ + B₀ dφ)} + Ψ_{T₁} + Ψ_{T₃}` of Example 6.1
(matching the literal printed coordinate formulas `P_θ = A₀ + ...`, `P_φ = B₀ + ...` at
`ReebCosy.tex` v2, lines 1462–1463). -/
def ex61SharpMap (A₀ B₀ : C^∞⟮I_S2, uS2; ℝ⟯) (a₁ a₃ : ℝ) : BundleMapOverId I_S2 uS2 :=
  bundleMapOfTensor gS2 (ofVectorField (sharpOneForm gS2 (A₀ • dθ + B₀ • dφ))) +
    bundleMapOfTensor gS2 (sphereSymmTensor1 (ex61A1Gen a₁ a₃) 0 (ex61C1Gen a₁ a₃)) +
    bundleMapOfTensor gS2 (sphereT3 a₃)
theorem ex61SharpMap_def (A₀ B₀ : C^∞⟮I_S2, uS2; ℝ⟯) (a₁ a₃ : ℝ) : ex61SharpMap A₀ B₀ a₁ a₃ =
    bundleMapOfTensor gS2 (ofVectorField (sharpOneForm gS2 (A₀ • dθ + B₀ • dφ))) +
      bundleMapOfTensor gS2 (sphereSymmTensor1 (ex61A1Gen a₁ a₃) 0 (ex61C1Gen a₁ a₃)) +
      bundleMapOfTensor gS2 (sphereT3 a₃) := by rfl

/-- Coordinate formulas `(P_θ, P_φ)` for `ex61Map A₀ B₀ a₁ a₃`. -/
theorem ex61Map_coord (A₀ B₀ : C^∞⟮I_S2, uS2; ℝ⟯) (a₁ a₃ : ℝ) (α : T*U_S2) :
    (ex61Map A₀ B₀ a₁ a₃ α).proj = α.proj ∧
      pθ (ex61Map A₀ B₀ a₁ a₃ α) =
        A₀ α.proj + (a₁ + 3 * a₃ * Real.sin α.proj.1.1 ^ 2) * pθ α +
          (a₃ / 2) * pθ α * (pθ α ^ 2 + pφ α ^ 2 / Real.sin α.proj.1.1 ^ 2) ∧
      pφ (ex61Map A₀ B₀ a₁ a₃ α) =
        Real.sin α.proj.1.1 ^ 2 * B₀ α.proj + (a₁ + a₃ * Real.sin α.proj.1.1 ^ 2) * pφ α +
          (a₃ / 2) * pφ α * (pθ α ^ 2 + pφ α ^ 2 / Real.sin α.proj.1.1 ^ 2) := by
  have h := S2_deg3_vec_bundleMap_apply A₀ B₀ (ex61A1Gen a₁ a₃) 0 (ex61C1Gen a₁ a₃) a₃ α
  have hsin := sin_ne_zero_of_mem_U_S2 α.proj; dsimp only at h; rw [← ex61Map_def] at h
  refine ⟨h.1, h.2.1.trans (by simp [ex61A1Gen_apply]), h.2.2.trans ?_⟩
  simp only [ContMDiffMap.coe_zero, Pi.zero_apply, ex61C1Gen_apply]
  field_simp [hsin]; ring

/-- Coordinate formulas `(P_θ, P_φ)` for `ex61SharpMap A₀ B₀ a₁ a₃`. -/
theorem ex61SharpMap_coord (A₀ B₀ : C^∞⟮I_S2, uS2; ℝ⟯) (a₁ a₃ : ℝ) (α : T*U_S2) :
    (ex61SharpMap A₀ B₀ a₁ a₃ α).proj = α.proj ∧
      pθ (ex61SharpMap A₀ B₀ a₁ a₃ α) =
        A₀ α.proj + (a₁ + 3 * a₃ * Real.sin α.proj.1.1 ^ 2) * pθ α +
          (a₃ / 2) * pθ α * (pθ α ^ 2 + pφ α ^ 2 / Real.sin α.proj.1.1 ^ 2) ∧
      pφ (ex61SharpMap A₀ B₀ a₁ a₃ α) =
        B₀ α.proj + (a₁ + a₃ * Real.sin α.proj.1.1 ^ 2) * pφ α +
          (a₃ / 2) * pφ α * (pθ α ^ 2 + pφ α ^ 2 / Real.sin α.proj.1.1 ^ 2) := by
  have h := S2_deg3_sharp_bundleMap_apply A₀ B₀ (ex61A1Gen a₁ a₃) 0 (ex61C1Gen a₁ a₃) a₃ α
  have hsin := sin_ne_zero_of_mem_U_S2 α.proj; dsimp only at h; rw [← ex61SharpMap_def] at h
  refine ⟨h.1, h.2.1.trans (by simp [ex61A1Gen_apply]), h.2.2.trans ?_⟩
  simp only [ContMDiffMap.coe_zero, Pi.zero_apply, ex61C1Gen_apply]
  field_simp [hsin]; ring

/-- Fouling characterization for `ex61Map A₀ B₀ a₁ a₃` (`ReebCosy.tex` v2, line 1466). -/
theorem isFoulingMap_ex61Map_iff (A₀ B₀ : C^∞⟮I_S2, uS2; ℝ⟯) (a₁ a₃ : ℝ) :
    IsFoulingMap (mechanicalHamiltonian gS2 ex61Potential) (ex61Map A₀ B₀ a₁ a₃) ↔
      ∀ q : uS2, partialPhi A₀ q - Real.sin q.1.1 ^ 2 * partialTheta B₀ q -
        Real.sin (2 * q.1.1) * B₀ q = 0 := by
  rw [ex61Map_def, isFoulingMap_S2_deg3_vec_iff]
  exact ⟨fun ⟨h, _, _⟩ ↦ h,
    fun h ↦ ⟨h, foulingObstruction_ex61Gen a₁ a₃, isClosed_flat_contractFirst_ex61Gen a₁ a₃⟩⟩

/-- Fouling characterization for `ex61SharpMap A₀ B₀ a₁ a₃`. -/
theorem isFoulingMap_ex61SharpMap_iff (A₀ B₀ : C^∞⟮I_S2, uS2; ℝ⟯) (a₁ a₃ : ℝ) :
    IsFoulingMap (mechanicalHamiltonian gS2 ex61Potential) (ex61SharpMap A₀ B₀ a₁ a₃) ↔
      ∀ q : uS2, partialTheta B₀ q - partialPhi A₀ q = 0 := by
  rw [ex61SharpMap_def, isFoulingMap_S2_deg3_sharp_iff]
  exact ⟨fun ⟨h, _, _⟩ ↦ h,
    fun h ↦ ⟨h, foulingObstruction_ex61Gen a₁ a₃, isClosed_flat_contractFirst_ex61Gen a₁ a₃⟩⟩

/-- General linear trace invariant `f₁ = 4 (a₁ + 2 a₃ H)` for Example 6.1
(`ReebCosy.tex` v2, line 1470). -/
def ex61GenF1 (a₁ a₃ : ℝ) (α : T*U_S2) : ℝ :=
  4 * (a₁ + 2 * a₃ * mechanicalHamiltonian gS2 ex61Potential α)
theorem ex61GenF1_def (a₁ a₃ : ℝ) : ex61GenF1 a₁ a₃ =
    fun α ↦ 4 * (a₁ + 2 * a₃ * mechanicalHamiltonian gS2 ex61Potential α) := by rfl
@[simp] theorem ex61GenF1_apply (a₁ a₃ : ℝ) (α : T*U_S2) : ex61GenF1 a₁ a₃ α =
    4 * (a₁ + 2 * a₃ * mechanicalHamiltonian gS2 ex61Potential α) := by rfl

/-- General quadratic trace invariant `f₂ = (1/4) f₁² + 4 a₃² (H² - 2 p_φ²)` for Example 6.1
(`ReebCosy.tex` v2, line 1474). -/
def ex61GenF2 (a₁ a₃ : ℝ) (α : T*U_S2) : ℝ :=
  4⁻¹ * ex61GenF1 a₁ a₃ α ^ 2 +
    4 * a₃ ^ 2 * (mechanicalHamiltonian gS2 ex61Potential α ^ 2 - 2 * pφ α ^ 2)
theorem ex61GenF2_def (a₁ a₃ : ℝ) : ex61GenF2 a₁ a₃ = fun α ↦
    4⁻¹ * ex61GenF1 a₁ a₃ α ^ 2 +
      4 * a₃ ^ 2 * (mechanicalHamiltonian gS2 ex61Potential α ^ 2 - 2 * pφ α ^ 2) := by rfl
@[simp] theorem ex61GenF2_apply (a₁ a₃ : ℝ) (α : T*U_S2) : ex61GenF2 a₁ a₃ α =
    4⁻¹ * ex61GenF1 a₁ a₃ α ^ 2 +
      4 * a₃ ^ 2 * (mechanicalHamiltonian gS2 ex61Potential α ^ 2 - 2 * pφ α ^ 2) := by rfl

/-- Trace formula `\mathrm{Tr}(L_Ψ) = 4 (a₁ + 2 a₃ H)` for `ex61SharpMap A₀ B₀ a₁ a₃`. -/
theorem trace_foulingOperator_ex61SharpMap (A₀ B₀ : C^∞⟮I_S2, uS2; ℝ⟯) (a₁ a₃ : ℝ)
    (α : T*U_S2) :
    traceCotangentEnd (foulingOperator (ex61SharpMap A₀ B₀ a₁ a₃)) α = ex61GenF1 a₁ a₃ α := by
  have h := (deg3_sharp_traces A₀ B₀ (ex61A1Gen a₁ a₃) 0 (ex61C1Gen a₁ a₃) a₃ α).1
  have hsin := sin_ne_zero_of_mem_U_S2 α.proj; rw [← ex61SharpMap_def] at h
  rw [h, ex61GenF1_apply, mechanicalHamiltonian_S2_apply, ex61Potential_apply]
  simp only [ex61A1Gen_apply, ex61C1Gen_apply]; field_simp [hsin]; ring

/-- Quadratic trace formula `\mathrm{Tr}(L_Ψ²) = (1/4) f₁² + 4 a₃² (H² - 2 p_φ²)` for
`ex61SharpMap A₀ B₀ a₁ a₃`. -/
theorem trace_foulingOperator_sq_ex61SharpMap (A₀ B₀ : C^∞⟮I_S2, uS2; ℝ⟯) (a₁ a₃ : ℝ)
    (α : T*U_S2) :
    traceCotangentEnd (cotangentEndPow (foulingOperator (ex61SharpMap A₀ B₀ a₁ a₃)) 2) α =
      ex61GenF2 a₁ a₃ α := by
  have h := (deg3_sharp_traces A₀ B₀ (ex61A1Gen a₁ a₃) 0 (ex61C1Gen a₁ a₃) a₃ α).2
  have hsin := sin_ne_zero_of_mem_U_S2 α.proj; rw [← ex61SharpMap_def] at h
  rw [h, ex61GenF2_apply, ex61GenF1_apply, mechanicalHamiltonian_S2_apply, ex61Potential_apply]
  simp only [ex61A1Gen_apply, ContMDiffMap.coe_zero, Pi.zero_apply, ex61C1Gen_apply]
  field_simp [hsin]; ring

/-- Trace formula `\mathrm{Tr}(L_Ψ) = 4 (a₁ + 2 a₃ H)` for `ex61Map A₀ B₀ a₁ a₃`. -/
theorem trace_foulingOperator_ex61Map (A₀ B₀ : C^∞⟮I_S2, uS2; ℝ⟯) (a₁ a₃ : ℝ)
    (α : T*U_S2) :
    traceCotangentEnd (foulingOperator (ex61Map A₀ B₀ a₁ a₃)) α = ex61GenF1 a₁ a₃ α := by
  have h := (deg3_vec_traces A₀ B₀ (ex61A1Gen a₁ a₃) 0 (ex61C1Gen a₁ a₃) a₃ α).1
  have hsin := sin_ne_zero_of_mem_U_S2 α.proj; rw [← ex61Map_def] at h
  rw [h, ex61GenF1_apply, mechanicalHamiltonian_S2_apply, ex61Potential_apply]
  simp only [ex61A1Gen_apply, ex61C1Gen_apply]; field_simp [hsin]; ring

/-- Quadratic trace formula `\mathrm{Tr}(L_Ψ²) = (1/4) f₁² + 4 a₃² (H² - 2 p_φ²)` for
`ex61Map A₀ B₀ a₁ a₃`. -/
theorem trace_foulingOperator_sq_ex61Map (A₀ B₀ : C^∞⟮I_S2, uS2; ℝ⟯) (a₁ a₃ : ℝ)
    (α : T*U_S2) :
    traceCotangentEnd (cotangentEndPow (foulingOperator (ex61Map A₀ B₀ a₁ a₃)) 2) α =
      ex61GenF2 a₁ a₃ α := by
  have h := (deg3_vec_traces A₀ B₀ (ex61A1Gen a₁ a₃) 0 (ex61C1Gen a₁ a₃) a₃ α).2
  have hsin := sin_ne_zero_of_mem_U_S2 α.proj; rw [← ex61Map_def] at h
  rw [h, ex61GenF2_apply, ex61GenF1_apply, mechanicalHamiltonian_S2_apply, ex61Potential_apply]
  simp only [ex61A1Gen_apply, ContMDiffMap.coe_zero, Pi.zero_apply, ex61C1Gen_apply]
  field_simp [hsin]; ring

private theorem isFoulingMap_ex61Gen_zero (a₁ a₃ : ℝ) :
    IsFoulingMap (mechanicalHamiltonian gS2 ex61Potential) (ex61Map 0 0 a₁ a₃) :=
  (isFoulingMap_ex61Map_iff 0 0 a₁ a₃).mpr fun q ↦ by
    rw [partialPhi_zero, partialTheta_zero]
    simp only [ContMDiffMap.coe_zero, Pi.zero_apply]; ring

/-- First-integral invariance `X_H(ex61GenF1 a₁ a₃) = 0` for Example 6.1. -/
theorem isFirstIntegral_ex61GenF1 (a₁ a₃ : ℝ) (α : T*U_S2) :
    mvfderiv I_cotS2 (ex61GenF1 a₁ a₃) α
      (hamiltonianSection (mechanicalHamiltonian gS2 ex61Potential) α) = 0 :=
  isFirstIntegral_of_eq_trace_pow _ (isFoulingMap_ex61Gen_zero a₁ a₃) 1 (fun z ↦ by
    rw [traceCotangentEnd_def, cotangentEndPow_one_apply, ← traceCotangentEnd_def]
    exact trace_foulingOperator_ex61Map 0 0 a₁ a₃ z) α

/-- Poisson bracket `{ex61GenF1 a₁ a₃, H} = 0` for Example 6.1. -/
theorem poissonBracket_ex61GenF1_eq_zero (a₁ a₃ : ℝ) :
    (CotangentBundle.symplecticForm I_S2 uS2).poissonBracket
        (ex61GenF1 a₁ a₃) (mechanicalHamiltonian gS2 ex61Potential) = 0 :=
  poissonBracket_eq_zero_of_isFirstIntegral (isFirstIntegral_ex61GenF1 a₁ a₃)

/-- First-integral invariance `X_H(ex61GenF2 a₁ a₃) = 0` for Example 6.1. -/
theorem isFirstIntegral_ex61GenF2 (a₁ a₃ : ℝ) (α : T*U_S2) :
    mvfderiv I_cotS2 (ex61GenF2 a₁ a₃) α
      (hamiltonianSection (mechanicalHamiltonian gS2 ex61Potential) α) = 0 :=
  isFirstIntegral_of_eq_trace_pow _ (isFoulingMap_ex61Gen_zero a₁ a₃) 2
    (trace_foulingOperator_sq_ex61Map 0 0 a₁ a₃) α

/-- Poisson bracket `{ex61GenF2 a₁ a₃, H} = 0` for Example 6.1. -/
theorem poissonBracket_ex61GenF2_eq_zero (a₁ a₃ : ℝ) :
    (CotangentBundle.symplecticForm I_S2 uS2).poissonBracket
        (ex61GenF2 a₁ a₃) (mechanicalHamiltonian gS2 ex61Potential) = 0 :=
  poissonBracket_eq_zero_of_isFirstIntegral (isFirstIntegral_ex61GenF2 a₁ a₃)

/-- Functional independence of `ex61GenF1 a₁ a₃` and `ex61GenF2 a₁ a₃` for `a₃ ≠ 0` on
`ex61IndepLocus` (`ReebCosy.tex` v2, line 1476). -/
theorem linearIndependent_mvfderiv_ex61Gen (a₁ : ℝ) {a₃ : ℝ} (ha₃ : a₃ ≠ 0) {α : T*U_S2}
    (hα : α ∈ ex61IndepLocus) :
    LinearIndependent ℝ
      ![mvfderiv I_cotS2 (ex61GenF1 a₁ a₃) α, mvfderiv I_cotS2 (ex61GenF2 a₁ a₃) α] := by
  let H₀ := mechanicalHamiltonian gS2 ex61Potential
  have hH_md := H₀.contMDiff.mdifferentiableAt (by simp) (x := α)
  have hH1 := hasDerivAt_mechanicalHamiltonian_fst ex61Potential α
  have hH2 := hasDerivAt_mechanicalHamiltonian_snd ex61Potential α
  have hF1_md : MDifferentiableAt I_cotS2 𝓘(ℝ, ℝ) (ex61GenF1 a₁ a₃) α := by
    rw [ex61GenF1_def]
    exact (mdifferentiableAt_const (c := (4 : ℝ))).mul
      ((mdifferentiableAt_const (c := a₁)).add ((mdifferentiableAt_const (c := 2 * a₃)).mul hH_md))
  have hF2_md : MDifferentiableAt I_cotS2 𝓘(ℝ, ℝ) (ex61GenF2 a₁ a₃) α := by
    rw [ex61GenF2_def]
    exact ((mdifferentiableAt_const (c := (4⁻¹ : ℝ))).mul (hF1_md.pow 2)).add
      ((mdifferentiableAt_const (c := 4 * a₃ ^ 2)).mul
        ((hH_md.pow 2).sub ((mdifferentiableAt_const (c := (2 : ℝ))).mul
          ((pφ.contMDiff.mdifferentiableAt (by simp)).pow 2))))
  have hF1_1 : HasDerivAt
      (fun t ↦ ex61GenF1 a₁ a₃ (mkVert α (SmoothForm.degreeOneEquiv dθ α.proj) t))
      (8 * a₃ * pθ α) 0 :=
    ((((hH1.const_mul (2 * a₃)).const_add a₁).const_mul 4).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ (ex61GenF1_apply a₁ a₃ _).symm)).congr_deriv (by ring)
  have hF1_2 : HasDerivAt
      (fun t ↦ ex61GenF1 a₁ a₃ (mkVert α (SmoothForm.degreeOneEquiv dφ α.proj) t))
      (8 * a₃ * (pφ α / Real.sin α.proj.1.1 ^ 2)) 0 :=
    ((((hH2.const_mul (2 * a₃)).const_add a₁).const_mul 4).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ (ex61GenF1_apply a₁ a₃ _).symm)).congr_deriv (by ring)
  have hF2_1 : HasDerivAt
      (fun t ↦ ex61GenF2 a₁ a₃ (mkVert α (SmoothForm.degreeOneEquiv dθ α.proj) t))
      (4 * a₃ * ex61GenF1 a₁ a₃ α * pθ α + 8 * a₃ ^ 2 * H₀ α * pθ α) 0 :=
    ((((hF1_1.pow 2).const_mul (4⁻¹ : ℝ)).add
      (((hH1.pow 2).sub (((hasDerivAt_pφ_fst α).pow 2).const_mul 2)).const_mul
        (4 * a₃ ^ 2))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ (ex61GenF2_apply a₁ a₃ _).symm)).congr_deriv (by
        simp only [Nat.add_one_sub_one, pow_one, mkVert_zero, mul_zero, sub_zero]; ring)
  have hF2_2 : HasDerivAt
      (fun t ↦ ex61GenF2 a₁ a₃ (mkVert α (SmoothForm.degreeOneEquiv dφ α.proj) t))
      (4 * a₃ * ex61GenF1 a₁ a₃ α * (pφ α / Real.sin α.proj.1.1 ^ 2) +
        8 * a₃ ^ 2 * H₀ α * (pφ α / Real.sin α.proj.1.1 ^ 2) - 16 * a₃ ^ 2 * pφ α) 0 :=
    ((((hF1_2.pow 2).const_mul (4⁻¹ : ℝ)).add
      (((hH2.pow 2).sub (((hasDerivAt_pφ_snd α).pow 2).const_mul 2)).const_mul
        (4 * a₃ ^ 2))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ (ex61GenF2_apply a₁ a₃ _).symm)).congr_deriv (by
        simp only [Nat.add_one_sub_one, pow_one, mkVert_zero, mul_one]; ring)
  refine linIndep_vert_S2 hF1_md hF2_md hF1_1 hF1_2 hF2_1 hF2_2 ?_
  rw [show (8 * a₃ * pθ α) * (4 * a₃ * ex61GenF1 a₁ a₃ α * (pφ α / Real.sin α.proj.1.1 ^ 2) +
          8 * a₃ ^ 2 * H₀ α * (pφ α / Real.sin α.proj.1.1 ^ 2) - 16 * a₃ ^ 2 * pφ α) -
      (4 * a₃ * ex61GenF1 a₁ a₃ α * pθ α + 8 * a₃ ^ 2 * H₀ α * pθ α) *
        (8 * a₃ * (pφ α / Real.sin α.proj.1.1 ^ 2)) =
      -128 * a₃ ^ 3 * pθ α * pφ α from by ring]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 ha₃)) hα.1) hα.2

end Example61

end Papers.arxiv_2607_17407
