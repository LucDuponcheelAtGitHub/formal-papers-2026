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

public import Papers.arxiv_2607_17407.TwoSphereGlobalSystems

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Global Two-Sphere Examples 6.1 and 6.2 Across `T* S²`

This module lifts Section 6 Examples 6.1 and 6.2 (`ReebCosy.tex`, lines 1436–1524,
`arXiv:2607.17407v2`) globally to `(S², gS2Global)` and `T* S²` (including the north and south
poles):

1. **Cotangent trace transport across `ιS2` and vertical independence**:
   `dense_proj_mem_range_ι_S2`, `dιDualEquiv`, `bundleMapOfTensor_dιDualEquiv`,
   `trace_foulingOperator_pow_eq_of_dιDualEquiv`, `mechanicalHamiltonian_dιDualEquiv`,
   `linearFunction_dιDualEquiv`, `globalIndepLocus` (`IsOpen`, `Dense`, `Nonempty`), and
   `linearIndependent_mvfderiv_global_f1_f2`.
2. **Global Example 6.1 (`V = x₀² + x₁²`)**: Killing vector field `globalJ3`, smooth tensor
   `globalEx61T1`, polynomial fouling map `globalEx61Map`, trace invariants `globalEx61F1` and
   `globalEx61F2`, Poisson bracket / first-integral theorems, and functional independence on
   `globalEx61IndepLocus`.
3. **Global Example 6.2 (`V = x₁² + x₂²`)**: Killing vector field `globalJ1`, smooth tensor
   `globalEx62T1`, polynomial fouling map `globalEx62Map`, trace invariants `globalEx62F1` and
   `globalEx62F2`, Poisson bracket / first-integral theorems, and functional independence on
   `globalEx62IndepLocus`.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_17407

open Bundle Filter Function Metric Set Manifold TauCeti VectorField
open SmoothForm (degreeOneEquiv evalVectorField evalVectorField_apply)
open ContravariantTensor (ext_evalForms isSymmetric_iff isSymmetric_of_le_one)
open Geometry.Sphere
open scoped ContDiff Manifold Topology

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "F2G" => E2 →L[ℝ] ℝ
local notation "I_S2" => 𝓘(ℝ, ℝ × ℝ)
local notation "F_S2" => (ℝ × ℝ) →L[ℝ] ℝ
local notation "𝔛S2G" => Cₛ^∞⟮𝓡 2; E2, (TangentSpace (𝓡 2) : S2 → Type _)⟯
local notation "Ω¹S2G" => SmoothForm (𝓡 2) S2 ℝ 1
local notation "𝒯S2G" => ContravariantTensor (𝓡 2) S2
local notation "T*S2" => CotangentBundle (𝓡 2) S2
local notation "T*U_S2" => CotangentBundle I_S2 uS2
local notation "I_cotS2G" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, E2 →L[ℝ] ℝ)

local instance instFactFinrankEuclideanSpaceThreeGlobalExamples :
    Fact (Module.finrank ℝ E3 = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

private theorem dualMetric_basis_bool (q : uS2) (x y : Bool) :
    dualMetric gS2 q (degreeOneEquiv (sphereBasisForm x) q)
      (degreeOneEquiv (sphereBasisForm y) q) =
    if x = y then (if x then (Real.sin q.1.1 ^ 2)⁻¹ else 1) else 0 := by
  cases x <;> cases y <;>
    simp [dualMetric_S2_apply]

/-! ### Dense cotangent pullback, trace transport, and vertical independence locus -/

section GlobalTraceAndIndependence

/-- Points of `T* S²` projecting to `Set.range ιS2` are dense in `T* S²`. -/
theorem dense_proj_mem_range_ι_S2 : Dense {α : T*S2 | α.proj ∈ Set.range ιS2} := by
  intro α₀
  rw [mem_closure_iff_nhds]; intro U hU
  let e := trivializationAt F2G (fun y : S2 ↦ TangentSpace (𝓡 2) y →L[ℝ] ℝ) α₀.proj
  have hα₀_base : α₀.proj ∈ e.baseSet :=
    mem_baseSet_trivializationAt F2G (fun y : S2 ↦ TangentSpace (𝓡 2) y →L[ℝ] ℝ) α₀.proj
  let s : S2 → T*S2 := fun y ↦ TotalSpace.mk' F2G
    (E := fun z : S2 ↦ TangentSpace (𝓡 2) z →L[ℝ] ℝ) y (e.symm y (e α₀).2)
  have hcont : ContinuousAt s α₀.proj := by
    have h1 : ContinuousAt (fun p : S2 × F2G ↦ TotalSpace.mk' F2G
        (E := fun z : S2 ↦ TangentSpace (𝓡 2) z →L[ℝ] ℝ) p.1 (e.symm p.1 p.2))
        (α₀.proj, (e α₀).2) :=
      e.continuousOn_symm.continuousAt
        ((e.open_baseSet.prod isOpen_univ).mem_nhds ⟨hα₀_base, trivial⟩)
    have h2 : ContinuousAt (fun y : S2 ↦ (y, (e α₀).2)) α₀.proj :=
      (continuous_id.prodMk continuous_const).continuousAt
    exact h1.comp_of_eq h2 rfl
  have heq : s α₀.proj = α₀ := by
    dsimp only [s]
    rw [e.symm_proj_apply α₀ hα₀_base]
  have hpre : {y : S2 | s y ∈ U} ∩ e.baseSet ∈ nhds α₀.proj :=
    inter_mem (hcont.preimage_mem_nhds (by simpa [heq] using hU))
      (e.open_baseSet.mem_nhds hα₀_base)
  obtain ⟨y, hy_int, hy_range⟩ := dense_range_ι_S2.inter_open_nonempty
    (interior ({y : S2 | s y ∈ U} ∩ e.baseSet)) isOpen_interior
    ⟨α₀.proj, mem_interior_iff_mem_nhds.mpr hpre⟩
  refine ⟨s y, (interior_subset hy_int).1, ?_⟩
  simpa [s] using hy_range

/-- Dual differential equivalence `T*_{ιS2 q} S² ≃L[ℝ] T*_q uS2` induced by `ιS2`. -/
def dιDualEquiv (q : uS2) :
    (TangentSpace (𝓡 2) (ιS2 q) →L[ℝ] ℝ) ≃L[ℝ] (TangentSpace I_S2 q →L[ℝ] ℝ) where
  toFun η := η.comp (dιEquiv q).toContinuousLinearMap
  invFun ξ := ξ.comp (dιEquiv q).symm.toContinuousLinearMap
  left_inv η := ContinuousLinearMap.ext fun w ↦ by simp
  right_inv ξ := ContinuousLinearMap.ext fun v ↦ by simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun :=
    (ContinuousLinearMap.precomp ℝ (dιEquiv q).toContinuousLinearMap).continuous
  continuous_invFun :=
    (ContinuousLinearMap.precomp ℝ (dιEquiv q).symm.toContinuousLinearMap).continuous

@[simp] theorem dιDualEquiv_apply (q : uS2) (η : TangentSpace (𝓡 2) (ιS2 q) →L[ℝ] ℝ)
    (v : TangentSpace I_S2 q) :
    dιDualEquiv q η v = η (dιEquiv q v) := by rfl

@[simp] theorem dιDualEquiv_symm_apply (q : uS2) (ξ : TangentSpace I_S2 q →L[ℝ] ℝ)
    (w : TangentSpace (𝓡 2) (ιS2 q)) :
    (dιDualEquiv q).symm ξ w = ξ ((dιEquiv q).symm w) := by rfl

theorem bundleMapOfTensor_dιDualEquiv {k : ℕ} (T : 𝒯S2G (k + 1)) (q : uS2)
    (η : TangentSpace (𝓡 2) (ιS2 q) →L[ℝ] ℝ) :
    dιDualEquiv q ((bundleMapOfTensor gS2Global T).fiberMap
        (TotalSpace.mk' F2G (E := fun y : S2 ↦ TangentSpace (𝓡 2) y →L[ℝ] ℝ) (ιS2 q) η)) =
      (bundleMapOfTensor gS2 (pullbackTensorS2 T)).fiberMap
        (TotalSpace.mk' F_S2 (E := fun y : uS2 ↦ TangentSpace I_S2 y →L[ℝ] ℝ) q
          (dιDualEquiv q η)) := by
  ext v
  have hprojG : (TotalSpace.mk' F2G (E := fun y : S2 ↦ TangentSpace (𝓡 2) y →L[ℝ] ℝ)
      (ιS2 q) η).proj = ιS2 q := rfl
  have hprojU : (TotalSpace.mk' F_S2 (E := fun y : uS2 ↦ TangentSpace I_S2 y →L[ℝ] ℝ)
      q (dιDualEquiv q η)).proj = q := rfl
  rw [dιDualEquiv_apply, bundleMapOfTensor_fiberMap_apply, bundleMapOfTensor_fiberMap_apply,
    hprojG, hprojU, pullbackTensorS2_apply]
  congr 1
  refine congrArg (T (ιS2 q)) (funext fun i ↦ ?_)
  cases i using Fin.lastCases with
  | last =>
    ext w
    obtain ⟨u, rfl⟩ := (dιEquiv q).surjective w
    rw [Fin.snoc_last, Fin.snoc_last, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, (dιEquiv q).symm_apply_apply,
      dιEquiv_apply, dιEquiv_apply, ι_S2_isLocalIsometry.apply_mfderiv]
  | cast m =>
    rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
    ext w
    dsimp only [TotalSpace.proj]
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, dιDualEquiv_apply,
      (dιEquiv q).apply_symm_apply]

private theorem linearEquiv_conj_pow_global {U W : Type*} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup W] [Module ℝ W] (e : U ≃ₗ[ℝ] W) (f : Module.End ℝ U) :
    ∀ m : ℕ, e.conj (f ^ m) = e.conj f ^ m
  | 0 => LinearMap.ext fun _ ↦ e.apply_symm_apply _
  | m + 1 => by
    rw [pow_succ', pow_succ', ← linearEquiv_conj_pow_global e f m]
    exact e.conj_comp _ _

theorem trace_foulingOperator_pow_eq_of_dιDualEquiv
    (Ψ_G : BundleMapOverId (𝓡 2) S2) (Ψ_U : BundleMapOverId I_S2 uS2)
    (hΨ : ∀ (q : uS2) (η : TangentSpace (𝓡 2) (ιS2 q) →L[ℝ] ℝ),
      dιDualEquiv q (Ψ_G.fiberMap (TotalSpace.mk' F2G
        (E := fun y : S2 ↦ TangentSpace (𝓡 2) y →L[ℝ] ℝ) (ιS2 q) η)) =
      Ψ_U.fiberMap (TotalSpace.mk' F_S2
        (E := fun y : uS2 ↦ TangentSpace I_S2 y →L[ℝ] ℝ) q (dιDualEquiv q η)))
    (l : ℕ) (q : uS2) (η : TangentSpace (𝓡 2) (ιS2 q) →L[ℝ] ℝ) :
    traceCotangentEnd (cotangentEndPow (foulingOperator Ψ_G) l)
        (TotalSpace.mk' F2G (E := fun y : S2 ↦ TangentSpace (𝓡 2) y →L[ℝ] ℝ) (ιS2 q) η) =
      traceCotangentEnd (cotangentEndPow (foulingOperator Ψ_U) l)
        (TotalSpace.mk' F_S2 (E := fun y : uS2 ↦ TangentSpace I_S2 y →L[ℝ] ℝ) q
          (dιDualEquiv q η)) := by
  let _ : IsManifold (𝓡 2) 1 S2 := IsManifold.of_le (n := ∞) (by simp)
  let e : F2G ≃L[ℝ] F_S2 := dιDualEquiv q
  let p₀ : F2G := η
  let mkG : F2G → T*S2 := fun p ↦
    TotalSpace.mk' F2G (E := fun y : S2 ↦ TangentSpace (𝓡 2) y →L[ℝ] ℝ) (ιS2 q) p
  let mkU : F_S2 → T*U_S2 := fun p' ↦
    TotalSpace.mk' F_S2 (E := fun y : uS2 ↦ TangentSpace I_S2 y →L[ℝ] ℝ) q p'
  let F_G : F2G → F2G := fun p ↦ Ψ_G.fiberMap (mkG p)
  let F_U : F_S2 → F_S2 := fun p' ↦ Ψ_U.fiberMap (mkU p')
  have hcomp_fun : F_U = fun p' ↦ e (F_G (e.symm p')) := funext fun p' ↦ by
    dsimp only [F_U, F_G, mkU, mkG]
    have h := hΨ q (e.symm p')
    rw [show dιDualEquiv q (e.symm p') = p' from e.apply_symm_apply p'] at h
    exact h.symm
  have hι := CotangentBundle.hasMFDerivAt_mk (I := 𝓡 2) (ιS2 q)
    (hasMFDerivAt_id (I := 𝓘(ℝ, F2G)) p₀)
  have hΨd := (Ψ_G.contMDiff.mdifferentiableAt (by simp) (x := mkG p₀)).hasMFDerivAt
  have hcomp1 := hΨd.comp p₀ hι
  have hw_snd : Prod.snd ∘ writtenInExtChartAt 𝓘(ℝ, F2G) I_cotS2G p₀ (Ψ_G ∘ mkG) = F_G := by
    funext p; apply ContinuousLinearMap.ext; intro w
    simp only [Function.comp_apply, writtenInExtChartAt, extChartAt_model_space_eq_id,
      PartialEquiv.refl_symm, PartialEquiv.refl_coe, id_eq]
    rw [CotangentBundle.extChartAt_apply (Ψ_G (mkG p₀)) (Ψ_G (mkG p))]
    exact congrArg (Ψ_G.fiberMap (mkG p)) (TauCeti.Manifold.symmL_trivializationAt_self (ιS2 q) w)
  have hw_diff : DifferentiableAt ℝ
      (writtenInExtChartAt 𝓘(ℝ, F2G) I_cotS2G p₀ (Ψ_G ∘ mkG)) p₀ := by
    simpa [differentiableWithinAt_univ] using hcomp1.2.differentiableWithinAt
  have hdiffG : DifferentiableAt ℝ F_G p₀ := hw_snd ▸ hw_diff.snd
  have hFG : HasFDerivAt F_G (fderiv ℝ F_G p₀) (e.symm (e p₀)) := by
    rw [e.symm_apply_apply]; exact hdiffG.hasFDerivAt
  have hFU : HasFDerivAt F_U
      (e.toContinuousLinearMap.comp ((fderiv ℝ F_G p₀).comp e.symm.toContinuousLinearMap))
      (e p₀) :=
    hcomp_fun ▸ ((e.toContinuousLinearMap.hasFDerivAt.comp _ hFG).comp _
      e.symm.toContinuousLinearMap.hasFDerivAt)
  let fG : Module.End ℝ F2G := (verticalFiberDeriv Ψ_G (mkG p₀)).toLinearMap
  let fU : Module.End ℝ F_S2 := (verticalFiberDeriv Ψ_U (mkU (e p₀))).toLinearMap
  have hconj : fU = e.toLinearEquiv.conj fG := by
    apply LinearMap.ext; intro p'; apply ContinuousLinearMap.ext; intro v
    have hL : verticalFiberDeriv Ψ_U (mkU (e p₀)) p' = fderiv ℝ F_U (e p₀) p' :=
      verticalFiberDeriv_apply Ψ_U (mkU (e p₀)) p'
    have hR : verticalFiberDeriv Ψ_G (mkG p₀) (e.symm p') = fderiv ℝ F_G p₀ (e.symm p') :=
      verticalFiberDeriv_apply Ψ_G (mkG p₀) (e.symm p')
    change (verticalFiberDeriv Ψ_U (mkU (e p₀)) p') v =
      (e (verticalFiberDeriv Ψ_G (mkG p₀) (e.symm p'))) v
    rw [hL, hR, hFU.fderiv]; rfl
  have htr : LinearMap.trace ℝ F_S2 (fU ^ l) = LinearMap.trace ℝ F2G (fG ^ l) := by
    rw [hconj, ← linearEquiv_conj_pow_global, LinearMap.trace_conj']
  rw [trace_foulingOperator_pow_eq_two_mul_trace_fderiv_pow Ψ_G l _,
    trace_foulingOperator_pow_eq_two_mul_trace_fderiv_pow Ψ_U l _]
  exact congrArg (2 * ·) (show LinearMap.trace ℝ F2G (fG ^ l) =
    LinearMap.trace ℝ F_S2 (fU ^ l) from htr.symm)

theorem mechanicalHamiltonian_dιDualEquiv
    (V_G : C^∞⟮𝓡 2, S2; ℝ⟯) (V_U : C^∞⟮I_S2, uS2; ℝ⟯)
    (hV : ∀ y : uS2, V_G (ιS2 y) = V_U y) (q : uS2)
    (η : TangentSpace (𝓡 2) (ιS2 q) →L[ℝ] ℝ) :
    mechanicalHamiltonian gS2Global V_G
        (TotalSpace.mk' F2G (E := fun y : S2 ↦ TangentSpace (𝓡 2) y →L[ℝ] ℝ) (ιS2 q) η) =
      mechanicalHamiltonian gS2 V_U
        (TotalSpace.mk' F_S2 (E := fun y : uS2 ↦ TangentSpace I_S2 y →L[ℝ] ℝ) q
          (dιDualEquiv q η)) := by
  rw [mechanicalHamiltonian_apply, mechanicalHamiltonian_apply, hV q]
  congr 1; congr 1
  have hdm : dualMetric gS2 q (dιDualEquiv q η) (dιDualEquiv q η) =
      dualMetric gS2Global (ιS2 q) η η := by
    calc dualMetric gS2 q (dιDualEquiv q η) (dιDualEquiv q η)
        = dualMetricTensor gS2 q (fun _ ↦ dιDualEquiv q η) := by simp [dualMetricTensor_apply]
      _ = pullbackTensorS2 (dualMetricTensor gS2Global) q (fun _ ↦ dιDualEquiv q η) := by
          rw [pullbackTensorS2_dualMetricTensor]
      _ = dualMetricTensor gS2Global (ιS2 q) (fun _ ↦ η) := by
          rw [pullbackTensorS2_apply]
          refine congrArg (dualMetricTensor gS2Global (ιS2 q)) (funext fun _ ↦ ?_)
          ext w; simp [dιDualEquiv_apply]
      _ = dualMetric gS2Global (ιS2 q) η η := by simp [dualMetricTensor_apply]
  exact hdm.symm

theorem linearFunction_dιDualEquiv (Y_G : 𝔛S2G) (q : uS2)
    (η : TangentSpace (𝓡 2) (ιS2 q) →L[ℝ] ℝ) :
    linearFunction Y_G
        (TotalSpace.mk' F2G (E := fun y : S2 ↦ TangentSpace (𝓡 2) y →L[ℝ] ℝ) (ιS2 q) η) =
      linearFunction (pullbackVF Y_G)
        (TotalSpace.mk' F_S2 (E := fun y : uS2 ↦ TangentSpace I_S2 y →L[ℝ] ℝ) q
          (dιDualEquiv q η)) := by
  simp [linearFunction_apply, dιDualEquiv_apply, dιEquiv_pullbackVF]

/-- Global Poisson bracket vanishing from first-integral invariance on `T* S²`. -/
theorem poissonBracket_S2_global_eq_zero_of_isFirstIntegral {V : C^∞⟮𝓡 2, S2; ℝ⟯}
    {f : T*S2 → ℝ} (hf : ∀ α : T*S2,
      mvfderiv I_cotS2G f α (hamiltonianSection (mechanicalHamiltonian gS2Global V) α) = 0) :
    (CotangentBundle.symplecticForm (𝓡 2) S2).poissonBracket
        f (mechanicalHamiltonian gS2Global V) = 0 := by
  have hnd := (CotangentBundle.isSymplectic_symplecticForm (I := 𝓡 2) (M := S2)).isNondegenerate
  ext α; rw [hnd.poissonBracket_eq_mvfderiv, ← hamiltonianSection_apply, hf α, Pi.zero_apply]

private theorem gS2Global_pos_of_ne_zero {x : S2} {v : TangentSpace (𝓡 2) x} (hv : v ≠ 0) :
    0 < gS2Global x v v := by
  rw [gS2Global_apply, real_inner_self_eq_norm_sq]
  refine sq_pos_of_ne_zero ?_
  intro hnorm
  have hdv : mfderiv (𝓡 2) 𝓘(ℝ, E3) ((↑) : S2 → E3) x v = 0 := norm_eq_zero.mp hnorm
  have hzero : gS2Global x v = 0 := by
    ext w
    rw [gS2Global_apply, hdv, inner_zero_left]; rfl
  exact hv ((gS2Global.isInvertible x).injective (hzero.trans (map_zero _).symm))

private theorem exists_mem_Ioo_cubic_ne_zero {δ c₀ c₁ c₂ c₃ : ℝ} (hδ : 0 < δ)
    (h1 : c₀ + c₁ + c₂ + c₃ ≠ 0) :
    ∃ t ∈ Set.Ioo (-δ) δ, c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3 ≠ 0 := by
  by_contra! h
  have h0 := h 0 ⟨by linarith, hδ⟩
  have hp := h (δ / 4) ⟨by linarith, by linarith⟩
  have hm := h (-δ / 4) ⟨by linarith, by linarith⟩
  have hq := h (δ / 2) ⟨by linarith, by linarith⟩
  have hc₀ : c₀ = 0 := by simpa using h0
  subst hc₀
  have hδ_ne : δ ≠ 0 := ne_of_gt hδ
  have hc₂ : c₂ = 0 := by
    have hsum : c₂ * (δ / 4) ^ 2 = 0 := by linear_combination (hp + hm) / 2
    exact (mul_eq_zero.mp hsum).resolve_right (pow_ne_zero 2 (div_ne_zero hδ_ne (by norm_num)))
  subst hc₂
  have hrel1 : c₁ + c₃ * (δ / 4) ^ 2 = 0 := by
    have : (δ / 4) * (c₁ + c₃ * (δ / 4) ^ 2) = 0 := by linear_combination hp
    exact (mul_eq_zero.mp this).resolve_left (div_ne_zero hδ_ne (by norm_num))
  have hrel2 : c₁ + c₃ * (δ / 2) ^ 2 = 0 := by
    have : (δ / 2) * (c₁ + c₃ * (δ / 2) ^ 2) = 0 := by linear_combination hq
    exact (mul_eq_zero.mp this).resolve_left (div_ne_zero hδ_ne (by norm_num))
  have hc₃ : c₃ = 0 := by
    have hdiff : c₃ * ((δ / 2) ^ 2 - (δ / 4) ^ 2) = 0 := by linear_combination hrel2 - hrel1
    have hsq : (δ / 2) ^ 2 - (δ / 4) ^ 2 ≠ 0 := by
      have : (δ / 2) ^ 2 - (δ / 4) ^ 2 = (3 / 16 : ℝ) * δ ^ 2 := by ring
      rw [this]; positivity
    exact (mul_eq_zero.mp hdiff).resolve_right hsq
  have hc₁ : c₁ = 0 := by linarith [hrel1, hc₃]
  exact h1 (by simp [hc₁, hc₃])

private theorem dualMetric_add_left (x : S2) (α₁ α₂ β : TangentSpace (𝓡 2) x →L[ℝ] ℝ) :
    dualMetric gS2Global x (α₁ + α₂) β =
      dualMetric gS2Global x α₁ β + dualMetric gS2Global x α₂ β := by
  simp only [dualMetric_def, map_add]

private theorem dualMetric_add_right (x : S2) (α β₁ β₂ : TangentSpace (𝓡 2) x →L[ℝ] ℝ) :
    dualMetric gS2Global x α (β₁ + β₂) =
      dualMetric gS2Global x α β₁ + dualMetric gS2Global x α β₂ := by
  simp only [dualMetric_def, add_apply]

private theorem dualMetric_smul_left (x : S2) (c : ℝ) (α β : TangentSpace (𝓡 2) x →L[ℝ] ℝ) :
    dualMetric gS2Global x (c • α) β = c * dualMetric gS2Global x α β := by
  simp only [dualMetric_def, map_smul, smul_eq_mul]

private theorem dualMetric_smul_right (x : S2) (c : ℝ) (α β : TangentSpace (𝓡 2) x →L[ℝ] ℝ) :
    dualMetric gS2Global x α (c • β) = c * dualMetric gS2Global x α β := by
  simp only [dualMetric_def, smul_apply, smul_eq_mul]

/-- Open dense functional-independence locus `globalIndepLocus Y ⊂ T* S²` associated with a global
vector field `Y` on `S²`. -/
def globalIndepLocus (Y : 𝔛S2G) : Set T*S2 :=
  {α : T*S2 | linearFunction Y α ≠ 0 ∧
    dualMetric gS2Global α.proj α.2 α.2 * gS2Global α.proj (Y α.proj) (Y α.proj) -
      linearFunction Y α ^ 2 ≠ 0}

theorem isOpen_globalIndepLocus (Y : 𝔛S2G) : IsOpen (globalIndepLocus Y) := by
  have hL : Continuous (fun α : T*S2 ↦ linearFunction Y α) :=
    (linearFunction Y).contMDiff.continuous
  have hD : Continuous (fun α : T*S2 ↦ dualMetric gS2Global α.proj α.2 α.2) := by
    have heq : (fun α : T*S2 ↦ dualMetric gS2Global α.proj α.2 α.2) =
        fun α ↦ 2 * kineticEnergy gS2Global α := by
      ext α; rw [kineticEnergy_apply]; ring
    rw [heq]; exact continuous_const.mul (kineticEnergy gS2Global).contMDiff.continuous
  have hN : Continuous (fun α : T*S2 ↦ gS2Global α.proj (Y α.proj) (Y α.proj)) := by
    let φ : C^∞⟮𝓡 2, S2; ℝ⟯ := evalVectorField (flatVectorField gS2Global Y) Y
    have heq : (fun α : T*S2 ↦ gS2Global α.proj (Y α.proj) (Y α.proj)) =
        fun α ↦ φ α.proj := by
      ext α; simp [φ, evalVectorField_apply, degreeOneEquiv_flatVectorField]
    rw [heq]
    exact φ.contMDiff.continuous.comp
      (Bundle.contMDiff_proj (IB := 𝓡 2) (n := ∞)
        (fun y : S2 ↦ TangentSpace (𝓡 2) y →L[ℝ] ℝ)).continuous
  exact (isOpen_ne.preimage hL).inter (isOpen_ne.preimage ((hD.mul hN).sub (hL.pow 2)))

theorem dense_globalIndepLocus {Y : 𝔛S2G} (hY : Dense {q : S2 | Y q ≠ 0}) :
    Dense (globalIndepLocus Y) := by
  intro α₀; rw [mem_closure_iff_nhds]; intro U hU
  let e := trivializationAt F2G (fun y : S2 ↦ TangentSpace (𝓡 2) y →L[ℝ] ℝ) α₀.proj
  have hα₀_base : α₀.proj ∈ e.baseSet :=
    mem_baseSet_trivializationAt F2G (fun y : S2 ↦ TangentSpace (𝓡 2) y →L[ℝ] ℝ) α₀.proj
  let s : S2 → T*S2 := fun y ↦ TotalSpace.mk' F2G
    (E := fun z : S2 ↦ TangentSpace (𝓡 2) z →L[ℝ] ℝ) y (e.symm y (e α₀).2)
  have hcont_y : ContinuousAt s α₀.proj := by
    have h1 : ContinuousAt (fun p : S2 × F2G ↦ TotalSpace.mk' F2G
        (E := fun z : S2 ↦ TangentSpace (𝓡 2) z →L[ℝ] ℝ) p.1 (e.symm p.1 p.2))
        (α₀.proj, (e α₀).2) :=
      e.continuousOn_symm.continuousAt
        ((e.open_baseSet.prod isOpen_univ).mem_nhds ⟨hα₀_base, trivial⟩)
    have h2 : ContinuousAt (fun y : S2 ↦ (y, (e α₀).2)) α₀.proj :=
      (continuous_id.prodMk continuous_const).continuousAt
    exact h1.comp_of_eq h2 rfl
  have heq : s α₀.proj = α₀ := by
    dsimp only [s]
    rw [e.symm_proj_apply α₀ hα₀_base]
  have hpre : {y : S2 | s y ∈ interior U} ∩ e.baseSet ∈ nhds α₀.proj :=
    inter_mem (hcont_y.preimage_mem_nhds (by simpa [heq] using interior_mem_nhds.mpr hU))
      (e.open_baseSet.mem_nhds hα₀_base)
  obtain ⟨y, hy_int, hy_ne⟩ := hY.inter_open_nonempty
    (interior ({y : S2 | s y ∈ interior U} ∩ e.baseSet)) isOpen_interior
    ⟨α₀.proj, mem_interior_iff_mem_nhds.mpr hpre⟩
  have hy_mem : s y ∈ interior U := (interior_subset hy_int).1
  let α₁ : T*S2 := s y
  have hy_proj : α₁.proj = y := rfl
  have hy_ne' : Y y ≠ 0 := hy_ne
  have hfin_ker : Module.finrank ℝ (LinearMap.ker (gS2Global y (Y y)).toLinearMap) = 1 := by
    have hsurj : Function.Surjective (gS2Global y (Y y)).toLinearMap := by
      have hne : gS2Global y (Y y) ≠ 0 := fun h0 ↦
        hy_ne' ((gS2Global.isInvertible y).injective (h0.trans (map_zero _).symm))
      obtain ⟨u, hu⟩ := ContinuousLinearMap.exists_ne_zero hne
      intro r
      exact ⟨(r / gS2Global y (Y y) u) • u, by simp [hu]⟩
    have hrk := LinearMap.finrank_range_add_finrank_ker (gS2Global y (Y y)).toLinearMap
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self] at hrk
    have h2 : Module.finrank ℝ (TangentSpace (𝓡 2) y) = 2 := by
      change Module.finrank ℝ E2 = 2
      exact finrank_euclideanSpace_fin
    omega
  have hker_nontriv : ∃ w : TangentSpace (𝓡 2) y, w ≠ 0 ∧ gS2Global y (Y y) w = 0 := by
    have hpos : 0 < Module.finrank ℝ (LinearMap.ker (gS2Global y (Y y)).toLinearMap) := by omega
    obtain ⟨⟨w, hw⟩, hw0⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
    exact ⟨w, fun h0 ↦ hw0 (Subtype.ext h0), hw⟩
  obtain ⟨w, hw_ne, hw_orth⟩ := hker_nontriv
  let p₀ : TangentSpace (𝓡 2) y →L[ℝ] ℝ := hy_proj ▸ α₁.2
  let p_base : TangentSpace (𝓡 2) y →L[ℝ] ℝ := gS2Global y (Y y + w)
  let δp : TangentSpace (𝓡 2) y →L[ℝ] ℝ := p_base - p₀
  let γ : ℝ → T*S2 := fun t ↦
    TotalSpace.mk' F2G (E := fun z : S2 ↦ TangentSpace (𝓡 2) z →L[ℝ] ℝ) y (p₀ + t • δp)
  have hγ0 : γ 0 = α₁ := by
    have hmk : TotalSpace.mk' F2G (E := fun z : S2 ↦ TangentSpace (𝓡 2) z →L[ℝ] ℝ) y p₀ = α₁ := by
      rfl
    simpa [γ, zero_smul, add_zero] using hmk
  have hcont_γ : Continuous γ := continuous_iff_continuousAt.mpr fun t ↦ by
    let _ : IsManifold (𝓡 2) 1 S2 := IsManifold.of_le (n := ∞) (by simp)
    let p₀' : F2G := p₀
    let δp' : F2G := δp
    have hp : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, F2G) (fun s : ℝ ↦ p₀' + s • δp') t
        (ContinuousLinearMap.toSpanSingleton ℝ δp') :=
      hasMFDerivAt_iff_hasFDerivAt.mpr
        (((((hasDerivAt_id' t).smul_const δp').add_const p₀').hasFDerivAt.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ ↦ add_comm _ _)).congr_fderiv
          (ContinuousLinearMap.ext fun _ ↦ by simp only [one_smul]; rfl))
    exact (CotangentBundle.hasMFDerivAt_mk (I := 𝓡 2) y hp).continuousAt
  have hpreU : γ ⁻¹' interior U ∈ nhds (0 : ℝ) :=
    hcont_γ.continuousAt.preimage_mem_nhds
      (by simpa [hγ0] using isOpen_interior.mem_nhds hy_mem)
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.mem_nhds_iff.mp hpreU
  let n₀ : ℝ := gS2Global y (Y y) (Y y)
  have hn₀_pos : 0 < n₀ := gS2Global_pos_of_ne_zero hy_ne'
  have hnw_pos : 0 < gS2Global y w w := gS2Global_pos_of_ne_zero hw_ne
  let l₀ : ℝ := p₀ (Y y)
  let dl : ℝ := δp (Y y)
  have hl_sum : l₀ + dl = n₀ := by
    have hpb : p_base (Y y) = n₀ := by
      change gS2Global y (Y y + w) (Y y) = gS2Global y (Y y) (Y y)
      rw [gS2Global.apply_comm, map_add, hw_orth, add_zero]
    dsimp only [l₀, dl, δp]
    rw [sub_apply, add_sub_cancel, hpb]
  let d₀ : ℝ := dualMetric gS2Global y p₀ p₀
  let d₁ : ℝ := 2 * dualMetric gS2Global y p₀ δp
  let d₂ : ℝ := dualMetric gS2Global y δp δp
  have hd_sum : d₀ + d₁ + d₂ = n₀ + gS2Global y w w := by
    have hdp : dualMetric gS2Global y p_base p_base = n₀ + gS2Global y w w := by
      dsimp only [p_base]
      rw [dualMetric_metric_apply, map_add, map_add (gS2Global y), add_apply, add_apply,
        hw_orth, gS2Global.apply_comm y w (Y y), hw_orth, add_zero, zero_add]
    have hlin : d₀ + d₁ + d₂ = dualMetric gS2Global y (p₀ + δp) (p₀ + δp) := by
      dsimp only [d₀, d₁, d₂]
      rw [dualMetric_add_left, dualMetric_add_right, dualMetric_add_right,
        dualMetric_symm gS2Global y δp p₀]
      ring
    rw [hlin, show p₀ + δp = p_base from by dsimp [δp]; exact add_sub_cancel p₀ p_base, hdp]
  have hc_sum : l₀ * (d₀ * n₀ - l₀ ^ 2) +
      (l₀ * d₁ * n₀ + dl * (d₀ * n₀ - l₀ ^ 2) - 2 * l₀ ^ 2 * dl) +
      (l₀ * d₂ * n₀ + dl * d₁ * n₀ - 2 * dl ^ 2 * l₀ - l₀ * dl ^ 2) +
      (dl * d₂ * n₀ - dl ^ 3) = n₀ ^ 2 * gS2Global y w w := by
    have hl' : dl = n₀ - l₀ := by linarith [hl_sum]
    have hd' : d₂ = n₀ + gS2Global y w w - d₀ - d₁ := by linarith [hd_sum]
    rw [hl', hd']; ring
  have h1_ne : l₀ * (d₀ * n₀ - l₀ ^ 2) +
      (l₀ * d₁ * n₀ + dl * (d₀ * n₀ - l₀ ^ 2) - 2 * l₀ ^ 2 * dl) +
      (l₀ * d₂ * n₀ + dl * d₁ * n₀ - 2 * dl ^ 2 * l₀ - l₀ * dl ^ 2) +
      (dl * d₂ * n₀ - dl ^ 3) ≠ 0 := by
    rw [hc_sum]; exact ne_of_gt (mul_pos (sq_pos_of_pos hn₀_pos) hnw_pos)
  obtain ⟨t, ht, hpoly⟩ := exists_mem_Ioo_cubic_ne_zero hδ h1_ne
  refine ⟨γ t, interior_subset (hδ_ball (by simpa [Real.dist_eq, abs_lt] using ht)), ?_⟩
  have hL : linearFunction Y (γ t) = l₀ + t * dl := by
    simp only [γ, linearFunction_apply]; rfl
  have hD : dualMetric gS2Global (γ t).proj (γ t).2 (γ t).2 = d₀ + t * d₁ + t ^ 2 * d₂ := by
    change dualMetric gS2Global y (p₀ + t • δp) (p₀ + t • δp) = d₀ + t * d₁ + t ^ 2 * d₂
    rw [dualMetric_add_left, dualMetric_add_right, dualMetric_add_right,
      dualMetric_smul_left, dualMetric_smul_right, dualMetric_smul_left, dualMetric_smul_right,
      dualMetric_symm gS2Global y δp p₀]
    dsimp only [d₀, d₁, d₂]; ring
  have hprod : linearFunction Y (γ t) *
      (dualMetric gS2Global (γ t).proj (γ t).2 (γ t).2 * n₀ - linearFunction Y (γ t) ^ 2) =
      l₀ * (d₀ * n₀ - l₀ ^ 2) +
        (l₀ * d₁ * n₀ + dl * (d₀ * n₀ - l₀ ^ 2) - 2 * l₀ ^ 2 * dl) * t +
        (l₀ * d₂ * n₀ + dl * d₁ * n₀ - 2 * dl ^ 2 * l₀ - l₀ * dl ^ 2) * t ^ 2 +
        (dl * d₂ * n₀ - dl ^ 3) * t ^ 3 := by
    rw [hL, hD]; ring
  have hN : gS2Global (γ t).proj (Y (γ t).proj) (Y (γ t).proj) = n₀ := rfl
  rw [globalIndepLocus, Set.mem_ofPred_eq, hN]
  have hprod_ne : linearFunction Y (γ t) *
      (dualMetric gS2Global (γ t).proj (γ t).2 (γ t).2 * n₀ -
        linearFunction Y (γ t) ^ 2) ≠ 0 := by
    rwa [hprod]
  exact mul_ne_zero_iff.mp hprod_ne

theorem nonempty_globalIndepLocus {Y : 𝔛S2G} (hY : Dense {q : S2 | Y q ≠ 0}) :
    (globalIndepLocus Y).Nonempty := by
  have : Nonempty T*S2 :=
    ⟨TotalSpace.mk' F2G (E := fun y : S2 ↦ TangentSpace (𝓡 2) y →L[ℝ] ℝ) northPole 0⟩
  exact (dense_globalIndepLocus hY).nonempty

/-- Vertical curve `t ↦ (α.proj, α.2 + t • η)` in the cotangent fiber `T*_{α.proj} S²`. -/
abbrev mkVertGlobal (α : T*S2) (η : TangentSpace (𝓡 2) α.proj →L[ℝ] ℝ) (t : ℝ) : T*S2 :=
  TotalSpace.mk' F2G (E := fun y : S2 ↦ TangentSpace (𝓡 2) y →L[ℝ] ℝ) α.proj (α.2 + t • η)

@[simp] theorem mkVertGlobal_zero (α : T*S2) (η : TangentSpace (𝓡 2) α.proj →L[ℝ] ℝ) :
    mkVertGlobal α η 0 = α := by cases α; simp [mkVertGlobal]

/-- Vertical directional derivative on `T* S²` via `t ↦ f (mkVertGlobal α η t)`. -/
theorem mvfderiv_vertical_global_eq_of_hasDerivAt {f : T*S2 → ℝ} {α : T*S2}
    (hf : MDifferentiableAt I_cotS2G 𝓘(ℝ, ℝ) f α) (η : TangentSpace (𝓡 2) α.proj →L[ℝ] ℝ)
    {d : ℝ} (hd : HasDerivAt (fun t : ℝ ↦ f (mkVertGlobal α η t)) d 0) :
    mvfderiv I_cotS2G f α ((0, η) : TangentSpace I_cotS2G α) = d := by
  let _ : IsManifold (𝓡 2) 1 S2 := IsManifold.of_le (n := ∞) (by simp)
  let p₀ : F2G := α.2
  let η' : F2G := η
  have hp : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, F2G) (fun t : ℝ ↦ p₀ + t • η') 0
      (ContinuousLinearMap.toSpanSingleton ℝ η') := hasMFDerivAt_iff_hasFDerivAt.mpr
    (((((hasDerivAt_id' (0 : ℝ)).smul_const η').add_const p₀).hasFDerivAt.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ add_comm _ _)).congr_fderiv
      (ContinuousLinearMap.ext fun _ ↦ by simp only [one_smul]; rfl))
  have h0 : mkVertGlobal α η 0 = α := mkVertGlobal_zero α η
  have hcomp := ((h0.symm ▸ hf.hasMFDerivAt).comp 0
    (CotangentBundle.hasMFDerivAt_mk (I := 𝓡 2) α.proj hp)).mfderiv
  rw [h0] at hcomp
  have hinr : (ContinuousLinearMap.inr ℝ E2 F2G)
      ((ContinuousLinearMap.toSpanSingleton ℝ η') (1 : ℝ)) = (0, η') := by simp
  exact (mvfderiv_apply_eq_mfderiv_apply f α _).trans <|
    (congrArg (mfderiv I_cotS2G 𝓘(ℝ, ℝ) f α) hinr.symm).trans <| (DFunLike.congr_fun
      (hcomp.symm.trans (hasMFDerivAt_iff_hasFDerivAt.mpr hd.hasFDerivAt).mfderiv)
      (1 : ℝ)).trans (one_smul ℝ d)

private theorem dualMetric_apply_metric_eq (x : S2) (ξ : TangentSpace (𝓡 2) x →L[ℝ] ℝ)
    (v : TangentSpace (𝓡 2) x) :
    dualMetric gS2Global x ξ (gS2Global x v) = ξ v := by
  rw [dualMetric_symm, dualMetric_def, (gS2Global.isInvertible x).inverse_apply_self]

private theorem hasDerivAt_mechanicalHamiltonian_vert_global (V : C^∞⟮𝓡 2, S2; ℝ⟯)
    (α : T*S2) (η : TangentSpace (𝓡 2) α.proj →L[ℝ] ℝ) :
    HasDerivAt (fun t : ℝ ↦ mechanicalHamiltonian gS2Global V (mkVertGlobal α η t))
      (dualMetric gS2Global α.proj α.2 η) 0 := by
  have hpoly : (fun t : ℝ ↦ mechanicalHamiltonian gS2Global V (mkVertGlobal α η t)) =
      fun t ↦ mechanicalHamiltonian gS2Global V α +
        t * dualMetric gS2Global α.proj α.2 η +
        t ^ 2 * (2⁻¹ * dualMetric gS2Global α.proj η η) := by
    ext t
    simp only [mechanicalHamiltonian_apply, mkVertGlobal, TotalSpace.mk']
    rw [dualMetric_add_left, dualMetric_add_right, dualMetric_add_right,
      dualMetric_smul_left, dualMetric_smul_right, dualMetric_smul_left, dualMetric_smul_right,
      dualMetric_symm gS2Global α.proj η α.2]
    ring
  rw [hpoly]
  have h1 := ((hasDerivAt_id (0 : ℝ)).mul_const (dualMetric gS2Global α.proj α.2 η)).const_add
    (mechanicalHamiltonian gS2Global V α)
  have h2 := (hasDerivAt_pow 2 (0 : ℝ)).mul_const (2⁻¹ * dualMetric gS2Global α.proj η η)
  exact (h1.add h2).congr_deriv (by ring)

private theorem hasDerivAt_linearFunction_vert_global (Y : 𝔛S2G) (α : T*S2)
    (η : TangentSpace (𝓡 2) α.proj →L[ℝ] ℝ) :
    HasDerivAt (fun t : ℝ ↦ linearFunction Y (mkVertGlobal α η t)) (η (Y α.proj)) 0 := by
  have hlin : (fun t : ℝ ↦ linearFunction Y (mkVertGlobal α η t)) =
      fun t ↦ linearFunction Y α + t * η (Y α.proj) := by
    ext t; simp [linearFunction_apply, mkVertGlobal]
  rw [hlin]
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (η (Y α.proj))).const_add (linearFunction Y α)

private theorem linearIndependent_mvfderiv_S2_global_of_det_ne_zero {f₁ f₂ : T*S2 → ℝ} {α : T*S2}
    (v₁ v₂ : TangentSpace I_cotS2G α) {a₁ b₁ a₂ b₂ : ℝ}
    (ha₁ : mvfderiv I_cotS2G f₁ α v₁ = a₁) (hb₁ : mvfderiv I_cotS2G f₁ α v₂ = b₁)
    (ha₂ : mvfderiv I_cotS2G f₂ α v₁ = a₂) (hb₂ : mvfderiv I_cotS2G f₂ α v₂ = b₂)
    (hdet : a₁ * b₂ - a₂ * b₁ ≠ 0) :
    LinearIndependent ℝ ![mvfderiv I_cotS2G f₁ α, mvfderiv I_cotS2G f₂ α] := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  have h1 := DFunLike.congr_fun hc v₁; have h2 := DFunLike.congr_fun hc v₂
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, add_apply, smul_apply,
    zero_apply, smul_eq_mul, ha₁, hb₁, ha₂, hb₂] at h1 h2
  intro i; fin_cases i
  · exact (mul_eq_zero.mp (by linear_combination b₂ * h1 - a₂ * h2 :
      (a₁ * b₂ - a₂ * b₁) * c 0 = 0)).resolve_left hdet
  · exact (mul_eq_zero.mp (by linear_combination -b₁ * h1 + a₁ * h2 :
      (a₁ * b₂ - a₂ * b₁) * c 1 = 0)).resolve_left hdet

/-- Uniform vertical functional independence on `globalIndepLocus Y` for pairs
`(F₁, F₂)` of the form `F₁ = 4(a₁ + 2 a₃ H)`, `F₂ = 4⁻¹ F₁² + 4 a₃² (H² - 2 (Y^ℓ)²)`. -/
theorem linearIndependent_mvfderiv_global_f1_f2 (V : C^∞⟮𝓡 2, S2; ℝ⟯) (Y : 𝔛S2G)
    (a₁ : ℝ) {a₃ : ℝ} (ha₃ : a₃ ≠ 0) {α : T*S2} (hα : α ∈ globalIndepLocus Y) :
    let F₁ : T*S2 → ℝ := fun z ↦ 4 * (a₁ + 2 * a₃ * mechanicalHamiltonian gS2Global V z)
    let F₂ : T*S2 → ℝ := fun z ↦
      4⁻¹ * F₁ z ^ 2 +
        4 * a₃ ^ 2 * (mechanicalHamiltonian gS2Global V z ^ 2 - 2 * linearFunction Y z ^ 2)
    LinearIndependent ℝ ![mvfderiv I_cotS2G F₁ α, mvfderiv I_cotS2G F₂ α] := by
  intro F₁ F₂
  let H₀ := mechanicalHamiltonian gS2Global V
  have hH_md : MDifferentiableAt I_cotS2G 𝓘(ℝ, ℝ) H₀ α :=
    H₀.contMDiff.mdifferentiableAt (by simp)
  have hY_md : MDifferentiableAt I_cotS2G 𝓘(ℝ, ℝ) (linearFunction Y) α :=
    (linearFunction Y).contMDiff.mdifferentiableAt (by simp)
  have hF1_md : MDifferentiableAt I_cotS2G 𝓘(ℝ, ℝ) F₁ α :=
    (mdifferentiableAt_const (c := (4 : ℝ))).mul
      ((mdifferentiableAt_const (c := a₁)).add
        ((mdifferentiableAt_const (c := 2 * a₃)).mul hH_md))
  have hF2_md : MDifferentiableAt I_cotS2G 𝓘(ℝ, ℝ) F₂ α :=
    ((mdifferentiableAt_const (c := (4⁻¹ : ℝ))).mul (hF1_md.pow 2)).add
      ((mdifferentiableAt_const (c := 4 * a₃ ^ 2)).mul
        ((hH_md.pow 2).sub ((mdifferentiableAt_const (c := (2 : ℝ))).mul (hY_md.pow 2))))
  let η₁ : TangentSpace (𝓡 2) α.proj →L[ℝ] ℝ := gS2Global α.proj (Y α.proj)
  let η₂ : TangentSpace (𝓡 2) α.proj →L[ℝ] ℝ := α.2
  let L : ℝ := linearFunction Y α
  let D : ℝ := dualMetric gS2Global α.proj α.2 α.2
  let N : ℝ := gS2Global α.proj (Y α.proj) (Y α.proj)
  have hH1 : HasDerivAt (fun t : ℝ ↦ H₀ (mkVertGlobal α η₁ t)) L 0 :=
    (hasDerivAt_mechanicalHamiltonian_vert_global V α η₁).congr_deriv
      (by rw [dualMetric_apply_metric_eq]; exact (linearFunction_apply Y α).symm)
  have hH2 : HasDerivAt (fun t : ℝ ↦ H₀ (mkVertGlobal α η₂ t)) D 0 :=
    hasDerivAt_mechanicalHamiltonian_vert_global V α η₂
  have hY1 : HasDerivAt (fun t : ℝ ↦ linearFunction Y (mkVertGlobal α η₁ t)) N 0 :=
    hasDerivAt_linearFunction_vert_global Y α η₁
  have hY2 : HasDerivAt (fun t : ℝ ↦ linearFunction Y (mkVertGlobal α η₂ t)) L 0 :=
    (hasDerivAt_linearFunction_vert_global Y α η₂).congr_deriv (linearFunction_apply Y α).symm
  have hF1_1 : HasDerivAt (fun t : ℝ ↦ F₁ (mkVertGlobal α η₁ t)) (8 * a₃ * L) 0 :=
    (((hH1.const_mul (2 * a₃)).const_add a₁).const_mul 4).congr_deriv (by ring)
  have hF1_2 : HasDerivAt (fun t : ℝ ↦ F₁ (mkVertGlobal α η₂ t)) (8 * a₃ * D) 0 :=
    (((hH2.const_mul (2 * a₃)).const_add a₁).const_mul 4).congr_deriv (by ring)
  have hF2_1 : HasDerivAt (fun t : ℝ ↦ F₂ (mkVertGlobal α η₁ t))
      (4 * a₃ * F₁ α * L + 8 * a₃ ^ 2 * H₀ α * L - 16 * a₃ ^ 2 * L * N) 0 :=
    ((((hF1_1.pow 2).const_mul (4⁻¹ : ℝ)).add
      (((hH1.pow 2).sub ((hY1.pow 2).const_mul 2)).const_mul
        (4 * a₃ ^ 2))).congr_deriv (by
          simp only [Nat.add_one_sub_one, pow_one, mkVertGlobal_zero]; ring))
  have hF2_2 : HasDerivAt (fun t : ℝ ↦ F₂ (mkVertGlobal α η₂ t))
      (4 * a₃ * F₁ α * D + 8 * a₃ ^ 2 * H₀ α * D - 16 * a₃ ^ 2 * L ^ 2) 0 :=
    ((((hF1_2.pow 2).const_mul (4⁻¹ : ℝ)).add
      (((hH2.pow 2).sub ((hY2.pow 2).const_mul 2)).const_mul
        (4 * a₃ ^ 2))).congr_deriv (by
          simp only [Nat.add_one_sub_one, pow_one, mkVertGlobal_zero]; ring))
  refine linearIndependent_mvfderiv_S2_global_of_det_ne_zero
    ((0, η₁) : TangentSpace I_cotS2G α) ((0, η₂) : TangentSpace I_cotS2G α)
    (mvfderiv_vertical_global_eq_of_hasDerivAt hF1_md η₁ hF1_1)
    (mvfderiv_vertical_global_eq_of_hasDerivAt hF1_md η₂ hF1_2)
    (mvfderiv_vertical_global_eq_of_hasDerivAt hF2_md η₁ hF2_1)
    (mvfderiv_vertical_global_eq_of_hasDerivAt hF2_md η₂ hF2_2) ?_
  rw [show (8 * a₃ * L) * (4 * a₃ * F₁ α * D + 8 * a₃ ^ 2 * H₀ α * D - 16 * a₃ ^ 2 * L ^ 2) -
      (4 * a₃ * F₁ α * L + 8 * a₃ ^ 2 * H₀ α * L - 16 * a₃ ^ 2 * L * N) * (8 * a₃ * D) =
      128 * a₃ ^ 3 * L * (D * N - L ^ 2) from by ring]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 ha₃)) hα.1) hα.2

end GlobalTraceAndIndependence

/-! ### Vector-field pullback and Killing vector field helpers -/

section GlobalVectorFieldPullback

private theorem pullbackVF_smul_contMDiffMap (f : C^∞⟮𝓡 2, S2; ℝ⟯) (X : 𝔛S2G) (q : uS2) :
    pullbackVF (f • X) q = f (ιS2 q) • pullbackVF X q := by
  apply (dιEquiv q).injective
  rw [map_smul, dιEquiv_pullbackVF, dιEquiv_pullbackVF, ContMDiffSection.smul_apply]

private theorem pullbackVF_sub (X Y : 𝔛S2G) (q : uS2) :
    pullbackVF (X - Y) q = pullbackVF X q - pullbackVF Y q := by
  apply (dιEquiv q).injective
  simp only [map_sub, dιEquiv_pullbackVF, ContMDiffSection.coe_sub, Pi.sub_apply]

private theorem pullbackVF_sphereCoordGrad (j : Fin 3) (q : uS2) :
    (pullbackVF (sphereCoordGrad j) q : ℝ × ℝ).1 = colatUnitTheta q.1.1 q.1.2 j ∧
      (pullbackVF (sphereCoordGrad j) q : ℝ × ℝ).2 = colatUnitPhi q.1.2 j / Real.sin q.1.1 := by
  have hcomp : mfderiv (𝓡 2) 𝓘(ℝ, E3) ((↑) : S2 → E3) (ιS2 q) ∘L mfderiv I_S2 (𝓡 2) ιS2 q =
      mfderiv I_S2 𝓘(ℝ, E3) (((↑) : S2 → E3) ∘ ιS2) q :=
    (mfderiv_comp q (contMDiff_coe_sphere.mdifferentiableAt (n := ∞) (by simp))
      ((contMDiff_ι_S2.of_le le_top).mdifferentiableAt (n := ∞) (by simp))).symm
  have hpair (v : TangentSpace I_S2 q) :
      gS2 q (pullbackVF (sphereCoordGrad j) q) v =
        v.1 * colatUnitTheta q.1.1 q.1.2 j + v.2 * Real.sin q.1.1 * colatUnitPhi q.1.2 j := by
    rw [← ι_S2_isLocalIsometry.apply_mfderiv, ← dιEquiv_apply, ← dιEquiv_apply, dιEquiv_pullbackVF,
      sphereCoordGrad_def]
    change gS2Global (ιS2 q) (sharpOneForm gS2Global (sphereCoordForm j) (ιS2 q))
        (dιEquiv q v) = _
    rw [← degreeOneEquiv_flatVectorField gS2Global, flatVectorField_sharpOneForm,
      degreeOneEquiv_sphereCoordForm, dιEquiv_apply, ← ContinuousLinearMap.comp_apply, hcomp,
      mfderiv_coe_ι_S2_apply]
    simp only [map_add, map_smul, smul_eq_mul]; rfl
  have h1 := hpair (dθVf q)
  have h2 := hpair (dφVf q)
  rw [g_S2_apply, dθ_vf_fst, dθ_vf_snd] at h1
  simp only [mul_one, mul_zero, add_zero, one_mul, zero_mul] at h1
  rw [g_S2_apply, dφ_vf_fst, dφ_vf_snd] at h2
  simp only [mul_one, mul_zero, zero_add, one_mul, zero_mul] at h2
  have hsin : Real.sin q.1.1 ≠ 0 := sin_ne_zero_of_mem_U_S2 q
  refine ⟨h1, ?_⟩
  rw [eq_div_iff hsin]
  exact mul_left_cancel₀ hsin (by linear_combination h2)

private theorem isKillingTensor_ofVectorField_sphere_iff
    (A B : C^∞⟮I_S2, uS2; ℝ⟯) :
    IsKillingTensor gS2 (ofVectorField (A • dθVf + B • dφVf)) ↔
      (∀ q : uS2, partialTheta A q = 0) ∧
        (∀ q : uS2, partialTheta B q + (Real.cos q.1.1 / Real.sin q.1.1) * B q +
          (Real.sin q.1.1 ^ 2)⁻¹ * (partialPhi A q -
            Real.sin q.1.1 * Real.cos q.1.1 * B q) = 0) ∧
        (∀ q : uS2, partialPhi B q + (Real.cos q.1.1 / Real.sin q.1.1) * A q = 0) := by
  rw [isKillingTensor_iff]
  have hT : ofVectorField (A • dθVf + B • dφVf) = sphereSymmTensor ![A, B] := by
    apply sphere_ext_evalForms; intro b
    have hb : b = ![b 0] := funext fun j ↦ by fin_cases j; rfl
    rw [hb, evalForms_sphereSymmTensor_basis]; ext q
    rw [evalForms_ofVectorField, evalVectorField_apply, ContMDiffSection.coe_add, Pi.add_apply,
      ContMDiffSection.smul_apply, ContMDiffSection.smul_apply, map_add, map_smul, map_smul,
      smul_eq_mul, smul_eq_mul, ← evalVectorField_apply, ← evalVectorField_apply]
    cases b 0 <;> simp
  rw [hT]
  have hcomp (b₀ b₁ : Bool) (q : uS2) :
      evalForms (symmetrize (totalCovDerivTensor gS2 (sphereSymmTensor ![A, B])))
          (fun j ↦ sphereBasisForm ((![b₀, b₁]) j)) q =
        2⁻¹ * (evalForms (covDerivTensor gS2 (sharpOneForm gS2 (sphereBasisForm b₀))
              (sphereSymmTensor ![A, B])) ![sphereBasisForm b₁] q +
            evalForms (covDerivTensor gS2 (sharpOneForm gS2 (sphereBasisForm b₁))
              (sphereSymmTensor ![A, B])) ![sphereBasisForm b₀] q) := by
    rw [evalForms_apply, symmetrize_apply, Nat.factorial_two, Nat.cast_ofNat,
      show (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} by decide,
      Finset.sum_pair (by decide)]
    have hact (σ : Equiv.Perm (Fin 2)) :
        totalCovDerivTensor gS2 (sphereSymmTensor ![A, B]) q
            ((fun j ↦ degreeOneEquiv (sphereBasisForm ((![b₀, b₁]) j)) q) ∘ σ) =
          evalForms (covDerivTensor gS2
              (sharpOneForm gS2 (sphereBasisForm ((![b₀, b₁]) (σ 0))))
              (sphereSymmTensor ![A, B]))
            ![sphereBasisForm ((![b₀, b₁]) (σ 1))] q := by
      have hcomp' : (fun j ↦ degreeOneEquiv (sphereBasisForm ((![b₀, b₁]) j)) q) ∘ σ =
          fun j ↦ degreeOneEquiv (sphereBasisForm ((![b₀, b₁]) (σ j))) q := rfl
      rw [hcomp', ← evalForms_apply (T := totalCovDerivTensor gS2 (sphereSymmTensor ![A, B]))
          (α := fun j ↦ sphereBasisForm ((![b₀, b₁]) (σ j))) q,
        evalForms_totalCovDerivTensor]
      congr 2; ext j; fin_cases j; rfl
    rw [hact 1, hact (Equiv.swap 0 1)]
    simp only [Equiv.Perm.coe_one, id_eq, Equiv.swap_apply_left, Equiv.swap_apply_right,
      Matrix.cons_val_zero, Matrix.cons_val_one]
  have hf0 : ∀ q : uS2, evalForms (covDerivTensor gS2
      (sharpOneForm gS2 (sphereBasisForm false)) (sphereSymmTensor ![A, B]))
      ![sphereBasisForm false] q = partialTheta A q := fun q ↦ by
    rw [evalForms_covDeriv_sharp_basis]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [show ![sphereBasisForm false] = fun j : Fin 1 ↦ sphereBasisForm (![false] j) from by
      ext j; fin_cases j; rfl]
    have h0 := evalForms_covDeriv_dθ_tuple ![A, B] ![false] (m := 0) (by decide) (by omega) q
    dsimp at h0; rw [h0]; norm_num
  have hf1 : ∀ q : uS2, evalForms (covDerivTensor gS2
      (sharpOneForm gS2 (sphereBasisForm false)) (sphereSymmTensor ![A, B]))
      ![sphereBasisForm true] q =
      partialTheta B q + (Real.cos q.1.1 / Real.sin q.1.1) * B q := fun q ↦ by
    rw [evalForms_covDeriv_sharp_basis]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [show ![sphereBasisForm true] = fun j : Fin 1 ↦ sphereBasisForm (![true] j) from by
      ext j; fin_cases j; rfl]
    have h0 := evalForms_covDeriv_dθ_tuple ![A, B] ![true] (m := 1) (by decide) (by omega) q
    dsimp at h0; rw [h0]; norm_num
  have ht0 : ∀ q : uS2, evalForms (covDerivTensor gS2
      (sharpOneForm gS2 (sphereBasisForm true)) (sphereSymmTensor ![A, B]))
      ![sphereBasisForm false] q =
      (Real.sin q.1.1 ^ 2)⁻¹ * (partialPhi A q - Real.sin q.1.1 * Real.cos q.1.1 * B q) :=
    fun q ↦ by
      rw [evalForms_covDeriv_sharp_basis]; simp only [↓reduceIte]
      rw [show ![sphereBasisForm false] = fun j : Fin 1 ↦ sphereBasisForm (![false] j) from by
        ext j; fin_cases j; rfl]
      have h0 := evalForms_covDeriv_dφ_tuple ![A, B] ![false] (m := 0) (by decide) (by omega) q
      rw [cGetS2_lt _ (by omega : 0 < 2), cGetS2_lt _ (by omega : 1 < 2)] at h0
      dsimp at h0; rw [h0]; norm_num
  have ht1 : ∀ q : uS2, evalForms (covDerivTensor gS2
      (sharpOneForm gS2 (sphereBasisForm true)) (sphereSymmTensor ![A, B]))
      ![sphereBasisForm true] q =
      (Real.sin q.1.1 ^ 2)⁻¹ * (partialPhi B q + (Real.cos q.1.1 / Real.sin q.1.1) * A q) :=
    fun q ↦ by
      rw [evalForms_covDeriv_sharp_basis]; simp only [↓reduceIte]
      rw [show ![sphereBasisForm true] = fun j : Fin 1 ↦ sphereBasisForm (![true] j) from by
        ext j; fin_cases j; rfl]
      have h0 := evalForms_covDeriv_dφ_tuple ![A, B] ![true] (m := 1) (by decide) (by omega) q
      rw [cGetS2_lt _ (by omega : 0 < 2), cGetS2_ge _ (by omega : 2 ≤ 2)] at h0
      dsimp at h0; rw [h0]; norm_num
  constructor
  · intro h
    have hev (b₀ b₁ : Bool) (q : uS2) :
        evalForms (symmetrize (totalCovDerivTensor gS2 (sphereSymmTensor ![A, B])))
          (fun j ↦ sphereBasisForm ((![b₀, b₁]) j)) q = 0 := by
      rw [h]; simp
    refine ⟨fun q ↦ ?_, fun q ↦ ?_, fun q ↦ ?_⟩
    · have := hev false false q; rw [hcomp, hf0] at this; linarith
    · have := hev false true q; rw [hcomp, hf1, ht0] at this; linarith
    · have := hev true true q; rw [hcomp, ht1] at this
      have hsin : (Real.sin q.1.1 ^ 2)⁻¹ ≠ 0 :=
        inv_ne_zero (pow_ne_zero 2 (sin_ne_zero_of_mem_U_S2 q))
      exact (mul_eq_zero.mp (by linarith : (Real.sin q.1.1 ^ 2)⁻¹ * _ = 0)).resolve_left hsin
  · rintro ⟨hA, hAB, hB⟩
    refine sphere_evalForms_eq_zero_of_basis fun b ↦ ?_
    ext q
    have hb : b = ![b 0, b 1] := funext fun j ↦ by fin_cases j <;> rfl
    rw [hb, hcomp]; simp only [ContMDiffMap.coe_zero, Pi.zero_apply]
    cases hb0 : b 0 <;> cases hb1 : b 1
    · rw [hf0]; simp [hA q]
    · rw [hf1, ht0]; linarith [hAB q]
    · rw [hf1, ht0]; linarith [hAB q]
    · rw [ht1]; simp [hB q]

end GlobalVectorFieldPullback

/-! ### Global Example 6.1 on `S²` (`V = x₀² + x₁²`) -/

section GlobalExample61

/-- Global potential `V = x₀² + x₁²` (`sin² θ` in spherical coordinates) of Example 6.1. -/
def globalEx61Potential : C^∞⟮𝓡 2, S2; ℝ⟯ :=
  sphereCoordFn 0 ^ 2 + sphereCoordFn 1 ^ 2

@[simp] theorem globalEx61Potential_pullback (q : uS2) :
    globalEx61Potential (ιS2 q) = ex61Potential q := by
  have hc := coe_ι_S2_components q
  simp only [globalEx61Potential, ContMDiffMap.coe_add, ContMDiffMap.coe_pow, Pi.add_apply,
    Pi.pow_apply, sphereCoordFn_apply, hc.1, hc.2.1, ex61Potential_apply]
  nlinarith [Real.sin_sq_add_cos_sq q.1.2]

/-- Global Killing vector field `J₃ = x₀ grad(x₁) - x₁ grad(x₀)` generating `z`-axis rotations
on `S²` (`∂_φ` in spherical coordinates). -/
def globalJ3 : 𝔛S2G :=
  sphereCoordFn 0 • sphereCoordGrad 1 - sphereCoordFn 1 • sphereCoordGrad 0

@[simp] theorem pullbackVF_globalJ3 : pullbackVF globalJ3 = dφVf := by
  ext q : 1; apply Prod.ext
  · dsimp only [globalJ3]
    rw [pullbackVF_sub, pullbackVF_smul_contMDiffMap, pullbackVF_smul_contMDiffMap]
    let v1 : ℝ × ℝ := pullbackVF (sphereCoordGrad 1) q
    let v0 : ℝ × ℝ := pullbackVF (sphereCoordGrad 0) q
    change (sphereCoordFn 0 (ιS2 q) • v1 - sphereCoordFn 1 (ιS2 q) • v0).1 = (dφVf q : ℝ × ℝ).1
    rw [Prod.fst_sub, Prod.smul_fst, Prod.smul_fst, smul_eq_mul, smul_eq_mul, sphereCoordFn_apply,
      sphereCoordFn_apply, (coe_ι_S2_components q).1, (coe_ι_S2_components q).2.1,
      show v1.1 = colatUnitTheta q.1.1 q.1.2 1 from (pullbackVF_sphereCoordGrad 1 q).1,
      show v0.1 = colatUnitTheta q.1.1 q.1.2 0 from (pullbackVF_sphereCoordGrad 0 q).1,
      colatUnitTheta_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero,
      dφ_vf_fst]
    ring
  · dsimp only [globalJ3]
    rw [pullbackVF_sub, pullbackVF_smul_contMDiffMap, pullbackVF_smul_contMDiffMap]
    let v1 : ℝ × ℝ := pullbackVF (sphereCoordGrad 1) q
    let v0 : ℝ × ℝ := pullbackVF (sphereCoordGrad 0) q
    change (sphereCoordFn 0 (ιS2 q) • v1 - sphereCoordFn 1 (ιS2 q) • v0).2 = (dφVf q : ℝ × ℝ).2
    rw [Prod.snd_sub, Prod.smul_snd, Prod.smul_snd, smul_eq_mul, smul_eq_mul, sphereCoordFn_apply,
      sphereCoordFn_apply, (coe_ι_S2_components q).1, (coe_ι_S2_components q).2.1,
      show v1.2 = colatUnitPhi q.1.2 1 / Real.sin q.1.1 from (pullbackVF_sphereCoordGrad 1 q).2,
      show v0.2 = colatUnitPhi q.1.2 0 / Real.sin q.1.1 from (pullbackVF_sphereCoordGrad 0 q).2,
      colatUnitPhi_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero,
      dφ_vf_snd]
    have hsin : Real.sin q.1.1 ≠ 0 := sin_ne_zero_of_mem_U_S2 q
    field_simp; nlinarith [Real.sin_sq_add_cos_sq q.1.2]

theorem isKillingTensor_ofVectorField_globalJ3 :
    IsKillingTensor gS2Global (ofVectorField globalJ3) := by
  rw [← isKillingTensor_pullbackTensorS2_iff, pullbackTensorS2_ofVectorField, pullbackVF_globalJ3]
  have hd : dφVf = (0 : C^∞⟮I_S2, uS2; ℝ⟯) • dθVf + constSphere 1 • dφVf := by
    ext q : 1; apply Prod.ext <;> simp
  rw [hd, isKillingTensor_ofVectorField_sphere_iff]
  have hconst : (⇑(constSphere (1 : ℝ)) : uS2 → ℝ) = fun _ ↦ 1 :=
    funext (constSphere_apply 1)
  refine ⟨fun q ↦ partialTheta_zero q, fun q ↦ ?_, fun q ↦ ?_⟩
  · have hsin : Real.sin q.1.1 ≠ 0 := sin_ne_zero_of_mem_U_S2 q
    rw [partialTheta_constSphere, partialPhi_zero, constSphere_apply]; field_simp; ring
  · simp [hconst, partialPhi_const]

theorem dense_globalJ3_ne_zero : Dense {x : S2 | globalJ3 x ≠ 0} := by
  refine dense_range_ι_S2.mono ?_
  rintro x ⟨q, rfl⟩ h0
  have h1 : pullbackVF globalJ3 q = 0 := by
    apply (dιEquiv q).injective
    rw [dιEquiv_pullbackVF, h0, map_zero]
  rw [pullbackVF_globalJ3] at h1
  have h2 := congrArg Prod.snd h1
  rw [dφ_vf_snd] at h2
  exact one_ne_zero h2

private theorem isSymmetric_smul_contMDiffMap {k : ℕ} (f : C^∞⟮𝓡 2, S2; ℝ⟯) {T : 𝒯S2G k}
    (hT : T.IsSymmetric) : (f • T).IsSymmetric := by
  rw [isSymmetric_iff]; intro q σ ξ
  have h := (isSymmetric_iff (T := T)).mp hT q σ ξ
  change f q * T q (ξ ∘ σ) = f q * T q ξ
  rw [h]

/-- Global symmetric `(2, 0)`-tensor `T₁ = a₁ g* + 3 a₃ V g* - 2 a₃ J₃ ⊗ J₃` of Example 6.1. -/
def globalEx61T1 (a₁ a₃ : ℝ) : 𝒯S2G 2 :=
  a₁ • dualMetricTensor gS2Global +
    (3 * a₃) • (globalEx61Potential • dualMetricTensor gS2Global) -
    (2 * a₃) • ofVectorFieldSq globalJ3

theorem isSymmetric_globalEx61T1 (a₁ a₃ : ℝ) : (globalEx61T1 a₁ a₃).IsSymmetric :=
  (((isSymmetric_dualMetricTensor gS2Global).smul a₁).add
    ((isSymmetric_smul_contMDiffMap _ (isSymmetric_dualMetricTensor gS2Global)).smul
      (3 * a₃))).sub
    ((isSymmetric_ofVectorFieldSq globalJ3).smul (2 * a₃))

@[simp] theorem pullbackTensorS2_globalEx61T1 (a₁ a₃ : ℝ) :
    pullbackTensorS2 (globalEx61T1 a₁ a₃) =
      sphereSymmTensor1 (ex61A1Gen a₁ a₃) 0 (ex61C1Gen a₁ a₃) := by
  rw [globalEx61T1, pullbackTensorS2_sub, pullbackTensorS2_add, pullbackTensorS2_smul,
    pullbackTensorS2_smul, pullbackTensorS2_smul_contMDiffMap, pullbackTensorS2_smul,
    pullbackTensorS2_dualMetricTensor, pullbackTensorS2_ofVectorFieldSq, pullbackVF_globalJ3]
  have hpot : pullbackFn globalEx61Potential = ex61Potential := by
    ext q; rw [pullbackFn_apply, globalEx61Potential_pullback]
  rw [hpot]; apply sphere_ext_evalForms; intro b
  have hb : (fun j : Fin 2 ↦ sphereBasisForm (b j)) =
      fun j ↦ sphereBasisForm (![b 0, b 1] j) := funext fun j ↦ by fin_cases j <;> rfl
  rw [hb]; ext q
  have hdm (x y : Bool) :
      evalForms (dualMetricTensor gS2) (fun j : Fin 2 ↦ sphereBasisForm (![x, y] j)) q =
        if x = y then (if x then (Real.sin q.1.1 ^ 2)⁻¹ else 1) else 0 := by
    simpa [evalForms_apply, dualMetricTensor_apply] using dualMetric_basis_bool q x y
  have hbm (x y : Bool) : evalForms (sphereSymmTensor1 (ex61A1Gen a₁ a₃) 0 (ex61C1Gen a₁ a₃))
      (fun j : Fin 2 ↦ sphereBasisForm (![x, y] j)) q =
      match x, y with
      | false, false => ex61A1Gen a₁ a₃ q | false, true => 0
      | true, false => 0 | true, true => ex61C1Gen a₁ a₃ q := by
    rw [sphereSymmTensor1_def, evalForms_sphereSymmTensor_basis]
    cases x <;> cases y <;> rfl
  have hsin : Real.sin q.1.1 ≠ 0 := sin_ne_zero_of_mem_U_S2 q
  cases b 0 <;> cases b 1 <;>
    simp only [ContMDiffMap.coe_sub, ContMDiffMap.coe_add, ContMDiffMap.coe_smul,
      ContMDiffMap.coe_mul, ContMDiffMap.coe_zero, ContMDiffMap.coe_one, Pi.sub_apply,
      Pi.add_apply, Pi.smul_apply, Pi.mul_apply, Pi.zero_apply, Pi.one_apply, smul_eq_mul,
      evalForms_sub, evalForms_add, evalForms_smul, evalForms_smul_contMDiffMap,
      evalForms_ofVectorFieldSq, hdm false false, hdm false true, hdm true false, hdm true true,
      hbm false false, hbm false true, hbm true false, hbm true true, sphereBasisForm_false,
      sphereBasisForm_true, evalVectorField_dθ_dφ_vf, evalVectorField_dφ_dφ_vf,
      ex61Potential_apply, ex61A1Gen_apply, ex61C1Gen_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte] <;>
    · field_simp; ring

private theorem mpullback_mextDeriv_ofFunction
    (V_G : C^∞⟮𝓡 2, S2; ℝ⟯) (V_U : C^∞⟮I_S2, uS2; ℝ⟯)
    (hV : ∀ q : uS2, V_G (ιS2 q) = V_U q) :
    SmoothForm.mpullback ιS2 (contMDiff_ι_S2.of_le le_top)
        (mextDerivₗ (𝓡 2) 0 (SmoothForm.ofFunction V_G)) =
      mextDerivₗ I_S2 0 (SmoothForm.ofFunction V_U) := by
  ext q v
  have hv : v = ![v 0] := funext fun i ↦ by fin_cases i; rfl
  rw [hv]
  change (SmoothForm.mpullback ιS2 (contMDiff_ι_S2.of_le le_top)
      (mextDerivₗ (𝓡 2) 0 (SmoothForm.ofFunction V_G))).1 q ![v 0] =
    (mextDerivₗ I_S2 0 (SmoothForm.ofFunction V_U)).1 q ![v 0]
  rw [SmoothForm.mpullback_apply_one, ← SmoothForm.degreeOneEquiv_apply_apply_vec,
    ← SmoothForm.degreeOneEquiv_apply_apply_vec, SmoothForm.degreeOneEquiv_mextDeriv_ofFunction,
    SmoothForm.degreeOneEquiv_mextDeriv_ofFunction, mvfderiv_apply_eq_mfderiv_apply,
    mvfderiv_apply_eq_mfderiv_apply, ← ContinuousLinearMap.comp_apply,
    ← mfderiv_comp q (V_G.contMDiff.mdifferentiableAt (n := ∞) (by simp))
      ((contMDiff_ι_S2.of_le le_top).mdifferentiableAt (n := ∞) (by simp)),
    show (⇑V_G ∘ ιS2) = ⇑V_U from funext hV]
  rfl

theorem foulingObstruction_globalEx61 (a₁ a₃ : ℝ) :
    foulingObstruction gS2Global (globalEx61T1 a₁ a₃) =
      contractFirst (mextDerivₗ (𝓡 2) 0 (SmoothForm.ofFunction globalEx61Potential))
        (globalSphereT3 a₃) := by
  apply pullbackTensorS2_injective
  rw [pullbackTensorS2_foulingObstruction, pullbackTensorS2_globalEx61T1,
    pullbackTensorS2_contractFirst, pullbackTensorS2_globalSphereT3,
    mpullback_mextDeriv_ofFunction _ _ globalEx61Potential_pullback]
  exact foulingObstruction_ex61Gen a₁ a₃

theorem isClosed_flat_contractFirst_globalEx61 (a₁ a₃ : ℝ) :
    (flatTensorOne gS2Global
      (contractFirst (mextDerivₗ (𝓡 2) 0 (SmoothForm.ofFunction globalEx61Potential))
        (globalEx61T1 a₁ a₃))).IsClosed := by
  rw [← isClosed_mpullback_ι_S2_iff, ← flatTensorOne_pullbackTensorS2,
    pullbackTensorS2_contractFirst, mpullback_mextDeriv_ofFunction _ _ globalEx61Potential_pullback,
    pullbackTensorS2_globalEx61T1]
  exact isClosed_flat_contractFirst_ex61Gen a₁ a₃

/-- Global degree-3 polynomial fouling map of Example 6.1 on `T* S²`. -/
def globalEx61Map (T₀ : 𝔛S2G) (a₁ a₃ : ℝ) : BundleMapOverId (𝓡 2) S2 :=
  bundleMapOfTensor gS2Global (ofVectorField T₀) +
    bundleMapOfTensor gS2Global (globalEx61T1 a₁ a₃) +
    bundleMapOfTensor gS2Global (globalSphereT3 a₃)

theorem isFoulingMap_globalEx61Map_iff (T₀ : 𝔛S2G) (a₁ a₃ : ℝ) :
    IsFoulingMap (mechanicalHamiltonian gS2Global globalEx61Potential)
        (globalEx61Map T₀ a₁ a₃) ↔
      (flatVectorField gS2Global T₀).IsClosed := by
  have hsum : globalEx61Map T₀ a₁ a₃ =
      bundleMapOfTensor gS2Global (ofVectorField T₀) +
        bundleMapOfTensor gS2Global (globalEx61T1 a₁ a₃) +
        bundleMapOfTensor gS2Global (0 : 𝒯S2G 3) +
        bundleMapOfTensor gS2Global (globalSphereT3 a₃) := by
    rw [globalEx61Map, bundleMapOfTensor_zero, add_zero]
  rw [hsum, isFoulingMap_S2_global_deg3_iff _ _ (isSymmetric_globalEx61T1 a₁ a₃)
    ContravariantTensor.isSymmetric_zero (isSymmetric_globalSphereT3 a₃)]
  exact ⟨fun ⟨h0, _, _, _⟩ ↦ h0,
    fun h0 ↦ ⟨h0, rfl, ⟨a₃, rfl, foulingObstruction_globalEx61 a₁ a₃⟩,
      isClosed_flat_contractFirst_globalEx61 a₁ a₃⟩⟩

/-- Global first trace invariant `f₁ = 4 (a₁ + 2 a₃ H)` for Example 6.1 on `T* S²`. -/
def globalEx61F1 (a₁ a₃ : ℝ) (α : T*S2) : ℝ :=
  4 * (a₁ + 2 * a₃ * mechanicalHamiltonian gS2Global globalEx61Potential α)

/-- Global second trace invariant `f₂ = 4⁻¹ f₁² + 4 a₃² (H² - 2 (J₃^ℓ)²)` for Example 6.1 on
`T* S²`. -/
def globalEx61F2 (a₁ a₃ : ℝ) (α : T*S2) : ℝ :=
  4⁻¹ * globalEx61F1 a₁ a₃ α ^ 2 +
    4 * a₃ ^ 2 * (mechanicalHamiltonian gS2Global globalEx61Potential α ^ 2 -
      2 * linearFunction globalJ3 α ^ 2)

private theorem pullbackVF_eq_dθ_dφ (T₀ : 𝔛S2G) :
    pullbackVF T₀ = evalVectorField dθ (pullbackVF T₀) • dθVf +
      evalVectorField dφ (pullbackVF T₀) • dφVf := by
  ext q : 1
  refine (tangentSpace_eq_dθ_dφ q (pullbackVF T₀ q)).trans ?_
  rw [ContMDiffSection.coe_add, Pi.add_apply, ContMDiffSection.smul_apply,
    ContMDiffSection.smul_apply, evalVectorField_apply, evalVectorField_apply,
    degreeOneEquiv_dθ, degreeOneEquiv_dφ]

private theorem traceCotangentEnd_pow_one {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {JM : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold JM ∞ M]
    (T : CotangentEndField JM M) (x : M) :
    traceCotangentEnd (cotangentEndPow T 1) x = traceCotangentEnd T x :=
  (traceCotangentEnd_def (cotangentEndPow T 1) x).trans <|
    (congrArg (fun f : (TangentSpace JM x →L[ℝ] ℝ) →L[ℝ] (TangentSpace JM x →L[ℝ] ℝ) ↦
        LinearMap.trace ℝ (TangentSpace JM x →L[ℝ] ℝ) f.toLinearMap)
      (cotangentEndPow_one_apply T x)).trans (traceCotangentEnd_def T x).symm

private theorem flatVectorField_zero_S2G : flatVectorField gS2Global (0 : 𝔛S2G) = 0 := by
  apply SmoothForm.degreeOneEquiv.injective; ext x v
  rw [degreeOneEquiv_flatVectorField]; simp

private theorem ext_on_range_ι_S2_cotangent {f g : T*S2 → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (h : ∀ (q : uS2) (η : TangentSpace (𝓡 2) (ιS2 q) →L[ℝ] ℝ),
      f (TotalSpace.mk' F2G (E := fun z : S2 ↦ TangentSpace (𝓡 2) z →L[ℝ] ℝ) (ιS2 q) η) =
      g (TotalSpace.mk' F2G (E := fun z : S2 ↦ TangentSpace (𝓡 2) z →L[ℝ] ℝ) (ιS2 q) η))
    (α : T*S2) : f α = g α := by
  refine congrFun (Continuous.ext_on dense_proj_mem_range_ι_S2 hf hg ?_) α
  rintro x ⟨q, hq⟩
  obtain ⟨y, η, rfl⟩ : ∃ (y : S2) (η : TangentSpace (𝓡 2) y →L[ℝ] ℝ),
      x = TotalSpace.mk' F2G (E := fun z : S2 ↦ TangentSpace (𝓡 2) z →L[ℝ] ℝ) y η :=
    ⟨x.proj, x.2, by cases x; rfl⟩
  dsimp only at hq; subst hq
  exact h q η

private theorem globalEx61Map_dιDualEquiv (T₀ : 𝔛S2G) (a₁ a₃ : ℝ) (q : uS2)
    (η : TangentSpace (𝓡 2) (ιS2 q) →L[ℝ] ℝ) :
    dιDualEquiv q ((globalEx61Map T₀ a₁ a₃).fiberMap (TotalSpace.mk' F2G
        (E := fun y : S2 ↦ TangentSpace (𝓡 2) y →L[ℝ] ℝ) (ιS2 q) η)) =
      (ex61Map (evalVectorField dθ (pullbackVF T₀))
        (evalVectorField dφ (pullbackVF T₀)) a₁ a₃).fiberMap (TotalSpace.mk' F_S2
          (E := fun y : uS2 ↦ TangentSpace I_S2 y →L[ℝ] ℝ) q (dιDualEquiv q η)) := by
  rw [globalEx61Map, ex61Map_def]
  simp only [BundleMapOverId.add_fiberMap, map_add,
    bundleMapOfTensor_dιDualEquiv, pullbackTensorS2_ofVectorField, pullbackTensorS2_globalEx61T1,
    pullbackTensorS2_globalSphereT3, ← pullbackVF_eq_dθ_dφ]

theorem trace_foulingOperator_globalEx61Map (T₀ : 𝔛S2G) (a₁ a₃ : ℝ) (α : T*S2) :
    traceCotangentEnd (foulingOperator (globalEx61Map T₀ a₁ a₃)) α =
      globalEx61F1 a₁ a₃ α := by
  have hH := (mechanicalHamiltonian gS2Global globalEx61Potential).contMDiff.continuous
  refine ext_on_range_ι_S2_cotangent (g := globalEx61F1 a₁ a₃)
    (contMDiff_traceCotangentEnd _).continuous
    (continuous_const.mul (continuous_const.add (continuous_const.mul hH))) (fun q η ↦ ?_) α
  have h1 := trace_foulingOperator_pow_eq_of_dιDualEquiv (globalEx61Map T₀ a₁ a₃)
    (ex61Map (evalVectorField dθ (pullbackVF T₀)) (evalVectorField dφ (pullbackVF T₀)) a₁ a₃)
    (globalEx61Map_dιDualEquiv T₀ a₁ a₃) 1 q η
  rw [traceCotangentEnd_pow_one, traceCotangentEnd_pow_one] at h1
  rw [h1, trace_foulingOperator_ex61Map, ex61GenF1_apply, globalEx61F1,
    mechanicalHamiltonian_dιDualEquiv globalEx61Potential ex61Potential
      globalEx61Potential_pullback q η]

theorem trace_foulingOperator_sq_globalEx61Map (T₀ : 𝔛S2G) (a₁ a₃ : ℝ) (α : T*S2) :
    traceCotangentEnd (cotangentEndPow (foulingOperator (globalEx61Map T₀ a₁ a₃)) 2) α =
      globalEx61F2 a₁ a₃ α := by
  have hH := (mechanicalHamiltonian gS2Global globalEx61Potential).contMDiff.continuous
  have hF1 : Continuous (globalEx61F1 a₁ a₃) :=
    continuous_const.mul (continuous_const.add (continuous_const.mul hH))
  refine ext_on_range_ι_S2_cotangent (g := globalEx61F2 a₁ a₃)
    (contMDiff_traceCotangentEnd _).continuous
    ((continuous_const.mul (hF1.pow 2)).add (continuous_const.mul ((hH.pow 2).sub
      (continuous_const.mul ((linearFunction globalJ3).contMDiff.continuous.pow 2)))))
    (fun q η ↦ ?_) α
  have hp : pφ (TotalSpace.mk' F_S2 (E := fun z : uS2 ↦ TangentSpace I_S2 z →L[ℝ] ℝ) q
      (dιDualEquiv q η)) =
      linearFunction dφVf (TotalSpace.mk' F_S2
        (E := fun z : uS2 ↦ TangentSpace I_S2 z →L[ℝ] ℝ) q (dιDualEquiv q η)) := by
    rw [pφ_apply, linearFunction_apply]
  rw [trace_foulingOperator_pow_eq_of_dιDualEquiv (globalEx61Map T₀ a₁ a₃) _
      (globalEx61Map_dιDualEquiv T₀ a₁ a₃) 2 q η,
    trace_foulingOperator_sq_ex61Map, ex61GenF2_apply, ex61GenF1_apply, globalEx61F2,
    globalEx61F1,
    mechanicalHamiltonian_dιDualEquiv globalEx61Potential ex61Potential
      globalEx61Potential_pullback q η,
    linearFunction_dιDualEquiv globalJ3 q η, pullbackVF_globalJ3, hp]

theorem isFirstIntegral_globalEx61F1 (a₁ a₃ : ℝ) (α : T*S2) :
    mvfderiv I_cotS2G (globalEx61F1 a₁ a₃) α
      (hamiltonianSection (mechanicalHamiltonian gS2Global globalEx61Potential) α) = 0 := by
  have hΨ := (isFoulingMap_globalEx61Map_iff 0 a₁ a₃).mpr
    (by rw [flatVectorField_zero_S2G]; exact SmoothForm.isClosed_zero)
  have heq : traceCotangentEnd (cotangentEndPow (foulingOperator (globalEx61Map 0 a₁ a₃)) 1) =
      globalEx61F1 a₁ a₃ := funext fun z ↦
    (traceCotangentEnd_pow_one _ z).trans (trace_foulingOperator_globalEx61Map 0 a₁ a₃ z)
  simpa only [heq] using isFirstIntegral_trace_foulingOperator_pow hΨ 1 α

theorem poissonBracket_globalEx61F1_eq_zero (a₁ a₃ : ℝ) :
    (CotangentBundle.symplecticForm (𝓡 2) S2).poissonBracket
        (globalEx61F1 a₁ a₃) (mechanicalHamiltonian gS2Global globalEx61Potential) = 0 :=
  poissonBracket_S2_global_eq_zero_of_isFirstIntegral (isFirstIntegral_globalEx61F1 a₁ a₃)

theorem isFirstIntegral_globalEx61F2 (a₁ a₃ : ℝ) (α : T*S2) :
    mvfderiv I_cotS2G (globalEx61F2 a₁ a₃) α
      (hamiltonianSection (mechanicalHamiltonian gS2Global globalEx61Potential) α) = 0 := by
  have hΨ := (isFoulingMap_globalEx61Map_iff 0 a₁ a₃).mpr
    (by rw [flatVectorField_zero_S2G]; exact SmoothForm.isClosed_zero)
  have heq : traceCotangentEnd (cotangentEndPow (foulingOperator (globalEx61Map 0 a₁ a₃)) 2) =
      globalEx61F2 a₁ a₃ := funext (trace_foulingOperator_sq_globalEx61Map 0 a₁ a₃)
  simpa only [heq] using isFirstIntegral_trace_foulingOperator_pow hΨ 2 α

theorem poissonBracket_globalEx61F2_eq_zero (a₁ a₃ : ℝ) :
    (CotangentBundle.symplecticForm (𝓡 2) S2).poissonBracket
        (globalEx61F2 a₁ a₃) (mechanicalHamiltonian gS2Global globalEx61Potential) = 0 :=
  poissonBracket_S2_global_eq_zero_of_isFirstIntegral (isFirstIntegral_globalEx61F2 a₁ a₃)

/-- Open dense functional-independence locus on `T* S²` for Global Example 6.1. -/
def globalEx61IndepLocus : Set T*S2 := globalIndepLocus globalJ3

theorem isOpen_globalEx61IndepLocus : IsOpen globalEx61IndepLocus :=
  isOpen_globalIndepLocus globalJ3
theorem nonempty_globalEx61IndepLocus : globalEx61IndepLocus.Nonempty :=
  nonempty_globalIndepLocus dense_globalJ3_ne_zero
theorem dense_globalEx61IndepLocus : Dense globalEx61IndepLocus :=
  dense_globalIndepLocus dense_globalJ3_ne_zero

theorem linearIndependent_mvfderiv_globalEx61 (a₁ : ℝ) {a₃ : ℝ} (ha₃ : a₃ ≠ 0) {α : T*S2}
    (hα : α ∈ globalEx61IndepLocus) :
    LinearIndependent ℝ
      ![mvfderiv I_cotS2G (globalEx61F1 a₁ a₃) α, mvfderiv I_cotS2G (globalEx61F2 a₁ a₃) α] :=
  linearIndependent_mvfderiv_global_f1_f2 globalEx61Potential globalJ3 a₁ ha₃ hα

end GlobalExample61

/-! ### Global Example 6.2 on `S²` (`V = x₁² + x₂²`) -/

section GlobalExample62

/-- Global potential `V = x₁² + x₂²` (`1 - sin² θ cos² φ` in spherical coordinates) of Example
6.2. -/
def globalEx62Potential : C^∞⟮𝓡 2, S2; ℝ⟯ := sphereCoordFn 1 ^ 2 + sphereCoordFn 2 ^ 2

@[simp] theorem globalEx62Potential_pullback (q : uS2) :
    globalEx62Potential (ιS2 q) = ex62Potential q := by
  have hc := coe_ι_S2_components q
  simp only [globalEx62Potential, ContMDiffMap.coe_add, ContMDiffMap.coe_pow, Pi.add_apply,
    Pi.pow_apply, sphereCoordFn_apply, hc.2.1, hc.2.2, ex62Potential_apply]
  nlinarith [Real.sin_sq_add_cos_sq q.1.1, Real.sin_sq_add_cos_sq q.1.2]

/-- Global Killing vector field `J₁ = x₁ grad(x₂) - x₂ grad(x₁)` generating `x₀`-axis rotations
on `S²` (`-(sin φ ∂_θ + cot θ cos φ ∂_φ)` in spherical coordinates). -/
def globalJ1 : 𝔛S2G := sphereCoordFn 1 • sphereCoordGrad 2 - sphereCoordFn 2 • sphereCoordGrad 1

private theorem ex62J1_fst (q : uS2) : (ex62J1 q : ℝ × ℝ).1 = -Real.sin q.1.2 := by
  have h := linearFunction_ex62J1_apply (TotalSpace.mk' F_S2
    (E := fun y : uS2 ↦ TangentSpace I_S2 y →L[ℝ] ℝ) q (ContinuousLinearMap.fst ℝ ℝ ℝ))
  rw [linearFunction_apply, pθ_apply, pφ_apply] at h
  change (ex62J1 q : ℝ × ℝ).1 = -(Real.sin q.1.2 * (dθVf q : ℝ × ℝ).1 +
    Real.cos q.1.1 / Real.sin q.1.1 * Real.cos q.1.2 * (dφVf q : ℝ × ℝ).1) at h
  rw [dθ_vf_fst, dφ_vf_fst] at h; linarith

private theorem ex62J1_snd (q : uS2) :
    (ex62J1 q : ℝ × ℝ).2 = -(Real.cos q.1.1 / Real.sin q.1.1) * Real.cos q.1.2 := by
  have h := linearFunction_ex62J1_apply (TotalSpace.mk' F_S2
    (E := fun y : uS2 ↦ TangentSpace I_S2 y →L[ℝ] ℝ) q (ContinuousLinearMap.snd ℝ ℝ ℝ))
  rw [linearFunction_apply, pθ_apply, pφ_apply] at h
  change (ex62J1 q : ℝ × ℝ).2 = -(Real.sin q.1.2 * (dθVf q : ℝ × ℝ).2 +
    Real.cos q.1.1 / Real.sin q.1.1 * Real.cos q.1.2 * (dφVf q : ℝ × ℝ).2) at h
  rw [dθ_vf_snd, dφ_vf_snd] at h; linarith

@[simp] theorem pullbackVF_globalJ1 : pullbackVF globalJ1 = ex62J1 := by
  ext q : 1; apply Prod.ext
  · dsimp only [globalJ1]
    rw [pullbackVF_sub, pullbackVF_smul_contMDiffMap, pullbackVF_smul_contMDiffMap, ex62J1_fst]
    let v2 : ℝ × ℝ := pullbackVF (sphereCoordGrad 2) q
    let v1 : ℝ × ℝ := pullbackVF (sphereCoordGrad 1) q
    change (sphereCoordFn 1 (ιS2 q) • v2 - sphereCoordFn 2 (ιS2 q) • v1).1 = -Real.sin q.1.2
    rw [Prod.fst_sub, Prod.smul_fst, Prod.smul_fst, smul_eq_mul, smul_eq_mul, sphereCoordFn_apply,
      sphereCoordFn_apply, (coe_ι_S2_components q).2.1, (coe_ι_S2_components q).2.2,
      show v2.1 = -Real.sin q.1.1 from
        (pullbackVF_sphereCoordGrad 2 q).1.trans (by simp [colatUnitTheta_def]),
      show v1.1 = Real.cos q.1.1 * Real.sin q.1.2 from
        (pullbackVF_sphereCoordGrad 1 q).1.trans (by simp [colatUnitTheta_def])]
    have hsc := Real.sin_sq_add_cos_sq q.1.1
    linear_combination -Real.sin q.1.2 * hsc
  · dsimp only [globalJ1]
    rw [pullbackVF_sub, pullbackVF_smul_contMDiffMap, pullbackVF_smul_contMDiffMap, ex62J1_snd]
    let v2 : ℝ × ℝ := pullbackVF (sphereCoordGrad 2) q
    let v1 : ℝ × ℝ := pullbackVF (sphereCoordGrad 1) q
    change (sphereCoordFn 1 (ιS2 q) • v2 - sphereCoordFn 2 (ιS2 q) • v1).2 =
      -(Real.cos q.1.1 / Real.sin q.1.1) * Real.cos q.1.2
    rw [Prod.snd_sub, Prod.smul_snd, Prod.smul_snd, smul_eq_mul, smul_eq_mul, sphereCoordFn_apply,
      sphereCoordFn_apply, (coe_ι_S2_components q).2.1, (coe_ι_S2_components q).2.2,
      show v2.2 = 0 / Real.sin q.1.1 from (pullbackVF_sphereCoordGrad 2 q).2.trans
        (by simp [colatUnitPhi_def, -colatUnitPhi_eq_unitTangentPhi]),
      show v1.2 = Real.cos q.1.2 / Real.sin q.1.1 from (pullbackVF_sphereCoordGrad 1 q).2.trans
        (by simp [colatUnitPhi_def, -colatUnitPhi_eq_unitTangentPhi])]
    ring

theorem isKillingTensor_ofVectorField_globalJ1 :
    IsKillingTensor gS2Global (ofVectorField globalJ1) := by
  rw [← isKillingTensor_pullbackTensorS2_iff, pullbackTensorS2_ofVectorField, pullbackVF_globalJ1]
  let cθ : C^∞⟮I_S2, uS2; ℝ⟯ := ⟨fun q ↦ -Real.sin q.1.2, contMDiff_sin_φ.neg⟩
  let cφ : C^∞⟮I_S2, uS2; ℝ⟯ :=
    ⟨fun q ↦ -(Real.cos q.1.1 / Real.sin q.1.1) * Real.cos q.1.2,
      ((contMDiff_cos_θ.div₀ contMDiff_sin_θ sin_ne_zero_of_mem_U_S2).neg).mul contMDiff_cos_φ⟩
  have hex62 : ex62J1 = cθ • dθVf + cφ • dφVf := by
    ext q : 1; apply Prod.ext
    · rw [ex62J1_fst, ContMDiffSection.coe_add, Pi.add_apply, ContMDiffSection.smul_apply,
        ContMDiffSection.smul_apply]
      let u1 : ℝ × ℝ := dθVf q; let u2 : ℝ × ℝ := dφVf q
      change -Real.sin q.1.2 = (cθ q • u1 + cφ q • u2).1
      rw [Prod.fst_add, Prod.smul_fst, Prod.smul_fst, smul_eq_mul, smul_eq_mul,
        show u1.1 = 1 from dθ_vf_fst q, show u2.1 = 0 from dφ_vf_fst q,
        show cθ q = -Real.sin q.1.2 from rfl]
      ring
    · rw [ex62J1_snd, ContMDiffSection.coe_add, Pi.add_apply, ContMDiffSection.smul_apply,
        ContMDiffSection.smul_apply]
      let u1 : ℝ × ℝ := dθVf q; let u2 : ℝ × ℝ := dφVf q
      change -(Real.cos q.1.1 / Real.sin q.1.1) * Real.cos q.1.2 = (cθ q • u1 + cφ q • u2).2
      rw [Prod.snd_add, Prod.smul_snd, Prod.smul_snd, smul_eq_mul, smul_eq_mul,
        show u1.2 = 0 from dθ_vf_snd q, show u2.2 = 1 from dφ_vf_snd q,
        show cφ q = -(Real.cos q.1.1 / Real.sin q.1.1) * Real.cos q.1.2 from rfl]
      ring
  rw [hex62, isKillingTensor_ofVectorField_sphere_iff]
  have hθ : ∀ q : uS2, partialTheta (⇑cθ) q = 0 ∧ partialPhi (⇑cθ) q = -Real.cos q.1.2 :=
    fun q ↦ by
    have h := partials_of_hasFDerivAt (f := cθ) (F := fun p : ℝ × ℝ ↦ -Real.sin p.2)
      (fun _ ↦ rfl) (hasFDerivAt_sin_snd q.1).neg
    exact ⟨by simpa using h.1, by simpa using h.2⟩
  have hφ : ∀ q : uS2,
      partialTheta (⇑cφ) q = (Real.sin q.1.1 ^ 2)⁻¹ * Real.cos q.1.2 ∧
        partialPhi (⇑cφ) q = (Real.cos q.1.1 / Real.sin q.1.1) * Real.sin q.1.2 := fun q ↦ by
    have hsin : Real.sin q.1.1 ≠ 0 := sin_ne_zero_of_mem_U_S2 q
    have hcot := (hasFDerivAt_cot_fst hsin).neg
    have hf := (hcot.mul (hasFDerivAt_cos_snd q.1)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun p ↦ rfl)
    have h := partials_of_hasFDerivAt (f := cφ)
      (F := fun p : ℝ × ℝ ↦ -(Real.cos p.1 / Real.sin p.1) * Real.cos p.2) (fun _ ↦ rfl) hf
    exact ⟨by rw [h.1]; simp; ring, by rw [h.2]; simp⟩
  refine ⟨fun q ↦ (hθ q).1, fun q ↦ ?_, fun q ↦ ?_⟩
  · have hsin : Real.sin q.1.1 ≠ 0 := sin_ne_zero_of_mem_U_S2 q
    rw [(hφ q).1, (hθ q).2]
    change (Real.sin q.1.1 ^ 2)⁻¹ * Real.cos q.1.2 +
      (Real.cos q.1.1 / Real.sin q.1.1) * (-(Real.cos q.1.1 / Real.sin q.1.1) * Real.cos q.1.2) +
      (Real.sin q.1.1 ^ 2)⁻¹ * (-Real.cos q.1.2 - Real.sin q.1.1 * Real.cos q.1.1 *
        (-(Real.cos q.1.1 / Real.sin q.1.1) * Real.cos q.1.2)) = 0
    have hsc := Real.sin_sq_add_cos_sq q.1.1
    field_simp; nlinarith
  · rw [(hφ q).2]
    change (Real.cos q.1.1 / Real.sin q.1.1) * Real.sin q.1.2 +
      (Real.cos q.1.1 / Real.sin q.1.1) * (-Real.sin q.1.2) = 0
    ring

theorem dense_globalJ1_ne_zero : Dense {x : S2 | globalJ1 x ≠ 0} := by
  rw [dense_iff_inter_open]; intro U hU_open hU_ne
  obtain ⟨_, hyU, q, rfl⟩ := dense_range_ι_S2.inter_open_nonempty U hU_open hU_ne
  by_cases hsinφ : Real.sin q.1.2 ≠ 0
  · refine ⟨ιS2 q, hyU, fun h0 ↦ hsinφ ?_⟩
    have h1 : pullbackVF globalJ1 q = 0 :=
      (dιEquiv q).injective (by rw [dιEquiv_pullbackVF, h0, map_zero])
    rw [pullbackVF_globalJ1] at h1
    have h2 := congrArg (fun v : ℝ × ℝ ↦ v.1) (show (ex62J1 q : ℝ × ℝ) = (0 : ℝ × ℝ) from h1)
    rw [ex62J1_fst, Prod.fst_zero, neg_eq_zero] at h2; exact h2
  · have hsinφ0 : Real.sin q.1.2 = 0 := not_not.mp hsinφ
    have hq_mem : ∀ t : ℝ, (q.1.1, q.1.2 + t) ∈ uS2 := fun t ↦
      (mem_U_S2_iff (q.1.1, q.1.2 + t)).mpr ((mem_U_S2_iff q.1).mp q.2)
    let γ : ℝ → S2 := fun t ↦ ιS2 ⟨(q.1.1, q.1.2 + t), hq_mem t⟩
    have hcont_γ : Continuous γ :=
      contMDiff_ι_S2.continuous.comp
        ((continuous_const.prodMk (continuous_const.add continuous_id)).subtype_mk _)
    have hpre : γ ⁻¹' U ∈ nhds (0 : ℝ) :=
      hcont_γ.continuousAt.preimage_mem_nhds (by simpa [γ] using hU_open.mem_nhds hyU)
    obtain ⟨δ, hδ, hδ_ball⟩ := Metric.mem_nhds_iff.mp hpre
    let t₀ : ℝ := min (δ / 2) (Real.pi / 4)
    have ht₀_pos : 0 < t₀ := lt_min (half_pos hδ) (by positivity)
    have ht₀_lt : t₀ < Real.pi := lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.pi_pos])
    have ht₀_ball : t₀ ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht₀_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
    have hsin_add : Real.sin (q.1.2 + t₀) ≠ 0 := by
      rw [Real.sin_add, hsinφ0, zero_mul, zero_add]
      have hcos_ne : Real.cos q.1.2 ≠ 0 := by
        intro hc; have h1 := Real.sin_sq_add_cos_sq q.1.2; rw [hsinφ0, hc] at h1; norm_num at h1
      exact mul_ne_zero hcos_ne (Real.sin_pos_of_pos_of_lt_pi ht₀_pos ht₀_lt).ne'
    refine ⟨γ t₀, hδ_ball ht₀_ball, fun h0 ↦ hsin_add ?_⟩
    have h1 : pullbackVF globalJ1 ⟨(q.1.1, q.1.2 + t₀), hq_mem t₀⟩ = 0 :=
      (dιEquiv ⟨(q.1.1, q.1.2 + t₀), hq_mem t₀⟩).injective
        (by rw [dιEquiv_pullbackVF]; exact h0.trans (map_zero _).symm)
    rw [pullbackVF_globalJ1] at h1
    have h2 := congrArg (fun v : ℝ × ℝ ↦ v.1)
      (show (ex62J1 ⟨(q.1.1, q.1.2 + t₀), hq_mem t₀⟩ : ℝ × ℝ) = (0 : ℝ × ℝ) from h1)
    rw [ex62J1_fst, Prod.fst_zero, neg_eq_zero] at h2; exact h2

/-- Global symmetric `(2, 0)`-tensor `T₁ = a₁ g* + 3 a₃ V g* - 2 a₃ J₁ ⊗ J₁` of Example 6.2. -/
def globalEx62T1 (a₁ a₃ : ℝ) : 𝒯S2G 2 :=
  a₁ • dualMetricTensor gS2Global +
    (3 * a₃) • (globalEx62Potential • dualMetricTensor gS2Global) -
    (2 * a₃) • ofVectorFieldSq globalJ1

theorem isSymmetric_globalEx62T1 (a₁ a₃ : ℝ) : (globalEx62T1 a₁ a₃).IsSymmetric :=
  (((isSymmetric_dualMetricTensor gS2Global).smul a₁).add
    ((isSymmetric_smul_contMDiffMap _ (isSymmetric_dualMetricTensor gS2Global)).smul
      (3 * a₃))).sub
    ((isSymmetric_ofVectorFieldSq globalJ1).smul (2 * a₃))

@[simp] theorem pullbackTensorS2_globalEx62T1 (a₁ a₃ : ℝ) :
    pullbackTensorS2 (globalEx62T1 a₁ a₃) =
      sphereSymmTensor1 (ex62A1 a₁ a₃) (ex62B1 a₃) (ex62C1 a₁ a₃) := by
  rw [globalEx62T1, pullbackTensorS2_sub, pullbackTensorS2_add, pullbackTensorS2_smul,
    pullbackTensorS2_smul, pullbackTensorS2_smul_contMDiffMap, pullbackTensorS2_smul,
    pullbackTensorS2_dualMetricTensor, pullbackTensorS2_ofVectorFieldSq, pullbackVF_globalJ1]
  have hpot : pullbackFn globalEx62Potential = ex62Potential := by
    ext q; rw [pullbackFn_apply, globalEx62Potential_pullback]
  rw [hpot]; apply sphere_ext_evalForms; intro b
  have hb : (fun j : Fin 2 ↦ sphereBasisForm (b j)) =
      fun j ↦ sphereBasisForm (![b 0, b 1] j) := funext fun j ↦ by fin_cases j <;> rfl
  rw [hb]; ext q
  have hdm (x y : Bool) :
      evalForms (dualMetricTensor gS2) (fun j : Fin 2 ↦ sphereBasisForm (![x, y] j)) q =
        if x = y then (if x then (Real.sin q.1.1 ^ 2)⁻¹ else 1) else 0 := by
    simpa [evalForms_apply, dualMetricTensor_apply] using dualMetric_basis_bool q x y
  have hjθ : evalVectorField dθ ex62J1 q = -Real.sin q.1.2 := by
    rw [evalVectorField_apply, degreeOneEquiv_dθ]; exact ex62J1_fst q
  have hjφ : evalVectorField dφ ex62J1 q =
      -(Real.cos q.1.1 / Real.sin q.1.1) * Real.cos q.1.2 := by
    rw [evalVectorField_apply, degreeOneEquiv_dφ]; exact ex62J1_snd q
  have hbm (x y : Bool) : evalForms (sphereSymmTensor1 (ex62A1 a₁ a₃) (ex62B1 a₃) (ex62C1 a₁ a₃))
      (fun j : Fin 2 ↦ sphereBasisForm (![x, y] j)) q =
      match x, y with
      | false, false => ex62A1 a₁ a₃ q | false, true => ex62B1 a₃ q
      | true, false => ex62B1 a₃ q | true, true => ex62C1 a₁ a₃ q := by
    rw [sphereSymmTensor1_def, evalForms_sphereSymmTensor_basis]
    cases x <;> cases y <;> rfl
  have hsin : Real.sin q.1.1 ≠ 0 := sin_ne_zero_of_mem_U_S2 q
  have hsc := Real.sin_sq_add_cos_sq q.1.1
  cases b 0 <;> cases b 1 <;>
    simp only [ContMDiffMap.coe_sub, ContMDiffMap.coe_add, ContMDiffMap.coe_smul,
      ContMDiffMap.coe_mul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul,
      evalForms_sub, evalForms_add, evalForms_smul, evalForms_smul_contMDiffMap,
      evalForms_ofVectorFieldSq, hdm false false, hdm false true, hdm true false, hdm true true,
      hbm false false, hbm false true, hbm true false, hbm true true, sphereBasisForm_false,
      sphereBasisForm_true, hjθ, hjφ, ex62Potential_apply, ex62A1_apply, ex62B1_apply,
      ex62C1_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Bool.false_eq_true,
      Bool.true_eq_false, ↓reduceIte] <;>
    · field_simp; nlinarith

theorem foulingObstruction_globalEx62 (a₁ a₃ : ℝ) :
    foulingObstruction gS2Global (globalEx62T1 a₁ a₃) =
      contractFirst (mextDerivₗ (𝓡 2) 0 (SmoothForm.ofFunction globalEx62Potential))
        (globalSphereT3 a₃) := by
  apply pullbackTensorS2_injective
  rw [pullbackTensorS2_foulingObstruction, pullbackTensorS2_globalEx62T1,
    pullbackTensorS2_contractFirst, pullbackTensorS2_globalSphereT3,
    mpullback_mextDeriv_ofFunction _ _ globalEx62Potential_pullback]
  exact foulingObstruction_ex62 a₁ a₃

theorem isClosed_flat_contractFirst_globalEx62 (a₁ a₃ : ℝ) :
    (flatTensorOne gS2Global
      (contractFirst (mextDerivₗ (𝓡 2) 0 (SmoothForm.ofFunction globalEx62Potential))
        (globalEx62T1 a₁ a₃))).IsClosed := by
  rw [← isClosed_mpullback_ι_S2_iff, ← flatTensorOne_pullbackTensorS2,
    pullbackTensorS2_contractFirst, mpullback_mextDeriv_ofFunction _ _ globalEx62Potential_pullback,
    pullbackTensorS2_globalEx62T1]
  exact isClosed_flat_contractFirst_ex62 a₁ a₃

/-- Global degree-3 polynomial fouling map of Example 6.2 on `T* S²`. -/
def globalEx62Map (T₀ : 𝔛S2G) (a₁ a₃ : ℝ) : BundleMapOverId (𝓡 2) S2 :=
  bundleMapOfTensor gS2Global (ofVectorField T₀) +
    bundleMapOfTensor gS2Global (globalEx62T1 a₁ a₃) +
    bundleMapOfTensor gS2Global (globalSphereT3 a₃)

theorem isFoulingMap_globalEx62Map_iff (T₀ : 𝔛S2G) (a₁ a₃ : ℝ) :
    IsFoulingMap (mechanicalHamiltonian gS2Global globalEx62Potential)
        (globalEx62Map T₀ a₁ a₃) ↔
      (flatVectorField gS2Global T₀).IsClosed := by
  have hsum : globalEx62Map T₀ a₁ a₃ =
      bundleMapOfTensor gS2Global (ofVectorField T₀) +
        bundleMapOfTensor gS2Global (globalEx62T1 a₁ a₃) +
        bundleMapOfTensor gS2Global (0 : 𝒯S2G 3) +
        bundleMapOfTensor gS2Global (globalSphereT3 a₃) := by
    rw [globalEx62Map, bundleMapOfTensor_zero, add_zero]
  rw [hsum, isFoulingMap_S2_global_deg3_iff _ _ (isSymmetric_globalEx62T1 a₁ a₃)
    ContravariantTensor.isSymmetric_zero (isSymmetric_globalSphereT3 a₃)]
  exact ⟨fun ⟨h0, _, _, _⟩ ↦ h0,
    fun h0 ↦ ⟨h0, rfl, ⟨a₃, rfl, foulingObstruction_globalEx62 a₁ a₃⟩,
      isClosed_flat_contractFirst_globalEx62 a₁ a₃⟩⟩

/-- Global first trace invariant `f₁ = 4 (a₁ + 2 a₃ H)` for Example 6.2 on `T* S²`. -/
def globalEx62F1 (a₁ a₃ : ℝ) (α : T*S2) : ℝ :=
  4 * (a₁ + 2 * a₃ * mechanicalHamiltonian gS2Global globalEx62Potential α)

/-- Global second trace invariant `f₂ = 4⁻¹ f₁² + 4 a₃² (H² - 2 (J₁^ℓ)²)` for Example 6.2 on
`T* S²`. -/
def globalEx62F2 (a₁ a₃ : ℝ) (α : T*S2) : ℝ :=
  4⁻¹ * globalEx62F1 a₁ a₃ α ^ 2 +
    4 * a₃ ^ 2 * (mechanicalHamiltonian gS2Global globalEx62Potential α ^ 2 -
      2 * linearFunction globalJ1 α ^ 2)

private theorem globalEx62Map_dιDualEquiv (T₀ : 𝔛S2G) (a₁ a₃ : ℝ) (q : uS2)
    (η : TangentSpace (𝓡 2) (ιS2 q) →L[ℝ] ℝ) :
    dιDualEquiv q ((globalEx62Map T₀ a₁ a₃).fiberMap (TotalSpace.mk' F2G
        (E := fun y : S2 ↦ TangentSpace (𝓡 2) y →L[ℝ] ℝ) (ιS2 q) η)) =
      (ex62VecMap (evalVectorField dθ (pullbackVF T₀))
        (evalVectorField dφ (pullbackVF T₀)) a₁ a₃).fiberMap (TotalSpace.mk' F_S2
          (E := fun y : uS2 ↦ TangentSpace I_S2 y →L[ℝ] ℝ) q (dιDualEquiv q η)) := by
  rw [globalEx62Map, ex62VecMap_def]
  simp only [BundleMapOverId.add_fiberMap, map_add,
    bundleMapOfTensor_dιDualEquiv, pullbackTensorS2_ofVectorField, pullbackTensorS2_globalEx62T1,
    pullbackTensorS2_globalSphereT3, ← pullbackVF_eq_dθ_dφ]

theorem trace_foulingOperator_globalEx62Map (T₀ : 𝔛S2G) (a₁ a₃ : ℝ) (α : T*S2) :
    traceCotangentEnd (foulingOperator (globalEx62Map T₀ a₁ a₃)) α =
      globalEx62F1 a₁ a₃ α := by
  have hH := (mechanicalHamiltonian gS2Global globalEx62Potential).contMDiff.continuous
  refine ext_on_range_ι_S2_cotangent (g := globalEx62F1 a₁ a₃)
    (contMDiff_traceCotangentEnd _).continuous
    (continuous_const.mul (continuous_const.add (continuous_const.mul hH))) (fun q η ↦ ?_) α
  have h1 := trace_foulingOperator_pow_eq_of_dιDualEquiv (globalEx62Map T₀ a₁ a₃)
    (ex62VecMap (evalVectorField dθ (pullbackVF T₀)) (evalVectorField dφ (pullbackVF T₀)) a₁ a₃)
    (globalEx62Map_dιDualEquiv T₀ a₁ a₃) 1 q η
  rw [traceCotangentEnd_pow_one, traceCotangentEnd_pow_one] at h1
  rw [h1, trace_foulingOperator_ex62VecMap, ex62F1_apply, globalEx62F1,
    mechanicalHamiltonian_dιDualEquiv globalEx62Potential ex62Potential
      globalEx62Potential_pullback q η]
  ring

theorem trace_foulingOperator_sq_globalEx62Map (T₀ : 𝔛S2G) (a₁ a₃ : ℝ) (α : T*S2) :
    traceCotangentEnd (cotangentEndPow (foulingOperator (globalEx62Map T₀ a₁ a₃)) 2) α =
      globalEx62F2 a₁ a₃ α := by
  have hH := (mechanicalHamiltonian gS2Global globalEx62Potential).contMDiff.continuous
  have hF1 : Continuous (globalEx62F1 a₁ a₃) :=
    continuous_const.mul (continuous_const.add (continuous_const.mul hH))
  refine ext_on_range_ι_S2_cotangent (g := globalEx62F2 a₁ a₃)
    (contMDiff_traceCotangentEnd _).continuous
    ((continuous_const.mul (hF1.pow 2)).add (continuous_const.mul ((hH.pow 2).sub
      (continuous_const.mul ((linearFunction globalJ1).contMDiff.continuous.pow 2)))))
    (fun q η ↦ ?_) α
  rw [trace_foulingOperator_pow_eq_of_dιDualEquiv (globalEx62Map T₀ a₁ a₃) _
      (globalEx62Map_dιDualEquiv T₀ a₁ a₃) 2 q η,
    trace_foulingOperator_sq_ex62VecMap, ex62F2_eq_f1_sq_add_H_J1, ex62F1_apply, globalEx62F2,
    globalEx62F1,
    mechanicalHamiltonian_dιDualEquiv globalEx62Potential ex62Potential
      globalEx62Potential_pullback q η,
    linearFunction_dιDualEquiv globalJ1 q η, pullbackVF_globalJ1]
  ring

theorem isFirstIntegral_globalEx62F1 (a₁ a₃ : ℝ) (α : T*S2) :
    mvfderiv I_cotS2G (globalEx62F1 a₁ a₃) α
      (hamiltonianSection (mechanicalHamiltonian gS2Global globalEx62Potential) α) = 0 := by
  have hΨ := (isFoulingMap_globalEx62Map_iff 0 a₁ a₃).mpr
    (by rw [flatVectorField_zero_S2G]; exact SmoothForm.isClosed_zero)
  have heq : traceCotangentEnd (cotangentEndPow (foulingOperator (globalEx62Map 0 a₁ a₃)) 1) =
      globalEx62F1 a₁ a₃ := funext fun z ↦
    (traceCotangentEnd_pow_one _ z).trans (trace_foulingOperator_globalEx62Map 0 a₁ a₃ z)
  simpa only [heq] using isFirstIntegral_trace_foulingOperator_pow hΨ 1 α

theorem poissonBracket_globalEx62F1_eq_zero (a₁ a₃ : ℝ) :
    (CotangentBundle.symplecticForm (𝓡 2) S2).poissonBracket
        (globalEx62F1 a₁ a₃) (mechanicalHamiltonian gS2Global globalEx62Potential) = 0 :=
  poissonBracket_S2_global_eq_zero_of_isFirstIntegral (isFirstIntegral_globalEx62F1 a₁ a₃)

theorem isFirstIntegral_globalEx62F2 (a₁ a₃ : ℝ) (α : T*S2) :
    mvfderiv I_cotS2G (globalEx62F2 a₁ a₃) α
      (hamiltonianSection (mechanicalHamiltonian gS2Global globalEx62Potential) α) = 0 := by
  have hΨ := (isFoulingMap_globalEx62Map_iff 0 a₁ a₃).mpr
    (by rw [flatVectorField_zero_S2G]; exact SmoothForm.isClosed_zero)
  have heq : traceCotangentEnd (cotangentEndPow (foulingOperator (globalEx62Map 0 a₁ a₃)) 2) =
      globalEx62F2 a₁ a₃ := funext (trace_foulingOperator_sq_globalEx62Map 0 a₁ a₃)
  simpa only [heq] using isFirstIntegral_trace_foulingOperator_pow hΨ 2 α

theorem poissonBracket_globalEx62F2_eq_zero (a₁ a₃ : ℝ) :
    (CotangentBundle.symplecticForm (𝓡 2) S2).poissonBracket
        (globalEx62F2 a₁ a₃) (mechanicalHamiltonian gS2Global globalEx62Potential) = 0 :=
  poissonBracket_S2_global_eq_zero_of_isFirstIntegral (isFirstIntegral_globalEx62F2 a₁ a₃)

/-- Open dense functional-independence locus on `T* S²` for Global Example 6.2. -/
def globalEx62IndepLocus : Set T*S2 := globalIndepLocus globalJ1

theorem isOpen_globalEx62IndepLocus : IsOpen globalEx62IndepLocus :=
  isOpen_globalIndepLocus globalJ1
theorem nonempty_globalEx62IndepLocus : globalEx62IndepLocus.Nonempty :=
  nonempty_globalIndepLocus dense_globalJ1_ne_zero
theorem dense_globalEx62IndepLocus : Dense globalEx62IndepLocus :=
  dense_globalIndepLocus dense_globalJ1_ne_zero

theorem linearIndependent_mvfderiv_globalEx62 (a₁ : ℝ) {a₃ : ℝ} (ha₃ : a₃ ≠ 0) {α : T*S2}
    (hα : α ∈ globalEx62IndepLocus) :
    LinearIndependent ℝ
      ![mvfderiv I_cotS2G (globalEx62F1 a₁ a₃) α, mvfderiv I_cotS2G (globalEx62F2 a₁ a₃) α] :=
  linearIndependent_mvfderiv_global_f1_f2 globalEx62Potential globalJ1 a₁ ha₃ hα

end GlobalExample62
end Papers.arxiv_2607_17407
