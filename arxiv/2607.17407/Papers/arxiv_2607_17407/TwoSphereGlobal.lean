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

public import Papers.arxiv_2607_17407.TwoSphereExample62
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.VectorField
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.LocalIsometry

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Basic
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Global Round Two-Sphere `S²`: Local Isometry and Tensor Pullback

This module lifts the Section 6 local spherical-coordinate setup (`ReebCosy.tex`, lines
1227–1297, `arXiv:2607.17407v2`) from `uS2 = (0, π) × ℝ` to the global unit two-sphere
`S2 = Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1` equipped with the analytic round metric
`gS2Global` (`TauCeti.sphereRoundMetric`):

1. **Global metric, dense chart immersion, and local isometry**: `S2`, `gS2Global`, `northPole`,
   `southPole`, `coe_ι_S2`, `mem_range_ι_S2_of_ne_poles`, `dense_range_ι_S2`,
   `ι_S2_isLocalIsometry`, `dιEquiv`, `sphereCoordGrad`, and `closed_of_mpullback_ι_S2`.
2. **Global tensor pullback and naturality**: `pullbackTensorS2`, `pullbackTensorS2_injective`,
   `isSymmetric_pullbackTensorS2_iff`, `tensorProdTwo`, `ofVectorFieldSq`, `pullbackVF`, and
   naturality of `pullbackTensorS2` with `dualMetricTensor`, `symmetrize`, `tensorProdTwo`,
   `ofVectorField`, `ofVectorFieldSq`, `contractFirst`, `flatTensorOne`, `covDerivTensor`, and
   `foulingObstruction`.

Global degree 0–3 classifications on `(S², gS2Global)` live in
`Papers/arxiv_2607_17407/TwoSphereGlobalSystems.lean`, and global Examples 6.1 and 6.2 on `T* S²`
live in `Papers/arxiv_2607_17407/TwoSphereGlobalExamples.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_17407

open Bundle Filter Function Metric Set Manifold TauCeti VectorField
open SmoothForm (degreeOneEquiv degreeOneEquiv_mextDeriv_ofFunction evalVectorField
  evalVectorField_apply degreeOneEquiv_apply_apply_vec isClosed_iff_mextDerivₗ_eq_zero
  isClosed_mextDerivₗ)
open ContravariantTensor (ext_evalForms isSymmetric_iff isSymmetric_iff_evalForms
  isSymmetric_of_le_one ofMultilinearForms)
open ContMDiffSection (vectorFieldDerivation_apply_apply)
open Geometry.Sphere
open scoped ContDiff Manifold Topology

local instance instFactFinrankEuclideanSpaceThreeGlobal :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-! ### Global round `2`-sphere `S²`, dense chart range, and local isometry -/

section GlobalSphereSetup

/-- The unit `2`-sphere `S² ⊂ ℝ³` (`ReebCosy.tex`, Section 6, line 1230). -/
abbrev S2 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "I_S2" => 𝓘(ℝ, ℝ × ℝ)

/-- Global analytic round metric `g` on `S²` (`TauCeti.sphereRoundMetric`). -/
def gS2Global : Manifold.ContMDiffNondegenerateMetric (I := 𝓡 2) (M := S2) :=
  ((TauCeti.sphereRoundMetric (E := E3)).ofLE le_top).toNondegenerateMetric

theorem gS2Global_apply (x : S2) (v w : TangentSpace (𝓡 2) x) :
    gS2Global x v w =
      inner ℝ (mfderiv (𝓡 2) 𝓘(ℝ, E3) ((↑) : S2 → E3) x v)
        (mfderiv (𝓡 2) 𝓘(ℝ, E3) ((↑) : S2 → E3) x w) := by
  rw [gS2Global, Bundle.ContMDiffRiemannianMetric.toNondegenerateMetric_apply,
    Bundle.ContMDiffRiemannianMetric.ofLE_inner, TauCeti.sphereRoundMetric_inner,
    mvfderiv_apply_eq_mfderiv_apply, mvfderiv_apply_eq_mfderiv_apply]
  rfl

/-- North pole `(0, 0, 1) ∈ S²`. -/
def northPole : S2 :=
  ⟨(EuclideanSpace.equiv (Fin 3) ℝ).symm ![0, 0, 1], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_three]⟩

/-- South pole `(0, 0, -1) ∈ S²`. -/
def southPole : S2 :=
  ⟨(EuclideanSpace.equiv (Fin 3) ℝ).symm ![0, 0, -1], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_three]⟩

private def localColatEmbed (p : ℝ × ℝ) : E3 :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm (colatUnitRadial p.1 p.2)

private theorem symm_ofLp (c : Fin 3 → ℝ) (j : Fin 3) :
    ((EuclideanSpace.equiv (Fin 3) ℝ).symm c).ofLp j = c j := by rfl

private theorem norm_sq_E3 (x : E3) : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs]

private theorem norm_sq_S2 (x : S2) :
    (x : E3) 0 ^ 2 + (x : E3) 1 ^ 2 + (x : E3) 2 ^ 2 = 1 := by
  have hx : ‖(x : E3)‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
  rw [norm_sq_E3, hx, one_pow]

private theorem contMDiff_localColatEmbed :
    ContMDiff I_S2 𝓘(ℝ, E3) ∞ (fun q : uS2 ↦ localColatEmbed q.1) := by
  have hcomp : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ colatUnitRadial p.1 p.2) := by
    rw [contDiff_pi]; intro i; fin_cases i
    · simpa [colatUnitRadial_def] using
        (Real.contDiff_sin.comp contDiff_fst).mul (Real.contDiff_cos.comp contDiff_snd)
    · simpa [colatUnitRadial_def] using
        (Real.contDiff_sin.comp contDiff_fst).mul (Real.contDiff_sin.comp contDiff_snd)
    · have hc : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ Real.cos p.1) := by
        change ContDiff ℝ ∞ (Real.cos ∘ Prod.fst)
        exact Real.contDiff_cos.comp contDiff_fst
      simpa [colatUnitRadial_def] using hc
  exact ((EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp hcomp).contMDiff.comp
    contMDiff_subtype_val

private theorem mfderiv_localColatEmbed_apply (q : uS2) (u : TangentSpace I_S2 q) :
    mfderiv I_S2 𝓘(ℝ, E3) (fun y : uS2 ↦ localColatEmbed y.1) q u =
      mfderiv I_S2 𝓘(ℝ, E3) (((↑) : S2 → E3) ∘ ιS2) q u := by
  have hpi : HasFDerivAt (fun p : ℝ × ℝ ↦ colatUnitRadial p.1 p.2)
      (ContinuousLinearMap.pi fun i : Fin 3 ↦
        (colatUnitTheta q.1.1 q.1.2 i) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (Real.sin q.1.1 * colatUnitPhi q.1.2 i) • ContinuousLinearMap.snd ℝ ℝ ℝ) q.1 := by
    rw [hasFDerivAt_pi]; intro i
    have ht' := (Real.hasDerivAt_sin q.1.1).hasFDerivAt.comp q.1 (hasFDerivAt_fst (𝕜 := ℝ))
    have hc' := (Real.hasDerivAt_cos q.1.1).hasFDerivAt.comp q.1 (hasFDerivAt_fst (𝕜 := ℝ))
    have hp1 := (Real.hasDerivAt_cos q.1.2).hasFDerivAt.comp q.1 (hasFDerivAt_snd (𝕜 := ℝ))
    have hp2 := (Real.hasDerivAt_sin q.1.2).hasFDerivAt.comp q.1 (hasFDerivAt_snd (𝕜 := ℝ))
    fin_cases i
    · refine ((ht'.mul hp1).congr_fderiv ?_).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ by simp [colatUnitRadial_def])
      ext <;> simp [colatUnitTheta_def, colatUnitPhi_def, -colatUnitPhi_eq_unitTangentPhi]; ring
    · refine ((ht'.mul hp2).congr_fderiv ?_).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ by simp [colatUnitRadial_def])
      ext <;> simp [colatUnitTheta_def, colatUnitPhi_def, -colatUnitPhi_eq_unitTangentPhi]; ring
    · refine (hc'.congr_fderiv ?_).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ by simp [colatUnitRadial_def])
      ext <;> simp [colatUnitTheta_def, colatUnitPhi_def, -colatUnitPhi_eq_unitTangentPhi]
  have hdf : HasFDerivAt localColatEmbed
      ((EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap ∘L
        ContinuousLinearMap.pi fun i : Fin 3 ↦
          (colatUnitTheta q.1.1 q.1.2 i) • ContinuousLinearMap.fst ℝ ℝ ℝ +
            (Real.sin q.1.1 * colatUnitPhi q.1.2 i) • ContinuousLinearMap.snd ℝ ℝ ℝ) q.1 :=
    (EuclideanSpace.equiv (Fin 3) ℝ).symm.hasFDerivAt.comp q.1 hpi
  change mfderiv I_S2 𝓘(ℝ, E3) (localColatEmbed ∘ Subtype.val) q u = _
  rw [TauCeti.Manifold.mfderiv_comp_subtype_val_apply, mfderiv_eq_fderiv, hdf.fderiv,
    mfderiv_coe_ι_S2_apply]
  apply PiLp.ext; intro i
  let u' : ℝ × ℝ := u
  change (((EuclideanSpace.equiv (Fin 3) ℝ).symm
      (ContinuousLinearMap.pi (fun j : Fin 3 ↦
        (colatUnitTheta q.1.1 q.1.2 j) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (Real.sin q.1.1 * colatUnitPhi q.1.2 j) • ContinuousLinearMap.snd ℝ ℝ ℝ) u')).ofLp i) =
    (u'.1 • (EuclideanSpace.equiv (Fin 3) ℝ).symm (colatUnitTheta q.1.1 q.1.2) +
      (u'.2 * Real.sin q.1.1) •
        (EuclideanSpace.equiv (Fin 3) ℝ).symm (colatUnitPhi q.1.2)).ofLp i
  fin_cases i <;>
    simp [colatUnitTheta_def, PiLp.add_apply, PiLp.smul_apply] <;>
    ring

/-- Coordinate formula `(ιS2 q : E3) = (EuclideanSpace.equiv (Fin 3) ℝ).symm (colatUnitRadial
q.1.1 q.1.2)`. -/
theorem coe_ι_S2 (q : uS2) :
    (ιS2 q : E3) = (EuclideanSpace.equiv (Fin 3) ℝ).symm (colatUnitRadial q.1.1 q.1.2) := by
  have hcomp : ContMDiff I_S2 𝓘(ℝ, E3) ∞ (((↑) : S2 → E3) ∘ ιS2) :=
    contMDiff_coe_sphere.comp (contMDiff_ι_S2.of_le le_top)
  have hcoord : ∀ j : Fin 3, ∃ c : ℝ, ∀ y : uS2,
      ((ιS2 y : E3) j - (localColatEmbed y.1) j) = c := fun j ↦ by
    let f1 : C^∞⟮I_S2, uS2; ℝ⟯ :=
      ⟨fun y ↦ (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) j) ((ιS2 y : E3)),
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) j).contDiff.contMDiff.comp hcomp⟩
    let f2 : C^∞⟮I_S2, uS2; ℝ⟯ :=
      ⟨fun y ↦ (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) j) (localColatEmbed y.1),
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) j).contDiff.contMDiff.comp
          contMDiff_localColatEmbed⟩
    let fj : C^∞⟮I_S2, uS2; ℝ⟯ := f1 - f2
    have hderiv (v : (y : uS2) → TangentSpace I_S2 y) (y : uS2) :
        mvfderiv I_S2 fj y (v y) = 0 := by
      have hp_f1 : mvfderiv I_S2 f1 y (v y) = EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) j
          (mfderiv I_S2 𝓘(ℝ, E3) (((↑) : S2 → E3) ∘ ιS2) y (v y)) := by
        rw [mvfderiv_apply_eq_mfderiv_apply]
        change (mfderiv I_S2 𝓘(ℝ, ℝ)
            ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) j) ∘ (((↑) : S2 → E3) ∘ ιS2)) y)
          (v y) = _
        rw [mfderiv_comp y
          ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) j).hasFDerivAt.hasMFDerivAt.mdifferentiableAt)
          (hcomp.mdifferentiableAt (n := ∞) (by simp)),
          ContinuousLinearMap.comp_apply,
          (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) j).hasFDerivAt.hasMFDerivAt.mfderiv]
        rfl
      have hp_f2 : mvfderiv I_S2 f2 y (v y) = EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) j
          (mfderiv I_S2 𝓘(ℝ, E3) (fun z : uS2 ↦ localColatEmbed z.1) y (v y)) := by
        rw [mvfderiv_apply_eq_mfderiv_apply]
        change (mfderiv I_S2 𝓘(ℝ, ℝ)
            ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) j) ∘
              (fun z : uS2 ↦ localColatEmbed z.1)) y) (v y) = _
        rw [mfderiv_comp y
          ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) j).hasFDerivAt.hasMFDerivAt.mdifferentiableAt)
          (contMDiff_localColatEmbed.mdifferentiableAt (n := ∞) (by simp)),
          ContinuousLinearMap.comp_apply,
          (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) j).hasFDerivAt.hasMFDerivAt.mfderiv]
        rfl
      let df1 : TangentSpace I_S2 y →L[ℝ] ℝ := mfderiv I_S2 𝓘(ℝ, ℝ) (⇑f1) y
      let df2 : TangentSpace I_S2 y →L[ℝ] ℝ := mfderiv I_S2 𝓘(ℝ, ℝ) (⇑f2) y
      have hdf1 : df1 (v y) = mvfderiv I_S2 f1 y (v y) := by
        rw [mvfderiv_apply_eq_mfderiv_apply]; rfl
      have hdf2 : df2 (v y) = mvfderiv I_S2 f2 y (v y) := by
        rw [mvfderiv_apply_eq_mfderiv_apply]; rfl
      have h1 : HasMFDerivAt I_S2 𝓘(ℝ, ℝ) (⇑f1) y df1 :=
        (f1.contMDiff.mdifferentiableAt (n := ∞) (by simp) (x := y)).hasMFDerivAt
      have h2 : HasMFDerivAt I_S2 𝓘(ℝ, ℝ) (⇑f2) y df2 :=
        (f2.contMDiff.mdifferentiableAt (n := ∞) (by simp) (x := y)).hasMFDerivAt
      have hsub : (mfderiv I_S2 𝓘(ℝ, ℝ) (⇑f1 - ⇑f2) y) (v y) = (df1 - df2) (v y) :=
        DFunLike.congr_fun (h1.sub h2).mfderiv (v y)
      rw [mvfderiv_apply_eq_mfderiv_apply]
      change (mfderiv I_S2 𝓘(ℝ, ℝ) (⇑f1 - ⇑f2) y) (v y) = 0
      rw [hsub, sub_apply, hdf1, hdf2, hp_f1, hp_f2, mfderiv_localColatEmbed_apply y (v y),
        sub_self]
      rfl
    have hpt : ∀ y : uS2, partialTheta (⇑fj) y = 0 := fun y ↦ by
      rw [partialTheta_eq_vectorFieldDerivation, vectorFieldDerivation_apply_apply]
      exact hderiv (fun z ↦ dθVf z) y
    have hpf : ∀ y : uS2, partialPhi (⇑fj) y = 0 := fun y ↦ by
      rw [partialPhi_eq_vectorFieldDerivation, vectorFieldDerivation_apply_apply]
      exact hderiv (fun z ↦ dφVf z) y
    obtain ⟨c, hc⟩ :=
      (partialTheta_eq_zero_and_partialPhi_eq_zero_iff_exists_const fj).mp ⟨hpt, hpf⟩
    refine ⟨c, fun y ↦ ?_⟩
    have hy := congrFun (congrArg DFunLike.coe hc) y
    change f1 y - f2 y = (constSphere c) y at hy
    rw [constSphere_apply] at hy
    exact hy
  choose c hc using hcoord
  let cVec : E3 := (EuclideanSpace.equiv (Fin 3) ℝ).symm c
  have hadd (y : uS2) : (ιS2 y : E3) = localColatEmbed y.1 + cVec := by
    apply PiLp.ext; intro j
    have hj := hc j y
    change (ιS2 y : E3).ofLp j = (localColatEmbed y.1).ofLp j + cVec.ofLp j
    rw [symm_ofLp]; linarith
  let q₁ : uS2 := ⟨(Real.pi / 2, 0), mem_U_S2_half_pi 0⟩
  let q₂ : uS2 := ⟨(Real.pi / 2, Real.pi), mem_U_S2_half_pi Real.pi⟩
  have h1 := norm_sq_S2 (ιS2 q₁)
  have h2 := norm_sq_S2 (ιS2 q₂)
  rw [hadd q₁] at h1
  rw [hadd q₂] at h2
  have hloc1 : localColatEmbed q₁.1 = (EuclideanSpace.equiv (Fin 3) ℝ).symm ![1, 0, 0] := by
    apply PiLp.ext; intro j; fin_cases j <;> simp [localColatEmbed, colatUnitRadial_def, q₁]
  have hloc2 : localColatEmbed q₂.1 = (EuclideanSpace.equiv (Fin 3) ℝ).symm ![-1, 0, 0] := by
    apply PiLp.ext; intro j; fin_cases j <;> simp [localColatEmbed, colatUnitRadial_def, q₂]
  rw [hloc1] at h1; rw [hloc2] at h2
  have hcVec0 : cVec 0 = c 0 := symm_ofLp c 0
  have hcVec1 : cVec 1 = c 1 := symm_ofLp c 1
  have hcVec2 : cVec 2 = c 2 := symm_ofLp c 2
  have hs0 : ((EuclideanSpace.equiv (Fin 3) ℝ).symm ![1, 0, 0]) 0 = 1 := rfl
  have hs1 : ((EuclideanSpace.equiv (Fin 3) ℝ).symm ![1, 0, 0]) 1 = 0 := rfl
  have hs2 : ((EuclideanSpace.equiv (Fin 3) ℝ).symm ![1, 0, 0]) 2 = 0 := rfl
  have ht0 : ((EuclideanSpace.equiv (Fin 3) ℝ).symm ![-1, 0, 0]) 0 = -1 := rfl
  have ht1 : ((EuclideanSpace.equiv (Fin 3) ℝ).symm ![-1, 0, 0]) 1 = 0 := rfl
  have ht2 : ((EuclideanSpace.equiv (Fin 3) ℝ).symm ![-1, 0, 0]) 2 = 0 := rfl
  simp only [PiLp.add_apply] at h1 h2
  rw [hs0, hs1, hs2, hcVec0, hcVec1, hcVec2] at h1
  rw [ht0, ht1, ht2, hcVec0, hcVec1, hcVec2] at h2
  have hc0 : c 0 = 0 := by nlinarith
  have hc12 : c 1 ^ 2 + c 2 ^ 2 = 0 := by nlinarith
  have hc1 : c 1 = 0 := by nlinarith [sq_nonneg (c 2)]
  have hc2 : c 2 = 0 := by nlinarith [sq_nonneg (c 1)]
  have hcVec : cVec = 0 := by
    apply PiLp.ext; intro j; fin_cases j <;> simp [cVec, hc0, hc1, hc2]
  change (ιS2 q : E3) = localColatEmbed q.1
  rw [hadd q, hcVec, add_zero]

theorem coe_ι_S2_components (q : uS2) :
    (ιS2 q : E3) 0 = Real.sin q.1.1 * Real.cos q.1.2 ∧
      (ιS2 q : E3) 1 = Real.sin q.1.1 * Real.sin q.1.2 ∧
      (ιS2 q : E3) 2 = Real.cos q.1.1 := by
  rw [coe_ι_S2]; refine ⟨rfl, rfl, rfl⟩

/-- Every point of `S²` other than `northPole` and `southPole` lies in the range of `ιS2`. -/
theorem mem_range_ι_S2_of_ne_poles {x : S2} (hN : x ≠ northPole) (hS : x ≠ southPole) :
    x ∈ Set.range ιS2 := by
  have hsq := norm_sq_S2 x
  set x₀ : ℝ := (x : E3) 0
  set x₁ : ℝ := (x : E3) 1
  set z : ℝ := (x : E3) 2
  have hz_ne1 : z ≠ 1 := by
    intro hz1
    have hxy : x₀ ^ 2 + x₁ ^ 2 = 0 := by nlinarith
    have hx₀ : x₀ = 0 := by nlinarith [sq_nonneg x₁]
    have hx₁ : x₁ = 0 := by nlinarith [sq_nonneg x₀]
    apply hN; apply Subtype.ext; apply (EuclideanSpace.equiv (Fin 3) ℝ).injective
    ext i; fin_cases i <;> simp [northPole, x₀, x₁, z, hx₀, hx₁, hz1]
  have hz_ne_neg1 : z ≠ -1 := by
    intro hz1
    have hxy : x₀ ^ 2 + x₁ ^ 2 = 0 := by nlinarith
    have hx₀ : x₀ = 0 := by nlinarith [sq_nonneg x₁]
    have hx₁ : x₁ = 0 := by nlinarith [sq_nonneg x₀]
    apply hS; apply Subtype.ext; apply (EuclideanSpace.equiv (Fin 3) ℝ).injective
    ext i; fin_cases i <;> simp [southPole, x₀, x₁, z, hx₀, hx₁, hz1]
  have hz_lt1 : z < 1 := lt_of_le_of_ne (by nlinarith [sq_nonneg x₀, sq_nonneg x₁]) hz_ne1
  have hz_gt_neg1 : -1 < z :=
    lt_of_le_of_ne (by nlinarith [sq_nonneg x₀, sq_nonneg x₁]) hz_ne_neg1.symm
  let θ := Real.arccos z
  have hθ₀ : 0 < θ := Real.arccos_pos.mpr hz_lt1
  have hθπ : θ < Real.pi := Real.arccos_lt_pi.mpr hz_gt_neg1
  let w : ℂ := ⟨x₀, x₁⟩
  have hw_norm : ‖w‖ = Real.sin θ := by
    rw [Complex.norm_def, Complex.normSq_mk, Real.sin_arccos,
      show x₀ * x₀ + x₁ * x₁ = 1 - z ^ 2 by linarith]
  let φ := w.arg
  refine ⟨⟨(θ, φ), (mem_U_S2_iff _).mpr ⟨hθ₀, hθπ⟩⟩, ?_⟩
  apply Subtype.ext; apply PiLp.ext; intro i
  have hre : ‖w‖ * Real.cos φ = x₀ := Complex.norm_mul_cos_arg w
  have him : ‖w‖ * Real.sin φ = x₁ := Complex.norm_mul_sin_arg w
  have hcosθ : Real.cos θ = z := Real.cos_arccos hz_gt_neg1.le hz_lt1.le
  obtain ⟨hc0, hc1, hc2⟩ := coe_ι_S2_components ⟨(θ, φ), (mem_U_S2_iff _).mpr ⟨hθ₀, hθπ⟩⟩
  fin_cases i
  · simpa [hc0, ← hw_norm] using hre
  · simpa [hc1, ← hw_norm] using him
  · simpa [hc2] using hcosθ

/-- The image `ιS2 '' uS2` is dense in `S²`. -/
theorem dense_range_ι_S2 : Dense (Set.range ιS2) := by
  intro x; rw [Metric.mem_closure_iff]; intro ε hε
  by_cases hxN : x = northPole
  · subst hxN
    let δ := min (ε / 2) (1 / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
    have hδ_lt : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    let θ := Real.arcsin δ
    have hθ₀ : 0 < θ := Real.arcsin_pos.mpr hδ_pos
    have hθπ : θ < Real.pi :=
      lt_of_le_of_lt (Real.arcsin_le_pi_div_two _) (by linarith [Real.pi_pos])
    let q : uS2 := ⟨(θ, 0), (mem_U_S2_iff _).mpr ⟨hθ₀, hθπ⟩⟩
    refine ⟨ιS2 q, Set.mem_range_self _, ?_⟩
    have hcos : Real.cos θ = Real.sqrt (1 - δ ^ 2) := by simp only [θ, Real.cos_arcsin]
    obtain ⟨hc0, hc1, hc2⟩ := coe_ι_S2_components q
    have hdist_sq : dist northPole (ιS2 q) ^ 2 = 2 * (1 - Real.cos θ) := by
      rw [Subtype.dist_eq, dist_eq_norm, EuclideanSpace.norm_eq,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Fin.sum_univ_three]
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      change (0 - (ιS2 q : E3) 0) ^ 2 + (0 - (ιS2 q : E3) 1) ^ 2 +
          (1 - (ιS2 q : E3) 2) ^ 2 = 2 * (1 - Real.cos θ)
      rw [hc0, hc1, hc2]
      have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
      simp only [q, Real.cos_zero, Real.sin_zero, mul_one, mul_zero]; linarith
    have hcos_ge : 1 - δ ^ 2 ≤ Real.cos θ := by
      rw [hcos]; have h0 : 0 ≤ 1 - δ ^ 2 := by nlinarith
      exact Real.le_sqrt_of_sq_le (by nlinarith)
    have hdist_lt : dist northPole (ιS2 q) ^ 2 < ε ^ 2 := by
      rw [hdist_sq]; have hle : δ ≤ ε / 2 := min_le_left _ _; nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 hε.le hdist_lt
  · by_cases hxS : x = southPole
    · subst hxS
      let δ := min (ε / 2) (1 / 2)
      have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
      have hδ_lt : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
      let θ := Real.pi - Real.arcsin δ
      have ha₀ : 0 < Real.arcsin δ := Real.arcsin_pos.mpr hδ_pos
      have haπ : Real.arcsin δ ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
      have hθ₀ : 0 < θ := by linarith [Real.pi_pos]
      have hθπ : θ < Real.pi := by linarith
      let q : uS2 := ⟨(θ, 0), (mem_U_S2_iff _).mpr ⟨hθ₀, hθπ⟩⟩
      refine ⟨ιS2 q, Set.mem_range_self _, ?_⟩
      have hcos : Real.cos θ = -Real.sqrt (1 - δ ^ 2) := by
        simp only [θ, Real.cos_pi_sub, Real.cos_arcsin]
      obtain ⟨hc0, hc1, hc2⟩ := coe_ι_S2_components q
      have hdist_sq : dist southPole (ιS2 q) ^ 2 = 2 * (1 + Real.cos θ) := by
        rw [Subtype.dist_eq, dist_eq_norm, EuclideanSpace.norm_eq,
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Fin.sum_univ_three]
        simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
        change (0 - (ιS2 q : E3) 0) ^ 2 + (0 - (ιS2 q : E3) 1) ^ 2 +
            (-1 - (ιS2 q : E3) 2) ^ 2 = 2 * (1 + Real.cos θ)
        rw [hc0, hc1, hc2]
        have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
        simp only [q, Real.cos_zero, Real.sin_zero, mul_one, mul_zero]; linarith
      have hcos_le : Real.cos θ ≤ -(1 - δ ^ 2) := by
        rw [hcos]; have h0 : 0 ≤ 1 - δ ^ 2 := by nlinarith
        linarith [Real.le_sqrt_of_sq_le (show (1 - δ ^ 2) ^ 2 ≤ 1 - δ ^ 2 by nlinarith)]
      have hdist_lt : dist southPole (ιS2 q) ^ 2 < ε ^ 2 := by
        rw [hdist_sq]; have hle : δ ≤ ε / 2 := min_le_left _ _; nlinarith
      exact lt_of_pow_lt_pow_left₀ 2 hε.le hdist_lt
    · exact ⟨x, mem_range_ι_S2_of_ne_poles hxN hxS, by simpa using hε⟩

/-- `ιS2 : uS2 → S²` is a local isometry from `(uS2, gS2)` to `(S², gS2Global)`. -/
theorem ι_S2_isLocalIsometry : gS2.IsLocalIsometry gS2Global ιS2 where
  contMDiff := contMDiff_ι_S2.of_le le_top
  isInvertible_mfderiv q := by
    have hinj : Function.Injective (mfderiv I_S2 (𝓡 2) ιS2 q) := injective_mfderiv_ι_S2 q
    have hfin : Module.finrank ℝ (TangentSpace I_S2 q) =
        Module.finrank ℝ (TangentSpace (𝓡 2) (ιS2 q)) := by
      change Module.finrank ℝ (ℝ × ℝ) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))
      rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]
    have hsurj : Function.Surjective (mfderiv I_S2 (𝓡 2) ιS2 q) :=
      LinearMap.range_eq_top.mp <| Submodule.eq_top_of_finrank_eq <|
        (LinearEquiv.ofInjective (mfderiv I_S2 (𝓡 2) ιS2 q).toLinearMap hinj).finrank_eq.symm.trans
          hfin
    exact ⟨(LinearEquiv.ofBijective (mfderiv I_S2 (𝓡 2) ιS2 q).toLinearMap
      ⟨hinj, hsurj⟩).toContinuousLinearEquiv, rfl⟩
  apply_mfderiv q v w := by
    change gS2Global (ιS2 q) (mfderiv I_S2 (𝓡 2) ιS2 q v)
        (mfderiv I_S2 (𝓡 2) ιS2 q w) =
      gS2 q v w
    rw [gS2Global_apply, g_S2_apply]
    have hcomp : mfderiv (𝓡 2) 𝓘(ℝ, E3) ((↑) : S2 → E3) (ιS2 q) ∘L
        mfderiv I_S2 (𝓡 2) ιS2 q =
        mfderiv I_S2 𝓘(ℝ, E3) (((↑) : S2 → E3) ∘ ιS2) q :=
      (mfderiv_comp q (contMDiff_coe_sphere.mdifferentiableAt (n := ∞) (by simp))
        ((contMDiff_ι_S2.of_le le_top).mdifferentiableAt (n := ∞) (by simp))).symm
    have hcv (u : TangentSpace I_S2 q) :
        (mfderiv (𝓡 2) 𝓘(ℝ, E3) ((↑) : S2 → E3) (ιS2 q) (mfderiv I_S2 (𝓡 2) ιS2 q u) : E3) =
          (u : ℝ × ℝ).1 • (EuclideanSpace.equiv (Fin 3) ℝ).symm (colatUnitTheta q.1.1 q.1.2) +
            ((u : ℝ × ℝ).2 * Real.sin q.1.1) •
              (EuclideanSpace.equiv (Fin 3) ℝ).symm (colatUnitPhi q.1.2) := by
      rw [← ContinuousLinearMap.comp_apply, hcomp, mfderiv_coe_ι_S2_apply]
    let u1 : E3 :=
      mfderiv (𝓡 2) 𝓘(ℝ, E3) ((↑) : S2 → E3) (ιS2 q) (mfderiv I_S2 (𝓡 2) ιS2 q v)
    let u2 : E3 :=
      mfderiv (𝓡 2) 𝓘(ℝ, E3) ((↑) : S2 → E3) (ιS2 q) (mfderiv I_S2 (𝓡 2) ιS2 q w)
    change inner ℝ u1 u2 = _
    rw [show u1 = _ from hcv v, show u2 = _ from hcv w, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, symm_ofLp, colatUnitTheta_def, colatUnitPhi_def, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, Fin.succ_zero_eq_one]
    have hsc1 : Real.sin q.1.1 ^ 2 + Real.cos q.1.1 ^ 2 = 1 := Real.sin_sq_add_cos_sq _
    have hsc2 : Real.sin q.1.2 ^ 2 + Real.cos q.1.2 ^ 2 = 1 := Real.sin_sq_add_cos_sq _
    linear_combination
      (v.1 * w.1 * Real.cos q.1.1 ^ 2 + v.2 * w.2 * Real.sin q.1.1 ^ 2) * hsc2 +
        (v.1 * w.1) * hsc1

/-- Differential equivalence `T_q uS2 ≃L[ℝ] T_{ιS2 q} S²` induced by `ιS2`. -/
def dιEquiv (q : uS2) :
    TangentSpace I_S2 q ≃L[ℝ] TangentSpace (𝓡 2) (ιS2 q) :=
  (ι_S2_isLocalIsometry.isInvertible_mfderiv q).choose

theorem dιEquiv_apply (q : uS2) (v : TangentSpace I_S2 q) :
    dιEquiv q v = mfderiv I_S2 (𝓡 2) ιS2 q v :=
  DFunLike.congr_fun (ι_S2_isLocalIsometry.isInvertible_mfderiv q).choose_spec v

@[simp] theorem mfderiv_ι_S2_dιEquiv_symm (q : uS2) (w : TangentSpace (𝓡 2) (ιS2 q)) :
    mfderiv I_S2 (𝓡 2) ιS2 q ((dιEquiv q).symm w) = w := by
  rw [← dιEquiv_apply, (dιEquiv q).apply_symm_apply]

end GlobalSphereSetup

/-! ### Ambient coordinate spanning forms, closedness criterion, and tensor pullback -/

section TensorPullback

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "I_S2" => 𝓘(ℝ, ℝ × ℝ)
local notation "𝔛S2" =>
  Cₛ^∞⟮I_S2; ℝ × ℝ, (TangentSpace I_S2 : uS2 → Type _)⟯
local notation "𝔛S2G" =>
  Cₛ^∞⟮𝓡 2; EuclideanSpace ℝ (Fin 2), (TangentSpace (𝓡 2) : S2 → Type _)⟯
local notation "Ω¹S2" => SmoothForm I_S2 uS2 ℝ 1
local notation "Ω¹S2G" => SmoothForm (𝓡 2) S2 ℝ 1
local notation "𝒯S2" => ContravariantTensor I_S2 uS2
local notation "𝒯S2G" => ContravariantTensor (𝓡 2) S2

/-- Global smooth coordinate function `x_j : S² → ℝ` (`j = 0, 1, 2`). -/
def sphereCoordFn (j : Fin 3) : C^∞⟮𝓡 2, S2; ℝ⟯ :=
  ⟨fun x ↦ (x : E3) j, (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) j).contDiff.contMDiff.comp
    contMDiff_coe_sphere⟩

@[simp] theorem sphereCoordFn_apply (j : Fin 3) (x : S2) :
    sphereCoordFn j x = (x : E3) j := by rfl

/-- Global coordinate `1`-form `dx_j` on `S²`. -/
def sphereCoordForm (j : Fin 3) : Ω¹S2G :=
  mextDerivₗ (𝓡 2) 0 (SmoothForm.ofFunction (sphereCoordFn j))

theorem degreeOneEquiv_sphereCoordForm (j : Fin 3) (x : S2)
    (v : TangentSpace (𝓡 2) x) :
    degreeOneEquiv (sphereCoordForm j) x v =
      EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) j
        (mfderiv (𝓡 2) 𝓘(ℝ, E3) ((↑) : S2 → E3) x v) := by
  rw [sphereCoordForm, degreeOneEquiv_mextDeriv_ofFunction, mvfderiv_apply_eq_mfderiv_apply]
  have h : ⇑(sphereCoordFn j) = (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) j) ∘
      ((↑) : S2 → E3) := funext fun y ↦ sphereCoordFn_apply j y
  rw [h, mfderiv_comp x
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) j).hasFDerivAt.hasMFDerivAt.mdifferentiableAt)
    (contMDiff_coe_sphere.mdifferentiableAt (n := ∞) (by simp)),
    ContinuousLinearMap.comp_apply,
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) j).hasFDerivAt.hasMFDerivAt.mfderiv]
  rfl

/-- Global gradient vector field `grad(x_j) = ♯(dx_j)` on `S²`. -/
def sphereCoordGrad (j : Fin 3) : 𝔛S2G :=
  sharpOneForm gS2Global (sphereCoordForm j)

theorem sphereCoordGrad_def (j : Fin 3) :
    sphereCoordGrad j = sharpOneForm gS2Global (sphereCoordForm j) := by rfl

private theorem tangent_eq_sum_sphereCoordGrad (x : S2) (w : TangentSpace (𝓡 2) x) :
    w = ∑ j : Fin 3, EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) j
        (mfderiv (𝓡 2) 𝓘(ℝ, E3) ((↑) : S2 → E3) x w) • sphereCoordGrad j x := by
  apply (gS2Global.isInvertible x).injective
  ext v
  rw [map_sum, sum_apply]
  have hterm (j : Fin 3) :
      (gS2Global x (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) j
          (mfderiv (𝓡 2) 𝓘(ℝ, E3) ((↑) : S2 → E3) x w) • sphereCoordGrad j x)) v =
        EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) j
          (mfderiv (𝓡 2) 𝓘(ℝ, E3) ((↑) : S2 → E3) x w) *
        EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) j
          (mfderiv (𝓡 2) 𝓘(ℝ, E3) ((↑) : S2 → E3) x v) := by
    rw [map_smul, smul_apply, smul_eq_mul]
    congr 1
    rw [sphereCoordGrad, ← degreeOneEquiv_flatVectorField gS2Global,
      flatVectorField_sharpOneForm, degreeOneEquiv_sphereCoordForm]
  simp_rw [hterm]
  change gS2Global x w v = _
  rw [gS2Global_apply]
  let u1 : E3 := mfderiv (𝓡 2) 𝓘(ℝ, E3) ((↑) : S2 → E3) x w
  let u2 : E3 := mfderiv (𝓡 2) 𝓘(ℝ, E3) ((↑) : S2 → E3) x v
  change inner ℝ u1 u2 = ∑ j : Fin 3, u1.ofLp j * u2.ofLp j
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, Fin.sum_univ_three]
  ring

private theorem degreeOneEquiv_mpullback_apply {E₁ H₁ M₁ E₂ H₂ M₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁]
    {I₁ : ModelWithCorners ℝ E₁ H₁} [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ 2 M₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
    {I₂ : ModelWithCorners ℝ E₂ H₂} [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ 2 M₂]
    (f : M₁ → M₂) (hf : ContMDiff I₁ I₂ ∞ f) (α : SmoothForm I₂ M₂ ℝ 1) (x : M₁)
    (v : TangentSpace I₁ x) :
    degreeOneEquiv (SmoothForm.mpullback f hf α) x v =
      degreeOneEquiv α (f x) (mfderiv I₁ I₂ f x v) := by
  rw [SmoothForm.degreeOneEquiv_apply_apply_vec, SmoothForm.mpullback_apply_one,
    ← SmoothForm.degreeOneEquiv_apply_apply_vec]

/-- Pullback of a smooth vector field `X : 𝔛(S²)` along the local isometry `ιS2 : uS2 → S²`. -/
def pullbackVF (X : 𝔛S2G) : 𝔛S2 :=
  sharpOneForm gS2 (SmoothForm.mpullback ιS2 (contMDiff_ι_S2.of_le le_top)
    (flatVectorField gS2Global X))

@[simp] theorem dιEquiv_pullbackVF (X : 𝔛S2G) (q : uS2) :
    dιEquiv q (pullbackVF X q) = X (ιS2 q) := by
  apply (gS2Global.isInvertible (ιS2 q)).injective
  ext w
  obtain ⟨v, hv⟩ := (dιEquiv q).surjective w
  subst hv
  rw [dιEquiv_apply, dιEquiv_apply, ι_S2_isLocalIsometry.apply_mfderiv]
  rw [pullbackVF, ← degreeOneEquiv_flatVectorField gS2, flatVectorField_sharpOneForm,
    degreeOneEquiv_mpullback_apply, degreeOneEquiv_flatVectorField]

@[simp] theorem mfderiv_ι_S2_pullbackVF (X : 𝔛S2G) (q : uS2) :
    mfderiv I_S2 (𝓡 2) ιS2 q (pullbackVF X q) = X (ιS2 q) := by
  simpa [dιEquiv_apply] using dιEquiv_pullbackVF X q

theorem pullbackVF_eq_mpullback (X : 𝔛S2G) (q : uS2) :
    pullbackVF X q = VectorField.mpullback I_S2 (𝓡 2) ιS2 X q := by
  apply (dιEquiv q).injective
  rw [dιEquiv_pullbackVF, dιEquiv_apply, ι_S2_isLocalIsometry.mfderiv_apply_mpullback]

theorem evalVectorField_mpullback_pullbackVF (α : Ω¹S2G) (X : 𝔛S2G) (q : uS2) :
    evalVectorField (SmoothForm.mpullback ιS2 (contMDiff_ι_S2.of_le le_top) α) (pullbackVF X) q =
      evalVectorField α X (ιS2 q) := by
  rw [evalVectorField_apply, degreeOneEquiv_mpullback_apply, mfderiv_ι_S2_pullbackVF,
    ← evalVectorField_apply]

@[simp] theorem pullbackVF_sharpOneForm (α : Ω¹S2G) :
    pullbackVF (sharpOneForm gS2Global α) =
      sharpOneForm gS2 (SmoothForm.mpullback ιS2 (contMDiff_ι_S2.of_le le_top) α) := by
  rw [pullbackVF, flatVectorField_sharpOneForm]

@[simp] theorem flatVectorField_pullbackVF (X : 𝔛S2G) :
    flatVectorField gS2 (pullbackVF X) =
      SmoothForm.mpullback ιS2 (contMDiff_ι_S2.of_le le_top) (flatVectorField gS2Global X) := by
  rw [pullbackVF, flatVectorField_sharpOneForm]

private theorem alt2_sum3_first {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (dβ : E [⋀^Fin 2]→L[ℝ] ℝ) (c : Fin 3 → ℝ) (u : Fin 3 → E) (w : E) :
    dβ ![∑ j : Fin 3, c j • u j, w] = ∑ j : Fin 3, c j * dβ ![u j, w] := by
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  have ha (a b z : E) : dβ ![a + b, z] = dβ ![a, z] + dβ ![b, z] := by
    rw [show ![a + b, z] = Function.update ![a, z] 0 (a + b) from by ext j; fin_cases j <;> rfl,
      dβ.map_update_add]
    congr 1 <;> congr 1 <;> ext j <;> fin_cases j <;> rfl
  have hs (r : ℝ) (a z : E) : dβ ![r • a, z] = r * dβ ![a, z] := by
    rw [show ![r • a, z] = Function.update ![a, z] 0 (r • a) from by ext j; fin_cases j <;> rfl,
      dβ.map_update_smul, smul_eq_mul]
    congr 2; ext j; fin_cases j <;> rfl
  rw [show ![c 0 • u 0 + c 1 • u 1 + c 2 • u 2, w] =
      ![(c 0 • u 0 + c 1 • u 1) + c 2 • u 2, w] from rfl]
  rw [ha, ha, hs, hs, hs]

private theorem alt2_sum3_second {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (dβ : E [⋀^Fin 2]→L[ℝ] ℝ) (c : Fin 3 → ℝ) (z : E) (u : Fin 3 → E) :
    dβ ![z, ∑ j : Fin 3, c j • u j] = ∑ j : Fin 3, c j * dβ ![z, u j] := by
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  have ha (z a b : E) : dβ ![z, a + b] = dβ ![z, a] + dβ ![z, b] := by
    rw [show ![z, a + b] = Function.update ![z, a] 1 (a + b) from by ext j; fin_cases j <;> rfl,
      dβ.map_update_add]
    congr 1 <;> congr 1 <;> ext j <;> fin_cases j <;> rfl
  have hs (r : ℝ) (z a : E) : dβ ![z, r • a] = r * dβ ![z, a] := by
    rw [show ![z, r • a] = Function.update ![z, a] 1 (r • a) from by ext j; fin_cases j <;> rfl,
      dβ.map_update_smul, smul_eq_mul]
    congr 2; ext j; fin_cases j <;> rfl
  rw [show ![z, c 0 • u 0 + c 1 • u 1 + c 2 • u 2] =
      ![z, (c 0 • u 0 + c 1 • u 1) + c 2 • u 2] from rfl]
  rw [ha, ha, hs, hs, hs]

/-- A smooth `1`-form on `S²` is closed if and only if its pullback along `ιS2` is closed on
`uS2`. -/
theorem closed_of_mpullback_ι_S2 {β : Ω¹S2G}
    (hβ : (SmoothForm.mpullback ιS2 (contMDiff_ι_S2.of_le le_top) β).IsClosed) :
    β.IsClosed := by
  rw [isClosed_iff_mextDerivₗ_eq_zero] at hβ ⊢
  ext x v
  have hvis (j k : Fin 3) (y : S2) :
      (mextDerivₗ (𝓡 2) 1 β).1 y ![sphereCoordGrad j y, sphereCoordGrad k y] = 0 := by
    let φjk : C^∞⟮𝓡 2, S2; ℝ⟯ :=
      SmoothForm.evalVectorField ((mextDerivₗ (𝓡 2) 1 β).interior (sphereCoordGrad j))
        (sphereCoordGrad k)
    have hcont : Continuous (⇑φjk) := φjk.contMDiff.continuous
    have heq : (⇑φjk) = 0 := by
      refine Continuous.ext_on dense_range_ι_S2 hcont continuous_const ?_
      rintro y ⟨q, rfl⟩
      simp only [φjk, SmoothForm.evalVectorField_apply,
        SmoothForm.degreeOneEquiv_apply_apply_vec, SmoothForm.interior_apply, Pi.zero_apply]
      have h0 : mextDeriv (SmoothForm.mpullback ιS2 (contMDiff_ι_S2.of_le le_top) β).1 q
          ![pullbackVF (sphereCoordGrad j) q, pullbackVF (sphereCoordGrad k) q] = 0 := by
        have hm := congrArg (fun f ↦ f.1 q
          ![pullbackVF (sphereCoordGrad j) q, pullbackVF (sphereCoordGrad k) q]) hβ
        simpa using hm
      rw [SmoothForm.mextDeriv_mpullback_apply_two ιS2 (contMDiff_ι_S2.of_le le_top) β q] at h0
      simp only [mfderiv_ι_S2_pullbackVF] at h0
      rw [mextDerivₗ_apply]
      exact h0
    have hval := congrFun heq y
    simp only [φjk, SmoothForm.evalVectorField_apply, SmoothForm.degreeOneEquiv_apply_apply_vec,
      SmoothForm.interior_apply, Pi.zero_apply] at hval
    exact hval
  have hv : v = ![v 0, v 1] := funext fun i ↦ by fin_cases i <;> rfl
  rw [hv, tangent_eq_sum_sphereCoordGrad x (v 0), tangent_eq_sum_sphereCoordGrad x (v 1)]
  let dβ : TangentSpace (𝓡 2) x [⋀^Fin 2]→L[ℝ] ℝ := (mextDerivₗ (𝓡 2) 1 β).1 x
  change dβ ![∑ j : Fin 3, _, ∑ k : Fin 3, _] = 0
  rw [alt2_sum3_first dβ]
  refine Finset.sum_eq_zero fun j _ ↦ mul_eq_zero_of_right _ ?_
  rw [alt2_sum3_second dβ]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [show dβ ![sphereCoordGrad j x, sphereCoordGrad k x] = 0 from hvis j k x, mul_zero]

theorem isClosed_mpullback_ι_S2_iff {β : Ω¹S2G} :
    (SmoothForm.mpullback ιS2 (contMDiff_ι_S2.of_le le_top) β).IsClosed ↔ β.IsClosed :=
  ⟨closed_of_mpullback_ι_S2, fun h ↦ h.mpullback ιS2 (contMDiff_ι_S2.of_le le_top)⟩

private def pullbackCoordForm (j : Fin 3) : Ω¹S2 :=
  SmoothForm.mpullback ιS2 (contMDiff_ι_S2.of_le le_top) (sphereCoordForm j)

private theorem degreeOneEquiv_pullbackCoordForm (j : Fin 3) (q : uS2)
    (v : TangentSpace I_S2 q) :
    degreeOneEquiv (pullbackCoordForm j) q v =
      EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) j
        (mfderiv I_S2 𝓘(ℝ, E3) (((↑) : S2 → E3) ∘ ιS2) q v) := by
  rw [pullbackCoordForm, degreeOneEquiv_mpullback_apply, degreeOneEquiv_sphereCoordForm]
  have hcomp := mfderiv_comp q (contMDiff_coe_sphere.mdifferentiableAt (n := ∞) (by simp))
    ((contMDiff_ι_S2.of_le le_top).mdifferentiableAt (n := ∞) (by simp))
  exact congrArg (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) j) (DFunLike.congr_fun hcomp.symm v)

private def ambientCoeff (α : Ω¹S2) (j : Fin 3) : C^∞⟮I_S2, uS2; ℝ⟯ :=
  ⟨fun q ↦ EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) j
      (mfderiv I_S2 𝓘(ℝ, E3) (((↑) : S2 → E3) ∘ ιS2) q (sharpOneForm gS2 α q)), by
    let Y := sharpOneForm gS2 α
    have hY1_eq : (fun q : uS2 ↦ (Y q).1) = evalVectorField α dθVf := by
      ext q
      have hg : gS2 q (Y q) (dθVf q) = evalVectorField α dθVf q := by
        rw [← degreeOneEquiv_flatVectorField gS2, flatVectorField_sharpOneForm,
          evalVectorField_apply]
      rw [g_S2_apply, dθ_vf_fst, dθ_vf_snd] at hg
      linarith
    have hY2_eq : (fun q : uS2 ↦ (Y q).2) = fun q ↦ invSinSq q * evalVectorField α dφVf q := by
      ext q
      have hg : gS2 q (Y q) (dφVf q) = evalVectorField α dφVf q := by
        rw [← degreeOneEquiv_flatVectorField gS2, flatVectorField_sharpOneForm,
          evalVectorField_apply]
      rw [g_S2_apply, dφ_vf_fst, dφ_vf_snd] at hg
      have hsin : Real.sin q.1.1 ^ 2 ≠ 0 := pow_ne_zero 2 (sin_ne_zero_of_mem_U_S2 q)
      rw [invSinSq_apply]
      have hdiv : (Y q).2 = evalVectorField α dφVf q / Real.sin q.1.1 ^ 2 := by
        rw [eq_div_iff hsin]; linarith [hg]
      rw [hdiv, inv_mul_eq_div]
    have hY1 : ContMDiff I_S2 𝓘(ℝ, ℝ) ∞ (fun q : uS2 ↦ (Y q).1) := by
      rw [hY1_eq]; exact (evalVectorField α dθVf).contMDiff
    have hY2 : ContMDiff I_S2 𝓘(ℝ, ℝ) ∞ (fun q : uS2 ↦ (Y q).2) := by
      rw [hY2_eq]; exact invSinSq.contMDiff.mul (evalVectorField α dφVf).contMDiff
    have hfun : (fun q : uS2 ↦ EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) j
        (mfderiv I_S2 𝓘(ℝ, E3) (((↑) : S2 → E3) ∘ ιS2) q (Y q))) =
        fun q ↦ (Y q).1 * colatUnitTheta q.1.1 q.1.2 j +
          ((Y q).2 * Real.sin q.1.1) * colatUnitPhi q.1.2 j := by
      ext q; rw [mfderiv_coe_ι_S2_apply]; simp
    rw [hfun]
    have hc1 : ContMDiff I_S2 𝓘(ℝ, ℝ) ∞ (fun q : uS2 ↦ colatUnitTheta q.1.1 q.1.2 j) := by
      fin_cases j
      · simp only [Fin.zero_eta, Fin.isValue, colatUnitTheta_def, Matrix.cons_val_zero]
        exact contMDiff_cos_θ.mul contMDiff_cos_φ
      · simp only [Fin.mk_one, Fin.isValue, colatUnitTheta_def, Matrix.cons_val_one]
        exact contMDiff_cos_θ.mul contMDiff_sin_φ
      · simp only [Fin.reduceFinMk, Fin.isValue, colatUnitTheta_def, Matrix.cons_val_two]
        exact contMDiff_sin_θ.neg
    have hc2 : ContMDiff I_S2 𝓘(ℝ, ℝ) ∞ (fun q : uS2 ↦ colatUnitPhi q.1.2 j) := by
      fin_cases j
      · simp only [Fin.zero_eta, Fin.isValue, colatUnitPhi_def, Matrix.cons_val_zero]
        exact contMDiff_sin_φ.neg
      · simp only [Fin.mk_one, Fin.isValue, colatUnitPhi_def, Matrix.cons_val_one]
        exact contMDiff_cos_φ
      · simp only [Fin.reduceFinMk, Fin.isValue, colatUnitPhi_def, Matrix.cons_val_two]
        exact contMDiff_const
    exact (hY1.mul hc1).add ((hY2.mul contMDiff_sin_θ).mul hc2)⟩

private theorem degreeOneEquiv_sum_apply {ι : Type*} (s : Finset ι) (F : ι → Ω¹S2)
    (q : uS2) (v : TangentSpace I_S2 q) :
    degreeOneEquiv (∑ j ∈ s, F j) q v = ∑ j ∈ s, degreeOneEquiv (F j) q v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, map_add, ContMDiffSection.coe_add, Pi.add_apply,
      add_apply, Finset.sum_insert ha, ih]

private theorem oneForm_eq_sum_pullbackCoordForm (α : Ω¹S2) :
    α = ∑ j : Fin 3, ambientCoeff α j • pullbackCoordForm j := by
  apply SmoothForm.degreeOneEquiv.injective
  ext q v
  rw [degreeOneEquiv_sum_apply]
  have hterm (j : Fin 3) :
      degreeOneEquiv (ambientCoeff α j • pullbackCoordForm j) q v =
        ambientCoeff α j q * degreeOneEquiv (pullbackCoordForm j) q v := by
    rw [SmoothForm.degreeOneEquiv_smul_contMDiffMap, ContMDiffSection.smul_apply, smul_apply,
      smul_eq_mul]
  simp_rw [hterm, degreeOneEquiv_pullbackCoordForm]
  change _ = ∑ j : Fin 3, EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) j
      (mfderiv I_S2 𝓘(ℝ, E3) (((↑) : S2 → E3) ∘ ιS2) q (sharpOneForm gS2 α q)) *
    EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) j
      (mfderiv I_S2 𝓘(ℝ, E3) (((↑) : S2 → E3) ∘ ιS2) q v)
  have hcomp : mfderiv (𝓡 2) 𝓘(ℝ, E3) ((↑) : S2 → E3) (ιS2 q) ∘L
      mfderiv I_S2 (𝓡 2) ιS2 q =
      mfderiv I_S2 𝓘(ℝ, E3) (((↑) : S2 → E3) ∘ ιS2) q :=
    (mfderiv_comp q (contMDiff_coe_sphere.mdifferentiableAt (n := ∞) (by simp))
      ((contMDiff_ι_S2.of_le le_top).mdifferentiableAt (n := ∞) (by simp))).symm
  let u1 : E3 := mfderiv I_S2 𝓘(ℝ, E3) (((↑) : S2 → E3) ∘ ιS2) q (sharpOneForm gS2 α q)
  let u2 : E3 := mfderiv I_S2 𝓘(ℝ, E3) (((↑) : S2 → E3) ∘ ιS2) q v
  have hg : inner ℝ u1 u2 = gS2 q (sharpOneForm gS2 α q) v := by
    have h0 := ι_S2_isLocalIsometry.apply_mfderiv q (sharpOneForm gS2 α q) v
    rw [gS2Global_apply] at h0
    have hu1 : (u1 : E3) = mfderiv (𝓡 2) 𝓘(ℝ, E3) ((↑) : S2 → E3) (ιS2 q)
        (mfderiv I_S2 (𝓡 2) ιS2 q (sharpOneForm gS2 α q)) :=
      (DFunLike.congr_fun hcomp (sharpOneForm gS2 α q)).symm
    have hu2 : (u2 : E3) = mfderiv (𝓡 2) 𝓘(ℝ, E3) ((↑) : S2 → E3) (ιS2 q)
        (mfderiv I_S2 (𝓡 2) ιS2 q v) :=
      (DFunLike.congr_fun hcomp v).symm
    rw [hu1, hu2]
    exact h0
  rw [EuclideanSpace.inner_eq_star_dotProduct] at hg
  simp only [star_trivial, dotProduct, Fin.sum_univ_three] at hg
  have hdeg : degreeOneEquiv α q v = gS2 q (sharpOneForm gS2 α q) v := by
    rw [← degreeOneEquiv_flatVectorField gS2, flatVectorField_sharpOneForm]
  change degreeOneEquiv α q v = ∑ j : Fin 3, u1.ofLp j * u2.ofLp j
  rw [Fin.sum_univ_three]
  linarith [hg, hdeg]

private theorem contMDiffMap_prod_apply {ι : Type*} (s : Finset ι)
    (F : ι → C^∞⟮I_S2, uS2; ℝ⟯) (q : uS2) :
    (∏ i ∈ s, F i) q = ∏ i ∈ s, F i q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.prod_insert ha, ih]

private theorem evalForms_eq_sum_ambientCoeff {k : ℕ} (T : 𝒯S2 k) (α : Fin k → Ω¹S2) :
    evalForms T α =
      ∑ f : Fin k → Fin 3, (∏ i : Fin k, ambientCoeff (α i) (f i)) *
        evalForms T (fun i ↦ pullbackCoordForm (f i)) := by
  ext q
  simp only [evalForms_apply, ContMDiffMap.coe_sum, Finset.sum_apply, ContMDiffMap.coe_mul,
    Pi.mul_apply, contMDiffMap_prod_apply]
  have hslot (i : Fin k) :
      degreeOneEquiv (α i) q =
        ∑ j : Fin 3, ambientCoeff (α i) j q • degreeOneEquiv (pullbackCoordForm j) q := by
    ext v
    have h1 := congrArg (fun (η : Ω¹S2) ↦ degreeOneEquiv η q v)
      (oneForm_eq_sum_pullbackCoordForm (α i))
    rw [degreeOneEquiv_sum_apply] at h1
    have hsum : (∑ j : Fin 3,
        ambientCoeff (α i) j q • degreeOneEquiv (pullbackCoordForm j) q) v =
        ∑ j : Fin 3,
          ambientCoeff (α i) j q * degreeOneEquiv (pullbackCoordForm j) q v := by
      simp
    rw [hsum, h1]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [SmoothForm.degreeOneEquiv_smul_contMDiffMap, ContMDiffSection.smul_apply, smul_apply,
      smul_eq_mul]
  have hfun : (fun i : Fin k ↦ degreeOneEquiv (α i) q) =
      fun i : Fin k ↦ ∑ j : Fin 3,
        ambientCoeff (α i) j q • degreeOneEquiv (pullbackCoordForm j) q :=
    funext hslot
  rw [hfun, ContinuousMultilinearMap.map_sum_finset]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [ContinuousMultilinearMap.map_smul_univ, smul_eq_mul]

theorem evalForms_eq_of_evalForms_mpullback {k : ℕ} {S T : 𝒯S2 k}
    (h : ∀ β : Fin k → Ω¹S2G,
      evalForms S (fun i ↦ SmoothForm.mpullback ιS2 (contMDiff_ι_S2.of_le le_top) (β i)) =
      evalForms T (fun i ↦ SmoothForm.mpullback ιS2 (contMDiff_ι_S2.of_le le_top) (β i))) :
    S = T := by
  rw [ext_evalForms]; intro α
  rw [evalForms_eq_sum_ambientCoeff S α, evalForms_eq_sum_ambientCoeff T α]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  simp_rw [pullbackCoordForm]
  rw [h (fun i ↦ sphereCoordForm (f i))]

private def pullbackTensorS2At {k : ℕ} (T : 𝒯S2G k) (q : uS2) :
    ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ TangentSpace I_S2 q →L[ℝ] ℝ) ℝ :=
  let M : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ TangentSpace I_S2 q →L[ℝ] ℝ) ℝ :=
    { toFun := fun ξ ↦ T (ιS2 q) (fun i ↦ (ξ i).comp (dιEquiv q).symm.toContinuousLinearMap)
      map_update_add' := fun {inst} ξ i η₁ η₂ ↦ by
        cases Subsingleton.elim inst (instDecidableEqFin k)
        have hu : (fun j ↦ (Function.update ξ i (η₁ + η₂) j).comp
              (dιEquiv q).symm.toContinuousLinearMap) =
            Function.update (fun j ↦ (ξ j).comp (dιEquiv q).symm.toContinuousLinearMap) i
              (η₁.comp (dιEquiv q).symm.toContinuousLinearMap +
                η₂.comp (dιEquiv q).symm.toContinuousLinearMap) := by
          ext j; by_cases hj : j = i <;> simp [hj, ContinuousLinearMap.add_comp]
        have h1 : (fun j ↦ (Function.update ξ i η₁ j).comp
              (dιEquiv q).symm.toContinuousLinearMap) =
            Function.update (fun j ↦ (ξ j).comp (dιEquiv q).symm.toContinuousLinearMap) i
              (η₁.comp (dιEquiv q).symm.toContinuousLinearMap) := by
          ext j; by_cases hj : j = i <;> simp [hj]
        have h2 : (fun j ↦ (Function.update ξ i η₂ j).comp
              (dιEquiv q).symm.toContinuousLinearMap) =
            Function.update (fun j ↦ (ξ j).comp (dιEquiv q).symm.toContinuousLinearMap) i
              (η₂.comp (dιEquiv q).symm.toContinuousLinearMap) := by
          ext j; by_cases hj : j = i <;> simp [hj]
        rw [hu, h1, h2, (T (ιS2 q)).map_update_add]
      map_update_smul' := fun {inst} ξ i c η ↦ by
        cases Subsingleton.elim inst (instDecidableEqFin k)
        have hu : (fun j ↦ (Function.update ξ i (c • η) j).comp
              (dιEquiv q).symm.toContinuousLinearMap) =
            Function.update (fun j ↦ (ξ j).comp (dιEquiv q).symm.toContinuousLinearMap) i
              (c • (η.comp (dιEquiv q).symm.toContinuousLinearMap)) := by
          ext j; by_cases hj : j = i <;> simp [hj, ContinuousLinearMap.smul_comp]
        have h1 : (fun j ↦ (Function.update ξ i η j).comp
              (dιEquiv q).symm.toContinuousLinearMap) =
            Function.update (fun j ↦ (ξ j).comp (dιEquiv q).symm.toContinuousLinearMap) i
              (η.comp (dιEquiv q).symm.toContinuousLinearMap) := by
          ext j; by_cases hj : j = i <;> simp [hj]
        rw [hu, h1, (T (ιS2 q)).map_update_smul, RingHom.id_apply, smul_eq_mul] }
  { toMultilinearMap := M
    cont := MultilinearMap.continuous_of_finiteDimensional M }

private theorem pullbackTensorS2At_apply {k : ℕ} (T : 𝒯S2G k) (q : uS2)
    (ξ : Fin k → TangentSpace I_S2 q →L[ℝ] ℝ) :
    pullbackTensorS2At T q ξ =
      T (ιS2 q) (fun i ↦ (ξ i).comp (dιEquiv q).symm.toContinuousLinearMap) :=
  rfl

private theorem pullbackTensorS2_contMDiff_eval {k : ℕ} (T : 𝒯S2G k) (α : Fin k → Ω¹S2) :
    ContMDiff I_S2 𝓘(ℝ, ℝ) ∞
      (fun q : uS2 ↦ pullbackTensorS2At T q (fun i ↦ degreeOneEquiv (α i) q)) := by
  have hfun : (fun q : uS2 ↦ pullbackTensorS2At T q (fun i ↦ degreeOneEquiv (α i) q)) =
      fun q : uS2 ↦ ∑ f : Fin k → Fin 3,
        (∏ i : Fin k, ambientCoeff (α i) (f i) q) *
          evalForms T (fun i ↦ sphereCoordForm (f i)) (ιS2 q) := by
    ext q
    rw [pullbackTensorS2At_apply]
    have hslot (i : Fin k) :
        (degreeOneEquiv (α i) q).comp (dιEquiv q).symm.toContinuousLinearMap =
          ∑ j : Fin 3, ambientCoeff (α i) j q • degreeOneEquiv (sphereCoordForm j) (ιS2 q) := by
      ext w
      have h1 := congrArg (fun (η : Ω¹S2) ↦ degreeOneEquiv η q ((dιEquiv q).symm w))
        (oneForm_eq_sum_pullbackCoordForm (α i))
      rw [degreeOneEquiv_sum_apply] at h1
      have hsum : (∑ j : Fin 3,
          ambientCoeff (α i) j q • degreeOneEquiv (sphereCoordForm j) (ιS2 q)) w =
          ∑ j : Fin 3,
            ambientCoeff (α i) j q * degreeOneEquiv (sphereCoordForm j) (ιS2 q) w := by
        simp
      rw [hsum, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, h1]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [SmoothForm.degreeOneEquiv_smul_contMDiffMap, ContMDiffSection.smul_apply, smul_apply,
        smul_eq_mul, pullbackCoordForm, degreeOneEquiv_mpullback_apply, mfderiv_ι_S2_dιEquiv_symm]
    have hfun' : (fun i : Fin k ↦
          (degreeOneEquiv (α i) q).comp (dιEquiv q).symm.toContinuousLinearMap) =
        fun i : Fin k ↦ ∑ j : Fin 3,
          ambientCoeff (α i) j q • degreeOneEquiv (sphereCoordForm j) (ιS2 q) :=
      funext hslot
    rw [hfun', ContinuousMultilinearMap.map_sum_finset]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [ContinuousMultilinearMap.map_smul_univ, smul_eq_mul, evalForms_apply]
  rw [hfun]
  refine ContMDiff.sum fun f _ ↦ ?_
  refine (ContMDiff.prod fun i _ ↦ (ambientCoeff (α i) (f i)).contMDiff).mul ?_
  exact (evalForms T (fun i ↦ sphereCoordForm (f i))).contMDiff.comp (contMDiff_ι_S2.of_le le_top)

/-- Pullback of a global contravariant `(k, 0)`-tensor field on `S²` to `uS2` along the local
isometry `ιS2`. -/
def pullbackTensorS2 {k : ℕ} (T : 𝒯S2G k) : 𝒯S2 k where
  toFun q := pullbackTensorS2At T q
  contMDiff_eval α := pullbackTensorS2_contMDiff_eval T α

@[simp] theorem pullbackTensorS2_apply {k : ℕ} (T : 𝒯S2G k) (q : uS2)
    (ξ : Fin k → TangentSpace I_S2 q →L[ℝ] ℝ) :
    pullbackTensorS2 T q ξ =
      T (ιS2 q) (fun i ↦ (ξ i).comp (dιEquiv q).symm.toContinuousLinearMap) := by
  rfl

theorem evalForms_pullbackTensorS2_mpullback {k : ℕ} (T : 𝒯S2G k) (β : Fin k → Ω¹S2G)
    (q : uS2) :
    evalForms (pullbackTensorS2 T)
        (fun i ↦ SmoothForm.mpullback ιS2 (contMDiff_ι_S2.of_le le_top) (β i)) q =
      evalForms T β (ιS2 q) := by
  rw [evalForms_apply, pullbackTensorS2_apply, evalForms_apply]
  congr 1; ext i w
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    degreeOneEquiv_mpullback_apply, mfderiv_ι_S2_dιEquiv_symm]

@[simp] theorem pullbackTensorS2_zero {k : ℕ} : pullbackTensorS2 (0 : 𝒯S2G k) = 0 := by
  ext q ξ; simp

@[simp] theorem pullbackTensorS2_add {k : ℕ} (S T : 𝒯S2G k) :
    pullbackTensorS2 (S + T) = pullbackTensorS2 S + pullbackTensorS2 T := by
  ext q ξ; simp

@[simp] theorem pullbackTensorS2_neg {k : ℕ} (T : 𝒯S2G k) :
    pullbackTensorS2 (-T) = -pullbackTensorS2 T := by
  ext q ξ; simp

@[simp] theorem pullbackTensorS2_sub {k : ℕ} (S T : 𝒯S2G k) :
    pullbackTensorS2 (S - T) = pullbackTensorS2 S - pullbackTensorS2 T := by
  ext q ξ; simp

@[simp] theorem pullbackTensorS2_smul {k : ℕ} (c : ℝ) (T : 𝒯S2G k) :
    pullbackTensorS2 (c • T) = c • pullbackTensorS2 T := by
  ext q ξ; simp

/-- Smooth pullback of a global function `f : C^∞(S², ℝ)` to `uS2` along `ιS2`. -/
def pullbackFn (f : C^∞⟮𝓡 2, S2; ℝ⟯) : C^∞⟮I_S2, uS2; ℝ⟯ :=
  ⟨fun q ↦ f (ιS2 q), f.contMDiff.comp (contMDiff_ι_S2.of_le le_top)⟩

@[simp] theorem pullbackFn_apply (f : C^∞⟮𝓡 2, S2; ℝ⟯) (q : uS2) :
    pullbackFn f q = f (ιS2 q) := by
  rfl

@[simp] theorem pullbackTensorS2_smul_contMDiffMap {k : ℕ} (f : C^∞⟮𝓡 2, S2; ℝ⟯) (T : 𝒯S2G k) :
    pullbackTensorS2 (f • T) = pullbackFn f • pullbackTensorS2 T := by
  ext q ξ; simp

theorem pullbackTensorS2_injective {k : ℕ} : Function.Injective (pullbackTensorS2 (k := k)) := by
  intro S T hST
  rw [ext_evalForms]; intro β; ext x
  have hdense : (evalForms S β : S2 → ℝ) = evalForms T β := by
    refine Continuous.ext_on dense_range_ι_S2 (evalForms S β).contMDiff.continuous
      (evalForms T β).contMDiff.continuous ?_
    rintro _ ⟨q, rfl⟩
    rw [← evalForms_pullbackTensorS2_mpullback S β q,
      ← evalForms_pullbackTensorS2_mpullback T β q, hST]
  exact congrFun hdense x

@[simp] theorem pullbackTensorS2_eq_zero_iff {k : ℕ} (T : 𝒯S2G k) :
    pullbackTensorS2 T = 0 ↔ T = 0 :=
  ⟨fun h ↦ pullbackTensorS2_injective (by simp [h]), fun h ↦ by simp [h]⟩

theorem isSymmetric_pullbackTensorS2_iff {k : ℕ} (T : 𝒯S2G k) :
    (pullbackTensorS2 T).IsSymmetric ↔ T.IsSymmetric := by
  constructor
  · intro hS
    rw [isSymmetric_iff_evalForms]; intro σ β; ext x
    have hdense : (evalForms T (β ∘ σ) : S2 → ℝ) = evalForms T β := by
      refine Continuous.ext_on dense_range_ι_S2 (evalForms T (β ∘ σ)).contMDiff.continuous
        (evalForms T β).contMDiff.continuous ?_
      rintro _ ⟨q, rfl⟩
      rw [← evalForms_pullbackTensorS2_mpullback T (β ∘ σ) q,
        ← evalForms_pullbackTensorS2_mpullback T β q]
      exact congrFun (congrArg DFunLike.coe ((isSymmetric_iff_evalForms _).mp hS σ
        (fun i ↦ SmoothForm.mpullback ιS2 (contMDiff_ι_S2.of_le le_top) (β i)))) q
    exact congrFun hdense x
  · intro hT; rw [isSymmetric_iff]; intro q σ ξ
    rw [isSymmetric_iff] at hT
    simp only [pullbackTensorS2_apply]
    exact hT (ιS2 q) σ (fun i ↦ (ξ i).comp (dιEquiv q).symm.toContinuousLinearMap)

/-- Tensor product `(A ⊗ B)(α₀, α₁, α₂, α₃) = A(α₀, α₁) · B(α₂, α₃)` of `(2, 0)`-tensors. -/
def tensorProdTwo {E H Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace Q] [ChartedSpace H Q]
    [T2Space Q] [IsManifold I ∞ Q] (A B : ContravariantTensor I Q 2) :
    ContravariantTensor I Q 4 :=
  ofMultilinearForms (fun α ↦ evalForms A ![α 0, α 1] * evalForms B ![α 2, α 3])
    (fun α i β₁ β₂ ↦ by
      fin_cases i
      · have h0 : ![Function.update α 0 (β₁ + β₂) 0, Function.update α 0 (β₁ + β₂) 1] =
            Function.update ![α 0, α 1] 0 (β₁ + β₂) := by ext j; fin_cases j <;> simp
        have h1 : ![Function.update α 0 β₁ 0, Function.update α 0 β₁ 1] =
            Function.update ![α 0, α 1] 0 β₁ := by ext j; fin_cases j <;> simp
        have h2 : ![Function.update α 0 β₂ 0, Function.update α 0 β₂ 1] =
            Function.update ![α 0, α 1] 0 β₂ := by ext j; fin_cases j <;> simp
        simp only [Fin.zero_eta, Fin.isValue, Function.update_of_ne (by decide : (2 : Fin 4) ≠ 0),
          Function.update_of_ne (by decide : (3 : Fin 4) ≠ 0), h0, h1, h2,
          evalForms_update_add, add_mul]
      · have h0 : ![Function.update α 1 (β₁ + β₂) 0, Function.update α 1 (β₁ + β₂) 1] =
            Function.update ![α 0, α 1] 1 (β₁ + β₂) := by ext j; fin_cases j <;> simp
        have h1 : ![Function.update α 1 β₁ 0, Function.update α 1 β₁ 1] =
            Function.update ![α 0, α 1] 1 β₁ := by ext j; fin_cases j <;> simp
        have h2 : ![Function.update α 1 β₂ 0, Function.update α 1 β₂ 1] =
            Function.update ![α 0, α 1] 1 β₂ := by ext j; fin_cases j <;> simp
        simp only [Fin.mk_one, Fin.isValue, Function.update_of_ne (by decide : (2 : Fin 4) ≠ 1),
          Function.update_of_ne (by decide : (3 : Fin 4) ≠ 1), h0, h1, h2,
          evalForms_update_add, add_mul]
      · have h0 : ![Function.update α 2 (β₁ + β₂) 2, Function.update α 2 (β₁ + β₂) 3] =
            Function.update ![α 2, α 3] 0 (β₁ + β₂) := by ext j; fin_cases j <;> simp
        have h1 : ![Function.update α 2 β₁ 2, Function.update α 2 β₁ 3] =
            Function.update ![α 2, α 3] 0 β₁ := by ext j; fin_cases j <;> simp
        have h2 : ![Function.update α 2 β₂ 2, Function.update α 2 β₂ 3] =
            Function.update ![α 2, α 3] 0 β₂ := by ext j; fin_cases j <;> simp
        simp only [Fin.reduceFinMk, Fin.isValue,
          Function.update_of_ne (by decide : (0 : Fin 4) ≠ 2),
          Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2), h0, h1, h2,
          evalForms_update_add, mul_add]
      · have h0 : ![Function.update α 3 (β₁ + β₂) 2, Function.update α 3 (β₁ + β₂) 3] =
            Function.update ![α 2, α 3] 1 (β₁ + β₂) := by ext j; fin_cases j <;> simp
        have h1 : ![Function.update α 3 β₁ 2, Function.update α 3 β₁ 3] =
            Function.update ![α 2, α 3] 1 β₁ := by ext j; fin_cases j <;> simp
        have h2 : ![Function.update α 3 β₂ 2, Function.update α 3 β₂ 3] =
            Function.update ![α 2, α 3] 1 β₂ := by ext j; fin_cases j <;> simp
        simp only [Fin.reduceFinMk, Fin.isValue,
          Function.update_of_ne (by decide : (0 : Fin 4) ≠ 3),
          Function.update_of_ne (by decide : (1 : Fin 4) ≠ 3), h0, h1, h2,
          evalForms_update_add, mul_add])
    (fun α i f β ↦ by
      fin_cases i
      · have h0 : ![Function.update α 0 (f • β) 0, Function.update α 0 (f • β) 1] =
            Function.update ![α 0, α 1] 0 (f • β) := by ext j; fin_cases j <;> simp
        have h1 : ![Function.update α 0 β 0, Function.update α 0 β 1] =
            Function.update ![α 0, α 1] 0 β := by ext j; fin_cases j <;> simp
        simp only [Fin.zero_eta, Fin.isValue, Function.update_of_ne (by decide : (2 : Fin 4) ≠ 0),
          Function.update_of_ne (by decide : (3 : Fin 4) ≠ 0), h0, h1,
          evalForms_update_smul_contMDiffMap, mul_assoc]
      · have h0 : ![Function.update α 1 (f • β) 0, Function.update α 1 (f • β) 1] =
            Function.update ![α 0, α 1] 1 (f • β) := by ext j; fin_cases j <;> simp
        have h1 : ![Function.update α 1 β 0, Function.update α 1 β 1] =
            Function.update ![α 0, α 1] 1 β := by ext j; fin_cases j <;> simp
        simp only [Fin.mk_one, Fin.isValue, Function.update_of_ne (by decide : (2 : Fin 4) ≠ 1),
          Function.update_of_ne (by decide : (3 : Fin 4) ≠ 1), h0, h1,
          evalForms_update_smul_contMDiffMap, mul_assoc]
      · have h0 : ![Function.update α 2 (f • β) 2, Function.update α 2 (f • β) 3] =
            Function.update ![α 2, α 3] 0 (f • β) := by ext j; fin_cases j <;> simp
        have h1 : ![Function.update α 2 β 2, Function.update α 2 β 3] =
            Function.update ![α 2, α 3] 0 β := by ext j; fin_cases j <;> simp
        simp only [Fin.reduceFinMk, Fin.isValue,
          Function.update_of_ne (by decide : (0 : Fin 4) ≠ 2),
          Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2), h0, h1,
          evalForms_update_smul_contMDiffMap, mul_left_comm]
      · have h0 : ![Function.update α 3 (f • β) 2, Function.update α 3 (f • β) 3] =
            Function.update ![α 2, α 3] 1 (f • β) := by ext j; fin_cases j <;> simp
        have h1 : ![Function.update α 3 β 2, Function.update α 3 β 3] =
            Function.update ![α 2, α 3] 1 β := by ext j; fin_cases j <;> simp
        simp only [Fin.reduceFinMk, Fin.isValue,
          Function.update_of_ne (by decide : (0 : Fin 4) ≠ 3),
          Function.update_of_ne (by decide : (1 : Fin 4) ≠ 3), h0, h1,
          evalForms_update_smul_contMDiffMap, mul_left_comm])

@[simp] theorem evalForms_tensorProdTwo {E H Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace Q]
    [ChartedSpace H Q] [T2Space Q] [IsManifold I ∞ Q]
    (A B : ContravariantTensor I Q 2) (α : Fin 4 → SmoothForm I Q ℝ 1) :
    evalForms (tensorProdTwo A B) α = evalForms A ![α 0, α 1] * evalForms B ![α 2, α 3] :=
  evalForms_ofMultilinearForms _ _ _ α

/-- Symmetric rank-`2` tensor `Y ⊗ Y` associated with a smooth vector field `Y`. -/
def ofVectorFieldSq {E H Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace Q]
    [ChartedSpace H Q] [T2Space Q] [IsManifold I ∞ Q]
    (Y : Cₛ^∞⟮I; E, (TangentSpace I : Q → Type _)⟯) :
    ContravariantTensor I Q 2 :=
  ofMultilinearForms (fun α ↦ evalVectorField (α 0) Y * evalVectorField (α 1) Y)
    (fun α i β₁ β₂ ↦ by fin_cases i <;> simp [add_mul, mul_add])
    (fun α i f β ↦ by fin_cases i <;> simp [mul_assoc, mul_left_comm])

@[simp] theorem evalForms_ofVectorFieldSq {E H Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace Q]
    [ChartedSpace H Q] [T2Space Q] [IsManifold I ∞ Q]
    (Y : Cₛ^∞⟮I; E, (TangentSpace I : Q → Type _)⟯) (α : Fin 2 → SmoothForm I Q ℝ 1) :
    evalForms (ofVectorFieldSq Y) α = evalVectorField (α 0) Y * evalVectorField (α 1) Y :=
  evalForms_ofMultilinearForms _ _ _ α

theorem isSymmetric_ofVectorFieldSq {E H Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace Q]
    [ChartedSpace H Q] [T2Space Q] [IsManifold I ∞ Q]
    (Y : Cₛ^∞⟮I; E, (TangentSpace I : Q → Type _)⟯) :
    (ofVectorFieldSq Y).IsSymmetric := by
  rw [isSymmetric_iff_evalForms]; intro σ α; ext q
  simp only [evalForms_ofVectorFieldSq, ContMDiffMap.coe_mul, Pi.mul_apply]
  have hfun (β : Fin 2 → SmoothForm I Q ℝ 1) :
      evalVectorField (β 0) Y q * evalVectorField (β 1) Y q =
        ∏ i : Fin 2, evalVectorField (β i) Y q := by simp [Fin.prod_univ_two]
  rw [show (α ∘ σ) 0 = α (σ 0) from rfl, show (α ∘ σ) 1 = α (σ 1) from rfl]
  simpa only [Function.comp_apply] using
    (hfun (α ∘ σ)).trans ((Fintype.prod_equiv σ _ _ fun _ ↦ rfl).trans (hfun α).symm)

@[simp] theorem pullbackTensorS2_dualMetricTensor :
    pullbackTensorS2 (dualMetricTensor gS2Global) = dualMetricTensor gS2 := by
  ext q ξ
  simp only [pullbackTensorS2_apply, dualMetricTensor_apply, dualMetric_def]
  have hinv : (gS2Global (ιS2 q)).inverse ((ξ 0).comp (dιEquiv q).symm.toContinuousLinearMap) =
      dιEquiv q ((gS2 q).inverse (ξ 0)) := by
    apply (gS2Global.isInvertible (ιS2 q)).injective
    ext w
    obtain ⟨v, hv⟩ := (dιEquiv q).surjective w
    subst hv
    rw [(gS2Global.isInvertible (ιS2 q)).self_apply_inverse, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, (dιEquiv q).symm_apply_apply,
      dιEquiv_apply, dιEquiv_apply, ι_S2_isLocalIsometry.apply_mfderiv,
      (gS2.isInvertible q).self_apply_inverse]
  rw [hinv, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    (dιEquiv q).symm_apply_apply]

@[simp] theorem pullbackTensorS2_domDomCongr {k : ℕ} (σ : Equiv.Perm (Fin k)) (T : 𝒯S2G k) :
    pullbackTensorS2 (T.domDomCongr σ) = (pullbackTensorS2 T).domDomCongr σ := by
  ext q ξ
  simp only [pullbackTensorS2_apply, ContravariantTensor.domDomCongr_apply]
  rfl

@[simp] theorem pullbackTensorS2_symmetrize {k : ℕ} (T : 𝒯S2G k) :
    pullbackTensorS2 (symmetrize T) = symmetrize (pullbackTensorS2 T) := by
  ext q ξ
  simp only [pullbackTensorS2_apply, symmetrize_apply]
  congr 1

@[simp] theorem pullbackTensorS2_tensorProdTwo (A B : 𝒯S2G 2) :
    pullbackTensorS2 (tensorProdTwo A B) =
      tensorProdTwo (pullbackTensorS2 A) (pullbackTensorS2 B) := by
  apply evalForms_eq_of_evalForms_mpullback; intro β; ext q
  rw [evalForms_pullbackTensorS2_mpullback, evalForms_tensorProdTwo, evalForms_tensorProdTwo,
    ContMDiffMap.coe_mul, ContMDiffMap.coe_mul, Pi.mul_apply, Pi.mul_apply]
  congr 1
  · rw [← evalForms_pullbackTensorS2_mpullback A ![β 0, β 1] q]
    congr 2; ext j; fin_cases j <;> rfl
  · rw [← evalForms_pullbackTensorS2_mpullback B ![β 2, β 3] q]
    congr 2; ext j; fin_cases j <;> rfl

@[simp] theorem pullbackTensorS2_ofVectorField (Y : 𝔛S2G) :
    pullbackTensorS2 (ofVectorField Y) = ofVectorField (pullbackVF Y) := by
  apply evalForms_eq_of_evalForms_mpullback; intro β; ext q
  rw [evalForms_pullbackTensorS2_mpullback, evalForms_ofVectorField, evalForms_ofVectorField,
    evalVectorField_mpullback_pullbackVF]

@[simp] theorem pullbackTensorS2_ofVectorFieldSq (Y : 𝔛S2G) :
    pullbackTensorS2 (ofVectorFieldSq Y) = ofVectorFieldSq (pullbackVF Y) := by
  apply evalForms_eq_of_evalForms_mpullback; intro β; ext q
  rw [evalForms_pullbackTensorS2_mpullback, evalForms_ofVectorFieldSq, evalForms_ofVectorFieldSq,
    ContMDiffMap.coe_mul, ContMDiffMap.coe_mul, Pi.mul_apply, Pi.mul_apply,
    evalVectorField_mpullback_pullbackVF, evalVectorField_mpullback_pullbackVF]

@[simp] theorem pullbackTensorS2_contractFirst {k : ℕ} (θ : Ω¹S2G) (T : 𝒯S2G (k + 1)) :
    pullbackTensorS2 (contractFirst θ T) =
      contractFirst (SmoothForm.mpullback ιS2 (contMDiff_ι_S2.of_le le_top) θ)
        (pullbackTensorS2 T) := by
  apply evalForms_eq_of_evalForms_mpullback; intro β; ext q
  rw [evalForms_pullbackTensorS2_mpullback, evalForms_contractFirst, evalForms_contractFirst]
  have hcons : @Fin.cons k (fun _ ↦ Ω¹S2)
        (SmoothForm.mpullback ιS2 (contMDiff_ι_S2.of_le le_top) θ)
        (fun i ↦ SmoothForm.mpullback ιS2 (contMDiff_ι_S2.of_le le_top) (β i)) =
      fun i ↦ SmoothForm.mpullback ιS2 (contMDiff_ι_S2.of_le le_top)
        (@Fin.cons k (fun _ ↦ Ω¹S2G) θ β i) := by
    ext i; cases i using Fin.cases <;> rfl
  rw [hcons, evalForms_pullbackTensorS2_mpullback]

@[simp] theorem flatTensorOne_pullbackTensorS2 (T : 𝒯S2G 1) :
    flatTensorOne gS2 (pullbackTensorS2 T) =
      SmoothForm.mpullback ιS2 (contMDiff_ι_S2.of_le le_top) (flatTensorOne gS2Global T) := by
  apply SmoothForm.degreeOneEquiv.injective; ext q v
  rw [degreeOneEquiv_mpullback_apply, SmoothForm.degreeOneEquiv_apply_apply_vec,
    SmoothForm.degreeOneEquiv_apply_apply_vec, flatTensorOne_apply, flatTensorOne_apply,
    pullbackTensorS2_apply]
  congr 1; funext i; fin_cases i
  ext w
  obtain ⟨u, rfl⟩ := (dιEquiv q).surjective w
  rw [Matrix.cons_val_fin_one, Matrix.cons_val_fin_one, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, (dιEquiv q).symm_apply_apply, dιEquiv_apply,
    ι_S2_isLocalIsometry.apply_mfderiv]

theorem covDerivOneForm_mpullback (X : 𝔛S2G) (β : Ω¹S2G) :
    covDerivOneForm gS2 (pullbackVF X)
        (SmoothForm.mpullback ιS2 (contMDiff_ι_S2.of_le le_top) β) =
      SmoothForm.mpullback ιS2 (contMDiff_ι_S2.of_le le_top)
        (covDerivOneForm gS2Global X β) := by
  apply SmoothForm.degreeOneEquiv.injective; ext q v
  rw [degreeOneEquiv_covDerivOneForm, degreeOneEquiv_mpullback_apply,
    degreeOneEquiv_covDerivOneForm]
  have hsh : (sharpOneForm gS2 (SmoothForm.mpullback ιS2 (contMDiff_ι_S2.of_le le_top) β) :
        ∀ y : uS2, TangentSpace I_S2 y) =
      VectorField.mpullback I_S2 (𝓡 2) ιS2
        (sharpOneForm gS2Global β : ∀ y : S2, TangentSpace (𝓡 2) y) := by
    ext y; rw [← pullbackVF_sharpOneForm, pullbackVF_eq_mpullback]
  have hX : (pullbackVF X : ∀ y : uS2, TangentSpace I_S2 y) =
      VectorField.mpullback I_S2 (𝓡 2) ιS2 (X : ∀ y : S2, TangentSpace (𝓡 2) y) := by
    ext y; exact pullbackVF_eq_mpullback X y
  have hlc := ι_S2_isLocalIsometry.mpullback_apply_mpullback_of_isLeviCivitaConnection
    (gS2.isLeviCivitaConnection_leviCivitaConnection)
    (gS2Global.isLeviCivitaConnection_leviCivitaConnection)
    (Y := (X : ∀ y : S2, TangentSpace (𝓡 2) y))
    (Z := (sharpOneForm gS2Global β : ∀ y : S2, TangentSpace (𝓡 2) y))
    ((sharpOneForm gS2Global β).contMDiff.mdifferentiableAt (n := ∞) (by simp) (x := ιS2 q))
    (x := q)
  rw [← hX, ← hsh] at hlc
  have hlc' : mfderiv I_S2 (𝓡 2) ιS2 q
      (gS2.leviCivitaConnection (sharpOneForm gS2 (SmoothForm.mpullback ιS2
        (contMDiff_ι_S2.of_le le_top) β)) q (pullbackVF X q)) =
      gS2Global.leviCivitaConnection (sharpOneForm gS2Global β) (ιS2 q) (X (ιS2 q)) := by
    rw [hlc, ι_S2_isLocalIsometry.mfderiv_apply_mpullback]
  rw [← ι_S2_isLocalIsometry.apply_mfderiv q, hlc']

@[simp] theorem pullbackTensorS2_covDerivTensor {k : ℕ} (X : 𝔛S2G) (T : 𝒯S2G k) :
    pullbackTensorS2 (covDerivTensor gS2Global X T) =
      covDerivTensor gS2 (pullbackVF X) (pullbackTensorS2 T) := by
  apply evalForms_eq_of_evalForms_mpullback; intro β; ext q
  rw [evalForms_pullbackTensorS2_mpullback, evalForms_covDerivTensor, evalForms_covDerivTensor]
  simp only [ContMDiffMap.coe_sub, ContMDiffMap.coe_sum, Pi.sub_apply, Finset.sum_apply]
  have hderiv : vectorFieldDerivation (pullbackVF X)
        (evalForms (pullbackTensorS2 T)
          (fun i ↦ SmoothForm.mpullback ιS2 (contMDiff_ι_S2.of_le le_top) (β i))) q =
      vectorFieldDerivation X (evalForms T β) (ιS2 q) := by
    rw [vectorFieldDerivation_apply_apply, vectorFieldDerivation_apply_apply]
    have hfun : ⇑(evalForms (pullbackTensorS2 T)
          (fun i ↦ SmoothForm.mpullback ιS2 (contMDiff_ι_S2.of_le le_top) (β i))) =
        ⇑(evalForms T β) ∘ ιS2 := by
      ext y; exact evalForms_pullbackTensorS2_mpullback T β y
    rw [mvfderiv_apply_eq_mfderiv_apply, mvfderiv_apply_eq_mfderiv_apply, hfun,
      mfderiv_comp q ((evalForms T β).contMDiff.mdifferentiableAt (n := ∞) (by simp))
        ((contMDiff_ι_S2.of_le le_top).mdifferentiableAt (n := ∞) (by simp)),
      ContinuousLinearMap.comp_apply, mfderiv_ι_S2_pullbackVF]
  rw [hderiv]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hupd : Function.update
        (fun j ↦ SmoothForm.mpullback ιS2 (contMDiff_ι_S2.of_le le_top) (β j)) i
        (covDerivOneForm gS2 (pullbackVF X)
          (SmoothForm.mpullback ιS2 (contMDiff_ι_S2.of_le le_top) (β i))) =
      fun j ↦ SmoothForm.mpullback ιS2 (contMDiff_ι_S2.of_le le_top)
        (Function.update β i (covDerivOneForm gS2Global X (β i)) j) := by
    ext j; by_cases hj : j = i
    · subst hj; simp [covDerivOneForm_mpullback]
    · simp [hj]
  rw [hupd, evalForms_pullbackTensorS2_mpullback]

@[simp] theorem pullbackTensorS2_foulingObstruction {k : ℕ} (T : 𝒯S2G (k + 1)) :
    pullbackTensorS2 (foulingObstruction gS2Global T) =
      foulingObstruction gS2 (pullbackTensorS2 T) := by
  apply evalForms_eq_of_evalForms_mpullback; intro β; ext q
  rw [evalForms_pullbackTensorS2_mpullback, evalForms_foulingObstruction,
    evalForms_foulingObstruction]
  simp only [ContMDiffMap.coe_sub, ContMDiffMap.coe_sum, Pi.sub_apply, Finset.sum_apply]
  have htail : Fin.tail (fun i : Fin (k + 2) ↦
        SmoothForm.mpullback ιS2 (contMDiff_ι_S2.of_le le_top) (β i)) =
      fun i : Fin (k + 1) ↦
        SmoothForm.mpullback ιS2 (contMDiff_ι_S2.of_le le_top) (Fin.tail β i) := rfl
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← pullbackVF_sharpOneForm, ← pullbackTensorS2_covDerivTensor]
    have hupd : Function.update (Fin.tail (fun j ↦
          SmoothForm.mpullback ιS2 (contMDiff_ι_S2.of_le le_top) (β j))) i
          (SmoothForm.mpullback ιS2 (contMDiff_ι_S2.of_le le_top) (β 0)) =
        fun j ↦ SmoothForm.mpullback ιS2 (contMDiff_ι_S2.of_le le_top)
          (Function.update (Fin.tail β) i (β 0) j) := by
      ext j; by_cases hj : j = i
      · subst hj; simp
      · simp [hj, Fin.tail]
    rw [hupd, evalForms_pullbackTensorS2_mpullback]
  · rw [← pullbackVF_sharpOneForm, ← pullbackTensorS2_covDerivTensor, htail,
      evalForms_pullbackTensorS2_mpullback]

@[simp] theorem pullbackTensorS2_totalCovDerivTensor {k : ℕ} (T : 𝒯S2G k) :
    pullbackTensorS2 (totalCovDerivTensor gS2Global T) =
      totalCovDerivTensor gS2 (pullbackTensorS2 T) := by
  apply evalForms_eq_of_evalForms_mpullback; intro β; ext q
  rw [evalForms_pullbackTensorS2_mpullback, evalForms_totalCovDerivTensor,
    evalForms_totalCovDerivTensor, ← pullbackVF_sharpOneForm, ← pullbackTensorS2_covDerivTensor]
  have htail : Fin.tail (fun i : Fin (k + 1) ↦
        SmoothForm.mpullback ιS2 (contMDiff_ι_S2.of_le le_top) (β i)) =
      fun i : Fin k ↦ SmoothForm.mpullback ιS2 (contMDiff_ι_S2.of_le le_top) (Fin.tail β i) := rfl
  rw [htail, evalForms_pullbackTensorS2_mpullback]

theorem isKillingTensor_pullbackTensorS2_iff {k : ℕ} (T : 𝒯S2G k) :
    IsKillingTensor gS2 (pullbackTensorS2 T) ↔ IsKillingTensor gS2Global T := by
  rw [isKillingTensor_iff, isKillingTensor_iff, ← pullbackTensorS2_totalCovDerivTensor,
    ← pullbackTensorS2_symmetrize, pullbackTensorS2_eq_zero_iff]

/-- On any semi-Riemannian manifold `(Q, g)`, `bundleMapOfTensor g (dualMetricTensor g) = idMap`. -/
@[simp] theorem bundleMapOfTensor_dualMetricTensor {E H Q : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace Q]
    [ChartedSpace H Q] [FiniteDimensional ℝ E] [T2Space Q] [IsManifold I ∞ Q]
    (g : Manifold.ContMDiffNondegenerateMetric (I := I) (M := Q)) :
    bundleMapOfTensor g (dualMetricTensor g) = BundleMapOverId.idMap := by
  ext α v
  rw [bundleMapOfTensor_fiberMap_apply, BundleMapOverId.idMap_fiberMap,
    Nat.factorial_one, Nat.cast_one, inv_one, one_mul, dualMetricTensor_apply, dualMetric_def]
  have h0 : (0 : Fin 2) = Fin.castSucc 0 := rfl
  have h1 : (1 : Fin 2) = Fin.last 1 := rfl
  rw [h1, h0, Fin.snoc_last, Fin.snoc_castSucc, g.apply_comm,
    (g.isInvertible α.proj).self_apply_inverse]

end TensorPullback

end Papers.arxiv_2607_17407
