/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emiliano Dall'Anese,
   "Local Safety Filters for Networked Systems via Two-Time-Scale Design",
   arXiv:2603.03632 (v3), https://arxiv.org/abs/2603.03632. Original paper
   copyright (c) 2026 Emiliano Dall'Anese, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See
   README.md. -/

public import Papers.arxiv_2603_03632.FilterRegularity

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp

/-!
# Local Dynamic Safety Filter and Two-Time-Scale Realization

Formalizes Section 3.1 of *Local Safety Filters for Networked Systems via Two-Time-Scale Design*
(`arXiv:2603.03632v3`, lines 392–472):

1. **Dynamic relaxation (`eq:qp_solutionReLU_dyna_approx`)**:
   `Papers.arxiv_2603_03632.dynamicRelaxationField`,
   `Papers.arxiv_2603_03632.idealFastFilterField`, and exponential tracking
   `Papers.arxiv_2603_03632.eq_exp_smul_sub_staticFilter` /
   `Papers.arxiv_2603_03632.norm_sub_staticFilter_le_of_dynamicRelaxation` for frozen state `x`.
2. **Measurement-based local dynamic filter (`eq:s_hat`, `eq:tts_meas`)**:
   `Papers.arxiv_2603_03632.etaHat`, `Papers.arxiv_2603_03632.dynamicFilterSub`,
   `Papers.arxiv_2603_03632.dynamicFilterMap`, and
   `Papers.arxiv_2603_03632.dynamicFastFilterField`.
3. **Perturbed static filter (`eq:error_model`, `eq:perturbed_static_filter`)**:
   `Papers.arxiv_2603_03632.perturbedStaticFilterSub`,
   `Papers.arxiv_2603_03632.perturbedStaticFilter`,
   `Papers.arxiv_2603_03632.dynamicFilterMap_eq_perturbedStaticFilter`,
   `Papers.arxiv_2603_03632.perturbedStaticFilter_zero`, and
   `Papers.arxiv_2603_03632.dynamicFilterMap_eq_staticFilter_of_exact`.
4. **Two-time-scale and filtered closed-loop trajectories**:
   `Papers.arxiv_2603_03632.IsTwoTimeScaleTraj`,
   `Papers.arxiv_2603_03632.IsFilteredTraj`,
   `Papers.arxiv_2603_03632.networkSafeSet_forward_invariant_of_isFilteredTraj`,
   `Papers.arxiv_2603_03632.estimationError`, and
   `Papers.arxiv_2603_03632.ae_dynamicFilterMap_eq_perturbedStaticFilter`.

## Main declarations

* `Papers.arxiv_2603_03632.dynamicRelaxationField`,
  `Papers.arxiv_2603_03632.idealFastFilterField`,
  `Papers.arxiv_2603_03632.eq_exp_smul_sub_staticFilter`,
  `Papers.arxiv_2603_03632.norm_sub_staticFilter_le_of_dynamicRelaxation`.
* `Papers.arxiv_2603_03632.etaHat`, `Papers.arxiv_2603_03632.dynamicFilterSub`,
  `Papers.arxiv_2603_03632.dynamicFilterMap`,
  `Papers.arxiv_2603_03632.dynamicFastFilterField`.
* `Papers.arxiv_2603_03632.perturbedStaticFilterSub`,
  `Papers.arxiv_2603_03632.perturbedStaticFilter`,
  `Papers.arxiv_2603_03632.etaHat_eq_cbfResidual_add_inner`,
  `Papers.arxiv_2603_03632.dynamicFilterSub_eq_perturbedStaticFilterSub`,
  `Papers.arxiv_2603_03632.dynamicFilterMap_eq_perturbedStaticFilter`,
  `Papers.arxiv_2603_03632.perturbedStaticFilter_zero`,
  `Papers.arxiv_2603_03632.dynamicFilterMap_eq_staticFilter_of_exact`,
  `Papers.arxiv_2603_03632.dynamicFastFilterField_sub_idealFastFilterField`.
* `Papers.arxiv_2603_03632.IsTwoTimeScaleTraj`,
  `Papers.arxiv_2603_03632.IsFilteredTraj`,
  `Papers.arxiv_2603_03632.networkSafeSet_forward_invariant_of_isFilteredTraj`,
  `Papers.arxiv_2603_03632.estimationError`,
  `Papers.arxiv_2603_03632.ae_dynamicFilterMap_eq_perturbedStaticFilter`.

## Source correspondence

* `main_final_long.tex` (`arXiv:2603.03632v3`), Section 3.1
  (lines 398–472): `eq:qp_solutionReLU_dyna_approx`, `eq:s_hat`, `eq:tts_meas`,
  `eq:error_model`, and `eq:perturbed_static_filter`.

## Formalization Notes

* None in this module; see `README.md#formalization-notes`.
-/

@[expose] public section

open Filter Function MeasureTheory Metric NormedSpace ODE Set
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2603_03632

/-! ### 1. Dynamic Relaxation of the Static Safety Filter -/

section DynamicRelaxation

variable {N : ℕ} {E U : Fin N → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
  [∀ i, NormedAddCommGroup (U i)] [∀ i, InnerProductSpace ℝ (U i)] [∀ i, FiniteDimensional ℝ (U i)]

/-- Dynamic relaxation vector field `G₁(x, z) := -z + s(x)`
(`\eqref{eq:qp_solutionReLU_dyna_approx}`) on `WithNorm (∀ i, U i) νU`. -/
noncomputable def dynamicRelaxationField (νE : Seminorm ℝ (∀ i, E i)) (νU : Seminorm ℝ (∀ i, U i))
    (f : ∀ i, (∀ j, E j) → E i) (B : ∀ i, U i →L[ℝ] E i) (κ : ∀ i, E i → U i)
    (w : ∀ i, E i) (h : ∀ i, E i → ℝ) (α : Fin N → ℝ → ℝ)
    (x : WithNorm (∀ i, E i) νE) (z : WithNorm (∀ i, U i) νU) :
    WithNorm (∀ i, U i) νU :=
  -z + staticFilter νE νU f B κ w h α x

/-- Definitional expansion of `dynamicRelaxationField`. -/
theorem dynamicRelaxationField_def (νE : Seminorm ℝ (∀ i, E i)) (νU : Seminorm ℝ (∀ i, U i))
    (f : ∀ i, (∀ j, E j) → E i) (B : ∀ i, U i →L[ℝ] E i) (κ : ∀ i, E i → U i)
    (w : ∀ i, E i) (h : ∀ i, E i → ℝ) (α : Fin N → ℝ → ℝ)
    (x : WithNorm (∀ i, E i) νE) (z : WithNorm (∀ i, U i) νU) :
    dynamicRelaxationField νE νU f B κ w h α x z =
      -z + staticFilter νE νU f B κ w h α x := rfl

/-- Componentwise evaluation formula for `dynamicRelaxationField`. -/
@[simp, grind =]
theorem dynamicRelaxationField_apply (νE : Seminorm ℝ (∀ i, E i)) (νU : Seminorm ℝ (∀ i, U i))
    (f : ∀ i, (∀ j, E j) → E i) (B : ∀ i, U i →L[ℝ] E i) (κ : ∀ i, E i → U i)
    (w : ∀ i, E i) (h : ∀ i, E i → ℝ) (α : Fin N → ℝ → ℝ)
    (x : WithNorm (∀ i, E i) νE) (z : WithNorm (∀ i, U i) νU) (i : Fin N) :
    (dynamicRelaxationField νE νU f B κ w h α x z).val i =
      -(z.val i) + staticFilterSub νE f B κ w h α i x := rfl

/-- Ideal fast filter vector field `G(x, z) := ε⁻¹ • (-z + s(x))` with time-scale parameter
`ε > 0`. -/
noncomputable def idealFastFilterField (νE : Seminorm ℝ (∀ i, E i)) (νU : Seminorm ℝ (∀ i, U i))
    (f : ∀ i, (∀ j, E j) → E i) (B : ∀ i, U i →L[ℝ] E i) (κ : ∀ i, E i → U i)
    (w : ∀ i, E i) (h : ∀ i, E i → ℝ) (α : Fin N → ℝ → ℝ)
    (ε : ℝ) (x : WithNorm (∀ i, E i) νE) (z : WithNorm (∀ i, U i) νU) :
    WithNorm (∀ i, U i) νU :=
  ε⁻¹ • (-z + staticFilter νE νU f B κ w h α x)

/-- Definitional expansion of `idealFastFilterField`. -/
theorem idealFastFilterField_def (νE : Seminorm ℝ (∀ i, E i)) (νU : Seminorm ℝ (∀ i, U i))
    (f : ∀ i, (∀ j, E j) → E i) (B : ∀ i, U i →L[ℝ] E i) (κ : ∀ i, E i → U i)
    (w : ∀ i, E i) (h : ∀ i, E i → ℝ) (α : Fin N → ℝ → ℝ)
    (ε : ℝ) (x : WithNorm (∀ i, E i) νE) (z : WithNorm (∀ i, U i) νU) :
    idealFastFilterField νE νU f B κ w h α ε x z =
      ε⁻¹ • (-z + staticFilter νE νU f B κ w h α x) := rfl

/-- Componentwise evaluation formula for `idealFastFilterField`. -/
@[simp, grind =]
theorem idealFastFilterField_apply (νE : Seminorm ℝ (∀ i, E i)) (νU : Seminorm ℝ (∀ i, U i))
    (f : ∀ i, (∀ j, E j) → E i) (B : ∀ i, U i →L[ℝ] E i) (κ : ∀ i, E i → U i)
    (w : ∀ i, E i) (h : ∀ i, E i → ℝ) (α : Fin N → ℝ → ℝ)
    (ε : ℝ) (x : WithNorm (∀ i, E i) νE) (z : WithNorm (∀ i, U i) νU) (i : Fin N) :
    (idealFastFilterField νE νU f B κ w h α ε x z).val i =
      ε⁻¹ • (-(z.val i) + staticFilterSub νE f B κ w h α i x) := rfl

/-- Exact solution formula for the frozen-state dynamic relaxation
`z'(t) = ε⁻¹ • (-z(t) + s(x))`: `z(t) - s(x) = exp (-(t - t₀) / ε) • (z(t₀) - s(x))`. -/
theorem eq_exp_smul_sub_staticFilter {νE : Seminorm ℝ (∀ i, E i)}
    (νU : Seminorm ℝ (∀ i, U i)) [IsDefiniteSeminorm νU]
    {f : ∀ i, (∀ j, E j) → E i} {B : ∀ i, U i →L[ℝ] E i} {κ : ∀ i, E i → U i}
    {w : ∀ i, E i} {h : ∀ i, E i → ℝ} {α : Fin N → ℝ → ℝ}
    (x : WithNorm (∀ i, E i) νE) {ε t₀ t₁ : ℝ} (hε : 0 < ε) (ht₀₁ : t₀ ≤ t₁)
    {z : ℝ → WithNorm (∀ i, U i) νU} (hz_ac : AbsolutelyContinuousOnInterval z t₀ t₁)
    (hz_ode : ∀ᵐ t ∂volume.restrict (Icc t₀ t₁),
      HasDerivAt z (idealFastFilterField νE νU f B κ w h α ε x (z t)) t)
    {t : ℝ} (ht : t ∈ Icc t₀ t₁) :
    z t - staticFilter νE νU f B κ w h α x =
      Real.exp (-((t - t₀) / ε)) • (z t₀ - staticFilter νE νU f B κ w h α x) := by
  let s₀ : WithNorm (∀ i, U i) νU := staticFilter νE νU f B κ w h α x
  let g : ℝ → WithNorm (∀ i, U i) νU := fun τ ↦ Real.exp (τ / ε) • (z τ - s₀)
  have hsub : uIcc t₀ t ⊆ uIcc t₀ t₁ := by
    rw [uIcc_of_le ht.1, uIcc_of_le ht₀₁]
    exact Icc_subset_Icc_right ht.2
  have hφ_c1 : ContDiff ℝ 1 (fun τ : ℝ ↦ Real.exp (τ / ε)) :=
    Real.contDiff_exp.comp (contDiff_id.div_const ε)
  have hφ_ac : AbsolutelyContinuousOnInterval (fun τ : ℝ ↦ Real.exp (τ / ε)) t₀ t :=
    LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval.comp_of_contDiffAt
      fun _ _ ↦ hφ_c1.contDiffAt
  have hsub_lip : LipschitzWith 1 (fun v : WithNorm (∀ i, U i) νU ↦ v - s₀) :=
    LipschitzWith.of_dist_le_mul fun u v ↦ by simp [dist_eq_norm]
  have hu_ac : AbsolutelyContinuousOnInterval (fun τ : ℝ ↦ z τ - s₀) t₀ t :=
    hsub_lip.comp_absolutelyContinuousOnInterval (hz_ac.mono hsub)
  have hg_ac : AbsolutelyContinuousOnInterval g t₀ t :=
    (hφ_ac.prodMk hu_ac).comp_of_contDiffAt
      (φ := fun p : ℝ × WithNorm (∀ i, U i) νU ↦ p.1 • p.2)
      fun _ _ ↦ contDiff_smul.contDiffAt
  have hg_deriv : ∀ᵐ τ, τ ∈ uIoc t₀ t → HasDerivAt g (0 : WithNorm (∀ i, U i) νU) τ := by
    rw [uIoc_of_le ht.1]
    have hae := (ae_restrict_iff' measurableSet_Icc).mp hz_ode
    filter_upwards [hae] with τ hτ hmem
    have hmem1 : τ ∈ Icc t₀ t₁ := ⟨hmem.1.le, hmem.2.trans ht.2⟩
    have hφ_d : HasDerivAt (fun s : ℝ ↦ Real.exp (s / ε)) (Real.exp (τ / ε) * ε⁻¹) τ := by
      simpa [div_eq_mul_inv] using ((hasDerivAt_id τ).mul_const ε⁻¹).exp
    have hu_d : HasDerivAt (fun s : ℝ ↦ z s - s₀) (ε⁻¹ • (-z τ + s₀)) τ := by
      simpa [idealFastFilterField_def, s₀] using (hτ hmem1).sub_const s₀
    have hsm := hφ_d.smul hu_d
    refine hsm.congr_deriv ?_
    have hneg : -z τ + s₀ = -(z τ - s₀) := by abel
    rw [hneg, smul_neg, smul_neg, smul_smul, neg_add_cancel]
  have hint_eq := hg_ac.integral_eq_sub_of_ae_hasDerivAt hg_deriv
  rw [intervalIntegral.integral_zero] at hint_eq
  have hgt : g t = g t₀ := eq_of_sub_eq_zero hint_eq.symm
  have hmul := congrArg (fun v : WithNorm (∀ i, U i) νU ↦ Real.exp (-t / ε) • v) hgt
  dsimp [g] at hmul
  rw [smul_smul, smul_smul, ← Real.exp_add, ← Real.exp_add] at hmul
  have hexp0 : -t / ε + t / ε = 0 := by
    field_simp [hε.ne']
    ring
  have hexp1 : -t / ε + t₀ / ε = -((t - t₀) / ε) := by ring
  rw [hexp0, Real.exp_zero, one_smul, hexp1] at hmul
  exact hmul

/-- **Exponential tracking of the static safety filter under frozen-state dynamic relaxation
`\eqref{eq:qp_solutionReLU_dyna_approx}`**: `‖z(t) - s(x)‖ ≤ exp (-(t - t₀) / ε) * ‖z(t₀) - s(x)‖`
for any definite seminorm `νU` on `∀ i, U i`. -/
theorem norm_sub_staticFilter_le_of_dynamicRelaxation {νE : Seminorm ℝ (∀ i, E i)}
    (νU : Seminorm ℝ (∀ i, U i)) [IsDefiniteSeminorm νU]
    {f : ∀ i, (∀ j, E j) → E i} {B : ∀ i, U i →L[ℝ] E i} {κ : ∀ i, E i → U i}
    {w : ∀ i, E i} {h : ∀ i, E i → ℝ} {α : Fin N → ℝ → ℝ}
    (x : WithNorm (∀ i, E i) νE) {ε t₀ t₁ : ℝ} (hε : 0 < ε) (ht₀₁ : t₀ ≤ t₁)
    {z : ℝ → WithNorm (∀ i, U i) νU} (hz_ac : AbsolutelyContinuousOnInterval z t₀ t₁)
    (hz_ode : ∀ᵐ t ∂volume.restrict (Icc t₀ t₁),
      HasDerivAt z (idealFastFilterField νE νU f B κ w h α ε x (z t)) t)
    {t : ℝ} (ht : t ∈ Icc t₀ t₁) :
    ‖z t - staticFilter νE νU f B κ w h α x‖ ≤
      Real.exp (-((t - t₀) / ε)) * ‖z t₀ - staticFilter νE νU f B κ w h α x‖ := by
  rw [eq_exp_smul_sub_staticFilter νU x hε ht₀₁ hz_ac hz_ode ht, norm_smul,
    Real.norm_of_nonneg (Real.exp_pos _).le]

end DynamicRelaxation

/-! ### 2. Measurement-Based Local Dynamic Filter and Perturbed Static Filter -/

section LocalDynamicFilter

variable {N : ℕ} {E U : Fin N → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
  [∀ i, NormedAddCommGroup (U i)] [∀ i, InnerProductSpace ℝ (U i)] [∀ i, FiniteDimensional ℝ (U i)]

/-- Measurement-based local CBF residual
`η̂ᵢ(x; x̂̇ᵢ) := ⟪∇hᵢ(xᵢ), x̂̇ᵢ - Bᵢ zᵢ⟫_ℝ + αᵢ(hᵢ(xᵢ))` (`\eqref{eq:s_hat}`). -/
noncomputable def etaHat (νE : Seminorm ℝ (∀ i, E i))
    (B : ∀ i, U i →L[ℝ] E i) (h : ∀ i, E i → ℝ) (α : Fin N → ℝ → ℝ)
    (i : Fin N) (x : WithNorm (∀ i, E i) νE) (z_i : U i) (xHatDot_i : E i) : ℝ :=
  ⟪rieGrad (h i) (x.val i), xHatDot_i - B i z_i⟫_ℝ + α i (h i (x.val i))

omit [∀ i, FiniteDimensional ℝ (U i)] in
/-- Definitional expansion of `etaHat`. -/
theorem etaHat_def (νE : Seminorm ℝ (∀ i, E i))
    (B : ∀ i, U i →L[ℝ] E i) (h : ∀ i, E i → ℝ) (α : Fin N → ℝ → ℝ)
    (i : Fin N) (x : WithNorm (∀ i, E i) νE) (z_i : U i) (xHatDot_i : E i) :
    etaHat νE B h α i x z_i xHatDot_i =
      ⟪rieGrad (h i) (x.val i), xHatDot_i - B i z_i⟫_ℝ + α i (h i (x.val i)) := rfl

omit [∀ i, FiniteDimensional ℝ (U i)] in
/-- Evaluation formula for `etaHat`. -/
@[simp, grind =]
theorem etaHat_apply (νE : Seminorm ℝ (∀ i, E i))
    (B : ∀ i, U i →L[ℝ] E i) (h : ∀ i, E i → ℝ) (α : Fin N → ℝ → ℝ)
    (i : Fin N) (x : WithNorm (∀ i, E i) νE) (z_i : U i) (xHatDot_i : E i) :
    etaHat νE B h α i x z_i xHatDot_i =
      ⟪rieGrad (h i) (x.val i), xHatDot_i - B i z_i⟫_ℝ + α i (h i (x.val i)) := rfl

/-- Local measurement-based dynamic filter component
`s̃ᵢ(xᵢ, zᵢ; x̂̇ᵢ) := max(0, -η̂ᵢ(x; x̂̇ᵢ)) dᵢ(xᵢ)` (`\eqref{eq:tts_meas}`). -/
noncomputable def dynamicFilterSub (νE : Seminorm ℝ (∀ i, E i))
    (B : ∀ i, U i →L[ℝ] E i) (h : ∀ i, E i → ℝ) (α : Fin N → ℝ → ℝ)
    (i : Fin N) (x : WithNorm (∀ i, E i) νE) (z_i : U i) (xHatDot_i : E i) : U i :=
  max 0 (-etaHat νE B h α i x z_i xHatDot_i) • normalizedControlDir (B i) (h i) (x.val i)

/-- Definitional expansion of `dynamicFilterSub`. -/
theorem dynamicFilterSub_def (νE : Seminorm ℝ (∀ i, E i))
    (B : ∀ i, U i →L[ℝ] E i) (h : ∀ i, E i → ℝ) (α : Fin N → ℝ → ℝ)
    (i : Fin N) (x : WithNorm (∀ i, E i) νE) (z_i : U i) (xHatDot_i : E i) :
    dynamicFilterSub νE B h α i x z_i xHatDot_i =
      max 0 (-etaHat νE B h α i x z_i xHatDot_i) •
        normalizedControlDir (B i) (h i) (x.val i) := rfl

/-- Evaluation formula for `dynamicFilterSub`. -/
@[simp, grind =]
theorem dynamicFilterSub_apply (νE : Seminorm ℝ (∀ i, E i))
    (B : ∀ i, U i →L[ℝ] E i) (h : ∀ i, E i → ℝ) (α : Fin N → ℝ → ℝ)
    (i : Fin N) (x : WithNorm (∀ i, E i) νE) (z_i : U i) (xHatDot_i : E i) :
    dynamicFilterSub νE B h α i x z_i xHatDot_i =
      max 0 (-etaHat νE B h α i x z_i xHatDot_i) •
        normalizedControlDir (B i) (h i) (x.val i) := rfl

/-- Stacked local dynamic filter map `s̃(x, z; x̂̇)` in `WithNorm (∀ i, U i) νU`
(`\eqref{eq:tts_meas}`). -/
noncomputable def dynamicFilterMap (νE : Seminorm ℝ (∀ i, E i)) (νU : Seminorm ℝ (∀ i, U i))
    (B : ∀ i, U i →L[ℝ] E i) (h : ∀ i, E i → ℝ) (α : Fin N → ℝ → ℝ)
    (x : WithNorm (∀ i, E i) νE) (z : WithNorm (∀ i, U i) νU) (xHatDot : ∀ i, E i) :
    WithNorm (∀ i, U i) νU :=
  ⟨fun i ↦ dynamicFilterSub νE B h α i x (z.val i) (xHatDot i)⟩

/-- Definitional expansion of `dynamicFilterMap`. -/
theorem dynamicFilterMap_def (νE : Seminorm ℝ (∀ i, E i)) (νU : Seminorm ℝ (∀ i, U i))
    (B : ∀ i, U i →L[ℝ] E i) (h : ∀ i, E i → ℝ) (α : Fin N → ℝ → ℝ)
    (x : WithNorm (∀ i, E i) νE) (z : WithNorm (∀ i, U i) νU) (xHatDot : ∀ i, E i) :
    dynamicFilterMap νE νU B h α x z xHatDot =
      ⟨fun i ↦ dynamicFilterSub νE B h α i x (z.val i) (xHatDot i)⟩ := rfl

/-- Componentwise evaluation formula for `dynamicFilterMap`. -/
@[simp, grind =]
theorem dynamicFilterMap_apply (νE : Seminorm ℝ (∀ i, E i)) (νU : Seminorm ℝ (∀ i, U i))
    (B : ∀ i, U i →L[ℝ] E i) (h : ∀ i, E i → ℝ) (α : Fin N → ℝ → ℝ)
    (x : WithNorm (∀ i, E i) νE) (z : WithNorm (∀ i, U i) νU) (xHatDot : ∀ i, E i)
    (i : Fin N) :
    (dynamicFilterMap νE νU B h α x z xHatDot).val i =
      dynamicFilterSub νE B h α i x (z.val i) (xHatDot i) := rfl

/-- Implemented fast filter vector field `G̃(x, z; x̂̇) := ε⁻¹ • (-z + s̃(x, z; x̂̇))`
(`\eqref{eq:tts_meas_z}`). -/
noncomputable def dynamicFastFilterField (νE : Seminorm ℝ (∀ i, E i))
    (νU : Seminorm ℝ (∀ i, U i)) (B : ∀ i, U i →L[ℝ] E i) (h : ∀ i, E i → ℝ)
    (α : Fin N → ℝ → ℝ) (ε : ℝ) (x : WithNorm (∀ i, E i) νE)
    (z : WithNorm (∀ i, U i) νU) (xHatDot : ∀ i, E i) : WithNorm (∀ i, U i) νU :=
  ε⁻¹ • (-z + dynamicFilterMap νE νU B h α x z xHatDot)

/-- Definitional expansion of `dynamicFastFilterField`. -/
theorem dynamicFastFilterField_def (νE : Seminorm ℝ (∀ i, E i))
    (νU : Seminorm ℝ (∀ i, U i)) (B : ∀ i, U i →L[ℝ] E i) (h : ∀ i, E i → ℝ)
    (α : Fin N → ℝ → ℝ) (ε : ℝ) (x : WithNorm (∀ i, E i) νE)
    (z : WithNorm (∀ i, U i) νU) (xHatDot : ∀ i, E i) :
    dynamicFastFilterField νE νU B h α ε x z xHatDot =
      ε⁻¹ • (-z + dynamicFilterMap νE νU B h α x z xHatDot) := rfl

/-- Componentwise evaluation formula for `dynamicFastFilterField`. -/
@[simp, grind =]
theorem dynamicFastFilterField_apply (νE : Seminorm ℝ (∀ i, E i))
    (νU : Seminorm ℝ (∀ i, U i)) (B : ∀ i, U i →L[ℝ] E i) (h : ∀ i, E i → ℝ)
    (α : Fin N → ℝ → ℝ) (ε : ℝ) (x : WithNorm (∀ i, E i) νE)
    (z : WithNorm (∀ i, U i) νU) (xHatDot : ∀ i, E i) (i : Fin N) :
    (dynamicFastFilterField νE νU B h α ε x z xHatDot).val i =
      ε⁻¹ • (-(z.val i) + dynamicFilterSub νE B h α i x (z.val i) (xHatDot i)) := rfl

/-- Perturbed static safety filter component
`s_{e,i}(x, e) := max(0, -ηᵢ(x) - ⟪∇hᵢ(xᵢ), eᵢ⟫_ℝ) dᵢ(xᵢ)`
(`\eqref{eq:perturbed_static_filter}`). -/
noncomputable def perturbedStaticFilterSub (νE : Seminorm ℝ (∀ i, E i))
    (f : ∀ i, (∀ j, E j) → E i) (B : ∀ i, U i →L[ℝ] E i) (κ : ∀ i, E i → U i)
    (w : ∀ i, E i) (h : ∀ i, E i → ℝ) (α : Fin N → ℝ → ℝ)
    (i : Fin N) (x e : WithNorm (∀ i, E i) νE) : U i :=
  max 0 (-cbfResidual νE f B κ w h α i x - ⟪rieGrad (h i) (x.val i), e.val i⟫_ℝ) •
    normalizedControlDir (B i) (h i) (x.val i)

/-- Definitional expansion of `perturbedStaticFilterSub`. -/
theorem perturbedStaticFilterSub_def (νE : Seminorm ℝ (∀ i, E i))
    (f : ∀ i, (∀ j, E j) → E i) (B : ∀ i, U i →L[ℝ] E i) (κ : ∀ i, E i → U i)
    (w : ∀ i, E i) (h : ∀ i, E i → ℝ) (α : Fin N → ℝ → ℝ)
    (i : Fin N) (x e : WithNorm (∀ i, E i) νE) :
    perturbedStaticFilterSub νE f B κ w h α i x e =
      max 0 (-cbfResidual νE f B κ w h α i x - ⟪rieGrad (h i) (x.val i), e.val i⟫_ℝ) •
        normalizedControlDir (B i) (h i) (x.val i) := rfl

/-- Perturbed static safety filter `s_e(x, e)` in `WithNorm (∀ i, U i) νU`
(`\eqref{eq:perturbed_static_filter}`). -/
noncomputable def perturbedStaticFilter (νE : Seminorm ℝ (∀ i, E i))
    (νU : Seminorm ℝ (∀ i, U i)) (f : ∀ i, (∀ j, E j) → E i)
    (B : ∀ i, U i →L[ℝ] E i) (κ : ∀ i, E i → U i) (w : ∀ i, E i)
    (h : ∀ i, E i → ℝ) (α : Fin N → ℝ → ℝ)
    (x e : WithNorm (∀ i, E i) νE) : WithNorm (∀ i, U i) νU :=
  ⟨fun i ↦ perturbedStaticFilterSub νE f B κ w h α i x e⟩

/-- Definitional expansion of `perturbedStaticFilter`. -/
theorem perturbedStaticFilter_def (νE : Seminorm ℝ (∀ i, E i))
    (νU : Seminorm ℝ (∀ i, U i)) (f : ∀ i, (∀ j, E j) → E i)
    (B : ∀ i, U i →L[ℝ] E i) (κ : ∀ i, E i → U i) (w : ∀ i, E i)
    (h : ∀ i, E i → ℝ) (α : Fin N → ℝ → ℝ)
    (x e : WithNorm (∀ i, E i) νE) :
    perturbedStaticFilter νE νU f B κ w h α x e =
      ⟨fun i ↦ perturbedStaticFilterSub νE f B κ w h α i x e⟩ := rfl

/-- Componentwise evaluation formula for `perturbedStaticFilter`. -/
@[simp, grind =]
theorem perturbedStaticFilter_apply (νE : Seminorm ℝ (∀ i, E i))
    (νU : Seminorm ℝ (∀ i, U i)) (f : ∀ i, (∀ j, E j) → E i)
    (B : ∀ i, U i →L[ℝ] E i) (κ : ∀ i, E i → U i) (w : ∀ i, E i)
    (h : ∀ i, E i → ℝ) (α : Fin N → ℝ → ℝ)
    (x e : WithNorm (∀ i, E i) νE) (i : Fin N) :
    (perturbedStaticFilter νE νU f B κ w h α x e).val i =
      perturbedStaticFilterSub νE f B κ w h α i x e := rfl

omit [∀ i, FiniteDimensional ℝ (U i)] in
/-- When `ẋᵢ = Fᵢ(x) + Bᵢ zᵢ + wᵢ` and `eᵢ = x̂̇ᵢ - ẋᵢ`, the measurement-based residual
`η̂ᵢ(x; x̂̇ᵢ)` equals `ηᵢ(x) + ⟪∇hᵢ(xᵢ), eᵢ⟫_ℝ` (`\eqref{eq:error_model}`). -/
theorem etaHat_eq_cbfResidual_add_inner {νE : Seminorm ℝ (∀ i, E i)}
    {f : ∀ i, (∀ j, E j) → E i} {B : ∀ i, U i →L[ℝ] E i} {κ : ∀ i, E i → U i}
    {w : ∀ i, E i} {h : ∀ i, E i → ℝ} {α : Fin N → ℝ → ℝ}
    {i : Fin N} {x : WithNorm (∀ i, E i) νE} {z_i : U i} {xDot_i xHatDot_i e_i : E i}
    (hxDot : xDot_i = f i x.val + B i (κ i (x.val i)) + B i z_i + w i)
    (herr : e_i = xHatDot_i - xDot_i) :
    etaHat νE B h α i x z_i xHatDot_i =
      cbfResidual νE f B κ w h α i x + ⟪rieGrad (h i) (x.val i), e_i⟫_ℝ := by
  have hvec : xHatDot_i - B i z_i = (f i x.val + B i (κ i (x.val i)) + w i) + e_i := by
    rw [herr, hxDot]
    abel
  simp only [etaHat_apply, cbfResidual_apply, hvec, inner_add_right]
  ring

/-- Componentwise equality between `dynamicFilterSub` and `perturbedStaticFilterSub` along the
coupled plant dynamics (`\eqref{eq:tts_meas}` and `\eqref{eq:perturbed_static_filter}`). -/
theorem dynamicFilterSub_eq_perturbedStaticFilterSub {νE : Seminorm ℝ (∀ i, E i)}
    {f : ∀ i, (∀ j, E j) → E i} {B : ∀ i, U i →L[ℝ] E i} {κ : ∀ i, E i → U i}
    {w : ∀ i, E i} {h : ∀ i, E i → ℝ} {α : Fin N → ℝ → ℝ}
    {i : Fin N} {x e : WithNorm (∀ i, E i) νE} {z_i : U i} {xDot_i xHatDot_i : E i}
    (hxDot : xDot_i = f i x.val + B i (κ i (x.val i)) + B i z_i + w i)
    (herr : e.val i = xHatDot_i - xDot_i) :
    dynamicFilterSub νE B h α i x z_i xHatDot_i =
      perturbedStaticFilterSub νE f B κ w h α i x e := by
  simp only [dynamicFilterSub_def, perturbedStaticFilterSub_def,
    etaHat_eq_cbfResidual_add_inner hxDot herr]
  ring_nf

/-- Equality `s̃(x, z; x̂̇) = s_e(x, e)` between the measurement-based dynamic filter and the
perturbed static safety filter (`\eqref{eq:tts_meas}` and `\eqref{eq:perturbed_static_filter}`). -/
theorem dynamicFilterMap_eq_perturbedStaticFilter {νE : Seminorm ℝ (∀ i, E i)}
    (νU : Seminorm ℝ (∀ i, U i))
    {f : ∀ i, (∀ j, E j) → E i} {B : ∀ i, U i →L[ℝ] E i} {κ : ∀ i, E i → U i}
    {w : ∀ i, E i} {h : ∀ i, E i → ℝ} {α : Fin N → ℝ → ℝ}
    {x e : WithNorm (∀ i, E i) νE} {z : WithNorm (∀ i, U i) νU}
    {xDot xHatDot : ∀ i, E i}
    (hxDot : ∀ i : Fin N, xDot i = f i x.val + B i (κ i (x.val i)) + B i (z.val i) + w i)
    (herr : ∀ i : Fin N, e.val i = xHatDot i - xDot i) :
    dynamicFilterMap νE νU B h α x z xHatDot =
      perturbedStaticFilter νE νU f B κ w h α x e := by
  ext i
  exact dynamicFilterSub_eq_perturbedStaticFilterSub (hxDot i) (herr i)

/-- At zero estimation error `e = 0`, the perturbed static filter component reduces to
`staticFilterSub`. -/
@[simp]
theorem perturbedStaticFilterSub_zero {νE : Seminorm ℝ (∀ i, E i)}
    (f : ∀ i, (∀ j, E j) → E i) (B : ∀ i, U i →L[ℝ] E i) (κ : ∀ i, E i → U i)
    (w : ∀ i, E i) (h : ∀ i, E i → ℝ) (α : Fin N → ℝ → ℝ)
    (i : Fin N) (x : WithNorm (∀ i, E i) νE) :
    perturbedStaticFilterSub νE f B κ w h α i x 0 =
      staticFilterSub νE f B κ w h α i x := by
  simp [perturbedStaticFilterSub_def, staticFilterSub_def]

/-- At zero estimation error `e = 0`, `perturbedStaticFilter x 0 = staticFilter x`. -/
@[simp]
theorem perturbedStaticFilter_zero {νE : Seminorm ℝ (∀ i, E i)}
    (νU : Seminorm ℝ (∀ i, U i))
    (f : ∀ i, (∀ j, E j) → E i) (B : ∀ i, U i →L[ℝ] E i) (κ : ∀ i, E i → U i)
    (w : ∀ i, E i) (h : ∀ i, E i → ℝ) (α : Fin N → ℝ → ℝ)
    (x : WithNorm (∀ i, E i) νE) :
    perturbedStaticFilter νE νU f B κ w h α x 0 =
      staticFilter νE νU f B κ w h α x := by
  ext i
  exact perturbedStaticFilterSub_zero f B κ w h α i x

/-- Under exact derivative measurements `x̂̇ = ẋ = F(x) + B z + w`, the measurement-based dynamic
filter `s̃(x, z; ẋ)` coincides identically with `s(x)`. -/
theorem dynamicFilterMap_eq_staticFilter_of_exact {νE : Seminorm ℝ (∀ i, E i)}
    (νU : Seminorm ℝ (∀ i, U i))
    {f : ∀ i, (∀ j, E j) → E i} {B : ∀ i, U i →L[ℝ] E i} {κ : ∀ i, E i → U i}
    {w : ∀ i, E i} {h : ∀ i, E i → ℝ} {α : Fin N → ℝ → ℝ}
    {x : WithNorm (∀ i, E i) νE} {z : WithNorm (∀ i, U i) νU} {xHatDot : ∀ i, E i}
    (hexact : ∀ i : Fin N, xHatDot i = f i x.val + B i (κ i (x.val i)) + B i (z.val i) + w i) :
    dynamicFilterMap νE νU B h α x z xHatDot = staticFilter νE νU f B κ w h α x := by
  have herr : ∀ i : Fin N, (0 : WithNorm (∀ j, E j) νE).val i = xHatDot i - xHatDot i := fun i ↦ by
    simp
  rw [dynamicFilterMap_eq_perturbedStaticFilter νU hexact herr, perturbedStaticFilter_zero]

/-- Mismatch between the implemented and ideal fast filter vector fields:
`G̃(x, z; x̂̇) - G(x, z) = ε⁻¹ • (s̃(x, z; x̂̇) - s(x))`. -/
theorem dynamicFastFilterField_sub_idealFastFilterField (νE : Seminorm ℝ (∀ i, E i))
    (νU : Seminorm ℝ (∀ i, U i)) (f : ∀ i, (∀ j, E j) → E i) (B : ∀ i, U i →L[ℝ] E i)
    (κ : ∀ i, E i → U i) (w : ∀ i, E i) (h : ∀ i, E i → ℝ) (α : Fin N → ℝ → ℝ)
    (ε : ℝ) (x : WithNorm (∀ i, E i) νE) (z : WithNorm (∀ i, U i) νU) (xHatDot : ∀ i, E i) :
    dynamicFastFilterField νE νU B h α ε x z xHatDot -
        idealFastFilterField νE νU f B κ w h α ε x z =
      ε⁻¹ • (dynamicFilterMap νE νU B h α x z xHatDot -
        staticFilter νE νU f B κ w h α x) := by
  rw [dynamicFastFilterField_def, idealFastFilterField_def, ← smul_sub]
  congr 1
  abel

end LocalDynamicFilter

/-! ### 3. Two-Time-Scale Closed-Loop Trajectories and Estimation Error -/

section ClosedLoopTrajectories

variable {N : ℕ} {E U : Fin N → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
  [∀ i, NormedAddCommGroup (U i)] [∀ i, InnerProductSpace ℝ (U i)]

/-- Solution predicate for the coupled two-time-scale closed-loop dynamics `\eqref{eq:tts_meas}` on
`[t₀, t₁]`:
`x'(t) = F(x t) + B (z t) + w` and `z'(t) = ε⁻¹ • (-z t + s̃(x t, z t; x̂̇ t))` a.e. -/
def IsTwoTimeScaleTraj [∀ i, FiniteDimensional ℝ (E i)] [∀ i, FiniteDimensional ℝ (U i)]
    (νE : Seminorm ℝ (∀ i, E i))
    (νU : Seminorm ℝ (∀ i, U i)) [IsDefiniteSeminorm νU]
    (f : ∀ i, (∀ j, E j) → E i) (B : ∀ i, U i →L[ℝ] E i) (κ : ∀ i, E i → U i)
    (w : ∀ i, E i) (h : ∀ i, E i → ℝ) (α : Fin N → ℝ → ℝ)
    (D : Set (WithNorm (∀ i, E i) νE)) (ε t₀ t₁ : ℝ)
    (x : ℝ → WithNorm (∀ i, E i) νE) (z : ℝ → WithNorm (∀ i, U i) νU)
    (xHatDot : ℝ → (∀ i, E i)) : Prop :=
  0 < ε ∧ t₀ ≤ t₁ ∧
    AbsolutelyContinuousOnInterval x t₀ t₁ ∧
    AbsolutelyContinuousOnInterval z t₀ t₁ ∧
    (∀ t ∈ Icc t₀ t₁, x t ∈ D) ∧
    (∀ᵐ t ∂volume.restrict (Icc t₀ t₁),
      HasDerivAt x
        (nominalField νE f (fun i ↦ (B i).toLinearMap) κ (x t) +
          blockDiagCLM νU νE B (z t) + ⟨w⟩) t) ∧
    (∀ᵐ t ∂volume.restrict (Icc t₀ t₁),
      HasDerivAt z (dynamicFastFilterField νE νU B h α ε (x t) (z t) (xHatDot t)) t)

/-- Definitional expansion of `IsTwoTimeScaleTraj`. -/
theorem isTwoTimeScaleTraj_def [∀ i, FiniteDimensional ℝ (E i)] [∀ i, FiniteDimensional ℝ (U i)]
    (νE : Seminorm ℝ (∀ i, E i))
    (νU : Seminorm ℝ (∀ i, U i)) [IsDefiniteSeminorm νU]
    (f : ∀ i, (∀ j, E j) → E i) (B : ∀ i, U i →L[ℝ] E i) (κ : ∀ i, E i → U i)
    (w : ∀ i, E i) (h : ∀ i, E i → ℝ) (α : Fin N → ℝ → ℝ)
    (D : Set (WithNorm (∀ i, E i) νE)) (ε t₀ t₁ : ℝ)
    (x : ℝ → WithNorm (∀ i, E i) νE) (z : ℝ → WithNorm (∀ i, U i) νU)
    (xHatDot : ℝ → (∀ i, E i)) :
    IsTwoTimeScaleTraj νE νU f B κ w h α D ε t₀ t₁ x z xHatDot =
      (0 < ε ∧ t₀ ≤ t₁ ∧
        AbsolutelyContinuousOnInterval x t₀ t₁ ∧
        AbsolutelyContinuousOnInterval z t₀ t₁ ∧
        (∀ t ∈ Icc t₀ t₁, x t ∈ D) ∧
        (∀ᵐ t ∂volume.restrict (Icc t₀ t₁),
          HasDerivAt x
            (nominalField νE f (fun i ↦ (B i).toLinearMap) κ (x t) +
              blockDiagCLM νU νE B (z t) + ⟨w⟩) t) ∧
        (∀ᵐ t ∂volume.restrict (Icc t₀ t₁),
          HasDerivAt z (dynamicFastFilterField νE νU B h α ε (x t) (z t) (xHatDot t)) t)) :=
  rfl

/-- Unfolding characterization of `IsTwoTimeScaleTraj`. -/
@[simp, grind =]
theorem isTwoTimeScaleTraj_iff [∀ i, FiniteDimensional ℝ (E i)] [∀ i, FiniteDimensional ℝ (U i)]
    {νE : Seminorm ℝ (∀ i, E i)}
    {νU : Seminorm ℝ (∀ i, U i)} [IsDefiniteSeminorm νU]
    {f : ∀ i, (∀ j, E j) → E i} {B : ∀ i, U i →L[ℝ] E i} {κ : ∀ i, E i → U i}
    {w : ∀ i, E i} {h : ∀ i, E i → ℝ} {α : Fin N → ℝ → ℝ}
    {D : Set (WithNorm (∀ i, E i) νE)} {ε t₀ t₁ : ℝ}
    {x : ℝ → WithNorm (∀ i, E i) νE} {z : ℝ → WithNorm (∀ i, U i) νU}
    {xHatDot : ℝ → (∀ i, E i)} :
    IsTwoTimeScaleTraj νE νU f B κ w h α D ε t₀ t₁ x z xHatDot ↔
      0 < ε ∧ t₀ ≤ t₁ ∧
        AbsolutelyContinuousOnInterval x t₀ t₁ ∧
        AbsolutelyContinuousOnInterval z t₀ t₁ ∧
        (∀ t ∈ Icc t₀ t₁, x t ∈ D) ∧
        (∀ᵐ t ∂volume.restrict (Icc t₀ t₁),
          HasDerivAt x
            (nominalField νE f (fun i ↦ (B i).toLinearMap) κ (x t) +
              blockDiagCLM νU νE B (z t) + ⟨w⟩) t) ∧
        (∀ᵐ t ∂volume.restrict (Icc t₀ t₁),
          HasDerivAt z (dynamicFastFilterField νE νU B h α ε (x t) (z t) (xHatDot t)) t) :=
  Iff.rfl

/-- Solution predicate for the ideal static filtered closed-loop system `\eqref{eq:filtered_system}`
on `[t₀, t₁]`. -/
def IsFilteredTraj [∀ i, FiniteDimensional ℝ (E i)] [∀ i, FiniteDimensional ℝ (U i)]
    (νE : Seminorm ℝ (∀ i, E i))
    (νU : Seminorm ℝ (∀ i, U i)) [IsDefiniteSeminorm νU]
    (f : ∀ i, (∀ j, E j) → E i) (B : ∀ i, U i →L[ℝ] E i) (κ : ∀ i, E i → U i)
    (w : ∀ i, E i) (h : ∀ i, E i → ℝ) (α : Fin N → ℝ → ℝ)
    (D : Set (WithNorm (∀ i, E i) νE)) (t₀ t₁ : ℝ)
    (xs : ℝ → WithNorm (∀ i, E i) νE) : Prop :=
  t₀ ≤ t₁ ∧
    AbsolutelyContinuousOnInterval xs t₀ t₁ ∧
    (∀ t ∈ Icc t₀ t₁, xs t ∈ D) ∧
    (∀ᵐ t ∂volume.restrict (Icc t₀ t₁),
      HasDerivAt xs (filteredVectorField νE νU f B κ w h α (xs t)) t)

/-- Definitional expansion of `IsFilteredTraj`. -/
theorem isFilteredTraj_def [∀ i, FiniteDimensional ℝ (E i)] [∀ i, FiniteDimensional ℝ (U i)]
    (νE : Seminorm ℝ (∀ i, E i))
    (νU : Seminorm ℝ (∀ i, U i)) [IsDefiniteSeminorm νU]
    (f : ∀ i, (∀ j, E j) → E i) (B : ∀ i, U i →L[ℝ] E i) (κ : ∀ i, E i → U i)
    (w : ∀ i, E i) (h : ∀ i, E i → ℝ) (α : Fin N → ℝ → ℝ)
    (D : Set (WithNorm (∀ i, E i) νE)) (t₀ t₁ : ℝ)
    (xs : ℝ → WithNorm (∀ i, E i) νE) :
    IsFilteredTraj νE νU f B κ w h α D t₀ t₁ xs =
      (t₀ ≤ t₁ ∧
        AbsolutelyContinuousOnInterval xs t₀ t₁ ∧
        (∀ t ∈ Icc t₀ t₁, xs t ∈ D) ∧
        (∀ᵐ t ∂volume.restrict (Icc t₀ t₁),
          HasDerivAt xs (filteredVectorField νE νU f B κ w h α (xs t)) t)) :=
  rfl

/-- Unfolding characterization of `IsFilteredTraj`. -/
@[simp, grind =]
theorem isFilteredTraj_iff [∀ i, FiniteDimensional ℝ (E i)] [∀ i, FiniteDimensional ℝ (U i)]
    {νE : Seminorm ℝ (∀ i, E i)}
    {νU : Seminorm ℝ (∀ i, U i)} [IsDefiniteSeminorm νU]
    {f : ∀ i, (∀ j, E j) → E i} {B : ∀ i, U i →L[ℝ] E i} {κ : ∀ i, E i → U i}
    {w : ∀ i, E i} {h : ∀ i, E i → ℝ} {α : Fin N → ℝ → ℝ}
    {D : Set (WithNorm (∀ i, E i) νE)} {t₀ t₁ : ℝ}
    {xs : ℝ → WithNorm (∀ i, E i) νE} :
    IsFilteredTraj νE νU f B κ w h α D t₀ t₁ xs ↔
      t₀ ≤ t₁ ∧
        AbsolutelyContinuousOnInterval xs t₀ t₁ ∧
        (∀ t ∈ Icc t₀ t₁, xs t ∈ D) ∧
        (∀ᵐ t ∂volume.restrict (Icc t₀ t₁),
          HasDerivAt xs (filteredVectorField νE νU f B κ w h α (xs t)) t) :=
  Iff.rfl

/-- Forward invariance of `networkSafeSet` restated directly for `IsFilteredTraj`. -/
theorem networkSafeSet_forward_invariant_of_isFilteredTraj
    [∀ i, FiniteDimensional ℝ (E i)] [∀ i, FiniteDimensional ℝ (U i)]
    {νE : Seminorm ℝ (∀ i, E i)}
    [IsDefiniteSeminorm νE] (νU : Seminorm ℝ (∀ i, U i)) [IsDefiniteSeminorm νU]
    {f : ∀ i, (∀ j, E j) → E i} {B : ∀ i, U i →L[ℝ] E i} {κ : ∀ i, E i → U i}
    {w : ∀ i, E i} {h : ∀ i, E i → ℝ} {α : Fin N → ℝ → ℝ}
    (hα : ∀ i : Fin N, IsExtendedClassKInf (α i)) (hh : ∀ i : Fin N, ContDiff ℝ 1 (h i))
    {D : Set (WithNorm (∀ i, E i) νE)} (hfeas : ∀ x ∈ D, IsQPFeasible νE f B κ w h α x)
    {xs : ℝ → WithNorm (∀ i, E i) νE} {t₀ t₁ : ℝ}
    (htraj : IsFilteredTraj νE νU f B κ w h α D t₀ t₁ xs)
    (hx₀ : xs t₀ ∈ networkSafeSet νE D h) :
    ∀ t ∈ Icc t₀ t₁, xs t ∈ networkSafeSet νE D h :=
  networkSafeSet_forward_invariant νU hα hh hfeas htraj.1 htraj.2.1 htraj.2.2.1 htraj.2.2.2 hx₀

/-- Derivative estimation error `e(t) := x̂̇(t) - ẋ(t)` (`\eqref{eq:error_model}`) in
`WithNorm (∀ i, E i) νE`. -/
noncomputable def estimationError (νE : Seminorm ℝ (∀ i, E i))
    (x : ℝ → WithNorm (∀ i, E i) νE) (xHatDot : ℝ → (∀ i, E i)) (t : ℝ) :
    WithNorm (∀ i, E i) νE :=
  ⟨xHatDot t - (deriv x t).val⟩

/-- Definitional expansion of `estimationError`. -/
theorem estimationError_def (νE : Seminorm ℝ (∀ i, E i))
    (x : ℝ → WithNorm (∀ i, E i) νE) (xHatDot : ℝ → (∀ i, E i)) (t : ℝ) :
    estimationError νE x xHatDot t = ⟨xHatDot t - (deriv x t).val⟩ := rfl

/-- Componentwise evaluation formula for `estimationError`. -/
@[simp, grind =]
theorem estimationError_apply (νE : Seminorm ℝ (∀ i, E i))
    (x : ℝ → WithNorm (∀ i, E i) νE) (xHatDot : ℝ → (∀ i, E i)) (t : ℝ) (i : Fin N) :
    (estimationError νE x xHatDot t).val i = xHatDot t i - (deriv x t).val i := rfl

/-- Along any two-time-scale trajectory `IsTwoTimeScaleTraj`, `s̃(x t, z t; x̂̇ t)` agrees almost
everywhere on `[t₀, t₁]` with the perturbed static safety filter `s_e(x t, e t)`. -/
theorem ae_dynamicFilterMap_eq_perturbedStaticFilter
    [∀ i, FiniteDimensional ℝ (E i)] [∀ i, FiniteDimensional ℝ (U i)]
    {νE : Seminorm ℝ (∀ i, E i)} [IsDefiniteSeminorm νE]
    (νU : Seminorm ℝ (∀ i, U i)) [IsDefiniteSeminorm νU]
    {f : ∀ i, (∀ j, E j) → E i} {B : ∀ i, U i →L[ℝ] E i} {κ : ∀ i, E i → U i}
    {w : ∀ i, E i} {h : ∀ i, E i → ℝ} {α : Fin N → ℝ → ℝ}
    {D : Set (WithNorm (∀ i, E i) νE)} {ε t₀ t₁ : ℝ}
    {x : ℝ → WithNorm (∀ i, E i) νE} {z : ℝ → WithNorm (∀ i, U i) νU}
    {xHatDot : ℝ → (∀ i, E i)}
    (htraj : IsTwoTimeScaleTraj νE νU f B κ w h α D ε t₀ t₁ x z xHatDot) :
    ∀ᵐ t ∂volume.restrict (Icc t₀ t₁),
      dynamicFilterMap νE νU B h α (x t) (z t) (xHatDot t) =
        perturbedStaticFilter νE νU f B κ w h α (x t) (estimationError νE x xHatDot t) := by
  filter_upwards [htraj.2.2.2.2.2.1] with t ht_ode
  have hxDot : ∀ i : Fin N, (deriv x t).val i =
      f i (x t).val + B i (κ i ((x t).val i)) + B i ((z t).val i) + w i := fun i ↦ by
    rw [ht_ode.deriv]
    simp [nominalField_apply, blockDiagCLM_apply]
  exact dynamicFilterMap_eq_perturbedStaticFilter νU hxDot fun i ↦
    estimationError_apply νE x xHatDot t i

end ClosedLoopTrajectories

end Papers.arxiv_2603_03632
