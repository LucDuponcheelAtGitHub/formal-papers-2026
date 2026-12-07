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

public import Papers.arxiv_2603_03632.TrackingError

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp

/-!
# Trajectory Deviation Bound Between Dynamic and Static Safety Filters (Theorem 1)

Formalizes Theorem 1 (`thm:traj_deviation`) of Sections 3.2 and 4.2 of
*Local Safety Filters for Networked Systems via Two-Time-Scale Design* (`arXiv:2603.03632v3`,
lines 518–538 and 650–722), bounding the trajectory mismatch `‖x(t) - x_s(t)‖` between the
two-time-scale filtered closed-loop system (`IsTwoTimeScaleTraj`) and the ideal static filtered
closed-loop system (`IsFilteredTraj`) in terms of the nominal contraction rate `c_F < 0`,
cumulative filter activation duration `T_A(t)`, time-scale separation `ε`, and derivative
estimation error `ē`.

## Main declarations

* `Papers.arxiv_2603_03632.filterInactiveSet`,
  `Papers.arxiv_2603_03632.filterActiveSet`,
  `Papers.arxiv_2603_03632.filterActiveTime`: inactive time set `I`, active time set
  `A = [t₀, t₁] \ I`, and cumulative filter activation duration `T_A(t) = ∫_{t₀}^t 1_A(τ) dτ`.
* `Papers.arxiv_2603_03632.thm_trajectoryDeviation`,
  `Papers.arxiv_2603_03632.thm_trajectoryDeviation_exists_lipschitz`: Theorem 1 trajectory
  deviation bound `\eqref{eq:tilde_x_simplified_bound}`.

## Source correspondence

* `main_final_long.tex` (`arXiv:2603.03632v3`), Section 3.2
  (lines 518–538) and Section 4.2 (lines 650–722): `thm:traj_deviation`,
  `eq:tilde_x_simplified_bound`, and
  `eq:delta_dini_ineq_simplified`–`eq:delta_with_cF_only_simplified`.

## Formalization Notes

* Requires `Papers.arxiv_2603_03632.IsBlockMonotone` on `νU`,
  `Papers.arxiv_2603_03632.IsStrongWellPosedFilter` on `D`, and time-invariant disturbance `w`;
  see `Papers/arxiv_2603_03632/Counterexamples.lean` and `README.md#formalization-notes`.
-/

@[expose] public section

open Filter Function MeasureTheory Metric NormedSpace ODE Set
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2603_03632

section TrajectoryDeviationBound

variable {N : ℕ} {E U : Fin N → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
  [∀ i, NormedAddCommGroup (U i)] [∀ i, InnerProductSpace ℝ (U i)] [∀ i, FiniteDimensional ℝ (U i)]

/-- Inactive filter time set `I := {t ∈ [t₀, t₁] | s(x(t)) = 0 ∧ s(x_s(t)) = 0}` (Theorem 1). -/
def filterInactiveSet (νE : Seminorm ℝ (∀ i, E i)) (νU : Seminorm ℝ (∀ i, U i))
    (f : ∀ i, (∀ j, E j) → E i) (B : ∀ i, U i →L[ℝ] E i) (κ : ∀ i, E i → U i)
    (w : ∀ i, E i) (h : ∀ i, E i → ℝ) (α : Fin N → ℝ → ℝ)
    (x xs : ℝ → WithNorm (∀ i, E i) νE) (t₀ t₁ : ℝ) : Set ℝ :=
  {t ∈ Icc t₀ t₁ |
    staticFilter νE νU f B κ w h α (x t) = 0 ∧
    staticFilter νE νU f B κ w h α (xs t) = 0}

/-- Definitional expansion of `filterInactiveSet`. -/
theorem filterInactiveSet_def (νE : Seminorm ℝ (∀ i, E i)) (νU : Seminorm ℝ (∀ i, U i))
    (f : ∀ i, (∀ j, E j) → E i) (B : ∀ i, U i →L[ℝ] E i) (κ : ∀ i, E i → U i)
    (w : ∀ i, E i) (h : ∀ i, E i → ℝ) (α : Fin N → ℝ → ℝ)
    (x xs : ℝ → WithNorm (∀ i, E i) νE) (t₀ t₁ : ℝ) :
    filterInactiveSet νE νU f B κ w h α x xs t₀ t₁ =
      {t ∈ Icc t₀ t₁ |
        staticFilter νE νU f B κ w h α (x t) = 0 ∧
        staticFilter νE νU f B κ w h α (xs t) = 0} := rfl

/-- Active filter time set `A := [t₀, t₁] \ I` where at least one of the two filters `s(x(t))` or
`s(x_s(t))` is active (Theorem 1). -/
def filterActiveSet (νE : Seminorm ℝ (∀ i, E i)) (νU : Seminorm ℝ (∀ i, U i))
    (f : ∀ i, (∀ j, E j) → E i) (B : ∀ i, U i →L[ℝ] E i) (κ : ∀ i, E i → U i)
    (w : ∀ i, E i) (h : ∀ i, E i → ℝ) (α : Fin N → ℝ → ℝ)
    (x xs : ℝ → WithNorm (∀ i, E i) νE) (t₀ t₁ : ℝ) : Set ℝ :=
  Icc t₀ t₁ \ filterInactiveSet νE νU f B κ w h α x xs t₀ t₁

/-- Definitional expansion of `filterActiveSet`. -/
theorem filterActiveSet_def (νE : Seminorm ℝ (∀ i, E i)) (νU : Seminorm ℝ (∀ i, U i))
    (f : ∀ i, (∀ j, E j) → E i) (B : ∀ i, U i →L[ℝ] E i) (κ : ∀ i, E i → U i)
    (w : ∀ i, E i) (h : ∀ i, E i → ℝ) (α : Fin N → ℝ → ℝ)
    (x xs : ℝ → WithNorm (∀ i, E i) νE) (t₀ t₁ : ℝ) :
    filterActiveSet νE νU f B κ w h α x xs t₀ t₁ =
      Icc t₀ t₁ \ filterInactiveSet νE νU f B κ w h α x xs t₀ t₁ := rfl

/-- Cumulative filter activation duration `T_A(t) := ∫ τ in t₀..t, 1_A(τ) dτ` (Theorem 1). -/
noncomputable def filterActiveTime (νE : Seminorm ℝ (∀ i, E i)) (νU : Seminorm ℝ (∀ i, U i))
    (f : ∀ i, (∀ j, E j) → E i) (B : ∀ i, U i →L[ℝ] E i) (κ : ∀ i, E i → U i)
    (w : ∀ i, E i) (h : ∀ i, E i → ℝ) (α : Fin N → ℝ → ℝ)
    (x xs : ℝ → WithNorm (∀ i, E i) νE) (t₀ t₁ t : ℝ) : ℝ :=
  ∫ τ in t₀..t,
    (filterActiveSet νE νU f B κ w h α x xs t₀ t₁).indicator (fun _ ↦ (1 : ℝ)) τ

/-- Definitional expansion of `filterActiveTime`. -/
theorem filterActiveTime_def (νE : Seminorm ℝ (∀ i, E i)) (νU : Seminorm ℝ (∀ i, U i))
    (f : ∀ i, (∀ j, E j) → E i) (B : ∀ i, U i →L[ℝ] E i) (κ : ∀ i, E i → U i)
    (w : ∀ i, E i) (h : ∀ i, E i → ℝ) (α : Fin N → ℝ → ℝ)
    (x xs : ℝ → WithNorm (∀ i, E i) νE) (t₀ t₁ t : ℝ) :
    filterActiveTime νE νU f B κ w h α x xs t₀ t₁ t =
      ∫ τ in t₀..t,
        (filterActiveSet νE νU f B κ w h α x xs t₀ t₁).indicator (fun _ ↦ (1 : ℝ)) τ := rfl

/-- **Trajectory deviation bound (`Theorem thm:traj_deviation`)**:
between a two-time-scale trajectory `(x, z)` of `\eqref{eq:tts_meas}` and a reference trajectory
`x_s` of `\eqref{eq:filtered_system}` on `[t₀, t₁]`, under open convex `D`, `c_F`-contractivity of
`F`, strong well-posedness, block-monotonicity of `νU`, and `ε⁻¹ > l_{s,x} * ‖B‖`:
`‖x(t) - x_s(t)‖ ≤ exp (c_F * (t - t₀) + ‖B‖ * l_{s,x} * T_A(t)) * ‖x(t₀) - x_s(t₀)‖ +`
`  ‖B‖ * exp (‖B‖ * l_{s,x} * T_A(t)) *`
`    (‖z(t₀) - s(x(t₀))‖ / (ε⁻¹ - l_{s,x} * ‖B‖) + E(ε, t₁) / |c_F|)`. -/
theorem thm_trajectoryDeviation {νE : Seminorm ℝ (∀ i, E i)} [IsDefiniteSeminorm νE]
    (νU : Seminorm ℝ (∀ i, U i)) [IsDefiniteSeminorm νU] (hblock : IsBlockMonotone νU)
    {f : ∀ i, (∀ j, E j) → E i} {B : ∀ i, U i →L[ℝ] E i} {κ : ∀ i, E i → U i}
    {w : ∀ i, E i} {h : ∀ i, E i → ℝ} {α : Fin N → ℝ → ℝ}
    {D X : Set (WithNorm (∀ i, E i) νE)} (hD_open : IsOpen D) (hD_conv : Convex ℝ D)
    (hXD : X ⊆ D) (hX : IsCompact X)
    (hf : ∀ i : Fin N, ∀ x ∈ D, ∃ C : ℝ≥0, ∃ s ∈ 𝓝 x,
      LipschitzOnWith C (fun y : WithNorm (∀ j, E j) νE ↦ f i y.val) s)
    (hκ : ∀ i : Fin N, ∀ xi : E i, ∃ C : ℝ≥0, ∃ s ∈ 𝓝 xi, LipschitzOnWith C (κ i) s)
    (hh : ∀ i : Fin N, ContDiff ℝ 1 (h i))
    (hα : ∀ i : Fin N, Continuous (α i))
    (hwell : IsStrongWellPosedFilter νE f B κ w h α D)
    {c_F : ℝ}
    (hcon : IsContractiveOn D (nominalField νE f (fun i ↦ (B i).toLinearMap) κ) c_F)
    {l_sx : ℝ} (hl_sx_nn : 0 ≤ l_sx)
    (hl_sx : ∀ x ∈ X, ∀ y ∈ X,
      ‖staticFilter νE νU f B κ w h α x - staticFilter νE νU f B κ w h α y‖ ≤
        l_sx * ‖x - y‖)
    {ε t₀ t₁ : ℝ} {x xs : ℝ → WithNorm (∀ i, E i) νE} {z : ℝ → WithNorm (∀ i, U i) νU}
    {xHatDot : ℝ → (∀ i, E i)}
    (htraj_tts : IsTwoTimeScaleTraj νE νU f B κ w h α D ε t₀ t₁ x z xHatDot)
    (htraj_filt : IsFilteredTraj νE νU f B κ w h α D t₀ t₁ xs)
    (hxX : ∀ t ∈ Icc t₀ t₁, x t ∈ X) (hxsX : ∀ t ∈ Icc t₀ t₁, xs t ∈ X)
    (he_meas : AEStronglyMeasurable (estimationError νE x xHatDot)
      (volume.restrict (Icc t₀ t₁)))
    (he_ess : MeasureTheory.eLpNorm (estimationError νE x xHatDot) ⊤
      (volume.restrict (Icc t₀ t₁)) ≠ ⊤)
    (hgain : ε⁻¹ > l_sx * ‖blockDiagCLM νU νE B‖)
    {t : ℝ} (ht : t ∈ Icc t₀ t₁) :
    ‖x t - xs t‖ ≤
      Real.exp (c_F * (t - t₀) +
          l_sx * ‖blockDiagCLM νU νE B‖ *
            filterActiveTime νE νU f B κ w h α x xs t₀ t₁ t) *
          ‖x t₀ - xs t₀‖ +
        ‖blockDiagCLM νU νE B‖ *
          Real.exp (l_sx * ‖blockDiagCLM νU νE B‖ *
            filterActiveTime νE νU f B κ w h α x xs t₀ t₁ t) *
          (‖z t₀ - staticFilter νE νU f B κ w h α (x t₀)‖ /
              (ε⁻¹ - l_sx * ‖blockDiagCLM νU νE B‖) +
            dynamicFilterErrorBound ε l_sx ‖blockDiagCLM νU νE B‖
              (filteredFieldSupOn νE νU f B κ w h α x t₀ t₁)
              (filterGainSup νE νU B h X)
              (essSupNormOn (estimationError νE x xHatDot) (Icc t₀ t₁)) / |c_F|) := by
  obtain ⟨ht₀₁, hxs_ac, hxsD, hxs_ode⟩ := htraj_filt
  obtain ⟨hε, _, hx_ac, hz_ac, hxD, hx_ode, hz_ode⟩ := htraj_tts
  let B_clm := blockDiagCLM νU νE B
  let F_nom := nominalField νE f (fun i ↦ (B i).toLinearMap) κ
  let s := staticFilter νE νU f B κ w h α
  let I_set := filterInactiveSet νE νU f B κ w h α x xs t₀ t₁
  let A_set := filterActiveSet νE νU f B κ w h α x xs t₀ t₁
  let T_A := filterActiveTime νE νU f B κ w h α x xs t₀ t₁
  let lam : ℝ := ε⁻¹ - l_sx * ‖B_clm‖
  have hlam : 0 < lam := sub_pos.mpr hgain
  have hf_cont : ∀ i : Fin N, ContinuousOn (fun y : WithNorm (∀ j, E j) νE ↦ f i y.val) D :=
    fun i y hy ↦ by
      obtain ⟨C, nb, hnb, hlip⟩ := hf i y hy
      exact (hlip.continuousOn.continuousWithinAt (mem_of_mem_nhds hnb)).mono_of_mem_nhdsWithin
        (nhdsWithin_le_nhds hnb)
  have hκ_cont : ∀ i : Fin N, Continuous (κ i) := fun i ↦
    continuous_iff_continuousAt.mpr fun xi ↦ by
      obtain ⟨C, nb, hnb, hlip⟩ := hκ i xi
      exact hlip.continuousOn.continuousAt hnb
  let E_bd : ℝ := dynamicFilterErrorBound ε l_sx ‖B_clm‖
    (filteredFieldSupOn νE νU f B κ w h α x t₀ t₁)
    (filterGainSup νE νU B h X)
    (essSupNormOn (estimationError νE x xHatDot) (Icc t₀ t₁))
  have hz_bound : ∀ τ ∈ Icc t₀ t₁,
      ‖z τ - s (x τ)‖ ≤ Real.exp (-lam * (τ - t₀)) * ‖z t₀ - s (x t₀)‖ + E_bd := by
    intro τ hτ
    have hraw := prop_dynamicFilterError νU hblock hXD hX hf_cont hκ_cont hh hα hwell hl_sx_nn
      hl_sx ⟨hε, ht₀₁, hx_ac, hz_ac, hxD, hx_ode, hz_ode⟩ hxX he_meas he_ess hgain hτ
    have hexp_eq : -((ε⁻¹ - l_sx * ‖blockDiagCLM νU νE B‖) * (τ - t₀)) = -lam * (τ - t₀) := by
      dsimp [lam, B_clm]
      ring
    rwa [hexp_eq] at hraw
  have hs_contOn : ContinuousOn s D :=
    continuousOn_staticFilter νU hf_cont hκ_cont hh hα hwell
  have hx_cont : ContinuousOn x (Icc t₀ t₁) := (uIcc_of_le ht₀₁).symm ▸ hx_ac.continuousOn
  have hxs_cont : ContinuousOn xs (Icc t₀ t₁) :=
    (uIcc_of_le ht₀₁).symm ▸ hxs_ac.continuousOn
  have hsx_cont : ContinuousOn (fun τ ↦ s (x τ)) (Icc t₀ t₁) :=
    hs_contOn.comp hx_cont hxD
  have hsxs_cont : ContinuousOn (fun τ ↦ s (xs τ)) (Icc t₀ t₁) :=
    hs_contOn.comp hxs_cont hxsD
  have hI_closed : IsClosed I_set := by
    have hI_eq : I_set =
        {τ ∈ Icc t₀ t₁ | s (x τ) = 0} ∩ {τ ∈ Icc t₀ t₁ | s (xs τ) = 0} := by
      ext τ
      simp only [I_set, filterInactiveSet_def, mem_inter_iff, mem_ofPred_eq]
      tauto
    rw [hI_eq]
    exact (hsx_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton).inter
      (hsxs_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton)
  have hA_meas : MeasurableSet A_set := measurableSet_Icc.diff hI_closed.measurableSet
  let a : ℝ → ℝ := fun τ ↦ c_F + ‖B_clm‖ * l_sx * A_set.indicator (fun _ ↦ (1 : ℝ)) τ
  let b : ℝ → ℝ := fun τ ↦ ‖B_clm‖ * ‖z τ - s (x τ)‖
  have h1_int_full : IntervalIntegrable (A_set.indicator (fun _ ↦ (1 : ℝ))) volume t₀ t₁ :=
    ⟨(intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume t₀ t₁).1.indicator
        hA_meas,
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume t₀ t₁).2.indicator
        hA_meas⟩
  have ha_int : IntervalIntegrable a volume t₀ t₁ :=
    intervalIntegrable_const.add (h1_int_full.const_mul (‖B_clm‖ * l_sx))
  have hb_int : IntervalIntegrable b volume t₀ t₁ := by
    have hz_cont_uicc : ContinuousOn z (uIcc t₀ t₁) := hz_ac.continuousOn
    have hsx_cont_uicc : ContinuousOn (fun τ ↦ s (x τ)) (uIcc t₀ t₁) :=
      (uIcc_of_le ht₀₁).symm ▸ hsx_cont
    exact ((hz_cont_uicc.sub hsx_cont_uicc).norm.const_mul ‖B_clm‖).intervalIntegrable
  let xTilde : ℝ → WithNorm (∀ i, E i) νE := fun τ ↦ x τ - xs τ
  have hxTilde_ac : AbsolutelyContinuousOnInterval xTilde t₀ t₁ :=
    hx_ac.sub hxs_ac
  let v : ℝ → ℝ := fun τ ↦ ‖xTilde τ‖
  have hv_ac : AbsolutelyContinuousOnInterval v t₀ t₁ :=
    lipschitzWith_one_norm.comp_absolutelyContinuousOnInterval hxTilde_ac
  have hF_lip : ∀ y ∈ D, ∃ C : ℝ≥0, ∃ nb ∈ 𝓝 y, LipschitzOnWith C F_nom nb :=
    locallyLipschitzOn_nominalField νE f B κ D hf hκ
  have hae_deriv : ∀ᵐ τ ∂volume.restrict (Icc t₀ t₁),
      DifferentiableAt ℝ v τ → deriv v τ ≤ a τ * v τ + b τ := by
    rw [ae_restrict_iff' measurableSet_Icc]
    have h1 := hxTilde_ac.boundedVariationOn.ae_differentiableAt_of_mem_uIcc
    have h2 := (ae_restrict_iff' measurableSet_Icc).mp hx_ode
    have h3 := (ae_restrict_iff' measurableSet_Icc).mp hxs_ode
    filter_upwards [h1, h2, h3] with τ hxT_d hτ_xode hτ_xsode hτ_icc hv_d
    rcases eq_or_ne (xTilde τ) 0 with hx0 | hx_ne
    · have hv0 : v τ = 0 := by simp [v, hx0]
      have hmin : IsLocalMin v τ := Filter.Eventually.of_forall fun σ ↦ by
        rw [hv0]
        exact norm_nonneg _
      rw [hmin.deriv_eq_zero, hv0, mul_zero, zero_add]
      exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
    · have hu_pos : 0 < v τ := norm_pos_iff.mpr hx_ne
      have huicc : τ ∈ uIcc t₀ t₁ := (uIcc_of_le ht₀₁).symm ▸ hτ_icc
      have hxT_d' := hxT_d huicc
      have hwp_eq : v τ * deriv v τ =
          superiorWeakPairing (deriv xTilde τ) (xTilde τ) :=
        norm_mul_deriv_norm_eq_weakPairing isCompatibleWeakPairing_superiorWeakPairing
          hxT_d'.hasDerivAt hv_d
      have hderiv_split : deriv xTilde τ =
          (F_nom (x τ) - F_nom (xs τ)) +
            (B_clm (z τ - s (x τ)) + B_clm (s (x τ) - s (xs τ))) := by
        have hsub_d := (hτ_xode hτ_icc).sub (hτ_xsode hτ_icc)
        rw [hsub_d.unique hxT_d'.hasDerivAt |>.symm, filteredVectorField_def, map_sub, map_sub]
        abel
      have hwp_le : superiorWeakPairing (deriv xTilde τ) (xTilde τ) ≤
          c_F * v τ ^ 2 +
            ‖B_clm (z τ - s (x τ)) + B_clm (s (x τ) - s (xs τ))‖ * v τ := by
        rw [hderiv_split]
        refine (isCompatibleWeakPairing_superiorWeakPairing.add_left _ _ _).trans ?_
        have hcon_le : superiorWeakPairing (F_nom (x τ) - F_nom (xs τ)) (xTilde τ) ≤
            c_F * v τ ^ 2 :=
          weakPairing_sub_le_of_ae_logNorm_le isCompatibleWeakPairing_superiorWeakPairing
            hD_open hD_conv hF_lip hcon.2 (hxD τ hτ_icc) (hxsD τ hτ_icc)
        exact add_le_add hcon_le
          (isCompatibleWeakPairing_superiorWeakPairing.le_norm_mul_norm _ _)
      have hact_le : ‖B_clm (s (x τ) - s (xs τ))‖ ≤
          (‖B_clm‖ * l_sx * A_set.indicator (fun _ ↦ (1 : ℝ)) τ) * v τ := by
        by_cases hτI : τ ∈ I_set
        · have hsx0 : s (x τ) = 0 := (hτI).2.1
          have hsxs0 : s (xs τ) = 0 := (hτI).2.2
          have hnotA : τ ∉ A_set := fun hA ↦ hA.2 hτI
          simp [hsx0, hsxs0, hnotA]
        · have hτA : τ ∈ A_set := ⟨hτ_icc, hτI⟩
          rw [Set.indicator_of_mem hτA, mul_one]
          calc ‖B_clm (s (x τ) - s (xs τ))‖
            _ ≤ ‖B_clm‖ * ‖s (x τ) - s (xs τ)‖ := B_clm.le_opNorm _
            _ ≤ ‖B_clm‖ * (l_sx * v τ) :=
                mul_le_mul_of_nonneg_left
                  (hl_sx (x τ) (hxX τ hτ_icc) (xs τ) (hxsX τ hτ_icc))
                  (norm_nonneg _)
            _ = (‖B_clm‖ * l_sx) * v τ := by ring
      have hmul_le : deriv v τ * v τ ≤ (a τ * v τ + b τ) * v τ := by
        calc deriv v τ * v τ
          _ = v τ * deriv v τ := mul_comm _ _
          _ = superiorWeakPairing (deriv xTilde τ) (xTilde τ) := hwp_eq
          _ ≤ c_F * v τ ^ 2 +
                ‖B_clm (z τ - s (x τ)) + B_clm (s (x τ) - s (xs τ))‖ * v τ := hwp_le
          _ ≤ c_F * v τ ^ 2 +
                (‖B_clm (z τ - s (x τ))‖ + ‖B_clm (s (x τ) - s (xs τ))‖) * v τ := by
              gcongr
              exact norm_add_le _ _
          _ ≤ c_F * v τ ^ 2 +
                (b τ + (‖B_clm‖ * l_sx * A_set.indicator (fun _ ↦ (1 : ℝ)) τ) * v τ) * v τ := by
              gcongr
              exact B_clm.le_opNorm _
          _ = (a τ * v τ + b τ) * v τ := by
              dsimp [a, b]
              ring
      exact le_of_mul_le_mul_right hmul_le hu_pos
  have hvoc := le_variation_of_constants_of_ae_deriv_le ht₀₁ hv_ac ha_int hb_int hae_deriv ht
  have hint_a_sub : ∀ {τ : ℝ}, t₀ ≤ τ → τ ≤ t →
      ∫ σ in τ..t, a σ ≤ c_F * (t - τ) + l_sx * ‖B_clm‖ * T_A t := by
    intro τ ht₀τ hτt
    have hsub1 : uIcc τ t ⊆ uIcc t₀ t₁ := by
      rw [uIcc_of_le hτt, uIcc_of_le ht₀₁]
      exact Icc_subset_Icc ht₀τ ht.2
    have h1_int : IntervalIntegrable (A_set.indicator (fun _ ↦ (1 : ℝ))) volume t₀ t :=
      h1_int_full.mono_set
        (by rw [uIcc_of_le ht.1, uIcc_of_le ht₀₁]; exact Icc_subset_Icc_right ht.2)
    have h2_int : IntervalIntegrable (A_set.indicator (fun _ ↦ (1 : ℝ))) volume τ t :=
      h1_int_full.mono_set hsub1
    have hsplit : ∫ σ in τ..t, a σ =
        c_F * (t - τ) + (‖B_clm‖ * l_sx) * ∫ σ in τ..t, A_set.indicator (fun _ ↦ (1 : ℝ)) σ := by
      dsimp [a]
      rw [intervalIntegral.integral_add intervalIntegrable_const (h2_int.const_mul _),
        intervalIntegral.integral_const, smul_eq_mul, mul_comm (t - τ) c_F,
        intervalIntegral.integral_const_mul]
    have hTA_mono : ∫ σ in τ..t, A_set.indicator (fun _ ↦ (1 : ℝ)) σ ≤ T_A t := by
      dsimp [T_A]
      rw [filterActiveTime_def]
      exact intervalIntegral.integral_mono_interval ht₀τ hτt le_rfl
        (Eventually.of_forall fun σ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) σ)
        h1_int
    rw [hsplit]
    have hpos_coeff : 0 ≤ ‖B_clm‖ * l_sx := mul_nonneg (norm_nonneg _) hl_sx_nn
    have hmul_mono := mul_le_mul_of_nonneg_left hTA_mono hpos_coeff
    linarith [show l_sx * ‖B_clm‖ * T_A t = ‖B_clm‖ * l_sx * T_A t by ring]
  have hterm1 : Real.exp (∫ σ in t₀..t, a σ) * v t₀ ≤
      Real.exp (c_F * (t - t₀) + l_sx * ‖B_clm‖ * T_A t) * v t₀ :=
    mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (hint_a_sub le_rfl ht.1))
      (norm_nonneg _)
  let f1 : ℝ → ℝ := fun τ ↦ Real.exp (c_F * (t - τ)) * Real.exp (-lam * (τ - t₀))
  let f2 : ℝ → ℝ := fun τ ↦ Real.exp (c_F * (t - τ))
  have hf1_int : IntervalIntegrable f1 volume t₀ t :=
    Continuous.intervalIntegrable (by fun_prop) t₀ t
  have hf2_int : IntervalIntegrable f2 volume t₀ t :=
    Continuous.intervalIntegrable (by fun_prop) t₀ t
  have hcoeff_nn : 0 ≤ ‖B_clm‖ * Real.exp (l_sx * ‖B_clm‖ * T_A t) :=
    mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
  have hlhs_int : IntervalIntegrable (fun τ ↦ Real.exp (∫ σ in τ..t, a σ) * b τ) volume t₀ t := by
    have ha_sub : IntervalIntegrable a volume t₀ t :=
      ha_int.mono_set (by rw [uIcc_of_le ht.1, uIcc_of_le ht₀₁]; exact Icc_subset_Icc_right ht.2)
    have hb_sub : IntervalIntegrable b volume t₀ t :=
      hb_int.mono_set (by rw [uIcc_of_le ht.1, uIcc_of_le ht₀₁]; exact Icc_subset_Icc_right ht.2)
    have hA_ac : AbsolutelyContinuousOnInterval (fun τ ↦ ∫ σ in t₀..τ, a σ) t₀ t :=
      ha_sub.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
    have hA_eq : Set.EqOn (fun τ ↦ ∫ σ in τ..t, a σ)
        (fun τ ↦ (∫ σ in t₀..t, a σ) - ∫ σ in t₀..τ, a σ) (uIcc t₀ t) := by
      intro τ hτ
      rw [uIcc_of_le ht.1] at hτ
      have ha_1 : IntervalIntegrable a volume t₀ τ :=
        ha_sub.mono_set (by rw [uIcc_of_le hτ.1, uIcc_of_le ht.1]; exact Icc_subset_Icc_right hτ.2)
      have ha_2 : IntervalIntegrable a volume τ t :=
        ha_sub.mono_set (by rw [uIcc_of_le hτ.2, uIcc_of_le ht.1]; exact Icc_subset_Icc_left hτ.1)
      have hadd := intervalIntegral.integral_add_adjacent_intervals ha_1 ha_2
      linarith
    have hA_cont : ContinuousOn (fun τ ↦ ∫ σ in τ..t, a σ) (uIcc t₀ t) :=
      (continuousOn_const.sub hA_ac.continuousOn).congr hA_eq
    exact hb_sub.continuousOn_mul
      ((Real.contDiff_exp (n := 1)).continuous.comp_continuousOn hA_cont)
  have hrhs_int : IntervalIntegrable
      (fun τ ↦ (‖B_clm‖ * Real.exp (l_sx * ‖B_clm‖ * T_A t)) *
        (‖z t₀ - s (x t₀)‖ * f1 τ + E_bd * f2 τ)) volume t₀ t :=
    ((hf1_int.const_mul _).add (hf2_int.const_mul _)).const_mul _
  have hint_b_le : ∫ τ in t₀..t, Real.exp (∫ σ in τ..t, a σ) * b τ ≤
      (‖B_clm‖ * Real.exp (l_sx * ‖B_clm‖ * T_A t)) *
        (‖z t₀ - s (x t₀)‖ * (∫ τ in t₀..t, f1 τ) + E_bd * (∫ τ in t₀..t, f2 τ)) := by
    have hmono : ∫ τ in t₀..t, Real.exp (∫ σ in τ..t, a σ) * b τ ≤
        ∫ τ in t₀..t, (‖B_clm‖ * Real.exp (l_sx * ‖B_clm‖ * T_A t)) *
          (‖z t₀ - s (x t₀)‖ * f1 τ + E_bd * f2 τ) := by
      refine intervalIntegral.integral_mono_on ht.1 hlhs_int hrhs_int fun τ hτ ↦ ?_
      have hτ_icc : τ ∈ Icc t₀ t₁ := ⟨hτ.1, hτ.2.trans ht.2⟩
      have hexp_a : Real.exp (∫ σ in τ..t, a σ) ≤
          Real.exp (c_F * (t - τ) + l_sx * ‖B_clm‖ * T_A t) :=
        Real.exp_le_exp.mpr (hint_a_sub hτ.1 hτ.2)
      have hb_τ : b τ ≤ ‖B_clm‖ * (Real.exp (-lam * (τ - t₀)) * ‖z t₀ - s (x t₀)‖ + E_bd) :=
        mul_le_mul_of_nonneg_left (hz_bound τ hτ_icc) (norm_nonneg _)
      calc Real.exp (∫ σ in τ..t, a σ) * b τ
        _ ≤ Real.exp (c_F * (t - τ) + l_sx * ‖B_clm‖ * T_A t) *
              (‖B_clm‖ * (Real.exp (-lam * (τ - t₀)) * ‖z t₀ - s (x t₀)‖ + E_bd)) :=
            mul_le_mul hexp_a hb_τ
              (mul_nonneg (norm_nonneg _) (norm_nonneg _))
              (Real.exp_pos _).le
        _ = (‖B_clm‖ * Real.exp (l_sx * ‖B_clm‖ * T_A t)) *
              (‖z t₀ - s (x t₀)‖ * f1 τ + E_bd * f2 τ) := by
            dsimp [f1, f2]
            rw [Real.exp_add]
            ring
    refine hmono.trans_eq ?_
    rw [intervalIntegral.integral_const_mul (‖B_clm‖ * Real.exp (l_sx * ‖B_clm‖ * T_A t))
        (fun τ ↦ ‖z t₀ - s (x t₀)‖ * f1 τ + E_bd * f2 τ),
      intervalIntegral.integral_add (hf1_int.const_mul _) (hf2_int.const_mul _),
      intervalIntegral.integral_const_mul ‖z t₀ - s (x t₀)‖ f1,
      intervalIntegral.integral_const_mul E_bd f2]
  have hf1_le : ∫ τ in t₀..t, f1 τ ≤ 1 / lam :=
    intervalIntegral_exp_mul_sub_mul_exp_neg_le t₀ t hcon.1 hlam ht.1
  have hf2_le : ∫ τ in t₀..t, f2 τ ≤ 1 / |c_F| :=
    intervalIntegral_exp_mul_sub_le (t₀ := t₀) (t := t) hcon.1
  have hE_nn : 0 ≤ E_bd := by
    have hN_nn : 0 ≤ filteredFieldSupOn νE νU f B κ w h α x t₀ t₁ :=
      (norm_nonneg _).trans
        (le_filteredFieldSupOn νU hf_cont hκ_cont hh hα hwell hx_cont hxD ⟨le_rfl, ht₀₁⟩)
    have hlse_nn : 0 ≤ filterGainSup νE νU B h X :=
      (norm_nonneg _).trans
        (le_filterGainSup νU B hh hX (fun y hy ↦ hwell.2 y (hXD hy)) (hxX t₀ ⟨le_rfl, ht₀₁⟩))
    have he_nn : 0 ≤ essSupNormOn (estimationError νE x xHatDot) (Icc t₀ t₁) :=
      essSupNormOn_nonneg _ _
    have hden_pos : 0 < 1 - ε * l_sx * ‖B_clm‖ := by
      have h1 : ε * lam = 1 - ε * l_sx * ‖B_clm‖ := by
        dsimp [lam]
        field_simp [hε.ne']
      rw [← h1]
      exact mul_pos hε hlam
    dsimp [E_bd]
    rw [dynamicFilterErrorBound_def]
    exact div_nonneg
      (add_nonneg (mul_nonneg (mul_nonneg hε.le hl_sx_nn) hN_nn) (mul_nonneg hlse_nn he_nn))
      hden_pos.le
  have hsum_le : ‖z t₀ - s (x t₀)‖ * (∫ τ in t₀..t, f1 τ) + E_bd * (∫ τ in t₀..t, f2 τ) ≤
      ‖z t₀ - s (x t₀)‖ / lam + E_bd / |c_F| := by
    rw [div_eq_mul_one_div, div_eq_mul_one_div E_bd]
    exact add_le_add
      (mul_le_mul_of_nonneg_left hf1_le (norm_nonneg (z t₀ - s (x t₀))))
      (mul_le_mul_of_nonneg_left hf2_le hE_nn)
  have hterm2 : ∫ τ in t₀..t, Real.exp (∫ σ in τ..t, a σ) * b τ ≤
      ‖B_clm‖ * Real.exp (l_sx * ‖B_clm‖ * T_A t) *
        (‖z t₀ - s (x t₀)‖ / lam + E_bd / |c_F|) :=
    hint_b_le.trans (mul_le_mul_of_nonneg_left hsum_le hcoeff_nn)
  exact hvoc.trans (add_le_add hterm1 hterm2)

/-- **Trajectory deviation bound (`Theorem thm:traj_deviation`)** obtaining the compact Lipschitz
constant `l_{s,x}` automatically from `exists_lipschitzOnWith_staticFilter_of_isCompact`. -/
theorem thm_trajectoryDeviation_exists_lipschitz {νE : Seminorm ℝ (∀ i, E i)}
    [IsDefiniteSeminorm νE] (νU : Seminorm ℝ (∀ i, U i))
    [IsDefiniteSeminorm νU] (hblock : IsBlockMonotone νU)
    {f : ∀ i, (∀ j, E j) → E i} {B : ∀ i, U i →L[ℝ] E i} {κ : ∀ i, E i → U i}
    {w : ∀ i, E i} {h : ∀ i, E i → ℝ} {α : Fin N → ℝ → ℝ}
    {D X : Set (WithNorm (∀ i, E i) νE)} (hD_open : IsOpen D) (hD_conv : Convex ℝ D)
    (hXD : X ⊆ D) (hX : IsCompact X)
    (hf : ∀ i : Fin N, ∀ x ∈ D, ∃ C : ℝ≥0, ∃ s ∈ 𝓝 x,
      LipschitzOnWith C (fun y : WithNorm (∀ j, E j) νE ↦ f i y.val) s)
    (hκ : ∀ i : Fin N, ∀ xi : E i, ∃ C : ℝ≥0, ∃ s ∈ 𝓝 xi, LipschitzOnWith C (κ i) s)
    (hh : ∀ i : Fin N, ContDiff ℝ 2 (h i))
    (hα : ∀ i : Fin N, ∀ r : ℝ, ∃ C : ℝ≥0, ∃ s ∈ 𝓝 r, LipschitzOnWith C (α i) s)
    (hwell : IsStrongWellPosedFilter νE f B κ w h α D)
    {c_F : ℝ}
    (hcon : IsContractiveOn D (nominalField νE f (fun i ↦ (B i).toLinearMap) κ) c_F) :
    ∃ l_sx : ℝ, 0 ≤ l_sx ∧
      (∀ x ∈ X, ∀ y ∈ X,
        ‖staticFilter νE νU f B κ w h α x - staticFilter νE νU f B κ w h α y‖ ≤
          l_sx * ‖x - y‖) ∧
      ∀ {ε t₀ t₁ : ℝ} {x xs : ℝ → WithNorm (∀ i, E i) νE} {z : ℝ → WithNorm (∀ i, U i) νU}
        {xHatDot : ℝ → (∀ i, E i)},
        IsTwoTimeScaleTraj νE νU f B κ w h α D ε t₀ t₁ x z xHatDot →
        IsFilteredTraj νE νU f B κ w h α D t₀ t₁ xs →
        (∀ t ∈ Icc t₀ t₁, x t ∈ X) →
        (∀ t ∈ Icc t₀ t₁, xs t ∈ X) →
        AEStronglyMeasurable (estimationError νE x xHatDot) (volume.restrict (Icc t₀ t₁)) →
        MeasureTheory.eLpNorm (estimationError νE x xHatDot) ⊤ (volume.restrict (Icc t₀ t₁)) ≠ ⊤ →
        ε⁻¹ > l_sx * ‖blockDiagCLM νU νE B‖ →
        ∀ t ∈ Icc t₀ t₁,
          ‖x t - xs t‖ ≤
            Real.exp (c_F * (t - t₀) +
                l_sx * ‖blockDiagCLM νU νE B‖ *
                  filterActiveTime νE νU f B κ w h α x xs t₀ t₁ t) *
                ‖x t₀ - xs t₀‖ +
              ‖blockDiagCLM νU νE B‖ *
                Real.exp (l_sx * ‖blockDiagCLM νU νE B‖ *
                  filterActiveTime νE νU f B κ w h α x xs t₀ t₁ t) *
                (‖z t₀ - staticFilter νE νU f B κ w h α (x t₀)‖ /
                    (ε⁻¹ - l_sx * ‖blockDiagCLM νU νE B‖) +
                  dynamicFilterErrorBound ε l_sx ‖blockDiagCLM νU νE B‖
                    (filteredFieldSupOn νE νU f B κ w h α x t₀ t₁)
                    (filterGainSup νE νU B h X)
                    (essSupNormOn (estimationError νE x xHatDot) (Icc t₀ t₁)) / |c_F|) := by
  obtain ⟨lsx, hlsx⟩ :=
    exists_lipschitzOnWith_staticFilter_of_isCompact νU hXD hX hf hκ hh hα hwell
  have hh_c1 : ∀ i : Fin N, ContDiff ℝ 1 (h i) := fun i ↦ (hh i).of_le one_le_two
  have hα_cont : ∀ i : Fin N, Continuous (α i) := fun i ↦
    continuous_iff_continuousAt.mpr fun r ↦ by
      obtain ⟨C, s, hs, hlip⟩ := hα i r
      exact hlip.continuousOn.continuousAt hs
  have hlip : ∀ a ∈ X, ∀ b ∈ X,
      ‖staticFilter νE νU f B κ w h α a - staticFilter νE νU f B κ w h α b‖ ≤
        (lsx : ℝ) * ‖a - b‖ := fun a ha b hb ↦ by
    simpa only [dist_eq_norm] using hlsx.dist_le_mul a ha b hb
  exact ⟨lsx, lsx.2, hlip, fun htts hfilt hxX hxsX he_meas he_ess hgain t ht ↦
    thm_trajectoryDeviation νU hblock hD_open hD_conv hXD hX hf hκ hh_c1 hα_cont hwell hcon lsx.2
      hlip htts hfilt hxX hxsX he_meas he_ess hgain ht⟩

end TrajectoryDeviationBound

end Papers.arxiv_2603_03632
