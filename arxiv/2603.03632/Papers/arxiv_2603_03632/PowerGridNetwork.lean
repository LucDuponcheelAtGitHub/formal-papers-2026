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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2603_03632.TrajectoryDeviation

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Grid-Following Inverter Closed-Form Safety Filters and Non-Degenerate Witness

Formalizes the grid-following inverter-based resource (IBR) closed-form static and dynamic
frequency nadir safety filters from Section 5 and the Appendix of
*Local Safety Filters for Networked Systems via Two-Time-Scale Design* (`arXiv:2603.03632v3`,
lines 724–765 and 849–854), together with a non-degenerate coupled 2-subsystem joint-inhabitation
witness (`Papers.arxiv_2603_03632.exists_joint_trajectoryDeviation_witness`) for
`Papers.arxiv_2603_03632.thm_trajectoryDeviation` and
`Papers.arxiv_2603_03632.thm_trajectoryDeviation_exists_lipschitz`:

1. **Grid-following IBR closed-form safety filters (Section 5)**:
   - `Papers.arxiv_2603_03632.ibrFrequencyUnitVec`: unit coordinate vector `e_{ω_n} = (0, 1)`
     in `EuclideanSpace ℝ (Fin 2)`.
   - `Papers.arxiv_2603_03632.ibrActuationMap`: local actuation operator
     `B_n u_n = (0, M_n⁻¹ u_n)` for virtual inertia `M_n > 0`.
   - `Papers.arxiv_2603_03632.ibrFrequencyBarrier`: frequency nadir barrier
     `h_n(θ_n, ω_n) = ω_n - ω_min` (`ω_n ≥ ω_min`).
   - `Papers.arxiv_2603_03632.ibrStaticFilter_eq_closedForm`: closed-form static filter
     `s_n(x) = max 0 (-M_n e_{ω_n}ᵀ (F_n(x) + w_n) - M_n α_n(ω_n - ω_min))`.
   - `Papers.arxiv_2603_03632.ibrDynamicFastFilterField_eq_closedForm`: closed-form dynamic
     filter `ε ż_n = -z_n + max 0 (z_n - M_n ω̂̇_n - M_n α_n(ω_n - ω_min))`.
   - `Papers.arxiv_2603_03632.ibrDirtyDerivative_freq`: scalar frequency dirty-derivative
     estimator equation `ξ̇_n = -τ_d⁻¹ ξ_n + τ_d⁻¹ ω_n`, `ω̂̇_n = τ_d⁻¹ (ω_n - ξ_n)`.
2. **Non-degenerate coupled 2-subsystem joint-inhabitation witness**:
   - `Papers.arxiv_2603_03632.exists_joint_trajectoryDeviation_witness`: exhibits an explicit
     coupled 2-subsystem network (`N = 2`, `c_F = -3/2`, `l_{s,x} > 0`, active filter duration
     `T_A(1) = 1 > 0`, nonzero initial mismatch `‖x(0) - x_s(0)‖ > 0`, nonzero fast-state
     transient `‖z(0) - s(x(0))‖ > 0`, and nonzero estimation error `ē = √2 > 0`) jointly
     inhabiting all hypotheses of `Papers.arxiv_2603_03632.thm_trajectoryDeviation`,
     `Papers.arxiv_2603_03632.thm_trajectoryDeviation_exists_lipschitz`,
     `Papers.arxiv_2603_03632.prop_dynamicFilterError_exists_lipschitz`, and
     `Papers.arxiv_2603_03632.networkSafeSet_forward_invariant_of_isFilteredTraj`.

## Main declarations

* `Papers.arxiv_2603_03632.ibrFrequencyUnitVec`,
  `Papers.arxiv_2603_03632.ibrActuationMap`,
  `Papers.arxiv_2603_03632.ibrFrequencyBarrier`.
* `Papers.arxiv_2603_03632.ibrStaticFilter_eq_closedForm`,
  `Papers.arxiv_2603_03632.ibrDynamicFastFilterField_eq_closedForm`,
  `Papers.arxiv_2603_03632.ibrDirtyDerivative_freq`.
* `Papers.arxiv_2603_03632.exists_joint_trajectoryDeviation_witness`.

## Source correspondence

* `main_final_long.tex` (`arXiv:2603.03632v3`), Section 5
  (lines 739–765) and Appendix (lines 849–854).

## Formalization Notes

* None in this module; see `README.md#formalization-notes`.
-/

@[expose] public section

open Filter Function MeasureTheory Metric NormedSpace ODE Set
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2603_03632

/-! ### 1. Grid-Following Inverter Closed-Form Static and Dynamic Filters (Section 5) -/

section GridFollowingIBR

/-- Unit basis vector `e_{ω_n} = (0, 1)` selecting the frequency coordinate `ω_n` of the local
IBR state `x_n = (θ_n, ω_n) ∈ ℝ²` (Section 5). -/
noncomputable def ibrFrequencyUnitVec : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 1]

/-- Definitional expansion of `ibrFrequencyUnitVec`. -/
theorem ibrFrequencyUnitVec_def :
    ibrFrequencyUnitVec = (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 1] := rfl

/-- Coordinate evaluation of `ibrFrequencyUnitVec`. -/
@[simp, grind =]
theorem ibrFrequencyUnitVec_apply (j : Fin 2) :
    ibrFrequencyUnitVec j = (![0, 1] : Fin 2 → ℝ) j := rfl

/-- Inner product with `ibrFrequencyUnitVec` extracts the frequency coordinate `v 1`. -/
@[simp]
theorem inner_ibrFrequencyUnitVec (v : EuclideanSpace ℝ (Fin 2)) :
    ⟪ibrFrequencyUnitVec, v⟫_ℝ = v 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [ibrFrequencyUnitVec, dotProduct, Fin.sum_univ_two]

/-- Local IBR input map `B_n u_n = (0, M_n⁻¹ u_n)` corresponding to
`M_n ω̇_n = -D_n ω_n + p^r_{IBR,n} - p_{ℓ,n} - p_n(θ) + u_n` (Section 5). -/
noncomputable def ibrActuationMap (M : ℝ) : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (M⁻¹ • ibrFrequencyUnitVec)

/-- Definitional expansion of `ibrActuationMap`. -/
theorem ibrActuationMap_def (M : ℝ) :
    ibrActuationMap M =
      ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (M⁻¹ • ibrFrequencyUnitVec) := rfl

/-- Evaluation formula for `ibrActuationMap`. -/
@[simp, grind =]
theorem ibrActuationMap_apply (M u : ℝ) :
    ibrActuationMap M u = (u * M⁻¹) • ibrFrequencyUnitVec := by
  simp [ibrActuationMap_def, smul_smul]

/-- Local IBR frequency nadir barrier function `h_n(θ_n, ω_n) := ω_n - ω_min` enforcing
`ω_n ≥ ω_min` (Section 5). -/
def ibrFrequencyBarrier (ωMin : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  x 1 - ωMin

/-- Definitional expansion of `ibrFrequencyBarrier`. -/
theorem ibrFrequencyBarrier_def (ωMin : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ibrFrequencyBarrier ωMin x = x 1 - ωMin := rfl

/-- Evaluation formula for `ibrFrequencyBarrier`. -/
@[simp, grind =]
theorem ibrFrequencyBarrier_apply (ωMin : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ibrFrequencyBarrier ωMin x = x 1 - ωMin := rfl

/-- Smoothness (`C^n`) of `ibrFrequencyBarrier ωMin` for every regularity order `n`. -/
theorem contDiff_ibrFrequencyBarrier (ωMin : ℝ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (ibrFrequencyBarrier ωMin) := by
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    let lm : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
      { toFun := fun v ↦ v 1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    { toLinearMap := lm, cont := lm.continuous_of_finiteDimensional }
  have heq : ibrFrequencyBarrier ωMin = fun x ↦ p1 x - ωMin := rfl
  rw [heq]
  exact p1.contDiff.sub contDiff_const

/-- Riesz gradient `∇h_n(x_n) = e_{ω_n}` of `ibrFrequencyBarrier ωMin`. -/
@[simp]
theorem rieGrad_ibrFrequencyBarrier (ωMin : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    rieGrad (ibrFrequencyBarrier ωMin) x = ibrFrequencyUnitVec := by
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    let lm : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
      { toFun := fun v ↦ v 1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    { toLinearMap := lm, cont := lm.continuous_of_finiteDimensional }
  have hfd : HasFDerivAt (ibrFrequencyBarrier ωMin) p1 x := by
    have heq : ibrFrequencyBarrier ωMin = fun y ↦ p1 y - ωMin := rfl
    rw [heq]
    exact p1.hasFDerivAt.sub_const ωMin
  apply ext_inner_right ℝ fun v ↦ ?_
  rw [inner_rieGrad, hfd.fderiv, inner_ibrFrequencyUnitVec]
  rfl

/-- Local control Lie vector `B_n* ∇h_n(x_n) = M_n⁻¹` for `ibrActuationMap M` and
`ibrFrequencyBarrier ωMin`. -/
theorem controlLieVec_ibrActuationMap (M ωMin : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    controlLieVec (ibrActuationMap M) (ibrFrequencyBarrier ωMin) x = M⁻¹ := by
  have hinner : ∀ u : ℝ,
      ⟪controlLieVec (ibrActuationMap M) (ibrFrequencyBarrier ωMin) x, u⟫_ℝ = ⟪M⁻¹, u⟫_ℝ :=
    fun u ↦ by
      rw [controlLieVec_apply, ContinuousLinearMap.adjoint_inner_left, rieGrad_ibrFrequencyBarrier,
        ibrActuationMap_apply, real_inner_smul_right, inner_ibrFrequencyUnitVec, Real.inner_apply,
        ibrFrequencyUnitVec_apply]
      norm_num
      ring
  exact ext_inner_right ℝ hinner

/-- Normalized control direction `d_n(x_n) = M_n` for `ibrActuationMap M` and
`ibrFrequencyBarrier ωMin` whenever `M ≠ 0`. -/
theorem normalizedControlDir_ibrActuationMap {M : ℝ} (hM : M ≠ 0) (ωMin : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    normalizedControlDir (ibrActuationMap M) (ibrFrequencyBarrier ωMin) x = M := by
  rw [normalizedControlDir_apply, controlLieVec_ibrActuationMap, Real.norm_eq_abs, sq_abs,
    smul_eq_mul]
  field_simp [hM]

private lemma max_zero_mul_of_nonneg {a c : ℝ} (hc : 0 ≤ c) :
    max 0 a * c = max 0 (a * c) := by
  by_cases ha : 0 ≤ a
  · rw [max_eq_right ha, max_eq_right (mul_nonneg ha hc)]
  · push Not at ha
    rw [max_eq_left ha.le, zero_mul,
      max_eq_left (mul_nonpos_of_nonpos_of_nonneg ha.le hc)]

/-- **Closed-form static IBR frequency nadir filter (Section 5)**:
for positive virtual inertia `M_n > 0`, `B_n = ibrActuationMap (M n)`, and
`h_n = ibrFrequencyBarrier (ωMin n)`, the static safety filter component `staticFilterSub` equals
`max 0 (-M_n e_{ω_n}ᵀ (F_n(x) + w_n) - M_n α_n(ω_n - ω_min))`. -/
theorem ibrStaticFilter_eq_closedForm {N : ℕ}
    (νE : Seminorm ℝ (Fin N → EuclideanSpace ℝ (Fin 2)))
    (f : ∀ _ : Fin N, (Fin N → EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2))
    (M : Fin N → ℝ) (hM : ∀ i, 0 < M i)
    (κ : ∀ _ : Fin N, EuclideanSpace ℝ (Fin 2) → ℝ)
    (w : Fin N → EuclideanSpace ℝ (Fin 2)) (ωMin : Fin N → ℝ) (α : Fin N → ℝ → ℝ)
    (n : Fin N) (x : WithNorm (Fin N → EuclideanSpace ℝ (Fin 2)) νE) :
    let B : ∀ _ : Fin N, ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := fun i ↦ ibrActuationMap (M i)
    let h : ∀ _ : Fin N, EuclideanSpace ℝ (Fin 2) → ℝ := fun i ↦ ibrFrequencyBarrier (ωMin i)
    let xn : EuclideanSpace ℝ (Fin 2) := x.val n
    let Fn : EuclideanSpace ℝ (Fin 2) :=
      (nominalField νE f (fun j ↦ (B j).toLinearMap) κ x).val n + w n
    staticFilterSub νE f B κ w h α n x =
      max 0 (-M n * ⟪ibrFrequencyUnitVec, Fn⟫_ℝ - M n * α n (xn 1 - ωMin n)) := by
  intro B h xn Fn
  have hdir : normalizedControlDir (B n) (h n) (x.val n) = M n :=
    normalizedControlDir_ibrActuationMap (hM n).ne' (ωMin n) (x.val n)
  have hres : cbfResidual νE f B κ w h α n x =
      ⟪ibrFrequencyUnitVec, Fn⟫_ℝ + α n (xn 1 - ωMin n) := by
    rw [cbfResidual_apply]
    dsimp [h]
    rw [rieGrad_ibrFrequencyBarrier]
    rfl
  rw [staticFilterSub_def, hdir, hres, smul_eq_mul, max_zero_mul_of_nonneg (hM n).le]
  congr 1
  ring

/-- **Closed-form dynamic IBR frequency nadir filter (Section 5)**:
for positive virtual inertia `M_n > 0`, `B_n = ibrActuationMap (M n)`, and
`h_n = ibrFrequencyBarrier (ωMin n)`, the fast filter vector field component
`(dynamicFastFilterField νE νU B h α ε x z xHatDot).val n` equals
`ε⁻¹ * (-z_n + max 0 (z_n - M_n ω̂̇_n - M_n α_n(ω_n - ω_min)))`. -/
theorem ibrDynamicFastFilterField_eq_closedForm {N : ℕ}
    (νE : Seminorm ℝ (Fin N → EuclideanSpace ℝ (Fin 2))) (νU : Seminorm ℝ (Fin N → ℝ))
    (M : Fin N → ℝ) (hM : ∀ i, 0 < M i) (ωMin : Fin N → ℝ) (α : Fin N → ℝ → ℝ)
    (ε : ℝ) (x : WithNorm (Fin N → EuclideanSpace ℝ (Fin 2)) νE)
    (z : WithNorm (Fin N → ℝ) νU) (xHatDot : Fin N → EuclideanSpace ℝ (Fin 2)) (n : Fin N) :
    let B : ∀ _ : Fin N, ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := fun i ↦ ibrActuationMap (M i)
    let h : ∀ _ : Fin N, EuclideanSpace ℝ (Fin 2) → ℝ := fun i ↦ ibrFrequencyBarrier (ωMin i)
    let xn : EuclideanSpace ℝ (Fin 2) := x.val n
    let xHatDotn : EuclideanSpace ℝ (Fin 2) := xHatDot n
    (dynamicFastFilterField νE νU B h α ε x z xHatDot).val n =
      ε⁻¹ * (-z.val n +
        max 0 (z.val n - M n * xHatDotn 1 - M n * α n (xn 1 - ωMin n))) := by
  intro B h xn xHatDotn
  have hdir : normalizedControlDir (B n) (h n) (x.val n) = M n :=
    normalizedControlDir_ibrActuationMap (hM n).ne' (ωMin n) (x.val n)
  have heta : etaHat νE B h α n x (z.val n) (xHatDot n) =
      xHatDotn 1 - (M n)⁻¹ * z.val n + α n (xn 1 - ωMin n) := by
    rw [etaHat_apply]
    dsimp [B, h]
    rw [rieGrad_ibrFrequencyBarrier, ibrActuationMap_apply, inner_sub_right,
      inner_ibrFrequencyUnitVec, real_inner_smul_right, inner_ibrFrequencyUnitVec]
    change xHatDotn 1 - (z.val n * (M n)⁻¹) * 1 + α n (xn 1 - ωMin n) = _
    ring
  rw [dynamicFastFilterField_apply, dynamicFilterSub_apply, hdir, heta, smul_eq_mul, smul_eq_mul,
    max_zero_mul_of_nonneg (hM n).le]
  have hmul_inv : (-((xHatDotn 1 - (M n)⁻¹ * z.val n) + α n (xn 1 - ωMin n))) * M n =
      z.val n - M n * xHatDotn 1 - M n * α n (xn 1 - ωMin n) := by
    calc (-((xHatDotn 1 - (M n)⁻¹ * z.val n) + α n (xn 1 - ωMin n))) * M n
      _ = ((M n)⁻¹ * M n) * z.val n - M n * xHatDotn 1 - M n * α n (xn 1 - ωMin n) := by ring
      _ = z.val n - M n * xHatDotn 1 - M n * α n (xn 1 - ωMin n) := by
          rw [inv_mul_cancel₀ (hM n).ne', one_mul]
  rw [hmul_inv]

/-- **Dirty-derivative frequency estimator equations (Appendix)**:
if `IsDirtyDerivative νE τd t₀ t₁ x ρ` holds on `EuclideanSpace ℝ (Fin 2)`, then the
frequency state `ξ_n(t) = (ρ t n) 1` and estimate `ω̂̇_n(t)` satisfy
`ξ̇_n(t) = -τ_d⁻¹ ξ_n(t) + τ_d⁻¹ ω_n(t)` and `ω̂̇_n(t) = τ_d⁻¹ (ω_n(t) - ξ_n(t))`. -/
theorem ibrDirtyDerivative_freq {N : ℕ}
    (νE : Seminorm ℝ (Fin N → EuclideanSpace ℝ (Fin 2))) [IsDefiniteSeminorm νE] (τd : ℝ)
    (x ρ : ℝ → WithNorm (Fin N → EuclideanSpace ℝ (Fin 2)) νE) (t₀ t₁ : ℝ)
    (hdirty : IsDirtyDerivative νE τd t₀ t₁ x ρ) (n : Fin N) :
    let ω : ℝ → ℝ := fun τ ↦ (x τ).val n 1
    let ξ : ℝ → ℝ := fun τ ↦ (ρ τ).val n 1
    (∀ᵐ τ ∂volume.restrict (Icc t₀ t₁),
      HasDerivAt ξ (-τd⁻¹ * ξ τ + τd⁻¹ * ω τ) τ) ∧
    (∀ τ : ℝ, (dirtyDerivative νE τd x ρ τ n) 1 = τd⁻¹ * (ω τ - ξ τ)) := by
  intro ω ξ
  refine ⟨?_, fun τ ↦ ?_⟩
  · filter_upwards [hdirty.2.2.2.2] with τ hτ
    let proj : WithNorm (Fin N → EuclideanSpace ℝ (Fin 2)) νE →L[ℝ] ℝ :=
      let lm : WithNorm (Fin N → EuclideanSpace ℝ (Fin 2)) νE →ₗ[ℝ] ℝ :=
        { toFun := fun v ↦ (v.val n) 1
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      { toLinearMap := lm, cont := lm.continuous_of_finiteDimensional }
    have hcomp := proj.hasFDerivAt.comp_hasDerivAt τ hτ
    refine hcomp.congr_deriv ?_
    change τd⁻¹ * ((x τ).val n 1 - (ρ τ).val n 1) = -τd⁻¹ * ξ τ + τd⁻¹ * ω τ
    dsimp [ω, ξ]
    ring
  · simp [dirtyDerivative_apply, smul_eq_mul, ω, ξ]

end GridFollowingIBR

/-! ### 2. Non-Degenerate Coupled 2-Subsystem Joint-Inhabitation Witness -/

section JointWitness

private lemma logNorm_neg_one_le {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [Nontrivial H]
    (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1)
    (T : H →L[ℝ] H) (hbd : ∀ t ∈ Ioo (0 : ℝ) r, ∀ v : H, ‖v + t • T v‖ ≤ (1 - t) * ‖v‖) :
    T.logNorm ≤ -1 := by
  refine le_of_tendsto T.tendsto_div_norm_one_add_smul_sub_one_nhdsGT ?_
  filter_upwards [Ioo_mem_nhdsGT hr] with t ht
  have hop : ‖(1 : H →L[ℝ] H) + t • T‖ ≤ 1 - t :=
    ContinuousLinearMap.opNorm_le_bound _ (sub_nonneg.mpr (ht.2.le.trans hr1)) fun v ↦ by
      simpa using hbd t ht v
  rw [div_le_iff₀ ht.1]
  linarith

private lemma logNorm_smul_le {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [Nontrivial H]
    (c : ℝ) (hc : 0 ≤ c) (T : H →L[ℝ] H) :
    (c • T).logNorm ≤ c * T.logNorm := by
  by_cases hc0 : c = 0
  · subst hc0
    simp
  have hc_pos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
  have h0 : Tendsto (fun t : ℝ ↦ c * t) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa using Filter.Tendsto.const_mul c (continuous_id.tendsto (0 : ℝ))
  have htend : Tendsto (fun t : ℝ ↦ c * ((‖1 + (c * t) • T‖ - 1) / (c * t))) (𝓝[>] 0)
      (𝓝 (c * T.logNorm)) := by
    refine tendsto_const_nhds.mul ?_
    exact T.tendsto_div_norm_one_add_smul_sub_one_nhdsGT.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (h0.mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ mul_pos hc_pos ht))
  refine le_of_tendsto_of_tendsto (c • T).tendsto_div_norm_one_add_smul_sub_one_nhdsGT htend ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have hct : c * ((‖1 + (c * t) • T‖ - 1) / (c * t)) =
      (‖1 + t • (c • T)‖ - 1) / t := by
    rw [mul_comm c t, mul_smul]
    field_simp [hc_pos.ne', ht.ne']
  rw [hct]

/-- **Non-degenerate coupled 2-subsystem joint-inhabitation witness**:
constructs an explicit 2-subsystem network (`N = 2`, `E₀ = E₁ = ℝ`, `U₀ = U₁ = ℝ`) with nonzero
cross-subsystem coupling `fᵢ(x) = -2 xᵢ + (1/2) x_{1-i}`, `c_F = -3/2 < 0`, active-region
Lipschitz constant `l_{s,x} = 3/2 > 0`, nonzero initial state separation `‖x(0) - x_s(0)‖ = 2√2`,
nonzero initial filter transient `‖z(0) - s(x(0))‖ > 0`, nonzero derivative estimation error
`essSupNormOn e [0, 1] = √2 > 0`, and full filter activation `filterActiveTime ... 0 1 1 = 1 > 0`,
jointly satisfying every hypothesis and conclusion of
`Papers.arxiv_2603_03632.thm_trajectoryDeviation`,
`Papers.arxiv_2603_03632.thm_trajectoryDeviation_exists_lipschitz`,
`Papers.arxiv_2603_03632.prop_dynamicFilterError_exists_lipschitz`, and
`Papers.arxiv_2603_03632.networkSafeSet_forward_invariant_of_isFilteredTraj`. -/
theorem exists_joint_trajectoryDeviation_witness :
    let E : Fin 2 → Type := fun _ ↦ ℝ
    let U : Fin 2 → Type := fun _ ↦ ℝ
    let νE : Seminorm ℝ (∀ i, E i) := lpBlockSeminorm E 2 (by norm_num)
    let νU : Seminorm ℝ (∀ i, U i) := lpBlockSeminorm U 2 (by norm_num)
    let f : ∀ _ : Fin 2, (Fin 2 → ℝ) → ℝ :=
      fun i x ↦ -2 * x i + (1 / 2 : ℝ) * x ⟨1 - i.val, by omega⟩
    let B : ∀ _ : Fin 2, ℝ →L[ℝ] ℝ := fun _ ↦ ContinuousLinearMap.id ℝ ℝ
    let κ : ∀ _ : Fin 2, ℝ → ℝ := fun _ _ ↦ 0
    let w : Fin 2 → ℝ := fun _ ↦ -1
    let h : ∀ _ : Fin 2, ℝ → ℝ := fun _ xi ↦ xi
    let α : Fin 2 → ℝ → ℝ := fun _ r ↦ r
    let D : Set (WithNorm (Fin 2 → ℝ) νE) := univ
    let X : Set (WithNorm (Fin 2 → ℝ) νE) := Metric.closedBall 0 8
    IsBlockMonotone νU ∧
    IsOpen D ∧ Convex ℝ D ∧ X ⊆ D ∧ IsCompact X ∧
    (∀ i : Fin 2, ∀ x ∈ D, ∃ C : ℝ≥0, ∃ s ∈ 𝓝 x,
      LipschitzOnWith C (fun y : WithNorm (Fin 2 → ℝ) νE ↦ f i y.val) s) ∧
    (∀ i : Fin 2, ∀ xi : ℝ, ∃ C : ℝ≥0, ∃ s ∈ 𝓝 xi, LipschitzOnWith C (κ i) s) ∧
    (∀ i : Fin 2, ContDiff ℝ 2 (h i)) ∧
    (∀ i : Fin 2, ∀ r : ℝ, ∃ C : ℝ≥0, ∃ s ∈ 𝓝 r, LipschitzOnWith C (α i) s) ∧
    IsStrongWellPosedFilter νE f B κ w h α D ∧
    IsContractiveOn D (nominalField νE f (fun i ↦ (B i).toLinearMap) κ) (-3 / 2) ∧
    ∃ l_sx : ℝ, 0 < l_sx ∧
      (∀ x ∈ X, ∀ y ∈ X,
        ‖staticFilter νE νU f B κ w h α x - staticFilter νE νU f B κ w h α y‖ ≤
          l_sx * ‖x - y‖) ∧
      ∃ (ε : ℝ) (x xs : ℝ → WithNorm (Fin 2 → ℝ) νE) (z : ℝ → WithNorm (Fin 2 → ℝ) νU)
        (xHatDot : ℝ → Fin 2 → ℝ),
        IsTwoTimeScaleTraj νE νU f B κ w h α D ε 0 1 x z xHatDot ∧
        IsFilteredTraj νE νU f B κ w h α D 0 1 xs ∧
        (∀ t ∈ Icc (0 : ℝ) 1, x t ∈ X) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, xs t ∈ X) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, xs t ∈ networkSafeSet νE D h) ∧
        AEStronglyMeasurable (estimationError νE x xHatDot) (volume.restrict (Icc 0 1)) ∧
        MeasureTheory.eLpNorm (estimationError νE x xHatDot) ⊤ (volume.restrict (Icc 0 1)) ≠ ⊤ ∧
        ε⁻¹ > l_sx * ‖blockDiagCLM νU νE B‖ ∧
        0 < ‖x 0 - xs 0‖ ∧
        0 < ‖z 0 - staticFilter νE νU f B κ w h α (x 0)‖ ∧
        0 < essSupNormOn (estimationError νE x xHatDot) (Icc 0 1) ∧
        filterActiveTime νE νU f B κ w h α x xs 0 1 1 = 1 ∧
        ∀ t ∈ Icc (0 : ℝ) 1,
          ‖x t - xs t‖ ≤
            Real.exp ((-3 / 2) * (t - 0) +
                l_sx * ‖blockDiagCLM νU νE B‖ *
                  filterActiveTime νE νU f B κ w h α x xs 0 1 t) *
                ‖x 0 - xs 0‖ +
              ‖blockDiagCLM νU νE B‖ *
                Real.exp (l_sx * ‖blockDiagCLM νU νE B‖ *
                  filterActiveTime νE νU f B κ w h α x xs 0 1 t) *
                (‖z 0 - staticFilter νE νU f B κ w h α (x 0)‖ /
                    (ε⁻¹ - l_sx * ‖blockDiagCLM νU νE B‖) +
                  dynamicFilterErrorBound ε l_sx ‖blockDiagCLM νU νE B‖
                    (filteredFieldSupOn νE νU f B κ w h α x 0 1)
                    (filterGainSup νE νU B h X)
                    (essSupNormOn (estimationError νE x xHatDot) (Icc 0 1)) / |(-3 / 2 : ℝ)|) := by
  intro E U νE νU f B κ w h α D X
  have hp2 : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hnorm_sq_eq : ∀ v : Fin 2 → ℝ,
      ‖WithLp.toLp (2 : ℝ≥0∞) v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := fun v ↦ by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  have hnorm_diag : ∀ c : ℝ,
      ‖WithLp.toLp (2 : ℝ≥0∞) (fun _ : Fin 2 ↦ c)‖ = |c| * Real.sqrt 2 := fun c ↦ by
    rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs]
    rw [show |c| ^ 2 + |c| ^ 2 = 2 * |c| ^ 2 by ring, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (abs_nonneg c)]
    ring
  have hadj_id : (ContinuousLinearMap.id ℝ ℝ).adjoint (1 : ℝ) = 1 := by
    apply ext_inner_right ℝ fun u ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left]
    simp
  have hid : ∀ r : ℝ, ContinuousLinearMap.id ℝ ℝ r = r := fun _ ↦ rfl
  have hgrad : ∀ (i : Fin 2) (xi : ℝ), rieGrad (h i) xi = 1 := fun i xi ↦ by
    have hhi : h i = fun t : ℝ ↦ t := rfl
    rw [hhi]
    apply ext_inner_right ℝ fun v ↦ ?_
    rw [inner_rieGrad, fderiv_fun_id]
    simp
  have hdir_id : ∀ (i : Fin 2) (xi : ℝ), normalizedControlDir (B i) (h i) xi = 1 := fun i xi ↦ by
    have hBi : B i = ContinuousLinearMap.id ℝ ℝ := rfl
    rw [normalizedControlDir_apply, controlLieVec_apply, hgrad i xi, hBi, hadj_id]
    norm_num
  have hf_lip : ∀ i : Fin 2, ∀ x ∈ D, ∃ C : ℝ≥0, ∃ s ∈ 𝓝 x,
      LipschitzOnWith C (fun y : WithNorm (Fin 2 → ℝ) νE ↦ f i y.val) s := by
    intro i x _
    refine ⟨4, univ, univ_mem, (LipschitzWith.of_dist_le_mul fun a b ↦ ?_).lipschitzOnWith⟩
    rw [Real.dist_eq, dist_eq_norm, WithNorm.norm_eq, lpBlockSeminorm_apply]
    let j : Fin 2 := ⟨1 - i.val, by omega⟩
    have hcomp_le : ∀ k : Fin 2, |(a.val - b.val) k| ≤ ‖WithLp.toLp (2 : ℝ≥0∞) (a.val - b.val)‖ :=
      fun k ↦ by
        have hk := PiLp.norm_apply_le (WithLp.toLp (2 : ℝ≥0∞) (a.val - b.val)) k
        simpa [Real.norm_eq_abs] using hk
    have hdiff : f i a.val - f i b.val =
        -2 * (a.val - b.val) i + (1 / 2 : ℝ) * (a.val - b.val) j := by
      simp only [f, Pi.sub_apply, j]
      ring
    have h2_abs : |(-2 : ℝ)| = 2 := by norm_num
    have hhalf_abs : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
    rw [hdiff]
    calc |-2 * (a.val - b.val) i + (1 / 2 : ℝ) * (a.val - b.val) j|
      _ ≤ |-2 * (a.val - b.val) i| + |(1 / 2 : ℝ) * (a.val - b.val) j| := abs_add_le _ _
      _ = 2 * |(a.val - b.val) i| + (1 / 2 : ℝ) * |(a.val - b.val) j| := by
          rw [abs_mul, abs_mul, h2_abs, hhalf_abs]
      _ ≤ 2 * ‖WithLp.toLp (2 : ℝ≥0∞) (a.val - b.val)‖ +
            (1 / 2 : ℝ) * ‖WithLp.toLp (2 : ℝ≥0∞) (a.val - b.val)‖ := by
          gcongr
          · exact hcomp_le i
          · exact hcomp_le j
      _ = (5 / 2 : ℝ) * ‖WithLp.toLp (2 : ℝ≥0∞) (a.val - b.val)‖ := by ring
      _ ≤ ((4 : ℝ≥0) : ℝ) * ‖WithLp.toLp (2 : ℝ≥0∞) (a.val - b.val)‖ :=
          mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _)
  have hκ_lip : ∀ i : Fin 2, ∀ xi : ℝ, ∃ C : ℝ≥0, ∃ s ∈ 𝓝 xi, LipschitzOnWith C (κ i) s :=
    fun i xi ↦ ⟨0, univ, univ_mem, by simp [κ, LipschitzOnWith]⟩
  have hh_c2 : ∀ i : Fin 2, ContDiff ℝ 2 (h i) := fun _ ↦ contDiff_id
  have hα_lip : ∀ i : Fin 2, ∀ r : ℝ, ∃ C : ℝ≥0, ∃ s ∈ 𝓝 r, LipschitzOnWith C (α i) s :=
    fun i r ↦ ⟨1, univ, univ_mem, LipschitzWith.id.lipschitzOnWith⟩
  have hwell : IsStrongWellPosedFilter νE f B κ w h α D := by
    refine ⟨fun y _ ↦ ⟨fun i ↦ -(f i y.val + B i (κ i (y.val i)) + w i + α i (h i (y.val i))),
        fun i ↦ ?_⟩, fun y _ i ↦ ?_⟩
    · simp [nominalField_apply, hgrad, B, κ]
      linarith
    · rw [controlLieVec_apply, hgrad i (y.val i),
        show B i = ContinuousLinearMap.id ℝ ℝ from rfl, hadj_id]
      norm_num
  have hcon : IsContractiveOn D (nominalField νE f (fun i ↦ (B i).toLinearMap) κ) (-3 / 2) := by
    refine ⟨by norm_num, Eventually.of_forall fun y ↦ ?_⟩
    let Fclm : WithNorm (Fin 2 → ℝ) νE →L[ℝ] WithNorm (Fin 2 → ℝ) νE :=
      let lm : WithNorm (Fin 2 → ℝ) νE →ₗ[ℝ] WithNorm (Fin 2 → ℝ) νE :=
        { toFun := nominalField νE f (fun i ↦ (B i).toLinearMap) κ
          map_add' := fun u v ↦ by
            ext i
            fin_cases i <;> simp [nominalField_apply, f, κ] <;> ring
          map_smul' := fun c u ↦ by
            ext i
            fin_cases i <;> simp [nominalField_apply, f, κ] <;> ring }
      { toLinearMap := lm, cont := lm.continuous_of_finiteDimensional }
    have hFeq : nominalField νE f (fun i ↦ (B i).toLinearMap) κ = Fclm := rfl
    rw [hFeq, Fclm.hasFDerivAt.fderiv]
    let _ : Nontrivial (WithNorm (Fin 2 → ℝ) νE) := ⟨⟨0, ⟨fun _ ↦ 1⟩, fun h0 ↦ by
      have hi := congrArg (fun z : WithNorm (Fin 2 → ℝ) νE ↦ z.val 0) h0
      simp at hi⟩⟩
    let T : WithNorm (Fin 2 → ℝ) νE →L[ℝ] WithNorm (Fin 2 → ℝ) νE :=
      ((2 : ℝ) / 3) • Fclm
    have hF_eq_smul : Fclm = ((3 : ℝ) / 2) • T := by
      ext u i
      simp [T, smul_smul]
    have hT_log : T.logNorm ≤ -1 := by
      refine logNorm_neg_one_le (3 / 4) (by norm_num) (by norm_num) T fun t ht v ↦ ?_
      have hsq : ‖v + t • T v‖ ^ 2 ≤ ((1 - t) * ‖v‖) ^ 2 := by
        rw [mul_pow, WithNorm.norm_eq, lpBlockSeminorm_apply, hnorm_sq_eq,
          WithNorm.norm_eq, lpBlockSeminorm_apply, hnorm_sq_eq]
        have hFclm : ∀ (u : WithNorm (Fin 2 → ℝ) νE) (k : Fin 2),
            (Fclm u).val k = -2 * u.val k + (1 / 2 : ℝ) * u.val ⟨1 - k.val, by omega⟩ := by
          intro u k
          change (nominalField νE f (fun j ↦ (B j).toLinearMap) κ u).val k = _
          simp [nominalField_apply, f, κ]
        have h0 : (v + t • T v).val 0 = (1 - (4 / 3) * t) * v.val 0 + (1 / 3) * t * v.val 1 := by
          have hT0 : (T v).val 0 = (2 / 3 : ℝ) * (Fclm v).val 0 := rfl
          rw [WithNorm.val_add, Pi.add_apply, WithNorm.val_smul, Pi.smul_apply, smul_eq_mul, hT0,
            hFclm v 0]
          change v.val 0 + t * ((2 / 3) * (-2 * v.val 0 + (1 / 2) * v.val 1)) = _
          ring
        have h1 : (v + t • T v).val 1 = (1 / 3) * t * v.val 0 + (1 - (4 / 3) * t) * v.val 1 := by
          have hT1 : (T v).val 1 = (2 / 3 : ℝ) * (Fclm v).val 1 := rfl
          rw [WithNorm.val_add, Pi.add_apply, WithNorm.val_smul, Pi.smul_apply, smul_eq_mul, hT1,
            hFclm v 1]
          change v.val 1 + t * ((2 / 3) * (-2 * v.val 1 + (1 / 2) * v.val 0)) = _
          ring
        rw [h0, h1]
        have hident :
            ((1 - (4 / 3) * t) * v.val 0 + (1 / 3) * t * v.val 1) ^ 2 +
              ((1 / 3) * t * v.val 0 + (1 - (4 / 3) * t) * v.val 1) ^ 2 =
              (1 - t) ^ 2 * (v.val 0 ^ 2 + v.val 1 ^ 2) -
                (1 / 3) * t * (2 - (8 / 3) * t) * (v.val 0 - v.val 1) ^ 2 := by ring
        rw [hident]
        have hcoef : 0 ≤ (1 / 3) * t * (2 - (8 / 3) * t) := by
          have ht1 : 0 ≤ t := ht.1.le
          have ht2 : 0 ≤ 2 - (8 / 3) * t := by linarith [ht.2]
          positivity
        nlinarith [sq_nonneg (v.val 0 - v.val 1)]
      exact le_of_sq_le_sq hsq (mul_nonneg (by linarith [ht.2]) (norm_nonneg v))
    rw [hF_eq_smul]
    calc (((3 : ℝ) / 2) • T).logNorm
      _ ≤ ((3 : ℝ) / 2) * T.logNorm := logNorm_smul_le (3 / 2) (by norm_num) T
      _ ≤ ((3 : ℝ) / 2) * (-1) := mul_le_mul_of_nonneg_left hT_log (by norm_num)
      _ = -3 / 2 := by ring
  obtain ⟨lsx_ex, hlsx_ex_nn, hlsx_ex_lip, hthm_ex⟩ :=
    thm_trajectoryDeviation_exists_lipschitz νU (isBlockMonotone_lpBlockSeminorm U 2 (by norm_num))
      isOpen_univ convex_univ (subset_univ X) (isCompact_closedBall (0 : WithNorm (Fin 2 → ℝ) νE) 8)
      hf_lip hκ_lip hh_c2 hα_lip hwell hcon
  have hB_eq_norm : ∀ u : WithNorm (Fin 2 → ℝ) νU, ‖blockDiagCLM νU νE B u‖ = ‖u‖ := fun u ↦ by
    rw [WithNorm.norm_eq, WithNorm.norm_eq, lpBlockSeminorm_apply, lpBlockSeminorm_apply]
    have hval : (blockDiagCLM νU νE B u).val = u.val := by
      ext i
      rw [blockDiagCLM_apply]
      dsimp [B]
      exact hid _
    rw [hval]
  have hB_norm : ‖blockDiagCLM νU νE B‖ = 1 := by
    refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_) ?_
    · rw [one_mul, hB_eq_norm]
    · let u1 : WithNorm (Fin 2 → ℝ) νU := ⟨fun _ ↦ 1⟩
      have hu1_norm : ‖u1‖ = Real.sqrt 2 := by
        rw [WithNorm.norm_eq, lpBlockSeminorm_apply, hnorm_diag]
        simp
      have hu1_pos : 0 < ‖u1‖ := by
        rw [hu1_norm]
        exact Real.sqrt_pos.mpr (by norm_num)
      have hle := (blockDiagCLM νU νE B).le_opNorm u1
      rw [hB_eq_norm] at hle
      exact le_of_mul_le_mul_right (by simpa [one_mul] using hle) hu1_pos
  let l_sx : ℝ := max (3 / 2) lsx_ex
  have hl_sx_pos : 0 < l_sx := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hl_sx_lip : ∀ a ∈ X, ∀ b ∈ X,
      ‖staticFilter νE νU f B κ w h α a - staticFilter νE νU f B κ w h α b‖ ≤
        l_sx * ‖a - b‖ := fun a ha b hb ↦
    (hlsx_ex_lip a ha b hb).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  obtain ⟨m_nat, hm_gt⟩ := exists_nat_gt (2 * l_sx)
  let m : ℕ := max 2 m_nat
  have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_max_left 2 m_nat
  have hm_gt_2lsx : 2 * l_sx < (m : ℝ) := by
    have hm_le : (m_nat : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_max_right 2 m_nat
    linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  let k : ℝ := (2 * (m : ℝ) - 1) * ((m : ℝ) + 1) / (2 * (m : ℝ))
  have hk_gt : l_sx < k := by
    have hdiff : k - (m : ℝ) = ((m : ℝ) - 1) / (2 * (m : ℝ)) := by
      dsimp [k]
      field_simp [hm_pos.ne']
      ring
    have hm1_pos : 0 < (m : ℝ) - 1 := by linarith
    have hpos_diff : 0 < ((m : ℝ) - 1) / (2 * (m : ℝ)) := by positivity
    linarith
  have hk_pos : 0 < k := hl_sx_pos.trans hk_gt
  let ε : ℝ := k⁻¹
  have hε_pos : 0 < ε := inv_pos.mpr hk_pos
  have hε_inv : ε⁻¹ = k := inv_inv k
  let rRate : ℝ := -((m : ℝ) + 1)
  let x : ℝ → WithNorm (Fin 2 → ℝ) νE :=
    fun t ↦ ⟨fun _ ↦ 1 + 2 * Real.exp (rRate * t)⟩
  let z : ℝ → WithNorm (Fin 2 → ℝ) νU :=
    fun t ↦ ⟨fun _ ↦ 5 / 2 - (2 * (m : ℝ) - 1) * Real.exp (rRate * t)⟩
  let xs : ℝ → WithNorm (Fin 2 → ℝ) νE :=
    fun t ↦ ⟨fun _ ↦ Real.exp (-t)⟩
  let xHatDot : ℝ → Fin 2 → ℝ :=
    fun t _ ↦ -2 * ((m : ℝ) + 1) * Real.exp (rRate * t) - 1
  have hs_eval : ∀ q : ℝ,
      staticFilter νE νU f B κ w h α ⟨fun _ ↦ q⟩ = ⟨fun _ ↦ max 0 ((1 / 2 : ℝ) * q + 1)⟩ :=
    fun q ↦ by
      ext i
      have hres : cbfResidual νE f B κ w h α i ⟨fun _ ↦ q⟩ = -((1 / 2 : ℝ) * q + 1) := by
        rw [cbfResidual_apply, hgrad i q]
        dsimp [f, B, κ, w, h, α]
        simp only [add_zero, starRingEnd_apply, star_trivial, mul_one]
        ring
      rw [staticFilter_apply, staticFilterSub_def, hres, neg_neg, hdir_id i q, smul_eq_mul,
        mul_one]
  have hx_hasDeriv : ∀ t : ℝ,
      HasDerivAt x (⟨fun _ ↦ -2 * ((m : ℝ) + 1) * Real.exp (rRate * t)⟩ :
        WithNorm (Fin 2 → ℝ) νE) t := fun t ↦ by
    let e0 : WithNorm (Fin 2 → ℝ) νE := ⟨fun _ ↦ 1⟩
    have hx_eq : x = fun τ : ℝ ↦ (1 + 2 * Real.exp (rRate * τ)) • e0 := by
      ext τ i
      simp [x, e0, smul_eq_mul]
    rw [hx_eq]
    have hexp : HasDerivAt (fun τ : ℝ ↦ Real.exp (rRate * τ))
        (Real.exp (rRate * t) * rRate) t := by
      simpa using ((hasDerivAt_id' t).const_mul rRate).exp
    have hs_d : HasDerivAt (fun τ : ℝ ↦ 1 + 2 * Real.exp (rRate * τ))
        (-2 * ((m : ℝ) + 1) * Real.exp (rRate * t)) t := by
      have hd := (hexp.const_mul (2 : ℝ)).const_add (1 : ℝ)
      refine hd.congr_deriv ?_
      dsimp [rRate]
      ring
    convert hs_d.smul_const e0 using 1
    ext i
    simp [e0, smul_eq_mul]
  have hz_hasDeriv : ∀ t : ℝ,
      HasDerivAt z (⟨fun _ ↦ (2 * (m : ℝ) - 1) * ((m : ℝ) + 1) * Real.exp (rRate * t)⟩ :
        WithNorm (Fin 2 → ℝ) νU) t := fun t ↦ by
    let u0 : WithNorm (Fin 2 → ℝ) νU := ⟨fun _ ↦ 1⟩
    have hz_eq : z = fun τ : ℝ ↦ (5 / 2 - (2 * (m : ℝ) - 1) * Real.exp (rRate * τ)) • u0 := by
      ext τ i
      simp [z, u0, smul_eq_mul]
    rw [hz_eq]
    have hexp : HasDerivAt (fun τ : ℝ ↦ Real.exp (rRate * τ))
        (Real.exp (rRate * t) * rRate) t := by
      simpa using ((hasDerivAt_id' t).const_mul rRate).exp
    have hs_d : HasDerivAt (fun τ : ℝ ↦ 5 / 2 - (2 * (m : ℝ) - 1) * Real.exp (rRate * τ))
        ((2 * (m : ℝ) - 1) * ((m : ℝ) + 1) * Real.exp (rRate * t)) t := by
      have hd := (hasDerivAt_const t (5 / 2 : ℝ)).sub (hexp.const_mul (2 * (m : ℝ) - 1))
      refine hd.congr_deriv ?_
      dsimp [rRate]
      ring
    convert hs_d.smul_const u0 using 1
    ext i
    simp [u0, smul_eq_mul]
  have hxs_hasDeriv : ∀ t : ℝ,
      HasDerivAt xs (⟨fun _ ↦ -Real.exp (-t)⟩ : WithNorm (Fin 2 → ℝ) νE) t := fun t ↦ by
    let e0 : WithNorm (Fin 2 → ℝ) νE := ⟨fun _ ↦ 1⟩
    have hxs_eq : xs = fun τ : ℝ ↦ Real.exp (-τ) • e0 := by
      ext τ i
      simp [xs, e0, smul_eq_mul]
    rw [hxs_eq]
    have hs_d : HasDerivAt (fun τ : ℝ ↦ Real.exp (-τ)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_id t).neg.exp
    convert hs_d.smul_const e0 using 1
    ext i
    simp [e0, smul_eq_mul]
  have hx_ac : AbsolutelyContinuousOnInterval x 0 1 := by
    let C : ℝ≥0 := (2 * ((m : ℝ) + 1) * Real.sqrt 2).toNNReal
    have hlip : LipschitzOnWith C x (uIcc 0 1) := by
      refine (convex_uIcc 0 1).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
        (fun τ _ ↦ (hx_hasDeriv τ).hasDerivWithinAt) fun τ hτ ↦ ?_
      rw [uIcc_of_le zero_le_one] at hτ
      rw [← NNReal.coe_le_coe, coe_nnNorm, WithNorm.norm_eq, lpBlockSeminorm_apply, hnorm_diag]
      have hm1 : 0 < (m : ℝ) + 1 := by linarith
      have hrate : -2 * ((m : ℝ) + 1) * Real.exp (rRate * τ) < 0 := by
        have := Real.exp_pos (rRate * τ)
        nlinarith
      rw [abs_of_neg hrate]
      have hexp1 : Real.exp (rRate * τ) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by dsimp [rRate]; linarith) hτ.1)
      have hle : -(-2 * ((m : ℝ) + 1) * Real.exp (rRate * τ)) * Real.sqrt 2 ≤
          2 * ((m : ℝ) + 1) * Real.sqrt 2 := by
        calc -(-2 * ((m : ℝ) + 1) * Real.exp (rRate * τ)) * Real.sqrt 2
          _ = 2 * ((m : ℝ) + 1) * Real.sqrt 2 * Real.exp (rRate * τ) := by ring
          _ ≤ 2 * ((m : ℝ) + 1) * Real.sqrt 2 * 1 := by gcongr
          _ = 2 * ((m : ℝ) + 1) * Real.sqrt 2 := by ring
      exact hle.trans (Real.le_coe_toNNReal _)
    exact hlip.absolutelyContinuousOnInterval
  have hz_ac : AbsolutelyContinuousOnInterval z 0 1 := by
    let C : ℝ≥0 := ((2 * (m : ℝ) - 1) * ((m : ℝ) + 1) * Real.sqrt 2).toNNReal
    have hlip : LipschitzOnWith C z (uIcc 0 1) := by
      refine (convex_uIcc 0 1).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
        (fun τ _ ↦ (hz_hasDeriv τ).hasDerivWithinAt) fun τ hτ ↦ ?_
      rw [uIcc_of_le zero_le_one] at hτ
      rw [← NNReal.coe_le_coe, coe_nnNorm, WithNorm.norm_eq, lpBlockSeminorm_apply, hnorm_diag]
      have hm21 : 0 < 2 * (m : ℝ) - 1 := by linarith
      have hrate : 0 ≤ (2 * (m : ℝ) - 1) * ((m : ℝ) + 1) * Real.exp (rRate * τ) := by positivity
      rw [abs_of_nonneg hrate]
      have hexp1 : Real.exp (rRate * τ) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by dsimp [rRate]; linarith) hτ.1)
      have hle : (2 * (m : ℝ) - 1) * ((m : ℝ) + 1) * Real.exp (rRate * τ) * Real.sqrt 2 ≤
          (2 * (m : ℝ) - 1) * ((m : ℝ) + 1) * Real.sqrt 2 := by
        calc (2 * (m : ℝ) - 1) * ((m : ℝ) + 1) * Real.exp (rRate * τ) * Real.sqrt 2
          _ = (2 * (m : ℝ) - 1) * ((m : ℝ) + 1) * Real.sqrt 2 * Real.exp (rRate * τ) := by ring
          _ ≤ (2 * (m : ℝ) - 1) * ((m : ℝ) + 1) * Real.sqrt 2 * 1 := by gcongr
          _ = (2 * (m : ℝ) - 1) * ((m : ℝ) + 1) * Real.sqrt 2 := by ring
      exact hle.trans (Real.le_coe_toNNReal _)
    exact hlip.absolutelyContinuousOnInterval
  have hxs_ac : AbsolutelyContinuousOnInterval xs 0 1 := by
    let C : ℝ≥0 := (Real.sqrt 2).toNNReal
    have hlip : LipschitzOnWith C xs (uIcc 0 1) := by
      refine (convex_uIcc 0 1).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
        (fun τ _ ↦ (hxs_hasDeriv τ).hasDerivWithinAt) fun τ hτ ↦ ?_
      rw [uIcc_of_le zero_le_one] at hτ
      rw [← NNReal.coe_le_coe, coe_nnNorm, WithNorm.norm_eq, lpBlockSeminorm_apply, hnorm_diag,
        abs_neg, abs_of_pos (Real.exp_pos _)]
      have hexp1 : Real.exp (-τ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hτ.1])
      have hle : Real.exp (-τ) * Real.sqrt 2 ≤ Real.sqrt 2 := by
        have hsqrt_nn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
        nlinarith
      exact hle.trans (Real.le_coe_toNNReal _)
    exact hlip.absolutelyContinuousOnInterval
  have htts : IsTwoTimeScaleTraj νE νU f B κ w h α D ε 0 1 x z xHatDot := by
    refine ⟨hε_pos, zero_le_one, hx_ac, hz_ac, fun _ _ ↦ mem_univ _,
      Eventually.of_forall fun τ ↦ ?_, Eventually.of_forall fun τ ↦ ?_⟩
    · have hrhs : nominalField νE f (fun i ↦ (B i).toLinearMap) κ (x τ) +
          blockDiagCLM νU νE B (z τ) + ⟨w⟩ =
          ⟨fun _ ↦ -2 * ((m : ℝ) + 1) * Real.exp (rRate * τ)⟩ := by
        ext i
        rw [WithNorm.val_add, Pi.add_apply, WithNorm.val_add, Pi.add_apply,
          nominalField_apply, blockDiagCLM_apply]
        dsimp [f, B, κ, x, z, w]
        rw [hid]
        ring
      rw [hrhs]
      exact hx_hasDeriv τ
    · have hmax_pos : 0 ≤ (1 / 2 : ℝ) * (1 + 2 * Real.exp (rRate * τ)) + 2 := by positivity
      have hrhs : dynamicFastFilterField νE νU B h α ε (x τ) (z τ) (xHatDot τ) =
          ⟨fun _ ↦ (2 * (m : ℝ) - 1) * ((m : ℝ) + 1) * Real.exp (rRate * τ)⟩ := by
        ext i
        have heta : etaHat νE B h α i (x τ) ((z τ).val i) (xHatDot τ i) =
            -((1 / 2 : ℝ) * (1 + 2 * Real.exp (rRate * τ)) + 2) := by
          rw [etaHat_apply, hgrad i _]
          dsimp [B, z, xHatDot, h, x, α]
          simp only [starRingEnd_apply, star_trivial, mul_one]
          ring
        have hmax : max 0 (-etaHat νE B h α i (x τ) ((z τ).val i) (xHatDot τ i)) =
            (1 / 2 : ℝ) * (1 + 2 * Real.exp (rRate * τ)) + 2 := by
          rw [heta, neg_neg]
          exact max_eq_right hmax_pos
        rw [dynamicFastFilterField_apply, dynamicFilterSub_apply, hmax, hdir_id i _, hε_inv]
        simp only [smul_eq_mul, mul_one]
        have hzt : (z τ).val i = 5 / 2 - (2 * (m : ℝ) - 1) * Real.exp (rRate * τ) := rfl
        rw [hzt]
        dsimp [k]
        field_simp [hm_pos.ne']
        ring
      rw [hrhs]
      exact hz_hasDeriv τ
  have hfilt : IsFilteredTraj νE νU f B κ w h α D 0 1 xs := by
    refine ⟨zero_le_one, hxs_ac, fun _ _ ↦ mem_univ _, Eventually.of_forall fun τ ↦ ?_⟩
    have hmax_pos : 0 ≤ (1 / 2 : ℝ) * Real.exp (-τ) + 1 := by positivity
    have hrhs : filteredVectorField νE νU f B κ w h α (xs τ) = ⟨fun _ ↦ -Real.exp (-τ)⟩ := by
      have hs_xs : staticFilter νE νU f B κ w h α (xs τ) =
          ⟨fun _ ↦ (1 / 2 : ℝ) * Real.exp (-τ) + 1⟩ := by
        dsimp [xs]
        rw [hs_eval (Real.exp (-τ))]
        ext i
        exact max_eq_right hmax_pos
      ext i
      rw [filteredVectorField_apply]
      have hsub : staticFilterSub νE f B κ w h α i (xs τ) = (1 / 2 : ℝ) * Real.exp (-τ) + 1 :=
        congrArg (fun u : WithNorm (Fin 2 → ℝ) νU ↦ u.val i) hs_xs
      rw [hsub]
      dsimp [f, B, κ, w, xs]
      rw [ContinuousLinearMap.map_zero, add_zero, hid]
      ring
    rw [hrhs]
    exact hxs_hasDeriv τ
  have hxX : ∀ t ∈ Icc (0 : ℝ) 1, x t ∈ X := fun t ht ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, WithNorm.norm_eq, lpBlockSeminorm_apply]
    have hx_eq : (x t).val = fun _ : Fin 2 ↦ 1 + 2 * Real.exp (rRate * t) := rfl
    rw [hx_eq, hnorm_diag]
    have hexp1 : Real.exp (rRate * t) ≤ 1 := by
      refine Real.exp_le_one_iff.mpr ?_
      exact mul_nonpos_of_nonpos_of_nonneg (by dsimp [rRate]; linarith) ht.1
    have hpos : 0 ≤ 1 + 2 * Real.exp (rRate * t) := by positivity
    rw [abs_of_nonneg hpos]
    have hsqrt2 : Real.sqrt 2 ≤ 2 := by
      refine Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    nlinarith
  have hxsX : ∀ t ∈ Icc (0 : ℝ) 1, xs t ∈ X := fun t ht ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, WithNorm.norm_eq, lpBlockSeminorm_apply]
    have hxs_eq : (xs t).val = fun _ : Fin 2 ↦ Real.exp (-t) := rfl
    rw [hxs_eq, hnorm_diag]
    have hexp1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.1])
    rw [abs_of_pos (Real.exp_pos _)]
    have hsqrt2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    nlinarith [Real.exp_pos (-t)]
  have he_eq : estimationError νE x xHatDot = fun _ ↦ (⟨fun _ ↦ -1⟩ : WithNorm (Fin 2 → ℝ) νE) := by
    ext τ i
    rw [estimationError_apply, (hx_hasDeriv τ).deriv]
    dsimp [xHatDot]
    ring
  have he_norm : ‖(⟨fun _ ↦ -1⟩ : WithNorm (Fin 2 → ℝ) νE)‖ = Real.sqrt 2 := by
    rw [WithNorm.norm_eq, lpBlockSeminorm_apply, hnorm_diag]
    simp
  have hvol_ne_top : volume (Icc (0 : ℝ) 1) ≠ ⊤ := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  have he_meas : AEStronglyMeasurable (estimationError νE x xHatDot)
      (volume.restrict (Icc 0 1)) := by
    rw [he_eq]
    exact aestronglyMeasurable_const
  have he_ess_eq : MeasureTheory.eLpNorm (estimationError νE x xHatDot) ⊤
      (volume.restrict (Icc 0 1)) = ENNReal.ofReal (Real.sqrt 2) := by
    have hpos_vol : volume.restrict (Icc (0 : ℝ) 1) ≠ 0 := by
      intro hzero
      have h1 : (volume.restrict (Icc (0 : ℝ) 1)) univ = 0 := by simp [hzero]
      rw [Measure.restrict_apply_univ, Real.volume_Icc] at h1
      simp at h1
    rw [he_eq, MeasureTheory.eLpNorm_const _ (by norm_num) hpos_vol, ← ofReal_norm, he_norm]
    simp
  have he_ess : MeasureTheory.eLpNorm (estimationError νE x xHatDot) ⊤
      (volume.restrict (Icc 0 1)) ≠ ⊤ := by
    rw [he_ess_eq]
    exact ENNReal.ofReal_ne_top
  have hgain : ε⁻¹ > l_sx * ‖blockDiagCLM νU νE B‖ := by
    rw [hε_inv, hB_norm, mul_one]
    exact hk_gt
  refine ⟨isBlockMonotone_lpBlockSeminorm U 2 (by norm_num), isOpen_univ, convex_univ,
    subset_univ X, isCompact_closedBall (0 : WithNorm (Fin 2 → ℝ) νE) 8,
    hf_lip, hκ_lip, hh_c2, hα_lip, hwell, hcon,
    l_sx, hl_sx_pos, hl_sx_lip, ε, x, xs, z, xHatDot, htts, hfilt, hxX, hxsX, ?_,
    he_meas, he_ess, hgain, ?_, ?_, ?_, ?_, ?_⟩
  · intro t _
    refine ⟨mem_univ _, fun i ↦ ?_⟩
    simp [mem_localSafeSet, h, xs, (Real.exp_pos _).le]
  · rw [norm_pos_iff]
    intro h0
    have hi := congrArg (fun v : WithNorm (Fin 2 → ℝ) νE ↦ v.val 0) h0
    simp [x, xs] at hi
  · rw [norm_pos_iff]
    intro h0
    have hs0 : staticFilter νE νU f B κ w h α (x 0) = ⟨fun _ ↦ 5 / 2⟩ := by
      have hx0 : x 0 = ⟨fun _ ↦ 3⟩ := by
        ext i
        dsimp [x]
        norm_num
      rw [hx0, hs_eval 3]
      ext i
      norm_num
    have hi := congrArg (fun u : WithNorm (Fin 2 → ℝ) νU ↦ u.val 0) h0
    rw [hs0] at hi
    simp [z] at hi
    linarith
  · rw [essSupNormOn_def, he_ess_eq, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
    exact Real.sqrt_pos.mpr (by norm_num)
  · have hA_eq : filterActiveSet νE νU f B κ w h α x xs 0 1 = Icc 0 1 := by
      ext τ
      simp only [filterActiveSet_def, filterInactiveSet_def, Set.mem_sdiff]
      refine ⟨fun hτ ↦ hτ.1, fun hτ ↦ ⟨hτ, fun hmem ↦ ?_⟩⟩
      have hzero := hmem.2.1
      have hmax_pos : 0 ≤ (1 / 2 : ℝ) * (1 + 2 * Real.exp (rRate * τ)) + 1 := by positivity
      have hsx : staticFilter νE νU f B κ w h α (x τ) =
          ⟨fun _ ↦ (1 / 2 : ℝ) * (1 + 2 * Real.exp (rRate * τ)) + 1⟩ := by
        dsimp [x]
        rw [hs_eval (1 + 2 * Real.exp (rRate * τ))]
        ext i
        exact max_eq_right hmax_pos
      have hi := congrArg (fun u : WithNorm (Fin 2 → ℝ) νU ↦ u.val 0) (hsx.symm.trans hzero)
      change (1 / 2 : ℝ) * (1 + 2 * Real.exp (rRate * τ)) + 1 = 0 at hi
      linarith [Real.exp_pos (rRate * τ)]
    rw [filterActiveTime_def, hA_eq, intervalIntegral.integral_of_le zero_le_one]
    have hcongr : Set.EqOn
        ((Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))) (fun _ ↦ 1) (Ioc 0 1) :=
      fun _ hτ ↦ Set.indicator_of_mem (Ioc_subset_Icc_self hτ) _
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr, setIntegral_const]
    simp
  · intro t ht
    exact thm_trajectoryDeviation νU (isBlockMonotone_lpBlockSeminorm U 2 (by norm_num))
      isOpen_univ convex_univ (subset_univ X) (isCompact_closedBall (0 : WithNorm (Fin 2 → ℝ) νE) 8)
      hf_lip hκ_lip (fun i ↦ (hh_c2 i).of_le one_le_two)
      (fun i ↦ LocallyLipschitz.continuous (hα_lip i))
      hwell hcon hl_sx_pos.le hl_sx_lip htts hfilt hxX hxsX he_meas he_ess hgain ht

end JointWitness

end Papers.arxiv_2603_03632
