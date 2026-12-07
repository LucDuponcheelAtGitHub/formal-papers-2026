module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vaibhav Upadhyay, Siddhartha Ganguly,
   Debasish Chatterjee, "Exact Solutions to a Class of Constrained Optimal Control Problems via
   Lossless Convexification for Digital Control", arXiv:2607.12109v1,
   https://arxiv.org/abs/2607.12109, DOI: https://doi.org/10.1016/j.automatica.2026.113169.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_12109.CSIPFormulation
public import Papers.arxiv_2607_12109.ProblemSetup

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Endpoint Repair of the Half-Open Parametrization Basis at `t = T`

Formalizes the right-endpoint discrepancy of the literal half-open indicator basis
`ψ_k(t) = 1_{[t_k, t_{k+1})}(t)` (`Problem_Setup.tex:97-104`, `eq:param_basis` in
`arXiv:2607.12109v1`), where `s^{𝒟}(T) = 0 < ρ₁` violates the convexified lower bound at
`t = T`, and verifies that clamping `t = T` to the final grid bin (`paramControlFun` and
`paramSlackFun`) agrees on `[0, T)`, leaves all state trajectories and relaxed costs unchanged, and
restores exact `[0, T]` feasibility equivalence.

## Main declarations

- `Papers.arxiv_2607_12109.unclampedParamSlackFun`,
  `Papers.arxiv_2607_12109.unclampedParamControlFun`,
  `Papers.arxiv_2607_12109.unclampedParamSlack_right_eq_zero`,
  `Papers.arxiv_2607_12109.unclampedParamSlack_violates_lower_bound_at_right`,
  `Papers.arxiv_2607_12109.clamped_parametrization_preserves_trajectories_and_cost`.

## Source correspondence

Anchored to `arXiv:2607.12109v1`:
- `Problem_Setup.tex`: Section 2.2, `eq:param_basis` (lines 97–104), `eq:cont_param_constraint`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped Matrix

namespace Papers.arxiv_2607_12109

section BasisEndpointRepair

/-- Literal half-open basis parametrization `ψ_k = 1_{[t_k, t_{k+1})}` for the slack profile,
which evaluates to `0` at `t = T`. -/
@[expose]
noncomputable def unclampedParamSlackFun (T : ℝ) (N : ℕ) (β : Fin N → ℝ) (t : ℝ) : ℝ :=
  Dynamics.piecewiseConstFun 0 T N (fun k ↦ if hk : k < N then β ⟨k, hk⟩ else 0) t

/-- Literal half-open basis parametrization `ψ_k = 1_{[t_k, t_{k+1})}` for the control profile. -/
@[expose]
noncomputable def unclampedParamControlFun {du : ℕ} (T : ℝ) (N : ℕ)
    (α : Fin N → EuclideanSpace ℝ (Fin du)) (t : ℝ) : EuclideanSpace ℝ (Fin du) :=
  Dynamics.piecewiseConstFun 0 T N (fun k ↦ if hk : k < N then α ⟨k, hk⟩ else 0) t

theorem unclampedParamSlackFun_def (T : ℝ) (N : ℕ) (β : Fin N → ℝ) :
    unclampedParamSlackFun T N β =
      Dynamics.piecewiseConstFun 0 T N (fun k ↦ if hk : k < N then β ⟨k, hk⟩ else 0) := rfl

theorem unclampedParamControlFun_def {du : ℕ} (T : ℝ) (N : ℕ)
    (α : Fin N → EuclideanSpace ℝ (Fin du)) :
    unclampedParamControlFun T N α =
      Dynamics.piecewiseConstFun 0 T N (fun k ↦ if hk : k < N then α ⟨k, hk⟩ else 0) := rfl

/-- At the right endpoint `t = T` (`0 < T`, `0 < N`), the literal half-open indicator basis
`Problem_Setup.tex:97-104` vanishes identically (`s^{𝒟}(T) = 0`). -/
theorem unclampedParamSlack_right_eq_zero {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 0 < N)
    (β : Fin N → ℝ) : unclampedParamSlackFun T N β T = 0 := by
  rw [unclampedParamSlackFun, Dynamics.piecewiseConstFun_apply_right hT.ne hN.ne']
  exact dite_eq_right (lt_irrefl N)

/-- Whenever `0 < P.rho1` (`P.IsRegular`, `0 < N`), the literal half-open basis fails the
convexified lower bound `P.rho1 ≤ s(T)` at `t = P.T` for every slack vector `β : Fin N → ℝ`,
whereas the clamped parametrization `paramSlackFun P.T N β` preserves the final bin value
`β ⟨N - 1, _⟩` at `t = P.T`. -/
theorem unclampedParamSlack_violates_lower_bound_at_right {dx du dr m : ℕ}
    (P : AnnularLinearOCP dx du dr m) (hP : P.IsRegular) {N : ℕ} (hN : 0 < N)
    (β : Fin N → ℝ) :
    ¬ P.rho1 ≤ unclampedParamSlackFun P.T N β P.T ∧
      paramSlackFun P.T N β P.T = β ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ := by
  refine ⟨?_, ?_⟩
  · rw [unclampedParamSlack_right_eq_zero hP.T_pos hN β]
    exact not_le.mpr hP.rho1_pos
  · rw [paramSlackFun_def, Dynamics.clampedPiecewiseConstFun_apply_right hP.T_pos.ne hN]
    exact dite_eq_left (Nat.sub_lt hN zero_lt_one)

/-- Clamping the last grid interval at `t = P.T` agrees with the unclamped half-open
parametrization on `[0, P.T)`, preserves all state trajectories on `[0, P.T]` and the relaxed
objective cost, and restores pointwise feasibility equivalence on `[0, P.T]` for every
`w ∈ P.paramFeasSet N`. -/
theorem clamped_parametrization_preserves_trajectories_and_cost {dx du dr m : ℕ}
    (P : AnnularLinearOCP dx du dr m) (hT : 0 < P.T) {N : ℕ} (hN : 0 < N)
    (x0 : EuclideanSpace ℝ (Fin dx)) (w : ParamSpace du N) :
    (∀ t ∈ Ico 0 P.T,
      paramControlFun P.T N w.1 t = unclampedParamControlFun P.T N w.1 t ∧
      paramSlackFun P.T N w.2 t = unclampedParamSlackFun P.T N w.2 t) ∧
    (∀ t ∈ Icc 0 P.T,
      P.stateTrajectory x0 (paramControlFun P.T N w.1) t =
        P.stateTrajectory x0 (unclampedParamControlFun P.T N w.1) t) ∧
    P.relaxedCost x0 (paramControlFun P.T N w.1) (paramSlackFun P.T N w.2) =
      P.relaxedCost x0 (unclampedParamControlFun P.T N w.1)
        (unclampedParamSlackFun P.T N w.2) ∧
    (w ∈ P.paramFeasSet N ↔ ∀ t ∈ Icc 0 P.T,
      paramSlackFun P.T N w.2 t ∈ Icc P.rho1 P.rho2 ∧
      (∀ j : Fin m, (P.C *ᵥ (paramControlFun P.T N w.1 t).ofLp) j ≤ P.d j) ∧
      P.kappa (paramControlFun P.T N w.1 t) ≤ paramSlackFun P.T N w.2 t) := by
  have hIco : ∀ t ∈ Ico 0 P.T,
      paramControlFun P.T N w.1 t = unclampedParamControlFun P.T N w.1 t ∧
      paramSlackFun P.T N w.2 t = unclampedParamSlackFun P.T N w.2 t := fun t ht ↦
    ⟨Dynamics.clampedPiecewiseConstFun_eq_piecewiseConstFun_of_mem_Ico hT hN _ ht,
      Dynamics.clampedPiecewiseConstFun_eq_piecewiseConstFun_of_mem_Ico hT hN _ ht⟩
  have hae_ne : ∀ᵐ s ∂volume, s ≠ P.T := by
    rw [ae_iff]
    simp
  have htraj : ∀ t ∈ Icc 0 P.T,
      P.stateTrajectory x0 (paramControlFun P.T N w.1) t =
        P.stateTrajectory x0 (unclampedParamControlFun P.T N w.1) t := by
    intro t ht
    apply (WithLp.equiv 2 (Fin dx → ℝ)).injective
    simp only [WithLp.equiv_apply, AnnularLinearOCP.stateTrajectory_ofLp,
      Matrix.linearVariationOfConstants_def, sub_zero]
    congr 1
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hae_ne] with s hs_ne hs_uIoc
    rw [uIoc_of_le ht.1] at hs_uIoc
    have hs_Ico : s ∈ Ico 0 P.T := ⟨hs_uIoc.1.le, lt_of_le_of_ne (hs_uIoc.2.trans ht.2) hs_ne⟩
    rw [(hIco s hs_Ico).1]
  have hcost :
      P.relaxedCost x0 (paramControlFun P.T N w.1) (paramSlackFun P.T N w.2) =
        P.relaxedCost x0 (unclampedParamControlFun P.T N w.1)
          (unclampedParamSlackFun P.T N w.2) := by
    rw [AnnularLinearOCP.relaxedCost_def, AnnularLinearOCP.relaxedCost_def,
      htraj P.T (right_mem_Icc.mpr hT.le)]
    congr 1
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hae_ne] with s hs_ne hs_uIoc
    rw [uIoc_of_le hT.le] at hs_uIoc
    have hs_Ico : s ∈ Ico 0 P.T := ⟨hs_uIoc.1.le, lt_of_le_of_ne hs_uIoc.2 hs_ne⟩
    rw [(hIco s hs_Ico).2]
  exact ⟨hIco, htraj, hcost, P.mem_paramFeasSet_iff_forall_mem_Icc hT hN⟩

end BasisEndpointRepair

end Papers.arxiv_2607_12109
