module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debashis Guha, "Consolidation-Expansion
   Operator Mechanics:A Unified Framework for Adaptive Learning", arXiv:2605.09968 (v2),
   https://arxiv.org/abs/2605.09968v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_09968.DomainActorCritic

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Consolidation-Expansion Operator Mechanics: Baseline Linear Actor-Critic

This module formalizes the TD expansion operator `P_e`, baseline actor-critic consolidation `Q₀`,
and the policy-subspace rank deficiency of the baseline expected commutator Jacobian from
Section 4.9 of Debashis Guha's preprint *"Consolidation-Expansion Operator Mechanics: A Unified
Framework for Adaptive Learning"* (`arXiv:2605.09968v2`), inside
`namespace Papers.arxiv_2605_09968`.

## Main declarations

1. **TD expansion operator and Jacobian**:
   - `tdDelta`, `tdError`, `rlExpansion`, and `rlExpansionJacobian`.
   - `rlExpansion_eq_const_add_jacobian`, `rlExpansion_zero_of_tdError_eq_zero`,
     `hasFDerivAt_rlExpansion`, `fderiv_rlExpansion`, `rlExpansion_contDiff_and_hessian_zero`,
     and `rlExpansion_lipschitz`.
2. **Baseline consolidation and commutator rank deficiency**:
   - `rlBaselineQ`, `rlBaselineQ_zero`, `hasFDerivAt_rlBaselineQ_zero`, and
     `fderiv_rlBaselineQ_zero`.
   - `commutatorJacobian_rlBaselineQ`, `expectedCommutatorJacobian_rlBaselineQ`,
     `rlBaseline_commutator_apply_policy`, and `rlBaseline_policySubspace_le_ker`.

## Source correspondence

- `opmech_foundations.tex` (`arXiv:2605.09968v2`):
  - Section 4.9 (`sec:theory_domains`, *Reinforcement Learning: Linear Actor-Critic*,
    lines 1979--2029) and Section 5.2 (lines 2166--2194):
    TD expansion and Jacobian (`tdDelta`, `tdError`, `rlExpansion`, `rlExpansionJacobian`,
    `fderiv_rlExpansion`), baseline consolidation and Jacobian (`rlBaselineQ`,
    `fderiv_rlBaselineQ_zero`), and Theorem `prop:rl_rank_deficient`
    (`commutatorJacobian_rlBaselineQ`, `expectedCommutatorJacobian_rlBaselineQ`,
    `rlBaseline_commutator_apply_policy`, `rlBaseline_policySubspace_le_ker`).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory InnerProductSpace
open scoped ENNReal NNReal Topology InnerProductSpace

namespace Papers.arxiv_2605_09968

/-! ### TD Expansion, Baseline Actor-Critic, and `prop:rl_rank_deficient` -/

section BaselineActorCritic

/-- TD feature difference vector `Δ_e = γ_RL • φ'_e - φ_e`. -/
@[expose] def tdDelta {E : Type*} {d : ℕ} (γRL : ℝ)
    (φ φ' : E → EuclideanSpace ℝ (Fin d)) (e : E) : EuclideanSpace ℝ (Fin d) :=
  γRL • φ' e - φ e

/-- Definitional unfolding of `tdDelta`. -/
theorem tdDelta_def {E : Type*} {d : ℕ} (γRL : ℝ)
    (φ φ' : E → EuclideanSpace ℝ (Fin d)) (e : E) :
    tdDelta γRL φ φ' e = γRL • φ' e - φ e := by
  rw [tdDelta]

/-- TD residual `δ(w, e) = r_e + ⟪Δ_e, w⟫`. -/
@[expose] noncomputable def tdError {E : Type*} {d : ℕ} (r : E → ℝ) (γRL : ℝ)
    (φ φ' : E → EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d)) (e : E) : ℝ :=
  r e + ⟪tdDelta γRL φ φ' e, w⟫_ℝ

/-- Definitional unfolding of `tdError`. -/
theorem tdError_def {E : Type*} {d : ℕ} (r : E → ℝ) (γRL : ℝ)
    (φ φ' : E → EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d)) (e : E) :
    tdError r γRL φ φ' w e = r e + ⟪tdDelta γRL φ φ' e, w⟫_ℝ := by
  rw [tdError]

/-- Centered RL TD expansion operator
`P_e(w, ψ) = (w + α • (δ(w + wStar, e) • φ_e), ψ)`. -/
@[expose] noncomputable def rlExpansion {E : Type*} {d dπ : ℕ} (α : ℝ) (r : E → ℝ) (γRL : ℝ)
    (φ φ' : E → EuclideanSpace ℝ (Fin d)) (wStar : EuclideanSpace ℝ (Fin d)) (e : E)
    (θ : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin dπ))) :
    WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin dπ)) :=
  WithLp.toLp 2 (θ.fst + α • (tdError r γRL φ φ' (θ.fst + wStar) e • φ e), θ.snd)

/-- Definitional unfolding of `rlExpansion`. -/
theorem rlExpansion_def {E : Type*} {d dπ : ℕ} (α : ℝ) (r : E → ℝ) (γRL : ℝ)
    (φ φ' : E → EuclideanSpace ℝ (Fin d)) (wStar : EuclideanSpace ℝ (Fin d)) (e : E)
    (θ : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin dπ))) :
    rlExpansion α r γRL φ φ' wStar e θ =
      WithLp.toLp 2 (θ.fst + α • (tdError r γRL φ φ' (θ.fst + wStar) e • φ e), θ.snd) := by
  rw [rlExpansion]

/-- Pointwise evaluation of `rlExpansion`. -/
@[simp, grind =]
theorem rlExpansion_apply {E : Type*} {d dπ : ℕ} (α : ℝ) (r : E → ℝ) (γRL : ℝ)
    (φ φ' : E → EuclideanSpace ℝ (Fin d)) (wStar : EuclideanSpace ℝ (Fin d)) (e : E)
    (θ : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin dπ))) :
    rlExpansion α r γRL φ φ' wStar e θ =
      WithLp.toLp 2
        (θ.fst + α • ((r e + ⟪γRL • φ' e - φ e, θ.fst + wStar⟫_ℝ) • φ e), θ.snd) := by
  rw [rlExpansion, tdError, tdDelta]

/-- Exact Jacobian operator `B_e = blockOp (1 + α • (φ_e ⊗ Δ_eᵀ)) 0 0 1` of `rlExpansion`. -/
@[expose] noncomputable def rlExpansionJacobian {E : Type*} {d : ℕ} (dπ : ℕ) (α γRL : ℝ)
    (φ φ' : E → EuclideanSpace ℝ (Fin d)) (e : E) :
    WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin dπ)) →L[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin dπ)) :=
  ContinuousLinearMap.blockOp
    (1 + α • InnerProductSpace.rankOne ℝ (φ e) (tdDelta γRL φ φ' e)) 0 0 1

/-- Definitional unfolding of `rlExpansionJacobian`. -/
theorem rlExpansionJacobian_def {E : Type*} {d : ℕ} (dπ : ℕ) (α γRL : ℝ)
    (φ φ' : E → EuclideanSpace ℝ (Fin d)) (e : E) :
    rlExpansionJacobian dπ α γRL φ φ' e =
      ContinuousLinearMap.blockOp
        (1 + α • InnerProductSpace.rankOne ℝ (φ e) (tdDelta γRL φ φ' e)) 0 0 1 := by
  rw [rlExpansionJacobian]

/-- Pointwise evaluation of `rlExpansionJacobian`. -/
@[simp, grind =]
theorem rlExpansionJacobian_apply {E : Type*} {d dπ : ℕ} (α γRL : ℝ)
    (φ φ' : E → EuclideanSpace ℝ (Fin d)) (e : E)
    (x : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin dπ))) :
    rlExpansionJacobian dπ α γRL φ φ' e x =
      WithLp.toLp 2 (x.fst + α • (⟪tdDelta γRL φ φ' e, x.fst⟫_ℝ • φ e), x.snd) := by
  simp [rlExpansionJacobian_def]

/-- Affine decomposition of `rlExpansion`:
`rlExpansion α r γRL φ φ' wStar e θ = rlExpansion α r γRL φ φ' wStar e 0 + B_e θ`. -/
theorem rlExpansion_eq_const_add_jacobian {E : Type*} {d dπ : ℕ} (α : ℝ) (r : E → ℝ) (γRL : ℝ)
    (φ φ' : E → EuclideanSpace ℝ (Fin d)) (wStar : EuclideanSpace ℝ (Fin d)) (e : E)
    (θ : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin dπ))) :
    rlExpansion α r γRL φ φ' wStar e θ =
      rlExpansion α r γRL φ φ' wStar e 0 + rlExpansionJacobian dπ α γRL φ φ' e θ := by
  simp only [rlExpansion_apply, rlExpansionJacobian_apply, ← WithLp.toLp_add]
  congr 1
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_add, tdDelta_def, inner_add_right, add_smul, smul_add, WithLp.zero_fst,
      zero_add]
    abel
  · simp

/-- When the equilibrium TD residual `δ(wStar, e)` vanishes, `0` is fixed by `P_e`. -/
theorem rlExpansion_zero_of_tdError_eq_zero {E : Type*} {d : ℕ} (dπ : ℕ) (α : ℝ) (r : E → ℝ)
    (γRL : ℝ) (φ φ' : E → EuclideanSpace ℝ (Fin d)) (wStar : EuclideanSpace ℝ (Fin d)) {e : E}
    (hδ : tdError r γRL φ φ' wStar e = 0) :
    rlExpansion (dπ := dπ) α r γRL φ φ' wStar e 0 = 0 := by
  refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_
  · rw [tdError_def, tdDelta_def] at hδ
    simp [rlExpansion_apply, hδ]
  · simp

/-- Exact Fréchet derivative of `rlExpansion` at every point `θ₀`. -/
theorem hasFDerivAt_rlExpansion {E : Type*} {d dπ : ℕ} (α : ℝ) (r : E → ℝ) (γRL : ℝ)
    (φ φ' : E → EuclideanSpace ℝ (Fin d)) (wStar : EuclideanSpace ℝ (Fin d)) (e : E)
    (θ₀ : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin dπ))) :
    HasFDerivAt (rlExpansion (dπ := dπ) α r γRL φ φ' wStar e)
      (rlExpansionJacobian dπ α γRL φ φ' e) θ₀ := by
  have heq : rlExpansion (dπ := dπ) α r γRL φ φ' wStar e =
      fun θ ↦ rlExpansion (dπ := dπ) α r γRL φ φ' wStar e 0 +
        rlExpansionJacobian dπ α γRL φ φ' e θ :=
    funext (rlExpansion_eq_const_add_jacobian α r γRL φ φ' wStar e)
  rw [heq]
  exact (rlExpansionJacobian dπ α γRL φ φ' e).hasFDerivAt.const_add _

/-- `fderiv ℝ (P_e) θ₀ = B_e` at every point `θ₀`. -/
@[simp]
theorem fderiv_rlExpansion {E : Type*} {d dπ : ℕ} (α : ℝ) (r : E → ℝ) (γRL : ℝ)
    (φ φ' : E → EuclideanSpace ℝ (Fin d)) (wStar : EuclideanSpace ℝ (Fin d)) (e : E)
    (θ₀ : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin dπ))) :
    fderiv ℝ (rlExpansion (dπ := dπ) α r γRL φ φ' wStar e) θ₀ =
      rlExpansionJacobian dπ α γRL φ φ' e :=
  (hasFDerivAt_rlExpansion α r γRL φ φ' wStar e θ₀).fderiv

/-- `rlExpansion` is `C²` everywhere and has identically zero second Fréchet derivative. -/
theorem rlExpansion_contDiff_and_hessian_zero {E : Type*} {d dπ : ℕ} (α : ℝ) (r : E → ℝ)
    (γRL : ℝ) (φ φ' : E → EuclideanSpace ℝ (Fin d)) (wStar : EuclideanSpace ℝ (Fin d)) (e : E) :
    ContDiff ℝ 2 (rlExpansion (dπ := dπ) α r γRL φ φ' wStar e) ∧
      ∀ z, fderiv ℝ (fderiv ℝ (rlExpansion (dπ := dπ) α r γRL φ φ' wStar e)) z = 0 := by
  have heq : rlExpansion (dπ := dπ) α r γRL φ φ' wStar e =
      fun θ ↦ rlExpansion (dπ := dπ) α r γRL φ φ' wStar e 0 +
        rlExpansionJacobian dπ α γRL φ φ' e θ :=
    funext (rlExpansion_eq_const_add_jacobian α r γRL φ φ' wStar e)
  refine ⟨heq ▸ contDiff_const.add (rlExpansionJacobian dπ α γRL φ φ' e).contDiff, fun z ↦ ?_⟩
  have hconst : fderiv ℝ (rlExpansion (dπ := dπ) α r γRL φ φ' wStar e) =
      fun _ ↦ rlExpansionJacobian dπ α γRL φ φ' e :=
    funext (fderiv_rlExpansion α r γRL φ φ' wStar e)
  simp [hconst]

/-- Uniform Lipschitz bound for `rlExpansion` from a feature-norm bound `‖φ e‖ * ‖Δ_e‖ ≤ K`. -/
theorem rlExpansion_lipschitz {E : Type*} {d dπ : ℕ} (α : ℝ) (r : E → ℝ) (γRL : ℝ)
    (φ φ' : E → EuclideanSpace ℝ (Fin d)) (wStar : EuclideanSpace ℝ (Fin d))
    {K : ℝ} (hK : 0 ≤ K) (hbound : ∀ e, ‖φ e‖ * ‖tdDelta γRL φ φ' e‖ ≤ K)
    (e : E) (θ₁ θ₂ : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin dπ))) :
    ‖rlExpansion (dπ := dπ) α r γRL φ φ' wStar e θ₁ -
        rlExpansion (dπ := dπ) α r γRL φ φ' wStar e θ₂‖ ≤
      (1 + |α| * K) * ‖θ₁ - θ₂‖ := by
  have h1 := rlExpansion_eq_const_add_jacobian (dπ := dπ) α r γRL φ φ' wStar e θ₁
  have h2 := rlExpansion_eq_const_add_jacobian (dπ := dπ) α r γRL φ φ' wStar e θ₂
  have hdiff : rlExpansion (dπ := dπ) α r γRL φ φ' wStar e θ₁ -
      rlExpansion (dπ := dπ) α r γRL φ φ' wStar e θ₂ =
      rlExpansionJacobian dπ α γRL φ φ' e (θ₁ - θ₂) := by
    rw [h1, h2, add_sub_add_left_eq_sub, ← map_sub]
  rw [hdiff]
  set A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    1 + α • InnerProductSpace.rankOne ℝ (φ e) (tdDelta γRL φ φ' e)
  have hA : ‖A‖ ≤ 1 + |α| * K := by
    calc
      ‖A‖ ≤ ‖(1 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ +
          ‖α • InnerProductSpace.rankOne ℝ (φ e) (tdDelta γRL φ φ' e)‖ := norm_add_le _ _
      _ ≤ 1 + |α| * (‖φ e‖ * ‖tdDelta γRL φ φ' e‖) := by
          gcongr
          · exact ContinuousLinearMap.norm_id_le
          · rw [norm_smul, Real.norm_eq_abs, InnerProductSpace.norm_rankOne]
      _ ≤ 1 + |α| * K := by gcongr; exact hbound e
  have hL1 : 1 ≤ 1 + |α| * K := le_add_of_nonneg_right (mul_nonneg (abs_nonneg α) hK)
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), rlExpansionJacobian_def,
    ContinuousLinearMap.blockOp_apply]
  simp only [zero_apply, add_zero, zero_add, one_apply_eq_self, WithLp.prod_norm_sq_eq_of_L2,
    WithLp.toLp_fst, WithLp.toLp_snd, mul_pow]
  have hfst : ‖A (θ₁ - θ₂).fst‖ ^ 2 ≤ (1 + |α| * K) ^ 2 * ‖(θ₁ - θ₂).fst‖ ^ 2 := by
    rw [← mul_pow, sq_le_sq₀ (norm_nonneg _) (by positivity)]
    exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
  have hsnd : ‖(θ₁ - θ₂).snd‖ ^ 2 ≤ (1 + |α| * K) ^ 2 * ‖(θ₁ - θ₂).snd‖ ^ 2 :=
    le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hL1)
  nlinarith

/-- Baseline actor-critic consolidation operator
`Q₀(w, ψ) = ((1 - β') • w, ψ + β • H(w + wStar, ψ + ψStar))`. -/
@[expose] def rlBaselineQ {d dπ : ℕ} (β' β : ℝ)
    (wStar : EuclideanSpace ℝ (Fin d)) (ψStar : EuclideanSpace ℝ (Fin dπ))
    (H : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin dπ) → EuclideanSpace ℝ (Fin dπ))
    (θ : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin dπ))) :
    WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin dπ)) :=
  WithLp.toLp 2 ((1 - β') • θ.fst, θ.snd + β • H (θ.fst + wStar, θ.snd + ψStar))

/-- Definitional unfolding of `rlBaselineQ`. -/
theorem rlBaselineQ_def {d dπ : ℕ} (β' β : ℝ)
    (wStar : EuclideanSpace ℝ (Fin d)) (ψStar : EuclideanSpace ℝ (Fin dπ))
    (H : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin dπ) → EuclideanSpace ℝ (Fin dπ))
    (θ : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin dπ))) :
    rlBaselineQ β' β wStar ψStar H θ =
      WithLp.toLp 2 ((1 - β') • θ.fst, θ.snd + β • H (θ.fst + wStar, θ.snd + ψStar)) := by
  rw [rlBaselineQ]

/-- Pointwise evaluation of `rlBaselineQ`. -/
@[simp, grind =]
theorem rlBaselineQ_apply {d dπ : ℕ} (β' β : ℝ)
    (wStar : EuclideanSpace ℝ (Fin d)) (ψStar : EuclideanSpace ℝ (Fin dπ))
    (H : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin dπ) → EuclideanSpace ℝ (Fin dπ))
    (θ : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin dπ))) :
    rlBaselineQ β' β wStar ψStar H θ =
      WithLp.toLp 2 ((1 - β') • θ.fst, θ.snd + β • H (θ.fst + wStar, θ.snd + ψStar)) := by
  rw [rlBaselineQ]

/-- Fixed-point property `Q₀(0, 0) = (0, 0)` from `H(wStar, ψStar) = 0`. -/
theorem rlBaselineQ_zero {d dπ : ℕ} (β' β : ℝ)
    (wStar : EuclideanSpace ℝ (Fin d)) (ψStar : EuclideanSpace ℝ (Fin dπ))
    (H : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin dπ) → EuclideanSpace ℝ (Fin dπ))
    (hH : H (wStar, ψStar) = 0) :
    rlBaselineQ β' β wStar ψStar H 0 = 0 := by
  refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_ <;> simp [hH]

/-- Exact Fréchet derivative of `rlBaselineQ` at `0`:
`blockOp ((1 - β') • 1) 0 (β • H_w) (1 + β • H_ψ)`. -/
theorem hasFDerivAt_rlBaselineQ_zero {d dπ : ℕ} (β' β : ℝ)
    (wStar : EuclideanSpace ℝ (Fin d)) (ψStar : EuclideanSpace ℝ (Fin dπ))
    (H : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin dπ) → EuclideanSpace ℝ (Fin dπ))
    (hH : DifferentiableAt ℝ H (wStar, ψStar)) :
    HasFDerivAt (rlBaselineQ β' β wStar ψStar H)
      (ContinuousLinearMap.blockOp ((1 - β') • 1) 0
        (β • ((fderiv ℝ H (wStar, ψStar)).comp (ContinuousLinearMap.inl ℝ _ _)))
        (1 + β • ((fderiv ℝ H (wStar, ψStar)).comp (ContinuousLinearMap.inr ℝ _ _)))) 0 := by
  have h_shift := hasFDerivAt_H_shift (H := H) (w₀ := 0) (ψ₀ := 0) (by simpa using hH)
  simp only [zero_add] at h_shift
  have h_fst := ((WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin d))
    (EuclideanSpace ℝ (Fin dπ))).hasFDerivAt (x := 0)).const_smul (1 - β')
  have h_snd := ((WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin d))
    (EuclideanSpace ℝ (Fin dπ))).hasFDerivAt (x := 0)).add (h_shift.const_smul β)
  have h_prod := ((WithLp.inlL 2 ℝ (EuclideanSpace ℝ (Fin d))
    (EuclideanSpace ℝ (Fin dπ))).hasFDerivAt (x := _)).comp 0 h_fst |>.add
    (((WithLp.inrL 2 ℝ (EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin dπ))).hasFDerivAt (x := _)).comp 0 h_snd)
  have hfun : (fun x : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin dπ)) ↦
      WithLp.inlL 2 ℝ _ _ ((1 - β') • x.fst) +
        WithLp.inrL 2 ℝ _ _ (x.snd + β • H (x.fst + wStar, x.snd + ψStar))) =
      rlBaselineQ β' β wStar ψStar H := by
    funext x
    refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_ <;> simp [rlBaselineQ_apply]
  have hderiv : (WithLp.inlL 2 ℝ _ _).comp ((1 - β') • WithLp.fstL 2 ℝ _ _) +
      (WithLp.inrL 2 ℝ _ _).comp (WithLp.sndL 2 ℝ _ _ + β •
        (((fderiv ℝ H (wStar, ψStar)).comp (ContinuousLinearMap.inl ℝ _ _)).comp
            (WithLp.fstL 2 ℝ _ _) +
          ((fderiv ℝ H (wStar, ψStar)).comp (ContinuousLinearMap.inr ℝ _ _)).comp
            (WithLp.sndL 2 ℝ _ _))) =
      ContinuousLinearMap.blockOp
        ((1 - β') • (1 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))) 0
        (β • ((fderiv ℝ H (wStar, ψStar)).comp (ContinuousLinearMap.inl ℝ _ _)))
        (1 + β • ((fderiv ℝ H (wStar, ψStar)).comp (ContinuousLinearMap.inr ℝ _ _))) := by
    ext x
    refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_ <;>
      simp [ContinuousLinearMap.blockOp_apply]; abel
  rw [hderiv] at h_prod
  have h_prod' : HasFDerivAt
      (fun x : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin dπ)) ↦
        WithLp.inlL 2 ℝ _ _ ((1 - β') • x.fst) +
          WithLp.inrL 2 ℝ _ _ (x.snd + β • H (x.fst + wStar, x.snd + ψStar)))
      (ContinuousLinearMap.blockOp ((1 - β') • 1) 0
        (β • ((fderiv ℝ H (wStar, ψStar)).comp (ContinuousLinearMap.inl ℝ _ _)))
        (1 + β • ((fderiv ℝ H (wStar, ψStar)).comp (ContinuousLinearMap.inr ℝ _ _)))) 0 :=
    h_prod
  rw [hfun] at h_prod'
  exact h_prod'

/-- `fderiv ℝ Q₀ 0 = blockOp ((1 - β') • 1) 0 (β • H_w) (1 + β • H_ψ)`. -/
theorem fderiv_rlBaselineQ_zero {d dπ : ℕ} (β' β : ℝ)
    (wStar : EuclideanSpace ℝ (Fin d)) (ψStar : EuclideanSpace ℝ (Fin dπ))
    (H : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin dπ) → EuclideanSpace ℝ (Fin dπ))
    (hH : DifferentiableAt ℝ H (wStar, ψStar)) :
    fderiv ℝ (rlBaselineQ β' β wStar ψStar H) 0 =
      ContinuousLinearMap.blockOp ((1 - β') • 1) 0
        (β • ((fderiv ℝ H (wStar, ψStar)).comp (ContinuousLinearMap.inl ℝ _ _)))
        (1 + β • ((fderiv ℝ H (wStar, ψStar)).comp (ContinuousLinearMap.inr ℝ _ _))) :=
  (hasFDerivAt_rlBaselineQ_zero β' β wStar ψStar H hH).fderiv

/-- Pointwise commutator Jacobian for baseline consolidation `Q₀` and expansion `P_e`:
`[[0, 0], [α * β • (H_w ∘ (φ_e ⊗ Δ_eᵀ)), 0]]`. -/
theorem commutatorJacobian_rlBaselineQ {E : Type*} {d dπ : ℕ}
    (α β' β γRL : ℝ) (r : E → ℝ) (φ φ' : E → EuclideanSpace ℝ (Fin d))
    (wStar : EuclideanSpace ℝ (Fin d)) (ψStar : EuclideanSpace ℝ (Fin dπ))
    (H : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin dπ) → EuclideanSpace ℝ (Fin dπ))
    (hH : DifferentiableAt ℝ H (wStar, ψStar)) (e : E) :
    commutatorJacobian (fderiv ℝ (rlBaselineQ β' β wStar ψStar H) 0)
        (fderiv ℝ (rlExpansion (dπ := dπ) α r γRL φ φ' wStar e) 0) =
      ContinuousLinearMap.blockOp 0 0
        ((α * β) • (((fderiv ℝ H (wStar, ψStar)).comp (ContinuousLinearMap.inl ℝ _ _)).comp
          (InnerProductSpace.rankOne ℝ (φ e) (tdDelta γRL φ φ' e)))) 0 := by
  set Hw := (fderiv ℝ H (wStar, ψStar)).comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d))
    (EuclideanSpace ℝ (Fin dπ)))
  set Hψ := (fderiv ℝ H (wStar, ψStar)).comp (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin d))
    (EuclideanSpace ℝ (Fin dπ)))
  set Re := InnerProductSpace.rankOne ℝ (φ e) (tdDelta γRL φ φ' e)
  rw [commutatorJacobian_def, fderiv_rlBaselineQ_zero β' β wStar ψStar H hH,
    fderiv_rlExpansion α r γRL φ φ' wStar e 0, rlExpansionJacobian_def]
  change ContinuousLinearMap.blockOp ((1 - β') • 1) 0 (β • Hw) (1 + β • Hψ) ∘L
      ContinuousLinearMap.blockOp (1 + α • Re) 0 0 1 -
      ContinuousLinearMap.blockOp (1 + α • Re) 0 0 1 ∘L
      ContinuousLinearMap.blockOp ((1 - β') • 1) 0 (β • Hw) (1 + β • Hψ) =
    ContinuousLinearMap.blockOp 0 0 ((α * β) • (Hw.comp Re)) 0
  rw [ContinuousLinearMap.blockOp_comp_blockOp, ContinuousLinearMap.blockOp_comp_blockOp,
    ← ContinuousLinearMap.blockOp_sub, ContinuousLinearMap.blockOp_eq_iff]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext x
  · simp; ring
  · simp
  · simp [smul_smul]
  · simp

/-- Expected commutator Jacobian `barΣ₀` for baseline consolidation `Q₀`:
`barΣ₀ = [[0, 0], [-(α * β) • (H_w ∘ M), 0]]` under `∫ e, φ_e ⊗ Δ_eᵀ ∂μE = -M`. -/
theorem expectedCommutatorJacobian_rlBaselineQ {E : Type*} [MeasurableSpace E]
    (μE : Measure E) {d dπ : ℕ}
    (α β' β γRL : ℝ) (r : E → ℝ) (φ φ' : E → EuclideanSpace ℝ (Fin d))
    (wStar : EuclideanSpace ℝ (Fin d)) (ψStar : EuclideanSpace ℝ (Fin dπ))
    (H : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin dπ) → EuclideanSpace ℝ (Fin dπ))
    (hH : DifferentiableAt ℝ H (wStar, ψStar))
    (M : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (hR_int : Integrable (fun e ↦ InnerProductSpace.rankOne ℝ (φ e) (tdDelta γRL φ φ' e)) μE)
    (hM_eq : ∫ e, InnerProductSpace.rankOne ℝ (φ e) (tdDelta γRL φ φ' e) ∂μE = -M)
    (h_int : ∀ x, Integrable (fun e ↦ commutatorJacobian
      (fderiv ℝ (rlBaselineQ β' β wStar ψStar H) 0)
      (fderiv ℝ (rlExpansion (dπ := dπ) α r γRL φ φ' wStar e) 0) x) μE)
    (h_bound : ∃ C : ℝ, ∀ x,
      ‖∫ e, commutatorJacobian (fderiv ℝ (rlBaselineQ β' β wStar ψStar H) 0)
        (fderiv ℝ (rlExpansion (dπ := dπ) α r γRL φ φ' wStar e) 0) x ∂μE‖ ≤ C * ‖x‖) :
    expectedCommutatorJacobian (rlBaselineQ β' β wStar ψStar H)
        (rlExpansion α r γRL φ φ' wStar) 0 μE h_int h_bound =
      ContinuousLinearMap.blockOp 0 0
        (-(α * β) • (((fderiv ℝ H (wStar, ψStar)).comp (ContinuousLinearMap.inl ℝ _ _)).comp M))
        0 := by
  set Hw := (fderiv ℝ H (wStar, ψStar)).comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d))
    (EuclideanSpace ℝ (Fin dπ)))
  ext x
  rw [expectedCommutatorJacobian_apply]
  have h1 : (fun e ↦ commutatorJacobian (fderiv ℝ (rlBaselineQ β' β wStar ψStar H) 0)
      (fderiv ℝ (rlExpansion (dπ := dπ) α r γRL φ φ' wStar e) 0) x) =
      fun e ↦ WithLp.inrL 2 ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin dπ))
        ((α * β) • Hw ((InnerProductSpace.rankOne ℝ (φ e) (tdDelta γRL φ φ' e)) x.fst)) := by
    ext e
    rw [commutatorJacobian_rlBaselineQ α β' β γRL r φ φ' wStar ψStar H hH e]
    simp [WithLp.inrL_apply, ContinuousLinearMap.blockOp_apply, Hw, ← WithLp.toLp_smul]
  rw [h1]
  have hint_R : Integrable
      (fun e ↦ (InnerProductSpace.rankOne ℝ (φ e) (tdDelta γRL φ φ' e)) x.fst) μE :=
    (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d)) x.fst).integrable_comp hR_int
  have hint_snd : Integrable
      (fun e ↦ (α * β) • Hw ((InnerProductSpace.rankOne ℝ (φ e) (tdDelta γRL φ φ' e)) x.fst)) μE :=
    (Hw.integrable_comp hint_R).smul (α * β)
  rw [(WithLp.inrL 2 ℝ (EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin dπ))).integral_comp_comm hint_snd,
    integral_smul, Hw.integral_comp_comm hint_R,
    ← ContinuousLinearMap.integral_apply hR_int x.fst, hM_eq]
  refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_
  · simp [ContinuousLinearMap.blockOp_apply]
  · simp [WithLp.inrL_apply, ContinuousLinearMap.blockOp_apply]

/-- Under baseline consolidation `rlBaselineQ`, the expected commutator Jacobian at `0` vanishes on
every pure policy perturbation `(0, x_ψ)`. -/
theorem rlBaseline_commutator_apply_policy {E : Type*} [MeasurableSpace E]
    (μE : Measure E) {d dπ : ℕ}
    (α β' β γRL : ℝ) (r : E → ℝ) (φ φ' : E → EuclideanSpace ℝ (Fin d))
    (wStar : EuclideanSpace ℝ (Fin d)) (ψStar : EuclideanSpace ℝ (Fin dπ))
    (H : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin dπ) → EuclideanSpace ℝ (Fin dπ))
    (hH : DifferentiableAt ℝ H (wStar, ψStar))
    (M : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (hR_int : Integrable (fun e ↦ InnerProductSpace.rankOne ℝ (φ e) (tdDelta γRL φ φ' e)) μE)
    (hM_eq : ∫ e, InnerProductSpace.rankOne ℝ (φ e) (tdDelta γRL φ φ' e) ∂μE = -M)
    (h_int : ∀ x, Integrable (fun e ↦ commutatorJacobian
      (fderiv ℝ (rlBaselineQ β' β wStar ψStar H) 0)
      (fderiv ℝ (rlExpansion (dπ := dπ) α r γRL φ φ' wStar e) 0) x) μE)
    (h_bound : ∃ C : ℝ, ∀ x,
      ‖∫ e, commutatorJacobian (fderiv ℝ (rlBaselineQ β' β wStar ψStar H) 0)
        (fderiv ℝ (rlExpansion (dπ := dπ) α r γRL φ φ' wStar e) 0) x ∂μE‖ ≤ C * ‖x‖)
    (x_ψ : EuclideanSpace ℝ (Fin dπ)) :
    expectedCommutatorJacobian (rlBaselineQ β' β wStar ψStar H)
        (rlExpansion α r γRL φ φ' wStar) 0 μE h_int h_bound (WithLp.toLp 2 (0, x_ψ)) = 0 := by
  rw [expectedCommutatorJacobian_rlBaselineQ μE α β' β γRL r φ φ' wStar ψStar H hH M hR_int hM_eq]
  simp only [ContinuousLinearMap.blockOp_apply, WithLp.toLp_fst, WithLp.toLp_snd, zero_apply,
    add_zero, map_zero]
  rfl

/-- Under baseline consolidation `rlBaselineQ`, the entire policy subspace `{0} × ℝ^{dπ}` is
contained in the kernel of the expected commutator Jacobian at `0`. -/
theorem rlBaseline_policySubspace_le_ker {E : Type*} [MeasurableSpace E]
    (μE : Measure E) {d dπ : ℕ}
    (α β' β γRL : ℝ) (r : E → ℝ) (φ φ' : E → EuclideanSpace ℝ (Fin d))
    (wStar : EuclideanSpace ℝ (Fin d)) (ψStar : EuclideanSpace ℝ (Fin dπ))
    (H : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin dπ) → EuclideanSpace ℝ (Fin dπ))
    (hH : DifferentiableAt ℝ H (wStar, ψStar))
    (M : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (hR_int : Integrable (fun e ↦ InnerProductSpace.rankOne ℝ (φ e) (tdDelta γRL φ φ' e)) μE)
    (hM_eq : ∫ e, InnerProductSpace.rankOne ℝ (φ e) (tdDelta γRL φ φ' e) ∂μE = -M)
    (h_int : ∀ x, Integrable (fun e ↦ commutatorJacobian
      (fderiv ℝ (rlBaselineQ β' β wStar ψStar H) 0)
      (fderiv ℝ (rlExpansion (dπ := dπ) α r γRL φ φ' wStar e) 0) x) μE)
    (h_bound : ∃ C : ℝ, ∀ x,
      ‖∫ e, commutatorJacobian (fderiv ℝ (rlBaselineQ β' β wStar ψStar H) 0)
        (fderiv ℝ (rlExpansion (dπ := dπ) α r γRL φ φ' wStar e) 0) x ∂μE‖ ≤ C * ‖x‖) :
    LinearMap.range
        (WithLp.inrL 2 ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin dπ))).toLinearMap ≤
      LinearMap.ker (expectedCommutatorJacobian (rlBaselineQ β' β wStar ψStar H)
        (rlExpansion α r γRL φ φ' wStar) 0 μE h_int h_bound).toLinearMap := by
  rintro _ ⟨x_ψ, rfl⟩
  rw [LinearMap.mem_ker]
  exact rlBaseline_commutator_apply_policy μE α β' β γRL r φ φ' wStar ψStar H hH M hR_int hM_eq
    h_int h_bound x_ψ

end BaselineActorCritic

end Papers.arxiv_2605_09968
