module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Longjing Li, Guanghua Ji, and Zhen Xu,
   "Mass-Conserving Saddle Dynamics via Generalized Inner Product: Theory, Algorithms, and
   Applications", arXiv:2607.12715v1 (2026-07-14), https://arxiv.org/abs/2607.12715v1.
   Original paper copyright (c) 2026 Longjing Li, Guanghua Ji, and Zhen Xu, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements,
   theorems, and proofs formalized in Lean 4; no endorsement by the original authors is implied.
   See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2607_12715.WeightedOperators

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import TauCeti.Analysis.ODE.ScalarLinear

/-!
# Discrete Gradient Flows, CGiSD, and Trajectory Invariants

Formalization of Section 2, Section 2.1, and Section 2.2 (excluding linear stability and
equilibrium equivalence) of Longjing Li, Guanghua Ji, and Zhen Xu, *Mass-Conserving Saddle Dynamics
via Generalized Inner Product: Theory, Algorithms, and Applications* (`arXiv:2607.12715v1`,
https://arxiv.org/abs/2607.12715v1).

## Main declarations

All declarations live in `namespace Papers.arxiv_2607_12715`:

* Discrete gradient flows: `discreteGradFlowField`, `dpacField`, `dchField`,
  `dpacField_steadyState_equiv`, `wMean_eq_of_discreteGradFlow`,
  `hasDerivAt_comp_discreteGradFlow`, `antitone_comp_discreteGradFlow`.
* Reflections & projections: `hisdReflection`, `hisdVecProj`, `cgisdReflection`, `cgisdVecProj`,
  `cgisdReflection_sq`, `psdReflection`, `psdVecProj`.
* Dynamics vector fields: `hisdUField`, `hisdVField`, `hisdField`, `cgisdUField`, `cgisdVField`,
  `cgisdField`, `psdUField`, `psdVField`, `psdField`, `psdField_eq_cgisdField_massProj`,
  `mgisdUField`, `mgisdField`.
* Rayleigh quotient & multipliers: `rayleighQuotient`, `rayleighLagrangian`,
  `rayleighLagrangianGrad`, `fderiv_rayleighLagrangian_apply_eq_aInner`,
  `lagrangeMultipliers_of_unnormalized_eq`, `lagrangeMultipliers_of_normalized_eq`,
  `cgisdVField_satisfies_orthogonality_deriv`.
* Trajectory invariants: `v_mem_zeroMeanSubspace_of_cgisdV`, `wMean_eq_of_cgisd`,
  `aInner_v_eq_delta_of_cgisd`, `cgisd_trajectory_invariants`, `wMean_sub_eq_exp_of_mgisd`,
  `mgisdField_eq_cgisdField_along_trajectory`.

## Source correspondence

* Section 2, Eqs. (4)--(5), steady-state equivalence, energy dissipation:
  `discreteGradFlowField`, `dpacField`, `dchField`, `dpacField_steadyState_equiv`,
  `wMean_eq_of_discreteGradFlow`, `hasDerivAt_comp_discreteGradFlow`,
  `antitone_comp_discreteGradFlow`.
* Section 2.1, Eq. (7): `hisdReflection`, `hisdVecProj`, `hisdUField`, `hisdVField`,
  `hisdField`.
* Section 2.1, Eqs. (9)--(13): `rayleighQuotient`,
  `rayleighLagrangian`, `rayleighLagrangianGrad`, `fderiv_rayleighLagrangian_apply_eq_aInner`,
  `lagrangeMultipliers_of_unnormalized_eq`, `lagrangeMultipliers_of_normalized_eq`,
  `cgisdVField_satisfies_orthogonality_deriv`.
* Section 2.1, Eq. (14) & Remark 1 (`cas-sc-template.tex:436-437`): `cgisdReflection`,
  `cgisdVecProj`, `cgisdReflection_sq`, `cgisdUField`, `cgisdVField`, `cgisdField`,
  `psdReflection`, `psdVecProj`, `psdUField`, `psdVField`, `psdField`,
  `psdField_eq_cgisdField_massProj`, `v_mem_zeroMeanSubspace_of_cgisdV`, `wMean_eq_of_cgisd`,
  `aInner_v_eq_delta_of_cgisd`, `cgisd_trajectory_invariants`.
* Section 2.2, Eq. (15): `mgisdUField`, `mgisdField`, `wMean_sub_eq_exp_of_mgisd`,
  `mgisdField_eq_cgisdField_along_trajectory`.
-/

public section

noncomputable section

open Filter Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2607_12715

/-! ### 1. Weighted linear functionals and Euclidean calculus bridges -/

section LinearFunctionals

variable {ι : Type*} [Fintype ι]

/-- The weighted mean `wMean w : EuclideanSpace ℝ ι →L[ℝ] ℝ` as a continuous linear form. -/
def wMeanCLM (w : ι → ℝ) : EuclideanSpace ℝ ι →L[ℝ] ℝ :=
  ({ toFun := fun u ↦ wMean w u
     map_add' := fun u v ↦ by rw [wMean_def, wMean_def, wMean_def, wInner_add_left]
     map_smul' := fun c u ↦ by
       rw [wMean_def, wMean_def, wInner_smul_left, RingHom.id_apply, smul_eq_mul] } :
    EuclideanSpace ℝ ι →ₗ[ℝ] ℝ).toContinuousLinearMap

@[simp, grind =]
theorem wMeanCLM_apply (w : ι → ℝ) (u : EuclideanSpace ℝ ι) : wMeanCLM w u = wMean w u := by rfl

private def wInnerBilin (w : ι → ℝ) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ :=
  ({ toFun := fun u ↦
       ({ toFun := fun v ↦ wInner w u v
          map_add' := fun v₁ v₂ ↦ wInner_add_right w u v₁ v₂
          map_smul' := fun c v ↦ by
            rw [wInner_smul_right, RingHom.id_apply, smul_eq_mul] } :
         EuclideanSpace ℝ ι →ₗ[ℝ] ℝ).toContinuousLinearMap
     map_add' := fun u₁ u₂ ↦ by ext1 v; exact wInner_add_left w u₁ u₂ v
     map_smul' := fun c u ↦ by ext1 v; exact wInner_smul_left w c u v } :
    EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ).toContinuousLinearMap

section AInnerHelpers

variable {w : ι → ℝ} {A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι}
  (hw_pos : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1) (hA : IsMassConservingOperator w A)

private def aInnerBilin : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ :=
  ({ toFun := fun u ↦
       ({ toFun := fun v ↦ aInner w A hw_pos hw_sum hA u v
          map_add' := fun v₁ v₂ ↦ aInner_add_right w A hw_pos hw_sum hA u v₁ v₂
          map_smul' := fun c v ↦ by
            rw [aInner_smul_right, RingHom.id_apply, smul_eq_mul] } :
         EuclideanSpace ℝ ι →ₗ[ℝ] ℝ).toContinuousLinearMap
     map_add' := fun u₁ u₂ ↦ by ext1 v; exact aInner_add_left w A hw_pos hw_sum hA u₁ u₂ v
     map_smul' := fun c u ↦ by ext1 v; exact aInner_smul_left w A hw_pos hw_sum hA c u v } :
    EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ).toContinuousLinearMap

private theorem aInner_neg_left (u v : EuclideanSpace ℝ ι) :
    aInner w A hw_pos hw_sum hA (-u) v = -aInner w A hw_pos hw_sum hA u v := by
  simpa using aInner_smul_left w A hw_pos hw_sum hA (-1) u v

private theorem aInner_neg_right (u v : EuclideanSpace ℝ ι) :
    aInner w A hw_pos hw_sum hA u (-v) = -aInner w A hw_pos hw_sum hA u v := by
  simpa using aInner_smul_right w A hw_pos hw_sum hA (-1) u v

private theorem aInner_sum_left {κ : Type*} (s : Finset κ) (f : κ → EuclideanSpace ℝ ι)
    (v : EuclideanSpace ℝ ι) :
    aInner w A hw_pos hw_sum hA (∑ j ∈ s, f j) v =
      ∑ j ∈ s, aInner w A hw_pos hw_sum hA (f j) v := by
  have h := congrArg (fun L : EuclideanSpace ℝ ι →L[ℝ] ℝ ↦ L v)
    (map_sum (aInnerBilin hw_pos hw_sum hA) f s)
  rw [sum_apply] at h; exact h

private theorem aInner_sum_right {κ : Type*} (u : EuclideanSpace ℝ ι) (s : Finset κ)
    (f : κ → EuclideanSpace ℝ ι) :
    aInner w A hw_pos hw_sum hA u (∑ j ∈ s, f j) =
      ∑ j ∈ s, aInner w A hw_pos hw_sum hA u (f j) :=
  map_sum (aInnerBilin hw_pos hw_sum hA u) f s

private theorem hasDerivWithinAt_aInner {J : Set ℝ} {t : ℝ}
    {f g : ℝ → EuclideanSpace ℝ ι} {f' g' : EuclideanSpace ℝ ι}
    (hf : HasDerivWithinAt f f' J t) (hg : HasDerivWithinAt g g' J t) :
    HasDerivWithinAt (fun s ↦ aInner w A hw_pos hw_sum hA (f s) (g s))
      (aInner w A hw_pos hw_sum hA f' (g t) + aInner w A hw_pos hw_sum hA (f t) g') J t :=
  ((aInnerBilin hw_pos hw_sum hA).hasFDerivAt.comp_hasDerivWithinAt t hf).clm_apply hg

private theorem continuousOn_aInner_aHessian [DecidableEq ι]
    {F : EuclideanSpace ℝ ι → ℝ} {J : Set ℝ} {u x y : ℝ → EuclideanSpace ℝ ι}
    (hu : ContinuousOn u J) (hx : ContinuousOn x J) (hy : ContinuousOn y J)
    (hF : ∀ t ∈ J, ContDiffAt ℝ 2 F (u t)) :
    ContinuousOn (fun t ↦
      aInner w A hw_pos hw_sum hA (x t) (aHessian w A F (u t) (massProj w (y t)))) J := by
  have hwH : ContinuousOn (fun t ↦ wHessian w F (u t) (massProj w (y t))) J := by
    intro t ht
    have hcont : ContinuousAt (fun z ↦ fderiv ℝ (fderiv ℝ F) z) (u t) :=
      (((hF t ht).fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0)
        (by norm_num)).continuousAt
    have happ := (hcont.comp_continuousWithinAt (hu t ht)).clm_apply
      ((massProj w).continuous.continuousAt.comp_continuousWithinAt (hy t ht))
    have hcoord : ∀ i : ι, ContinuousWithinAt (fun s ↦
        fderiv ℝ (fderiv ℝ F) (u s) (massProj w (y s)) (EuclideanSpace.single i 1) / w i) J t :=
      fun i ↦ (happ.clm_apply continuousWithinAt_const).div_const (w i)
    exact ((PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).continuousAt.comp_continuousWithinAt
      (continuousWithinAt_pi.mpr hcoord)).congr
      (fun s _ ↦ wHessian_def w F (u s) (massProj w (y s)))
      (wHessian_def w F (u t) (massProj w (y t)))
  have haH : ContinuousOn (fun t ↦ aHessian w A F (u t) (massProj w (y t))) J :=
    (A.continuous.comp_continuousOn hwH).congr fun t _ ↦
      aHessian_apply w A F (u t) (massProj w (y t))
  exact (((aInnerBilin hw_pos hw_sum hA).continuous.comp_continuousOn hx).clm_apply haH).congr
    fun t _ ↦ rfl

end AInnerHelpers

/-- With unit weights `fun _ ↦ 1`, `wInner` coincides with the standard inner product. -/
theorem wInner_ones_eq_inner (u v : EuclideanSpace ℝ ι) :
    wInner (fun _ ↦ (1 : ℝ)) u v = ⟪u, v⟫_ℝ := by
  simp [wInner_def, PiLp.inner_apply, mul_comm]

/-- With unit weights `fun _ ↦ 1`, `wGrad` coincides with Mathlib's `gradient`. -/
theorem wGrad_ones_eq_gradient [DecidableEq ι] (F : EuclideanSpace ℝ ι → ℝ)
    (u : EuclideanSpace ℝ ι) : wGrad (fun _ ↦ (1 : ℝ)) F u = gradient F u := by
  apply ext_inner_right ℝ; intro ψ
  rw [inner_gradient_left, ← wInner_wGrad_eq_fderiv (w := fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one),
    wInner_ones_eq_inner]

/-- With unit weights `fun _ ↦ 1`, `wHessian` represents the second Fréchet derivative under
the standard Euclidean inner product. -/
theorem inner_wHessian_ones_eq_sndFDeriv [DecidableEq ι] (F : EuclideanSpace ℝ ι → ℝ)
    (u ψ₁ ψ₂ : EuclideanSpace ℝ ι) :
    ⟪wHessian (fun _ ↦ (1 : ℝ)) F u ψ₁, ψ₂⟫_ℝ = fderiv ℝ (fderiv ℝ F) u ψ₁ ψ₂ := by
  rw [← wInner_ones_eq_inner, wInner_wHessian_eq_sndFDeriv (fun _ ↦ zero_lt_one)]

end LinearFunctionals

/-! ### 2. Discrete gradient flows (`D-PAC` and `D-CH`) -/

section DiscreteGradientFlows

variable {ι : Type*} [DecidableEq ι]

/-- The general discrete gradient flow vector field `-M • ∇_A F(u)` with mobility `M` and
admissible operator `A`. -/
def discreteGradFlowField (w : ι → ℝ) (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    (M : ℝ) (F : EuclideanSpace ℝ ι → ℝ) (u : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  (-M) • aGrad w A F u

theorem discreteGradFlowField_def (w : ι → ℝ) (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    (M : ℝ) (F : EuclideanSpace ℝ ι → ℝ) (u : EuclideanSpace ℝ ι) :
    discreteGradFlowField w A M F u = (-M) • aGrad w A F u := by rfl

@[simp, grind =]
theorem discreteGradFlowField_apply (w : ι → ℝ) (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    (M : ℝ) (F : EuclideanSpace ℝ ι → ℝ) (u : EuclideanSpace ℝ ι) :
    discreteGradFlowField w A M F u = (-M) • A (wGrad w F u) := by
  rw [discreteGradFlowField_def, aGrad_apply]

/-- The discrete conservative Allen--Cahn vector field `-M₁ • P_h (∇ F(u))`. -/
def dpacField [Fintype ι] (w : ι → ℝ) (M₁ : ℝ) (F : EuclideanSpace ℝ ι → ℝ)
    (u : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  discreteGradFlowField w (massProj w) M₁ F u

theorem dpacField_def [Fintype ι] (w : ι → ℝ) (M₁ : ℝ) (F : EuclideanSpace ℝ ι → ℝ)
    (u : EuclideanSpace ℝ ι) :
    dpacField w M₁ F u = discreteGradFlowField w (massProj w) M₁ F u := by rfl

@[simp, grind =]
theorem dpacField_apply [Fintype ι] (w : ι → ℝ) (M₁ : ℝ) (F : EuclideanSpace ℝ ι → ℝ)
    (u : EuclideanSpace ℝ ι) : dpacField w M₁ F u = (-M₁) • massProj w (wGrad w F u) := by
  rw [dpacField_def, discreteGradFlowField_apply]

/-- The discrete Cahn--Hilliard vector field parametrized by the positive semidefinite negated
discrete Laplacian `negLap = -Δ_h`, equal to `(-M₂) • negLap (∇ F(u))`. -/
def dchField (w : ι → ℝ) (negLap : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) (M₂ : ℝ)
    (F : EuclideanSpace ℝ ι → ℝ) (u : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  discreteGradFlowField w negLap M₂ F u

theorem dchField_def (w : ι → ℝ) (negLap : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) (M₂ : ℝ)
    (F : EuclideanSpace ℝ ι → ℝ) (u : EuclideanSpace ℝ ι) :
    dchField w negLap M₂ F u = discreteGradFlowField w negLap M₂ F u := by rfl

@[simp, grind =]
theorem dchField_apply (w : ι → ℝ) (negLap : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    (M₂ : ℝ) (F : EuclideanSpace ℝ ι → ℝ) (u : EuclideanSpace ℝ ι) :
    dchField w negLap M₂ F u = (-M₂) • negLap (wGrad w F u) := by
  rw [dchField_def, discreteGradFlowField_apply]

/-- When `negLap` represents `-lap` (`∀ x, negLap x = -lap x`), `dchField` equals
`M₂ • lap (∇ F(u))`. -/
theorem dchField_neg_laplacian (w : ι → ℝ)
    (negLap lap : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    (hlap : ∀ x, negLap x = -lap x) (M₂ : ℝ) (F : EuclideanSpace ℝ ι → ℝ)
    (u : EuclideanSpace ℝ ι) : dchField w negLap M₂ F u = M₂ • lap (wGrad w F u) := by
  rw [dchField_apply, hlap, smul_neg, neg_smul, neg_neg]

section DiscreteGradFlowProperties

variable [Fintype ι]

/-- For nonzero mobility `M` and admissible `A`, steady states of `discreteGradFlowField` are
precisely points where `wGrad w F u` is a constant multiple of `onesVec`. -/
theorem discreteGradFlowField_eq_zero_iff_wGrad_eq_const {w : ι → ℝ}
    {A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι} (hA : IsMassConservingOperator w A)
    {M : ℝ} (hM : M ≠ 0) (F : EuclideanSpace ℝ ι → ℝ) (u : EuclideanSpace ℝ ι) :
    discreteGradFlowField w A M F u = 0 ↔ ∃ c : ℝ, wGrad w F u = c • onesVec := by
  rw [discreteGradFlowField_def, smul_eq_zero, or_iff_right (neg_ne_zero.mpr hM),
    aGrad_eq_zero_iff_wGrad_eq_const hA]

/-- For `∑ i, w i = 1` and nonzero mobility `M₁`, steady states of `dpacField` are precisely points
where `wGrad w F u` is a constant multiple of `onesVec`. -/
theorem dpacField_eq_zero_iff_wGrad_eq_const {w : ι → ℝ} (hw_sum : ∑ i, w i = 1)
    {M₁ : ℝ} (hM₁ : M₁ ≠ 0) (F : EuclideanSpace ℝ ι → ℝ) (u : EuclideanSpace ℝ ι) :
    dpacField w M₁ F u = 0 ↔ ∃ c : ℝ, wGrad w F u = c • onesVec := by
  rw [dpacField_apply, smul_eq_zero, or_iff_right (neg_ne_zero.mpr hM₁),
    massProj_apply_eq_zero_iff hw_sum]

/-- Steady-state equivalence between the discrete conservative Allen--Cahn flow and the discrete
Cahn--Hilliard flow for positive mobilities `M₁, M₂` and an admissible operator `negLap`. -/
theorem dpacField_steadyState_equiv {w : ι → ℝ} (hw_sum : ∑ i, w i = 1)
    {negLap : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι}
    (hA : IsMassConservingOperator w negLap) {M₁ M₂ : ℝ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (F : EuclideanSpace ℝ ι → ℝ) (u : EuclideanSpace ℝ ι) :
    (dpacField w M₁ F u = 0 ↔ ∃ c : ℝ, wGrad w F u = c • onesVec) ∧
      ((∃ c : ℝ, wGrad w F u = c • onesVec) ↔ dchField w negLap M₂ F u = 0) :=
  ⟨dpacField_eq_zero_iff_wGrad_eq_const hw_sum hM₁.ne' F u,
   (discreteGradFlowField_eq_zero_iff_wGrad_eq_const hA hM₂.ne' F u).symm⟩

/-- Any admissible discrete gradient flow field has zero weighted mean. -/
theorem wMean_discreteGradFlowField {w : ι → ℝ}
    {A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι} (hA : IsMassConservingOperator w A)
    (M : ℝ) (F : EuclideanSpace ℝ ι → ℝ) (u : EuclideanSpace ℝ ι) :
    wMean w (discreteGradFlowField w A M F u) = 0 := by
  rw [discreteGradFlowField_def, ← wMeanCLM_apply, map_smul, smul_eq_mul, wMeanCLM_apply,
    (mem_zeroMeanSubspace_iff_wMean w _).mp (aGrad_mem_zeroMeanSubspace hA F u), mul_zero]

/-- **Mass conservation for discrete gradient flows.** Along any solution on an order-connected
interval `J`, the weighted mean `wMean w (u t)` is constant. -/
theorem wMean_eq_of_discreteGradFlow {w : ι → ℝ}
    {A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι} (hA : IsMassConservingOperator w A)
    {M : ℝ} {F : EuclideanSpace ℝ ι → ℝ} {u : ℝ → EuclideanSpace ℝ ι} {J : Set ℝ}
    (hJc : J.OrdConnected)
    (hu : ∀ t ∈ J, HasDerivWithinAt u (discreteGradFlowField w A M F (u t)) J t)
    {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) : wMean w (u t) = wMean w (u s) := by
  have hd : ∀ τ ∈ J, HasDerivWithinAt (fun r ↦ wMean w (u r)) 0 J τ := fun τ hτ ↦ by
    have h := (wMeanCLM w).hasFDerivAt.comp_hasDerivWithinAt τ (hu τ hτ)
    simpa only [Function.comp_def, wMeanCLM_apply, wMean_discreteGradFlowField hA M F (u τ)] using h
  have h := (convex_iff_ordConnected.mpr hJc).norm_image_sub_le_of_norm_hasDerivWithin_le
    (C := 0) hd (fun _ _ ↦ by simp) hs ht
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at h; exact h

/-- **Energy dissipation derivative formula.** Along a solution of `discreteGradFlowField`, the
time derivative of `F ∘ u` is `-M * wInner w (wGrad w F (u t)) (A (wGrad w F (u t)))`. -/
theorem hasDerivWithinAt_comp_discreteGradFlow {w : ι → ℝ} (hw_pos : ∀ i, 0 < w i)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    {M : ℝ} {F : EuclideanSpace ℝ ι → ℝ} {u : ℝ → EuclideanSpace ℝ ι} {J : Set ℝ} {t : ℝ}
    (hu : HasDerivWithinAt u (discreteGradFlowField w A M F (u t)) J t)
    (hF : DifferentiableAt ℝ F (u t)) :
    HasDerivWithinAt (F ∘ u) (-M * wInner w (wGrad w F (u t)) (A (wGrad w F (u t)))) J t := by
  have hcomp := hF.hasFDerivAt.comp_hasDerivWithinAt t hu
  rw [discreteGradFlowField_apply, map_smul, smul_eq_mul,
    ← wInner_wGrad_eq_fderiv hw_pos F (u t)] at hcomp
  exact hcomp

/-- Global `HasDerivAt` version of the energy dissipation derivative formula for
`discreteGradFlowField`. -/
theorem hasDerivAt_comp_discreteGradFlow {w : ι → ℝ} (hw_pos : ∀ i, 0 < w i)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    {M : ℝ} {F : EuclideanSpace ℝ ι → ℝ} {u : ℝ → EuclideanSpace ℝ ι} {t : ℝ}
    (hu : HasDerivAt u (discreteGradFlowField w A M F (u t)) t)
    (hF : DifferentiableAt ℝ F (u t)) :
    HasDerivAt (F ∘ u) (-M * wInner w (wGrad w F (u t)) (A (wGrad w F (u t)))) t := by
  rw [← hasDerivWithinAt_univ]
  exact hasDerivWithinAt_comp_discreteGradFlow hw_pos A hu.hasDerivWithinAt hF

/-- Pointwise nonpositivity of `-M * ⟨∇ F(u), A ∇ F(u)⟩_w` for `0 ≤ M`. -/
theorem energy_deriv_nonpos_discreteGradFlow {w : ι → ℝ}
    {A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι} (hA : IsMassConservingOperator w A)
    {M : ℝ} (hM : 0 ≤ M) (F : EuclideanSpace ℝ ι → ℝ) (u : EuclideanSpace ℝ ι) :
    -M * wInner w (wGrad w F u) (A (wGrad w F u)) ≤ 0 := by
  have hpsd := hA.posSemidef (wGrad w F u); nlinarith

/-- **Energy dissipation along intervals.** For `0 ≤ M`, `F ∘ u` is antitone on any order-connected
interval `J` along any differentiable solution of `discreteGradFlowField`. -/
theorem antitoneOn_comp_discreteGradFlow {w : ι → ℝ} (hw_pos : ∀ i, 0 < w i)
    {A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι} (hA : IsMassConservingOperator w A)
    {M : ℝ} (hM : 0 ≤ M) {F : EuclideanSpace ℝ ι → ℝ} {u : ℝ → EuclideanSpace ℝ ι} {J : Set ℝ}
    (hJc : J.OrdConnected)
    (hu : ∀ t ∈ J, HasDerivWithinAt u (discreteGradFlowField w A M F (u t)) J t)
    (hF : ∀ t ∈ J, DifferentiableAt ℝ F (u t)) : AntitoneOn (F ∘ u) J :=
  antitoneOn_of_hasDerivWithinAt_nonpos (convex_iff_ordConnected.mpr hJc)
    (f' := fun t ↦ -M * wInner w (wGrad w F (u t)) (A (wGrad w F (u t))))
    (fun t ht ↦
      (hasDerivWithinAt_comp_discreteGradFlow hw_pos A (hu t ht) (hF t ht)).continuousWithinAt)
    (fun t ht ↦ (hasDerivWithinAt_comp_discreteGradFlow hw_pos A
      (hu t (interior_subset ht)) (hF t (interior_subset ht))).mono interior_subset)
    (fun t _ ↦ energy_deriv_nonpos_discreteGradFlow hA hM F (u t))

/-- **Global energy dissipation.** For `0 ≤ M`, `F ∘ u` is antitone on `ℝ` along any global
solution of `discreteGradFlowField`. -/
theorem antitone_comp_discreteGradFlow {w : ι → ℝ} (hw_pos : ∀ i, 0 < w i)
    {A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι} (hA : IsMassConservingOperator w A)
    {M : ℝ} (hM : 0 ≤ M) {F : EuclideanSpace ℝ ι → ℝ} {u : ℝ → EuclideanSpace ℝ ι}
    (hu : ∀ t : ℝ, HasDerivAt u (discreteGradFlowField w A M F (u t)) t)
    (hF : ∀ t : ℝ, DifferentiableAt ℝ F (u t)) : Antitone (F ∘ u) :=
  antitone_of_hasDerivAt_nonpos
    (fun t ↦ hasDerivAt_comp_discreteGradFlow hw_pos A (hu t) (hF t))
    (fun t ↦ energy_deriv_nonpos_discreteGradFlow hA hM F (u t))

end DiscreteGradFlowProperties

end DiscreteGradientFlows

/-! ### 3. Reflection and projection operators for HiSD, CGiSD, and PSD -/

section ReflectionOperators

variable {ι : Type*} [Fintype ι]

/-- The unconstrained Householder reflection `I - 2 ∑ i, v_i v_i^⊤` for HiSD. -/
def hisdReflection {k : ℕ} (v : Fin k → EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  ({ toFun := fun x ↦ x - (2 : ℝ) • ∑ i, ⟪v i, x⟫_ℝ • v i
     map_add' := fun x y ↦ by
       simp only [inner_add_right, add_smul, Finset.sum_add_distrib, smul_add]; abel
     map_smul' := fun c x ↦ by
       simp only [real_inner_smul_right, RingHom.id_apply]
       simp_rw [mul_smul, ← Finset.smul_sum, smul_comm (2 : ℝ) c, ← smul_sub] } :
    EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι).toContinuousLinearMap

@[simp, grind =]
theorem hisdReflection_apply {k : ℕ} (v : Fin k → EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι) :
    hisdReflection v x = x - (2 : ℝ) • ∑ i, ⟪v i, x⟫_ℝ • v i := by rfl

/-- When `v` is orthonormal under the standard inner product, `hisdReflection v` is an
involution. -/
theorem hisdReflection_sq {k : ℕ} {v : Fin k → EuclideanSpace ℝ ι}
    (hv : ∀ i j, ⟪v i, v j⟫_ℝ = if i = j then 1 else 0) :
    (hisdReflection v).comp (hisdReflection v) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι) := by
  ext1 x
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hisdReflection_apply,
    hisdReflection_apply]
  have hinner : ∀ i : Fin k,
      ⟪v i, x - (2 : ℝ) • ∑ j, ⟪v j, x⟫_ℝ • v j⟫_ℝ = -⟪v i, x⟫_ℝ := fun i ↦ by
    rw [inner_sub_right, real_inner_smul_right, inner_sum]
    have hsum : ∑ j, ⟪v i, ⟪v j, x⟫_ℝ • v j⟫_ℝ = ⟪v i, x⟫_ℝ := by
      simp_rw [real_inner_smul_right, hv i, mul_ite, mul_one, mul_zero]; simp
    rw [hsum]; ring
  simp_rw [hinner, neg_smul, Finset.sum_neg_distrib, smul_neg, sub_neg_eq_add, sub_add_cancel]

/-- The sequential directional projection `I - v_i v_i^⊤ - 2 ∑_{j < i} v_j v_j^⊤` for HiSD. -/
def hisdVecProj {k : ℕ} (v : Fin k → EuclideanSpace ℝ ι) (i : Fin k) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  ({ toFun := fun x ↦ x - ⟪v i, x⟫_ℝ • v i - (2 : ℝ) • ∑ j ∈ Finset.Iio i, ⟪v j, x⟫_ℝ • v j
     map_add' := fun x y ↦ by
       simp only [inner_add_right, add_smul, Finset.sum_add_distrib, smul_add]; abel
     map_smul' := fun c x ↦ by
       simp only [real_inner_smul_right, RingHom.id_apply]
       simp_rw [mul_smul, ← Finset.smul_sum, smul_comm (2 : ℝ) c, ← smul_sub] } :
    EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι).toContinuousLinearMap

@[simp, grind =]
theorem hisdVecProj_apply {k : ℕ} (v : Fin k → EuclideanSpace ℝ ι) (i : Fin k)
    (x : EuclideanSpace ℝ ι) : hisdVecProj v i x =
      x - ⟪v i, x⟫_ℝ • v i - (2 : ℝ) • ∑ j ∈ Finset.Iio i, ⟪v j, x⟫_ℝ • v j := by rfl

/-- The reflection operator `I - 2 ∑ i, v_i v_i^{w,⊤}` for projection saddle dynamics (PSD). -/
def psdReflection (w : ι → ℝ) {k : ℕ} (v : Fin k → EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  ({ toFun := fun x ↦ x - (2 : ℝ) • ∑ i, wInner w (v i) x • v i
     map_add' := fun x y ↦ by
       simp only [wInner_add_right, add_smul, Finset.sum_add_distrib, smul_add]; abel
     map_smul' := fun c x ↦ by
       simp only [wInner_smul_right, RingHom.id_apply]
       simp_rw [mul_smul, ← Finset.smul_sum, smul_comm (2 : ℝ) c, ← smul_sub] } :
    EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι).toContinuousLinearMap

@[simp, grind =]
theorem psdReflection_apply (w : ι → ℝ) {k : ℕ} (v : Fin k → EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ ι) : psdReflection w v x = x - (2 : ℝ) • ∑ i, wInner w (v i) x • v i := by
  rfl

/-- The sequential directional projection `I - v_i v_i^{w,⊤} - 2 ∑_{j < i} v_j v_j^{w,⊤}` for
PSD. -/
def psdVecProj (w : ι → ℝ) {k : ℕ} (v : Fin k → EuclideanSpace ℝ ι) (i : Fin k) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  ({ toFun := fun x ↦
       x - wInner w (v i) x • v i - (2 : ℝ) • ∑ j ∈ Finset.Iio i, wInner w (v j) x • v j
     map_add' := fun x y ↦ by
       simp only [wInner_add_right, add_smul, Finset.sum_add_distrib, smul_add]; abel
     map_smul' := fun c x ↦ by
       simp only [wInner_smul_right, RingHom.id_apply]
       simp_rw [mul_smul, ← Finset.smul_sum, smul_comm (2 : ℝ) c, ← smul_sub] } :
    EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι).toContinuousLinearMap

@[simp, grind =]
theorem psdVecProj_apply (w : ι → ℝ) {k : ℕ} (v : Fin k → EuclideanSpace ℝ ι) (i : Fin k)
    (x : EuclideanSpace ℝ ι) : psdVecProj w v i x =
      x - wInner w (v i) x • v i - (2 : ℝ) • ∑ j ∈ Finset.Iio i, wInner w (v j) x • v j := by rfl

section CGiSDOperators

variable (w : ι → ℝ) (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
  (hw_pos : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1) (hA : IsMassConservingOperator w A)

/-- The `A`-metric reflection operator `I - 2 ∑ i, v_i v_i^{w,⊤} A₀⁻¹` for CGiSD, acting via
`x ↦ x - 2 • ∑ i, aInner w A hw_pos hw_sum hA (v i) x • v i`. -/
def cgisdReflection {k : ℕ} (v : Fin k → EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  ({ toFun := fun x ↦ x - (2 : ℝ) • ∑ i, aInner w A hw_pos hw_sum hA (v i) x • v i
     map_add' := fun x y ↦ by
       simp only [aInner_add_right, add_smul, Finset.sum_add_distrib, smul_add]; abel
     map_smul' := fun c x ↦ by
       simp only [aInner_smul_right, RingHom.id_apply]
       simp_rw [mul_smul, ← Finset.smul_sum, smul_comm (2 : ℝ) c, ← smul_sub] } :
    EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι).toContinuousLinearMap

@[simp, grind =]
theorem cgisdReflection_apply {k : ℕ} (v : Fin k → EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι) :
    cgisdReflection w A hw_pos hw_sum hA v x =
      x - (2 : ℝ) • ∑ i, aInner w A hw_pos hw_sum hA (v i) x • v i := by rfl

/-- The sequential `A`-metric directional projection
`I - v_i v_i^{w,⊤} A₀⁻¹ - 2 ∑_{j < i} v_j v_j^{w,⊤} A₀⁻¹` for CGiSD. -/
def cgisdVecProj {k : ℕ} (v : Fin k → EuclideanSpace ℝ ι) (i : Fin k) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  ({ toFun := fun x ↦
       x - aInner w A hw_pos hw_sum hA (v i) x • v i -
         (2 : ℝ) • ∑ j ∈ Finset.Iio i, aInner w A hw_pos hw_sum hA (v j) x • v j
     map_add' := fun x y ↦ by
       simp only [aInner_add_right, add_smul, Finset.sum_add_distrib, smul_add]; abel
     map_smul' := fun c x ↦ by
       simp only [aInner_smul_right, RingHom.id_apply]
       simp_rw [mul_smul, ← Finset.smul_sum, smul_comm (2 : ℝ) c, ← smul_sub] } :
    EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι).toContinuousLinearMap

@[simp, grind =]
theorem cgisdVecProj_apply {k : ℕ} (v : Fin k → EuclideanSpace ℝ ι) (i : Fin k)
    (x : EuclideanSpace ℝ ι) : cgisdVecProj w A hw_pos hw_sum hA v i x =
      x - aInner w A hw_pos hw_sum hA (v i) x • v i -
        (2 : ℝ) • ∑ j ∈ Finset.Iio i, aInner w A hw_pos hw_sum hA (v j) x • v j := by rfl

end CGiSDOperators

/-- `cgisdReflection` preserves `zeroMeanSubspace w` whenever every `v i` lies in
`zeroMeanSubspace w`. -/
theorem cgisdReflection_mem_zeroMeanSubspace {w : ι → ℝ}
    {A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι}
    (hw_pos : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1) (hA : IsMassConservingOperator w A)
    {k : ℕ} {v : Fin k → EuclideanSpace ℝ ι} (hv : ∀ i, v i ∈ zeroMeanSubspace w)
    {x : EuclideanSpace ℝ ι} (hx : x ∈ zeroMeanSubspace w) :
    cgisdReflection w A hw_pos hw_sum hA v x ∈ zeroMeanSubspace w := by
  rw [cgisdReflection_apply w A hw_pos hw_sum hA]
  exact Submodule.sub_mem _ hx (Submodule.smul_mem _ _
    (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hv i)))

/-- **Involution property of `cgisdReflection`.** When `v` is `aInner`-orthonormal,
`(cgisdReflection ... v).comp (cgisdReflection ... v) = id`. -/
theorem cgisdReflection_sq {w : ι → ℝ} {A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι}
    (hw_pos : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1) (hA : IsMassConservingOperator w A)
    {k : ℕ} {v : Fin k → EuclideanSpace ℝ ι}
    (hv : ∀ i j, aInner w A hw_pos hw_sum hA (v i) (v j) = if i = j then 1 else 0) :
    (cgisdReflection w A hw_pos hw_sum hA v).comp
      (cgisdReflection w A hw_pos hw_sum hA v) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι) := by
  ext1 x
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, cgisdReflection_apply,
    cgisdReflection_apply]
  have hinner : ∀ i : Fin k, aInner w A hw_pos hw_sum hA (v i)
      (x - (2 : ℝ) • ∑ j, aInner w A hw_pos hw_sum hA (v j) x • v j) =
      -aInner w A hw_pos hw_sum hA (v i) x := fun i ↦ by
    rw [aInner_sub_right, aInner_smul_right, aInner_sum_right hw_pos hw_sum hA]
    have hsum : ∑ j, aInner w A hw_pos hw_sum hA (v i)
        (aInner w A hw_pos hw_sum hA (v j) x • v j) = aInner w A hw_pos hw_sum hA (v i) x := by
      simp_rw [aInner_smul_right, hv i, mul_ite, mul_one, mul_zero]; simp
    rw [hsum]; ring
  simp_rw [hinner, neg_smul, Finset.sum_neg_distrib, smul_neg, sub_neg_eq_add, sub_add_cancel]

private theorem aInner_cgisdVecProj_lt {w : ι → ℝ}
    {A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι}
    (hw_pos : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1) (hA : IsMassConservingOperator w A)
    {k : ℕ} {v : Fin k → EuclideanSpace ℝ ι} {i j : Fin k} (hj : j < i)
    (horth : ∀ r < i, aInner w A hw_pos hw_sum hA (v r) (v j) = if r = j then 1 else 0)
    (z : EuclideanSpace ℝ ι) :
    aInner w A hw_pos hw_sum hA (cgisdVecProj w A hw_pos hw_sum hA v i z) (v j) =
      -aInner w A hw_pos hw_sum hA z (v j) -
        aInner w A hw_pos hw_sum hA (v i) z * aInner w A hw_pos hw_sum hA (v i) (v j) := by
  rw [cgisdVecProj_apply, aInner_sub_left, aInner_sub_left, aInner_smul_left, aInner_smul_left,
    aInner_sum_left hw_pos hw_sum hA]
  have hsum : ∑ r ∈ Finset.Iio i, aInner w A hw_pos hw_sum hA
      (aInner w A hw_pos hw_sum hA (v r) z • v r) (v j) = aInner w A hw_pos hw_sum hA (v j) z := by
    have hite : ∀ r ∈ Finset.Iio i, aInner w A hw_pos hw_sum hA
        (aInner w A hw_pos hw_sum hA (v r) z • v r) (v j) =
        if r = j then aInner w A hw_pos hw_sum hA (v r) z else 0 := fun r hr ↦ by
      rw [aInner_smul_left, horth r (Finset.mem_Iio.mp hr), mul_ite, mul_one, mul_zero]
    rw [Finset.sum_congr rfl hite, Finset.sum_ite_eq']; simp [hj]
  rw [hsum, aInner_comm w A hw_pos hw_sum hA (v j) z]; ring

private theorem aInner_gt_cgisdVecProj {w : ι → ℝ}
    {A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι}
    (hw_pos : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1) (hA : IsMassConservingOperator w A)
    {k : ℕ} {v : Fin k → EuclideanSpace ℝ ι} {i j : Fin k} (_hj : j < i)
    (hzero : ∀ r < j, aInner w A hw_pos hw_sum hA (v i) (v r) = 0)
    (z : EuclideanSpace ℝ ι) :
    aInner w A hw_pos hw_sum hA (v i) (cgisdVecProj w A hw_pos hw_sum hA v j z) =
      aInner w A hw_pos hw_sum hA (v i) z -
        aInner w A hw_pos hw_sum hA (v j) z * aInner w A hw_pos hw_sum hA (v i) (v j) := by
  rw [cgisdVecProj_apply, aInner_sub_right, aInner_sub_right, aInner_smul_right, aInner_smul_right,
    aInner_sum_right hw_pos hw_sum hA]
  have hsum0 : ∑ r ∈ Finset.Iio j, aInner w A hw_pos hw_sum hA (v i)
      (aInner w A hw_pos hw_sum hA (v r) z • v r) = 0 :=
    Finset.sum_eq_zero fun r hr ↦ by
      rw [aInner_smul_right, hzero r (Finset.mem_Iio.mp hr), mul_zero]
  rw [hsum0, mul_zero, sub_zero]

end ReflectionOperators

/-! ### 4. Vector fields for HiSD, CGiSD, PSD, and Modified CGiSD -/

section VectorFields

variable {ι : Type*} [Fintype ι]

/-- The `u`-component of the unconstrained high-index saddle dynamics (HiSD) vector field. -/
def hisdUField (F : EuclideanSpace ℝ ι → ℝ) {k : ℕ} (u : EuclideanSpace ℝ ι)
    (v : Fin k → EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι := -hisdReflection v (gradient F u)

theorem hisdUField_def (F : EuclideanSpace ℝ ι → ℝ) {k : ℕ} (u : EuclideanSpace ℝ ι)
    (v : Fin k → EuclideanSpace ℝ ι) : hisdUField F u v = -hisdReflection v (gradient F u) := by rfl

@[simp, grind =]
theorem hisdUField_apply (F : EuclideanSpace ℝ ι → ℝ) {k : ℕ} (u : EuclideanSpace ℝ ι)
    (v : Fin k → EuclideanSpace ℝ ι) :
    hisdUField F u v = -(gradient F u - (2 : ℝ) • ∑ i, ⟪v i, gradient F u⟫_ℝ • v i) := by rfl

/-- The `v`-component of the unconstrained HiSD vector field. -/
def hisdVField [DecidableEq ι] (F : EuclideanSpace ℝ ι → ℝ) {k : ℕ} (u : EuclideanSpace ℝ ι)
    (v : Fin k → EuclideanSpace ℝ ι) (i : Fin k) : EuclideanSpace ℝ ι :=
  -hisdVecProj v i (wHessian (fun _ ↦ (1 : ℝ)) F u (v i))

@[simp, grind =]
theorem hisdVField_apply [DecidableEq ι] (F : EuclideanSpace ℝ ι → ℝ) {k : ℕ}
    (u : EuclideanSpace ℝ ι) (v : Fin k → EuclideanSpace ℝ ι) (i : Fin k) :
    hisdVField F u v i = -hisdVecProj v i (wHessian (fun _ ↦ (1 : ℝ)) F u (v i)) := by rfl

/-- The unconstrained index-`k` HiSD vector field on `EuclideanSpace ℝ ι × (Fin k → _)`. -/
def hisdField [DecidableEq ι] (F : EuclideanSpace ℝ ι → ℝ) (k : ℕ) :
    EuclideanSpace ℝ ι × (Fin k → EuclideanSpace ℝ ι) →
      EuclideanSpace ℝ ι × (Fin k → EuclideanSpace ℝ ι) :=
  fun p ↦ (hisdUField F p.1 p.2, hisdVField F p.1 p.2)

@[simp, grind =]
theorem hisdField_apply [DecidableEq ι] (F : EuclideanSpace ℝ ι → ℝ) (k : ℕ)
    (u : EuclideanSpace ℝ ι) (v : Fin k → EuclideanSpace ℝ ι) :
    hisdField F k (u, v) = (hisdUField F u v, hisdVField F u v) := by rfl

section CGiSDFields

variable [DecidableEq ι] (w : ι → ℝ) (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
  (hw_pos : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1) (hA : IsMassConservingOperator w A)
  (F : EuclideanSpace ℝ ι → ℝ)

/-- The `u`-component of CGiSD: `-(I - 2 ∑ i, v_i v_i^{w,⊤} A₀⁻¹) ∇_A F(u)`. -/
def cgisdUField {k : ℕ} (u : EuclideanSpace ℝ ι) (v : Fin k → EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι := -cgisdReflection w A hw_pos hw_sum hA v (aGrad w A F u)

theorem cgisdUField_def {k : ℕ} (u : EuclideanSpace ℝ ι) (v : Fin k → EuclideanSpace ℝ ι) :
    cgisdUField w A hw_pos hw_sum hA F u v =
      -cgisdReflection w A hw_pos hw_sum hA v (aGrad w A F u) := by rfl

@[simp, grind =]
theorem cgisdUField_apply {k : ℕ} (u : EuclideanSpace ℝ ι) (v : Fin k → EuclideanSpace ℝ ι) :
    cgisdUField w A hw_pos hw_sum hA F u v = -(aGrad w A F u -
      (2 : ℝ) • ∑ i, aInner w A hw_pos hw_sum hA (v i) (aGrad w A F u) • v i) := by rfl

/-- The `v`-component of CGiSD:
`-(I - v_i v_i^{w,⊤} A₀⁻¹ - 2 ∑_{j < i} v_j v_j^{w,⊤} A₀⁻¹) ∇²_A F(u)[P_h v_i]`. -/
def cgisdVField {k : ℕ} (u : EuclideanSpace ℝ ι) (v : Fin k → EuclideanSpace ℝ ι) (i : Fin k) :
    EuclideanSpace ℝ ι :=
  -cgisdVecProj w A hw_pos hw_sum hA v i (aHessian w A F u (massProj w (v i)))

@[simp, grind =]
theorem cgisdVField_apply {k : ℕ} (u : EuclideanSpace ℝ ι) (v : Fin k → EuclideanSpace ℝ ι)
    (i : Fin k) : cgisdVField w A hw_pos hw_sum hA F u v i =
      -cgisdVecProj w A hw_pos hw_sum hA v i (aHessian w A F u (massProj w (v i))) := by rfl

/-- The full CGiSD vector field on `EuclideanSpace ℝ ι × (Fin k → EuclideanSpace ℝ ι)`. -/
def cgisdField (k : ℕ) :
    EuclideanSpace ℝ ι × (Fin k → EuclideanSpace ℝ ι) →
      EuclideanSpace ℝ ι × (Fin k → EuclideanSpace ℝ ι) :=
  fun p ↦ (cgisdUField w A hw_pos hw_sum hA F p.1 p.2,
    cgisdVField w A hw_pos hw_sum hA F p.1 p.2)

@[simp, grind =]
theorem cgisdField_apply (k : ℕ) (u : EuclideanSpace ℝ ι) (v : Fin k → EuclideanSpace ℝ ι) :
    cgisdField w A hw_pos hw_sum hA F k (u, v) =
      (cgisdUField w A hw_pos hw_sum hA F u v, cgisdVField w A hw_pos hw_sum hA F u v) := by rfl

/-- The `u`-component of Modified CGiSD with penalty parameter `μ` and target mean `m₀`. -/
def mgisdUField (μ m₀ : ℝ) {k : ℕ} (u : EuclideanSpace ℝ ι) (v : Fin k → EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  cgisdUField w A hw_pos hw_sum hA F u v - μ • (wMean w u - m₀) • onesVec

@[simp, grind =]
theorem mgisdUField_apply (μ m₀ : ℝ) {k : ℕ} (u : EuclideanSpace ℝ ι)
    (v : Fin k → EuclideanSpace ℝ ι) : mgisdUField w A hw_pos hw_sum hA F μ m₀ u v =
      cgisdUField w A hw_pos hw_sum hA F u v - μ • (wMean w u - m₀) • onesVec := by rfl

/-- The full Modified CGiSD vector field on `EuclideanSpace ℝ ι × (Fin k → EuclideanSpace ℝ ι)`. -/
def mgisdField (μ m₀ : ℝ) (k : ℕ) :
    EuclideanSpace ℝ ι × (Fin k → EuclideanSpace ℝ ι) →
      EuclideanSpace ℝ ι × (Fin k → EuclideanSpace ℝ ι) :=
  fun p ↦ (mgisdUField w A hw_pos hw_sum hA F μ m₀ p.1 p.2,
    cgisdVField w A hw_pos hw_sum hA F p.1 p.2)

@[simp, grind =]
theorem mgisdField_apply (μ m₀ : ℝ) (k : ℕ) (u : EuclideanSpace ℝ ι)
    (v : Fin k → EuclideanSpace ℝ ι) : mgisdField w A hw_pos hw_sum hA F μ m₀ k (u, v) =
      (mgisdUField w A hw_pos hw_sum hA F μ m₀ u v, cgisdVField w A hw_pos hw_sum hA F u v) := by
  rfl

end CGiSDFields

section PSDFields

variable [DecidableEq ι] (w : ι → ℝ) (F : EuclideanSpace ℝ ι → ℝ)

/-- The `u`-component of the projected `L²` saddle dynamics (PSD) vector field. -/
def psdUField {k : ℕ} (u : EuclideanSpace ℝ ι) (v : Fin k → EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι := -psdReflection w v (massProj w (wGrad w F u))

@[simp, grind =]
theorem psdUField_apply {k : ℕ} (u : EuclideanSpace ℝ ι) (v : Fin k → EuclideanSpace ℝ ι) :
    psdUField w F u v = -psdReflection w v (massProj w (wGrad w F u)) := by rfl

/-- The `v`-component of the projected `L²` saddle dynamics (PSD) vector field. -/
def psdVField {k : ℕ} (u : EuclideanSpace ℝ ι) (v : Fin k → EuclideanSpace ℝ ι) (i : Fin k) :
    EuclideanSpace ℝ ι := -psdVecProj w v i (massProj w (wHessian w F u (massProj w (v i))))

@[simp, grind =]
theorem psdVField_apply {k : ℕ} (u : EuclideanSpace ℝ ι) (v : Fin k → EuclideanSpace ℝ ι)
    (i : Fin k) : psdVField w F u v i =
      -psdVecProj w v i (massProj w (wHessian w F u (massProj w (v i)))) := by rfl

/-- The full PSD vector field on `EuclideanSpace ℝ ι × (Fin k → EuclideanSpace ℝ ι)`. -/
def psdField (k : ℕ) :
    EuclideanSpace ℝ ι × (Fin k → EuclideanSpace ℝ ι) →
      EuclideanSpace ℝ ι × (Fin k → EuclideanSpace ℝ ι) :=
  fun p ↦ (psdUField w F p.1 p.2, psdVField w F p.1 p.2)

@[simp, grind =]
theorem psdField_apply (k : ℕ) (u : EuclideanSpace ℝ ι) (v : Fin k → EuclideanSpace ℝ ι) :
    psdField w F k (u, v) = (psdUField w F u v, psdVField w F u v) := by rfl

end PSDFields

/-- On zero-mean vectors `massProj w x`, `cgisdReflection` at `A = massProj w` reduces to
`psdReflection w`. -/
theorem cgisdReflection_massProj_apply_massProj {w : ι → ℝ} (hw_pos : ∀ i, 0 < w i)
    (hw_sum : ∑ i, w i = 1) {k : ℕ} (v : Fin k → EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ ι) :
    cgisdReflection w (massProj w) hw_pos hw_sum
      (IsMassConservingOperator.massProj hw_pos hw_sum) v (massProj w x) =
      psdReflection w v (massProj w x) := by
  rw [cgisdReflection_apply, psdReflection_apply]
  congr 2; apply Finset.sum_congr rfl; intro i _
  rw [aInner_massProj_eq_wInner, massProj_massProj hw_sum]

/-- On zero-mean vectors `massProj w x`, `cgisdVecProj` at `A = massProj w` reduces to
`psdVecProj w`. -/
theorem cgisdVecProj_massProj_apply_massProj {w : ι → ℝ} (hw_pos : ∀ i, 0 < w i)
    (hw_sum : ∑ i, w i = 1) {k : ℕ} (v : Fin k → EuclideanSpace ℝ ι) (i : Fin k)
    (x : EuclideanSpace ℝ ι) :
    cgisdVecProj w (massProj w) hw_pos hw_sum
      (IsMassConservingOperator.massProj hw_pos hw_sum) v i (massProj w x) =
      psdVecProj w v i (massProj w x) := by
  rw [cgisdVecProj_apply, psdVecProj_apply, aInner_massProj_eq_wInner, massProj_massProj hw_sum]
  congr 2; apply Finset.sum_congr rfl; intro j _
  rw [aInner_massProj_eq_wInner, massProj_massProj hw_sum]

/-- **PSD specialization (Remark 1).** Specializing CGiSD to `A = massProj w` eliminates `A₀⁻¹`
via `zeroMeanInvExt_massProj` and coincides identically with `psdField`. -/
theorem psdField_eq_cgisdField_massProj [DecidableEq ι] {w : ι → ℝ} (hw_pos : ∀ i, 0 < w i)
    (hw_sum : ∑ i, w i = 1) (F : EuclideanSpace ℝ ι → ℝ) (k : ℕ) :
    psdField w F k =
      cgisdField w (massProj w) hw_pos hw_sum
        (IsMassConservingOperator.massProj hw_pos hw_sum) F k := by
  funext ⟨u, v⟩; refine Prod.ext ?_ (funext fun i ↦ ?_)
  · simp only [psdField_apply, cgisdField_apply, psdUField_apply, cgisdUField_def, aGrad_apply]
    exact congrArg Neg.neg
      (cgisdReflection_massProj_apply_massProj hw_pos hw_sum v (wGrad w F u)).symm
  · simp only [psdField_apply, cgisdField_apply, psdVField_apply, cgisdVField_apply, aHessian_apply]
    exact congrArg Neg.neg
      (cgisdVecProj_massProj_apply_massProj hw_pos hw_sum v i
        (wHessian w F u (massProj w (v i)))).symm

end VectorFields

/-! ### 5. Generalized Rayleigh quotient and Lagrangian multipliers -/

section RayleighLagrangian

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem wInner_massProj_wHessian_eq_aInner (w : ι → ℝ)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    (hw_pos : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1) (hA : IsMassConservingOperator w A)
    (F : EuclideanSpace ℝ ι → ℝ) (u x : EuclideanSpace ℝ ι)
    {ψ : EuclideanSpace ℝ ι} (hψ : ψ ∈ zeroMeanSubspace w) :
    wInner w (massProj w (wHessian w F u (massProj w x))) ψ =
      aInner w A hw_pos hw_sum hA (aHessian w A F u (massProj w x)) ψ := by
  rw [wInner_massProj_left, massProj_apply_of_mem_zeroMeanSubspace hψ,
    aInner_def, aHessian_apply, hA.symm, apply_zeroMeanInvExt_of_mem w A hw_pos hw_sum hA hψ]

section RayleighDefs

variable (w : ι → ℝ) (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
  (hw_pos : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1) (hA : IsMassConservingOperator w A)
  (F : EuclideanSpace ℝ ι → ℝ) (u : EuclideanSpace ℝ ι)

/-- The generalized Rayleigh quotient
`⟨x, P_h ∇² F(u)[P_h x]⟩_w / ⟨x, x⟩_A` for the constrained eigenvector problem. -/
def rayleighQuotient (x : EuclideanSpace ℝ ι) : ℝ :=
  wInner w x (massProj w (wHessian w F u (massProj w x))) / aInner w A hw_pos hw_sum hA x x

theorem rayleighQuotient_def (x : EuclideanSpace ℝ ι) :
    rayleighQuotient w A hw_pos hw_sum hA F u x =
      wInner w x (massProj w (wHessian w F u (massProj w x))) /
        aInner w A hw_pos hw_sum hA x x := by rfl

/-- The Lagrangian `L_i(x; ξ₁, ..., ξ_i)` for the `i`-th generalized Rayleigh quotient with
normalization and orthogonality constraints against `v_j` (`j < i`). -/
def rayleighLagrangian {k : ℕ} (v : Fin k → EuclideanSpace ℝ ι) (i : Fin k) (xi : Fin k → ℝ)
    (x : EuclideanSpace ℝ ι) : ℝ :=
  wInner w x (massProj w (wHessian w F u (massProj w x))) -
    xi i * (aInner w A hw_pos hw_sum hA x x - 1) -
    ∑ j ∈ Finset.Iio i, xi j * aInner w A hw_pos hw_sum hA (v j) x

theorem rayleighLagrangian_def {k : ℕ} (v : Fin k → EuclideanSpace ℝ ι) (i : Fin k)
    (xi : Fin k → ℝ) (x : EuclideanSpace ℝ ι) :
    rayleighLagrangian w A hw_pos hw_sum hA F u v i xi x =
      wInner w x (massProj w (wHessian w F u (massProj w x))) -
        xi i * (aInner w A hw_pos hw_sum hA x x - 1) -
        ∑ j ∈ Finset.Iio i, xi j * aInner w A hw_pos hw_sum hA (v j) x := by rfl

end RayleighDefs

/-- The `A`-gradient of `rayleighLagrangian`:
`2 ∇²_A F(u)[P_h x] - 2 ξ_i x - ∑_{j < i} ξ_j v_j`. -/
def rayleighLagrangianGrad (w : ι → ℝ) (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    (F : EuclideanSpace ℝ ι → ℝ) (u : EuclideanSpace ℝ ι) {k : ℕ}
    (v : Fin k → EuclideanSpace ℝ ι) (i : Fin k) (xi : Fin k → ℝ)
    (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  (2 : ℝ) • aHessian w A F u (massProj w x) - (2 * xi i) • x - ∑ j ∈ Finset.Iio i, xi j • v j

theorem rayleighLagrangianGrad_def (w : ι → ℝ)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) (F : EuclideanSpace ℝ ι → ℝ)
    (u : EuclideanSpace ℝ ι) {k : ℕ} (v : Fin k → EuclideanSpace ℝ ι) (i : Fin k)
    (xi : Fin k → ℝ) (x : EuclideanSpace ℝ ι) : rayleighLagrangianGrad w A F u v i xi x =
      (2 : ℝ) • aHessian w A F u (massProj w x) - (2 * xi i) • x -
        ∑ j ∈ Finset.Iio i, xi j • v j := by rfl

/-- `rayleighLagrangianGrad` lies in `zeroMeanSubspace w` whenever `x` and `v j` (`j < i`) do. -/
theorem rayleighLagrangianGrad_mem_zeroMeanSubspace {w : ι → ℝ}
    {A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι} (hA : IsMassConservingOperator w A)
    (F : EuclideanSpace ℝ ι → ℝ) (u : EuclideanSpace ℝ ι) {k : ℕ}
    (v : Fin k → EuclideanSpace ℝ ι) (i : Fin k) (xi : Fin k → ℝ)
    (hv : ∀ j, j < i → v j ∈ zeroMeanSubspace w) {x : EuclideanSpace ℝ ι}
    (hx : x ∈ zeroMeanSubspace w) :
    rayleighLagrangianGrad w A F u v i xi x ∈ zeroMeanSubspace w := by
  rw [rayleighLagrangianGrad_def]
  exact Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.smul_mem _ _
    (aHessian_mem_zeroMeanSubspace hA F u _)) (Submodule.smul_mem _ _ hx))
    (Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _ (hv j (Finset.mem_Iio.mp hj)))

section Multipliers

variable {w : ι → ℝ} {A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι}
  (hw_pos : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1) (hA : IsMassConservingOperator w A)

/-- On `zeroMeanSubspace w` with nonzero `x`, `rayleighQuotient` equals
`⟨∇²_A F(u)[P_h x], x⟩_A / ⟨x, x⟩_A`. -/
theorem rayleighQuotient_eq_aInner_div (F : EuclideanSpace ℝ ι → ℝ) (u : EuclideanSpace ℝ ι)
    {x : EuclideanSpace ℝ ι} (hx : x ∈ zeroMeanSubspace w) (_hx_ne : x ≠ 0) :
    rayleighQuotient w A hw_pos hw_sum hA F u x =
      aInner w A hw_pos hw_sum hA (aHessian w A F u (massProj w x)) x /
        aInner w A hw_pos hw_sum hA x x := by
  rw [rayleighQuotient_def, wInner_comm,
    wInner_massProj_wHessian_eq_aInner w A hw_pos hw_sum hA F u x hx]

/-- On `zeroMeanSubspace w` with unit `aInner`-norm, `rayleighQuotient` equals
`⟨∇²_A F(u)[P_h x], x⟩_A`. -/
theorem rayleighQuotient_eq_aInner_of_norm_one (F : EuclideanSpace ℝ ι → ℝ) (u : EuclideanSpace ℝ ι)
    {x : EuclideanSpace ℝ ι} (hx : x ∈ zeroMeanSubspace w)
    (hx_norm : aInner w A hw_pos hw_sum hA x x = 1) :
    rayleighQuotient w A hw_pos hw_sum hA F u x =
      aInner w A hw_pos hw_sum hA (aHessian w A F u (massProj w x)) x := by
  have hx_ne : x ≠ 0 := fun h ↦ by simp [h] at hx_norm
  rw [rayleighQuotient_eq_aInner_div hw_pos hw_sum hA F u hx hx_ne, hx_norm, div_one]

/-- **Fréchet derivative of the Rayleigh Lagrangian.** For `C²` functional `F` at `u`, the
Fréchet derivative of `rayleighLagrangian` at `x` evaluated on `ψ ∈ zeroMeanSubspace w` equals
`aInner ... (rayleighLagrangianGrad ... x) ψ`. -/
theorem hasFDerivAt_rayleighLagrangian {F : EuclideanSpace ℝ ι → ℝ} {u : EuclideanSpace ℝ ι}
    (hF : ContDiffAt ℝ 2 F u) {k : ℕ} (v : Fin k → EuclideanSpace ℝ ι) (i : Fin k)
    (xi : Fin k → ℝ) (x : EuclideanSpace ℝ ι) :
    ∃ D : EuclideanSpace ℝ ι →L[ℝ] ℝ,
      HasFDerivAt (rayleighLagrangian w A hw_pos hw_sum hA F u v i xi) D x ∧
      ∀ ψ ∈ zeroMeanSubspace w,
        D ψ = aInner w A hw_pos hw_sum hA (rayleighLagrangianGrad w A F u v i xi x) ψ := by
  let B : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
    (massProj w).comp ((wHessian w F u).comp (massProj w))
  have hB_symm : ∀ y z, wInner w y (B z) = wInner w (B y) z := fun y z ↦ by
    simp only [B, ContinuousLinearMap.comp_apply]
    rw [wInner_massProj_left, wInner_comm, wInner_wHessian_symm hw_pos hF,
      wInner_massProj_left, wInner_comm]
  have hQ : HasFDerivAt (fun z ↦ wInner w z (B z))
      ((wInnerBilin w x).comp B + (wInnerBilin w).flip (B x)) x :=
    ((wInnerBilin w).hasFDerivAt).clm_apply B.hasFDerivAt
  have hN : HasFDerivAt (fun z ↦ xi i * (aInner w A hw_pos hw_sum hA z z - 1))
      (xi i • ((aInnerBilin hw_pos hw_sum hA x).comp (ContinuousLinearMap.id ℝ _) +
        (aInnerBilin hw_pos hw_sum hA).flip x)) x :=
    ((((aInnerBilin hw_pos hw_sum hA).hasFDerivAt).clm_apply
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι)).hasFDerivAt).sub_const 1).const_mul (xi i)
  have hS : HasFDerivAt
      (fun z ↦ ∑ j ∈ Finset.Iio i, xi j * aInner w A hw_pos hw_sum hA (v j) z)
      (∑ j ∈ Finset.Iio i, xi j • (aInnerBilin hw_pos hw_sum hA (v j))) x :=
    HasFDerivAt.fun_sum fun j _ ↦
      (aInnerBilin hw_pos hw_sum hA (v j)).hasFDerivAt.const_mul (xi j)
  refine ⟨_, (hQ.sub hN).sub hS, fun ψ hψ ↦ ?_⟩
  simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    smul_apply, ContinuousLinearMap.id_apply, sum_apply, smul_eq_mul]
  have hQψ : wInner w x (B ψ) + wInner w ψ (B x) =
      2 * aInner w A hw_pos hw_sum hA (aHessian w A F u (massProj w x)) ψ := by
    rw [hB_symm x ψ, wInner_comm w ψ (B x), ← two_mul]
    exact congrArg (2 * ·) (wInner_massProj_wHessian_eq_aInner w A hw_pos hw_sum hA F u x hψ)
  have hNψ : xi i * (aInner w A hw_pos hw_sum hA x ψ + aInner w A hw_pos hw_sum hA ψ x) =
      (2 * xi i) * aInner w A hw_pos hw_sum hA x ψ := by
    rw [aInner_comm w A hw_pos hw_sum hA ψ x]; ring
  change wInner w x (B ψ) + wInner w ψ (B x) -
      xi i * (aInner w A hw_pos hw_sum hA x ψ + aInner w A hw_pos hw_sum hA ψ x) -
      ∑ j ∈ Finset.Iio i, xi j * aInner w A hw_pos hw_sum hA (v j) ψ = _
  rw [hQψ, hNψ, rayleighLagrangianGrad_def, aInner_sub_left, aInner_sub_left, aInner_smul_left,
    aInner_smul_left, aInner_sum_left hw_pos hw_sum hA]
  simp_rw [aInner_smul_left]

/-- Along `ψ ∈ zeroMeanSubspace w`, the Fréchet derivative of `rayleighLagrangian` at `x` is
`aInner ... (rayleighLagrangianGrad ... x) ψ`. -/
theorem fderiv_rayleighLagrangian_apply_eq_aInner {F : EuclideanSpace ℝ ι → ℝ}
    {u : EuclideanSpace ℝ ι} (hF : ContDiffAt ℝ 2 F u) {k : ℕ} (v : Fin k → EuclideanSpace ℝ ι)
    (i : Fin k) (xi : Fin k → ℝ) (x : EuclideanSpace ℝ ι) {ψ : EuclideanSpace ℝ ι}
    (hψ : ψ ∈ zeroMeanSubspace w) :
    fderiv ℝ (rayleighLagrangian w A hw_pos hw_sum hA F u v i xi) x ψ =
      aInner w A hw_pos hw_sum hA (rayleighLagrangianGrad w A F u v i xi x) ψ := by
  obtain ⟨D, hD, hDψ⟩ := hasFDerivAt_rayleighLagrangian hw_pos hw_sum hA hF v i xi x
  rw [hD.fderiv, hDψ ψ hψ]

/-- **Lagrange multiplier derivation for the unnormalized Lagrangian flow.** From
`v̇_m = -∇_A L_m` and the differentiated orthonormality constraints, the multipliers are
`ξ_{i,i} = ⟨∇²_A F(u)[P_h v_i], v_i⟩_A` and `ξ_{i,j} = 4 ⟨∇²_A F(u)[P_h v_i], v_j⟩_A` for
`j < i`, yielding `v̇_i = 2 • cgisdVField ... i`. -/
theorem lagrangeMultipliers_of_unnormalized_eq {F : EuclideanSpace ℝ ι → ℝ}
    {u : ℝ → EuclideanSpace ℝ ι} (t : ℝ) (hF : ContDiffAt ℝ 2 F (u t)) {k : ℕ}
    (v : Fin k → EuclideanSpace ℝ ι) (hv_mem : ∀ m, v m ∈ zeroMeanSubspace w)
    (hv_orth : ∀ m l, aInner w A hw_pos hw_sum hA (v m) (v l) = if m = l then 1 else 0)
    (dotv : Fin k → EuclideanSpace ℝ ι) (xi : Fin k → Fin k → ℝ)
    (hdot : ∀ m, dotv m = -rayleighLagrangianGrad w A F (u t) v m (xi m) (v m))
    (hdiag : ∀ m, aInner w A hw_pos hw_sum hA (dotv m) (v m) = 0)
    (hoff : ∀ m l, l < m →
      aInner w A hw_pos hw_sum hA (dotv m) (v l) +
        aInner w A hw_pos hw_sum hA (v m) (dotv l) = 0) :
    ∀ i : Fin k,
      xi i i = aInner w A hw_pos hw_sum hA
        (aHessian w A F (u t) (massProj w (v i))) (v i) ∧
      (∀ j, j < i →
        xi i j = 4 * aInner w A hw_pos hw_sum hA
          (aHessian w A F (u t) (massProj w (v i))) (v j)) ∧
      dotv i = (2 : ℝ) • cgisdVField w A hw_pos hw_sum hA F (u t) v i := by
  have hinner_dot : ∀ m l : Fin k, l ≤ m →
      aInner w A hw_pos hw_sum hA (dotv m) (v l) =
        -2 * aInner w A hw_pos hw_sum hA (aHessian w A F (u t) (massProj w (v m))) (v l) +
          (if l = m then 2 * xi m m else xi m l) := by
    intro m l hlm
    rw [hdot m, rayleighLagrangianGrad_def, aInner_neg_left hw_pos hw_sum hA, aInner_sub_left,
      aInner_sub_left, aInner_smul_left, aInner_smul_left, hv_orth m l,
      aInner_sum_left hw_pos hw_sum hA]
    have hsum : ∑ r ∈ Finset.Iio m, aInner w A hw_pos hw_sum hA (xi m r • v r) (v l) =
        if l < m then xi m l else 0 := by
      simp_rw [aInner_smul_left, fun r ↦ hv_orth r l, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_Iio]
    rw [hsum]
    rcases eq_or_lt_of_le hlm with rfl | hlt
    · simp; ring
    · simp [hlt, hlt.ne, hlt.ne']; ring
  intro i
  have hii : xi i i =
      aInner w A hw_pos hw_sum hA (aHessian w A F (u t) (massProj w (v i))) (v i) := by
    have hd := hdiag i; rw [hinner_dot i i le_rfl] at hd; simp only [ite_true] at hd; linarith
  have hij : ∀ j, j < i →
      xi i j = 4 * aInner w A hw_pos hw_sum hA (aHessian w A F (u t) (massProj w (v i))) (v j) := by
    intro j hj
    have ho := hoff i j hj
    have hdot_j : aInner w A hw_pos hw_sum hA (v i) (dotv j) =
        -2 * aInner w A hw_pos hw_sum hA (aHessian w A F (u t) (massProj w (v j))) (v i) := by
      rw [aInner_comm, hdot j, rayleighLagrangianGrad_def, aInner_neg_left hw_pos hw_sum hA,
        aInner_sub_left, aInner_sub_left, aInner_smul_left, aInner_smul_left, hv_orth j i,
        aInner_sum_left hw_pos hw_sum hA]
      have hsum0 : ∑ r ∈ Finset.Iio j, aInner w A hw_pos hw_sum hA (xi j r • v r) (v i) = 0 :=
        Finset.sum_eq_zero fun r hr ↦ by
          rw [aInner_smul_left, hv_orth r i]; simp [((Finset.mem_Iio.mp hr).trans hj).ne]
      rw [hsum0]; simp [hj.ne]
    have hsymm : aInner w A hw_pos hw_sum hA (aHessian w A F (u t) (massProj w (v j))) (v i) =
        aInner w A hw_pos hw_sum hA (aHessian w A F (u t) (massProj w (v i))) (v j) := by
      rw [massProj_apply_of_mem_zeroMeanSubspace (hv_mem j),
        massProj_apply_of_mem_zeroMeanSubspace (hv_mem i),
        aInner_aHessian_symm hw_pos hw_sum hA hF (hv_mem j) (hv_mem i), aInner_comm]
    rw [hinner_dot i j hj.le, hdot_j, hsymm] at ho; simp only [hj.ne, ite_false] at ho; linarith
  refine ⟨hii, hij, ?_⟩
  rw [hdot i, rayleighLagrangianGrad_def, hii, cgisdVField_apply, cgisdVecProj_apply]
  have hsum : ∑ j ∈ Finset.Iio i, xi i j • v j =
      (4 : ℝ) • ∑ j ∈ Finset.Iio i,
        aInner w A hw_pos hw_sum hA (aHessian w A F (u t) (massProj w (v i))) (v j) • v j := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun j hj ↦ by rw [hij j (Finset.mem_Iio.mp hj), smul_smul]
  rw [hsum]
  simp_rw [aInner_comm w A hw_pos hw_sum hA (v _) (aHessian w A F (u t) (massProj w (v i)))]
  module

/-- **Lagrange multiplier derivation for the normalized CGiSD flow.** From
`v̇_m = -∇²_A F(u)[P_h v_m] + η_{m,m} v_m + ∑_{l < m} η_{m,l} v_l` and the differentiated
orthonormality constraints, `η_{i,i} = ⟨∇²_A F(u)[P_h v_i], v_i⟩_A` and
`η_{i,j} = 2 ⟨∇²_A F(u)[P_h v_i], v_j⟩_A` for `j < i`, yielding `v̇_i = cgisdVField ... i`. -/
theorem lagrangeMultipliers_of_normalized_eq {F : EuclideanSpace ℝ ι → ℝ}
    {u : ℝ → EuclideanSpace ℝ ι} (t : ℝ) (hF : ContDiffAt ℝ 2 F (u t)) {k : ℕ}
    (v : Fin k → EuclideanSpace ℝ ι) (hv_mem : ∀ m, v m ∈ zeroMeanSubspace w)
    (hv_orth : ∀ m l, aInner w A hw_pos hw_sum hA (v m) (v l) = if m = l then 1 else 0)
    (dotv : Fin k → EuclideanSpace ℝ ι) (eta : Fin k → Fin k → ℝ)
    (hdot : ∀ m, dotv m =
      -aHessian w A F (u t) (massProj w (v m)) + eta m m • v m +
        ∑ l ∈ Finset.Iio m, eta m l • v l)
    (hdiag : ∀ m, aInner w A hw_pos hw_sum hA (dotv m) (v m) = 0)
    (hoff : ∀ m l, l < m →
      aInner w A hw_pos hw_sum hA (dotv m) (v l) +
        aInner w A hw_pos hw_sum hA (v m) (dotv l) = 0) :
    ∀ i : Fin k,
      eta i i = aInner w A hw_pos hw_sum hA
        (aHessian w A F (u t) (massProj w (v i))) (v i) ∧
      (∀ j, j < i →
        eta i j = 2 * aInner w A hw_pos hw_sum hA
          (aHessian w A F (u t) (massProj w (v i))) (v j)) ∧
      dotv i = cgisdVField w A hw_pos hw_sum hA F (u t) v i := by
  let xi : Fin k → Fin k → ℝ := fun m r ↦ if r = m then eta m m else 2 * eta m r
  have h2dot : ∀ m, (2 : ℝ) • dotv m =
      -rayleighLagrangianGrad w A F (u t) v m (xi m) (v m) := fun m ↦ by
    rw [hdot m, rayleighLagrangianGrad_def]
    have hsum : ∑ l ∈ Finset.Iio m, xi m l • v l =
        (2 : ℝ) • ∑ l ∈ Finset.Iio m, eta m l • v l := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      simp [xi, (Finset.mem_Iio.mp hl).ne, smul_smul]
    simp only [xi, ite_true]; rw [hsum]; module
  have hres := lagrangeMultipliers_of_unnormalized_eq hw_pos hw_sum hA t hF v hv_mem hv_orth
    (fun m ↦ (2 : ℝ) • dotv m) xi h2dot
    (fun m ↦ by rw [aInner_smul_left, hdiag m, mul_zero])
    (fun m l hlm ↦ by rw [aInner_smul_left, aInner_smul_right, ← mul_add, hoff m l hlm, mul_zero])
  intro i
  obtain ⟨hii, hij, hd⟩ := hres i
  refine ⟨by simpa [xi] using hii, fun j hj ↦ ?_,
    smul_right_injective (EuclideanSpace ℝ ι) (by norm_num : (2 : ℝ) ≠ 0) hd⟩
  have h := hij j hj; simp only [xi, hj.ne, ite_false] at h; linarith

/-- Conversely, for an `aInner`-orthonormal frame in `zeroMeanSubspace w`, `cgisdVField`
satisfies the differentiated unit-norm and orthogonality conditions. -/
theorem cgisdVField_satisfies_orthogonality_deriv {F : EuclideanSpace ℝ ι → ℝ}
    {u : EuclideanSpace ℝ ι} (hF : ContDiffAt ℝ 2 F u) {k : ℕ}
    (v : Fin k → EuclideanSpace ℝ ι) (hv_mem : ∀ m, v m ∈ zeroMeanSubspace w)
    (hv_orth : ∀ m l, aInner w A hw_pos hw_sum hA (v m) (v l) = if m = l then 1 else 0) :
    (∀ i, aInner w A hw_pos hw_sum hA (cgisdVField w A hw_pos hw_sum hA F u v i) (v i) = 0) ∧
    (∀ i j, j < i →
      aInner w A hw_pos hw_sum hA (cgisdVField w A hw_pos hw_sum hA F u v i) (v j) +
        aInner w A hw_pos hw_sum hA (v i) (cgisdVField w A hw_pos hw_sum hA F u v j) = 0) := by
  refine ⟨fun i ↦ ?_, fun i j hj ↦ ?_⟩
  · let z := aHessian w A F u (massProj w (v i))
    rw [cgisdVField_apply, aInner_neg_left hw_pos hw_sum hA, cgisdVecProj_apply, aInner_sub_left,
      aInner_sub_left, aInner_smul_left, aInner_smul_left, aInner_sum_left hw_pos hw_sum hA]
    have hsum0 : ∑ r ∈ Finset.Iio i, aInner w A hw_pos hw_sum hA
        (aInner w A hw_pos hw_sum hA (v r) z • v r) (v i) = 0 :=
      Finset.sum_eq_zero fun r hr ↦ by
        rw [aInner_smul_left, hv_orth r i]; simp [(Finset.mem_Iio.mp hr).ne]
    change -(aInner w A hw_pos hw_sum hA z (v i) - _ - 2 * _) = 0
    rw [hsum0, hv_orth i i, aInner_comm w A hw_pos hw_sum hA z (v i)]
    simp only [z, ite_true, mul_one, mul_zero, sub_self, neg_zero]
  · rw [cgisdVField_apply, cgisdVField_apply, aInner_neg_left hw_pos hw_sum hA,
      aInner_neg_right hw_pos hw_sum hA,
      aInner_cgisdVecProj_lt hw_pos hw_sum hA hj (fun r _ ↦ hv_orth r j),
      aInner_gt_cgisdVecProj hw_pos hw_sum hA hj (fun r hr ↦ by
        rw [hv_orth i r]; simp [(hr.trans hj).ne']),
      hv_orth i j, massProj_apply_of_mem_zeroMeanSubspace (hv_mem i),
      massProj_apply_of_mem_zeroMeanSubspace (hv_mem j),
      aInner_aHessian_symm hw_pos hw_sum hA hF (hv_mem i) (hv_mem j)]
    simp [hj.ne']

end Multipliers

end RayleighLagrangian

/-! ### 6. Trajectory conservation laws for CGiSD and Modified CGiSD -/

section TrajectoryConservation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {w : ι → ℝ} {A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι}
  (hw_pos : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1) (hA : IsMassConservingOperator w A)

/-- **Zero-mean subspace invariance for CGiSD/M-CGiSD.** If `v` solves the `cgisdVField` ODE
on an order-connected set `J` along a continuous curve `u` where `F` is `C²`, and initially
`v t₀ i ∈ zeroMeanSubspace w` for all `i`, then `v t i ∈ zeroMeanSubspace w` for all `t ∈ J`. -/
theorem v_mem_zeroMeanSubspace_of_cgisdV {F : EuclideanSpace ℝ ι → ℝ} {k : ℕ}
    {u : ℝ → EuclideanSpace ℝ ι} {v : ℝ → Fin k → EuclideanSpace ℝ ι} {J : Set ℝ}
    (hJc : J.OrdConnected) {t₀ : ℝ} (ht₀ : t₀ ∈ J) (hu_cont : ContinuousOn u J)
    (hF : ∀ t ∈ J, ContDiffAt ℝ 2 F (u t))
    (hv_ode : ∀ t ∈ J, ∀ i : Fin k,
      HasDerivWithinAt (fun s ↦ v s i)
        (cgisdVField w A hw_pos hw_sum hA F (u t) (v t) i) J t)
    (hv₀ : ∀ i : Fin k, v t₀ i ∈ zeroMeanSubspace w) :
    ∀ t ∈ J, ∀ i : Fin k, v t i ∈ zeroMeanSubspace w := by
  have hmain : ∀ m : ℕ, ∀ (hm : m < k) (t : ℝ), t ∈ J →
      v t ⟨m, hm⟩ ∈ zeroMeanSubspace w := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm t ht
      let i : Fin k := ⟨m, hm⟩
      let g : ℝ → ℝ := fun s ↦
        aInner w A hw_pos hw_sum hA (v s i) (aHessian w A F (u s) (massProj w (v s i)))
      have hg : ContinuousOn g J :=
        continuousOn_aInner_aHessian hw_pos hw_sum hA hu_cont
          (fun s hs ↦ (hv_ode s hs i).continuousWithinAt)
          (fun s hs ↦ (hv_ode s hs i).continuousWithinAt) hF
      have hy : ∀ s ∈ J,
          HasDerivWithinAt (fun τ ↦ wMean w (v τ i)) (g s * wMean w (v s i)) J s := by
        intro s hs
        have hd := (wMeanCLM w).hasFDerivAt.comp_hasDerivWithinAt s (hv_ode s hs i)
        have heq : wMeanCLM w (cgisdVField w A hw_pos hw_sum hA F (u s) (v s) i) =
            g s * wMean w (v s i) := by
          let z := aHessian w A F (u s) (massProj w (v s i))
          have hz : wMean w z = 0 :=
            (mem_zeroMeanSubspace_iff_wMean w z).mp (aHessian_mem_zeroMeanSubspace hA F _ _)
          have hsum0 : ∑ j ∈ Finset.Iio i,
              aInner w A hw_pos hw_sum hA (v s j) z * wMean w (v s j) = 0 :=
            Finset.sum_eq_zero fun j hj ↦ by
              have hj_lt : j < i := Finset.mem_Iio.mp hj
              have hmem : v s j ∈ zeroMeanSubspace w := by
                simpa [Fin.eta] using ih j.val hj_lt j.isLt s hs
              rw [(mem_zeroMeanSubspace_iff_wMean w _).mp hmem, mul_zero]
          rw [wMeanCLM_apply, cgisdVField_apply, cgisdVecProj_apply, ← wMeanCLM_apply,
            map_neg, map_sub, map_sub, map_smul, map_smul, map_sum]
          simp_rw [map_smul, wMeanCLM_apply, smul_eq_mul]
          rw [hz, hsum0, mul_zero, sub_zero, zero_sub, neg_neg]
        simpa only [Function.comp_def, wMeanCLM_apply, heq] using hd
      have hsol := TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul hJc hg hy ht₀ ht
      rw [(mem_zeroMeanSubspace_iff_wMean w _).mp (hv₀ i), smul_eq_mul, mul_zero] at hsol
      exact (mem_zeroMeanSubspace_iff_wMean w _).mpr hsol
  intro t ht i; simpa [Fin.eta] using hmain i.val i.isLt t ht

/-- Any `cgisdUField` evaluated with `∀ i, v i ∈ zeroMeanSubspace w` has zero weighted mean. -/
theorem wMean_cgisdUField (F : EuclideanSpace ℝ ι → ℝ) {k : ℕ} (u : EuclideanSpace ℝ ι)
    {v : Fin k → EuclideanSpace ℝ ι} (hv : ∀ i, v i ∈ zeroMeanSubspace w) :
    wMean w (cgisdUField w A hw_pos hw_sum hA F u v) = 0 := by
  have hmem : cgisdUField w A hw_pos hw_sum hA F u v ∈ zeroMeanSubspace w := by
    rw [cgisdUField_def]
    exact Submodule.neg_mem _ (cgisdReflection_mem_zeroMeanSubspace hw_pos hw_sum hA hv
      (aGrad_mem_zeroMeanSubspace hA F u))
  exact (mem_zeroMeanSubspace_iff_wMean w _).mp hmem

/-- **Mass conservation along CGiSD trajectories (given zero-mean `v`).** Along any solution
of `cgisdUField` on an order-connected set `J` with `v t i ∈ zeroMeanSubspace w`, the weighted
mean `wMean w (u t)` is constant. -/
theorem wMean_eq_of_cgisd_of_mem {F : EuclideanSpace ℝ ι → ℝ} {k : ℕ}
    {u : ℝ → EuclideanSpace ℝ ι} {v : ℝ → Fin k → EuclideanSpace ℝ ι} {J : Set ℝ}
    (hJc : J.OrdConnected)
    (hu_ode : ∀ t ∈ J, HasDerivWithinAt u (cgisdUField w A hw_pos hw_sum hA F (u t) (v t)) J t)
    (hv_mem : ∀ t ∈ J, ∀ i, v t i ∈ zeroMeanSubspace w) {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) :
    wMean w (u t) = wMean w (u s) := by
  have hd : ∀ τ ∈ J, HasDerivWithinAt (fun r ↦ wMean w (u r)) 0 J τ := fun τ hτ ↦ by
    have h := (wMeanCLM w).hasFDerivAt.comp_hasDerivWithinAt τ (hu_ode τ hτ)
    simpa only [Function.comp_def, wMeanCLM_apply,
      wMean_cgisdUField hw_pos hw_sum hA F (u τ) (hv_mem τ hτ)] using h
  have h := (convex_iff_ordConnected.mpr hJc).norm_image_sub_le_of_norm_hasDerivWithin_le
    (C := 0) hd (fun _ _ ↦ by simp) hs ht
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at h; exact h

/-- **Mass conservation along CGiSD trajectories (from initial zero-mean condition).** Along any
solution of `cgisdField` on an order-connected set `J` where `F` is `C²` and `v t₀ i` has zero
mean, `wMean w (u t) = wMean w (u t₀)` for all `t ∈ J`. -/
theorem wMean_eq_of_cgisd {F : EuclideanSpace ℝ ι → ℝ} {k : ℕ} {u : ℝ → EuclideanSpace ℝ ι}
    {v : ℝ → Fin k → EuclideanSpace ℝ ι} {J : Set ℝ} (hJc : J.OrdConnected) {t₀ : ℝ}
    (ht₀ : t₀ ∈ J) (hF : ∀ t ∈ J, ContDiffAt ℝ 2 F (u t))
    (hu_ode : ∀ t ∈ J, HasDerivWithinAt u (cgisdUField w A hw_pos hw_sum hA F (u t) (v t)) J t)
    (hv_ode : ∀ t ∈ J, ∀ i : Fin k,
      HasDerivWithinAt (fun s ↦ v s i)
        (cgisdVField w A hw_pos hw_sum hA F (u t) (v t) i) J t)
    (hv₀ : ∀ i : Fin k, v t₀ i ∈ zeroMeanSubspace w) :
    ∀ t ∈ J, wMean w (u t) = wMean w (u t₀) := by
  have hu_cont : ContinuousOn u J := fun s hs ↦ (hu_ode s hs).continuousWithinAt
  have hv_mem := v_mem_zeroMeanSubspace_of_cgisdV hw_pos hw_sum hA hJc ht₀ hu_cont hF hv_ode hv₀
  exact fun t ht ↦ wMean_eq_of_cgisd_of_mem hw_pos hw_sum hA hJc hu_ode hv_mem ht₀ ht

/-- **`aInner`-orthonormality invariance along CGiSD/M-CGiSD trajectories.** Along a solution on an
order-connected set `J` where `F` is `C²`, if the initial frame `v t₀` lies in
`zeroMeanSubspace w` and is `aInner`-orthonormal, then `v t` remains `aInner`-orthonormal for all
`t ∈ J`. -/
theorem aInner_v_eq_delta_of_cgisd {F : EuclideanSpace ℝ ι → ℝ} {k : ℕ}
    {u : ℝ → EuclideanSpace ℝ ι} {v : ℝ → Fin k → EuclideanSpace ℝ ι} {J : Set ℝ}
    (hJc : J.OrdConnected) {t₀ : ℝ} (ht₀ : t₀ ∈ J) (hu_cont : ContinuousOn u J)
    (hF : ∀ t ∈ J, ContDiffAt ℝ 2 F (u t))
    (hv_ode : ∀ t ∈ J, ∀ i : Fin k,
      HasDerivWithinAt (fun s ↦ v s i)
        (cgisdVField w A hw_pos hw_sum hA F (u t) (v t) i) J t)
    (hv₀_mem : ∀ i : Fin k, v t₀ i ∈ zeroMeanSubspace w)
    (hv₀_orth : ∀ i j, aInner w A hw_pos hw_sum hA (v t₀ i) (v t₀ j) = if i = j then 1 else 0) :
    ∀ t ∈ J, ∀ i j : Fin k,
      aInner w A hw_pos hw_sum hA (v t i) (v t j) = if i = j then 1 else 0 := by
  have hv_mem := v_mem_zeroMeanSubspace_of_cgisdV hw_pos hw_sum hA hJc ht₀ hu_cont hF hv_ode hv₀_mem
  have hv_cont : ∀ i : Fin k, ContinuousOn (fun s ↦ v s i) J :=
    fun i s hs ↦ (hv_ode s hs i).continuousWithinAt
  let c : Fin k → ℝ → ℝ := fun i s ↦
    aInner w A hw_pos hw_sum hA (v s i) (aHessian w A F (u s) (massProj w (v s i)))
  have hc_cont : ∀ i : Fin k, ContinuousOn (c i) J := fun i ↦
    continuousOn_aInner_aHessian hw_pos hw_sum hA hu_cont (hv_cont i) (hv_cont i) hF
  have hmain : ∀ m : ℕ, ∀ (hm : m < k) (l : ℕ) (hl : l ≤ m) (t : ℝ), t ∈ J →
      aInner w A hw_pos hw_sum hA (v t ⟨m, hm⟩) (v t ⟨l, lt_of_le_of_lt hl hm⟩) =
        if m = l then 1 else 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih_m =>
      intro hm
      let i : Fin k := ⟨m, hm⟩
      have hi_lt_orth : ∀ (a b : Fin k), a < i → b < i → ∀ s ∈ J,
          aInner w A hw_pos hw_sum hA (v s a) (v s b) = if a = b then 1 else 0 := by
        intro a b ha hb s hs
        rcases le_total a.val b.val with hab | hba
        · rw [aInner_comm]
          simpa [Fin.ext_iff, eq_comm] using ih_m b.val hb b.isLt a.val hab s hs
        · simpa [Fin.ext_iff] using ih_m a.val ha a.isLt b.val hba s hs
      have hoff_i : ∀ l : ℕ, ∀ (hl : l < m) (t : ℝ), t ∈ J →
          aInner w A hw_pos hw_sum hA (v t i) (v t ⟨l, lt_trans hl hm⟩) = 0 := by
        intro l
        induction l using Nat.strong_induction_on with
        | ind l ih_l =>
          intro hl t ht
          let j : Fin k := ⟨l, lt_trans hl hm⟩
          have hj_lt : j < i := hl
          let z : ℝ → ℝ := fun s ↦ aInner w A hw_pos hw_sum hA (v s i) (v s j)
          let g : ℝ → ℝ := fun s ↦ c i s + c j s
          have hz_deriv : ∀ s ∈ J, HasDerivWithinAt z (g s * z s) J s := fun s hs ↦ by
            have hd := hasDerivWithinAt_aInner hw_pos hw_sum hA (hv_ode s hs i) (hv_ode s hs j)
            have h1 := aInner_cgisdVecProj_lt hw_pos hw_sum hA hj_lt
              (fun r hr ↦ hi_lt_orth r j hr hj_lt s hs)
              (aHessian w A F (u s) (massProj w (v s i)))
            have h2 := aInner_gt_cgisdVecProj hw_pos hw_sum hA hj_lt
              (fun r hr ↦ by
                have hr_lt : r.val < l := hr
                simpa [Fin.eta] using ih_l r.val hr_lt (hr_lt.trans hl) s hs)
              (aHessian w A F (u s) (massProj w (v s j)))
            have hsymm :
                aInner w A hw_pos hw_sum hA (aHessian w A F (u s) (massProj w (v s i))) (v s j) =
                aInner w A hw_pos hw_sum hA (v s i)
                  (aHessian w A F (u s) (massProj w (v s j))) := by
              rw [massProj_apply_of_mem_zeroMeanSubspace (hv_mem s hs i),
                massProj_apply_of_mem_zeroMeanSubspace (hv_mem s hs j)]
              exact aInner_aHessian_symm hw_pos hw_sum hA (hF s hs)
                (hv_mem s hs i) (hv_mem s hs j)
            have hcomb : aInner w A hw_pos hw_sum hA
                (cgisdVField w A hw_pos hw_sum hA F (u s) (v s) i) (v s j) +
                aInner w A hw_pos hw_sum hA (v s i)
                  (cgisdVField w A hw_pos hw_sum hA F (u s) (v s) j) = g s * z s := by
              rw [cgisdVField_apply, cgisdVField_apply, aInner_neg_left hw_pos hw_sum hA,
                aInner_neg_right hw_pos hw_sum hA, h1, h2, hsymm]
              simp only [g, c, z, aInner_comm w A hw_pos hw_sum hA (v s i) (v s j)]; ring
            simpa only [hcomb, smul_eq_mul] using hd
          have hsol := TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul hJc
            ((hc_cont i).add (hc_cont j)) hz_deriv ht₀ ht
          have hz0 : z t₀ = 0 := by simp [z, hv₀_orth i j, hj_lt.ne']
          rw [hz0, smul_eq_mul, mul_zero] at hsol; exact hsol
      intro l hl t ht
      rcases eq_or_lt_of_le hl with rfl | hlt
      · let y : ℝ → ℝ := fun s ↦ aInner w A hw_pos hw_sum hA (v s i) (v s i) - 1
        let g : ℝ → ℝ := fun s ↦ 2 * c i s
        have hy_deriv : ∀ s ∈ J, HasDerivWithinAt y (g s * y s) J s := fun s hs ↦ by
          have hd := (hasDerivWithinAt_aInner hw_pos hw_sum hA (hv_ode s hs i)
            (hv_ode s hs i)).sub_const 1
          have h1 : aInner w A hw_pos hw_sum hA
              (cgisdVField w A hw_pos hw_sum hA F (u s) (v s) i) (v s i) = c i s * y s := by
            let z := aHessian w A F (u s) (massProj w (v s i))
            rw [cgisdVField_apply, aInner_neg_left hw_pos hw_sum hA, cgisdVecProj_apply,
              aInner_sub_left, aInner_sub_left, aInner_smul_left, aInner_smul_left,
              aInner_sum_left hw_pos hw_sum hA]
            have hsum0 : ∑ r ∈ Finset.Iio i, aInner w A hw_pos hw_sum hA
                (aInner w A hw_pos hw_sum hA (v s r) z • v s r) (v s i) = 0 :=
              Finset.sum_eq_zero fun r hr ↦ by
                have hr_lt : r < i := Finset.mem_Iio.mp hr
                have h0 : aInner w A hw_pos hw_sum hA (v s i) (v s r) = 0 := by
                  simpa [Fin.eta] using hoff_i r.val hr_lt s hs
                rw [aInner_smul_left, aInner_comm w A hw_pos hw_sum hA (v s r) (v s i), h0,
                  mul_zero]
            change -(aInner w A hw_pos hw_sum hA z (v s i) - _ - 2 * _) = c i s * y s
            rw [hsum0, mul_zero, sub_zero, aInner_comm w A hw_pos hw_sum hA z (v s i)]
            simp only [c, y, z]; ring
          have hcomb : aInner w A hw_pos hw_sum hA
              (cgisdVField w A hw_pos hw_sum hA F (u s) (v s) i) (v s i) +
              aInner w A hw_pos hw_sum hA (v s i)
                (cgisdVField w A hw_pos hw_sum hA F (u s) (v s) i) = g s * y s := by
            rw [aInner_comm w A hw_pos hw_sum hA (v s i), h1]; simp only [g]; ring
          simpa only [hcomb, smul_eq_mul] using hd
        have hsol := TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul hJc
          (continuousOn_const.mul (hc_cont i)) hy_deriv ht₀ ht
        have hy0 : y t₀ = 0 := by simp only [y, hv₀_orth i i, ite_true, sub_self]
        rw [hy0, smul_eq_mul, mul_zero] at hsol
        simpa [y, i, sub_eq_zero] using hsol
      · simp only [hlt.ne', ite_false]; exact hoff_i l hlt t ht
  intro t ht i j
  rcases le_total i.val j.val with hij | hji
  · rw [aInner_comm]
    simpa [Fin.ext_iff, eq_comm] using hmain j.val j.isLt i.val hij t ht
  · simpa [Fin.ext_iff] using hmain i.val i.isLt j.val hji t ht

/-- **Combined global trajectory invariants for CGiSD.** Along any global `HasDerivAt` solution
`(u, v)` of `cgisdField` with `C²` functional `F`, initial `zeroMeanSubspace w` frame `v 0`, and
`aInner`-orthonormality at `t = 0`, all three invariants hold for every `t : ℝ`. -/
theorem cgisd_trajectory_invariants {F : EuclideanSpace ℝ ι → ℝ} {k : ℕ}
    {p : ℝ → EuclideanSpace ℝ ι × (Fin k → EuclideanSpace ℝ ι)}
    (hF : ∀ t : ℝ, ContDiffAt ℝ 2 F (p t).1)
    (hp : ∀ t : ℝ, HasDerivAt p (cgisdField w A hw_pos hw_sum hA F k (p t)) t)
    (hv₀_mem : ∀ i : Fin k, (p 0).2 i ∈ zeroMeanSubspace w)
    (hv₀_orth : ∀ i j,
      aInner w A hw_pos hw_sum hA ((p 0).2 i) ((p 0).2 j) = if i = j then 1 else 0) :
    ∀ t : ℝ,
      wMean w (p t).1 = wMean w (p 0).1 ∧
      (∀ i : Fin k, (p t).2 i ∈ zeroMeanSubspace w) ∧
      (∀ i j : Fin k,
        aInner w A hw_pos hw_sum hA ((p t).2 i) ((p t).2 j) = if i = j then 1 else 0) := by
  let u : ℝ → EuclideanSpace ℝ ι := fun s ↦ (p s).1
  let v : ℝ → Fin k → EuclideanSpace ℝ ι := fun s ↦ (p s).2
  have hu_ode : ∀ t ∈ (Set.univ : Set ℝ),
      HasDerivWithinAt u (cgisdUField w A hw_pos hw_sum hA F (u t) (v t)) Set.univ t :=
    fun t _ ↦ ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ ι)
      (Fin k → EuclideanSpace ℝ ι)).hasFDerivAt.comp_hasDerivAt t (hp t)).hasDerivWithinAt
  have hv_ode : ∀ t ∈ (Set.univ : Set ℝ), ∀ i : Fin k,
      HasDerivWithinAt (fun s ↦ v s i)
        (cgisdVField w A hw_pos hw_sum hA F (u t) (v t) i) Set.univ t :=
    fun t _ i ↦ (((ContinuousLinearMap.proj (R := ℝ) (ι := Fin k)
      (φ := fun _ ↦ EuclideanSpace ℝ ι) i).comp
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ ι)
        (Fin k → EuclideanSpace ℝ ι))).hasFDerivAt.comp_hasDerivAt t (hp t)).hasDerivWithinAt
  have hmem := v_mem_zeroMeanSubspace_of_cgisdV hw_pos hw_sum hA ordConnected_univ (mem_univ 0)
    (fun t _ ↦ (hu_ode t (mem_univ t)).continuousWithinAt) (fun t _ ↦ hF t) hv_ode hv₀_mem
  have hmass := wMean_eq_of_cgisd hw_pos hw_sum hA ordConnected_univ (mem_univ 0)
    (fun t _ ↦ hF t) hu_ode hv_ode hv₀_mem
  have horth := aInner_v_eq_delta_of_cgisd hw_pos hw_sum hA ordConnected_univ (mem_univ 0)
    (fun t _ ↦ (hu_ode t (mem_univ t)).continuousWithinAt) (fun t _ ↦ hF t) hv_ode
    hv₀_mem hv₀_orth
  intro t; exact ⟨hmass t (mem_univ t), hmem t (mem_univ t), horth t (mem_univ t)⟩

/-- The weighted mean of `mgisdUField` equals `-μ * (wMean w u - m₀)` whenever `∀ i, v i ∈
zeroMeanSubspace w`. -/
theorem wMean_mgisdUField (F : EuclideanSpace ℝ ι → ℝ) (μ m₀ : ℝ) {k : ℕ}
    (u : EuclideanSpace ℝ ι) {v : Fin k → EuclideanSpace ℝ ι}
    (hv : ∀ i, v i ∈ zeroMeanSubspace w) :
    wMean w (mgisdUField w A hw_pos hw_sum hA F μ m₀ u v) = -μ * (wMean w u - m₀) := by
  rw [mgisdUField_apply, ← wMeanCLM_apply, map_sub, wMeanCLM_apply,
    wMean_cgisdUField hw_pos hw_sum hA F u hv, map_smul, map_smul, wMeanCLM_apply,
    wMean_onesVec hw_sum, smul_eq_mul, smul_eq_mul, mul_one, zero_sub, neg_mul]

/-- **Exponential mass-deviation decay for Modified CGiSD (given zero-mean `v`).** Along any
solution on an order-connected set `J` with `v t i ∈ zeroMeanSubspace w`,
`wMean w (u t) - m₀ = Real.exp (-μ * (t - t₀)) * (wMean w (u t₀) - m₀)`. -/
theorem wMean_sub_eq_exp_of_mgisd_of_mem {F : EuclideanSpace ℝ ι → ℝ} {μ m₀ : ℝ} {k : ℕ}
    {u : ℝ → EuclideanSpace ℝ ι} {v : ℝ → Fin k → EuclideanSpace ℝ ι} {J : Set ℝ}
    (hJc : J.OrdConnected) {t₀ : ℝ} (ht₀ : t₀ ∈ J)
    (hu_ode : ∀ t ∈ J,
      HasDerivWithinAt u (mgisdUField w A hw_pos hw_sum hA F μ m₀ (u t) (v t)) J t)
    (hv_mem : ∀ t ∈ J, ∀ i, v t i ∈ zeroMeanSubspace w) :
    ∀ t ∈ J, wMean w (u t) - m₀ = Real.exp (-μ * (t - t₀)) * (wMean w (u t₀) - m₀) := by
  intro t ht
  have hy : ∀ s ∈ J,
      HasDerivWithinAt (fun τ ↦ wMean w (u τ) - m₀) ((-μ) * (wMean w (u s) - m₀)) J s :=
    fun s hs ↦ by
      have hd := ((wMeanCLM w).hasFDerivAt.comp_hasDerivWithinAt s (hu_ode s hs)).sub_const m₀
      simpa only [Function.comp_def, wMeanCLM_apply,
        wMean_mgisdUField hw_pos hw_sum hA F μ m₀ (u s) (hv_mem s hs)] using hd
  have hsol := TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul hJc continuousOn_const
    hy ht₀ ht
  simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm (-μ)] using hsol

/-- **Exponential mass-deviation decay for Modified CGiSD (from initial zero-mean condition).**
Along any solution of `mgisdField` on an order-connected set `J` where `F` is `C²` and `v t₀ i` has
zero mean, `wMean w (u t) - m₀ = Real.exp (-μ * (t - t₀)) * (wMean w (u t₀) - m₀)`. -/
theorem wMean_sub_eq_exp_of_mgisd {F : EuclideanSpace ℝ ι → ℝ} {μ m₀ : ℝ} {k : ℕ}
    {u : ℝ → EuclideanSpace ℝ ι} {v : ℝ → Fin k → EuclideanSpace ℝ ι} {J : Set ℝ}
    (hJc : J.OrdConnected) {t₀ : ℝ} (ht₀ : t₀ ∈ J) (hF : ∀ t ∈ J, ContDiffAt ℝ 2 F (u t))
    (hu_ode : ∀ t ∈ J,
      HasDerivWithinAt u (mgisdUField w A hw_pos hw_sum hA F μ m₀ (u t) (v t)) J t)
    (hv_ode : ∀ t ∈ J, ∀ i : Fin k,
      HasDerivWithinAt (fun s ↦ v s i)
        (cgisdVField w A hw_pos hw_sum hA F (u t) (v t) i) J t)
    (hv₀ : ∀ i : Fin k, v t₀ i ∈ zeroMeanSubspace w) :
    ∀ t ∈ J, wMean w (u t) - m₀ = Real.exp (-μ * (t - t₀)) * (wMean w (u t₀) - m₀) := by
  have hu_cont : ContinuousOn u J := fun s hs ↦ (hu_ode s hs).continuousWithinAt
  have hv_mem := v_mem_zeroMeanSubspace_of_cgisdV hw_pos hw_sum hA hJc ht₀ hu_cont hF hv_ode hv₀
  exact wMean_sub_eq_exp_of_mgisd_of_mem hw_pos hw_sum hA hJc ht₀ hu_ode hv_mem

/-- **Equivalence of Modified CGiSD and CGiSD along mass-conserving trajectories.** When
`wMean w (u t₀) = m₀` and `v t₀ i ∈ zeroMeanSubspace w`, any solution of Modified CGiSD
conserves `wMean w (u t) = m₀`, so the penalty term vanishes identically and `mgisdField` agrees
with `cgisdField` at every `(u t, v t)` for `t ∈ J`. -/
theorem mgisdField_eq_cgisdField_along_trajectory {F : EuclideanSpace ℝ ι → ℝ} {μ m₀ : ℝ} {k : ℕ}
    {u : ℝ → EuclideanSpace ℝ ι} {v : ℝ → Fin k → EuclideanSpace ℝ ι} {J : Set ℝ}
    (hJc : J.OrdConnected) {t₀ : ℝ} (ht₀ : t₀ ∈ J) (hm₀ : wMean w (u t₀) = m₀)
    (hF : ∀ t ∈ J, ContDiffAt ℝ 2 F (u t))
    (hu_ode : ∀ t ∈ J,
      HasDerivWithinAt u (mgisdUField w A hw_pos hw_sum hA F μ m₀ (u t) (v t)) J t)
    (hv_ode : ∀ t ∈ J, ∀ i : Fin k,
      HasDerivWithinAt (fun s ↦ v s i)
        (cgisdVField w A hw_pos hw_sum hA F (u t) (v t) i) J t)
    (hv₀ : ∀ i : Fin k, v t₀ i ∈ zeroMeanSubspace w) :
    ∀ t ∈ J,
      wMean w (u t) = m₀ ∧
        mgisdField w A hw_pos hw_sum hA F μ m₀ k (u t, v t) =
          cgisdField w A hw_pos hw_sum hA F k (u t, v t) := by
  have hexp := wMean_sub_eq_exp_of_mgisd hw_pos hw_sum hA hJc ht₀ hF hu_ode hv_ode hv₀
  intro t ht
  have hwmt : wMean w (u t) = m₀ := by
    have h := hexp t ht; rw [hm₀, sub_self, mul_zero, sub_eq_zero] at h; exact h
  refine ⟨hwmt, ?_⟩
  rw [mgisdField_apply, cgisdField_apply, mgisdUField_apply, hwmt, sub_self, zero_smul, smul_zero,
    sub_zero]

end TrajectoryConservation

/-! ### 7. Non-vacuity witness on `Fin 3` -/

section Witnesses

/-- Non-vacuity witness on `Fin 3` with non-uniform weights `finThreeWeights` and
`finThreeDiffOp`: `cgisdReflection` is an involution on the orthonormal eigenbasis of `0` for
`(1 / 2) * ‖u‖^2`, and `mgisdField` coincides with `cgisdField` at `(0, v)`. -/
theorem exists_finThree_cgisd_trajectory_witness :
    let F : EuclideanSpace ℝ (Fin 3) → ℝ := fun u ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2
    ∃ v : Fin 2 → EuclideanSpace ℝ (Fin 3),
      (∀ i, v i ∈ zeroMeanSubspace finThreeWeights) ∧
      (∀ i j, aInner finThreeWeights finThreeDiffOp finThreeWeights_pos finThreeWeights_sum
        isMassConservingOperator_finThreeDiffOp (v i) (v j) = if i = j then 1 else 0) ∧
      (cgisdReflection finThreeWeights finThreeDiffOp finThreeWeights_pos finThreeWeights_sum
        isMassConservingOperator_finThreeDiffOp v).comp
        (cgisdReflection finThreeWeights finThreeDiffOp finThreeWeights_pos finThreeWeights_sum
          isMassConservingOperator_finThreeDiffOp v) =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) ∧
      (∀ μ : ℝ, mgisdField finThreeWeights finThreeDiffOp finThreeWeights_pos finThreeWeights_sum
        isMassConservingOperator_finThreeDiffOp F μ 0 2 (0, v) =
        cgisdField finThreeWeights finThreeDiffOp finThreeWeights_pos finThreeWeights_sum
          isMassConservingOperator_finThreeDiffOp F 2 (0, v)) := by
  obtain ⟨v, _, hv_mem, hv_orth, _⟩ := exists_finThree_eigenvectors_witness
  refine ⟨v, hv_mem, hv_orth, cgisdReflection_sq finThreeWeights_pos finThreeWeights_sum
    isMassConservingOperator_finThreeDiffOp hv_orth, fun μ ↦ ?_⟩
  have hmean : wMean finThreeWeights (0 : EuclideanSpace ℝ (Fin 3)) = 0 := by
    simp [wMean_eq_sum]
  rw [mgisdField_apply, cgisdField_apply, mgisdUField_apply, hmean, sub_zero, zero_smul,
    smul_zero, sub_zero]

end Witnesses

end Papers.arxiv_2607_12715
