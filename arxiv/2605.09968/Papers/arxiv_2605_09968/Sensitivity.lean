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

public import Papers.arxiv_2605_09968.Framework
public import PaperLib.Analysis.Convex.HessianTaylor
public import PaperLib.Analysis.InnerProductSpace.SmallestSingularValue

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Consolidation-Expansion Operator Mechanics: Local Sensitivity and Effective Equilibrium

This module formalizes Sections 4.2 and 4.3 of Debashis Guha's preprint
*"Consolidation-Expansion Operator Mechanics: A Unified Framework for Adaptive Learning"*
(`arXiv:2605.09968v2`), inside `namespace Papers.arxiv_2605_09968`.

## Main declarations

1. **Local Order-Gap Sensitivity (Section 4.2)**:
   - `commutatorJacobian` ($\Sigma_e = A B_e - B_e A$) and `expectedCommutatorJacobian`
     ($\bar\Sigma = \mathbb{E}_e[\Sigma_e]$) as a continuous linear operator on `X`.
   - `local_orderGap_sensitivity_subspace`, `local_orderGap_sensitivity`, and
     `local_orderGap_sensitivity_finiteDim`: second-order Fréchet Taylor expansion establishing
     $\mathbb{E}_e[\Omega(\theta; e)] \geq \frac{\mu_0}{2}\norm{\theta - \theta^\star}$ locally
     around a noiseless equilibrium $\theta^\star$ whenever $\bar\Sigma$ is bounded below on a
     linear subspace `V`, on all of `X`, or injectively on a finite-dimensional inner product space.
   - `first_moment_of_second_moment`, `second_moment_of_gramian_local`, and
     `second_moment_of_gramian`: second-moment commutator Gramian coverage bounds and conversion to
     first-moment order-gap sensitivity.
2. **Effective Equilibrium and Noisy Local Sensitivity (Section 4.3)**:
   - `expectedStepMap` ($T(\theta) = \mathbb{E}_e[Q(P_e(\theta))]$), `expectedStepMap_lipschitz`,
     `effectiveEquilibrium`, `existsUnique_effectiveEquilibrium`, and
     `effectiveEquilibrium_eq_of_noiseless`: contraction of $T$ with rate $\gamma = \rho L < 1$,
     existence and uniqueness of the effective equilibrium $\theta^\star_\infty$, and agreement
     with $\theta^\star$ in the noiseless regime.
   - `noisy_local_orderGap_sensitivity`, `noisy_local_orderGap_sensitivity_annulus`, and
     `noisy_local_orderGap_sensitivity_of_secondMoment`: local order-gap lower bounds centered at
     $\theta^\star_\infty$ under first-moment and second-moment residual noise bounds.

## Source correspondence

- `opmech_foundations.tex` (`arXiv:2605.09968v2`):
  - Section 4.2 (`sec:local_nondeg`), Proposition `prop:local_nondeg` and Remark
    `rem:second_moment`: `commutatorJacobian`, `expectedCommutatorJacobian`,
    `local_orderGap_sensitivity_subspace`, `local_orderGap_sensitivity`,
    `local_orderGap_sensitivity_finiteDim`, `first_moment_of_second_moment`,
    `second_moment_of_gramian_local`, `second_moment_of_gramian`.
  - Section 4.3 (`sec:effective_equilibrium`), Propositions `prop:effective_eq` and
    `prop:noisy_nondeg`: `expectedStepMap`, `expectedStepMap_lipschitz`, `effectiveEquilibrium`,
    `existsUnique_effectiveEquilibrium`, `effectiveEquilibrium_eq_of_noiseless`,
    `noisy_local_orderGap_sensitivity`, `noisy_local_orderGap_sensitivity_annulus`,
    `noisy_local_orderGap_sensitivity_of_secondMoment`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2605_09968

/-! ### Section 4.2: Commutator Jacobians and Local Order-Gap Sensitivity -/

section LocalNondegeneracy

/-- Commutator Jacobian `A ∘ B - B ∘ A` of two continuous linear operators on `X`. -/
def commutatorJacobian {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (A B : X →L[ℝ] X) : X →L[ℝ] X :=
  A.comp B - B.comp A

/-- Definitional unfolding of `commutatorJacobian`. -/
theorem commutatorJacobian_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (A B : X →L[ℝ] X) :
    commutatorJacobian A B = A.comp B - B.comp A :=
  rfl

/-- Pointwise evaluation of `commutatorJacobian`. -/
@[simp, grind =]
theorem commutatorJacobian_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (A B : X →L[ℝ] X) (x : X) :
    commutatorJacobian A B x = A (B x) - B (A x) :=
  rfl

/-- Operator-norm bound `‖commutatorJacobian A B‖ ≤ 2 * ‖A‖ * ‖B‖`. -/
theorem norm_commutatorJacobian_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (A B : X →L[ℝ] X) :
    ‖commutatorJacobian A B‖ ≤ 2 * ‖A‖ * ‖B‖ := by
  rw [commutatorJacobian_def]
  calc
    ‖A.comp B - B.comp A‖ ≤ ‖A.comp B‖ + ‖B.comp A‖ := norm_sub_le _ _
    _ ≤ ‖A‖ * ‖B‖ + ‖B‖ * ‖A‖ := add_le_add (A.opNorm_comp_le B) (B.opNorm_comp_le A)
    _ = 2 * ‖A‖ * ‖B‖ := by ring

/-- Expected commutator Jacobian
`x ↦ ∫ e, commutatorJacobian (fderiv ℝ Q θ₀) (fderiv ℝ (P e) θ₀) x ∂μE`
as a continuous linear map on `X`. -/
noncomputable def expectedCommutatorJacobian {X E : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace E]
    (Q : X → X) (P : E → X → X) (θ₀ : X) (μE : Measure E)
    (h_int : ∀ x, Integrable
      (fun e ↦ commutatorJacobian (fderiv ℝ Q θ₀) (fderiv ℝ (P e) θ₀) x) μE)
    (h_bound : ∃ C : ℝ, ∀ x,
      ‖∫ e, commutatorJacobian (fderiv ℝ Q θ₀) (fderiv ℝ (P e) θ₀) x ∂μE‖ ≤ C * ‖x‖) :
    X →L[ℝ] X :=
  LinearMap.mkContinuousOfExistsBound
    { toFun := fun x ↦ ∫ e, commutatorJacobian (fderiv ℝ Q θ₀) (fderiv ℝ (P e) θ₀) x ∂μE
      map_add' := fun x y ↦ by simp_rw [map_add]; exact integral_add (h_int x) (h_int y)
      map_smul' := fun c x ↦ by simp_rw [map_smul, RingHom.id_apply]; exact integral_smul c _ }
    h_bound

/-- Definitional unfolding of `expectedCommutatorJacobian`. -/
theorem expectedCommutatorJacobian_def {X E : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace E]
    (Q : X → X) (P : E → X → X) (θ₀ : X) (μE : Measure E)
    (h_int : ∀ x, Integrable
      (fun e ↦ commutatorJacobian (fderiv ℝ Q θ₀) (fderiv ℝ (P e) θ₀) x) μE)
    (h_bound : ∃ C : ℝ, ∀ x,
      ‖∫ e, commutatorJacobian (fderiv ℝ Q θ₀) (fderiv ℝ (P e) θ₀) x ∂μE‖ ≤ C * ‖x‖) :
    expectedCommutatorJacobian Q P θ₀ μE h_int h_bound =
      LinearMap.mkContinuousOfExistsBound
        { toFun := fun x ↦ ∫ e, commutatorJacobian (fderiv ℝ Q θ₀) (fderiv ℝ (P e) θ₀) x ∂μE
          map_add' := fun x y ↦ by simp_rw [map_add]; exact integral_add (h_int x) (h_int y)
          map_smul' := fun c x ↦ by
            simp_rw [map_smul, RingHom.id_apply]; exact integral_smul c _ }
        h_bound :=
  rfl

/-- Pointwise evaluation of `expectedCommutatorJacobian`. -/
@[simp, grind =]
theorem expectedCommutatorJacobian_apply {X E : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace E]
    (Q : X → X) (P : E → X → X) (θ₀ : X) (μE : Measure E)
    (h_int : ∀ x, Integrable
      (fun e ↦ commutatorJacobian (fderiv ℝ Q θ₀) (fderiv ℝ (P e) θ₀) x) μE)
    (h_bound : ∃ C : ℝ, ∀ x,
      ‖∫ e, commutatorJacobian (fderiv ℝ Q θ₀) (fderiv ℝ (P e) θ₀) x ∂μE‖ ≤ C * ‖x‖)
    (x : X) :
    expectedCommutatorJacobian Q P θ₀ μE h_int h_bound x =
      ∫ e, commutatorJacobian (fderiv ℝ Q θ₀) (fderiv ℝ (P e) θ₀) x ∂μE :=
  LinearMap.mkContinuousOfExistsBound_apply _ h_bound x

private lemma tendsto_secant_fderiv {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → X} {θ₀ x : X} (hdiff : DifferentiableAt ℝ f θ₀) :
    Tendsto
      (fun n : ℕ ↦ ((n : ℝ) + 1) • (f (θ₀ + ((n : ℝ) + 1)⁻¹ • x) - f θ₀))
      atTop (𝓝 (fderiv ℝ f θ₀ x)) := by
  by_cases hx : x = 0
  · subst hx; simp
  · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
    let t : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
    have ht_pos : ∀ n : ℕ, 0 < t n := fun n ↦ inv_pos.mpr (by positivity)
    have ht_tend : Tendsto t atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have harg_tend : Tendsto (fun n : ℕ ↦ θ₀ + t n • x) atTop (𝓝 θ₀) := by
      simpa using tendsto_const_nhds.add (ht_tend.smul_const x)
    have hratio_tend : Tendsto
        (fun n : ℕ ↦ ‖(θ₀ + t n • x) - θ₀‖⁻¹ *
          ‖f (θ₀ + t n • x) - f θ₀ - fderiv ℝ f θ₀ ((θ₀ + t n • x) - θ₀)‖)
        atTop (𝓝 0) :=
      (hasFDerivAt_iff_tendsto.mp hdiff.hasFDerivAt).comp harg_tend
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have heq :
        (fun n : ℕ ↦ ‖((n : ℝ) + 1) • (f (θ₀ + ((n : ℝ) + 1)⁻¹ • x) - f θ₀) - fderiv ℝ f θ₀ x‖) =
        fun n : ℕ ↦ ‖x‖ * (‖(θ₀ + t n • x) - θ₀‖⁻¹ *
          ‖f (θ₀ + t n • x) - f θ₀ - fderiv ℝ f θ₀ ((θ₀ + t n • x) - θ₀)‖) := by
      ext n
      have htn : t n ≠ 0 := (ht_pos n).ne'
      have hsub : (θ₀ + t n • x) - θ₀ = t n • x := add_sub_cancel_left θ₀ (t n • x)
      have hinv : (n : ℝ) + 1 = (t n)⁻¹ := (inv_inv ((n : ℝ) + 1)).symm
      have hinv' : ((n : ℝ) + 1)⁻¹ = t n := rfl
      rw [hinv', hinv]
      rw [hsub, norm_smul, Real.norm_of_nonneg (ht_pos n).le]
      have hsmul : (t n)⁻¹ • (f (θ₀ + t n • x) - f θ₀ - fderiv ℝ f θ₀ (t n • x)) =
          (t n)⁻¹ • (f (θ₀ + t n • x) - f θ₀) - fderiv ℝ f θ₀ x := by
        rw [map_smul, smul_sub, smul_smul, inv_mul_cancel₀ htn, one_smul]
      rw [← hsmul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (ht_pos n).le)]
      field_simp [htn, hnx.ne']
    rw [heq]
    simpa using hratio_tend.const_mul ‖x‖

private lemma norm_fderiv_le_of_lipschitz {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → X} {K : ℝ} (hK : 0 ≤ K) (hf : ∀ θ₁ θ₂, ‖f θ₁ - f θ₂‖ ≤ K * ‖θ₁ - θ₂‖)
    (θ₀ : X) :
    ‖fderiv ℝ f θ₀‖ ≤ K := by
  refine ContinuousLinearMap.opNorm_le_bound _ hK fun v ↦ ?_
  by_cases hdiff : DifferentiableAt ℝ f θ₀
  · refine le_of_tendsto (tendsto_secant_fderiv hdiff).norm (Eventually.of_forall fun n ↦ ?_)
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    calc
      ‖((n : ℝ) + 1) • (f (θ₀ + ((n : ℝ) + 1)⁻¹ • v) - f θ₀)‖
        = ((n : ℝ) + 1) * ‖f (θ₀ + ((n : ℝ) + 1)⁻¹ • v) - f θ₀‖ := by
            rw [norm_smul, Real.norm_of_nonneg hpos.le]
      _ ≤ ((n : ℝ) + 1) * (K * ‖(θ₀ + ((n : ℝ) + 1)⁻¹ • v) - θ₀‖) :=
            mul_le_mul_of_nonneg_left (hf _ _) hpos.le
      _ = K * ‖v‖ := by
            rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
            field_simp [hpos.ne']
  · rw [fderiv_zero_of_not_differentiableAt hdiff, zero_apply, norm_zero]
    exact mul_nonneg hK (norm_nonneg v)

private lemma aestronglyMeasurable_fderiv_apply {X E : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace E] (μE : Measure E)
    (P : E → X → X) (θ₀ : X)
    (hP_diff : ∀ᵐ e ∂μE, DifferentiableAt ℝ (P e) θ₀)
    (hP_meas : ∀ y, AEStronglyMeasurable (fun e ↦ P e y) μE) (x : X) :
    AEStronglyMeasurable (fun e ↦ fderiv ℝ (P e) θ₀ x) μE :=
  aestronglyMeasurable_of_tendsto_ae atTop
    (fun n : ℕ ↦ ((hP_meas _).sub (hP_meas θ₀)).const_smul ((n : ℝ) + 1))
    (hP_diff.mono fun _ he ↦ tendsto_secant_fderiv he)

/-- Pointwise a.e. differentiability at the center of a ball from a.e. `C²` regularity. -/
theorem ae_differentiableAt_of_ae_contDiffOn {X E : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace E] {μE : Measure E}
    {P : E → X → X} {θ₀ : X} {δ : ℝ} (hδ : 0 < δ)
    (hP_c2 : ∀ᵐ e ∂μE, ContDiffOn ℝ 2 (P e) (Metric.ball θ₀ δ)) :
    ∀ᵐ e ∂μE, DifferentiableAt ℝ (P e) θ₀ :=
  hP_c2.mono fun _ he ↦
    (he.differentiableOn (by norm_num) θ₀ (Metric.mem_ball_self hδ)).differentiableAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ))

/-- Integrability of `e ↦ commutatorJacobian (fderiv ℝ Q θ₀) (fderiv ℝ (P e) θ₀) x` under
global Lipschitz bounds, a.e. differentiability at `θ₀`, and pointwise strong measurability. -/
theorem integrable_commutatorJacobian_apply {X E : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace E]
    {μE : Measure E} [IsFiniteMeasure μE]
    {Q : X → X} {P : E → X → X} {θ₀ : X} {ρ L : ℝ} (hρ0 : 0 ≤ ρ) (hL0 : 0 ≤ L)
    (hQ : ∀ θ₁ θ₂, ‖Q θ₁ - Q θ₂‖ ≤ ρ * ‖θ₁ - θ₂‖)
    (hP : ∀ e θ₁ θ₂, ‖P e θ₁ - P e θ₂‖ ≤ L * ‖θ₁ - θ₂‖)
    (hP_diff : ∀ᵐ e ∂μE, DifferentiableAt ℝ (P e) θ₀)
    (hP_meas : ∀ y, AEStronglyMeasurable (fun e ↦ P e y) μE) (x : X) :
    Integrable (fun e ↦ commutatorJacobian (fderiv ℝ Q θ₀) (fderiv ℝ (P e) θ₀) x) μE := by
  have hmeas1 : AEStronglyMeasurable
      (fun e ↦ fderiv ℝ Q θ₀ (fderiv ℝ (P e) θ₀ x)) μE :=
    (fderiv ℝ Q θ₀).continuous.comp_aestronglyMeasurable
      (aestronglyMeasurable_fderiv_apply μE P θ₀ hP_diff hP_meas x)
  have hmeas2 : AEStronglyMeasurable
      (fun e ↦ fderiv ℝ (P e) θ₀ (fderiv ℝ Q θ₀ x)) μE :=
    aestronglyMeasurable_fderiv_apply μE P θ₀ hP_diff hP_meas (fderiv ℝ Q θ₀ x)
  have hmeas : AEStronglyMeasurable
      (fun e ↦ commutatorJacobian (fderiv ℝ Q θ₀) (fderiv ℝ (P e) θ₀) x) μE :=
    hmeas1.sub hmeas2
  refine Integrable.of_bound hmeas ((2 * ρ * L) * ‖x‖) (Eventually.of_forall fun e ↦ ?_)
  have hA : ‖fderiv ℝ Q θ₀‖ ≤ ρ := norm_fderiv_le_of_lipschitz hρ0 hQ θ₀
  have hB : ‖fderiv ℝ (P e) θ₀‖ ≤ L := norm_fderiv_le_of_lipschitz hL0 (hP e) θ₀
  calc
    ‖commutatorJacobian (fderiv ℝ Q θ₀) (fderiv ℝ (P e) θ₀) x‖
      ≤ ‖commutatorJacobian (fderiv ℝ Q θ₀) (fderiv ℝ (P e) θ₀)‖ * ‖x‖ :=
          ContinuousLinearMap.le_opNorm _ x
    _ ≤ (2 * ‖fderiv ℝ Q θ₀‖ * ‖fderiv ℝ (P e) θ₀‖) * ‖x‖ :=
          mul_le_mul_of_nonneg_right (norm_commutatorJacobian_le _ _) (norm_nonneg x)
    _ ≤ (2 * ρ * L) * ‖x‖ := by gcongr

/-- Operator-norm bound on the expected commutator Jacobian under global Lipschitz bounds. -/
theorem exists_norm_integral_commutatorJacobian_le {X E : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace E]
    {μE : Measure E} [IsFiniteMeasure μE]
    {Q : X → X} {P : E → X → X} {θ₀ : X} {ρ L : ℝ} (hρ0 : 0 ≤ ρ) (hL0 : 0 ≤ L)
    (hQ : ∀ θ₁ θ₂, ‖Q θ₁ - Q θ₂‖ ≤ ρ * ‖θ₁ - θ₂‖)
    (hP : ∀ e θ₁ θ₂, ‖P e θ₁ - P e θ₂‖ ≤ L * ‖θ₁ - θ₂‖)
    (hP_diff : ∀ᵐ e ∂μE, DifferentiableAt ℝ (P e) θ₀)
    (hP_meas : ∀ y, AEStronglyMeasurable (fun e ↦ P e y) μE) :
    ∃ C : ℝ, ∀ x,
      ‖∫ e, commutatorJacobian (fderiv ℝ Q θ₀) (fderiv ℝ (P e) θ₀) x ∂μE‖ ≤ C * ‖x‖ := by
  refine ⟨(2 * ρ * L) * (μE Set.univ).toReal, fun x ↦ ?_⟩
  have hint := integrable_commutatorJacobian_apply hρ0 hL0 hQ hP hP_diff hP_meas x
  have hA : ‖fderiv ℝ Q θ₀‖ ≤ ρ := norm_fderiv_le_of_lipschitz hρ0 hQ θ₀
  have hle : ∀ e, ‖commutatorJacobian (fderiv ℝ Q θ₀) (fderiv ℝ (P e) θ₀) x‖ ≤
      (2 * ρ * L) * ‖x‖ := fun e ↦ by
    have hB : ‖fderiv ℝ (P e) θ₀‖ ≤ L := norm_fderiv_le_of_lipschitz hL0 (hP e) θ₀
    calc
      ‖commutatorJacobian (fderiv ℝ Q θ₀) (fderiv ℝ (P e) θ₀) x‖
        ≤ ‖commutatorJacobian (fderiv ℝ Q θ₀) (fderiv ℝ (P e) θ₀)‖ * ‖x‖ :=
            ContinuousLinearMap.le_opNorm _ x
      _ ≤ (2 * ‖fderiv ℝ Q θ₀‖ * ‖fderiv ℝ (P e) θ₀‖) * ‖x‖ :=
            mul_le_mul_of_nonneg_right (norm_commutatorJacobian_le _ _) (norm_nonneg x)
      _ ≤ (2 * ρ * L) * ‖x‖ := by gcongr
  calc
    ‖∫ e, commutatorJacobian (fderiv ℝ Q θ₀) (fderiv ℝ (P e) θ₀) x ∂μE‖
      ≤ ∫ e, ‖commutatorJacobian (fderiv ℝ Q θ₀) (fderiv ℝ (P e) θ₀) x‖ ∂μE :=
          norm_integral_le_integral_norm _
    _ ≤ ∫ _ : E, (2 * ρ * L) * ‖x‖ ∂μE :=
          integral_mono hint.norm (integrable_const _) hle
    _ = ((2 * ρ * L) * (μE Set.univ).toReal) * ‖x‖ := by
          rw [integral_const, smul_eq_mul, measureReal_def]
          ring

private lemma norm_fderiv_sub_fderiv_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → X} {θ₀ : X} {δ M : ℝ} (hf_c2 : ContDiffOn ℝ 2 f (Metric.ball θ₀ δ))
    (hf_hess : ∀ z ∈ Metric.ball θ₀ δ, ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ M)
    {x y : X} (hx : x ∈ Metric.ball θ₀ δ) (hy : y ∈ Metric.ball θ₀ δ) :
    ‖fderiv ℝ f y - fderiv ℝ f x‖ ≤ M * ‖y - x‖ :=
  (convex_ball θ₀ δ).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz ↦ ((hf_c2.contDiffAt (Metric.isOpen_ball.mem_nhds hz)).fderiv_right
      (m := 1) (by norm_num)).differentiableAt one_ne_zero)
    hf_hess hx hy

private lemma norm_taylorRemainder_comp_le {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {f g : X → X} {θ₀ x : X} {δ M K : ℝ}
    (hf_c2 : ContDiffOn ℝ 2 f (Metric.ball θ₀ δ))
    (hf_hess : ∀ z ∈ Metric.ball θ₀ δ, ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ M)
    (hg_lip : ∀ θ₁ θ₂, ‖g θ₁ - g θ₂‖ ≤ K * ‖θ₁ - θ₂‖)
    (hg0 : g θ₀ ∈ Metric.ball θ₀ δ) (hgx : g (θ₀ + x) ∈ Metric.ball θ₀ δ) :
    ‖f (g (θ₀ + x)) - f (g θ₀) - fderiv ℝ f (g θ₀) (g (θ₀ + x) - g θ₀)‖ ≤
      (M * K ^ 2 / 2) * ‖x‖ ^ 2 := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hf_hess (g θ₀) hg0)
  have h := Convex.norm_taylorRemainder_le_of_convex Metric.isOpen_ball hf_c2
    (convex_ball θ₀ δ) Set.Subset.rfl hf_hess hgx hg0
  rw [Convex.taylorRemainder_def] at h
  have hg_diff : ‖g (θ₀ + x) - g θ₀‖ ≤ K * ‖x‖ := by
    simpa [add_sub_cancel_left] using hg_lip (θ₀ + x) θ₀
  calc
    ‖f (g (θ₀ + x)) - f (g θ₀) - fderiv ℝ f (g θ₀) (g (θ₀ + x) - g θ₀)‖
      ≤ (M / 2) * ‖g (θ₀ + x) - g θ₀‖ ^ 2 := h
    _ ≤ (M / 2) * (K * ‖x‖) ^ 2 := by gcongr
    _ = (M * K ^ 2 / 2) * ‖x‖ ^ 2 := by ring

private lemma pointwise_taylor_commutator_bound {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (Q P_e : X → X) (θ₀ : X) {ρ L δ MQ MP_e : ℝ}
    (hρ0 : 0 ≤ ρ) (hL0 : 0 ≤ L) (hδ : 0 < δ)
    (hQ_lip : ∀ θ₁ θ₂, ‖Q θ₁ - Q θ₂‖ ≤ ρ * ‖θ₁ - θ₂‖)
    (hP_lip : ∀ θ₁ θ₂, ‖P_e θ₁ - P_e θ₂‖ ≤ L * ‖θ₁ - θ₂‖)
    (hQ_c2 : ContDiffOn ℝ 2 Q (Metric.ball θ₀ δ))
    (hQ_hess : ∀ z ∈ Metric.ball θ₀ δ, ‖fderiv ℝ (fderiv ℝ Q) z‖ ≤ MQ)
    (hP_c2 : ContDiffOn ℝ 2 P_e (Metric.ball θ₀ δ))
    (hP_hess : ∀ z ∈ Metric.ball θ₀ δ, ‖fderiv ℝ (fderiv ℝ P_e) z‖ ≤ MP_e)
    (hq₀ : ‖Q θ₀ - θ₀‖ ≤ δ / 2) (hp_e : ‖P_e θ₀ - θ₀‖ ≤ δ / 2)
    {x : X} (hx_ball : ‖x‖ < δ / (2 * (1 + ρ + L))) :
    ‖commutatorJacobian (fderiv ℝ Q θ₀) (fderiv ℝ P_e θ₀) x‖ -
        ((MQ * (L ^ 2 + L) + MP_e * (ρ ^ 2 + ρ)) / 2) * ‖x‖ ^ 2 -
        (1 + ρ + MQ * L * ‖x‖) * ‖P_e θ₀ - θ₀‖ -
        (1 + L + MP_e * ρ * ‖x‖) * ‖Q θ₀ - θ₀‖ ≤
      ‖Q (P_e (θ₀ + x)) - P_e (Q (θ₀ + x))‖ := by
  have h1ρL : 0 < 1 + ρ + L := by linarith
  have hMQ0 : 0 ≤ MQ := (norm_nonneg _).trans (hQ_hess θ₀ (Metric.mem_ball_self hδ))
  have hMP0 : 0 ≤ MP_e := (norm_nonneg _).trans (hP_hess θ₀ (Metric.mem_ball_self hδ))
  have hx_half : ‖x‖ < δ / 2 :=
    hx_ball.trans_le (div_le_div_of_nonneg_left hδ.le two_pos (by linarith))
  have hLx_half : L * ‖x‖ < δ / 2 := by
    calc
      L * ‖x‖ ≤ (1 + ρ + L) * ‖x‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg x)
      _ < (1 + ρ + L) * (δ / (2 * (1 + ρ + L))) := mul_lt_mul_of_pos_left hx_ball h1ρL
      _ = δ / 2 := by field_simp [h1ρL.ne']
  have hρx_half : ρ * ‖x‖ < δ / 2 := by
    calc
      ρ * ‖x‖ ≤ (1 + ρ + L) * ‖x‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg x)
      _ < (1 + ρ + L) * (δ / (2 * (1 + ρ + L))) := mul_lt_mul_of_pos_left hx_ball h1ρL
      _ = δ / 2 := by field_simp [h1ρL.ne']
  have hθ₀_mem : θ₀ ∈ Metric.ball θ₀ δ := Metric.mem_ball_self hδ
  have hq₀_mem : Q θ₀ ∈ Metric.ball θ₀ δ := by rw [Metric.mem_ball, dist_eq_norm]; linarith
  have hp_e_mem : P_e θ₀ ∈ Metric.ball θ₀ δ := by rw [Metric.mem_ball, dist_eq_norm]; linarith
  have hx_mem : θ₀ + x ∈ Metric.ball θ₀ δ := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact hx_half.trans (half_lt_self hδ)
  have hPx_mem : P_e (θ₀ + x) ∈ Metric.ball θ₀ δ := by
    rw [Metric.mem_ball, dist_eq_norm]
    calc
      ‖P_e (θ₀ + x) - θ₀‖
        = ‖(P_e (θ₀ + x) - P_e θ₀) + (P_e θ₀ - θ₀)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖P_e (θ₀ + x) - P_e θ₀‖ + ‖P_e θ₀ - θ₀‖ := norm_add_le _ _
      _ ≤ L * ‖(θ₀ + x) - θ₀‖ + ‖P_e θ₀ - θ₀‖ := add_le_add_left (hP_lip _ _) _
      _ = L * ‖x‖ + ‖P_e θ₀ - θ₀‖ := by rw [add_sub_cancel_left]
      _ < δ / 2 + δ / 2 := add_lt_add_of_lt_of_le hLx_half hp_e
      _ = δ := add_halves δ
  have hQx_mem : Q (θ₀ + x) ∈ Metric.ball θ₀ δ := by
    rw [Metric.mem_ball, dist_eq_norm]
    calc
      ‖Q (θ₀ + x) - θ₀‖
        = ‖(Q (θ₀ + x) - Q θ₀) + (Q θ₀ - θ₀)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖Q (θ₀ + x) - Q θ₀‖ + ‖Q θ₀ - θ₀‖ := norm_add_le _ _
      _ ≤ ρ * ‖(θ₀ + x) - θ₀‖ + ‖Q θ₀ - θ₀‖ := add_le_add_left (hQ_lip _ _) _
      _ = ρ * ‖x‖ + ‖Q θ₀ - θ₀‖ := by rw [add_sub_cancel_left]
      _ < δ / 2 + δ / 2 := add_lt_add_of_lt_of_le hρx_half hq₀
      _ = δ := add_halves δ
  set A := fderiv ℝ Q θ₀
  set B := fderiv ℝ P_e θ₀
  set Ap := fderiv ℝ Q (P_e θ₀)
  set Bq := fderiv ℝ P_e (Q θ₀)
  have hid_lip : ∀ θ₁ θ₂ : X, ‖id θ₁ - id θ₂‖ ≤ 1 * ‖θ₁ - θ₂‖ := fun _ _ ↦ by simp
  have hrem_Q_x : ‖Q (θ₀ + x) - Q θ₀ - A x‖ ≤ (MQ / 2) * ‖x‖ ^ 2 := by
    simpa [A] using norm_taylorRemainder_comp_le hQ_c2 hQ_hess hid_lip hθ₀_mem hx_mem
  have hrem_Q_Px : ‖Q (P_e (θ₀ + x)) - Q (P_e θ₀) - Ap (P_e (θ₀ + x) - P_e θ₀)‖ ≤
      (MQ * L ^ 2 / 2) * ‖x‖ ^ 2 :=
    norm_taylorRemainder_comp_le hQ_c2 hQ_hess hP_lip hp_e_mem hPx_mem
  have hrem_P_x : ‖P_e (θ₀ + x) - P_e θ₀ - B x‖ ≤ (MP_e / 2) * ‖x‖ ^ 2 := by
    simpa [B] using norm_taylorRemainder_comp_le hP_c2 hP_hess hid_lip hθ₀_mem hx_mem
  have hrem_P_Qx : ‖P_e (Q (θ₀ + x)) - P_e (Q θ₀) - Bq (Q (θ₀ + x) - Q θ₀)‖ ≤
      (MP_e * ρ ^ 2 / 2) * ‖x‖ ^ 2 :=
    norm_taylorRemainder_comp_le hP_c2 hP_hess hQ_lip hq₀_mem hQx_mem
  have hdf_Q : ‖Ap - A‖ ≤ MQ * ‖P_e θ₀ - θ₀‖ :=
    norm_fderiv_sub_fderiv_le hQ_c2 hQ_hess hθ₀_mem hp_e_mem
  have hdf_P : ‖Bq - B‖ ≤ MP_e * ‖Q θ₀ - θ₀‖ :=
    norm_fderiv_sub_fderiv_le hP_c2 hP_hess hθ₀_mem hq₀_mem
  have hA_le : ‖A‖ ≤ ρ := norm_fderiv_le_of_lipschitz hρ0 hQ_lip θ₀
  have hB_le : ‖B‖ ≤ L := norm_fderiv_le_of_lipschitz hL0 hP_lip θ₀
  have hAp_le : ‖Ap‖ ≤ ρ := norm_fderiv_le_of_lipschitz hρ0 hQ_lip (P_e θ₀)
  have hBq_le : ‖Bq‖ ≤ L := norm_fderiv_le_of_lipschitz hL0 hP_lip (Q θ₀)
  let t₁ : X := Q (P_e θ₀) - P_e (Q θ₀)
  let t₂ : X := (Ap - A) (B x)
  let t₃ : X := (Bq - B) (A x)
  let t₄ : X := Q (P_e (θ₀ + x)) - Q (P_e θ₀) - Ap (P_e (θ₀ + x) - P_e θ₀)
  let t₅ : X := Ap (P_e (θ₀ + x) - P_e θ₀ - B x)
  let t₆ : X := P_e (Q (θ₀ + x)) - P_e (Q θ₀) - Bq (Q (θ₀ + x) - Q θ₀)
  let t₇ : X := Bq (Q (θ₀ + x) - Q θ₀ - A x)
  have herr_eq : (Q (P_e (θ₀ + x)) - P_e (Q (θ₀ + x))) - commutatorJacobian A B x =
      t₁ + t₂ - t₃ + t₄ + t₅ - t₆ - t₇ := by
    simp only [t₁, t₂, t₃, t₄, t₅, t₆, t₇, commutatorJacobian_apply, sub_apply, map_sub]
    abel
  have ht₁_le : ‖t₁‖ ≤ (1 + ρ) * ‖P_e θ₀ - θ₀‖ + (1 + L) * ‖Q θ₀ - θ₀‖ := by
    have hdecomp : t₁ =
        ((Q (P_e θ₀) - Q θ₀) + (Q θ₀ - θ₀)) + ((θ₀ - P_e θ₀) + (P_e θ₀ - P_e (Q θ₀))) := by
      simp only [t₁]; abel
    have ha : ‖Q (P_e θ₀) - Q θ₀‖ ≤ ρ * ‖P_e θ₀ - θ₀‖ := hQ_lip _ _
    have hb : ‖θ₀ - P_e θ₀‖ = ‖P_e θ₀ - θ₀‖ := norm_sub_rev _ _
    have hc : ‖P_e θ₀ - P_e (Q θ₀)‖ ≤ L * ‖Q θ₀ - θ₀‖ := by
      simpa only [norm_sub_rev θ₀ (Q θ₀)] using hP_lip θ₀ (Q θ₀)
    rw [hdecomp]
    linarith [norm_add_le ((Q (P_e θ₀) - Q θ₀) + (Q θ₀ - θ₀))
      ((θ₀ - P_e θ₀) + (P_e θ₀ - P_e (Q θ₀))),
      norm_add_le (Q (P_e θ₀) - Q θ₀) (Q θ₀ - θ₀),
      norm_add_le (θ₀ - P_e θ₀) (P_e θ₀ - P_e (Q θ₀))]
  have ht₂_le : ‖t₂‖ ≤ MQ * L * ‖x‖ * ‖P_e θ₀ - θ₀‖ := by
    calc
      ‖(Ap - A) (B x)‖ ≤ ‖Ap - A‖ * ‖B x‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (MQ * ‖P_e θ₀ - θ₀‖) * (L * ‖x‖) :=
          mul_le_mul hdf_Q
            ((B.le_opNorm x).trans (mul_le_mul_of_nonneg_right hB_le (norm_nonneg x)))
            (norm_nonneg _) (mul_nonneg hMQ0 (norm_nonneg _))
      _ = MQ * L * ‖x‖ * ‖P_e θ₀ - θ₀‖ := by ring
  have ht₃_le : ‖t₃‖ ≤ MP_e * ρ * ‖x‖ * ‖Q θ₀ - θ₀‖ := by
    calc
      ‖(Bq - B) (A x)‖ ≤ ‖Bq - B‖ * ‖A x‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (MP_e * ‖Q θ₀ - θ₀‖) * (ρ * ‖x‖) :=
          mul_le_mul hdf_P
            ((A.le_opNorm x).trans (mul_le_mul_of_nonneg_right hA_le (norm_nonneg x)))
            (norm_nonneg _) (mul_nonneg hMP0 (norm_nonneg _))
      _ = MP_e * ρ * ‖x‖ * ‖Q θ₀ - θ₀‖ := by ring
  have ht₅_le : ‖t₅‖ ≤ (MP_e * ρ / 2) * ‖x‖ ^ 2 := by
    calc
      ‖Ap (P_e (θ₀ + x) - P_e θ₀ - B x)‖
        ≤ ‖Ap‖ * ‖P_e (θ₀ + x) - P_e θ₀ - B x‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ρ * ((MP_e / 2) * ‖x‖ ^ 2) := mul_le_mul hAp_le hrem_P_x (norm_nonneg _) hρ0
      _ = (MP_e * ρ / 2) * ‖x‖ ^ 2 := by ring
  have ht₇_le : ‖t₇‖ ≤ (MQ * L / 2) * ‖x‖ ^ 2 := by
    calc
      ‖Bq (Q (θ₀ + x) - Q θ₀ - A x)‖
        ≤ ‖Bq‖ * ‖Q (θ₀ + x) - Q θ₀ - A x‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ L * ((MQ / 2) * ‖x‖ ^ 2) := mul_le_mul hBq_le hrem_Q_x (norm_nonneg _) hL0
      _ = (MQ * L / 2) * ‖x‖ ^ 2 := by ring
  have herr_norm : ‖(Q (P_e (θ₀ + x)) - P_e (Q (θ₀ + x))) - commutatorJacobian A B x‖ ≤
      ((MQ * (L ^ 2 + L) + MP_e * (ρ ^ 2 + ρ)) / 2) * ‖x‖ ^ 2 +
        (1 + ρ + MQ * L * ‖x‖) * ‖P_e θ₀ - θ₀‖ +
        (1 + L + MP_e * ρ * ‖x‖) * ‖Q θ₀ - θ₀‖ := by
    rw [herr_eq]
    have htri : ‖t₁ + t₂ - t₃ + t₄ + t₅ - t₆ - t₇‖ ≤
        ‖t₁‖ + ‖t₂‖ + ‖t₃‖ + ‖t₄‖ + ‖t₅‖ + ‖t₆‖ + ‖t₇‖ := by
      linarith [norm_sub_le (t₁ + t₂ - t₃ + t₄ + t₅ - t₆) t₇,
        norm_sub_le (t₁ + t₂ - t₃ + t₄ + t₅) t₆, norm_add_le (t₁ + t₂ - t₃ + t₄) t₅,
        norm_add_le (t₁ + t₂ - t₃) t₄, norm_sub_le (t₁ + t₂) t₃, norm_add_le t₁ t₂]
    linarith [htri, ht₁_le, ht₂_le, ht₃_le, hrem_Q_Px, ht₅_le, hrem_P_Qx, ht₇_le]
  have hrev : ‖commutatorJacobian A B x‖ - ‖Q (P_e (θ₀ + x)) - P_e (Q (θ₀ + x))‖ ≤
      ‖(Q (P_e (θ₀ + x)) - P_e (Q (θ₀ + x))) - commutatorJacobian A B x‖ := by
    calc
      ‖commutatorJacobian A B x‖ - ‖Q (P_e (θ₀ + x)) - P_e (Q (θ₀ + x))‖
        ≤ ‖commutatorJacobian A B x - (Q (P_e (θ₀ + x)) - P_e (Q (θ₀ + x)))‖ :=
            norm_sub_norm_le _ _
      _ = ‖(Q (P_e (θ₀ + x)) - P_e (Q (θ₀ + x))) - commutatorJacobian A B x‖ :=
            norm_sub_rev _ _
  linarith

private lemma integrable_orderGap_of_integrable {X E : Type*}
    [NormedAddCommGroup X]
    [MeasurableSpace E] (μE : Measure E) [IsFiniteMeasure μE]
    (Q : X → X) (P : E → X → X) (θ₀ : X)
    {ρ L : ℝ} (hρ0 : 0 ≤ ρ) (hL0 : 0 ≤ L)
    (hQ : ∀ θ₁ θ₂, ‖Q θ₁ - Q θ₂‖ ≤ ρ * ‖θ₁ - θ₂‖)
    (hP : ∀ e θ₁ θ₂, ‖P e θ₁ - P e θ₂‖ ≤ L * ‖θ₁ - θ₂‖)
    (hP_meas : ∀ y, AEStronglyMeasurable (fun e ↦ P e y) μE)
    (hW_int : Integrable (fun e ↦ ‖P e θ₀ - θ₀‖) μE) (θ : X) :
    Integrable (fun e ↦ orderGap Q P θ e) μE := by
  have hQ_cont : Continuous Q :=
    (LipschitzWith.of_dist_le_mul (K := ⟨ρ, hρ0⟩) fun a b ↦ by
      rw [dist_eq_norm, dist_eq_norm]; exact hQ a b).continuous
  have hmeas : AEStronglyMeasurable (fun e ↦ orderGap Q P θ e) μE := by
    simp_rw [orderGap_eq_norm]
    exact ((hQ_cont.comp_aestronglyMeasurable (hP_meas θ)).sub (hP_meas (Q θ))).norm
  have hdom : Integrable
      (fun e ↦ (2 * (ρ * L) * ‖θ - θ₀‖ + ‖Q θ₀ - θ₀‖ + L * ‖θ₀ - Q θ₀‖) +
        (1 + ρ) * ‖P e θ₀ - θ₀‖) μE :=
    (integrable_const _).add (hW_int.const_mul (1 + ρ))
  refine hdom.mono' hmeas (Eventually.of_forall fun e ↦ ?_)
  rw [Real.norm_of_nonneg (orderGap_nonneg Q P θ e), orderGap_eq_norm]
  have h1 : ‖Q (P e θ) - Q (P e θ₀)‖ ≤ (ρ * L) * ‖θ - θ₀‖ := by
    calc
      ‖Q (P e θ) - Q (P e θ₀)‖ ≤ ρ * ‖P e θ - P e θ₀‖ := hQ _ _
      _ ≤ ρ * (L * ‖θ - θ₀‖) := mul_le_mul_of_nonneg_left (hP e _ _) hρ0
      _ = (ρ * L) * ‖θ - θ₀‖ := by ring
  have h2 : ‖Q (P e θ₀) - Q θ₀‖ ≤ ρ * ‖P e θ₀ - θ₀‖ := hQ _ _
  have h3 : ‖θ₀ - P e θ₀‖ = ‖P e θ₀ - θ₀‖ := norm_sub_rev _ _
  have h4 : ‖P e θ₀ - P e (Q θ)‖ ≤ (ρ * L) * ‖θ - θ₀‖ + L * ‖θ₀ - Q θ₀‖ := by
    calc
      ‖P e θ₀ - P e (Q θ)‖ ≤ L * ‖θ₀ - Q θ‖ := hP e _ _
      _ = L * ‖(θ₀ - Q θ₀) + (Q θ₀ - Q θ)‖ := by rw [sub_add_sub_cancel]
      _ ≤ L * (‖θ₀ - Q θ₀‖ + ‖Q θ₀ - Q θ‖) := mul_le_mul_of_nonneg_left (norm_add_le _ _) hL0
      _ ≤ L * (‖θ₀ - Q θ₀‖ + ρ * ‖θ₀ - θ‖) :=
          mul_le_mul_of_nonneg_left (add_le_add_right (hQ _ _) _) hL0
      _ = (ρ * L) * ‖θ - θ₀‖ + L * ‖θ₀ - Q θ₀‖ := by rw [norm_sub_rev θ₀ θ]; ring
  have hdecomp : Q (P e θ) - P e (Q θ) =
      ((Q (P e θ) - Q (P e θ₀)) + (Q (P e θ₀) - Q θ₀) + (Q θ₀ - θ₀)) +
        ((θ₀ - P e θ₀) + (P e θ₀ - P e (Q θ))) := by
    abel
  rw [hdecomp]
  linarith [norm_add_le ((Q (P e θ) - Q (P e θ₀)) + (Q (P e θ₀) - Q θ₀) + (Q θ₀ - θ₀))
    ((θ₀ - P e θ₀) + (P e θ₀ - P e (Q θ))),
    norm_add_le ((Q (P e θ) - Q (P e θ₀)) + (Q (P e θ₀) - Q θ₀)) (Q θ₀ - θ₀),
    norm_add_le (Q (P e θ) - Q (P e θ₀)) (Q (P e θ₀) - Q θ₀),
    norm_add_le (θ₀ - P e θ₀) (P e θ₀ - P e (Q θ))]

private lemma integrable_quadRem_and_nonneg {E : Type*} [MeasurableSpace E]
    (μE : Measure E) [IsProbabilityMeasure μE]
    {MQ ρ L : ℝ} (hMQ0 : 0 ≤ MQ) (hρ0 : 0 ≤ ρ) (hL0 : 0 ≤ L)
    {MP : E → ℝ} (hMP_int : Integrable MP μE) (hMP0 : ∀ᵐ e ∂μE, 0 ≤ MP e) :
    Integrable (fun e ↦ (MQ * (L ^ 2 + L) + MP e * (ρ ^ 2 + ρ)) / 2) μE ∧
      0 ≤ ∫ e, (MQ * (L ^ 2 + L) + MP e * (ρ ^ 2 + ρ)) / 2 ∂μE := by
  have hint : Integrable (fun e ↦ (MQ * (L ^ 2 + L) + MP e * (ρ ^ 2 + ρ)) / 2) μE := by
    have h1 : Integrable (fun e ↦ MQ * (L ^ 2 + L) / 2 + MP e * ((ρ ^ 2 + ρ) / 2)) μE :=
      (integrable_const _).add (hMP_int.mul_const _)
    exact h1.congr (Eventually.of_forall fun e ↦ by ring)
  refine ⟨hint, integral_nonneg_of_ae (hMP0.mono fun e he ↦ by positivity)⟩

/-- Local order-gap sensitivity via Jacobian rank (subspace form):
in the noiseless regime (`Q θStar = θStar` and `P e θStar = θStar` a.e.), if `Q` and `{P_e}` are
globally Lipschitz and locally `C²` around `θStar` with dominated second derivatives, and the
expected commutator Jacobian `expectedCommutatorJacobian Q P θStar μE` is bounded below by `μ₀ > 0`
on a linear subspace `V`, then there exists `r > 0` such that
`∫ e, orderGap Q P θ e ∂μE ≥ (μ₀ / 2) * ‖θ - θStar‖` for all `θ` with `θ - θStar ∈ V` and
`‖θ - θStar‖ ≤ r`. -/
theorem local_orderGap_sensitivity_subspace {X E : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [MeasurableSpace E] (μE : Measure E) [IsProbabilityMeasure μE]
    (Q : X → X) (P : E → X → X) (θStar : X)
    (hQ_fix : Q θStar = θStar) (hP_fix : ∀ᵐ e ∂μE, P e θStar = θStar)
    {ρ L : ℝ} (hρ0 : 0 ≤ ρ) (hL0 : 0 ≤ L)
    (hQ : ∀ θ₁ θ₂, ‖Q θ₁ - Q θ₂‖ ≤ ρ * ‖θ₁ - θ₂‖)
    (hP : ∀ e θ₁ θ₂, ‖P e θ₁ - P e θ₂‖ ≤ L * ‖θ₁ - θ₂‖)
    {δ MQ : ℝ} (hδ : 0 < δ)
    (hQ_c2 : ContDiffOn ℝ 2 Q (Metric.ball θStar δ))
    (hQ_hess : ∀ z ∈ Metric.ball θStar δ, ‖fderiv ℝ (fderiv ℝ Q) z‖ ≤ MQ)
    {MP : E → ℝ} (hMP_int : Integrable MP μE)
    (hP_c2 : ∀ᵐ e ∂μE, ContDiffOn ℝ 2 (P e) (Metric.ball θStar δ))
    (hP_hess : ∀ᵐ e ∂μE, ∀ z ∈ Metric.ball θStar δ, ‖fderiv ℝ (fderiv ℝ (P e)) z‖ ≤ MP e)
    (hP_meas : ∀ y, AEStronglyMeasurable (fun e ↦ P e y) μE)
    (V : Submodule ℝ X) {μ₀ : ℝ} (hμ₀ : 0 < μ₀)
    (hcomm : ∀ x ∈ V, μ₀ * ‖x‖ ≤
      ‖expectedCommutatorJacobian Q P θStar μE
        (integrable_commutatorJacobian_apply hρ0 hL0 hQ hP
          (ae_differentiableAt_of_ae_contDiffOn hδ hP_c2) hP_meas)
        (exists_norm_integral_commutatorJacobian_le hρ0 hL0 hQ hP
          (ae_differentiableAt_of_ae_contDiffOn hδ hP_c2) hP_meas) x‖) :
    ∃ r > 0, ∀ θ : X, θ - θStar ∈ V → ‖θ - θStar‖ ≤ r →
      (μ₀ / 2) * ‖θ - θStar‖ ≤ ∫ e, orderGap Q P θ e ∂μE := by
  have hP_diff := ae_differentiableAt_of_ae_contDiffOn hδ hP_c2
  have h_int := integrable_commutatorJacobian_apply hρ0 hL0 hQ hP hP_diff hP_meas
  have h_bound := exists_norm_integral_commutatorJacobian_le hρ0 hL0 hQ hP hP_diff hP_meas
  have hMQ0 : 0 ≤ MQ := (norm_nonneg _).trans (hQ_hess θStar (Metric.mem_ball_self hδ))
  have hMP0 : ∀ᵐ e ∂μE, 0 ≤ MP e :=
    hP_hess.mono fun e he ↦ (norm_nonneg _).trans (he θStar (Metric.mem_ball_self hδ))
  let R : E → ℝ := fun e ↦ (MQ * (L ^ 2 + L) + MP e * (ρ ^ 2 + ρ)) / 2
  obtain ⟨hR_int, hRbar0⟩ := integrable_quadRem_and_nonneg μE hMQ0 hρ0 hL0 hMP_int hMP0
  set Rbar : ℝ := ∫ e, R e ∂μE
  have h1ρL : 0 < 1 + ρ + L := by linarith
  have hRbar1 : 0 < Rbar + 1 := by linarith
  refine ⟨min (δ / (4 * (1 + ρ + L))) (μ₀ / (2 * (Rbar + 1))), by positivity, ?_⟩
  intro θ hxV hxr
  set x : X := θ - θStar
  have hθ_eq : θ = θStar + x := (add_sub_cancel θStar θ).symm
  have hx_ball : ‖x‖ < δ / (2 * (1 + ρ + L)) :=
    (hxr.trans (min_le_left _ _)).trans_lt
      (div_lt_div_of_pos_left hδ (by positivity) (by linarith))
  have hW_int : Integrable (fun e ↦ ‖P e θStar - θStar‖) μE :=
    (integrable_const (0 : ℝ)).congr' ((hP_meas θStar).sub aestronglyMeasurable_const).norm
      (hP_fix.mono fun e he ↦ by simp [he])
  have hogap_int : Integrable (fun e ↦ orderGap Q P θ e) μE :=
    integrable_orderGap_of_integrable μE Q P θStar hρ0 hL0 hQ hP hP_meas hW_int θ
  have hpt : ∀ᵐ e ∂μE,
      ‖commutatorJacobian (fderiv ℝ Q θStar) (fderiv ℝ (P e) θStar) x‖ - R e * ‖x‖ ^ 2 ≤
        orderGap Q P θ e := by
    filter_upwards [hP_fix, hP_c2, hP_hess] with e he_fix he_c2 he_hess
    rw [hθ_eq, orderGap_eq_norm]
    have hq₀ : ‖Q θStar - θStar‖ ≤ δ / 2 := by
      rw [hQ_fix, sub_self, norm_zero]; exact (half_pos hδ).le
    have hp_e : ‖P e θStar - θStar‖ ≤ δ / 2 := by
      rw [he_fix, sub_self, norm_zero]; exact (half_pos hδ).le
    have hbound_e := pointwise_taylor_commutator_bound Q (P e) θStar hρ0 hL0 hδ
      hQ (hP e) hQ_c2 hQ_hess he_c2 he_hess hq₀ hp_e hx_ball
    rw [hQ_fix, he_fix, sub_self, norm_zero, mul_zero, sub_zero, mul_zero, sub_zero] at hbound_e
    exact hbound_e
  have hint_sub : Integrable
      (fun e ↦ ‖commutatorJacobian (fderiv ℝ Q θStar) (fderiv ℝ (P e) θStar) x‖ -
        R e * ‖x‖ ^ 2) μE :=
    (h_int x).norm.sub (hR_int.mul_const _)
  have hint_mono := integral_mono_ae hint_sub hogap_int hpt
  have hint_eq : (∫ e, (‖commutatorJacobian (fderiv ℝ Q θStar) (fderiv ℝ (P e) θStar) x‖ -
      R e * ‖x‖ ^ 2) ∂μE) =
      (∫ e, ‖commutatorJacobian (fderiv ℝ Q θStar) (fderiv ℝ (P e) θStar) x‖ ∂μE) -
        Rbar * ‖x‖ ^ 2 := by
    rw [integral_sub (h_int x).norm (hR_int.mul_const _), integral_mul_const]
  have hjensen : μ₀ * ‖x‖ ≤
      ∫ e, ‖commutatorJacobian (fderiv ℝ Q θStar) (fderiv ℝ (P e) θStar) x‖ ∂μE := by
    calc
      μ₀ * ‖x‖ ≤ ‖expectedCommutatorJacobian Q P θStar μE h_int h_bound x‖ := hcomm x hxV
      _ = ‖∫ e, commutatorJacobian (fderiv ℝ Q θStar) (fderiv ℝ (P e) θStar) x ∂μE‖ := by
          rw [expectedCommutatorJacobian_apply]
      _ ≤ ∫ e, ‖commutatorJacobian (fderiv ℝ Q θStar) (fderiv ℝ (P e) θStar) x‖ ∂μE :=
          norm_integral_le_integral_norm _
  have hRbar_x : Rbar * ‖x‖ ≤ μ₀ / 2 := by
    calc
      Rbar * ‖x‖ ≤ Rbar * (μ₀ / (2 * (Rbar + 1))) :=
          mul_le_mul_of_nonneg_left (hxr.trans (min_le_right _ _)) hRbar0
      _ ≤ (Rbar + 1) * (μ₀ / (2 * (Rbar + 1))) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = μ₀ / 2 := by field_simp [hRbar1.ne']
  have hRbar_sq : Rbar * ‖x‖ ^ 2 ≤ (μ₀ / 2) * ‖x‖ := by
    calc
      Rbar * ‖x‖ ^ 2 = (Rbar * ‖x‖) * ‖x‖ := by ring
      _ ≤ (μ₀ / 2) * ‖x‖ := mul_le_mul_of_nonneg_right hRbar_x (norm_nonneg x)
  linarith

/-- Local order-gap sensitivity via Jacobian rank (global space specialization of
`local_orderGap_sensitivity_subspace` to `V = ⊤`). -/
theorem local_orderGap_sensitivity {X E : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [MeasurableSpace E] (μE : Measure E) [IsProbabilityMeasure μE]
    (Q : X → X) (P : E → X → X) (θStar : X)
    (hQ_fix : Q θStar = θStar) (hP_fix : ∀ᵐ e ∂μE, P e θStar = θStar)
    {ρ L : ℝ} (hρ0 : 0 ≤ ρ) (hL0 : 0 ≤ L)
    (hQ : ∀ θ₁ θ₂, ‖Q θ₁ - Q θ₂‖ ≤ ρ * ‖θ₁ - θ₂‖)
    (hP : ∀ e θ₁ θ₂, ‖P e θ₁ - P e θ₂‖ ≤ L * ‖θ₁ - θ₂‖)
    {δ MQ : ℝ} (hδ : 0 < δ)
    (hQ_c2 : ContDiffOn ℝ 2 Q (Metric.ball θStar δ))
    (hQ_hess : ∀ z ∈ Metric.ball θStar δ, ‖fderiv ℝ (fderiv ℝ Q) z‖ ≤ MQ)
    {MP : E → ℝ} (hMP_int : Integrable MP μE)
    (hP_c2 : ∀ᵐ e ∂μE, ContDiffOn ℝ 2 (P e) (Metric.ball θStar δ))
    (hP_hess : ∀ᵐ e ∂μE, ∀ z ∈ Metric.ball θStar δ, ‖fderiv ℝ (fderiv ℝ (P e)) z‖ ≤ MP e)
    (hP_meas : ∀ y, AEStronglyMeasurable (fun e ↦ P e y) μE)
    {μ₀ : ℝ} (hμ₀ : 0 < μ₀)
    (hcomm : ∀ x : X, μ₀ * ‖x‖ ≤
      ‖expectedCommutatorJacobian Q P θStar μE
        (integrable_commutatorJacobian_apply hρ0 hL0 hQ hP
          (ae_differentiableAt_of_ae_contDiffOn hδ hP_c2) hP_meas)
        (exists_norm_integral_commutatorJacobian_le hρ0 hL0 hQ hP
          (ae_differentiableAt_of_ae_contDiffOn hδ hP_c2) hP_meas) x‖) :
    ∃ r > 0, ∀ θ : X, ‖θ - θStar‖ ≤ r →
      (μ₀ / 2) * ‖θ - θStar‖ ≤ ∫ e, orderGap Q P θ e ∂μE := by
  obtain ⟨r, hr, h⟩ := local_orderGap_sensitivity_subspace μE Q P θStar hQ_fix hP_fix
    hρ0 hL0 hQ hP hδ hQ_c2 hQ_hess hMP_int hP_c2 hP_hess hP_meas ⊤ hμ₀
    (fun x _ ↦ hcomm x)
  exact ⟨r, hr, fun θ hθ ↦ h θ Submodule.mem_top hθ⟩

/-- Local order-gap sensitivity in a finite-dimensional real inner product space: when
`expectedCommutatorJacobian Q P θStar μE` is injective, `local_orderGap_sensitivity` holds with
`μ₀ = (expectedCommutatorJacobian Q P θStar μE ...).smallestNonzeroSingularValue`. -/
theorem local_orderGap_sensitivity_finiteDim {X E : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace E] (μE : Measure E) [IsProbabilityMeasure μE]
    (Q : X → X) (P : E → X → X) (θStar : X)
    (hQ_fix : Q θStar = θStar) (hP_fix : ∀ᵐ e ∂μE, P e θStar = θStar)
    {ρ L : ℝ} (hρ0 : 0 ≤ ρ) (hL0 : 0 ≤ L)
    (hQ : ∀ θ₁ θ₂, ‖Q θ₁ - Q θ₂‖ ≤ ρ * ‖θ₁ - θ₂‖)
    (hP : ∀ e θ₁ θ₂, ‖P e θ₁ - P e θ₂‖ ≤ L * ‖θ₁ - θ₂‖)
    {δ MQ : ℝ} (hδ : 0 < δ)
    (hQ_c2 : ContDiffOn ℝ 2 Q (Metric.ball θStar δ))
    (hQ_hess : ∀ z ∈ Metric.ball θStar δ, ‖fderiv ℝ (fderiv ℝ Q) z‖ ≤ MQ)
    {MP : E → ℝ} (hMP_int : Integrable MP μE)
    (hP_c2 : ∀ᵐ e ∂μE, ContDiffOn ℝ 2 (P e) (Metric.ball θStar δ))
    (hP_hess : ∀ᵐ e ∂μE, ∀ z ∈ Metric.ball θStar δ, ‖fderiv ℝ (fderiv ℝ (P e)) z‖ ≤ MP e)
    (hP_meas : ∀ y, AEStronglyMeasurable (fun e ↦ P e y) μE)
    (h_inj : Function.Injective
      (expectedCommutatorJacobian Q P θStar μE
        (integrable_commutatorJacobian_apply hρ0 hL0 hQ hP
          (ae_differentiableAt_of_ae_contDiffOn hδ hP_c2) hP_meas)
        (exists_norm_integral_commutatorJacobian_le hρ0 hL0 hQ hP
          (ae_differentiableAt_of_ae_contDiffOn hδ hP_c2) hP_meas))) :
    ∃ r > 0, ∀ θ : X, ‖θ - θStar‖ ≤ r →
      ((expectedCommutatorJacobian Q P θStar μE
        (integrable_commutatorJacobian_apply hρ0 hL0 hQ hP
          (ae_differentiableAt_of_ae_contDiffOn hδ hP_c2) hP_meas)
        (exists_norm_integral_commutatorJacobian_le hρ0 hL0 hQ hP
          (ae_differentiableAt_of_ae_contDiffOn hδ hP_c2) hP_meas)).smallestNonzeroSingularValue /
        2) * ‖θ - θStar‖ ≤
        ∫ e, orderGap Q P θ e ∂μE := by
  set commBar := expectedCommutatorJacobian Q P θStar μE
    (integrable_commutatorJacobian_apply hρ0 hL0 hQ hP
      (ae_differentiableAt_of_ae_contDiffOn hδ hP_c2) hP_meas)
    (exists_norm_integral_commutatorJacobian_le hρ0 hL0 hQ hP
      (ae_differentiableAt_of_ae_contDiffOn hδ hP_c2) hP_meas)
  by_cases hnt : Nontrivial X
  · have hne : commBar ≠ 0 := by
      intro h0
      obtain ⟨v, hv⟩ := exists_ne (0 : X)
      exact hv (h_inj (by simp [h0]))
    have hμ₀ : 0 < commBar.smallestNonzeroSingularValue :=
      (ContinuousLinearMap.smallestNonzeroSingularValue_pos_iff commBar).mpr hne
    have hker : LinearMap.ker commBar.toLinearMap = ⊥ := LinearMap.ker_eq_bot.mpr h_inj
    have hcoerc : ∀ x : X, commBar.smallestNonzeroSingularValue * ‖x‖ ≤ ‖commBar x‖ := fun x ↦
      ContinuousLinearMap.smallestNonzeroSingularValue_mul_norm_le_of_mem_ker_orthogonal
        (by rw [hker, Submodule.bot_orthogonal_eq_top]; exact Submodule.mem_top)
    exact local_orderGap_sensitivity μE Q P θStar hQ_fix hP_fix hρ0 hL0 hQ hP hδ hQ_c2 hQ_hess
      hMP_int hP_c2 hP_hess hP_meas hμ₀ hcoerc
  · refine ⟨1, one_pos, fun θ _ ↦ ?_⟩
    have hsub : Subsingleton X := not_nontrivial_iff_subsingleton.mp hnt
    rw [Subsingleton.elim θ θStar, sub_self, norm_zero, mul_zero]
    exact integral_nonneg fun _ ↦ orderGap_nonneg _ _ _ _

/-- First-moment order-gap bound from a local second-moment lower bound:
`(μ₁ ^ 2 / 2) * ‖x‖ ^ 2 ≤ ∫ e, orderGap Q P (θStar + x) e ^ 2 ∂μE` combined with an a.e.
linear upper envelope `orderGap Q P (θStar + x) e ≤ C * ‖x‖` (`C > 0`) implies
`(μ₁ ^ 2 / (2 * C)) * ‖x‖ ≤ ∫ e, orderGap Q P (θStar + x) e ∂μE`. -/
theorem first_moment_of_second_moment {X E : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace E] (μE : Measure E) [IsFiniteMeasure μE]
    (Q : X → X) (P : E → X → X) (θStar : X) (V : Submodule ℝ X)
    {r μ₁ C : ℝ} (hC : 0 < C)
    (h_sm : ∀ x ∈ V, ‖x‖ ≤ r →
      (μ₁ ^ 2 / 2) * ‖x‖ ^ 2 ≤ ∫ e, orderGap Q P (θStar + x) e ^ 2 ∂μE)
    (h_ub : ∀ x ∈ V, ‖x‖ ≤ r →
      ∀ᵐ e ∂μE, orderGap Q P (θStar + x) e ≤ C * ‖x‖) :
    ∀ x ∈ V, ‖x‖ ≤ r →
      (μ₁ ^ 2 / (2 * C)) * ‖x‖ ≤ ∫ e, orderGap Q P (θStar + x) e ∂μE := by
  intro x hxV hxr
  by_cases hx0 : x = 0
  · subst hx0; simp only [norm_zero, mul_zero]
    exact integral_nonneg fun _ ↦ orderGap_nonneg _ _ _ _
  · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hCx : 0 < C * ‖x‖ := mul_pos hC hnx
    by_cases hmeas2 : AEStronglyMeasurable (fun e ↦ orderGap Q P (θStar + x) e ^ 2) μE
    · have hmeas1 : AEStronglyMeasurable (fun e ↦ orderGap Q P (θStar + x) e) μE := by
        have hsqrt : (fun e ↦ orderGap Q P (θStar + x) e) =
            fun e ↦ Real.sqrt (orderGap Q P (θStar + x) e ^ 2) := by
          ext e; exact (Real.sqrt_sq (orderGap_nonneg _ _ _ _)).symm
        rw [hsqrt]
        exact Real.continuous_sqrt.comp_aestronglyMeasurable hmeas2
      have hint1 : Integrable (fun e ↦ orderGap Q P (θStar + x) e) μE :=
        Integrable.of_bound hmeas1 (C * ‖x‖)
          ((h_ub x hxV hxr).mono fun e he ↦ by
            rw [Real.norm_of_nonneg (orderGap_nonneg _ _ _ _)]; exact he)
      have hint2 : Integrable (fun e ↦ orderGap Q P (θStar + x) e ^ 2) μE :=
        Integrable.of_bound hmeas2 ((C * ‖x‖) ^ 2)
          ((h_ub x hxV hxr).mono fun e he ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            exact sq_le_sq' (by linarith [orderGap_nonneg Q P (θStar + x) e]) he)
      have hmono : ∫ e, orderGap Q P (θStar + x) e ^ 2 ∂μE ≤
          (C * ‖x‖) * ∫ e, orderGap Q P (θStar + x) e ∂μE := by
        calc
          ∫ e, orderGap Q P (θStar + x) e ^ 2 ∂μE
            ≤ ∫ e, (C * ‖x‖) * orderGap Q P (θStar + x) e ∂μE := by
                refine integral_mono_ae hint2 (hint1.const_mul (C * ‖x‖)) ?_
                filter_upwards [h_ub x hxV hxr] with e he
                rw [sq]; exact mul_le_mul_of_nonneg_right he (orderGap_nonneg _ _ _ _)
          _ = (C * ‖x‖) * ∫ e, orderGap Q P (θStar + x) e ∂μE := integral_const_mul _ _
      have hsq_le : (μ₁ ^ 2 / 2) * ‖x‖ ^ 2 ≤
          (C * ‖x‖) * ∫ e, orderGap Q P (θStar + x) e ∂μE :=
        (h_sm x hxV hxr).trans hmono
      calc
        (μ₁ ^ 2 / (2 * C)) * ‖x‖
          = ((μ₁ ^ 2 / 2) * ‖x‖ ^ 2) / (C * ‖x‖) := by field_simp [hC.ne', hnx.ne']
        _ ≤ ((C * ‖x‖) * ∫ e, orderGap Q P (θStar + x) e ∂μE) / (C * ‖x‖) :=
              div_le_div_of_nonneg_right hsq_le hCx.le
        _ = ∫ e, orderGap Q P (θStar + x) e ∂μE := by field_simp [hCx.ne']
    · have hint_undef : ∫ e, orderGap Q P (θStar + x) e ^ 2 ∂μE = 0 :=
        integral_undef fun h ↦ hmeas2 h.aestronglyMeasurable
      have hle0 : (μ₁ ^ 2 / 2) * ‖x‖ ^ 2 ≤ 0 := hint_undef ▸ h_sm x hxV hxr
      have hμ₁0 : μ₁ = 0 := by
        by_contra hne
        have hpos : 0 < (μ₁ ^ 2 / 2) * ‖x‖ ^ 2 := by positivity
        linarith
      simp only [hμ₁0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
        zero_mul]
      exact integral_nonneg fun _ ↦ orderGap_nonneg _ _ _ _

/-- Second-moment commutator Gramian coverage (local form): if `comm e` satisfies
`μ₁ ^ 2 * ‖x‖ ^ 2 ≤ ∫ e, ‖comm e x‖ ^ 2 ∂μE` (`0 < μ₁`) on `V` and
`|orderGap Q P (θStar + x) e - ‖comm e x‖| ≤ R e * ‖x‖ ^ 2` for `x ∈ V` with `‖x‖ ≤ r₀` (`0 < r₀`)
and `Integrable (fun e ↦ R e ^ 2) μE`, then there exists `r > 0` such that
`(μ₁ ^ 2 / 2) * ‖x‖ ^ 2 ≤ ∫ e, orderGap Q P (θStar + x) e ^ 2 ∂μE` for all `x ∈ V` with
`‖x‖ ≤ r`. -/
theorem second_moment_of_gramian_local {X F E : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup F]
    [MeasurableSpace E] (μE : Measure E)
    (Q : X → X) (P : E → X → X) (θStar : X) (comm : E → X → F)
    (V : Submodule ℝ X) {μ₁ r₀ : ℝ} (hμ₁ : 0 < μ₁) (hr₀ : 0 < r₀)
    (h_gram : ∀ x ∈ V, μ₁ ^ 2 * ‖x‖ ^ 2 ≤ ∫ e, ‖comm e x‖ ^ 2 ∂μE)
    (hcomm_int : ∀ x ∈ V, Integrable (fun e ↦ ‖comm e x‖ ^ 2) μE)
    (hogap_meas : ∀ x ∈ V, ‖x‖ ≤ r₀ →
      AEStronglyMeasurable (fun e ↦ orderGap Q P (θStar + x) e) μE)
    {R : E → ℝ} (hR_int : Integrable (fun e ↦ R e ^ 2) μE)
    (h_rem : ∀ x ∈ V, ‖x‖ ≤ r₀ →
      ∀ᵐ e ∂μE, |orderGap Q P (θStar + x) e - ‖comm e x‖| ≤ R e * ‖x‖ ^ 2) :
    ∃ r > 0, ∀ x ∈ V, ‖x‖ ≤ r →
      (μ₁ ^ 2 / 2) * ‖x‖ ^ 2 ≤ ∫ e, orderGap Q P (θStar + x) e ^ 2 ∂μE := by
  set R₂ : ℝ := ∫ e, R e ^ 2 ∂μE
  have hR₂0 : 0 ≤ R₂ := integral_nonneg fun _ ↦ sq_nonneg _
  have hR₂1 : 0 < R₂ + 1 := by linarith
  let r₁ : ℝ := Real.sqrt (μ₁ ^ 2 / (12 * (R₂ + 1)))
  have hr₁ : 0 < r₁ := Real.sqrt_pos.mpr (by positivity)
  refine ⟨min r₀ r₁, lt_min hr₀ hr₁, fun x hxV hxr ↦ ?_⟩
  have hxr₀ : ‖x‖ ≤ r₀ := hxr.trans (min_le_left _ _)
  have hxr₁ : ‖x‖ ≤ r₁ := hxr.trans (min_le_right _ _)
  have hint_lb : Integrable (fun e ↦ (3 / 4 : ℝ) * ‖comm e x‖ ^ 2 - 3 * R e ^ 2 * ‖x‖ ^ 4) μE :=
    ((hcomm_int x hxV).const_mul (3 / 4)).sub ((hR_int.const_mul 3).mul_const (‖x‖ ^ 4))
  have hint_ub : Integrable (fun e ↦ 2 * ‖comm e x‖ ^ 2 + 2 * R e ^ 2 * ‖x‖ ^ 4) μE :=
    ((hcomm_int x hxV).const_mul 2).add ((hR_int.const_mul 2).mul_const (‖x‖ ^ 4))
  have hogap_sq_int : Integrable (fun e ↦ orderGap Q P (θStar + x) e ^ 2) μE := by
    refine hint_ub.mono' ((hogap_meas x hxV hxr₀).pow 2) ?_
    filter_upwards [h_rem x hxV hxr₀] with e he
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    set a : ℝ := ‖comm e x‖
    set b : ℝ := R e * ‖x‖ ^ 2
    have hb0 : 0 ≤ b := by linarith [(abs_le.mp he).1, (abs_le.mp he).2]
    have hg : orderGap Q P (θStar + x) e ≤ a + b := by linarith [(abs_le.mp he).2]
    have hsq : orderGap Q P (θStar + x) e ^ 2 ≤ (a + b) ^ 2 :=
      sq_le_sq' (by linarith [orderGap_nonneg Q P (θStar + x) e, norm_nonneg (comm e x)]) hg
    have hab_sq : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by nlinarith [sq_nonneg (a - b)]
    calc
      orderGap Q P (θStar + x) e ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := hsq.trans hab_sq
      _ = 2 * ‖comm e x‖ ^ 2 + 2 * R e ^ 2 * ‖x‖ ^ 4 := by simp only [a, b]; ring
  have hpt_lb : ∀ᵐ e ∂μE,
      (3 / 4 : ℝ) * ‖comm e x‖ ^ 2 - 3 * R e ^ 2 * ‖x‖ ^ 4 ≤
        orderGap Q P (θStar + x) e ^ 2 := by
    filter_upwards [h_rem x hxV hxr₀] with e he
    set g : ℝ := orderGap Q P (θStar + x) e
    set a : ℝ := ‖comm e x‖
    set b : ℝ := R e * ‖x‖ ^ 2
    have hg0 : 0 ≤ g := orderGap_nonneg _ _ _ _
    have ha0 : 0 ≤ a := norm_nonneg _
    have hga : a - b ≤ g := by linarith [(abs_le.mp he).1]
    have hquad : (3 / 4 : ℝ) * a ^ 2 - 3 * b ^ 2 ≤ g ^ 2 := by
      by_cases hab : b ≤ a
      · have h1 : (a - b) ^ 2 ≤ g ^ 2 := sq_le_sq' (by linarith) hga
        have h2 : (3 / 4 : ℝ) * a ^ 2 - 3 * b ^ 2 ≤ (a - b) ^ 2 := by
          nlinarith [sq_nonneg ((1 / 2 : ℝ) * a - 2 * b)]
        exact h2.trans h1
      · have ha_lt_b : a < b := lt_of_not_ge hab
        have ha2_le_b2 : a ^ 2 ≤ b ^ 2 := by nlinarith
        nlinarith [sq_nonneg g, sq_nonneg b]
    calc
      (3 / 4 : ℝ) * ‖comm e x‖ ^ 2 - 3 * R e ^ 2 * ‖x‖ ^ 4
        = (3 / 4 : ℝ) * a ^ 2 - 3 * b ^ 2 := by simp only [a, b]; ring
      _ ≤ g ^ 2 := hquad
  have hint_mono :
      (3 / 4 : ℝ) * (∫ e, ‖comm e x‖ ^ 2 ∂μE) - 3 * R₂ * ‖x‖ ^ 4 ≤
        ∫ e, orderGap Q P (θStar + x) e ^ 2 ∂μE := by
    have h := integral_mono_ae hint_lb hogap_sq_int hpt_lb
    rw [integral_sub ((hcomm_int x hxV).const_mul (3 / 4))
      ((hR_int.const_mul 3).mul_const (‖x‖ ^ 4)),
      integral_const_mul, integral_mul_const, integral_const_mul] at h
    simpa only [R₂, mul_assoc] using h
  have hnx_sq : ‖x‖ ^ 2 ≤ μ₁ ^ 2 / (12 * (R₂ + 1)) := by
    calc
      ‖x‖ ^ 2 ≤ r₁ ^ 2 := sq_le_sq' (by linarith [norm_nonneg x]) hxr₁
      _ = μ₁ ^ 2 / (12 * (R₂ + 1)) := Real.sq_sqrt (by positivity)
  have hrem_le : 3 * R₂ * ‖x‖ ^ 2 ≤ (1 / 4 : ℝ) * μ₁ ^ 2 := by
    calc
      3 * R₂ * ‖x‖ ^ 2 ≤ 3 * R₂ * (μ₁ ^ 2 / (12 * (R₂ + 1))) :=
          mul_le_mul_of_nonneg_left hnx_sq (by positivity)
      _ ≤ 3 * (R₂ + 1) * (μ₁ ^ 2 / (12 * (R₂ + 1))) := by gcongr; linarith
      _ = (1 / 4 : ℝ) * μ₁ ^ 2 := by field_simp [hR₂1.ne']; norm_num
  have hrem_pow4 : 3 * R₂ * ‖x‖ ^ 4 ≤ (1 / 4 : ℝ) * μ₁ ^ 2 * ‖x‖ ^ 2 := by
    calc
      3 * R₂ * ‖x‖ ^ 4 = (3 * R₂ * ‖x‖ ^ 2) * ‖x‖ ^ 2 := by ring
      _ ≤ ((1 / 4 : ℝ) * μ₁ ^ 2) * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right hrem_le (sq_nonneg _)
      _ = (1 / 4 : ℝ) * μ₁ ^ 2 * ‖x‖ ^ 2 := by ring
  have hgram_x := h_gram x hxV
  linarith

/-- Second-moment commutator Gramian coverage: if `comm e` satisfies
`μ₁ ^ 2 * ‖x‖ ^ 2 ≤ ∫ e, ‖comm e x‖ ^ 2 ∂μE` (`0 < μ₁`) on `V` and
`|orderGap Q P (θStar + x) e - ‖comm e x‖| ≤ R e * ‖x‖ ^ 2` with `Integrable (fun e ↦ R e ^ 2) μE`,
then there exists `r > 0` such that
`(μ₁ ^ 2 / 2) * ‖x‖ ^ 2 ≤ ∫ e, orderGap Q P (θStar + x) e ^ 2 ∂μE` for all `x ∈ V` with
`‖x‖ ≤ r`. -/
theorem second_moment_of_gramian {X F E : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup F]
    [MeasurableSpace E] (μE : Measure E)
    (Q : X → X) (P : E → X → X) (θStar : X) (comm : E → X → F)
    (V : Submodule ℝ X) {μ₁ : ℝ} (hμ₁ : 0 < μ₁)
    (h_gram : ∀ x ∈ V, μ₁ ^ 2 * ‖x‖ ^ 2 ≤ ∫ e, ‖comm e x‖ ^ 2 ∂μE)
    (hcomm_int : ∀ x ∈ V, Integrable (fun e ↦ ‖comm e x‖ ^ 2) μE)
    (hogap_meas : ∀ x ∈ V, AEStronglyMeasurable (fun e ↦ orderGap Q P (θStar + x) e) μE)
    {R : E → ℝ} (hR_int : Integrable (fun e ↦ R e ^ 2) μE)
    (h_rem : ∀ x ∈ V, ∀ᵐ e ∂μE, |orderGap Q P (θStar + x) e - ‖comm e x‖| ≤ R e * ‖x‖ ^ 2) :
    ∃ r > 0, ∀ x ∈ V, ‖x‖ ≤ r →
      (μ₁ ^ 2 / 2) * ‖x‖ ^ 2 ≤ ∫ e, orderGap Q P (θStar + x) e ^ 2 ∂μE :=
  second_moment_of_gramian_local μE Q P θStar comm V hμ₁ one_pos h_gram hcomm_int
    (fun x hx _ ↦ hogap_meas x hx) hR_int (fun x hx _ ↦ h_rem x hx)

end LocalNondegeneracy

/-! ### Section 4.3: Effective Equilibrium and Noisy Local Sensitivity -/

section EffectiveEquilibrium

/-- Expected one-step dynamics map `T(θ) = ∫ e, Q (P e θ) ∂μE`. -/
noncomputable def expectedStepMap {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace E] (Q : X → X) (P : E → X → X) (μE : Measure E) (θ : X) : X :=
  ∫ e, Q (P e θ) ∂μE

/-- Definitional unfolding of `expectedStepMap`. -/
theorem expectedStepMap_def {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace E] (Q : X → X) (P : E → X → X) (μE : Measure E) (θ : X) :
    expectedStepMap Q P μE θ = ∫ e, Q (P e θ) ∂μE :=
  rfl

private lemma integrable_consolidation_expansion {X E : Type*}
    [NormedAddCommGroup X]
    [MeasurableSpace E] (μE : Measure E) [IsFiniteMeasure μE]
    (Q : X → X) (P : E → X → X) {ρ L : ℝ} (hρ0 : 0 ≤ ρ)
    (hQ : ∀ θ₁ θ₂, ‖Q θ₁ - Q θ₂‖ ≤ ρ * ‖θ₁ - θ₂‖)
    (hP : ∀ e θ₁ θ₂, ‖P e θ₁ - P e θ₂‖ ≤ L * ‖θ₁ - θ₂‖)
    (hP_meas : ∀ θ, AEStronglyMeasurable (fun e ↦ P e θ) μE)
    (hP0_int : Integrable (fun e ↦ P e 0) μE) (θ : X) :
    Integrable (fun e ↦ Q (P e θ)) μE := by
  have hQ_cont : Continuous Q :=
    (LipschitzWith.of_dist_le_mul (K := ⟨ρ, hρ0⟩) fun a b ↦ by
      rw [dist_eq_norm, dist_eq_norm]; exact hQ a b).continuous
  have hmeas : AEStronglyMeasurable (fun e ↦ Q (P e θ)) μE :=
    hQ_cont.comp_aestronglyMeasurable (hP_meas θ)
  have hdom : Integrable (fun e ↦ ρ * ‖P e 0‖ + (ρ * L * ‖θ‖ + ‖Q 0‖)) μE :=
    (hP0_int.norm.const_mul ρ).add (integrable_const _)
  refine hdom.mono' hmeas (Eventually.of_forall fun e ↦ ?_)
  calc
    ‖Q (P e θ)‖ = ‖(Q (P e θ) - Q 0) + Q 0‖ := by rw [sub_add_cancel]
    _ ≤ ‖Q (P e θ) - Q 0‖ + ‖Q 0‖ := norm_add_le _ _
    _ ≤ ρ * ‖P e θ - 0‖ + ‖Q 0‖ := add_le_add_left (hQ _ _) _
    _ = ρ * ‖(P e θ - P e 0) + P e 0‖ + ‖Q 0‖ := by rw [sub_zero, sub_add_cancel]
    _ ≤ ρ * (‖P e θ - P e 0‖ + ‖P e 0‖) + ‖Q 0‖ := by gcongr; exact norm_add_le _ _
    _ ≤ ρ * (L * ‖θ - 0‖ + ‖P e 0‖) + ‖Q 0‖ := by gcongr; exact hP e θ 0
    _ = ρ * ‖P e 0‖ + (ρ * L * ‖θ‖ + ‖Q 0‖) := by rw [sub_zero]; ring

private lemma integrable_expansion_at {X E : Type*}
    [NormedAddCommGroup X]
    [MeasurableSpace E] (μE : Measure E) [IsFiniteMeasure μE]
    (P : E → X → X) {L : ℝ}
    (hP : ∀ e θ₁ θ₂, ‖P e θ₁ - P e θ₂‖ ≤ L * ‖θ₁ - θ₂‖)
    (hP_meas : ∀ θ, AEStronglyMeasurable (fun e ↦ P e θ) μE)
    (hP0_int : Integrable (fun e ↦ P e 0) μE) (θ : X) :
    Integrable (fun e ↦ P e θ) μE := by
  have hdom : Integrable (fun e ↦ ‖P e 0‖ + L * ‖θ‖) μE :=
    hP0_int.norm.add (integrable_const _)
  refine hdom.mono' (hP_meas θ) (Eventually.of_forall fun e ↦ ?_)
  calc
    ‖P e θ‖ = ‖(P e θ - P e 0) + P e 0‖ := by rw [sub_add_cancel]
    _ ≤ ‖P e θ - P e 0‖ + ‖P e 0‖ := norm_add_le _ _
    _ ≤ L * ‖θ - 0‖ + ‖P e 0‖ := add_le_add_left (hP e θ 0) _
    _ = ‖P e 0‖ + L * ‖θ‖ := by rw [sub_zero]; ring

/-- Global Lipschitz bound for `expectedStepMap`:
`‖expectedStepMap Q P μE θ₁ - expectedStepMap Q P μE θ₂‖ ≤ (ρ * L) * ‖θ₁ - θ₂‖`. -/
theorem norm_expectedStepMap_sub_le {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace E] (μE : Measure E) [IsProbabilityMeasure μE]
    (Q : X → X) (P : E → X → X)
    {ρ L : ℝ} (hρ0 : 0 ≤ ρ)
    (hQ : ∀ θ₁ θ₂, ‖Q θ₁ - Q θ₂‖ ≤ ρ * ‖θ₁ - θ₂‖)
    (hP : ∀ e θ₁ θ₂, ‖P e θ₁ - P e θ₂‖ ≤ L * ‖θ₁ - θ₂‖)
    (hP_meas : ∀ θ, AEStronglyMeasurable (fun e ↦ P e θ) μE)
    (hP0_int : Integrable (fun e ↦ P e 0) μE) (θ₁ θ₂ : X) :
    ‖expectedStepMap Q P μE θ₁ - expectedStepMap Q P μE θ₂‖ ≤ (ρ * L) * ‖θ₁ - θ₂‖ := by
  have hint₁ := integrable_consolidation_expansion μE Q P hρ0 hQ hP hP_meas hP0_int θ₁
  have hint₂ := integrable_consolidation_expansion μE Q P hρ0 hQ hP hP_meas hP0_int θ₂
  rw [expectedStepMap_def, expectedStepMap_def, ← integral_sub hint₁ hint₂]
  calc
    ‖∫ e, (Q (P e θ₁) - Q (P e θ₂)) ∂μE‖
      ≤ ∫ e, ‖Q (P e θ₁) - Q (P e θ₂)‖ ∂μE := norm_integral_le_integral_norm _
    _ ≤ ∫ _ : E, (ρ * L) * ‖θ₁ - θ₂‖ ∂μE := by
        refine integral_mono (hint₁.sub hint₂).norm (integrable_const _) fun e ↦ ?_
        calc
          ‖Q (P e θ₁) - Q (P e θ₂)‖ ≤ ρ * ‖P e θ₁ - P e θ₂‖ := hQ _ _
          _ ≤ ρ * (L * ‖θ₁ - θ₂‖) := mul_le_mul_of_nonneg_left (hP e θ₁ θ₂) hρ0
          _ = (ρ * L) * ‖θ₁ - θ₂‖ := by ring
    _ = (ρ * L) * ‖θ₁ - θ₂‖ := by simp

/-- Contraction of the expected step map: under `0 ≤ ρ`, `0 ≤ L`, `ρ * L < 1`,
`expectedStepMap Q P μE` is `ContractingWith` of rate `ρ * L`. -/
theorem expectedStepMap_lipschitz {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace E] (μE : Measure E) [IsProbabilityMeasure μE]
    (Q : X → X) (P : E → X → X)
    {ρ L : ℝ} (hρ0 : 0 ≤ ρ) (hL0 : 0 ≤ L) (hγ1 : ρ * L < 1)
    (hQ : ∀ θ₁ θ₂, ‖Q θ₁ - Q θ₂‖ ≤ ρ * ‖θ₁ - θ₂‖)
    (hP : ∀ e θ₁ θ₂, ‖P e θ₁ - P e θ₂‖ ≤ L * ‖θ₁ - θ₂‖)
    (hP_meas : ∀ θ, AEStronglyMeasurable (fun e ↦ P e θ) μE)
    (hP0_int : Integrable (fun e ↦ P e 0) μE) :
    ContractingWith ⟨ρ * L, mul_nonneg hρ0 hL0⟩ (expectedStepMap Q P μE) :=
  contractingWith_of_norm_le (expectedStepMap Q P μE) (mul_nonneg hρ0 hL0) hγ1
    (norm_expectedStepMap_sub_le μE Q P hρ0 hQ hP hP_meas hP0_int)

/-- Effective equilibrium: the unique fixed point `θStarInf` of `expectedStepMap Q P μE` on a
Banach space `X` when `ρ * L < 1`. -/
noncomputable def effectiveEquilibrium {X E : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [MeasurableSpace E] (μE : Measure E) [IsProbabilityMeasure μE]
    (Q : X → X) (P : E → X → X)
    {ρ L : ℝ} (hρ0 : 0 ≤ ρ) (hL0 : 0 ≤ L) (hγ1 : ρ * L < 1)
    (hQ : ∀ θ₁ θ₂, ‖Q θ₁ - Q θ₂‖ ≤ ρ * ‖θ₁ - θ₂‖)
    (hP : ∀ e θ₁ θ₂, ‖P e θ₁ - P e θ₂‖ ≤ L * ‖θ₁ - θ₂‖)
    (hP_meas : ∀ θ, AEStronglyMeasurable (fun e ↦ P e θ) μE)
    (hP0_int : Integrable (fun e ↦ P e 0) μE) : X :=
  (expectedStepMap_lipschitz μE Q P hρ0 hL0 hγ1 hQ hP hP_meas hP0_int).fixedPoint
    (expectedStepMap Q P μE)

/-- Definitional unfolding of `effectiveEquilibrium`. -/
theorem effectiveEquilibrium_def {X E : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [MeasurableSpace E] (μE : Measure E) [IsProbabilityMeasure μE]
    (Q : X → X) (P : E → X → X)
    {ρ L : ℝ} (hρ0 : 0 ≤ ρ) (hL0 : 0 ≤ L) (hγ1 : ρ * L < 1)
    (hQ : ∀ θ₁ θ₂, ‖Q θ₁ - Q θ₂‖ ≤ ρ * ‖θ₁ - θ₂‖)
    (hP : ∀ e θ₁ θ₂, ‖P e θ₁ - P e θ₂‖ ≤ L * ‖θ₁ - θ₂‖)
    (hP_meas : ∀ θ, AEStronglyMeasurable (fun e ↦ P e θ) μE)
    (hP0_int : Integrable (fun e ↦ P e 0) μE) :
    effectiveEquilibrium μE Q P hρ0 hL0 hγ1 hQ hP hP_meas hP0_int =
      (expectedStepMap_lipschitz μE Q P hρ0 hL0 hγ1 hQ hP hP_meas hP0_int).fixedPoint
        (expectedStepMap Q P μE) :=
  rfl

/-- Fixed-point equation `expectedStepMap Q P μE θStarInf = θStarInf` for `effectiveEquilibrium`.
-/
theorem effectiveEquilibrium_eq {X E : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [MeasurableSpace E] (μE : Measure E) [IsProbabilityMeasure μE]
    (Q : X → X) (P : E → X → X)
    {ρ L : ℝ} (hρ0 : 0 ≤ ρ) (hL0 : 0 ≤ L) (hγ1 : ρ * L < 1)
    (hQ : ∀ θ₁ θ₂, ‖Q θ₁ - Q θ₂‖ ≤ ρ * ‖θ₁ - θ₂‖)
    (hP : ∀ e θ₁ θ₂, ‖P e θ₁ - P e θ₂‖ ≤ L * ‖θ₁ - θ₂‖)
    (hP_meas : ∀ θ, AEStronglyMeasurable (fun e ↦ P e θ) μE)
    (hP0_int : Integrable (fun e ↦ P e 0) μE) :
    expectedStepMap Q P μE
        (effectiveEquilibrium μE Q P hρ0 hL0 hγ1 hQ hP hP_meas hP0_int) =
      effectiveEquilibrium μE Q P hρ0 hL0 hγ1 hQ hP hP_meas hP0_int :=
  (expectedStepMap_lipschitz μE Q P hρ0 hL0 hγ1 hQ hP hP_meas hP0_int).fixedPoint_isFixedPt

/-- Any fixed point of `expectedStepMap Q P μE` coincides with `effectiveEquilibrium`. -/
theorem effectiveEquilibrium_unique {X E : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [MeasurableSpace E] (μE : Measure E) [IsProbabilityMeasure μE]
    (Q : X → X) (P : E → X → X)
    {ρ L : ℝ} (hρ0 : 0 ≤ ρ) (hL0 : 0 ≤ L) (hγ1 : ρ * L < 1)
    (hQ : ∀ θ₁ θ₂, ‖Q θ₁ - Q θ₂‖ ≤ ρ * ‖θ₁ - θ₂‖)
    (hP : ∀ e θ₁ θ₂, ‖P e θ₁ - P e θ₂‖ ≤ L * ‖θ₁ - θ₂‖)
    (hP_meas : ∀ θ, AEStronglyMeasurable (fun e ↦ P e θ) μE)
    (hP0_int : Integrable (fun e ↦ P e 0) μE)
    {θ : X} (hθ : expectedStepMap Q P μE θ = θ) :
    θ = effectiveEquilibrium μE Q P hρ0 hL0 hγ1 hQ hP hP_meas hP0_int :=
  (expectedStepMap_lipschitz μE Q P hρ0 hL0 hγ1 hQ hP hP_meas hP0_int).fixedPoint_unique hθ

/-- Existence and uniqueness of the effective equilibrium: under `ρ * L < 1`,
`expectedStepMap Q P μE` admits a unique fixed point in `X`. -/
theorem existsUnique_effectiveEquilibrium {X E : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [MeasurableSpace E] (μE : Measure E) [IsProbabilityMeasure μE]
    (Q : X → X) (P : E → X → X)
    {ρ L : ℝ} (hρ0 : 0 ≤ ρ) (hL0 : 0 ≤ L) (hγ1 : ρ * L < 1)
    (hQ : ∀ θ₁ θ₂, ‖Q θ₁ - Q θ₂‖ ≤ ρ * ‖θ₁ - θ₂‖)
    (hP : ∀ e θ₁ θ₂, ‖P e θ₁ - P e θ₂‖ ≤ L * ‖θ₁ - θ₂‖)
    (hP_meas : ∀ θ, AEStronglyMeasurable (fun e ↦ P e θ) μE)
    (hP0_int : Integrable (fun e ↦ P e 0) μE) :
    ∃! θStarInf : X, expectedStepMap Q P μE θStarInf = θStarInf :=
  ⟨effectiveEquilibrium μE Q P hρ0 hL0 hγ1 hQ hP hP_meas hP0_int,
    effectiveEquilibrium_eq μE Q P hρ0 hL0 hγ1 hQ hP hP_meas hP0_int,
    fun _ hθ ↦ effectiveEquilibrium_unique μE Q P hρ0 hL0 hγ1 hQ hP hP_meas hP0_int hθ⟩

/-- Noiseless coincidence of the effective equilibrium: in the noiseless regime
(`Q θStar = θStar` and `P e θStar = θStar` a.e.), `effectiveEquilibrium` equals `θStar`. -/
theorem effectiveEquilibrium_eq_of_noiseless {X E : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [MeasurableSpace E] (μE : Measure E) [IsProbabilityMeasure μE]
    (Q : X → X) (P : E → X → X)
    {ρ L : ℝ} (hρ0 : 0 ≤ ρ) (hL0 : 0 ≤ L) (hγ1 : ρ * L < 1)
    (hQ : ∀ θ₁ θ₂, ‖Q θ₁ - Q θ₂‖ ≤ ρ * ‖θ₁ - θ₂‖)
    (hP : ∀ e θ₁ θ₂, ‖P e θ₁ - P e θ₂‖ ≤ L * ‖θ₁ - θ₂‖)
    (hP_meas : ∀ θ, AEStronglyMeasurable (fun e ↦ P e θ) μE)
    (hP0_int : Integrable (fun e ↦ P e 0) μE)
    {θStar : X} (hQ_fix : Q θStar = θStar) (hP_fix : ∀ᵐ e ∂μE, P e θStar = θStar) :
    effectiveEquilibrium μE Q P hρ0 hL0 hγ1 hQ hP hP_meas hP0_int = θStar := by
  have hfix : expectedStepMap Q P μE θStar = θStar := by
    rw [expectedStepMap_def]
    have hae : (fun e ↦ Q (P e θStar)) =ᵐ[μE] fun _ ↦ θStar :=
      hP_fix.mono fun e (he : P e θStar = θStar) ↦ by dsimp only; rw [he, hQ_fix]
    rw [integral_congr_ae hae, integral_const]
    simp
  exact (effectiveEquilibrium_unique μE Q P hρ0 hL0 hγ1 hQ hP hP_meas hP0_int hfix).symm

/-- Noisy local order-gap sensitivity at an effective equilibrium:
let `θStarInf` satisfy `expectedStepMap Q P μE θStarInf = θStarInf` and define the residual
noise level `σInf := ∫ e, ‖P e θStarInf - θStarInf‖ ∂μE`. Under global Lipschitz bounds (`ρ`, `L`),
local `C²` regularity around `θStarInf` with dominated second derivatives, and lower bound
`∀ x ∈ V, μ₀Inf * ‖x‖ ≤ ‖expectedCommutatorJacobian Q P θStarInf μE ... x‖` (`0 < μ₀Inf`), there
exist `rInf > 0` and `CInf > 0` such that for all `θ` with `θ - θStarInf ∈ V` and
`‖θ - θStarInf‖ ≤ rInf`,
`∫ e, orderGap Q P θ e ∂μE ≥ (μ₀Inf / 2) * ‖θ - θStarInf‖ - CInf * σInf`,
and on the annulus `4 * CInf * σInf / μ₀Inf ≤ ‖θ - θStarInf‖ ≤ rInf`,
`∫ e, orderGap Q P θ e ∂μE ≥ (μ₀Inf / 4) * ‖θ - θStarInf‖`. -/
theorem noisy_local_orderGap_sensitivity {X E : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [MeasurableSpace E] (μE : Measure E) [IsProbabilityMeasure μE]
    (Q : X → X) (P : E → X → X) (θStarInf : X)
    (h_fix : expectedStepMap Q P μE θStarInf = θStarInf)
    {ρ L : ℝ} (hρ0 : 0 ≤ ρ) (hL0 : 0 ≤ L)
    (hQ : ∀ θ₁ θ₂, ‖Q θ₁ - Q θ₂‖ ≤ ρ * ‖θ₁ - θ₂‖)
    (hP : ∀ e θ₁ θ₂, ‖P e θ₁ - P e θ₂‖ ≤ L * ‖θ₁ - θ₂‖)
    {δ MQ : ℝ} (hδ : 0 < δ)
    (hQ_c2 : ContDiffOn ℝ 2 Q (Metric.ball θStarInf δ))
    (hQ_hess : ∀ z ∈ Metric.ball θStarInf δ, ‖fderiv ℝ (fderiv ℝ Q) z‖ ≤ MQ)
    {MP : E → ℝ} (hMP_int : Integrable MP μE)
    (hP_c2 : ∀ᵐ e ∂μE, ContDiffOn ℝ 2 (P e) (Metric.ball θStarInf δ))
    (hP_hess : ∀ᵐ e ∂μE, ∀ z ∈ Metric.ball θStarInf δ, ‖fderiv ℝ (fderiv ℝ (P e)) z‖ ≤ MP e)
    (hP_meas : ∀ y, AEStronglyMeasurable (fun e ↦ P e y) μE)
    (hP0_int : Integrable (fun e ↦ P e 0) μE)
    (V : Submodule ℝ X) {μ₀Inf : ℝ} (hμ₀Inf : 0 < μ₀Inf)
    (hcomm : ∀ x ∈ V, μ₀Inf * ‖x‖ ≤
      ‖expectedCommutatorJacobian Q P θStarInf μE
        (integrable_commutatorJacobian_apply hρ0 hL0 hQ hP
          (ae_differentiableAt_of_ae_contDiffOn hδ hP_c2) hP_meas)
        (exists_norm_integral_commutatorJacobian_le hρ0 hL0 hQ hP
          (ae_differentiableAt_of_ae_contDiffOn hδ hP_c2) hP_meas) x‖) :
    ∃ rInf > 0, ∃ CInf > 0,
      (∀ θ : X, θ - θStarInf ∈ V → ‖θ - θStarInf‖ ≤ rInf →
        (μ₀Inf / 2) * ‖θ - θStarInf‖ -
          CInf * (∫ e, ‖P e θStarInf - θStarInf‖ ∂μE) ≤
        ∫ e, orderGap Q P θ e ∂μE) ∧
      (∀ θ : X, θ - θStarInf ∈ V →
        4 * CInf * (∫ e, ‖P e θStarInf - θStarInf‖ ∂μE) / μ₀Inf ≤ ‖θ - θStarInf‖ →
        ‖θ - θStarInf‖ ≤ rInf →
        (μ₀Inf / 4) * ‖θ - θStarInf‖ ≤ ∫ e, orderGap Q P θ e ∂μE) := by
  have hP_diff := ae_differentiableAt_of_ae_contDiffOn hδ hP_c2
  have h_int := integrable_commutatorJacobian_apply hρ0 hL0 hQ hP hP_diff hP_meas
  have h_bound := exists_norm_integral_commutatorJacobian_le hρ0 hL0 hQ hP hP_diff hP_meas
  have hMQ0 : 0 ≤ MQ := (norm_nonneg _).trans (hQ_hess θStarInf (Metric.mem_ball_self hδ))
  have hMP0 : ∀ᵐ e ∂μE, 0 ≤ MP e :=
    hP_hess.mono fun e he ↦ (norm_nonneg _).trans (he θStarInf (Metric.mem_ball_self hδ))
  set MPbar : ℝ := ∫ e, MP e ∂μE
  have hMPbar0 : 0 ≤ MPbar := integral_nonneg_of_ae hMP0
  let R : E → ℝ := fun e ↦ (MQ * (L ^ 2 + L) + MP e * (ρ ^ 2 + ρ)) / 2
  obtain ⟨hR_int, hRbar0⟩ := integrable_quadRem_and_nonneg μE hMQ0 hρ0 hL0 hMP_int hMP0
  set Rbar : ℝ := ∫ e, R e ∂μE
  have h1ρL : 0 < 1 + ρ + L := by linarith
  have hRbar1 : 0 < Rbar + 1 := by linarith
  set rInf : ℝ := min (δ / (4 * (1 + ρ + L))) (μ₀Inf / (2 * (Rbar + 1)))
  have hrInf : 0 < rInf := by positivity
  set CInf : ℝ :=
    1 + ρ + MQ * L * rInf + 4 * ρ * L * rInf / δ +
      (1 + L) * ρ + MPbar * ρ ^ 2 * rInf + μ₀Inf * rInf * ρ / δ
  have hCInf : 0 < CInf := by
    have : 0 ≤ MQ * L * rInf + 4 * ρ * L * rInf / δ + (1 + L) * ρ +
        MPbar * ρ ^ 2 * rInf + μ₀Inf * rInf * ρ / δ := by positivity
    linarith
  set σInf : ℝ := ∫ e, ‖P e θStarInf - θStarInf‖ ∂μE
  have hσInf0 : 0 ≤ σInf := integral_nonneg fun _ ↦ norm_nonneg _
  have hball : ∀ θ : X, θ - θStarInf ∈ V → ‖θ - θStarInf‖ ≤ rInf →
      (μ₀Inf / 2) * ‖θ - θStarInf‖ - CInf * σInf ≤ ∫ e, orderGap Q P θ e ∂μE := by
    intro θ hxV hxr
    set x : X := θ - θStarInf
    have hθ_eq : θ = θStarInf + x := (add_sub_cancel θStarInf θ).symm
    by_cases hσ_large : δ / 2 < ρ * σInf
    · have hρ_pos : 0 < ρ := by
        by_contra hle
        have hρ_eq : ρ = 0 := le_antisymm (not_lt.mp hle) hρ0
        rw [hρ_eq, zero_mul] at hσ_large
        linarith [half_pos hδ]
      have hC_ge : μ₀Inf * rInf * ρ / δ ≤ CInf := by
        have : 0 ≤ MQ * L * rInf + 4 * ρ * L * rInf / δ + (1 + L) * ρ +
            MPbar * ρ ^ 2 * rInf := by positivity
        linarith
      have hCσ_ge : (μ₀Inf / 2) * ‖x‖ ≤ CInf * σInf := by
        calc
          (μ₀Inf / 2) * ‖x‖ ≤ (μ₀Inf / 2) * rInf := mul_le_mul_of_nonneg_left hxr (by positivity)
          _ = (μ₀Inf * rInf * ρ / δ) * (δ / (2 * ρ)) := by field_simp [hδ.ne', hρ_pos.ne']
          _ ≤ CInf * σInf := by
              refine mul_le_mul hC_ge ?_ (by positivity) hCInf.le
              rw [div_le_iff₀ (by positivity)]; linarith
      have hint_nn : (0 : ℝ) ≤ ∫ e, orderGap Q P θ e ∂μE :=
        integral_nonneg fun _ ↦ orderGap_nonneg _ _ _ _
      linarith
    · have hρσ_le : ρ * σInf ≤ δ / 2 := not_lt.mp hσ_large
      have hP_inf_int : Integrable (fun e ↦ P e θStarInf) μE :=
        integrable_expansion_at μE P hP hP_meas hP0_int θStarInf
      have hW_int : Integrable (fun e ↦ ‖P e θStarInf - θStarInf‖) μE :=
        (hP_inf_int.sub (integrable_const θStarInf)).norm
      have hQP_int : Integrable (fun e ↦ Q (P e θStarInf)) μE :=
        integrable_consolidation_expansion μE Q P hρ0 hQ hP hP_meas hP0_int θStarInf
      have hqInf_sub : ‖Q θStarInf - θStarInf‖ ≤ ρ * σInf := by
        have hsub : Q θStarInf - θStarInf = ∫ e, (Q θStarInf - Q (P e θStarInf)) ∂μE := by
          rw [integral_sub (integrable_const _) hQP_int, integral_const,
            ← expectedStepMap_def, h_fix]
          simp
        have hW_rev : Integrable (fun e ↦ ρ * ‖θStarInf - P e θStarInf‖) μE := by
          simpa only [norm_sub_rev] using hW_int.const_mul ρ
        rw [hsub]
        calc
          ‖∫ e, (Q θStarInf - Q (P e θStarInf)) ∂μE‖
            ≤ ∫ e, ‖Q θStarInf - Q (P e θStarInf)‖ ∂μE := norm_integral_le_integral_norm _
          _ ≤ ∫ e, ρ * ‖θStarInf - P e θStarInf‖ ∂μE :=
              integral_mono ((integrable_const _).sub hQP_int).norm hW_rev fun e ↦ hQ _ _
          _ = ρ * σInf := by
              simp_rw [norm_sub_rev θStarInf (P _ θStarInf)]
              exact integral_const_mul ρ _
      have hqInf_half : ‖Q θStarInf - θStarInf‖ ≤ δ / 2 := hqInf_sub.trans hρσ_le
      have hx_ball : ‖x‖ < δ / (2 * (1 + ρ + L)) :=
        (hxr.trans (min_le_left _ _)).trans_lt
          (div_lt_div_of_pos_left hδ (by positivity) (by linarith))
      have hogap_int : Integrable (fun e ↦ orderGap Q P θ e) μE :=
        integrable_orderGap_of_integrable μE Q P θStarInf hρ0 hL0 hQ hP hP_meas hW_int θ
      let K₁ : ℝ := 1 + ρ + MQ * L * rInf + 4 * ρ * L * rInf / δ
      let K₂ : E → ℝ := fun e ↦ (1 + L) * ρ + MP e * ρ ^ 2 * rInf
      have hK₁0 : 0 ≤ K₁ := by positivity
      have hK₂0 : ∀ᵐ e ∂μE, 0 ≤ K₂ e := hMP0.mono fun e he ↦ by dsimp only [K₂]; positivity
      have hpt : ∀ᵐ e ∂μE,
          ‖commutatorJacobian (fderiv ℝ Q θStarInf) (fderiv ℝ (P e) θStarInf) x‖ -
              R e * ‖x‖ ^ 2 - K₁ * ‖P e θStarInf - θStarInf‖ - K₂ e * σInf ≤
            orderGap Q P θ e := by
        filter_upwards [hP_c2, hP_hess, hMP0] with e he_c2 he_hess hMPe
        rw [hθ_eq, orderGap_eq_norm]
        set comm_ex := commutatorJacobian (fderiv ℝ Q θStarInf) (fderiv ℝ (P e) θStarInf) x
        set we := ‖P e θStarInf - θStarInf‖
        by_cases he_small : we ≤ δ / 2
        · have hbound_e := pointwise_taylor_commutator_bound Q (P e) θStarInf hρ0 hL0 hδ
            hQ (hP e) hQ_c2 hQ_hess he_c2 he_hess hqInf_half he_small hx_ball
          have h1 : (1 + ρ + MQ * L * ‖x‖) * we ≤ K₁ * we := by
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            dsimp only [K₁]
            have hMQx : MQ * L * ‖x‖ ≤ MQ * L * rInf :=
              mul_le_mul_of_nonneg_left hxr (mul_nonneg hMQ0 hL0)
            linarith [show 0 ≤ 4 * ρ * L * rInf / δ by positivity]
          have h2 : (1 + L + MP e * ρ * ‖x‖) * ‖Q θStarInf - θStarInf‖ ≤ K₂ e * σInf := by
            calc
              (1 + L + MP e * ρ * ‖x‖) * ‖Q θStarInf - θStarInf‖
                ≤ (1 + L + MP e * ρ * rInf) * (ρ * σInf) := by
                    refine mul_le_mul ?_ hqInf_sub (norm_nonneg _) (by positivity)
                    gcongr
              _ = K₂ e * σInf := by dsimp only [K₂]; ring
          dsimp only [R, comm_ex, we] at hbound_e ⊢
          linarith
        · have he_large : δ / 2 < we := lt_of_not_ge he_small
          have hwe_ge : 1 ≤ (2 / δ) * we := by
            have h1 : 1 < (2 / δ) * we := by
              calc
                (1 : ℝ) = (2 / δ) * (δ / 2) := by field_simp [hδ.ne']
                _ < (2 / δ) * we := mul_lt_mul_of_pos_left he_large (by positivity)
            exact h1.le
          have hA : ‖fderiv ℝ Q θStarInf‖ ≤ ρ := norm_fderiv_le_of_lipschitz hρ0 hQ θStarInf
          have hB : ‖fderiv ℝ (P e) θStarInf‖ ≤ L :=
            norm_fderiv_le_of_lipschitz hL0 (hP e) θStarInf
          have hcomm_le : ‖comm_ex‖ ≤ K₁ * we := by
            calc
              ‖comm_ex‖
                ≤ ‖commutatorJacobian (fderiv ℝ Q θStarInf) (fderiv ℝ (P e) θStarInf)‖ * ‖x‖ :=
                    ContinuousLinearMap.le_opNorm _ x
              _ ≤ (2 * ‖fderiv ℝ Q θStarInf‖ * ‖fderiv ℝ (P e) θStarInf‖) * ‖x‖ :=
                    mul_le_mul_of_nonneg_right (norm_commutatorJacobian_le _ _) (norm_nonneg x)
              _ ≤ (2 * ρ * L) * rInf := by gcongr
              _ = (2 * ρ * L * rInf) * 1 := by ring
              _ ≤ (2 * ρ * L * rInf) * ((2 / δ) * we) :=
                    mul_le_mul_of_nonneg_left hwe_ge (by positivity)
              _ = (4 * ρ * L * rInf / δ) * we := by ring
              _ ≤ K₁ * we := by
                    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
                    dsimp only [K₁]
                    linarith [show 0 ≤ MQ * L * rInf by positivity]
          have hRx2 : 0 ≤ R e * ‖x‖ ^ 2 := by dsimp only [R]; positivity
          have hK₂σ : 0 ≤ K₂ e * σInf := by dsimp only [K₂]; positivity
          have hogap_nn : 0 ≤ ‖Q (P e (θStarInf + x)) - P e (Q (θStarInf + x))‖ :=
            norm_nonneg _
          linarith
      have hK₂_int0 : Integrable K₂ μE :=
        ((integrable_const ((1 + L) * ρ)).add (hMP_int.mul_const (ρ ^ 2 * rInf))).congr
          (Eventually.of_forall fun e ↦ by simp only [K₂, Pi.add_apply]; ring)
      have hK₂_int : Integrable (fun e ↦ K₂ e * σInf) μE := hK₂_int0.mul_const σInf
      have h_lhs_int : Integrable
          (fun e ↦ ‖commutatorJacobian (fderiv ℝ Q θStarInf) (fderiv ℝ (P e) θStarInf) x‖ -
            R e * ‖x‖ ^ 2 - K₁ * ‖P e θStarInf - θStarInf‖ - K₂ e * σInf) μE :=
        (((h_int x).norm.sub (hR_int.mul_const _)).sub (hW_int.const_mul K₁)).sub hK₂_int
      have hint_mono := integral_mono_ae h_lhs_int hogap_int hpt
      have hint_eq1 : (∫ e, (‖commutatorJacobian (fderiv ℝ Q θStarInf)
          (fderiv ℝ (P e) θStarInf) x‖ - R e * ‖x‖ ^ 2 - K₁ * ‖P e θStarInf - θStarInf‖ -
          K₂ e * σInf) ∂μE) =
          (∫ e, (‖commutatorJacobian (fderiv ℝ Q θStarInf) (fderiv ℝ (P e) θStarInf) x‖ -
            R e * ‖x‖ ^ 2 - K₁ * ‖P e θStarInf - θStarInf‖) ∂μE) -
            (∫ e, K₂ e ∂μE) * σInf := by
        have h1 : Integrable (fun e ↦ ‖commutatorJacobian (fderiv ℝ Q θStarInf)
            (fderiv ℝ (P e) θStarInf) x‖ - R e * ‖x‖ ^ 2 -
            K₁ * ‖P e θStarInf - θStarInf‖) μE :=
          ((h_int x).norm.sub (hR_int.mul_const _)).sub (hW_int.const_mul K₁)
        rw [integral_sub h1 hK₂_int, integral_mul_const]
      have hint_eq2 : (∫ e, (‖commutatorJacobian (fderiv ℝ Q θStarInf)
          (fderiv ℝ (P e) θStarInf) x‖ - R e * ‖x‖ ^ 2 -
          K₁ * ‖P e θStarInf - θStarInf‖) ∂μE) =
          (∫ e, (‖commutatorJacobian (fderiv ℝ Q θStarInf) (fderiv ℝ (P e) θStarInf) x‖ -
            R e * ‖x‖ ^ 2) ∂μE) - K₁ * σInf := by
        have h1 : Integrable (fun e ↦ ‖commutatorJacobian (fderiv ℝ Q θStarInf)
            (fderiv ℝ (P e) θStarInf) x‖ - R e * ‖x‖ ^ 2) μE :=
          (h_int x).norm.sub (hR_int.mul_const _)
        rw [integral_sub h1 (hW_int.const_mul K₁), integral_const_mul]
      have hint_eq3 : (∫ e, (‖commutatorJacobian (fderiv ℝ Q θStarInf)
          (fderiv ℝ (P e) θStarInf) x‖ - R e * ‖x‖ ^ 2) ∂μE) =
          (∫ e, ‖commutatorJacobian (fderiv ℝ Q θStarInf) (fderiv ℝ (P e) θStarInf) x‖ ∂μE) -
            Rbar * ‖x‖ ^ 2 := by
        rw [integral_sub (h_int x).norm (hR_int.mul_const _), integral_mul_const]
      have hK₂_int_val : ∫ e, K₂ e ∂μE = (1 + L) * ρ + MPbar * ρ ^ 2 * rInf := by
        have h1 : (∫ e, K₂ e ∂μE) = ∫ e, ((1 + L) * ρ + MP e * (ρ ^ 2 * rInf)) ∂μE := by
          refine integral_congr_ae (Eventually.of_forall fun e ↦ ?_)
          dsimp only [K₂]; ring
        rw [h1, integral_add (integrable_const _) (hMP_int.mul_const _),
          integral_const, integral_mul_const]
        simp [MPbar, mul_assoc]
      have hjensen : μ₀Inf * ‖x‖ ≤
          ∫ e, ‖commutatorJacobian (fderiv ℝ Q θStarInf) (fderiv ℝ (P e) θStarInf) x‖ ∂μE := by
        calc
          μ₀Inf * ‖x‖
            ≤ ‖expectedCommutatorJacobian Q P θStarInf μE h_int h_bound x‖ := hcomm x hxV
          _ = ‖∫ e, commutatorJacobian (fderiv ℝ Q θStarInf) (fderiv ℝ (P e) θStarInf) x ∂μE‖ :=
              by rw [expectedCommutatorJacobian_apply]
          _ ≤ ∫ e, ‖commutatorJacobian (fderiv ℝ Q θStarInf) (fderiv ℝ (P e) θStarInf) x‖ ∂μE :=
              norm_integral_le_integral_norm _
      have hRbar_x : Rbar * ‖x‖ ≤ μ₀Inf / 2 := by
        calc
          Rbar * ‖x‖ ≤ Rbar * (μ₀Inf / (2 * (Rbar + 1))) :=
              mul_le_mul_of_nonneg_left (hxr.trans (min_le_right _ _)) hRbar0
          _ ≤ (Rbar + 1) * (μ₀Inf / (2 * (Rbar + 1))) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = μ₀Inf / 2 := by field_simp [hRbar1.ne']
      have hRbar_sq : Rbar * ‖x‖ ^ 2 ≤ (μ₀Inf / 2) * ‖x‖ := by
        calc
          Rbar * ‖x‖ ^ 2 = (Rbar * ‖x‖) * ‖x‖ := by ring
          _ ≤ (μ₀Inf / 2) * ‖x‖ := mul_le_mul_of_nonneg_right hRbar_x (norm_nonneg x)
      have hKC : (K₁ + ∫ e, K₂ e ∂μE) * σInf ≤ CInf * σInf := by
        refine mul_le_mul_of_nonneg_right ?_ hσInf0
        rw [hK₂_int_val]
        dsimp only [K₁, CInf]
        linarith [show 0 ≤ μ₀Inf * rInf * ρ / δ by positivity]
      linarith
  refine ⟨rInf, hrInf, CInf, hCInf, hball, fun θ hxV hann hxr ↦ ?_⟩
  have h1 := hball θ hxV hxr
  have hCσ_le : CInf * σInf ≤ (μ₀Inf / 4) * ‖θ - θStarInf‖ := by
    calc
      CInf * σInf = (μ₀Inf / 4) * (4 * CInf * σInf / μ₀Inf) := by field_simp [hμ₀Inf.ne']
      _ ≤ (μ₀Inf / 4) * ‖θ - θStarInf‖ := mul_le_mul_of_nonneg_left hann (by positivity)
  linarith

/-- Noisy local order-gap sensitivity on an annulus: on
`4 * CInf * σInf / μ₀Inf ≤ ‖θ - θStarInf‖ ≤ rInf` (with `θ - θStarInf ∈ V`),
`∫ e, orderGap Q P θ e ∂μE ≥ (μ₀Inf / 4) * ‖θ - θStarInf‖`. -/
theorem noisy_local_orderGap_sensitivity_annulus {X E : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [MeasurableSpace E] (μE : Measure E) [IsProbabilityMeasure μE]
    (Q : X → X) (P : E → X → X) (θStarInf : X)
    (h_fix : expectedStepMap Q P μE θStarInf = θStarInf)
    {ρ L : ℝ} (hρ0 : 0 ≤ ρ) (hL0 : 0 ≤ L)
    (hQ : ∀ θ₁ θ₂, ‖Q θ₁ - Q θ₂‖ ≤ ρ * ‖θ₁ - θ₂‖)
    (hP : ∀ e θ₁ θ₂, ‖P e θ₁ - P e θ₂‖ ≤ L * ‖θ₁ - θ₂‖)
    {δ MQ : ℝ} (hδ : 0 < δ)
    (hQ_c2 : ContDiffOn ℝ 2 Q (Metric.ball θStarInf δ))
    (hQ_hess : ∀ z ∈ Metric.ball θStarInf δ, ‖fderiv ℝ (fderiv ℝ Q) z‖ ≤ MQ)
    {MP : E → ℝ} (hMP_int : Integrable MP μE)
    (hP_c2 : ∀ᵐ e ∂μE, ContDiffOn ℝ 2 (P e) (Metric.ball θStarInf δ))
    (hP_hess : ∀ᵐ e ∂μE, ∀ z ∈ Metric.ball θStarInf δ, ‖fderiv ℝ (fderiv ℝ (P e)) z‖ ≤ MP e)
    (hP_meas : ∀ y, AEStronglyMeasurable (fun e ↦ P e y) μE)
    (hP0_int : Integrable (fun e ↦ P e 0) μE)
    (V : Submodule ℝ X) {μ₀Inf : ℝ} (hμ₀Inf : 0 < μ₀Inf)
    (hcomm : ∀ x ∈ V, μ₀Inf * ‖x‖ ≤
      ‖expectedCommutatorJacobian Q P θStarInf μE
        (integrable_commutatorJacobian_apply hρ0 hL0 hQ hP
          (ae_differentiableAt_of_ae_contDiffOn hδ hP_c2) hP_meas)
        (exists_norm_integral_commutatorJacobian_le hρ0 hL0 hQ hP
          (ae_differentiableAt_of_ae_contDiffOn hδ hP_c2) hP_meas) x‖) :
    ∃ rInf > 0, ∃ CInf > 0, ∀ θ : X, θ - θStarInf ∈ V →
      4 * CInf * (∫ e, ‖P e θStarInf - θStarInf‖ ∂μE) / μ₀Inf ≤ ‖θ - θStarInf‖ →
      ‖θ - θStarInf‖ ≤ rInf →
      (μ₀Inf / 4) * ‖θ - θStarInf‖ ≤ ∫ e, orderGap Q P θ e ∂μE := by
  obtain ⟨rInf, hrInf, CInf, hCInf, _, hann⟩ := noisy_local_orderGap_sensitivity μE Q P θStarInf
    h_fix hρ0 hL0 hQ hP hδ hQ_c2 hQ_hess hMP_int hP_c2 hP_hess hP_meas hP0_int V hμ₀Inf hcomm
  exact ⟨rInf, hrInf, CInf, hCInf, hann⟩

/-- Noisy local order-gap sensitivity under a second-moment noise bound: when
`∫ e, ‖P e θStarInf - θStarInf‖ ^ 2 ∂μE ≤ σInf ^ 2` (`0 ≤ σInf`) is assumed, Jensen /
Cauchy--Schwarz yields `∫ e, ‖P e θStarInf - θStarInf‖ ∂μE ≤ σInf`, so both the ball and
annulus sensitivity lower bounds hold with `σInf`. -/
theorem noisy_local_orderGap_sensitivity_of_secondMoment {X E : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [MeasurableSpace E] (μE : Measure E) [IsProbabilityMeasure μE]
    (Q : X → X) (P : E → X → X) (θStarInf : X)
    (h_fix : expectedStepMap Q P μE θStarInf = θStarInf)
    {ρ L : ℝ} (hρ0 : 0 ≤ ρ) (hL0 : 0 ≤ L)
    (hQ : ∀ θ₁ θ₂, ‖Q θ₁ - Q θ₂‖ ≤ ρ * ‖θ₁ - θ₂‖)
    (hP : ∀ e θ₁ θ₂, ‖P e θ₁ - P e θ₂‖ ≤ L * ‖θ₁ - θ₂‖)
    {δ MQ : ℝ} (hδ : 0 < δ)
    (hQ_c2 : ContDiffOn ℝ 2 Q (Metric.ball θStarInf δ))
    (hQ_hess : ∀ z ∈ Metric.ball θStarInf δ, ‖fderiv ℝ (fderiv ℝ Q) z‖ ≤ MQ)
    {MP : E → ℝ} (hMP_int : Integrable MP μE)
    (hP_c2 : ∀ᵐ e ∂μE, ContDiffOn ℝ 2 (P e) (Metric.ball θStarInf δ))
    (hP_hess : ∀ᵐ e ∂μE, ∀ z ∈ Metric.ball θStarInf δ, ‖fderiv ℝ (fderiv ℝ (P e)) z‖ ≤ MP e)
    (hP_meas : ∀ y, AEStronglyMeasurable (fun e ↦ P e y) μE)
    (hP0_int : Integrable (fun e ↦ P e 0) μE)
    {σInf : ℝ} (hσInf0 : 0 ≤ σInf)
    (hW2_int : Integrable (fun e ↦ ‖P e θStarInf - θStarInf‖ ^ 2) μE)
    (hW2_le : ∫ e, ‖P e θStarInf - θStarInf‖ ^ 2 ∂μE ≤ σInf ^ 2)
    (V : Submodule ℝ X) {μ₀Inf : ℝ} (hμ₀Inf : 0 < μ₀Inf)
    (hcomm : ∀ x ∈ V, μ₀Inf * ‖x‖ ≤
      ‖expectedCommutatorJacobian Q P θStarInf μE
        (integrable_commutatorJacobian_apply hρ0 hL0 hQ hP
          (ae_differentiableAt_of_ae_contDiffOn hδ hP_c2) hP_meas)
        (exists_norm_integral_commutatorJacobian_le hρ0 hL0 hQ hP
          (ae_differentiableAt_of_ae_contDiffOn hδ hP_c2) hP_meas) x‖) :
    ∃ rInf > 0, ∃ CInf > 0,
      (∀ θ : X, θ - θStarInf ∈ V → ‖θ - θStarInf‖ ≤ rInf →
        (μ₀Inf / 2) * ‖θ - θStarInf‖ - CInf * σInf ≤
          ∫ e, orderGap Q P θ e ∂μE) ∧
      (∀ θ : X, θ - θStarInf ∈ V →
        4 * CInf * σInf / μ₀Inf ≤ ‖θ - θStarInf‖ →
        ‖θ - θStarInf‖ ≤ rInf →
        (μ₀Inf / 4) * ‖θ - θStarInf‖ ≤ ∫ e, orderGap Q P θ e ∂μE) := by
  have hW_int : Integrable (fun e ↦ ‖P e θStarInf - θStarInf‖) μE :=
    ((integrable_expansion_at μE P hP hP_meas hP0_int θStarInf).sub
      (integrable_const θStarInf)).norm
  set m : ℝ := ∫ e, ‖P e θStarInf - θStarInf‖ ∂μE
  have hm0 : 0 ≤ m := integral_nonneg fun _ ↦ norm_nonneg _
  have hm_sq : m ^ 2 ≤ σInf ^ 2 := by
    have hvar_nn : (0 : ℝ) ≤ ∫ e,
        (‖P e θStarInf - θStarInf‖ ^ 2 - 2 * m * ‖P e θStarInf - θStarInf‖ + m ^ 2) ∂μE := by
      refine integral_nonneg fun e ↦ ?_
      change (0 : ℝ) ≤ ‖P e θStarInf - θStarInf‖ ^ 2 - 2 * m * ‖P e θStarInf - θStarInf‖ + m ^ 2
      nlinarith [sq_nonneg (‖P e θStarInf - θStarInf‖ - m)]
    have hsub_int : Integrable
        (fun e ↦ ‖P e θStarInf - θStarInf‖ ^ 2 - 2 * m * ‖P e θStarInf - θStarInf‖) μE :=
      hW2_int.sub (hW_int.const_mul (2 * m))
    have heq : (∫ e, (‖P e θStarInf - θStarInf‖ ^ 2 -
        2 * m * ‖P e θStarInf - θStarInf‖ + m ^ 2) ∂μE) =
        (∫ e, ‖P e θStarInf - θStarInf‖ ^ 2 ∂μE) - m ^ 2 := by
      rw [integral_add hsub_int (integrable_const (m ^ 2)),
        integral_sub hW2_int (hW_int.const_mul (2 * m)),
        integral_const_mul, integral_const]
      simp [m]
      ring
    linarith
  have hm_le_σ : m ≤ σInf := by
    nlinarith [mul_self_nonneg (σInf - m), show (σInf - m) * (σInf + m) = σInf ^ 2 - m ^ 2 by ring]
  obtain ⟨rInf, hrInf, CInf, hCInf, hball, hann⟩ := noisy_local_orderGap_sensitivity μE Q P θStarInf
    h_fix hρ0 hL0 hQ hP hδ hQ_c2 hQ_hess hMP_int hP_c2 hP_hess hP_meas hP0_int V hμ₀Inf hcomm
  refine ⟨rInf, hrInf, CInf, hCInf, fun θ hxV hxr ↦ ?_, fun θ hxV hann_σ hxr ↦ ?_⟩
  · have h1 := hball θ hxV hxr
    have hC_le : CInf * m ≤ CInf * σInf := mul_le_mul_of_nonneg_left hm_le_σ hCInf.le
    linarith
  · have hann_m : 4 * CInf * m / μ₀Inf ≤ ‖θ - θStarInf‖ := by
      calc
        4 * CInf * m / μ₀Inf ≤ 4 * CInf * σInf / μ₀Inf := by gcongr
        _ ≤ ‖θ - θStarInf‖ := hann_σ
    exact hann θ hxV hann_m hxr

end EffectiveEquilibrium

end Papers.arxiv_2605_09968
