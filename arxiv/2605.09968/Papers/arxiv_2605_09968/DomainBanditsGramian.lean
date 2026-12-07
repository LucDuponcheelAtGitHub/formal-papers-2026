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

public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Kernel.Defs
public import Papers.arxiv_2605_09968.DomainBanditsCommutator

import Mathlib.Basic.NNReal.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Consolidation-Expansion Operator Mechanics: Bayesian Bandits Gaussian Gramian

This module formalizes the joint arm-reward Gaussian event measure, expected commutator Jacobian,
mean-subspace first-moment degeneracy, and variance-subspace second-moment Gramian for Section 4.9
("Bandits: Bayesian State with Posterior Contraction and Mean Shrinkage") of Debashis Guha's
preprint *"Consolidation-Expansion Operator Mechanics: A Unified Framework for Adaptive Learning"*
(`arXiv:2605.09968v2`), inside `namespace Papers.arxiv_2605_09968`.

## Main declarations

- `banditArmMeasure`, `banditRewardKernel`, `banditEventMeasure`,
  `isProbabilityMeasure_banditArmMeasure`, `isMarkovKernel_banditRewardKernel`,
  `isProbabilityMeasure_banditEventMeasure`, `integrable_banditEventMeasure`,
  `integral_banditEventMeasure`: discrete arm-selection measure, Gaussian reward Markov kernel,
  and joint event probability measure on `Fin A × ℝ`.
- `integral_banditCommutatorCoeff_gaussianReal`, `bandit_commutator_integrable_and_bound`,
  `expectedCommutatorJacobian_bandit_apply`: Gaussian reward integration and closed-form expected
  commutator operator `expectedCommutatorJacobian`.
- `expectedCommutatorJacobian_bandit_meanSubspace`,
  `expectedCommutatorJacobian_bandit_not_nondeg_meanSubspace`,
  `expectedCommutatorJacobian_bandit_unbiased_eq_zero`: exact vanishing of
  `expectedCommutatorJacobian` on `banditMeanSubspace A` (ruling out positive linear lower bounds
  for `A ≥ 1`) and on the full state space when `μ̂ = μ_arm`.
- `integral_sub_sq_gaussianReal`, `banditArmMu1Sq`, `banditGramian_eq`, `banditGramian_ge_min`,
  `banditGramian_pos_iff`: Gaussian second-moment identity, closed-form diagonal commutator Gramian
  on `banditVarSubspace A`, uniform lower bound `min_a p_a μ_1^{2,(a)}`, and strict positive
  definiteness iff `∀ a, 0 < p a`.

## Source correspondence

- `opmech_foundations.tex` (`arXiv:2605.09968v2`):
  - Section 4.9 ("Bandits: Bayesian State with Posterior Contraction and Mean Shrinkage",
    Equation `\eqref{eq:bandit_commutator}`): `banditArmMeasure`, `banditRewardKernel`,
    `banditEventMeasure`, `expectedCommutatorJacobian_bandit_apply`,
    `expectedCommutatorJacobian_bandit_meanSubspace`,
    `expectedCommutatorJacobian_bandit_not_nondeg_meanSubspace`,
    `expectedCommutatorJacobian_bandit_unbiased_eq_zero`, `banditArmMu1Sq`, `banditGramian_eq`,
    `banditGramian_ge_min`, `banditGramian_pos_iff`.

## Formalization Notes

- **Mean-subspace degeneracy of first-moment commutator sensitivity (Section 4.9, lines 1805 and
  1850--1870 of `arXiv:2605.09968v2`)**: Section 4.9 states positive first-moment commutator
  sensitivity $\mu_{\mathrm{mean}} = c_{\mathrm{mean}} \lambda > 0$ on the mean subspace (and
  $\sigma_{\min}(\bar\Sigma_\infty) = O(\lambda)$) whenever $\hat\mu \neq \mu_{\mathrm{arm}}$.
  Because the sole nonzero entry of $\Sigma_{(a,r)}$ in `\eqref{eq:bandit_commutator}` acts on
  variance perturbations $dx_v$ while the mean-to-mean block commutes, $\bar\Sigma(dx_\mu, 0) = 0$
  identically on `banditMeanSubspace A` across the regular domain
  (`expectedCommutatorJacobian_bandit_meanSubspace`,
  `expectedCommutatorJacobian_bandit_not_nondeg_meanSubspace`). Nondegeneracy holds instead on
  `banditVarSubspace A` via the second-moment Gramian (`banditGramian_pos_iff`).
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2605_09968

attribute [local ext] banditState_ext

/-! ### Gaussian Event Measure, First-Moment Cancellation, and Gramian -/

section BanditGaussianGramian

/-- Discrete arm-selection measure `∑ a, p_a δ_a` on `Fin A`. -/
noncomputable def banditArmMeasure {A : ℕ} (p : Fin A → ℝ) : Measure (Fin A) :=
  Measure.sum fun a ↦ ENNReal.ofReal (p a) • Measure.dirac a

/-- Definitional unfolding of `banditArmMeasure`. -/
theorem banditArmMeasure_def {A : ℕ} (p : Fin A → ℝ) :
    banditArmMeasure p = Measure.sum fun a ↦ ENNReal.ofReal (p a) • Measure.dirac a := by
  rw [banditArmMeasure]

/-- When `p` is nonnegative and sums to `1`, `banditArmMeasure p` is a probability measure. -/
theorem isProbabilityMeasure_banditArmMeasure {A : ℕ} {p : Fin A → ℝ}
    (hp0 : ∀ a, 0 ≤ p a) (hpsum : ∑ a : Fin A, p a = 1) :
    IsProbabilityMeasure (banditArmMeasure p) := by
  refine ⟨?_⟩
  rw [banditArmMeasure_def, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, mul_one, tsum_fintype]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ hp0 a), hpsum, ENNReal.ofReal_one]

/-- Reward transition kernel `a ↦ N(μ_{arm, a}, σ_r²)` from arm `a : Fin A` to `ℝ`. -/
noncomputable def banditRewardKernel {A : ℕ} (μ_arm : Fin A → ℝ) (σ_r : ℝ) : Kernel (Fin A) ℝ where
  toFun a := gaussianReal (μ_arm a) ⟨σ_r ^ 2, sq_nonneg σ_r⟩
  measurable' := measurable_from_top

/-- Definitional unfolding of `banditRewardKernel`. -/
theorem banditRewardKernel_def {A : ℕ} (μ_arm : Fin A → ℝ) (σ_r : ℝ) (a : Fin A) :
    banditRewardKernel μ_arm σ_r a = gaussianReal (μ_arm a) ⟨σ_r ^ 2, sq_nonneg σ_r⟩ := by
  rw [banditRewardKernel]; rfl

/-- The Gaussian arm-reward kernel `banditRewardKernel μ_arm σ_r` is a Markov kernel. -/
theorem isMarkovKernel_banditRewardKernel {A : ℕ} (μ_arm : Fin A → ℝ) (σ_r : ℝ) :
    IsMarkovKernel (banditRewardKernel μ_arm σ_r) :=
  ⟨fun a ↦ by
    rw [banditRewardKernel_def]
    exact instIsProbabilityMeasureGaussianReal _ _⟩

/-- Joint `(a, r)` event probability measure `(armMeasure p) ⊗ₘ (rewardKernel μ_arm σ_r)`. -/
noncomputable def banditEventMeasure {A : ℕ} (p μ_arm : Fin A → ℝ) (σ_r : ℝ) :
    Measure (Fin A × ℝ) :=
  (banditArmMeasure p).compProd (banditRewardKernel μ_arm σ_r)

/-- Definitional unfolding of `banditEventMeasure`. -/
theorem banditEventMeasure_def {A : ℕ} (p μ_arm : Fin A → ℝ) (σ_r : ℝ) :
    banditEventMeasure p μ_arm σ_r =
      (banditArmMeasure p).compProd (banditRewardKernel μ_arm σ_r) := by
  rw [banditEventMeasure]

/-- When `p` is a probability vector on `Fin A`, `banditEventMeasure p μ_arm σ_r` is a probability
measure on `Fin A × ℝ`. -/
theorem isProbabilityMeasure_banditEventMeasure {A : ℕ} {p : Fin A → ℝ} (μ_arm : Fin A → ℝ)
    (σ_r : ℝ) (hp0 : ∀ a, 0 ≤ p a) (hpsum : ∑ a : Fin A, p a = 1) :
    IsProbabilityMeasure (banditEventMeasure p μ_arm σ_r) := by
  have : IsProbabilityMeasure (banditArmMeasure p) :=
    isProbabilityMeasure_banditArmMeasure hp0 hpsum
  have : IsMarkovKernel (banditRewardKernel μ_arm σ_r) :=
    isMarkovKernel_banditRewardKernel μ_arm σ_r
  refine ⟨?_⟩
  rw [banditEventMeasure_def, Measure.compProd_apply_univ, measure_univ]

/-- Integrability with respect to `banditEventMeasure` reduces to slice integrability under each
arm's Gaussian reward law. -/
theorem integrable_banditEventMeasure {A : ℕ} {E : Type*} [NormedAddCommGroup E]
    {p : Fin A → ℝ} (μ_arm : Fin A → ℝ) (σ_r : ℝ)
    (hp0 : ∀ a, 0 ≤ p a) (hpsum : ∑ a : Fin A, p a = 1)
    {f : Fin A × ℝ → E} (hf_meas : AEStronglyMeasurable f (banditEventMeasure p μ_arm σ_r))
    (hf_arm : ∀ a : Fin A,
      Integrable (fun r ↦ f (a, r)) (gaussianReal (μ_arm a) ⟨σ_r ^ 2, sq_nonneg σ_r⟩)) :
    Integrable f (banditEventMeasure p μ_arm σ_r) := by
  have : IsProbabilityMeasure (banditArmMeasure p) :=
    isProbabilityMeasure_banditArmMeasure hp0 hpsum
  have : IsMarkovKernel (banditRewardKernel μ_arm σ_r) :=
    isMarkovKernel_banditRewardKernel μ_arm σ_r
  rw [banditEventMeasure_def, Measure.integrable_compProd_iff hf_meas]
  refine ⟨Filter.Eventually.of_forall fun a ↦ by simpa [banditRewardKernel_def] using hf_arm a, ?_⟩
  exact Integrable.of_finite

/-- Bochner integral over `banditEventMeasure p μ_arm σ_r` decomposes as the `p`-weighted sum of
arm-wise Gaussian reward integrals. -/
theorem integral_banditEventMeasure {A : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {p : Fin A → ℝ} (μ_arm : Fin A → ℝ) (σ_r : ℝ)
    (hp0 : ∀ a, 0 ≤ p a) (hpsum : ∑ a : Fin A, p a = 1)
    {f : Fin A × ℝ → E} (hf_int : Integrable f (banditEventMeasure p μ_arm σ_r)) :
    ∫ e, f e ∂banditEventMeasure p μ_arm σ_r =
      ∑ a : Fin A, p a •
        ∫ r, f (a, r) ∂gaussianReal (μ_arm a) ⟨σ_r ^ 2, sq_nonneg σ_r⟩ := by
  have : IsProbabilityMeasure (banditArmMeasure p) :=
    isProbabilityMeasure_banditArmMeasure hp0 hpsum
  have : IsMarkovKernel (banditRewardKernel μ_arm σ_r) :=
    isMarkovKernel_banditRewardKernel μ_arm σ_r
  rw [banditEventMeasure_def, Measure.integral_compProd hf_int]
  have hint_arm : Integrable (fun a ↦ ∫ r, f (a, r) ∂(banditRewardKernel μ_arm σ_r a))
      (banditArmMeasure p) :=
    Integrable.of_finite
  rw [banditArmMeasure_def, integral_sum_measure hint_arm, tsum_fintype]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hp0 a),
    banditRewardKernel_def]

/-- First-moment Gaussian reward expectation of the commutator entry. -/
theorem integral_banditCommutatorCoeff_gaussianReal {A : ℕ} (σ_r lam kappa : ℝ)
    (θ : BanditState A) (a : Fin A) (μ_arm_a : ℝ) :
    ∫ r, banditCommutatorCoeff σ_r lam kappa θ a r
        ∂gaussianReal μ_arm_a ⟨σ_r ^ 2, sq_nonneg σ_r⟩ =
      banditCommutatorCoeff σ_r lam kappa θ a μ_arm_a := by
  let v : ℝ≥0 := ⟨σ_r ^ 2, sq_nonneg σ_r⟩
  change ∫ r, banditCommutatorCoeff σ_r lam kappa θ a r ∂gaussianReal μ_arm_a v = _
  have : IsProbabilityMeasure (gaussianReal μ_arm_a v) :=
    instIsProbabilityMeasureGaussianReal _ _
  set c : ℝ := (σ_r ^ 2 / (banditVar θ a + σ_r ^ 2) ^ 2) *
    ((kappa * (1 - lam) - lam) / (1 + kappa))
  have hint_id : Integrable (fun r : ℝ ↦ r) (gaussianReal μ_arm_a v) :=
    memLp_one_iff_integrable.mp (memLp_id_gaussianReal 1)
  have hfn : (fun r ↦ banditCommutatorCoeff σ_r lam kappa θ a r) =
      fun r ↦ c * (r - banditMean θ a) := by
    ext r; simp only [banditCommutatorCoeff_def, c]; ring
  rw [hfn, integral_const_mul, integral_sub hint_id (integrable_const _),
    integral_id_gaussianReal, integral_const, probReal_univ, one_smul]
  simp only [c, banditCommutatorCoeff_def]
  ring

/-- Integrability and uniform operator bound for the bandit commutator Jacobian. -/
theorem bandit_commutator_integrable_and_bound {A : ℕ} {σ_r lam kappa : ℝ}
    (μ_p : EuclideanSpace ℝ (Fin A)) {θ : BanditState A}
    (hreg : θ ∈ banditRegularDomain σ_r) (hkap : 1 + kappa ≠ 0)
    {p μ_arm : Fin A → ℝ} (hp0 : ∀ a, 0 ≤ p a) (hpsum : ∑ a : Fin A, p a = 1) :
    (∀ x : BanditState A, Integrable
      (fun e ↦ commutatorJacobian (fderiv ℝ (banditQ lam kappa μ_p) θ)
        (fderiv ℝ (banditP σ_r e) θ) x) (banditEventMeasure p μ_arm σ_r)) ∧
    (∃ C : ℝ, ∀ x : BanditState A,
      ‖∫ e, commutatorJacobian (fderiv ℝ (banditQ lam kappa μ_p) θ)
        (fderiv ℝ (banditP σ_r e) θ) x ∂banditEventMeasure p μ_arm σ_r‖ ≤ C * ‖x‖) := by
  have hden : ∀ a : Fin A, banditVar θ a + σ_r ^ 2 ≠ 0 :=
    fun a ↦ by have := (mem_banditRegularDomain_iff σ_r θ).mp hreg a; linarith
  have hformula : ∀ e : Fin A × ℝ, ∀ x : BanditState A,
      commutatorJacobian (fderiv ℝ (banditQ lam kappa μ_p) θ) (fderiv ℝ (banditP σ_r e) θ) x =
        banditStateMk
          (WithLp.toLp 2 fun b ↦
            if b = e.1 then banditCommutatorCoeff σ_r lam kappa θ e.1 e.2 * banditVar x e.1 else 0)
          0 :=
    fun e x ↦ commutatorJacobian_bandit σ_r lam kappa μ_p e.1 e.2 (hden e.1) hkap x
  have hsingle_int : ∀ (x : BanditState A) (a : Fin A),
      Integrable (fun r : ℝ ↦ banditStateMk
        (WithLp.toLp 2 fun b ↦
          if b = a then banditCommutatorCoeff σ_r lam kappa θ a r * banditVar x a else 0) 0)
        (gaussianReal (μ_arm a) ⟨σ_r ^ 2, sq_nonneg σ_r⟩) := by
    intro x a
    have : IsProbabilityMeasure (gaussianReal (μ_arm a) ⟨σ_r ^ 2, sq_nonneg σ_r⟩) :=
      instIsProbabilityMeasureGaussianReal _ _
    let L : ℝ →L[ℝ] BanditState A := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
      (banditStateMk (WithLp.toLp 2 (Pi.single a (banditVar x a))) 0)
    have hcoeff_int : Integrable (fun r : ℝ ↦ banditCommutatorCoeff σ_r lam kappa θ a r)
        (gaussianReal (μ_arm a) ⟨σ_r ^ 2, sq_nonneg σ_r⟩) := by
      have hint_id : Integrable (fun r : ℝ ↦ r)
          (gaussianReal (μ_arm a) ⟨σ_r ^ 2, sq_nonneg σ_r⟩) :=
        memLp_one_iff_integrable.mp (memLp_id_gaussianReal 1)
      have hfn : (fun r ↦ banditCommutatorCoeff σ_r lam kappa θ a r) =
          fun r ↦ ((σ_r ^ 2 / (banditVar θ a + σ_r ^ 2) ^ 2) *
            ((kappa * (1 - lam) - lam) / (1 + kappa))) * (r - banditMean θ a) := by
        ext r; rw [banditCommutatorCoeff_def]; ring
      rw [hfn]
      exact (hint_id.sub (integrable_const _)).const_mul _
    have heq : (fun r : ℝ ↦ banditStateMk
        (WithLp.toLp 2 fun b ↦
          if b = a then banditCommutatorCoeff σ_r lam kappa θ a r * banditVar x a else 0) 0) =
        fun r ↦ L (banditCommutatorCoeff σ_r lam kappa θ a r) := by
      ext r b
      · change banditMean _ b = banditMean _ b
        simp only [banditMean_banditStateMk, PiLp.toLp_apply, L,
          ContinuousLinearMap.smulRight_apply, one_apply_eq_self, banditMean_smul,
          PiLp.smul_apply, smul_eq_mul, Pi.single_apply]
        split_ifs <;> simp [mul_comm]
      · change banditVar _ b = banditVar _ b
        simp [L]
    rw [heq]
    exact L.integrable_comp hcoeff_int
  have hmeas_full : ∀ x : BanditState A, StronglyMeasurable
      (fun e : Fin A × ℝ ↦ banditStateMk
        (WithLp.toLp 2 fun b ↦
          if b = e.1 then banditCommutatorCoeff σ_r lam kappa θ e.1 e.2 * banditVar x e.1 else 0)
        0) := by
    intro x
    have hcont : ∀ a : Fin A, Continuous (fun r : ℝ ↦ banditStateMk
        (WithLp.toLp 2 fun b ↦
          if b = a then banditCommutatorCoeff σ_r lam kappa θ a r * banditVar x a else 0) 0) := by
      intro a
      refine (banditCoordEquiv A).symm.continuous.comp (Continuous.prodMk ?_ continuous_const)
      refine continuous_pi fun b ↦ ?_
      by_cases hba : b = a
      · subst hba
        simp only [↓reduceIte, banditCommutatorCoeff_def]
        exact ((continuous_const.mul (continuous_id.sub continuous_const)).div_const _).mul_const
          _ |>.mul continuous_const
      · simp only [hba, ↓reduceIte]; exact continuous_const
    exact (measurable_from_prod_countable_right (fun a ↦ (hcont a).measurable)).stronglyMeasurable
  have hint : ∀ x : BanditState A, Integrable
      (fun e ↦ commutatorJacobian (fderiv ℝ (banditQ lam kappa μ_p) θ)
        (fderiv ℝ (banditP σ_r e) θ) x) (banditEventMeasure p μ_arm σ_r) := by
    intro x
    simp_rw [hformula]
    exact integrable_banditEventMeasure μ_arm σ_r hp0 hpsum (hmeas_full x).aestronglyMeasurable
      (hsingle_int x)
  refine ⟨hint, ?_⟩
  let C : ℝ := ∑ a : Fin A, p a * |banditCommutatorCoeff σ_r lam kappa θ a (μ_arm a)|
  refine ⟨C, fun x ↦ ?_⟩
  have heval : ∫ e, commutatorJacobian (fderiv ℝ (banditQ lam kappa μ_p) θ)
      (fderiv ℝ (banditP σ_r e) θ) x ∂banditEventMeasure p μ_arm σ_r =
      banditStateMk (WithLp.toLp 2 fun a ↦
        p a * banditCommutatorCoeff σ_r lam kappa θ a (μ_arm a) * banditVar x a) 0 := by
    rw [integral_banditEventMeasure μ_arm σ_r hp0 hpsum (hint x)]
    have heach : ∀ a : Fin A,
        (∫ r, commutatorJacobian (fderiv ℝ (banditQ lam kappa μ_p) θ)
          (fderiv ℝ (banditP σ_r (a, r)) θ) x
          ∂gaussianReal (μ_arm a) ⟨σ_r ^ 2, sq_nonneg σ_r⟩) =
        banditStateMk (WithLp.toLp 2 fun b ↦
          if b = a then banditCommutatorCoeff σ_r lam kappa θ a (μ_arm a) * banditVar x a else 0)
          0 := by
      intro a
      have : IsProbabilityMeasure (gaussianReal (μ_arm a) ⟨σ_r ^ 2, sq_nonneg σ_r⟩) :=
        instIsProbabilityMeasureGaussianReal _ _
      simp_rw [hformula (a, _)]
      let L : ℝ →L[ℝ] BanditState A := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        (banditStateMk (WithLp.toLp 2 (Pi.single a (banditVar x a))) 0)
      have hint_c : Integrable (fun r : ℝ ↦ banditCommutatorCoeff σ_r lam kappa θ a r)
          (gaussianReal (μ_arm a) ⟨σ_r ^ 2, sq_nonneg σ_r⟩) := by
        have hint_id : Integrable (fun r : ℝ ↦ r)
            (gaussianReal (μ_arm a) ⟨σ_r ^ 2, sq_nonneg σ_r⟩) :=
          memLp_one_iff_integrable.mp (memLp_id_gaussianReal 1)
        have hfn : (fun r ↦ banditCommutatorCoeff σ_r lam kappa θ a r) =
            fun r ↦ ((σ_r ^ 2 / (banditVar θ a + σ_r ^ 2) ^ 2) *
              ((kappa * (1 - lam) - lam) / (1 + kappa))) * (r - banditMean θ a) := by
          ext r; rw [banditCommutatorCoeff_def]; ring
        rw [hfn]
        exact (hint_id.sub (integrable_const _)).const_mul _
      have heq : (fun r : ℝ ↦ banditStateMk
          (WithLp.toLp 2 fun b ↦
            if b = a then banditCommutatorCoeff σ_r lam kappa θ a r * banditVar x a else 0) 0) =
          fun r ↦ L (banditCommutatorCoeff σ_r lam kappa θ a r) := by
        ext r b
        · change banditMean _ b = banditMean _ b
          simp only [banditMean_banditStateMk, PiLp.toLp_apply, L,
            ContinuousLinearMap.smulRight_apply, one_apply_eq_self, banditMean_smul,
            PiLp.smul_apply, smul_eq_mul, Pi.single_apply]
          split_ifs <;> simp [mul_comm]
        · change banditVar _ b = banditVar _ b
          simp [L]
      rw [heq, L.integral_comp_comm hint_c, integral_banditCommutatorCoeff_gaussianReal]
      ext b
      · change banditMean _ b = banditMean _ b
        simp only [L, ContinuousLinearMap.smulRight_apply, one_apply_eq_self,
          banditMean_smul, banditMean_banditStateMk, PiLp.smul_apply, smul_eq_mul,
          PiLp.toLp_apply, Pi.single_apply]
        split_ifs <;> simp [mul_comm]
      · change banditVar _ b = banditVar _ b
        simp [L]
    simp_rw [heach]
    have hsum_fst : banditMean (∑ a : Fin A, p a • banditStateMk
        (WithLp.toLp 2 fun c ↦
          if c = a then banditCommutatorCoeff σ_r lam kappa θ a (μ_arm a) * banditVar x a else 0)
        0) =
      ∑ a : Fin A, p a • (WithLp.toLp 2 fun c ↦
        if c = a then
          banditCommutatorCoeff σ_r lam kappa θ a (μ_arm a) * banditVar x a
        else 0) := by
      rw [banditMean_def]
      refine (map_sum (WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin A)) (EuclideanSpace ℝ (Fin A)))
        _ Finset.univ).trans (Finset.sum_congr rfl fun a _ ↦ ?_)
      simp only [WithLp.fstL_apply, WithLp.smul_fst, ← banditMean_def,
        banditMean_banditStateMk]
    have hsum_snd : banditVar (∑ a : Fin A, p a • banditStateMk
        (WithLp.toLp 2 fun c ↦
          if c = a then banditCommutatorCoeff σ_r lam kappa θ a (μ_arm a) * banditVar x a else 0)
        0) = 0 := by
      rw [banditVar_def]
      refine (map_sum (WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin A)) (EuclideanSpace ℝ (Fin A)))
        _ Finset.univ).trans (Finset.sum_eq_zero fun a _ ↦ ?_)
      simp only [WithLp.sndL_apply, WithLp.smul_snd, ← banditVar_def, banditVar_banditStateMk,
        smul_zero]
    ext b
    · simp only [banditMean_banditStateMk, PiLp.toLp_apply, hsum_fst, WithLp.ofLp_sum,
        Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single b]
      · simp [mul_assoc]
      · intro a _ hab; simp [Ne.symm hab]
      · intro hb; exact absurd (Finset.mem_univ b) hb
    · rw [hsum_snd]; rfl
  rw [heval]
  have hsq : ‖banditStateMk (WithLp.toLp 2 fun a ↦
      p a * banditCommutatorCoeff σ_r lam kappa θ a (μ_arm a) * banditVar x a) 0‖ ^ 2 ≤
      (C * ‖x‖) ^ 2 := by
    rw [banditState_norm_sq, banditMean_banditStateMk, banditVar_banditStateMk, norm_zero,
      zero_pow two_ne_zero, add_zero, EuclideanSpace.norm_sq_eq]
    have hterm : ∀ a : Fin A,
        ‖p a * banditCommutatorCoeff σ_r lam kappa θ a (μ_arm a) * banditVar x a‖ ^ 2 ≤
          (p a * |banditCommutatorCoeff σ_r lam kappa θ a (μ_arm a)|) ^ 2 * ‖x‖ ^ 2 := by
      intro a
      have hvx : |banditVar x a| ≤ ‖x‖ := by
        have h1 : |banditVar x a| ≤ ‖banditVar x‖ :=
          (PiLp.norm_apply_le (banditVar x) a).trans_eq' (Real.norm_eq_abs _)
        have h2 : ‖banditVar x‖ ≤ ‖x‖ := by
          have := banditState_norm_sq x
          nlinarith [sq_nonneg ‖banditMean x‖, norm_nonneg (banditVar x), norm_nonneg x]
        exact h1.trans h2
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hp0 a), mul_pow]
      refine mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith [abs_nonneg (banditVar x a)]) hvx)
        (sq_nonneg _)
    calc
      ∑ a : Fin A, ‖p a * banditCommutatorCoeff σ_r lam kappa θ a (μ_arm a) * banditVar x a‖ ^ 2
        ≤ ∑ a : Fin A,
            (p a * |banditCommutatorCoeff σ_r lam kappa θ a (μ_arm a)|) ^ 2 * ‖x‖ ^ 2 :=
          Finset.sum_le_sum fun a _ ↦ hterm a
      _ = (∑ a : Fin A, (p a * |banditCommutatorCoeff σ_r lam kappa θ a (μ_arm a)|) ^ 2) *
            ‖x‖ ^ 2 := (Finset.sum_mul _ _ _).symm
      _ ≤ (∑ a : Fin A, p a * |banditCommutatorCoeff σ_r lam kappa θ a (μ_arm a)|) ^ 2 *
            ‖x‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          exact Finset.sum_sq_le_sq_sum_of_nonneg fun a _ ↦ mul_nonneg (hp0 a) (abs_nonneg _)
      _ = (C * ‖x‖) ^ 2 := by rw [mul_pow]
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (mul_nonneg (Finset.sum_nonneg fun a _ ↦
    mul_nonneg (hp0 a) (abs_nonneg _)) (norm_nonneg x))] at hsqrt

/-- Explicit formula for the expected commutator Jacobian `barΣ = expectedCommutatorJacobian`
over the Gaussian arm-reward law `banditEventMeasure p μ_arm σ_r`. -/
theorem expectedCommutatorJacobian_bandit_apply {A : ℕ} {σ_r lam kappa : ℝ}
    (μ_p : EuclideanSpace ℝ (Fin A)) {θ : BanditState A}
    (hreg : θ ∈ banditRegularDomain σ_r) (hkap : 1 + kappa ≠ 0)
    {p μ_arm : Fin A → ℝ} (hp0 : ∀ a, 0 ≤ p a) (hpsum : ∑ a : Fin A, p a = 1)
    (x : BanditState A) :
    expectedCommutatorJacobian (banditQ lam kappa μ_p) (banditP σ_r) θ
        (banditEventMeasure p μ_arm σ_r)
        (bandit_commutator_integrable_and_bound μ_p hreg hkap hp0 hpsum).1
        (bandit_commutator_integrable_and_bound μ_p hreg hkap hp0 hpsum).2 x =
      banditStateMk (WithLp.toLp 2 fun a ↦
        p a * banditCommutatorCoeff σ_r lam kappa θ a (μ_arm a) * banditVar x a) 0 := by
  rw [expectedCommutatorJacobian_apply]
  have hden : ∀ a : Fin A, banditVar θ a + σ_r ^ 2 ≠ 0 :=
    fun a ↦ by have := (mem_banditRegularDomain_iff σ_r θ).mp hreg a; linarith
  have hint := (bandit_commutator_integrable_and_bound (σ_r := σ_r) (lam := lam) (kappa := kappa)
    (p := p) (μ_arm := μ_arm) μ_p hreg hkap hp0 hpsum).1 x
  rw [integral_banditEventMeasure μ_arm σ_r hp0 hpsum hint]
  have heach : ∀ a : Fin A,
      (∫ r, commutatorJacobian (fderiv ℝ (banditQ lam kappa μ_p) θ)
        (fderiv ℝ (banditP σ_r (a, r)) θ) x
        ∂gaussianReal (μ_arm a) ⟨σ_r ^ 2, sq_nonneg σ_r⟩) =
      banditStateMk (WithLp.toLp 2 fun b ↦
        if b = a then banditCommutatorCoeff σ_r lam kappa θ a (μ_arm a) * banditVar x a else 0)
        0 := by
    intro a
    have : IsProbabilityMeasure (gaussianReal (μ_arm a) ⟨σ_r ^ 2, sq_nonneg σ_r⟩) :=
      instIsProbabilityMeasureGaussianReal _ _
    simp_rw [commutatorJacobian_bandit σ_r lam kappa μ_p a _ (hden a) hkap x]
    let L : ℝ →L[ℝ] BanditState A := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
      (banditStateMk (WithLp.toLp 2 (Pi.single a (banditVar x a))) 0)
    have hint_c : Integrable (fun r : ℝ ↦ banditCommutatorCoeff σ_r lam kappa θ a r)
        (gaussianReal (μ_arm a) ⟨σ_r ^ 2, sq_nonneg σ_r⟩) := by
      have hint_id : Integrable (fun r : ℝ ↦ r)
          (gaussianReal (μ_arm a) ⟨σ_r ^ 2, sq_nonneg σ_r⟩) :=
        memLp_one_iff_integrable.mp (memLp_id_gaussianReal 1)
      have hfn : (fun r ↦ banditCommutatorCoeff σ_r lam kappa θ a r) =
          fun r ↦ ((σ_r ^ 2 / (banditVar θ a + σ_r ^ 2) ^ 2) *
            ((kappa * (1 - lam) - lam) / (1 + kappa))) * (r - banditMean θ a) := by
        ext r; rw [banditCommutatorCoeff_def]; ring
      rw [hfn]
      exact (hint_id.sub (integrable_const _)).const_mul _
    have heq : (fun r : ℝ ↦ banditStateMk
        (WithLp.toLp 2 fun b ↦
          if b = a then banditCommutatorCoeff σ_r lam kappa θ a r * banditVar x a else 0) 0) =
        fun r ↦ L (banditCommutatorCoeff σ_r lam kappa θ a r) := by
      ext r b
      · change banditMean _ b = banditMean _ b
        simp only [banditMean_banditStateMk, PiLp.toLp_apply, L,
          ContinuousLinearMap.smulRight_apply, one_apply_eq_self, banditMean_smul,
          PiLp.smul_apply, smul_eq_mul, Pi.single_apply]
        split_ifs <;> simp [mul_comm]
      · change banditVar _ b = banditVar _ b
        simp [L]
    rw [heq, L.integral_comp_comm hint_c, integral_banditCommutatorCoeff_gaussianReal]
    ext b
    · change banditMean _ b = banditMean _ b
      simp only [L, ContinuousLinearMap.smulRight_apply, one_apply_eq_self,
        banditMean_smul, banditMean_banditStateMk, PiLp.smul_apply, smul_eq_mul,
        PiLp.toLp_apply, Pi.single_apply]
      split_ifs <;> simp [mul_comm]
    · change banditVar _ b = banditVar _ b
      simp [L]
  simp_rw [heach]
  have hsum_fst : banditMean (∑ a : Fin A, p a • banditStateMk
      (WithLp.toLp 2 fun c ↦
        if c = a then banditCommutatorCoeff σ_r lam kappa θ a (μ_arm a) * banditVar x a else 0)
      0) =
    ∑ a : Fin A, p a • (WithLp.toLp 2 fun c ↦
      if c = a then banditCommutatorCoeff σ_r lam kappa θ a (μ_arm a) * banditVar x a else 0) := by
    rw [banditMean_def]
    refine (map_sum (WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin A)) (EuclideanSpace ℝ (Fin A)))
      _ Finset.univ).trans (Finset.sum_congr rfl fun a _ ↦ ?_)
    simp only [WithLp.fstL_apply, WithLp.smul_fst, ← banditMean_def,
      banditMean_banditStateMk]
  have hsum_snd : banditVar (∑ a : Fin A, p a • banditStateMk
      (WithLp.toLp 2 fun c ↦
        if c = a then banditCommutatorCoeff σ_r lam kappa θ a (μ_arm a) * banditVar x a else 0)
      0) = 0 := by
    rw [banditVar_def]
    refine (map_sum (WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin A)) (EuclideanSpace ℝ (Fin A)))
      _ Finset.univ).trans (Finset.sum_eq_zero fun a _ ↦ ?_)
    simp only [WithLp.sndL_apply, WithLp.smul_snd, ← banditVar_def, banditVar_banditStateMk,
      smul_zero]
  ext b
  · simp only [banditMean_banditStateMk, PiLp.toLp_apply, hsum_fst, WithLp.ofLp_sum,
      Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single b]
    · simp [mul_assoc]
    · intro a _ hab; simp [Ne.symm hab]
    · intro hb; exact absurd (Finset.mem_univ b) hb
  · rw [hsum_snd]; rfl

/-- First-moment mean-subspace degeneracy: `expectedCommutatorJacobian` vanishes identically on
`banditMeanSubspace A` at every `θ ∈ banditRegularDomain σ_r`, regardless of `λ` or `μ̂ - μ_arm`. -/
theorem expectedCommutatorJacobian_bandit_meanSubspace {A : ℕ} {σ_r lam kappa : ℝ}
    (μ_p : EuclideanSpace ℝ (Fin A)) {θ : BanditState A}
    (hreg : θ ∈ banditRegularDomain σ_r) (hkap : 1 + kappa ≠ 0)
    {p μ_arm : Fin A → ℝ} (hp0 : ∀ a, 0 ≤ p a) (hpsum : ∑ a : Fin A, p a = 1)
    {x : BanditState A} (hx : x ∈ banditMeanSubspace A) :
    expectedCommutatorJacobian (banditQ lam kappa μ_p) (banditP σ_r) θ
        (banditEventMeasure p μ_arm σ_r)
        (bandit_commutator_integrable_and_bound μ_p hreg hkap hp0 hpsum).1
        (bandit_commutator_integrable_and_bound μ_p hreg hkap hp0 hpsum).2 x = 0 := by
  rw [expectedCommutatorJacobian_bandit_apply μ_p hreg hkap hp0 hpsum x,
    (mem_banditMeanSubspace_iff x).mp hx]
  ext b <;> simp

/-- For `A ≥ 1`, `expectedCommutatorJacobian` has nontrivial kernel containing
`banditMeanSubspace A`, so no positive lower bound `μ₀ * ‖x‖ ≤ ‖barΣ x‖` holds on the mean
subspace (nor on the full state space). -/
theorem expectedCommutatorJacobian_bandit_not_nondeg_meanSubspace {A : ℕ} [NeZero A]
    {σ_r lam kappa : ℝ} (μ_p : EuclideanSpace ℝ (Fin A)) {θ : BanditState A}
    (hreg : θ ∈ banditRegularDomain σ_r) (hkap : 1 + kappa ≠ 0)
    {p μ_arm : Fin A → ℝ} (hp0 : ∀ a, 0 ≤ p a) (hpsum : ∑ a : Fin A, p a = 1) :
    ¬ ∃ μ₀ > 0, ∀ x ∈ banditMeanSubspace A,
      μ₀ * ‖x‖ ≤ ‖expectedCommutatorJacobian (banditQ lam kappa μ_p) (banditP σ_r) θ
        (banditEventMeasure p μ_arm σ_r)
        (bandit_commutator_integrable_and_bound μ_p hreg hkap hp0 hpsum).1
        (bandit_commutator_integrable_and_bound μ_p hreg hkap hp0 hpsum).2 x‖ := by
  rintro ⟨μ₀, hμ₀, hbound⟩
  let x : BanditState A := banditStateMk (WithLp.toLp 2 (Pi.single 0 1)) 0
  have hx_mem : x ∈ banditMeanSubspace A := by rw [mem_banditMeanSubspace_iff]; rfl
  have hx_norm : ‖x‖ = 1 := by
    have hsq : ‖x‖ ^ 2 = 1 := by
      rw [banditState_norm_sq, banditMean_banditStateMk, banditVar_banditStateMk, norm_zero,
        zero_pow two_ne_zero, add_zero, EuclideanSpace.norm_sq_eq]
      simp [Pi.single_apply]
    nlinarith [norm_nonneg x]
  have hle := hbound x hx_mem
  rw [expectedCommutatorJacobian_bandit_meanSubspace μ_p hreg hkap hp0 hpsum hx_mem, norm_zero,
    hx_norm, mul_one] at hle
  linarith

/-- Unbiased-mean first-moment cancellation: when `banditMean θ = μ_arm`, the expected commutator
Jacobian `barΣ` vanishes identically on the entire space. -/
theorem expectedCommutatorJacobian_bandit_unbiased_eq_zero {A : ℕ} {σ_r lam kappa : ℝ}
    (μ_p : EuclideanSpace ℝ (Fin A)) {θ : BanditState A}
    (hreg : θ ∈ banditRegularDomain σ_r) (hkap : 1 + kappa ≠ 0)
    {p μ_arm : Fin A → ℝ} (hp0 : ∀ a, 0 ≤ p a) (hpsum : ∑ a : Fin A, p a = 1)
    (hunbiased : ∀ a : Fin A, banditMean θ a = μ_arm a) :
    expectedCommutatorJacobian (banditQ lam kappa μ_p) (banditP σ_r) θ
        (banditEventMeasure p μ_arm σ_r)
        (bandit_commutator_integrable_and_bound μ_p hreg hkap hp0 hpsum).1
        (bandit_commutator_integrable_and_bound μ_p hreg hkap hp0 hpsum).2 = 0 := by
  ext x b
  · rw [expectedCommutatorJacobian_bandit_apply μ_p hreg hkap hp0 hpsum x]
    simp [banditCommutatorCoeff_def, hunbiased]
  · rw [expectedCommutatorJacobian_bandit_apply μ_p hreg hkap hp0 hpsum x]
    rfl

/-- Exact second-moment Gaussian identity `∫ (r - m)² dN(μ, σ_r²) = σ_r² + (μ - m)²`. -/
theorem integral_sub_sq_gaussianReal (μ m σ_r : ℝ) :
    ∫ r, (r - m) ^ 2 ∂gaussianReal μ ⟨σ_r ^ 2, sq_nonneg σ_r⟩ = σ_r ^ 2 + (μ - m) ^ 2 := by
  let v : ℝ≥0 := ⟨σ_r ^ 2, sq_nonneg σ_r⟩
  change ∫ r, (r - m) ^ 2 ∂gaussianReal μ v = σ_r ^ 2 + (μ - m) ^ 2
  have : IsProbabilityMeasure (gaussianReal μ v) := instIsProbabilityMeasureGaussianReal μ v
  have hmem2 : MemLp (fun r : ℝ ↦ r) 2 (gaussianReal μ v) := memLp_id_gaussianReal 2
  have hsq_int : Integrable (fun r : ℝ ↦ r ^ 2) (gaussianReal μ v) := hmem2.integrable_sq
  have h1_int : Integrable (fun r : ℝ ↦ r) (gaussianReal μ v) :=
    memLp_one_iff_integrable.mp (memLp_id_gaussianReal 1)
  have hv : (v : ℝ) = σ_r ^ 2 := rfl
  have hvar : ∫ r, (r - μ) ^ 2 ∂gaussianReal μ v = σ_r ^ 2 := by
    rw [← hv, ← variance_fun_id_gaussianReal (μ := μ) (v := v),
      variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal]
  have hexpand : (fun r : ℝ ↦ (r - m) ^ 2) =
      fun r ↦ ((r - μ) ^ 2 + 2 * (μ - m) * (r - μ)) + (μ - m) ^ 2 := by
    ext r; ring
  have hvar_int : Integrable (fun r : ℝ ↦ (r - μ) ^ 2) (gaussianReal μ v) := by
    have heq : (fun r : ℝ ↦ (r - μ) ^ 2) = fun r ↦ r ^ 2 - 2 * μ * r + μ ^ 2 := by ext r; ring
    rw [heq]
    exact (hsq_int.sub (h1_int.const_mul (2 * μ))).add (integrable_const _)
  have hlin_int : Integrable (fun r : ℝ ↦ 2 * (μ - m) * (r - μ)) (gaussianReal μ v) :=
    (h1_int.sub (integrable_const μ)).const_mul (2 * (μ - m))
  have h12 : ∫ r, ((r - μ) ^ 2 + 2 * (μ - m) * (r - μ)) ∂gaussianReal μ v = σ_r ^ 2 := by
    rw [integral_add (f := fun r ↦ (r - μ) ^ 2) (g := fun r ↦ 2 * (μ - m) * (r - μ))
        hvar_int hlin_int, hvar, integral_const_mul,
      integral_sub (f := fun r : ℝ ↦ r) (g := fun _ : ℝ ↦ μ) h1_int (integrable_const μ),
      integral_id_gaussianReal, integral_const, probReal_univ, one_smul]
    simp only [sub_self, mul_zero, add_zero]
  rw [hexpand,
    integral_add (f := fun r ↦ (r - μ) ^ 2 + 2 * (μ - m) * (r - μ)) (g := fun _ ↦ (μ - m) ^ 2)
      (hvar_int.add hlin_int) (integrable_const _),
    h12, integral_const, probReal_univ, one_smul]

/-- Second-moment Gaussian lower bound `σ_r² ≤ ∫ (r - m)² dN(μ, σ_r²)`. -/
theorem integral_sub_sq_gaussianReal_ge (μ m σ_r : ℝ) :
    σ_r ^ 2 ≤ ∫ r, (r - m) ^ 2 ∂gaussianReal μ ⟨σ_r ^ 2, sq_nonneg σ_r⟩ := by
  rw [integral_sub_sq_gaussianReal]
  linarith [sq_nonneg (μ - m)]

/-- Equality `∫ (r - m)² dN(μ, σ_r²) = σ_r²` holds if and only if `m = μ`. -/
theorem integral_sub_sq_gaussianReal_eq_iff (μ m σ_r : ℝ) :
    ∫ r, (r - m) ^ 2 ∂gaussianReal μ ⟨σ_r ^ 2, sq_nonneg σ_r⟩ = σ_r ^ 2 ↔ m = μ := by
  rw [integral_sub_sq_gaussianReal]
  constructor
  · intro h
    have : (μ - m) ^ 2 = 0 := by linarith
    exact (sub_eq_zero.mp (sq_eq_zero_iff.mp this)).symm
  · intro h; subst h; simp

/-- Per-arm variance-subspace Gramian lower-bound constant `μ₁^{2,(a)}`:
`(σ_r⁶ (κ (1 - λ) - λ)²) / ((v̂_a + σ_r²)⁴ (1 + κ)²)`. -/
noncomputable def banditArmMu1Sq (σ_r lam kappa vhat_a : ℝ) : ℝ :=
  (σ_r ^ 6 * (kappa * (1 - lam) - lam) ^ 2) / ((vhat_a + σ_r ^ 2) ^ 4 * (1 + kappa) ^ 2)

/-- Definitional unfolding of `banditArmMu1Sq`. -/
theorem banditArmMu1Sq_def (σ_r lam kappa vhat_a : ℝ) :
    banditArmMu1Sq σ_r lam kappa vhat_a =
      (σ_r ^ 6 * (kappa * (1 - lam) - lam) ^ 2) / ((vhat_a + σ_r ^ 2) ^ 4 * (1 + kappa) ^ 2) := by
  rw [banditArmMu1Sq]

/-- Nonnegativity of the per-arm Gramian constant `banditArmMu1Sq σ_r lam kappa vhat_a`. -/
theorem banditArmMu1Sq_nonneg (σ_r lam kappa vhat_a : ℝ) :
    0 ≤ banditArmMu1Sq σ_r lam kappa vhat_a := by
  rw [banditArmMu1Sq_def]
  have h1 : 0 ≤ σ_r ^ 6 := by rw [show (6 : ℕ) = 2 * 3 from rfl, pow_mul]; positivity
  have h2 : 0 ≤ (vhat_a + σ_r ^ 2) ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul]; positivity
  exact div_nonneg (mul_nonneg h1 (sq_nonneg _)) (mul_nonneg h2 (sq_nonneg _))

/-- Exact arm-averaged second-moment commutator Gramian quadratic form on `BanditState A`. -/
theorem banditGramian_eq {A : ℕ} {σ_r lam kappa : ℝ} (μ_p : EuclideanSpace ℝ (Fin A))
    {θ : BanditState A} (hreg : θ ∈ banditRegularDomain σ_r) (hkap : 1 + kappa ≠ 0)
    {p μ_arm : Fin A → ℝ} (hp0 : ∀ a, 0 ≤ p a) (hpsum : ∑ a : Fin A, p a = 1)
    (x : BanditState A) :
    ∫ e, ‖commutatorJacobian (fderiv ℝ (banditQ lam kappa μ_p) θ)
        (fderiv ℝ (banditP σ_r e) θ) x‖ ^ 2 ∂banditEventMeasure p μ_arm σ_r =
      ∑ a : Fin A,
        p a * (σ_r ^ 4 * (kappa * (1 - lam) - lam) ^ 2 /
          ((banditVar θ a + σ_r ^ 2) ^ 4 * (1 + kappa) ^ 2)) *
          (σ_r ^ 2 + (μ_arm a - banditMean θ a) ^ 2) * (banditVar x a) ^ 2 := by
  have hden : ∀ a : Fin A, banditVar θ a + σ_r ^ 2 ≠ 0 :=
    fun a ↦ by have := (mem_banditRegularDomain_iff σ_r θ).mp hreg a; linarith
  have hnorm_sq : ∀ e : Fin A × ℝ,
      ‖commutatorJacobian (fderiv ℝ (banditQ lam kappa μ_p) θ)
          (fderiv ℝ (banditP σ_r e) θ) x‖ ^ 2 =
        (banditCommutatorCoeff σ_r lam kappa θ e.1 e.2 * banditVar x e.1) ^ 2 := by
    intro e
    rw [commutatorJacobian_bandit σ_r lam kappa μ_p e.1 e.2 (hden e.1) hkap x,
      banditState_norm_sq, banditMean_banditStateMk, banditVar_banditStateMk, norm_zero,
      zero_pow two_ne_zero, add_zero, EuclideanSpace.norm_sq_eq]
    rw [Finset.sum_eq_single e.1]
    · simp only [↓reduceIte, Real.norm_eq_abs, mul_pow, sq_abs]
    · intro b _ hba; simp [hba]
    · intro hmem; exact absurd (Finset.mem_univ e.1) hmem
  simp_rw [hnorm_sq]
  have hmeas : StronglyMeasurable
      (fun e : Fin A × ℝ ↦ (banditCommutatorCoeff σ_r lam kappa θ e.1 e.2 *
        banditVar x e.1) ^ 2) := by
    refine (measurable_from_prod_countable_right fun a ↦
      Continuous.measurable ?_).stronglyMeasurable
    simp only [banditCommutatorCoeff_def]
    exact (((continuous_const.mul (continuous_id.sub continuous_const)).div_const _).mul_const
      _ |>.mul continuous_const).pow 2
  have harm_int : ∀ a : Fin A,
      Integrable (fun r : ℝ ↦ (banditCommutatorCoeff σ_r lam kappa θ a r * banditVar x a) ^ 2)
        (gaussianReal (μ_arm a) ⟨σ_r ^ 2, sq_nonneg σ_r⟩) := by
    intro a
    have : IsProbabilityMeasure (gaussianReal (μ_arm a) ⟨σ_r ^ 2, sq_nonneg σ_r⟩) :=
      instIsProbabilityMeasureGaussianReal _ _
    let ν := gaussianReal (μ_arm a) ⟨σ_r ^ 2, sq_nonneg σ_r⟩
    have h2 : Integrable (fun r : ℝ ↦ r ^ 2) ν := (memLp_id_gaussianReal 2).integrable_sq
    have h1 : Integrable (fun r : ℝ ↦ r) ν :=
      memLp_one_iff_integrable.mp (memLp_id_gaussianReal 1)
    let c : ℝ := (σ_r ^ 2 / (banditVar θ a + σ_r ^ 2) ^ 2) *
      ((kappa * (1 - lam) - lam) / (1 + kappa)) * banditVar x a
    have heq : (fun r : ℝ ↦ (banditCommutatorCoeff σ_r lam kappa θ a r * banditVar x a) ^ 2) =
        fun r ↦ c ^ 2 * (r ^ 2 - 2 * banditMean θ a * r + banditMean θ a ^ 2) := by
      ext r; simp only [banditCommutatorCoeff_def, c]; ring
    rw [heq]
    exact ((h2.sub (h1.const_mul (2 * banditMean θ a))).add (integrable_const _)).const_mul _
  have hint := integrable_banditEventMeasure μ_arm σ_r hp0 hpsum hmeas.aestronglyMeasurable harm_int
  rw [integral_banditEventMeasure μ_arm σ_r hp0 hpsum hint]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  let c : ℝ := (σ_r ^ 2 / (banditVar θ a + σ_r ^ 2) ^ 2) *
    ((kappa * (1 - lam) - lam) / (1 + kappa))
  have heq : (fun r : ℝ ↦ (banditCommutatorCoeff σ_r lam kappa θ a r * banditVar x a) ^ 2) =
      fun r ↦ (c ^ 2 * banditVar x a ^ 2) * (r - banditMean θ a) ^ 2 := by
    ext r; simp only [banditCommutatorCoeff_def, c]; ring
  rw [smul_eq_mul, heq, integral_const_mul, integral_sub_sq_gaussianReal]
  simp only [c]
  field_simp [hden a, hkap]

/-- Uniform Gramian lower bound on `banditVarSubspace A`:
`min_a (p_a * μ_1^{2,(a)}) * ‖x‖² ≤ ∫ ‖Σ_{(a,r)} x‖² dμ`. -/
theorem banditGramian_ge_min {A : ℕ} [NeZero A] {σ_r lam kappa : ℝ}
    (μ_p : EuclideanSpace ℝ (Fin A)) {θ : BanditState A}
    (hreg : θ ∈ banditRegularDomain σ_r) (hkap : 1 + kappa ≠ 0)
    {p μ_arm : Fin A → ℝ} (hp0 : ∀ a, 0 ≤ p a) (hpsum : ∑ a : Fin A, p a = 1)
    {x : BanditState A} (hx : x ∈ banditVarSubspace A) :
    (Finset.univ.inf' Finset.univ_nonempty (fun a ↦
      p a * banditArmMu1Sq σ_r lam kappa (banditVar θ a))) *
        ‖x‖ ^ 2 ≤
      ∫ e, ‖commutatorJacobian (fderiv ℝ (banditQ lam kappa μ_p) θ)
          (fderiv ℝ (banditP σ_r e) θ) x‖ ^ 2 ∂banditEventMeasure p μ_arm σ_r := by
  rw [banditGramian_eq μ_p hreg hkap hp0 hpsum x, norm_sq_eq_var_of_mem_banditVarSubspace hx,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  have hmin : Finset.univ.inf' Finset.univ_nonempty
      (fun b ↦ p b * banditArmMu1Sq σ_r lam kappa (banditVar θ b)) ≤
      p a * banditArmMu1Sq σ_r lam kappa (banditVar θ a) :=
    Finset.inf'_le _ (Finset.mem_univ a)
  have hterm : p a * banditArmMu1Sq σ_r lam kappa (banditVar θ a) * (banditVar x a) ^ 2 ≤
      p a * (σ_r ^ 4 * (kappa * (1 - lam) - lam) ^ 2 /
        ((banditVar θ a + σ_r ^ 2) ^ 4 * (1 + kappa) ^ 2)) *
        (σ_r ^ 2 + (μ_arm a - banditMean θ a) ^ 2) * (banditVar x a) ^ 2 := by
    have hcoeff_nn : 0 ≤ p a * (σ_r ^ 4 * (kappa * (1 - lam) - lam) ^ 2 /
        ((banditVar θ a + σ_r ^ 2) ^ 4 * (1 + kappa) ^ 2)) := by
      have h4 : 0 ≤ (banditVar θ a + σ_r ^ 2) ^ 4 := by
        rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul]; positivity
      exact mul_nonneg (hp0 a) (div_nonneg (mul_nonneg (by positivity) (sq_nonneg _))
        (mul_nonneg h4 (sq_nonneg _)))
    have hvar_lb : σ_r ^ 2 ≤ σ_r ^ 2 + (μ_arm a - banditMean θ a) ^ 2 := by
      linarith [sq_nonneg (μ_arm a - banditMean θ a)]
    have hmul_lb := mul_le_mul_of_nonneg_left hvar_lb hcoeff_nn
    have hrew : p a * (σ_r ^ 4 * (kappa * (1 - lam) - lam) ^ 2 /
        ((banditVar θ a + σ_r ^ 2) ^ 4 * (1 + kappa) ^ 2)) * σ_r ^ 2 =
        p a * banditArmMu1Sq σ_r lam kappa (banditVar θ a) := by
      rw [banditArmMu1Sq_def]; ring
    rw [hrew] at hmul_lb
    exact mul_le_mul_of_nonneg_right hmul_lb (sq_nonneg _)
  exact (mul_le_mul_of_nonneg_right hmin (sq_nonneg _)).trans hterm

/-- Full-rank characterization on `banditVarSubspace A`: the Gramian is strictly positive definite
on `banditVarSubspace A` if and only if every arm is explored (`∀ a, 0 < p a`). -/
theorem banditGramian_pos_iff {A : ℕ} [NeZero A] {σ_r lam kappa : ℝ}
    (μ_p : EuclideanSpace ℝ (Fin A)) {θ : BanditState A}
    (hσ : σ_r ≠ 0) (hreg : θ ∈ banditRegularDomain σ_r) (hkap : 1 + kappa ≠ 0)
    (hnondeg : kappa * (1 - lam) ≠ lam)
    {p μ_arm : Fin A → ℝ} (hp0 : ∀ a, 0 ≤ p a) (hpsum : ∑ a : Fin A, p a = 1) :
    (∀ x ∈ banditVarSubspace A, x ≠ 0 →
      0 < ∫ e, ‖commutatorJacobian (fderiv ℝ (banditQ lam kappa μ_p) θ)
        (fderiv ℝ (banditP σ_r e) θ) x‖ ^ 2 ∂banditEventMeasure p μ_arm σ_r) ↔
      ∀ a : Fin A, 0 < p a := by
  constructor
  · intro hpos a
    by_contra hle
    have hpa0 : p a = 0 := le_antisymm (not_lt.mp hle) (hp0 a)
    let x : BanditState A := banditStateMk 0 (WithLp.toLp 2 (Pi.single a 1))
    have hx_mem : x ∈ banditVarSubspace A := by rw [mem_banditVarSubspace_iff]; rfl
    have hx_ne : x ≠ 0 := by
      intro h0
      have := congrArg (fun u : EuclideanSpace ℝ (Fin A) ↦ u a) (congrArg banditVar h0)
      simp [x] at this
    have h0 := hpos x hx_mem hx_ne
    rw [banditGramian_eq μ_p hreg hkap hp0 hpsum x] at h0
    have hsum0 : (∑ b : Fin A,
        p b * (σ_r ^ 4 * (kappa * (1 - lam) - lam) ^ 2 /
          ((banditVar θ b + σ_r ^ 2) ^ 4 * (1 + kappa) ^ 2)) *
          (σ_r ^ 2 + (μ_arm b - banditMean θ b) ^ 2) * (banditVar x b) ^ 2) = 0 := by
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      by_cases hba : b = a
      · subst hba; simp [hpa0]
      · simp [x, hba]
    linarith
  · intro hpa x hx_mem hx_ne
    have hden_pos : ∀ a : Fin A, 0 < banditVar θ a + σ_r ^ 2 := fun a ↦ by
      have := (mem_banditRegularDomain_iff σ_r θ).mp hreg a; linarith
    have hmu1_pos : ∀ a : Fin A, 0 < p a * banditArmMu1Sq σ_r lam kappa (banditVar θ a) := by
      intro a
      rw [banditArmMu1Sq_def]
      refine mul_pos (hpa a) (div_pos (mul_pos (pow_pos (sq_pos_of_ne_zero hσ) 3 |>.trans_eq
        (by ring)) (sq_pos_of_ne_zero (sub_ne_zero.mpr hnondeg)))
        (mul_pos (pow_pos (hden_pos a) 4) (sq_pos_of_ne_zero hkap)))
    have hmin_pos : 0 < Finset.univ.inf' Finset.univ_nonempty
        (fun a ↦ p a * banditArmMu1Sq σ_r lam kappa (banditVar θ a)) :=
      (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun a _ ↦ hmu1_pos a
    have hx_sq_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx_ne)
    exact (mul_pos hmin_pos hx_sq_pos).trans_le
      (banditGramian_ge_min μ_p hreg hkap hp0 hpsum hx_mem)

end BanditGaussianGramian

end Papers.arxiv_2605_09968
