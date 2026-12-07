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

public import Papers.arxiv_2605_09968.DomainBanditsGramian

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Consolidation-Expansion Operator Mechanics: Bandit Equilibrium Collapse and Nonlinear Order-Gap

This module formalizes variance contraction of the expected step map on `ℝ^A × ℝ_+^A`, uniqueness
of the equilibrium `(μ_p, 0)`, nonlinear vanishing of `orderGap` on `banditMeanSubspace A`,
unboundedness of global Lipschitz constants over unbounded rewards, and exact variance-perturbation
commutator coordinates for Section 4.9 ("Bandits: Bayesian State with Posterior Contraction and Mean
Shrinkage") of Debashis Guha's preprint *"Consolidation-Expansion Operator Mechanics: A Unified
Framework for Adaptive Learning"* (`arXiv:2605.09968v2`), inside
`namespace Papers.arxiv_2605_09968`.

## Main declarations

- `expectedStepMap_bandit_var_le`, `expectedStepMap_bandit_unique_fixedPoint_on_nonneg`: variance
  contraction of `expectedStepMap` by `(1 + κ)⁻¹` on `banditNonnegVarSet A` and collapse of every
  fixed point in `ℝ^A × ℝ_+^A` to `(μ_p, 0)`.
- `orderGap_bandit_at_fixedPoint_meanSubspace`, `bandit_meanSubspace_orderGap_nondeg_fails`: exact
  vanishing of `orderGap` along mean perturbations around `(μ_p, 0)` and impossibility of positive
  local order-gap sensitivity on `banditMeanSubspace A` for `A ≥ 1`.
- `banditP_unbounded_lipschitz_over_rewards`: absence of a finite reward-uniform Lipschitz constant
  for `banditP` across unbounded real rewards.
- `gaussianReal_abs_sub_integral_pos`, `bandit_orderGap_var_coords`,
  `bandit_orderGap_var_coords_other`: positivity of centered Gaussian first absolute moments and
  exact coordinate formulas for the nonlinear commutator gap along `banditVarSubspace A`.

## Source correspondence

- `opmech_foundations.tex` (`arXiv:2605.09968v2`):
  - Section 4.9 ("Bandits: Bayesian State with Posterior Contraction and Mean Shrinkage",
    Equations `\eqref{eq:bayesian_expansion}`--`\eqref{eq:bandit_commutator}`):
    `expectedStepMap_bandit_var_le`, `expectedStepMap_bandit_unique_fixedPoint_on_nonneg`,
    `orderGap_bandit_at_fixedPoint_meanSubspace`, `bandit_meanSubspace_orderGap_nondeg_fails`,
    `banditP_unbounded_lipschitz_over_rewards`, `gaussianReal_abs_sub_integral_pos`,
    `bandit_orderGap_var_coords`, `bandit_orderGap_var_coords_other`.

## Formalization Notes

- **Mean-subspace degeneracy of nonlinear order-gap sensitivity (Section 4.9, lines 1805 and
  1850--1870 of `arXiv:2605.09968v2`)**: Section 4.9 states positive sensitivity on the mean
  subspace when $\hat\mu \neq \mu_{\mathrm{arm}}$. At the equilibrium $\theta^\star = (\mu_p, 0)$,
  `orderGap` vanishes identically along all mean perturbations $(dx_\mu, 0) \in \mathbb{R}^A \times
  \{0\}$ (`orderGap_bandit_at_fixedPoint_meanSubspace`), so no positive local order-gap sensitivity
  constant exists on `banditMeanSubspace A` (`bandit_meanSubspace_orderGap_nondeg_fails`).
- **Effective equilibrium collapse and unbounded reward Lipschitz envelope (Section 4.9, lines
  1767--1771, 1826, 1833, and 1844--1849 of `arXiv:2605.09968v2`)**: Section 4.9 refers to an
  effective equilibrium $\theta^\star_\infty = (\hat\mu^\infty, \hat\sigma^{2,\infty})$ with
  $\hat\mu^\infty_a = \mu_{\mathrm{arm},a} + O(\lambda)$ and $\hat\sigma_a^{2,\infty} > 0$, and
  invokes a uniform Lipschitz constant $L$ for $\{P_{(a,r)}\}$ under Gaussian rewards. On
  $\mathbb{R}^A \times \mathbb{R}_+^A$, both $P_{(a,r)}$ and $Q$ contract variances, so the unique
  fixed point of $T$ in `banditNonnegVarSet A` is $\theta^\star_\infty = \theta^\star = (\mu_p, 0)$
  (`expectedStepMap_bandit_unique_fixedPoint_on_nonneg`); moreover, over unbounded real rewards
  $r \in \mathbb{R}$, no single Lipschitz constant $L$ bounds $\{P_{(a,r)}\}$ uniformly
  (`banditP_unbounded_lipschitz_over_rewards`).
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2605_09968

attribute [local ext] banditState_ext

/-! ### Equilibrium Collapse, Mean-Subspace Vanishing, and Variance Perturbations -/

section BanditEquilibriumAndSensitivity

/-- Variance contraction of `expectedStepMap` on `banditNonnegVarSet A`: at every
`θ ∈ banditNonnegVarSet A`, each posterior variance coordinate of `expectedStepMap` remains
nonnegative and is bounded above by `(1 + κ)⁻¹ * banditVar θ b`. -/
theorem expectedStepMap_bandit_var_le {A : ℕ} {σ_r lam kappa : ℝ}
    (μ_p : EuclideanSpace ℝ (Fin A)) (hkap : 0 < kappa) (hσ : σ_r ≠ 0)
    {p μ_arm : Fin A → ℝ} (hp0 : ∀ a, 0 ≤ p a) (hpsum : ∑ a : Fin A, p a = 1)
    {θ : BanditState A} (hθ : θ ∈ banditNonnegVarSet A) (b : Fin A) :
    0 ≤ banditVar (expectedStepMap (banditQ lam kappa μ_p) (banditP σ_r)
        (banditEventMeasure p μ_arm σ_r) θ) b ∧
      banditVar (expectedStepMap (banditQ lam kappa μ_p) (banditP σ_r)
        (banditEventMeasure p μ_arm σ_r) θ) b ≤ (1 + kappa)⁻¹ * banditVar θ b := by
  have hint_comp : ∀ a : Fin A, Integrable (fun r : ℝ ↦
    banditQ lam kappa μ_p (banditP σ_r (a, r) θ))
      (gaussianReal (μ_arm a) ⟨σ_r ^ 2, sq_nonneg σ_r⟩) := by
    intro a
    have : IsProbabilityMeasure (gaussianReal (μ_arm a) ⟨σ_r ^ 2, sq_nonneg σ_r⟩) :=
      instIsProbabilityMeasureGaussianReal _ _
    have h1 : Integrable (fun r : ℝ ↦ r) (gaussianReal (μ_arm a) ⟨σ_r ^ 2, sq_nonneg σ_r⟩) :=
      memLp_one_iff_integrable.mp (memLp_id_gaussianReal 1)
    let L : ℝ →L[ℝ] BanditState A := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
      (banditStateMk (WithLp.toLp 2
        (Pi.single a ((1 - lam) * banditVar θ a / (banditVar θ a + σ_r ^ 2)))) 0)
    let c0 : BanditState A := banditStateMk
      (WithLp.toLp 2 fun c ↦
        if c = a then (1 - lam) * (banditMean θ a * σ_r ^ 2 / (banditVar θ a + σ_r ^ 2)) +
          lam * μ_p a
        else (1 - lam) * banditMean θ c + lam * μ_p c)
      ((1 + kappa)⁻¹ • (WithLp.toLp 2 fun c ↦
        if c = a then banditVar θ a * σ_r ^ 2 / (banditVar θ a + σ_r ^ 2) else banditVar θ c))
    have heq : (fun r : ℝ ↦ banditQ lam kappa μ_p (banditP σ_r (a, r) θ)) =
        fun r ↦ L r + c0 := by
      ext r c
      · change banditMean _ c = banditMean _ c
        simp only [banditMean_banditQ, banditMean_add, banditMean_banditStateMk,
          banditMean_banditP_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, L,
          ContinuousLinearMap.smulRight_apply, one_apply_eq_self, banditMean_smul,
          Pi.single_apply, c0]
        by_cases hca : c = a
        · subst hca; simp only [↓reduceIte]; ring
        · simp [hca]
      · change banditVar _ c = banditVar _ c
        simp only [banditVar_banditQ, banditVar_add, banditVar_banditStateMk,
          PiLp.smul_apply, smul_eq_mul, L, ContinuousLinearMap.smulRight_apply,
          one_apply_eq_self, banditVar_smul, banditVar_banditP_apply,
          smul_zero, zero_add, c0]
        by_cases hca : c = a
        · subst hca; simp
        · simp [hca]
    rw [heq]
    exact (L.integrable_comp h1).add (integrable_const c0)
  have hmeas : StronglyMeasurable (fun e : Fin A × ℝ ↦
    banditQ lam kappa μ_p (banditP σ_r e θ)) := by
    refine (measurable_from_prod_countable_right fun a ↦
      Continuous.measurable ?_).stronglyMeasurable
    have hfn_eq : (fun r : ℝ ↦ banditQ lam kappa μ_p (banditP σ_r (a, r) θ)) =
        (banditCoordEquiv A).symm ∘ fun r : ℝ ↦
          ((fun c : Fin A ↦ banditMean (banditQ lam kappa μ_p (banditP σ_r (a, r) θ)) c),
           (fun c : Fin A ↦ banditVar (banditQ lam kappa μ_p (banditP σ_r (a, r) θ)) c)) := by
      ext r c <;> rfl
    rw [hfn_eq]
    refine (banditCoordEquiv A).symm.continuous.comp (Continuous.prodMk ?_ ?_)
    · refine continuous_pi fun c ↦ ?_
      by_cases hca : c = a
      · subst hca
        simp only [banditMean_banditQ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          banditMean_banditP_apply, ↓reduceIte]
        exact (continuous_const.mul
          ((continuous_const.add (continuous_id.mul continuous_const)).div_const _)).add
          continuous_const
      · simp only [banditMean_banditQ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          banditMean_banditP_apply, hca, ↓reduceIte]
        exact continuous_const
    · refine continuous_pi fun c ↦ ?_
      simp only [banditVar_banditQ, PiLp.smul_apply, smul_eq_mul, banditVar_banditP_apply]
      exact continuous_const
  have hint := integrable_banditEventMeasure μ_arm σ_r hp0 hpsum hmeas.aestronglyMeasurable
    hint_comp
  let proj_vb : BanditState A →L[ℝ] ℝ := (ContinuousLinearMap.proj b).comp
    ((EuclideanSpace.equiv (Fin A) ℝ).toContinuousLinearMap.comp
      (WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin A)) (EuclideanSpace ℝ (Fin A))))
  have hproj_eq : banditVar (expectedStepMap (banditQ lam kappa μ_p) (banditP σ_r)
      (banditEventMeasure p μ_arm σ_r) θ) b =
      ∫ e, proj_vb (banditQ lam kappa μ_p (banditP σ_r e θ))
        ∂banditEventMeasure p μ_arm σ_r := by
    rw [expectedStepMap_def]
    change proj_vb (∫ e, banditQ lam kappa μ_p (banditP σ_r e θ)
      ∂banditEventMeasure p μ_arm σ_r) = _
    rw [← proj_vb.integral_comp_comm hint]
  rw [hproj_eq, integral_banditEventMeasure μ_arm σ_r hp0 hpsum (proj_vb.integrable_comp hint)]
  have hvb_nn : 0 ≤ banditVar θ b := (mem_banditNonnegVarSet_iff θ).mp hθ b
  have hσ2_pos : 0 < σ_r ^ 2 := sq_pos_of_ne_zero hσ
  have hden_pos : 0 < banditVar θ b + σ_r ^ 2 := by linarith
  have hfrac_nn : 0 ≤ banditVar θ b * σ_r ^ 2 / (banditVar θ b + σ_r ^ 2) :=
    div_nonneg (mul_nonneg hvb_nn hσ2_pos.le) hden_pos.le
  have hfrac_le : banditVar θ b * σ_r ^ 2 / (banditVar θ b + σ_r ^ 2) ≤ banditVar θ b := by
    rw [div_le_iff₀ hden_pos]
    nlinarith [sq_nonneg (banditVar θ b)]
  have heval_sum : (∑ a : Fin A, p a • ∫ r, proj_vb (banditQ lam kappa μ_p (banditP σ_r (a, r) θ))
      ∂gaussianReal (μ_arm a) ⟨σ_r ^ 2, sq_nonneg σ_r⟩) =
      (1 + kappa)⁻¹ * ((1 - p b) * banditVar θ b +
        p b * (banditVar θ b * σ_r ^ 2 / (banditVar θ b + σ_r ^ 2))) := by
    have hconst : ∀ a : Fin A,
        (∫ r, proj_vb (banditQ lam kappa μ_p (banditP σ_r (a, r) θ))
          ∂gaussianReal (μ_arm a) ⟨σ_r ^ 2, sq_nonneg σ_r⟩) =
        (1 + kappa)⁻¹ * (if b = a then banditVar θ b * σ_r ^ 2 / (banditVar θ b + σ_r ^ 2)
          else banditVar θ b) := by
      intro a
      have : IsProbabilityMeasure (gaussianReal (μ_arm a) ⟨σ_r ^ 2, sq_nonneg σ_r⟩) :=
        instIsProbabilityMeasureGaussianReal _ _
      have hfn : (fun r : ℝ ↦ proj_vb (banditQ lam kappa μ_p (banditP σ_r (a, r) θ))) =
          fun _ ↦ (1 + kappa)⁻¹ *
            (if b = a then banditVar θ b * σ_r ^ 2 / (banditVar θ b + σ_r ^ 2)
              else banditVar θ b) := by
        ext r
        simp only [proj_vb, ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe,
          Function.comp_apply, ContinuousLinearMap.proj_apply]
        change (banditVar (banditQ lam kappa μ_p (banditP σ_r (a, r) θ))) b = _
        rw [banditVar_banditQ, PiLp.smul_apply, smul_eq_mul, banditVar_banditP_apply]
      rw [hfn, integral_const, probReal_univ, one_smul]
    simp_rw [hconst, smul_eq_mul]
    have hsplit : ∑ a : Fin A, p a * ((1 + kappa)⁻¹ *
        (if b = a then banditVar θ b * σ_r ^ 2 / (banditVar θ b + σ_r ^ 2) else banditVar θ b)) =
        (1 + kappa)⁻¹ * (∑ a : Fin A, if a = b then
          p b * (banditVar θ b * σ_r ^ 2 / (banditVar θ b + σ_r ^ 2))
        else p a * banditVar θ b) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases hab : a = b
      · subst hab; simp; ring
      · simp [hab, Ne.symm hab]; ring
    rw [hsplit]
    congr 1
    have hsum_rest : (∑ a : Fin A, if a = b then p b * banditVar θ b else p a * banditVar θ b) =
        banditVar θ b := by
      have : (∑ a : Fin A, if a = b then p b * banditVar θ b else p a * banditVar θ b) =
          ∑ a : Fin A, p a * banditVar θ b := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        split_ifs with h <;> [subst h; rfl]
        rfl
      rw [this, ← Finset.sum_mul, hpsum, one_mul]
    have hdiff : (∑ a : Fin A, if a = b then
          p b * (banditVar θ b * σ_r ^ 2 / (banditVar θ b + σ_r ^ 2)) else p a * banditVar θ b) -
        ((1 - p b) * banditVar θ b +
          p b * (banditVar θ b * σ_r ^ 2 / (banditVar θ b + σ_r ^ 2))) = 0 := by
      have hs1 : (∑ a : Fin A, if a = b then
          p b * (banditVar θ b * σ_r ^ 2 / (banditVar θ b + σ_r ^ 2)) else p a * banditVar θ b) =
          p b * (banditVar θ b * σ_r ^ 2 / (banditVar θ b + σ_r ^ 2)) +
            ∑ a ∈ Finset.univ.erase b, p a * banditVar θ b := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ b)]
        simp only [↓reduceIte]
        congr 1
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        simp [(Finset.mem_erase.mp ha).1]
      have hs2 : (∑ a : Fin A, if a = b then p b * banditVar θ b else p a * banditVar θ b) =
          p b * banditVar θ b + ∑ a ∈ Finset.univ.erase b, p a * banditVar θ b := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ b)]
        simp only [↓reduceIte]
        congr 1
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        simp [(Finset.mem_erase.mp ha).1]
      linarith
    linarith
  rw [heval_sum]
  have h1p : 0 ≤ 1 - p b := by
    have : p b ≤ ∑ a : Fin A, p a := Finset.single_le_sum (fun a _ ↦ hp0 a) (Finset.mem_univ b)
    linarith
  have hkap_nn : 0 ≤ (1 + kappa)⁻¹ := inv_nonneg.mpr (by linarith)
  constructor
  · exact mul_nonneg hkap_nn (add_nonneg (mul_nonneg h1p hvb_nn) (mul_nonneg (hp0 b) hfrac_nn))
  · refine mul_le_mul_of_nonneg_left ?_ hkap_nn
    calc
      (1 - p b) * banditVar θ b +
          p b * (banditVar θ b * σ_r ^ 2 / (banditVar θ b + σ_r ^ 2))
        ≤ (1 - p b) * banditVar θ b + p b * banditVar θ b := by
            gcongr; exact hp0 b
      _ = banditVar θ b := by ring

/-- On the nonnegative-variance cone `banditNonnegVarSet A`, the unique fixed point of
`expectedStepMap` is the consolidation fixed point `θ★ = (μ_p, 0)`. -/
theorem expectedStepMap_bandit_unique_fixedPoint_on_nonneg {A : ℕ} {σ_r lam kappa : ℝ}
    (μ_p : EuclideanSpace ℝ (Fin A)) (hlam : lam ≠ 0) (hkap : 0 < kappa) (hσ : σ_r ≠ 0)
    {p μ_arm : Fin A → ℝ} (hp0 : ∀ a, 0 ≤ p a) (hpsum : ∑ a : Fin A, p a = 1)
    {θ : BanditState A} (hθ_nn : θ ∈ banditNonnegVarSet A) :
    expectedStepMap (banditQ lam kappa μ_p) (banditP σ_r)
        (banditEventMeasure p μ_arm σ_r) θ = θ ↔
      θ = banditStateMk μ_p 0 := by
  constructor
  · intro hfix
    have hv0 : banditVar θ = 0 := by
      ext b
      have hle := (expectedStepMap_bandit_var_le (lam := lam) (μ_arm := μ_arm)
        μ_p hkap hσ hp0 hpsum hθ_nn b).2
      rw [hfix] at hle
      have hmul : (1 + kappa) * banditVar θ b ≤ banditVar θ b := by
        calc
          (1 + kappa) * banditVar θ b
            ≤ (1 + kappa) * ((1 + kappa)⁻¹ * banditVar θ b) :=
              mul_le_mul_of_nonneg_left hle (by linarith)
          _ = banditVar θ b := by field_simp [(by linarith : 1 + kappa ≠ 0)]
      have : kappa * banditVar θ b ≤ 0 := by linarith
      have : banditVar θ b ≤ 0 := nonpos_of_mul_nonpos_right this hkap
      exact le_antisymm this ((mem_banditNonnegVarSet_iff θ).mp hθ_nn b)
    have hP_id : ∀ e : Fin A × ℝ, banditP σ_r e θ = θ := fun e ↦ banditP_at_zero_var hσ e hv0
    have hT_eq : expectedStepMap (banditQ lam kappa μ_p) (banditP σ_r)
        (banditEventMeasure p μ_arm σ_r) θ = banditQ lam kappa μ_p θ := by
      rw [expectedStepMap_def]
      simp_rw [hP_id]
      have : IsProbabilityMeasure (banditEventMeasure p μ_arm σ_r) :=
        isProbabilityMeasure_banditEventMeasure μ_arm σ_r hp0 hpsum
      rw [integral_const, probReal_univ, one_smul]
    rw [hT_eq] at hfix
    exact (banditQ_fixedPoint_iff hlam hkap.ne' (by linarith) μ_p θ).mp hfix
  · rintro rfl
    have hv0 : banditVar (banditStateMk μ_p (0 : EuclideanSpace ℝ (Fin A))) = 0 := by
      rw [banditVar_banditStateMk]
    have hQ_fix : banditQ lam kappa μ_p (banditStateMk μ_p 0) = banditStateMk μ_p 0 :=
      (banditQ_fixedPoint_iff hlam hkap.ne' (by linarith) μ_p _).mpr rfl
    have hQP : ∀ e : Fin A × ℝ,
        banditQ lam kappa μ_p (banditP σ_r e (banditStateMk μ_p 0)) = banditStateMk μ_p 0 := by
      intro e; rw [banditP_at_zero_var hσ e hv0, hQ_fix]
    rw [expectedStepMap_def]
    simp_rw [hQP]
    have : IsProbabilityMeasure (banditEventMeasure p μ_arm σ_r) :=
      isProbabilityMeasure_banditEventMeasure μ_arm σ_r hp0 hpsum
    rw [integral_const, probReal_univ, one_smul]

/-- At `θ★ = (μ_p, 0)` with `σ_r ≠ 0`, `orderGap` vanishes identically along `θ★ + x` for every
mean perturbation `x ∈ banditMeanSubspace A` and every event `(a, r)`. -/
theorem orderGap_bandit_at_fixedPoint_meanSubspace {A : ℕ} (σ_r lam kappa : ℝ)
    (hσ : σ_r ≠ 0) (μ_p : EuclideanSpace ℝ (Fin A)) {x : BanditState A}
    (hx : x ∈ banditMeanSubspace A) (e : Fin A × ℝ) :
    orderGap (banditQ lam kappa μ_p) (banditP σ_r) (banditStateMk μ_p 0 + x) e = 0 := by
  have hv_x : banditVar (banditStateMk μ_p 0 + x) = 0 := by
    rw [banditVar_add, banditVar_banditStateMk, (mem_banditMeanSubspace_iff x).mp hx, add_zero]
  have hv_Q : banditVar (banditQ lam kappa μ_p (banditStateMk μ_p 0 + x)) = 0 := by
    rw [banditVar_banditQ, hv_x, smul_zero]
  rw [orderGap_eq_norm, banditP_at_zero_var hσ e hv_x, banditP_at_zero_var hσ e hv_Q, sub_self,
    norm_zero]

/-- For `A ≥ 1` and `σ_r ≠ 0`, no positive local order-gap sensitivity bound
`μ * ‖θ - θ★‖ ≤ ∫ e, orderGap ...` can hold on `banditMeanSubspace A` around `θ★ = (μ_p, 0)`. -/
theorem bandit_meanSubspace_orderGap_nondeg_fails {A : ℕ} [NeZero A] (σ_r lam kappa : ℝ)
    (hσ : σ_r ≠ 0) (μ_p : EuclideanSpace ℝ (Fin A)) {p μ_arm : Fin A → ℝ} :
    ¬ ∃ r > 0, ∃ μ > 0, ∀ θ : BanditState A,
      θ - banditStateMk μ_p 0 ∈ banditMeanSubspace A →
      ‖θ - banditStateMk μ_p 0‖ ≤ r →
      μ * ‖θ - banditStateMk μ_p 0‖ ≤
        ∫ e, orderGap (banditQ lam kappa μ_p) (banditP σ_r) θ e
          ∂banditEventMeasure p μ_arm σ_r := by
  rintro ⟨r, hr, μ, hμ, hbound⟩
  let u : BanditState A := banditStateMk (WithLp.toLp 2 (Pi.single 0 1)) 0
  have hu_norm : ‖u‖ = 1 := by
    have hsq : ‖u‖ ^ 2 = 1 := by
      rw [banditState_norm_sq, banditMean_banditStateMk, banditVar_banditStateMk, norm_zero,
        zero_pow two_ne_zero, add_zero, EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs, Pi.single_apply]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro c _ hc; simp [hc]
      · intro h0; exact absurd (Finset.mem_univ 0) h0
    nlinarith [norm_nonneg u]
  let x : BanditState A := r • u
  have hx_mem : x ∈ banditMeanSubspace A := by
    rw [mem_banditMeanSubspace_iff, banditVar_smul]; simp [u]
  have hx_norm : ‖x‖ = r := by rw [norm_smul, hu_norm, Real.norm_of_nonneg hr.le, mul_one]
  let θ : BanditState A := banditStateMk μ_p 0 + x
  have hdiff : θ - banditStateMk μ_p 0 = x := add_sub_cancel_left _ _
  have hle := hbound θ (hdiff ▸ hx_mem) (hdiff ▸ hx_norm.le)
  have hogap0 : (∫ e, orderGap (banditQ lam kappa μ_p) (banditP σ_r) θ e
      ∂banditEventMeasure p μ_arm σ_r) = 0 := by
    have hpt : (fun e ↦ orderGap (banditQ lam kappa μ_p) (banditP σ_r) θ e) = 0 := by
      ext e; exact orderGap_bandit_at_fixedPoint_meanSubspace σ_r lam kappa hσ μ_p hx_mem e
    rw [hpt]
    exact integral_zero _ _
  rw [hdiff, hx_norm, hogap0] at hle
  nlinarith

/-- For `A ≥ 1`, `σ_r ≠ 0`, and any candidate constant `L : ℝ`, there exist a reward `r : ℝ` and
states `θ₁, θ₂ ∈ banditNonnegVarSet A` with
`L * ‖θ₁ - θ₂‖ < ‖banditP σ_r (0, r) θ₁ - banditP σ_r (0, r) θ₂‖`. -/
theorem banditP_unbounded_lipschitz_over_rewards {A : ℕ} [NeZero A] {σ_r : ℝ} (hσ : σ_r ≠ 0)
    (L : ℝ) :
    ∃ r : ℝ, ∃ θ₁ ∈ banditNonnegVarSet A, ∃ θ₂ ∈ banditNonnegVarSet A,
      L * ‖θ₁ - θ₂‖ < ‖banditP σ_r (0, r) θ₁ - banditP σ_r (0, r) θ₂‖ := by
  let θ₁ : BanditState A := 0
  let v₂ : EuclideanSpace ℝ (Fin A) := WithLp.toLp 2 (Pi.single 0 (σ_r ^ 2))
  let θ₂ : BanditState A := banditStateMk 0 v₂
  have hσ2 : 0 < σ_r ^ 2 := sq_pos_of_ne_zero hσ
  have hθ₁ : θ₁ ∈ banditNonnegVarSet A :=
    (mem_banditNonnegVarSet_iff θ₁).mpr fun b ↦ by simp [θ₁]
  have hθ₂ : θ₂ ∈ banditNonnegVarSet A := (mem_banditNonnegVarSet_iff θ₂).mpr fun b ↦ by
    simp only [θ₂, banditVar_banditStateMk, v₂, PiLp.toLp_apply, Pi.single_apply]
    split_ifs <;> [exact hσ2.le; exact le_rfl]
  have hnorm_diff : ‖θ₁ - θ₂‖ = σ_r ^ 2 := by
    have hsq : ‖θ₁ - θ₂‖ ^ 2 = (σ_r ^ 2) ^ 2 := by
      rw [banditState_norm_sq, banditMean_sub, banditVar_sub, banditMean_zero,
        banditMean_banditStateMk, sub_zero, norm_zero, zero_pow two_ne_zero, zero_add,
        banditVar_zero, banditVar_banditStateMk, zero_sub, norm_neg, EuclideanSpace.norm_sq_eq]
      simp only [v₂, Real.norm_eq_abs, sq_abs, Pi.single_apply]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro b _ hb; simp [hb]
      · intro h0; exact absurd (Finset.mem_univ 0) h0
    have : 0 ≤ ‖θ₁ - θ₂‖ := norm_nonneg _
    nlinarith
  let r : ℝ := 2 * (max L 0 + 1) * σ_r ^ 2
  refine ⟨r, θ₁, hθ₁, θ₂, hθ₂, ?_⟩
  have hcomp : |banditMean (banditP σ_r (0, r) θ₁ - banditP σ_r (0, r) θ₂) 0| ≤
      ‖banditP σ_r (0, r) θ₁ - banditP σ_r (0, r) θ₂‖ := by
    have h1 : |banditMean (banditP σ_r (0, r) θ₁ - banditP σ_r (0, r) θ₂) 0| ≤
        ‖banditMean (banditP σ_r (0, r) θ₁ - banditP σ_r (0, r) θ₂)‖ :=
      (PiLp.norm_apply_le _ 0).trans_eq' (Real.norm_eq_abs _)
    have h2 : ‖banditMean (banditP σ_r (0, r) θ₁ - banditP σ_r (0, r) θ₂)‖ ≤
        ‖banditP σ_r (0, r) θ₁ - banditP σ_r (0, r) θ₂‖ := by
      have := banditState_norm_sq (banditP σ_r (0, r) θ₁ - banditP σ_r (0, r) θ₂)
      nlinarith [sq_nonneg ‖banditVar (banditP σ_r (0, r) θ₁ - banditP σ_r (0, r) θ₂)‖,
        norm_nonneg (banditMean (banditP σ_r (0, r) θ₁ - banditP σ_r (0, r) θ₂)),
        norm_nonneg (banditP σ_r (0, r) θ₁ - banditP σ_r (0, r) θ₂)]
    exact h1.trans h2
  have hval : banditMean (banditP σ_r (0, r) θ₁ - banditP σ_r (0, r) θ₂) 0 =
      -((max L 0 + 1) * σ_r ^ 2) := by
    simp only [banditMean_sub, PiLp.sub_apply, banditMean_banditP_apply, ↓reduceIte,
      banditMean_zero, banditVar_zero, PiLp.zero_apply, zero_mul, mul_zero, add_zero, zero_div,
      banditMean_banditStateMk, banditVar_banditStateMk, θ₁, θ₂, v₂, PiLp.toLp_apply, zero_sub]
    simp only [Pi.single_apply, ↓reduceIte]
    have hden : σ_r ^ 2 + σ_r ^ 2 ≠ 0 := by linarith
    dsimp only [r]
    field_simp [hden]
    ring
  rw [hval, abs_neg, abs_of_pos (mul_pos (by linarith [le_max_right L 0]) hσ2)] at hcomp
  rw [hnorm_diff]
  nlinarith [le_max_left L 0]

/-- Strict positivity of the centered first absolute moment under nondegenerate Gaussian law. -/
theorem gaussianReal_abs_sub_integral_pos {μ c σ_r : ℝ} (hσ : σ_r ≠ 0) :
    0 < ∫ r, |r - c| ∂gaussianReal μ ⟨σ_r ^ 2, sq_nonneg σ_r⟩ := by
  let ν := gaussianReal μ ⟨σ_r ^ 2, sq_nonneg σ_r⟩
  have : IsProbabilityMeasure ν := instIsProbabilityMeasureGaussianReal _ _
  have h1 : Integrable (fun r : ℝ ↦ r) ν := memLp_one_iff_integrable.mp (memLp_id_gaussianReal 1)
  have hint : Integrable (fun r : ℝ ↦ |r - c|) ν := (h1.sub (integrable_const c)).norm
  have hnn : 0 ≤ ∫ r, |r - c| ∂ν := integral_nonneg fun _ ↦ abs_nonneg _
  refine lt_of_le_of_ne hnn ?_
  intro heq
  have hae : (fun r : ℝ ↦ |r - c|) =ᵐ[ν] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ abs_nonneg _) hint).mp heq.symm
  have hae_sq : (fun r : ℝ ↦ (r - c) ^ 2) =ᵐ[ν] 0 := hae.mono fun r hr ↦ by
    have h0 : r - c = 0 := abs_eq_zero.mp hr
    simp [h0]
  have hint_sq0 : ∫ r, (r - c) ^ 2 ∂ν = 0 := by
    rw [integral_congr_ae hae_sq]
    exact integral_zero ℝ ℝ
  have hpos := integral_sub_sq_gaussianReal_ge μ c σ_r
  have hσ2 : 0 < σ_r ^ 2 := sq_pos_of_ne_zero hσ
  linarith

/-- Exact coordinate commutator gap along variance perturbations at `(μ_p, 0)`. -/
theorem bandit_orderGap_var_coords {A : ℕ} {σ_r lam kappa : ℝ}
    (μ_p : EuclideanSpace ℝ (Fin A)) (a : Fin A) (r : ℝ) {x : BanditState A}
    (hx : x ∈ banditVarSubspace A) (hkap : 1 + kappa ≠ 0)
    (hd1 : banditVar x a + σ_r ^ 2 ≠ 0) (hd2 : banditVar x a + (1 + kappa) * σ_r ^ 2 ≠ 0) :
    banditMean (banditQ lam kappa μ_p (banditP σ_r (a, r) (banditStateMk μ_p 0 + x)) -
        banditP σ_r (a, r) (banditQ lam kappa μ_p (banditStateMk μ_p 0 + x))) a =
      (r - μ_p a) * banditVar x a *
        (((kappa * (1 - lam) - lam) * σ_r ^ 2 - lam * banditVar x a) /
          ((banditVar x a + σ_r ^ 2) * (banditVar x a + (1 + kappa) * σ_r ^ 2))) ∧
    banditVar (banditQ lam kappa μ_p (banditP σ_r (a, r) (banditStateMk μ_p 0 + x)) -
        banditP σ_r (a, r) (banditQ lam kappa μ_p (banditStateMk μ_p 0 + x))) a =
      -(kappa * (banditVar x a) ^ 2 * σ_r ^ 2 /
        ((1 + kappa) * (banditVar x a + σ_r ^ 2) * (banditVar x a + (1 + kappa) * σ_r ^ 2))) := by
  have hxμ : banditMean x = 0 := (mem_banditVarSubspace_iff x).mp hx
  have hd_q : (1 + kappa)⁻¹ * banditVar x a + σ_r ^ 2 ≠ 0 := by
    intro h0
    apply hd2
    have hmul := congrArg (fun t ↦ (1 + kappa) * t) h0
    simp only [mul_zero] at hmul
    rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hkap, one_mul] at hmul
    exact hmul
  have hden_rw : (1 + kappa)⁻¹ * banditVar x a + σ_r ^ 2 =
      (banditVar x a + (1 + kappa) * σ_r ^ 2) / (1 + kappa) := by
    field_simp [hkap]
  have hd2' : σ_r ^ 2 + σ_r ^ 2 * kappa + banditVar x a ≠ 0 := by
    intro h; apply hd2; linear_combination h
  constructor
  · simp only [banditMean_sub, PiLp.sub_apply, banditMean_banditQ, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, banditMean_banditP_apply, ↓reduceIte,
      banditMean_add, banditMean_banditStateMk, hxμ, add_zero,
      banditVar_add, banditVar_banditStateMk, zero_add, banditVar_banditQ]
    rw [hden_rw]
    field_simp (disch := grind)
    ring
  · simp only [banditVar_sub, PiLp.sub_apply, banditVar_banditQ, PiLp.smul_apply, smul_eq_mul,
      banditVar_banditP_apply, ↓reduceIte, banditVar_add, banditVar_banditStateMk, zero_add]
    rw [hden_rw]
    field_simp (disch := grind)
    ring

/-- Vanishing of off-arm coordinates of the commutator gap along variance perturbations. -/
theorem bandit_orderGap_var_coords_other {A : ℕ} {σ_r lam kappa : ℝ}
    (μ_p : EuclideanSpace ℝ (Fin A)) (a b : Fin A) (hba : b ≠ a) (r : ℝ)
    {x : BanditState A} (hx : x ∈ banditVarSubspace A) :
    banditMean (banditQ lam kappa μ_p (banditP σ_r (a, r) (banditStateMk μ_p 0 + x)) -
        banditP σ_r (a, r) (banditQ lam kappa μ_p (banditStateMk μ_p 0 + x))) b = 0 ∧
    banditVar (banditQ lam kappa μ_p (banditP σ_r (a, r) (banditStateMk μ_p 0 + x)) -
        banditP σ_r (a, r) (banditQ lam kappa μ_p (banditStateMk μ_p 0 + x))) b = 0 := by
  have hxμ : banditMean x = 0 := (mem_banditVarSubspace_iff x).mp hx
  constructor
  · simp only [banditMean_sub, PiLp.sub_apply, banditMean_banditQ, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, banditMean_banditP_apply, hba, ↓reduceIte,
      banditMean_add, banditMean_banditStateMk, hxμ, add_zero]
    ring
  · simp only [banditVar_sub, PiLp.sub_apply, banditVar_banditQ, PiLp.smul_apply, smul_eq_mul,
      banditVar_banditP_apply, hba, ↓reduceIte, banditVar_add, banditVar_banditStateMk, zero_add]
    ring


end BanditEquilibriumAndSensitivity

end Papers.arxiv_2605_09968
