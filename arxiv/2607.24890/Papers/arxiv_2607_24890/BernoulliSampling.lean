module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul W. Vos, "A New Look at the Classical
   Estimation Problem", arXiv:2607.24890v1, https://arxiv.org/abs/2607.24890. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Binomial
public import Papers.arxiv_2607_24890.ScoreBounds
public import Papers.arxiv_2607_24890.SufficiencyCurvature
public import Papers.arxiv_2607_24890.UnbiasedHilbert
public import TauCeti.Probability.Distributions.NegativeBinomial.Transforms

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.RingTheory.Polynomial.Bernstein

/-!
# Bernoulli Sampling Plans, UMVUEs, and Odds-Ratio Inference

Formalization in Lean with standard axioms of Sections 4.3 (`\label{subsec:example2}`,
`\eqref{eq:bernoulli-score}`) and 5.4 (`\label{subsec:odds}`, `\eqref{eq:odds-boundary}`) of
Paul W. Vos, *A New Look at the Classical Estimation Problem* (`arXiv:2607.24890v2`).

## Main declarations
- Section 4.3: `bernoulliPlanLikelihood`, `bernoulliPlanScore`,
  `deriv_log_bernoulliPlanLikelihood_eq_bernoulliPlanScore`, `bernoulliPlan_mean_and_fisherInfo`.
- Plan (a): `binomialMeasure`, `isOneParamExpFamily_binomialMeasure`,
  `binomialMeasure_mean_variance_fisherInfo`, `binomial_standardizedScore_zero`,
  `binomial_standardizedScore_zero_eq`, `binomial_standardizedScore_zero_levelSet`.
- Plan (b): `negBinomMeasure`, `isOneParamExpFamily_negBinomMeasure`,
  `negBinomMeasure_mean_variance_fisherInfo`, `negBinom_cramer_rao_bound`,
  `negBinom_cramer_rao_attained_iff`, `negBinom_umvue_theta`.
- Section 5.4: `binomialThetaSqEst_isUmvue`, `binomialThetaSqEst_eq_condExp_bernoulliPi`,
  `binomialVarMeanEst_isUmvue`, `binomial_unbiased_iff_exists_poly_degree_le`,
  `no_unbiased_oddsRatio_binomial`, `plugin_oddsRatio_integral_top`,
  `binomial_odds_standardizedScore_zero_eq`, `binomial_odds_standardizedScore_zero_levelSet`.

## Source correspondence & errata
- `NewLookAtClassicalEstimation.tex`: Sections 4.3 & 5.4.
  Errata: none.
-/
public section
open Filter MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal Topology ProbabilityTheory BigOperators unitInterval
namespace Papers.arxiv_2607_24890
private lemma hasDerivAt_one_sub (θ : ℝ) : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) θ :=
  ((hasDerivAt_const θ (1 : ℝ)).sub (hasDerivAt_id θ)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by ring)
/-! ### Section 4.3: Common Bernoulli stopping-rule likelihood and score -/
section BernoulliStoppingPlans
/-- Stopping-rule likelihood $\ell_\theta(s) = \theta^{T(s)}(1 - \theta)^{N(s) - T(s)}$. -/
@[expose] def bernoulliPlanLikelihood {S : Type*} (N T : S → ℕ) (θ : ℝ) (s : S) : ℝ :=
  θ ^ T s * (1 - θ) ^ (N s - T s)
lemma bernoulliPlanLikelihood_def {S : Type*} (N T : S → ℕ) (θ : ℝ) :
    bernoulliPlanLikelihood N T θ = fun s ↦ θ ^ T s * (1 - θ) ^ (N s - T s) := rfl
@[simp, grind =] theorem bernoulliPlanLikelihood_apply {S : Type*} (N T : S → ℕ) (θ : ℝ) (s : S) :
    bernoulliPlanLikelihood N T θ s = θ ^ T s * (1 - θ) ^ (N s - T s) := rfl
/-- Stopping-rule score $\gamma_\theta^{(1)}(s) = T(s)/\theta - (N(s) - T(s))/(1 - \theta)$. -/
@[expose] noncomputable def bernoulliPlanScore {S : Type*} (N T : S → ℕ) (θ : ℝ) (s : S) : ℝ :=
  (T s : ℝ) / θ - ((N s - T s : ℕ) : ℝ) / (1 - θ)
lemma bernoulliPlanScore_def {S : Type*} (N T : S → ℕ) (θ : ℝ) :
    bernoulliPlanScore N T θ = fun s ↦ (T s : ℝ) / θ - ((N s - T s : ℕ) : ℝ) / (1 - θ) := rfl
@[simp, grind =] theorem bernoulliPlanScore_apply {S : Type*} (N T : S → ℕ) (θ : ℝ) (s : S) :
    bernoulliPlanScore N T θ s = (T s : ℝ) / θ - ((N s - T s : ℕ) : ℝ) / (1 - θ) := rfl
/-- On $\Theta = (0, 1)$, the log-likelihood derivative $(\log \ell_\theta(s))'$ equals
`bernoulliPlanScore N T θ s`. -/
theorem deriv_log_bernoulliPlanLikelihood_eq_bernoulliPlanScore {S : Type*} (N T : S → ℕ)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (s : S) :
    deriv (fun u ↦ Real.log (bernoulliPlanLikelihood N T u s)) θ =
      bernoulliPlanScore N T θ s := by
  have hev : (fun u ↦ Real.log (bernoulliPlanLikelihood N T u s)) =ᶠ[𝓝 θ]
      fun u ↦ (T s : ℝ) * Real.log u + ((N s - T s : ℕ) : ℝ) * Real.log (1 - u) := by
    filter_upwards [isOpen_Ioo.mem_nhds hθ] with u hu
    rw [bernoulliPlanLikelihood_apply, Real.log_mul (pow_ne_zero _ hu.1.ne')
      (pow_ne_zero _ (sub_pos.mpr hu.2).ne'), Real.log_pow, Real.log_pow]
  have hd : HasDerivAt
      (fun u ↦ (T s : ℝ) * Real.log u + ((N s - T s : ℕ) : ℝ) * Real.log (1 - u))
      ((T s : ℝ) * θ⁻¹ + ((N s - T s : ℕ) : ℝ) * ((1 - θ)⁻¹ * (-1))) θ :=
    (((Real.hasDerivAt_log hθ.1.ne').const_mul (T s : ℝ)).add
      (((Real.hasDerivAt_log (sub_pos.mpr hθ.2).ne').comp θ (hasDerivAt_one_sub θ)).const_mul
        ((N s - T s : ℕ) : ℝ))).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  rw [hev.deriv_eq, hd.deriv, bernoulliPlanScore_apply]; ring
/-- Second log-likelihood derivative $L_\theta''(s) = -T(s)/\theta^2 - V(s)/(1-\theta)^2$ on
$(0, 1)$, where $V(s) = N(s) - T(s)$. -/
theorem iteratedDeriv_two_log_bernoulliPlanLikelihood {S : Type*} (N T : S → ℕ)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (s : S) :
    iteratedDeriv 2 (fun u ↦ Real.log (bernoulliPlanLikelihood N T u s)) θ =
      -(T s : ℝ) / θ ^ 2 - ((N s - T s : ℕ) : ℝ) / (1 - θ) ^ 2 := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hev : deriv (fun u ↦ Real.log (bernoulliPlanLikelihood N T u s)) =ᶠ[𝓝 θ]
      fun u ↦ (T s : ℝ) * u⁻¹ - ((N s - T s : ℕ) : ℝ) * (1 - u)⁻¹ := by
    filter_upwards [isOpen_Ioo.mem_nhds hθ] with u hu
    rw [deriv_log_bernoulliPlanLikelihood_eq_bernoulliPlanScore N T hu s,
      bernoulliPlanScore_apply, div_eq_mul_inv, div_eq_mul_inv]
  have hd : HasDerivAt
      (fun u ↦ (T s : ℝ) * u⁻¹ - ((N s - T s : ℕ) : ℝ) * (1 - u)⁻¹)
      ((T s : ℝ) * (-(θ ^ 2)⁻¹) - ((N s - T s : ℕ) : ℝ) * (-((1 - θ) ^ 2)⁻¹ * (-1))) θ :=
    (((hasDerivAt_inv hθ.1.ne').const_mul (T s : ℝ)).sub
      (((hasDerivAt_inv (sub_pos.mpr hθ.2).ne').comp θ (hasDerivAt_one_sub θ)).const_mul
        ((N s - T s : ℕ) : ℝ))).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  rw [hev.deriv_eq, hd.deriv]; field_simp [hθ.1.ne', (sub_pos.mpr hθ.2).ne']
/-- Moment balance $\mathbb{E}_\theta[T]/\theta = \mathbb{E}_\theta[V]/(1-\theta)$ and Fisher
information formula $I(\theta) = \mathbb{E}_\theta[T]/\theta^2 + \mathbb{E}_\theta[V]/(1-\theta)^2$
for any Bernoulli stopping plan satisfying $\mathbb{E}_\theta[\gamma_\theta^{(1)}] = 0$ and
$\mathbb{E}_\theta[L_\theta''] = -I(\theta)$. -/
theorem bernoulliPlan_mean_and_fisherInfo {S : Type*} [MeasurableSpace S] (N T : S → ℕ)
    {P : ℝ → Measure S} {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hT_int : Integrable (fun s ↦ (T s : ℝ)) (P θ))
    (hV_int : Integrable (fun s ↦ ((N s - T s : ℕ) : ℝ)) (P θ))
    (hscore_zero : ∫ s, bernoulliPlanScore N T θ s ∂(P θ) = 0) {I_val : ℝ}
    (hitem13 : ∫ s, iteratedDeriv 2 (fun u ↦ Real.log (bernoulliPlanLikelihood N T u s)) θ
      ∂(P θ) = -I_val) :
    (∫ s, (T s : ℝ) ∂(P θ)) / θ = (∫ s, ((N s - T s : ℕ) : ℝ) ∂(P θ)) / (1 - θ) ∧
      I_val = (∫ s, (T s : ℝ) ∂(P θ)) / θ ^ 2 +
        (∫ s, ((N s - T s : ℕ) : ℝ) ∂(P θ)) / (1 - θ) ^ 2 := by
  have h1 : ∫ s, bernoulliPlanScore N T θ s ∂(P θ) =
      (∫ s, (T s : ℝ) ∂(P θ)) / θ - (∫ s, ((N s - T s : ℕ) : ℝ) ∂(P θ)) / (1 - θ) := by
    simp only [bernoulliPlanScore_apply, div_eq_mul_inv]
    rw [integral_sub (hT_int.mul_const _) (hV_int.mul_const _), integral_mul_const,
      integral_mul_const]
  have h2 : ∫ s, iteratedDeriv 2 (fun u ↦ Real.log (bernoulliPlanLikelihood N T u s)) θ ∂(P θ) =
      -((∫ s, (T s : ℝ) ∂(P θ)) / θ ^ 2 +
        (∫ s, ((N s - T s : ℕ) : ℝ) ∂(P θ)) / (1 - θ) ^ 2) := by
    have h1' : Integrable (fun s ↦ -((T s : ℝ) * (θ ^ 2)⁻¹)) (P θ) := (hT_int.mul_const _).neg
    simp_rw [iteratedDeriv_two_log_bernoulliPlanLikelihood N T hθ, neg_div, div_eq_mul_inv]
    rw [integral_sub h1' (hV_int.mul_const _), integral_neg, integral_mul_const,
      integral_mul_const]; ring
  exact ⟨sub_eq_zero.mp (h1 ▸ hscore_zero), by linarith [h2.symm.trans hitem13]⟩

end BernoulliStoppingPlans

/-! ### Plan (a): Binomial $(n, \theta)$ sampling on `Fin (n + 1)` -/
section BinomialPlan
/-- Clamps a real parameter $\theta$ into the unit interval $[0, 1]$. -/
@[expose] noncomputable def clampUnitInterval (θ : ℝ) : unitInterval :=
  ⟨max 0 (min 1 θ), le_max_left 0 _, max_le zero_le_one (min_le_left 1 θ)⟩
private lemma coe_clampUnitInterval_of_mem {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    (clampUnitInterval θ : ℝ) = θ := by
  change max 0 (min 1 θ) = θ; rw [min_eq_right hθ.2.le, max_eq_right hθ.1.le]
private lemma measurableEmbedding_finVal (n : ℕ) :
    MeasurableEmbedding (Fin.val : Fin (n + 1) → ℕ) :=
  ⟨Fin.val_injective, Measurable.of_discrete, fun _ _ ↦ MeasurableSet.of_discrete⟩

/-- Binomial law $\mathrm{Binomial}(n, \theta)$ on `Fin (n + 1)` obtained by restricting
`ProbabilityTheory.binomial n` along `Fin.val`. -/
@[expose] noncomputable def binomialMeasure (n : ℕ) (θ : ℝ) : Measure (Fin (n + 1)) :=
  (ProbabilityTheory.binomial n (clampUnitInterval θ)).comap Fin.val
lemma binomialMeasure_def (n : ℕ) (θ : ℝ) :
    binomialMeasure n θ = (ProbabilityTheory.binomial n (clampUnitInterval θ)).comap Fin.val := rfl
instance isProbabilityMeasure_binomialMeasure (n : ℕ) (θ : ℝ) :
    IsProbabilityMeasure (binomialMeasure n θ) := by
  refine ⟨?_⟩
  rw [binomialMeasure_def, (measurableEmbedding_finVal n).comap_apply, Set.image_univ,
    show Set.range (Fin.val : Fin (n + 1) → ℕ) = Set.Iic n by ext k; simp]
  have hcompl : ProbabilityTheory.binomial n (clampUnitInterval θ) (Set.Iic n)ᶜ = 0 := by
    rw [measure_null_iff_singleton (Set.to_countable _)]
    intro k hk
    rw [ProbabilityTheory.binomial_singleton,
      Nat.choose_eq_zero_of_lt (by simpa [Set.mem_Iic] using hk)]; simp
  have hsum := measure_add_measure_compl (s := Set.Iic n) MeasurableSet.of_discrete
    (μ := ProbabilityTheory.binomial n (clampUnitInterval θ))
  rwa [hcompl, add_zero, (ProbabilityTheory.isProbabilityMeasure_binomial
    (n := n) (p := clampUnitInterval θ)).measure_univ] at hsum

/-- Exact singleton probability mass of `binomialMeasure n θ` for $\theta \in (0, 1)$. -/
theorem binomialMeasure_singleton (n : ℕ) {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (y : Fin (n + 1)) :
    binomialMeasure n θ {y} =
      ENNReal.ofReal ((n.choose y.1 : ℝ) * θ ^ y.1 * (1 - θ) ^ (n - y.1)) := by
  rw [binomialMeasure_def, (measurableEmbedding_finVal n).comap_apply, Set.image_singleton,
    ProbabilityTheory.binomial_singleton, coe_clampUnitInterval_of_mem hθ]

/-- Finite-sum expectation formula under `binomialMeasure n θ` for $\theta \in (0, 1)$. -/
theorem integral_binomialMeasure (n : ℕ) {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (f : Fin (n + 1) → ℝ) :
    ∫ y, f y ∂(binomialMeasure n θ) =
      ∑ y : Fin (n + 1), (n.choose y.1 : ℝ) * θ ^ y.1 * (1 - θ) ^ (n - y.1) * f y := by
  rw [integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hnn : 0 ≤ (n.choose y.1 : ℝ) * θ ^ y.1 * (1 - θ) ^ (n - y.1) := by
    have := hθ.1.le; have := sub_nonneg.mpr hθ.2.le; positivity
  rw [Measure.real, binomialMeasure_singleton n hθ y, ENNReal.toReal_ofReal hnn, smul_eq_mul]

/-- Sampling plan (a) `binomialMeasure n` is a one-parameter exponential family on
$\Theta = (0, 1)$ with respect to counting measure on `Fin (n + 1)`, with $C(y) = \binom{n}{y}$,
$A(\theta) = n \log(1 - \theta)$, $B(\theta) = \log(\theta / (1 - \theta))$, and $T(y) = y$. -/
theorem isOneParamExpFamily_binomialMeasure (n : ℕ) :
    IsOneParamExpFamily (Set.Ioo (0 : ℝ) 1) (binomialMeasure n) Measure.count
      (fun y : Fin (n + 1) ↦ (n.choose y.1 : ℝ))
      (fun θ ↦ (n : ℝ) * Real.log (1 - θ))
      (fun θ ↦ Real.log (θ / (1 - θ)))
      (fun y : Fin (n + 1) ↦ (y.1 : ℝ)) := by
  have hB_strict : StrictMonoOn (fun θ : ℝ ↦ Real.log (θ / (1 - θ))) (Set.Ioo 0 1) := by
    intro θ₁ hθ₁ θ₂ hθ₂ hlt
    refine Real.log_lt_log (div_pos hθ₁.1 (sub_pos.mpr hθ₁.2)) ?_
    rw [div_lt_div_iff₀ (sub_pos.mpr hθ₁.2) (sub_pos.mpr hθ₂.2)]; nlinarith [hθ₁.1, hθ₂.1]
  have hB_cont : ContinuousOn (fun θ : ℝ ↦ Real.log (θ / (1 - θ))) (Set.Ioo 0 1) := fun _ hθ ↦
    ((continuousAt_id.div (continuousAt_const.sub continuousAt_id)
      (sub_pos.mpr hθ.2).ne').log (div_pos hθ.1 (sub_pos.mpr hθ.2)).ne').continuousWithinAt
  refine isOneParamExpFamily_iff.mpr
    ⟨measurable_of_countable _, fun y ↦ Nat.cast_pos.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp y.2)),
      measurable_of_countable _, hB_cont, hB_strict, fun θ hθ ↦ ?_,
      fun θ _ ↦ isProbabilityMeasure_binomialMeasure n θ, fun θ hθ ↦ ?_⟩
  · ext E _
    rw [withDensity_apply _ MeasurableSet.of_discrete,
      ← lintegral_indicator MeasurableSet.of_discrete, lintegral_count]
    have hsum : ∀ y : Fin (n + 1),
        ENNReal.ofReal (expFamilyDensity (fun y : Fin (n + 1) ↦ (n.choose y.1 : ℝ))
          (fun θ ↦ (n : ℝ) * Real.log (1 - θ)) (fun θ ↦ Real.log (θ / (1 - θ)))
          (fun y : Fin (n + 1) ↦ (y.1 : ℝ)) θ y) = binomialMeasure n θ {y} := fun y ↦ by
      rw [binomialMeasure_singleton n hθ y]; congr 1
      have h1θ0 : 0 < 1 - θ := sub_pos.mpr hθ.2
      rw [expFamilyDensity_apply, Real.exp_add, Real.exp_nat_mul, Real.exp_log h1θ0,
        mul_comm (Real.log (θ / (1 - θ))) (y.1 : ℝ), Real.exp_nat_mul,
        Real.exp_log (div_pos hθ.1 h1θ0), div_pow,
        show (1 - θ) ^ n = (1 - θ) ^ y.1 * (1 - θ) ^ (n - y.1) by
          rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp y.2)]]
      field_simp [(pow_pos h1θ0 y.1).ne']
    rw [← Measure.sum_smul_dirac (binomialMeasure n θ),
      Measure.sum_apply _ MeasurableSet.of_discrete]
    refine tsum_congr fun y ↦ ?_
    rw [smul_apply, smul_eq_mul]
    by_cases hy : y ∈ E
    · rw [Set.indicator_of_mem hy, hsum y, Measure.dirac_apply_of_mem hy, mul_one]
    · rw [Set.indicator_of_notMem hy, Measure.dirac_apply' _ MeasurableSet.of_discrete,
        Set.indicator_of_notMem hy, mul_zero]
  · refine ⟨1, zero_lt_one, fun ξ _ ↦ ?_⟩
    let η : ℝ := Real.exp (ξ + Real.log (θ / (1 - θ)))
    have hη : 0 < η := Real.exp_pos _
    refine ⟨η / (1 + η),
      ⟨div_pos hη (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩, ?_⟩
    dsimp only
    rw [show 1 - η / (1 + η) = 1 / (1 + η) by field_simp [(by linarith : 1 + η ≠ 0)]; ring,
      div_div_div_cancel_right₀ (by linarith : 1 + η ≠ 0), div_one, Real.log_exp,
      add_sub_cancel_right]

/-- Exact mean $\mathbb{E}_\theta[T] = n\theta$, variance $\mathrm{Var}_\theta(T) =
n\theta(1-\theta)$, and Fisher information $I(\theta) = n/(\theta(1-\theta))$ under
`binomialMeasure n θ` ($n \ge 1$, $\theta \in (0, 1)$). -/
theorem binomialMeasure_mean_variance_fisherInfo {n : ℕ} (hn : 1 ≤ n)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    ∫ y : Fin (n + 1), (y.1 : ℝ) ∂(binomialMeasure n θ) = (n : ℝ) * θ ∧
      variance (fun y : Fin (n + 1) ↦ (y.1 : ℝ)) (binomialMeasure n θ) =
        (n : ℝ) * θ * (1 - θ) ∧
      (fisherInfo (binomialMeasure n) θ).toReal = (n : ℝ) / (θ * (1 - θ)) := by
  have hθ0 : 0 < θ := hθ.1
  have h1θ0 : 0 < 1 - θ := sub_pos.mpr hθ.2
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hF := isOneParamExpFamily_binomialMeasure n
  have hd_B : HasDerivAt (fun u : ℝ ↦ Real.log (u / (1 - u)))
      ((θ / (1 - θ))⁻¹ * ((1 * (1 - θ) - θ * (-1)) / (1 - θ) ^ 2)) θ :=
    ((Real.hasDerivAt_log (div_pos hθ0 h1θ0).ne').comp θ
      ((hasDerivAt_id θ).div (hasDerivAt_one_sub θ) h1θ0.ne')).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have hB_deriv : deriv (fun u : ℝ ↦ Real.log (u / (1 - u))) θ = 1 / (θ * (1 - θ)) := by
    rw [hd_B.deriv]; field_simp [hθ0.ne', h1θ0.ne']; ring
  have hd_A : HasDerivAt (fun u : ℝ ↦ (n : ℝ) * Real.log (1 - u))
      ((n : ℝ) * ((1 - θ)⁻¹ * (-1))) θ :=
    (((Real.hasDerivAt_log h1θ0.ne').comp θ
      (hasDerivAt_one_sub θ)).const_mul (n : ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have hA_deriv : deriv (fun u : ℝ ↦ (n : ℝ) * Real.log (1 - u)) θ = -(n : ℝ) / (1 - θ) := by
    rw [hd_A.deriv]; field_simp [h1θ0.ne']
  have hB'_ne : deriv (fun u : ℝ ↦ Real.log (u / (1 - u))) θ ≠ 0 := by rw [hB_deriv]; positivity
  have hmean : ∫ y : Fin (n + 1), (y.1 : ℝ) ∂(binomialMeasure n θ) = (n : ℝ) * θ := by
    rw [hF.integral_eq_neg_deriv_div hθ (isOpen_Ioo.mem_nhds hθ) hd_B.differentiableAt hB'_ne,
      hA_deriv, hB_deriv]; field_simp [hθ0.ne', h1θ0.ne']
  have hvar : variance (fun y : Fin (n + 1) ↦ (y.1 : ℝ)) (binomialMeasure n θ) =
      (n : ℝ) * θ * (1 - θ) := by
    rw [variance_eq_integral (measurable_of_countable _).aemeasurable, hmean,
      integral_binomialMeasure n hθ, Fin.sum_univ_eq_sum_range fun i : ℕ ↦
        (n.choose i : ℝ) * θ ^ i * (1 - θ) ^ (n - i) * ((i : ℝ) - (n : ℝ) * θ) ^ 2]
    have hpoly_var := congrArg (Polynomial.eval θ) (bernsteinPolynomial.variance (R := ℝ) n)
    rw [← Polynomial.coe_evalRingHom, map_sum, Polynomial.coe_evalRingHom] at hpoly_var
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, nsmul_eq_mul,
      Polynomial.eval_natCast, Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_one]
      at hpoly_var
    rw [show (∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * θ ^ i * (1 - θ) ^ (n - i) * ((i : ℝ) - (n : ℝ) * θ) ^ 2) =
        ∑ x ∈ Finset.range (n + 1),
          ((n : ℝ) * θ - (x : ℝ)) ^ 2 * (bernsteinPolynomial ℝ n x).eval θ from
      Finset.sum_congr rfl fun i _ ↦ by
        simp only [bernsteinPolynomial, Polynomial.eval_mul, Polynomial.eval_natCast,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_one]; ring,
      hpoly_var]
  obtain ⟨hI_eq, -, -, -⟩ := hF.fisherInfo_and_attainment hθ (isOpen_Ioo.mem_nhds hθ)
    hd_B.differentiableAt hB'_ne (by rw [hvar]; positivity)
  exact ⟨hmean, hvar, by rw [hI_eq, hB_deriv, hvar]; field_simp [hθ0.ne', h1θ0.ne']⟩

/-- At the boundary observation $T = 0$ under binomial sampling, the score estimate is
$-n/(1-\theta)$ (smooth on all of $(0, 1)$), its standardized score is
$\bar{\tau}_{T=0}(\theta) = -\sqrt{n\theta/(1-\theta)}$, and for every $z > 0$ the level set
$\{\theta \in (0, 1) : |\bar{\tau}_{T=0}(\theta)| \le z\}$ equals $(0, z^2/(n + z^2)]$. -/
theorem binomial_standardizedScore_zero {n : ℕ} (hn : 1 ≤ n) :
    let τ : Fin (n + 1) → ℝ → ℝ :=
      fun y θ ↦ bernoulliPlanScore (fun _ ↦ n) (fun y : Fin (n + 1) ↦ y.1) θ y
    let y₀ : Fin (n + 1) := ⟨0, Nat.succ_pos n⟩
    (∀ θ ∈ Set.Ioo (0 : ℝ) 1, τ y₀ θ = -(n : ℝ) / (1 - θ)) ∧
      ContDiffOn ℝ 1 (τ y₀) (Set.Ioo (0 : ℝ) 1) ∧
      (∀ θ ∈ Set.Ioo (0 : ℝ) 1,
        standardizedGenEstimator (binomialMeasure n) τ y₀ θ =
          -√((n : ℝ) * θ / (1 - θ))) ∧
      ∀ z : ℝ, 0 < z →
        {θ ∈ Set.Ioo (0 : ℝ) 1 | |standardizedGenEstimator (binomialMeasure n) τ y₀ θ| ≤ z} =
          Set.Ioc 0 (z ^ 2 / ((n : ℝ) + z ^ 2)) := by
  intro τ y₀
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hτ0 : ∀ θ ∈ Set.Ioo (0 : ℝ) 1, τ y₀ θ = -(n : ℝ) / (1 - θ) := fun θ _ ↦ by
    simp [τ, y₀, bernoulliPlanScore_apply, neg_div]
  have hcd : ContDiffOn ℝ 1 (τ y₀) (Set.Ioo (0 : ℝ) 1) :=
    (contDiffOn_const.div (contDiffOn_const.sub contDiffOn_id)
      fun θ (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) ↦ (sub_pos.mpr hθ.2).ne').congr hτ0
  have hvar_τ : ∀ θ ∈ Set.Ioo (0 : ℝ) 1,
      variance (fun y : Fin (n + 1) ↦ τ y θ) (binomialMeasure n θ) =
        (n : ℝ) / (θ * (1 - θ)) := fun θ hθ ↦ by
    have hθ0 : 0 < θ := hθ.1
    have h1θ0 : 0 < 1 - θ := sub_pos.mpr hθ.2
    obtain ⟨-, hvarT, -⟩ := binomialMeasure_mean_variance_fisherInfo hn hθ
    rw [show (fun y : Fin (n + 1) ↦ τ y θ) =
        fun y : Fin (n + 1) ↦ (1 / (θ * (1 - θ))) * (y.1 : ℝ) - (n : ℝ) / (1 - θ) by
          ext y; simp only [τ, bernoulliPlanScore_apply, Nat.cast_sub (Nat.lt_succ_iff.mp y.2)]
          field_simp [hθ0.ne', h1θ0.ne']; ring,
      variance_sub_const (measurable_of_countable _).aestronglyMeasurable,
      variance_const_mul, hvarT]
    field_simp [hθ0.ne', h1θ0.ne']
  have hstd : ∀ θ ∈ Set.Ioo (0 : ℝ) 1,
      standardizedGenEstimator (binomialMeasure n) τ y₀ θ =
        -√((n : ℝ) * θ / (1 - θ)) := fun θ hθ ↦ by
    have hθ0 : 0 < θ := hθ.1
    have h1θ0 : 0 < 1 - θ := sub_pos.mpr hθ.2
    rw [standardizedGenEstimator_apply, hτ0 θ hθ, hvar_τ θ hθ, neg_div, neg_div, neg_inj,
      div_eq_iff (Real.sqrt_pos.mpr (by positivity)).ne', ← Real.sqrt_mul (by positivity),
      show ((n : ℝ) * θ / (1 - θ)) * ((n : ℝ) / (θ * (1 - θ))) = ((n : ℝ) / (1 - θ)) ^ 2 by
        field_simp [hθ0.ne', h1θ0.ne'],
      Real.sqrt_sq (by positivity)]
  refine ⟨hτ0, hcd, hstd, fun z hz ↦ ?_⟩
  ext θ; simp only [Set.mem_ofPred_eq, Set.mem_Ioo, Set.mem_Ioc]
  refine ⟨fun ⟨⟨hθ0, hθ1⟩, hle⟩ ↦ ?_, fun ⟨hθ0, hle⟩ ↦ ?_⟩
  · rw [hstd θ ⟨hθ0, hθ1⟩, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _),
      Real.sqrt_le_left hz.le, div_le_iff₀ (sub_pos.mpr hθ1)] at hle
    exact ⟨hθ0, (le_div_iff₀ (by positivity : 0 < (n : ℝ) + z ^ 2)).mpr (by nlinarith)⟩
  · have hden : 0 < (n : ℝ) + z ^ 2 := by positivity
    have hθ_lt : θ < 1 := lt_of_le_of_lt hle ((div_lt_one hden).mpr (by linarith))
    refine ⟨⟨hθ0, hθ_lt⟩, ?_⟩
    rw [hstd θ ⟨hθ0, hθ_lt⟩, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _),
      Real.sqrt_le_left hz.le, div_le_iff₀ (sub_pos.mpr hθ_lt)]
    have := (le_div_iff₀ hden).mp hle; nlinarith

/-- Closed form $\bar{\tau}_{T=0}(\theta) = -\sqrt{n\theta/(1-\theta)}$ at $T = 0$ under
binomial sampling. -/
theorem binomial_standardizedScore_zero_eq {n : ℕ} (hn : 1 ≤ n)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    standardizedGenEstimator (binomialMeasure n)
        (fun y u ↦ bernoulliPlanScore (fun _ ↦ n) (fun y : Fin (n + 1) ↦ y.1) u y)
        ⟨0, Nat.succ_pos n⟩ θ = -√((n : ℝ) * θ / (1 - θ)) :=
  (binomial_standardizedScore_zero hn).2.2.1 θ hθ

/-- Confidence / level set $\{\theta \in (0, 1) : |\bar{\tau}_{T=0}(\theta)| \le z\} =
(0, z^2/(n + z^2)]$ at the boundary sample $T = 0$. -/
theorem binomial_standardizedScore_zero_levelSet {n : ℕ} (hn : 1 ≤ n) {z : ℝ} (hz : 0 < z) :
    {θ ∈ Set.Ioo (0 : ℝ) 1 |
        |standardizedGenEstimator (binomialMeasure n)
          (fun y u ↦ bernoulliPlanScore (fun _ ↦ n) (fun y : Fin (n + 1) ↦ y.1) u y)
          ⟨0, Nat.succ_pos n⟩ θ| ≤ z} =
      Set.Ioc 0 (z ^ 2 / ((n : ℝ) + z ^ 2)) :=
  (binomial_standardizedScore_zero hn).2.2.2 z hz

end BinomialPlan

/-! ### Plan (b): Negative Binomial $(k, \theta)$ sampling on `ℕ` and Section 5.4 CR attainment -/
section NegativeBinomialPlan
/-- Negative-binomial failure-count law on `ℕ` for stopping at the $k$-th success with
success probability $\theta$. -/
@[expose] noncomputable def negBinomMeasure (k : ℕ) (θ : ℝ) : Measure ℕ :=
  TauCeti.Probability.negativeBinomialMeasure (k : ℝ) θ
lemma negBinomMeasure_def (k : ℕ) (θ : ℝ) :
    negBinomMeasure k θ = TauCeti.Probability.negativeBinomialMeasure (k : ℝ) θ := rfl
theorem isProbabilityMeasure_negBinomMeasure (k : ℕ) {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    IsProbabilityMeasure (negBinomMeasure k θ) :=
  TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure (Nat.cast_nonneg k)
    hθ.1 hθ.2.le

private lemma multichoose_nat_eq_choose {k : ℕ} (hk : 1 ≤ k) (y : ℕ) :
    (Ring.multichoose (k : ℝ) y : ℝ) = ((y + k - 1).choose y : ℝ) := by
  have hg1 : Real.Gamma ((y : ℝ) + (k : ℝ)) = ((y + k - 1).factorial : ℝ) := by
    rw [show (y : ℝ) + (k : ℝ) = ((y + k - 1 : ℕ) : ℝ) + 1 by
      exact_mod_cast (by omega : y + k = (y + k - 1) + 1), Real.Gamma_nat_eq_factorial]
  have hg2 : Real.Gamma (k : ℝ) = ((k - 1).factorial : ℝ) := by
    rw [show (k : ℝ) = ((k - 1 : ℕ) : ℝ) + 1 by exact_mod_cast (Nat.sub_add_cancel hk).symm,
      Real.Gamma_nat_eq_factorial]
  have hratio : Real.Gamma ((y : ℝ) + (k : ℝ)) / ((y.factorial : ℝ) * Real.Gamma (k : ℝ)) =
      ((y + k - 1).choose y : ℝ) := by
    rw [hg1, hg2, div_eq_iff (by positivity)]
    have hfac := Nat.choose_mul_factorial_mul_factorial (by omega : y ≤ y + k - 1)
    rw [show y + k - 1 - y = k - 1 by omega] at hfac; rw [← mul_assoc]; exact_mod_cast hfac.symm
  rw [← hratio]
  have hpoch := Ring.factorial_nsmul_multichoose_eq_ascPochhammer (k : ℝ) y
  rw [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval] at hpoch
  have hc := Complex.Gamma_add_nat_div_Gamma_eq (n := y) ((k : ℝ) : ℂ) fun m hm ↦ by
    have hk_re : (k : ℝ) = -(m : ℝ) := by simpa using congrArg Complex.re hm
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith
  have hpoly : (ascPochhammer ℂ y).eval ((k : ℝ) : ℂ) =
      Complex.ofRealHom ((ascPochhammer ℝ y).eval (k : ℝ)) := by
    rw [ascPochhammer_eval₂ (S := ℝ) (T := ℂ) Complex.ofRealHom]
    exact Polynomial.eval₂_at_apply Complex.ofRealHom (k : ℝ)
  rw [hc.symm, show ((k : ℝ) : ℂ) + y = (((y : ℝ) + (k : ℝ) : ℝ) : ℂ) by push_cast; ring] at hpoly
  simp only [Complex.Gamma_ofReal, Complex.ofRealHom_eq_coe, ← Complex.ofReal_div] at hpoly
  rw [← Complex.ofReal_inj.mp hpoly] at hpoch
  field_simp [Nat.factorial_ne_zero y] at hpoch ⊢; linarith

/-- Exact singleton probability mass $\binom{y+k-1}{y}\theta^k(1-\theta)^y$ of
`negBinomMeasure k θ` for $k \ge 1$ and $\theta \in (0, 1)$. -/
theorem negBinomMeasure_singleton {k : ℕ} (hk : 1 ≤ k) {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (y : ℕ) :
    negBinomMeasure k θ {y} =
      ENNReal.ofReal (((y + k - 1).choose y : ℝ) * θ ^ k * (1 - θ) ^ y) := by
  have hP := isProbabilityMeasure_negBinomMeasure k hθ
  have hreal : (negBinomMeasure k θ).real {y} =
      ((y + k - 1).choose y : ℝ) * θ ^ k * (1 - θ) ^ y := by
    rw [negBinomMeasure_def,
      TauCeti.Probability.negativeBinomialMeasure_real_singleton (Nat.cast_nonneg k) hθ.1 hθ.2.le,
      TauCeti.Probability.negativeBinomialWeightReal_eq_coeff (Nat.cast_nonneg k) y,
      multichoose_nat_eq_choose hk, Real.rpow_eq_pow, Real.rpow_natCast]
  rw [← ENNReal.ofReal_toReal (measure_ne_top (negBinomMeasure k θ) {y}), ← Measure.real, hreal]

/-- Series expectation formula under `negBinomMeasure k θ` for $k \ge 1$ and $\theta \in (0, 1)$. -/
theorem integral_negBinomMeasure_eq_tsum {k : ℕ} (hk : 1 ≤ k) {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (f : ℕ → ℝ) :
    ∫ y, f y ∂(negBinomMeasure k θ) =
      ∑' y : ℕ, ((y + k - 1).choose y : ℝ) * θ ^ k * (1 - θ) ^ y * f y := by
  have hP := isProbabilityMeasure_negBinomMeasure k hθ
  rw [negBinomMeasure_def,
    TauCeti.Probability.negativeBinomialMeasure_eq_sum_dirac (Nat.cast_nonneg k) hθ.1 hθ.2.le,
    integral_sum_dirac fun y ↦ by
      rw [← TauCeti.Probability.negativeBinomialMeasure_singleton
        (Nat.cast_nonneg k) hθ.1 hθ.2.le y, ← negBinomMeasure_def]
      exact measure_ne_top (negBinomMeasure k θ) {y}]
  refine tsum_congr fun y ↦ ?_
  rw [TauCeti.Probability.negativeBinomialWeight_toReal (Nat.cast_nonneg k) hθ.1.le hθ.2.le,
    TauCeti.Probability.negativeBinomialWeightReal_eq_coeff (Nat.cast_nonneg k) y,
    multichoose_nat_eq_choose hk, Real.rpow_eq_pow, Real.rpow_natCast, smul_eq_mul]

private noncomputable def negBinomDens (k : ℕ) (θ : ℝ) (y : ℕ) : ℝ :=
  expFamilyDensity (fun y : ℕ ↦ ((y + k - 1).choose y : ℝ))
    (fun θ ↦ (k : ℝ) * Real.log θ) (fun θ ↦ -Real.log (1 - θ)) (fun y : ℕ ↦ -(y : ℝ)) θ y

private lemma negBinomDens_eq_mul_pow (k : ℕ) {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (y : ℕ) :
    negBinomDens k θ y = ((y + k - 1).choose y : ℝ) * θ ^ k * (1 - θ) ^ y := by
  have h1θ0 : 0 < 1 - θ := sub_pos.mpr hθ.2
  rw [negBinomDens, expFamilyDensity_apply, Real.exp_add, Real.exp_nat_mul, Real.exp_log hθ.1,
    show -Real.log (1 - θ) * -(y : ℝ) = (y : ℝ) * Real.log (1 - θ) by ring,
    Real.exp_nat_mul, Real.exp_log h1θ0, mul_assoc]

/-- Sampling plan (b) `negBinomMeasure k` ($k \ge 1$) is a one-parameter exponential family on
$\Theta = (0, 1)$ with respect to counting measure on `ℕ`, with $C(y) = \binom{y+k-1}{y}$,
$A(\theta) = k \log \theta$, $B(\theta) = -\log(1 - \theta)$, and $S_{\mathrm{NB}}(y) = -y$. -/
theorem isOneParamExpFamily_negBinomMeasure {k : ℕ} (hk : 1 ≤ k) :
    IsOneParamExpFamily (Set.Ioo (0 : ℝ) 1) (negBinomMeasure k) Measure.count
      (fun y : ℕ ↦ ((y + k - 1).choose y : ℝ))
      (fun θ ↦ (k : ℝ) * Real.log θ)
      (fun θ ↦ -Real.log (1 - θ))
      (fun y : ℕ ↦ -(y : ℝ)) := by
  have hB_strict : StrictMonoOn (fun θ : ℝ ↦ -Real.log (1 - θ)) (Set.Ioo 0 1) := fun _ _ _ hθ₂ hlt ↦
    neg_lt_neg (Real.log_lt_log (sub_pos.mpr hθ₂.2) (by linarith))
  have hB_cont : ContinuousOn (fun θ : ℝ ↦ -Real.log (1 - θ)) (Set.Ioo 0 1) := fun _ hθ ↦
    ((Real.continuousAt_log (sub_pos.mpr hθ.2).ne').comp
      (continuousAt_const.sub continuousAt_id)).neg.continuousWithinAt
  refine isOneParamExpFamily_iff.mpr
    ⟨measurable_of_countable _, fun y ↦ Nat.cast_pos.mpr (Nat.choose_pos (by omega)),
      measurable_of_countable _, hB_cont, hB_strict, fun θ hθ ↦ ?_,
      fun θ hθ ↦ isProbabilityMeasure_negBinomMeasure k hθ, fun θ hθ ↦ ?_⟩
  · ext E _
    rw [withDensity_apply _ MeasurableSet.of_discrete,
      ← lintegral_indicator MeasurableSet.of_discrete, lintegral_count]
    change (negBinomMeasure k θ) E =
      ∑' y : ℕ, E.indicator (fun y ↦ ENNReal.ofReal (negBinomDens k θ y)) y
    rw [negBinomMeasure_def,
      TauCeti.Probability.negativeBinomialMeasure_eq_sum_dirac (Nat.cast_nonneg k) hθ.1 hθ.2.le,
      Measure.sum_apply _ MeasurableSet.of_discrete]
    refine tsum_congr fun y ↦ ?_
    rw [← TauCeti.Probability.negativeBinomialMeasure_singleton
      (Nat.cast_nonneg k) hθ.1 hθ.2.le y, ← negBinomMeasure_def, smul_apply, smul_eq_mul]
    by_cases hy : y ∈ E
    · rw [Set.indicator_of_mem hy, Measure.dirac_apply_of_mem hy, mul_one,
        negBinomMeasure_singleton hk hθ y, negBinomDens_eq_mul_pow k hθ y]
    · rw [Set.indicator_of_notMem hy, Measure.dirac_apply' _ MeasurableSet.of_discrete,
        Set.indicator_of_notMem hy, mul_zero]
  · have h1θ0 : 0 < 1 - θ := sub_pos.mpr hθ.2
    refine ⟨-Real.log (1 - θ), neg_pos.mpr (Real.log_neg h1θ0 (by linarith [hθ.1])), fun ξ hξ ↦ ?_⟩
    rw [Set.mem_Ioo] at hξ
    have hexp_lt : (1 - θ) * Real.exp (-ξ) < 1 := by
      calc (1 - θ) * Real.exp (-ξ)
          < (1 - θ) * Real.exp (-Real.log (1 - θ)) := by gcongr; linarith [hξ.1]
        _ = 1 := by rw [Real.exp_neg, Real.exp_log h1θ0, mul_inv_cancel₀ h1θ0.ne']
    refine ⟨1 - (1 - θ) * Real.exp (-ξ),
      ⟨sub_pos.mpr hexp_lt, by have := mul_pos h1θ0 (Real.exp_pos (-ξ)); linarith⟩, ?_⟩
    dsimp only
    rw [show 1 - (1 - (1 - θ) * Real.exp (-ξ)) = (1 - θ) * Real.exp (-ξ) by ring,
      Real.log_mul h1θ0.ne' (Real.exp_ne_zero _), Real.log_exp]; ring

private lemma memLp_natCast_negBinomMeasure {k : ℕ} (hk : 1 ≤ k) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    MemLp (fun y : ℕ ↦ (y : ℝ)) 2 (negBinomMeasure k θ) := by
  have h1 : MemLp (fun y : ℕ ↦ -(y : ℝ)) 2 (negBinomMeasure k θ) := by
    simpa using (isOneParamExpFamily_negBinomMeasure hk).memLp_two_pow hθ 1
  exact h1.neg.ae_eq (Eventually.of_forall fun y ↦ by simp)

/-- Exact mean $\mathbb{E}_\theta[N] = k/\theta$, variance $\mathrm{Var}_\theta(N) =
k(1-\theta)/\theta^2$, and Fisher information $I(\theta) = k/(\theta^2(1-\theta))$ under
`negBinomMeasure k θ` ($k \ge 1$, $\theta \in (0, 1)$), where $N(y) = k + y$. -/
theorem negBinomMeasure_mean_variance_fisherInfo {k : ℕ} (hk : 1 ≤ k)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    ∫ y : ℕ, ((k + y : ℕ) : ℝ) ∂(negBinomMeasure k θ) = (k : ℝ) / θ ∧
      variance (fun y : ℕ ↦ ((k + y : ℕ) : ℝ)) (negBinomMeasure k θ) =
        (k : ℝ) * (1 - θ) / θ ^ 2 ∧
      (fisherInfo (negBinomMeasure k) θ).toReal = (k : ℝ) / (θ ^ 2 * (1 - θ)) := by
  have hθ0 : 0 < θ := hθ.1
  have h1θ0 : 0 < 1 - θ := sub_pos.mpr hθ.2
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hF := isOneParamExpFamily_negBinomMeasure hk
  have hPθ := isProbabilityMeasure_negBinomMeasure k hθ
  have hcast_meas : Measurable (fun y : ℕ ↦ (y : ℝ)) := measurable_of_countable _
  have hmean_y : ∫ y : ℕ, (y : ℝ) ∂(negBinomMeasure k θ) = (k : ℝ) * (1 - θ) / θ := by
    have hm := TauCeti.Probability.integral_id_map_cast_negativeBinomialMeasure
      (r := (k : ℝ)) (p := θ) (Nat.cast_nonneg k) hθ0 hθ.2.le
    rw [← negBinomMeasure_def, integral_map (by fun_prop) (by fun_prop)] at hm; exact hm
  have hvar_y : variance (fun y : ℕ ↦ (y : ℝ)) (negBinomMeasure k θ) =
      (k : ℝ) * (1 - θ) / θ ^ 2 := by
    have hv := TauCeti.Probability.variance_id_map_cast_negativeBinomialMeasure
      (r := (k : ℝ)) (p := θ) (Nat.cast_nonneg k) hθ0 hθ.2.le
    rw [← negBinomMeasure_def, variance_map aemeasurable_id hcast_meas.aemeasurable] at hv; exact hv
  have hmean_N : ∫ y : ℕ, ((k + y : ℕ) : ℝ) ∂(negBinomMeasure k θ) = (k : ℝ) / θ := by
    simp only [Nat.cast_add]
    rw [integral_add (integrable_const _)
        ((memLp_natCast_negBinomMeasure hk hθ).integrable one_le_two),
      integral_const, probReal_univ, one_smul, hmean_y]; field_simp [hθ0.ne']; ring
  have hvar_N : variance (fun y : ℕ ↦ ((k + y : ℕ) : ℝ)) (negBinomMeasure k θ) =
      (k : ℝ) * (1 - θ) / θ ^ 2 := by
    rw [show (fun y : ℕ ↦ ((k + y : ℕ) : ℝ)) = fun y : ℕ ↦ (k : ℝ) + (y : ℝ) by
        ext y; push_cast; ring,
      variance_const_add hcast_meas.aestronglyMeasurable, hvar_y]
  have hd_B : HasDerivAt (fun u : ℝ ↦ -Real.log (1 - u)) (-((1 - θ)⁻¹ * (-1))) θ :=
    (((Real.hasDerivAt_log h1θ0.ne').comp θ
      (hasDerivAt_one_sub θ)).neg).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hB_deriv : deriv (fun u : ℝ ↦ -Real.log (1 - u)) θ = 1 / (1 - θ) := by
    rw [hd_B.deriv]; field_simp [h1θ0.ne']
  have hB'_ne : deriv (fun u : ℝ ↦ -Real.log (1 - u)) θ ≠ 0 := by rw [hB_deriv]; positivity
  have hvar_neg : variance (fun y : ℕ ↦ -(y : ℝ)) (negBinomMeasure k θ) =
      (k : ℝ) * (1 - θ) / θ ^ 2 := by
    change variance (-(fun y : ℕ ↦ (y : ℝ))) (negBinomMeasure k θ) = _; rw [variance_neg, hvar_y]
  obtain ⟨hI_eq, -, -, -⟩ := hF.fisherInfo_and_attainment hθ (isOpen_Ioo.mem_nhds hθ)
    hd_B.differentiableAt hB'_ne (by rw [hvar_neg]; positivity)
  exact ⟨hmean_N, hvar_N, by rw [hI_eq, hB_deriv, hvar_neg]; field_simp [hθ0.ne', h1θ0.ne']⟩

/-- Cramér–Rao lower bound under negative-binomial sampling ($k \ge 1$, $\theta \in (0, 1)$):
$\mathrm{Var}_\theta(t) \ge (g'(\theta))^2 \theta^2 (1 - \theta) / k$. -/
theorem negBinom_cramer_rao_bound {k : ℕ} (hk : 1 ≤ k) {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    {t : ℕ → ℝ} (ht : MemLp t 2 (negBinomMeasure k θ)) {g : ℝ → ℝ}
    (hg : ∫ y, t y ∂(negBinomMeasure k θ) = g θ)
    (hg' : deriv g θ = ∫ y, expFamilyScoreLp (isOneParamExpFamily_negBinomMeasure hk) hθ y * t y
      ∂(negBinomMeasure k θ)) :
    (deriv g θ) ^ 2 * θ ^ 2 * (1 - θ) / (k : ℝ) ≤ variance t (negBinomMeasure k θ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hθ0 : 0 < θ := hθ.1
  have h1θ0 : 0 < 1 - θ := sub_pos.mpr hθ.2
  have hd_B := ((Real.hasDerivAt_log h1θ0.ne').comp θ (hasDerivAt_one_sub θ)).neg
  obtain ⟨hscore, -, -⟩ := (isOneParamExpFamily_negBinomMeasure hk).hasScoreAt
    hθ (isOpen_Ioo.mem_nhds hθ) hd_B.differentiableAt
  obtain ⟨-, -, hI⟩ := negBinomMeasure_mean_variance_fisherInfo hk hθ
  have hcr := cramer_rao_unbiased hscore (by rw [hI]; positivity) ht hg hg'
  have heq : (deriv g θ) ^ 2 / (fisherInfo (negBinomMeasure k) θ).toReal =
      (deriv g θ) ^ 2 * θ ^ 2 * (1 - θ) / (k : ℝ) := by
    rw [hI]; field_simp [hk_pos.ne', hθ0.ne', h1θ0.ne']
  linarith

private lemma deriv_negBinomDens_eq {k : ℕ} (hk : 1 ≤ k) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1)
    (y : ℕ) :
    deriv (fun δ ↦ negBinomDens k δ y) u =
      negBinomDens k u y * ((k : ℝ) / u - (y : ℝ) / (1 - u)) := by
  let C : ℝ := ((y + k - 1).choose y : ℝ)
  have hev : (fun δ ↦ negBinomDens k δ y) =ᶠ[𝓝 u] fun δ ↦ (C * δ ^ k) * (1 - δ) ^ y := by
    filter_upwards [isOpen_Ioo.mem_nhds hu] with δ hδ; exact negBinomDens_eq_mul_pow k hδ y
  have hd_prod : HasDerivAt (fun δ : ℝ ↦ (C * δ ^ k) * (1 - δ) ^ y)
      (C * ((k : ℝ) * u ^ (k - 1)) * (1 - u) ^ y +
        C * u ^ k * ((y : ℝ) * (1 - u) ^ (y - 1) * (-1))) u :=
    (((hasDerivAt_pow k u).const_mul C).mul
      ((hasDerivAt_pow y (1 - u)).comp u (hasDerivAt_one_sub u))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  rw [hev.deriv_eq, hd_prod.deriv, negBinomDens_eq_mul_pow k hu y]
  have huk : u ^ k = u * u ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
  rcases y with _ | y'
  · simp [C, huk, Nat.choose_zero_right]; field_simp [hu.1.ne']
  · have huy : (1 - u) ^ (y' + 1) = (1 - u) * (1 - u) ^ y' := pow_succ' (1 - u) y'
    simp only [Nat.add_sub_cancel, huk, huy]; field_simp [hu.1.ne', (sub_pos.mpr hu.2).ne']; ring

private lemma hasDerivAt_negBinom_expectation_half {k : ℕ} (hk : 1 ≤ k) {t : ℕ → ℝ} {g : ℝ → ℝ}
    (ht_unb : t ∈ unbiasedEstimates (negBinomMeasure k) (Set.Ioo (0 : ℝ) 1) g) :
    HasDerivAt g
      (∫ y, expFamilyScoreLp (isOneParamExpFamily_negBinomMeasure hk)
        (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1) y * t y
        ∂(negBinomMeasure k (1 / 2 : ℝ))) (1 / 2 : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hθ₀ : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hP₀ := isProbabilityMeasure_negBinomMeasure k hθ₀
  have hF := isOneParamExpFamily_negBinomMeasure hk
  have hsm : HasSmoothDensityFamily (negBinomMeasure k) Measure.count
      (Set.Ioo (0 : ℝ) 1) (negBinomDens k) := by
    refine ⟨isOpen_Ioo, inferInstance, (isOneParamExpFamily_iff.mp hF).2.2.2.2.2.1,
      fun θ hθ ↦ isProbabilityMeasure_negBinomMeasure k hθ,
      fun _ _ ↦ measurable_of_countable _, fun θ hθ y ↦ ?_, fun y ↦ ?_⟩
    · rw [negBinomDens_eq_mul_pow k hθ y]
      exact mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) (pow_pos hθ.1 k))
        (pow_pos (sub_pos.mpr hθ.2) y)
    · exact ((contDiffOn_const.mul (contDiffOn_id.pow k)).mul
        ((contDiffOn_const.sub contDiffOn_id).pow y)).congr
        fun u hu ↦ negBinomDens_eq_mul_pow k hu y
  let M : ℕ → ℝ := fun y ↦ (8 * (k : ℝ) + 8 * (y : ℝ)) * (5 / 4 : ℝ) ^ (k + y)
  have hM_Lp : MemLp M 2 (negBinomMeasure k (1 / 2 : ℝ)) := by
    rw [memLp_two_iff_integrable_sq (measurable_of_countable _).aestronglyMeasurable]
    have hpow_int : Integrable (fun y : ℕ ↦ (2601 / 1600 : ℝ) ^ y)
        (negBinomMeasure k (1 / 2 : ℝ)) := by
      rw [negBinomMeasure_def,
        TauCeti.Probability.integrable_pow_negativeBinomialMeasure_iff hk_pos (by norm_num)
          (by norm_num)]
      norm_num
    refine (hpow_int.const_mul ((8 * (k : ℝ) + 400) ^ 2 * (5 / 4 : ℝ) ^ (2 * k))).mono'
      (measurable_of_countable _).aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hy_le : (y : ℝ) ≤ 50 * (51 / 50 : ℝ) ^ y := by
      induction y with
      | zero => norm_num
      | succ n ih =>
          have : (1 : ℝ) ≤ (51 / 50 : ℝ) ^ n := one_le_pow₀ (by norm_num)
          rw [pow_succ]; push_cast; linarith
    have h1 : (1 : ℝ) ≤ (51 / 50 : ℝ) ^ y := one_le_pow₀ (by norm_num)
    have hlin : 8 * (k : ℝ) + 8 * (y : ℝ) ≤ (8 * (k : ℝ) + 400) * (51 / 50 : ℝ) ^ y := by nlinarith
    have hsq1 : (8 * (k : ℝ) + 8 * (y : ℝ)) ^ 2 ≤
        ((8 * (k : ℝ) + 400) * (51 / 50 : ℝ) ^ y) ^ 2 := by
      simpa only [sq] using mul_self_le_mul_self (by positivity) hlin
    dsimp [M]; rw [mul_pow]
    calc (8 * (k : ℝ) + 8 * (y : ℝ)) ^ 2 * ((5 / 4 : ℝ) ^ (k + y)) ^ 2
        ≤ ((8 * (k : ℝ) + 400) * (51 / 50 : ℝ) ^ y) ^ 2 * ((5 / 4 : ℝ) ^ (k + y)) ^ 2 := by gcongr
      _ = (8 * (k : ℝ) + 400) ^ 2 * (5 / 4 : ℝ) ^ (2 * k) *
            (((51 / 50 : ℝ) * (5 / 4 : ℝ)) ^ 2) ^ y := by
          rw [pow_add, mul_pow, mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul,
            ← pow_mul, ← pow_mul, mul_comm 2 k, mul_comm 2 y]; ring
      _ = (8 * (k : ℝ) + 400) ^ 2 * (5 / 4 : ℝ) ^ (2 * k) * (2601 / 1600 : ℝ) ^ y := by norm_num
  have hdom : IsScoreDomAt (negBinomMeasure k) (Set.Ioo (0 : ℝ) 1) (negBinomDens k)
      (1 / 2 : ℝ) := by
    refine ⟨1 / 8, by norm_num, fun u hu ↦ ?_, M, measurable_of_countable _, hM_Lp, fun u hu y ↦ ?_⟩
    · rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hu; exact ⟨by linarith, by linarith⟩
    · rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hu
      have hu_mem : u ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have hu0 : 0 < u := hu_mem.1
      have h1u0 : 0 < 1 - u := sub_pos.mpr hu_mem.2
      rw [deriv_negBinomDens_eq hk hu_mem y, abs_mul, abs_of_pos (hsm.2.2.2.2.2.1 u hu_mem y)]
      have hfac1 : |(k : ℝ) / u - (y : ℝ) / (1 - u)| ≤ 8 * (k : ℝ) + 8 * (y : ℝ) := by
        have hk_div : (k : ℝ) / u ≤ 8 * (k : ℝ) := by rw [div_le_iff₀ hu0]; nlinarith
        have hy_div : (y : ℝ) / (1 - u) ≤ 8 * (y : ℝ) := by rw [div_le_iff₀ h1u0]; nlinarith
        calc |(k : ℝ) / u - (y : ℝ) / (1 - u)|
            ≤ |(k : ℝ) / u| + |(y : ℝ) / (1 - u)| := abs_sub _ _
          _ ≤ 8 * (k : ℝ) + 8 * (y : ℝ) := by
              rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]; linarith
      have hfac2 : negBinomDens k u y ≤ (5 / 4 : ℝ) ^ (k + y) * negBinomDens k (1 / 2 : ℝ) y := by
        rw [negBinomDens_eq_mul_pow k hu_mem y, negBinomDens_eq_mul_pow k hθ₀ y]
        have huk : u ^ k ≤ (5 / 4 : ℝ) ^ k * (1 / 2 : ℝ) ^ k := by
          rw [← mul_pow]; exact pow_le_pow_left₀ hu0.le (by linarith) k
        have huy : (1 - u) ^ y ≤ (5 / 4 : ℝ) ^ y * (1 - (1 / 2 : ℝ)) ^ y := by
          rw [← mul_pow]; exact pow_le_pow_left₀ h1u0.le (by linarith) y
        have hch_nn : (0 : ℝ) ≤ ((y + k - 1).choose y : ℝ) := Nat.cast_nonneg _
        have hhalf_nn : (0 : ℝ) ≤ 1 - (1 / 2 : ℝ) := by norm_num
        calc ((y + k - 1).choose y : ℝ) * u ^ k * (1 - u) ^ y
            ≤ ((y + k - 1).choose y : ℝ) * ((5 / 4 : ℝ) ^ k * (1 / 2 : ℝ) ^ k) *
                ((5 / 4 : ℝ) ^ y * (1 - (1 / 2 : ℝ)) ^ y) := by gcongr
          _ = (5 / 4 : ℝ) ^ (k + y) *
                (((y + k - 1).choose y : ℝ) * (1 / 2 : ℝ) ^ k * (1 - (1 / 2 : ℝ)) ^ y) := by
              rw [pow_add]; ring
      dsimp [M]
      calc negBinomDens k u y * |(k : ℝ) / u - (y : ℝ) / (1 - u)|
          ≤ ((5 / 4 : ℝ) ^ (k + y) * negBinomDens k (1 / 2 : ℝ) y) *
              (8 * (k : ℝ) + 8 * (y : ℝ)) :=
            mul_le_mul hfac2 hfac1 (abs_nonneg _)
              (mul_nonneg (by positivity) (hsm.2.2.2.2.2.1 (1 / 2 : ℝ) hθ₀ y).le)
        _ = (8 * (k : ℝ) + 8 * (y : ℝ)) * (5 / 4 : ℝ) ^ (k + y) *
              negBinomDens k (1 / 2 : ℝ) y := by ring
  have hd_int := hasDerivAt_expectation_of_scoreDomAt hsm hθ₀ hdom (ht_unb.1.2 _ hθ₀)
  have hev_g : (fun δ ↦ ∫ y, t y ∂(negBinomMeasure k δ)) =ᶠ[𝓝 (1 / 2 : ℝ)] g := by
    filter_upwards [isOpen_Ioo.mem_nhds hθ₀] with δ hδ; exact ht_unb.2 δ hδ
  have hscore_eq : (fun y : ℕ ↦ higherScore (negBinomDens k) 1 (1 / 2 : ℝ) y * t y)
      =ᵐ[negBinomMeasure k (1 / 2 : ℝ)] fun y ↦ expFamilyScoreLp hF hθ₀ y * t y := by
    have hd_B₀ : HasDerivAt (fun u : ℝ ↦ -Real.log (1 - u))
        (-((1 - (1 / 2 : ℝ))⁻¹ * (-1))) (1 / 2 : ℝ) :=
      (((Real.hasDerivAt_log (by norm_num)).comp (1 / 2 : ℝ)
        (hasDerivAt_one_sub (1 / 2 : ℝ))).neg).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    have hmean_y : ∫ x : ℕ, (x : ℝ) ∂(negBinomMeasure k (1 / 2 : ℝ)) = (k : ℝ) := by
      have hm := TauCeti.Probability.integral_id_map_cast_negativeBinomialMeasure
        (r := (k : ℝ)) (p := (1 / 2 : ℝ)) (Nat.cast_nonneg k) (by norm_num) (by norm_num)
      rw [← negBinomMeasure_def, integral_map (by fun_prop) (by fun_prop)] at hm; linarith
    filter_upwards [expFamilyScoreLp_ae_eq hF hθ₀] with y hy
    rw [higherScore_one, deriv_negBinomDens_eq hk hθ₀ y,
      mul_div_cancel_left₀ _ (hsm.2.2.2.2.2.1 (1 / 2 : ℝ) hθ₀ y).ne', hy, hd_B₀.deriv,
      integral_neg, hmean_y]; ring
  rw [integral_congr_ae hscore_eq] at hd_int
  exact hd_int.congr_of_eventuallyEq hev_g.symm

/-- Cramér–Rao attainment characterization for negative binomial sampling ($k \ge 1$):
an estimand $g$ admits an unbiased Bahadur estimator $t \in U_g$ attaining the Cramér–Rao bound
$(g'(\theta))^2 \theta^2 (1 - \theta) / k$ for all $\theta \in (0, 1)$ if and only if
$g(\theta) = a + b / \theta$ on $(0, 1)$ for some $a, b \in \mathbb{R}$. -/
theorem negBinom_cramer_rao_attained_iff {k : ℕ} (hk : 1 ≤ k) (g : ℝ → ℝ) :
    (∃ t ∈ unbiasedEstimates (negBinomMeasure k) (Set.Ioo (0 : ℝ) 1) g,
        ∀ θ ∈ Set.Ioo (0 : ℝ) 1,
          variance t (negBinomMeasure k θ) =
            (deriv g θ) ^ 2 * θ ^ 2 * (1 - θ) / (k : ℝ)) ↔
      ∃ a b : ℝ, ∀ θ ∈ Set.Ioo (0 : ℝ) 1, g θ = a + b / θ := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hF := isOneParamExpFamily_negBinomMeasure hk
  constructor
  · rintro ⟨t, ht_unb, hatt⟩
    have hθ₀ : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hP₀ := isProbabilityMeasure_negBinomMeasure k hθ₀
    have hd_B₀ : DifferentiableAt ℝ (fun u : ℝ ↦ -Real.log (1 - u)) (1 / 2 : ℝ) :=
      (((Real.hasDerivAt_log (by norm_num)).comp (1 / 2 : ℝ)
        (hasDerivAt_one_sub (1 / 2 : ℝ))).neg).differentiableAt
    obtain ⟨hscore₀, -, -⟩ := hF.hasScoreAt hθ₀ (isOpen_Ioo.mem_nhds hθ₀) hd_B₀
    obtain ⟨-, -, hI₀⟩ := negBinomMeasure_mean_variance_fisherInfo hk hθ₀
    have hI₀_pos : 0 < (fisherInfo (negBinomMeasure k) (1 / 2 : ℝ)).toReal := by
      rw [hI₀]; positivity
    let u₀ : Lp ℝ 2 (negBinomMeasure k (1 / 2 : ℝ)) := expFamilyScoreLp hF hθ₀
    let scores : ℕ → Lp ℝ 2 (negBinomMeasure k (1 / 2 : ℝ)) := fun _ ↦ u₀
    have ht_Lp : MemLp t 2 (negBinomMeasure k (1 / 2 : ℝ)) := ht_unb.1.2 _ hθ₀
    have hg₀ : ∫ y, t y ∂(negBinomMeasure k (1 / 2 : ℝ)) = g (1 / 2 : ℝ) := ht_unb.2 _ hθ₀
    have hdiff_g := hasDerivAt_negBinom_expectation_half hk ht_unb
    let f : Lp ℝ 2 (negBinomMeasure k (1 / 2 : ℝ)) := ht_Lp.toLp t
    let p : Lp ℝ 2 (negBinomMeasure k (1 / 2 : ℝ)) :=
      scoreProj (negBinomMeasure k) (1 / 2 : ℝ) scores 1 f
    have hp_eq := k1_projection_eq (scores := scores) hscore₀ hI₀_pos ht_Lp hg₀ hdiff_g.deriv
    have hnorm_p := k1_projection_norm_sq (scores := scores) hscore₀ hI₀_pos ht_Lp hg₀ hdiff_g.deriv
    have hnorm_f : ‖f‖ ^ 2 = variance t (negBinomMeasure k (1 / 2 : ℝ)) + (g (1 / 2 : ℝ)) ^ 2 := by
      rw [variance_eq_sub ht_Lp, hg₀, ← real_inner_self_eq_norm_sq f, L2.inner_def]
      have hcongr : (fun y ↦ inner ℝ (f y) (f y)) =ᵐ[negBinomMeasure k (1 / 2 : ℝ)]
          fun y ↦ (t ^ 2) y := by
        filter_upwards [ht_Lp.coeFn_toLp] with y hy; simp [f, hy, sq]
      rw [integral_congr_ae hcongr]; ring
    have hatt₀ := hatt (1 / 2 : ℝ) hθ₀
    have hcr_eq : (deriv g (1 / 2 : ℝ)) ^ 2 / (fisherInfo (negBinomMeasure k) (1 / 2 : ℝ)).toReal =
        (deriv g (1 / 2 : ℝ)) ^ 2 * (1 / 2 : ℝ) ^ 2 * (1 - (1 / 2 : ℝ)) / (k : ℝ) := by
      rw [hI₀]; field_simp [hk_pos.ne']
    have horth_fp : inner ℝ p (f - p) = 0 := by
      dsimp only [p]; rw [scoreProj_def]
      exact Submodule.inner_right_of_mem_orthogonal (Submodule.starProjection_apply_mem _ _)
        (Submodule.sub_starProjection_mem_orthogonal f)
    have hpyth : ‖f‖ ^ 2 = ‖p‖ ^ 2 + ‖f - p‖ ^ 2 := by
      simpa only [sq, add_sub_cancel p f] using
        norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero p (f - p) horth_fp
    have hfp : f = p := sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (f - p)]))
    let c₁ : ℝ := g (1 / 2 : ℝ)
    let c₂ : ℝ := deriv g (1 / 2 : ℝ) / (fisherInfo (negBinomMeasure k) (1 / 2 : ℝ)).toReal
    have hae_lin : (fun y : ℕ ↦ c₁ + c₂ * u₀ y) =ᵐ[negBinomMeasure k (1 / 2 : ℝ)] t := by
      have hcoe := Lp.ext_iff.mp (hp_eq.symm.trans (hfp.symm : p = f))
      let c1Lp := indicatorConstLp 2 MeasurableSet.univ
        (measure_ne_top (negBinomMeasure k (1 / 2 : ℝ)) Set.univ) (1 : ℝ)
      filter_upwards [hcoe, Lp.coeFn_add (c₁ • c1Lp) (c₂ • u₀), Lp.coeFn_smul c₁ c1Lp,
        Lp.coeFn_smul c₂ u₀, indicatorConstLp_coeFn (p := 2) (hs := MeasurableSet.univ)
          (hμs := measure_ne_top (negBinomMeasure k (1 / 2 : ℝ)) Set.univ) (c := (1 : ℝ)),
        ht_Lp.coeFn_toLp] with y hy1 hy_add hy_sm1 hy_sm2 hy2 hy3
      rw [hy_add, Pi.add_apply, hy_sm1, hy_sm2, Pi.smul_apply, Pi.smul_apply, hy2,
        Set.indicator_univ, smul_eq_mul, smul_eq_mul, mul_one] at hy1
      exact hy1.trans hy3
    let B'₀ : ℝ := deriv (fun u : ℝ ↦ -Real.log (1 - u)) (1 / 2 : ℝ)
    let m₀ : ℝ := ∫ x : ℕ, -(x : ℝ) ∂(negBinomMeasure k (1 / 2 : ℝ))
    let α : ℝ := c₁ - c₂ * B'₀ * m₀
    let β : ℝ := -c₂ * B'₀
    have hall_y : ∀ y : ℕ, t y = α + β * (y : ℝ) := fun y ↦ by
      have hpos_sing : negBinomMeasure k (1 / 2 : ℝ) {y} ≠ 0 := by
        rw [negBinomMeasure_def, TauCeti.Probability.negativeBinomialMeasure_singleton_ne_zero_iff
          (Nat.cast_nonneg k) (by norm_num) (by norm_num)]
        exact Or.inr ⟨hk_pos, by norm_num⟩
      have hboth := hae_lin.and (expFamilyScoreLp_ae_eq hF hθ₀)
      rw [ae_iff] at hboth
      have hpt : c₁ + c₂ * u₀ y = t y ∧ u₀ y = B'₀ * (-(y : ℝ) - m₀) := by
        by_contra hnot
        exact hpos_sing (measure_mono_null (Set.singleton_subset_iff.mpr hnot) hboth)
      dsimp [α, β]; rw [← hpt.1, hpt.2]; ring
    refine ⟨α - β * (k : ℝ), β * (k : ℝ), fun θ hθ ↦ ?_⟩
    have hPθ := isProbabilityMeasure_negBinomMeasure k hθ
    have hmean_y : ∫ y : ℕ, (y : ℝ) ∂(negBinomMeasure k θ) = (k : ℝ) * (1 - θ) / θ := by
      have hm := TauCeti.Probability.integral_id_map_cast_negativeBinomialMeasure
        (r := (k : ℝ)) (p := θ) (Nat.cast_nonneg k) hθ.1 hθ.2.le
      rw [← negBinomMeasure_def, integral_map (by fun_prop) (by fun_prop)] at hm; exact hm
    rw [← ht_unb.2 θ hθ]; simp_rw [hall_y]
    rw [integral_add (integrable_const _)
        (((memLp_natCast_negBinomMeasure hk hθ).integrable one_le_two).const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul, hmean_y]
    field_simp [hθ.1.ne']; ring
  · rintro ⟨a, b, hg_eq⟩
    let t : ℕ → ℝ := fun y ↦ a + (b / (k : ℝ)) * ((k + y : ℕ) : ℝ)
    refine ⟨t, ⟨⟨measurable_of_countable _, fun θ hθ ↦ ?_⟩, fun θ hθ ↦ ?_⟩, fun θ hθ ↦ ?_⟩
    · have hPθ := isProbabilityMeasure_negBinomMeasure k hθ
      have hN_Lp : MemLp (fun y : ℕ ↦ ((k + y : ℕ) : ℝ)) 2 (negBinomMeasure k θ) := by
        rw [show (fun y : ℕ ↦ ((k + y : ℕ) : ℝ)) = fun y : ℕ ↦ (k : ℝ) + (y : ℝ) by
          ext y; push_cast; ring]
        exact (memLp_const (k : ℝ)).add (memLp_natCast_negBinomMeasure hk hθ)
      exact (memLp_const a).add (hN_Lp.const_mul _)
    · have hPθ := isProbabilityMeasure_negBinomMeasure k hθ
      obtain ⟨hmean_N, -, -⟩ := negBinomMeasure_mean_variance_fisherInfo hk hθ
      have hN_int : Integrable (fun y : ℕ ↦ ((k + y : ℕ) : ℝ)) (negBinomMeasure k θ) := by
        simp only [Nat.cast_add]
        exact (integrable_const _).add ((memLp_natCast_negBinomMeasure hk hθ).integrable one_le_two)
      dsimp [t]; rw [integral_add (integrable_const _) (hN_int.const_mul _), integral_const,
        probReal_univ, one_smul, integral_const_mul, hmean_N, hg_eq θ hθ]
      field_simp [hk_pos.ne', hθ.1.ne']
    · have hPθ := isProbabilityMeasure_negBinomMeasure k hθ
      obtain ⟨-, hvar_N, -⟩ := negBinomMeasure_mean_variance_fisherInfo hk hθ
      have hd_g : deriv g θ = -b / θ ^ 2 := by
        have hev : g =ᶠ[𝓝 θ] fun u ↦ a + b * u⁻¹ := by
          filter_upwards [isOpen_Ioo.mem_nhds hθ] with u hu; rw [hg_eq u hu, div_eq_mul_inv]
        rw [hev.deriv_eq, (((hasDerivAt_inv hθ.1.ne').const_mul b).const_add a).deriv]
        field_simp [hθ.1.ne']
      dsimp [t]; rw [variance_const_add (measurable_of_countable _).aestronglyMeasurable,
        variance_const_mul, hvar_N, hd_g]; field_simp [hk_pos.ne', hθ.1.ne']

/-- Unbiased estimator $(k - 1) / (N(y) - 1) = (k - 1) / (k + y - 1)$ of $\theta$ under
negative-binomial sampling with $k \ge 2$ successes. -/
@[expose] noncomputable def negBinomThetaEst (k y : ℕ) : ℝ :=
  ((k - 1 : ℕ) : ℝ) / ((k + y - 1 : ℕ) : ℝ)
lemma negBinomThetaEst_def (k : ℕ) :
    negBinomThetaEst k = fun y ↦ ((k - 1 : ℕ) : ℝ) / ((k + y - 1 : ℕ) : ℝ) := rfl
@[simp, grind =] theorem negBinomThetaEst_apply (k y : ℕ) :
    negBinomThetaEst k y = ((k - 1 : ℕ) : ℝ) / ((k + y - 1 : ℕ) : ℝ) := rfl

/-- General completeness / UMVUE theorem for one-parameter exponential families on countable
discrete spaces when the sufficient statistic $T$ is injective: every Bahadur estimate is the
UMVUE of its own expectation function. -/
theorem expFamily_isUmvue_of_injective {S : Type*} [MeasurableSpace S] [Countable S]
    [MeasurableSingletonClass S] {Θ : Set ℝ} {P : ℝ → Measure S} {μ : Measure S}
    {C : S → ℝ} {A B : ℝ → ℝ} {T : S → ℝ} (hF : IsOneParamExpFamily Θ P μ C A B T)
    (hT_inj : Function.Injective T) {t : S → ℝ} (ht : IsBahadurEstimate P Θ t) :
    IsUmvue P Θ (fun θ ↦ ∫ s, t s ∂(P θ)) t := by
  have hcomap : MeasurableSpace.comap T inferInstance = ‹MeasurableSpace S› := by
    ext E; exact ⟨fun _ ↦ MeasurableSet.of_discrete, fun _ ↦
      ⟨T '' E, ((Set.to_countable E).image T).measurableSet, Set.preimage_image_eq E hT_inj⟩⟩
  refine ⟨⟨ht, fun _ _ ↦ rfl⟩, fun θ hθ ↦ ⟨⟨ht, fun _ _ ↦ rfl⟩, fun f hf hf_unb ↦ ?_⟩⟩
  have hPθ : IsProbabilityMeasure (P θ) := (isOneParamExpFamily_iff.mp hF).2.2.2.2.2.2.1 θ hθ
  let u : S → ℝ := t - f
  have hu_Lp : MemLp u 2 (P θ) := (ht.2 θ hθ).sub hf
  have horth : ∀ w ∈ expFamilyLRSubspace Θ P A B T θ, inner ℝ (hu_Lp.toLp u) w = 0 := by
    rw [expFamilyLRSubspace_def]
    let L := innerSL ℝ (hu_Lp.toLp u)
    have hker_closed : IsClosed ((L.ker : Submodule ℝ (Lp ℝ 2 (P θ))) : Set (Lp ℝ 2 (P θ))) :=
      L.isClosed_ker
    have hle : Submodule.span ℝ
        {f : Lp ℝ 2 (P θ) | ∃ δ ∈ Θ, ∃ hLR : MemLp (expLikelihoodRatio A B T δ θ) 2 (P θ),
          f = hLR.toLp (expLikelihoodRatio A B T δ θ)} ≤ L.ker := by
      refine Submodule.span_le.mpr ?_
      rintro w ⟨δ, hδ, hLR_Lp, rfl⟩
      have hPδ : IsProbabilityMeasure (P δ) := (isOneParamExpFamily_iff.mp hF).2.2.2.2.2.2.1 δ hδ
      rw [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, innerSL_apply_apply,
        L2.inner_def]
      have hcongr : (fun s ↦ inner ℝ ((hu_Lp.toLp u) s)
            ((hLR_Lp.toLp (expLikelihoodRatio A B T δ θ)) s)) =ᵐ[P θ]
          fun s ↦ expLikelihoodRatio A B T δ θ s * u s := by
        filter_upwards [hu_Lp.coeFn_toLp, hLR_Lp.coeFn_toLp] with s hs1 hs2
        rw [hs1, hs2]; simp [mul_comm]
      rw [integral_congr_ae hcongr]
      have hint_eq : ∫ s, u s ∂(P δ) = ∫ s, expLikelihoodRatio A B T δ θ s * u s ∂(P θ) := by
        rw [hF.eq_withDensity_likelihoodRatio hθ hδ]
        simp only [ENNReal.ofReal]
        rw [integral_withDensity_eq_integral_smul₀ (measurable_of_countable _).aemeasurable]
        refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
        dsimp only
        rw [expLikelihoodRatio_apply, NNReal.smul_def, Real.coe_toNNReal _ (Real.exp_pos _).le]
        rfl
      rw [← hint_eq]; dsimp [u]
      rw [integral_sub (ht.integrable hδ) (hf_unb δ hδ).1, (hf_unb δ hδ).2, sub_self]
    intro w hw
    have hw_ker : w ∈ L.ker := Submodule.topologicalClosure_minimal _ hle hker_closed hw
    rwa [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, innerSL_apply_apply] at hw_ker
  have hmem_sub : hu_Lp.toLp u ∈ expFamilyLRSubspace Θ P A B T θ := by
    rw [expFamilyLRSubspace_eq_lpMeas hF hθ, hcomap]
    exact mem_lpMeas_iff_aestronglyMeasurable.mpr (Lp.aestronglyMeasurable _)
  have hu_zero : hu_Lp.toLp u = 0 := inner_self_eq_zero.mp (horth (hu_Lp.toLp u) hmem_sub)
  have hae_eq : t =ᵐ[P θ] f := by
    have hcoe : (hu_Lp.toLp u : S → ℝ) =ᵐ[P θ] (0 : S → ℝ) := hu_zero ▸ Lp.coeFn_zero ℝ 2 (P θ)
    filter_upwards [hu_Lp.coeFn_toLp, hcoe] with s hs1 hs2
    have : t s - f s = 0 := hs1.symm.trans hs2; linarith
  rw [variance_congr hae_eq]

/-- For negative-binomial sampling with $k \ge 2$, $(k - 1) / (N - 1)$ is unbiased
for $\theta$ and is the UMVUE of $\theta$ on $\Theta = (0, 1)$. -/
theorem negBinom_umvue_theta {k : ℕ} (hk : 2 ≤ k) :
    (∀ θ ∈ Set.Ioo (0 : ℝ) 1, ∫ y, negBinomThetaEst k y ∂(negBinomMeasure k θ) = θ) ∧
      IsUmvue (negBinomMeasure k) (Set.Ioo (0 : ℝ) 1) id (negBinomThetaEst k) := by
  have hk1 : 1 ≤ k := by omega
  have hkm1 : 1 ≤ k - 1 := by omega
  have hchoose_id : ∀ y : ℕ,
      ((y + k - 1).choose y : ℝ) * (((k - 1 : ℕ) : ℝ) / ((k + y - 1 : ℕ) : ℝ)) =
        ((y + (k - 1) - 1).choose y : ℝ) := fun y ↦ by
    rw [mul_div_assoc', div_eq_iff (Nat.cast_pos.mpr (by omega : 0 < k + y - 1)).ne']
    norm_cast; let m : ℕ := y + (k - 1) - 1
    rw [show y + k - 1 = m + 1 by dsimp [m]; omega, show k + y - 1 = m + 1 by dsimp [m]; omega,
      show y + (k - 1) - 1 = m by rfl, show k - 1 = m + 1 - y by dsimp [m]; omega]
    refine Nat.mul_right_cancel (Nat.mul_pos (Nat.factorial_pos y) (Nat.factorial_pos (m - y))) ?_
    have h1 := Nat.choose_mul_factorial_mul_factorial
      (Nat.le_succ_of_le (by dsimp [m]; omega : y ≤ m))
    have h2 := Nat.choose_mul_factorial_mul_factorial (by dsimp [m]; omega : y ≤ m)
    have h3 : (m + 1 - y).factorial = (m + 1 - y) * (m - y).factorial := by
      rw [show m + 1 - y = (m - y) + 1 by dsimp [m]; omega, Nat.factorial_succ]
    calc (m + 1).choose y * (m + 1 - y) * (y.factorial * (m - y).factorial)
        = (m + 1).choose y * y.factorial * (m + 1 - y).factorial := by rw [h3]; ring
      _ = (m + 1) * (m.choose y * y.factorial * (m - y).factorial) := by
          rw [h1, h2, Nat.factorial_succ]
      _ = m.choose y * (m + 1) * (y.factorial * (m - y).factorial) := by ring
  have hunb : ∀ θ ∈ Set.Ioo (0 : ℝ) 1,
      ∫ y, negBinomThetaEst k y ∂(negBinomMeasure k θ) = θ := fun θ hθ ↦ by
    rw [integral_negBinomMeasure_eq_tsum hk1 hθ]
    have hterm : ∀ y : ℕ,
        ((y + k - 1).choose y : ℝ) * θ ^ k * (1 - θ) ^ y * negBinomThetaEst k y =
          θ * (((y + (k - 1) - 1).choose y : ℝ) * θ ^ (k - 1) * (1 - θ) ^ y) := fun y ↦ by
      rw [negBinomThetaEst_apply]
      have hpow : θ ^ k = θ * θ ^ (k - 1) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
      rw [hpow, show ((y + k - 1).choose y : ℝ) * (θ * θ ^ (k - 1)) * (1 - θ) ^ y *
          (((k - 1 : ℕ) : ℝ) / ((k + y - 1 : ℕ) : ℝ)) =
        (((y + k - 1).choose y : ℝ) * (((k - 1 : ℕ) : ℝ) / ((k + y - 1 : ℕ) : ℝ))) *
          (θ * θ ^ (k - 1)) * (1 - θ) ^ y by ring, hchoose_id y]; ring
    simp_rw [hterm, tsum_mul_left]
    have hsum1 : ∑' y : ℕ, ((y + (k - 1) - 1).choose y : ℝ) * θ ^ (k - 1) * (1 - θ) ^ y = 1 := by
      have h1 := integral_negBinomMeasure_eq_tsum hkm1 hθ (fun _ : ℕ ↦ (1 : ℝ))
      have hP := isProbabilityMeasure_negBinomMeasure (k - 1) hθ
      simp only [integral_const, probReal_univ, one_smul, mul_one] at h1; exact h1.symm
    rw [hsum1, mul_one]
  have hbah : IsBahadurEstimate (negBinomMeasure k) (Set.Ioo (0 : ℝ) 1) (negBinomThetaEst k) := by
    refine ⟨measurable_of_countable _, fun θ hθ ↦ ?_⟩
    have hPθ := isProbabilityMeasure_negBinomMeasure k hθ
    refine MemLp.of_bound (measurable_of_countable _).aestronglyMeasurable 1
      (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, negBinomThetaEst_apply, abs_of_nonneg (by positivity),
      div_le_one (Nat.cast_pos.mpr (by omega))]
    exact Nat.cast_le.mpr (by omega)
  have humvue := expFamily_isUmvue_of_injective (isOneParamExpFamily_negBinomMeasure hk1)
    (neg_injective.comp Nat.cast_injective) hbah
  exact ⟨hunb, ⟨⟨hbah, hunb⟩, fun θ hθ ↦ ⟨⟨hbah, hunb⟩, fun f hf hf_unb ↦
    (humvue.2 θ hθ).2 f hf fun δ hδ ↦ ⟨(hf_unb δ hδ).1, (hf_unb δ hδ).2.trans (hunb δ hδ).symm⟩⟩⟩⟩

end NegativeBinomialPlan
/-! ### Section 5.4: Binomial UMVUEs, Blackwellization, Homework 4, and Odds Ratio -/
section BinomialUmvueAndOdds
/-- Every real-valued statistic on `Fin (n + 1)` is the UMVUE of its own expectation function
under `binomialMeasure n` on $\Theta = (0, 1)$. -/
theorem binomial_isUmvue_expectation (n : ℕ) (t : Fin (n + 1) → ℝ) :
    IsUmvue (binomialMeasure n) (Set.Ioo (0 : ℝ) 1)
      (fun θ ↦ ∫ y, t y ∂(binomialMeasure n θ)) t :=
  expFamily_isUmvue_of_injective (isOneParamExpFamily_binomialMeasure n)
    (Nat.cast_injective.comp Fin.val_injective)
    ⟨measurable_of_countable _, fun _ _ ↦ MemLp.of_discrete⟩

/-- UMVUE $T(T - 1) / (n(n - 1))$ of $\theta^2$ under binomial sampling ($n \ge 2$). -/
@[expose] noncomputable def binomialThetaSqEst (n : ℕ) (y : Fin (n + 1)) : ℝ :=
  (y.1 : ℝ) * ((y.1 : ℝ) - 1) / ((n : ℝ) * ((n : ℝ) - 1))
lemma binomialThetaSqEst_def (n : ℕ) :
    binomialThetaSqEst n =
      fun y : Fin (n + 1) ↦ (y.1 : ℝ) * ((y.1 : ℝ) - 1) / ((n : ℝ) * ((n : ℝ) - 1)) := rfl
@[simp, grind =] theorem binomialThetaSqEst_apply (n : ℕ) (y : Fin (n + 1)) :
    binomialThetaSqEst n y = (y.1 : ℝ) * ((y.1 : ℝ) - 1) / ((n : ℝ) * ((n : ℝ) - 1)) := rfl

/-- Unbiasedness of `binomialThetaSqEst n` for $\theta^2$ when $n \ge 2$. -/
theorem binomialThetaSqEst_unbiased {n : ℕ} (hn : 2 ≤ n)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    ∫ y, binomialThetaSqEst n y ∂(binomialMeasure n θ) = θ ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn; linarith
  obtain ⟨hmean, hvar, -⟩ := binomialMeasure_mean_variance_fisherInfo (by omega : 1 ≤ n) hθ
  have hsq : ∫ y : Fin (n + 1), (y.1 : ℝ) ^ 2 ∂(binomialMeasure n θ) =
      (n : ℝ) * θ * (1 - θ) + ((n : ℝ) * θ) ^ 2 := by
    have hv := variance_eq_sub (MemLp.of_discrete :
      MemLp (fun y : Fin (n + 1) ↦ (y.1 : ℝ)) 2 (binomialMeasure n θ))
    simp only [Pi.pow_apply] at hv; rw [hmean] at hv; linarith
  have hnum : ∫ y : Fin (n + 1), (y.1 : ℝ) * ((y.1 : ℝ) - 1) ∂(binomialMeasure n θ) =
      (n : ℝ) * ((n : ℝ) - 1) * θ ^ 2 := by
    rw [show (fun y : Fin (n + 1) ↦ (y.1 : ℝ) * ((y.1 : ℝ) - 1)) =
        fun y : Fin (n + 1) ↦ (y.1 : ℝ) ^ 2 - (y.1 : ℝ) by ext y; ring,
      integral_sub Integrable.of_finite Integrable.of_finite, hsq, hmean]; ring
  simp_rw [binomialThetaSqEst_apply, div_eq_mul_inv]
  rw [integral_mul_const, hnum]; field_simp [hn_pos.ne', hnm1_pos.ne']

/-- For $n \ge 2$, $T(T - 1) / (n(n - 1))$ is the UMVUE of $\theta^2$ on $(0, 1)$. -/
theorem binomialThetaSqEst_isUmvue {n : ℕ} (hn : 2 ≤ n) :
    IsUmvue (binomialMeasure n) (Set.Ioo (0 : ℝ) 1) (fun θ ↦ θ ^ 2) (binomialThetaSqEst n) := by
  have h := binomial_isUmvue_expectation n (binomialThetaSqEst n)
  have hu : ∀ θ ∈ Set.Ioo (0 : ℝ) 1,
      ∫ y, binomialThetaSqEst n y ∂(binomialMeasure n θ) = θ ^ 2 :=
    fun θ hθ ↦ binomialThetaSqEst_unbiased hn hθ
  exact ⟨⟨h.1.1, hu⟩, fun θ hθ ↦ ⟨⟨h.1.1, hu⟩, fun f hf hfu ↦
    (h.2 θ hθ).2 f hf fun δ hδ ↦ ⟨(hfu δ hδ).1, (hfu δ hδ).2.trans (hu δ hδ).symm⟩⟩⟩

/-- Bernoulli($\theta$) probability measure on `Bool` for Blackwellization. -/
@[expose] noncomputable def bernoulliBoolMeasure (θ : ℝ) : Measure Bool :=
  Measure.sum fun b : Bool ↦
    ENNReal.ofReal (if b then (clampUnitInterval θ : ℝ) else 1 - (clampUnitInterval θ : ℝ)) •
      Measure.dirac b
lemma bernoulliBoolMeasure_def (θ : ℝ) :
    bernoulliBoolMeasure θ =
      Measure.sum fun b : Bool ↦
        ENNReal.ofReal (if b then (clampUnitInterval θ : ℝ) else 1 - (clampUnitInterval θ : ℝ)) •
          Measure.dirac b := rfl
instance isProbabilityMeasure_bernoulliBoolMeasure (θ : ℝ) :
    IsProbabilityMeasure (bernoulliBoolMeasure θ) := by
  refine ⟨?_⟩
  rw [bernoulliBoolMeasure_def, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype,
    Fintype.sum_bool]
  simp only [smul_apply, measure_univ, smul_eq_mul, mul_one, ite_true, Bool.false_eq_true,
    ite_false]
  rw [← ENNReal.ofReal_add (clampUnitInterval θ).2.1 (sub_nonneg.mpr (clampUnitInterval θ).2.2),
    add_sub_cancel, ENNReal.ofReal_one]

/-- Product measure of $n$ iid $\mathrm{Bernoulli}(\theta)$ trials on `Fin n → Bool`. -/
@[expose] noncomputable def bernoulliPiMeasure (n : ℕ) (θ : ℝ) : Measure (Fin n → Bool) :=
  Measure.pi fun _ : Fin n ↦ bernoulliBoolMeasure θ
lemma bernoulliPiMeasure_def (n : ℕ) (θ : ℝ) :
    bernoulliPiMeasure n θ = Measure.pi fun _ : Fin n ↦ bernoulliBoolMeasure θ := rfl
instance isProbabilityMeasure_bernoulliPiMeasure (n : ℕ) (θ : ℝ) :
    IsProbabilityMeasure (bernoulliPiMeasure n θ) := by
  rw [bernoulliPiMeasure_def]; infer_instance

/-- Total success count $T(\omega) = \sum_{i=1}^n \mathbf{1}\{\omega_i = \mathrm{true}\}$ in
`Fin (n + 1)`. -/
@[expose] def bernoulliSum {n : ℕ} (ω : Fin n → Bool) : Fin (n + 1) :=
  ⟨(Finset.univ.filter fun i : Fin n ↦ ω i = true).card,
    Nat.lt_succ_of_le (le_trans (Finset.card_filter_le _ _) (by simp))⟩

/-- Indicator $\mathbf{1}\{X_1 = X_2 = 1\}$ of successes on the first two trials ($n \ge 2$). -/
@[expose] def bernoulliFirstTwoInd (n : ℕ) (ω : Fin n → Bool) : ℝ :=
  if h : 2 ≤ n then
    if ω ⟨0, by omega⟩ = true ∧ ω ⟨1, by omega⟩ = true then 1 else 0
  else 0

private lemma bernoulliPiMeasure_singleton {n : ℕ} {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (ω : Fin n → Bool) :
    bernoulliPiMeasure n θ {ω} =
      ENNReal.ofReal (θ ^ (bernoulliSum ω).1 * (1 - θ) ^ (n - (bernoulliSum ω).1)) := by
  rw [bernoulliPiMeasure_def, show ({ω} : Set (Fin n → Bool)) = Set.univ.pi fun i ↦ {ω i} by
      ext η; simp [funext_iff],
    Measure.pi_pi]
  have hfac : ∀ i : Fin n, bernoulliBoolMeasure θ {ω i} =
      ENNReal.ofReal (if ω i = true then θ else 1 - θ) := fun i ↦ by
    rw [bernoulliBoolMeasure_def, Measure.sum_apply _ MeasurableSet.of_discrete, tsum_fintype,
      Fintype.sum_bool, coe_clampUnitInterval_of_mem hθ]
    cases ω i <;> simp
  simp_rw [hfac]
  rw [← ENNReal.ofReal_prod_of_nonneg (s := Finset.univ)
    fun i _ ↦ by split_ifs <;> linarith [hθ.1, hθ.2]]
  congr 1
  rw [Finset.prod_ite]
  simp only [Finset.prod_const, Finset.filter_not]
  have hcompl : (Finset.univ \ Finset.univ.filter (fun i : Fin n ↦ ω i = true)).card =
      n - (bernoulliSum ω).1 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    simp [bernoulliSum]
  rw [hcompl]; dsimp [bernoulliSum]

private lemma card_bernoulliSum_fiber (n m : ℕ) :
    (Finset.univ.filter fun ω : Fin n → Bool ↦ (bernoulliSum ω).1 = m).card = n.choose m := by
  let e : (Fin n → Bool) ≃ Finset (Fin n) :=
    { toFun := fun ω ↦ Finset.univ.filter fun i ↦ ω i = true
      invFun := fun S i ↦ decide (i ∈ S)
      left_inv := fun ω ↦ by ext i; cases h : ω i <;> simp [h]
      right_inv := fun S ↦ by ext i; simp }
  rw [show (Finset.univ.filter fun ω : Fin n → Bool ↦ (bernoulliSum ω).1 = m).card =
      ((Finset.univ : Finset (Fin n)).powersetCard m).card from
    Finset.card_bij (fun ω _ ↦ e ω)
      (fun ω hω ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hω).2⟩)
      (fun _ _ _ _ h ↦ e.injective h)
      (fun S hS ↦ ⟨e.symm S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa [bernoulliSum, e] using (Finset.mem_powersetCard.mp hS).2⟩, e.apply_symm_apply S⟩),
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma card_bernoulliSum_fiber_firstTwo {n : ℕ} (hn : 2 ≤ n) (m : ℕ) :
    (Finset.univ.filter fun ω : Fin n → Bool ↦
      (bernoulliSum ω).1 = m ∧ ω ⟨0, by omega⟩ = true ∧ ω ⟨1, by omega⟩ = true).card =
      if 2 ≤ m then (n - 2).choose (m - 2) else 0 := by
  let p : Finset (Fin n) := {⟨0, by omega⟩, ⟨1, by omega⟩}
  have hp_card : p.card = 2 := Finset.card_pair (by simp)
  split_ifs with hm
  · rw [show n - 2 = (Finset.univ \ p).card by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hp_card],
      ← Finset.card_powersetCard]
    refine Finset.card_bij
      (fun ω _ ↦ (Finset.univ.filter fun i ↦ ω i = true) \ p)
      (fun ω hω ↦ ?_) (fun ω₁ hω₁ ω₂ hω₂ h ↦ ?_) (fun S hS ↦ ?_)
    · obtain ⟨_, hsum, h0, h1⟩ := Finset.mem_filter.mp hω
      have hsub : p ⊆ Finset.univ.filter fun i ↦ ω i = true := by
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩
        · rw [Finset.mem_singleton.mp hx']; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
      refine Finset.mem_powersetCard.mpr
        ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ _) le_rfl, ?_⟩
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hp_card]
      change (bernoulliSum ω).1 - 2 = m - 2; omega
    · obtain ⟨_, _, h0₁, h1₁⟩ := Finset.mem_filter.mp hω₁
      obtain ⟨_, _, h0₂, h1₂⟩ := Finset.mem_filter.mp hω₂
      ext i; by_cases hip : i ∈ p
      · rcases Finset.mem_insert.mp hip with rfl | hi'
        · rw [h0₁, h0₂]
        · rw [Finset.mem_singleton.mp hi', h1₁, h1₂]
      · have heq : (i ∈ (Finset.univ.filter fun j ↦ ω₁ j = true) \ p) ↔
            (i ∈ (Finset.univ.filter fun j ↦ ω₂ j = true) \ p) := by rw [h]
        simp only [Finset.mem_sdiff, hip, not_false_eq_true, and_true, Finset.mem_filter,
          Finset.mem_univ, true_and] at heq
        cases h₁ : ω₁ i <;> cases h₂ : ω₂ i <;> simp_all
    · obtain ⟨hS_sub, hS_card⟩ := Finset.mem_powersetCard.mp hS
      refine ⟨fun i ↦ decide (i ∈ S ∪ p), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩, ?_⟩
      · have hfilt : (Finset.univ.filter fun i : Fin n ↦ decide (i ∈ S ∪ p) = true) = S ∪ p := by
          ext i; simp
        have hdisj : Disjoint S p := Finset.disjoint_left.mpr fun i hi hip ↦
          (Finset.mem_sdiff.mp (hS_sub hi)).2 hip
        change (Finset.univ.filter fun i : Fin n ↦ decide (i ∈ S ∪ p) = true).card = m
        rw [hfilt, Finset.card_union_of_disjoint hdisj, hS_card, hp_card]; omega
      · simp [p]
      · simp [p]
      · have hfilt : (Finset.univ.filter fun i : Fin n ↦ decide (i ∈ S ∪ p) = true) = S ∪ p := by
          ext i; simp
        have hdisj : Disjoint S p := Finset.disjoint_left.mpr fun i hi hip ↦
          (Finset.mem_sdiff.mp (hS_sub hi)).2 hip
        rw [hfilt, Finset.union_sdiff_cancel_right hdisj]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro ω _ ⟨_, h0, h1⟩
    have hsub : p ⊆ Finset.univ.filter fun i : Fin n ↦ ω i = true := by
      intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩
      · rw [Finset.mem_singleton.mp hx']; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
    have hle := Finset.card_le_card hsub; rw [hp_card] at hle
    change 2 ≤ (bernoulliSum ω).1 at hle; omega

/-- Rao–Blackwellization for $n \ge 2$ iid $\mathrm{Bernoulli}(\theta)$ trials: conditioning
the indicator $\mathbf{1}\{X_1 = X_2 = 1\}$ on the total count $T = \sum_{i=1}^n X_i$ yields
the UMVUE $T(T - 1) / (n(n - 1))$ of $\theta^2$. -/
theorem binomialThetaSqEst_eq_condExp_bernoulliPi {n : ℕ} (hn : 2 ≤ n)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    (bernoulliPiMeasure n θ)[bernoulliFirstTwoInd n |
        MeasurableSpace.comap (bernoulliSum (n := n)) inferInstance] =ᵐ[bernoulliPiMeasure n θ]
      fun ω ↦ binomialThetaSqEst n (bernoulliSum ω) := by
  classical
  have hm_le : MeasurableSpace.comap (bernoulliSum (n := n)) inferInstance ≤
      (inferInstance : MeasurableSpace (Fin n → Bool)) := (measurable_of_countable _).comap_le
  have hfin_m : SigmaFinite ((bernoulliPiMeasure n θ).trim hm_le) := inferInstance
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm_le
    (Integrable.of_finite (μ := bernoulliPiMeasure n θ))
    (fun _ _ _ ↦ (Integrable.of_finite (μ := bernoulliPiMeasure n θ)).integrableOn)
    (fun s hs _ ↦ ?_)
    ((measurable_of_countable (binomialThetaSqEst n)).comp
      (measurable_iff_comap_le.mpr le_rfl)).aestronglyMeasurable).symm
  rcases hs with ⟨E, _, rfl⟩
  have hfib : ∀ y : Fin (n + 1),
      ∫ ω in bernoulliSum ⁻¹' {y}, bernoulliFirstTwoInd n ω ∂(bernoulliPiMeasure n θ) =
        ∫ ω in bernoulliSum ⁻¹' {y}, binomialThetaSqEst n (bernoulliSum ω)
          ∂(bernoulliPiMeasure n θ) := fun y ↦ by
    let S := Finset.univ.filter fun ω : Fin n → Bool ↦ bernoulliSum ω = y
    have hset_eq : bernoulliSum ⁻¹' ({y} : Set (Fin (n + 1))) = ↑S := by ext ω; simp [S]
    rw [hset_eq]
    have hL := integral_fintype (μ := (bernoulliPiMeasure n θ).restrict ↑S)
      (f := bernoulliFirstTwoInd n) Integrable.of_finite
    have hR := integral_fintype (μ := (bernoulliPiMeasure n θ).restrict ↑S)
      (f := fun ω ↦ binomialThetaSqEst n (bernoulliSum ω)) Integrable.of_finite
    rw [hL, hR]
    have hrew : ∀ g : (Fin n → Bool) → ℝ,
        (∑ ω : Fin n → Bool, ((bernoulliPiMeasure n θ).restrict ↑S).real {ω} • g ω) =
          (θ ^ y.1 * (1 - θ) ^ (n - y.1)) * ∑ ω ∈ S, g ω := fun g ↦ by
      rw [← Finset.sum_subset (Finset.subset_univ S) (fun ω _ hnot ↦ ?_), Finset.mul_sum]
      · refine Finset.sum_congr rfl fun ω hω ↦ ?_
        have hnn : 0 ≤ θ ^ y.1 * (1 - θ) ^ (n - y.1) := by
          have := hθ.1.le; have := sub_nonneg.mpr hθ.2.le; positivity
        rw [Measure.real, Measure.restrict_apply MeasurableSet.of_discrete,
          Set.singleton_inter_of_mem (Finset.mem_coe.mpr hω),
          bernoulliPiMeasure_singleton hθ ω, (Finset.mem_filter.mp hω).2,
          ENNReal.toReal_ofReal hnn, smul_eq_mul, mul_comm]
      · rw [Measure.real, Measure.restrict_apply MeasurableSet.of_discrete,
          Set.singleton_inter_of_notMem (by simpa using hnot),
          measure_empty, ENNReal.toReal_zero, zero_smul]
    rw [hrew (bernoulliFirstTwoInd n), hrew (fun ω ↦ binomialThetaSqEst n (bernoulliSum ω))]
    congr 1
    have hfilt_eq : S = Finset.univ.filter fun ω : Fin n → Bool ↦ (bernoulliSum ω).1 = y.1 := by
      ext ω; simp [S, Fin.ext_iff]
    have hsum_rhs : (∑ ω ∈ S, binomialThetaSqEst n (bernoulliSum ω)) =
        (n.choose y.1 : ℝ) * binomialThetaSqEst n y := by
      rw [Finset.sum_congr rfl fun ω hω ↦ by rw [(Finset.mem_filter.mp hω).2],
        Finset.sum_const, nsmul_eq_mul, hfilt_eq, card_bernoulliSum_fiber n y.1]
    have hsum_lhs : (∑ ω ∈ S, bernoulliFirstTwoInd n ω) =
        ((if 2 ≤ y.1 then (n - 2).choose (y.1 - 2) else 0 : ℕ) : ℝ) := by
      rw [hfilt_eq]
      simp_rw [show ∀ ω : Fin n → Bool, bernoulliFirstTwoInd n ω =
        if ω ⟨0, by omega⟩ = true ∧ ω ⟨1, by omega⟩ = true then 1 else 0 from
        fun ω ↦ by simp [bernoulliFirstTwoInd, hn]]
      rw [← Finset.sum_filter, Finset.filter_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
        card_bernoulliSum_fiber_firstTwo hn y.1]
    rw [hsum_lhs, hsum_rhs, binomialThetaSqEst_apply]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn; linarith
    rw [← mul_div_assoc, eq_div_iff (mul_ne_zero hn_pos.ne' hnm1_pos.ne')]
    let k : ℕ := y.1
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp y.2
    change ((if 2 ≤ k then (n - 2).choose (k - 2) else 0 : ℕ) : ℝ) * ((n : ℝ) * ((n : ℝ) - 1)) =
      (n.choose k : ℝ) * ((k : ℝ) * ((k : ℝ) - 1))
    split_ifs with hk2
    · have hstep1 : k * n.choose k = n * (n - 1).choose (k - 1) := by
        have h := Nat.add_one_mul_choose_eq (n - 1) (k - 1)
        rw [show n - 1 + 1 = n by omega, show k - 1 + 1 = k by omega] at h; linarith
      have hstep2 : (k - 1) * (n - 1).choose (k - 1) = (n - 2).choose (k - 2) * (n - 1) := by
        have h := Nat.add_one_mul_choose_eq (n - 2) (k - 2)
        rw [show n - 2 + 1 = n - 1 by omega, show k - 2 + 1 = k - 1 by omega] at h; linarith
      have hnat_id : (n - 2).choose (k - 2) * (n * (n - 1)) = n.choose k * (k * (k - 1)) := by
        calc (n - 2).choose (k - 2) * (n * (n - 1))
            = ((n - 2).choose (k - 2) * (n - 1)) * n := by ring
          _ = ((k - 1) * (n - 1).choose (k - 1)) * n := by rw [← hstep2]
          _ = (n * (n - 1).choose (k - 1)) * (k - 1) := by ring
          _ = (k * n.choose k) * (k - 1) := by rw [← hstep1]
          _ = n.choose k * (k * (k - 1)) := by ring
      have := congrArg (Nat.cast : ℕ → ℝ) hnat_id
      push_cast [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 1 ≤ k)] at this
      exact this
    · rw [Nat.cast_zero, zero_mul]
      rcases (by omega : k = 0 ∨ k = 1) with hk0 | hk1
      · simp [hk0]
      · simp [hk1]
  have hdisj : Pairwise (Function.onFun Disjoint
      fun y : Fin (n + 1) ↦ bernoulliSum ⁻¹' ({y} : Set (Fin (n + 1)))) :=
    fun _ _ hne ↦ Disjoint.preimage _ (Set.disjoint_singleton.mpr hne)
  have hint_ind : ∀ g : (Fin n → Bool) → ℝ,
      ∫ ω in bernoulliSum ⁻¹' E, g ω ∂(bernoulliPiMeasure n θ) =
        ∑ y ∈ Finset.univ.filter (· ∈ E),
          ∫ ω in bernoulliSum ⁻¹' {y}, g ω ∂(bernoulliPiMeasure n θ) := fun g ↦ by
    rw [show (bernoulliSum (n := n) ⁻¹' E) =
        ⋃ y ∈ Finset.univ.filter (· ∈ E), bernoulliSum ⁻¹' ({y} : Set (Fin (n + 1))) by ext ω; simp]
    exact integral_biUnion_finset _ (fun _ _ ↦ MeasurableSet.of_discrete)
      (fun _ _ _ _ hne ↦ hdisj hne) (fun _ _ ↦ Integrable.of_finite.integrableOn)
  rw [hint_ind _, hint_ind _]
  exact Finset.sum_congr rfl fun y _ ↦ (hfib y).symm

/-- UMVUE $T(n - T) / (n^2(n - 1))$ of $\mathrm{Var}_\theta(\bar{X}) = \theta(1-\theta)/n$
under binomial sampling ($n \ge 2$). -/
@[expose] noncomputable def binomialVarMeanEst (n : ℕ) (y : Fin (n + 1)) : ℝ :=
  (y.1 : ℝ) * ((n : ℝ) - (y.1 : ℝ)) / ((n : ℝ) ^ 2 * ((n : ℝ) - 1))
lemma binomialVarMeanEst_def (n : ℕ) :
    binomialVarMeanEst n = fun y : Fin (n + 1) ↦
      (y.1 : ℝ) * ((n : ℝ) - (y.1 : ℝ)) / ((n : ℝ) ^ 2 * ((n : ℝ) - 1)) := rfl
@[simp, grind =] theorem binomialVarMeanEst_apply (n : ℕ) (y : Fin (n + 1)) :
    binomialVarMeanEst n y =
      (y.1 : ℝ) * ((n : ℝ) - (y.1 : ℝ)) / ((n : ℝ) ^ 2 * ((n : ℝ) - 1)) := rfl

/-- Unbiasedness of `binomialVarMeanEst n` for $\theta(1 - \theta)/n$ when $n \ge 2$. -/
theorem binomialVarMeanEst_unbiased {n : ℕ} (hn : 2 ≤ n)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    ∫ y, binomialVarMeanEst n y ∂(binomialMeasure n θ) = θ * (1 - θ) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn; linarith
  obtain ⟨hmean, -, -⟩ := binomialMeasure_mean_variance_fisherInfo (by omega : 1 ≤ n) hθ
  have hsq := binomialThetaSqEst_unbiased hn hθ
  rw [show binomialVarMeanEst n = fun y : Fin (n + 1) ↦ ((1 : ℝ) / (n : ℝ)) *
        (((1 : ℝ) / (n : ℝ)) * (y.1 : ℝ) - binomialThetaSqEst n y) by
      ext y; simp only [binomialVarMeanEst_apply, binomialThetaSqEst_apply]
      field_simp [hn_pos.ne', hnm1_pos.ne']; ring,
    integral_const_mul, integral_sub (Integrable.of_finite.const_mul _) Integrable.of_finite,
    integral_const_mul, hmean, hsq]
  field_simp [hn_pos.ne']

/-- For $n \ge 2$, $T(n - T)/(n^2(n - 1))$ is the UMVUE of
$\mathrm{Var}_\theta(\bar{X}) = \theta(1 - \theta)/n$ on $(0, 1)$. -/
theorem binomialVarMeanEst_isUmvue {n : ℕ} (hn : 2 ≤ n) :
    IsUmvue (binomialMeasure n) (Set.Ioo (0 : ℝ) 1)
      (fun θ ↦ θ * (1 - θ) / (n : ℝ)) (binomialVarMeanEst n) := by
  have h := binomial_isUmvue_expectation n (binomialVarMeanEst n)
  have hu : ∀ θ ∈ Set.Ioo (0 : ℝ) 1,
      ∫ y, binomialVarMeanEst n y ∂(binomialMeasure n θ) = θ * (1 - θ) / (n : ℝ) :=
    fun θ hθ ↦ binomialVarMeanEst_unbiased hn hθ
  exact ⟨⟨h.1.1, hu⟩, fun θ hθ ↦ ⟨⟨h.1.1, hu⟩, fun f hf hfu ↦
    (h.2 θ hθ).2 f hf fun δ hδ ↦ ⟨(hfu δ hδ).1, (hfu δ hδ).2.trans (hu δ hδ).symm⟩⟩⟩

/-- Under `binomialMeasure n` on $\Theta = (0, 1)$, the class $U_g$ of unbiased Bahadur estimators
is nonempty if and only if $g$ agrees on $(0, 1)$ with a polynomial of degree at most $n$. -/
theorem binomial_unbiased_iff_exists_poly_degree_le (n : ℕ) (g : ℝ → ℝ) :
    (unbiasedEstimates (binomialMeasure n) (Set.Ioo (0 : ℝ) 1) g).Nonempty ↔
      ∃ p : Polynomial ℝ, p.natDegree ≤ n ∧ ∀ θ ∈ Set.Ioo (0 : ℝ) 1, g θ = p.eval θ := by
  constructor
  · rintro ⟨t, ht_unb⟩
    let p : Polynomial ℝ := ∑ y : Fin (n + 1), Polynomial.C (t y) * bernsteinPolynomial ℝ n y.1
    refine ⟨p, ?_, fun θ hθ ↦ ?_⟩
    · refine (Polynomial.natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le n, fun y _ ↦ Polynomial.natDegree_mul_le.trans ?_⟩
      rw [Polynomial.natDegree_C, zero_add]
      have hy_le : y.1 ≤ n := Nat.lt_succ_iff.mp y.2
      have hsub : ((1 : Polynomial ℝ) - Polynomial.X).natDegree ≤ 1 :=
        (Polynomial.natDegree_sub_le _ _).trans (by simp)
      have h1 : (Polynomial.C (n.choose y.1 : ℝ) * Polynomial.X ^ y.1).natDegree ≤ y.1 :=
        Polynomial.natDegree_mul_le.trans (by rw [Polynomial.natDegree_C]; simp)
      have h2 : (((1 : Polynomial ℝ) - Polynomial.X) ^ (n - y.1)).natDegree ≤ n - y.1 :=
        Polynomial.natDegree_pow_le.trans (by nlinarith)
      exact (Polynomial.natDegree_mul_le (p := Polynomial.C (n.choose y.1 : ℝ) * Polynomial.X ^ y.1)
        (q := ((1 : Polynomial ℝ) - Polynomial.X) ^ (n - y.1))).trans (by omega)
    · rw [← ht_unb.2 θ hθ, integral_binomialMeasure n hθ]
      dsimp [p]; rw [← Polynomial.coe_evalRingHom, map_sum, Polynomial.coe_evalRingHom]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      simp only [Polynomial.eval_mul, Polynomial.eval_C, bernsteinPolynomial,
        Polynomial.eval_natCast, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub,
        Polynomial.eval_one]; ring
  · rintro ⟨p, hp_deg, hg_eq⟩
    let c : ℕ → Fin (n + 1) → ℝ := fun m y ↦
      if m ≤ y.1 then ((n - m).choose (y.1 - m) : ℝ) / (n.choose y.1 : ℝ) else 0
    have hmonom : ∀ m ≤ n, ∀ θ ∈ Set.Ioo (0 : ℝ) 1,
        ∫ y, c m y ∂(binomialMeasure n θ) = θ ^ m := by
      intro m hm θ hθ; dsimp only [c]
      rw [integral_binomialMeasure n hθ, Fin.sum_univ_eq_sum_range fun i ↦
        (n.choose i : ℝ) * θ ^ i * (1 - θ) ^ (n - i) *
          if m ≤ i then ((n - m).choose (i - m) : ℝ) / (n.choose i : ℝ) else 0]
      have hterm : ∀ y ∈ Finset.range (n + 1),
          (n.choose y : ℝ) * θ ^ y * (1 - θ) ^ (n - y) *
            (if m ≤ y then ((n - m).choose (y - m) : ℝ) / (n.choose y : ℝ) else 0) =
            if m ≤ y then θ ^ m * (((n - m).choose (y - m) : ℝ) *
              θ ^ (y - m) * (1 - θ) ^ ((n - m) - (y - m))) else 0 := fun y hy ↦ by
        have hy_le : y ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hy)
        split_ifs with hmy
        · have hch_ne : (n.choose y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hy_le).ne'
          rw [show n - y = (n - m) - (y - m) by omega,
            show θ ^ y = θ ^ m * θ ^ (y - m) by rw [← pow_add, Nat.add_sub_of_le hmy],
            show (n.choose y : ℝ) * (θ ^ m * θ ^ (y - m)) * (1 - θ) ^ ((n - m) - (y - m)) *
                (((n - m).choose (y - m) : ℝ) / (n.choose y : ℝ)) =
              ((n.choose y : ℝ) / (n.choose y : ℝ)) * (θ ^ m *
                (((n - m).choose (y - m) : ℝ) * θ ^ (y - m) *
                  (1 - θ) ^ ((n - m) - (y - m)))) by ring,
            div_self hch_ne, one_mul]
        · ring
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
      have hsum_shift : (∑ y ∈ (Finset.range (n + 1)).filter (m ≤ ·),
          θ ^ m * (((n - m).choose (y - m) : ℝ) *
            θ ^ (y - m) * (1 - θ) ^ ((n - m) - (y - m)))) =
          ∑ j ∈ Finset.range (n - m + 1),
            θ ^ m * (((n - m).choose j : ℝ) * θ ^ j * (1 - θ) ^ ((n - m) - j)) := by
        refine Finset.sum_bij (fun y _ ↦ y - m)
          (fun y hy ↦ Finset.mem_range.mpr (by
            simp only [Finset.mem_filter, Finset.mem_range] at hy; omega))
          (fun y₁ hy₁ y₂ hy₂ h ↦ by
            simp only [Finset.mem_filter, Finset.mem_range] at hy₁ hy₂; omega)
          (fun j hj ↦ ⟨j + m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
            simp only [Finset.mem_range] at hj; omega), by omega⟩, by omega⟩)
          (fun _ _ ↦ rfl)
      rw [hsum_shift, ← Finset.mul_sum,
        show (∑ j ∈ Finset.range (n - m + 1),
            ((n - m).choose j : ℝ) * θ ^ j * (1 - θ) ^ ((n - m) - j)) = (θ + (1 - θ)) ^ (n - m) by
          rw [add_pow]; refine Finset.sum_congr rfl fun j _ ↦ by ring,
        add_sub_cancel, one_pow, mul_one]
    refine ⟨fun y ↦ ∑ m ∈ Finset.range (n + 1), p.coeff m * c m y,
      ⟨⟨measurable_of_countable _, fun _ _ ↦ MemLp.of_discrete⟩, fun θ hθ ↦ ?_⟩⟩
    rw [integral_binomialMeasure n hθ]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    have hsum_m : ∀ m ∈ Finset.range (n + 1),
        (∑ y : Fin (n + 1), (n.choose y.1 : ℝ) * θ ^ y.1 * (1 - θ) ^ (n - y.1) *
          (p.coeff m * c m y)) = p.coeff m * θ ^ m := fun m hm ↦ by
      simp_rw [show ∀ y : Fin (n + 1), (n.choose y.1 : ℝ) * θ ^ y.1 * (1 - θ) ^ (n - y.1) *
          (p.coeff m * c m y) = p.coeff m * ((n.choose y.1 : ℝ) * θ ^ y.1 *
            (1 - θ) ^ (n - y.1) * c m y) from fun _ ↦ by ring,
        ← Finset.mul_sum, ← integral_binomialMeasure n hθ,
        hmonom m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) θ hθ]
    rw [Finset.sum_congr rfl hsum_m, ← Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hp_deg),
      hg_eq θ hθ]

/-- Under binomial sampling on $\Theta = (0, 1)$, the odds ratio
$g(\theta) = \theta / (1 - \theta)$ admits no unbiased Bahadur estimator ($U_g = \emptyset$). -/
theorem no_unbiased_oddsRatio_binomial (n : ℕ) :
    unbiasedEstimates (binomialMeasure n) (Set.Ioo (0 : ℝ) 1) (fun θ ↦ θ / (1 - θ)) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]; intro t ht
  obtain ⟨p, -, hp_eq⟩ := (binomial_unbiased_iff_exists_poly_degree_le n _).mp ⟨t, ht⟩
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn p.continuous.continuousOn
  let B : ℝ := max M 1
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  let θ : ℝ := (B + 1) / (B + 2)
  have hθ_mem : θ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
  have hodds : θ / (1 - θ) = B + 1 := by
    rw [show 1 - θ = 1 / (B + 2) by dsimp [θ]; field_simp [(by linarith : B + 2 ≠ 0)]; ring]
    dsimp [θ]; rw [div_div_div_cancel_right₀ (by linarith : B + 2 ≠ 0), div_one]
  have hbound : |p.eval θ| ≤ M := by
    simpa [Real.norm_eq_abs] using hM θ ⟨hθ_mem.1.le, hθ_mem.2.le⟩
  rw [← hp_eq θ hθ_mem, hodds, abs_of_pos (by linarith)] at hbound
  linarith [le_max_left M 1]

/-- Maximum-likelihood plug-in odds estimator $\hat{t}(y) = (y/n) / (1 - y/n) \in [0, \infty]$. -/
@[expose] noncomputable def pluginOddsRatio (n : ℕ) (y : Fin (n + 1)) : ℝ≥0∞ :=
  ENNReal.ofReal ((y.1 : ℝ) / (n : ℝ)) / ENNReal.ofReal (1 - (y.1 : ℝ) / (n : ℝ))
lemma pluginOddsRatio_def (n : ℕ) :
    pluginOddsRatio n = fun y : Fin (n + 1) ↦
      ENNReal.ofReal ((y.1 : ℝ) / (n : ℝ)) / ENNReal.ofReal (1 - (y.1 : ℝ) / (n : ℝ)) := rfl
@[simp, grind =] theorem pluginOddsRatio_apply (n : ℕ) (y : Fin (n + 1)) :
    pluginOddsRatio n y =
      ENNReal.ofReal ((y.1 : ℝ) / (n : ℝ)) / ENNReal.ofReal (1 - (y.1 : ℝ) / (n : ℝ)) := rfl

/-- At the boundary sample $T = n$ (`Fin.last n`), the plug-in odds estimator equals $+\infty$. -/
theorem pluginOddsRatio_last_eq_top {n : ℕ} (hn : 1 ≤ n) :
    pluginOddsRatio n (Fin.last n) = ⊤ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [pluginOddsRatio_apply, Fin.val_last, div_self hn_pos.ne', sub_self, ENNReal.ofReal_one,
    ENNReal.ofReal_zero, ENNReal.div_zero one_ne_zero]

/-- For every $\theta \in (0, 1)$, the plug-in odds estimator has
$\mathbb{E}_\theta[\hat{t}] = +\infty$ ($n \ge 1$). -/
theorem plugin_oddsRatio_integral_top {n : ℕ} (hn : 1 ≤ n)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    ∫⁻ y, pluginOddsRatio n y ∂(binomialMeasure n θ) = ⊤ := by
  have hmeas_sing : binomialMeasure n θ {Fin.last n} ≠ 0 := by
    rw [binomialMeasure_singleton n hθ (Fin.last n), Fin.val_last, Nat.choose_self, Nat.cast_one,
      one_mul, Nat.sub_self, pow_zero, mul_one]
    exact (ENNReal.ofReal_pos.mpr (pow_pos hθ.1 n)).ne'
  refine top_le_iff.mp ?_
  calc (⊤ : ℝ≥0∞)
      = pluginOddsRatio n (Fin.last n) * binomialMeasure n θ {Fin.last n} := by
        rw [pluginOddsRatio_last_eq_top hn, ENNReal.top_mul hmeas_sing]
    _ = ∫⁻ y in {Fin.last n}, pluginOddsRatio n y ∂(binomialMeasure n θ) := by
        rw [Measure.restrict_singleton, lintegral_smul_measure, lintegral_dirac, smul_eq_mul,
          mul_comm]
    _ ≤ ∫⁻ y, pluginOddsRatio n y ∂(binomialMeasure n θ) := setLIntegral_le_lintegral _ _
/-- Odds-to-probability reparametrization $\theta(\xi) = \xi / (1 + \xi)$ on $(0, \infty)$. -/
@[expose] noncomputable def oddsToProb (ξ : ℝ) : ℝ := ξ / (1 + ξ)
lemma oddsToProb_def : oddsToProb = fun ξ : ℝ ↦ ξ / (1 + ξ) := rfl
@[simp, grind =] theorem oddsToProb_apply (ξ : ℝ) : oddsToProb ξ = ξ / (1 + ξ) := rfl
/-- Probability-to-odds reparametrization $\xi(\theta) = \theta / (1 - \theta)$ on $(0, 1)$. -/
@[expose] noncomputable def probToOdds (θ : ℝ) : ℝ := θ / (1 - θ)
lemma probToOdds_def : probToOdds = fun θ : ℝ ↦ θ / (1 - θ) := rfl
@[simp, grind =] theorem probToOdds_apply (θ : ℝ) : probToOdds θ = θ / (1 - θ) := rfl
/-- `oddsToProb` maps $(0, \infty)$ into $(0, 1)$ and has `probToOdds` as left inverse there. -/
theorem oddsToProb_mapsTo : Set.MapsTo oddsToProb (Set.Ioi (0 : ℝ)) (Set.Ioo (0 : ℝ) 1) := by
  intro ξ (hξ : 0 < ξ)
  rw [Set.mem_Ioo, oddsToProb_apply]
  exact ⟨div_pos hξ (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
/-- `probToOdds` is a left inverse of `oddsToProb` on $(0, \infty)$. -/
theorem probToOdds_oddsToProb {ξ : ℝ} (hξ : 0 < ξ) : probToOdds (oddsToProb ξ) = ξ := by
  rw [probToOdds_apply, oddsToProb_apply,
    show 1 - ξ / (1 + ξ) = 1 / (1 + ξ) by field_simp [(by linarith : 1 + ξ ≠ 0)]; ring,
    div_div_div_cancel_right₀ (by linarith : 1 + ξ ≠ 0), div_one]
/-- `oddsToProb` is $C^1$ on $(0, \infty)$. -/
theorem contDiffOn_oddsToProb : ContDiffOn ℝ 1 oddsToProb (Set.Ioi (0 : ℝ)) :=
  contDiffOn_id.div (contDiffOn_const.add contDiffOn_id) fun _ (hξ : 0 < _) ↦ by linarith
/-- In the odds parametrization $\xi = \theta / (1 - \theta)$, the standardized score at $T = 0$
equals $\bar{\tau}_{T=0}(\xi) = -\sqrt{n\xi}$. -/
theorem binomial_odds_standardizedScore_zero_eq {n : ℕ} (hn : 1 ≤ n)
    {ξ : ℝ} (hξ : ξ ∈ Set.Ioi (0 : ℝ)) :
    standardizedGenEstimator (binomialMeasure n ∘ oddsToProb)
        (fun y η ↦ bernoulliPlanScore (fun _ ↦ n) (fun y : Fin (n + 1) ↦ y.1) (oddsToProb η) y)
        ⟨0, Nat.succ_pos n⟩ ξ = -√((n : ℝ) * ξ) := by
  rw [standardizedGenEstimator_reparam (binomialMeasure n)
      (fun y u ↦ bernoulliPlanScore (fun _ ↦ n) (fun y : Fin (n + 1) ↦ y.1) u y)
      oddsToProb ⟨0, Nat.succ_pos n⟩ ξ,
    binomial_standardizedScore_zero_eq hn (oddsToProb_mapsTo hξ), mul_div_assoc,
    ← probToOdds_apply, probToOdds_oddsToProb hξ]

/-- Level set for boundary odds score inference: $\{\xi > 0 : |\bar{\tau}_{T=0}(\xi)| \le z\} =
(0, z^2 / n]$ for every $z > 0$. -/
theorem binomial_odds_standardizedScore_zero_levelSet {n : ℕ} (hn : 1 ≤ n)
    {z : ℝ} (hz : 0 < z) :
    {ξ ∈ Set.Ioi (0 : ℝ) |
        |standardizedGenEstimator (binomialMeasure n ∘ oddsToProb)
          (fun y η ↦ bernoulliPlanScore (fun _ ↦ n) (fun y : Fin (n + 1) ↦ y.1) (oddsToProb η) y)
          ⟨0, Nat.succ_pos n⟩ ξ| ≤ z} =
      Set.Ioc 0 (z ^ 2 / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  ext ξ; simp only [Set.mem_ofPred_eq, Set.mem_Ioi, Set.mem_Ioc]
  refine ⟨fun ⟨hξ0, hle⟩ ↦ ?_, fun ⟨hξ0, hle⟩ ↦ ?_⟩
  · rw [binomial_odds_standardizedScore_zero_eq hn hξ0, abs_neg,
      abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_left hz.le] at hle
    exact ⟨hξ0, (le_div_iff₀ hn_pos).mpr (by linarith)⟩
  · refine ⟨hξ0, ?_⟩
    rw [binomial_odds_standardizedScore_zero_eq hn hξ0, abs_neg,
      abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_left hz.le]
    have := (le_div_iff₀ hn_pos).mp hle; linarith
end BinomialUmvueAndOdds
end Papers.arxiv_2607_24890
