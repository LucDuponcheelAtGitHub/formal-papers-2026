module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdellah Aznag, Robin Bowers, Rachel
   Cummings, Jason Hartline, Matthew vonAllmen, Bo Waggoner, "Sample Complexity of Peer
   Prediction", arXiv:2608.16838 (v1), https://arxiv.org/abs/2608.16838. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_16838.CollisionEstimators
public import Papers.arxiv_2608_16838.FastCollisionAndEntropy
public import Papers.arxiv_2608_16838.StopShortAndScaling

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scaling for Almost-Surely Finite Ex-Ante Estimators (`AEExAnteEstimator`)

Generalizes the `(α, k)`-scaled estimator (`Definition 43`, `arxiv-main.tex:845-847`) and its
variance identity (`Proposition 44`, `arxiv-main.tex:856-864`) from total `ℕ`-valued
`ExAnteEstimator`s to `ℕ∞`-valued almost-surely finite `AEExAnteEstimator`s, and applies the
scaling construction directly to `collisionEstimator` and `fastCollisionEstimator`.

## Main declarations

* `aeExAnteVariance`, `aeExAnteVariance_eq_sub_sq`: variance of an `AEExAnteEstimator`.
* `RandAEExAnteEstimator`, `randAEExAnteExpectedSamples`, `randAEExAnteExpectation`,
  `randAEExAnteVariance`, `IsRandAEExAnteBoundedUnbiased`, `RandAEExAnteEstimator.ofPMF`,
  `RandAEExAnteEstimator.mixBool`: randomized mixtures of `AEExAnteEstimator`s.
* `scaledAEEstimatorLiteral`, `scaledAEEstimatorLiteral_not_unbiased`: `AEExAnteEstimator`
  counterexample for the literal swapped probabilities in Definition 43 (`arxiv-main.tex:846`).
* `scaledAEEstimator`, `randAEExAnteExpectation_scaledAEEstimator`,
  `randAEExAnteExpectedSamples_scaledAEEstimator`,
  `isRandAEExAnteBoundedUnbiased_scaledAEEstimator`, `randAEExAnteVariance_scaledAEEstimator`:
  repaired `(α, k)`-scaled estimator and exact variance formula for general `AEExAnteEstimator`s.
* `randAEExAnteExpectation_scaledAEEstimator_toAE`,
  `randAEExAnteExpectedSamples_scaledAEEstimator_toAE`,
  `randAEExAnteVariance_scaledAEEstimator_toAE`: compatibility with `ExAnteEstimator.toAE` and
  `scaledEstimator`.
* `isRandAEExAnteBoundedUnbiased_scaledAEEstimator_collisionEstimator`,
  `randAEExAnteVariance_scaledAEEstimator_collisionEstimator`,
  `isRandAEExAnteBoundedUnbiased_scaledAEEstimator_fastCollisionEstimator`,
  `exists_scaled_fastCollisionEstimator_expectedSamples_lt`: direct scaling of
  `collisionEstimator` and `fastCollisionEstimator`, achieving expected sample complexity
  arbitrarily close to `1`.

## Source correspondence

* `arxiv-main.tex`: Section 4.4 (`Definition 43` at lines 845–847, `Proposition 44` at lines
  856–864), applied to the collision estimators of Section 4.3.
* `app-ex-ante-lemmas.tex`: Appendix E.3.
-/

noncomputable section

namespace Papers.arxiv_2608_16838

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

public section

/-! ### Variance and Randomized Mixtures of `AEExAnteEstimator`s -/

section RandAEExAnteFramework

variable {n m : ℕ}

/-- Variance of the payoff of an `AEExAnteEstimator` under `F`. -/
def aeExAnteVariance (E : AEExAnteEstimator n m) (F : PMF (Fin n × Fin m)) : ℝ :=
  ∫ ω, (E.eval ω - aeExAnteExpectation E F) ^ 2 ∂iidStreamMeasure F

lemma aeExAnteVariance_def (E : AEExAnteEstimator n m) (F : PMF (Fin n × Fin m)) :
    aeExAnteVariance E F =
      ∫ ω, (E.eval ω - aeExAnteExpectation E F) ^ 2 ∂iidStreamMeasure F :=
  by rfl

lemma aeExAnteVariance_nonneg (E : AEExAnteEstimator n m) (F : PMF (Fin n × Fin m)) :
    0 ≤ aeExAnteVariance E F := by
  rw [aeExAnteVariance_def E F]
  exact integral_nonneg fun _ ↦ sq_nonneg _

/-- Standard `Var(X) = E[X²] - (E[X])²` identity for square-integrable `AEExAnteEstimator`s. -/
theorem aeExAnteVariance_eq_sub_sq (E : AEExAnteEstimator n m) (F : PMF (Fin n × Fin m))
    (h1 : Integrable E.eval (iidStreamMeasure F))
    (h2 : Integrable (fun ω ↦ (E.eval ω) ^ 2) (iidStreamMeasure F)) :
    aeExAnteVariance E F =
      (∫ ω, (E.eval ω) ^ 2 ∂iidStreamMeasure F) - (aeExAnteExpectation E F) ^ 2 := by
  set μ : ℝ := aeExAnteExpectation E F
  have hsub :
      (fun ω ↦ (E.eval ω - μ) ^ 2) =
        fun ω ↦ ((E.eval ω) ^ 2 - 2 * μ * E.eval ω) + μ ^ 2 := by
    ext ω; ring
  have h2m : Integrable (fun ω ↦ 2 * μ * E.eval ω) (iidStreamMeasure F) := h1.const_mul (2 * μ)
  have h12 : Integrable (fun ω ↦ (E.eval ω) ^ 2 - 2 * μ * E.eval ω) (iidStreamMeasure F) :=
    h2.sub h2m
  have hc : Integrable (fun _ : ℕ → Fin n × Fin m ↦ μ ^ 2) (iidStreamMeasure F) :=
    integrable_const _
  rw [aeExAnteVariance_def, hsub, integral_add h12 hc, integral_sub h2 h2m,
    integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul,
    ← aeExAnteExpectation_def E F]
  change (∫ ω, (E.eval ω) ^ 2 ∂iidStreamMeasure F) - 2 * μ * μ + μ ^ 2 =
    (∫ ω, (E.eval ω) ^ 2 ∂iidStreamMeasure F) - μ ^ 2
  ring

@[simp]
lemma aeExAnteVariance_toAE (E : ExAnteEstimator n m) (F : PMF (Fin n × Fin m)) :
    aeExAnteVariance E.toAE F = exAnteVariance E F := by
  simp [aeExAnteVariance_def E.toAE F, exAnteVariance_def E F]

/-- A randomized `AEExAnteEstimator` chooses an `AEExAnteEstimator` according to an independent
randomization measure `coin` on `Ω`. -/
structure RandAEExAnteEstimator (n m : ℕ) (Ω : Type*) [MeasurableSpace Ω] where
  /-- Probability distribution over external randomness. -/
  coin : Measure Ω
  /-- The external randomness measure is a probability measure. -/
  [isProb : IsProbabilityMeasure coin]
  /-- Family of `ℕ∞`-valued causal estimators indexed by the external coin outcome. -/
  estimator : Ω → AEExAnteEstimator n m
  /-- Joint measurability of the stopping time. -/
  measurable_stop :
    Measurable (fun p : Ω × (ℕ → Fin n × Fin m) ↦ (estimator p.1).stoppingTime p.2)
  /-- Joint measurability of the payoff evaluation. -/
  measurable_eval :
    Measurable (fun p : Ω × (ℕ → Fin n × Fin m) ↦ (estimator p.1).eval p.2)

scoped instance instIsProbabilityMeasureAECoin {Ω : Type*} [MeasurableSpace Ω]
    (R : RandAEExAnteEstimator n m Ω) : IsProbabilityMeasure R.coin :=
  R.isProb

/-- Expected number of samples of a randomized `AEExAnteEstimator` under `F`. -/
def randAEExAnteExpectedSamples {Ω : Type*} [MeasurableSpace Ω]
    (R : RandAEExAnteEstimator n m Ω) (F : PMF (Fin n × Fin m)) : ℝ :=
  ∫ p, (ENat.toENNReal ((R.estimator p.1).stoppingTime p.2)).toReal
    ∂(R.coin.prod (iidStreamMeasure F))

lemma randAEExAnteExpectedSamples_def {Ω : Type*} [MeasurableSpace Ω]
    (R : RandAEExAnteEstimator n m Ω) (F : PMF (Fin n × Fin m)) :
    randAEExAnteExpectedSamples R F =
      ∫ p, (ENat.toENNReal ((R.estimator p.1).stoppingTime p.2)).toReal
        ∂(R.coin.prod (iidStreamMeasure F)) :=
  by rfl

/-- Expected payoff of a randomized `AEExAnteEstimator` under `F`. -/
def randAEExAnteExpectation {Ω : Type*} [MeasurableSpace Ω]
    (R : RandAEExAnteEstimator n m Ω) (F : PMF (Fin n × Fin m)) : ℝ :=
  ∫ p, (R.estimator p.1).eval p.2 ∂(R.coin.prod (iidStreamMeasure F))

lemma randAEExAnteExpectation_def {Ω : Type*} [MeasurableSpace Ω]
    (R : RandAEExAnteEstimator n m Ω) (F : PMF (Fin n × Fin m)) :
    randAEExAnteExpectation R F =
      ∫ p, (R.estimator p.1).eval p.2 ∂(R.coin.prod (iidStreamMeasure F)) :=
  by rfl

/-- Variance of the payoff of a randomized `AEExAnteEstimator` under `F`. -/
def randAEExAnteVariance {Ω : Type*} [MeasurableSpace Ω]
    (R : RandAEExAnteEstimator n m Ω) (F : PMF (Fin n × Fin m)) : ℝ :=
  ∫ p, ((R.estimator p.1).eval p.2 - randAEExAnteExpectation R F) ^ 2
    ∂(R.coin.prod (iidStreamMeasure F))

lemma randAEExAnteVariance_def {Ω : Type*} [MeasurableSpace Ω]
    (R : RandAEExAnteEstimator n m Ω) (F : PMF (Fin n × Fin m)) :
    randAEExAnteVariance R F =
      ∫ p, ((R.estimator p.1).eval p.2 - randAEExAnteExpectation R F) ^ 2
        ∂(R.coin.prod (iidStreamMeasure F)) :=
  by rfl

lemma randAEExAnteVariance_nonneg {Ω : Type*} [MeasurableSpace Ω]
    (R : RandAEExAnteEstimator n m Ω) (F : PMF (Fin n × Fin m)) :
    0 ≤ randAEExAnteVariance R F := by
  rw [randAEExAnteVariance_def R F]
  exact integral_nonneg fun _ ↦ sq_nonneg _

/-- Predicate for a randomized almost-surely finite ex-ante `k`-sample unbiased estimator of `G`.
-/
def IsRandAEExAnteBoundedUnbiased {Ω : Type*} [MeasurableSpace Ω]
    (R : RandAEExAnteEstimator n m Ω) (k : ℝ) (G : PMF (Fin n × Fin m) → ℝ) : Prop :=
  ∀ F : PMF (Fin n × Fin m),
    (∀ᵐ p ∂(R.coin.prod (iidStreamMeasure F)), (R.estimator p.1).stoppingTime p.2 ≠ ⊤) ∧
    Integrable (fun p ↦ (R.estimator p.1).eval p.2) (R.coin.prod (iidStreamMeasure F)) ∧
    Integrable (fun p ↦ (ENat.toENNReal ((R.estimator p.1).stoppingTime p.2)).toReal)
      (R.coin.prod (iidStreamMeasure F)) ∧
    randAEExAnteExpectation R F = G F ∧
    randAEExAnteExpectedSamples R F ≤ k

lemma isRandAEExAnteBoundedUnbiased_iff {Ω : Type*} [MeasurableSpace Ω]
    (R : RandAEExAnteEstimator n m Ω) (k : ℝ) (G : PMF (Fin n × Fin m) → ℝ) :
    IsRandAEExAnteBoundedUnbiased R k G ↔
      ∀ F : PMF (Fin n × Fin m),
        (∀ᵐ p ∂(R.coin.prod (iidStreamMeasure F)), (R.estimator p.1).stoppingTime p.2 ≠ ⊤) ∧
        Integrable (fun p ↦ (R.estimator p.1).eval p.2) (R.coin.prod (iidStreamMeasure F)) ∧
        Integrable (fun p ↦ (ENat.toENNReal ((R.estimator p.1).stoppingTime p.2)).toReal)
          (R.coin.prod (iidStreamMeasure F)) ∧
        randAEExAnteExpectation R F = G F ∧
        randAEExAnteExpectedSamples R F ≤ k :=
  by rfl

/-- Conditional Fubini formula for expected sample count of a randomized `AEExAnteEstimator`. -/
theorem randAEExAnteExpectedSamples_eq_integral {Ω : Type*} [MeasurableSpace Ω]
    (R : RandAEExAnteEstimator n m Ω) (F : PMF (Fin n × Fin m))
    (hint : Integrable (fun p ↦ (ENat.toENNReal ((R.estimator p.1).stoppingTime p.2)).toReal)
      (R.coin.prod (iidStreamMeasure F))) :
    randAEExAnteExpectedSamples R F =
      ∫ a, aeExAnteExpectedSamples (R.estimator a) F ∂R.coin := by
  rw [randAEExAnteExpectedSamples_def R F, integral_prod _ hint]
  simp only [aeExAnteExpectedSamples_def]

/-- Conditional Fubini formula for expected payoff of a randomized `AEExAnteEstimator`. -/
theorem randAEExAnteExpectation_eq_integral {Ω : Type*} [MeasurableSpace Ω]
    (R : RandAEExAnteEstimator n m Ω) (F : PMF (Fin n × Fin m))
    (hint : Integrable (fun p ↦ (R.estimator p.1).eval p.2)
      (R.coin.prod (iidStreamMeasure F))) :
    randAEExAnteExpectation R F =
      ∫ a, aeExAnteExpectation (R.estimator a) F ∂R.coin := by
  rw [randAEExAnteExpectation_def R F, integral_prod _ hint]
  simp only [aeExAnteExpectation_def]

/-- Conditional Fubini formula for variance of a randomized `AEExAnteEstimator`. -/
theorem randAEExAnteVariance_eq_integral {Ω : Type*} [MeasurableSpace Ω]
    (R : RandAEExAnteEstimator n m Ω) (F : PMF (Fin n × Fin m))
    (hint : Integrable (fun p ↦
      ((R.estimator p.1).eval p.2 - randAEExAnteExpectation R F) ^ 2)
      (R.coin.prod (iidStreamMeasure F))) :
    randAEExAnteVariance R F =
      ∫ a, (∫ ω, ((R.estimator a).eval ω - randAEExAnteExpectation R F) ^ 2
        ∂iidStreamMeasure F) ∂R.coin := by
  rw [randAEExAnteVariance_def R F, integral_prod _ hint]

/-- Finite discrete randomized mixture of `AEExAnteEstimator`s over a `PMF Ω`. -/
def RandAEExAnteEstimator.ofPMF {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] (coin : PMF Ω) (estimator : Ω → AEExAnteEstimator n m) :
    RandAEExAnteEstimator n m Ω where
  coin := coin.toMeasure
  estimator := estimator
  measurable_stop := by
    intro s hs
    have hpre :
        (fun p : Ω × (ℕ → Fin n × Fin m) ↦ (estimator p.1).stoppingTime p.2) ⁻¹' s =
          ⋃ a : Ω, ({a} : Set Ω) ×ˢ ((estimator a).stoppingTime ⁻¹' s) := by
      ext ⟨a, ω⟩; simp
    rw [hpre]
    exact MeasurableSet.iUnion fun a ↦
      MeasurableSet.of_discrete.prod ((estimator a).measurable_stoppingTime hs)
  measurable_eval := by
    intro s hs
    have hpre :
        (fun p : Ω × (ℕ → Fin n × Fin m) ↦ (estimator p.1).eval p.2) ⁻¹' s =
          ⋃ a : Ω, ({a} : Set Ω) ×ˢ ((estimator a).eval ⁻¹' s) := by
      ext ⟨a, ω⟩; simp
    rw [hpre]
    exact MeasurableSet.iUnion fun a ↦
      MeasurableSet.of_discrete.prod ((estimator a).measurable_eval hs)

lemma RandAEExAnteEstimator.ofPMF_def {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] (coin : PMF Ω) (estimator : Ω → AEExAnteEstimator n m) :
    (RandAEExAnteEstimator.ofPMF coin estimator).coin = coin.toMeasure ∧
      (RandAEExAnteEstimator.ofPMF coin estimator).estimator = estimator :=
  by exact ⟨rfl, rfl⟩

private lemma ae_integrable_prod_pmf_of_forall {Ω α : Type*} [Finite Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] [MeasurableSpace α] (coin : PMF Ω) (μ : Measure α)
    [IsFiniteMeasure μ] {f : Ω × α → ℝ}
    (hm : Measurable f) (hf : ∀ a : Ω, Integrable (fun x ↦ f (a, x)) μ) :
    Integrable f (coin.toMeasure.prod μ) :=
  (integrable_prod_iff hm.aestronglyMeasurable).mpr
    ⟨Filter.Eventually.of_forall hf, Integrable.of_finite⟩

private lemma ae_integral_pmf_fintype {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] (coin : PMF Ω) (g : Ω → ℝ) :
    ∫ a, g a ∂coin.toMeasure = ∑ a : Ω, (coin a).toReal * g a := by
  rw [MeasureTheory.integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [smul_eq_mul, Measure.real_def,
    PMF.toMeasure_apply_singleton coin a MeasurableSet.of_discrete]

private lemma ae_finite_prod_pmf_of_forall {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] (coin : PMF Ω) (μ : Measure α) [SFinite μ]
    {p : Ω × α → Prop} (hm : MeasurableSet {q : Ω × α | p q})
    (hf : ∀ a : Ω, ∀ᵐ x ∂μ, p (a, x)) :
    ∀ᵐ q ∂(coin.toMeasure.prod μ), p q := by
  rw [Measure.ae_prod_iff_ae_ae hm]
  exact Filter.Eventually.of_forall hf

theorem ae_integrable_stop_ofPMF {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] (coin : PMF Ω) (estimator : Ω → AEExAnteEstimator n m)
    (F : PMF (Fin n × Fin m))
    (h : ∀ a : Ω, Integrable (fun ω ↦ (ENat.toENNReal ((estimator a).stoppingTime ω)).toReal)
      (iidStreamMeasure F)) :
    Integrable
      (fun p ↦ (ENat.toENNReal (((RandAEExAnteEstimator.ofPMF coin estimator).estimator
        p.1).stoppingTime p.2)).toReal)
      ((RandAEExAnteEstimator.ofPMF coin estimator).coin.prod (iidStreamMeasure F)) :=
  ae_integrable_prod_pmf_of_forall coin (iidStreamMeasure F)
    ((Measurable.of_discrete (f := fun x : ℕ∞ ↦ (ENat.toENNReal x).toReal)).comp
      (RandAEExAnteEstimator.ofPMF coin estimator).measurable_stop) h

theorem ae_integrable_eval_ofPMF {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] (coin : PMF Ω) (estimator : Ω → AEExAnteEstimator n m)
    (F : PMF (Fin n × Fin m))
    (h : ∀ a : Ω, Integrable (estimator a).eval (iidStreamMeasure F)) :
    Integrable (fun p ↦ ((RandAEExAnteEstimator.ofPMF coin estimator).estimator p.1).eval p.2)
      ((RandAEExAnteEstimator.ofPMF coin estimator).coin.prod (iidStreamMeasure F)) :=
  ae_integrable_prod_pmf_of_forall coin (iidStreamMeasure F)
    (RandAEExAnteEstimator.ofPMF coin estimator).measurable_eval h

theorem randAEExAnteExpectedSamples_ofPMF {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] (coin : PMF Ω) (estimator : Ω → AEExAnteEstimator n m)
    (F : PMF (Fin n × Fin m))
    (h : ∀ a : Ω, Integrable (fun ω ↦ (ENat.toENNReal ((estimator a).stoppingTime ω)).toReal)
      (iidStreamMeasure F)) :
    randAEExAnteExpectedSamples (RandAEExAnteEstimator.ofPMF coin estimator) F =
      ∑ a : Ω, (coin a).toReal * aeExAnteExpectedSamples (estimator a) F := by
  rw [randAEExAnteExpectedSamples_eq_integral _ F (ae_integrable_stop_ofPMF coin estimator F h)]
  exact ae_integral_pmf_fintype coin fun a ↦ aeExAnteExpectedSamples (estimator a) F

theorem randAEExAnteExpectation_ofPMF {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] (coin : PMF Ω) (estimator : Ω → AEExAnteEstimator n m)
    (F : PMF (Fin n × Fin m))
    (h : ∀ a : Ω, Integrable (estimator a).eval (iidStreamMeasure F)) :
    randAEExAnteExpectation (RandAEExAnteEstimator.ofPMF coin estimator) F =
      ∑ a : Ω, (coin a).toReal * aeExAnteExpectation (estimator a) F := by
  rw [randAEExAnteExpectation_eq_integral _ F (ae_integrable_eval_ofPMF coin estimator F h)]
  exact ae_integral_pmf_fintype coin fun a ↦ aeExAnteExpectation (estimator a) F

theorem randAEExAnteVariance_ofPMF {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] (coin : PMF Ω) (estimator : Ω → AEExAnteEstimator n m)
    (F : PMF (Fin n × Fin m))
    (hsq : ∀ a : Ω, Integrable (fun ω ↦
      ((estimator a).eval ω -
        randAEExAnteExpectation (RandAEExAnteEstimator.ofPMF coin estimator) F) ^ 2)
      (iidStreamMeasure F)) :
    randAEExAnteVariance (RandAEExAnteEstimator.ofPMF coin estimator) F =
      ∑ a : Ω, (coin a).toReal *
        ∫ ω, ((estimator a).eval ω -
          randAEExAnteExpectation (RandAEExAnteEstimator.ofPMF coin estimator) F) ^ 2
          ∂iidStreamMeasure F := by
  set R := RandAEExAnteEstimator.ofPMF coin estimator
  have hm : Measurable (fun p : Ω × (ℕ → Fin n × Fin m) ↦
      ((R.estimator p.1).eval p.2 - randAEExAnteExpectation R F) ^ 2) :=
    (R.measurable_eval.sub measurable_const).pow_const 2
  have hint : Integrable (fun p ↦ ((R.estimator p.1).eval p.2 - randAEExAnteExpectation R F) ^ 2)
      (R.coin.prod (iidStreamMeasure F)) :=
    ae_integrable_prod_pmf_of_forall coin (iidStreamMeasure F) hm hsq
  rw [randAEExAnteVariance_eq_integral R F hint]
  exact ae_integral_pmf_fintype coin fun a ↦
    ∫ ω, ((estimator a).eval ω - randAEExAnteExpectation R F) ^ 2 ∂iidStreamMeasure F

private def aeBoolPMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b ↦ ENNReal.ofReal (if b then p else 1 - p)) (by
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true]
    rw [← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1)]
    simp)

private lemma aeBoolPMF_true_toReal (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (aeBoolPMF p hp0 hp1 true).toReal = p := by
  change (ENNReal.ofReal p).toReal = p
  exact ENNReal.toReal_ofReal hp0

private lemma aeBoolPMF_false_toReal (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (aeBoolPMF p hp0 hp1 false).toReal = 1 - p := by
  change (ENNReal.ofReal (1 - p)).toReal = 1 - p
  exact ENNReal.toReal_ofReal (sub_nonneg.mpr hp1)

/-- Two-branch mixture of `AEExAnteEstimator`s: runs `E₁` with probability `p` (`true`) and `E₂`
with probability `1 - p` (`false`). -/
def RandAEExAnteEstimator.mixBool (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (E₁ E₂ : AEExAnteEstimator n m) : RandAEExAnteEstimator n m Bool :=
  RandAEExAnteEstimator.ofPMF (aeBoolPMF p hp0 hp1) (fun b ↦ if b then E₁ else E₂)

lemma RandAEExAnteEstimator.mixBool_apply (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (E₁ E₂ : AEExAnteEstimator n m) (b : Bool) :
    (RandAEExAnteEstimator.mixBool p hp0 hp1 E₁ E₂).estimator b =
      if b then E₁ else E₂ :=
  by rfl

theorem ae_finite_mixBool (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (E₁ E₂ : AEExAnteEstimator n m) (F : PMF (Fin n × Fin m))
    (h₁ : ∀ᵐ ω ∂iidStreamMeasure F, E₁.stoppingTime ω ≠ ⊤)
    (h₂ : ∀ᵐ ω ∂iidStreamMeasure F, E₂.stoppingTime ω ≠ ⊤) :
    ∀ᵐ q ∂((RandAEExAnteEstimator.mixBool p hp0 hp1 E₁ E₂).coin.prod (iidStreamMeasure F)),
      ((RandAEExAnteEstimator.mixBool p hp0 hp1 E₁ E₂).estimator q.1).stoppingTime q.2 ≠ ⊤ := by
  set R := RandAEExAnteEstimator.mixBool p hp0 hp1 E₁ E₂
  have hm : MeasurableSet
      {q : Bool × (ℕ → Fin n × Fin m) | (R.estimator q.1).stoppingTime q.2 ≠ ⊤} :=
    (R.measurable_stop (MeasurableSet.singleton (⊤ : ℕ∞))).compl
  exact ae_finite_prod_pmf_of_forall (aeBoolPMF p hp0 hp1) (iidStreamMeasure F) hm
    fun b ↦ by cases b <;> simpa [R, RandAEExAnteEstimator.mixBool]

theorem integrable_stop_aeMixBool (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (E₁ E₂ : AEExAnteEstimator n m) (F : PMF (Fin n × Fin m))
    (h₁ : Integrable (fun ω ↦ (ENat.toENNReal (E₁.stoppingTime ω)).toReal) (iidStreamMeasure F))
    (h₂ : Integrable (fun ω ↦ (ENat.toENNReal (E₂.stoppingTime ω)).toReal) (iidStreamMeasure F)) :
    Integrable
      (fun q ↦ (ENat.toENNReal (((RandAEExAnteEstimator.mixBool p hp0 hp1 E₁ E₂).estimator
        q.1).stoppingTime q.2)).toReal)
      ((RandAEExAnteEstimator.mixBool p hp0 hp1 E₁ E₂).coin.prod (iidStreamMeasure F)) :=
  ae_integrable_stop_ofPMF _ _ F fun b ↦ by cases b <;> simpa

theorem integrable_eval_aeMixBool (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (E₁ E₂ : AEExAnteEstimator n m) (F : PMF (Fin n × Fin m))
    (h₁ : Integrable E₁.eval (iidStreamMeasure F))
    (h₂ : Integrable E₂.eval (iidStreamMeasure F)) :
    Integrable (fun q ↦ ((RandAEExAnteEstimator.mixBool p hp0 hp1 E₁ E₂).estimator q.1).eval q.2)
      ((RandAEExAnteEstimator.mixBool p hp0 hp1 E₁ E₂).coin.prod (iidStreamMeasure F)) :=
  ae_integrable_eval_ofPMF _ _ F fun b ↦ by cases b <;> simpa

theorem randAEExAnteExpectedSamples_mixBool (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (E₁ E₂ : AEExAnteEstimator n m) (F : PMF (Fin n × Fin m))
    (h₁ : Integrable (fun ω ↦ (ENat.toENNReal (E₁.stoppingTime ω)).toReal) (iidStreamMeasure F))
    (h₂ : Integrable (fun ω ↦ (ENat.toENNReal (E₂.stoppingTime ω)).toReal) (iidStreamMeasure F)) :
    randAEExAnteExpectedSamples (RandAEExAnteEstimator.mixBool p hp0 hp1 E₁ E₂) F =
      p * aeExAnteExpectedSamples E₁ F + (1 - p) * aeExAnteExpectedSamples E₂ F := by
  rw [RandAEExAnteEstimator.mixBool, randAEExAnteExpectedSamples_ofPMF]
  · rw [Fintype.sum_bool, aeBoolPMF_true_toReal, aeBoolPMF_false_toReal]
    simp
  · intro b; cases b <;> simpa

theorem randAEExAnteExpectation_mixBool (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (E₁ E₂ : AEExAnteEstimator n m) (F : PMF (Fin n × Fin m))
    (h₁ : Integrable E₁.eval (iidStreamMeasure F))
    (h₂ : Integrable E₂.eval (iidStreamMeasure F)) :
    randAEExAnteExpectation (RandAEExAnteEstimator.mixBool p hp0 hp1 E₁ E₂) F =
      p * aeExAnteExpectation E₁ F + (1 - p) * aeExAnteExpectation E₂ F := by
  rw [RandAEExAnteEstimator.mixBool, randAEExAnteExpectation_ofPMF]
  · rw [Fintype.sum_bool, aeBoolPMF_true_toReal, aeBoolPMF_false_toReal]
    simp
  · intro b; cases b <;> simpa

theorem randAEExAnteVariance_mixBool (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (E₁ E₂ : AEExAnteEstimator n m) (F : PMF (Fin n × Fin m))
    (h₁ : Integrable (fun ω ↦
      (E₁.eval ω - randAEExAnteExpectation (RandAEExAnteEstimator.mixBool p hp0 hp1 E₁ E₂) F)
        ^ 2) (iidStreamMeasure F))
    (h₂ : Integrable (fun ω ↦
      (E₂.eval ω - randAEExAnteExpectation (RandAEExAnteEstimator.mixBool p hp0 hp1 E₁ E₂) F)
        ^ 2) (iidStreamMeasure F)) :
    randAEExAnteVariance (RandAEExAnteEstimator.mixBool p hp0 hp1 E₁ E₂) F =
      p * (∫ ω, (E₁.eval ω -
          randAEExAnteExpectation (RandAEExAnteEstimator.mixBool p hp0 hp1 E₁ E₂) F) ^ 2
        ∂iidStreamMeasure F) +
      (1 - p) * (∫ ω, (E₂.eval ω -
          randAEExAnteExpectation (RandAEExAnteEstimator.mixBool p hp0 hp1 E₁ E₂) F) ^ 2
        ∂iidStreamMeasure F) := by
  rw [RandAEExAnteEstimator.mixBool, randAEExAnteVariance_ofPMF]
  · rw [Fintype.sum_bool, aeBoolPMF_true_toReal, aeBoolPMF_false_toReal]
    simp
  · intro b; cases b <;> simpa [RandAEExAnteEstimator.mixBool]

end RandAEExAnteFramework

/-! ### `(α, k)`-Scaled Estimator for `AEExAnteEstimator`s -/

section ScalingAEEstimators

private def zeroOneSampleAEEstimator (n m : ℕ) : AEExAnteEstimator n m where
  stoppingTime := fun _ ↦ (1 : ℕ∞)
  causal := by rw [isCausalStoppingENat_iff]; intro _ _ _ _; rfl
  payoff := fun _ _ ↦ 0

private lemma zeroOneSampleAEEstimator_stoppingTime (n m : ℕ) :
    (zeroOneSampleAEEstimator n m).stoppingTime = fun _ ↦ (1 : ℕ∞) :=
  by rfl

private lemma zeroOneSampleAEEstimator_eval (n m : ℕ) :
    (zeroOneSampleAEEstimator n m).eval = fun _ ↦ 0 := by
  ext ω
  exact AEExAnteEstimator.eval_apply_of_eq_coe (zeroOneSampleAEEstimator n m) rfl

private lemma zeroOneSampleAEEstimator_ae_finite (n m : ℕ) (F : PMF (Fin n × Fin m)) :
    ∀ᵐ ω ∂iidStreamMeasure F, (zeroOneSampleAEEstimator n m).stoppingTime ω ≠ ⊤ :=
  Filter.Eventually.of_forall fun _ ↦ by simp [zeroOneSampleAEEstimator_stoppingTime]

private lemma aeExAnteExpectedSamples_zeroOneSampleAEEstimator (n m : ℕ)
    (F : PMF (Fin n × Fin m)) :
    aeExAnteExpectedSamples (zeroOneSampleAEEstimator n m) F = 1 := by
  rw [aeExAnteExpectedSamples_def, zeroOneSampleAEEstimator_stoppingTime]
  simp

private lemma aeExAnteExpectation_zeroOneSampleAEEstimator (n m : ℕ)
    (F : PMF (Fin n × Fin m)) :
    aeExAnteExpectation (zeroOneSampleAEEstimator n m) F = 0 := by
  rw [aeExAnteExpectation_def, zeroOneSampleAEEstimator_eval]
  simp

private def scalePayoffAEEstimator {n m : ℕ} (c : ℝ) (E : AEExAnteEstimator n m) :
    AEExAnteEstimator n m where
  stoppingTime := E.stoppingTime
  causal := E.causal
  payoff := fun t seq ↦ c * E.payoff t seq

private lemma scalePayoffAEEstimator_stoppingTime {n m : ℕ} (c : ℝ)
    (E : AEExAnteEstimator n m) :
    (scalePayoffAEEstimator c E).stoppingTime = E.stoppingTime :=
  by rfl

private lemma scalePayoffAEEstimator_eval {n m : ℕ} (c : ℝ) (E : AEExAnteEstimator n m) :
    (scalePayoffAEEstimator c E).eval = fun ω ↦ c * E.eval ω := by
  ext ω
  cases h : E.stoppingTime ω with
  | top =>
    have h1 : (scalePayoffAEEstimator c E).stoppingTime ω = ⊤ := h
    rw [AEExAnteEstimator.eval_apply_of_eq_top _ h1, AEExAnteEstimator.eval_apply_of_eq_top _ h,
      mul_zero]
  | coe t =>
    have h1 : (scalePayoffAEEstimator c E).stoppingTime ω = (t : ℕ∞) := h
    rw [AEExAnteEstimator.eval_apply_of_eq_coe _ h1, AEExAnteEstimator.eval_apply_of_eq_coe _ h]
    rfl

private lemma aeExAnteExpectedSamples_scalePayoffAEEstimator {n m : ℕ} (c : ℝ)
    (E : AEExAnteEstimator n m) (F : PMF (Fin n × Fin m)) :
    aeExAnteExpectedSamples (scalePayoffAEEstimator c E) F = aeExAnteExpectedSamples E F := by
  rw [aeExAnteExpectedSamples_def, aeExAnteExpectedSamples_def,
    scalePayoffAEEstimator_stoppingTime]

private lemma aeExAnteExpectation_scalePayoffAEEstimator {n m : ℕ} (c : ℝ)
    (E : AEExAnteEstimator n m) (F : PMF (Fin n × Fin m)) :
    aeExAnteExpectation (scalePayoffAEEstimator c E) F = c * aeExAnteExpectation E F := by
  rw [aeExAnteExpectation_def, aeExAnteExpectation_def, scalePayoffAEEstimator_eval]
  exact integral_const_mul c E.eval

/-- Literal swapped `(α, k)`-scaled estimator from `arxiv-main.tex:846` for `AEExAnteEstimator`:
takes `1` sample and outputs `0` with probability `α`, and runs `E` scaled by `1 / α` with
probability `1 - α`. -/
def scaledAEEstimatorLiteral {n m : ℕ} (α : ℝ) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (E : AEExAnteEstimator n m) : RandAEExAnteEstimator n m Bool :=
  RandAEExAnteEstimator.mixBool α hα0.le hα1
    (zeroOneSampleAEEstimator n m) (scalePayoffAEEstimator (1 / α) E)

lemma scaledAEEstimatorLiteral_apply {n m : ℕ} (α : ℝ) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (E : AEExAnteEstimator n m) (ω : ℕ → Fin n × Fin m) :
    ((scaledAEEstimatorLiteral α hα0 hα1 E).estimator true).eval ω = 0 ∧
      ((scaledAEEstimatorLiteral α hα0 hα1 E).estimator false).eval ω =
        (1 / α) * E.eval ω := by
  exact ⟨by
      rw [scaledAEEstimatorLiteral, RandAEExAnteEstimator.mixBool_apply]
      dsimp
      rw [zeroOneSampleAEEstimator_eval],
    by
      rw [scaledAEEstimatorLiteral, RandAEExAnteEstimator.mixBool_apply]
      dsimp
      rw [scalePayoffAEEstimator_eval]⟩

theorem randAEExAnteExpectation_scaledAEEstimatorLiteral {n m : ℕ}
    (α : ℝ) (hα0 : 0 < α) (hα1 : α ≤ 1) (E : AEExAnteEstimator n m)
    (F : PMF (Fin n × Fin m)) (hint : Integrable E.eval (iidStreamMeasure F)) :
    randAEExAnteExpectation (scaledAEEstimatorLiteral α hα0 hα1 E) F =
      ((1 - α) / α) * aeExAnteExpectation E F := by
  rw [scaledAEEstimatorLiteral, randAEExAnteExpectation_mixBool α hα0.le hα1
      (zeroOneSampleAEEstimator n m) (scalePayoffAEEstimator (1 / α) E) F
      (by rw [zeroOneSampleAEEstimator_eval]; exact integrable_const 0)
      (by rw [scalePayoffAEEstimator_eval]; exact hint.const_mul (1 / α)),
    aeExAnteExpectation_zeroOneSampleAEEstimator, aeExAnteExpectation_scalePayoffAEEstimator]
  ring

/-- Counterexample refuting unbiasedness of `scaledAEEstimatorLiteral` on `AEExAnteEstimator`s
(including `collisionEstimator 2 2` at `diagUniformTwo`, where `valueOfInfo quadraticScore = 1/2`
while `randAEExAnteExpectation` at `α = 1/4` equals `3/2 ≠ 1/2`). -/
theorem scaledAEEstimatorLiteral_not_unbiased :
    ¬ ∀ (α : ℝ) (hα0 : 0 < α) (hα1 : α ≤ 1), ∀ E : AEExAnteEstimator 2 2,
        ∀ G : PMF (Fin 2 × Fin 2) → ℝ,
      IsAEExAnteBoundedUnbiased E 3 G →
        ∀ F : PMF (Fin 2 × Fin 2),
          randAEExAnteExpectation (scaledAEEstimatorLiteral α hα0 hα1 E) F = G F := by
  intro hall
  have hcol :
      IsAEExAnteBoundedUnbiased (collisionEstimator 2 2) 3 (valueOfInfo quadraticScore) := by
    convert isAEExAnteBoundedUnbiased_collisionEstimator 2 2
    norm_num
  have hexp := hall (1 / 4) (by norm_num) (by norm_num) (collisionEstimator 2 2)
    (valueOfInfo quadraticScore) hcol diagUniformTwo
  have hint := ((isAEExAnteBoundedUnbiased_iff _ _ _).mp
    (isAEExAnteBoundedUnbiased_collisionEstimator 2 2) diagUniformTwo).2.1
  rw [randAEExAnteExpectation_scaledAEEstimatorLiteral (1 / 4) (by norm_num) (by norm_num)
      (collisionEstimator 2 2) diagUniformTwo hint,
    aeExAnteExpectation_collisionEstimator, valueOfInfo_quadraticScore] at hexp
  have hval :
      (∑ i : Fin 2, (rowMarginal diagUniformTwo i).toReal *
          ∑ j : Fin 2, rowPosteriorVec diagUniformTwo i j ^ 2) -
        ∑ j : Fin 2, colPriorVec diagUniformTwo j ^ 2 = 1 / 2 := by
    have hrm0 : (rowMarginal diagUniformTwo 0).toReal = 1 / 2 := by
      rw [rowMarginal_toReal, Fin.sum_univ_two, jointMatrix_diagUniformTwo]
      simp
    have hrm1 : (rowMarginal diagUniformTwo 1).toReal = 1 / 2 := by
      rw [rowMarginal_toReal, Fin.sum_univ_two, jointMatrix_diagUniformTwo]
      simp
    have hcm0 : colPriorVec diagUniformTwo 0 = 1 / 2 := by
      rw [colPriorVec_apply, colMarginal_toReal, Fin.sum_univ_two, jointMatrix_diagUniformTwo]
      simp
    have hcm1 : colPriorVec diagUniformTwo 1 = 1 / 2 := by
      rw [colPriorVec_apply, colMarginal_toReal, Fin.sum_univ_two, jointMatrix_diagUniformTwo]
      simp
    have hrp00 : rowPosteriorVec diagUniformTwo 0 0 = 1 := by
      have h := rowMarginal_mul_rowPosteriorVec diagUniformTwo 0 0
      rw [hrm0, jointMatrix_diagUniformTwo] at h
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one,
        rowPosteriorVec_apply] at h
      rw [rowPosteriorVec_apply]
      linarith
    have hrp01 : rowPosteriorVec diagUniformTwo 0 1 = 0 := by
      have h := rowMarginal_mul_rowPosteriorVec diagUniformTwo 0 1
      rw [hrm0, jointMatrix_diagUniformTwo] at h
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, rowPosteriorVec_apply] at h
      rw [rowPosteriorVec_apply]
      linarith
    have hrp10 : rowPosteriorVec diagUniformTwo 1 0 = 0 := by
      have h := rowMarginal_mul_rowPosteriorVec diagUniformTwo 1 0
      rw [hrm1, jointMatrix_diagUniformTwo] at h
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_zero,
        Matrix.cons_val_fin_one, rowPosteriorVec_apply] at h
      rw [rowPosteriorVec_apply]
      linarith
    have hrp11 : rowPosteriorVec diagUniformTwo 1 1 = 1 := by
      have h := rowMarginal_mul_rowPosteriorVec diagUniformTwo 1 1
      rw [hrm1, jointMatrix_diagUniformTwo] at h
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_fin_one,
        rowPosteriorVec_apply] at h
      rw [rowPosteriorVec_apply]
      linarith
    simp only [Fin.sum_univ_two]
    rw [hrm0, hrm1, hcm0, hcm1, hrp00, hrp01, hrp10, hrp11]
    norm_num
  rw [hval] at hexp
  norm_num at hexp

/-- Repaired `(α, k)`-scaled estimator (`Definition 43`, `arxiv-main.tex:845-847`) for arbitrary
almost-surely finite `AEExAnteEstimator`s: runs `E` scaled by `1 / α` with probability `α`, and
takes `1` sample with output `0` with probability `1 - α`. -/
def scaledAEEstimator {n m : ℕ} (α : ℝ) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (E : AEExAnteEstimator n m) : RandAEExAnteEstimator n m Bool :=
  RandAEExAnteEstimator.mixBool α hα0.le hα1
    (scalePayoffAEEstimator (1 / α) E) (zeroOneSampleAEEstimator n m)

lemma scaledAEEstimator_apply {n m : ℕ} (α : ℝ) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (E : AEExAnteEstimator n m) (ω : ℕ → Fin n × Fin m) :
    ((scaledAEEstimator α hα0 hα1 E).estimator true).eval ω = (1 / α) * E.eval ω ∧
      ((scaledAEEstimator α hα0 hα1 E).estimator false).eval ω = 0 := by
  exact ⟨by
      rw [scaledAEEstimator, RandAEExAnteEstimator.mixBool_apply]
      dsimp
      rw [scalePayoffAEEstimator_eval],
    by
      rw [scaledAEEstimator, RandAEExAnteEstimator.mixBool_apply]
      dsimp
      rw [zeroOneSampleAEEstimator_eval]⟩

theorem randAEExAnteExpectation_scaledAEEstimator {n m : ℕ}
    (α : ℝ) (hα0 : 0 < α) (hα1 : α ≤ 1) (E : AEExAnteEstimator n m)
    (F : PMF (Fin n × Fin m)) (hint : Integrable E.eval (iidStreamMeasure F)) :
    randAEExAnteExpectation (scaledAEEstimator α hα0 hα1 E) F = aeExAnteExpectation E F := by
  rw [scaledAEEstimator, randAEExAnteExpectation_mixBool α hα0.le hα1
      (scalePayoffAEEstimator (1 / α) E) (zeroOneSampleAEEstimator n m) F
      (by rw [scalePayoffAEEstimator_eval]; exact hint.const_mul (1 / α))
      (by rw [zeroOneSampleAEEstimator_eval]; exact integrable_const 0),
    aeExAnteExpectation_scalePayoffAEEstimator, aeExAnteExpectation_zeroOneSampleAEEstimator]
  have hα_ne : α ≠ 0 := hα0.ne'
  field_simp [hα_ne]
  ring

theorem randAEExAnteExpectedSamples_scaledAEEstimator {n m : ℕ}
    (α : ℝ) (hα0 : 0 < α) (hα1 : α ≤ 1) (E : AEExAnteEstimator n m)
    (F : PMF (Fin n × Fin m))
    (hint : Integrable (fun ω ↦ (ENat.toENNReal (E.stoppingTime ω)).toReal)
      (iidStreamMeasure F)) :
    randAEExAnteExpectedSamples (scaledAEEstimator α hα0 hα1 E) F =
      1 + α * (aeExAnteExpectedSamples E F - 1) := by
  rw [scaledAEEstimator, randAEExAnteExpectedSamples_mixBool α hα0.le hα1
      (scalePayoffAEEstimator (1 / α) E) (zeroOneSampleAEEstimator n m) F
      (by rw [scalePayoffAEEstimator_stoppingTime]; exact hint)
      (by rw [zeroOneSampleAEEstimator_stoppingTime]; exact integrable_const _),
    aeExAnteExpectedSamples_scalePayoffAEEstimator,
    aeExAnteExpectedSamples_zeroOneSampleAEEstimator]
  ring

theorem isRandAEExAnteBoundedUnbiased_scaledAEEstimator {n m : ℕ}
    {α k : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {E : AEExAnteEstimator n m}
    {G : PMF (Fin n × Fin m) → ℝ} (hE : IsAEExAnteBoundedUnbiased E k G) :
    IsRandAEExAnteBoundedUnbiased (scaledAEEstimator α hα0 hα1 E) (1 + α * (k - 1)) G := by
  rw [isRandAEExAnteBoundedUnbiased_iff]
  intro F
  rcases (isAEExAnteBoundedUnbiased_iff E k G).mp hE F with ⟨hfin, heval, hstop, hexp, hsamp⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact ae_finite_mixBool α hα0.le hα1
      (scalePayoffAEEstimator (1 / α) E) (zeroOneSampleAEEstimator n m) F
      (by rw [scalePayoffAEEstimator_stoppingTime]; exact hfin)
      (zeroOneSampleAEEstimator_ae_finite n m F)
  · exact integrable_eval_aeMixBool α hα0.le hα1
      (scalePayoffAEEstimator (1 / α) E) (zeroOneSampleAEEstimator n m) F
      (by rw [scalePayoffAEEstimator_eval]; exact heval.const_mul (1 / α))
      (by rw [zeroOneSampleAEEstimator_eval]; exact integrable_const 0)
  · exact integrable_stop_aeMixBool α hα0.le hα1
      (scalePayoffAEEstimator (1 / α) E) (zeroOneSampleAEEstimator n m) F
      (by rw [scalePayoffAEEstimator_stoppingTime]; exact hstop)
      (by rw [zeroOneSampleAEEstimator_stoppingTime]; exact integrable_const _)
  · rw [randAEExAnteExpectation_scaledAEEstimator α hα0 hα1 E F heval, hexp]
  · rw [randAEExAnteExpectedSamples_scaledAEEstimator α hα0 hα1 E F hstop]
    have hle : α * (aeExAnteExpectedSamples E F - 1) ≤ α * (k - 1) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_right hsamp 1) hα0.le
    linarith only [hle]

/-- `Proposition 44` (`arxiv-main.tex:856-864`) for `AEExAnteEstimator`: scaling an
almost-surely finite unbiased estimator `E` by `1 / α` with probability `α` (and outputting `0`
after `1` sample with probability `1 - α`) yields variance
`((1 - α) / α) * E[E^2] + Var(E)`. -/
theorem randAEExAnteVariance_scaledAEEstimator {n m : ℕ}
    (α : ℝ) (hα0 : 0 < α) (hα1 : α ≤ 1) (E : AEExAnteEstimator n m)
    (F : PMF (Fin n × Fin m))
    (h1 : Integrable E.eval (iidStreamMeasure F))
    (h2 : Integrable (fun ω ↦ (E.eval ω) ^ 2) (iidStreamMeasure F)) :
    randAEExAnteVariance (scaledAEEstimator α hα0 hα1 E) F =
      ((1 - α) / α) * (∫ ω, (E.eval ω) ^ 2 ∂iidStreamMeasure F) +
        aeExAnteVariance E F := by
  set μ : ℝ := aeExAnteExpectation E F
  have hμ : (∫ ω, E.eval ω ∂iidStreamMeasure F) = μ := (aeExAnteExpectation_def E F).symm
  have hmean :
      randAEExAnteExpectation (RandAEExAnteEstimator.mixBool α hα0.le hα1
        (scalePayoffAEEstimator (1 / α) E) (zeroOneSampleAEEstimator n m)) F = μ :=
    randAEExAnteExpectation_scaledAEEstimator α hα0 hα1 E F h1
  have hi1 :
      (∫ ω, ((scalePayoffAEEstimator (1 / α) E).eval ω - μ) ^ 2 ∂iidStreamMeasure F) =
        (1 / α) ^ 2 * (∫ ω, (E.eval ω) ^ 2 ∂iidStreamMeasure F) -
          2 * (1 / α) * μ ^ 2 + μ ^ 2 := by
    have heq :
        (fun ω ↦ ((scalePayoffAEEstimator (1 / α) E).eval ω - μ) ^ 2) =
          fun ω ↦ ((1 / α) ^ 2 * (E.eval ω) ^ 2 - 2 * (1 / α) * μ * E.eval ω) + μ ^ 2 := by
      ext ω
      rw [scalePayoffAEEstimator_eval]
      ring
    rw [heq,
      integral_add (f := fun ω ↦ (1 / α) ^ 2 * (E.eval ω) ^ 2 - 2 * (1 / α) * μ * E.eval ω)
        (g := fun _ ↦ μ ^ 2)
        ((h2.const_mul ((1 / α) ^ 2)).sub (h1.const_mul (2 * (1 / α) * μ)))
        (integrable_const _),
      integral_sub (f := fun ω ↦ (1 / α) ^ 2 * (E.eval ω) ^ 2)
        (g := fun ω ↦ 2 * (1 / α) * μ * E.eval ω)
        (h2.const_mul ((1 / α) ^ 2)) (h1.const_mul (2 * (1 / α) * μ)),
      integral_const_mul, integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul,
      hμ]
    ring
  have hint1 :
      Integrable (fun ω ↦ ((scalePayoffAEEstimator (1 / α) E).eval ω - μ) ^ 2)
        (iidStreamMeasure F) := by
    have heq :
        (fun ω ↦ ((scalePayoffAEEstimator (1 / α) E).eval ω - μ) ^ 2) =
          fun ω ↦ (1 / α) ^ 2 * (E.eval ω) ^ 2 - 2 * (1 / α) * μ * E.eval ω + μ ^ 2 := by
      ext ω
      rw [scalePayoffAEEstimator_eval]
      ring
    rw [heq]
    exact ((h2.const_mul ((1 / α) ^ 2)).sub (h1.const_mul (2 * (1 / α) * μ))).add
      (integrable_const _)
  have hint2 :
      Integrable (fun ω ↦ ((zeroOneSampleAEEstimator n m).eval ω - μ) ^ 2)
        (iidStreamMeasure F) := by
    rw [zeroOneSampleAEEstimator_eval]
    exact integrable_const _
  rw [scaledAEEstimator, randAEExAnteVariance_mixBool α hα0.le hα1
      (scalePayoffAEEstimator (1 / α) E) (zeroOneSampleAEEstimator n m) F
      (by rwa [hmean]) (by rwa [hmean]), hmean]
  have hi2 :
      (∫ ω, ((zeroOneSampleAEEstimator n m).eval ω - μ) ^ 2 ∂iidStreamMeasure F) = μ ^ 2 := by
    rw [zeroOneSampleAEEstimator_eval]
    simp
  rw [hi1, hi2, aeExAnteVariance_eq_sub_sq E F h1 h2]
  change α * ((1 / α) ^ 2 * (∫ ω, (E.eval ω) ^ 2 ∂iidStreamMeasure F) -
      2 * (1 / α) * μ ^ 2 + μ ^ 2) + (1 - α) * μ ^ 2 =
    ((1 - α) / α) * (∫ ω, (E.eval ω) ^ 2 ∂iidStreamMeasure F) +
      ((∫ ω, (E.eval ω) ^ 2 ∂iidStreamMeasure F) - μ ^ 2)
  have hα_ne : α ≠ 0 := hα0.ne'
  field_simp [hα_ne]
  ring

end ScalingAEEstimators

/-! ### Compatibility with `ExAnteEstimator` and Scaling of Collision Estimators -/

section CompatibilityAndCollisionScaling

theorem randAEExAnteExpectation_scaledAEEstimator_toAE {n m : ℕ}
    (α : ℝ) (hα0 : 0 < α) (hα1 : α ≤ 1) (E : ExAnteEstimator n m)
    (F : PMF (Fin n × Fin m)) (hint : Integrable E.eval (iidStreamMeasure F)) :
    randAEExAnteExpectation (scaledAEEstimator α hα0 hα1 E.toAE) F =
      randExAnteExpectation (scaledEstimator α hα0 hα1 E) F := by
  have heq : E.toAE.eval = E.eval := funext (ExAnteEstimator.toAE_eval E)
  have hintAE : Integrable E.toAE.eval (iidStreamMeasure F) := by rwa [heq]
  rw [randAEExAnteExpectation_scaledAEEstimator α hα0 hα1 E.toAE F hintAE,
    randExAnteExpectation_scaledEstimator α hα0 hα1 E F hint,
    aeExAnteExpectation_toAE]

theorem randAEExAnteExpectedSamples_scaledAEEstimator_toAE {n m : ℕ}
    (α : ℝ) (hα0 : 0 < α) (hα1 : α ≤ 1) (E : ExAnteEstimator n m)
    (F : PMF (Fin n × Fin m))
    (hint : Integrable (fun ω ↦ (E.stoppingTime ω : ℝ)) (iidStreamMeasure F)) :
    randAEExAnteExpectedSamples (scaledAEEstimator α hα0 hα1 E.toAE) F =
      randExAnteExpectedSamples (scaledEstimator α hα0 hα1 E) F := by
  have heq : (fun ω ↦ (ENat.toENNReal (E.toAE.stoppingTime ω)).toReal) =
      fun ω ↦ (E.stoppingTime ω : ℝ) := by
    ext ω
    simp [ExAnteEstimator.toAE_stoppingTime, ENat.toENNReal_coe]
  have hintAE :
      Integrable (fun ω ↦ (ENat.toENNReal (E.toAE.stoppingTime ω)).toReal)
        (iidStreamMeasure F) := by
    rwa [heq]
  rw [randAEExAnteExpectedSamples_scaledAEEstimator α hα0 hα1 E.toAE F hintAE,
    randExAnteExpectedSamples_scaledEstimator α hα0 hα1 E F hint,
    aeExAnteExpectedSamples_toAE]

theorem randAEExAnteVariance_scaledAEEstimator_toAE {n m : ℕ}
    (α : ℝ) (hα0 : 0 < α) (hα1 : α ≤ 1) (E : ExAnteEstimator n m)
    (F : PMF (Fin n × Fin m))
    (h1 : Integrable E.eval (iidStreamMeasure F))
    (h2 : Integrable (fun ω ↦ (E.eval ω) ^ 2) (iidStreamMeasure F)) :
    randAEExAnteVariance (scaledAEEstimator α hα0 hα1 E.toAE) F =
      randExAnteVariance (scaledEstimator α hα0 hα1 E) F := by
  have heq : E.toAE.eval = E.eval := funext (ExAnteEstimator.toAE_eval E)
  have h1AE : Integrable E.toAE.eval (iidStreamMeasure F) := by rwa [heq]
  have h2AE : Integrable (fun ω ↦ (E.toAE.eval ω) ^ 2) (iidStreamMeasure F) := by
    simpa only [heq] using h2
  rw [randAEExAnteVariance_scaledAEEstimator α hα0 hα1 E.toAE F h1AE h2AE,
    randExAnteVariance_scaledEstimator α hα0 hα1 E F h1 h2, aeExAnteVariance_toAE, heq]

lemma integrable_eval_sq_collisionEstimator {n m : ℕ} (F : PMF (Fin n × Fin m)) :
    Integrable (fun ω ↦ ((collisionEstimator n m).eval ω) ^ 2) (iidStreamMeasure F) := by
  refine Integrable.of_bound
    ((collisionEstimator n m).measurable_eval.pow_const 2).aestronglyMeasurable 1 ?_
  refine Filter.Eventually.of_forall fun ω ↦ ?_
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact collisionEstimator_eval_sq_le_one ω

/-- Scaling `collisionEstimator n m` by `α ∈ (0, 1]` yields an ex-ante `(1 + α * n)`-sample
unbiased estimator of `valueOfInfo quadraticScore`. -/
theorem isRandAEExAnteBoundedUnbiased_scaledAEEstimator_collisionEstimator (n m : ℕ)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    IsRandAEExAnteBoundedUnbiased
      (scaledAEEstimator α hα0 hα1 (collisionEstimator n m))
      (1 + α * (n : ℝ)) (valueOfInfo quadraticScore) := by
  have h := isRandAEExAnteBoundedUnbiased_scaledAEEstimator hα0 hα1
    (isAEExAnteBoundedUnbiased_collisionEstimator n m)
  simpa [add_sub_cancel_right] using h

/-- Exact expected sample count of the `α`-scaled quadratic collision estimator under `F`:
`1 + α * rowSupportCard F`. -/
theorem randAEExAnteExpectedSamples_scaledAEEstimator_collisionEstimator {n m : ℕ}
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (F : PMF (Fin n × Fin m)) :
    randAEExAnteExpectedSamples (scaledAEEstimator α hα0 hα1 (collisionEstimator n m)) F =
      1 + α * (rowSupportCard F : ℝ) := by
  have hstop := ((isAEExAnteBoundedUnbiased_iff _ _ _).mp
    (isAEExAnteBoundedUnbiased_collisionEstimator n m) F).2.2.1
  rw [randAEExAnteExpectedSamples_scaledAEEstimator α hα0 hα1 (collisionEstimator n m) F hstop,
    aeExAnteExpectedSamples_collisionEstimator]
  ring

/-- Exact variance of the `α`-scaled quadratic collision estimator
(`Proposition 44`, `arxiv-main.tex:856-864`, applied to `collisionEstimator`). -/
theorem randAEExAnteVariance_scaledAEEstimator_collisionEstimator {n m : ℕ}
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (F : PMF (Fin n × Fin m)) :
    randAEExAnteVariance (scaledAEEstimator α hα0 hα1 (collisionEstimator n m)) F =
      ((1 - α) / α) * (∫ ω, ((collisionEstimator n m).eval ω) ^ 2 ∂iidStreamMeasure F) +
        aeExAnteVariance (collisionEstimator n m) F :=
  randAEExAnteVariance_scaledAEEstimator α hα0 hα1 (collisionEstimator n m) F
    ((isAEExAnteBoundedUnbiased_iff _ _ _).mp
      (isAEExAnteBoundedUnbiased_collisionEstimator n m) F).2.1
    (integrable_eval_sq_collisionEstimator F)

/-- Scaling `fastCollisionEstimator n m` by `α ∈ (0, 1]` yields an ex-ante `(1 + 2 * α)`-sample
unbiased estimator of `valueOfInfo quadraticScore`. -/
theorem isRandAEExAnteBoundedUnbiased_scaledAEEstimator_fastCollisionEstimator (n m : ℕ)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    IsRandAEExAnteBoundedUnbiased
      (scaledAEEstimator α hα0 hα1 (fastCollisionEstimator n m))
      (1 + 2 * α) (valueOfInfo quadraticScore) := by
  have h := isRandAEExAnteBoundedUnbiased_scaledAEEstimator hα0 hα1
    (isAEExAnteBoundedUnbiased_fastCollisionEstimator n m)
  convert h using 2
  ring

/-- For any `ε > 0`, scaling `fastCollisionEstimator` produces a randomized ex-ante unbiased
estimator of `valueOfInfo quadraticScore` taking strictly fewer than `1 + ε` expected samples on
every joint distribution `F`. -/
theorem exists_scaled_fastCollisionEstimator_expectedSamples_lt (n m : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (α : ℝ) (hα0 : 0 < α) (hα1 : α ≤ 1),
      IsRandAEExAnteBoundedUnbiased
        (scaledAEEstimator α hα0 hα1 (fastCollisionEstimator n m))
        (1 + 2 * α) (valueOfInfo quadraticScore) ∧
      ∀ F : PMF (Fin n × Fin m),
        randAEExAnteExpectedSamples
          (scaledAEEstimator α hα0 hα1 (fastCollisionEstimator n m)) F < 1 + ε := by
  let α : ℝ := min 1 (ε / 3)
  have hα0 : 0 < α := lt_min one_pos (by positivity)
  have hα1 : α ≤ 1 := min_le_left _ _
  have h2α : 2 * α < ε := by
    have hα_le : α ≤ ε / 3 := min_le_right _ _
    linarith
  refine ⟨α, hα0, hα1,
    isRandAEExAnteBoundedUnbiased_scaledAEEstimator_fastCollisionEstimator n m hα0 hα1, fun F ↦ ?_⟩
  have hle := ((isRandAEExAnteBoundedUnbiased_iff _ _ _).mp
    (isRandAEExAnteBoundedUnbiased_scaledAEEstimator_fastCollisionEstimator n m hα0 hα1) F).2.2.2.2
  linarith

end CompatibilityAndCollisionScaling

end

end Papers.arxiv_2608_16838
