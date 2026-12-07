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

public import Papers.arxiv_2608_16838.Estimators
public import Mathlib.Probability.ProductMeasure

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ex-Ante Bounded-Sample Estimators and Randomized Mixtures

Section 4 foundational framework for Aznag, Bowers, Cummings, Hartline, vonAllmen, and Waggoner,
"Sample Complexity of Peer Prediction" (`arXiv:2608.16838v1`).

## Main declarations

* `iidStreamMeasure`, `iidStreamMeasure_map_prefix`, `integral_prefix_iidStreamMeasure`:
  canonical infinite i.i.d. sample measure `Measure.infinitePi (fun _ : ℕ ↦ F.toMeasure)`,
  finite prefix projection to `Measure.pi`, cylinder probabilities, and finite-prefix integral
  bridge to `sampleExpectation`.
* `IsCausalStopping`, `ExAnteEstimator`, `ExAnteEstimator.eval`, `exAnteExpectedSamples`,
  `exAnteExpectation`, `exAnteVariance`, `IsExAnteBoundedUnbiased`,
  `IsExactExAnteBoundedUnbiased`: causal stopping times, ex-ante bounded-sample estimators,
  measurability, and expectation/variance API.
* `RandExAnteEstimator`, `randExAnteExpectedSamples`, `randExAnteExpectation`,
  `randExAnteVariance`, `IsRandExAnteBoundedUnbiased`, `ExAnteEstimator.toRand`,
  `RandExAnteEstimator.ofPMF`, `RandExAnteEstimator.mixBool`: randomized mixtures of ex-ante
  estimators with Fubini and finite discrete decomposition identities.
* `ExAnteEstimator.ofFixedSample`, `exAnteExpectedSamples_ofFixedSample`,
  `exAnteExpectation_ofFixedSample`, `exAnteVariance_ofFixedSample`,
  `isExAnteBoundedUnbiased_ofFixedSample`: embedding of fixed-sample estimators into ex-ante
  estimators.

## Source correspondence

* `arxiv-main.tex`: Section 4 introduction (`Definition 28` at lines 655–662,
  fixed-sample embedding, and randomized mixtures used in Sections 4.1 and 4.4).

## Formalization Notes

In `Definition 28` (`arxiv-main.tex:655-662`), the display equation states
$\mathbb{E}[T(X)] = k$, whereas the surrounding text and Propositions 39 and 41
(`arxiv-main.tex:801-806,820-825`) use the inequality $\mathbb{E}[T(X)] \le k$. We define
`IsExAnteBoundedUnbiased` with $\le k$ and also provide `IsExactExAnteBoundedUnbiased` with $= k$.
-/

noncomputable section

namespace Papers.arxiv_2608_16838

open scoped BigOperators ENNReal Matrix NNReal
open MeasureTheory ProbabilityTheory

public section

/-! ### Infinite i.i.d. Sample Stream Measure -/

section StreamMeasure

variable {n m : ℕ}

/-- Canonical infinite i.i.d. sample stream measure for a joint distribution `F`. -/
def iidStreamMeasure (F : PMF (Fin n × Fin m)) : Measure (ℕ → Fin n × Fin m) :=
  Measure.infinitePi (fun _ : ℕ ↦ F.toMeasure)

lemma iidStreamMeasure_def (F : PMF (Fin n × Fin m)) :
    iidStreamMeasure F = Measure.infinitePi (fun _ : ℕ ↦ F.toMeasure) :=
  (rfl)

instance instIsProbabilityMeasureIidStreamMeasure (F : PMF (Fin n × Fin m)) :
    IsProbabilityMeasure (iidStreamMeasure F) := by
  rw [iidStreamMeasure_def]
  infer_instance

private lemma measurable_streamPrefix (k : ℕ) {α : Type*} [MeasurableSpace α] :
    Measurable (fun (ω : ℕ → α) (i : Fin k) ↦ ω i.1) :=
  Measurable.of_eval fun i ↦ measurable_pi_apply i.1

lemma iidStreamMeasure_pi {s : Finset ℕ} {t : ℕ → Set (Fin n × Fin m)}
    (F : PMF (Fin n × Fin m)) :
    iidStreamMeasure F (Set.pi (s : Set ℕ) t) = ∏ i ∈ s, F.toMeasure (t i) := by
  rw [iidStreamMeasure_def]
  exact Measure.infinitePi_pi (μ := fun _ : ℕ ↦ F.toMeasure) fun _ _ ↦ MeasurableSet.of_discrete

/-- The finite prefix projection of `iidStreamMeasure F` onto `Fin k` equals `Measure.pi`. -/
theorem iidStreamMeasure_map_prefix (k : ℕ) (F : PMF (Fin n × Fin m)) :
    (iidStreamMeasure F).map (fun ω (i : Fin k) ↦ ω i.1) =
      Measure.pi (fun _ : Fin k ↦ F.toMeasure) := by
  symm
  refine Measure.pi_eq fun s _ ↦ ?_
  rw [Measure.map_apply (measurable_streamPrefix k) MeasurableSet.of_discrete]
  let t : ℕ → Set (Fin n × Fin m) := fun r ↦ if h : r < k then s ⟨r, h⟩ else Set.univ
  have hpre :
      (fun (ω : ℕ → Fin n × Fin m) (i : Fin k) ↦ ω i.1) ⁻¹' Set.univ.pi s =
        Set.pi (Finset.range k : Set ℕ) t := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_range, t]
    exact ⟨fun h r hr ↦ by simpa [hr] using h ⟨r, hr⟩,
      fun h i ↦ by simpa [i.2] using h i.1 i.2⟩
  rw [hpre, iidStreamMeasure_pi, ← Fin.prod_univ_eq_prod_range (fun r ↦ F.toMeasure (t r)) k]
  exact Finset.prod_congr rfl fun i _ ↦ by simp [t, i.2]

/-- Cylinder probability of observing a fixed finite prefix `seq : Fin k → Fin n × Fin m`. -/
theorem iidStreamMeasure_prefix_eq (k : ℕ) (F : PMF (Fin n × Fin m))
    (seq : Fin k → Fin n × Fin m) :
    iidStreamMeasure F {ω | (fun i : Fin k ↦ ω i.1) = seq} = ∏ r : Fin k, F (seq r) := by
  have hpre :
      {ω : ℕ → Fin n × Fin m | (fun i : Fin k ↦ ω i.1) = seq} =
        (fun ω (i : Fin k) ↦ ω i.1) ⁻¹' {seq} :=
    rfl
  rw [hpre, ← Measure.map_apply (measurable_streamPrefix k) MeasurableSet.of_discrete,
    iidStreamMeasure_map_prefix, Measure.pi_singleton]
  simp

/-- Real-valued cylinder probability of a fixed finite prefix `seq`. -/
theorem iidStreamMeasure_real_prefix_eq (k : ℕ) (F : PMF (Fin n × Fin m))
    (seq : Fin k → Fin n × Fin m) :
    (iidStreamMeasure F).real {ω | (fun i : Fin k ↦ ω i.1) = seq} =
      ∏ r : Fin k, jointMatrix F (seq r).1 (seq r).2 := by
  rw [Measure.real_def, iidStreamMeasure_prefix_eq, ENNReal.toReal_prod]
  simp only [jointMatrix_apply]

/-- Every function of a finite prefix of the sample stream is integrable under `iidStreamMeasure`.
-/
theorem integrable_prefix_iidStreamMeasure (k : ℕ) (F : PMF (Fin n × Fin m))
    (g : (Fin k → Fin n × Fin m) → ℝ) :
    Integrable (fun ω ↦ g (fun i : Fin k ↦ ω i.1)) (iidStreamMeasure F) := by
  have hmp :
      MeasurePreserving (fun (ω : ℕ → Fin n × Fin m) (i : Fin k) ↦ ω i.1)
        (iidStreamMeasure F) (Measure.pi fun _ : Fin k ↦ F.toMeasure) :=
    ⟨measurable_streamPrefix k, iidStreamMeasure_map_prefix k F⟩
  exact hmp.integrable_comp_of_integrable Integrable.of_finite

/-- Expectation of a finite-prefix function under `iidStreamMeasure F` equals `sampleExpectation`.
-/
theorem integral_prefix_iidStreamMeasure (k : ℕ) (F : PMF (Fin n × Fin m))
    (g : (Fin k → Fin n × Fin m) → ℝ) :
    ∫ ω, g (fun i : Fin k ↦ ω i.1) ∂iidStreamMeasure F = sampleExpectation k F g := by
  rw [sampleExpectation_eq_integral_pi, ← iidStreamMeasure_map_prefix k F,
    MeasureTheory.integral_map (measurable_streamPrefix k).aemeasurable
      Measurable.of_discrete.aestronglyMeasurable]

/-- Lebesgue integral of a finite-prefix `ℝ≥0∞`-valued function under `iidStreamMeasure F`. -/
theorem lintegral_prefix_iidStreamMeasure (k : ℕ) (F : PMF (Fin n × Fin m))
    (g : (Fin k → Fin n × Fin m) → ℝ≥0∞) :
    ∫⁻ ω, g (fun i : Fin k ↦ ω i.1) ∂iidStreamMeasure F =
      ∑ seq : Fin k → Fin n × Fin m, (∏ r : Fin k, F (seq r)) * g seq := by
  have h1 :
      ∫⁻ ω, g (fun i : Fin k ↦ ω i.1) ∂iidStreamMeasure F =
        ∫⁻ seq, g seq ∂Measure.pi (fun _ : Fin k ↦ F.toMeasure) := by
    rw [← iidStreamMeasure_map_prefix k F,
      MeasureTheory.lintegral_map Measurable.of_discrete (measurable_streamPrefix k)]
  rw [h1, MeasureTheory.lintegral_fintype]
  refine Finset.sum_congr rfl fun seq _ ↦ ?_
  rw [Measure.pi_singleton, mul_comm]
  simp

end StreamMeasure

/-! ### Causal Stopping Rules and Ex-Ante Bounded-Sample Estimators -/

section ExAnteEstimators

variable {n m : ℕ}

/-- A stopping time `T` on infinite sample streams is causal if the event `T ω = t` depends only
on the first `t` observed samples `ω 0, ..., ω (t - 1)`. -/
def IsCausalStopping (T : (ℕ → Fin n × Fin m) → ℕ) : Prop :=
  ∀ t ω ω', (∀ i : Fin t, ω i.1 = ω' i.1) → (T ω = t ↔ T ω' = t)

lemma isCausalStopping_iff (T : (ℕ → Fin n × Fin m) → ℕ) :
    IsCausalStopping T ↔
      ∀ t ω ω', (∀ i : Fin t, ω i.1 = ω' i.1) → (T ω = t ↔ T ω' = t) :=
  Iff.rfl

lemma IsCausalStopping.measurableSet_eq {T : (ℕ → Fin n × Fin m) → ℕ}
    (hT : IsCausalStopping T) (t : ℕ) :
    MeasurableSet {ω | T ω = t} := by
  let S : Set (Fin t → Fin n × Fin m) :=
    {seq | ∃ ω, (fun i : Fin t ↦ ω i.1) = seq ∧ T ω = t}
  have hpre : {ω | T ω = t} = (fun ω (i : Fin t) ↦ ω i.1) ⁻¹' S := by
    ext ω
    exact ⟨fun h ↦ ⟨ω, rfl, h⟩,
      fun ⟨ω', hp, hT'⟩ ↦ (hT t ω ω' fun i ↦ (congr_fun hp i).symm).mpr hT'⟩
  rw [hpre]
  exact (measurable_streamPrefix t) MeasurableSet.of_discrete

lemma IsCausalStopping.measurable {T : (ℕ → Fin n × Fin m) → ℕ}
    (hT : IsCausalStopping T) : Measurable T := by
  intro s _
  have hpre : T ⁻¹' s = ⋃ t ∈ s, {ω | T ω = t} := by ext ω; simp
  rw [hpre]
  exact MeasurableSet.biUnion (Set.to_countable s) fun t _ ↦ hT.measurableSet_eq t

/-- An ex-ante bounded-sample estimator consists
of a causal stopping rule `stoppingTime` and a payoff function `payoff` evaluated on the
observed sample prefix up to the stopping time. -/
structure ExAnteEstimator (n m : ℕ) where
  /-- Stopping rule determining how many samples are drawn. -/
  stoppingTime : (ℕ → Fin n × Fin m) → ℕ
  /-- Causality: whether `stoppingTime ω = t` depends only on the first `t` samples. -/
  causal : IsCausalStopping stoppingTime
  /-- Payoff function on observed sample prefixes of length `t`. -/
  payoff : (t : ℕ) → (Fin t → Fin n × Fin m) → ℝ

/-- Evaluate an ex-ante estimator `E` on an infinite sample stream `ω`. -/
def ExAnteEstimator.eval (E : ExAnteEstimator n m) (ω : ℕ → Fin n × Fin m) : ℝ :=
  E.payoff (E.stoppingTime ω) (fun i ↦ ω i.1)

lemma ExAnteEstimator.eval_def (E : ExAnteEstimator n m) :
    E.eval = fun ω ↦ E.payoff (E.stoppingTime ω) (fun i ↦ ω i.1) :=
  by rfl

lemma ExAnteEstimator.eval_apply (E : ExAnteEstimator n m) (ω : ℕ → Fin n × Fin m) :
    E.eval ω = E.payoff (E.stoppingTime ω) (fun i ↦ ω i.1) :=
  by rfl

lemma ExAnteEstimator.measurable_stoppingTime (E : ExAnteEstimator n m) :
    Measurable E.stoppingTime :=
  E.causal.measurable

lemma ExAnteEstimator.measurable_stoppingTime_real (E : ExAnteEstimator n m) :
    Measurable (fun ω ↦ (E.stoppingTime ω : ℝ)) :=
  Measurable.of_discrete.comp E.measurable_stoppingTime

lemma ExAnteEstimator.measurable_eval (E : ExAnteEstimator n m) :
    Measurable E.eval := by
  intro u hu
  have hpre :
      E.eval ⁻¹' u =
        ⋃ t : ℕ, ({ω | E.stoppingTime ω = t} ∩
          (fun ω ↦ E.payoff t (fun i : Fin t ↦ ω i.1)) ⁻¹' u) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq,
      ExAnteEstimator.eval_apply]
    exact ⟨fun h ↦ ⟨E.stoppingTime ω, rfl, h⟩, fun ⟨t, ht, hu'⟩ ↦ ht ▸ hu'⟩
  rw [hpre]
  exact MeasurableSet.iUnion fun t ↦
    (E.causal.measurableSet_eq t).inter
      ((Measurable.of_discrete.comp (measurable_streamPrefix t)) hu)

/-- Expected number of samples drawn by `E` under `F`. -/
def exAnteExpectedSamples (E : ExAnteEstimator n m) (F : PMF (Fin n × Fin m)) : ℝ :=
  ∫ ω, (E.stoppingTime ω : ℝ) ∂iidStreamMeasure F

lemma exAnteExpectedSamples_def (E : ExAnteEstimator n m) (F : PMF (Fin n × Fin m)) :
    exAnteExpectedSamples E F = ∫ ω, (E.stoppingTime ω : ℝ) ∂iidStreamMeasure F :=
  by rfl

/-- Extended nonnegative expected number of samples drawn by `E` under `F`. -/
def exAnteExpectedSamplesENNReal (E : ExAnteEstimator n m) (F : PMF (Fin n × Fin m)) : ℝ≥0∞ :=
  ∫⁻ ω, (E.stoppingTime ω : ℝ≥0∞) ∂iidStreamMeasure F

lemma exAnteExpectedSamplesENNReal_def (E : ExAnteEstimator n m) (F : PMF (Fin n × Fin m)) :
    exAnteExpectedSamplesENNReal E F = ∫⁻ ω, (E.stoppingTime ω : ℝ≥0∞) ∂iidStreamMeasure F :=
  by rfl

lemma exAnteExpectedSamples_nonneg (E : ExAnteEstimator n m) (F : PMF (Fin n × Fin m)) :
    0 ≤ exAnteExpectedSamples E F := by
  rw [exAnteExpectedSamples_def E F]
  exact integral_nonneg fun _ ↦ Nat.cast_nonneg _

lemma exAnteExpectedSamples_eq_toReal (E : ExAnteEstimator n m) (F : PMF (Fin n × Fin m)) :
    exAnteExpectedSamples E F = (exAnteExpectedSamplesENNReal E F).toReal := by
  rw [exAnteExpectedSamples_def, exAnteExpectedSamplesENNReal_def,
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)
      E.measurable_stoppingTime_real.aestronglyMeasurable]
  congr 1
  exact lintegral_congr fun _ ↦ by simp

lemma integrable_stoppingTime_of_lintegral_ne_top (E : ExAnteEstimator n m)
    (F : PMF (Fin n × Fin m)) (hfin : exAnteExpectedSamplesENNReal E F ≠ ⊤) :
    Integrable (fun ω ↦ (E.stoppingTime ω : ℝ)) (iidStreamMeasure F) := by
  refine ⟨E.measurable_stoppingTime_real.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have heq : (∫⁻ ω, ‖(E.stoppingTime ω : ℝ)‖ₑ ∂iidStreamMeasure F) =
      exAnteExpectedSamplesENNReal E F := by
    rw [exAnteExpectedSamplesENNReal_def]
    exact lintegral_congr fun _ ↦ by simp
  rw [heq]
  exact lt_top_iff_ne_top.mpr hfin

/-- `ENNReal` level-set decomposition of the expected stopping time. -/
theorem exAnteExpectedSamplesENNReal_eq_tsum (E : ExAnteEstimator n m)
    (F : PMF (Fin n × Fin m)) :
    exAnteExpectedSamplesENNReal E F =
      ∑' t : ℕ, (t : ℝ≥0∞) * iidStreamMeasure F {ω | E.stoppingTime ω = t} := by
  rw [exAnteExpectedSamplesENNReal_def]
  have hfunc :
      (fun ω ↦ (E.stoppingTime ω : ℝ≥0∞)) =
        fun ω ↦ ∑' t : ℕ, Set.indicator {ω | E.stoppingTime ω = t} (fun _ ↦ (t : ℝ≥0∞)) ω := by
    ext ω
    rw [tsum_eq_single (E.stoppingTime ω)]
    · simp
    · intro t ht; simp [Set.indicator, ht.symm]
  rw [hfunc, lintegral_tsum fun t ↦
    (measurable_const.indicator (E.causal.measurableSet_eq t)).aemeasurable]
  refine tsum_congr fun t ↦ ?_
  rw [lintegral_indicator (E.causal.measurableSet_eq t), setLIntegral_const]

/-- `ENNReal` tail-sum identity for the expected stopping time. -/
theorem exAnteExpectedSamplesENNReal_eq_tsum_tail (E : ExAnteEstimator n m)
    (F : PMF (Fin n × Fin m)) :
    exAnteExpectedSamplesENNReal E F =
      ∑' t : ℕ, iidStreamMeasure F {ω | t < E.stoppingTime ω} := by
  rw [exAnteExpectedSamplesENNReal_def]
  have hfunc :
      (fun ω ↦ (E.stoppingTime ω : ℝ≥0∞)) =
        fun ω ↦ ∑' t : ℕ, Set.indicator {ω | t < E.stoppingTime ω} (fun _ ↦ (1 : ℝ≥0∞)) ω := by
    ext ω
    have hsum :
        (∑' t : ℕ, Set.indicator {ω | t < E.stoppingTime ω} (fun _ ↦ (1 : ℝ≥0∞)) ω) =
          ∑ t ∈ Finset.range (E.stoppingTime ω), (1 : ℝ≥0∞) := by
      rw [tsum_eq_sum (s := Finset.range (E.stoppingTime ω))]
      · exact Finset.sum_congr rfl fun t ht ↦ by simp [Set.indicator, Finset.mem_range.mp ht]
      · intro t ht
        have hnot : ¬ t < E.stoppingTime ω := by simpa [Finset.mem_range] using ht
        simp [Set.indicator, hnot]
    rw [hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  have hmeas : ∀ t : ℕ, MeasurableSet {ω | t < E.stoppingTime ω} := fun t ↦
    E.measurable_stoppingTime (MeasurableSet.of_discrete (s := {k : ℕ | t < k}))
  rw [hfunc, lintegral_tsum fun t ↦ (measurable_const.indicator (hmeas t)).aemeasurable]
  refine tsum_congr fun t ↦ ?_
  rw [lintegral_indicator (hmeas t), setLIntegral_const, one_mul]

/-- Expected payoff of an ex-ante estimator `E` under `F`. -/
def exAnteExpectation (E : ExAnteEstimator n m) (F : PMF (Fin n × Fin m)) : ℝ :=
  ∫ ω, E.eval ω ∂iidStreamMeasure F

lemma exAnteExpectation_def (E : ExAnteEstimator n m) (F : PMF (Fin n × Fin m)) :
    exAnteExpectation E F = ∫ ω, E.eval ω ∂iidStreamMeasure F :=
  by rfl

/-- Level-set `tsum` decomposition of `exAnteExpectation` over the stopping time values. -/
theorem exAnteExpectation_eq_tsum (E : ExAnteEstimator n m) (F : PMF (Fin n × Fin m))
    (hint : Integrable E.eval (iidStreamMeasure F)) :
    exAnteExpectation E F =
      ∑' t : ℕ, ∫ ω in {ω | E.stoppingTime ω = t},
        E.payoff t (fun i : Fin t ↦ ω i.1) ∂iidStreamMeasure F := by
  have huniv : (⋃ t : ℕ, {ω | E.stoppingTime ω = t}) = Set.univ := by
    ext ω; simp
  have hdisj : Pairwise (Function.onFun Disjoint fun t : ℕ ↦ {ω | E.stoppingTime ω = t}) := by
    intro t₁ t₂ hne
    change Disjoint {ω | E.stoppingTime ω = t₁} {ω | E.stoppingTime ω = t₂}
    rw [Set.disjoint_left]
    intro ω h₁ h₂
    exact hne (h₁.symm.trans h₂)
  rw [exAnteExpectation_def, ← setIntegral_univ, ← huniv,
    MeasureTheory.integral_iUnion (fun t ↦ E.causal.measurableSet_eq t) hdisj
      (by rw [huniv]; exact hint.integrableOn)]
  refine tsum_congr fun t ↦ setIntegral_congr_fun (E.causal.measurableSet_eq t) fun ω hω ↦ ?_
  simp only [ExAnteEstimator.eval_apply]
  have ht : E.stoppingTime ω = t := hω
  subst ht
  rfl

/-- Variance of the payoff of an ex-ante estimator `E` under `F`. -/
def exAnteVariance (E : ExAnteEstimator n m) (F : PMF (Fin n × Fin m)) : ℝ :=
  ∫ ω, (E.eval ω - exAnteExpectation E F) ^ 2 ∂iidStreamMeasure F

lemma exAnteVariance_def (E : ExAnteEstimator n m) (F : PMF (Fin n × Fin m)) :
    exAnteVariance E F = ∫ ω, (E.eval ω - exAnteExpectation E F) ^ 2 ∂iidStreamMeasure F :=
  by rfl

lemma exAnteVariance_nonneg (E : ExAnteEstimator n m) (F : PMF (Fin n × Fin m)) :
    0 ≤ exAnteVariance E F := by
  rw [exAnteVariance_def E F]
  exact integral_nonneg fun _ ↦ sq_nonneg _

/-- Standard `Var(X) = E[X²] - (E[X])²` identity for square-integrable ex-ante estimators. -/
theorem exAnteVariance_eq_sub_sq (E : ExAnteEstimator n m) (F : PMF (Fin n × Fin m))
    (h1 : Integrable E.eval (iidStreamMeasure F))
    (h2 : Integrable (fun ω ↦ (E.eval ω) ^ 2) (iidStreamMeasure F)) :
    exAnteVariance E F =
      (∫ ω, (E.eval ω) ^ 2 ∂iidStreamMeasure F) - (exAnteExpectation E F) ^ 2 := by
  set μ : ℝ := exAnteExpectation E F
  have hsub :
      (fun ω ↦ (E.eval ω - μ) ^ 2) =
        fun ω ↦ ((E.eval ω) ^ 2 - 2 * μ * E.eval ω) + μ ^ 2 := by
    ext ω; ring
  have h2m : Integrable (fun ω ↦ 2 * μ * E.eval ω) (iidStreamMeasure F) := h1.const_mul (2 * μ)
  have h12 : Integrable (fun ω ↦ (E.eval ω) ^ 2 - 2 * μ * E.eval ω) (iidStreamMeasure F) :=
    h2.sub h2m
  have hc : Integrable (fun _ : ℕ → Fin n × Fin m ↦ μ ^ 2) (iidStreamMeasure F) :=
    integrable_const _
  rw [exAnteVariance_def, hsub, integral_add h12 hc, integral_sub h2 h2m,
    integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]
  change (∫ ω, (E.eval ω) ^ 2 ∂iidStreamMeasure F) - 2 * μ * μ + μ ^ 2 =
    (∫ ω, (E.eval ω) ^ 2 ∂iidStreamMeasure F) - μ ^ 2
  ring

/-- An ex-ante `k`-sample unbiased estimator of `G` (`Definition 28`, `arxiv-main.tex:655-662`,
inequality form `E[T] ≤ k`). -/
def IsExAnteBoundedUnbiased (E : ExAnteEstimator n m) (k : ℝ)
    (G : PMF (Fin n × Fin m) → ℝ) : Prop :=
  ∀ F : PMF (Fin n × Fin m),
    Integrable E.eval (iidStreamMeasure F) ∧
    Integrable (fun ω ↦ (E.stoppingTime ω : ℝ)) (iidStreamMeasure F) ∧
    exAnteExpectation E F = G F ∧
    exAnteExpectedSamples E F ≤ k

lemma isExAnteBoundedUnbiased_iff (E : ExAnteEstimator n m) (k : ℝ)
    (G : PMF (Fin n × Fin m) → ℝ) :
    IsExAnteBoundedUnbiased E k G ↔
      ∀ F : PMF (Fin n × Fin m),
        Integrable E.eval (iidStreamMeasure F) ∧
        Integrable (fun ω ↦ (E.stoppingTime ω : ℝ)) (iidStreamMeasure F) ∧
        exAnteExpectation E F = G F ∧
        exAnteExpectedSamples E F ≤ k :=
  by rfl

/-- Exact-equality form (`E[T] = k`) of `Definition 28` (`arxiv-main.tex:655-662`). -/
def IsExactExAnteBoundedUnbiased (E : ExAnteEstimator n m) (k : ℝ)
    (G : PMF (Fin n × Fin m) → ℝ) : Prop :=
  ∀ F : PMF (Fin n × Fin m),
    Integrable E.eval (iidStreamMeasure F) ∧
    Integrable (fun ω ↦ (E.stoppingTime ω : ℝ)) (iidStreamMeasure F) ∧
    exAnteExpectation E F = G F ∧
    exAnteExpectedSamples E F = k

lemma isExactExAnteBoundedUnbiased_iff (E : ExAnteEstimator n m) (k : ℝ)
    (G : PMF (Fin n × Fin m) → ℝ) :
    IsExactExAnteBoundedUnbiased E k G ↔
      ∀ F : PMF (Fin n × Fin m),
        Integrable E.eval (iidStreamMeasure F) ∧
        Integrable (fun ω ↦ (E.stoppingTime ω : ℝ)) (iidStreamMeasure F) ∧
        exAnteExpectation E F = G F ∧
        exAnteExpectedSamples E F = k :=
  by rfl

lemma IsExactExAnteBoundedUnbiased.toBounded {E : ExAnteEstimator n m} {k : ℝ}
    {G : PMF (Fin n × Fin m) → ℝ} (h : IsExactExAnteBoundedUnbiased E k G) :
    IsExAnteBoundedUnbiased E k G := fun F ↦
  let ⟨h1, h2, h3, h4⟩ := h F
  ⟨h1, h2, h3, h4.le⟩

lemma IsExAnteBoundedUnbiased.mono {E : ExAnteEstimator n m} {k k' : ℝ}
    {G : PMF (Fin n × Fin m) → ℝ} (h : IsExAnteBoundedUnbiased E k G) (hk : k ≤ k') :
    IsExAnteBoundedUnbiased E k' G := fun F ↦
  let ⟨h1, h2, h3, h4⟩ := h F
  ⟨h1, h2, h3, h4.trans hk⟩

private lemma nonempty_of_pmf (F : PMF (Fin n × Fin m)) : Nonempty (Fin n × Fin m) := by
  by_contra hne
  have : IsEmpty (Fin n × Fin m) := not_nonempty_iff.mp hne
  have h1 := F.tsum_coe
  simp [tsum_empty] at h1

lemma ExAnteEstimator.stoppingTime_eq_of_prefix_eq (E : ExAnteEstimator n m) {N : ℕ}
    (hN : ∀ ω, E.stoppingTime ω ≤ N) {ω ω' : ℕ → Fin n × Fin m}
    (h : ∀ i : Fin N, ω i.1 = ω' i.1) :
    E.stoppingTime ω = E.stoppingTime ω' :=
  ((E.causal (E.stoppingTime ω) ω ω' fun i ↦ h ⟨i.1, lt_of_lt_of_le i.2 (hN ω)⟩).mp rfl).symm

lemma ExAnteEstimator.eval_eq_of_prefix_eq (E : ExAnteEstimator n m) {N : ℕ}
    (hN : ∀ ω, E.stoppingTime ω ≤ N) {ω ω' : ℕ → Fin n × Fin m}
    (h : ∀ i : Fin N, ω i.1 = ω' i.1) :
    E.eval ω = E.eval ω' := by
  have hT : E.stoppingTime ω = E.stoppingTime ω' := E.stoppingTime_eq_of_prefix_eq hN h
  have ht : E.stoppingTime ω ≤ N := hN ω
  simp only [ExAnteEstimator.eval_apply]
  generalize E.stoppingTime ω = t₁ at hT ht ⊢
  subst hT
  congr 1
  funext i
  exact h ⟨i.1, lt_of_lt_of_le i.2 ht⟩

lemma ExAnteEstimator.integrable_stoppingTime_of_bounded (E : ExAnteEstimator n m) {N : ℕ}
    (hN : ∀ ω, E.stoppingTime ω ≤ N) (F : PMF (Fin n × Fin m)) :
    Integrable (fun ω ↦ (E.stoppingTime ω : ℝ)) (iidStreamMeasure F) := by
  refine Integrable.of_bound E.measurable_stoppingTime_real.aestronglyMeasurable (N : ℝ)
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast hN ω

lemma ExAnteEstimator.integrable_eval_of_bounded (E : ExAnteEstimator n m) {N : ℕ}
    (hN : ∀ ω, E.stoppingTime ω ≤ N) (F : PMF (Fin n × Fin m)) :
    Integrable E.eval (iidStreamMeasure F) := by
  rcases nonempty_of_pmf F with ⟨d⟩
  let g : (Fin N → Fin n × Fin m) → ℝ :=
    fun seq ↦ E.eval (fun r ↦ if h : r < N then seq ⟨r, h⟩ else d)
  have hEq : E.eval = fun ω ↦ g (fun i : Fin N ↦ ω i.1) := by
    ext ω
    exact E.eval_eq_of_prefix_eq hN fun i ↦ by simp [i.2]
  rw [hEq]
  exact integrable_prefix_iidStreamMeasure N F g

lemma ExAnteEstimator.integrable_eval_sq_of_bounded (E : ExAnteEstimator n m) {N : ℕ}
    (hN : ∀ ω, E.stoppingTime ω ≤ N) (F : PMF (Fin n × Fin m)) :
    Integrable (fun ω ↦ (E.eval ω) ^ 2) (iidStreamMeasure F) := by
  rcases nonempty_of_pmf F with ⟨d⟩
  let g : (Fin N → Fin n × Fin m) → ℝ :=
    fun seq ↦ (E.eval (fun r ↦ if h : r < N then seq ⟨r, h⟩ else d)) ^ 2
  have hEq : (fun ω ↦ (E.eval ω) ^ 2) = fun ω ↦ g (fun i : Fin N ↦ ω i.1) := by
    ext ω
    dsimp [g]
    congr 1
    exact E.eval_eq_of_prefix_eq hN fun i ↦ by simp [i.2]
  rw [hEq]
  exact integrable_prefix_iidStreamMeasure N F g

end ExAnteEstimators

/-! ### Randomized Ex-Ante Estimators -/

section RandomizedExAnte

variable {n m : ℕ}

/-- A randomized ex-ante estimator chooses an `ExAnteEstimator` according to an independent
randomization measure `coin` on `Ω`. -/
structure RandExAnteEstimator (n m : ℕ) (Ω : Type*) [MeasurableSpace Ω] where
  /-- Probability distribution over external randomness. -/
  coin : Measure Ω
  /-- The external randomness measure is a probability measure. -/
  [isProb : IsProbabilityMeasure coin]
  /-- Family of causal ex-ante estimators indexed by the external coin outcome. -/
  estimator : Ω → ExAnteEstimator n m
  /-- Joint measurability of the stopping time. -/
  measurable_stop :
    Measurable (fun p : Ω × (ℕ → Fin n × Fin m) ↦ (estimator p.1).stoppingTime p.2)
  /-- Joint measurability of the payoff evaluation. -/
  measurable_eval :
    Measurable (fun p : Ω × (ℕ → Fin n × Fin m) ↦ (estimator p.1).eval p.2)

scoped instance instIsProbabilityMeasureCoin {Ω : Type*} [MeasurableSpace Ω]
    (R : RandExAnteEstimator n m Ω) : IsProbabilityMeasure R.coin :=
  R.isProb

/-- Expected number of samples of a randomized ex-ante estimator under `F`. -/
def randExAnteExpectedSamples {Ω : Type*} [MeasurableSpace Ω]
    (R : RandExAnteEstimator n m Ω) (F : PMF (Fin n × Fin m)) : ℝ :=
  ∫ p, ((R.estimator p.1).stoppingTime p.2 : ℝ) ∂(R.coin.prod (iidStreamMeasure F))

lemma randExAnteExpectedSamples_def {Ω : Type*} [MeasurableSpace Ω]
    (R : RandExAnteEstimator n m Ω) (F : PMF (Fin n × Fin m)) :
    randExAnteExpectedSamples R F =
      ∫ p, ((R.estimator p.1).stoppingTime p.2 : ℝ) ∂(R.coin.prod (iidStreamMeasure F)) :=
  by rfl

/-- Expected payoff of a randomized ex-ante estimator under `F`. -/
def randExAnteExpectation {Ω : Type*} [MeasurableSpace Ω]
    (R : RandExAnteEstimator n m Ω) (F : PMF (Fin n × Fin m)) : ℝ :=
  ∫ p, (R.estimator p.1).eval p.2 ∂(R.coin.prod (iidStreamMeasure F))

lemma randExAnteExpectation_def {Ω : Type*} [MeasurableSpace Ω]
    (R : RandExAnteEstimator n m Ω) (F : PMF (Fin n × Fin m)) :
    randExAnteExpectation R F =
      ∫ p, (R.estimator p.1).eval p.2 ∂(R.coin.prod (iidStreamMeasure F)) :=
  by rfl

/-- Variance of the payoff of a randomized ex-ante estimator under `F`. -/
def randExAnteVariance {Ω : Type*} [MeasurableSpace Ω]
    (R : RandExAnteEstimator n m Ω) (F : PMF (Fin n × Fin m)) : ℝ :=
  ∫ p, ((R.estimator p.1).eval p.2 - randExAnteExpectation R F) ^ 2
    ∂(R.coin.prod (iidStreamMeasure F))

lemma randExAnteVariance_def {Ω : Type*} [MeasurableSpace Ω]
    (R : RandExAnteEstimator n m Ω) (F : PMF (Fin n × Fin m)) :
    randExAnteVariance R F =
      ∫ p, ((R.estimator p.1).eval p.2 - randExAnteExpectation R F) ^ 2
        ∂(R.coin.prod (iidStreamMeasure F)) :=
  by rfl

lemma randExAnteVariance_nonneg {Ω : Type*} [MeasurableSpace Ω]
    (R : RandExAnteEstimator n m Ω) (F : PMF (Fin n × Fin m)) :
    0 ≤ randExAnteVariance R F := by
  rw [randExAnteVariance_def R F]
  exact integral_nonneg fun _ ↦ sq_nonneg _

/-- Predicate for a randomized ex-ante `k`-sample unbiased estimator of `G`. -/
def IsRandExAnteBoundedUnbiased {Ω : Type*} [MeasurableSpace Ω]
    (R : RandExAnteEstimator n m Ω) (k : ℝ) (G : PMF (Fin n × Fin m) → ℝ) : Prop :=
  ∀ F : PMF (Fin n × Fin m),
    Integrable (fun p ↦ (R.estimator p.1).eval p.2) (R.coin.prod (iidStreamMeasure F)) ∧
    Integrable (fun p ↦ ((R.estimator p.1).stoppingTime p.2 : ℝ))
      (R.coin.prod (iidStreamMeasure F)) ∧
    randExAnteExpectation R F = G F ∧
    randExAnteExpectedSamples R F ≤ k

lemma isRandExAnteBoundedUnbiased_iff {Ω : Type*} [MeasurableSpace Ω]
    (R : RandExAnteEstimator n m Ω) (k : ℝ) (G : PMF (Fin n × Fin m) → ℝ) :
    IsRandExAnteBoundedUnbiased R k G ↔
      ∀ F : PMF (Fin n × Fin m),
        Integrable (fun p ↦ (R.estimator p.1).eval p.2) (R.coin.prod (iidStreamMeasure F)) ∧
        Integrable (fun p ↦ ((R.estimator p.1).stoppingTime p.2 : ℝ))
          (R.coin.prod (iidStreamMeasure F)) ∧
        randExAnteExpectation R F = G F ∧
        randExAnteExpectedSamples R F ≤ k :=
  by rfl

/-- Conditional Fubini formula for expected sample count of a randomized ex-ante estimator. -/
theorem randExAnteExpectedSamples_eq_integral {Ω : Type*} [MeasurableSpace Ω]
    (R : RandExAnteEstimator n m Ω) (F : PMF (Fin n × Fin m))
    (hint : Integrable (fun p ↦ ((R.estimator p.1).stoppingTime p.2 : ℝ))
      (R.coin.prod (iidStreamMeasure F))) :
    randExAnteExpectedSamples R F =
      ∫ a, exAnteExpectedSamples (R.estimator a) F ∂R.coin := by
  rw [randExAnteExpectedSamples_def R F, integral_prod _ hint]
  rfl

/-- Conditional Fubini formula for expected payoff of a randomized ex-ante estimator. -/
theorem randExAnteExpectation_eq_integral {Ω : Type*} [MeasurableSpace Ω]
    (R : RandExAnteEstimator n m Ω) (F : PMF (Fin n × Fin m))
    (hint : Integrable (fun p ↦ (R.estimator p.1).eval p.2)
      (R.coin.prod (iidStreamMeasure F))) :
    randExAnteExpectation R F =
      ∫ a, exAnteExpectation (R.estimator a) F ∂R.coin := by
  rw [randExAnteExpectation_def R F, integral_prod _ hint]
  rfl

/-- Conditional Fubini formula for variance of a randomized ex-ante estimator. -/
theorem randExAnteVariance_eq_integral {Ω : Type*} [MeasurableSpace Ω]
    (R : RandExAnteEstimator n m Ω) (F : PMF (Fin n × Fin m))
    (hint : Integrable (fun p ↦ ((R.estimator p.1).eval p.2 - randExAnteExpectation R F) ^ 2)
      (R.coin.prod (iidStreamMeasure F))) :
    randExAnteVariance R F =
      ∫ a, (∫ ω, ((R.estimator a).eval ω - randExAnteExpectation R F) ^ 2
        ∂iidStreamMeasure F) ∂R.coin := by
  rw [randExAnteVariance_def R F, integral_prod _ hint]

/-- Embed a deterministic `ExAnteEstimator` as a `RandExAnteEstimator` on `PUnit`. -/
def ExAnteEstimator.toRand (E : ExAnteEstimator n m) : RandExAnteEstimator n m PUnit where
  coin := Measure.dirac PUnit.unit
  estimator := fun _ ↦ E
  measurable_stop := E.measurable_stoppingTime.comp measurable_snd
  measurable_eval := E.measurable_eval.comp measurable_snd

@[simp]
lemma randExAnteExpectedSamples_toRand (E : ExAnteEstimator n m) (F : PMF (Fin n × Fin m)) :
    randExAnteExpectedSamples E.toRand F = exAnteExpectedSamples E F := by
  rw [randExAnteExpectedSamples_def, exAnteExpectedSamples_def]
  change ∫ p, (E.stoppingTime p.2 : ℝ) ∂((Measure.dirac PUnit.unit).prod (iidStreamMeasure F)) = _
  rw [Measure.dirac_prod]
  exact integral_map measurable_prodMk_left.aemeasurable
    (f := fun p : PUnit × (ℕ → Fin n × Fin m) ↦ (E.stoppingTime p.2 : ℝ))
    (E.measurable_stoppingTime_real.comp measurable_snd).aestronglyMeasurable

@[simp]
lemma randExAnteExpectation_toRand (E : ExAnteEstimator n m) (F : PMF (Fin n × Fin m)) :
    randExAnteExpectation E.toRand F = exAnteExpectation E F := by
  rw [randExAnteExpectation_def, exAnteExpectation_def]
  change ∫ p, E.eval p.2 ∂((Measure.dirac PUnit.unit).prod (iidStreamMeasure F)) = _
  rw [Measure.dirac_prod]
  exact integral_map measurable_prodMk_left.aemeasurable
    (f := fun p : PUnit × (ℕ → Fin n × Fin m) ↦ E.eval p.2)
    (E.measurable_eval.comp measurable_snd).aestronglyMeasurable

@[simp]
lemma randExAnteVariance_toRand (E : ExAnteEstimator n m) (F : PMF (Fin n × Fin m)) :
    randExAnteVariance E.toRand F = exAnteVariance E F := by
  rw [randExAnteVariance_def, randExAnteExpectation_toRand, exAnteVariance_def]
  change ∫ p, (E.eval p.2 - exAnteExpectation E F) ^ 2
    ∂((Measure.dirac PUnit.unit).prod (iidStreamMeasure F)) = _
  rw [Measure.dirac_prod]
  have hm :
      Measurable (fun p : PUnit × (ℕ → Fin n × Fin m) ↦
        (E.eval p.2 - exAnteExpectation E F) ^ 2) :=
    ((E.measurable_eval.comp measurable_snd).sub measurable_const).pow_const 2
  exact integral_map measurable_prodMk_left.aemeasurable
    (f := fun p : PUnit × (ℕ → Fin n × Fin m) ↦ (E.eval p.2 - exAnteExpectation E F) ^ 2)
    hm.aestronglyMeasurable

lemma isRandExAnteBoundedUnbiased_toRand_iff (E : ExAnteEstimator n m) (k : ℝ)
    (G : PMF (Fin n × Fin m) → ℝ) :
    IsRandExAnteBoundedUnbiased E.toRand k G ↔ IsExAnteBoundedUnbiased E k G := by
  refine forall_congr' fun F ↦ ?_
  have heval :
      Integrable (fun p : PUnit × (ℕ → Fin n × Fin m) ↦ E.eval p.2)
        ((Measure.dirac PUnit.unit).prod (iidStreamMeasure F)) ↔
      Integrable E.eval (iidStreamMeasure F) := by
    rw [Measure.dirac_prod]
    exact integrable_map_measure
      (g := fun p : PUnit × (ℕ → Fin n × Fin m) ↦ E.eval p.2)
      (E.measurable_eval.comp measurable_snd).aestronglyMeasurable
      measurable_prodMk_left.aemeasurable
  have hstop :
      Integrable (fun p : PUnit × (ℕ → Fin n × Fin m) ↦ (E.stoppingTime p.2 : ℝ))
        ((Measure.dirac PUnit.unit).prod (iidStreamMeasure F)) ↔
      Integrable (fun ω ↦ (E.stoppingTime ω : ℝ)) (iidStreamMeasure F) := by
    rw [Measure.dirac_prod]
    exact integrable_map_measure
      (g := fun p : PUnit × (ℕ → Fin n × Fin m) ↦ (E.stoppingTime p.2 : ℝ))
      (E.measurable_stoppingTime_real.comp measurable_snd).aestronglyMeasurable
      measurable_prodMk_left.aemeasurable
  simp only [randExAnteExpectation_toRand, randExAnteExpectedSamples_toRand]
  change (Integrable (fun p : PUnit × (ℕ → Fin n × Fin m) ↦ E.eval p.2)
      ((Measure.dirac PUnit.unit).prod (iidStreamMeasure F)) ∧
    Integrable (fun p : PUnit × (ℕ → Fin n × Fin m) ↦ (E.stoppingTime p.2 : ℝ))
      ((Measure.dirac PUnit.unit).prod (iidStreamMeasure F)) ∧
    exAnteExpectation E F = G F ∧ exAnteExpectedSamples E F ≤ k) ↔ _
  rw [heval, hstop]

/-- Finite discrete randomized mixture of ex-ante estimators over a `PMF Ω`. -/
def RandExAnteEstimator.ofPMF {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] (coin : PMF Ω) (estimator : Ω → ExAnteEstimator n m) :
    RandExAnteEstimator n m Ω where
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

private lemma integrable_prod_pmf_of_forall {Ω α : Type*} [Finite Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] [MeasurableSpace α] (coin : PMF Ω) (μ : Measure α)
    [IsFiniteMeasure μ] {f : Ω × α → ℝ}
    (hm : Measurable f) (hf : ∀ a : Ω, Integrable (fun x ↦ f (a, x)) μ) :
    Integrable f (coin.toMeasure.prod μ) :=
  (integrable_prod_iff hm.aestronglyMeasurable).mpr
    ⟨Filter.Eventually.of_forall hf, Integrable.of_finite⟩

private lemma integral_pmf_fintype {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] (coin : PMF Ω) (g : Ω → ℝ) :
    ∫ a, g a ∂coin.toMeasure = ∑ a : Ω, (coin a).toReal * g a := by
  rw [MeasureTheory.integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [smul_eq_mul, Measure.real_def,
    PMF.toMeasure_apply_singleton coin a MeasurableSet.of_discrete]

theorem integrable_stop_ofPMF {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] (coin : PMF Ω) (estimator : Ω → ExAnteEstimator n m)
    (F : PMF (Fin n × Fin m))
    (h : ∀ a : Ω, Integrable (fun ω ↦ ((estimator a).stoppingTime ω : ℝ)) (iidStreamMeasure F)) :
    Integrable (fun p ↦ (((RandExAnteEstimator.ofPMF coin estimator).estimator p.1).stoppingTime p.2
        : ℝ))
      ((RandExAnteEstimator.ofPMF coin estimator).coin.prod (iidStreamMeasure F)) :=
  integrable_prod_pmf_of_forall coin (iidStreamMeasure F)
    (Measurable.of_discrete.comp (RandExAnteEstimator.ofPMF coin estimator).measurable_stop) h

theorem integrable_eval_ofPMF {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] (coin : PMF Ω) (estimator : Ω → ExAnteEstimator n m)
    (F : PMF (Fin n × Fin m))
    (h : ∀ a : Ω, Integrable (estimator a).eval (iidStreamMeasure F)) :
    Integrable (fun p ↦ ((RandExAnteEstimator.ofPMF coin estimator).estimator p.1).eval p.2)
      ((RandExAnteEstimator.ofPMF coin estimator).coin.prod (iidStreamMeasure F)) :=
  integrable_prod_pmf_of_forall coin (iidStreamMeasure F)
    (RandExAnteEstimator.ofPMF coin estimator).measurable_eval h

theorem randExAnteExpectedSamples_ofPMF {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] (coin : PMF Ω) (estimator : Ω → ExAnteEstimator n m)
    (F : PMF (Fin n × Fin m))
    (h : ∀ a : Ω, Integrable (fun ω ↦ ((estimator a).stoppingTime ω : ℝ)) (iidStreamMeasure F)) :
    randExAnteExpectedSamples (RandExAnteEstimator.ofPMF coin estimator) F =
      ∑ a : Ω, (coin a).toReal * exAnteExpectedSamples (estimator a) F := by
  rw [randExAnteExpectedSamples_eq_integral _ F (integrable_stop_ofPMF coin estimator F h)]
  exact integral_pmf_fintype coin fun a ↦ exAnteExpectedSamples (estimator a) F

theorem randExAnteExpectation_ofPMF {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] (coin : PMF Ω) (estimator : Ω → ExAnteEstimator n m)
    (F : PMF (Fin n × Fin m))
    (h : ∀ a : Ω, Integrable (estimator a).eval (iidStreamMeasure F)) :
    randExAnteExpectation (RandExAnteEstimator.ofPMF coin estimator) F =
      ∑ a : Ω, (coin a).toReal * exAnteExpectation (estimator a) F := by
  rw [randExAnteExpectation_eq_integral _ F (integrable_eval_ofPMF coin estimator F h)]
  exact integral_pmf_fintype coin fun a ↦ exAnteExpectation (estimator a) F

theorem randExAnteVariance_ofPMF {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] (coin : PMF Ω) (estimator : Ω → ExAnteEstimator n m)
    (F : PMF (Fin n × Fin m))
    (hsq : ∀ a : Ω, Integrable (fun ω ↦
      ((estimator a).eval ω - randExAnteExpectation (RandExAnteEstimator.ofPMF coin estimator) F)
        ^ 2) (iidStreamMeasure F)) :
    randExAnteVariance (RandExAnteEstimator.ofPMF coin estimator) F =
      ∑ a : Ω, (coin a).toReal *
        ∫ ω, ((estimator a).eval ω -
          randExAnteExpectation (RandExAnteEstimator.ofPMF coin estimator) F) ^ 2
          ∂iidStreamMeasure F := by
  set R := RandExAnteEstimator.ofPMF coin estimator
  have hm : Measurable (fun p : Ω × (ℕ → Fin n × Fin m) ↦
      ((R.estimator p.1).eval p.2 - randExAnteExpectation R F) ^ 2) :=
    (R.measurable_eval.sub measurable_const).pow_const 2
  have hint : Integrable (fun p ↦ ((R.estimator p.1).eval p.2 - randExAnteExpectation R F) ^ 2)
      (R.coin.prod (iidStreamMeasure F)) :=
    integrable_prod_pmf_of_forall coin (iidStreamMeasure F) hm hsq
  rw [randExAnteVariance_eq_integral R F hint]
  exact integral_pmf_fintype coin fun a ↦
    ∫ ω, ((estimator a).eval ω - randExAnteExpectation R F) ^ 2 ∂iidStreamMeasure F

private def boolPMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b ↦ ENNReal.ofReal (if b then p else 1 - p)) (by
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true]
    rw [← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1)]
    simp)

private lemma boolPMF_true_toReal (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (boolPMF p hp0 hp1 true).toReal = p := by
  change (ENNReal.ofReal p).toReal = p
  exact ENNReal.toReal_ofReal hp0

private lemma boolPMF_false_toReal (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (boolPMF p hp0 hp1 false).toReal = 1 - p := by
  change (ENNReal.ofReal (1 - p)).toReal = 1 - p
  exact ENNReal.toReal_ofReal (sub_nonneg.mpr hp1)

/-- Two-branch mixture of ex-ante estimators: runs `E₁` with probability `p` (`true`) and `E₂`
with probability `1 - p` (`false`). -/
def RandExAnteEstimator.mixBool (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (E₁ E₂ : ExAnteEstimator n m) : RandExAnteEstimator n m Bool :=
  RandExAnteEstimator.ofPMF (boolPMF p hp0 hp1) (fun b ↦ if b then E₁ else E₂)

theorem integrable_stop_mixBool (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (E₁ E₂ : ExAnteEstimator n m) (F : PMF (Fin n × Fin m))
    (h₁ : Integrable (fun ω ↦ (E₁.stoppingTime ω : ℝ)) (iidStreamMeasure F))
    (h₂ : Integrable (fun ω ↦ (E₂.stoppingTime ω : ℝ)) (iidStreamMeasure F)) :
    Integrable (fun q ↦ (((RandExAnteEstimator.mixBool p hp0 hp1 E₁ E₂).estimator q.1).stoppingTime
        q.2 : ℝ))
      ((RandExAnteEstimator.mixBool p hp0 hp1 E₁ E₂).coin.prod (iidStreamMeasure F)) :=
  integrable_stop_ofPMF _ _ F fun b ↦ by cases b <;> simpa

theorem integrable_eval_mixBool (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (E₁ E₂ : ExAnteEstimator n m) (F : PMF (Fin n × Fin m))
    (h₁ : Integrable E₁.eval (iidStreamMeasure F))
    (h₂ : Integrable E₂.eval (iidStreamMeasure F)) :
    Integrable (fun q ↦ ((RandExAnteEstimator.mixBool p hp0 hp1 E₁ E₂).estimator q.1).eval q.2)
      ((RandExAnteEstimator.mixBool p hp0 hp1 E₁ E₂).coin.prod (iidStreamMeasure F)) :=
  integrable_eval_ofPMF _ _ F fun b ↦ by cases b <;> simpa

theorem randExAnteExpectedSamples_mixBool (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (E₁ E₂ : ExAnteEstimator n m) (F : PMF (Fin n × Fin m))
    (h₁ : Integrable (fun ω ↦ (E₁.stoppingTime ω : ℝ)) (iidStreamMeasure F))
    (h₂ : Integrable (fun ω ↦ (E₂.stoppingTime ω : ℝ)) (iidStreamMeasure F)) :
    randExAnteExpectedSamples (RandExAnteEstimator.mixBool p hp0 hp1 E₁ E₂) F =
      p * exAnteExpectedSamples E₁ F + (1 - p) * exAnteExpectedSamples E₂ F := by
  rw [RandExAnteEstimator.mixBool, randExAnteExpectedSamples_ofPMF]
  · rw [Fintype.sum_bool, boolPMF_true_toReal, boolPMF_false_toReal]
    simp
  · intro b; cases b <;> simpa

theorem randExAnteExpectation_mixBool (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (E₁ E₂ : ExAnteEstimator n m) (F : PMF (Fin n × Fin m))
    (h₁ : Integrable E₁.eval (iidStreamMeasure F))
    (h₂ : Integrable E₂.eval (iidStreamMeasure F)) :
    randExAnteExpectation (RandExAnteEstimator.mixBool p hp0 hp1 E₁ E₂) F =
      p * exAnteExpectation E₁ F + (1 - p) * exAnteExpectation E₂ F := by
  rw [RandExAnteEstimator.mixBool, randExAnteExpectation_ofPMF]
  · rw [Fintype.sum_bool, boolPMF_true_toReal, boolPMF_false_toReal]
    simp
  · intro b; cases b <;> simpa

theorem randExAnteVariance_mixBool (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (E₁ E₂ : ExAnteEstimator n m) (F : PMF (Fin n × Fin m))
    (h₁ : Integrable (fun ω ↦
      (E₁.eval ω - randExAnteExpectation (RandExAnteEstimator.mixBool p hp0 hp1 E₁ E₂) F) ^ 2)
      (iidStreamMeasure F))
    (h₂ : Integrable (fun ω ↦
      (E₂.eval ω - randExAnteExpectation (RandExAnteEstimator.mixBool p hp0 hp1 E₁ E₂) F) ^ 2)
      (iidStreamMeasure F)) :
    randExAnteVariance (RandExAnteEstimator.mixBool p hp0 hp1 E₁ E₂) F =
      p * (∫ ω, (E₁.eval ω -
          randExAnteExpectation (RandExAnteEstimator.mixBool p hp0 hp1 E₁ E₂) F) ^ 2
        ∂iidStreamMeasure F) +
      (1 - p) * (∫ ω, (E₂.eval ω -
          randExAnteExpectation (RandExAnteEstimator.mixBool p hp0 hp1 E₁ E₂) F) ^ 2
        ∂iidStreamMeasure F) := by
  rw [RandExAnteEstimator.mixBool, randExAnteVariance_ofPMF]
  · rw [Fintype.sum_bool, boolPMF_true_toReal, boolPMF_false_toReal]
    simp
  · intro b; cases b <;> simpa [RandExAnteEstimator.mixBool]

theorem randExAnteVariance_mixBool_of_eq_mean (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (E₁ E₂ : ExAnteEstimator n m) (F : PMF (Fin n × Fin m))
    (h₁ : Integrable E₁.eval (iidStreamMeasure F))
    (h₂ : Integrable E₂.eval (iidStreamMeasure F))
    (hv₁ : Integrable (fun ω ↦ (E₁.eval ω - exAnteExpectation E₁ F) ^ 2) (iidStreamMeasure F))
    (hv₂ : Integrable (fun ω ↦ (E₂.eval ω - exAnteExpectation E₂ F) ^ 2) (iidStreamMeasure F))
    (hmean : exAnteExpectation E₁ F = exAnteExpectation E₂ F) :
    randExAnteVariance (RandExAnteEstimator.mixBool p hp0 hp1 E₁ E₂) F =
      p * exAnteVariance E₁ F + (1 - p) * exAnteVariance E₂ F := by
  have hE :
      randExAnteExpectation (RandExAnteEstimator.mixBool p hp0 hp1 E₁ E₂) F =
        exAnteExpectation E₁ F := by
    rw [randExAnteExpectation_mixBool p hp0 hp1 E₁ E₂ F h₁ h₂, ← hmean]
    ring
  rw [randExAnteVariance_mixBool p hp0 hp1 E₁ E₂ F (by rwa [hE]) (by rwa [hE, hmean]), hE,
    exAnteVariance_def, exAnteVariance_def, ← hmean]

end RandomizedExAnte

/-! ### Fixed-Sample Estimator Embedding -/

section FixedSampleEmbedding

variable {n m : ℕ}

/-- Embed a fixed `k`-sample estimator `g` as a causal ex-ante estimator with constant stopping
time `k` (`arxiv-main.tex:665`). -/
def ExAnteEstimator.ofFixedSample (k : ℕ) (g : (Fin k → Fin n × Fin m) → ℝ) :
    ExAnteEstimator n m where
  stoppingTime := fun _ ↦ k
  causal := fun _ _ _ _ ↦ Iff.rfl
  payoff := fun t seq ↦ if h : t = k then g (seq ∘ Fin.cast h.symm) else 0

@[simp]
lemma ExAnteEstimator.stoppingTime_ofFixedSample (k : ℕ) (g : (Fin k → Fin n × Fin m) → ℝ)
    (ω : ℕ → Fin n × Fin m) :
    (ExAnteEstimator.ofFixedSample k g).stoppingTime ω = k :=
  (rfl)

@[simp]
lemma ExAnteEstimator.eval_ofFixedSample (k : ℕ) (g : (Fin k → Fin n × Fin m) → ℝ)
    (ω : ℕ → Fin n × Fin m) :
    (ExAnteEstimator.ofFixedSample k g).eval ω = g (fun i ↦ ω i.1) := by
  simp [ExAnteEstimator.eval_apply, ExAnteEstimator.ofFixedSample]

lemma ExAnteEstimator.integrable_stoppingTime_ofFixedSample (k : ℕ)
    (g : (Fin k → Fin n × Fin m) → ℝ) (F : PMF (Fin n × Fin m)) :
    Integrable (fun ω ↦ ((ExAnteEstimator.ofFixedSample k g).stoppingTime ω : ℝ))
      (iidStreamMeasure F) := by
  simp only [ExAnteEstimator.stoppingTime_ofFixedSample]
  exact integrable_const (k : ℝ)

lemma ExAnteEstimator.integrable_eval_ofFixedSample (k : ℕ)
    (g : (Fin k → Fin n × Fin m) → ℝ) (F : PMF (Fin n × Fin m)) :
    Integrable (ExAnteEstimator.ofFixedSample k g).eval (iidStreamMeasure F) := by
  have hEq : (ExAnteEstimator.ofFixedSample k g).eval = fun ω ↦ g (fun i : Fin k ↦ ω i.1) := by
    ext ω
    exact ExAnteEstimator.eval_ofFixedSample k g ω
  rw [hEq]
  exact integrable_prefix_iidStreamMeasure k F g

/-- A fixed `k`-sample estimator takes exactly `k` samples in expectation. -/
theorem exAnteExpectedSamples_ofFixedSample (k : ℕ) (g : (Fin k → Fin n × Fin m) → ℝ)
    (F : PMF (Fin n × Fin m)) :
    exAnteExpectedSamples (ExAnteEstimator.ofFixedSample k g) F = (k : ℝ) := by
  rw [exAnteExpectedSamples_def]
  simp only [ExAnteEstimator.stoppingTime_ofFixedSample, integral_const, probReal_univ,
    smul_eq_mul, one_mul]

/-- The ex-ante expectation of a fixed-sample estimator agrees with `sampleExpectation`. -/
theorem exAnteExpectation_ofFixedSample (k : ℕ) (g : (Fin k → Fin n × Fin m) → ℝ)
    (F : PMF (Fin n × Fin m)) :
    exAnteExpectation (ExAnteEstimator.ofFixedSample k g) F = sampleExpectation k F g := by
  rw [exAnteExpectation_def]
  simp only [ExAnteEstimator.eval_ofFixedSample]
  exact integral_prefix_iidStreamMeasure k F g

/-- Every fixed `k`-sample unbiased estimator is an exact ex-ante `k`-sample unbiased estimator. -/
theorem isExactExAnteBoundedUnbiased_ofFixedSample {k : ℕ} {g : (Fin k → Fin n × Fin m) → ℝ}
    {G : PMF (Fin n × Fin m) → ℝ} (hg : IsUnbiasedEstimator g G) :
    IsExactExAnteBoundedUnbiased (ExAnteEstimator.ofFixedSample k g) k G := by
  intro F
  refine ⟨ExAnteEstimator.integrable_eval_ofFixedSample k g F,
    ExAnteEstimator.integrable_stoppingTime_ofFixedSample k g F, ?_,
    exAnteExpectedSamples_ofFixedSample k g F⟩
  rw [exAnteExpectation_ofFixedSample, (isUnbiasedEstimator_iff g G).mp hg F]

/-- Every fixed `k`-sample unbiased estimator is an ex-ante `k`-sample unbiased estimator. -/
theorem isExAnteBoundedUnbiased_ofFixedSample {k : ℕ} {g : (Fin k → Fin n × Fin m) → ℝ}
    {G : PMF (Fin n × Fin m) → ℝ} (hg : IsUnbiasedEstimator g G) :
    IsExAnteBoundedUnbiased (ExAnteEstimator.ofFixedSample k g) k G :=
  (isExactExAnteBoundedUnbiased_ofFixedSample hg).toBounded

/-- The ex-ante variance of a fixed-sample estimator equals its finite-sample variance. -/
theorem exAnteVariance_ofFixedSample (k : ℕ) (g : (Fin k → Fin n × Fin m) → ℝ)
    (F : PMF (Fin n × Fin m)) :
    exAnteVariance (ExAnteEstimator.ofFixedSample k g) F =
      sampleExpectation k F (fun seq ↦ (g seq - sampleExpectation k F g) ^ 2) := by
  rw [exAnteVariance_def, exAnteExpectation_ofFixedSample]
  simp only [ExAnteEstimator.eval_ofFixedSample]
  exact integral_prefix_iidStreamMeasure k F (fun seq ↦ (g seq - sampleExpectation k F g) ^ 2)

end FixedSampleEmbedding

end

end Papers.arxiv_2608_16838
