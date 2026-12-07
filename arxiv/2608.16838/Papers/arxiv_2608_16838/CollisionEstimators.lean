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

public import Papers.arxiv_2608_16838.Defs
public import Papers.arxiv_2608_16838.Estimators
public import Papers.arxiv_2608_16838.ExAnteFramework
public import Papers.arxiv_2608_16838.ScoringRuleMI
public import PaperLib.Statistics.Estimation.ProperScore.Basic
public import PaperLib.Probability.MonteCarlo.DiscreteRejection.GeometricCost

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quadratic Collision Estimators and Log-Score Shannon Mutual Information

Section 4.3, Appendix E.2,
and Appendix F of Aznag, Bowers, Cummings, Hartline, vonAllmen, and
Waggoner, "Sample Complexity of Peer Prediction" (`arXiv:2608.16838v1`).

## Main declarations

* `quadraticScore`, `quadraticScore_eq_one_sub_two_mul_brier`,
  `isStrictlyProperScoringRule_quadraticScore`, `expectedScoringReward_quadraticScore`,
  `valueOfInfo_quadraticScore`: quadratic (Brier) scoring rule,
  strict propriety, expected reward $\|p\|_2^2$, and
  quadratic value of information.
* `IsCausalStoppingENat`, `AEExAnteEstimator`, `AEExAnteEstimator.eval`,
  `aeExAnteExpectedSamples`, `aeExAnteExpectation`, `IsAEExAnteBoundedUnbiased`,
  `ExAnteEstimator.toAE`, `geom_summable`: almost-surely finite causal stopping times taking
  values in `ℕ∞` and geometric summability helper.
* `collisionStoppingTime`, `collisionEstimator`, `rowSupportCard`, `rowSupportCard_le`,
  `collisionEstimator_ae_finite`, `aeExAnteExpectedSamples_collisionEstimator`,
  `aeExAnteExpectation_collisionEstimator`, `isAEExAnteBoundedUnbiased_collisionEstimator`:
  quadratic collision estimator, expected sample complexity
  `rowSupportCard F + 1 ≤ n + 1`, and
  unbiasedness for `valueOfInfo quadraticScore`.
* `fastCollisionStoppingTime`, `fastCollisionEstimator`, `fastCollisionEstimator_ae_finite`,
  `aeExAnteExpectedSamples_fastCollisionEstimator_eq`,
  `aeExAnteExpectedSamples_fastCollisionEstimator_le`,
  `aeExAnteExpectation_fastCollisionEstimator`,
  `isAEExAnteBoundedUnbiased_fastCollisionEstimator`, `fastCollision_sequential_manipulation`:
  fast quadratic collision estimator, expected sample
  complexity `≤ 3`, unbiasedness, and sequential manipulation
  witness (`arxiv-main.tex:834-836`).
* `logScore`, `shannonColEntropy`, `shannonJointEntropy`, `shannonCondEntropy`,
  `classicalMutualInfo`, `shannonColEntropy_eq_pmfShannonEntropyReal`,
  `shannonJointEntropy_eq_pmfShannonEntropyReal`, `valueOfInfo_logScore_eq_classicalMutualInfo`,
  `classicalMutualInfo_eq_mutualInfo_toReal`, `classicalMutualInfo_transposePMF`,
  `isMutualInformation_classicalMutualInfo`: log scoring rule, classical Shannon mutual
  information, equivalence with `valueOfInfo logScore`, bridge to
  `InformationTheory.mutualInfo`, transpose
  symmetry, and full `IsMutualInformation` verification (`app-entropy.tex:46`).

## Source correspondence

* `arxiv-main.tex`: Section 4.3, and sequential manipulation example (`arxiv-main.tex:834-836`).
* `app-ex-ante-lemmas.tex`: Appendix E.2 (`Theorem 59` at lines 162–167, and omitted
  proofs of `Proposition 39` and `Proposition 41`).
* `app-entropy.tex`: Appendix F (`IsMutualInformation` verification).

All proofs rely solely on standard Lean axioms.
-/

noncomputable section

namespace Papers.arxiv_2608_16838

open scoped BigOperators ENNReal Matrix NNReal
open MeasureTheory PaperLib ProbabilityTheory

public section

/-! ### Quadratic Score and Quadratic Value of Information -/

section QuadraticScore

/-- The quadratic (Brier) scoring rule:
`quadraticScore p o = 1 - ∑ j, (1{j = o} - p j)^2`. -/
def quadraticScore {m : ℕ} (p : Fin m → ℝ) (o : Fin m) : ℝ :=
  1 - ∑ j : Fin m, ((if j = o then (1 : ℝ) else 0) - p j) ^ 2

lemma quadraticScore_def {m : ℕ} (p : Fin m → ℝ) (o : Fin m) :
    quadraticScore p o = 1 - ∑ j : Fin m, ((if j = o then (1 : ℝ) else 0) - p j) ^ 2 :=
  (rfl)

/-- Relation between `quadraticScore` and `Statistics.multiclassBrierLoss`:
`quadraticScore p o = 1 - 2 * Statistics.multiclassBrierLoss p o`. -/
theorem quadraticScore_eq_one_sub_two_mul_brier {m : ℕ} (p : Fin m → ℝ) (o : Fin m) :
    quadraticScore p o = 1 - 2 * Statistics.multiclassBrierLoss p o := by
  rw [quadraticScore_def, Statistics.multiclassBrierLoss_def]
  have hsum :
      (∑ j : Fin m, ((if j = o then (1 : ℝ) else 0) - p j) ^ 2) =
        ∑ j : Fin m, (p j - ProbabilityTheory.onehot o j) ^ 2 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [PaperLib.ProbabilityTheory.onehot_apply]
    ring
  rw [hsum]
  ring

/-- `quadraticScore` is a strictly proper scoring rule. -/
theorem isStrictlyProperScoringRule_quadraticScore (m : ℕ) :
    IsStrictlyProperScoringRule (quadraticScore (m := m)) := by
  rw [isStrictlyProperScoringRule_iff_isStrictlyProperLoss,
    Statistics.isStrictlyProperLoss_iff]
  have hbrier :=
    (Statistics.isStrictlyProperLoss_iff (Statistics.multiclassBrierLoss (𝒴 := Fin m))).mp
      Statistics.isStrictlyProperLoss_multiclassBrierLoss
  have hproper : Statistics.IsProperLoss (fun r (o : Fin m) ↦ -quadraticScore r o) := by
    rw [Statistics.isProperLoss_iff]
    intro p q hp hq
    simp only [Statistics.generalizedEntropy_def, Statistics.expectedScore_def,
      quadraticScore_eq_one_sub_two_mul_brier]
    have hle := hbrier.1.le_expectedScore hp hq
    simp only [Statistics.generalizedEntropy_def, Statistics.expectedScore_def] at hle
    have hsum1 : (∑ y : Fin m, q y * -(1 - 2 * Statistics.multiclassBrierLoss q y)) =
        2 * (∑ y : Fin m, q y * Statistics.multiclassBrierLoss q y) - 1 := by
      have hpt : ∀ y : Fin m,
          q y * -(1 - 2 * Statistics.multiclassBrierLoss q y) =
            2 * (q y * Statistics.multiclassBrierLoss q y) - q y := fun y ↦ by ring
      simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, hq.sum_eq_one]
    have hsum2 : (∑ y : Fin m, q y * -(1 - 2 * Statistics.multiclassBrierLoss p y)) =
        2 * (∑ y : Fin m, q y * Statistics.multiclassBrierLoss p y) - 1 := by
      have hpt : ∀ y : Fin m,
          q y * -(1 - 2 * Statistics.multiclassBrierLoss p y) =
            2 * (q y * Statistics.multiclassBrierLoss p y) - q y := fun y ↦ by ring
      simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, hq.sum_eq_one]
    linarith
  refine ⟨hproper, fun p q hp hq heq ↦ ?_⟩
  simp only [Statistics.generalizedEntropy_def, Statistics.expectedScore_def,
    quadraticScore_eq_one_sub_two_mul_brier] at heq
  have hsum1 : (∑ y : Fin m, q y * -(1 - 2 * Statistics.multiclassBrierLoss q y)) =
      2 * (∑ y : Fin m, q y * Statistics.multiclassBrierLoss q y) - 1 := by
    have hpt : ∀ y : Fin m,
        q y * -(1 - 2 * Statistics.multiclassBrierLoss q y) =
          2 * (q y * Statistics.multiclassBrierLoss q y) - q y := fun y ↦ by ring
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, hq.sum_eq_one]
  have hsum2 : (∑ y : Fin m, q y * -(1 - 2 * Statistics.multiclassBrierLoss p y)) =
      2 * (∑ y : Fin m, q y * Statistics.multiclassBrierLoss p y) - 1 := by
    have hpt : ∀ y : Fin m,
        q y * -(1 - 2 * Statistics.multiclassBrierLoss p y) =
          2 * (q y * Statistics.multiclassBrierLoss p y) - q y := fun y ↦ by ring
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, hq.sum_eq_one]
  have heq_brier :
      Statistics.expectedScore Statistics.multiclassBrierLoss p q =
        Statistics.generalizedEntropy Statistics.multiclassBrierLoss q := by
    simp only [Statistics.generalizedEntropy_def, Statistics.expectedScore_def]
    linarith
  exact hbrier.2 p q hp hq heq_brier

/-- Expected value of the quadratic score under true distribution `p`:
`expectedScoringReward quadraticScore p = ∑ j, p j ^ 2`. -/
theorem expectedScoringReward_quadraticScore {m : ℕ} {p : Fin m → ℝ}
    (hp : ∑ j : Fin m, p j = 1) :
    expectedScoringReward quadraticScore p = ∑ j : Fin m, p j ^ 2 := by
  rw [expectedScoringReward_def]
  have hpt : ∀ o : Fin m,
      p o * quadraticScore p o =
        p o * (1 - 2 * Statistics.multiclassBrierLoss p o) := fun o ↦ by
    rw [quadraticScore_eq_one_sub_two_mul_brier]
  simp_rw [hpt]
  have hsplit : (∑ o : Fin m, p o * (1 - 2 * Statistics.multiclassBrierLoss p o)) =
      (∑ o : Fin m, p o) -
        2 * Statistics.generalizedEntropy Statistics.multiclassBrierLoss p := by
    have hpt2 : ∀ o : Fin m,
        p o * (1 - 2 * Statistics.multiclassBrierLoss p o) =
          p o - 2 * (p o * Statistics.multiclassBrierLoss p o) := fun o ↦ by ring
    simp_rw [hpt2, Finset.sum_sub_distrib, ← Finset.mul_sum, Statistics.generalizedEntropy_def,
      Statistics.expectedScore_def]
  rw [hsplit, hp, Statistics.generalizedEntropy_multiclassBrierLoss hp]
  ring

/-- Quadratic score value of information (`arxiv-main.tex:786`): difference between expected
posterior quadratic reward and prior quadratic reward. -/
theorem valueOfInfo_quadraticScore {n m : ℕ} (F : PMF (Fin n × Fin m)) :
    valueOfInfo quadraticScore F =
      (∑ i : Fin n, (rowMarginal F i).toReal * ∑ j : Fin m, rowPosteriorVec F i j ^ 2) -
        ∑ j : Fin m, colPriorVec F j ^ 2 := by
  rw [valueOfInfo_eq_sub_expectedScoringReward]
  have hprior : expectedScoringReward quadraticScore (colPriorVec F) =
      ∑ j : Fin m, colPriorVec F j ^ 2 :=
    expectedScoringReward_quadraticScore (isProbDist_colPriorVec F).sum_eq_one
  have hpost : ∀ i : Fin n,
      expectedScoringReward quadraticScore (rowPosteriorVec F i) =
        ∑ j : Fin m, rowPosteriorVec F i j ^ 2 := fun i ↦
    expectedScoringReward_quadraticScore (isProbDist_rowPosteriorVec F i).sum_eq_one
  simp_rw [hpost, hprior]

end QuadraticScore

/-! ### Almost-Surely Finite Causal Stopping Times (`ENat`) -/

section AEExAnteFramework

variable {n m : ℕ}

/-- Causality for an `ℕ∞`-valued stopping time `T`: for every finite `t : ℕ`, whether `T ω = t`
depends only on the first `t` observed samples `ω 0, ..., ω (t - 1)`. -/
def IsCausalStoppingENat {n m : ℕ} (T : (ℕ → Fin n × Fin m) → ℕ∞) : Prop :=
  ∀ (t : ℕ) (ω ω' : ℕ → Fin n × Fin m), (∀ i : Fin t, ω i.1 = ω' i.1) → (T ω = t ↔ T ω' = t)

lemma isCausalStoppingENat_iff (T : (ℕ → Fin n × Fin m) → ℕ∞) :
    IsCausalStoppingENat T ↔
      ∀ (t : ℕ) (ω ω' : ℕ → Fin n × Fin m),
        (∀ i : Fin t, ω i.1 = ω' i.1) → (T ω = t ↔ T ω' = t) :=
  Iff.rfl

private lemma measurable_prefix_enat (k : ℕ) {α : Type*} [MeasurableSpace α] :
    Measurable (fun (ω : ℕ → α) (i : Fin k) ↦ ω i.1) :=
  Measurable.of_eval fun i ↦ measurable_pi_apply i.1

lemma IsCausalStoppingENat.measurableSet_eq {T : (ℕ → Fin n × Fin m) → ℕ∞}
    (hT : IsCausalStoppingENat T) (t : ℕ) :
    MeasurableSet {ω | T ω = (t : ℕ∞)} := by
  let S : Set (Fin t → Fin n × Fin m) :=
    {seq | ∃ ω, (fun i : Fin t ↦ ω i.1) = seq ∧ T ω = (t : ℕ∞)}
  have hpre : {ω | T ω = (t : ℕ∞)} = (fun ω (i : Fin t) ↦ ω i.1) ⁻¹' S := by
    ext ω
    exact ⟨fun h ↦ ⟨ω, rfl, h⟩,
      fun ⟨ω', hp, hT'⟩ ↦ (hT t ω ω' fun i ↦ (congr_fun hp i).symm).mpr hT'⟩
  rw [hpre]
  exact (measurable_prefix_enat t) MeasurableSet.of_discrete

lemma IsCausalStoppingENat.measurableSet_top {T : (ℕ → Fin n × Fin m) → ℕ∞}
    (hT : IsCausalStoppingENat T) :
    MeasurableSet {ω | T ω = ⊤} := by
  have hcomp : {ω : ℕ → Fin n × Fin m | T ω = ⊤} = (⋃ t : ℕ, {ω | T ω = (t : ℕ∞)})ᶜ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion, not_exists]
    cases h : T ω using ENat.recTopCoe with
    | top => simp
    | coe t =>
      simp only [Nat.cast_inj]
      exact ⟨fun htop ↦ absurd htop (ENat.natCast_ne_top t), fun hne ↦ absurd rfl (hne t)⟩
  rw [hcomp]
  exact (MeasurableSet.iUnion fun t ↦ hT.measurableSet_eq t).compl

lemma IsCausalStoppingENat.measurable {T : (ℕ → Fin n × Fin m) → ℕ∞}
    (hT : IsCausalStoppingENat T) : Measurable T := by
  classical
  intro s _
  have hpre : T ⁻¹' s =
      (⋃ t ∈ {t : ℕ | (t : ℕ∞) ∈ s}, {ω | T ω = (t : ℕ∞)}) ∪
        (if (⊤ : ℕ∞) ∈ s then {ω | T ω = ⊤} else ∅) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    by_cases htop : T ω = ⊤
    · by_cases hs : (⊤ : ℕ∞) ∈ s <;> simp [htop, hs]
    · obtain ⟨t, ht⟩ : ∃ t : ℕ, T ω = (t : ℕ∞) := Option.ne_none_iff_exists'.mp htop
      by_cases hs : (⊤ : ℕ∞) ∈ s <;> simp [ht, hs]
  rw [hpre]
  refine MeasurableSet.union
    (MeasurableSet.biUnion (Set.to_countable _) fun t _ ↦ hT.measurableSet_eq t) ?_
  by_cases hs : (⊤ : ℕ∞) ∈ s
  · rw [ite_eq_left hs]
    exact hT.measurableSet_top
  · rw [ite_eq_right hs]
    exact MeasurableSet.empty

/-- An ex-ante estimator with `ℕ∞`-valued causal stopping time (allowing sample paths that never
terminate on measure-zero sets, such as collision stopping rules). -/
structure AEExAnteEstimator (n m : ℕ) where
  /-- Causal stopping time taking values in `ℕ∞`. -/
  stoppingTime : (ℕ → Fin n × Fin m) → ℕ∞
  /-- Causality: whether `stoppingTime ω = t` depends only on the first `t` samples. -/
  causal : IsCausalStoppingENat stoppingTime
  /-- Payoff function on observed sample prefixes of length `t`. -/
  payoff : (t : ℕ) → (Fin t → Fin n × Fin m) → ℝ

/-- Evaluate an `AEExAnteEstimator` on a sample stream `ω` (returning `0` on the null event
`stoppingTime ω = ⊤`). -/
def AEExAnteEstimator.eval (E : AEExAnteEstimator n m) (ω : ℕ → Fin n × Fin m) : ℝ :=
  ENat.recTopCoe 0 (fun t ↦ E.payoff t (fun i ↦ ω i.1)) (E.stoppingTime ω)

lemma AEExAnteEstimator.eval_def (E : AEExAnteEstimator n m) :
    E.eval = fun ω ↦
      ENat.recTopCoe 0 (fun t ↦ E.payoff t (fun i ↦ ω i.1)) (E.stoppingTime ω) :=
  by rfl

lemma AEExAnteEstimator.eval_apply_of_eq_coe (E : AEExAnteEstimator n m)
    {ω : ℕ → Fin n × Fin m} {t : ℕ} (ht : E.stoppingTime ω = (t : ℕ∞)) :
    E.eval ω = E.payoff t (fun i ↦ ω i.1) := by
  rw [AEExAnteEstimator.eval_def E]
  dsimp only
  rw [ht, ENat.recTopCoe_natCast]

lemma AEExAnteEstimator.eval_apply_of_eq_top (E : AEExAnteEstimator n m)
    {ω : ℕ → Fin n × Fin m} (ht : E.stoppingTime ω = ⊤) :
    E.eval ω = 0 := by
  rw [AEExAnteEstimator.eval_def E]
  dsimp only
  rw [ht, ENat.recTopCoe_top]

lemma AEExAnteEstimator.measurable_stoppingTime (E : AEExAnteEstimator n m) :
    Measurable E.stoppingTime :=
  E.causal.measurable

lemma AEExAnteEstimator.measurable_stoppingTime_toReal (E : AEExAnteEstimator n m) :
    Measurable (fun ω ↦ (ENat.toENNReal (E.stoppingTime ω)).toReal) :=
  (Measurable.of_discrete (f := fun x : ℕ∞ ↦ (ENat.toENNReal x).toReal)).comp
    E.measurable_stoppingTime

lemma AEExAnteEstimator.measurable_eval (E : AEExAnteEstimator n m) :
    Measurable E.eval := by
  classical
  intro u hu
  have hpre :
      E.eval ⁻¹' u =
        (⋃ t : ℕ, ({ω | E.stoppingTime ω = (t : ℕ∞)} ∩
          (fun ω ↦ E.payoff t (fun i : Fin t ↦ ω i.1)) ⁻¹' u)) ∪
          (if (0 : ℝ) ∈ u then {ω | E.stoppingTime ω = ⊤} else ∅) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_ofPred_eq]
    by_cases htop : E.stoppingTime ω = ⊤
    · rw [E.eval_apply_of_eq_top htop]
      by_cases h0 : (0 : ℝ) ∈ u <;> simp [htop, h0]
    · obtain ⟨t, ht⟩ : ∃ t : ℕ, E.stoppingTime ω = (t : ℕ∞) := Option.ne_none_iff_exists'.mp htop
      rw [E.eval_apply_of_eq_coe ht]
      by_cases h0 : (0 : ℝ) ∈ u <;> simp [ht, h0]
  rw [hpre]
  refine MeasurableSet.union
    (MeasurableSet.iUnion fun t ↦ (E.causal.measurableSet_eq t).inter
      ((Measurable.of_discrete.comp (measurable_prefix_enat t)) hu)) ?_
  by_cases h0 : (0 : ℝ) ∈ u
  · rw [ite_eq_left h0]
    exact E.causal.measurableSet_top
  · rw [ite_eq_right h0]
    exact MeasurableSet.empty

/-- Expected number of samples drawn by an `AEExAnteEstimator` under `F`. -/
def aeExAnteExpectedSamples (E : AEExAnteEstimator n m) (F : PMF (Fin n × Fin m)) : ℝ :=
  ∫ ω, (ENat.toENNReal (E.stoppingTime ω)).toReal ∂iidStreamMeasure F

lemma aeExAnteExpectedSamples_def (E : AEExAnteEstimator n m) (F : PMF (Fin n × Fin m)) :
    aeExAnteExpectedSamples E F =
      ∫ ω, (ENat.toENNReal (E.stoppingTime ω)).toReal ∂iidStreamMeasure F :=
  by rfl

/-- Expected payoff of an `AEExAnteEstimator` under `F`. -/
def aeExAnteExpectation (E : AEExAnteEstimator n m) (F : PMF (Fin n × Fin m)) : ℝ :=
  ∫ ω, E.eval ω ∂iidStreamMeasure F

lemma aeExAnteExpectation_def (E : AEExAnteEstimator n m) (F : PMF (Fin n × Fin m)) :
    aeExAnteExpectation E F = ∫ ω, E.eval ω ∂iidStreamMeasure F :=
  by rfl

/-- An `AEExAnteEstimator` `E` is an ex-ante `k`-sample unbiased estimator of `G` if
`E.stoppingTime` is a.s. finite, both `(ENat.toENNReal (E.stoppingTime ·)).toReal` and `E.eval`
are integrable, `aeExAnteExpectation E F = G F`, and `aeExAnteExpectedSamples E F ≤ k` for every
`F`. -/
def IsAEExAnteBoundedUnbiased (E : AEExAnteEstimator n m) (k : ℝ)
    (G : PMF (Fin n × Fin m) → ℝ) : Prop :=
  ∀ F : PMF (Fin n × Fin m),
    (∀ᵐ ω ∂iidStreamMeasure F, E.stoppingTime ω ≠ ⊤) ∧
    Integrable E.eval (iidStreamMeasure F) ∧
    Integrable (fun ω ↦ (ENat.toENNReal (E.stoppingTime ω)).toReal) (iidStreamMeasure F) ∧
    aeExAnteExpectation E F = G F ∧
    aeExAnteExpectedSamples E F ≤ k

lemma isAEExAnteBoundedUnbiased_iff (E : AEExAnteEstimator n m) (k : ℝ)
    (G : PMF (Fin n × Fin m) → ℝ) :
    IsAEExAnteBoundedUnbiased E k G ↔
      ∀ F : PMF (Fin n × Fin m),
        (∀ᵐ ω ∂iidStreamMeasure F, E.stoppingTime ω ≠ ⊤) ∧
        Integrable E.eval (iidStreamMeasure F) ∧
        Integrable (fun ω ↦ (ENat.toENNReal (E.stoppingTime ω)).toReal) (iidStreamMeasure F) ∧
        aeExAnteExpectation E F = G F ∧
        aeExAnteExpectedSamples E F ≤ k :=
  by rfl

/-- Embed a total `ℕ`-valued `ExAnteEstimator` into `AEExAnteEstimator`. -/
def ExAnteEstimator.toAE (E : ExAnteEstimator n m) : AEExAnteEstimator n m where
  stoppingTime := fun ω ↦ (E.stoppingTime ω : ℕ∞)
  causal := fun t ω ω' h ↦ by
    have hcoe := (isCausalStopping_iff E.stoppingTime).mp E.causal t ω ω' h
    simpa [Nat.cast_inj] using hcoe
  payoff := E.payoff

@[simp]
lemma ExAnteEstimator.toAE_stoppingTime (E : ExAnteEstimator n m) (ω : ℕ → Fin n × Fin m) :
    E.toAE.stoppingTime ω = (E.stoppingTime ω : ℕ∞) :=
  by rfl

@[simp]
lemma ExAnteEstimator.toAE_eval (E : ExAnteEstimator n m) (ω : ℕ → Fin n × Fin m) :
    E.toAE.eval ω = E.eval ω := by
  rw [AEExAnteEstimator.eval_apply_of_eq_coe E.toAE (E.toAE_stoppingTime ω),
    ExAnteEstimator.eval_apply]
  rfl

@[simp]
lemma aeExAnteExpectedSamples_toAE (E : ExAnteEstimator n m) (F : PMF (Fin n × Fin m)) :
    aeExAnteExpectedSamples E.toAE F = exAnteExpectedSamples E F := by
  rw [aeExAnteExpectedSamples_def E.toAE F, exAnteExpectedSamples_def E F]
  simp [ENat.toENNReal_coe]

@[simp]
lemma aeExAnteExpectation_toAE (E : ExAnteEstimator n m) (F : PMF (Fin n × Fin m)) :
    aeExAnteExpectation E.toAE F = exAnteExpectation E F := by
  rw [aeExAnteExpectation_def E.toAE F, exAnteExpectation_def E F]
  simp

theorem isAEExAnteBoundedUnbiased_toAE_iff (E : ExAnteEstimator n m) (k : ℝ)
    (G : PMF (Fin n × Fin m) → ℝ) :
    IsAEExAnteBoundedUnbiased E.toAE k G ↔ IsExAnteBoundedUnbiased E k G := by
  rw [isAEExAnteBoundedUnbiased_iff, isExAnteBoundedUnbiased_iff]
  refine forall_congr' fun F ↦ ?_
  have hae : ∀ᵐ ω ∂iidStreamMeasure F, E.toAE.stoppingTime ω ≠ ⊤ :=
    Filter.Eventually.of_forall fun _ ↦ ENat.natCast_ne_top _
  have heval_eq : E.toAE.eval = E.eval := funext E.toAE_eval
  have hstop_eq : (fun ω ↦ (ENat.toENNReal (E.toAE.stoppingTime ω)).toReal) =
      fun ω ↦ (E.stoppingTime ω : ℝ) := by
    ext ω; simp [ENat.toENNReal_coe]
  simp only [hae, heval_eq, hstop_eq, aeExAnteExpectation_toAE, aeExAnteExpectedSamples_toAE,
    true_and]

end AEExAnteFramework

/-! ### Shared Prefix-Decomposition & Geometric Series Helpers -/

section StreamPartitionHelpers

lemma pairwise_disjoint_stoppingTime_eq {n m : ℕ} (T : (ℕ → Fin n × Fin m) → ℕ∞) :
    Pairwise (Function.onFun Disjoint fun t : ℕ ↦ {ω | T ω = (t : ℕ∞)}) := by
  intro t₁ t₂ hne
  change Disjoint {ω | T ω = (t₁ : ℕ∞)} {ω | T ω = (t₂ : ℕ∞)}
  rw [Set.disjoint_left]
  intro ω h₁ h₂
  exact hne (Nat.cast_injective (h₁.symm.trans h₂))

lemma iUnion_stoppingTime_eq_compl_top {n m : ℕ} (T : (ℕ → Fin n × Fin m) → ℕ∞) :
    (⋃ t : ℕ, {ω | T ω = (t : ℕ∞)}) = {ω | T ω = ⊤}ᶜ := by
  ext ω
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_compl_iff]
  cases h : T ω using ENat.recTopCoe with
  | top => simp
  | coe t =>
    simp only [Nat.cast_inj]
    exact ⟨fun _ ↦ ENat.natCast_ne_top t, fun _ ↦ ⟨t, rfl⟩⟩

lemma setIntegral_stoppingTime_prefix {n m : ℕ} (F : PMF (Fin n × Fin m))
    (T : (ℕ → Fin n × Fin m) → ℕ∞) (t : ℕ) (S : Finset (Fin t → Fin n × Fin m))
    (hS : {ω : ℕ → Fin n × Fin m | T ω = (t : ℕ∞)} =
      {ω : ℕ → Fin n × Fin m | (fun i : Fin t ↦ ω i.1) ∈ S})
    (g : (Fin t → Fin n × Fin m) → ℝ) :
    ∫ ω in {ω | T ω = (t : ℕ∞)}, g (fun i : Fin t ↦ ω i.1) ∂iidStreamMeasure F =
      ∑ seq ∈ S, (∏ r : Fin t, jointMatrix F (seq r).1 (seq r).2) * g seq := by
  have hmeas_seq : ∀ seq : Fin t → Fin n × Fin m,
      MeasurableSet {ω : ℕ → Fin n × Fin m | (fun i : Fin t ↦ ω i.1) = seq} := fun seq ↦
    (measurable_prefix_enat t) (MeasurableSet.singleton seq)
  have hunion : {ω : ℕ → Fin n × Fin m | T ω = (t : ℕ∞)} =
      ⋃ seq ∈ S, {ω : ℕ → Fin n × Fin m | (fun i : Fin t ↦ ω i.1) = seq} := by
    rw [hS]
    ext ω
    simp
  have hdisj : Pairwise (Function.onFun Disjoint fun seq : Fin t → Fin n × Fin m ↦
      {ω : ℕ → Fin n × Fin m | (fun i : Fin t ↦ ω i.1) = seq}) := by
    intro s₁ s₂ hne
    change Disjoint {ω : ℕ → Fin n × Fin m | (fun i : Fin t ↦ ω i.1) = s₁}
      {ω : ℕ → Fin n × Fin m | (fun i : Fin t ↦ ω i.1) = s₂}
    rw [Set.disjoint_left]
    intro ω h₁ h₂
    exact hne (h₁.symm.trans h₂)
  have hint_on : ∀ seq ∈ S, IntegrableOn (fun ω : ℕ → Fin n × Fin m ↦ g (fun i : Fin t ↦ ω i.1))
      {ω : ℕ → Fin n × Fin m | (fun i : Fin t ↦ ω i.1) = seq} (iidStreamMeasure F) := fun seq _ ↦
    (integrable_prefix_iidStreamMeasure t F g).integrableOn
  rw [hunion, integral_biUnion_finset S (fun seq _ ↦ hmeas_seq seq)
    (fun s₁ _ s₂ _ hne ↦ hdisj hne) hint_on]
  refine Finset.sum_congr rfl fun seq _ ↦ ?_
  have hcongr : ∫ ω in {ω : ℕ → Fin n × Fin m | (fun i : Fin t ↦ ω i.1) = seq},
      g (fun i : Fin t ↦ ω i.1) ∂iidStreamMeasure F =
      ∫ _ in {ω : ℕ → Fin n × Fin m | (fun i : Fin t ↦ ω i.1) = seq},
        g seq ∂iidStreamMeasure F :=
    setIntegral_congr_fun (hmeas_seq seq) fun ω hω ↦ by
      have hω' : (fun i : Fin t ↦ ω i.1) = seq := hω
      rw [hω']
  rw [hcongr, setIntegral_const, smul_eq_mul, iidStreamMeasure_real_prefix_eq, mul_comm]

lemma measureReal_stoppingTime_prefix {n m : ℕ} (F : PMF (Fin n × Fin m))
    (T : (ℕ → Fin n × Fin m) → ℕ∞) (t : ℕ) (S : Finset (Fin t → Fin n × Fin m))
    (hS : {ω : ℕ → Fin n × Fin m | T ω = (t : ℕ∞)} =
      {ω : ℕ → Fin n × Fin m | (fun i : Fin t ↦ ω i.1) ∈ S}) :
    (iidStreamMeasure F).real {ω | T ω = (t : ℕ∞)} =
      ∑ seq ∈ S, ∏ r : Fin t, jointMatrix F (seq r).1 (seq r).2 := by
  have hint := setIntegral_stoppingTime_prefix F T t S hS (fun _ ↦ (1 : ℝ))
  rw [setIntegral_const, smul_eq_mul, mul_one] at hint
  simpa only [mul_one] using hint

lemma ae_ne_top_of_tsum_real_eq_one {n m : ℕ} (F : PMF (Fin n × Fin m))
    (T : (ℕ → Fin n × Fin m) → ℕ∞) (hT : IsCausalStoppingENat T)
    (hsum_real : ∑' t : ℕ, (iidStreamMeasure F).real {ω | T ω = (t : ℕ∞)} = 1) :
    ∀ᵐ ω ∂iidStreamMeasure F, T ω ≠ ⊤ := by
  have hsumm : Summable fun t : ℕ ↦ (iidStreamMeasure F).real {ω | T ω = (t : ℕ∞)} := by
    by_contra hnot
    rw [tsum_eq_zero_of_not_summable hnot] at hsum_real
    norm_num at hsum_real
  have hsum_enn : ∑' t : ℕ, iidStreamMeasure F {ω | T ω = (t : ℕ∞)} = 1 := by
    have hpt : ∀ t : ℕ,
        iidStreamMeasure F {ω | T ω = (t : ℕ∞)} =
          ENNReal.ofReal ((iidStreamMeasure F).real {ω | T ω = (t : ℕ∞)}) := fun t ↦
      (ENNReal.ofReal_toReal (measure_ne_top (iidStreamMeasure F) _)).symm
    simp_rw [hpt]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hsumm, hsum_real,
      ENNReal.ofReal_one]
  have hunion_meas : iidStreamMeasure F (⋃ t : ℕ, {ω | T ω = (t : ℕ∞)}) = 1 := by
    rw [measure_iUnion (pairwise_disjoint_stoppingTime_eq T) (fun t ↦ hT.measurableSet_eq t),
      hsum_enn]
  rw [iUnion_stoppingTime_eq_compl_top T,
    measure_compl hT.measurableSet_top (measure_ne_top (iidStreamMeasure F) _), measure_univ]
    at hunion_meas
  have htop0 : iidStreamMeasure F {ω | T ω = ⊤} = 0 := by
    have hle : iidStreamMeasure F {ω | T ω = ⊤} ≤ 1 := prob_le_one
    have h1 : (1 : ℝ≥0∞) - (1 - iidStreamMeasure F {ω | T ω = ⊤}) = 1 - 1 :=
      congrArg (1 - ·) hunion_meas
    rwa [ENNReal.sub_sub_cancel ENNReal.one_ne_top hle, tsub_self] at h1
  exact ae_iff.mpr (by simpa [not_not] using htop0)

lemma aeExAnte_integrable_and_integral_of_prefix {n m : ℕ} (E : AEExAnteEstimator n m)
    (F : PMF (Fin n × Fin m)) (hae : ∀ᵐ ω ∂iidStreamMeasure F, E.stoppingTime ω ≠ ⊤)
    (hsum_stop : Summable fun t : ℕ ↦
      (t : ℝ) * (iidStreamMeasure F).real {ω | E.stoppingTime ω = (t : ℕ∞)})
    (hsum_norm : Summable fun t : ℕ ↦
      ∫ ω in {ω | E.stoppingTime ω = (t : ℕ∞)}, ‖E.eval ω‖ ∂iidStreamMeasure F) :
    Integrable E.eval (iidStreamMeasure F) ∧
      Integrable (fun ω ↦ (ENat.toENNReal (E.stoppingTime ω)).toReal) (iidStreamMeasure F) ∧
      aeExAnteExpectation E F =
        ∑' t : ℕ, ∫ ω in {ω | E.stoppingTime ω = (t : ℕ∞)},
          E.payoff t (fun i : Fin t ↦ ω i.1) ∂iidStreamMeasure F ∧
      aeExAnteExpectedSamples E F =
        ∑' t : ℕ, (t : ℝ) * (iidStreamMeasure F).real {ω | E.stoppingTime ω = (t : ℕ∞)} := by
  let U : Set (ℕ → Fin n × Fin m) := ⋃ t : ℕ, {ω | E.stoppingTime ω = (t : ℕ∞)}
  have hU_ae : U =ᵐ[iidStreamMeasure F] Set.univ := by
    rw [ae_eq_univ]
    dsimp only [U]
    rw [iUnion_stoppingTime_eq_compl_top E.stoppingTime, compl_compl]
    simpa only [not_not] using ae_iff.mp hae
  have hstop_on : ∀ t : ℕ,
      IntegrableOn (fun ω ↦ (ENat.toENNReal (E.stoppingTime ω)).toReal)
        {ω | E.stoppingTime ω = (t : ℕ∞)} (iidStreamMeasure F) := fun t ↦
    (integrableOn_const (C := (t : ℝ)) (hs := measure_ne_top _ _)).congr_fun
      (fun ω (hω : E.stoppingTime ω = (t : ℕ∞)) ↦ by simp [hω, ENat.toENNReal_coe])
      (E.causal.measurableSet_eq t)
  have hstop_norm_eq : ∀ t : ℕ,
      (∫ ω in {ω | E.stoppingTime ω = (t : ℕ∞)},
          ‖(ENat.toENNReal (E.stoppingTime ω)).toReal‖ ∂iidStreamMeasure F) =
        (t : ℝ) * (iidStreamMeasure F).real {ω | E.stoppingTime ω = (t : ℕ∞)} := by
    intro t
    have hcongr :
        (∫ ω in {ω | E.stoppingTime ω = (t : ℕ∞)},
            ‖(ENat.toENNReal (E.stoppingTime ω)).toReal‖ ∂iidStreamMeasure F) =
          ∫ _ in {ω | E.stoppingTime ω = (t : ℕ∞)}, (t : ℝ) ∂iidStreamMeasure F :=
      setIntegral_congr_fun (E.causal.measurableSet_eq t)
        fun ω (hω : E.stoppingTime ω = (t : ℕ∞)) ↦ by simp [hω, ENat.toENNReal_coe]
    rw [hcongr, setIntegral_const, smul_eq_mul, mul_comm]
  have hstop_int_U :
      IntegrableOn (fun ω ↦ (ENat.toENNReal (E.stoppingTime ω)).toReal) U (iidStreamMeasure F) :=
    integrableOn_iUnion_of_summable_integral_norm hstop_on
      (by convert hsum_stop using 1; ext t; exact hstop_norm_eq t)
  have hstop_int :
      Integrable (fun ω ↦ (ENat.toENNReal (E.stoppingTime ω)).toReal) (iidStreamMeasure F) :=
    integrableOn_univ.mp ((integrableOn_congr_set_ae hU_ae).mp hstop_int_U)
  have heval_on : ∀ t : ℕ,
      IntegrableOn E.eval {ω | E.stoppingTime ω = (t : ℕ∞)} (iidStreamMeasure F) := by
    intro t
    refine (integrable_prefix_iidStreamMeasure t F (E.payoff t)).integrableOn.congr_fun ?_
      (E.causal.measurableSet_eq t)
    intro ω hω
    exact (E.eval_apply_of_eq_coe hω).symm
  have heval_int_U : IntegrableOn E.eval U (iidStreamMeasure F) :=
    integrableOn_iUnion_of_summable_integral_norm heval_on hsum_norm
  have heval_int : Integrable E.eval (iidStreamMeasure F) :=
    integrableOn_univ.mp ((integrableOn_congr_set_ae hU_ae).mp heval_int_U)
  refine ⟨heval_int, hstop_int, ?_, ?_⟩
  · rw [aeExAnteExpectation_def, ← setIntegral_univ, ← setIntegral_congr_set hU_ae,
      integral_iUnion (fun t ↦ E.causal.measurableSet_eq t)
        (pairwise_disjoint_stoppingTime_eq E.stoppingTime) heval_int_U]
    refine tsum_congr fun t ↦ setIntegral_congr_fun (E.causal.measurableSet_eq t) fun ω hω ↦ ?_
    exact E.eval_apply_of_eq_coe hω
  · rw [aeExAnteExpectedSamples_def, ← setIntegral_univ, ← setIntegral_congr_set hU_ae,
      integral_iUnion (fun t ↦ E.causal.measurableSet_eq t)
        (pairwise_disjoint_stoppingTime_eq E.stoppingTime) hstop_int_U]
    refine tsum_congr fun t ↦ ?_
    have hcongr :
        (∫ ω in {ω | E.stoppingTime ω = (t : ℕ∞)},
            (ENat.toENNReal (E.stoppingTime ω)).toReal ∂iidStreamMeasure F) =
          ∫ _ in {ω | E.stoppingTime ω = (t : ℕ∞)}, (t : ℝ) ∂iidStreamMeasure F :=
      setIntegral_congr_fun (E.causal.measurableSet_eq t)
        fun ω (hω : E.stoppingTime ω = (t : ℕ∞)) ↦ by simp [hω, ENat.toENNReal_coe]
    rw [hcongr, setIntegral_const, smul_eq_mul, mul_comm]

lemma geom_summable (p : ℝ≥0∞) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    Summable (fun k : ℕ ↦ (PMF.geometricPMF p hp0 hp1 k).toReal) :=
  ENNReal.summable_toReal (PMF.geometricPMF p hp0 hp1).tsum_coe_ne_top

lemma geom_tsum (p : ℝ≥0∞) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ∑' k : ℕ, (PMF.geometricPMF p hp0 hp1 k).toReal = 1 := by
  rw [← ENNReal.tsum_toReal_eq (fun k ↦ (PMF.geometricPMF p hp0 hp1).apply_ne_top k),
    (PMF.geometricPMF p hp0 hp1).tsum_coe, ENNReal.toReal_one]

lemma geom_add_one_summable (p : ℝ≥0∞) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    Summable (fun k : ℕ ↦ (PMF.geometricPMF p hp0 hp1 k).toReal * ((k : ℝ) + 1)) := by
  refine (summable_add_one_mul_geometricMeasure
    (PMF.geometricUnitInterval_ne_zero hp0 hp1)).congr fun k ↦ ?_
  rw [PMF.geometricPMF_toReal_apply, PMF.geometricUnitInterval_def, mul_comm]

lemma geom_nat_summable (p : ℝ≥0∞) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    Summable (fun k : ℕ ↦ (PMF.geometricPMF p hp0 hp1 k).toReal * (k : ℝ)) := by
  refine ((geom_add_one_summable p hp0 hp1).sub (geom_summable p hp0 hp1)).congr fun k ↦ ?_
  ring

lemma geom_nat_tsum (p : ℝ≥0∞) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ∑' k : ℕ, (PMF.geometricPMF p hp0 hp1 k).toReal * (k : ℝ) = p.toReal⁻¹ - 1 := by
  have hadd := (geom_nat_summable p hp0 hp1).tsum_add (geom_summable p hp0 hp1)
  have hpt : (fun k : ℕ ↦
      (PMF.geometricPMF p hp0 hp1 k).toReal * (k : ℝ) + (PMF.geometricPMF p hp0 hp1 k).toReal) =
      fun k : ℕ ↦ (PMF.geometricPMF p hp0 hp1 k).toReal * ((k : ℝ) + 1) := by
    ext k; ring
  rw [hpt, PMF.tsum_add_one_mul_geometricPMF, geom_tsum] at hadd
  linarith

lemma tsum_nat_shift_two {f : ℕ → ℝ} (hf : Summable f) :
    ∑' t : ℕ, f t = f 0 + f 1 + ∑' k : ℕ, f (k + 2) := by
  have h1 := (hf.comp_injective (add_left_injective 1)).tsum_eq_zero_add
  simp only [Function.comp_apply, zero_add, add_assoc] at h1
  rw [hf.tsum_eq_zero_add, h1]
  ring

lemma tsum_nat_shift_three {f : ℕ → ℝ} (hf : Summable f) :
    ∑' t : ℕ, f t = f 0 + f 1 + f 2 + ∑' k : ℕ, f (k + 3) := by
  have h2 := (hf.comp_injective (add_left_injective 2)).tsum_eq_zero_add
  simp only [Function.comp_apply, zero_add, add_assoc] at h2
  rw [tsum_nat_shift_two hf, h2]
  ring

end StreamPartitionHelpers

/-! ### Quadratic Collision Estimator -/

section CollisionEstimator

variable {n m : ℕ}

/-- Stopping time of the quadratic collision estimator: draws
samples `(I_1, J_1), (I_2, J_2), ...` until the first index `t = K + 1 ≥ 2` with `I_t = I_1`. -/
def collisionStoppingTime (ω : ℕ → Fin n × Fin m) : ℕ∞ := by
  classical
  exact if h : ∃ k : ℕ, (ω (k + 1)).1 = (ω 0).1 then ((Nat.find h + 2 : ℕ) : ℕ∞) else ⊤

lemma collisionStoppingTime_causal (n m : ℕ) :
    IsCausalStoppingENat (collisionStoppingTime (n := n) (m := m)) := by
  classical
  have hdir : ∀ (t : ℕ) (ω ω' : ℕ → Fin n × Fin m),
      (∀ i : Fin t, ω i.1 = ω' i.1) →
      collisionStoppingTime ω = (t : ℕ∞) → collisionStoppingTime ω' = (t : ℕ∞) := by
    intro t ω ω' hpre ht
    dsimp only [collisionStoppingTime] at ht ⊢
    by_cases hex : ∃ k : ℕ, (ω (k + 1)).1 = (ω 0).1
    · rw [dite_eq_left hex] at ht
      have hteq : Nat.find hex + 2 = t := Nat.cast_injective ht
      set k := Nat.find hex
      have h0 : ω' 0 = ω 0 := (hpre ⟨0, by omega⟩).symm
      have hk1 : ω' (k + 1) = ω (k + 1) := (hpre ⟨k + 1, by omega⟩).symm
      have hex' : ∃ r : ℕ, (ω' (r + 1)).1 = (ω' 0).1 :=
        ⟨k, by rw [hk1, h0]; exact Nat.find_spec hex⟩
      have hmin' : ∀ r < k, ¬ (ω' (r + 1)).1 = (ω' 0).1 := by
        intro r hr
        have hr1 : ω' (r + 1) = ω (r + 1) := (hpre ⟨r + 1, by omega⟩).symm
        rw [hr1, h0]
        exact Nat.find_min hex hr
      have hfind' : Nat.find hex' = k :=
        (Nat.find_eq_iff hex').mpr ⟨by rw [hk1, h0]; exact Nat.find_spec hex, hmin'⟩
      rw [dite_eq_left hex', hfind', hteq]
    · rw [dite_eq_right hex] at ht
      exact absurd ht (ENat.top_ne_natCast t)
  exact fun t ω ω' hpre ↦
    ⟨hdir t ω ω' hpre, hdir t ω' ω (fun i ↦ (hpre i).symm)⟩

/-- Quadratic collision estimator: stops at the first repeat
of the row report `I_{K+1} = I_1` (`t = K + 1 ≥ 2`) and outputs `1{J_1 = J_{K+1}} - 1{J_1 = J_2}`.
-/
def collisionEstimator (n m : ℕ) : AEExAnteEstimator n m where
  stoppingTime := collisionStoppingTime
  causal := collisionStoppingTime_causal n m
  payoff t seq :=
    if ht : 2 ≤ t then
      (if (seq ⟨0, by omega⟩).2 = (seq ⟨t - 1, by omega⟩).2 then (1 : ℝ) else 0) -
        (if (seq ⟨0, by omega⟩).2 = (seq ⟨1, by omega⟩).2 then (1 : ℝ) else 0)
    else 0

lemma collisionEstimator_eval_sq_le_one {n m : ℕ} (ω : ℕ → Fin n × Fin m) :
    ((collisionEstimator n m).eval ω) ^ 2 ≤ 1 := by
  cases h : (collisionEstimator n m).stoppingTime ω with
  | top =>
    rw [AEExAnteEstimator.eval_apply_of_eq_top _ h]
    norm_num
  | coe t =>
    rw [AEExAnteEstimator.eval_apply_of_eq_coe _ h]
    dsimp only [collisionEstimator]
    split_ifs <;> norm_num

/-- Number of row actions with strictly positive marginal probability under `F`. -/
def rowSupportCard (F : PMF (Fin n × Fin m)) : ℕ := by
  classical exact (Finset.univ.filter fun i : Fin n ↦ rowMarginal F i ≠ 0).card

lemma rowSupportCard_def (F : PMF (Fin n × Fin m)) :
    rowSupportCard F =
      by classical exact (Finset.univ.filter fun i : Fin n ↦ rowMarginal F i ≠ 0).card :=
  (rfl)

lemma rowSupportCard_le (F : PMF (Fin n × Fin m)) : rowSupportCard F ≤ n := by
  classical
  simpa [rowSupportCard_def] using
    (Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i : Fin n ↦ rowMarginal F i ≠ 0))

private def collisionPrefixEquiv (k : ℕ) {α : Type*} :
    (Fin (k + 2) → α) ≃ α × (Fin k → α) × α where
  toFun seq := (seq ⟨0, by omega⟩, fun r ↦ seq ⟨r.1 + 1, by omega⟩, seq ⟨k + 1, by omega⟩)
  invFun p t :=
    if h0 : t.1 = 0 then p.1
    else if hk : t.1 = k + 1 then p.2.2
    else p.2.1 ⟨t.1 - 1, by omega⟩
  left_inv seq := by
    ext t
    dsimp only
    split_ifs with h0 hk
    · congr 1; exact Fin.ext h0.symm
    · congr 1; exact Fin.ext hk.symm
    · congr 1; exact Fin.ext (by dsimp; omega)
  right_inv p := by
    rcases p with ⟨x₀, mid, last⟩
    refine Prod.ext (by dsimp only; simp) (Prod.ext ?_ ?_)
    · funext r
      dsimp only
      have h1 : r.1 + 1 ≠ 0 := by omega
      have h2 : r.1 + 1 ≠ k + 1 := by omega
      rw [dite_eq_right h1, dite_eq_right h2]
      rfl
    · dsimp only
      have h1 : k + 1 ≠ 0 := by omega
      rw [dite_eq_right h1, dite_eq_left rfl]

private lemma prod_fin_add_two {α : Type*} [CommMonoid α] (k : ℕ) (f : Fin (k + 2) → α) :
    (∏ r : Fin (k + 2), f r) =
      f ⟨0, by omega⟩ * (∏ r : Fin k, f ⟨r.1 + 1, by omega⟩) * f ⟨k + 1, by omega⟩ := by
  rw [Fin.prod_univ_succ, Fin.prod_univ_castSucc, ← mul_assoc]
  rfl

private def IsCollisionPrefix (k : ℕ) (seq : Fin (k + 2) → Fin n × Fin m) : Prop :=
  (∀ r : Fin k, (seq ⟨r.1 + 1, by omega⟩).1 ≠ (seq ⟨0, by omega⟩).1) ∧
    (seq ⟨k + 1, by omega⟩).1 = (seq ⟨0, by omega⟩).1

private instance instDecidableIsCollisionPrefix (k : ℕ) (seq : Fin (k + 2) → Fin n × Fin m) :
    Decidable (IsCollisionPrefix k seq) :=
  inferInstanceAs (Decidable
    ((∀ r : Fin k, (seq ⟨r.1 + 1, by omega⟩).1 ≠ (seq ⟨0, by omega⟩).1) ∧
      (seq ⟨k + 1, by omega⟩).1 = (seq ⟨0, by omega⟩).1))

private lemma collisionStoppingTime_eq_zero_empty :
    {ω : ℕ → Fin n × Fin m | collisionStoppingTime ω = ((0 : ℕ) : ℕ∞)} = ∅ := by
  classical
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, collisionStoppingTime]
  split_ifs with h
  · intro heq
    have := Nat.cast_injective heq
    omega
  · exact ENat.top_ne_natCast 0

private lemma collisionStoppingTime_eq_one_empty :
    {ω : ℕ → Fin n × Fin m | collisionStoppingTime ω = ((1 : ℕ) : ℕ∞)} = ∅ := by
  classical
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, collisionStoppingTime]
  split_ifs with h
  · intro heq
    have := Nat.cast_injective heq
    omega
  · exact ENat.top_ne_natCast 1

private lemma collisionStoppingTime_eq_add_two_iff (k : ℕ) (ω : ℕ → Fin n × Fin m) :
    collisionStoppingTime ω = ((k + 2 : ℕ) : ℕ∞) ↔
      IsCollisionPrefix k (fun i : Fin (k + 2) ↦ ω i.1) := by
  classical
  dsimp only [collisionStoppingTime, IsCollisionPrefix]
  constructor
  · intro h
    by_cases hex : ∃ r : ℕ, (ω (r + 1)).1 = (ω 0).1
    · rw [dite_eq_left hex] at h
      have hfind : Nat.find hex = k := by
        have := Nat.cast_injective h
        omega
      refine ⟨fun r ↦ ?_, ?_⟩
      · simpa [hfind] using Nat.find_min hex (m := r.1) (by omega)
      · simpa [hfind] using Nat.find_spec hex
    · rw [dite_eq_right hex] at h
      exact absurd h (ENat.top_ne_natCast (k + 2))
  · rintro ⟨hmin, hlast⟩
    have hex : ∃ r : ℕ, (ω (r + 1)).1 = (ω 0).1 := ⟨k, hlast⟩
    have hfind : Nat.find hex = k :=
      (Nat.find_eq_iff hex).mpr ⟨hlast, fun r hr ↦ hmin ⟨r, hr⟩⟩
    rw [dite_eq_left hex, hfind]

private lemma sum_not_row_eq (F : PMF (Fin n × Fin m)) (i : Fin n) :
    (∑ p : Fin n × Fin m, if p.1 ≠ i then jointMatrix F p.1 p.2 else 0) =
      1 - (rowMarginal F i).toReal := by
  classical
  rw [Fintype.sum_prod_type]
  have hinner : ∀ i' : Fin n,
      (∑ j' : Fin m, if i' ≠ i then jointMatrix F i' j' else 0) =
        if i' ≠ i then (rowMarginal F i').toReal else 0 := by
    intro i'
    by_cases h : i' = i
    · subst h; simp
    · simp [h, rowMarginal_toReal]
  simp_rw [hinner]
  have htot : (∑ i' : Fin n, (rowMarginal F i').toReal) = 1 := by
    simp_rw [rowMarginal_toReal]
    exact sum_jointMatrix F
  have hsplit : (∑ i' : Fin n, (rowMarginal F i').toReal) =
      (rowMarginal F i).toReal + ∑ i' : Fin n, if i' ≠ i then (rowMarginal F i').toReal else 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    congr 1
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext x
    simp [Finset.mem_erase, ne_comm]
  linarith

private lemma sum_collisionPrefix (k : ℕ) (F : PMF (Fin n × Fin m))
    (w : (Fin n × Fin m) → (Fin n × Fin m) → ℝ) :
    (∑ seq : Fin (k + 2) → Fin n × Fin m,
        if IsCollisionPrefix k seq then
          (∏ r : Fin (k + 2), jointMatrix F (seq r).1 (seq r).2) *
            w (seq ⟨0, by omega⟩) (seq ⟨k + 1, by omega⟩)
        else 0) =
      ∑ i : Fin n, ∑ j₀ : Fin m, ∑ j₁ : Fin m,
        jointMatrix F i j₀ * (1 - (rowMarginal F i).toReal) ^ k * jointMatrix F i j₁ *
          w (i, j₀) (i, j₁) := by
  have heq :
      (∑ seq : Fin (k + 2) → Fin n × Fin m,
          if IsCollisionPrefix k seq then
            (∏ r : Fin (k + 2), jointMatrix F (seq r).1 (seq r).2) *
              w (seq ⟨0, by omega⟩) (seq ⟨k + 1, by omega⟩)
          else 0) =
        ∑ p : (Fin n × Fin m) × (Fin k → Fin n × Fin m) × (Fin n × Fin m),
          if (∀ r : Fin k, (p.2.1 r).1 ≠ p.1.1) ∧ p.2.2.1 = p.1.1 then
            (jointMatrix F p.1.1 p.1.2 * (∏ r : Fin k, jointMatrix F (p.2.1 r).1 (p.2.1 r).2) *
              jointMatrix F p.2.2.1 p.2.2.2) * w p.1 p.2.2
          else 0 := by
    classical
    refine Fintype.sum_equiv (collisionPrefixEquiv k) _ _ fun seq ↦ ?_
    have hp : collisionPrefixEquiv k seq =
        (seq ⟨0, by omega⟩, fun r ↦ seq ⟨r.1 + 1, by omega⟩, seq ⟨k + 1, by omega⟩) := rfl
    simp only [hp, prod_fin_add_two, IsCollisionPrefix]
  have hrhs :
      (∑ i : Fin n, ∑ j₀ : Fin m, ∑ j₁ : Fin m,
        jointMatrix F i j₀ * (1 - (rowMarginal F i).toReal) ^ k * jointMatrix F i j₁ *
          w (i, j₀) (i, j₁)) =
      ∑ p₀ : Fin n × Fin m, ∑ j₁ : Fin m,
        jointMatrix F p₀.1 p₀.2 * (1 - (rowMarginal F p₀.1).toReal) ^ k * jointMatrix F p₀.1 j₁ *
          w p₀ (p₀.1, j₁) := by
    rw [Fintype.sum_prod_type]
  rw [heq, Fintype.sum_prod_type, hrhs]
  refine Finset.sum_congr rfl fun p₀ _ ↦ ?_
  rw [Fintype.sum_prod_type]
  have hfactor : ∀ (mid : Fin k → Fin n × Fin m) (p₁ : Fin n × Fin m),
      (if (∀ r : Fin k, (mid r).1 ≠ p₀.1) ∧ p₁.1 = p₀.1 then
        (jointMatrix F p₀.1 p₀.2 * (∏ r : Fin k, jointMatrix F (mid r).1 (mid r).2) *
          jointMatrix F p₁.1 p₁.2) * w p₀ p₁
      else 0) =
      (jointMatrix F p₀.1 p₀.2 *
        ∏ r : Fin k, if (mid r).1 ≠ p₀.1 then jointMatrix F (mid r).1 (mid r).2 else 0) *
        (if p₁.1 = p₀.1 then jointMatrix F p₁.1 p₁.2 * w p₀ p₁ else 0) := by
    intro mid p₁
    by_cases hmid : ∀ r : Fin k, (mid r).1 ≠ p₀.1
    · have hprod :
          (∏ r : Fin k, if (mid r).1 ≠ p₀.1 then jointMatrix F (mid r).1 (mid r).2 else 0) =
            ∏ r : Fin k, jointMatrix F (mid r).1 (mid r).2 :=
        Finset.prod_congr rfl fun r _ ↦ ite_eq_left (hmid r)
      rw [hprod]
      by_cases hp1 : p₁.1 = p₀.1
      · rw [ite_eq_left ⟨hmid, hp1⟩, ite_eq_left hp1]
        ring
      · rw [ite_eq_right (fun h ↦ hp1 h.2), ite_eq_right hp1, mul_zero]
    · push Not at hmid
      rcases hmid with ⟨r₀, hr₀⟩
      have hprod0 :
          (∏ r : Fin k, if (mid r).1 ≠ p₀.1 then jointMatrix F (mid r).1 (mid r).2 else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ r₀) (ite_eq_right (not_not.mpr hr₀))
      have hnotall : ¬ (∀ r : Fin k, (mid r).1 ≠ p₀.1) := fun h ↦ h r₀ hr₀
      rw [ite_eq_right (fun h ↦ hnotall h.1), hprod0, mul_zero, zero_mul]
  simp_rw [hfactor, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
  have hmid_sum :
      (∑ mid : Fin k → Fin n × Fin m,
        ∏ r : Fin k, if (mid r).1 ≠ p₀.1 then jointMatrix F (mid r).1 (mid r).2 else 0) =
        (1 - (rowMarginal F p₀.1).toReal) ^ k := by
    have hps := Fintype.prod_sum (fun (_ : Fin k) (x : Fin n × Fin m) ↦
      if x.1 ≠ p₀.1 then jointMatrix F x.1 x.2 else 0)
    rw [← hps]
    simp only [sum_not_row_eq F p₀.1, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hp1_sum :
      (∑ p₁ : Fin n × Fin m, if p₁.1 = p₀.1 then jointMatrix F p₁.1 p₁.2 * w p₀ p₁ else 0) =
        ∑ j₁ : Fin m, jointMatrix F p₀.1 j₁ * w p₀ (p₀.1, j₁) := by
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single p₀.1]
    · simp only [↓reduceIte]
    · intro i' _ hi'
      refine Finset.sum_eq_zero fun j₁ _ ↦ ite_eq_right hi'
    · intro hmem
      exact absurd (Finset.mem_univ p₀.1) hmem
  rw [hmid_sum, hp1_sum]
  rcases p₀ with ⟨i, j₀⟩
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
  ring

private lemma collision_prob_add_two (k : ℕ) (F : PMF (Fin n × Fin m)) :
    (iidStreamMeasure F).real {ω | collisionStoppingTime ω = ((k + 2 : ℕ) : ℕ∞)} =
      ∑ i : Fin n, (rowMarginal F i).toReal *
        ((1 - (rowMarginal F i).toReal) ^ k * (rowMarginal F i).toReal) := by
  classical
  let S : Finset (Fin (k + 2) → Fin n × Fin m) :=
    Finset.univ.filter (IsCollisionPrefix k)
  have hS : {ω : ℕ → Fin n × Fin m | collisionStoppingTime ω = ((k + 2 : ℕ) : ℕ∞)} =
      {ω : ℕ → Fin n × Fin m | (fun i : Fin (k + 2) ↦ ω i.1) ∈ S} := by
    ext ω
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    exact collisionStoppingTime_eq_add_two_iff k ω
  rw [measureReal_stoppingTime_prefix F collisionStoppingTime (k + 2) S hS]
  have hsum :
      (∑ seq ∈ S, ∏ r : Fin (k + 2), jointMatrix F (seq r).1 (seq r).2) =
        ∑ seq : Fin (k + 2) → Fin n × Fin m,
          if IsCollisionPrefix k seq then
            (∏ r : Fin (k + 2), jointMatrix F (seq r).1 (seq r).2) * (1 : ℝ)
          else 0 := by
    simp only [S, mul_one, Finset.sum_filter]
  rw [hsum, sum_collisionPrefix k F (fun _ _ ↦ (1 : ℝ))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [mul_one, ← Finset.sum_mul, ← Finset.mul_sum, ← rowMarginal_toReal]
  ring

lemma collision_geom_term_eq (F : PMF (Fin n × Fin m)) (i : Fin n)
    (hi : rowMarginal F i ≠ 0) (k : ℕ) :
    (1 - (rowMarginal F i).toReal) ^ k * (rowMarginal F i).toReal =
      (PMF.geometricPMF (rowMarginal F i) (pos_iff_ne_zero.mpr hi)
        ((rowMarginal F).coe_le_one i) k).toReal := by
  rw [PMF.geometricPMF_toReal_apply]

private lemma collision_prob_summable (F : PMF (Fin n × Fin m)) :
    Summable fun t : ℕ ↦
      (iidStreamMeasure F).real {ω | collisionStoppingTime ω = (t : ℕ∞)} := by
  classical
  rw [← summable_nat_add_iff 2]
  simp_rw [collision_prob_add_two]
  refine summable_sum fun i _ ↦ ?_
  by_cases hi : rowMarginal F i = 0
  · simp [hi, summable_zero]
  · refine ((geom_summable (rowMarginal F i) (pos_iff_ne_zero.mpr hi)
      ((rowMarginal F).coe_le_one i)).mul_left (rowMarginal F i).toReal).congr fun k ↦ ?_
    rw [collision_geom_term_eq F i hi k]

private lemma collision_stop_summable (F : PMF (Fin n × Fin m)) :
    Summable fun t : ℕ ↦
      (t : ℝ) * (iidStreamMeasure F).real {ω | collisionStoppingTime ω = (t : ℕ∞)} := by
  classical
  rw [← summable_nat_add_iff 2]
  have hpt : (fun k : ℕ ↦
      ((k + 2 : ℕ) : ℝ) *
        (iidStreamMeasure F).real {ω | collisionStoppingTime ω = ((k + 2 : ℕ) : ℕ∞)}) =
      fun k : ℕ ↦ ∑ i : Fin n, (rowMarginal F i).toReal *
        (if h : rowMarginal F i ≠ 0 then
          (PMF.geometricPMF (rowMarginal F i) (pos_iff_ne_zero.mpr h)
            ((rowMarginal F).coe_le_one i) k).toReal * (((k : ℝ) + 1) + 1)
        else 0) := by
    ext k
    rw [collision_prob_add_two, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : rowMarginal F i = 0
    · simp [hi]
    · rw [dite_eq_left hi, ← collision_geom_term_eq F i hi k]
      push_cast
      ring
  rw [hpt]
  refine summable_sum fun i _ ↦ ?_
  by_cases hi : rowMarginal F i = 0
  · simp [hi, summable_zero]
  · simp only [hi, ne_eq, not_false_eq_true, ↓reduceDIte]
    have hp0 : 0 < rowMarginal F i := pos_iff_ne_zero.mpr hi
    have hp1 : rowMarginal F i ≤ 1 := (rowMarginal F).coe_le_one i
    exact (((geom_add_one_summable (rowMarginal F i) hp0 hp1).add
      (geom_summable (rowMarginal F i) hp0 hp1)).congr fun k ↦ by ring).mul_left
        (rowMarginal F i).toReal

/-- Almost-sure finiteness of the quadratic collision estimator's stopping time. -/
theorem collisionEstimator_ae_finite (F : PMF (Fin n × Fin m)) :
    ∀ᵐ ω ∂iidStreamMeasure F, (collisionEstimator n m).stoppingTime ω ≠ ⊤ := by
  classical
  refine ae_ne_top_of_tsum_real_eq_one F collisionStoppingTime
    (collisionStoppingTime_causal n m) ?_
  rw [tsum_nat_shift_two (collision_prob_summable F)]
  have h0 : (iidStreamMeasure F).real {ω | collisionStoppingTime ω = ((0 : ℕ) : ℕ∞)} = 0 := by
    rw [collisionStoppingTime_eq_zero_empty]; simp
  have h1 : (iidStreamMeasure F).real {ω | collisionStoppingTime ω = ((1 : ℕ) : ℕ∞)} = 0 := by
    rw [collisionStoppingTime_eq_one_empty]; simp
  rw [h0, h1, zero_add, zero_add]
  simp_rw [collision_prob_add_two]
  have hsumm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      Summable fun k : ℕ ↦ (rowMarginal F i).toReal *
        ((1 - (rowMarginal F i).toReal) ^ k * (rowMarginal F i).toReal) := by
    intro i _
    by_cases hi : rowMarginal F i = 0
    · simp [hi, summable_zero]
    · refine ((geom_summable (rowMarginal F i) (pos_iff_ne_zero.mpr hi)
        ((rowMarginal F).coe_le_one i)).mul_left (rowMarginal F i).toReal).congr fun k ↦ ?_
      rw [collision_geom_term_eq F i hi k]
  rw [Summable.tsum_finsetSum hsumm]
  have hterm : ∀ i : Fin n,
      (∑' k : ℕ, (rowMarginal F i).toReal *
        ((1 - (rowMarginal F i).toReal) ^ k * (rowMarginal F i).toReal)) =
        (rowMarginal F i).toReal := by
    intro i
    by_cases hi : rowMarginal F i = 0
    · simp [hi]
    · rw [tsum_mul_left]
      have hg : (∑' k : ℕ, (1 - (rowMarginal F i).toReal) ^ k * (rowMarginal F i).toReal) = 1 := by
        simpa only [collision_geom_term_eq F i hi] using
          geom_tsum (rowMarginal F i) (pos_iff_ne_zero.mpr hi) ((rowMarginal F).coe_le_one i)
      rw [hg, mul_one]
  simp_rw [hterm, rowMarginal_toReal]
  exact sum_jointMatrix F

private lemma collisionEstimator_eval_norm_summable (F : PMF (Fin n × Fin m)) :
    Summable fun t : ℕ ↦
      ∫ ω in {ω | (collisionEstimator n m).stoppingTime ω = (t : ℕ∞)},
        ‖(collisionEstimator n m).eval ω‖ ∂iidStreamMeasure F := by
  classical
  refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
    (fun t ↦ ?_) ((collision_prob_summable F).mul_left 2)
  have hle :
      (∫ ω in {ω | collisionStoppingTime ω = (t : ℕ∞)},
          ‖(collisionEstimator n m).eval ω‖ ∂iidStreamMeasure F) ≤
        ∫ _ in {ω | collisionStoppingTime ω = (t : ℕ∞)}, (2 : ℝ) ∂iidStreamMeasure F := by
    refine setIntegral_mono_on
      (IntegrableOn.of_bound (measure_lt_top _ _)
        (collisionEstimator n m).measurable_eval.norm.aestronglyMeasurable.restrict 2
        (Filter.Eventually.of_forall fun ω ↦ ?_))
      (integrableOn_const (C := 2) (hs := measure_ne_top _ _))
      ((collisionStoppingTime_causal n m).measurableSet_eq t) (fun ω _ ↦ ?_)
    all_goals
      by_cases htop : collisionStoppingTime ω = ⊤
      · rw [(collisionEstimator n m).eval_apply_of_eq_top htop]
        norm_num
      · obtain ⟨k, hk⟩ : ∃ k : ℕ, collisionStoppingTime ω = (k : ℕ∞) :=
          Option.ne_none_iff_exists'.mp htop
        rw [(collisionEstimator n m).eval_apply_of_eq_coe hk]
        dsimp only [collisionEstimator]
        split_ifs <;> norm_num
  refine hle.trans_eq ?_
  rw [setIntegral_const, smul_eq_mul, mul_comm]

/-- Expected number of samples drawn by the quadratic collision estimator: equals
`rowSupportCard F + 1`. -/
theorem aeExAnteExpectedSamples_collisionEstimator (F : PMF (Fin n × Fin m)) :
    aeExAnteExpectedSamples (collisionEstimator n m) F = (rowSupportCard F : ℝ) + 1 := by
  classical
  rcases aeExAnte_integrable_and_integral_of_prefix (collisionEstimator n m) F
    (collisionEstimator_ae_finite F) (collision_stop_summable F)
    (collisionEstimator_eval_norm_summable F) with ⟨_, _, _, hsamp⟩
  change aeExAnteExpectedSamples (collisionEstimator n m) F =
    ∑' t : ℕ, (t : ℝ) * (iidStreamMeasure F).real {ω | collisionStoppingTime ω = (t : ℕ∞)}
    at hsamp
  rw [hsamp, tsum_nat_shift_two (collision_stop_summable F)]
  have h0 : (iidStreamMeasure F).real {ω | collisionStoppingTime ω = ((0 : ℕ) : ℕ∞)} = 0 := by
    rw [collisionStoppingTime_eq_zero_empty]; simp
  have h1 : (iidStreamMeasure F).real {ω | collisionStoppingTime ω = ((1 : ℕ) : ℕ∞)} = 0 := by
    rw [collisionStoppingTime_eq_one_empty]; simp
  rw [h0, h1]
  simp only [CharP.cast_eq_zero, Nat.cast_one, mul_zero, zero_add]
  have hpt : (fun k : ℕ ↦
      ((k + 2 : ℕ) : ℝ) *
        (iidStreamMeasure F).real {ω | collisionStoppingTime ω = ((k + 2 : ℕ) : ℕ∞)}) =
      fun k : ℕ ↦ ∑ i : Fin n, (rowMarginal F i).toReal *
        (((k : ℝ) + 2) * ((1 - (rowMarginal F i).toReal) ^ k * (rowMarginal F i).toReal)) := by
    ext k
    rw [collision_prob_add_two, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    push_cast
    ring
  rw [hpt]
  have hsumm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      Summable fun k : ℕ ↦ (rowMarginal F i).toReal *
        (((k : ℝ) + 2) * ((1 - (rowMarginal F i).toReal) ^ k * (rowMarginal F i).toReal)) := by
    intro i _
    by_cases hi : rowMarginal F i = 0
    · simp [hi, summable_zero]
    · have hp0 : 0 < rowMarginal F i := pos_iff_ne_zero.mpr hi
      have hp1 : rowMarginal F i ≤ 1 := (rowMarginal F).coe_le_one i
      refine (((geom_add_one_summable (rowMarginal F i) hp0 hp1).add
        (geom_summable (rowMarginal F i) hp0 hp1)).mul_left (rowMarginal F i).toReal).congr
        fun k ↦ ?_
      rw [← collision_geom_term_eq F i hi k]
      ring
  rw [Summable.tsum_finsetSum hsumm]
  have hterm : ∀ i : Fin n,
      (∑' k : ℕ, (rowMarginal F i).toReal *
        (((k : ℝ) + 2) * ((1 - (rowMarginal F i).toReal) ^ k * (rowMarginal F i).toReal))) =
        if rowMarginal F i ≠ 0 then 1 + (rowMarginal F i).toReal else 0 := by
    intro i
    by_cases hi : rowMarginal F i = 0
    · simp [hi]
    · rw [ite_eq_left hi, tsum_mul_left]
      have hp0 : 0 < rowMarginal F i := pos_iff_ne_zero.mpr hi
      have hp1 : rowMarginal F i ≤ 1 := (rowMarginal F).coe_le_one i
      have hadd := (geom_add_one_summable (rowMarginal F i) hp0 hp1).tsum_add
        (geom_summable (rowMarginal F i) hp0 hp1)
      have hpt2 : (fun k : ℕ ↦
          (PMF.geometricPMF (rowMarginal F i) hp0 hp1 k).toReal * ((k : ℝ) + 1) +
            (PMF.geometricPMF (rowMarginal F i) hp0 hp1 k).toReal) =
          fun k : ℕ ↦ ((k : ℝ) + 2) *
            ((1 - (rowMarginal F i).toReal) ^ k * (rowMarginal F i).toReal) := by
        ext k
        rw [collision_geom_term_eq F i hi k]
        ring
      rw [hpt2, PMF.tsum_add_one_mul_geometricPMF, geom_tsum] at hadd
      rw [hadd]
      have hpos : (rowMarginal F i).toReal ≠ 0 :=
        (ENNReal.toReal_pos hi ((rowMarginal F).apply_ne_top i)).ne'
      field_simp [hpos]
  simp_rw [hterm]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  have hcard : ((Finset.univ.filter fun i : Fin n ↦ rowMarginal F i ≠ 0).card : ℝ) =
      (rowSupportCard F : ℝ) := rfl
  have hmarg : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ rowMarginal F i ≠ 0),
      (rowMarginal F i).toReal) = 1 := by
    have htot : (∑ i : Fin n, (rowMarginal F i).toReal) = 1 := by
      simp_rw [rowMarginal_toReal]
      exact sum_jointMatrix F
    rw [← htot, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : Fin n ↦ rowMarginal F i ≠ 0)]
    have hzero : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ rowMarginal F i ≠ 0),
        (rowMarginal F i).toReal) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have h0 : rowMarginal F i = 0 := not_not.mp (Finset.mem_filter.mp hi).2
      simp [h0]
    rw [hzero, add_zero]
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hcard, hmarg]

/-- Unbiasedness of the quadratic collision estimator for `valueOfInfo quadraticScore`. -/
theorem aeExAnteExpectation_collisionEstimator (F : PMF (Fin n × Fin m)) :
    aeExAnteExpectation (collisionEstimator n m) F = valueOfInfo quadraticScore F := by
  classical
  have hae := collisionEstimator_ae_finite F
  rcases aeExAnte_integrable_and_integral_of_prefix (collisionEstimator n m) F hae
    (collision_stop_summable F) (collisionEstimator_eval_norm_summable F) with ⟨heval_int, _, _, _⟩
  let g₁ : (ℕ → Fin n × Fin m) → ℝ := fun ω ↦
    ENat.recTopCoe 0 (fun t ↦ if 2 ≤ t then
      (if (ω 0).2 = (ω (t - 1)).2 then (1 : ℝ) else 0) else 0) (collisionStoppingTime ω)
  let g₂ : (ℕ → Fin n × Fin m) → ℝ := fun ω ↦
    if (ω 0).2 = (ω 1).2 then (1 : ℝ) else 0
  have hg₂_eq : g₂ = fun ω ↦
      (fun seq : Fin 2 → Fin n × Fin m ↦ if (seq 0).2 = (seq 1).2 then (1 : ℝ) else 0)
        (fun i : Fin 2 ↦ ω i.1) := rfl
  have hg₂_int : Integrable g₂ (iidStreamMeasure F) := by
    rw [hg₂_eq]
    exact integrable_prefix_iidStreamMeasure 2 F
      (fun seq : Fin 2 → Fin n × Fin m ↦ if (seq 0).2 = (seq 1).2 then (1 : ℝ) else 0)
  have hae_eq : (collisionEstimator n m).eval =ᵐ[iidStreamMeasure F] fun ω ↦ g₁ ω - g₂ ω := by
    filter_upwards [hae] with ω hω
    obtain ⟨t, h⟩ : ∃ t : ℕ, collisionStoppingTime ω = (t : ℕ∞) :=
      Option.ne_none_iff_exists'.mp hω
    rw [(collisionEstimator n m).eval_apply_of_eq_coe h]
    dsimp only [collisionEstimator, g₁, g₂]
    rw [h, ENat.recTopCoe_natCast]
    by_cases ht : 2 ≤ t
    · simp only [ht, ↓reduceDIte, ↓reduceIte]
    · exfalso
      have ht01 : t = 0 ∨ t = 1 := by omega
      rcases ht01 with rfl | rfl
      · have hemp : ω ∈ ({ω : ℕ → Fin n × Fin m | collisionStoppingTime ω = ((0 : ℕ) : ℕ∞)}) := h
        rw [collisionStoppingTime_eq_zero_empty] at hemp
        exact hemp
      · have hemp : ω ∈ ({ω : ℕ → Fin n × Fin m | collisionStoppingTime ω = ((1 : ℕ) : ℕ∞)}) := h
        rw [collisionStoppingTime_eq_one_empty] at hemp
        exact hemp
  have hg₁_int : Integrable g₁ (iidStreamMeasure F) := by
    have hdiff : Integrable (fun ω ↦ (collisionEstimator n m).eval ω + g₂ ω)
        (iidStreamMeasure F) := heval_int.add hg₂_int
    refine hdiff.congr ?_
    filter_upwards [hae_eq] with ω hω
    linarith
  rw [aeExAnteExpectation_def, integral_congr_ae hae_eq, integral_sub hg₁_int hg₂_int]
  have hg₂_val : (∫ ω, g₂ ω ∂iidStreamMeasure F) = ∑ j : Fin m, colPriorVec F j ^ 2 := by
    rw [hg₂_eq, integral_prefix_iidStreamMeasure 2 F, sampleExpectation_def]
    let e₂ : (Fin 2 → Fin n × Fin m) ≃ (Fin n × Fin m) × (Fin n × Fin m) :=
      { toFun := fun seq ↦ (seq 0, seq 1)
        invFun := fun p i ↦ if i = 0 then p.1 else p.2
        left_inv := fun seq ↦ by
          funext i
          fin_cases i <;> rfl
        right_inv := fun ⟨p₀, p₁⟩ ↦ rfl }
    have hsum_eq :
        (∑ seq : Fin 2 → Fin n × Fin m,
          (∏ r : Fin 2, jointMatrix F (seq r).1 (seq r).2) *
            if (seq 0).2 = (seq 1).2 then (1 : ℝ) else 0) =
          ∑ p : (Fin n × Fin m) × (Fin n × Fin m),
            (jointMatrix F p.1.1 p.1.2 * jointMatrix F p.2.1 p.2.2) *
              if p.1.2 = p.2.2 then (1 : ℝ) else 0 := by
      refine Fintype.sum_equiv e₂ _ _ fun seq ↦ ?_
      simp [e₂, Fin.prod_univ_two]
    rw [hsum_eq, Fintype.sum_prod_type]
    have hinner : ∀ p₀ : Fin n × Fin m,
        (∑ p₁ : Fin n × Fin m,
          (jointMatrix F p₀.1 p₀.2 * jointMatrix F p₁.1 p₁.2) *
            if p₀.2 = p₁.2 then (1 : ℝ) else 0) =
          jointMatrix F p₀.1 p₀.2 * colPriorVec F p₀.2 := by
      intro p₀
      rw [Fintype.sum_prod_type]
      have hrow : ∀ i₁ : Fin n,
          (∑ j₁ : Fin m,
            (jointMatrix F p₀.1 p₀.2 * jointMatrix F i₁ j₁) *
              if p₀.2 = j₁ then (1 : ℝ) else 0) =
            jointMatrix F p₀.1 p₀.2 * jointMatrix F i₁ p₀.2 := by
        intro i₁
        rw [Finset.sum_eq_single p₀.2]
        · simp
        · intro j₁ _ hj₁
          simp [hj₁.symm]
        · intro hmem
          exact absurd (Finset.mem_univ p₀.2) hmem
      simp_rw [hrow, ← Finset.mul_sum, ← colMarginal_toReal, colPriorVec_apply]
    simp_rw [hinner]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only
    rw [← Finset.sum_mul, ← colMarginal_toReal, colPriorVec_apply, sq]
  have hg₁_val :
      (∫ ω, g₁ ω ∂iidStreamMeasure F) =
        ∑ i : Fin n, (rowMarginal F i).toReal * ∑ j : Fin m, rowPosteriorVec F i j ^ 2 := by
    let U : Set (ℕ → Fin n × Fin m) := ⋃ t : ℕ, {ω | collisionStoppingTime ω = (t : ℕ∞)}
    have hU_ae : U =ᵐ[iidStreamMeasure F] Set.univ := by
      rw [ae_eq_univ]
      dsimp only [U]
      rw [iUnion_stoppingTime_eq_compl_top collisionStoppingTime, compl_compl]
      have hae' : ∀ᵐ ω ∂iidStreamMeasure F, collisionStoppingTime ω ≠ ⊤ := hae
      simpa only [not_not] using ae_iff.mp hae'
    rw [← setIntegral_univ, ← setIntegral_congr_set hU_ae,
      integral_iUnion (fun t ↦ (collisionStoppingTime_causal n m).measurableSet_eq t)
        (pairwise_disjoint_stoppingTime_eq collisionStoppingTime) hg₁_int.integrableOn]
    have hsumm_g₁ : Summable fun t : ℕ ↦
        ∫ ω in {ω | collisionStoppingTime ω = (t : ℕ∞)}, g₁ ω ∂iidStreamMeasure F := by
      refine Summable.of_norm ?_
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun t ↦ ?_)
        ((collision_prob_summable F).mul_left 1)
      have hnorm_le :
          ‖∫ ω in {ω | collisionStoppingTime ω = (t : ℕ∞)}, g₁ ω ∂iidStreamMeasure F‖ ≤
            ∫ ω in {ω | collisionStoppingTime ω = (t : ℕ∞)}, ‖g₁ ω‖ ∂iidStreamMeasure F :=
        norm_integral_le_integral_norm _
      have hpt_le :
          (∫ ω in {ω | collisionStoppingTime ω = (t : ℕ∞)}, ‖g₁ ω‖ ∂iidStreamMeasure F) ≤
            ∫ _ in {ω | collisionStoppingTime ω = (t : ℕ∞)}, (1 : ℝ) ∂iidStreamMeasure F := by
        refine setIntegral_mono_on hg₁_int.norm.integrableOn
          (integrableOn_const (C := 1) (hs := measure_ne_top _ _))
          ((collisionStoppingTime_causal n m).measurableSet_eq t) (fun ω _ ↦ ?_)
        dsimp only [g₁]
        by_cases htop : collisionStoppingTime ω = ⊤
        · rw [htop, ENat.recTopCoe_top]; norm_num
        · obtain ⟨k, hk⟩ : ∃ k : ℕ, collisionStoppingTime ω = (k : ℕ∞) :=
            Option.ne_none_iff_exists'.mp htop
          rw [hk, ENat.recTopCoe_natCast]
          split_ifs <;> norm_num
      rw [setIntegral_const, smul_eq_mul, mul_comm] at hpt_le
      exact hnorm_le.trans hpt_le
    rw [tsum_nat_shift_two hsumm_g₁]
    have hg0 :
        (∫ ω in {ω | collisionStoppingTime ω = ((0 : ℕ) : ℕ∞)}, g₁ ω ∂iidStreamMeasure F) = 0 := by
      have h0 : {ω : ℕ → Fin n × Fin m | collisionStoppingTime ω = ((0 : ℕ) : ℕ∞)} = ∅ :=
        collisionStoppingTime_eq_zero_empty
      rw [h0]; simp
    have hg1 :
        (∫ ω in {ω | collisionStoppingTime ω = ((1 : ℕ) : ℕ∞)}, g₁ ω ∂iidStreamMeasure F) = 0 := by
      have h1 : {ω : ℕ → Fin n × Fin m | collisionStoppingTime ω = ((1 : ℕ) : ℕ∞)} = ∅ :=
        collisionStoppingTime_eq_one_empty
      rw [h1]; simp
    rw [hg0, hg1, zero_add, zero_add]
    have hstep : ∀ k : ℕ,
        (∫ ω in {ω | collisionStoppingTime ω = ((k + 2 : ℕ) : ℕ∞)}, g₁ ω ∂iidStreamMeasure F) =
          ∑ i : Fin n, ((rowMarginal F i).toReal * ∑ j : Fin m, rowPosteriorVec F i j ^ 2) *
            ((1 - (rowMarginal F i).toReal) ^ k * (rowMarginal F i).toReal) := by
      intro k
      let S : Finset (Fin (k + 2) → Fin n × Fin m) :=
        Finset.univ.filter (IsCollisionPrefix k)
      have hS : {ω : ℕ → Fin n × Fin m | collisionStoppingTime ω = ((k + 2 : ℕ) : ℕ∞)} =
          {ω : ℕ → Fin n × Fin m | (fun i : Fin (k + 2) ↦ ω i.1) ∈ S} := by
        ext ω
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
        exact collisionStoppingTime_eq_add_two_iff k ω
      have hcongr :
          (∫ ω in {ω | collisionStoppingTime ω = ((k + 2 : ℕ) : ℕ∞)}, g₁ ω ∂iidStreamMeasure F) =
            ∫ ω in {ω | collisionStoppingTime ω = ((k + 2 : ℕ) : ℕ∞)},
              (fun seq : Fin (k + 2) → Fin n × Fin m ↦
                if (seq ⟨0, by omega⟩).2 = (seq ⟨k + 1, by omega⟩).2 then (1 : ℝ) else 0)
                (fun i : Fin (k + 2) ↦ ω i.1) ∂iidStreamMeasure F := by
        refine setIntegral_congr_fun
          ((collisionStoppingTime_causal n m).measurableSet_eq (k + 2)) fun ω hω ↦ ?_
        have hω' : collisionStoppingTime ω = ((k + 2 : ℕ) : ℕ∞) := hω
        dsimp only [g₁]
        rw [hω', ENat.recTopCoe_natCast, ite_eq_left (by omega : 2 ≤ k + 2)]
        rfl
      rw [hcongr, setIntegral_stoppingTime_prefix F collisionStoppingTime (k + 2) S hS
        (fun seq : Fin (k + 2) → Fin n × Fin m ↦
          if (seq ⟨0, by omega⟩).2 = (seq ⟨k + 1, by omega⟩).2 then (1 : ℝ) else 0)]
      have hsum :
          (∑ seq ∈ S, (∏ r : Fin (k + 2), jointMatrix F (seq r).1 (seq r).2) *
            if (seq ⟨0, by omega⟩).2 = (seq ⟨k + 1, by omega⟩).2 then (1 : ℝ) else 0) =
            ∑ seq : Fin (k + 2) → Fin n × Fin m,
              if IsCollisionPrefix k seq then
                (∏ r : Fin (k + 2), jointMatrix F (seq r).1 (seq r).2) *
                  if (seq ⟨0, by omega⟩).2 = (seq ⟨k + 1, by omega⟩).2 then (1 : ℝ) else 0
              else 0 := by
        simp [S, Finset.sum_filter]
      rw [hsum, sum_collisionPrefix k F (fun p₀ p₁ ↦ if p₀.2 = p₁.2 then (1 : ℝ) else 0)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hj : (∑ j₀ : Fin m, ∑ j₁ : Fin m,
          jointMatrix F i j₀ * (1 - (rowMarginal F i).toReal) ^ k * jointMatrix F i j₁ *
            if j₀ = j₁ then (1 : ℝ) else 0) =
          (∑ j₀ : Fin m, jointMatrix F i j₀ ^ 2) * (1 - (rowMarginal F i).toReal) ^ k := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j₀ _ ↦ ?_
        rw [Finset.sum_eq_single j₀]
        · simp [sq]; ring
        · intro j₁ _ hj₁
          simp [hj₁.symm]
        · intro hmem
          exact absurd (Finset.mem_univ j₀) hmem
      rw [hj]
      by_cases hi : rowMarginal F i = 0
      · have hj0 : ∀ j : Fin m, jointMatrix F i j = 0 := by
          intro j
          have hle : jointMatrix F i j ≤ (rowMarginal F i).toReal := by
            rw [rowMarginal_toReal]
            exact Finset.single_le_sum (f :=
              fun j' ↦ jointMatrix F i j') (fun _ _ ↦ jointMatrix_nonneg F i _) (Finset.mem_univ j)
          rw [hi, ENNReal.toReal_zero] at hle
          exact le_antisymm hle (jointMatrix_nonneg F i j)
        simp only [hj0, hi, ENNReal.toReal_zero, sq, mul_zero, zero_mul, Finset.sum_const_zero]
      · have hpost_sq : (∑ j₀ : Fin m, jointMatrix F i j₀ ^ 2) =
            (rowMarginal F i).toReal ^ 2 * ∑ j₀ : Fin m, rowPosteriorVec F i j₀ ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j₀ _ ↦ ?_
          rw [← rowMarginal_mul_rowPosteriorVec F i j₀]
          ring
        rw [hpost_sq]
        ring
    simp_rw [hstep]
    have hsumm_i : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        Summable fun k : ℕ ↦ ((rowMarginal F i).toReal * ∑ j : Fin m, rowPosteriorVec F i j ^ 2) *
          ((1 - (rowMarginal F i).toReal) ^ k * (rowMarginal F i).toReal) := by
      intro i _
      by_cases hi : rowMarginal F i = 0
      · simp [hi, summable_zero]
      · refine ((geom_summable (rowMarginal F i) (pos_iff_ne_zero.mpr hi)
          ((rowMarginal F).coe_le_one i)).mul_left
          ((rowMarginal F i).toReal * ∑ j : Fin m, rowPosteriorVec F i j ^ 2)).congr fun k ↦ ?_
        rw [collision_geom_term_eq F i hi k]
    rw [Summable.tsum_finsetSum hsumm_i]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : rowMarginal F i = 0
    · simp [hi]
    · rw [tsum_mul_left]
      have hg : (∑' k : ℕ, (1 - (rowMarginal F i).toReal) ^ k * (rowMarginal F i).toReal) = 1 := by
        simpa only [collision_geom_term_eq F i hi] using
          geom_tsum (rowMarginal F i) (pos_iff_ne_zero.mpr hi) ((rowMarginal F).coe_le_one i)
      rw [hg, mul_one]
  rw [hg₁_val, hg₂_val, valueOfInfo_quadraticScore]

/-- The quadratic collision estimator is an ex-ante `(n + 1)`-sample unbiased estimator of
`valueOfInfo quadraticScore`. -/
theorem isAEExAnteBoundedUnbiased_collisionEstimator (n m : ℕ) :
    IsAEExAnteBoundedUnbiased (collisionEstimator n m) ((n : ℝ) + 1)
      (valueOfInfo quadraticScore) := by
  intro F
  rcases aeExAnte_integrable_and_integral_of_prefix (collisionEstimator n m) F
    (collisionEstimator_ae_finite F) (collision_stop_summable F)
    (collisionEstimator_eval_norm_summable F) with ⟨heval, hstop, _, _⟩
  refine ⟨collisionEstimator_ae_finite F, heval, hstop,
    aeExAnteExpectation_collisionEstimator F, ?_⟩
  rw [aeExAnteExpectedSamples_collisionEstimator F]
  have hle : (rowSupportCard F : ℝ) ≤ (n : ℝ) := by exact_mod_cast rowSupportCard_le F
  linarith

end CollisionEstimator

end

end Papers.arxiv_2608_16838
