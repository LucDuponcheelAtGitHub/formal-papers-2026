module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinglong Zhao, "Optimal Control Variates
   for Survey Sampling and Causal Inference", arXiv:2608.15333 (v2),
   https://arxiv.org/abs/2608.15333v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Bernoulli
public import Papers.arxiv_2608_15333.ControlVariateOptimality

import Mathlib.Probability.Independence.Basic

/-!
# Boolean Assignment Indicators and Independent Bernoulli Design Measures

This module provides shared indicator-variable identities (`boolIndicator`, `boolNegIndicator`) and
the canonical product Bernoulli design measure (`bernoulliDesignMeasure`) used across survey
sampling (Section 2), causal inference under network interference (Section 3), and causal inference
under SUTVA (Section EC.1) of Jinglong Zhao, *"Optimal Control Variates for Survey Sampling and
Causal Inference"* (`arXiv:2608.15333v2`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2608_15333.boolIndicator` and `Papers.arxiv_2608_15333.boolNegIndicator`:
  `{0, 1}`-valued real indicators of `{W i ω = true}` and `{W i ω = false}` with expectation,
  variance, and covariance formulas.
- `Papers.arxiv_2608_15333.bernoulliDesignMeasure` and
  `Papers.arxiv_2608_15333.bernoulliCoord`: product measure
  `Measure.pi (fun i ↦ bernoulliMeasure true false (π i))` on `ι → Bool`, coordinate projections,
  mutual independence, singleton dependency neighborhoods, cylinder probabilities, and diagonal
  design covariance matrix `Matrix.diagonal (fun i ↦ π_i * (1 - π_i))`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2608.15333v2`):
- Sampling and treatment indicators in Sections 2.1, 3.1, and EC.1.1:
  `boolIndicator`, `boolNegIndicator`, `covariance_boolIndicator_boolNegIndicator`,
  `covariance_boolNegIndicator_self_eq`.
- Example 1 (`main.tex:338`), Example 4 (`main.tex:883`),
  Example 5 (`main.tex:927`), and Example EC.1 (`main.tex:1737`):
  `bernoulliDesignMeasure`, `hasDependencyNeighborhoods_bernoulliCoord`,
  `bernoulliDesignMeasure_real_finset_eq`, `covMatrixOfRV_bernoulliDesignMeasure`.
-/

public section

open MeasureTheory ProbabilityTheory Set unitInterval
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2608_15333

/-! ### 1. Boolean Indicators and Covariance Sign Identities -/

section BoolIndicators

/-- Real `{0, 1}`-indicator `𝕀{W i ω = true}` of a Boolean assignment or sampling family
`W : ι → Ω → Bool`. -/
def boolIndicator {Ω ι : Type*} (W : ι → Ω → Bool) (i : ι) (ω : Ω) : ℝ :=
  if W i ω then 1 else 0

/-- Definitional unfolding of `boolIndicator`. -/
theorem boolIndicator_def {Ω ι : Type*} (W : ι → Ω → Bool) (i : ι) :
    boolIndicator W i = fun ω ↦ if W i ω then 1 else 0 := by
  rfl

/-- Pointwise evaluation of `boolIndicator`. -/
@[simp, grind =]
theorem boolIndicator_apply {Ω ι : Type*} (W : ι → Ω → Bool) (i : ι) (ω : Ω) :
    boolIndicator W i ω = if W i ω then 1 else 0 := by
  rfl

/-- Real `{0, 1}`-indicator `𝕀{W i ω = false}` of the complementary assignment event. -/
def boolNegIndicator {Ω ι : Type*} (W : ι → Ω → Bool) (i : ι) (ω : Ω) : ℝ :=
  if W i ω then 0 else 1

/-- Definitional unfolding of `boolNegIndicator`. -/
theorem boolNegIndicator_def {Ω ι : Type*} (W : ι → Ω → Bool) (i : ι) :
    boolNegIndicator W i = fun ω ↦ if W i ω then 0 else 1 := by
  rfl

/-- Pointwise evaluation of `boolNegIndicator`. -/
@[simp, grind =]
theorem boolNegIndicator_apply {Ω ι : Type*} (W : ι → Ω → Bool) (i : ι) (ω : Ω) :
    boolNegIndicator W i ω = if W i ω then 0 else 1 := by
  rfl

/-- Complementary indicator relation `𝕀{W_i = false} = 1 - 𝕀{W_i = true}`. -/
theorem boolNegIndicator_eq_one_sub {Ω ι : Type*} (W : ι → Ω → Bool) (i : ι) (ω : Ω) :
    boolNegIndicator W i ω = 1 - boolIndicator W i ω := by
  simp only [boolNegIndicator_apply, boolIndicator_apply]
  cases W i ω <;> norm_num

/-- Every value of `boolIndicator W i` lies in `[0, 1]`. -/
theorem boolIndicator_mem_Icc {Ω ι : Type*} (W : ι → Ω → Bool) (i : ι) (ω : Ω) :
    boolIndicator W i ω ∈ Set.Icc (0 : ℝ) 1 := by
  simp only [boolIndicator_apply, Set.mem_Icc]
  cases W i ω <;> norm_num

/-- Idempotence of `{0, 1}`-valued `boolIndicator`: `(boolIndicator W i ω)^2 = boolIndicator W i ω`.
-/
theorem boolIndicator_sq {Ω ι : Type*} (W : ι → Ω → Bool) (i : ι) (ω : Ω) :
    (boolIndicator W i ω) ^ 2 = boolIndicator W i ω := by
  simp only [boolIndicator_apply]
  cases W i ω <;> norm_num

/-- Product of two `boolIndicator`s equals the set indicator of `{ω | W i ω = true ∧ W j ω = true}`.
-/
theorem boolIndicator_mul_eq_indicator {Ω ι : Type*} (W : ι → Ω → Bool) (i j : ι) (ω : Ω) :
    boolIndicator W i ω * boolIndicator W j ω =
      {ω' : Ω | W i ω' = true ∧ W j ω' = true}.indicator (fun _ ↦ (1 : ℝ)) ω := by
  simp only [boolIndicator_apply]
  by_cases hi : W i ω = true <;> by_cases hj : W j ω = true <;> simp [hi, hj]

/-- `boolIndicator W i` equals the set indicator `{ω | W i ω = true}.indicator 1`. -/
theorem boolIndicator_eq_indicator {Ω ι : Type*} (W : ι → Ω → Bool) (i : ι) :
    boolIndicator W i = {ω : Ω | W i ω = true}.indicator (fun _ ↦ (1 : ℝ)) := by
  ext ω
  by_cases hi : W i ω = true <;> simp [boolIndicator_apply, hi]

/-- Measurability of `boolIndicator W i` from measurability of `W i`. -/
theorem measurable_boolIndicator {Ω ι : Type*} [MeasurableSpace Ω] {W : ι → Ω → Bool}
    (hW : ∀ i, Measurable (W i)) (i : ι) : Measurable (boolIndicator W i) := by
  exact (Measurable.of_discrete (f := fun b : Bool ↦ if b then (1 : ℝ) else 0)).comp (hW i)

/-- Measurability of `boolNegIndicator W i` from measurability of `W i`. -/
theorem measurable_boolNegIndicator {Ω ι : Type*} [MeasurableSpace Ω] {W : ι → Ω → Bool}
    (hW : ∀ i, Measurable (W i)) (i : ι) : Measurable (boolNegIndicator W i) := by
  exact (Measurable.of_discrete (f := fun b : Bool ↦ if b then (0 : ℝ) else 1)).comp (hW i)

/-- Every measurable `boolIndicator W i` on a probability space belongs to `ℒ²(P)`. -/
theorem memLp_two_boolIndicator {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ι → Ω → Bool} (hW : ∀ i, Measurable (W i)) (i : ι) :
    MemLp (boolIndicator W i) 2 P := by
  exact memLp_two_of_mem_Icc (measurable_boolIndicator hW i) (boolIndicator_mem_Icc W i)

/-- Every measurable `boolNegIndicator W i` on a probability space belongs to `ℒ²(P)`. -/
theorem memLp_two_boolNegIndicator {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ι → Ω → Bool} (hW : ∀ i, Measurable (W i)) (i : ι) :
    MemLp (boolNegIndicator W i) 2 P := by
  refine memLp_two_of_mem_Icc (measurable_boolNegIndicator hW i) fun ω ↦ ?_
  simp only [boolNegIndicator_apply, Set.mem_Icc]
  cases W i ω <;> norm_num

/-- Expectation of `boolIndicator W i` equals `P.real {ω | W i ω = true}`. -/
theorem integral_boolIndicator_eq_measureReal {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ι → Ω → Bool} (hW : ∀ i, Measurable (W i)) (i : ι) :
    ∫ ω, boolIndicator W i ω ∂P = P.real {ω | W i ω = true} := by
  have hset : MeasurableSet {ω : Ω | W i ω = true} := (hW i) (MeasurableSet.singleton true)
  rw [boolIndicator_eq_indicator, integral_indicator_const 1 hset, smul_eq_mul, mul_one]

/-- Expectation of `boolNegIndicator W i` equals `1 - P.real {ω | W i ω = true}`. -/
theorem integral_boolNegIndicator_eq {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ι → Ω → Bool} (hW : ∀ i, Measurable (W i)) (i : ι) :
    ∫ ω, boolNegIndicator W i ω ∂P = 1 - P.real {ω | W i ω = true} := by
  simp_rw [boolNegIndicator_eq_one_sub]
  rw [integral_sub (integrable_const 1) ((memLp_two_boolIndicator hW i).integrable one_le_two),
    integral_const, probReal_univ, smul_eq_mul, one_mul, integral_boolIndicator_eq_measureReal hW i]

/-- Pairwise covariance of `boolIndicator W i` and `boolIndicator W j` in terms of joint and
marginal inclusion probabilities. -/
theorem covariance_boolIndicator_eq {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ι → Ω → Bool} (hW : ∀ i, Measurable (W i)) (i j : ι) :
    covariance (boolIndicator W i) (boolIndicator W j) P =
      P.real {ω | W i ω = true ∧ W j ω = true} -
        P.real {ω | W i ω = true} * P.real {ω | W j ω = true} := by
  rw [covariance_eq_sub (memLp_two_boolIndicator hW i) (memLp_two_boolIndicator hW j),
    integral_boolIndicator_eq_measureReal hW i, integral_boolIndicator_eq_measureReal hW j]
  have hmul : (boolIndicator W i * boolIndicator W j) =
      {ω : Ω | W i ω = true ∧ W j ω = true}.indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω
    exact boolIndicator_mul_eq_indicator W i j ω
  have hset : MeasurableSet {ω : Ω | W i ω = true ∧ W j ω = true} :=
    ((hW i) (MeasurableSet.singleton true)).inter ((hW j) (MeasurableSet.singleton true))
  rw [hmul, integral_indicator_const 1 hset, smul_eq_mul, mul_one]

/-- Variance of `boolIndicator W i` equals `π_i * (1 - π_i)` where
`π_i = P.real {ω | W i ω = true}`. -/
theorem variance_boolIndicator_eq {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ι → Ω → Bool} (hW : ∀ i, Measurable (W i)) (i : ι) :
    variance (boolIndicator W i) P =
      P.real {ω | W i ω = true} * (1 - P.real {ω | W i ω = true}) := by
  rw [← covariance_self (measurable_boolIndicator hW i).aemeasurable,
    covariance_boolIndicator_eq hW i i]
  have heq : {ω : Ω | W i ω = true ∧ W i ω = true} = {ω : Ω | W i ω = true} := by
    ext ω; simp
  rw [heq]
  ring

/-- Cross-covariance sign identity
`Cov(𝕀{W_i = true}, 𝕀{W_j = false}) = -Cov(𝕀{W_i = true}, 𝕀{W_j = true})`. -/
theorem covariance_boolIndicator_boolNegIndicator {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ι → Ω → Bool} (hW : ∀ i, Measurable (W i))
    (i j : ι) :
    covariance (boolIndicator W i) (boolNegIndicator W j) P =
      -covariance (boolIndicator W i) (boolIndicator W j) P := by
  have hfun : boolNegIndicator W j = (fun _ : Ω ↦ (1 : ℝ)) - boolIndicator W j := by
    ext ω; exact boolNegIndicator_eq_one_sub W j ω
  rw [hfun, covariance_sub_right (memLp_two_boolIndicator hW i) (memLp_const 1)
    (memLp_two_boolIndicator hW j), covariance_const_right, zero_sub]

/-- Complementary covariance identity
`Cov(𝕀{W_i = false}, 𝕀{W_j = false}) = Cov(𝕀{W_i = true}, 𝕀{W_j = true})`. -/
theorem covariance_boolNegIndicator_self_eq {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ι → Ω → Bool} (hW : ∀ i, Measurable (W i))
    (i j : ι) :
    covariance (boolNegIndicator W i) (boolNegIndicator W j) P =
      covariance (boolIndicator W i) (boolIndicator W j) P := by
  have hfun_i : boolNegIndicator W i = (fun _ : Ω ↦ (1 : ℝ)) - boolIndicator W i := by
    ext ω; exact boolNegIndicator_eq_one_sub W i ω
  have hfun_j : boolNegIndicator W j = (fun _ : Ω ↦ (1 : ℝ)) - boolIndicator W j := by
    ext ω; exact boolNegIndicator_eq_one_sub W j ω
  rw [hfun_i, hfun_j, covariance_sub_left (memLp_const 1) (memLp_two_boolIndicator hW i)
    ((memLp_const 1).sub (memLp_two_boolIndicator hW j)), covariance_const_left, zero_sub,
    covariance_sub_right (memLp_two_boolIndicator hW i) (memLp_const 1)
      (memLp_two_boolIndicator hW j), covariance_const_right, zero_sub, neg_neg]

end BoolIndicators

/-! ### 2. Product Bernoulli Design Measure -/

section BernoulliDesignMeasure

/-- Product Bernoulli probability measure on `ι → Bool` with marginal sampling/treatment
probabilities `π : ι → unitInterval`. -/
noncomputable def bernoulliDesignMeasure {ι : Type*} [Fintype ι] (π : ι → unitInterval) :
    Measure (ι → Bool) :=
  Measure.pi fun i ↦ bernoulliMeasure true false (π i)

/-- Definitional unfolding of `bernoulliDesignMeasure`. -/
theorem bernoulliDesignMeasure_def {ι : Type*} [Fintype ι] (π : ι → unitInterval) :
    bernoulliDesignMeasure π = Measure.pi fun i ↦ bernoulliMeasure true false (π i) := by
  rfl

/-- `bernoulliDesignMeasure π` is a probability measure. -/
instance instIsProbabilityMeasureBernoulliDesignMeasure {ι : Type*} [Fintype ι]
    (π : ι → unitInterval) : IsProbabilityMeasure (bernoulliDesignMeasure π) := by
  rw [bernoulliDesignMeasure_def]
  infer_instance

/-- Canonical coordinate projection `bernoulliCoord i ω = ω i` on `(ι → Bool)`. -/
def bernoulliCoord {ι : Type*} (i : ι) (ω : ι → Bool) : Bool :=
  ω i

/-- Pointwise evaluation of `bernoulliCoord`. -/
@[simp, grind =]
theorem bernoulliCoord_apply {ι : Type*} (i : ι) (ω : ι → Bool) :
    bernoulliCoord i ω = ω i := by
  rfl

/-- Coordinate projections `bernoulliCoord` are measurable. -/
theorem measurable_bernoulliCoord {ι : Type*} (i : ι) :
    Measurable (bernoulliCoord (ι := ι) i) := by
  exact measurable_pi_apply i

/-- Coordinate projections `bernoulliCoord` are mutually independent under
`bernoulliDesignMeasure π`. -/
theorem iIndepFun_bernoulliCoord {ι : Type*} [Fintype ι] (π : ι → unitInterval) :
    iIndepFun (bernoulliCoord (ι := ι)) (bernoulliDesignMeasure π) := by
  rw [bernoulliDesignMeasure_def]
  exact iIndepFun_pi (μ := fun i ↦ bernoulliMeasure true false (π i))
    (X := fun _ (b : Bool) ↦ b) (fun _ ↦ measurable_id.aemeasurable)

/-- Under `bernoulliDesignMeasure π`, `bernoulliCoord` has singleton dependency neighborhoods
`N i = {i}`. -/
theorem hasDependencyNeighborhoods_bernoulliCoord {ι : Type*} [Fintype ι] [DecidableEq ι]
    (π : ι → unitInterval) :
    HasDependencyNeighborhoods (bernoulliDesignMeasure π) (bernoulliCoord (ι := ι))
      (fun i ↦ {i}) := by
  exact HasDependencyNeighborhoods.of_iIndepFun (iIndepFun_bernoulliCoord π)
    measurable_bernoulliCoord

/-- Under `bernoulliDesignMeasure π`, the `{0, 1}` indicators `boolIndicator bernoulliCoord` have
singleton dependency neighborhoods `N i = {i}`. -/
theorem hasDependencyNeighborhoods_boolIndicator_bernoulli {ι : Type*} [Fintype ι] [DecidableEq ι]
    (π : ι → unitInterval) :
    HasDependencyNeighborhoods (bernoulliDesignMeasure π)
      (boolIndicator (bernoulliCoord (ι := ι))) (fun i ↦ {i}) := by
  exact (hasDependencyNeighborhoods_bernoulliCoord π).comp
    fun _ ↦ Measurable.of_discrete (f := fun b : Bool ↦ if b then (1 : ℝ) else 0)

/-- Exact cylinder probability under `bernoulliDesignMeasure π`: for any subset `A : Finset ι` and
target value `b : Bool`, the event `{ω | ∀ j ∈ A, ω j = b}` has probability
`∏ j ∈ A, (if b then π_j else 1 - π_j)`. -/
theorem bernoulliDesignMeasure_real_finset_eq {ι : Type*} [Fintype ι] (π : ι → unitInterval)
    (A : Finset ι) (b : Bool) :
    (bernoulliDesignMeasure π).real {ω : ι → Bool | ∀ j ∈ A, ω j = b} =
      ∏ j ∈ A, (if b then (π j : ℝ) else 1 - (π j : ℝ)) := by
  have hset : {ω : ι → Bool | ∀ j ∈ A, ω j = b} =
      (A : Set ι).pi (fun _ ↦ ({b} : Set Bool)) := by
    ext ω; simp
  rw [Measure.real, hset, bernoulliDesignMeasure_def, Measure.pi_pi_finset, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  change (bernoulliMeasure true false (π j)).real {b} = if b then (π j : ℝ) else 1 - (π j : ℝ)
  cases b
  · simp [bernoulliMeasure_real_apply_of_notMem_of_mem]
  · simp [bernoulliMeasure_real_apply_of_mem_of_notMem]

/-- Marginal probability `(bernoulliDesignMeasure π).real {ω | ω i = true} = π i`. -/
theorem bernoulliDesignMeasure_real_coord_true {ι : Type*} [Fintype ι] (π : ι → unitInterval)
    (i : ι) :
    (bernoulliDesignMeasure π).real {ω : ι → Bool | ω i = true} = (π i : ℝ) := by
  simpa using bernoulliDesignMeasure_real_finset_eq π {i} true

/-- Marginal probability `(bernoulliDesignMeasure π).real {ω | ω i = false} = 1 - π i`. -/
theorem bernoulliDesignMeasure_real_coord_false {ι : Type*} [Fintype ι] (π : ι → unitInterval)
    (i : ι) :
    (bernoulliDesignMeasure π).real {ω : ι → Bool | ω i = false} = 1 - (π i : ℝ) := by
  simpa using bernoulliDesignMeasure_real_finset_eq π {i} false

/-- Pairwise covariance matrix of `boolIndicator bernoulliCoord` under `bernoulliDesignMeasure π`
is the diagonal matrix `Matrix.diagonal (fun i ↦ π_i * (1 - π_i))`. -/
theorem covMatrixOfRV_bernoulliDesignMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    (π : ι → unitInterval) :
    covMatrixOfRV (bernoulliDesignMeasure π) (boolIndicator (bernoulliCoord (ι := ι))) =
      Matrix.diagonal (fun i ↦ (π i : ℝ) * (1 - (π i : ℝ))) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [covMatrixOfRV_apply, Matrix.diagonal_apply_eq,
      covariance_self (measurable_boolIndicator measurable_bernoulliCoord i).aemeasurable,
      variance_boolIndicator_eq measurable_bernoulliCoord i]
    simp only [bernoulliCoord_apply]
    rw [bernoulliDesignMeasure_real_coord_true]
  · rw [Matrix.diagonal_apply_ne _ hij]
    exact covMatrixOfRV_eq_zero_of_not_mem (hasDependencyNeighborhoods_boolIndicator_bernoulli π)
      (boolIndicator_mem_Icc _) (i := i) (j := j) (Finset.notMem_singleton.mpr (Ne.symm hij))

end BernoulliDesignMeasure

end Papers.arxiv_2608_15333
