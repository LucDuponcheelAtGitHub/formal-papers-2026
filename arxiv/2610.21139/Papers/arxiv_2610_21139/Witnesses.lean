module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Swati Gupta, Tianjiao Li, "When is a better
   LLM worth paying for? Stochastic Optimization with Switching Mixed-Fidelity Oracles",
   arXiv:2610.21139v1, https://arxiv.org/abs/2610.21139. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_21139.Applications
public import Papers.arxiv_2610_21139.BiasedSge
public import Papers.arxiv_2610_21139.BudgetedBlocks
public import Papers.arxiv_2610_21139.BudgetedCertification
public import Papers.arxiv_2610_21139.BudgetedCost
public import Papers.arxiv_2610_21139.KnownBiasSwitching
public import Papers.arxiv_2610_21139.RecursiveRegularization
public import Papers.arxiv_2610_21139.RrSgeSubroutine

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Concrete Non-Vacuity Witnesses on `EuclideanSpace ℝ (Fin 2)`

Unconditional, genuinely non-degenerate witness theorems on `EuclideanSpace ℝ (Fin 2)` and
two-oracle pools `Fin 2` (`x₀ ≠ xStar`, distinct positive costs, biases, and variances) for all
main theorems and subroutines in Swati Gupta and Tianjiao Li, *When is a better LLM worth paying
for? Stochastic Optimization with Switching Mixed-Fidelity Oracles*, `arXiv:2610.21139v1`
(`main_arXiv.tex`), proved under standard Lean axioms.

## Main declarations

- `noisyLabelOracle_nonvacuity_witness`: Section 2.1 2D GLM noisy-label oracle witness.
- `missingCovOracle_nonvacuity_witness`: Section 2.2 2D GLM missing-covariate oracle witness.
- `linReg_missingCovOracle_nonvacuity_witness`: Section 2.2 2D linear-regression witness.
- `biasedSge_nonvacuity_witness`: Theorem 1 and Section 3.2 SGE contraction witness.
- `knownBias_nonvacuity_witness`: Proposition 1, Remark 1, and Section 4 switching witness.
- `rr_and_rrSge_nonvacuity_witness`: Proposition 3 and Theorem 2 multi-level (`S = 2`) witness.
- `budgeted_blocks_and_correctness_nonvacuity_witness`: Lemmas 2–3 and Proposition 2 witness.
- `budgeted_cost_and_u_shape_nonvacuity_witness`: Lemma 5, Theorem 3, and Corollary 2 witness.
-/

public section

namespace Papers.arxiv_2610_21139

open MeasureTheory Set
open scoped ENNReal

section Helpers

private lemma unif2_isProbability (ν : Measure (Fin 2))
    (hν : ν = (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1) :
    IsProbabilityMeasure ν := by
  subst hν
  refine ⟨?_⟩
  simp [ENNReal.inv_two_add_inv_two]

private lemma integral_unif2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (ν : Measure (Fin 2))
    (hν : ν = (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1)
    (g : Fin 2 → E) :
    ∫ i, g i ∂ν = (1 / 2 : ℝ) • g 0 + (1 / 2 : ℝ) • g 1 := by
  subst hν
  have h0 : Integrable g ((1 / 2 : ℝ≥0∞) • Measure.dirac (0 : Fin 2)) :=
    (integrable_dirac (by simp)).smul_measure (by norm_num)
  have h1 : Integrable g ((1 / 2 : ℝ≥0∞) • Measure.dirac (1 : Fin 2)) :=
    (integrable_dirac (by simp)).smul_measure (by norm_num)
  rw [integral_add_measure h0 h1, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  norm_num

private lemma memLp_unif2 {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (ν : Measure (Fin 2)) [IsProbabilityMeasure ν] (g : Fin 2 → E) (p : ℝ≥0∞) :
    MemLp g p ν := by
  refine MemLp.of_bound (measurable_of_finite g).aestronglyMeasurable (‖g 0‖ + ‖g 1‖)
    (Filter.Eventually.of_forall fun i ↦ ?_)
  fin_cases i
  · exact le_add_of_nonneg_right (norm_nonneg _)
  · exact le_add_of_nonneg_left (norm_nonneg _)

private lemma integrable_unif2 {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (ν : Measure (Fin 2)) [IsProbabilityMeasure ν] (g : Fin 2 → E) :
    Integrable g ν :=
  memLp_one_iff_integrable.mp (memLp_unif2 ν g 1)

private noncomputable def glmTheta : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  fun i ↦ Real.sqrt 2 • EuclideanSpace.single i (1 : ℝ)

private noncomputable def glmXStar : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single 0 (1 : ℝ)

private noncomputable def glmY : Fin 2 → ℝ :=
  fun i ↦ inner ℝ (glmTheta i) glmXStar

private noncomputable def glmThetaTilde : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  fun i ↦ if i = 0 then (3 / 2 : ℝ) • glmTheta 0 else glmTheta 1

private lemma glmXStar_ne_zero : glmXStar ≠ 0 := by
  intro h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
  simp [glmXStar] at h0

private lemma norm_glmXStar : ‖glmXStar‖ = 1 := by
  simp [glmXStar, PiLp.norm_single]

private lemma inner_glmTheta (i : Fin 2) (w : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (glmTheta i) w = Real.sqrt 2 * w i := by
  rw [glmTheta, real_inner_smul_left, EuclideanSpace.inner_single_left]
  simp

private lemma inner_glmTheta_zero_xStar : inner ℝ (glmTheta 0) glmXStar = Real.sqrt 2 := by
  rw [inner_glmTheta]
  simp [glmXStar]

private lemma inner_glmTheta_one_xStar : inner ℝ (glmTheta 1) glmXStar = 0 := by
  rw [inner_glmTheta]
  simp [glmXStar]

private lemma glmY_zero : glmY 0 = Real.sqrt 2 := inner_glmTheta_zero_xStar
private lemma glmY_one : glmY 1 = 0 := inner_glmTheta_one_xStar
private lemma glmThetaTilde_zero : glmThetaTilde 0 = (3 / 2 : ℝ) • glmTheta 0 := rfl
private lemma glmThetaTilde_one : glmThetaTilde 1 = glmTheta 1 := by simp [glmThetaTilde]

private lemma covQuad_glmTheta (ν : Measure (Fin 2))
    (hν : ν = (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1)
    (w : EuclideanSpace ℝ (Fin 2)) :
    covQuad ν glmTheta w = ‖w‖ ^ 2 := by
  have hcov : covQuad ν glmTheta w = ∫ i, (inner ℝ (glmTheta i) w) ^ 2 ∂ν := rfl
  rw [hcov, integral_unif2 ν hν]
  simp only [smul_eq_mul, inner_glmTheta, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]
  ring

private lemma glmTheta_h4m (ν : Measure (Fin 2)) (w : EuclideanSpace ℝ (Fin 2)) :
    ∫ i, ‖glmTheta i‖ ^ 2 * (inner ℝ (glmTheta i) w) ^ 2 ∂ν ≤
      2 * covQuad ν glmTheta w := by
  have hnorm : ∀ i : Fin 2, ‖glmTheta i‖ ^ 2 = 2 := fun i ↦ by
    rw [glmTheta, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), PiLp.norm_single,
      norm_one, mul_one, Real.sq_sqrt (by norm_num)]
  have hcov : covQuad ν glmTheta w = ∫ i, (inner ℝ (glmTheta i) w) ^ 2 ∂ν := rfl
  simp_rw [hnorm, integral_const_mul]
  rw [hcov]

private lemma glmThetaTilde_ne : glmThetaTilde ≠ glmTheta := by
  intro h
  have h0 := congrArg (fun f : Fin 2 → EuclideanSpace ℝ (Fin 2) ↦ inner ℝ (f 0) glmXStar) h
  rw [glmThetaTilde_zero, real_inner_smul_left, inner_glmTheta_zero_xStar] at h0
  have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  linarith

private lemma glmThetaTilde_h4m (ν : Measure (Fin 2))
    (hν : ν = (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1)
    (w : EuclideanSpace ℝ (Fin 2)) :
    ∫ i, ‖glmThetaTilde i‖ ^ 2 * (inner ℝ (glmThetaTilde i) w) ^ 2 ∂ν ≤
      11 * covQuad ν glmTheta w := by
  have hn0 : ‖glmThetaTilde 0‖ ^ 2 = 9 / 2 := by
    rw [glmThetaTilde_zero, glmTheta, smul_smul, norm_smul,
      Real.norm_of_nonneg (by positivity), PiLp.norm_single, norm_one, mul_one, mul_pow,
      Real.sq_sqrt (by norm_num)]
    norm_num
  have hn1 : ‖glmThetaTilde 1‖ ^ 2 = 2 := by
    rw [glmThetaTilde_one, glmTheta, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      PiLp.norm_single, norm_one, mul_one, Real.sq_sqrt (by norm_num)]
  rw [integral_unif2 ν hν, hn0, hn1, glmThetaTilde_zero, glmThetaTilde_one,
    covQuad_glmTheta ν hν, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [smul_eq_mul, real_inner_smul_left, inner_glmTheta, mul_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]

private noncomputable def quadObj : EuclideanSpace ℝ (Fin 2) → ℝ :=
  fun x ↦ ‖x‖ ^ 2 / 2

private lemma quadObj_eq :
    quadObj = fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ) / 2 * ‖x - 0‖ ^ 2 := by
  funext x
  simp [quadObj, div_eq_inv_mul, mul_comm]

private lemma quadObj_ssc : IsSmoothStronglyConvex 1 1 quadObj := by
  rw [quadObj_eq]
  exact isSmoothStronglyConvex_half_mul_norm_sub_sq zero_lt_one 0

private lemma quadObj_isMinOn : IsMinOn quadObj Set.univ 0 := by
  intro x _
  change quadObj 0 ≤ quadObj x
  dsimp only [quadObj]
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div]
  exact div_nonneg (sq_nonneg ‖x‖) zero_le_two

private lemma quadObj_grad_zero : gradient quadObj 0 = 0 := by
  rw [quadObj_eq, gradient_half_mul_norm_sub_sq]
  simp

private lemma isMixedFidelityOracle_quadNoise (ν : Measure (Fin 2)) [IsProbabilityMeasure ν]
    (b e : EuclideanSpace ℝ (Fin 2)) (he : ‖e‖ ≤ 1) (ζ η : Fin 2 → ℝ)
    (hζ : ∫ ξ, ζ ξ ∂ν = 0) (hη : ∫ ξ, η ξ ∂ν = 0) {cost : ℝ} (hcost : 0 ≤ cost) :
    IsMixedFidelityOracle ν Set.univ quadObj (quadObj 0)
      { query := fun x ξ ↦ (1 + ζ ξ) • x + b + η ξ • e
        cost := cost
        bias := ‖b‖
        stateModulus := 4 * ∫ ξ, (ζ ξ) ^ 2 ∂ν
        residualVarSq := 2 * ∫ ξ, (η ξ) ^ 2 ∂ν } := by
  let so : StochasticOracle 2 (Fin 2) :=
    { query := fun x ξ ↦ (1 + ζ ξ) • x + b + η ξ • e
      cost := cost
      bias := ‖b‖
      stateModulus := 4 * ∫ ξ, (ζ ξ) ^ 2 ∂ν
      residualVarSq := 2 * ∫ ξ, (η ξ) ^ 2 ∂ν }
  change IsMixedFidelityOracle ν Set.univ quadObj (quadObj 0) so
  have hmean : ∀ x : EuclideanSpace ℝ (Fin 2), so.meanGrad ν x = x + b := fun x ↦ by
    rw [StochasticOracle.meanGrad_def]
    have h1 : Integrable (fun ξ : Fin 2 ↦ (1 + ζ ξ) • x + b) ν := integrable_unif2 ν _
    have h2 : Integrable (fun ξ : Fin 2 ↦ η ξ • e) ν := integrable_unif2 ν _
    change ∫ ξ, ((1 + ζ ξ) • x + b + η ξ • e) ∂ν = x + b
    rw [integral_add h1 h2,
      integral_add (integrable_unif2 ν (fun ξ : Fin 2 ↦ (1 + ζ ξ) • x)) (integrable_const b),
      integral_smul_const, integral_smul_const,
      integral_add (integrable_const (1 : ℝ)) (integrable_unif2 ν ζ),
      integral_const, hζ, hη, probReal_univ, smul_eq_mul, mul_one, add_zero, one_smul, zero_smul,
      add_zero, integral_const, probReal_univ, one_smul]
  refine ⟨hcost, norm_nonneg b, mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ sq_nonneg _),
    mul_nonneg zero_le_two (integral_nonneg fun _ ↦ sq_nonneg _), ?_,
    fun x _ ↦ memLp_unif2 ν _ 2, fun x _ ↦ ?_, fun x _ ↦ ?_⟩
  · change Measurable fun p : EuclideanSpace ℝ (Fin 2) × Fin 2 ↦
      (1 + ζ p.2) • p.1 + b + η p.2 • e
    exact (((measurable_const.add ((measurable_of_finite ζ).comp measurable_snd)).smul
      measurable_fst).add measurable_const).add
      (((measurable_of_finite η).comp measurable_snd).smul measurable_const)
  · rw [hmean x, quadObj_eq, gradient_half_mul_norm_sub_sq, one_smul, sub_zero,
      add_sub_cancel_left]
  · rw [hmean x]
    have hpt : ∀ ξ : Fin 2, ‖so.query x ξ - (x + b)‖ ^ 2 ≤
        2 * ((ζ ξ) ^ 2 * ‖x‖ ^ 2) + 2 * ((η ξ) ^ 2 * 1) := fun ξ ↦ by
      have hsub : so.query x ξ - (x + b) = ζ ξ • x + η ξ • e := by
        change (1 + ζ ξ) • x + b + η ξ • e - (x + b) = _
        rw [add_smul, one_smul]
        abel
      rw [hsub]
      have htri := norm_add_le (ζ ξ • x) (η ξ • e)
      have hsq1 : ‖ζ ξ • x‖ ^ 2 = (ζ ξ) ^ 2 * ‖x‖ ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      have hsq2 : ‖η ξ • e‖ ^ 2 ≤ (η ξ) ^ 2 * 1 := by
        rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        exact mul_le_mul_of_nonneg_left
          (((sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr he).trans_eq (one_pow 2)) (sq_nonneg _)
      nlinarith [norm_nonneg (ζ ξ • x + η ξ • e), norm_nonneg (ζ ξ • x), norm_nonneg (η ξ • e),
        sq_nonneg (‖ζ ξ • x‖ - ‖η ξ • e‖)]
    refine (integral_mono (integrable_unif2 ν _)
      (((integrable_unif2 ν _).mul_const _).const_mul 2 |>.add
        ((integrable_unif2 ν _).mul_const _ |>.const_mul 2)) hpt).trans_eq ?_
    rw [integral_add (((integrable_unif2 ν _).mul_const _).const_mul 2)
      (((integrable_unif2 ν _).mul_const _).const_mul 2),
      integral_const_mul, integral_const_mul, integral_mul_const, integral_mul_const, mul_one]
    have hgap : quadObj x - quadObj 0 = ‖x‖ ^ 2 / 2 := by simp [quadObj]
    rw [hgap]
    dsimp only [so]
    ring

private def sign2 : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else -1

private lemma integral_sign2 (ν : Measure (Fin 2))
    (hν : ν = (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1) :
    ∫ i, sign2 i ∂ν = 0 := by
  rw [integral_unif2 ν hν]
  simp [sign2]

private lemma integral_sign2_sq (ν : Measure (Fin 2))
    (hν : ν = (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1) :
    ∫ i, (sign2 i) ^ 2 ∂ν = 1 := by
  rw [integral_unif2 ν hν]
  norm_num [sign2]

private noncomputable def unif2Meas : Measure (Fin 2) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1

/-- Two-oracle `Fin 2` stochastic gradient pool on `EuclideanSpace ℝ (Fin 2)` under the uniform
probability measure on `Fin 2`, with distinct positive costs (`1 ≠ 10`), biases
(`1/8000 ≠ 1/6000`), state-dependent variance moduli (`4 ≠ 16`), and residual variances
(`2 ≠ 8`). -/
noncomputable def twoOraclePool : Fin 2 → StochasticOracle 2 (Fin 2) :=
  let ν : Measure (Fin 2) := (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1
  let s2 : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else -1
  fun lam ↦ if lam = 0 then
    { query := fun x ξ ↦ (1 + s2 ξ) • x + (1 / 8000 : ℝ) • EuclideanSpace.single 0 (1 : ℝ) +
        s2 ξ • EuclideanSpace.single 1 (1 : ℝ)
      cost := 1
      bias := ‖(1 / 8000 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖
      stateModulus := 4 * ∫ ξ, (s2 ξ) ^ 2 ∂ν
      residualVarSq := 2 * ∫ ξ, (s2 ξ) ^ 2 ∂ν }
  else
    { query := fun x ξ ↦ (1 + 2 * s2 ξ) • x +
        (1 / 6000 : ℝ) • EuclideanSpace.single 0 (1 : ℝ) +
        (2 * s2 ξ) • EuclideanSpace.single 1 (1 : ℝ)
      cost := 10
      bias := ‖(1 / 6000 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖
      stateModulus := 4 * ∫ ξ, (2 * s2 ξ) ^ 2 ∂ν
      residualVarSq := 2 * ∫ ξ, (2 * s2 ξ) ^ 2 ∂ν }

/-- Definitional unfolding of `twoOraclePool`. -/
theorem twoOraclePool_def :
    twoOraclePool =
      let ν : Measure (Fin 2) :=
        (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1
      let s2 : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else -1
      fun lam ↦ if lam = 0 then
        { query := fun x ξ ↦ (1 + s2 ξ) • x + (1 / 8000 : ℝ) • EuclideanSpace.single 0 (1 : ℝ) +
            s2 ξ • EuclideanSpace.single 1 (1 : ℝ)
          cost := 1
          bias := ‖(1 / 8000 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖
          stateModulus := 4 * ∫ ξ, (s2 ξ) ^ 2 ∂ν
          residualVarSq := 2 * ∫ ξ, (s2 ξ) ^ 2 ∂ν }
      else
        { query := fun x ξ ↦ (1 + 2 * s2 ξ) • x +
            (1 / 6000 : ℝ) • EuclideanSpace.single 0 (1 : ℝ) +
            (2 * s2 ξ) • EuclideanSpace.single 1 (1 : ℝ)
          cost := 10
          bias := ‖(1 / 6000 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖
          stateModulus := 4 * ∫ ξ, (2 * s2 ξ) ^ 2 ∂ν
          residualVarSq := 2 * ∫ ξ, (2 * s2 ξ) ^ 2 ∂ν } := by
  unfold twoOraclePool; rfl

private lemma pool_oracle_props :
    (∀ lam, IsMixedFidelityOracle unif2Meas Set.univ quadObj (quadObj 0) (twoOraclePool lam)) ∧
      ((twoOraclePool 0).cost = 1 ∧ (twoOraclePool 1).cost = 10) ∧
      ((twoOraclePool 0).bias = 1 / 8000 ∧ (twoOraclePool 1).bias = 1 / 6000) ∧
      ((twoOraclePool 0).stateModulus = 4 ∧ (twoOraclePool 1).stateModulus = 16) ∧
      ((twoOraclePool 0).residualVarSq = 2 ∧ (twoOraclePool 1).residualVarSq = 8) := by
  have : IsProbabilityMeasure unif2Meas := unif2_isProbability unif2Meas rfl
  have he : ‖(EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ ≤ 1 := by
    simp [PiLp.norm_single]
  have h2z : ∫ i, (2 * sign2 i) ∂unif2Meas = 0 := by
    rw [integral_const_mul, integral_sign2 unif2Meas rfl, mul_zero]
  have h2sq : ∫ i, (2 * sign2 i) ^ 2 ∂unif2Meas = 4 := by
    simp_rw [mul_pow, integral_const_mul, integral_sign2_sq unif2Meas rfl]
    norm_num
  refine ⟨fun lam ↦ ?_, ⟨rfl, rfl⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · fin_cases lam
    · exact isMixedFidelityOracle_quadNoise unif2Meas _ _ he sign2 sign2
        (integral_sign2 unif2Meas rfl) (integral_sign2 unif2Meas rfl) (by norm_num)
    · exact isMixedFidelityOracle_quadNoise unif2Meas _ _ he _ _ h2z h2z (by norm_num)
  · change ‖(1 / 8000 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 / 8000
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8000), PiLp.norm_single]
    norm_num
  · change ‖(1 / 6000 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 / 6000
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 6000), PiLp.norm_single]
    norm_num
  · change 4 * ∫ ξ, (sign2 ξ) ^ 2 ∂unif2Meas = 4
    simp [integral_sign2_sq unif2Meas rfl]
  · change 4 * ∫ ξ, (2 * sign2 ξ) ^ 2 ∂unif2Meas = 16
    simp [h2sq]; norm_num
  · change 2 * ∫ ξ, (sign2 ξ) ^ 2 ∂unif2Meas = 2
    simp [integral_sign2_sq unif2Meas rfl]
  · change 2 * ∫ ξ, (2 * sign2 ξ) ^ 2 ∂unif2Meas = 8
    simp [h2sq]; norm_num

private lemma logb_four_sixteen : Real.logb 4 16 = 2 := by
  rw [show (16 : ℝ) = (4 : ℝ) ^ (2 : ℝ) by norm_num, Real.logb_rpow (by norm_num) (by norm_num)]

private lemma rrSgeBiasAdm_pool (lam : Fin 2) {b : ℝ}
    (hb : b = if lam = 0 then (1 / 8000 : ℝ) else 1 / 6000) {k : ℕ} (hk : k < 2) :
    rrSgeBiasAdm 1 1 (stageRadius 1 k) b := by
  have hS : rrLevelCount 1 1 = 1 := by
    rw [rrLevelCount_def, div_one, Real.logb_one, Nat.ceil_zero]
  rw [rrSgeBiasAdm_iff, hS, Nat.cast_one, mul_one, div_one, stageRadius_def, rrBiasConst_def]
  have hb_le : b ≤ 1 / 6000 := by
    rw [hb]
    split_ifs <;> norm_num
  have hle : Real.sqrt ((2 : ℝ) ^ k) ≤ 2 := by
    have hk2 : (2 : ℝ) ^ k ≤ 2 ^ 2 := by
      interval_cases k <;> norm_num
    exact (Real.sqrt_le_sqrt hk2).trans_eq (by
      rw [show (2 : ℝ) ^ 2 = 2 ^ 2 from rfl, Real.sqrt_sq (by norm_num)])
  have hpos : 0 < Real.sqrt ((2 : ℝ) ^ k) := Real.sqrt_pos.mpr (by positivity)
  have hr : (1 / 6000 : ℝ) ≤ (1 / 2500 : ℝ) * (1 / Real.sqrt ((2 : ℝ) ^ k)) := by
    rw [mul_one_div, le_div_iff₀ hpos]
    linarith
  exact hb_le.trans hr

private lemma exists_mem_noFalseEliminationEvent_pool
    (stageCost : Fin 2 → ℕ → ℝ) (B : ℝ) :
    ∃ ω : Fin 4 → Fin 2 → BlockTrialSpace (ℕ → Fin 2) (ℕ → (ℕ → Fin 2)),
      ω ∈ noFalseEliminationEvent Set.univ Set.univ_nonempty isClosed_univ convex_univ 1 1
        quadObj
        (sgeContractSubroutine Set.univ Set.univ_nonempty isClosed_univ convex_univ 1 1
          twoOraclePool)
        (rrSgeSubroutine Set.univ Set.univ_nonempty isClosed_univ convex_univ 1 1 twoOraclePool)
        stageCost B 1 2 2 (fun lam ↦ (twoOraclePool lam).bias) (sgeBiasAdm 1)
        (rrSgeBiasAdm 1 1) (EuclideanSpace.single 0 (1 : ℝ)) Finset.univ 4 := by
  have : IsProbabilityMeasure unif2Meas := unif2_isProbability unif2Meas rfl
  set νs := Measure.infinitePi fun _ : ℕ ↦ unif2Meas
  set νp := Measure.infinitePi fun _ : ℕ ↦ Measure.infinitePi fun _ : ℕ ↦ unif2Meas
  set E := noFalseEliminationEvent Set.univ Set.univ_nonempty isClosed_univ convex_univ 1 1
    quadObj
    (sgeContractSubroutine Set.univ Set.univ_nonempty isClosed_univ convex_univ 1 1
      twoOraclePool)
    (rrSgeSubroutine Set.univ Set.univ_nonempty isClosed_univ convex_univ 1 1 twoOraclePool)
    stageCost B 1 2 2 (fun lam ↦ (twoOraclePool lam).bias) (sgeBiasAdm 1)
    (rrSgeBiasAdm 1 1) (EuclideanSpace.single 0 (1 : ℝ)) Finset.univ 4
  by_contra hemp
  rw [not_exists] at hemp
  have hzero : (algMeasure νs νp 4 2).real E = 0 := by
    rw [show E = ∅ from Set.eq_empty_iff_forall_notMem.mpr hemp, measureReal_empty]
  have hso := pool_oracle_props.1
  have hsubC := sgeContract_isDistanceContractionSubroutine Set.univ_nonempty isClosed_univ
    convex_univ quadObj_ssc (Set.mem_univ 0) quadObj_isMinOn quadObj_grad_zero twoOraclePool hso
  have hsubPG := rrSge_isPGReductionSubroutine Set.univ_nonempty isClosed_univ convex_univ
    quadObj_ssc (Set.mem_univ 0) quadObj_isMinOn quadObj_grad_zero twoOraclePool hso
  have hy0 : ‖(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) - 0‖ ^ 2 ≤
      (1 : ℝ) ^ 2 := by
    simp [PiLp.norm_single]
  have hRrep : Nat.ceil (Real.logb 4 (((2 + (Finset.univ : Finset (Fin 2)).card : ℕ) : ℝ) /
      (1 / 4 : ℝ))) ≤ 2 := by
    have hc : (Finset.univ : Finset (Fin 2)).card = 2 := by decide
    rw [hc, show ((2 + 2 : ℕ) : ℝ) / (1 / 4 : ℝ) = 16 by norm_num, logb_four_sixteen]
    norm_num
  have hge := noFalseEliminationEvent_measureReal_ge Set.univ_nonempty isClosed_univ convex_univ
    quadObj_ssc (Set.mem_univ 0) quadObj_isMinOn hsubC hsubPG stageCost B zero_lt_one
    (by norm_num : (0 : ℝ) < 1 / 4) 2 2 (Set.mem_univ (EuclideanSpace.single 0 (1 : ℝ)))
    hy0 (Finset.univ : Finset (Fin 2)) (by decide : 0 < 2 + (Finset.univ : Finset (Fin 2)).card)
    hRrep
  change 1 - 1 / 4 ≤ (algMeasure νs νp 4 2).real E at hge
  linarith

end Helpers

/-! ### 1. Section 2.1: Noisy-label GLM oracle witness -/

/-- Unconditional non-vacuity witness for Section 2.1 (`noisyLabelOracle_nonvacuity_witness`):
on `EuclideanSpace ℝ (Fin 2)` under the uniform probability measure `(1/2) • dirac 0 +`
`(1/2) • dirac 1` on `Fin 2` with `xStar = EuclideanSpace.single 0 1 ≠ 0`, `θ i = √2 • e_i`,
`y i = ⟨θ i, xStar⟩`, and nontrivial noisy labels `yTilde i = y i + 1 ≠ y i`, `noisyLabelOracle`
is a mixed-fidelity oracle with strictly positive bias and variance, and the GLM quadratic lower
bound holds. -/
theorem noisyLabelOracle_nonvacuity_witness :
    let ν : Measure (Fin 2) := (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1
    let v : ℝ → ℝ := fun t ↦ t ^ 2 / 2
    let u : ℝ → ℝ := fun t ↦ t
    let θ : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ Real.sqrt 2 • EuclideanSpace.single i 1
    let xStar : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let y : Fin 2 → ℝ := fun i ↦ inner ℝ (θ i) xStar
    let bLam : Fin 2 → ℝ := fun _ ↦ 1
    let epsLam : Fin 2 → ℝ := fun _ ↦ 0
    let yTilde : Fin 2 → ℝ := fun i ↦ y i + bLam i + epsLam i
    let so := noisyLabelOracle ν θ u xStar bLam epsLam 1 1 2 1
    IsProbabilityMeasure ν ∧ xStar ≠ 0 ∧ yTilde ≠ y ∧
      0 < so.bias ∧ 0 < so.residualVarSq ∧ 0 < so.stateModulus ∧
      IsMixedFidelityOracle ν Set.univ (glmObjective ν θ v y) (glmObjective ν θ v y xStar) so ∧
      (∀ x, (1 : ℝ) / 2 * covQuad ν θ (x - xStar) ≤
        glmObjective ν θ v y x - glmObjective ν θ v y xStar) ∧
      0 < glmObjective ν θ v y 0 - glmObjective ν θ v y xStar := by
  intro ν v u θ xStar y bLam epsLam yTilde so
  have : IsProbabilityMeasure ν := unif2_isProbability ν rfl
  have hv : ∀ t, HasDerivAt v (u t) t := fun t ↦
    ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by simp [u])
  have hu_mono : ∀ a b, (1 : ℝ) * (a - b) ^ 2 ≤ (u a - u b) * (a - b) := fun a b ↦ by
    dsimp only [u]; rw [one_mul, sq]
  have hu_lip : ∀ a b, |u a - u b| ≤ (1 : ℝ) * |a - b| := fun a b ↦ by
    dsimp only [u]; rw [one_mul]
  have hglm : ∫ i, (y i - u (inner ℝ (θ i) xStar)) • θ i ∂ν = 0 := by simp [y, u]
  have heps0 : ∫ i, epsLam i • θ i ∂ν = 0 := by simp [epsLam]
  have hyTilde : yTilde ≠ y := fun h ↦ by
    have h0 := congrFun h 0
    dsimp only [yTilde, bLam, epsLam] at h0
    linarith
  have hmB : ∫ i, bLam i • θ i ∂ν = (1 / 2 : ℝ) • θ 0 + (1 / 2 : ℝ) • θ 1 := by
    rw [integral_unif2 ν rfl]
    simp [bLam]
  have hbias_pos : 0 < so.bias := by
    change 0 < ‖∫ i, bLam i • θ i ∂ν‖
    rw [hmB, norm_pos_iff]
    intro h
    change (1 / 2 : ℝ) • glmTheta 0 + (1 / 2 : ℝ) • glmTheta 1 = 0 at h
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ inner ℝ z glmXStar) h
    rw [inner_zero_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      inner_glmTheta_zero_xStar, inner_glmTheta_one_xStar] at h0
    have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  have hvar_pos : 0 < so.residualVarSq := by
    change 0 < 2 * ∫ i, ‖(bLam i + epsLam i) • θ i - ∫ s, bLam s • θ s ∂ν‖ ^ 2 ∂ν
    rw [hmB, integral_unif2 ν rfl]
    have hdiff0 : (bLam 0 + epsLam 0) • θ 0 - ((1 / 2 : ℝ) • θ 0 + (1 / 2 : ℝ) • θ 1) =
        (1 / 2 : ℝ) • (θ 0 - θ 1) := by
      dsimp only [bLam, epsLam]; module
    have hne0 : (1 / 2 : ℝ) • (θ 0 - θ 1) ≠ 0 := by
      intro h
      change (1 / 2 : ℝ) • (glmTheta 0 - glmTheta 1) = 0 at h
      have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ inner ℝ z glmXStar) h
      rw [inner_zero_left, real_inner_smul_left, inner_sub_left,
        inner_glmTheta_zero_xStar, inner_glmTheta_one_xStar] at h0
      have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      linarith
    have hpos0 : 0 < ‖(bLam 0 + epsLam 0) • θ 0 - ((1 / 2 : ℝ) • θ 0 + (1 / 2 : ℝ) • θ 1)‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr (hdiff0 ▸ hne0))
    have hnn1 : 0 ≤ ‖(bLam 1 + epsLam 1) • θ 1 - ((1 / 2 : ℝ) • θ 0 + (1 / 2 : ℝ) • θ 1)‖ ^ 2 :=
      sq_nonneg _
    simp only [smul_eq_mul]
    linarith
  have horacle : IsMixedFidelityOracle ν Set.univ (glmObjective ν θ v y)
      (glmObjective ν θ v y xStar) so :=
    isMixedFidelityOracle_noisyLabelOracle hv hu_lip (integrable_unif2 ν _) hglm heps0 Set.univ
      hu_mono zero_lt_one (by norm_num) (by norm_num) (measurable_of_finite θ)
      (measurable_of_finite bLam) (measurable_of_finite epsLam) (memLp_unif2 ν θ 4)
      (memLp_unif2 ν _ 2) (memLp_unif2 ν _ 2) (glmTheta_h4m ν)
  have hquad : ∀ x, (1 : ℝ) / 2 * covQuad ν θ (x - xStar) ≤
      glmObjective ν θ v y x - glmObjective ν θ v y xStar := fun x ↦
    glmObjective_sub_ge_covQuad hv hu_lip (memLp_unif2 ν θ 2) (integrable_unif2 ν _) hu_mono
      (by simp [y, u])
  have hgap0 : 0 < glmObjective ν θ v y 0 - glmObjective ν θ v y xStar := by
    have h1 := hquad 0
    have hcov : covQuad ν glmTheta (0 - glmXStar) = covQuad ν glmTheta glmXStar := by
      change ∫ i, (inner ℝ (glmTheta i) (0 - glmXStar)) ^ 2 ∂ν =
        ∫ i, (inner ℝ (glmTheta i) glmXStar) ^ 2 ∂ν
      simp_rw [zero_sub, inner_neg_right, neg_sq]
    change (1 : ℝ) / 2 * covQuad ν glmTheta (0 - glmXStar) ≤ _ at h1
    rw [hcov, covQuad_glmTheta ν rfl, norm_glmXStar] at h1
    linarith
  refine ⟨this, glmXStar_ne_zero, hyTilde, hbias_pos, hvar_pos, ?_, horacle, hquad, hgap0⟩
  change 0 < 4 * (1 : ℝ) ^ 2 * 2 / 1
  norm_num

/-! ### 2. Section 2.2: Missing-covariate GLM and linear-regression witnesses -/

/-- Unconditional non-vacuity witness for Section 2.2 GLM (`missingCovOracle_nonvacuity_witness`):
on the 2D uniform probability space `(Fin 2, ν)` with `xStar = EuclideanSpace.single 0 1 ≠ 0` and
nontrivial completed features `θTilde 0 = (3/2) • θ 0`, `θTilde 1 = θ 1` (`θTilde ≠ θ`),
`missingCovOracle` satisfies `IsMixedFidelityOracle` on `Metric.closedBall xStar 1` with nonzero
optimum bias and residual variance. -/
theorem missingCovOracle_nonvacuity_witness :
    let ν : Measure (Fin 2) := (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1
    let v : ℝ → ℝ := fun t ↦ t ^ 2 / 2
    let u : ℝ → ℝ := fun t ↦ t
    let θ : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ Real.sqrt 2 • EuclideanSpace.single i 1
    let θTilde : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      fun i ↦ if i = 0 then (3 / 2 : ℝ) • θ 0 else θ 1
    let xStar : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let y : Fin 2 → ℝ := fun i ↦ inner ℝ (θ i) xStar
    let X : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall xStar 1
    let so := missingCovOracle ν θTilde u y xStar
      (‖missingCovBiasAtOpt ν θTilde u y xStar‖ +
        curvatureMismatchSup ν θ θTilde u 1 xStar 1 * 1)
      (4 * 1 ^ 2 * 11 / 1) 1
    IsProbabilityMeasure ν ∧ xStar ≠ 0 ∧ θTilde ≠ θ ∧
      missingCovBiasAtOpt ν θTilde u y xStar ≠ 0 ∧
      0 < missingCovResidualVarSq ν θTilde u y xStar ∧
      IsMixedFidelityOracle ν X (glmObjective ν θ v y) (glmObjective ν θ v y xStar) so := by
  intro ν v u θ θTilde xStar y X so
  have : IsProbabilityMeasure ν := unif2_isProbability ν rfl
  have hv : ∀ t, HasDerivAt v (u t) t := fun t ↦
    ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by simp [u])
  have hu_mono : ∀ a b, (1 : ℝ) * (a - b) ^ 2 ≤ (u a - u b) * (a - b) := fun a b ↦ by
    dsimp only [u]; rw [one_mul, sq]
  have hu_lip : ∀ a b, |u a - u b| ≤ (1 : ℝ) * |a - b| := fun a b ↦ by
    dsimp only [u]; rw [one_mul]
  have hglm : ∫ i, (y i - u (inner ℝ (θ i) xStar)) • θ i ∂ν = 0 := by simp [y, u]
  have hbias_eq : missingCovBiasAtOpt ν θTilde u y xStar = (3 / 4 : ℝ) • xStar := by
    have hmb : missingCovBiasAtOpt ν θTilde u y xStar =
        ∫ i, (u (inner ℝ (θTilde i) xStar) - y i) • θTilde i ∂ν := rfl
    rw [hmb, integral_unif2 ν rfl]
    change (1 / 2 : ℝ) • (inner ℝ (glmThetaTilde 0) glmXStar - glmY 0) • glmThetaTilde 0 +
      (1 / 2 : ℝ) • (inner ℝ (glmThetaTilde 1) glmXStar - glmY 1) • glmThetaTilde 1 =
      (3 / 4 : ℝ) • glmXStar
    rw [glmThetaTilde_zero, glmThetaTilde_one, glmY_zero, glmY_one, real_inner_smul_left,
      inner_glmTheta_zero_xStar, inner_glmTheta_one_xStar, sub_self, zero_smul, smul_zero, add_zero,
      show (3 / 2 * Real.sqrt 2 - Real.sqrt 2) = (1 / 2 : ℝ) * Real.sqrt 2 by ring,
      glmTheta, smul_smul, smul_smul, smul_smul]
    congr 1
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hbias_ne : missingCovBiasAtOpt ν θTilde u y xStar ≠ 0 := by
    rw [hbias_eq]
    exact smul_ne_zero (by norm_num) glmXStar_ne_zero
  have hvar_pos : 0 < missingCovResidualVarSq ν θTilde u y xStar := by
    have hmrv : missingCovResidualVarSq ν θTilde u y xStar =
        ∫ i, ‖(u (inner ℝ (θTilde i) xStar) - y i) • θTilde i -
          missingCovBiasAtOpt ν θTilde u y xStar‖ ^ 2 ∂ν := rfl
    rw [hmrv, hbias_eq, integral_unif2 ν rfl]
    have hnorm0 : ‖(u (inner ℝ (θTilde 0) xStar) - y 0) • θTilde 0 - (3 / 4 : ℝ) • xStar‖ ^ 2 =
        (3 / 4 : ℝ) ^ 2 := by
      have hvec : (u (inner ℝ (θTilde 0) xStar) - y 0) • θTilde 0 - (3 / 4 : ℝ) • xStar =
          (3 / 4 : ℝ) • glmXStar := by
        change (inner ℝ (glmThetaTilde 0) glmXStar - glmY 0) • glmThetaTilde 0 -
          (3 / 4 : ℝ) • glmXStar = _
        rw [glmThetaTilde_zero, glmY_zero, real_inner_smul_left, inner_glmTheta_zero_xStar,
          glmTheta, smul_smul, smul_smul]
        have hcoef : (3 / 2 * Real.sqrt 2 - Real.sqrt 2) * (3 / 2) * Real.sqrt 2 = 3 / 2 := by
          linear_combination (3 / 4 : ℝ) * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
        rw [hcoef]
        change (3 / 2 : ℝ) • glmXStar - (3 / 4 : ℝ) • glmXStar = (3 / 4 : ℝ) • glmXStar
        module
      rw [hvec, norm_smul, Real.norm_of_nonneg (by norm_num), norm_glmXStar, mul_one]
    rw [hnorm0]
    have hnn1 : 0 ≤ ‖(u (inner ℝ (θTilde 1) xStar) - y 1) • θTilde 1 -
        (3 / 4 : ℝ) • xStar‖ ^ 2 := sq_nonneg _
    simp only [smul_eq_mul]
    linarith
  have horacle : IsMixedFidelityOracle ν X (glmObjective ν θ v y)
      (glmObjective ν θ v y xStar) so :=
    isMixedFidelityOracle_missingCovOracle hv hu_mono hu_lip (memLp_unif2 ν θ 2)
      (integrable_unif2 ν _) hglm X zero_lt_one (by norm_num) zero_le_one zero_le_one
      (measurable_of_finite θTilde) (measurable_of_finite y) (memLp_unif2 ν θTilde 4)
      (memLp_unif2 ν _ 2) (fun x hx ↦ mem_closedBall_iff_norm.mp hx) (glmThetaTilde_h4m ν rfl)
  exact ⟨this, glmXStar_ne_zero, glmThetaTilde_ne, hbias_ne, hvar_pos, horacle⟩

/-- Unconditional non-vacuity witness for Section 2.2 linear regression
(`linReg_missingCovOracle_nonvacuity_witness`): on `(Fin 2, ν)` with `θTilde ≠ θ`,
`fluctuationSecondMomentOp ν θTilde ≠ 0`, and `covQuad ν θ v = ‖v‖ ^ 2` (`μ = 1`),
`missingCovOracle` satisfies `IsMixedFidelityOracle` for linear regression. -/
theorem linReg_missingCovOracle_nonvacuity_witness :
    let ν : Measure (Fin 2) := (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1
    let θ : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ Real.sqrt 2 • EuclideanSpace.single i 1
    let θTilde : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      fun i ↦ if i = 0 then (3 / 2 : ℝ) • θ 0 else θ 1
    let xStar : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let y : Fin 2 → ℝ := fun i ↦ inner ℝ (θ i) xStar
    let X : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall xStar 1
    let so := missingCovOracle ν θTilde id y xStar
      (‖missingCovBiasAtOpt ν θTilde id y xStar‖ + ‖covOp ν θTilde - covOp ν θ‖ * 1)
      (4 * ‖fluctuationSecondMomentOp ν θTilde‖ / 1) 1
    IsProbabilityMeasure ν ∧ xStar ≠ 0 ∧ θTilde ≠ θ ∧
      fluctuationSecondMomentOp ν θTilde ≠ 0 ∧
      missingCovBiasAtOpt ν θTilde id y xStar ≠ 0 ∧
      IsMixedFidelityOracle ν X (glmObjective ν θ (fun t ↦ t ^ 2 / 2) y)
        (glmObjective ν θ (fun t ↦ t ^ 2 / 2) y xStar) so := by
  intro ν θ θTilde xStar y X so
  have : IsProbabilityMeasure ν := unif2_isProbability ν rfl
  have hglm : ∫ i, (y i - inner ℝ (θ i) xStar) • θ i ∂ν = 0 := by simp [y]
  have hμ_cov : ∀ w : EuclideanSpace ℝ (Fin 2), 1 * ‖w‖ ^ 2 ≤ covQuad ν θ w := fun w ↦ by
    change 1 * ‖w‖ ^ 2 ≤ covQuad ν glmTheta w
    rw [one_mul, covQuad_glmTheta ν rfl]
  have hcov_eq : covOp ν θTilde xStar = (9 / 4 : ℝ) • xStar := by
    rw [covOp_apply (memLp_unif2 ν θTilde 2) xStar, integral_unif2 ν rfl]
    change (1 / 2 : ℝ) • (inner ℝ (glmThetaTilde 0) glmXStar) • glmThetaTilde 0 +
      (1 / 2 : ℝ) • (inner ℝ (glmThetaTilde 1) glmXStar) • glmThetaTilde 1 =
      (9 / 4 : ℝ) • glmXStar
    rw [glmThetaTilde_zero, glmThetaTilde_one, real_inner_smul_left, inner_glmTheta_zero_xStar,
      inner_glmTheta_one_xStar, zero_smul, smul_zero, add_zero, glmTheta, smul_smul, smul_smul,
      smul_smul]
    congr 1
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hfluct_ne : fluctuationSecondMomentOp ν θTilde ≠ 0 := by
    intro hzero
    have hinner := integral_norm_outerProdFluctuation_sq_eq (memLp_unif2 ν θTilde 4) xStar
    rw [hzero, zero_apply, inner_zero_right] at hinner
    have hpos : 0 < ∫ i, ‖outerProdFluctuation ν θTilde i xStar‖ ^ 2 ∂ν := by
      rw [integral_unif2 ν rfl]
      have h0 : outerProdFluctuation ν θTilde 0 xStar = (9 / 4 : ℝ) • glmXStar := by
        have hfl : outerProdFluctuation ν θTilde 0 xStar =
            InnerProductSpace.rankOne ℝ (θTilde 0) (θTilde 0) xStar - covOp ν θTilde xStar := rfl
        rw [hfl, InnerProductSpace.rankOne_apply, hcov_eq]
        change (inner ℝ (glmThetaTilde 0) glmXStar) • glmThetaTilde 0 - (9 / 4 : ℝ) • glmXStar = _
        rw [glmThetaTilde_zero, real_inner_smul_left, inner_glmTheta_zero_xStar, glmTheta,
          smul_smul, smul_smul]
        have hcoef : 3 / 2 * Real.sqrt 2 * (3 / 2) * Real.sqrt 2 = 9 / 2 := by
          linear_combination (9 / 4 : ℝ) * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
        rw [hcoef]
        change (9 / 2 : ℝ) • glmXStar - (9 / 4 : ℝ) • glmXStar = (9 / 4 : ℝ) • glmXStar
        module
      have hp0 : 0 < ‖outerProdFluctuation ν θTilde 0 xStar‖ ^ 2 := by
        rw [h0, norm_smul, Real.norm_of_nonneg (by norm_num), norm_glmXStar, mul_one]
        norm_num
      have hnn1 : 0 ≤ ‖outerProdFluctuation ν θTilde 1 xStar‖ ^ 2 := sq_nonneg _
      simp only [smul_eq_mul]
      linarith
    linarith
  have hbias_ne : missingCovBiasAtOpt ν θTilde id y xStar ≠ 0 := by
    intro hzero
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ inner ℝ z xStar) hzero
    rw [inner_zero_left] at h0
    have hpos : 0 < inner ℝ (missingCovBiasAtOpt ν θTilde id y xStar) xStar := by
      have hmb : missingCovBiasAtOpt ν θTilde id y xStar =
          ∫ i, (id (inner ℝ (θTilde i) xStar) - y i) • θTilde i ∂ν := rfl
      rw [hmb, integral_unif2 ν rfl]
      change 0 < inner ℝ ((1 / 2 : ℝ) • (inner ℝ (glmThetaTilde 0) glmXStar - glmY 0) •
        glmThetaTilde 0 + (1 / 2 : ℝ) • (inner ℝ (glmThetaTilde 1) glmXStar - glmY 1) •
        glmThetaTilde 1) glmXStar
      rw [glmThetaTilde_zero, glmThetaTilde_one, glmY_zero, glmY_one, real_inner_smul_left,
        inner_glmTheta_zero_xStar, inner_glmTheta_one_xStar, sub_self, zero_smul, smul_zero,
        add_zero, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
        inner_glmTheta_zero_xStar]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    linarith
  have horacle : IsMixedFidelityOracle ν X (glmObjective ν θ (fun t ↦ t ^ 2 / 2) y)
      (glmObjective ν θ (fun t ↦ t ^ 2 / 2) y xStar) so :=
    isMixedFidelityOracle_linReg_missingCovOracle X zero_lt_one zero_le_one zero_le_one
      (measurable_of_finite θTilde) (measurable_of_finite y) (memLp_unif2 ν θ 2)
      (memLp_unif2 ν θTilde 4) (integrable_unif2 ν _) (memLp_unif2 ν _ 2)
      (fun x hx ↦ mem_closedBall_iff_norm.mp hx) hglm hμ_cov
  exact ⟨this, glmXStar_ne_zero, glmThetaTilde_ne, hfluct_ne, hbias_ne, horacle⟩

/-! ### 3. Section 3 & Section 4: Biased SGE and Known-Bias Switching Witnesses -/

/-- Unconditional non-vacuity witness for Theorem 1 and Section 3.2
(`biasedSge_nonvacuity_witness`): on `EuclideanSpace ℝ (Fin 2)` with `X = Set.univ`,
`f(x) = ‖x‖² / 2` (`μ = 1, L = 1, xStar = 0`), `x₀ = EuclideanSpace.single 0 1 ≠ 0`, `R = 1`,
nontrivial `stateDepQuadraticOracle` (`cL = 2 > 0`, `bias = 1 / 8000 > 0`), and
`η₀ = sgeEtaMin 1 1 so.stateModulus 1`, `biasedSge_rate`, `biasedSge_rate_of_grad_eq_zero`,
`biasedSge_contraction`, and `sgeContract_isDistanceContractionSubroutine` all hold. -/
theorem biasedSge_nonvacuity_witness :
    let ν : Measure (Fin 2) := (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1
    let X : Set (EuclideanSpace ℝ (Fin 2)) := Set.univ
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
    let x₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let b : EuclideanSpace ℝ (Fin 2) := (1 / 8000 : ℝ) • EuclideanSpace.single 0 1
    let ζ : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else -1
    let so := stateDepQuadraticOracle ν 1 0 b ζ 1
    let η₀ := sgeEtaMin 1 1 so.stateModulus 1
    let k := sgeIterCount 1 1 so.stateModulus so.residualVarSq ‖x₀ - 0‖
    let P := Measure.infinitePi fun _ : ℕ ↦ Measure.pi fun _ : Fin 1 ↦ ν
    let soPool : Fin 2 → StochasticOracle 2 (Fin 2) :=
      fun lam ↦ if lam = 0 then so else exactGradientOracle (Fin 2) f 10
    IsProbabilityMeasure ν ∧ x₀ ≠ 0 ∧ 0 < so.stateModulus ∧ 0 < so.bias ∧
      IsSmoothStronglyConvex 1 1 f ∧ IsMinOn f X 0 ∧ gradient f 0 = 0 ∧
      IsMixedFidelityOracle ν X f (f 0) so ∧
      (∫ ω, (f (sgeTrajX X Set.univ_nonempty isClosed_univ convex_univ 1 η₀ so 1 x₀ k ω) - f 0) ∂P ≤
        (72 * 1 / ((k : ℝ) * ((k : ℝ) + 2)) +
          162 * so.stateModulus / ((1 : ℝ) * (k : ℝ) * ((k : ℝ) + 2)) +
          486 * so.stateModulus ^ 2 / (1 * (1 : ℝ) ^ 2 * (k : ℝ) * ((k : ℝ) + 2))) *
            ‖x₀ - 0‖ ^ 2 +
        (2 / (9 * (k : ℝ) * ((k : ℝ) + 2))) * (f x₀ - f 0) +
        (192 * so.residualVarSq) / (1 * (1 : ℝ) * ((k : ℝ) + 2)) +
        216 * so.bias ^ 2 / 1) ∧
      (∫ ω, (f (sgeTrajX X Set.univ_nonempty isClosed_univ convex_univ 1 η₀ so 1 x₀ k ω) - f 0) ∂P ≤
        (73 * 1 / ((k : ℝ) * ((k : ℝ) + 2)) +
          162 * so.stateModulus / ((1 : ℝ) * (k : ℝ) * ((k : ℝ) + 2)) +
          486 * so.stateModulus ^ 2 / (1 * (1 : ℝ) ^ 2 * (k : ℝ) * ((k : ℝ) + 2))) *
            ‖x₀ - 0‖ ^ 2 +
        (192 * so.residualVarSq) / (1 * (1 : ℝ) * ((k : ℝ) + 2)) +
        216 * so.bias ^ 2 / 1) ∧
      (∫ ω, ‖sgeTrajX X Set.univ_nonempty isClosed_univ convex_univ 1 η₀ so 1 x₀ k ω - 0‖ ^ 2 ∂P ≤
        (1 / 4) * ‖x₀ - 0‖ ^ 2 + 432 * so.bias ^ 2 / 1 ^ 2) ∧
      IsDistanceContractionSubroutine (Measure.infinitePi fun _ : ℕ ↦ ν) X 0
        (fun lam ↦ (soPool lam).bias) (sgeBiasAdm 1)
        (fun R lam ↦ (sgeIterCount 1 1 (soPool lam).stateModulus (soPool lam).residualVarSq R : ℝ))
        (sgeContractSubroutine X Set.univ_nonempty isClosed_univ convex_univ 1 1 soPool) := by
  intro ν X f x₀ b ζ so η₀ k P soPool
  have : IsProbabilityMeasure ν := unif2_isProbability ν rfl
  have hζ_sq : ∫ i, (ζ i) ^ 2 ∂ν = 1 := integral_sign2_sq ν rfl
  have hso : IsMixedFidelityOracle ν X f (f 0) so := by
    change IsMixedFidelityOracle ν Set.univ quadObj (quadObj 0) so
    rw [show quadObj 0 = 0 by simp [quadObj], quadObj_eq]
    exact isMixedFidelityOracle_stateDepQuadraticOracle ν Set.univ zero_lt_one
      zero_le_one 0 b (measurable_of_finite ζ) (memLp_unif2 ν ζ 2) (integral_sign2 ν rfl)
  have hcL : 0 < so.stateModulus := by
    have hsm : so.stateModulus = 2 * 1 * ∫ ξ, (ζ ξ) ^ 2 ∂ν :=
      congrArg StochasticOracle.stateModulus (stateDepQuadraticOracle_def ν 1 0 b ζ 1)
    rw [hsm, hζ_sq]
    norm_num
  have hbias : 0 < so.bias := by
    have hb : so.bias = ‖b‖ :=
      congrArg StochasticOracle.bias (stateDepQuadraticOracle_def ν 1 0 b ζ 1)
    rw [hb]
    simp [b]
  have hk_ge : 1 ≤ k := le_trans (by decide : 1 ≤ 98)
    (ninetyEight_le_sgeIterCount zero_lt_one le_rfl _ _ _)
  have hη_hi : η₀ ≤ sgeEtaSum 1 1 so.stateModulus 1 :=
    sgeEtaMin_le_sgeEtaSum zero_lt_one zero_le_one hso.stateModulus_nonneg 1
  have hrate1 := biasedSge_rate Set.univ_nonempty isClosed_univ convex_univ quadObj_ssc
    (Set.mem_univ 0) quadObj_isMinOn hso Nat.one_pos le_rfl hη_hi (Set.mem_univ x₀) hk_ge
  have hrate2 := biasedSge_rate_of_grad_eq_zero Set.univ_nonempty isClosed_univ convex_univ
    quadObj_ssc (Set.mem_univ 0) quadObj_isMinOn quadObj_grad_zero hso Nat.one_pos le_rfl hη_hi
    (Set.mem_univ x₀) hk_ge
  have hcontr := biasedSge_contraction Set.univ_nonempty isClosed_univ convex_univ quadObj_ssc
    (Set.mem_univ 0) quadObj_isMinOn quadObj_grad_zero hso le_rfl hη_hi (Set.mem_univ x₀)
    glmXStar_ne_zero hk_ge (sgeComplexity_le_sgeIterCount _ _ _ _ _)
  have hsub := sgeContract_isDistanceContractionSubroutine Set.univ_nonempty isClosed_univ
    convex_univ quadObj_ssc (Set.mem_univ 0) quadObj_isMinOn quadObj_grad_zero soPool fun lam ↦ by
      fin_cases lam
      · exact hso
      · exact isMixedFidelityOracle_exactGradientOracle ν X
          quadObj_ssc.hasLipschitzGrad.continuous_grad.measurable _ (by norm_num)
  refine ⟨this, glmXStar_ne_zero, hcL, hbias, quadObj_ssc, quadObj_isMinOn, quadObj_grad_zero, hso,
    ?_, ?_, hcontr.1.trans hcontr.2, hsub⟩
  · simp only [Nat.cast_one] at hrate1; exact hrate1
  · simp only [Nat.cast_one] at hrate2; exact hrate2

/-- Unconditional non-vacuity witness for Proposition 1, Remark 1, and Section 4
(`knownBias_nonvacuity_witness`): on `EuclideanSpace ℝ (Fin 2)` with a concrete 2-oracle pool
`Fin 2` (distinct positive costs `1 ≠ 10` and biases `1/8000 ≠ 1/6000`), non-constant initial
random state `y₀ : Fin 2 → EuclideanSpace ℝ (Fin 2)` (`y₀ 0 = single 0 1 ≠ 0`), `R₀ = 1`, and
`ε = 1/4`, stagewise convergence, `ε`-convergence, strict domination of oracle `1` by oracle `0`,
and break-even price competitiveness all hold. -/
theorem knownBias_nonvacuity_witness :
    let ν : Measure (Fin 2) := (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1
    let νs := Measure.infinitePi fun _ : ℕ ↦ ν
    let X : Set (EuclideanSpace ℝ (Fin 2)) := Set.univ
    let soPool := twoOraclePool
    let pool : Finset (Fin 2) := Finset.univ
    let bias : Fin 2 → ℝ := fun lam ↦ (soPool lam).bias
    let cost : Fin 2 → ℝ := fun lam ↦ (soPool lam).cost
    let cL : Fin 2 → ℝ := fun lam ↦ (soPool lam).stateModulus
    let sigmaSq : Fin 2 → ℝ := fun lam ↦ (soPool lam).residualVarSq
    let T : ℝ → Fin 2 → ℝ := fun R lam ↦ (sgeIterCount 1 1 (cL lam) (sigmaSq lam) R : ℝ)
    let Treal : ℝ → Fin 2 → ℝ := fun R lam ↦ sgeComplexity 1 1 (cL lam) (sigmaSq lam) R
    let contract := sgeContractSubroutine X Set.univ_nonempty isClosed_univ convex_univ 1 1 soPool
    let y₀ : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      fun i ↦ if i = 0 then EuclideanSpace.single 0 1 else -(EuclideanSpace.single 0 1)
    let R₀ : ℝ := 1
    let ε : ℝ := 1 / 4
    IsProbabilityMeasure ν ∧ y₀ 0 ≠ 0 ∧
      0 < cost 0 ∧ 0 < cost 1 ∧ cost 0 ≠ cost 1 ∧
      0 < bias 0 ∧ 0 < bias 1 ∧ bias 0 ≠ bias 1 ∧
      (∀ (s : ℕ) (hne : ∀ j < s,
        (admissibleOracles pool bias (sgeBiasAdm 1) (stageRadius R₀ j)).Nonempty),
        s ≤ Nat.ceil (Real.logb 2 (R₀ ^ 2 / ε)) →
        ∫ ω, ‖knownBiasIter pool bias (sgeBiasAdm 1) cost T contract R₀ y₀ s hne ω - 0‖ ^ 2
          ∂(stageProdMeasure ν νs s) ≤ R₀ ^ 2 / (2 : ℝ) ^ s) ∧
      (∀ hne : ∀ j < Nat.ceil (Real.logb 2 (R₀ ^ 2 / ε)),
          (admissibleOracles pool bias (sgeBiasAdm 1) (stageRadius R₀ j)).Nonempty,
        ∫ ω, ‖knownBiasIter pool bias (sgeBiasAdm 1) cost T contract R₀ y₀
            (Nat.ceil (Real.logb 2 (R₀ ^ 2 / ε))) hne ω - 0‖ ^ 2
          ∂(stageProdMeasure ν νs (Nat.ceil (Real.logb 2 (R₀ ^ 2 / ε)))) ≤ ε) ∧
      (∀ hne : (admissibleOracles pool bias (sgeBiasAdm 1) (stageRadius R₀ 0)).Nonempty,
        selectKnownBiasOracle pool bias (sgeBiasAdm 1) cost Treal (stageRadius R₀ 0) hne ≠ 1) ∧
      (∀ hcomp : ((admissibleOracles pool bias (sgeBiasAdm 1) (stageRadius R₀ 0)).erase 0).Nonempty,
        ((∀ ν ∈ admissibleOracles pool bias (sgeBiasAdm 1) (stageRadius R₀ 0),
          cost 0 * Treal (stageRadius R₀ 0) 0 ≤ cost ν * Treal (stageRadius R₀ 0) ν) ↔
          cost 0 ≤ breakEvenPrice pool bias (sgeBiasAdm 1) cost Treal (stageRadius R₀ 0) 0 hcomp) ∧
        cost 0 ≤ breakEvenPrice pool bias (sgeBiasAdm 1) cost Treal (stageRadius R₀ 0) 0 hcomp)
          := by
  intro ν νs X soPool pool bias cost cL sigmaSq T Treal contract y₀ R₀ ε
  have : IsProbabilityMeasure ν := unif2_isProbability ν rfl
  obtain ⟨hso, ⟨hc0, hc1⟩, ⟨hb0, hb1⟩, ⟨hcl0, hcl1⟩, ⟨hs0, hs1⟩⟩ := pool_oracle_props
  change ∀ lam, IsMixedFidelityOracle ν Set.univ quadObj (quadObj 0) (soPool lam) at hso
  have hsub := sgeContract_isDistanceContractionSubroutine Set.univ_nonempty isClosed_univ
    convex_univ quadObj_ssc (Set.mem_univ 0) quadObj_isMinOn quadObj_grad_zero soPool hso
  have hy₀_sq : ∫ ω, ‖y₀ ω - 0‖ ^ 2 ∂ν ≤ R₀ ^ 2 := by
    rw [integral_unif2 ν rfl]
    simp [y₀, R₀, PiLp.norm_single]
    norm_num
  have hdom : sgeStageCost (cost 0) 1 1 (cL 0) (sigmaSq 0) (stageRadius R₀ 0) <
      sgeStageCost (cost 1) 1 1 (cL 1) (sigmaSq 1) (stageRadius R₀ 0) := by
    refine sgeStageCost_lt_of_strict_domination (by dsimp only [cost, soPool]; rw [hc0]; norm_num)
      (by dsimp only [cost, soPool]; rw [hc1]; norm_num) one_ne_zero
      (stageRadius_pos zero_lt_one 0).ne' ?_ ?_
    · dsimp only [cost, cL, soPool]; rw [hc0, hc1, hcl0, hcl1]
      have hcoarse_le : sgeCoarseCost 1 1 4 ≤ sgeCoarseCost 1 1 16 :=
        max_le_max le_rfl (max_le_max
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by norm_num)) (by norm_num))
          (by norm_num))
      have hcoarse_pos : 0 < sgeCoarseCost 1 1 4 :=
        lt_of_lt_of_le (by norm_num : (0 : ℝ) < 98)
          ((le_max_left _ _).trans_eq' (by simp))
      linarith
    · dsimp only [cost, sigmaSq, soPool]; rw [hc0, hc1, hs0, hs1]
      norm_num
  refine ⟨this, glmXStar_ne_zero,
    by dsimp only [cost, soPool]; rw [hc0]; norm_num,
    by dsimp only [cost, soPool]; rw [hc1]; norm_num,
    by dsimp only [cost, soPool]; rw [hc0, hc1]; norm_num,
    by dsimp only [bias, soPool]; rw [hb0]; norm_num,
    by dsimp only [bias, soPool]; rw [hb1]; norm_num,
    by dsimp only [bias, soPool]; rw [hb0, hb1]; norm_num, ?_, ?_, ?_, ?_⟩
  · intro s hne _
    exact (knownBias_stagewise_convergence hsub zero_lt_one (measurable_of_finite y₀)
      (fun _ ↦ Set.mem_univ _) (integrable_unif2 ν _) hy₀_sq s hne).2.2.2
  · intro hne
    exact knownBias_eps_convergence hsub zero_lt_one (by norm_num) (measurable_of_finite y₀)
      (fun _ ↦ Set.mem_univ _) (integrable_unif2 ν _) hy₀_sq hne
  · intro hne
    exact sge_strict_domination (Finset.mem_univ 0)
      (by dsimp only [bias, soPool]; rw [hb0, hb1]; norm_num) hdom hne
  · intro hcomp
    have hTpos : 0 < Treal (stageRadius R₀ 0) 0 :=
      lt_of_lt_of_le (by norm_num : (0 : ℝ) < 98 * Real.sqrt (1 / 1))
        ((le_max_left _ _).trans (le_max_left _ _))
    have hiff := price_competitive_iff_le_breakEvenPrice pool bias (sgeBiasAdm 1) cost Treal
      (stageRadius R₀ 0) 0 hcomp hTpos
    have hle_all : ∀ ν ∈ admissibleOracles pool bias (sgeBiasAdm 1) (stageRadius R₀ 0),
        cost 0 * Treal (stageRadius R₀ 0) 0 ≤ cost ν * Treal (stageRadius R₀ 0) ν := by
      intro ν _
      fin_cases ν
      · exact le_rfl
      · exact hdom.le
    exact ⟨hiff, hiff.mp hle_all⟩

/-! ### 4. Section 5: Recursive Regularization, Budgeted Certification, and Cost Tradeoff -/

/-- Unconditional non-vacuity witness for Proposition 3 and Theorem 2
(`rr_and_rrSge_nonvacuity_witness`): on `EuclideanSpace ℝ (Fin 2)` with `μ = 1, L = 2`
(`rrLevelCount 1 2 = 2`), `f(x) = ‖x‖² / 2` (`IsSmoothStronglyConvex 1 2 f` via `.mono`),
`X = Set.univ`, `xStar = 0`, non-constant `Y : Fin 2 → EuclideanSpace ℝ (Fin 2)`
(`Y 0 = single 0 1 ≠ 0`), and `R = 1`, `rr_pg_reduction`, `rrSge_pg_reduction`, and
`rrSge_isPGReductionSubroutine` all hold. -/
theorem rr_and_rrSge_nonvacuity_witness :
    let ν : Measure (Fin 2) := (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1
    let P_rr := Measure.infinitePi fun _ : ℕ ↦ Measure.infinitePi fun _ : ℕ ↦ ν
    let P := ν.prod P_rr
    let X : Set (EuclideanSpace ℝ (Fin 2)) := Set.univ
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
    let soPool := twoOraclePool
    let so := soPool 0
    let Y : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      fun i ↦ if i = 0 then EuclideanSpace.single 0 1 else -(EuclideanSpace.single 0 1)
    let R : ℝ := 1
    let xHat : ℕ → Fin 2 × (ℕ → (ℕ → Fin 2)) → EuclideanSpace ℝ (Fin 2) :=
      fun j p ↦ rrSgeIterate X Set.univ_nonempty isClosed_univ convex_univ 1 2 so R (Y p.1) p.2 j
    let yHat := xHat (rrLevelCount 1 2)
    IsProbabilityMeasure ν ∧ Y 0 ≠ 0 ∧ rrLevelCount 1 2 = 2 ∧
      IsSmoothStronglyConvex 1 2 f ∧
      (∫ p, ‖projGradMapCanonical X Set.univ_nonempty isClosed_univ convex_univ 2 f (yHat p)‖ ∂P ≤
        (2 + Real.sqrt 2) * ∑ j ∈ Finset.Icc 1 (rrLevelCount 1 2 - 1),
          Real.sqrt (rrRho 1 j * rrTargetGap 1 2 R j) +
        6 * Real.sqrt (rrRho 1 (rrLevelCount 1 2) * rrTargetGap 1 2 R (rrLevelCount 1 2))) ∧
      (Integrable (fun p ↦ ‖projGradMapCanonical X Set.univ_nonempty isClosed_univ convex_univ
          2 f (yHat p)‖) P ∧
        ∫ p, ‖projGradMapCanonical X Set.univ_nonempty isClosed_univ convex_univ 2 f (yHat p)‖ ∂P ≤
          Real.sqrt 2 * 1 * R / 16 ∧
        (3 / 4 : ℝ) ≤ P.real
          {p | ‖projGradMapCanonical X Set.univ_nonempty isClosed_univ convex_univ 2 f (yHat p)‖ ≤
            Real.sqrt 2 * 1 * R / 4}) ∧
      IsPGReductionSubroutine P_rr X Set.univ_nonempty isClosed_univ convex_univ 1 2 f 0
        (fun lam ↦ (soPool lam).bias) (rrSgeBiasAdm 1 2)
        (fun R' lam ↦ (rrSgeTotalEvals 1 2 (soPool lam).stateModulus
          (soPool lam).residualVarSq R' : ℝ))
        (rrSgeSubroutine X Set.univ_nonempty isClosed_univ convex_univ 1 2 soPool) := by
  intro ν P_rr P X f soPool so Y R xHat yHat
  have : IsProbabilityMeasure ν := unif2_isProbability ν rfl
  obtain ⟨hso, _, ⟨hb0, _⟩, _, _⟩ := pool_oracle_props
  change ∀ lam, IsMixedFidelityOracle ν Set.univ quadObj (quadObj 0) (soPool lam) at hso
  have hf12 : IsSmoothStronglyConvex 1 2 f :=
    quadObj_ssc.mono zero_lt_one le_rfl (by norm_num)
  have hS : rrLevelCount 1 2 = 2 := by
    rw [rrLevelCount_def, div_one, Real.logb_self_eq_one (by norm_num), Nat.ceil_one]
  have hadm : rrSgeBiasAdm 1 2 R so.bias := by
    rw [rrSgeBiasAdm_iff, hS, rrBiasConst_def, show so.bias = 1 / 8000 from hb0]
    norm_num [R]
  have hy_sq : ∫ ω₀, ‖Y ω₀ - 0‖ ^ 2 ∂ν ≤ R ^ 2 := by
    rw [integral_unif2 ν rfl]
    simp [Y, R, PiLp.norm_single]
    norm_num
  have hacc : ∀ j ∈ Finset.Icc 1 (rrLevelCount 1 2), _ := fun j hj ↦
    rrSge_level_accuracy Set.univ_nonempty isClosed_univ convex_univ hf12 (Set.mem_univ 0)
      quadObj_isMinOn quadObj_grad_zero (hso 0) zero_lt_one hadm
      (measurable_of_finite Y) (fun _ ↦ Set.mem_univ _) (memLp_unif2 ν Y 2) hy_sq hj
  have hx_meas : ∀ j, Measurable (xHat j) := fun j ↦
    (measurable_rrSgeIterate_uncurry X Set.univ_nonempty isClosed_univ convex_univ 1 2
      (hso 0).measurable_uncurry_query R j).comp
      (((measurable_of_finite Y).comp measurable_fst).prodMk measurable_snd)
  have hrr := rr_pg_reduction Set.univ_nonempty isClosed_univ convex_univ hf12 (xHat := xHat)
    (δ := rrTargetGap 1 2 R) (fun _ _ _ ↦ Set.mem_univ _) (fun i _ ↦ hx_meas i)
    (fun i hi ↦ (hacc i hi).2.1) (fun i hi ↦ (hacc i hi).2.2)
  have hrrSge := rrSge_pg_reduction Set.univ_nonempty isClosed_univ convex_univ hf12
    (Set.mem_univ 0) quadObj_isMinOn quadObj_grad_zero (hso 0) zero_lt_one
    hadm (measurable_of_finite Y) (fun _ ↦ Set.mem_univ _) (memLp_unif2 ν Y 2) hy_sq
  have hsubPG := rrSge_isPGReductionSubroutine Set.univ_nonempty isClosed_univ convex_univ hf12
    (Set.mem_univ 0) quadObj_isMinOn quadObj_grad_zero soPool hso
  exact ⟨this, glmXStar_ne_zero, hS, hf12, hrr, hrrSge, hsubPG⟩

/-- Unconditional non-vacuity witness for Lemmas 2–3 and Proposition 2
(`budgeted_blocks_and_correctness_nonvacuity_witness`): on `EuclideanSpace ℝ (Fin 2)` with a
concrete 2-oracle pool `Fin 2` (distinct positive costs & biases), `y₀ = single 0 1 ≠ 0`,
`R₀ = 1`, `ε = 1/4`, `δ = 1/4`, `B = 2`, and `c_cert = 1`, `block_validity`,
`sequential_block_certification`, `budgeted_correctness`, and
`budgeted_correctness_of_universal_oracle` all hold. -/
theorem budgeted_blocks_and_correctness_nonvacuity_witness :
    let ν : Measure (Fin 2) := (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1
    let νs := Measure.infinitePi fun _ : ℕ ↦ ν
    let νp := Measure.infinitePi fun _ : ℕ ↦ Measure.infinitePi fun _ : ℕ ↦ ν
    let X : Set (EuclideanSpace ℝ (Fin 2)) := Set.univ
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
    let soPool := twoOraclePool
    let pool₀ : Finset (Fin 2) := Finset.univ
    let bias : Fin 2 → ℝ := fun lam ↦ (soPool lam).bias
    let cost : Fin 2 → ℝ := fun lam ↦ (soPool lam).cost
    let cL : Fin 2 → ℝ := fun lam ↦ (soPool lam).stateModulus
    let sigmaSq : Fin 2 → ℝ := fun lam ↦ (soPool lam).residualVarSq
    let stageCost : Fin 2 → ℕ → ℝ :=
      fun lam k ↦ sgeStageCost (cost lam) 1 1 (cL lam) (sigmaSq lam) (stageRadius 1 k)
    let contract := sgeContractSubroutine X Set.univ_nonempty isClosed_univ convex_univ 1 1 soPool
    let pgReduce := rrSgeSubroutine X Set.univ_nonempty isClosed_univ convex_univ 1 1 soPool
    let y₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let R₀ : ℝ := 1
    let ε : ℝ := 1 / 4
    let δ : ℝ := 1 / 4
    let B : ℝ := 2
    let c_cert : ℝ := 1
    let K := Nat.ceil (Real.logb 2 (R₀ ^ 2 / ε))
    let Rrep := 2
    let E := noFalseEliminationEvent X Set.univ_nonempty isClosed_univ convex_univ 1 1 f contract
      pgReduce stageCost B R₀ K Rrep bias (sgeBiasAdm 1) (rrSgeBiasAdm 1 1) y₀ pool₀ (K +
        pool₀.card)
    IsProbabilityMeasure ν ∧ y₀ ≠ 0 ∧ 0 < c_cert ∧
      0 < cost 0 ∧ 0 < cost 1 ∧ cost 0 ≠ cost 1 ∧
      0 < bias 0 ∧ 0 < bias 1 ∧ bias 0 ≠ bias 1 ∧
      (∫ ω, ‖projGradMapCanonical X Set.univ_nonempty isClosed_univ convex_univ 1 f
          (blockRun contract pgReduce R₀ 0 2 0 y₀ ω)‖ ∂(blockTrialMeasure νs νp) ≤
        Real.sqrt 2 * 1 * stageRadius R₀ 1 / 16 ∧
        (blockTrialMeasure νs νp).real {ω | certifiedLevel X Set.univ_nonempty isClosed_univ
          convex_univ 1 1 f R₀ 0 2 (blockRun contract pgReduce R₀ 0 2 0 y₀ ω) < 2} ≤ 1 / 4) ∧
      ((Measure.pi fun _ : Fin Rrep ↦ blockTrialMeasure νs νp).real
          {ω | seqBlockFail X Set.univ_nonempty isClosed_univ convex_univ 1 1 f contract pgReduce
            R₀ 0 2 0 y₀ Rrep ω} ≤ (1 / 4 : ℝ) ^ Rrep ∧
        ∫ ω, (seqBlockTrials X Set.univ_nonempty isClosed_univ convex_univ 1 1 f contract pgReduce
          R₀ 0 2 0 y₀ Rrep ω : ℝ) ∂(Measure.pi fun _ : Fin Rrep ↦ blockTrialMeasure νs νp) ≤
          4 / 3) ∧
      (1 - δ ≤ (algMeasure νs νp (K + pool₀.card) Rrep).real E ∧
        ∀ ω ∈ E,
          let fin := budgetedRun X Set.univ_nonempty isClosed_univ convex_univ 1 1 f contract
            pgReduce stageCost B R₀ K Rrep y₀ pool₀ ω (K + pool₀.card) le_rfl
          fin.level = K ∧ ‖fin.point - 0‖ ^ 2 ≤ ε ∧
            fin.blocks.length ≤ K + pool₀.card ∧
            (fin.blocks.map (·.trialsUsed)).sum ≤ (K + pool₀.card) * Rrep) := by
  intro ν νs νp X f soPool pool₀ bias cost cL sigmaSq stageCost contract pgReduce y₀ R₀ ε δ
    B c_cert K Rrep E
  have : IsProbabilityMeasure ν := unif2_isProbability ν rfl
  obtain ⟨hso, ⟨hc0, hc1⟩, ⟨hb0, hb1⟩, _, _⟩ := pool_oracle_props
  change ∀ lam, IsMixedFidelityOracle ν Set.univ quadObj (quadObj 0) (soPool lam) at hso
  have hK : K = 2 := by
    dsimp only [K, R₀, ε]
    rw [show (1 : ℝ) ^ 2 / (1 / 4 : ℝ) = 4 by norm_num,
      show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, Real.logb_rpow (by norm_num) (by norm_num)]
    norm_num
  have hsubC := sgeContract_isDistanceContractionSubroutine Set.univ_nonempty isClosed_univ
    convex_univ quadObj_ssc (Set.mem_univ 0) quadObj_isMinOn quadObj_grad_zero soPool hso
  have hsubPG := rrSge_isPGReductionSubroutine Set.univ_nonempty isClosed_univ convex_univ
    quadObj_ssc (Set.mem_univ 0) quadObj_isMinOn quadObj_grad_zero soPool hso
  have hadm_all : ∀ lam : Fin 2, ∀ k < 2, rrSgeBiasAdm 1 1 (stageRadius 1 k) (bias lam) :=
    fun lam k hk ↦ rrSgeBiasAdm_pool lam (by
      fin_cases lam
      · exact hb0
      · exact hb1) hk
  have hadm02 : IsBlockAdmissible (sgeBiasAdm 1) (rrSgeBiasAdm 1 1) R₀ 0 2 (bias 0) :=
    isBlockAdmissible_of_terminal_rrSgeBiasAdm zero_lt_one zero_lt_one
      (hadm_all 0 1 (by decide))
  have hy₀_sq : ‖y₀ - 0‖ ^ 2 ≤ R₀ ^ 2 := by simp [y₀, R₀, PiLp.norm_single]
  have hy₀_sq0 : ‖y₀ - 0‖ ^ 2 ≤ stageRadiusSq R₀ 0 := by
    simpa [stageRadiusSq_def] using hy₀_sq
  have hblk := block_validity Set.univ_nonempty isClosed_univ convex_univ hsubC hsubPG hadm02
    (by decide : 0 < 2) zero_lt_one zero_lt_one (Set.mem_univ y₀) hy₀_sq0
  have hseq := sequential_block_certification Set.univ_nonempty isClosed_univ convex_univ hsubC
    hsubPG hadm02 (by decide : 0 < 2) zero_lt_one zero_lt_one (Set.mem_univ y₀) hy₀_sq0 Rrep
  have hRrep : Nat.ceil (Real.logb 4 (((K + pool₀.card : ℕ) : ℝ) / δ)) ≤ Rrep := by
    have hcard : pool₀.card = 2 := by decide
    rw [hK, hcard, show ((2 + 2 : ℕ) : ℝ) / δ = 16 by norm_num [δ], logb_four_sixteen]
    norm_num [Rrep]
  have huniv1 : ∀ s t, s < t → t ≤ K →
      IsBlockAdmissible (sgeBiasAdm 1) (rrSgeBiasAdm 1 1) R₀ s t (bias 1) :=
    fun s t _ ht ↦ isBlockAdmissible_of_terminal_rrSgeBiasAdm zero_lt_one zero_lt_one
      (hadm_all 1 (t - 1) (by omega))
  have huniv : ∃ ν₀ ∈ pool₀, ∀ s t, s < t → t ≤ K →
      IsBlockAdmissible (sgeBiasAdm 1) (rrSgeBiasAdm 1 1) R₀ s t (bias ν₀) :=
    ⟨1, Finset.mem_univ 1, huniv1⟩
  have hcorr_univ := budgeted_correctness_of_universal_oracle Set.univ_nonempty isClosed_univ
    convex_univ quadObj_ssc (Set.mem_univ 0) quadObj_isMinOn hsubC hsubPG stageCost B
    zero_lt_one (by norm_num) (by norm_num) (Set.mem_univ y₀) hy₀_sq hRrep huniv
  have hcorr := budgeted_correctness Set.univ_nonempty isClosed_univ convex_univ quadObj_ssc
    (Set.mem_univ 0) quadObj_isMinOn hsubC hsubPG stageCost B zero_lt_one (by norm_num)
    (by norm_num) (Set.mem_univ y₀) hy₀_sq Finset.univ_nonempty hRrep fun ω hω m hm hlt _ ↦
      ⟨1, mem_pool_of_universal_blockAdmissible Set.univ Set.univ_nonempty isClosed_univ
        convex_univ 1 1 f contract pgReduce stageCost B R₀ K Rrep bias (sgeBiasAdm 1)
        (rrSgeBiasAdm 1 1) y₀ pool₀ hω (Finset.mem_univ 1) huniv1 m hm,
      huniv1 _ _ (planBlockEndpoint_gt _ stageCost B hlt 1)
        (planBlockEndpoint_le _ stageCost B hlt 1)⟩
  refine ⟨this, glmXStar_ne_zero, by norm_num,
    by dsimp only [cost, soPool]; rw [hc0]; norm_num,
    by dsimp only [cost, soPool]; rw [hc1]; norm_num,
    by dsimp only [cost, soPool]; rw [hc0, hc1]; norm_num,
    by dsimp only [bias, soPool]; rw [hb0]; norm_num,
    by dsimp only [bias, soPool]; rw [hb1]; norm_num,
    by dsimp only [bias, soPool]; rw [hb0, hb1]; norm_num, ⟨hblk.2.1, hblk.2.2.2⟩,
    ⟨hseq.1, hseq.2.2⟩, ⟨hcorr.1, hcorr_univ.2⟩⟩

/-- Unconditional non-vacuity witness for Lemma 5, Theorem 3, and Corollary 2
(`budgeted_cost_and_u_shape_nonvacuity_witness`): on `EuclideanSpace ℝ (Fin 2)` with a concrete
2-oracle SGE-cost pool `Fin 2` (distinct positive costs `1 ≠ 10`, biases `1/8000 ≠ 1/6000`,
state-dependent variance moduli `4 ≠ 16`, and residual variances `2 ≠ 8`) and `0 < B ≤ C_sw`,
`economic_switches_le_choose_two`, `sge_economic_switches_le_choose_two`,
`poolRetention_of_all_pgAdmissible`, `budgeted_cost_le`, `budgeted_cost_le_global`,
`budgeted_u_shape_tradeoff`, `budgeted_u_shape_optimal`, `budgeted_u_shape_tradeoff_global`, and
`budgeted_u_shape_optimal_global` all hold. -/
theorem budgeted_cost_and_u_shape_nonvacuity_witness :
    let ν : Measure (Fin 2) := (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1
    let X : Set (EuclideanSpace ℝ (Fin 2)) := Set.univ
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
    let soPool := twoOraclePool
    let pool₀ : Finset (Fin 2) := Finset.univ
    let bias : Fin 2 → ℝ := fun lam ↦ (soPool lam).bias
    let cost : Fin 2 → ℝ := fun lam ↦ (soPool lam).cost
    let cL : Fin 2 → ℝ := fun lam ↦ (soPool lam).stateModulus
    let sigmaSq : Fin 2 → ℝ := fun lam ↦ (soPool lam).residualVarSq
    let stageCost : Fin 2 → ℕ → ℝ :=
      fun lam k ↦ sgeStageCost (cost lam) 1 1 (cL lam) (sigmaSq lam) (stageRadius 1 k)
    let pgCost : Fin 2 → ℕ → ℝ :=
      fun lam k ↦ (rrSgeTotalEvals 1 1 (cL lam) (sigmaSq lam) (stageRadius 1 k) : ℝ) * cost lam
    let contract := sgeContractSubroutine X Set.univ_nonempty isClosed_univ convex_univ 1 1 soPool
    let pgReduce := rrSgeSubroutine X Set.univ_nonempty isClosed_univ convex_univ 1 1 soPool
    let y₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let R₀ : ℝ := 1
    let K : ℕ := 2
    let Rrep : ℕ := 2
    let B : ℝ := 100
    let c_cert : ℝ := 1
    let ζ : ℝ := 3616
    let C_sw := pgBenchTotalCost pool₀ bias (rrSgeBiasAdm 1 1) stageCost R₀ K
    let C_bad := badOracleIdentCost pool₀ bias (rrSgeBiasAdm 1 1) stageCost pgCost R₀ K
    let C_sw_g := globalBenchTotalCost pool₀ bias (rrSgeBiasAdm 1 1) stageCost R₀ K
    let C_bad_g := badOracleIdentCostGlobal pool₀ bias (rrSgeBiasAdm 1 1) stageCost pgCost R₀ K
    let Bstar := budgetedOptimalBudget c_cert C_sw pool₀.card
    let Bstar_g := budgetedOptimalBudget c_cert C_sw_g pool₀.card
    IsProbabilityMeasure ν ∧ y₀ ≠ 0 ∧
      0 < cost 0 ∧ 0 < cost 1 ∧ cost 0 ≠ cost 1 ∧
      0 < cL 0 ∧ 0 < cL 1 ∧ cL 0 ≠ cL 1 ∧
      0 < sigmaSq 0 ∧ 0 < sigmaSq 1 ∧ sigmaSq 0 ≠ sigmaSq 1 ∧
      0 < B ∧ B ≤ C_sw ∧ B ≤ C_sw_g ∧
      (∃ ω ∈ noFalseEliminationEvent X Set.univ_nonempty isClosed_univ convex_univ 1 1 f contract
          pgReduce stageCost B R₀ K Rrep bias (sgeBiasAdm 1) (rrSgeBiasAdm 1 1) y₀ pool₀ 4,
        let st := budgetedRun X Set.univ_nonempty isClosed_univ convex_univ 1 1 f contract
          pgReduce stageCost B R₀ K Rrep y₀ pool₀ ω 4 le_rfl
        numEconSwitchSuccessBlocks st.blocks ≤ pool₀.card.choose 2 ∧
        (∀ br ∈ st.blocks, ∀ k, br.startLevel ≤ k → k < br.endLevel →
          pgAdmissibleOracles pool₀ bias (rrSgeBiasAdm 1 1) R₀ k ⊆ br.poolBefore) ∧
        budgetedTotalCost stageCost pgCost c_cert st.blocks ≤
          (Rrep : ℝ) * (ζ * C_sw + C_bad + (numFailedBlocks st.blocks : ℝ) * min B C_sw) +
            (Rrep : ℝ) * c_cert * (min (K : ℝ) ((Nat.ceil (C_sw / B) : ℝ) +
              (numEconSwitchSuccessBlocks st.blocks : ℝ) + 1) + (numFailedBlocks st.blocks : ℝ)) ∧
        budgetedTotalCost stageCost pgCost c_cert st.blocks ≤
          (Rrep : ℝ) * (ζ * C_sw_g + C_bad_g + (numFailedBlocks st.blocks : ℝ) * min B C_sw_g) +
            (Rrep : ℝ) * c_cert * (min (K : ℝ) ((Nat.ceil (C_sw_g / B) : ℝ) +
              (numEconSwitchSuccessBlocks st.blocks : ℝ) + 1) + (numFailedBlocks st.blocks : ℝ)) ∧
        budgetedTotalCost stageCost pgCost c_cert st.blocks ≤
          budgetedBIndependentCost Rrep ζ c_cert C_sw C_bad pool₀.card +
            (Rrep : ℝ) * ((pool₀.card : ℝ) * B + c_cert * C_sw / B) ∧
        budgetedTotalCost stageCost pgCost c_cert st.blocks ≤
          budgetedBIndependentCost Rrep ζ c_cert C_sw_g C_bad_g pool₀.card +
            (Rrep : ℝ) * ((pool₀.card : ℝ) * B + c_cert * C_sw_g / B)) ∧
      (0 < Bstar ∧ Bstar ≤ C_sw ∧
        ∃ ω ∈ noFalseEliminationEvent X Set.univ_nonempty isClosed_univ convex_univ 1 1 f contract
            pgReduce stageCost Bstar R₀ K Rrep bias (sgeBiasAdm 1) (rrSgeBiasAdm 1 1) y₀ pool₀ 4,
          let st := budgetedRun X Set.univ_nonempty isClosed_univ convex_univ 1 1 f contract
            pgReduce stageCost Bstar R₀ K Rrep y₀ pool₀ ω 4 le_rfl
          budgetedTotalCost stageCost pgCost c_cert st.blocks ≤
            budgetedBIndependentCost Rrep ζ c_cert C_sw C_bad pool₀.card +
              2 * (Rrep : ℝ) * Real.sqrt ((pool₀.card : ℝ) * c_cert * C_sw)) ∧
      (0 < Bstar_g ∧ Bstar_g ≤ C_sw_g ∧
        ∃ ω ∈ noFalseEliminationEvent X Set.univ_nonempty isClosed_univ convex_univ 1 1 f contract
            pgReduce stageCost Bstar_g R₀ K Rrep bias (sgeBiasAdm 1) (rrSgeBiasAdm 1 1) y₀ pool₀ 4,
          let st := budgetedRun X Set.univ_nonempty isClosed_univ convex_univ 1 1 f contract
            pgReduce stageCost Bstar_g R₀ K Rrep y₀ pool₀ ω 4 le_rfl
          budgetedTotalCost stageCost pgCost c_cert st.blocks ≤
            budgetedBIndependentCost Rrep ζ c_cert C_sw_g C_bad_g pool₀.card +
              2 * (Rrep : ℝ) * Real.sqrt ((pool₀.card : ℝ) * c_cert * C_sw_g)) := by
  intro ν X f soPool pool₀ bias cost cL sigmaSq stageCost pgCost contract pgReduce y₀ R₀ K Rrep
    B c_cert ζ C_sw C_bad C_sw_g C_bad_g Bstar Bstar_g
  have : IsProbabilityMeasure ν := unif2_isProbability ν rfl
  obtain ⟨_, ⟨hc0, hc1⟩, ⟨hb0, hb1⟩, ⟨hcl0, hcl1⟩, ⟨hs0, hs1⟩⟩ := pool_oracle_props
  have hcompat : ∀ R b, 0 < R → rrSgeBiasAdm 1 1 R b → sgeBiasAdm 1 R b :=
    fun _ _ hR h ↦ rrSgeBiasAdm_imp_sgeBiasAdm zero_lt_one hR.le h
  have hmonoC : ∀ R₁ R₂ b, 0 < R₁ → R₁ ≤ R₂ → sgeBiasAdm 1 R₁ b → sgeBiasAdm 1 R₂ b :=
    fun _ _ _ _ hle h ↦ by
      rw [sgeBiasAdm_iff] at h ⊢
      exact h.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hle (by positivity)) (by norm_num))
  have hcost_nn : ∀ lam ∈ pool₀, 0 ≤ cost lam := fun lam _ ↦ by
    fin_cases lam
    · change 0 ≤ (twoOraclePool 0).cost; rw [hc0]; norm_num
    · change 0 ≤ (twoOraclePool 1).cost; rw [hc1]; norm_num
  have htwo : ∀ lam ∈ pool₀, ∀ k < K,
      stageCost lam k = twoPieceCost (cost lam * sgeCoarseCost 1 1 (cL lam))
        (cost lam * (3072 * sigmaSq lam / (1 ^ 2 * R₀ ^ 2))) k := fun lam hlam k _ ↦
    sgeStageCost_eq_twoPieceCost (hcost_nn lam hlam) one_ne_zero 1 1 (cL lam) (sigmaSq lam) k
  have hstage_ge : ∀ lam ∈ pool₀, ∀ k < K, 98 ≤ stageCost lam k := fun lam hlam k _ ↦ by
    have hc_ge : 1 ≤ cost lam := by
      fin_cases lam
      · change 1 ≤ (twoOraclePool 0).cost; rw [hc0]
      · change 1 ≤ (twoOraclePool 1).cost; rw [hc1]; norm_num
    have hcomp_ge : 98 ≤ sgeComplexity 1 1 (cL lam) (sigmaSq lam) (stageRadius R₀ k) :=
      (by norm_num : (98 : ℝ) ≤ 98 * Real.sqrt (1 / 1)).trans
        ((le_max_left _ _).trans (le_max_left _ _))
    calc (98 : ℝ) = 1 * 98 := by ring
      _ ≤ cost lam * sgeComplexity 1 1 (cL lam) (sigmaSq lam) (stageRadius R₀ k) :=
        mul_le_mul hc_ge hcomp_ge (by norm_num) (hcost_nn lam hlam)
  have hstage_nn : ∀ lam ∈ pool₀, ∀ k < K, 0 ≤ stageCost lam k := fun lam hlam k hk ↦
    (by norm_num : (0 : ℝ) ≤ 98).trans (hstage_ge lam hlam k hk)
  have hpg_nn : ∀ lam ∈ pool₀, ∀ k < K, 0 ≤ pgCost lam k := fun lam hlam k _ ↦
    mul_nonneg (Nat.cast_nonneg _) (hcost_nn lam hlam)
  have hpg_le : ∀ lam ∈ pool₀, ∀ k < K, pgCost lam k ≤ ζ * stageCost lam k :=
    fun lam hlam k _ ↦ by
      have hS1 : rrLevelCount 1 1 = 1 := by
        rw [rrLevelCount_def, div_one, Real.logb_one, Nat.ceil_zero]
      have hcL_nn : 0 ≤ cL lam := by
        fin_cases lam
        · change 0 ≤ (twoOraclePool 0).stateModulus; rw [hcl0]; norm_num
        · change 0 ≤ (twoOraclePool 1).stateModulus; rw [hcl1]; norm_num
      have hσ_nn : 0 ≤ sigmaSq lam := by
        fin_cases lam
        · change 0 ≤ (twoOraclePool 0).residualVarSq; rw [hs0]; norm_num
        · change 0 ≤ (twoOraclePool 1).residualVarSq; rw [hs1]; norm_num
      have hle := rrSgeTotalEvals_le_sgeComplexity zero_lt_one le_rfl hcL_nn hσ_nn
        (stageRadius_pos zero_lt_one k)
      rw [hS1, Nat.cast_one, one_pow, mul_one] at hle
      have hsc : stageCost lam k =
          cost lam * sgeComplexity 1 1 (cL lam) (sigmaSq lam) (stageRadius 1 k) := rfl
      rw [hsc]
      dsimp only [pgCost, ζ, R₀]
      calc (rrSgeTotalEvals 1 1 (cL lam) (sigmaSq lam) (stageRadius 1 k) : ℝ) * cost lam
          ≤ (3616 * sgeComplexity 1 1 (cL lam) (sigmaSq lam) (stageRadius 1 k)) * cost lam :=
            mul_le_mul_of_nonneg_right hle (hcost_nn lam hlam)
        _ = 3616 * (cost lam * sgeComplexity 1 1 (cL lam) (sigmaSq lam) (stageRadius 1 k)) := by
          ring
  have hall : ∀ lam ∈ pool₀, ∀ k < K, rrSgeBiasAdm 1 1 (stageRadius R₀ k) (bias lam) :=
    fun lam _ k hk ↦ rrSgeBiasAdm_pool lam
      (by
        fin_cases lam
        · exact hb0
        · exact hb1) hk
  have hne_pg : ∀ k < K, (pgAdmissibleOracles pool₀ bias (rrSgeBiasAdm 1 1) R₀ k).Nonempty :=
    fun k hk ↦ ⟨0, mem_pgAdmissibleOracles.mpr ⟨Finset.mem_univ 0, hall 0 (Finset.mem_univ 0) k hk⟩⟩
  have hne_gl : (globalAdmissibleOracles pool₀ bias (rrSgeBiasAdm 1 1) R₀ K).Nonempty :=
    ⟨0, mem_globalAdmissibleOracles.mpr ⟨Finset.mem_univ 0,
      fun k hk ↦ hall 0 (Finset.mem_univ 0) k hk⟩⟩
  have hCsw_ge : 196 ≤ C_sw := by
    dsimp only [C_sw]
    rw [pgBenchTotalCost_def]
    have hpt : ∀ k ∈ Finset.range K, (98 : ℝ) ≤
        pgBenchStageCost pool₀ bias (rrSgeBiasAdm 1 1) stageCost R₀ k := fun k hk ↦ by
      rw [pgBenchStageCost_eq_inf' (hne_pg k (Finset.mem_range.mp hk))]
      exact Finset.le_inf' _ _ fun lam hlam ↦
        hstage_ge lam (mem_pgAdmissibleOracles.mp hlam).1 k (Finset.mem_range.mp hk)
    exact (by norm_num : (196 : ℝ) ≤ ∑ _ ∈ Finset.range K, (98 : ℝ)).trans
      (Finset.sum_le_sum hpt)
  have hCsw_g_ge : 196 ≤ C_sw_g := by
    dsimp only [C_sw_g]
    rw [globalBenchTotalCost_def]
    have hpt : ∀ k ∈ Finset.range K, (98 : ℝ) ≤
        globalStageCost pool₀ bias (rrSgeBiasAdm 1 1) stageCost R₀ K k := fun k hk ↦ by
      rw [globalStageCost_eq_inf' hne_gl]
      exact Finset.le_inf' _ _ fun lam hlam ↦
        hstage_ge lam (mem_globalAdmissibleOracles.mp hlam).1 k (Finset.mem_range.mp hk)
    exact (by norm_num : (196 : ℝ) ≤ ∑ _ ∈ Finset.range K, (98 : ℝ)).trans
      (Finset.sum_le_sum hpt)
  have hB_le_sw : B ≤ C_sw := by dsimp only [B]; linarith
  have hB_le_sw_g : B ≤ C_sw_g := by dsimp only [B]; linarith
  have hcard : (pool₀.card : ℝ) = 2 := by simp [pool₀]
  have hBstar_pos : 0 < Bstar := by
    dsimp only [Bstar]
    rw [budgetedOptimalBudget_def, hcard]
    exact Real.sqrt_pos.mpr (by dsimp only [c_cert]; linarith)
  have hBstar_le : Bstar ≤ C_sw := by
    dsimp only [Bstar]
    rw [budgetedOptimalBudget_def, hcard, Real.sqrt_le_iff]
    exact ⟨by linarith, by dsimp only [c_cert]; nlinarith⟩
  have hBstar_g_pos : 0 < Bstar_g := by
    dsimp only [Bstar_g]
    rw [budgetedOptimalBudget_def, hcard]
    exact Real.sqrt_pos.mpr (by dsimp only [c_cert]; linarith)
  have hBstar_g_le : Bstar_g ≤ C_sw_g := by
    dsimp only [Bstar_g]
    rw [budgetedOptimalBudget_def, hcard, Real.sqrt_le_iff]
    exact ⟨by linarith, by dsimp only [c_cert]; nlinarith⟩
  obtain ⟨ω₁, hω₁⟩ := exists_mem_noFalseEliminationEvent_pool stageCost B
  obtain ⟨ω₂, hω₂⟩ := exists_mem_noFalseEliminationEvent_pool stageCost Bstar
  obtain ⟨ω₃, hω₃⟩ := exists_mem_noFalseEliminationEvent_pool stageCost Bstar_g
  refine ⟨this, glmXStar_ne_zero,
    by dsimp only [cost, soPool]; rw [hc0]; norm_num,
    by dsimp only [cost, soPool]; rw [hc1]; norm_num,
    by dsimp only [cost, soPool]; rw [hc0, hc1]; norm_num,
    by dsimp only [cL, soPool]; rw [hcl0]; norm_num,
    by dsimp only [cL, soPool]; rw [hcl1]; norm_num,
    by dsimp only [cL, soPool]; rw [hcl0, hcl1]; norm_num,
    by dsimp only [sigmaSq, soPool]; rw [hs0]; norm_num,
    by dsimp only [sigmaSq, soPool]; rw [hs1]; norm_num,
    by dsimp only [sigmaSq, soPool]; rw [hs0, hs1]; norm_num, by norm_num, hB_le_sw, hB_le_sw_g,
    ?_, ?_, ?_⟩
  · have hret₁ := poolRetention_of_all_pgAdmissible X Set.univ_nonempty isClosed_univ convex_univ
      1 1 f contract pgReduce bias (sgeBiasAdm 1) (rrSgeBiasAdm 1 1) stageCost B zero_lt_one K
      Rrep y₀ pool₀ 4 le_rfl hω₁ hcompat hmonoC hall
    have hsge_econ₁ := sge_economic_switches_le_choose_two X Set.univ_nonempty isClosed_univ
      convex_univ 1 1 f contract pgReduce cost cL sigmaSq B one_ne_zero K Rrep y₀ pool₀
      hcost_nn ω₁ 4 le_rfl
    have hcost₁ := budgeted_cost_le X Set.univ_nonempty isClosed_univ convex_univ 1 1 f contract
      pgReduce bias (sgeBiasAdm 1) (rrSgeBiasAdm 1 1) stageCost pgCost
      (B := B) (R₀ := R₀) (ζ := ζ) (c_cert := c_cert) (by norm_num) zero_lt_one
      (by norm_num) (by norm_num) K Rrep y₀ pool₀ 4 le_rfl hω₁ hcompat hmonoC hne_pg hret₁
      hstage_nn hpg_nn hpg_le
    have hcost_g₁ := budgeted_cost_le_global X Set.univ_nonempty isClosed_univ convex_univ 1 1 f
      contract pgReduce bias (sgeBiasAdm 1) (rrSgeBiasAdm 1 1) stageCost pgCost
      (B := B) (R₀ := R₀) (ζ := ζ) (c_cert := c_cert) (by norm_num)
      zero_lt_one (by norm_num) (by norm_num) K Rrep y₀ pool₀ 4 le_rfl hω₁ hcompat hmonoC hne_gl
      hstage_nn hpg_nn hpg_le
    have hu₁ := budgeted_u_shape_tradeoff X Set.univ_nonempty isClosed_univ convex_univ 1 1 f
      contract pgReduce bias (sgeBiasAdm 1) (rrSgeBiasAdm 1 1) stageCost pgCost
      (fun lam ↦ cost lam * sgeCoarseCost 1 1 (cL lam))
      (fun lam ↦ cost lam * (3072 * sigmaSq lam / (1 ^ 2 * R₀ ^ 2)))
      (B := B) (R₀ := R₀) (ζ := ζ) (c_cert := c_cert)
      (by norm_num) zero_lt_one (by norm_num) (by norm_num) K Rrep y₀ pool₀ 4 le_rfl hB_le_sw
      hω₁ hcompat hmonoC hne_pg hret₁ htwo hstage_nn hpg_nn hpg_le
    have hu_g₁ := budgeted_u_shape_tradeoff_global X Set.univ_nonempty isClosed_univ convex_univ
      1 1 f contract pgReduce bias (sgeBiasAdm 1) (rrSgeBiasAdm 1 1) stageCost pgCost
      (fun lam ↦ cost lam * sgeCoarseCost 1 1 (cL lam))
      (fun lam ↦ cost lam * (3072 * sigmaSq lam / (1 ^ 2 * R₀ ^ 2)))
      (B := B) (R₀ := R₀) (ζ := ζ) (c_cert := c_cert)
      (by norm_num) zero_lt_one (by norm_num) (by norm_num) K Rrep y₀ pool₀ 4 le_rfl hB_le_sw_g
      hω₁ hcompat hmonoC hne_gl htwo hstage_nn hpg_nn hpg_le
    exact ⟨ω₁, hω₁, hsge_econ₁, hret₁, hcost₁, hcost_g₁, hu₁, hu_g₁⟩
  · have hret₂ := poolRetention_of_all_pgAdmissible X Set.univ_nonempty isClosed_univ convex_univ
      1 1 f contract pgReduce bias (sgeBiasAdm 1) (rrSgeBiasAdm 1 1) stageCost Bstar zero_lt_one
      K Rrep y₀ pool₀ 4 le_rfl hω₂ hcompat hmonoC hall
    have hu_opt := budgeted_u_shape_optimal X Set.univ_nonempty isClosed_univ convex_univ 1 1 f
      contract pgReduce bias (sgeBiasAdm 1) (rrSgeBiasAdm 1 1) stageCost pgCost
      (fun lam ↦ cost lam * sgeCoarseCost 1 1 (cL lam))
      (fun lam ↦ cost lam * (3072 * sigmaSq lam / (1 ^ 2 * R₀ ^ 2)))
      (R₀ := R₀) (ζ := ζ) (c_cert := c_cert)
      zero_lt_one (by norm_num) (by norm_num) K Rrep y₀ Finset.univ_nonempty 4 le_rfl
      hBstar_pos hBstar_le hω₂ hcompat hmonoC hne_pg hret₂ htwo hstage_nn hpg_nn hpg_le
    exact ⟨hBstar_pos, hBstar_le, ω₂, hω₂, hu_opt⟩
  · have hret₃ := poolRetention_of_all_pgAdmissible X Set.univ_nonempty isClosed_univ convex_univ
      1 1 f contract pgReduce bias (sgeBiasAdm 1) (rrSgeBiasAdm 1 1) stageCost Bstar_g zero_lt_one
      K Rrep y₀ pool₀ 4 le_rfl hω₃ hcompat hmonoC hall
    have hu_opt_g := budgeted_u_shape_optimal_global X Set.univ_nonempty isClosed_univ convex_univ
      1 1 f contract pgReduce bias (sgeBiasAdm 1) (rrSgeBiasAdm 1 1) stageCost pgCost
      (fun lam ↦ cost lam * sgeCoarseCost 1 1 (cL lam))
      (fun lam ↦ cost lam * (3072 * sigmaSq lam / (1 ^ 2 * R₀ ^ 2)))
      (R₀ := R₀) (ζ := ζ) (c_cert := c_cert)
      zero_lt_one (by norm_num) (by norm_num) K Rrep y₀ 4 le_rfl
      hBstar_g_pos hBstar_g_le hω₃ hcompat hmonoC hne_gl htwo hstage_nn hpg_nn hpg_le
    exact ⟨hBstar_g_pos, hBstar_g_le, ω₃, hω₃, hu_opt_g⟩

end Papers.arxiv_2610_21139
