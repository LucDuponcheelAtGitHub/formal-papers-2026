module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Pass, "The Value of a Prompt: An
   LLM-Relative Kolmogorov-Complexity Approach", arXiv:2608.16438 (v2),
   https://arxiv.org/abs/2608.16438v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.PolynomialTime.Defs
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2608_16438.ThinkingDefs
public import TauCeti.Data.Fin.Tuple.OrderStatistic

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.ProductMeasure

/-!
# Efficient Estimation of Probabilistic Levin Complexity and Thinking Prompt Value

This module formalizes Section 4 (`\label{sec:protocol}`, and the
transformer KV-cache implementation remark) of Rafael Pass, *"The Value of a Prompt: An
LLM-Relative Kolmogorov-Complexity Approach"* (`arXiv:2608.16438v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2608_16438.empiricalQuantileIndex`, `empiricalLowerQuantile`,
  `empiricalLowerQuantile_lt_iff`, `empiricalLowerQuantile_le_iff`,
  `lt_empiricalLowerQuantile_iff`: empirical lower `δ`-quantile (`⌈δ k⌉`-th smallest of `k`
  samples via `TauCeti.orderStatistic`) and exact sample-count threshold characterizations.
* `Papers.arxiv_2608_16438.ThinkingLLM.rolloutSampleMeasure`, `ThinkingLLM.protocolMeasure`,
  `ThinkingLLM.empiricalPKtt`, `ThinkingLLM.protocolPromptValEst`: canonical product probability
  measures for `k` independent thinking rollouts per side, empirical probabilistic Levin complexity
  `\widehat m_k^y`, finite-truncation identity, and empirical prompt-value estimator
  `\widehat{\mathrm{Val}}^\kappa_{M,\delta,k}(p; z)`.
* `Papers.arxiv_2608_16438.ThinkingLLM.offsetPromptVal`, `ThinkingLLM.offsetPromptVal_zero`,
  `ThinkingLLM.offsetPromptVal_mono`: `ζ`-offset prompt value
  `\widetilde{\mathrm{Val}}^\kappa_{M,\delta;\zeta}(p; z)`, specialization at `ζ = 0`, and
  monotonicity in `ζ`.
* `Papers.arxiv_2608_16438.additive_chernoff_upper`, `additive_chernoff_lower`,
  `ThinkingLLM.single_context_quantile_estimation`,
  `ThinkingLLM.thm_estimate_simultaneous_quantiles`,
  `ThinkingLLM.thm_estimate_prompt_value_interval`: additive Chernoff–Hoeffding tail inequalities
  for `[0, 1]`-valued independent random variables via `Mathlib.Probability.Moments.SubGaussian`,
  single-context quantile bracketing with probability at least `1 - 2 exp(-2 k ζ²)`, simultaneous
  two-context quantile bracketing with probability at least `1 - 4 exp(-2 k ζ²)`, and the resulting
  high-probability `ζ`-offset prompt-value interval.
* `Papers.arxiv_2608_16438.protocolMaxThinkingTime`, `protocolSampleContexts`,
  `protocolTruncationQueries`, `ThinkingLLM.protocolStepCost`, `protocolTimePoly`,
  `ThinkingLLM.thm_estimate_polytime_bound`: concrete rollout-sampling and truncation query lists,
  token-length bound `|p| + T + 1 + (|z| + 1)`, and explicit polynomial running-time bound in
  `k + T + |p| + |z|`.
* `Papers.arxiv_2608_16438.nonemptyPrefixes`, `routeKVCachePrefixes`,
  `nonemptyPrefixes_routePrefix_subset`, `card_routeKVCachePrefixes_le`,
  `ThinkingLLM.protocolKVCacheTokenEvaluations`, `ThinkingLLM.remark_kv_cache_token_evaluations`:
  append-only KV-cache prefix reuse and `O(k |p| + k (T + 1)(1 + |z|))` model-token evaluation
  bound.

## Source correspondence

* `prompt_value_final.tex`, Section `\label{sec:protocol}` estimation protocol and Footnote 3
  (lines 1121–1150).
* `prompt_value_final.tex`, `ζ`-offset prompt value
  `\widetilde{\mathrm{Val}}^\kappa_{M,\delta;\zeta}` (lines 1154–1168).
* `prompt_value_final.tex`, Theorem `\label{thm:estimate}` and proof (lines 1169–1254).
* `prompt_value_final.tex`, transformer KV-cache implementation remark (lines 1256–1267).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_16438

open Filter Finset Function MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-! ### Empirical lower `δ`-quantiles via order statistics -/

private theorem ceil_mul_pos {δ : ℝ} {k : ℕ} (hδ0 : 0 < δ) (hk : 0 < k) :
    0 < ⌈δ * (k : ℝ)⌉₊ :=
  Nat.ceil_pos.mpr (mul_pos hδ0 (Nat.cast_pos.mpr hk))

private theorem ceil_mul_le {δ : ℝ} {k : ℕ} (hδ1 : δ ≤ 1) :
    ⌈δ * (k : ℝ)⌉₊ ≤ k := by
  refine Nat.ceil_le.mpr ?_
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  nlinarith

private theorem ceil_mul_sub_one_lt {δ : ℝ} {k : ℕ} (hk : 0 < k) (hδ1 : δ ≤ 1) :
    ⌈δ * (k : ℝ)⌉₊ - 1 < k := by
  have hle := ceil_mul_le (k := k) hδ1
  omega

/-- Zero-based index `⌈δ k⌉₊ - 1 ∈ Fin k` of the `⌈δ k⌉₊`-th smallest element among `k > 0` samples
for `δ ≤ 1` (`prompt_value_final.tex`, Footnote 3, line 1139). -/
noncomputable def empiricalQuantileIndex (δ : ℝ) (k : ℕ) (hk : 0 < k) (hδ1 : δ ≤ 1) : Fin k :=
  ⟨⌈δ * (k : ℝ)⌉₊ - 1, ceil_mul_sub_one_lt hk hδ1⟩

/-- Extensional formula for `empiricalQuantileIndex`. -/
theorem empiricalQuantileIndex_def (δ : ℝ) (k : ℕ) (hk : 0 < k) (hδ1 : δ ≤ 1) :
    empiricalQuantileIndex δ k hk hδ1 =
      ⟨⌈δ * (k : ℝ)⌉₊ - 1,
        Nat.lt_of_le_of_lt
          (Nat.sub_le_sub_right
            (Nat.ceil_le.mpr (by have := Nat.cast_nonneg (α := ℝ) k; nlinarith)) 1)
          (Nat.sub_lt hk Nat.one_pos)⟩ := by
  ext
  rfl

@[simp]
theorem val_empiricalQuantileIndex (δ : ℝ) (k : ℕ) (hk : 0 < k) (hδ1 : δ ≤ 1) :
    (empiricalQuantileIndex δ k hk hδ1).1 = ⌈δ * (k : ℝ)⌉₊ - 1 := by
  rfl

/-- For `0 < δ ≤ 1` and `0 < k`, adding `1` to the zero-based index recovers `⌈δ k⌉₊`. -/
theorem val_empiricalQuantileIndex_add_one {δ : ℝ} {k : ℕ} (hδ0 : 0 < δ) (hk : 0 < k)
    (hδ1 : δ ≤ 1) :
    (empiricalQuantileIndex δ k hk hδ1).1 + 1 = ⌈δ * (k : ℝ)⌉₊ := by
  rw [val_empiricalQuantileIndex]
  have hpos := ceil_mul_pos hδ0 hk
  omega

/-- Empirical lower `δ`-quantile of `k > 0` values in a linear order `α`, defined as the
`⌈δ k⌉₊`-th smallest sample via `TauCeti.orderStatistic` (`\label{sec:protocol}`, Step 2 and
Footnote 3). -/
noncomputable def empiricalLowerQuantile {α : Type*} [LinearOrder α] (δ : ℝ) {k : ℕ} (hk : 0 < k)
    (hδ1 : δ ≤ 1) (samples : Fin k → α) : α :=
  TauCeti.orderStatistic (empiricalQuantileIndex δ k hk hδ1) samples

theorem empiricalLowerQuantile_def {α : Type*} [LinearOrder α] (δ : ℝ) {k : ℕ} (hk : 0 < k)
    (hδ1 : δ ≤ 1) (samples : Fin k → α) :
    empiricalLowerQuantile δ hk hδ1 samples =
      TauCeti.orderStatistic (empiricalQuantileIndex δ k hk hδ1) samples := by
  rfl

/-- Strict upper-threshold characterization: for `0 < δ ≤ 1`, the empirical lower `δ`-quantile is
strictly below `t` if and only if at least `⌈δ k⌉₊` samples are strictly below `t`. -/
theorem empiricalLowerQuantile_lt_iff {α : Type*} [LinearOrder α] {δ : ℝ} {k : ℕ}
    (hδ0 : 0 < δ) (hk : 0 < k) (hδ1 : δ ≤ 1) (samples : Fin k → α) (t : α) :
    empiricalLowerQuantile δ hk hδ1 samples < t ↔
      ⌈δ * (k : ℝ)⌉₊ ≤ #{i : Fin k | samples i < t} := by
  rw [empiricalLowerQuantile_def, TauCeti.orderStatistic_lt_iff, Nat.lt_iff_add_one_le,
    val_empiricalQuantileIndex_add_one hδ0 hk hδ1]

/-- Non-strict upper-threshold characterization: for `0 < δ ≤ 1`, the empirical lower `δ`-quantile
is at most `t` if and only if at least `⌈δ k⌉₊` samples are at most `t`. -/
theorem empiricalLowerQuantile_le_iff {α : Type*} [LinearOrder α] {δ : ℝ} {k : ℕ}
    (hδ0 : 0 < δ) (hk : 0 < k) (hδ1 : δ ≤ 1) (samples : Fin k → α) (t : α) :
    empiricalLowerQuantile δ hk hδ1 samples ≤ t ↔
      ⌈δ * (k : ℝ)⌉₊ ≤ #{i : Fin k | samples i ≤ t} := by
  rw [empiricalLowerQuantile_def, TauCeti.orderStatistic_le_iff, Nat.lt_iff_add_one_le,
    val_empiricalQuantileIndex_add_one hδ0 hk hδ1]

/-- Strict lower-threshold characterization: for `0 < δ ≤ 1`, the empirical lower `δ`-quantile
exceeds `t` if and only if fewer than `⌈δ k⌉₊` samples are at most `t`. -/
theorem lt_empiricalLowerQuantile_iff {α : Type*} [LinearOrder α] {δ : ℝ} {k : ℕ}
    (hδ0 : 0 < δ) (hk : 0 < k) (hδ1 : δ ≤ 1) (samples : Fin k → α) (t : α) :
    t < empiricalLowerQuantile δ hk hδ1 samples ↔
      #{i : Fin k | samples i ≤ t} < ⌈δ * (k : ℝ)⌉₊ := by
  rw [← not_le, empiricalLowerQuantile_le_iff hδ0 hk hδ1, not_le]

/-- Pointwise monotonicity of `empiricalLowerQuantile` in the sample tuple. -/
theorem empiricalLowerQuantile_mono {α : Type*} [LinearOrder α] (δ : ℝ) {k : ℕ} (hk : 0 < k)
    (hδ1 : δ ≤ 1) {x y : Fin k → α} (hxy : ∀ i, x i ≤ y i) :
    empiricalLowerQuantile δ hk hδ1 x ≤ empiricalLowerQuantile δ hk hδ1 y := by
  rw [empiricalLowerQuantile_def, empiricalLowerQuantile_def, TauCeti.orderStatistic_le_iff]
  have hself : (empiricalQuantileIndex δ k hk hδ1 : ℕ) <
      #{i : Fin k | y i ≤ TauCeti.orderStatistic (empiricalQuantileIndex δ k hk hδ1) y} :=
    (TauCeti.orderStatistic_le_iff _ y _).mp le_rfl
  refine hself.trans_le (Finset.card_le_card fun i hi ↦ ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact (hxy i).trans hi

/-! ### Additive Chernoff–Hoeffding bounds for `[0, 1]`-valued independent random variables -/

private theorem subgaussianParam_zero_one :
    ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) = (1 / 4 : ℝ≥0) := by
  ext
  simp
  norm_num

/-- Upper-tail additive Chernoff–Hoeffding inequality (`prompt_value_final.tex`, Footnote 5,
line 1219): for mutually independent random variables `B_1, …, B_k` valued a.e. in `[0, 1]` under a
probability measure `μ` and `0 ≤ ζ`,
`μ.real {ω | ζ * k ≤ ∑ i, B_i(ω) - ∑ i, E[B_i]} ≤ exp(-2 k ζ²)`. -/
theorem additive_chernoff_upper {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {k : ℕ} {B : Fin k → Ω → ℝ} (hindep : iIndepFun B μ)
    (hmeas : ∀ i, AEMeasurable (B i) μ) (hb : ∀ i, ∀ᵐ ω ∂μ, B i ω ∈ Set.Icc (0 : ℝ) 1)
    {ζ : ℝ} (hζ : 0 ≤ ζ) :
    μ.real {ω | ζ * (k : ℝ) ≤ (∑ i : Fin k, B i ω) - ∑ i : Fin k, μ[B i]} ≤
      Real.exp (-2 * (k : ℝ) * ζ ^ 2) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · let Y : Fin k → Ω → ℝ := fun i ω ↦ B i ω - μ[B i]
    have hY_indep : iIndepFun Y μ := by
      change iIndepFun (fun i ↦ (fun x ↦ x - μ[B i]) ∘ B i) μ
      exact hindep.comp (fun i x ↦ x - μ[B i]) (fun i ↦ measurable_id.sub_const (μ[B i]))
    have hY_subG : ∀ i ∈ (Finset.univ : Finset (Fin k)), HasSubgaussianMGF (Y i) (1 / 4) μ := by
      intro i _
      have h := hasSubgaussianMGF_of_mem_Icc (μ := μ) (a := 0) (b := 1) (hmeas i) (hb i)
      rwa [subgaussianParam_zero_one] at h
    have hε : 0 ≤ ζ * (k : ℝ) := mul_nonneg hζ (Nat.cast_nonneg k)
    have hbound :=
      HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hY_indep hY_subG hε
    have hset :
        {ω : Ω | ζ * (k : ℝ) ≤ (∑ i : Fin k, B i ω) - ∑ i : Fin k, μ[B i]} =
          {ω : Ω | ζ * (k : ℝ) ≤ ∑ i : Fin k, Y i ω} := by
      ext ω
      simp [Y, Finset.sum_sub_distrib]
    have hexp :
        -((ζ * (k : ℝ)) ^ 2) / (2 * ↑(∑ _i : Fin k, (1 / 4 : ℝ≥0))) =
          -2 * (k : ℝ) * ζ ^ 2 := by
      have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
      field_simp [hkR]
      ring
    rw [hset]
    exact hbound.trans_eq (congr_arg Real.exp hexp)

/-- Lower-tail additive Chernoff–Hoeffding inequality (`prompt_value_final.tex`, Footnote 5,
line 1220): for mutually independent random variables `B_1, …, B_k` valued a.e. in `[0, 1]` under a
probability measure `μ` and `0 ≤ ζ`,
`μ.real {ω | ζ * k ≤ ∑ i, E[B_i] - ∑ i, B_i(ω)} ≤ exp(-2 k ζ²)`. -/
theorem additive_chernoff_lower {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {k : ℕ} {B : Fin k → Ω → ℝ} (hindep : iIndepFun B μ)
    (hmeas : ∀ i, AEMeasurable (B i) μ) (hb : ∀ i, ∀ᵐ ω ∂μ, B i ω ∈ Set.Icc (0 : ℝ) 1)
    {ζ : ℝ} (hζ : 0 ≤ ζ) :
    μ.real {ω | ζ * (k : ℝ) ≤ (∑ i : Fin k, μ[B i]) - ∑ i : Fin k, B i ω} ≤
      Real.exp (-2 * (k : ℝ) * ζ ^ 2) := by
  let B' : Fin k → Ω → ℝ := fun i ω ↦ 1 - B i ω
  have hindep' : iIndepFun B' μ :=
    hindep.comp (fun _ x ↦ 1 - x) (fun _ ↦ measurable_const.sub measurable_id)
  have hmeas' : ∀ i, AEMeasurable (B' i) μ := fun i ↦ aemeasurable_const.sub (hmeas i)
  have hb' : ∀ i, ∀ᵐ ω ∂μ, B' i ω ∈ Set.Icc (0 : ℝ) 1 := by
    intro i
    filter_upwards [hb i] with ω hω
    exact ⟨sub_nonneg.mpr hω.2, sub_le_self 1 hω.1⟩
  have hint : ∀ i, Integrable (B i) μ :=
    fun i ↦ Integrable.of_mem_Icc 0 1 (hmeas i) (hb i)
  have hmean : ∀ i, μ[B' i] = 1 - μ[B i] :=
    fun i ↦ integral_sub (integrable_const 1) (hint i) |>.trans (by simp)
  have hset :
      {ω : Ω | ζ * (k : ℝ) ≤ (∑ i : Fin k, μ[B i]) - ∑ i : Fin k, B i ω} =
        {ω : Ω | ζ * (k : ℝ) ≤ (∑ i : Fin k, B' i ω) - ∑ i : Fin k, μ[B' i]} := by
    ext ω
    simp only [Set.mem_ofPred_eq, B', hmean, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    constructor <;> intro h <;> linarith
  rw [hset]
  exact additive_chernoff_upper μ hindep' hmeas' hb' hζ

/-! ### Protocol probability spaces, estimators, and `ζ`-offset prompt value -/

private theorem measurableSet_rolloutSample {Sigma : Type*} [Countable Sigma] (k : ℕ)
    (s : Set (Fin k → List Sigma)) :
    @MeasurableSet (Fin k → List Sigma)
      (let _ : MeasurableSpace (List Sigma) := ⊤; inferInstance) s := by
  let _ : MeasurableSpace (List Sigma) := ⊤
  have _ : DiscreteMeasurableSpace (List Sigma) := ⟨fun _ ↦ trivial⟩
  exact (Set.to_countable s).measurableSet

private theorem measurableSet_protocol {Sigma : Type*} [Countable Sigma] (k : ℕ)
    (s : Set ((Fin k → List Sigma) × (Fin k → List Sigma))) :
    @MeasurableSet ((Fin k → List Sigma) × (Fin k → List Sigma))
      (let _ : MeasurableSpace (List Sigma) := ⊤; inferInstance) s := by
  let _ : MeasurableSpace (List Sigma) := ⊤
  have _ : DiscreteMeasurableSpace (List Sigma) := ⟨fun _ ↦ trivial⟩
  exact (Set.to_countable s).measurableSet

namespace ThinkingLLM

section WithoutDecidableEq

variable {Sigma : Type*} [Fintype Sigma] (M : ThinkingLLM Sigma)

/-- Empirical probabilistic (a-priori) Levin complexity `\widehat m_k^y` (`\label{sec:protocol}`,
Step 2): the empirical lower `δ`-quantile of `\widetilde{Kt}^\kappa_M(z | y; H^{y,(i)})` across `k`
realized thinking routes `Hs : Fin k → List Sigma`. -/
noncomputable def empiricalPKtt (κ : TokenTimeFun Sigma) (δ : ℝ) {k : ℕ} (hk : 0 < k)
    (hδ1 : δ ≤ 1) (y z : List Sigma) (Hs : Fin k → List Sigma) : ℝ≥0∞ :=
  empiricalLowerQuantile δ hk hδ1 (fun i ↦ M.aprioriKt κ y z (Hs i))

theorem empiricalPKtt_def (κ : TokenTimeFun Sigma) (δ : ℝ) {k : ℕ} (hk : 0 < k) (hδ1 : δ ≤ 1)
    (y z : List Sigma) (Hs : Fin k → List Sigma) :
    M.empiricalPKtt κ δ hk hδ1 y z Hs =
      empiricalLowerQuantile δ hk hδ1 (fun i ↦ M.aprioriKt κ y z (Hs i)) := by
  rfl

/-- Exact equivalence of `empiricalPKtt` with Step 1 of the estimation protocol
(`prompt_value_final.tex`, lines 1134–1141): evaluating only the finite truncations
`t ∈ {0, …, |H^{y,(i)}|}` along each sampled route produces `empiricalPKtt` identically. -/
theorem empiricalPKtt_eq_truncation_inf (κ : TokenTimeFun Sigma) (δ : ℝ) {k : ℕ} (hk : 0 < k)
    (hδ1 : δ ≤ 1) (y z : List Sigma) (Hs : Fin k → List Sigma) :
    M.empiricalPKtt κ δ hk hδ1 y z Hs =
      empiricalLowerQuantile δ hk hδ1
        (fun i ↦ (Finset.Iic (Hs i).length).inf (M.aprioriKtTerm κ y z (Hs i))) := by
  rw [empiricalPKtt_def]
  simp_rw [M.aprioriKt_eq_finset_inf_Iic]

/-- Empirical prompt-value estimator `\widehat{\mathrm{Val}}^\kappa_{M,\delta,k}(p; z) :=
\widehat m_k^\varepsilon - \widehat m_k^p` (`\label{sec:protocol}`, Step 2, lines 1142–1146). -/
noncomputable def protocolPromptValEst (κ : TokenTimeFun Sigma) (δ : ℝ) {k : ℕ} (hk : 0 < k)
    (hδ1 : δ ≤ 1) (p z : List Sigma)
    (ω : (Fin k → List Sigma) × (Fin k → List Sigma)) : ℝ :=
  (M.empiricalPKtt κ δ hk hδ1 [] z ω.1).toReal -
    (M.empiricalPKtt κ δ hk hδ1 p z ω.2).toReal

theorem protocolPromptValEst_def (κ : TokenTimeFun Sigma) (δ : ℝ) {k : ℕ} (hk : 0 < k)
    (hδ1 : δ ≤ 1) (p z : List Sigma)
    (ω : (Fin k → List Sigma) × (Fin k → List Sigma)) :
    M.protocolPromptValEst κ δ hk hδ1 p z ω =
      (M.empiricalPKtt κ δ hk hδ1 [] z ω.1).toReal -
        (M.empiricalPKtt κ δ hk hδ1 p z ω.2).toReal := by
  rfl

end WithoutDecidableEq

variable {Sigma : Type*} [Fintype Sigma] [DecidableEq Sigma] (M : ThinkingLLM Sigma)

/-- Canonical product probability measure `(rolloutPMF y)^⊗k` on `k` independent complete thinking
rollouts `H^{y,(1)}, …, H^{y,(k)} ∈ (Σ*)^k` (`\label{sec:protocol}`, Step 1). -/
noncomputable def rolloutSampleMeasure (y : List Sigma) (k : ℕ) :
    @Measure (Fin k → List Sigma) (let _ : MeasurableSpace (List Sigma) := ⊤; inferInstance) :=
  let _ : MeasurableSpace (List Sigma) := ⊤
  Measure.pi fun _ : Fin k ↦ (M.rolloutPMF y).toMeasure

theorem rolloutSampleMeasure_def (y : List Sigma) (k : ℕ) :
    M.rolloutSampleMeasure y k =
      (let _ : MeasurableSpace (List Sigma) := ⊤
       Measure.pi fun _ : Fin k ↦ (M.rolloutPMF y).toMeasure) := by
  rfl

/-- `rolloutSampleMeasure` is a probability measure for every context `y` and sample size `k`. -/
instance instIsProbabilityMeasureRolloutSample (y : List Sigma) (k : ℕ) :
    IsProbabilityMeasure (M.rolloutSampleMeasure y k) := by
  let _ : MeasurableSpace (List Sigma) := ⊤
  rw [rolloutSampleMeasure_def]
  infer_instance

/-- Complement identity `(rolloutSampleMeasure y k).real sᶜ = 1 - (rolloutSampleMeasure y k).real s`
for any event `s ⊆ (Σ*)^k`. -/
theorem rolloutSampleMeasure_real_compl (y : List Sigma) (k : ℕ)
    (s : Set (Fin k → List Sigma)) :
    (M.rolloutSampleMeasure y k).real sᶜ = 1 - (M.rolloutSampleMeasure y k).real s := by
  let _ : MeasurableSpace (List Sigma) := ⊤
  have hs : MeasurableSet s := measurableSet_rolloutSample k s
  rw [measureReal_compl hs, probReal_univ]

/-- Canonical two-sided protocol probability measure `(rolloutPMF [])^⊗k × (rolloutPMF p)^⊗k` on
`(Fin k → List Sigma) × (Fin k → List Sigma)` modeling `k` independent unprompted rollouts and `k`
independent prompted rollouts (`\label{sec:protocol}`, Step 1). -/
noncomputable def protocolMeasure (p : List Sigma) (k : ℕ) :
    @Measure ((Fin k → List Sigma) × (Fin k → List Sigma))
      (let _ : MeasurableSpace (List Sigma) := ⊤; inferInstance) :=
  let _ : MeasurableSpace (List Sigma) := ⊤
  (M.rolloutSampleMeasure [] k).prod (M.rolloutSampleMeasure p k)

theorem protocolMeasure_def (p : List Sigma) (k : ℕ) :
    M.protocolMeasure p k =
      (let _ : MeasurableSpace (List Sigma) := ⊤
       (M.rolloutSampleMeasure [] k).prod (M.rolloutSampleMeasure p k)) := by
  rfl

/-- `protocolMeasure` is a probability measure for every prompt `p` and sample size `k`. -/
instance instIsProbabilityMeasureProtocol (p : List Sigma) (k : ℕ) :
    IsProbabilityMeasure (M.protocolMeasure p k) := by
  let _ : MeasurableSpace (List Sigma) := ⊤
  rw [protocolMeasure_def]
  infer_instance

/-- Complement identity `(protocolMeasure p k).real sᶜ = 1 - (protocolMeasure p k).real s` for any
two-sided protocol event `s`. -/
theorem protocolMeasure_real_compl (p : List Sigma) (k : ℕ)
    (s : Set ((Fin k → List Sigma) × (Fin k → List Sigma))) :
    (M.protocolMeasure p k).real sᶜ = 1 - (M.protocolMeasure p k).real s := by
  let _ : MeasurableSpace (List Sigma) := ⊤
  have hs : MeasurableSet s := measurableSet_protocol k s
  rw [measureReal_compl hs, probReal_univ]

/-- Marginal law of the unprompted rollout tuple `ω.1` under `protocolMeasure p k`. -/
theorem protocolMeasure_real_fst_preimage (p : List Sigma) (k : ℕ)
    (A : Set (Fin k → List Sigma)) :
    (M.protocolMeasure p k).real (Prod.fst ⁻¹' A) = (M.rolloutSampleMeasure [] k).real A := by
  let _ : MeasurableSpace (List Sigma) := ⊤
  have heq : (Prod.fst ⁻¹' A : Set ((Fin k → List Sigma) × (Fin k → List Sigma))) =
      A ×ˢ Set.univ := by
    ext ω; simp
  rw [heq, measureReal_def, protocolMeasure_def]
  dsimp only
  rw [Measure.prod_prod, measure_univ, mul_one, ← measureReal_def]

/-- Marginal law of the prompted rollout tuple `ω.2` under `protocolMeasure p k`. -/
theorem protocolMeasure_real_snd_preimage (p : List Sigma) (k : ℕ)
    (B : Set (Fin k → List Sigma)) :
    (M.protocolMeasure p k).real (Prod.snd ⁻¹' B) = (M.rolloutSampleMeasure p k).real B := by
  let _ : MeasurableSpace (List Sigma) := ⊤
  have heq : (Prod.snd ⁻¹' B : Set ((Fin k → List Sigma) × (Fin k → List Sigma))) =
      Set.univ ×ˢ B := by
    ext ω; simp
  rw [heq, measureReal_def, protocolMeasure_def]
  dsimp only
  rw [Measure.prod_prod, measure_univ, one_mul, ← measureReal_def]

/-- Product factorization of `protocolMeasure p k` across unprompted and prompted rollout events. -/
theorem protocolMeasure_prod (p : List Sigma) (k : ℕ) (A B : Set (Fin k → List Sigma)) :
    M.protocolMeasure p k (A ×ˢ B) =
      M.rolloutSampleMeasure [] k A * M.rolloutSampleMeasure p k B := by
  let _ : MeasurableSpace (List Sigma) := ⊤
  rw [protocolMeasure_def]
  exact Measure.prod_prod A B

/-- `ζ`-offset thinking prompt value (`prompt_value_final.tex`, lines 1154–1163):
`\widetilde{\mathrm{Val}}^\kappa_{M,\delta;\zeta}(p; z) := \pKtt^\kappa_{M,\delta+\zeta}(z) -
\pKtt^\kappa_{M,\delta-\zeta}(z | p)`. -/
noncomputable def offsetPromptVal (κ : TokenTimeFun Sigma) (δ ζ : ℝ) (p z : List Sigma) : ℝ :=
  (M.unpromptedPKtt κ (δ + ζ) z).toReal - (M.pKtt κ (δ - ζ) p z).toReal

theorem offsetPromptVal_def (κ : TokenTimeFun Sigma) (δ ζ : ℝ) (p z : List Sigma) :
    M.offsetPromptVal κ δ ζ p z =
      (M.unpromptedPKtt κ (δ + ζ) z).toReal - (M.pKtt κ (δ - ζ) p z).toReal := by
  rfl

/-- At offset `ζ = 0`, `offsetPromptVal` coincides with `thinkingAprioriVal`
(`prompt_value_final.tex`, lines 1165–1166). -/
@[simp]
theorem offsetPromptVal_zero (κ : TokenTimeFun Sigma) (δ : ℝ) (p z : List Sigma) :
    M.offsetPromptVal κ δ 0 p z = M.thinkingAprioriVal κ δ p z := by
  rw [offsetPromptVal_def, thinkingAprioriVal_def, add_zero, sub_zero]

/-- Monotonicity of `offsetPromptVal` in the offset `ζ` (`prompt_value_final.tex`, lines 1166–1167)
whenever the upper quantile terms `unpromptedPKtt (δ + ζ₂)` and `pKtt (δ - ζ₁)` are finite. -/
theorem offsetPromptVal_mono (κ : TokenTimeFun Sigma) (δ : ℝ) {ζ₁ ζ₂ : ℝ} (hζ : ζ₁ ≤ ζ₂)
    (p z : List Sigma) (hε_fin : M.unpromptedPKtt κ (δ + ζ₂) z ≠ ⊤)
    (hp_fin : M.pKtt κ (δ - ζ₁) p z ≠ ⊤) :
    M.offsetPromptVal κ δ ζ₁ p z ≤ M.offsetPromptVal κ δ ζ₂ p z := by
  rw [offsetPromptVal_def, offsetPromptVal_def]
  have hε_le : M.unpromptedPKtt κ (δ + ζ₁) z ≤ M.unpromptedPKtt κ (δ + ζ₂) z := by
    rw [unpromptedPKtt_def, unpromptedPKtt_def, pKtt_def, pKtt_def]
    exact pmfLowerQuantile_mono_level (M.rolloutPMF []) (by linarith) _
  have hp_le : M.pKtt κ (δ - ζ₂) p z ≤ M.pKtt κ (δ - ζ₁) p z := by
    rw [pKtt_def, pKtt_def]
    exact pmfLowerQuantile_mono_level (M.rolloutPMF p) (by linarith) _
  have hε_real := ENNReal.toReal_mono hε_fin hε_le
  have hp_real := ENNReal.toReal_mono hp_fin hp_le
  linarith

/-! ### Quantile bracketing and Theorem `\label{thm:estimate}` (probabilistic guarantees) -/

private theorem indicator_rollout_stats (y : List Sigma) (k : ℕ) (E : Set (List Sigma))
    [DecidablePred (· ∈ E)] :
    let _ : MeasurableSpace (List Sigma) := ⊤
    let μ := M.rolloutSampleMeasure y k
    let B : Fin k → (Fin k → List Sigma) → ℝ := fun i Hs ↦ E.indicator 1 (Hs i)
    iIndepFun B μ ∧
      (∀ i, AEMeasurable (B i) μ) ∧
      (∀ i, ∀ᵐ Hs ∂μ, B i Hs ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ Hs, (∑ i : Fin k, B i Hs) = (#{i : Fin k | Hs i ∈ E} : ℝ)) ∧
      (∑ i : Fin k, μ[B i]) = (k : ℝ) * ((M.rolloutPMF y).toMeasure).real E := by
  let _ : MeasurableSpace (List Sigma) := ⊤
  have _ : DiscreteMeasurableSpace (List Sigma) := ⟨fun _ ↦ trivial⟩
  let ν : Measure (List Sigma) := (M.rolloutPMF y).toMeasure
  let indE : List Sigma → ℝ := E.indicator 1
  let B : Fin k → (Fin k → List Sigma) → ℝ := fun i Hs ↦ indE (Hs i)
  have hindE_meas : Measurable indE := measurable_of_countable indE
  have hindep : iIndepFun B (M.rolloutSampleMeasure y k) := by
    rw [rolloutSampleMeasure_def]
    exact iIndepFun_pi fun _ ↦ hindE_meas.aemeasurable
  have hmeas : ∀ i, AEMeasurable (B i) (M.rolloutSampleMeasure y k) :=
    fun i ↦ (hindE_meas.comp (measurable_pi_apply i)).aemeasurable
  have hb : ∀ i, ∀ᵐ Hs ∂M.rolloutSampleMeasure y k, B i Hs ∈ Set.Icc (0 : ℝ) 1 := by
    intro i
    refine Eventually.of_forall fun Hs ↦ ?_
    by_cases h : Hs i ∈ E <;> simp [B, indE, h]
  have hsum_B : ∀ Hs, (∑ i : Fin k, B i Hs) = (#{i : Fin k | Hs i ∈ E} : ℝ) := by
    intro Hs
    have hterm : ∀ i : Fin k, B i Hs = if Hs i ∈ E then (1 : ℝ) else 0 := by
      intro i
      by_cases h : Hs i ∈ E <;> simp [B, indE, h]
    simp_rw [hterm, Finset.sum_boole]
  have hmean_i : ∀ i : Fin k, (M.rolloutSampleMeasure y k)[B i] = ν.real E := by
    intro i
    have heq_B : B i = (Function.eval i ⁻¹' E).indicator (1 : (Fin k → List Sigma) → ℝ) := by
      ext Hs
      by_cases h : Hs i ∈ E <;> simp [B, indE, h]
    have hmp : MeasurePreserving (Function.eval i) (M.rolloutSampleMeasure y k) ν := by
      rw [rolloutSampleMeasure_def]
      exact measurePreserving_eval (fun _ : Fin k ↦ ν) i
    rw [heq_B, integral_indicator_one (measurableSet_rolloutSample k _), measureReal_def,
      hmp.measure_preimage MeasurableSet.of_discrete.nullMeasurableSet, ← measureReal_def]
  have hsum_mean : (∑ i : Fin k, (M.rolloutSampleMeasure y k)[B i]) = (k : ℝ) * ν.real E := by
    simp [hmean_i]
  exact ⟨hindep, hmeas, hb, hsum_B, hsum_mean⟩

private theorem empiricalPKtt_lt_lower_prob_le (κ : TokenTimeFun Sigma) {δ ζ : ℝ} {k : ℕ}
    (hk : 0 < k) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hζ0 : 0 < ζ) (hζ_δ : ζ < δ)
    (y z : List Sigma) :
    (M.rolloutSampleMeasure y k).real
        {Hs | M.empiricalPKtt κ δ hk hδ1.le y z Hs < M.pKtt κ (δ - ζ) y z} ≤
      Real.exp (-2 * (k : ℝ) * ζ ^ 2) := by
  classical
  let _ : MeasurableSpace (List Sigma) := ⊤
  let qMinus := M.pKtt κ (δ - ζ) y z
  let E : Set (List Sigma) := {H | M.aprioriKt κ y z H < qMinus}
  obtain ⟨hindep, hmeas, hb, hsum_B, hsum_mean⟩ := M.indicator_rollout_stats y k E
  have hp_enn : (M.rolloutPMF y).toMeasure E ≤ ENNReal.ofReal (δ - ζ) := by
    simpa [E, qMinus, pKtt_def] using
      pmf_lt_lowerQuantile_le (M.rolloutPMF y) (δ - ζ) (M.aprioriKt κ y z)
  have hp_real : ((M.rolloutPMF y).toMeasure).real E ≤ δ - ζ := by
    rw [measureReal_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hp_enn).trans_eq
      (ENNReal.toReal_ofReal (by linarith))
  have hsub :
      {Hs : Fin k → List Sigma | M.empiricalPKtt κ δ hk hδ1.le y z Hs < qMinus} ⊆
        {Hs : Fin k → List Sigma |
          ζ * (k : ℝ) ≤
            (∑ i : Fin k, E.indicator (1 : List Sigma → ℝ) (Hs i)) -
              ∑ i : Fin k, (M.rolloutSampleMeasure y k)[fun ω ↦ E.indicator 1 (ω i)]} := by
    intro Hs hHs
    rw [Set.mem_ofPred_eq, empiricalPKtt_def,
      empiricalLowerQuantile_lt_iff hδ0 hk hδ1.le] at hHs
    rw [Set.mem_ofPred_eq, hsum_B Hs, hsum_mean]
    have hcard_ge : δ * (k : ℝ) ≤ (#{i : Fin k | Hs i ∈ E} : ℝ) := by
      have hceil : δ * (k : ℝ) ≤ (⌈δ * (k : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
      have hnat : (⌈δ * (k : ℝ)⌉₊ : ℝ) ≤ (#{i : Fin k | Hs i ∈ E} : ℝ) := by
        exact_mod_cast hHs
      exact hceil.trans hnat
    have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hmean_le : (k : ℝ) * ((M.rolloutPMF y).toMeasure).real E ≤ (k : ℝ) * (δ - ζ) :=
      mul_le_mul_of_nonneg_left hp_real hk_nonneg
    linarith
  exact (measureReal_mono hsub).trans
    (additive_chernoff_upper (M.rolloutSampleMeasure y k) hindep hmeas hb hζ0.le)

private theorem upper_lt_empiricalPKtt_prob_le (κ : TokenTimeFun Sigma) {δ ζ : ℝ} {k : ℕ}
    (hk : 0 < k) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hζ0 : 0 < ζ) (hζ_one : ζ < 1 - δ)
    (y z : List Sigma) :
    (M.rolloutSampleMeasure y k).real
        {Hs | M.pKtt κ (δ + ζ) y z < M.empiricalPKtt κ δ hk hδ1.le y z Hs} ≤
      Real.exp (-2 * (k : ℝ) * ζ ^ 2) := by
  classical
  let _ : MeasurableSpace (List Sigma) := ⊤
  let qPlus := M.pKtt κ (δ + ζ) y z
  let E : Set (List Sigma) := {H | M.aprioriKt κ y z H ≤ qPlus}
  obtain ⟨hindep, hmeas, hb, hsum_B, hsum_mean⟩ := M.indicator_rollout_stats y k E
  have hle1 : δ + ζ ≤ 1 := by linarith
  have hp_enn : ENNReal.ofReal (δ + ζ) ≤ (M.rolloutPMF y).toMeasure E := by
    simpa [E, qPlus, pKtt_def] using
      le_pmf_le_lowerQuantile (M.rolloutPMF y) hle1 (M.aprioriKt κ y z)
  have hp_real : δ + ζ ≤ ((M.rolloutPMF y).toMeasure).real E := by
    rw [measureReal_def]
    have h1 := ENNReal.toReal_mono (measure_ne_top _ _) hp_enn
    rwa [ENNReal.toReal_ofReal (by linarith)] at h1
  have hsub :
      {Hs : Fin k → List Sigma | qPlus < M.empiricalPKtt κ δ hk hδ1.le y z Hs} ⊆
        {Hs : Fin k → List Sigma |
          ζ * (k : ℝ) ≤
            (∑ i : Fin k, (M.rolloutSampleMeasure y k)[fun ω ↦ E.indicator 1 (ω i)]) -
              ∑ i : Fin k, E.indicator (1 : List Sigma → ℝ) (Hs i)} := by
    intro Hs hHs
    rw [Set.mem_ofPred_eq, empiricalPKtt_def,
      lt_empiricalLowerQuantile_iff hδ0 hk hδ1.le] at hHs
    rw [Set.mem_ofPred_eq, hsum_B Hs, hsum_mean]
    have hcard_lt : (#{i : Fin k | Hs i ∈ E} : ℝ) < δ * (k : ℝ) := Nat.lt_ceil.mp hHs
    have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hmean_ge : (k : ℝ) * (δ + ζ) ≤ (k : ℝ) * ((M.rolloutPMF y).toMeasure).real E :=
      mul_le_mul_of_nonneg_left hp_real hk_nonneg
    linarith
  exact (measureReal_mono hsub).trans
    (additive_chernoff_lower (M.rolloutSampleMeasure y k) hindep hmeas hb hζ0.le)

/-- Single-context quantile-bracketing failure bound (`prompt_value_final.tex`, lines 1224–1226):
for `0 < k`, `δ ∈ (0, 1)`, and `0 < ζ < min(δ, 1 - δ)`, the probability that `\widehat m_k^y` falls
outside `[\pKtt_{\delta-\zeta}(z | y), \pKtt_{\delta+\zeta}(z | y)]` is at most `2 exp(-2 k ζ²)`. -/
theorem single_context_quantile_estimation_compl (κ : TokenTimeFun Sigma) {δ ζ : ℝ} {k : ℕ}
    (hk : 0 < k) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hζ0 : 0 < ζ) (hζ : ζ < min δ (1 - δ))
    (y z : List Sigma) :
    (M.rolloutSampleMeasure y k).real
        {Hs |
          ¬ (M.pKtt κ (δ - ζ) y z ≤ M.empiricalPKtt κ δ hk hδ1.le y z Hs ∧
              M.empiricalPKtt κ δ hk hδ1.le y z Hs ≤ M.pKtt κ (δ + ζ) y z)} ≤
      2 * Real.exp (-2 * (k : ℝ) * ζ ^ 2) := by
  have hζ_δ : ζ < δ := (lt_min_iff.mp hζ).1
  have hζ_one : ζ < 1 - δ := (lt_min_iff.mp hζ).2
  have hsub :
      {Hs : Fin k → List Sigma |
        ¬ (M.pKtt κ (δ - ζ) y z ≤ M.empiricalPKtt κ δ hk hδ1.le y z Hs ∧
            M.empiricalPKtt κ δ hk hδ1.le y z Hs ≤ M.pKtt κ (δ + ζ) y z)} ⊆
        {Hs | M.empiricalPKtt κ δ hk hδ1.le y z Hs < M.pKtt κ (δ - ζ) y z} ∪
          {Hs | M.pKtt κ (δ + ζ) y z < M.empiricalPKtt κ δ hk hδ1.le y z Hs} := by
    intro Hs hnot
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hnot ⊢
    by_cases h1 : M.pKtt κ (δ - ζ) y z ≤ M.empiricalPKtt κ δ hk hδ1.le y z Hs
    · exact Or.inr (lt_of_not_ge fun h2 ↦ hnot ⟨h1, h2⟩)
    · exact Or.inl (lt_of_not_ge h1)
  have hlow := M.empiricalPKtt_lt_lower_prob_le κ hk hδ0 hδ1 hζ0 hζ_δ y z
  have hhigh := M.upper_lt_empiricalPKtt_prob_le κ hk hδ0 hδ1 hζ0 hζ_one y z
  calc
    (M.rolloutSampleMeasure y k).real _
        ≤ (M.rolloutSampleMeasure y k).real
            ({Hs | M.empiricalPKtt κ δ hk hδ1.le y z Hs < M.pKtt κ (δ - ζ) y z} ∪
              {Hs | M.pKtt κ (δ + ζ) y z < M.empiricalPKtt κ δ hk hδ1.le y z Hs}) :=
          measureReal_mono hsub
    _ ≤ (M.rolloutSampleMeasure y k).real
          {Hs | M.empiricalPKtt κ δ hk hδ1.le y z Hs < M.pKtt κ (δ - ζ) y z} +
        (M.rolloutSampleMeasure y k).real
          {Hs | M.pKtt κ (δ + ζ) y z < M.empiricalPKtt κ δ hk hδ1.le y z Hs} :=
          measureReal_union_le _ _
    _ ≤ 2 * Real.exp (-2 * (k : ℝ) * ζ ^ 2) := by linarith

/-- Single-context quantile bracketing (`prompt_value_final.tex`, lines 1200–1226): for `0 < k`,
`δ ∈ (0, 1)`, and `0 < ζ < min(δ, 1 - δ)`, `\widehat m_k^y` lies in
`[\pKtt^\kappa_{M,\delta-\zeta}(z | y), \pKtt^\kappa_{M,\delta+\zeta}(z | y)]` with probability at
least `1 - 2 exp(-2 k ζ²)`. -/
theorem single_context_quantile_estimation (κ : TokenTimeFun Sigma) {δ ζ : ℝ} {k : ℕ}
    (hk : 0 < k) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hζ0 : 0 < ζ) (hζ : ζ < min δ (1 - δ))
    (y z : List Sigma) :
    1 - 2 * Real.exp (-2 * (k : ℝ) * ζ ^ 2) ≤
      (M.rolloutSampleMeasure y k).real
        {Hs |
          M.pKtt κ (δ - ζ) y z ≤ M.empiricalPKtt κ δ hk hδ1.le y z Hs ∧
            M.empiricalPKtt κ δ hk hδ1.le y z Hs ≤ M.pKtt κ (δ + ζ) y z} := by
  let Good : Set (Fin k → List Sigma) :=
    {Hs |
      M.pKtt κ (δ - ζ) y z ≤ M.empiricalPKtt κ δ hk hδ1.le y z Hs ∧
        M.empiricalPKtt κ δ hk hδ1.le y z Hs ≤ M.pKtt κ (δ + ζ) y z}
  have hcompl := M.rolloutSampleMeasure_real_compl y k Good
  have hbad := M.single_context_quantile_estimation_compl κ hk hδ0 hδ1 hζ0 hζ y z
  change 1 - 2 * Real.exp (-2 * (k : ℝ) * ζ ^ 2) ≤ (M.rolloutSampleMeasure y k).real Good
  change (M.rolloutSampleMeasure y k).real Goodᶜ ≤ 2 * Real.exp (-2 * (k : ℝ) * ζ ^ 2) at hbad
  linarith

/-- Simultaneous two-context quantile bracketing (`\label{thm:estimate}`, lines 1169–1181):
for `0 < k`, `δ ∈ (0, 1)`, and `0 < ζ < min(δ, 1 - δ)`, under `protocolMeasure p k` with
probability at least `1 - 4 exp(-2 k ζ²)`, both `\widehat m_k^\varepsilon` and `\widehat m_k^p`
simultaneously lie in their respective `[δ - ζ, δ + ζ]` population quantile intervals. -/
theorem thm_estimate_simultaneous_quantiles (κ : TokenTimeFun Sigma) {δ ζ : ℝ} {k : ℕ}
    (hk : 0 < k) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hζ0 : 0 < ζ) (hζ : ζ < min δ (1 - δ))
    (p z : List Sigma) :
    1 - 4 * Real.exp (-2 * (k : ℝ) * ζ ^ 2) ≤
      (M.protocolMeasure p k).real
        {ω |
          (M.unpromptedPKtt κ (δ - ζ) z ≤ M.empiricalPKtt κ δ hk hδ1.le [] z ω.1 ∧
            M.empiricalPKtt κ δ hk hδ1.le [] z ω.1 ≤ M.unpromptedPKtt κ (δ + ζ) z) ∧
          (M.pKtt κ (δ - ζ) p z ≤ M.empiricalPKtt κ δ hk hδ1.le p z ω.2 ∧
            M.empiricalPKtt κ δ hk hδ1.le p z ω.2 ≤ M.pKtt κ (δ + ζ) p z)} := by
  let Badε : Set (Fin k → List Sigma) :=
    {Hs |
      ¬ (M.pKtt κ (δ - ζ) [] z ≤ M.empiricalPKtt κ δ hk hδ1.le [] z Hs ∧
          M.empiricalPKtt κ δ hk hδ1.le [] z Hs ≤ M.pKtt κ (δ + ζ) [] z)}
  let Badp : Set (Fin k → List Sigma) :=
    {Hs |
      ¬ (M.pKtt κ (δ - ζ) p z ≤ M.empiricalPKtt κ δ hk hδ1.le p z Hs ∧
          M.empiricalPKtt κ δ hk hδ1.le p z Hs ≤ M.pKtt κ (δ + ζ) p z)}
  let Good : Set ((Fin k → List Sigma) × (Fin k → List Sigma)) :=
    {ω |
      (M.unpromptedPKtt κ (δ - ζ) z ≤ M.empiricalPKtt κ δ hk hδ1.le [] z ω.1 ∧
        M.empiricalPKtt κ δ hk hδ1.le [] z ω.1 ≤ M.unpromptedPKtt κ (δ + ζ) z) ∧
      (M.pKtt κ (δ - ζ) p z ≤ M.empiricalPKtt κ δ hk hδ1.le p z ω.2 ∧
        M.empiricalPKtt κ δ hk hδ1.le p z ω.2 ≤ M.pKtt κ (δ + ζ) p z)}
  have hcompl_sub : Goodᶜ ⊆ (Prod.fst ⁻¹' Badε) ∪ (Prod.snd ⁻¹' Badp) := by
    intro ω hω
    simp only [Good, Badε, Badp, unpromptedPKtt_apply, Set.mem_compl_iff, Set.mem_ofPred_eq,
      Set.mem_union, Set.mem_preimage] at hω ⊢
    tauto
  have hbad_union :
      (M.protocolMeasure p k).real Goodᶜ ≤ 4 * Real.exp (-2 * (k : ℝ) * ζ ^ 2) := by
    calc
      (M.protocolMeasure p k).real Goodᶜ
          ≤ (M.protocolMeasure p k).real ((Prod.fst ⁻¹' Badε) ∪ (Prod.snd ⁻¹' Badp)) :=
            measureReal_mono hcompl_sub
      _ ≤ (M.protocolMeasure p k).real (Prod.fst ⁻¹' Badε) +
            (M.protocolMeasure p k).real (Prod.snd ⁻¹' Badp) :=
            measureReal_union_le _ _
      _ = (M.rolloutSampleMeasure [] k).real Badε +
            (M.rolloutSampleMeasure p k).real Badp := by
            rw [M.protocolMeasure_real_fst_preimage, M.protocolMeasure_real_snd_preimage]
      _ ≤ 2 * Real.exp (-2 * (k : ℝ) * ζ ^ 2) + 2 * Real.exp (-2 * (k : ℝ) * ζ ^ 2) :=
            add_le_add
              (M.single_context_quantile_estimation_compl κ hk hδ0 hδ1 hζ0 hζ [] z)
              (M.single_context_quantile_estimation_compl κ hk hδ0 hδ1 hζ0 hζ p z)
      _ = 4 * Real.exp (-2 * (k : ℝ) * ζ ^ 2) := by ring
  have hcompl_eq := M.protocolMeasure_real_compl p k Good
  change 1 - 4 * Real.exp (-2 * (k : ℝ) * ζ ^ 2) ≤ (M.protocolMeasure p k).real Good
  linarith

/-- Deterministic interval deduction (`prompt_value_final.tex`, lines 1229–1245): whenever both
empirical quantiles lie in their `[δ - ζ, δ + ζ]` population brackets and the upper quantiles
`\pKtt_{\delta+\zeta}(z)` and `\pKtt_{\delta+\zeta}(z | p)` are finite, both empirical quantiles
are finite and `protocolPromptValEst` lies in `[offsetPromptVal (-ζ), offsetPromptVal ζ]`. -/
theorem protocolPromptValEst_mem_Icc_of_brackets (κ : TokenTimeFun Sigma) {δ ζ : ℝ} {k : ℕ}
    (hk : 0 < k) (hδ1 : δ ≤ 1) {p z : List Sigma}
    {ω : (Fin k → List Sigma) × (Fin k → List Sigma)}
    (hε_fin : M.unpromptedPKtt κ (δ + ζ) z ≠ ⊤)
    (hp_fin : M.pKtt κ (δ + ζ) p z ≠ ⊤)
    (hε_br :
      M.unpromptedPKtt κ (δ - ζ) z ≤ M.empiricalPKtt κ δ hk hδ1 [] z ω.1 ∧
        M.empiricalPKtt κ δ hk hδ1 [] z ω.1 ≤ M.unpromptedPKtt κ (δ + ζ) z)
    (hp_br :
      M.pKtt κ (δ - ζ) p z ≤ M.empiricalPKtt κ δ hk hδ1 p z ω.2 ∧
        M.empiricalPKtt κ δ hk hδ1 p z ω.2 ≤ M.pKtt κ (δ + ζ) p z) :
    M.empiricalPKtt κ δ hk hδ1 [] z ω.1 ≠ ⊤ ∧
      M.empiricalPKtt κ δ hk hδ1 p z ω.2 ≠ ⊤ ∧
      M.offsetPromptVal κ δ (-ζ) p z ≤ M.protocolPromptValEst κ δ hk hδ1 p z ω ∧
      M.protocolPromptValEst κ δ hk hδ1 p z ω ≤ M.offsetPromptVal κ δ ζ p z := by
  have hmε_fin : M.empiricalPKtt κ δ hk hδ1 [] z ω.1 ≠ ⊤ :=
    ne_top_of_le_ne_top hε_fin hε_br.2
  have hmp_fin : M.empiricalPKtt κ δ hk hδ1 p z ω.2 ≠ ⊤ :=
    ne_top_of_le_ne_top hp_fin hp_br.2
  have hε_lo : (M.unpromptedPKtt κ (δ - ζ) z).toReal ≤
      (M.empiricalPKtt κ δ hk hδ1 [] z ω.1).toReal :=
    ENNReal.toReal_mono hmε_fin hε_br.1
  have hε_hi : (M.empiricalPKtt κ δ hk hδ1 [] z ω.1).toReal ≤
      (M.unpromptedPKtt κ (δ + ζ) z).toReal :=
    ENNReal.toReal_mono hε_fin hε_br.2
  have hp_lo : (M.pKtt κ (δ - ζ) p z).toReal ≤
      (M.empiricalPKtt κ δ hk hδ1 p z ω.2).toReal :=
    ENNReal.toReal_mono hmp_fin hp_br.1
  have hp_hi : (M.empiricalPKtt κ δ hk hδ1 p z ω.2).toReal ≤
      (M.pKtt κ (δ + ζ) p z).toReal :=
    ENNReal.toReal_mono hp_fin hp_br.2
  refine ⟨hmε_fin, hmp_fin, ?_, ?_⟩
  · rw [offsetPromptVal_def, protocolPromptValEst_def]
    have h1 : δ + -ζ = δ - ζ := by ring
    have h2 : δ - -ζ = δ + ζ := by ring
    rw [h1, h2]
    linarith
  · rw [offsetPromptVal_def, protocolPromptValEst_def]
    linarith

/-- Necessary and sufficient condition for all four population quantiles in the `ζ`-offset prompt
value interval `[\widetilde{\mathrm{Val}}^\kappa_{M,\delta;-\zeta}(p; z),
\widetilde{\mathrm{Val}}^\kappa_{M,\delta;\zeta}(p; z)]` to be finite (`0 ≤ ζ`): by quantile
monotonicity in the level, finiteness of all four endpoints reduces to finiteness of the two upper
quantiles `\pKtt^\kappa_{M,\delta+\zeta}(z)` and `\pKtt^\kappa_{M,\delta+\zeta}(z | p)`. -/
theorem offsetPromptVal_endpoints_ne_top_iff (κ : TokenTimeFun Sigma) (δ : ℝ) {ζ : ℝ}
    (hζ : 0 ≤ ζ) (p z : List Sigma) :
    (M.unpromptedPKtt κ (δ - ζ) z ≠ ⊤ ∧ M.unpromptedPKtt κ (δ + ζ) z ≠ ⊤ ∧
        M.pKtt κ (δ - ζ) p z ≠ ⊤ ∧ M.pKtt κ (δ + ζ) p z ≠ ⊤) ↔
      (M.unpromptedPKtt κ (δ + ζ) z ≠ ⊤ ∧ M.pKtt κ (δ + ζ) p z ≠ ⊤) := by
  constructor
  · rintro ⟨-, hε, -, hp⟩
    exact ⟨hε, hp⟩
  · rintro ⟨hε, hp⟩
    have hε_le : M.unpromptedPKtt κ (δ - ζ) z ≤ M.unpromptedPKtt κ (δ + ζ) z := by
      rw [unpromptedPKtt_def, unpromptedPKtt_def, pKtt_def, pKtt_def]
      exact pmfLowerQuantile_mono_level (M.rolloutPMF []) (by linarith) _
    have hp_le : M.pKtt κ (δ - ζ) p z ≤ M.pKtt κ (δ + ζ) p z := by
      rw [pKtt_def, pKtt_def]
      exact pmfLowerQuantile_mono_level (M.rolloutPMF p) (by linarith) _
    exact ⟨ne_top_of_le_ne_top hε hε_le, hε, ne_top_of_le_ne_top hp hp_le, hp⟩

/-- High-probability `ζ`-offset prompt-value interval (`\label{thm:estimate}`, lines 1182–1191):
for `0 < k`, `δ ∈ (0, 1)`, and `0 < ζ < min(δ, 1 - δ)`, whenever `\pKtt^\kappa_{M,\delta+\zeta}(z)`
and `\pKtt^\kappa_{M,\delta+\zeta}(z | p)` are finite, with probability at least
`1 - 4 exp(-2 k ζ²)` under `protocolMeasure p k`, both empirical quantiles are finite and
`\widehat{\mathrm{Val}}^\kappa_{M,\delta,k}(p; z) ∈
[\widetilde{\mathrm{Val}}^\kappa_{M,\delta;-\zeta}(p; z),
 \widetilde{\mathrm{Val}}^\kappa_{M,\delta;\zeta}(p; z)]`. -/
theorem thm_estimate_prompt_value_interval (κ : TokenTimeFun Sigma) {δ ζ : ℝ} {k : ℕ}
    (hk : 0 < k) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hζ0 : 0 < ζ) (hζ : ζ < min δ (1 - δ))
    (p z : List Sigma) (hε_fin : M.unpromptedPKtt κ (δ + ζ) z ≠ ⊤)
    (hp_fin : M.pKtt κ (δ + ζ) p z ≠ ⊤) :
    1 - 4 * Real.exp (-2 * (k : ℝ) * ζ ^ 2) ≤
      (M.protocolMeasure p k).real
        {ω |
          M.empiricalPKtt κ δ hk hδ1.le [] z ω.1 ≠ ⊤ ∧
            M.empiricalPKtt κ δ hk hδ1.le p z ω.2 ≠ ⊤ ∧
            M.offsetPromptVal κ δ (-ζ) p z ≤ M.protocolPromptValEst κ δ hk hδ1.le p z ω ∧
            M.protocolPromptValEst κ δ hk hδ1.le p z ω ≤ M.offsetPromptVal κ δ ζ p z} := by
  refine (M.thm_estimate_simultaneous_quantiles κ hk hδ0 hδ1 hζ0 hζ p z).trans
    (measureReal_mono fun ω hω ↦ ?_)
  exact M.protocolPromptValEst_mem_Icc_of_brackets κ hk hδ1.le hε_fin hp_fin hω.1 hω.2

end ThinkingLLM

/-! ### Truncation accounting and polynomial running-time bound -/

/-- Maximum thinking length `T := max_{y ∈ {ε, p}, i < k} |H^{y,(i)}|` attained across all `2k`
sampled thinking routes in a protocol execution `ω = (Hs_ε, Hs_p)` (`\label{thm:estimate}`,
lines 1195–1196). -/
def protocolMaxThinkingTime {Sigma : Type*} {k : ℕ}
    (ω : (Fin k → List Sigma) × (Fin k → List Sigma)) : ℕ :=
  max (Finset.univ.sup fun i : Fin k ↦ (ω.1 i).length)
    (Finset.univ.sup fun i : Fin k ↦ (ω.2 i).length)

theorem protocolMaxThinkingTime_def {Sigma : Type*} {k : ℕ}
    (ω : (Fin k → List Sigma) × (Fin k → List Sigma)) :
    protocolMaxThinkingTime ω =
      max (Finset.univ.sup fun i : Fin k ↦ (ω.1 i).length)
        (Finset.univ.sup fun i : Fin k ↦ (ω.2 i).length) := by
  rfl

/-- Every unprompted sampled route `ω.1 i` has length at most `protocolMaxThinkingTime ω`. -/
theorem length_fst_le_protocolMaxThinkingTime {Sigma : Type*} {k : ℕ}
    (ω : (Fin k → List Sigma) × (Fin k → List Sigma)) (i : Fin k) :
    (ω.1 i).length ≤ protocolMaxThinkingTime ω :=
  (Finset.le_sup (f := fun j : Fin k ↦ (ω.1 j).length) (Finset.mem_univ i)).trans
    (le_max_left _ _)

/-- Every prompted sampled route `ω.2 i` has length at most `protocolMaxThinkingTime ω`. -/
theorem length_snd_le_protocolMaxThinkingTime {Sigma : Type*} {k : ℕ}
    (ω : (Fin k → List Sigma) × (Fin k → List Sigma)) (i : Fin k) :
    (ω.2 i).length ≤ protocolMaxThinkingTime ω :=
  (Finset.le_sup (f := fun j : Fin k ↦ (ω.2 j).length) (Finset.mem_univ i)).trans
    (le_max_right _ _)

/-- Every unprompted route `ω.1 i` has at most `T + 1` relevant truncations `0 ≤ t ≤ |ω.1 i|`
(`prompt_value_final.tex`, lines 1247–1248). -/
theorem card_truncations_fst_le {Sigma : Type*} {k : ℕ}
    (ω : (Fin k → List Sigma) × (Fin k → List Sigma)) (i : Fin k) :
    (Finset.Iic (ω.1 i).length).card ≤ protocolMaxThinkingTime ω + 1 := by
  rw [Nat.card_Iic]
  exact Nat.add_le_add_right (length_fst_le_protocolMaxThinkingTime ω i) 1

/-- Every prompted route `ω.2 i` has at most `T + 1` relevant truncations `0 ≤ t ≤ |ω.2 i|`
(`prompt_value_final.tex`, lines 1247–1248). -/
theorem card_truncations_snd_le {Sigma : Type*} {k : ℕ}
    (ω : (Fin k → List Sigma) × (Fin k → List Sigma)) (i : Fin k) :
    (Finset.Iic (ω.2 i).length).card ≤ protocolMaxThinkingTime ω + 1 := by
  rw [Nat.card_Iic]
  exact Nat.add_le_add_right (length_snd_le_protocolMaxThinkingTime ω i) 1

/-- Exact list of next-token sampling contexts `y ++ H.take s` (`0 ≤ s ≤ |H|`) queried across all
`2k` complete thinking rollouts in `ω = (Hs_ε, Hs_p)`. -/
def protocolSampleContexts {Sigma : Type*} (p : List Sigma) {k : ℕ}
    (ω : (Fin k → List Sigma) × (Fin k → List Sigma)) : List (List Sigma) :=
  ((List.finRange k).flatMap fun i ↦
    (List.range ((ω.1 i).length + 1)).map fun s ↦ (ω.1 i).take s) ++
  ((List.finRange k).flatMap fun i ↦
    (List.range ((ω.2 i).length + 1)).map fun s ↦ p ++ (ω.2 i).take s)

theorem protocolSampleContexts_def {Sigma : Type*} (p : List Sigma) {k : ℕ}
    (ω : (Fin k → List Sigma) × (Fin k → List Sigma)) :
    protocolSampleContexts p ω =
      ((List.finRange k).flatMap fun i ↦
        (List.range ((ω.1 i).length + 1)).map fun s ↦ (ω.1 i).take s) ++
      ((List.finRange k).flatMap fun i ↦
        (List.range ((ω.2 i).length + 1)).map fun s ↦ p ++ (ω.2 i).take s) := by
  rfl

/-- The protocol performs at most `2 k (T + 1)` next-token rollout steps across both sides. -/
theorem length_protocolSampleContexts_le {Sigma : Type*} (p : List Sigma) {k : ℕ}
    (ω : (Fin k → List Sigma) × (Fin k → List Sigma)) :
    (protocolSampleContexts p ω).length ≤ 2 * k * (protocolMaxThinkingTime ω + 1) := by
  rw [protocolSampleContexts_def, List.length_append, List.length_flatMap, List.length_flatMap]
  have h1 :
      ((List.finRange k).map fun i ↦
          ((List.range ((ω.1 i).length + 1)).map fun s ↦ (ω.1 i).take s).length).sum ≤
        k * (protocolMaxThinkingTime ω + 1) := by
    calc
      _ ≤ ((List.finRange k).map fun _ ↦ protocolMaxThinkingTime ω + 1).sum := by
            refine List.sum_le_sum fun i _ ↦ ?_
            simp only [List.length_map, List.length_range]
            exact Nat.add_le_add_right (length_fst_le_protocolMaxThinkingTime ω i) 1
      _ = k * (protocolMaxThinkingTime ω + 1) := by simp
  have h2 :
      ((List.finRange k).map fun i ↦
          ((List.range ((ω.2 i).length + 1)).map fun s ↦ p ++ (ω.2 i).take s).length).sum ≤
        k * (protocolMaxThinkingTime ω + 1) := by
    calc
      _ ≤ ((List.finRange k).map fun _ ↦ protocolMaxThinkingTime ω + 1).sum := by
            refine List.sum_le_sum fun i _ ↦ ?_
            simp only [List.length_map, List.length_range]
            exact Nat.add_le_add_right (length_snd_le_protocolMaxThinkingTime ω i) 1
      _ = k * (protocolMaxThinkingTime ω + 1) := by simp
  exact (Nat.add_le_add h1 h2).trans_eq (by ring)

/-- Every context sampled during the thinking rollouts has length at most `|p| + T`. -/
theorem length_mem_protocolSampleContexts_le {Sigma : Type*} {p : List Sigma} {k : ℕ}
    {ω : (Fin k → List Sigma) × (Fin k → List Sigma)} {c : List Sigma}
    (hc : c ∈ protocolSampleContexts p ω) :
    c.length ≤ p.length + protocolMaxThinkingTime ω := by
  rw [protocolSampleContexts_def, List.mem_append] at hc
  rcases hc with hc1 | hc2
  · rcases List.mem_flatMap.mp hc1 with ⟨i, -, hs⟩
    rcases List.mem_map.mp hs with ⟨s, -, rfl⟩
    have hlen : ((ω.1 i).take s).length ≤ (ω.1 i).length := List.length_take_le' _ _
    have hT := length_fst_le_protocolMaxThinkingTime ω i
    omega
  · rcases List.mem_flatMap.mp hc2 with ⟨i, -, hs⟩
    rcases List.mem_map.mp hs with ⟨s, -, rfl⟩
    rw [List.length_append]
    have hlen : ((ω.2 i).take s).length ≤ (ω.2 i).length := List.length_take_le' _ _
    have hT := length_snd_le_protocolMaxThinkingTime ω i
    omega

/-- Exact list of truncation triples `(y, routePrefix H t, t)` (`0 ≤ t ≤ |H|`) evaluated across all
`2k` routes in Step 1 of the protocol. -/
def protocolTruncationQueries {Sigma : Type*} (p : List Sigma) {k : ℕ}
    (ω : (Fin k → List Sigma) × (Fin k → List Sigma)) :
    List (List Sigma × List Sigma × ℕ) :=
  ((List.finRange k).flatMap fun i ↦
    (List.range ((ω.1 i).length + 1)).map fun t ↦ ([], routePrefix (ω.1 i) t, t)) ++
  ((List.finRange k).flatMap fun i ↦
    (List.range ((ω.2 i).length + 1)).map fun t ↦ (p, routePrefix (ω.2 i) t, t))

theorem protocolTruncationQueries_def {Sigma : Type*} (p : List Sigma) {k : ℕ}
    (ω : (Fin k → List Sigma) × (Fin k → List Sigma)) :
    protocolTruncationQueries p ω =
      ((List.finRange k).flatMap fun i ↦
        (List.range ((ω.1 i).length + 1)).map fun t ↦ ([], routePrefix (ω.1 i) t, t)) ++
      ((List.finRange k).flatMap fun i ↦
        (List.range ((ω.2 i).length + 1)).map fun t ↦ (p, routePrefix (ω.2 i) t, t)) := by
  rfl

/-- Total number of truncation evaluations across both sides is at most `2 k (T + 1)`. -/
theorem length_protocolTruncationQueries_le {Sigma : Type*} (p : List Sigma) {k : ℕ}
    (ω : (Fin k → List Sigma) × (Fin k → List Sigma)) :
    (protocolTruncationQueries p ω).length ≤ 2 * k * (protocolMaxThinkingTime ω + 1) := by
  rw [protocolTruncationQueries_def, List.length_append, List.length_flatMap, List.length_flatMap]
  have h1 :
      ((List.finRange k).map fun i ↦
          ((List.range ((ω.1 i).length + 1)).map fun t ↦
            (([] : List Sigma), routePrefix (ω.1 i) t, t)).length).sum ≤
        k * (protocolMaxThinkingTime ω + 1) := by
    calc
      _ ≤ ((List.finRange k).map fun _ ↦ protocolMaxThinkingTime ω + 1).sum := by
            refine List.sum_le_sum fun i _ ↦ ?_
            simp only [List.length_map, List.length_range]
            exact Nat.add_le_add_right (length_fst_le_protocolMaxThinkingTime ω i) 1
      _ = k * (protocolMaxThinkingTime ω + 1) := by simp
  have h2 :
      ((List.finRange k).map fun i ↦
          ((List.range ((ω.2 i).length + 1)).map fun t ↦
            (p, routePrefix (ω.2 i) t, t)).length).sum ≤
        k * (protocolMaxThinkingTime ω + 1) := by
    calc
      _ ≤ ((List.finRange k).map fun _ ↦ protocolMaxThinkingTime ω + 1).sum := by
            refine List.sum_le_sum fun i _ ↦ ?_
            simp only [List.length_map, List.length_range]
            exact Nat.add_le_add_right (length_snd_le_protocolMaxThinkingTime ω i) 1
      _ = k * (protocolMaxThinkingTime ω + 1) := by simp
  exact (Nat.add_le_add h1 h2).trans_eq (by ring)

/-- Every unprompted rollout prefix `(ω.1 i).take s` (`s ≤ |ω.1 i|`) belongs to
`protocolSampleContexts p ω`. -/
theorem mem_protocolSampleContexts_fst {Sigma : Type*} (p : List Sigma) {k : ℕ}
    (ω : (Fin k → List Sigma) × (Fin k → List Sigma)) (i : Fin k) {s : ℕ}
    (hs : s ≤ (ω.1 i).length) :
    (ω.1 i).take s ∈ protocolSampleContexts p ω := by
  rw [protocolSampleContexts_def]
  exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
    List.mem_map.mpr ⟨s, List.mem_range.mpr (Nat.lt_succ_of_le hs), rfl⟩⟩)

/-- Every prompted rollout prefix `p ++ (ω.2 i).take s` (`s ≤ |ω.2 i|`) belongs to
`protocolSampleContexts p ω`. -/
theorem mem_protocolSampleContexts_snd {Sigma : Type*} (p : List Sigma) {k : ℕ}
    (ω : (Fin k → List Sigma) × (Fin k → List Sigma)) (i : Fin k) {s : ℕ}
    (hs : s ≤ (ω.2 i).length) :
    p ++ (ω.2 i).take s ∈ protocolSampleContexts p ω := by
  rw [protocolSampleContexts_def]
  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
    List.mem_map.mpr ⟨s, List.mem_range.mpr (Nat.lt_succ_of_le hs), rfl⟩⟩)

/-- Every unprompted truncation query `([], routePrefix (ω.1 i) t, t)` (`t ≤ |ω.1 i|`) belongs to
`protocolTruncationQueries p ω`. -/
theorem mem_protocolTruncationQueries_fst {Sigma : Type*} (p : List Sigma) {k : ℕ}
    (ω : (Fin k → List Sigma) × (Fin k → List Sigma)) (i : Fin k) {t : ℕ}
    (ht : t ≤ (ω.1 i).length) :
    ([], routePrefix (ω.1 i) t, t) ∈ protocolTruncationQueries p ω := by
  rw [protocolTruncationQueries_def]
  exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
    List.mem_map.mpr ⟨t, List.mem_range.mpr (Nat.lt_succ_of_le ht), rfl⟩⟩)

/-- Every prompted truncation query `(p, routePrefix (ω.2 i) t, t)` (`t ≤ |ω.2 i|`) belongs to
`protocolTruncationQueries p ω`. -/
theorem mem_protocolTruncationQueries_snd {Sigma : Type*} (p : List Sigma) {k : ℕ}
    (ω : (Fin k → List Sigma) × (Fin k → List Sigma)) (i : Fin k) {t : ℕ}
    (ht : t ≤ (ω.2 i).length) :
    (p, routePrefix (ω.2 i) t, t) ∈ protocolTruncationQueries p ω := by
  rw [protocolTruncationQueries_def]
  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
    List.mem_map.mpr ⟨t, List.mem_range.mpr (Nat.lt_succ_of_le ht), rfl⟩⟩)

/-- Explicit polynomial bounding the total running time of the estimation protocol in the combined
size parameter `N = k + T + |p| + |z|` given polynomials `pSample`, `pArtifact`, `pCost` bounding
next-token sampling, artifact probability evaluation, and `κ` evaluation/comparison. -/
noncomputable def protocolTimePoly (pSample pArtifact pCost : Polynomial ℕ) : Polynomial ℕ :=
  2 * Polynomial.X * (Polynomial.X + 1) *
    (pSample + pArtifact.comp (Polynomial.X + 2) + pCost) +
    2 * Polynomial.X ^ 2

theorem protocolTimePoly_def (pSample pArtifact pCost : Polynomial ℕ) :
    protocolTimePoly pSample pArtifact pCost =
      2 * Polynomial.X * (Polynomial.X + 1) *
        (pSample + pArtifact.comp (Polynomial.X + 2) + pCost) +
        2 * Polynomial.X ^ 2 := by
  rfl

namespace ThinkingLLM

variable {Sigma : Type*} [Fintype Sigma] (M : ThinkingLLM Sigma)

/-- Exact query-sufficiency of `protocolTruncationQueries`: any truncation evaluator `evalTerm`
that agrees with `\widetilde{K}_M(z | y H_t EOT) + log₂ κ_{y,z}(t)` on the finite list
`protocolTruncationQueries p ω` computes `M.protocolPromptValEst κ δ hk hδ1 p z ω` identically. -/
theorem evalProtocolPromptValFromTruncations_exact (κ : TokenTimeFun Sigma) (δ : ℝ) {k : ℕ}
    (hk : 0 < k) (hδ1 : δ ≤ 1) (p z : List Sigma)
    (ω : (Fin k → List Sigma) × (Fin k → List Sigma))
    {evalTerm : List Sigma → List Sigma → ℕ → ℝ≥0∞}
    (horacle : ∀ q ∈ protocolTruncationQueries p ω,
      evalTerm q.1 q.2.1 q.2.2 =
        M.model.aprioriK (M.outputContext q.1 q.2.1) z + κ.logCostENNReal q.1 z q.2.2) :
    (empiricalLowerQuantile δ hk hδ1
        (fun i ↦ (Finset.Iic (ω.1 i).length).inf
          (fun t ↦ evalTerm [] (routePrefix (ω.1 i) t) t))).toReal -
      (empiricalLowerQuantile δ hk hδ1
        (fun i ↦ (Finset.Iic (ω.2 i).length).inf
          (fun t ↦ evalTerm p (routePrefix (ω.2 i) t) t))).toReal =
      M.protocolPromptValEst κ δ hk hδ1 p z ω := by
  rw [M.protocolPromptValEst_def, M.empiricalPKtt_eq_truncation_inf,
    M.empiricalPKtt_eq_truncation_inf]
  congr 2
  · congr 1
    funext i
    refine Finset.inf_congr rfl fun t ht ↦ ?_
    rw [horacle _ (mem_protocolTruncationQueries_fst p ω i (Finset.mem_Iic.mp ht)),
      M.aprioriKtTerm_def]
  · congr 1
    funext i
    refine Finset.inf_congr rfl fun t ht ↦ ?_
    rw [horacle _ (mem_protocolTruncationQueries_snd p ω i (Finset.mem_Iic.mp ht)),
      M.aprioriKtTerm_def]

/-- Every truncation evaluation `(y, H_t, t) ∈ protocolTruncationQueries p ω` processes at most
`|p| + T + 1 + (|z| + 1)` tokens (`|p| + T + 1 + |z EOS|`, `prompt_value_final.tex`,
lines 1250–1251) and satisfies `|y| + |z| + t ≤ |p| + |z| + T`. -/
theorem mem_protocolTruncationQueries_token_bounds {p : List Sigma} (z : List Sigma) {k : ℕ}
    {ω : (Fin k → List Sigma) × (Fin k → List Sigma)} {q : List Sigma × List Sigma × ℕ}
    (hq : q ∈ protocolTruncationQueries p ω) :
    (M.outputContext q.1 q.2.1).length + (z.length + 1) ≤
        p.length + protocolMaxThinkingTime ω + 1 + (z.length + 1) ∧
      q.1.length + z.length + q.2.2 ≤ p.length + z.length + protocolMaxThinkingTime ω := by
  rw [protocolTruncationQueries_def, List.mem_append] at hq
  rcases hq with hq1 | hq2
  · rcases List.mem_flatMap.mp hq1 with ⟨i, -, ht⟩
    rcases List.mem_map.mp ht with ⟨t, ht_mem, rfl⟩
    have ht_lt : t < (ω.1 i).length + 1 := List.mem_range.mp ht_mem
    have hT := length_fst_le_protocolMaxThinkingTime ω i
    rw [M.outputContext_def]
    simp only [List.nil_append, List.length_append, List.length_singleton, length_routePrefix,
      List.length_nil, zero_add]
    omega
  · rcases List.mem_flatMap.mp hq2 with ⟨i, -, ht⟩
    rcases List.mem_map.mp ht with ⟨t, ht_mem, rfl⟩
    have ht_lt : t < (ω.2 i).length + 1 := List.mem_range.mp ht_mem
    have hT := length_snd_le_protocolMaxThinkingTime ω i
    rw [M.outputContext_def]
    simp only [List.length_append, List.length_singleton, length_routePrefix]
    omega

/-- Total step cost of running the estimation protocol on `(p, z)` with realized rollouts `ω`:
summing next-token sampling steps across `protocolSampleContexts p ω`, artifact-probability and
`κ`-evaluation/comparison steps across `protocolTruncationQueries p ω`, and `2 k²` comparisons for
the two empirical quantile selections of size `k`. -/
def protocolStepCost (tSample tArtifact tCost : ℕ → ℕ) (p z : List Sigma) {k : ℕ}
    (ω : (Fin k → List Sigma) × (Fin k → List Sigma)) : ℕ :=
  ((protocolSampleContexts p ω).map fun c ↦ tSample c.length).sum +
    ((protocolTruncationQueries p ω).map fun q ↦
      tArtifact ((M.outputContext q.1 q.2.1).length + (z.length + 1)) +
        tCost (q.1.length + z.length + q.2.2)).sum +
    2 * k ^ 2

theorem protocolStepCost_def (tSample tArtifact tCost : ℕ → ℕ) (p z : List Sigma) {k : ℕ}
    (ω : (Fin k → List Sigma) × (Fin k → List Sigma)) :
    M.protocolStepCost tSample tArtifact tCost p z ω =
      ((protocolSampleContexts p ω).map fun c ↦ tSample c.length).sum +
        ((protocolTruncationQueries p ω).map fun q ↦
          tArtifact ((M.outputContext q.1 q.2.1).length + (z.length + 1)) +
            tCost (q.1.length + z.length + q.2.2)).sum +
        2 * k ^ 2 := by
  rfl

/-- Polynomial running-time guarantee of `\label{thm:estimate}` (lines 1192–1197 and 1247–1254):
if next-token sampling, artifact probability evaluation, and evaluation/comparison of `κ_{y,z}(t)`
are bounded by polynomials `pSample`, `pArtifact`, `pCost` in their input lengths, then for every
`p`, `z`, `k`, and realized protocol execution `ω` with maximum thinking length
`T = protocolMaxThinkingTime ω`, `protocolStepCost` is bounded by
`(protocolTimePoly pSample pArtifact pCost).eval (k + T + |p| + |z|)`. -/
theorem thm_estimate_polytime_bound {tSample tArtifact tCost : ℕ → ℕ}
    {pSample pArtifact pCost : Polynomial ℕ}
    (hSample : ∀ n, tSample n ≤ pSample.eval n)
    (hArtifact : ∀ n, tArtifact n ≤ pArtifact.eval n)
    (hCost : ∀ n, tCost n ≤ pCost.eval n)
    (p z : List Sigma) {k : ℕ} (ω : (Fin k → List Sigma) × (Fin k → List Sigma)) :
    M.protocolStepCost tSample tArtifact tCost p z ω ≤
      (protocolTimePoly pSample pArtifact pCost).eval
        (k + protocolMaxThinkingTime ω + p.length + z.length) := by
  let T := protocolMaxThinkingTime ω
  let N := k + T + p.length + z.length
  have hk_le : k ≤ N := by omega
  have hT_le : T ≤ N := by omega
  have hlen_samp := length_protocolSampleContexts_le p ω
  have hlen_trunc := length_protocolTruncationQueries_le p ω
  have hsamp_sum :
      ((protocolSampleContexts p ω).map fun c ↦ tSample c.length).sum ≤
        2 * N * (N + 1) * pSample.eval N := by
    have hitem : ∀ c ∈ protocolSampleContexts p ω, tSample c.length ≤ pSample.eval N := by
      intro c hc
      have hc_le : c.length ≤ N := by
        have := length_mem_protocolSampleContexts_le hc
        omega
      exact (hSample c.length).trans (Polynomial.monotone_eval_nat pSample hc_le)
    calc
      ((protocolSampleContexts p ω).map fun c ↦ tSample c.length).sum
          ≤ ((protocolSampleContexts p ω).map fun _ ↦ pSample.eval N).sum :=
            List.sum_le_sum fun c hc ↦ hitem c hc
      _ = (protocolSampleContexts p ω).length * pSample.eval N := by simp
      _ ≤ (2 * k * (T + 1)) * pSample.eval N := Nat.mul_le_mul_right _ hlen_samp
      _ ≤ (2 * N * (N + 1)) * pSample.eval N := by
            refine Nat.mul_le_mul_right _ (Nat.mul_le_mul ?_ ?_) <;> omega
  have htrunc_sum :
      ((protocolTruncationQueries p ω).map fun q ↦
          tArtifact ((M.outputContext q.1 q.2.1).length + (z.length + 1)) +
            tCost (q.1.length + z.length + q.2.2)).sum ≤
        2 * N * (N + 1) * (pArtifact.eval (N + 2) + pCost.eval N) := by
    have hitem :
        ∀ q ∈ protocolTruncationQueries p ω,
          tArtifact ((M.outputContext q.1 q.2.1).length + (z.length + 1)) +
              tCost (q.1.length + z.length + q.2.2) ≤
            pArtifact.eval (N + 2) + pCost.eval N := by
      intro q hq
      obtain ⟨hb1, hb2⟩ := M.mem_protocolTruncationQueries_token_bounds z hq
      have ha_le : (M.outputContext q.1 q.2.1).length + (z.length + 1) ≤ N + 2 := by omega
      have hc_le : q.1.length + z.length + q.2.2 ≤ N := by omega
      exact Nat.add_le_add
        ((hArtifact _).trans (Polynomial.monotone_eval_nat pArtifact ha_le))
        ((hCost _).trans (Polynomial.monotone_eval_nat pCost hc_le))
    calc
      ((protocolTruncationQueries p ω).map fun q ↦
          tArtifact ((M.outputContext q.1 q.2.1).length + (z.length + 1)) +
            tCost (q.1.length + z.length + q.2.2)).sum
          ≤ ((protocolTruncationQueries p ω).map fun _ ↦
              pArtifact.eval (N + 2) + pCost.eval N).sum :=
            List.sum_le_sum fun q hq ↦ hitem q hq
      _ = (protocolTruncationQueries p ω).length *
            (pArtifact.eval (N + 2) + pCost.eval N) := by simp
      _ ≤ (2 * k * (T + 1)) * (pArtifact.eval (N + 2) + pCost.eval N) :=
            Nat.mul_le_mul_right _ hlen_trunc
      _ ≤ (2 * N * (N + 1)) * (pArtifact.eval (N + 2) + pCost.eval N) := by
            refine Nat.mul_le_mul_right _ (Nat.mul_le_mul ?_ ?_) <;> omega
  have hsel_le : 2 * k ^ 2 ≤ 2 * N ^ 2 :=
    Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hk_le 2)
  rw [protocolStepCost_def, protocolTimePoly_def]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one]
  change ((protocolSampleContexts p ω).map fun c ↦ tSample c.length).sum +
      ((protocolTruncationQueries p ω).map fun q ↦
        tArtifact ((M.outputContext q.1 q.2.1).length + (z.length + 1)) +
          tCost (q.1.length + z.length + q.2.2)).sum + 2 * k ^ 2 ≤
    2 * N * (N + 1) * (pSample.eval N + pArtifact.eval (N + 2) + pCost.eval N) + 2 * N ^ 2
  calc
    _ ≤ 2 * N * (N + 1) * pSample.eval N +
          2 * N * (N + 1) * (pArtifact.eval (N + 2) + pCost.eval N) + 2 * N ^ 2 :=
        Nat.add_le_add (Nat.add_le_add hsamp_sum htrunc_sum) hsel_le
    _ = 2 * N * (N + 1) * (pSample.eval N + pArtifact.eval (N + 2) + pCost.eval N) +
          2 * N ^ 2 := by ring

end ThinkingLLM

/-! ### Transformer implementation with append-only KV cache (lines 1256–1267) -/

/-- Set of all non-empty token prefixes `w.take 1, …, w.take |w|` of a sequence `w : List Sigma`,
representing the cached transformer positions produced when processing `w`. -/
def nonemptyPrefixes {Sigma : Type*} [DecidableEq Sigma] (w : List Sigma) :
    Finset (List Sigma) :=
  (Finset.Icc 1 w.length).image fun m ↦ w.take m

theorem nonemptyPrefixes_def {Sigma : Type*} [DecidableEq Sigma] (w : List Sigma) :
    nonemptyPrefixes w = (Finset.Icc 1 w.length).image fun m ↦ w.take m := by
  rfl

/-- Processing a sequence `w` produces at most `|w|` non-empty cached prefixes. -/
theorem card_nonemptyPrefixes_le {Sigma : Type*} [DecidableEq Sigma] (w : List Sigma) :
    (nonemptyPrefixes w).card ≤ w.length := by
  rw [nonemptyPrefixes_def]
  exact Finset.card_image_le.trans (by simp)

/-- Append-only KV-cache prefix reuse (`prompt_value_final.tex`, lines 1257–1259): every non-empty
prefix of an earlier thinking truncation `y ++ routePrefix H t` is already an initial segment in the
cache `nonemptyPrefixes (y ++ H)` of the complete thinking route `y ++ H`. -/
theorem nonemptyPrefixes_routePrefix_subset {Sigma : Type*} [DecidableEq Sigma]
    (y H : List Sigma) (t : ℕ) :
    nonemptyPrefixes (y ++ routePrefix H t) ⊆ nonemptyPrefixes (y ++ H) := by
  intro u hu
  rw [nonemptyPrefixes_def, Finset.mem_image] at hu ⊢
  rcases hu with ⟨m, hm, rfl⟩
  rw [Finset.mem_Icc] at hm
  have hm_sub_le : m - y.length ≤ t := by
    have : (y ++ routePrefix H t).length = y.length + min t H.length := by simp
    omega
  have hm_le_yH : m ≤ (y ++ H).length := by
    have : (y ++ routePrefix H t).length = y.length + min t H.length := by simp
    rw [List.length_append]
    omega
  refine ⟨m, Finset.mem_Icc.mpr ⟨hm.1, hm_le_yH⟩, ?_⟩
  rw [routePrefix_def, List.take_append, List.take_append, List.take_take,
    Nat.min_eq_left hm_sub_le]

/-- Distinct non-empty token-prefix states evaluated when running one thinking route `H` in context
`y` together with all `|H| + 1` truncation output-stage evaluations `y ++ H_{\le t} ++ [eot] ++ z`
(`0 ≤ t ≤ |H|`) in a transformer with an append-only KV cache. -/
def routeKVCachePrefixes {Sigma : Type*} [DecidableEq Sigma] (eot : Sigma)
    (y z H : List Sigma) : Finset (List Sigma) :=
  nonemptyPrefixes (y ++ H) ∪
    (Finset.Iic H.length).biUnion fun t ↦
      nonemptyPrefixes (y ++ routePrefix H t ++ [eot] ++ z)

theorem routeKVCachePrefixes_def {Sigma : Type*} [DecidableEq Sigma] (eot : Sigma)
    (y z H : List Sigma) :
    routeKVCachePrefixes eot y z H =
      nonemptyPrefixes (y ++ H) ∪
        (Finset.Iic H.length).biUnion fun t ↦
          nonemptyPrefixes (y ++ routePrefix H t ++ [eot] ++ z) := by
  rfl

/-- Every non-empty context `y ++ H.take s` (`s ≤ |H|`) queried while sampling the thinking route
`H` (suppressing only the fixed empty background context `[]`) belongs to
`routeKVCachePrefixes eot y z H`. -/
theorem thinkingPrefix_mem_routeKVCachePrefixes {Sigma : Type*} [DecidableEq Sigma] (eot : Sigma)
    (y z H : List Sigma) {s : ℕ} (hs : s ≤ H.length) (hne : y ++ H.take s ≠ []) :
    y ++ H.take s ∈ routeKVCachePrefixes eot y z H := by
  rw [routeKVCachePrefixes_def]
  refine Finset.mem_union_left _ ?_
  rw [nonemptyPrefixes_def, Finset.mem_image]
  have hpos : 0 < (y ++ H.take s).length := List.length_pos_of_ne_nil hne
  have hlen_eq : (y ++ H.take s).length = y.length + s := by
    rw [List.length_append, List.length_take, Nat.min_eq_left hs]
  refine ⟨y.length + s, Finset.mem_Icc.mpr ⟨by omega, by rw [List.length_append]; omega⟩, ?_⟩
  rw [List.take_append, List.take_of_length_le (Nat.le_add_right y.length s),
    Nat.add_sub_cancel_left]

/-- Reuse of the cached thinking prefix reduces the distinct model-token evaluations for a single
route `H` in context `y` to at most `|y| + |H| + (|H| + 1)(1 + |z|)`. -/
theorem card_routeKVCachePrefixes_le {Sigma : Type*} [DecidableEq Sigma] (eot : Sigma)
    (y z H : List Sigma) :
    (routeKVCachePrefixes eot y z H).card ≤
      y.length + H.length + (H.length + 1) * (1 + z.length) := by
  let extSet : ℕ → Finset (List Sigma) := fun t ↦
    (Finset.Iic z.length).image fun j ↦ y ++ routePrefix H t ++ [eot] ++ z.take j
  have hsub :
      routeKVCachePrefixes eot y z H ⊆
        nonemptyPrefixes (y ++ H) ∪ (Finset.Iic H.length).biUnion extSet := by
    intro u hu
    rw [routeKVCachePrefixes_def, Finset.mem_union] at hu
    rcases hu with hu1 | hu2
    · exact Finset.mem_union_left _ hu1
    · rw [Finset.mem_biUnion] at hu2
      rcases hu2 with ⟨t, ht, hum⟩
      rw [nonemptyPrefixes_def, Finset.mem_image] at hum
      rcases hum with ⟨m, hm, rfl⟩
      rw [Finset.mem_Icc] at hm
      let base := y ++ routePrefix H t
      by_cases hm_base : m ≤ base.length
      · refine Finset.mem_union_left _ (nonemptyPrefixes_routePrefix_subset y H t ?_)
        rw [nonemptyPrefixes_def, Finset.mem_image]
        refine ⟨m, Finset.mem_Icc.mpr ⟨hm.1, hm_base⟩, ?_⟩
        have hassoc : y ++ routePrefix H t ++ [eot] ++ z = base ++ ([eot] ++ z) := by
          simp [base, List.append_assoc]
        rw [hassoc, List.take_append_of_le_length hm_base]
      · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨t, ht, ?_⟩)
        let j := m - (base.length + 1)
        have htot : (y ++ routePrefix H t ++ [eot] ++ z).length = base.length + 1 + z.length := by
          simp only [base, List.length_append, List.length_singleton]
        have hj_le : j ≤ z.length := by omega
        have hm_eq : m = (base ++ [eot]).length + j := by
          have : (base ++ [eot]).length = base.length + 1 := by simp
          omega
        rw [Finset.mem_image]
        refine ⟨j, Finset.mem_Iic.mpr hj_le, ?_⟩
        have hassoc : y ++ routePrefix H t ++ [eot] ++ z = (base ++ [eot]) ++ z := by
          simp [base]
        rw [hassoc, hm_eq, List.take_append,
          List.take_of_length_le (Nat.le_add_right (base ++ [eot]).length j),
          Nat.add_sub_cancel_left]
  have hcard_base : (nonemptyPrefixes (y ++ H)).card ≤ y.length + H.length :=
    (card_nonemptyPrefixes_le (y ++ H)).trans_eq List.length_append
  have hcard_ext :
      ((Finset.Iic H.length).biUnion extSet).card ≤ (H.length + 1) * (1 + z.length) := by
    calc
      ((Finset.Iic H.length).biUnion extSet).card
          ≤ ∑ t ∈ Finset.Iic H.length, (extSet t).card := Finset.card_biUnion_le
      _ ≤ ∑ _t ∈ Finset.Iic H.length, (1 + z.length) := by
            refine Finset.sum_le_sum fun t _ ↦ ?_
            refine Finset.card_image_le.trans ?_
            rw [Nat.card_Iic]
            omega
      _ = (H.length + 1) * (1 + z.length) := by simp [Nat.card_Iic]
  exact (Finset.card_le_card hsub).trans
    (Finset.card_union_le _ _ |>.trans (Nat.add_le_add hcard_base hcard_ext))

namespace ThinkingLLM

variable {Sigma : Type*} [Fintype Sigma] [DecidableEq Sigma] (M : ThinkingLLM Sigma)

/-- Every context `M.outputContext y (routePrefix H t) ++ z.take j` (`t ≤ |H|`, `j ≤ |z|`) queried
when evaluating `M.outputStageProb y (routePrefix H t) z` belongs to
`routeKVCachePrefixes M.eot y z H`. -/
theorem outputStageQuery_mem_routeKVCachePrefixes (y z H : List Sigma) {t j : ℕ}
    (ht : t ≤ H.length) (hj : j ≤ z.length) :
    M.outputContext y (routePrefix H t) ++ z.take j ∈ routeKVCachePrefixes M.eot y z H := by
  rw [routeKVCachePrefixes_def]
  refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨t, Finset.mem_Iic.mpr ht, ?_⟩)
  rw [nonemptyPrefixes_def, Finset.mem_image]
  let pfx := y ++ routePrefix H t ++ [M.eot]
  let m := pfx.length + j
  have hm1 : 1 ≤ m := by
    have : 1 ≤ pfx.length := by simp [pfx]; omega
    omega
  have hm2 : m ≤ (pfx ++ z).length := by
    rw [List.length_append]
    omega
  refine ⟨m, Finset.mem_Icc.mpr ⟨hm1, hm2⟩, ?_⟩
  rw [M.outputContext_def]
  change (pfx ++ z).take (pfx.length + j) = pfx ++ z.take j
  rw [List.take_append, List.take_of_length_le (Nat.le_add_right pfx.length j),
    Nat.add_sub_cancel_left]

/-- Total number of KV-cached model-token evaluations across all `k` unprompted routes and `k`
prompted routes of a protocol execution `ω = (Hs_ε, Hs_p)`. -/
def protocolKVCacheTokenEvaluations (p z : List Sigma) {k : ℕ}
    (ω : (Fin k → List Sigma) × (Fin k → List Sigma)) : ℕ :=
  (∑ i : Fin k, (routeKVCachePrefixes M.eot [] z (ω.1 i)).card) +
    ∑ i : Fin k, (routeKVCachePrefixes M.eot p z (ω.2 i)).card

theorem protocolKVCacheTokenEvaluations_def (p z : List Sigma) {k : ℕ}
    (ω : (Fin k → List Sigma) × (Fin k → List Sigma)) :
    M.protocolKVCacheTokenEvaluations p z ω =
      (∑ i : Fin k, (routeKVCachePrefixes M.eot [] z (ω.1 i)).card) +
        ∑ i : Fin k, (routeKVCachePrefixes M.eot p z (ω.2 i)).card := by
  rfl

/-- Transformer append-only KV-cache complexity bound (`prompt_value_final.tex`, Remark,
lines 1256–1267): suppressing the fixed empty background context, the total number of model-token
evaluations across `k` unprompted and `k` prompted rollouts of maximum thinking length
`T = protocolMaxThinkingTime ω` is at most `k |p| + 2 k T + 2 k (T + 1)(1 + |z|) ≤
4 (k |p| + k (T + 1)(1 + |z|))`, i.e., `O(k |p| + k (T + 1)(1 + |z|))`. -/
theorem remark_kv_cache_token_evaluations (p z : List Sigma) {k : ℕ}
    (ω : (Fin k → List Sigma) × (Fin k → List Sigma)) :
    let T := protocolMaxThinkingTime ω
    M.protocolKVCacheTokenEvaluations p z ω ≤
        k * p.length + 2 * k * T + 2 * k * (T + 1) * (1 + z.length) ∧
      M.protocolKVCacheTokenEvaluations p z ω ≤
        4 * (k * p.length + k * (T + 1) * (1 + z.length)) := by
  let T := protocolMaxThinkingTime ω
  let B := k * (T + 1) * (1 + z.length)
  have h1 :
      (∑ i : Fin k, (routeKVCachePrefixes M.eot [] z (ω.1 i)).card) ≤ k * T + B := by
    calc
      (∑ i : Fin k, (routeKVCachePrefixes M.eot [] z (ω.1 i)).card)
          ≤ ∑ _i : Fin k, (T + (T + 1) * (1 + z.length)) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hroute := card_routeKVCachePrefixes_le M.eot [] z (ω.1 i)
            have hT := length_fst_le_protocolMaxThinkingTime ω i
            simp only [List.length_nil, zero_add] at hroute
            exact hroute.trans (Nat.add_le_add hT (Nat.mul_le_mul_right _ (by omega)))
      _ = k * (T + (T + 1) * (1 + z.length)) := by simp
      _ = k * T + B := by dsimp only [B]; ring
  have h2 :
      (∑ i : Fin k, (routeKVCachePrefixes M.eot p z (ω.2 i)).card) ≤
        k * p.length + k * T + B := by
    calc
      (∑ i : Fin k, (routeKVCachePrefixes M.eot p z (ω.2 i)).card)
          ≤ ∑ _i : Fin k, (p.length + T + (T + 1) * (1 + z.length)) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hroute := card_routeKVCachePrefixes_le M.eot p z (ω.2 i)
            have hT := length_snd_le_protocolMaxThinkingTime ω i
            exact hroute.trans (Nat.add_le_add (Nat.add_le_add_left hT _)
              (Nat.mul_le_mul_right _ (by omega)))
      _ = k * (p.length + T + (T + 1) * (1 + z.length)) := by simp
      _ = k * p.length + k * T + B := by dsimp only [B]; ring
  have hfine :
      M.protocolKVCacheTokenEvaluations p z ω ≤
        k * p.length + 2 * k * T + 2 * k * (T + 1) * (1 + z.length) := by
    rw [protocolKVCacheTokenEvaluations_def]
    calc
      _ ≤ (k * T + B) + (k * p.length + k * T + B) := Nat.add_le_add h1 h2
      _ = k * p.length + 2 * k * T + 2 * k * (T + 1) * (1 + z.length) := by
            dsimp only [B]; ring
  have hT_le : k * T ≤ B := by
    calc
      k * T ≤ k * (T + 1) * 1 := by
        rw [mul_one]
        exact Nat.mul_le_mul_left k (Nat.le_succ T)
      _ ≤ B := Nat.mul_le_mul_left _ (Nat.le_add_right 1 z.length)
  have hcoarse :
      k * p.length + 2 * k * T + 2 * k * (T + 1) * (1 + z.length) ≤
        4 * (k * p.length + B) := by
    have h2T : 2 * k * T = 2 * (k * T) := by ring
    have h2B : 2 * k * (T + 1) * (1 + z.length) = 2 * B := by dsimp only [B]; ring
    rw [h2T, h2B]
    omega
  exact ⟨hfine, hfine.trans hcoarse⟩

end ThinkingLLM

end Papers.arxiv_2608_16438
