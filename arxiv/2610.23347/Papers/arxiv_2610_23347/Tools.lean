module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carles Rovira, "Uniform transport processes
   and the Brownian sheet: the one-parameter rate of convergence is preserved", arXiv:2610.23347,
   https://arxiv.org/abs/2610.23347. Original paper copyright (c) 2026 Carles Rovira, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_23347.Defs
public import PaperLib.Probability.BrownianMotion.ReflectionHitting.IncrementTail
public import Mathlib.Probability.Moments.SubGaussian

import PaperLib.Probability.BrownianMotion.ReflectionHitting.ReflectionLaw
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Topology.Order.Compact
import TauCeti.Probability.Distributions.FoldedNormal.Moments
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Section 5: Probabilistic Tools (Hoeffding Inequality and Truncation Lemma)

Formalization of Lemmas 5.2 and 5.3 of Section 5 (`\label{sec:tools}`, lines 486–516) of Carles
Rovira, *"Uniform transport processes and the Brownian sheet: the one-parameter rate of convergence
is preserved"* (`arXiv:2610.23347`) — Lemma 5.1 (`\label{lem:borell}`) is in `BorellTIS.lean`:

1. **Lemma 5.2 (`\label{lem:hoeffding}`, Hoeffding inequality)**: for independent, centered random
   variables `X_1, ..., X_l` with `|X_k| ≤ c` almost surely, and `x > 0`,
   `P(|∑_{k=1}^l X_k| > x) ≤ 2 exp(-x^2 / (2 l c^2))`.
2. **Lemma 5.3 (`\label{lem:truncation}`, process truncation lemma)**: for a centered process
   `D = (D(t))_{t ∈ [0, 1]}` with `sup_t |D(t)| ≤ Y` (`𝔼[Y^2] < ∞`), `F = {sup_t |D(t)| ≤ a}`,
   `m(t) = 𝔼[D(t) 1_F]`, and `D'(t) = D(t) 1_F - m(t)`, we have `𝔼[D'(t)] = 0`,
   `|m(t)| ≤ (𝔼[Y^2])^{1/2} P(F^c)^{1/2}`, and `|D'(t)| ≤ a + |m(t)|` everywhere, together with
   countable-rational measurability of `unitIntervalSupAbs` for `iIndepFun` / `IdentDistrib`
   transport and the `L^2` maximal bound
   `𝔼[(n + sup_{t ∈ [0,1]} |\wt W_k(t)|)^2] ≤ 2 n^2 + 8 ≤ 10 n^2` used in Section 4.3 (line 353).
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2610_23347

/-! ### 1. Lemma 5.3: Process truncation lemma (`\label{lem:truncation}`) and `L^2` maximal bound -/

/-- Sample-path supremum `sup_{t ∈ [0, 1]} |D(t)|` on `[0, 1]`. -/
def unitIntervalSupAbs {Ω : Type*} (D : ℝ≥0 → Ω → ℝ) (ω : Ω) : ℝ :=
  sSup ((fun t ↦ |D t ω|) '' Set.Icc (0 : ℝ≥0) 1)

/-- Definitional expansion of `unitIntervalSupAbs`. -/
theorem unitIntervalSupAbs_def {Ω : Type*} (D : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    unitIntervalSupAbs D ω = sSup ((fun t ↦ |D t ω|) '' Set.Icc (0 : ℝ≥0) 1) := by rfl

/-- Pointwise evaluation of `unitIntervalSupAbs`. -/
@[simp]
theorem unitIntervalSupAbs_apply {Ω : Type*} (D : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    unitIntervalSupAbs D ω = sSup ((fun t ↦ |D t ω|) '' Set.Icc (0 : ℝ≥0) 1) := by rfl

/-- `unitIntervalSupAbs D ω` agrees with `processRunningMax (fun t ω' ↦ |D t ω'|) 1 ω`. -/
theorem unitIntervalSupAbs_eq_processRunningMax {Ω : Type*} (D : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    unitIntervalSupAbs D ω = processRunningMax (fun t ω' ↦ |D t ω'|) 1 ω := by rfl

/-- For a pathwise continuous process `D` and `t ∈ [0, 1]`, `|D t ω| ≤ unitIntervalSupAbs D ω`. -/
theorem le_unitIntervalSupAbs_of_mem_Icc {Ω : Type*} {D : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (D · ω)) {t : ℝ≥0} (ht : t ∈ Set.Icc (0 : ℝ≥0) 1) :
    |D t ω| ≤ unitIntervalSupAbs D ω := by
  rw [unitIntervalSupAbs_eq_processRunningMax]
  exact le_processRunningMax_of_mem_Icc (X := fun u ω' ↦ |D u ω'|) hcont.abs ht

/-- For a pathwise continuous process `D`, `unitIntervalSupAbs D ω` is nonnegative. -/
theorem unitIntervalSupAbs_nonneg {Ω : Type*} {D : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (D · ω)) :
    0 ≤ unitIntervalSupAbs D ω :=
  (abs_nonneg (D 0 ω)).trans (le_unitIntervalSupAbs_of_mem_Icc hcont ⟨le_rfl, zero_le_one⟩)

/-- For a pathwise continuous process `D` and `a : ℝ`, `unitIntervalSupAbs D ω ≤ a` iff
`∀ t ∈ [0, 1], |D t ω| ≤ a`. -/
theorem unitIntervalSupAbs_le_iff {Ω : Type*} {D : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (D · ω)) (a : ℝ) :
    unitIntervalSupAbs D ω ≤ a ↔ ∀ t ∈ Set.Icc (0 : ℝ≥0) 1, |D t ω| ≤ a := by
  rw [unitIntervalSupAbs_eq_processRunningMax]
  exact processRunningMax_le_iff (X := fun u ω' ↦ |D u ω'|) hcont.abs 1 a

/-- When `D 0 ω = 0`, `unitIntervalSupAbs D ω` agrees with `incrementRunningMaxAbs D 0 1 ω`. -/
theorem unitIntervalSupAbs_eq_incrementRunningMaxAbs {Ω : Type*} {D : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (h0 : D 0 ω = 0) :
    unitIntervalSupAbs D ω = incrementRunningMaxAbs D 0 1 ω := by
  simp [incrementRunningMaxAbs_def, h0]

/-- Measurability of `unitIntervalSupAbs D` for a coordinatewise measurable, pathwise continuous
process `D`. -/
theorem measurable_unitIntervalSupAbs {Ω : Type*} [MeasurableSpace Ω]
    {D : ℝ≥0 → Ω → ℝ} (hmeas : ∀ t, Measurable (D t)) (hcont : ∀ ω, Continuous (D · ω)) :
    Measurable (unitIntervalSupAbs D) :=
  measurable_processRunningMax (fun t ↦ continuous_abs.measurable.comp (hmeas t))
    (fun ω ↦ (hcont ω).abs) 1

/-- Truncation event `F = {sup_{t ∈ [0, 1]} |D(t)| ≤ a}` in Lemma 5.3 (`\label{lem:truncation}`,
line 492). -/
def truncationEvent {Ω : Type*} (D : ℝ≥0 → Ω → ℝ) (a : ℝ) : Set Ω :=
  {ω | unitIntervalSupAbs D ω ≤ a}

/-- Definitional expansion of `truncationEvent`. -/
theorem truncationEvent_def {Ω : Type*} (D : ℝ≥0 → Ω → ℝ) (a : ℝ) :
    truncationEvent D a = {ω | unitIntervalSupAbs D ω ≤ a} := by rfl

/-- Membership in `truncationEvent D a`. -/
@[simp]
theorem mem_truncationEvent_iff {Ω : Type*} (D : ℝ≥0 → Ω → ℝ) (a : ℝ) (ω : Ω) :
    ω ∈ truncationEvent D a ↔ unitIntervalSupAbs D ω ≤ a := Iff.rfl

/-- Measurability of `truncationEvent D a`. -/
theorem measurableSet_truncationEvent {Ω : Type*} [MeasurableSpace Ω]
    {D : ℝ≥0 → Ω → ℝ} (hmeas : ∀ t, Measurable (D t)) (hcont : ∀ ω, Continuous (D · ω)) (a : ℝ) :
    MeasurableSet (truncationEvent D a) :=
  measurableSet_le (measurable_unitIntervalSupAbs hmeas hcont) measurable_const

/-- Truncated mean `m(t) = 𝔼[D(t) 1_F]` in Lemma 5.3 (`\label{lem:truncation}`, line 492). -/
def truncatedMean {Ω : Type*} [MeasurableSpace Ω]
    (D : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (a : ℝ) (t : ℝ≥0) : ℝ :=
  ∫ ω, (truncationEvent D a).indicator (D t) ω ∂P

/-- Definitional expansion of `truncatedMean`. -/
theorem truncatedMean_def {Ω : Type*} [MeasurableSpace Ω]
    (D : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (a : ℝ) (t : ℝ≥0) :
    truncatedMean D P a t = ∫ ω, (truncationEvent D a).indicator (D t) ω ∂P := by rfl

/-- Truncated and re-centered process `D'(t) = D(t) 1_F - m(t)` in Lemma 5.3
(`\label{lem:truncation}`, line 492). -/
def truncatedCenteredProcess {Ω : Type*} [MeasurableSpace Ω]
    (D : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (a : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  (truncationEvent D a).indicator (D t) ω - truncatedMean D P a t

/-- Definitional expansion of `truncatedCenteredProcess`. -/
theorem truncatedCenteredProcess_def {Ω : Type*} [MeasurableSpace Ω]
    (D : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (a : ℝ) (t : ℝ≥0) (ω : Ω) :
    truncatedCenteredProcess D P a t ω =
      (truncationEvent D a).indicator (D t) ω - truncatedMean D P a t := by rfl

/-- Pointwise evaluation of `truncatedCenteredProcess`. -/
@[simp]
theorem truncatedCenteredProcess_apply {Ω : Type*} [MeasurableSpace Ω]
    (D : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (a : ℝ) (t : ℝ≥0) (ω : Ω) :
    truncatedCenteredProcess D P a t ω =
      (truncationEvent D a).indicator (D t) ω - truncatedMean D P a t := by rfl

section TruncationLemma

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Measurability of `truncatedCenteredProcess D P a t`. -/
theorem measurable_truncatedCenteredProcess {D : ℝ≥0 → Ω → ℝ}
    (hmeas : ∀ t, Measurable (D t)) (hcont : ∀ ω, Continuous (D · ω)) (a : ℝ) (t : ℝ≥0) :
    Measurable (truncatedCenteredProcess D P a t) :=
  ((hmeas t).indicator (measurableSet_truncationEvent hmeas hcont a)).sub measurable_const

/-- **Lemma 5.3, part 3 (`\label{lem:truncation}`, line 498)**: for `a ≥ 0` and `t ∈ [0, 1]`,
`|D'(t)| ≤ a + |m(t)|` everywhere. -/
theorem abs_truncatedCenteredProcess_le {D : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (D · ω)) {a : ℝ} (ha : 0 ≤ a) {t : ℝ≥0} (ht : t ∈ Set.Icc (0 : ℝ≥0) 1) :
    |truncatedCenteredProcess D P a t ω| ≤ a + |truncatedMean D P a t| := by
  rw [truncatedCenteredProcess_apply]
  have hind : |(truncationEvent D a).indicator (D t) ω| ≤ a := by
    by_cases hω : ω ∈ truncationEvent D a
    · rw [Set.indicator_of_mem hω]
      exact (le_unitIntervalSupAbs_of_mem_Icc hcont ht).trans hω
    · rw [Set.indicator_of_notMem hω, abs_zero]
      exact ha
  calc |(truncationEvent D a).indicator (D t) ω - truncatedMean D P a t|
      ≤ |(truncationEvent D a).indicator (D t) ω| + |truncatedMean D P a t| := abs_sub _ _
    _ ≤ a + |truncatedMean D P a t| := by linarith

variable [IsProbabilityMeasure P]

/-- **Lemma 5.3, part 1 (`\label{lem:truncation}`, line 494)**: `𝔼[D'(t)] = 0`. -/
theorem integral_truncatedCenteredProcess_eq_zero {D : ℝ≥0 → Ω → ℝ}
    (hmeas : ∀ t, Measurable (D t)) (hcont : ∀ ω, Continuous (D · ω))
    (hint : ∀ t, Integrable (D t) P) (a : ℝ) (t : ℝ≥0) :
    P[truncatedCenteredProcess D P a t] = 0 := by
  have hF := measurableSet_truncationEvent hmeas hcont a
  have hintF : Integrable ((truncationEvent D a).indicator (D t)) P := (hint t).indicator hF
  change ∫ ω, ((truncationEvent D a).indicator (D t) ω - truncatedMean D P a t) ∂P = 0
  rw [integral_sub hintF (integrable_const _), integral_const, probReal_univ, one_smul,
    truncatedMean_def, sub_self]

private lemma setIntegral_le_sqrt_integral_sq_mul_sqrt_measureReal
    {Y : Ω → ℝ} (hY_int : Integrable Y P) (hY2_int : Integrable (fun ω ↦ (Y ω) ^ 2) P)
    {S : Set Ω} (hS : MeasurableSet S) :
    ∫ ω in S, Y ω ∂P ≤ Real.sqrt (∫ ω, (Y ω) ^ 2 ∂P) * Real.sqrt (P.real S) := by
  set I := ∫ ω, S.indicator Y ω ∂P
  set p := P.real S
  rw [← integral_indicator hS]
  change I ≤ Real.sqrt (∫ ω, (Y ω) ^ 2 ∂P) * Real.sqrt p
  rcases eq_or_lt_of_le (measureReal_nonneg : 0 ≤ p) with hp0 | hp_pos
  · have hPS : P S = 0 :=
      (measureReal_eq_zero_iff (measure_ne_top P S)).mp hp0.symm
    have hI0 : I = 0 := by
      dsimp [I]
      rw [integral_indicator hS, Measure.restrict_eq_zero.mpr hPS, integral_zero_measure]
    rw [hI0]
    positivity
  · have hpt : ∀ ω, 0 ≤ p ^ 2 * (Y ω) ^ 2 - 2 * p * I * S.indicator Y ω +
        I ^ 2 * S.indicator 1 ω := by
      intro ω
      by_cases hω : ω ∈ S
      · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω, Pi.one_apply]
        have hsq : 0 ≤ (p * Y ω - I) ^ 2 := sq_nonneg _
        linarith
      · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω]
        have hsq : 0 ≤ p ^ 2 * (Y ω) ^ 2 := by positivity
        linarith
    have hint1 : Integrable (fun ω ↦ p ^ 2 * (Y ω) ^ 2) P := hY2_int.const_mul _
    have hint2 : Integrable (fun ω ↦ 2 * p * I * S.indicator Y ω) P :=
      (hY_int.indicator hS).const_mul _
    have hint3 : Integrable (fun ω ↦ I ^ 2 * S.indicator (1 : Ω → ℝ) ω) P :=
      ((integrable_const (1 : ℝ)).indicator hS).const_mul _
    have hint12 : Integrable (fun ω ↦ p ^ 2 * (Y ω) ^ 2 - 2 * p * I * S.indicator Y ω) P :=
      hint1.sub hint2
    have hint_ge : 0 ≤ ∫ ω, (p ^ 2 * (Y ω) ^ 2 - 2 * p * I * S.indicator Y ω +
        I ^ 2 * S.indicator 1 ω) ∂P :=
      integral_nonneg (fun ω ↦ hpt ω)
    rw [integral_add hint12 hint3, integral_sub hint1 hint2,
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_indicator_one hS] at hint_ge
    have hmul : 0 ≤ p * (p * (∫ ω, (Y ω) ^ 2 ∂P) - I ^ 2) := by
      dsimp [I, p] at hint_ge ⊢
      linarith
    have hsub : 0 ≤ p * (∫ ω, (Y ω) ^ 2 ∂P) - I ^ 2 :=
      nonneg_of_mul_nonneg_right hmul hp_pos
    have hIsq : I ^ 2 ≤ (∫ ω, (Y ω) ^ 2 ∂P) * p := by linarith
    calc I ≤ Real.sqrt (I ^ 2) := le_sqrt_of_sq_le le_rfl
      _ ≤ Real.sqrt ((∫ ω, (Y ω) ^ 2 ∂P) * p) := Real.sqrt_le_sqrt hIsq
      _ = Real.sqrt (∫ ω, (Y ω) ^ 2 ∂P) * Real.sqrt p :=
          Real.sqrt_mul (integral_nonneg fun ω ↦ sq_nonneg (Y ω)) p

/-- **Lemma 5.3, part 2 (`\label{lem:truncation}`, line 495)**: for a centered process `D`
(`𝔼[D(t)] = 0`) with `sup_{t ∈ [0, 1]} |D(t)| ≤ Y` almost surely (`𝔼[Y^2] < ∞`),
`|m(t)| ≤ √(𝔼[Y^2]) * √(P(F^c))`. -/
theorem abs_truncatedMean_le {D : ℝ≥0 → Ω → ℝ} {Y : Ω → ℝ}
    (hmeas : ∀ t, Measurable (D t)) (hcont : ∀ ω, Continuous (D · ω))
    (hint : ∀ t, Integrable (D t) P) (hmean : ∀ t ∈ Set.Icc (0 : ℝ≥0) 1, P[D t] = 0)
    (hY_int : Integrable Y P) (hY2_int : Integrable (fun ω ↦ (Y ω) ^ 2) P)
    (hY_bound : ∀ᵐ ω ∂P, unitIntervalSupAbs D ω ≤ Y ω)
    (a : ℝ) {t : ℝ≥0} (ht : t ∈ Set.Icc (0 : ℝ≥0) 1) :
    |truncatedMean D P a t| ≤
      Real.sqrt (∫ ω, (Y ω) ^ 2 ∂P) * Real.sqrt (P.real (truncationEvent D a)ᶜ) := by
  have hF : MeasurableSet (truncationEvent D a) := measurableSet_truncationEvent hmeas hcont a
  have hsum := integral_add_compl hF (hint t)
  rw [hmean t ht] at hsum
  have hcompl : truncatedMean D P a t = -∫ ω in (truncationEvent D a)ᶜ, D t ω ∂P := by
    rw [truncatedMean_def, integral_indicator hF]
    linarith
  have hpt : ∀ᵐ ω ∂P.restrict (truncationEvent D a)ᶜ, |D t ω| ≤ Y ω := by
    filter_upwards [ae_restrict_of_ae hY_bound] with ω hω
    exact (le_unitIntervalSupAbs_of_mem_Icc (hcont ω) ht).trans hω
  calc |truncatedMean D P a t|
      = |∫ ω in (truncationEvent D a)ᶜ, D t ω ∂P| := by rw [hcompl, abs_neg]
    _ ≤ ∫ ω in (truncationEvent D a)ᶜ, |D t ω| ∂P := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (μ := P.restrict (truncationEvent D a)ᶜ) (D t)
    _ ≤ ∫ ω in (truncationEvent D a)ᶜ, Y ω ∂P :=
        integral_mono_ae (hint t).abs.integrableOn hY_int.integrableOn hpt
    _ ≤ Real.sqrt (∫ ω, (Y ω) ^ 2 ∂P) * Real.sqrt (P.real (truncationEvent D a)ᶜ) :=
        setIntegral_le_sqrt_integral_sq_mul_sqrt_measureReal hY_int hY2_int hF.compl

/-- Power-1/2 form of Lemma 5.3, part 2 (`\label{lem:truncation}`, line 495):
`|m(t)| ≤ (𝔼[Y^2])^{1/2} P(F^c)^{1/2}`. -/
theorem abs_truncatedMean_le_rpow {D : ℝ≥0 → Ω → ℝ} {Y : Ω → ℝ}
    (hmeas : ∀ t, Measurable (D t)) (hcont : ∀ ω, Continuous (D · ω))
    (hint : ∀ t, Integrable (D t) P) (hmean : ∀ t ∈ Set.Icc (0 : ℝ≥0) 1, P[D t] = 0)
    (hY_int : Integrable Y P) (hY2_int : Integrable (fun ω ↦ (Y ω) ^ 2) P)
    (hY_bound : ∀ᵐ ω ∂P, unitIntervalSupAbs D ω ≤ Y ω)
    (a : ℝ) {t : ℝ≥0} (ht : t ∈ Set.Icc (0 : ℝ≥0) 1) :
    |truncatedMean D P a t| ≤
      (∫ ω, (Y ω) ^ 2 ∂P) ^ (1 / 2 : ℝ) * (P.real (truncationEvent D a)ᶜ) ^ (1 / 2 : ℝ) := by
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  exact abs_truncatedMean_le hmeas hcont hint hmean hY_int hY2_int hY_bound a ht

end TruncationLemma

section BrownianRunningMaxL2

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Second moment of `foldedNormalMeasure 0 1` equals `1`. -/
private lemma integral_sq_foldedNormalMeasure_zero_one :
    ∫ x, x ^ 2 ∂foldedNormalMeasure 0 1 = 1 := by
  have hlaw : foldedNormalMeasure 0 1 = (gaussianReal 0 1).map (|·|) := by
    simpa using foldedNormalMeasure_of_scale_pos (m := 0) (s := (1 : ℝ)) zero_lt_one
  rw [hlaw, integral_map continuous_abs.measurable.aemeasurable (by fun_prop)]
  have hfn : (fun x : ℝ ↦ |x| ^ 2) = fun x : ℝ ↦ (x - 0) ^ (2 * 1) := by
    ext x
    simp [sq_abs]
  rw [hfn, integral_sub_pow_two_mul_gaussianReal]
  norm_num

/-- For a standard Brownian motion `B` (`IsBrownianReal B P`) with measurable coordinates,
`unitIntervalSupAbs B` is square-integrable and `𝔼[(sup_{t ∈ [0, 1]} |B(t)|)^2] ≤ 2 ≤ 4`
(Section 4.3, line 353). -/
theorem integral_unitIntervalSupAbs_sq_le_of_isBrownianReal {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (hmeas : ∀ t, Measurable (B t)) (hcont : ∀ ω, Continuous (B · ω))
    (h0 : ∀ ω, B 0 ω = 0) :
    ∫ ω, (unitIntervalSupAbs B ω) ^ 2 ∂P ≤ 4 := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hfilt := hB.toIsPreBrownianReal.isFilteredPreBrownianReal_natural
    (fun t ↦ (hmeas t).stronglyMeasurable)
  have hneg_filt := hB.toIsPreBrownianReal.neg.isFilteredPreBrownianReal_natural
    (fun t ↦ (hmeas t).neg.stronglyMeasurable)
  have hlaw1 : HasLaw (processRunningMax B 1) (foldedNormalMeasure 0 1) P := by
    simpa using hfilt.hasLaw_processRunningMax_foldedNormalMeasure hcont h0 zero_lt_one
  have hlaw2 : HasLaw (processRunningMax (-B) 1) (foldedNormalMeasure 0 1) P := by
    simpa using hneg_filt.hasLaw_processRunningMax_foldedNormalMeasure
      (fun ω ↦ (hcont ω).neg) (fun ω ↦ by simp [h0 ω]) zero_lt_one
  have hint1 : Integrable (fun ω ↦ (processRunningMax B 1 ω) ^ 2) P :=
    hlaw1.integrable_pow_foldedNormalMeasure 2
  have hint2 : Integrable (fun ω ↦ (processRunningMax (-B) 1 ω) ^ 2) P :=
    hlaw2.integrable_pow_foldedNormalMeasure 2
  have hval1 : ∫ ω, (processRunningMax B 1 ω) ^ 2 ∂P = 1 := by
    change ∫ ω, ((fun x : ℝ ↦ x ^ 2) ∘ processRunningMax B 1) ω ∂P = 1
    rw [hlaw1.integral_comp (f := fun x : ℝ ↦ x ^ 2) (by fun_prop),
      integral_sq_foldedNormalMeasure_zero_one]
  have hval2 : ∫ ω, (processRunningMax (-B) 1 ω) ^ 2 ∂P = 1 := by
    change ∫ ω, ((fun x : ℝ ↦ x ^ 2) ∘ processRunningMax (-B) 1) ω ∂P = 1
    rw [hlaw2.integral_comp (f := fun x : ℝ ↦ x ^ 2) (by fun_prop),
      integral_sq_foldedNormalMeasure_zero_one]
  have hpt : ∀ ω, (unitIntervalSupAbs B ω) ^ 2 ≤
      (processRunningMax B 1 ω) ^ 2 + (processRunningMax (-B) 1 ω) ^ 2 := by
    intro ω
    rw [unitIntervalSupAbs_eq_incrementRunningMaxAbs (h0 ω),
      incrementRunningMaxAbs_eq_max_processRunningMax (hcont ω) zero_le_one]
    have hB_eq : (fun v ω' ↦ B (0 + v) ω' - B 0 ω') = B := by
      ext v ω'
      simp [h0 ω']
    rw [hB_eq, tsub_zero]
    rcases le_total (processRunningMax B 1 ω) (processRunningMax (-B) 1 ω) with hle | hle
    · rw [max_eq_right hle]
      exact le_add_of_nonneg_left (sq_nonneg _)
    · rw [max_eq_left hle]
      exact le_add_of_nonneg_right (sq_nonneg _)
  have hint_sup : Integrable (fun ω ↦ (unitIntervalSupAbs B ω) ^ 2) P := by
    have h := hB.toIsPreBrownianReal.integrable_incrementRunningMaxAbs_pow
      (fun t ↦ (hmeas t).stronglyMeasurable) hcont (s := 0) (t := 1) zero_le_one 2
    refine h.congr (Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [unitIntervalSupAbs_eq_incrementRunningMaxAbs (h0 ω)]
  calc ∫ ω, (unitIntervalSupAbs B ω) ^ 2 ∂P
      ≤ ∫ ω, ((processRunningMax B 1 ω) ^ 2 + (processRunningMax (-B) 1 ω) ^ 2) ∂P :=
        integral_mono hint_sup (hint1.add hint2) hpt
    _ = (∫ ω, (processRunningMax B 1 ω) ^ 2 ∂P) + (∫ ω, (processRunningMax (-B) 1 ω) ^ 2 ∂P) :=
        integral_add hint1 hint2
    _ = 2 := by linarith
    _ ≤ 4 := by norm_num

/-- Integrability of `n + sup_{t ∈ [0, 1]} |\wt W_k(t)|` (`Y_k` in Section 4.3, line 352). -/
theorem IsBrownianSheet.integrable_rescaledStripBM_majorant {W : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianSheet W P) (lam : ℝ) {n : ℕ} (hn : 0 < n) {k : ℕ} (hk : 1 ≤ k) :
    Integrable (fun ω ↦ (n : ℝ) + unitIntervalSupAbs (rescaledStripBM W lam n k) ω) P := by
  have := hW.isProbabilityMeasure
  have hBM := hW.isBrownianReal_rescaledStripBM lam hn hk
  have hint := hBM.toIsPreBrownianReal.integrable_incrementRunningMaxAbs_pow
    (fun t ↦ (hW.measurable_rescaledStripBM lam n k t).stronglyMeasurable)
    (hW.continuous_rescaledStripBM lam n k) (s := 0) (t := 1) zero_le_one 1
  have hint' : Integrable (unitIntervalSupAbs (rescaledStripBM W lam n k)) P := by
    refine hint.congr (Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [pow_one, unitIntervalSupAbs_eq_incrementRunningMaxAbs (hW.rescaledStripBM_zero lam n k ω)]
  exact (integrable_const (n : ℝ)).add hint'

/-- Square-integrability of `n + sup_{t ∈ [0, 1]} |\wt W_k(t)|` (`Y_k` in Section 4.3, line 352). -/
theorem IsBrownianSheet.integrable_rescaledStripBM_majorant_sq {W : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianSheet W P) (lam : ℝ) {n : ℕ} (hn : 0 < n) {k : ℕ} (hk : 1 ≤ k) :
    Integrable (fun ω ↦ ((n : ℝ) + unitIntervalSupAbs (rescaledStripBM W lam n k) ω) ^ 2) P := by
  have := hW.isProbabilityMeasure
  have hBM := hW.isBrownianReal_rescaledStripBM lam hn hk
  have hint1 := hW.integrable_rescaledStripBM_majorant lam hn hk
  have hint2 := hBM.toIsPreBrownianReal.integrable_incrementRunningMaxAbs_pow
    (fun t ↦ (hW.measurable_rescaledStripBM lam n k t).stronglyMeasurable)
    (hW.continuous_rescaledStripBM lam n k) (s := 0) (t := 1) zero_le_one 2
  have hint2' : Integrable (fun ω ↦ (unitIntervalSupAbs (rescaledStripBM W lam n k) ω) ^ 2) P := by
    refine hint2.congr (Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [unitIntervalSupAbs_eq_incrementRunningMaxAbs (hW.rescaledStripBM_zero lam n k ω)]
  have hexp : (fun ω ↦ ((n : ℝ) + unitIntervalSupAbs (rescaledStripBM W lam n k) ω) ^ 2) =
      fun ω ↦ 2 * (n : ℝ) * ((n : ℝ) + unitIntervalSupAbs (rescaledStripBM W lam n k) ω) -
        (n : ℝ) ^ 2 + (unitIntervalSupAbs (rescaledStripBM W lam n k) ω) ^ 2 := by
    ext ω
    ring
  rw [hexp]
  exact ((hint1.const_mul (2 * (n : ℝ))).sub (integrable_const _)).add hint2'

/-- **Majorant `L^2` bound `𝔼[Y_k^2] ≤ 2 n^2 + 8 ≤ 10 n^2`** (Section 4.3, line 353) for
`Y_k = n + sup_{t ∈ [0, 1]} |\wt W_k(t)|` when `n ≥ 2`. -/
theorem IsBrownianSheet.integral_rescaledStripBM_majorant_sq_le {W : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianSheet W P) (lam : ℝ) {n : ℕ} (hn : 2 ≤ n) {k : ℕ} (hk : 1 ≤ k) :
    ∫ ω, ((n : ℝ) + unitIntervalSupAbs (rescaledStripBM W lam n k) ω) ^ 2 ∂P ≤
      10 * (n : ℝ) ^ 2 := by
  have := hW.isProbabilityMeasure
  have hn_pos : 0 < n := by omega
  have hBM := hW.isBrownianReal_rescaledStripBM lam hn_pos hk
  have hint2 := hBM.toIsPreBrownianReal.integrable_incrementRunningMaxAbs_pow
    (fun t ↦ (hW.measurable_rescaledStripBM lam n k t).stronglyMeasurable)
    (hW.continuous_rescaledStripBM lam n k) (s := 0) (t := 1) zero_le_one 2
  have hint2' : Integrable (fun ω ↦ (unitIntervalSupAbs (rescaledStripBM W lam n k) ω) ^ 2) P := by
    refine hint2.congr (Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [unitIntervalSupAbs_eq_incrementRunningMaxAbs (hW.rescaledStripBM_zero lam n k ω)]
  have hpt : ∀ ω, ((n : ℝ) + unitIntervalSupAbs (rescaledStripBM W lam n k) ω) ^ 2 ≤
      2 * (n : ℝ) ^ 2 + 2 * (unitIntervalSupAbs (rescaledStripBM W lam n k) ω) ^ 2 := by
    intro ω
    have hsq : 0 ≤ ((n : ℝ) - unitIntervalSupAbs (rescaledStripBM W lam n k) ω) ^ 2 := sq_nonneg _
    linarith
  have hsup_le := integral_unitIntervalSupAbs_sq_le_of_isBrownianReal hBM
    (hW.measurable_rescaledStripBM lam n k)
    (hW.continuous_rescaledStripBM lam n k)
    (hW.rescaledStripBM_zero lam n k)
  have hn2 : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  calc ∫ ω, ((n : ℝ) + unitIntervalSupAbs (rescaledStripBM W lam n k) ω) ^ 2 ∂P
      ≤ ∫ ω, (2 * (n : ℝ) ^ 2 + 2 * (unitIntervalSupAbs (rescaledStripBM W lam n k) ω) ^ 2) ∂P :=
        integral_mono (hW.integrable_rescaledStripBM_majorant_sq lam hn_pos hk)
          ((integrable_const _).add (hint2'.const_mul 2)) hpt
    _ = 2 * (n : ℝ) ^ 2 + 2 * ∫ ω, (unitIntervalSupAbs (rescaledStripBM W lam n k) ω) ^ 2 ∂P := by
        rw [integral_add (integrable_const _) (hint2'.const_mul 2), integral_const, probReal_univ,
          one_smul, integral_const_mul]
    _ ≤ 2 * (n : ℝ) ^ 2 + 8 := by linarith
    _ ≤ 10 * (n : ℝ) ^ 2 := by linarith

end BrownianRunningMaxL2

/-! ### 2. Lemma 5.2: Hoeffding inequality (`\label{lem:hoeffding}`) -/

section Hoeffding

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **Lemma 5.2 (`\label{lem:hoeffding}`, Hoeffding inequality, finite index set form)**:
for independent, zero-mean random variables `(X_k)_{k ∈ s}` with `|X_k| ≤ c` almost surely (`c ≥ 0`,
`s.Nonempty`) and `x ≥ 0`,
`P(|∑_{k ∈ s} X_k| > x) ≤ 2 exp(-x^2 / (2 |s| c^2))`. -/
theorem hoeffding_inequality_finset {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {X : ι → Ω → ℝ} (hindep : iIndepFun X P)
    (hmeas : ∀ k ∈ s, AEMeasurable (X k) P)
    (hmean : ∀ k ∈ s, P[X k] = 0)
    {c : ℝ} (hc : 0 ≤ c) (hbound : ∀ k ∈ s, ∀ᵐ ω ∂P, |X k ω| ≤ c)
    {x : ℝ} (hx : 0 ≤ x) :
    P.real {ω | x < |∑ k ∈ s, X k ω|} ≤
      2 * Real.exp (-x ^ 2 / (2 * (s.card : ℝ) * c ^ 2)) := by
  let _ := hs
  let cNN : ℝ≥0 := Real.toNNReal c
  have hc_coe : (cNN : ℝ) = c := Real.coe_toNNReal c hc
  have hsubG : ∀ k ∈ s, HasSubgaussianMGF (X k) (cNN ^ 2) P := by
    intro k hk
    have hIcc : ∀ᵐ ω ∂P, X k ω ∈ Set.Icc (-c) c := by
      filter_upwards [hbound k hk] with ω hω using abs_le.mp hω
    have h := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (hmeas k hk) hIcc (hmean k hk)
    have hparam : (‖c - -c‖₊ / 2) ^ 2 = cNN ^ 2 := by
      ext
      push_cast
      rw [hc_coe, Real.norm_eq_abs, sub_neg_eq_add, abs_of_nonneg (by linarith)]
      ring
    rwa [hparam] at h
  have hS : HasSubgaussianMGF (fun ω ↦ ∑ k ∈ s, X k ω) (∑ _ ∈ s, cNN ^ 2) P :=
    HasSubgaussianMGF.sum_of_iIndepFun hindep hsubG
  have hright := hS.measure_ge_le hx
  have hleft := hS.neg.measure_ge_le hx
  have hsum_param : ((∑ _ ∈ s, cNN ^ 2 : ℝ≥0) : ℝ) = (s.card : ℝ) * c ^ 2 := by
    push_cast
    rw [Finset.sum_const, nsmul_eq_mul, hc_coe]
  rw [hsum_param, ← mul_assoc] at hright hleft
  have hsub : {ω | x < |∑ k ∈ s, X k ω|} ⊆
      {ω | x ≤ ∑ k ∈ s, X k ω} ∪ {ω | x ≤ -(∑ k ∈ s, X k ω)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    rcases lt_abs.mp hω with h1 | h2
    · exact Or.inl h1.le
    · exact Or.inr (by linarith)
  calc P.real {ω | x < |∑ k ∈ s, X k ω|}
      ≤ P.real ({ω | x ≤ ∑ k ∈ s, X k ω} ∪ {ω | x ≤ -(∑ k ∈ s, X k ω)}) :=
        measureReal_mono hsub
    _ ≤ P.real {ω | x ≤ ∑ k ∈ s, X k ω} + P.real {ω | x ≤ -(∑ k ∈ s, X k ω)} :=
        measureReal_union_le _ _
    _ ≤ Real.exp (-x ^ 2 / (2 * (s.card : ℝ) * c ^ 2)) +
          Real.exp (-x ^ 2 / (2 * (s.card : ℝ) * c ^ 2)) :=
        add_le_add hright hleft
    _ = 2 * Real.exp (-x ^ 2 / (2 * (s.card : ℝ) * c ^ 2)) := (two_mul _).symm

/-- **Lemma 5.2 (`\label{lem:hoeffding}`, Hoeffding inequality, Section 5, line 473)**:
for independent, zero-mean random variables `X_1, ..., X_l` (`l ≥ 1`) with `|X_k| ≤ c` almost surely
and `x ≥ 0`,
`P(|∑_{k=1}^l X_k| > x) ≤ 2 exp(-x^2 / (2 l c^2))`. -/
theorem hoeffding_inequality {l : ℕ} (hl : 1 ≤ l)
    {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun (fun k : Finset.Icc 1 l ↦ X k.1) P)
    (hmeas : ∀ k ∈ Finset.Icc 1 l, AEMeasurable (X k) P)
    (hmean : ∀ k ∈ Finset.Icc 1 l, P[X k] = 0)
    {c : ℝ} (hc : 0 ≤ c) (hbound : ∀ k ∈ Finset.Icc 1 l, ∀ᵐ ω ∂P, |X k ω| ≤ c)
    {x : ℝ} (hx : 0 ≤ x) :
    P.real {ω | x < |∑ k ∈ Finset.Icc 1 l, X k ω|} ≤
      2 * Real.exp (-x ^ 2 / (2 * (l : ℝ) * c ^ 2)) := by
  have hne : (Finset.univ : Finset (Finset.Icc 1 l)).Nonempty := by
    refine ⟨⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hl⟩⟩, Finset.mem_univ _⟩
  have h := hoeffding_inequality_finset hne hindep
    (fun k _ ↦ hmeas k.1 k.2) (fun k _ ↦ hmean k.1 k.2) hc
    (fun k _ ↦ hbound k.1 k.2) hx
  have hcard : ((Finset.univ : Finset (Finset.Icc 1 l)).card : ℝ) = (l : ℝ) := by
    rw [Finset.card_univ, Fintype.card_coe, Nat.card_Icc]
    have : l + 1 - 1 = l := by omega
    rw [this]
  have hset : {ω | x < |∑ k : Finset.Icc 1 l, X k.1 ω|} =
      {ω | x < |∑ k ∈ Finset.Icc 1 l, X k ω|} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Finset.sum_coe_sort (Finset.Icc 1 l) (fun k ↦ X k ω)]
  rwa [hcard, hset] at h

end Hoeffding

/-! ### 3. Countable-rational supremum transport for `IdentDistrib` and `iIndepFun` -/

section PathFunctionalTransport

private def ratUnitSupAbs (f : ℝ≥0 → ℝ) : ℝ :=
  (⨆ q : {r : ℚ // (0 : ℝ) ≤ (r : ℝ) ∧ (r : ℝ) ≤ 1},
    ENNReal.ofReal |f (Real.toNNReal (q.1 : ℝ))|).toReal

private lemma measurable_ratUnitSupAbs : Measurable ratUnitSupAbs := by
  refine ENNReal.measurable_toReal.comp (Measurable.iSup fun q ↦ ?_)
  exact ENNReal.measurable_ofReal.comp
    (continuous_abs.measurable.comp (measurable_pi_apply (Real.toNNReal (q.1 : ℝ))))

private lemma unitIntervalSupAbs_eq_ratUnitSupAbs {Ω : Type*} {D : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (D · ω)) :
    unitIntervalSupAbs D ω = ratUnitSupAbs (D · ω) := by
  set M := unitIntervalSupAbs D ω
  have hM_nonneg : 0 ≤ M := unitIntervalSupAbs_nonneg hcont
  have hsup_le : (⨆ q : {r : ℚ // (0 : ℝ) ≤ (r : ℝ) ∧ (r : ℝ) ≤ 1},
      ENNReal.ofReal |D (Real.toNNReal (q.1 : ℝ)) ω|) ≤ ENNReal.ofReal M := by
    refine iSup_le fun q ↦ ENNReal.ofReal_le_ofReal ?_
    have hq_mem : Real.toNNReal (q.1 : ℝ) ∈ Set.Icc (0 : ℝ≥0) 1 := by
      refine ⟨zero_le, ?_⟩
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ q.2.1, NNReal.coe_one]
      exact q.2.2
    exact le_unitIntervalSupAbs_of_mem_Icc hcont hq_mem
  have hle1 : ratUnitSupAbs (D · ω) ≤ M := by
    rw [ratUnitSupAbs]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hsup_le).trans
      (ENNReal.toReal_ofReal hM_nonneg).le
  have hle2 : M ≤ ratUnitSupAbs (D · ω) := by
    rw [unitIntervalSupAbs_le_iff hcont]
    intro t ht
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hca : ContinuousAt (fun u : ℝ≥0 ↦ |D u ω|) t := (hcont.abs).continuousAt
    rw [Metric.continuousAt_iff] at hca
    obtain ⟨δ, hδ_pos, hδ⟩ := hca ε hε
    have ht_lo : (0 : ℝ) ≤ (t : ℝ) := NNReal.coe_nonneg t
    have ht_hi : (t : ℝ) ≤ 1 := by exact_mod_cast ht.2
    obtain ⟨q, hq_mem, hq_dist⟩ :
        ∃ q : ℚ, ((0 : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ 1) ∧ |(q : ℝ) - (t : ℝ)| < δ := by
      by_cases hlt : (t : ℝ) < 1
      · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_min hlt (by linarith : (t : ℝ) < (t : ℝ) + δ))
        refine ⟨q, ⟨ht_lo.trans hq1.le, (hq2.trans_le (min_le_left _ _)).le⟩, ?_⟩
        rw [abs_of_nonneg (sub_nonneg.mpr hq1.le)]
        linarith [hq2.trans_le (min_le_right _ _)]
      · have ht1 : (t : ℝ) = 1 := le_antisymm ht_hi (not_lt.mp hlt)
        refine ⟨1, ⟨by norm_num, by norm_num⟩, ?_⟩
        rw [Rat.cast_one, ht1, sub_self, abs_zero]
        exact hδ_pos
    let q' : {r : ℚ // (0 : ℝ) ≤ (r : ℝ) ∧ (r : ℝ) ≤ 1} := ⟨q, hq_mem⟩
    have hdist_nn : dist (Real.toNNReal (q : ℝ)) t < δ := by
      rw [NNReal.dist_eq, Real.coe_toNNReal _ hq_mem.1]
      exact hq_dist
    have hdiff : |(|D (Real.toNNReal (q : ℝ)) ω| - |D t ω|)| < ε := by
      simpa [Real.dist_eq] using hδ hdist_nn
    have hq_le : |D (Real.toNNReal (q : ℝ)) ω| ≤ ratUnitSupAbs (D · ω) := by
      have hne_top : (⨆ r : {r : ℚ // (0 : ℝ) ≤ (r : ℝ) ∧ (r : ℝ) ≤ 1},
          ENNReal.ofReal |D (Real.toNNReal (r.1 : ℝ)) ω|) ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top hsup_le
      have hle_iSup : ENNReal.ofReal |D (Real.toNNReal (q'.1 : ℝ)) ω| ≤
          ⨆ r : {r : ℚ // (0 : ℝ) ≤ (r : ℝ) ∧ (r : ℝ) ≤ 1},
            ENNReal.ofReal |D (Real.toNNReal (r.1 : ℝ)) ω| :=
        le_iSup (fun r : {r : ℚ // (0 : ℝ) ≤ (r : ℝ) ∧ (r : ℝ) ≤ 1} ↦
          ENNReal.ofReal |D (Real.toNNReal (r.1 : ℝ)) ω|) q'
      have htr := ENNReal.toReal_mono hne_top hle_iSup
      rw [ENNReal.toReal_ofReal (abs_nonneg _)] at htr
      exact htr
    linarith [(abs_lt.mp hdiff).1]
  exact le_antisymm hle2 hle1

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Identically distributed continuous processes have equal truncation failure probabilities
`P(F_1^c) = P(F_2^c)` (Section 4.3, line 346). -/
theorem IdentDistrib.measureReal_truncationEvent_compl_eq
    {D₁ D₂ : ℝ≥0 → Ω → ℝ}
    (hcont₁ : ∀ ω, Continuous (D₁ · ω)) (hcont₂ : ∀ ω, Continuous (D₂ · ω))
    (hid : IdentDistrib (fun ω t ↦ D₁ t ω) (fun ω t ↦ D₂ t ω) P P) (a : ℝ) :
    P.real (truncationEvent D₁ a)ᶜ = P.real (truncationEvent D₂ a)ᶜ := by
  have hid_sup : IdentDistrib (unitIntervalSupAbs D₁) (unitIntervalSupAbs D₂) P P := by
    have hcomp := hid.comp measurable_ratUnitSupAbs
    have heq₁ : (ratUnitSupAbs ∘ fun ω t ↦ D₁ t ω) = unitIntervalSupAbs D₁ := by
      ext ω; exact (unitIntervalSupAbs_eq_ratUnitSupAbs (hcont₁ ω)).symm
    have heq₂ : (ratUnitSupAbs ∘ fun ω t ↦ D₂ t ω) = unitIntervalSupAbs D₂ := by
      ext ω; exact (unitIntervalSupAbs_eq_ratUnitSupAbs (hcont₂ ω)).symm
    rwa [heq₁, heq₂] at hcomp
  have hS : MeasurableSet (Set.Ioi a) := measurableSet_Ioi
  have h1 : (truncationEvent D₁ a)ᶜ = unitIntervalSupAbs D₁ ⁻¹' Set.Ioi a := by
    ext ω; simp [truncationEvent_def]
  have h2 : (truncationEvent D₂ a)ᶜ = unitIntervalSupAbs D₂ ⁻¹' Set.Ioi a := by
    ext ω; simp [truncationEvent_def]
  rw [h1, h2, Measure.real_def, Measure.real_def, hid_sup.measure_mem_eq hS]

/-- Identically distributed continuous processes have equal truncated means
`𝔼[D_1(t) 1_{F_1}] = 𝔼[D_2(t) 1_{F_2}]` (Section 4.3, line 354). -/
theorem IdentDistrib.truncatedMean_eq
    {D₁ D₂ : ℝ≥0 → Ω → ℝ}
    (hcont₁ : ∀ ω, Continuous (D₁ · ω)) (hcont₂ : ∀ ω, Continuous (D₂ · ω))
    (hid : IdentDistrib (fun ω t ↦ D₁ t ω) (fun ω t ↦ D₂ t ω) P P) (a : ℝ) (t : ℝ≥0) :
    truncatedMean D₁ P a t = truncatedMean D₂ P a t := by
  let φ : (ℝ≥0 → ℝ) → ℝ := fun f ↦ if ratUnitSupAbs f ≤ a then f t else 0
  have hφ : Measurable φ :=
    Measurable.ite (measurableSet_le measurable_ratUnitSupAbs measurable_const)
      (measurable_pi_apply t) measurable_const
  have hcomp := hid.comp hφ
  have heq₁ : (φ ∘ fun ω u ↦ D₁ u ω) = (truncationEvent D₁ a).indicator (D₁ t) := by
    ext ω
    simp only [Function.comp_apply, φ, ← unitIntervalSupAbs_eq_ratUnitSupAbs (hcont₁ ω),
      Set.indicator, mem_truncationEvent_iff]
  have heq₂ : (φ ∘ fun ω u ↦ D₂ u ω) = (truncationEvent D₂ a).indicator (D₂ t) := by
    ext ω
    simp only [Function.comp_apply, φ, ← unitIntervalSupAbs_eq_ratUnitSupAbs (hcont₂ ω),
      Set.indicator, mem_truncationEvent_iff]
  rw [heq₁, heq₂] at hcomp
  exact hcomp.integral_eq

/-- Truncated and re-centered continuous processes preserve mutual independence `iIndepFun`
(Section 4.3, line 367). -/
theorem iIndepFun_truncatedCenteredProcess {ι : Type*} {D : ι → ℝ≥0 → Ω → ℝ}
    (hcont : ∀ i ω, Continuous (D i · ω))
    (hindep : iIndepFun (fun i ω t ↦ D i t ω) P) (a : ℝ) (t : ℝ≥0) :
    iIndepFun (fun i ↦ truncatedCenteredProcess (D i) P a t) P := by
  let φ : ι → (ℝ≥0 → ℝ) → ℝ :=
    fun i f ↦ (if ratUnitSupAbs f ≤ a then f t else 0) - truncatedMean (D i) P a t
  have hφ : ∀ i, Measurable (φ i) := fun i ↦
    (Measurable.ite (measurableSet_le measurable_ratUnitSupAbs measurable_const)
      (measurable_pi_apply t) measurable_const).sub measurable_const
  have hcomp := hindep.comp φ hφ
  have heq : (fun i ↦ φ i ∘ fun ω u ↦ D i u ω) =
      fun i ↦ truncatedCenteredProcess (D i) P a t := by
    funext i ω
    simp only [Function.comp_apply, φ, ← unitIntervalSupAbs_eq_ratUnitSupAbs (hcont i ω),
      truncatedCenteredProcess_apply, Set.indicator, mem_truncationEvent_iff]
  rwa [heq] at hcomp

end PathFunctionalTransport

end Papers.arxiv_2610_23347
