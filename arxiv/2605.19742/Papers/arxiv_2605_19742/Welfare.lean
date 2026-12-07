module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuki Nakamura, "The Privacy Subsidy in
   Glosten-Milgrom: Bid-Ask Spread and Welfare under Flip-Noise Direction Observation",
   arXiv:2605.19742 (v4), https://arxiv.org/abs/2605.19742. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2605_19742.Model

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Welfare Decomposition, Privacy Subsidy, and Comparative Statics

This module formalizes the per-trade profit-and-loss (P&L) decomposition, the Glosten--Milgrom
privacy subsidy, comparative statics in the informed-trader fraction and flip-noise probability,
and gross-versus-net-of-fees welfare neutrality.

## Main declarations

- Realized and expected P&L: `Papers.arxiv_2605_19742.traderPnL`,
  `Papers.arxiv_2605_19742.mmPnL`, `Papers.arxiv_2605_19742.informedPnL`,
  `Papers.arxiv_2605_19742.noisePnL`, `Papers.arxiv_2605_19742.mmPnLMean`.
- Per-agent P&L decomposition: `Papers.arxiv_2605_19742.informedPnL_given_high`,
  `Papers.arxiv_2605_19742.informedPnL_given_low`,
  `Papers.arxiv_2605_19742.noisePnL_given_state`,
  `Papers.arxiv_2605_19742.informedPnL_asymmetric_eq`,
  `Papers.arxiv_2605_19742.noisePnL_asymmetric_eq`,
  `Papers.arxiv_2605_19742.mmPnLMean_asymmetric_eq`,
  `Papers.arxiv_2605_19742.welfare_zero_sum_general`,
  `Papers.arxiv_2605_19742.informedPnL_eq`, `Papers.arxiv_2605_19742.noisePnL_eq`,
  `Papers.arxiv_2605_19742.mmPnLMean_eq`, `Papers.arxiv_2605_19742.welfare_zero_sum`.
- Privacy subsidy: `Papers.arxiv_2605_19742.privacySubsidy`,
  `Papers.arxiv_2605_19742.privacySubsidy_eq`,
  `Papers.arxiv_2605_19742.privacySubsidy_nonneg`,
  `Papers.arxiv_2605_19742.privacySubsidy_eq_zero_iff`,
  `Papers.arxiv_2605_19742.mm_breakEven_iff`,
  `Papers.arxiv_2605_19742.spread_add_two_mul_privacySubsidy`.
- Comparative statics and net-of-fees neutrality:
  `Papers.arxiv_2605_19742.hasDerivAt_privacySubsidy_informedFrac`,
  `Papers.arxiv_2605_19742.hasDerivAt_privacySubsidy_flipProb`,
  `Papers.arxiv_2605_19742.hasDerivAt_spread_flipProb`,
  `Papers.arxiv_2605_19742.strictAntiOn_spread_flipProb`,
  `Papers.arxiv_2605_19742.strictMonoOn_privacySubsidy_flipProb`,
  `Papers.arxiv_2605_19742.hasDerivAt_informedPnL_flipProb`,
  `Papers.arxiv_2605_19742.strictMonoOn_informedPnL_flipProb`,
  `Papers.arxiv_2605_19742.hasDerivAt_noisePnL_flipProb`,
  `Papers.arxiv_2605_19742.strictMonoOn_noisePnL_flipProb`,
  `Papers.arxiv_2605_19742.informedPnL_net_breakEven_fee`,
  `Papers.arxiv_2605_19742.noisePnL_net_breakEven_fee`,
  `Papers.arxiv_2605_19742.mmPnLMean_net_breakEven_fee`.

## Source correspondence

From `main.tex` (`arXiv:2605.19742v4`):
- , , , ,
  : `traderPnL`, `mmPnL`, `informedPnL`, `noisePnL`, `mmPnLMean`,
  `informedPnL_given_high`, `informedPnL_given_low`, `noisePnL_given_state`,
  `informedPnL_eq`, `noisePnL_eq`, `mmPnLMean_eq`, `welfare_zero_sum`.
- , : `privacySubsidy`, `privacySubsidy_eq`,
  `privacySubsidy_nonneg`, `privacySubsidy_eq_zero_iff`, `mm_breakEven_iff`.
- , : `hasDerivAt_privacySubsidy_informedFrac`,
  `hasDerivAt_privacySubsidy_flipProb`, `hasDerivAt_spread_flipProb`,
  `strictAntiOn_spread_flipProb`, `strictMonoOn_privacySubsidy_flipProb`,
  `hasDerivAt_informedPnL_flipProb`, `strictMonoOn_informedPnL_flipProb`,
  `informedPnL_sub_zero_limit`.
- : `hasDerivAt_noisePnL_flipProb`,
  `strictMonoOn_noisePnL_flipProb`, `noisePnL_sub_zero_limit`.
- : `informedPnL_net_breakEven_fee`,
  `noisePnL_net_breakEven_fee`, `mmPnLMean_net_breakEven_fee`, `informed_net_fee_positive_iff`.
- : `informedPnL_asymmetric_eq`, `noisePnL_asymmetric_eq`,
  `mmPnLMean_asymmetric_eq`, `welfare_zero_sum_general`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators ENNReal NNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2605_19742

noncomputable section

/-! ### Realized and expected profit-and-loss definitions -/

/-- Realized per-trade profit and loss of the arriving trader on outcome `ω`: a true buy executes
at `askPrice M` yielding `v(ω) - askPrice M`, while a true sell executes at `bidPrice M` yielding
`bidPrice M - v(ω)`. -/
@[expose] def traderPnL (M : GlostenMilgromMarket) (ω : TradeOutcome) : ℝ :=
  match ω.trueDir with
  | .buy => M.assetValue ω - askPrice M
  | .sell => bidPrice M - M.assetValue ω

/-- Definitional unfolding of `traderPnL`. -/
lemma traderPnL_def (M : GlostenMilgromMarket) (ω : TradeOutcome) :
    traderPnL M ω = match ω.trueDir with
      | .buy => M.assetValue ω - askPrice M
      | .sell => bidPrice M - M.assetValue ω := rfl

/-- Evaluating `traderPnL` when `ω.trueDir = .buy`. -/
@[simp, grind =] theorem traderPnL_buy (M : GlostenMilgromMarket) {ω : TradeOutcome}
    (h : ω.trueDir = .buy) : traderPnL M ω = M.assetValue ω - askPrice M := by
  rw [traderPnL_def, h]

/-- Evaluating `traderPnL` when `ω.trueDir = .sell`. -/
@[simp, grind =] theorem traderPnL_sell (M : GlostenMilgromMarket) {ω : TradeOutcome}
    (h : ω.trueDir = .sell) : traderPnL M ω = bidPrice M - M.assetValue ω := by
  rw [traderPnL_def, h]

/-- Evaluating `traderPnL` on an explicit `TradeOutcome.mk` constructor. -/
@[simp, grind =] theorem traderPnL_mk (M : GlostenMilgromMarket) (v : AssetState)
    (k : TraderType) (d dtilde : TradeDirection) :
    traderPnL M ⟨v, k, d, dtilde⟩ = match d with
      | .buy => M.assetValue ⟨v, k, d, dtilde⟩ - askPrice M
      | .sell => bidPrice M - M.assetValue ⟨v, k, d, dtilde⟩ := rfl

/-- Realized per-trade profit and loss of the market maker on outcome `ω`: opposite in sign to
`traderPnL M ω`. -/
@[expose] def mmPnL (M : GlostenMilgromMarket) (ω : TradeOutcome) : ℝ :=
  match ω.trueDir with
  | .buy => askPrice M - M.assetValue ω
  | .sell => M.assetValue ω - bidPrice M

/-- Definitional unfolding of `mmPnL`. -/
lemma mmPnL_def (M : GlostenMilgromMarket) (ω : TradeOutcome) :
    mmPnL M ω = match ω.trueDir with
      | .buy => askPrice M - M.assetValue ω
      | .sell => M.assetValue ω - bidPrice M := rfl

/-- Evaluating `mmPnL` when `ω.trueDir = .buy`. -/
@[simp, grind =] theorem mmPnL_buy (M : GlostenMilgromMarket) {ω : TradeOutcome}
    (h : ω.trueDir = .buy) : mmPnL M ω = askPrice M - M.assetValue ω := by
  rw [mmPnL_def, h]

/-- Evaluating `mmPnL` when `ω.trueDir = .sell`. -/
@[simp, grind =] theorem mmPnL_sell (M : GlostenMilgromMarket) {ω : TradeOutcome}
    (h : ω.trueDir = .sell) : mmPnL M ω = M.assetValue ω - bidPrice M := by
  rw [mmPnL_def, h]

/-- Evaluating `mmPnL` on an explicit `TradeOutcome.mk` constructor. -/
@[simp, grind =] theorem mmPnL_mk (M : GlostenMilgromMarket) (v : AssetState)
    (k : TraderType) (d dtilde : TradeDirection) :
    mmPnL M ⟨v, k, d, dtilde⟩ = match d with
      | .buy => askPrice M - M.assetValue ⟨v, k, d, dtilde⟩
      | .sell => M.assetValue ⟨v, k, d, dtilde⟩ - bidPrice M := rfl

/-- Each executed trade is strictly zero-sum between the arriving trader and the market maker. -/
@[simp, grind =] theorem traderPnL_add_mmPnL (M : GlostenMilgromMarket) (ω : TradeOutcome) :
    traderPnL M ω + mmPnL M ω = 0 := by
  cases h : ω.trueDir <;> simp [h]

/-- Expected per-trade P&L `π_I = E[traderPnL | trader = informed]` of an informed trader. -/
@[expose] def informedPnL (M : GlostenMilgromMarket) : ℝ :=
  ∫ ω, traderPnL M ω ∂(M.measure[|{ω | ω.trader = .informed}])

/-- Definitional unfolding of `informedPnL`. -/
lemma informedPnL_def (M : GlostenMilgromMarket) :
    informedPnL M = ∫ ω, traderPnL M ω ∂(M.measure[|{ω | ω.trader = .informed}]) := rfl

/-- Expected per-trade P&L `π_N = E[traderPnL | trader = uninformed]` of a noise trader. -/
@[expose] def noisePnL (M : GlostenMilgromMarket) : ℝ :=
  ∫ ω, traderPnL M ω ∂(M.measure[|{ω | ω.trader = .uninformed}])

/-- Definitional unfolding of `noisePnL`. -/
lemma noisePnL_def (M : GlostenMilgromMarket) :
    noisePnL M = ∫ ω, traderPnL M ω ∂(M.measure[|{ω | ω.trader = .uninformed}]) := rfl

/-- Unconditional expected per-trade P&L `π_M = E[mmPnL]` of the market maker / protocol. -/
@[expose] def mmPnLMean (M : GlostenMilgromMarket) : ℝ :=
  ∫ ω, mmPnL M ω ∂M.measure

/-- Definitional unfolding of `mmPnLMean`. -/
lemma mmPnLMean_def (M : GlostenMilgromMarket) :
    mmPnLMean M = ∫ ω, mmPnL M ω ∂M.measure := rfl

/-! ### Finite-sum conditioning helpers and per-agent P&L formulas -/

private lemma integral_cond_setOf_eq (M : GlostenMilgromMarket) (P : TradeOutcome → Prop)
    (f : TradeOutcome → ℝ) :
    ∫ ω, f ω ∂(M.measure[|{ω | P ω}]) = by
      classical
      exact (∑ v : AssetState, ∑ k : TraderType, ∑ d : TradeDirection, ∑ dtilde : TradeDirection,
        if P ⟨v, k, d, dtilde⟩ then
          (M.pmf ⟨v, k, d, dtilde⟩).toReal * f ⟨v, k, d, dtilde⟩
        else 0) /
        (∑ v : AssetState, ∑ k : TraderType, ∑ d : TradeDirection, ∑ dtilde : TradeDirection,
          if P ⟨v, k, d, dtilde⟩ then (M.pmf ⟨v, k, d, dtilde⟩).toReal else 0) := by
  classical
  rw [M.measure_def, integral_cond_toMeasure_fintype, sum_tradeOutcome, sum_tradeOutcome]
  rfl

/-- Conditional on an informed trader and `v = v_H`, the informed trader's expected P&L equals
`v_H - askPrice M`. -/
theorem informedPnL_given_high (M : GlostenMilgromMarket) :
    ∫ ω, traderPnL M ω ∂(M.measure[|{ω | ω.trader = .informed ∧ ω.state = .high}]) =
      M.highValue - askPrice M := by
  rw [integral_cond_setOf_eq]
  simp_rw [M.toReal_pmf_mk]
  simp [sum_traderType, sum_tradeDirection]
  have hpi : M.priorHigh ≠ 0 := M.priorHigh_pos.ne'
  have hmu : M.informedFrac ≠ 0 := M.informedFrac_pos.ne'
  field_simp

/-- Conditional on an informed trader and `v = v_L`, the informed trader's expected P&L equals
`bidPrice M - v_L`. -/
theorem informedPnL_given_low (M : GlostenMilgromMarket) :
    ∫ ω, traderPnL M ω ∂(M.measure[|{ω | ω.trader = .informed ∧ ω.state = .low}]) =
      bidPrice M - M.lowValue := by
  rw [integral_cond_setOf_eq]
  simp_rw [M.toReal_pmf_mk]
  simp [sum_traderType, sum_tradeDirection]
  have hpi : 1 - M.priorHigh ≠ 0 := sub_ne_zero.mpr M.priorHigh_lt_one.ne'
  have hmu : M.informedFrac ≠ 0 := M.informedFrac_pos.ne'
  field_simp

/-- Conditional on an uninformed noise trader and any terminal asset state `v`, the noise trader's
expected P&L equals `-spread M / 2`, independent of `v`. -/
theorem noisePnL_given_state (M : GlostenMilgromMarket) (v : AssetState) :
    ∫ ω, traderPnL M ω ∂(M.measure[|{ω | ω.trader = .uninformed ∧ ω.state = v}]) =
      -spread M / 2 := by
  cases v <;> rw [integral_cond_setOf_eq] <;> simp_rw [M.toReal_pmf_mk] <;>
    simp [sum_traderType, sum_tradeDirection, spread_def]
  · have hpi : M.priorHigh ≠ 0 := M.priorHigh_pos.ne'
    have hmu : 1 - M.informedFrac ≠ 0 := sub_ne_zero.mpr M.informedFrac_lt_one.ne'
    field_simp
    ring
  · have hpi : 1 - M.priorHigh ≠ 0 := sub_ne_zero.mpr M.priorHigh_lt_one.ne'
    have hmu : 1 - M.informedFrac ≠ 0 := sub_ne_zero.mpr M.informedFrac_lt_one.ne'
    field_simp
    ring

private lemma one_sub_signalAttenuation_sq_mul_pos (M : GlostenMilgromMarket) :
    0 < 1 - M.signalAttenuation ^ 2 * (2 * M.priorHigh - 1) ^ 2 := by
  have hprod : 1 - M.signalAttenuation ^ 2 * (2 * M.priorHigh - 1) ^ 2 =
      (1 + M.signalAttenuation * (2 * M.priorHigh - 1)) *
        (1 - M.signalAttenuation * (2 * M.priorHigh - 1)) := by ring
  rw [hprod]
  refine mul_pos ?_ ?_ <;>
    nlinarith [M.signalAttenuation_nonneg, M.signalAttenuation_lt_one,
      M.priorHigh_pos, M.priorHigh_lt_one]

/-- General-prior (`π ∈ (0, 1)`) closed-form expected per-trade P&L of an informed trader. -/
theorem informedPnL_asymmetric_eq (M : GlostenMilgromMarket) :
    informedPnL M =
      2 * M.priorHigh * (1 - M.priorHigh) * (1 - M.signalAttenuation) * M.valueRange /
        (1 - M.signalAttenuation ^ 2 * (2 * M.priorHigh - 1) ^ 2) := by
  have hmu : M.informedFrac ≠ 0 := M.informedFrac_pos.ne'
  have h1 : 1 + M.signalAttenuation * (2 * M.priorHigh - 1) ≠ 0 := by
    nlinarith [M.signalAttenuation_nonneg, M.signalAttenuation_lt_one,
      M.priorHigh_pos, M.priorHigh_lt_one]
  have h2 : 1 - M.signalAttenuation * (2 * M.priorHigh - 1) ≠ 0 := by
    nlinarith [M.signalAttenuation_nonneg, M.signalAttenuation_lt_one,
      M.priorHigh_pos, M.priorHigh_lt_one]
  have hprod : 1 - M.signalAttenuation ^ 2 * (2 * M.priorHigh - 1) ^ 2 =
      (1 + M.signalAttenuation * (2 * M.priorHigh - 1)) *
        (1 - M.signalAttenuation * (2 * M.priorHigh - 1)) := by ring
  have hcollapse :
      (M.priorHigh * M.informedFrac * (1 - M.flipProb) * (M.highValue - askPrice M) +
        M.priorHigh * M.informedFrac * M.flipProb * (M.highValue - askPrice M) +
        ((1 - M.priorHigh) * M.informedFrac * M.flipProb * (bidPrice M - M.lowValue) +
          (1 - M.priorHigh) * M.informedFrac * (1 - M.flipProb) * (bidPrice M - M.lowValue))) /
        (M.priorHigh * M.informedFrac * (1 - M.flipProb) +
          M.priorHigh * M.informedFrac * M.flipProb +
          ((1 - M.priorHigh) * M.informedFrac * M.flipProb +
            (1 - M.priorHigh) * M.informedFrac * (1 - M.flipProb))) =
      M.priorHigh * (M.highValue - askPrice M) +
        (1 - M.priorHigh) * (bidPrice M - M.lowValue) := by
    have hden :
        M.priorHigh * M.informedFrac * (1 - M.flipProb) +
          M.priorHigh * M.informedFrac * M.flipProb +
          ((1 - M.priorHigh) * M.informedFrac * M.flipProb +
            (1 - M.priorHigh) * M.informedFrac * (1 - M.flipProb)) = M.informedFrac := by ring
    have hnum :
        M.priorHigh * M.informedFrac * (1 - M.flipProb) * (M.highValue - askPrice M) +
          M.priorHigh * M.informedFrac * M.flipProb * (M.highValue - askPrice M) +
          ((1 - M.priorHigh) * M.informedFrac * M.flipProb * (bidPrice M - M.lowValue) +
            (1 - M.priorHigh) * M.informedFrac * (1 - M.flipProb) * (bidPrice M - M.lowValue)) =
        M.informedFrac *
          (M.priorHigh * (M.highValue - askPrice M) +
            (1 - M.priorHigh) * (bidPrice M - M.lowValue)) := by ring
    rw [hnum, hden, mul_div_cancel_left₀ _ hmu]
  rw [informedPnL_def, integral_cond_setOf_eq]
  simp_rw [M.toReal_pmf_mk]
  simp only [one_div, mul_ite, traderPnL_mk, GlostenMilgromMarket.assetValue_mk, ite_mul,
    Finset.sum_ite_irrel, sum_tradeDirection, Finset.sum_const_zero, ↓reduceIte, reduceCtorEq,
    Finset.sum_ite_eq', Finset.mem_univ, sum_assetState, mul_one, mul_zero, zero_mul,
    add_zero, zero_add]
  rw [hcollapse, askPrice_asymmetric_eq, bidPrice_asymmetric_eq, M.valueRange_def, hprod]
  have hterm1 : M.priorHigh * (M.highValue -
      (M.highValue * M.priorHigh * (1 + M.signalAttenuation) +
        M.lowValue * (1 - M.priorHigh) * (1 - M.signalAttenuation)) /
        (1 + M.signalAttenuation * (2 * M.priorHigh - 1))) =
      M.priorHigh * (M.highValue * (1 + M.signalAttenuation * (2 * M.priorHigh - 1)) -
        (M.highValue * M.priorHigh * (1 + M.signalAttenuation) +
          M.lowValue * (1 - M.priorHigh) * (1 - M.signalAttenuation))) /
        (1 + M.signalAttenuation * (2 * M.priorHigh - 1)) := by
    rw [sub_div' h1, mul_div_assoc]
  have hterm2 : (1 - M.priorHigh) *
      ((M.highValue * M.priorHigh * (1 - M.signalAttenuation) +
        M.lowValue * (1 - M.priorHigh) * (1 + M.signalAttenuation)) /
        (1 - M.signalAttenuation * (2 * M.priorHigh - 1)) - M.lowValue) =
      (1 - M.priorHigh) *
        ((M.highValue * M.priorHigh * (1 - M.signalAttenuation) +
          M.lowValue * (1 - M.priorHigh) * (1 + M.signalAttenuation)) -
          (1 - M.signalAttenuation * (2 * M.priorHigh - 1)) * M.lowValue) /
        (1 - M.signalAttenuation * (2 * M.priorHigh - 1)) := by
    rw [div_sub' h2, mul_div_assoc]
  rw [hterm1, hterm2, div_add_div _ _ h1 h2]
  congr 1
  ring

/-- General-prior (`π ∈ (0, 1)`) expected per-trade P&L of a noise trader in terms of `spread M`. -/
theorem noisePnL_asymmetric_eq (M : GlostenMilgromMarket) :
    noisePnL M = -spread M / 2 := by
  have hmu : 1 - M.informedFrac ≠ 0 := sub_ne_zero.mpr M.informedFrac_lt_one.ne'
  rw [noisePnL_def, integral_cond_setOf_eq]
  simp_rw [M.toReal_pmf_mk]
  simp [sum_assetState, sum_tradeDirection, spread_def]
  field_simp [hmu]
  ring

/-- General-prior (`π ∈ (0, 1)`) closed-form expected per-trade P&L of a noise trader. -/
theorem noisePnL_asymmetric_closed_eq (M : GlostenMilgromMarket) :
    noisePnL M =
      -2 * M.signalAttenuation * M.priorHigh * (1 - M.priorHigh) * M.valueRange /
        (1 - M.signalAttenuation ^ 2 * (2 * M.priorHigh - 1) ^ 2) := by
  rw [noisePnL_asymmetric_eq, spread_asymmetric_eq]; ring

/-- Three-agent expected P&L conservation `μ π_I + (1 - μ) π_N + π_M = 0` for any prior
`π ∈ (0, 1)`. -/
theorem welfare_zero_sum_general (M : GlostenMilgromMarket) :
    M.informedFrac * informedPnL M + (1 - M.informedFrac) * noisePnL M + mmPnLMean M = 0 := by
  have hmu0 : M.informedFrac ≠ 0 := M.informedFrac_pos.ne'
  have hmu1 : 1 - M.informedFrac ≠ 0 := sub_ne_zero.mpr M.informedFrac_lt_one.ne'
  have hI : M.informedFrac * informedPnL M =
      ∑ ω : TradeOutcome, if ω.trader = .informed then (M.pmf ω).toReal * traderPnL M ω else 0 := by
    rw [informedPnL_def, M.measure_def, integral_cond_toMeasure_fintype]
    simp only [Set.mem_ofPred_eq]
    have hden : (∑ ω : TradeOutcome, if ω.trader = .informed then (M.pmf ω).toReal else 0) =
        M.informedFrac := by
      rw [sum_tradeOutcome]; simp_rw [M.toReal_pmf_mk]
      simp [sum_assetState, sum_tradeDirection]; ring
    rw [hden, mul_div_cancel₀ _ hmu0]
  have hN : (1 - M.informedFrac) * noisePnL M =
      ∑ ω : TradeOutcome,
        if ω.trader = .uninformed then (M.pmf ω).toReal * traderPnL M ω else 0 := by
    rw [noisePnL_def, M.measure_def, integral_cond_toMeasure_fintype]
    simp only [Set.mem_ofPred_eq]
    have hden : (∑ ω : TradeOutcome, if ω.trader = .uninformed then (M.pmf ω).toReal else 0) =
        1 - M.informedFrac := by
      rw [sum_tradeOutcome]; simp_rw [M.toReal_pmf_mk]
      simp [sum_assetState, sum_tradeDirection]; ring
    rw [hden, mul_div_cancel₀ _ hmu1]
  have hM : mmPnLMean M = ∑ ω : TradeOutcome, (M.pmf ω).toReal * mmPnL M ω := by
    rw [mmPnLMean_def, M.measure_def, integral_toMeasure_fintype]
  rw [hI, hN, hM, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun ω _ ↦ ?_
  cases ω.trader <;> simp only [↓reduceIte, zero_add, add_zero, reduceCtorEq] <;>
    linear_combination (M.pmf ω).toReal * traderPnL_add_mmPnL M ω

/-- General-prior (`π ∈ (0, 1)`) closed-form expected per-trade P&L of the market maker. -/
theorem mmPnLMean_asymmetric_eq (M : GlostenMilgromMarket) :
    mmPnLMean M =
      -4 * M.informedFrac * M.flipProb * M.priorHigh * (1 - M.priorHigh) * M.valueRange /
        (1 - M.signalAttenuation ^ 2 * (2 * M.priorHigh - 1) ^ 2) := by
  have hden : 1 - M.signalAttenuation ^ 2 * (2 * M.priorHigh - 1) ^ 2 ≠ 0 :=
    (one_sub_signalAttenuation_sq_mul_pos M).ne'
  have hsum := welfare_zero_sum_general M
  rw [informedPnL_asymmetric_eq, noisePnL_asymmetric_closed_eq] at hsum
  have hmm : mmPnLMean M =
      -(M.informedFrac *
        (2 * M.priorHigh * (1 - M.priorHigh) * (1 - M.signalAttenuation) * M.valueRange /
          (1 - M.signalAttenuation ^ 2 * (2 * M.priorHigh - 1) ^ 2)) +
        (1 - M.informedFrac) *
          (-2 * M.signalAttenuation * M.priorHigh * (1 - M.priorHigh) * M.valueRange /
            (1 - M.signalAttenuation ^ 2 * (2 * M.priorHigh - 1) ^ 2))) := by
    linarith
  rw [hmm, M.signalAttenuation_def]
  have hden' : 1 - (M.informedFrac * (1 - 2 * M.flipProb)) ^ 2 * (2 * M.priorHigh - 1) ^ 2 ≠ 0 := by
    rwa [← M.signalAttenuation_def]
  field_simp [hden']
  ring

/-- Symmetric-prior (`π = 1 / 2`) informed-trader expected P&L:
`π_I = (1 - μ(1 - 2η)) / 2 * Δ`. -/
theorem informedPnL_eq (M : GlostenMilgromMarket) [IsSymmetricMarket M] :
    informedPnL M = (1 - M.informedFrac * (1 - 2 * M.flipProb)) / 2 * M.valueRange := by
  rw [informedPnL_asymmetric_eq, priorHigh_eq_of_isSymmetricMarket, M.signalAttenuation_def]
  ring

/-- Symmetric-prior (`π = 1 / 2`) noise-trader expected P&L:
`π_N = -μ(1 - 2η) / 2 * Δ`. -/
theorem noisePnL_eq (M : GlostenMilgromMarket) [IsSymmetricMarket M] :
    noisePnL M = -(M.informedFrac * (1 - 2 * M.flipProb)) / 2 * M.valueRange := by
  rw [noisePnL_asymmetric_eq, spread_eq]; ring

/-- Symmetric-prior (`π = 1 / 2`) market-maker expected P&L: `π_M = -μ η Δ`. -/
theorem mmPnLMean_eq (M : GlostenMilgromMarket) [IsSymmetricMarket M] :
    mmPnLMean M = -M.informedFrac * M.flipProb * M.valueRange := by
  rw [mmPnLMean_asymmetric_eq, priorHigh_eq_of_isSymmetricMarket, M.signalAttenuation_def]
  ring

/-- Symmetric-prior three-agent welfare decomposition `μ π_I + (1 - μ) π_N + π_M = 0`. -/
theorem welfare_zero_sum (M : GlostenMilgromMarket) [IsSymmetricMarket M] :
    M.informedFrac * informedPnL M + (1 - M.informedFrac) * noisePnL M + mmPnLMean M = 0 := by
  rw [informedPnL_eq, noisePnL_eq, mmPnLMean_eq]; ring

/-! ### Privacy subsidy and protocol break-even fee condition -/

/-- Per-trade privacy subsidy `|π_M^{GM}|` borne by the market maker / liquidity pool. -/
@[expose] def privacySubsidy (M : GlostenMilgromMarket) : ℝ := |mmPnLMean M|

/-- Definitional unfolding of `privacySubsidy`. -/
lemma privacySubsidy_def (M : GlostenMilgromMarket) : privacySubsidy M = |mmPnLMean M| := rfl

/-- The privacy subsidy is always nonnegative. -/
theorem privacySubsidy_nonneg (M : GlostenMilgromMarket) : 0 ≤ privacySubsidy M :=
  abs_nonneg _

/-- Under a symmetric prior (`π = 1 / 2`), the privacy subsidy equals `μ η Δ`. -/
theorem privacySubsidy_eq (M : GlostenMilgromMarket) [IsSymmetricMarket M] :
    privacySubsidy M = M.informedFrac * M.flipProb * M.valueRange := by
  rw [privacySubsidy_def, mmPnLMean_eq]
  have hnonneg : 0 ≤ M.informedFrac * M.flipProb * M.valueRange :=
    mul_nonneg (mul_nonneg M.informedFrac_pos.le M.flipProb_nonneg) M.valueRange_pos.le
  have hneg : -M.informedFrac * M.flipProb * M.valueRange =
      -(M.informedFrac * M.flipProb * M.valueRange) := by ring
  rw [hneg, abs_neg, abs_of_nonneg hnonneg]

/-- Under a symmetric prior, the privacy subsidy vanishes if and only if `η = 0`. -/
theorem privacySubsidy_eq_zero_iff (M : GlostenMilgromMarket) [IsSymmetricMarket M] :
    privacySubsidy M = 0 ↔ M.flipProb = 0 := by
  rw [privacySubsidy_eq, mul_eq_zero, mul_eq_zero]
  simp [M.informedFrac_pos.ne', M.valueRange_pos.ne']

/-- Under a symmetric prior, a flat per-trade fee `fee` yields nonnegative expected protocol P&L
`π_M + fee ≥ 0` if and only if `fee ≥ μ η Δ`. -/
theorem mm_breakEven_iff (M : GlostenMilgromMarket) [IsSymmetricMarket M] (fee : ℝ) :
    0 ≤ mmPnLMean M + fee ↔ M.informedFrac * M.flipProb * M.valueRange ≤ fee := by
  rw [mmPnLMean_eq]; constructor <;> intro h <;> linarith

/-- Exact trade-off conservation between the equilibrium spread and twice the privacy subsidy:
`spread M + 2 * privacySubsidy M = μ Δ`. -/
theorem spread_add_two_mul_privacySubsidy (M : GlostenMilgromMarket) [IsSymmetricMarket M] :
    spread M + 2 * privacySubsidy M = M.informedFrac * M.valueRange := by
  rw [spread_eq, privacySubsidy_eq]; ring

/-! ### Comparative statics and gross-versus-net-of-fees welfare neutrality -/

private lemma hasDerivAt_one_sub_two_mul (η : ℝ) :
    HasDerivAt (fun x : ℝ ↦ 1 - 2 * x) (-2) η := by
  have h : HasDerivAt (fun x : ℝ ↦ 1 - 2 * x) (0 - 2 * 1) η :=
    (hasDerivAt_const η (1 : ℝ)).sub ((hasDerivAt_id η).const_mul (2 : ℝ))
  simpa using h

/-- Derivative of the privacy subsidy `μ ↦ μ η Δ` with respect to the informed fraction `μ`. -/
theorem hasDerivAt_privacySubsidy_informedFrac (Δ η μ : ℝ) :
    HasDerivAt (fun x ↦ x * η * Δ) (η * Δ) μ := by
  simpa [mul_assoc] using ((hasDerivAt_id μ).mul_const η).mul_const Δ

/-- Derivative of the privacy subsidy `η ↦ μ η Δ` with respect to the flip probability `η`. -/
theorem hasDerivAt_privacySubsidy_flipProb (Δ μ η : ℝ) :
    HasDerivAt (fun x ↦ μ * x * Δ) (μ * Δ) η := by
  simpa [mul_assoc] using ((hasDerivAt_id η).const_mul μ).mul_const Δ

/-- Derivative of the symmetric equilibrium spread `η ↦ μ(1 - 2η)Δ` with respect to `η`. -/
theorem hasDerivAt_spread_flipProb (Δ μ η : ℝ) :
    HasDerivAt (fun x ↦ μ * (1 - 2 * x) * Δ) (-2 * μ * Δ) η := by
  have h2 : HasDerivAt (fun x ↦ μ * (1 - 2 * x) * Δ) (μ * (-2) * Δ) η :=
    ((hasDerivAt_one_sub_two_mul η).const_mul μ).mul_const Δ
  convert h2 using 1; ring

/-- The symmetric equilibrium spread is strictly decreasing in `η ∈ [0, 1 / 2]` whenever `μ > 0`
and `Δ > 0`. -/
theorem strictAntiOn_spread_flipProb {Δ μ : ℝ} (hΔ : 0 < Δ) (hμ : 0 < μ) :
    StrictAntiOn (fun η ↦ μ * (1 - 2 * η) * Δ) (Icc 0 (1 / 2)) := by
  intro η₁ _ η₂ _ hlt
  have hpos : 0 < μ * Δ := mul_pos hμ hΔ
  nlinarith

/-- The privacy subsidy is strictly increasing in `η ∈ [0, 1 / 2]` whenever `μ > 0` and
`Δ > 0`. -/
theorem strictMonoOn_privacySubsidy_flipProb {Δ μ : ℝ} (hΔ : 0 < Δ) (hμ : 0 < μ) :
    StrictMonoOn (fun η ↦ μ * η * Δ) (Icc 0 (1 / 2)) := by
  intro η₁ _ η₂ _ hlt
  have hpos : 0 < μ * Δ := mul_pos hμ hΔ
  nlinarith

/-- Derivative of the informed trader's expected P&L `η ↦ (1 - μ(1 - 2η)) / 2 * Δ` with respect
to `η`. -/
theorem hasDerivAt_informedPnL_flipProb (Δ μ η : ℝ) :
    HasDerivAt (fun x ↦ (1 - μ * (1 - 2 * x)) / 2 * Δ) (μ * Δ) η := by
  have h2 : HasDerivAt (fun x ↦ (1 - μ * (1 - 2 * x)) / 2 * Δ)
      ((0 - μ * (-2)) / 2 * Δ) η :=
    (((hasDerivAt_const η (1 : ℝ)).sub
      ((hasDerivAt_one_sub_two_mul η).const_mul μ)).div_const 2).mul_const Δ
  convert h2 using 1; ring

/-- The informed trader's expected P&L is strictly increasing in `η ∈ [0, 1 / 2]` whenever `μ > 0`
and `Δ > 0`. -/
theorem strictMonoOn_informedPnL_flipProb {Δ μ : ℝ} (hΔ : 0 < Δ) (hμ : 0 < μ) :
    StrictMonoOn (fun η ↦ (1 - μ * (1 - 2 * η)) / 2 * Δ) (Icc 0 (1 / 2)) := by
  intro η₁ _ η₂ _ hlt
  have hpos : 0 < μ * Δ := mul_pos hμ hΔ
  nlinarith

/-- Derivative of the noise trader's expected P&L `η ↦ -μ(1 - 2η) / 2 * Δ` with respect to `η`.
-/
theorem hasDerivAt_noisePnL_flipProb (Δ μ η : ℝ) :
    HasDerivAt (fun x ↦ -(μ * (1 - 2 * x)) / 2 * Δ) (μ * Δ) η := by
  have h2 : HasDerivAt (fun x ↦ -(μ * (1 - 2 * x)) / 2 * Δ)
      ((-(μ * (-2))) / 2 * Δ) η :=
    ((((hasDerivAt_one_sub_two_mul η).const_mul μ).neg).div_const 2).mul_const Δ
  convert h2 using 1; ring

/-- The noise trader's expected P&L is strictly increasing in `η ∈ [0, 1 / 2]` (equivalently, the
noise trader's expected loss is strictly decreasing in `η`) whenever `μ > 0` and `Δ > 0`. -/
theorem strictMonoOn_noisePnL_flipProb {Δ μ : ℝ} (hΔ : 0 < Δ) (hμ : 0 < μ) :
    StrictMonoOn (fun η ↦ -(μ * (1 - 2 * η)) / 2 * Δ) (Icc 0 (1 / 2)) := by
  intro η₁ _ η₂ _ hlt
  have hpos : 0 < μ * Δ := mul_pos hμ hΔ
  nlinarith

/-- Relative to the zero-privacy benchmark `M₀` (`η = 0`), an informed trader's gross per-trade
gain equals the privacy subsidy `μ η Δ`. -/
theorem informedPnL_sub_zero_limit (M M₀ : GlostenMilgromMarket)
    [IsSymmetricMarket M] [IsSymmetricMarket M₀]
    (hvL : M₀.lowValue = M.lowValue) (hvH : M₀.highValue = M.highValue)
    (hμ : M₀.informedFrac = M.informedFrac) (hη0 : M₀.flipProb = 0) :
    informedPnL M - informedPnL M₀ = privacySubsidy M := by
  have hΔ : M₀.valueRange = M.valueRange := by rw [M₀.valueRange_def, M.valueRange_def, hvL, hvH]
  rw [informedPnL_eq M, informedPnL_eq M₀, privacySubsidy_eq M, hΔ, hμ, hη0]; ring

/-- Relative to the zero-privacy benchmark `M₀` (`η = 0`), a noise trader's gross per-trade
gain equals the privacy subsidy `μ η Δ`. -/
theorem noisePnL_sub_zero_limit (M M₀ : GlostenMilgromMarket)
    [IsSymmetricMarket M] [IsSymmetricMarket M₀]
    (hvL : M₀.lowValue = M.lowValue) (hvH : M₀.highValue = M.highValue)
    (hμ : M₀.informedFrac = M.informedFrac) (hη0 : M₀.flipProb = 0) :
    noisePnL M - noisePnL M₀ = privacySubsidy M := by
  have hΔ : M₀.valueRange = M.valueRange := by rw [M₀.valueRange_def, M.valueRange_def, hvL, hvH]
  rw [noisePnL_eq M, noisePnL_eq M₀, privacySubsidy_eq M, hΔ, hμ, hη0]; ring

/-- Net of the break-even per-trade fee `f = privacySubsidy M`, the informed trader's expected
P&L equals the classical zero-privacy level `(1 - μ) / 2 * Δ`. -/
theorem informedPnL_net_breakEven_fee (M : GlostenMilgromMarket) [IsSymmetricMarket M] :
    informedPnL M - privacySubsidy M = (1 - M.informedFrac) / 2 * M.valueRange := by
  rw [informedPnL_eq, privacySubsidy_eq]; ring

/-- Net of the break-even per-trade fee `f = privacySubsidy M`, the noise trader's expected P&L
equals the classical zero-privacy level `-μ / 2 * Δ`. -/
theorem noisePnL_net_breakEven_fee (M : GlostenMilgromMarket) [IsSymmetricMarket M] :
    noisePnL M - privacySubsidy M = -M.informedFrac / 2 * M.valueRange := by
  rw [noisePnL_eq, privacySubsidy_eq]; ring

/-- Collecting the break-even per-trade fee `f = privacySubsidy M` restores the market maker's
expected P&L to zero. -/
theorem mmPnLMean_net_breakEven_fee (M : GlostenMilgromMarket) [IsSymmetricMarket M] :
    mmPnLMean M + privacySubsidy M = 0 := by
  rw [mmPnLMean_eq, privacySubsidy_eq]; ring

/-- Under a flat per-trade fee `fee`, an informed trader achieves strictly positive net expected
profit if and only if `fee < (1 - μ(1 - 2η)) / 2 * Δ`. -/
theorem informed_net_fee_positive_iff (M : GlostenMilgromMarket) [IsSymmetricMarket M] (fee : ℝ) :
    0 < informedPnL M - fee ↔
      fee < (1 - M.informedFrac * (1 - 2 * M.flipProb)) / 2 * M.valueRange := by
  rw [informedPnL_eq]; constructor <;> intro h <;> linarith

end

end Papers.arxiv_2605_19742
