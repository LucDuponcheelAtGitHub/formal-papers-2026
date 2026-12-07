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

public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProbabilityMassFunction.Monad
public import TauCeti.Probability.ProbabilityMassFunction.Finite

import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Glosten-Milgrom Market under Flip-Noise Direction Observation

This module formalizes the single-round Glosten--Milgrom sequential trading model in which the
market maker observes the arriving trade direction through a binary symmetric flip channel with
crossover probability $\eta \in [0, 1/2]$ and posts committed Bayesian quotes conditional on the
noisy direction signal.

## Main declarations

- Sample space: `Papers.arxiv_2605_19742.AssetState`, `Papers.arxiv_2605_19742.TraderType`,
  `Papers.arxiv_2605_19742.TradeDirection`, `Papers.arxiv_2605_19742.TradeDirection.opposite`,
  `Papers.arxiv_2605_19742.TradeDirection.toBoolEquiv`, `Papers.arxiv_2605_19742.TradeOutcome`.
- Finite-PMF conditional API: `Papers.arxiv_2605_19742.measureReal_toMeasure_fintype`,
  `Papers.arxiv_2605_19742.integral_toMeasure_fintype`,
  `Papers.arxiv_2605_19742.measureReal_cond_toMeasure_fintype`,
  `Papers.arxiv_2605_19742.integral_cond_toMeasure_fintype`.
- Generative law: `Papers.arxiv_2605_19742.priorStatePMF`,
  `Papers.arxiv_2605_19742.traderArrivalPMF`, `Papers.arxiv_2605_19742.trueDirectionKernel`,
  `Papers.arxiv_2605_19742.flipChannel`, `Papers.arxiv_2605_19742.tradeOutcomePMF`,
  `Papers.arxiv_2605_19742.tradeOutcomeMeasure`.
- Market and equilibrium spread: `Papers.arxiv_2605_19742.GlostenMilgromMarket`,
  `Papers.arxiv_2605_19742.IsSymmetricMarket`,
  `Papers.arxiv_2605_19742.GlostenMilgromMarket.symmetric`, `Papers.arxiv_2605_19742.askPrice`,
  `Papers.arxiv_2605_19742.bidPrice`, `Papers.arxiv_2605_19742.spread`,
  `Papers.arxiv_2605_19742.askPrice_asymmetric_eq`,
  `Papers.arxiv_2605_19742.bidPrice_asymmetric_eq`,
  `Papers.arxiv_2605_19742.spread_asymmetric_eq`, `Papers.arxiv_2605_19742.askPrice_eq`,
  `Papers.arxiv_2605_19742.bidPrice_eq`, `Papers.arxiv_2605_19742.spread_eq`,
  `Papers.arxiv_2605_19742.bidPrice_gt_lowValue`,
  `Papers.arxiv_2605_19742.askPrice_lt_highValue`,
  `Papers.arxiv_2605_19742.bidPrice_le_askPrice`,
  `Papers.arxiv_2605_19742.informed_buy_strictly_optimal_high`,
  `Papers.arxiv_2605_19742.informed_sell_strictly_optimal_low`,
  `Papers.arxiv_2605_19742.spread_flipProb_zero`,
  `Papers.arxiv_2605_19742.spread_flipProb_half`,
  `Papers.arxiv_2605_19742.askPrice_flipProb_half`,
  `Papers.arxiv_2605_19742.bidPrice_flipProb_half`,
  `Papers.arxiv_2605_19742.obsDir_indep_assetState_of_flipProb_half`,
  `Papers.arxiv_2605_19742.competitiveAsk`, `Papers.arxiv_2605_19742.competitiveBid`,
  `Papers.arxiv_2605_19742.competitiveSpread`, `Papers.arxiv_2605_19742.competitiveAsk_eq`,
  `Papers.arxiv_2605_19742.competitiveBid_eq`, `Papers.arxiv_2605_19742.competitiveSpread_eq`,
  `Papers.arxiv_2605_19742.integral_obsDir_buy_sub_eq_zero_iff`,
  `Papers.arxiv_2605_19742.integral_obsDir_sell_sub_eq_zero_iff`.

## Source correspondence

From `main.tex` (`arXiv:2605.19742v4`):
- : `AssetState`, `TraderType`, `TradeDirection`, `TradeOutcome`,
  `priorStatePMF`, `traderArrivalPMF`, `trueDirectionKernel`, `flipChannel`, `tradeOutcomePMF`,
  `tradeOutcomeMeasure`, `GlostenMilgromMarket`, `IsSymmetricMarket`, `askPrice`, `bidPrice`,
  `spread`.
- , : `prob_trueDir_buy_given_high`,
  `prob_trueDir_buy_given_low`, `prob_obsDir_buy_given_high`, `prob_obsDir_buy_given_low`,
  `prob_obsDir_buy_asymmetric`, `prob_obsDir_sell_asymmetric`, `prob_obsDir_buy_symmetric`,
  `prob_obsDir_sell_symmetric`, `prob_high_given_obsDir_buy_symmetric`,
  `prob_high_given_obsDir_sell_symmetric`, `askPrice_asymmetric_eq`, `bidPrice_asymmetric_eq`,
  `spread_asymmetric_eq`, `askPrice_eq`, `bidPrice_eq`, `spread_eq`, `bidPrice_gt_lowValue`,
  `askPrice_lt_highValue`, `bidPrice_le_askPrice`, `informed_buy_strictly_optimal_high`,
  `informed_sell_strictly_optimal_low`.
- : `spread_flipProb_zero`, `spread_flipProb_half`, `askPrice_flipProb_half`,
  `bidPrice_flipProb_half`, `obsDir_indep_assetState_of_flipProb_half`.
- : `competitiveAsk`, `competitiveBid`, `competitiveSpread`,
  `competitiveAsk_eq`, `competitiveBid_eq`, `competitiveSpread_eq`,
  `integral_obsDir_buy_sub_eq_zero_iff`, `integral_obsDir_sell_sub_eq_zero_iff`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2605_19742

/-! ### Discrete sample space and finite-sum decompositions -/

/-- Terminal fundamental value state of the risky asset (`high` or `low`). -/
inductive AssetState : Type | high | low deriving DecidableEq

/-- Canonical equivalence between `AssetState` and `Bool` (`high ↦ true`, `low ↦ false`). -/
def AssetState.toBoolEquiv : AssetState ≃ Bool :=
  { toFun := fun | .high => true | .low => false, invFun := fun | true => .high | false => .low,
    left_inv := fun v ↦ by cases v <;> rfl, right_inv := fun b ↦ by cases b <;> rfl }

/-- Evaluating `AssetState.toBoolEquiv` at `.high` gives `true`. -/
@[simp, grind =] theorem AssetState.toBoolEquiv_high : AssetState.toBoolEquiv .high = true := rfl

/-- Evaluating `AssetState.toBoolEquiv` at `.low` gives `false`. -/
@[simp, grind =] theorem AssetState.toBoolEquiv_low : AssetState.toBoolEquiv .low = false := rfl

instance : Fintype AssetState := Fintype.ofEquiv Bool AssetState.toBoolEquiv.symm
instance : MeasurableSpace AssetState := ⊤
instance : MeasurableSingletonClass AssetState := ⟨fun _ ↦ trivial⟩
instance : Nonempty AssetState := ⟨.high⟩
instance : Nontrivial AssetState := ⟨⟨.high, .low, by decide⟩⟩

/-- Finite sum over `AssetState` expands into `.high` and `.low` terms. -/
theorem sum_assetState {M : Type*} [AddCommMonoid M] (f : AssetState → M) :
    (∑ v : AssetState, f v) = f .high + f .low :=
  (Fintype.sum_equiv AssetState.toBoolEquiv f (fun b ↦ f (AssetState.toBoolEquiv.symm b))
    (fun v ↦ by simp)).trans (Fintype.sum_bool _)

/-- Arrival type of the single trader in a trading round (`informed` or `uninformed`). -/
inductive TraderType : Type | informed | uninformed deriving DecidableEq

/-- Canonical equivalence between `TraderType` and `Bool`. -/
def TraderType.toBoolEquiv : TraderType ≃ Bool :=
  { toFun := fun | .informed => true | .uninformed => false,
    invFun := fun | true => .informed | false => .uninformed,
    left_inv := fun k ↦ by cases k <;> rfl, right_inv := fun b ↦ by cases b <;> rfl }

/-- Evaluating `TraderType.toBoolEquiv` at `.informed` gives `true`. -/
@[simp, grind =]
theorem TraderType.toBoolEquiv_informed : TraderType.toBoolEquiv .informed = true := rfl

/-- Evaluating `TraderType.toBoolEquiv` at `.uninformed` gives `false`. -/
@[simp, grind =]
theorem TraderType.toBoolEquiv_uninformed : TraderType.toBoolEquiv .uninformed = false := rfl

instance : Fintype TraderType := Fintype.ofEquiv Bool TraderType.toBoolEquiv.symm
instance : MeasurableSpace TraderType := ⊤
instance : MeasurableSingletonClass TraderType := ⟨fun _ ↦ trivial⟩
instance : Nonempty TraderType := ⟨.informed⟩
instance : Nontrivial TraderType := ⟨⟨.informed, .uninformed, by decide⟩⟩

/-- Finite sum over `TraderType` expands into `.informed` and `.uninformed` terms. -/
theorem sum_traderType {M : Type*} [AddCommMonoid M] (f : TraderType → M) :
    (∑ k : TraderType, f k) = f .informed + f .uninformed :=
  (Fintype.sum_equiv TraderType.toBoolEquiv f (fun b ↦ f (TraderType.toBoolEquiv.symm b))
    (fun k ↦ by simp)).trans (Fintype.sum_bool _)

/-- Trade direction (`buy` or `sell`). -/
inductive TradeDirection : Type | buy | sell deriving DecidableEq

/-- Opposite trade direction (`buy ↦ sell`, `sell ↦ buy`). -/
def TradeDirection.opposite : TradeDirection → TradeDirection
  | .buy => .sell | .sell => .buy

/-- Definitional unfolding of `TradeDirection.opposite`. -/
lemma TradeDirection.opposite_def (d : TradeDirection) :
    d.opposite = match d with | .buy => .sell | .sell => .buy := by cases d <;> rfl

/-- The opposite of `.buy` is `.sell`. -/
@[simp, grind =] theorem TradeDirection.opposite_buy : TradeDirection.buy.opposite = .sell := rfl

/-- The opposite of `.sell` is `.buy`. -/
@[simp, grind =] theorem TradeDirection.opposite_sell : TradeDirection.sell.opposite = .buy := rfl

/-- Applying `TradeDirection.opposite` twice returns the original direction. -/
@[simp, grind =] theorem TradeDirection.opposite_opposite (d : TradeDirection) :
    d.opposite.opposite = d := by cases d <;> rfl

/-- Every trade direction differs from its opposite. -/
theorem TradeDirection.opposite_ne_self (d : TradeDirection) : d.opposite ≠ d := by
  cases d <;> decide

/-- Canonical equivalence between `TradeDirection` and `Bool` (`buy ↦ true`, `sell ↦ false`). -/
def TradeDirection.toBoolEquiv : TradeDirection ≃ Bool :=
  { toFun := fun | .buy => true | .sell => false, invFun := fun | true => .buy | false => .sell,
    left_inv := fun d ↦ by cases d <;> rfl, right_inv := fun b ↦ by cases b <;> rfl }

/-- Evaluating `TradeDirection.toBoolEquiv` at `.buy` gives `true`. -/
@[simp, grind =]
theorem TradeDirection.toBoolEquiv_buy : TradeDirection.toBoolEquiv .buy = true := rfl

/-- Evaluating `TradeDirection.toBoolEquiv` at `.sell` gives `false`. -/
@[simp, grind =]
theorem TradeDirection.toBoolEquiv_sell : TradeDirection.toBoolEquiv .sell = false := rfl

/-- Evaluating `TradeDirection.toBoolEquiv.symm` at `true` gives `.buy`. -/
@[simp, grind =]
theorem TradeDirection.toBoolEquiv_symm_true : TradeDirection.toBoolEquiv.symm true = .buy := rfl

/-- Evaluating `TradeDirection.toBoolEquiv.symm` at `false` gives `.sell`. -/
@[simp, grind =]
theorem TradeDirection.toBoolEquiv_symm_false :
    TradeDirection.toBoolEquiv.symm false = .sell := rfl

/-- `TradeDirection.toBoolEquiv` intertwines `TradeDirection.opposite` with Boolean negation. -/
theorem TradeDirection.toBoolEquiv_opposite (d : TradeDirection) :
    TradeDirection.toBoolEquiv d.opposite = !(TradeDirection.toBoolEquiv d) := by cases d <;> rfl

instance : Fintype TradeDirection := Fintype.ofEquiv Bool TradeDirection.toBoolEquiv.symm
instance : MeasurableSpace TradeDirection := ⊤
instance : MeasurableSingletonClass TradeDirection := ⟨fun _ ↦ trivial⟩
instance : Nonempty TradeDirection := ⟨.buy⟩
instance : Nontrivial TradeDirection := ⟨⟨.buy, .sell, by decide⟩⟩

/-- Finite sum over `TradeDirection` expands into `.buy` and `.sell` terms. -/
theorem sum_tradeDirection {M : Type*} [AddCommMonoid M] (f : TradeDirection → M) :
    (∑ d : TradeDirection, f d) = f .buy + f .sell :=
  (Fintype.sum_equiv TradeDirection.toBoolEquiv f
    (fun b ↦ f (TradeDirection.toBoolEquiv.symm b)) (fun d ↦ by simp)).trans (Fintype.sum_bool _)

/-- Complete elementary outcome of a single Glosten--Milgrom trading round. -/
@[ext]
structure TradeOutcome where
  /-- True terminal value state of the risky asset. -/
  state : AssetState
  /-- Type of the arriving trader (informed or uninformed). -/
  trader : TraderType
  /-- Actual trade direction chosen by the arriving trader. -/
  trueDir : TradeDirection
  /-- Noisy trade direction observed by the market maker. -/
  obsDir : TradeDirection
  deriving DecidableEq

/-- Canonical equivalence between `TradeOutcome` and the four-fold product of its fields. -/
def TradeOutcome.toProdEquiv :
    TradeOutcome ≃ AssetState × TraderType × TradeDirection × TradeDirection :=
  { toFun := fun ω ↦ (ω.state, ω.trader, ω.trueDir, ω.obsDir),
    invFun := fun x ↦ ⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩,
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

instance : Fintype TradeOutcome := Fintype.ofEquiv _ TradeOutcome.toProdEquiv.symm
instance : MeasurableSpace TradeOutcome := ⊤
instance : MeasurableSingletonClass TradeOutcome := ⟨fun _ ↦ trivial⟩
instance : Nonempty TradeOutcome := ⟨⟨.high, .informed, .buy, .buy⟩⟩
instance : Nontrivial TradeOutcome :=
  ⟨⟨⟨.high, .informed, .buy, .buy⟩, ⟨.low, .informed, .sell, .sell⟩, by decide⟩⟩

/-- Finite sum over `TradeOutcome` decomposes into nested sums over the four coordinates. -/
theorem sum_tradeOutcome {M : Type*} [AddCommMonoid M] (f : TradeOutcome → M) :
    (∑ ω : TradeOutcome, f ω) =
      ∑ v : AssetState, ∑ k : TraderType, ∑ d : TradeDirection, ∑ dtilde : TradeDirection,
        f ⟨v, k, d, dtilde⟩ := by
  rw [Fintype.sum_equiv TradeOutcome.toProdEquiv f
    (fun x ↦ f ⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩) (fun ω ↦ rfl)]; simp only [Fintype.sum_prod_type]

noncomputable section

/-! ### Finite-PMF conditional probability and conditional expectation API -/

section FinitePMFAPI

variable {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]

/-- Real-valued measure of a decidable event `s` under `p.toMeasure` on a finite type. -/
theorem measureReal_toMeasure_fintype (p : PMF α) (s : Set α) [DecidablePred (· ∈ s)] :
    p.toMeasure.real s = ∑ x : α, if x ∈ s then (p x).toReal else 0 := by
  rw [Measure.real_def, PMF.toMeasure_apply_fintype,
    ENNReal.toReal_sum fun x _ ↦ by by_cases hx : x ∈ s <;> simp [hx, p.apply_ne_top]]
  refine Finset.sum_congr rfl fun x _ ↦ ?_; by_cases hx : x ∈ s <;> simp [hx]

/-- Bochner integral of a real-valued function against `p.toMeasure` on a finite type. -/
theorem integral_toMeasure_fintype (p : PMF α) (f : α → ℝ) :
    ∫ x, f x ∂p.toMeasure = ∑ x : α, (p x).toReal * f x := by
  simpa [smul_eq_mul] using PMF.integral_eq_sum p f

/-- Real-valued conditional probability `(p.toMeasure[|s]).real t` on a finite type. -/
theorem measureReal_cond_toMeasure_fintype (p : PMF α) (s t : Set α)
    [DecidablePred (· ∈ s)] [DecidablePred (· ∈ t)] :
    (p.toMeasure[|s]).real t =
      (∑ x : α, if x ∈ s ∧ x ∈ t then (p x).toReal else 0) /
        (∑ x : α, if x ∈ s then (p x).toReal else 0) := by
  rw [Measure.real_def, ProbabilityTheory.cond_apply (Set.toFinite s).measurableSet,
    ENNReal.toReal_mul, ENNReal.toReal_inv, inv_mul_eq_div, ← Measure.real_def,
    ← Measure.real_def, measureReal_toMeasure_fintype p (s ∩ t),
    measureReal_toMeasure_fintype p s]; rfl

/-- Real-valued conditional expectation `∫ x, f x ∂(p.toMeasure[|s])` on a finite type. -/
theorem integral_cond_toMeasure_fintype (p : PMF α) (s : Set α)
    [DecidablePred (· ∈ s)] (f : α → ℝ) :
    ∫ x, f x ∂(p.toMeasure[|s]) =
      (∑ x : α, if x ∈ s then (p x).toReal * f x else 0) /
        (∑ x : α, if x ∈ s then (p x).toReal else 0) := by
  rw [integral_fintype Integrable.of_finite, Finset.sum_div, ← measureReal_toMeasure_fintype p s]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [smul_eq_mul, Measure.real_def, ProbabilityTheory.cond_apply (Set.toFinite s).measurableSet,
    ENNReal.toReal_mul, ENNReal.toReal_inv, inv_mul_eq_div, ← Measure.real_def]
  by_cases hx : x ∈ s
  · rw [Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hx), Measure.real_def,
      PMF.toMeasure_apply_singleton p x (measurableSet_singleton x), Measure.real_def,
      PMF.toMeasure_apply_fintype]
    simp [hx, mul_div_right_comm]
  · rw [(Set.disjoint_singleton_right.mpr hx).inter_eq, measureReal_empty]; simp [hx]

end FinitePMFAPI

/-! ### Generative distributions, binary flip channel, and joint trade law -/

/-- Prior distribution on `AssetState` assigning probability `π` to `.high` and `1 - π` to `.low`.
-/
def priorStatePMF (π : ℝ) (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) : PMF AssetState := PMF.ofFintype
  (fun v ↦ ENNReal.ofReal (match v with | .high => π | .low => 1 - π))
  (by rw [sum_assetState, ← ENNReal.ofReal_add hπ0 (sub_nonneg.mpr hπ1),
    add_sub_cancel, ENNReal.ofReal_one])

/-- Definitional unfolding of `priorStatePMF`. -/
lemma priorStatePMF_def (π : ℝ) (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) :
    priorStatePMF π hπ0 hπ1 = PMF.ofFintype
      (fun v ↦ ENNReal.ofReal (match v with | .high => π | .low => 1 - π))
      (by rw [sum_assetState, ← ENNReal.ofReal_add hπ0 (sub_nonneg.mpr hπ1),
        add_sub_cancel, ENNReal.ofReal_one]) := rfl

/-- Prior probability mass of `.high`. -/
@[simp, grind =] theorem priorStatePMF_high (π : ℝ) (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) :
    priorStatePMF π hπ0 hπ1 .high = ENNReal.ofReal π := rfl

/-- Prior probability mass of `.low`. -/
@[simp, grind =] theorem priorStatePMF_low (π : ℝ) (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) :
    priorStatePMF π hπ0 hπ1 .low = ENNReal.ofReal (1 - π) := rfl

/-- Real-valued prior probability of `.high`. -/
@[grind =] theorem toReal_priorStatePMF_high (π : ℝ) (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) :
    (priorStatePMF π hπ0 hπ1 .high).toReal = π := ENNReal.toReal_ofReal hπ0

/-- Real-valued prior probability of `.low`. -/
@[grind =] theorem toReal_priorStatePMF_low (π : ℝ) (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) :
    (priorStatePMF π hπ0 hπ1 .low).toReal = 1 - π := ENNReal.toReal_ofReal (sub_nonneg.mpr hπ1)

/-- Trader-type arrival distribution assigning probability `μ` to `.informed` and `1 - μ` to
`.uninformed`. -/
def traderArrivalPMF (μ : ℝ) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) : PMF TraderType := PMF.ofFintype
  (fun k ↦ ENNReal.ofReal (match k with | .informed => μ | .uninformed => 1 - μ))
  (by rw [sum_traderType, ← ENNReal.ofReal_add hμ0 (sub_nonneg.mpr hμ1),
    add_sub_cancel, ENNReal.ofReal_one])

/-- Definitional unfolding of `traderArrivalPMF`. -/
lemma traderArrivalPMF_def (μ : ℝ) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) :
    traderArrivalPMF μ hμ0 hμ1 = PMF.ofFintype
      (fun k ↦ ENNReal.ofReal (match k with | .informed => μ | .uninformed => 1 - μ))
      (by rw [sum_traderType, ← ENNReal.ofReal_add hμ0 (sub_nonneg.mpr hμ1),
        add_sub_cancel, ENNReal.ofReal_one]) := rfl

/-- Arrival probability mass of `.informed`. -/
@[simp, grind =] theorem traderArrivalPMF_informed (μ : ℝ) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) :
    traderArrivalPMF μ hμ0 hμ1 .informed = ENNReal.ofReal μ := rfl

/-- Arrival probability mass of `.uninformed`. -/
@[simp, grind =] theorem traderArrivalPMF_uninformed (μ : ℝ) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) :
    traderArrivalPMF μ hμ0 hμ1 .uninformed = ENNReal.ofReal (1 - μ) := rfl

/-- Real-valued arrival probability of `.informed`. -/
@[grind =] theorem toReal_traderArrivalPMF_informed (μ : ℝ) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) :
    (traderArrivalPMF μ hμ0 hμ1 .informed).toReal = μ := ENNReal.toReal_ofReal hμ0

/-- Real-valued arrival probability of `.uninformed`. -/
@[grind =] theorem toReal_traderArrivalPMF_uninformed (μ : ℝ) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) :
    (traderArrivalPMF μ hμ0 hμ1 .uninformed).toReal = 1 - μ :=
  ENNReal.toReal_ofReal (sub_nonneg.mpr hμ1)

/-- Conditional distribution of the trader's true direction given asset state and trader type. -/
def trueDirectionKernel : AssetState → TraderType → PMF TradeDirection
  | .high, .informed => PMF.pure .buy
  | .low, .informed => PMF.pure .sell
  | _, .uninformed => PMF.uniformFintype TradeDirection

/-- Definitional unfolding of `trueDirectionKernel`. -/
lemma trueDirectionKernel_def (v : AssetState) (k : TraderType) :
    trueDirectionKernel v k = match v, k with
      | .high, .informed => PMF.pure .buy
      | .low, .informed => PMF.pure .sell
      | _, .uninformed => PMF.uniformFintype TradeDirection := by cases v <;> cases k <;> rfl

/-- An informed trader in state `.high` chooses `.buy` deterministically. -/
@[simp, grind =] theorem trueDirectionKernel_high_informed :
    trueDirectionKernel .high .informed = PMF.pure .buy := rfl

/-- An informed trader in state `.low` chooses `.sell` deterministically. -/
@[simp, grind =] theorem trueDirectionKernel_low_informed :
    trueDirectionKernel .low .informed = PMF.pure .sell := rfl

/-- An uninformed trader chooses uniformly over `TradeDirection` in every asset state. -/
@[simp, grind =] theorem trueDirectionKernel_uninformed (v : AssetState) :
    trueDirectionKernel v .uninformed = PMF.uniformFintype TradeDirection := by cases v <;> rfl

/-- Real-valued point mass of the uniform distribution on `TradeDirection`. -/
@[grind =] theorem toReal_uniformFintype_tradeDirection (d : TradeDirection) :
    (PMF.uniformFintype TradeDirection d).toReal = 1 / 2 := by
  have hcard : Fintype.card TradeDirection = 2 := by
    rw [Fintype.card_congr TradeDirection.toBoolEquiv, Fintype.card_bool]
  rw [PMF.uniformFintype_apply, hcard]; norm_num

/-- Binary symmetric flip channel on `TradeDirection` with crossover probability `η`, constructed
via `InformationTheory.binarySymmetricChannel` on `TradeDirection.toBoolEquiv`. -/
def flipChannel (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    InformationTheory.DiscreteChannel TradeDirection TradeDirection := fun d ↦
  (InformationTheory.binarySymmetricChannel η hη0 hη1 (TradeDirection.toBoolEquiv d)).map
    TradeDirection.toBoolEquiv.symm

/-- Definitional unfolding of `flipChannel`. -/
lemma flipChannel_def (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) : flipChannel η hη0 hη1 = fun d ↦
    (InformationTheory.binarySymmetricChannel η hη0 hη1 (TradeDirection.toBoolEquiv d)).map
      TradeDirection.toBoolEquiv.symm := rfl

/-- Pushing `flipChannel` forward along `TradeDirection.toBoolEquiv` recovers
`InformationTheory.binarySymmetricChannel`. -/
theorem map_toBoolEquiv_flipChannel (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (d : TradeDirection) :
    (flipChannel η hη0 hη1 d).map TradeDirection.toBoolEquiv =
      InformationTheory.binarySymmetricChannel η hη0 hη1 (TradeDirection.toBoolEquiv d) := by
  rw [flipChannel_def, PMF.map_comp, TradeDirection.toBoolEquiv.self_comp_symm, PMF.map_id]

/-- Pointwise transition mass of `flipChannel η hη0 hη1 d dtilde`. -/
@[simp, grind =]
theorem flipChannel_apply (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (d dtilde : TradeDirection) :
    flipChannel η hη0 hη1 d dtilde = ENNReal.ofReal (if dtilde = d then 1 - η else η) := by
  classical
  rw [flipChannel_def, PMF.map_apply, tsum_eq_single (TradeDirection.toBoolEquiv dtilde)]
  · rw [InformationTheory.binarySymmetricChannel_apply]; simp
  · intro b hb
    have hne : dtilde ≠ TradeDirection.toBoolEquiv.symm b := fun h ↦
      hb (by rw [h, TradeDirection.toBoolEquiv.apply_symm_apply])
    simp [hne]

/-- Real-valued transition probability of `flipChannel η hη0 hη1 d dtilde`. -/
@[grind =] theorem toReal_flipChannel_apply (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (d dtilde : TradeDirection) :
    (flipChannel η hη0 hη1 d dtilde).toReal = if dtilde = d then 1 - η else η := by
  rw [flipChannel_apply, ENNReal.toReal_ofReal]; split_ifs <;> linarith

/-- Joint probability mass function on `TradeOutcome` induced by `π`, `μ`, and `η`. -/
def tradeOutcomePMF (π : ℝ) (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) (μ : ℝ) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) : PMF TradeOutcome :=
  (priorStatePMF π hπ0 hπ1).bind fun v ↦ (traderArrivalPMF μ hμ0 hμ1).bind fun k ↦
    (trueDirectionKernel v k).bind fun d ↦ (flipChannel η hη0 hη1 d).map fun dtilde ↦
      ⟨v, k, d, dtilde⟩

/-- Definitional unfolding of `tradeOutcomePMF`. -/
lemma tradeOutcomePMF_def (π : ℝ) (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) (μ : ℝ) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) : tradeOutcomePMF π hπ0 hπ1 μ hμ0 hμ1 η hη0 hη1 =
      (priorStatePMF π hπ0 hπ1).bind fun v ↦ (traderArrivalPMF μ hμ0 hμ1).bind fun k ↦
        (trueDirectionKernel v k).bind fun d ↦ (flipChannel η hη0 hη1 d).map fun dtilde ↦
          ⟨v, k, d, dtilde⟩ := rfl

/-- Pointwise product evaluation of `tradeOutcomePMF` at `ω : TradeOutcome`. -/
@[simp, grind =]
theorem tradeOutcomePMF_apply (π : ℝ) (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1)
    (μ : ℝ) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (ω : TradeOutcome) :
    tradeOutcomePMF π hπ0 hπ1 μ hμ0 hμ1 η hη0 hη1 ω =
      priorStatePMF π hπ0 hπ1 ω.state * traderArrivalPMF μ hμ0 hμ1 ω.trader *
        trueDirectionKernel ω.state ω.trader ω.trueDir *
        flipChannel η hη0 hη1 ω.trueDir ω.obsDir := by
  classical
  rw [tradeOutcomePMF_def, PMF.bind_apply, tsum_eq_single ω.state]
  · rw [PMF.bind_apply, tsum_eq_single ω.trader]
    · rw [PMF.bind_apply, tsum_eq_single ω.trueDir]
      · rw [PMF.map_apply, tsum_eq_single ω.obsDir]
        · simp [mul_assoc]
        · intro d' hd'; split_ifs with h
          · exact False.elim (hd' (congrArg TradeOutcome.obsDir h.symm))
          · rfl
      · intro d hd; rw [PMF.map_apply]; convert mul_zero _
        refine tsum_eq_zero_iff.mpr fun d' ↦ ?_; split_ifs with h
        · exact False.elim (hd (congrArg TradeOutcome.trueDir h.symm))
        · rfl
    · intro k hk; rw [PMF.bind_apply]; convert mul_zero _
      refine tsum_eq_zero_iff.mpr fun d ↦ ?_; rw [PMF.map_apply]; convert mul_zero _
      refine tsum_eq_zero_iff.mpr fun d' ↦ ?_; split_ifs with h
      · exact False.elim (hk (congrArg TradeOutcome.trader h.symm))
      · rfl
  · intro v hv; rw [PMF.bind_apply]; convert mul_zero _
    refine tsum_eq_zero_iff.mpr fun k ↦ ?_; rw [PMF.bind_apply]; convert mul_zero _
    refine tsum_eq_zero_iff.mpr fun d ↦ ?_; rw [PMF.map_apply]; convert mul_zero _
    refine tsum_eq_zero_iff.mpr fun d' ↦ ?_; split_ifs with h
    · exact False.elim (hv (congrArg TradeOutcome.state h.symm))
    · rfl

/-- Real-valued pointwise probability of `tradeOutcomePMF` at `ω : TradeOutcome`. -/
@[grind =]
theorem toReal_tradeOutcomePMF_apply (π : ℝ) (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1)
    (μ : ℝ) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (ω : TradeOutcome) :
    (tradeOutcomePMF π hπ0 hπ1 μ hμ0 hμ1 η hη0 hη1 ω).toReal =
      (priorStatePMF π hπ0 hπ1 ω.state).toReal *
        (traderArrivalPMF μ hμ0 hμ1 ω.trader).toReal *
        (trueDirectionKernel ω.state ω.trader ω.trueDir).toReal *
        (flipChannel η hη0 hη1 ω.trueDir ω.obsDir).toReal := by
  rw [tradeOutcomePMF_apply, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul]

/-- Probability measure on `TradeOutcome` associated with `tradeOutcomePMF`. -/
def tradeOutcomeMeasure (π : ℝ) (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) (μ : ℝ) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) : Measure TradeOutcome :=
  (tradeOutcomePMF π hπ0 hπ1 μ hμ0 hμ1 η hη0 hη1).toMeasure

/-- Definitional unfolding of `tradeOutcomeMeasure`. -/
lemma tradeOutcomeMeasure_def (π : ℝ) (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1)
    (μ : ℝ) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    tradeOutcomeMeasure π hπ0 hπ1 μ hμ0 hμ1 η hη0 hη1 =
      (tradeOutcomePMF π hπ0 hπ1 μ hμ0 hμ1 η hη0 hη1).toMeasure := rfl

instance instIsProbabilityMeasureTradeOutcomeMeasure (π : ℝ) (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1)
    (μ : ℝ) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    IsProbabilityMeasure (tradeOutcomeMeasure π hπ0 hπ1 μ hμ0 hμ1 η hη0 hη1) :=
  PMF.toMeasure.isProbabilityMeasure _

/-! ### Glosten-Milgrom market structure, quotes, and symmetric specialization -/

/-- Single-round Glosten--Milgrom market parameterized by low and high asset values `v_L < v_H`,
prior high-state probability `π ∈ (0, 1)`, informed-trader fraction `μ ∈ (0, 1)`, and direction
flip probability `η ∈ [0, 1/2]`. -/
@[ext]
structure GlostenMilgromMarket where
  /-- Low terminal asset value `v_L`. -/
  lowValue : ℝ
  /-- High terminal asset value `v_H`. -/
  highValue : ℝ
  /-- Prior probability `π` of the high asset state. -/
  priorHigh : ℝ
  /-- Fraction `μ` of arriving traders who are informed. -/
  informedFrac : ℝ
  /-- Crossover probability `η` of the binary symmetric direction channel. -/
  flipProb : ℝ
  /-- Strict ordering `v_L < v_H` between terminal asset values. -/
  low_lt_high : lowValue < highValue
  /-- Strict positivity `0 < π` of the high-state prior probability. -/
  priorHigh_pos : 0 < priorHigh
  /-- Strict upper bound `π < 1` on the high-state prior probability. -/
  priorHigh_lt_one : priorHigh < 1
  /-- Strict positivity `0 < μ` of the informed-trader fraction. -/
  informedFrac_pos : 0 < informedFrac
  /-- Strict upper bound `μ < 1` on the informed-trader fraction. -/
  informedFrac_lt_one : informedFrac < 1
  /-- Nonnegativity `0 ≤ η` of the direction flip probability. -/
  flipProb_nonneg : 0 ≤ flipProb
  /-- Upper bound `η ≤ 1 / 2` keeping the noisy signal non-inverted. -/
  flipProb_le_half : flipProb ≤ 1 / 2

namespace GlostenMilgromMarket

/-- Upper bound `η ≤ 1` implied by `flipProb_le_half`. -/
theorem flipProb_le_one (M : GlostenMilgromMarket) : M.flipProb ≤ 1 := by
  linarith [M.flipProb_le_half]

/-- Asset value spread `Δ = v_H - v_L`. -/
def valueRange (M : GlostenMilgromMarket) : ℝ := M.highValue - M.lowValue

/-- Definitional unfolding of `GlostenMilgromMarket.valueRange`. -/
lemma valueRange_def (M : GlostenMilgromMarket) : M.valueRange = M.highValue - M.lowValue := rfl

/-- Strict positivity `0 < Δ` of `GlostenMilgromMarket.valueRange`. -/
theorem valueRange_pos (M : GlostenMilgromMarket) : 0 < M.valueRange := sub_pos.mpr M.low_lt_high

/-- Prior midpoint `(v_H + v_L) / 2` of the terminal asset values. -/
def midpoint (M : GlostenMilgromMarket) : ℝ := (M.highValue + M.lowValue) / 2

/-- Definitional unfolding of `GlostenMilgromMarket.midpoint`. -/
lemma midpoint_def (M : GlostenMilgromMarket) :
    M.midpoint = (M.highValue + M.lowValue) / 2 := rfl

/-- Effective directional signal attenuation `s = μ(1 - 2η)` under flip probability `η`. -/
def signalAttenuation (M : GlostenMilgromMarket) : ℝ := M.informedFrac * (1 - 2 * M.flipProb)

/-- Definitional unfolding of `GlostenMilgromMarket.signalAttenuation`. -/
lemma signalAttenuation_def (M : GlostenMilgromMarket) :
    M.signalAttenuation = M.informedFrac * (1 - 2 * M.flipProb) := rfl

/-- Nonnegativity `0 ≤ μ(1 - 2η)` of `GlostenMilgromMarket.signalAttenuation`. -/
theorem signalAttenuation_nonneg (M : GlostenMilgromMarket) : 0 ≤ M.signalAttenuation := by
  rw [signalAttenuation_def]
  exact mul_nonneg M.informedFrac_pos.le (by linarith [M.flipProb_le_half])

/-- Upper bound `μ(1 - 2η) ≤ μ` on `GlostenMilgromMarket.signalAttenuation`. -/
theorem signalAttenuation_le_informedFrac (M : GlostenMilgromMarket) :
    M.signalAttenuation ≤ M.informedFrac := by
  rw [signalAttenuation_def]; nlinarith [M.informedFrac_pos, M.flipProb_nonneg]

/-- Strict upper bound `μ(1 - 2η) < 1` on `GlostenMilgromMarket.signalAttenuation`. -/
theorem signalAttenuation_lt_one (M : GlostenMilgromMarket) : M.signalAttenuation < 1 :=
  M.signalAttenuation_le_informedFrac.trans_lt M.informedFrac_lt_one

/-- Realized terminal asset value `v(ω)` on `TradeOutcome`. -/
def assetValue (M : GlostenMilgromMarket) (ω : TradeOutcome) : ℝ :=
  match ω.state with | .high => M.highValue | .low => M.lowValue

/-- Definitional unfolding of `GlostenMilgromMarket.assetValue`. -/
lemma assetValue_def (M : GlostenMilgromMarket) (ω : TradeOutcome) :
    M.assetValue ω = match ω.state with | .high => M.highValue | .low => M.lowValue := rfl

/-- Evaluating `M.assetValue` on a high-state outcome gives `M.highValue`. -/
@[simp, grind =] theorem assetValue_high (M : GlostenMilgromMarket) {ω : TradeOutcome}
    (h : ω.state = .high) : M.assetValue ω = M.highValue := by rw [assetValue_def, h]

/-- Evaluating `M.assetValue` on a low-state outcome gives `M.lowValue`. -/
@[simp, grind =] theorem assetValue_low (M : GlostenMilgromMarket) {ω : TradeOutcome}
    (h : ω.state = .low) : M.assetValue ω = M.lowValue := by rw [assetValue_def, h]

/-- Evaluating `M.assetValue` on an explicit `TradeOutcome.mk` constructor. -/
@[simp, grind =] theorem assetValue_mk (M : GlostenMilgromMarket) (v : AssetState)
    (k : TraderType) (d dtilde : TradeDirection) :
    M.assetValue ⟨v, k, d, dtilde⟩ =
      match v with | .high => M.highValue | .low => M.lowValue := rfl

/-- Joint probability mass function on `TradeOutcome` associated with market `M`. -/
def pmf (M : GlostenMilgromMarket) : PMF TradeOutcome :=
  tradeOutcomePMF M.priorHigh M.priorHigh_pos.le M.priorHigh_lt_one.le
    M.informedFrac M.informedFrac_pos.le M.informedFrac_lt_one.le
    M.flipProb M.flipProb_nonneg M.flipProb_le_one

/-- Definitional unfolding of `GlostenMilgromMarket.pmf`. -/
lemma pmf_def (M : GlostenMilgromMarket) :
    M.pmf = tradeOutcomePMF M.priorHigh M.priorHigh_pos.le M.priorHigh_lt_one.le
      M.informedFrac M.informedFrac_pos.le M.informedFrac_lt_one.le
      M.flipProb M.flipProb_nonneg M.flipProb_le_one := rfl

/-- Pointwise evaluation of `M.pmf ω`. -/
@[simp, grind =]
theorem pmf_apply (M : GlostenMilgromMarket) (ω : TradeOutcome) :
    M.pmf ω =
      priorStatePMF M.priorHigh M.priorHigh_pos.le M.priorHigh_lt_one.le ω.state *
        traderArrivalPMF M.informedFrac M.informedFrac_pos.le M.informedFrac_lt_one.le ω.trader *
        trueDirectionKernel ω.state ω.trader ω.trueDir *
        flipChannel M.flipProb M.flipProb_nonneg M.flipProb_le_one ω.trueDir ω.obsDir :=
  tradeOutcomePMF_apply _ _ _ _ _ _ _ _ _ ω

/-- Real-valued pointwise probability `(M.pmf ω).toReal`. -/
@[grind =]
theorem toReal_pmf_apply (M : GlostenMilgromMarket) (ω : TradeOutcome) :
    (M.pmf ω).toReal =
      (priorStatePMF M.priorHigh M.priorHigh_pos.le M.priorHigh_lt_one.le ω.state).toReal *
        (traderArrivalPMF M.informedFrac M.informedFrac_pos.le
          M.informedFrac_lt_one.le ω.trader).toReal *
        (trueDirectionKernel ω.state ω.trader ω.trueDir).toReal *
        (flipChannel M.flipProb M.flipProb_nonneg M.flipProb_le_one
          ω.trueDir ω.obsDir).toReal :=
  toReal_tradeOutcomePMF_apply _ _ _ _ _ _ _ _ _ ω

/-- Closed-form real-valued point mass `(M.pmf ⟨v, k, d, dtilde⟩).toReal` on constructors. -/
theorem toReal_pmf_mk (M : GlostenMilgromMarket) (v : AssetState) (k : TraderType)
    (d dtilde : TradeDirection) :
    (M.pmf ⟨v, k, d, dtilde⟩).toReal =
      (match v with | .high => M.priorHigh | .low => 1 - M.priorHigh) *
      (match k with | .informed => M.informedFrac | .uninformed => 1 - M.informedFrac) *
      (match v, k, d with
        | .high, .informed, .buy => 1 | .high, .informed, .sell => 0
        | .low, .informed, .buy => 0 | .low, .informed, .sell => 1
        | _, .uninformed, _ => 1 / 2) *
      (if dtilde = d then 1 - M.flipProb else M.flipProb) := by
  rw [M.toReal_pmf_apply]
  cases v <;> cases k <;> cases d <;>
    simp only [trueDirectionKernel_high_informed, trueDirectionKernel_low_informed,
      trueDirectionKernel_uninformed, toReal_uniformFintype_tradeDirection,
      toReal_priorStatePMF_high, toReal_priorStatePMF_low,
      toReal_traderArrivalPMF_informed, toReal_traderArrivalPMF_uninformed,
      toReal_flipChannel_apply] <;> simp

/-- Joint probability measure on `TradeOutcome` induced by market `M`. -/
def measure (M : GlostenMilgromMarket) : Measure TradeOutcome := M.pmf.toMeasure

/-- Definitional unfolding of `GlostenMilgromMarket.measure`. -/
lemma measure_def (M : GlostenMilgromMarket) : M.measure = M.pmf.toMeasure := rfl

instance instIsProbabilityMeasureMarket (M : GlostenMilgromMarket) :
    IsProbabilityMeasure M.measure := PMF.toMeasure.isProbabilityMeasure M.pmf

/-- Real-valued conditional probability `(M.measure[|s]).real t` on `TradeOutcome`. -/
theorem measureReal_cond_eq (M : GlostenMilgromMarket) (s t : Set TradeOutcome) :
    (M.measure[|s]).real t = M.measure.real (s ∩ t) / M.measure.real s := by
  classical
  rw [measure_def, measureReal_cond_toMeasure_fintype,
    measureReal_toMeasure_fintype M.pmf (s ∩ t), measureReal_toMeasure_fintype M.pmf s]; rfl

/-- Constructor for a symmetric-prior Glosten--Milgrom market (`π = 1 / 2`). -/
def symmetric (lowValue highValue informedFrac flipProb : ℝ)
    (h_val : lowValue < highValue) (h_mu0 : 0 < informedFrac) (h_mu1 : informedFrac < 1)
    (h_eta0 : 0 ≤ flipProb) (h_eta1 : flipProb ≤ 1 / 2) : GlostenMilgromMarket :=
  { lowValue := lowValue, highValue := highValue, priorHigh := 1 / 2,
    informedFrac := informedFrac, flipProb := flipProb, low_lt_high := h_val,
    priorHigh_pos := by norm_num, priorHigh_lt_one := by norm_num,
    informedFrac_pos := h_mu0, informedFrac_lt_one := h_mu1,
    flipProb_nonneg := h_eta0, flipProb_le_half := h_eta1 }

/-- Definitional unfolding of `GlostenMilgromMarket.symmetric`. -/
lemma symmetric_def (vL vH μ η : ℝ) (hv : vL < vH) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 2) : symmetric vL vH μ η hv hμ0 hμ1 hη0 hη1 =
      { lowValue := vL, highValue := vH, priorHigh := 1 / 2, informedFrac := μ, flipProb := η,
        low_lt_high := hv, priorHigh_pos := by norm_num, priorHigh_lt_one := by norm_num,
        informedFrac_pos := hμ0, informedFrac_lt_one := hμ1,
        flipProb_nonneg := hη0, flipProb_le_half := hη1 } := rfl

/-- `lowValue` projection of `GlostenMilgromMarket.symmetric`. -/
@[simp, grind =] theorem symmetric_lowValue (vL vH μ η : ℝ) (hv : vL < vH) (hμ0 : 0 < μ)
    (hμ1 : μ < 1) (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 2) :
    (symmetric vL vH μ η hv hμ0 hμ1 hη0 hη1).lowValue = vL := rfl

/-- `highValue` projection of `GlostenMilgromMarket.symmetric`. -/
@[simp, grind =] theorem symmetric_highValue (vL vH μ η : ℝ) (hv : vL < vH) (hμ0 : 0 < μ)
    (hμ1 : μ < 1) (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 2) :
    (symmetric vL vH μ η hv hμ0 hμ1 hη0 hη1).highValue = vH := rfl

/-- `priorHigh` projection of `GlostenMilgromMarket.symmetric`. -/
@[simp, grind =] theorem symmetric_priorHigh (vL vH μ η : ℝ) (hv : vL < vH) (hμ0 : 0 < μ)
    (hμ1 : μ < 1) (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 2) :
    (symmetric vL vH μ η hv hμ0 hμ1 hη0 hη1).priorHigh = 1 / 2 := rfl

/-- `informedFrac` projection of `GlostenMilgromMarket.symmetric`. -/
@[simp, grind =] theorem symmetric_informedFrac (vL vH μ η : ℝ) (hv : vL < vH) (hμ0 : 0 < μ)
    (hμ1 : μ < 1) (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 2) :
    (symmetric vL vH μ η hv hμ0 hμ1 hη0 hη1).informedFrac = μ := rfl

/-- `flipProb` projection of `GlostenMilgromMarket.symmetric`. -/
@[simp, grind =] theorem symmetric_flipProb (vL vH μ η : ℝ) (hv : vL < vH) (hμ0 : 0 < μ)
    (hμ1 : μ < 1) (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 2) :
    (symmetric vL vH μ η hv hμ0 hμ1 hη0 hη1).flipProb = η := rfl

end GlostenMilgromMarket

/-- Typeclass asserting that a Glosten--Milgrom market has a symmetric prior `π = 1 / 2`. -/
class IsSymmetricMarket (M : GlostenMilgromMarket) : Prop where
  /-- Equality `M.priorHigh = 1 / 2`. -/
  priorHigh_eq : M.priorHigh = 1 / 2

/-- Rewriting rule extracting `M.priorHigh = 1 / 2` from `[IsSymmetricMarket M]`. -/
@[simp, grind =]
theorem priorHigh_eq_of_isSymmetricMarket (M : GlostenMilgromMarket) [IsSymmetricMarket M] :
    M.priorHigh = 1 / 2 := IsSymmetricMarket.priorHigh_eq

instance instIsSymmetricMarketSymmetric (vL vH μ η : ℝ) (hv : vL < vH) (hμ0 : 0 < μ)
    (hμ1 : μ < 1) (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 2) :
    IsSymmetricMarket (GlostenMilgromMarket.symmetric vL vH μ η hv hμ0 hμ1 hη0 hη1) where
  priorHigh_eq := rfl

/-- Concrete non-degenerate symmetric Glosten--Milgrom market witness. -/
def benchmarkMarket : GlostenMilgromMarket := GlostenMilgromMarket.symmetric 0 1 (1 / 2) (1 / 10)
  (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

instance : IsSymmetricMarket benchmarkMarket :=
  inferInstanceAs
    (IsSymmetricMarket (GlostenMilgromMarket.symmetric 0 1 (1 / 2) (1 / 10) _ _ _ _ _))

/-- Committed Bayesian ask price `E[v | dtilde = buy]` posted by the market maker. -/
def askPrice (M : GlostenMilgromMarket) : ℝ :=
  ∫ ω, M.assetValue ω ∂(M.measure[|{ω | ω.obsDir = .buy}])

/-- Definitional unfolding of `askPrice`. -/
lemma askPrice_def (M : GlostenMilgromMarket) :
    askPrice M = ∫ ω, M.assetValue ω ∂(M.measure[|{ω | ω.obsDir = .buy}]) := rfl

/-- Committed Bayesian bid price `E[v | dtilde = sell]` posted by the market maker. -/
def bidPrice (M : GlostenMilgromMarket) : ℝ :=
  ∫ ω, M.assetValue ω ∂(M.measure[|{ω | ω.obsDir = .sell}])

/-- Definitional unfolding of `bidPrice`. -/
lemma bidPrice_def (M : GlostenMilgromMarket) :
    bidPrice M = ∫ ω, M.assetValue ω ∂(M.measure[|{ω | ω.obsDir = .sell}]) := rfl

/-- Committed Bayesian bid--ask spread `askPrice M - bidPrice M`. -/
def spread (M : GlostenMilgromMarket) : ℝ := askPrice M - bidPrice M

/-- Definitional unfolding of `spread`. -/
lemma spread_def (M : GlostenMilgromMarket) : spread M = askPrice M - bidPrice M := rfl

/-! ### Conditional likelihoods, marginals, posteriors, and equilibrium spread -/

private lemma measureReal_setOf_eq (M : GlostenMilgromMarket) (P : TradeOutcome → Prop) :
    M.measure.real {ω | P ω} = by
      classical
      exact ∑ v : AssetState, ∑ k : TraderType, ∑ d : TradeDirection, ∑ dtilde : TradeDirection,
        if P ⟨v, k, d, dtilde⟩ then (M.pmf ⟨v, k, d, dtilde⟩).toReal else 0 := by
  classical rw [M.measure_def, measureReal_toMeasure_fintype, sum_tradeOutcome]; rfl

private lemma integral_assetValue_cond_eq (M : GlostenMilgromMarket) (P : TradeOutcome → Prop) :
    ∫ ω, M.assetValue ω ∂(M.measure[|{ω | P ω}]) =
      (M.highValue * M.measure.real {ω | P ω ∧ ω.state = .high} +
        M.lowValue * M.measure.real {ω | P ω ∧ ω.state = .low}) /
        M.measure.real {ω | P ω} := by
  classical
  rw [M.measure_def, integral_cond_toMeasure_fintype,
    measureReal_toMeasure_fintype M.pmf {ω | P ω ∧ ω.state = .high},
    measureReal_toMeasure_fintype M.pmf {ω | P ω ∧ ω.state = .low},
    measureReal_toMeasure_fintype M.pmf {ω | P ω},
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rcases ω with ⟨v, k, d, dtilde⟩
  by_cases hP : P ⟨v, k, d, dtilde⟩ <;> cases v <;> simp [hP, mul_comm]

private lemma measureReal_state (M : GlostenMilgromMarket) (v : AssetState) :
    M.measure.real {ω | ω.state = v} =
      match v with | .high => M.priorHigh | .low => 1 - M.priorHigh := by
  cases v <;> rw [measureReal_setOf_eq] <;> simp_rw [M.toReal_pmf_mk] <;>
    simp [sum_traderType, sum_tradeDirection] <;> ring

private lemma measureReal_obsDir_state (M : GlostenMilgromMarket)
    (d : TradeDirection) (v : AssetState) :
    M.measure.real {ω | ω.obsDir = d ∧ ω.state = v} =
      match d, v with
      | .buy, .high => M.priorHigh * ((1 + M.signalAttenuation) / 2)
      | .buy, .low => (1 - M.priorHigh) * ((1 - M.signalAttenuation) / 2)
      | .sell, .high => M.priorHigh * ((1 - M.signalAttenuation) / 2)
      | .sell, .low => (1 - M.priorHigh) * ((1 + M.signalAttenuation) / 2) := by
  cases d <;> cases v <;> rw [measureReal_setOf_eq] <;> simp_rw [M.toReal_pmf_mk] <;>
    simp [sum_traderType, sum_tradeDirection, M.signalAttenuation_def] <;> ring

private lemma measureReal_trueDir_state (M : GlostenMilgromMarket)
    (d : TradeDirection) (v : AssetState) :
    M.measure.real {ω | ω.trueDir = d ∧ ω.state = v} =
      match d, v with
      | .buy, .high => M.priorHigh * ((1 + M.informedFrac) / 2)
      | .buy, .low => (1 - M.priorHigh) * ((1 - M.informedFrac) / 2)
      | .sell, .high => M.priorHigh * ((1 - M.informedFrac) / 2)
      | .sell, .low => (1 - M.priorHigh) * ((1 + M.informedFrac) / 2) := by
  cases d <;> cases v <;> rw [measureReal_setOf_eq] <;> simp_rw [M.toReal_pmf_mk] <;>
    simp [sum_traderType, sum_tradeDirection] <;> ring

private lemma measureReal_cond_state (M : GlostenMilgromMarket) (v : AssetState)
    (P : TradeOutcome → Prop) :
    (M.measure[|{ω | ω.state = v}]).real {ω | P ω} =
      M.measure.real {ω | P ω ∧ ω.state = v} / M.measure.real {ω | ω.state = v} := by
  have hinter : ({ω : TradeOutcome | ω.state = v} ∩ {ω | P ω}) = {ω | P ω ∧ ω.state = v} := by
    ext ω; simp [and_comm]
  rw [M.measureReal_cond_eq, hinter]

/-- Conditional probability `P(d = buy | v = v_H) = (1 + μ) / 2`. -/
theorem prob_trueDir_buy_given_high (M : GlostenMilgromMarket) :
    (M.measure[|{ω | ω.state = .high}]).real {ω | ω.trueDir = .buy} =
      (1 + M.informedFrac) / 2 := by
  rw [measureReal_cond_state, measureReal_trueDir_state M .buy .high, measureReal_state M .high]
  have hpi : M.priorHigh ≠ 0 := M.priorHigh_pos.ne'; field_simp

/-- Conditional probability `P(d = buy | v = v_L) = (1 - μ) / 2`. -/
theorem prob_trueDir_buy_given_low (M : GlostenMilgromMarket) :
    (M.measure[|{ω | ω.state = .low}]).real {ω | ω.trueDir = .buy} =
      (1 - M.informedFrac) / 2 := by
  rw [measureReal_cond_state, measureReal_trueDir_state M .buy .low, measureReal_state M .low]
  have hpi : 1 - M.priorHigh ≠ 0 := sub_ne_zero.mpr M.priorHigh_lt_one.ne'; field_simp

/-- Conditional probability `P(dtilde = buy | v = v_H) = (1 + s) / 2`. -/
theorem prob_obsDir_buy_given_high (M : GlostenMilgromMarket) :
    (M.measure[|{ω | ω.state = .high}]).real {ω | ω.obsDir = .buy} =
      (1 + M.signalAttenuation) / 2 := by
  rw [measureReal_cond_state, measureReal_obsDir_state M .buy .high, measureReal_state M .high]
  have hpi : M.priorHigh ≠ 0 := M.priorHigh_pos.ne'; field_simp

/-- Conditional probability `P(dtilde = buy | v = v_L) = (1 - s) / 2`. -/
theorem prob_obsDir_buy_given_low (M : GlostenMilgromMarket) :
    (M.measure[|{ω | ω.state = .low}]).real {ω | ω.obsDir = .buy} =
      (1 - M.signalAttenuation) / 2 := by
  rw [measureReal_cond_state, measureReal_obsDir_state M .buy .low, measureReal_state M .low]
  have hpi : 1 - M.priorHigh ≠ 0 := sub_ne_zero.mpr M.priorHigh_lt_one.ne'; field_simp

/-- Marginal probability `P(dtilde = buy) = (1 + s(2π - 1)) / 2` for general prior `π`. -/
theorem prob_obsDir_buy_asymmetric (M : GlostenMilgromMarket) :
    M.measure.real {ω | ω.obsDir = .buy} =
      (1 + M.signalAttenuation * (2 * M.priorHigh - 1)) / 2 := by
  rw [measureReal_setOf_eq]; simp_rw [M.toReal_pmf_mk]
  simp [sum_assetState, sum_traderType, sum_tradeDirection, M.signalAttenuation_def]; ring

/-- Marginal probability `P(dtilde = sell) = (1 - s(2π - 1)) / 2` for general prior `π`. -/
theorem prob_obsDir_sell_asymmetric (M : GlostenMilgromMarket) :
    M.measure.real {ω | ω.obsDir = .sell} =
      (1 - M.signalAttenuation * (2 * M.priorHigh - 1)) / 2 := by
  rw [measureReal_setOf_eq]; simp_rw [M.toReal_pmf_mk]
  simp [sum_assetState, sum_traderType, sum_tradeDirection, M.signalAttenuation_def]; ring

/-- Under a symmetric prior `π = 1 / 2`, `P(dtilde = buy) = 1 / 2`. -/
theorem prob_obsDir_buy_symmetric (M : GlostenMilgromMarket) [IsSymmetricMarket M] :
    M.measure.real {ω | ω.obsDir = .buy} = 1 / 2 := by
  rw [prob_obsDir_buy_asymmetric, priorHigh_eq_of_isSymmetricMarket]; ring

/-- Under a symmetric prior `π = 1 / 2`, `P(dtilde = sell) = 1 / 2`. -/
theorem prob_obsDir_sell_symmetric (M : GlostenMilgromMarket) [IsSymmetricMarket M] :
    M.measure.real {ω | ω.obsDir = .sell} = 1 / 2 := by
  rw [prob_obsDir_sell_asymmetric, priorHigh_eq_of_isSymmetricMarket]; ring

private lemma one_add_signalAttenuation_mul_pos (M : GlostenMilgromMarket) :
    0 < 1 + M.signalAttenuation * (2 * M.priorHigh - 1) := by
  nlinarith [M.signalAttenuation_nonneg, M.signalAttenuation_lt_one,
    M.priorHigh_pos, M.priorHigh_lt_one]

private lemma one_sub_signalAttenuation_mul_pos (M : GlostenMilgromMarket) :
    0 < 1 - M.signalAttenuation * (2 * M.priorHigh - 1) := by
  nlinarith [M.signalAttenuation_nonneg, M.signalAttenuation_lt_one,
    M.priorHigh_pos, M.priorHigh_lt_one]

private lemma measure_ne_zero_of_measureReal_pos (M : GlostenMilgromMarket) {s : Set TradeOutcome}
    (hs : 0 < M.measure.real s) : M.measure s ≠ 0 := by
  intro h0; rw [Measure.real_def, h0, ENNReal.toReal_zero] at hs; exact hs.false

/-- The observed-buy event `{ω | ω.obsDir = .buy}` has strictly positive measure. -/
theorem measure_obsDir_buy_ne_zero (M : GlostenMilgromMarket) :
    M.measure {ω | ω.obsDir = .buy} ≠ 0 := by
  refine measure_ne_zero_of_measureReal_pos M ?_
  rw [prob_obsDir_buy_asymmetric]; exact half_pos (one_add_signalAttenuation_mul_pos M)

/-- The observed-sell event `{ω | ω.obsDir = .sell}` has strictly positive measure. -/
theorem measure_obsDir_sell_ne_zero (M : GlostenMilgromMarket) :
    M.measure {ω | ω.obsDir = .sell} ≠ 0 := by
  refine measure_ne_zero_of_measureReal_pos M ?_
  rw [prob_obsDir_sell_asymmetric]; exact half_pos (one_sub_signalAttenuation_mul_pos M)

/-- Under a symmetric prior, `P(v = v_H | dtilde = buy) = (1 + s) / 2`. -/
theorem prob_high_given_obsDir_buy_symmetric (M : GlostenMilgromMarket) [IsSymmetricMarket M] :
    (M.measure[|{ω | ω.obsDir = .buy}]).real {ω | ω.state = .high} =
      (1 + M.signalAttenuation) / 2 := by
  have hinter : ({ω : TradeOutcome | ω.obsDir = .buy} ∩ {ω | ω.state = .high}) =
      {ω | ω.obsDir = .buy ∧ ω.state = .high} := rfl
  rw [M.measureReal_cond_eq, hinter, measureReal_obsDir_state M .buy .high,
    prob_obsDir_buy_symmetric, priorHigh_eq_of_isSymmetricMarket]; ring

/-- Under a symmetric prior, `P(v = v_H | dtilde = sell) = (1 - s) / 2`. -/
theorem prob_high_given_obsDir_sell_symmetric (M : GlostenMilgromMarket) [IsSymmetricMarket M] :
    (M.measure[|{ω | ω.obsDir = .sell}]).real {ω | ω.state = .high} =
      (1 - M.signalAttenuation) / 2 := by
  have hinter : ({ω : TradeOutcome | ω.obsDir = .sell} ∩ {ω | ω.state = .high}) =
      {ω | ω.obsDir = .sell ∧ ω.state = .high} := rfl
  rw [M.measureReal_cond_eq, hinter, measureReal_obsDir_state M .sell .high,
    prob_obsDir_sell_symmetric, priorHigh_eq_of_isSymmetricMarket]; ring

/-- General-prior closed-form ask price:
`askPrice M = (v_H π (1 + s) + v_L (1 - π) (1 - s)) / (1 + s(2π - 1))`. -/
theorem askPrice_asymmetric_eq (M : GlostenMilgromMarket) :
    askPrice M =
      (M.highValue * M.priorHigh * (1 + M.signalAttenuation) +
        M.lowValue * (1 - M.priorHigh) * (1 - M.signalAttenuation)) /
        (1 + M.signalAttenuation * (2 * M.priorHigh - 1)) := by
  rw [askPrice_def, integral_assetValue_cond_eq, measureReal_obsDir_state M .buy .high,
    measureReal_obsDir_state M .buy .low, prob_obsDir_buy_asymmetric]; field_simp

/-- General-prior closed-form bid price:
`bidPrice M = (v_H π (1 - s) + v_L (1 - π) (1 + s)) / (1 - s(2π - 1))`. -/
theorem bidPrice_asymmetric_eq (M : GlostenMilgromMarket) :
    bidPrice M =
      (M.highValue * M.priorHigh * (1 - M.signalAttenuation) +
        M.lowValue * (1 - M.priorHigh) * (1 + M.signalAttenuation)) /
        (1 - M.signalAttenuation * (2 * M.priorHigh - 1)) := by
  rw [bidPrice_def, integral_assetValue_cond_eq, measureReal_obsDir_state M .sell .high,
    measureReal_obsDir_state M .sell .low, prob_obsDir_sell_asymmetric]; field_simp

/-- General-prior closed-form bid--ask spread:
`spread M = 4 s π (1 - π) Δ / (1 - s^2 (2π - 1)^2)`. -/
theorem spread_asymmetric_eq (M : GlostenMilgromMarket) :
    spread M =
      4 * M.signalAttenuation * M.priorHigh * (1 - M.priorHigh) * M.valueRange /
        (1 - M.signalAttenuation ^ 2 * (2 * M.priorHigh - 1) ^ 2) := by
  have h1 : 1 + M.signalAttenuation * (2 * M.priorHigh - 1) ≠ 0 :=
    (one_add_signalAttenuation_mul_pos M).ne'
  have h2 : 1 - M.signalAttenuation * (2 * M.priorHigh - 1) ≠ 0 :=
    (one_sub_signalAttenuation_mul_pos M).ne'
  rw [spread_def, askPrice_asymmetric_eq, bidPrice_asymmetric_eq, M.valueRange_def,
    div_sub_div _ _ h1 h2]; congr 1 <;> ring

/-- Symmetric-prior equilibrium ask price: `askPrice M = (v_H + v_L) / 2 + s Δ / 2`. -/
theorem askPrice_eq (M : GlostenMilgromMarket) [IsSymmetricMarket M] :
    askPrice M = M.midpoint + M.signalAttenuation * M.valueRange / 2 := by
  rw [askPrice_asymmetric_eq, priorHigh_eq_of_isSymmetricMarket, M.midpoint_def, M.valueRange_def]
  ring

/-- Symmetric-prior equilibrium bid price: `bidPrice M = (v_H + v_L) / 2 - s Δ / 2`. -/
theorem bidPrice_eq (M : GlostenMilgromMarket) [IsSymmetricMarket M] :
    bidPrice M = M.midpoint - M.signalAttenuation * M.valueRange / 2 := by
  rw [bidPrice_asymmetric_eq, priorHigh_eq_of_isSymmetricMarket, M.midpoint_def, M.valueRange_def]
  ring

/-- Symmetric-prior equilibrium bid--ask spread: `spread M = μ(1 - 2η)Δ`. -/
theorem spread_eq (M : GlostenMilgromMarket) [IsSymmetricMarket M] :
    spread M = M.informedFrac * (1 - 2 * M.flipProb) * M.valueRange := by
  rw [spread_asymmetric_eq, priorHigh_eq_of_isSymmetricMarket, M.signalAttenuation_def]; ring

/-- Symmetric-prior equilibrium spread expressed via `signalAttenuation`: `spread M = s Δ`. -/
theorem spread_eq_signalAttenuation (M : GlostenMilgromMarket) [IsSymmetricMarket M] :
    spread M = M.signalAttenuation * M.valueRange := by rw [spread_eq, M.signalAttenuation_def]

/-! ### Strict interior quote bounds and informed-trader Bayes-optimality -/

/-- The equilibrium bid quote is strictly above the low terminal value `v_L`. -/
theorem bidPrice_gt_lowValue (M : GlostenMilgromMarket) : M.lowValue < bidPrice M := by
  rw [← sub_pos, bidPrice_asymmetric_eq]
  have hden : 0 < 1 - M.signalAttenuation * (2 * M.priorHigh - 1) :=
    one_sub_signalAttenuation_mul_pos M
  have hdiff : (M.highValue * M.priorHigh * (1 - M.signalAttenuation) +
      M.lowValue * (1 - M.priorHigh) * (1 + M.signalAttenuation)) /
      (1 - M.signalAttenuation * (2 * M.priorHigh - 1)) - M.lowValue =
      M.priorHigh * (1 - M.signalAttenuation) * M.valueRange /
      (1 - M.signalAttenuation * (2 * M.priorHigh - 1)) := by
    rw [div_sub' hden.ne', M.valueRange_def]; congr 1; ring
  rw [hdiff]
  exact div_pos (mul_pos (mul_pos M.priorHigh_pos (sub_pos.mpr M.signalAttenuation_lt_one))
    M.valueRange_pos) hden

/-- The equilibrium ask quote is strictly below the high terminal value `v_H`. -/
theorem askPrice_lt_highValue (M : GlostenMilgromMarket) : askPrice M < M.highValue := by
  rw [← sub_pos, askPrice_asymmetric_eq]
  have hden : 0 < 1 + M.signalAttenuation * (2 * M.priorHigh - 1) :=
    one_add_signalAttenuation_mul_pos M
  have hdiff : M.highValue - (M.highValue * M.priorHigh * (1 + M.signalAttenuation) +
      M.lowValue * (1 - M.priorHigh) * (1 - M.signalAttenuation)) /
      (1 + M.signalAttenuation * (2 * M.priorHigh - 1)) =
      (1 - M.priorHigh) * (1 - M.signalAttenuation) * M.valueRange /
      (1 + M.signalAttenuation * (2 * M.priorHigh - 1)) := by
    rw [sub_div' hden.ne', M.valueRange_def]; congr 1; ring
  rw [hdiff]
  exact div_pos (mul_pos (mul_pos (sub_pos.mpr M.priorHigh_lt_one)
    (sub_pos.mpr M.signalAttenuation_lt_one)) M.valueRange_pos) hden

/-- The equilibrium ask quote is at least as large as the equilibrium bid quote. -/
theorem bidPrice_le_askPrice (M : GlostenMilgromMarket) : bidPrice M ≤ askPrice M := by
  rw [← sub_nonneg, ← spread_def, spread_asymmetric_eq]
  have hden : 0 < 1 - M.signalAttenuation ^ 2 * (2 * M.priorHigh - 1) ^ 2 := by
    have hprod : 1 - M.signalAttenuation ^ 2 * (2 * M.priorHigh - 1) ^ 2 =
        (1 + M.signalAttenuation * (2 * M.priorHigh - 1)) *
          (1 - M.signalAttenuation * (2 * M.priorHigh - 1)) := by ring
    rw [hprod]
    exact mul_pos (one_add_signalAttenuation_mul_pos M) (one_sub_signalAttenuation_mul_pos M)
  refine div_nonneg ?_ hden.le
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) M.signalAttenuation_nonneg)
    M.priorHigh_pos.le) (sub_nonneg.mpr M.priorHigh_lt_one.le)) M.valueRange_pos.le

/-- In the high asset state, buying yields strictly higher profit than selling for an informed
trader: `bidPrice M - M.highValue < M.highValue - askPrice M`. -/
theorem informed_buy_strictly_optimal_high (M : GlostenMilgromMarket) :
    bidPrice M - M.highValue < M.highValue - askPrice M := by
  linarith [bidPrice_le_askPrice M, askPrice_lt_highValue M]

/-- In the low asset state, selling yields strictly higher profit than buying for an informed
trader: `M.lowValue - askPrice M < bidPrice M - M.lowValue`. -/
theorem informed_sell_strictly_optimal_low (M : GlostenMilgromMarket) :
    M.lowValue - askPrice M < bidPrice M - M.lowValue := by
  linarith [bidPrice_gt_lowValue M, bidPrice_le_askPrice M]

/-! ### Boundary limits and signal independence under perfect flip noise -/

/-- Under exact direction observation (`η = 0`), the symmetric-prior spread recovers the
classical Glosten--Milgrom spread `μΔ`. -/
theorem spread_flipProb_zero (M : GlostenMilgromMarket) [IsSymmetricMarket M]
    (hη : M.flipProb = 0) : spread M = M.informedFrac * M.valueRange := by rw [spread_eq, hη]; ring

/-- Under maximally noisy direction observation (`η = 1 / 2`), the bid--ask spread collapses to
zero. -/
theorem spread_flipProb_half (M : GlostenMilgromMarket) (hη : M.flipProb = 1 / 2) :
    spread M = 0 := by
  have hs : M.signalAttenuation = 0 := by rw [M.signalAttenuation_def, hη]; ring
  rw [spread_asymmetric_eq, hs]; ring

/-- Under a symmetric prior and `η = 1 / 2`, the ask price equals the prior midpoint. -/
theorem askPrice_flipProb_half (M : GlostenMilgromMarket) [IsSymmetricMarket M]
    (hη : M.flipProb = 1 / 2) : askPrice M = M.midpoint := by
  have hs : M.signalAttenuation = 0 := by rw [M.signalAttenuation_def, hη]; ring
  rw [askPrice_eq, hs]; ring

/-- Under a symmetric prior and `η = 1 / 2`, the bid price equals the prior midpoint. -/
theorem bidPrice_flipProb_half (M : GlostenMilgromMarket) [IsSymmetricMarket M]
    (hη : M.flipProb = 1 / 2) : bidPrice M = M.midpoint := by
  have hs : M.signalAttenuation = 0 := by rw [M.signalAttenuation_def, hη]; ring
  rw [bidPrice_eq, hs]; ring

private lemma measureReal_obsDir_inter_state_flipProb_half (M : GlostenMilgromMarket)
    (hη : M.flipProb = 1 / 2) (A : Set TradeDirection) (B : Set AssetState) :
    M.measure.real (((fun ω : TradeOutcome ↦ ω.obsDir) ⁻¹' A) ∩
        ((fun ω : TradeOutcome ↦ ω.state) ⁻¹' B)) =
      (∑ v : AssetState, B.indicator (fun v ↦
        (priorStatePMF M.priorHigh M.priorHigh_pos.le M.priorHigh_lt_one.le v).toReal) v) *
        (∑ dtilde : TradeDirection, A.indicator (fun _ ↦ (1 / 2 : ℝ)) dtilde) := by
  classical
  let pV := priorStatePMF M.priorHigh M.priorHigh_pos.le M.priorHigh_lt_one.le
  let pK := traderArrivalPMF M.informedFrac M.informedFrac_pos.le M.informedFrac_lt_one.le
  rw [M.measure_def, measureReal_toMeasure_fintype, sum_tradeOutcome]
  have hflip : ∀ d dtilde : TradeDirection,
      (flipChannel M.flipProb M.flipProb_nonneg M.flipProb_le_one d dtilde).toReal = 1 / 2 := by
    intro d dtilde; rw [toReal_flipChannel_apply, hη]; split_ifs <;> norm_num
  have hterm : ∀ (v : AssetState) (k : TraderType) (d dtilde : TradeDirection),
      (if (⟨v, k, d, dtilde⟩ : TradeOutcome) ∈
          ((fun ω ↦ ω.obsDir) ⁻¹' A) ∩ ((fun ω ↦ ω.state) ⁻¹' B)
        then (M.pmf ⟨v, k, d, dtilde⟩).toReal else 0) =
      (B.indicator (fun v ↦ (pV v).toReal) v * (pK k).toReal *
        (trueDirectionKernel v k d).toReal) * A.indicator (fun _ ↦ (1 / 2 : ℝ)) dtilde := by
    intro v k d dtilde; rw [M.toReal_pmf_apply, hflip d dtilde]
    simp only [Set.mem_inter_iff, Set.mem_preimage]
    by_cases hv : v ∈ B <;> by_cases hd : dtilde ∈ A <;> simp [pV, pK, hv, hd]
  simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul]
  have hdir : ∀ v k, (∑ d : TradeDirection, (trueDirectionKernel v k d).toReal) = 1 :=
    fun v k ↦ (trueDirectionKernel v k).sum_toReal_eq_one
  simp_rw [← Finset.mul_sum, hdir, mul_one]
  simp_rw [← Finset.mul_sum, pK.sum_toReal_eq_one, mul_one]; rfl

/-- At `η = 1 / 2` (perfect privacy noise), the observed direction `ω.obsDir` and the terminal
asset state `ω.state` are probabilistically independent under `M.measure`. -/
theorem obsDir_indep_assetState_of_flipProb_half (M : GlostenMilgromMarket)
    (hη : M.flipProb = 1 / 2) :
    ProbabilityTheory.IndepFun
      (fun ω : TradeOutcome ↦ ω.obsDir) (fun ω : TradeOutcome ↦ ω.state) M.measure := by
  rw [ProbabilityTheory.IndepFun_iff]
  intro t1 t2 ht1 ht2; rw [MeasurableSpace.measurableSet_comap] at ht1 ht2
  obtain ⟨A, _, rfl⟩ := ht1; obtain ⟨B, _, rfl⟩ := ht2
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top M.measure _)
    (ENNReal.mul_ne_top (measure_ne_top M.measure _) (measure_ne_top M.measure _)),
    ENNReal.toReal_mul, ← Measure.real_def, ← Measure.real_def, ← Measure.real_def]
  let pV := priorStatePMF M.priorHigh M.priorHigh_pos.le M.priorHigh_lt_one.le
  have hjoint := measureReal_obsDir_inter_state_flipProb_half M hη A B
  have hm1 : M.measure.real ((fun ω : TradeOutcome ↦ ω.obsDir) ⁻¹' A) =
      ∑ dtilde : TradeDirection, A.indicator (fun _ ↦ (1 / 2 : ℝ)) dtilde := by
    have h := measureReal_obsDir_inter_state_flipProb_half M hη A Set.univ
    simpa [pV.sum_toReal_eq_one] using h
  have hm2 : M.measure.real ((fun ω : TradeOutcome ↦ ω.state) ⁻¹' B) =
      ∑ v : AssetState, B.indicator (fun v ↦ (pV v).toReal) v := by
    have h := measureReal_obsDir_inter_state_flipProb_half M hη Set.univ B
    have hdir : (∑ _ : TradeDirection, (1 / 2 : ℝ)) = 1 := by rw [sum_tradeDirection]; norm_num
    simp only [Set.preimage_univ, Set.univ_inter, Set.indicator_univ] at h
    rw [hdir, mul_one] at h; exact h
  rw [hjoint, hm1, hm2, mul_comm]

/-! ### Competitive true-direction benchmark and conditional zero-profit characterization -/

/-- Competitive ask quote `E[v | d = buy]` of a market maker observing the true direction `d`. -/
def competitiveAsk (M : GlostenMilgromMarket) : ℝ :=
  ∫ ω, M.assetValue ω ∂(M.measure[|{ω | ω.trueDir = .buy}])

/-- Definitional unfolding of `competitiveAsk`. -/
lemma competitiveAsk_def (M : GlostenMilgromMarket) :
    competitiveAsk M = ∫ ω, M.assetValue ω ∂(M.measure[|{ω | ω.trueDir = .buy}]) := rfl

/-- Competitive bid quote `E[v | d = sell]` of a market maker observing the true direction `d`. -/
def competitiveBid (M : GlostenMilgromMarket) : ℝ :=
  ∫ ω, M.assetValue ω ∂(M.measure[|{ω | ω.trueDir = .sell}])

/-- Definitional unfolding of `competitiveBid`. -/
lemma competitiveBid_def (M : GlostenMilgromMarket) :
    competitiveBid M = ∫ ω, M.assetValue ω ∂(M.measure[|{ω | ω.trueDir = .sell}]) := rfl

/-- Competitive bid--ask spread `competitiveAsk M - competitiveBid M` under true-direction
observation. -/
def competitiveSpread (M : GlostenMilgromMarket) : ℝ := competitiveAsk M - competitiveBid M

/-- Definitional unfolding of `competitiveSpread`. -/
lemma competitiveSpread_def (M : GlostenMilgromMarket) :
    competitiveSpread M = competitiveAsk M - competitiveBid M := rfl

private lemma prob_trueDir_buy_asymmetric (M : GlostenMilgromMarket) :
    M.measure.real {ω | ω.trueDir = .buy} =
      (1 + M.informedFrac * (2 * M.priorHigh - 1)) / 2 := by
  rw [measureReal_setOf_eq]; simp_rw [M.toReal_pmf_mk]
  simp [sum_assetState, sum_traderType, sum_tradeDirection]; ring

private lemma prob_trueDir_sell_asymmetric (M : GlostenMilgromMarket) :
    M.measure.real {ω | ω.trueDir = .sell} =
      (1 - M.informedFrac * (2 * M.priorHigh - 1)) / 2 := by
  rw [measureReal_setOf_eq]; simp_rw [M.toReal_pmf_mk]
  simp [sum_assetState, sum_traderType, sum_tradeDirection]; ring

/-- General-prior competitive ask quote under true-direction observation. -/
theorem competitiveAsk_asymmetric_eq (M : GlostenMilgromMarket) :
    competitiveAsk M =
      (M.highValue * M.priorHigh * (1 + M.informedFrac) +
        M.lowValue * (1 - M.priorHigh) * (1 - M.informedFrac)) /
        (1 + M.informedFrac * (2 * M.priorHigh - 1)) := by
  rw [competitiveAsk_def, integral_assetValue_cond_eq, measureReal_trueDir_state M .buy .high,
    measureReal_trueDir_state M .buy .low, prob_trueDir_buy_asymmetric]; field_simp

/-- General-prior competitive bid quote under true-direction observation. -/
theorem competitiveBid_asymmetric_eq (M : GlostenMilgromMarket) :
    competitiveBid M =
      (M.highValue * M.priorHigh * (1 - M.informedFrac) +
        M.lowValue * (1 - M.priorHigh) * (1 + M.informedFrac)) /
        (1 - M.informedFrac * (2 * M.priorHigh - 1)) := by
  rw [competitiveBid_def, integral_assetValue_cond_eq, measureReal_trueDir_state M .sell .high,
    measureReal_trueDir_state M .sell .low, prob_trueDir_sell_asymmetric]; field_simp

/-- Symmetric-prior competitive ask quote: `competitiveAsk M = (v_H + v_L) / 2 + μ Δ / 2`. -/
theorem competitiveAsk_eq (M : GlostenMilgromMarket) [IsSymmetricMarket M] :
    competitiveAsk M = M.midpoint + M.informedFrac * M.valueRange / 2 := by
  rw [competitiveAsk_asymmetric_eq, priorHigh_eq_of_isSymmetricMarket, M.midpoint_def,
    M.valueRange_def]; ring

/-- Symmetric-prior competitive bid quote: `competitiveBid M = (v_H + v_L) / 2 - μ Δ / 2`. -/
theorem competitiveBid_eq (M : GlostenMilgromMarket) [IsSymmetricMarket M] :
    competitiveBid M = M.midpoint - M.informedFrac * M.valueRange / 2 := by
  rw [competitiveBid_asymmetric_eq, priorHigh_eq_of_isSymmetricMarket, M.midpoint_def,
    M.valueRange_def]; ring

/-- Symmetric-prior competitive spread: `competitiveSpread M = μΔ`, independent of `η`. -/
theorem competitiveSpread_eq (M : GlostenMilgromMarket) [IsSymmetricMarket M] :
    competitiveSpread M = M.informedFrac * M.valueRange := by
  rw [competitiveSpread_def, competitiveAsk_eq, competitiveBid_eq]; ring

/-- Zero expected profit conditional on observing `dtilde = buy` uniquely forces the ask quote
`a = askPrice M`. -/
theorem integral_obsDir_buy_sub_eq_zero_iff (M : GlostenMilgromMarket) (a : ℝ) :
    ∫ ω, (a - M.assetValue ω) ∂(M.measure[|{ω | ω.obsDir = .buy}]) = 0 ↔
      a = askPrice M := by
  have hprob : IsProbabilityMeasure (M.measure[|{ω | ω.obsDir = .buy}]) :=
    ProbabilityTheory.cond_isProbabilityMeasure (measure_obsDir_buy_ne_zero M)
  rw [integral_sub Integrable.of_finite Integrable.of_finite, integral_const, probReal_univ,
    one_smul, ← askPrice_def, sub_eq_zero]

/-- Zero expected profit conditional on observing `dtilde = sell` uniquely forces the bid quote
`b = bidPrice M`. -/
theorem integral_obsDir_sell_sub_eq_zero_iff (M : GlostenMilgromMarket) (b : ℝ) :
    ∫ ω, (M.assetValue ω - b) ∂(M.measure[|{ω | ω.obsDir = .sell}]) = 0 ↔
      b = bidPrice M := by
  have hprob : IsProbabilityMeasure (M.measure[|{ω | ω.obsDir = .sell}]) :=
    ProbabilityTheory.cond_isProbabilityMeasure (measure_obsDir_sell_ne_zero M)
  rw [integral_sub Integrable.of_finite Integrable.of_finite, integral_const, probReal_univ,
    one_smul, ← bidPrice_def, sub_eq_zero, eq_comm]

end

end Papers.arxiv_2605_19742
