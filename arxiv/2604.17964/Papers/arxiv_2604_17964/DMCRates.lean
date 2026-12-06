module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesc Molina, Albert Guillen i Fabregas,
   "Mismatch Capacity under Stochastic Decoding", arXiv:2604.17964 (v1),
   https://arxiv.org/abs/2604.17964. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_17964.UniformIntegrability
public import PaperLib.InformationTheory.ChannelCapacity.Mismatched
public import PaperLib.Analysis.Subadditive.PositiveFekete
public import Mathlib.InformationTheory.KullbackLeibler.Basic

import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Multi-Letter Mismatched Rates, Fekete Limit, and DMC Observations

Formalizes the `k`-letter GMI and LM mismatched achievable rates and capacities
(Eqs. (87)–(88)), the support-cardinality upper bound (Section 4.C
Observation 4), superadditivity and Fekete convergence of the single-letterized expected
mismatched information rate (Eqs. (90)–(92)), the metric-induced joint distribution
`metricJointPMF`, relative-entropy identity, and repaired capacity-gap bound (Section 4.C
Observation 5), the binary symmetric channel `(p, p')` tilted-exponent witness (Section 4.C
Observation 3), and the matched and erasures-only specializations (Section 4.C Observation 6)
from Section 4.C of Molina and Guillén i Fàbregas, *Mismatch Capacity under Stochastic Decoding*
(`arXiv:2604.17964v1`).

## Main declarations

- `Papers.arxiv_2604_17964.lmIntegrand`, `Papers.arxiv_2604_17964.gmiIntegrand`,
  `Papers.arxiv_2604_17964.lmRate`, `Papers.arxiv_2604_17964.gmiRate`,
  `Papers.arxiv_2604_17964.lmRateSup`, `Papers.arxiv_2604_17964.gmiRateSup`,
  `Papers.arxiv_2604_17964.lmCapacity`, `Papers.arxiv_2604_17964.gmiCapacity`,
  `Papers.arxiv_2604_17964.expectedMismatchRate`,
  `Papers.arxiv_2604_17964.supExpectedMismatchRate`.
- `Papers.arxiv_2604_17964.lmRate_le_inv_mul_pmfShannonEntropyReal`,
  `Papers.arxiv_2604_17964.pmfShannonEntropyReal_le_log_ncard_support`,
  `Papers.arxiv_2604_17964.lmRateSup_le_inv_mul_log_ncard_support`,
  `Papers.arxiv_2604_17964.gmiRateSup_le_lmRateSup`,
  `Papers.arxiv_2604_17964.supExpectedMismatchRate_le_gmiCapacity`,
  `Papers.arxiv_2604_17964.gmiCapacity_le_lmCapacity`.
- `Papers.arxiv_2604_17964.zero_le_supExpectedMismatchRate`,
  `Papers.arxiv_2604_17964.superadditive_natCast_mul_supExpectedMismatchRate`,
  `Papers.arxiv_2604_17964.tendsto_supExpectedMismatchRate`.
- `Papers.arxiv_2604_17964.metricJointPMF`,
  `Papers.arxiv_2604_17964.expectedMismatchRate_eq_sub_klDiv`,
  `Papers.arxiv_2604_17964.infoCapacity_dmcExtend`,
  `Papers.arxiv_2604_17964.sub_div_klDiv_le_supExpectedMismatchRate`.
- `Papers.arxiv_2604_17964.bscMismatchExponent_mem_Ioc`,
  `Papers.arxiv_2604_17964.gmiRate_bsc_uniform`.
- `Papers.arxiv_2604_17964.expectedMismatchRate_matchedMetric`,
  `Papers.arxiv_2604_17964.supExpectedMismatchRate_matchedMetric`,
  `Papers.arxiv_2604_17964.erasureOnlyMetric`,
  `Papers.arxiv_2604_17964.expectedMismatchRate_erasureOnlyMetric`.

## Source correspondence

In `TIT_vsub.tex`:
- Eqs. (87)–(88): `gmiIntegrand`, `lmIntegrand`, `gmiRate`, `lmRate`,
  `gmiRateSup`, `lmRateSup`, `gmiCapacity`, `lmCapacity`.
- Eqs. (90)–(92): `expectedMismatchRate`, `supExpectedMismatchRate`,
  `superadditive_natCast_mul_supExpectedMismatchRate`, `tendsto_supExpectedMismatchRate`.
- Section 4.C Observation 3: `bscMismatchExponent_mem_Ioc`, `gmiRate_bsc_uniform`.
- Section 4.C Observation 4: `lmRate_le_inv_mul_pmfShannonEntropyReal`,
  `lmRateSup_le_inv_mul_log_ncard_support`, `gmiRateSup_le_inv_mul_log_ncard_support`.
- Section 4.C Observation 5: `metricJointPMF`, `expectedMismatchRate_eq_sub_klDiv`,
  `infoCapacity_dmcExtend`, `sub_div_klDiv_le_supExpectedMismatchRate`.
- Section 4.C Observation 6: `expectedMismatchRate_matchedMetric`,
  `supExpectedMismatchRate_matchedMetric`, `erasureOnlyMetric`,
  `expectedMismatchRate_erasureOnlyMetric`.

## Formalization Notes

- Section 4.C Observation 3 omits the strict boundary restrictions `0 < p'` and `p < 1/2`; at
  `p' = 0` or `p = 1/2`, the log-ratio formula fails to lie in `(0, 1]`.
- Section 4.C Observation 5 states `0 ≤ η ≤ inf_{P_{X^k}} (1/k) D(P_{X^k} W^k || \tilde P)`
  over all `P_{X^k}`; `sub_div_klDiv_le_supExpectedMismatchRate` establishes the repaired bound
  restricting `P_{X^k}` to `optimalInputSet (dmcExtend k W)`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2604_17964

/-! ### `k`-letter GMI, LM, and expected mismatched rates -/

section KLetterRates

variable {α β X Y : Type*}

/-- Blockwise LM log-ratio integrand
`log ((q(x, y)^s * exp(a x)) / ∑ x', P(x') * (q(x', y)^s * exp(a x')))`,
guarded to `0` whenever `P x * W x y = 0`. -/
@[nolint defsWithUnderscore]
def lmIntegrand [Fintype α] (P : PMF α) (W : DiscreteChannel α β) (q : StochasticMetric α β)
    (s : ℝ) (a : α → ℝ) (x : α) (y : β) : ℝ :=
  if P x * W x y = 0 then 0
  else Real.log (((q x y : ℝ) ^ s * Real.exp (a x)) /
    ∑ x' : α, (P x').toReal * ((q x' y : ℝ) ^ s * Real.exp (a x')))

/-- Definitional unfolding of `lmIntegrand`. -/
theorem lmIntegrand_def [Fintype α] (P : PMF α) (W : DiscreteChannel α β)
    (q : StochasticMetric α β) (s : ℝ) (a : α → ℝ) (x : α) (y : β) :
    lmIntegrand P W q s a x y =
      if P x * W x y = 0 then 0
      else Real.log (((q x y : ℝ) ^ s * Real.exp (a x)) /
        ∑ x' : α, (P x').toReal * ((q x' y : ℝ) ^ s * Real.exp (a x'))) := by rfl

/-- `lmIntegrand` vanishes when `P x * W x y = 0`. -/
@[simp] theorem lmIntegrand_of_mul_eq_zero [Fintype α] (P : PMF α) (W : DiscreteChannel α β)
    (q : StochasticMetric α β) (s : ℝ) (a : α → ℝ) {x : α} {y : β} (h : P x * W x y = 0) :
    lmIntegrand P W q s a x y = 0 := by simp [lmIntegrand_def, h]

/-- Blockwise GMI log-ratio integrand (`a = 0` specialization of `lmIntegrand`). -/
@[nolint defsWithUnderscore]
def gmiIntegrand [Fintype α] (P : PMF α) (W : DiscreteChannel α β) (q : StochasticMetric α β)
    (s : ℝ) (x : α) (y : β) : ℝ :=
  lmIntegrand P W q s 0 x y

/-- Definitional unfolding of `gmiIntegrand`. -/
theorem gmiIntegrand_def [Fintype α] (P : PMF α) (W : DiscreteChannel α β)
    (q : StochasticMetric α β) (s : ℝ) (x : α) (y : β) :
    gmiIntegrand P W q s x y = lmIntegrand P W q s 0 x y := by rfl

/-- Pointwise evaluation of `gmiIntegrand`. -/
@[simp] theorem gmiIntegrand_apply [Fintype α] (P : PMF α) (W : DiscreteChannel α β)
    (q : StochasticMetric α β) (s : ℝ) (x : α) (y : β) :
    gmiIntegrand P W q s x y =
      if P x * W x y = 0 then 0
      else Real.log ((q x y : ℝ) ^ s / ∑ x' : α, (P x').toReal * (q x' y : ℝ) ^ s) := by
  simp [gmiIntegrand_def, lmIntegrand_def]

/-- `k`-letter LM achievable rate `(1/k) * \widetilde{I}_{\mathrm{LM}}^{(k)}(P, s, a)`
in nats per channel use. -/
@[nolint defsWithUnderscore]
def lmRate [Fintype X] [Fintype Y] (W : DiscreteChannel X Y) (q : StochasticMetric X Y)
    (k : ℕ) (P : PMF (Fin k → X)) (s : ℝ) (a : (Fin k → X) → ℝ) : ℝ :=
  (k : ℝ)⁻¹ * ∑ x : Fin k → X, ∑ y : Fin k → Y,
    (P x).toReal * (dmcExtend k W x y).toReal *
      lmIntegrand P (dmcExtend k W) (prodMetric k q) s a x y

/-- Definitional unfolding of `lmRate`. -/
theorem lmRate_def [Fintype X] [Fintype Y] (W : DiscreteChannel X Y) (q : StochasticMetric X Y)
    (k : ℕ) (P : PMF (Fin k → X)) (s : ℝ) (a : (Fin k → X) → ℝ) :
    lmRate W q k P s a = (k : ℝ)⁻¹ * ∑ x : Fin k → X, ∑ y : Fin k → Y, (P x).toReal *
      (dmcExtend k W x y).toReal * lmIntegrand P (dmcExtend k W) (prodMetric k q) s a x y := by
  rfl

/-- At blocklength `k = 0`, `lmRate` vanishes. -/
@[simp] theorem lmRate_zero [Fintype X] [Fintype Y] (W : DiscreteChannel X Y)
    (q : StochasticMetric X Y) (P : PMF (Fin 0 → X)) (s : ℝ) (a : (Fin 0 → X) → ℝ) :
    lmRate W q 0 P s a = 0 := by simp [lmRate_def]

/-- `k`-letter GMI achievable rate `(1/k) * \widetilde{I}_{\mathrm{GMI}}^{(k)}(P, s)`
(`a = 0`). -/
@[nolint defsWithUnderscore]
def gmiRate [Fintype X] [Fintype Y] (W : DiscreteChannel X Y) (q : StochasticMetric X Y)
    (k : ℕ) (P : PMF (Fin k → X)) (s : ℝ) : ℝ := lmRate W q k P s 0

/-- Definitional unfolding of `gmiRate`. -/
theorem gmiRate_def [Fintype X] [Fintype Y] (W : DiscreteChannel X Y) (q : StochasticMetric X Y)
    (k : ℕ) (P : PMF (Fin k → X)) (s : ℝ) : gmiRate W q k P s = lmRate W q k P s 0 := by rfl

/-- Double-sum evaluation of `gmiRate` in terms of `gmiIntegrand`. -/
theorem gmiRate_apply [Fintype X] [Fintype Y] (W : DiscreteChannel X Y)
    (q : StochasticMetric X Y) (k : ℕ) (P : PMF (Fin k → X)) (s : ℝ) :
    gmiRate W q k P s = (k : ℝ)⁻¹ * ∑ x : Fin k → X, ∑ y : Fin k → Y, (P x).toReal *
      (dmcExtend k W x y).toReal * gmiIntegrand P (dmcExtend k W) (prodMetric k q) s x y := by
  rfl

/-- At blocklength `k = 0`, `gmiRate` vanishes. -/
@[simp] theorem gmiRate_zero [Fintype X] [Fintype Y] (W : DiscreteChannel X Y)
    (q : StochasticMetric X Y) (P : PMF (Fin 0 → X)) (s : ℝ) : gmiRate W q 0 P s = 0 := by
  simp [gmiRate_def]

/-- `gmiRate W q k P s ≤ lmRate W q k P s 0` (trivial `a = 0` comparison). -/
theorem gmiRate_le_lmRate_zero [Fintype X] [Fintype Y] (W : DiscreteChannel X Y)
    (q : StochasticMetric X Y) (k : ℕ) (P : PMF (Fin k → X)) (s : ℝ) :
    gmiRate W q k P s ≤ lmRate W q k P s 0 := le_of_eq (gmiRate_def W q k P s)

/-- Optimized `k`-letter LM rate over `s ∈ (0, 1]` and cost functions `a : (Fin k → X) → ℝ`. -/
@[nolint defsWithUnderscore]
def lmRateSup [Fintype X] [Fintype Y] (W : DiscreteChannel X Y) (q : StochasticMetric X Y)
    (k : ℕ) (P : PMF (Fin k → X)) : ℝ :=
  ⨆ s : Set.Ioc (0 : ℝ) 1, ⨆ a : (Fin k → X) → ℝ, lmRate W q k P s.1 a

/-- Definitional unfolding of `lmRateSup`. -/
theorem lmRateSup_def [Fintype X] [Fintype Y] (W : DiscreteChannel X Y)
    (q : StochasticMetric X Y) (k : ℕ) (P : PMF (Fin k → X)) :
    lmRateSup W q k P = ⨆ s : Set.Ioc (0 : ℝ) 1, ⨆ a : (Fin k → X) → ℝ, lmRate W q k P s.1 a := by
  rfl

/-- Optimized `k`-letter GMI rate over `s ∈ (0, 1]`. -/
@[nolint defsWithUnderscore]
def gmiRateSup [Fintype X] [Fintype Y] (W : DiscreteChannel X Y) (q : StochasticMetric X Y)
    (k : ℕ) (P : PMF (Fin k → X)) : ℝ := ⨆ s : Set.Ioc (0 : ℝ) 1, gmiRate W q k P s.1

/-- Definitional unfolding of `gmiRateSup`. -/
theorem gmiRateSup_def [Fintype X] [Fintype Y] (W : DiscreteChannel X Y)
    (q : StochasticMetric X Y) (k : ℕ) (P : PMF (Fin k → X)) :
    gmiRateSup W q k P = ⨆ s : Set.Ioc (0 : ℝ) 1, gmiRate W q k P s.1 := by rfl

/-- `k`-letter LM capacity `\widetilde{C}_{\mathrm{LM}}^{(k)}` maximized over `P_{X^k}`. -/
@[nolint defsWithUnderscore]
def lmCapacity [Fintype X] [Fintype Y] (W : DiscreteChannel X Y) (q : StochasticMetric X Y)
    (k : ℕ) : ℝ := ⨆ P : PMF (Fin k → X), lmRateSup W q k P

/-- Definitional unfolding of `lmCapacity`. -/
theorem lmCapacity_def [Fintype X] [Fintype Y] (W : DiscreteChannel X Y)
    (q : StochasticMetric X Y) (k : ℕ) :
    lmCapacity W q k = ⨆ P : PMF (Fin k → X), lmRateSup W q k P := by rfl

/-- `k`-letter GMI capacity `\widetilde{C}_{\mathrm{GMI}}^{(k)}` maximized over `P_{X^k}`. -/
@[nolint defsWithUnderscore]
def gmiCapacity [Fintype X] [Fintype Y] (W : DiscreteChannel X Y) (q : StochasticMetric X Y)
    (k : ℕ) : ℝ := ⨆ P : PMF (Fin k → X), gmiRateSup W q k P

/-- Definitional unfolding of `gmiCapacity`. -/
theorem gmiCapacity_def [Fintype X] [Fintype Y] (W : DiscreteChannel X Y)
    (q : StochasticMetric X Y) (k : ℕ) :
    gmiCapacity W q k = ⨆ P : PMF (Fin k → X), gmiRateSup W q k P := by rfl

/-- Single-letterized `k`-letter expected mismatched information density `(1/k) E[i_{q^k}]`
(the `s = 1, a = 0` specialization of `lmRate`). -/
@[nolint defsWithUnderscore]
def expectedMismatchRate [Fintype X] [Fintype Y] (W : DiscreteChannel X Y)
    (q : StochasticMetric X Y) (k : ℕ) (P : PMF (Fin k → X)) : ℝ := gmiRate W q k P 1

/-- Definitional unfolding of `expectedMismatchRate`. -/
theorem expectedMismatchRate_def [Fintype X] [Fintype Y] (W : DiscreteChannel X Y)
    (q : StochasticMetric X Y) (k : ℕ) (P : PMF (Fin k → X)) :
    expectedMismatchRate W q k P = gmiRate W q k P 1 := by rfl

/-- At blocklength `k = 0`, `expectedMismatchRate` vanishes. -/
@[simp] theorem expectedMismatchRate_zero [Fintype X] [Fintype Y] (W : DiscreteChannel X Y)
    (q : StochasticMetric X Y) (P : PMF (Fin 0 → X)) :
    expectedMismatchRate W q 0 P = 0 := by simp [expectedMismatchRate_def]

/-- `k`-letter supremum of the single-letterized expected mismatched information rate over all
input distributions `P : PMF (Fin k → X)`. -/
@[nolint defsWithUnderscore]
def supExpectedMismatchRate [Fintype X] [Fintype Y] (W : DiscreteChannel X Y)
    (q : StochasticMetric X Y) (k : ℕ) : ℝ :=
  ⨆ P : PMF (Fin k → X), expectedMismatchRate W q k P

/-- Definitional unfolding of `supExpectedMismatchRate`. -/
theorem supExpectedMismatchRate_def [Fintype X] [Fintype Y] (W : DiscreteChannel X Y)
    (q : StochasticMetric X Y) (k : ℕ) :
    supExpectedMismatchRate W q k = ⨆ P : PMF (Fin k → X), expectedMismatchRate W q k P := by
  rfl

private lemma prodMetric_pos_of_dmcExtend_ne_zero (W : DiscreteChannel X Y)
    (q : StochasticMetric X Y) (hq_pos : ∀ x y, W x y ≠ 0 → 0 < q x y)
    {k : ℕ} {x : Fin k → X} {y : Fin k → Y} (hw : dmcExtend k W x y ≠ 0) :
    0 < prodMetric k q x y := by
  rw [dmcExtend_apply, PMF.pi_apply, Finset.prod_ne_zero_iff] at hw
  rw [prodMetric_apply]
  exact Finset.prod_pos fun i hi ↦ hq_pos (x i) (y i) (hw i hi)

private lemma toReal_mismatchedDenom_eq [Fintype α] (P : PMF α) (q : StochasticMetric α β)
    (y : β) : (mismatchedDenom P q y).toReal = ∑ x' : α, (P x').toReal * (q x' y : ℝ) := by
  rw [mismatchedDenom_def, tsum_fintype,
    ENNReal.toReal_sum fun x' _ ↦ ENNReal.mul_ne_top (P.apply_ne_top x') ENNReal.coe_ne_top]
  exact Finset.sum_congr rfl fun x' _ ↦ by rw [ENNReal.toReal_mul, ENNReal.coe_toReal]

private lemma mismatchedDenom_pos_of_joint_ne_zero (P : PMF α) (W : DiscreteChannel α β)
    (q : StochasticMetric α β) (hq_pos : ∀ x y, W x y ≠ 0 → 0 < q x y)
    {x : α} {y : β} (hpx : P x ≠ 0) (hw : W x y ≠ 0) : 0 < mismatchedDenom P q y := by
  have hle : P x * (q x y : ℝ≥0∞) ≤ mismatchedDenom P q y := by
    rw [mismatchedDenom_def]; exact le_tsum (fun x' ↦ P x' * (q x' y : ℝ≥0∞)) x
  exact lt_of_lt_of_le (ENNReal.mul_pos hpx (ENNReal.coe_ne_zero.mpr (hq_pos x y hw).ne')) hle

private lemma mismatchedDenom_ne_top [Finite α] (P : PMF α) (q : StochasticMetric α β)
    (y : β) : mismatchedDenom P q y ≠ ⊤ := by
  let _ : Fintype α := Fintype.ofFinite α
  rw [mismatchedDenom_def, tsum_fintype]
  exact ENNReal.sum_ne_top.mpr fun x' _ ↦
    ENNReal.mul_ne_top (P.apply_ne_top x') ENNReal.coe_ne_top

private lemma channelOutputPMF_toReal_pos_of_joint_ne_zero [Finite α] (P : PMF α)
    (W : DiscreteChannel α β) {x : α} {y : β} (hpx : P x ≠ 0) (hw : W x y ≠ 0) :
    0 < (channelOutputPMF P W y).toReal := by
  let _ : Fintype α := Fintype.ofFinite α
  rw [toReal_channelOutputPMF_apply]
  exact lt_of_lt_of_le
    (mul_pos (ENNReal.toReal_pos hpx (P.apply_ne_top x))
      (ENNReal.toReal_pos hw ((W x).apply_ne_top y)))
    (Finset.single_le_sum (f := fun x' : α ↦ (P x').toReal * (W x' y).toReal)
      (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (Finset.mem_univ x))

private lemma sum_joint_toReal_eq_one [Fintype α] [Fintype β] (P : PMF α)
    (W : DiscreteChannel α β) : ∑ x : α, ∑ y : β, (P x).toReal * (W x y).toReal = 1 := by
  simp_rw [← Finset.mul_sum, fun x ↦ (W x).sum_toReal_eq_one, mul_one, P.sum_toReal_eq_one]

private lemma toReal_mismatchedInfoDensity_eq [Fintype α] (P : PMF α)
    (W : DiscreteChannel α β) (q : StochasticMetric α β)
    (hq_pos : ∀ x y, W x y ≠ 0 → 0 < q x y) {x : α} {y : β} (hjoint : P x * W x y ≠ 0) :
    (mismatchedInfoDensity P q x y).toReal =
      Real.log ((q x y : ℝ) / ∑ x' : α, (P x').toReal * (q x' y : ℝ)) := by
  have hpx := left_ne_zero_of_mul hjoint
  have hw := right_ne_zero_of_mul hjoint
  have hq0 : (q x y : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr (hq_pos x y hw).ne'
  have hden0 := (mismatchedDenom_pos_of_joint_ne_zero P W q hq_pos hpx hw).ne'
  rw [mismatchedInfoDensity_def,
    ENNReal.log_pos_real (ENNReal.div_ne_zero.mpr ⟨hq0, mismatchedDenom_ne_top P q y⟩)
      (ENNReal.div_ne_top ENNReal.coe_ne_top hden0),
    EReal.toReal_coe, ENNReal.toReal_div, ENNReal.coe_toReal, toReal_mismatchedDenom_eq]

/-- Under `hq_pos`, `gmiRate W q k P 1` equals the normalized expectation of
`mismatchedInfoDensity` under `channelJointPMF P (dmcExtend k W)`. -/
theorem gmiRate_one [Fintype X] [Fintype Y] (W : DiscreteChannel X Y)
    (q : StochasticMetric X Y) (hq_pos : ∀ x y, W x y ≠ 0 → 0 < q x y) (k : ℕ)
    (P : PMF (Fin k → X)) :
    gmiRate W q k P 1 =
      (k : ℝ)⁻¹ * ∑' z : (Fin k → X) × (Fin k → Y),
        (channelJointPMF P (dmcExtend k W) z).toReal *
          (mismatchedInfoDensity P (prodMetric k q) z.1 z.2).toReal := by
  rw [gmiRate_apply, tsum_fintype, Fintype.sum_prod_type]
  congr 1; refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  rw [channelJointPMF_apply, ENNReal.toReal_mul]
  by_cases hjoint : P x * dmcExtend k W x y = 0
  · rw [gmiIntegrand_def, lmIntegrand_of_mul_eq_zero _ _ _ _ _ hjoint, mul_zero,
      show (P x).toReal * (dmcExtend k W x y).toReal = 0 by
        rw [← ENNReal.toReal_mul, hjoint, ENNReal.toReal_zero], zero_mul]
  · rw [gmiIntegrand_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hjoint, Real.rpow_one,
      toReal_mismatchedInfoDensity_eq P (dmcExtend k W) (prodMetric k q)
        (fun _ _ hw ↦ prodMetric_pos_of_dmcExtend_ne_zero W q hq_pos hw) hjoint]
    simp_rw [Real.rpow_one]

/-- Under `hq_pos`, `expectedMismatchRate W q k P` equals the normalized expectation of
`(mismatchedInfoDensity P (prodMetric k q) z.1 z.2).toReal`. -/
theorem expectedMismatchRate_eq_tsum [Fintype X] [Fintype Y] (W : DiscreteChannel X Y)
    (q : StochasticMetric X Y) (hq_pos : ∀ x y, W x y ≠ 0 → 0 < q x y) (k : ℕ)
    (P : PMF (Fin k → X)) :
    expectedMismatchRate W q k P =
      (k : ℝ)⁻¹ * ∑' z : (Fin k → X) × (Fin k → Y),
        (channelJointPMF P (dmcExtend k W) z).toReal *
          (mismatchedInfoDensity P (prodMetric k q) z.1 z.2).toReal :=
  gmiRate_one W q hq_pos k P

/-- On a deterministic Dirac input `PMF.pure x₀`, `expectedMismatchRate` vanishes. -/
@[simp] theorem expectedMismatchRate_pure [Fintype X] [Fintype Y] (W : DiscreteChannel X Y)
    (q : StochasticMetric X Y) (k : ℕ) (x₀ : Fin k → X) :
    expectedMismatchRate W q k (PMF.pure x₀) = 0 := by
  classical
  rw [expectedMismatchRate_def, gmiRate_apply, Finset.sum_eq_single x₀
    (fun _ _ hx ↦ by simp [PMF.pure_apply, hx]) (fun hx ↦ absurd (Finset.mem_univ x₀) hx)]
  have hsum : ∑ y : Fin k → Y, ((PMF.pure x₀) x₀).toReal * (dmcExtend k W x₀ y).toReal *
      gmiIntegrand (PMF.pure x₀) (dmcExtend k W) (prodMetric k q) 1 x₀ y = 0 :=
    Finset.sum_eq_zero fun y _ ↦ by
      rw [gmiIntegrand_apply]; split_ifs
      · simp
      · have hden : (∑ x' : Fin k → X,
            ((PMF.pure x₀) x').toReal * (prodMetric k q x' y : ℝ) ^ (1 : ℝ)) =
            (prodMetric k q x₀ y : ℝ) := by
          rw [Finset.sum_eq_single x₀ (fun _ _ hx' ↦ by simp [PMF.pure_apply, hx'])
            (fun hx ↦ absurd (Finset.mem_univ x₀) hx)]
          simp [PMF.pure_apply]
        rw [hden, Real.rpow_one]; simp
  rw [hsum, mul_zero]

end KLetterRates

/-! ### Support-cardinality upper bound (Observation 4) and `BddAbove` -/

section SupportAndUpperBounds

variable {α X Y : Type*}

private lemma lmIntegrand_le_neg_log_pmf {β : Type*} [Fintype α] (P : PMF α)
    (W : DiscreteChannel α β) (q : StochasticMetric α β)
    (hq_pos : ∀ x y, W x y ≠ 0 → 0 < q x y) (s : ℝ) (a : α → ℝ) (x : α) (y : β) :
    (P x).toReal * (W x y).toReal * lmIntegrand P W q s a x y ≤
      (P x).toReal * (W x y).toReal * (-Real.log (P x).toReal) := by
  by_cases hjoint : P x * W x y = 0
  · have htr0 : (P x).toReal * (W x y).toReal = 0 := by
      rw [← ENNReal.toReal_mul, hjoint, ENNReal.toReal_zero]
    simp [htr0]
  · have hpx := left_ne_zero_of_mul hjoint; have hw := right_ne_zero_of_mul hjoint
    have hpx_pos := ENNReal.toReal_pos hpx (P.apply_ne_top x)
    have hw_pos := ENNReal.toReal_pos hw ((W x).apply_ne_top y)
    let w : α → ℝ := fun x' ↦ (q x' y : ℝ) ^ s * Real.exp (a x')
    have hw_x_pos : 0 < w x := mul_pos
      (Real.rpow_pos_of_pos (NNReal.coe_pos.mpr (hq_pos x y hw)) s) (Real.exp_pos (a x))
    have hle_D : (P x).toReal * w x ≤ ∑ x' : α, (P x').toReal * w x' :=
      Finset.single_le_sum (f := fun x' : α ↦ (P x').toReal * w x') (fun x' _ ↦
        mul_nonneg ENNReal.toReal_nonneg (mul_nonneg (Real.rpow_nonneg (NNReal.coe_nonneg _) s)
          (Real.exp_pos (a x')).le)) (Finset.mem_univ x)
    have hD_pos : 0 < ∑ x' : α, (P x').toReal * w x' :=
      lt_of_lt_of_le (mul_pos hpx_pos hw_x_pos) hle_D
    have hlog_le : Real.log (w x / ∑ x' : α, (P x').toReal * w x') ≤ -Real.log (P x).toReal := by
      rw [← Real.log_inv]
      exact Real.log_le_log (div_pos hw_x_pos hD_pos)
        ((div_le_iff₀ hD_pos).mpr (by rw [← div_eq_inv_mul, le_div_iff₀' hpx_pos]; exact hle_D))
    rw [lmIntegrand_def, ite_eq_right_iff.mpr fun h ↦ absurd h hjoint]
    exact mul_le_mul_of_nonneg_left hlog_le (mul_nonneg hpx_pos.le hw_pos.le)

/-- **Section 4.C Observation 4 (entropy bound)**: for every `k : ℕ`, input distribution `P`,
exponent `s : ℝ`, and cost function `a`, `lmRate W q k P s a ≤ k⁻¹ * pmfShannonEntropyReal P`.
-/
theorem lmRate_le_inv_mul_pmfShannonEntropyReal [Fintype X] [Fintype Y]
    (W : DiscreteChannel X Y) (q : StochasticMetric X Y)
    (hq_pos : ∀ x y, W x y ≠ 0 → 0 < q x y) (k : ℕ) (P : PMF (Fin k → X)) (s : ℝ)
    (a : (Fin k → X) → ℝ) : lmRate W q k P s a ≤ (k : ℝ)⁻¹ * pmfShannonEntropyReal P := by
  rw [lmRate_def]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg k))
  have hrow : ∀ x : Fin k → X, (∑ y : Fin k → Y, (P x).toReal * (dmcExtend k W x y).toReal *
      lmIntegrand P (dmcExtend k W) (prodMetric k q) s a x y) ≤ Real.negMulLog (P x).toReal :=
    fun x ↦ (Finset.sum_le_sum fun y _ ↦ lmIntegrand_le_neg_log_pmf P (dmcExtend k W)
      (prodMetric k q) (fun _ _ hw ↦ prodMetric_pos_of_dmcExtend_ne_zero W q hq_pos hw)
      s a x y).trans_eq <| by
        have h : ∀ y : Fin k → Y, (P x).toReal * (dmcExtend k W x y).toReal *
            (-Real.log (P x).toReal) = (dmcExtend k W x y).toReal * Real.negMulLog (P x).toReal :=
          fun y ↦ by rw [Real.negMulLog_def]; ring
        simp_rw [h, ← Finset.sum_mul, (dmcExtend k W x).sum_toReal_eq_one, one_mul]
  exact (Finset.sum_le_sum fun x _ ↦ hrow x).trans_eq (pmfShannonEntropyReal_def P).symm

/-- Shannon entropy of `P : PMF α` on a finite type is at most `log |supp(P)|`. -/
theorem pmfShannonEntropyReal_le_log_ncard_support [Fintype α] (P : PMF α) :
    pmfShannonEntropyReal P ≤ Real.log (P.support.ncard : ℝ) := by
  classical
  let _ : Fintype P.support := Subtype.fintype (· ∈ P.support)
  have hcard : (Fintype.card P.support : ℝ) = (P.support.ncard : ℝ) := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have hent_eq : pmfShannonEntropyReal P = pmfShannonEntropyReal P.restrictSupport := by
    rw [pmfShannonEntropyReal_def, pmfShannonEntropyReal_def,
      ← Fintype.sum_subtype_add_sum_subtype (· ∈ P.support)
        (fun x ↦ Real.negMulLog (P x).toReal)]
    have h0 : ∑ x : {x : α // ¬ x ∈ P.support}, Real.negMulLog (P x.1).toReal = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by simp [(P.apply_eq_zero_iff x.1).mpr x.2]
    rw [h0, add_zero]
    exact Finset.sum_congr rfl fun x _ ↦ by simp [PMF.restrictSupport_apply]
  rw [hent_eq, ← hcard]
  exact pmfShannonEntropyReal_le_log_card P.restrictSupport

/-- **Section 4.C Observation 4 (support bound on `lmRate`)**: `lmRate W q k P s a ≤
k⁻¹ * Real.log (P.support.ncard : ℝ)` for every `k`, `P`, `s`, and `a`. -/
theorem lmRate_le_inv_mul_log_ncard_support [Fintype X] [Fintype Y]
    (W : DiscreteChannel X Y) (q : StochasticMetric X Y)
    (hq_pos : ∀ x y, W x y ≠ 0 → 0 < q x y) (k : ℕ) (P : PMF (Fin k → X)) (s : ℝ)
    (a : (Fin k → X) → ℝ) : lmRate W q k P s a ≤ (k : ℝ)⁻¹ * Real.log (P.support.ncard : ℝ) :=
  (lmRate_le_inv_mul_pmfShannonEntropyReal W q hq_pos k P s a).trans
    (mul_le_mul_of_nonneg_left (pmfShannonEntropyReal_le_log_ncard_support P)
      (inv_nonneg.mpr (Nat.cast_nonneg k)))

private lemma inv_mul_log_ncard_le_log_card [Fintype X] [Nonempty X] (k : ℕ)
    (P : PMF (Fin k → X)) :
    (k : ℝ)⁻¹ * Real.log (P.support.ncard : ℝ) ≤ Real.log (Fintype.card X : ℝ) := by
  by_cases hk0 : k = 0
  · subst hk0; simpa using Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos)
  · have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
    have hle_univ : P.support.ncard ≤ Fintype.card (Fin k → X) :=
      (Set.ncard_le_ncard (Set.subset_univ P.support)).trans_eq
        (by rw [Set.ncard_univ, Nat.card_eq_fintype_card])
    have hlog := Real.log_le_log (Nat.cast_pos.mpr P.support_nonempty.ncard_pos)
      ((Nat.cast_le.mpr hle_univ).trans_eq (by simp [Fintype.card_fin]) :
        (P.support.ncard : ℝ) ≤ (Fintype.card X : ℝ) ^ k)
    rw [Real.log_pow] at hlog
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    calc (k : ℝ)⁻¹ * Real.log (P.support.ncard : ℝ)
        ≤ (k : ℝ)⁻¹ * ((k : ℝ) * Real.log (Fintype.card X : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hk_pos.le)
      _ = Real.log (Fintype.card X : ℝ) := by field_simp [hk_pos.ne']

/-- Every `lmRate` is at most `Real.log (Fintype.card X : ℝ)`. -/
theorem lmRate_le_log_card [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) (q : StochasticMetric X Y)
    (hq_pos : ∀ x y, W x y ≠ 0 → 0 < q x y) (k : ℕ) (P : PMF (Fin k → X)) (s : ℝ)
    (a : (Fin k → X) → ℝ) : lmRate W q k P s a ≤ Real.log (Fintype.card X : ℝ) :=
  (lmRate_le_inv_mul_log_ncard_support W q hq_pos k P s a).trans
    (inv_mul_log_ncard_le_log_card k P)

/-- Upper bound
`lmRate W q k P s a ≤ k⁻¹ * (channelMutualInfo P (dmcExtend k W) * Real.log 2)`. -/
theorem lmRate_le_inv_mul_channelMutualInfo [Fintype X] [Fintype Y]
    (W : DiscreteChannel X Y) (q : StochasticMetric X Y)
    (hq_pos : ∀ x y, W x y ≠ 0 → 0 < q x y) (k : ℕ) (P : PMF (Fin k → X)) (s : ℝ)
    (a : (Fin k → X) → ℝ) :
    lmRate W q k P s a ≤ (k : ℝ)⁻¹ * (channelMutualInfo P (dmcExtend k W) * Real.log 2) := by
  have hlog2 : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [lmRate_def, channelMutualInfo_eq_sum]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg k))
  have hmi_eq : (∑ x : Fin k → X, ∑ y : Fin k → Y, (P x).toReal * (dmcExtend k W x y).toReal *
      Real.logb 2 ((dmcExtend k W x y).toReal /
        (channelOutputPMF P (dmcExtend k W) y).toReal)) * Real.log 2 =
      ∑ x : Fin k → X, ∑ y : Fin k → Y, (P x).toReal * (dmcExtend k W x y).toReal *
        Real.log ((dmcExtend k W x y).toReal /
          (channelOutputPMF P (dmcExtend k W) y).toReal) := by
    simp_rw [Finset.sum_mul, Real.logb]
    exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by field_simp [hlog2]
  rw [hmi_eq]
  let w : (Fin k → X) → (Fin k → Y) → ℝ := fun x y ↦
    (prodMetric k q x y : ℝ) ^ s * Real.exp (a x)
  let D : (Fin k → Y) → ℝ := fun y ↦ ∑ x' : Fin k → X, (P x').toReal * w x' y
  have hw_nn : ∀ x y, 0 ≤ w x y := fun x y ↦
    mul_nonneg (Real.rpow_nonneg (NNReal.coe_nonneg _) s) (Real.exp_pos (a x)).le
  have hD_nn : ∀ y, 0 ≤ D y := fun y ↦
    Finset.sum_nonneg fun x' _ ↦ mul_nonneg ENNReal.toReal_nonneg (hw_nn x' y)
  let bound : (Fin k → X) → (Fin k → Y) → ℝ := fun x y ↦
    if D y = 0 then 0
    else (P x).toReal * w x y * (channelOutputPMF P (dmcExtend k W) y).toReal / D y
  have hpt : ∀ x y, (P x).toReal * (dmcExtend k W x y).toReal *
        lmIntegrand P (dmcExtend k W) (prodMetric k q) s a x y -
      (P x).toReal * (dmcExtend k W x y).toReal *
        Real.log ((dmcExtend k W x y).toReal /
          (channelOutputPMF P (dmcExtend k W) y).toReal) ≤
      bound x y - (P x).toReal * (dmcExtend k W x y).toReal := fun x y ↦ by
    by_cases hjoint : P x * dmcExtend k W x y = 0
    · have htr0 : (P x).toReal * (dmcExtend k W x y).toReal = 0 := by
        rw [← ENNReal.toReal_mul, hjoint, ENNReal.toReal_zero]
      simp only [htr0, zero_mul, sub_zero, bound]
      split_ifs
      · exact le_rfl
      · exact div_nonneg (mul_nonneg (mul_nonneg ENNReal.toReal_nonneg (hw_nn x y))
          ENNReal.toReal_nonneg) (hD_nn y)
    · have hpx := left_ne_zero_of_mul hjoint; have hw := right_ne_zero_of_mul hjoint
      have hpx_pos := ENNReal.toReal_pos hpx (P.apply_ne_top x)
      have hw_pos := ENNReal.toReal_pos hw ((dmcExtend k W x).apply_ne_top y)
      have hpy_pos := channelOutputPMF_toReal_pos_of_joint_ne_zero P (dmcExtend k W) hpx hw
      have hwx_pos : 0 < w x y := mul_pos (Real.rpow_pos_of_pos
        (NNReal.coe_pos.mpr (prodMetric_pos_of_dmcExtend_ne_zero W q hq_pos hw)) s)
        (Real.exp_pos (a x))
      have hD_pos : 0 < D y := lt_of_lt_of_le (mul_pos hpx_pos hwx_pos)
        (Finset.single_le_sum (f := fun x' ↦ (P x').toReal * w x' y)
          (fun x' _ ↦ mul_nonneg ENNReal.toReal_nonneg (hw_nn x' y)) (Finset.mem_univ x))
      have hlog := Real.log_le_sub_one_of_pos (show 0 < (w x y *
        (channelOutputPMF P (dmcExtend k W) y).toReal) /
          ((dmcExtend k W x y).toReal * D y) by positivity)
      have hlog_eq : Real.log ((w x y * (channelOutputPMF P (dmcExtend k W) y).toReal) /
            ((dmcExtend k W x y).toReal * D y)) =
          Real.log (w x y / D y) - Real.log ((dmcExtend k W x y).toReal /
            (channelOutputPMF P (dmcExtend k W) y).toReal) := by
        rw [Real.log_div (mul_pos hwx_pos hpy_pos).ne' (mul_pos hw_pos hD_pos).ne',
          Real.log_mul hwx_pos.ne' hpy_pos.ne', Real.log_mul hw_pos.ne' hD_pos.ne',
          Real.log_div hwx_pos.ne' hD_pos.ne', Real.log_div hw_pos.ne' hpy_pos.ne']; ring
      rw [lmIntegrand_def, ite_eq_right_iff.mpr fun h ↦ absurd h hjoint]
      have hmul := mul_le_mul_of_nonneg_left (hlog_eq ▸ hlog) (mul_pos hpx_pos hw_pos).le
      rw [show bound x y = (P x).toReal * w x y *
        (channelOutputPMF P (dmcExtend k W) y).toReal / D y from
          ite_eq_right_iff.mpr fun h ↦ absurd h hD_pos.ne']
      have hcalc : (P x).toReal * (dmcExtend k W x y).toReal *
            ((w x y * (channelOutputPMF P (dmcExtend k W) y).toReal) /
              ((dmcExtend k W x y).toReal * D y) - 1) =
          (P x).toReal * w x y * (channelOutputPMF P (dmcExtend k W) y).toReal / D y -
            (P x).toReal * (dmcExtend k W x y).toReal := by
        field_simp [hw_pos.ne', hD_pos.ne']
      linarith
  have hbound_sum : ∑ x : Fin k → X, ∑ y : Fin k → Y, bound x y ≤ 1 := by
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum fun y _ ↦ ?_).trans_eq
      (channelOutputPMF P (dmcExtend k W)).sum_toReal_eq_one
    dsimp only [bound]
    by_cases hD0 : D y = 0
    · simp [hD0, ENNReal.toReal_nonneg]
    · simp_rw [ite_eq_right_iff.mpr fun h ↦ absurd h hD0, ← Finset.sum_div, ← Finset.sum_mul]
      change D y * (channelOutputPMF P (dmcExtend k W) y).toReal / D y ≤ _
      rw [mul_div_cancel_left₀ _ hD0]
  have hsum_le : (∑ x : Fin k → X, ∑ y : Fin k → Y,
      (P x).toReal * (dmcExtend k W x y).toReal *
        lmIntegrand P (dmcExtend k W) (prodMetric k q) s a x y) -
      (∑ x : Fin k → X, ∑ y : Fin k → Y, (P x).toReal * (dmcExtend k W x y).toReal *
        Real.log ((dmcExtend k W x y).toReal /
          (channelOutputPMF P (dmcExtend k W) y).toReal)) ≤
      (∑ x : Fin k → X, ∑ y : Fin k → Y, bound x y) -
        ∑ x : Fin k → X, ∑ y : Fin k → Y, (P x).toReal * (dmcExtend k W x y).toReal := by
    simp_rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ hpt x y
  have hjs := sum_joint_toReal_eq_one P (dmcExtend k W)
  linarith

private lemma bddAbove_lmRate_a [Fintype X] [Fintype Y] (W : DiscreteChannel X Y)
    (q : StochasticMetric X Y) (hq_pos : ∀ x y, W x y ≠ 0 → 0 < q x y)
    (k : ℕ) (P : PMF (Fin k → X)) (s : ℝ) :
    BddAbove (Set.range fun a : (Fin k → X) → ℝ ↦ lmRate W q k P s a) :=
  ⟨(k : ℝ)⁻¹ * pmfShannonEntropyReal P,
    by rintro _ ⟨a, rfl⟩; exact lmRate_le_inv_mul_pmfShannonEntropyReal W q hq_pos k P s a⟩

private lemma bddAbove_lmRateSup_s [Fintype X] [Fintype Y] (W : DiscreteChannel X Y)
    (q : StochasticMetric X Y) (hq_pos : ∀ x y, W x y ≠ 0 → 0 < q x y)
    (k : ℕ) (P : PMF (Fin k → X)) :
    BddAbove (Set.range fun s : Set.Ioc (0 : ℝ) 1 ↦ ⨆ a, lmRate W q k P s.1 a) :=
  ⟨(k : ℝ)⁻¹ * pmfShannonEntropyReal P, by
    rintro _ ⟨s, rfl⟩
    exact ciSup_le fun a ↦ lmRate_le_inv_mul_pmfShannonEntropyReal W q hq_pos k P s.1 a⟩

private lemma bddAbove_gmiRate_s [Fintype X] [Fintype Y] (W : DiscreteChannel X Y)
    (q : StochasticMetric X Y) (hq_pos : ∀ x y, W x y ≠ 0 → 0 < q x y)
    (k : ℕ) (P : PMF (Fin k → X)) :
    BddAbove (Set.range fun s : Set.Ioc (0 : ℝ) 1 ↦ gmiRate W q k P s.1) :=
  ⟨(k : ℝ)⁻¹ * pmfShannonEntropyReal P,
    by rintro _ ⟨s, rfl⟩; exact lmRate_le_inv_mul_pmfShannonEntropyReal W q hq_pos k P s.1 0⟩

/-- `BddAbove` for `Set.range (expectedMismatchRate W q k)`. -/
theorem bddAbove_expectedMismatchRate_range [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) (q : StochasticMetric X Y) (hq_pos : ∀ x y, W x y ≠ 0 → 0 < q x y)
    (k : ℕ) : BddAbove (Set.range fun P : PMF (Fin k → X) ↦ expectedMismatchRate W q k P) :=
  ⟨Real.log (Fintype.card X : ℝ),
    by rintro _ ⟨P, rfl⟩; exact lmRate_le_log_card W q hq_pos k P 1 0⟩

/-- `BddAbove` for `Set.range (gmiRateSup W q k)`. -/
theorem bddAbove_gmiRateSup_range [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) (q : StochasticMetric X Y) (hq_pos : ∀ x y, W x y ≠ 0 → 0 < q x y)
    (k : ℕ) : BddAbove (Set.range fun P : PMF (Fin k → X) ↦ gmiRateSup W q k P) :=
  ⟨Real.log (Fintype.card X : ℝ),
    by rintro _ ⟨P, rfl⟩; exact ciSup_le fun s ↦ lmRate_le_log_card W q hq_pos k P s.1 0⟩

/-- `BddAbove` for `Set.range (lmRateSup W q k)`. -/
theorem bddAbove_lmRateSup_range [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) (q : StochasticMetric X Y) (hq_pos : ∀ x y, W x y ≠ 0 → 0 < q x y)
    (k : ℕ) : BddAbove (Set.range fun P : PMF (Fin k → X) ↦ lmRateSup W q k P) :=
  ⟨Real.log (Fintype.card X : ℝ), by
    rintro _ ⟨P, rfl⟩
    exact ciSup_le fun s ↦ ciSup_le fun a ↦ lmRate_le_log_card W q hq_pos k P s.1 a⟩

/-- For any `s ∈ (0, 1]`, `gmiRate W q k P s ≤ lmRateSup W q k P`. -/
theorem gmiRate_le_lmRateSup [Fintype X] [Fintype Y] (W : DiscreteChannel X Y)
    (q : StochasticMetric X Y) (hq_pos : ∀ x y, W x y ≠ 0 → 0 < q x y) (k : ℕ)
    (P : PMF (Fin k → X)) {s : ℝ} (hs : s ∈ Set.Ioc (0 : ℝ) 1) :
    gmiRate W q k P s ≤ lmRateSup W q k P :=
  (le_ciSup (bddAbove_lmRate_a W q hq_pos k P s) 0).trans
    (le_ciSup (bddAbove_lmRateSup_s W q hq_pos k P) ⟨s, hs⟩)

/-- For every input distribution `P`, `gmiRateSup W q k P ≤ lmRateSup W q k P`. -/
theorem gmiRateSup_le_lmRateSup [Fintype X] [Fintype Y] (W : DiscreteChannel X Y)
    (q : StochasticMetric X Y) (hq_pos : ∀ x y, W x y ≠ 0 → 0 < q x y) (k : ℕ)
    (P : PMF (Fin k → X)) : gmiRateSup W q k P ≤ lmRateSup W q k P :=
  ciSup_le fun s ↦ gmiRate_le_lmRateSup W q hq_pos k P s.2

/-- **Section 4.C Observation 4**: `lmRateSup W q k P ≤ k⁻¹ * Real.log (P.support.ncard : ℝ)`. -/
theorem lmRateSup_le_inv_mul_log_ncard_support [Fintype X] [Fintype Y] (W : DiscreteChannel X Y)
    (q : StochasticMetric X Y) (hq_pos : ∀ x y, W x y ≠ 0 → 0 < q x y) (k : ℕ)
    (P : PMF (Fin k → X)) : lmRateSup W q k P ≤ (k : ℝ)⁻¹ * Real.log (P.support.ncard : ℝ) :=
  ciSup_le fun s ↦ ciSup_le fun a ↦ lmRate_le_inv_mul_log_ncard_support W q hq_pos k P s.1 a

/-- **Section 4.C Observation 4**: `gmiRateSup W q k P ≤ k⁻¹ * Real.log (P.support.ncard : ℝ)`.
-/
theorem gmiRateSup_le_inv_mul_log_ncard_support [Fintype X] [Fintype Y] (W : DiscreteChannel X Y)
    (q : StochasticMetric X Y) (hq_pos : ∀ x y, W x y ≠ 0 → 0 < q x y) (k : ℕ)
    (P : PMF (Fin k → X)) : gmiRateSup W q k P ≤ (k : ℝ)⁻¹ * Real.log (P.support.ncard : ℝ) :=
  (gmiRateSup_le_lmRateSup W q hq_pos k P).trans
    (lmRateSup_le_inv_mul_log_ncard_support W q hq_pos k P)

/-- `lmRateSup W q k P ≤ Real.log (Fintype.card X : ℝ)`. -/
theorem lmRateSup_le_log_card [Fintype X] [Nonempty X] [Fintype Y] (W : DiscreteChannel X Y)
    (q : StochasticMetric X Y) (hq_pos : ∀ x y, W x y ≠ 0 → 0 < q x y) (k : ℕ)
    (P : PMF (Fin k → X)) : lmRateSup W q k P ≤ Real.log (Fintype.card X : ℝ) :=
  (lmRateSup_le_inv_mul_log_ncard_support W q hq_pos k P).trans
    (inv_mul_log_ncard_le_log_card k P)

/-- `gmiRateSup W q k P ≤ Real.log (Fintype.card X : ℝ)`. -/
theorem gmiRateSup_le_log_card [Fintype X] [Nonempty X] [Fintype Y] (W : DiscreteChannel X Y)
    (q : StochasticMetric X Y) (hq_pos : ∀ x y, W x y ≠ 0 → 0 < q x y) (k : ℕ)
    (P : PMF (Fin k → X)) : gmiRateSup W q k P ≤ Real.log (Fintype.card X : ℝ) :=
  (gmiRateSup_le_lmRateSup W q hq_pos k P).trans (lmRateSup_le_log_card W q hq_pos k P)

/-- `expectedMismatchRate W q k P ≤ gmiRateSup W q k P`. -/
theorem expectedMismatchRate_le_gmiRateSup [Fintype X] [Fintype Y] (W : DiscreteChannel X Y)
    (q : StochasticMetric X Y) (hq_pos : ∀ x y, W x y ≠ 0 → 0 < q x y) (k : ℕ)
    (P : PMF (Fin k → X)) : expectedMismatchRate W q k P ≤ gmiRateSup W q k P :=
  le_ciSup (bddAbove_gmiRate_s W q hq_pos k P) ⟨1, zero_lt_one, le_rfl⟩

/-- `supExpectedMismatchRate W q k ≤ gmiCapacity W q k`. -/
theorem supExpectedMismatchRate_le_gmiCapacity [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) (q : StochasticMetric X Y) (hq_pos : ∀ x y, W x y ≠ 0 → 0 < q x y)
    (k : ℕ) : supExpectedMismatchRate W q k ≤ gmiCapacity W q k :=
  ciSup_le fun P ↦ (expectedMismatchRate_le_gmiRateSup W q hq_pos k P).trans
    (le_ciSup (bddAbove_gmiRateSup_range W q hq_pos k) P)

/-- `gmiCapacity W q k ≤ lmCapacity W q k`. -/
theorem gmiCapacity_le_lmCapacity [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) (q : StochasticMetric X Y) (hq_pos : ∀ x y, W x y ≠ 0 → 0 < q x y)
    (k : ℕ) : gmiCapacity W q k ≤ lmCapacity W q k :=
  ciSup_le fun P ↦ (gmiRateSup_le_lmRateSup W q hq_pos k P).trans
    (le_ciSup (bddAbove_lmRateSup_range W q hq_pos k) P)

/-- `lmCapacity W q k ≤ Real.log (Fintype.card X : ℝ)`. -/
theorem lmCapacity_le_log_card [Fintype X] [Nonempty X] [Fintype Y] (W : DiscreteChannel X Y)
    (q : StochasticMetric X Y) (hq_pos : ∀ x y, W x y ≠ 0 → 0 < q x y) (k : ℕ) :
    lmCapacity W q k ≤ Real.log (Fintype.card X : ℝ) :=
  ciSup_le fun P ↦ lmRateSup_le_log_card W q hq_pos k P

/-- For every `1 ≤ k`, `lmRateSup W q k P ≤ infoCapacity W * Real.log 2`. -/
theorem lmRateSup_le_infoCapacity [Fintype X] [Fintype Y] (W : DiscreteChannel X Y)
    (q : StochasticMetric X Y) (hq_pos : ∀ x y, W x y ≠ 0 → 0 < q x y) {k : ℕ} (hk : 1 ≤ k)
    (P : PMF (Fin k → X)) : lmRateSup W q k P ≤ infoCapacity W * Real.log 2 := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  refine ciSup_le fun s ↦ ciSup_le fun a ↦ ?_
  calc lmRate W q k P s.1 a
      ≤ (k : ℝ)⁻¹ * (channelMutualInfo P (dmcExtend k W) * Real.log 2) :=
        lmRate_le_inv_mul_channelMutualInfo W q hq_pos k P s.1 a
    _ ≤ (k : ℝ)⁻¹ * (((k : ℝ) * infoCapacity W) * Real.log 2) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (channelMutualInfo_dmcExtend_le_mul_infoCapacity k W P)
          (Real.log_pos (by norm_num)).le) (inv_nonneg.mpr hk_pos.le)
    _ = infoCapacity W * Real.log 2 := by field_simp [hk_pos.ne']

/-- For every `1 ≤ k`, `lmCapacity W q k ≤ infoCapacity W * Real.log 2`. -/
theorem lmCapacity_le_infoCapacity [Fintype X] [Nonempty X] [Fintype Y] (W : DiscreteChannel X Y)
    (q : StochasticMetric X Y) (hq_pos : ∀ x y, W x y ≠ 0 → 0 < q x y) {k : ℕ} (hk : 1 ≤ k) :
    lmCapacity W q k ≤ infoCapacity W * Real.log 2 :=
  ciSup_le fun P ↦ lmRateSup_le_infoCapacity W q hq_pos hk P

end SupportAndUpperBounds

/-! ### Superadditivity and Fekete convergence of `supExpectedMismatchRate` -/

section SuperadditivityAndFekete

variable {α β X Y : Type*}

/-- Nonnegativity of `supExpectedMismatchRate` via Dirac inputs `PMF.pure`. -/
theorem zero_le_supExpectedMismatchRate [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) (q : StochasticMetric X Y)
    (hq_pos : ∀ x y, W x y ≠ 0 → 0 < q x y) (k : ℕ) :
    0 ≤ supExpectedMismatchRate W q k := by
  let x₀ : Fin k → X := fun _ ↦ Classical.arbitrary X
  rw [← expectedMismatchRate_pure W q k x₀]
  exact le_ciSup (bddAbove_expectedMismatchRate_range W q hq_pos k) (PMF.pure x₀)

private def concatEquiv (m n : ℕ) (γ : Type*) :
    (Fin m → γ) × (Fin n → γ) ≃ (Fin (m + n) → γ) where
  toFun uv := Sum.elim uv.1 uv.2 ∘ finSumFinEquiv.symm
  invFun w := (fun i ↦ w (finSumFinEquiv (.inl i)), fun j ↦ w (finSumFinEquiv (.inr j)))
  left_inv uv := by ext i <;> simp
  right_inv w := by
    ext t
    rcases h : finSumFinEquiv.symm t with i | j <;> simp [finSumFinEquiv.symm_apply_eq.mp h]

private lemma concatEquiv_prod_dmcExtend (m n : ℕ) (W : DiscreteChannel X Y)
    (x₁ : Fin m → X) (x₂ : Fin n → X) (y₁ : Fin m → Y) (y₂ : Fin n → Y) :
    dmcExtend (m + n) W (concatEquiv m n X (x₁, x₂)) (concatEquiv m n Y (y₁, y₂)) =
      dmcExtend m W x₁ y₁ * dmcExtend n W x₂ y₂ := by
  rw [dmcExtend_apply, dmcExtend_apply, dmcExtend_apply, PMF.pi_apply, PMF.pi_apply,
    PMF.pi_apply, ← finSumFinEquiv.prod_comp, Fintype.prod_sum_type]
  congr 1 <;> refine Finset.prod_congr rfl fun i _ ↦ by simp [concatEquiv]

private lemma concatEquiv_prodMetric (m n : ℕ) (q : StochasticMetric X Y)
    (x₁ : Fin m → X) (x₂ : Fin n → X) (y₁ : Fin m → Y) (y₂ : Fin n → Y) :
    prodMetric (m + n) q (concatEquiv m n X (x₁, x₂)) (concatEquiv m n Y (y₁, y₂)) =
      prodMetric m q x₁ y₁ * prodMetric n q x₂ y₂ := by
  rw [prodMetric_apply, prodMetric_apply, prodMetric_apply, ← finSumFinEquiv.prod_comp,
    Fintype.prod_sum_type]
  congr 1 <;> refine Finset.prod_congr rfl fun i _ ↦ by simp [concatEquiv]

private lemma map_concatEquiv_prod_apply (m n : ℕ) (P₁ : PMF (Fin m → X))
    (P₂ : PMF (Fin n → X)) (x₁ : Fin m → X) (x₂ : Fin n → X) :
    ((P₁.prod P₂).map (concatEquiv m n X)) (concatEquiv m n X (x₁, x₂)) = P₁ x₁ * P₂ x₂ := by
  classical
  rw [PMF.map_apply, tsum_eq_single (x₁, x₂)]
  · simp
  · intro z hz; simp only [PMF.prod_apply, ite_eq_right_iff, mul_eq_zero]
    intro heq; exact False.elim (hz ((concatEquiv m n X).injective heq.symm))

private lemma sum_concat_prodMetric_denom [Fintype X] (m n : ℕ) (q : StochasticMetric X Y)
    (P₁ : PMF (Fin m → X)) (P₂ : PMF (Fin n → X)) (y₁ : Fin m → Y) (y₂ : Fin n → Y) :
    (∑ x : Fin (m + n) → X, (((P₁.prod P₂).map (concatEquiv m n X)) x).toReal *
        (prodMetric (m + n) q x (concatEquiv m n Y (y₁, y₂)) : ℝ)) =
      (∑ x₁ : Fin m → X, (P₁ x₁).toReal * (prodMetric m q x₁ y₁ : ℝ)) *
        (∑ x₂ : Fin n → X, (P₂ x₂).toReal * (prodMetric n q x₂ y₂ : ℝ)) := by
  rw [← (concatEquiv m n X).sum_comp, Fintype.sum_prod_type]
  have hterm : ∀ (x₁ : Fin m → X) (x₂ : Fin n → X),
      (((P₁.prod P₂).map (concatEquiv m n X)) (concatEquiv m n X (x₁, x₂))).toReal *
        (prodMetric (m + n) q (concatEquiv m n X (x₁, x₂)) (concatEquiv m n Y (y₁, y₂)) : ℝ) =
      ((P₁ x₁).toReal * (prodMetric m q x₁ y₁ : ℝ)) *
        ((P₂ x₂).toReal * (prodMetric n q x₂ y₂ : ℝ)) := fun x₁ x₂ ↦ by
    rw [map_concatEquiv_prod_apply, concatEquiv_prodMetric, ENNReal.toReal_mul, NNReal.coe_mul]
    ring
  simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul]

private lemma gmiTerm_zero_of_joint_eq_zero [Fintype α] (P : PMF α) (W : DiscreteChannel α β)
    (q : StochasticMetric α β) {x : α} {y : β} (h : P x * W x y = 0) :
    (P x).toReal * (W x y).toReal * gmiIntegrand P W q 1 x y = 0 := by
  rw [gmiIntegrand_def, lmIntegrand_of_mul_eq_zero _ _ _ _ _ h, mul_zero]

private lemma gmiIntegrand_concat [Fintype X] (W : DiscreteChannel X Y) (q : StochasticMetric X Y)
    (hq_pos : ∀ x y, W x y ≠ 0 → 0 < q x y) {m n : ℕ} (P₁ : PMF (Fin m → X))
    (P₂ : PMF (Fin n → X)) {x₁ : Fin m → X} {x₂ : Fin n → X} {y₁ : Fin m → Y} {y₂ : Fin n → Y}
    (hj1 : P₁ x₁ * dmcExtend m W x₁ y₁ ≠ 0) (hj2 : P₂ x₂ * dmcExtend n W x₂ y₂ ≠ 0) :
    gmiIntegrand ((P₁.prod P₂).map (concatEquiv m n X)) (dmcExtend (m + n) W)
        (prodMetric (m + n) q) 1 (concatEquiv m n X (x₁, x₂)) (concatEquiv m n Y (y₁, y₂)) =
      gmiIntegrand P₁ (dmcExtend m W) (prodMetric m q) 1 x₁ y₁ +
        gmiIntegrand P₂ (dmcExtend n W) (prodMetric n q) 1 x₂ y₂ := by
  have hj12 : ((P₁.prod P₂).map (concatEquiv m n X)) (concatEquiv m n X (x₁, x₂)) *
      dmcExtend (m + n) W (concatEquiv m n X (x₁, x₂)) (concatEquiv m n Y (y₁, y₂)) ≠ 0 := by
    rw [map_concatEquiv_prod_apply, concatEquiv_prod_dmcExtend,
      show P₁ x₁ * P₂ x₂ * (dmcExtend m W x₁ y₁ * dmcExtend n W x₂ y₂) =
        (P₁ x₁ * dmcExtend m W x₁ y₁) * (P₂ x₂ * dmcExtend n W x₂ y₂) by ring]
    exact mul_ne_zero hj1 hj2
  have hq1 : 0 < (prodMetric m q x₁ y₁ : ℝ) := NNReal.coe_pos.mpr
    (prodMetric_pos_of_dmcExtend_ne_zero W q hq_pos (right_ne_zero_of_mul hj1))
  have hq2 : 0 < (prodMetric n q x₂ y₂ : ℝ) := NNReal.coe_pos.mpr
    (prodMetric_pos_of_dmcExtend_ne_zero W q hq_pos (right_ne_zero_of_mul hj2))
  let D₁ := ∑ x' : Fin m → X, (P₁ x').toReal * (prodMetric m q x' y₁ : ℝ)
  let D₂ := ∑ x' : Fin n → X, (P₂ x').toReal * (prodMetric n q x' y₂ : ℝ)
  have hD1 : 0 < D₁ := lt_of_lt_of_le
    (mul_pos (ENNReal.toReal_pos (left_ne_zero_of_mul hj1) (P₁.apply_ne_top x₁)) hq1)
    (Finset.single_le_sum (f := fun x' : Fin m → X ↦ (P₁ x').toReal * (prodMetric m q x' y₁ : ℝ))
      (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (NNReal.coe_nonneg _)) (Finset.mem_univ x₁))
  have hD2 : 0 < D₂ := lt_of_lt_of_le
    (mul_pos (ENNReal.toReal_pos (left_ne_zero_of_mul hj2) (P₂.apply_ne_top x₂)) hq2)
    (Finset.single_le_sum (f := fun x' : Fin n → X ↦ (P₂ x').toReal * (prodMetric n q x' y₂ : ℝ))
      (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (NNReal.coe_nonneg _)) (Finset.mem_univ x₂))
  rw [gmiIntegrand_apply, gmiIntegrand_apply, gmiIntegrand_apply,
    ite_eq_right_iff.mpr fun h ↦ absurd h hj12, ite_eq_right_iff.mpr fun h ↦ absurd h hj1,
    ite_eq_right_iff.mpr fun h ↦ absurd h hj2]
  simp_rw [Real.rpow_one]
  rw [concatEquiv_prodMetric, NNReal.coe_mul,
    show (∑ x' : Fin (m + n) → X, (((P₁.prod P₂).map (concatEquiv m n X)) x').toReal *
      (prodMetric (m + n) q x' (concatEquiv m n Y (y₁, y₂)) : ℝ)) = D₁ * D₂ from
        sum_concat_prodMetric_denom m n q P₁ P₂ y₁ y₂,
    mul_div_mul_comm, Real.log_mul (div_pos hq1 hD1).ne' (div_pos hq2 hD2).ne']

private lemma expectedMismatchRate_concat [Fintype X] [Fintype Y] (W : DiscreteChannel X Y)
    (q : StochasticMetric X Y) (hq_pos : ∀ x y, W x y ≠ 0 → 0 < q x y)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (P₁ : PMF (Fin m → X)) (P₂ : PMF (Fin n → X)) :
    ((m + n : ℕ) : ℝ) *
        expectedMismatchRate W q (m + n) ((P₁.prod P₂).map (concatEquiv m n X)) =
      (m : ℝ) * expectedMismatchRate W q m P₁ + (n : ℝ) * expectedMismatchRate W q n P₂ := by
  let P₁₂ : PMF (Fin (m + n) → X) := (P₁.prod P₂).map (concatEquiv m n X)
  rw [expectedMismatchRate_def, gmiRate_apply,
    mul_inv_cancel_left₀ (Nat.cast_pos.mpr (Nat.add_pos_left hm n)).ne',
    expectedMismatchRate_def, gmiRate_apply, mul_inv_cancel_left₀ (Nat.cast_pos.mpr hm).ne',
    expectedMismatchRate_def, gmiRate_apply, mul_inv_cancel_left₀ (Nat.cast_pos.mpr hn).ne']
  change (∑ x : Fin (m + n) → X, ∑ y : Fin (m + n) → Y, (P₁₂ x).toReal *
      (dmcExtend (m + n) W x y).toReal *
      gmiIntegrand P₁₂ (dmcExtend (m + n) W) (prodMetric (m + n) q) 1 x y) = _
  rw [← (concatEquiv m n X).sum_comp, Fintype.sum_prod_type]
  have hinner : ∀ (x₁ : Fin m → X) (x₂ : Fin n → X),
      (∑ y : Fin (m + n) → Y, (P₁₂ (concatEquiv m n X (x₁, x₂))).toReal *
          (dmcExtend (m + n) W (concatEquiv m n X (x₁, x₂)) y).toReal *
          gmiIntegrand P₁₂ (dmcExtend (m + n) W) (prodMetric (m + n) q) 1
            (concatEquiv m n X (x₁, x₂)) y) =
        ∑ y₁ : Fin m → Y, ∑ y₂ : Fin n → Y,
          ((P₁ x₁).toReal * (dmcExtend m W x₁ y₁).toReal *
              gmiIntegrand P₁ (dmcExtend m W) (prodMetric m q) 1 x₁ y₁ *
              ((P₂ x₂).toReal * (dmcExtend n W x₂ y₂).toReal) +
            (P₁ x₁).toReal * (dmcExtend m W x₁ y₁).toReal *
              ((P₂ x₂).toReal * (dmcExtend n W x₂ y₂).toReal *
                gmiIntegrand P₂ (dmcExtend n W) (prodMetric n q) 1 x₂ y₂)) := fun x₁ x₂ ↦ by
    rw [← (concatEquiv m n Y).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y₁ _ ↦ Finset.sum_congr rfl fun y₂ _ ↦ ?_
    have hP12 := map_concatEquiv_prod_apply m n P₁ P₂ x₁ x₂
    have hW12 := concatEquiv_prod_dmcExtend m n W x₁ x₂ y₁ y₂
    have hprod_eq : P₁₂ (concatEquiv m n X (x₁, x₂)) * dmcExtend (m + n) W
        (concatEquiv m n X (x₁, x₂)) (concatEquiv m n Y (y₁, y₂)) =
        (P₁ x₁ * dmcExtend m W x₁ y₁) * (P₂ x₂ * dmcExtend n W x₂ y₂) := by
      rw [hP12, hW12]; ring
    by_cases hj1 : P₁ x₁ * dmcExtend m W x₁ y₁ = 0
    · have htr1 : (P₁ x₁).toReal * (dmcExtend m W x₁ y₁).toReal = 0 := by
        rw [← ENNReal.toReal_mul, hj1, ENNReal.toReal_zero]
      rw [gmiTerm_zero_of_joint_eq_zero _ _ _ (by rw [hprod_eq, hj1, zero_mul]),
        gmiTerm_zero_of_joint_eq_zero _ _ _ hj1, zero_mul, htr1, zero_mul, zero_add]
    · by_cases hj2 : P₂ x₂ * dmcExtend n W x₂ y₂ = 0
      · have htr2 : (P₂ x₂).toReal * (dmcExtend n W x₂ y₂).toReal = 0 := by
          rw [← ENNReal.toReal_mul, hj2, ENNReal.toReal_zero]
        rw [gmiTerm_zero_of_joint_eq_zero _ _ _ (by rw [hprod_eq, hj2, mul_zero]),
          gmiTerm_zero_of_joint_eq_zero _ _ _ hj2, mul_zero, htr2, mul_zero, add_zero]
      · rw [gmiIntegrand_concat W q hq_pos P₁ P₂ hj1 hj2, hP12, hW12, ENNReal.toReal_mul,
          ENNReal.toReal_mul]; ring
  simp_rw [hinner, Finset.sum_add_distrib]
  have hsum1 : (∑ x₁ : Fin m → X, ∑ x₂ : Fin n → X, ∑ y₁ : Fin m → Y, ∑ y₂ : Fin n → Y,
        (P₁ x₁).toReal * (dmcExtend m W x₁ y₁).toReal *
          gmiIntegrand P₁ (dmcExtend m W) (prodMetric m q) 1 x₁ y₁ *
          ((P₂ x₂).toReal * (dmcExtend n W x₂ y₂).toReal)) =
      ∑ x₁ : Fin m → X, ∑ y₁ : Fin m → Y, (P₁ x₁).toReal * (dmcExtend m W x₁ y₁).toReal *
        gmiIntegrand P₁ (dmcExtend m W) (prodMetric m q) 1 x₁ y₁ := by
    refine Finset.sum_congr rfl fun x₁ _ ↦ ?_; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y₁ _ ↦ ?_
    simp_rw [← Finset.mul_sum, (dmcExtend n W _).sum_toReal_eq_one, mul_one,
      P₂.sum_toReal_eq_one, mul_one]
  have hsum2 : (∑ x₁ : Fin m → X, ∑ x₂ : Fin n → X, ∑ y₁ : Fin m → Y, ∑ y₂ : Fin n → Y,
        (P₁ x₁).toReal * (dmcExtend m W x₁ y₁).toReal * ((P₂ x₂).toReal *
          (dmcExtend n W x₂ y₂).toReal *
            gmiIntegrand P₂ (dmcExtend n W) (prodMetric n q) 1 x₂ y₂)) =
      ∑ x₂ : Fin n → X, ∑ y₂ : Fin n → Y, (P₂ x₂).toReal * (dmcExtend n W x₂ y₂).toReal *
        gmiIntegrand P₂ (dmcExtend n W) (prodMetric n q) 1 x₂ y₂ := by
    rw [Finset.sum_comm]
    have hinner2 : ∀ (x₂ : Fin n → X) (x₁ : Fin m → X), (∑ y₁ : Fin m → Y, ∑ y₂ : Fin n → Y,
        (P₁ x₁).toReal * (dmcExtend m W x₁ y₁).toReal * ((P₂ x₂).toReal *
          (dmcExtend n W x₂ y₂).toReal *
            gmiIntegrand P₂ (dmcExtend n W) (prodMetric n q) 1 x₂ y₂)) =
        (P₁ x₁).toReal * ∑ y₂ : Fin n → Y, (P₂ x₂).toReal * (dmcExtend n W x₂ y₂).toReal *
          gmiIntegrand P₂ (dmcExtend n W) (prodMetric n q) 1 x₂ y₂ := fun x₂ x₁ ↦ by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum,
        (dmcExtend m W x₁).sum_toReal_eq_one, mul_one]
    simp_rw [hinner2, ← Finset.sum_mul, P₁.sum_toReal_eq_one, one_mul]
  rw [hsum1, hsum2]

/-- Superadditivity of `k ↦ k * supExpectedMismatchRate W q k` on positive indices `m, n ≥ 1`.
-/
theorem superadditive_natCast_mul_supExpectedMismatchRate [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) (q : StochasticMetric X Y)
    (hq_pos : ∀ x y, W x y ≠ 0 → 0 < q x y) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (m : ℝ) * supExpectedMismatchRate W q m + (n : ℝ) * supExpectedMismatchRate W q n ≤
      ((m + n : ℕ) : ℝ) * supExpectedMismatchRate W q (m + n) := by
  let B : ℝ := ((m + n : ℕ) : ℝ) * supExpectedMismatchRate W q (m + n)
  have hpair : ∀ (P₁ : PMF (Fin m → X)) (P₂ : PMF (Fin n → X)),
      (m : ℝ) * expectedMismatchRate W q m P₁ + (n : ℝ) * expectedMismatchRate W q n P₂ ≤ B :=
    fun P₁ P₂ ↦ (expectedMismatchRate_concat W q hq_pos hm hn P₁ P₂).symm.trans_le
      (mul_le_mul_of_nonneg_left
        (le_ciSup (bddAbove_expectedMismatchRate_range W q hq_pos (m + n)) _)
        (Nat.cast_nonneg (m + n)))
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hstep1 : ∀ P₂ : PMF (Fin n → X),
      (m : ℝ) * supExpectedMismatchRate W q m + (n : ℝ) * expectedMismatchRate W q n P₂ ≤ B :=
    fun P₂ ↦ by
      have h1 : supExpectedMismatchRate W q m ≤
          (B - (n : ℝ) * expectedMismatchRate W q n P₂) / (m : ℝ) :=
        ciSup_le fun P₁ ↦ (le_div_iff₀ hm_pos).mpr (by linarith [hpair P₁ P₂])
      linarith [(le_div_iff₀ hm_pos).mp h1]
  have h2 : supExpectedMismatchRate W q n ≤
      (B - (m : ℝ) * supExpectedMismatchRate W q m) / (n : ℝ) :=
    ciSup_le fun P₂ ↦ (le_div_iff₀ hn_pos).mpr (by linarith [hstep1 P₂])
  linarith [(le_div_iff₀ hn_pos).mp h2]

/-- Fekete convergence of `supExpectedMismatchRate W q k` to
`⨆ k : {k : ℕ // 1 ≤ k}, supExpectedMismatchRate W q k.1` as `k → ∞`. -/
theorem tendsto_supExpectedMismatchRate [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) (q : StochasticMetric X Y)
    (hq_pos : ∀ x y, W x y ≠ 0 → 0 < q x y) :
    Tendsto (fun k ↦ supExpectedMismatchRate W q k) atTop
      (𝓝 (⨆ k : {k : ℕ // 1 ≤ k}, supExpectedMismatchRate W q k.1)) := by
  let x : ℕ → ℝ := fun k ↦ -supExpectedMismatchRate W q k
  have hx_sub : Subadditive.PosSubadditive (fun k : ℕ ↦ (k : ℝ) * x k) := fun m n hm hn ↦ by
    have hsup := superadditive_natCast_mul_supExpectedMismatchRate W q hq_pos hm hn
    dsimp only [x]; push_cast at hsup ⊢; linarith
  have hx_bdd : ∀ k : ℕ, 1 ≤ k → x k ∈ Set.Icc (-Real.log (Fintype.card X : ℝ)) 0 :=
    fun k _ ↦
      ⟨neg_le_neg (by rw [supExpectedMismatchRate_def]
                      exact ciSup_le fun P ↦ lmRate_le_log_card W q hq_pos k P 1 0),
       neg_nonpos.mpr (zero_le_supExpectedMismatchRate W q hq_pos k)⟩
  obtain ⟨L', _, hL'⟩ := Subadditive.tendsto_of_posSubadditive_natCast_mul hx_sub hx_bdd
  have hL : Tendsto (fun k ↦ supExpectedMismatchRate W q k) atTop (𝓝 (-L')) := by
    simpa [x] using hL'.neg
  have hsup_bdd : BddAbove (Set.range fun k : {k : ℕ // 1 ≤ k} ↦
      supExpectedMismatchRate W q k.1) :=
    ⟨Real.log (Fintype.card X : ℝ),
      by rintro _ ⟨k, rfl⟩; exact ciSup_le fun P ↦ lmRate_le_log_card W q hq_pos k.1 P 1 0⟩
  have hSL : -L' = ⨆ k : {k : ℕ // 1 ≤ k}, supExpectedMismatchRate W q k.1 := by
    refine le_antisymm
      (le_of_tendsto hL ((eventually_ge_atTop 1).mono fun k hk ↦ le_ciSup hsup_bdd ⟨k, hk⟩))
      (ciSup_le fun k ↦ ?_)
    have hmul : ∀ j : ℕ, 1 ≤ j →
        supExpectedMismatchRate W q k.1 ≤ supExpectedMismatchRate W q (j * k.1) := fun j hj ↦ by
      have hpos := Subadditive.PosSubadditive.apply_mul_le hx_sub hj k.2
      dsimp only [x] at hpos; push_cast at hpos
      exact le_of_mul_le_mul_left (by linarith)
        (mul_pos (Nat.cast_pos.mpr hj) (Nat.cast_pos.mpr k.2))
    have hcomp : Tendsto (fun j : ℕ ↦ supExpectedMismatchRate W q (j * k.1)) atTop (𝓝 (-L')) :=
      hL.comp (tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun j hj ↦
        hj.trans (Nat.le_mul_of_pos_right j k.2)⟩)
    exact ge_of_tendsto hcomp ((eventually_ge_atTop 1).mono fun j hj ↦ hmul j hj)
  exact hSL ▸ hL

end SuperadditivityAndFekete

/-! ### `metricJointPMF`, relative-entropy identity, and repaired gap bound (Observation 5) -/

section MismatchGapAndCapacity

variable {α β X Y : Type*}

/-- Metric-induced joint distribution `\widetilde{P}_{XY}(x, y) =
P(x) q(x, y) P_Y(y) / \mathbb{E}_P[q(\bar{X}, y)]`, falling back to `P(x) P_Y(y)` if the
denominator vanishes or equals `⊤`. -/
@[nolint defsWithUnderscore]
def metricJointPMF (P : PMF α) (W : DiscreteChannel α β)
    (q : StochasticMetric α β) : PMF (α × β) :=
  ⟨fun z ↦
      if mismatchedDenom P q z.2 = 0 ∨ mismatchedDenom P q z.2 = ⊤ then
        P z.1 * channelOutputPMF P W z.2
      else P z.1 * (q z.1 z.2 : ℝ≥0∞) * channelOutputPMF P W z.2 / mismatchedDenom P q z.2,
    CompleteLattice.summable.hasSum_iff.2 <| by
      let f : α → β → ℝ≥0∞ := fun x y ↦
        if mismatchedDenom P q y = 0 ∨ mismatchedDenom P q y = ⊤ then
          P x * channelOutputPMF P W y
        else P x * (q x y : ℝ≥0∞) * channelOutputPMF P W y / mismatchedDenom P q y
      change (∑' z : α × β, f z.1 z.2) = 1
      rw [tsum_prod, tsum_comm]
      have hcol : ∀ y : β, ∑' x : α, f x y = channelOutputPMF P W y := fun y ↦ by
        by_cases h0 : mismatchedDenom P q y = 0 ∨ mismatchedDenom P q y = ⊤
        · simp_rw [f, ite_eq_left_iff.mpr fun h ↦ absurd h0 h,
            ENNReal.tsum_mul_right, P.tsum_coe, one_mul]
        · have hpt : ∀ x : α, f x y = (P x * (q x y : ℝ≥0∞)) *
              (channelOutputPMF P W y / mismatchedDenom P q y) := fun x ↦ by
            dsimp only [f]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0, mul_div_assoc]
          simp_rw [hpt, ENNReal.tsum_mul_right, ← mismatchedDenom_def,
            ENNReal.mul_div_cancel' (fun h ↦ absurd h (not_or.mp h0).1)
              (fun h ↦ absurd h (not_or.mp h0).2)]
      simp_rw [hcol, (channelOutputPMF P W).tsum_coe]⟩

/-- Definitional unfolding of `metricJointPMF`. -/
theorem metricJointPMF_def (P : PMF α) (W : DiscreteChannel α β) (q : StochasticMetric α β) :
    (metricJointPMF P W q : α × β → ℝ≥0∞) = fun z ↦
      if mismatchedDenom P q z.2 = 0 ∨ mismatchedDenom P q z.2 = ⊤ then
        P z.1 * channelOutputPMF P W z.2
      else P z.1 * (q z.1 z.2 : ℝ≥0∞) * channelOutputPMF P W z.2 /
        mismatchedDenom P q z.2 := by rfl

/-- Pointwise evaluation of `metricJointPMF` when the denominator is finite and positive. -/
@[simp] theorem metricJointPMF_apply (P : PMF α) (W : DiscreteChannel α β)
    (q : StochasticMetric α β) {x : α} {y : β}
    (h0 : mismatchedDenom P q y ≠ 0) (htop : mismatchedDenom P q y ≠ ⊤) :
    metricJointPMF P W q (x, y) =
      P x * (q x y : ℝ≥0∞) * channelOutputPMF P W y / mismatchedDenom P q y := by
  change (if mismatchedDenom P q y = 0 ∨ mismatchedDenom P q y = ⊤ then _ else _) = _
  exact ite_eq_right_iff.mpr fun h ↦ False.elim (h.elim h0 htop)

/-- On a Dirac input `PMF.pure x₀`, `metricJointPMF` equals `channelJointPMF`. -/
@[simp] theorem metricJointPMF_pure (x₀ : α) (W : DiscreteChannel α β)
    (q : StochasticMetric α β) :
    metricJointPMF (PMF.pure x₀) W q = channelJointPMF (PMF.pure x₀) W := by
  classical
  ext ⟨x, y⟩
  rw [channelJointPMF_apply]
  change (if mismatchedDenom (PMF.pure x₀) q y = 0 ∨
      mismatchedDenom (PMF.pure x₀) q y = ⊤ then _ else _) = _
  have hden : mismatchedDenom (PMF.pure x₀) q y = (q x₀ y : ℝ≥0∞) := by
    rw [mismatchedDenom_def, tsum_eq_single x₀ (fun x' hx' ↦ by simp [PMF.pure_apply, hx'])]; simp
  by_cases hx : x = x₀
  · subst hx; rw [channelOutputPMF_pure, PMF.pure_apply_self, one_mul]
    split_ifs with h0
    · simp
    · rw [hden] at h0 ⊢
      rw [one_mul, mul_comm _ (W x y), mul_div_assoc,
        ENNReal.div_self (not_or.mp h0).1 (not_or.mp h0).2, mul_one]
  · simp [PMF.pure_apply, hx]

/-- **Section 4.C Observation 5 (KL identity)**: for `1 ≤ k`, `hq_pos`, and any
`P : PMF (Fin k → X)`, `expectedMismatchRate W q k P = k⁻¹ * (I(P, W^k) * log 2) -
k⁻¹ * D(P W^k || \widetilde{P}_{X^k Y^k})`. -/
theorem expectedMismatchRate_eq_sub_klDiv [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (W : DiscreteChannel X Y) (q : StochasticMetric X Y)
    (hq_pos : ∀ x y, W x y ≠ 0 → 0 < q x y) {k : ℕ} (hk : 1 ≤ k) (P : PMF (Fin k → X)) :
    expectedMismatchRate W q k P =
      (k : ℝ)⁻¹ * (channelMutualInfo P (dmcExtend k W) * Real.log 2) -
        (k : ℝ)⁻¹ * (klDiv (channelJointPMF P (dmcExtend k W)).toMeasure
          (metricJointPMF P (dmcExtend k W) (prodMetric k q)).toMeasure).toReal := by
  let π := (channelJointPMF P (dmcExtend k W)).toMeasure
  let R := (metricJointPMF P (dmcExtend k W) (prodMetric k q)).toMeasure
  let MP : Matrix (Fin k → X) (Fin k → Y) ℝ :=
    fun x y ↦ (channelJointPMF P (dmcExtend k W) (x, y)).toReal
  let MK : Matrix (Fin k → X) (Fin k → Y) ℝ :=
    fun x y ↦ (metricJointPMF P (dmcExtend k W) (prodMetric k q) (x, y)).toReal
  have hπ : ∀ x y, π.real {(x, y)} = MP x y := fun x y ↦ by
    rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  have hR : ∀ x y, R.real {(x, y)} = MK x y := fun x y ↦ by
    rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  have hPK : ∀ x y, MK x y = 0 → MP x y = 0 := fun x y hK0 ↦ by
    have hK_enn := ((ENNReal.toReal_eq_zero_iff _).mp hK0).resolve_right (PMF.apply_ne_top _ _)
    by_contra hP0
    have hP_enn : P x * dmcExtend k W x y ≠ 0 := fun h0 ↦
      hP0 (by dsimp only [MP]; rw [channelJointPMF_apply, h0, ENNReal.toReal_zero])
    have hpx := left_ne_zero_of_mul hP_enn; have hw := right_ne_zero_of_mul hP_enn
    have hden0 := (mismatchedDenom_pos_of_joint_ne_zero P (dmcExtend k W) (prodMetric k q)
      (fun _ _ hw' ↦ prodMetric_pos_of_dmcExtend_ne_zero W q hq_pos hw') hpx hw).ne'
    have hpy0 : channelOutputPMF P (dmcExtend k W) y ≠ 0 :=
      (lt_of_lt_of_le (pos_iff_ne_zero.mpr hP_enn) (by
        rw [channelOutputPMF_def, PMF.bind_apply]
        exact le_tsum (fun x' ↦ P x' * dmcExtend k W x' y) x)).ne'
    have hq0 := ENNReal.coe_ne_zero.mpr (prodMetric_pos_of_dmcExtend_ne_zero W q hq_pos hw).ne'
    rw [metricJointPMF_apply _ _ _ hden0 (mismatchedDenom_ne_top _ _ _)] at hK_enn
    exact ENNReal.div_ne_zero.mpr
      ⟨mul_ne_zero (mul_ne_zero hpx hq0) hpy0, mismatchedDenom_ne_top _ _ _⟩ hK_enn
  have hkl_eq := Measure.klDiv_eq_ofReal_relEntropy_add_mass_correction_of_real_singleton
    π R MP MK hπ hR hPK
  rw [show R.real Set.univ = 1 from probReal_univ,
    show π.real Set.univ = 1 from probReal_univ, add_sub_cancel_right] at hkl_eq
  have hrel_nn : 0 ≤ Matrix.relEntropy MP MK := by
    rw [show Matrix.relEntropy MP MK = discreteKLDiv
        (fun z : (Fin k → X) × (Fin k → Y) ↦ MP z.1 z.2) (fun z ↦ MK z.1 z.2) from by
      rw [Matrix.relEntropy_def, discreteKLDiv_eq_sum, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hP0 : MP x y = 0 <;>
        [simp [hP0]; (rw [Real.log_div hP0 (fun h ↦ hP0 (hPK x y h))]; ring)]]
    exact discreteKLDiv_nonneg (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ ENNReal.toReal_nonneg)
      (channelJointPMF P (dmcExtend k W)).sum_toReal_eq_one
      (metricJointPMF P (dmcExtend k W) (prodMetric k q)).sum_toReal_eq_one
      fun z hz ↦ hPK z.1 z.2 hz
  have hk_ne : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk).ne'
  have hlog2 : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hrel_eq : Matrix.relEntropy MP MK =
      channelMutualInfo P (dmcExtend k W) * Real.log 2 -
        (k : ℝ) * expectedMismatchRate W q k P := by
    rw [Matrix.relEntropy_def, channelMutualInfo_eq_sum, expectedMismatchRate_def, gmiRate_apply,
      mul_inv_cancel_left₀ hk_ne, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hjoint : P x * dmcExtend k W x y = 0
    · have hMP0 : MP x y = 0 := by
        dsimp only [MP]; rw [channelJointPMF_apply, hjoint, ENNReal.toReal_zero]
      have htr0 : (P x).toReal * (dmcExtend k W x y).toReal = 0 := by
        rw [← ENNReal.toReal_mul, hjoint, ENNReal.toReal_zero]
      rw [gmiTerm_zero_of_joint_eq_zero _ _ _ hjoint, hMP0, htr0]; simp
    · have hpx := left_ne_zero_of_mul hjoint; have hw := right_ne_zero_of_mul hjoint
      have hpx_pos := ENNReal.toReal_pos hpx (P.apply_ne_top x)
      have hw_pos := ENNReal.toReal_pos hw ((dmcExtend k W x).apply_ne_top y)
      have hpy_pos := channelOutputPMF_toReal_pos_of_joint_ne_zero P (dmcExtend k W) hpx hw
      have hq_pos' := NNReal.coe_pos.mpr (prodMetric_pos_of_dmcExtend_ne_zero W q hq_pos hw)
      have hden0 := (mismatchedDenom_pos_of_joint_ne_zero P (dmcExtend k W) (prodMetric k q)
        (fun _ _ hw' ↦ prodMetric_pos_of_dmcExtend_ne_zero W q hq_pos hw') hpx hw).ne'
      have hdentop := mismatchedDenom_ne_top P (prodMetric k q) y
      have hden_pos := ENNReal.toReal_pos hden0 hdentop
      dsimp only [MP, MK]
      rw [channelJointPMF_apply, ENNReal.toReal_mul,
        metricJointPMF_apply _ _ _ hden0 hdentop, ENNReal.toReal_div, ENNReal.toReal_mul,
        ENNReal.toReal_mul, ENNReal.coe_toReal, gmiIntegrand_apply,
        ite_eq_right_iff.mpr fun h ↦ absurd h hjoint]
      simp_rw [Real.rpow_one]
      rw [← toReal_mismatchedDenom_eq, Real.logb, Real.log_mul hpx_pos.ne' hw_pos.ne',
        Real.log_div (mul_pos (mul_pos hpx_pos hq_pos') hpy_pos).ne' hden_pos.ne',
        Real.log_mul (mul_pos hpx_pos hq_pos').ne' hpy_pos.ne',
        Real.log_mul hpx_pos.ne' hq_pos'.ne', Real.log_div hw_pos.ne' hpy_pos.ne',
        Real.log_div hq_pos'.ne' hden_pos.ne']
      field_simp [hlog2]; ring
  rw [show (klDiv π R).toReal = Matrix.relEntropy MP MK by rw [hkl_eq, ENNReal.toReal_ofReal
    hrel_nn], hrel_eq]; field_simp [hk_ne]; ring

private lemma sum_pi_eval_mul_dmc [Fintype X] (k : ℕ) (p : PMF X) (i : Fin k) (φ : X → ℝ) :
    (∑ x : Fin k → X, (PMF.pi (fun _ : Fin k ↦ p) x).toReal * φ (x i)) =
      ∑ a : X, (p a).toReal * φ a := by
  classical
  let eqv := (Equiv.piSplitAt i (fun _ : Fin k ↦ X)).symm
  rw [← eqv.sum_comp, Fintype.sum_prod_type]
  have hterm : ∀ (a : X) (g : {j : Fin k // j ≠ i} → X),
      (PMF.pi (fun _ : Fin k ↦ p) (eqv (a, g))).toReal * φ (eqv (a, g) i) =
        ((p a).toReal * φ a) * (PMF.pi (fun _ : {j : Fin k // j ≠ i} ↦ p) g).toReal := by
    intro a g
    have hi : eqv (a, g) i = a := by simp [eqv]
    have hpi : PMF.pi (fun _ : Fin k ↦ p) (eqv (a, g)) =
        p a * PMF.pi (fun _ : {j : Fin k // j ≠ i} ↦ p) g := by
      rw [PMF.pi_apply, PMF.pi_apply,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), hi]
      congr 1; rw [← Finset.prod_coe_sort (Finset.univ.erase i)]
      let esub : ↥(Finset.univ.erase i) ≃ {j : Fin k // j ≠ i} :=
        { toFun := fun j ↦ ⟨j.1, (Finset.mem_erase.mp j.2).1⟩
          invFun := fun j ↦ ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      rw [← esub.symm.prod_comp]
      exact Finset.prod_congr rfl fun j _ ↦ by simp [eqv, esub, j.2]
    rw [hi, hpi, ENNReal.toReal_mul]; ring
  simp_rw [hterm, ← Finset.mul_sum,
    (PMF.pi (fun _ : {j : Fin k // j ≠ i} ↦ p)).sum_toReal_eq_one, mul_one]

/-- Channel mutual information of an i.i.d. product input `PMF.pi (fun _ : Fin k ↦ p)` over
`dmcExtend k W` equals `k * channelMutualInfo p W`. -/
theorem channelMutualInfo_pi_dmcExtend [Fintype X] [Fintype Y] (k : ℕ)
    (W : DiscreteChannel X Y) (p : PMF X) :
    channelMutualInfo (PMF.pi fun _ : Fin k ↦ p) (dmcExtend k W) =
      (k : ℝ) * channelMutualInfo p W := by
  have hlog2 : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [channelMutualInfo_def, channelMutualInfo_def, channelOutputPMF_pi_dmcExtend]
  have hout : pmfShannonEntropyReal (PMF.pi fun _ : Fin k ↦ channelOutputPMF p W) =
      (k : ℝ) * pmfShannonEntropyReal (channelOutputPMF p W) := by
    have h1 : pmfShannonEntropyReal (PMF.pi fun _ : Fin k ↦ channelOutputPMF p W) =
        Real.log 2 * pmfEntropyBase 2 (PMF.pi fun _ : Fin k ↦ channelOutputPMF p W) := by
      rw [pmfEntropyBase_def, Nat.cast_ofNat, mul_div_cancel₀ _ hlog2,
        ← pmfShannonEntropyReal_def]
    rw [h1, pmfEntropyBase_pi 2]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [pmfEntropyBase_def, Nat.cast_ofNat, ← pmfShannonEntropyReal_def]; field_simp [hlog2]
  have hcond : (∑ x : Fin k → X, (PMF.pi (fun _ : Fin k ↦ p) x).toReal *
      pmfShannonEntropyReal (dmcExtend k W x)) =
      (k : ℝ) * ∑ a : X, (p a).toReal * pmfShannonEntropyReal (W a) :=
    calc (∑ x : Fin k → X, (PMF.pi (fun _ : Fin k ↦ p) x).toReal *
          pmfShannonEntropyReal (dmcExtend k W x))
        = ∑ i : Fin k, ∑ x : Fin k → X, (PMF.pi (fun _ : Fin k ↦ p) x).toReal *
            pmfShannonEntropyReal (W (x i)) := by
          simp_rw [pmfShannonEntropyReal_dmcExtend_apply, Finset.mul_sum]; exact Finset.sum_comm
      _ = ∑ _i : Fin k, ∑ a : X, (p a).toReal * pmfShannonEntropyReal (W a) :=
          Finset.sum_congr rfl fun i _ ↦
            sum_pi_eval_mul_dmc k p i (fun a ↦ pmfShannonEntropyReal (W a))
      _ = (k : ℝ) * ∑ a : X, (p a).toReal * pmfShannonEntropyReal (W a) := by simp
  rw [hout, hcond]; ring

/-- Additivity of information capacity under `k`-fold DMC extension:
`infoCapacity (dmcExtend k W) = k * infoCapacity W`. -/
theorem infoCapacity_dmcExtend [Fintype X] [Nonempty X] [Fintype Y] (k : ℕ)
    (W : DiscreteChannel X Y) :
    infoCapacity (dmcExtend k W) = (k : ℝ) * infoCapacity W := by
  refine le_antisymm ?_ ?_
  · rw [infoCapacity_def]
    exact csSup_le ⟨channelMutualInfo (PMF.uniformFintype (Fin k → X)) (dmcExtend k W),
        ⟨PMF.uniformFintype (Fin k → X), rfl⟩⟩
      fun _ ⟨P, hp⟩ ↦ hp ▸ channelMutualInfo_dmcExtend_le_mul_infoCapacity k W P
  · obtain ⟨p_opt, hp_opt⟩ := optimalInputSet_nonempty W
    rw [mem_optimalInputSet_iff] at hp_opt
    rw [← hp_opt, ← channelMutualInfo_pi_dmcExtend k W p_opt]
    exact channelMutualInfo_le_infoCapacity _ (dmcExtend k W)

/-- For `1 ≤ k` and `hq_pos`, `supExpectedMismatchRate W q k ≤ infoCapacity W * Real.log 2`. -/
theorem supExpectedMismatchRate_le_infoCapacity_mul_log_two [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) (q : StochasticMetric X Y)
    (hq_pos : ∀ x y, W x y ≠ 0 → 0 < q x y) {k : ℕ} (hk : 1 ≤ k) :
    supExpectedMismatchRate W q k ≤ infoCapacity W * Real.log 2 :=
  (supExpectedMismatchRate_le_gmiCapacity W q hq_pos k).trans
    ((gmiCapacity_le_lmCapacity W q hq_pos k).trans (lmCapacity_le_infoCapacity W q hq_pos hk))

/-- **Section 4.C Observation 5 (repaired mismatch gap bound)**: for `1 ≤ k`, `hq_pos`, and any
capacity-achieving `k`-letter input `P ∈ optimalInputSet (dmcExtend k W)`,
`infoCapacity W * log 2 - k⁻¹ * D(P W^k || \widetilde{P}_{X^k Y^k}) ≤
supExpectedMismatchRate W q k`. -/
theorem sub_div_klDiv_le_supExpectedMismatchRate [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (W : DiscreteChannel X Y) (q : StochasticMetric X Y)
    (hq_pos : ∀ x y, W x y ≠ 0 → 0 < q x y) {k : ℕ} (hk : 1 ≤ k)
    {P : PMF (Fin k → X)} (hP : P ∈ optimalInputSet (dmcExtend k W)) :
    infoCapacity W * Real.log 2 -
        (k : ℝ)⁻¹ * (klDiv (channelJointPMF P (dmcExtend k W)).toMeasure
          (metricJointPMF P (dmcExtend k W) (prodMetric k q)).toMeasure).toReal ≤
      supExpectedMismatchRate W q k := by
  have hne : Nonempty X := by obtain ⟨x, _⟩ := P.support_nonempty; exact ⟨x ⟨0, hk⟩⟩
  rw [mem_optimalInputSet_iff, infoCapacity_dmcExtend k W] at hP
  have hid := expectedMismatchRate_eq_sub_klDiv W q hq_pos hk P
  rw [hP, show (k : ℝ)⁻¹ * ((k : ℝ) * infoCapacity W * Real.log 2) =
    infoCapacity W * Real.log 2 from by field_simp [(Nat.cast_pos.mpr hk).ne']] at hid
  rw [← hid]
  exact le_ciSup (bddAbove_expectedMismatchRate_range W q hq_pos k) P

end MismatchGapAndCapacity

/-! ### Binary symmetric channel `(p, p')` exponent witness (Observation 3) -/

section BSCWitness

/-- For `0 < p' ≤ p < 1 / 2`, the BSC tilted exponent
`s = log ((1 - p) / p) / log ((1 - p') / p')` lies in `Set.Ioc 0 1`. -/
theorem bscMismatchExponent_mem_Ioc {p p' : ℝ} (hp'_pos : 0 < p') (hpp' : p' ≤ p)
    (hp_half : p < 1 / 2) :
    Real.log ((1 - p) / p) / Real.log ((1 - p') / p') ∈ Set.Ioc (0 : ℝ) 1 := by
  have hp_pos : 0 < p := lt_of_lt_of_le hp'_pos hpp'
  have h_gt1 : 1 < (1 - p) / p := (one_lt_div hp_pos).mpr (by linarith)
  have h_le : (1 - p) / p ≤ (1 - p') / p' := by rw [div_le_div_iff₀ hp_pos hp'_pos]; nlinarith
  have h_num_pos : 0 < Real.log ((1 - p) / p) := Real.log_pos h_gt1
  have h_le_log := Real.log_le_log (lt_trans zero_lt_one h_gt1) h_le
  have h_den_pos : 0 < Real.log ((1 - p') / p') := lt_of_lt_of_le h_num_pos h_le_log
  exact ⟨div_pos h_num_pos h_den_pos, (div_le_one h_den_pos).mpr h_le_log⟩

/-- **Section 4.C Observation 3**: for `W = BSC(p)` and metric `q = BSC(p')` with
`0 < p' ≤ p < 1 / 2`, single-letter `gmiRate` at the uniform input and
`s = log ((1 - p) / p) / log ((1 - p') / p')` equals `infoCapacity W * Real.log 2`. -/
theorem gmiRate_bsc_uniform {p p' : ℝ} (hp'_pos : 0 < p') (hpp' : p' ≤ p)
    (hp_half : p < 1 / 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    let W : DiscreteChannel Bool Bool := binarySymmetricChannel p hp0 hp1
    let q : StochasticMetric Bool Bool :=
      fun x y ↦ if y = x then (1 - p').toNNReal else p'.toNNReal
    let s : ℝ := Real.log ((1 - p) / p) / Real.log ((1 - p') / p')
    (∀ x y, W x y ≠ 0 → 0 < q x y) ∧
      s ∈ Set.Ioc (0 : ℝ) 1 ∧
      gmiRate W q 1 (PMF.uniformFintype (Fin 1 → Bool)) s = infoCapacity W * Real.log 2 := by
  intro W q s
  have hp_pos : 0 < p := lt_of_lt_of_le hp'_pos hpp'
  have hq_pos : ∀ x y, W x y ≠ 0 → 0 < q x y := fun x y _ ↦ by
    dsimp only [q]; split_ifs <;>
      [exact Real.toNNReal_pos.mpr (by linarith); exact Real.toNNReal_pos.mpr hp'_pos]
  refine ⟨hq_pos, bscMismatchExponent_mem_Ioc hp'_pos hpp' hp_half, ?_⟩
  let P : PMF (Fin 1 → Bool) := PMF.uniformFintype (Fin 1 → Bool)
  have hP_val : ∀ x : Fin 1 → Bool, (P x).toReal = 1 / 2 := fun x ↦ by
    simp [P, PMF.uniformFintype_apply]
  have hq_coe : ∀ x y : Bool, (q x y : ℝ) = if y = x then 1 - p' else p' := fun x y ↦ by
    dsimp only [q]; split_ifs <;>
      [exact Real.coe_toNNReal _ (by linarith); exact Real.coe_toNNReal _ hp'_pos.le]
  have hratio_pow : ((1 - p') / p') ^ s = (1 - p) / p := by
    have hlog_ne := (Real.log_pos ((one_lt_div hp'_pos).mpr (by linarith : p' < 1 - p'))).ne'
    rw [Real.rpow_def_of_pos (div_pos (by linarith) hp'_pos),
      show Real.log ((1 - p') / p') * s = Real.log ((1 - p) / p) from by
        dsimp only [s]; field_simp [hlog_ne], Real.exp_log (div_pos (by linarith) hp_pos)]
  have hp'_s_pos : 0 < p' ^ s := Real.rpow_pos_of_pos hp'_pos s
  have h1p'_s_eq : (1 - p') ^ s = ((1 - p) / p) * p' ^ s := by
    rw [← hratio_pow, Real.div_rpow (by linarith) hp'_pos.le, div_mul_cancel₀ _ hp'_s_pos.ne']
  have hden_val : ∀ y : Fin 1 → Bool,
      (∑ x' : Fin 1 → Bool, (P x').toReal * (prodMetric 1 q x' y : ℝ) ^ s) =
        (1 / 2 : ℝ) * (((1 - p') ^ s) + p' ^ s) := fun y ↦ by
    rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp, Fintype.sum_bool]
    cases hy0 : y 0 <;> simp [hP_val, prodMetric_apply, hq_coe, hy0] <;> ring
  have hjoint_ne : ∀ (x y : Fin 1 → Bool), P x * dmcExtend 1 W x y ≠ 0 := fun x y ↦ by
    refine mul_ne_zero (by simp [P, PMF.uniformFintype_apply]) fun h0 ↦ ?_
    rw [dmcExtend_apply, PMF.pi_apply, Fin.prod_univ_one] at h0
    have hto := congrArg ENNReal.toReal h0
    rw [toReal_binarySymmetricChannel_apply, ENNReal.toReal_zero] at hto
    split_ifs at hto <;> linarith
  have hsum_eq : (1 - p') ^ s + p' ^ s = p⁻¹ * p' ^ s := by
    rw [h1p'_s_eq]; field_simp [hp_pos.ne']; ring
  have hint_eq : ∀ (x y : Fin 1 → Bool),
      gmiIntegrand P (dmcExtend 1 W) (prodMetric 1 q) s x y =
        if y 0 = x 0 then Real.log (2 * (1 - p)) else Real.log (2 * p) := fun x y ↦ by
    rw [gmiIntegrand_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (hjoint_ne x y),
      hden_val y, hsum_eq, prodMetric_apply, Fin.prod_univ_one, hq_coe]
    split_ifs
    · rw [h1p'_s_eq]; congr 1; field_simp [hp_pos.ne', hp'_s_pos.ne']
    · congr 1; field_simp [hp_pos.ne', hp'_s_pos.ne']
  rw [gmiRate_apply, Nat.cast_one, inv_one, one_mul]
  have hrow : ∀ x : Fin 1 → Bool,
      (∑ y : Fin 1 → Bool, (P x).toReal * (dmcExtend 1 W x y).toReal *
        gmiIntegrand P (dmcExtend 1 W) (prodMetric 1 q) s x y) =
      (1 / 2 : ℝ) * (Real.log 2 - Real.binEntropy p) := fun x ↦ by
    rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp, Fintype.sum_bool]
    have hval : ∀ b : Bool,
        (P x).toReal * (dmcExtend 1 W x ((Equiv.funUnique (Fin 1) Bool).symm b)).toReal *
          gmiIntegrand P (dmcExtend 1 W) (prodMetric 1 q) s x
            ((Equiv.funUnique (Fin 1) Bool).symm b) =
        (1 / 2 : ℝ) * (if b = x 0 then (1 - p) * Real.log (2 * (1 - p))
          else p * Real.log (2 * p)) := fun b ↦ by
      rw [hP_val, hint_eq, dmcExtend_apply, PMF.pi_apply, Fin.prod_univ_one]
      have h1 : (Equiv.funUnique (Fin 1) Bool).symm b 0 = b := rfl
      rw [h1, toReal_binarySymmetricChannel_apply p hp0 hp1 (x 0) b]; split_ifs <;> ring
    rw [hval true, hval false, show (1 / 2 : ℝ) * (if true = x 0 then
          (1 - p) * Real.log (2 * (1 - p)) else p * Real.log (2 * p)) +
        (1 / 2 : ℝ) * (if false = x 0 then (1 - p) * Real.log (2 * (1 - p))
          else p * Real.log (2 * p)) =
        (1 / 2 : ℝ) * ((1 - p) * Real.log (2 * (1 - p)) + p * Real.log (2 * p)) from by
      cases x 0 <;> simp <;> ring]
    rw [Real.log_mul (by norm_num) (by linarith), Real.log_mul (by norm_num) hp_pos.ne',
      Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog]; ring
  rw [Finset.sum_congr rfl fun x _ ↦ hrow x, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, pow_one, nsmul_eq_mul,
    infoCapacity_binarySymmetricChannel p hp0 hp1, Real.qaryEntropyBase_def, Nat.cast_ofNat,
    Real.qaryEntropy_two]
  have hlog2 : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  field_simp [hlog2]

end BSCWitness

/-! ### Matched and erasures-only specializations (Observation 6) -/

section ParticularMetrics

variable {α β X Y : Type*}

/-- `matchedMetric W` is strictly positive whenever `W x y ≠ 0`. -/
theorem matchedMetric_pos (W : DiscreteChannel α β) {x : α} {y : β} (hw : W x y ≠ 0) :
    0 < matchedMetric W x y := by
  rw [matchedMetric_apply]; exact ENNReal.toNNReal_pos hw ((W x).apply_ne_top y)

/-- **Section 4.C Observation 6(i)**: for `q = matchedMetric W` and `1 ≤ k`,
`expectedMismatchRate W (matchedMetric W) k P =
k⁻¹ * (channelMutualInfo P (dmcExtend k W) * Real.log 2)`. -/
theorem expectedMismatchRate_matchedMetric [Fintype X] [Fintype Y] (W : DiscreteChannel X Y)
    {k : ℕ} (hk : 1 ≤ k) (P : PMF (Fin k → X)) :
    expectedMismatchRate W (matchedMetric W) k P =
      (k : ℝ)⁻¹ * (channelMutualInfo P (dmcExtend k W) * Real.log 2) := by
  let _ : MeasurableSpace X := ⊤; let _ : MeasurableSpace Y := ⊤
  have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass Y := ⟨fun _ ↦ trivial⟩
  have hid := expectedMismatchRate_eq_sub_klDiv W (matchedMetric W)
    (fun _ _ hw ↦ matchedMetric_pos W hw) hk P
  have hmetric_eq : metricJointPMF P (dmcExtend k W) (prodMetric k (matchedMetric W)) =
      channelJointPMF P (dmcExtend k W) := by
    ext ⟨x, y⟩
    have hden_eq : mismatchedDenom P (prodMetric k (matchedMetric W)) y =
        channelOutputPMF P (dmcExtend k W) y := by
      rw [mismatchedDenom_def, channelOutputPMF_def, PMF.bind_apply]
      exact tsum_congr fun x' ↦ by rw [coe_prodMetric_matchedMetric]
    rw [channelJointPMF_apply, metricJointPMF_def]; dsimp only; rw [hden_eq]
    split_ifs with h0
    · rcases h0 with hzero | htop
      · have hle : P x * dmcExtend k W x y ≤ channelOutputPMF P (dmcExtend k W) y := by
          rw [channelOutputPMF_def, PMF.bind_apply]
          exact le_tsum (fun x' ↦ P x' * dmcExtend k W x' y) x
        rw [hzero, mul_zero, le_antisymm (hle.trans_eq hzero) bot_le]
      · exact absurd htop ((channelOutputPMF P (dmcExtend k W)).apply_ne_top y)
    · rw [coe_prodMetric_matchedMetric, mul_div_assoc,
        ENNReal.div_self (not_or.mp h0).1 (not_or.mp h0).2, mul_one]
  rwa [hmetric_eq, klDiv_self, ENNReal.toReal_zero, mul_zero, sub_zero] at hid

/-- Single-letter (`k = 1`) matched specialization relating `expectedMismatchRate` to
`channelMutualInfo (P.map (fun x ↦ x 0)) W * Real.log 2`. -/
theorem expectedMismatchRate_matchedMetric_one [Fintype X] [Fintype Y] (W : DiscreteChannel X Y)
    (P : PMF (Fin 1 → X)) :
    expectedMismatchRate W (matchedMetric W) 1 P =
      channelMutualInfo (P.map (fun x ↦ x 0)) W * Real.log 2 := by
  rw [expectedMismatchRate_matchedMetric W le_rfl P, Nat.cast_one, inv_one, one_mul]
  congr 1; rw [channelMutualInfo_eq_sum, channelMutualInfo_eq_sum,
    ← (Equiv.funUnique (Fin 1) X).symm.sum_comp]
  have hP : ∀ a, P ((Equiv.funUnique (Fin 1) X).symm a) = P.map (fun x ↦ x 0) a := fun a ↦ by
    rw [PMF.map_apply, tsum_eq_single ((Equiv.funUnique (Fin 1) X).symm a)]
    · simp [Equiv.funUnique]
    · intro x hx
      simp [show a ≠ x 0 from fun h ↦ hx (by ext i; rw [Fin.eq_zero i]; exact h.symm)]
  have hW : ∀ a b, dmcExtend 1 W ((Equiv.funUnique (Fin 1) X).symm a)
      ((Equiv.funUnique (Fin 1) Y).symm b) = W a b := fun a b ↦ by
    rw [dmcExtend_apply, PMF.pi_apply, Fin.prod_univ_one]; rfl
  have hout : ∀ b, channelOutputPMF P (dmcExtend 1 W) ((Equiv.funUnique (Fin 1) Y).symm b) =
      channelOutputPMF (P.map (fun x ↦ x 0)) W b := fun b ↦ by
    rw [channelOutputPMF_apply_fintype, channelOutputPMF_apply_fintype,
      ← (Equiv.funUnique (Fin 1) X).symm.sum_comp]
    exact Finset.sum_congr rfl fun a' _ ↦ by rw [hP a', hW a' b]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← (Equiv.funUnique (Fin 1) Y).symm.sum_comp]
  exact Finset.sum_congr rfl fun b _ ↦ by rw [hP a, hW a b, hout b]

/-- **Section 4.C Observation 6(i)**: for every `1 ≤ k`,
`supExpectedMismatchRate W (matchedMetric W) k = infoCapacity W * Real.log 2`. -/
theorem supExpectedMismatchRate_matchedMetric [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) {k : ℕ} (hk : 1 ≤ k) :
    supExpectedMismatchRate W (matchedMetric W) k = infoCapacity W * Real.log 2 := by
  refine le_antisymm (supExpectedMismatchRate_le_infoCapacity_mul_log_two W (matchedMetric W)
    (fun _ _ hw ↦ matchedMetric_pos W hw) hk) ?_
  obtain ⟨p_opt, hp_opt⟩ := optimalInputSet_nonempty W
  rw [mem_optimalInputSet_iff] at hp_opt
  let P_opt : PMF (Fin k → X) := PMF.pi fun _ : Fin k ↦ p_opt
  have hval : expectedMismatchRate W (matchedMetric W) k P_opt = infoCapacity W * Real.log 2 := by
    rw [expectedMismatchRate_matchedMetric W hk P_opt, channelMutualInfo_pi_dmcExtend, hp_opt]
    field_simp [(Nat.cast_pos.mpr hk).ne']
  rw [← hval]
  exact le_ciSup (bddAbove_expectedMismatchRate_range W (matchedMetric W)
    (fun _ _ hw ↦ matchedMetric_pos W hw) k) P_opt

/-- Erasures-only decoding metric `q(x, y) = 1{W(y | x) > 0}`. -/
@[nolint defsWithUnderscore]
def erasureOnlyMetric (W : DiscreteChannel α β) : StochasticMetric α β :=
  fun x y ↦ if W x y = 0 then 0 else 1

/-- Definitional unfolding of `erasureOnlyMetric`. -/
theorem erasureOnlyMetric_def (W : DiscreteChannel α β) :
    erasureOnlyMetric W = fun x y ↦ if W x y = 0 then 0 else 1 := by rfl

/-- Pointwise evaluation of `erasureOnlyMetric`. -/
@[simp] theorem erasureOnlyMetric_apply (W : DiscreteChannel α β) (x : α) (y : β) :
    erasureOnlyMetric W x y = if W x y = 0 then 0 else 1 := by rfl

/-- `erasureOnlyMetric W` is strictly positive whenever `W x y ≠ 0`. -/
theorem erasureOnlyMetric_pos (W : DiscreteChannel α β) {x : α} {y : β} (hw : W x y ≠ 0) :
    0 < erasureOnlyMetric W x y := by simp [erasureOnlyMetric_apply, hw]

/-- `erasureOnlyMetric W` is bounded above by `1`. -/
theorem erasureOnlyMetric_le_one (W : DiscreteChannel α β) (x : α) (y : β) :
    erasureOnlyMetric W x y ≤ 1 := by simp only [erasureOnlyMetric_apply]; split_ifs <;> norm_num

/-- `k`-fold product of `erasureOnlyMetric W` equals `erasureOnlyMetric (dmcExtend k W)`. -/
theorem prodMetric_erasureOnlyMetric (k : ℕ) (W : DiscreteChannel X Y)
    (x : Fin k → X) (y : Fin k → Y) :
    prodMetric k (erasureOnlyMetric W) x y = erasureOnlyMetric (dmcExtend k W) x y := by
  rw [prodMetric_apply, erasureOnlyMetric_apply, dmcExtend_apply, PMF.pi_apply]
  by_cases hw : (∏ i : Fin k, W (x i) (y i)) = 0
  · obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hw
    simp only [hw, ↓reduceIte]; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  · simp only [hw, ↓reduceIte]
    exact Finset.prod_eq_one fun i hi ↦ by simp [(Finset.prod_ne_zero_iff.mp hw) i hi]

/-- **Section 4.C Observation 6(ii)**: explicit erasures-only formula for
`expectedMismatchRate W (erasureOnlyMetric W) k P`. -/
theorem expectedMismatchRate_erasureOnlyMetric [Fintype X] [Fintype Y] (W : DiscreteChannel X Y)
    (k : ℕ) (P : PMF (Fin k → X)) :
    expectedMismatchRate W (erasureOnlyMetric W) k P =
      (k : ℝ)⁻¹ * ∑ x : Fin k → X, ∑ y : Fin k → Y,
        (P x).toReal * (dmcExtend k W x y).toReal *
          (if P x * dmcExtend k W x y = 0 then 0
           else -Real.log (∑ x' : Fin k → X,
             if dmcExtend k W x' y = 0 then 0 else (P x').toReal)) := by
  rw [expectedMismatchRate_def, gmiRate_apply]; congr 1
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hjoint : P x * dmcExtend k W x y = 0
  · rw [gmiTerm_zero_of_joint_eq_zero _ _ _ hjoint]; simp only [hjoint, ↓reduceIte, mul_zero]
  · have hw : dmcExtend k W x y ≠ 0 := right_ne_zero_of_mul hjoint
    rw [gmiIntegrand_apply, prodMetric_erasureOnlyMetric, erasureOnlyMetric_apply]
    simp only [hjoint, hw, ↓reduceIte, Real.rpow_one, NNReal.coe_one, one_div, Real.log_inv]
    rw [show (∑ x' : Fin k → X, (P x').toReal * (prodMetric k (erasureOnlyMetric W) x' y : ℝ)) =
        ∑ x' : Fin k → X, if dmcExtend k W x' y = 0 then 0 else (P x').toReal from
      Finset.sum_congr rfl fun x' _ ↦ by
        rw [prodMetric_erasureOnlyMetric, erasureOnlyMetric_apply]; split_ifs <;> simp]

end ParticularMetrics

end Papers.arxiv_2604_17964
