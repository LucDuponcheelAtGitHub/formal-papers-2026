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

public import Papers.arxiv_2604_17964.CapacityAndExpectation

/-!
# Special Cases: Maximum Metric Decoding and Power-Tilted Metrics

Formalizes Sections 4.A and 4.B of Molina and Guillén i Fàbregas,
*Mismatch Capacity under Stochastic Decoding* (`arXiv:2604.17964v1`).

## Main declarations

- Section 4.A (Maximum metric decoding):
  `Papers.arxiv_2604_17964.pairwiseTieProb`,
  `Papers.arxiv_2604_17964.normMaxMetricDensity`,
  `Papers.arxiv_2604_17964.maxMetricRate`,
  `Papers.arxiv_2604_17964.maxMetricCapacity`,
  `Papers.arxiv_2604_17964.pairwiseTieProb_le_div_of_monotone`,
  `Papers.arxiv_2604_17964.mismatchedInfoDensity_comp_le_log_inv_pairwiseTieProb`,
  `Papers.arxiv_2604_17964.spectralInfMismatchRate_comp_le_maxMetricRate`,
  `Papers.arxiv_2604_17964.mismatchCapacity_le_maxMetricCapacity`,
  `Papers.arxiv_2604_17964.mismatchCapacity_comp_le_maxMetricCapacity`.
- Section 4.B (Power-tilted stochastic decoding):
  `Papers.arxiv_2604_17964.rpowMetric`,
  `Papers.arxiv_2604_17964.coe_rpowMetric_of_pos`,
  `Papers.arxiv_2604_17964.normTiltedMismatchDensity_rpow`,
  `Papers.arxiv_2604_17964.mismatchCapacity_rpowMetric_eq`,
  `Papers.arxiv_2604_17964.iSup_tiltedSpectralInf_rpowMetric_eq`,
  `Papers.arxiv_2604_17964.mismatchCapacity_rpow_le_of_le`,
  `Papers.arxiv_2604_17964.mismatchCapacity_le_mismatchCapacity_rpow`,
  `Papers.arxiv_2604_17964.iSup_mismatchCapacity_rpowMetric_le_maxMetricCapacity`,
  `Papers.arxiv_2604_17964.tendsto_mismatchCapacity_rpowMetric_atTop`.

## Source correspondence

In `TIT_vsub.tex`:
- Section 4.A (Eqs. (69)–(75)):
  `pairwiseTieProb`, `normMaxMetricDensity`, `maxMetricRate`, `maxMetricCapacity`,
  `pairwiseTieProb_le_div_of_monotone`,
  `mismatchedInfoDensity_comp_le_log_inv_pairwiseTieProb`,
  `spectralInfMismatchRate_comp_le_maxMetricRate`,
  `mismatchCapacity_le_maxMetricCapacity`, `mismatchCapacity_comp_le_maxMetricCapacity`.
- Section 4.B (Eqs. (79), (82)):
  `rpowMetric`, `coe_rpowMetric_of_pos`, `normTiltedMismatchDensity_rpow`,
  `mismatchCapacity_rpowMetric_eq`, `iSup_tiltedSpectralInf_rpowMetric_eq`,
  `mismatchCapacity_rpow_le_of_le`, `mismatchCapacity_le_mismatchCapacity_rpow`,
  `mismatchCapacity_rpowMetric_zero`,
  `iSup_mismatchCapacity_rpowMetric_le_maxMetricCapacity`,
  `tendsto_mismatchCapacity_rpowMetric_atTop`.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_17964

open scoped BigOperators ENNReal NNReal Topology
open Filter InformationTheory MeasureTheory ProbabilityTheory Set

/-! ### Maximum metric decoding (Section 4.A) -/

section MaxMetricDecoding

variable {α β X Y : Type*}

/-- Pairwise tie probability `Pr[q(Xbar, y) ≥ q(x, y)]` under `Xbar ~ P` in `ℝ≥0∞`. -/
@[nolint defsWithUnderscore]
def pairwiseTieProb (P : PMF α) (q : StochasticMetric α β) (x : α) (y : β) : ℝ≥0∞ :=
  ∑' x' : α, if q x y ≤ q x' y then P x' else 0

/-- Definitional unfolding of `pairwiseTieProb`. -/
theorem pairwiseTieProb_def (P : PMF α) (q : StochasticMetric α β) (x : α) (y : β) :
    pairwiseTieProb P q x y = ∑' x' : α, if q x y ≤ q x' y then P x' else 0 := by rfl

/-- Outer-measure expression of `pairwiseTieProb`. -/
theorem pairwiseTieProb_eq_toOuterMeasure (P : PMF α) (q : StochasticMetric α β)
    (x : α) (y : β) :
    pairwiseTieProb P q x y = P.toOuterMeasure {x' | q x y ≤ q x' y} := by
  rw [pairwiseTieProb_def, PMF.toOuterMeasure_apply]
  refine tsum_congr fun x' ↦ ?_
  simp [Set.indicator_apply]

/-- `pairwiseTieProb` never exceeds `1`. -/
theorem pairwiseTieProb_le_one (P : PMF α) (q : StochasticMetric α β) (x : α) (y : β) :
    pairwiseTieProb P q x y ≤ 1 := by
  rw [pairwiseTieProb_def]
  exact (tsum_le_tsum fun x' ↦ by split_ifs <;> simp).trans_eq P.tsum_coe

/-- `pairwiseTieProb` is always finite (`< ⊤`). -/
theorem pairwiseTieProb_ne_top (P : PMF α) (q : StochasticMetric α β) (x : α) (y : β) :
    pairwiseTieProb P q x y ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (pairwiseTieProb_le_one P q x y)

/-- The event `{x' | q x y ≤ q x' y}` includes `x`, so `P x ≤ pairwiseTieProb P q x y`. -/
theorem le_pairwiseTieProb (P : PMF α) (q : StochasticMetric α β) (x : α) (y : β) :
    P x ≤ pairwiseTieProb P q x y := by
  rw [pairwiseTieProb_def]
  calc P x = if q x y ≤ q x y then P x else 0 := by simp
    _ ≤ ∑' x' : α, if q x y ≤ q x' y then P x' else 0 :=
      Summable.le_tsum (f := fun x' ↦ if q x y ≤ q x' y then P x' else 0)
        CompleteLattice.summable x fun _ _ ↦ zero_le

/-- On the support `x ∈ P.support`, `pairwiseTieProb` is strictly positive. -/
theorem pairwiseTieProb_pos_of_mem_support (P : PMF α) (q : StochasticMetric α β)
    {x : α} (y : β) (hx : x ∈ P.support) : 0 < pairwiseTieProb P q x y :=
  (pos_iff_ne_zero.mpr ((PMF.mem_support_iff P x).mp hx)).trans_le (le_pairwiseTieProb P q x y)

/-- When `P x ≠ 0`, `pairwiseTieProb` is strictly positive. -/
theorem pairwiseTieProb_pos_of_ne_zero (P : PMF α) (q : StochasticMetric α β)
    {x : α} (y : β) (hx : P x ≠ 0) : 0 < pairwiseTieProb P q x y :=
  pairwiseTieProb_pos_of_mem_support P q y ((PMF.mem_support_iff P x).mpr hx)

/-- When `q x y = 0`, every candidate achieves at least `q x y`, so `pairwiseTieProb = 1`. -/
theorem pairwiseTieProb_eq_one_of_zero (P : PMF α) (q : StochasticMetric α β)
    {x : α} {y : β} (hq : q x y = 0) : pairwiseTieProb P q x y = 1 := by
  rw [pairwiseTieProb_def]
  simp only [hq, zero_le, ↓reduceIte]
  exact P.tsum_coe

/-- Normalized `n`-letter maximum-metric information density `(1/n) log (1 / Φ_{q^n}(x^n, y^n))`.
-/
@[nolint defsWithUnderscore]
def normMaxMetricDensity (q : MetricSeq X Y) (P : InputDistSeq X) (n : ℕ)
    (z : (Fin n → X) × (Fin n → Y)) : EReal :=
  ((n : ℝ)⁻¹ : EReal) * ENNReal.log (1 / pairwiseTieProb (P n) (q n) z.1 z.2)

/-- Definitional unfolding of `normMaxMetricDensity`. -/
theorem normMaxMetricDensity_def (q : MetricSeq X Y) (P : InputDistSeq X) (n : ℕ)
    (z : (Fin n → X) × (Fin n → Y)) :
    normMaxMetricDensity q P n z =
      ((n : ℝ)⁻¹ : EReal) * ENNReal.log (1 / pairwiseTieProb (P n) (q n) z.1 z.2) := by rfl

/-- `normMaxMetricDensity` is unconditionally non-negative. -/
theorem normMaxMetricDensity_nonneg (q : MetricSeq X Y) (P : InputDistSeq X) (n : ℕ)
    (z : (Fin n → X) × (Fin n → Y)) : 0 ≤ normMaxMetricDensity q P n z := by
  rw [normMaxMetricDensity_def]
  have h1 : (1 : ℝ≥0∞) ≤ 1 / pairwiseTieProb (P n) (q n) z.1 z.2 := by
    rw [one_div]
    exact ENNReal.one_le_inv.mpr (pairwiseTieProb_le_one (P n) (q n) z.1 z.2)
  have hlog : (0 : EReal) ≤ ENNReal.log (1 / pairwiseTieProb (P n) (q n) z.1 z.2) := by
    simpa [ENNReal.log_one] using ENNReal.log_le_log h1
  exact mul_nonneg (EReal.coe_nonneg.mpr (inv_nonneg.mpr (Nat.cast_nonneg n))) hlog

/-- Maximum-metric spectral inf-information rate `\pliminf (1/n) log (1 / Φ_{q^n}(X^n, Y^n))`. -/
@[nolint defsWithUnderscore]
def maxMetricRate (W : ChannelSeq X Y) (q : MetricSeq X Y) (P : InputDistSeq X) : EReal :=
  pliminf (fun n ↦ channelJointPMF (P n) (W n)) (normMaxMetricDensity q P)

/-- Definitional unfolding of `maxMetricRate`. -/
theorem maxMetricRate_def (W : ChannelSeq X Y) (q : MetricSeq X Y) (P : InputDistSeq X) :
    maxMetricRate W q P =
      pliminf (fun n ↦ channelJointPMF (P n) (W n)) (normMaxMetricDensity q P) := by rfl

/-- Maximum-metric capacity `C_q^{mm}(W) = \sup_{P_X} \pliminf (1/n) log (1 / Φ_{q^n})`. -/
@[nolint defsWithUnderscore]
def maxMetricCapacity (W : ChannelSeq X Y) (q : MetricSeq X Y) : EReal :=
  ⨆ P : InputDistSeq X, maxMetricRate W q P

/-- Definitional unfolding of `maxMetricCapacity`. -/
theorem maxMetricCapacity_def (W : ChannelSeq X Y) (q : MetricSeq X Y) :
    maxMetricCapacity W q = ⨆ P : InputDistSeq X, maxMetricRate W q P := by rfl

/-- Unconditional Markov inequality in product form for any non-decreasing scalar transform `f`.
-/
theorem mul_pairwiseTieProb_le_mismatchedDenom_of_monotone (P : PMF α)
    (q : StochasticMetric α β) {f : ℝ≥0 → ℝ≥0} (hf : Monotone f) (x : α) (y : β) :
    (f (q x y) : ℝ≥0∞) * pairwiseTieProb P q x y ≤
      mismatchedDenom P (fun a b ↦ f (q a b)) y := by
  rw [pairwiseTieProb_def, mismatchedDenom_def, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun x' ↦ ?_
  by_cases hle : q x y ≤ q x' y
  · simp only [hle, ↓reduceIte]
    rw [mul_comm (f (q x y) : ℝ≥0∞) (P x')]
    exact mul_le_mul_of_nonneg_left (ENNReal.coe_le_coe.mpr (hf hle)) zero_le
  · simp [hle]

/-- Markov inequality for the pairwise tie probability under a non-decreasing scalar transform
`f` whenever `0 < f (q x y)`. -/
theorem pairwiseTieProb_le_div_of_monotone (P : PMF α) (q : StochasticMetric α β)
    {f : ℝ≥0 → ℝ≥0} (hf : Monotone f) {x : α} {y : β} (hq : 0 < f (q x y)) :
    pairwiseTieProb P q x y ≤
      mismatchedDenom P (fun a b ↦ f (q a b)) y / (f (q x y) : ℝ≥0∞) := by
  have hc0 : (f (q x y) : ℝ≥0∞) ≠ 0 := by exact_mod_cast hq.ne'
  rw [ENNReal.le_div_iff_mul_le (Or.inl hc0) (Or.inl ENNReal.coe_ne_top), mul_comm]
  exact mul_pairwiseTieProb_le_mismatchedDenom_of_monotone P q hf x y

/-- Markov inequality for the pairwise tie probability when `0 < q x y`. -/
theorem pairwiseTieProb_le_div (P : PMF α) (q : StochasticMetric α β) {x : α} {y : β}
    (hq : 0 < q x y) :
    pairwiseTieProb P q x y ≤ mismatchedDenom P q y / (q x y : ℝ≥0∞) :=
  pairwiseTieProb_le_div_of_monotone P q monotone_id hq

/-- Pointwise information-density comparison `i_{f(q)}(x, y) ≤ log (1 / Φ_q(x, y))` holds
unconditionally for every non-decreasing `f : ℝ≥0 → ℝ≥0` (including `f(q) = 0`, `Φ_q = 0`, and
`E[f(q)] = ⊤`). -/
theorem mismatchedInfoDensity_comp_le_log_inv_pairwiseTieProb (P : PMF α)
    (q : StochasticMetric α β) {f : ℝ≥0 → ℝ≥0} (hf : Monotone f) (x : α) (y : β) :
    mismatchedInfoDensity P (fun a b ↦ f (q a b)) x y ≤
      ENNReal.log (1 / pairwiseTieProb P q x y) := by
  rw [mismatchedInfoDensity_def]
  refine ENNReal.log_le_log ?_
  by_cases hphi : pairwiseTieProb P q x y = 0
  · simp [hphi]
  by_cases hden0 : mismatchedDenom P (fun a b ↦ f (q a b)) y = 0
  · have hmul := mul_pairwiseTieProb_le_mismatchedDenom_of_monotone P q hf x y
    rw [hden0, nonpos_iff_eq_zero, mul_eq_zero] at hmul
    rcases hmul with hf0 | hphi0
    · simp [hf0]
    · exact absurd hphi0 hphi
  by_cases hdentop : mismatchedDenom P (fun a b ↦ f (q a b)) y = ⊤
  · simp [hdentop]
  rw [ENNReal.le_div_iff_mul_le (Or.inl hphi) (Or.inl (pairwiseTieProb_ne_top P q x y)),
    ENNReal.div_eq_inv_mul, mul_assoc, ← ENNReal.div_eq_inv_mul]
  exact ENNReal.div_le_of_le_mul
    ((mul_pairwiseTieProb_le_mismatchedDenom_of_monotone P q hf x y).trans_eq (one_mul _).symm)

/-- Pointwise information-density comparison `i_q(x, y) ≤ log (1 / Φ_q(x, y))`. -/
theorem mismatchedInfoDensity_le_log_inv_pairwiseTieProb (P : PMF α)
    (q : StochasticMetric α β) (x : α) (y : β) :
    mismatchedInfoDensity P q x y ≤ ENNReal.log (1 / pairwiseTieProb P q x y) :=
  mismatchedInfoDensity_comp_le_log_inv_pairwiseTieProb P q monotone_id x y

/-- Normalized `f(q)`-mismatched density never exceeds `normMaxMetricDensity`. -/
theorem normMismatchDensity_comp_le_normMaxMetricDensity {f : ℝ≥0 → ℝ≥0} (hf : Monotone f)
    (q : MetricSeq X Y) (P : InputDistSeq X) (n : ℕ) (z : (Fin n → X) × (Fin n → Y)) :
    normMismatchDensity (compMetric f q) P n z ≤ normMaxMetricDensity q P n z := by
  rw [normMismatchDensity_def, normMaxMetricDensity_def]
  have hcomp : compMetric f q n = fun a b ↦ f (q n a b) := by
    funext a b; exact compMetric_apply f q n a b
  have hlog : mismatchedInfoDensity (P n) (compMetric f q n) z.1 z.2 ≤
      ENNReal.log (1 / pairwiseTieProb (P n) (q n) z.1 z.2) := by
    rw [hcomp]
    exact mismatchedInfoDensity_comp_le_log_inv_pairwiseTieProb (P n) (q n) hf z.1 z.2
  exact mul_le_mul_of_nonneg_left hlog
    (EReal.coe_nonneg.mpr (inv_nonneg.mpr (Nat.cast_nonneg n)))

/-- For any non-decreasing `f`, the spectral inf-mismatched rate under `f(q)` is at most the
maximum-metric rate under `q`. -/
theorem spectralInfMismatchRate_comp_le_maxMetricRate (W : ChannelSeq X Y)
    {f : ℝ≥0 → ℝ≥0} (hf : Monotone f) (q : MetricSeq X Y) (P : InputDistSeq X) :
    spectralInfMismatchRate W (compMetric f q) P ≤ maxMetricRate W q P := by
  rw [spectralInfMismatchRate_def, maxMetricRate_def]
  exact pliminf_mono _ (normMismatchDensity_comp_le_normMaxMetricDensity hf q P)

/-- The spectral inf-mismatched rate under `q` is at most the maximum-metric rate under `q`. -/
theorem spectralInfMismatchRate_le_maxMetricRate (W : ChannelSeq X Y)
    (q : MetricSeq X Y) (P : InputDistSeq X) :
    spectralInfMismatchRate W q P ≤ maxMetricRate W q P := by
  have hid : compMetric id q = q := by funext n x y; exact compMetric_apply id q n x y
  simpa [hid] using spectralInfMismatchRate_comp_le_maxMetricRate W monotone_id q P

/-- Stochastic mismatch capacity under any non-decreasing metric transform `f(q)` is at most
the maximum-metric capacity `maxMetricCapacity W q`. -/
theorem mismatchCapacity_comp_le_maxMetricCapacity (W : ChannelSeq X Y)
    {f : ℝ≥0 → ℝ≥0} (hf : Monotone f) (q : MetricSeq X Y) :
    mismatchCapacity W (compMetric f q) ≤ maxMetricCapacity W q := by
  rw [mismatchCapacity_eq_iSup_spectralInf, maxMetricCapacity_def]
  exact iSup_mono fun P ↦ spectralInfMismatchRate_comp_le_maxMetricRate W hf q P

/-- Stochastic mismatch capacity under `q` is at most the maximum-metric capacity
`maxMetricCapacity W q`. -/
theorem mismatchCapacity_le_maxMetricCapacity (W : ChannelSeq X Y) (q : MetricSeq X Y) :
    mismatchCapacity W q ≤ maxMetricCapacity W q := by
  have hid : compMetric id q = q := by funext n x y; exact compMetric_apply id q n x y
  simpa [hid] using mismatchCapacity_comp_le_maxMetricCapacity W monotone_id q

end MaxMetricDecoding

/-! ### Stochastic decoder with power tilting `q^α` (Section 4.B) -/

section TiltedMetric

variable {X Y : Type*}

/-- Power-tilted decoding metric `q^α` defined pointwise by
`Real.toNNReal ((q n x y : ℝ) ^ α)`. -/
@[nolint defsWithUnderscore]
def rpowMetric (α : ℝ) (q : MetricSeq X Y) : MetricSeq X Y :=
  fun n x y ↦ Real.toNNReal ((q n x y : ℝ) ^ α)

/-- Definitional unfolding of `rpowMetric`. -/
theorem rpowMetric_def (α : ℝ) (q : MetricSeq X Y) :
    rpowMetric α q = fun n x y ↦ Real.toNNReal ((q n x y : ℝ) ^ α) := by rfl

/-- Pointwise evaluation of `rpowMetric`. -/
@[simp] theorem rpowMetric_apply (α : ℝ) (q : MetricSeq X Y) (n : ℕ)
    (x : Fin n → X) (y : Fin n → Y) :
    rpowMetric α q n x y = Real.toNNReal ((q n x y : ℝ) ^ α) := by rfl

/-- Power-tilting by `α = 1` leaves the decoding metric unchanged. -/
@[simp] theorem rpowMetric_one (q : MetricSeq X Y) : rpowMetric 1 q = q := by
  funext n x y
  simp [rpowMetric_apply]

/-- Power-tilting by `α = 0` yields the constant `1` decoding metric. -/
@[simp] theorem rpowMetric_zero (q : MetricSeq X Y) :
    rpowMetric 0 q = fun _ _ _ ↦ 1 := by
  funext n x y
  simp [rpowMetric_apply]

/-- Iterated power-tilting multiplies exponents:
`rpowMetric s (rpowMetric α q) = rpowMetric (s * α) q`. -/
theorem rpowMetric_rpowMetric (s α : ℝ) (q : MetricSeq X Y) :
    rpowMetric s (rpowMetric α q) = rpowMetric (s * α) q := by
  funext n x y
  rw [rpowMetric_apply, rpowMetric_apply, rpowMetric_apply,
    Real.coe_toNNReal _ (Real.rpow_nonneg (NNReal.coe_nonneg _) _),
    ← Real.rpow_mul (NNReal.coe_nonneg _), mul_comm α s]

/-- For `0 ≤ α`, coercing `rpowMetric α q n x y` to `ℝ≥0∞` agrees with
`(q n x y : ℝ≥0∞) ^ α`. -/
theorem coe_rpowMetric_of_nonneg {α : ℝ} (hα : 0 ≤ α) (q : MetricSeq X Y) (n : ℕ)
    (x : Fin n → X) (y : Fin n → Y) :
    ((rpowMetric α q n x y : ℝ≥0) : ℝ≥0∞) = (q n x y : ℝ≥0∞) ^ α := by
  rw [rpowMetric_apply]
  by_cases hq : q n x y = 0
  · rcases eq_or_lt_of_le hα with rfl | hαpos
    · simp [hq]
    · simp [hq, Real.zero_rpow hαpos.ne', ENNReal.zero_rpow_of_pos hαpos]
  · have hqpos : (0 : ℝ) < (q n x y : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hq)
    rw [ENNReal.coe_nnreal_eq, Real.coe_toNNReal _ (Real.rpow_nonneg hqpos.le _),
      ← ENNReal.ofReal_rpow_of_pos hqpos, ENNReal.ofReal_coe_nnreal]

/-- For `0 < α`, coercing `rpowMetric α q n x y` to `ℝ≥0∞` agrees with
`(q n x y : ℝ≥0∞) ^ α`. -/
theorem coe_rpowMetric_of_pos {α : ℝ} (hα : 0 < α) (q : MetricSeq X Y) (n : ℕ)
    (x : Fin n → X) (y : Fin n → Y) :
    ((rpowMetric α q n x y : ℝ≥0) : ℝ≥0∞) = (q n x y : ℝ≥0∞) ^ α :=
  coe_rpowMetric_of_nonneg hα.le q n x y

/-- `rpowMetric α q` is the composition `compMetric` with `t ↦ Real.toNNReal ((t : ℝ) ^ α)`. -/
theorem rpowMetric_eq_compMetric (α : ℝ) (q : MetricSeq X Y) :
    rpowMetric α q = compMetric (fun t : ℝ≥0 ↦ Real.toNNReal ((t : ℝ) ^ α)) q := by
  funext n x y
  rw [rpowMetric_apply, compMetric_apply]

/-- For `0 ≤ α`, `t ↦ Real.toNNReal ((t : ℝ) ^ α)` is monotone on `ℝ≥0`. -/
theorem monotone_nnreal_rpow {α : ℝ} (hα : 0 ≤ α) :
    Monotone (fun t : ℝ≥0 ↦ Real.toNNReal ((t : ℝ) ^ α)) := fun _ _ hab ↦
  Real.toNNReal_le_toNNReal (Real.rpow_le_rpow (NNReal.coe_nonneg _)
    (NNReal.coe_le_coe.mpr hab) hα)

/-- For any `0 ≤ α`, the mismatch capacity under `rpowMetric α q` is at most
`maxMetricCapacity W q`. -/
theorem mismatchCapacity_rpowMetric_le_maxMetricCapacity (W : ChannelSeq X Y)
    {α : ℝ} (hα : 0 ≤ α) (q : MetricSeq X Y) :
    mismatchCapacity W (rpowMetric α q) ≤ maxMetricCapacity W q := by
  rw [rpowMetric_eq_compMetric]
  exact mismatchCapacity_comp_le_maxMetricCapacity W (monotone_nnreal_rpow hα) q

/-- Tilted normalizing denominator of `rpowMetric α q` at `s` equals the denominator of `q` at
`s * α` whenever `0 < α`. -/
theorem tiltedMismatchDenom_rpow {α : ℝ} (hα : 0 < α) (q : MetricSeq X Y) {n : ℕ}
    (P : PMF (Fin n → X)) (s : ℝ) (y : Fin n → Y) :
    tiltedMismatchDenom P (rpowMetric α q n) s y = tiltedMismatchDenom P (q n) (s * α) y := by
  rw [tiltedMismatchDenom_def, tiltedMismatchDenom_def]
  refine tsum_congr fun x ↦ ?_
  rw [coe_rpowMetric_of_pos hα, ← ENNReal.rpow_mul, mul_comm α s]

/-- Tilted mismatched information density of `rpowMetric α q` at `s` equals that of `q` at
`s * α` whenever `0 < α`. -/
theorem tiltedMismatchInfoDensity_rpow {α : ℝ} (hα : 0 < α) (q : MetricSeq X Y) {n : ℕ}
    (P : PMF (Fin n → X)) (s : ℝ) (x : Fin n → X) (y : Fin n → Y) :
    tiltedMismatchInfoDensity P (rpowMetric α q n) s x y =
      tiltedMismatchInfoDensity P (q n) (s * α) x y := by
  rw [tiltedMismatchInfoDensity_def, tiltedMismatchInfoDensity_def,
    coe_rpowMetric_of_pos hα, ← ENNReal.rpow_mul, mul_comm α s,
    tiltedMismatchDenom_rpow hα]

/-- Normalized tilted mismatched density of `rpowMetric α q` at `s` equals that of `q` at
`s * α` whenever `0 < α`. -/
theorem normTiltedMismatchDensity_rpow {α : ℝ} (hα : 0 < α) (q : MetricSeq X Y)
    (P : InputDistSeq X) (s : ℝ) :
    normTiltedMismatchDensity (rpowMetric α q) P s =
      normTiltedMismatchDensity q P (s * α) := by
  funext n z
  rw [normTiltedMismatchDensity_def, normTiltedMismatchDensity_def,
    tiltedMismatchInfoDensity_rpow hα]

/-- Normalized mismatched density of `rpowMetric α q` equals the `α`-tilted mismatched density
of `q` whenever `0 < α`. -/
theorem normMismatchDensity_rpowMetric {α : ℝ} (hα : 0 < α) (q : MetricSeq X Y)
    (P : InputDistSeq X) :
    normMismatchDensity (rpowMetric α q) P = normTiltedMismatchDensity q P α := by
  funext n z
  rw [← normTiltedMismatchDensity_one, normTiltedMismatchDensity_rpow hα, one_mul]

/-- Spectral mismatched inf-information rate of `rpowMetric α q` equals the `α`-tilted
spectral inf-rate of `q` whenever `0 < α`. -/
theorem spectralInfMismatchRate_rpowMetric (W : ChannelSeq X Y) {α : ℝ} (hα : 0 < α)
    (q : MetricSeq X Y) (P : InputDistSeq X) :
    spectralInfMismatchRate W (rpowMetric α q) P =
      pliminf (fun n ↦ channelJointPMF (P n) (W n)) (normTiltedMismatchDensity q P α) := by
  rw [spectralInfMismatchRate_def, normMismatchDensity_rpowMetric hα]

/-- Mismatch capacity under the tilted metric `rpowMetric α q` (`0 < α`) equals the supremum of
the spectral mismatched inf-information rates. -/
theorem mismatchCapacity_rpowMetric_eq (W : ChannelSeq X Y) {α : ℝ} (_hα : 0 < α)
    (q : MetricSeq X Y) :
    mismatchCapacity W (rpowMetric α q) =
      ⨆ P : InputDistSeq X, spectralInfMismatchRate W (rpowMetric α q) P :=
  mismatchCapacity_eq_iSup_spectralInf W (rpowMetric α q)

/-- Mismatch capacity under `rpowMetric α q` (`0 < α`) expressed via `α`-tilted densities. -/
theorem mismatchCapacity_rpowMetric_eq_iSup_tilted (W : ChannelSeq X Y) {α : ℝ} (hα : 0 < α)
    (q : MetricSeq X Y) :
    mismatchCapacity W (rpowMetric α q) =
      ⨆ P : InputDistSeq X,
        pliminf (fun n ↦ channelJointPMF (P n) (W n)) (normTiltedMismatchDensity q P α) := by
  rw [mismatchCapacity_rpowMetric_eq W hα q]
  exact iSup_congr fun P ↦ spectralInfMismatchRate_rpowMetric W hα q P

/-- Optimizing the `(s * α)`-tilted spectral inf-rate over `s ∈ (0, 1]` and `P` recovers
`mismatchCapacity W (rpowMetric α q)` whenever `0 < α`. -/
theorem iSup_tiltedSpectralInf_rpowMetric_eq (W : ChannelSeq X Y) {α : ℝ} (hα : 0 < α)
    (q : MetricSeq X Y) :
    (⨆ P : InputDistSeq X, ⨆ s ∈ Set.Ioc (0 : ℝ) 1,
        pliminf (fun n ↦ channelJointPMF (P n) (W n))
          (normTiltedMismatchDensity q P (s * α))) =
      mismatchCapacity W (rpowMetric α q) := by
  have h := iSup_tiltedSpectralInf_eq_mismatchCapacity W (rpowMetric α q)
  simpa only [normTiltedMismatchDensity_rpow hα q] using h

/-- Monotonicity of power-tilted mismatch capacity: if `0 < α ≤ β`, then
`mismatchCapacity W (rpowMetric α q) ≤ mismatchCapacity W (rpowMetric β q)`. -/
theorem mismatchCapacity_rpow_le_of_le (W : ChannelSeq X Y) (q : MetricSeq X Y)
    {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) :
    mismatchCapacity W (rpowMetric α q) ≤ mismatchCapacity W (rpowMetric β q) := by
  have hβ : 0 < β := lt_of_lt_of_le hα hαβ
  have hs : α / β ∈ Set.Ioc (0 : ℝ) 1 := ⟨div_pos hα hβ, (div_le_one hβ).mpr hαβ⟩
  rw [mismatchCapacity_rpowMetric_eq_iSup_tilted W hα q]
  refine iSup_le fun P ↦ ?_
  calc pliminf (fun n ↦ channelJointPMF (P n) (W n)) (normTiltedMismatchDensity q P α)
      = pliminf (fun n ↦ channelJointPMF (P n) (W n))
          (normTiltedMismatchDensity (rpowMetric β q) P (α / β)) := by
        rw [normTiltedMismatchDensity_rpow hβ q P (α / β), div_mul_cancel₀ α hβ.ne']
    _ ≤ mismatchCapacity W (rpowMetric β q) :=
        tiltedSpectralInf_le_mismatchCapacity W (rpowMetric β q) P hs

/-- Power tilting with `1 ≤ α` can only improve capacity:
`mismatchCapacity W q ≤ mismatchCapacity W (rpowMetric α q)`. -/
theorem mismatchCapacity_le_mismatchCapacity_rpow (W : ChannelSeq X Y) (q : MetricSeq X Y)
    {α : ℝ} (hα : 1 ≤ α) :
    mismatchCapacity W q ≤ mismatchCapacity W (rpowMetric α q) := by
  simpa [rpowMetric_one] using mismatchCapacity_rpow_le_of_le W q zero_lt_one hα

/-- At `α = 0` on a non-empty input alphabet `X`, the constant metric `rpowMetric 0 q ≡ 1` has
zero mismatch capacity. -/
theorem mismatchCapacity_rpowMetric_zero [Nonempty X] (W : ChannelSeq X Y) (q : MetricSeq X Y) :
    mismatchCapacity W (rpowMetric 0 q) = 0 := by
  rw [mismatchCapacity_eq_iSup_spectralInf]
  have hrate : ∀ P : InputDistSeq X,
      spectralInfMismatchRate W (rpowMetric 0 q) P = 0 := fun P ↦ by
    have hdens : normMismatchDensity (rpowMetric 0 q) P = fun _ _ ↦ (0 : EReal) := by
      funext n z
      rw [normMismatchDensity_def, mismatchedInfoDensity_def, rpowMetric_zero]
      have hden : mismatchedDenom (P n) (fun _ _ ↦ (1 : ℝ≥0)) z.2 = 1 := by
        rw [mismatchedDenom_def]
        simp [(P n).tsum_coe]
      simp [hden]
    rw [spectralInfMismatchRate_def, hdens]
    refine le_antisymm ?_ ?_
    · rw [pliminf_def]
      refine sSup_le ?_
      rintro _ ⟨r, hr, rfl⟩
      rw [← EReal.coe_zero, EReal.coe_le_coe_iff]
      by_contra hrpos
      push Not at hrpos
      have hprob : ∀ n, probLe (channelJointPMF (P n) (W n)) (fun _ ↦ (0 : EReal)) r = 1 :=
        fun n ↦ by
          rw [probLe_def, PMF.toOuterMeasure_apply]
          have hle0 : (0 : EReal) ≤ (r : EReal) := EReal.coe_nonneg.mpr hrpos.le
          simp [hle0, (channelJointPMF (P n) (W n)).tsum_coe]
      rw [Set.mem_ofPred_eq] at hr
      simp_rw [hprob, Filter.limsup_const] at hr
      norm_num at hr
    · by_contra hlt
      obtain ⟨r, hlt', hr0⟩ := EReal.exists_between_coe_real (not_le.mp hlt)
      have hprob0 : ∀ n, probLe (channelJointPMF (P n) (W n)) (fun _ ↦ (0 : EReal)) r = 0 :=
        fun n ↦ by
          rw [probLe_def, PMF.toOuterMeasure_apply]
          have hnot : ¬ (0 : EReal) ≤ (r : EReal) := not_le.mpr hr0
          simp [hnot]
      have hle := coe_le_pliminf_of_tendsto (fun n ↦ channelJointPMF (P n) (W n))
        (fun _ _ ↦ (0 : EReal)) (α := r)
        (tendsto_const_nhds.congr fun n ↦ (hprob0 n).symm)
      exact not_lt_of_ge hle hlt'
  have _ : Nonempty (InputDistSeq X) := ⟨fun _ ↦ PMF.pure (fun _ ↦ Classical.arbitrary X)⟩
  simp_rw [hrate, iSup_const]

/-- As `α → ∞`, the supremum of power-tilted mismatch capacities
`mismatchCapacity W (rpowMetric α q)` over `0 < α` is bounded above by the maximum-metric
capacity `maxMetricCapacity W q`. -/
theorem iSup_mismatchCapacity_rpowMetric_le_maxMetricCapacity (W : ChannelSeq X Y)
    (q : MetricSeq X Y) :
    (⨆ α : {α : ℝ // 0 < α}, mismatchCapacity W (rpowMetric α.1 q)) ≤ maxMetricCapacity W q :=
  iSup_le fun α ↦ mismatchCapacity_rpowMetric_le_maxMetricCapacity W α.2.le q

/-- Monotone `(n, ∞)` limit: as `α → ∞`, `mismatchCapacity W (rpowMetric α q)` converges in
`EReal` to `⨆ α : {α : ℝ // 0 < α}, mismatchCapacity W (rpowMetric α.1 q)` (bounded above by
`maxMetricCapacity W q`). -/
theorem tendsto_mismatchCapacity_rpowMetric_atTop (W : ChannelSeq X Y) (q : MetricSeq X Y) :
    Tendsto (fun α : ℝ ↦ mismatchCapacity W (rpowMetric α q)) atTop
      (𝓝 (⨆ α : {α : ℝ // 0 < α}, mismatchCapacity W (rpowMetric α.1 q))) := by
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨α₀, hα₀⟩ := lt_iSup_iff.mp ha
    exact (eventually_ge_atTop α₀.1).mono fun α hα ↦
      hα₀.trans_le (mismatchCapacity_rpow_le_of_le W q α₀.2 hα)
  · exact (eventually_gt_atTop (0 : ℝ)).mono fun α hα ↦
      (le_iSup (fun β : {β : ℝ // 0 < β} ↦ mismatchCapacity W (rpowMetric β.1 q))
        ⟨α, hα⟩).trans_lt hb

end TiltedMetric

end Papers.arxiv_2604_17964
