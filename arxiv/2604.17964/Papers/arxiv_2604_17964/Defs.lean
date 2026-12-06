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

public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Codebooks, Stochastic Likelihood Decoders, and Information Densities

Formalizes codebooks, stochastic likelihood decoders, channel/metric/input sequences, and
`EReal`-valued matched and mismatched information densities from Section 2 (Definitions 1–3)
of Molina and Guillén i Fàbregas,
*Mismatch Capacity under Stochastic Decoding* (`arXiv:2604.17964v1`).

## Main declarations

- `Papers.arxiv_2604_17964.StochasticCode`, `Papers.arxiv_2604_17964.codeRate`,
  `Papers.arxiv_2604_17964.codebookPMF`,
  `Papers.arxiv_2604_17964.codebookPMF_apply_of_injective`,
  `Papers.arxiv_2604_17964.tsum_codebookPMF_mul`.
- `Papers.arxiv_2604_17964.StochasticMetric`, `Papers.arxiv_2604_17964.matchedMetric`,
  `Papers.arxiv_2604_17964.prodMetric`, `Papers.arxiv_2604_17964.ChannelSeq`,
  `Papers.arxiv_2604_17964.MetricSeq`, `Papers.arxiv_2604_17964.InputDistSeq`.
- `Papers.arxiv_2604_17964.stochDecoderDenom`, `Papers.arxiv_2604_17964.stochDecoderProb`,
  `Papers.arxiv_2604_17964.stochCorrectProb`, `Papers.arxiv_2604_17964.stochErrorProb`,
  `Papers.arxiv_2604_17964.detErrorProb`,
  `Papers.arxiv_2604_17964.detErrorProb_eq_avgBlockError`.
- `Papers.arxiv_2604_17964.mismatchedDenom`, `Papers.arxiv_2604_17964.mismatchedInfoDensity`,
  `Papers.arxiv_2604_17964.matchedInfoDensity`, `Papers.arxiv_2604_17964.normMismatchDensity`,
  `Papers.arxiv_2604_17964.normMismatchDensityReal`,
  `Papers.arxiv_2604_17964.normMatchedDensity`.

## Source correspondence

In `TIT_vsub.tex`:
- Definition 1: `StochasticCode`, `codeRate`, `codebookPMF`.
- Definition 2, Eq. (2): `stochDecoderDenom`, `stochDecoderProb`.
- Eqs. (21)–(23): `stochCorrectProb`, `stochErrorProb`.
- Definition 3: `ChannelSeq`, `MetricSeq`, `InputDistSeq`.
- Eq. (14): `mismatchedDenom`, `mismatchedInfoDensity`, `matchedInfoDensity`,
  `normMismatchDensity`, `normMismatchDensityReal`, `normMatchedDensity`.

## Formalization Notes

- When `M_n = 0`, `(1/n) log M_n` and `1/M_n` are ill-defined; code definitions carry explicit
  `0 < M` guards.
- When the decoder denominator vanishes, `stochDecoderProb` evaluates to `0` (`0 / 0 = 0` in
  `ℝ≥0∞`, corresponding to an erasure).
- `StochasticCode` models a message-indexed codebook `Fin M → (Fin n → X)` without requiring
  distinct codewords (`Function.Injective encoder`), matching random-coding ensembles where
  codewords are drawn i.i.d.; see `codebookPMF_apply_of_injective` and
  `isStochAchievableRate_iff_injective`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2604_17964

/-! ### Codebooks, stochastic metrics, and general sequences -/

section CodesAndMetrics

variable {α β X Y : Type*}

/-- Non-negative stochastic decoding metric `q : α → β → ℝ≥0`. -/
@[nolint defsWithUnderscore]
abbrev StochasticMetric (α β : Type*) : Type _ := α → β → ℝ≥0

/-- Single-letter discrete channel viewed as a non-negative decoding metric `q(x, y) = W(y | x)`. -/
@[nolint defsWithUnderscore]
def matchedMetric (W : DiscreteChannel α β) : StochasticMetric α β :=
  fun x y ↦ (W x y).toNNReal

/-- Definitional unfolding of `matchedMetric`. -/
theorem matchedMetric_def (W : DiscreteChannel α β) :
    matchedMetric W = fun x y ↦ (W x y).toNNReal := by rfl

/-- Pointwise evaluation of `matchedMetric`. -/
theorem matchedMetric_apply (W : DiscreteChannel α β) (x : α) (y : β) :
    matchedMetric W x y = (W x y).toNNReal := by rfl

/-- Embedding `matchedMetric W x y` into `ℝ≥0∞` recovers `W x y`. -/
@[simp] theorem coe_matchedMetric_apply (W : DiscreteChannel α β) (x : α) (y : β) :
    ((matchedMetric W x y : ℝ≥0) : ℝ≥0∞) = W x y :=
  ENNReal.coe_toNNReal (PMF.apply_ne_top (W x) y)

/-- `n`-fold product decoding metric `q^n(x^n, y^n) = ∏ i, q(x_i, y_i)`. -/
@[nolint defsWithUnderscore]
def prodMetric (n : ℕ) (q : StochasticMetric X Y) :
    StochasticMetric (Fin n → X) (Fin n → Y) :=
  fun x y ↦ ∏ i : Fin n, q (x i) (y i)

/-- Definitional unfolding of `prodMetric`. -/
theorem prodMetric_def (n : ℕ) (q : StochasticMetric X Y) :
    prodMetric n q = fun x y ↦ ∏ i : Fin n, q (x i) (y i) := by rfl

/-- Pointwise evaluation of `prodMetric`. -/
@[simp] theorem prodMetric_apply (n : ℕ) (q : StochasticMetric X Y)
    (x : Fin n → X) (y : Fin n → Y) :
    prodMetric n q x y = ∏ i : Fin n, q (x i) (y i) := by rfl

/-- Product metric coerced to `ℝ≥0∞` factors over coordinates. -/
theorem coe_prodMetric_apply (n : ℕ) (q : StochasticMetric X Y)
    (x : Fin n → X) (y : Fin n → Y) :
    ((prodMetric n q x y : ℝ≥0) : ℝ≥0∞) = ∏ i : Fin n, (q (x i) (y i) : ℝ≥0∞) := by
  simp [prodMetric_apply]

/-- A `prodMetric` of a `matchedMetric` matches `dmcExtend`. -/
theorem coe_prodMetric_matchedMetric (n : ℕ) (W : DiscreteChannel X Y)
    (x : Fin n → X) (y : Fin n → Y) :
    ((prodMetric n (matchedMetric W) x y : ℝ≥0) : ℝ≥0∞) = dmcExtend n W x y := by
  rw [coe_prodMetric_apply]
  simp [dmcExtend_apply, PMF.pi_apply]

/-- `n`-letter channel sequence `W = {W^n}_{n ≥ 1}`. -/
@[nolint defsWithUnderscore]
abbrev ChannelSeq (X Y : Type*) : Type _ :=
  (n : ℕ) → DiscreteChannel (Fin n → X) (Fin n → Y)

/-- `n`-letter decoding metric sequence `q = {q^n}_{n ≥ 1}`. -/
@[nolint defsWithUnderscore]
abbrev MetricSeq (X Y : Type*) : Type _ :=
  (n : ℕ) → StochasticMetric (Fin n → X) (Fin n → Y)

/-- `n`-letter input probability distribution sequence `P_X = {P_{X^n}}_{n ≥ 1}`. -/
@[nolint defsWithUnderscore]
abbrev InputDistSeq (X : Type*) : Type _ :=
  (n : ℕ) → PMF (Fin n → X)

/-- `(n, M)` message-indexed codebook mapping each message `m : Fin M` to a codeword in
`Fin n → X` (codewords need not be distinct, matching random-coding ensembles; operational
achievability and capacity are unchanged under distinct-codeword restriction by
`isStochAchievableRate_iff_injective`). -/
@[ext]
structure StochasticCode (X : Type*) (n M : ℕ) where
  /-- Codeword assignment for message index `m : Fin M`. -/
  encoder : Fin M → (Fin n → X)

attribute [nolint defsWithUnderscore] StochasticCode.encoder

/-- Rate `(1 / n) * log M` (in nats per channel use) of an `(n, M)` code. -/
@[nolint defsWithUnderscore]
def codeRate (n M : ℕ) : ℝ :=
  (n : ℝ)⁻¹ * Real.log (M : ℝ)

/-- Definitional unfolding of `codeRate`. -/
theorem codeRate_def (n M : ℕ) : codeRate n M = (n : ℝ)⁻¹ * Real.log (M : ℝ) := by rfl

/-- When `1 ≤ M`, `0 ≤ codeRate n M`. -/
theorem codeRate_nonneg {n M : ℕ} (hM : 1 ≤ M) : 0 ≤ codeRate n M :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Real.log_nonneg (by exact_mod_cast hM))

/-- Induced equiprobable codebook distribution `P_{X^n}^{C_n}` for `0 < M`. -/
@[nolint defsWithUnderscore]
def codebookPMF {M : ℕ} (hM : 0 < M) (enc : Fin M → α) : PMF α :=
  let _ : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
  (PMF.uniformFintype (Fin M)).map enc

/-- Definitional unfolding of `codebookPMF`. -/
theorem codebookPMF_def {M : ℕ} (hM : 0 < M) (enc : Fin M → α) :
    codebookPMF hM enc =
      @PMF.map (Fin M) α enc (@PMF.uniformFintype (Fin M) _ (Fin.pos_iff_nonempty.mp hM)) := by
  rfl

/-- Pointwise mass of `codebookPMF hM enc` in `ℝ≥0∞`. -/
@[simp] theorem codebookPMF_apply [DecidableEq α] {M : ℕ} (hM : 0 < M) (enc : Fin M → α)
    (x : α) :
    codebookPMF hM enc x = ∑ m : Fin M, if x = enc m then (M : ℝ≥0∞)⁻¹ else 0 := by
  let _ : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
  rw [codebookPMF_def, PMF.map_apply, tsum_fintype]
  exact Finset.sum_congr rfl fun m _ ↦ by simp [PMF.uniformFintype_apply]

/-- For an injective (distinct-codeword) encoder, `codebookPMF` equals `(M : ℝ≥0∞)⁻¹` on
`Set.range enc` and `0` elsewhere, matching `(1 / M) * 1{x ∈ C}` literally. -/
theorem codebookPMF_apply_of_injective {M : ℕ} (hM : 0 < M) {enc : Fin M → α}
    (hinj : Function.Injective enc) (x : α) [Decidable (x ∈ Set.range enc)] :
    codebookPMF hM enc x = if x ∈ Set.range enc then (M : ℝ≥0∞)⁻¹ else 0 := by
  let _ := Classical.decEq α
  rw [codebookPMF_apply]
  split_ifs with hx
  · obtain ⟨m₀, rfl⟩ := hx
    rw [Finset.sum_eq_single m₀]
    · simp
    · intro m _ hm
      simp [hinj.ne hm.symm]
    · intro hm₀
      exact absurd (Finset.mem_univ m₀) hm₀
  · refine Finset.sum_eq_zero fun m _ ↦ ?_
    simp [show x ≠ enc m from fun h ↦ hx ⟨m, h.symm⟩]

/-- Expectation of `f : α → ℝ≥0∞` under `codebookPMF hM enc` equals `(1/M) ∑ m, f (enc m)`. -/
theorem tsum_codebookPMF_mul {M : ℕ} (hM : 0 < M) (enc : Fin M → α) (f : α → ℝ≥0∞) :
    (∑' x : α, codebookPMF hM enc x * f x) = (M : ℝ≥0∞)⁻¹ * ∑ m : Fin M, f (enc m) := by
  classical
  simp_rw [codebookPMF_apply, Finset.sum_mul,
    Summable.tsum_finsetSum (fun _ _ ↦ CompleteLattice.summable), Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [tsum_eq_single (enc m)]
  · simp
  · intro x hx; simp [hx]

end CodesAndMetrics

/-! ### Stochastic likelihood decoder and error probabilities -/

section StochasticDecoder

variable {X Y α β : Type*}

/-- Normalization denominator `∑_{m'} q(enc m', y)` of the stochastic likelihood decoder. -/
@[nolint defsWithUnderscore]
def stochDecoderDenom (q : StochasticMetric α β) {M : ℕ} (enc : Fin M → α) (y : β) : ℝ≥0 :=
  ∑ m : Fin M, q (enc m) y

/-- Definitional unfolding of `stochDecoderDenom`. -/
theorem stochDecoderDenom_def (q : StochasticMetric α β) {M : ℕ} (enc : Fin M → α) (y : β) :
    stochDecoderDenom q enc y = ∑ m : Fin M, q (enc m) y := by rfl

/-- Stochastic decoder posterior probability `q(enc m, y) / ∑_{m'} q(enc m', y)` (`0` when the
denominator vanishes). -/
@[nolint defsWithUnderscore]
def stochDecoderProb (q : StochasticMetric α β) {M : ℕ} (enc : Fin M → α) (m : Fin M)
    (y : β) : ℝ≥0∞ :=
  (q (enc m) y : ℝ≥0∞) / (stochDecoderDenom q enc y : ℝ≥0∞)

/-- Definitional unfolding of `stochDecoderProb`. -/
theorem stochDecoderProb_def (q : StochasticMetric α β) {M : ℕ} (enc : Fin M → α) (m : Fin M)
    (y : β) :
    stochDecoderProb q enc m y =
      (q (enc m) y : ℝ≥0∞) / (stochDecoderDenom q enc y : ℝ≥0∞) := by rfl

/-- `stochDecoderProb` vanishes whenever `q (enc m) y = 0`. -/
@[simp] theorem stochDecoderProb_eq_zero_of_metric_zero (q : StochasticMetric α β) {M : ℕ}
    (enc : Fin M → α) {m : Fin M} {y : β} (hq : q (enc m) y = 0) :
    stochDecoderProb q enc m y = 0 := by
  simp [stochDecoderProb_def, hq]

/-- `stochDecoderProb` vanishes when the denominator vanishes. -/
theorem stochDecoderProb_of_denom_eq_zero (q : StochasticMetric α β) {M : ℕ}
    (enc : Fin M → α) (m : Fin M) {y : β} (hden : stochDecoderDenom q enc y = 0) :
    stochDecoderProb q enc m y = 0 := by
  rw [stochDecoderDenom_def, Finset.sum_eq_zero_iff] at hden
  have hq : q (enc m) y = 0 := hden m (Finset.mem_univ m)
  exact stochDecoderProb_eq_zero_of_metric_zero q enc hq

/-- Every message's metric is at most the denominator, so `stochDecoderProb ≤ 1`. -/
theorem stochDecoderProb_le_one (q : StochasticMetric α β) {M : ℕ} (enc : Fin M → α)
    (m : Fin M) (y : β) : stochDecoderProb q enc m y ≤ 1 := by
  by_cases h0 : stochDecoderDenom q enc y = 0
  · rw [stochDecoderProb_of_denom_eq_zero q enc m h0]; exact zero_le_one
  · rw [stochDecoderProb_def]
    have hle : q (enc m) y ≤ stochDecoderDenom q enc y := by
      rw [stochDecoderDenom_def]
      exact Finset.single_le_sum (f := fun m' ↦ q (enc m') y) (fun _ _ ↦ zero_le)
        (Finset.mem_univ m)
    exact ENNReal.div_le_of_le_mul (by simpa using ENNReal.coe_le_coe.mpr hle)

/-- `stochDecoderProb` is always finite (`< ⊤`). -/
theorem stochDecoderProb_ne_top (q : StochasticMetric α β) {M : ℕ} (enc : Fin M → α)
    (m : Fin M) (y : β) : stochDecoderProb q enc m y ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (stochDecoderProb_le_one q enc m y)

/-- Sum of `stochDecoderProb` over messages is `1` when the denominator is positive, `0`
otherwise. -/
theorem sum_stochDecoderProb (q : StochasticMetric α β) {M : ℕ} (enc : Fin M → α) (y : β) :
    (∑ m : Fin M, stochDecoderProb q enc m y) =
      if stochDecoderDenom q enc y = 0 then 0 else 1 := by
  split_ifs with h0
  · exact Finset.sum_eq_zero fun m _ ↦ stochDecoderProb_of_denom_eq_zero q enc m h0
  · simp_rw [stochDecoderProb_def, ENNReal.div_eq_inv_mul, ← Finset.mul_sum]
    have hsum : (∑ m : Fin M, (q (enc m) y : ℝ≥0∞)) = (stochDecoderDenom q enc y : ℝ≥0∞) := by
      rw [stochDecoderDenom_def, ENNReal.ofNNReal_finsetSum]
    rw [hsum, ENNReal.inv_mul_cancel (by exact_mod_cast h0) ENNReal.coe_ne_top]

/-- Average probability of correct decoding `P_c(C_n)` under stochastic likelihood decoding. -/
@[nolint defsWithUnderscore]
def stochCorrectProb (W : DiscreteChannel α β) (q : StochasticMetric α β) {M : ℕ}
    (_hM : 0 < M) (enc : Fin M → α) : ℝ :=
  ((M : ℝ≥0∞)⁻¹ * ∑ m : Fin M, ∑' y : β, W (enc m) y * stochDecoderProb q enc m y).toReal

/-- Definitional unfolding of `stochCorrectProb`. -/
theorem stochCorrectProb_def (W : DiscreteChannel α β) (q : StochasticMetric α β) {M : ℕ}
    (hM : 0 < M) (enc : Fin M → α) :
    stochCorrectProb W q hM enc =
      ((M : ℝ≥0∞)⁻¹ *
        ∑ m : Fin M, ∑' y : β, W (enc m) y * stochDecoderProb q enc m y).toReal := by rfl

/-- Average probability of decoding error `P_e(C_n) = 1 - P_c(C_n)`. -/
@[nolint defsWithUnderscore]
def stochErrorProb (W : DiscreteChannel α β) (q : StochasticMetric α β) {M : ℕ}
    (hM : 0 < M) (enc : Fin M → α) : ℝ :=
  1 - stochCorrectProb W q hM enc

/-- Definitional unfolding of `stochErrorProb`. -/
theorem stochErrorProb_def (W : DiscreteChannel α β) (q : StochasticMetric α β) {M : ℕ}
    (hM : 0 < M) (enc : Fin M → α) :
    stochErrorProb W q hM enc = 1 - stochCorrectProb W q hM enc := by rfl

private lemma stochCorrectProb_ennreal_le_one (W : DiscreteChannel α β) (q : StochasticMetric α β)
    {M : ℕ} (hM : 0 < M) (enc : Fin M → α) :
    (M : ℝ≥0∞)⁻¹ * ∑ m : Fin M, ∑' y : β, W (enc m) y * stochDecoderProb q enc m y ≤ 1 := by
  have h1 : ∀ m : Fin M, ∑' y : β, W (enc m) y * stochDecoderProb q enc m y ≤ 1 := fun m ↦ by
    calc ∑' y : β, W (enc m) y * stochDecoderProb q enc m y
        ≤ ∑' y : β, W (enc m) y * 1 :=
          tsum_le_tsum fun y ↦ mul_le_mul_of_nonneg_left (stochDecoderProb_le_one q enc m y) bot_le
      _ = 1 := by simp [(W (enc m)).tsum_coe]
  calc (M : ℝ≥0∞)⁻¹ * ∑ m : Fin M, ∑' y : β, W (enc m) y * stochDecoderProb q enc m y
      ≤ (M : ℝ≥0∞)⁻¹ * ∑ _m : Fin M, (1 : ℝ≥0∞) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦ h1 m) bot_le
    _ = (M : ℝ≥0∞)⁻¹ * (M : ℝ≥0∞) := by simp
    _ = 1 := ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hM.ne') (ENNReal.natCast_ne_top M)

/-- `0 ≤ stochCorrectProb`. -/
theorem stochCorrectProb_nonneg (W : DiscreteChannel α β) (q : StochasticMetric α β) {M : ℕ}
    (hM : 0 < M) (enc : Fin M → α) : 0 ≤ stochCorrectProb W q hM enc :=
  ENNReal.toReal_nonneg

/-- `stochCorrectProb ≤ 1`. -/
theorem stochCorrectProb_le_one (W : DiscreteChannel α β) (q : StochasticMetric α β) {M : ℕ}
    (hM : 0 < M) (enc : Fin M → α) : stochCorrectProb W q hM enc ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by simpa using stochCorrectProb_ennreal_le_one W q hM enc)

/-- `0 ≤ stochErrorProb`. -/
theorem stochErrorProb_nonneg (W : DiscreteChannel α β) (q : StochasticMetric α β) {M : ℕ}
    (hM : 0 < M) (enc : Fin M → α) : 0 ≤ stochErrorProb W q hM enc :=
  sub_nonneg.mpr (stochCorrectProb_le_one W q hM enc)

/-- `stochErrorProb ≤ 1`. -/
theorem stochErrorProb_le_one (W : DiscreteChannel α β) (q : StochasticMetric α β) {M : ℕ}
    (hM : 0 < M) (enc : Fin M → α) : stochErrorProb W q hM enc ≤ 1 :=
  sub_le_self 1 (stochCorrectProb_nonneg W q hM enc)

/-- Expectation form of `stochErrorProb`: average of `1 - stochDecoderProb`. -/
theorem stochErrorProb_eq_tsum (W : DiscreteChannel α β) (q : StochasticMetric α β) {M : ℕ}
    (hM : 0 < M) (enc : Fin M → α) :
    stochErrorProb W q hM enc =
      ((M : ℝ≥0∞)⁻¹ *
        ∑ m : Fin M, ∑' y : β, W (enc m) y * (1 - stochDecoderProb q enc m y)).toReal := by
  have hrow : ∀ m : Fin M,
      (∑' y : β, W (enc m) y * stochDecoderProb q enc m y) +
        (∑' y : β, W (enc m) y * (1 - stochDecoderProb q enc m y)) = 1 := fun m ↦ by
    rw [← tsum_add]
    have hpt : ∀ y : β, W (enc m) y * stochDecoderProb q enc m y +
        W (enc m) y * (1 - stochDecoderProb q enc m y) = W (enc m) y := fun y ↦ by
      rw [← mul_add, add_tsub_cancel_of_le (stochDecoderProb_le_one q enc m y), mul_one]
    simp_rw [hpt, (W (enc m)).tsum_coe]
  have hsum : (M : ℝ≥0∞)⁻¹ *
      (∑ m : Fin M, ∑' y : β, W (enc m) y * stochDecoderProb q enc m y) +
      (M : ℝ≥0∞)⁻¹ *
      (∑ m : Fin M, ∑' y : β, W (enc m) y * (1 - stochDecoderProb q enc m y)) = 1 := by
    rw [← mul_add, ← Finset.sum_add_distrib]
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hM.ne') (ENNReal.natCast_ne_top M)
  have h1 : ((M : ℝ≥0∞)⁻¹ *
      ∑ m : Fin M, ∑' y : β, W (enc m) y * stochDecoderProb q enc m y).toReal +
      ((M : ℝ≥0∞)⁻¹ *
      ∑ m : Fin M, ∑' y : β, W (enc m) y * (1 - stochDecoderProb q enc m y)).toReal = 1 := by
    have ha : (M : ℝ≥0∞)⁻¹ * ∑ m : Fin M, ∑' y : β, W (enc m) y * stochDecoderProb q enc m y ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (stochCorrectProb_ennreal_le_one W q hM enc)
    have hb : (M : ℝ≥0∞)⁻¹ * ∑ m : Fin M,
        ∑' y : β, W (enc m) y * (1 - stochDecoderProb q enc m y) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (le_trans le_add_self hsum.le)
    rw [← ENNReal.toReal_add ha hb, hsum, ENNReal.toReal_one]
  rw [stochErrorProb_def, stochCorrectProb_def]
  linarith

/-- Average block error probability for an arbitrary deterministic decoder `dec : β → Fin M`. -/
@[nolint defsWithUnderscore]
def detErrorProb (W : DiscreteChannel α β) {M : ℕ} (_hM : 0 < M) (enc : Fin M → α)
    (dec : β → Fin M) : ℝ :=
  1 - ((M : ℝ≥0∞)⁻¹ * ∑ m : Fin M, ∑' y : β, if dec y = m then W (enc m) y else 0).toReal

/-- Definitional unfolding of `detErrorProb`. -/
theorem detErrorProb_def (W : DiscreteChannel α β) {M : ℕ} (hM : 0 < M) (enc : Fin M → α)
    (dec : β → Fin M) :
    detErrorProb W hM enc dec =
      1 - ((M : ℝ≥0∞)⁻¹ *
        ∑ m : Fin M, ∑' y : β, if dec y = m then W (enc m) y else 0).toReal := by rfl

private lemma detCorrectProb_ennreal_le_one (W : DiscreteChannel α β) {M : ℕ} (hM : 0 < M)
    (enc : Fin M → α) (dec : β → Fin M) :
    (M : ℝ≥0∞)⁻¹ * ∑ m : Fin M, ∑' y : β, (if dec y = m then W (enc m) y else 0) ≤ 1 := by
  have h1 : ∀ m : Fin M, ∑' y : β, (if dec y = m then W (enc m) y else 0) ≤ 1 := fun m ↦
    (tsum_le_tsum fun y ↦ by split_ifs <;> simp).trans_eq (W (enc m)).tsum_coe
  calc (M : ℝ≥0∞)⁻¹ * ∑ m : Fin M, ∑' y : β, (if dec y = m then W (enc m) y else 0)
      ≤ (M : ℝ≥0∞)⁻¹ * ∑ _m : Fin M, (1 : ℝ≥0∞) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦ h1 m) bot_le
    _ = 1 := by
      simp [ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hM.ne') (ENNReal.natCast_ne_top M)]

/-- `0 ≤ detErrorProb`. -/
theorem detErrorProb_nonneg (W : DiscreteChannel α β) {M : ℕ} (hM : 0 < M) (enc : Fin M → α)
    (dec : β → Fin M) : 0 ≤ detErrorProb W hM enc dec := by
  rw [detErrorProb_def, sub_nonneg]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by simpa using detCorrectProb_ennreal_le_one W hM enc dec)

/-- `detErrorProb ≤ 1`. -/
theorem detErrorProb_le_one (W : DiscreteChannel α β) {M : ℕ} (hM : 0 < M) (enc : Fin M → α)
    (dec : β → Fin M) : detErrorProb W hM enc dec ≤ 1 :=
  sub_le_self 1 ENNReal.toReal_nonneg

/-- On a finite output alphabet `Y` and DMC extension, `detErrorProb` coincides with
`InformationTheory.avgBlockError`. -/
theorem detErrorProb_eq_avgBlockError [Fintype Y] {n M : ℕ} (hM : 0 < M)
    (W : DiscreteChannel X Y) (C : ChannelBlockCode X Y n M) :
    detErrorProb (dmcExtend n W) hM C.encoder C.decoder = avgBlockError W C := by
  classical
  rw [detErrorProb_def, avgBlockError_def]
  have hrow : ∀ m : Fin M,
      (∑ y : Fin n → Y, if C.decoder y = m then (dmcExtend n W (C.encoder m) y).toReal else 0) +
        codeWordError W C m = 1 := fun m ↦ by
    rw [codeWordError_def, ← Finset.sum_add_distrib]
    have hpt : ∀ y : Fin n → Y,
        (if C.decoder y = m then (dmcExtend n W (C.encoder m) y).toReal else 0) +
          (if C.decoder y ≠ m then (dmcExtend n W (C.encoder m) y).toReal else 0) =
          (dmcExtend n W (C.encoder m) y).toReal := fun y ↦ by
      by_cases h : C.decoder y = m <;> simp [h]
    simp_rw [hpt, (dmcExtend n W (C.encoder m)).sum_toReal_eq_one]
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_sum fun m _ ↦ by
      rw [tsum_fintype]; exact ENNReal.sum_ne_top.mpr fun y _ ↦ by
        split_ifs <;> [exact (dmcExtend n W _).apply_ne_top y; exact ENNReal.zero_ne_top]]
  have hsum_eq : (∑ m : Fin M, (∑' y : Fin n → Y,
      if C.decoder y = m then dmcExtend n W (C.encoder m) y else 0).toReal) =
      (M : ℝ) - ∑ m : Fin M, codeWordError W C m := by
    have hs : ∀ m : Fin M, (∑' y : Fin n → Y,
        if C.decoder y = m then dmcExtend n W (C.encoder m) y else 0).toReal =
        1 - codeWordError W C m := fun m ↦ by
      rw [tsum_fintype, ENNReal.toReal_sum fun y _ ↦ by
        split_ifs <;> [exact (dmcExtend n W _).apply_ne_top y; exact ENNReal.zero_ne_top]]
      have hite : ∀ y : Fin n → Y,
          (if C.decoder y = m then dmcExtend n W (C.encoder m) y else 0).toReal =
            if C.decoder y = m then (dmcExtend n W (C.encoder m) y).toReal else 0 := fun y ↦ by
        split_ifs <;> simp
      simp_rw [hite]
      linarith [hrow m]
    simp_rw [hs, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
  rw [hsum_eq, mul_sub, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hM.ne'), div_eq_inv_mul]
  ring

end StochasticDecoder

/-! ### Mismatched and matched information densities -/

section InformationDensities

variable {X Y α β : Type*}

/-- Mismatched normalizing expectation `∑_{xbar} P(xbar) q(xbar, y)` in `ℝ≥0∞`. -/
@[nolint defsWithUnderscore]
def mismatchedDenom (P : PMF α) (q : StochasticMetric α β) (y : β) : ℝ≥0∞ :=
  ∑' x : α, P x * (q x y : ℝ≥0∞)

/-- Definitional unfolding of `mismatchedDenom`. -/
theorem mismatchedDenom_def (P : PMF α) (q : StochasticMetric α β) (y : β) :
    mismatchedDenom P q y = ∑' x : α, P x * (q x y : ℝ≥0∞) := by rfl

/-- `mismatchedDenom` at `matchedMetric W` equals `channelOutputPMF P W y`. -/
@[simp] theorem mismatchedDenom_matchedMetric (P : PMF α) (W : DiscreteChannel α β) (y : β) :
    mismatchedDenom P (matchedMetric W) y = channelOutputPMF P W y := by
  rw [mismatchedDenom_def, channelOutputPMF_def, PMF.bind_apply]
  exact tsum_congr fun x ↦ by rw [coe_matchedMetric_apply]

/-- Codebook denominator relates to `stochDecoderDenom`: `M * E[q(Xbar, y)] = stochDecoderDenom`. -/
theorem mul_mismatchedDenom_codebookPMF {M : ℕ} (hM : 0 < M) (enc : Fin M → α)
    (q : StochasticMetric α β) (y : β) :
    (M : ℝ≥0∞) * mismatchedDenom (codebookPMF hM enc) q y =
      (stochDecoderDenom q enc y : ℝ≥0∞) := by
  rw [mismatchedDenom_def, tsum_codebookPMF_mul hM enc (fun x ↦ (q x y : ℝ≥0∞)), ← mul_assoc,
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hM.ne') (ENNReal.natCast_ne_top M), one_mul,
    stochDecoderDenom_def, ENNReal.ofNNReal_finsetSum]

/-- Mismatched information density `i_q(x, y) = log (q(x, y) / E[q(Xbar, y)])` in `EReal`
(in nats, taking value `⊥` when `q(x, y) = 0` or the denominator is `⊤`). -/
@[nolint defsWithUnderscore]
def mismatchedInfoDensity (P : PMF α) (q : StochasticMetric α β) (x : α) (y : β) : EReal :=
  ENNReal.log ((q x y : ℝ≥0∞) / mismatchedDenom P q y)

/-- Definitional unfolding of `mismatchedInfoDensity`. -/
theorem mismatchedInfoDensity_def (P : PMF α) (q : StochasticMetric α β) (x : α) (y : β) :
    mismatchedInfoDensity P q x y =
      ENNReal.log ((q x y : ℝ≥0∞) / mismatchedDenom P q y) := by rfl

/-- Matched information density `i(x, y) = log (W(y | x) / P_Y(y))` in `EReal`. -/
@[nolint defsWithUnderscore]
def matchedInfoDensity (P : PMF α) (W : DiscreteChannel α β) (x : α) (y : β) : EReal :=
  ENNReal.log (W x y / channelOutputPMF P W y)

/-- Definitional unfolding of `matchedInfoDensity`. -/
theorem matchedInfoDensity_def (P : PMF α) (W : DiscreteChannel α β) (x : α) (y : β) :
    matchedInfoDensity P W x y = ENNReal.log (W x y / channelOutputPMF P W y) := by rfl

/-- When `q = W`, `mismatchedInfoDensity` equals `matchedInfoDensity`. -/
@[simp] theorem mismatchedInfoDensity_matchedMetric (P : PMF α) (W : DiscreteChannel α β)
    (x : α) (y : β) :
    mismatchedInfoDensity P (matchedMetric W) x y = matchedInfoDensity P W x y := by
  rw [mismatchedInfoDensity_def, matchedInfoDensity_def, coe_matchedMetric_apply,
    mismatchedDenom_matchedMetric]

/-- On the support `P x ≠ 0`, `mismatchedInfoDensity P q x y` never takes the value `⊤`. -/
theorem mismatchedInfoDensity_ne_top_of_pos (P : PMF α) (q : StochasticMetric α β) {x : α}
    (y : β) (hpx : P x ≠ 0) : mismatchedInfoDensity P q x y ≠ ⊤ := by
  rw [mismatchedInfoDensity_def, ne_eq, ENNReal.log_eq_top_iff, ENNReal.div_eq_top]
  rintro (⟨hq0, hden⟩ | ⟨hqtop, _⟩)
  · have hle : P x * (q x y : ℝ≥0∞) ≤ mismatchedDenom P q y := by
      rw [mismatchedDenom_def]
      exact Summable.le_tsum (f := fun x' ↦ P x' * (q x' y : ℝ≥0∞))
        CompleteLattice.summable x fun _ _ ↦ zero_le
    rw [hden, nonpos_iff_eq_zero, mul_eq_zero] at hle
    rcases hle with hp0 | hq0'
    · exact absurd hp0 hpx
    · exact absurd hq0' hq0
  · exact ENNReal.coe_ne_top hqtop

/-- On the support `P x ≠ 0`, `matchedInfoDensity P W x y` never takes the value `⊤`. -/
theorem matchedInfoDensity_ne_top_of_pos (P : PMF α) (W : DiscreteChannel α β) {x : α}
    (y : β) (hpx : P x ≠ 0) : matchedInfoDensity P W x y ≠ ⊤ := by
  simpa [mismatchedInfoDensity_matchedMetric] using
    mismatchedInfoDensity_ne_top_of_pos P (matchedMetric W) y hpx

/-- On the joint support `P x * W x y ≠ 0`, `matchedInfoDensity P W x y` is neither `⊥` nor `⊤`. -/
theorem matchedInfoDensity_finite_of_joint_pos (P : PMF α) (W : DiscreteChannel α β) {x : α}
    {y : β} (hp : P x ≠ 0) (hw : W x y ≠ 0) :
    matchedInfoDensity P W x y ≠ ⊥ ∧ matchedInfoDensity P W x y ≠ ⊤ := by
  refine ⟨?_, matchedInfoDensity_ne_top_of_pos P W y hp⟩
  rw [matchedInfoDensity_def, ne_eq, ENNReal.log_eq_bot_iff, ENNReal.div_eq_zero_iff]
  rintro (hw0 | htop)
  · exact hw hw0
  · exact PMF.apply_ne_top (channelOutputPMF P W) y htop

/-- Normalized `n`-letter mismatched information density `(1/n) i_{q^n}(x^n, y^n)` in `EReal`. -/
@[nolint defsWithUnderscore]
def normMismatchDensity (q : MetricSeq X Y) (P : InputDistSeq X) (n : ℕ)
    (z : (Fin n → X) × (Fin n → Y)) : EReal :=
  ((n : ℝ)⁻¹ : EReal) * mismatchedInfoDensity (P n) (q n) z.1 z.2

/-- Definitional unfolding of `normMismatchDensity`. -/
theorem normMismatchDensity_def (q : MetricSeq X Y) (P : InputDistSeq X) (n : ℕ)
    (z : (Fin n → X) × (Fin n → Y)) :
    normMismatchDensity q P n z =
      ((n : ℝ)⁻¹ : EReal) * mismatchedInfoDensity (P n) (q n) z.1 z.2 := by rfl

/-- Real-valued normalized mismatched information density `(1/n) (i_{q^n}(x^n, y^n)).toReal`. -/
@[nolint defsWithUnderscore]
def normMismatchDensityReal (q : MetricSeq X Y) (P : InputDistSeq X) (n : ℕ)
    (z : (Fin n → X) × (Fin n → Y)) : ℝ :=
  (n : ℝ)⁻¹ * (mismatchedInfoDensity (P n) (q n) z.1 z.2).toReal

/-- Definitional unfolding of `normMismatchDensityReal`. -/
theorem normMismatchDensityReal_def (q : MetricSeq X Y) (P : InputDistSeq X) (n : ℕ)
    (z : (Fin n → X) × (Fin n → Y)) :
    normMismatchDensityReal q P n z =
      (n : ℝ)⁻¹ * (mismatchedInfoDensity (P n) (q n) z.1 z.2).toReal := by rfl

/-- Normalized `n`-letter matched information density `(1/n) i(x^n, y^n)` in `EReal`. -/
@[nolint defsWithUnderscore]
def normMatchedDensity (W : ChannelSeq X Y) (P : InputDistSeq X) (n : ℕ)
    (z : (Fin n → X) × (Fin n → Y)) : EReal :=
  ((n : ℝ)⁻¹ : EReal) * matchedInfoDensity (P n) (W n) z.1 z.2

/-- Definitional unfolding of `normMatchedDensity`. -/
theorem normMatchedDensity_def (W : ChannelSeq X Y) (P : InputDistSeq X) (n : ℕ)
    (z : (Fin n → X) × (Fin n → Y)) :
    normMatchedDensity W P n z =
      ((n : ℝ)⁻¹ : EReal) * matchedInfoDensity (P n) (W n) z.1 z.2 := by rfl

/-- Compatibility of `normMismatchDensity` at `matchedMetric` with `normMatchedDensity`. -/
@[simp] theorem normMismatchDensity_matched (W : ChannelSeq X Y) (P : InputDistSeq X) (n : ℕ)
    (z : (Fin n → X) × (Fin n → Y)) :
    normMismatchDensity (fun k ↦ matchedMetric (W k)) P n z = normMatchedDensity W P n z := by
  simp [normMismatchDensity_def, normMatchedDensity_def]

end InformationDensities

end Papers.arxiv_2604_17964
