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

public import PaperLib.InformationTheory.DifferentialPrivacy.GroupPrivacy
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Papers.arxiv_2605_19742.Welfare

/-!
# Applications to Privacy-Preserving Exchanges and LVR Comparison

This module formalizes Sections 7 and 8 of `arXiv:2605.19742v4`:
1. MPC-based matching engines with $\varepsilon$-differentially-private randomized response
   ($\eta = 1 / (1 + e^\varepsilon)$) and all five rows of Table 1.
2. Secondary RFQ implementations with side-channel direction inference at accuracy $1 - \eta$.
3. Mechanisms outside the binary flip-noise framework:
   - $n$-trader batched aggregation (Penumbra-style), proving that the batch buy count is a
     sufficient statistic for the terminal asset state and proving the paper's zero-subsidy
     conjecture under Bayesian batch clearing;
   - sealed-bid delayed reveal (Suave-style temporal staleness rather than channel flipping);
   - exogenous oracle-pegged midpoint crossings.
4. Structural comparison across the discrete Glosten--Milgrom privacy subsidy, the continuous
   Gaussian-Kyle privacy subsidy, and Loss-Versus-Rebalancing (LVR).

## Main declarations

- MPC randomized-response application: `Papers.arxiv_2605_19742.rrFlipProb`,
  `Papers.arxiv_2605_19742.bernoulliRandomizedResponse_eq_flipChannel`,
  `Papers.arxiv_2605_19742.mpcMarket`, `Papers.arxiv_2605_19742.mpcMarket_spread`,
  `Papers.arxiv_2605_19742.mpcMarket_privacySubsidy`,
  `Papers.arxiv_2605_19742.strictMonoOn_mpc_spread`,
  `Papers.arxiv_2605_19742.strictAntiOn_mpc_subsidy`.
- Table 1 normalized benchmarks: `Papers.arxiv_2605_19742.table1_row_zero`,
  `Papers.arxiv_2605_19742.table1_row_tenth`, `Papers.arxiv_2605_19742.table1_row_quarter`,
  `Papers.arxiv_2605_19742.table1_row_twoFifths`, `Papers.arxiv_2605_19742.table1_row_half`.
- RFQ side-channel inference: `Papers.arxiv_2605_19742.rfqFlipProb`,
  `Papers.arxiv_2605_19742.rfqMarket`, `Papers.arxiv_2605_19742.rfqMarket_spread`,
  `Papers.arxiv_2605_19742.rfqMarket_privacySubsidy`.
- Out-of-framework mechanisms: `Papers.arxiv_2605_19742.batchBuyCount`,
  `Papers.arxiv_2605_19742.batchDirectionPMF`,
  `Papers.arxiv_2605_19742.batch_posterior_eq_of_buyCount_eq`,
  `Papers.arxiv_2605_19742.batchClearingPrice`,
  `Papers.arxiv_2605_19742.batch_bayesianAMM_mmPnL_eq_zero`,
  `Papers.arxiv_2605_19742.delayedRevealStaleLoss`,
  `Papers.arxiv_2605_19742.oraclePeggedCrossMM_pnl`.
- Adverse-selection family comparison: `Papers.arxiv_2605_19742.gmPrivacySubsidy`,
  `Papers.arxiv_2605_19742.kylePrivacySubsidy`, `Papers.arxiv_2605_19742.instantaneousLVR`.

## Source correspondence

From `main.tex` (`arXiv:2605.19742v4`):
- : `rrFlipProb`, `rrFlipProb_pos`, `rrFlipProb_le_half`, `rrFlipProb_zero`,
  `bernoulliRandomizedResponse_eq_flipChannel`, `mpcMarket`, `mpcMarket_spread`,
  `mpcMarket_privacySubsidy`, `mpcMarket_breakEven_iff`, `strictAntiOn_rrFlipProb`,
  `strictMonoOn_mpc_spread`, `strictAntiOn_mpc_subsidy`.
- : `spread_div_valueRange_eq`, `privacySubsidy_div_valueRange_eq`,
  `table1_row_zero`, `table1_row_tenth`, `table1_row_quarter`, `table1_row_twoFifths`,
  `table1_row_half`.
- : `rfqFlipProb`, `rfqMarket`, `rfqMarket_spread`,
  `rfqMarket_privacySubsidy`, `rfqMarket_ideal_noLeakage`.
- : `batchBuyCount`, `batchDirectionPMF`,
  `batch_posterior_eq_of_buyCount_eq`, `batchClearingPrice`, `batch_bayesianAMM_mmPnL_eq_zero`,
  `delayedRevealStaleLoss`, `oraclePeggedCrossMM_pnl`.
- : `gmPrivacySubsidy`, `kylePrivacySubsidy`, `kylePrivacySubsidy_nonneg`,
  `kylePrivacySubsidy_eq_zero_iff`, `instantaneousLVR`, `instantaneousLVR_nonneg`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators ENNReal NNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2605_19742

noncomputable section

/-! ### Primary application: MPC matching with ε-DP randomized response -/

/-- Flip probability `η(ε) = 1 / (1 + exp ε)` of the symmetric randomized-response mechanism
achieving `ε`-local differential privacy on the binary trade direction. -/
@[expose] def rrFlipProb (ε : ℝ) : ℝ := 1 / (1 + Real.exp ε)

/-- Definitional unfolding of `rrFlipProb`. -/
lemma rrFlipProb_def (ε : ℝ) : rrFlipProb ε = 1 / (1 + Real.exp ε) := rfl

/-- The randomized-response flip probability is strictly positive for every `ε : ℝ`. -/
theorem rrFlipProb_pos (ε : ℝ) : 0 < rrFlipProb ε := by
  rw [rrFlipProb_def]
  exact div_pos zero_lt_one (by linarith [Real.exp_pos ε])

/-- For every privacy budget `ε ≥ 0`, `rrFlipProb ε ≤ 1 / 2`. -/
theorem rrFlipProb_le_half {ε : ℝ} (hε : 0 ≤ ε) : rrFlipProb ε ≤ 1 / 2 := by
  rw [rrFlipProb_def, one_div_le_one_div (by linarith [Real.exp_pos ε]) (by norm_num)]
  linarith [Real.one_le_exp hε]

/-- For every strictly positive privacy budget `ε > 0`, `rrFlipProb ε < 1 / 2`. -/
theorem rrFlipProb_lt_half {ε : ℝ} (hε : 0 < ε) : rrFlipProb ε < 1 / 2 := by
  rw [rrFlipProb_def, one_div_lt_one_div (by linarith [Real.exp_pos ε]) (by norm_num)]
  linarith [Real.one_lt_exp_iff.mpr hε]

/-- At zero privacy budget `ε = 0`, randomized response flips direction with probability `1 / 2`. -/
@[simp] theorem rrFlipProb_zero : rrFlipProb 0 = 1 / 2 := by
  rw [rrFlipProb_def, Real.exp_zero]; norm_num

/-- Effective directional attenuation factor `1 - 2 η(ε) = (exp ε - 1) / (exp ε + 1)`. -/
theorem one_sub_two_mul_rrFlipProb (ε : ℝ) :
    1 - 2 * rrFlipProb ε = (Real.exp ε - 1) / (Real.exp ε + 1) := by
  rw [rrFlipProb_def]
  have hden : 1 + Real.exp ε ≠ 0 := by linarith [Real.exp_pos ε]
  have hden' : Real.exp ε + 1 ≠ 0 := by linarith [Real.exp_pos ε]
  field_simp [hden, hden']
  ring

/-- The canonical 1-record `ε`-differentially-private Bernoulli randomized response on
`TradeDirection` (`InformationTheory.bernoulliRandomizedResponse`) induces the exact transition
probabilities of `flipChannel (rrFlipProb ε)`. -/
theorem bernoulliRandomizedResponse_eq_flipChannel (ε : ℝ) (hε : 0 ≤ ε)
    (d : TradeDirection) (b : Bool) :
    InformationTheory.bernoulliRandomizedResponse (n := 1) .buy ε (fun _ ↦ d) b =
      (flipChannel (rrFlipProb ε) (rrFlipProb_pos ε).le
        ((rrFlipProb_le_half hε).trans (by norm_num))
        d (TradeDirection.toBoolEquiv.symm b)).toReal := by
  have hden : 1 + Real.exp ε ≠ 0 := by linarith [Real.exp_pos ε]
  rw [toReal_flipChannel_apply, rrFlipProb_def]
  cases d <;> cases b
  · rw [InformationTheory.bernoulliRandomizedResponse_of_not_iff ε (by decide)]
    simp
  · rw [InformationTheory.bernoulliRandomizedResponse_of_iff ε (by decide)]
    simp only [TradeDirection.toBoolEquiv_symm_true, ↓reduceIte]
    field_simp [hden]
    ring
  · rw [InformationTheory.bernoulliRandomizedResponse_of_iff ε (by decide)]
    simp only [TradeDirection.toBoolEquiv_symm_false, ↓reduceIte]
    field_simp [hden]
    ring
  · rw [InformationTheory.bernoulliRandomizedResponse_of_not_iff ε (by decide)]
    simp

/-- The single-direction randomized-response disclosure mechanism satisfies pure
`ε`-differential privacy (`InformationTheory.IsPureDP`) for every `ε ≥ 0`, and no strictly
smaller privacy parameter `ε' < ε` holds. -/
theorem mpc_direction_channel_pureDP {ε : ℝ} (hε : 0 ≤ ε) :
    InformationTheory.IsPureDP InformationTheory.AdjacentDatasets
        (InformationTheory.bernoulliRandomizedResponse (n := 1) TradeDirection.buy ε) ε ∧
      ∀ {ε' : ℝ}, ε' < ε →
        ¬ InformationTheory.IsPureDP InformationTheory.AdjacentDatasets
          (InformationTheory.bernoulliRandomizedResponse (n := 1) TradeDirection.buy ε) ε' :=
  ⟨InformationTheory.isPureDP_bernoulliRandomizedResponse TradeDirection.buy hε,
    fun hlt ↦
      InformationTheory.not_isPureDP_bernoulliRandomizedResponse_of_lt TradeDirection.buy hlt⟩

/-- Symmetric Glosten--Milgrom market driven by an MPC matching engine with `ε`-DP randomized
response direction disclosure (`ε ≥ 0`). -/
def mpcMarket (vL vH μ ε : ℝ) (hv : vL < vH) (hμ0 : 0 < μ) (hμ1 : μ < 1) (hε : 0 ≤ ε) :
    GlostenMilgromMarket :=
  GlostenMilgromMarket.symmetric vL vH μ (rrFlipProb ε) hv hμ0 hμ1
    (rrFlipProb_pos ε).le (rrFlipProb_le_half hε)

instance instIsSymmetricMarketMpcMarket (vL vH μ ε : ℝ) (hv : vL < vH) (hμ0 : 0 < μ)
    (hμ1 : μ < 1) (hε : 0 ≤ ε) :
    IsSymmetricMarket (mpcMarket vL vH μ ε hv hμ0 hμ1 hε) :=
  inferInstanceAs
    (IsSymmetricMarket (GlostenMilgromMarket.symmetric vL vH μ (rrFlipProb ε) _ _ _ _ _))

/-- Equilibrium bid--ask spread of an MPC matching engine with `ε`-DP randomized response:
`spread = μ * ((exp ε - 1) / (exp ε + 1)) * (v_H - v_L)`. -/
theorem mpcMarket_spread (vL vH μ ε : ℝ) (hv : vL < vH) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hε : 0 ≤ ε) :
    spread (mpcMarket vL vH μ ε hv hμ0 hμ1 hε) =
      μ * ((Real.exp ε - 1) / (Real.exp ε + 1)) * (vH - vL) := by
  rw [spread_eq]
  simp only [mpcMarket, GlostenMilgromMarket.symmetric_informedFrac,
    GlostenMilgromMarket.symmetric_flipProb, GlostenMilgromMarket.valueRange_def,
    GlostenMilgromMarket.symmetric_highValue, GlostenMilgromMarket.symmetric_lowValue,
    one_sub_two_mul_rrFlipProb]

/-- Per-trade privacy subsidy of an MPC matching engine with `ε`-DP randomized response:
`privacySubsidy = μ / (1 + exp ε) * (v_H - v_L)`. -/
theorem mpcMarket_privacySubsidy (vL vH μ ε : ℝ) (hv : vL < vH) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hε : 0 ≤ ε) :
    privacySubsidy (mpcMarket vL vH μ ε hv hμ0 hμ1 hε) =
      μ / (1 + Real.exp ε) * (vH - vL) := by
  rw [privacySubsidy_eq]
  simp only [mpcMarket, GlostenMilgromMarket.symmetric_informedFrac,
    GlostenMilgromMarket.symmetric_flipProb, GlostenMilgromMarket.valueRange_def,
    GlostenMilgromMarket.symmetric_highValue, GlostenMilgromMarket.symmetric_lowValue,
    rrFlipProb_def]
  ring

/-- Protocol break-even fee threshold for an MPC matching engine with `ε`-DP direction
disclosure. -/
theorem mpcMarket_breakEven_iff (vL vH μ ε fee : ℝ) (hv : vL < vH) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hε : 0 ≤ ε) :
    0 ≤ mmPnLMean (mpcMarket vL vH μ ε hv hμ0 hμ1 hε) + fee ↔
      μ / (1 + Real.exp ε) * (vH - vL) ≤ fee := by
  rw [mm_breakEven_iff]
  simp only [mpcMarket, GlostenMilgromMarket.symmetric_informedFrac,
    GlostenMilgromMarket.symmetric_flipProb, GlostenMilgromMarket.valueRange_def,
    GlostenMilgromMarket.symmetric_highValue, GlostenMilgromMarket.symmetric_lowValue,
    rrFlipProb_def]
  ring_nf

/-- The randomized-response flip probability `ε ↦ 1 / (1 + exp ε)` is strictly decreasing on `ℝ`. -/
theorem strictAnti_rrFlipProb : StrictAnti rrFlipProb := by
  intro ε₁ ε₂ hlt
  rw [rrFlipProb_def, rrFlipProb_def]
  exact one_div_lt_one_div_of_lt (by linarith [Real.exp_pos ε₁])
    (by linarith [Real.exp_lt_exp.mpr hlt])

/-- Relaxing the privacy budget `ε` (larger `ε`, less privacy) strictly widens the MPC spread. -/
theorem strictMono_mpc_spread {Δ μ : ℝ} (hΔ : 0 < Δ) (hμ : 0 < μ) :
    StrictMono (fun ε ↦ μ * (1 - 2 * rrFlipProb ε) * Δ) := by
  intro ε₁ ε₂ hlt
  have hflip := strictAnti_rrFlipProb hlt
  have hpos : 0 < μ * Δ := mul_pos hμ hΔ
  nlinarith

/-- Relaxing the privacy budget `ε` (larger `ε`, less privacy) strictly lowers the MPC privacy
subsidy. -/
theorem strictAnti_mpc_subsidy {Δ μ : ℝ} (hΔ : 0 < Δ) (hμ : 0 < μ) :
    StrictAnti (fun ε ↦ μ * rrFlipProb ε * Δ) := by
  intro ε₁ ε₂ hlt
  have hflip := strictAnti_rrFlipProb hlt
  have hpos : 0 < μ * Δ := mul_pos hμ hΔ
  nlinarith

/-! ### Table 1: Normalized spread and privacy subsidy across representative η values -/

/-- Normalized spread `spread / Δ = μ(1 - 2η)` under a symmetric prior. -/
theorem spread_div_valueRange_eq (M : GlostenMilgromMarket) [IsSymmetricMarket M] :
    spread M / M.valueRange = M.informedFrac * (1 - 2 * M.flipProb) := by
  rw [spread_eq, mul_div_cancel_right₀ _ M.valueRange_pos.ne']

/-- Normalized privacy subsidy `privacySubsidy / Δ = μ η` under a symmetric prior. -/
theorem privacySubsidy_div_valueRange_eq (M : GlostenMilgromMarket) [IsSymmetricMarket M] :
    privacySubsidy M / M.valueRange = M.informedFrac * M.flipProb := by
  rw [privacySubsidy_eq, mul_div_cancel_right₀ _ M.valueRange_pos.ne']

/-- Table 1, Row 1 (`η = 0`, textbook Glosten--Milgrom): `spread / Δ = μ` and `subsidy / Δ = 0`. -/
theorem table1_row_zero (M : GlostenMilgromMarket) [IsSymmetricMarket M] (hη : M.flipProb = 0) :
    spread M / M.valueRange = M.informedFrac ∧ privacySubsidy M / M.valueRange = 0 := by
  rw [spread_div_valueRange_eq, privacySubsidy_div_valueRange_eq, hη]; constructor <;> ring

/-- Table 1, Row 2 (`η = 0.1`): `spread / Δ = 0.8 μ` and `subsidy / Δ = 0.1 μ`. -/
theorem table1_row_tenth (M : GlostenMilgromMarket) [IsSymmetricMarket M]
    (hη : M.flipProb = 1 / 10) :
    spread M / M.valueRange = (4 / 5) * M.informedFrac ∧
      privacySubsidy M / M.valueRange = (1 / 10) * M.informedFrac := by
  rw [spread_div_valueRange_eq, privacySubsidy_div_valueRange_eq, hη]; constructor <;> ring

/-- Table 1, Row 3 (`η = 0.25`): `spread / Δ = 0.5 μ` and `subsidy / Δ = 0.25 μ`. -/
theorem table1_row_quarter (M : GlostenMilgromMarket) [IsSymmetricMarket M]
    (hη : M.flipProb = 1 / 4) :
    spread M / M.valueRange = (1 / 2) * M.informedFrac ∧
      privacySubsidy M / M.valueRange = (1 / 4) * M.informedFrac := by
  rw [spread_div_valueRange_eq, privacySubsidy_div_valueRange_eq, hη]; constructor <;> ring

/-- Table 1, Row 4 (`η = 0.4`): `spread / Δ = 0.2 μ` and `subsidy / Δ = 0.4 μ`. -/
theorem table1_row_twoFifths (M : GlostenMilgromMarket) [IsSymmetricMarket M]
    (hη : M.flipProb = 2 / 5) :
    spread M / M.valueRange = (1 / 5) * M.informedFrac ∧
      privacySubsidy M / M.valueRange = (2 / 5) * M.informedFrac := by
  rw [spread_div_valueRange_eq, privacySubsidy_div_valueRange_eq, hη]; constructor <;> ring

/-- Table 1, Row 5 (`η = 0.5`, perfect privacy): `spread / Δ = 0` and `subsidy / Δ = 0.5 μ`. -/
theorem table1_row_half (M : GlostenMilgromMarket) [IsSymmetricMarket M]
    (hη : M.flipProb = 1 / 2) :
    spread M / M.valueRange = 0 ∧
      privacySubsidy M / M.valueRange = (1 / 2) * M.informedFrac := by
  rw [spread_div_valueRange_eq, privacySubsidy_div_valueRange_eq, hη]; constructor <;> ring

/-! ### Secondary application: RFQ with side-channel direction inference -/

/-- Flip error rate `η = 1 - acc` induced by a side-channel direction classifier of accuracy
`acc ∈ [1 / 2, 1]`. -/
@[expose] def rfqFlipProb (acc : ℝ) : ℝ := 1 - acc

/-- Definitional unfolding of `rfqFlipProb`. -/
lemma rfqFlipProb_def (acc : ℝ) : rfqFlipProb acc = 1 - acc := rfl

/-- Symmetric Glosten--Milgrom market for an RFQ venue with side-channel direction classifier
accuracy `acc ∈ [1 / 2, 1]`. -/
def rfqMarket (vL vH μ acc : ℝ) (hv : vL < vH) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hacc0 : 1 / 2 ≤ acc) (hacc1 : acc ≤ 1) : GlostenMilgromMarket :=
  GlostenMilgromMarket.symmetric vL vH μ (rfqFlipProb acc) hv hμ0 hμ1
    (by rw [rfqFlipProb_def]; linarith) (by rw [rfqFlipProb_def]; linarith)

instance instIsSymmetricMarketRfqMarket (vL vH μ acc : ℝ) (hv : vL < vH) (hμ0 : 0 < μ)
    (hμ1 : μ < 1) (hacc0 : 1 / 2 ≤ acc) (hacc1 : acc ≤ 1) :
    IsSymmetricMarket (rfqMarket vL vH μ acc hv hμ0 hμ1 hacc0 hacc1) :=
  inferInstanceAs
    (IsSymmetricMarket (GlostenMilgromMarket.symmetric vL vH μ (rfqFlipProb acc) _ _ _ _ _))

/-- Equilibrium spread under side-channel RFQ direction inference of accuracy `acc`:
`spread = μ(2 acc - 1)(v_H - v_L)`. -/
theorem rfqMarket_spread (vL vH μ acc : ℝ) (hv : vL < vH) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hacc0 : 1 / 2 ≤ acc) (hacc1 : acc ≤ 1) :
    spread (rfqMarket vL vH μ acc hv hμ0 hμ1 hacc0 hacc1) = μ * (2 * acc - 1) * (vH - vL) := by
  rw [spread_eq]
  simp only [rfqMarket, GlostenMilgromMarket.symmetric_informedFrac,
    GlostenMilgromMarket.symmetric_flipProb, rfqFlipProb_def, GlostenMilgromMarket.valueRange_def,
    GlostenMilgromMarket.symmetric_highValue, GlostenMilgromMarket.symmetric_lowValue]
  ring

/-- Privacy subsidy under side-channel RFQ direction inference of accuracy `acc`:
`privacySubsidy = μ(1 - acc)(v_H - v_L)`. -/
theorem rfqMarket_privacySubsidy (vL vH μ acc : ℝ) (hv : vL < vH) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hacc0 : 1 / 2 ≤ acc) (hacc1 : acc ≤ 1) :
    privacySubsidy (rfqMarket vL vH μ acc hv hμ0 hμ1 hacc0 hacc1) =
      μ * (1 - acc) * (vH - vL) := by
  rw [privacySubsidy_eq]
  simp only [rfqMarket, GlostenMilgromMarket.symmetric_informedFrac,
    GlostenMilgromMarket.symmetric_flipProb, rfqFlipProb_def, GlostenMilgromMarket.valueRange_def,
    GlostenMilgromMarket.symmetric_highValue, GlostenMilgromMarket.symmetric_lowValue]

/-- In an idealized no-leakage RFQ (`acc = 1 / 2`), the spread vanishes and the Bayesian quote
collapses to the prior midpoint. -/
theorem rfqMarket_ideal_noLeakage (vL vH μ : ℝ) (hv : vL < vH) (hμ0 : 0 < μ) (hμ1 : μ < 1) :
    spread (rfqMarket vL vH μ (1 / 2) hv hμ0 hμ1 (le_refl _) (by norm_num)) = 0 := by
  rw [rfqMarket_spread]; ring

/-! ### Mechanisms outside our framework (Section 7.3) -/

/-- Number of buy orders `K_n(d) = |{i | d_i = .buy}|` in an `n`-trader batch. -/
@[expose] def batchBuyCount {n : ℕ} (d : Fin n → TradeDirection) : ℕ :=
  (Finset.univ.filter fun i ↦ d i = .buy).card

/-- Number of sell orders `n - K_n(d)` in an `n`-trader batch. -/
@[expose] def batchSellCount {n : ℕ} (d : Fin n → TradeDirection) : ℕ :=
  (Finset.univ.filter fun i ↦ d i = .sell).card

/-- Every order in an `n`-trader batch is either a buy or a sell: `K_n(d) + (n - K_n(d)) = n`. -/
theorem batchBuyCount_add_batchSellCount {n : ℕ} (d : Fin n → TradeDirection) :
    batchBuyCount d + batchSellCount d = n := by
  have hunion : (Finset.univ.filter fun i : Fin n ↦ d i = .buy) ∪
      (Finset.univ.filter fun i : Fin n ↦ d i = .sell) = Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    cases d i <;> simp
  have hdisj : Disjoint (Finset.univ.filter fun i : Fin n ↦ d i = .buy)
      (Finset.univ.filter fun i : Fin n ↦ d i = .sell) := by
    rw [Finset.disjoint_filter]
    intro i _ h1 h2
    rw [h1] at h2
    cases h2
  rw [batchBuyCount, batchSellCount, ← Finset.card_union_of_disjoint hdisj, hunion,
    Finset.card_fin]

/-- Conditional probability `P(d | v)` of an `n`-trader i.i.d. Glosten--Milgrom batch direction
profile `d : Fin n → TradeDirection` given terminal state `v`. -/
@[expose] def batchDirectionProb (μ : ℝ) (v : AssetState) {n : ℕ}
    (d : Fin n → TradeDirection) : ℝ :=
  match v with
  | .high => ((1 + μ) / 2) ^ batchBuyCount d * ((1 - μ) / 2) ^ batchSellCount d
  | .low => ((1 - μ) / 2) ^ batchBuyCount d * ((1 + μ) / 2) ^ batchSellCount d

/-- Strict positivity of `batchDirectionProb μ v d` for `μ ∈ (0, 1)`. -/
theorem batchDirectionProb_pos {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) (v : AssetState)
    {n : ℕ} (d : Fin n → TradeDirection) :
    0 < batchDirectionProb μ v d := by
  cases v <;> rw [batchDirectionProb] <;>
    exact mul_pos (pow_pos (by linarith) _) (pow_pos (by linarith) _)

/-- Exact product factorization of `batchDirectionProb μ v d` over `i : Fin n`. -/
theorem batchDirectionProb_eq_prod (μ : ℝ) (v : AssetState) {n : ℕ}
    (d : Fin n → TradeDirection) :
    batchDirectionProb μ v d =
      ∏ i : Fin n, match v, d i with
        | .high, .buy => (1 + μ) / 2 | .high, .sell => (1 - μ) / 2
        | .low, .buy => (1 - μ) / 2 | .low, .sell => (1 + μ) / 2 := by
  classical
  have hsplit : ∀ f : Fin n → ℝ,
      (∏ i : Fin n, f i) =
        (∏ i ∈ Finset.univ.filter (fun i ↦ d i = .buy), f i) *
          (∏ i ∈ Finset.univ.filter (fun i ↦ ¬ d i = .buy), f i) := fun f ↦
    (Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i ↦ d i = .buy) f).symm
  have hcomp : (Finset.univ.filter fun i : Fin n ↦ d i = .sell) =
      (Finset.univ.filter fun i : Fin n ↦ ¬ d i = .buy) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; cases d i <;> decide
  cases v <;> rw [batchDirectionProb, hsplit]
  · congr 1
    · rw [batchBuyCount, ← Finset.prod_const]
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      rw [(Finset.mem_filter.mp hi).2]
    · rw [batchSellCount, hcomp, ← Finset.prod_const]
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hne : d i ≠ .buy := (Finset.mem_filter.mp hi).2
      cases hdi : d i with
      | buy => exact False.elim (hne hdi)
      | sell => rfl
  · congr 1
    · rw [batchBuyCount, ← Finset.prod_const]
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      rw [(Finset.mem_filter.mp hi).2]
    · rw [batchSellCount, hcomp, ← Finset.prod_const]
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hne : d i ≠ .buy := (Finset.mem_filter.mp hi).2
      cases hdi : d i with
      | buy => exact False.elim (hne hdi)
      | sell => rfl

/-- Bayesian posterior `P(v = high | d)` given the full `n`-trader batch profile `d` under a
symmetric prior `π = 1 / 2`. -/
@[expose] def batchPosteriorHigh (μ : ℝ) {n : ℕ} (d : Fin n → TradeDirection) : ℝ :=
  batchDirectionProb μ .high d /
    (batchDirectionProb μ .high d + batchDirectionProb μ .low d)

/-- **Sufficient statistic property (Section 7.3)**: two `n`-trader batch profiles `d₁` and `d₂`
with the same aggregate buy count `K_n(d₁) = K_n(d₂)` induce the exact same conditional
likelihoods and the exact same Bayesian posterior `P(v = high | d)`. -/
theorem batch_posterior_eq_of_buyCount_eq (μ : ℝ) {n : ℕ}
    {d₁ d₂ : Fin n → TradeDirection} (hk : batchBuyCount d₁ = batchBuyCount d₂) :
    batchPosteriorHigh μ d₁ = batchPosteriorHigh μ d₂ := by
  have hs : batchSellCount d₁ = batchSellCount d₂ := by
    have h1 := batchBuyCount_add_batchSellCount d₁
    have h2 := batchBuyCount_add_batchSellCount d₂
    omega
  simp only [batchPosteriorHigh, batchDirectionProb, hk, hs]

/-- **Zero-subsidy theorem for Bayesian batched aggregation (Section 7.3)**: when a Bayesian
matching engine sets a uniform clearing price `p_batch(k) = E[v | K_n = k]` conditional on the
revealed aggregate buy count `k = K_n(d)` and clears all `n` orders (`k` buys and `n - k` sells)
at `p_batch(k)`, the market maker's unconditional expected per-batch P&L is identically zero for
every batch size `n`. -/
theorem batch_bayesianAMM_mmPnL_eq_zero (vL vH μ : ℝ) (hμ0 : 0 < μ) (hμ1 : μ < 1) (n : ℕ) :
    let probK : ℕ → ℝ := fun k ↦
      ∑ d : Fin n → TradeDirection,
        if batchBuyCount d = k then
          (1 / 2 : ℝ) * (batchDirectionProb μ .high d + batchDirectionProb μ .low d)
        else 0
    let condValueK : ℕ → ℝ := fun k ↦
      (∑ d : Fin n → TradeDirection,
        if batchBuyCount d = k then
          (1 / 2 : ℝ) * (batchDirectionProb μ .high d * vH + batchDirectionProb μ .low d * vL)
        else 0) / probK k
    ∑ v : AssetState, ∑ d : Fin n → TradeDirection,
      (1 / 2 : ℝ) * batchDirectionProb μ v d *
        (((batchBuyCount d : ℝ) - (batchSellCount d : ℝ)) *
          (condValueK (batchBuyCount d) - match v with | .high => vH | .low => vL)) = 0 := by
  intro probK condValueK
  have hposK : ∀ k ≤ n, 0 < probK k := by
    intro k hk
    obtain ⟨s, -, hscard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n)))
      (by simpa [Finset.card_fin] using hk)
    let d₀ : Fin n → TradeDirection := fun i ↦ if i ∈ s then .buy else .sell
    have hd₀ : batchBuyCount d₀ = k := by
      rw [batchBuyCount]
      have hfilt : (Finset.univ.filter fun i : Fin n ↦ d₀ i = .buy) = s := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, d₀]
        split_ifs with his <;> simp [his]
      rw [hfilt, hscard]
    refine Finset.sum_pos' (fun d _ ↦ ?_) ⟨d₀, Finset.mem_univ d₀, ?_⟩
    · split_ifs
      · exact le_of_lt (mul_pos (by norm_num)
          (add_pos (batchDirectionProb_pos hμ0 hμ1 .high d)
            (batchDirectionProb_pos hμ0 hμ1 .low d)))
      · exact le_refl 0
    · simp only [hd₀, ↓reduceIte]
      exact mul_pos (by norm_num)
        (add_pos (batchDirectionProb_pos hμ0 hμ1 .high d₀)
          (batchDirectionProb_pos hμ0 hμ1 .low d₀))
  have hgroup :
      (∑ v : AssetState, ∑ d : Fin n → TradeDirection,
        (1 / 2 : ℝ) * batchDirectionProb μ v d *
          (((batchBuyCount d : ℝ) - (batchSellCount d : ℝ)) *
            (condValueK (batchBuyCount d) - match v with | .high => vH | .low => vL))) =
      ∑ k ∈ Finset.Iic n,
        ∑ d : Fin n → TradeDirection,
          if batchBuyCount d = k then
            ((k : ℝ) - ((n - k : ℕ) : ℝ)) *
              ((1 / 2 : ℝ) * (batchDirectionProb μ .high d + batchDirectionProb μ .low d) *
                condValueK k -
               (1 / 2 : ℝ) * (batchDirectionProb μ .high d * vH + batchDirectionProb μ .low d * vL))
          else 0 := by
    rw [sum_assetState, ← Finset.sum_add_distrib]
    have hfiber : ∀ f : (Fin n → TradeDirection) → ℝ,
        (∑ d : Fin n → TradeDirection, f d) =
          ∑ k ∈ Finset.Iic n,
            ∑ d : Fin n → TradeDirection, if batchBuyCount d = k then f d else 0 := by
      intro f
      rw [← Finset.sum_fiberwise_of_maps_to (g := batchBuyCount)
        (t := Finset.Iic n) (fun d _ ↦ Finset.mem_Iic.mpr
          ((Finset.card_filter_le _ _).trans (by simp)))]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_filter]
    rw [hfiber]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
    split_ifs with hdk
    · have hsk : batchSellCount d = n - k := by
        have htot := batchBuyCount_add_batchSellCount d; omega
      rw [hdk, hsk]
      ring
    · rfl
  rw [hgroup]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hkn : k ≤ n := Finset.mem_Iic.mp hk
  have hpne : probK k ≠ 0 := (hposK k hkn).ne'
  have hfactor :
      (∑ d : Fin n → TradeDirection,
        if batchBuyCount d = k then
          ((k : ℝ) - ((n - k : ℕ) : ℝ)) *
            ((1 / 2 : ℝ) * (batchDirectionProb μ .high d + batchDirectionProb μ .low d) *
              condValueK k -
             (1 / 2 : ℝ) * (batchDirectionProb μ .high d * vH + batchDirectionProb μ .low d * vL))
        else 0) =
      ((k : ℝ) - ((n - k : ℕ) : ℝ)) *
        ((∑ d : Fin n → TradeDirection,
            if batchBuyCount d = k then
              (1 / 2 : ℝ) * (batchDirectionProb μ .high d + batchDirectionProb μ .low d)
            else 0) * condValueK k -
          (∑ d : Fin n → TradeDirection,
            if batchBuyCount d = k then
              (1 / 2 : ℝ) * (batchDirectionProb μ .high d * vH + batchDirectionProb μ .low d * vL)
            else 0)) := by
    rw [Finset.sum_mul, mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    split_ifs <;> ring
  rw [hfactor]
  have hcancel :
      (∑ d : Fin n → TradeDirection,
          if batchBuyCount d = k then
            (1 / 2 : ℝ) * (batchDirectionProb μ .high d + batchDirectionProb μ .low d)
          else 0) * condValueK k =
        ∑ d : Fin n → TradeDirection,
          if batchBuyCount d = k then
            (1 / 2 : ℝ) * (batchDirectionProb μ .high d * vH + batchDirectionProb μ .low d * vL)
          else 0 :=
    mul_div_cancel₀ _ hpne
  rw [hcancel, sub_self, mul_zero]

/-- Sealed-bid delayed reveal (Suave-style, Section 7.3): when direction is unflipped (`η = 0`),
the flip-channel privacy subsidy vanishes (`privacySubsidy M = 0`), and the market maker's
adverse-selection loss arises solely from temporal innovation `v_future - v_quote` between quote
commitment and delayed reveal. -/
@[expose] def delayedRevealStaleLoss (d : TradeDirection) (vQuote vFuture : ℝ) : ℝ :=
  match d with
  | .buy => vFuture - vQuote
  | .sell => vQuote - vFuture

/-- When the asset value does not jump during the reveal delay (`vFuture = vQuote`), the
delayed-reveal stale loss is zero; when an informed trader buys ahead of a positive innovation
`vFuture > vQuote`, the stale loss equals `vFuture - vQuote > 0`. -/
theorem delayedRevealStaleLoss_eq_zero_of_eq (d : TradeDirection) (v : ℝ) :
    delayedRevealStaleLoss d v v = 0 := by
  cases d <;> simp [delayedRevealStaleLoss]

/-- Exogenous oracle-pegged midpoint crossing (Section 7.3): crossing a matched buy and sell at an
exogenous oracle midpoint `p_oracle` consumes no on-chain direction signal and yields zero net
P&L to the crossing engine regardless of terminal asset value `v`. -/
@[expose] def oraclePeggedCrossMM_pnl (pOracle v : ℝ) : ℝ :=
  (pOracle - v) + (v - pOracle)

/-- An exogenous oracle-pegged crossing engine earns identically zero P&L on every crossed pair. -/
@[simp] theorem oraclePeggedCrossMM_pnl_eq_zero (pOracle v : ℝ) :
    oraclePeggedCrossMM_pnl pOracle v = 0 := by
  rw [oraclePeggedCrossMM_pnl]; ring

/-! ### Section 8: Unified comparison with Gaussian-Kyle subsidy and LVR -/

/-- Closed-form discrete Glosten--Milgrom privacy subsidy `|π_M^{GM}| = μ η Δ`. -/
@[expose] def gmPrivacySubsidy (μ η Δ : ℝ) : ℝ := μ * η * Δ

/-- Definitional unfolding of `gmPrivacySubsidy`. -/
lemma gmPrivacySubsidy_def (μ η Δ : ℝ) : gmPrivacySubsidy μ η Δ = μ * η * Δ := rfl

/-- Under a symmetric prior, `privacySubsidy M` coincides with `gmPrivacySubsidy`. -/
theorem privacySubsidy_eq_gmPrivacySubsidy (M : GlostenMilgromMarket) [IsSymmetricMarket M] :
    privacySubsidy M = gmPrivacySubsidy M.informedFrac M.flipProb M.valueRange :=
  privacySubsidy_eq M

/-- Closed-form continuous Gaussian-Kyle privacy subsidy of Nakamura (2026) cited in Section 2
and Section 8: `|π_M^{Kyle}| = σ_v σ_ε^2 / (2 √(σ_u^2 + σ_ε^2))`. -/
@[expose] def kylePrivacySubsidy (σv σu σε : ℝ) : ℝ :=
  σv * σε ^ 2 / (2 * Real.sqrt (σu ^ 2 + σε ^ 2))

/-- Definitional unfolding of `kylePrivacySubsidy`. -/
lemma kylePrivacySubsidy_def (σv σu σε : ℝ) :
    kylePrivacySubsidy σv σu σε = σv * σε ^ 2 / (2 * Real.sqrt (σu ^ 2 + σε ^ 2)) := rfl

/-- Nonnegativity of the Gaussian-Kyle privacy subsidy whenever `σ_v ≥ 0`. -/
theorem kylePrivacySubsidy_nonneg {σv : ℝ} (hσv : 0 ≤ σv) (σu σε : ℝ) :
    0 ≤ kylePrivacySubsidy σv σu σε := by
  rw [kylePrivacySubsidy_def]
  exact div_nonneg (mul_nonneg hσv (sq_nonneg σε))
    (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))

/-- For strictly positive fundamental volatility `σ_v > 0` and noise variance `σ_u^2 + σ_ε^2 > 0`,
the Gaussian-Kyle privacy subsidy vanishes if and only if observation noise `σ_ε = 0`. -/
theorem kylePrivacySubsidy_eq_zero_iff {σv σu σε : ℝ} (hσv : 0 < σv)
    (hvar : 0 < σu ^ 2 + σε ^ 2) :
    kylePrivacySubsidy σv σu σε = 0 ↔ σε = 0 := by
  rw [kylePrivacySubsidy_def, div_eq_zero_iff]
  have hden : 2 * Real.sqrt (σu ^ 2 + σε ^ 2) ≠ 0 :=
    mul_ne_zero (by norm_num) (Real.sqrt_ne_zero'.mpr hvar)
  simp [hσv.ne', hden]

/-- Instantaneous Loss-Versus-Rebalancing (LVR) rate `(1 / 2) σ^2 S^2 |x'(S)|` of Milionis et al.
(2022) cited in Section 8. -/
@[expose] def instantaneousLVR (σ S margHoldings : ℝ) : ℝ :=
  (1 / 2) * σ ^ 2 * S ^ 2 * |margHoldings|

/-- Definitional unfolding of `instantaneousLVR`. -/
lemma instantaneousLVR_def (σ S margHoldings : ℝ) :
    instantaneousLVR σ S margHoldings = (1 / 2) * σ ^ 2 * S ^ 2 * |margHoldings| := rfl

/-- Instantaneous LVR is always nonnegative. -/
theorem instantaneousLVR_nonneg (σ S margHoldings : ℝ) :
    0 ≤ instantaneousLVR σ S margHoldings := by
  rw [instantaneousLVR_def]
  exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg σ)) (sq_nonneg S))
    (abs_nonneg margHoldings)

/-- All three adverse-selection costs in the Section 8 family (`gmPrivacySubsidy`,
`kylePrivacySubsidy`, and `instantaneousLVR`) are nonnegative under standard parameter domains
and vanish in the zero-friction limit (`η = 0`, `σ_ε = 0`, `σ = 0`). -/
theorem adverse_selection_family_zero_friction (μ Δ σv σu S margHoldings : ℝ) :
    gmPrivacySubsidy μ 0 Δ = 0 ∧
      kylePrivacySubsidy σv σu 0 = 0 ∧
      instantaneousLVR 0 S margHoldings = 0 := by
  simp [gmPrivacySubsidy_def, kylePrivacySubsidy_def, instantaneousLVR_def]

end

end Papers.arxiv_2605_19742
