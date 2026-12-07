# The Privacy Subsidy in Glosten-Milgrom (`arXiv:2605.19742v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Yuki Nakamura, *"The Privacy Subsidy in Glosten-Milgrom: Bid-Ask Spread and Welfare under Flip-Noise Direction Observation"* (`arXiv:2605.19742v4`).

## Source & Attribution

- **Title**: *The Privacy Subsidy in Glosten-Milgrom: Bid-Ask Spread and Welfare under Flip-Noise Direction Observation*
- **Author(s)**: Yuki Nakamura
- **Copyright**: Copyright © 2026 Yuki Nakamura (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.19742 (`arXiv:2605.19742v4`); arXiv cs.GT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All results in `Papers/arxiv_2605_19742/` are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), including the asymmetric-prior (`\pi \in (0, 1)`) extensions in Remark 4 and the discrete $n$-trader batched-aggregation zero-subsidy statement in Section 7.3.

## Module Map

- `Papers/arxiv_2605_19742.lean` — Top-level umbrella re-exporting all submodules in `Papers.arxiv_2605_19742`.
- `Papers/arxiv_2605_19742/Model.lean` — Single-round Glosten–Milgrom model with binary symmetric flip-noise direction channel (`InformationTheory.binarySymmetricChannel`), Bayesian posterior quotes (`askPrice`, `bidPrice`), equilibrium spread (`spread_eq`, `spread_asymmetric_eq`), incentive compatibility (`informed_buy_strictly_optimal_high`, `informed_sell_strictly_optimal_low`), boundary limits (`rem:sanity`), and coarse-signal competitive pricing (`rem:competitive`).
- `Papers/arxiv_2605_19742/Welfare.lean` — Realized and conditional expected P&L for informed traders, noise traders, and the market maker (`informedPnL_eq`, `noisePnL_eq`, `mmPnLMean_eq`, and asymmetric counterparts), three-agent zero-sum conservation (`welfare_zero_sum`, `welfare_zero_sum_general`), privacy subsidy (`privacySubsidy_eq`, `privacySubsidy_eq_zero_iff`, `mm_breakEven_iff`), comparative statics (`strictAntiOn_spread_flipProb`, `strictMonoOn_privacySubsidy_flipProb`, `strictMonoOn_informedPnL_flipProb`, `strictMonoOn_noisePnL_flipProb`), and gross-versus-net-of-fees neutrality (`rem:welfare-neutral`).
- `Papers/arxiv_2605_19742/Applications.lean` — MPC matching with $\varepsilon$-differentially-private randomized response (`rrFlipProb`, `bernoulliRandomizedResponse_eq_flipChannel`, `mpc_direction_channel_pureDP`, `mpcMarket_spread`, `mpcMarket_privacySubsidy`), all five rows of Table 1 (`table1_row_zero` through `table1_row_half`), RFQ side-channel direction inference (`rfqMarket_spread`, `rfqMarket_privacySubsidy`), mechanisms outside the flip-noise framework (`batch_posterior_eq_of_buyCount_eq`, `batch_bayesianAMM_mmPnL_eq_zero`, `delayedRevealStaleLoss`, `oraclePeggedCrossMM_pnl`), and the unified adverse-selection comparison across Glosten–Milgrom, Gaussian-Kyle, and Loss-Versus-Rebalancing (`gmPrivacySubsidy`, `kylePrivacySubsidy`, `instantaneousLVR`).

## Source-to-Lean Correspondence

| Paper Reference (`arXiv:2605.19742v4`) | Lean 4 Declaration (`Papers.arxiv_2605_19742`) |
| --- | --- |
| Section 3 | `AssetState`, `TraderType`, `TradeDirection`, `TradeOutcome`, `tradeOutcomePMF`, `tradeOutcomeMeasure`, `GlostenMilgromMarket`, `IsSymmetricMarket`, `askPrice`, `bidPrice`, `spread` |
| Theorem 1 | `spread_eq`, `askPrice_eq`, `bidPrice_eq`, `spread_asymmetric_eq`, `informed_buy_strictly_optimal_high`, `informed_sell_strictly_optimal_low` |
| Remark 1 | `spread_flipProb_zero`, `spread_flipProb_half`, `askPrice_flipProb_half`, `bidPrice_flipProb_half`, `obsDir_indep_assetState_of_flipProb_half` |
| Remark 2 | `competitiveAsk`, `competitiveBid`, `competitiveSpread`, `competitiveAsk_eq`, `competitiveBid_eq`, `competitiveSpread_eq`, `integral_obsDir_buy_sub_eq_zero_iff`, `integral_obsDir_sell_sub_eq_zero_iff` |
| Lemma 1 (, –`\eqref{eq:pi-M}`) | `informedPnL_eq`, `noisePnL_eq`, `mmPnLMean_eq`, `welfare_zero_sum` |
| Theorem 2 | `privacySubsidy`, `privacySubsidy_eq`, `privacySubsidy_nonneg`, `privacySubsidy_eq_zero_iff`, `mm_breakEven_iff`, `spread_add_two_mul_privacySubsidy` |
| Proposition 1 | `hasDerivAt_privacySubsidy_informedFrac`, `hasDerivAt_privacySubsidy_flipProb`, `hasDerivAt_spread_flipProb`, `strictAntiOn_spread_flipProb`, `strictMonoOn_privacySubsidy_flipProb`, `hasDerivAt_informedPnL_flipProb`, `strictMonoOn_informedPnL_flipProb`, `informedPnL_sub_zero_limit` |
| Corollary 1 | `hasDerivAt_noisePnL_flipProb`, `strictMonoOn_noisePnL_flipProb`, `noisePnL_sub_zero_limit` |
| Remark 3 | `informedPnL_net_breakEven_fee`, `noisePnL_net_breakEven_fee`, `mmPnLMean_net_breakEven_fee`, `informed_net_fee_positive_iff` |
| Remark 4 | `askPrice_asymmetric_eq`, `bidPrice_asymmetric_eq`, `spread_asymmetric_eq`, `informedPnL_asymmetric_eq`, `noisePnL_asymmetric_eq`, `noisePnL_asymmetric_closed_eq`, `mmPnLMean_asymmetric_eq`, `welfare_zero_sum_general` |
| Section 7.1 | `rrFlipProb`, `bernoulliRandomizedResponse_eq_flipChannel`, `mpc_direction_channel_pureDP`, `mpcMarket`, `mpcMarket_spread`, `mpcMarket_privacySubsidy`, `mpcMarket_breakEven_iff`, `strictMono_mpc_spread`, `strictAnti_mpc_subsidy` |
| Table 1 | `spread_div_valueRange_eq`, `privacySubsidy_div_valueRange_eq`, `table1_row_zero`, `table1_row_tenth`, `table1_row_quarter`, `table1_row_twoFifths`, `table1_row_half` |
| Section 7.2 | `rfqFlipProb`, `rfqMarket`, `rfqMarket_spread`, `rfqMarket_privacySubsidy`, `rfqMarket_ideal_noLeakage` |
| Section 7.3 | `batchBuyCount`, `batchDirectionProb`, `batch_posterior_eq_of_buyCount_eq`, `batch_bayesianAMM_mmPnL_eq_zero`, `delayedRevealStaleLoss`, `oraclePeggedCrossMM_pnl` |
| Section 8 | `gmPrivacySubsidy`, `kylePrivacySubsidy`, `kylePrivacySubsidy_nonneg`, `kylePrivacySubsidy_eq_zero_iff`, `instantaneousLVR`, `instantaneousLVR_nonneg`, `adverse_selection_family_zero_friction` |
