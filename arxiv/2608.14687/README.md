# Triangle-Saturated Graphs in the Semi-Random Graph Process

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Triangle-Saturated Graphs in the Semi-Random Graph Process*
- **Author(s)**: Felix Christian Clemen, Pawel Pralat
- **Copyright**: Copyright © 2026 Felix Christian Clemen, Pawel Pralat (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.14687 (`arXiv:2608.14687v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

All definitions, lemmas, propositions, theorems, claims, and remarks in `arXiv:2608.14687` (`main.tex`) are formalized and proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All paper-specific declarations live inside `namespace Papers.arxiv_2608_14687`, built on canonical shared carriers from `Mathlib` and `PaperLib.Probability.Combinatorics.FreeProcess.Basic` (`SimpleGraph.IsSaturated`, `SimpleGraph.openEdgeSet`, `SimpleGraph.saturationNumber`) as well as `PaperLib.Probability.Combinatorics.CouponCollector` (`ProbabilityTheory.couponSampleMeasure`).

## Formalization Notes

None.

## Module Map

- `Papers/arxiv_2608_14687/Saturation.lean`: general `H`-saturation (`SimpleGraph.IsSaturated`), triangle-saturation, open/closed non-edges (`IsOpenPair`, `IsClosedPair`), single-edge closure transitions, and extremal benchmarks (`starGraph`, `completeBipartiteGraph`, `sub_one_le_saturationNumber_triangle`).
- `Papers/arxiv_2608_14687/CouponCollector.lean`: uniform trajectory probability space `semiRandomMeasure`, prefix/split product identities, vertex presentation counts `X_i` and unpresented count `Z`, Lemma 2.1(a)–(c) (`coupon_collector_unpresented_whp`, `coupon_collector_all_presented_whp`, `coupon_collector_max_presentation_whp`), and Chernoff concentration.
- `Papers/arxiv_2608_14687/Process.lean`: multigraph edge history `multigraphEdges`, underlying simple graph `processGraph`, offline/online strategies (`OfflineStrategy`, `IsOnlineStrategy`, `onlineStrategyOfStep`), derandomization (`exists_deterministic_offlineStrategy_ge`, `exists_deterministic_onlineStrategy_ge`), thresholds `wOff` and `wOn`, `n - 1` lower bounds, and closed cross-pair bounds.
- `Papers/arxiv_2608_14687/Offline.lean`: offline upper and lower bounds — Theorem 1.1 (`off_upper_nat`, `off_upper`, `off_upper_asymptotic_eq`, `off_upper_one_add_littleO`), Remark 1 (`offStarCenterLowerRounds_no_star_whp`, `offStarCenterLowerRounds_diff_offUpperRounds_le`), Theorem 1.2 (`off_lower_lt_nat`, `off_lower`, `off_lower_asymptotic_eq`, `off_lower_one_add_littleO`), `off_sandwich`, and `tendsto_wOff_triangle_div_mul_log`.
- `Papers/arxiv_2608_14687/OnlinePhase.lean`: two-phase schedules `onPhaseOneRounds` (`T₁`) and `onLowerRounds` (`T`), random unpresented sets `I`, `I'`, `J'`, Claim 4.1 (`claim_phaseOne_edge_add_closed_whp`), Claim 4.2 (`claim_phaseOneGoodUnpresented_card_whp`), and conditional survival concentration of `J'`.
- `Papers/arxiv_2608_14687/OnlineStar.lean`: Remark 2 adaptive star strategy and infinite-horizon completion times — `adaptiveOnStarStrategy`, dominance over `constStarStrategy`, infinite-horizon i.i.d. product measure `infiniteSemiRandomMeasure`, completion stopping times `staticStarStoppingTime` and `adaptiveStarStoppingTime`, almost-sure finite termination and exact expectations (`expect_staticStarStoppingTime`, `expect_adaptiveStarStoppingTime`), harmonic-number identities (`sum_div_Ico_eq_mul_harmonic_sub`, `sum_div_add_one_Ico_eq_mul_harmonic_sub`), Euler–Mascheroni asymptotics (`isBigO_expect_staticStarStoppingTime_sub`, `isBigO_expect_adaptiveStarStoppingTime_sub`), and linear improvement `expect_staticStarStoppingTime_sub_adaptive`.
- `Papers/arxiv_2608_14687/Online.lean`: online upper and lower bounds — Theorem 1.3 (`on_upper_nat`, `on_upper`), Claim 4.3 (`claim_initial_bad_pairs_whp`), Lemma 4.4 (`lemma_newly_closed_cross_pairs_whp`), Theorem 1.4 (`on_lower_lt_nat`, `on_lower`, `on_lower_asymptotic_eq`, `on_lower_one_add_littleO`), gap corollary `on_upper_littleO_log_log`, `on_sandwich`, and `tendsto_wOn_triangle_div_mul_log` (also re-exporting `OnlineStar`).
