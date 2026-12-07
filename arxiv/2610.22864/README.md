# The Source of Data Value: Consumer Disclosure, Access Design, and Platform Monetization

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Hexiao Liu, Lijian Lu, and Mingzheng Wang, *"The Source of Data Value: Consumer Disclosure, Access Design, and Platform Monetization"*, `arXiv:2610.22864v1` ([arXiv abstract](https://arxiv.org/abs/2610.22864)).

## Scope

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero additional axioms:

- Every compiled mathematical definition, lemma, proposition, remark, closed-form outcome table, and counterfactual diagnostic in `arXiv:2610.22864v1` is formalized in `Papers/arxiv_2610_22864/` inside `namespace Papers.arxiv_2610_22864`.
- Contextual institutional motivation in Section 4.4 (such as the public description of Amazon Brand Tailored Promotions motivating $\gamma = 0.15$) is background exposition rather than a formal mathematical statement; all normalized numerical scenario parameters ($v = 0.73$, $c = 0.08$, $\gamma = 0.15$, $q = 0.5$) and counterfactual comparisons are formalized in `Papers/arxiv_2610_22864/Counterfactuals.lean`.

## Module Map

Root umbrella: [`Papers/arxiv_2610_22864.lean`](Papers/arxiv_2610_22864/).

1. [`Contracting.lean`](Papers/arxiv_2610_22864/Contracting.lean) — Sequential data-contracting protocol, full and tight implementation fee schedules, platform data-value decomposition ($2G + 2(1-\gamma)T$), limited implementation credibility ($\eta$), implementation-cost microfoundation, and conditional unilateral-information threat bound.
2. [`HotellingNDC.lean`](Papers/arxiv_2610_22864/HotellingNDC.lean) — Hotelling product-market primitives ($t = 1$, valuation $v > 0$, privacy cost $c > 0$, commission $\gamma \in [0, 1)$), `ParetoImproves`, and No Data Collection (`NDC`) benchmark equilibrium.
3. [`MDCSubgames.lean`](Papers/arxiv_2610_22864/MDCSubgames.lean) — Mandatory Data Collection (`MDC`) bilateral (`PP`) and unilateral (`PN`, `NP`) pricing subgame equilibria and alternative `PN` equilibrium remark.
4. [`VDDRegionsAndDemand.lean`](Papers/arxiv_2610_22864/VDDRegionsAndDemand.lean) — Voluntary Data Disclosure (`VDD`) service-provision regions ($\mathcal{P}_1, \mathcal{P}_2, \mathcal{P}_3$), anonymous demand volume formula, and bilateral rational-expectations equilibrium predicate.
5. [`VDDSubgames.lean`](Papers/arxiv_2610_22864/VDDSubgames.lean) — `VDD` bilateral (`PP`) and unilateral (`PN`) pricing subgame equilibria (including strict unilateral nondisclosure) and alternative `PP` equilibrium remark.
6. [`EquilibriumDefs.lean`](Papers/arxiv_2610_22864/EquilibriumDefs.lean) — Endogenous four-state revenues, sequential access fees, service-provision predicates, equilibrium prices, profits, coverage, consumer surplus, social welfare, and commission threshold $\gamma_{VM}$.
7. [`MDCEquilibrium.lean`](Papers/arxiv_2610_22864/MDCEquilibrium.lean) — Endogenous `MDC` equilibrium characterization, closed-form outcome tables, and stakeholder welfare comparisons against `NDC`.
8. [`VDDEquilibrium.lean`](Papers/arxiv_2610_22864/VDDEquilibrium.lean) — Endogenous `VDD` equilibrium characterization and threat elimination ($T^{\mathrm{VDD}} = 0$), closed-form outcome and market-coverage tables, and price, coverage, and profit comparisons against `NDC` and `MDC`.
9. [`WelfareAndCap.lean`](Papers/arxiv_2610_22864/WelfareAndCap.lean) — Consumer-surplus and social-welfare comparisons, four-stakeholder Pareto-improvement region ($\mathcal{P}_1$ with $\gamma \in [\gamma_{\mathrm{win}}, 1)$), and Anonymous-Price Protection (`UP`) capped uniform-pricing equilibrium.
10. [`AccessAndHeterogeneity.lean`](Papers/arxiv_2610_22864/AccessAndHeterogeneity.lean) — Endogenous platform choice between no access, bilateral access, and exclusive access (Proposition 12), and robustness to heterogeneous consumer privacy costs (Proposition 13).
11. [`ImperfectQualitySubgame.lean`](Papers/arxiv_2610_22864/ImperfectQualitySubgame.lean) — Bilateral `VDD-IQ` pricing subgame, finite-breakpoint global optimality, and interior equilibrium characterization (Lemma EC.3.1).
12. [`ImperfectQuality.lean`](Papers/arxiv_2610_22864/ImperfectQuality.lean) — Unilateral `VDD-IQ` strict nondisclosure, endogenous `VDD-IQ` market outcomes, constructive `MDC-IQ` exclusive-access witness, and platform data-provision characterization (Proposition 14).
13. [`Counterfactuals.lean`](Papers/arxiv_2610_22864/Counterfactuals.lean) — Mandatory Equal Access (`MEA`), exact and 4-decimal verification of Table 1, conversion-versus-revenue-lift diagnostic, threat-availability and commission-rate sensitivity, and `VDD-IQ` identification comparative statics.

## Statement-to-Lean Correspondence

All theorem and table numbers below follow the compiled numbering of `arXiv:2610.22864v1` (sequential numbering in the main text and `EC.*` numbering in the Electronic Companion).

| Paper Reference (`arXiv:2610.22864v1`) | Lean Declaration(s) |
| :--- | :--- |
| Lemma 1 (Section 2.1 — Seller adoption under full implementation) | `lemma_seller_adoption_fees` |
| Proposition 1 (Section 2.1 — Platform data value) | `prop_platform_data_value` |
| Proposition 2 (Section 2.1 — Data value under limited commitment) | `prop_limited_commitment` |
| Proposition 3 (Section 3.1 — NDC benchmark) | `prop_ndc_benchmark`, `ContractMarket.prop_ndc_benchmark` |
| Proposition 4 (Section 3.2 — MDC equilibrium) | `prop_mdc_equilibrium`, `ContractMarket.prop_mdc_equilibrium` |
| Proposition 5 (Section 3.2 — MDC stakeholder effects) | `prop_mdc_stakeholder_effects`, `ContractMarket.prop_mdc_stakeholder_effects` |
| Proposition 6 (Section 3.3 — VDD equilibrium and threat elimination) | `prop_vdd_equilibrium`, `ContractMarket.prop_vdd_equilibrium` |
| Proposition 7 (Section 3.3.1 — Impacts on price and market coverage) | `prop_price_coverage_comparison` |
| Proposition 8 (Section 3.3.1 — Impacts on profits) | `prop_profit_comparison_vdd` |
| Proposition 9 (Section 3.3.1 — Impacts on consumer surplus and social welfare) | `prop_cs_sw_comparison` |
| Proposition 10 (Section 3.3.1 — Pareto improvement) | `prop_vdd_pareto_improvement` |
| Proposition 11 (Section 3.3.2 — Anonymous-price protection) | `prop_anonymous_price_protection` |
| Proposition 12 (Section 4.1 — Optimal access structure) | `prop_optimal_access_structure`, `ContractMarket.prop_optimal_access_structure` |
| Proposition 13 (Section 4.2 — Robustness to heterogeneous privacy costs) | `prop_heterogeneous_privacy`, `joint_hetero_provision_witness` |
| Proposition 14 (Section 4.3 — Imperfect identification) | `prop_imperfect_quality`, `mdcIQ_exclusive_informative_witness` |
| Table 1 (Section 4.4 — Numerical counterfactual results) | `table_numerical_counterfactual_exact`, `table_numerical_counterfactual_rounded` |
| Section 4.4 (`MEA` & sensitivity diagnostics) | `prop_mea_equilibrium`, `prop_conversion_vs_revenue_lift`, `prop_threat_availability_sensitivity`, `prop_vddIQ_nonmonotone_threshold`, `prop_vddIQ_platform_vs_cs_divergence` |
| Lemma EC.1.1 (Appendix EC.1 — MDC `PP` subgame) | `lemma_mdc_pp_subgame` |
| Lemma EC.1.2 & Remark EC.1.1 (Appendix EC.1 — MDC `PN` subgame) | `lemma_mdc_pn_subgame`, `remark_mdc_pn_alternative` |
| Lemma EC.1.3 (Appendix EC.1 — MDC `NP` subgame) | `lemma_mdc_np_subgame` |
| Lemma EC.1.4 & Remark EC.1.2 (Appendix EC.1 — VDD `PP` subgame) | `lemma_vdd_pp_subgame`, `remark_vdd_pp_alternatives` |
| Lemma EC.1.5 (Appendix EC.1 — VDD `PN` subgame) | `lemma_vdd_pn_subgame` |
| Proposition EC.2.1 (Appendix EC.2 — Credibility microfoundation) | `prop_credibility_microfoundation` |
| Proposition EC.2.2 (Appendix EC.2 — Threat discipline) | `prop_threat_discipline` |
| Lemma EC.3.1 (Appendix EC.3 — Bilateral `VDD-IQ` equilibrium) | `lemma_vdd_iq_pp_equilibrium` |
| Tables EC.3.1–EC.3.4 (Appendix EC.3 — Closed-form fees, outcomes, and coverage) | `table_mdc_fees`, `table_mdc_outcomes`, `table_vdd_outcomes`, `table_market_coverage` |

## Source & Attribution

- **Title**: *The Source of Data Value: Consumer Disclosure, Access Design, and Platform Monetization*
- **Author(s)**: Hexiao Liu, Lijian Lu, Mingzheng Wang
- **Copyright**: Copyright © 2026 Hexiao Liu, Lijian Lu, Mingzheng Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.22864 (`arXiv:2610.22864v1`); arXiv cs.GT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

This formalization covers all 23 lemmas and propositions in Hexiao Liu, Lijian Lu, and Mingzheng Wang, *"The Source of Data Value: Consumer Disclosure, Access Design, and Platform Monetization"* (`arXiv:2610.22864v1`), together with Remarks EC.1.1–EC.1.2, Tables 1 and EC.3.1–EC.3.4, and the Section 4.4 counterfactual diagnostics, with no substantive mathematical divergences from the source preprint.

- **Equilibrium and measure-theoretic definitions**: Pricing subgames and rational-expectations equilibria are formalized directly via `GameTheory.IsNashEquilibriumOn` with explicit deviation inequalities. Market demands and coverage match Lebesgue measures on $[0, 1]$, consumer surplus matches interval integrals, and Bochner integrability is proved explicitly in `prop_threat_discipline`.
- **Equilibrium selection and boundary conventions**: Following Section 2.2 and Section 3.3 of the paper, the equilibrium definitions encode the revenue-maximizing selection under bilateral access and uninformed-seller revenue-maximizing selection under exclusive access, as well as the provision convention that withholds the service when the opt-in set is empty and retains singleton boundary opt-in cases with nonnegative incremental profit. Coexisting equilibria from Remarks EC.1.1 and EC.1.2 are formalized explicitly in `remark_mdc_pn_alternative` and `remark_vdd_pp_alternatives`.
- **Standing model hypotheses**: Maintained parameter assumptions from the paper ($v > 0$, $c > 0$, $\gamma \in [0, 1)$, and $q \in (0, 1]$) are stated explicitly as theorem hypotheses in Lean; convenience wrappers bundled over `ContractMarket` are additionally provided for Propositions 3, 4, 5, 6, and 12.
- **Counterfactual exposition vs. formal statements**: Institutional context in Section 4.4 (e.g., public descriptions of Amazon Brand Tailored Promotions motivating $\gamma = 0.15$) is non-mathematical exposition; all normalized counterfactual parameter values ($v = 0.73$, $c = 0.08$, $\gamma = 0.15$, $q = 0.5$), exact closed forms, 4-decimal rounded entries of Table 1, and sensitivity diagnostics are formally verified in `Papers/arxiv_2610_22864/Counterfactuals.lean`.
