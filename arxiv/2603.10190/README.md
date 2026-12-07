# Hoeffding-Type Concentration Bounds for Exchangeable Random Variables

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Nina Maria Gottschling and Michele Caprio, *"Hoeffding-Type Concentration Bounds for Exchangeable Random Variables"* (`arXiv:2603.10190v3`).

## Source & Attribution

- **Title**: *Hoeffding-Type Concentration Bounds for Exchangeable Random Variables*
- **Author(s)**: Nina Maria Gottschling, Michele Caprio
- **Copyright**: Copyright © 2026 Nina Maria Gottschling, Michele Caprio (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.10190 (`arXiv:2603.10190v3`); arXiv math.OC / math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, background results, main concentration inequalities, corollaries, remarks, and examples in `arxiv_draft-2.tex` (`arXiv:2603.10190v3`, dated 2026-08-11). Every theorem is proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axioms or conditional hypotheses.

## Module Structure

- [`Papers/arxiv_2603_10190.lean`](Papers/arxiv_2603_10190/): Root module importing and indexing all formalization components.
- [`Papers/arxiv_2603_10190/DeFinettiPrelims.lean`](Papers/arxiv_2603_10190/DeFinettiPrelims.lean): Two-sided Hoeffding inequality for bounded i.i.d. variables, equivalence between cylinder permutation invariance and process exchangeability, unique Borel-set de Finetti representation on standard Borel spaces and its Dirac specialization, mixing-measure support characterization, and separation of finite vs. infinite exchangeability.
- [`Papers/arxiv_2603_10190/AnalyticBounds.lean`](Papers/arxiv_2603_10190/AnalyticBounds.lean): Convex exponential moment bounds on $[a, b]$ and $[0, 1]$, exponential Markov inequalities, optimal tilt analysis $h_0(t, \tilde{\mu})$, rate function $G(t, \tilde{\mu}) \ge 2$, and lower envelope $g(\tilde{\mu}) \ge 2$.
- [`Papers/arxiv_2603_10190/ExchangeableHoeffding.lean`](Papers/arxiv_2603_10190/ExchangeableHoeffding.lean): Sample mean $\bar{X}_M$, arbitrary-subset sample mean $\bar{X}_{\{i_1,\dots,i_M\}}$, weak continuity of component mean $\mu(q)$, component-mean set $\mathcal{M}_\rho$, support and essential extrema $\tilde{\mu}_+, \tilde{\mu}_-$ (with $\tilde{\mu}_+ = \mathrm{esssup}_\rho\,\mu$ and $\tilde{\mu}_- = \mathrm{essinf}_\rho\,\mu$), main upper and lower Hoeffding-type tail bounds (Lemma 3.1), introduction interval containment, arbitrary-subset bounds (Remark 3.3), and two-sided classical Hoeffding recovery (Corollary 3.8).
- [`Papers/arxiv_2603_10190/DeFinettiLimitConcentration.lean`](Papers/arxiv_2603_10190/DeFinettiLimitConcentration.lean): Interval hull characterization of $[\tilde{\mu}_-, \tilde{\mu}_+]$ (Remark 3.2), concentration around the component-mean set $\mathcal{M}_\rho$ (Corollary 3.4), existence, law $\mu_{\#}\rho$, and support $\mathcal{M}_\rho$ of the almost sure de Finetti limit $L$ (Proposition 3.5), and one-sided and two-sided concentration around $L$ (Corollary 3.6).
- [`Papers/arxiv_2603_10190/ExamplesAndWitnesses.lean`](Papers/arxiv_2603_10190/ExamplesAndWitnesses.lean): Common-marginal concentration-centre contrast (Remark 3.7), hierarchical $\mathrm{Unif}[0.3, 0.7]$-Bernoulli mixture example (Section 3.1, including non-independence and conditional SLLN), and non-vacuity benchmark witness.

## Source Correspondence

| Paper Item (`arxiv_draft-2.tex`, `arXiv:2603.10190v3`) | Lean Declaration(s) (`Papers.arxiv_2603_10190.*`) |
| :--- | :--- |
| Section 1 (Eq. (1.1), lines 248–290) | `sampleMeanUnit`, `deFinettiSupportSupMean`, `deFinettiSupportInfMean`, `exchangeable_hoeffding_two_sided_intro`, `exchangeable_hoeffding_interval`, `exchangeable_hoeffding_not_mem_Icc` |
| Section 2 ($\mu_{\mathrm{marg}}$, $\mathcal{M}_\rho$, lines 307–397) | `integral_unitMean_deFinettiMeasure`, `deFinettiComponentMeanSet` |
| Theorem 2.1 (lines 429–445) | `hoeffding_iid`, `hoeffding_iid_upper`, `hoeffding_iid_lower`, `hoeffding_iid_nat` |
| Definition 2.2 (lines 452–463) | `CylinderPermInvariant`, `ExchangeableUnitInterval`, `exchangeableLaw_iff_cylinderPermInvariant`, `exchangeable_iff_cylinderPermInvariant_pathLaw`, `exchangeable_iff_exchangeableUnitInterval` |
| Theorem 2.3 & Eq. (2.1) (lines 475–503) | `deFinetti_marginal_eq_lintegral`, `deFinetti_cylinder_iff`, `deFinetti_cylinder_real_iff`, `deFinetti_cylinder_rect_eq`, `deFinetti_dirac_cylinder`, `deFinetti_dirac_cylinder_real`, `deFinettiMeasure_eq_dirac_of_iid` |
| Definition 2.4 (lines 508–521) | `mem_support_iff_forall_isOpen` |
| Section 3 remark on infinite vs. finite exchangeability (line 531) | `exchangeable_imp_exchangeableAt`, `exists_exchangeableAt_not_exchangeable` |
| Lemma 3.1 (Eq. (3.1), lines 533–560) | `exchangeable_hoeffding_upper`, `exchangeable_hoeffding_lower`, `continuous_unitMean`, `deFinettiSupportSupMean_eq_deFinettiEssSupMean`, `deFinettiSupportInfMean_eq_deFinettiEssInfMean`, `exchangeable_hoeffding_essSup_upper`, `exchangeable_hoeffding_essInf_lower` |
| Remark 3.2 (lines 670–690) | `deFinettiComponentMeanSet_subset_Icc`, `Icc_subset_of_deFinettiComponentMeanSet_subset`, `convexHull_deFinettiComponentMeanSet_eq_Icc` |
| Remark 3.3 (lines 692–720) | `sampleMeanUnitSubset`, `identDistrib_sampleMeanUnitSubset`, `exchangeable_hoeffding_subset_upper`, `exchangeable_hoeffding_subset_lower` |
| Corollary 3.4 (lines 726–793) | `exchangeable_hoeffding_componentMeanSet` |
| Proposition 3.5 (lines 798–883) | `deFinettiPathLimsup`, `deFinettiLimit`, `ae_tendsto_sampleMeanUnit_deFinettiLimit`, `map_deFinettiLimit_eq`, `map_coe_deFinettiLimit_eq`, `support_map_coe_deFinettiLimit_eq`, `exists_deFinettiLimit` |
| Corollary 3.6 (lines 890–1031) | `exchangeable_hoeffding_deFinettiLimit_upper`, `exchangeable_hoeffding_deFinettiLimit_lower`, `exchangeable_hoeffding_deFinettiLimit_abs`, `ae_mem_deFinettiComponentMeanSet_deFinettiLimit`, `ae_infDist_le_dist_deFinettiLimit`, `ae_deFinettiLimit_mem_Icc` |
| Remark 3.7 (lines 1035–1064) | `twoPointDegenerateMixture`, `remark_constBernoulli_exchangeable`, `remark_constBernoulli_prob_dev_eq_one`, `remark_constBernoulli_deFinettiMeasure`, `remark_constBernoulli_centres`, `remark_iidBernoulli_contrast` |
| Corollary 3.8 (lines 1075–1110) | `hoeffding_iid_of_exchangeable_hoeffding`, `hoeffding_iid_of_exchangeable_hoeffding_upper`, `hoeffding_iid_of_exchangeable_hoeffding_lower` |
| Section 3.1 (lines 1115–1250) | `unif0307Unit`, `bernoulliUniformMixture`, `support_bernoulliUniformMixture`, `deFinettiComponentMeanSet_bernoulliUniformMixture`, `deFinettiSupportInfMean_bernoulliUniformMixture`, `deFinettiSupportSupMean_bernoulliUniformMixture`, `not_iIndepFun_bernoulliUniformMixture`, `hierarchicalBernoulliUniformLaw`, `ae_tendsto_sampleMeanUnit_hierarchicalBernoulliUniformLaw` |

Note: `arxiv_draft-2.tex` also includes a simulated trajectory plot and histogram (`Figure 1`, `exchangeable_data.csv`, `final_values.csv`) illustrating Section 3.1; the underlying hierarchical model, support, component-mean set, and conditional strong law of large numbers are formalized in `ExamplesAndWitnesses.lean`.

## Formalization Notes

None.
