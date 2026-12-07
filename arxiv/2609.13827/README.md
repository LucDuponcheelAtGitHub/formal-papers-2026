# One-Point Metrizable Coarsenings: Gauges and Local Metric Preservation (`arXiv:2609.13827v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source: Ahmad ja'afari kalvan and Ehsan Shahoseini, *One-Point Metrizable Coarsenings: Gauges and Local Metric Preservation*, `arXiv:2609.13827v1` (`ONE-POINT_METRIZABLE_COARSENINGS.tex`).

- Alexander's metrization theorem (`[HJW, Theorem 3.3]`) for extension traces on the punctured subspace is proved directly in `Papers/arxiv_2609_13827/TracesAndStrictness.lean` (`extensionTopology_metrizableSpace_of_metrizableSpace`, `extensionTopology_metrizableSpace`), so Proposition 4.1 (`isLocalizedMetrizableCoarsening_extensionTopology_iff` and `isLocalizedMetrizableCoarsening_iff_of_eq_extensionTopology`) holds unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Natural-number indexing of sequences and extension traces is 0-based (`ℕ`) in Lean (`1`-based in the paper, e.g. `1 / (n + 1)` and `(1 / 2) ^ (n + 1)`).

## Source & Attribution

- **Title**: *One-Point Metrizable Coarsenings: Gauges and Local Metric Preservation*
- **Author(s)**: Ahmad ja'afari kalvan, Ehsan Shahoseini
- **Copyright**: Copyright © 2026 Ahmad ja'afari kalvan, Ehsan Shahoseini (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.13827 (`arXiv:2609.13827v1`, submitted 2026-09-12); arXiv math.GN (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, lemmas, propositions, theorems, corollaries, examples, and mathematical remarks in `ONE-POINT_METRIZABLE_COARSENINGS.tex` (`arXiv:2609.13827v1`). Every theorem and lemma is proved unconditionally in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

| Module | Paper Sections & Items | Main Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2609_13827/Basic.lean` | Section 1, Section 2 | `IsLocalizedMetrizableCoarsening`, `IsStrictLocalizedMetrizableCoarsening`, `LocalizedMetrizableCoarsening`, `exists_injective_seq_isClosed_discrete_compl_singleton`, `exists_countable_infinite_isClosed_discrete_compl_singleton` |
| `Papers/arxiv_2609_13827/HausdorffMetric.lean` | Section 1, Section 2 | `hausdorffGaugeMetric`, `existenceGauge`, `existenceMetric`, `existenceMetric_spec`, `exists_strictLocalizedMetrizableCoarsening_local_isometry`, `existenceMetric_maximal`, `CollapseQuotient`, `quotientEmbedEquiv_dist_eq`, `infDist_gaugeGraph_eq` |
| `Papers/arxiv_2609_13827/Gauges.lean` | Section 1, Section 3 | `ContinuousGauge`, `unitBoundMetric`, `MetricCone`, `coneMetricSpace`, `gaugeMetric`, `gaugeTop_isLocalized`, `gaugeMetric_completeSpace`, `gaugeOfMetric`, `gaugeTop_le_iff`, `localizedOrderIso`, `gaugeCoarsening_maxGauge`, `gaugeCoarsening_minGauge`, `gauge_representation_main`, `TwoSeqSpace`, `twoSeq_incomparable`, `twoSeq_inf_homeomorph_onePoint` |
| `Papers/arxiv_2609_13827/TracesAndStrictness.lean` | Section 4.1, Section 4.2, Section 4.3 (lines 853–862) | `IsExtensionTrace`, `sublevelTrace`, `extensionTopology`, `extensionTopology_metrizableSpace_of_metrizableSpace`, `extensionTopology_metrizableSpace`, `sublevelTrace_isExtensionTrace`, `extensionTopology_sublevelTrace_eq`, `isLocalizedMetrizableCoarsening_extensionTopology_iff`, `strictness_criterion_tfae`, `not_compactSpace_iff_exists_strictLocalized`, `not_compactSpace_iff_exists_metrizable_lt`, `not_compactSpace_iff_exists_strict_completelyMetrizable`, `not_compactSpace_iff_exists_strict_polish` |
| `Papers/arxiv_2609_13827/Preservation.lean` | Section 4.3, Section 5.2 | `borel_eq_of_induced_compl_singleton_eq`, `isCompletelyMetrizableSpace_iff_of_induced_compl_singleton_eq`, `polishSpace_iff_of_induced_compl_singleton_eq`, `preservation_of_induced_compl_singleton_eq`, `eq_of_isTopologicalGroup_induced_compl_one_eq`, `eq_of_isTopologicalAddGroup_induced_compl_zero_eq` |
| `Papers/arxiv_2609_13827/Examples.lean` | Section 5.1, Section 5.2 | `bcfCoarseningAlgHom`, `isClosed_range_bcfCoarseningAlgHom`, `mem_range_bcfCoarseningAlgHom_iff`, `range_bcfCoarseningAlgHom_ne_univ`, `tendsto_bcfEval_weakDual_coarsening`, `norm_bcfEval_sub_eq_two`, `not_tendsto_bcfEval_weakDual_orig`, `boundedContinuousFunction_coarsening_summary`, `localFieldNorm`, `localFieldMetric`, `localField_example_main`, `padic_localfield_coarsening_witness` |
