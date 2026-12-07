# Consistency of Optimal Matching-Based Clustering for Mixtures of Markov Chains

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

See `## Formalization Notes` (`None.`).

## Source & Attribution

- **Title**: *Consistency of Optimal Matching-based Clustering for Mixtures of Markov Chains*
- **Author(s)**: Ottavio Khalifa
- **Copyright**: Copyright © 2026 Ottavio Khalifa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.21985 (`arXiv:2609.21985v1`); arXiv stat.ME (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

- **Root module**: `Papers.arxiv_2609_21985` (`Papers/arxiv-2609.21985.lean`)
- **Axioms**: Proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

This formalization covers the mathematical definitions, assumptions, lemmas, propositions,
theorems, and remarks in Sections 2, 3, 4, and 6 of `arXiv:2609.21985v1` (Section 5 and Appendix A
are empirical Monte Carlo simulation studies with no formal mathematical theorems). Joint
consistency and non-vacuity of the main hypotheses are verified by concrete separated `2`-component
mixture witnesses in both the Markov chain (`exists_consistent_markov_mixture_witness`) and
multichannel HMM (`exists_consistent_multichannel_hmm_witness`) regimes.

## Section-to-Module Map

| Paper section / result | Lean module(s) | Main declarations |
|---|---|---|
| Section 2.1: OM cost schemes, metric assumption (`ass:metric`), alignments, perturbation bounds | `OMCostSchemes.lean`, `OMCostAndAlignments.lean`, `OMMetricAndPerturbations.lean` | `IsOMCost`, `IsMetricOMCost`, `GapAlphabet`, `IsAlignment`, `omDissim`, `omDistVec`, `omDissim_eq_sInf_alignmentCost`, `abs_omDistVec_sub_le`, `isMetricOMCost_multichannel` |
| Section 2.2: Almost sure convergence (`prop:convergence`) and non-degeneracy (`rmk:gamma-not-metric`) | `MarkovStationaryMixing.lean`, `HMMConcentration.lean`, `AsymptoticOM.lean` | `IsIrredAperiodicStochastic`, `stationaryDist`, `tmix`, `omGamma`, `ae_tendsto_om_div`, `exists_irredAperiodic_omGamma_self_pos` |
| Section 2.3: Concentration (`prop:concentration`), alignment score (`lem:OM-score-properties`), diagonal rate (`prop:diagonal-rate`) | `AlignmentScore.lean`, `AlignmentStaircase.lean`, `CouplingBiasRate.lean`, `StationaryScoreLimit.lean`, `DiagonalOMRate.lean`, `AsymptoticOM.lean` | `scoreFn`, `scoreOM`, `omDistVec_eq_sum_delta_sub_scoreOM`, `om_concentration_centered`, `om_diagonal_rate` |
| Section 2.4–2.5: Upper semi-continuity (`prop:usc`, `rmk:usc-consequence`) and Wasserstein/product bounds (`prop:bounds`) | `AsymptoticOMProperties.lean` | `upperSemicontinuousOn_omGamma`, `isOpen_omGamma_self_lt`, `wasserstein_le_omGamma_and_le_prod` |
| Section 3.1: Mixture model, growth (`ass:growth`), separation (`ass:separation`), finite-horizon mean (`eq:Gamma-n`), uniform concentration (`lem:uniform`) | `MixtureBounds.lean`, `MixtureConsistencyBase.lean`, `MixtureConsistency.lean` | `mixtureMeasure`, `IsGrowthCondition`, `IsSeparatedGamma`, `finiteHorizonMeanGamma`, `condExp_empOMDist_eq_finiteHorizonMeanGamma`, `uniform_omDist_concentration`, `tendsto_prob_uniformDistEvent` |
| Section 3.2: Hierarchical clustering, single linkage (`thm:SL`), bracketed linkages (`rmk:other-linkages`) | `HierarchicalClustering.lean`, `MixtureConsistency.lean` | `IsHACSequence`, `IsBracketedLinkage`, `hacPartition`, `single_linkage_finite_sample_bound`, `single_linkage_consistency`, `bracketed_linkage_finite_sample_bound`, `bracketed_linkage_consistency` |
| Section 3.3: `K`-medoids / PAM (`lem:kmedoid-one-per-cluster`, `thm:kmedoids`) | `KMedoids.lean`, `MixtureBounds.lean`, `MixtureConsistency.lean` | `kmedoidsObj`, `pamMedoids`, `pamPartition`, `pam_one_medoid_per_cluster_on_event`, `pam_finite_sample_bound`, `pam_consistency` |
| Section 3.4: Profile-graph cluster-number selection (`thm:K-selection`) and unknown-`K` clustering (`rmk:unknown-K`) | `ProfileSelection.lean`, `MixtureConsistency.lean` | `profileDist`, `profileThreshold`, `kHatProfile`, `profile_k_selection_finite_sample_bound`, `profile_k_selection_consistency`, `unknown_k_hac_consistency`, `unknown_k_pam_consistency` |
| Section 4: Multichannel HMMs (`prop:gen-concentration`, `ass:mc-separation`, `thm:gen-clustering`) | `MultichannelHMMConsistency.lean` | `mcOMCost_isMetric`, `hmmCompPMF`, `gammaMatrixMC`, `multichannel_hmm_convergence_concentration_rate`, `multichannel_hmm_clustering_consistency` |
