# Formalization of *Minimality, transitivity and sensitivity of non-uniform cellular automata*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

See `## Formalization Notes`.

## Source & Attribution

- **Title**: *Minimality, transitivity and sensitivity of non-uniform cellular automata*
- **Author(s)**: Supreeti Kamilya, Jarkko Kari, Katariina Paturi
- **Copyright**: Copyright © 2026 Supreeti Kamilya, Jarkko Kari, Katariina Paturi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.22762 (`arXiv:2605.22762v1`); arXiv math.DS (2026), submitted May 21, 2026.
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory contains a complete Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the compiled mathematical content of `arXiv:2605.22762`:

- **Section 2 (Preliminaries & Example 1)**: configurations, shifts, cylinders, metrizability and compactness of configuration spaces, local rules, subset NUCAs, uniform CAs, recurrent rule distributions, cylinder/metric sensitivity and equicontinuity, all six transitivity/mixing variants, minimality, standard implication relations and cylinder characterizations, and the strongly and syndetically transitive non-mixing 1D NUCA (`firstExampleNUCA`).
- **Section 3 (Three-state odometer on $\mathbb{N}$)**: the one-sided three-state odometer NUCA on $\mathbb{N} \subseteq \mathbb{Z}$, traces and symbol counts, the block lemmas (`odomlemma1` and `odomlemma2`), inductive $3^{x+1}$-periodicity and full-word cycling, minimality, equicontinuity, failure of sensitivity, absence of periodic points, and the topologically transitive $\mathbb{Z}$-extension without periodic points.
- **Section 4 (Minimal, non-sensitive 2D NUCA)**: explicit nearest-neighbor spiral bijection $\mathbb{N} \simeq \mathbb{Z}^2$, the five-rule two-dimensional embedded odometer NUCA, topological conjugacy to the one-dimensional odometer, minimality, topological transitivity, equicontinuity, non-sensitivity, absence of periodic points, and non-recurrence of its rule distribution.
- **Section 5 (Recurrent rule distributions)**: light-cone locality on $[-R, R]^d$, shift-invariance across matching rule blocks, sensitivity of every topologically transitive NUCA on $\mathbb{Z}^d$ ($d \ge 1$) with a recurrent rule distribution (plus the uniform CA specialization), and a strictly non-uniform concrete witness (`altShiftNUCA`).
- **Section 6 (Conclusions & second candidate odometer)**: the Section 6 candidate local rule $h$ and subset NUCA `secondCandidateOdometerNUCA`, together with its equivalence to using $h$ uniformly on $\mathbb{N}$ with left boundary fixed to state $0$ (`secondCandidateOdometerMap_eq_uniform_boundary`). As noted in Section 6 of the paper itself, minimality and non-sensitivity of this second candidate remain open in the paper and are not proved here; likewise, the Section 1–2 external literature survey citations (`KamilyaK21`, `PaturiNACO`, `PaturiUCNC`, `Moothathu2005`) and the stated open problems (Sections 2 and 6) are not asserted as theorems.

## Module Structure

All paper-specific declarations are scoped inside `namespace Papers.arxiv_2605_22762`, exported through [the umbrella module](Papers/arxiv_2605_22762/):

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2605_22762/Defs.lean) | Section 2 (Defs 1–9) | `Cell`, `LocalRule`, `SubsetNUCA`, `IsRecurrentRuleDist`, `configMetricSpace`, `IsCylinderSensitive`, `IsCylinderEquicontinuous`, `isSensitive_iff_isCylinderSensitive`, `equicontinuous_iff_isCylinderEquicontinuous`, `IsSyndeticallyTransitive`, `IsStronglyTransitive`, cylinder & conjugacy theorems |
| [`FirstExample.lean`](Papers/arxiv_2605_22762/FirstExample.lean) | Section 2 (Example 1) | `firstExampleNUCA`, iterate formulas, `isStronglyTransitive_firstExampleFull`, `isSyndeticallyTransitive_firstExampleFull`, `not_isTotallyTransitive_firstExampleFull`, `not_isTopologicallyWeaklyMixing_firstExampleFull`, `not_isTopologicallyMixing_firstExampleFull` |
| [`Odometer.lean`](Papers/arxiv_2605_22762/Odometer.lean) | Sections 3 & 6 | `odometerNUCA`, `odometerMap`, `odometerSeqMap`, `odomlemma1`, `odomlemma2`, `odometerTrace_periodic`, `odometerSeqMap_iterate_hits_all_words`, `odometer_isMinimalMap`, `odometer_equicontinuous`, `odometer_not_isSensitive`, `odometer_no_periodicPts`, `zExtensionOdometerNUCA`, `secondCandidateOdometerNUCA`, `secondCandidateOdometerMap_eq_uniform_boundary` |
| [`TwoDimOdometer.lean`](Papers/arxiv_2605_22762/TwoDimOdometer.lean) | Section 4 | `spiral`, `twoDimRuleSet`, `twoDimRuleSet_ncard`, `twoDimOdometerNUCA`, `twoDimOdometer_isMinimalMap_fullMap`, `twoDimOdometer_equicontinuous_fullMap`, `twoDimOdometer_not_isSensitive_fullMap`, `exists_twoDim_NUCA_minimal_not_sensitive` |
| [`RecurrentSensitivity.lean`](Papers/arxiv_2605_22762/RecurrentSensitivity.lean) | Section 5 | `boxDomain`, `fullMap_iterate_eq_of_eq_on_boxDomain`, `isCylinderSensitive_of_isRecurrent_of_isTopologicallyTransitive`, `isSensitive_globalMap_of_isRecurrent_of_isTopologicallyTransitive`, `isSensitive_fullMap_of_isRecurrent_of_isTopologicallyTransitive`, `altShiftNUCA`, `recurrent_sensitivity_nonvacuity` |
