# Exponential families from a single KL identity (`arXiv:2604.28036v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Exponential families from a single KL identity*
- **Author(s)**: Marc Dymetman
- **Copyright**: Copyright © 2026 Marc Dymetman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.28036 (`arXiv:2604.28036v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, propositions, corollaries, examples, remarks, and analytic complements of `arXiv:2604.28036v1` in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms.

All declarations reside in `namespace Papers.arxiv_2604_28036` and are formulated on Mathlib measure-theoretic (`Measure Y`, `Measure.tilted`, `InformationTheory.klDiv`), probability mass function (`PMF Y`), and Euclidean (`EuclideanSpace ℝ (Fin d)`) structures.

## Section-to-Module Mapping

| Source Section (`arXiv:2604.28036v1`) | Lean Module | Key Formalized Results |
|:--- |:--- |:--- |
| Section 1 (Setup) | [`Papers/arxiv_2604_28036/Defs.lean`](Papers/arxiv_2604_28036/Defs.lean) | `partitionFn`, `naturalParamSpace`, `logPartitionFn`, `expFamilyMeasure`, `momentVec`, `expFamilyMoment`, `momentSlice`, `elbo`, `logPartitionDual`, `bregmanDiv`, and discrete `PMF` counterparts (`discretePartitionFn`, `discreteExpFamilyPMF`, `discreteMomentVec`, `discreteKLDiv`, `discreteMomentSlice`, `shannonEntropy`) |
| Section 2 (`prop:identity`, `eq:identity`, `ex:categorical`, Subsec. 2.1) | [`Papers/arxiv_2604_28036/Identity.lean`](Papers/arxiv_2604_28036/Identity.lean) | `toReal_klDiv_expFamilyMeasure_sub`, `klDiv_expFamilyMeasure_ne_top_iff`, `discrete_klDiv_expFamily_sub_of_countable`, `discrete_klDiv_expFamily_sub_of_finite`, `integrable_expFamilyMeasure_of_mem_interior`, `toReal_klDiv_expFamilyMeasure`, `generalized_three_point_identity`, and categorical/softmax/maximum-entropy results (`categorical_logPartitionFn`, `categorical_expFamilyPMF`, `categorical_kl_identity`, `categorical_kl_eq_logSumExp_sub_sub_entropy`, `categorical_max_entropy_le`, `categorical_max_entropy_eq_iff`) |
| Section 3 (`cor:pythagoras`, `cor:maxent`, `fig:projections`, `cor:gibbs`, `cor:rl`, `cor:subgradient`, `rem:strict`, `cor:dual`) | [`Papers/arxiv_2604_28036/AlgebraicConsequences.lean`](Papers/arxiv_2604_28036/AlgebraicConsequences.lean) | `pythagorean_identity`, `reverse_i_projection_le`, `reverse_i_projection_eq_iff`, `i_projection_le`, `i_projection_eq_iff`, `projection_duality_of_mem_momentSlice`, `elbo_decomposition`, `isGreatest_elbo`, `kl_regularized_reward_le`, `kl_regularized_reward_eq_iff`, `isGreatest_kl_regularized_reward`, `logPartitionFn_subgradient`, `convexOn_logPartitionFn_of_integrable`, `strictConvexOn_logPartitionFn_of_injective`, `isGreatest_logPartitionDual`, `logPartitionDual_eq_toReal_klDiv` |
| Section 4 (`rem:gradient`, `eq:bregman`, `rem:bregman_threepoint`, `prop:surjectivity`) | [`Papers/arxiv_2604_28036/AnalyticComplements.lean`](Papers/arxiv_2604_28036/AnalyticComplements.lean) | `hasFDerivAt_partitionFn`, `hasGradientAt_logPartitionFn`, `gradient_logPartitionFn_eq`, `toReal_klDiv_expFamilyMeasure_eq_bregmanDiv`, `bregmanDiv_three_point_identity`, `naturalParamSpace_eq_univ_of_bddRange`, `surjective_expFamilyMoment_of_mem_interior_convexHull`, `exists_iProjection_and_reverseIProjection_of_mem_interior_convexHull`, and a 3-outcome, 2-dimensional strict-convexity and surjectivity witness |
| Umbrella export | [`Papers/arxiv_2604_28036.lean`](Papers/arxiv_2604_28036/) | Re-exports all four modules |
