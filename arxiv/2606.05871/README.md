# Compositional Boundaries for Density Fusion (`arXiv:2606.05871v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Compositional Boundaries for Density Fusion*
- **Author(s)**: Ratan Bahadur Thapa, Ali Darijani, Jürgen Beyerer, Steffen Staab
- **Copyright**: Copyright © 2026 Ratan Bahadur Thapa, Ali Darijani, Jürgen Beyerer, Steffen Staab (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.05871 (`arXiv:2606.05871v2`); DOI: https://doi.org/10.1007/978-3-032-43514-9_9; arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Verification Scope

This directory contains a complete Lean 4 formalization of all definitions, lemmas, propositions, theorems, corollaries, and explicit counterexamples in *Compositional Boundaries for Density Fusion* (`arXiv:2606.05871v2`, Sections 2–5 and Appendix A). All declarations reside inside `namespace Papers.arxiv_2606_05871` and are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

- [`Papers/arxiv_2606_05871.lean`](Papers/arxiv_2606_05871/): Top-level umbrella module re-exporting all eight submodules.
- [`Papers/arxiv_2606_05871/Defs.lean`](Papers/arxiv_2606_05871/Defs.lean): Binary aggregation trees (`AggTree`), extended weighted density states $\widehat{\mathcal{P}} = (\mathbb{R}_{>0} \times \mathcal{P}) \cup \{\mathbf{e}\}$ (`WeightedState`), mixture segments $[p, q]_t$ (`segment`), probability density predicates (`IsPDF`, `IsPosPDF`), density-weighted measures (`densityMeasure`), segment balancing (`IsSegmentBalancing`), normalized weighted linear pooling $\oplus$ (`linearPoolOp`), additive coordinate representation $\eta$ (`linearPoolRep`), and transformed-weight pooling $\oplus_g$ (`transformedPoolOp`).
- [`Papers/arxiv_2606_05871/SegmentBalance.lean`](Papers/arxiv_2606_05871/SegmentBalance.lean):
  - `normDist`, `norm_segmentBalancing_iff`, `thm_norm_characterization_ne`, `thm_norm_characterization_eq`: norm-induced segment balancing (Theorem 2.1), proving uniqueness of $t^* = w_b / (w_a + w_b)$ for distinct endpoints and density uniqueness for coincident endpoints.
  - `sqNormDist`, `sqNorm_segmentBalancing_iff`: squared-norm segment balancing yielding $t^* = \sqrt{w_b} / (\sqrt{w_a} + \sqrt{w_b})$.
  - `linearPoolRep_op`, `commMonoid_weightedState`, `commMonoid_weightedState_convex`, `prop_monoid_tree_eval`, `prop_monoid_tree_eval_perm`: commutative monoid structure on $(\widehat{\mathcal{P}}, \oplus, \mathbf{e})$ and order-/parenthesization-invariant evaluation of binary aggregation trees (Proposition 1).
- [`Papers/arxiv_2606_05871/AlgebraicCharacterization.lean`](Papers/arxiv_2606_05871/AlgebraicCharacterization.lean):
  - `lem_cocycle_representation_exists`, `lem_cocycle_representation_unique`: existence and uniqueness up to a positive scalar factor of $m(a, b) = F(a) / F(a + b)$ for continuous $(0, 1)$-valued multiplicative cocycles (Lemma 1).
  - `cauchy_pos_continuous_linear`, `weightOnlyOp`, `thm_converse_of_witness`, `thm_converse`, `thm_converse_pdfClass`: uniqueness of $\alpha(w_a, w_b) = w_b / (w_a + w_b)$ for continuous weight-only segment rules with additive output weights that are commutative and associative on convex PDF classes with three affinely independent densities (Theorem 3.1).
  - `transformedPoolRep`, `commMonoid_transformedPoolOp`, `prop_effective_weight_tree_eval`, `prop_effective_weight_tree_eval_perm`, `sqrtOrderIso`, `prop_effective_weight_sqrt_tree_eval`: commutative monoid structure and finite tree formula for transformed-weight pooling $\oplus_g$, including $g(w) = \sqrt{w}$ (Proposition 2).
- [`Papers/arxiv_2606_05871/DivergenceBarriers.lean`](Papers/arxiv_2606_05871/DivergenceBarriers.lean):
  - `exists_segmentBalancing_of_continuous_div`: pairwise intermediate-value existence of an interior segment-balancing root $t^* \in (0, 1)$ for continuous divergences (Equation (13)).
  - `IsSmoothFDivergenceGen`, `toReal_fDiv_densityMeasure`, `qEps`, `pEpsSeg`, `exists_segmentBalancing_any_qEps`, `thm_f_local_square_root_exists`, `thm_f_local_square_root_tendsto`: existence of interior $D_f$-balancing roots for smooth $f$-divergences on local perturbations $q_\varepsilon = p + \varepsilon h$ and convergence $t_\varepsilon \to \sqrt{b} / (\sqrt{a} + \sqrt{b})$ as $\varepsilon \downarrow 0$ (Theorem 4.1).
- [`Papers/arxiv_2606_05871/DivergenceBarycenters.lean`](Papers/arxiv_2606_05871/DivergenceBarycenters.lean):
  - `TreeCoeffs`, `evalSqrtTree`, `evalPertTree`, `IsValidTreeBalance`, `cor_sqrt_first_order_exists`, `cor_sqrt_first_order_remainder`: bottom-up square-root propagated $D_f$-balancing along binary aggregation trees and tree-independence of the first-order perturbation term in $\|\cdot / p\|_{L^\infty(\mu)}$ (Corollary 1).
  - `weightedBaryPert`, `baryQuadObj`, `prop_global_barycenter_local_expansion`, `prop_global_barycenter_local_minimizer`: second-order expansion of the weighted $f$-divergence barycenter objective and uniqueness of its linear minimizer $\bar{h} = (\sum_i w_i)^{-1} \sum_i w_i h_i$ (Proposition 3).
  - `cor_f_incompatibility_of_normalized`, `cor_f_incompatibility_of_coeff_rule`, `cor_f_incompatibility_of_pdfClass_monoid`: incompatibility of continuous weight-only commutative/associative segment rules with smooth $f$-divergence segment balancing (Corollary 2).
- [`Papers/arxiv_2606_05871/BernoulliKLWitness.lean`](Papers/arxiv_2606_05871/BernoulliKLWitness.lean):
  - `bernoulliMeasure`, `toReal_klDiv_bernoulli`, `klBalanceFun`, `hasDerivAt_klBalanceFun`, `existsUnique_klBalanceFun_eq_zero`, `ex_kl_nonassociative`: exact Bernoulli Kullback–Leibler balancing derivative and four-step non-associativity witness on $(1, p_{0.1})$, $(1, p_{0.6})$, and $(1, p_{0.9})$ (Example 1).
- [`Papers/arxiv_2606_05871/GaussianMixtures.lean`](Papers/arxiv_2606_05871/GaussianMixtures.lean):
  - `GaussianComponent`, `GaussianParam`, `GaussianMixture`, `GaussianMixture.isPDF`, `fuseGaussianMixtures`, `prop_gmm_exact_closure`: finite Gaussian mixtures on $\mathbb{R}^d$ and exact closure under normalized weighted linear fusion (Proposition 4).
  - `GaussianComponentMeasure`, `totalMass`, `weightedGMMToMeasure`, `thm_compression_congruence`, `thm_compression_congruence_gmm`, `idCompression_safe`, `mapDomainCompression_safe`: equivalence between tree-invariant stepwise compression, incremental compatibility $C(C(M) + N) = C(M + N)$, and additive monoid congruence (Theorem 5.1), with verification of identity and fixed-dictionary compression.
  - `top1Prune`, `ex_gmm_pruning_nonassociative`: non-associativity of top-1 component pruning with smaller-mean tie-breaking on $(1, \mathcal{N}(0, 1))$, $(1, \mathcal{N}(1, 1))$, and $(1, \mathcal{N}(2, 1))$ (Example 2).
- [`Papers/arxiv_2606_05871/GaussianMomentCompression.lean`](Papers/arxiv_2606_05871/GaussianMomentCompression.lean):
  - `vecOuter`, `firstMoment`, `secondRawMoment`, `momentMean`, `momentCov`, `momentMatchedCov_posDef`, `momentCompression`, `momentCompression_safe`: positive definiteness of moment-matched covariances and congruence safety of moment compression to a single Gaussian (Section 5).
