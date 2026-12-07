# Dual-Anchor Acceleration Is Near-Optimal for Stochastic Monotone Root-Finding

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of **TaeHo Yoon and Nicolas Loizou**, *Dual-Anchor Acceleration Is Near-Optimal for Stochastic Monotone Root-Finding* (`arXiv:2609.36033`, September 28, 2026), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Dual-Anchor Acceleration Is Near-Optimal for Stochastic Monotone Root-Finding*
- **Author(s)**: TaeHo Yoon, Nicolas Loizou
- **Copyright**: Copyright © 2026 TaeHo Yoon, Nicolas Loizou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.36033 (`arXiv:2609.36033v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers every formal definition, assumption, condition, algorithm, theorem, lemma, and corollary in Sections 1–5 and Appendices A–B of `arXiv:2609.36033` on real Hilbert spaces (`EuclideanSpace ℝ (Fin d)` for Section 5 test instances, and arbitrary real Hilbert spaces `H` with `[CompleteSpace H] [SecondCountableTopology H] [BorelSpace H]` for general convergence theorems):

- **Fixed-point and cocoercive root-finding (`S-Dual-OHM`)**: `thm_fixed_point`, `cor_fixed_point`, `cor_fixed_point_norm`, `cocoercive_root_finding_bound`, `cocoercive_root_finding_complexity`, and asymptotic `IsBigO` bounds establishing $\mathcal{O}\bigl(LD / \varepsilon + (\sigma^2 / \varepsilon^2) \log^2(LD / \varepsilon)\bigr)$ oracle complexity.
- **Monotone and $L$-Lipschitz root-finding (`S-Dual-OHM` + approximate resolvents)**: outer analysis (`thm_outer_fixed_point`, `cor_outer_monotone`), inner damped Picard / streaming resolvent analysis (`idealResolvent_comparison`, `approxResolvent_satisfies_cond`, `approxResolventOracleCalls_le`), and optimized batch complexity (`cor_weighted`, `cor_weighted_norm`, `cor_weighted_complexity_isBigO`) establishing $\mathcal{O}\bigl((1 + LD / \varepsilon)\log(1 + LD / \varepsilon) + (\sigma^2 / \varepsilon^2)\log^2(1 + LD / \varepsilon)\bigr)$ oracle complexity.
- **Section 5 test problems with Gaussian oracles**: full construction and property proofs for the cyclic affine cocoercive operator (`exp1F`, $d = 1001$, $\sigma = 2$) and the Huber minimax saddle operator (`huberSaddle`, $2m = 1024$, $\delta = 0.01$, $\nu = 5 \times 10^{-5}$, $\sigma = 0.032$, including monotonicity, $1$-Lipschitzness, and non-cocoercivity separation), together with concrete instantiations of the main complexity theorems on product Gaussian probability spaces.

Empirical hyperparameter grid searches and benchmark plots in Section 5 and Appendix C are numerical experiments outside formal theorem scope.

## Module Structure

| Module | Paper Section(s) | Key Contents |
|:--- |:--- |:--- |
| [`Papers/arxiv_2609_36033.lean`](Papers/arxiv_2609_36033/) | All | Public umbrella exporting all paper modules |
| [`Defs.lean`](Papers/arxiv_2609_36033/Defs.lean) | §§2–4 | `aCoeff`, `sNormSum`, `dualOHM`, `sDualOHM`, `IsStochasticOracle`, `IsStochasticFixedPointOracle`, `IsRandomOperatorCond`, `IsGenRandomOperatorCond`, `cocoerciveBatchSchedule`, `monotoneBatchSchedule`, `approxResolvent`, `approxResolventOracleCalls` |
| [`DualOHMIdentity.lean`](Papers/arxiv_2609_36033/DualOHMIdentity.lean) | Appendix A.1 | `potentialU`, `quadQ`, `dualOHM_terminal_identity`, `dualOHM_residual_comparison_pointwise`, `dualOHM_unroll` |
| [`IdealResolvent.lean`](Papers/arxiv_2609_36033/IdealResolvent.lean) | §4.2, Appendix B.1–B.2 | `IsSamplewiseMonotoneLipschitz`, `mean_monotone_lipschitz_of_samplewise`, `lem_simple_resolvent_bound`, `lem_resolvent`, `idealResolvent_nonexpansive`, `idealResolvent_comparison` |
| [`ResolventApprox.lean`](Papers/arxiv_2609_36033/ResolventApprox.lean) | §4.2, Appendix B.2 | `approxResolventStep_dist_resolvent_le`, `approx_vs_ideal_l2`, `approxResolvent_satisfies_cond`, `sum_inv_log_add_two_le`, `approxResolventOracleCalls_le` |
| [`OuterCoupling.lean`](Papers/arxiv_2609_36033/OuterCoupling.lean) | Appendix A.2 | `iterate_moment_bound_exp`, `meanMap`, `centered_variance_le`, `meanMap_pointwise_le`, `copyMap`, `copySigma`, `isGenRandomOperatorCond_copyMap` |
| [`OuterConvergence.lean`](Papers/arxiv_2609_36033/OuterConvergence.lean) | Appendix A.2 | `replacement_iterates_bound` |
| [`OuterTheorem.lean`](Papers/arxiv_2609_36033/OuterTheorem.lean) | §§3–4, Appendix A.2–A.3 | `replacement_terminal_bound`, `fixed_point_covariance_bound`, `thm_outer_fixed_point`, `thm_fixed_point`, `cor_outer_monotone` |
| [`Cocoercive.lean`](Papers/arxiv_2609_36033/Cocoercive.lean) | §3, §5 Exp. 1 | `miniBatch_satisfies_cond`, `cor_fixed_point`, `IsCocoerciveInExpectation`, `cocoercive_root_finding_complexity`, `exp1F`, `exp1_root_finding_complexity` |
| [`MonotoneComplexity.lean`](Papers/arxiv_2609_36033/MonotoneComplexity.lean) | §4.3, Appendix B.3, §5 Exp. 2 | `sum_inv_mul_sqrt_log_le`, `totalOracleCalls_le`, `monotoneBatchSchedule_variance_le`, `cor_weighted`, `cor_weighted_norm`, `cor_weighted_complexity_isBigO`, `huberSaddle`, `huberSaddle_not_isCocoercive`, `exp2_cor_weighted` |
