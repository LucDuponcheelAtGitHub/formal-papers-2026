# Online Learning of Scale Parameters in Score-Driven Filters

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Online Learning of Scale Parameters in Score-Driven Filters*
- **Author(s)**: Fabrizio Lillo, Giulia Livieri, Gianluca Palmari
- **Copyright**: Copyright © 2026 Fabrizio Lillo, Giulia Livieri, Gianluca Palmari (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.09218 (`arXiv:2608.09218v4`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all theoretical definitions, assumptions, propositions, theorems, corollaries, analytical examples, remarks, and Appendix A–B derivations in `arXiv:2608.09218v4`:

- **Theoretical core (Sections 2–5 & Appendix A)**: Conditional gain policies, reachable sets, positive-scaling invariance, conditional Kullback–Leibler representation (`prop::kl_representation`), pathwise score pullback (`eq::gradientlogloss`), dominated conditional differentiation (`ass::local_condition`, `ass::global_condition`), post-observation and pre-score gain-gradient identities (`prop::proposition_1`, `cor::corollary_1`), Gaussian location and Kalman-gain equivalences (`ex::example`, `rem::kalman`), componentwise $C^1$ link potentials and diagonal Hessians (`ass::link`, `eq::phi_g`, `eq::Hessian`), discounted link recursion as two-centre mirror descent (`prop::discounted_md`), $C^2$ Taylor local mobility bounds, recovery of accelerating GAS (`rem::agas`), concrete bounded links (`logistic`, `cloglog`, `revCloglog`), interior box localization $\mathcal{A}_\varepsilon$ and clipping = Bregman projection (`rem::geometry_constants`), state-to-gain convexity transfer (`prop::convexity_transfer`, `rem::convexity_scope`), measurable oracle selection and excess-risk decomposition (`eq:benchmark_decomposition_biom`), and pathwise/expected dynamic regret bounds for projected online mirror descent (`thm:dynamic_regret_biom`, `cor::corollary`) and discounted mirror descent (`thm:dynamic_regret_dmd`, `cor::dmd_sqrt`, `cor::dmd_coupled`).
- **Analytical equations in Sections 6 & Appendix B**: Mobility-weighted pilot path criterion (`app::protocol`), gain-location reparameterization and QLIKE/lognormal variance forecast optimality (`app::estimation`), piecewise regime schedules and Kalman Riccati covariance inversion (`eq::schedule`, `eq::exp1_qfromalpha`), bivariate weighted quadratic loss scaling and completing-the-square reduction (`subsec::two`, `app::bivariate`), exponential-family natural-parameter convexity, and concrete multivariate non-vacuity witnesses. Monte Carlo simulation tables and empirical equity/FX panel evaluations in Sections 6–7 are empirical experiments outside the formal theorem scope.

## Section-to-Module Map

| Paper Section / Appendix | Source Labels | Lean Module (`Papers.arxiv_2608_09218.*`) |
|:--- |:--- |:--- |
| Section 2 & Appendix A.1 | `def::gain_policy`, `prop::kl_representation` | `ConditionalGain` |
| Section 3.1 (Pathwise pullback & kernels) | `eq:counterfactual_next_score`, `eq::gradientlogloss` | `ScorePullback` |
| Section 3.1 & Appendix A.2 (Differentiation) | `ass::local_condition`, `ass::global_condition` | `ScoreCondDiff` |
| Section 3.1 & Appendix A.2 (Gradients) | `prop::proposition_1`, `cor::corollary_1` | `ScoreGradient` |
| Section 3.2 | `ex::example`, `eq::equation_2`, `eq::scoringruleexpected2`, `rem::kalman` | `GaussianExamples` |
| Section 4 & Appendix A.3 | `ass::link`, `eq::phi_g`, `eq::Hessian`, `prop::discounted_md`, `rem::agas` | `MirrorGeometry` |
| Section 4, Section 5.3 & Appendix B.1 | `rem::geometry_constants`, `app::protocol` | `LinkSpecializations` |
| Section 5.1 & Appendix A.4 | `prop::convexity_transfer`, `rem::convexity_scope` | `ConvexityTransfer` |
| Section 5.2 | `eq::unpredictableGain`, `eq:benchmark_decomposition_biom`, `eq::Omega`, `eq::bregmanincrements` | `OracleAndBregmanGeometry` |
| Section 5.3 & Appendix A.4 (Projected OMD) | `thm:dynamic_regret_biom`, `eq:dynamic_regret_sqrt_stepsize`, `cor::corollary` | `DynamicRegretOMD` |
| Section 5.3 & Appendix A.4 (Discounted MD) | `thm:dynamic_regret_dmd`, `cor::dmd_sqrt`, `cor::dmd_coupled` | `DynamicRegretDMD` |
| Sections 5.1, 6 & Appendix B.1–B.4 | `eq::schedule`, `eq::exp1_qfromalpha`, `app::protocol`, `app::estimation`, `app::bivariate` | `ApplicationsAndWitnesses` |
| Top-level umbrella export | All declarations | `Papers/arxiv_2608_09218.lean` |
