# Intrinsic Decentralized Stochastic Riemannian Optimization on Manifolds with Bounded Sectional Curvature (`arXiv:2603.17096v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the Decentralized Riemannian Diffusion (DRD) algorithm with diminishing step sizes and its non-asymptotic consensus and global optimality convergence rates on complete Riemannian manifolds with bounded sectional curvature, following Duc Toan Nguyen and César A. Uribe (`arXiv:2603.17096v1`).

## Source & Attribution

- **Title**: *Intrinsic Decentralized Stochastic Riemannian Optimization on Manifolds with Bounded Sectional Curvature*
- **Author(s)**: Duc Toan Nguyen, César A. Uribe
- **Copyright**: Copyright © 2026 Duc Toan Nguyen, César A. Uribe (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.17096 (`arXiv:2603.17096v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from `main.tex` (`arXiv:2603.17096v1`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every mathematical definition, lemma, proposition, and theorem in Sections 1–3 of `main.tex` (`arXiv:2603.17096v1`)—including the cited comparison-geometry results (`Lemma 1`, `Lemma 2`), network spectral gap (`Assumption 1`), Lipschitz regularity (`Assumption 3`), constrained Fréchet mean existence and stationarity (`Remark 1`), step well-definedness (`Lemma 3`), Fréchet variance equivalence (`Lemma 4(i)–(ii)`), consensus variance contraction (`Proposition 5`), the $\mathcal{O}(1/t)$ stochastic consensus rate (`Theorem 1`), and the $\mathcal{O}((1 + \log T)/\sqrt{T})$ ergodic global optimality gap rate (`Theorem 2`)—is completely proved with zero `sorry`s and zero external `megatheorem` axioms under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Section 4 (`Numerical Analysis`, `main.tex:756–819`) reports empirical simulation experiments for distributed PCA on Grassmann manifolds and contains no mathematical theorems.

## Module Structure

* [`Papers/arxiv_2603_17096.lean`](Papers/arxiv_2603_17096/): Top-level re-export module for `Papers.arxiv_2603_17096`.
* [`Papers/arxiv_2603_17096/Defs.lean`](Papers/arxiv_2603_17096/Defs.lean): Canonical Riemannian domain and normal-ball definitions (`injRadiusOn`, `normalRadius`, `normalBall`, `logMap`), geodesic convexity (`IsGeodesicallyConvexSet`, `IsGeodesicallyConvexOn`), constrained Fréchet mean and variance (`frechetObjective`, `IsConstrainedFrechetMean`, `frechetVariance`), Assumptions 1–4 (`IsConnectedDoublyStochasticNetwork`, `BoundedCurvatureDomain`, `HasBoundedRiemannianGradient`, `DRDStochasticRun`), step-size and contraction parameters (`initialStepSize`, `stepSize`, `consensusStepSize`, `xiParam`, `cXiParam`, `bParam`, `rho1Param`, `rho2Param`, `globalObjective`), and DRD updates (`gradientStep`, `consensusStep`).
* [`Papers/arxiv_2603_17096/Deterministic.lean`](Papers/arxiv_2603_17096/Deterministic.lean): Parameter positivity/contraction lemmas, hinged laws of cosines (`hinged_cosine_law_upper`, `hinged_cosine_law_lower`), Riemannian logarithm distortion bounds (`dist_le_logDistortion_norm_sub_logMap`, `norm_sub_logMap_le_logDistortion_dist`), Lipschitz regularity from bounded gradients (`lipschitzOn_of_hasBoundedRiemannianGradient`), constrained Fréchet mean stationarity and existence (`sum_logMap_eq_zero_of_isConstrainedFrechetMean`, `exists_isConstrainedFrechetMean_of_isClosed`), step well-definedness (`norm_gradientStep_vec_le_diam`, `gradientStep_vec_mem_normalBall`, `norm_consensusStep_vec_le_mul_diam`, `consensusStep_vec_mem_normalBall`), network spectral gap (`singularValue_one_lt_one_of_network`), Fréchet variance comparison (`weighted_pairwise_dist_sq_le_four_mul_frechetVariance`, `frechetVariance_le_weighted_pairwise_dist_sq`), consensus contraction (`sum_dist_sq_consensusStep_le`, `frechetVariance_consensusStep_le`), and harmonic/recurrence bounds (`sum_inv_Icc_le_one_add_log`, `sqrt_le_sum_inv_sqrt_Icc`, `unroll_consensus_recurrence`).
* [`Papers/arxiv_2603_17096/StochasticConvergence.lean`](Papers/arxiv_2603_17096/StochasticConvergence.lean): One-step stochastic gradient bounds (`expected_dist_sq_gradientStep_le`, `expected_dist_sq_frechetMean_gradientStep_le`), `stochastic_consensus_bound` (Theorem 1), one-step optimality descent and consensus Lyapunov non-increase (`gradientStep_optimality_descent`, `consensusStep_lyapunov_nonincrease`), `ergodic_iterate_optimality_gap_le`, and `ergodic_global_optimality_gap_bound` (Theorem 2).
* [`Papers/arxiv_2603_17096/Witnesses.lean`](Papers/arxiv_2603_17096/Witnesses.lean): Non-vacuity witnesses establishing joint satisfiability of all hypotheses of Theorems 1 and 2 on a 3-agent stochastic DRD run over `EuclideanSpace ℝ (Fin 2)` (`euclideanSpace_drd_joint_witness`) and strict curvature-constant departure in the bilateral curved regime `K_min = -1 < 0 < 1 = K_max` (`curved_drd_parameters_witness`).

Supporting paper-independent Riemannian comparison geometry and spectral matrix theory modules in `PaperLib`:
* `PaperLib.LinearAlgebra.Matrix.MixingSpectralGap`
* `PaperLib.Geometry.Riemannian.UpperHessianComparison`
* `PaperLib.Geometry.Riemannian.HingedCosineLaw`
* `PaperLib.Geometry.Riemannian.FrechetStationarity`

## Correspondence with `main.tex`

| Paper Item (`arXiv:2603.17096v1`) | Lean Declaration(s) |
|:--- |:--- |
| Updates (1a)–(1b) (`eqn:gradient-step`, `eqn:consensus-step`, `main.tex:254–260`) | `gradientStep`, `consensusStep` |
| Definition 1 (`main.tex:263–265`, geodesic convexity) | `IsGeodesicallyConvexSet`, `IsGeodesicallyConvexOn` |
| Definition 2 (`main.tex:268–271`, Fréchet mean & variance) | `frechetObjective`, `IsConstrainedFrechetMean`, `frechetVariance` |
| Assumption 1 (`assum:Network-topology`, `main.tex:273–278`) | `IsConnectedDoublyStochasticNetwork`, `singularValue_one_lt_one_of_network` |
| Assumption 2 (`assum:manifold`, `main.tex:280–288`) | `BoundedCurvatureDomain` |
| Remark 1 (`rem:Frechet-mean-exist`, `main.tex:290–292`) | `exists_isConstrainedFrechetMean_of_isClosed`, `sum_logMap_eq_zero_of_isConstrainedFrechetMean` |
| Assumption 3 (`assum:bounded-grad`, `main.tex:294–297`) | `HasBoundedRiemannianGradient`, `lipschitzOn_of_hasBoundedRiemannianGradient` |
| Assumption 4 (`assum:unbiased-estimator`, `main.tex:299–306`) | `DRDStochasticRun` |
| Theorem 1 (`thm:stochastic-consensus`, `main.tex:308–319`) | `expected_dist_sq_gradientStep_le`, `expected_dist_sq_frechetMean_gradientStep_le`, `stochastic_consensus_bound` |
| Theorem 2 (`thm:function-error`, `main.tex:326–342`) | `gradientStep_optimality_descent`, `consensusStep_lyapunov_nonincrease`, `ergodic_iterate_optimality_gap_le`, `ergodic_global_optimality_gap_bound` |
| Lemma 1 (`lemma:cosine-law`, `main.tex:356–364`) | `hinged_cosine_law_upper`, `hinged_cosine_law_lower` |
| Lemma 2 (`lemma:bound-diff-log`, `main.tex:366–372`) | `dist_le_logDistortion_norm_sub_logMap`, `norm_sub_logMap_le_logDistortion_dist` |
| Lemma 3 (`lemma:stay-in-X`, `main.tex:374–404`) | `norm_gradientStep_vec_le_diam`, `gradientStep_vec_mem_normalBall`, `norm_consensusStep_vec_le_mul_diam`, `consensusStep_vec_mem_normalBall`, `logMap_gradientStep`, `logMap_consensusStep` |
| Lemma 4(i)–(ii) (`lemma:y_variance`, `main.tex:408–441`) | `weighted_pairwise_dist_sq_le_four_mul_frechetVariance`, `frechetVariance_le_weighted_pairwise_dist_sq` |
| Proposition 5 (`prop:var_x_var_y_alg_1`, `main.tex:443–447`) | `sum_dist_sq_consensusStep_le`, `frechetVariance_consensusStep_le` |
