# Reachability-Augmented Dual Dynamic Programming for Optimal Path Parameterization (`arXiv:2605.19089v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yunan Wang, Jizhou Yan, Chuxiong Hu, and Zeyang Li, *Reachability-Augmented Dual Dynamic Programming for Optimal Path Parameterization* (`arXiv:2605.19089v2`, `2026-10-30`), exported strictly inside `namespace Papers.arxiv_2605_19089`.

## Source & Attribution

- **Title**: *Reachability-Augmented Dual Dynamic Programming for Optimal Path Parameterization*
- **Author(s)**: Yunan Wang, Jizhou Yan, Chuxiong Hu, Zeyang Li
- **Copyright**: Copyright © 2026 Yunan Wang, Jizhou Yan, Chuxiong Hu, Zeyang Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.19089 (`arXiv:2605.19089v2`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

The paper develops reachability-augmented dual dynamic programming (RDDP) for convex optimal path parameterization (COPP, Algorithms 1 and 2) and sequential convex programming / difference-of-convex (DC) iterations for general optimal path parameterization (GOPP, Algorithm 2). Every compiled mathematical definition, lemma, proposition, theorem, corollary, and Appendix A–B proof in `document.tex` (`arXiv:2605.19089v2`) is formalized with canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers, together with non-degenerate finite-horizon instantiations (`nondegenerateCopp2Program_joint`, `nondegenerateGopp3Program_joint`, `nondegenerateGopp3Program_inexact_joint`) and sharp boundary counterexamples.

## Module Structure & Source Correspondence

- [Papers/arxiv_2605_19089.lean](Papers/arxiv_2605_19089/): Public root re-export module importing all 14 submodules below.
- [Problem.lean](Papers/arxiv_2605_19089/Problem.lean) (`document.tex`, Section 2, Eq. 1): Chain-of-integrator discrete dynamics (`chainIntegratorMatrix`, `chainIntegratorVec`, `chainIntegratorCLM`), `JointTrajSpace`, `OppProgram`, `IsCOPP`, `DcFun`, `DcSet`, `GoppProgram`, `IsGOPP`, backward reachable sets `\mathcal{B}_k`, admissible control sets `\mathcal{C}_k`, and optimal value functions `V_k^*`.
- [DomainClarke.lean](Papers/arxiv_2605_19089/DomainClarke.lean) (`document.tex`, Section 3.1.1): Domain-restricted Clarke generalized gradient `domainClarkeGradSubdiff` (Nguyen–Khanh Corollary 3.1), convexity, boundedness, supporting-hyperplane inequalities, and `[0, 1]` concrete witness.
- [BellmanReachability.lean](Papers/arxiv_2605_19089/BellmanReachability.lean) (`document.tex`, Section 3.1 & Appendix B, Eq. 7, `lemma:convexity_reachset_valfunc`): Forward propagation equivalence, parametric marginal infimal convexity, compactness and convexity of backward reachable sets, and the Bellman recursion for `V_k^*`.
- [ConvexityAndReachability.lean](Papers/arxiv_2605_19089/ConvexityAndReachability.lean) (`document.tex`, Section 3.1, `lemma:convexity_reachset_valfunc`): Minkowski–Weyl polytopic backward reachable sets under affine state/mixed constraints and `v2` polyhedral terminal set `TauCeti.IsConvexPolyhedron P.termSet`, plus closed-disk non-polytopic sharpness witness.
- [CoppLipschitz.lean](Papers/arxiv_2605_19089/CoppLipschitz.lean) (`document.tex`, Section 3.1.1 & Section 3.2, `prop:Lipschitz`, `prop:bound_of_value_function`): `RddpCutPass`, `IsClarkeCutPass`, `IsBoundedSubgradCutPass`, uniform global Lipschitz and convex-subgradient constants (`exists_uniform_lipschitz_subgrad`, `prop_lipschitz_rddp_v2`), and cut-value sandwich bounds (`prop_bound_of_value_function`).
- [GoppDcAndSlater.lean](Papers/arxiv_2605_19089/GoppDcAndSlater.lean) (`document.tex`, Sections 2.2 & 4, `def:slater`): Extra-state conservative modification `withExtraStateCon`, DC convexifications `convexifyAt` and `conservativeConvexifyAt`, canonical `Optimization.NonlinearProgram` embedding, refined Slater (`HasRefinedConvexifiedSlaterAt`), strong Slater, MFCQ, and LICQ bridges.
- [Opp2AndOpp3.lean](Papers/arxiv_2605_19089/Opp2AndOpp3.lean) (`document.tex`, Section 5.1.1): Forward and bidirectional reachable sets, COPP2 exact interval characterization, and global-optimality invariance under reachable-set restriction.
- [KinematicsAndExamples.lean](Papers/arxiv_2605_19089/KinematicsAndExamples.lean) (`document.tex`, Appendix A): Time-to-parameter kinematics (`\dot{s} > 0`), manipulator dynamics with asymmetric Coulomb and viscous friction (with non-convexity counterexample for nonzero viscous friction), smooth `C^1` DC axial jerk decompositions (`jerkUpperDcFun`, `jerkLowerDcFun`), and objective transformations (`J_time`, `J_thermal`, `J_variation`).
- [CoppConvergence.lean](Papers/arxiv_2605_19089/CoppConvergence.lean) (`document.tex`, Sections 3.1.2, 3.2 & 5.1.3, `thm:near_optimality_gap`, `thm:adrp_optimal`, `subsec:ardp_copp2`): Forward trial passes (`IsForwardTrialPass`), `ddpGap` gap bounds, full-limit `v2` convergence of RDDP gaps, trial costs, and global optima (`thm_adrp_optimal`, `thm_adrp_optimal_of_subgrad`), and bidirectional COPP2 convergence (`copp2_bidirectional_rddp_optimal`).
- [GoppConvergence.lean](Papers/arxiv_2605_19089/GoppConvergence.lean) (`document.tex`, Section 4, exact `ε_q ≡ 0` & Remark 3): Exact and conservative `ε_q ≡ 0` DC KKT convergence (`thm_kkt_exact_reachable_set`, `thm_kkt_approximate_*`), convex COPP specialization, and `q ≥ 1` monotonicity counterexample.
- [Copp3AndExamples.lean](Papers/arxiv_2605_19089/Copp3AndExamples.lean) (`document.tex`, Sections 5.1.2 & 5.2.1): COPP2 control-bound derivatives, general `HasLipschitzControlBounds` for affine COPP2, and COPP3 pre-projection / inner-approx / outer-approx polytope and residual triangle definitions.
- [Copp3LocalExactness.lean](Papers/arxiv_2605_19089/Copp3LocalExactness.lean) (`document.tex`, Sections 5.2.2–5.2.3): Ear-clipping triangle reduction, 1D/2D LP boundary traversal, curved-boundary impossibility counterexample, and COPP3 interior/one-step local exactness (`copp3_earClipping_polytope_local_exactness`, `copp3_interior_ray_merge_local_exactness`).
- [GoppInexactConvergence.lean](Papers/arxiv_2605_19089/GoppInexactConvergence.lean) (`document.tex`, Section 4, `alg:ardp_gopp`, `def:local_exactness`, `thm:general_KKT`, Remarks 1–3, `sub2sec:OPP3_feasible_KKT`): General inexact conservative DC sequences (`IsInexactConservativeDcSequence` with positive tolerances `{\varepsilon_q} \subset (0, \infty)`), `HasOneStepLocalExactness`, full `thm_general_KKT` (Parts 1–3), Remarks 1–3, COPP3 one-step bridge, and multi-dimensional affine `hasLipschitzControlBounds_of_polyhedral_affine`.
- [ConcreteInstances.lean](Papers/arxiv_2605_19089/ConcreteInstances.lean): Concrete `N = 2` joint-satisfiability witnesses for COPP2 (`nondegenerateCopp2Program_joint`, including `prop_lipschitz_rddp_v2` and full-limit convergence) and GOPP3 (`nondegenerateGopp3Program_joint`, plus `nondegenerateGopp3Program_inexact_joint` instantiating `thm_general_KKT` with strictly conservative stage constraints `x_{k,0} ≤ 3`, positive decreasing tolerances `ε_q = 1 / (q + 1)`, and `HasOneStepLocalExactness`).

## Verification

Verified in Lean 4 (`v4.36.0`) by `lake build`.

## Formalization Notes

None.
