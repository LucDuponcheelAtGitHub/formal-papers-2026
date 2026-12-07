# Formalization of *An Accelerated Proximal Bundle Method with Momentum* (`arXiv:2604.00569v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

None.

All mathematical statements, hypotheses, and proofs in `root.tex` (`arXiv:2604.00569v1`) hold as stated under the paper's standing assumptions. (Minor typographical slips in intermediate expressions — writing $a_i^T + b_i$ in prose below Eq. (10) on line 266 and writing $y^k$ in the intermediate display for $\hat{f}^{k+1}(x)$ in Appendix A on line 441 — do not affect any lemma, theorem, or corollary statement.)

## Source & Attribution

- **Title**: *An Accelerated Proximal Bundle Method with Momentum*
- **Author(s)**: Zhuoqing Zheng, Junshan Yin, Shaofu Yang, Xuyang Wu
- **Copyright**: Copyright © 2026 Zhuoqing Zheng, Junshan Yin, Shaofu Yang, Xuyang Wu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.00569 (`arXiv:2604.00569v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all mathematical definitions, assumptions, algorithmic recurrences, duality results, and convergence theorems in Zhuoqing Zheng, Junshan Yin, Shaofu Yang, and Xuyang Wu, *An Accelerated Proximal Bundle Method with Momentum* (`arXiv:2604.00569v1`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on `EuclideanSpace ℝ (Fin n)`.

- **Scope note**: All numbered assumptions, lemmas, propositions, theorems, corollaries, and proofs in Sections I–III and Appendices A–C (along with the least-squares objective and Lipschitz constant $L = \|E\|^2 / N$ in Section IV) are formalized and proved under standard Lean axioms. The numerical experiment plots in Section IV (Figures 2–3 comparing empirical iteration curves of GD, PBM, AGD, APBM, and a fixed-restart heuristic on random $800 \times 800$ least-squares instances) are empirical simulations rather than mathematical claims and are outside the theorem scope.

## Module Map

- [`Papers/arxiv_2604_00569.lean`](Papers/arxiv_2604_00569/): Umbrella module re-exporting all submodules under `Papers.arxiv_2604_00569`.
- [`Papers/arxiv_2604_00569/AlgorithmModels.lean`](Papers/arxiv_2604_00569/AlgorithmModels.lean): Euclidean $L$-smoothness (`IsLSmooth`) and $\mu$-strong convexity (`IsStronglyConvexGrad`), proximal bundle subproblem objectives (`proxBundleObj`, `proxStepObj`), constructive proximal bundle operators (`proxBundleStep`, `pbmStep`), Nesterov momentum sequence $t_k$ (`apbmMomentum`), AGD and APBM trajectory predicates (`IsAGDSeq`, `IsAPBMSeq`), and equivalence of APBM under the first-order Taylor model with AGD (`isAPBMSeq_firstOrderTaylor_iff_isAGDSeq`).
- [`Papers/arxiv_2604_00569/BundleModels.lean`](Papers/arxiv_2604_00569/BundleModels.lean): Bundle surrogate model admissibility (`IsBundleModel`, Assumption 1), the four candidate model families from Section II-B (`polyakModel`, `cuttingPlaneModel`, `polyakCuttingPlaneModel`, `twoCutStep` / `IsTwoCutModelSeq`), proofs that all four satisfy Assumption 1 (Lemma 1 and Appendix A), and constructive APBM trajectories for each model.
- [`Papers/arxiv_2604_00569/SubproblemDuality.lean`](Papers/arxiv_2604_00569/SubproblemDuality.lean): Piecewise-linear primal subproblem (`subproblemPrimalObj`), epigraph quadratic program reformulation (`IsEpigraphQPFeasible`, `epigraphQPObj`, `epigraphQP_optimal_iff_subproblemPrimal`), simplex dual quadratic program (`euclideanSimplex`, `subproblemDualObj`), dual gradient $\nabla q(\lambda) = A x_\lambda + b$ (`gradient_subproblemDualObj`), weak and strong duality with unique primal recovery $x^{\mathrm{opt}} = y^k - \frac{1}{L} A^T \lambda^{\mathrm{opt}}$ (`primalFromDual_isMinOn_and_strong_duality`, Section II-C), and a concrete two-cut interior-optimum example.
- [`Papers/arxiv_2604_00569/ConvergenceAnalysis.lean`](Papers/arxiv_2604_00569/ConvergenceAnalysis.lean): Standing problem assumptions (`IsAPBMProblem`, Assumption 2), step-wise three-point descent inequalities and Lyapunov potential telescoping (`apbmPotential`, Appendix B), the $O(1/t_k^2)$ convergence bound (`apbm_sublinear_tk`, Theorem 1), linear growth $t_k \ge (k+1)/2$ (`apbm_momentum_lower_bound`, Lemma 2), the $O(1/k^2)$ convergence bound for all $k \ge 0$ (`apbm_convergence_rate`, Corollary 1 and Appendix C), end-to-end $O(1/k^2)$ guarantees for all four candidate bundle models, and the Section IV least-squares problem (`leastSquaresObj`) with Lipschitz constant $L = \|E\|^2 / N$.
