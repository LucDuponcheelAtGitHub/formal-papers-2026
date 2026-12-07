# Tight Stochastic Condition-Number Dependence in Nonconvex-Strongly-Concave Minimax Optimization

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Tight Stochastic Condition-Number Dependence in Nonconvex-Strongly-Concave Minimax Optimization*
- **Author(s)**: Qihao Zhou
- **Copyright**: Copyright © 2026 Qihao Zhou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.30877 (`arXiv:2609.30877v1`, submitted `2026-09-25`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete Lean 4 formalization of Qihao Zhou's preprint *"Tight Stochastic Condition-Number Dependence in Nonconvex-Strongly-Concave Minimax Optimization"* (`arXiv:2609.30877`, initial version submitted `2026-09-25`). Every definition, lemma, proposition, theorem, and corollary in the compiled LaTeX source (Sections 2–5 and Appendices A–F)—including self-contained proofs of the deterministic lower bound of Li, Tian, Zhang, and Jadbabaie (2021, Theorem 1) and the SAPD+ upper bound of Zhang, Yang, Wang, and Zhang (2022/2024, `arXiv:2205.15084v4`, Theorems 1 and 3)—is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2609_30877`.

## Paper-to-Module Mapping

| Paper Section / Appendix | Key Source Items | Lean Module(s) |
|:--- |:--- |:--- |
| Section 2.1, 2.3 | Minimax problem $\min_{x \in \mathbb{R}^{d_x}} \max_{y \in \mathcal{Y}} f(x, y)$, Assumptions 1–4 (`\label{asm:domain}`–`\label{asm:gap}`), function classes $\mathcal{F}(L, \mu, \Delta)$ and $\mathcal{M}(L, \mu, G)$, initial primal-dual gap $G_0$, Danskin's theorem, weak convexity of $\Phi$, Moreau envelope $\Phi_{1/(2L)}$ | [`ProblemClass.lean`](Papers/arxiv_2609_30877/ProblemClass.lean) |
| Section 2.2 | Stochastic first-order oracle, zero-respecting algorithms, expected stationarity criteria, worst-case complexities $\mathfrak{N}_{\mathrm{env}}$ and $\mathfrak{N}$, instance-pair complexity $N_*(f, \mathcal{O}; \varepsilon)$, and non-vacuity witnesses | [`OracleModel.lean`](Papers/arxiv_2609_30877/OracleModel.lean) |
| Section 3, Section 5, Appendix E | Combined lower bound, gradient comparison, tight stochastic complexity of SAPD+, controlled-cross-derivative class $\mathcal{C}(L, \mu, G)$ tightness, and primal-gap vs. primal-dual gap separation | [`GradientComparisonAndTightness.lean`](Papers/arxiv_2609_30877/GradientComparisonAndTightness.lean) |
| Section 3 | Deterministic tridiagonal zero-chain objective and deterministic lower bound $\Omega(\sqrt{\kappa} L \Delta \varepsilon^{-2})$ over $\mathcal{F}(L, \mu, \Delta)$ | [`TridiagonalChain.lean`](Papers/arxiv_2609_30877/TridiagonalChain.lean), [`DetChainInstance.lean`](Papers/arxiv_2609_30877/DetChainInstance.lean), [`DetLowerBound.lean`](Papers/arxiv_2609_30877/DetLowerBound.lean) |
| Section 3, Section 4.1–4.2, Appendices A–B | Nonconvex zero-chain $F_T$, two-variable dual realization $f(x, y)$, joint smoothness, strong concavity, cross-derivative bound $\Vert\nabla^2_{xy} f\Vert \le \sqrt{\mu L}$, and membership in $\mathcal{F}(L, \mu, \Delta)$, $\mathcal{M}(L, \mu, 1.14\Delta)$, and $\mathcal{C}(L, \mu, 1.14\Delta)$ | [`ChainFunctions.lean`](Papers/arxiv_2609_30877/ChainFunctions.lean), [`DualChainInstance.lean`](Papers/arxiv_2609_30877/DualChainInstance.lean) |
| Section 3, Section 4.3–4.4, Appendix C | Bernoulli concealment oracle, dual probability zero-chain invariant, and stochastic primal-gradient lower bound | [`StochLowerBound.lean`](Papers/arxiv_2609_30877/StochLowerBound.lean) |
| Section 5.2, Appendix D | Zero-respecting SAPD+ implementation with uniformly selected outer iterate, inner/outer Lyapunov telescoping, and upper bound $O(\kappa \max\{1, \sigma^2/\varepsilon^2\}(1 + LG/\varepsilon^2))$ | [`SapdPlusAlg.lean`](Papers/arxiv_2609_30877/SapdPlusAlg.lean), [`SapdInnerLyapunov.lean`](Papers/arxiv_2609_30877/SapdInnerLyapunov.lean), [`SapdPlusUpperBound.lean`](Papers/arxiv_2609_30877/SapdPlusUpperBound.lean) |
| Appendix F | Terminal stationary point, zero-respecting coordinate-discovery procedure, and tight instance-pair complexity $N_*(f, \mathcal{O}; \varepsilon) = \Theta(L\Delta/\varepsilon^2 + \kappa L\Delta\sigma^2/\varepsilon^4)$ | [`InstanceMatchingBound.lean`](Papers/arxiv_2609_30877/InstanceMatchingBound.lean) |
