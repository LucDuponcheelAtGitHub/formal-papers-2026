# CADMM-Prox: A Bi-level Consensus ADMM for Non-smooth Non-convex Distributed Consensus Optimization (`arXiv:2607.17495`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

1. **Modulus symbol in Equation (1) (`\label{eq:semi-convex}`, `arxiv_version.tex:215-229`)**:
   In Section II.A, Equation (1) defines an $\alpha$-semi-convex function $f : \mathbb{R}^n \to \mathbb{R}$ via the subgradient inequality
   $$f(\xi) + d^\top(\zeta - \xi) \le f(\zeta) + \frac{\gamma}{2}\|\xi - \zeta\|^2,$$
   writing $\frac{\gamma}{2}$ in place of $\frac{\alpha}{2}$ before introducing the regularization parameter $\gamma > \alpha$ in Equation (2). Immediately below Equation (1) (`arxiv_version.tex:219-229`), the text specifies that $\alpha > 0$ is the semi-convexity constant of $f$ and concludes that $F^z(x) = f(x) + \frac{\gamma}{2}\|x - z\|^2$ is $(\gamma - \alpha)$-strongly convex for $\gamma > \alpha$. If Equation (1) held only with modulus $\frac{\gamma}{2}$ rather than $\frac{\alpha}{2}$ (for example $f(x) = -\frac{\gamma}{2}\|x\|^2$ on $\mathbb{R}$ with $0 < \alpha < \gamma$), then $F^0(x) = 0$ would fail to be $(\gamma - \alpha)$-strongly convex (`not_strongConvexOn_proxRegFun_of_gamma_modulus` in `Papers/arxiv_2607_17495/Defs.lean`). The formalization uses the intended modulus $\frac{\alpha}{2}$ (`NonsmoothOptimization.IsWeaklyConvex α f`).

## Source & Attribution

- **Title**: *CADMM-Prox: A Bi-level Consensus ADMM for Non-smooth Non-convex Distributed Consensus Optimization*
- **Author(s)**: Xu Du, Shuting Wu, Karl H. Johansson, Apostolos I. Rikos
- **Copyright**: Copyright © 2026 Xu Du, Shuting Wu, Karl H. Johansson, Apostolos I. Rikos (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.17495 (`arXiv:2607.17495v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers the definitions, standing assumptions, algorithm specification, convergence analysis, and distributed phase retrieval formulation of `arXiv:2607.17495` (`arxiv_version.tex`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Problem Formulation & Proximal Surrogate** (`Papers.arxiv_2607_17495.Defs`): $\alpha$-semi-convexity via `NonsmoothOptimization.IsWeaklyConvex`, quadratic proximal regularization $F^z(x) = f(x) + \frac{\gamma}{2}\|x - z\|^2$, $(\gamma - \alpha)$-strong convexity and strict convexity of $F^z$, distributed consensus problem **P1**, strongly convex surrogate **P2**, global merit function $\Phi(z, y) = \sum_{i \in \mathcal{V}} F_i^z(y)$, augmented Lagrangian $\mathcal{L}(x, y, \lambda)$, standing assumptions (`Assumptions`, Assumption 1), and unique surrogate minimizer $y^*(z)$.
- **Inner Consensus ADMM Convergence & $O(1/t)$ Rate** (`Papers.arxiv_2607_17495.ConsensusADMM`): Consensus ADMM primal/global/dual updates, KKT saddle-point strong duality for **P2**, quadratic Lyapunov Fejér monotonicity, global convergence of inner primal and global iterates to $y^*(z)$, $O(1/T)$ sublinear ergodic residual convergence (Lemma 1), and finite-time triggering of $\Phi(z, y^{[t+1]}) < \Phi(z, z)$ whenever $z \ne y^*(z)$.
- **Descent Lemma & Global Convergence of CADMM-Prox** (`Papers.arxiv_2607_17495.Convergence`): Algorithm 1 outer transitions and constructive bi-level execution (`cadmmProxBilevelSeq`), strict diagonal merit decrease $\Phi(y^{[t+1]}, y^{[t+1]}) < \Phi(z^{[k]}, z^{[k]}) - \frac{\gamma N}{2}\|y^{[t+1]} - z^{[k]}\|^2$ (Lemma 2), square-summability of outer steps and $\lim_{k \to \infty} \|z^{[k+1]} - z^{[k]}\| = 0$ (Theorem 1), finite-time outer termination, and Clarke subgradient stationarity neighborhood bounds at convergence (Remark 2).
- **Distributed Phase Retrieval Application** (`Papers.arxiv_2607_17495.PhaseRetrieval`): local objective $f_i(x_i) = |(a_i^\top x_i)^2 - b_i|$, proof of $(2\max_i \|a_i\|^2)$-semi-convexity, verification of `Assumptions` under $\gamma = 3\max_i \|a_i\|^2$, and an explicit $N = 50, n = 5$ instance on `EuclideanSpace ℝ (Fin 5)`. Empirical numerical simulation plots (Figure 1) are outside the mathematical theorem scope.

## Module Map

- `Papers/arxiv_2607_17495.lean`: top-level umbrella module re-exporting all submodules.
- `Papers/arxiv_2607_17495/Defs.lean`: problem formulation, proximal regularization, standing assumptions, and surrogate minimizer.
- `Papers/arxiv_2607_17495/ConsensusADMM.lean`: inner Consensus ADMM updates, strong duality, Lyapunov Fejér descent, $O(1/T)$ ergodic rate, and finite-time stopping trigger (Lemma 1).
- `Papers/arxiv_2607_17495/Convergence.lean`: Algorithm 1 bi-level execution, descent lemma (Lemma 2), global convergence (Theorem 1), and stationarity neighborhood bounds (Remark 2).
- `Papers/arxiv_2607_17495/PhaseRetrieval.lean`: distributed phase retrieval semi-convexity proof, assumption verification, and $N = 50, n = 5$ instantiation.
