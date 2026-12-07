# RUNNs: Ritz–Uzawa Neural Networks for Solving Variational Problems

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical framework, spectral initialization, hybrid least-squares/Adam analysis, stochastic quadrature variance bounds, and one-dimensional weak and ultra-weak variational boundary value problems from *RUNNs: Ritz–Uzawa Neural Networks for Solving Variational Problems* (`arXiv:2603.12982v2`), verified entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

1. **Sign of the bilinear coupling term in the ultra-weak Uzawa step functional (Section 5.2, `main.tex`, line 884)**:
   - **Compiled statement**: In `arXiv:2603.12982v2`, Section 5.2 specifies the ultra-weak problem $-u'' = \delta'$ on $\Omega = (-1, 1)$ with trial space $\mathbb{U} = L^2(\Omega)$, test space $\mathbb{V} = H^1_0(\Omega) \cap H^2(\Omega)$, test-to-trial operator $B' v = -v''$ (`main.tex`, line 878), and duality pairing $\langle \delta', \phi \rangle := -\phi'(0)$ (`main.tex`, line 886). The ultra-weak Uzawa correction step functional (`main.tex`, line 884) is written as
     $$r^k = \arg\min_{r_\theta} \int_\Omega \left[ \frac{1}{2} (r_\theta''(x))^2 + u^k(x) r_\theta''(x) \right] dx + r_\theta'(0).$$
   - **Note**: Under $B' r = -r''$ and $b(u^k, r) = (u^k, B' r)_{L^2(\Omega)} = -\int_\Omega u^k(x) r''(x)\,dx$, the general ultra-weak Approach 1 (U1) functional $\frac{1}{2}\|B' r\|_{L^2(\Omega)}^2 + b(u^k, r) - \ell(r)$ from Section 2.5.3 (Equation (23), `main.tex`, line 374) evaluates to
     $$\int_\Omega \left[ \frac{1}{2} (r''(x))^2 - u^k(x) r''(x) \right] dx + r'(0),$$
     which has a minus sign (`- u^k(x) r''(x)`) rather than a plus sign (`+ u^k(x) r''(x)`).
   - **Counterexample**: In [`Papers/arxiv_2603_12982/UltraWeakPoissonProblem.lean`](Papers/arxiv_2603_12982/UltraWeakPoissonProblem.lean), `ultraWeakStepObjPrinted` models the printed Section 5.2 functional literally with `+ ⟪u_k, negSecondDerivOp r⟫_ℝ`. Completing the square shows
     $$\mathcal{J}_{\mathrm{printed}}(u_k; r) = \frac{1}{2}\|-r'' - (u_k + u^*)\|_{L^2(-1, 1)}^2 - \frac{1}{2}\|u_k + u^*\|_{L^2(-1, 1)}^2,$$
     whose unique global minimizer `ultraWeakStepMinPrinted` satisfies $-r'' = u_k + u^*$ rather than $u^* - u_k$. Initializing at the exact solution $u^0 = u^*$ gives $-r^0{}'' = 2 u^* \ne 0$ (`ultraWeakStepMinPrinted_exactSol_ne_zero`), produces $u^1 = u^0 - (r^0)'' = 3 u^* \ne u^*$ (`ultraWeakStepPrinted_update_exactSol`), and generates the diverging sequence $u^k = (2^{k+1} - 1) u^*$ (`not_tendsto_ultraWeakIterPrinted`).
   - **Resolution**: Replacing `+ u^k(x) r''(x)` by `- u^k(x) r''(x)` (`ultraWeakStepObj`) gives
     $$\mathcal{J}(u_k; r) = \frac{1}{2}\|-r'' - (u^* - u_k)\|_{L^2(-1, 1)}^2 - \frac{1}{2}\|u^* - u_k\|_{L^2(-1, 1)}^2,$$
     whose unique global minimizer `ultraWeakStepMin` satisfies $-r'' = u^* - u_k$ (`isLeast_ultraWeakStepObj`, `forall_ultraWeakStepObj_le_iff`, `add_negSecondDerivOp_ultraWeakStepMin`), restoring exact error recovery in one step.

## Source & Attribution

- **Title**: *RUNNs: Ritz–Uzawa Neural Networks for Solving Variational Problems*
- **Author(s)**: Pablo Herrera, Jamie M. Taylor, Carlos Uriarte, Ignacio Muga, David Pardo, Kristoffer G. van der Zee
- **Copyright**: Copyright © 2026 Pablo Herrera, Jamie M. Taylor, Carlos Uriarte, Ignacio Muga, David Pardo, Kristoffer G. van der Zee (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.12982 (`arXiv:2603.12982v2`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` constitute an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

- **Axioms**: Every declaration in `Papers.arxiv_2603_12982` and its supporting `PaperLib` modules is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Scope**: All analytical propositions, theorems, variational formulations, spectral and condition-number bounds, stochastic quadrature variance estimates, and continuous PDE benchmarks in Sections 2–5 and Appendix A of `arXiv:2603.12982v2` are formalized. Empirical training curves and floating-point optimizer trajectories in Section 5 are represented via their underlying continuous boundary value problems, manufactured eigenmodes, and energy/residual functionals.
- **Source Note**: The ultra-weak Uzawa correction step functional in Section 5.2 (`main.tex`, line 884) contains a sign discrepancy (`+ u^k(x) r_\theta''(x)` instead of `- u^k(x) r_\theta''(x)`). Both the printed functional (with divergence counterexamples at the exact solution) and the corrected functional (with single-step exact error recovery) are formalized; see `## Formalization Notes`.

## Module Overview

- [`Papers/arxiv_2603_12982.lean`](Papers/arxiv_2603_12982/): Top-level export module re-exporting all formalization components.
- [`Papers/arxiv_2603_12982/UzawaFramework.lean`](Papers/arxiv_2603_12982/UzawaFramework.lean): Hilbert-space Babuška–Nečas trial/test operators $B$ and $B'$, equality of optimal inf–sup constants, residual/correction Riesz representatives and three-way convergence equivalence (`tendsto_uzawa_tfae`, Proposition 1), contraction and optimal step size of $I - \rho B' B$ (`norm_uzawaErrorOp_eq_max`, `norm_uzawaErrorOp_optimalUzawaStep`, Proposition 2), and single-step convergence under the graph inner product (`uzawaIter_one_one_of_graph_inner`, Remark 1).
- [`Papers/arxiv_2603_12982/UzawaApproaches.lean`](Papers/arxiv_2603_12982/UzawaApproaches.lean): Variational formulations of Ritz–Uzawa Approaches 1, 2, and 3 (`eq_uzawaIter_of_approach1`, `eq_uzawaIter_of_approach2`, `eq_uzawaIter_of_approach3`), simplifications for strong (D$^2$RM), weak (Deep Ritz), and ultra-weak (Adjoint Ritz) formulations, and convergence of Inexact Approaches 1 and 2 (`tendsto_inexactApproach1`, `tendsto_inexactApproach2`, Theorems 1 and 2 and Appendix A).
- [`Papers/arxiv_2603_12982/ArchitectureSpectral.lean`](Papers/arxiv_2603_12982/ArchitectureSpectral.lean): Sinusoidal Fourier Feature RUNN architecture (`fourierFeatureLayer`, `runnEval`), strong Dirichlet boundary enforcement, $C^2$-sharp cubic ReLU regularity (`contDiff_two_reluCube`, `not_contDiffAt_three_reluCube_zero`), discrete Normalized Cumulative Power Spectral Density (`discreteNCPSD`, tail-truncation energy fraction $1 - 2\alpha$), and log-uniform multiscale frequency sampling.
- [`Papers/arxiv_2603_12982/HybridTraining.lean`](Papers/arxiv_2603_12982/HybridTraining.lean): Quadratic reduction of output-layer Ritz losses, diagonal scaling $\tilde{\mathbf{H}} = \mathbf{S}^{-1}\mathbf{H}\mathbf{S}^{-1}$ with spectral width bound $\lambda_{\max}(\tilde{\mathbf{H}}) \le n$ (`maxEigenvalue_normalizedHessian_le_width`), Tikhonov condition number bound $\kappa_2(\tilde{\mathbf{H}} + \lambda \mathbf{I}) \le (n + \lambda)/\lambda$ (`spectralCond_normalizedHessian_add_smul_one_le`), and rank-1 singular Gram-matrix sharpness witness (Algorithm 1).
- [`Papers/arxiv_2603_12982/LossDiscretization.lean`](Papers/arxiv_2603_12982/LossDiscretization.lean): Stratified reference-interval pullback and composite order-3 Siegel–O'Brien ($P_3$) stochastic quadrature on $[-1, 1]$ with unbiasedness, cubic polynomial exactness, and $O(N_K^{-9})$ variance scaling, built on the reusable stochastic quadrature modules `PaperLib.NumericalAnalysis.StochasticQuadrature.Basic` and `PaperLib.NumericalAnalysis.StochasticQuadrature.SiegelP3`.
- [`Papers/arxiv_2603_12982/GradientVariance.lean`](Papers/arxiv_2603_12982/GradientVariance.lean): Strong-formulation passive variance reduction ($4 C^2 |\Omega| \int_\Omega |B\delta - r^k|^2\,dx \to 0$) and weak/ultra-weak persistent gradient variance at exact solutions with concrete positive-variance witnesses at $u^*(x) = \sin(\pi x)$.
- [`Papers/arxiv_2603_12982/WeakPoissonProblem.lean`](Papers/arxiv_2603_12982/WeakPoissonProblem.lean): 1D weak Poisson problem on $H^1_0(-1, 1)$, Deep Ritz and Uzawa step functionals, manufactured eigenmodes $u_m^*(x) = \sin(m \pi x)$ ($m = 1, 40$), and parabolic cutoff $\xi(x) = 1 - x^2$ (Section 5.1).
- [`Papers/arxiv_2603_12982/UltraWeakPoissonProblem.lean`](Papers/arxiv_2603_12982/UltraWeakPoissonProblem.lean): 1D ultra-weak problem $-u'' = \delta'$ on $L^2(-1, 1) \times (H^2(-1, 1) \cap H^1_0(-1, 1))$, discontinuous solution $u^*(x) = \tfrac{1}{2}(x + 1) - H(x) \notin H^1(-1, 1)$, Adjoint Ritz initialization, and the Section 5.2 step-functional sign-discrepancy counterexamples and repair (Section 5.2).
