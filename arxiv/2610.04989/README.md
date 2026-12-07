# When Is a Graph a Covariance? Bayesian Residual Propagation under Covariance Uncertainty

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory in Robert Richardson, *"When Is a Graph a Covariance? Bayesian Residual Propagation under Covariance Uncertainty"* (`arXiv:2610.04989v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

- **Title**: *When Is a Graph a Covariance? Bayesian Residual Propagation under Covariance Uncertainty*
- **Author**: Robert Richardson
- **Source**: https://arxiv.org/abs/2610.04989 (`arXiv:2610.04989v1`)

None.

## Source & Attribution

- **Title**: *When Is a Graph a Covariance? Bayesian Residual Propagation under Covariance Uncertainty*
- **Author(s)**: Robert Richardson
- **Copyright**: Copyright © 2026 Robert Richardson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.04989 (`arXiv:2610.04989`, `arXiv:2610.04989v1`); arXiv math.ST (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers the mathematical definitions, propositions, theorems, corollaries, and formalizable remarks across the main paper and supplementary material under standard Lean axioms:

- **Section 2 & Supplement S1.1 (The Propagation Identity)**: the residual covariance matrix $\Sigma^\star = \mathrm{Cov}(r)$, noisy observed residuals $z_S = r_S + \varepsilon$, the multiple-reveal $L^2$ propagation identity $\Delta(C; S) = 2\,\mathrm{tr}(C\Sigma^\star_{SU}) - \mathrm{tr}(C V_S C^\top)$ (Theorem 1), unique optimality of $C^\star = \Sigma^\star_{US} V_S^{-1}$, the exact trace and weighted Frobenius-norm excess-error identities $\Delta(C^\star; S) - \Delta(C; S) = \mathrm{tr}((C - C^\star) V_S (C - C^\star)^\top) = \|(C - C^\star) V_S^{1/2}\|_F^2$, the uncentred second-moment extension and affine bias-shift recalibration identity, single-reveal scalar corollaries (Corollaries 1–2), and strict harm from positive propagation under negative cross-covariance.
- **Section 3, Section 5 (UCB Variance) & Supplement S1.2 (Limits of Laplacian Covariance Models)**: the weighted combinatorial graph Laplacian $L = D - W$ (and unweighted `SimpleGraph.lapMatrix`), Z-matrix, Stieltjes, nonsingular M-matrix, and strict row diagonal dominance properties of $A = I + \lambda L$, entrywise nonnegativity and positive definiteness of $K = (I + \lambda L)^{-1}$, the precision block identity $K_{US} K_{SS}^{-1} = -A_{UU}^{-1} A_{US}$, sign rigidity of exact and nugget-regularized Laplacian residual propagation (Proposition 1), positive semidefiniteness and Woodbury precision form of the posterior predictive covariance $K - K_{:S}(K_{SS} + \tau I)^{-1} K_{S:}$ used in UCB acquisition, and the $3 \times 3$ positive-definite entrywise-positive counterexample with a negative propagation coefficient.
- **Section 4.1 & Supplement S1.3 (Bayes-Optimal Linear Propagation)**: posterior mean covariance $\bar\Sigma = \mathbb{E}[\Sigma^\star \mid \mathcal{D}]$, expectation and conditional-expectation linearity of propagation gain (Remark 1), Bayes-optimal single-reveal and multiple-reveal propagation rules $c^B_{ia}$ and $C^B = \bar\Sigma_{US} \bar V_S^{-1}$ with exact quadratic posterior regret (Proposition 2), and Bayesian model averaging over finite mixtures.
- **Section 4.2 (Candidate Covariance Shapes & Admissible Parameter Space)**: the correlation-normalized Laplacian kernel $K^G(\lambda) = D_\lambda^{-1/2} R_\lambda D_\lambda^{-1/2}$, graph-distance indicator matrices $H_h$, the four candidate covariance families ($M_0, M_+, M_-, M_H$) with common diagonal variance $a$, uniformly negative and distance-alternating sign regimes of $M_H$ excluded by entrywise nonnegative kernels, the PSD-floor constraint $\Sigma \succeq \varepsilon I$ (`HasPsdFloor`), extreme-eigenvalue admissibility intervals, and preservation under Bayesian model averaging.
- **Section 6 & Supplement S3–S4 (Plug-In Optimality & Normalized Regret)**: strict optimality of the plug-in update when evaluating the quadratic gain functional at an estimated covariance, and normalized regret $\mathcal{R}(C)/\mathcal{R}(0)$ relative to zero propagation when $C^\star \neq 0$.
- **Supplement S1.4 (Regret Controls Ranking)**: the exact algebraic pair identity $\sum_{i < j} \|u_i - u_j\|_2^2 = |U| \sum_i \|u_i\|_2^2 - \|\sum_i u_i\|_2^2 \le |U|\,\mathcal{R}(C)$, perturbation moments $\mathbb{E}[p_{ij}] = 0$ and $\mathrm{Var}(p_{ij}) = \sigma_{ij}^2$, the pointwise misordering decomposition, the distribution-free Chebyshev ranking bound, and the jointly Gaussian two-sided tail bound $\sum_{i < j} 2\Phi(-t / \sigma_{ij})$.

All mathematical definitions, propositions, theorems, corollaries, and theoretical remarks in the main paper and supplementary material are formalized in the modules listed below; Section 5 (Tables 1–3) and Supplement Sections S2–S4 (Tables S1–S2) otherwise report empirical benchmark evaluations, trapezoid quadrature runs, bootstrap intervals, and numerical simulation tables on eight node-classification datasets.

## Module Overview

All Lean declarations reside inside `namespace Papers.arxiv_2610_04989` and are re-exported by `Papers/arxiv-2610.04989.lean`:

| Module | Paper Sections | Contents |
|:--- |:--- |:--- |
| `Papers/arxiv-2610.04989/QuadraticGain.lean` | Section 2 (`eq:sigdef`, `eq:quad`), Section 6, Supplement S1.1, S3, S4 | `residualVec`, `residualCovMatrix`, `obsResidual`, `obsDispersionMatrix`, `quadraticPropGain`, `optLinearPropMatrix`, `linearPropRegret`, completion of the square, plug-in optimality, normalized regret, and single-reveal scalar gain |
| `Papers/arxiv-2610.04989/LaplacianResolvent.lean` | Section 3 (`sec:gmrf`), Section 4.2, Supplement S1.2 | `weightedGraphLaplacian`, `graphLaplacianResolvent`, `corrLaplacianKernel`, Z-matrix / Stieltjes / M-matrix / diagonal-dominance properties, and unweighted `SimpleGraph.lapMatrix` specializations |
| `Papers/arxiv-2610.04989/PropagationIdentity.lean` | Section 2 (`thm:delta`, `cor:scalar`, `cor:hurt`), Supplement S1.1 | `linearPropGain`, observed-residual moments, uncentred identity and affine bias-shift recalibration, Theorem 1, Corollaries 1–2, negative cross-covariance harm, and two-node anti-correlated witness |
| `Papers/arxiv-2610.04989/SignRigidity.lean` | Section 3 (`prop:rigid`), Section 5 (UCB variance), Supplement S1.2 | `exactPropCoeff`, precision block identity, Proposition 1 sign rigidity, `coordSelectorMatrix` and positive-nugget soft-update extension, `postPredCovMatrix` Woodbury identity, and $3 \times 3$ counterexample |
| `Papers/arxiv-2610.04989/BayesPropagation.lean` | Section 4.1 (`rem:linear`, `prop:cb`, `eq:cb`), Section 4.2 (`eq:bma`), Supplement S1.3 | `posteriorMeanMatrix`, BMA mixture identities, expectation and conditional-expectation linearity (Remark 1), `bayesOptSingleRevealCoeff`, `bayesOptLinearPropMatrix`, and Proposition 2 |
| `Papers/arxiv-2610.04989/CovarianceFamilies.lean` | Section 4.2 (`eq:psd`, `eq:bma`) | `graphDistIndicatorMatrix`, `covFamilyNull`, `covFamilyLaplacian`, `covFamilyDistProfile`, signed distance patterns, `HasPsdFloor`, spectral admissibility intervals, BMA preservation, and $P_3$ witness |
| `Papers/arxiv-2610.04989/PairwiseRegret.lean` | Section 2, Supplement S1.4 | `unrevealedPairs`, `weightedRegretRow`, `pairPerturbStdSq`, `postPropScore`, `pairPerturb`, `oracleScoreGap`, `IsMisorderedScore`, `gaussianTwoTail`, pair regret bound, and perturbation moments |
| `Papers/arxiv-2610.04989/RankingRegret.lean` | Section 2, Supplement S1.4 | Pointwise misordering decomposition (`card_misordered_le`), Chebyshev ranking bound (`integral_card_misordered_le_chebyshev`), Gaussian ranking bound (`integral_card_misordered_le_gaussian`), and three-node Gaussian witness |
