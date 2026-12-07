# `arxiv-2610.12805` — Positive Binary Discrete Sklar Decomposition and Gibbs Interpretation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yi-Yu Lin, *A Sklar-Type Decomposition for Positive Binary Distributions and a Gibbs Interpretation* (`arXiv:2610.12805v1`, `math-ph`), proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Formalization Notes

Source: Yi-Yu Lin, *A Sklar-Type Decomposition for Positive Binary Distributions and a Gibbs Interpretation*, `arXiv:2610.12805v1` (`math-ph`).

None.

## Source & Attribution

- **Title**: *A Sklar-Type Decomposition for Positive Binary Distributions and a Gibbs Interpretation*
- **Author(s)**: Yi-Yu Lin
- **Copyright**: Copyright © 2026 Yi-Yu Lin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.12805 (`arXiv:2610.12805v1`); arXiv math-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Summary

Every strictly positive $N$-partite binary probability table $p$ on $\{-1, +1\}^N$ separates uniquely into:

1. its one-body marginals $(r_i(p))_{i=1}^N \in (0, 1)^N$ (equivalently, marginal means / local magnetizations $m_i(p) = 2 r_i(p) - 1 \in (-1, 1)^N$), and
2. its dependence nucleus $[p]$ (equivalence class under local positive reweightings $q(x) \propto p(x) \prod_{i=1}^N f_i(x_i)$), completely parameterized by the $2^N - N - 1$ higher-order Walsh log-linear coefficients $(J_S(p))_{|S| \ge 2}$.

Conversely, prescribing any strictly positive dependence nucleus (or any higher-order coupling vector $J$) and any strictly positive one-body marginals uniquely determines the joint table $p$, including a canonical uniform-margin representative $\gamma_p \in [p]$. In statistical mechanics, $J_S = \beta K_S$ ($|S| \ge 2$) correspond to many-body spin couplings, $h_i = \beta B_i$ to local external fields, and $m_i$ to local magnetizations.

## Module Structure

All declarations live in `namespace Papers.arxiv_2610_12805`.

- `Papers/arxiv-2610.12805.lean`: Top-level export importing all modules below.
- [`Basic.lean`](Papers/arxiv_2610_12805/Basic.lean): Binary configurations `BinaryConfig N := Fin N → ℤˣ`, spin values $\pm 1$, strictly positive `PMF` tables (`IsPositiveTable`), one-body marginals $r_i$ and means $m_i$, local positive reweighting (`reweightTable`), equivalence relation (`LocalReweightRel`), and quotient (`DependenceNucleus N`, `nucleusOf`).
- [`Bipartite.lean`](Papers/arxiv_2610_12805/Bipartite.lean): The $2 \times 2$ warmup (Sections 2.3 and 4.1): cross-product odds ratio $\omega(p)$, reweighting invariance and completeness (`localReweightRel_iff_oddsRatio_eq`), explicit numerical example $(4/9, 2/9; 1/9, 2/9) \sim (1/3, 1/6; 1/6, 1/3)$, uniform-margin formula `bipartiteUniformRep`, and the bipartite Sklar bijection (`existsUnique_bipartite_of_marginals_oddsRatio`).
- [`Walsh.lean`](Papers/arxiv_2610_12805/Walsh.lean): Fourier–Walsh characters $\chi_S$, orthogonality and inversion on $\{-1, +1\}^N$, saturated log-linear expansion $\log p(x) = \sum_S J_S(p) \chi_S(x)$, bipartite identity $J_{12} = \frac{1}{4} \log \omega$, Theorem 3.1 (`complete_loglinear_coordinates`), and three-variable conditional odds ratios $\omega_{12 \mid u}$.
- [`ExponentialFamily.lean`](Papers/arxiv_2610_12805/ExponentialFamily.lean): Higher-order potential $R(x) = \sum_{|S| \ge 2} J_S \chi_S(x)$, partition function $Z_R(h)$, exponential-family parameterization $p_{R, h}$ (`gibbsTable`), log-partition function $A_R(h)$, Walsh-coefficient recovery, and the $P \leftrightarrow h$ bijection for fixed $R$.
- [`LogPartition.lean`](Papers/arxiv_2610_12805/LogPartition.lean): Fréchet derivative $\nabla A_R(h) = m(h)$, Hessian-covariance identity $\frac{\partial^2 A_R}{\partial h_i \partial h_j} = \mathrm{Cov}_{p_{R, h}}(X_i, X_j)$, positive definiteness, strict convexity of $A_R$, strict monotonicity and injectivity of $h \mapsto m(h)$, coercivity and unique minimization of the dual objective $\Phi_{R, m}(h) = A_R(h) - m \cdot h$, and surjectivity onto $(-1, 1)^N$.
- [`Sklar.lean`](Papers/arxiv_2610_12805/Sklar.lean): Parameter count $|\{S \subseteq [N] : |S| \ge 2\}| = 2^N - N - 1$, coordinate equivalence `dependenceNucleus_equiv_higherOrder`, Theorem 4.1 (`positive_binary_sklar_walsh`, `positive_binary_sklar_nucleus`, `positive_binary_sklar_equiv`, `positive_binary_sklar_nucleus_equiv`), and the canonical uniform-margin representative $\gamma_{\mathcal{N}}$ (`uniformMarginalRep`, matching `bipartiteUniformRep` at $N = 2$).
- [`Gibbs.lean`](Papers/arxiv_2610_12805/Gibbs.lean): Section 5.1 statistical-mechanical interpretation: two-spin Ising and general $N$-spin Hamiltonians and Gibbs tables, coupling/field dictionaries ($J_S = \beta K_S$, $h_i = \beta B_i$), local magnetization bijection, unique Gibbs realization and unique external-field determination, zero-magnetization fields $h^\star$, explicit $3$-spin witness for $m = 0 \not\Rightarrow h = 0$, and $2$-spin witness separating dependence nuclei from two-point correlations and covariances.
- `## Formalization Notes`: Formalization notes log (`None.`).

## Verification

Verified under Lean `v4.36.0` (`module` system) with `lake build`, `lake exe runLinter --no-build`, `lake exe module-system 'Papers.arxiv_2610_12805'`, and `lake exe axioms --module 'Papers.arxiv_2610_12805'` (all declarations strictly within standard Lean axioms `propext`, `Classical.choice`, `Quot.sound`).
