# Formalization of `arXiv:2603.13953v3` (*Random discrete copulas*)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Damjana Kokol Bukovšek, Blaž Mojškerc, and Nik Stopar, *Random discrete copulas* (`arXiv:2603.13953v3`, `Random_discrete_copulas_revision_2.tex`), proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) strictly inside `namespace Papers.arxiv_2603_13953`.

## Source & Attribution

- **Title**: *Random discrete copulas*
- **Author(s)**: Damjana Kokol Bukovšek, Blaž Mojškerc, Nik Stopar
- **Copyright**: Copyright © 2026 Damjana Kokol Bukovšek, Blaž Mojškerc, Nik Stopar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.13953 (`arXiv:2603.13953`); DOI: https://doi.org/10.1016/j.fss.2026.110101; Fuzzy sets and systems, vol. 547 (2027)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Notes

- **Scope**: Formalizes every compiled mathematical definition, construction, example, proposition, and theorem across Sections 2–5 of `Random_discrete_copulas_revision_2.tex` (`arXiv:2603.13953v3`), proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) using shared canonical carriers for copulas, checkerboard extensions, the Birkhoff polytope, uniform permutations, Dirichlet distributions, and moments (`PaperLib.Statistics.Dependence.Copula.Basic`, `PaperLib.Probability.Copula.Checkerboard`, `PaperLib.Probability.Combinatorics.RandomPermutation.Basic`, `TauCeti.Probability.Distributions.Dirichlet.{Basic,Moments,Aggregation,Density}`, and `Mathlib.Analysis.Convex.Birkhoff`).
- **Figures**: `Cpi.pdf` (Figure 1, Example 3.3), `k4_graphs.pdf` (Figure 2, Example 4.5), and `k4_density.pdf` (Figure 3, Example 4.5) illustrate constructed discrete copula and `k = 4` density objects; the underlying combinatorial and distributional objects are formalized directly, while external numerical density plots for all interior `4`-mesh points are visual illustrations.

## Module Map

- `Papers/arxiv-2603.13953.lean`: Root module exporting all eleven submodules.
- `Papers/arxiv-2603.13953/DiscreteCopula.lean`: Equidistant partition `\delta_k` and mesh `\Delta_k`, `IsDiscreteCopula`, `DiscreteCopula`, `IsMeshDiscreteCopula`, rectangle `C`-volumes, discrete Fréchet–Hoeffding bounds, checkerboard extension `\widehat{C}`, and bijection with `k \times k` doubly stochastic matrices (`doublyStochastic ℝ (Fin k)`).
- `Papers/arxiv-2603.13953/CheckerboardBilinear.lean`: Clamped cell coordinates `(i, t)` and floor fractions `floorCellFrac`, explicit bilinear interpolation formulas for `\widehat{C}`, canonical discrete copulas (`indep`, `frechetUpper`, `frechetLower`), permutation copulas `C_\pi` (`\mathcal{P}_k`) and `\widehat{C}_\pi` (`\widehat{\mathcal{P}}_k`), and Birkhoff convex-hull representation `\mathcal{B}_k = \mathrm{co}(\mathcal{P}_k)`.
- `Papers/arxiv-2603.13953/SimplexDirichlet.lean`: Standard and corner simplices, uniform simplex measure via `dirichletMeasure`, coordinate means/variances/covariances, general random discrete copula `Y_k`, simplex moment/covariance transfer lemmas, and integer-parameter Dirichlet linear CDF integral formula.
- `Papers/arxiv-2603.13953/RandomPermutationCopula.lean`: Uniform permutation discrete copula measure and `X_k`, four-block permutation bijection and level-set counts `|L_{ij\ell}|`, Proposition 3.2 point-mass law, `k = 10` example (`examplePermTen`), Theorem 3.4 moments via Vandermonde's identity, and Proposition 3.5 rectangle-volume shift invariance.
- `Papers/arxiv-2603.13953/GeneralRandomCopula.lean`: Expectation/covariance/variance scaling between `Y_k` and `X_k` (Lemma 4.2 and Theorem 4.3), Dirichlet aggregation over level sets `L_{ij\ell}` with integer parameters `n_{\hat{\ell}}`, Fréchet–Hoeffding lower-bound decomposition, exact `m`-dimensional CDF integral for `Y_k(u, v)` (Proposition 4.4), and `k = 2` midpoint witness.
- `Papers/arxiv-2603.13953/ExampleFourMesh.lean`: Worked `k = 4`, `(1/2, 1/2)` midpoint analysis (Example 4.5): `(n_0, n_1, n_2) = (4, 16, 4)`, 2D integral, closed-form four-branch CDF, everywhere differentiability and continuous density law (`withDensity`), exact mean `1/4`, and exact variance `1/1200`.
- `Papers/arxiv-2603.13953/PermLevelPartition.lean`: Permutation checkerboard extension `\widehat{X}_k`, cellwise bilinear expansion, mean `u v`, five-subset partition `L_{ij\ell}^1 \dots L_{ij\ell}^5`, and exact corner characterizations.
- `Papers/arxiv-2603.13953/PermLevelPartitionCard.lean`: Exact combinatorial cardinalities of `L_{ij\ell}^1 \dots L_{ij\ell}^5` and exact divisibility/ratio identities relative to `|L_{ij\ell}|`.
- `Papers/arxiv-2603.13953/PermCheckerboardExtension.lean`: Adjacent cell-corner second cross-moments, all six pairwise corner covariances of `X_k`, Theorem 5.1 mean and variance of `\widehat{X}_k(u, v)` on `[0, 1]^2`, and non-grid `k = 2` witness (`1/256`).
- `Papers/arxiv-2603.13953/PermCheckerboardConditional.lean`: Joint conditional corner probabilities `p_{ij\ell}^1 \dots p_{ij\ell}^5`, five-atom conditional distribution of `\widehat{X}_k(u, v)`, supports `M_{st\ell}` and `M_{uv}`, unconditional point-mass formulas across regimes, and all seven marginal corner conditional laws.
- `Papers/arxiv-2603.13953/CheckerboardRandomCopula.lean`: General random checkerboard copula `\widehat{Y}_k`, copula preservation on `\sigma^{k! - 1}`, bilinear interpolation, corner covariance scaling, Theorem 5.2 expectation and variance across both `[0, 1]^2` and `\Delta_k`, variance bounds and `k \to \infty` asymptotic equivalence, and non-grid `k = 2` witness (`1/768`).

## Formalization Notes

All statements in Sections 2–5 of `Random_discrete_copulas_revision_2.tex` (`arXiv:2603.13953v3`) are formalized faithfully under standard Lean axioms. Minor formalization conventions include:

- **Natural-number positivity (`[NeZero k]`)**: Structural definitions and point-mass / scaling results (such as Proposition 3.2, Proposition 3.5, and Lemma 4.2) use `[NeZero k]` rather than `2 ≤ k` where division by `k - 1` is not needed; moment and variance theorems requiring `k - 1 ≠ 0` (Theorems 3.4, 4.3, 5.1, and 5.2) assume `2 ≤ k`.
- **Negative-argument factorial convention**: Proposition 3.2 uses `intInvFactorial` (returning `0` on negative integers) to encode the paper's `1 / m! = 0` convention for `m < 0`.
- **Unit-interval endpoints in checkerboard extensions**: Theorems 5.1 and 5.2 hold across all `(u, v) : unitInterval`, using `finCellIndex` and `finCellFrac` to handle the right boundary `u = 1` or `v = 1` uniformly alongside `t, s ∈ [0, 1)`.
