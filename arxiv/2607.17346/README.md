# The Information Content of Krylov Observables: A Machine Learning Approach (`arXiv:2607.17346v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All section labels below refer to the compiled LaTeX source `prd.tex` (`arXiv:2607.17346v2`).

### 1. Sign swap in discrete-series $\mathfrak{sl}(2, \mathbb{R})$ ladder operators (`prd.tex`, `sec:cfttheory`)

- **Compiled source statement** (`prd.tex`, `sec:cfttheory`):
  $$L_\pm |h, n\rangle = \sqrt{\left(n + \frac{1 \mp 1}{2}\right)\left(n + 2h - \frac{1 \pm 1}{2}\right)}\, |h, n \pm 1\rangle.$$
- **Note**: The upper/lower signs in the two halves of the radicand are swapped. Taking the upper signs (`+`) gives
  $$L_+ |h, n\rangle = \sqrt{n(n + 2h - 1)}\, |h, n + 1\rangle,$$
  which annihilates the lowest-weight vector $|h, 0\rangle$ (`L_+ |h, 0⟩ = 0`), while the lower signs (`-`) give
  $$L_- |h, n\rangle = \sqrt{(n + 1)(n + 2h)}\, |h, n - 1\rangle,$$
  which does not annihilate $|h, 0\rangle$ directly unless truncated, and violates the $\mathfrak{sl}(2, \mathbb{C})$ bracket $[L_+, -L_-] = 2 L_0$ on $|h, 0\rangle$ for every $h > 0$: $([L_+, -L_-]|h, 0\rangle)_0 = 0 \neq 2h$.
- **Lean counterexample & repair** (`Papers/arxiv_2607_17346/IntegrableCFT.lean`):
  - `cftLiteralPlus`, `cftLiteralMinus`, `cftLiteralPlus_single_zero`: literal definitions from `prd.tex` (`sec:cfttheory`) showing $L_+ |h, 0\rangle = 0$.
  - `not_isSl2Triple_cftLiteral`: verified proof that for all $h > 0$, $(2 L_0, L_+^{\mathrm{lit}}, -L_-^{\mathrm{lit}})$ is **not** an `IsSl2Triple` on $\mathbb{N} \to_0 \mathbb{C}$.
  - `cftRaising`, `cftLowering`, `isSl2Triple_cft`: repaired discrete-series ladder operators
    $$L_+ |h, n\rangle = \sqrt{(n + 1)(n + 2h)}\, |h, n + 1\rangle, \qquad L_- |h, n\rangle = \mathbf{1}_{n \ge 1}\sqrt{n(n + 2h - 1)}\, |h, n - 1\rangle,$$
    matching swapping $\mp \leftrightarrow \pm$ in the formula (`(1 ± 1)/2` in the first factor and `(1 ∓ 1)/2` in the second). With this repair, $L_- |h, 0\rangle = 0$ (`cftLowering_single_zero`), $(2 L_0, L_+, -L_-)$ satisfies `IsSl2Triple` (`isSl2Triple_cft`), and $H = \alpha(L_+ + L_-)$ produces the paper's exact Lanczos couplings $b_n = \alpha\sqrt{n(n + 2h - 1)}$ of `eq:bn` (`cftQuenchHam_single`).

## Source & Attribution

- **Title**: *The Information Content of Krylov Observables: A Machine Learning Approach*
- **Author(s)**: Ritam Basu
- **Copyright**: Copyright © 2026 Ritam Basu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.17346 (`arXiv:2607.17346v2`); DOI: https://doi.org/10.1103/hqts-lp2n; arXiv hep-th (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Faithfulness

This directory formalizes the compiled analytical mathematics of `prd.tex` (`arXiv:2607.17346v2`) inside `namespace Papers.arxiv_2607_17346`.

- **Formalized analytical content** (Sections 1, 2.1, 4.1, and 6.1–6.4):
  1. [`KrylovWigner.lean`](Papers/arxiv_2607_17346/KrylovWigner.lean) — Finite and semi-infinite spread complexity `C(ψ)` (`eq:spread`), survival amplitude `S(ψ)`, normalized Wigner negativity `χ = N / ‖S‖` (`eq:chi`), thermofield-double (TFD) spectral form factor identities, tridiagonal chain Krylov subspaces (`Module.End.krylovSubspace`), Wootters phase-point operators (`WeylHeisenberg.rootOfUnity`), Plancherel norm identity, basis-state unit negativity, and the exact FFT discrete Wigner negativity identity (`sec:channels`, `eq:fftneg`).
  2. [`PopulationScore.lean`](Papers/arxiv_2607_17346/PopulationScore.lean) — The population score $R^2_\star(X \to Y) = 1 - \mathbb E[\mathrm{Var}(Y \mid X)] / \mathrm{Var}(Y)$ (`def:rstar`, `eq:rstar`), $L^2$ conditional-expectation projection optimality and faithfulness (`lem:r2`(i)), Gaussian mutual-information identity and marginal non-Gaussianity lower bound `I(X; Y) ≥ -½ log(1 - R²_⋆) - c_Y` (`lem:r2`(ii), `eq:mibound`), data-processing monotonicity and equivalence invariance (`lem:r2`(iii)), held-out predictor lower-bound inequality and directional gap decomposition `trainedGapDecomp` (`rem:trained`, `eq:gapdecomp`), and an explicit bivariate Gaussian witness (`gaussianSumPairMeasure`).
  3. [`SpeckleConcentration.lean`](Papers/arxiv_2607_17346/SpeckleConcentration.lean) — Exact variance expansions and $O(D^{-1/2})$ Chebyshev concentration bounds for spread complexity and discrete Wigner negativity under inverse-dimension covariance decay (`lem:conc`, `rem:concfacts`), polygamma evaluation $\mathrm{Var}(\ln I) = \psi_1(1) = \pi^2 / 6$ for $I \sim \mathrm{Exp}(1)$, complex Gaussian squared-norm law, and the decohered-phasor central limit theorem yielding convergence in distribution of normalized TFD survival intensity and its logarithm to `expMeasure 1` (`lem:speckle`, `eq:speckle`).
  4. [`IntegrableCFT.lean`](Papers/arxiv_2607_17346/IntegrableCFT.lean) — Discrete-series $\mathfrak{sl}(2, \mathbb{R})$ representation $D_h^+$ on `ℕ →₀ ℂ` (`IsSl2Triple`), counterexample to the literal `prd.tex` (`sec:cfttheory`) sign convention and repaired operators (`## Formalization Notes`), tridiagonal quench Hamiltonian $H = \alpha(L_+ + L_-)$ with couplings $b_n = \alpha\sqrt{n(n+2h-1)}$ (`eq:bn`), ODE and generating-function proof of the Perelomov coherent-state negative-binomial wavefunction (`eq:nb`, `prop:slave`, `eq:psin`), exact closed forms $\mathcal{C}(t) = 2h\sinh^2(\alpha t)$ and $|S(t)| = \mathrm{sech}^{2h}(\alpha t)$ and exact slaving of Wigner negativity (`eq:slaved`), Borel-measurable recovery maps for $(h, \alpha)$ resolving the small-time $h\alpha^2$ degeneracy (`sec:cftdeg`), and exact population symmetry $R^2_\star = 1$ in all directions (`cor:symm`, `eq:symm`), isolating any measured gap to the approximation/estimation residual (`rem:floor`, `eq:floor`).
  5. [`AsymmetryBound.lean`](Papers/arxiv_2607_17346/AsymmetryBound.lean) — Speckle variance share $F = \mathrm{Var}(B)/\mathrm{Var}(Y)$ and $\mathcal{C}$-predictable fraction $\rho^2 = \mathrm{Var}(\mathbb E[B \mid \mathcal{C}])/\mathrm{Var}(B)$ (`def:decomp`, `eq:decomp`), forward population upper bound under `(D1)`–`(D2)`, linear moving-average filter suppression and Lipschitz-decoder reverse lower bound, combined directional asymmetry gap bound (`thm:gap`, `eq:bound`, `eq:gap`), integrable ($F = 0$) and chaotic ($\mathrm{Var}[-\tfrac12 \delta \ln |S|^2] = \pi^2 / 24$) endpoint evaluations (`cor:endpoints`, `eq:Fformula`), pushforward model-independence (`rem:modelfree`), and a domain-authentic Gaussian-envelope plus i.i.d. $\mathrm{Exp}(1)$ speckle witness (`chaoticSpeckleModelMeasure`) demonstrating joint satisfiability and a strict positive asymmetry gap `> 1 / 10`.
- **Empirical & heuristic boundaries**: Sections 2.2–3, 4.2–4.3, 5, and Appendices A–D describe residual-MLP and gradient-boosted-tree ML pipelines, finite-dimensional ($D \in [37, 1009]$) random-matrix/CFT dataset generation, and empirical numerical experiments rather than mathematical theorems; the heuristic/empirical inputs of Section 6 (e.g., inverse-dimension covariance constants in `lem:conc`, phase-decoherence conditions in `lem:speckle`, decomposition hypotheses `(D1)`–`(D2)` in `def:decomp`, and the empirical floor $|\delta| \lesssim 0.03$ in `rem:floor`) are formalized cleanly as explicit mathematical hypotheses on probability spaces.
