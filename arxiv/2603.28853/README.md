# Maximally Heavy Dynamics in the Causal Diamond (`arXiv:2603.28853v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of David Poland and Gordon Rogelberg, *Maximally heavy dynamics in the causal diamond*, `arXiv:2603.28853v1` (2026).

## Scope and Architecture

All declarations for this paper live inside `namespace Papers.arxiv_2603_28853`, built on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`EuclideanSpace ℝ (Fin 2)`, `MeasureTheory.ProbabilityMeasure`, `ContinuousMap` with the compact-open topology, `TauCeti.fenchelConjugate`, and `PaperLib.Probability.LargeDeviations.GartnerEllisSupport`).

### Reusable `PaperLib` Infrastructure

- `PaperLib/Probability/LargeDeviations/GartnerEllisSupport.lean`: support functions `ProbabilityTheory.supportFunction`, convex-indicator Fenchel duality (`TauCeti.fenchelConjugate`), exponential tightness, and finite-dimensional Gärtner–Ellis upper bounds with super-exponential concentration (`ProbabilityTheory.tendsto_inv_mul_log_measure_lt_infDist_atBot`).

### Paper Modules (`Papers/arxiv-2603.28853/`)

- `Papers/arxiv-2603.28853.lean`: root umbrella re-exporting all 25 submodules.
- `Defs.lean`: causal diamond $\mathscr{C} \simeq \mathbb{R}^2$, crossing involution `rhoHat`, radial/logarithmic charts (`rhoStar`, `sStar`, `chiOfRho`, `rhoOfX`, `sMap`, `sInv`), Klein four-group $\mathbf{V}_4$ (`KleinFour`, `IsClassicalMeasure`, `FundamentalDomain`), `CrossingCorrelator`, `HeavyingSequence`, `Regularization`, `IsGoodRegularization`, `IsMaximallyHeavyObservable`, and coherent-state definitions.
- `Asymptotics.lean`: Appendix A radial-monomial and coherent-state asymptotic expansions (Lemmas A.1–A.2).
- `MomentBounds.lean`, `SelfDualMoments.lean`: Appendix B OPE convergence estimates, coarse and sharp moment bounds, uniform gradient bounds, Laplacian/variance identities, second-moment bounds at self-duality, uniform MGF bounds, and coherent-state approximation.
- `RateFunctions.lean`: Section 3.1, Section 3.4, Appendices D–E: Arzelà–Ascoli goodness of global and $\alpha$-local dynamical free energy regularizations, existence, symmetries, Lipschitz regularity, and universal rate-function bounds (Theorem 3.2, Propositions 3.3–3.4, 3.13–3.14).
- `ProkhorovAndTightness.lean`, `ClassicalMeasures.lean`, `ClassicalMoments.lean`, `IsotropyTypes.lean`: Section 3.2, Appendix C: tightness of rescaled OPE measures, Prokhorov compactness, Lévy continuity bijection with characteristic functions, $\mathbf{V}_4$ invariance and support in $[0, \sqrt{2}]^2$, fundamental domain bijection, moment bounds, and the Types 0–3 isotropy subgroup classification.
- `AlternateRescalings.lean`: super-linear ($\gamma > 1$) collapse to $\delta_{(0,0)}$ and sub-linear ($\gamma < 1$) non-tightness of $\Delta^{-\gamma}$-rescaled OPE regularizations.
- `TorusAsymptotics.lean`, `CoherentStates.lean`: Section 3.2.3, Section 3.3, Appendix F: torus-fiber analytic continuation, Gaussian smoothing convolution condition, coherent state decomposition, and coherent state rate functions (Theorem 3.9, Proposition 3.10, Theorem 3.11, Proposition 3.12, Corollary 3, Proposition 3.15).
- `LocalMatching.lean`: Section 3.4.1, Appendix G: local rate-function matching equivalence with super-exponential tightness (`matching_local_rate_functions`, repaired for $0 < \beta \le \alpha < 1$).
- `MatchingAndPhases.lean`: Sections 3.4.2–3.4.4: classical twist-gap rate bounds, comparison with HKS/DPQ torus non-universal regions (`nonUnivTorus_subset_nonUnivHeavy` and $O(a\zeta)$ area difference), and Types 0–2 phase rate functions.
- `GFF.lean`, `GFFLimits.lean`, `Fragmentons.lean`: Section 4.1: generalized free field correlators $\mathcal{G}_L$, fixed-$L$ ($\Delta_\phi \to \infty$) Type 1 measure and rate function, fixed-$\Delta_\phi$ ($L \to \infty$) Type 0 collapse and exact rate function, and quasi-local fragmenton three-regime $\alpha$-local transitions.
- `ChiralProduct.lean`, `ChiralProductLimits.lean`, `ChiralProductFixedDeltaPhi.lean`, `ChiralFragmentons.lean`, `ChiralPathIndependence.lean`: Section 4.2: chiral product correlators $\mathcal{H}_L$, fixed-$L$ Purely Type 3 measure and vortex rate function, fixed-$\Delta_\phi$ ($L \to \infty$) Type 0 collapse and exact rate function, chiral product fragmenton three-regime $\alpha$-local transitions, path-independence characterization ($\Delta_\phi \in \mathbb{Z}^+$), and 2d conformal block ingredients.
- `GiantGravitons.lean`, `GiantGravitonSaddles.lean`, `GiantGravitonLimits.lean`: Section 4.3: finite-$N$ maximal giant graviton tree-level coefficients $c_{nm}$ and $S_3$ crossing symmetry, Euclidean R-symmetry self-dual line $r = \frac{1}{2} + i y$, planar EFT saddle convergence on the self-dual torus, finite-$N$ $y \to \infty$ limit, and $N \to \infty$ uniform diagonal Purely Type 1 classical measure $\nu^{(\mathrm{GG})}$.

## Formalization Notes

During formalization of `arXiv:2603.28853v1`, the following minor source discrepancies were observed, proved with explicit counterexamples, and sharply repaired with all downstream results verified:

1. **Appendix A, Lemmas A.1 & A.2 (`main.tex:1755-1784`)**:
   - In Lemma A.1 (`main.tex:1760`) and Lemma A.2 (`main.tex:1774`), the literal remainder factor $O(\mathbf{t}^N \sum_{m=1}^{\lfloor N/2 \rfloor} h^m f_{m, N}(s_0))$ vanishes identically at $N = 4$ along the positive locus $h = (\cosh^2(s_0/2) + 5)/(6\cosh(s_0/2))$ while the $\mathbf{t}^5$ remainder is nonzero (`Papers.arxiv_2603_28853.qTerm_paper_remainder_zero_at_N4_counterexample`). The sharp remainder is $O_{h, s_0}(\mathbf{t}^N)$ (`qTerm_asymptotic`, `phiTerm_asymptotic`), and agrees with the printed expression whenever the $N$-th coefficient sum is nonzero (`qTerm_asymptotic_paper_form_of_ne_zero`, `phiTerm_asymptotic_paper_form_of_ne_zero`).
   - In Lemma A.2 (`main.tex:1780`), the Laurent exponent range for $g_{m,n}(s_0)$ is printed as $k \in [(m-n+2)/2, (n-m-2)/2]$, which is empty at $(m,n) = (1,2)$ and collapses to $\{0\}$ at $(m,n) = (1,3)$, whereas the actual coefficients are $g_{1,2}(s_0) = 1/4$ and $g_{1,3}(s_0) = -\cosh(s_0/2)/12$ (`Papers.arxiv_2603_28853.phiTerm_paper_exponent_range_counterexample`). The sharp range is $k \in [(2m-n)/2, (n-2m)/2]$ (`gAsymCoeff_eq_exp_sum`).

2. **Section 3.4.1, Theorem 3.16 (`main.tex:1113-1124`) & Appendix G (`main.tex:2239`)**:
   - Theorem 3.16 states $\lambda(\alpha; \tilde{\boldsymbol{x}}) = \tilde{\lambda}_\nu(\tilde{\boldsymbol{x}})$ for all $\alpha \ge \beta > 0$ (which in $\alpha \in [0, 1]$ includes $\alpha = 1$, and Appendix G mentions $\beta \ge 1$). At $\alpha = 1$, $\lambda_n(1; \tilde{\boldsymbol{x}}) = \log M_{\nu_n}(\tilde{\boldsymbol{x}}/\sqrt{2}) + O(\Delta_n^{-1})$ gives the cumulant generating function rather than its linear asymptote. For `nuPlusHeavying`, super-exponential tightness holds at $\beta = 1/2$ and matching holds for all $\alpha \in [1/2, 1)$, while at $\alpha = 1$ we have $\log((1 + e^2)/2) < 2 = \tilde{\lambda}_{\nu^{(+)}}(1,1)$ (`Papers.arxiv_2603_28853.matchingLocalRateFunctions_alpha_one_counterexample`). Restricting to $0 < \beta < 1$ and $\alpha \in [\beta, 1)$ (matching Proposition 3.15 at `main.tex:1104`) gives the exact equivalence `Papers.arxiv_2603_28853.matching_local_rate_functions`.

3. **Section 3.4.4, Type 2 coherent-state rate function (`main.tex:1298-1302`)**:
   - The printed piecewise formula gives $(1 - \kappa)x$ for $x - \bar{x} > 0$ and $(1 - \kappa)\bar{x}$ for $x - \bar{x} \le 0$, omitting the $+\,\kappa \bar{x}$ and $+\,\kappa x$ terms from the support segment $\{(\sqrt{2}\lambda, \sqrt{2}(1-\lambda)) : \lambda \in [\kappa, 1-\kappa]\}$ and from `main.tex:1307`. At $\kappa = 1/4$ and $\boldsymbol{x} = (2, 1)$, the printed formula evaluates to $3/2$ whereas the true rate function equals $7/4$ (`Papers.arxiv_2603_28853.type2RateFn_paper_formula_counterexample`). The sharp formula is formalized in `type2RateFn` and `tendsto_type2Correlator_rate`.

4. **Sections 4.1 & 4.2, Fixed-$\Delta_\phi$, $L \to \infty$ exact rate functions (`main.tex:1354, 1409-1425, 1493-1496`)**:
   - In the fixed-$\Delta_\phi$, $L \to \infty$ limit of $\mathcal{G}_L$ (`gffExactRateFn`) and $\mathcal{H}_L$ (`chiralExactRateFn`), the $z$-dependent trinomial terms in the exact hypergeometric factors remain $O(1)$ in the exponential rate at finite $\Delta_\phi$, so the true dynamical free energy limits and self-dual free energy densities differ strictly from the truncated coherent-state predictions `gffCohRateFn` and `chiralCohRateFn` (`Papers.arxiv_2603_28853.gffExactRateFn_paper_truncation_counterexample`, `Papers.arxiv_2603_28853.chiralExactRateFn_paper_truncation_counterexample`).

## Source & Attribution

- **Title:** Maximally heavy dynamics in the causal diamond
- **Authors:** David Poland, Gordon Rogelberg
- **Source:** https://arxiv.org/abs/2603.28853v1 (`arXiv:2603.28853v1`)
- **Copyright:** Original paper copyright © 2026 the author(s).
- **License:** Creative Commons Attribution 4.0 International (CC BY 4.0), https://creativecommons.org/licenses/by/4.0/ (legalcode: https://creativecommons.org/licenses/by/4.0/legalcode).
- **Attribution & Adaptation Notice:** This Lean 4 formalization is an AI-generated adaptation of the mathematical definitions, statements, and proofs in the source paper listed above, provided without warranties under CC BY 4.0 §5. No endorsement by the original authors is implied.
