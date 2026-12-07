# The Natural Components of an Autoregressive Time Series on Banach Space

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of
Phil Howlett and Brendan K Beare, *The natural components of an autoregressive time series on
Banach space* (`arXiv:2609.17960`, 2026).

## Formalization Notes

None.

All compiled definitions, propositions, lemmas, theorems, and examples in
`Natural_Components_BAMS_preprint.tex` (`arXiv:2609.17960`)
formalize without discrepancy under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Source & Attribution

- **Title**: *The natural components of an autoregressive time series on Banach space*
- **Author(s)**: Phil Howlett, Brendan K Beare
- **Copyright**: Copyright © 2026 Phil Howlett, Brendan K Beare (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.17960 (`arXiv:2609.17960v1`); arXiv math.FA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

Given complex Banach spaces $X, Y$ and bounded linear operators $A_0, A_1 \in \mathcal{B}(X, Y)$,
an $\mathrm{AR}(1)$ time series $\mathbf{x} = \{\mathbf{x}_t\}_{t \in \mathbb{Z}} \in X^{\mathbb{Z}}$
driven by a subexponential innovation series
$\boldsymbol{\varepsilon} = \{\boldsymbol{\varepsilon}_t\}_{t \in \mathbb{Z}} \in Y^{\mathbb{Z}}$
satisfies

$$A_0 \mathbf{x}_t + A_1 \mathbf{x}_{t-1} = \boldsymbol{\varepsilon}_t \qquad (t \in \mathbb{Z}).$$

When the extended spectrum $\sigma(A) \subset \mathbb{C}_\infty$ of the linear operator pencil
$A(z) = A_0 + z A_1$ is nonempty and consists of finitely many isolated points (which may be
poles or isolated essential singularities of the resolvent $R(z) = A(z)^{-1}$), the spectral
projections $P_\zeta \in \mathcal{B}(X)$ and $Q_\zeta \in \mathcal{B}(Y)$ induce Banach space
direct-product isomorphisms $X \simeq_L \prod_{\zeta \in \sigma(A)} X_\zeta$ and
$Y \simeq_L \prod_{\zeta \in \sigma(A)} Y_\zeta$ that decouple the $\mathrm{AR}(1)$ dynamics into
self-contained natural components $(\mathbf{x}_\zeta, \boldsymbol{\varepsilon}_\zeta)$. Depending on
whether $|\zeta| > 1$, $0 < |\zeta| < 1$, $|\zeta| = 1$, $\zeta = \infty$, or $\zeta = 0$, each
component $\mathbf{x}_\zeta$ is represented as a forward flow, backward flow, outward two-branch
flow, or quasinilpotent forward/backward flow governed by the algebraic core $\mathcal{C}(G)$ of
the propagating operator.

## Module Architecture

| Module | Mathematical Content |
|:--- |:--- |
| `PaperLib.Analysis.Spectral.AlgebraicCore` | Reusable theory of the algebraic core $\mathcal{C}(G)$ of $G \in \mathcal{B}(X)$, inclusions $\mathcal{K}(G) \subseteq \mathcal{C}(G) \subseteq \mathcal{R}^\infty(G)$, unique backward-orbit iteration under injectivity on $\mathcal{C}(G)$, super-exponential orbit growth for quasinilpotent operators, triviality for nilpotent operators, and the Volterra integral operator witness `ContinuousLinearMap.volterraL2` on `ContinuousLinearMap.VolterraL2Space` ($L^2([0, 1]; \mathbb{C})$). |
| `Papers.arxiv_2609_17960.PencilLaurent` | Linear operator pencil $A(z) = A_0 + z A_1$, extended spectrum $\sigma(A) \subset \mathbb{C}_\infty$, resolvent analyticity, Laurent coefficients at isolated finite spectral points and at $\infty$, left and right fundamental equations, power formulas, quasinilpotent propagating operators, and local spectral projections. |
| `Papers.arxiv_2609_17960.ResolventRepresentation` | Global partial-fraction Laurent expansion $R(z) = \sum_{\zeta \in \sigma(A) \cap \mathbb{C}} R_{\zeta, \mathrm{sg}}(z) + R_{\infty, \mathrm{sg}}(z)$, closed-form resolvent representation, mutual orthogonality and partition-of-unity identities for $P_\zeta$ and $Q_\zeta$, block diagonalization of $A_0$ and $A_1$, and subspace invertibility properties. |
| `Papers.arxiv_2609_17960.SpectralDecomposition` | $\mathrm{AR}(1)$ solution predicate (`IsAR1Solution`), subexponential growth characterizations (`IsSubexponential`, exponential bounds, $\limsup \|\mathbf{x}_t\|^{1/|t|} \le 1$), almost-sure subexponentiality for random innovation series, unified spectral projections over $\mathbb{C}_\infty$, Banach product equivalences (`spectralProductEquivX`, `spectralProductEquivY`), and componentwise decoupling of $\mathrm{AR}(1)$ solutions. |
| `Papers.arxiv_2609_17960.WeightedDifferences` | Subexponential two-sided time series (`IsSubexponentialSeries`), forward and backward weighted difference operators $\Delta_\zeta$ and $\nabla_\zeta$, inverse binomial series $\Delta_\zeta^{-k}$ and $\nabla_\zeta^{-k}$, one-sided innovation truncations $\boldsymbol{\varepsilon}_{\zeta, t_0^+}$ and $\boldsymbol{\varepsilon}_{\zeta, t_0^-}$, propagating operators $G_0, G_\infty, H_\zeta$, and series-rearrangement cumulation identities. |
| `Papers.arxiv_2609_17960.FlowRepresentation` | Projected recursions on $X_\zeta$ ($\zeta \ne 0$, $\zeta = \infty$, $\zeta = 0$) and forward/backward flow representations for regular spectral regimes $|\zeta| > 1$ and $0 < |\zeta| < 1$. |
| `Papers.arxiv_2609_17960.SingularFlowRepresentation` | Outward two-branch flow representation for $|\zeta| = 1$ (`mr:thm1` `(iii)`), exact finite-sum reductions, and universal subexponentiality for every initial state $c \in X_\zeta$. |
| `Papers.arxiv_2609_17960.QuasinilpotentFlows` | Quasinilpotent forward and backward flow representations with algebraic-core upstream extensions at $\zeta = \infty$ and $\zeta = 0$ (`mr:thm1` `(iv)–(v)`), and the full-spectrum natural-component flow synthesis. |
| `Papers.arxiv_2609_17960.Examples` | Volterra $\mathrm{AR}(1)$ example $V \mathbf{x}_t + \mathbf{x}_{t-1} = \boldsymbol{\varepsilon}_t$ on $L^2([0, 1]; \mathbb{C})$ ($\sigma(V) = \{0\}$, nontrivial complementary series from $e^{-1/s} \in \mathcal{C}(V)$) and concrete multi-regime diagonal pencil witnesses on $\mathbb{C}^4$. |
| `Papers.arxiv_2609_17960` | Top-level umbrella module re-exporting the paper formalization. |

## Paper-to-Lean Correspondence

| Paper Reference | Description | Lean Declaration(s) |
|:--- |:--- |:--- |
| Section 1 (`in:e1`, `in:e2`, `in:e3`) | $\mathrm{AR}(1)$ equation, subexponential growth, and projected $\mathrm{AR}(1)$ equations | `IsAR1Solution`, `IsSubexponential`, `isSubexponential_iff_forall_exp_bound`, `isSubexponential_iff_limsup_le_one`, `isAR1Solution_iff_components`, `isSubexponential_iff_components` |
| Section 1.3 (`ss:ass`) | Almost-sure subexponentiality of random innovation series | `ae_isSubexponential_of_tsum_lintegral_lt_top`, `ae_isSubexponential_of_summable_integral` |
| Section 2 (`mb:e1`, `mb:e2`) | Local Laurent expansions at $\zeta \ne \infty$ and $\zeta = \infty$, fundamental equations, closed-form singular/regular parts, and spectral projections | `laurentCoeff`, `laurentSingularPart`, `laurentRegularPart`, `left_fundamental_eq`, `right_fundamental_eq`, `laurentSingularPart_eq_inverse_mul`, `laurentRegularPart_eq_inverse_mul`, `inftyLaurentCoeff`, `projX`, `projY`, `projXInfty`, `projYInfty` |
| Section 2 (Global representation) | Global partial-fraction representation of $R(z)$ and projection orthogonality | `resolventAt_eq_sum_laurentSingularPart`, `resolventAt_eq_sum_inverse`, `projX_mul_projX_of_ne`, `sum_projX_add_projXInfty`, `A₀_eq_sum_proj`, `A₁_eq_sum_proj` |
| Section 2, Proposition 1 (`mb:prpsn1`) | Closed spectral subspaces $X_\zeta, Y_\zeta$ and Banach product isomorphisms $X \simeq_L \prod_{\zeta \in \sigma} X_\zeta$, $Y \simeq_L \prod_{\zeta \in \sigma} Y_\zeta$ | `spectralSubspaceX`, `spectralSubspaceY`, `isClosed_spectralSubspaceX`, `isClosed_spectralSubspaceY`, `spectralProductEquivX`, `spectralProductEquivY` |
| Section 4 (`mr:e0b`, `mr:e0f`) | Weighted differences $\Delta_\zeta, \nabla_\zeta$ and inverse binomial series | `fwdWeightedDiff`, `bwdWeightedDiff`, `invBwdWeightedDiff`, `invFwdWeightedDiff`, `truncInnovationPos`, `truncInnovationNeg` |
| Section 4, Lemma 1 (`mr:lem1`) | Algebraic core $\mathcal{C}_G(U)$: subspace structure, $G$-invariance, maximality, bijectivity and unique backward orbits under injectivity, hyperrange comparison, quasinilpotent growth, and nilpotent triviality | `ContinuousLinearMap.algebraicCore`, `ContinuousLinearMap.map_algebraicCore`, `ContinuousLinearMap.le_algebraicCore_of_map_eq`, `ContinuousLinearMap.bijective_restrict_algebraicCore_of_injOn`, `ContinuousLinearMap.algebraicCorePreimageIter`, `ContinuousLinearMap.algebraicCore_eq_hyperrange_of_injective`, `IsQuasinilpotent.tendsto_norm_rpow_of_orbit_ne_zero`, `IsNilpotent.algebraicCore_eq_bot` |
| Section 4, Theorem 1 (`mr:thm1` `(i)–(v)`) | Five-regime flow representations: forward ($|\zeta| > 1$), backward ($0 < |\zeta| < 1$), outward ($|\zeta| = 1$), quasinilpotent forward ($\zeta = \infty$), and quasinilpotent backward ($\zeta = 0$), plus full-spectrum synthesis | `flowRepresentation_gt_one`, `flowRepresentation_lt_one`, `flowRepresentation_unit`, `flowRepresentation_infty`, `flowRepresentation_zero`, `natural_component_flow_decomposition` |
| Section 4, Example 1 (`ex:1`, `mr:e12`) | Volterra $\mathrm{AR}(1)$ process on $L^2([0, 1]; \mathbb{C})$ with $\sigma(V) = \{0\}$ and nontrivial complementary series | `volterra_extendedSpectrum_eq`, `volterra_resolventAt_eq_tsum`, `volterra_backward_flow_formula`, `volterra_nontrivial_complementary_witness`, `multiRegime_all_regimes` |
| Appendix A, Lemma 1 (`sar:lem1` `(i)–(iii)`) | Projected recursions on $X_\zeta$ ($\zeta \ne 0$), $X_\infty$, and $X_0$ | `projected_recursion_finite`, `projected_recursion_infty`, `projected_recursion_zero` |
| Appendix A, Lemma 2 (`sar:lem2` `(i)–(iv)`) | Particular cumulation series in terms of inverse powers of weighted differences | `particularCumulation_eq_invBwdWeightedDiff_gt_one`, `particularCumulation_eq_invFwdWeightedDiff_lt_one`, `particularCumulation_eq_invBwdWeightedDiff_unit_pos`, `particularCumulation_eq_invFwdWeightedDiff_unit_neg` |
