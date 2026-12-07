# Formalization of `arXiv:2604.23871v5`

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Nikolaj M. Glazunov, *"On optimization on ravine functions. Minkowski-Cohn moduli surface in Cohn parameterization"* (`arXiv:2604.23871v5`), proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All references below are to the compiled LaTeX source
`Revine_Functions_Preprint1_v4.tex` (`arXiv:2604.23871v5`).

### 1. Ordering Hypothesis in the Right-Hand Derivative Secant Bound (§1.2, lines 172–176)

- **Source location**: Section 1.2 (*On convex functions*), unnumbered display equation on lines 172–176 of `Revine_Functions_Preprint1_v4.tex` (`arXiv:2604.23871v5`).
- **Note**: For a convex function $f$ on an open interval $(a, b)$ and points $x_0, x_1, x_2 \in (a, b)$, the source writes
  $$f'(x_0 + 0) \ge \varphi_2(f)(x_2, x_0) = \frac{f(x_2) - f(x_0)}{x_2 - x_0}$$
  without stating the ordering hypothesis $x_2 < x_0$. When $x_2 > x_0$, convexity of $f$ yields the opposite inequality $f'(x_0 + 0) \le \varphi_2(f)(x_2, x_0)$, which is strict whenever $f$ is strictly convex.
- **Compiling Lean counterexample**: `Papers.arxiv_2604_23871.counterexample_rightDeriv_ge_diffQuot_Ioo` in `Papers/arxiv_2604_23871/ConvexOneSidedDeriv.lean` instantiates $f(x) = x^2$ on $(-1, 1)$ at $x_0 = 0$, $x_1 = 1/4$, and $x_2 = 1/2$, proving $f'(0 + 0) = 0 < 1/2 = \varphi_2(f)(1/2, 0)$.
- **Amended statements**: Both sharp directional inequalities are proved in `Papers/arxiv_2604_23871/ConvexOneSidedDeriv.lean`:
  - `convexOn_diffQuot_le_rightDeriv_of_lt` (for $x_2 < x_0$): $\varphi_2(f)(x_2, x_0) \le f'(x_0 + 0)$.
  - `convexOn_rightDeriv_le_diffQuot_of_lt` (for $x_0 < x_2$): $f'(x_0 + 0) \le \varphi_2(f)(x_2, x_0)$.

### Minor Notational Normalizations

The following typographical slips in `Revine_Functions_Preprint1_v4.tex` (`arXiv:2604.23871v5`) are normalized silently in the formalization:
- **§1.1, line 119**: The image of $(x_1, \ldots, x_n)$ under $f = (f_1, \ldots, f_n)$ is written $(f(x_1), \ldots, f(x_n))$ rather than $(f_1(x_1, \ldots, x_n), \ldots, f_n(x_1, \ldots, x_n))$.
- **§1.3, lines 196, 213, 216**: The boundary hyperplane of the $m$-dimensional upper half-space $\mathbb{H}^m$ is written $\partial \mathbb{H}^n$ instead of $\partial \mathbb{H}^m$.
- **§2.1, lines 278–279**: Both *Watson balls* and *Davis balls* are printed with the same exponent range $p_0 > p \ge 2$. `IsWatsonBall` preserves the printed predicate $2 \le p < p_0$ alongside `IsSubquadraticMinkowskiBall` for the complementary range $1 \le p < 2$.

## Source & Attribution

- **Title**: *On optimization on ravine functions. Minkowski-Cohn moduli surface in Cohn parameterization*
- **Author(s)**: Nikolaj M. Glazunov
- **Copyright**: Copyright © 2026 Nikolaj M. Glazunov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.23871 (`arXiv:2604.23871v5`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all definitions, examples, lemmas, and theorems in Sections 1.1–1.4 (including the §1 introduction) and Section 2 of `Revine_Functions_Preprint1_v4.tex` (`arXiv:2604.23871v5`) under standard Lean axioms:

1. **Euclidean topology, smooth functions & manifolds, convexity, and manifolds with boundary/corners (§1.1–1.4)**:
   - Closed and open rectangles in $\mathbb{R}^n$, rectangle characterizations of open and closed Euclidean subsets, and homeomorphism criteria.
   - Equivalence between $C^\infty$ smoothness (`ContDiffOn ℝ ∞`) on open Euclidean sets and continuous coordinate partial derivatives of all orders (`HasContinuousPartialDerivsOn`), open unit balls $B^n$, open cells (via Brouwer's invariance of domain), and equivalence between countable open-cell atlases and Mathlib smooth $n$-manifolds (`IsManifold (𝓡 n) ∞`).
   - First and second difference quotients $\varphi_2(f)$ and $\varphi_3(f)$, characterization of convexity on $(a, b)$ via $\varphi_3(f) \ge 0$, right- and left-hand derivatives $f'(x_0 \pm 0)$, directional secant inequalities (including a counterexample and amended bounds documented in `## Formalization Notes`), and equivalence of convexity with monotone one-sided derivatives.
   - Upper half-space $\mathbb{H}^m$ and chartwise boundary characterization on smooth manifolds with boundary (`IsManifold (𝓡∂ m) ∞`), finite convex combinations, corner model spaces $\mathbb{H}^{n,k}$, and $C^m$ manifold-with-corners structures (`IsManifold (𝓡c n) m`) on nondegenerate closed rectangles.
2. **Minkowski-Cohn moduli surface and Cohn curve iteration (§2)**:
   - $p$-Minkowski balls $D_p$ and circles $\partial D_p$ (convexity and compactness for $p \ge 1$) and ball exponent regimes (Watson, Davis, and Mordell-Chebyshev balls).
   - Cohn boundary points $(x_1, y_1)$ and $(-x_2, y_2)$ on $\partial D_p$ with slopes $\tau, \sigma$, the Minkowski-Cohn moduli function $\Delta_p(\tau, \sigma) = (\tau + \sigma)(1 + \tau^p)^{-1/p}(1 + \sigma^p)^{-1/p}$, and its identification with the $2 \times 2$ lattice basis determinant.
   - Existence and uniqueness of the boundary endpoints $\tau_p \in (0, 1)$ solving $2(1 - \tau_p)^p = 1 + \tau_p^p$ and $\sigma_p = (2^p - 1)^{1/p}$ for $p > 1$, corner evaluations $\Delta_p(0, \sigma_p)$ and $\Delta_p(\tau_p, 1)$, and the $C^m$ $2$-manifold-with-corners structure on $\mathcal{M}_p = R_p = [0, \tau_p] \times [1, \sigma_p]$.
   - Implicit existence, uniqueness, geometric interpretation, and strict monotonicity of the Cohn constraint curve $\sigma_\tau \in [1, \sigma_p]$ solving $A^p + B^p = 1$ on $[0, \tau_p]$, iterative fixed-point formulas (Lemmas 2 and 3), global monotone convergence of the iteration from every starting point $\sigma_0 \in [1, \sigma_p]$, and explicit verification at the quadratic/hexagonal benchmark $p = 2$ ($\tau_2 = 2 - \sqrt{3}$, $\sigma_2 = \sqrt{3}$, $\Delta_2(0, \sigma_2) = \Delta_2(\tau_2, 1) = \sqrt{3}/2$).

Section 1.5 (*On one class of ravine functions*, presenting Shor's ravine angle inequality and Zhurbenko's Example 2 $F_p = \max\{f_p, g_p\}$) is expository and is not formalized. As noted in the introduction of `arXiv:2604.23871v5`, the second and third (Malyshev) parameterizations of the Minkowski-Cohn surface are deferred by the author to a subsequent paper and do not appear in this source.

## Section-to-Module Map

| Source section (`Revine_Functions_Preprint1_v4.tex`) | Lean module | Main formalized results |
|:--- |:--- |:--- |
| §1 intro (lines 85–105) | `Papers/arxiv_2604_23871/EuclideanRectangles.lean` | `closedRectangle`, `openRectangle`, `isOpen_euclidean_iff_forall_mem_openRectangle`, `isClosed_euclidean_iff_compl_openRectangle`, `homeomorph_iff_exists_inverse` |
| §1.1 (lines 108–121) | `Papers/arxiv_2604_23871/SmoothFunctions.lean` | `partialDeriv`, `HasContinuousPartialDerivsOn`, `contDiffOn_infty_iff_forall_hasContinuousPartialDerivsOn`, `contDiffOn_infty_euclidean_iff_coord` |
| §1.1 (lines 123–139) | `Papers/arxiv_2604_23871/SmoothManifolds.lean` | `openUnitBall`, `IsOpenCell`, `IsOpenCell.isOpen`, `exists_isManifold_of_openCell_cover`, `exists_countable_openCell_cover_of_isManifold` |
| §1.2 (lines 141–186) | `Papers/arxiv_2604_23871/ConvexOneSidedDeriv.lean` | `diffQuot`, `secondDiffQuot`, `convexOn_Ioo_iff_nonneg_secondDiffQuot`, `rightDeriv`, `leftDeriv`, `convexOn_diffQuot_le_rightDeriv_of_lt`, `convexOn_rightDeriv_le_diffQuot_of_lt`, `convexOn_leftDeriv_le_rightDeriv`, `convexOn_Ioo_iff_oneSidedDeriv_monotone`, `counterexample_rightDeriv_ge_diffQuot_Ioo` |
| §1.3–1.4 (lines 187–234) | `Papers/arxiv_2604_23871/BoundaryAndCorners.lean` | `upperHalfSpace`, `upperHalfSpaceBoundary`, `isBoundaryPoint_iff_forall_chart`, `convex_iff_forall_convexComb`, `CornerSpace`, `modelWithCornersCornerSpace`, `closedRectangleChartedSpace`, `isManifold_closedRectangle` |
| §2.1–2.2 (lines 263–357) | `Papers/arxiv_2604_23871/MinkowskiCohnSurface.lean` | `minkowskiBall`, `convex_minkowskiBall`, `cohnFirstPoint`, `cohnSecondPoint`, `cohnFirstPoint_slope`, `cohnSecondPoint_slope`, `minkowskiCohnModuli`, `minkowskiCohnModuli_eq_det`, `sigmaEndpoint`, `existsUnique_tauEndpoint`, `tauEndpoint`, `minkowskiCohnDomain`, `isManifold_minkowskiCohnDomain` |
| §2.2 (lines 358–393) | `Papers/arxiv_2604_23871/CohnCurveIteration.lean` | `cohnCoordA`, `cohnCoordB`, `cohnConstraint`, `cohnConstraint_iff_add_mem_minkowskiCircle`, `existsUnique_cohnCurve`, `cohnCurve`, `strictAntiOn_cohnCurve`, `cohnCurve_fixedPoint`, `cohnIterStep_strictMonoOn`, `cohnIterSeq_succ`, `tendsto_cohnIterSeq`, `tauEndpoint_two`, `sigmaEndpoint_two`, `minkowskiCohnModuli_two_endpoints` |
| Umbrella export | `Papers/arxiv_2604_23871.lean` | Re-exports all seven modules under `Papers.arxiv_2604_23871` |
