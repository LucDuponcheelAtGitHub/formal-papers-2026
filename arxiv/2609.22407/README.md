# Rectifiability of the Straight Visible Boundary and the Limits of Segment-Based Hardy Criteria

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of H. Abbas and A. Azzouz, *"Rectifiability of the straight visible boundary and the limits of segment-based Hardy criteria"* (`arXiv:2609.22407`).

## Formalization Notes

Source: H. Abbas and A. Azzouz, *"Rectifiability of the straight visible boundary and the limits of segment-based Hardy criteria"*, `arXiv:2609.22407` (`Rectifiability_straight_visible_boundary.tex`, staged preprint source dated 2026-09-18).

### Note

#### 1. Localization / John Condition in Theorem 2.3

* **Source location**: Section 2, Definition of $v_x(c)\text{--}\partial\Omega$ (lines 130–133) and Theorem 2.3 (`\label{thm:visual-criterion}`, lines 151–158) in `Rectifiability_straight_visible_boundary.tex`.
* **Source statement**: Lines 130–133 paraphrase $v_x(c)\text{--}\partial\Omega$ ($c \ge 1$) via unit-speed curves $\gamma : [0, \ell] \to \Omega \cup \{\xi\}$ satisfying $\gamma(0) = x$, $\gamma(\ell) = \xi$, $\ell \le c|x - \xi|$, and $d_\Omega(\gamma(t)) \ge c^{-1}\min\{t, \ell - t\}$ for $0 < t < \ell$. Theorem 2.3 then states that if $\Omega \subset \mathbb{R}^n$ is a domain, $1 < p < \infty$, $0 \le \lambda \le n$, $c \ge 1$, $C > 0$, and
  $$\mathcal{H}^\lambda_\infty\bigl(v_x(c)\text{--}\partial\Omega\bigr) \ge C\,d_\Omega(x)^\lambda \qquad \text{for every } x \in \Omega,$$
  then $\Omega$ admits the $(p, \beta)$-Hardy inequality for all $\beta < p - n + \lambda$.
* **Note**: In Koskela–Lehrbäck (*J. Lond. Math. Soc. (2)* 79(3), 2009, Section 4 and Theorem 1.4), the curve condition is the asymmetric John bound $d_\Omega(\gamma(t)) \ge c^{-1}(\ell - t)$, which at $t = 0$ forces $\ell \le c\,d_\Omega(x)$ and automatically localizes $v_x(c)\text{--}\partial\Omega$ inside $B(x, 2 c\,d_\Omega(x))$. When $d_\Omega(\gamma(t)) \ge c^{-1}(\ell - t)$ is replaced by the symmetric cigar bound $d_\Omega(\gamma(t)) \ge c^{-1}\min\{t, \ell - t\}$ with $\ell \le c|x - \xi|$ and without intersecting with a local ball $B(x, C_0 d_\Omega(x))$, distant boundary pieces can supply the required $\lambda$-content near a small-capacity boundary component where $d_\Omega(x) \to 0$. Concretely, on the punctured upper half-plane $\Omega_{\mathrm{punc}} := \{x \in \mathbb{R}^2 : x_1 > 0 \wedge x \neq (0, 1)\}$, every $x \in \Omega_{\mathrm{punc}}$ sees a horizontal boundary interval on $\mathbb{R} \times \{0\}$ of length comparable to $x_1 \ge d_{\Omega_{\mathrm{punc}}}(x)$ via $4$-cigar segments avoiding $(0, 1)$, so $\mathcal{H}^1_\infty(v_x(4)\text{--}\partial\Omega_{\mathrm{punc}}) \ge \frac{1}{2} d_{\Omega_{\mathrm{punc}}}(x)$ for all $x \in \Omega_{\mathrm{punc}}$, whereas logarithmic radial cutoffs around the isolated puncture $(0, 1)$ violate the $(2, 0)$-Hardy inequality ($p = 2$, $\lambda = 1$, $\beta = 0 < 2 - 2 + 1 = 1$).
* **Formal counterexamples (proved under standard Lean axioms)**: In `Papers/arxiv_2609_22407/PuncturedHalfPlane.lean` and `Papers/arxiv_2609_22407/VisualErratum.lean`:
  * `Papers.arxiv_2609_22407.isDomain_puncturedHalfPlane`: $\Omega_{\mathrm{punc}} \subsetneq \mathbb{R}^2$ is an open, connected, nonempty proper planar domain;
  * `Papers.arxiv_2609_22407.unlocalizedVisualBoundaryContentCondition_puncturedHalfPlane`: $\Omega_{\mathrm{punc}}$ satisfies the literal unlocalized visual boundary condition at $c = 4$, $\lambda = 1$, $C = 1/2$;
  * `Papers.arxiv_2609_22407.not_visualBoundaryContentCondition_puncturedHalfPlane`: $\Omega_{\mathrm{punc}}$ fails the localized visual boundary condition near $(0, 1)$ for all $(c, C, C_0)$;
  * `Papers.arxiv_2609_22407.not_admitsWeightedHardy_puncturedHalfPlane`, `Papers.arxiv_2609_22407.errata_unlocalized_visual_criterion_counterexample`, and `Papers.arxiv_2609_22407.not_unlocalized_visual_criterion`: $\Omega_{\mathrm{punc}}$ does not admit the $(2, 0)$-Hardy inequality, giving a counterexample to the unlocalized statement.
* **Adjusted formulations**: Both natural formulations of Koskela–Lehrbäck's criterion hold and are formalized in `Papers/arxiv_2609_22407/Scope.lean`:
  1. Localizing the cigar visual boundary to $B(x, C_0 d_\Omega(x))$ ($C_0 \ge 2$): `Papers.arxiv_2609_22407.koskela_lehrback_visual_criterion` and `Papers.arxiv_2609_22407.admitsWeightedHardy_of_visualBoundaryContentCondition` (matching the localization already used in `\eqref{eq:str-hypothesis}` of the paper).
  2. Using the John-curve visual boundary $v^{\mathrm{John}}_x(c)\text{--}\partial\Omega$: `Papers.arxiv_2609_22407.koskela_lehrback_johnVisual_criterion`.

#### 2. Endpoint $C_0 = 1$ in Corollary 4.4

* **Source location**: Section 4.1, Corollary 4.4, `Rectifiability_straight_visible_boundary.tex`, lines 358–368.
* **Source statement**: For $\Omega = B(x_0, R)$, every $x \in \Omega$, and every $C_0 \ge 1$, the source states that
  $$\mathcal{H}^{n-1}_\infty\bigl(\partial^{\mathrm{str}}_{x, 1/C_0}\Omega \cap B(x, C_0 d_\Omega(x))\bigr) \asymp d_\Omega(x)^{n-1},$$
  so that the segment-based hypothesis `\eqref{eq:str-hypothesis}` holds with $\lambda = n - 1$.
* **Note**: In Section 2 (`Rectifiability_straight_visible_boundary.tex`, line 109), $B(x, r)$ is defined as the **open** Euclidean ball $\{y \in \mathbb{R}^n : |x - y| < r\}$, and $d_\Omega(x) := \mathrm{dist}(x, \partial\Omega)$. Every point $\xi \in \partial\Omega$ satisfies $|x - \xi| \ge d_\Omega(x)$, so $\partial\Omega \cap B(x, d_\Omega(x)) = \emptyset$. Because $\partial^{\mathrm{str}}_{x, 1}\Omega \subseteq \partial\Omega$, at the endpoint $C_0 = 1$ we have
  $$\partial^{\mathrm{str}}_{x, 1}\Omega \cap B(x, 1 \cdot d_\Omega(x)) = \emptyset, \qquad \mathcal{H}^{n-1}_\infty\bigl(\partial^{\mathrm{str}}_{x, 1}\Omega \cap B(x, d_\Omega(x))\bigr) = 0,$$
  whereas $d_\Omega(x)^{n-1} = (R - |x - x_0|)^{n-1} > 0$ for every $x \in B(x_0, R)$. Thus the stated lower comparability fails at $C_0 = 1$ (and `\eqref{eq:str-hypothesis}` requires $C_0 \ge 2$).
* **Formal counterexamples (proved under standard Lean axioms)**: For every dimension $n = k + 1 \ge 1$, center $x_0 \in \mathbb{R}^{k+1}$, radius $R > 0$, interior point $x \in B(x_0, R)$, and positive constant $c_0 > 0$, `Papers/arxiv_2609_22407/ConvexBalls.lean` proves:
  * `Papers.arxiv_2609_22407.errata_ball_straightVisibleBoundary_empty_at_one`: the intersection $\partial^{\mathrm{str}}_{x, 1} B(x_0, R) \cap B(x, 1 \cdot d_\Omega(x))$ is empty;
  * `Papers.arxiv_2609_22407.errata_ball_straightVisibleBoundary_content_zero_at_one`: its $k$-dimensional open-ball Hausdorff content is $0$;
  * `Papers.arxiv_2609_22407.errata_not_ball_straightVisibleBoundary_lower_at_one`: the lower content inequality with any constant $c_0 > 0$ is false at $C_0 = 1$.
* **Formalization**: Requiring $C_0 > 1$ restores the two-sided comparability $\asymp d_\Omega(x)^{n-1}$ with positive constants $0 < c_1 \le c_2$ depending only on $(n, C_0)$, proved in `Papers.arxiv_2609_22407.ball_straightVisibleBoundary_content_asymp` and `Papers.arxiv_2609_22407.ball_straightVisibleBoundary_content_asymp_of_dim_pos`; for $C_0 \ge 2$, the global segment-based content condition `\eqref{eq:str-hypothesis}` holds (`Papers.arxiv_2609_22407.ball_straightVisibilityContentCondition` and `Papers.arxiv_2609_22407.ball_straightVisibilityContentCondition_of_dim_pos`).

## Source & Attribution

- **Title**: *Rectifiability of the straight visible boundary and the limits of segment-based Hardy criteria*
- **Author(s)**: H. Abbas, A. Azzouz
- **Copyright**: Copyright © 2026 H. Abbas, A. Azzouz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.22407 (`arXiv:2609.22407v1`, staged preprint source dated 2026-09-18); arXiv math.CA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All geometric, measure-theoretic, and analytic constructions and theorems of the paper are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), while the weighted $(p, \beta)$-Hardy inequality sufficiency conclusions build on the two published external criteria cited as black boxes in Section 2 of the paper:

- **Proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)**:
  - Proper Euclidean domains (`IsDomain`), half-open segments $[x, \xi)$, directly visible boundaries $\partial^{\mathrm{dir}}_x\Omega$, quantitatively straight visible boundaries $\partial^{\mathrm{str}}_{x,\alpha}\Omega$, Koskela–Lehrbäck cigar and John visual boundaries, and the inclusion $\partial^{\mathrm{str}}_{x,\alpha}\Omega \subseteq v_x(\alpha^{-1})\text{--}\partial\Omega$ for $\alpha \in (0, 1]$.
  - Interior ball containment (`ball_of_straightVisible`) and interior truncated cone extraction (`cone_of_straightVisible`) along quantitatively straight visible segments.
  - Lipschitz graph containment, countable $(n - 1)$-rectifiability, $(n - 1)$-dimensional Euclidean and unnormalized Hausdorff measure bounds, and vanishing supercritical $s$-dimensional Hausdorff content and measure ($s > n - 1$) for cone-avoiding sets (`lipschitzGraph_of_cone_disjoint`, `lipschitzGraph_of_diam_lt_and_cone_disjoint`) and for localized quantitatively straight visible boundaries $\partial^{\mathrm{str}}_{x,\alpha}\Omega \cap B(x, C_0 d_\Omega(x))$ (`rectifiable_straightVisibleBoundary` and its standalone corollaries).
  - Radius normalization (`frontier_ballHausdorffContent_two_mul_le`, `radius_normalization`) and supercritical unsatisfiability ($\lambda > n - 1$) of the segment-based visibility content condition (`dichotomy_straightVisibility_pointwise_unsatisfiable`, `dichotomy_straightVisibility_unsatisfiable`, `not_exists_domain_straightVisibilityContentCondition`).
  - Sharpness of the critical exponent $\lambda = n - 1$ on convex domains (`frontier_inter_ball_subset_straightVisibleBoundary_of_convex`), Euclidean balls (`ball_straightVisibleBoundary_content_asymp` and `ball_straightVisibleBoundary_content_asymp_of_dim_pos` for $C_0 > 1$, `ball_straightVisibilityContentCondition` for $C_0 \ge 2$, together with endpoint counterexamples at $C_0 = 1$), and Lipschitz graph epigraphs (`lipschitzEpigraph_frontierDist_bounds`, `lipschitzEpigraph_straightVisible_and_content`, `lipschitzEpigraph_straightVisibilityContentCondition`).
  - Strictness of the inclusion $\partial^{\mathrm{str}}_{x,\alpha}\Omega \subset v_x(\alpha^{-1})\text{--}\partial\Omega$ at a single boundary point via the planar tooth domain (`exists_strict_visualBoundary_witness`).
  - The radial graph property of raw straight visibility (`directVisibleBoundary_radial_injective`), subcritical validity of Problem 6.2(b) (`rawVisibilityHardyProblem_of_le` via Lehrbäck's criterion), and refutation of Problem 6.2(a) above the ambient dimension $\lambda > n$ (`not_rawVisibilityContentProblem_of_dim_lt`).
  - Planar punctured half-plane counterexample (`errata_unlocalized_visual_criterion_counterexample`, `not_unlocalized_visual_criterion`) demonstrating that the symmetric cigar definition of $v_x(c)\text{--}\partial\Omega$ in Theorem 2.3 requires localization to $B(x, C_0 d_\Omega(x))$ (or the John condition of Koskela–Lehrbäck 2009).
- **Imported published external pillars (`PaperLib.Analysis.Sobolev.HardyContentCriteria`)**:
  - `MeasureTheory.lehrback_weightedHardy_of_hausdorffContent` (J. Lehrbäck, *Proc. Amer. Math. Soc.* 142(5), 2014, 1705–1715, Theorem 1.2: boundary density criterion for $0 \le \lambda \le n - 1$) and `MeasureTheory.koskelaLehrback_weightedHardy_of_visualBoundary` (P. Koskela and J. Lehrbäck, *J. Lond. Math. Soc. (2)* 79(3), 2009, 757–779, Theorem 1.4: localized visual boundary criterion for $0 \le \lambda \le n$), which underlie `lehrback_density_criterion`, `koskela_lehrback_visual_criterion`, `koskela_lehrback_johnVisual_criterion`, `dichotomy_straightVisibility_redundant`, `dichotomy_straightVisibility`, `raw_visibility_subcritical`, and `rawVisibilityHardyProblem_of_le`.
- **Open problems**:
  - Problem 6.2 (`\label{prob:raw-fractal}` for $\lambda > n - 1$) is formalized as `Prop` definitions `RawVisibilityContentProblem` and `RawVisibilityHardyProblem` (`rawVisibilityContentProblem_iff`, `rawVisibilityHardyProblem_iff`).

## Module Structure

| Module | Contents |
|:--- |:--- |
| `Papers.arxiv_2609_22407` | Top-level umbrella re-exporting all eight paper submodules (`Papers/arxiv_2609_22407.lean`). |
| `Papers.arxiv_2609_22407.Basic` | Proper Euclidean domains (`IsDomain`), half-open segments (`halfOpenSegment`), visible boundaries, visual-boundary inclusion, Hausdorff-content conditions, Remark 2.4 exponent-range characterizations, and unit-disk non-vacuity (`Papers/arxiv_2609_22407/Basic.lean`). |
| `Papers.arxiv_2609_22407.Rectifiability` | Interior balls (`ball_of_straightVisible`) and truncated cones (`cone_of_straightVisible`), cone avoidance to Lipschitz graphs (`lipschitzGraph_of_cone_disjoint`, `lipschitzGraph_of_diam_lt_and_cone_disjoint`), countable $(n - 1)$-rectifiability, $(n - 1)$-measure bounds, and supercritical nullity (`rectifiable_straightVisibleBoundary` and corollaries) (`Papers/arxiv_2609_22407/Rectifiability.lean`). |
| `Papers.arxiv_2609_22407.PuncturedHalfPlane` | Punctured upper half-plane $\Omega_{\mathrm{punc}} = \mathbb{R}^2_+ \setminus \{(0, 1)\}$, frontier distance, satisfaction of unlocalized visual $1$-content, and failure of localized visual $1$-content (`Papers/arxiv_2609_22407/PuncturedHalfPlane.lean`). |
| `Papers.arxiv_2609_22407.VisualErratum` | Logarithmic radial cutoff test family around $(0, 1)$ refuting `AdmitsWeightedHardy puncturedHalfPlane 2 0` and the unlocalized paraphrase of Theorem 2.3 (`Papers/arxiv_2609_22407/VisualErratum.lean`). |
| `Papers.arxiv_2609_22407.Scope` | Lehrbäck and Koskela–Lehrbäck Hardy criteria (`lehrback_density_criterion`, `koskela_lehrback_visual_criterion`, `koskela_lehrback_johnVisual_criterion`), radius normalization (`radius_normalization`), segment-based dichotomy (`dichotomy_straightVisibility`), subcritical raw visibility (`raw_visibility_subcritical`), radial graph injectivity (`directVisibleBoundary_radial_injective`), and Problem 6.2 (`Papers/arxiv_2609_22407/Scope.lean`). |
| `Papers.arxiv_2609_22407.ConvexBalls` | Critical-exponent attainment $\lambda = n - 1$ on convex domains (`frontier_inter_ball_subset_straightVisibleBoundary_of_convex`) and open Euclidean balls (`ball_straightVisibleBoundary_content_asymp`, `ball_straightVisibilityContentCondition`, plus $C_0 = 1$ endpoint counterexamples) (`Papers/arxiv_2609_22407/ConvexBalls.lean`). |
| `Papers.arxiv_2609_22407.LipschitzEpigraphs` | Critical-exponent attainment $\lambda = n - 1$ on global $L$-Lipschitz epigraphs (`lipschitzEpigraph_frontierDist_bounds`, `lipschitzEpigraph_straightVisible_and_content`, `lipschitzEpigraph_straightVisibilityContentCondition`) (`Papers/arxiv_2609_22407/LipschitzEpigraphs.lean`). |
| `Papers.arxiv_2609_22407.Strictness` | Planar tooth domain (`toothDomain`) and single-point separation between direct visibility, quantitative straight visibility, and Koskela–Lehrbäck visual visibility (`exists_strict_visualBoundary_witness`) (`Papers/arxiv_2609_22407/Strictness.lean`). |

## Source Correspondence

| Source Item (`Rectifiability_straight_visible_boundary.tex`) | Lean Declaration(s) in `Papers.arxiv_2609_22407` |
|:--- |:--- |
| Section 1, Main Theorem (lines 86–98) | `rectifiable_straightVisibleBoundary`, `countablyRectifiable_straightVisibleBoundary`, `euclideanHausdorffMeasure_straightVisibleBoundary_le`, `hausdorffContent_straightVisibleBoundary_eq_zero_of_lt` |
| Section 2, Definition 2.1 & `\eqref{eq:str-in-visual}` | `halfOpenSegment`, `directVisibleBoundary`, `straightVisibleBoundary`, `straightVisibleBoundary_subset_visualBoundary`, `straightVisibleBoundary_subset_visualBoundary_of_isDomain` |
| Section 2, Theorem 2.2 | `lehrback_density_criterion`, `admitsWeightedHardy_of_boundaryDensityCondition` |
| Section 2, Theorem 2.3 | `koskela_lehrback_visual_criterion`, `admitsWeightedHardy_of_visualBoundaryContentCondition`, `koskela_lehrback_johnVisual_criterion`; see `## Formalization Notes` and `VisualErratum` for the unlocalized statement |
| Section 2, Remark 2.4 | `hardyExponent_lt_sub_one_of_le`, `exists_critical_hardyExponent_iff`, `nonpos_hardyExponent_subcritical`, `classical_hardyExponent_subcritical` |
| Section 3, Lemma 3.1 & `\eqref{eq:ball-in-omega}` | `ball_of_straightVisible`, `cone_of_straightVisible` |
| Section 3, Lemma 3.2 | `lipschitzGraph_of_cone_disjoint`, `lipschitzGraph_of_diam_lt_and_cone_disjoint` |
| Section 3, Theorem 3.3 | `rectifiable_straightVisibleBoundary` |
| Section 4, Lemma 4.1 | `frontier_ballHausdorffContent_two_mul_le`, `radius_normalization` |
| Section 4, Theorem 4.2 & `\eqref{eq:str-hypothesis}` | `dichotomy_straightVisibility_pointwise_unsatisfiable`, `dichotomy_straightVisibility_unsatisfiable`, `not_exists_domain_straightVisibilityContentCondition`, `dichotomy_straightVisibility_redundant`, `dichotomy_straightVisibility` |
| Section 4.1, Proposition 4.3 | `frontier_inter_ball_subset_straightVisibleBoundary_of_convex`, `frontier_inter_ball_subset_straightVisibleBoundary_of_bounded_convex` |
| Section 4.1, Corollary 4.4 | `ball_straightVisibleBoundary_content_asymp`, `ball_straightVisibleBoundary_content_asymp_of_dim_pos` ($C_0 > 1$), `ball_straightVisibilityContentCondition`, `ball_straightVisibilityContentCondition_of_dim_pos` ($C_0 \ge 2$); see `## Formalization Notes` for $C_0 = 1$ |
| Section 4.1, Proposition 4.5 | `lipschitzEpigraph`, `lipschitzEpigraphCap`, `isDomain_lipschitzEpigraph`, `lipschitzEpigraph_frontierDist_bounds`, `lipschitzEpigraph_straightVisible_and_content`, `lipschitzEpigraph_straightVisibilityContentCondition` |
| Section 5, Proposition 5.1 | `toothDomain`, `toothBasePoint`, `toothBoundaryPoint`, `toothBoundaryPoint_mem_directVisibleBoundary`, `toothBoundaryPoint_notMem_straightVisibleBoundary`, `toothBoundaryPoint_mem_visualBoundary`, `exists_strict_visualBoundary_witness` |
| Section 6, Proposition 6.1 & `\eqref{eq:raw-hypothesis}` | `raw_visibility_subcritical`, `admitsWeightedHardy_of_rawVisibility` |
| Section 6, Radial Graph Property & Problem 6.2 | `notMem_directVisibleBoundary_of_ray`, `directVisibleBoundary_radial_injective`, `RawVisibilityContentProblem`, `RawVisibilityHardyProblem`, `rawVisibilityHardyProblem_of_le`, `not_rawVisibilityContentProblem_of_dim_lt` |
