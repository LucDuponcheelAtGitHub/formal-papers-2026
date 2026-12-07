# An Optimization Problem for Triangles (`arXiv:2605.12985`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Tommy Murphy and Kevin Tran, *An optimization problem for triangles*
(`arXiv:2605.12985`, `mtfinal.tex`), proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The items below record mathematical discrepancies found in the compiled LaTeX source
`mtfinal.tex` (`arXiv:2605.12985`) together with verified Lean 4
counterexamples on genuine planar triangles (`Affine.Triangle ℝ Plane`) and the amended statements
proved in this formalization.

---

### 1. Local minima on $\Delta$ vs. on $\partial\Delta$ in obtuse case (ii) (Section 1 & Section 3)

- **Source location**: `mtfinal.tex`, Section 1 (Main Theorem, lines 86–88; definition of $\varphi$ on $\Delta$, line 80) and Section 3 (line 134).
- **Note**: The Main Theorem introduces $\varphi : \Delta \to \mathbb{R}$ on the closed solid
  triangle $\Delta$ and states that in obtuse case (ii), $\varphi$ has "four local maxima and four
  local minima" (and Section 3 concludes at $b < 1/\sqrt{8}$ that $x_0 = 1/2$ "must be a local
  minima" realizing case (ii)). While this holds for the boundary restriction
  $\varphi|_{\partial\Delta}$ (as clarified at the end of the Section 4 proof, "on the boundary of
  $\Delta$"), it does not hold on the full 2D closed triangle $\Delta$: at any interior point
  $(x_0, 0)$ of an edge ($0 < x_0 < 1$, opposite vertex $(a, b)$ with $b > 0$), moving orthogonally
  into the interior of $\Delta$ strictly decreases $\varphi$ since
  $$\frac{\partial}{\partial y}\bigl(\varphi(x, y)^2\bigr)\Big|_{y=0} = -2 b x^2 (1 - x)^2 < 0.$$
  Consequently, on $\Delta$, a 1D local minimum along an open edge is a saddle point rather than a
  2D local minimum, and $\varphi : \Delta \to \mathbb{R}$ always has exactly **three** local minima
  (the three vertices), even in obtuse case (ii). (Conversely, every 1D local maximum on an open edge
  remains a 2D local maximum on $\Delta$.)
- **Also omitted from Main Theorem**: Right triangles are omitted from the statement of the Main
  Theorem; they always satisfy case (i) (3 local maxima and 3 local minima on both $\partial\Delta$
  and $\Delta$).
- **Counterexample**: `obtuse_case_two_not_2d_local_min_counterexample` (and
  `obtuseCaseTwoWitnessTriangle_extrema_ncard`) in [`Main.lean`](Papers/arxiv_2605_12985/Main.lean) constructs the obtuse
  isosceles triangle `obtuseCaseTwoWitnessTriangle` with vertices $(0,0), (1,0), (1/2, 1/5)$
  ($b = 1/5 < 1/\sqrt{8}$), proves that the base midpoint $(1/2, 0)$ belongs to
  `boundaryLocalMinSet`, yet for every $y \in (0, 1/5)$, $(1/2, y) \in \Delta$ satisfies
  $\varphi(1/2, y) < \varphi(1/2, 0)$, so `¬IsLocalMinOn (triDistProd t) (triangleHull t) !₂[1/2, 0]`
  and `(triangleLocalMinSet t).ncard = 3`.
- **Amended statements**: `main_theorem_obtuse_boundary` (4 maxima and 4 minima on
  `frontier (triangleHull t)` in case (ii)), `main_theorem_obtuse_triangleHull` (3 or 4 maxima and
  always 3 vertex minima on `triangleHull t`), and `main_theorem_right` in [`Main.lean`](Papers/arxiv_2605_12985/Main.lean);
  `not_isLocalMinOn_triDistProd_triangleOpenSide` and `localMinSet_triangleHull_eq` in
  [`BoundaryExtrema.lean`](Papers/arxiv_2605_12985/BoundaryExtrema.lean).

---

### 2. Factor of $1/2$ in the second derivative on the isosceles base (Section 3)

- **Source location**: `mtfinal.tex`, Section 3, display equation after Eq. (3.1) (line 131).
- **Note**: At the two off-center critical points $\tilde{x} = x_1, x_2$ of the base side
  ($a = 1/2$, $0 < b < 1/\sqrt{8}$), the paper writes
  $$\varphi''(\tilde{x}) = -3 d_{\tilde{x}}^{-1}(1 - 2\tilde{x})^2 < 0.$$
  Differentiating $\varphi'(x) = (1 - 2x)\bigl(d_x^2 - \tfrac{1}{2}x(1-x)\bigr)/d_x$ at a root
  of the quadratic factor actually gives
  $$\varphi''(\tilde{x}) = -\frac{3}{2} d_{\tilde{x}}^{-1}(1 - 2\tilde{x})^2 < 0.$$
  The strict negativity conclusion $\varphi''(\tilde{x}) < 0$ remains unaffected.
- **Counterexample**: `isosceles_second_deriv_counterexample` in [`Isosceles.lean`](Papers/arxiv_2605_12985/Isosceles.lean)
  evaluates at $b = 1/5 < 1/\sqrt{8}$ and $\tilde{x} = x_1 = \text{isoscelesLeftCrit}(1/5)$,
  proving `deriv (deriv (edgePhi (1 / 2) (1 / 5))) x₁ ≠ -3 * (edgeDx (1 / 2) (1 / 5) x₁)⁻¹ * (1 - 2 * x₁)^2`.
- **Formalized statement**: `second_deriv_edgePhi_isoscelesBase` in [`Isosceles.lean`](Papers/arxiv_2605_12985/Isosceles.lean).

---

### 3. Coordinate range and cubic equation on the legs of an isosceles triangle (Section 3)

- **Source location**: `mtfinal.tex`, Section 3, lines 138–164 (including Eq. (3.3)).
- **Discrepancies**:
  1. **Adapted coordinate range (line 138)**: When $\Delta$ is isosceles with $AB = BC$ and
     coordinates are adapted to the leg $AB$ ($A = (0,0)$, $B = (1,0)$, $C = (a,b)$ with $b > 0$),
     the paper states $0 < a < 1$. Since $|BC| = 1$ gives $b^2 = 2a - a^2 > 0$, the full geometric
     range is $0 < a < 2$: acute apex $\angle B < \pi/2$ corresponds to $0 < a < 1$, right apex
     $\angle B = \pi/2$ to $a = 1$, and obtuse apex $\angle B > \pi/2$ — including the entire case
     (ii) regime $b_{\mathrm{base}} < 1/\sqrt{8} \iff 4/3 < a < 2$ — corresponds to $1 < a < 2$.
  2. **Leg-side cubic equation (lines 148–164)**: Substituting $b^2 = 2a - a^2$ into the critical-point
     equation yields $-3x^3 + (5a+2)x^2 - 7ax + 2a = 0$, i.e.,
     $$g_{\mathrm{true}}(x) = x^3 - \frac{5a+2}{3} x^2 + \frac{7a}{3} x - \frac{2a}{3},$$
     rather than the paper's $g(x) = x^3 - \frac{5a+1}{3} x^2 + \frac{7a}{3} x - \frac{2a}{3}$.
     The `5a+1` slip propagates into the derivative discriminant condition $25a^2 - 53a + 1 > 0$
     (which for $g_{\mathrm{true}}$ is $25a^2 - 43a + 4 > 0$), the smaller critical point $x_1$, and
     the expression for the local-maximum value.
- **Counterexamples**:
  - `isosceles_leg_coord_a_ge_one_counterexample` in [`Isosceles.lean`](Papers/arxiv_2605_12985/Isosceles.lean) constructs
    the explicit obtuse isosceles triangle `obtuseIsoscelesWitness` with vertices
    $(0,0), (1,0), (3/2, \sqrt{3}/2)$ ($|AB| = |BC| = 1$) and proves `adaptedA = 3 / 2`, so
    `¬(adaptedA < 1)`.
  - `isosceles_paper_cubic_counterexample` in [`Isosceles.lean`](Papers/arxiv_2605_12985/Isosceles.lean) proves for the
    equilateral leg ($a = 1/2$, $b = \sqrt{3}/2$) that $x = 1/2$ is a genuine critical point
    (`deriv (edgePhi (1 / 2) (√3 / 2)) (1 / 2) = 0`) and root of `isoscelesLegCubic (1 / 2)`,
    whereas the paper's `-(5a+1)/3` cubic evaluates at $x = 1/2$ to $1/12 \neq 0$.
- **Amended statements**: `isIsoscelesAt_leg_coords` ($0 < a < 2$ and $b^2 = 2a - a^2$),
  `isoscelesLegCubic` / `eval_edgeCubic_of_leg_sq`, `isoscelesLeg_unique_critPt` (for all
  $a \in (0, 2)$), and `isoscelesLegCubic_localMax_neg` in [`Isosceles.lean`](Papers/arxiv_2605_12985/Isosceles.lean).

---

### 4. Electrostatic potential identity $\ln \rho = -m \ln \varphi$ (Section 1)

- **Source location**: `mtfinal.tex`, Section 1, lines 95–97.
- **Note**: Line 95 defines $\rho(p) = \sum_{i=1}^n \frac{m_i}{\|p - z_i\|}$, and line 97
  states that for $n = 3$ and equal charges $m_i = m$, $\ln \rho = -m \ln \varphi$ on $\Delta$.
  While the 2D logarithmic potential $-\sum_{i=1}^3 m \ln \|p - z_i\|$ equals $-m \ln \varphi$,
  the reciprocal-distance sum $\rho(p) = \sum_{i=1}^3 \frac{m}{\|p - z_i\|}$ does not satisfy
  $\ln \rho = -m \ln \varphi$.
- **Counterexample**: `electrostatic_log_rho_counterexample` in [`Isosceles.lean`](Papers/arxiv_2605_12985/Isosceles.lean)
  evaluates both sides at the centroid $p = (1/2, \sqrt{3}/6)$ (strictly inside `triangleHull`) of
  the unit equilateral triangle `equilateralWitness 1 one_pos` with $m = 2$, obtaining
  $\ln(6\sqrt{3}) \neq \ln(27)$.

## Source & Attribution

- **Title**: *An optimization problem for triangles*
- **Author(s)**: Tommy Murphy, Kevin Tran
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2605.12985 (`arXiv:2605.12985v1`); arXiv math.MG (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all definitions, propositions, lemmas, calculations, and the Main Theorem
in `arXiv:2605.12985` (`mtfinal.tex`) on genuine planar triangles (`Affine.Triangle ℝ Plane` in
`Plane := EuclideanSpace ℝ (Fin 2)`):

- **Boundary vs. 2D local extrema**: We formalize both the boundary restriction
  $\varphi|_{\partial\Delta}$ (`boundaryLocalMaxSet`, `boundaryLocalMinSet`) and the 2D closed
  triangle $\varphi|_{\Delta}$ (`triangleLocalMaxSet`, `triangleLocalMinSet`). Every local
  maximum of $\varphi$ on $\partial\Delta$ is also a 2D local maximum on $\Delta$ (by strict
  inward normal decrease along open edges), giving 3 local maxima for acute, right, and case-(i)
  obtuse triangles and 4 local maxima for case-(ii) obtuse triangles. By contrast, along any open
  edge, moving orthogonally into $\Delta$ strictly decreases $\varphi$, so 1D local minima on open
  edges are saddle points on $\Delta$; hence $\varphi|_{\partial\Delta}$ has 3 or 4 local minima
  whereas $\varphi|_{\Delta}$ always has exactly 3 local minima (the three vertices).
- **Right triangles**: The source Main Theorem states the acute and obtuse cases; we also establish
  the missing right-triangle case (`main_theorem_right`), which always has 3 local maxima and 3
  local minima on both $\partial\Delta$ and $\Delta$.
- **Isosceles & equilateral triangles**: Complete bifurcation of isosceles triangles across the base
  angle $\arctan(1/\sqrt{2})$ (height $b = 1/\sqrt{8}$), together with the solution to Holland's
  question on equilateral triangles of side length $l$ (global maximum $\frac{\sqrt{3}}{8} l^3$
  attained precisely at the three edge midpoints).

See `## Formalization Notes` for mathematical discrepancies identified and repaired during
formalization, each accompanied by a verified Lean counterexample.

## Section-to-Module Mapping

| Source section (`mtfinal.tex`) | Lean module | Key declarations |
|:--- |:--- |:--- |
| Root umbrella | [`Papers/arxiv_2605_12985.lean`](Papers/arxiv_2605_12985/) | Re-exports all five submodules |
| Setup, adapted coordinates & angle trichotomy (Sec. 2) | [`Setup.lean`](Papers/arxiv_2605_12985/Setup.lean) | `Plane`, `triangleHull`, `triDistProd`, `IsAcuteTriangle`, `IsRightTriangle`, `IsObtuseTriangle`, `triangle_angle_trichotomy`, `adaptedEquiv`, `coordPhi` |
| Harmonicity of $\ln\varphi$, maximum principle & 2D-to-1D boundary reduction (Sec. 2) | [`BoundaryExtrema.lean`](Papers/arxiv_2605_12985/BoundaryExtrema.lean) | `harmonicOnNhd_log_triDistProd`, `not_isLocalMaxOn_triDistProd_interior`, `not_isLocalMinOn_triDistProd_interior`, `not_isLocalMinOn_triDistProd_triangleOpenSide`, `localMaxSet_triangleHull_eq`, `localMinSet_triangleHull_eq`, `localMinSet_frontier_eq` |
| 1D edge calculus, strict concavity & cubic dichotomy (Sec. 2, Sec. 4) | [`EdgeCalculus.lean`](Papers/arxiv_2605_12985/EdgeCalculus.lean) | `edgePhi`, `edgeLogPhi`, `edgeCubic`, `prop_obtuse_opposite`, `prop_all_acute`, `edgePhi_localExtrema_dichotomy`, `edgePhi_two_critPts_inflection` |
| Isosceles classification, Holland's equilateral problem & Sec. 3/1 counterexamples (Sec. 1, Sec. 3) | [`Isosceles.lean`](Papers/arxiv_2605_12985/Isosceles.lean) | `IsIsoscelesAt`, `tan_base_angle_of_isIsoscelesAt`, `isoscelesBaseCrit_ge`, `isoscelesBaseCrit_lt`, `isoscelesLeg_unique_critPt`, `isosceles_triangle_classification`, `equilateral_isMaxOn_iff_midpoint`, `isosceles_second_deriv_counterexample`, `isosceles_leg_coord_a_ge_one_counterexample`, `isosceles_paper_cubic_counterexample`, `electrostatic_log_rho_counterexample` |
| Main Theorem, Fermat distance-sum remark & concrete witnesses (Sec. 1, Sec. 4) | [`Main.lean`](Papers/arxiv_2605_12985/Main.lean) | `main_theorem_acute`, `main_theorem_right`, `main_theorem_obtuse`, `main_theorem`, `triDistSum_max_at_opposite_shortest_edge`, `obtuseCaseOneWitnessTriangle`, `obtuseCaseTwoWitnessTriangle`, `obtuse_case_two_not_2d_local_min_counterexample` |
