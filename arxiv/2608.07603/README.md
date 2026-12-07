# Formalization of *Mathematical Billiards* (`arXiv:2608.07603`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Formalization target: Grigoriy Yakovlev, *"Mathematical Billiards"* (`arXiv:2608.07603`,
`main.tex`). All counterexample theorems and amended results below
are proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Proof of Lemma 1: Cleared-Denominator Degree Bound (`main.tex:196`)

- **Source reference**: `main.tex`, line 196 (`arXiv:2608.07603`,
  proof of Lemma 1).
- **Note**: Writing the rational coordinate functions as $x = P_1/Q_1$,
  $y = P_2/Q_2$, $z = P_3/Q_3$ with $m := \max(\deg P_i)$ and $n := \max(\deg Q_i)$, the proof
  multiplies a degree-$\le N$ trivariate polynomial $F(x,y,z)$ by $(Q_1 Q_2 Q_3)^N$ and bounds
  the total degree of the resulting bivariate polynomial by $N(m + 2n)$. This bound holds when
  $m \ge n$, but fails whenever $m < n$: a monomial $x^{s_0} y^{s_1} z^{s_2}$ with
  $s_0 + s_1 + s_2 \le N$ contributes
  $P_1^{s_0} P_2^{s_1} P_3^{s_2} Q_1^{N-s_0} Q_2^{N-s_1} Q_3^{N-s_2}$, whose degree bound is
  $(s_0 + s_1 + s_2)m + (3N - (s_0 + s_1 + s_2))n = 3Nn + (s_0 + s_1 + s_2)(m - n)$. When
  $m < n$, the largest bound occurs at the constant monomial $(s_0, s_1, s_2) = (0, 0, 0)$,
  yielding $(Q_1 Q_2 Q_3)^N$ of degree up to $3nN > N(m + 2n)$.
- **Formal counterexample**:
  `Papers.arxiv_2608_07603.lemma1_degree_bound_counterexample_of_m_lt_n`
  (`Papers/arxiv_2608_07603/AlgebraicSurface.lean`), taking constant numerators
  $P_1 = P_2 = P_3 = 1$ ($m = 0$), linear denominators $Q_1 = Q_2 = Q_3 = X_0$ ($n = 1$), and
  $N = 1$, so that $\deg\bigl((Q_1 Q_2 Q_3)^1\bigr) = \deg(X_0^3) = 3 > 2 = 1 \cdot (0 + 2 \cdot 1)$.
- **Repair and downstream impact**: Replacing $m + 2n$ by $\max(m + 2n, 3n)$ preserves a
  quadratic upper bound $K_2(N) = \Theta(N^2)$ while the trivariate monomial count
  $K_1(N) = N^2 + 1 + N(N^2 + 11)/6 = \Theta(N^3)$ still dominates $K_2(N)$ for large $N$.
  Lemma 1 itself holds unconditionally over any field (specialized to $\mathbb{R}$ and $\mathbb{C}$
  in `Papers.arxiv_2608_07603.rational_surface_contained_in_algebraic_surface_field`,
  `rational_surface_contained_in_algebraic_surface`,
  `rational_surface_contained_in_algebraic_surface_univ`, and
  `rational_surface_contained_in_algebraic_surface_complex`).

### 2. Proof of Lemma 3: Coordinate Rotation at Singular Points (`main.tex:273`)

- **Source reference**: `main.tex`, line 273 (`arXiv:2608.07603`,
  proof of Lemma 3).
- **Note**: The proof opens by requesting a coordinate transformation making
  $\partial F_1/\partial y$ and $\partial F_2/\partial y$ nonzero at $(x_0, y_0)$ so that the
  analytic Implicit Function Theorem produces analytic branches $y = f_1(x)$ and $y = f_2(x)$.
  When $(x_0, y_0)$ is a singular point of $F_1 = 0$ (or $F_2 = 0$), i.e.
  $\nabla F_i(x_0, y_0) = (0, 0)$, every directional derivative vanishes at $(x_0, y_0)$, so no
  coordinate transformation makes $\partial F_i/\partial y$ nonzero there. (At `main.tex:289`, the
  condition "$G_1, G_2 \neq 0\ \forall (x,y) \in \mathbb{R}$" is also a minor domain notation
  typographical slip for non-vanishing on the local neighborhood $M \subset \mathbb{R}^2$.)
- **Formal counterexample**:
  `Papers.arxiv_2608_07603.nodal_cubic_singular_origin_counterexample`
  (`Papers/arxiv_2608_07603/PiecewiseAlgebraic.lean`), which proves that
  $F(x, y) = y^2 - x^2 - x^3$ is irreducible in $\mathbb{R}[x, y]$ and vanishes identically along
  the $C^\infty$ local branch $y = x\sqrt{1 + x}$ for $x \in (-1, 1)$ through $(0, 0)$, yet
  $\partial_x F(0, 0) = \partial_y F(0, 0) = 0$ and $\frac{d}{dt}\big|_{t=0} F(ut, vt) = 0$ for
  every direction $(u, v) \in \mathbb{R}^2$.
- **Repair and downstream impact**: While the analytic-IFT proof relies on non-vanishing
  gradients at the junction point (formalized in
  `Papers.arxiv_2608_07603.smooth_piecewise_irreducible_graph_eq_smul` and
  `Papers.arxiv_2608_07603.smooth_piecewise_irreducible_curve_eq_smul`), the statement of
  Lemma 3 holds unconditionally without any non-singularity hypothesis. The formalization proves
  the unconditional form via Bézout elimination in $\mathbb{R}(X)[Y]$ combined with one-sided
  Leibniz differentiation and identity of analytic Taylor series in
  `Papers.arxiv_2608_07603.smooth_piecewise_irreducible_graph_eq_smul_unconditional`,
  `Papers.arxiv_2608_07603.smooth_piecewise_irreducible_param_eq_smul`, and
  `Papers.arxiv_2608_07603.smooth_piecewise_irreducible_curve_eq_smul_unconditional`.

## Source & Attribution

- **Title**: *Mathematical Billiards*
- **Author(s)**: Grigoriy Yakovlev
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2608.07603 (`arXiv:2608.07603v1`); arXiv math.DS
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete Lean 4 formalization of Grigoriy Yakovlev's *"Mathematical
Billiards"* (`arXiv:2608.07603`, `main.tex`), covering every
definition, geometric construction, lemma, proposition, theorem, and corollary in the compiled
paper. All declarations live strictly inside `namespace Papers.arxiv_2608_07603` and are proved
**under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`.

The formalization builds directly on canonical shared definitions and analytic infrastructure from
`Mathlib`, `TauCeti`, and `PaperLib`:

- Planar optical reflection, unoriented line symmetry, and exterior-bisector characterizations from
  `PaperLib.Dynamics.Billiard.PlanarReflection`.
- Convex simple closed planar curves from `PaperLib.Geometry.PlanarCurve.ConvexCurve`.
- Jordan-curve separation (`TauCeti.filledHull`), turning-angle integrals, ODE regularity,
  analytic inverse/implicit function theorems, and bivariate polynomial differentiation from
  `TauCeti`.

Two minor proof-level discrepancies identified during formalization (the degree bound when $m < n$
in the proof of Lemma 1 at `main.tex:196`, and the tacit non-singularity requirement in the
coordinate-rotation Implicit Function Theorem step of Lemma 3 at `main.tex:273`) are explicitly
witnessed by formal counterexamples, repaired without loss of generality, and documented in
[Formalization Notes](#formalization-notes).

## Source-to-Lean Correspondence

| Source Reference (`main.tex`) | Mathematical Content | Lean 4 Declaration(s) |
|:--- |:--- |:--- |
| Sec. 1 (`37–59`) | Optical reflection, tangent lines, caustics, and multi-bounce invariance | `IsOpticalReflection`, `IsTangentLineReflection`, `IsTangentToCurve`, `IsBilliardCausticAt`, `IsCausticForCurve`, `IsCausticForCurve.trajectory_tangent` |
| Sec. 1 (`45–56`) | Focal property and **Theorem (The billiard property of the ellipse)** | `ellipseSet`, `AreConfocalEllipses`, `ellipse_focal_bisector`, `mem_ellipseSet_iff_focal_sum`, `ellipse_focal_optical_reflection`, `billiard_property_of_ellipse`, `isCausticForCurve_ellipse`, `billiard_trajectory_ellipse_caustic` |
| Sec. 1 (`83–112`) | Unit-circle string construction and $\tan t - t = L/2 - \pi$ | `unitCircleParam`, `unitCircle_tangent_iff`, `unitCircle_tangent_xAxis_iff`, `unitCircle_tangent_segment_dist`, `unitCircle_half_string_iff`, `existsUnique_circle_string_angle`, `existsUnique_circle_string_billiard` |
| Sec. 1–2 (`115–162`) | Nephroid parameterization, degree-6 equation, curvature, arc length, and $C^1 \setminus C^2$ convexified upper half | `nephroidParam`, `nephroidPoly`, `mem_range_nephroidParam_iff`, `eval_nephroidPoly_eq_zero_iff`, `nephroid_curvature_eq`, `nephroid_arcLength_eq`, `nephroidHalfClosedCurve`, `contDiff_one_nephroidHalfClosedCurve`, `not_contDiff_two_nephroidHalfClosedCurve` |
| Sec. 1–2 (`126–155`) | Convexity, compactness, and strict supporting tangents of the convexified upper-half nephroid region | `nephroidHalfRegion`, `mem_nephroidHalfRegion_iff_halfspaces`, `isCompact_nephroidHalfRegion`, `convex_nephroidHalfRegion`, `interior_nephroidHalfRegion_nonempty`, `nephroidHalfRegion_tangent_strict` |
| Sec. 2 (`163–177`) | Tangent intersection formula, string length, and rationality in $e^{it_j}$ and $\tan(t_j/2)$ | `nephroidTangentPoint`, `nephroidUpperDomain`, `nephroidStringLength_eq`, `nephroidStringLength_gt`, `nephroidTangent_complex_rational`, `nephroidTangent_and_string_real_rational`, `exists_signs_nephroidStringLength_real_rational` |
| Sec. 2 (`180–205`) | **Lemma 1** (monomial counts, rational surface containment, constant-$L$ specialization, irreducible factors) + `m < n` formalization note counterexample | `card_monomialExpsThree_eq`, `exists_card_monomialExpsTwo_lt_three`, `rational_surface_contained_in_algebraic_surface_field`, `rational_surface_contained_in_algebraic_surface`, `exists_bivariate_eval_eq_zero_of_trivariate`, `exists_irreducible_factor_vanishing_on_analytic_arc`, `lemma1_degree_bound_counterexample_of_m_lt_n` |
| Sec. 2 (`212–255`) | **Lemma 2** (tangent foliation, Jacobian $< 0$, local ODE smoothness/uniqueness, global uniqueness) | `ClosedConvexSmoothCurve`, `tangentIntersect`, `jacobian_tangentIntersect_lt_zero`, `existsUnique_tangentIntersect_Ico`, `local_billiard_ode_smooth_and_unique`, `lemma2_billiard_graph_smooth_and_unique`, `lemma2_billiard_table_smooth_and_unique`, `lemma2_interval_uniqueness`, `lemma2_global_uniqueness` |
| Sec. 2 (`257`) | **Corollary 1** (completeness of the string construction) | `stringBilliardTable`, `isCausticForCurve_stringBilliardTable`, `corollary1_string_construction_pos`, `corollary1_string_construction` |
| Sec. 2 (`261`) | **Corollary 2 (Graves' confocal ellipses)** | `isCausticForCurve_ellipse_general`, `graves_confocal_ellipses_general`, `corollary2_graves_confocal_ellipses` |
| Sec. 2 (`265–298`) | **Lemma 3** (analytic-IFT and unconditional Bézout + Leibniz piecewise algebraic curve rigidity) + singular counterexample | `smooth_piecewise_irreducible_graph_eq_smul`, `smooth_piecewise_irreducible_curve_eq_smul`, `smooth_piecewise_irreducible_graph_eq_smul_unconditional`, `smooth_piecewise_irreducible_param_eq_smul`, `smooth_piecewise_irreducible_curve_eq_smul_unconditional`, `nodal_cubic_singular_origin_counterexample` |
| Sec. 1–2 (`126, 155, 300–304`) | **Main Theorem** (algebraicity of any enclosing billiard table arc for the convexified upper-half nephroid) | `nephroidTangentPoint_bijOn`, `analyticOnNhd_nephroidUpperInv`, `isBilliardCausticAt_nephroid_enclosing_iff`, `local_uniqueness_nephroid_billiard`, `nephroidStringBilliardTable_spec`, `nephroid_billiard_sign_branch_gluing`, `main_theorem_nephroid_billiard_algebraic`, `main_theorem_nephroidParam_billiard_algebraic` |

## Non-Vacuity & Sanity Witnesses

Concrete non-degenerate witnesses verifying joint satisfiability and non-tautology of the main
predicates and theorems are provided in:

- `opticalReflection_horizontalMirror_witness` (`BilliardBasics.lean`): horizontal mirror witness
  separating `IsOpticalReflection` from `IsTangentLineReflection`.
- `exists_confocal_billiard_witness` (`BilliardBasics.lean`): rational confocal ellipse pair
  `(17/2, 5)` and `(15/2, 3)` at `(34/5, 3)`.
- `circle_string_pi_div_four_witness` (`BilliardBasics.lean`): unit-circle detachment witness at
  `t = π/4` with `L = 2 + 3π/2`.
- `exists_ellipse_string_billiard_witness` (`GravesEllipses.lean`): outer confocal ellipse
  `(17/2, 5)` realized as `Set.range (γ₂.stringBilliardTable L)` around `(15/2, 3)`.
- `nephroidUpperDomain_pi_div_six_witness` (`NephroidString.lean`): interior exterior point at
  `(t₁, t₂) = (-π/6, π/6)`.
- `nephroid_billiard_witness` (`NephroidBilliard.lean`): real-analytic smooth regular billiard
  table arc through `nephroidTangentPoint (-π/6) (π/6)` with constant string length `20/3`
  satisfying all hypotheses of `main_theorem_nephroid_billiard_algebraic`.

## Module Map

- `Papers/arxiv_2608_07603.lean` — root umbrella exporting all modules below.
- `Papers/arxiv_2608_07603/BilliardBasics.lean` — planar reflection bridge, caustics, ellipse
  billiard property, and unit-circle string construction.
- `Papers/arxiv_2608_07603/AlgebraicSurface.lean` — Lemma 1 monomial counts, rational surface
  algebraic containment, constant-level specialization, irreducible factor extraction, and
  `m < n` degree-bound counterexample.
- `Papers/arxiv_2608_07603/PiecewiseAlgebraic.lean` — Lemma 3 (analytic-IFT and unconditional
  Bézout + Leibniz forms) and nodal-cubic singular counterexample.
- `Papers/arxiv_2608_07603/CausticCurve.lean` — closed strictly convex smooth curves, turning
  angle, strict tangent convexity, and ellipse instantiation.
- `Papers/arxiv_2608_07603/CausticFoliation.lean` — tangent-intersection map, Jacobian
  non-vanishing, global exterior tangency, and local billiard ODE theory.
- `Papers/arxiv_2608_07603/StringLength.lean` — arc length, perimeter, string-length gradient,
  conjugate detachment parameter, and global `stringBilliardTable`.
- `Papers/arxiv_2608_07603/StringConstruction.lean` — Lemma 2 and Corollary 1.
- `Papers/arxiv_2608_07603/GravesEllipses.lean` — Corollary 2 (Graves' confocal ellipses).
- `Papers/arxiv_2608_07603/NephroidCurve.lean` — nephroid parameterization, degree-6 equation,
  curvature, arc length, and $C^1 \setminus C^2$ upper-half curve.
- `Papers/arxiv_2608_07603/NephroidConvexity.lean` — convexity, compactness, and strict
  supporting tangents of `nephroidHalfRegion`.
- `Papers/arxiv_2608_07603/NephroidString.lean` — nephroid tangent intersections, closed-form
  string length, and complex/real rationality.
- `Papers/arxiv_2608_07603/NephroidFoliation.lean` — global bijection between
  `nephroidUpperDomain` and `nephroidExteriorUpper`.
- `Papers/arxiv_2608_07603/NephroidFoliationCalculus.lean` — real-analyticity, positive Jacobian,
  and analytic inverse `nephroidUpperInv`.
- `Papers/arxiv_2608_07603/NephroidTangency.lean` — exterior tangency equivalences and exact
  gradient of `nephroidStringLengthAt`.
- `Papers/arxiv_2608_07603/NephroidCaustic.lean` — enclosing billiard caustic equivalences on
  `nephroidExteriorUpper`.
- `Papers/arxiv_2608_07603/NephroidBilliardLevelSet.lean` — constant string length, analytic
  level curves, and local uniqueness of enclosing nephroid billiard arcs.
- `Papers/arxiv_2608_07603/NephroidBilliardString.lean` — partial derivative monotonicity and
  smooth global nephroid string-construction billiard curves.
- `Papers/arxiv_2608_07603/NephroidBilliard.lean` — Lemma 1/Lemma 3 gluing, Main Theorems, and
  nephroid billiard witness.
- `## Formalization Notes` — formal formalization notes and counterexamples.
