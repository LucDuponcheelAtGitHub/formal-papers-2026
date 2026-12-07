# Sharp Approximate Carathéodory Theorem and Iterated Delaunay Refinement

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Raphaël Tinarrage, *Sharp approximate Carathéodory theorem and application to iterated Delaunay refinement* (`arXiv:2606.25854v1`), implemented in namespace `Papers.arxiv_2606_25854` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record mathematical discrepancies between the compiled text of Raphaël Tinarrage, *Sharp approximate Carathéodory theorem and application to iterated Delaunay refinement* (`arXiv:2606.25854v1`, `delaunay_refinement.tex`) and its formalization in `Papers.arxiv_2606_25854`.

### 1. Missing interiority assumption in Lemma 6

- **Location in `arXiv:2606.25854v1`**: Section 4.1, Lemma 6 (lines 1977–2014), Proof Step 1 (lines 2027–2034) and Step 2 (lines 2103–2141).
- **Statement in the paper**: Let $A \subset \Delta_d$ be finite and suppose $(V, \lambda)$ is a global maximizer of $\Phi(V, \lambda) = \min_{\alpha \in A} (\lambda - \alpha)^\top G (\lambda - \alpha)$ ($G = V^\top V$) over all spherical configurations $V \in (S^{d-1})^{d+1}$ and over an open neighborhood of $\lambda$ in $\Delta_d$, with $V$ affinely full-dimensional and $\Phi^* = \Phi(V, \lambda) > 0$. The lemma concludes that there exist nonnegative weights $(w_\alpha)_{\alpha \in A_0}$ on the active set $A_0$ satisfying
  $$\sum_{\alpha \in A_0} w_\alpha = 1, \qquad \sum_{\alpha \in A_0} w_\alpha (\lambda - \alpha) = 0, \qquad \sum_{\alpha \in A_0} w_\alpha (\lambda - \alpha)(\lambda - \alpha)^\top = \Phi^*(\mathrm{diag}(\tau_G) - \tau_G \tau_G^\top),$$
  and that $\tau_G$ has nonnegative coordinates.
- **Note**: In Step 1 (line 2034), a first-order perturbation $\lambda(t) = \lambda + t u + o(t)$ with $\langle e, u \rangle = 0$ is called admissible regardless of where $\lambda$ lies in $\Delta_d$, and Step 2 (lines 2113–2116) uses the resulting orthogonality relation $u^\top G m_1 = 0$ for all $u \in e^\perp$. When $\lambda$ lies on the relative boundary $\partial \Delta_d$ (i.e., $\lambda_i = 0$ for at least one coordinate $i$), a perturbation $\lambda + t u$ with $t > 0$ stays in $\Delta_d$ only if $u_i \ge 0$ for every index $i$ with $\lambda_i = 0$. Consequently, unconstrained perturbations $u \in e^\perp$ need not remain feasible in $\Delta_d$, and the first-moment conclusion $\sum_{\alpha \in A_0} w_\alpha (\lambda - \alpha) = 0$ can fail even for a global maximizer on $(S^{d-1})^{d+1} \times \Delta_d$.
- **Counterexample (formalized in [`GramOptimality.lean`](Papers/arxiv_2606_25854/GramOptimality.lean))**: [`not_gram_optimality_first_moment_on_boundary`](Papers/arxiv_2606_25854/GramOptimality.lean#L716) constructs an explicit witness in dimension $d = 2$ on $S^1 \subset \mathbb{R}^2$:
  - $A = \{\alpha_0\}$ with $\alpha_0 = (0, 0, 1) \in \Delta_2$,
  - $v = ((1, 0), (0, 1), (-1, 0)) \in (S^1)^3$ (affinely independent),
  - $\lambda = (1, 0, 0) \in \partial \Delta_2$.

  Here $\|(v_0 - v_2)\| = 2$ gives $\Phi(v, \lambda) = \|v_0 - v_2\|^2 = 4 > 0$, while for every $v' \in (S^1)^3$ and $\mu \in \Delta_2$,
  $$\|V'(\mu - \alpha_0)\| \le \sum_{i=0}^2 |\mu_i - (\alpha_0)_i| \|v'_i\| = \mu_0 + \mu_1 + (1 - \mu_2) = 2(1 - \mu_2) \le 2,$$
  so $(v, \lambda)$ is a global maximizer over all $(v', \mu) \in (S^1)^3 \times \Delta_2$. Since $A_0 = A = \{\alpha_0\}$, any weights satisfying $\sum_{\alpha \in A_0} w_\alpha = 1$ must have $w_{\alpha_0} = 1$, whence the $0$-th coordinate of $\sum_{\alpha \in A_0} w_\alpha (\lambda - \alpha)$ is $1 \cdot (1 - 0) = 1 \neq 0$.
- **Repair (formalized in [`GramOptimality.lean`](Papers/arxiv_2606_25854/GramOptimality.lean))**: Requiring $\lambda$ to lie in the relative interior of $\Delta_d$, i.e., $\forall i,\, 0 < \lambda_i$ (`hlam_pos`), ensures that $\lambda + t u \in \Delta_d$ for sufficiently small $t > 0$ whenever $\langle e, u \rangle = 0$. Under this hypothesis, [`gram_optimality_conditions`](Papers/arxiv_2606_25854/GramOptimality.lean#L314) establishes all conclusions of Lemma 6. This interiority condition holds at the paper's application site in Subcase 3c of Lemma 7 (lines 2442–2866, invoking Lemma 6 at line 2467), where an extremal point $\lambda \in \Delta_d$ with $\lambda_i \in (0, 1/r)$ is fixed before applying Lemma 6 (`CentralCovering.lean`).

## Source & Attribution

- **Title**: *Sharp approximate Carathéodory theorem and application to iterated Delaunay refinement*
- **Author(s)**: Raphaël Tinarrage
- **Copyright**: Copyright © 2026 Raphaël Tinarrage (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.25854 (`arXiv:2606.25854v1`); arXiv cs.CG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized mathematical scope**: Formalizes all mathematical theorems, propositions, lemmas, corollaries, sharpness configurations, and remarks compiled in `arXiv:2606.25854v1`:
  - **Spherical Delaunay triangulation & contraction**: Lemma 1 (`maxCircumradius_eq_sphericalCoveringRadius`), Lemma 2 (`norm_radialProj_sub_le_of_sphericalCircumradius`), Lemma 3 (`two_mul_arcsin_half_mul_le`, `sphereDist_le_mul_of_norm_sub_le`), Theorem 1 (`steiner_covering_unitBall`, `steiner_covering_ball`, `steiner_covering_optimal`), Theorem 2 (`sphericalCoveringRadius_delaunayRefine_le`), Corollary 1 (`sphericalCoveringRadius_iteratedDelaunayRefine_le`, `tendsto_coveringRadius_iteratedDelaunayRefine_zero`, `tendsto_maxCircumradius_iteratedDelaunayRefine_zero`, `tendsto_maxDiameter_iteratedDelaunayRefine_zero`), Remarks 1–2, and an intended-domain $S^2$ octahedron witness (`octahedronVertices_contraction_witness`).
  - **Minicenter, centroid, and barycentric covering**: Proposition 1 (`steiner_covering_minicenter_*`, Remark 3 sharpness `sharpness_steiner_covering_minicenter` and Jung comparison), Proposition 2 (`steiner_covering_centroid_*`, Remark 4 sharpness `sharpness_steiner_covering_centroid`), Lemma 4 (`exists_pivotal_measure_barycenter_bound`, `exists_finset_barycenter_norm_sub_sq_le`), Proposition 3 (`steiner_covering_barycentric_*`, 4-vertex barycenter bound), and Remark 5 (`regularSimplex_covering_boundedCardBarycenters`).
  - **Sharp approximate Carathéodory theorem & Bárány–Füredi cylinder conjecture**: Lemma 5 (`gram_variations_iff`), Lemma 6 (`gram_optimality_conditions` and boundary counterexample `not_gram_optimality_first_moment_on_boundary`), Lemma 7 (`exists_finset_card_norm_barycenter_sub_le_centralBound`, Remark 7 sharpness), Lemma 8 (`exists_spherical_configuration_minDistSq_ge`), Theorem 3 (`steiner_covering_kfold_unitBall`, `steiner_covering_kfold_ball`, `steiner_covering_kfold_steinerPoints_ball`), Remark 6 (`caratheodoryBound_*`, `sharpness_steiner_covering_kfold`), and Corollary 2 (`barany_furedi_cylinder_covering`).
  - **Asymptotic mesh-size constants & edgewise subdivision (Section 5.1 & Appendix B)**: Proposition 4 (Appendix B.1, `edgewiseSubdivisionMaxDiam_simplex_le` and sharpness `edgewiseSubdivisionMaxDiam_alternatingVertices`, `exists_simplex_gt_mul_diam_edgewiseSubdivision`), Lemma 9 (`tendsto_sphericalCoveringNumber_mul_pow`, `asymptoticCoveringRadius_eq`), and Lemma 10 (`asymptoticMaxCircumradius_eq`, `asymptoticMaxDiameter_bounds`).
- **Formalization notes**: Lemma 6 omits the relative-interior hypothesis $0 < \lambda_i$ for all $i$. A boundary counterexample (`not_gram_optimality_first_moment_on_boundary`) and the repaired interior statement (`gram_optimality_conditions`) are formalized and documented in `## Formalization Notes`.
- **Outside formal scope**: The numerical values of the 2- and 3-dimensional Euclidean ball covering densities $\vartheta(B^2) = 2\pi / \sqrt{27}$ and $\vartheta(B^3) \le 5\sqrt{5}\pi / 24$ cited from external literature in Section 5.1, together with the empirical computer-experiment tables and timing/statistics comparisons reported in Section 5.2, lie outside the formal Lean scope (Lemma 9 and Lemma 10 themselves are fully proved symbolically in terms of `EuclideanSpace.ballCoveringDensity`, `TauCeti.roundSphereVolume`, and `Metric.jungConst`).

## Module Map

### Umbrella Entrypoint
- [`Papers/arxiv_2606_25854.lean`](Papers/arxiv_2606_25854/) — Umbrella module re-exporting all formalization submodules.

### Paper Modules (`Papers/arxiv_2606_25854/`)
- [`Defs.lean`](Papers/arxiv_2606_25854/Defs.lean) — Shared Euclidean and spherical carriers (`EucSpace`, `SpherePt`, `radialProj`), covering radius, admissibility, general position, spherical Delaunay complexes, refinement schemes (`RefinementScheme`), covering constants (`coveringAlpha`, `centroidAlpha`, `caratheodoryBound`, `centralBound`), cylinder sets, embedded spherical triangulations (`SphericalTriangulation`), and asymptotic mesh-size constants.
- [`GramVariations.lean`](Papers/arxiv_2606_25854/GramVariations.lean) — Gram matrix, vertex combinations, kernel vector $\tau_G$, and Lemma 5 characterizing first-order variations of spherical Gram matrices.
- [`GramOptimality.lean`](Papers/arxiv_2606_25854/GramOptimality.lean) — Minimum squared barycenter distance $\Phi(V, \lambda)$, active barycenters, Lemma 6 (interior optimality conditions plus the $d = 2$ boundary counterexample), and Lemma 8 (lifting ball configurations to the unit sphere).
- [`MinicenterCentroid.lean`](Papers/arxiv_2606_25854/MinicenterCentroid.lean) — Euclidean covering bounds and sharpness configurations for minicenter (Proposition 1) and centroid (Proposition 2) refinements.
- [`BarycentricCovering.lean`](Papers/arxiv_2606_25854/BarycentricCovering.lean) — Pivotal-sampling variance bound (Lemma 4), $1/2$-covering by $\le 4$-vertex barycenters (Proposition 3), and regular-simplex covering formulas (Remark 5).
- [`CentralCovering.lean`](Papers/arxiv_2606_25854/CentralCovering.lean) — Without-replacement central-point approximation bound $S_{d, r}$ (Lemma 7) and regular-simplex sharpness (Remark 7).
- [`ApproximateCaratheodory.lean`](Papers/arxiv_2606_25854/ApproximateCaratheodory.lean) — Sharp approximate Carathéodory theorem $R_{d, k}$ (Theorem 3) and three-branch explicit formulas and sharpness (Remark 6).
- [`BaranyFurediCylinder.lean`](Papers/arxiv_2606_25854/BaranyFurediCylinder.lean) — Bárány–Füredi cylinder covering bound (Corollary 2) and unified Euclidean simplex covering theorem and optimality across all schemes (Theorem 1).
- [`EdgewiseMap.lean`](Papers/arxiv_2606_25854/EdgewiseMap.lean) — Cumulative-grid embedding of $k$-fold barycenters and injectivity for affinely independent vertices.
- [`EdgewiseComplex.lean`](Papers/arxiv_2606_25854/EdgewiseComplex.lean) — Embedded geometric simplicial complex $\mathrm{sub}_k(\sigma)$ via Coxeter–Freudenthal–Kuhn triangulations.
- [`EdgewiseSubdivision.lean`](Papers/arxiv_2606_25854/EdgewiseSubdivision.lean) — Appendix B.1 diameter contraction bound (Proposition 4) for classical $k$-fold edgewise subdivision and extremal sharpness.
- [`SphericalGeometry.lean`](Papers/arxiv_2606_25854/SphericalGeometry.lean) — Geodesic triangle inequality, admissibility equivalence $\mathrm{cov\,rad}(X) < \pi / 2$, circumradius uniqueness, and Lemma 1 ($\mathrm{max\,circ}(\mathrm{Del}(X)) = \mathrm{cov\,rad}(X)$).
- [`SphericalDelaunay.lean`](Papers/arxiv_2606_25854/SphericalDelaunay.lean) — Hyperplane-tilting facet cover, radial-projection surjectivity, maximal diameter bound $\mathrm{max\,diam}(\mathrm{Del}(X)) \le 2\,\mathrm{cov\,rad}(X)$, radial-projection distortion (Lemma 2), and chordal-to-geodesic convexity (Lemma 3).
- [`SphericalTriangulation.lean`](Papers/arxiv_2606_25854/SphericalTriangulation.lean) — Embedded `SphericalTriangulation` realization of $\mathrm{Del}(X)$ under spherical general position and exact circumradius/diameter transfer.
- [`SphericalGeneralPosition.lean`](Papers/arxiv_2606_25854/SphericalGeneralPosition.lean) — Arbitrary-precision stereographic general-position perturbation on $S^d$ ($d \ge 1$).
- [`SphericalContraction.lean`](Papers/arxiv_2606_25854/SphericalContraction.lean) — Theorem 2 (global spherical contraction), Corollary 1 (iterated geometric decay and convergence to $0$), scheme comparisons (Remarks 1–2), and the regular octahedron witness on $S^2$.
- [`AsymptoticCoveringHelpers.lean`](Papers/arxiv_2606_25854/AsymptoticCoveringHelpers.lean) — Equatorial stereographic metric/volume distortion bounds and grid-cube hemisphere covering transfers.
- [`AsymptoticCovering.lean`](Papers/arxiv_2606_25854/AsymptoticCovering.lean) — Spherical covering number asymptotics $N(S^d, r)\, r^d \to (\mathrm{vol}(S^d)/\mathrm{vol}(B^d))\,\vartheta(B^d)$ and Lemma 9 evaluating $\overline{R}_d$.
- [`AsymptoticMeshSize.lean`](Papers/arxiv_2606_25854/AsymptoticMeshSize.lean) — Spherical Jung covering inequality and Lemma 10 relating $\overline{C}_d$, $\overline{D}_d$, and $\overline{R}_d$ via $J_d$.

### Reusable `PaperLib` Prerequisites
- [`PaperLib/Geometry/Convex/BallCoveringDensity.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Geometry/Convex/BallCoveringDensity.lean) — Canonical Euclidean unit-ball covering density $\vartheta(B^d)$ and Böröczky (2001) asymptotic covering number for compact Jordan-measurable sets with nonempty interior.
- [`PaperLib/Probability/Distributions/PivotalSampling.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/Distributions/PivotalSampling.lean) — Pivotal sampling probability law on finite product spaces and the Chauvet–Ruiz-Gazen (2017) theorem on unbiasedness, cardinality, and reduced variance.
