# A Quadratic $G^1$ Spline Approximation of the Sphere over Uniform Polyhedra (`arXiv:2606.25697`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Ema Češek and Aleš Vavpetič, *A Quadratic $G^1$ Spline Approximation of the Sphere over Uniform Polyhedra* (`arXiv:2606.25697`, `Archimedean.tex`).

## Formalization Notes

1. **Equation `(1)` (`\label{eq:CapParameters}`, `Archimedean.tex`, line 235)**:
   - **Printed formula**:
     $$z = \frac{h}{r - s}\left(r - x \cos\left(\frac{\pi}{n}\right)\right) = \frac{h}{r - s}\left(r - \cot\left(\frac{\pi}{n}\right)\left(s + (r - s)\cos\left(\frac{2\pi}{n}\right)\right)\right).$$
   - **Note**: Substituting $x = \cos^{-1}(\pi/n)\bigl(s + (r - s)\cos(2\pi/n)\bigr)$ from line 234 into $r - x \cos(\pi/n)$ cancels the factor $\cos(\pi/n)$ against $\cos^{-1}(\pi/n)$, yielding
     $$z = \frac{h}{r - s}\left(r - \left(s + (r - s)\cos\left(\frac{2\pi}{n}\right)\right)\right) = h\left(1 - \cos\left(\frac{2\pi}{n}\right)\right) = 2h\sin^2\left(\frac{\pi}{n}\right),$$
     whereas the right-hand side on line 235 prints $\cot(\pi/n)$ in place of $\cos^{-1}(\pi/n)$.
   - **Formalization**:
     - Counterexample at $n = 3$, $r = 1/2$, $s = 1/4$, $h = 1/2$ showing $z_{\text{true}} = 3/4 \ne 1 - \frac{1}{4\sqrt{3}} = z_{\text{printed}}$: `Papers.arxiv_2606_25697.sphericalCap_erratum_cot_slip_at_three` in [`Papers/arxiv_2606_25697/SphericalCap.lean`](Papers/arxiv_2606_25697/SphericalCap.lean).
     - Exact equivalence between the $G^1$ parameter equations and $x = \cos^{-1}(\pi/n)(s + (r - s)\cos(2\pi/n))$, $z = 2h\sin^2(\pi/n)$: `Papers.arxiv_2606_25697.sphericalCap_G1_params` in [`Papers/arxiv_2606_25697/SphericalCap.lean`](Papers/arxiv_2606_25697/SphericalCap.lean).

## Source & Attribution

- **Title**: *A Quadratic $G^1$ Spline Approximation of the Sphere over Uniform Polyhedra*
- **Author(s)**: Ema Češek, Aleš Vavpetič
- **Copyright**: Copyright © 2026 Ema Češek, Aleš Vavpetič (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.25697 (`arXiv:2606.25697v1`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical scope**: All analytical definitions, constructions, Theorem 2.1, the spherical cap spline construction and global sphere impossibility (Section 3), the $3n$-triangle ring triangulation, explicit one-parameter family, regularity/degeneration analysis, $C^0$/$G^1$/$G^2$ continuity, and parabolicity of $\Delta_1$ (Section 4), and the $3n$-patch face assembly and global $G^1$ edge gluing over uniform polyhedra and spherical regular-faced Johnson solids (Sections 4–5) are formally proved. Empirical numerical tables of sampled Gaussian curvature ranges and maximum radial distances in Figures 2 and 5–7 and Table 1 are outside the formal scope (while Table 1's exact analytical statement that $\Delta_1$ has identically zero Gaussian curvature is formally proved in `ringPatch1_parabolic`).

## Module Map

- [`PaperLib/NumericalAnalysis/SimplexSpline/TriangularBezier.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumericalAnalysis/SimplexSpline/TriangularBezier.lean): Bivariate Bernstein basis polynomials on the standard 2-simplex $\Delta$ (`Polynomial.stdSimplex2D`, `Polynomial.triBernstein`), partition of unity, non-negativity, convex-hull containment, edge reductions, and quadratic patch evaluation (`Polynomial.triBezierPatch`).
- [`Papers/arxiv_2606_25697.lean`](Papers/arxiv_2606_25697/): Root module re-exporting all paper modules.
- [`Papers/arxiv_2606_25697/Preliminaries.lean`](Papers/arxiv_2606_25697/Preliminaries.lean): Three-dimensional Euclidean vector calculus, plane reflection and orthogonal projection, quadratic triangular Bézier patch Fréchet derivatives, $G^1$ and $G^2$ continuity definitions, Theorem 2.1 (`characterisation_mirror_G1_G2`), its perpendicular-bisector specialization (`symmetric_patch_G1_iff`), and a non-degenerate witness (`exists_nondegenerate_mirror_G1_G2_witness`).
- [`Papers/arxiv_2606_25697/SphericalCap.lean`](Papers/arxiv_2606_25697/SphericalCap.lean): Rotationally symmetric spherical cap quadratic spline over a regular curved $n$-gon (`sphericalCapControl`, `sphericalCapSectorControl`), derivation of Eq. `(1)` (`sphericalCap_G1_params`), counterexample to the printed `\cot(\pi/n)` slip (`sphericalCap_erratum_cot_slip_at_three`), radial seam $G^1$/$G^2$ continuity (`sphericalCap_G1_G2_seams`), and impossibility of combining spherical cap splines into a global $G^1$ sphere approximation (`sphericalCap_coplanar_boundary_height`, `sphericalCap_no_global_G1_sphere`).
- [`Papers/arxiv_2606_25697/RingTriangulation.lean`](Papers/arxiv_2606_25697/RingTriangulation.lean): Reflection $\mathcal{R}_\Sigma$, explicit one-parameter control-point family (`ringZ1`–`ringZ4`, `ringParams_pos`), representative patches $\mathbf{p}_1, \mathbf{p}_2, \mathbf{p}_3$, vertex sphere interpolation and tangency (`ringPatch_sphere_and_tangency`), exact normal formulas (`ringPatch1_normal_eq`–`ringPatch3_normal_eq`), regularity on $0 < x_1 < c r$ (`ringPatch_normals_ne_zero`), and limiting degeneration at $x_1 = c r$ (`ringPatch_limit_x1_eq_cr`).
- [`Papers/arxiv_2606_25697/RingContinuity.lean`](Papers/arxiv_2606_25697/RingContinuity.lean): Interior $C^0$/$G^1$ continuity (`ringPatch12_C0_G1`, `ringPatch23_C0_G1`), symmetry-plane $G^1$/$G^2$ continuity (`ringPatch2_sigma_G1_G2`, `ringPatch3_sigma_G1_G2`), outer-edge $G^1$/$G^2$ continuity (`ringPatch1_outer_edge_G1_G2`), parabolicity on $\Delta_1$ (`ringPatch1_parabolic`), and regular $n$-gon instantiation at $c = \cos(\pi/n)$ (`ringTriangulation_regular_ngon`).
- [`Papers/arxiv_2606_25697/UniformPolyhedron.lean`](Papers/arxiv_2606_25697/UniformPolyhedron.lean): Full $3n$-patch face assembly (`faceSector1`–`faceSector3`), intra-sector and inter-sector $C^0$/$G^1$ continuity across all $3n$ interior edges (`faceSector_all_seams_C0_G1`), intrinsic outer boundary characterization (`outerEdge_mid_control_intrinsic`), global $C^0$/$G^1$ edge gluing across adjacent regular faces of arbitrary uniform polyhedra and spherical regular-faced Johnson solids (`polyhedron_shared_edge_C0_G1`), and concrete instantiations (`cube_shared_edge_G1`, `prism_and_gyrobicupola_shared_edge_G1`, `exists_cube_shared_edge_G1_witness`).
- `## Formalization Notes`: Formalized statement discrepancy note for Eq. `(1)`.
