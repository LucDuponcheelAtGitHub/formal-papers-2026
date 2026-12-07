# Geodesic Interpolation on the Grassmann Manifold: GLERP and Recursive GIDER Interpolants (`arXiv:2606.16463v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Shingyu Leung's preprint *"Geodesic Interpolation on the Grassmann Manifold: GLERP and Recursive GIDER Interpolants"* (`arXiv:2606.16463v1`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, zero extra axioms, and zero open-conjecture assumptions.

## Source & Attribution

- **Title**: *Geodesic Interpolation on the Grassmann Manifold: GLERP and Recursive GIDER Interpolants*
- **Author(s)**: Shingyu Leung
- **Copyright**: Copyright © 2026 Shingyu Leung (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.16463 (`arXiv:2606.16463v1`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All mathematical definitions, algorithms, lemmas, propositions, theorems, and analytical remarks across Sections 1–9 of `leu26_NoFormat.tex` (`arXiv:2606.16463v1`) are formalized and proved under standard Lean axioms:

- **Canonical Grassmann geometry (Section 2)**: $C^\infty$ smooth atlas and canonical Frobenius/projector-induced Riemannian manifold structure on $\mathrm{Gr}(r, m)$, horizontal tangent spaces $\{\Delta : Y^T \Delta = 0\}$, principal angles and thin-SVD decompositions, chordal and geodesic distance $d_{\mathrm{Gr}}(\mathcal{X}, \mathcal{Y}) = \bigl(\sum_{j=1}^r \theta_j^2\bigr)^{1/2}$, geodesic completeness, and exact matrix exponential/logarithm maps agreeing with Riemannian `riemannianExp` and `riemannianLog` inside the acute injectivity locus.
- **Grassmann linear interpolation `GLERP` (Section 3)**: intrinsic definition, Algorithm 1 thin-SVD representative formula and right $O(r)$-invariance, constant-speed minimizing geodesic behavior, Proposition 3.2 second-order $O(h^2)$ accuracy, leading $O(h^3)$ normal-coordinate expansion, and $O(h^2)$ projection-matrix error.
- **Recursive `GIDER_n` interpolation (Section 4)**: Neville-style recursive `giderIter` and `gider`, explicit nested-`GLERP` formula for $\mathrm{GIDER}_2$, Euclidean specialization to Lagrange/Neville polynomial interpolation, uniform extrapolation constant bound $\Lambda_n \le n$, Proposition 4.3 quantitative admissibility ($2 C_{n-1} h < \pi / 2$) and smooth-curve corollary ($A = n V$), and Proposition 4.4 exact nodal interpolation.
- **High-order accuracy analysis (Section 5)**: smooth coordinate charts, compact bi-Lipschitz equivalence, Assumption 5.1 (`GiderNormalAssumption`) together with its satisfiability along continuous curves, mixed-regularity slice calculus and Hadamard logarithm expansion (`GlerpExpansion`), Lemma 5.2 uniform $(n + 1)$-st order coordinate stability (`local_stability`), Lemma 5.3 dimension-free vector root estimate (`root_estimate`), Theorem 5.4 $(n + 1)$-st order intrinsic accuracy (`gider_accuracy`), and Remark 5.6 projector-error corollary.
- **Error measures and method comparison (Sections 6–7)**: intrinsic $L^\infty$ and $L^2$ errors, dyadic observed order $\rho_h$, basis-invariant projector error $e_P$, orthogonal Procrustes aligned error $e_{\mathrm{align}}$ with explicit SVD optimizer $R_\ast = V U^T$, tangent-space interpolation ($\mathrm{TSI}_n$), spectral projection-matrix interpolation ($\mathrm{PROJ}_n$) with Davis–Kahan and Weyl spectral-gap bounds, three-method local $O(h^{n+1})$ consistency (`three_methods_local_comparison`), and quadratic $O(\|u - v\|^2)$ discrepancy between `GLERP` and `TSI_1`.
- **$\mathrm{Gr}(2, 5)$ test curve and `GENO` (Sections 8–9)**: the explicit smooth non-geodesic curve $Y(t) = \exp(\Omega(t)) Y_\ast$ on $\mathrm{Gr}(2, 5)$, coarse/subgrid node and forward/boundary stencil definitions, intrinsic and projector-based discrete variations $\mathcal{V}$ and $\mathcal{V}_P$, `GENO` variation-minimizing stencil selection, exact endpoint interpolation, and $(n + 1)$-st order smooth-region accuracy and candidate variation comparability.

The numerical floating-point convergence tables in Section 8 (Tables 2 and 3) are empirical experiment tables rather than formal theorem statements; all analytical definitions of the Section 8 test problem (`exCurve`, smoothness, non-geodesicity, grids, stencils, and error functionals) are formalized in Lean. Section 10 and the unnumbered disclosure section contain expository remarks with no formal theorem statements.

## Module Map

| Module | Source Section(s) | Key Contents |
|:--- |:--- |:--- |
| [`Papers/arxiv-2606.16463.lean`](Papers/arxiv_2606_16463/) | Sections 1–9 | Root module re-exporting all 18 formalization modules |
| [`Atlas.lean`](Papers/arxiv_2606_16463/Atlas.lean) | Section 2.1 | `Grassmannian r m`, `GrassmannModelSpace`, `GrassmannModel`, permuted graph charts, $C^\infty$ manifold atlas |
| [`Manifold.lean`](Papers/arxiv_2606_16463/Manifold.lean) | Section 2.1 | `projMatrix`, `scaledProjectorVec` immersion, canonical Riemannian bundle and metric instances, smoothness of orthonormal matrix lifts |
| [`Geodesic.lean`](Papers/arxiv_2606_16463/Geodesic.lean) | Sections 2.1–2.2 | `HorizontalTangent`, `tangentSpaceEquiv`, horizontal curve velocity, variational proof that weighted Stiefel exponential curves are geodesics |
| [`PrincipalAngles.lean`](Papers/arxiv_2606_16463/PrincipalAngles.lean) | Section 2.1 | `principalAnglesVec`, SVD characterization of $Y_0^T Y_1$, acute-angle invertibility criterion, chordal and projector-sine identities |
| [`ExpLog.lean`](Papers/arxiv_2606_16463/ExpLog.lean) | Section 2.2 | Compactness, geodesic completeness, `grassmannExpMat`, `grassmannExp`, equivalence with `riemannianExp` |
| [`Distance.lean`](Papers/arxiv_2606_16463/Distance.lean) | Sections 2.1–2.2 | `dist_eq_sqrt_sum_sq_principalAngles`, principal-angle distance bounds, local equivalence between $d_{\mathrm{Gr}}$ and $\frac{1}{\sqrt{2}}\|P_0 - P_1\|_F$ |
| [`LogMap.lean`](Papers/arxiv_2606_16463/LogMap.lean) | Section 2.2 | `grassmannLogDisplacement`, `grassmannLogMat`, `grassmannLog`, norm identity `‖Log‖ = dist`, inverse identities with `grassmannExp` / `riemannianLog` |
| [`Glerp.lean`](Papers/arxiv_2606_16463/Glerp.lean) | Section 3 | `glerp`, constant-speed geodesic properties, Algorithm 1 `glerpMatRep` / `glerpSVDMat`, right $O(r)$-invariance, local chart smoothness |
| [`GlerpAccuracy.lean`](Papers/arxiv_2606_16463/GlerpAccuracy.lean) | Section 3.1 | Geodesic exactness, Proposition 3.2 `glerp_second_order`, Remark 3.3 cubic expansion, Remark 3.4 projector error |
| [`Gider.lean`](Papers/arxiv_2606_16463/Gider.lean) | Section 4 | `nevilleWeight`, `giderIter`, `gider`, `gider_two`, Euclidean Neville/Lagrange equivalence, `lambdaBound_uniform_le`, `quantitative_admissibility`, `gider_interpolation` |
| [`NormalCharts.lean`](Papers/arxiv_2606_16463/NormalCharts.lean) | Section 5 | `SmoothCoordChart`, compact bi-Lipschitz distance equivalence, `IsNormalNeighborhood`, Assumption 5.1 `GiderNormalAssumption`, continuous-curve satisfiability |
| [`SliceRegularity.lean`](Papers/arxiv_2606_16463/SliceRegularity.lean) | Section 5 | Mixed-regularity calculus `SliceSmooth` in parameters $((t_0, h), y)$ and iterated $y$-derivatives |
| [`GlerpExpansion.lean`](Papers/arxiv_2606_16463/GlerpExpansion.lean) | Section 5 | Smooth Hadamard factorization `logHadamardFactor`, `glerp_coord_expansion`, Remark 5.5 `glerp_normal_coord_expansion` |
| [`GiderStability.lean`](Papers/arxiv_2606_16463/GiderStability.lean) | Section 5 | Inductive uniform $O(h^q)$ rescaled-derivative stability and Lemma 5.2 `local_stability` |
| [`GiderAccuracy.lean`](Papers/arxiv_2606_16463/GiderAccuracy.lean) | Section 5 | Lemma 5.3 `root_estimate`, Theorem 5.4 `gider_accuracy`, `gider_accuracy_around_point`, Remark 5.6 `projMatrix_gider_accuracy` |
| [`ProcrustesAndExample.lean`](Papers/arxiv_2606_16463/ProcrustesAndExample.lean) | Sections 6, 8 | `maxGrassmannError`, `l2GrassmannError`, `observedOrder`, `projError`, `alignedError` with SVD minimizer, `exCurve` on $\mathrm{Gr}(2,5)$, `exCurve_not_geodesic`, `stencilStart` |
| [`Comparison.lean`](Papers/arxiv_2606_16463/Comparison.lean) | Section 7 | `tsiInterp` ($\mathrm{TSI}_n$), `projInterp` ($\mathrm{PROJ}_n$), Davis–Kahan and Weyl bounds, `three_methods_local_comparison`, `glerp_vs_tsi_normal_coord_quadratic_diff` |
| [`Geno.lean`](Papers/arxiv_2606_16463/Geno.lean) | Section 9 | `discreteGrassmannVariation`, `discreteProjVariation`, `genoInterp`, `genoProjInterp`, endpoint interpolation, `geno_accuracy_smooth` |

## Upstream Carriers & Foundations Reused

- Grassmannian manifold, charts, and connectedness: `TauCeti.finiteGrassmannian` (`PaperLib.Topology.Grassmannian.{ChordalMetric,Connectedness,Homogeneous}`).
- Riemannian manifold geometry, induced metrics, geodesics, normal neighborhoods, and first variation: `TauCeti.Geometry.Manifold.Riemannian.*` and `PaperLib.Geometry.Riemannian.WeightedStiefelExp`.
- Principal angles, acute subspaces, Frobenius sine norm, singular values, and Davis–Kahan / Weyl spectral perturbation: `TauCeti.Analysis.InnerProductSpace.*` and `PaperLib.Analysis.InnerProductSpace.SubspaceAngle`.
- Thin SVD and orthogonal Procrustes optimization: `PaperLib.Analysis.Matrix.{CompactSVD,OrthogonalProcrustes}`.
- Divided differences and Hermite–Genocchi integral calculus: `PaperLib.Algebra.Polynomial.DividedDifference`, `Mathlib.LinearAlgebra.Lagrange`, and `PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz`.

## Verification

Build the full formalization and verify the axiom footprint from the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2606_16463'
lake exe axioms --module 'Papers.arxiv_2606_16463'
```
