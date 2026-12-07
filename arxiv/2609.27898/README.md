# A Smooth Nonnegatively Curved Sphere Whose Zero-Curvature Point Locus Has Hausdorff Dimension 1/2

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yuhang Liu, *"A Smooth Nonnegatively Curved Sphere Whose Zero-Curvature Point Locus Has Hausdorff Dimension 1/2"* (`arXiv:2609.27898`), inside `namespace Papers.arxiv_2609_27898`.

## Formalization Notes

No mathematical divergences exist between this Lean 4 formalization and the source paper (`arXiv:2609.27898`). Every definition, lemma, proposition, theorem, and remark is formalized directly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) without weakened hypotheses or external axiom pillars.

## Source & Attribution

- **Title**: *A Smooth Nonnegatively Curved Sphere Whose Zero-Curvature Point Locus Has Hausdorff Dimension 1/2*
- **Author(s)**: Yuhang Liu
- **Copyright**: Copyright © 2026 Yuhang Liu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.27898 (`arXiv:2609.27898v1`); arXiv math.DG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, lemma, proposition, theorem, and remark in the compiled LaTeX source (`Zero-Curvature_Point_Locus.tex`) is formalized with no `sorry`s under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external axiom pillars and no open-conjecture hypotheses.

The hypersurface $\Sigma^m \subset \mathbb{R}^{m+1}$ is modeled directly in `EuclideanSpace ℝ (Fin (m + 1))` as a smooth closed embedded submanifold (`Manifold.IsEmbeddedSubmanifold`) bounding a compact convex body $\Omega$, smoothly diffeomorphic (`Diffeomorph`) to the unit sphere `Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1`, equipped with its induced smooth Riemannian metric (`TauCeti.inducedRiemannianMetric` / `TauCeti.WithMetric`), sectional curvature via the Levi-Civita connection (`CovariantDerivative.sectionalCurvature`), intrinsic Riemannian distance (`TauCeti.MetricSpace.ofRiemannianMetric`), Hausdorff dimension (`dimH` and `Manifold.manifoldDimH`), and bi-Lipschitz equivalence (`BiLipschitzWith`).

## Section-to-Module Map

| Paper section / result | Lean module | Key declarations |
|:--- |:--- |:--- |
| Section 1: Zero-curvature point locus $\mathcal{Z}(g)$ | `Papers/arxiv-2609.27898/GraphCurvature.lean` | `zeroCurvatureLocus`, `mem_zeroCurvatureLocus_iff`, `IsLocalRiemannianIsometry.mem_zeroCurvatureLocus_iff` |
| Section 2.1: Cantor set $C$, scaled set $E$, Lemma 2.1 (`lem:cantor-dimension`) | `Papers/arxiv-2609.27898/CantorSet.lean` | `cantorQuarter`, `cantorQuarter_ifs_eq`, `cantorQuarter_unique_ifs`, `cantorE`, `dimH_cantorE_eq_half`, `isNowhereDense_cantorE`, `cantorRatioOfDim` |
| Section 2.2: Smooth function with prescribed zero set, Lemma 2.2 (`lem:smooth-zero-set`) | `Papers/arxiv-2609.27898/SmoothTools.lean` | `exists_smooth_nonneg_zeroSet`, `exists_smooth_even_zeroSet` |
| Section 2.3: Regularized maximum $M_\delta$, Lemma 2.3 (`lem:regularized-max`) | `Papers/arxiv-2609.27898/SmoothTools.lean` | `mollifier`, `regAbs`, `regMax`, `fderiv_fderiv_regMax_comp`, `hessian_regMax_comp_posDef`, `lemma_regularized_max` |
| Section 3: Local model $u, U_0, U, K$, Proposition 3.1 (`prop:local-model`) | `Papers/arxiv-2609.27898/LocalModel.lean` | `paperQ`, `localU1D`, `localU₀`, `localU`, `singularLocus`, `hessian_localU_diag_eq`, `proposition_local_model` |
| Section 4 (first half): Hemisphere functions $f_\pm$, global graph $F$, Proposition 4.1 (`prop:global-graph`) | `Papers/arxiv-2609.27898/GlobalGraph.lean` | `hemisphereLower`, `hemisphereUpper`, `globalF`, `fderiv_fderiv_hemisphereLower_apply`, `proposition_global_graph` |
| Section 4 (second half): Hypersurface $\Sigma$, convex body $\Omega$, diffeomorphism to $\mathbb{S}^m$, induced metric $g$ | `Papers/arxiv-2609.27898/Hypersurface.lean` | `hypersurface`, `convexBody`, `convex_convexBody`, `frontier_convexBody_eq_hypersurface`, `isEmbeddedSubmanifold_hypersurface`, `hypersurfaceDiffeomorphSphere`, `hypersurfaceMetric`, `isLocalRiemannianIsometry_lowerGraphToHypersurface`, `isLocalRiemannianIsometry_upperCollarToHypersurface` |
| Section 5 (graph Gauss equation): Fundamental forms $I, II$ and graph sectional curvature | `Papers/arxiv-2609.27898/GraphCurvature.lean` | `graphMetric`, `secondFundamentalForm_graphMapWithMetric`, `sectionalCurvature_graphMapWithMetric`, `sectionalCurvature_graph_nonneg_of_hessian_psd`, `sectionalCurvature_graph_pos_of_hessian_posDef` |
| Section 5 (global curvature) & Section 6 (bi-Lipschitz equivalence, $\dim_{\mathrm{H}}$, density), Theorem 1.1 (`thm:main`), Remark 6.1 | `Papers/arxiv-2609.27898/MainResults.lean` | `sectionalCurvature_hypersurface_nonneg`, `zeroCurvatureLocus_hypersurface_eq`, `sectionalCurvature_hypersurface_pos_of_notMem_zeroCurvatureLocus`, `biLipschitzWith_zeroLocusEquiv`, `dimH_zeroCurvatureLocus_eq`, `theorem_main`, `remark_prescribed_dimension`, `nonvacuity_dim_three` |
