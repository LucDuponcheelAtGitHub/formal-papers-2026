# Combinatorial Calabi Flows on Infinitely Triangulated Surfaces (`arXiv:2610.25745`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yuerong Bian and Xu Xu, *Combinatorial Calabi Flows on Infinitely Triangulated Surfaces* (`arXiv:2610.25745`, `arXiv:2610.25745v1`, 2026-10-19).

## Formalization Notes

- **Paper**: Yuerong Bian and Xu Xu, *Combinatorial Calabi Flows on Infinitely Triangulated Surfaces*, `arXiv:2610.25745` (`arXiv:2610.25745v1`, 2026-10-19), https://arxiv.org/abs/2610.25745.

None.

## Source & Attribution

- **Title**: *Combinatorial Calabi flows on infinitely triangulated surfaces*
- **Author(s)**: Yuerong Bian, Xu Xu
- **Copyright**: Copyright © 2026 Yuerong Bian, Xu Xu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.25745 (`arXiv:2610.25745`, `arXiv:2610.25745v1`); arXiv math.DG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every definition, lemma, proposition, theorem, and mathematical remark of `arXiv:2610.25745v1` is formalized inside `namespace Papers.arxiv_2610_25745` and proved strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems and zero open-conjecture or preprint hypotheses:

- **Section 1.2 (Definitions and Main Results)**:
  - Infinitely triangulated connected surfaces without boundary of uniformly bounded vertex degree (`IsInfiniteSurfaceTriangulation`), combinatorial distance-ball exhaustions (`ballVertices`, `ballFinset`), countability of $V$, and $L^\infty(V)$ norms and time-continuity (`IsLInfBounded`, `linfNorm`, `ContinuousInLInf`).
  - Euclidean and hyperbolic vertex scalings (`conformalScale`, `IsDiscretelyConformal`, `IsPHMetric`, `hyperConformalScale`, `IsHyperDiscretelyConformal`), discrete Laplace operators (`euclidDiscreteLaplacian`, `hyperDiscreteLaplacian`), combinatorial Calabi flow solution predicates (`IsEuclidCalabiFlowSolution`, `IsHyperCalabiFlowSolution`), and $\epsilon$-uniform nondegeneracy (`IsUniformlyNondegenerate`, `IsPHUniformlyNondegenerate`, and monotonicity in $\epsilon$).
  - Short-time existence (`exists_euclidCalabiFlow_shortTime`, `exists_hyperCalabiFlow_shortTime`) and short-time uniqueness (`euclidCalabiFlow_shortTime_unique`, `hyperCalabiFlow_shortTime_unique`).
- **Section 2 (Euclidean Combinatorial Calabi Flow)**:
  - Angle variation (`hasDerivWithinAt_triAngle_conformalScale`, `hasDerivWithinAt_triAngle_conformalScale_ev1`, `hasDerivAt_triAngle_update_adj`, `hasDerivAt_triAngle_update_self`), curvature partial derivatives (`euclidCurvatureDeriv`, `hasDerivWithinAt_discreteCurvature_conformalScale'`, `hasDerivAt_discreteCurvature_update`), and time-evolution identities for angles, curvatures, and second conformal-factor derivatives (`hasDerivWithinAt_discreteCurvature_calabiFlow`, `hasDerivWithinAt_euclidCurvatureFlowRHS`, `hasDerivWithinAt_euclidCurvatureFlowRHS_two_opp`, `IsEuclidCalabiFlowSolution.hasDerivWithinAt_euclidCurvatureFlowRHS`).
  - Uniform first- and higher-derivative bounds (`abs_euclidCurvatureFlowRHS_le`, `abs_derivWithinAt_euclidCalabiFlow_le`, `euclidCurvature_higherDer_bounds_of_solution`, `euclid_higherDer_bounds_of_activeSet`) with constants `euclidC1` and `euclidC2`.
  - Explicit Euclidean vertex-scaling angle stability and $(\epsilon/2)$-uniform nondegeneracy preservation (`euclidDelta0`, `euclidExistenceTime`, `euclidTriangle_vertexScaling_stability`, `euclid_single_triangle_stability`, `isUniformlyNondegenerate_conformalScale_of_le_euclidDelta0`), finite-ball exhaustion ODE existence, diagonal Arzelà–Ascoli compactness, $C^\infty_t$ bootstrap, and $L^\infty$ time-continuity (`continuousInLInf_of_euclidCalabiFlow`).
- **Section 3 (Hyperbolic Combinatorial Calabi Flow)**:
  - Hyperbolic vertex-scaling angle and Glickenstein–Thomas area variations (`hyperEdgeWeight_two_eq_half_tan`, `hyperAnglePartial_eq_cosh_div_and_half_tan`, `hasDerivWithinAt_hyperTriAngle_conformalScale`, `hasDerivAt_hyperTriAngle_update_adj`, `hasDerivAt_hyperTriAngle_update_self`, `hasDerivWithinAt_hyperTriArea_conformalScale`, `hasDerivAt_hyperTriArea_update_self`, `hyperAreaWeightA_eq_sum_area_partials`), curvature partial derivatives (`hyperCurvatureDeriv`, `hyperEdgeWeightB`, `hyperAreaWeightA`, `hasDerivWithinAt_hyperCurvature_conformalScale`, `hasDerivAt_hyperCurvature_update`), and second-order evolution equations (`hasDerivWithinAt_hyperEdgeWeightB`, `hasDerivWithinAt_hyperAreaWeightA`, `hasDerivWithinAt_hyperCurvature_flow`, `hasDerivWithinAt_hyperCurvatureFlowRHS`, `IsHyperCalabiFlowSolution.hasDerivWithinAt_hyperCurvatureFlowRHS`).
  - Uniform first- and higher-derivative bounds (`abs_hyperCurvatureFlowRHS_le`, `abs_derivWithinAt_hyperCalabiFlow_le`, `hyperCurvature_higherDer_bounds_of_solution`, `hyper_higherDer_bounds_of_activeSet`) with constants `hyperC1`, `hyperCK`, `hyperC2`, `hyperCB`, `hyperCA`, and `hyperC3`, together with the hyperbolic cosine-law bound `cosh_le_two_div_sin_sq_of_angles_ge`.
  - Explicit hyperbolic vertex-scaling angle stability and $(\epsilon/2)$-uniform nondegeneracy preservation (`hyperDelta0`, `hyperExistenceTime`, `hyperTriangle_vertexScaling_stability`, `hyper_single_triangle_stability`, `isPHUniformlyNondegenerate_hyperConformalScale_of_le_hyperDelta0`), short-time existence, and $L^\infty$ time-continuity (`continuousInLInf_of_hyperCalabiFlow`).
- **Section 4 (Short-Time Uniqueness)**:
  - Uniform $L^\infty$ Lipschitz estimates for the Euclidean and hyperbolic Calabi flow operators (`calabiUniquenessConst`, `four_D_cot_one_add_cot_sq_le_hyper_ratio`, `euclidCurvatureFlowRHS_linf_lipschitz_of_delta0`, `euclidCurvatureFlowRHS_linf_lipschitz`, `hyperCurvatureFlowRHS_linf_lipschitz_of_delta0`, `hyperCurvatureFlowRHS_linf_lipschitz`).
  - `a priori` $L^\infty$ bootstrap bounds (`euclidCalabiFlow_linfNorm_le_half_delta0`, `hyperCalabiFlow_linfNorm_le_half_delta0`), integral difference inequalities, Grönwall short-time uniqueness (`euclidCalabiFlow_shortTime_unique`, `hyperCalabiFlow_shortTime_unique`), and uniqueness under uniform positive angle lower bounds along the flow (`euclidCalabiFlow_linf_lipschitz_and_continuousInLInf`, `hyperCalabiFlow_linf_lipschitz_and_continuousInLInf`, `euclidCalabiFlow_shortTime_unique_of_nondegenerate`, `hyperCalabiFlow_shortTime_unique_of_nondegenerate`).
- **Intended-Domain Examples (`Witnesses.lean`)**:
  - Canonical regular degree-$6$ hexagonal triangulation `gridTriangulation` of $\mathbb{Z} \times \mathbb{Z}$ (`isInfiniteSurfaceTriangulation_gridTriangulation`) equipped with explicit curved PL (`gridCurvedPLMetric`) and PH (`gridHyperUnitMetric`) metrics admitting unique strictly non-stationary short-time Calabi flows (`existsUnique_nonstationary_euclidCalabiFlow_grid`, `existsUnique_nonstationary_hyperCalabiFlow_grid`).

## Module Map

- `Papers/arxiv_2610_25745.lean`: Top-level umbrella re-exporting all modules of the formalization.
- `Papers/arxiv_2610_25745/Surface.lean`: Infinitely triangulated surfaces without boundary, combinatorial distance-ball exhaustions, countability, and $L^\infty(V)$ norms and time-continuity.
- `Papers/arxiv_2610_25745/EuclideanVariation.lean`: Section 2.1 Euclidean angle and curvature variations, Calabi flow solution predicate, second-derivative evolution equations, curvature/cotangent bounds, and smoothness.
- `Papers/arxiv_2610_25745/EuclideanStability.lean`: Section 2.2 explicit Euclidean vertex-scaling stability threshold `euclidDelta0`, existence time `euclidExistenceTime`, single-triangle angle perturbation lemma, and $(\epsilon/2)$-nondegeneracy preservation.
- `Papers/arxiv_2610_25745/EuclideanEstimates.lean`: Section 2.2 uniform first- and second-derivative estimates (`euclidC1`, `euclidC2`) along Euclidean Calabi flows and finite active-set systems.
- `Papers/arxiv_2610_25745/HyperbolicDefs.lean`: Piecewise hyperbolic metrics, hyperbolic vertex scalings, angles, areas, curvature, $\epsilon$-uniform nondegeneracy, bridge to `DiscreteConformal.hyperAngle`, `cosh` edge bound, and flow weights `hyperEdgeWeightB` and `hyperAreaWeightA`.
- `Papers/arxiv_2610_25745/HyperbolicVariation.lean`: Section 3.1 hyperbolic angle, area, and curvature variations, hyperbolic Calabi flow solution predicate, curvature/weight bounds, and smoothness.
- `Papers/arxiv_2610_25745/HyperbolicStability.lean`: Section 3.2 hyperbolic first-derivative constant `hyperC1`, explicit stability threshold `hyperDelta0`, existence time `hyperExistenceTime`, hyperbolic angle perturbation lemma, and $(\epsilon/2)$-nondegeneracy preservation.
- `Papers/arxiv_2610_25745/HyperbolicEstimates.lean`: Section 3.1 second-order evolution identities and Section 3.2 uniform first- and higher-derivative bounds (`hyperCK`, `hyperC2`, `hyperCB`, `hyperCA`, `hyperC3`).
- `Papers/arxiv_2610_25745/PartialDerivatives.lean`: Coordinate partial derivatives (`Function.update`), hyperbolic cosine-law/half-angle-tangent identity, vertex area-variation sum identity, and surface-independent single-triangle hyperbolic stability.
- `Papers/arxiv_2610_25745/ExhaustionODE.lean`: Shared finite-ball Picard–Lindelöf existence, countable Cantor diagonal Arzelà–Ascoli $C^1$ extraction, and local-RHS $C^\infty_t$ regularity bootstrap.
- `Papers/arxiv_2610_25745/Existence.lean`: Discrete Laplace operators, two-ball locality, $L^\infty$ time-continuity, and short-time existence of Euclidean and hyperbolic combinatorial Calabi flows.
- `Papers/arxiv_2610_25745/Uniqueness.lean`: Section 4 uniform $L^\infty$ Lipschitz estimates (`calabiUniquenessConst`), bootstrap bounds, and Grönwall short-time uniqueness in both background geometries.
- `Papers/arxiv_2610_25745/Witnesses.lean`: Explicit $\mathbb{Z} \times \mathbb{Z}$ hexagonal triangulation and strictly non-stationary Euclidean and hyperbolic Calabi flow examples.
