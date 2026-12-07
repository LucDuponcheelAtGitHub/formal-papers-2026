# Formalization of arXiv:2609.01226v1 — *A Projection Identity for Simplices: Sharp Inequalities, Converse Results, and Affine Projections*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

None.

## Source & Attribution

- **Title**: *A Projection Identity for Simplices: Sharp Inequalities, Converse Results, and Affine Projections*
- **Author(s)**: Quang Hung Tran
- **Copyright**: Copyright © 2026 Quang Hung Tran (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.01226 (`arXiv:2609.01226v1`); arXiv math.MG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

- **Source file**: `projection_identity_simplices.tex` (`arXiv:2609.01226v1`)
- **Root umbrella**: `Papers/arxiv-2609.01226.lean` (`Papers.arxiv_2609_01226`)
- **Upstream carriers & foundations**: Built over `Mathlib`, `TauCeti` (`TauCeti.Analysis.InnerProductSpace.Projection.PrincipalAngle`, `TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius`, `TauCeti.Analysis.InnerProductSpace.CourantFischer`, `TauCeti.Analysis.InnerProductSpace.SchurHorn`, `TauCeti.Analysis.InnerProductSpace.Orthonormal.Family`, `TauCeti.Analysis.InnerProductSpace.OrthogonalFamily`, `TauCeti.LinearAlgebra.Trace.Idempotent`), and `PaperLib` (`PaperLib.Analysis.InnerProductSpace.RayleighTrace`).
- **Axiom status**: Complete, `sorry`-free formalization of all definitions, lemmas, propositions, theorems, corollaries, and remarks in Sections 1–7 of `arXiv:2609.01226v1`, proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Mathematical Summary

1. **Standing Notation, Frame Operator, and Gram Matrix (`StandingNotation.lean`)**:
   - Models edge systems `u : Fin n → EuclideanSpace ℝ (Fin n)` with nonzero edges, right edge systems (`IsRightEdgeSystem`), `originSimplex`, normalized directions `unitEdge`, opposite orthotope vertex `orthotopeOpposite`, root-mean-square radius `edgeRmsRadius`, and scaled edge points `scaledEdgePt`.
   - Defines the unit-edge column matrix `E = unitEdgeMatrix u`, frame matrix `M = E Eᵀ = frameMatrix u`, frame endomorphism `frameEnd u`, and unit Gram matrix `G = Eᵀ E = unitGramMatrix u`, proving `tr M = tr G = n`, positive definiteness under linear independence, and `M = I ↔ IsRightEdgeSystem u`.
2. **Operator Identity, Master Identity, and Ambient Dimension (`MasterIdentity.lean`)**:
   - Proves the Hilbert–Schmidt operator identity $\sum_i \|T \mathbf{u}_i\|^2 / \|\mathbf{u}_i\|^2 = \|T\|_{\mathrm{HS}}^2$ and Cauchy–Schwarz inequality with equality characterization on arbitrary finite-dimensional real inner product spaces (`operator_hilbertSchmidt_identity`, `operator_hilbertSchmidt_inequality`, `operator_hilbertSchmidt_eq_iff`).
   - Proves `sum_norm_starProjection_unitEdge_sq` and the master projection identity `master_projection_identity`:
     $$\sum_{i=1}^n \frac{B_i H_i^2}{SA_i^2} = n\lambda^2 + (1 - 2\lambda)\operatorname{tr}(QM).$$
   - Formalizes the ambient-dimension principal-angle trace formula $\operatorname{tr}(Q P_V) = \sum_j \cos^2 \vartheta_j$ and the characterization $\operatorname{tr}(Q P_V) = \dim L \iff L \subseteq V$.
3. **Right Simplices and Sharp One-Parameter Inequalities (`RightSimplex.lean`, `RightSimplexCases.lean`)**:
   - Proves the right-simplex identity $n\lambda^2 - 2k\lambda + k$, the sharp inequality $\sum_i B_i H_i \le \sqrt{n\lambda^2 - 2k\lambda + k}\,SP$, the equality criterion $SA_i = c\|(Q - \lambda I)\mathbf{e}_i\|$, and attainability for every $\lambda \in \mathbb{R}$, including the exceptional cases $\lambda = 0$ and $\lambda = 1$ (`rightSimplex_constant_sharp`).
   - Formalizes the specializations $\lambda = 1$ (Cor. 3.3, including the motivating $k = 1$ inequality $\sum_i A_i H_i \le \sqrt{n - 1}\,SP$ and the $k = n - 1$ hyperplane case), $\lambda = 0$ (Cor. 3.4, Pythagorean complementarity, and the $k = 1$ direction-cosines identity $\sum_i \cos^2 \alpha_i = 1$), the optimal parameter $\lambda = k / n$ (Cor. 3.5), and the midpoint degeneracy $\lambda = 1 / 2$ (Rem. 3.6).
4. **General Simplices and the Gram Spectrum (`GramSpectrum.lean`, `KyFanEquality.lean`, `SpectralCollapse.lean`)**:
   - Defines the ordered eigenvalues $\mu_1 \ge \cdots \ge \mu_n > 0$ of `frameEnd u` (coinciding with `unitGramMatrix u`) and the Ky Fan partial sums $\sigma_k^+$ and $\sigma_k^-$.
   - Proves the Ky Fan trace bounds $\sigma_k^- \le \operatorname{tr}(QM) \le \sigma_k^+$, the regime-dependent distance bounds for $\lambda < 1/2$, $\lambda = 1/2$, and $\lambda > 1/2$, the $\lambda \in \{0, 1\}$ bounds and Cauchy–Schwarz inequalities, exact invariant-subspace equality characterizations, universal attainment of all four extremal bounds, and collapse of $[\sigma_k^-, \sigma_k^+]$ to $\{k\}$ if and only if the simplex is right (`spectralSumUpper_eq_finrank_iff_isRightEdgeSystem`, `spectralSumLower_eq_finrank_iff_isRightEdgeSystem`), illustrated on a concrete non-orthogonal tetrahedron (`nonOrthogonalTetraEdges`).
5. **Converse Characterizations, Minimum Detecting Subspaces, and Quantitative Estimates (`ConverseCharacterization.lean`, `DetectingSubspaces.lean`, `QuantitativeEstimate.lean`)**:
   - Proves the three-way equivalence characterizing right edge systems via constancy of the $k$-dimensional projection sum for $\lambda \ne 1/2$ or of the $k = 1$, $\lambda = 0$ line sum, together with automatic linear independence (`tfae_isRightEdgeSystem_converse`).
   - Proves that the exact minimum number of $k$-dimensional subspaces ($1 \le k \le n - 1$) needed to detect orthogonality is $N = n(n+1)/2 - 1$ (`isLeast_orthogonalityDetecting_card`), combining a linear-algebraic dimension count + Schur–Horn frame realization for the lower bound with spanning of $\operatorname{Sym}_0(n)$ by $Q_L - (k/n)I$ for the upper bound, and constructs the explicit $k = 1$ detecting family of coordinate and bisector lines (`explicitLineDetectingFamily`).
   - Proves the optimal quantitative bounds $c_n \Theta \le \max_L |\Delta(L)| \le \sqrt{(n-1)/n}\,\Theta$ with $c_n = 1/\sqrt{n}$ ($n$ even) and $c_n = 1/\sqrt{n-1}$ ($n$ odd), and constructs genuine non-orthogonal simplex sharpness witnesses via Schur–Horn realization (`quantitative_upper_sharp`, `quantitative_lower_sharp`).
6. **Affine Projection Subspaces (`AffineProjection.lean`, `AffineProjectionBounds.lean`)**:
   - Formalizes orthogonal projection onto a nonempty affine subspace $L' = \mathbf{p} + L_0$, perpendicular foot $\mathbf{q} = \overrightarrow{SF}$, distance $d = \operatorname{dist}(S, L')$, reciprocal-squared edge sum $\mathbf{z} = \sum_i \mathbf{u}_i / SA_i^2$, and opposite-facet altitude $h$ (connected to `Affine.Simplex.height`), proving the affine master identity (`affine_master_projection_identity`) and right-simplex altitude identity $h^{-2} = \sum_i SA_i^{-2}$ (`sum_inv_edge_sq_eq_inv_simplexAltitude_sq`).
   - Proves the right-simplex affine projection identity in terms of $d/h$ and $\cos\varphi$ (`rightSimplex_affine_projection_identity`), the $\lambda = 0$ sum $k + d^2 / h^2$, the sharp lower bound $(n - 1)\lambda^2 - 2k\lambda + k$ with equality characterizations for $\lambda \ne 0$ and $\lambda = 0$ and sharpness (`rightSimplex_affine_lower_sharp`), the midpoint identity at $\lambda = 1/2$, and a concrete $\mathbb{R}^3$ right-tetrahedron example (`rightTetraEdges123`).
7. **Vector Form Identities and Sharp Inequalities (`VectorForm.lean`)**:
   - Specializes the right-simplex projection identity to the diagonal line $\mathbb{R}\mathbf{v}$ ($\mathbf{v} = \sum_i \mathbf{u}_i$) to obtain the weighted vector identity $\sum_i \|\,\|\mathbf{u}_i\|^2 \mathbf{v} + t\|\mathbf{v}\|^2 \mathbf{u}_i\,\|^2 / \|\mathbf{u}_i\|^2 = (nt^2 + 2t + 1)\|\mathbf{v}\|^4$, the sharp inequality $\sum_i \|\,\|\mathbf{u}_i\|^2 \mathbf{v} + t\|\mathbf{v}\|^2 \mathbf{u}_i\,\| \le \sqrt{nt^2 + 2t + 1}\,\|\mathbf{v}\|^3$, equality criteria for $t = 0$ and $t \ne 0$, the $t = -1$ specialization, and the bridge recovering the motivating line inequality (`vector_projection_sub_recovers_motivating`).

## Source-to-Lean Correspondence

| Paper Item (`projection_identity_simplices.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 1 & 2.1, Standing notation, trace identity `tr M = tr G = n` (lines 56–143) | `StandingNotation.lean` | `IsRightEdgeSystem`, `originSimplex`, `unitEdge`, `orthotopeOpposite`, `edgeRmsRadius`, `scaledEdgePt`, `unitEdgeMatrix`, `frameMatrix`, `frameEnd`, `unitGramMatrix`, `trace_frameMatrix`, `trace_unitGramMatrix`, `frameMatrix_eq_one_iff`, `subspaceProjTrace`, `normalizedProjDistSqSum` |
| Sec. 2.2, Thm. 2.1 (Operator form: Hilbert–Schmidt identity & inequality, lines 147–179) | `MasterIdentity.lean` | `hilbertSchmidtNorm`, `operator_hilbertSchmidt_identity`, `operator_hilbertSchmidt_inequality`, `operator_hilbertSchmidt_eq_iff` |
| Sec. 2.2, Lem. 2.2 (Trace lemma, lines 181–198) | `MasterIdentity.lean` | `sum_norm_starProjection_unitEdge_sq` |
| Sec. 2.2, Prop. 2.3 (Master identity, lines 200–221) | `MasterIdentity.lean` | `master_projection_identity`, `sum_dist_scaledEdgePt_starProjection_sq_div_sq` |
| Sec. 2.2, Rem. 2.4 (Ambient dimension, lines 223–234) | `MasterIdentity.lean` | `ambient_frame_eq_starProjection`, `ambient_trace_starProjection_eq_sum_principalCosines_sq`, `ambient_trace_starProjection_eq_sum_cos_sq`, `ambient_trace_starProjection_eq_finrank_iff` |
| Sec. 3, Thm. 3.1 (Right-simplex identity, inequality, and equality case, lines 241–274) | `RightSimplex.lean` | `rightSimplex_projection_identity`, `rightSimplex_dist_sq_div_sum`, `rightSimplex_projection_inequality`, `rightSimplex_projection_eq_iff` |
| Sec. 3, Cor. 3.2 (Sharpness of the constant, lines 276–297) | `RightSimplex.lean` | `rightSimplex_exists_lengths_eq_of_ne`, `rightSimplex_exists_lengths_eq_at_zero_iff`, `rightSimplex_exists_lengths_eq_at_one_iff`, `rightSimplex_constant_sharp` |
| Sec. 1 (Motivating line inequality) & Sec. 3.1, Cor. 3.3 (`λ = 1` case, lines 84–89, 301–312) | `RightSimplexCases.lean` | `rightSimplex_dist_sub_sq_sum`, `rightSimplex_dist_sub_sum_le`, `rightSimplex_dist_sub_sharp`, `rightSimplex_line_dist_sum_le`, `rightSimplex_hyperplane_dist_sum_le` |
| Sec. 3.1, Cor. 3.4 (`λ = 0` case, lines 314–327) | `RightSimplexCases.lean` | `rightSimplex_dist_origin_sq_sum`, `rightSimplex_dist_origin_sum_le`, `rightSimplex_dist_origin_sharp`, `dist_sub_starProjection_sq_add_dist_origin_sq`, `sum_cos_angle_edge_sq_eq_one` |
| Sec. 3.1, Cor. 3.5 (Optimal parameter `λ = k / n`, lines 329–343) | `RightSimplexCases.lean` | `rightSimplex_coeff_complete_sq`, `rightSimplex_optimal_param_inequality`, `rightSimplex_optimal_param_sharp` |
| Sec. 3.1, Rem. 3.6 (Midpoint value `λ = 1 / 2`, lines 345–357) | `RightSimplexCases.lean` | `norm_starProjection_sub_half_unitEdge_sq`, `dist_midpoint_starProjection_eq_half`, `rightSimplex_sum_edge_le` |
| Sec. 4, Thm. 4.1 (Ky Fan trace bounds, inequality part, lines 373–398) | `GramSpectrum.lean` | `frameEigenvalues`, `frameEigenvalues_eq_unitGramEigenvalues`, `spectralSumUpper`, `spectralSumLower`, `kyFan_subspaceProjTrace_bounds`, `normalizedProjDistSqSum_bounds_of_lt_half`, `normalizedProjDistSqSum_eq_of_eq_half`, `normalizedProjDistSqSum_bounds_of_gt_half` |
| Sec. 4, Cor. 4.2 (Gram spectral bounds, inequality part, lines 414–427) | `GramSpectrum.lean` | `gram_dist_origin_sq_bounds`, `gram_dist_sub_sq_bounds`, `gram_dist_sum_le_of_lt_half`, `gram_dist_sum_le_of_gt_half` |
| Sec. 4, Thm. 4.1 & Cor. 4.2 equality & attainment (lines 399–423) | `KyFanEquality.lean` | `subspaceProjTrace_eq_spectralSumUpper_iff`, `subspaceProjTrace_eq_spectralSumLower_iff`, `exists_subspace_subspaceProjTrace_eq_spectralSumUpper`, `exists_subspace_subspaceProjTrace_eq_spectralSumLower`, `exists_subspace_gram_dist_origin_sq_eq_spectralSumUpper`, `exists_subspace_gram_dist_origin_sq_eq_spectralSumLower`, `exists_subspace_gram_dist_sub_sq_eq_sub_spectralSumUpper`, `exists_subspace_gram_dist_sub_sq_eq_sub_spectralSumLower` |
| Sec. 4, Lem. 4.3 (Spectral interval collapse, lines 431–447) | `SpectralCollapse.lean` | `spectralSumLower_le_finrank_and_le_spectralSumUpper`, `spectralSumUpper_eq_finrank_iff_isRightEdgeSystem`, `spectralSumLower_eq_finrank_iff_isRightEdgeSystem`, `nonOrthogonalTetraEdges`, `spectralSum_strict_nonOrthogonalTetraEdges` |
| Sec. 5.1, Thm. 5.1 (Converse characterization, lines 465–496) | `ConverseCharacterization.lean` | `pairwise_inner_eq_zero_iff_forall_subspace_normalizedProjDistSqSum`, `pairwise_inner_eq_zero_iff_forall_line_dist_origin_sq_sum`, `tfae_isRightEdgeSystem_converse`, `linearIndependent_of_forall_subspace_normalizedProjDistSqSum`, `exists_unit_frame_of_posDef_trace_eq` |
| Sec. 5.2, Thm. 5.2 (Minimum number of detecting subspaces, lines 502–556) | `DetectingSubspaces.lean` | `IsOrthogonalityDetectingFamily`, `no_orthogonalityDetectingFamily_of_lt`, `span_starProjection_sub_smul_id_eq_top`, `exists_orthogonalityDetectingFamily`, `isLeast_orthogonalityDetecting_card`, `explicitLineDetectingFamily`, `isOrthogonalityDetectingFamily_explicitLineDetectingFamily` |
| Sec. 5.3, Thm. 5.3 (Quantitative orthogonality defect estimate, lines 560–645) | `QuantitativeEstimate.lean` | `orthogonalityDefect`, `lineNormalizedGap`, `quantitativeLowerConst`, `orthogonalityDefect_sq_eq_hilbertSchmidtNorm_sq`, `isGreatest_abs_lineNormalizedGap`, `sSup_abs_lineNormalizedGap_eq_opNorm`, `quantitative_upper_bound`, `quantitative_lower_bound`, `quantitative_bounds`, `quantitative_upper_sharp`, `quantitative_lower_sharp` |
| Sec. 6, Lem. 6.1 & Lem. 6.2 (General affine identity & altitude formula, lines 649–716) | `AffineProjection.lean` | `affineStarProjection`, `affineOriginFoot`, `affineOriginDist`, `reciprocalEdgeSum`, `simplexAltitude`, `affine_master_projection_identity`, `inner_reciprocalEdgeSum_edge`, `coe_affineSpan_range_eq_hyperplane`, `sum_inv_edge_sq_eq_inv_simplexAltitude_sq` |
| Sec. 6, Thm. 6.3, Cor. 6.4, Cor. 6.5, Rem. 6.6 (Affine right-simplex identity, bounds, and correction terms, lines 720–792) | `AffineProjectionBounds.lean` | `rightSimplex_affine_projection_identity`, `rightSimplex_affine_dist_origin_sq_sum`, `rightSimplex_affine_projection_lower_bound`, `rightSimplex_affine_projection_eq_lower_iff_of_ne_zero`, `rightSimplex_affine_projection_eq_lower_iff_at_zero`, `rightSimplex_affine_lower_sharp`, `rightSimplex_affine_dist_sub_lower_bound`, `rightSimplex_affine_midpoint_identity`, `rightTetraEdges123` |
| Sec. 7, Thm. 7.1 & Cor. 7.2 (Vector form identities & inequalities, lines 796–876) | `VectorForm.lean` | `starProjection_span_sum_orthogonal`, `vector_projection_identity`, `vector_projection_inequality`, `vector_projection_eq_at_zero`, `vector_projection_eq_iff_of_ne_zero`, `vector_projection_sharp`, `vector_projection_sub_identity`, `vector_projection_sub_inequality`, `vector_projection_sub_eq_iff`, `vector_projection_sub_sharp`, `vector_projection_eq_rightSimplex_line`, `vector_projection_sub_recovers_motivating` |

## Module Breakdown

| Module | Lines |
|:--- | ---: |
| `Papers/arxiv-2609.01226/StandingNotation.lean` | 465 |
| `Papers/arxiv-2609.01226/MasterIdentity.lean` | 626 |
| `Papers/arxiv-2609.01226/RightSimplex.lean` | 482 |
| `Papers/arxiv-2609.01226/RightSimplexCases.lean` | 380 |
| `Papers/arxiv-2609.01226/GramSpectrum.lean` | 433 |
| `Papers/arxiv-2609.01226/KyFanEquality.lean` | 733 |
| `Papers/arxiv-2609.01226/SpectralCollapse.lean` | 379 |
| `Papers/arxiv-2609.01226/ConverseCharacterization.lean` | 722 |
| `Papers/arxiv-2609.01226/DetectingSubspaces.lean` | 585 |
| `Papers/arxiv-2609.01226/QuantitativeEstimate.lean` | 1,001 |
| `Papers/arxiv-2609.01226/AffineProjection.lean` | 517 |
| `Papers/arxiv-2609.01226/AffineProjectionBounds.lean` | 392 |
| `Papers/arxiv-2609.01226/VectorForm.lean` | 532 |
| `Papers/arxiv-2609.01226.lean` | 184 |
| **Total (`Papers/arxiv-2609.01226*`)** | **7,431** |
