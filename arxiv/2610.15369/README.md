# Three Homoscedastic Gaussian Components Have at Most Four Modes (`arXiv:2610.15369`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Rintaro Okahara and Kei Kobayashi, *Three Homoscedastic Gaussian Components Have at Most Four Modes* ([`arXiv:2610.15369`](https://arxiv.org/abs/2610.15369), compiled source `Four_Modes_arXiv_HTMLfix.tex`).

## Scope

- Every compiled definition, construction, lemma, proposition, theorem, and corollary in `Four_Modes_arXiv_HTMLfix.tex` is formalized and proved unconditionally **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero `sorry` placeholders.
- All declarations live inside `namespace Papers.arxiv_2610_15369` and are re-exported by the root umbrella [`Papers/arxiv_2610_15369.lean`](Papers/arxiv_2610_15369/).

## Module Map

| Module | Paper sections | Contents |
|:--- |:--- |:--- |
| [`WhiteningGeometry.lean`](Papers/arxiv_2610_15369/WhiteningGeometry.lean) | Sec. 1–2, Sec. 6, App. A, App. C | Homoscedastic three-Gaussian mixture density `homoscedasticThreeMixture`, mode set `modes`, covariance whitening `whiteningCLE` / `whitenedMeans`, Euclidean triangle classes (`IsAcuteTriangle`, `IsRightTriangle`, `IsObtuseTriangle`, `Collinear`), separable vertex coefficients `vertexCoeff`, and the Gram determinant identity. |
| [`InverseBranches.lean`](Papers/arxiv_2610_15369/InverseBranches.lean) | Sec. 2, App. C.1 | Convex generator $\psi(t) = t - 1 - \log t$, inverse branches `lowerBranch` ($L$) and `upperBranch` ($U$), square-root uniformization `signedBranch`, coordinate barriers `coordBarrier` ($\eta_i$), coordinate branches `coordLower` / `coordUpper`, and derivative/limit identities. |
| [`CurvatureOde.lean`](Papers/arxiv_2610_15369/CurvatureOde.lean) | Sec. 3 (Lemma 3), App. D | Two-coordinate differential system `IsLowerPairOdeOn`, curvature invariant $K(\lambda)$ (`lowerPairK`), two-point variance identities, monotonicity/extremal analysis, and interval convexity of superlevel sets $\{\lambda : K(\lambda) > \alpha_i\}$. |
| [`EquilateralSharpness.lean`](Papers/arxiv_2610_15369/EquilateralSharpness.lean) | Sec. 6, App. E | Exact four-mode sharpness for the equilateral configuration with equal weights and squared circumradius $R^2 = \frac{8}{3}\log 2$ (`equilateralMixture`, `four_le_ncard_modes_equilateral_whitened`) and separated three-mode lower bounds for obtuse, right, and collinear whitened means. |
| [`BranchFiniteness.lean`](Papers/arxiv_2610_15369/BranchFiniteness.lean) | App. B (Lemma 9) | Direct analytic finiteness of simplex stationary solutions (`finite_simplex_stationary_solutions`) for arbitrary component means and positive weights without external degree bounds. |
| [`FoldBounds.lean`](Papers/arxiv_2610_15369/FoldBounds.lean) | Sec. 4 (Lemma 4, Cor. 5), App. C.1–C.2, C.5 | Fold curve $\Lambda_i(\lambda)$ (`foldCurve`), critical height $H_i(\lambda)$ (`foldCriticalHeight`), the three-fold bound on upper-branch derivative zeros (`finite_and_ncard_le_three_deriv_upperBranchSum_eq_zero`), and the single-minimum bound on the largest-barrier acute branch (`last_acute_branch_bounds`). |
| [`BranchCounts.lean`](Papers/arxiv_2610_15369/BranchCounts.lean) | Sec. 5 (Lemma 6), App. C.3–C.4 | Equal-barrier comparison threshold $V_0$, critical-height separation (`first_group_branch_bound`, `second_group_branch_bound`, `joint_three_branch_bound`), and generic branch-crossing bounds `obtuse_generic_branch_bound` ($\le 3$) and `acute_generic_branch_bound` ($\le 4$). |
| [`VariationalReduction.lean`](Papers/arxiv_2610_15369/VariationalReduction.lean) | Sec. 2, App. A (Lemma 7) | Joint location–responsibility energy `jointEnergy`, separable free energy `freeEnergy` / `separableFreeEnergy`, posterior responsibility map `posteriorProb`, and bijections `stationaryFreeEnergyEquiv` and `modesFreeEnergyEquiv` identifying modes with simplex local minima. |
| [`HessianCriterion.lean`](Papers/arxiv_2610_15369/HessianCriterion.lean) | App. A (Lemma 8), App. F (Prop. 11) | Scalar constrained-Hessian criterion in terms of $h_i = 1/p_i - a_i$ (`isLocalMinOn_separableFreeEnergy_of_coordHessianDiag_pos`, `posDef_constrainedHessianQuad_iff_sum_inv_neg`) and explicit acute-triangle mixture with two nondegenerate minima on the same upper branch (`exists_two_minima_same_upper_branch`). |
| [`DimensionReduction.lean`](Papers/arxiv_2610_15369/DimensionReduction.lean) | Sec. 1 (Cor. 2), Sec. 6 | Orthogonal subspace factorization on $P \oplus P^\perp$ (`modesSubspaceLinearIsometryEquiv`), planar reduction `exists_planar_reduction_modes` for every $d \ge 2$, and isometric embedding `embed2DtoRd` realizing sharpness in every dimension $d \ge 2$. |
| [`ModePersistence.lean`](Papers/arxiv_2610_15369/ModePersistence.lean) | App. B (Lemmas 9–10) | Unconditional mode finiteness (`finite_modes_homoscedasticThreeMixture`), isolation and strictness of modes, persistence of mode counts under small parameter perturbations (`exists_delta_modes_persistence`), Sard-based weight genericity (`exists_generic_weight_perturbation`), and generic obtuse/acute upper bounds. |
| [`MainTheorems.lean`](Papers/arxiv_2610_15369/MainTheorems.lean) | Sec. 1 (Thm. 1, Cor. 2), Sec. 5–6, App. B | Planar vertex perturbations breaking equalities among positive $a_i$, obtuse-triangle approximations of right triangles and collinear triples (`exists_obtuse_near_of_isRightTriangle`, `exists_obtuse_near_of_collinear`), Theorem 1 (`main_planar_three_gaussian_modes`), and Corollary 2 (`dimension_reduction_three_gaussian_modes`). |

## Source-to-Lean Result Index

| Paper statement | Source label | Lean declaration(s) |
|:--- |:--- |:--- |
| Theorem 1 (Main planar bound and sharpness) | `\label{thm:main}` | `Papers.arxiv_2610_15369.main_planar_three_gaussian_modes` |
| Corollary 2 (Dimension reduction) | `\label{cor:dimension}` | `Papers.arxiv_2610_15369.dimension_reduction_three_gaussian_modes`, `Papers.arxiv_2610_15369.exists_planar_reduction_modes` |
| Lemma 3 / Section 3 curvature shape lemma | `\label{lem:curvature}` | `Papers.arxiv_2610_15369.ordConnected_superlevel_lowerPairK`, `Papers.arxiv_2610_15369.ordConnected_superlevel_branchCurvatureK` |
| Lemma 4 / Section 4 three-fold derivative bound | `\label{lem:threefolds}` | `Papers.arxiv_2610_15369.finite_and_ncard_le_three_deriv_upperBranchSum_eq_zero` |
| Corollary 5 / Section 4 last acute branch | `\label{cor:lastbranch}` | `Papers.arxiv_2610_15369.last_acute_branch_bounds` |
| Lemma 6 / Section 5 critical-height separation | `\label{lem:separation}` | `Papers.arxiv_2610_15369.first_group_branch_bound`, `Papers.arxiv_2610_15369.second_group_branch_bound`, `Papers.arxiv_2610_15369.joint_three_branch_bound` |
| Appendix A correspondence of local extrema | `\label{lem:appendix-extrema}` | `Papers.arxiv_2610_15369.stationaryFreeEnergyEquiv`, `Papers.arxiv_2610_15369.isLocalMinOn_freeEnergy_openSimplex3_iff_isLocalMax`, `Papers.arxiv_2610_15369.modesFreeEnergyEquiv` |
| Appendix A scalar minimum criterion | `\label{lem:appendix-minimum}` | `Papers.arxiv_2610_15369.isLocalMinOn_separableFreeEnergy_of_coordHessianDiag_pos`, `Papers.arxiv_2610_15369.not_isLocalMinOn_separableFreeEnergy_of_two_coordHessianDiag_neg`, `Papers.arxiv_2610_15369.isLocalMinOn_separableFreeEnergy_of_unique_neg_of_sum_inv_neg`, `Papers.arxiv_2610_15369.not_isLocalMinOn_separableFreeEnergy_of_unique_neg_of_sum_inv_pos` |
| Appendix B finiteness theorem | `\label{lem:appendix-finite}` | `Papers.arxiv_2610_15369.finite_simplex_stationary_solutions`, `Papers.arxiv_2610_15369.finite_modes_homoscedasticThreeMixture` |
| Appendix B persistence of modes | `\label{lem:appendix-persistence}` | `Papers.arxiv_2610_15369.strictLocalMax_of_mem_modes_homoscedasticThreeMixture_one`, `Papers.arxiv_2610_15369.exists_delta_modes_persistence` |
| Appendix F two minima on one upper branch | `\label{counter:prop:counterexample}` | `Papers.arxiv_2610_15369.exists_two_minima_same_upper_branch` |

## Formalization Notes

Reference: Rintaro Okahara and Kei Kobayashi, *Three Homoscedastic Gaussian Components Have at Most Four Modes* (`arXiv:2610.15369`, `Four_Modes_arXiv_HTMLfix.tex`).

None.

## Source & Attribution

- **Title**: *Three Homoscedastic Gaussian Components Have at Most Four Modes*
- **Author(s)**: Rintaro Okahara, Kei Kobayashi
- **Copyright**: Copyright © 2026 Rintaro Okahara, Kei Kobayashi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.15369 (`arXiv:2610.15369v1`); arXiv math.ST (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
