# The Geometric Cost of Normalization: Affine Bounds on the Bayesian Complexity of Neural Networks

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of Sungbae Chun, *"The Geometric Cost of Normalization: Affine Bounds on the Bayesian Complexity of Neural Networks"* (`arXiv:2603.27432v1`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

- **Source**: Sungbae Chun, *"The Geometric Cost of Normalization: Affine Bounds on the Bayesian Complexity of Neural Networks"*, `arXiv:2603.27432v1` (`template.tex`).

- **Conjecture 1 (`PostLayerNormSmuggledBiasConjecture`, `Section 2.3`)**: The paper states Conjecture 1 informally under "the same setting, with `y = LN(Wx)` and MSE loss on the `LayerNorm` output" relative to a Gaussian baseline. To rule out degenerate cases (`d = 1` where `openSimplex 1` is a singleton and `LN(Wx)` coincides up to sign on `ℝ \ {0}` with `stdGaussianMeasure 1`, rank-deficient teachers, or measures with singular support) and guard `layerNormUnit` against division by zero, `PostLayerNormSmuggledBiasConjecture` explicitly pairs `postLayerNormExpectedSquaredLoss μ W_star` against the Gaussian-input Post-`LayerNorm` baseline `postLayerNormExpectedSquaredLoss (stdGaussianMeasure d) W_star` under `2 ≤ d`, `2 ≤ m`, `IsNonDegenerateOnSpan (openSimplex d) (secondMomentMatrix μ)`, `W_star.rank = min m d`, and a.e. positive coordinate variance of `W_star.mulVec x` under both `μ` and `stdGaussianMeasure d` (jointly witnessed at `d = 5, m = 4` by `nonVacuous_postLayerNorm_hypotheses_d5_m4`).

## Source & Attribution

- **Title**: *The Geometric Cost of Normalization: Affine Bounds on the Bayesian Complexity of Neural Networks*
- **Author(s)**: Sungbae Chun
- **Copyright**: Copyright © 2026 Sungbae Chun (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.27432 (`arXiv:2603.27432v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Summary

All formalizable mathematical definitions, lemmas, propositions, theorems, corollaries, and structural remarks in `template.tex` (`arXiv:2603.27432v1`) are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms.

- **Conditional & Open-Conjecture Items**:
  - **Corollary 2 (`cor:additivity`, Layer-wise Additivity under `wrLLC`)**: formalized conditionally (`wrLLC_layerwise_additivity`) on the paper's explicit single-layer Morse–Bott reduction conjecture (`WrLLCSingleLayerReductionHypothesis`, `Section 2.4` Remark).
  - **Conjecture 1 (`conj:postln`, Post-`LayerNorm` Smuggled-Bias Degeneracy)**: formalized as the explicit `Prop` statement `PostLayerNormSmuggledBiasConjecture` (`Section 2.3`), comparing `postLayerNormExpectedSquaredLoss μ W_star` against the Gaussian-input Post-`LayerNorm` baseline `postLayerNormExpectedSquaredLoss (stdGaussianMeasure d) W_star` under non-degeneracy hypotheses on `μ` and `W_star` (`2 ≤ d`, `2 ≤ m`).
- **Empirical Sections (`Section 3`, `Section 4`, `Section 5`)**: the SGLD sampling experiments and numerical tables (`Table 1`, `Table 2`, `Table 3`, `Figure 1`, `Figure 2`) are empirical measurements of finite-sample estimator behavior; their underlying deterministic geometric thresholds (`finrank_span_paraboloidSet`, `finrank_span_hyperboloidSet`, `finrank_span_saddleSet`, `finrank_span_gaussianBumpSet`, `gaussianBump_binary_rlct_threshold`) and exact theoretical predictions at `d = 5, m = 4` (`nonVacuous_layerNorm_d5_m4`, `nonVacuous_rmsNorm_d5_m4`, `nonVacuous_simplex_duality_d5_m4`, `nonVacuous_gaussianBump_d5_m4`) are proved.

## Module Map

All declarations live strictly inside `namespace Papers.arxiv_2603_27432` across the five modules below:

- **`Papers/arxiv_2603_27432/SymmetrySpace.lean`**:
  - Linear symmetry space `symmetrySpace` (`S_ℳ := {U ∈ ℝ^{m × d} | ∀ x ∈ ℳ, U *ᵥ x = 0}`), invariance under `Submodule.span ℝ ℳ` (`mem_symmetrySpace_iff_forall_span`), and dimension `m * (d - finrank (span ℝ ℳ))` (`finrank_symmetrySpace`, `Section 2.4` Notation).
  - Zero-loss manifold `zeroLossManifold`, free and transitive additive symmetry action (`symmetrySpace_free_action`, `symmetrySpace_transitive_action`), translate and `AffineSubspace` characterization (`zeroLossManifold_eq_translate`, `zeroLossAffineSubspace`), and codimension `m * finrank (span ℝ ℳ)` (`codim_zeroLossSubspace`, `Theorem 1(i)–(ii)`).
  - Downstream multi-layer loss invariance (`multilayer_network_symmetry_invariance`, `Section 2.4` Remark).
  - Homogeneous lift `homogLift`, `affineSymmetrySpace`, linear equivalence `affineSymmetrySpaceEquiv`, span dimension `finrank (vectorSpan ℝ ℳ) + 1` (`finrank_span_homogLiftSet`), and affine symmetry dimension `m * (d - finrank (vectorSpan ℝ ℳ))` (`finrank_affineSymmetrySpace`, `Section 2.6` Remark).
- **`Papers/arxiv_2603_27432/NormalizationGeometry.lean`**:
  - Zero-sum hyperplane `zeroSumHyperplane` (`finrank_zeroSumHyperplane`, `Section 2.2`).
  - `LayerNorm` constraint sphere `layerNormSphere` (`mem_layerNormSphere_of_coordVar_pos`, `span_layerNormSphere_eq_zeroSumHyperplane`, `finrank_span_layerNormSphere`, `Section 2.2`).
  - `RMSNorm` constraint sphere `rmsNormSphere` (`mem_rmsNormSphere_of_ne_zero`, `span_rmsNormSphere_eq_top`, `finrank_span_rmsNormSphere`, `Section 2.2`, `Appendix A`).
  - Open probability simplex `openSimplex` (`span_openSimplex_eq_top`, `finrank_span_openSimplex`, `finrank_vectorSpan_openSimplex`, `openSimplex_not_antipodal`) and smuggled bias decomposition `simplexCenter`, `smuggledBias`, `simplex_mulVec_decomp` (`Section 2.3`, `Appendix A`).
  - Curvature vs. flatness hypersurfaces `paraboloidSet`, `hyperboloidSet`, `saddleSet`, and `gaussianBumpSet` (`finrank_span_paraboloidSet`, `finrank_span_hyperboloidSet`, `finrank_span_saddleSet`, `finrank_span_gaussianBumpSet`, `Section 3`).
  - Top reduced singular homology nontriviality `sphere_reducedHomology_nontrivial` for `S^{d-1}` (`1 ≤ d`) and non-containment of spheres in proper affine subspaces `sphere_not_subset_proper_affineHyperplane` (`Appendix A`).
- **`Papers/arxiv_2603_27432/RankManifold.lean`**:
  - Rank manifold `rankSet` (`ℛ_r := {A ∈ ℝ^{m × d} | rank(A) = r}`): smooth (`C^ω`) embedded submanifold structure of dimension `r * (m + d - r)` and codimension `(m - r) * (d - r)` via the local Schur complement submersion (`isEmbeddedSubmanifold_rankSet`, `exists_inducedManifold_rankSet`, `Theorem 2`, `thm:rank_manifold`).
  - Constrained weight manifold `constrainedWeightSet` (`W_{ℳ,r}`): smooth (`C^ω`) embedded submanifold structure of dimension `r * (d - d_s + m - r)` (`isEmbeddedSubmanifold_constrainedWeightSet`, `exists_inducedManifold_constrainedWeightSet`, `Theorem 3`, `thm:constrained_weight`).
- **`Papers/arxiv_2603_27432/RLCTReduction.lean`**:
  - Expected squared loss `expectedSquaredLoss`, trace identity `expectedSquaredLoss_eq_trace`, symmetry invariance `expectedSquaredLoss_add_left_of_mem_symmetrySpace`, and span non-degeneracy `IsNonDegenerateOnSpan`.
  - Exact quadratic local RLCT `hasLocalRLCTAt_expectedSquaredLoss` and `localRLCT_expectedSquaredLoss` (`λ = m * finrank (span ℝ ℳ) / 2`), and **Theorem 1** (`symmetryInducedRLCTReduction`, `lem:symmetry_llc`, `Δλ = m * (d - d_s) / 2`).
  - **Corollary 1** (`llcDrop_normalization`, `llcDrop_layerNorm`, `llcDrop_rmsNorm`, `cor:llc_drop`), **Corollary 2** (`WrLLCSingleLayerReductionHypothesis`, `wrLLC_layerwise_additivity`, `cor:additivity`), **Corollary 3** (`affineExpectedSquaredLoss`, `affineLLCDrop`, `cor:affine_llc`), **Proposition 1** (`simplexBiasDuality_linear`, `simplexBiasDuality_affine`, `prop:simplex_duality`), **Conjecture 1** (`stdGaussianMeasure`, `secondMomentMatrix`, `postLayerNormExpectedSquaredLoss`, `PostLayerNormSmuggledBiasConjecture`, `conj:postln`), and the binary curvature RLCT threshold (`gaussianBump_binary_rlct_threshold`, `Section 3`).
- **`Papers/arxiv_2603_27432/Main.lean`**:
  - Explicit simplex substitution duality (`rankOneAllOnes`, `simplexBiasSubstitutionInvariant`, `mem_affineSymmetrySpace_openSimplex_iff`, `Proposition 1(ii)`).
  - Symmetry-type matching principle on general hyperplanes (`affineHyperplane`, `finrank_vectorSpan_affineHyperplane`, `finrank_span_affineHyperplane`, `hyperplane_symmetry_type_matching`, `Section 2.6` Remark).
  - Orthogonal projection second-moment matrix `spanProjectionMatrix` (`isNonDegenerateOnSpan_spanProjectionMatrix`) and concrete joint non-vacuity witnesses (`nonVacuous_layerNorm_d5_m4`, `nonVacuous_rmsNorm_d5_m4`, `nonVacuous_simplex_duality_d5_m4`, `nonVacuous_gaussianBump_d5_m4`, `nonVacuous_rank_and_constrained_d5_m4`, `nonVacuous_postLayerNorm_hypotheses_d5_m4`, `nonVacuous_wrLLC_layerwise_additivity_L2`, `nonVacuous_curvatureHypersurfaces_membership`).
