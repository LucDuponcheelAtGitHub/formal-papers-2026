# Classification in Active Dimension 2 for Weighted Residual Dynamics (`arXiv:2603.15291v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Classification in Active Dimension 2 for Weighted Residual Dynamics*
- **Author(s)**: James Tian
- **Copyright**: Copyright © 2026 James Tian (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.15291 (`arXiv:2603.15291v1`, submitted 2026-03-16; compiled LaTeX source `wr-limit.tex`); arXiv math.FA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`, https://creativecommons.org/licenses/by/4.0/; full legal code at https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules ([`Papers/arxiv_2603_15291.lean`](Papers/arxiv_2603_15291/) and `Papers/arxiv_2603_15291/*.lean`) and companion [`README.md`](README.md) are an AI-generated mathematical formalization adapted from the source preprint `arXiv:2603.15291v1` by translating its definitions, lemmas, propositions, theorems, corollaries, and examples into Lean 4. No endorsement by or affiliation with the original author or copyright holder is implied.

## Mathematical Scope

Every formalizable definition, lemma, proposition, theorem, corollary, equation, and explicit example construction in Sections 1–4 of `arXiv:2603.15291v1` (stopping strictly at `\end{document}`) is formalized in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s.

Bounded positive operators on complex Hilbert spaces (`NormedAddCommGroup`, `InnerProductSpace ℂ`, `CompleteSpace`) are modeled directly as continuous linear maps `H →L[ℂ] H` equipped with the Loewner partial order, continuous functional calculus positive square root `CFC.sqrt`, rank-one operators `ContinuousLinearMap.rankOne`, isometric orthogonal decompositions `Submodule.orthogonalDecomposition`, and `2 × 2` block operators `ContinuousLinearMap.blockOp`.

## Section-to-Module Mapping

All declarations reside strictly inside `namespace Papers.arxiv_2603_15291` and are re-exported by [`Papers/arxiv_2603_15291.lean`](Papers/arxiv_2603_15291/).

| Source Item (`wr-limit.tex`) | Module | Key Lean Declarations (`Papers.arxiv_2603_15291.*`) |
| :--- | :--- | :--- |
| §1, WR map, iteration, commuting compression, weighted recursion (L90–141) | [`Defs.lean`](Papers/arxiv_2603_15291/Defs.lean) | `weightedResidual`, `weightedResidualIter`, `weightedResidual_eq_compression_of_commute`, `smul_rankOne_normalize` |
| §2, Loewner antitonicity and Vigier SOT / norm convergence (L188–204) | [`Defs.lean`](Papers/arxiv_2603_15291/Defs.lean) | `weightedResidualIter_sub_succ`, `antitone_weightedResidualIter`, `weightedResidualLimit`, `tendsto_weightedResidualIter_pointwise`, `tendsto_weightedResidualIter_norm` |
| §2, First Lemma: 2D rank-one projection norm-limit dichotomy (L221–277) | [`Defs.lean`](Papers/arxiv_2603_15291/Defs.lean) | `tendsto_weightedResidualIter_of_finrank_eq_two`, `weightedResidualLimit_of_finrank_eq_two`, `tendsto_weightedResidualIter_if_of_finrank_eq_two`, `weightedResidualLimit_rankOne_of_finrank_eq_two` |
| §2, Second Lemma: largest `R`-reducing subspace inside `uᗮ` (L279–323) | [`Defs.lean`](Papers/arxiv_2603_15291/Defs.lean) | `maxReducingOrthogonal`, `isReducing_maxReducingOrthogonal_weightedResidualIter`, `conj_maxReducingOrthogonal_weightedResidualIter`, `conj_maxReducingOrthogonal_weightedResidualLimit` |
| §2, Proposition 2.3 (`prop:2-3`) & Eq. (2.1) (`eq:2-1`): support stabilization, active block `T_n`, and determinant decay (L329–468) | [`ActiveBlock.lean`](Papers/arxiv_2603_15291/ActiveBlock.lean) | `ker_weightedResidualIter_mono`, `range_weightedResidualIter_anti`, `stabilizedSupport`, `stabilizedSupportStep`, `activeBlockIter`, `conj_orthogonal_stabilizedSupport_weightedResidualIter`, `isStrictlyPositive_activeBlockIter`, `activeDefectVec`, `activeBlockIter_rankOne_succ`, `norm_activeDefectVec_mem_Ioo`, `det_activeBlockIter_succ`, `det_activeBlockIter_eq_pow_mul`, `tendsto_det_activeBlockIter_zero` |
| §2, Example 2.4 (`exa:2-4`) & Eq. (2.2) (`eq:2-2`): 3D stabilized-support collapse (L474–621) | [`ExampleCollapse.lean`](Papers/arxiv_2603_15291/ExampleCollapse.lean) | `coupledCollapseSubspace`, `coupledCollapseUnitVec`, `coupledCollapseProj`, `coupledCollapseInit`, `range_weightedResidualIter_coupledCollapseInit`, `starProjection_coupledCollapseSubspace_unitVec`, `tendsto_weightedResidualIter_coupledCollapseInit_zero`, `weightedResidualLimit_coupledCollapseInit_eq_zero`, `range_weightedResidualLimit_coupledCollapseInit_ne` |
| §3, Eqs. (3.1)–(3.3) & Proposition 3.1 (`prop:3-1`): asymptotic block decoupling relative to `e` (L639–754) | [`BlockDecoupling.lean`](Papers/arxiv_2603_15291/BlockDecoupling.lean) | `defectDiagEntry`, `transverseProj`, `defectCouplingVec`, `defectTransverseBlock`, `defectSqrtVec`, `defectDiagEntry_weightedResidualIter_succ`, `hasSum_mul_norm_defectSqrtVec_sq`, `tendsto_defectSqrtVec_zero`, `tendsto_defectDiagEntry_zero`, `tendsto_defectCouplingVec_zero`, `conj_orthogonalDecomposition_weightedResidualLimit`, `weightedResidualLimit_apply_defect_eq_zero`, `range_weightedResidualLimit_le_orthogonal` |
| §3, Proposition 3.2 (`prop:3-2`): reducing transverse subspace persistence (L762–814) | [`BlockDecoupling.lean`](Papers/arxiv_2603_15291/BlockDecoupling.lean) | `isReducing_orthogonal_weightedResidualIter`, `conj_orthogonalDecomposition_weightedResidualIter_of_isReducing`, `conj_orthogonalDecomposition_weightedResidualLimit_of_isReducing`, `weightedResidualLimit_ne_zero_of_isReducing` |
| §3, Proposition 3.4 (`prop:3-4`): additive inverse recursion, quadratic trace blow-up, and `O(n⁻²)` smallest-eigenvalue decay (L831–928) | [`InverseDynamics.lean`](Papers/arxiv_2603_15291/InverseDynamics.lean) | `minEigenvalue`, `invQuadEntry`, `invTrace`, `minEigenvalueDecayConst`, `isStrictlyPositive_weightedResidualIter`, `ringInverse_weightedResidualIter_succ`, `invQuadEntry_weightedResidualIter_succ_sub`, `invTrace_weightedResidualIter_succ_sub`, `invQuadEntry_weightedResidualIter_ge`, `invTrace_weightedResidualIter_ge`, `minEigenvalue_weightedResidualIter_le_decayConst_div_sq`, `exists_const_minEigenvalue_weightedResidualIter_le` |
| §4, Theorem 4.1 (`thm:4-1`) & end-to-end active-dimension-2 classification (L143–149, L952–1075) | [`ActiveClassification.lean`](Papers/arxiv_2603_15291/ActiveClassification.lean) | `inner_apply_eq_zero_iff_isReducing_of_finrank_eq_two`, `weightedResidualLimit_eq_smul_rankOne_of_finrank_eq_two_of_inner_eq_zero`, `tendsto_weightedResidualIter_zero_of_finrank_eq_two_of_inner_ne_zero`, `weightedResidualLimit_smul_rankOne_dichotomy_of_finrank_eq_two`, `weightedResidualLimit_rankOne_contraction_dichotomy_of_finrank_eq_two`, `weightedResidualLimit_eq_iter_stabilizedSupportStep_of_activeDefectVec_eq_zero`, `weightedResidualLimit_dichotomy_of_finrank_stabilizedSupport_eq_two` |
| §4, Corollary 4.2 (`cor:4-2`): codimension-2 classification along `maxReducingOrthogonal` (L1077–1114) | [`ActiveClassification.lean`](Papers/arxiv_2603_15291/ActiveClassification.lean) | `tendsto_weightedResidualIter_starProjection_comp_of_finrank_orthogonal_eq_two`, `weightedResidualLimit_eq_starProjection_comp_of_finrank_orthogonal_eq_two`, `conj_maxReducingOrthogonal_weightedResidualLimit_of_finrank_orthogonal_eq_two` |
| §4, Proposition 4.3 (`prop:4-3`): stationary-point characterization on `B(E)_+` and stationarity of `T_∞` (L1121–1183) | [`BlockDecoupling.lean`](Papers/arxiv_2603_15291/BlockDecoupling.lean) | `weightedResidual_eq_self_tfae`, `weightedResidual_eq_self_iff_range_le_orthogonal`, `weightedResidual_eq_self_of_range_le_orthogonal`, `weightedResidual_weightedResidualLimit_eq_self` |

## Formalization Notes

None.
