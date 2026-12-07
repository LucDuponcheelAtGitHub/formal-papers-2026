# Building Codes with Transversal CCZ Using Projective Geometry and SAT Solvers (`arXiv:2610.09341v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Bohan Lu and Kenneth R. Brown**, *"Building codes with transversal CCZ using projective geometry and SAT solvers"* (`arXiv:2610.09341v2`), built on `Mathlib`, `TauCeti`, and `PaperLib`.

## Formalization Notes

None.

## Source & Attribution

- **Title**: *Building codes with transversal CCZ using projective geometry and SAT solvers*
- **Author(s)**: Bohan Lu, Kenneth R. Brown
- **Copyright**: Copyright © 2026 Bohan Lu, Kenneth R. Brown (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.09341 (`arXiv:2610.09341v2`); arXiv quant-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Pure-algebraic proof of Proposition 4.3 & Theorem 4.5 (`n ≥ 39`)**: Rather than relying on external Reed–Muller normal-form weight tables (`RM(3, 7)` weights `< 40`), graph-isomorphism reduction (`nauty`), or SAT solver runs in Appendix D.4, this formalization derives `16 ≤ d_X` directly for multiplicity-free CH codes (`sixteen_le_xDist_of_satisfiesCH`), deduces `32 ≤ n` and `6 ≤ s` from the coset first moment (`thirty_two_le_card_of_isProjective`, `six_le_xStabRank_of_satisfiesCH`), proves the exact projective second-moment inequality `n^2 - 65 n + 1024 ≥ 0` on the `1`-augmented code (`thirty_nine_le_card_of_isProjective_of_even`), and eliminates odd lengths `≤ 38` via `translatedSupport` (`thirty_nine_le_card_of_isProjective`), establishing `39 ≤ n` unconditionally (`thirty_nine_le_card_of_satisfiesCH`, `thirty_nine_le_card_of_cssCode_of_satisfiesCH`). All intermediate structural tools of Section 4.1–4.2 and Appendix D.1–D.3 (`Theorem 4.1`, `Lemma 4.2`, `Lemma D.1`, `Lemma D.2`, `Corollary D.3`, `Lemma D.4`, `Lemma 4.4`, `Corollary D.5`, and `dim V_P = 15` at `s = 5`) are also formalized in full.
- **Example 3.7 (`[[47, 3, 3]]` non-native CH obstruction)**: `arXiv:2610.09341v2` cites Jacinto et al. (`[jacintoCompactFactories2026]`) in Example 3.7 without printing its `9 × 47` generator matrix in the source TeX. In `Q48And47Examples.lean`, we construct and verify an explicit projective `s = 6` `[[47, 3, 3]]` CH witness (`p47Pts`, `s47Matrix`, `k47Matrix`, `q47CSSCode`) on the affine-4-flat complement `{v ∈ 𝔽₂⁶ \ {0} | ¬(v₀ = 1 ∧ v₁ = 1)}` with `d_X = 16` and `d_Z = 3`, prove a 15-term linear inconsistency certificate over `ZMod 4` (`not_exists_zmod4_solution_q47`) ruling out both `AdmitsTTdagCCZ` and every single-qubit diagonal Clifford correction, and certify existence of a `CZ`-assisted diagonal Clifford correction via Theorem 3.3.
- **Experimental search counts and external bounds**: The general subspace-complement family `subspaceComplementBlockMatrix p q` and block criterion (`Corollary 2.4`, `Proposition 3.8`) are formalized generically for all `p, q`, and the `(p, q) = (4, 2)` code `Q_{48}` is completely formalized. Empirical search lower bounds for `7 ≤ p + q ≤ 9` in Table 3, the external concurrent exclusion of `39 ≤ n ≤ 46` by Wills, Jain, and Singh (2026) cited in Table 4, and the open discussion in Section 5 are not formalized as standalone claims.

## Module Architecture

### Reusable Library Module (`PaperLib`)

* [PaperLib/InformationTheory/Coding/NestedCSSCode.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/InformationTheory/Coding/NestedCSSCode.lean):
  Paper-independent nested-linear-code formulation of CSS quantum codes `NestedCSSCode` (`c₂ ≤ c₁`), Euclidean duality `dual`, stacked generator construction `ofStacked`, symplectic stabilizer bridge (`stabilizerSubmodule`, self-orthogonality, normalizer quotient dimension `2 * logicalDim`), `ℕ∞` and guarded `ℕ` minimum distances, coordinate reindexing, puncturing `zDist` monotonicity, equivalence with parity-check `CSSCode` (`CSSCode.toNestedCSSCode`, `NestedCSSCode.exists_cssCode`), and Steane's `[[7, 1, 3]]` code (`steaneNestedCSSCode`).

### Paper Modules (`Papers.arxiv_2610_09341`)

* [Papers/arxiv-2610.09341.lean](Papers/arxiv_2610_09341/): Top-level export module re-exporting the entire formalization.
* [Defs.lean](Papers/arxiv_2610_09341/Defs.lean): Nine Campbell–Howard conditions (`SatisfiesCHK`, `SatisfiesCHKS`, `SatisfiesCHS`, `SatisfiesCH`), `IsMultiplicityFree`, `colIndicator`, `originIndicator`, `subsetMonomial`, `QubitSpace`, `compKet`, `cosetLogicalKet`, `omega8`, `diagQubitOp`, `transversalT`, `physS`, `physZ`, `physCZ`, `globalPhaseOp`, `IsDiagCliffordProduct`, `IsDiagCliffordOp`, `IsSingleQubitDiagCliffordOp`, `RealizesLogicalCCZ`, `signedWeight`, `transversalTPattern`, `IsSingleQubitTransversalCCZ`, `AdmitsTTdagCCZ`, `subspaceComplementPts`, `FGBlockCoord`, `subspaceComplementBlockMatrix`, `fg48Matrix`, `fg48Code`, `q48LabelMap`, `q48LogicalMatrix`, `q48CSSCode`, `q48FlipPoly`, `q48FlipVec`, and `q48SignVec`.
* [BooleanReedMuller.lean](Papers/arxiv_2610_09341/BooleanReedMuller.lean): Appendix A.1 XOR integer lift (`bitLift_sum`), Bravyi–Haah modulo-8 weight expansion (`hammingNorm_sum_modEq_eight`), overlap parities, multilinear coefficient extraction, origin indicator, `AGL` invariance, and Section 3.1 column-indicator / Reed–Muller coset characterizations (Lemma 3.2).
* [SubspaceComplement.lean](Papers/arxiv_2610_09341/SubspaceComplement.lean): Section 2 `8`-divisibility ladder (`satisfiesCHS_of_isDivisible_eight`), Lemma 2.1 (`isMultiplicityFree_iff_three_le_zDist`), hyperplane-section weight formula, subspace-complement block parameters (Corollary 2.4), `[48, 6, 24]` parameters and `60`/`3` weight distribution of `fg48Code`, and permutation-equivalence uniqueness of `FG48` (Proposition 2.3).
* [CodeOperations.lean](Papers/arxiv_2610_09341/CodeOperations.lean): Appendix A.2 code-space CH characterization (Corollary A.6), row operations and coordinate puncturing (Lemma A.8), and Appendix B candidate label subspace `labelCandSubspace` with Algorithm 1 soundness/completeness.
* [SupportSpectrum.lean](Papers/arxiv_2610_09341/SupportSpectrum.lean): Section 4.1 Reed–Muller support spectrum (Theorem 4.1), Appendix D.2 `AGL` syndrome action (Lemma D.2), translated-support exclusion (Corollary D.3), and affine-flat obstructions including uniform `n ∈ {15, 16}` exclusion (Lemma 4.2).
* [ProjectiveAndXDist.lean](Papers/arxiv_2610_09341/ProjectiveAndXDist.lean): Appendix D.1 projective puncturing reduction (Lemma D.1), `GL(3, 2)` row-operation invariance, and the `16 ≤ d_X` minimum logical `X`-distance bound (`sixteen_le_xDist_of_satisfiesCH`).
* [TransversalCriteria.lean](Papers/arxiv_2610_09341/TransversalCriteria.lean): Section 3.2 diagonal Clifford CCZ equivalence (Theorem 3.3), signed-overlap criterion (Proposition 3.5), `ZMod 4` linear system (Corollary 3.6), and block signed-weight criterion (Proposition 3.8).
* [LengthLowerBound.lean](Papers/arxiv_2610_09341/LengthLowerBound.lean): Section 4.2 first-moment `32 ≤ n` and `6 ≤ s` stabilizer-rank lower bound (Proposition 4.3, `dim V_P = 15` at `s = 5`), stabilizer-rank & hyperplane reductions (Lemma D.4, Lemma 4.4, Corollary D.5), and the algebraic length lower bound `39 ≤ n` (Theorem 4.5).
* [Q48And47Examples.lean](Papers/arxiv_2610_09341/Q48And47Examples.lean): `Q_{48}` indicator, CH verification, degree-6 RM coset, `rank = 9`, `[[48, 3, 3]]` parameters with `d_X = 16`, parity-check `CSSCode` realization (`exists_cssCode_q48`), closed-form `26 T + 22 T^\dagger` transversal CCZ pattern and Appendix C.5 / Figure 1 tables (Proposition 3.9), plus the explicit `[[47, 3, 3]]` CH witness and `ZMod 4` obstruction (Example 3.7).

## Paper-to-Lean Coverage

| Source item (`arXiv:2610.09341v2`) | File & line | Lean declaration(s) | Module |
|:--- |:--- |:--- |:--- |
| CSS codes & logical states | `expedited_introduction.tex:28` (Section 1) | `NestedCSSCode`, `cosetLogicalKet` | `NestedCSSCode`, `Defs` |
| Table 1 (Nine CH conditions K1–S3) | `expedited_introduction.tex:107` (Table 1) | `SatisfiesCHK`, `SatisfiesCHKS`, `SatisfiesCHS`, `SatisfiesCH` | `Defs` |
| `8`-divisibility ladder (Section 2) | `expedited_fg48_spine.tex:6` | `divisibility_ladder_of_isDivisible_eight`, `satisfiesCHS_of_isDivisible_eight` | `SubspaceComplement` |
| Lemma 2.1 (`d_Z ≥ 3` iff multiplicity-free) | `expedited_fg48_spine.tex:41` (Lemma 2.1) | `isMultiplicityFree_iff_three_le_zDist`, `isMultiplicityFree_of_isProjective` | `SubspaceComplement` |
| Hyperplane section weight (Section 2) | `expedited_fg48_spine.tex:86` | `hammingNorm_vecMul_eq_card_sub_section` | `SubspaceComplement` |
| Definition 2.2 (Subspace complements) | `expedited_fg48_spine.tex:93` (Definition 2.2) | `subspaceComplementPts`, `subspaceComplementMatrix`, `subspaceComplementCode` | `Defs`, `SubspaceComplement` |
| Proposition 2.3 (Uniqueness of `FG48`) | `expedited_fg48_spine.tex:112` (Proposition 2.3) | `fg48Code`, `parameters_fg48Code`, `isPermutationEquivalent_fg48Code_of_projective_divisible` | `SubspaceComplement` |
| Corollary 2.4 (Block form) | `expedited_fg48_spine.tex:172` (Corollary 2.4) | `FGBlockCoord`, `subspaceComplementBlockMatrix`, `isPermutationEquivalent_subspaceComplementCode` | `Defs`, `SubspaceComplement` |
| Definition 3.1 (Column indicator) | `expedited_criterion.tex:13` (Definition 3.1) | `colIndicator`, `hammingNorm_colIndicator` | `Defs`, `BooleanReedMuller` |
| Monomial & clause-sum CH bridges | `expedited_criterion.tex:78,90` (Section 3.1) | `satisfiesCH_iff_colIndicator_dotProduct`, `satisfiesCH_iff_clause_sum` | `BooleanReedMuller` |
| Lemma 3.2 (`RM` coset & degree `s`) | `expedited_criterion.tex:111` (Lemma 3.2) | `colIndicator_sub_cosetRep_mem_reedMullerCode`, `colIndicator_mem_reedMullerCode_exact` | `BooleanReedMuller` |
| Worked Example & Table 2 (`Q_{48}` indicator & `κ`) | `expedited_criterion.tex:147-182` (Worked Example, Table 2) | `colIndicator_fg48Matrix_append`, `colIndicator_q48Stacked_deg6`, `satisfiesCH_q48`, `parameters_q48CSSCode`, `exists_cssCode_q48` | `BooleanReedMuller`, `Q48And47Examples` |
| Theorem 3.3 (CH iff diagonal Clifford CCZ) | `expedited_criterion.tex:202` (Theorem 3.3) | `satisfiesCH_of_isDiagCliffordOp_realizesLogicalCCZ_up_to_phase`, `exists_isDiagCliffordProduct_realizesLogicalCCZ_of_satisfiesCH`, `satisfiesCH_iff_exists_isDiagCliffordOp` | `TransversalCriteria` |
| Definition 3.4 (`T/T^\dagger` implementation) | `expedited_criterion.tex:249` (Definition 3.4) | `signedWeight`, `transversalTPattern`, `IsSingleQubitTransversalCCZ`, `AdmitsTTdagCCZ` | `Defs` |
| Proposition 3.5 (Signed-overlap criterion) | `expedited_criterion.tex:262` (Proposition 3.5) | `isSingleQubitTransversalCCZ_iff_signed_overlaps`, `signedWeight_add_stabilizer_modEq_eight` | `TransversalCriteria` |
| Corollary 3.6 (`Z_4` linear system) | `expedited_criterion.tex:310` (Corollary 3.6) | `admitsTTdagCCZ_iff_zmod4_system`, `exists_zmod4_solution_of_isSingleQubitDiagCliffordOp_realizesLogicalCCZ` | `TransversalCriteria` |
| Example 3.7 (`[[47, 3, 3]]` CH witness & obstruction) | `expedited_criterion.tex:336` (Example 3.7) | `q47CSSCode`, `satisfiesCH_q47`, `parameters_q47CSSCode`, `not_exists_zmod4_solution_q47`, `not_admitsTTdagCCZ_q47`, `not_exists_singleQubitDiagCliffordOp_q47` | `Q48And47Examples` |
| Proposition 3.8 (Block signed-weight criterion) | `expedited_criterion.tex:348` (Proposition 3.8) | `isSingleQubitTransversalCCZ_fgBlockCoord_iff`, `isSingleQubitTransversalCCZ_fgBlockCoord_of_stabilizer`, `isSingleQubitTransversalCCZ_fgBlockCoord_of_satisfiesCH_stabilizer` | `TransversalCriteria` |
| Proposition 3.9, Figure 1 & App C.5 (`Q_{48}` pattern) | `expedited_criterion.tex:384`, `tpattern_closedform.tex`, App C.5 | `q48FlipVec`, `q48SignVec`, `hammingNorm_q48FlipVec`, `q48BlockFlipCounts`, `card_q48SignVec_eq_one_and_neg_one`, `signedWeight_q48SignVec_*`, `q48_block_weights`, `isSingleQubitTransversalCCZ_q48`, `q48CliffordCorrection` | `Defs`, `Q48And47Examples` |
| Theorem 4.1 (Admissible block lengths) | `expedited_minimality.tex:35` (Theorem 4.1) | `satisfiesCHS_iff_colIndicator_mem_or_add_originIndicator`, `satisfiesCHS_projective_iff`, `syndromeMatrix_puncturedSupport_properties` | `SupportSpectrum` |
| Lemma 4.2 (Affine-flat & `n ∈ {15, 16}` obstruction) | `expedited_minimality.tex:79` (Lemma 4.2) | `IsAffineFlatOfDim`, `not_satisfiesCH_of_affineFlat_le_four`, `not_satisfiesCH_of_affineFlat_sdiff_zero_le_four`, `not_satisfiesCH_of_projective_card_fifteen_or_sixteen` | `SupportSpectrum` |
| Proposition 4.3 (Stabilizer-rank lower bound `s ≥ 6`) | `expedited_minimality.tex:90` (Proposition 4.3) | `thirty_two_le_card_of_isProjective`, `finrank_labelCandSubspace_s5`, `six_le_xStabRank_of_satisfiesCH` | `LengthLowerBound` |
| Lemma 4.4 (Stabilizer-rank reduction) | `expedited_minimality.tex:96` (Lemma 4.4) | `labelDiffSet`, `card_two_le_ncard_labelDiffSet_le`, `exists_rank_reduction_of_card_lt` | `LengthLowerBound` |
| Theorem 4.5 (Length lower bound `n ≥ 39`) | `expedited_minimality.tex:121` (Theorem 4.5) | `thirty_nine_le_card_of_isProjective`, `thirty_nine_le_card_of_satisfiesCH`, `thirty_nine_le_card_of_satisfiesCH_of_three_le_zDist`, `thirty_nine_le_card_of_cssCode_of_satisfiesCH` | `LengthLowerBound` |
| Lemma A.1 & Corollary A.2 (XOR expansion & parity) | `expedited_appendix_artifacts.tex:9,25` | `bitLift_sum`, `hammingNorm_sum_modEq_eight`, `two_mul_bitLift_mul`, `hammingNorm_add_add_two_mul_mul` | `BooleanReedMuller` |
| Lemmas A.3–A.5 (Coeffs, `δ₀`, `AGL` invariance) | `expedited_appendix_artifacts.tex:47,69,86` | `multilinearCoeff_eq_alternating_sum`, `originIndicator_notMem_reedMullerCode_pred`, `aglFuncRep_inv_mem_reedMullerCode_iff` | `BooleanReedMuller` |
| Corollary A.6, Def A.7 & Lemma A.8 (Code ops & puncturing) | `expedited_appendix_artifacts.tex:171,212,220` | `satisfiesCH_iff_codeSpace`, `SatisfiesCH.fromRows_ones`, `SatisfiesCH.of_row_ops`, `exists_rowBasis_matrix`, `punctureCols`, `zDist_le_punctureCols` | `CodeOperations` |
| Appendix B & Algorithm 1 (`V_P` & label search) | `expedited_appendix_artifacts.tex:299-404` | `evSupport`, `labelCandSubspace`, `IsAdmissibleLabelPair`, `ExtendsAdmissiblePair`, `satisfiesCH_iff_admissiblePair_ne_zero_and_extends`, `extendsAdmissiblePair_basis_sum_iff` | `CodeOperations` |
| Lemma D.1 & minimum `d_X ≥ 16` | `expedited_appendix_artifacts.tex:681` (Lemma D.1) | `exists_projective_puncture`, `exists_projective_puncture_of_three_le_zDist`, `sixteen_le_xDist_of_satisfiesCH` | `ProjectiveAndXDist` |
| Lemma D.2 & Corollary D.3 (Affine equivalence & `a₀` shift) | `expedited_appendix_artifacts.tex:840,892` | `aglTransformSyndrome`, `satisfiesCH_aglTransformSyndrome_iff_of_even`, `not_satisfiesCH_of_range_col_eq_translatedSupport` | `SupportSpectrum` |
| Lemma D.4 & Corollary D.5 (Projection & hyperplane reduction) | `expedited_appendix_artifacts.tex:1072,1195` | `projection_properties`, `exists_projective_reduction_of_projection`, `exists_hyperplane_reduction` | `LengthLowerBound` |

## Verification

Verified on frozen `HEAD` with:

```bash
lake build PaperLib.InformationTheory.Coding.NestedCSSCode
lake exe runLinter --no-build PaperLib.InformationTheory.Coding.NestedCSSCode
lake exe module-system 'Papers.arxiv_2610_09341' PaperLib.InformationTheory.Coding.NestedCSSCode
lake exe axioms --module 'Papers.arxiv_2610_09341'
lake exe axioms --module PaperLib.InformationTheory.Coding.NestedCSSCode
```
