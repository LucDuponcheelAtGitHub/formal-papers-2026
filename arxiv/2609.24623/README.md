# Formalization of `arXiv:2609.24623v1`: *From Dimension Drop to Aperiodic Order*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete, `sorry`-free Lean 4 formalization of Natalia Jurga and Dmytro Karvatskyi, *"From Dimension Drop to Aperiodic Order"* (`arXiv:2609.24623v1`, compiled source `aperiodic3.tex`).

All declarations for the paper live inside `namespace Papers.arxiv_2609_24623` and are re-exported by `Papers/arxiv_2609_24623.lean`. Supporting paper-independent foundations for rational slant projections of the four-corner Cantor set $C = C_{1/4} \times C_{1/4}$ (Kenyon 1997 / Mattila 2015, Theorem 10.5) are formalized in `PaperLib/MeasureTheory/Geometric/FourCornerCantor.lean` and `PaperLib/MeasureTheory/Geometric/FourCornerOverlap.lean`.

## Source & Attribution

- **Title**: *From Dimension Drop to Aperiodic Order*
- **Author(s)**: Natalia Jurga, Dmytro Karvatskyi
- **Copyright**: Copyright © 2026 Natalia Jurga, Dmytro Karvatskyi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.24623 (`arXiv:2609.24623v1`); arXiv math.DS (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Correspondence with `aperiodic3.tex`

Every compiled definition, table, lemma, proposition, theorem, corollary, and section remark in `aperiodic3.tex` (`arXiv:2609.24623v1`) is formalized under standard Lean axioms. In the paper, $\mathbb{N} = \{1, 2, 3, \dots\}$ denotes positive integers and $\mathbb{N}_0 = \{0, 1, 2, \dots\}$ denotes nonnegative integers; in Lean 4, natural number parameters are typed over `ℕ` with explicit positivity hypotheses `0 < x` where the source restricts to $\mathbb{N}_{\ge 1}$. Figures `Tiling.png` and `Tiling_det.png` visualize Definition 1.1 and Theorem 1.3 over $1 \le x, y \le 100$, while `mandelbrot.png` and `rauzy.png` in Section 5.1 are expository motivation figures.

| Source item (`aperiodic3.tex`) | Lean 4 declaration(s) in `Papers.arxiv_2609_24623` | Module |
|---|---|---|
| Self-similar family $E(x, y)$ & IFS $\mathcal{F}_{x,y}$ (§1, §2.1) | `biGeomDigits`, `biGeomIFS`, `biGeomSet`, `biGeomSet_eq_attractor`, `biGeomSet_eq_iUnion_biGeomIFS`, `similarityDim_biGeomIFS` | `Defs.lean` |
| Diagonal exact overlap & failure of OSC (§2.1, L294) | `biGeomIFS_one_eq_two`, `not_isFreeSemigroup_biGeomIFS_diag`, `not_satisfiesOSC_biGeomIFS_diag` | `ReductionsAndRemarks.lean` |
| Achievement-set representation $E(a_n)$ (§2.2) | `biGeomTerms`, `tsum_biGeomTerms`, `biGeomSet_eq_achievementSet` | `Defs.lean` |
| Lemma 2.1 | `multigeom_mono_step`, `multigeom_strict_mono_step` | `Defs.lean` |
| Lemma 2.2 | `multigeom_tail_step`, `multigeom_strict_tail_step` | `Defs.lean` |
| Vile & dopey sets $V, D$, $c(n)$, initial values (§1.1) | `vileSet`, `dopeySet`, `vileChar`, `one_mem_vileSet`–`ten_mem_dopeySet` | `VileDopey.lean` |
| Definition 1.1 | `paramTiling` | `VileDopey.lean` |
| Four-corner Cantor set projections (§2.3) | `biGeomSet_eq_mul_slantProj`, `biGeomSet_eq_sqrt_mul_orthoProj`, `biGeomSet_eq_div_three_mul_slantProj_fourCornerCantorSet` | `VileDopey.lean` |
| Theorem 1.2 | `main_interior_iff`, `main_cases` | `InteriorClassification.lean` |
| Table 1 | `table_black_properties`, `table_white_properties` | `EquivalentChar.lean` |
| Theorem 1.3 | `refinement_cantor_of_same`, `refinement_intervals_of_diff`, `refinement_cantorval_of_diff`, `thm_refinement` | `InteriorClassification.lean` |
| Proposition 3.1 | `prop_tableprop` | `EquivalentChar.lean` |
| Lemma 3.2 | `SameInteriorStatus`, `sameInteriorStatus_biGeomSet_comm`, `sameInteriorStatus_biGeomSet_smul`, `sameInteriorStatus_biGeomSet_shifted`, `sameInteriorStatus_biGeomSet_pow_four` | `ReductionsAndRemarks.lean` |
| Theorem 3.3 | `interior_biGeomSet_eq_empty_of_same`, `volume_biGeomSet_eq_zero_of_same`, `dimH_biGeomSet_lt_one_of_same`, `half_le_dimH_biGeomSet_of_same`, `dimH_biGeomSet_not_nat_of_same`, `homeomorph_cantorSet_of_same`, `thm_empty_interior` | `InteriorClassification.lean` |
| Theorem 3.4 | `exists_Icc_subset_biGeomSet_of_diff`, `nonempty_interior_biGeomSet_of_diff`, `biGeomSet_eq_closure_interior_of_diff`, `isFiniteUnionClosedIntervals_or_isMCantorval_of_diff`, `thm_nonempty_interior` | `InteriorClassification.lean` |
| Theorem 3.5 | `khm_interval`, `khm_finiteUnionClosedIntervals`, `khm_cantorSet` | `IntervalClassification.lean` |
| Lemma 3.6 | `orderThreshold`, `orderThreshold_log_bounds`, `orderThreshold_bounds`, `orderedBiGeomTerms`, `antitone_orderedBiGeomTerms`, `achievementSet_orderedBiGeomTerms`, `tsum_orderedBiGeomTerms` | `IntervalClassification.lean` |
| Theorem 3.7 | `isFiniteUnionClosedIntervals_biGeomSet_iff` | `IntervalClassification.lean` |
| Corollary 3.8 | `biGeomSet_eq_Icc_iff` | `IntervalClassification.lean` |
| Corollary 3.9 | `biGeomSet_eq_biUnion_disjoint_Icc_of_eq`, `card_connectedComponents_biGeomSet_of_eq` | `IntervalClassification.lean` |
| Lemma 4.1 | `vileSet_iff_two_mul_dopeySet`, `vileSet_iff_four_mul_vileSet`, `dopeySet_iff_four_mul_dopeySet`, `odd_mem_vileSet`, `four_mul_sub_two_mem_dopeySet` | `VileDopey.lean` |
| Corollary 4.2 | `vileChar_four_mul_sub_three`, `vileChar_four_mul_sub_two`, `vileChar_four_mul_sub_one`, `vileChar_four_mul` | `VileDopey.lean` |
| Lemma 4.3 | `quatSubst`, `substSeq1`, `vileChar_block_eq_quatSubst`, `substSeq1_vileChar` | `TilingProperties.lean` |
| Corollary 4.4 | `vileChar_not_periodic` | `TilingProperties.lean` |
| Proposition 4.5 | `paramTiling_symmetric` | `TilingProperties.lean` |
| Lemma 4.6 | `paramTiling_row_of_dopey`, `paramTiling_row_of_vile`, `paramTiling_col_of_dopey`, `paramTiling_col_of_vile`, `paramTiling_row_dichotomy`, `paramTiling_col_dichotomy` | `TilingProperties.lean` |
| Theorem 4.7 | `paramTiling_aperiodic` | `TilingProperties.lean` |
| Theorem 4.8 | `tilingBlockSubst`, `tilingBlockRule`, `substTiling2D`, `paramTiling_block_eq`, `paramTiling_block_rule_eq`, `substTiling2D_paramTiling`, `tilingBlockSubst_vile_vile`, `tilingBlockSubst_vile_dopey`, `tilingBlockSubst_dopey_vile`, `tilingBlockSubst_dopey_dopey` | `TilingProperties.lean` |
| Corollary 4.9 | `TilingAlphabet`, `sigmaOne`, `sigmaBlock`, `factorCoding`, `pairTiling`, `substPairTiling2D`, `pairTiling_block_eq`, `substPairTiling2D_pairTiling`, `factorCoding_pairTiling` | `TilingProperties.lean` |
| Variable contraction ratio $E_q(x, y)$ (§5.2) | `varRatioBiGeomSet`, `dimH_varRatioBiGeomSet_lt_one`, `volume_varRatioBiGeomSet_eq_zero`, `interior_varRatioBiGeomSet_eq_empty`, `nonempty_homeomorph_cantorSet_varRatioBiGeomSet`, `varRatioBiGeomSet_eq_Icc` | `ReductionsAndRemarks.lean` |
| Rational parameters reduction (§5.3) | `shiftedBiGeomSet_rat_eq`, `sameInteriorStatus_biGeomSet_rat`, `nonempty_homeomorph_biGeomSet_rat`, `rational_params_reduction` | `ReductionsAndRemarks.lean` |
| Open set condition witness $O = \mathrm{int}(E(x, y))$ (§5.4) | `interior_biGeomSet_isOSC_witness` | `EquivalentChar.lean` |

## Building

```bash
lake build
```

## Formalization Notes

- **Target source**: Natalia Jurga and Dmytro Karvatskyi, *"From Dimension Drop to Aperiodic Order"*, `arXiv:2609.24623v1` (`aperiodic3.tex`).
