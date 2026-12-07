# Counterexamples to Charpin's Conjecture on BCH Codes

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Run Zheng, Yaoran Yang, Yutong Zhang, Haode Yan, and Maosheng Xiong,
*"Counterexamples to Charpin's Conjecture on BCH codes"*, `arXiv:2607.28741v3`
(https://arxiv.org/abs/2607.28741).

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** None. All definitions, intermediate lemmas, propositions, theorems, corollaries, appendix dimension identities, and Table 1 parameter rows from `arXiv:2607.28741v3` are formalized inside `namespace Papers.arxiv_2607_28741` and proved unconditionally under standard Lean axioms.

## Module Map

| Module | Source Section(s) | Main Formalized Results |
| :--- | :--- | :--- |
| `Papers/arxiv_2607_28741/CyclotomicDigits.lean` | Section II-B | $q$-cyclotomic cosets `cyclotomicCosetNat`, coset leaders `cosetLeader`, $q$-adic vectors `qAdicVec`, $q$-weight `qWeight`, cyclic shift matrix `shiftMatrix`, and Proposition 1 (`prop1_part1`, `prop1_part2`, `prop1_part3`, `cosetLeader_eq_self_of_shift_gt`). |
| `Papers/arxiv_2607_28741/BCHCode.lean` | Sections I, II-A, II-B | Cyclic defining sets `definingSet`, dimension formula Eq. (3) (`finrank_cyclicCodeOfGenPoly_eq_card_sdiff_definingSet`), inclusion characterization Eq. (4) (`cyclicCodeOfGenPoly_le_iff_definingSet_subset`), minimal-polynomial factorization (`map_minpoly_pow_eq_prod_cyclotomicCosetNat`), primitive narrow-sense BCH codes `bchCode` with defining set Eq. (5) (`definingSet_bchGenPoly`), canonical `PaperLib` bridges (`bchCode_eq_coding_bchCode`, `bchGenPoly_eq_coding_bchGenPoly`, `definingSet_eq_image_val_coding_definingSet`, `val_zmod_cosetLeader_eq_cosetLeader`), BCH bound (`le_hammingMinDist_bchCode`), Bose distance `boseDistance` with coset-union criterion (`biUnion_cyclotomicCosetNat_ne_iff_cosetLeader`) and Eq. (6) (`boseDistance_eq_self_iff_cosetLeader`), and finite-field `CharpinConjecture`. |
| `Papers/arxiv_2607_28741/PuncturedGRM.lean` & `Papers/arxiv_2607_28741/AxWeightMod.lean` | Sections II-C & III | Punctured generalized Reed–Muller codes `puncturedGRMCode` (`puncturedGRMCode_eq_punctureAt`, `mem_puncturedGRMCode_iff_exists_reducedMvPoly`), cyclic counterpart `pgrmCyclicCode` with Eq. (7) (`definingSet_pgrmGenPoly`), canonical coordinate bijection `pgrmCoordEquiv` and two-way Delsarte–Goethals–MacWilliams code identification (`mem_pgrmCyclicCode_iff_exists_mvPolynomial`, `mem_pgrmCyclicCode_iff_mem_puncturedGRMCode`, `map_puncturedGRMCode_eq_pgrmCyclicCode`), Lemma 1 (`ax_zero_count_dvd`, `ax_zero_count_dvd_of_lt`, Ax 1964), and Corollary 1 (`hammingNorm_mod_eq_zero_or_sub_one_of_mem_puncturedGRMCode`, `hammingNorm_mod_eq_zero_or_sub_one_of_mem_pgrmCyclicCode`, Eq. 8). |
| `Papers/arxiv_2607_28741/BinaryQuadForms.lean` & `Papers/arxiv_2607_28741/KasamiLin.lean` | Section III (Lemma 2) | Constructive proof over characteristic-2 finite fields of Lemma 2 (`hammingMinDist_bchCode_kasamiLin`, Kasami & Lin 1972): $d(\mathcal{C}_{(2,m,\delta)}) = \delta$ for $\delta = 2^{m-1-j} - 2^{m-1-j-i} - 1$. |
| `Papers/arxiv_2607_28741/MainDeltaCosets.lean` & `Papers/arxiv_2607_28741/MainTheorem.lean` | Sections I, IV, & V | Designed distance `mainDelta` and $q$-adic vector `mainDeltaVec` (Eq. 11), Step 1 (`cosetLeader_mainDelta`, `boseDistance_mainDelta`), Step 2 (`bchCode_le_pgrmCyclicCode`, `bchCode_le_map_puncturedGRMCode`, `mem_puncturedGRMCode_of_mem_bchCode`, Eq. 14), Step 3 (`mainDelta_add_pow_le_hammingMinDist`, Eq. 1), Step 4 (`hammingMinDist_bchCode_mainDelta_of_card_eq_two`, Eq. 18), full 3-part Theorem 1 (`main_theorem`), gap bounds (`pow_le_hammingMinDist_sub_boseDistance`, `pow_div_four_le_hammingMinDist_sub_boseDistance`, `exists_bchCode_gap_ge`), Section V subfamily bound and $\Theta(n^{1/3})$ cube bounds (`pow_subfamily_le_hammingMinDist_sub_boseDistance`, `subfamily_bound_cube_bounds`), and disproof of Charpin's conjecture (`not_charpinConjecture`). |
| `Papers/arxiv_2607_28741/SubTwoConfigs.lean` & `Papers/arxiv_2607_28741/DimensionAppendix.lean` | Section I (Eq. 2, Table 1) & Section VI Appendix | Non-defining set Eq. (19) (`sdiff_definingSet_bchGenPoly_mainDelta`), Cases 1–3 counts $N_1, N_2, N_3$ (`card_nonDefiningSetOfCard_one`, `card_nonDefiningSetOfCard_two`, `card_nonDefiningSetOfCard_three`), closed-form dimension formula Eq. (2) (`finrank_bchCode_mainDelta`), Table 1 rows $m = 13..17$ (`table1_row_13`..`table1_row_17`), and concrete $\mathbb{F}_2$ witness (`exists_zmod2_table1_row_13`). |

## Formalization Notes

None. All compiled claims and equations in `arXiv:2607.28741v3` hold verbatim and are formalized faithfully without modifications or omissions.

## Source & Attribution

- **Title**: *Counterexamples to Charpin's Conjecture on BCH codes*
- **Author(s)**: Run Zheng, Yaoran Yang, Yutong Zhang, Haode Yan, Maosheng Xiong
- **Copyright**: Copyright © 2026 Run Zheng, Yaoran Yang, Yutong Zhang, Haode Yan, Maosheng Xiong (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.28741 (`arXiv:2607.28741v3`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
