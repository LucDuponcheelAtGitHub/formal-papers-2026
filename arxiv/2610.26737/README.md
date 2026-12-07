# Formalization of `arXiv:2610.26737v2` — *The sum–product conjecture holds for fixed-field lattice product constructions*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All definitions, lemmas, propositions, theorems, and corollaries in Sections 1–5 of `arXiv:2610.26737v2` are formalized faithfully under `namespace Papers.arxiv_2610_26737`, with no mathematical divergences from the preprint. Concrete non-vacuity witnesses are included for the main results, including a totally real quadratic witness on $\mathbb{Q}(\sqrt{2})$ for Corollary 1.4 (`Papers.arxiv_2610_26737.bssz_fixed_field_obstruction_adjoinRoot_X_sq_sub_two`, `Papers.arxiv_2610_26737.exists_totallyReal_deg_two_bssz_witness`), Sidon/non-Sidon benchmarks on $\mathbb{Z}$ for Lemma 3.3, and a dyadic rational arithmetic–geometric progression witness for Corollary 5.2 (`Papers.arxiv_2610_26737.maximal_sumset_dyadic_arithGeomProdSet_rat`).

## Axioms

All declarations in `Papers/arxiv_2610_26737/*.lean` compile with zero `sorry`s and depend only on the three standard Lean axioms together with one `PaperLib` `@[megatheorem]` declaration:

- Standard Lean axioms: `propext`, `Classical.choice`, `Quot.sound`
- PaperLib megatheorem: `PaperLib.NumberField.matveev_reducedDegree_linearForm_log` (Matveev 2000, Corollary 2.3), used via `NumberField.bakerWustholz_norm_prod_zpow_sub_one` in `Papers/arxiv_2610_26737/Separation.lean` for the archimedean half of Corollary 3.5. The finite-place half uses `NumberField.yu_padicLogarithms_bound`, which is proved in `PaperLib` under standard Lean axioms.

## Source & Attribution

- **Title**: *The sum-product conjecture holds for fixed-field lattice product constructions*
- **Authors**: Harrison Lemley and David Chew
- **Copyright**: Copyright © 2026 Harrison Lemley and David Chew (retained under the source license)
- **Source**: [https://arxiv.org/abs/2610.26737](https://arxiv.org/abs/2610.26737) (`arXiv:2610.26737v2`, October 26, 2026; `main.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is licensed without warranties of any kind, as set forth in Section 5 of `CC BY 4.0` ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2610_26737/*.lean`) together with `README.md` constitute an AI-generated formalization adapted from the source preprint by translating and formalizing its mathematical definitions, statements, and proofs in Lean 4. No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Scope

This directory formalizes Sections 1–5 of `arXiv:2610.26737v2` (Section 6 of the preprint consists solely of author disclosures), organized under `Papers/arxiv_2610_26737/*.lean` (`namespace Papers.arxiv_2610_26737`).

- **Supporting arithmetic infrastructure**: Builds on Kunrui Yu's $p$-adic linear forms in logarithms bound (`NumberField.yu_padicLogarithms_bound` in `PaperLib.NumberTheory.DiophantineApproximation.YuPadicLogarithms`, supplying the finite-place half of Corollary 3.5), Baker–Wüstholz's multiplicative bound (`NumberField.bakerWustholz_norm_prod_zpow_sub_one`, derived in `PaperLib` from `PaperLib.NumberField.matveev_reducedDegree_linearForm_log`, supplying the archimedean half of Corollary 3.5), Dirichlet's unit theorem, $S$-unit logarithmic lattices and exponent-height bounds (`TauCeti.NumberTheory.NumberField.SUnits.ExponentHeight`), global places and product formula (`TauCeti.NumberTheory.NumberField.Global.Places`), bounded-height unit counting (`PaperLib.NumberTheory.NumberField.UnitHeightCount`), and Minkowski finiteness in totally real number fields (`PaperLib.NumberTheory.NumberField.TotallyRealBounded`).

## Mathematical Overview & Section Mapping

| Paper Section & Item (`main.tex`) | Lean Module | Key Declarations (`Papers.arxiv_2610_26737.*`) |
|:--- |:--- |:--- |
| Sec. 1.2, Def. 1.1 & Def. 1.2 | `Papers/arxiv_2610_26737/Defs.lean` | `IsAdmissibleCoeffSet`, `IsAdmissibleCoeffFamily`, `latticeExp`, `latticeBasisGen`, `latticeTorsionPart`, `IsMulLatticeSetAt`, `IsFullDimMulLatticeFamily`, `mulLatticeProd` |
| Sec. 1.2 & Sec. 4.3, Thm. 1.3 & big-$O$ remark | `Papers/arxiv_2610_26737/MainTheorem.lean` | `fixed_field_obstruction`, `sum_product_growth_of_admissible_mulLattice`, `maximal_sumset_of_product_saving`, `maximal_sumset_of_isBigO_product_saving` |
| Sec. 1.2 & Sec. 5.1, Cor. 1.4, irregular subsets & $\mathbb{Q}(\sqrt{2})$ witness | `Papers/arxiv_2610_26737/MainTheorem.lean` | `bssz_fixed_field_obstruction`, `bssz_sum_product_growth`, `bssz_maximal_sumset_of_product_saving`, `irregular_bssz_subset_admissible`, `bssz_fixed_field_obstruction_adjoinRoot_X_sq_sub_two`, `exists_totallyReal_deg_two_bssz_witness` |
| Sec. 2.1, Product formula, Def. 2.1, Lem. 2.2 & Lem. 2.3 | `Papers/arxiv_2610_26737/Defs.lean` | `placeWeight`, `placeAbsVal`, `placeLog`, `finsum_placeWeight_mul_placeLog_eq_zero`, `absLogHeight₁_eq_finsum_placeWeight_mul_log_max`, `absLogHeight₁_zpow`, `absLogHeight₁_eq_sum_complexEmbedding_of_isIntegral`, `norm_complexLog_embedding_le`, `ratioHeight`, `ratioHeight_le_of_isAdmissibleCoeffSet` |
| Sec. 2.2–2.4, Lem. 2.4, Lem. 2.5 & Lem. 2.6 | `Papers/arxiv_2610_26737/MultiplicativeLattices.lean` | `placeExpLinearMap`, `exists_nontrivial_place_of_pos_rank`, `exists_ncard_absLogHeight₁_le_fg_subgroup_bound`, `exists_mul_fiber_ncard_le`, `exists_ncard_sdiff_zero_mulLatticeProd_bounds`, `low_ratioHeight_mulLatticeProd_size_bounds` |
| Sec. 3.1, Def. 3.2, Lem. 3.3 & Lem. 3.4 | `Papers/arxiv_2610_26737/Collisions.lean` | `addSum`, `unorderedPairs`, `unorderedRepCount`, `unorderedCollisionExcess`, `ncard_add_self_eq_sub_unorderedCollisionExcess`, `ncard_add_self_div_sq_eq`, `unorderedCollisionExcess_insert_zero_le` |
| Sec. 3.2, Cor. 3.5 & Lem. 3.6 | `Papers/arxiv_2610_26737/Separation.lean` | `exists_local_logarithmic_separation`, `exists_bounded_translate_separation` |
| Sec. 3.3, Lem. 3.7 | `Papers/arxiv_2610_26737/MultiplicativeLattices.lean` | `exists_strip_ncard_le`, `exists_strip_Icc_ncard_le` |
| Sec. 3.4 & 3.5, Prop. 3.8 & Thm. 3.1 | `Papers/arxiv_2610_26737/MaximalSumset.lean` | `exists_unorderedCollisionExcess_mulLatticeProd_le`, `exists_maximal_sumset_of_low_ratioHeight_explicit`, `exists_maximal_sumset_of_low_ratioHeight` |
| Sec. 4.1–4.2, Lem. 4.1, Lem. 4.2, Cor. 4.3 & Lem. 4.4 | `Papers/arxiv_2610_26737/Factorizations.lean` | `idealDivisorCount`, `exists_idealDivisorCount_le_absNorm_rpow`, `mulFactorizationCount`, `exists_mulFactorizationCount_le_rpow`, `exists_ncard_mul_self_ge_of_isAdmissibleCoeffSet`, `exists_scale_forcing_of_product_saving`, `exists_forced_scales_of_isMulLatticeSetAt` |
| Sec. 5.1, Lem. 5.1 & fixed-$Y$ sumset bound | `Papers/arxiv_2610_26737/BoxAdmissibility.lean` | `bsszAddBox`, `bsszUnitBox`, `bsszCoeffSet`, `bsszSet`, `unitSubgroupModTorsionEquiv`, `exists_bsszCoeffSet_ncard_bounds`, `exists_isAdmissibleCoeffSet_bsszCoeffSet`, `exists_bsszUnitBox_bounds_and_isMulLatticeSetAt`, `exists_bsszSet_add_self_ncard_le_mul` |
| Sec. 5.2, Cor. 5.2 & progression witness | `Papers/arxiv_2610_26737/Progressions.lean` | `arithProgSet`, `geomProgSet`, `arithProgSum`, `geomProgProd`, `arithGeomProdSet`, `exists_maximal_sumset_arithGeomProdSet_bound`, `maximal_sumset_arithGeomProdSet`, `maximal_sumset_dyadic_arithGeomProdSet_rat` |
