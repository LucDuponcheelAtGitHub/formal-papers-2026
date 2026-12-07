# Product and Quotient Set Dominance in Finite Groups (`arXiv:2610.12912v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Product and Quotient Set Dominance in Finite Groups* by Yuval Amit, Lucas Chen, Christopher Housholder, Joshua Im, Joshua Khan, Steven J. Miller, Mateo Palomares, and Devayani Pradhan (`arXiv:2610.12912v1`).

## Formalization Notes

- **Authors**: Yuval Amit, Lucas Chen, Christopher Housholder, Joshua Im, Joshua Khan, Steven J. Miller, Mateo Palomares, Devayani Pradhan
- **Source**: `https://arxiv.org/abs/2610.12912` (`arXiv:2610.12912v1`)

None.

## Source & Attribution

- **Title**: *Product and Quotient Set Dominance in Finite Groups*
- **Author(s)**: Yuval Amit, Lucas Chen, Christopher Housholder, Joshua Im, Joshua Khan, Steven J. Miller, Mateo Palomares, Devayani Pradhan
- **Copyright**: Copyright © 2026 Yuval Amit, Lucas Chen, Christopher Housholder, Joshua Im, Joshua Khan, Steven J. Miller, Mateo Palomares, Devayani Pradhan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.12912 (`arXiv:2610.12912v1`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations in `Papers/arxiv_2610_12912/` reside inside `namespace Papers.arxiv_2610_12912` and are stated on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`Finset G`, `Group G`, `AddGroup A`, `CommGroup H`, `Digraph V`, `SimpleGraph V`, `SimpleGraph.merrifieldSimmonsIndex`, `DihedralGroup n`, `Equiv.Perm (Fin k)`, `Quaternion.binaryOctahedralSubgroup`, `TauCeti.characterTable`, and `TauCeti.frobeniusSchurIndicatorRow`).

- **Appendix A dihedral verification**: Appendix A's finite dihedral group check (`3 ≤ k ≤ 60`) is formalized and verified in `Papers/arxiv_2610_12912/DihedralSmall.lean` and combined with the analytic bound `k ≥ 61` (`Papers/arxiv_2610_12912/DihedralBounds.lean`) in `Papers/arxiv_2610_12912/DihedralDominance.lean` to establish `IsProductDominant (DihedralGroup n)` for every `n ≥ 3`.
- **Section 8 (*Future work*, Remark 8.1)**: Remark 8.1 notes two finite groups whose first-moment signs oppose their GAP subset-dominance classification: the binary octahedral group `2O` (GAP ID `(48, 28)`) with `M_1(2O) > 0` and `C_6 × S_3` (GAP ID `(36, 12)`) with `M_1(C_6 × S_3) < 0`. The exact first-moment evaluations `M_1(2O) = 70093671264 > 0` (`momentSum_one_binaryOctahedralSubgroup_pos` on `Quaternion.binaryOctahedralSubgroup`) and `M_1(C_6 × S_3) = -86815800 < 0` (`momentSum_one_c6_prod_d3_neg`), together with the generalized higher-moment identity `momentSum_eq_sum_forbGenDigraph`, are proved in `Papers/arxiv_2610_12912/BinaryOctahedral.lean`, `Papers/arxiv_2610_12912/Examples.lean`, and `Papers/arxiv_2610_12912/CharacterFormula.lean`; the external brute-force `2^48` and `2^36` GAP subset-dominance assertions mentioned in Remark 8.1 are not proved as theorems.

## Axioms

Beyond Lean's standard foundational axioms (`propext`, `Classical.choice`, `Quot.sound`), Theorem 6.4 in `Papers/arxiv_2610_12912/GroupFamilies.lean` relies on `Group.IsNonabelianSimple.exists_orderOf_eq_two` from `PaperLib.GroupTheory.FiniteSimpleGroup.OddOrder` (a corollary of the Feit–Thompson Odd Order Theorem `Group.isSolvable_of_odd_natCard`, itself derived from the `PaperLib` `@[megatheorem]` `PaperLib.GroupTheory.FiniteSimpleGroup.finite_isSimpleGroup_and_natCard_eq_iff`). All other modules and theorems use standard Lean axioms only.

## Module Map

### Paper Modules (`Papers/arxiv_2610_12912/`)

- `Papers/arxiv_2610_12912/Defs.lean`: Section 1 definitions of product/sum sets (`prodSet`, `sumSet`), quotient/difference sets (`quotSet`, `diffSet`), MPTQ/MSTD, MQTP/MDTS, and balanced subset predicates, signed difference `prodQuotDiff` (`d(A)`), group subset counts (`mptqCount`, `mqtpCount`, `balancedCount`), group dominance predicates (`IsProductDominant`, `IsQuotientDominant`, `IsBalancedGroup`, and additive analogues), raw moments and moment sums (`rawMoment`, `momentSum`), group statistics (`involutionCount`, `centerCard`, `squareCentralCount`, `squareRootCount`), and forbiddance digraphs (`forbProdDigraph`, `forbQuotDigraph`, `forbPPDigraph`, `forbQQDigraph`, `forbPQDigraph`, `forbGenDigraph`).
- `Papers/arxiv_2610_12912/DominanceInequality.lean`: Section 2 Cantelli concentration proof of the dominance inequality (`dom_ineq`, `isProductDominant_of_dom_ineq`, `isQuotientDominant_of_dom_ineq`, `add_dom_ineq`; Theorem 1.3).
- `Papers/arxiv_2610_12912/FirstMoment.lean`: Section 3 first-moment forbiddance identity (`momentSum_one_eq`, Lemma 3.5), functional-digraph disjoint-cycle structure and iterate formulas (Lemmas 3.6–3.7, Remark 3.8), Lucas-number exact formulas and `7^(N/4)` upper bounds (Lemmas 3.9–3.10, Corollary 3.11), and Jensen lower/upper bounds on `∑ i(F_P(g))` (`sum_forbProdDigraph_merrifieldSimmonsIndex_bounds`, Lemma 3.12).
- `Papers/arxiv_2610_12912/SecondMoment.lean`: Section 4 second-moment forbiddance identity (`momentSum_two_eq`, Lemma 4.3), path independent-set bound (`pathGraph_merrifieldSimmonsIndex_le`, Lemma 4.6), and `19^(N/6)` double-forbiddance bounds on `F_{QQ}(g, h)` and `F_{PP}(g, h)` (`forbQQDigraph_merrifieldSimmonsIndex_le`, `forbPPDigraph_merrifieldSimmonsIndex_le`, Lemma 4.7).
- `Papers/arxiv_2610_12912/AsymptoticCriteria.lean`: Section 5 asymptotic bounds on `M_1`, `M_2`, and `2^N - B` (`momentSum_one_cast_eq`, `momentSum_two_cast_le`, `two_pow_sub_balancedCount_le`, Lemma 5.1), the `(u, v)` polynomial criterion and strict coordinate decreasingness (`uvCriterionPoly`, `uvCriterionPoly_strictAntiOn_left`, `uvCriterionPoly_strictAntiOn_right`, `uvCriterionPoly_antitone`, `uvCriterion_dominance`, Lemma 5.2), and the main sequential `o(1)` product/quotient dominance criteria (`isProductDominant_eventually_of_isLittleO`, `isQuotientDominant_eventually_of_isLittleO`, `mptq_asymptotic_criteria`, Theorem 1.5).
- `Papers/arxiv_2610_12912/DihedralBounds.lean`: Section 6.1 dihedral group statistics (`centerCard_dihedralGroup`, `involutionCount_dihedralGroup`), balanced `D_1` and `D_2` edge cases (`isBalancedGroup_dihedralGroup_one`, `isBalancedGroup_dihedralGroup_two`), asymptotic product dominance (`isProductDominant_eventually_dihedralGroup`), the sharpened `(9 / 7) * 19^(N / 6)` bound on `i(F_{PP}(g, h))` (`forbPPDigraph_merrifieldSimmonsIndex_dihedral_le`, Lemma 6.1), and analytic product dominance for all `k ≥ 61` (`isProductDominant_dihedralGroup_of_ge_61`).
- `Papers/arxiv_2610_12912/DihedralSmall.lean`: Appendix A finite-range product dominance of `DihedralGroup k` for `3 ≤ k ≤ 60` (`isProductDominant_dihedralGroup_of_Icc`).
- `Papers/arxiv_2610_12912/DihedralDominance.lean`: Theorem 6.2 and resolution of Conjecture 1.1, proving `isProductDominant_dihedralGroup` for all `n ≥ 3` together with `dihedral_dominance_classification`.
- `Papers/arxiv_2610_12912/GroupFamilies.lean`: Section 6 dominance theorems for symmetric groups `Equiv.Perm (Fin k)` for all `k ≥ 6` (`isProductDominant_perm_fin_of_ge_six`, Theorem 6.3), non-abelian finite simple groups (`exists_card_le_isProductDominant_of_isNonabelianSimple`, Theorem 6.4), odd-order groups of cardinality at least `1024` (`isQuotientDominant_of_odd_card_ge`, Theorem 6.5), and finite abelian groups with `|2G| ≥ 6` and `|G| ≥ 171` (`isQuotientDominant_of_six_le_card_range_sq`, `isDiffDominant_of_six_le_card_two_smul`, Theorem 6.6).
- `Papers/arxiv_2610_12912/CharacterFormula.lean`: Section 7 orbit-divisibility lemmas (Lemmas 7.2–7.3), character-table and Frobenius–Schur indicator formulas for `L(m, g)` (`forbProdFixedCount_two_mul_eq_sum_normSq_characterTable`, `forbProdFixedCount_two_mul_add_one_eq_sum_frobeniusSchurIndicatorRow`, Lemma 7.4), Möbius inversion for cycle counts `c(m, g)` (`permCycleLengthCount_forbProdPerm_eq_inv_mul_sum_moebius`, Theorem 7.5), conjugacy-class formula for `M_1(G)` (`momentSum_one_eq_sum_conjClasses`, Theorem 7.6), and Section 8 higher-moment forbiddance identity (`momentSum_eq_sum_forbGenDigraph`).
- `Papers/arxiv_2610_12912/Examples.lean`: Section 3 `S_4` forbiddance-digraph example (`Figure 1`), Section 4 loop-deleted simple-graph example (`Figure 2`), and Section 8 `C_6 × S_3` first-moment evaluation (`momentSum_one_c6_prod_d3_neg`).
- `Papers/arxiv_2610_12912/BinaryOctahedral.lean`: Section 8 binary octahedral group evaluation on `Quaternion.binaryOctahedralSubgroup` (`momentSum_one_binaryOctahedralSubgroup_pos`).

### Reusable Library Additions (`PaperLib/`)

- `PaperLib/Combinatorics/SimpleGraph/PathCycleIndep.lean`: Fibonacci and Lucas closed forms for the Merrifield–Simmons index of path graphs (`SimpleGraph.pathGraph`) and cycle graphs (`SimpleGraph.cycleGraph`).
- `PaperLib/Combinatorics/Digraph/IndepSet.lean`: loop-sensitive independent sets and Merrifield–Simmons index on `Digraph V`, loop-deletion reduction to `SimpleGraph.induce`, and cycle-product Lucas formulas for functional permutation digraphs.
- `PaperLib/Combinatorics/SimpleGraph/IrregularIndepSet.lean`: Sah–Sawhney–Stoner–Zhao (2019) irregular-graph edge-product upper bound on `SimpleGraph.merrifieldSimmonsIndex` and its `19^(|V| / 6)` corollary for graphs with degrees in `[2, 4]`.
