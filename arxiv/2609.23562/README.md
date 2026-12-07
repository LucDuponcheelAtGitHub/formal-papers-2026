# Refined Sum Formulas for Finite Multiple Zeta Values of Level Two

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Zhenlu Wang's *"Refined sum formulas for finite multiple zeta values of level two"* (`arXiv:2609.23562`).

## Formalization Notes

Source checked: `Sum_FMZVLevTwo.tex` (`arXiv:2609.23562`, submitted 2026-09-20).

None.

## Source & Attribution

- **Title**: *Refined sum formulas for finite multiple zeta values of level two*
- **Author(s)**: Zhenlu Wang
- **Copyright**: Copyright © 2026 Zhenlu Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.23562 (`arXiv:2609.23562v1`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, lemmas, propositions, theorems, corollaries, displayed identities, and concrete examples in the compiled source `Sum_FMZVLevTwo.tex` (`arXiv:2609.23562`, submitted 2026-09-20). All declarations in `Papers/arxiv_2609_23562/` are isolated in `namespace Papers.arxiv_2609_23562` and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`s and no additional axioms.

The formalization is stated directly on shared mathematical carriers:
- `MultipleZeta.KanekoZagierRing` ($\mathcal{A} = \prod_p \mathbb{Z}/p\mathbb{Z} / \bigoplus_p \mathbb{Z}/p\mathbb{Z}$) with its canonical $\mathbb{Q}$-algebra structure,
- `MultipleZeta.finiteMultipleZetaLevelTwo` ($\zeta_{\mathcal{A}}^{(2)}$) and `MultipleZeta.truncatedMultipleHarmonicSum` ($H_M^{(K)}$),
- `MvPowerSeries.formalExp` and `MvPowerSeries.formalLog` over commutative $\mathbb{Q}$-algebras.

Published external prerequisites invoked by the paper—namely the level-two harmonic stuffle product, even-weight vanishing $\zeta_{\mathcal{A}}^{(2)}(2m) = 0$ (Kaneko–Murakami–Yoshihara 2023, Proposition 2.1), Lehmer's congruence, and the block-index evaluation $\zeta_{\mathcal{A}}^{(2)}(\{2\}^a, 1, \{2\}^b)$ (Hessami Pilehrood–Hessami Pilehrood–Tauraso 2014, Theorem 5.4)—are proved in full under standard Lean axioms in `PaperLib.NumberTheory.MultipleZeta.FiniteLevelTwo` and `PaperLib.NumberTheory.MultipleZeta.LevelTwoBlock`.

## Section-to-Module Mapping

| Paper Section / Result | Source Labels / Locations | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Section 1: Index sets, sums, generating series | Introduction, L161–244 | `Papers/arxiv_2609_23562/Defs.lean` | `indexWeight`, `indexHeight`, `weightIndexSet`, `heightIndexSet`, `parityIndexSet`, `paritySum`, `parityCoeffRec`, `parityCoeffClosed`, `heightSum`, `fixedWeightDepthSum`, `maxHeightSum`, `twoVarPowerSum`, `ozSeries`, `ozLogExponent`, `fixedWeightDepthSeries`, `heightZeroSeries`, `maxHeightSeries` |
| Section 2: Positional parity-restricted sum (Lemma 2.1, Eqs. (2.2)–(2.6), Lemma 2.2, Theorem 1.1, Corollary 2.3, examples) | `\label{sec:parity-sum}`, L202–211, L246–395 | `Papers/arxiv_2609_23562/ParitySum.lean` | `paritySum_even_mul_sum_eq_zero`, `paritySum_pos_rec`, `paritySum_downward`, `paritySum_max_depth`, `parityCoeffRec_eq_parityCoeffClosed`, `paritySum_eq_closed`, `sum_parityIndexSet_eq_closed`, `paritySum_last_odd`, `paritySum_example_five_two`, `paritySum_example_seven_three` |
| Section 3.1: Primewise product & Ohno–Zagier type relation (Lemma 3.1, Theorem 1.2, Remark 1.3) | `\label{subsec:proofTheorem}`, L225–237, L412–476 | `Papers/arxiv_2609_23562/OhnoZagier.lean` | `mvPowerSeries_formalExp_transfer_kanekoZagier`, `ozSeriesPrime_eq_prod`, `ozSeriesPrime_eq_prod_alpha_beta`, `ozSeries_eq_formalExp`, `formalLog_ozSeries`, `map_ozPolyTerm_eq_sub_pow_sub_pow` |
| Sections 3.2–3.3: Fixed weight/depth, height zero, and height one (Corollaries 3.2–3.4, recurrences, examples) | `\label{eq:fixed-wtdep}`, L478–602 | `Papers/arxiv_2609_23562/HeightSums.lean` | `fixedWeightDepthSeries_eq_formalExp`, `subst_sub_fixedWeightDepthSeries`, `fixedWeightDepthSum_eq_alternating_sum`, `fixedWeightDepthSum_of_odd_sub`, `sum_choose_fixedWeightDepthSum_of_even_sub`, `heightZeroSeries_eq_formalExp`, `mul_finiteMultipleZetaLevelTwo_all_ones`, `heightSum_one_eq_sum_list`, `heightSum_one_eq`, `heightSum_depth_three_one` |
| Section 3.4: Maximal height, two-block insertion, and repeated twos (Corollary 3.5, Proposition 3.6, Remark 3.7) | `\label{eq:maxheight}`, L604–740 | `Papers/arxiv_2609_23562/MaxHeight.lean` | `maxHeightSeriesPrime_eq_prod_gamma_delta`, `maxHeightSeries_eq_formalExp`, `coeff_formalLog_maxHeightSeries`, `maxHeightSum_two_mul_add_one`, `maxHeightSum_two_mul_add_two`, `blockSquareProdSeries_eq_one`, `sum_antidiagonal_replicate_two_insert`, `sum_replicate_two_one_replicate_two`, `mul_finiteMultipleZetaLevelTwo_replicate_two`, `finiteMultipleZetaLevelTwoList_replicate_two` |
| Paper re-export entry point | — | `Papers/arxiv_2609_23562.lean` | Re-exports all five modules above |
