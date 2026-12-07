# Formalization of *On a class of combinatorial group invariants* (`arXiv:2609.20516v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On a class of combinatorial group invariants*
- **Author(s)**: Arthur Fernandes, Claudio Qureshi, Lucas Reis, Sávio Ribas
- **Copyright**: Copyright © 2026 Arthur Fernandes, Claudio Qureshi, Lucas Reis, Sávio Ribas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.20516 (`arXiv:2609.20516v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes every compiled definition, construction, remark, example, lemma, proposition, corollary, and theorem of Fernandes, Qureshi, Reis, and Ribas, *On a class of combinatorial group invariants* (`paper-FQRR-final.tex`, `arXiv:2609.20516v1`), including the cited external results used in the proofs — Cameron (2010, Theorem 1) on recovering the directed power graph from the undirected power graph (proved in `PaperLib.GroupTheory.PowerGraph.Directed`) and Fernandes–Reis (2024, Theorem 1.3) on $P_5 \le P_6$ — as well as the infinite family in Remark `rem:example`.

Two minor localized discrepancies in the source preprint (the five-element list in the $\mathbb{Z}_2 \times \mathbb{Z}_4$ example at `paper-FQRR-final.tex:255-257` and the $i = 1$ identity count in Remark `rmk1` at `paper-FQRR-final.tex:770-772`) are formalized with counterexamples and sharp repairs; see `## Formalization Notes` below. Every downstream lemma, proposition, corollary, and theorem of the paper remains true and is proved in full. Section 6 of the paper (*Conclusion and open problems*, `paper-FQRR-final.tex:826-867`) poses four open problems (`paper-FQRR-final.tex:834-836`, `prob:1` at `848-850`, `854-856`, and `862-864`) and makes no additional proved claims.

## Module Structure

All paper-specific declarations live in `namespace Papers.arxiv_2609_20516` and are re-exported by `Papers/arxiv_2609_20516.lean`.

| File | Contents |
| --- | --- |
| `Papers/arxiv_2609_20516/Defs.lean` | Core definitions: `orderMultiset`, `VertexWeightedDigraph`, `cyclicSubgroupDigraph`, `powerMapDigraph`, Remark `rem:P2-P5` (`rel₅_iff_forall_equiv_zpow`), induced objects on $A \subseteq \mathcal{C}_G$ and Remark (L324–326), relations `Rel₁`–`Rel₆` and `RelByIdx`, partition orderings `PartitionLe`/`Eq`/`Lt`, group classes `AllFiniteGroups`, `FiniteNilpotentGroups`, `FiniteNilpotentAlphaGroups`, `IsCompatibleSystem`, `IsHereditary`, `solCount`, `rootCount`, `IsAlphaSetFor`, `IsAlphaSet`, `IsAlphaGroup`, `maxSubgroups`. |
| `Papers/arxiv_2609_20516/CompatibleGenerators.lean` | Theorem `lem:comp` (`exists_compatibleSystem_full`), Corollary `cor:comp` (`exists_compatibleSystem`), compatibility index/prime-power corollaries, and the Example (L255–257) counterexample (`not_compatibleSystem_zmod2_zmod4_five`) and repaired 6-element compatible system (`example_compatibleSystem_zmod2_zmod4`). |
| `Papers/arxiv_2609_20516/PrimeComponents.lean` | Remark `rem:tensor` (`powerMapDigraph_prod_iso`), Fernandes–Reis (2024) Thm 1.3 (`rel₅_imp_rel₆`), Proposition `prop:prime` (`nilpotent_addLoops_cyclicSubgroupDigraph_iso`, `rel₃_of_nilpotent_pCyclicSubgroups_iso`), Claim (L606, `claim_pow_pred_injective_on_component`), and Lemma (L595–615, `rel₅_imp_pPowerMapDigraph_iso`). |
| `Papers/arxiv_2609_20516/Examples.lean` | Separating witnesses for Lemma `lem:examp`: $\mathbb{Z}_p^3$ vs. `TauCeti.HeisenbergGroup (ZMod p)` (`rel₃_zmodCube_heisenberg`, `not_rel₁_zmodCube_heisenberg`) and $\mathbb{Z}_4^2$ vs. $Q_8 \times \mathbb{Z}_2$ (`rel₆_groupA16_groupB16`, `not_rel₅_groupA16_groupB16`). |
| `Papers/arxiv_2609_20516/RemarkExample.lean` | Remark `rem:example` (L476–478): infinite family `FamilyA p` ($\mathbb{Z}_{p^2}^2 \times \mathbb{Z}_p^{p-3}$) and `FamilyB p` (order $p^{p+1}$) with `rel₆_familyA_familyB` and `not_rel₅_familyA_familyB`. |
| `Papers/arxiv_2609_20516/NilpotentTheorem.lean` | Subtrees `pSubtree`, relation `ApproxRel`, Remark `rem:approx` (`approx_of_zpowers_eq_and_pow_eq`, `card_zpowers_eq_and_approx`), `IsBadPair`, `badPairEnergy`, Lemma (L643, `exists_pPowerMapDigraph_iso_no_bad_pairs`), Corollary (L682, `pPowerMapDigraph_iso_imp_pCyclicDigraph_iso`), and $G \sim_5 H \implies G \sim_3 H$ for finite nilpotent groups (`rel₅_imp_rel₃_of_isNilpotent`). |
| `Papers/arxiv_2609_20516/DirectProducts.lean` | Direct-product preservation (`rel₁_prod`, `rel₂_prod`, `rel₅_prod`, `orderCount_prod`, `rel₆_prod`), finite digraph weakly-connected-component multiplicity cancellation (`digraph_iso_of_tensorProd_diag`), and coprime weak converse (`rel₁_of_prod_coprime`, `rel₃_of_prod_coprime`, `rel₅_of_prod_coprime`, `rel₆_of_prod_coprime`). |
| `Papers/arxiv_2609_20516/AlphaSets.lean` | Example `ex:alpha` (`isAlphaGroup_of_pow_prime_eq_one`), Lemma `lem:alpha-ex` (`isAlphaGroup_of_pow_eq_iff_div_pow_eq_one`), Remark on $D_{2n}$ (`isAlphaGroup_dihedral_of_odd`, `not_isNilpotent_dihedral_three`), Lemma (L735, `isAlphaGroup_prod`), Proposition `betas` (`isAlphaSetFor_sdiff_maxSubgroups`, `solCount_sdiff_maxSubgroups`), Lemma `lm3` (`card_pCovers_of_ne_bot_eq_div`, `card_pCovers_of_eq_bot_eq_div`), Remark `rmk1` counterexample (`remark_rmk1_literal_false`) and sharp repair (`inducedOrderMultiset_count_prime_pow_of_isAlphaSetFor`), and Lemma `lemabetas` (`alphaSet_orderMultiset_eq_imp_cyclicDigraph_iso`). |
| `Papers/arxiv_2609_20516/MainTheorem.lean` | Lemma `lem:lat` (`rel₃_imp_rel₂`, `rel₂_imp_rel₄`, `rel₄_imp_rel₃`, `rel₂_imp_rel₅`, `lemma_lat`), Lemma `lem:examp` (`lemma_examp`), Theorem `thm:main` (`theorem_main`), Corollary `cor:main` (`card_eq_of_relByIdx`), Theorem `thm:newmain` (`theorem_newmain`), Theorem `thm:main-alpha` (`rel₆_imp_rel₃_of_isNilpotent_isAlphaGroup`, `theorem_main_alpha`), Theorem `thm:direct` (`relByIdx_prod`), Corollary (L361, `relByIdx_prod_right`), and Theorem `thm:direct2` (`relByIdx_of_prod_coprime`). |

## Reusable `PaperLib` Companion

- `PaperLib/GroupTheory/PowerGraph/Directed.lean`: defines the directed power graph `Group.directedPowerGraph` and proves Cameron (2010, Theorem 1) (`Group.nonempty_directedPowerGraphIso_of_powerGraphIso`) under standard Lean axioms.

## Formalization Notes

Two minor localized discrepancies were found in `paper-FQRR-final.tex` (`arXiv:2609.20516v1`); both are repairable without affecting any downstream result, and both are accompanied by formalized counterexamples and sharp repairs under standard Lean axioms:

1. **Missing cyclic subgroup in the $\mathbb{Z}_2 \times \mathbb{Z}_4$ compatible-system example (`paper-FQRR-final.tex:255-257`, `arXiv:2609.20516v1`)**: The unnumbered Example lists the 5-element set $\{(1, 1), (0, 1), (1, 0), (0, 2), (0, 0)\}$ as a compatible system of generators for $\mathbb{Z}_2 \times \mathbb{Z}_4$ (written additively). However, $\mathbb{Z}_2 \times \mathbb{Z}_4$ has six cyclic subgroups rather than five: the order-2 subgroup $\langle (1, 2) \rangle = \{(0, 0), (1, 2)\}$ is omitted. The literal 5-element statement is disproved in `Papers.arxiv_2609_20516.not_compatibleSystem_zmod2_zmod4_five` (`Papers/arxiv_2609_20516/CompatibleGenerators.lean`), and adjoining $(1, 2)$ yields the 6-element compatible system proved in `Papers.arxiv_2609_20516.example_compatibleSystem_zmod2_zmod4`.
2. **Off-by-one identity count for $i = 1$ in Remark `rmk1` (`paper-FQRR-final.tex:770-772`, `arXiv:2609.20516v1`)**: Remark `rmk1` states that the number of elements of order $p^i$ in an $\alpha$-set $S$ equals $n_1(S)$ for $i = 1$ and $n_i(S) - n_{i-1}(S)$ for $i > 1$, where $n_i(S) = \#\{x \in \cup S : x^{p^i} = 1\}$. Because $1 \in \cup S$ satisfies $1^p = 1$ and has order $1 \ne p$, the count of order-$p$ elements is $n_1(S) - 1$ rather than $n_1(S)$ (as indeed used in the proof of Lemma `lemabetas` at `paper-FQRR-final.tex:789`). The literal formula for $i = 1$ is disproved in `Papers.arxiv_2609_20516.remark_rmk1_literal_false` (`Papers/arxiv_2609_20516/AlphaSets.lean`, witnessed by $G = \mathbb{Z}_2$, $p = 2$, $S = \mathcal{C}_G^{(2)}$), and the sharp formula ($n_1(S) - 1$ for $i = 1$, $n_i(S) - n_{i-1}(S)$ for $i > 1$) is proved in `Papers.arxiv_2609_20516.inducedOrderMultiset_count_prime_pow_of_isAlphaSetFor` (together with `Papers.arxiv_2609_20516.inducedOrderMultiset_count_one_of_isAlphaSetFor` for order $1$).
