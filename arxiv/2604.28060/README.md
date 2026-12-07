# Turán-Type Extremal Results for Distance-$k$ Graphs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Turán-Type Extremal Results for Distance-$k$ Graphs*
- **Author(s)**: Zhen He, Nika Salia, Casey Tompkins, Xiutao Zhu
- **Copyright**: Copyright © 2026 Zhen He, Nika Salia, Casey Tompkins, Xiutao Zhu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.28060 (`arXiv:2604.28060v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

This formalization proves all original results of `arXiv:2604.28060` (`Main.tex`) in Lean 4 strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms:

- **Theorem `\label{G2}`** (exact distance-$2$ triangle-free extremal number $\mathrm{ex}_2(n, K_3) = \lfloor (n - 1)^2 / 4 \rfloor + 1$ for all $n \ge 5$, together with the complete characterization of all extremal graphs as complements of Kang–Pikhurko graphs constructed from $T(n - 1, 2)$).
- **Distance-$3$ extremal lower-bound family and disproof of uniqueness in Conjecture `\label{conjTU}`** (the general star-attachment family with arbitrary intra-fiber edges, the spider with $(n - 1)/2$ legs of length $2$ for odd $n$, and explicit extremal graphs for all $n \ge 5$ — in particular all $n \ge 9$ — whose distance-$3$ graphs have a single isolated vertex and are therefore not isomorphic to the distance-$3$ graph of the balanced double broom).
- **Theorem `\label{G3}`** (exact distance-$3$ triangle-free extremal number $\mathrm{ex}_3(n, K_3) = \lfloor (n - 2)^2 / 4 \rfloor$ for all $n \ge 18$, covering both even and odd orders through Claims `\label{Claim:2.1}`, and `\label{odd2}` and all Cases 1–4).
- **Theorem `\label{thm:Triangle_free_non_bip}`** (the cited Erdős–Gallai / Andrásfai / Kang–Pikhurko characterization of extremal non-bipartite triangle-free graphs), proved in `PaperLib.Combinatorics.ExtremalGraphTheory.KangPikhurko`.

Background statements cited in the introduction solely for context (the general $t$-broom conjecture and the asymptotic large-$k$ theorem `\label{TU}` of Tyomkyn–Uzzell) are not proved in the paper and are not needed for its proofs; the double-broom conjecture `\label{conjTU}` is defined in `PaperLib.Combinatorics.ExtremalGraphTheory.DistanceExtremal` as `SimpleGraph.TyomkynUzzellDoubleBroomConjecture` and refuted in `DistanceThree/LowerBound.lean`.

## Module Map

| Source section / result | Lean module | Key declarations (`namespace Papers.arxiv_2604_28060`) |
|:--- |:--- |:--- |
| Background: `ex_k(n, H)`, double brooms, Conjecture `\label{conjTU}` | `PaperLib/Combinatorics/ExtremalGraphTheory/DistanceExtremal.lean` | `SimpleGraph.distExtremalNumber`, `SimpleGraph.IsDistExtremal`, `SimpleGraph.doubleBroom`, `SimpleGraph.balancedDoubleBroom`, `SimpleGraph.TyomkynUzzellDoubleBroomConjecture` |
| Theorem `\label{thm:Triangle_free_non_bip}` (Erdős–Gallai, Andrásfai, Kang–Pikhurko) | `PaperLib/Combinatorics/ExtremalGraphTheory/KangPikhurko.lean` | `SimpleGraph.IsKangPikhurkoGraph`, `SimpleGraph.isKangPikhurkoGraph_iff_from_turan`, `SimpleGraph.card_edgeFinset_le_of_not_isBipartite_cliqueFree_three`, `SimpleGraph.card_edgeFinset_eq_iff_isKangPikhurkoGraph` |
| Section 2.1 & Theorem `\label{G2}` (distance-$2$ triangle-free graphs) | `Papers/arxiv_2604_28060/DistanceTwo.lean` | `card_edgeFinset_distGraph_two_le_of_isBipartite`, `card_edgeFinset_distGraph_two_le`, `distGraph_two_compl_eq_of_isKangPikhurkoGraph`, `eq_compl_of_distGraph_two_eq_of_isKangPikhurkoGraph`, `distExtremalNumber_two_top_fin_three`, `isDistExtremal_two_top_fin_three_iff`, `isDistExtremal_two_top_fin_three_iff_from_turan` |
| Section 2.2: lower-bound family, spider, refutation of Conjecture `\label{conjTU}` | `Papers/arxiv_2604_28060/DistanceThree/LowerBound.lean` | `starAttachmentGraph`, `spiderGraph`, `nonDoubleBroomExtremal`, `exists_extremal_distGraph_three_not_iso_doubleBroom`, `not_tyomkynUzzellDoubleBroomConjecture`, `lower_bound_distExtremalNumber_three` |
| Section 2.2: distance-$3$ setup, elimination of $d_{G_3}(u) = n - \Delta - 2$, Claim `\label{Claim:2.1}`, matching bound | `Papers/arxiv_2604_28060/DistanceThree/Basic.lean` | `exists_max_deg_distGraph_three`, `deg_distGraph_three_le_sub_three_of_mem_N3`, `exists_distThree_partition`, `claim_2_1_Y`, `claim_2_1_X`, `card_X2_X3_eq_one_and_eq_of_pos` |
| Section 2.2: Case 1 (even $n \ge 18$, $\lvert X_3 \rvert \ge 1$) | `Papers/arxiv_2604_28060/DistanceThree/EvenCase1.lean` | `even_case1_contradiction` |
| Section 2.2: Case 2 setup, Case 2.1, Case 2.2 (even $n \ge 18$, $\lvert X_3 \rvert = 0$) | `Papers/arxiv_2604_28060/DistanceThree/EvenCase21.lean` | `even_case2_setup`, `even_case21_contradiction`, `even_case21_symm_contradiction`, `even_case22_contradiction` |
| Section 2.2: Case 2.3 (even $n \ge 18$, $\lvert X_3 \rvert = 0$, $\lvert Y_1 \rvert, \lvert Y_2 \rvert \ge 1$) | `Papers/arxiv_2604_28060/DistanceThree/EvenCase23.lean` | `even_case23_contradiction` |
| Section 2.2: even assembly, vertex duplication, Claim `\label{odd1}`, Claim `\label{odd2}` | `Papers/arxiv_2604_28060/DistanceThree/OddBasic.lean` | `card_edgeFinset_distGraph_three_le_of_even`, `max_deg_eq_half_sub_three_of_odd`, `odd_partition_params`, `claim_odd1`, `claim_odd2` |
| Section 2.2: Case 3 (odd $n \ge 19$, $\lvert X_3 \rvert \ge 1$) | `Papers/arxiv_2604_28060/DistanceThree/OddCase3.lean` | `odd_case3_contradiction` |
| Section 2.2: Case 4 (odd $n \ge 19$, $\lvert X_3 \rvert = 0$) | `Papers/arxiv_2604_28060/DistanceThree/OddCase4.lean` | `odd_case4_contradiction` |
| Theorem `\label{G3}` assembly & extremal witnesses | `Papers/arxiv_2604_28060/DistanceThree/TheoremG3.lean` | `card_edgeFinset_distGraph_three_le_of_odd`, `card_edgeFinset_distGraph_three_le`, `distExtremalNumber_three_top_fin_three`, `isDistExtremal_three_balancedDoubleBroom`, `isDistExtremal_three_nonDoubleBroomExtremal` |
| Umbrella export | `Papers/arxiv_2604_28060.lean` | Re-exports all paper modules above |
