# Saturation numbers for $3$-uniform Berge-$K_4$ (`arXiv:2601.18455v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yihan Chen, Jialin He, and Tianying Xie, *Saturation numbers for $3$-uniform Berge-$K_4$*, [`arXiv:2601.18455v1`](https://arxiv.org/abs/2601.18455) (source file `saturation_numbers_for_Berge_K4-260126.tex`).

## Source & Attribution

- **Title**: *Saturation numbers for $3$-uniform Berge-$K_4$*
- **Author(s)**: Yihan Chen, Jialin He, Tianying Xie
- **Copyright**: Copyright © 2026 Yihan Chen, Jialin He, Tianying Xie (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.18455 (`arXiv:2601.18455v1`); arXiv math.CO
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

The paper determines the $3$-uniform saturation number $\mathrm{sat}_3(n, \mathrm{Berge}\text{-}K_4)$ for $n \in \{5, 6, 7, 8\}$ and all $n \ge 96$:
- $\mathrm{sat}_3(n, \mathrm{Berge}\text{-}K_4) = n$ for $n \in \{5, 7, 8\}$ and every $n \ge 96$,
- $\mathrm{sat}_3(6, \mathrm{Berge}\text{-}K_4) = 5$,
- resolving Problem 1.1 of English–Kritschgau–Nahvi–Sprangel for $n \in \{5, 7\}$ and all odd $n \ge 96$, and exhibiting multiple pairwise non-isomorphic extremal hypergraphs for $n \in \{5, 7, 8\}$ and every $n \ge 96$,
- proving exact saturation values $\mathrm{sat}_3(7, \mathrm{Berge}\text{-}K_4) = 7$ and $\mathrm{sat}_3(8, \mathrm{Berge}\text{-}K_4) = 8$, full isomorphism-completeness classifications for Orders $5$ and $6$, and soundness, exact hyperedge counts, pairwise non-isomorphism, and `CanAddT` properties for all $48$ Order-$7$ and $17$ Order-$8$ hypergraphs listed in Appendix A Table 1.

All declarations live in `namespace Papers.arxiv_2601_18455` on top of the canonical carriers `TauCeti.UniformHypergraph` and `PaperLib.Combinatorics.Hypergraph.{Uniform,Berge,TightPath}`.

## Module Structure

- `Papers/arxiv_2601_18455.lean`: top-level umbrella re-exporting all modules below.
- `Papers/arxiv_2601_18455/Defs.lean`: `bergeK4Graph`, `bergeK4MinusEdge`, `IsGoodPair`, `IsBadPair`, core characterizations, and saturation threshold `5 ≤ sat_3(n, Berge-K_4)`.
- `Papers/arxiv_2601_18455/Neighborhoods.lean`: `incNeighbors`, `pairNeighbors`, `linkPairs`, and isomorphism equivariance.
- `Papers/arxiv_2601_18455/GadgetDefs.lean`: gadget attachment `addT`, `CanAddT`, `addTCopies`, `addTTwoPairs`, and isomorphism/degree API.
- `Papers/arxiv_2601_18455/Deciders.lean`: decidable `Bool` checkers for Berge-$K_4$-freeness, good/bad pairs, saturation, and `CanAddT`.
- `Papers/arxiv_2601_18455/Invariants.lean`: vertex-profile isomorphism fingerprint (`isoFingerprint`) and transposition-automorphism invariant (`hasTranspositionAut`).
- `Papers/arxiv_2601_18455/Gadget.lean`: Section 2 (`Lemma: Add T`, `Construction: odd n`, `Construction: even n`), upper bound `sat_3(n, Berge-K_4) ≤ n` (`n ≥ 5`), `sat_3(5) = 5`, `sat_3(6) = 5`, and degree-$2$ twin cancellation (`addTCopies_isIso_imp_base_isIso`).
- `Papers/arxiv_2601_18455/Algorithm.lean`: Section 4 (Algorithms 1, 2, and literal vs. repaired Algorithm 3 with Levi-graph bipartite matching equivalence).
- `Papers/arxiv_2601_18455/StructuralLemmas.lean`: Section 3.1 (`Fact 3.1` and `Lemma 3.2`, tight $5$-cycle forcing around degree-$3$ vertices).
- `Papers/arxiv_2601_18455/Structural.lean`: Section 3.1 (`Claim 3.4` no $C_5^{(3)}$ under degree-$1$ vertex and `Lemma 3.3` $\delta(H) \ge 2$ for $n \ge 7$, $e(H) \le n$).
- `Papers/arxiv_2601_18455/ExtremalTablesSmall.lean`: Appendix A Table 1 Orders $5$, $6$, and $8$ (saturation, pairwise non-isomorphism, exact `CanAddT` characterizations `tableOrder8_canAddT_exact`, and complete classifications for Orders $5$ and $6$).
- `Papers/arxiv_2601_18455/ExtremalTablesOrder7.lean`: Appendix A Table 1 Order $7$ ($48$ extremal hypergraphs, pairwise non-isomorphism, exact `CanAddT` characterization, and $9$ twin-free extendable bases).
- `Papers/arxiv_2601_18455/Partition.lean`: Section 3.2 vertex partition `(X, A, B)`, `Lemma 3.5` (`B = ∅`), `Lemma 3.6` (Case (a) and Case (b)), and `Claim 3.7` (`(A_1, A_2, A_3, A_4)` partition and `|X| ≥ n/4`).
- `Papers/arxiv_2601_18455/LargeLowerBoundAux.lean`: auxiliary lemmas for the all-good-pair case in Section 3.2.
- `Papers/arxiv_2601_18455/LargeLowerBound.lean`: Section 3.2 lower bound `n ≤ sat_3(n, Berge-K_4)` for `n ≥ 96` and `sat_3(n, Berge-K_4) = n` (`n ≥ 96`).
- `Papers/arxiv_2601_18455/SmallLowerBound.lean`: small-order lower bounds `sat_3(7, Berge-K_4) = 7`, `sat_3(8, Berge-K_4) = 8`, and complete Order-$6$ uniqueness.
- `Papers/arxiv_2601_18455/Main.lean`: Theorem 1.1 (`theorem_1_1`, `theorem_1_1_saturation_values`), Problem 1.1 (`problem_1_1_odd_resolved`), non-isomorphic extremal families for `n ≥ 96`, and Section 5 conjecture (`sat3BergeK4GeSevenConjecture`).

## Source-to-Lean Correspondence

| Paper Item | Source Location | Lean Declaration(s) |
|---|---|---|
| Problem 1.1 | Section 1, lines 199–201 | `problem_1_1_odd_resolved` |
| Theorem 1.1 (`mainthm`) | Section 1, lines 205–209 | `theorem_1_1`, `theorem_1_1_saturation_values`, `exists_many_nonIso_extremal_of_ge_ninetySix` |
| Lemma 2.1 (`Lemma: Add T`) & Claim 2.2 | Section 2, lines 232–250 | `canAddT_mem_incNeighbors`, `canAddT_addTCopies`, `not_isBergeSaturated_addTTwoPairs` |
| Construction 2.1 (`Construction: odd n`) | Section 2, lines 273–276 & `figure1.pdf` | `oddBaseHypergraph`, `oddExtremalHypergraph`, `oddExtremalHypergraph_isBergeSaturated`, `card_edges_oddExtremalHypergraph` |
| Construction 2.2 (`Construction: even n`) | Section 2, lines 278–281 & `figure2.pdf` | `evenBaseHypergraph`, `evenExtremalHypergraph`, `evenExtremalHypergraph_isBergeSaturated`, `card_edges_evenExtremalHypergraph` |
| Fact 3.1 (`Fact1`) | Section 3.1, lines 290–296 | `fact1_part1_mem_berges_and_core`, `fact1_part1_pairNeighbors_card_le_two`, `fact1_part1_degree_ge_three`, `fact1_part2_one`, `fact1_part2_two`, `fact1_part2_three` |
| Lemma 3.2 (`lem1:tight C5`) | Section 3.1, lines 310–313 | `lem1_tight_C5` |
| Claim 3.4 (`no C_5^3`) & Lemma 3.3 (`lem2:delta(H) geq 2`) | Section 3.1, lines 334–382 | `claim_no_tightCycle5_of_degree_one`, `lem2_delta_ge_two_of_card_edges_le` |
| Lemma 3.5 (`cla:B is empty`) | Section 3.2, lines 393–395 | `lem_vertB_eq_empty` |
| Lemma 3.6 (`Lem:no case a,b`) | Section 3.2, lines 418–421 | `lem_case_a_card_edges_ge`, `lem_case_a_eq_card_of_le`, `lem_case_a_impossible_of_lt`, `lem_not_case_b` |
| Claim 3.7 | Section 3.2, lines 457–460 | `vertA_partition`, `claim3_7_card_edges_ge_vertA`, `claim3_7_card_vertX_ge_twentyFour` |
| Lower bound `n ≥ 96` | Section 3.2, lines 461–517 | `card_edges_ge_of_ninetySix`, `ninetySix_le_bergeSaturationNumber`, `bergeSaturationNumber_eq_self_of_ge_ninetySix` |
| Algorithms 1–3 | Section 4, lines 534–650 | `alg1SearchBergeK4Saturated`, `alg2IsBergeK4Free_eq_true_iff`, `alg3LiteralIsBergeK4Saturated`, `alg3RepairedIsBergeK4Saturated_eq_true_iff` |
| Concluding conjecture | Section 5, line 655 | `sat3BergeK4GeSevenConjecture` |
| Appendix A Table 1 (Orders 5–8) | Appendix A, lines 802–978 | `tableOrder5List`, `tableOrder5List_complete`, `tableOrder6List`, `tableOrder6List_complete`, `tableOrder7List`, `tableOrder7_canAddT_exact`, `tableOrder8List`, `tableOrder8_canAddT_exact` |

## Formalization Notes

1. **Algorithm 3 early-exit threshold (Section 4, `saturation_numbers_for_Berge_K4-260126.tex:609`, `arXiv:2601.18455v1`):**
   In Algorithm 3 (the Berge-$K_4$-saturation check), line 10 checks `|commonNeighbors| < 3` and prematurely classifies `(u, v)` as bad. Because forming a good pair only requires two distinct common neighbors `x, y` of degree at least `3` (together with `u` and `v`), pairs with `|commonNeighbors| = 2` can still be good. In `Algorithm.lean`, we formalize both the literal threshold (`alg3LiteralIsBergeK4Saturated`, proved one-sided sound in `alg3LiteralIsBergeK4Saturated_sound`) and a concrete `5`-vertex counterexample (`alg3Literal_order5No1_counterexample`, using Order $5$ No. $1$), together with the sharp repair `< 2` (`alg3RepairedIsBergeK4Saturated`), which is proved both sound and complete (`alg3RepairedIsBergeK4Saturated_eq_true_iff`) and used in `alg1SearchBergeK4Saturated`.
2. **Lemma 3.6 Case (a) inequality direction (Section 3.2, `saturation_numbers_for_Berge_K4-260126.tex:420`, `arXiv:2601.18455v1`):**
   In Lemma 3.6 (`Lem:no case a,b`), the statement writes $e(\mathcal{H}) \le n$ (matching Section 3.2's standing minimum-edge hypothesis $e(\mathcal{H}) \le n$), while lines 423–438 prove $e(\mathcal{H}) \ge n$ (giving $e(\mathcal{H}) = n$ in `lem_case_a_eq_card_of_le` and ruling out Case (a) when $e(\mathcal{H}) < n$ in `lem_case_a_impossible_of_lt`).
