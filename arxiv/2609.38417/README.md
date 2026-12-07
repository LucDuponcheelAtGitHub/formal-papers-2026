# The List Total Colouring Conjecture is False (`arXiv:2609.38417v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of Jonathan A. Noel's paper
*"The List Total Colouring Conjecture is False"* (`arXiv:2609.38417v2`), verified entirely under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero custom axioms or
external `megatheorem` assumptions.

## Source & Attribution

- **Title**: *The List Total Colouring Conjecture is False*
- **Author**: Jonathan A. Noel (Department of Mathematics and Statistics, University of Victoria)
- **Source**: [https://arxiv.org/abs/2609.38417](https://arxiv.org/abs/2609.38417), formalized from
  version `arXiv:2609.38417v2` (submitted 9 October 2026, updated 14 October 2026, `math.CO`)
- **Copyright / Public-Domain Dedication**: Dedicated to the public domain by the author under the
  CC0 1.0 Universal (CC0 1.0) Public Domain Dedication
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication
  ([https://creativecommons.org/publicdomain/zero/1.0/](https://creativecommons.org/publicdomain/zero/1.0/);
  legal code:
  [https://creativecommons.org/publicdomain/zero/1.0/legalcode](https://creativecommons.org/publicdomain/zero/1.0/legalcode))
- **Disclaimer of Warranties**: As set out in Section 4(b) of the CC0 1.0 legal code, the source
  work is provided "as-is", without warranties or conditions of any kind.
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2609_38417.lean` and
  `Papers/arxiv_2609_38417/*.lean`) and companion documentation (`README.md`) are an
  AI-generated formalization adapted from the `arXiv:2609.38417v2` LaTeX source. No endorsement by
  or affiliation with the original author is implied.

## Mathematical Scope

Every definition, figure construction, lemma, theorem, and structural observation in
`arXiv:2609.38417v2` is formalized unconditionally under standard Lean axioms:

- **Theorem 1.1 (`th:main`)**: Construction of the $20$-vertex simple cubic graph $G$
  (`SimpleGraph.noelGraph`) obtained from four vertex-disjoint copies $B_1, B_2, B_3, B_4$ of
  $K_{2,3}$ joined by six cross edges $v_{i,j} v_{j,i}$, satisfying $\chi''(G) = 4$ and
  $\chi''_\ell(G) = 5$ (`SimpleGraph.noelGraph_counterexample`,
  `SimpleGraph.exists_cubic_graph_card_twenty_totalChromatic_four_listTotalChromatic_five`,
  `SimpleGraph.exists_type_cubic_graph_card_twenty_totalChromatic_four_listTotalChromatic_five`).
- **Figure 1 (`fig:total-colouring`, Explicit Total $4$-Colouring)**: Verification of Noel's proper
  $4$-colouring of $T(G)$ (`SimpleGraph.noelTotalFourColoring`) and the lower bound
  $\chi''(G) \ge \Delta(G) + 1 = 4$, establishing $\chi''(G) = 4$
  (`SimpleGraph.noelGraph_chromaticNumber_totalGraph`).
- **Unconditional Upper Bound $\chi''_\ell(G) \le 5$**: Rather than assuming the cited bound of
  Juvan–Mohar–Škrekovski (1998) as an external hypothesis, we prove it under standard Lean axioms
  via Alon's Combinatorial Nullstellensatz (`CycleSquare.lean`: algebraic $3$-choosability of
  $(C_{3k})^2$ using cube roots of unity in $\mathbb{Z}/7\mathbb{Z}$ and the isomorphism
  $T(C_m) \simeq (C_{2m})^2$), an induced-cycle total-choosability reduction for connected cubic
  graphs (`ListTotalColoring.lean`: `SimpleGraph.isChoosable_five_totalGraph_of_inducedCycle`), and
  an explicit induced $9$-cycle in $G$ (`SimpleGraph.noelNineCycleEmb`), giving
  `SimpleGraph.noelGraph_isChoosable_five_totalGraph`.
- **Lemma 2.1 (`lem:sameColour`, $K_{2,3}$ Four-Colour Rigidity)**: Proof that in every total $4$-colouring of
  $K_{2,3}$, the two vertices in the bipartition part of size $2$ receive the same colour
  (`SimpleGraph.completeBipartiteGraph_totalGraph_inl_eq_of_card_le_four`,
  `SimpleGraph.k23_totalGraph_private_eq_of_coloring_four`).
- **Figure 2 (`fig:list-assignment`, $4$-Uniform List Assignment & Impossibility)**: Construction of the
  $4$-element list assignment $L$ (`SimpleGraph.noelListAssignment`) from $\{1, 2, 3, 4, 5\}$ and
  formalization of Noel's four-step structural contradiction via pairwise-intersecting $2$-element
  sets $S_i = \{i, s_i\}$ (`SimpleGraph.exists_common_mem_of_pairwise_inter_two`,
  `SimpleGraph.not_isListColorable_noelListAssignment`), establishing $\chi''_\ell(G) = 5$
  (`SimpleGraph.noelGraph_listChromaticNumber_totalGraph`).
- **Conjecture Hierarchy & Gap-Three Obstruction**: Formalization of the List Total Colouring
  Conjecture, List Edge Colouring Conjecture, Gravier–Maffray Claw-Free List Colouring Conjecture,
  and List Square Colouring Conjecture on both `SimpleGraph` and loopless `Graph` multigraph
  carriers; unconditional refutations `¬ SimpleGraph.ListTotalColoringConjecture`,
  `¬ Graph.ListTotalColoringConjecture`, and `¬ SimpleGraph.ListSquareColoringConjecture`; Tuza's
  inequality $\chi''_\ell(H) \le \chi'_\ell(H) + 2$; and Noel's concluding observation that any
  graph with $\chi''_\ell(H) \ge \chi''(H) + 3$ would satisfy $\chi'_\ell(H) > \chi'(H)$ and refute
  the List Edge Colouring Conjecture (`SimpleGraph.not_listEdgeColoringConjecture_of_exists_gap_three`,
  `Graph.not_listEdgeColoringConjecture_of_exists_gap_three`).

## Module Mapping

| Source section / item (`LTCC.tex`) | Lean module | Key declarations |
|:--- |:--- |:--- |
| Section 1 (Theorem 1.1 `th:main` statement, LTCC / LECC / Gravier–Maffray / LSCC definitions & implications) | `PaperLib.Combinatorics.EdgeColoring.ListTotalColoring`, `Papers.arxiv_2609_38417.Counterexample` | `Graph.totalGraph`, `SimpleGraph.subdivisionGraph`, `SimpleGraph.square_subdivisionGraph`, `SimpleGraph.ListTotalColoringConjecture`, `Graph.ListTotalColoringConjecture`, `SimpleGraph.ListEdgeColoringConjecture`, `Graph.ListEdgeColoringConjecture`, `SimpleGraph.ClawFreeListColoringConjecture`, `SimpleGraph.ListSquareColoringConjecture`, `SimpleGraph.not_listTotalColoringConjecture`, `SimpleGraph.not_multigraph_listTotalColoringConjecture` |
| Section 2 (Construction of $G$, $K_{2,3}$ blocks, regularity, Figure 1 `fig:total-colouring` & $\chi''(G) = 4$) | `Papers.arxiv_2609_38417.Construction` | `SimpleGraph.NoelVertex`, `SimpleGraph.noelGraph`, `SimpleGraph.noelBlockEmb`, `SimpleGraph.noelGraph_isRegularOfDegree_three`, `SimpleGraph.noelGraph_connected`, `SimpleGraph.noelTotalFourColoring`, `SimpleGraph.noelGraph_chromaticNumber_totalGraph`, `SimpleGraph.noelNineCycleEmb` |
| Section 2 (Upper bound $\chi''_\ell(G) \le 5$ via $(C_{3k})^2$ & induced $9$-cycle) | `PaperLib.Combinatorics.EdgeColoring.CycleSquare`, `PaperLib.Combinatorics.EdgeColoring.ListTotalColoring`, `Papers.arxiv_2609_38417.Counterexample` | `SimpleGraph.isChoosable_three_square_cycleGraph_three_mul`, `SimpleGraph.totalGraphCycleIsoSquare`, `SimpleGraph.isChoosable_three_totalGraph_cycleGraph_three_mul`, `SimpleGraph.isChoosable_five_totalGraph_of_inducedCycle`, `SimpleGraph.noelGraph_isChoosable_five_totalGraph` |
| Section 2 (Lemma 2.1 `lem:sameColour`, Figure 2 `fig:list-assignment`, proof of $\chi''_\ell(G) = 5$ & Theorem 1.1 `th:main`) | `Papers.arxiv_2609_38417.Counterexample` | `SimpleGraph.k23_totalGraph_private_eq_of_coloring_four`, `SimpleGraph.noelListAssignment`, `SimpleGraph.card_noelListAssignment`, `SimpleGraph.noel_privA_color_eq_privB_color`, `SimpleGraph.noel_crossEdge_color_mem_inter`, `SimpleGraph.exists_common_mem_of_pairwise_inter_two`, `SimpleGraph.not_isListColorable_noelListAssignment`, `SimpleGraph.noelGraph_listChromaticNumber_totalGraph`, `SimpleGraph.noelGraph_counterexample`, `SimpleGraph.exists_cubic_graph_card_twenty_totalChromatic_four_listTotalChromatic_five` |
| Section 2 (Concluding Tuza bound $\chi''_\ell \le \chi'_\ell + 2$ & LECC gap-three obstruction) | `PaperLib.Combinatorics.EdgeColoring.ListTotalColoring`, `Papers.arxiv_2609_38417.Counterexample` | `SimpleGraph.listChromaticNumber_totalGraph_le_lineGraph_add_two`, `Graph.listChromaticNumber_totalGraph_le_lineGraph_add_two`, `SimpleGraph.chromaticNumber_lineGraph_lt_listChromaticNumber_of_gap_three`, `SimpleGraph.not_listEdgeColoringConjecture_of_exists_gap_three`, `Graph.not_listEdgeColoringConjecture_of_exists_gap_three` |

## Verification

Build and lint the paper umbrella and reusable `PaperLib` modules from the repository root:

```bash
lake build --no-ansi -q PaperLib.Combinatorics.EdgeColoring Papers.arxiv_2609_38417
lake exe runLinter --no-build PaperLib.Combinatorics.EdgeColoring Papers.arxiv_2609_38417
lake exe axioms --module Papers.arxiv_2609_38417
```
