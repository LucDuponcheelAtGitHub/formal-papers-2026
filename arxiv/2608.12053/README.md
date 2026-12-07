# Greedy approaches for Gold Grabbing on subclasses of split graphs (`arXiv:2608.12053`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Greedy approaches for Gold Grabbing on subclasses of split graphs* by
Heitor Melo de Lucas Brandão, Hebert Coelho da Silva, and Julliano Rosa Nascimento
(`arXiv:2608.12053`), proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Source & Attribution

- **Title**: *Greedy approaches for Gold Grabbing on subclasses of split graphs*
- **Author(s)**: Heitor Melo de Lucas Brandão, Hebert Coelho da Silva, Julliano Rosa Nascimento
- **Copyright**: Copyright © 2026 Heitor Melo de Lucas Brandão, Hebert Coelho da Silva, Julliano Rosa Nascimento (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.12053 (`arXiv:2608.12053v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This package formalizes all definitions, preparatory lemmas, main theorems, the even-order
corollary, the counterexample on general split graphs, and the concrete running examples from
`main.tex` (`arXiv:2608.12053`):

- The Gold Grabbing game on finite simple graphs (`Mathlib.Combinatorics.SimpleGraph`), using
  TauCeti's cut-vertex predicate (`SimpleGraph.IsCutVertex`), Mathlib's star graphs
  (`SimpleGraph.starGraph`), and PaperLib's graph join, vertex deletion, and split-graph
  predicate (`SimpleGraph.CoreOps.graphJoin`, `SimpleGraph.CoreOps.deleteVert`,
  `SimpleGraph.IsSplit`).
- Optimality of the greedy strategy on complete graphs $K_n$, star graphs $K_{1,n}$
  ($= CS_{(1,n)}$), and complete split graphs $CS_{(2,n)}$ for every $n \ge 0$ (in particular
  every $n \ge 1$) and arbitrary integer vertex weights $w : V \to \mathbb{Z}$ (generalizing
  positive weights $w : V \to \mathbb{Z}^+$), holding universally over all greedy tie-breakings.
- Failure of the greedy strategy on general connected split graphs via the 4-vertex paw-graph
  counterexample with strictly positive integer weights (`val(G) = 97` vs. unique greedy payoff
  `-1`).
- The even-order corollary: whenever $|V(CS_{(2,n)})| = n + 2$ is even,
  $\operatorname{val}(CS_{(2,n)}) \ge 0$ and every greedy play yields nonnegative payoff for Alice.

## Module Structure

- `Papers/arxiv_2608_12053.lean` — Top-level umbrella importing all modules of the package.
- `Papers/arxiv_2608_12053/Defs.lean` — Core Gold Grabbing definitions (`IsFeasibleMove`, `ggVal`,
  `gameVal`, `playValue`, `IsFeasiblePlay`, `IsOptimalPlay`, `IsGreedyPlay`, `IsGreedyOptimal`),
  cut-vertex equivalence (`isFeasibleMove_univ_iff_not_isCutVertex`), Equation (1)
  (`gameVal_eq_sup'_not_isCutVertex`), existence of feasible/greedy/optimal plays, graph
  isomorphism invariance, and canonical `completeSplitGraph`, `completeSplitTwo`, and `starGraphN`.
- `Papers/arxiv_2608_12053/CompleteAndStar.lean` — Partial alternating sums (`altSum`, Lemma
  `lema:alt_sum`), complete-graph value and greedy optimality (`isGreedyOptimal_completeGraph`),
  star value formula (Lemma `lema:val_estrela`), greedy optimality on stars $K_{1,n}$ and
  $CS_{(1,n)}$ (Theorem `teo:gulosa_estrela`), sum of stars (Lemma `lema:soma_estrelas`), main
  inequality (Lemma `lema:desig`), and its dual lower bound.
- `Papers/arxiv_2608_12053/CompleteSplitTwo.lean` — Initial feasibility on $CS_{(2,n)}$ (Lemma
  `lema:cs_viavel`), subgame isomorphisms (Lemma `lema:cs_sub`), optimality of the greedy strategy
  on $CS_{(2,n)}$ via mutual induction with pair-sum sandwich bounds (Theorem `teo:cs_gulosa`),
  and the even-order nonnegativity Corollary.
- `Papers/arxiv_2608_12053/Examples.lean` — General split-graph counterexample (Section 3.1,
  Figure `fig:contra_split`), path $P_4$ example (Figure `fig:exemplo-valG-P4`), running
  $CS_{(2,3)}$ example (Figures `fig:cs23_exemplo` and `fig:val_cs23`), and a non-degenerate
  even-order witness on $CS_{(2,4)}$.

## Source Correspondence

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2608_12053.*`) |
| :--- | :--- |
| Equation (1) (`eq:val`, L92–97) | `gameVal_eq_zero_of_isEmpty`, `gameVal_eq_sup'_not_isCutVertex` |
| Figure `fig:exemplo-valG-P4` (L101) | `pathFour_gameVal` |
| Figures `fig:cs23_exemplo`, `fig:val_cs23` (L275–337) | `cs23Example_star_b_val`, `cs23Example_gameVal`, `cs23Example_greedy_and_optimal_play` |
| Complete graph $K_n$ baseline (L344) | `gameVal_top_eq_altSum`, `isGreedyOptimal_completeGraph` |
| Section 3.1 split counterexample (`fig:contra_split`, L346–391) | `splitCounterexample_isSplit`, `splitCounterexample_gameVal`, `splitCounterexample_forall_greedy_play`, `splitCounterexample_isOptimalPlay`, `not_isGreedyOptimal_splitCounterexample`, `exists_connected_split_not_isGreedyOptimal` |
| Theorem `teo:gulosa_estrela` (L398) | `isGreedyOptimal_starGraph`, `isGreedyOptimal_starGraphN`, `isGreedyOptimal_completeSplitOne` |
| Lemma `lema:cs_viavel` (L427) | `completeSplitTwo_isFeasibleMove`, `completeSplitTwo_not_isCutVertex` |
| Lemma `lema:cs_sub` (L434) | `deleteVertCompleteSplitTwoCenterIso`, `deleteVertCompleteSplitTwoIndepIso` |
| Lemma `lema:alt_sum` (L448) | `altSum_le_head`, `altSum_pred_add_le_head` |
| Lemma `lema:val_estrela` (L465) | `starValFormula_eq_altSum`, `gameVal_starGraph_eq`, `gameVal_starGraph_eq_altSum` |
| Lemma `lema:soma_estrelas` (L476) | `starValFormula_add_eraseIdx_of_lt`, `starValFormula_add_eraseIdx_last`, `gameVal_starGraph_add_deleteVert_of_lt`, `gameVal_starGraph_add_deleteVert_last` |
| Lemma `lema:desig` (L502) | `starValFormula_add_eraseIdx_le`, `gameVal_starGraph_add_deleteVert_le` |
| Theorem `teo:cs_gulosa` (L540) | `isGreedyOptimal_completeSplitTwo` |
| Even-order Corollary (L604) | `gameVal_completeSplitTwo_nonneg_of_even`, `playValue_greedy_completeSplitTwo_nonneg_of_even` |
