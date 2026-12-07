# Contractible Independence Complexes of Trees (`arXiv:2604.10269`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of My Hanh Pham and Thanh Vu, *Contractible independence complexes of trees* (`arXiv:2604.10269`, submitted 2026-04-14).

## Scope

All definitions, lemmas, main theorems, the worked 13-vertex example, and the order-independence remark from `IndependencePolynomialTrees.tex` are formalized and proved in full under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

The cited topological background result of Kozlov and Ehrenborg–Hetyei—that every finite forest $G$ satisfies $I(G; -1) \in \{-1, 0, 1\}$ and has a contractible independence complex $|\mathrm{Ind}(G)|$ if and only if $I(G; -1) = 0$—is also proved directly under standard Lean axioms in `PaperLib.Combinatorics.SimpleGraph.ForestIndependenceComplex` using simplicial collapses (`PreAbstractSimplicialComplex.Collapsible`) and Euler characteristic of CW realizations.

## Module Structure

- `Papers.arxiv_2604_10269.Defs` (`Papers/arxiv_2604_10269/Defs.lean`):
  Independence complex `indepComplex`, branching points (`IsBranchingPoint`), leaves (`IsLeaf`), pure branches (`PureBranch`), truncation moves (`MoveStep`), multi-step reducibility with odd-move counts (`ReducibleIn`, `Reducible`), path-isomorphism lemmas for branch tails and branch unions, and graph-isomorphism equivariance.
- `Papers.arxiv_2604_10269.BranchRemoval` (`Papers/arxiv_2604_10269/BranchRemoval.lean`):
  Lemmas 2.1–2.6 on the independence polynomial $I(G; x)$ and its evaluation $I(G; -1)$ under disjoint unions, vertex deletion-contraction, path graphs, mixed type-1/type-2 branches, and removal of pure branches of types 1, 2, and 0, together with step and chain invariance (`MoveStep.eval_neg_one_eq`, `ReducibleIn.eval_neg_one_eq`).
- `Papers.arxiv_2604_10269.TreeReduction` (`Papers/arxiv_2604_10269/TreeReduction.lean`):
  Tree preservation under pure-branch removal (`PureBranch.isTree_remove_single`, `PureBranch.isTree_remove_finset`), existence of a branching point with two distinct pure branches (`exists_branchingPoint_two_pureBranches`), and Lemma 2.7 (`lemma_reducible_trees`).
- `Papers.arxiv_2604_10269.MainTheorems` (`Papers/arxiv_2604_10269/MainTheorems.lean`):
  Theorem 1.2 (`thm_contractible`), Theorem 1.4 (`thm_pm1`, `thm_pm1_one`, `thm_pm1_neg_one`), Remark 2.9 (`remark_order_independence`, `remark_order_independence_mod_three`), Example 2.8 (`exampleGraph`, `exampleGraph_isTree`, `exampleGraph_reducibleIn_pathGraph_six`, `exampleGraph_eval_neg_one`), and concrete non-path tree witnesses for $I(G; -1) = 0$ (`contractibleTree`) and $I(G; -1) = -1$ (`starTree`).
- `Papers.arxiv_2604_10269` (`Papers/arxiv_2604_10269.lean`):
  Top-level export module re-exporting all four paper submodules.

## Paper-to-Lean Correspondence

| Paper item (`IndependencePolynomialTrees.tex`) | Lean declaration (`Papers.arxiv_2604_10269.*`) |
|:--- |:--- |
| Independence complex, branching point, leaf, pure branch (§1) | `indepComplex`, `IsBranchingPoint`, `IsLeaf`, `PureBranch` |
| Definition 1.1 & Definition 1.3 (reduction moves & parity) | `MoveStep`, `ReducibleIn`, `Reducible` |
| Theorem 1.2 | `thm_contractible`, `eval_neg_one_eq_zero_iff_reducible` |
| Theorem 1.4 | `thm_pm1`, `thm_pm1_one`, `thm_pm1_neg_one` |
| Lemma 2.1 | `lemma_techn_disjoint`, `lemma_techn_vertex` |
| Lemma 2.2 | `lemma_paths` |
| Lemma 2.3 | `lemma_mix_1_2` |
| Lemma 2.4 | `lemma_pure_type_1` |
| Lemma 2.5 | `lemma_pure_type_2` |
| Lemma 2.6 | `lemma_pure_type_3`, `lemma_pure_type_3_single` |
| Lemma 2.7 | `lemma_reducible_trees` |
| Example 2.8 (13-vertex tree reducing to $P_6$) | `exampleGraph`, `exampleGraph_isTree`, `exampleGraph_reducibleIn_pathGraph_six`, `exampleGraph_eval_neg_one` |
| Remark 2.9 (order independence & non-tree validity) | `remark_order_independence`, `remark_order_independence_mod_three` |

## Source & Attribution

- **Title**: *Contractible independence complexes of trees*
- **Author(s)**: My Hanh Pham, Thanh Vu
- **Copyright**: Copyright © 2026 My Hanh Pham, Thanh Vu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.10269 (`arXiv:2604.10269v2`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
