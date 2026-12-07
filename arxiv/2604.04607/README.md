# Bootstrap percolation of extension hypergraphs (`arXiv:2604.04607v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Weichan Liu, Bjarne Schülke, and Xin Zhang, *"Bootstrap percolation of extension hypergraphs"* (`arXiv:2604.04607v1`), establishing every compiled definition, observation, lemma, proposition, and theorem in `main.tex` **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Bootstrap percolation of extension hypergraphs*
- **Author(s)**: Weichan Liu, Bjarne Schülke, Xin Zhang
- **Copyright**: Copyright © 2026 Weichan Liu, Bjarne Schülke, Xin Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.04607 (`arXiv:2604.04607v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Main Results

All definitions and proofs use canonical upstream representations (`TauCeti.UniformHypergraph` for uniform hypergraphs, Mathlib `SimpleGraph`, `SimpleGraph.starGraph`, and Turán's theorem, and `Digraph` / `Digraph.IsTournament` from `PaperLib.Combinatorics.Digraph.Tournament`) with zero custom axioms or open-conjecture hypotheses; everything checks strictly under standard Lean axioms.

- **Theorem 1.1 (`thm:main result`)** → `Papers.arxiv_2604_04607.main_result`: for every finite simple graph `G` and every integer `k ≥ 3`, there exists `C : ℕ` (depending only on `G` and `k`) such that `maxRunningTime (kExtension G k _) n ≤ C` for all `n : ℕ`.
- **Proposition 1.2 (`prop:not absolute constant lower bound`)** → `Papers.arxiv_2604_04607.star_lower_bound`: for integers `k ≥ 2` and `t ≥ 1`, letting `T = SimpleGraph.starGraph (⟨0, ht⟩ : Fin t)` be `K_{1, t - 1}`, there exists `N : ℕ` such that `t - 1 ≤ maxRunningTime (kExtension T k _) n` for all `n ≥ N`.

## Module Map

| Module | Contents & Source Correspondence |
|:--- |:--- |
| `Papers/arxiv_2604_04607.lean` | Public root module exporting all formalization leaves |
| `Papers/arxiv_2604_04607/Defs.lean` | `ExtVertex`, `extEdge`, `kExtension` (`F^{(k)}(G)`), `Subhypergraph`, `copyCount` (`c(F, H)`), `bootstrapStep`, `bootstrapProcess`, `runningTime` (`τ_F(H)`), `maxRunningTime` (`M_F(n)`), relabelling invariance, greedy disjoint selection helpers |
| `Papers/arxiv_2604_04607/Centers.lean` | `CenterGraph`, `replaceCenter` (`C[x → y]`), `MarkedCopy`, `playsSameRole`, `centerFamily` (`𝒞(H)`), `centerEdges` (`E(𝒞(H))`), `pairMatchDegree`, `IsGoodVertex`, `goodVertices` (`V_m^{good}`), `markedCopyOfCenter`, non-degenerate `K_3^{(3)}` witness |
| `Papers/arxiv_2604_04607/TuranAndDigraph.lean` | `exists_finset_isClique_of_edgeFinset_gt` (Turán clique extraction), `exists_inNeighbor_card_ge_third` (tournament in-degree averaging), `digraph_tournament_chain_contradiction` |
| `Papers/arxiv_2604_04607/StarLowerBound.lean` | Section 4 proof of Proposition 1.2 (`star_lower_bound`) |
| `Papers/arxiv_2604_04607/AlmostFullDegree.lean` | `hyperLink`, Observation 3.1 (`obs_almostFullDegree_one`, `obs_almostFullDegree_two`), Observation 3.2 (`obs_oneThirdRealStep`) |
| `Papers/arxiv_2604_04607/GoodVertices.lean` | Observation 3.4 (`obs_manyCenterEdges_good`), `exists_good_sets`, `pair_mem_edges_of_good_sets` |
| `Papers/arxiv_2604_04607/GoodCliqueCompletion.lean` | Lemma 3.5 (`lem_good_add_six`: completion of `K_t^{(2)-}` to `H_{m + 4}` and stabilization by `m + 6`) |
| `Papers/arxiv_2604_04607/EssentialPairs.lean` | `IsRealStep`, `essentialCopy`, `essentialPair`, Observation 3.3 (`obs_atMostTwiceEssential`), Lemma 3.6 (`lem_essential_bounded`), Lemma 3.7 (`lem_matchingEssential`) |
| `Papers/arxiv_2604_04607/ReplaceAndDigraph.lean` | Observation 3.8 (`obs_manyAlternatives_good`), Lemma 3.9 (`lem_cannotreplace`) |
| `Papers/arxiv_2604_04607/MainTheorem.lean` | Parameter hierarchy `hierL`..`hierN0`, auxiliary digraph `D` and tournament `D_1`, `runningTime_le_gamma_add_eight`, Theorem 1.1 (`main_result`) |
