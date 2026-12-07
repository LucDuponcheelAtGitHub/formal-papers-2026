# Data Reductions for the Strong Maximum Independent Set Problem in Hypergraphs (`arXiv:2602.10781`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical definitions, exact formulations, Lemma 1, all nine exact data reduction rules, and iterative reduction framework from *Data Reductions for the Strong Maximum Independent Set Problem in Hypergraphs* by Ernestine Großmann, Christian Schulz, Darren Strash, and Antonie Wagner (`arXiv:2602.10781`). All theorems are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Source & Attribution

- **Title**: *Data Reductions for the Strong Maximum Independent Set Problem in Hypergraphs*
- **Author(s)**: Ernestine Großmann, Christian Schulz, Darren Strash, Antonie Wagner
- **Copyright**: Copyright © 2026 Ernestine Großmann, Christian Schulz, Darren Strash, and Antonie Wagner
- **Source**: https://arxiv.org/abs/2602.10781 (`arXiv:2602.10781v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Upstream Carriers

This formalization covers 100% of the theoretical definitions, structural equivalences, lemmas, and all nine exact data reduction rules in Sections 1, 2, and 4 of `main.tex` (Section 5 reports empirical C++/Gurobi runtime benchmarks and contains no formal mathematical theorems).

Hypergraphs are represented on the canonical edge-indexed finite multi-hypergraph carrier `MultiHypergraph V E` from `PaperLib.Combinatorics.Hypergraph.MultiHypergraph`, faithfully matching `main.tex:463-465` (each hyperedge is a finite set of vertices while multiple distinct edges may share the same vertex set). Bridges connect directly to:

- `Mathlib.Combinatorics.Hypergraph.Basic` and `PaperLib.Combinatorics.Hypergraph.{Defs,EdgeCover,EdgeCoverNum,Transversal}` (`toHypergraph`, `isHittingSet_iff_toHypergraph`, `isWeakIndepSet_iff_toHypergraph`, `strongIndepNum_le_edgeCoverNum`)
- `Mathlib.Combinatorics.SimpleGraph.Clique` (`cliqueExpansion`, `strongIndepNum_eq_cliqueExpansion_indepNum`)
- `CslibFrontier.Foundations.Combinatorics.Sunflower` (`IsSunflower.toCslib`)

## Modules & Correspondence to Source

Root export module: `Papers/arxiv_2602_10781.lean` (`namespace Papers.arxiv_2602_10781`).

| Source item (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Hypergraph size, adjacency, `N(v)`, `N[v]`, `N(S)`, `N[S]`, `H_{V'}`, `H - v`, `H - X` (`L463-478`) | `hypergraphSize`, `Adj`, `neighborSet`, `closedNeighborSet`, `neighborSetOfSet`, `closedNeighborSetOfSet`, `trace`, `deleteVert`, `deleteVerts`, `deleteEdge` | `Defs.lean` |
| Cliques, clique size, clique expansion (`L479-483, 707`) | `IsClique`, `isClique_inc`, `cliqueSize`, `cliqueExpansion` | `Defs.lean` |
| `k`-IS, weak IS, strong IS, `IS(H)`, maximal/maximum IS, `α(H)` (`L486-495`) | `IsKIndepSet`, `IsWeakIndepSet`, `IsStrongIndepSet`, `strongIndepFinset`, `IsMaximalStrongIndepSet`, `IsMaximumStrongIndepSet`, `strongIndepNum` | `Defs.lean` |
| Perfect hash function modeling (`L442`) | `hashHypergraph`, `perfectHash_of_strongIndepSet_card_eq` | `Formulations.lean` |
| Hitting set / weak MIS duality & strong MIS separation (`L489, 497-505`) | `IsHittingSet`, `IsMinHittingSet`, `IsWeakMIS`, `isMinHittingSet_iff_isWeakMIS_sdiff`, `isWeakIndepSet_iff_isStrongIndepSet_of_isUniform_two`, `weakVsStrong_separation` | `Formulations.lean`, `Witnesses.lean` |
| Primal Strong MIS ILP & Dual Minimum Edge Cover ILP (`L566-588`, `eq:objective`–`eq:dual_constraint2`) | `IsPrimalILPFeasible`, `exists_isPrimalILPFeasible_eq_strongIndepNum`, `IsDualILPFeasible`, `lp_weak_duality`, `ilp_weak_duality`, `strongIndepNum_le_card_of_isEdgeCover`, `strongIndepNum_le_edgeCoverNum` | `Formulations.lean` |
| Clique expansion MIS equivalence (`L589-591`) | `isIndepSet_cliqueExpansion_iff`, `isMaximumIndepSet_cliqueExpansion_iff`, `strongIndepNum_eq_cliqueExpansion_indepNum` | `Formulations.lean` |
| Reduction 1: Size-One Edges (`\label{edgeonereduction}`, `L608-613`) | `sizeOneEdge_adj_iff`, `sizeOneEdge_strongIndepNum_eq`, `reduction_sizeOneEdge` | `BasicReductions.lean` |
| Reduction 2: Edge Domination (`\label{edgedomreduction}`, `L615-623`) | `edgeDomination_adj_iff`, `edgeDomination_strongIndepNum_eq`, `reduction_edgeDomination`, `edgeDomination_self_counterexample` | `BasicReductions.lean`, `Witnesses.lean` |
| Reduction 3: Degree-Zero (`\label{degree-zero}`, `L626-633`) | `degreeZero_mem_every_mis`, `reduction_degreeZero` | `BasicReductions.lean` |
| Reduction 4: Degree-One (`\label{degree-one}`, `L635-651`) | `closedNeighborSet_eq_inc_of_incEdges_eq_singleton`, `degreeOne_exists_mis_mem`, `reduction_degreeOne` | `BasicReductions.lean` |
| Reduction 5: Twins (`\label{twinreduction}`, `L653-680`) | `IsTwinSet`, `minDegreeOn`, `IsTwinSet.strongIndepNum_trace_neighborSetOfSet_le`, `reduction_twins`, `twins_nonvacuity_witness`, `twins_lt_minDegree_sharpness` | `BasicReductions.lean`, `Witnesses.lean` |
| Definition 1 & Reduction 6: Sunflower (`\label{def:sunflower}`, `L686-702`) | `IsSunflower`, `sunflowerPetal`, `IsSunflower.toCslib`, `reduction_sunflower`, `sunflower_nonvacuity_witness` | `StructuralReductions.lean`, `Witnesses.lean` |
| Definition & Reduction 7: Simplicial Vertex (`\label{isolatedcliquereduction}`, `L709-731`) | `IsSimplicial`, `isSimplicial_iff_exists_clique`, `simplicialVertex_exists_mis_mem`, `reduction_simplicialVertex`, `reduction_simplicialVertex_of_isSimplicial`, `simplicial_nonvacuity_witness` | `StructuralReductions.lean`, `Witnesses.lean` |
| Reduction 8: Vertex Domination (`\label{vertexdomination}`, `L737-748`) | `Dominates`, `reduction_vertexDomination`, `vertexDomination_nonvacuity_witness` | `StructuralReductions.lean`, `Witnesses.lean` |
| Definition (Child), Lemma 1, & Reduction 9: Unconfined (`\label{unconfinedreduction}`, `L750-785`) | `IsChild`, `IsParent`, `lem_unconfined`, `IsUnconfinedFrom`, `IsUnconfined`, `unconfined_step_preserves_and_grows`, `reduction_unconfined`, `unconfined_twoStep_nonvacuity_witness` | `StructuralReductions.lean`, `Witnesses.lean` |
| Iterative Reduction Framework (`L787-796`) | `ReductionStep`, `ReductionStep.sound`, `ReductionStep.measure_lt`, `ReductionSeq`, `ReductionSeq.sound`, `ReductionSeq.exists_irreducible`, `basicRules_and_framework_witness` | `StructuralReductions.lean`, `Witnesses.lean` |

## Formalization Notes

- **Reduction 2 distinctness (`main.tex:615-623`, `arXiv:2602.10781`)**: The statement of Reduction 2 (`main.tex:616`) writes $e_1, e_2 \in E$ with $e_1 \subseteq e_2$, whereas the first sentence of its proof (`main.tex:620`) explicitly states $e_1 \neq e_2 \in E$. Without distinctness, choosing $e_1 = e_2$ removes the hyperedge itself and can strictly increase $\alpha(H)$, as verified by `Papers.arxiv_2602_10781.edgeDomination_self_counterexample` on a `3`-vertex single-edge hypergraph (`α` rises from `1` to `3`). Accordingly, `reduction_edgeDomination` includes the explicit hypothesis `hne : e₁ ≠ e₂` from the source proof.
- **Open neighborhood convention (`main.tex:472, 474, 660`)**: Although `main.tex:472` writes $N(v) := \{u \in V \mid \exists e \in E : \{u, v\} \subseteq e\}$ without writing $u \neq v$, the subsequent definitions $N[v] = N(v) \cup \{v\}$ (`main.tex:474`), non-adjacent twins $N(s) = N(t)$ (`main.tex:660`), and simplicial vertex neighborhood $C \cup \{v\}$ (`main.tex:716`) follow the standard convention that $N(v)$ is the open neighborhood ($u \neq v$). Our `Adj` and `neighborSet` adopt this standard open-neighborhood convention.
- **Nonempty sunflower family (`main.tex:686-702`)**: A $k$-sunflower $S_1, \dots, S_k$ is formalized with `S.Nonempty` ($k \ge 1$) so that the core $C = \bigcap_{t=1}^k S_t$ lies in at least one hyperedge and its vertices are pairwise adjacent as used in `main.tex:698`.
- **Lemma 1 generalization (`main.tex:760-762`)**: In `lem_unconfined`, the hypothesis that $S$ is a strong independent set follows automatically from $S$ being contained in every maximum strong independent set (since every finite hypergraph has at least one MIS), so `lem_unconfined` omits that redundant assumption.
