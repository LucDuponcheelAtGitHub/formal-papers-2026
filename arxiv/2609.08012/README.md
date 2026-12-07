# Kalai's Conjecture for Tight Trees (`arXiv:2609.08012`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of:

> Dhruv Mubayi and Jacques Verstraëte, *Kalai's Conjecture for Tight Trees*, `arXiv:2609.08012` (2026-09-07), source file `TightTreesArxiv.tex`.

All formal results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero `sorry`s.

## Source & Attribution

- **Title**: *Kalai's Conjecture for Tight Trees*
- **Author(s)**: Dhruv Mubayi, Jacques Verstraete
- **Copyright**: Copyright © 2026 Dhruv Mubayi, Jacques Verstraete (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.08012 (`arXiv:2609.08012v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Mathematical Coverage

This formalization covers all compiled formal definitions, lemmas, theorems, and conjectures in Sections 2, 3, and 4 of `TightTreesArxiv.tex`:

- **Tight $r$-trees and $(r - 1)$-shadow (`PaperLib.Combinatorics.Hypergraph.TightTree`)**: formalization of `shadow` ($\partial H$), tight-tree orderings (`IsTightTreeOrdering`, `IsTightTree`), exact vertex counts (`#(T.edges.biUnion id) = #T.edges + r - 1`), canonical embeddings from tight paths and finite simple-graph trees (`r = 2`, together with the converse `IsTightTree.isTree_toSimpleGraph`), and the tight-tree decomposition lemma (`IsTightTree.decomp`).
- **Tight-path case (Section 3)**: initial $(r - 1)$-sets and marked states (`MarkedStates.lean`), exact counting formulas $W = (r - 1)!\,|\partial H|\,(n - r + 1)!$ and $M = r!\,|E(H)|\,(n - r + 1)!$, cyclic permutation rotation, transfer inequality $|\mathcal{S}_\ell| \le |\mathcal{S}_{\ell+1}| + W$, and the full shadow and binomial bounds for tight-path-free $r$-graphs (`PathCase.lean`).
- **General tight trees (Section 4)**: permutation-prefix inequality (`PrefixInequality.lean`), rooted good states $C(S, e)$ with root-ordering invariance and leaf-attachment inequality $C(S, f) \le C(T, e) + W$ (`RootedStates.lean`), ordered-edge fiber partition and root-gluing inequality $C(T_1, e) + C(T_2, e) \le M + C(T, e)$ (`RootGluing.lean`), and the inductive rooted count bound $M \le C(T, e) + (t - 1)W$ (`KalaiTheorem.lean`).
- **Main theorems and conjectures (Section 2 & Section 4.4)**: the shadow and binomial bounds
  $$|E(H)| \le \frac{t - 1}{r} |\partial H| \le \frac{t - 1}{r}\binom{n}{r - 1},$$
  the unconditional proof of Kalai's conjecture (`kalaiConjecture`), the $r = 2$ specialization proving the Erdős–Sós conjecture for all finite simple-graph trees (`erdos_sos_of_isTree`), and the graph/hypergraph tree-counting conjectures (`d₀(t) = t - 1`) with implications (`hypergraphCountingConjecture_implies_kalaiConjecture`, `hypergraphCountingConjecture_implies_graphTreeCountingConjecture`, `graphTreeCountingConjecture_implies_erdos_sos`).

**Excluded material**:
- Section 5 (*Characterization of equality*, `TightTreesArxiv.tex` lines 678–956) is enclosed in `\iffalse ... \fi` (noted in the source as unverified by the authors) and is omitted from the formalization.
- Background literature citations in Section 2 (Rödl's packing theorem, Keevash's existence theorem for designs, prior bounded-trunk/path bounds, and large-degree asymptotic tree-counting results) are cited context in the introduction rather than formalized theorems of the paper.

## Module Structure

| Module / File | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| `PaperLib/Combinatorics/Hypergraph/TightTree.lean` | §2 (`eq:tight-tree`), §4 (`lem:structure`) | `TauCeti.UniformHypergraph.shadow`, `IsTightTree`, `IsTightTree.card_biUnion_eq`, `IsTightTree.decomp`, `IsTightTree.isTree_toSimpleGraph` |
| `Papers/arxiv_2609_08012/PrefixInequality.lean` | §4.3 (`lem:prefix`, `eq:disjoint-gluing`, `eq:prefix-gluing`) | `KalaiTightTrees.permLists`, `prefixSupport`, `prefixPairs`, `prefixCount`, `prefixCount_add_le` |
| `Papers/arxiv_2609_08012/MarkedStates.lean` | §3.1 (`subsection:defns`, `eq:states`, `eq:counts`) | `KalaiTightTrees.permShadowSet`, `permPrefixVerts`, `goodPermutations`, `markedStates`, `card_goodPermutations`, `card_markedStates` |
| `Papers/arxiv_2609_08012/PathCase.lean` | §3 (`eq:path-state`, `eq:path-base`, `lem:path-transfer`, `thm:main` path case) | `KalaiTightTrees.IsPathState`, `pathStates`, `pathRotation`, `card_pathStates_le_succ_add`, `card_edges_mul_le_of_tightPath_free` |
| `Papers/arxiv_2609_08012/RootedStates.lean` | §4.1–4.2 (`subsec:rooted-states`, `eq:rooted-base`, `lem:leaf`) | `KalaiTightTrees.IsGoodOrderedState`, `goodOrderedStates`, `goodStateCount`, `goodStateCount_singleEdge`, `goodStateCount_le_insertEdge_add` |
| `Papers/arxiv_2609_08012/RootGluing.lean` | §4.3 (`lem:root-gluing`, `eq:fiber`, `eq:assignment-sum`) | `KalaiTightTrees.orderedEdges`, `stateRootTuple`, `rootedExtFamily`, `card_orderedEdges_mul_factorial_eq_card_markedStates`, `goodStateCount_add_le_of_union` |
| `Papers/arxiv_2609_08012/KalaiTheorem.lean` | §2 (`conj:kalai`, `thm:main`, `conj:hypcount`), §4.4 (`thm:rooted-count`) | `KalaiTightTrees.card_markedStates_le_goodStateCount_add`, `card_edges_mul_le_of_isTightTree_activeCore_free`, `card_edges_le_of_isTightTree_free_real`, `erdos_sos_of_isTree`, `kalaiConjecture`, `HypergraphCountingConjecture`, `hypergraphCountingConjecture_implies_kalaiConjecture` |
| `Papers/arxiv_2609_08012.lean` | Umbrella export | Re-exports all paper modules |

## Building and Checking

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2609_08012'
```
