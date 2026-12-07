# A Linear Upper Bound for Berge Saturation Numbers (`arXiv:2610.11409`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Tianying Xie, *A linear upper bound for Berge saturation numbers* (`arXiv:2610.11409`), proving that for every uniformity `k ≥ 2` and every finite simple graph `F` with at least one edge (`F ≠ ⊥`), the `k`-uniform Berge saturation number satisfies

$$\mathrm{sat}_k(n, \mathrm{Berge}\text{-}F) = O(n) \quad \text{as } n \to \infty.$$

## Source & Attribution

- **Title**: *A linear upper bound for Berge saturation numbers*
- **Author(s)**: Tianying Xie
- **Copyright**: Copyright © 2026 Tianying Xie (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.11409 (`arXiv:2610.11409v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled definitions, constructions, lemmas, Theorem 1.2 (`thm:main`), the `12`-vertex `4`-uniform witness (Figure 1, `fig:example`), and the cited preliminary results—Kászonyi–Tuza (1986) for `k = 2`, English–Gerbner–Methuku–Tait (2019) Observation 2.4 (graphs with an acyclic component), and English–Gerbner–Methuku–Tait (2019) Theorem 2.5 (`k + 1 ≤ β(F)`)—are completely formalized and proved in Lean 4 strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms.

Conjecture 1.1 (`conj:family`, the Berge family saturation conjecture for finite nonempty graph families) is formalized as the canonical open-conjecture predicate `TauCeti.UniformHypergraph.BergeFamilySaturationConjecture` in `PaperLib.Combinatorics.Hypergraph.BergeFamily`, and its single-graph case is proved unconditionally in `Papers.arxiv_2610_11409.MainTheorem`.

## Module Map

### Paper Modules (`Papers/arxiv_2610_11409/`)

| Module | Source Correspondence | Main Declarations |
|:--- |:--- |:--- |
| [DistinctSubsets.lean](Papers/arxiv_2610_11409/DistinctSubsets.lean) | Section 2.1 (Lemma 2.1, `lem:distinct`) | `HasSubsetMatching`, `exists_distinct_subsets_preserving_matching` |
| [Construction.lean](Papers/arxiv_2610_11409/Construction.lean) | Section 3.1 (Construction 3.1 `con:initial`, Figure 1 `fig:example`, Lemma 3.2 `lem:construction`) | `InitialConstruction`, `InitialConstruction.hypergraph`, `InitialConstruction.card_edges_hypergraph`, `InitialConstruction.isBergeFree_hypergraph`, `InitialConstruction.no_bergeCopy_sdiff`, `InitialConstruction.bergeSaturationNumber_isBigO_of_initialConstruction`, `InitialConstruction.exists_isBergeSaturated_linear_bound`, `exampleGraph`, `exampleInitialConstruction`, `bergeSaturationNumber_exampleGraph_isBigO` |
| [RemainingCase.lean](Papers/arxiv_2610_11409/RemainingCase.lean) | Section 3.2 (range `eq:remaining`, Cases 1, 2.1, and 2.2) | `exists_initialConstruction_of_remaining`, `bergeSaturationNumber_isBigO_of_remaining` |
| [MainTheorem.lean](Papers/arxiv_2610_11409/MainTheorem.lean) | Sections 1, 2, and 3.2 (Theorem 1.2 `thm:main`, Conjecture 1.1 `conj:family`) | `bergeSaturationNumber_isBigO`, `bergeFamilySaturationNumber_unique_isBigO`, `bergeFamilySaturationNumber_fin_one_isBigO` |
| [arxiv-2610.11409.lean](Papers/arxiv_2610_11409/) | Barrel re-export | Re-exports all four paper submodules |

### Supporting Library Modules (`PaperLib/Combinatorics/Hypergraph/`)

| Module | Mathematical Role | Main Declarations |
|:--- |:--- |:--- |
| [BergeFamily.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Hypergraph/BergeFamily.lean) | Indexed-family Berge saturation and canonical Berge family conjecture | `ContainsBergeFamily`, `IsBergeFamilyFree`, `IsBergeFamilySaturated`, `bergeFamilySaturationNumber`, `BergeFamilySaturationConjecture`, `bergeFamilySaturationNumber_fin_one_eq`, `BergeFamilySaturationConjecture.single_isBigO` |
| [BergeTreeDegeneracy.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Hypergraph/BergeTreeDegeneracy.lean) | Greedy acyclic-graph Berge embeddings outside forbidden sets and relative degeneracy | `exists_bergeCopy_outside_of_not_isSubhypergraphDegenerate`, `card_edges_sdiff_le_of_not_exists_bergeCopy_outside`, `bergeSaturationNumber_isBigO_of_extension_degeneracy` |
| [BergeSaturation.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Hypergraph/BergeSaturation.lean) | Kászonyi–Tuza `k = 2` bridge and EGMT Observation 2.4 / Theorem 2.5 | `SimpleGraph.isAcyclic_of_forall_adj_eq_left`, `TauCeti.UniformHypergraph.bergeSaturationNumber_two_eq_simpleGraph_saturationNumber`, `SimpleGraph.saturationNumber_isBigO`, `TauCeti.UniformHypergraph.bergeSaturationNumber_two_isBigO`, `TauCeti.UniformHypergraph.bergeSaturationNumber_isBigO_of_exists_tree_component`, `TauCeti.UniformHypergraph.bergeSaturationNumber_isBigO_of_exists_acyclic_support_component`, `TauCeti.UniformHypergraph.bergeSaturationNumber_isBigO_of_vertexCoverNum_ge` |
