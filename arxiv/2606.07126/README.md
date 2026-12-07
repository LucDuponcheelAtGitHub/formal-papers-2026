# Extremal Number of Berge-$C_4$ in 3-Uniform Hypergraphs (`arXiv:2606.07126v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Theorem 1 and all Section 2 definitions, lemmas, and inequalities from Nika Salia and Casey Tompkins, *"A note on the extremal number of Berge-$C_4$"* (`arXiv:2606.07126v1`).

## Formalization Notes

Source: Nika Salia, Casey Tompkins, *"A note on the extremal number of Berge-$C_4$"*, `arXiv:2606.07126v1` (`main.tex`).

None. All compiled mathematical claims, definitions, intermediate lemmas, and proofs in `arXiv:2606.07126v1` formalize faithfully under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) as stated.

## Source & Attribution

- **Title**: *A note on the extremal number of Berge-$C_4$*
- **Author(s)**: Nika Salia, Casey Tompkins
- **Copyright**: Copyright © 2026 Nika Salia, Casey Tompkins (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.07126 (`arXiv:2606.07126v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized content**: All compiled mathematical definitions, structural lemmas (the block classification lemma and Lemmas 2–6), numbered equations (Eq. (1) for the per-block bounds, Eq. (2) for the global degree-sum lower bounds, and Eq. (3) for the $P + Q$ upper bound), and Theorem 1 of `main.tex` (`arXiv:2606.07126v1`) — where Eq. (1) is the first numbered display equation and Theorem 1 is the main theorem on separate equation and theorem counters — proved both in explicit quantitative form for all finite vertex counts `n` and in `Asymptotics.IsBigO` `O(n)` form.
- **Background context not separately proved**: Historical literature results mentioned solely for motivation in Section 1 (Kővári–Sós–Turán, Erdős–Rényi–Sós, Győri 2006, Győri–Lemons 2012, Füredi–Özkahya 2017, Ergemlidze et al. 2020, and the Bollobás–Győri 2008 lower bound construction) are background remarks and are not used in the self-contained proof of Theorem 1.

## Module Map

All declarations live strictly in `namespace Papers.arxiv_2606_07126`, built on the canonical shared carriers `TauCeti.UniformHypergraph`, `TauCeti.UniformHypergraph.primalGraph`, `TauCeti.UniformHypergraph.induce`, `TauCeti.UniformHypergraph.ContainsBerge`, `TauCeti.UniformHypergraph.IsBergeFree`, `TauCeti.UniformHypergraph.bergeExtremalNumber`, and `SimpleGraph.cycleGraph`.

1. [`Papers/arxiv_2606_07126/Defs.lean`](Papers/arxiv_2606_07126/Defs.lean): cyclic characterization of Berge-$C_4$, extremal-number attainment on `Fin n`, tight hyperedge adjacency (`tightEdgeGraph`), hypergraph blocks (`Block`), $K_4^{(3)-}$ (`k4Minus`, `Block.IsIsoK4Minus`), star-like blocks (`Block.IsStarLike`), unique shadow-edge partition across blocks, vertex shadow and block degrees ($d_s(v), d_b(v)$), block neighborhoods ($N_B(v), a_B(v) \ge 2$), and upper bounds $\sum_v d_s(v) \le 6m$ and $\sum_v d_b(v) \le 3m$.
2. [`Papers/arxiv_2606_07126/PathsAndCycles.lean`](Papers/arxiv_2606_07126/PathsAndCycles.lean): unoriented $3$-vertex paths (`ThreePath`, $P$), cross-block paths (`ThreePath.IsCrossBlock`, $Q$), cross-block endpoint pairs ($\mathcal{D}$, $D$), unoriented $4$-cycles (`FourCycle`), rare $4$-cycles (`FourCycle.IsRare`), and good vs. non-good paths (`ThreePath.IsGood`).
3. [`Papers/arxiv_2606_07126/BlockClassification.lean`](Papers/arxiv_2606_07126/BlockClassification.lean): proof that every block of a Berge-$C_4$-free `3`-uniform hypergraph is isomorphic to $K_4^{(3)-}$ or star-like (`Block.isIsoK4Minus_or_isStarLike`), per-block inequalities in Eq. (1) (`Block.card_edges_le_card_verts`, `Block.two_mul_card_edges_le_card_shadowGraph_edgeFinset`), and global degree sum lower bounds in Eq. (2) (`four_mul_card_edges_le_sum_shadowDegree`, `card_edges_le_sum_blockDegree`).
4. [`Papers/arxiv_2606_07126/PathCounting.lean`](Papers/arxiv_2606_07126/PathCounting.lean): Lemmas 2–6 (`card_filter_threePath_nonEdge_le_two`, `card_goodPaths_endpoints_eq_le_two`, `exists_edge_subset_fourCycle`, `card_rareFourCycles_le_six_mul`, `card_nonGoodPaths_le_twenty_one_mul`, `card_goodPaths_endpoints_eq_le_one_of_mem_crossBlockEndpointPairs`, `crossBlockPathCount_le_crossBlockEndpointCard_add_twelve_mul`) and Eq. (3) (`pathCount_add_crossBlockPathCount_le`).
5. [`Papers/arxiv_2606_07126/MainTheorem.lean`](Papers/arxiv_2606_07126/MainTheorem.lean): vertex-wise lower bound (`vertex_crossBlock_sum_ge`, `vertex_lower_bound`), Cauchy–Schwarz summation (`sum_weighted_sq_le_pathCount_add_crossBlockPathCount`, `sq_coeff_mul_card_edges_le`), explicit bound (`card_edges_le_of_isBergeFree_cycleGraph_four`, `bergeExtremalNumber_three_cycleGraph_four_le`), and Theorem 1 (`bergeExtremalNumber_three_cycleGraph_four_le_isBigO`).
6. [`Papers/arxiv_2606_07126/NonVacuity.lean`](Papers/arxiv_2606_07126/NonVacuity.lean): concrete `5`-edge `2`-block Berge-$C_4$-free witness on `Fin 7` realizing both $K_4^{(3)-}$ and star-like blocks alongside cross-block paths, good paths, and non-rare $4$-cycles; `3`-edge witness on `Fin 6` realizing a rare $4$-cycle and a non-edge non-good path; and $K_4^{(3)}$ on `Fin 4` containing a Berge-$C_4$.
7. [`Papers/arxiv_2606_07126.lean`](Papers/arxiv_2606_07126/): top-level barrel module importing all six modules.

## Verification

Verified on the frozen repository commit using standard Lean 4 toolchain commands:

- `lake build`
- `lake exe runLinter --no-build`
- `lake exe module-system Papers.arxiv_2606_07126`
- `lake exe axioms --module Papers.arxiv_2606_07126`
