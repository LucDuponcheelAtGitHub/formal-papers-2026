# Formalization of `arXiv:2610.21036`: *Linear bounds for rich-neighbor edge-colorings*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Linear bounds for rich-neighbor edge-colorings*
- **Author(s)**: Jiangxu Kong
- **Copyright**: Copyright © 2026 Jiangxu Kong (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.21036 (`arXiv:2610.21036v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all compiled mathematical definitions, lemmas, propositions, theorems, corollaries, examples, explicit constructions, and concluding verifications from Jiangxu Kong, *Linear bounds for rich-neighbor edge-colorings*, [`arXiv:2610.21036`](https://arxiv.org/abs/2610.21036) (2026-10-15), formalized in Lean 4 inside `namespace Papers.arxiv_2610_21036`.

- **Compiled TeX scope**: Derived from `Linear_bounds_for_rich-neighbor_edge-colorings.tex` (lines 1–1198). Lines 896–1127 sit inside a `\iffalse ... \fi` block excluded from compilation and are accordingly outside the scope of the formalized theorems.
- **Open conjecture (`a-factor-two`)**: The conjectured bound $\chi'_{\mathrm{rn}}(G) \le 2\chi'(G)$ for all multigraphs is defined as `Graph.RichNeighborTwoChromaticConjecture` and `SimpleGraph.RichNeighborTwoChromaticConjecture` in `PaperLib.Combinatorics.SimpleGraph.RichNeighborColoring`. In `Papers/arxiv-2610.21036/MainResults.lean`, the conjecture is proved for all finite complete bipartite graphs (`richNeighborChromaticIndex_completeBipartiteGraph_le_two_mul_chromaticNumber`) and all finite complete graphs (`richNeighborChromaticIndex_completeGraph_le_two_mul_chromaticNumber`), together with the exact equalities for $K_{2,2}$, $K_4$, and $K_6$, the asymptotic ratio $\chi'_{\mathrm{rn}}(K_{\Delta,\Delta})/\chi'(K_{\Delta,\Delta}) = 2 - 1/\Delta$ ($\Delta \ge 3$), and the binary-refinement criterion when every monochromatic conflict graph is $2$-colorable.
- **Errata**: None. See [Formalization Notes](#formalization-notes).

## Module Map

### Entrypoint
- [`Papers/arxiv_2610_21036.lean`](Papers/arxiv_2610_21036/): Top-level module re-exporting all submodules in `Papers.arxiv_2610_21036`.

### Reusable `PaperLib` Modules Used & Added
- `PaperLib.Combinatorics.SimpleGraph.RichNeighborColoring`: Canonical `Graph` and `SimpleGraph` definitions of rich edges, rich-neighbor edge-colorings, rich-neighbor chromatic index $\chi'_{\mathrm{rn}}(G)$, rich-edge subgraphs, basic comparison $\chi'(G) \le \chi'_{\mathrm{rn}}(G) \le \chi'_s(G)$, small-graph values ($K_2$, $P_3$, $K_3$, $K_{2,2}$), and `RichNeighborTwoChromaticConjecture`.
- `PaperLib.Combinatorics.SimpleGraph.StarIsolation`: Boyer–Goddard star-isolation theorem for finite connected simple graphs on at least $3$ vertices.
- `PaperLib.Combinatorics.SimpleGraph.BipartiteMultigraphColoring`: König's line-coloring theorem $\chi'(G) = \Delta(G)$ for finite-edge bipartite multigraphs.

### Paper Modules (`Papers/arxiv-2610.21036/`)
- [`Defs.lean`](Papers/arxiv_2610_21036/Defs.lean): Color-class refinement, local lower bound ($2\delta(G)-1 \le \chi'_{\mathrm{rn}}(G)$), total edge-domination characterization, almost-star forests, conflict graph $\Gamma_F$, monochromatic conflict graphs $B_i$, nontrivial component count, and $s(n)$ (`minOptimalRichComponents`).
- [`AlmostStarForest.lean`](Papers/arxiv_2610_21036/AlmostStarForest.lean): Multigraph star-removal bridge and existence of total edge-dominating almost-star forests in connected finite loopless multigraphs with $|V(G)| \ge 3$.
- [`LinearBound.lean`](Papers/arxiv_2610_21036/LinearBound.lean): Example `a-ex-triangle` ($\chi(B_1) = 3$), `2`-degeneracy and `3`-colorability of $B_i$, general linear bound $\chi'_{\mathrm{rn}}(G) \le 3\chi'(G)$ via `3k`-refinements, and Shannon, Vizing, Class-1, and König corollaries.
- [`CompleteBipartite.lean`](Papers/arxiv_2610_21036/CompleteBipartite.lean): Quadratic strong-chromatic bound $\chi'_s(G) \le 2\Delta^2 - 2\Delta + 1$, exact values $\chi'_{\mathrm{rn}}(K_{m,n}) = m + n - 1$ (and $\chi'_{\mathrm{rn}}(K_{2,2}) = 4$), extremal function $R(\Delta) \ge 2\Delta - 1$, and slope lower bound $c \ge 2$.
- [`CompleteGraphStructure.lean`](Papers/arxiv_2610_21036/CompleteGraphStructure.lean): Complete-graph lower bound $\chi'_{\mathrm{rn}}(K_n) \ge 2n - 3$, one-star construction for odd $n \ge 3$, optimal rich-edge star-forest structure for $n \ge 7$, component lower bounds for even $n$, and exact values for $K_4$ ($6$) and $K_6$ ($10$).
- [`CompleteGraphTwoStars.lean`](Papers/arxiv_2610_21036/CompleteGraphTwoStars.lean): Two-star construction for $n \ge 8$ with $4 \mid n$, proving $\chi'_{\mathrm{rn}}(K_n) = 2n - 3$ and $s(n) \le 2$.
- [`MatchingTools.lean`](Papers/arxiv_2610_21036/MatchingTools.lean) & [`ConstructionTools.lean`](Papers/arxiv_2610_21036/ConstructionTools.lean): Cyclic bipartite `1`-factorizations, balanced matching colorings, switched bipartite `1`-factorizations, rainbow matchings missing two vertices, three-star complementary palette criterion, and involution-matching builders.
- [`CompleteGraphOddLeavesCyc.lean`](Papers/arxiv_2610_21036/CompleteGraphOddLeavesCyc.lean), [`CompleteGraphOddLeavesStar.lean`](Papers/arxiv_2610_21036/CompleteGraphOddLeavesStar.lean), [`CompleteGraphOddLeavesMatch.lean`](Papers/arxiv_2610_21036/CompleteGraphOddLeavesMatch.lean), [`CompleteGraphOddLeaves.lean`](Papers/arxiv_2610_21036/CompleteGraphOddLeaves.lean): Construction I (`K_{3k+2}` for even $k \ge 4$, yielding $\chi'_{\mathrm{rn}}(K_{3k+2}) \le 6k+1$).
- [`CompleteGraphEvenLeavesBase.lean`](Papers/arxiv_2610_21036/CompleteGraphEvenLeavesBase.lean), [`CompleteGraphEvenLeavesCyc.lean`](Papers/arxiv_2610_21036/CompleteGraphEvenLeavesCyc.lean), [`CompleteGraphEvenLeavesMatch.lean`](Papers/arxiv_2610_21036/CompleteGraphEvenLeavesMatch.lean), [`CompleteGraphEvenLeaves.lean`](Papers/arxiv_2610_21036/CompleteGraphEvenLeaves.lean): Construction II (`K_{3k}` for $k \ge 6$ with $k \equiv 2 \pmod 4$, yielding $\chi'_{\mathrm{rn}}(K_{3k}) \le 6k-3$).
- [`CompleteGraphEqualBase.lean`](Papers/arxiv_2610_21036/CompleteGraphEqualBase.lean), [`CompleteGraphEqualMatch.lean`](Papers/arxiv_2610_21036/CompleteGraphEqualMatch.lean), [`CompleteGraphEqual.lean`](Papers/arxiv_2610_21036/CompleteGraphEqual.lean): Construction III (`K_{3k+4}` for even $k \ge 2$, yielding $\chi'_{\mathrm{rn}}(K_{3k+4}) \le 6k+5$).
- [`MainResults.lean`](Papers/arxiv_2610_21036/MainResults.lean): Assembly of the main theorems (`basic_comparison_simple`, `extremalRichNeighborIndex_range`, `richNeighborChromaticIndex_completeGraph`, `optimal_richEdgeSubgraph_completeGraph_structure`, `minOptimalRichComponents_completeGraph`) and Section 4 concluding verifications.
- [Formalization Notes](#formalization-notes): Record of source discrepancies (`None.`).

## Formalization Notes

Source: Jiangxu Kong, *Linear bounds for rich-neighbor edge-colorings*, [`arXiv:2610.21036`](https://arxiv.org/abs/2610.21036) (2026-10-15).
