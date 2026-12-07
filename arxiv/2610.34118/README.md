# A planar signed graph with circular chromatic number five

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Lujia Wang and Huan Zhou, *A planar signed graph with circular chromatic number five* (`arXiv:2610.34118`), proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *A planar signed graph with circular chromatic number five*
- **Author(s)**: Lujia Wang, Huan Zhou
- **Copyright**: Copyright © 2026 Lujia Wang, Huan Zhou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.34118 (`arXiv:2610.34118v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalized Results

Every numbered definition, construction, lemma, claim, and theorem in `planar_circular_5.tex` is formalized in `namespace Papers.arxiv_2610_34118` on canonical `SimpleGraph.SignedGraph`, `AddCircle`, `SimpleGraph.IsStraightLinePlanar`, `SimpleGraph.IsTopologicallyPlanar`, and `SimpleGraph.IsMaximalPlanarGraph` carriers, and bridged to `SignedGraph.circChromaticNum` (`PaperLib.Combinatorics.SignedGraph.CircularColoring`, noting the paper's explicit sign reversal relative to the Naserasr–Wang–Zhu 2021 convention via `circChromaticNum S = (toSignedMultigraph (-S)).circChromaticNum`).

- **Theorem 1.1**: `Papers.arxiv_2610_34118.exists_planar_signed_triangulation_circChromaticNum_five` — exhibits the 85-vertex simple planar signed triangulation `G85` (straight-line planar, topologically planar, maximal planar with $249 = 3 \cdot 85 - 6$ edges) with $\chi_c(G_{85}) = 5$ (and equivalently `(toSignedMultigraph (-G85)).circChromaticNum = 5`).
- **Lemma 2.1**: `TMinus_exactly_one_long_boundary` and `TPlus_at_most_one_long_boundary` (plus switched and embedded forms) — boundary long-edge constraints on $T^-$ and $T^+$ for $4 \le r < 5$.
- **Claim 1**: `claim1_adjacent_short_opposite_order`, `claim1_TPlus_not_all_same_order`, and `claim1_TPlus_long_implies_opposite` (with reversed-orientation counterparts) — circular-order propagation across short edges and $T^+$-filled triangles.
- **Lemma 2.2**: `HHat_marked_edge_short` — the marked boundary edge $w_1 w_2$ of the 30-vertex gadget $\widehat{H}$ is short in every circular $r$-coloring with $4 \le r < 5$, forcing all three outer frame edges of $G_{85}$ to be short (`G85_frame_outer_edges_short`).
- **Explicit circular 5-coloring & planar 6-coloring upper bound**: `isCircularColoring_G85_five`, `circChromaticNum_G85_le_five`, and `circChromaticNum_le_six_of_isTopologicallyPlanar` (proved directly from $5$-degeneracy via `IsTopologicallyPlanar.satisfiesEulerPlanarBound.exists_degree_le_five`).
- **Section 3 Supremum Bound**: `planarSignedSup_bounds` — establishes $5 \le \chi_c(\mathcal{SP}) \le 6$.

*Scope note on Section 3 remarks*: Section 3 (*Concluding remarks*) briefly describes a smaller 68-vertex frame as an informal remark without proof ("The lower-bound argument for this smaller graph requires additional cases, so we have used the 85-vertex construction for the proof above"); that unproved remark is not formalized separately.

## Module Structure

- `Papers/arxiv_2610_34118.lean` — root module re-exporting all submodules.
- `Papers/arxiv_2610_34118/Defs.lean` — circular $r$-colorings (CNS2026 convention), switching invariance, `PaperLib` bridge, short/long edges, counterclockwise arc length, `CircularOrder`, `triOrder`, negative-triangle observation, and the all-negative $K_4$ lower bound $r \ge 4$.
- `Papers/arxiv_2610_34118/Graphs.lean` — explicit signed graphs `TMinus` ($4$ vertices), `TPlus` ($9$ vertices), `HBase` ($11$ vertices), `HHat` ($30$ vertices, $84$ edges), and `G85` ($85$ vertices, $249$ edges), along with signed subgraph embeddings.
- `Papers/arxiv_2610_34118/Fillings.lean` — proofs of Lemma 2.1 and Claim 1.
- `Papers/arxiv_2610_34118/Gadget.lean` — proof of Lemma 2.2 (`HHat_marked_edge_short`) and its corollary for the outer triangle of $G_{85}$.
- `Papers/arxiv_2610_34118/Planarity.lean` — barycentric straight-line planar drawing framework, simultaneous triangle-filling gluing theorem, integer cross-product certificates, and proofs of `IsStraightLinePlanar`, `IsTopologicallyPlanar`, and `IsMaximalPlanarGraph` for $G_{85}$.
- `Papers/arxiv_2610_34118/FiveColoring.lean` — explicit circular $5$-coloring of $G_{85}$ (Figure 5) and $5$-degeneracy greedy circular $6$-coloring of every finite simple planar signed graph.
- `Papers/arxiv_2610_34118/Main.lean` — lower bound $\chi_c(G_{85}) \ge 5$, Theorem 1.1, and Section 3 supremum bounds $5 \le \chi_c(\mathcal{SP}) \le 6$.
- `## Formalization Notes` — formalization notes (`None.`).
