# Layer-Respecting Linear Graph Layouts (`arXiv:2607.06968`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 formalization of all nine lemmas and theorems in *Layer-Respecting Linear Graph Layouts* by Alvin Chiu, David Eppstein, Michael T. Goodrich, and Songyu Liu (`arXiv:2607.06968`), proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Layer-Respecting Linear Graph Layouts*
- **Author(s)**: Alvin Chiu, David Eppstein, Michael T. Goodrich, Songyu Liu
- **Copyright**: Copyright © 2026 Alvin Chiu, David Eppstein, Michael T. Goodrich, Songyu Liu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.06968 (`arXiv:2607.06968v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalized Results

Every compiled lemma and theorem in `main.tex` is formalized inside `namespace Papers.arxiv_2607_06968`:

| Source result (`main.tex`) | Lean declaration(s) | Summary |
| :--- | :--- | :--- |
| Section 2.1, Lemma 1 (`main.tex:332-335`) | `Papers.arxiv_2607_06968.lemma_maxDegree_and_edgeCount_bfsWidth` | $\Delta(G) \le 3\,\mathrm{bfsw}(G) - 1$ and $\lvert E \rvert \le (3\,\mathrm{bfsw}(G) - 1)\lvert V \rvert / 2$. |
| Section 2.1, Lemma 2 (`\label{lemma:bfs}`, `main.tex:337-340`) | `Papers.arxiv_2607_06968.lemma_bfs_time_complexity` | Adjacency-list BFS (`bfsDistancesM`) computes exact shortest-path distances in time $O(\mathrm{bfsw}(G)\cdot \lvert V \rvert)$. |
| Section 3.1, Lemma 3 (`\label{lemma:cross}`, `main.tex:402-404`) | `Papers.arxiv_2607_06968.lemma_arc_cross_iff`, `openSemicircleArc_disjoint_iff_not_isChordCrossing`, `openQuarterCircleArc_disjoint_iff_not_isChordCrossing` | Two edges on the same side of the horizontal line can be drawn as disjoint proper arcs iff their endpoints do not interleave. |
| Section 3.1, Theorem 1 (`\label{thm:arc}`, `main.tex:406-413`, Appendix `550-597`) | `Papers.arxiv_2607_06968.theorem_arc_diagrams` | Exact minimum-crossing layer-respecting arc diagrams in time $O(w^4 (w!)^2 n)$ (Style 2, `solveStyle2M`) and $O(w^4 (w!)^2 2^{3w^2} n)$ (Style 4, `solveStyle4M`). |
| Section 3.2, Lemma 4 (`\label{lemma:inter}`, `main.tex:465-470`) | `Papers.arxiv_2607_06968.lemma_interlayer_cross_iff` | Two interlayer line segments between consecutive layers are disjoint iff $(\tau(u)-\tau(u'))(\tau(v)-\tau(v')) \ge 0$. |
| Section 3.2, Lemma 5 (`\label{lemma:mixed}`, `main.tex:472-474`) | `Papers.arxiv_2607_06968.lemma_mixed_aboveBot_cross_iff`, `Papers.arxiv_2607_06968.lemma_mixed_belowTop_cross_iff` | Under Constraints 1–3, an interlayer segment and a quarter-circle intralayer arc are disjoint iff the segment's endpoint does not lie strictly between the arc's endpoints. |
| Section 3.2, Theorem 2 (`\label{thm:layered}`, `main.tex:477-483`, Appendix `600-610`) | `Papers.arxiv_2607_06968.theorem_layered_drawings` | Exact minimum-crossing layered drawings in time $O(w^4 (w!)^2 n)$ (Style 1, `solveStyle1M`) and $O(w^4 (w!)^2 2^{3w^2} n)$ (Style 3, `solveStyle3M`). |
| Section 3.3, Theorem 3 (`\label{thm:cylindric}`, `main.tex:491-493`, Appendix `615-622`) | `Papers.arxiv_2607_06968.theorem_cylindric_drawings` | Exact minimum-crossing layer-respecting linear cylindric drawings in time $O(w^4 (w!)^2 4^{3w^2} n)$ (Style 5, `solveStyle5M`). |
| Section 3.4, Theorem 4 (`\label{cor:time}`, `main.tex:506-513`, Appendix `626-643`) | `Papers.arxiv_2607_06968.theorem_bfs_layering` | Exact minimum-crossing BFS layer-respecting drawings over all starting vertices in time $O(b^4 (b!)^2 n^2)$ (Styles 1–2), $O(b^4 (b!)^2 2^{3b^2} n^2)$ (Styles 3–4), and $O(b^4 (b!)^2 4^{3b^2} n^2)$ (Style 5). |

An unconditional non-degenerate joint-hypothesis witness is provided by `Papers.arxiv_2607_06968.joint_nonvacuity_witness` on the connected 5-vertex graph `witnessGraph` ($K_4$ plus a pendant edge, height $3$, width $3$, $\mathrm{bfsw} \ge 3$), simultaneously instantiating all five drawing styles and establishing a strict crossing-number separation between Style 2 ($\ge 1$ crossing) and Style 4 ($0$ crossings).

## Module Structure

- `Papers/arxiv_2607_06968.lean`: public root module exporting all ten submodules.
- `Papers/arxiv_2607_06968/Layering.lean`: `Layering`, `bfsLayering`, `bfsWidth`, and Lemma 1.
- `Papers/arxiv_2607_06968/Geometry.lean`: real-plane open semicircular arcs, quarter-circle arcs, open line segments, proper arc curves, and Lemmas 3, 4, and 5.
- `Papers/arxiv_2607_06968/Drawings.lean`: `unorderedPairCount` with Markov decomposition, `IsLayerRespecting`, `LayerOrdering`, combinatorial crossing predicates, and Styles 2 and 4 (`Style2Drawing`, `Style4Drawing`).
- `Papers/arxiv_2607_06968/LayeredDrawings.lean`: Styles 1 and 3 (`Style1Drawing`, `Style3Drawing`) with Constraints 1–3 and exact geometric-to-combinatorial crossing equivalence.
- `Papers/arxiv_2607_06968/CylindricDrawings.lean`: Style 5 (`Style5Drawing`), Markov locality across all five styles, and local two-layer vertex-order agreement (`localLayerPos`).
- `Papers/arxiv_2607_06968/BFSAlgorithm.lean`: `AdjListSpec`, `bfsDistancesM`, and Lemma 2.
- `Papers/arxiv_2607_06968/DPFramework.lean`: generic layer-by-layer dynamic programming (`dpSolveM`), `permsM`, `assignmentsM`, and `productListM`.
- `Papers/arxiv_2607_06968/LayerExtract.lean`: vertex and edge layer bucketing (`bucketVertsM`, `bucketEdgesM`), rank tables (`writeRanksM`), and pairwise crossing counters (`withinCrossCountM`, `betweenCrossCountM`).
- `Papers/arxiv_2607_06968/StyleSolvers.lean`: `O(1)` boolean crossing checkers and generic DP solvers (`dpSolvePermOnlyM`, `dpSolvePermAndLabelM`) with global optimality and worst-case time bounds.
- `Papers/arxiv_2607_06968/Algorithms.lean`: Style 1–5 solvers, BFS root-enumeration solvers, Theorems 1–4, and `joint_nonvacuity_witness`.

## Modeling & Cost Model

- **Geometric drawings**: Every drawing structure (`Style1Drawing`–`Style5Drawing`) defines explicit real-plane edge curves in $\mathbb{R} \times \mathbb{R}$ (`openSemicircleArc`, `openQuarterCircleArc`, `openSegment2D`), and `.crossings` counts unordered pairs of distinct edges whose open curves intersect (`geometricCrossingCount`). Equivalence to the combinatorial crossing predicates is proved from Lemmas 3, 4, and 5.
- **Time complexity**: All algorithmic running times (BFS, vertex/edge bucketing, permutation/assignment enumeration, rank and edge-label table writes, pairwise crossing tests, DP transitions, output layout construction, and BFS root enumeration) are explicitly metered in `Cslib.Algorithms.Lean.TimeM ℕ`.
- **Upstream dependencies**: Built directly on `Mathlib` (`SimpleGraph`, `SimpleGraph.Connected`, `SimpleGraph.dist`, `Sym2`, real analysis/geometry) and `Cslib.Algorithms.Lean.TimeM`.
