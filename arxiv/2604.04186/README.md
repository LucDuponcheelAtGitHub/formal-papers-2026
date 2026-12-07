# DAG Covers for Structured Graphs: The Steiner Point Effect (`arXiv:2604.04186`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of every compiled definition, lemma, theorem, and remark in *"DAG Covers for Structured Graphs: The Steiner Point Effect"* (`arXiv:2604.04186`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorem axioms.

## Source & Attribution

- **Title**: *DAG Covers for Structured Graphs: The Steiner Point Effect*
- **Author(s)**: Sujoy Bhore, Hsien-Chih Chang, Jonathan Conroy, Arnold Filtser, Eunjin Oh, Nicole Wein, Da Wei Zheng
- **Copyright**: Copyright © 2026 Sujoy Bhore, Hsien-Chih Chang, Jonathan Conroy, Arnold Filtser, Eunjin Oh, Nicole Wein, Da Wei Zheng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.04186 (`arXiv:2604.04186`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalized Results

All declarations live in `namespace Papers.arxiv_2604_04186` and are exported via [arxiv-2604.04186.lean](Papers/arxiv_2604_04186/).

| Source Claim (`main.tex`) | Lean Declaration | Summary |
| :--- | :--- | :--- |
| Definition 1 (`def:DagCover`, L441–449) | `WeightedDigraph.IsSteinerDAGCover`, `WeightedDigraph.IsNonSteinerDAGCover`, `WeightedDigraph.isNonSteinerDAGCover_iff_isSteinerDAGCover_pempty` | Dominating, stretch-`t`, sparsity-`≤ μ` Steiner and non-Steiner `(t, g, μ)`-DAG covers on weighted digraphs. |
| Theorem 1 (`thm:bidirectedLB`, L548–551) | `nonSteiner_lower_bound` | The `n`-vertex bidirected star `bidirectedStar n` (`n ≥ 2`) is positively weighted with treewidth `1`, and every non-Steiner `(t, g, μ)`-DAG cover with `t < 2` satisfies `g ≥ log₂((n - 1)² / (2μ + n - 1) + 1)` and `g ≥ (1 / 4) · log₂(n² / (μ + 1))`. |
| Theorem 2 & Remark (`thm:NonStienerUB`, L611–616, L671–673) | `nonSteiner_treewidth_upper_bound` | Every `n`-vertex weighted digraph of treewidth `tw` admits an exact non-Steiner `(1, g, μ)`-DAG cover with `g ≤ max 1 (4 · ⌊log₂ n⌋)`, `μ ≤ 8 · n · tw · ⌊log₂ n⌋²`, and every DAG having treewidth `≤ 4 · tw · ⌊log₂ n⌋`. |
| Lemma 1 (`lem:vertexGadget`, L688–695) | `exists_vertex_gadget` | For any `n`-vertex digraph `G`, order `σ`, and center `x`, constructs a dominating DAG `D_x` with `n` Steiner vertices, `≤ 3n` edges, induced topological order `σ`, and `d_{D_x}(u, v) ≤ d_G(u, x) + d_G(x, v)` for `σ u < σ v`. |
| Theorem 3 (`thm:treewidth`, L677–681) | `steiner_treewidth_upper_bound` | Every `n`-vertex weighted digraph of treewidth `tw` admits an exact Steiner `(1, 2, μ)`-DAG cover with `μ ≤ 24 · n · tw · ⌊log₂ n⌋` and both DAGs having pathwidth `≤ 8 · tw · ⌊log₂ n⌋`. |
| Lemma 2 (`lem:distancelabel`, L817–827; Thorup [Tho04] Lemmas 3.2, 3.4, 3.5) | `exists_planar_path_cover` | Unconditional proof of Thorup's multi-scale planar path cover: an indexed family of simple dipaths `path : ι → G.SimpleDipath`, per-vertex `assoc v` of size `≤ (32 · ⌊log₂ n⌋ + 33) · (⌊log₂ ⌊Φ⌋⌋ + 1) + 1`, and `ε`-covering sets `coverSet v i ⊆ (path i).verts` of size `≤ 2 · (⌊8 / ε⌋ + 1)` achieving `(1 + ε)`-stretch for every reachable pair. |
| Theorem 4 (`thm:planar`, L808–810) | `steiner_planar_upper_bound` | Every `n`-vertex positively weighted planar digraph `G` with aspect ratio `Φ` and `ε ∈ (0, 1)` admits a `(1 + ε, 2, μ)`-Steiner DAG cover with `μ ≤ 28296 · n · ε⁻¹ · ⌊log₂ n⌋² · ⌊log₂ ⌊Φ⌋⌋`. |
| Joint Non-Vacuity Witness | `intended_domain_joint_nonvacuity` | Concrete witness on `bidirectedStar 4` (`Fin 4`) jointly inhabiting `IsPosWeighted`, `IsPlanar`, `treewidth = 1`, and `2 ≤ aspectRatio`. |

Note that `Nat.log 2 n ≤ Real.logb 2 n` and `Nat.log 2 (Nat.floor Φ) ≤ Real.logb 2 Φ` for all `n ≥ 1` and `Φ ≥ 1`, so the explicit `Nat.log 2` bounds in Theorems 2, 3, and 4 immediately yield the asymptotic `O(·)` bounds stated in the paper.

## Module Overview

- **`Defs.lean`**: Weighted digraphs (`WeightedDigraph`), directed walks (`DWalk`), shortest-path distances (`dist`), simple dipaths (`SimpleDipath`, `prefixWeight`, `pathDist`), aspect ratio (`aspectRatio`), DAGs, topological orders, treewidth/pathwidth/planarity wrappers on canonical `PaperLib` definitions, and Steiner / non-Steiner DAG cover definitions.
- **`NonSteinerLB.lean`**: Bidirected star `bidirectedStar n`, Turán-clique codeword counting, and Theorem 1 (`nonSteiner_lower_bound`).
- **`VertexGadget.lean`**: Subset-restricted vertex Steiner gadget `vertexGadgetOn`, disjoint Steiner union `gadgetUnion`, and Lemma 1 (`exists_vertex_gadget`).
- **`CentroidDecomp.lean`**: Balanced-separator centroid decomposition tree (`CentroidTree`) on bounded-treewidth graphs with `O(log n)` height and contiguous DFS preorder intervals.
- **`NonSteinerUB.lean`**: Bit-separating codewords, centroid-tree DAG cover construction, treewidth bound, and Theorem 2 + Remark (`nonSteiner_treewidth_upper_bound`).
- **`TreewidthSteiner.lean`**: Contiguous-interval path decomposition of stacked vertex gadgets and Theorem 3 (`steiner_treewidth_upper_bound`).
- **`PlanarTriangulation.lean`**: Combinatorial planar map triangulation (`exists_planarMap_triangulation`) and `ℤ/2ℤ` cycle-space parity lemmas.
- **`PlanarSeparator.lean`**: Weighted fundamental-cycle Lipton–Tarjan planar separator theorem (`exists_tree_path_separator`) on `SimpleGraph.IsWagnerPlanar`.
- **`PlanarLayerTree.lean`**: Minor-preserving connected-set contraction (`contractGraph`), edge-weight truncation (`WeightedDigraph.truncate`), and Thorup's 4-stage layered shortest-path tree decomposition (`exists_layer_decomposition`).
- **`PlanarPathCover.lean`**: Recursive `2/3`-balanced planar tree separator decomposition, single-scale path cover, `O(ε⁻¹)` bucketing covering sets, and Lemma 2 (`exists_planar_path_cover`).
- **`PlanarSteiner.lean`**: Path centroid hierarchy (`centroidsOf`), Theorem 4 (`steiner_planar_upper_bound`), and the concrete joint non-vacuity witness (`intended_domain_joint_nonvacuity`).

## Upstream Library Carriers Reused

- **Treewidth**: `SimpleGraph.treewidth` (`PaperLib.Combinatorics.GraphMinor.Treewidth`)
- **Pathwidth**: `SimpleGraph.pathwidth` (`PaperLib.Combinatorics.StructuralDecomposition.Pathwidth`)
- **Planarity & Combinatorial Maps**: `SimpleGraph.IsWagnerPlanar` (`PaperLib.GroupTheory.GeometricGroupTheory.GraphMinor`), `SimpleGraph.PlanarMap` (`PaperLib.Combinatorics.StructuralDecomposition.PlanarMap`), and `SimpleGraph.IsPlanarMap` (`PaperLib.Combinatorics.GraphMinor.PlanarClosedWalk.PlanarOmit`)
- **Extremal Graph Theory**: `SimpleGraph.turanNumber` (`Mathlib.Combinatorics.SimpleGraph.Extremal.Turan`)
