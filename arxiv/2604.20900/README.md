# On Weighted Star--Convex Graphs (`arXiv:2604.20900v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Angshuman R. Goswami, *On Weighted Star--Convex Graphs* (`arXiv:2604.20900v1`), built on canonical `SimpleGraph` and `SimpleGraph.spiderGraph` carriers under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Records mathematical statement discrepancies identified while formalizing Angshuman R. Goswami, *On Weighted Star--Convex Graphs* (`arXiv:2604.20900v1`, source file `Star_Convex_Graph.tex`).

### 1. Equal-Weight First Step in Proposition 2.3 (`\Prp{2}`)

- **Compiled Location**: `Star_Convex_Graph.tex`, Section 2, Proposition 2.3 (`\Prp{2}`, lines 205–217, equation `(101)` and the subsequent unnumbered display), `arXiv:2604.20900v1`.
- **Note**: Proposition 2.3 states that if $T(V, E, w)$ is a star-convex tree and $u \in C(T) \cap V_\ell(T)$, then for all $v \in V_\ell(T)$ the unique path connecting $u$ and $v$ has the same weighted monotonicity. In the proof (lines 208–216), after deducing that every path from $u$ to a distinct leaf $v'$ begins with the unique edge $\{u, v_1\}$ incident to $u$, the inequality $w(u) \le w(v_1)$ is used to conclude that the path to $v'$ must also be non-decreasing. When $w(u) = w(v_1)$, however, a path beginning with $w(u) = w(v_1)$ can be non-increasing rather than non-decreasing, so paths from $u$ to different leaves need not share the same monotonicity.
- **Compiling Counterexample**: Formalized in [`Papers/arxiv_2604_20900/LatticeAndExtrema.lean`](Papers/arxiv_2604_20900/LatticeAndExtrema.lean) (`prop2_3_counterexample`) on the 4-vertex star tree $T = K_{1,3}$ (`starGraph (0 : Fin 4)`, center `0` and leaves `1, 2, 3`) with non-negative weights $w(0) = 1$, $w(1) = 1$, $w(2) = 2$, $w(3) = 0$. All standing assumptions hold ($T$ is a finite simple connected tree with $w : V \to \mathbb{R}_+$ and $1 \in C(T) \cap V_\ell(T)$), yet the unique path $1 - 0 - 2$ has weights $(1, 1, 2)$ (non-decreasing and not non-increasing) while the unique path $1 - 0 - 3$ has weights $(1, 1, 0)$ (non-increasing and not non-decreasing).
- **Amended Formalization**:
  - `prop2_same_monotonicity_of_ne`: Whenever $w(u) \ne w(v_1)$ for the unique neighbor $v_1$ of $u \in C(T) \cap V_\ell(T)$, all paths from $u$ to leaves $v \in V_\ell(T)$ share the exact same strict-first-step monotonicity (all non-decreasing if $w(u) < w(v_1)$, and all non-increasing if $w(v_1) < w(u)$).
  - `prop2_repaired_trichotomy`: Without assuming $w(u) \ne w(v_1)$, either all paths from $u$ to $v \in V_\ell(T)$ are non-decreasing, all such paths are non-increasing, or $w(u) = w(v_1)$ (in which case $v_1 \in C(T)$ as well).
  - Subsequent results (Corollary 2.4 `cor2_4` and Proposition 2.5 `prop2_5`) hold unconditionally for every finite star-convex tree without requiring uniform monotonicity across leaves.

## Source & Attribution

- **Title**: *On Weighted Star--Convex Graphs*
- **Author(s)**: Angshuman R. Goswami
- **Copyright**: Copyright © 2026 Angshuman R. Goswami (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.20900 (`arXiv:2604.20900v1`); arXiv math.GM (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All definitions, propositions, corollaries, theorems, and counterexamples are proved unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).
- Following the explicit standing restriction stated in the paper's Introduction (`Star_Convex_Graph.tex`, line 138: *"we are interested to investigate only those star-convex graphs which contain atleast two leaf nodes"*), the forward tree-extraction theorem (`exists_tree_subgraph_of_isStarConvex` and `isStarConvex_iff_exists_tree_subgraph`) assumes `2 ≤ G.leafSet.ncard` (note that no finite tree has exactly one leaf, whereas the reverse implication `isStarConvex_of_subgraph` holds for arbitrary graphs without cardinality or leaf-count hypotheses).
- In Proposition 2.3 (`\Prp{2}`), the literal claim that all paths from a leaf-core vertex $u \in C(T) \cap V_\ell(T)$ to leaves share the same monotonicity can fail when $w(u) = w(v_1)$ for the unique neighbor $v_1$ of $u$. Both a compiling counterexample (`prop2_3_counterexample`) and the sharp amended statements (`prop2_same_monotonicity_of_ne`, `prop2_repaired_trichotomy`) are formalized and documented in `## Formalization Notes`.

## Module Map

- [`Papers/arxiv_2604_20900.lean`](Papers/arxiv_2604_20900/): Root umbrella exporting all formalization modules under `namespace Papers.arxiv_2604_20900`.
- [`Papers/arxiv_2604_20900/Defs.lean`](Papers/arxiv_2604_20900/Defs.lean): Weighted non-decreasing, non-increasing, and monotone walks (`IsWeightedNondecreasing`, `IsWeightedNonincreasing`, `IsWeightedMonotoneWalk`), core $C(G)$ (`core`), star-convexity (`IsStarConvex`), infinite and finite convex sequences (`IsConvexSeq`, `IsFiniteConvexSeq`) with second-difference characterizations, and regular spider graphs (`regularSpider`).
- [`Papers/arxiv_2604_20900/LatticeAndExtrema.lean`](Papers/arxiv_2604_20900/LatticeAndExtrema.lean): Subgraph monotonicity (Proposition 2.1), union and intersection behavior with the 5-vertex counterexample (Proposition 2.2), leaf-core monotonicity counterexample and repairs (Proposition 2.3), and extremal weight identities on trees (Corollary 2.4 and Proposition 2.5).
- [`Papers/arxiv_2604_20900/TreeExtraction.lean`](Papers/arxiv_2604_20900/TreeExtraction.lean): Characterization of star-convex graphs via leaf-preserving star-convex tree subgraphs (Theorem 2.6) and a 6-vertex non-tree witness ($C_4$ with two pendant leaves).
- [`Papers/arxiv_2604_20900/SpiderEmbedding.lean`](Papers/arxiv_2604_20900/SpiderEmbedding.lean): Isometric path embeddings of convex sequences into regular spider graphs (Theorem 2.7) and a concrete $n = 2, \ell = 2$ witness.

## Source Correspondence (`arXiv:2604.20900v1`)

| Compiled TeX Item (`Star_Convex_Graph.tex`) | Lean Declaration (`Papers.arxiv_2604_20900.*`) | Notes |
|:--- |:--- |:--- |
| Definitions (lines 110–145) | `IsWeightedNondecreasing`, `IsWeightedNonincreasing`, `IsWeightedMonotoneWalk`, `core`, `IsStarConvex`, `IsConvexSeq`, `IsFiniteConvexSeq`, `regularSpider` | Polymorphic over `[LinearOrder α]` weights (specializing to `ℝ` and `ℝ≥0`). |
| Proposition 2.1 (`\Prp{0}`, line 154) | `core_subset_of_le`, `prop2_1` | Proved for $G_1 \le G_2$ with $G_1$ connected per the paper's standing graph setup. |
| Proposition 2.2(i) (`\Prp{1}`, line 160) | `inter_core_subset_core_sup`, `prop2_2_i` | Proved for connected $G_1, G_2$ on the same vertex set with $C(G_1) \cap C(G_2) \ne \emptyset$. |
| Proposition 2.2(ii) (`\Prp{1}`, lines 161–202) | `counterexampleGraph₁`, `counterexampleGraph₂`, `counterexampleWeight`, `prop2_2_ii_counterexample`, `prop2_2_ii` | Formalizes the exact 5-vertex counterexample with $w = (1, 1, 2, 2, 2)$ and shared core vertex $v_3$. |
| Proposition 2.3 (`\Prp{2}`, lines 205–217) | `prop2_3_counterexample`, `prop2_same_monotonicity_of_ne`, `prop2_repaired_trichotomy` | Counterexample for $w(u) = w(v_1)$ plus sharp strict-first-step and full trichotomy repairs (`## Formalization Notes`). |
| Corollary 2.4 (`\Cor{3}`, lines 218–236) | `cor2_4_nondecreasing`, `cor2_4_nonincreasing`, `cor2_4` | Extremal weights on finite star-convex trees when $C(T) \cap V_\ell(T) \ne \emptyset$. |
| Proposition 2.5 (`\Prp{4410}`, lines 238–246) | `prop2_5` | Extremal weights on arbitrary finite star-convex trees attained on $V_\ell(T) \cup C(T)$. |
| Theorem 2.6 (`\Thm{201}`, lines 248–258) | `isStarConvex_of_subgraph`, `exists_tree_subgraph_of_isStarConvex`, `isStarConvex_iff_exists_tree_subgraph` | Leaf-preserving star-convex tree subgraph characterization under $2 \le \lvert V_\ell(G) \rvert$. |
| Theorem 2.7 (`\Thm{1000}`, lines 260–292) | `spiderLegPairEmb`, `spiderWeightOfSeqs`, `mem_core_regularSpider_weightOfSeqs`, `exists_spider_embedding_isStarConvex` | Embeds $n$ convex sequences of length $2\ell + 1$ onto the $2n$ legs of $S_{2n, \ell}$. |
