# On $k$-Connected Vertex-Pancyclic Graphs Without Pancyclic Edges (`arxiv-2605.21165`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `0`-`sorry` Lean 4 (`v4.36.0`, `module` system) formalization of:

> Leyou Xu and Bo Zhou, *On $k$-connected vertex-pancyclic graphs without pancyclic edges*,
> `arXiv:2605.21165v1` (`math.CO`, Publication Date: `2026-05-20`).

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing Leyou Xu and Bo Zhou, *On $k$-connected vertex-pancyclic graphs without pancyclic edges* (`arXiv:2605.21165`, staged from `pancyclic0518.tex`, Publication Date `2026-05-20`; no explicit `vN` version suffix is recorded in `SOURCE_LICENSE.txt`).

### 1. Connectivity Definition ("Minimum" vs. "Maximum") in Section 1

1. **Exact source location**:
   - `pancyclic0518.tex`, Section 1, line 81 (`arXiv:2605.21165`):
     > *"A graph $G$ is $k$-connected if $|V(G)|>k$ and deleting any set of at most $k-1$ vertices leaves the graph connected. The minimum such $k$ is the connectivity of $G$, written as $\kappa(G)$."*
   - Contrasted with Section 1, line 103 (`"(with connectivity $2k+2$)"`), and Section 3.1, Proposition 1 (lines 537–554, `$\kappa(G) = 2k+2$`), whose proof invokes Whitney's inequality $\kappa(G_k) \le \delta(G_k) = 2k+2$ and verifies that deleting at most $2k+1$ vertices leaves $G_k$ connected.

2. **Mathematical explanation**:
   Because any $m$-connected graph is automatically $m'$-connected for all $0 \le m' \le m$ (and for all $1 \le m' \le m$ if restricting to positive integers), the *minimum* integer threshold $m$ for which $G_k$ ($k \ge 1$) is $m$-connected is $0$ (or $1$ among positive integers), rather than $2k+2$. Under standard graph-theoretic terminology—and as required by Whitney's inequality and Proposition 1 ($\kappa(G_k) = 2k+2$)—the vertex connectivity $\kappa(G)$ is the *maximum* (supremum) integer $m$ for which $G$ is $m$-connected.

3. **Compiling Lean counterexamples on $G_1$** (`Papers/arxiv_2605_21165/Connectivity.lean` and `Papers/arxiv_2605_21165/MainTheorem.lean`):
   - `SimpleGraph.sInf_isVertexConnected_portTriangleGraph_one`: proves `sInf {m : ℕ | (portTriangleGraph 1).IsVertexConnected m} = 0`.
   - `SimpleGraph.sInf_pos_isVertexConnected_portTriangleGraph_one`: proves `sInf {m : ℕ | 0 < m ∧ (portTriangleGraph 1).IsVertexConnected m} = 1`.
   - `SimpleGraph.erratum_connectivity_min_vs_max_witness`: verifies that `portTriangleGraph 1` ($G_1$) is a finite simple connected vertex-pancyclic graph of order `24` (`k = 1 > 0`) with nonempty edge set and no pancyclic edge, while both `sInf {m : ℕ | (portTriangleGraph 1).IsVertexConnected m} ≠ 2 * 1 + 2` and `sInf {m : ℕ | 0 < m ∧ (portTriangleGraph 1).IsVertexConnected m} ≠ 2 * 1 + 2`, whereas `(portTriangleGraph 1).vertexConnectivity = (2 * 1 + 2 : ℕ)`.

4. **Amended formulation in Lean** (`Papers/arxiv_2605_21165/Connectivity.lean`):
   - Using the standard supremum definition `SimpleGraph.vertexConnectivity G = ⨆ (k : ℕ) (_ : G.IsVertexConnected k), (k : ℕ∞)`, `SimpleGraph.vertexConnectivity_portTriangleGraph` proves `(portTriangleGraph k).vertexConnectivity = (2 * k + 2 : ℕ)` for every `0 < k`, and `SimpleGraph.vertexConnectivity_portTriangleGraph_one` specializes this to `(portTriangleGraph 1).vertexConnectivity = 4`.

## Source & Attribution

- **Title**: *On $k$-connected vertex-pancyclic graphs without pancyclic edges*
- **Authors / Creators**: Leyou Xu and Bo Zhou
- **Copyright**: Copyright © 2026 Leyou Xu and Bo Zhou (retained under the Creative Commons license; no explicit `\copyright` macro appears in `pancyclic0518.tex`)
- **Source URL & Identifier**: [https://arxiv.org/abs/2605.21165](https://arxiv.org/abs/2605.21165) (`arXiv:2605.21165`, `math.CO`, `2026-05-20`; no explicit `vN` version suffix is recorded in `SOURCE_LICENSE.txt`)
- **Source License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), canonical license URL [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/), full legal code [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The source work and this formalization are provided "as-is", without representations or warranties of any kind (see Section 5 of `CC BY 4.0`, [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2605_21165.lean`, `Papers/arxiv_2605_21165/*.lean`, and `Papers/arxiv_2605_21165/README.md`) is an AI-generated adapted work translating the definitions, constructions, statements, and proofs of `pancyclic0518.tex` into Lean 4.
- **Non-Endorsement Notice**: No endorsement by Leyou Xu, Bo Zhou, or arXiv is implied.

## Scope

- **Canonical carriers**: Built directly on `SimpleGraph`, `Fin 3 → ZMod 2`, `Fin 3`, `Fin k`, `SimpleGraph.Walk`, `SimpleGraph.Walk.IsCycle`, `SimpleGraph.EdgeLabeling`, `SimpleGraph.IsVertexConnected`, `SimpleGraph.vertexConnectivity`, `SimpleGraph.IsPancyclic`, `SimpleGraph.IsHamiltonian`, `Set.IsSumFree`, `SimpleGraph.IsPancyclicVertex`, `SimpleGraph.IsVertexPancyclic`, `SimpleGraph.IsPancyclicEdge`, `SimpleGraph.IsEdgePancyclic`, `SimpleGraph.Walk.IsProperlyColored`, and `SimpleGraph.Walk.IsProperlyColoredCycle`.
- **Coverage**: All formalizable compiled mathematical items across Sections 1–3 of `pancyclic0518.tex` (stopping strictly at `\end{document}` and excluding commented-out text) are formalized faithfully.

## Module Architecture

| Module | Scope |
|:--- |:--- |
| `Papers/arxiv_2605_21165.lean` | Umbrella re-exporting all five submodules. |
| `Papers/arxiv_2605_21165/Construction.lean` | Port partition $P_0, P_1, P_2$ on $(\mathbb{Z}/2\mathbb{Z})^3 \setminus \{0\}$, Lemma 1 (sum-freeness), the graph family $G_k$, vertex count $24k$, exact vertex degrees, and layer subgraphs $L_r \simeq G_1$. |
| `Papers/arxiv_2605_21165/Connectivity.lean` | Finite-deletion characterization of $k$-vertex-connectivity, connectedness and $4$-connectivity of each layer $G_k[L_r]$ (Lemma 3), $k$-connectivity of $G_k$ (Lemma 2), exact vertex connectivity $\kappa(G_k) = 2k + 2$ (Proposition 1), and minimum-vs-maximum connectivity threshold witnesses on $G_1$. |
| `Papers/arxiv_2605_21165/NoPancyclicEdge.lean` | Proof that external edges avoid $3$-cycles, internal edges avoid $4$-cycles, and hence $G_k$ contains no pancyclic edge (Lemma 4). |
| `Papers/arxiv_2605_21165/VertexPancyclicity.lean` | Direct $3, 4, 5, 6$-cycles (Lemma 5), the $3$-edge-colored auxiliary graph $R_k$, properly colored $q$-cycles in $R_k$ for $3 \le q \le 8k$ (Lemma 6), cycle lifting from $R_k$ to $G_k$ (Lemma 7), and vertex-pancyclicity of $G_k$ (Proposition 2). |
| `Papers/arxiv_2605_21165/MainTheorem.lean` | Theorem 1 (`thm:main`), quantitative specification of $G_k$, negative resolution of Question 1 (`ques:zhan`), and bundled $G_1$ connectivity-definition witness. |

## Source-to-Lean Correspondence

| Source item (`pancyclic0518.tex`) | Module | Lean declaration(s) |
|:--- |:--- |:--- |
| Section 1 (lines 77–79): pancyclic graph, pancyclic vertex, vertex-pancyclic, pancyclic edge, edge-pancyclic, and basic implications | `PaperLib` (`Pancyclicity.lean`, `LocalPancyclicity.lean`) | `SimpleGraph.IsPancyclic`, `SimpleGraph.IsPancyclicVertex`, `SimpleGraph.IsVertexPancyclic`, `SimpleGraph.IsPancyclicEdge`, `SimpleGraph.IsEdgePancyclic`, `SimpleGraph.IsEdgePancyclic.isVertexPancyclic`, `SimpleGraph.IsVertexPancyclic.isPancyclic` |
| Section 1 (line 81): $k$-connected graph definition and $\kappa(G)$ (see `## Formalization Notes` for "minimum" vs. "maximum") | `Connectivity.lean` | `SimpleGraph.isVertexConnected_iff_finset_connected`, `SimpleGraph.vertexConnectivity`, `SimpleGraph.sInf_isVertexConnected_portTriangleGraph_one`, `SimpleGraph.sInf_pos_isVertexConnected_portTriangleGraph_one` |
| Section 1, Question 1 (`\label{ques:zhan}`, lines 91–93): existence of $k > 0$ forcing a pancyclic edge in every $k$-connected vertex-pancyclic graph | `MainTheorem.lean` | `SimpleGraph.not_exists_isVertexConnected_isVertexPancyclic_imp_exists_isPancyclicEdge` |
| Section 1, Theorem 1 (`\label{thm:main}`, lines 99–101) & Section 3 proof (lines 767–771): existence for every $k \ge 1$ of a $k$-connected vertex-pancyclic graph with no pancyclic edge | `MainTheorem.lean` | `SimpleGraph.exists_isVertexConnected_isVertexPancyclic_no_isPancyclicEdge` |
| Section 1 (line 103): quantitative summary for $G_k$ ($\lvert V(G_k) \rvert = 24k$, $k$-connected, $\kappa(G_k) = 2k + 2$, vertex-pancyclic, no pancyclic edge) | `MainTheorem.lean` | `SimpleGraph.portTriangleGraph_main_spec` |
| Section 2 (line 121): sum-free subset of an abelian group | `PaperLib` (`SumFree.lean`) | `Set.IsSumFree`, `Set.isSumFree_iff` |
| Section 2 (lines 127–134): $Q = \mathbb{F}_2^3$ and partition $P_0, P_1, P_2$ of $Q \setminus \{000\}$ | `Construction.lean` | `SimpleGraph.portFinset`, `SimpleGraph.disjoint_portFinset`, `SimpleGraph.existsUnique_mem_portFinset`, `SimpleGraph.portColor`, `SimpleGraph.portColor_eq_iff` |
| Section 2, Lemma 1 (`\label{lem:sumfree}`, lines 136–147): each of $P_0, P_1, P_2$ is sum-free | `Construction.lean` | `SimpleGraph.isSumFree_portFinset` |
| Section 2 (lines 149–167): graphs $G_k$, order $24k$, internal and external edges, vertex degrees | `Construction.lean` | `SimpleGraph.portTriangleGraph`, `SimpleGraph.card_portTriangleVertex`, `SimpleGraph.portTriangleGraph_adj_internal`, `SimpleGraph.portTriangleGraph_adj_external`, `SimpleGraph.degree_portTriangleGraph`, `SimpleGraph.degree_portTriangleGraph_zero`, `SimpleGraph.degree_portTriangleGraph_one`, `SimpleGraph.degree_portTriangleGraph_two` |
| Section 3 (lines 494–499): layers $L_r$ and $G_k[L_r] \simeq G_1$ | `Construction.lean` | `SimpleGraph.layerSet`, `SimpleGraph.card_layerSet`, `SimpleGraph.induceLayerIsoOne` |
| Subsection 3.1, Lemma 2 (`\label{lem:connectivity}`, lines 504–519): layer connectedness and $k$-connectivity of $G_k$ | `Connectivity.lean` | `SimpleGraph.connected_portTriangleGraph_one`, `SimpleGraph.connected_induce_layerSet`, `SimpleGraph.isVertexConnected_portTriangleGraph` |
| Subsection 3.1, Lemma 3 (`\label{layer}`, lines 523–535): each layer $G_k[L_r]$ is $4$-connected | `Connectivity.lean` | `SimpleGraph.isVertexConnected_four_portTriangleGraph_one`, `SimpleGraph.isVertexConnected_four_induce_layerSet` |
| Subsection 3.1, Proposition 1 (lines 537–554): $\kappa(G_k) = 2k + 2$ | `Connectivity.lean` | `SimpleGraph.isVertexConnected_two_mul_add_two_portTriangleGraph`, `SimpleGraph.vertexConnectivity_le_two_mul_add_two_portTriangleGraph`, `SimpleGraph.vertexConnectivity_portTriangleGraph` |
| Subsection 3.2, Lemma 4 (`\label{lem:no-pancyclic-edge}`, lines 559–601): $G_k$ contains no pancyclic edge (external edges avoid triangles; internal edges avoid $4$-cycles) | `NoPancyclicEdge.lean` | `SimpleGraph.not_isCycle_three_mem_edges_external`, `SimpleGraph.not_isCycle_four_mem_edges_internal`, `SimpleGraph.not_isPancyclicEdge_portTriangleGraph`, `SimpleGraph.not_exists_isPancyclicEdge_portTriangleGraph` |
| Subsection 3.3, Lemma 5 (`\label{lem:short-cycles}`, lines 607–657): every vertex of $G_k$ lies in cycles of lengths $3, 4, 5, 6$ | `VertexPancyclicity.lean` | `SimpleGraph.exists_isCycle_short_portTriangleGraph` |
| Subsection 3.3 (lines 661–671): auxiliary edge-colored graph $R_k$ and properly colored walks/cycles | `VertexPancyclicity.lean`, `PaperLib` (`ProperWalk.lean`) | `SimpleGraph.auxColorGraph`, `SimpleGraph.auxEdgeColoring`, `SimpleGraph.Walk.IsProperlyColored`, `SimpleGraph.Walk.IsProperlyColoredCycle` |
| Subsection 3.3, Lemma 6 (`\label{lem:proper-cycles}`, lines 674–726): properly colored $q$-cycle in $R_k$ through every vertex for $3 \le q \le 8k$ | `VertexPancyclicity.lean` | `SimpleGraph.exists_isProperlyColoredCycle_auxColorGraph` |
| Subsection 3.3, Lemma 7 (`\label{lem:lift}`, lines 728–750): lifting a properly colored $q$-cycle in $R_k$ to an $m$-cycle in $G_k$ for $2q < m \le 3q$ | `VertexPancyclicity.lean` | `SimpleGraph.exists_isCycle_of_isProperlyColoredCycle_auxColorGraph`, `SimpleGraph.exists_isCycle_of_isProperlyColoredCycle_auxColorGraph_mem_support` |
| Subsection 3.3, Proposition 2 (`\label{prop:vertex-pancyclic}`, lines 752–764): $G_k$ is vertex-pancyclic for every $k \ge 1$ | `VertexPancyclicity.lean` | `SimpleGraph.isVertexPancyclic_portTriangleGraph` |
