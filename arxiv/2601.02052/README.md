# Formalization of *A series of real networks invariants* (`arXiv:2601.02052v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A series of real networks invariants*
- **Author(s)**: Mikhail Tuzhilin
- **Copyright**: Copyright © 2026 Mikhail Tuzhilin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.02052 (`arXiv:2601.02052v2`); arXiv cs.SI (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) section are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers 100% of the mathematical definitions, discrete chain-complex constructions, worked examples, theorems, and matrix algorithms in Mikhail Tuzhilin, *"A series of real networks invariants"* (`arXiv:2601.02052v2`, Sections 1–2), proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Formalized mathematical content**: All definitions and discrete chain-complex / Laplace–Beltrami foundations (Section 2.1), worked examples ($j = 0$ and $j = 1$, including the oriented coboundary diagrams `fig1.png` and `fig2.png` for any layer-adapted orientation), all three numbered theorems (the cut-ratio identity for $\xi^j_i$, the edge-isoperimetric / Cheeger lower bound when $0 < |\mathcal{N}^j(i)| \le n/2$ as well as for isolated vertices, and the maximal Laplacian eigenvalue upper bound via the ascending Laplacian spectrum $0 = \lambda_1 \le \lambda_2 \le \cdots \le \lambda_n$), the Section 2.2 sequential matrix algorithm (initialization, row-sum identity, $L\chi^j = D\chi^j - A\chi^j$ reuse identity, exact 3-term update, necessary-and-sufficient column-wise and full-matrix `xor` characterizations, bipartite sufficiency, concrete counterexamples on $K_3$ and $K_2$ documented in [Formalization Notes](#formalization-notes), and a positive `xor` witness on $C_4$), and a joint non-vacuity witness on the 4-cycle $C_4$ exhibiting $1 = h(C_4) < 2 = \xi^1_0 < 4 = \lambda_{\max}(L(C_4))$.
- **Empirical plots in Sections 3–4**: Sections 3 and 4 present empirical distribution histograms (`fER.png`, `fWS.png`, `f1.jpg`–`f15.jpg`) on synthetic random-graph models and real-world network datasets and contain no additional mathematical theorems or proofs.

## Module Map

- [`Papers/arxiv_2601_02052.lean`](Papers/arxiv_2601_02052/): root module re-exporting `Basic`, `MainTheorems`, and `MatrixAlgorithm`.
- [`Papers/arxiv_2601_02052/Basic.lean`](Papers/arxiv_2601_02052/Basic.lean): $j$-neighborhoods $\mathcal{N}^j(i)$ built on canonical `SimpleGraph.metricSphere`, characteristic cochains $\chi^j_i$, kernel identity $\sum_j \chi^j_i \in \ker(L)$, outer boundary edge sets $\mathrm{out}(H)$, $j$-neighborhood centralities $\xi^j_i$, coboundary adjunction $(\partial^0 f, g) = (f, (\partial^0)^* g)$, orientation independence $L = (\partial^0)^* \partial^0$, general layer-adapted orientations `IsLayerOrientation`, and the concrete construction `layerOrientation`.
- [`Papers/arxiv_2601_02052/MainTheorems.lean`](Papers/arxiv_2601_02052/MainTheorems.lean): coboundary and Laplacian images for $j = 0, 1$ under any layer-adapted orientation, reduction to degree and $\xi$-centrality, Theorems 1–3 (using canonical `SimpleGraph.edgeIsoperimetric`, `SimpleGraph.maxLapEigenvalue`, and `SimpleGraph.ascLapEigenvalue`), and the joint non-vacuity witness on $C_4$.
- [`Papers/arxiv_2601_02052/MatrixAlgorithm.lean`](Papers/arxiv_2601_02052/MatrixAlgorithm.lean): Section 2.2 sequential matrix computation, symmetry and $L\chi^j = D\chi^j - A\chi^j$ reuse, corrected 3-term update, exact column-wise and full-matrix `xor` characterizations for $A\chi^{j-1}$, bipartite layer independence, $K_3$ and $K_2$ counterexamples, and positive `xor` witness on $C_4$.
- [Formalization Notes](#formalization-notes): errata note for the Section 2.2 matrix `xor` recurrence (`main.tex`, line 166).

## Source-to-Lean Correspondence

All declarations live in `namespace Papers.arxiv_2601_02052`.

| Paper item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| Discrete chain complex, $\partial^0$, $(\partial^0)^*$, $L = (\partial^0)^* \partial^0$ (Sec. 2.1, lines 88–98) | `coboundary_inner_adjoint`, `laplaceBeltrami_eq_lapMatrix_mulVec` |
| $j$-neighborhood $\mathcal{N}^j(i)$ and characteristic cochain $\chi^j_i$ (Sec. 2.1, lines 99–106) | `neighborhood`, `coe_neighborhood_eq_metricSphere`, `neighborhoodChar`, `Connected.biUnion_neighborhood_eq_univ` |
| Kernel identity $\sum_j \chi^j_i \in \ker(L)$ (Sec. 2.1, line 107) | `lapMatrix_mulVec_sum_neighborhoodChar_eq_zero` |
| Definition 1 (Sec. 2.1, lines 109–114) & isolated vertex convention (line 151) | `neighborhoodCentrality`, `IsIsolated.neighborhoodCentrality_eq_zero` |
| Layer orientation & Example 1 ($j = 0$, $\xi^0_i = \deg(i)$, `fig1.png`, lines 117–125) | `IsLayerOrientation`, `layerOrientation`, `isLayerOrientation_layerOrientation`, `coboundary_neighborhoodChar_zero_apply`, `lapMatrix_mulVec_neighborhoodChar_zero_apply`, `dotProduct_lapMatrix_mulVec_neighborhoodChar_zero`, `neighborhoodCentrality_zero` |
| Example 2 ($j = 1$, $\xi^1_i = \xi_i$, `fig2.png`, lines 127–135) | `coboundary_neighborhoodChar_one_apply`, `lapMatrix_mulVec_neighborhoodChar_one_apply`, `neighborhoodCentrality_one` |
| Theorem 1 (Sec. 2.1, lines 140–149): $\xi^j_i = \lvert\mathrm{out}(\mathcal{N}^j(i))\rvert / \lvert\mathcal{N}^j(i)\rvert$ | `outEdgeFinset`, `neighborhoodCentrality_eq_card_outEdgeFinset_div` |
| Theorem 2 (Sec. 2.1, lines 153–154, Cheeger lower bound): $\lvert\mathcal{N}^j(i)\rvert \le n/2 \implies \xi^j_i \ge h(G)$ | `edgeIsoperimetric_le_neighborhoodCentrality`, `IsIsolated.edgeIsoperimetric_le_neighborhoodCentrality` |
| Theorem 3 (Sec. 2.1, lines 158–159, maximal Laplacian eigenvalue upper bound): $\xi^j_i \le \lambda_n$ | `neighborhoodCentrality_le_maxLapEigenvalue`, `neighborhoodCentrality_le_ascLapEigenvalue_last` |
| Section 2.2 Step 1 (`main.tex`, line 165): $\chi^0 = I$, $\chi^1 = A$ | `neighborhoodCharMatrix_zero`, `neighborhoodCharMatrix_one` |
| Section 2.2 Step 2 (`main.tex`, line 166): sequential matrix recurrence | `neighborhoodCharMatrix_succ_succ`, `boolXor_adjMatrix_mul_col_eq_neighborhoodCharMatrix_iff`, `boolXor_adjMatrix_mul_eq_neighborhoodCharMatrix_iff`, `IsBipartite.isIndepSet_neighborhood`, `IsBipartite.boolXor_adjMatrix_mul_col_eq_neighborhoodCharMatrix_iff`, `not_boolXor_recurrence_completeGraph_fin_three`, `not_boolXor_recurrence_completeGraph_fin_two`, `cycleGraph_four_xor_witness` |
| Section 2.2 Step 3 & reuse remark (`main.tex`, lines 167, 170) | `dotProduct_neighborhoodChar_self`, `sum_neighborhoodCharMatrix_row`, `lapMatrix_mul_neighborhoodCharMatrix_apply`, `lapMatrix_mul_eq_degMatrix_mul_sub_adjMatrix_mul` |
| Joint non-vacuity witness on $C_4$ | `cycleGraph_four_witness` |

## Formalization Notes

### Section 2.2, Step 2 (`main.tex`, line 166): Sequential `xor` Recurrence

### Source Statement

In Section 2.2 (*Calculations*, `main.tex`, lines 165–166), the paper initializes the symmetric neighborhood indicator matrices $\chi^0 = I$ and $\chi^1 = A$ (where $\chi^j_{i,k} = \mathbf{1}_{k \in \mathcal{N}^j(i)} = \mathbf{1}_{i \in \mathcal{N}^j(k)}$) and states Step 2 of the sequential algorithm for general simple graphs as

$$\chi^j = \mathrm{xor}\big(A \chi^{j-1}, \chi^{j-2}\big).$$

### Mathematical Discrepancy

Because both $A$ and $\chi^{j-1}$ are symmetric, $(A \chi^{j-1})^T = \chi^{j-1} A$, so column $i$ of $A \chi^{j-1}$ satisfies $(A \chi^{j-1})_{k,i} = (\chi^{j-1} A)_{i,k} > 0$ if and only if vertex $k$ is adjacent to at least one vertex in $\mathcal{N}^{j-1}(i)$ (note that $A$ and $\chi^{j-1}$ need not commute for $j - 1 \ge 2$, so $(A \chi^{j-1})_{i,k}$ and $(\chi^{j-1} A)_{i,k}$ are related by transposition rather than entrywise equality).

The exact layer update for column $i$ is

$$\mathcal{N}^j(i) = \big\{k \in V(G) \;\big|\; \exists u \in \mathcal{N}^{j-1}(i),\; u \sim k\big\} \setminus \big(\mathcal{N}^{j-1}(i) \cup \mathcal{N}^{j-2}(i)\big).$$

Consequently, for a fixed vertex $i$, the column update $\chi^j_{k,i} = \mathrm{xor}\big((A \chi^{j-1})_{k,i}, \chi^{j-2}_{k,i}\big)$ (interpreting strict positivity as Boolean truth) holds for all $k \in V(G)$ if and only if both of the following conditions hold:

1. **Layer independence**: $\mathcal{N}^{j-1}(i)$ is an independent set of $G$. Whenever two vertices $u, k \in \mathcal{N}^{j-1}(i)$ are adjacent, $(A \chi^{j-1})_{k,i} \ge 1$ while $k \notin \mathcal{N}^{j-2}(i)$, so $\mathrm{xor}$ outputs $1$ even though $k \in \mathcal{N}^{j-1}(i)$ and $k \notin \mathcal{N}^j(i)$.
2. **Non-terminal layer propagation**: Every vertex $k \in \mathcal{N}^{j-2}(i)$ has at least one neighbor in $\mathcal{N}^{j-1}(i)$. Once a breadth-first layer terminates ($\mathcal{N}^{j-1}(i) = \emptyset$ while $\mathcal{N}^{j-2}(i) \ne \emptyset$), $(A \chi^{j-1})_{k,i} = 0$ for $k \in \mathcal{N}^{j-2}(i)$, so $\mathrm{xor}(0, 1) = 1$ erroneously re-activates $\mathcal{N}^{j-2}(i)$ in $\chi^j$.

Condition (1) holds automatically for every bipartite graph (each distance layer $\mathcal{N}^d(i)$ is monochromatic under any proper $2$-coloring), whereas condition (1) fails whenever $G$ contains an intra-layer edge in $\mathcal{N}^{j-1}(i)$, and condition (2) fails even on connected bipartite graphs once $j$ exceeds the eccentricity of $i$.

### Counterexamples & Formal Repair

- **Counterexample 1 — intra-layer adjacency (`Papers.arxiv_2601_02052.not_boolXor_recurrence_completeGraph_fin_three`)**: On the complete graph $K_3$ (`(⊤ : SimpleGraph (Fin 3))`), which is simple, undirected, and connected, take $j = 2$ and entry $(0, 1)$. Since $\mathcal{N}^1(0) = \{1, 2\}$ and $1 \sim 2$, we have $(A \chi^1)_{0,1} = 1 > 0$ and $\chi^0_{0,1} = 0$, giving $\mathrm{xor}((A \chi^1)_{0,1}, \chi^0_{0,1}) = 1$, whereas $\mathcal{N}^2(0) = \emptyset$ and $\chi^2_{0,1} = 0$.
- **Counterexample 2 — terminal-layer re-activation (`Papers.arxiv_2601_02052.not_boolXor_recurrence_completeGraph_fin_two`)**: On the complete graph $K_2$ (`(⊤ : SimpleGraph (Fin 2))`), which is simple, undirected, connected, and bipartite, take $j = 3$ and entry $(0, 1)$. Since $\mathcal{N}^2(0) = \emptyset$ and $1 \in \mathcal{N}^1(0)$, we have $(A \chi^2)_{0,1} = 0$ and $\chi^1_{0,1} = 1$, giving $\mathrm{xor}((A \chi^2)_{0,1}, \chi^1_{0,1}) = 1$, whereas $\mathcal{N}^3(0) = \emptyset$ and $\chi^3_{0,1} = 0$.
- **Exact general recurrence (`Papers.arxiv_2601_02052.neighborhoodCharMatrix_succ_succ`)**: For every finite simple graph $G$ and every $j \in \mathbb{N}$,
  $$\chi^{j+2}_{i,k} = \mathbf{1}_{(A \chi^{j+1})_{i,k} > 0 \;\wedge\; \chi^{j+1}_{i,k} = 0 \;\wedge\; \chi^j_{i,k} = 0}.$$
- **Exact `xor` characterizations (`Papers.arxiv_2601_02052.boolXor_adjMatrix_mul_col_eq_neighborhoodCharMatrix_iff` and `Papers.arxiv_2601_02052.boolXor_adjMatrix_mul_eq_neighborhoodCharMatrix_iff`)**: Column $i$ satisfies $\mathrm{xor}((A \chi^{j+1})_{k,i}, \chi^j_{k,i}) = \chi^{j+2}_{k,i}$ for all $k \in V(G)$ if and only if $\mathcal{N}^{j+1}(i)$ is an independent set of $G$ and every $k \in \mathcal{N}^j(i)$ has a neighbor in $\mathcal{N}^{j+1}(i)$; the full matrix equation $\mathrm{xor}(A \chi^{j+1}, \chi^j) = \chi^{j+2}$ holds if and only if this condition holds for every $i \in V(G)$.
- **Positive witness (`Papers.arxiv_2601_02052.cycleGraph_four_xor_witness`)**: On the connected bipartite 4-cycle $C_4$, the full-matrix `xor` step $\chi^2 = \mathrm{xor}(A \chi^1, \chi^0)$ holds identically.
