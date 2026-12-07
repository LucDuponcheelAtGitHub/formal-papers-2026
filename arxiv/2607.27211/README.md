# Minimal Fillings of Finite Metric Spaces and Convex Polyhedra (`arXiv:2607.27211`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 under standard Lean axioms of A. O. Ivanov and A. A. Tuzhilin, *Minimal Fillings of Finite Metric Spaces and Convex Polyhedra* (`T-poly-art-eng.tex`, `arXiv:2607.27211`, dated 2026-05-06).

## Formalization Notes

Formalization of A. O. Ivanov and A. A. Tuzhilin, *Minimal Fillings of Finite Metric Spaces and Convex Polyhedra* (`arXiv:2607.27211`, dated 2026-05-06; `T-poly-art-eng.tex`).

### Mathematical Statement Discrepancies

None. Every formalizable definition, example, remark, proposition, assertion, lemma, and theorem in the compiled source (`T-poly-art-eng.tex`, lines 1–363) holds as stated (with minor typographic conventions resolved directly in the formal definitions below).

### Typographic and Convention Notes

1. **Boundary subset notation for edge deletion (`T-poly-art-eng.tex`, Section 2.1, line 140)**: The text writes $M_k = G_k \cup M$ ($k = 1, 2$) for the partition $M = M_1 \sqcup M_2$ induced by the two connected components $G_1, G_2$ of $(V, E \setminus \{e\})$; this is a typographic slip for set intersection $M_k = V(G_k) \cap M$, formalized as `bridgeCutFinset G ι x y`.
2. **Dimension bounds in the LP vertex characterization (`T-poly-art-eng.tex`, line 234)**: The source states $1 \le m \le n$ alongside $A$ being a full-row-rank $m \times n$ matrix (`A.rank = m`). Since `A.rank = m` already implies $m \le n$ and the characterization also holds trivially when $m = 0$, `mem_extremePoints_isPrimalFeasible_iff` omits the redundant $1 \le m \le n$ bounds.

## Source & Attribution

- **Title**: *Minimal Fillings of Finite Metric Spaces and Convex Polyhedra*
- **Author(s)**: A. O. Ivanov, A. A. Tuzhilin
- **Copyright**: Copyright © 2026 A. O. Ivanov, A. A. Tuzhilin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.27211 (`arXiv:2607.27211v1`); arXiv math.MG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Scope

For a finite metric (or pseudometric) space $M$ of cardinality $n \ge 2$ and a binary tree $G = (V, E)$ with boundary $M$ (degrees in $\{1, 3\}$ and degree-$1$ vertices equal to $M$), the edge cuts $p(e)$ of $G$ define a $(2n - 3) \times \binom{n}{2}$ incidence matrix $A_G$ and a dual linear programming polytope
$$W_G = \{x \in \mathbb{R}^{E(K_M)} : A_G x = \mathbf{1}_{2n-3},\; x \ge 0\}.$$
Every multi-tour $\sigma$ of multiplicity $k$ on $G$ produces a scaled multiplicity vector $\frac{1}{2k} w^\sigma \in W_G$ whose objective value under $g_M(x) = \sum_{ij} x_{ij} |m_i m_j|$ equals the semiperimeter $|\sigma|_M$. Letting $B$ denote the matrix of all $2^{n-1} - 1$ nontrivial $2$-cuts of $K_M$ and $T_n = \{x \ge 0 : B x \ge \mathbf{1}\}$, the paper proves:

1. $W_G \subseteq T_n$ for every binary tree $G$ connecting $M$.
2. Every vertex (extreme point) of $W_G$ is a vertex (extreme point) of $T_n$.
3. The union $V = \bigcup_G V_G$ of the extreme-point sets $V_G$ of $W_G$ over all binary trees $G$ connecting $M$ is an extremal set, i.e., $V$ coincides with the extreme-point set of its convex hull $\operatorname{conv}(V)$.

All definitions, examples, remarks, propositions, assertions, lemmas, and theorems in `T-poly-art-eng.tex` (Sections 1–3) are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), including full equality and maximum attainment for Eremin's semiperimeter duality theorem (`\label{ass:Eremin}`: `minimalParametricGeneralizedFillingWeight_eq_max_semiperimeter` and `minimalParametricGeneralizedFillingWeight_eq_sSup_semiperimeter`).

## Module Map

- [`Papers/arxiv_2607_27211.lean`](Papers/arxiv_2607_27211/): Root umbrella re-exporting all seven submodules in `namespace Papers.arxiv_2607_27211`.
- [`Papers/arxiv_2607_27211/Fillings.lean`](Papers/arxiv_2607_27211/Fillings.lean): Walk weights, path distance `pathDist`, induced pseudometric `pathPseudoMetricSpace`, metric-induced fillings `metricInducedWeight`, fillings, generalized fillings, and minimal filling weights (Sections 2.1–2.2).
- [`Papers/arxiv_2607_27211/PolyhedralVertices.lean`](Papers/arxiv_2607_27211/PolyhedralVertices.lean): Extreme-point characterizations via open intervals and convex hulls, column-basis vertex characterization for standard-form LP polyhedra, inequality polyhedra `ineqGePolyhedron`, slack matrices `slackMatrix`, and extreme-point preservation under slack lifting.
- [`Papers/arxiv_2607_27211/BinaryTrees.lean`](Papers/arxiv_2607_27211/BinaryTrees.lean): Binary trees `IsBinaryTree`, vertex/edge counts ($|V| = 2n - 2$, $|E| = 2n - 3$), existence for $n \ge 2$, $2$-cuts `TwoCut` ($2^{n-1} - 1$ cuts), fundamental edge cuts `IsBinaryTree.edgeCut`, moustaches `IsMoustache`, existence of disjoint moustaches for $n \ge 4$, and moustache pruning `IsBinaryTree.prune_moustache`.
- [`Papers/arxiv_2607_27211/MultiTours.lean`](Papers/arxiv_2607_27211/MultiTours.lean): Multi-cyclic orders `MultiCyclicOrder`, multiplicity vectors `multiCyclicOrderVec`, multi-tours `IsMultiTour`, semiperimeters `semiperimeter`, boundary-path edge traversal, degree-$3$ edge-pair and moustache traversal counts, origin shifts, concatenation, scalar multiples, and irreducibility `IsIrreducibleMultiTour`.
- [`Papers/arxiv_2607_27211/TreePolytopes.lean`](Papers/arxiv_2607_27211/TreePolytopes.lean): Edge-cut matrices `cutMatrix` ($A_G$), multi-tour vector identity `A_G *ᵥ w^σ = 2k • 1`, full row rank of $A_G$, tree polytopes `treeCutPolytope` ($W_G$), compactness and nonemptiness of $W_G$, LP strong duality and semiperimeter lower bound, all-$2$-cuts matrices `allTwoCutsMatrix` ($B$) and polyhedra `allTwoCutsPolytope` ($T_n$), and submatrix embedding.
- [`Papers/arxiv_2607_27211/ConvexHullTheorem.lean`](Papers/arxiv_2607_27211/ConvexHullTheorem.lean): Inclusion $W_G \subseteq T_n$, extreme-point preservation $\operatorname{ext}(W_G) \subseteq \operatorname{ext}(T_n)$, the main extremal convex-hull theorem $\operatorname{ext}(\operatorname{conv}(\bigcup_G V_G)) = \bigcup_G V_G$, and concrete non-vacuity checks on `Fin 2` and `Fin 3`.
- [`Papers/arxiv_2607_27211/MultiTourDuality.lean`](Papers/arxiv_2607_27211/MultiTourDuality.lean): Extreme-point LP maximization via Krein–Milman, Cramer's rule rationality of vertices of $W_G$, Eulerian closed-trail reconstruction, and full equality and maximum attainment of Eremin's duality theorem.
- `## Formalization Notes`: Formalization and typographic notes on the source manuscript.
