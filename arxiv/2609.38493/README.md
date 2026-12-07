# Formalization of *One and Seven-Eighths Divisibility Problems of Propp*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The following discrepancies were identified in `oneandseveneights.tex`
(`arXiv:2609.38493v1`) while formalizing Aidan Dunkelberg's *One and Seven-Eighths Divisibility
Problems of Propp*. Each entry includes a compiling Lean counterexample satisfying all standing
and local hypotheses of the paper together with the amended statement proved in Lean.

1. **Boundary-complement sum retains edges internal to `S`** (`oneandseveneights.tex`, Section 2,
   lines 243 and 255)

   - **Note**: In the proofs of Theorem 2.4 (line 243) and Corollary 2.5 (the attached-$V_n$
     corollary, line 255), the boundary decomposition sums $\mathrm{M}(H \setminus S)\,
     \mathrm{M}(G \setminus (H \setminus S))$ over subsets $S \subseteq \{\varphi(x_1), \dots,
     \varphi(x_n)\}$ of boundary vertices matched outside $H$. Because the induced complement
     $G \setminus (H \setminus S)$ keeps any edges of $G$ whose two endpoints both belong to $S$,
     matchings that pair two vertices of $S$ along an edge inside $H$ (such as adjacent vertices
     $x_i, x_{i+1}$ on the bottom row of $V_n$) are counted both in the $S = \emptyset$ term and
     again in terms where those vertices are placed in $S$.
   - **Lean counterexample**: In `Papers/arxiv_2609_38493/Problem30Boundary.lean`,
     `counterexampleBoundaryGraph` is a 14-vertex graph formed from $V_3$ and a disjoint $K_2$
     joined by a single bridge edge at $x_3$ (satisfying every hypothesis of Corollary 2.5 at
     lines 249–251). Theorem `counterexampleBoundaryGraph_perfectMatchingCount` proves
     that its true perfect matching count is `18`, theorem `counterexampleBoundaryGraph_unedited_sum`
     proves that the unedited sum `uneditedBoundarySum` evaluates to `24`, and
     `counterexampleBoundaryGraph_ne` records `18 ≠ 24`.
   - **Formalized statement**: Deleting all edges with both endpoints in $S$ (`boundaryComplementGraph`)
     yields the exact partition identity `perfectMatchingCount_eq_sum_boundary_sdiff`. Both
     Corollary 2.5 (`three_dvd_of_topThreeRowsGraph_attached`) and Theorem 2.4
     (`isoscelesTriangleGraph_three_dvd`) remain true and are proved via this amended formula.

2. **Omitted factor of `1/2` in the exponent of the lattice corollary proof**
   (`oneandseveneights.tex`, Section 4, line 452)

   - **Note**: In the proof of Corollary 4.3 (lines 440–453), after proving
     $V > 2C$ for a finite whole-tetrahedron subgraph $G$ of the lattice $L$ and applying Theorem
     4.2 (which gives $3^{(V - 2C)/2} \mid \mathrm{M}(G)$ at line 392), line 452
     omits the `/ 2` in the exponent and writes that $\mathrm{M}(G)$ is divisible by $3^{V - 2C}$.
   - **Lean counterexample**: In `Papers/arxiv_2609_38493/TetracellularLattice.lean`,
     `latticeTetraSubgraph_oneCell_not_nine_dvd` instantiates the single-tetrahedron subgraph
     `{Sum.inl (0, 0, 0)}` of $L$ (`V = 4`, `C = 1`, satisfying every hypothesis of Corollary 4.3)
     and proves that `3 ^ (4 - 2 * 1) = 9` does not divide its matching count `3`.
   - **Formalized statement**: Theorem `latticeTetraSubgraph_pow_three_dvd` establishes the exact
     divisibility `3 ^ ((Fintype.card (LatticeTetraVertex cells) - 2 * #cells) / 2) ∣
     (latticeTetraSubgraph cells).perfectMatchingCount` (giving `3 ^ 1 ∣ 3` on a single cell), and
     `latticeTetraSubgraph_three_dvd` / `latticeInducedSubgraph_three_dvd` establish the
     conclusion of Corollary 4.3 (`3 ∣ M(G)`).

## Source & Attribution

- **Title**: *One and Seven-Eighths Divisibility Problems of Propp*
- **Author(s)**: Aidan Dunkelberg
- **Copyright**: Copyright © 2026 Aidan Dunkelberg (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.38493 (`arXiv:2609.38493v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This Lean 4 formalization (`Papers.arxiv_2609_38493`, compiled from
`oneandseveneights.tex`) proves every theorem, lemma, and
corollary proved in the paper **under standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`), with no custom axioms or unproved external hypotheses.

Specifically, the formalization covers:

1. **Problem 30 — Power-of-Two Divisibility (Section 2, Theorem 2.1 and Lemma 2.2)**:
   - When `n ≡ 0 (mod 4)`, `2 ^ (n / 4)` divides `M(T_n)`, proved via a straight-line
     upper-half-plane embedding and Ciucu's reflective symmetry factorization lemma (Lemma 2.2,
     `WeightedGraph.EdgeWeight.matchingGenFun_eq_two_pow_mul_reducedSubgraph`).
   - When `n ≡ 3 (mod 4)`, `M(T_n)` is odd (`¬ 2 ∣ M(T_n)`), proved by showing that anti-diagonal
     reflection acts as an involution on valid perfect matchings with a unique fixed matching
     `symmIsoscelesMatching`.
   - Concrete witnesses verify `M(T_3) = 3` and `M(T_4) = 6`, with reduced subgraph count
     `M(R) = 3` (odd, `isoscelesReducedGraph_one_odd`). Following Theorem 2.1, Section 2 Remark 1
     observes via Equation (1) that exhibiting a reduced subgraph of `T_n` with an odd number of
     matchings suffices to show that `2 ^ (n / 4)` is the *exact* power of `2` dividing `M(T_n)`.
     Our witness checks this base case at `n = 4`; as the paper notes in Section 1 and Section 2
     Remark 1, the general exactness conjecture for all `n ≡ 0 (mod 4)` (checked numerically by
     the author up to `n = 100`) remains open in the preprint and is not claimed here.
2. **Problem 30 — Divisibility by Three (Section 2, Lemma 2.3, Theorem 2.4, and Corollary 2.5)**:
   - Exact count `M(V_n \ S) = 3 * 6 ^ ((n - #S - 1) / 2)` for `1 ≤ n` and `Odd (n - #S)`
     (Lemma 2.3), proved via `M(H_n \ S) = M(V_n \ S)`, cut-bridge / cut-vertex decompositions,
     and vertex splitting.
   - Repaired boundary-complement decomposition `perfectMatchingCount_eq_sum_boundary_sdiff`
     (removing edges with both endpoints in `S`), yielding Corollary 2.5
     (`three_dvd_of_topThreeRowsGraph_attached`) and Theorem 2.4 (`3 ∣ M(T_n)` for all `n ≥ 1`,
     `isoscelesTriangleGraph_three_dvd`).
3. **Problem 31 — Equilateral Triangle with Midpoints (Section 3, Lemma 3.1 and Theorem 3.2)**:
   - Triangle-with-midpoint spider lemma (Lemma 3.1, `equilateral_spider_lemma`),
     alongside its derivation from the tetrahedral spider lemma (Remark 2,
     `equilateral_spider_of_tetrahedral_spider`).
   - Direct construction of the paper's four-stage sequence `E_n → E_n' → E_n'' → E_n'''`,
     yielding `M(E_n) = 3 ^ (n / 2) * M(E_n''')` (`equilateralTriangleGraph_direct_spider_identity`)
     and Theorem 3.2 (`3 ^ (n / 2) ∣ M(E_n)`, `equilateralTriangleGraph_pow_three_dvd`).
4. **Tetracellular Graphs and the 3D Regular Tetrahedral Lattice (Section 4, Lemma 4.1, Theorem 4.2, and Corollary 4.3)**:
   - Six-weight Tetrahedral Spider Lemma (Lemma 4.1, `tetrahedral_spider_lemma`).
   - Tetracellular Divisibility Theorem (Theorem 4.2, `tetracellular_pow_three_dvd`):
     `3 ^ ((V - 2C) / 2) ∣ M(G)` whenever `2C < V`.
   - Construction of the 3D regular tetrahedral lattice $L$ in `EuclideanSpace ℝ (Fin 3)`, proof of
     the `2`-cell incidence and collinearity properties, double counting `2C < V` for finite
     nonempty cell subgraphs, and Corollary 4.3 (`3 ∣ M(G)`, `latticeTetraSubgraph_three_dvd`,
     `latticeInducedSubgraph_three_dvd`).

Two minor statement discrepancies in the preprint are documented with Lean counterexamples and
amended theorems in `## Formalization Notes`.

## Source-to-Module Mapping

| Paper Section / Result | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Graph definitions ($T_n, V_n, H_n, E_n, L$) | `Papers/arxiv_2609_38493/Defs.lean` | `isoscelesTriangleGraph`, `topThreeRowsGraph`, `hGraph`, `equilateralTriangleGraph`, `tetrahedralLatticeGraph` |
| Weighted matchings & Ciucu factorization (Lemma 2.2) | `PaperLib/Combinatorics/WeightedMatching/*.lean` | `WeightedGraph.EdgeWeight.matchingGenFun`, `matchingGenFun_splitVertex`, `matchingGenFun_eq_two_pow_mul_reducedSubgraph`, `tetrahedralSpider_matchingGenFun`, `triangleSpider_matchingGenFun`, `SimpleGraph.pow_three_dvd_perfectMatchingCount_of_tetracellular` |
| Sec. 2 Theorem 2.1 & Remark 1 (base case $n = 4$) | `Papers/arxiv_2609_38493/Problem30DivTwo.lean` | `isoscelesTriangleGraph_two_pow_dvd`, `isoscelesTriangleGraph_not_two_dvd`, `problem30_power_of_two`, `isoscelesReducedGraph_one_odd` |
| Sec. 2 Lemma 2.3 (`M(V_n \ S)`) | `Papers/arxiv_2609_38493/MatchingPeeling.lean`, `Problem30DivThree.lean` | `hGraphShiftedDelete_perfectMatchingCount_eq`, `topThreeRowsGraphDelete_perfectMatchingCount`, `topThreeRowsGraphDelete_three_dvd` |
| Sec. 2 Theorem 2.4 & Corollary 2.5 | `Papers/arxiv_2609_38493/Problem30Boundary.lean` | `perfectMatchingCount_eq_sum_boundary_sdiff`, `three_dvd_of_topThreeRowsGraph_attached`, `isoscelesTriangleGraph_three_dvd`, `counterexampleBoundaryGraph_ne` |
| Sec. 3 Lemma 3.1 & Theorem 3.2 | `Papers/arxiv_2609_38493/Problem31.lean` | `equilateral_spider_lemma`, `equilateral_spider_of_tetrahedral_spider`, `equilateralTriangleGraph_direct_spider_identity`, `equilateralTriangleGraph_pow_three_dvd` |
| Sec. 4 Lemma 4.1, Theorem 4.2 & Corollary 4.3 | `Papers/arxiv_2609_38493/TetracellularLattice.lean` | `tetrahedral_spider_lemma`, `IsTetracellularGraph`, `tetracellular_pow_three_dvd`, `latticeTetraSubgraph_three_dvd`, `latticeInducedSubgraph_three_dvd`, `latticeTetraSubgraph_oneCell_not_nine_dvd` |
| Root export module | `Papers/arxiv_2609_38493.lean` | Re-exports all paper modules above |

## Supporting Reusable Library Modules

General, paper-independent weighted matching and graph-reduction infrastructure developed alongside
this formalization resides in `PaperLib/Combinatorics/WeightedMatching/`:

- `PaperLib/Combinatorics/WeightedMatching/Basic.lean`
- `PaperLib/Combinatorics/WeightedMatching/CellStarSplitting.lean`
- `PaperLib/Combinatorics/WeightedMatching/Reductions.lean`
- `PaperLib/Combinatorics/WeightedMatching/ReflectiveSymmetry.lean`
- `PaperLib/Combinatorics/WeightedMatching/ReflectiveFactorization.lean`
- `PaperLib/Combinatorics/WeightedMatching/Spider.lean`
- `PaperLib/Combinatorics/WeightedMatching/Tetracellular.lean`
