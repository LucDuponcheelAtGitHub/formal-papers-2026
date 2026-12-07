# $0/1$-Polytopes with Exponentially Small Edge Expansion

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *$0/1$-Polytopes with Exponentially Small Edge Expansion*
- **Author(s)**: Xiongxin Yang
- **Copyright**: Copyright © 2026 Xiongxin Yang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.01870 (`arXiv:2608.01870v2`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This Lean 4 formalization covers all definitions, lemmas, propositions, theorems, corollaries, and alternative proof arguments in Sections 1–6 of `main.tex` (`arXiv:2608.01870`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Polytopal preliminaries and edge expansion (Sections 1–2)**: `0/1`-polytopes in `\mathbb{R}^d`, exposed faces, `1`-skeletons `G(P)`, Cheeger/edge expansion `h(G)`, the Mihail–Vazirani conjecture (`h(G(P)) \ge 1`) and its inverse-polynomial variant (`h(G(P)) \ge C / \dim(P)^k`), Cartesian products of polytopes, and Cayley sums `P \oplus Q` with their common-objective edge characterization.
- **Explicit construction and combinatorial structure (Section 3)**: For each `n \ge 1`, the Cayley sum `P_n = X_n \oplus Y_n \subseteq \mathbb{R}^{4n + 1}` built from `n` copies of the unit square `Q` and `n` copies of the standard simplex `\Delta` in swapped block order. Proves `\dim(P_n) = 4n + 1`, exact same-layer and cross-layer adjacency rules, explicit `n = 1` polytope and edge witnesses, vertex count `|V(P_n)| = 12^n`, edge count `|E(G(P_n))| = 26 n \cdot 12^{n - 1}`, and the partition of `G(P_n)` under cross-layer edges into `4^n` connected components `V_{I, J}` of sizes `3^{|I|} 2^{|J|} + 2^{|I|} 3^{|J|}`.
- **Exponentially small edge expansion (Section 4)**: Defines the balanced cut `S_n` separating vertices with fewer active first-group blocks than active second-group blocks, proves `|S_n| = (12^n - \sum_{r=0}^n A_{r, r}) / 2`, proves the exact boundary identity `|\delta_{G_n}(S_n)| = \sum_{r=0}^n A_{r, r} (4(n - r) + 5r / 3) \le 4n \sum_{r=0}^n A_{r, r}`, bounds `\sum_{r=0}^n A_{r, r} \le 12^n \beta^n` with `\beta = ((1 + \sqrt{6}) / 6)^2 < 1`, and establishes `h(G(P_n)) \le 4n \beta^n / (1 - \beta^n)` together with exponential decay `h(G(P_n)) \le \exp(-c \dim(P_n))` for `c = -\log \beta / 10 > 0`.
- **Probabilistic interpretation via class imbalance and Hellinger affinity (Section 5)**: Formalizes the bipartite class-imbalance lemma (`h(G) \le d_{\max} R / (M - R)`), recovers `h(G(P_n)) \le 4n \beta^n / (1 - \beta^n)` from cross-layer component imbalance, computes the product Hellinger affinity `\rho^{2n} = \beta^n` with `\rho = (1 + \sqrt{6}) / 6`, and bounds the Bayes layer-prediction error by `\beta^n / 2`.
- **Sparse network-matrix formulation (Section 6)**: Proves that every directed-path network matrix is totally unimodular, constructs the bounded inequality system `tuPolyhedron n` defined by the directed-path network matrix `B_n`, proves `P_n = tuPolyhedron n`, and concludes that the Mihail–Vazirani conjecture and its inverse-polynomial relaxation fail even for `0/1`-polytopes defined by totally unimodular network matrices.

## Section-to-Module Map

| Source Section & Labels | Module (`Papers.arxiv_2608_01870.*`) | Key Declarations |
|:--- |:--- |:--- |
| Section 1–2 (`fact:convex-hull-maximizers`, `fact:01-vertex`) | `PolytopeFaces` | `IsZeroOnePolytope`, `exposedFace`, `vertexSet`, `polytopeGraph`, `MihailVaziraniConjecture`, `InversePolyExpansionConjecture` |
| Section 2 (`fact:cartesian-product-faces`) | `ProductPolytopes` | `piPolytope`, `piBoxProd`, `exposedFace_piPolytope`, `polytopeGraphPiIso` |
| Section 2 (`fact:common-objective`) | `CayleySum` | `cayleySum`, `isZeroOnePolytope_cayleySum`, `isEdge_cayleySum_lower_iff`, `isEdge_cayleySum_upper_iff`, `isEdge_cayleySum_cross_iff` |
| Section 3 (`lem:block`) | `BaseBlocks` | `unitSquareQ`, `stdSimplexDelta`, `compatRelR`, `lemma_block` |
| Section 4–5 (`lem:class-imbalance`) | `ClassImbalance` | `lemma_class_imbalance`, `hellingerAffinityRho`, `expansionBaseBeta`, `singleBlock_expected_imbalance_lower`, `singleBlock_expected_imbalance_upper` |
| Section 3 (`lem:dimension`, `lem:same-layer`, `cor:cross-rule`, `fig:construction`) | `Construction` | `polytopeP`, `generatorSetV`, `lemma_dimension`, `lemma_same_layer_lower`, `lemma_same_layer_upper`, `corollary_cross_rule`, `figure1a_cayleySum_CD_cross_edges`, `figure1b_same_layer_edge_P2`, `figure1c_cross_layer_edge_P2` |
| Section 3 (`lem:components`) | `ConstructionCounts` | `card_vertexSet_polytopeP`, `card_edgeFinset_polytopeGraph`, `lemma_components_invariant`, `componentV`, `connected_induce_componentV`, `exists_connectedComponent_supp_eq_componentV` |
| Section 6 (`eq:tu-description`) | `NetworkMatrix` | `IsPathNetworkMatrix`, `IsPathNetworkMatrix.isTotallyUnimodular`, `constraintMatrixB`, `isTotallyUnimodular_fullConstraintMatrix`, `tuPolyhedron` |
| Section 4 (`eq:S-definition`, `lem:cut-size`) | `CutBoundary` | `profileCountA`, `cutSetS`, `lemma_cut_size` |
| Section 4 (`eq:boundary-exact`, `lem:cut-boundary`) | `CutBoundaryExact` | `lemma_cut_boundary_exact`, `lemma_cut_boundary` |
| Section 4 (`eq:expansion-bound`, `thm:expansion`) | `EdgeExpansion` | `sum_profileCountA_diag_le`, `theorem_expansion_bound`, `theorem_expansion` |
| Sections 1, 5, 6 (`thm:main`, `sec:probabilistic`, `eq:tu-description`) | `MainResults` | `theorem_expansion_via_class_imbalance`, `hellinger_product_eq_beta_pow`, `bayes_misclassification_bound`, `polytopeP_eq_tuPolyhedron`, `theorem_main`, `not_inversePolyExpansionConjecture`, `not_mihailVaziraniConjecture`, `not_mihailVazirani_networkMatrix` |
