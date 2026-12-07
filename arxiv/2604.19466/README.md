# The Eigenvector Centrality of Hypergraphs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Changjiang Bu, Haotian Zeng, and Qingying Zhang, *The eigenvector
centrality of hypergraphs* (`arXiv:2604.19466v1`).

## Source & Attribution

- **Title**: *The eigenvector centrality of hypergraphs*
- **Author(s)**: Changjiang Bu, Haotian Zeng, Qingying Zhang
- **Copyright**: Copyright © 2026 Changjiang Bu, Haotian Zeng, Qingying Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.19466 (`arXiv:2604.19466v1`); arXiv cs.SI / math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

All mathematical definitions, preliminaries, examples, remarks, theorems, algorithmic convergence
properties, baseline centrality formulations, Jaccard overlap properties, and the exact Figure 1 /
Table 1 non-uniform sunflower hypergraph analysis are verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Tensor & Hypergraph Preliminaries (Section 2)**:
   - Tensor contraction $\mathcal{A}\boldsymbol{x}^{k-1}$, Qi–Lim eigenvalues and eigenvectors,
     complex spectral radius $\rho(\mathcal{A})$, associated directed graph $D_{\mathcal{A}}$, and
     support-based weak reducibility / weak irreducibility.
   - Associated digraph characterization of weak irreducibility (Lemma 2.1) and the
     Friedland–Gaubert–Han Perron–Frobenius theorem for nonnegative weakly irreducible tensors
     (Lemma 2.2).
   - Hypergraph rank $\mathrm{rank}(H) = \max\{|e| : e \in E\}$ and $k$-cardinality hyperedge
     slices $E_k$ and $E_k(i)$.
2. **Unified Hypergraph Adjacency Tensor & Eigenvector Centrality `hec` (Section 3)**:
   - Geometric-mean centrality equation (Equation (3.1)), hyperedge cardinality set, least
     common multiple order $s(H) = \mathrm{lcm}(l_1 - 1, \dots, l_r - 1)$ (Definition 3.1),
     polynomial-lifted centrality equation (Equation (3.3)), the $\{2, 3, 4\}$ cardinality-set
     specialization $s(H) = 6$ (Example 3.2), and the order-$(s(H) + 1)$ hypergraph adjacency tensor
     $\mathcal{A}_H$ (Definition 3.3).
   - Entrywise reduction of $\mathcal{A}_H$ on $r$-uniform hypergraphs to the Cooper–Dutle / Benson
     adjacency tensor (Remark 3.4), equivalence of weak irreducibility of $\mathcal{A}_H$ and
     connectivity of $H$ (Theorem 3.5), multinomial contraction identity and
     existence/uniqueness up to positive scalar multiples of positive solutions for
     $\lambda = \rho(\mathcal{A}_H)$ (Theorem 3.6), normalized hypergraph eigenvector
     centrality `hec` with $\|\boldsymbol{y}\|_{s+1} = 1$ (Definition 3.7), identical vertex
     rankings and equivalence between $\boldsymbol{y}$ and $\boldsymbol{x} = \boldsymbol{y}^{[s]}$
     (Remark 3.8), and exact reductions to Benson's uniform hypergraph centrality and Bonacich's
     graph eigenvector centrality.
3. **ZQW Power-Type Algorithm & Global Convergence (Section 4.1)**:
   - Shifted tensor $\mathcal{B}_H = \mathcal{A}_H + \mathcal{I}$, spectral shift
     $\rho(\mathcal{B}_H) = \rho(\mathcal{A}_H) + 1$, Algorithm 1 iterates
     $(\boldsymbol{y}^{(t)}, \boldsymbol{x}^{(t)})$, Collatz–Wielandt lower and upper bounds
     $(\underline{\lambda}_t, \overline{\lambda}_t)$, spectral bracketing, monotone convergence of
     bounds, exactness of the Step 5 stopping criterion
     $\underline{\lambda}_t = \overline{\lambda}_t \iff \boldsymbol{y}^{(t)} = \mathrm{hec}(H)$, and
     global asymptotic convergence $\boldsymbol{y}^{(t)} \to \mathrm{hec}(H)$ and
     $\underline{\lambda}_t - 1, \overline{\lambda}_t - 1 \to \rho(\mathcal{A}_H)$ from any strictly
     positive initial vector $\boldsymbol{y}^{(0)} > 0$.
4. **Baseline Centralities, Tensor Injectivity, Jaccard Overlap & Sunflower Analysis (Sections 4.2 & 4.4)**:
   - Bijective hyperedge recovery and injectivity of $(s(H), \mathcal{A}_H)$ on spanning loopless
     hypergraphs, formalization of Degree Centrality (DC), Hyper Degree Centrality (HDC), Vector
     Centrality (VC via the hypergraph line graph), and Clique-Expansion Centrality (CC via the
     primal 2-section graph), top-$k$ vertex overlap via `Finset.jaccardSimilarity`, and a
     disconnected hypergraph witness demonstrating sharpness of connectivity in Theorems 3.5 and 3.6.
   - Exact closed-form scores, characteristic equations ($\lambda^4 = \lambda^2 + \lambda + 1$ for
     HEC; $\mu = \frac{1}{\mu} + \frac{2}{\mu - 1} + \frac{3}{\mu - 2}$ for CC), strict vertex
     rankings across all five centralities, hub-relative equitability bounds comparing HEC and VC,
     and top-$k$ Jaccard divergence on the non-uniform sunflower hypergraph of Figure 1
     and Table 1. Empirical dataset statistics and plots on the six external
     real-world network datasets in Sections 4.3–4.4 (Figures 2–4) are
     numerical experiments rather than mathematical theorems.

## Section-to-Module Map

| Paper Section / Result | Lean Module | Key Declarations |
| --- | --- | --- |
| Section 2 (Lemmas 2.1, 2.2) & Section 3 (`s(H)`, Eqs. (3.1), (3.3), Example 3.2, Def. 3.3) | [`Defs.lean`](Papers/arxiv_2604_19466/Defs.lean) | `IsWeaklyReducible`, `not_isWeaklyReducible_iff_isStronglyConnected_digraph`, `perron_frobenius_weaklyIrreducible`, `cardinalitySet`, `lcmOrder`, `SatisfiesGeomMeanCentralityEq`, `SatisfiesLiftedCentralityEq`, `adjacencyTensor` |
| Section 3 (Remark 3.4, Theorem 3.5, Eqs. (3.4)–(3.5)) | [`AdjacencySpectrum.lean`](Papers/arxiv_2604_19466/AdjacencySpectrum.lean) | `adjacencyTensor_cast_eq_adjTensor`, `digraph_adjacencyTensor_adj_iff`, `isWeaklyIrreducible_adjacencyTensor_iff`, `contract_adjacencyTensor_apply`, `satisfiesLiftedCentralityEq_iff_isEigenvector` |
| Section 3 (Theorem 3.6, Def. 3.7, Remark 3.8, uniform & graph reductions) | [`CentralityTheory.lean`](Papers/arxiv_2604_19466/CentralityTheory.lean) | `spectralRadius_adjacencyTensor_pos`, `exists_pos_liftedCentrality_and_unique_up_to_smul`, `hec`, `existsUnique_hec`, `hecScoreVec`, `hecScoreVec_lt_iff`, `satisfiesGeomMeanCentralityEq_hecScoreVec`, `hec_eq_perronEigenvector_adjTensor`, `hec_graph_neighbor_sum` |
| Section 4.1 (Algorithm 1, ZQW bounds & convergence) | [`Algorithm.lean`](Papers/arxiv_2604_19466/Algorithm.lean) | `shiftedAdjacencyTensor`, `spectralRadius_shiftedAdjacencyTensor`, `zqwY`, `zqwX`, `zqwLowerBound`, `zqwUpperBound`, `zqwLowerBound_mono`, `zqwUpperBound_anti`, `zqwLowerBound_eq_zqwUpperBound_iff`, `tendsto_zqwY_hec`, `tendsto_zqwLowerBound_sub_one`, `tendsto_zqwUpperBound_sub_one` |
| Sections 4.2 & 4.4 (Baselines, tensor injectivity, Jaccard top-$k$ overlap, connectivity sharpness) | [`Baselines.lean`](Papers/arxiv_2604_19466/Baselines.lean) | `mem_edgeFinset_iff_exists_adjacencyTensor_pos`, `eq_of_adjacencyTensor_castOrder_eq`, `degreeCentrality`, `hyperDegreeCentrality`, `cliqueExpansionCentrality`, `hyperedgeCentrality`, `vectorCentrality`, `IsTopKVertexSet`, `disconnectedPairHypergraph_nonproportional_pos_solutions` |
| Section 4.4 (Figure 1 & Table 1 non-uniform sunflower hypergraph) | [`SunflowerExample.lean`](Papers/arxiv_2604_19466/SunflowerExample.lean) | `sunflowerHypergraph`, `degreeCentrality_sunflowerHypergraph_ranking`, `hyperDegreeCentrality_sunflowerHypergraph_ranking`, `vectorCentrality_sunflowerHypergraph_ranking`, `cliqueExpansionCentrality_sunflowerHypergraph_ranking`, `hec_sunflowerHypergraph_spectralRadius_and_ratios`, `hec_sunflowerHypergraph_ranking`, `sunflowerHypergraph_hec_more_equitable_than_vc`, `sunflowerHypergraph_topK_and_jaccard_divergence` |

## Formalization Notes

The Lean 4 formalization surfaces several standard conventions that are left implicit in the source paper:

- **Spanning vertex carrier (`V(H) = Set.univ`)**: In `PaperLib`, a `Hypergraph V` carries a vertex subset `V(H) : Set V` of the ambient finite type `V`. Theorems 3.5 and 3.6 (and downstream results) explicitly assume `V(H) = Set.univ` so that the tensor index type `V` coincides with `V(H)`, matching the paper's identification $V(H) = [n]$.
- **Hyperedges of size at least 2 (`∀ f ∈ E(H), 2 ≤ f.ncard`)**: Definition 3.3 restricts hyperedge cardinalities to $k = |e| \in \{2, \dots, m\}$. We make this looplessness assumption explicit to ensure $1 \le s(H)$ (so $s(H) + 1 \ge 2$) and the exact digraph-arc characterization in Theorem 3.5.
- **Nonempty edge set (`E(H).Nonempty` / `n ≥ 2`) in Theorem 3.6**: Equation (3.3) divides by $\lambda = \rho(\mathcal{A}_H)$. On a 1-vertex edgeless hypergraph ($n = 1$, $E(H) = \emptyset$), $H$ is vacuously connected but $\mathcal{A}_H = 0$ and $\rho(\mathcal{A}_H) = 0$. Theorem 3.6 (`exists_pos_liftedCentrality_and_unique_up_to_smul`) therefore explicitly assumes `E(H).Nonempty` (equivalently `Nontrivial V`, i.e. $n \ge 2$, via `edgeSet_nonempty_iff_nontrivial`) to guarantee $\rho(\mathcal{A}_H) > 0$.
