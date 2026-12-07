# Max-$k$-Cut via Node Features (`arXiv:2608.08499`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, exactness theorems, greedy feature-balancing
algorithm, and *a posteriori* optimality-gap bounds from *Max-$k$-Cut via Node Features* by
Avinash Bhardwaj, Hritiz Gogoi, and Vishnu Narayanan (`arXiv:2608.08499`).

## Source & Attribution

- **Title**: *Max-$k$-Cut via Node Features*
- **Author(s)**: Avinash Bhardwaj, Hritiz Gogoi, Vishnu Narayanan
- **Copyright**: Copyright © 2026 Avinash Bhardwaj, Hritiz Gogoi, Vishnu Narayanan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.08499 (`arXiv:2608.08499v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All definitions, lemmas, propositions, theorems, algorithms, and counterexample remarks proved
  in `main.tex`—together with the forward inclusion of Observation 3 for all $k \ge 2$, its full
  bidirectional vertex characterization for $k = 2$, and a formal $58$-vertex rank-$8$
  counterexample refuting the reverse inclusion of Observation 3 at $k = 3$ (see Formalization
  Notes below)—are formalized and proved under standard Lean axioms (`propext`,
  `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axiom assumptions.
- All declarations live inside `namespace Papers.arxiv_2608_08499` and are stated over
  symmetric Frobenius inner-product spaces (`Matrix.SymmFrobenius`), normal cones
  (`Optimization.normalCone`), Euclidean feature spaces (`EuclideanSpace ℝ (Fin r)`), and
  finite $k$-partitions (`V → Fin k`).

## Source-to-Module Mapping

| Paper Item (`main.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2: FJ-SDP, $\mathcal{L}_{n,k}$, $\mathcal{Q}_{n,k}$, $\mathrm{Cut}$, feature matrices | `Papers/arxiv_2608_08499/Defs.lean` | `IsWeightedGraphMatrix`, `cutVal`, `maxKCutOpt`, `kWayElliptope`, `fjObj`, `partitionMatrix`, `partitionMatrices`, `activePairs`, `IsFJSDPExact`, `IsFeatureRep`, `IsNonnegFeatures`, `partFeatureSum`, `totalFeatureSum`, `featureEnergy`, `IsPerfectFeatureBalanced`, `IsFeatureDominating`, `HasFeatureDominance` |
| Section 3 Observation 3 (`main.tex:269`): vertices of $\mathcal{L}_{n,k}$ (forward for $k \ge 2$, full for $k = 2$) | `Papers/arxiv_2608_08499/ElliptopeExactness.lean` | `partitionMatrix_mem_kWayElliptope`, `partitionMatrix_mem_extremePoints`, `partitionMatrix_normalCone_span_eq_top`, `partitionMatrix_isConvexVertex`, `mem_partitionMatrices_two_of_normalCone_span_eq_top`, `kWayElliptope_vertex_iff_mem_partitionMatrices_two`, `kWayElliptope_isConvexVertex_iff_mem_partitionMatrices_two` |
| Section 3 Observation 3 (`main.tex:269`): $k = 3$ converse refutation ($58$-vertex $E_8$ witness & certificate) | `Papers/arxiv_2608_08499/ElliptopeCounterexample.lean`, `ElliptopeCounterexampleCert.lean`, `ElliptopeCounterexampleData.lean` | `counterexample58Vec`, `counterexample58Matrix`, `counterexample58Matrix_isConvexVertex`, `counterexample58Matrix_notMem_partitionMatrices`, `exists_isConvexVertex_kWayElliptope_notMem_partitionMatrices_three`, `not_forall_isConvexVertex_kWayElliptope_mem_partitionMatrices_three` |
| Section 3 Theorem 4 (`main.tex:276`): normal-cone exactness certificate | `Papers/arxiv_2608_08499/ElliptopeExactness.lean` | `normal_cone_exactness_certificate`, `isFJSDPExact_and_maxKCutOpt_eq_of_max` |
| Section 3 Lemma 5 (`main.tex:379`): normal-cone inclusion | `Papers/arxiv_2608_08499/ElliptopeExactness.lean` | `diagMatrix_sub_posSemidef_mem_normalCone` |
| Section 3 Proposition 6 (`main.tex:427`): perfect feature balance exactness | `Papers/arxiv_2608_08499/FeatureExactness.lean` | `inner_featureGram_partitionMatrix_eq_zero_of_balanced`, `isFJSDPExact_of_perfectFeatureBalanced` |
| Section 3 Proposition 7 (`main.tex:503`): feature dominance exactness | `Papers/arxiv_2608_08499/FeatureExactness.lean` | `isFJSDPExact_of_featureDominance` |
| Section 3 Remark 8 (`main.tex:637`): signed rank-1 counterexample for $k = 3$ | `Papers/arxiv_2608_08499/FeatureExactness.lean` | `nonneg_essential_for_featureDominance_k_three` |
| Section 4 Observation 9 (`main.tex:657`) & centering (`main.tex:726`) | `Papers/arxiv_2608_08499/FeatureBalancingGreedy.lean` | `cutVal_eq_half_norm_sq_sub_featureEnergy`, `featureEnergy_eq_centered_sum_add`, `cutVal_le_iff_featureEnergy_ge` |
| Section 4 Algorithm 1 (`main.tex:758`) & Remark 10 (`main.tex:791`) | `Papers/arxiv_2608_08499/FeatureBalancingGreedy.lean` | `signlessLaplacianFeature`, `signlessLaplacian_exists_featureRep`, `IsGreedyAssignment`, `normSortedEquiv`, `greedyFeatureBalance`, `greedyFeatureBalance_isGreedyAssignment` |
| Section 4 Proposition 11 (`main.tex:804`): $(1 - 1/k)$ approximation | `Papers/arxiv_2608_08499/FeatureBalancingGreedy.lean` | `greedy_approx_totalWeight`, `greedy_approx_guarantee` |
| Section 4 Proposition 12 (`main.tex:845`): greedy optimality under feature dominance | `Papers/arxiv_2608_08499/FeatureBalancingGreedy.lean` | `greedy_optimal_of_featureDominance`, `greedy_cutVal_eq_maxKCutOpt_of_featureDominance` |
| Section 4 Proposition 13 (`main.tex:942`) & bounds (`main.tex:972–983`) | `Papers/arxiv_2608_08499/FeatureBalancingGreedy.lean` | `rankOne_aposteriori_bound`, `rankOne_chandra_wong_bound`, `rankOne_goldberg_shapiro_bound` |

## Formalization Notes

- **Elliptope vertices (Observation 3)**: In `ElliptopeExactness.lean`, Observation 3 (`main.tex:269--271`) is proved in full in the forward inclusion $\mathcal{Q}_{V,k} \subseteq \mathrm{Vert}(\mathcal{L}_{V,k})$ for all $k \ge 2$ (`partitionMatrix_mem_extremePoints`, `partitionMatrix_normalCone_span_eq_top`), and bidirectionally $\mathrm{Vert}(\mathcal{L}_{V,2}) = \mathcal{Q}_{V,2}$ for $k = 2$ (`kWayElliptope_vertex_iff_mem_partitionMatrices_two`, Laurent--Poljak 1995). By contrast, the reverse inclusion $\mathrm{Vert}(\mathcal{L}_{V,k}) \subseteq \mathcal{Q}_{V,k}$ stated in Observation 3 (`main.tex:269--271`) does not hold in general for $k \ge 3$: in `ElliptopeCounterexample.lean`, we construct an explicit $58$-vertex rank-$8$ $E_8$ root-subset Gram matrix `counterexample58Matrix` and formally prove (`exists_isConvexVertex_kWayElliptope_notMem_partitionMatrices_three`, `not_forall_isConvexVertex_kWayElliptope_mem_partitionMatrices_three`) that it is a geometric vertex `Optimization.IsConvexVertex` (hence an extreme point with full-dimensional normal cone) of $\mathcal{L}_{58, 3}$ yet does not belong to $\mathcal{Q}_{58, 3}$ (its $(0, 1)$ entry is $0 \notin \{1, -1/2\}$). All downstream results in `main.tex` only depend on the sound forward inclusion $\mathcal{Q}_{V,k} \subseteq \mathcal{L}_{V,k}$ and remain unaffected.
- **Symmetric active constraint pairs**: `activePairs V k Z` (`Defs.lean:223`) collects all ordered pairs `(i, j)` with `i ≠ j` and `Z.toMatrix i j = -1 / (k - 1)`, rather than restricting to `i < j` as in `main.tex:280`. Because `Z` and `edgeBasis V i j` are symmetric (`edgeBasis V i j = edgeBasis V j i`), this generates the identical normal-cone summand up to rescaling each multiplier `λ_{ij}` by `1/2`.
- **Signless Laplacian rank-bounded factorization**: In Remark 10 (`main.tex:791--795`), `signlessLaplacian_exists_featureRep` establishes `Q.toMatrix.PosSemidef`, `Q.toMatrix.rank ≤ Fintype.card V`, and the existence of a rank-bounded feature factorization `f : V → EuclideanSpace ℝ (Fin Q.toMatrix.rank)` realizing `Q = Fᵀ F` (`featureGram f = Q`), proved using the explicit non-negative edge-incidence representation `signlessLaplacianFeature W` in `EuclideanSpace ℝ (Fin (Fintype.card (V × V)))`.
- **Rank-1 *a posteriori* bounds**: In Proposition 13 (`main.tex:942--988`), `rankOne_chandra_wong_bound` and `rankOne_goldberg_shapiro_bound` formalize the `1/50` and `1/74` cut-gap bounds explicitly conditioned on the stated approximation-ratio hypotheses `Φ(c^{ALG}) ≤ (25/24) Φ(c^*)` and `Φ(c^{ALG}) ≤ (37/36) Φ(c^*)`.
