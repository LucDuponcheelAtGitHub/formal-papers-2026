# On the Hilbert Series and Multiplicity of Generalized Binomial Edge Ideals (`arXiv:2609.12730v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Paramhans Kushwaha, *On the Hilbert Series and Multiplicity of Generalized
Binomial Edge Ideals* (`arXiv:2609.12730v2`, `arx-corrected.tex`), verified under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) with no additional axioms and no `sorry`s.

## Formalization Notes

None.

## Source & Attribution

- **Title**: *On the Hilbert Series and Multiplicity of Generalized Binomial Edge Ideals*
- **Author(s)**: Paramhans Kushwaha
- **Copyright**: Copyright © 2026 Paramhans Kushwaha (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.12730 (`arXiv:2609.12730v2`); arXiv math.AC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every compiled definition, lemma, proposition, theorem, corollary, example, remark, and figure
  construction in `arx-corrected.tex` (`arXiv:2609.12730v2`) is
  formalized in `namespace Papers.arxiv_2609_12730`, including all cited preliminary results from
  Section 2 (proved from scratch rather than axiomatized).

## Module Structure

| Module | Contents |
|:--- |:--- |
| `Papers.arxiv_2609_12730.Defs` | Graph-theoretic and algebraic carriers: maximal cliques, `cdeg`, `IsFreeVertex`, `iv`, `cliqueCompletion`, `deleteVertex`, `deleteVertices`, `compCount`, `IsCutSet`, `cutSets`, `IsFreeClique`, `fcdeg`, `partialJoin`, `partialJoinComplete`, `edgelessGraph`, `doublyWhiskered`, `disjointPaths`, `multifan`, `wheelGraph`, concrete Figure 1–3 graphs, `minor2`, `binomEdgeIdealPair`, `genBinomEdgeIdeal`, `varIdeal`, `primeIdealCut`, `hilbertFun`, `hilbertSeries`, `krullDimQuotient`. |
| `Papers.arxiv_2609_12730.Decomposition` | Kumar's vertex-completion splitting (`genBinomEdgeIdeal_eq_inf_cliqueCompletion`, Theorem 2.2), primality of `primeIdealCut`, radicality (`isRadical_genBinomEdgeIdeal`), and Rauh's minimal prime decomposition (`genBinomEdgeIdeal_eq_biInf_cutSets`, `isMinimalPrimaryDecomposition_genBinomEdgeIdeal`). |
| `Papers.arxiv_2609_12730.CutSets` | Cut sets of joins of disconnected graphs (Proposition 2.3), joins with complete graphs (Lemma 2.4), partial joins $H(*)^r K_q$, free-clique component bounds (`compCount_cliqueCompletion_add_fcdeg_le`), and combinatorial properties of $W^2(G)$, multifans, and Figure 3. |
| `Papers.arxiv_2609_12730.HilbertSeries` | Height–dimension duality in `MvPolynomial`, Hilbert–Serre rational form (`hilbertNumerator`), rational Hilbert polynomial (`hilbertPolyRat`), Hilbert coefficients `hilbertCoeff` ($e_j$), and low-degree coefficient extraction. |
| `Papers.arxiv_2609_12730.PrimaryMultiplicity` | Short-exact-sequence additivity of Hilbert series, tensor-product multiplicativity, variable elimination, height-gap preservation of Hilbert coefficients, and multiplicity of irredundant primary decompositions (Lemma 2.1). |
| `Papers.arxiv_2609_12730.DeterminantalHilbert` | Hilbert series, Krull dimension, and multiplicity of $S / J_{m, K_n}$ (Corollary 2.5), cut-set prime formulas (`hilbertSeries_primeIdealCut`, `krullDimQuotient_primeIdealCut`, `height_primeIdealCut`, `hilbertCoeff_zero_primeIdealCut`), `krullDimQuotient_genBinomEdgeIdeal`, `height_genBinomEdgeIdeal`, `hilbertCoeff_zero_genBinomEdgeIdeal`, and disjoint graph sums. |
| `Papers.arxiv_2609_12730.JoinHilbertSeries` | Definition 3.1 (`completeGraph_iso_join`), `joinNumeratorPoly`, Hilbert series of joins of disconnected graphs (Theorem 3.2), partial joins $H(*)^r K_q$ (Lemma 3.3), $H * \{v\}$ (Lemma 3.4), $K_p * K_q^c$ and $H * K_q^c$ (Lemma 3.5), and $H * K_q$ (Lemma 3.6). |
| `Papers.arxiv_2609_12730.JoinCorollaries` | Hilbert series of arbitrary joins $H * H'$ (Theorem 3.7), Krull dimension and height of joins (Corollary 3.8), Hilbert series, dimension, and multiplicity of complete $r$-partite graphs $K_{p_1, \ldots, p_r}$ on `SimpleGraph.completeMultipartiteGraph` (Corollary 3.9), and concrete Figure 1–2 evaluations. |
| `Papers.arxiv_2609_12730.VertexRemoval` | Free-clique-degree vertex-removal theorem for Hilbert coefficients (Theorem 4.2), doubly whiskered graphs $W^2(G)$ (Corollary 4.3), and Example 4.4 / Figure 3 ($e_0 = m^3$). |
| `Papers.arxiv_2609_12730.PathCycle` | Cut sets, Krull dimension, and multiplicity of path graphs $P_n$ (Lemma 5.1) and cycle graphs $C_n$ (Theorem 5.4). |
| `Papers.arxiv_2609_12730.Applications` | Dimension and multiplicity of disjoint paths and multifan graphs $M_{n_1, \ldots, n_r}$ (Theorem 5.2), apex free-clique-degree remark (Remark 5.3), and wheel graphs $W_{n+1}$ including all six exceptional pairs in $A$ (Theorem 5.5). |

## Paper-to-Lean Index

| Paper Item (`arx-corrected.tex`) | Lean Declaration (`Papers.arxiv_2609_12730.*`) |
|:--- |:--- |
| Lemma 2.1 (`L159–166`) | `hilbertCoeff_zero_of_primary_decomposition`, `hilbertCoeff_zero_of_isMinimalPrimaryDecomposition` |
| Section 2.2 (`L170–176`) | `isPrime_primeIdealCut`, `genBinomEdgeIdeal_eq_biInf_cutSets`, `isRadical_genBinomEdgeIdeal`, `isMinimalPrimaryDecomposition_genBinomEdgeIdeal`, `height_primeIdealCut`, `krullDimQuotient_genBinomEdgeIdeal`, `height_genBinomEdgeIdeal` |
| Theorem 2.2 (`L179–181`) | `genBinomEdgeIdeal_eq_inf_cliqueCompletion`, `genBinomEdgeIdeal_eq_inf_and_lt_of_mem_iv` |
| Proposition 2.3 (`L183–185`) | `cutSets_join_of_not_connected` |
| Lemma 2.4 (`L186–188`) | `cutSets_join_top_of_not_connected` |
| Corollary 2.5 (`L190–203`) | `hilbertSeries_genBinomEdgeIdeal_top`, `hilbertSeries_genBinomEdgeIdeal_top_fin`, `krullDimQuotient_genBinomEdgeIdeal_top`, `hilbertCoeff_zero_genBinomEdgeIdeal_top` |
| Definition 3.1 & Figure 1 (`L209–245`) | `completeGraph_iso_join`, `figJoinGraph`, `hilbertSeries_figJoinGraph`, `krullDimQuotient_figJoinGraph` |
| Theorem 3.2 (`L250–282`) | `hilbertSeries_join_of_not_connected`, `hilbertSeries_join_of_not_connected_eq_joinNumeratorPoly` |
| Partial join & Figure 2 (`L283–326`) | `partialJoin`, `partialJoinComplete`, `figPartialJoinGraph`, `hilbertSeries_figPartialJoinGraph`, `krullDimQuotient_figPartialJoinGraph` |
| Lemma 3.3 (`L329–348`) | `hilbertSeries_partialJoinComplete` |
| Lemma 3.4 (`L350–358`) | `hilbertSeries_join_unit` |
| Lemma 3.5 (`L360–376`) | `hilbertSeries_top_join_edgeless`, `hilbertSeries_join_edgeless` |
| Lemma 3.6 (`L378–391`) | `hilbertSeries_join_complete` |
| Theorem 3.7 (`L393–411`) | `hilbertSeries_join`, `hilbertSeries_join_eq_joinNumeratorPoly` |
| Corollary 3.8 (`L413–419`) | `krullDimQuotient_join`, `height_toNat_join`, `height_join` |
| Corollary 3.9 (`L424–435`) | `hilbertSeries_completeMultipartite`, `hilbertSeries_completeMultipartite_eq_sum`, `krullDimQuotient_completeMultipartite`, `hilbertCoeff_zero_completeMultipartite`, `krullDimQuotient_completeMultipartite_of_antitone`, `hilbertCoeff_zero_completeMultipartite_of_antitone` |
| Definition 4.1 (`L441–445`) | `IsFreeClique`, `fcdeg` |
| Theorem 4.2 (`L446–477`) | `height_varIdeal_singleton_sup_liftDeleteVertexIdeal_add_lt_cliqueCompletion`, `krullDimQuotient_cliqueCompletion_add_lt_deleteVertex`, `krullDimQuotient_genBinomEdgeIdeal_eq_deleteVertex`, `hilbertCoeff_genBinomEdgeIdeal_eq_deleteVertex` |
| Corollary 4.3 (`L480–493`) | `hilbertCoeff_doublyWhiskered`, `hilbertCoeff_zero_doublyWhiskered`, `hilbertCoeff_doublyWhiskered_eq_zero` |
| Example 4.4 & Figure 3 (`L495–560`) | `figVertexDeleteGraph`, `fcdeg_figVertexDeleteGraph_zero`, `fcdeg_figVertexDeleteGraph_four`, `fcdeg_deleteVertex_figVertexDeleteGraph_zero_four`, `hilbertCoeff_figVertexDeleteGraph_eq_delete_zero`, `hilbertCoeff_delete_zero_figVertexDeleteGraph_eq_delete_four`, `hilbertCoeff_zero_figVertexDeleteGraph` |
| Lemma 5.1 (`L569–592`) | `krullDimQuotient_pathGraph`, `krullDimQuotient_pathGraph_ceil`, `hilbertCoeff_zero_pathGraph` |
| Theorem 5.2 (`L596–609`) | `krullDimQuotient_multifan`, `hilbertCoeff_zero_multifan` |
| Remark 5.3 (`L615–617`) | `fcdeg_multifan_inl_eq_zero`, `remark_multifan_deleteVertex_apex` |
| Theorem 5.4 (`L624–650`) | `krullDimQuotient_cycleGraph`, `hilbertCoeff_zero_cycleGraph` |
| Theorem 5.5 (`L652–692`) | `wheelExceptionSet`, `krullDimQuotient_wheelGraph`, `hilbertCoeff_zero_wheelGraph`, `hilbertCoeff_zero_wheelGraph_of_notMem` |
