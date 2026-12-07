# The Monge–Ampère Equation on Graphs (`arXiv:2608.22580`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *The Monge--Ampère equation on graphs*
- **Author(s)**: Ahmed Alkhozaae, Julio D. Rossi, Aelson Sobral, José Miguel Urbano
- **Copyright**: Copyright © 2026 Ahmed Alkhozaae, Julio D. Rossi, Aelson Sobral, José Miguel Urbano (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.22580 (`arXiv:2608.22580v1`); arXiv math.AP (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This Lean 4 formalization establishes the theoretical definitions, propositions, lemmas, theorems, and corollaries in Sections 2–6 (through Subsection 6.2) of Alkhozaae, Rossi, Sobral, and Urbano (*The Monge--Ampère equation on graphs*, `arXiv:2608.22580`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Subsection 6.3 reports empirical numerical tests on finite point clouds in the unit disk and is omitted as non-theorem experimental evaluation.

All declarations live inside `namespace Papers.arxiv_2608_22580` and are built directly on canonical `Mathlib` types (`SimpleGraph`, `Finset`, `Real.rpow`, `EuclideanSpace`).

## Module & Section Correspondence

| Paper Section | Lean Module | Key Formalized Results |
|:--- |:--- |:--- |
| Section 2 (Preliminaries) | `Papers/arxiv_2608_22580/Operators.lean` | `graphLaplacian` ($\mathcal{L}[u]$), `orderStatAvg` ($H_k[u]$), `discreteEigenvalue` ($\lambda_k[u]$), `orderStatAvg_eq_of_monotone` & `discreteEigenvalue_eq_of_monotone` (Lemma 2.2), `graphLaplacian_eq_two_div_card_sum_discreteEigenvalue` (Proposition 2.3), `IsGraphConvexOn` & `IsStrictlyGraphConvexOn` (Definition 2.4), `graphMongeAmpere` ($\mathcal{M}[u]$) |
| Section 3 (intro) & Subsection 3.1 (Bellman Representation) | `Papers/arxiv_2608_22580/Bellman.lean` | `WeightSimplex`, `BoundedWeightSimplex`, `geomMean_mul_eq_iInf_weightSimplex`, `scalarBellmanRoot`, `bellmanQuotient`, `bellmanOp` ($F[u]$), `inf_weighted_eigenvalue_eq_bounded` (Proposition 3.1), `exists_weightSimplex_bellmanOp_eq` (Lemma 3.2), `bellmanOp_fixed_iff_isStrictlyGraphConvexOn_and_graphMongeAmpere_eq` (Theorem 3.3) |
| Subsections 3.2–3.4 (Dirichlet Problem) | `Papers/arxiv_2608_22580/Dirichlet.lean` | `eq_on_neighborFinset_of_orderStatAvg_eq` (Proposition 3.4), `comparison_principle_bellman` (Theorem 3.5), `unique_bellman_dirichlet_solution` & `unique_strictlyGraphConvex_mongeAmpere_solution` (Corollary 3.6), `subsolutionsMA`, `perronSup`, `perron_sup_is_unique_bellman_solution` (Theorem 3.7), Remark 3.8, `no_extremal_subsolution_of_closed_subset` & `no_extremal_subsolution_fin3_complete` (Example 3.9) |
| Subsection 3.4 & Section 4 (Peeling & Woven Forests) | `Papers/arxiv_2608_22580/Peeling.lean` | `peelingRemaining`, `peelingLayer`, `peelingBarrier`, `exists_barrier_iff_pluckingCondition` (Theorem 3.10), `existsUnique_mongeAmpere_solution_of_pluckingCondition`, `pluckingCondition_iff_isAcyclic_induce` (Lemma 3.11), `maxDegreeOn` & `degreeDeficiency` (Definition 4.1), `IsWovenGraph` & `IsWovenForest` (Definition 4.2), Remark 4.3, `euclideanWovenGraph` & `euclideanWovenGraph_isWovenForest` |
| Section 5 (Homogeneous Equation) | `Papers/arxiv_2608_22580/Homogeneous.lean` | `PluckingCondition`, `isGraphConvexOn_and_graphMongeAmpere_eq_zero_iff`, `exists_two_eq_of_orderStatAvg_one_eq` (Lemma 5.1), `homo_comparison_principle` (Theorem 5.2), `homo_uniqueness` (Corollary 5.3), `subsolutionsHom`, `homo_perron_existence_uniqueness` (Theorem 5.4) |
| Subsections 6.1–6.2 (Numerical Schemes & Contraction) | `Papers/arxiv_2608_22580/NumericalSchemes.lean` | `scalarBellmanRoot_unique_of_monotone` & `scalarBellmanRoot_two_eq` (Lemma 6.1), `bisectionIter` & `bisection_converges_to_scalarBellmanRoot`, `inhomFixedPointMap`, `inhomSchemeIter`, `inhomSchemeStep_two_eq`, `inhomFixedPointMap_fixed_iff` (Remark 6.2), `homFixedPointMap`, `homSchemeIter`, `barrierNorm` ($\|w\|_b$), `orderStatAvg_sub_abs_le_barrierNorm` (Lemma 6.3), `scalarBellmanRoot_mono` & `scalarBellmanRoot_add_const` (Lemma 6.4), `inhomFixedPointMap_contraction` & `inhomSchemeIter_converges` (Theorem 6.5), `homFixedPointMap_contraction` & `homSchemeIter_converges` (Theorem 6.6), `wovenPathWitness_joint_nonvacuity` |
| Root Re-export | `Papers/arxiv_2608_22580.lean` | Publicly imports all six modules above |
