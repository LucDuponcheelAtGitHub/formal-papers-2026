# Approximating the Shapley Value of Minimum Cost Spanning Tree Games: An FPRAS for Saving Games

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Takumi Jimbo and Tomomi Matsui, *"Approximating the Shapley Value of Minimum Cost Spanning Tree Games: An FPRAS for Saving Games"* (`arXiv:2603.22843`).

## Source & Attribution

- **Title**: *Approximating the Shapley Value of Minimum Cost Spanning Tree Games: An FPRAS for Saving Games*
- **Author(s)**: Takumi Jimbo, Tomomi Matsui
- **Copyright**: Copyright © 2026 Takumi Jimbo, Tomomi Matsui (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.22843 (`arXiv:2603.22843v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Summary

Every mathematical definition, lemma, remark, theorem, corollary, and algorithmic estimator compiled in `main.tex` is formalized inside `namespace Papers.arxiv_2603_22843` and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`, `admit`, or custom axioms.

- **Empirical section**: Section 5 (`section:comp`, `main.tex:1721-1846`) reports numerical experiments (whose figure images `n=3.png` and `Proofs-old/conputational_result.png` are absent from the arXiv source archive) and contains no mathematical claims.
- **Standing assumptions and totalization guards**: Assumption 4.1 (`Assumption:non-null`, `main.tex:882-885`) is stated explicitly as a non-null hypothesis on `theorem_fpras_zeroOne_*` and `theorem_fpras_nonneg_*` (and equivalently as a non-dummy hypothesis on `cor_mcst_fpras_*`), ensuring strictly positive denominators in all relative-error guarantees. In the four-way equivalence `cor_shapley_lb`, `2 ≤ Fintype.card N` guards Lean's totalized real division in `1 / (n * (n - 1))`; the standalone lower bound `cor_shapley_lb_of_not_null` requires no cardinality hypothesis since non-nullity implies `2 ≤ Fintype.card N`.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2603_22843/MST.lean` | MST cycle-property characterization, monotone weight-composition MST invariance, coalition MST costs `mcstCost`, leaf extension, and the Section 4 incremental MST subgraph reduction (`2\|S\| + 1` edges). |
| `Papers/arxiv_2603_22843/Defs.lean` | Edge-weight predicates, MCST games `(N, c)`, MCST-saving games `(N, v)`, Shapley values, Lemma 2.1, Remark 2.2, and the Section 2 two-player example. |
| `Papers/arxiv_2603_22843/NullPlayer.lean` | Theorem 3.1 (null-player characterization), null-player deletion invariance, and Corollary 3.2 (0–1 non-null characterization and `1 / (n * (n - 1))` Shapley lower bound). |
| `Papers/arxiv_2603_22843/Decomposition.lean` | Distinct positive weight decomposition (`H ≤ n(n + 1)/2`), Theorem 4.5 (Norde–Moretti–Tijs 0–1 decomposition), Corollary 4.6 (saving game and Shapley decomposition), and active layers. |
| `Papers/arxiv_2603_22843/MonteCarlo.lean` | Algorithms 1 and 2, Lemma 4.2 (unbiasedness), Lemma 4.3 (`[0, n - 1]` 0–1 marginal bounds), Theorem 4.4 (0–1 FPRAS), and Theorem 4.7 (general non-negative FPRAS). |
| `Papers/arxiv_2603_22843/MCSTCorollaries.lean` | Corollary 6.1, Algorithm 3, Corollary 6.2, and unconditional non-degenerate 3-player joint-hypothesis witnesses. |
| `Papers/arxiv_2603_22843.lean` | Top-level re-export umbrella for the entire package. |

## Paper-to-Lean Correspondence

| Paper item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2603_22843` |
| :--- | :--- |
| Lemma 2.1 (`Lemma:Null=Shap0`, `main.tex:504-509`) | `lemma_null_iff_shapley_eq_zero` |
| Section 2 2-player example (`main.tex:548-570`) | `exampleSec2Weight`, `example_sec2_summary` |
| Remark 2.2 (`main.tex:575-594`) | `remark_saving_null_iff_dummy`, `remark_saving_shapley_add_cost_shapley`, `mcstSavingGame_null_iff_dummy`, `mcstSavingGame_shapley_add_mcstGame_shapley` |
| Theorem 3.1 (`Theorem:Null-Player`, `main.tex:629-643`) | `theorem_null_player`, `isNullPlayer_mcstSavingGame_iff` |
| Null-player deletion invariance (`main.tex:750-759`) | `deletePlayerWeight`, `coopShapleyValue_deleteNullPlayer` |
| Corollary 3.2 (`Cor:ShapleyLB`, `main.tex:787-802`) | `activeZeroOneTriples`, `cor_shapley_lb`, `cor_shapley_lb_of_not_null` |
| Algorithm 1 (`algo1`, `main.tex:888-905`) | `samplePermDist`, `algo1Estimator` |
| Lemma 4.2 (`Lemma:Unbiasedness`, `main.tex:916-919`) | `lemma_unbiasedness` |
| Incremental MST subgraph (`main.tex:962-1018`) | `incrementalSubgraph`, `exists_isMST_le_incrementalSubgraph`, `incrementalSubgraph_deleteVert_isAcyclic`, `incrementalSubgraph_card_edgeSet` |
| Lemma 4.3 (`Lemma:LB-UB`, `main.tex:1030-1033`) | `lemma_marginal_mem_Icc` |
| Theorem 4.4 (`Theorem:FPRAS-01`, `main.tex:1049-1084`) | `theorem_fpras_zeroOne_single`, `theorem_fpras_zeroOne_all` |
| Theorem 4.5 (`Theorem:0-1Decomp`, `main.tex:1258-1272`) | `mcstCost_eq_sum_thresholdCost`, `theorem_zeroOne_decomp_cost`, `theorem_zeroOne_decomp_shapley` |
| Corollary 4.6 (`Cor:decomp`, `main.tex:1290-1303`) | `cor_decomp_saving`, `cor_decomp_shapley` |
| Algorithm 2 (`algo2`, `main.tex:1360-1385`) | `algo2LayerEstimator`, `algo1Estimator_eq_sum_algo2` |
| Theorem 4.7 (`Theorem:FPRAS-non-neg`, `main.tex:1388-1424`) | `theorem_fpras_nonneg_single`, `theorem_fpras_nonneg_all` |
| Corollary 6.1 (`main.tex:1857-1889`) | `cor_mcst_shapley_le_root`, `cor_mcst_dummy_tfae`, `cor_mcst_zeroOne_not_dummy_iff`, `cor_mcst_zeroOne_shapley_ub` |
| Algorithm 3 (`algo-Cost`, `main.tex:1895-1911`) | `algoCostEstimator`, `algoCostEstimator_rel_err_eq` |
| Corollary 6.2 (`main.tex:1915-1989`) | `cor_mcst_fpras_zeroOne_single`, `cor_mcst_fpras_zeroOne_all`, `cor_mcst_fpras_nonneg_single`, `cor_mcst_fpras_nonneg_all` |
| Joint-hypothesis non-vacuity witnesses | `exists_nondegenerate_zeroOne_instance`, `exists_nondegenerate_nonneg_instance` |

## Upstream Declarations Reused

- **`CslibFrontier.Foundations.Combinatorics.SimpleGraph.MinimumSpanningTree`**: `SimpleGraph.IsSpanningTree`, `SimpleGraph.edgeWeightSum`, `SimpleGraph.IsMST`, `SimpleGraph.exists_isMST`, `SimpleGraph.IsSpanningTree.swap_edge`.
- **`CslibFrontier.GameTheory.Cooperative.Basic`, `ShapleyValue`, `Nucleolus`**: `Cslib.GameTheory.CostSharingGame`, `Cslib.GameTheory.CooperativeGame`, `Cslib.GameTheory.CooperativeGame.IsDummyAgent`, `Cslib.GameTheory.shapleyValue`, `Cslib.GameTheory.shapleyWeight`, `Cslib.GameTheory.orderPredecessors`, `Cslib.GameTheory.permShapleyValue`, `Cslib.GameTheory.shapleyValue_eq_permShapleyValue`, `Cslib.GameTheory.shapleyValue_isAdditive`, `Cslib.GameTheory.shapleyValue_satisfiesDummy`.
- **`CslibFrontier.Probability.Concentration`, `Product`, `PMF.Uniform`, `PMF.Event`**: `Cslib.Probability.PMF.pi`, `Cslib.Probability.PMF.uniformOfFintype`, `Cslib.Probability.PMF.pi_uniformOfFintype`, `Cslib.Probability.PMF.sum_pi_mul_sum`, `Cslib.Probability.PMF.pi_sum_abs_sub_mean_ge`, `Cslib.Probability.PMF.toOuterMeasure_apply_toReal`, `Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl`, `Cslib.Probability.PMF.toOuterMeasure_ne_top`.
