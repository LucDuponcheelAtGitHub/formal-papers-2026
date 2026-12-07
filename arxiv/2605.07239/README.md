# Sample Complexity of Stochastic Optimization with Integer Variables

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the preprint *Sample Complexity of Stochastic Optimization with Integer Variables* (`arXiv:2605.07239v1`) by Hongyu Cheng, Yinghao Zheng, Marco Molinaro, and Amitabh Basu. All mathematical statements and proofs are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero extra axioms.

## Source & Attribution

- **Title**: *Sample Complexity of Stochastic Optimization with Integer Variables*
- **Author(s)**: Hongyu Cheng, Yinghao Zheng, Marco Molinaro, Amitabh Basu
- **Copyright**: Copyright © 2026 Hongyu Cheng, Yinghao Zheng, Marco Molinaro, Amitabh Basu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.07239 (`arXiv:2605.07239v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Every numbered observation, theorem, lemma, definition, and mathematical remark in `arXiv.tex` (`arXiv:2605.07239v1`) is formalized inside `namespace Papers.arxiv_2605_07239`. Appendix A (`Table 2`, summarizing known rates from prior literature) is purely expository background and is not duplicated.

## Module Structure

| Module | Contents | Key Declarations |
| :--- | :--- | :--- |
| `Papers/arxiv_2605_07239.lean` | Root umbrella importing all leaves | — |
| `Papers/arxiv_2605_07239/Defs.lean` | Sample complexity notions, Observation 2.1, shift-invariance, strong convexity / smoothness & sub-Gaussian increments | `obs_sampleComplexity`, `ucSampleComplexity_eq_top_of_const_shifts` |
| `Papers/arxiv_2605_07239/SubgaussianChaining.lean` | Definition B.3, Lemmas B.4, B.5, E.2, E.3, Remark 5.2 (Lipschitz increments) | `externalCoveringNumber_le_volumetric`, `anchoredUCSampleComplexity_le_of_covering`, `subgaussian_chaining_sup_sub_le`, `subgaussian_euclidean_ball_sup_le`, `hasSubgaussianIncrement_of_lipschitzOnWith` |
| `Papers/arxiv_2605_07239/TestingAndPacking.lean` | Lemmas B.1 (testing inequalities), B.2 (KL bounds), D.1 (sparse sign packing), D.2 (`l2` integer packing) | `fano_avg_error_ge_of_klDiv`, `klDiv_ge_of_event_separation`, `klDiv_pmOneBernoulli_le`, `klDiv_pi_multivariateGaussian_eq`, `exists_sparse_sign_packing`, `exists_l2_integer_packing` |
| `Papers/arxiv_2605_07239/BoxLipschitz.lean` | Theorem 3.1 ($\ell_\infty$ continuous and integer box sample complexity) | `linfty_anchoredUC_upper`, `linfty_opt_lower`, `linftyIntSet_opt_lower`, `thm_linfty_sampleComplexity` |
| `Papers/arxiv_2605_07239/TentPackingLower.lean` | Lemma D.3 (tent lower bound from packing) and Theorem 4.1 (continuous $\ell_2$ ball) | `tent_opt_lower_of_packing`, `l2_continuous_anchoredUC_upper`, `l2_continuous_opt_lower`, `thm_l2_continuous_nonconvex` |
| `Papers/arxiv_2605_07239/EuclideanLipschitz.lean` | Sparse integer entropy $H_2(d, R)$ and Theorem 4.2 (integer Euclidean ball $X_R^{(2)}$) | `l2IntEntropy`, `l2_int_anchoredUC_upper`, `l2_int_opt_lower`, `thm_l2_integer_sampleComplexity` |
| `Papers/arxiv_2605_07239/SmoothStronglyConvexSetup.lean` | Remarks 5.1 & 5.3, Lemma E.1 (localization), Lemma E.4 (block gadget), measurable ERM selection | `sc_unbounded_optSampleComplexity_eq_top`, `isStronglyConvexSmooth_regularizedLogisticLoss`, `isStronglyConvexSmooth_regularizedMarginLoss`, `mem_scDistributionClass_regularizedMarginLoss`, `sc_integer_localization`, `scBlockGadget_properties` |
| `Papers/arxiv_2605_07239/SmoothStronglyConvexAnchoredUC.lean` | Theorem 5.4 (anchored UC on bounded integer boxes $X_R^{(\infty)}$) | `sc_anchoredUC_upper`, `sc_anchoredUC_lower`, `thm_sc_anchored_uc` |
| `Papers/arxiv_2605_07239/SmoothStronglyConvexUpper.lean` | Peeling localization, Theorem 5.5 (ERM upper bound), Theorem 5.6 (continuous ERM) | `sc_erm_upper`, `thm_sc_continuous_erm` |
| `Papers/arxiv_2605_07239/SmoothStronglyConvexLower.lean` | Theorem 5.5 (minimax proper-algorithm lower bound and combined ERM optimality) | `sc_opt_lower`, `thm_sc_erm_upper_lower` |

## Formalization Notes

### Source Notes & Errata (`arXiv:2605.07239v1`)

All compiled definitions, intermediate lemmas, remarks, and theorems in `arXiv.tex` (`arXiv:2605.07239v1`) hold as stated under the paper's standing parameter conventions ($\mu > 0$, $\sigma > 0$, $R \ge 1$ or $R > 0$, $d \ge 1$ / $d \ge 2$, and measurable objective/algorithm maps as specified in the theorem hypotheses).
