# Gap Safe Screening Rules for Fast Training of Robust Support Vector Machines under Feature Noise

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Tan-Hau Nguyen, Thu-Le Tran, and Kien Trung Nguyen, *Gap Safe Screening Rules for Fast Training of Robust Support Vector Machines under Feature Noise* (`arXiv:2603.25221v1`).

## Source & Attribution

- **Title**: *Gap Safe Screening Rules for Fast Training of Robust Support Vector Machines under Feature Noise*
- **Author(s)**: Tan-Hau Nguyen, Thu-Le Tran, Kien Trung Nguyen
- **Copyright**: Copyright © 2026 Tan-Hau Nguyen, Thu-Le Tran, Kien Trung Nguyen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.25221 (`arXiv:2603.25221v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All theoretical results in Sections 2–4 of `arXiv:2603.25221v1`—including the closed-form $\ell_2$-ball robust hinge loss, $1$-strong convexity of the R-SVM primal objective, SOCP and Lagrangian dual formulations, Slater's condition, strong duality, Karush–Kuhn–Tucker (KKT) optimality characterization, ideal safe screening, GAP safe ball localization, deterministic safe margin bounds, practical safe sample screening, active-set invariance, and the dynamic screening partition invariant—are formalized in full generality over real inner product spaces (instantiated on `EuclideanSpace ℝ (Fin d)`) and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Section 5 reports empirical runtime and screening-rate benchmarks on UCI datasets and contains no mathematical theorems.

## Module Structure

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| [`Papers/arxiv_2603_25221/Primal.lean`](Papers/arxiv_2603_25221/Primal.lean) | Section 2 | `linearScore`, `hingeLoss`, `softSvmObj`, `uncertaintySet`, `robustLoss`, `robustSvmObj`, `robustLoss_eq` (Lemma 1), `robustSvmObj_eq_closedForm` & `strongConvexOn_robustSvmObj` (Theorem 1), `robustSvmObj_zero_radius_eq_softSvmObj` (Remark 1), `unique_isMinOn_robustSvmObj`, `exists_isMinOn_robustSvmObj` |
| [`Papers/arxiv_2603_25221/Duality.lean`](Papers/arxiv_2603_25221/Duality.lean) | Section 3 | `IsSocpFeasible`, `socpObj`, `norm_le_iff_mem_secondOrderCone`, `isSocpOptimal_iff`, `dualVec`, `dualRadiusSum`, `lagrangian`, `primalWeightOfDual`, `dualBox`, `dualObj`, `exists_isMaxOn_dualObj` (Theorem 2), `weak_duality_socp`, `weak_duality_primal`, `exists_slaterPoint`, `strong_duality_of_isMinOn`, `IsKktTuple`, `isKktTuple_imp_optimal`, `isKktTuple_of_zero_duality_gap` |
| [`Papers/arxiv_2603_25221/Screening.lean`](Papers/arxiv_2603_25221/Screening.lean) | Section 4 | `robustMargin`, `dual_eq_zero_imp_one_le_robustMargin` / `dual_mem_Ioo_imp_robustMargin_eq_one` / `dual_eq_C_imp_robustMargin_le_one` (Lemma 2), `ideal_safe_screen_zero` & `ideal_safe_screen_C` (Theorem 3), `robustSvmObj_sub_opt_ge_half_norm_sq` (Lemma 3), `dualityGap`, `gapSafeRadius`, `mem_closedBall_gapSafe` (Lemma 4), `safeMarginLB` & `safeMarginUB`, `safeMarginLB_le_robustMargin` & `robustMargin_le_safeMarginUB` (Lemma 5), `practical_safe_screen_zero` & `practical_safe_screen_C` (Theorem 4), `inactiveSet`, `saturatedSet`, `freeSet`, `activeSet`, `dualObj_eq_of_isSafePartition`, `dynamicScreenStep`, `dynamicScreenStep_preserves_safety` (Algorithm 1), `rsvm2d_safe_screening_witness` |
| [`Papers/arxiv_2603_25221.lean`](Papers/arxiv_2603_25221/) | Root export | Re-exports `Primal`, `Duality`, and `Screening` |
