# The Sharp Step-Size Constant for One-Call Reflection Splittings on Monotone Inclusions (`arXiv:2609.18373v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of Yekini Shehu, *"The sharp step-size constant for one-call reflection splittings on monotone inclusions"* (`arXiv:2609.18373v1`).

## Source & Attribution

- **Title**: *The sharp step-size constant for one-call reflection splittings on monotone inclusions*
- **Author**: Yekini Shehu (School of Mathematical Sciences, Zhejiang Normal University, Jinhua 321004, China)
- **Copyright**: Copyright © 2026 Yekini Shehu, retained under the Creative Commons Attribution 4.0 International license.
- **Source**: https://arxiv.org/abs/2609.18373 (`arXiv:2609.18373v1`, `main.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — https://creativecommons.org/licenses/by/4.0/ (full legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original paper is licensed on an "as-is" basis without warranties or representations of any kind, as set forth in Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv-2609.18373.lean` and `Papers/arxiv-2609.18373/` together with `README.md` constitute an AI-generated formalization adapted from the source preprint, translating its mathematical definitions, theorems, and proofs into machine-checked Lean 4. No endorsement by or affiliation with the original author or copyright holder is implied.

## Mathematical Scope

- **Full Hilbert-space generality and canonical carriers**:
  - The forward-reflected-backward (FRB) method of Malitsky and Tam (`MonotoneOperator.frbIter`), the reflected-forward-backward (RFB) method of Cevher and Vũ (`MonotoneOperator.rfbIter`), their coincidence on affine and linear operators, and Malitsky–Tam's unconditional weak convergence theorem for step sizes $\lambda \in (0, \frac{1}{2L})$ are proved in arbitrary real Hilbert spaces `H` (`[NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]`) in `PaperLib.Optimization.MonotoneOperator.ReflectedSplitting`.
  - Complex quadratic Schur–Cohn stability (`Complex.schurCohnBezoutian`, `Complex.forall_norm_lt_one_quadratic_iff`) and two-step complex linear recurrence dynamics (`Complex.twoStepRec`) are developed in `PaperLib.Analysis.Complex.QuadraticRecurrence`.
  - Planar counterexamples and normal-operator families are modeled on the canonical Euclidean Hilbert plane `EuclideanSpace ℝ (Fin 2)` via the isometric equivalence `Papers.arxiv_2609_18373.planeComplexEquiv : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ` and the counterclockwise $\pi/2$ rotation `Papers.arxiv_2609_18373.planeRotJ`.

## Formalization Notes

None.

## Section-to-Module Mapping

| Module | Source Location (`main.tex`, `arXiv:2609.18373v1`) | Key Formalized Results |
|:--- |:--- |:--- |
| `PaperLib.Optimization.MonotoneOperator.ReflectedSplitting` | Section 1 (Eqs. (1)–(2), lines 52–74, 125–128) | `frbStateStep`, `frbIter`, `rfbStateStep`, `rfbIter`, `rfbIter_eq_frbIter_affineMap`, `rfbIter_eq_frbIter_continuousLinearMap`, `frbLyapunov`, `IsMaximalMonotone.existsUnique_mem_zeroSet_and_tendsto_toWeakSpace_frbIter` |
| `PaperLib.Analysis.Complex.QuadraticRecurrence` | Sections 1–2 (characteristic quadratic & recurrence machinery) | `Complex.schurCohnBezoutian`, `Complex.schurCohnBezoutian_vieta`, `Complex.forall_norm_lt_one_quadratic_iff`, `Complex.exists_distinct_roots_saddle_of_schurCohnBezoutian_neg`, `Complex.twoStepRec`, `Complex.twoStepRec_eq_binet`, `Complex.genericTwoStepSet` |
| [`PlaneOperators.lean`](Papers/arxiv_2609_18373/PlaneOperators.lean) | Section 1 & Section 2 ($J$, $aI + \gamma J$, resolvents, zero sets, generic sets) | `planeComplexEquiv`, `planeRotJ`, `normalPlaneCLM`, `normalPlaneOp`, `isMaximalMonotone_normalPlaneOp`, `planeComplexEquiv_resolvent_normalPlaneOp`, `zeroSet_opAdd_normalPlaneOp_smul_planeRotJ`, `zeroSet_opAdd_normalPlaneOp_zero_neg_one_planeRotJ`, `planeGenericPairSet` |
| [`StepSizeSharpness.lean`](Papers/arxiv_2609_18373/StepSizeSharpness.lean) | Section 1, Theorem 1 (Eq. (3)) & Theorem 2 (Eq. (4)) | `matchedSkewRoot1`, `matchedSkewRoot2`, `deriv_norm_matchedSkewRoot1_sq_half`, `matchedSkew_not_converge_of_ge_inv_two_mul`, `matchedSkew_geom_diverge_of_gt_inv_two_mul`, `IsUniformFRBStepConstant`, `isUniformFRBStepConstant_iff`, `sSup_isUniformFRBStepConstant`, `le_inv_two_mul_of_isUniformRFBStepConstant`, `skewRotThreshold`, `tendsto_frbIter_skewRot_zero_of_lt`, `geom_diverge_frbIter_skewRot_of_gt`, `not_converge_frbIter_skewRot_at_threshold`, `sInf_skewRotThreshold_Ici` |
| [`PhaseDiagram.lean`](Papers/arxiv_2609_18373/PhaseDiagram.lean) & [`../arxiv-2609.18373.lean`](Papers/arxiv_2609_18373/Umbrella.lean) | Section 1, Remark 3(i); Section 2, Theorem 4 (Eq. (5)) & Remark 5 | `phaseCubic`, `phaseThreshold`, `schurCohnBezoutian_normalPlane`, `existsUnique_pos_root_phaseCubic_of_phaseA3_neg`, `tendsto_frbIter_normalPlaneOp_zero_neg_one`, `tendsto_frbIter_normalPlaneOp_of_lt_phaseThreshold`, `geom_diverge_frbIter_normalPlaneOp_of_gt_phaseThreshold`, `eight_mul_eval_phaseCubic_half`, `half_le_phaseThreshold`, `phaseThreshold_eq_half_iff`, `half_lt_phaseThreshold_of_pos`, `sInf_phaseThreshold_halfPlane`, `phaseCubic_one_zero`, `phaseThreshold_one_zero`, `strictMono_phaseThreshold_zero_of_lt_top`, `monotoneOn_phaseThreshold_zero`, `phaseThreshold_zero_eq_skewRotThreshold` |

## Verification Commands

```bash
lake build --no-ansi -q PaperLib.Analysis.Complex.QuadraticRecurrence PaperLib.Optimization.MonotoneOperator.ReflectedSplitting 'Papers.arxiv_2609_18373'
lake exe runLinter --no-build PaperLib.Analysis.Complex.QuadraticRecurrence PaperLib.Optimization.MonotoneOperator.ReflectedSplitting 'Papers.arxiv_2609_18373'
lake exe module-system PaperLib Papers
lake exe axioms --module PaperLib.Analysis.Complex.QuadraticRecurrence
lake exe axioms --module PaperLib.Optimization.MonotoneOperator.ReflectedSplitting
lake exe axioms --module 'Papers.arxiv_2609_18373'
```
