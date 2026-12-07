# Shadowing and metric expansivity on Fréchet spaces (`arXiv:2607.28705`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of Xinxing Wu and Guting Wang,
*Shadowing and metric expansivity on Fréchet spaces* (`arXiv:2607.28705`, staged `2026-07-30`).

## Formalization Notes

None.

All formalizable definitions, lemmas, propositions, theorems, and remarks in
`JFA-2026-01R1-AMS-submission.tex` (`arXiv:2607.28705`, staged
`2026-07-30`, lines 1–1866 ending at `\end{document}`) hold under the paper's standing
hypotheses and are formalized under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) without modification or extra axioms.

## Source & Attribution

- **Title**: Shadowing and metric expansivity on Fréchet spaces
- **Authors**: Xinxing Wu and Guting Wang
- **Copyright**: Copyright © 2026 Xinxing Wu and Guting Wang (retained under CC BY 4.0)
- **Source**: <https://arxiv.org/abs/2607.28705> (`arXiv:2607.28705v1`, staged `2026-07-30`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  <https://creativecommons.org/licenses/by/4.0/> (legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The source work and this adapted formalization are provided as-is,
  without warranties or representations of any kind (see Section 5 of CC BY 4.0,
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: This directory (`Papers/arxiv_2607_28705/`, `README.md`,
  `## Formalization Notes`, and `Papers/arxiv_2607_28705.lean`) is an AI-generated Lean 4 formalization adapted
  from the source preprint, translating the Fréchet-space summability criterion, weighted
  composition shadowing theorems on $H(\mathbb{C}^d)$ and $H(\mathbb{C})$, bilateral weighted
  shift shadowing on $\mathbb{K}^{\mathbb{Z}}$, PID/Laurent-polynomial algebraic orbit-boundedness
  lemmas, and metric non-expansivity on countable products into Lean 4. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Formalization Scope and Module Structure

- Umbrella module: [`Papers/arxiv_2607_28705.lean`](Papers/arxiv_2607_28705/Umbrella.lean)
  (`'Papers.arxiv_2607_28705'`, with all declarations in `namespace Papers.arxiv_2607_28705`).
- Every formalizable definition, lemma, proposition, theorem, and remark in
  `JFA-2026-01R1-AMS-submission.tex` (lines 1–1866, strictly ending
  at `\end{document}`) is formalized completely in Lean under standard Lean axioms (`propext`,
  `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero extra axioms.
- Reusable Fréchet-space, linear-shadowing, holomorphic-space, biholomorphism, product-dual, and
  metric-expansivity infrastructure from `PaperLib.Dynamics.LinearDynamics.Shadowing`,
  `PaperLib.Analysis.SeveralComplexVariables.HolomorphicSpace`,
  `PaperLib.Analysis.SeveralComplexVariables.Biholomorphism`,
  `PaperLib.Analysis.LocallyConvex.ProductDual`, and
  `PaperLib.Dynamics.Topological.Expansivity` underpins the paper modules.

| Module | Source section (`JFA-2026-01R1-AMS-submission.tex`) | Key Lean declarations (in `Papers.arxiv_2607_28705`) |
|:--- |:--- |:--- |
| [`HolomorphicShadowing.lean`](Papers/arxiv_2607_28705/HolomorphicShadowing.lean) | Section 2 (`Sec:2`, lines 212–634) | `shadowing_sufficient_condition`, `weightedCompositionCLE`, `hasLinearShadowing_weightedCompositionCLE`, `matrixWeightedCompositionCLE`, `hasLinearShadowing_matrixWeightedCompositionCLE`, `univariateDilationCLE`, `hasLinearShadowing_univariateDilation` |
| [`WeightedShiftShadowing.lean`](Papers/arxiv_2607_28705/WeightedShiftShadowing.lean) | Section 3 (`Sec:omega-shadowing`, lines 636–859) | `shiftSeminorm`, `withSeminorms_shiftSeminorm`, `mem_nhds_zero_int_pi_iff`, `weightedForwardShift`, `weightProd`, `weightedForwardShift_pow_apply`, `weightedForwardShift_neg_zpow_apply`, `hasLinearShadowing_weightedForwardShift`, `isFrechetSpace_int_fun` |
| [`ProductNonExpansivity.lean`](Papers/arxiv_2607_28705/ProductNonExpansivity.lean) | Section 4 (`Sec:3`, lines 861–1705) | `MetricallyPositivelyExpansive`, `MetricallyExpansive`, `pid_finite_module_structure`, `laurentPolynomial_isDomain_isPrincipalIdealRing`, `exists_nonzero_dual_bddAbove_nat_iterates`, `exists_nonzero_dual_bddAbove_int_iterates`, `exists_forall_eq_sum_support_dual`, `not_metricallyPositivelyExpansive_of_countable_product`, `not_metricallyExpansive_of_countable_product` |
| [`../arxiv-2607.28705.lean`](Papers/arxiv_2607_28705/Umbrella.lean) | Sections 2 & 4 Remarks (lines 623–634, 1696–1705) | `scalarDilationCLE`, `hasLinearShadowing_scalarDilation`, `omega_shadowing_vs_no_metric_expansivity` |

## Verification Commands

```bash
lake build \
  PaperLib.Dynamics.LinearDynamics.Shadowing \
  PaperLib.Analysis.SeveralComplexVariables.HolomorphicSpace \
  PaperLib.Analysis.LocallyConvex.ProductDual
lake exe runLinter --no-build \
  PaperLib.Dynamics.LinearDynamics.Shadowing \
  PaperLib.Analysis.SeveralComplexVariables.HolomorphicSpace \
  PaperLib.Analysis.LocallyConvex.ProductDual
lake exe module-system 'Papers.arxiv_2607_28705' \
  PaperLib.Dynamics.LinearDynamics.Shadowing \
  PaperLib.Analysis.SeveralComplexVariables.HolomorphicSpace \
  PaperLib.Analysis.LocallyConvex.ProductDual
lake exe axioms --module 'Papers.arxiv_2607_28705' \
  PaperLib.Dynamics.LinearDynamics.Shadowing \
  PaperLib.Analysis.SeveralComplexVariables.HolomorphicSpace \
  PaperLib.Analysis.LocallyConvex.ProductDual
```
