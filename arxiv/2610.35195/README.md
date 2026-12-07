# Global $\mathcal{O}\left(k^{-2}\right)$ Convergence of Multilevel Gradient-Regularized Newton Methods

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2610.35195` inside `namespace Papers.arxiv_2610_35195`.

## Source & Attribution

- **Title**: *Global $\mathcal{O}\left(k^{-2}\right)$ Convergence of Multilevel Gradient-Regularized Newton Methods*
- **Author(s)**: Nick Tsipinakis, Matthias Voigt
- **Copyright**: Copyright © 2026 Nick Tsipinakis, Matthias Voigt (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.35195 (`arXiv:2610.35195v2`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, algorithms, lemmas, propositions, corollaries, remarks, and theorems
of Sections 1–3 and Appendix A of `arXiv:2610.35195` are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems and zero open
conjecture hypotheses. Section 4 of the preprint consists of numerical benchmark experiments on
synthetic log-sum-exp and logistic regression datasets and contains no formalizable mathematical
statements.

Note that in the regularized Newton convergence theorems (`twoLevel_coarse_poly_bound`,
`twoLevel_coarse_rate`, `twoLevel_mixed_rate`, `multilevel_conditional_rate`,
`multilevel_finite_coarse`, `multilevel_unconditional_rate`, and `rowNested_multilevel_rate`),
positive regularization $\alpha_k > 0$ already ensures positive definiteness of the regularized
reduced Hessian $R_i \nabla^2 f(x_k) R_i^\top + \alpha_k I$ whenever $0 < \sigma < \|R_i\|$; full
row rank $\mathrm{rank}(R_i) = d_i$ with $d_i > 0$ guarantees $0 < \|R_i\|$ via
`opNorm_pos_of_rank_eq` and is retained explicitly where dimension/spectral strictness depends on
rank (`range_prolongation_lt`, `ker_restriction_lt`, `reducedHessian_posDef`,
`rank_topRowsRestriction`).

## Canonical Carriers & Upstream Foundations

- **Ambient Euclidean space & matrix action**: `EuclideanSpace ℝ (Fin n)` and
  `Matrix.toEuclideanLin` (`Mathlib.Analysis.InnerProductSpace.PiL2`), with spectral operator norm
  from `Matrix.Norms.L2Operator` (`Mathlib.Analysis.CStarAlgebra.Matrix`) and range/rank bridges
  from `TauCeti.Analysis.Matrix.EuclideanLin`.
- **Gradient & Hessian**: `∇ f x` (`Mathlib.Analysis.Calculus.Gradient.Basic`),
  `Optimization.hessianMatrix` (`PaperLib.Optimization.NonlinearProgramming.SecondOrder`),
  `TauCeti.hessianOperator` (`TauCeti.Analysis.Calculus.Morse.Linearization`), and second-order
  Lipschitz Taylor bounds via `Optimization.HasLipschitzIteratedFDeriv`
  (`PaperLib.Optimization.HighOrder.Taylor`).
- **Initial sublevel set & sublinear recurrence**: `Optimization.sublevelSet`
  (`PaperLib.Optimization.FirstOrder.Zoutendijk`) and `Optimization.power_descent_le_anchored`
  (`PaperLib.Optimization.FirstOrder.DescentRecurrence`).
- **Cauchy eigenvalue interlacing**: `Matrix.IsHermitian.eigenvalues₀_submatrix_le` and
  `Matrix.IsHermitian.eigenvalues₀_le_eigenvalues₀_submatrix`
  (`TauCeti.Analysis.Matrix.Eigenvalues.Interlacing`).

## Section-to-Module Mapping

| Paper Section / Result (`arXiv:2610.35195`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1.2 (Assumptions 1.1–1.2, `(1.4)`) & Appendix A (Proposition A.1) | `Papers/arxiv_2610_35195/Setup.lean` | `isCompact_sublevelSet`, `exists_globalMin_of_bounded_sublevel`, `hessianSup`, `sublevelRadius`, `gradSup`, `recurrence_rate`, `recurrence_of_finset` |
| Section 2.0 (Lemma 2.1, `(2.3)`–`(2.4)`) & Appendix A.1 | `Papers/arxiv_2610_35195/RegularizedStep.lean` | `opNorm_pos_of_rank_eq`, `coarseRegParam`, `coarseDir`, `coarseStep`, `fineStep`, `coarseStep_sub_ge`, `fineStep_sub_ge`, `coarseStep_norm_toEuclideanLin_grad_le`, `fineStep_norm_grad_le`, `coarseGradBound`, `norm_grad_coarseStep_le` |
| Section 2.0–2.1 (Algorithm 2.1, Corollary 2.2, Proposition 2.3) | `Papers/arxiv_2610_35195/TwoLevel.lean` | `isTwoLevelCoarse`, `twoLevelStep`, `twoLevelSeq`, `coarseOnlySeq`, `twoLevelSeq_coarse_sub_ge`, `twoLevelSeq_fine_sub_ge`, `twoLevelSeq_monotone`, `twoLevel_coarse_poly_bound`, `twoLevel_coarse_rate` |
| Section 2.1 (Lemma 2.4, Theorem 2.5) | `Papers/arxiv_2610_35195/TwoLevelConvergence.lean` | `norm_grad_succ_le_of_coarse`, `twoLevelLyapunov`, `twoLevel_mixed_rate` |
| Section 3.0–3.1 (Assumption 3.1, Algorithm 3.1, Lemma 3.1, Lemma 3.2) & Appendix A.2 | `Papers/arxiv_2610_35195/Multilevel.lean` | `maxOpNorm`, `isLevelEligible`, `isLowestEligible`, `multilevelStep`, `multilevelSeq`, `multilevel_coarse_sub_ge`, `multilevel_coarse_grad_le`, `multilevelSeq_monotone`, `multilevel_case_II`, `multilevelGradBound`, `norm_grad_succ_le_multilevelGradBound` |
| Section 3.1 (Theorem 3.3) & Appendix A (Lemma A.2) | `Papers/arxiv_2610_35195/MultilevelConditional.lean` | `multilevel_conditional_rate`, `card_multilevelAllCoarseFinset_le`, `multilevel_finite_coarse`, `multilevel_unconditional_rate` |
| Section 3.2 (Definition 3.4, `(3.3)`–`(3.4)`, Remarks 3.5–3.7) | `Papers/arxiv_2610_35195/RowNested.lean` | `IsRowNested`, `norm_toEuclideanLin_le_of_lt`, `range_prolongation_lt`, `ker_restriction_lt`, `opNorm_le_of_lt`, `maxOpNorm_eq_last`, `multilevelAllCoarse_eq_eligible_last`, `reducedHessian_cauchy_interlacing`, `reducedHessian_posDef`, `nestedProjector_loewner_le`, `basisRestriction`, `topRowsRestriction` |
| Section 3.3 (Theorem 3.8) & Concrete 3D Non-Quadratic Example | `Papers/arxiv_2610_35195/RowNestedConvergence.lean` | `rowNested_multilevel_rate`, `exampleObj`, `exampleRestrictions`, `instIsRowNestedExample`, `isLevelEligible_exampleInit`, `example_rowNested_multilevel_rate`, `example_twoLevel_mixed_rate`, `example_multilevel_finite_coarse`, `example_multilevel_unconditional_rate` |

## Intended-Domain Verification

`Papers/arxiv_2610_35195/RowNestedConvergence.lean` constructs a non-quadratic smooth convex
objective on $\mathbb{R}^3$,
$$f(x) = \|x\|^2 + \cos(x_0) - 1,$$
paired with a two-level row-nested hierarchy (`ℓ = 2`, `d = ![1, 2]`) of coordinate restrictions
`exampleRestrictions` and initial iterate $x_0 = e_0$, verifying `IsRowNested`, full row rank,
unit spectral norm, bounded sublevel set, $1$-Lipschitz Hessian, active coarse-level eligibility at
iteration $0$, positive sublevel gradient supremum, and direct specialization of
`twoLevel_mixed_rate`, `multilevel_finite_coarse`, `multilevel_unconditional_rate`, and
`rowNested_multilevel_rate`.
