# Second order mixed moment inequalities based on Gram matrices

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Author**: Sergio Scarlatti (University of Rome Tor Vergata)
- **e-Print**: `arXiv:2606.21636v1` (<https://arxiv.org/abs/2606.21636>, `math.ST`, June 2026)
- **Namespace**: `Papers.arxiv_2606_21636`
- **Verification**: Complete formalization of all compiled definitions, theorems, remarks, equations (1)–(18), and statistical applications under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Module Map

| File | Paper Content | Key Declarations |
| --- | --- | --- |
| [`Defs.lean`](Papers/arxiv_2606_21636/Defs.lean) | Section 1 & Section 3 definitions (Eqs. 1–4, 12–14) | `offPairSet`, `gramBlock`, `gramCrossVec`, `gramProjInner`, `gramResidualSq`, `estError`, `scoreAt`, `walkerLowerBound`, `generalCRLowerBound`, `auxGramMatrix`, `auxCrossErr`, `auxCrossScore` |
| [`GramInequality.lean`](Papers/arxiv_2606_21636/GramInequality.lean) | Section 2: Theorem 1 (Eqs. 5–7), Remarks 1–3 (Eqs. 8–10), [LT] Thm 3.1, [W] | `gram_proj_inner_eq`, `gram_residual_norm_sq_eq`, `gram_residual_sq_le` (Eq. 5), `gram_abs_entry_le`, `gram_entry_sq_le` (Eq. 6), `lp_expectation_sq_le` (Eq. 7), `covariance_entry_sq_le`, `correlation_entry_sq_le` (Rem. 1), `gram_three_dim_ineq` (Eq. 9), `lupu_tanase_three_dim_ineq`, `walker_three_dim_ineq`, `gram_four_dim_ineq` (Eq. 10), `gram_four_dim_reduces_to_three_dim`, `gram_posSemidef_basis_reduction` (Rem. 3) |
| [`CramerRao.lean`](Papers/arxiv_2606_21636/CramerRao.lean) | Section 3: Biased Cramér–Rao bounds & Walker shrinkage (Eqs. 11–17) | `score_integral_zero`, `integral_err_mul_score_eq_one_add_deriv_bias` (Eq. 11), `biased_cramer_rao_bound`, `walker_cramer_rao_bound` (Eq. 12), `generalized_aux_cramer_rao_bound` (Eq. 14), `aux_one_dim_cramer_rao_bound` (Eq. 15), `aux_one_dim_dominates_lupu_tanase`, `lupu_tanase_aux_cramer_rao_bound` (Eq. 16), `aux_one_dim_unit_reduces_to_walker`, `walker_shrinkage_mse_eq`, `walker_shrinkage_bias_eq`, `walker_shrinkage_deriv_bias_eq`, `walker_shrinkage_attains_walker_bound` (Eq. 17) |
| [`BinomialClipped.lean`](Papers/arxiv_2606_21636/BinomialClipped.lean) | Section 3: Clipped Binomial estimator example (Eq. 18) | `binomMeasure`, `binomMeanEst`, `binomScore`, `clippedBinomEst`, `clippedBinomBias`, `binomial_fisherInfo`, `binomial_clipped_err_mul_score`, `binomial_clipped_four_dim_bound` (Eq. 18), `binomial_sq_nondegenerate_of_two_le`, `binomial_linear_degenerate` |

## Scope

Every numbered equation, theorem, remark, proof step, and statistical application in `Sesca_Gram_CR.tex` is formalized directly on Mathlib's `MeasureTheory.Lp ℝ 2`, `Submodule.starProjection`, `Matrix.PosDef`, `ProbabilityTheory.variance`, `ProbabilityTheory.covariance`, and `ProbabilityTheory.binomial` carriers under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

- In Remark 3 (`gram_posSemidef_basis_reduction`), the manuscript notes two equivalent ways to handle a singular positive semidefinite block: removing redundant auxiliary variables to obtain a linearly independent basis subset, or replacing the inverse by the Moore–Penrose pseudo-inverse. The formalization implements the basis-subset reduction route.
- In `score_integral_zero` and `integral_err_mul_score_eq_one_add_deriv_bias` (Equation 11), the regularity hypotheses (density representation, probability measure, positivity a.e., measurability, and estimator integrability) are stated locally on a neighborhood `𝓝 θ` rather than globally over `ℝ`, matching statistical models whose parameter space `Θ` is an open subset of `ℝ` such as `(0, 1)`.

## Source & Attribution

- **Title**: *Second order mixed moment inequalities based on Gram matrices*
- **Author / Creator**: Sergio Scarlatti
- **Copyright**: Copyright © 2026 Sergio Scarlatti
- **Source**: `arXiv:2606.21636v1` (<https://arxiv.org/abs/2606.21636>, `math.ST`, June 2026)
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), canonical license URL <https://creativecommons.org/licenses/by/4.0/>, legal code <https://creativecommons.org/licenses/by/4.0/legalcode>
- **Warranty Disclaimer**: Provided as-is without warranties of any kind (see CC BY 4.0 Section 5, <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Adaptation & Modification Notice**: This directory (`Papers/arxiv_2606_21636/`) constitutes an AI-generated Lean 4 formalization adapted from the original preprint; mathematical definitions, statements, and proofs have been translated and formalized into Lean 4.
- **Non-Endorsement Notice**: No endorsement by Sergio Scarlatti or the University of Rome Tor Vergata is implied.
