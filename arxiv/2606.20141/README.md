# DASH: A Dimensionality Reduction Method for Large-scale Convex MIQP with Applications in Subset Portfolio Selection (`arXiv:2606.20141`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, assumptions, propositions, lemmas, and
theorems in *DASH: A Dimensionality Reduction Method for Large-scale Convex MIQP with
Applications in Subset Portfolio Selection* by Pinzhang (Jack) Cheng (`arXiv:2606.20141`), proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *DASH: A Dimensionality Reduction Method for Large-scale Convex MIQP with Applications in Subset Portfolio Selection*
- **Author(s)**: Pinzhang (Jack) Cheng
- **Copyright**: Copyright © 2026 Pinzhang (Jack) Cheng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.20141 (`arXiv:2606.20141v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical formulations, definitions, assumptions, lemmas, propositions, and theorems in
Sections 3, 4, and Appendices A and C of `arXiv:2606.20141` are formalized and proved in Lean 4
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), together with a concrete
non-degenerate 3-asset joint non-vacuity witness (`portfolio_nonvacuity_witness`). Empirical Gurobi
benchmarks, synthetic factor-model simulations, and numerical performance tables/plots in Section 5
and Appendix B are not formalized.

## Modules

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2606_20141.Defs` | Problem formulations `(P1.1)`–`(P1.4.1)`, regularized covariance `regCov`, Assumption 1 (`NonDegenerateFeasible`), LICQ, KKT system, optimal primal/dual selectors, and closed-form gradient formula `valueGradFormula`. |
| `Papers.arxiv_2606_20141.Berge` | Propositions 1 and 2 (sequential characterizations of upper and lower hemicontinuity; labeled `prop2` and `prop3` in `main.tex`) and Theorem 1 (Berge's Minimum Theorem, convexity, and single-valued continuity under strict convexity). |
| `Papers.arxiv_2606_20141.Subproblem` | Lemma 1 (convexity, strict convexity, existence/uniqueness of `x*(t)`, vanishing on zero coordinates, LICQ, KKT necessity via Farkas' lemma, and dual multiplier uniqueness) plus binary-vertex invariance. |
| `Papers.arxiv_2606_20141.Continuity` | Theorem 2 (continuity of `x*(t)`, `f*(t)`, `λ*(t)`, and `ν*(t)` on `𝒯` for positive definite `Σ` and on `{t ∈ 𝒯 : t ≺ 1}` for positive semidefinite `Σ`), compactness of `𝒯`, and uniform box-domain containment. |
| `Papers.arxiv_2606_20141.Envelope` | Theorem 3 (Fréchet derivative and Euclidean gradient of `f*`), Theorem 4 (gradient non-positivity and vanishing limit as `t_i → 0`, both pointwise and uniformly on `𝒯`), Table 1 (Section 4.1) box-sensitivity sign, Frank–Wolfe feasibility and half-life decay, and `portfolio_nonvacuity_witness`. |
| `Papers.arxiv_2606_20141.SubsetSelection` | Appendix C preorder and total-preorder definitions, Section 4.3 subset selection spaces, filters, preference relations, combinatorial cardinality reduction `C(m, k) < C(p, k)`, binary-vector bijection, and Lemma 2. |

## Theorem Correspondence

| Paper item | Lean declaration(s) in `Papers.arxiv_2606_20141` |
| :--- | :--- |
| Section 3.1 `(P1.1)`–`(P1.4.1)` | `qpObj`, `discreteObj`, `relaxedObj`, `regCov`, `simplexSlice`, `binarySlice`, `boxDomain`, `feasibleSet`, `valueFun`, `argminSet`, `valueFun_eq_discrete_on_binary`, `exists_uniform_box_bound` |
| Assumption 1 (Section 3.2) | `activeBoxSet`, `NonDegenerateAt`, `NonDegenerateFeasible` |
| Lemma 1 (Section 3.2) | `lemma1_subproblem`, `regCov_posSemidef`, `regCov_posDef_of_posDef`, `regCov_posDef_of_lt_one`, `existsUnique_minimizer_of_posDef`, `minimizer_coord_eq_zero_of_zero`, `licq_of_nonDegenerateFeasible`, `exists_kkt_of_minimizer`, `kkt_multipliers_unique` |
| Theorem 1 (Section 3.2) | `theorem1_berge_minimum`, `theorem1_berge_minimum_convex`, `theorem1_berge_minimum_strictConvex`, `berge_minimum_at` |
| Theorem 2 (Section 3.2) | `theorem2_continuity`, `theorem2_continuity_lt_one`, `continuousAt_optimalPrimal_and_valueFun`, `continuousAt_optimalDual` |
| Theorem 3 (Section 3.2) | `theorem3_hasFDerivAt_valueFun`, `theorem3_hasGradientAt_valueFun`, `valueGradFormula_coord`, `valueGradFormula_eq_vecMul`, `lagrangian_optimal_eq_valueFun` |
| Theorem 4 (Section 3.2) | `theorem4_grad_nonpos`, `theorem4_grad_eq_neg_div`, `theorem4_grad_tendsto_zero_at`, `theorem4_grad_uniform_bound`, `theorem4_grad_tendsto_zero_uniform` |
| Section 4.1 Table 1 & Section 4.2 Algorithm 1 | `boxSensitivity_nonneg`, `fwMidpoint_mem_simplexSlice`, `fwStep_mem_simplexSlice`, `fwUnselected_decay_le_half` |
| Section 4.3 Definitions & Cardinality | `SubsetSelectionSpace`, `NonEmptySubset`, `kSparseSubsets`, `nonEmptySubsets`, `SubsetFilter`, `preferenceRel`, `card_kSparseSubsets`, `card_filtered_kSparseSubsets_lt`, `binarySliceEquivKSparse` |
| Lemma 2 (Section 4.3) | `lemma2_preference_totalPreorder`, `lemma2_preference_totalOrder`, `lemma2_kSparse_existsUnique_min` |
| Proposition 1 (Appendix A.2; TeX label `prop2`) | `proposition2_uhc_iff_seq_subseq` |
| Proposition 2 (Appendix A.2; TeX label `prop3`) | `proposition3_lhc_forward`, `proposition3_lhc_converse` |
| Appendix C Preliminary Definitions | `IsPreorderRel`, `IsTotalPreorderRel`, `IsTotalPreorderRel.refl`, `IsTotalOrderRel` |

## Formalization Notes

- **Proposition numbering in Appendix A.2**: In `main.tex`, the two sequential hemicontinuity propositions in Appendix A.2 carry the TeX labels `prop2` and `prop3`, which compile as **Proposition 1** and **Proposition 2** in the rendered manuscript. The corresponding Lean declarations in `Papers.arxiv_2606_20141.Berge` (`proposition2_uhc_iff_seq_subseq`, `proposition3_lhc_forward`, and `proposition3_lhc_converse`) retain the label numbering in their identifiers.

## Upstream Libraries Used

- `Mathlib.Topology.Semicontinuity.Defs` & `Mathlib.Topology.Semicontinuity.Hemicontinuity` (`UpperHemicontinuous`, `LowerHemicontinuous`, `upperHemicontinuous_singleton_iff`, `LowerHemicontinuousAt.exists_seq_tendsto`)
- `Mathlib.LinearAlgebra.Matrix.PosDef` (`Matrix.PosSemidef`, `Matrix.PosDef`)
- `Mathlib.Analysis.Calculus.Gradient.Basic` & `Mathlib.Analysis.InnerProductSpace.PiL2` (`HasGradientAt`, `EuclideanSpace`)
- `CslibFrontier.Foundations.LinearAlgebra.Matrix.Farkas` (`Matrix.exists_nonneg_mulVec_eq_iff`)
