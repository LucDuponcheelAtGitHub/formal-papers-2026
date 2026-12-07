# A Direct Proof of the Locally Dense Graphon Inequality (`arXiv:2609.19014`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

No statement discrepancies were found in the compiled source
`locally_dense_graphon.tex` (`arXiv:2609.19014`).

### Standing Conventions and Natural Generalizations

- **Positive-integer indexing (`m ∈ ℕ`)**: Throughout the paper (Lemma 3, Proposition 4,
  Corollary 5, and Corollary 7), `m ∈ ℕ` indexes a partition into `m` parts with `1 ≤ s ≤ m` and
  appears in denominators `1 / m` and `1 / (4m)`, following the convention `ℕ = {1, 2, ...}`.
  In Lean, where `ℕ` includes `0`, this standing convention is stated explicitly as `m ≠ 0`. For
  the dyadic scale `N : ℕ` in Theorem 2 and Corollary 7, the estimates hold for all `N ≥ 0`.
- **Natural generalizations**:
  - The kernel lemma (`kernelQuadForm_nonneg`, corresponding to `\label{thm:kernel}`) and its
    simple-function step (`kernelQuadForm_simpleFunc_nonneg`) do not use
    symmetry of `K` and hold on any atomless finite measure space for arbitrary `K ∈ L^∞(μ × μ)`.
    A `SymmKernel` specialization (`symmKernel_testIntegral_self_nonneg`) is also provided.
  - The locally dense graphon inequality (`fractional_ineq_of_isLocallyDense`)
    and the finite-scale bounds (`finite_scale_ineq_sum_indicator_of_mem_Icc`,
    `finite_scale_ineq_general`) hold for every real threshold `p : ℝ`
    without needing the restriction `p ∈ [0, 1]`, because `‖W - p‖_∞ ≤ max p (1 - p)` holds for
    all `p : ℝ`. The bound `max p (1 - p) ≤ 1` in `\label{eq:K-bound}` does require `p ∈ [0, 1]`
    and is stated with that explicit hypothesis in `eLpNorm_shiftedKernel_top_toReal_le_one`.

## Source & Attribution

- **Title**: *A Direct Proof of the Locally Dense Graphon Inequality*
- **Author(s)**: Dean Menezes
- **Copyright**: Copyright © 2026 Dean Menezes (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.19014 (`arXiv:2609.19014v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, theorems, propositions, lemmas, corollaries, and
remarks in `locally_dense_graphon.tex` (`arXiv:2609.19014`),
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
with zero `sorry`s and zero external axioms.

All declarations are isolated inside `namespace Papers.arxiv_2609_19014` and stated directly
on canonical upstream carriers:
- `TauCeti.DenseGraphLimits.Graphon` and `TauCeti.DenseGraphLimits.SymmKernel` for graphons and
  bounded symmetric kernels,
- `MeasureTheory.IsAtomless` (from `PaperLib.MeasureTheory.Measure.Atomless`) for atomless
  measure spaces and Sierpiński finite-partition splitting,
- `ProbabilityTheory.bernoulliProdMeasure` (from
  `PaperLib.Probability.Percolation.BernoulliProduct`) for inhomogeneous independent Bernoulli
  rounding, and
- `ProbabilityTheory.uniformOn Set.univ` on `Fin 3` for the three-point atomic counterexample.

## Modules & Result Correspondence

| Source item (`locally_dense_graphon.tex`) | Module | Lean declaration(s) in `Papers.arxiv_2609_19014` |
|:--- |:--- |:--- |
| Local density and forward implication from `\label{eq:fractional}` | `KernelSetup.lean` | `IsLocallyDense`, `isLocallyDense_of_forall_fractional_ineq` |
| Quadratic/bilinear forms, rectangle integrals, block expansion (`\label{eq:q-def}`–`\label{eq:block-form}`) | `KernelSetup.lean` | `kernelBilinForm`, `kernelQuadForm`, `kernelRectIntegral`, `kernelQuadForm_sum_indicator` |
| Shifted kernel `W - p`, `L^∞` bound, reduction | `KernelSetup.lean` | `shiftedKernel`, `eLpNorm_shiftedKernel_top_toReal_le_max`, `eLpNorm_shiftedKernel_top_toReal_le_one`, `kernelQuadForm_shiftedKernel_of_nonneg` |
| Lemma 3: Equal-measure splitting | `KernelSetup.lean` | `exists_measurable_partition_eq_div` |
| Proposition 4: Rounding identity and diagonal error bounds | `RandomRounding.lean` | `roundingDiagError`, `roundedSet`, `roundedBoolSet`, `integral_kernelQuadForm_roundedSet_of_indep`, `integral_kernelQuadForm_roundedBoolSet_bernoulliProdMeasure`, `abs_roundingDiagError_le_sum_mul_sq`, `sum_mul_one_sub_sq_le_quarter`, `quarter_sum_measureReal_sq_le`, `rounding_identity_and_error_bound` |
| Corollary 5: Simple-function copositivity | `RandomRounding.lean` | `kernelQuadForm_sum_indicator_nonneg`, `kernelQuadForm_simpleFunc_nonneg` |
| Lemma 6: `L^1` continuity estimate | `Continuity.lean` | `kernelQuadForm_sub_kernelQuadForm`, `abs_kernelBilinForm_le`, `abs_kernelQuadForm_sub_le`, `abs_kernelQuadForm_sub_le_two_mul` |
| Dyadic simple approximations `f_N = 2^{-N} ⌊2^N f⌋` | `Continuity.lean` | `dyadicFloorApprox`, `dyadicFloorSimpleFunc`, `eLpNorm_sub_dyadicFloorApprox_le`, `abs_kernelQuadForm_sub_dyadicFloorApprox_le` |
| Theorem 2: Kernel lemma | `MainTheorems.lean` | `kernelQuadForm_nonneg`, `symmKernel_testIntegral_self_nonneg` |
| Theorem 1: Locally dense graphon inequality and equivalence | `MainTheorems.lean` | `fractional_ineq_of_isLocallyDense`, `isLocallyDense_iff_forall_fractional_ineq` |
| Corollary 7: Finite-scale estimates | `MainTheorems.lean` | `finite_scale_ineq_sum_indicator_of_mem_Icc`, `finite_scale_ineq_sum_indicator`, `finite_scale_ineq_general` |
| Proposition 8: Three-point atomic counterexample | `AtomicObstruction.lean` | `atomicGraphon`, `atomicMatrix`, `atomicTestFn`, `not_isAtomless_uniformOn_fin3`, `eighteen_mul_kernelQuadForm_atomicGraphon`, `atomicQuadForm_indicator_values`, `isLocallyDense_atomicGraphon`, `atomicQuadForm_atomicTestFn`, `kernelQuadForm_atomicGraphon_atomicTestFn`, `atomicGraphon_counterexample` |
| Remark 9: Separate convexity without a vertex minimum | `AtomicObstruction.lean` | `atomicMatrix_diag_eq_one`, `convexOn_atomicQuadForm_coord`, `atomicQuadForm_vertex_nonneg`, `separate_convexity_not_minimized_at_vertex` |
| Remark 10: Failure of equal-measure splitting and `m = 1` rounding defect | `AtomicObstruction.lean` | `atomicTestFn_singleton_decomp`, `not_exists_equal_measure_split_singleton`, `roundingDiagError_atomicGraphon_one`, `expected_rounded_atomicGraphon_one` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2609_19014'
lake exe axioms --module 'Papers.arxiv_2609_19014'
```
