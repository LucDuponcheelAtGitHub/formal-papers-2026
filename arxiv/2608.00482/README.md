# On the Iterate Convergence of AdaGrad for Generalized Smooth Convex Optimization

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On the Iterate Convergence of AdaGrad for Generalized Smooth Convex Optimization*
- **Author(s)**: Mathieu Besançon, Tung Quoc Le
- **Copyright**: Copyright © 2026 Mathieu Besançon, Tung Quoc Le (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.00482 (`arXiv:2608.00482v1`, `arXiv:2608.00482v1`); arXiv math.OC (2026-08-01)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes the mathematical definitions, examples, lemmas, propositions, theorems,
and corollaries of `arXiv:2608.00482v1` (`arXiv:2608.00482v1`) in Lean 4 inside
`namespace Papers.arxiv_2608_00482`, verified **under standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`) with zero external megatheorems or conditional conjecture
hypotheses. Empirical trajectory plots and Julia timing descriptions (Section 5 figures and
Appendix E plots) have no mathematical theorem statements beyond the objective properties and
analytic counterexample dynamics proved in `Benchmarks`, `ExplicitThresholds`, `SpiralFunction`,
`SpiralTrapping`, and `SpiralDynamics`.

## Module Structure

- `Papers/arxiv_2608_00482.lean`: top-level export module for `Papers.arxiv_2608_00482`.
- `Papers/arxiv_2608_00482/Defs.lean`: `argMinSet`, `AdaGradVariant` (`adaNorm`, `adaDiag`,
  `adaFull`), `adaGradIter`, `adaGradAccumulator`, `adaGradPrecond`, `gradNormSqSum`, the operator
  Lipschitz bound for `CFC.sqrt` (`norm_cfcSqrt_sub_le_div_two_sqrt`), logarithmic dominance
  (`exp_mul_ge_mul_add`), and the explicit `(L₀, L₁)` step-size thresholds `etaStarAdaDiag` and
  `etaStarAdaFull`.
- `Papers/arxiv_2608_00482/Smoothness.lean`: `IsLSmooth`, `HasLocallyLipschitzGrad`,
  `IsL0L1GenSmooth`, generalized descent function `genDescentPhi` and Grönwall / descent bounds
  (`IsL0L1GenSmooth.norm_gradient_sub_le`, `IsL0L1GenSmooth.abs_sub_inner_gradient_le`),
  `IsPolyModifiableSmooth`, and canonical examples (`isPolyModifiableSmooth_of_isLSmooth`,
  `isPolyModifiableSmooth_polynomial`, `isPolyModifiableSmooth_lpNormPow`).
- `Papers/arxiv_2608_00482/Benchmarks.lean`: convexity, smoothness classification, and minimizer
  sets of the Section 5 test functions `segTestFun` and `coshTestFun`, plus the Section 6
  divergence witness `expNegFun` (`tendsto_adaGradIter_expNegFun`, `tendsto_adaNorm_expNegFun`).
- `Papers/arxiv_2608_00482/VariableMetricFejer.lean`: Appendix A variable-metric quasi-Fejér
  monotonicity (`IsUniformlyPosDef`, `IsVarMetricQuasiFejer`), boundedness
  (`IsVarMetricQuasiFejer.isBounded_range`), variable-metric sequential convergence
  (`IsVarMetricQuasiFejer.exists_mem_and_tendsto_iff_mapClusterPt_mem`), and convergence of
  Loewner-monotone bounded symmetric matrix sequences and their matrix square roots.
- `Papers/arxiv_2608_00482/UnifiedFramework.lean`: Sherman–Morrison and matrix-determinant
  telescoping logarithmic bounds (`inner_adaGradAccumulator_inv_adaFull_eq`,
  `sum_inner_adaGradAccumulator_inv_le`) and the unified necessary-and-sufficient convergence
  characterization (`unified_framework_tfae`, `tendsto_adaGradIter_iff_isBounded`,
  `isBounded_adaGradIter_iff_summable_grad_sq`, `tendsto_adaGradIter_iff_summable_grad_sq`).
- `Papers/arxiv_2608_00482/GeneralizedSmooth.lean`: sequential convergence of `AdaNorm` under
  `(L₀, L₁)`-smoothness (`tendsto_adaNorm_of_isL0L1GenSmooth`), forbidden-interval barrier and
  compact-set convergence of `AdaDiag` and `AdaFull`
  (`exists_eta_tendsto_adaDiag_of_isL0L1GenSmooth`,
  `exists_eta_tendsto_adaFull_of_isL0L1GenSmooth`), and arbitrary-step-size iterate convergence
  under `(L₀, L₁)` polynomially modifiable smoothness
  (`tendsto_adaGradIter_of_isPolyModifiableSmooth`) and `L`-smoothness
  (`tendsto_adaGradIter_of_isLSmooth`, `tendsto_adaFull_of_isLSmooth`).
- `Papers/arxiv_2608_00482/ExplicitThresholds.lean`: explicit `etaStarAdaDiag` / `etaStarAdaFull`
  threshold convergence theorems (`tendsto_adaDiag_of_le_etaStarAdaDiag`,
  `tendsto_adaFull_of_le_etaStarAdaFull`, `tendsto_adaDiag_compact_of_le_etaStarAdaDiag`,
  `tendsto_adaFull_compact_of_le_etaStarAdaFull`) and concrete benchmark instantiations on
  `segTestFun`, `coshTestFun`, and `lpNormPowObj`.
- `Papers/arxiv_2608_00482/SpiralFunction.lean`: Appendix F Mexican-hat variant `mexicanHatTilde`
  and `mexicanHatVarS`, `C²` regularity outside `B(0, 1/2)` (`contDiffOn_mexicanHatTilde`), smooth
  `L`-smooth extension `mexicanHatSmoothExt` (`exists_isLSmooth_extension_mexicanHatTilde`), and
  preconditioner spectral bounds (`adaGradPrecond_bounds_of_isLSmooth`).
- `Papers/arxiv_2608_00482/SpiralTrapping.lean`: continuous polar coordinate lift (`polarRadius`,
  `directedAngleStep`, `polarAngleSeq`, `spiralDistSeq`, `spiralPhaseSeq`), one-step polar dynamics
  (`adaGrad_polar_dynamics_step`), and annulus trapping with `s_k → 0`
  (`trapping_and_tendsto_spiralDistSeq`).
- `Papers/arxiv_2608_00482/SpiralDynamics.lean`: logarithmic spiral phase contraction
  `|β_k| ≤ C * s_k ^ (a - b + 1)` (`bound_and_tendsto_spiralPhaseSeq`), the spiral-behavior theorem
  (`exists_spiral_behavior_adaGrad`, `exists_spiral_behavior_mexicanHatSmoothExt`), and the
  unit-circle cluster-point / iterate non-convergence corollaries
  (`unitSphere_subset_clusterPt_of_spiral_behavior`, `exists_not_convergent_adaGrad_of_isLSmooth`).

## Formalization Conventions

- **Euclidean carrier & `C²` Hessian regularity**: Objective domains `ℝⁿ` are represented on
  `EuclideanSpace ℝ (Fin n)` with Mathlib's `gradient` and `fderiv`, and variable-metric norms use
  `Matrix.weightedNorm` and `CFC.sqrt`. As in Definition 9 (`IsPolyModifiableSmooth`) and the
  Hessian formulation `‖∇²f(x)‖ ≤ L₀ + L₁ ‖∇f(x)‖` of `(L₀, L₁)`-smoothness, `IsL0L1GenSmooth`
  bundles `ContDiff ℝ 2 f` so that the second derivative `fderiv ℝ (gradient f) x` exists genuinely
  rather than defaulting to `0` at non-differentiable points.
- **Standard algorithmic hyperparameter conventions**: Positive damping `0 < δ` and positive
  learning rate `0 < η` (as summarized in Table 1 of the paper), as well as the standing
  nonemptiness `C.Nonempty` introduced in the definition of variable-metric quasi-Fejér
  monotonicity, are stated explicitly as hypotheses on the corresponding Lean theorems.
- **Constructive smooth extension in `ℝ²`**: Rather than invoking an external Whitney extension
  pillar for the radial-annular function `mexicanHatTilde` on `ℝ² \ B(0, 1/2)`, `SpiralFunction`
  shows that the branch-cut-free formula of `mexicanHatTilde` is `C²` on `ℝ² \ {0}` and multiplies
  it by a smooth radial transition vanishing on `B(0, 1/3)` and equal to `1` outside `B(0, 1/2)`,
  producing a globally `C²`, `L`-smooth extension under standard Lean axioms; the spiral theorems
  simultaneously apply to every `L`-smooth function agreeing with `mexicanHatTilde` outside
  `B(0, 1/2)`.
