# Distributed Optimization with Streaming Data: A Temporal Weighting Perspective

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Distributed Optimization with Streaming Data: A Temporal Weighting Perspective* (`arXiv:2608.09565v1`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms, megatheorems, conjecture hypotheses, or `sorry`s.

## Formalization Notes

None.

All compiled mathematical definitions, assumptions, lemmas, propositions, theorems, corollaries, and remarks in `main_paper_draft.tex` (`arXiv:2608.09565v1`) formalize faithfully under the stated standing assumptions under standard Lean axioms. Explicit domain guards are retained where needed to avoid Lean totalized defaults (for example, `0 < 1 - η * μ` in logarithmic iteration-budget formulas and the product form `η * L * Λ_M ≤ 1` in diffusion bias bounds so that complete-graph diffusion with `Λ_M = 0` is handled without vacuity).

## Source & Attribution

- **Title**: *Distributed Optimization with Streaming Data: A Temporal Weighting Perspective*
- **Author(s)**: Muhammad Faraz Ul Abrar, Nicolò Michelusi, Erik G. Larsson
- **Copyright**: Copyright © 2026 Muhammad Faraz Ul Abrar, Nicolò Michelusi, Erik G. Larsson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.09565 (`arXiv:2608.09565v1`); arXiv eess.SP (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Compiled Source Covered**: `main_paper_draft.tex` (`arXiv:2608.09565v1`). Uncompiled draft/commented files (`Diff_Conf_Journal.tex`) are excluded.
- **Numerical Experiments Scope**: The Monte Carlo simulation trajectories plotted in Section VI (Figures 2–6) are numerical outputs and are not part of the formal theorem list. The analytical quadratic streaming model, closed-form temporally weighted global minimizer, clamped-box boundedness, RMS tracking error definition, Metropolis–Hastings mixing matrix construction and spectral properties on connected simple graphs, and concrete 3-agent path-graph non-vacuity witnesses are formalized in Lean 4.

## Module Map

| Module | Contents |
|:--- |:--- |
| `PaperLib.Optimization.FirstOrder.MeanHessian` | Reusable Mean Hessian Theorem for differentiable $\mu$-strongly convex $L$-smooth functions on `EuclideanSpace ℝ ι` (Lemma 5) |
| `Papers/arxiv-2608.09565/Defs.lean` | Euclidean stacked/Kronecker carriers, mixing matrices, temporal weights, DGD & ATC diffusion operators, assumptions, tracking metrics |
| `Papers/arxiv-2608.09565/Contraction.lean` | Smoothness & strong convexity inheritance, agent-to-operator equivalence, unified contraction (Lemma 1), unique fixed points, FPTE unrolling |
| `Papers/arxiv-2608.09565/WeightVariation.lean` | Kernel/shrinkage closed forms, weight-variation identity (Lemma 4), monotone old-weight bounds, convergent linear recursion (Lemma 6), drift sums, window cutoffs, iteration-budget $\Theta$-scaling |
| `Papers/arxiv-2608.09565/QuadraticStreaming.lean` | Section VI streaming quadratic loss, closed-form minimizer, clamped-box boundedness, Metropolis–Hastings mixing matrix, `pathGraph3` witness |
| `Papers/arxiv-2608.09565/Boundedness.lean` | Uniform global minimizer, DGD / diffusion / PSD diffusion fixed-point norm bounds, ball invariance, gradient bounds (Lemma 2) |
| `Papers/arxiv-2608.09565/Bias.lean` | Moore–Penrose pseudoinverse spectral identities, $\Lambda_1 = 1/(1-\lambda_2)$, complete-graph topology factors, fixed-point bias (Proposition 1) |
| `Papers/arxiv-2608.09565/Drift.lean` | Generic fixed-point drift (Lemma 3), shrinkage-step sharp $G_Z/\mu$ transient bounds, canonical weighting drift bounds (Proposition 2) |
| `Papers/arxiv-2608.09565/TrackingGuarantees.lean` | Uniform, discounted, windowed-discounted, and windowed-uniform guarantees (Theorems 1–3, Corollary 1), complexity scaling (Remark 1), joint non-vacuity witnesses |
| `Papers/arxiv-2608.09565.lean` | Root umbrella importing all paper modules |

## Main Source Correspondence

| Source Item | Lean Declaration(s) |
|:--- |:--- |
| Mixing matrix & spectrum (§II) | `IsMixingMatrix`, `largest_eigenvalue_eq_one`, `secondEigenvalue_lt_one` |
| Temporal weighting families (§III) | `IsSimplexWeight`, `kernelWeights`, `uniformWeights`, `discountedWeights`, `windowedUniformWeights`, `windowedDiscountedWeights`, `shrinkageWeights`, `shrinkageWeights_eq_uniformWeights`, `shrinkageWeights_eq_discountedWeights` |
| DGD / ATC diffusion & TE / ATE (§IV) | `dgdAgentStep`, `diffusionAdaptStep`, `diffusionCombineStep`, `updateOp`, `macroUpdateOp`, `iterateSeq`, `trackingError`, `asymptoticTrackingError`, `fixedPointTrackingError` |
| Assumption 1 (`ass:smooth_sc`) | `IsSmoothStronglyConvexLoss`, `norm_gradient_local_sub_bounds`, `strongConvexOn_stackedWeightedLoss`, `lipschitz_gradient_stackedWeightedLoss` |
| Lemma 1 (`lem:contraction-unified`) | `norm_updateOp_sub_le`, `norm_macroUpdateOp_sub_le`, `existsUnique_fixedPoint`, `trackingError_le_add_bias`, `fixedPointTrackingError_le_unrolled` |
| Assumption 2 (`ass:bounded_minimizers`) | `HasBoundedSampleMinimizers` |
| Lemma 2 (`lem:boundedness_compact`) | `norm_globalMinimizer_le`, `norm_fixedPoint_le`, `norm_fixedPoint_diffusion_posSemidef_le`, `grad_bounds_compact` |
| Proposition 1 (`prop:bias_bound`, `eq:topology_factor_bias`) | `topologyFactor_one_eq_inv_one_sub_secondEigenvalue`, `bias_bound_compact`, `norm_fixedPoint_sub_stackedGlobalMinimizer_le`, `fixedPoint_eq_stackedGlobalMinimizer_of_identical_losses`, `fixedPoint_eq_stackedGlobalMinimizer_completeConsensus_diffusion` |
| Lemma 3 (`lem:generic-drift-unified`) | `norm_fixedPoint_succ_sub_le` |
| Lemma 4 (`lem:weight_variation_identity`) | `sum_abs_weight_sub_eq`, `norm_fixedPoint_succ_sub_le_weightIncreaseSum` |
| Proposition 2 (`prop:drift_canonical_weights`) | `prop_drift_canonical_weights`, `norm_fixedPoint_succ_sub_uniform`, `norm_fixedPoint_succ_sub_discounted`, `norm_fixedPoint_succ_sub_windowedUniform`, `norm_fixedPoint_succ_sub_windowedDiscounted` |
| Theorem 1 (`thm:TE_uniform`, `eq:TE_uniform`, `eq:eta_uniform_eps`) | `trackingError_uniform_le_sum`, `trackingError_uniform_le`, `asymptoticTrackingError_uniform_le`, `thm_TE_uniform`, `asymptoticTrackingError_uniform_le_of_mul_le`, `asymptoticTrackingError_uniform_le_of_le_div` |
| Theorem 2 (`thm:TE_discounted`, `eq:TE_discounted_pre`, `eq:E_disc_eps`) | `trackingError_discounted_le_sum`, `trackingError_discounted_le`, `asymptoticTrackingError_discounted_le`, `thm_TE_discounted`, `asymptoticTrackingError_discounted_le_of_budget` |
| Theorem 3 (`thm:TE_window_discounted`, `eq:E_wd_eps`) | `trackingError_windowedDiscounted_le`, `asymptoticTrackingError_windowedDiscounted_le`, `thm_TE_window_discounted`, `asymptoticTrackingError_windowedDiscounted_le_of_budget`, `tendsto_windowedDiscounted_ateFloor_atTop` |
| Corollary 1 (`cor:TE_window_uniform`, `eq:E_wu_eps`) | `trackingError_windowedUniform_le`, `asymptoticTrackingError_windowedUniform_le`, `cor_TE_window_uniform`, `asymptoticTrackingError_windowedUniform_le_of_budget`, `tendsto_windowedDiscounted_ateFloor_nhdsWithin_one`, `tendsto_windowedUniform_ateFloor_atTop` |
| Remark 1 (complexity scaling) | `isTheta_iteration_budget_fixed`, `isTheta_iteration_budget_linear` |
| Section VI quadratic & MH model | `quadraticSampleLoss`, `globalMinimizer_quadratic_eq`, `hasBoundedSampleMinimizers_quadraticSampleLoss_of_clampCoord`, `metropolisHastingsMatrix`, `isMixingMatrix_metropolisHastingsMatrix`, `joint_intendedDomain_witness_dgd`, `joint_intendedDomain_witness_diffusion` |
| Lemma 5 (`lem:MHT`, Mean Hessian Theorem) | `Optimization.exists_meanHessianMatrix_of_hasGradientAt`, `exists_meanHessian_stackedVec` |
| Lemma 6 (`lemma:convergent_seq`) | `tendsto_linear_recursion` |
