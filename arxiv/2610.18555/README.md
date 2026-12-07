# Last-Iterate Convergence of Clipped SGD with Linear Decay (`arXiv:2610.18555v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of the paper *Last-Iterate Convergence of Clipped SGD with Linear Decay* by Wei Jiang, Haomin Bai, and Zechao Li (`arXiv:2610.18555v1`).

Every compiled definition, assumption, algorithm, lemma, proposition, theorem, and corollary of `arXiv:2610.18555v1` is formalized faithfully in full under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), entirely inside `namespace Papers.arxiv_2610_18555` and exported through [`Papers/arxiv_2610_18555.lean`](Papers/arxiv_2610_18555/).

## Formalization Notes

None. See `## Formalization Notes`.

## Source & Attribution

- **Title**: *Last-Iterate Convergence of Clipped SGD with Linear Decay*
- **Author(s)**: Wei Jiang, Haomin Bai, Zechao Li
- **Copyright**: Copyright © 2026 Wei Jiang, Haomin Bai, Zechao Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.18555 (`arXiv:2610.18555v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Conventions

- **Scope**: Complete formalization of all 22 core mathematical items in `main.tex` (4 assumptions, 1 algorithm, 9 lemmas, 3 propositions, 4 theorems, and 1 corollary) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), together with explicit intended-domain non-vacuity theorems.
- **Canonical carriers**: Hilbert-space iterates take values in a complete real inner-product space `E` using `TauCeti.projClosedBall`, `TauCeti.HasLipschitzGrad`, `TauCeti.subdifferential`, `TauCeti.erealCompositeObj`, `VariationalAnalysis.proximalOp`, and `ProbabilityTheory.empiricalFrechetMedianSet`. Stochastic concentration uses Mathlib filtrations and `MeasureTheory.Supermartingale.measureReal_exists_ge_and_predictableQuadVariation_le`.
- **Indexing convention**: Zero-indexed Lean steps `k ∈ {0, ..., T}` correspond to one-indexed paper steps `t = k + 1 ∈ {1, ..., T + 1}` (`x 0 = x₁`, `x T = x_{T+1}`).

## Module Map

| Module | Contents |
| --- | --- |
| [`Papers.arxiv_2610_18555`](Papers/arxiv_2610_18555/) | Top-level export umbrella for all paper modules. |
| [`Defs.lean`](Papers/arxiv_2610_18555/Defs.lean) | Clipping (`clip`), proximal operator (`prox`), linear decay step size (`linearDecayStepSize`), SGD iterates (`clippedSgdIter`, `proxClippedSgdIter`, `shiftedProxClippedSgdIter`, `corruptedClippedSgdIter`), and potential sequence (`bregmanHalfSq`, `stepSuffixSum`, `weight`, `anchorSeq`, `potential`, `coeffVec`). |
| [`OptimizationLemmas.lean`](Papers/arxiv_2610_18555/OptimizationLemmas.lean) | Deterministic convex/smoothness tools and proximal step inequalities (Lemmas 1–5). |
| [`ConcentrationLemmas.lean`](Papers/arxiv_2610_18555/ConcentrationLemmas.lean) | Clipping moment/bias bounds, nonnegative adapted sum concentration, and Freedman's maximal inequality (Lemmas 6–8). |
| [`ProximalConvergence.lean`](Papers/arxiv_2610_18555/ProximalConvergence.lean) | Nonsmooth composite last-iterate convergence (Theorem 2) and geometric-median anchor concentration (Lemma 9). |
| [`CompositeConvergence.lean`](Papers/arxiv_2610_18555/CompositeConvergence.lean) | Smooth composite anchor-shifted last-iterate convergence (Theorem 3). |
| [`LowerBounds.lean`](Papers/arxiv_2610_18555/LowerBounds.lean) | Statistical lower bounds for clean smooth, clean nonsmooth composite, and causally corrupted smooth oracles (Propositions 1–3). |
| [`SmoothConvergence.lean`](Papers/arxiv_2610_18555/SmoothConvergence.lean) | Corrupted budget convergence (Corollary 1), adversarially corrupted smooth convergence (Theorem 4), and clean smooth convergence (Theorem 1). |
| [`NonVacuity.lean`](Papers/arxiv_2610_18555/NonVacuity.lean) | Joint satisfiability witnesses on `EuclideanSpace ℝ (Fin 2)` and Bernoulli filtrations for all stochastic convergence theorems and lower bounds. |

## Paper-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2610_18555.*`) | Module |
| --- | --- | --- |
| Assumptions 1–4 (`ass:convex`, `ass:noise`, `ass:smooth`, `ass:lipschitz`) | Explicit theorem hypotheses (`ConvexOn`, `TauCeti.HasLipschitzGrad`, Lipschitz bound, conditional `(1 < p ≤ 2)` moment bound) | [`Defs.lean`](Papers/arxiv_2610_18555/Defs.lean), theorem modules |
| Algorithm 1 (`alg:clip`) | `clip`, `linearDecayStepSize`, `clippedSgdIter` | [`Defs.lean`](Papers/arxiv_2610_18555/Defs.lean) |
| Proximal & anchor-shifted updates (`eq:nonsmoothupdate`, `eq:anchor`, `eq:compositeupdate`) | `prox`, `proxClippedSgdIter`, `ProbabilityTheory.empiricalFrechetMedianSet`, `shiftedProxClippedSgdIter` | [`Defs.lean`](Papers/arxiv_2610_18555/Defs.lean), [`ProximalConvergence.lean`](Papers/arxiv_2610_18555/ProximalConvergence.lean) |
| Adversarial corruption model (`eq:corruptmodel`) | `corruptedClippedSgdIter` | [`Defs.lean`](Papers/arxiv_2610_18555/Defs.lean) |
| Potential sequences (`eq:potential`) | `bregmanHalfSq`, `stepSuffixSum`, `weight`, `anchorSeq`, `potential`, `coeffVec` | [`Defs.lean`](Papers/arxiv_2610_18555/Defs.lean) |
| Lemma 1 (`lem:coco`) | `strong_smooth_lower_bound`, `grad_cocoercive` | [`OptimizationLemmas.lean`](Papers/arxiv_2610_18555/OptimizationLemmas.lean) |
| Lemma 2 (`lem:proxstep`) | `prox_step_smooth`, `prox_step_nonsmooth` | [`OptimizationLemmas.lean`](Papers/arxiv_2610_18555/OptimizationLemmas.lean) |
| Lemma 3 (`lem:radius`) | `prox_radius_recursion` | [`OptimizationLemmas.lean`](Papers/arxiv_2610_18555/OptimizationLemmas.lean) |
| Lemma 4 (`lem:prefix`) | `prefix_comparison` | [`OptimizationLemmas.lean`](Papers/arxiv_2610_18555/OptimizationLemmas.lean) |
| Lemma 5 (`lem:weights`) | `linear_decay_weights` | [`OptimizationLemmas.lean`](Papers/arxiv_2610_18555/OptimizationLemmas.lean) |
| Lemma 6 (`lem:clip`) | `clipping_error_bounds_cond`, `clipping_error_bounds` | [`ConcentrationLemmas.lean`](Papers/arxiv_2610_18555/ConcentrationLemmas.lean) |
| Lemma 7 (`lem:nonnegative`) | `nonneg_adapted_sum_tail_bound` | [`ConcentrationLemmas.lean`](Papers/arxiv_2610_18555/ConcentrationLemmas.lean) |
| Lemma 8 (`lem:freedman`) | `freedman_martingale_max_bound` | [`ConcentrationLemmas.lean`](Papers/arxiv_2610_18555/ConcentrationLemmas.lean) |
| Theorem 2 (`thm:nonsmooth`) | `prox_clipped_sgd_nonsmooth_convergence` | [`ProximalConvergence.lean`](Papers/arxiv_2610_18555/ProximalConvergence.lean) |
| Lemma 9 (`lem:composite-anchor`) | `geometric_median_anchor_concentration` | [`ProximalConvergence.lean`](Papers/arxiv_2610_18555/ProximalConvergence.lean) |
| Theorem 3 (`thm:composite`) | `shifted_prox_clipped_sgd_composite_convergence` | [`CompositeConvergence.lean`](Papers/arxiv_2610_18555/CompositeConvergence.lean) |
| Proposition 1 (`prop:lower`) | `smooth_oracle_lower_bound` | [`LowerBounds.lean`](Papers/arxiv_2610_18555/LowerBounds.lean) |
| Proposition 2 (`prop:nonsmoothlower`) | `nonsmooth_composite_oracle_lower_bound` | [`LowerBounds.lean`](Papers/arxiv_2610_18555/LowerBounds.lean) |
| Proposition 3 (`prop:corruptlower`) | `corrupted_smooth_oracle_lower_bound` | [`LowerBounds.lean`](Papers/arxiv_2610_18555/LowerBounds.lean) |
| Corollary 1 (`cor:budget`) | `corrupted_clipped_sgd_budget_convergence` | [`SmoothConvergence.lean`](Papers/arxiv_2610_18555/SmoothConvergence.lean) |
| Theorem 4 (`thm:corrupt`) | `corrupted_clipped_sgd_convergence` | [`SmoothConvergence.lean`](Papers/arxiv_2610_18555/SmoothConvergence.lean) |
| Theorem 1 (`thm:main`) | `clipped_sgd_convergence` | [`SmoothConvergence.lean`](Papers/arxiv_2610_18555/SmoothConvergence.lean) |

## Intended-Domain Non-Vacuity

[`NonVacuity.lean`](Papers/arxiv_2610_18555/NonVacuity.lean) instantiates the standing and local hypotheses of every stochastic upper and lower bound on nontrivial concrete spaces (`EuclideanSpace ℝ (Fin 2)` with symmetric Bernoulli noise, indicator regularizer on `closedBall 0 2`, nonsmooth norm objective `‖x‖`, active causal corruption `q = 1`, and a `Bernoulli(1/2)` randomized query algorithm):

- `smooth_convergence_nonvacuous` (Theorem 1)
- `corrupted_convergence_nonvacuous` (Theorem 4 and Corollary 1)
- `nonsmooth_convergence_nonvacuous` (Theorem 2)
- `composite_convergence_nonvacuous` (Lemma 9 and Theorem 3)
- `lower_bounds_nonvacuous` (Propositions 1–3)

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2610_18555'
lake exe axioms --module 'Papers.arxiv_2610_18555'
```
