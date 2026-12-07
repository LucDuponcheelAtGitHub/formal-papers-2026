# Formalization of *A modified Euler-Maruyama method to simulate a one-dimensional sticky diffusion*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Reference source: Chenqi Jiang and Miranda Holmes-Cerfon, *"A modified Euler-Maruyama method to simulate a one-dimensional sticky diffusion"*, `arXiv:2606.27259v1` (`main.tex`).

### Statement Adjustment

#### 1. Extraneous factor `1/2` in the boundary hypothesis of Lemma 3.2

- **Compiled location**: Section 3.2, Lemma 3.2 (`main.tex:574-582`).
- **Note**: The statement of Lemma 3.2 writes the sticky boundary condition as
  `(1/2) ∂_x u(t, 0) = κ ∂_{xx} u(t, 0)` and concludes that for `x ∈ Ω_b = [0, √(3h)]` there exist
  `y_x, z_x ∈ [0, x]` such that
  `∂_x u(t, x) = (κ + x) ∂_{xx} u(t, x) - κ x u^{(3)}(t, y_x) - (x^2 / 2) u^{(3)}(t, z_x)`.
  With the factor `1/2` present on the left-hand side, the identity does not hold (even at `x = 0`), whereas the SBM backward equation Eq. (3.13) (`main.tex:641-645`) and the Taylor calculation Eq. (3.6) immediately preceding Lemma 3.2 (`main.tex:526-534`) impose `∂_x u(t, 0) = κ ∂_{xx} u(t, 0)`.
- **Counterexample in Lean**: `Papers.arxiv_2606_27259.lemma_sticky_bc_at_x_verbatim_counterexample` (`Papers/arxiv_2606_27259/SbmScheme.lean`) constructs the smooth polynomial `u(t, x) = x^2 + 4 κ x` at `κ = 1, h = 1, t = 0, x = 0`, which satisfies `(1/2) ∂_x u(0, 0) = 2 = κ ∂_{xx} u(0, 0)` while `∂_x u(0, 0) = 4 ≠ 2 = (κ + 0) ∂_{xx} u(0, 0)`.
- **Formalized statement**: `Papers.arxiv_2606_27259.lemma_sticky_bc_at_x` (`Papers/arxiv_2606_27259/SbmScheme.lean`) proves the displayed identity under the intended sticky boundary condition `∂_x u(t, 0) = κ ∂_{xx} u(t, 0)` of Eq. (3.13).

### Minor Typographical and Convention Notes

The following minor typographical details in `arXiv:2606.27259v1` do not affect the validity of the stated results:

- **Constant name in Lemma 4.7 (`main.tex:2066-2070`)**: The text introduces constants `C, δ > 0` and writes `S_1` in the displayed inequality `0 ≤ λ(x) ≤ S_1 (x / √h + √h)`. Both symbols denote the same uniform constant (`lemma_UB_lambda_diffusion` in `Papers/arxiv_2606_27259/GeneralScheme.lean`).
- **Factor `s` in intermediate display of Appendix A.1 (`main.tex:2521`)**: In Case 2 of the one-step barrier estimate, the numerator of `P e^{w(x)}` prints `3√(3h) - 2sx + 2 - ...`, omitting the factor `s` on `3√(3h)`, which is restored two displays later (`main.tex:2541`) as `3√(3h)s`; the resulting estimate (`sbmBarrier_oneStep_le` in `Papers/arxiv_2606_27259/SbmGlobal.lean`) holds as stated.
- **Hypothesis generality in Situation 2 local error (Theorem 4.16, `main.tex:2227-2235`)**: The informal theorem repeats the non-resonance assumption `b(0) ≠ σ^2(0) / (2κ)` from Situation 1, which is unused on the reflection strip `Ω_r`; `thm_local_err_cont_scheme_diffusion_ring` (`Papers/arxiv_2606_27259/GeneralLocalError.lean`) establishes the estimate without that hypothesis.
- **Boundary cutoff scale in Lemma 4.4 (`lemma_key_diffusion_general`, `main.tex:1865-1869` & Supplement lines 3932-4494, cutoff `R > 1` at lines 3951-3959)**: The formalization chooses the cutoff scale `R = r₀ / 5 > 0` inside `[0, r₀]`, avoiding any implicit assumption on the size of `r₀`.

## Source & Attribution

- **Title**: *A modified Euler-Maruyama method to simulate a one-dimensional sticky diffusion*
- **Author(s)**: Chenqi Jiang, Miranda Holmes-Cerfon
- **Copyright**: Copyright © 2026 Chenqi Jiang, Miranda Holmes-Cerfon (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.27259 (`arXiv:2606.27259v1`, submitted 2026-06-25); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This directory formalizes Chenqi Jiang and Miranda Holmes-Cerfon, *"A modified Euler-Maruyama method to simulate a one-dimensional sticky diffusion"* (`arXiv:2606.27259v1`, `main.tex`) in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero custom axioms, and zero open-conjecture hypotheses. All declarations live inside `namespace Papers.arxiv_2606_27259`.

Every analytical proposition, definition, algorithm, assumption, lemma, theorem, corollary, and mathematical remark in Sections 2–4 and the Supplement (Appendix A.1–A.2) of `arXiv:2606.27259v1` is proved from the underlying definitions on canonical stochastic-calculus, Markov-chain, measure-theoretic, and Feller-semigroup carriers:

- **Sticky diffusion SDE and PDE duality (Section 2)**: Itô-process formulation (`IsStickyDiffusion`), backward Kolmogorov PDE (`IsBackwardPDESolution`), Hestenes `C²` extension (`hestenesExt`), weak stationarity, probability conservation, forward-backward equivalence, and the Feynman-Kac representation (`prop_backward_feynman_kac`), accompanied by positive and negative witnesses on canonical Wiener space (`stdWienerInfinitePi`).
- **Sticky Brownian motion scheme (Section 3 & Appendix A.1)**: Algorithm 1 realized as a genuine Markov kernel (`sbmKernel`) and `TauCeti.Probability.randomizedChain` (`hasLaw_sbmAlgorithm`), jump-probability bounds (`lemma_bound_on_lambda_SBM`), boundary-layer moments and cancellation (`lem_moments`), `O(h^{3/2})` / `O(h^2)` local error (`thm_local_err_cont_scheme`), semigroup generation and backward PDE regularity on `[0, L]` (`exists_contractionSemigroup_sbmCompactOperator` / `exists_semigroup_wentzellHalfLaplacian_of_nonneg` for `βL ≥ 0`, unrestricted `βL, γL ∈ ℝ` generation `exists_semigroup_wentzellHalfLaplacian`, `prop_sufficient_condition_compact_reflecting`, `remark_wentzell_extension_compact`), discrete backward comparison (`lem_V`), `O(1)` boundary-layer occupation bound (`lemma_key`), and order-`1` global weak convergence (`thm_global_err_cont_scheme`, `thm_global_err_cont_scheme_stickyDiffusion`).
- **General 1D sticky diffusion scheme (Section 4 & Appendix A.2)**: Algorithm 2 (`diffusionKernel`, `hasLaw_diffusionAlgorithm`), local coefficient regularity and linear growth assumptions (`AssumpLocalCoeffReg`, `AssumpLinearGrowth`), localization and jump-probability bounds (`lemma_bound_on_drift_diffusion`, `lemma_bound_on_lambda_diffusion`, `lemma_UB_lambda_diffusion`), local error across all three regimes (non-resonant boundary layer `Ω_b`, negative-drift reflection strip `Ω_r`, resonant case `b(0) = σ(0)^2 / (2κ)`) and exterior `Ω_e` (`thm_local_err_cont_scheme_diffusion_general`, `corollary_local_err_diffusion`), `O(√h)` jump-probability comparison with SBM (`lemma_lambda_approx`), `O(1)` extended-layer occupation bound via `P_0` coupling and `σ(0)` rescaling (`lemma_key_diffusion_general`), uniform discrete Gronwall fourth-moment growth (`lemma_fourth_moment_bound_diffusion_scheme`), and order-`1` global weak convergence (`thm_global_err_cont_scheme_diffusion`, `thm_global_err_cont_scheme_diffusion_stickyDiffusion`), together with non-vacuity benchmark witnesses.

The empirical Monte Carlo plots (Figures 1–3 and the Section 4 sticky-diffusion simulation plot) illustrate numerical runs rather than mathematical theorems and are outside the formalization scope. See [Formalization Notes](#formalization-notes) for the statement discrepancy in Lemma 3.2, which is refuted verbatim by a compiling counterexample and proved under the paper's intended sticky boundary condition.

## Module Structure

| Module | Paper Sections | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2606_27259.lean` | Root umbrella | Re-exports all 15 submodules |
| `Papers/arxiv_2606_27259/Operators.lean` | Sec 2.1–2.3 | `generator`, `stickyBC`, `formalAdjoint`, `IsStickyDiffusion`, `IsBackwardPDESolution`, `hestenesExt` |
| `Papers/arxiv_2606_27259/ForwardBackward.lean` | Sec 2.3–2.5 | `weak_stationary_identity`, `hasDerivAt_totalProbability_eq_zero_of_solves_FP`, `adjoint_identity_iff_FP` |
| `Papers/arxiv_2606_27259/StickyDiffusion.lean` | Sec 2.2 | `prop_backward_feynman_kac`, `exists_stickyDiffusion_gbm_witness`, `exists_nontrivial_backwardPDESolution_witness` |
| `Papers/arxiv_2606_27259/SbmScheme.lean` | Sec 3.1–3.4 | `sbmLambda`, `sbmKernel`, `hasLaw_sbmAlgorithm`, `lemma_bound_on_lambda_SBM`, `lemma_sticky_bc_at_x`, `lem_moments`, `lemma_1st_mom_order`, `lemma_3rd_mom_bound`, `thm_local_err_cont_scheme`, `corollary_local_err` |
| `Papers/arxiv_2606_27259/SemigroupOperators.lean` | Sec 3.5 | `compactHalfLaplacian`, `wentzellHalfLaplacian`, `sbmCompactOperator`, `mem_resolventSet_wentzellHalfLaplacian_of_nonneg`, `exists_contractionSemigroup_wentzellHalfLaplacian`, `exists_contractionSemigroup_sbmCompactOperator` |
| `Papers/arxiv_2606_27259/WentzellComplex.lean` | Sec 3.5 | `extIccC`, `wentzellComplexHalfLaplacian`, `wentzellResolventAbscissa`, `cMu` |
| `Papers/arxiv_2606_27259/WentzellResolvent.lean` | Sec 3.5 | `isResolventAt_wentzellComplex` |
| `Papers/arxiv_2606_27259/WentzellSemigroup.lean` | Sec 3.5 | `mem_resolventSet_wentzellHalfLaplacian`, `norm_resolvent_wentzellHalfLaplacian_le`, `exists_semigroup_wentzellHalfLaplacian`, `exists_resolvent_bound_wentzellHalfLaplacian` |
| `Papers/arxiv_2606_27259/SemigroupRegularity.lean` | Sec 3.5 | `IsCompactBackwardSolution`, `prop_sufficient_condition_compact_reflecting`, `remark_wentzell_extension_compact`, `exists_nondegenerate_compact_reflecting_solution`, `exists_nondegenerate_wentzell_solution`, `exists_nondegenerate_wentzell_negative_beta_solution`, `exists_explicit_wentzell_negative_beta_solution` |
| `Papers/arxiv_2606_27259/SbmGlobal.lean` | Sec 3.3–3.4, App A.1 | `lem_V`, `sbmBarrier_oneStep_le`, `lemma_key`, `thm_global_err_cont_scheme`, `thm_global_err_cont_scheme_stickyDiffusion` |
| `Papers/arxiv_2606_27259/GeneralScheme.lean` | Sec 4.1, 4.3, 4.4, 4.6.1, App A.2 | `diffusionLambda`, `diffusionKernel`, `hasLaw_diffusionAlgorithm`, `AssumpLocalCoeffReg`, `AssumpLinearGrowth`, `lemma_bound_on_drift_diffusion`, `lemma_bound_on_lambda_diffusion`, `lemma_UB_lambda_diffusion` |
| `Papers/arxiv_2606_27259/GeneralMoments.lean` | Sec 4.6.1, App A.2 | `lemma_sticky_bc_at_x_diffusion`, `lemma_1st_mom_diffusion`, `lemma_2nd_mom_order_negative_drifted_diffusion`, `lemma_1st_2nd_mom_combination_generator_diffusion`, `lemma_1st_mom_order_negative_drifted_diffusion`, `lemma_3rd_mom_order_negative_drifted_diffusion` |
| `Papers/arxiv_2606_27259/GeneralLocalError.lean` | Sec 4.4, 4.6.1, App A.2 | `thm_local_err_cont_scheme_diffusion`, `lemma_first_mom_est_reflection_layer_diffusion`, `thm_local_err_cont_scheme_diffusion_ring`, `lemma_1st_2nd_mom_combination_generator_diffusion_special`, `thm_local_err_cont_scheme_diffusion_special`, `thm_local_err_cont_scheme_diffusion_general`, `corollary_local_err_diffusion` |
| `Papers/arxiv_2606_27259/GeneralOccupation.lean` | Sec 4.4, 4.6.2, App A.2 | `lemma_lambda_approx`, `lemma_key_diffusion_general` |
| `Papers/arxiv_2606_27259/GeneralGlobal.lean` | Sec 4.4, App A.2 | `lemma_fourth_moment_bound_diffusion_scheme`, `thm_global_err_cont_scheme_diffusion`, `thm_global_err_cont_scheme_diffusion_stickyDiffusion`, `generalGlobal_benchmark_satisfiable` |

## Building & Auditing

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2606_27259
lake exe axioms --module Papers.arxiv_2606_27259
```
