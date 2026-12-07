# Sharp Stationary Gaussian Approximation for Constant-Stepsize SGD (`arXiv:2609.39144v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Junghoon Seo, *Sharp Stationary Gaussian Approximation for
Constant-Stepsize SGD* (`arXiv:2609.39144v2`, compiled source `main.tex`).

**Formalization scope**: Every compiled definition, standing assumption, technical lemma,
proposition, main upper-bound theorem (`thm_main`), matching lower-bound theorem (`thm_lower`,
`thm_lower_exists`), and non-vacuity witness is formalized inside
`namespace Papers.arxiv_2609_39144` on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers,
with zero `sorry`s and all proofs verified strictly under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Sharp Stationary Gaussian Approximation for Constant-Stepsize SGD*
- **Author(s)**: Junghoon Seo
- **Copyright**: Copyright © 2026 Junghoon Seo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.39144 (`arXiv:2609.39144v2`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalized Results & Source Map

| Source Label (`main.tex`) | Mathematical Statement | Lean Declaration(s) | Module |
| :--- | :--- | :--- | :--- |
| `\eqref{eq:f-ass}`–`\eqref{eq:lyapunov}` | Objective convexity/smoothness, Markovian noise assumptions, long-run covariance `Σ_M`, Lyapunov target `γ = 𝒩(0, Σ)`, kernels `P_α`, `wOne`, `wJoint` | `ObjectiveAssumptions`, `MarkovNoiseAssumptions`, `sigmaM`, `targetSigma`, `targetGaussian`, `jointSgdKernel`, `unscaledSgdKernel`, `wOne`, `wJoint` | `Setup.lean`, `Metrics.lean` |
| `thm:main` (L139–162) | Uniform `α_⋆ > 0`, `C ≥ 0`, unique stationary law `Π_α`, `Z`-marginal `π`, `W_1(Law((X_α - x_⋆)/√α), 𝒩(0, Σ)) ≤ C √α`, `W_1(Law(X_α), 𝒩(x_⋆, α Σ)) ≤ C α` | `thm_main`, `unscaledInvariantLaw_wOne_le`, `wJoint_pullbackJointLaw_targetGaussian_le`, `nonvacuous_thm_main` | `MainTheorem.lean` |
| `thm:lower` (L164–174) | Matching `Ω(√α)` lower bound via 4-state Rademacher Markov noise, symmetric marginal, vanishing nonzero-lag covariance, mixed 3rd moment `-9/4`, independent comparator | `thm_lower`, `thm_lower_exists`, `wOne_unscaledInvariantLaw_ge` | `LowerBound.lean` |
| `prop:block-defect` (L198–205) | Fixed-horizon `n = ⌈T/α⌉` block Gaussian approximation `W_1(Law(Y_n), γ) ≤ C_T √α` | `prop_block_defect`, `wOne_jointSgdKernel_pow_map_fst_le`, `blockApproxCov_sub_targetSigma`, `wOne_blockApproxCov_targetSigma_le` | `BlockApproximation.lean` |
| `prop:block-contract` (L216–224) | Geometric contraction of `(P_α)^n` in `W_{d_{α,κ}}` | `prop_block_contract`, `wJoint_comp_jointSgdKernel_pow_le`, `wJoint_jointSgdKernel_pow_point_le` | `JointContraction.lean` |
| `lem:poisson` (L228–254) | Noise corrector `V`, martingale difference `D_{k+1}`, conditional covariance `𝒞`, covariance corrector `W` | `noiseCorrector`, `martingaleDiff`, `condCovMatrix`, `covCorrector`, `noiseCorrector_sub_kernel_eq`, `covCorrector_sub_kernel_eq`, `integral_condCovMatrix_eq_sigmaM` | `UniformErgodicity.lean` |
| `lem:mixing-decay` (L577–585) | Exponential total-variation decay of centered observables | `abs_integral_sub_le_mul_tvDist`, `norm_kernelPow_integral_le` | `UniformErgodicity.lean` |
| `lem:uniform-coupling` (L612–627) | Measurable pathwise coalescent coupling with geometric tail bound | `coalescentCouplingKernel`, `coalescenceTime`, `exists_coalescentCoupling` | `CoalescentCoupling.lean` |
| Appendix C covariance (L661–685) | Absolute nuclear-norm summability of lag covariances `Γ_ℓ` | `summable_nuclearNorm_GammaLag`, `cGamma_le`, `sigmaM_eq_tsum_symm` | `UniformErgodicity.lean` |
| Appendix D.1–D.2 (L794–904) | Drift linearization, block moment bounds, weighted martingale–coboundary decomposition | `linearStepMatrix`, `linearPath`, `integral_norm_linearPath_sq_le`, `integral_norm_scaledPath_sub_linearPath_le`, `linearPath_eq_martingaleSum_add_coboundaryRem`, `norm_coboundaryRem_le` | `BlockLinearization.lean` |
| Appendix D.3–D.5 (L905–1065) | Gaussian-smoothed Lindeberg replacement and covariance telescoping | `wOne_martingaleSum_multivariateGaussian_le`, `wOne_martingaleSum_gaussianSum_le` | `BlockLindeberg*.lean` |
| Appendix E.2 (L1190–1244) | Kolmogorov two-sided chain, pullback construction `ϖ_α`, support, and uniqueness of `Π_α` | `twoSidedChainLaw`, `pullbackJointLaw`, `existsUnique_invariant_jointSgdKernel`, `unscaledInvariantLaw`, `existsUnique_invariant_unscaledSgdKernel` | `InvariantMeasure.lean` |
| Appendix F (`lem:gaussian-cov`, Gaussian convolution bounds, L1280–1396) | Derivative/Taylor bounds for Gaussian convolution and covariance perturbation `W_1` bound | `gaussianSmoothTarget`, `opNorm_hessianMatrix_gaussianSmoothTarget_le`, `opNorm_hessianMatrix_gaussianSmoothTarget_sub_le`, `abs_taylor_gaussianSmoothTarget_le`, `wOne_multivariateGaussian_le` | `GaussianSmoothing.lean`, `GaussianSmoothingBounds.lean`, `GaussianCov.lean` |
| Appendix G (`lem:lower-cf-recursion`, L1398–1845) | 4-state Rademacher Markov chain, exact moments, CF recursion, and `E[sin(Y_α)]` expansion | `quadObj`, `rademacherPairKernel`, `rademacherPairPi`, `rademacherXi`, `radSeqLaw`, `indepLaw`, `lem_lower_cf_recursion`, `integral_sin_lowerScaledVar_sub_le` | `LowerBoundModel.lean`, `LowerBoundCF.lean` |

## Module Inventory

- `Papers/arxiv_2609_39144.lean`: Umbrella export importing all 20 modules below.
- `Papers/arxiv_2609_39144/Setup.lean`: Standing assumptions `\eqref{eq:f-ass}`–`\eqref{eq:xi-ass}`, `Σ_M`, Lyapunov target `Σ` and `γ`, kernels `jointSgdKernel` / `unscaledSgdKernel`, and metrics `wOne` / `wJoint`.
- `Papers/arxiv_2609_39144/Metrics.lean`: Kantorovich–Rubinstein bridges, weak duality, scaling, and law-separation lemmas.
- `Papers/arxiv_2609_39144/UniformErgodicity.lean`: Mixing decay (`lem:mixing-decay`), covariance summability, and Poisson equations (`lem:poisson`).
- `Papers/arxiv_2609_39144/CoalescentCoupling.lean`: Geometric coalescent coupling on path space (`lem:uniform-coupling`).
- `Papers/arxiv_2609_39144/GaussianCov.lean`: Centered Gaussian covariance perturbation (`lem:gaussian-cov`).
- `Papers/arxiv_2609_39144/GaussianSmoothing.lean`: Gaussian convolution smoothness and integration-by-parts identities.
- `Papers/arxiv_2609_39144/GaussianSmoothingBounds.lean`: Quantitative second/third-derivative and Taylor bounds (`\eqref{eq:a2}`, `\eqref{eq:a3}`, `\eqref{eq:taylor-psi}`).
- `Papers/arxiv_2609_39144/BlockLinearization.lean`: Drift linearization, block moment bounds, and weighted coboundary decomposition.
- `Papers/arxiv_2609_39144/JointContraction.lean`: Joint block contraction in `wJoint` (`prop:block-contract`).
- `Papers/arxiv_2609_39144/InvariantMeasure.lean`: Two-sided stationary chain, pullback invariant law `ϖ_α`, support, and uniqueness of `Π_α`.
- `Papers/arxiv_2609_39144/BlockLindebergWeights.lean`: Weight and smoothed Gaussian covariance bounds for Lindeberg interpolation.
- `Papers/arxiv_2609_39144/BlockLindebergSetup.lean`: Initial Gaussian covariance and interpolated test function setup.
- `Papers/arxiv_2609_39144/BlockLindebergConditional.lean`: Conditional kernel expectations for martingale-difference and Gaussian steps.
- `Papers/arxiv_2609_39144/BlockLindebergSteps.lean`: One-step second-order Lindeberg comparison estimates.
- `Papers/arxiv_2609_39144/BlockLindeberg.lean`: Lindeberg telescoping and predictable covariance correction (`eq:mart-gauss-main`).
- `Papers/arxiv_2609_39144/BlockApproximation.lean`: Block covariance identity and one-block Gaussian approximation (`prop:block-defect`).
- `Papers/arxiv_2609_39144/MainTheorem.lean`: Stationary transfer, Theorem `thm:main`, and joint non-vacuity witness `nonvacuous_thm_main`.
- `Papers/arxiv_2609_39144/LowerBoundModel.lean`: Scalar 4-state Rademacher Markovian SGD model, moments, and independent comparator.
- `Papers/arxiv_2609_39144/LowerBoundCF.lean`: Two-state characteristic-function recursion (`lem:lower-cf-recursion`).
- `Papers/arxiv_2609_39144/LowerBound.lean`: Matching `Ω(√α)` Wasserstein-1 lower bound (`thm_lower`, `thm_lower_exists`).

## Formalization Notes

None. See [Formalization Notes](#formalization-notes).

Formalized source: Junghoon Seo, *Sharp Stationary Gaussian Approximation for Constant-Stepsize SGD*, `arXiv:2609.39144v2` (`main.tex`).
