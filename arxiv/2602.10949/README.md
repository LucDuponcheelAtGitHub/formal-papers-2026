# Optimal Initialization in Depth: Lyapunov Initialization and Limit Theorems for Deep Leaky ReLU Networks

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Constantin Kogler, Tassilo Schwarz, and Samuel Kittle, *Optimal Initialization in Depth: Lyapunov Initialization and Limit Theorems for Deep Leaky ReLU Networks* (`arXiv:2602.10949v2`).

## Source & Attribution

- **Title**: *Optimal Initialization in Depth: Lyapunov Initialization and Limit Theorems for Deep Leaky ReLU Networks*
- **Author(s)**: Constantin Kogler, Tassilo Schwarz, Samuel Kittle
- **Copyright**: Copyright © 2026 Constantin Kogler, Tassilo Schwarz, Samuel Kittle (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.10949 (`arXiv:2602.10949v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This formalization covers all mathematical definitions, assumptions, lemmas, propositions, and theorems in `arXiv:2602.10949v2` (`main.tex`, `LLNandCLTProof.tex`, `He_failure.tex`, and the appendix calculations in `LyapunovExp_Calc.tex`), targeting standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Limit Theorems for Deep Leaky ReLU Networks**: Almost-sure and uniform $L^1$ Law of Large Numbers (`ExplicitLeakyReLULLN`) and Central Limit Theorem (`ExplicitLeakyReLUCLT`) for $\log \|X_\ell\|$ for all dimensions $d \ge 1$ under both entrywise density assumptions (`MeasureAssumptions`) and scaled-orthogonal density assumptions (`SecondMeasureAssumptions`), together with the counterexamples for ReLU Gaussian and positive-uniform weights (`Lemma:LLNCounterexample`).
- **Exact Lyapunov Exponent Formulas**: Exact integral representations $I(d, \alpha)$ (`lyapunovIntegral`), Gaussian formula $\log \sigma + I(d, \alpha)$ (`LyapunovGaussianFormula`), scaled-orthogonal formula $\log \eta + I(d, \alpha) - I(d, 1)$ (`LyapunovOrthogonalFormula`), and critical initialization radii $\sigma_{\mathrm{crit}}$ and $\eta_{\mathrm{crit}}$.
- **High-Width Asymptotic Expansions**: Second-order large-$d$ expansions of $I(d, \alpha)$, $\lambda_{\mu_\sigma, \phi}$, and $\lambda_{m_{\eta \cdot \mathrm{O}(d)}, \phi}$ up to $O_\alpha(d^{-2})$ (`AsymptoticExpansion`), together with the $O_\alpha(d^{-1})$ scaling and limit of He and orthogonal initializations.
- **Second-Moment Recurrences & Abstract Cocycle Foundations**: Exact second-moment recurrences for general i.i.d. symmetric weights (`integral_sq_norm_networkActivation_iidSymmetric`), i.i.d. Gaussian / He initialization (`integral_sq_norm_networkActivation_iidGaussian`, `integral_sq_norm_networkActivation_heInit`), and scaled orthogonal Haar / orthogonal initialization (`integral_sq_norm_networkActivation_scaledOrthogonalHaar`, `integral_sq_norm_networkActivation_orthoInit`) from `He_failure.tex:45-58`; topological-semigroup additive cocycle LLN/CLT (`CocycleGeneralResult`, `CLTCocycleGeneral`), linear matrix LLN (`StandardMatrixLLN`, `StandardLLNUniqueStat`), positively homogeneous LLN (`PositivelyHomLLN`, `UniqueStatLeakyReLULLN`), multi-step Doeblin minorization on ray space `RaySpace d` (`UniquenessofStationaryMeasure`, `DoeblinTheorem`), and logarithmic moment finiteness (`FinitenessofMoment`).
- **Sharpness & Non-Vacuity Witnesses**: Unconditional $d = 1$ and $d = 2$ non-vacuity witnesses for Assumptions `MeasureAssumptions` and `SecondMeasureAssumptions` (`SphericalStationary.lean`, `ExplicitLimitTheorems.lean`), alongside explicit sharpness witnesses proving optimality of the linear singular-value bound exponent, the $|\alpha| \neq 1$ orthogonal CLT strict-positivity condition, the $1/(4d)$ asymptotic coefficients, and the $0 < \alpha$ sign condition in `Lemma:LLNCounterexample`.
- **Scope**: Empirical experiment figures, hyperparameter discussions, and numerical lookup tables (`\label{section:Experiments}` at `main.tex:522-600`, `\label{section:FailureCLT}` at `He_failure.tex:1-44`, `He_failure.tex:81-378`, and `\label{section:lookuptables}` at `LyapunovExp_Calc.tex:452-611`) are non-formal empirical/numerical material outside the formal theorem statements. Note that `main.tex:653` uses a case-mismatched `\input{Lyapunovexp_Calc}` for `LyapunovExp_Calc.tex`, whose mathematical proofs (`LyapunovExp_Calc.tex:1-446`) are nonetheless formalized in full.

## Modules

### Paper Modules (`Papers.arxiv_2602_10949.*`)

- `Papers/arxiv_2602_10949.lean`: Root export module importing all submodules below.
- `Papers/arxiv_2602_10949/Defs.lean`: Deep network trajectories `networkActivation`, entrywise and scaled-orthogonal measure assumptions (`EntryDensityAssumptions`, `OrthogonalDensityAssumptions`, `orthogonalDensityAssumptions_iff_subtypeDensity`), Haar/Radon–Nikodym formulations (`IsLeftHaarMeasure`, `IsHaarAbsolutelyContinuous`, `radonNikodym_haar_ennreal`, `radonNikodym_haar_integrable`), positively homogeneous maps `PosHomMap`, ray space `RaySpace`, cocycle `homCocycle`, integral `lyapunovIntegral`, `heStdDev`, `asymptoticConst`, `sigmaCrit`, `etaCrit`.
- `Papers/arxiv_2602_10949/GaussianIntegral.lean`: Frullani integral representation and Gaussian single-step log-norm evaluations (`integral_log_norm_applyActivation_leakyReLU_eq`, `integral_log_norm_matAct_eq`).
- `Papers/arxiv_2602_10949/AsymptoticExpansionHelpers.lean`: Analytic moment/Laplace remainder bounds supporting the large-$d$ expansion.
- `Papers/arxiv_2602_10949/AsymptoticExpansion.lean`: Large-$d$ asymptotic expansions (`lyapunovIntegral_asymptotic`, `lyapunovGaussian_asymptotic`, `lyapunovOrthogonal_asymptotic`, `heLyapunov_isBigO_inv`, `heLyapunov_tendsto_zero`, `lyapunovOrthogonal_tendsto`) and coefficient sharpness witnesses.
- `Papers/arxiv_2602_10949/Moments.lean`: Smallest singular value tail bound (`smallestSingularValue_linear_bound` and `not_smallestSingularValue_pow_d_bound`) and finiteness of all $k$-th logarithmic moments (`integrable_abs_log_matrixNormMax_pow_of_entryDensity`, `integrable_abs_log_matrixNormMax_pow_of_orthogonalDensity`).
- `Papers/arxiv_2602_10949/SphericalStationary.lean`: Continuous `GL_d(ℝ)` action on `RaySpace d` (`genLeakyReLUSMul`), Doeblin uniform ergodicity theorem (`doeblin_uniform_ergodicity_iff`), and unconditional `d = 1` and `d = 2` non-vacuity witnesses (`witness_entryDensityAssumptions_one_uniform_half`, `witness_orthogonalDensityAssumptions_one`, `witness_entryDensityAssumptions_two`, `witness_orthogonalDensityAssumptions_two`).
- `Papers/arxiv_2602_10949/SphericalDoeblinHelpers.lean`: One-step global and local linear minorizations on `USphere[d]` (`d ≥ 1`) under both `0`-centered entrywise density and global orthogonal density assumptions.
- `Papers/arxiv_2602_10949/SphericalDoeblin.lean`: Multi-step Doeblin minorization and unique spherical stationary probability measure with exponential total-variation convergence for all dimensions $d \ge 1$.
- `Papers/arxiv_2602_10949/SphericalCLTSupport.lean`: Support non-coboundary witnesses guaranteeing strict CLT variance positivity for all $d \ge 1$ (`exists_ne_support_of_entryDensity`, `exists_ne_support_of_orthogonalDensity`).
- `Papers/arxiv_2602_10949/LimitTheoremsCore.lean`: Topological-semigroup additive cocycle LLN/CLT (`CocycleGeneralResult`, `CLTCocycleGeneral`), linear matrix walk LLN, positively homogeneous LLN, `GeneralCLT`, and linear-orthogonal zero-variance sharpness witness.
- `Papers/arxiv_2602_10949/LyapunovFormulas.lean`: Unique stationary measure `leakyUniformRayMeasure`, exact Gaussian and orthogonal Lyapunov exponent formulas (`LyapunovGaussianFormula`, `LyapunovOrthogonalFormula`), and critical radius identities.
- `Papers/arxiv_2602_10949/HeSecondMoment.lean`: Layer-wise second-moment recurrences for i.i.d. symmetric, Gaussian/He, and scaled orthogonal Haar / orthogonal initializations (`integral_sq_norm_networkActivation_iidSymmetric`, `integral_sq_norm_networkActivation_iidGaussian`, `integral_sq_norm_networkActivation_heInit`, `integral_sq_norm_networkActivation_scaledOrthogonalHaar`, `integral_sq_norm_networkActivation_orthoInit`).
- `Papers/arxiv_2602_10949/ExplicitLimitTheorems.lean`: Main explicit limit theorems (`ExplicitLeakyReLULLN`, `ExplicitLeakyReLUCLT` for all $d \ge 1$), LLN counterexamples (`Lemma:LLNCounterexample`), `d = 1` / `d = 2` non-vacuity witnesses, and sharpness witnesses.

### Reusable Library Foundations (`PaperLib/Probability/RandomWalk/`)

- `PaperLib/Probability/RandomWalk/AdditiveCocycle.lean`: Topological monoid actions, Doeblin minorization, Poisson equation solutions, and coboundary shifts.
- `PaperLib/Probability/RandomWalk/CocycleLimitTheorems.lean`: Breiman ergodic theorem and cocycle LLN (a.e. and uniform $L^1$).
- `PaperLib/Probability/RandomWalk/CocycleCLT.lean`: Cocycle central limit theorem and variance positivity criterion.
- `PaperLib/Probability/RandomWalk/ProjectiveCocycle.lean`: Projective norm cocycle on $\mathbb{P}(\mathbb{R}^d)$ and integrability.
- `PaperLib/Probability/RandomWalk/ProjectiveStationary.lean`: Unique projective stationary measure for absolutely continuous $\mathrm{GL}_d(\mathbb{R})$ laws.

## Theorem Mapping

| Source Label / Location | Lean Declaration(s) |
| --- | --- |
| `\label{MeasureAssumptions}` (`main.tex:266`) | `EntryDensityAssumptions` (`Defs.lean`) |
| `\label{SecondMeasureAssumptions}` (`main.tex:296`) | `OrthogonalDensityAssumptions` (`Defs.lean`) |
| `\label{ExplicitLeakyReLULLN,EqNormLLN}` (`main.tex:303,307`) | `ExplicitLeakyReLULLN`, `ExplicitLeakyReLULLN_gen_of_*` (`ExplicitLimitTheorems.lean`) |
| `\label{ExplicitLeakyReLUCLT}` (`main.tex:316`) | `ExplicitLeakyReLUCLT_of_entryDensity`, `ExplicitLeakyReLUCLT_of_orthogonalDensity`, `ExplicitLeakyReLUCLT_nonneg_variance` (`ExplicitLimitTheorems.lean`) |
| `\label{Lemma:LLNCounterexample}` (`main.tex:324`, `LLNandCLTProof.tex:694`) | `LLNCounterexample_relu_gaussian`, `LLNCounterexample_uniform_pos`, `LLNCounterexample_uniform_pos_pointwise` (`ExplicitLimitTheorems.lean`) |
| `\label{LyapunovGaussianFormula}` (`main.tex:336`) | `LyapunovGaussianFormula`, `GeneralLyapunovGaussianFormula`, `lyapunovGaussian_sigmaCrit_eq_zero` (`LyapunovFormulas.lean`) |
| `\label{LyapunovOrthogonalFormula}` (`main.tex:346`) | `LyapunovOrthogonalFormula`, `GeneralLyapunovOrthogonalFormula`, `lyapunovOrthogonal_etaCrit_eq_zero` (`LyapunovFormulas.lean`) |
| `\label{AsymptoticExpansion}` (`main.tex:409`) | `lyapunovIntegral_asymptotic`, `lyapunovGaussian_asymptotic`, `lyapunovOrthogonal_asymptotic`, `heLyapunov_isBigO_inv`, `heLyapunov_tendsto_zero`, `lyapunovOrthogonal_tendsto` (`AsymptoticExpansion.lean`) |
| `\label{HaarDefinition,HaarTheorem}` (`LLNandCLTProof.tex:13,26`) | `IsLeftHaarMeasure`, `haar_exists_unique_and_compact_iff` (`Defs.lean`) |
| `\label{TopGpACDefinition,RadonNikodym}` (`LLNandCLTProof.tex:36,42`) | `IsHaarAbsolutelyContinuous`, `radonNikodym_haar_ennreal`, `radonNikodym_haar_integrable` (`Defs.lean`) |
| `\label{CocycleGeneralResult}` (`LLNandCLTProof.tex:121`) | `CocycleGeneralResult` (`LimitTheoremsCore.lean`) |
| `\label{StandardMatrixLLN,StandardLLNUniqueStat}` (`LLNandCLTProof.tex:140,160`) | `StandardMatrixLLN`, `StandardLLNUniqueStat`, `StandardLLNUniqueStat_mat` (`LimitTheoremsCore.lean`) |
| `\label{CLTCocycleGeneral}` (`LLNandCLTProof.tex:177`) | `CLTCocycleGeneral` (`LimitTheoremsCore.lean`) |
| `\label{PositivelyHomLLN,lemma:finmom}` (`LLNandCLTProof.tex:219,243`) | `PositivelyHomLLN`, `integrable_cocycleSupNorm_pow_genLeakyReLU` (`LimitTheoremsCore.lean`, `Moments.lean`) |
| `\label{UniqueStatLeakyReLULLN}` (`LLNandCLTProof.tex:261`) | `UniqueStatLeakyReLULLN`, `UniqueStatLeakyReLULLN_mat` (`LimitTheoremsCore.lean`) |
| `\label{UniquenessofStationaryMeasure}` (`LLNandCLTProof.tex:300`) | `existsUnique_stationary_and_exp_tvDist_of_entryDensity`, `existsUnique_stationary_and_exp_tvDist_of_orthogonalDensity` (`SphericalDoeblin.lean`) |
| `\label{DoeblinTheorem}` (`LLNandCLTProof.tex:315`) | `doeblin_uniform_ergodicity_iff` (`SphericalStationary.lean`) |
| `\label{FinitenessofMoment}` (`LLNandCLTProof.tex:430`) | `integrable_abs_log_matrixNormMax_pow_of_entryDensity`, `integrable_abs_log_matrixNormMax_pow_of_orthogonalDensity` (`Moments.lean`) |
| `\label{lemma:singularity}` (`LLNandCLTProof.tex:442`) | `smallestSingularValue_linear_bound` (`Moments.lean`) |
| `\label{GeneralCLT,LemmaGeneralCLT}` (`LLNandCLTProof.tex:610,624`) | `GeneralCLT`, `GeneralCLT_mat`, `LemmaGeneralCLT`, `GeneralCLT_variance_pos_of_exists_ne` (`LimitTheoremsCore.lean`) |
| `\label{SphericalStatMeasure,SphericalStatLemma}` (`LyapunovExp_Calc.tex:35,46`) | `cocycleLyapunovExponent_iidGaussianMatrixMeasure_eq_integral`, `cocycleLyapunovExponent_scaledOrthogonalHaar_eq_integral`, `map_mul_right_iidGaussianMatrixMeasure`, `map_mul_right_scaledOrthogonalHaar` (`LyapunovFormulas.lean`) |
| `\label{lem:lyapunov-exponent-analytic,lem:mgf,Frullani}` (`LyapunovExp_Calc.tex:105,109,131`) | `integral_log_norm_applyActivation_genLeakyReLU_eq`, `integral_exp_mul_sq_genLeakyReLU`, `frullani_log_eq` (`GaussianIntegral.lean`) |
| `\label{MainIdalphbound,AsymptoticExpansionFirstLemma,AsymptoticExpansionSecondLemma}` (`LyapunovExp_Calc.tex:185,230,272`) | `lyapunovIntegral_asymptotic`, `chiSqDiff_tail_bound`, `chiSqDiff_moment_asymptotics` (`AsymptoticExpansion.lean`, `AsymptoticExpansionHelpers.lean`) |
| Second-moment recurrences (`He_failure.tex:47-58`) | `integral_sq_norm_networkActivation_iidSymmetric`, `integral_sq_norm_networkActivation_iidGaussian`, `integral_sq_norm_networkActivation_heInit`, `integral_sq_norm_networkActivation_scaledOrthogonalHaar`, `integral_sq_norm_networkActivation_orthoInit` (`HeSecondMoment.lean`) |

## Formalization Notes

The note below documents the single standing hypothesis refinement required for a compiled claim in `arXiv:2602.10949v2`, backed by an explicit counterexample and repaired proofs under standard Lean axioms:

1. **Radon-Nikodym integrability requires finite $\mu$ (`\label{RadonNikodym}`, `LLNandCLTProof.tex:42`, `arXiv:2602.10949v2`)**: The claim that $\mu \ll m_G$ yields an $m_G$-integrable density $p \in L^1(m_G)$ fails if $\mu$ is infinite (for instance $\mu = m_G$ on the non-compact group $G = \mathbb{R}^\times$, proved in `not_radonNikodym_haar_integrable_infinite` in `Defs.lean`). The `ℝ`-valued $L^1$ equivalence `radonNikodym_haar_integrable` is formalized for finite $\mu$ (`[IsFiniteMeasure μ]`), while `radonNikodym_haar_ennreal` gives the general $\mathbb{R}_{\ge 0}^\infty$-valued density for $\sigma$-finite measures.
