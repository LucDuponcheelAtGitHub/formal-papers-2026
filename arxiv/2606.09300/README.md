# Chirp-Induced Non-Separable Gabor Windows on $\mathbb{R}^d$ (`arXiv:2606.09300`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Lorenzo De Leonardis, Alessandro Mazzoccoli, and Pierluigi Vellucci**,
*"Chirp-Induced Non-Separable Gabor Windows on $\mathbb{R}^d$"* (`arXiv:2606.09300`).

All declarations are packaged inside `namespace Papers.arxiv_2606_09300`, proved with zero
`sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Chirp-Induced Non-Separable Gabor Windows on $\mathbb{R}^d$*
- **Author(s)**: Lorenzo De Leonardis, Alessandro Mazzoccoli, Pierluigi Vellucci
- **Copyright**: Copyright © 2026 Lorenzo De Leonardis, Alessandro Mazzoccoli, Pierluigi Vellucci (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.09300 (`arXiv:2606.09300v2`); arXiv math.FA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Formalizes all compiled definitions, lemmas, propositions, theorems, corollaries,
  and key structural remarks in `main.tex` (Sections 2–8),
  including explicit non-vacuous $C_c^\infty(\mathbb{R}^d)$ instantiations constructed via
  smooth partitions of unity (`Real.smoothTransition` and
  `Gabor.isDualGaborWindow_partitionOfUnity_symm`).

## Module Map & Source Correspondence

| Module | Paper Section(s) / Labels | Key Declarations (`Papers.arxiv_2606_09300`) |
|:--- |:--- |:--- |
| [`Papers/arxiv-2606.09300.lean`](Papers/arxiv_2606_09300/) | Umbrella export | Re-exports all six submodule libraries below |
| [`Defs.lean`](Papers/arxiv_2606_09300/Defs.lean) | §2 (`rem:operator_norm_error`, `def:separable`, `Λ_{A,B,C}`) | `gaborSystemLp`, `IsGaborBesselLp`, `IsGaborFrameLp`, `optimalGaborBesselBound`, `IsDualGaborLp`, `mixedReconstructionCLM`, `approxDualError`, `IsApproxDualGaborLp`, `canonicalDualLp`, `IsSeparable`, `shearedLattice`, `productLattice`, `shearedLatticeSubmodule`, `shearedLattice_eq_productLattice_of_mul_eq`, `shearMap`, `shearEquiv`, `shearMap_measurePreserving`, `memLp_quadraticChirpFun_mul`, `chirpLp_toLp_eq` (with `Metaplectic.chirpLp`), `finiteAnalysis`, `finiteSynthesis`, `finiteMixedOp`, `matrixFrobeniusNorm` |
| [`TensorDuals.lean`](Papers/arxiv_2606_09300/TensorDuals.lean) | §3 (`prop:tensor_duals`) | `isDualFrame_tmul`, `splitHead`, `consHead`, `fubiniSplitEquiv`, `tensorProductFun`, `memLp_tensorProductFun`, `tensorProductLp`, `timeFreqShiftLp_tensorProductLp`, `tensor_dual_gabor_lp`, `tensor_dual_gabor`, `tensor_dual_gabor_smooth_compactSupport` |
| [`ChirpTransport.lean`](Papers/arxiv_2606_09300/ChirpTransport.lean) | §4, §6 (`lem:chirp_covariance`, `prop:mixed_conjugacy`, `cor:transport_duality`, `cor:frame_operator_conjugacy`, `cor:approx_dual_transport`, `rem:neumann_series`, `thm:iteration_transport`, `cor:compact_support_iteration`) | `timeFreqShiftFun_shearMap_quadraticChirpFun`, `timeFreqShiftLp_shearMap_chirpLp`, `mixedReconstructionCLM_chirpTransport`, `isGaborFrameLp_chirpTransport_iff`, `isDualGaborLp_chirpTransport_iff`, `frameCLM_chirpTransport`, `canonicalDualLp_chirpTransport`, `approxDualError_chirpTransport`, `isApproxDualGaborLp_chirpTransport_iff`, `frameEquiv_symm_eq_tsum_neumann`, `hasSum_neumann_frameEquiv_symm`, `dualIter`, `dualIter_chirpTransport`, `isDualGaborLp_dualIter_chirpTransport`, `dualIter_closed_form`, `norm_dualIter_sub_canonicalDualLp_le`, `tendsto_dualIter_canonicalDualLp`, `tendsto_dualIter_chirpTransport_canonicalDualLp`, `hasCompactSupport_quadraticChirpFun_mul`, `contDiff_quadraticChirpFun_mul`, `compactSupport_and_schwartz_iteration_transport` (with `Metaplectic.chirpSchwartz`) |
| [`NonSeparableObstruction.lean`](Papers/arxiv_2606_09300/NonSeparableObstruction.lean) | §5 (`thm:main_constructive`, `prop:nonseparable`, diagonal remark, `thm:four_point_obstruction`) | `main_constructive_dual_gabor`, `twoVarPoint`, `twoVarSection`, `fourPointQuotient`, `fourPointQuotient_eq_one_of_separable`, `fourPointQuotient_twoVarSection_eq`, `isSeparable_quadraticChirpFun_tensorProduct_of_isDiag`, `not_isSeparable_quadraticChirpFun_tensorProduct`, `rectDefectSq`, `rectDefectSq_eq_integral_sin_sq`, `rectDefectSq_eq_zero_iff`, `rectDefectSq_pos_iff`, `abs_rectDefectSq_sub_le`, `rectDefectSq_isBigO`, `exists_smooth_compactSupport_nonseparable_dual_witness` |
| [`PhaseSpaceCovariance.lean`](Papers/arxiv_2606_09300/PhaseSpaceCovariance.lean) | §8.1–8.2 (`eq:moyal`, `prop:stft_chirp_cov`, `prop:mean_cov_transform`, `eq:block_transform`, `def:coupling_defect`, `cor:coupling_created`, `prop:analysis_synthesis_conjugacy`, `prop:coupling_vs_bounds`) | `moyal_stft_norm_sq`, `phaseSpaceDensity`, `phaseSpaceMeasure`, `isProbabilityMeasure_phaseSpaceMeasure`, `HasFiniteSecondMoments`, `hasFiniteSecondMoments_of_compactSupport_contDiff`, `phaseSpaceMean`, `phaseSpaceCovariance`, `posSemidef_phaseSpaceCovariance`, `phaseSpaceEquiv_symm_shearMap` (with `Metaplectic.phaseSpaceEquiv` & `Matrix.lowerSymplecticShear`), `stft_chirpLp`, `phaseSpaceDensity_chirpLp`, `phaseSpaceMean_chirpLp`, `phaseSpaceCovariance_chirpLp`, `covBlocks_chirpLp`, `couplingDefect`, `couplingDefect_chirpLp_of_decoupled`, `couplingDefect_chirpLp_pos_of_posDef`, `norm_analysisCLM_chirpTransport`, `norm_synthesisCLM_chirpTransport`, `optimalGaborBesselBound_chirpTransport`, `couplingDefect_vs_frame_bounds`, `exists_couplingDefect_vs_frame_bounds_witness` |
| [`Robustness.lean`](Papers/arxiv_2606_09300/Robustness.lean) | §8.3 (`prop:deterministic_robustness`, `prop:mse_finite`, `prop:robustness_transport`) | `deterministic_reconstruction_bound`, `approx_dual_deterministic_bound`, `exact_dual_deterministic_bound`, `mixedReconstructionCLM_timeFreqShiftLp_of_addSubgroup`, `canonical_dual_deterministic_bound`, `noisyFiniteEstimator`, `mse_finite_decomposition`, `mse_finite_exact_dual`, `finiteSectionMSE`, `approxDualError_robustness_transport`, `optimalBesselBound_robustness_transport`, `finiteMixedOp_chirpTransport`, `finiteSectionMSE_chirpTransport`, `finiteSectionMSE_chirpTransport_symm` |

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2606_09300'
lake exe axioms --module 'Papers.arxiv_2606_09300'
```
