# Formalization of `arXiv:2609.10072v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of Masahito Hayashi, Ayanava Dasgupta, and Naqueeb Ahmad Warsi, *Haar-Bayesian Pure-State Prediction under Relative-Entropy Loss: Arbitrary-Effect Reduction and Global Optimality* (`arXiv:2609.10072v1`). All compiled definitions, lemmas, propositions, theorems, corollaries, and mathematical remarks are proved in `namespace Papers.arxiv_2609_10072` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`s, no extra axioms, and no external megatheorems.

## Source & Attribution

- **Title**: *Haar-Bayesian Pure-State Prediction under Relative-Entropy Loss: Arbitrary-Effect Reduction and Global Optimality*
- **Author(s)**: Masahito Hayashi, Ayanava Dasgupta, Naqueeb Ahmad Warsi
- **Copyright**: Copyright © 2026 Masahito Hayashi, Ayanava Dasgupta, Naqueeb Ahmad Warsi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.10072 (`arXiv:2609.10072v1`); arXiv quant-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Formalizes all 15 numbered theorems/lemmas/propositions/corollaries and all 3 mathematical remarks in `main.tex` (`arXiv:2609.10072v1`), plus explicit Subsection 4.6 depolarizing/spectral identities and a concrete non-degenerate qubit witness (`d = 2`, `n = 1`) in `qubit_oneCopy_global_witness`.
- **Canonical carriers**: Projective pure-state rays `ℙ ℂ (ι → ℂ)` with `Projectivization.hermitianProjector`, `Matrix.IsDensityMatrix`, `Matrix.piKronecker` / `Matrix.marginal` / `Matrix.subsystemLift`, `Matrix.vonNeumannEntropy` / `Matrix.relativeEntropy`, `TauCeti.haarProb`, `MeasureTheory.VectorMeasure`, `ProbabilityTheory.posterior`, and `TauCeti.MajorizedBy`.
- **Explicit boundary hypotheses**: Formulas containing `(d - 1)⁻¹` (`lem_depolarizing_form_expectation_general`, `rayDepolarizingEntropy`, `rayDepolarizingPurity`, `muHW_depolarizing_form`, `rem_global_overlap_fidelity_and_coarse_graining`) carry the explicit dimension guard `2 ≤ Fintype.card ι`; one-particle marginal normalization and equality-effect coherence (`lem_global_pure_marginal_coherent_effect`, `global_optimal_povmDensity_coherent_ae`) carry the explicit copy-number guard `1 ≤ n`. The main optimality theorems (`prop_global_posterior_overlap_optimality`, `thm_highest_weight_global_optimality`, `cor_global_minimax_optimality`) hold for all `n : ℕ` and all finite nonempty `ι`.

## Module Map

| Module | Paper Sections | Key Declarations |
| --- | --- | --- |
| `StatesAndLoss.lean` | §2.1 | `pureState`, `IsPureState`, `nCopyPureState`, `DensityState`, `matrixReLoss`, `reLoss` |
| `UnitaryHaar.lean` | §2.4, §3.1 | `unitaryRaySmul`, `unitaryDensitySmul`, `haarPureStateMeasure`, `pureFidelity`, `buresInfidelitySq`, `fubiniStudyDist`, `fubiniStudyDist_ofComplexProjectiveSpace` |
| `Model.lean` | §2.1–2.2 | `POVM`, `outcomeKernel`, `priorOutcomeMeasure`, `posteriorKernel`, `jointLaw`, `frequentistRisk`, `bayesRisk`, `lem_input_output_average_identity`, `cor_constant_conditional_values_joint_average` |
| `PosteriorBayes.lean` | §2.3, §2.5 | `posteriorPredictiveState`, `posteriorConditionalLoss`, `thm_fixed_measurement_bayes_act`, `optimizedEntropyRisk`, `optimizedBayesRisk`, `cor_fixed_measurement_entropy_risk`, `branchMixturePOVM`, `lem_measurement_affinity` |
| `CovariantReduction.lean` | §3.2 | `DecisionPOVM`, `IsCovariantDecisionPOVM`, `rotatedDecisionPOVM`, `haarAveragedDecisionPOVM`, `thm_covariant_reduction` |
| `CoarseGraining.lean` | §3.3 | `IsCovariantPOVM`, `lem_depolarizing_form_expectation_general`, `prop_risk_increase_under_orbit_coarse_graining`, `rayDepolarizingEntropy`, `posteriorOverlap`, `prop_purity_loss_under_coarse_graining`, `rayDepolarizingPurity` |
| `SymmetricPower.lean` | §4.1 | `permTensorMatrix`, `symProjector`, `symSubspaceDim`, `trace_symProjector`, `integral_nCopyPureState_eq_symProjector` |
| `PartialTraceReduction.lean` | §4.2 | `IsSupportedOnSym`, `extendLast`, `oneParticleMarginal`, `symProjector_succ_eq`, `lem_global_symmetric_projector_partial_trace` |
| `POVMRadonNikodym.lean` | §4.1 | `compressedEffectMeasure`, `povmTraceMeasure`, `priorOutcomeMeasure_eq_inv_dim_smul_povmTraceMeasure`, `povmDensity`, `povmDensity_isDensityMatrix_ae`, `povmDensity_symSupport_ae`, `outcomeKernel_eq_withDensity_povmDensity` |
| `ArbitraryEffect.lean` | §4.2–4.3 | `effectMarginal`, `effectPosteriorMean`, `lem_global_arbitrary_effect_posterior`, `posteriorPredictiveMatrix_ae_eq_effectPosteriorMean`, `lem_global_pure_marginal_coherent_effect`, `muHW`, `lem_global_pointwise_entropy_lower_bound` |
| `HighestWeight.lean` | §4.5–4.6 | `globalReportedFidelity`, `globalOptimalRisk`, `globalOptimalPurity`, `muHW_depolarizing_form`, `eigenvalues₀_muHW`, `vonNeumannEntropy_muHW_eq_globalOptimalRisk`, `highestWeightPOVM`, `povmDensity_highestWeightPOVM_ae`, `posteriorPredictiveMatrix_highestWeightPOVM_ae`, `muHWState`, `highestWeightDecisionPOVM`, `frequentistRisk_highestWeightPOVM_muHWState` |
| `GlobalOptimality.lean` | §4.4–4.6 | `prop_global_posterior_overlap_optimality`, `rem_global_overlap_fidelity_and_coarse_graining`, `thm_highest_weight_global_optimality`, `cor_global_minimax_optimality`, `isPureState_of_vonNeumannEntropy_posteriorAffine_eq`, `global_optimal_povmDensity_coherent_ae`, `qubit_oneCopy_global_witness` |

## Verification

Build and check the full paper target:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2609_10072'
lake exe module-system 'Papers.arxiv_2609_10072'
```
