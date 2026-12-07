# Formalization of *Neural Networks as Local-to-Global Computations* (`arXiv:2603.14831v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Vicente Bosca and Robert Ghrist, *"Neural Networks as Local-to-Global Computations"* (`arXiv:2603.14831v3`, March 2026).

## Source & Attribution

- **Title:** Neural Networks as Local-to-Global Computations
- **Authors:** Vicente Bosca, Robert Ghrist
- **Source identifier:** [https://arxiv.org/abs/2603.14831](https://arxiv.org/abs/2603.14831) (`arXiv:2603.14831v3`, `math.AT`, 2026-03-24)
- **Copyright:** Original paper copyright (c) 2026 the author(s)
- **License:** Creative Commons Attribution 4.0 International (`CC-BY-4.0`) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) ([legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Warranties (CC BY 4.0 Section 5):** The original material is provided "as-is" without warranties of any kind.
- **Adaptation statement:** This repository contains an AI-generated Lean 4 formalization adapting the mathematical definitions, constructions, theorem statements, and proofs of the source paper into Lean 4 modules. No endorsement by the original authors is implied.

## Formalization Notes

None. (Minor source label typos observed in inline TikZ diagrams: in `fig:pin` at `main.tex:1834`, $I_2$ is written where $n_2 = 1$ calls for $I_1$; in `fig:regularization` at `main.tex:3897`, $(I_{n_2} I_{n_2})$ is written where `ap:structure-sheaf` uses $(I_{n_2} \varphi)$.)

## Scope & Empirical Material

Every compiled mathematical definition, proposition, lemma, theorem, remark/note identity, and architectural correspondence diagram in `main.tex` (Sections 2–5, Section 6.3, and Appendices A–B) is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorems.

Experimental plots and numerical tables (`Section 6.1–6.2` and `Appendix C`: training curves, hyperparameter sweeps, eigenvalue histograms, and diagnostic bar plots in `figures/*.pdf` and `tables/*.tex`) are empirical evaluations rather than mathematical theorems and are not formalized.

## Module Architecture

### Shared Mathematical Modules (`PaperLib/`)

| Module | Content |
| --- | --- |
| [`GraphSheaf.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/AlgebraicTopology/Cellular/GraphSheaf.lean) | Oriented finite graphs, cellular sheaves, cochains, coboundary, discord, sheaf Laplacian, local action, Hodge decomposition |
| [`SheafDiffusion.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/AlgebraicTopology/Cellular/SheafDiffusion.lean) | Unrestricted heat flow, spectral gap, $U$-restricted diffusion, subspace & vertex-subset harmonic extensions |
| [`InclusionLaSalle.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/ODE/InclusionLaSalle.lean) | Marchaud differential inclusions, Bolte–Pauwels conservative fields, global existence, LaSalle invariance, PL exponential decay |

### Paper Modules (`Papers/arxiv_2603_14831/`)

Root umbrella: [`Papers/arxiv_2603_14831.lean`](Papers/arxiv_2603_14831/).

| Module | Content |
| --- | --- |
| [`LossAndPotentials.lean`](Papers/arxiv_2603_14831/LossAndPotentials.lean) | Scalar/vector ReLU, set-valued Heaviside & Marchaud/conservative pair field, `sigmoidVec`/`tanhVec`/`softmaxVec`, $L^1$/$L^p$/Huber/CE discrepancy potentials & cancellation |
| [`Defs.lean`](Papers/arxiv_2603_14831/Defs.lean) | `ReLUNetwork`, forward pass, CPWA polyhedral regions (`rem:CPWA`), neural path graph, vertex/edge stalks, `neuralSheaf`, `stateNeuralSheaf`, free/reduced coordinates |
| [`HarmonicExtension.lean`](Papers/arxiv_2603_14831/HarmonicExtension.lean) | `gateNeuralSheaf`, block unitriangular $\delta_\Omega$ (`det = 1`, `lemma:det1`), reduced Schur complement (`rem:reduced-system`), `frozenForwardFreeCoords` (`prop:forward-pass`), zero pre-activation invariance (`rem:zero-preactivation`) |
| [`BlockLaplacianAndGap.lean`](Papers/arxiv_2603_14831/BlockLaplacianAndGap.lean) | $k=1$ and general $k$-layer block-tridiagonal sheaf Laplacians (`ap:block-structure`), uniform `[0,1]^K` positive spectral gaps `minFullSpectralGap` & `minReducedSpectralGap` |
| [`ReLUConvergence.lean`](Papers/arxiv_2603_14831/ReLUConvergence.lean) | Lyapunov potential (`eq:lyapunov`), Filippov conservative field, global PL decay, global convergence & eventual smooth linear regime (`thm:convergence`) + reduced system + $k=1$ witness |
| [`FinalActivation.lean`](Papers/arxiv_2603_14831/FinalActivation.lean) | Output edge potential (`eq:output-potential`), local-adjoint dynamics (`eq:final-dynamics`), coercivity, LaSalle convergence (`thm:final`, `ap:convergence-final`), `sigmoidVec`/`tanhVec`/`softmaxVec` specializations + witness |
| [`PinningAndDiagnostics.lean`](Papers/arxiv_2603_14831/PinningAndDiagnostics.lean) | Soft/hard pinned sheaves (`subsec:pinning`), $\gamma \to \infty$ convergence, bidirectional propagation witness, partial-clamping witness (`note:partial-clamping`), per-edge discord balance (`subsec:diagnostics`) |
| [`JointTraining.lean`](Papers/arxiv_2603_14831/JointTraining.lean) | `TrainableParams`, joint energy gradient (`eq:joint-dynamics`), parameter sheaf $\mathcal{H}^W$ & Laplacian (`ap:structure-sheaf`, `fig:coupled-sheaves`), non-coercivity witness |
| [`BatchProcessing.lean`](Papers/arxiv_2603_14831/BatchProcessing.lean) | Matrix-stalk batch sheaf (`subsec:batch`, `fig:batch_processing`), equivalence with $M$ coupled instances, Frobenius weight/bias gradients, general `nonlinearLaplacian` (`L_F^{\nabla f} = \delta^* \nabla f \delta`) & CE/Huber/$L^p$ losses |
| [`Regularization.lean`](Papers/arxiv_2603_14831/Regularization.lean) | $L^2$ regularized state-parameter energy (`sssec:regularization`), joint gradients (`eq:regularized-joint`), coercivity & compact sublevels (`ap:regularization`) |
| [`ReluctanceSheaves.lean`](Papers/arxiv_2603_14831/ReluctanceSheaves.lean) | Reluctance-augmented state sheaf $\mathcal{F}^{\Omega,\lambda}$ & parameter sheaf $\mathcal{H}^{W,\mu}$ (`ap:regularization`, `fig:regularization`) |
| [`StructuralStagnation.lean`](Papers/arxiv_2603_14831/StructuralStagnation.lean) | Structural stagnation bound (`eq:structural-stagnation`), $\beta$-scaling corollary (`eq:beta-scaling`), batch generalization, and $k=0$ non-vacuity witness |
| [`Recalls.lean`](Papers/arxiv_2603_14831/Recalls.lean) | Explicit 1:1 recalls of Section 2 sheaf/diffusion results (`def:cellular-sheaf`–`thm:HG-restricted`), `eq:delta-omega-k1` block evaluation, `prop:forward-pass`, and `L¹` nonlinear regularization instantiation |

## LaTeX-to-Lean Correspondence Index

| LaTeX Label / Item | Location (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2603_14831.*`) |
| --- | --- | --- |
| `eq:forward-pass`, `eq:output-layer` | §2.1, `L548–558` | `ReLUNetwork.layerPreAct`, `layerPostAct`, `forwardPreOut`, `forwardEval` (`Defs`) |
| `rem:CPWA` | §2.1, `L569` | `ReLUNetwork.activationRegion`, `closedActivationRegion`, `eqOn_closedActivationRegion_forwardPreOut`, `convex_closedActivationRegion` (`Defs`) |
| `def:cellular-sheaf`, `eq:cochains` | §2.2, `L600–622` | `CellularSheafObj`, `ZeroCochainSpace`, `OneCochainSpace` (`Recalls` ← `GraphSheaf`) |
| `eq:coboundary`, `eq:laplacian`, `eq:laplacian-local` | §2.2, `L630–657` | `sheafCoboundary`, `sheafLaplacian`, `sheafLaplacian_local` (`Recalls` ← `GraphSheaf`) |
| `eq:global-sections` | §2.2, `L677` | `sheafGlobalSections`, `ker_laplacian_eq_globalSections_recall` (`Recalls` ← `GraphSheaf`) |
| `thm:HG-heat`, `eq:heat` | §2.2, `L691–696` | `sheaf_heat_flow_convergence` (`Recalls` ← `SheafDiffusion`) |
| `thm:HG-restricted`, `eq:U-restricted` | §2.2, `L709–728` | `sheaf_restricted_diffusion_convergence` (`Recalls` ← `SheafDiffusion`) |
| `eq:extended-weight`, `eq:extended-activation`, `eq:relu-matrix` | §3.1, `L790–820` | `extWeightMatrix`, `extWeightLinear`, `projFirstLinear`, `reluLinear` (`Defs`) |
| `eq:graph-path`, `eq:stalks`, `eq:weight-edge`, `eq:activation-edge`, `eq:output-edge`, `fig:k-layers`, `fig:nn-sheaf-correspondence` | §3.1, `L844–1480` | `neuralGraph`, `vertexStalk`, `edgeStalk`, `neuralSheaf`, `forwardPassCochain` (`Defs`) |
| `eq:neural-restricted`, `rem:state-dependent` | §3.2, `L1093–1110` | `FreeCoords`, `ReducedFreeCoords`, `stateNeuralSheaf`, `reluFilippovField` (`Defs`, `ReLUConvergence`) |
| `lemma:det1`, `eq:delta-omega-k1` | §3.2, `L1146–1198` | `det_fullGateCoboundaryMatrix`, `det_fullGateCoboundary`, `posDef_fullRestrictedLaplacianMatrix`, `fullGateCoboundary_k1_block` (`HarmonicExtension`, `Recalls`) |
| `rem:reduced-system` | §3.2, `L1217` | `det_redGateCoboundaryMatrix`, `posDef_redRestrictedLaplacianMatrix`, `fullRestrictedLaplacianMatrix_schur_complement` (`HarmonicExtension`) |
| `prop:forward-pass` | §3.2, `L1248` | `isSubspaceHarmonicExtension_frozenForwardFreeCoords`, `embedState_mem_stateNeuralSheaf_globalSections_iff`, `forward_pass_as_harmonic_extension` (`HarmonicExtension`, `Recalls`) |
| `rem:zero-preactivation` | §3.2, `L1307` | `frozenForwardFreeCoords_update_eq_of_preAct_eq_zero` (`HarmonicExtension`) |
| `thm:convergence`, `eq:lyapunov` | §4.1, `L1528–1542` | `reluDiscordEnergy`, `reluDiscordEnergy_eq_quadratic`, `relu_dynamics_convergence`, `reduced_relu_dynamics_convergence`, `witness_relu_dynamics_convergence` (`ReLUConvergence`) |
| `eq:output-potential`, `eq:final-dynamics`, `thm:final`, `ap:convergence-final`, `eq:lyapunov-final` | §4.2 & App. A.2, `L1602–1630`, `L3345–3368` | `outputEdgePotential`, `outputEdgeGrad`, `finalActEnergy`, `final_activation_convergence`, `final_activation_convergence_{sigmoidVec,tanhVec,softmaxVec}`, `final_activation_convergence_witness_k1_sigmoid` (`FinalActivation`) |
| `subsec:pinning`, `eq:pinning-maps`, `fig:pin` | §5.1, `L1690–1854` | `pinProj`, `pinnedNeuralSheaf`, `discord_pinnedNeuralSheaf_embedState`, `softPinnedFreeCoords`, `hardPinnedFreeCoords`, `tendsto_softPinnedFreeCoords_hardPinned`, `bidirectional_propagation_pinningWitnessNet` (`PinningAndDiagnostics`) |
| `note:partial-clamping` | §5.1, `L1877` | `pinnedFilippovField`, `partialClampingEquilibrium`, `partialClamping_witness` (`PinningAndDiagnostics`) |
| `subsec:training`, `eq:restriction-map-evolution`–`eq:joint-dynamics`, `fig:training` | §5.2, `L1900–2217` | `TrainableParams`, `jointTrainingEnergy`, `hasGradientAt_jointTrainingEnergy_{omega,params}`, `projTrainableWeightBias`, `exists_large_norm_jointTrainingEnergy_eq_zero` (`JointTraining`, `BatchProcessing`) |
| `sssec:loss-functions`, `eq:ce-simplification`, `ap:edge-potentials`, `eq:p-norm-gradient`, `eq:huber-potential`, `eq:huber-gradient` | §5.2 & App. B.2, `L2035–2066`, `L3986–4022` | `FitsDiscrepancyFramework`, `sqErrorPotential`, `l1Potential`, `pNormPotential`, `huberPotential`, `not_fitsDiscrepancyFramework_crossEntropy`, `nonlinearEnergy`, `nonlinearLaplacian`, `nonlinearLaplacianSet`, `isConservativeField_nonlinearEnergy` (`LossAndPotentials`, `BatchProcessing`) |
| `sssec:regularization`, `eq:regularized-energy-training`, `eq:regularized-joint` | §5.2, `L2222–2242` | `regAnchorTrainingEnergy`, `regTrainingEnergy`, `hasGradientAt_regTrainingEnergy_*`, `isCompact_sublevel_regTrainingEnergy` (`Regularization`) |
| Note *Nonlinear regularization* | §5.2, `L2265–2273` | `l1ReluctanceEdgePotentials`, `l1ReluctanceStateEnergy`, `l1ReluctanceLaplacianSet`, `mem_subdifferential_l1ReluctanceStateEnergy`, `isConservativeField_l1ReluctanceStateEnergy` (`Recalls`) |
| `subsec:batch`, `fig:batch_processing` | §5.2, `L2277–2524` | `batchReluMask`, `parallelBatchSheaf`, `discord_parallelBatchSheaf_eq_sum`, `neg_mul_transpose_eq_sum_batchOuterProd` (`BatchProcessing`) |
| `subsec:timescale`, `eq:structural-stagnation`, `eq:beta-scaling` | §5.3, `L2532–2623` | `structural_stagnation_bound`, `beta_scaling_corollary`, `batch_structural_stagnation_bound`, `exists_structural_stagnation_witness` (`StructuralStagnation`) |
| `subsec:diagnostics` | §6.3, `L2941` | `weightEdgePred`, `laplacian_neuralSheaf_vz_apply`, `perEdgeDiscordBalance_{inactive,active,stateNeuralSheaf_active}` (`PinningAndDiagnostics`) |
| `ap:block-structure`, `eq:free-coords`–`eq:lap-klayer` | App. A.1, `L3228–3327` | `laplacian_1layer_*`, `laplacian_klayer_*`, `minFullSpectralGap`, `minReducedSpectralGap` (`BlockLaplacianAndGap`) |
| `ap:structure-sheaf`, `eq:structure-stalk`–`eq:structure-diffusion`, `fig:coupled-sheaves` | App. B, `L3473–3703` | `paramSheaf`, `paramsToParamCochain`, `projParamTrainable_laplacian_networkToParamCochain` (`JointTraining`) |
| `ap:regularization`, `eq:regularized-general`, `eq:regularized-general-dynamics`, `fig:regularization` | App. B.1, `L3713–3976` | `reluctanceStateSheaf`, `reluctanceParamSheaf`, `extractReducedFreeCoords_laplacian_reluctanceStateSheaf`, `projParamTrainable_laplacian_reluctanceParamSheaf` (`ReluctanceSheaves`) |

## Build Verification

Scoped check on the frozen commit verifies `Papers.arxiv_2603_14831` and all three `PaperLib` modules pass `lake build --no-ansi -q`, `runLinter --no-build` (including `auditAxioms`), and `module-system` with zero `sorry`s and standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only.
