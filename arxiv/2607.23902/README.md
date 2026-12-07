# Autonomous Physical Computation: A Categorical Closure Criterion for Physical and Neuromorphic Reservoirs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Autonomous Physical Computation: A Categorical Closure Criterion for Physical and Neuromorphic Reservoirs*
- **Author(s)**: Nima Dehghani
- **Copyright**: Copyright © 2026 Nima Dehghani (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.23902 (`arXiv:2607.23902v1`); arXiv cs.ET (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This directory formalizes the mathematical definitions, propositions, criteria, remarks, categorical constructions, physical walker classification, and constructive closed-loop reservoir extensions of `arXiv:2607.23902v1` in Lean 4 inside `namespace Papers.arxiv_2607_23902`. Every declaration is verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero megatheorems, and zero unproven assumptions.

The paper develops a dynamical, stochastic, and categorical hierarchy separating:

1. **Physical trajectory memory, writing, reading, feedback, and phase-opposed erasure** in a stroboscopic wave–particle reservoir modeled on hydrodynamic walking droplets (`Real.besselJ 0` Faraday wave sources, Fréchet gradients on $\mathbb{R}^2$, and Bochner $L^2(\Omega)$ wave-energy functionals);
2. **Coarse-grained transition preservation and robust physical symbolization**, requiring dynamics to respect quotient equivalence classes $\Pi \circ F = G \circ \Pi$ across metrically separated physical basins $B_a \subseteq X$ under Markov transition kernels;
3. **Autonomous physical closure**, requiring the applied physical operation $o_n = C(p_Y(x_n))$ at step $n$ to be causally selected by an internal physical readout subsystem $X_Y$ coupled back into the physical evolution $\Phi(x) = F_{C(p_Y(x))}(x)$ rather than supplied by an external schedule.

## Section-to-Module Mapping

| Source Section (`arXiv:2607.23902v1`) | Lean Module | Principal Formalized Content |
|:--- |:--- |:--- |
| Core definitions across §§III–X & Supplementary §§A1–A8 (`waveComp.tex` Eqs. (1)–(54)) | `Papers/arxiv_2607_23902/Defs.lean` | Euclidean plane $\mathbb{R}^2$, bounce phase $\sigma \in \mathbb{Z}^\times$, Faraday clock and memory parameters, Bessel source $\psi_{\mathbf{r}}$, stroboscopic state `WalkerPoint`, `walkerStep`, `besselWalkerStep`, `phaseShift`, $L^2(\Omega)$ `normalizedWaveEnergy`, `erasureEfficiency`, `PreservesTransitionsOn`, `ApproxPreservesFiniteHorizonOn`, `BasinRealization`, `IsRobustImplementation`, `closedLoopMap`, `closedLoopFactor`, process-category types (`PhysRegion`, `PhysPiRegion`, `AbsRegion`), `walkerControlledStep`, `ClosedWalkerPoint`, `CoupledWalkerPoint`, and `TuringConfiguration` / `turingStep`. |
| §§III–IV & Supplementary §§A1–A2 (`s1_physModelWave.tex`, `s2_memoryErasure.tex`) | `Papers/arxiv_2607_23902/WaveMemoryErasure.lean` | Smoothness ($C^\infty$), radial gradients, and strict $L^2(\Omega)$ positivity of `besselSource`; dimensionless rescaling and phase-locked wave forces; trajectory-trace lag sums, geometric truncation bounds, Markov memory horizons, and RMS trajectory recoverability (`HasTrajectoryMemory`); Hilbert-space destructive interference, $\pi$-shift field decomposition $H_{\mathrm{old}}^{(m)} + H_{\mathrm{new}}^{(m)}$, concrete high-memory Bessel $L^2(\Omega)$ erasure (`besselSource_high_memory_erasure`), and finite-time backtracking (`HasFiniteTimeReversal`). |
| §§V–VI & Supplementary §§A3–A4 (`s3_coarseGrain.tex`, `s4_PhysSymbolization.tex`) | `Papers/arxiv_2607_23902/CoarseGrainingSymbolization.lean` | Coarse-graining quotient `Setoid.ker` (`coarseEquiv_eq_ker`), unique induced transition maps on $\Pi(U)$ and $A$ (`existsUnique_induced_transition_on_image`, `existsUnique_abstract_transition_of_surjective`), finite-horizon and Lipschitz approximate commutation bounds (`approxPreservesFiniteHorizonOn_of_approxPreservesOn`), external schedules (`applySchedule`), weighted walker `MetricSpace` (`instMetricSpaceWeightedWalkerPoint`) with spatial and $L^2(\Omega)$ phase-basin separation, basin distinguishability and symbolic capacity, Markov confusion matrices and multi-step geometric/union reliability bounds, and the five failure modes (aliasing, representative dependence, safety-margin escape, memory-decay horizon, and transition deformation). |
| §VII & Supplementary §A5 (`s5_closureAutonomy.tex`) | `Papers/arxiv_2607_23902/ClosureAutonomy.lean` | Tripartite readout decomposition and autonomous schedule equivalence (`closedLoopMap_iterate_eq_applySchedule`); conversion of externally controlled transition families into internal state-dependent computation (`implementsClosedControlledOn_of_preservesControlledOn`); period-two toggle controller separating autonomous closure from computational power (`toggleClosedStep_closed_autonomous_period_two`); joint state/readout basin stability and Markov `closedLoopKernel`; operation-selection confusion matrices; one-sided conditional Shannon entropy diagnostics (`condEntropy_op_eq_zero_of_closed`, `not_closed_deterministic_of_condEntropy_pos`, and constant-schedule counterexample); and strict separation between trajectory memory, transition preservation, and operational closure (`exists_memory_without_transition_preservation`). |
| §VIII & Supplementary §A6 (`s6_CatLift.tex`) | `Papers/arxiv_2607_23902/CategoricalLift.lean` | `Category` instances for $\mathbf{PhysProc}$, $\mathbf{PhysProc}_\Pi$, and $\mathbf{AbsProc}$; faithful inclusion `physPiForgetFunctor` and quotient functor `quotientFunctor` ($Q_\Pi$); concrete infinite-fiber non-injective walker realization (`exists_manyToOne_quotientFunctor_commutes`); powerset Galois connection and categorical adjunction (`abstractionConcretizationAdjunction`); four-way regional transition-preservation equivalences; lax $(\varepsilon, \delta)$ composition (`IsNeighborhoodBasinStable.comp`, `IsRobustImplementation.comp`); categorical internalization $\Phi = \mathrm{Act} \circ \langle C \circ p_Y, \mathrm{id}_X \rangle$; and natural-transformation refinement (`refinementNatTrans`, `walkerRefinementNatTrans_phaseShift`). |
| §IX & Supplementary §A7 (`s7_walker.tex`) | `Papers/arxiv_2607_23902/WalkerClassification.lean` | Classification of the Perrard–Fort–Couder walker across Criteria 1–11 (`perrard_walker_classification`, proving trajectory-trace memory, active writing, finite-lifetime storage, causal slope feedback, externally imposed $P_\pi$ $L^2(\Omega)$ erasure, and absence of internal $o_\pi$ selection in unperturbed evolution, plus infinite configuration space under right-moving Turing dynamics). |
| §X.A–E & Supplementary §A8.1–A8.8 (`s8_extension.tex`) | `Papers/arxiv_2607_23902/ClosedLoopArchitectures.lean` | Constructive closed-loop Architectures I–V: quartic double-well readout potential minima, barrier $\Delta U = \beta^2/(4\alpha)$, and spinodal switching; hysteretic $L^2(\Omega)$ wave detector (`detectorClosedStep_triggers_phaseShift`) and three-stage failure union bound; boundary-controlled Faraday bath regimes (`FaradayBathRegime`, `boundaryControlledClosedStep_switches_regime_and_memory`); coupled two-walker controller with phase-opposed Bessel superposition (`coupledControllerStep_bessel_spatial_basins`); and finite-state wave machine. |
| §§X.F–H, XII & Supplementary §A8.9–A8.13 (`s8_extension.tex`) | `Papers/arxiv_2607_23902/AutonomousDemos.lean` | Explicit 3-bounce autonomous Bessel $L^2(\Omega)$ wave-energy eraser (`autonomousEraser_triggers_and_erases_bessel_memory`); end-to-end Bessel wave-slope switching and spatial half-plane routing (`autonomousBranchStep_bessel_slope_routes`); and comparison of external, observer-only, and closed-loop feedback regimes (`threeRegime_closure_comparison`). |
| Umbrella export | `Papers/arxiv_2607_23902.lean` | Re-exports all eight modules of `Papers.arxiv_2607_23902`. |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2607_23902'
lake exe axioms --module 'Papers.arxiv_2607_23902'
```
