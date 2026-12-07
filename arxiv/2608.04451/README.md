# Formalization of `arXiv:2608.04451`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *A Counterexample to Fourier Alignment in Single-Neuron Modular Addition* ([`arXiv:2608.04451`](https://arxiv.org/abs/2608.04451)), proving negative solutions to the single-neuron modular-addition Fourier alignment problem (`intro:: the problem`) under measurable Clarke trajectory assignments, universal Clarke dynamics, `ReLU'(0) = 0`, `C^∞` dead-zone smoothings, and fixed-step full-batch gradient descent.

## Source & Attribution

- **Title**: *A Counterexample to Fourier Alignment in Single-Neuron Modular Addition*
- **Author / Creator**: Gautam Neelakantan Memana (Appendix A adapted from a note drafted by GPT-5.6 Sol in conversation with Gautam Neelakantan Memana, reviewed and edited by the author)
- **Copyright**: Copyright © 2026 Gautam Neelakantan Memana (retained under CC BY 4.0)
- **Source**: [`https://arxiv.org/abs/2608.04451v2`](https://arxiv.org/abs/2608.04451v2) (`arXiv:2608.04451v2`, submitted 2026-08-06)
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), [`https://creativecommons.org/licenses/by/4.0/`](https://creativecommons.org/licenses/by/4.0/) (legal code: [`https://creativecommons.org/licenses/by/4.0/legalcode`](https://creativecommons.org/licenses/by/4.0/legalcode)); provided without warranties (CC BY 4.0 Section 5).
- **Adaptation & Non-Endorsement Notice**: This directory contains an AI-generated Lean 4 formalization and accompanying documentation adapted from the `arXiv:2608.04451` preprint (statements, definitions, and proofs translated and formalized in Lean 4). No endorsement by the original author is implied.

## Module Map

- [`Papers/arxiv-2608.04451.lean`](Papers/arxiv_2608_04451/): Root export module importing all submodules.
- [`Defs.lean`](Papers/arxiv_2608_04451/Defs.lean): Parameter carriers (`VecSpace`, `ParamSpace`, `TrajSpace`), single-neuron ReLU cross-entropy loss, centering operator, real Fourier projections `fourierProj`, combined Fourier energy fraction `fourierEnergyFrac`, purity predicate `IsFreqPure`, Clarke differential inclusion `IsClarkeTrajectory`, measurable trajectory assignments `IsMeasurableTrajAssignment`, independent Gaussian initialization `stdGaussianParam`, and `ProblemAssertion`.
- [`FourierBasis.lean`](Papers/arxiv_2608_04451/FourierBasis.lean): Properties of `centerVec` and the centered unit impulse `qVec`, orthogonality of `cosVec` and `sinVec` for `0 < ζ` and `2 * ζ < p`, unitary DFT correspondence, exact `2 / (p - 1)` energy fractions, and purity refutation for projective limits.
- [`ClarkeCalculus.lean`](Papers/arxiv_2608_04451/ClarkeCalculus.lean): Local Lipschitzness, per-gate Clarke subdifferentials, positive-slope kink regularity and independent selection (`lem:app-kink`), Marchaud property of `clarkeGradSubdiff (lossFun p)`, and the Du–Hu–Lee balance invariant (`lem:app-balance`).
- [`Semiconvexity.lean`](Papers/arxiv_2608_04451/Semiconvexity.lean): Local semiconvexity of positive-slope kink losses (`lem:app-semiconvex`), hypomonotonicity (`lem:app-hypomonotone`), and Gronwall uniqueness for semiconvex subgradient flows (`lem:app-local-uniqueness`).
- [`MeasurableFlow.lean`](Papers/arxiv_2608_04451/MeasurableFlow.lean): Arzelà–Ascoli compactness of bounded Clarke solution sets, Effros measurability of `clarkeSolSet`, global measurable selection `exists_measurableTrajAssignment`, and open-set continuous patching `patch_measurableTrajAssignment`.
- [`SmoothODE.lean`](Papers/arxiv_2608_04451/SmoothODE.lean): General locally Lipschitz ODE existence/uniqueness (`existsUnique_global_odeSol`, `dist_le_of_ode_closedBall`), central smooth chamber vector field `centralSmoothField`, finite-time no-continuation (`lem:app-no-continuation`), and pathwise uniqueness with positive kink slopes (`eqOn_of_kinkPos_isClarkeTrajectory`).
- [`SymmetricChamber.lean`](Papers/arxiv_2608_04451/SymmetricChamber.lean): Symmetric two-level ansatz `symmParam`, `deadBasePoint`, regularity and linear growth of `centralSmoothField`, exact `2 / (p - 1)` spectrum, and the invariant ODE conservation law (`g^2 - (p / (2 * (p - 1))) * s^2 = const`).
- [`DeadNeuron.lean`](Papers/arxiv_2608_04451/DeadNeuron.lean): Transverse chamber exit, Lipschitz hitting time, continuous stopped assignment `Φ_stop` (`centralSmoothField_dead_chamber`), and the universal Clarke / `ReLU'(0) = 0` dead-neuron theorem (`thm:app-dead`).
- [`PersistentSlide.lean`](Papers/arxiv_2608_04451/PersistentSlide.lean): Sliding region `slideRegion`, logit gap `slideGap`, stratum sliding field `stratumField`, regularity/growth bounds, and admissibility/sliding (`lem:app-sliding`).
- [`PersistentSlideCapture.lean`](Papers/arxiv_2608_04451/PersistentSlideCapture.lean): Stratum ODE invariants, absence of off-cross activation (`lem:app-no-offcross`), and finite-time capture of all `2 * (p - 1)` cross gates (`lem:app-finite-capture`, `exists_persistentSlideTrajectory`).
- [`PersistentSlideAsymptotics.lean`](Papers/arxiv_2608_04451/PersistentSlideAsymptotics.lean): Wrong-class weight spread bound (`lem:app-spread`), divergence of `x`, `‖w‖`, `‖θ‖` and loss convergence (`prop:app-divergence`), projective convergence to `slideLimitRay` with `F_ζ → 2 / (p - 1)`, pathwise uniqueness (`prop:app-uniqueness`), and the persistent sliding theorem (`thm:app-persistent`).
- [`SmoothAct.lean`](Papers/arxiv_2608_04451/SmoothAct.lean): `C^∞` dead-zone cutoff structure `IsDeadZoneCutoff` (with `Real.smoothTransition` witness), smoothed activation `smoothDeadAct`, and central-chamber reduction for `smoothedLossField`.
- [`DeadAndRobust.lean`](Papers/arxiv_2608_04451/DeadAndRobust.lean): `C^∞` dead-zone smoothing theorem (`thm:app-smoothing`) and its canonical `Real.smoothTransition` specialization.
- [`DiscreteDescent.lean`](Papers/arxiv_2608_04451/DiscreteDescent.lean): Fixed-step full-batch gradient descent theorem (`thm:app-discrete`) under `ReLU'(0) = 0`.
- [`ShortCounterexample.lean`](Papers/arxiv_2608_04451/ShortCounterexample.lean): Main counterexample theorem (`introduction::main theorem`) and universal refutation of `ProblemAssertion` (`intro:: the problem`).
- `## Formalization Notes`: Formalization notes log (`None.`).

## Paper-to-Lean Correspondence

| Paper label / claim | Lean declaration |
|:--- |:--- |
| `intro:: purity` (`IsFreqPure`) | `IsFreqPure` (`Defs.lean`) |
| `intro:: the problem` | `ProblemAssertion` (`Defs.lean`) |
| `introduction::main theorem` | `main_theorem`, `not_problemAssertion_of_isMeasurableTrajAssignment` (`ShortCounterexample.lean`) |
| `thm:app-persistent` | `thm_app_persistent` (`PersistentSlideAsymptotics.lean`) |
| `thm:app-dead` | `thm_app_dead` (`DeadNeuron.lean`) |
| `thm:app-smoothing` | `thm_app_smoothing`, `thm_app_smoothing_smoothTransition` (`DeadAndRobust.lean`) |
| `thm:app-discrete` | `thm_app_discrete` (`DiscreteDescent.lean`) |
| `lem:app-kink` | `sum_gateSubgrad_mem_clarkeGradSubdiff_lossFun` (`ClarkeCalculus.lean`) |
| `lem:app-semiconvex` | `isSemiconvexOn_oneExampleReluLoss_nhds`, `isSemiconvexOn_nhds_lossFun` (`Semiconvexity.lean`) |
| `lem:app-balance` | `balance_invariant_of_isClarkeTrajectory` (`ClarkeCalculus.lean`) |
| `lem:app-sliding` | `lem_app_sliding` (`PersistentSlide.lean`) |
| `lem:app-no-offcross` | `lem_app_no_offcross` (`PersistentSlideCapture.lean`) |
| `lem:app-finite-capture` | `lem_app_finite_capture` (`PersistentSlideCapture.lean`) |
| `prop:app-divergence` | `prop_app_divergence` (`PersistentSlideAsymptotics.lean`) |
| `lem:app-spread` | `lem_app_spread` (`PersistentSlideAsymptotics.lean`) |
| `lem:app-hypomonotone` | `hypomonotone_of_isSemiconvexOn` (`Semiconvexity.lean`) |
| `lem:app-local-uniqueness` | `eqOn_of_isSemiconvexOn_diffInclusionSolOn` (`Semiconvexity.lean`) |
| `prop:app-uniqueness` | `prop_app_uniqueness` (`PersistentSlideAsymptotics.lean`) |
| `lem:app-no-continuation` | `lem_app_no_continuation` (`SmoothODE.lean`) |

## Scope

- Every compiled definition, lemma, proposition, and theorem in the source archive (adapted from `arXiv:2608.04451`, `0` figures) is formalized with zero `sorry`s under **standard Lean axioms** only (`propext`, `Classical.choice`, `Quot.sound`).
- No formalization notes were found (`## Formalization Notes`: `None.`).
