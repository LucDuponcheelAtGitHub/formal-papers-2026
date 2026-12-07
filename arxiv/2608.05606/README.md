# Analysis of a Coupled Magneto-Quasistatic--Mechanical Model of an Eddy Current Brake

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Analysis of a coupled magneto-quasistatic--mechanical model of an eddy
current brake* by Anna Fischer, Kaja Krhač, Timo Reis, and Alexander A. Wierzba (`arXiv:2608.05606v1`).

## Source & Attribution

- **Title**: *Analysis of a coupled magneto-quasistatic--mechanical model of an eddy current brake*
- **Author(s)**: Anna Fischer, Kaja Krhač, Timo Reis, Alexander A. Wierzba
- **Copyright**: Copyright © 2026 Anna Fischer, Kaja Krhač, Timo Reis, Alexander A. Wierzba (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.05606 (`arXiv:2608.05606v1`); arXiv math.AP
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

The paper analyzes a three-dimensional coupled magneto-quasistatic--mechanical model of a rotary
eddy current brake on a bounded Lipschitz domain $\Omega \subset \mathbb{R}^3$ containing a
conducting disk $\Omega_{\mathrm d}$ rotating about the $x$-axis and a stationary electromagnet
$\Omega_{\mathrm{em}}$, coupled to absorbing boundary conditions on $\partial\Omega$.

The formalization builds on canonical shared carriers across `Mathlib`, `TauCeti`, and
`PaperLib`:

- Bounded Lipschitz domains (`MeasureTheory.IsBoundedLipschitzDomain`), Euclidean surface measure
  (`TauCeti.PDE.euclideanSurfaceMeasure`), exact Lipschitz Gauss--Green outward normal, $H^1$
  frontier traces, and 3D curl integration by parts
  (`PaperLib.Analysis.Sobolev.LipschitzGaussGreen.NormalTrace`).
- Hilbert-scale closed-form operators, Kato representation $G = K^* K$, self-adjoint contraction
  semigroups, extrapolated dual semigroups, and variational evolution with exact energy identity
  and variation-of-constants representation
  (`PaperLib.Analysis.Semigroups.FormExtrapolation`).
- Parabolic evolution spaces (`TauCeti.EvolutionSpace`) and matrix square roots
  (`LinearMap.IsPositive.sqrt`).

Every compiled definition, lemma, proposition, and theorem in
`paper_weak.tex` is formalized and proved with zero `sorry`s under
standard Lean axioms only, together with an unconditional non-degenerate three-dimensional witness
(`twoBallBrake`, `twoBallInputs`, and `exists_nondegenerate_weakSolution_twoBallBrake`).

## Module Guide

All paper declarations live inside `namespace Papers.arxiv_2608_05606` and are re-exported by
`Papers/arxiv-2608.05606.lean`.

| Module | Contents |
| :--- | :--- |
| `StandingHypotheses.lean` | Standing geometric, reluctivity, conductivity, boundary-absorption, input, and rotating-disk hypotheses (`BrakeGeometry`, `EddyCurrentBrake`, `BrakeInputs`), plus the concrete 3D witness `twoBallBrake`, `twoBallBrakeLossless`, and `twoBallInputs`. |
| `FunctionSpaces.lean` | Domain and surface $L^2$ spaces (`L2On`, `L2Surface`), tangential boundary spaces (`TangentialL2`, `WeightedTangentialL2`), restriction/extension maps, and matrix multiplication equivalences (`lpMulMatrixL`, `lpMulMatrixEquiv`). |
| `FiniteDissipation.lean` | Magnetic energy space $X_B$ (`MagneticEnergySpace`), finite-dissipation space $V_B$ (`FiniteDissipationSpace`), Faraday test space $\mathcal{W}$ (`FaradayTestSpace`), Lemma `lem:finite_dissipation_representatives_unique`, Gelfand triple $V_B \hookrightarrow X_B \hookrightarrow V_B'$, and nontriviality witnesses on `twoBallBrake`. |
| `WeakSolution.lean` | Winding operator, disk velocity cross-product operator, Lorentz torque map, power cancellation (`lorentz_power_cancellation`), Definition `def:weak_solution` (`WeakSolution`, `GlobalWeakSolution`), Proposition `prop:energy_balance_weak_solution`, space-time Faraday identity, and Maxwell constraint propagation remarks. |
| `EvolutionTransfer.lean` | Isometric transfer of closed dissipation operators, Hilbert-scale form operators, extrapolated semigroups, variational evolutions, a priori estimates, and energy identities. |
| `MQSSubsystem.lean` | Closed dissipation operator $K$, closed form $\mathfrak{a}$, Theorem `thm:selfadjoint_realization`, Theorem `thm:inhomogeneous_mqs_equation`, Lemma `lem:mqs_test_function_identity`, and electromagnet input operator $\mathcal{B}_{\mathrm{em}}$. |
| `CoupledOperators.lean` | Disk current observation $\mathcal{C}_{\mathrm d}$, disk input $\mathcal{B}_{\mathrm d}$, `CoupledVoCSolution`, Proposition `prop:weak_solution_voc_equivalence`, and Lemma `lem:basic_input_output_estimates`. |
| `LocalPicard.lean` | Local Picard fixed-point operator on `PicardState`, contraction estimates, and local existence (`exists_local_voc_solution`, `exists_uniform_local_voc_solution`). |
| `VoCConcat.lean` | Restriction (`CoupledVoCSolution.restrict`) and concatenation (`CoupledVoCSolution.concat`) of coupled variation-of-constants solutions. |
| `LocalSolvability.lean` | Local uniqueness (`coupledVoCSolution_unique`), maximal solutions (`MaximalVoCSolution`), and Proposition `prop:local_solvability_integral_system` (`existsUnique_maximal_voc_solution` with blow-up alternative). |
| `EnergyBound.lean` | Exact VoC energy balance (`coupledVoCSolution_energy_balance`), uniform horizon-independent a priori energy bound (`exists_coupledVoCSolution_apriori_bound`), and weak-solution uniqueness reduction (`weakSolution_unique_of_voc_unique`). |
| `GlobalSolvability.lean` | Non-blow-up (`maximalVoCSolution_global`), Theorem `thm:weak_solvability` (`weak_solvability`), coherent global weak solutions (`existsUnique_globalWeakSolution`), and non-degenerate 3D witness (`exists_nondegenerate_weakSolution_twoBallBrake`). |

## Coverage of Paper Results

| Source Item (`paper_weak.tex`) | Lean 4 Declaration (`Papers.arxiv_2608_05606.*`) | Module |
| :--- | :--- | :--- |
| Hypotheses 1–5 (`hyp:geometry`–`hyp:disk`) | `BrakeGeometry`, `EddyCurrentBrake`, `BrakeInputs` | `StandingHypotheses.lean` |
| Lemma (`lem:finite_dissipation_representatives_unique`) | `finite_dissipation_representatives_unique` | `FiniteDissipation.lean` |
| Definition (`def:weak_solution`) | `WeakSolution`, `GlobalWeakSolution` | `WeakSolution.lean` |
| Proposition (`prop:energy_balance_weak_solution`) | `energy_balance_weak_solution` | `WeakSolution.lean` |
| Remark (Space-time Faraday formulation) | `spacetime_faraday_identity` | `WeakSolution.lean` |
| Remark (`rem:maxwell_constraints`) | `magnetic_gauss_constraint_propagation`, `total_current_div_free` | `WeakSolution.lean` |
| Theorem (`thm:selfadjoint_realization`) | `selfadjoint_realization` | `MQSSubsystem.lean` |
| Theorem (`thm:inhomogeneous_mqs_equation`) | `existsUnique_inhomogeneous_mqs`, `inhomogeneous_mqs_voc`, `inhomogeneous_mqs_energy_identity`, `inhomogeneous_mqs_apriori_estimate`, `inhomogeneous_mqs_continuous_dependence`, `inhomogeneous_mqs_linfty_estimate` | `MQSSubsystem.lean` |
| Lemma (`lem:mqs_test_function_identity`) | `mqs_test_function_identity`, `mqs_test_function_identity_faraday` | `MQSSubsystem.lean` |
| Proposition (`prop:weak_solution_voc_equivalence`) | `weak_solution_voc_equivalence`, `weakSolution_to_voc`, `voc_to_weakSolution` | `CoupledOperators.lean` |
| Lemma (`lem:basic_input_output_estimates`) | `basic_input_output_estimates`, `homogeneous_diskCurrent_estimate`, `forced_input_output_estimates`, `forced_disk_linfty_estimate`, `forced_em_linfty_estimate` | `CoupledOperators.lean` |
| Proposition (`prop:local_solvability_integral_system`) | `MaximalVoCSolution`, `existsUnique_maximal_voc_solution`, `coupledVoCSolution_unique` | `LocalSolvability.lean` |
| Theorem (`thm:weak_solvability`) | `weak_solvability`, `maximalVoCSolution_global`, `existsUnique_global_voc_solution`, `weakSolution_unique`, `exists_weakSolution_apriori_bound`, `existsUnique_globalWeakSolution` | `GlobalSolvability.lean` |
| Non-vacuity witness | `twoBallBrake`, `twoBallBrakeLossless`, `twoBallInputs`, `exists_nondegenerate_weakSolution_twoBallBrake` | `StandingHypotheses.lean`, `GlobalSolvability.lean` |

## Formalization Notes

None.
