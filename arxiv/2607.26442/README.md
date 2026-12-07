# Global Exponential Stabilization of the Kinematic Bicycle Model of a Car in Polar Coordinates

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of the mathematical definitions, backstepping coordinate transformations,
feedback control laws, Lyapunov stability analysis, output bounds, Cartesian attractivity, and
parallel-parking benchmarks from Velimir Todorovski, Kwang Hak Kim, Alessandro Astolfi, and
Miroslav Krstic (`arXiv:2607.26442v2`).

## Source & Attribution

- **Title**: *Global Exponential Stabilization of the Kinematic Bicycle Model of a Car in Polar Coordinates*
- **Author(s)**: Velimir Todorovski, Kwang Hak Kim, Alessandro Astolfi, Miroslav Krstic
- **Copyright**: Copyright © 2026 Velimir Todorovski, Kwang Hak Kim, Alessandro Astolfi, Miroslav Krstic (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.26442 (`arXiv:2607.26442v2`); arXiv eess.SY (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, intermediate transformations, theorem statements, propositions,
corollaries, and proved analytic remarks from Sections 2–5 of `CDC_Bicycle_Version2.tex`
(`arXiv:2607.26442v2`) are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero `sorry`s and zero custom axioms, within the scope documented below.

### Scope Boundaries

- Section 1 reviews prior literature (Brockett–Ryan–Coron–Rosier necessary conditions and chained
  forms); these background citations are not re-proved here. Note that for the Cartesian
  corollary (Corollary 1 / Remark 3), the formalization proves global Lagrange stability and
  uniform exponential attractivity (`cartesian_exp_attractivity` and
  `cartesian_global_lagrange_and_attractivity`) by lifting through the polar closed-loop flow;
  the classical Lyapunov-instability claim in Cartesian coordinates is topological/obstruction-based.
- Section 5 numerical trajectory plots are verified analytically through explicit existence of the
  exact forward ODE solutions satisfying the closed-loop Cartesian and polar bicycle equations
  together with the Theorem 1 / Corollary 1 exponential decay rates (`λ = 0.24` forward and
  `λ = 0.4` reverse) and the rate-`2λ` attraction to the positive velocity manifold
  `v = k₁ N(k₂ δ) ρ`.

## Section-to-Module Mapping

| Paper Section / Result | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2: Cartesian model `(1)`, polar model `(2)`, Table 1, $\mathcal{S}$ `(3)`, norm `(4)` | `Papers.arxiv_2607_26442.Models` | `cartesianBicycleWheelField`, `cartesianBicycleField`, `polarBicycleField`, `polarStateSpace`, `polarStateNorm`, `cartesianToPolar`, `polarToCartesian`, `isForwardODESolFrom_cartesian_of_polar`, `isForwardODESolFrom_polar_of_cartesian_slitPlane` |
| Section 3: $\psi_1, \psi_2$ `(5)`–`(6)`, $N(s)$ `(9)`, strict-feedback forms `(7)`, `(10)`–`(19)`, laws `(21)`–`(22)` | `Papers.arxiv_2607_26442.Backstepping` | `psi1`, `psi2`, `normFactor`, `polarToBackstep1`, `polarToBackstep2`, `polarToNormalized`, `normalizedToPolar`, `steeringLaw`, `accelFirstLaw`, `tildeAccelLaw`, `tildeVarphiLaw`, `hatAccelLaw`, `closedLoopSteering`, `closedLoopAccel`, `normalizedClosedLoopField`, `polarClosedLoopField` |
| Section 3: $C^\infty$ smoothness and forward ODE equivalences `(2) ↔ (11) ↔ (14) ↔ (20)` | `Papers.arxiv_2607_26442.NormalizedDynamics` | `contDiff_normalizedClosedLoopField`, `locallyLipschitz_normalizedClosedLoopField`, `isForwardODESolFrom_normalizedClosedLoop_of_polarClosedLoop`, `isForwardODESolFrom_polarClosedLoop_of_normalizedClosedLoop` |
| Section 4.1: Theorem 1 `(23)`, Remark 1, Lyapunov function `V` `(24)`, derivatives `(25)`–`(26)`, forward invariance | `Papers.arxiv_2607_26442.NormalizedStability` | `lyapunovV`, `lyapunovV_deriv_openLoop`, `lyapunovV_deriv_closedLoop`, `decayRate`, `existsUnique_normalizedClosedLoop_sol`, `isForwardInvariant_normalizedClosedLoop_polarStateSpace`, `existsUnique_polarClosedLoop_sol`, `normalized_exp_stability`, `normalized_classKL_stability`, `lyapunovV_is_strict_CLF` |
| Section 4.2: Proposition 1 `(28)`–`(30)`, Remark 2, pointwise polynomial bounds `(37)`–`(43)` | `Papers.arxiv_2607_26442.OutputBounds` | `polarOutputConst`, `steeringConst`, `accelConst`, `polarStateNorm_normalizedToPolar_le`, `abs_closedLoopSteering_le`, `abs_closedLoopAccel_le`, `polar_output_exp_stability`, `normalized_norm_blowup_witness`, `closedLoopSteering_tendsto_zero`, `closedLoopAccel_tendsto_zero`, `normalized_velocity_large_transient` |
| Sections 4.3 & 5: Corollary 1 `(44)`–`(45)`, Remark 3, positive velocity manifold attraction, parking benchmarks | `Papers.arxiv_2607_26442.OutputAndCartesian` | `cartesianInitialScale`, `cartesianStateNorm`, `cartesianOutputConst`, `cartesianStateNorm_polarToCartesian_le`, `polarStateNorm_initial_le_cartesianInitialScale`, `cartesian_exp_attractivity`, `cartesian_exp_attractivity_of_slitPlane`, `cartesian_global_lagrange_and_attractivity`, `velocity_attracted_to_positive_manifold`, `parallelParkingForwardSpec`, `parallelParkingReverseSpec` |
