# Formalization of *Pulse desynchronization of neural populations by targeting the centroid of the limit cycle in phase space* (`arXiv:2603.12878v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Two minor statement discrepancies were identified in Appendix A of `main_2026_03_05.tex` (`arXiv:2603.12878v1`, Section `app`: *Propagation of chaos*). Both counterexamples and the amended statements are formalized in [Errata.lean](Papers/arxiv_2603_12878/Errata.lean).

1. **Missing dissipative cubic sign assumption ($\delta \le 0$) in the Appendix A theorem statement (`arXiv:2603.12878v1`, Appendix A, lines 374–407)**
   - **Note**: The theorem statement in Appendix A omits the hypothesis $\delta \le 0$ on the cubic coefficient $\delta$ (whereas line 467 of its proof invokes $\delta < 0$, and the numerical benchmark uses $\delta = -1/3$). When $\delta > 0$, solutions to the coupled FitzHugh–Nagumo ODE system need not exist globally on $[0, T]$.
   - **Counterexample**: For $N = 1$, parameter tuple $(\xi, \delta, \nu, \varepsilon, \alpha, \beta, \gamma, \mu, \sigma) = (0, 1, 0, 0, 0, 0, 0, 0, 0)$ (`blowupTestParams`), deterministic initial data $x_0(0) = 1$, $y_0(0) = 0$, and any $I_0 \in \mathbb{R}$, any solution on $[0, 1]$ satisfies $x_0'(t) = x_0(t)^3$, whose unique local solution $x_0(t) = (1 - 2t)^{-1/2}$ blows up at $t = 1/2$ (`not_exists_particleSolution_of_delta_pos`).
   - **Formalization**: Adding $\delta \le 0$ ensures global existence, uniqueness, and propagation of chaos on every finite interval $[0, T]$ (`existsUnique_particleSolution`, `existsUnique_meanFieldSolution`, `propagation_of_chaos_bound`, `propagation_of_chaos`).

2. **Sign restriction in the integrating-factor exponential bound (`arXiv:2603.12878v1`, Appendix A, proof line 467)**
   - **Note**: Proof line 467 claims that for $\delta < 0$ and $0 < s < t < T$,
     $$\exp\left(\int_s^t \bigl(\xi + \delta (x_i(r)^2 + x_i(r)\hat{x}_i(r) + \hat{x}_i(r)^2)\bigr)\,dr\right) \le e^{\xi T}.$$
     When $\xi < 0$ and $t - s < T$, multiplying $\xi < 0$ by $t - s < T$ gives $\xi(t - s) > \xi T$, so the inequality reverses whenever the quadratic term vanishes or is small. (In the paper's benchmark regime, $\xi = 1 > 0$, where $e^{\xi(t-s)} \le e^{\xi T}$ holds.)
   - **Counterexample**: Taking $\xi = -1$, $\delta = -1$, $T = 2$, $u = v \equiv 0$, and either $(s, t) = (0, 1)$ (`exp_integral_bound_negative_xi_counterexample`) or $(s, t) = (1/2, 1)$ (`exp_integral_bound_negative_xi_strict_counterexample`) gives $\exp(\int_s^t \xi\,dr) = e^{-1/2} > e^{-2} = e^{\xi T}$.
   - **Formalization**: Replacing $e^{\xi T}$ with $\exp(\max(\xi, 0)\,T)$ yields an unconditional bound valid for all $\xi \in \mathbb{R}$, all $\delta \le 0$, all $0 \le s \le t \le T$, and all continuous trajectories (`exp_integral_bound_repaired`).

## Source & Attribution

- **Title**: *Pulse desynchronization of neural populations by targeting the centroid of the limit cycle in phase space*
- **Author(s)**: Ramón Guevara, Marco Zenari, Giorgio Nicoletti, Elisa Marini, Samir Suweis, Sandro Azaele, Marco Formentin
- **Copyright**: Copyright © 2026 Ramón Guevara, Marco Zenari, Giorgio Nicoletti, Elisa Marini, Samir Suweis, Sandro Azaele, Marco Formentin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.12878 (`arXiv:2603.12878v1`); arXiv q-bio.NC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory formalizes the mathematical definitions, analytical identities, return-time asymptotics, global well-posedness results, and propagation-of-chaos theorem of `arXiv:2603.12878v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.

**Scope boundaries**:
- All analytical definitions and theorems in Sections 2, 3.1, 3.2.1–3.2.2, and Appendix A are formalized unconditionally under standard Lean axioms.
- Numerical simulations and figures in Sections 2.1 and 3.2.1–3.2.2 (coupled FitzHugh–Nagumo phase-space snapshots and ensemble-mean time series, interpolated first-return-time heatmaps, and depressed cubic discriminant plots) are empirical/numerical and outside the scope of deductive proof.
- The coupled $N$-particle system and McKean–Vlasov limit in Appendix A are formalized for random i.i.d. initial conditions $(x_{i,0}, y_{i,0})$ and quenched standard Gaussian currents $I_i \sim \mathcal{N}(0, 1)$ under the dissipative cubic hypothesis $\delta \le 0$ (required for global existence and exponential bounds; see `## Formalization Notes`).

## Section-to-Module Map

| Paper Section | Content | Lean Module |
|:--- |:--- |:--- |
| Section 2, Eq. `(1)–(2)` & Section 3.2.2 | Coupled $N$-particle FitzHugh–Nagumo ODEs, McKean–Vlasov mean-field equations, synchronous subspace, and benchmark parameter sets | [Model.lean](Papers/arxiv_2603_12878/Model.lean) |
| Section 3.1 | Wire centroid, signed area, area centroid, Cesàro time average, reparametrization invariance, covariance identity, separation counterexample, convex hull & $C^1$ bounds | [Centroid.lean](Papers/arxiv_2603_12878/Centroid.lean) |
| Sections 3.2.1–3.2.2 | First return time to limit-cycle neighborhood, zero-noise horizontal return ODE, cubic discriminant, partial-fraction logarithmic formula, divergence at $X_0 \to r_1^+$ | [ReturnTime.lean](Papers/arxiv_2603_12878/ReturnTime.lean) |
| Appendix A (Step 1) | Global well-posedness, Lyapunov energy estimate, initial-data Lipschitz continuity, and $L^1$ mean-field stability for the mean-field-driven FitzHugh–Nagumo ODE | [DrivenMeanFieldODE.lean](Papers/arxiv_2603_12878/DrivenMeanFieldODE.lean) |
| Appendix A (Step 2) | Global existence, uniqueness, and initial-data Lipschitz continuity for the coupled $N$-particle FitzHugh–Nagumo ODE system | [ParticleODE.lean](Papers/arxiv_2603_12878/ParticleODE.lean) |
| Appendix A (Step 3) | Global existence and uniqueness of the self-consistent McKean–Vlasov mean-field solution via Bielicki-weighted contraction mapping | [MeanFieldFixedPoint.lean](Papers/arxiv_2603_12878/MeanFieldFixedPoint.lean) |
| Section 3.2.2 & Appendix A | Quantitative $O(1/\sqrt{N})$ and asymptotic propagation of chaos in $L^1(\Omega; L^\infty([0, T]))$ and benchmark non-vacuity check | [MeanFieldODE.lean](Papers/arxiv_2603_12878/MeanFieldODE.lean) |
| Appendix A (Formalization notes) | Finite-time blow-up counterexample for $\delta > 0$, negative-$\xi$ integrating-factor counterexamples, and amended bound | [Errata.lean](Papers/arxiv_2603_12878/Errata.lean) |
| Root export | Umbrella module re-exporting all formalization modules | [../arxiv-2603.12878.lean](Papers/arxiv_2603_12878/) |

## Key Declarations

- **Phase-Space Averages (`Centroid.lean`)**: `wireCentroid`, `signedArea`, `areaCentroid`, `timeAverage`, `tendsto_cesaro_timeAverage_of_periodic`, `wireCentroid_comp_reparam`, `wireCentroid_comp_reparam_rev`, `wireCentroid_eq_timeAverage_of_const_speed`, `wireCentroid_sub_timeAverage_eq`, `exists_periodic_curve_wireCentroid_ne_timeAverage`, `wireCentroid_mem_convexHull`, `norm_wireCentroid_sub_le`.
- **Return-Time Analysis (`ReturnTime.lean`)**: `returnTime`, `le_returnTime_of_lipschitz`, `horizontalDrift`, `returnTime_eq_integral_inv_horizontalDrift`, `exists_three_distinct_roots_horizontalDrift`, `returnTime_eq_sum_log`, `integral_inv_horizontalDrift_strictAntiOn`, `tendsto_integral_inv_horizontalDrift_atTop`, `benchmark_cubicDiscriminant_mem_Icc`.
- **Well-Posedness & Propagation of Chaos (`DrivenMeanFieldODE.lean`, `ParticleODE.lean`, `MeanFieldFixedPoint.lean`, `MeanFieldODE.lean`)**: `existsUnique_drivenMeanFieldODE`, `drivenMeanFieldODE_lipschitz_in_mean_of_sol`, `existsUnique_particleSolution`, `existsUnique_meanFieldSolution`, `norm_meanFieldCurve_le`, `particle_sub_meanField_sup_bound`, `pocConst`, `propagation_of_chaos_bound`, `propagation_of_chaos`, `propagation_of_chaos_nonvacuous_benchmark`.
