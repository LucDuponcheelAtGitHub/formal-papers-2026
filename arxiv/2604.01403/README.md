# Concentration of Stochastic System Trajectories with Time-varying Contraction Conditions (`arXiv:2604.01403v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, lemmas, theorems, proofs, and analytical control guarantees in Zishun Liu, Liqian Ma, Hongzhe Yu, and Yongxin Chen, *Concentration of Stochastic System Trajectories with Time-varying Contraction Conditions* (`arXiv:2604.01403v1`, 2026).

## Source & Attribution

- **Title**: *Concentration of Stochastic System Trajectories with Time-varying Contraction Conditions*
- **Author(s)**: Zishun Liu, Liqian Ma, Hongzhe Yu, Yongxin Chen
- **Copyright**: Copyright © 2026 Zishun Liu, Liqian Ma, Hongzhe Yu, Yongxin Chen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.01403 (`arXiv:2604.01403v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical coverage**: All definitions, assumptions, lemmas, and theorems in Sections II–V of `arXiv:2604.01403v1` are formalized inside `namespace Papers.arxiv_2604_01403`, including:
  - Problem formulation for nonlinear controlled Itô SDEs, uniform diffusion bounds, and time-varying / strong Riemannian contraction metrics (Section II);
  - Weighted spherical averaged moment generating function (AMGF) properties (Lemma 1) and single-time sub-Gaussian state concentration (Theorem 1, Section III);
  - Continuous-time affine martingales (Definition 3), Ville sublevel probability inequality (Lemma 2), and uniform trajectory-level concentration (Theorem 2, Section IV-A);
  - Deterministic Riemannian contraction decay (Eq. (25)), global non-autonomous ODE re-anchoring, and sharpened trajectory-level concentration for strongly contracting systems (Theorem 3, Section IV-B);
  - Closed-loop feedback control with Minkowski set erosion (Eq. (27)), the 6-state PVTOL dynamics and $(x, z)$-plane ellipsoid-to-disk projection bound, and a concrete two-dimensional non-diagonal time-varying joint instantiation on canonical Wiener space (Section V).
- **Empirical simulation boundary**: Numerical TVLQR gain synthesis, grid-sampled contraction rates, and the $10^4$-rollout Monte Carlo visualizations in Figures 1–2 are empirical illustrations rather than mathematical theorems; the analytical set-erosion safety theorem and 6D PVTOL $(x, z)$-plane outer-circle bound from Section V are formalized in `SafeControlCaseStudy.lean`.
- **Verified source repairs**: Three minor typographical/indexing discrepancies in Lemma 2 and Theorem 3 of `arXiv:2604.01403v1` are documented with compiling Wiener-space counterexamples and proved sharp repairs in `## Formalization Notes` below.

## Formalization Notes

1. **Section IV-A, Lemma 2 (`main.tex:265-269`, `arXiv:2604.01403v1`) — $\psi_\tau$ vs. $\xi_\tau$ in the sublevel bound numerator**:
   - *Compiled statement*: For a continuous-time affine martingale $B(Y_t, t)$ on $[0, T]$ with coefficients $a_t, b_t \ge 0$, multiplier $\xi_t = \exp(\int_t^T a_\tau\,\mathrm{d}\tau)$, and transformed process $\widetilde{B}(Y_t, t) = B(Y_t, t)\xi_t + \int_t^T b_\tau \xi_\tau\,\mathrm{d}\tau$, Lemma 2 (`main.tex:268`) writes
     $$\mathbb{P}\!\left(\widetilde{B}(Y_t, t) \le \overline{B},\ \forall t \le T\right) \ge 1 - \frac{B(v_0, 0)\xi_0 + \int_0^T b_\tau \psi_\tau\,\mathrm{d}\tau}{\overline{B}},$$
     writing the cumulative contraction rate $\psi_\tau$ inside the integral instead of the multiplier $\xi_\tau$ from $\widetilde{B}(Y_0, 0) = B(Y_0, 0)\xi_0 + \int_0^T b_\tau \xi_\tau\,\mathrm{d}\tau$.
   - *Counterexample*: `Papers.arxiv_2604_01403.affineMartingale_literal_psi_counterexample` (`Papers/arxiv_2604_01403/AffineMartingale.lean`) instantiates two-dimensional Brownian motion $Y_t = W_t$ on `MultiWienerSpace (Fin 2)` over $[0, 1]$ ($c_t = 0$, $\psi_\tau = 0$) and $B(y, t) = \|y\|^2$ with $a_t = 0$, $b_t = 2$, $B(Y_0, 0) = 0$ a.s., and $\overline{B} = 1$, where the literal $\psi_\tau$ bound evaluates to $1$ while $\mathbb{P}(\forall t \le 1,\ \widetilde{B}(Y_t, t) \le 1) = 0 < 1$.
   - *Repaired statement*: Replacing $\psi_\tau$ by $\xi_\tau$ yields $\mathbb{E}[\widetilde{B}(Y_0, 0)] / \overline{B}$ in the numerator, proved in `Papers.arxiv_2604_01403.affineMartingale_sublevel_prob` and `Papers.arxiv_2604_01403.affineMartingale_sublevel_prob_of_init_eq`. Theorem 2 already applies Lemma 2 with $a_t = 0$ ($\xi_\tau = 1$), so its formula (Eq. (17)) is unaffected.

2. **Section IV-B, Theorem 3 (`main.tex:328-332`, `arXiv:2604.01403v1`) — ceiling index $\lceil t / \Delta t \rceil$ vs. floor-clamped segment index**:
   - *Compiled statement*: Theorem 3 writes $k = \lceil t / \Delta t \rceil$ and $\Psi_t^{\Delta t} = \int_{k\Delta t}^{(k + 1)\Delta t} \bar{\sigma}_\tau^2 e^{-2\psi_\tau}\,\mathrm{d}\tau$, whereas the proof (`main.tex:349`) partitions $[0, T]$ into segments $[k\Delta t, (k + 1)\Delta t]$ for $k = 0, \dots, N - 1$ containing $t$, corresponding to $k = \min(N - 1, \lfloor t / \Delta t \rfloor)$. Under $k = \lceil t / \Delta t \rceil$, every $t \in (0, \Delta t)$ receives $k = 1$ and integrates over $[\Delta t, 2\Delta t]$.
   - *Counterexample*: `Papers.arxiv_2604_01403.stronglyContracting_literal_ceil_index_counterexample` (`Papers/arxiv_2604_01403/StronglyContractingBound.lean`) constructs a one-dimensional strongly contracting system on `MultiWienerSpace (Fin 1)` with integer ratio $N = T / \Delta t = 2$ ($T = 2$, $\Delta t = 1$, $c_t = -1 < 0$, $M_t = e^{-2(1 + A)t} I_1 \succ 0$) satisfying all standing and local hypotheses, where the literal $k = \lceil t / \Delta t \rceil$ tube probability falls strictly below $1 - \delta$.
   - *Repaired statement*: Using the floor-clamped index `subintervalIndex T Δt t = min (subintervalCount T Δt - 1) ⌊t / Δt⌋₊`, Theorem 3 holds in `Papers.arxiv_2604_01403.stronglyContracting_trajectory_bound` and `Papers.arxiv_2604_01403.stronglyContracting_trajectory_bound_divisible`.

3. **Section IV-B, Theorem 3 (Eq. (20)) & Footnote 2 (`main.tex:328-340`, `arXiv:2604.01403v1`) — unrounded $2T / (\delta \Delta t)$ vs. rounded union-bound count $2N / \delta$**:
   - *Compiled statement*: Theorem 3 allows arbitrary $\Delta t > 0$ (reaffirmed in Footnote 2 at `main.tex:340`) while writing $\log(2T / (\delta \Delta t))$ in Eq. (20) in place of the proof's union-bound factor $\log(2N / \delta)$ (`main.tex:341,369`) with $N = \max(1, \lceil T / \Delta t \rceil)$ subintervals. When $\Delta t > 2T / \delta$, $2T / (\delta \Delta t) < 1$ makes $\log(2T / (\delta \Delta t)) < 0$ even when the radicand stays non-negative.
   - *Counterexample*: `Papers.arxiv_2604_01403.stronglyContracting_literal_unrounded_ratio_counterexample` (`Papers/arxiv_2604_01403/StronglyContractingBound.lean`) instantiates the two-dimensional strongly contracting Ornstein–Uhlenbeck system $\mathrm{d}X_t = -X_t\,\mathrm{d}t + e^{-t}\,\mathrm{d}W_t$ on `MultiWienerSpace (Fin 2)` over $[0, 1]$ at $\delta = 1/2$, $\varepsilon = 1/2$, and $\Delta t = 16/3 > 0$, where $2T / (\delta \Delta t) = 3/4 > 0$ and the unrounded radicand vanishes identically, collapsing the tube radius to $0$ while $\mathbb{P}(\forall t \le 1,\ \|X_t\| \le 0) = 0 < 1/2$.
   - *Repaired statement*: Using the rounded count $N = \max(1, \lceil T / \Delta t \rceil)$ (`subintervalCount T Δt`) in $\log(2N / \delta)$ with endpoints clamped to $[0, T]$, Theorem 3 holds for every $\Delta t > 0$ (`Papers.arxiv_2604_01403.stronglyContracting_trajectory_bound`) and specializes verbatim to $\log(2T / (\delta \Delta t))$ whenever $T = N \Delta t$ for integer $N \ge 1$ (`Papers.arxiv_2604_01403.stronglyContracting_trajectory_bound_divisible`).

## Module Map

All paper-specific declarations reside in `namespace Papers.arxiv_2604_01403` and are exported by `Papers/arxiv_2604_01403.lean`:

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2604_01403/Defs.lean` | `ControlledItoSDE`, `stateAt`, `AssociatedTrajectories`, `HasUniformDiffusionBound`, `IsTimeVaryingContracting`, `IsStronglyContracting`, `IsSingleTimeConcentrationBound`, `IsTrajectoryConcentrationBound`, `epsOne`, `epsTwo`, `effectiveDiffusionBound`, `cumulativeContractionRate`, `scaledDiffusionEnergy`, `singleTimeRadius`, `trajectoryTubeRadius`, and Lemma 1 (`amgf_eq_of_weightedNorm_eq`, `amgf_le_of_weightedNorm_le`, `amgf_lower_bound`, `amgf_subgaussian_concentration`). |
| `Papers/arxiv_2604_01403/SingleTimeCalculus.lean` | Segment quadratic contraction bound (`contraction_segment_quadratic_bound`), spherical diffusion second-order trace bound (`diffusion_sphere_second_order_le`), and global $C^1$ compact-interval extensions (`tangentExtendReal`). |
| `Papers/arxiv_2604_01403/AmgfSupermartingale.lean` | Adapted-flow and deterministic-flow stopped AMGF exponential-multiplier supermartingale theorems (`amgfExpMultiplierFlow_stopped_supermartingale`, `amgfExpMultiplier_stopped_supermartingale`). |
| `Papers/arxiv_2604_01403/SingleTimeBound.lean` | Theorem 1 (`singleTime_concentration_bound`). |
| `Papers/arxiv_2604_01403/AffineMartingale.lean` | Definition 3 (`IsAffineMartingale`), Lemma 2 (`affineMartingale_sublevel_prob`, `affineMartingale_sublevel_prob_of_init_eq`), and counterexample `affineMartingale_literal_psi_counterexample`. |
| `Papers/arxiv_2604_01403/TrajectoryBound.lean` | Theorem 2 (`trajectory_concentration_bound`, `trajectory_concentration_bound_flow`). |
| `Papers/arxiv_2604_01403/DeterministicContraction.lean` | Deterministic contraction decay (`deterministic_contraction_weightedNorm_le`, `deterministic_strongContraction_weightedNorm_le`, Eq. (25)), global non-autonomous ODE re-anchoring (`exists_reanchoredODEFlow`), and segment concentration (`reanchored_segment_concentration_bound`). |
| `Papers/arxiv_2604_01403/StronglyContractingBound.lean` | Subinterval discretization (`subintervalCount`, `subintervalIndex`, `subintervalStart`, `subintervalEnd`, `segmentDiffusionEnergy`, `stronglyContractingTubeRadius`), Theorem 3 (`stronglyContracting_trajectory_bound`, `stronglyContracting_trajectory_bound_divisible`), and Wiener-space counterexamples (`stronglyContracting_literal_unrounded_ratio_counterexample`, `stronglyContracting_literal_ceil_index_counterexample`). |
| `Papers/arxiv_2604_01403/SafeControlCaseStudy.lean` | Section V feedback-controlled SDEs (`FeedbackControlledSDE`, `closedLoopSDE`), Minkowski set-erosion safety (`setErosion_trajectory_safety`, `euclideanSetErosion_trajectory_safety`, Eq. (27)), 6D PVTOL model and $(x, z)$-projection bound (`PVTOLAircraft`, `standardPVTOLAircraft`, `pvtolDrift`, `pvtolPositionProjection_norm_le`), and 2D non-diagonal time-varying joint instantiation (`stronglyContracting_joint_witness_fin_two`). |

### Reusable `PaperLib` Prerequisites Used

- `PaperLib.Probability.Concentration.AveragedMGF.Basic` and `PaperLib.Probability.Concentration.AveragedMGF.Barrier`: weighted Euclidean norms, spectral bounds, spherical averaged moment generating functions, power-series Bessel kernel, and sub-Gaussian barrier concentration.
- `PaperLib.Probability.StochasticCalculus.ItoFormula.FilteredMultiItoProcess.Basic`, `Formula`, and `Shift`: multi-dimensional filtered Itô processes, multidimensional $C^2$ Itô formula, deterministic stopping, supermartingale drift criteria, and time-shifted filtrations.
- `PaperLib.Probability.Martingale.ContinuousSupermartingale`: continuous-time Ville maximal inequality for non-negative right-continuous supermartingales.
- `PaperLib.MeasureTheory.OptimalTransport.TransportFlow`: global Picard–Lindelöf flow for time-dependent spatially Lipschitz ODEs.
- `PaperLib.Probability.HypoellipticDiffusion.WienerSpace` and `PaperLib.Probability.StochasticDifferentialEquation.LipschitzPicard`: canonical multi-dimensional Wiener space, filtration, Gaussian increments, independent increment $\sigma$-algebras, and its `IsFilteredIndepPreBrownian` coordinate instance.
