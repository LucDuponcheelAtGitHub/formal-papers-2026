# Oscillating Solutions to the Mean-Field Langevin Descent-Ascent Flow

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jean-Christophe Mourrat and Loucas Pillaud-Vivien, *Oscillating solutions to the mean-field Langevin descent-ascent flow* (`arXiv:2604.11134`, `arXiv math.OC (2026)`, submitted `2026-04-13`, compiled source `wasserstein_gda.tex`).

## Source & Attribution

- **Title**: *Oscillating solutions to the mean-field Langevin descent-ascent flow*
- **Author(s)**: Jean-Christophe Mourrat, Loucas Pillaud-Vivien
- **Copyright**: Copyright © 2026 Jean-Christophe Mourrat, Loucas Pillaud-Vivien (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.11134 (`arXiv:2604.11134v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All definitions, propositions, theorems, and proofs in `namespace Papers.arxiv_2604_11134` are proved with zero `sorry`s solely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms or `megatheorem`s.
- All compiled mathematical claims of `wasserstein_gda.tex` (Theorems 1.1 and 3.3, Propositions 2.1, 2.2, 2.4, 3.1, and 3.2, and all supporting equations `(1.3)–(1.5)`, `(2.1)–(2.13)`, `(3.1)–(3.14)`) are formalized faithfully on canonical `EuclideanSpace ℝ (Fin 2)`, `Metric.infDist`/`Metric.nearestPointProj`, `MeasureTheory.ProbabilityMeasure`, and `ProbabilityTheory.IsItoProcess` carriers.
- Joint non-vacuity is witnessed constructively in `MainResults.lean`:
  - `deterministic_limitCycle_init_satisfies_bootstrap` verifies that deterministic initializations on the limit cycle $\mathscr{C}_\alpha$ satisfy all initial bootstrap hypotheses simultaneously;
  - `exists_det_mfl_da_solution` constructs a canonical two-dimensional Wiener-space `IsMFLDASolution` at $\varepsilon = 0$ with genuinely independent Brownian drivers `(B, B')`;
  - `exists_wiener_diffusion_witness` constructs genuine `IsItoProcess` diffusion drivers $(\sqrt{2\varepsilon}\,B, \sqrt{2\varepsilon}\,B')$ for every $\varepsilon \ge 0$ with $(\sqrt{2\varepsilon})^2 = 2\varepsilon$.
- Section 4 of the source paper reports numerical Euler–Maruyama particle simulations and plots (`Figures/eps_small/*`, `Figures/eps_large/*`), which are experimental illustrations containing no formal mathematical claims.

## Module Map

| Module | Summary |
| --- | --- |
| `Papers/arxiv-2604.11134.lean` | Root umbrella re-exporting all 13 paper modules |
| `Papers/arxiv-2604.11134/Defs.lean` | Payoff `(1.3)`, trapping annulus `(1.5)`, drift `driftVec` `(2.2)`, Jacobian/Lipschitz/symmetry identities, deterministic ODE predicates `(2.1)`, and `IsMFLDASolution` `(1.4)` |
| `Papers/arxiv-2604.11134/DeterministicODE.lean` | Global forward well-posedness, radial differential identity `(2.4)` and comparison bounds, trapping annulus invariance and attraction, polar lift `(r, θ)`, angular velocity `(2.5)`, and Grönwall Lipschitz stability |
| `Papers/arxiv-2604.11134/PoincareMap.lean` | First-return Poincaré map on `[3, 6]` and strict contraction of $v \mapsto r_{\mathrm{ret}}(v^{-1/2})^{-2}$ on `[1/6, 1/3]` |
| `Papers/arxiv-2604.11134/LimitCycle.lean` | Unique limit cycle $\mathscr{C}_\alpha$, period bounds `(2.3)`, global attraction, winding number `1` (Proposition 2.1), $\pi/2$-symmetry, and coordinate averages `(2.6)–(2.7)` (Proposition 2.2) |
| `Papers/arxiv-2604.11134/Lyapunov.lean` | Normal quadratic form `(2.11)–(2.13)`, uniform positive Federer reach for periodic orbits in $\mathcal{A}$, and squared-distance Lyapunov contraction (Proposition 2.4) |
| `Papers/arxiv-2604.11134/MomentHelpers.lean` | Moment inequalities, barrier comparison, `timeMeasure`/`Ioc` integral bridges, Itô expectation/power rules, and cubic-dissipative drift bounds |
| `Papers/arxiv-2604.11134/MomentPropagation.lean` | Uniform-in-time $L^{2m}$ moment propagation via localization, Fatou's lemma, and smooth cutoffs, plus Itô integral and derivative identities for powers |
| `Papers/arxiv-2604.11134/CenteredDynamics.lean` | Mean-field ODE `(3.3)`, centered fluctuation SDE `(3.4)`, and exact second/third centered moment Itô derivatives `(3.5)` |
| `Papers/arxiv-2604.11134/MomentBounds.lean` | Uniform-in-$\alpha$ second moment bound (Proposition 3.1, `(3.1)`) and all even centered moment bounds (Proposition 3.2, `(3.5)–(3.6)`) |
| `Papers/arxiv-2604.11134/BootstrapVariance.lean` | Interpolation from even moments, initial variance/moment setup, and centered variance barrier over one period (Theorem 3.3, Step 1, `(3.10)`) |
| `Papers/arxiv-2604.11134/BootstrapTracking.lean` | Squared-distance Lyapunov barrier (Step 2, `(3.11)`), Grönwall tracking along $\mathscr{C}_\alpha$ (Step 3, `(3.9)`, `(3.12)–(3.13)`), and period-averaged coordinate bounds `(3.14)` |
| `Papers/arxiv-2604.11134/Bootstrap.lean` | Single-component third/second-moment variance contraction (Step 4), full inductive bootstrap theorem (Theorem 3.3, `(3.7)–(3.9)`), and all-time consequences |
| `Papers/arxiv-2604.11134/MainResults.lean` | Main non-convergence and limit-cycle tracking theorem (Theorem 1.1) and constructive 2D Wiener-space witnesses |

## Theorem & Definition Index

All identifiers below live in `Papers.arxiv_2604_11134`.

| Paper Reference | Source Reference | Lean Declaration(s) | Module |
| --- | --- | --- | --- |
| Payoff `(1.3)`, Annulus `(1.5)`, MFL-DA SDE `(1.4)` | Eqs. (1.3), (1.5), (1.4), (2.2) | `payoff`, `annulus`, `driftVec`, `IsDetTrajectory`, `IsMFLDASolution` | `Defs.lean` |
| Deterministic ODE `(2.1)–(2.2)`, `(2.4)–(2.5)` | Eqs. (2.1), (2.4), (2.5) | `existsUnique_forwardDetTrajectory`, `detTrajectory_mem_annulus_of_mem`, `detAngle_deriv_eq_sin_four` | `DeterministicODE.lean` |
| Proposition 2.1 (`(2.3)`) | Prop. 2.1, Eq. (2.3) | `poincareReturnInvSq_contractingWith`, `limitCycle_exists_unique` | `PoincareMap.lean`, `LimitCycle.lean` |
| Proposition 2.2 (`(2.6)–(2.7)`) | Prop. 2.2, Eqs. (2.6)–(2.7) | `square_average_limitCycle` | `LimitCycle.lean` |
| Proposition 2.4 (`(2.8)–(2.13)`) | Prop. 2.4, Eqs. (2.8), (2.9), (2.11) | `uniform_federerReach_of_periodicOrbit`, `lyapunov_drift_bound_of_periodicOrbit` | `Lyapunov.lean` |
| Proposition 3.1 (`(3.1)`) | Prop. 3.1, Eq. (3.1) | `second_moment_control`, `mean_norm_sq_le_eight` | `MomentBounds.lean` |
| Centered SDE & moment identities (`(3.2)–(3.5)`) | Eqs. (3.2)–(3.5) | `hasDerivWithinAt_meanProcess_X`, `hasDerivWithinAt_meanProcess_Y`, `centered_isItoProcess_X`, `centered_isItoProcess_Y`, `hasDerivWithinAt_centered_sq_X`, `hasDerivWithinAt_centered_sq_Y`, `hasDerivWithinAt_centered_cube_X`, `hasDerivWithinAt_centered_cube_Y` | `CenteredDynamics.lean` |
| Proposition 3.2 (`(3.5)–(3.6)`) | Prop. 3.2 | `centered_even_moment_bounds` | `MomentBounds.lean` |
| Theorem 3.3 (`(3.7)–(3.14)`) | Thm. 3.3, Eqs. (3.7)–(3.9) | `bootstrap_step1_variance`, `bootstrap_step2_dist`, `bootstrap_step3_cycle_tracking`, `bootstrap_induction`, `bootstrap_all_times` | `BootstrapVariance.lean`, `BootstrapTracking.lean`, `Bootstrap.lean` |
| Theorem 1.1 | Thm. 1.1 | `main_oscillating_mfl_da` | `MainResults.lean` |
| Non-vacuity witnesses | — | `deterministic_limitCycle_init_satisfies_bootstrap`, `exists_det_mfl_da_solution`, `exists_wiener_diffusion_witness` | `MainResults.lean` |

## Formalization Notes

Source paper: Jean-Christophe Mourrat and Loucas Pillaud-Vivien, *Oscillating solutions to the mean-field Langevin descent-ascent flow* (`arXiv:2604.11134`, `wasserstein_gda.tex`).
