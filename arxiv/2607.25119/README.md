# Score-Based Stabilization for Time-Dependent Problems (`arXiv:2607.25119v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical framework, probabilistic score-matching identities,
planar harmonic-oscillator model problem, and Hilbert-space conditional manifold stability theory
of **Eshed Gal, Eldad Haber, and Uri Ascher**, *"Score-Based Stabilization for Time-Dependent
Problems"* (`arXiv:2607.25119v1`), inside `namespace Papers.arxiv_2607_25119`.

## Source & Attribution

- **Title**: *Score-Based Stabilization for Time-Dependent Problems*
- **Author(s)**: Eshed Gal, Eldad Haber, Uri Ascher
- **Copyright**: Copyright © 2026 Eshed Gal, Eldad Haber, Uri Ascher (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.25119 (`arXiv:2607.25119v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations in `Papers/arxiv_2607_25119.lean` and `Papers/arxiv_2607_25119/*.lean` are proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external
megatheorems or assumed open conjectures.

The formalization covers the mathematical definitions, analytical derivations, lemmas, theorems,
concrete unit-circle example, and theoretical remarks of `arXiv:2607.25119v1` (Sections 3–4 and
Appendix A). Empirical U-Net training runs, PDEBench numerical experiments, and GPU execution-time
comparisons in Section 5 and Appendices B–G are experimental evaluations outside formal theorem
scope.

## Module Map

- `Papers/arxiv_2607_25119.lean`: Public umbrella module exporting the formalization.
- `Papers/arxiv_2607_25119/Defs.lean`: Two-stage predictor-stabilizer recursion, invariant
  post-projections, metric manifold distance residual `constraintResidual`, Riesz-gradient score
  `logDensityScore`, negative log-density energy `negLogDensityEnergy`, local density ascent,
  score-flow ODE dissipation and forward-Euler local consistency, `gradStabilizer`, `energyBasin`,
  and `contractionFactor`.
- `Papers/arxiv_2607_25119/ScoreMatching.lean`: Isotropic Gaussian conditional density on
  `EuclideanSpace ℝ (Fin d)`, exact conditional score formulas, Tweedie's posterior-mean identity,
  posterior conditional-score expectation identity, equivalence of the implicit and explicit
  variance-rescaled denoising score matching (DSM) losses, and conditional-score `L²`
  orthogonality proving unique global optimality of the noise-smoothed score.
- `Papers/arxiv_2607_25119/ManifoldContraction.lean`: Preservation of `O(h^p)` order of accuracy
  under neighborhood-Lipschitz manifold-fixing score corrections (including `K`-step iterated
  forward-Euler score maps), one-step distance bound `L_h ε + C h^q` for flow-consistent
  predictors, and gradient-stabilization energy/distance contraction on Polyak–Łojasiewicz sublevel
  basins under global and convex-domain `L`-smoothness.
- `Papers/arxiv_2607_25119/ManifoldStability.lean`: Trajectory-level and state-space uniform
  conditional manifold stability over all time steps `j : ℕ`, coupled with flow-consistent
  numerical predictors under global and convex-domain `L`-smoothness.
- `Papers/arxiv_2607_25119/CircleModel.lean`: Planar harmonic oscillator `dx / dt = A x` on
  `EuclideanSpace ℝ (Fin 2)`, unit-circle manifold `{x : ‖x‖² = 1}` with exact residual
  `|‖x‖ - 1|`, norm-preserving rotation flow, forward-Euler polar form, discrete radius growth
  `√(1 + h²) ‖x‖`, outward spiral divergence, and global `h²` local truncation error bound.
- `Papers/arxiv_2607_25119/CircleEnergies.lean`: Quartic potential `U(x) = (1 / 4) (‖x‖² - 1)²`,
  radial score field `s(x) = -(‖x‖² - 1) • x`, Gibbs density `exp(-U(x))`, annular sublevel basin
  sandwich/PL/closed-ball Lipschitz bounds, and globally `(1 + √2)`-smooth radial energy
  `circleGlobalEnergy`.
- `Papers/arxiv_2607_25119/CircleStability.lean`: Concrete unit-circle instantiations of
  second-order accuracy preservation, one-step Euler residual growth, manifold contraction,
  parametric and concrete numerical conditional manifold stability (including single-step `K = 1`
  stabilization contrasted with Euler divergence), and constructive separation between uniform
  manifold proximity and long-time pointwise trajectory tracking due to angular phase lag
  `arctan h < h`.
