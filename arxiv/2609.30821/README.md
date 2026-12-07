# Bounding Extreme Events in Dynamical Systems over an Infinite Time Horizon

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2609.30821v1` inside `namespace Papers.arxiv_2609_30821`.

## Formalization Notes

- **Title**: *Bounding extreme events in dynamical systems over an infinite time horizon*
- **Authors**: Karolína Sehnalová, Milan Korda
- **Source**: `arXiv:2609.30821v1` (https://arxiv.org/abs/2609.30821)

None.

## Source & Attribution

- **Title**: *Bounding extreme events in dynamical systems over an infinite time horizon*
- **Author(s)**: Karolína Sehnalová, Milan Korda
- **Copyright**: Copyright © 2026 Karolína Sehnalová, Milan Korda (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.30821 (`arXiv:2609.30821v1`); arXiv math.OC (2026).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, constructions, propositions, theorems, corollaries, remarks, exact certified-zero (`δ = 0`) algorithmic guarantees, and analytical example properties from Sections 2–6 and Appendix A of `arXiv:2609.30821v1` are formalized and verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems and zero unproved conjecture hypotheses.

Floating-point solver outputs reported in Tables 1–3 of Section 6 (`GloptiPoly`/`Mosek` SDP estimates with positive numerical tolerance `δ = 5 × 10⁻⁷` and `MATLAB` `ode45` trajectory simulations) and the informal Turing-computability discussion in Section 7 are empirical/expository material outside theorem scope; all underlying dynamical systems, compactified vector fields, homogenized initial sets, exact extreme values, and theoretical relaxation bounds from Section 6 are proved analytically.

## Module Map

| Module | Paper Sections | Highlights |
|:--- |:--- |:--- |
| `Compactification.lean` | Sec. 2, Sec. 3.1 | Original & bounded-cost extreme-value problems (`origExtremeValue`, `boundedCostExtremeValue`), radial compactification homeomorphism `poincareHomeomorph` (Proposition 1), polynomial homogenization (Definition 1), ball-constraint initial-set equivalence (Assumption 1, Proposition 2), planar counterexample (Example 4), 1D equivalence (Remark 2) |
| `Reparameterization.lean` | Sec. 2.1, Sec. 3.1–3.2 | Compact semialgebraic ball extension (Remark 1), rational & time-reparameterized Poincaré dynamics (`poincareRationalField`, `poincarePolyField`), hemisphere invariance & global forward flow, infinite reparameterized blow-up time (Proposition 3), elliptic limit-cycle transient peak (Example 1) & scalar quadratic blow-up (Example 2) |
| `OccupationMeasures.lean` | Sec. 4, Sec. 4.1 | Admissible trajectories on finite/infinite horizons (Definition 2), occupation/terminal/initial measures (Definition 3), stopped-curve Borel space `StoppedCurveSpace` (Definition 4), standard weak Liouville equation (`IsLiouvilleSolution`) |
| `DiscountedLiouville.lean` | Sec. 4.2, Sec. 4.3 | Time-discounted Liouville equation (`IsDiscountedLiouvilleSolution`), artificial-clock homeomorphism `clockHomeomorph : ℝ≥0∞ ≃ₜ Set.Icc (0 : ℝ) 1`, discounted clock Liouville equation (`IsClockLiouvilleSolution`), mass balance identities, compact-state `C¹`/polynomial test admissibility (Remark 3) |
| `ClockEquivalence.lean` | Sec. 4.3 | Pushforward equivalence `discountedClockSolutionEquiv` and `discountedClockProbSolutionEquiv` between discounted and artificial-clock Liouville solutions and zero slice mass at `s = 0` (Proposition 5) |
| `SuperpositionFlow.lean` | Appendix A | McShane–Kirszbraun Lipschitz extension, smooth mollified ODE flow estimates, backward-flow pushforward inequality `B_# μ_T ≤ μ_0`, and resolvent PDE Radon measure uniqueness |
| `Superposition.lean` | Sec. 4.1, Appendix A | Infinite-horizon Superposition Principle `superposition_principle` (Theorem 1) and finite-stopping characterization when `B_# μ_T = μ_0` or `mass μ_T = mass μ_0` (Remark 5) |
| `DiscountedSuperposition.lean` | Sec. 4.2, Sec. 4.3 | Discounting equivalence `discountedLiouvilleProbEquiv` (Proposition 4), discounted & clock superposition principles `discounted_superposition_principle` (Corollary 1) and `clock_superposition_principle` (Corollary 2), finite-time hitting-trajectory extraction |
| `MomentHierarchy.lean` | Sec. 5.1, Sec. 5.2 | Poincaré level sets (`poincareSublevel`, `poincareSuperlevel`), reachability measure LP `reachabilityLP`, order-`k` Lasserre moment–SOS SDP hierarchy `momentSOSBound`, Riesz relaxation bounds `0 ≤ β(r) ≤ β_k(r) ≤ 1`, order monotonicity, exact zero-certificate soundness (Remark 4), compact state-ball confinement in original coordinates |
| `PeakBisection.lean` | Sec. 5.1, Sec. 5.2 | Converse reachability equivalence `reachabilityLP_pos_iff_exists_hit`, exact bisection convergence `bisection_convergence` to `compactExtremeValue` (Proposition 6), Algorithm 1 (`momentSOSBisectionIter`, `momentSOSOuterUpperBound`) termination and `δ = 0` certified upper-bound soundness |
| `PolynomialObservable.lean` | Sec. 5.3 | Explicit monomial and ball bounds (`polyBallBound`), original-coordinate observable reachability LP `observableReachabilityLP`, reachability equivalence, and `observableBisection_convergence` to `observableExtremeValue` |
| `VanDerPolExample.lean` | Sec. 2.1, Sec. 6 | Van der Pol oscillator (Examples 3 & 5): compactified degree-5 dynamics, homogenized initial set at `(1/2, 1/2)`, strict initial norm growth above `1/3`, and `vanDerPol_bisection_convergence` on `[1/3, 1]` |
| `DecoupledBlowupExample.lean` | Sec. 5.3, Sec. 6 | Decoupled planar system `x₁' = -x₁, x₂' = x₂²` (Example 6): blow-up on `{0} × [0, 1]` (`r* = 1`, `0 < β(r) ≤ β_k(r)` for all `k ≥ 1` and `r ∈ [0, 1)`), decaying peak `1` (`r* = 1/2`) on `[0, 1] × {0}`, and polynomial observable bisection benchmark |
