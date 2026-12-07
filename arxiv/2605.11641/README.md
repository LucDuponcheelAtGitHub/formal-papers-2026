# The Newton's problem assuming non-constant density of the fluid

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Rafael López, *"The Newton's problem assuming non-constant density of the fluid"* (`arXiv:2605.11641v1`, submitted 2026-05-12), covering the compiled TeX manuscript `newton-variant-revised-for-arxiv.tex` (lines 1–305 up to `\end{document}`) and Figure 1 (`fig11.pdf` and `fig12.pdf`).

## Source & Attribution

- **Title**: *The Newton's problem assuming non-constant density of the fluid*
- **Author(s)**: Rafael López
- **Copyright**: Copyright © 2026 Rafael López (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.11641 (`arXiv:2605.11641v1`, 2026-05-12); arXiv math.AP (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Certified Numerical Values

- **Namespace & Carriers**: All declarations lie inside `namespace Papers.arxiv_2605_11641` and are built on canonical `Mathlib` and `TauCeti` calculus, inner-product-space, Bochner-integration, and ODE carriers.
- **Compiled Scope**: All compiled definitions, equations, theorems, proofs, and mathematical remarks in Sections 1–2 (`newton-variant-revised-for-arxiv.tex`, lines 1–245) and Figure 1 (`fig11.pdf`, `fig12.pdf`) are formalized. Uncompiled draft notes after `\end{document}` (lines 306–340) are excluded, and Section 3 (Conclusion and outlook) is prose summarizing Theorems 2.1 and 2.2.
- **Certified Numerical Values**: Beyond proving finite blowup at `maximalRadius` and `maximalTerminalHeight`, `MaximalEnclosures.lean` proves rigorously in Lean (via Bernstein polynomial sub- and supersolutions) that `1.230 < maximalRadius < 1.231` and `0.228 < maximalTerminalHeight < 0.229`.

## Formalization Notes

Four mathematical discrepancies in Section 2 of `newton-variant-revised-for-arxiv.tex` (`arXiv:2605.11641v1`) are verified via compiling standard-Lean-axioms counterexamples in `namespace Papers.arxiv_2605_11641` and paired with sharp repairs that keep Theorems 2.1 and 2.2 intact:

1. **Printed phase-plane domain `Θ` includes singular lines (`newton-variant-revised-for-arxiv.tex:222`, `arXiv:2605.11641v1`)**:
   - *Source statement*: Up to `2π`-vertical shifts, Eq. (9) is stated on `Θ = {(x, θ) : x ∈ ℝ, θ ∈ (-π/6, π/6) ∪ (π/6, π + π/6)}`.
   - *Discrepancy & counterexample*: The denominator `2 x (2 cos(2θ) - 1)` in Eq. (9) vanishes along `x = 0` and wherever `cos(2θ) = 1/2`, which inside `(π/6, π + π/6)` includes the interior line `θ = 5π/6` (in `fig11.pdf`, the plotted vertical range stops just above `π/2`, below `5π/6`). `Papers.arxiv_2605_11641.five_pi_div_six_notMem_phasePlaneDomain` proves `(x, 5 * Real.pi / 6) ∉ phasePlaneDomain` for every `x : ℝ`.
   - *Verified repair*: `phasePlaneDomain` (`x ≠ 0 ∧ 2 * Real.cos (2 * θ) - 1 ≠ 0`) and `phasePlaneFundamentalStrip` remove the singular loci, on which `contDiffOn_phasePlaneVec`, `exists_local_isPhasePlaneSolOn_Icc`, and `isPhasePlaneSolOn_eqOn_Ioo` hold.

2. **Sign reversal in the desingularized system Eq. (10) (`newton-variant-revised-for-arxiv.tex:225-231`, `arXiv:2605.11641v1`)**:
   - *Source statement*: Multiplying Eq. (9) by `2 x (2 cos(2θ) - 1)` is written in Eq. (10) with `θ' = cos θ (sin(2θ) + (cos(2θ) - 2) x)` and stated to yield centers at `P₁ = (1/√3, π/6)` and `P₂ = (-1/√3, -π/6)`.
   - *Discrepancy & counterexamples*: Multiplying `phaseCurvatureRate` by `2 x (2 cos(2θ) - 1)` actually gives `cos θ (x (2 - cos(2θ)) - sin(2θ))`, the exact negative of the printed second component. `Papers.arxiv_2605_11641.printedDesingularizedVec_not_proportional`, `printedDesingularizedVec_snd_eq_neg`, `det_printedCriticalJacobian`, `det_printedCriticalJacobian_neg`, `printedDesingularizedVec_saddle_eigenvectors`, and `printedDesingularizedVec_saddle_eigenvectors_neg` prove that the verbatim Eq. (10) has `det = -9/2 < 0` and real eigenvalues `±3/√2`, making `P₁` and `P₂` hyperbolic saddles.
   - *Verified repair*: `desingularizedVec` uses the true product second coordinate, satisfying `desingularizedVec_eq_smul_phasePlaneVec`, `det_criticalJacobian` (`+9/2 > 0`), `fderiv_desingularizedVec_sq_criticalPointPos`, and `fderiv_desingularizedVec_sq_criticalPointNeg` (`D f(P₁)² = D f(P₂)² = -(9/2) • id`).

3. **Linear center vs. weak focus near `P₁` and `P₂` (`newton-variant-revised-for-arxiv.tex:232`, `arXiv:2605.11641v1`)**:
   - *Source statement*: *"The linearization of the system at these points shows that `P₁` and `P₂` are centers. Therefore, the flow around these points consists of topological circles."*
   - *Discrepancy & counterexamples*: Purely imaginary eigenvalues `±i · 3/√2` of the linearization do not preclude higher-order focal drift. Using local coordinates `u = √3 x - 1`, `v = θ - π/6` and the quartic Poincaré–Lyapunov function `focalLyapunovPos` (symmetrically `focalLyapunovNeg` near `P₂`), `Papers.arxiv_2605_11641.exists_fderiv_focalLyapunovPos_remainder_bound`, `exists_ball_fderiv_focalLyapunovPos_neg`, `exists_ball_fderiv_focalLyapunovNeg_neg`, `no_periodic_orbit_desingularizedVec_pos`, and `no_periodic_orbit_desingularizedVec_neg` establish strict negativity of the quartic Lie derivative `-(√3 / 12)(u² + 8v²)² + O(‖(u, v)‖⁵) < 0` and strict Lyapunov decrease along trajectories, while `no_periodic_orbit_isPhasePlaneSolOn_pos` and `no_periodic_orbit_isPhasePlaneSolOn_neg` also rule out periodic orbits of `phasePlaneVec` near `P₁` and `P₂` (so no nontrivial nearby periodic orbits exist in either the desingularized or original phase-plane parametrization).
   - *Verified repair*: `DesingularizedSystem.lean` proves the linear center property (`fderiv_desingularizedVec_sq_criticalPointPos`, `fderiv_desingularizedVec_sq_criticalPointNeg`) and `FocalLyapunov.lean` establishes the nonlinear Lyapunov decrease and absence of nearby periodic orbits; Theorem 2.2 itself does not rely on closed orbits near `P₁, P₂` and is proved unconditionally.

4. **Two-point crossings near `P₁` occur at `θ = π/6`, not `θ = 0` (`newton-variant-revised-for-arxiv.tex:244`, `arXiv:2605.11641v1`)**:
   - *Source statement*: *"Around `(1/√3, π/6)`, there are trajectories that meet `θ = 0` at two points and others that meet the line `θ = π/2` (see blue lines in Fig. 1)."*
   - *Discrepancy & counterexamples*: Along `θ = 0` (`x ≠ 0`), `(phasePlaneVec (x, 0)).2 = 1/2 > 0` and `(desingularizedVec (x, 0)).2 = x > 0` (`x > 0`), so crossings of `θ = 0` are strictly upward. `Papers.arxiv_2605_11641.not_two_zeros_theta_isPhasePlaneSolOn` and `not_two_zeros_theta_desingularized_pos` prove no connected trajectory can meet `θ = 0` twice.
   - *Verified repair*: `Papers.arxiv_2605_11641.exists_two_crossings_pi_div_six_desingularized` and `exists_two_crossings_pi_div_six_phasePlane` prove that in every neighborhood of `P₁` there exist trajectories staying in `θ ∈ (π/6, π/2)` whose closures meet `θ = π/6` at two distinct abscissae `0 < x₁ < 1/√3 < x₂` (matching the inner blue trajectory in `fig11.pdf`).

## Module Map

| Module | Source Coverage | Key Declarations |
| :--- | :--- | :--- |
| [VariationalModel.lean](Papers/arxiv_2605_11641/VariationalModel.lean) | Sec. 1, Eq. (1), Eq. (2), cone minimization | `stratifiedDensity`, `resistanceFunctional`, `eulerLagrangeResidual`, `isPlanarEulerLagrangeSol_iff_forall_deriv_zero`, `not_exists_isMinOn_admissibleConeClass`, `not_exists_isMinOn_admissibleConeClass_boundaryZero` |
| [RadialExistence.lean](Papers/arxiv_2605_11641/RadialExistence.lean) | Sec. 2, Eq. (3)–Eq. (7), Theorem 2.1 | `slopeFlux`, `slopeFluxInv`, `densitySource`, `IsRadialODESolOn`, `IsRadialDivergenceSolOn`, `C1Interval`, `radialFixedPointOp`, `exists_radialODESolOn_Icc`, `exists_radialODESolOn_Icc_with_val`, `iteratedDerivWithin_two_zero_of_isRadialODESolOn` |
| [RadialPlanarBridge.lean](Papers/arxiv_2605_11641/RadialPlanarBridge.lean) | Sec. 1–2 radial-to-2D equivalence | `radialProfile`, `isPlanarEulerLagrangeSol_planarAnnulus_iff_isRadialODESolOn`, `isPlanarEulerLagrangeSol_ball_iff_isRadialODESolOn_Ico`, `exists_radialPlanarEulerLagrangeSol_ball`, `resistanceFunctional_ball_radialProfile` |
| [MaximalDomain.lean](Papers/arxiv_2605_11641/MaximalDomain.lean) | Sec. 2, Theorem 2.2 | `flux_integral_eq_of_isRadialODESolOn`, `strictConvexOn_of_isRadialODESolOn`, `eqOn_of_isRadialODESolOn`, `maximalRadius`, `maximalRadialSol`, `maximalTerminalHeight`, `tendsto_deriv_maximalRadialSol_maximalRadius`, `not_exists_isRadialODESolOn_Icc_maximalRadius` |
| [MaximalEnclosures.lean](Papers/arxiv_2605_11641/MaximalEnclosures.lean) | Sec. 2, Theorem 2.2 numerical bounds | `maximalRadius_mem_Ioo` (`1.230 < r_M < 1.231`), `maximalTerminalHeight_mem_Ioo` (`0.228 < u(r_M) < 0.229`) |
| [PhasePlane.lean](Papers/arxiv_2605_11641/PhasePlane.lean) | Sec. 2, Eq. (8), Eq. (9), domain `Θ` | `phaseCurvatureRate`, `IsArcLengthSolOn`, `phasePlaneDomain`, `phasePlaneFundamentalStrip`, `five_pi_div_six_notMem_phasePlaneDomain`, `IsPhasePlaneSolOn`, `isPhasePlaneSolOn_shift_eqOn_Ioo`, `tendsto_phasePlaneSlope_pi_div_two_add_int_mul_pi`, `tendsto_abs_phasePlaneSlope_pi_div_six` |
| [DesingularizedSystem.lean](Papers/arxiv_2605_11641/DesingularizedSystem.lean) | Sec. 2, Eq. (10) at `P₁, P₂` | `criticalPointPos`, `criticalPointNeg`, `desingularizedVec`, `printedDesingularizedVec`, `fderiv_desingularizedVec_sq_criticalPointPos`, `fderiv_desingularizedVec_sq_criticalPointNeg`, `printedDesingularizedVec_saddle_eigenvectors`, `printedDesingularizedVec_saddle_eigenvectors_neg` |
| [FocalLyapunov.lean](Papers/arxiv_2605_11641/FocalLyapunov.lean) | Sec. 2 nonlinear stability near `P₁, P₂` | `focalLyapunovPos`, `focalLyapunovNeg`, `exists_ball_fderiv_focalLyapunovPos_neg`, `no_periodic_orbit_desingularizedVec_pos`, `no_periodic_orbit_desingularizedVec_neg`, `no_periodic_orbit_isPhasePlaneSolOn_pos`, `no_periodic_orbit_isPhasePlaneSolOn_neg` |
| [MaximalPhaseBridge.lean](Papers/arxiv_2605_11641/MaximalPhaseBridge.lean) | Sec. 2 `maximalRadialSol` arc-length bridge & off-axis remark | `maximalArcLength`, `isArcLengthSolOn_maximalArc`, `isPhasePlaneSolOn_maximalArc`, `deriv_maximalArcTheta_pos`, `exists_isRadialODESolOn_offAxis`, `exists_offAxis_isRadialODESolOn_not_extendable_to_zero`, `orthogonal_extension_slope_bounds` |
| [OrbitCrossings.lean](Papers/arxiv_2605_11641/OrbitCrossings.lean) | Sec. 2 final remark (horizontal crossings) | `not_two_zeros_theta_isPhasePlaneSolOn`, `not_two_zeros_theta_desingularized_pos`, `exists_two_crossings_pi_div_six_desingularized`, `exists_two_crossings_pi_div_six_phasePlane` |
| [VerticalAsymptotes.lean](Papers/arxiv_2605_11641/VerticalAsymptotes.lean) | Sec. 2 final remark (asymptotes at `θ = π/2`) | `eq_const_of_isPhasePlaneSolOn_pi_div_two`, `tendsto_atBot_of_isPhasePlaneSolOn_tendsto_pi_div_two`, `exists_isPhasePlaneSolOn_tendsto_pi_div_two_asymptote` |
| [../arxiv-2605.11641.lean](Papers/arxiv_2605_11641/) | Umbrella module | Publicly imports all 11 modules |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system 'Papers.arxiv_2605_11641'
```
