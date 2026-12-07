# Optimal Parameter-Free First-Order Methods for Convex Optimization with Unknown Growth and Smoothness

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2607.11878` (submitted 2026-07-13).

## Formalization Notes

- **Title**: *Optimal Parameter-Free First-Order Methods for Convex Optimization with Unknown Growth and Smoothness*
- **Author(s)**: Liwei Jiang, Ke Tang, Zhe Zhang
- **Source**: `arXiv:2607.11878v1` (submitted 2026-07-13)

None.

## Source & Attribution

- **Title**: *Optimal Parameter-Free First-Order Methods for Convex Optimization with Unknown Growth and Smoothness*
- **Author(s)**: Liwei Jiang, Ke Tang, Zhe Zhang
- **Copyright**: Copyright © 2026 Liwei Jiang, Ke Tang, Zhe Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.11878 (`arXiv:2607.11878`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, algorithms, lemmas, propositions, theorems, corollaries, universal
complexity regimes (including Table 1), and analytical benchmark formulations in `arXiv:2607.11878`
are formalized in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`), with no custom axioms and no unproved hypotheses.

In Section 5 (*Numerical experiments*), the analytical optimization formulations, subgradient and
smoothness bounds, minimizer existence results, exact KKT closed-form solutions, scale-normalized
certificate diagnostics, and concrete multi-regime instantiations are formalized in
`Benchmarks.lean`; the empirical random-seed runtime plots in Figures 1–4 are numerical experiments
outside theorem-proving scope.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv-2607.11878/AffineCertificate.lean` | Constrained convex setup (`optSet`, `optVal`, `initSublevelSet`), Hölder smoothness and growth classes, automatic two-point initialization (`twoPointCenter`, `twoPointMu0`, `muStar_le_twoPointMu0`), affine W-certificates (Section 2: `awayRadius`, `descentSlowness`, `descentSlowness_mono`, `gap_le_of_descentSlowness`, `IsWCertificate`, `gap_le_of_isWCertificate`), and Slater KKT projection aggregation (`exists_slater_affine_aggregate`, `slaterAggregate_spec`). |
| `Papers/arxiv-2607.11878/AuxiliaryBounds.lean` | Geometrically capped moment bound (Appendix A.1, `sum_le_five_mul_rpow_of_moment_bound`), Nesterov estimate-sequence weights, Hölder step-sum inequalities, `holderComplexityScale`, `holderStepFactor`, and `blwStopIter`. |
| `Papers/arxiv-2607.11878/NonsmoothBLW.lean` | Bundle-level certify-or-improve subroutine `blci` (Section 3.1: `blci_projection_three_point`, `blci_slowness_progress`, `blci_oracleCalls_bound`, `blci_certifiedGap_of_isCert`, `blci_isCert_of_small_gap`), two-pass safety check (`blci_safe_two_pass`), and outer `blw` method with anytime optimal `O(M^2 / (μ* ε))` complexity (Section 3.2: `blwStep_spec`, `blw_anytime_complexity`). |
| `Papers/arxiv-2607.11878/AcceleratedBLW.lean` | Accelerated bundle-level certify-or-improve subroutine `ablci` (Section 4.1: `ablci_three_point`, `ablci_slowness_progress`, `ablci_oracleCalls_le`, `ablci_isCertifiedGap_of_isCert`, `ablci_isCert_of_small_gap`) and accelerated two-pass safety check (`ablci_safe_two_pass`). |
| `Papers/arxiv-2607.11878/AblwOuter.lean` | Outer accelerated method `ablw`, embedded halving-modulus warm-start search, Fejér monotonicity, one-step complexity (`ablw_outer_step`), and uniformly optimal complexity under Hölder smoothness and quadratic growth (Section 4.1.1: `ablw_anytime_complexity_explicit`, `ablw_anytime_complexity`). |
| `Papers/arxiv-2607.11878/SequentialModulus.lean` | Trajectory sequential quadratic-growth modulus (`seqQGModulus`, `seqQGModulus_eq_iSup`), stopping time `ablwStopTime`, pre-stopping modulus `preStopQGModulus`, stopping-time complexity reduction (Section 4.2: `ablw_stopping_time_complexity`, `ablw_stopping_time_complexity_preStopModulus`), and Appendix A.2 modulus lower bounds (`ablw_delta_le_five_halves_of_gap_bound`, `ablw_convex_mu_lower_bound`, `ablw_higher_order_mu_lower_bound`). |
| `Papers/arxiv-2607.11878/UniversalGrowth.lean` | Universal convergence rates of `ablw` across general convex and `α`-Hölder growth (`α ≥ 2`) regimes, including log-free smooth endpoint rates at `ρ = 1` (Section 4.2 and Table 1: `ablw_convex_holder_complexity`, `ablw_convex_smooth_complexity`, `ablw_holder_growth_complexity`, `ablw_higher_order_smooth_complexity`). |
| `Papers/arxiv-2607.11878/Benchmarks.lean` | Section 5 constrained convex benchmarks on `EuclideanSpace ℝ (Fin d)` — matrix games over `Optimization.stdSimplex` (`matrixGame_saddle_primal_equiv`, `matrixGame_isLipschitzModelErrorOn`, `matrixGame_ablw_convex_instantiation`), geometric median over `ProperCone.nonnegOrthant` (`geomMedian_isLipschitzModelErrorOn`, `geomMedian_optSet_nonempty`, `geomMedian_scaleNormalized_product`), and diagonal quadratics over `Optimization.stdSimplex` (`simplexQuad_closed_form_solution`) — plus concrete multi-regime instantiations (`simplexQuad_blw_and_ablw_instantiation`, `quarticBall_joint_witness`, `quarticBall_ablw_universal_instantiation`, `weaklySmoothBall_ablw_instantiation`). |
| `Papers/arxiv-2607.11878.lean` | Top-level umbrella module re-exporting all modules of `Papers.arxiv_2607_11878`. |
