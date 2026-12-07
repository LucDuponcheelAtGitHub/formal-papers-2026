# Formalization of arXiv:2604.09872v2

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`, under standard Lean axioms) of *Non-Autonomous Return
Dynamics for Nested Convex Bodies: Cubic Tangency, Summable Geometric Variation, and Critical
Regimes* by Mohamed El Morsalani and Mohammed Barkatou (`arXiv:2604.09872v2`).

All declarations reside in `namespace Papers.arxiv_2604_09872` and depend only on standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Non-Autonomous Return Dynamics for Nested Convex Bodies:\\ Cubic Tangency, Summable Geometric Variation, and Critical Regimes*
- **Author(s)**: Mohamed El Morsalani, Mohammed Barkatou
- **Copyright**: Copyright © 2026 Mohamed El Morsalani, Mohammed Barkatou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.09872 (`arXiv:2604.09872v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Module Overview

Every definition, lemma, proposition, theorem, corollary, mathematical remark, explicit local
geometric model, and synthetic critical recurrence in Sections 2–6 of `arXiv:2604.09872v2` is
formalized under standard Lean axioms across nine modules re-exported by
`Papers/arxiv_2604_09872.lean` (Sections 1, 7, and 8 consist of introductory motivation, prose
open problems, and concluding remarks):

- `Papers/arxiv_2604_09872/C2Norm.lean` — Bounded $C^2(I_{\rho_0})$ norm `c2Norm`, `IsC2Bounded`,
  first- and second-order Taylor bounds under common tangency data at $0$, and completeness of
  $C^2_b(I_{\rho_0})$ under summable consecutive $C^2$ variation
  (`exists_c2_limit_of_summable_variation`).
- `Papers/arxiv_2604_09872/AbstractDrift.lean` — Abstract non-autonomous orbit `nonautOrbit`,
  `IsLyapunovStable`, `IsLocallyAttractive`, finite drift under summable cubic transition defects
  (`finite_drift`), Lyapunov stability without attraction
  (`abstract_lyapunov_stable_not_attractive`), and the limiting displacement map
  `limitingDisplacement` with finite-composition and infinite-limit cubic asymptotics
  (`finite_composition_cubic_expansion`, `abstract_limitingDisplacement_cubic`).
- `Papers/arxiv_2604_09872/GeometricTransition.lean` — Section 2: canonical nested concave $C^2$
  boundary-graph carrier `NestedConvexGraphs`, planar Euclidean geometry (`graphPt`, `localBody`,
  `unnormalizedNormal`, `outwardNormal`), uniform local normal intersection
  (`uniform_normal_intersection`, `normalParam`, `normalTargetX`, `geomTransition`), parallel
  offset independence (`offset_independence`, `geomTransition_offset_independence`), signed
  arclength (`signedArclength`, `arclengthInv`), scalar transition map `scalarTransition`,
  transition-defect bound (`abs_scalarTransition_sub_le`, `transition_defect`), IFT smoothness
  transfer, parabolic tangency (`parabolic_tangency`), diagonal vanishing (`diagonal_vanishing`),
  and normalized defect `normalizedDefect` (`normalizedDefect_le`).
- `Papers/arxiv_2604_09872/JetDiagonalVanishing.lean` — Section 3.3 jet theory: finite-order
  boundary jets `boundaryJet`, scalar transition Taylor coefficients `transitionTaylorCoeff`,
  universal polynomial jet map `jetTaylorCoeffMap`, smooth jet dependence, algebraic diagonal
  vanishing, uniform Lipschitz jet bounds, and coefficient vanishing under jet convergence
  (`jet_diagonal_vanishing`, `tendsto_transitionTaylorCoeff_zero_of_tendsto_jet`).
- `Papers/arxiv_2604_09872/ParabolicNormalForm.lean` — Section 3.1–3.4: curvature `curvature` and
  nesting monotonicity, the cubic tangency law (`cubic_tangency_law`) and cubic sign classification,
  the nonsymmetric quartic coefficient (`quartic_coefficient`), local even symmetry and oddness of
  `scalarTransition` with the symmetric parabolic normal form (`symmetric_normal_form`), jet
  variation bounds and unconditional absolute summability of the cubic coefficients
  (`cubic_summability`), and the explicit quintic coefficient for general quadratic boundary germs
  (`parabolic_quintic`).
- `Papers/arxiv_2604_09872/ParabolicComparison.lean` — Section 5.1–5.2: non-autonomous recurrence
  `parabolicRecurrence`, weighted Stolz–Cesàro and harmonic/power-sum asymptotics, the master
  weighted parabolic comparison theorem (`weighted_parabolic_comparison`), and cubic power-law and
  critical logarithmic decay rates (`cubic_parabolic_rate`, `cubic_parabolic_power_rate`,
  `cubic_parabolic_log_rate`).
- `Papers/arxiv_2604_09872/CriticalRegimes.lean` — Sections 5.3–5.5 and 6.4–6.5: constant-rate
  quintic regime (`quintic_constant_rate`), critical quintic and quartic logarithmic laws
  (`critical_quintic_log`, `critical_quartic_log`), and the synthetic critical quintic and quartic
  recurrences (`synthetic_quintic_critical_rate`, `synthetic_quartic_critical_rate`).
- `Papers/arxiv_2604_09872/ParabolicModel.lean` — Section 6.1–6.3: explicit nested parabolic
  boundary-germ family `parabolicFamily` with $\kappa_k = (k+1)/(k+2)$, closed-form quadratic
  normal intersection `quadNormalParam` and signed arclength `quadSignedArclength`, exact cubic and
  quintic coefficients `parabolicFamilyBeta` and `parabolicFamilyGamma`, exact series evaluation
  $\sum_{k=0}^\infty \beta_k = \pi^2 / 12 - 7 / 8$ (`hasSum_parabolicFamilyBeta`,
  `tsum_parabolicFamilyBeta`), and certified finite drift at $s_0 = 10^{-3}$
  (`parabolicFamily_drift_thousandth`, `cubicDriftPrediction_parabolicFamily`).
- `Papers/arxiv_2604_09872/GeometricConvergence.lean` — Section 4, Section 5.6, and Figure 1:
  summable geometric variation `SummableGeomVariation`, existence of the limiting boundary jet on
  `NestedConvexGraphs` (`limiting_boundary_jet`), summable transition defect
  (`summable_transition_defect`), convergence to a nonzero limit under summable geometric variation
  (`geometric_summable_convergence`), Lyapunov stability without attraction
  (`geometric_stable_not_attractive`), cubic asymptotics of the limiting displacement map
  (`geometric_limiting_map_cubic`), separation of the summable geometric and critical decay regimes
  (`separation_geometric_critical`), concrete end-to-end instantiation on `parabolicFamily`, and
  verification of the exact first-intersection geometry in Figure 1
  (`figure1_parabolic_transition`).
