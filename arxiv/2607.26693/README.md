# Generation and Purification of Excited Spacetimes Using Schwarzian Derivative

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors:** Rakesh K Jha, Akhil U Nair, Prasant Samantray, Sashideep Gutti
- **Title:** Generation and purification of excited spacetimes using Schwarzian derivative
- **Source:** `arXiv:2607.26693v1` (`gr-qc`, `hep-th`, `math-ph`, `math.MP`)
- **Entrypoint Module:** `Papers.arxiv_2607_26693` (`Papers/arxiv-2607.26693.lean`)

## Overview

This repository formalizes in Lean 4 the mathematical results of Jha, Nair, Samantray, and Gutti (`arXiv:2607.26693v1`) on two-dimensional conformal transformations, the Virasoro stress-energy anomaly, thermal particle production (Unruh/Hawking-type fluxes and Bogoliubov spectra), vacuum purification, and flux-preserving sibling spacetimes for a massless scalar field in $(1+1)$-dimensional Minkowski and Rindler geometries.

All spacetime charts, Lorentzian metrics, and time orientations are built on the canonical differential-geometric carriers `TauCeti.Manifold.ContMDiffNondegenerateMetric`, `TauCeti.Manifold.IsLorentzianMetric`, `TauCeti.Manifold.TimeOrientation`, and `TauCeti.Manifold.IsCausalSpacetime` (`PaperLib.Geometry.Lorentzian.Basic`, `PaperLib.Geometry.Lorentzian.ProductSpacetime`, `TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Restriction`), together with the real Schwarzian derivative `Dynamics.schwarzian` (`PaperLib.Dynamics.Interval.Schwarzian`, `PaperLib.Analysis.ODE.SchwarzianRiccati`) and complex Mellin–Gamma and oscillatory Gaussian integrals (`PaperLib.Analysis.SpecialFunctions.ComplexMellinGamma`).

Five algebraic/sign discrepancies in the source manuscript (`arXiv:2607.26693v1`) were identified during formalization; each is refuted by a formal counterexample theorem and resolved by a sharp repair theorem under standard Lean axioms, with all dependent downstream results proved for the repaired equations (see `## Formalization Notes` below).

## Formalization Notes

During formalization of `arXiv:2607.26693v1`, the following five compiled equations were found to differ by constant factors, exponent signs, or complex-conjugate signs from the derivations and formulas elsewhere in the manuscript; each is accompanied by a formal counterexample theorem and a sharp repair theorem under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with all dependent results proved for the repaired equations:

1. **Constant-flux Schwarzian value and Riccati equation (`main.tex:205-212`, `Eqs. (5.1.0.1)–(5.1.0.2)`; `main.tex:862-889`, `Eqs. (Apn1.1)–(Apn1.6)`, `arXiv:2607.26693v1`):** For $Y(X) = \frac{A e^{a X} + B}{C e^{a X} + D}$ with $AD - BC \neq 0$, the manuscript writes $\{Y, X\} = -a^2$ and $v' - \frac{1}{2} v^2 = -a^2$ for $v = (\ln Y')'$, whereas direct differentiation gives $S(Y, X) = -\frac{a^2}{2}$ (matching `Eqs. (5.1.0.11)`, `(5.1.0.24)`, and `(5.1.0.30)`) and $v' - \frac{1}{2} v^2 = -\frac{a^2}{2}$.
   - Counterexample: `Papers.arxiv_2607_26693.not_schwarzian_moebius_exp_eq_neg_sq` (`Papers/arxiv-2607.26693/VirasoroAndBogoliubov.lean`).
   - Sharp repair & classification: `Papers.arxiv_2607_26693.schwarzian_moebius_exp_repair`, `Papers.arxiv_2607_26693.constantFlux_eq_iff_moebius_exp`, and `Papers.arxiv_2607_26693.riccati_reduction_apn1`.
2. **Vacuum-purification Schwarzian ODE coefficient (`main.tex:724-735`, `Eqs. (6.1.0.1)–(6.1.0.3)`; `main.tex:952-1017`, `Eqs. (Apn3.1)–(Apn3.8)`, `arXiv:2607.26693v1`):** For mapping $T_{uu} = \frac{\hbar \alpha^2}{48\pi}$ to $T_{U_p U_p} = 0$, the manuscript writes $S(u, U_p) - \alpha^2 (\partial u/\partial U_p)^2 = 0$, whereas the Schwarzian cocycle identity gives $S(u, U_p) - \frac{\alpha^2}{2} (\partial u/\partial U_p)^2 = 0$ (matching the sibling coefficient in `Eq. (7.0.0.1)`), satisfied by $u(U_p) = \frac{1}{\alpha}\ln\lvert\frac{a U_p + b}{c U_p + d}\rvert$ ($ad - bc \neq 0$).
   - Counterexample: `Papers.arxiv_2607_26693.not_purificationODE_source_eq_6_1_0_1` (`Papers/arxiv-2607.26693/PurificationAndSiblings.lean`).
   - Sharp repair & classification: `Papers.arxiv_2607_26693.exists_purification_moebius_solution`, `Papers.arxiv_2607_26693.purificationODE_repair`, and `Papers.arxiv_2607_26693.purificationFlux_eq_zero_iff_log_moebius`.
3. **Exponent sign in right-sector partial purification metric (`main.tex:762-765`, `Eq. (6.1.0.21)`, `arXiv:2607.26693v1`):** Substituting $U_p = \frac{1}{a} e^{a u_2}$ into `Eq. (6.1.0.18)` gives $e^{-e^{a u_2}} = e^{-a U_p}$, so the first exponential factor is $e^{-a(v_2 + U_p)}$ rather than $e^{-a(v_2 - U_p)}$ (matching the symmetric partner `Eq. (6.1.0.24)` and full purification `Eq. (6.1.0.26)`).
   - Counterexample: `Papers.arxiv_2607_26693.not_partialPurifyRight_metricUV_eq_source_6_1_0_21` (`Papers/arxiv-2607.26693/PurificationAndSiblings.lean`).
   - Sharp repair: `Papers.arxiv_2607_26693.partialPurifyRight_metrics_apply`.
4. **Complex-conjugate phase in positive-exponential Bogoliubov coefficients (`main.tex:428-430`, `Eq. (5.1.0.39)`; `main.tex:548-554`, `Eqs. (5.1.0.58)–(5.1.0.59)`; `main.tex:673-679`, `Eqs. (5.1.0.77)–(5.1.0.78)`, `arXiv:2607.26693v1`):** For positive-exponential maps $Y = \frac{1}{a} e^{a X}$, evaluating the regulated Fourier–Mellin integral gives $(\omega/a)^{-i\nu/a}\Gamma(i\nu/a) = (a/\omega)^{i\nu/a}\Gamma(i\nu/a)$ in both $\alpha^*$ and $\beta^*$ (matching `Eq. (5.1.0.38)` and preserving $\lvert\beta^*\rvert^2/\lvert\alpha^*\rvert^2 = e^{-2\pi\nu/a}$), rather than $(\omega/a)^{i\nu/a}\Gamma(-i\nu/a)$.
   - Counterexamples: `Papers.arxiv_2607_26693.not_fm_betaConj_eq_source_eq_5_1_0_39`, `Papers.arxiv_2607_26693.not_rr1lm_bogoliubov_eq_source_5_1_0_58_59`, and `Papers.arxiv_2607_26693.not_rr1fm_bogoliubov_eq_source_5_1_0_77_78` (`Papers/arxiv-2607.26693/BogoliubovSpectrum.lean`).
   - Sharp repairs: `Papers.arxiv_2607_26693.fm_betaConj_repair`, `Papers.arxiv_2607_26693.rr1lm_bogoliubov_repair`, and `Papers.arxiv_2607_26693.rr1fm_bogoliubov_repair`.
5. **Exponent sign in Past Rindler–Milne light-cone metric (`main.tex:695-698`, `Eq. (5.1.0.80)`, `arXiv:2607.26693v1`):** Substituting $u_1 = -\frac{1}{a} e^{-a u_2}$ and $v_1 = -\frac{1}{a} e^{-a v_2}$ into $ds^2 = -e^{a(v_1 - u_1)} du_1 dv_1$ gives $ds^2 = -e^{(e^{-a u_2} - e^{-a v_2})} e^{-a(u_2 + v_2)} du_2 dv_2$ (matching `Eq. (5.1.0.81)` in $(t_2, x_2)$ coordinates), rather than $e^{(e^{-a v_2} - e^{-a u_2})}$.
   - Counterexample: `Papers.arxiv_2607_26693.not_rr1pm_metricUV_eq_source_5_1_0_80` (`Papers/arxiv-2607.26693/RindlerDescendants.lean`).
   - Sharp repair: `Papers.arxiv_2607_26693.rr1pm_metrics_apply`.

## Module Structure

- [`Papers/arxiv-2607.26693.lean`](Papers/arxiv_2607_26693/): Public umbrella importing all six paper modules.
- [`Papers/arxiv-2607.26693/SpacetimeGeometry.lean`](Papers/arxiv_2607_26693/SpacetimeGeometry.lean): Two-dimensional Minkowski metrics and time orientations in $(X_M, T_M)$, null $(U_M, V_M)$, and $(t, x)$ coordinates; general open-interval conformal wedge charts `conformalWedgeDiffeomorphUV` / `conformalWedgeDiffeomorphTX`, pullback Lorentzian metrics `conformalWedgeMetricUV` / `conformalWedgeMetricTX`, and causal time orientations.
- [`Papers/arxiv-2607.26693/VirasoroAndBogoliubov.lean`](Papers/arxiv_2607_26693/VirasoroAndBogoliubov.lean): Smooth interval diffeomorphism builders, Virasoro central charge $c = -\hbar/(2\pi)$ and anomalous stress-tensor cocycle law (`stressTensorTransform`, `stressTensorTransform_comp_chain`), Schwarzian classifications for $S = 0$ and $S = -a^2/2$, Riccati reduction (`riccati_reduction_apn1`), counterexample and repair for `Eqs. (5.1.0.1)–(5.1.0.2)` / `Appendix A`, and regularized Bogoliubov integrals with Planckian ratios $\lvert\beta\rvert^2 / \lvert\alpha\rvert^2 = e^{-2\pi\omega/a}$.
- [`Papers/arxiv-2607.26693/MinkowskiDescendants.lean`](Papers/arxiv_2607_26693/MinkowskiDescendants.lean): Minkowski causal monotonicity (`isCausalSpacetime_minkowskiTimeOrientation2`), vacuum-preserving Möbius transformations (`Sec. III.A`), and the six constant-flux descendant spacetimes starting from the Minkowski vacuum (`Sec. IV`, `Figs. 1–6`):
  - Half-sided right movers (`hsrmWedge`, `hsrm_spacetime_and_stress`)
  - Half-sided left movers (`hslmWedge`, `hslm_spacetime_and_stress`)
  - Right Rindler wedge $R_1$ (`rightRindlerWedge`, `rightRindler_spacetime_and_stress`)
  - Left Rindler wedge $L_1$ and causal disconnection / reflection symmetry (`leftRindlerWedge`, `disjoint_rightRindlerWedge_leftRindlerWedge`, `causal_disconnection_right_left_rindler`, `spatialReflection2_right_left_rindler_isometry`)
  - Future Milne universe (`futureMilneWedge`, `futureMilne_spacetime_and_stress`)
  - Past Milne universe (`pastMilneWedge`, `pastMilne_spacetime_and_stress`)
- [`Papers/arxiv-2607.26693/RindlerDescendants.lean`](Papers/arxiv_2607_26693/RindlerDescendants.lean): The six constant-flux descendant spacetimes starting from the Right Rindler vacuum (`Sec. V`, `Figs. 7–12`):
  - Half-sided Rindler–Rindler right movers (`rr1rmWedge`, `rr1rm_spacetime_and_stress`)
  - Half-sided Rindler–Rindler left movers (`rr1lmWedge`, `rr1lm_spacetime_and_stress`)
  - Right Rindler–Rindler wedge (`rrr1Wedge`, `rrr1_spacetime_and_stress`)
  - Left Rindler–Rindler causal diamond and causal disconnection from Right Rindler–Rindler (`lrr1Wedge`, `disjoint_rrr1Wedge_lrr1Wedge`, `causal_disconnection_rrr1_lrr1`)
  - Future Rindler–Milne universe (`rr1fmWedge`, `rr1fm_spacetime_and_stress`)
  - Past Rindler–Milne universe (`rr1pmWedge`, `rr1pm_spacetime_and_stress`, with counterexample `not_rr1pm_metricUV_eq_source_5_1_0_80` and repair `rr1pm_metrics_apply` for `Eq. (5.1.0.80)`)
- [`Papers/arxiv-2607.26693/BogoliubovSpectrum.lean`](Papers/arxiv_2607_26693/BogoliubovSpectrum.lean): Characteristic null field expansions (`nullFieldExpansion`), Fourier mode projections (`tendsto_nullFieldProjection_id`, `nullFieldProjection_negExp`, `nullFieldProjection_posExp`, `Appendix B`), sector Bogoliubov thermal spectra for all twelve descendant spacetimes, and phase-conjugation counterexamples and repairs for `Eqs. (5.1.0.39)`, `(5.1.0.58)–(5.1.0.59)`, and `(5.1.0.77)–(5.1.0.78)`.
- [`Papers/arxiv-2607.26693/PurificationAndSiblings.lean`](Papers/arxiv_2607_26693/PurificationAndSiblings.lean): Vacuum-purification Schwarzian ODE (`Sec. VI`, `Appendix C`), Polyanin–Zaitsev transformation identity, counterexample and repair for `Eq. (6.1.0.1)`, right- and left-sector partial purifications of the `LRR1` diamond (`Fig. 14`, counterexample and repair for `Eq. (6.1.0.21)`), full purification recovering the Right Rindler wedge (`fullPurify_recovers_rightRindler`), flux-preserving sibling Schwarzian ODE (`Sec. VII`), and nested causal diamond siblings (`Fig. 13`, `diamondSibling_spacetime_flux_and_bogoliubov`).

Supporting paper-independent mathematical infrastructure added to `PaperLib`:
- `PaperLib.Analysis.ODE.SchwarzianRiccati`: Riccati and Sturm–Liouville reductions of the real Schwarzian derivative, global Möbius rigidity on open connected intervals, constant negative Schwarzian classification, and Polyanin–Zaitsev transformation laws.
- `PaperLib.Analysis.SpecialFunctions.ComplexMellinGamma`: Complex Mellin–Gamma integral identities on the right half-plane, joint boundary limits along the imaginary axis, exponential Fourier–Mellin transforms, and Gaussian-regularized Dirac delta convergence.

## Source & Attribution

- **Title:** Generation and purification of excited spacetimes using Schwarzian derivative
- **Authors:** Rakesh K Jha, Akhil U Nair, Prasant Samantray, Sashideep Gutti
- **Copyright:** Copyright (c) 2026 the author(s)
- **Source URL:** https://arxiv.org/abs/2607.26693 (`arXiv:2607.26693v1`)
- **License:** Creative Commons Attribution 4.0 International (CC BY 4.0) — https://creativecommons.org/licenses/by/4.0/ (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Warranty Disclaimer (CC BY 4.0 §5):** The original work and this adaptation are provided without warranties of any kind, express or implied, as-is.
- **Adaptation Notice:** This directory contains an AI-generated Lean 4 formalization adapting the mathematical definitions, calculations, and theorems of `arXiv:2607.26693v1` into formal machine-checked proofs, including formal counterexamples and repairs for the source discrepancies documented under `## Formalization Notes`. No endorsement by the original authors is implied.
