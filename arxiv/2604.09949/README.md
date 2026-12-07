# Vorticity-Response Blowup in Axisymmetric Models (`arXiv:2604.09949`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Rishad Shahmurov, *"Vorticity-Response Blowup in Axisymmetric Models"* (`arXiv:2604.09949`, `main.tex`).

## Source & Attribution

- **Title**: *Vorticity-Response Blowup in Axisymmetric Models*
- **Author(s)**: Rishad Shahmurov
- **Copyright**: Copyright © 2026 Rishad Shahmurov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.09949 (`arXiv:2604.09949v2`); arXiv math.AP (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Verification Scope

Every compiled definition, proposition, lemma, theorem, and corollary from `main.tex` is formalized in `namespace Papers.arxiv_2604_09949` on canonical `Mathlib` and `TauCeti` carriers (`EuclideanSpace ℝ (Fin 5)`, `Δ`, `∇`, `𝓕`, `SchwartzMap`, `TauCeti.heatKernel`, `TauCeti.heatCauchyPotential`, `TauCeti.heatDuhamelPotential`, `TauCeti.PDE` whole-line/whole-space/domain parabolic maximum principles, `TauCeti.homeomorphUnitSphereProd_snd_smul_fst`, and `ContDiffBump`), proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

- [`Papers/arxiv_2604_09949.lean`](Papers/arxiv_2604_09949/): top-level umbrella exporting all 14 modules below.
- `WholeLineReduction.lean`: Sections 1--3 (`IsHouLiModel`, `IsQVelocityModel`, `IsPeriodicQModel`, `IsComplexRiccatiModel`, `IsTwoChannelModel`, whole-line equivalence `prop:qsystem`, periodic zero mode `prop:periodic`, and complex/two-channel factorization & recovery `thm:factor`).
- `Lagrangian.lean`: Section 3 (`IsCharacteristicFlow`, exact Lagrangian solution `thm:lagrangian`, same-data global existence vs finite-time blowup `cor:samedata`, and exact inviscid cone blowup `thm:main` for $\nu = 0$).
- `Fujita.lean`: Section 4 (`fujitaKernel`, `backwardHeatKernel`, `IsFujitaSolution`, `IsFujitaSupersolution`, weighted backward-heat-kernel blowup criterion `lem:fujita`, explicit upper bound `cor:explicit-upper`, and parabolic comparison).
- `FiveDGeometry.lean`: Section 5 (`EuclideanSpace ℝ (Fin 5)` axisymmetric lift `lift5`, measure $d\mu_5 = r^3\,dr\,dz$, axisymmetric Laplacian $\Delta_5$, polar-to-5D integration by parts, and divergence laws `prop:divergences` for $b_m[\Phi]$).
- `FiveDResponse.lean`: Sections 5--6 (Fourier fractional inverse $(-\Delta_5)^{-\beta}$, energy balance `thm:5denergy`, Navier--Stokes scaling `prop:scaling`, frozen & pumping physical parameters `(eq:frozenphysical)`, one-inversion model `prop:oldenergy`, and axial diagnostic `(eq:axialdiag)`).
- `ViscousConeDefs.lean`: Section 4 (`IsConeProfile`, `IsInViscousCone`, `IsClassicalTwoChannelOn`, weighted $L^1$ uniqueness, and spatial parity preservation).
- `ViscousCone.lean`: Section 4 (`lem:cone` viscous cone invariance and Fujita supersolution inequality `(eq:supersolution)`, plus center Riccati upper bound `(eq:center-upper)`).
- `ViscousMoments.lean`: Section 4 & Appendix A ($L^p$ moment identity `prop:Lp` for all $p \ge 1$ and $a_j \ge 0$, mass identity `(eq:mass-id)`, exponential mass bound `(eq:massbound)`, drift velocity bound `(eq:Vbound)`, first-derivative PDE `(eq:hpm)` and bound `(eq:hbound)`, and inductive higher-derivative bounds `(eq:higher)`).
- `LocalExistenceSetup.lean`, `LocalExistenceHelper.lean`, `LocalExistencePicard.lean`, `LocalExistence.lean`: Section 4 & Appendix A (self-contained Picard contraction in $W^{1,1} \cap W^{1,\infty}$ and $C^\infty$ smoothing giving local classical well-posedness for the viscous two-channel and Fujita systems).
- `SmoothConeSolutions.lean`: Section 4 & Appendix A (`IsSmoothTwoChannelSolutionOn`, `IsSmoothViscousConeSolutionOn`, time-slice conversion, local smooth existence, time-shifting, uniqueness, and gluing).
- `MainTheorems.lean`: Section 4 & Appendix A (continuation criterion `prop:continue`, finite-time viscous cone blowup `viscous_cone_blowup`, unified main blowup theorem `thm:main` for all $\nu \ge 0$, and `ContDiffBump` non-vacuity witnesses).

## Source Correspondence

| Source label (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2604_09949` |
|:--- |:--- |
| `(eq:intro-model)` | `IsHouLiModelAt`, `IsHouLiModel` |
| `prop:qsystem` (`(eq:u-q)--(eq:Vq)`) | `IsQVelocityModel`, `isQVelocityModel_of_isHouLiModel`, `isHouLiModel_of_isQVelocityModel` |
| `prop:periodic` (`(eq:periodic-q)--(eq:Ct)`) | `periodicZeroMode`, `IsPeriodicQModel`, `integral_spaceDeriv_eq_zero_of_periodic`, `isPeriodicQModel_of_isHouLiModel` |
| `thm:factor` (`(eq:complex)`, `(eq:channels)`, `(eq:recoverqu)`) | `IsComplexRiccatiModel`, `IsTwoChannelModel`, `isComplexRiccatiModel_of_isQVelocityModel`, `isTwoChannelModel_of_isQVelocityModel`, `isQVelocityModel_of_isTwoChannelModel`, `isHouLiModel_of_isTwoChannelModel` |
| `thm:lagrangian` (`(eq:lag-pos)--(eq:jac-neg)`) | `IsCharacteristicFlow`, `lagrangian_pos_riccati`, `lagrangian_neg_channels_values`, `lagrangian_neg_channels` |
| `cor:samedata` (`(eq:samedata)--(eq:samedataT)`) | `sameData_pos_global`, `sameData_neg_blowup` |
| `lem:cone` (`(eq:monotone)--(eq:supersolution)`) | `IsConeProfile`, `IsInViscousCone`, `cone_invariance_of_isTwoChannelModel` |
| `lem:fujita` (`(eq:fujita)--(eq:fujita-criterion)`) | `fujitaKernel`, `IsFujitaSolution`, `IsFujitaSupersolution`, `fujita_supersolution_blowup_before`, `exists_fujita_blowup_time_of_continuous_nonzero` |
| `cor:explicit-upper` (`(eq:explicit-upper)`) | `fujita_criterion_of_explicit_upper`, `fujita_criterion_of_explicit_upper_intervalIntegral` |
| `thm:main` (`(eq:amplitude-blowup)--(eq:upperlife)`) | `viscousLifespanSet`, `viscousMaxLifespan`, `inviscid_cone_blowup`, `viscous_cone_blowup`, `main_vorticity_response_blowup` |
| `prop:Lp` (`(eq:Lp)`, `(eq:mass-id)`) | `lp_moment_identity`, `lp_moment_identity_neg`, `mass_identity`, `mass_identity_neg` |
| `prop:divergences` (`(eq:bm)--(eq:div5m)`) | `responseVelR`, `responseVelZ`, `radialStretch`, `div3D_responseVel`, `divMu5_responseVel` |
| `thm:5denergy` (`(eq:response)--(eq:5denergy)`) | `Is5DResponseModel`, `energy_balance_of_is5DResponseModel` |
| `prop:scaling` (`(eq:Fscale)--(eq:beta2)`), `(eq:frozenphysical)` | `scaleNS`, `isScaleCritical_iff_beta_eq_two`, `isScaleSupercritical_iff_beta_lt_two`, `isScaleSubcritical_iff_beta_gt_two`, `frozenPhysicalParams`, `pumpingPhysicalParams` |
| `prop:oldenergy` (`(eq:oldW)--(eq:oldenergy)`), `(eq:axialdiag)` | `IsOld5DModel`, `energy_balance_of_isOld5DModel`, `IsAxialDiagnosticModel`, `axialDiagnostic_supersolution` |
| `prop:continue` (`(eq:Astar)--(eq:higher)`) | `continuation_beyond_of_sup_bdd`, `mass_apriori_bound_of_twoChannel`, `velocity_apriori_bound`, `first_deriv_apriori_bound`, `higher_deriv_apriori_bound` |
