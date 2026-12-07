# Multiport Antenna Q-Factor (`arXiv:2605.12564v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, matrix identities, frequency-derivative derivations, Taylor approximations, and special-case theorems in Vojtech Neuman, Miloslav Capek, and Lukas Jelinek, *"Multiport Antenna Q-factor"* (`arXiv:2605.12564v1`). All results are proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Multiport Antenna Q-factor*
- **Author(s)**: Vojtech Neuman, Miloslav Capek, Lukas Jelinek
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2605.12564 (`arXiv:2605.12564v1`); arXiv eess.SP (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers every mathematical definition, algebraic identity, calculus derivation, asymptotic approximation, specialization, and counterexample in `main.tex` (`arXiv:2605.12564v1`). Numerical method-of-moments full-wave electromagnetic simulations reported in the plots of Sections V–VII are empirical numerical evaluations and are outside the scope of formal mathematical proof.

## Module Structure

All declarations live inside `namespace Papers.arxiv_2605_12564` and are re-exported by [`Papers/arxiv_2605_12564.lean`](Papers/arxiv_2605_12564/):

- [`PortFormulas.lean`](Papers/arxiv_2605_12564/PortFormulas.lean) (Sections II–IV):
  - `tarc`, `bandwidthSet`, `fractionalBandwidth`, `radiationQ`, `impedanceQ`: foundational bandwidth and Q-factor definitions (`eq:TARC`, `eq:FBW`, `eq:RadiationQ`, `eq:ImpedanceQ`).
  - `radiatedPower`, `reactivePower`, `storedMagneticEnergy`, `storedElectricEnergy`, `radiationQ_eq_mom`: quadratic-form decomposition of the method-of-moments radiation Q-factor (`eq:RadiationQMoM`).
  - `portReduce`, `portCurrent`, `hermQuadForm_portReduce`, `radiationQ_eq_port`, `portAdmittance_decomp_of_impedance`: congruence reduction from basis-level matrices to port matrices and Hermitian decomposition $\mathbf{y}_0 = \mathbf{g}_0 + \mathrm{i}\mathbf{b}_0$ (`eq:RadiationQPort`).
  - `diagSqrtMatrix`, `diagInvSqrtMatrix`, `incidentWaveMatrix`, `reflectedWaveMatrix`, `norm_sq_incident_sub_reflected`, `re_hermQuadForm_add_shuntSusceptance`, `lossless_tarc_eq_norm_ratio`, `singlePort_lossless_tarc_eq_reflection_coeff`: incident and reflected power wave operators (`eq:Avec`, `eq:Bvec`), active power balance, and single-port reflection coefficient identity.
- [`TarcQFactor.lean`](Papers/arxiv_2605_12564/TarcQFactor.lean) (Section IV):
  - `HasMatrixDerivAt`, `hasMatrixDerivAt_mul`, `hasMatrixDerivAt_conjTranspose`: entrywise frequency differentiability of complex matrix-valued functions.
  - `tarcQFactor`: multiport TARC Q-factor $Q_{\Gamma^{\mathrm{t}}} = \frac{\omega_0}{2}\frac{\Vert \mathbf{\Lambda}\mathbf{y}'(\omega_0)\mathbf{v}\Vert}{\Vert \mathbf{k}_{\mathrm{i}}(\omega_0)\mathbf{v}\Vert}$ (`eq:QfactorTARCAdmittance`).
  - `hasDerivAt_quotient_second_of_extremum`, `efficiency_second_deriv_full`, `tarcQFactor_eq_sqrt_neg_second_deriv`: derivation of $\eta''(\omega_0)$ and the identity $\sqrt{-(\omega_0^2 / 2)\eta''(\omega_0)} = Q_{\Gamma^{\mathrm{t}}}$ at a matched resonant frequency (`eq:TARCQ`, `eq:EtaSecDerivative`, `eq:TotEffDDFull`).
- [`TarcAsymptotics.lean`](Papers/arxiv_2605_12564/TarcAsymptotics.lean) (Section IV):
  - `tarcFirstOrderApprox`, `bandwidthApproxFromQ`, `fractionalBandwidth_eq_bandwidthApproxFromQ`: first-order TARC approximation and symmetric fractional bandwidth relation $F = 2\Gamma^{\mathrm{t}}_{\max} / Q_{\Gamma^{\mathrm{t}}}$ (`eq:TARCApprox`, `eq:FBWApproxQ`).
  - `efficiency_taylor_second_order`, `tarc_first_order_asymptotic`: second-order Taylor expansion of lossless total efficiency and $O(\lvert\omega - \omega_0\rvert^2)$ error bound for the first-order TARC approximation (`eq:EfficiencyTaylorExpansion`, `eq:TARCApprox`).
  - `lossyTarcFirstOrderApprox`, `lossy_efficiency_le_rad_max`, `lossy_efficiency_taylor_second_order`, `lossy_tarc_first_order_asymptotic`: lossy efficiency bound $\eta \le \eta_{\mathrm{rad},\max} < 1$, second-order Taylor expansion around $\eta_{\max} < 1$, and $O(\lvert\omega - \omega_0\rvert^3)$ asymptotic accuracy of the lossy TARC approximation (`eq:TARCApproxLossy`).
- [`Specializations.lean`](Papers/arxiv_2605_12564/Specializations.lean) (Sections IV–VI and Appendix A):
  - `hasDerivAt_singlePort_admittance`, `tarcQFactor_singlePort_eq_impedanceQ`: single-port reduction $Q_{\Gamma^{\mathrm{t}}} = Q_Z$.
  - `aaltoQFactor`, `singleElementShuntSusceptance`, `hasDerivAt_singleElementShuntSusceptance`, `matched_eigenvector_uniform_impedance`, `tarcQFactor_eq_aaltoQFactor_of_eigenvector`: exact coincidence $Q_{\Gamma^{\mathrm{t}}} = Q_{\mathrm{ZM}}$ (`eq:QAalto`) on matched simultaneous eigenvectors tuned by single-element shunt capacitors or inductors.
  - `inPhasePortVector`, `outOfPhasePortVector`, `symmetricTwoPort_inPhase_eigenvector`, `symmetricTwoPort_outOfPhase_eigenvector`, `symmetricTwoPort_inPhase_tarcQFactor_eq_aaltoQFactor`, `symmetricTwoPort_outOfPhase_tarcQFactor_eq_aaltoQFactor`: symmetric two-port eigenspace decomposition and coincidence corollaries (Section V).
  - `triangleFeeding5Port`, `binomialFeeding5Port`, `dolphChebyshevFeeding5Port`, `exists_nonEigenvector_tarcQFactor_ne_aaltoQFactor`: five-port broadside feeding vectors and concrete matched coupled-port counterexample showing $Q_{\Gamma^{\mathrm{t}}} \ne Q_{\mathrm{ZM}}$ in general (Section VI).
  - `hasDerivAt_portAdmittance_of_admittanceDeriv`, `hasDerivAt_admittance_inv_impedance`, `hasDerivAt_portAdmittance`: Appendix A analytical frequency derivative of the reduced port admittance matrix (`eq:YmatDerivative1`).
