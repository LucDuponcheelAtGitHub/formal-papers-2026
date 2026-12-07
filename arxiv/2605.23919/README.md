# Formalization of `arXiv:2605.23919v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *"Stochastic compliance/evasion dynamics in tax models: a piecewise deterministic Markov process approach"* by Jonas Mayr, Amira Meddah, and Irene Tubikanec.

## Source & Attribution

- **Title**: *Stochastic compliance/evasion dynamics in tax models: a piecewise deterministic Markov process approach*
- **Author(s)**: Jonas Mayr, Amira Meddah, Irene Tubikanec
- **Copyright**: Copyright © 2026 Jonas Mayr, Amira Meddah, Irene Tubikanec (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.23919 (`arXiv:2605.23919v1`); arXiv physics.soc-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

| Module | File | Contents |
| --- | --- | --- |
| `Papers.arxiv_2605_23919` | `Papers/arxiv_2605_23919.lean` | Public umbrella importing all paper modules |
| `Papers.arxiv_2605_23919.DeterministicModel` | `Papers/arxiv_2605_23919/DeterministicModel.lean` | Simplex state space $\mathcal{X}$, payment probabilities (Table 1), effective tax rates, kinetic coefficients $C^{(j,\alpha)}_{(h,\beta);(l,\vartheta)}$ and $T^{(j,\alpha)}_{(h,\beta);(l,\vartheta)}(x)$, and vector-field conservation laws |
| `Papers.arxiv_2605_23919.DeterministicFlow` | `Papers/arxiv_2605_23919/DeterministicFlow.lean` | Global forward ODE existence & uniqueness (Property 1), simplex trapping & population conservation (Property 2), global income and sector-share conservation along $\phi(t, x_0)$ (Property 3), joint continuity, equilibrium characterization of limits, and empirical stationarity predicate (Property 4) |
| `Papers.arxiv_2605_23919.AuditImitationPDMP` | `Papers/arxiv_2605_23919/AuditImitationPDMP.lean` | Audit PDMP (Proposition 1, Remark 3) and behavioural imitation PDMP (Proposition 2, Remark 5), including Poisson-thinning stochastic processes and marginal laws |
| `Papers.arxiv_2605_23919.CombinedPDMP` | `Papers/arxiv_2605_23919/CombinedPDMP.lean` | Combined audit–imitation PDMP $(\phi, \Lambda, Q)$, positive rate lower bound, proper no-self-jump kernel, stochastic sample paths, expected income conservation, and empirical stationarity predicate (Remarks 7 & 8) |
| `Papers.arxiv_2605_23919.SimulationAndExample` | `Papers/arxiv_2605_23919/SimulationAndExample.lean` | Illustrative $3 \times 2$ tax economy, initial conditions $x_0^{(1)}, x_0^{(2)}, x_0^{(3)}$, conserving Euler scheme with uniform positive step-size bound, Lewis–Shedler thinning, and Algorithm 1 |

Reusable piecewise deterministic Markov process (PDMP) definitions, sample-path trajectory constructors, càdlàg regularity, two-mechanism jump kernels, Lewis–Shedler thinning bounds, and Poisson-thinning sample spaces are formalized in `PaperLib.Probability.MarkovProcess.PiecewiseDeterministic` (`PaperLib/Probability/MarkovProcess/PiecewiseDeterministic.lean`).

## Paper-to-Lean Index (`arXiv:2605.23919v1`)

| Paper Item | Source Reference | Lean Declaration |
| --- | --- | --- |
| Canonical payment probabilities $p_{h,l}$ | Section 2, Eq. (1) and Table 1 | `canonicalPaymentProb`, `canonicalPaymentProb_zero_left`, `canonicalPaymentProb_right_last`, `canonicalPaymentProb_diag`, `canonicalPaymentProb_to_poorest`, `canonicalPaymentProb_from_richest`, `canonicalPaymentProb_interior` |
| Effective tax rate $\theta_{j,\alpha} = \theta_{\mathrm{ev}}(\alpha) \tau_j$ | Section 2, Eq. (2) | `TaxEconomy`, `effectiveTaxRate` |
| Kinetic tax evasion ODE & coefficients | Section 2, Eqs. (3)–(4) | `exchangeCoeff`, `sum_exchangeCoeff_eq_one`, `exchangeCoeff_nonneg`, `exchangeCoeff_le_one`, `redistributionTerm`, `sum_redistributionTerm_eq_zero`, `taxVectorField`, `sum_taxVectorField_eq_zero`, `sectorPopulation_taxVectorField_eq_zero`, `globalIncome_taxVectorField_eq_zero` |
| Property 1 (Existence of a unique solution) | Section 2, Property 1 | `existsUnique_taxFlow`, `taxFlow`, `taxFlow_add`, `continuousOn_taxFlow_uncurry` |
| Property 2 (Population conservation) | Section 2, Property 2 | `taxFlow_mem_taxSimplex`, `totalPopulation_taxFlow`, `sectorPopulation_taxFlow` |
| Property 3 (Global income conservation) | Section 2, Property 3 | `globalIncome_taxFlow` |
| Property 4 (Empirical ODE stationarity) | Section 2, Property 4 | `taxFlow_stationary_of_tendsto`, `SameSectorRatioAndIncome`, `EmpiricalODEStationarity` |
| Illustrative $3 \times 2$ setting & initial conditions | Section 2, Eq. (5); Section 4.3, Eq. (11) | `exampleTaxEconomy`, `example_effectiveTaxRate_entries`, `example_paymentProb_entries`, `example_exchangeCoeff_bounds`, `exampleInit1`, `exampleInit2`, `exampleInit3`, `sameSectorRatioAndIncome_exampleInit1_init2`, `empiricalODEStationarity_exampleInit_common_limit`, `ae_nonExplosion_exampleCombinedPDMP` |
| Simplex state space $\mathcal{X}$ | Section 4.1, Eq. (8) | `taxSimplex`, `convex_taxSimplex`, `TaxSimplexState` |
| Audit intensity $\lambda_{\mathrm{audit}}$ & update map $\Psi$ | Section 4.1, Eqs. (6)–(7); Section 4.3.1, Eq. (12) | `auditRate`, `auditRate_le_gamma`, `auditMap`, `tendsto_iterate_auditMap_evader`, `tendsto_iterate_auditMap_compliant`, `auditKernel`, `auditPDMPCharacteristic`, `constAuditPDMPCharacteristic` |
| Proposition 1 (Audit simplex invariance & conservation) | Section 4.1, Proposition 1 | `auditMap_mem_taxSimplex`, `globalIncome_auditMap`, `auditPDMPTrajectory_mem_taxSimplex`, `isCadlag_auditPDMPTrajectory`, `globalIncome_auditPDMPTrajectory`, `ae_nonExplosion_and_conservation_auditPDMPProcess` |
| Remark 3 (Empirical audit stationarity) | Section 4.1, Remark 3 | `auditPDMPLaw`, `EmpiricalAuditStationarity` |
| Imitation intensity $\lambda_{\mathrm{imitation}}$ & update map $\Phi$ | Section 4.2, Eqs. (9)–(10); Section 4.3.2, Eq. (13) | `imitationRate`, `imitationRate_le_eta`, `imitationMap`, `tendsto_iterate_imitationMap_nonlast`, `tendsto_iterate_imitationMap_last`, `imitationKernel`, `imitationPDMPCharacteristic`, `constImitationPDMPCharacteristic` |
| Proposition 2 (Imitation simplex invariance & conservation) | Section 4.2, Proposition 2 | `imitationMap_mem_taxSimplex`, `globalIncome_imitationMap`, `imitationPDMPTrajectory_mem_taxSimplex`, `isCadlag_imitationPDMPTrajectory`, `globalIncome_imitationPDMPTrajectory`, `ae_nonExplosion_and_conservation_imitationPDMPProcess` |
| Remark 5 (Empirical imitation stationarity) | Section 4.2, Remark 5 | `imitationPDMPLaw`, `EmpiricalImitationStationarity` |
| Combined PDMP $(\phi, \Lambda, Q)$ & Remarks 7–8 | Section 5.1, Eqs. (14)–(15), transition kernel $Q$, Remarks 7–8 | `combinedRate`, `min_le_combinedRate`, `combinedKernel`, `isProperPDMPKernel_combinedKernel`, `combinedPDMPCharacteristic`, `constCombinedPDMPCharacteristic`, `combinedPDMPTrajectory_mem_taxSimplex`, `isCadlag_combinedPDMPTrajectory`, `globalIncome_combinedPDMPTrajectory`, `ae_nonExplosion_and_conservation_combinedPDMPProcess`, `integral_globalIncome_combinedPDMPLaw`, `integral_globalIncome_of_tendsto_combinedPDMPLaw`, `EmpiricalCombinedStationarity` |
| Conserving Euler method | Appendix A.1 (modified Euler scheme) | `standardEulerStep`, `conservingEulerStep`, `totalPopulation_conservingEulerStep`, `conservingEulerStep_mem_taxSimplex`, `exists_pos_step_standardEulerStep_nonneg`, `exists_pos_step_conservingEulerIterate_mem` |
| Lewis–Shedler thinning & Algorithm 1 | Appendix A.2–A.3 (thinning method, Algorithm 1) | `thinningRateBound`, `combinedThinningAcceptProb`, `volume_restrict_Icc_le_combinedThinningAcceptProb`, `PDMPSimIterate`, `exampleInitialSimIterate`, `pdmpSimStep`, `pdmpSimRun`, `pdmpSimStep_mem_taxSimplex`, `exists_pos_step_pdmpSimStep_mem_taxSimplex`, `pdmpSimRun_mem_taxSimplex` |

## Formalization Notes

- All proved theorems in `Papers.arxiv_2605_23919` and `PaperLib.Probability.MarkovProcess.PiecewiseDeterministic` compile with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Long-time convergence statements described in the paper as supported by numerical evidence rather than proved analytically (Property 4 in Section 2, Remark 3 in Section 4.1, Remark 5 in Section 4.2, and Remark 8 in Section 5.1) are formalized as explicit `Prop` predicates (`EmpiricalODEStationarity`, `EmpiricalAuditStationarity`, `EmpiricalImitationStationarity`, `EmpiricalCombinedStationarity`).
- Numerical simulation plots (Figures 0–15) are computational illustrations in the paper; the underlying mathematical model, $3 \times 2$ benchmark parameters, conserving Euler scheme, thinning acceptance probability bounds, and Algorithm 1 transition step are formalized in `SimulationAndExample.lean`.
