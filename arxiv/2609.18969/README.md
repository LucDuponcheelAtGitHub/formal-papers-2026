# A Gauge Sign Rule for Quantum Rotor Networks (`arXiv:2609.18969v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Swagata Acharya, *"A Gauge Sign Rule for Quantum Rotor Networks"* (`arXiv:2609.18969v1`).

## Source & Attribution

- **Title**: *A Gauge Sign Rule for Quantum Rotor Networks*
- **Author(s)**: Swagata Acharya
- **Copyright**: Copyright © 2026 Swagata Acharya (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.18969 (`arXiv:2609.18969v1`); arXiv quant-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized mathematical scope**: All analytical definitions, lemmas, propositions, and theorems of the paper are formalized with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
  - Compact $U(1)$ link connections on simple graphs, gauge transformations, Wilson loop fluxes, gauge invariance of loop fluxes, the discrete Poincaré lemma on graphs, completeness of loop fluxes up to gauge equivalence, and automatic flux-freeness on acyclic graphs (Section 2.1–2.2).
  - Quantum rotor networks in the integer charge basis, sign-freeness (stoquasticity) criteria, the gauge sign rule (`RotorNetwork.gauge_sign_rule`), tree/forest sign-freeness, gate-charge ($n_g$) independence of sign-freeness, and equivalence of truncated charge-basis sign-freeness for $|n_i| \le n_{\max}$ with $n_{\max} \ge 1$ (Section 2.2 and Section 6).
  - Truncated charge-basis Hamiltonian matrices, Hermiticity, unitary gauge covariance $\hat H(\theta + d\chi) = U_\chi^* \hat H(\theta) U_\chi$, gauge invariance of the characteristic polynomial, eigenvalues, ground-state energy $E_0$, frustration rate $\Delta_0$, thermal partition function $Z(\beta)$, and Monte Carlo average sign $\langle s \rangle$, flux-only dependence of observables, and the two-saddle interference profile $(1 - \cos W)/2$ (Section 2.3 and Section 3.1).
  - Realizations in the slave-rotor representation of the Hubbard/Mott transition (with $E_C = U/8$, $E_{ij} = t_{ij}|Q^f_{ij}|$, and emergent + spinon link phases $a_{ij} + \arg Q^f_{ij}$), compact $U(1)$ lattice gauge theory on plaquette complexes, and frustrated classical $XY$ ground-state minimization (Section 4.1–4.3).
  - Exact benchmark graph families—the single ring $C_\ell$, the $L$-triangle strip on $L + 2$ sites, and the $L$-plaquette square ladder on $2(L + 1)$ sites—together with concrete frustrated and unfrustrated realizations (Section 3.1–3.2 and Section 6).
- **Out of scope**: The numerical Lanczos exact-diagonalization and DMRG curve plots in Sections 3 and 6 (`data/*.dat`) are empirical numerical computations rather than mathematical theorems and are not reproduced as floating-point runs.

## Formalization Notes

- **Slave-rotor charging energy normalization (Section 4.1, Eq. (6))**: In Section 2.1, Eq. (1) writes the rotor Hamiltonian with diagonal charging term $\sum_i 4 E_C (\hat n_i - n_{g,i})^2$, while in Section 4.1, Eq. (6) displays the decoupled slave-rotor Hamiltonian as $H_\theta \simeq \frac{U}{2} \sum_i \hat L_i^2 - \sum_{\langle ij\rangle} t_{ij} |Q^f_{ij}| \cos(\theta_i - \theta_j - \theta^{\mathrm{eff}}_{ij})$ and the accompanying prose writes $E_C = U/2$ (a factor-of-4 difference relative to the coefficient $4 E_C$ in Eq. (1)). To match the displayed Hamiltonian of Eq. (6) verbatim, `Papers.arxiv_2609_18969.SlaveRotorModel.toRotorNetwork` sets `chargingEnergy := M.hubbardU / 8` so that $4 E_C = U/2$. Because the gauge sign rule depends only on off-diagonal hopping phases and is independent of diagonal charging terms, all sign-freeness equivalences hold identically under either normalization.

## Module Structure

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2609_18969.lean` | Overview | Top-level public re-export of all modules |
| `Papers/arxiv_2609_18969/Connection.lean` | Section 2.1–2.2 | `U1Connection`, `loopFlux`, `loopFlux_gaugeTransform`, `IsFluxFree`, `isFluxFree_iff_exists_potential`, `forall_loopFlux_eq_iff_gauge_equiv`, `isFluxFree_of_isAcyclic` |
| `Papers/arxiv_2609_18969/SignRule.lean` | Section 2.2, Section 6 | `RotorNetwork`, `IsSignFreeUnder`, `IsSignFree`, `gauge_sign_rule`, `isSignFree_of_isAcyclic`, `isSignFree_gateCharge_iff`, `IsTruncSignFree`, `truncated_gauge_sign_rule` |
| `Papers/arxiv_2609_18969/Hamiltonian.lean` | Section 2.3, Section 3.1 | `rotorMatrix`, `rotorMatrix_isHermitian`, `gaugeUnitary`, `rotorMatrix_gaugeTransform`, `eigenvalues_gaugeTransform`, `groundEnergy_gaugeTransform`, `frustrationRate_gaugeTransform`, `partitionFunction_gaugeTransform`, `averageSign_gaugeTransform`, `observables_eq_of_forall_loopFlux_eq`, `twoSaddleProfile` |
| `Papers/arxiv_2609_18969/Applications.lean` | Section 4.1–4.3 | `SlaveRotorModel`, `SlaveRotorModel.toRotorNetwork`, `SlaveRotorModel.isSignFree_iff_isFluxFree`, `SlaveRotorModel.triangleFlux`, `PlaquetteComplex`, `isSignFree_imp_forall_plaquetteBerryPhase_zero`, `RotorNetwork.exists_classicalXY_eq_unfrustrated_iff_isSignFree` |
| `Papers/arxiv_2609_18969/Benchmarks.lean` | Section 3.1–3.2, Section 6 | `ringGraph`, `ringGraph_isFluxFree_iff`, `ringSingleEdgeConnection_loopFlux_eq_uniform`, `triangularStripGraph`, `triangularStripGraph_isFluxFree_iff`, `squareLadderGraph`, `squareLadderGraph_isFluxFree_iff`, `topLegFluxConnection_loopFlux`, `unfrustratedTriangle_nonvacuous`, `frustratedTriangle_nonvacuous`, `chiralTriangleSlaveRotor_not_isSignFree` |
