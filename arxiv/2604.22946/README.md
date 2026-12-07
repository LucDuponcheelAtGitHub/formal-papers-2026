# Modeling Epidemic Spread with Strategic Vaccination and Socialization: a Mean Field Game Analysis

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the theoretical results in Huaning Liu and Gökçe Dayanıklı, *"Modeling Epidemic Spread with Strategic Vaccination and Socialization: a Mean Field Game Analysis"* (`arXiv:2604.22946v1`, submitted 2026-04-24, updated 2026-04-28).

## Formalization Notes

All references below refer to Huaning Liu and Gökçe Dayanıklı, *"Modeling Epidemic Spread with Strategic Vaccination and Socialization: a Mean Field Game Analysis"* (`arXiv:2604.22946v1`, submitted 2026-04-24, updated 2026-04-28).

### 1. `[0, 1]`-Clamping of Optimal Susceptible Socialization in Theorem 2.2

- **Source location**: Theorem 2.2, Eq. (5) (`arXiv:2604.22946v1`).
- **Note**: Section 2.2 constrains admissible socialization controls to $\alpha_t^k(e) \in [0, 1]$, and the proof of Theorem 2.2 minimizes the strongly convex quadratic Hamiltonian $\alpha \mapsto H^k(t, \mathrm{S}, z, \alpha, \nu, u)$ over $\alpha \in [0, 1]$. Eq. (5) records the unconstrained first-order stationary point
  $$\hat{\alpha}_t^k(\mathrm{S}) = \lambda_t^{k,\mathrm{S}} + \frac{\beta^k Z_t^k \bigl(u_t^k(\mathrm{S}) - u_t^k(\mathrm{I})\bigr)}{2 c_\lambda^k}$$
  without projecting onto $[0, 1]$. Because $u_t^k(\mathrm{S}) < u_t^k(\mathrm{I})$ on $[0, T)$, this expression is strictly less than $\lambda_t^{k,\mathrm{S}}$ and can become strictly negative when $\lambda_t^{k,\mathrm{S}}$ is small relative to $\beta^k Z_t^k (u_t^k(\mathrm{I}) - u_t^k(\mathrm{S})) / (2 c_\lambda^k)$.
- **Formalized counterexample** (`Papers/arxiv_2604_22946/UnclampedCounterexample.lean`):
  - `unclampedCounterexampleSIR : MultiPopSIR 1` sets $K = 1$, $T = 1$, $m = 1$, $w = 1$, $\beta = 1$, $\gamma = 1$, $\kappa = 1$, $c_\lambda = 1$, $c_\nu = 1$, $c_{\mathrm{I}} = 2$, $\lambda = (2/5, 1, 1)$, and $\pi_0 = (0, 1, 0)$. It satisfies all standing assumptions of the paper, including `ModelRegularity` (`modelRegularity_unclampedCounterexampleSIR`) and $c_\nu < c_{\mathrm{I}}$ (`vaccineCost_lt_infectionCost_unclampedCounterexampleSIR`).
  - `(unclampedCounterexampleU, unclampedCounterexampleP)` solves the unclamped FBODE system `IsFBODESolution` (`isFBODESolution_unclampedCounterexample`).
  - At $t = 0$, the unclamped expression is strictly negative (`unclampedOptAlpha_unclampedCounterexample_zero_neg`), so no admissible control in `EpidemicControl 1` can realize it (`not_exists_epidemicControl_eq_unclampedOptAlpha`).
- **Repaired formalization** (`Papers/arxiv_2604_22946/Characterization.lean`, `Papers/arxiv_2604_22946/FBODEExistence.lean`):
  - Projecting the stationary point onto $[0, 1]$ (`clampedOptAlpha`) yields the exact constrained minimizer of the Hamiltonian (`hamiltonian_S_opt_le`) and establishes the full MFNE characterization for arbitrary horizons $T > 0$ (`mfne_of_isClampedFBODESolution`).
  - Whenever an unclamped FBODE solution keeps `unclampedOptAlpha` inside $[0, 1]$ (`mfne_of_isFBODESolution_of_mem_Icc`), or automatically on short horizons $T \le \mathrm{shortTimeThreshold}(G)$ (`isFBODESolution_of_isClampedFBODESolution_shortTime`) and under `IsShortTimePosAlpha G` (`exists_fbodeSolution`, `exists_fbodeSolution_of_shortHorizon`), the clamped and unclamped systems coincide.

### 2. `[0, 1]`-Clamping of Optimal Susceptible Socialization in Theorem 3.1

- **Source location**: Theorem 3.1, Eq. (16) (`arXiv:2604.22946v1`).
- **Note**: In the population-awareness extension, Eq. (16) writes the same unconstrained formula $\hat{\alpha}_t^k(\mathrm{S}) = \lambda_t^{k,\mathrm{S}} + \beta^k Z_t^k (u_t^k(\mathrm{S}) - u_t^k(\mathrm{I})) / (2 c_\lambda^k)$ without projection onto $[0, 1]$. As in Theorem 2.2, this expression can become strictly negative even when all standing assumptions and the explicit short-time condition of Theorem 3.2 hold.
- **Formalized counterexample** (`Papers/arxiv_2604_22946/AwarenessBangBang.lean`):
  - `ceAwareSIR : MultiPopSIR 1` with `ceAwareCoeffs : AwarenessCoeffs 1` ($c_p^{\mathrm{S}} = c_p^{\mathrm{I}} = 1/100$, all other parameters as above) satisfies `ModelRegularity` (`modelRegularity_ceAwareSIR`), $c_p^{\mathrm{S}} < c_{\mathrm{I}}$ (`susceptibleWeight_lt_infectionCost_ceAware`), and the explicit Theorem 3.2 short-time bound `IsAwareShortTime` (`isAwareShortTime_ceAware`).
  - `(ceAwareU, ceAwareP)` solves the unclamped population-awareness FBODE `IsAwareFBODESolution` (`ceAware_isAwareFBODESolution`).
  - At $t = 0$, the unclamped expression is strictly negative (`unclampedOptAlpha_ceAware_zero_lt_zero`), so no admissible control in `EpidemicControl 1` matches it (`not_exists_epidemicControl_unclamped_ceAware`).
- **Repaired formalization** (`Papers/arxiv_2604_22946/AwarenessCharacterization.lean`, `Papers/arxiv_2604_22946/AwarenessBangBang.lean`):
  - Projecting onto $[0, 1]$ (`clampedOptAlpha`) yields the exact constrained Hamiltonian minimizer (`clampedAware_hamiltonianS_gap_nonneg`), the unconditional value-function representation (`awareValueFunction_eq_of_isClampedAwareFBODESolution`), and the MFNE characterization whenever `optVac` is càdlàg (`mfne_of_isClampedAwareFBODESolution`) or under the Theorem 3.2 short-time bang-bang regime (`mfne_of_isClampedAwareFBODESolution_of_bang_bang`).
  - Whenever an unclamped solution stays inside $[0, 1]$ and `optVac` is càdlàg, it induces an `IsAwareMFNE` directly (`mfne_of_isAwareFBODESolution_of_mem_Icc`).

### 3. Non-Càdlàg Feedback Vaccination from Upward Threshold Crossings in Theorem 3.1

- **Source location**: Theorem 3.1, Eq. (16) and Eq. (17) (`arXiv:2604.22946v1`), together with the admissible vaccination space $\mathcal{D} = D([0, T]; \mathbb{R})$ in Sections 2.1–2.2.
- **Note**: In contrast to the baseline model of Section 2 (Theorem 2.2, Eq. (5)–(6), and Theorem 2.5), where $u_t^k(\mathrm{S}) < u_t^k(\mathrm{I})$ on $[0, T)$ prevents $u_t^k(\mathrm{S})$ from crossing the threshold $c_\nu^k / \kappa^k$ upward and hence ensures that the strict-inequality indicator $\hat{\nu}_t^k = \mathbf{1}\{\kappa^k u_t^k(\mathrm{S}) > c_\nu^k\}$ is automatically right-continuous and càdlàg on $[0, T]$, Theorem 3.1 in the population-awareness model of Section 3 imposes no upper bound relating $c_p^{k,\mathrm{S}}$ to $c_{\mathrm{I}}^k$ or restricting the horizon $T$. Because the extra term $-c_p^{k,\mathrm{S}} P_t(\mathrm{I})$ enters $\dot{u}_t^k(\mathrm{S})$, a Carathéodory solution of the population-awareness FBODE system in Theorem 3.1 (Eq. (17)) can have $u_t^k(\mathrm{S})$ cross $c_\nu^k / \kappa^k$ strictly upward, at which point the feedback vaccination control in Eq. (16), $\mathbf{1}\{\kappa^k u_t^k(\mathrm{S}) > c_\nu^k\}$, takes the value $0$ at the last crossing time $\tau$ and $1$ immediately to its right, failing right-continuity and membership in $\mathcal{D}$.
- **Formalized counterexample** (`Papers/arxiv_2604_22946/AwarenessNonCadlagCounterexample.lean`):
  - `nonCadlagAwareSIR : MultiPopSIR 1` with `nonCadlagAwareCoeffs : AwarenessCoeffs 1` sets $K = 1$, $T = 2$, $m = 1$, $w = 1$, $\beta = 20$, $\kappa = 1/100$, $\gamma = 1$, $c_\lambda = 20$, $c_\nu = 17/10000$, $c_{\mathrm{I}} = 1/100$, $c_p^{\mathrm{S}} = 1$, $c_p^{\mathrm{I}} = 1/100$, $\lambda^{\mathrm{S}} = 1/2$, $\lambda^{\mathrm{I}}(t) = \min(1, \max(1/100, 2 - 2 t))$, $\lambda^{\mathrm{R}} = 1$, and $\pi_0 = (0, 1, 0)$. It satisfies every standing assumption of Sections 2–3, including `ModelRegularity` (`modelRegularity_nonCadlagAwareSIR`) and $c_\nu < c_{\mathrm{I}}$ (`vaccineCost_lt_infectionCost_nonCadlagAwareSIR`).
  - `(nonCadlagAwareU, nonCadlagAwareP)` solves both the unclamped and clamped population-awareness FBODE systems (`isAwareFBODESolution_nonCadlagAware`, `isClampedAwareFBODESolution_nonCadlagAware`), with `unclampedOptAlpha` remaining strictly inside $[49/100, 1) \subset (0, 1)$ everywhere on $[0, 2]$ (`unclampedOptAlpha_nonCadlagAware_mem_Ico`).
  - Yet `nonCadlagAwareU 0 .S 0 < 17/100 < nonCadlagAwareU 0 .S 1` (`nonCadlagAwareU_S_zero_lt`, `nonCadlagAwareU_S_one_gt`), so `optVac nonCadlagAwareSIR 0 nonCadlagAwareU` is not càdlàg on $[0, 2]$ (`not_isCadlag_optVac_nonCadlagAware`) and admits no matching `EpidemicControl 2` (`not_exists_epidemicControl_vaccine_nonCadlagAware`).
- **Repaired formalization** (`Papers/arxiv_2604_22946/AwarenessCharacterization.lean`, `Papers/arxiv_2604_22946/AwarenessBangBang.lean`, `Papers/arxiv_2604_22946/AwarenessBestResponse.lean`):
  - The value-function identity `awareValueFunction_eq_of_isClampedAwareFBODESolution` holds unconditionally for all clamped population-awareness FBODE solutions.
  - Admissible MFNE realization holds whenever `optVac G k u` is càdlàg on $[0, T]$ (`mfne_of_isClampedAwareFBODESolution`, `mfne_of_isAwareFBODESolution_of_mem_Icc`) and unconditionally under the Theorem 3.2 short-time condition `IsAwareShortTime` (`mfne_of_isClampedAwareFBODESolution_of_bang_bang`), with an explicit interior-jump witness in `awareWitness_bang_bang_mfne`.

## Source & Attribution

- **Title**: *Modeling Epidemic Spread with Strategic Vaccination and Socialization: a Mean Field Game Analysis*
- **Author(s)**: Huaning Liu, Gökçe Dayanıklı
- **Copyright**: Copyright © 2026 Huaning Liu, Gökçe Dayanıklı (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.22946 (`arXiv:2604.22946v1`, submitted 2026-04-24, updated 2026-04-28); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

All declarations live in `namespace Papers.arxiv_2604_22946` and are exported via `Papers/arxiv_2604_22946.lean`. Every theorem is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no `sorry`s and no additional axioms.

- **Theoretical scope**: Covers every compiled definition, assumption, lemma, and theorem in Sections 2 and 3 (and their Appendix proofs) of `arXiv:2604.22946v1`:
  - Multi-population SIR mean field game formulation, admissible continuous/càdlàg controls, CTMC transition-rate generators, costs, and Mean Field Nash Equilibrium (Definition 2.1).
  - Dynamic programming principle and time-Lipschitz regularity of the value function (§2.3).
  - FBODE characterization of MFNEs (Theorem 2.2), Model Regularity (Assumption 2.3), strict positivity of the mean-field aggregate (Lemma 2.4), and at-most-one-jump bang-bang equilibrium vaccination structure (Theorem 2.5).
  - Short-time Banach contraction well-posedness of the sub-FBODE with prescribed jump times (Lemma 2.6), uniform Lipschitz continuity of `t₁ ↦ u^{t₁}(S)` (Lemma 2.7), sub-FBODE at-most-one-crossing property (Lemma 2.8), continuity of the threshold hitting-time map with tangent-parabola sharpness (Lemma 2.9), and Brouwer fixed-point existence for the full FBODE system and bang-bang MFNEs (Theorem 2.10).
  - Population-awareness extension incorporating the composite infected proportion `P_t(I)`: FBODE characterization (Theorem 3.1), at-most-one-jump bang-bang equilibrium vaccination under short-time awareness bounds, and unconditional fixed-environment monotonicity of the value function, optimal vaccination rule, and best-response jump time with respect to awareness intensity `θ` and relative to the baseline `θ = 0` model (Theorem 3.2).
  - Calibrated parameter models of Tables 1–3 (`tableOneSinglePopSIR`, `tableTwoMultiPopSIR`, `tableOneAwarenessCoeffs`) and concrete joint witnesses (`awareWitness_bang_bang_mfne`, `tableOne_aware_best_response_jump_time_ge_baseline`), verified to satisfy `ModelRegularity`, short-horizon FBODE existence, and awareness short-time conditions.
- **Boundary of numerical material**: Section 4 presents an Euler-discretization fixed-point algorithm (Algorithm 1) and empirical numerical simulation plots rather than mathematical theorems; those numerical experiments are not formalized as discrete trajectories.
- **Verified statement discrepancies**:
  1. Both Theorem 2.2 (Eq. (5)) and Theorem 3.1 (Eq. (16)) state the susceptible socialization control without projection onto `[0, 1]`. Explicit counterexamples (`UnclampedCounterexample.lean` and `AwarenessBangBang.lean`) show that the unclamped formula can become strictly negative even when `ModelRegularity` and `c_ν < c_I` hold. Projecting onto `[0, 1]` (`clampedOptAlpha`) restores exact constrained Hamiltonian optimality for arbitrary horizons, while both systems agree automatically under explicit short-horizon bounds.
  2. Theorem 3.1 (Eq. (16)–(17)) states the equilibrium vaccination control `ν̂_t^k = 1_{κ^k u_t^k(S) > c_ν^k}` without ruling out upward crossings of `u_t^k(S)` across `c_ν^k / κ^k`. An explicit counterexample (`AwarenessNonCadlagCounterexample.lean`) solves the population-awareness FBODE with unclamped socialization strictly inside `(0, 1)` on `[0, 2]` while crossing `c_ν / κ` upward on `[0, 1]`, so `optVac` fails right-continuity and is not càdlàg in `D([0, T]; [0, 1])`. Requiring `optVac` to be càdlàg (`mfne_of_isClampedAwareFBODESolution`) or working in the Theorem 3.2 short-time bang-bang regime (`mfne_of_isClampedAwareFBODESolution_of_bang_bang`) restores full admissibility.
  See `## Formalization Notes` for full details.

## Canonical Shared Carriers

The formalization is built directly on shared canonical types from `Mathlib`, `TauCeti`, and `PaperLib`:

- **Probability simplex**: `ODE.massSimplex` (`PaperLib.Analysis.ODE.Compartmental`) instantiated on `EpidemicState := {S, I, R}` as `epidemicSimplex`.
- **Time-inhomogeneous CTMC evolution**: `Matrix.IsMarkovGenerator`, `Matrix.IsLocallyIntegrableGenerator`, `Matrix.markovEvolution`, and `Matrix.markovFlow` (`PaperLib.Probability.MarkovProcess.RateEvolution`).
- **Carathéodory ODEs & absolute continuity**: `ODE.IsCaratheodoryLipschitzOn` (`PaperLib.Analysis.ODE.Caratheodory`), `AbsolutelyContinuousOnInterval` (`Mathlib.MeasureTheory.Function.AbsolutelyContinuous`), and `IsCadlag` (`Mathlib.Topology.Order.Cadlag`).
- **Fixed-point machinery**: `ContractingWith` (`Mathlib.Topology.MetricSpace.Contracting`) for Lemma 2.6 and `TauCeti.brouwerFixedPoint_compactConvex_continuousOn` (`TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint`) for Theorem 2.10.

## Source Correspondence

| Source paper item (`arXiv:2604.22946v1`) | Module (`Papers/arxiv_2604_22946/`) | Key Lean declarations |
|:--- |:--- |:--- |
| §2.1–2.2, Def. 2.1, Eq. (1) | `Defs.lean` | `EpidemicState`, `MultiPopSIR`, `EpidemicControl`, `epidemicMatrix`, `controlledStateFlow`, `meanFieldAggregate`, `totalCost`, `valueFunction`, `IsMFNE` |
| §2.3, Eq. (2)–(4) (DPP & value Lipschitz) | `ValueRegularity.lean` | `costFrom_dpp`, `valueFunction_lipschitz_time`, `hamiltonian`, `hamiltonian_S_opt_le`, `hamiltonian_I_opt_le`, `hamiltonian_R_opt_le` |
| Thm. 2.2, Eq. (5)–(9) | `Characterization.lean`, `UnclampedCounterexample.lean` | `hjb_verification_clamped`, `mfne_of_isClampedFBODESolution`, `mfne_of_isFBODESolution_of_mem_Icc`, `isFBODESolution_of_isClampedFBODESolution_shortTime`, `not_exists_epidemicControl_eq_unclampedOptAlpha` |
| Assump. 2.3 & Lem. 2.4 | `Defs.lean`, `Characterization.lean` | `ModelRegularity`, `pos_Z_of_isClampedFBODESolution` |
| Thm. 2.5, Eq. (10)–(14) | `Characterization.lean` | `uS_lt_uI_of_isClampedFBODESolution`, `optVac_threshold_of_isClampedFBODESolution`, `charac_bang_bang` |
| Lem. 2.6 | `SubFBODEBounds.lean`, `SubFBODEOperators.lean`, `SubFBODEWellPosedness.lean` | `IsShortTimeContraction`, `contractingWith_subFBODEFixedPtMap`, `isSubFBODESolution_subFBODESol`, `subFBODESol_unique`, `existsUnique_subFBODESolution` |
| Lem. 2.7 | `SubFBODEWellPosedness.lean` | `subFBODESolFlow_dist_le`, `subFBODESolU_S_dist_le`, `continuous_subFBODESolUSPath`, `continuousOn_subFBODESolUSPath` |
| Lem. 2.8 | `FBODEExistence.lean` | `pos_Z_of_isSubFBODESolution`, `uS_lt_uI_of_isSubFBODESolution`, `hasDerivWithinAt_uS_at_crossing_of_isSubFBODESolution`, `subFBODE_one_jump`, `subFBODESolUSPath_mem_thresholdCrossingSet` |
| Lem. 2.9 | `HittingTime.lean` | `thresholdCrossingSet`, `hittingTimeMap`, `continuousOn_hittingTimeMap`, `continuous_hittingTimeMap_restrict`, `not_continuousOn_hittingTimeMap_unguarded` |
| Thm. 2.10 | `FBODEExistence.lean` | `jumpTimeUpdateMap`, `continuousOn_jumpTimeUpdateMap`, `exists_fixedPt_jumpTimeUpdateMap`, `exists_clampedFBODESolution`, `exists_fbodeSolution`, `exists_fbodeSolution_of_shortHorizon`, `exists_mfne_of_shortHorizon` |
| §3, Thm. 3.1, Eq. (15)–(17) | `AwarenessDefs.lean`, `AwarenessCharacterization.lean`, `AwarenessBangBang.lean`, `AwarenessNonCadlagCounterexample.lean` | `AwarenessCoeffs`, `compositeInfected`, `IsAwareMFNE`, `IsClampedAwareFBODESolution`, `awareValueFunction_eq_of_isClampedAwareFBODESolution`, `mfne_of_isClampedAwareFBODESolution`, `mfne_of_isAwareFBODESolution_of_mem_Icc`, `not_exists_epidemicControl_unclamped_ceAware`, `not_isCadlag_optVac_nonCadlagAware`, `not_exists_epidemicControl_vaccine_nonCadlagAware` |
| Thm. 3.2 | `AwarenessBangBang.lean`, `AwarenessBestResponse.lean` | `pos_Z_of_isClampedAwareFBODESolution`, `uS_lt_uI_of_isClampedAwareFBODESolution`, `aware_charac_bang_bang`, `mfne_of_isClampedAwareFBODESolution_of_bang_bang`, `awareValueFunction_mono_theta`, `aware_optVac_mono_theta`, `existsUnique_bestResponse_jump_time`, `aware_best_response_jump_time_mono`, `aware_best_response_jump_time_ge_baseline` |
| Tables 1–3 parameter calibrations & joint witnesses | `Defs.lean`, `FBODEExistence.lean`, `AwarenessBangBang.lean`, `AwarenessBestResponse.lean` | `tableOneSinglePopSIR`, `tableTwoMultiPopSIR`, `exists_fbodeSolution_tableOne_shortHorizon`, `exists_fbodeSolution_tableTwo_shortHorizon`, `tableOneAwarenessCoeffs`, `isAwareShortTime_tableOne_tenth`, `isAwareShortTime_tableOne_half`, `awareWitness_bang_bang_mfne`, `tableOne_aware_best_response_jump_time_ge_baseline` |
