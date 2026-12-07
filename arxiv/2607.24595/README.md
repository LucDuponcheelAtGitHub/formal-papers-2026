# Fixed-time stabilization of systems with nilpotent matrices in the presence of large unknown delays (`arXiv:2607.24595v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, assumptions, theorems, propositions, remarks, and numerical system examples in:

> Kang-Kang Zhang, Emilia Fridman, and Pengfei Wang, *Fixed-time stabilization of systems with nilpotent matrices in the presence of large unknown delays*, `arXiv:2607.24595v3` (updated November 11, 2026; `arXiv math.OC`).

All declarations and proofs are verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Mathematical Scope

- **Continuous-time results (Section 2 & Appendix A1)**:
  - **Definitions 1–2** (Section 2): General $3h$-periodic $C^1$ admissible weighting functions (`IsAdmissibleWeight`) and continuous-time fixed-time input-to-state stability (`IsCtFixedTimeISS`).
  - **Assumption 1 & Theorem 1 (Eqs. (2)–(3))** (Section 2.1): Exact fixed-time stabilization $x(t) = 0$ and $u(t) = 0$ for $t \ge 3qh$ under Kalman controllability of $(A, B_0)$, nilpotency index $q \le n$ ($A^q = 0, A^{q-1} \ne 0$, Kalman rank equality `CtNominalAssump.kalman_rank_eq`), and $0 \le \tau_0 \le \tau_M \le h$ (`ctNominal_fixedTime_stabilization`), together with explicit closed-loop Carathéodory trajectory existence and uniqueness (`isCtSol_nominalClosedLoopTraj`, `ctNominal_sol_unique`, `ctNominal_fixedTime_iss_zeroDist`).
  - **Remarks 1–2** (Section 2.1): Similarity invariance (`ctNominalAssump_conj_iff`, `IsCtSol.conj`), canonical single-input/cyclic-input integrator-chain reductions (`exists_integratorChain_conj_singleInput`, `isCtSol_exists_integratorChain_conj`, `exists_integratorChain_conj_of_cyclicInput`), multi-input non-single-chain witness (`not_exists_single_integratorChain_conj_twoByTwo_zero`), and Remark 2 uniform a priori settling-time bound $3qh$ independent of $x_0$ and compact initial sets $\mathcal{X}_0$ (`ctNominal_remark2_uniform_settlingTime`).
  - **Assumption 2 & Remark 3** (Section 2.2): Computable explicit small-gain thresholds guaranteeing $\|F^q\| < 1/2$, geometric summability of $F^i$, and $\rho(l) < 1$ for all $l \ge q$ (`ctRemark3_thresholds_sufficient`, `ctRemark3_exists_ctRho_lt`), plus exponential decay-rate divergence as uncertainty bounds vanish (`ctRemark3_decay_rate_tendsto_atTop`).
  - **Remark 4** (Section 2.2): Unknown perturbed drift $\widetilde{A} = A + \Delta A$ absorbed into the sector nonlinearity (`ctRemark4_perturbedDrift_isCtSol`, `ctRemark4_perturbedDrift_sector`, `ctRemark4_perturbedDrift_almostFixedTimeISS`).
  - **Theorem 2 (Eq. (16))** (Section 2.2): Almost fixed-time ISS (`ctPerturbed_almostFixedTimeISS`, `ctPerturbed_almostFixedTimeISS_of_const_bounds`), decay-rate divergence (`ctPerturbed_almostFixedTimeISS_of_small_pert`), and unperturbed `IsCtFixedTimeISS` when $\Delta B = 0$ and $f_0 = 0$ (`ctPerturbed_unperturbed_fixedTimeISS`, `ctPerturbed_unperturbed_isCtFixedTimeISS`).
  - **Remarks 5–6** (Section 2.2): Zero-delay regime $\tau_0 = 0$ (`ctRemark5_zeroDelay_delta_eq_zero`, `ctRemark5_zeroDelay_period_bound`) and time-axis shift equivalence for unknown constant input delay $\tau_1$ (`ctRemark6_inputDelay_shift`, `ctRemark6_inputDelay_iss`, `ctRemark6_inputDelay_unperturbed_fixedTimeISS`).
  - **Proposition 1 (Eq. (17)) & Remark 7** (Section 2.3): Unknown measurable fast-varying delay $0 \le \tau(t) \le \tau_M \le h$ for the scalar single integrator ($A = 0$, $n = 1$, $m = 1$) in both `EuclideanSpace ℝ (Fin 1)` and `ℝ → ℝ` (`ctScalarFastVarying_almostFixedTimeISS`, `ctScalarFastVarying_almostFixedTimeISS_three_mul`, `ctScalarFastVarying_unperturbed_fixedTimeISS`, `ctScalarFastVarying_unperturbed_isCtFixedTimeISS`, `ctScalarFastVarying_noise_free`, `ctScalarFastVarying_*_real`); and Remark 7 delay-compensated controller `ctControlCompensated` for general controllable pairs (`ctRemark7_knownFastVaryingDelay_cancellation`, `ctRemark7_knownFastVaryingDelay_almostFixedTimeISS`, `ctRemark7_knownFastVaryingDelay_unperturbed_isCtFixedTimeISS`, `ctRemark7_knownFastVaryingDelay_noise_free`) together with the $2 \times 2$ uncompensated non-nilpotency witness (`ctRemark7_uncompensated_not_nilpotent`).
- **Discrete-time results (Section 3 & Appendix A2)**:
  - **Definition 3 & Assumptions 3–4** (Section 3 & Section 3.1): Discrete-time fixed-time ISS (`IsDtFixedTimeISS`), nilpotency index $q_{\mathrm{d}} \le n$ (`DtNominalAssump`), and contraction coefficients `dtRho`, `dtRho0`, `dtRho1`.
  - **Remark 8** (Section 3.1): Explicit computable small-gain thresholds (`remark8_sufficient_bounds`, `remark8_exists_small_thresholds`) and decay-rate divergence (`remark8_decay_rate_tendsto_atTop`).
  - **Theorem 3 (Eqs. (25)–(26))** (Section 3.1): Almost fixed-time ISS for $k \ge 3(q_{\mathrm{d}} + 1)h$ (`theorem3_almost_fixed_time_iss`, `theorem3_almost_fixed_time_iss_of_bounds`, `theorem3_almost_fixed_time_iss_of_small_pert`), unperturbed `IsDtFixedTimeISS` (`theorem3_fixed_time_iss_unperturbed_three_qd`, `theorem3_fixed_time_iss_unperturbed`, `theorem3_isDtFixedTimeISS_unperturbed`), and noise-free stabilization (`theorem3_fixed_time_convergence_noise_free`).
  - **Proposition 2 (Eq. (27))** (Section 3.2): Discrete-time scalar single integrator ($A_{\mathrm{d}} = 1$) with unknown fast-varying delay $d(k) \le D_M$ (`proposition2_fastVarying_delay`, `proposition2_fastVarying_delay_unperturbed`, `proposition2_isDtFixedTimeISS_unperturbed`, `proposition2_fastVarying_delay_noise_free`, `proposition2_fastVarying_delay_scalar`, `proposition2_isDtFixedTimeISS_scalar_unperturbed`, `proposition2_fastVarying_delay_scalar_noise_free`).
- **Simulation models (Section 4)**:
  - Controllability, nilpotency/unipotency, linear and Euclidean Cauchy–Schwarz sector bounds, computable Remark 3 / Remark 8 sufficiency verifications, and closed-loop stabilization/ISS witnesses for Examples 1–4 (`ex1_*`, `ex2_*` in `ExamplesAndCounterexamples.lean`; `ex3_*`, `ex4_*` in `ExamplesHigherOrderAndDelay.lean`). (Numerical trajectory plots in Figs. 1–4 are illustrative simulation responses and are not formalized as theorems.)

## Statement-to-Declaration Map

| Source item (`arXiv:2607.24595v3`) | Lean declaration(s) in `Papers.arxiv_2607_24595` | Module |
|:--- |:--- |:--- |
| Definition 1 (Section 2) | `IsAdmissibleWeight`, `isAdmissibleWeight_ctWeight` | `ContinuousDefs.lean` |
| Definition 2 (Section 2) | `IsCtFixedTimeISS` | `ContinuousDefs.lean` |
| Assumption 1 (Section 2.1) | `CtNominalAssump`, `ctKalmanMatrix`, `CtNominalAssump.kalman_rank_eq` | `ContinuousNominal.lean` |
| Theorem 1 (Eqs. (2)–(3), Section 2.1) | `ctNominal_fixedTime_stabilization`, `isCtSol_nominalClosedLoopTraj`, `ctNominal_sol_unique`, `ctNominal_fixedTime_iss_zeroDist` | `ContinuousNominal.lean` |
| Remark 1 (Section 2.1) | `ctNominalAssump_conj_iff`, `IsCtSol.conj`, `exists_integratorChain_conj_singleInput`, `isCtSol_exists_integratorChain_conj`, `exists_integratorChain_conj_of_cyclicInput`, `not_exists_single_integratorChain_conj_twoByTwo_zero` | `ContinuousNominal.lean` |
| Remark 2 (Section 2.1) | `ctNominal_remark2_uniform_settlingTime` | `ContinuousNominal.lean` |
| Assumption 2 (Section 2.2) | `ctRho`, `ctRho0`, `ctRho1` (hypotheses in `ctPerturbed_almostFixedTimeISS`) | `ContinuousDefs.lean` |
| Remark 3 (Section 2.2) | `ctRemark3_thresholds_sufficient`, `ctRemark3_exists_ctRho_lt`, `ctRemark3_decay_rate_tendsto_atTop` | `ContinuousRemark3Bounds.lean` |
| Remark 4 (Section 2.2) | `ctRemark4_perturbedDrift_isCtSol`, `ctRemark4_perturbedDrift_sector`, `ctRemark4_perturbedDrift_almostFixedTimeISS` | `ContinuousPerturbed.lean` |
| Theorem 2 (Eq. (16), Section 2.2) | `ctPerturbed_almostFixedTimeISS`, `ctPerturbed_almostFixedTimeISS_of_small_pert`, `ctPerturbed_unperturbed_fixedTimeISS`, `ctPerturbed_unperturbed_isCtFixedTimeISS` | `ContinuousPerturbed.lean` |
| Remark 5 (Section 2.2) | `ctRemark5_zeroDelay_delta_eq_zero`, `ctRemark5_zeroDelay_period_bound` | `ContinuousPerturbed.lean` |
| Remark 6 (Section 2.2) | `ctRemark6_inputDelay_shift`, `ctRemark6_inputDelay_iss`, `ctRemark6_inputDelay_unperturbed_fixedTimeISS` | `ContinuousPerturbed.lean` |
| Proposition 1 (Eq. (17), Section 2.3) | `ctScalarFastVarying_almostFixedTimeISS`, `ctScalarFastVarying_almostFixedTimeISS_three_mul`, `ctScalarFastVarying_unperturbed_fixedTimeISS`, `ctScalarFastVarying_unperturbed_isCtFixedTimeISS`, `ctScalarFastVarying_noise_free`, `ctScalarFastVarying_*_real` | `ContinuousFastVarying.lean` |
| Remark 7 (Section 2.3) | `ctGainCompensated_mul_exp_neg`, `ctRemark7_knownFastVaryingDelay_cancellation`, `ctRemark7_knownFastVaryingDelay_almostFixedTimeISS`, `ctRemark7_knownFastVaryingDelay_unperturbed_isCtFixedTimeISS`, `ctRemark7_knownFastVaryingDelay_noise_free`, `ctRemark7_uncompensated_not_nilpotent` | `ContinuousCompensatedTraj.lean`, `ContinuousCompensatedDelay.lean` |
| Definition 3 (Section 3) | `IsDtFixedTimeISS` | `DiscreteDefs.lean` |
| Assumptions 3–4 (Section 3.1) | `DtNominalAssump`, `dtRho`, `dtRho0`, `dtRho1` | `DiscreteDefs.lean` |
| Remark 8 (Section 3.1) | `remark8_sufficient_bounds`, `remark8_exists_small_thresholds`, `remark8_decay_rate_tendsto_atTop` | `DiscreteBounds.lean` |
| Theorem 3 (Eqs. (25)–(26), Section 3.1) | `theorem3_almost_fixed_time_iss`, `theorem3_almost_fixed_time_iss_of_bounds`, `theorem3_almost_fixed_time_iss_of_small_pert`, `theorem3_fixed_time_iss_unperturbed_three_qd`, `theorem3_fixed_time_iss_unperturbed`, `theorem3_isDtFixedTimeISS_unperturbed`, `theorem3_fixed_time_convergence_noise_free` | `DiscreteTime.lean` |
| Proposition 2 (Eq. (27), Section 3.2) | `proposition2_fastVarying_delay`, `proposition2_fastVarying_delay_unperturbed`, `proposition2_isDtFixedTimeISS_unperturbed`, `proposition2_fastVarying_delay_noise_free`, `proposition2_fastVarying_delay_scalar`, `proposition2_isDtFixedTimeISS_scalar_unperturbed`, `proposition2_fastVarying_delay_scalar_noise_free` | `DiscreteTime.lean` |
| Examples 1–2 (Eqs. (28)–(29), Sections 4.1–4.2) | `ex1_ctNominalAssump`, `ex1_sector_bound_euclid`, `ex1_case1_witness`, `ex1_case1_noisy_witness`, `ex1_remark3_sufficient_case1`, `ex2_norm_bd0`, `ex2_dtNominalAssump`, `ex2_sector_bound_euclid`, `ex2_case1_witness`, `ex2_case1_noisy_witness`, `ex2_remark8_sufficient_case1` | `ExamplesAndCounterexamples.lean` |
| Examples 3–4 (Sections 4.3–4.4) | `ex3_ctNominalAssump`, `ex3_general_fixedTime`, `ex3_special_ic_one_period`, `ex3_special_ic_noisy_fixedTimeISS`, `ex3_noise_free_witness`, `ex3_special_ic_noisy_witness`, `measurable_ex4Tau`, `ex4_ctGramian_five`, `isCtSol_ex4ClosedLoopTraj`, `ex4_noise_free_witness`, `ex4_noisy_fixedTimeISS_witness` | `ExamplesHigherOrderAndDelay.lean` |

## Module Map

- `Papers/arxiv_2607_24595.lean`: Umbrella export module importing all paper submodules.
- `Papers/arxiv_2607_24595/Common.lean`: Euclidean matrix-vector bridge `matMulVec`, exponential `L2` operator-norm bounds, unipotent nilpotency lemmas, and `intervalSupNorm`.
- `Papers/arxiv_2607_24595/ContinuousDefs.lean`: Continuous-time periodic act-and-wait controller (`ctSwitch`, `ctWeight`, `IsAdmissibleWeight`, `IsCtFixedTimeISS`, `ctGramian`, `ctGain`, `ctControl`), Carathéodory solution predicate `IsCtSol`, variation-of-constants formulas, and perturbed constants (`ctDelta`, `ctTheta`, `ctF`, `ctEta`, `ctAlpha1`, `ctAlpha2`, `ctRho`, `ctDeltaGain`).
- `Papers/arxiv_2607_24595/ContinuousNominal.lean`: Nominal fixed-time stabilization (Theorem 1 with nilpotency index `q ≤ n`), Kalman rank equality, explicit trajectory construction, Remark 2 uniform settling-time bound, and Remark 1 similarity invariance and canonical integrator-chain reductions.
- `Papers/arxiv_2607_24595/ContinuousRemark3Bounds.lean`: Remark 3 computable small-gain thresholds (`ctF0`, `ctCTheta`, `ctM`, `ctEtaBar`, `ctAlpha1Bar`), contraction existence, and decay-rate divergence.
- `Papers/arxiv_2607_24595/ContinuousPerturbedBounds.lean`: Appendix A1 wait/active transition formulas, epoch-step identities, and delay-contraction window bounds.
- `Papers/arxiv_2607_24595/ContinuousUnperturbedTraj.lean`: Compensated controller `ctControlCompensated`, shift-origin ISS bootstrap, generalized controller `genControl`, and causal trajectory construction `unperturbedGenTraj`.
- `Papers/arxiv_2607_24595/ContinuousPerturbed.lean`: Perturbed almost fixed-time ISS (Theorem 2), unperturbed `IsCtFixedTimeISS`, Remark 4 perturbed drift, Remark 5 zero-delay regime, and Remark 6 input delay.
- `Papers/arxiv_2607_24595/ContinuousCompensatedTraj.lean`: Remark 7 gain-delay cancellation, compensated forcing residual `compPiW`, gain `ctCompDeltaGain`, and period-epoch bounds.
- `Papers/arxiv_2607_24595/ContinuousCompensatedDelay.lean`: Remark 7 known fast-varying delay almost fixed-time ISS, unperturbed `IsCtFixedTimeISS`, noise-free stabilization, and `2 × 2` uncompensated non-nilpotency witness.
- `Papers/arxiv_2607_24595/ContinuousFastVarying.lean`: Section 2.3 scalar single integrator (`A = 0`) unknown fast-varying delay ISS and stabilization (Proposition 1) in `Fin 1` and `ℝ → ℝ`.
- `Papers/arxiv_2607_24595/DiscreteDefs.lean`: Discrete-time `IsDtFixedTimeISS` (Definition 3), `DtNominalAssump`, switching, Gramian, gain, controller, variation-of-constants formulas (`IsDtSol`), and contraction constants (`dtDeltaBlock`, `dtThetaBlock`, `dtFd`, `dtEta`, `dtAlpha1`, `dtAlpha2`, `dtRho`, `dtDeltaGain`).
- `Papers/arxiv_2607_24595/DiscreteBounds.lean`: Causal trajectory construction (`dtClosedLoopTraj`), Remark 8 small-gain bounds and rate divergence, and Appendix A2 step/window bounds.
- `Papers/arxiv_2607_24595/DiscreteTime.lean`: Section 3.1 Theorem 3 almost fixed-time ISS, rate divergence, unperturbed `IsDtFixedTimeISS`, and Section 3.2 Proposition 2 scalar fast-varying delay stabilization.
- `Papers/arxiv_2607_24595/ExamplesAndCounterexamples.lean`: Section 4 Examples 1 and 2 system models, Euclidean Cauchy–Schwarz sector bounds, Remark 3 / Remark 8 sufficiency checks, and closed-loop witnesses.
- `Papers/arxiv_2607_24595/ExamplesHigherOrderAndDelay.lean`: Section 4 Examples 3 and 4 triple integrator and scalar single integrator models, period-1 special initial condition stabilization, and fast-varying delay trajectory witnesses.
- `PaperLib/Analysis/DelayContraction/Basic.lean`: Reusable trajectory-based delay-contraction bootstrap inequalities (`ODE.delayContraction_max_bootstrap`, `ODE.delayContraction_div_le_div_sq`, `ODE.delayContraction_pow_succ_le_exp`, `ODE.discreteDelayContraction_Icc`).

## Formalization Notes

None.

## Source & Attribution

- **Title**: *Fixed-time stabilization of systems with nilpotent matrices in the presence of large unknown delays*
- **Author(s)**: Kang-Kang Zhang, Emilia Fridman, Pengfei Wang
- **Copyright**: Copyright © 2026 Kang-Kang Zhang, Emilia Fridman, Pengfei Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.24595 (`arXiv:2607.24595v3`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
