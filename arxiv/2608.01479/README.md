# Formalization of *The VIX-Derived Volatility Model* (`arXiv:2608.01479v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *The VIX-Derived Volatility Model: A VIX-first Joint SPX-VIX Framework*
- **Author(s)**: Nicola F. Zaugg, Lech A. Grzelak
- **Copyright**: Copyright © 2026 Nicola F. Zaugg, Lech A. Grzelak (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.01479 (`arXiv:2608.01479v1`); arXiv q-fin.MF (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes the mathematical definitions, propositions, lemmas, theorems, corollaries, examples, and algorithm invariants of Nicola F. Zaugg and Lech A. Grzelak, *The VIX-Derived Volatility Model: A VIX-first Joint SPX-VIX Framework* (`arXiv:2608.01479v1`, compiled from `main_after_refactor.tex`).

All declarations live strictly inside `namespace Papers.arxiv_2608_01479`, use canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (Itô processes, Cholesky correlated Brownian drivers, two-parameter Markov semigroups, classical BSDE/Feynman–Kac solutions, whole-line parabolic maximum principles, Dupire call-density pricing, and Black–Scholes Greeks), and depend solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Where the compiled preprint contains mathematical statement discrepancies (exact polynomial degree `m`, forward-in-`τ` moment PDE sign/boundary, `GetTerminalCurve` loop upper bound, Heston VDV scalar coefficients, and Appendix A.2 mean-reverting Dupire / Drimus–Farkas interpolation formulas), each printed discrepancy is documented with a compiling counterexample and a proved sharp repair; see [Formalization Notes](#formalization-notes). Empirical market experiments, bid-ask quote tables (April 27, 2026 ThetaData/CBOE snapshots), and Monte Carlo / numerical PDE solver plots in Sections 2.3, 2.7, 3.1, and 4 are non-mathematical numerical illustrations outside formal theorem statements.

## Module Structure

| Module | Source Coverage (`arXiv:2608.01479v1`) | Principal Formalized Declarations |
| :--- | :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2608_01479/Defs.lean) | Sec. 1.1, 2.1–2.2, 2.4 (`def:VIX`, `def:consistent`, `def:consistency`) | `vixHorizon`, `forwardAvgVariance`, `vixFromVariance`, `vixFromLogSPX`, `IsJointSPXVIXFramework`, `IsVDVDynamics`, `IsConsistentVDV`, `rollingVarianceIntegral`, `HasVDVBackwardRelation`, `IsConsistentTerminalCurve`, `IsPolynomialSemigroup`, `IsPolynomialDiffusionCoeffs` |
| [`VIXLogContract.lean`](Papers/arxiv_2608_01479/VIXLogContract.lean) | Sec. 1.1 (`eq:log_contract`, `(Z_T, Y_T)`), Sec. 2.1–2.2 | `ito_log_SPX`, `log_SPX_div_eq_ae`, `log_contract_identity`, `vixFromVariance_eq_vixFromLogSPX_ae`, `vix_sq_settlement_joint_var`, `condExp_coupledVariance_eq`, `ex_isJointSPXVIXFramework_constVol` |
| [`BackwardConsistency.lean`](Papers/arxiv_2608_01479/BackwardConsistency.lean) | Sec. 2.2 (`lem:rolling`, `eq:diff_1`, `eq:backwards_main`, `lem:consistent`) | `rollingVarianceIntegral_ae_eq_of_isConsistentVDV`, `fixedHorizonVarianceIntegral_pde`, `rollingVarianceIntegral_pde`, `hasVDVBackwardRelation_of_rollingVarianceIntegral_eq`, `eq_of_backward_parabolic_polyGrowth`, `consistentTerminalCurve_backward_consistency`, `consistentTerminalCurve_backward_consistency_ae`, `exists_backwardConsistency_joint_witness` |
| [`GBMAndHeston.lean`](Papers/arxiv_2608_01479/GBMAndHeston.lean) | Sec. 2.3 (`ex:gbm`), Sec. 2.7 (`sec:heston`) | `gbmCouplingConst`, `gbm_unitAnsatz_inconsistency`, `gbm_consistent_coupling`, `hestonB`, `hestonCoupling`, `heston_vix_sq_repaired`, `heston_coupling_repaired`, `heston_vix_ito_sde_repaired`, `erratum_heston_{L612_Theta_sq,L614_coupling,L621_drift,L622_diffusion}` |
| [`PolynomialMoments.lean`](Papers/arxiv_2608_01479/PolynomialMoments.lean) | Sec. 2.4 (`lem:tech`), App. B.2 (`app:proof_lem`) | `polyGeneratorMatrix`, `polyTransitionMatrix`, `itoGenerator_monomial_le_two`, `isItoProcess_moment_setIntegral_hasDerivAt`, `polyTransitionMatrix_sol`, `polyMomentMatrixODE_eq_polyTransitionMatrix`, `isItoProcess_condExp_moment`, `lem_tech`, `polyDiffusionMomentCoeff`, `isPolynomialSemigroup_two_of_polyMoments`, `condExp_intervalIntegral_poly` |
| [`PolynomialConsistency.lean`](Papers/arxiv_2608_01479/PolynomialConsistency.lean) | Sec. 2.4 (`thm:polynomial` & remark) | `momentMatrix`, `polyRhsVec`, `polyCoeffVec`, `polyLinearSystem_exists`, `polyLinearSystem_condExp`, `thm_polynomial`, `thm_polynomial_semigroup`, `exists_thm_polynomial_ito_witness`, `exists_polynomialSemigroup_consistency_witness`, `thm_polynomial_remark_rank_iff`, `erratum_thm_polynomial_exact_deg_three` |
| [`EpsilonAndBrennanSchwartz.lean`](Papers/arxiv_2608_01479/EpsilonAndBrennanSchwartz.lean) | Sec. 2.4 (`lem:epsilon`, `ex:brennan-schwartz`), App. B.1 | `piecewiseTerminalCurve`, `piecewiseTerminalCurve_conds_i_ii`, `exists_backward_poly_of_isPolynomialSemigroup`, `lem_epsilon`, `brennanSchwartzB01..B02`, `brennanSchwartz_condExp_moments`, `brennanSchwartz_consistent` |
| [`BackwardApproxAndNPCA.lean`](Papers/arxiv_2608_01479/BackwardApproxAndNPCA.lean) | Sec. 2.5–2.6 (`eq:fc`, `eq:min`, `eq:fc_for_psi`, `prcd:npca`), App. C | `gridLinearInterp`, `weightedPolyMap`, `exists_weighted_l2_poly_projection`, `npcaBinMean`, `npcaBinMean_condExp_eq`, `npca_singlePath_bin_bias_bound`, `horizonMomentIntegral`, `feynmanKac_repaired_moment_eq`, `horizonMomentIntegral_condExp_eq`, `feynmanKac_backward_psi_eq`, `gbm_moment_repaired_pde`, `erratum_eq_fc_gbm_counterexample`, `alg_coupling_backward_invariant`, `alg_getTerminalCurve_repaired`, `erratum_alg_getTerminalCurve_loop_bound` |
| [`LocalVolVIX.lean`](Papers/arxiv_2608_01479/LocalVolVIX.lean) | Sec. 3 (`sec:lv-vix`, `eq:backwards_vix`), App. A.1 (`app:lvol`) | `IsLVVIXDynamics`, `IsLVVIXDynamics.isVDVDynamics`, `exists_isLVVIXDynamics_witness`, `lvVIX_hasVDVBackwardRelation`, `lvVIX_backward_condExp_ae`, `lvVIX_integratingFactor_ito`, `lvVIX_future_curve_condExp`, `lvVIXFutureFormula`, `calibratedThetaStep`, `calibratedThetaCurve`, `lvVIXFutureFormula_calibratedThetaCurve`, `eq_calibratedThetaStep_of_calibrated`, `eq_european_prices_of_same_marginals`, `exists_same_marginal_diff_covariance_of_ne` |
| [`LocalVolDupire.lean`](Papers/arxiv_2608_01479/LocalVolDupire.lean) | Sec. 3 (`eq:Dupire-VIX`), App. A.2 (`eq:app_lv`, `eq:app_lv-vol`, `eq:diff_prices`, `eq:linearsystem`) | `meanRevDupireLocalVolSq`, `SatisfiesMeanRevDupirePDE`, `meanRevDupire_of_density_fokkerPlanck`, `exists_meanRevDupire_witness`, `characteristicStrike`, `characteristic_transport_hasDerivAt`, `drimusFarkas_transport_integral_eq`, `drimusFarkas_rightEndpoint_residual`, `drimusFarkasEq_repaired_at_left`, `drimusFarkasLinearSystem_repaired_iff`, `drimusFarkasLinearSystem_residual_of_transport`, `drimusFarkasNuCurve`, `blackForwardCallPrice`, `blackImpliedVol_meanRevDupire_repaired`, `erratum_drimusFarkas_*`, `erratum_app_lv_vol_*` |

## Formalization Notes

The following discrepancies were identified when formalizing the compiled source `main_after_refactor.tex` (`arXiv:2608.01479v1`). Each entry cites the exact compiled location, supplies a compiling counterexample under all standing paper assumptions, and records the repaired formalization.

1. **Exact polynomial degree in terminal curve existence (`thm:polynomial`, `main_after_refactor.tex:459`)**
   - **Printed statement**: Asserts that for any polynomial VIX process of degree `m ≥ 2`, there exists `p ∈ 𝒫_m` of *exact* degree `m` satisfying `\mathbb{E}[\int_{T_F}^{T_F + \Theta} p(X_u)\,du \mid \mathcal{F}_{T_F}] = \Theta X_{T_F}^2`.
   - **Counterexample**: [`erratum_thm_polynomial_exact_deg_three`](Papers/arxiv_2608_01479/PolynomialConsistency.lean) proves that for driftless geometric Brownian motion `X_t = \exp(W_t - t / 2)` (`m = 3`), every `p ∈ 𝒫_3` solving the terminal consistency equation must satisfy `p.coeff 3 = 0`, contradicting `p.natDegree = 3`.
   - **Repaired statement**: Existence holds for `p ∈ 𝒫_m` of exact degree `2` (`p.natDegree = 2`), while higher-degree coefficients `k > 2` can be nonzero if and only if the upper-triangular moment matrix is rank-deficient (`polyLinearSystem_exists`, `thm_polynomial`, `thm_polynomial_semigroup`, `thm_polynomial_remark_rank_iff` in [`PolynomialConsistency.lean`](Papers/arxiv_2608_01479/PolynomialConsistency.lean)).

2. **Forward-in-`τ` moment PDE sign and boundary condition (`eq:fc`, `main_after_refactor.tex:548`)**
   - **Printed statement**: Writes `(\partial_\tau + \mathcal{L}_X) M_t^k(t + \tau; x) = 0` with `M_t^k(t + \Theta; x) = x^k` for `\tau \in [0, \Theta]` and `M_t^k(s; x) = \mathbb{E}[X_s^k \mid X_t = x]`.
   - **Counterexample**: [`erratum_eq_fc_gbm_counterexample`](Papers/arxiv_2608_01479/BackwardApproxAndNPCA.lean) verifies on driftless GBM `dX_t = \sigma_0 X_t\,dW_t` (`X_0 > 0`, `\sigma_0 \ne 0`, `\Theta > 0`) that the exact conditional second moment `M(\tau, x) = x^2 \exp(\sigma_0^2 \tau)` violates both `M(\Theta, x) = x^2` and `(\partial_\tau + \mathcal{L}_X) M(\tau, x) = 0` for every `x \ne 0`.
   - **Repaired statement**: In calendar time `s \in [t_0, t_0 + \tau]`, `u(s, x) = \mathbb{E}[X_{t_0 + \tau}^k \mid X_s = x]` solves the backward PDE `(\partial_s + \mathcal{L}_X) u(s, x) = 0` with terminal condition `u(t_0 + \tau, x) = x^k` (`feynmanKac_repaired_moment_eq` and `gbm_moment_repaired_pde` in [`BackwardApproxAndNPCA.lean`](Papers/arxiv_2608_01479/BackwardApproxAndNPCA.lean)).

3. **Loop upper bound in `GetTerminalCurve` (`alg:coupling-function`, `main_after_refactor.tex:936`)**
   - **Printed statement**: Loops `k ← 0` to `m - 1`, omitting `k = m`.
   - **Counterexample**: [`erratum_alg_getTerminalCurve_loop_bound`](Papers/arxiv_2608_01479/BackwardApproxAndNPCA.lean) proves for `m = 2` on driftless GBM (`\bar{M}^0(x) = \Theta`, `\bar{M}^1(x) = \Theta x`) that no `(a_0, a_1)` satisfies `a_0 \bar{M}^0(x) + a_1 \bar{M}^1(x) = \Theta x^2` for all `x \in \mathbb{R}`.
   - **Repaired statement**: Iterating `k = 0 \dots m` yields the full `(m + 1)`-column linear system of `polyLinearSystem_exists` (`alg_getTerminalCurve_repaired` in [`BackwardApproxAndNPCA.lean`](Papers/arxiv_2608_01479/BackwardApproxAndNPCA.lean)).

4. **Scalar and `\sqrt{B}` factors in the Heston VDV specialization (`sec:heston`, `main_after_refactor.tex:612, 614, 621–622`)**
   - **Printed expressions**:
     - Line 612 writes `\Theta X_t^2 = \Theta^2 (1 - B) + \Theta B v_t` (using `\Theta^2` instead of `\Theta \theta`).
     - Line 614 writes `\psi_t(x) = x^2 / B + \Theta (1 - 1 / B)` (using `\Theta` instead of `\theta`).
     - Line 621 writes `\mu(x) = (B \kappa \theta - \kappa (x^2 + \theta (1 - B))) / (2 x) - \xi^2 (x^2 - \theta (1 - B)) / (8 x^3)` (instead of `\kappa (\theta - x^2) / (2 x) - B \xi^2 (x^2 - \theta (1 - B)) / (8 x^3)`).
     - Line 622 writes `\sigma(x) = (\xi / (2 x)) \sqrt{x^2 - \theta (1 - B)}` (omitting `\sqrt{B}`).
   - **Counterexamples**: [`erratum_heston_L612_Theta_sq`](Papers/arxiv_2608_01479/GBMAndHeston.lean), [`erratum_heston_L614_coupling`](Papers/arxiv_2608_01479/GBMAndHeston.lean), [`erratum_heston_L621_drift`](Papers/arxiv_2608_01479/GBMAndHeston.lean), and [`erratum_heston_L622_diffusion`](Papers/arxiv_2608_01479/GBMAndHeston.lean) establish strict inequalities at concrete Heston parameters (`\kappa = 2`, `\theta = 0.04`, `\xi = 0.5`, `\Theta = 30 / 365`, `v = 0.04`, `x = 0.25`).
   - **Repaired statements**: `heston_vix_sq_repaired`, `heston_coupling_repaired`, and `heston_vix_ito_sde_repaired` in [`GBMAndHeston.lean`](Papers/arxiv_2608_01479/GBMAndHeston.lean).

5. **Mean-reverting Dupire implied-volatility formula and Drimus–Farkas interpolation (`eq:app_lv-vol`, `main_after_refactor.tex:845–846`; `eq:diff_prices`, `main_after_refactor.tex:857`; `eq:linearsystem`, `main_after_refactor.tex:870–876`)**
   - **Printed expressions**:
     - Lines 845–846 place the vega drift term `k(\theta_i - K)\sqrt{T} / K \cdot \partial_x \sigma` inside `D_1` instead of `N_2` and omit the `(F(T)/2) n(d_1)` prefactor on `D_2 + D_3`.
     - Line 857 defines `\tilde{K} = \theta_i + (K - \theta_i) e^{k(T - T_i)}` instead of `\theta_i + (K - \theta_i) e^{k(T - T_{i-1})}` (missing the left-endpoint identity `\tilde{K} = K` at `T = T_{i-1}`).
     - Lines 870–876 place `e^{-(r+k)\tau}` on the left-hand matrix `A` instead of `e^{(r+k)\tau}` and write `\mathrm{diag}(1 - (\tau / 2) \tilde{K}_l^2 \nu_{i,l}^2) D_2` instead of `(I - \Lambda D_2)`.
   - **Counterexamples**: [`erratum_app_lv_vol_L845_vega`](Papers/arxiv_2608_01479/LocalVolDupire.lean), [`erratum_app_lv_vol_L846_prefactor`](Papers/arxiv_2608_01479/LocalVolDupire.lean), [`erratum_drimusFarkas_L857_KTilde`](Papers/arxiv_2608_01479/LocalVolDupire.lean), and [`erratum_drimusFarkas_L870_matrix`](Papers/arxiv_2608_01479/LocalVolDupire.lean) establish strict inequalities against `meanRevDupireLocalVolSq` and the characteristic-transport boundary/matrix identities.
   - **Repaired statements**: `blackImpliedVol_meanRevDupire_repaired`, `drimusFarkasEq_repaired_at_left`, `drimusFarkasLinearSystem_repaired_iff`, and `drimusFarkasLinearSystem_residual_of_transport` in [`LocalVolDupire.lean`](Papers/arxiv_2608_01479/LocalVolDupire.lean).
