# Formalization of arXiv:2609.02363v2 — *On the Invariance of Risk-Sensitive LQR Gain Under Input Randomization*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All six main results in `mainExtended.tex` (`arXiv:2609.02363v2`) are formalized faithfully under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Where the paper leaves positive input dimension ($m \ge 1$) and positive horizon ($N \in \mathbb{N}$, with $\mathbb{N}$ denoting positive integers in the paper's notation) implicit, the corresponding strict-inequality and spectral-bound theorems in `CostIncrement.lean` and `Feasibility.lean` make `[Nonempty m]` and `0 < N` explicit.

## Source & Attribution

- **Title**: *On the invariance of risk-sensitive LQR gain under input randomization*
- **Author(s)**: Yeongjun Jang
- **Copyright**: Copyright © 2026 Yeongjun Jang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.02363v2 (`arXiv:2609.02363v2`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

- **Source file**: `mainExtended.tex` (`arXiv:2609.02363v2`)
- **Top-level Lean module**: `Papers/arxiv_2609_02363.lean` (`Papers.arxiv_2609_02363`)
- **Reused library modules**:
  - `PaperLib.Optimization.Control.Riccati.Basic`
  - `PaperLib.Analysis.Matrix.SchurLoewner`
  - `PaperLib.Probability.Distributions.GaussianQuadratic`
- **Scope & Axioms**: Complete, `sorry`-free formalization under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`, zero custom axioms). All compiled definitions, equations, lemmas, propositions, and theorems in `mainExtended.tex` are formalized across both the risk-averse ($\theta > 0$) and risk-seeking ($\theta < 0$) regimes.

## Mathematical Summary

1. **Shifted Gaussian Exponential Quadratic Integrals & Riccati Recursions (`Defs.lean`)**:
   - Formalizes the precision pencil $S(W, P, \theta) = W^{-1} - 2\theta P$, risk-tilted quadratic matrix $\widetilde{P}(W, P, \theta) = P + 2\theta P S^{-1} P$, resolvent identity $(2\theta)\widetilde{P} = -W^{-1} + W^{-1} S^{-1} W^{-1}$, adversarial completion of squares, and Appendix A Lemma 3 (`gaussInt_integral`, `gaussInt_lintegral`, `gaussInt_hasLaw`) on top of `PaperLib.Probability.Distributions.GaussianQuadratic`.
   - Defines discrete-time plant dynamics (`leqrStep`, `leqrStateTraj`), quadratic trajectory cost (`leqrQuadCost`), backward risk-sensitive Riccati recursions (`leqrRiccatiP`, `leqrRiccatiS`, `leqrRiccatiPtilde`, `leqrRiccatiHtilde`, `leqrGain`, `leqrRiccatiEta`), input-randomization pencils and offsets (`leqrRandXi`, `leqrRandGtilde`, `leqrRandEta`), and joint feasibility sets (`IsLEQRWellDefined`, `IsLEQRFeasible`, `IsRandLEQRFeasible`, `leqrJointFeasibleSet`), including unconditional feasibility in the risk-seeking regime $\theta < 0$ (`isLEQRFeasible_of_neg`, `isRandLEQRFeasible_of_neg`).
2. **Product Gaussian Spaces & Causal Feedback Policies (`Policies.lean`)**:
   - Constructs finite-horizon product Gaussian probability measures (`leqrNoiseMeasure`, `leqrRandNoiseMeasure`) with single-step Tonelli disintegration (`lintegral_leqrNoiseMeasure_update`, `lintegral_leqrRandNoiseMeasure_update`), causal feedback policy classes (`IsCausalLEQRPolicy`, `IsCausalRandLEQRPolicy`), admissibility predicates, and risk-sensitive cost-to-go functionals (`leqrCostToGo`, `leqrRandCostToGo`) in both real and extended-real (`EReal`) formulations.
3. **Standard Risk-Sensitive LQR Optimality (`StandardLEQR.lean`)**:
   - Formalizes Lemma 1 and Appendix B: positive semidefiniteness of the Riccati block matrix $\Gamma_t$ (Eq. (20)) and its Schur complement $P_t$ (`posSemidef_leqrGammaBlock`, `posSemidef_leqrRiccatiP_of_lt`), global optimality of the linear state-feedback law $u_t^* = \widetilde{K}_t x_t$ (Eq. (5)) across all causal policies for $\theta \ne 0$, closed-form quadratic cost-to-go $V_t(x) = \langle x, P_t x\rangle + \eta_t$ (`leqrCostToGo_eq`, `leqrOptimalCost_eq`), almost-everywhere uniqueness of optimal policies (`leqrPolicyCost_eq_leqrCostToGo_iff_ae_optimal`), and unconditional $\theta < 0$ corollaries.
4. **Input-Randomized LEQR Optimality & Gain Invariance (`RandomizedLEQR.lean`)**:
   - Formalizes Theorem 1: under joint feasibility $S_t \succ 0$ (Eq. (4)) and $\Xi_t = \Sigma_t^{-1} - 2\theta \widetilde{H}_t \succ 0$ (Eq. (10)) for both $\theta > 0$ and $\theta < 0$, a two-layer Tonelli and Gaussian-quadratic hybrid-cost telescoping argument (`lintegral_exp_leqrRandHybridCost_succ`, Eqs. (11)–(13)) proves that the optimal nominal control law $\bar{u}_t^* = \widetilde{K}_t x_t$ is identical to the standard LEQR gain (`leqrRandOptimalFeedbackPolicy_eq_gain`, `leqrRandPolicyCost_leqrRandOptimalFeedbackPolicy_eq`), almost-everywhere unique (`leqrRandPolicyCost_eq_leqrRandCostToGo_iff_ae`), and attains $\bar{V}_t(x) = \langle x, P_t x\rangle + \bar{\eta}_t$ (`leqrRandCostToGo_eq`, `leqrRandOptimalCost_eq`).
5. **Monotonicity & Interval Structure of Joint Feasibility (`Feasibility.lean`)**:
   - Formalizes Lemma 2: proves upward Loewner monotonicity of $\theta P_t(\theta)$ and $(2\theta)\widetilde{P}_{t+1}(\theta)$ for $0 < \theta_1 < \theta_2$ via Anderson–Trapp Schur-complement Loewner monotonicity (`Matrix.PosDef.schurComplement_real_le_of_fromBlocks_le`), continuity and openness of the feasibility set around $\theta = 0$, the spectral upper bound $\theta < \lambda_{\min}(\Sigma_t^{-1}) / (2\lambda_{\min}(R_t))$, and the exact interval identity $\Theta = (-\infty, \bar{\theta}) \setminus \{0\}$ with $\bar{\theta} \in (0, \infty)$ (`leqrJointFeasibleSet_eq_Iio_sSup_diff`, `leqrJointFeasibleSet_eq_Iio_diff`).
6. **Closed-Form Cost Increment & Strict Increase (`CostIncrement.lean`)**:
   - Formalizes Proposition 1 (Eqs. (14)–(15)): proves the closed-form cost increment $\bar{J}^* - J^* = -\frac{1}{2\theta}\sum_{t=0}^{N-1} \log \det(\Xi_t \Sigma_t)$ (Eq. (14), `leqrRandOptimalCost_sub_leqrOptimalCost`), spectral factorization $\det(\Xi_t \Sigma_t) = \prod_{i=1}^m (1 - 2\theta \lambda_i(M_t))$ (Eq. (15)) via $M_t = \Sigma_t^{1/2} \widetilde{H}_t \Sigma_t^{1/2}$, and strict cost increase $\bar{J}^* - J^* > 0$ for both $\theta > 0$ and $\theta < 0$ (`leqrRandOptimalCost_sub_leqrOptimalCost_pos`, `leqrOptimalCost_lt_leqrRandOptimalCost`).
7. **Equivalent Zero-Sum Dynamic Game Formulation (`DynamicGame.lean`)**:
   - Formalizes Theorem 2 (Eqs. (17)–(18)): for $\theta > 0$ under joint feasibility, constructs the causal feedback saddle-point strategy $\hat{u}_t^* = \widetilde{K}_t x_t$ (Eq. (18a)) and coupled adversary best responses $d_t^* = 2\theta \Xi_t^{-1}\widetilde{H}_t(\hat{u}_t - \widetilde{K}_t x_t)$ (Eq. (18c)) and $v_t^* = 2\theta S_t^{-1} P_{t+1}(A_t x_t + B_t(\hat{u}_t + d_t^*))$ (Eq. (18b)), proving minimax value equivalence $\hat{V}_t(x) = \langle x, P_t x\rangle$ (`leqrGameValue_eq`, `leqrGameValueEReal_eq`, `leqrGameOptimalCost_eq`), open-loop and closed-loop saddle inequalities, vanishing deviation characterization $d_t^* = 0 \iff \hat{u}_t = \widetilde{K}_t x_t$ (`leqrGameAdversaryInputResp_eq_zero_iff`), and stagewise Bellman optimality (`leqrGameValue_bellman_step`).

## Source-to-Lean Correspondence

| Paper Item (`mainExtended.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. II, System & cost (Eqs. (1)–(2)) | `Defs.lean`, `Policies.lean` | `leqrStep`, `leqrStateTraj`, `leqrQuadCost`, `leqrNoiseMeasure`, `IsCausalLEQRPolicy`, `leqrCostToGo`, `leqrOptimalCost` |
| Sec. II, Lemma 1 (Eqs. (3)–(5)) | `Defs.lean`, `StandardLEQR.lean` | `leqrRiccatiP`, `leqrRiccatiS`, `leqrRiccatiPtilde`, `leqrRiccatiHtilde`, `leqrGain`, `leqrRiccatiEta`, `leqrCostToGo_eq`, `leqrOptimalCost_eq`, `leqrPolicyCost_eq_leqrCostToGo_iff_ae_optimal` |
| Sec. II, Risk-seeking remark ($\theta < 0$) | `Defs.lean`, `StandardLEQR.lean` | `isLEQRFeasible_of_neg`, `leqrCostToGo_eq_of_neg`, `leqrOptimalCost_eq_of_neg` |
| Sec. III.A, Input-randomized problem (Eqs. (6)–(8)) | `Defs.lean`, `Policies.lean` | `leqrStep_add_control`, `leqrRandNoiseMeasure`, `IsCausalRandLEQRPolicy`, `leqrRandCostToGo`, `leqrRandOptimalCost` |
| Sec. III.C, Theorem 1 (Eqs. (10)–(13)) | `Defs.lean`, `RandomizedLEQR.lean` | `leqrRandXi`, `leqrRandGtilde`, `leqrRandEta`, `lintegral_exp_leqrRandHybridCost_succ`, `leqrRandOptimalFeedbackPolicy_eq_gain`, `leqrRandPolicyCost_leqrRandOptimalFeedbackPolicy_eq`, `leqrRandCostToGo_eq`, `leqrRandOptimalCost_eq`, `leqrRandPolicyCost_eq_leqrRandCostToGo_iff_ae` |
| Sec. III.D, Proposition 1 (Eqs. (14)–(15)) | `CostIncrement.lean` | `leqrRandCostMatrix`, `det_leqrRandXi_mul_sigma_eq_prod_eigenvalues`, `leqrRandCostToGo_sub_leqrCostToGo`, `leqrRandOptimalCost_sub_leqrOptimalCost`, `leqrRandOptimalCost_sub_leqrOptimalCost_pos`, `leqrOptimalCost_lt_leqrRandOptimalCost` |
| Sec. III.D, Lemma 2 | `Feasibility.lean` | `isLEQRFeasible_and_smul_leqrRiccatiP_le_of_pos_lt`, `isRandLEQRFeasible_of_pos_lt`, `mem_leqrJointFeasibleSet_of_lt`, `isOpen_leqrJointFeasibleSet`, `bddAbove_leqrJointFeasibleSet`, `leqrJointFeasibleSet_eq_Iio_sSup_diff`, `leqrJointFeasibleSet_eq_Iio_diff` |
| Sec. III.F, Theorem 2 (Eqs. (17)–(18)) | `DynamicGame.lean` | `leqrGameCost`, `leqrGameValue`, `leqrGameValueEReal`, `leqrGameOptimalCost`, `leqrGameOptFeedbackCtrl`, `leqrGameAdversaryInputResp`, `leqrGameAdversaryProcessResp`, `leqrGameAdversaryInputResp_eq_zero_iff`, `leqrGameValue_eq`, `leqrGameOptimalCost_eq`, `leqrGameValue_bellman_step` |
| Appendix A, Lemma 3 | `Defs.lean` | `gaussInt_integral`, `gaussInt_lintegral`, `gaussInt_hasLaw` |
| Appendix B, Proof of Lemma 1 (Eqs. (19)–(20)) | `Defs.lean`, `StandardLEQR.lean` | `leqrGammaBlock`, `schurComplement_leqrGammaBlock`, `posSemidef_leqrGammaBlock`, `posSemidef_leqrRiccatiP_of_lt`, `le_leqrPolicyCost_of_isAdmissible` |

## Module Breakdown

| Module | Lines |
|:--- | ---: |
| `Papers/arxiv_2609_02363/Defs.lean` | 756 |
| `Papers/arxiv_2609_02363/Policies.lean` | 791 |
| `Papers/arxiv_2609_02363/StandardLEQR.lean` | 883 |
| `Papers/arxiv_2609_02363/RandomizedLEQR.lean` | 843 |
| `Papers/arxiv_2609_02363/Feasibility.lean` | 871 |
| `Papers/arxiv_2609_02363/CostIncrement.lean` | 433 |
| `Papers/arxiv_2609_02363/DynamicGame.lean` | 1,447 |
| `Papers/arxiv_2609_02363.lean` | 145 |
| **Total (`Papers/arxiv_2609_02363*`)** | **6,169** |
