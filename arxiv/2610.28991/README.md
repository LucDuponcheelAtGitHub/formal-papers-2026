# Diffusion Sensitivity Geometry and Strong Duality for Optimal Privacy-Utility Tradeoffs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

No mathematical formalization notes were found in the compiled source of Tue Do and Daniel Alabi,
*Diffusion Sensitivity Geometry and Strong Duality for Optimal Privacy-Utility Tradeoffs*
(`arXiv:2610.28991v1`). Every formalizable definition, lemma, proposition, theorem, and corollary in
`main.tex` and `contents/primaldual.tex`
is formalized faithfully in `Papers/arxiv-2610.28991/` under standard Lean axioms.

### Formalization Notes

1. **Nonnegativity convention on privacy budgets (Section 4, Theorem 2)**:
   In `arXiv:2610.28991v1` (lines 199–203), the minimal RDP parameter $\varepsilon_\alpha^*(\Sigma) = \frac{\alpha}{2}\rho_*(\Sigma)$ and minimal zCDP parameter $\rho_*/2$ are stated under the standard differential privacy convention that privacy parameters satisfy $\varepsilon_\alpha \ge 0$ and $\rho \ge 0$. In `RenyiAndGDP.lean`, `IsRenyiDP` and `IsZCDP` use `ENNReal.ofReal`, so both characterizations are formalized explicitly with nonnegativity (`0 ≤ ε`, `0 ≤ ρ`) and as `IsLeast` over `{ε : ℝ | 0 ≤ ε ∧ ...}` and `{ρ : ℝ | 0 ≤ ρ ∧ ...}` (`isRenyiDP_gaussianMechanism_iff`, `isLeast_isRenyiDP_gaussianMechanism`, `isZCDP_gaussianMechanism_iff`, `isLeast_isZCDP_gaussianMechanism`).

2. **Fixed dataset size $N \ge 2$ vs. universal binary-record calibration (Section 6, Eq. (24))**:
   In `arXiv:2610.28991v1` (lines 301 and 334–338), $\kappa$-MI-DP is defined at a fixed dataset size $N$, and Eq. (24) equates $\kappa$-MI-DP for binary records to $\sup_{s \in \mathcal{S}^{\mathrm{rep}}} s^{\mathsf{T}}\Sigma^{-1}s \le \psi^{-1}(\kappa)$, where $\mathcal{S}^{\mathrm{rep}}$ (Eq. (10)) ranges over all base multisets $D_0$ with $|D_0| \ge 1$ (corresponding to dataset sizes $N = |D_0| + 1 \ge 2$). `MutualInfoDP.lean` formalizes both the exact fixed-$N$ characterization (`isMIDP_binaryTupleDenoiserKernel_iff`) and the exact universal characterization across all $N \ge 2$ (`forall_isMIDP_binaryTupleDenoiserKernel_posDef_iff`), as well as the add/remove sufficiency $4\rho_{\mathrm{ar}} \le \psi^{-1}(\kappa)$ for all $N \ge 1$ (`isMIDP_binaryTupleDenoiserKernel_of_addRemove_le`).

## Source & Attribution

- **Title**: *Diffusion Sensitivity Geometry and Strong Duality for Optimal Privacy-Utility Tradeoffs*
- **Author(s)**: Tue Do, Daniel Alabi
- **Copyright**: Copyright © 2026 Tue Do, Daniel Alabi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.28991 (`arXiv:2610.28991v1`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Verification Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of the compiled mathematical definitions, lemmas, propositions, theorems, and corollaries in `arXiv:2610.28991v1` (`main.tex` and `contents/primaldual.tex`). All declarations live inside `namespace Papers.arxiv_2610_28991` and are verified strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero external megatheorem axioms.

Figure 1 (`assets/simd10.png`) in Section 1 is an empirical simulation histogram illustrating the ratio between naive diameter bounds and the theoretical Mahalanobis sensitivity bound on $[0, 1]^d$, and is excluded from formalization as empirical evaluation.

## Module Map

| Module | Source Section | Main Formalized Results |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2610_28991/Defs.lean) | Section 2 | Gaussian kernel weights `gaussianWeight`, responsibilities `responsibility`, empirical posterior mean `posteriorMean` / `posteriorMeanVec` (Eqs. (1)–(2)), Bayes posterior characterization `condExp_posteriorMeanVec`, diffusion noise predictor reconstruction `diffusionPosteriorMean_eq_posteriorMean` (Eq. (3)), Gaussian release mechanism `idealDenoiserMechanism` (Eq. (4)), quadratic utility identities `integral_quadLoss_multivariateGaussian` & `integral_quadLoss_noisePredictor` (Eq. (5)), deletion shifts, sensitivity sets (Eqs. (9)–(10)), and privacy definitions (Eqs. (15), (20)). |
| [`Sensitivity.lean`](Papers/arxiv_2610_28991/Sensitivity.lean) | Section 3 | Exact record deletion formulas `deletionShift_eq_responsibility_smul_sub_erase` & `deletionShift_eq_div_one_sub_smul_sub` (Eq. (6)), diameter bound `norm_deletionShift_le` (Eq. (7)), query Jacobian `hasFDerivAt_posteriorMeanVec` (Eq. (8)), replacement-to-add/remove Mahalanobis bound `replacementSensitivitySet_mahalanobis_le` (Eq. (11)), convex-hull supremum lemma `sSup_image_convexHull` (Lemma 1), Two-Record Reduction `convexHull_addRemoveSensitivitySet_eq` & `sSup_mahalanobis_addRemoveSensitivitySet_eq` (Theorem 1, Eqs. (12)–(13)), finite $m(m-1)$ reduction `card_offDiagPairs` & `sSup_mahalanobis_finset_eq_offDiag`, and uniform-query Corollary 1 `iSup_sSup_mahalanobis_addRemoveSensitivitySet_eq` (Corollary 1, Eq. (14)). |
| [`RenyiAndGDP.lean`](Papers/arxiv_2610_28991/RenyiAndGDP.lean) | Section 4 (first half) | Exact Gaussian Rényi divergence curve `isRenyiDP_gaussianMechanism_iff` & `isLeast_isRenyiDP_gaussianMechanism` (Theorem 2, Eq. (16)), multi-order Rényi constraint aggregation `forall_isRenyiDP_gaussianMechanism_iff`, exact zCDP calibration `isZCDP_gaussianMechanism_iff` & `isLeast_isZCDP_gaussianMechanism`, closed-form Gaussian hypothesis-testing trade-off `tradeOff_multivariateGaussian_same_cov`, exact GDP calibration `isGDP_gaussianMechanism_iff` & `isLeast_isGDP_gaussianMechanism`, and specializations to `idealDenoiserMechanism`. |
| [`GaussianCalibration.lean`](Papers/arxiv_2610_28991/GaussianCalibration.lean) | Section 4 (second half) | Mironov RDP-to-DP conversion `isApproxDP_of_isRenyiDP`, optimal zCDP-to-DP conversion `sInf_zcdp_to_dp_conversion` (Eq. (17)), Gaussian log-likelihood ratio laws `map_llr_multivariateGaussian_left`/`right`, Balle–Wang privacy profile `gaussianPrivacyProfile` (Eq. (18)), derivative `hasDerivAt_gaussianPrivacyProfile`, strict monotonicity and inverse `gaussianPrivacyProfileInv`, exact $(\varepsilon, \delta)$-DP calibration `isApproxDP_gaussianMechanism_iff`, and pure-DP ($\delta = 0$) impossibility `not_isApproxIndistinguishable_multivariateGaussian_zero`. |
| [`PrimalDualCone.lean`](Papers/arxiv_2610_28991/PrimalDualCone.lean) | Section 5 (conic duality) | Covariance primal SDP `PrimalFeasible` / `primalObj` (Eq. ($\mathrm{P}_{\rho,\eta}$)), block-matrix conic dual `DualFeasible` / `dualObj` (Eq. ($\mathrm{D}_{\rho,\eta}$)), block-trace identity `trace_dualZ_mul_blockF`, exact duality gap `primalObj_sub_dualObj_eq` (Eq. (19)), weak duality `dualObj_le_primalObj`, and Slater strong duality with primal/dual attainment `strong_duality_and_attainment` (Theorem 3). |
| [`PrimalDual.lean`](Papers/arxiv_2610_28991/PrimalDual.lean) | Section 5 (Schur & instantiations) | Ordinary Schur complement for $\eta > 0$ (`blockF_posSemidef_iff_mahalanobis_le`), Albert generalized Schur complement for $\eta = 0$ (`blockF_posSemidef_iff_mem_range_and_pseudoInverse_le`), rank-one dominance (`blockF_posSemidef_iff_vecMulVec_le`), and finite-domain optimal RDP covariance theorems `exists_optimal_covariance_twoPointShift_rdp` and `exists_optimal_covariance_uniform_rdp`. |
| [`MutualInfoChannel.lean`](Papers/arxiv_2610_28991/MutualInfoChannel.lean) | Section 6 (channel capacity) | Conditional channel capacity `channelCapacity` & `miDPValue_eq_iSup_channelCapacity` (Eq. (21)), channel data-processing inequalities, universal $\log 2$ capacity bound for binary channels `channelCapacity_bool_le_log_two`, and exact binary Gaussian channel capacity `channelCapacity_gaussianBinaryChannel` (Eq. (22)) across both in-range and singular covariances. |
| [`MutualInfoDP.lean`](Papers/arxiv_2610_28991/MutualInfoDP.lean) | Section 6 (I–MMSE & binary MI-DP) | Direct binary Gaussian I–MMSE derivative identity `hasDerivAt_binaryCapacityReal_eq_mmse` (Eq. (23)), strict monotonicity and analytic inversion `binaryCapacityInv` on $(0, \log 2)$, exact binary-record MI-DP calibration `forall_isMIDP_binaryTupleDenoiserKernel_posDef_iff` (Eq. (24)), and add/remove sufficiency $4\rho_{\mathrm{ar}} \le \psi^{-1}(\kappa)$ for all $N \ge 1$ (`isMIDP_binaryTupleDenoiserKernel_of_addRemove_le`). |
| [`../arxiv-2610.28991.lean`](Papers/arxiv_2610_28991/) | Root umbrella | Publicly re-exports all eight modules above. |

## Building

From the repository root:

```bash
lake build
```
