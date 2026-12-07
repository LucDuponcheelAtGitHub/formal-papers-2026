# Regularization Operators for Identifying the Unknown Source in the Time-Fractional Convection-Diffusion-Reaction Equation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2604.03055v1`, verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero additional axioms or conditional hypotheses.

## Formalization Notes

The notes below record three minor statement discrepancies observed in the compiled source `Paper_GU_DR_17DIC2025.tex` (`arXiv:2604.03055v1`), together with their Lean 4 counterexamples and sharp amended formulations in `namespace Papers.arxiv_2604_03055`. None of the four main theorems of the paper (Theorems 1–4) is affected.

### 1. Note 4 (Small-Noise Limit of Eq. (53) for $0 < p \le 2$)

- **Source location**: `Paper_GU_DR_17DIC2025.tex`, Section 3.2.2, Note 4 (first Note after Theorem 4; lines 1075–1085, `arXiv:2604.03055v1`).
- **Source statement**: Referring to Theorem 4 (which assumes $0 < p < \infty$), Note 4 states that the right-hand side of Eq. (53),
  $$K_i \max\!\left\{\left(\frac{\delta}{\delta_M}\right)^{2/(p+2)},\; \left(\frac{\delta}{\delta_M}\right)^{p/(p+2)},\; \left(\frac{\delta}{\delta_M}\right)^{(p-2)/(p+2)}\right\},$$
  tends to $0$ as $\delta \to 0^+$, implying $\|f - f_{\delta,\mu}^i\|_{L^2(\mathbb{R})} \to 0$ as $\delta \to 0^+$.
- **Note**: For $p > 2$, all three exponents are strictly positive and the right-hand side of Eq. (53) indeed converges to $0$ as $\delta \to 0^+$ (`tendsto_cota_final_rhs_zero_of_two_lt`). However, for $0 < p \le 2$, the third exponent $(p - 2)/(p + 2)$ is nonpositive, so $(\delta / \delta_M)^{(p - 2)/(p + 2)} \ge 1$ for every $0 < \delta < \delta_M$; consequently the right-hand side of Eq. (53) is bounded below by $K_i > 0$ (`cota_final_rhs_ge_errConstK_of_le_two`), does not converge to $0$ (`not_tendsto_cota_final_rhs_zero_of_le_two`), and diverges to $+\infty$ when $0 < p < 2$ (`tendsto_cota_final_rhs_atTop_of_lt_two`). This arises from the relaxation to $\mu^{p - 2}$ in Case 3 of Lemma 3 (Eqs. (34) and (44)).
- **Formalization**: Retaining the exact cutoff balance in Lemma 3 (`norm_bias_weight_sharp_le`, `sSup_bias_weight_sharp_le` in `AuxiliaryLemmas.lean`) yields the strictly positive-exponent Hölder bound
  $$\|f - f_{\delta,\mu}^i\|_{L^2(\mathbb{R})} < K_i \max\!\left\{\left(\frac{\delta}{\delta_M}\right)^{2/(p+2)},\; \left(\frac{\delta}{\delta_M}\right)^{p/(2(p+2))}\right\}$$
  for all $0 < p < \infty$ (`estimation_error_sharp_lt`, sharpened further to exponent $p/(p+2)$ for $R_\mu^1$ and $R_\mu^3$ in `estimation_error_sharp_ne_one_lt`), from which $\|f - f_{\delta,\mu}^i\|_{L^2(\mathbb{R})} \to 0$ as $\delta \to 0^+$ follows across the entire range $0 < p < \infty$ (`tendsto_estimation_error_zero` in `ErrorBound.lean`).

### 2. Note 5 (Direction of Inequality Between $K_i$ and $C$ as $p \to \infty$)

- **Source location**: `Paper_GU_DR_17DIC2025.tex`, Section 3.2.2, Note 5 (second Note after Theorem 4; lines 1087–1095, display at line 1092, `arXiv:2604.03055v1`).
- **Source statement**: Explaining why $p = \infty$ is excluded from Theorem 4, Note 5 writes
  $$\|f - f_{\delta,\mu}^i\|_{L^2(\mathbb{R})} = \|\widehat{f} - \widehat{f_{\delta,\mu}^i}\|_{L^2(\mathbb{R})} < K_i < C \nrightarrow 0.$$
- **Note**: Because $K_i = C + \delta_M M_i$ (Eq. (53), line 1071) with $\delta_M > 0$ and $M_i > 0$, one has $C < K_i$ rather than $K_i < C$ for every admissible parameter choice (`lt_errConstK` and counterexample `not_errConstK_lt` in `ErrorBound.lean`).
- **Formalization**: We formalize the qualitative conclusion of Note 5 directly: as $p \to \infty$ for fixed $0 < \delta < \delta_M$, the a priori parameter satisfies $\mu(\delta) = (\delta / \delta_M)^{1/(p+2)} \to 1$ (`tendsto_aprioriMu_atTop_one`), the right-hand side of Eq. (53) converges to $K_i > C \ge 0$ (`tendsto_cota_final_rhs_atTop_p`), and at the limiting parameter $\mu = 1$ even the noiseless regularization error $\|f - f_{\delta,1}^i\|_{L^2(\mathbb{R})}$ is strictly positive for every classical solution with non-zero source $f \in L^2(\mathbb{R})$ (`norm_sub_regularizedSource_mu_one_pos` in `ErrorBound.lean`).

### 3. Section 4.1 (Fractional Sobolev Regularity of the Discontinuous Square-Wave Source in Example 1)

- **Source location**: `Paper_GU_DR_17DIC2025.tex`, Section 4.1, prose preceding Example 1 (line 1161, referring to Example 1 and Eq. (54), `arXiv:2604.03055v1`).
- **Source statement**: Line 1161 remarks that *"the example with the discontinuous source does not belong to $H^p(\mathbb{R})$ for $p > 0$ and therefore the results of Theorem 4 do not apply."*
- **Note**: Because `example1Source` (Example 1, Eq. (54)) is a compactly supported piecewise-constant step function on $[0, 10]$, its Fourier transform decays at rate $O(|\xi|^{-1})$ as $|\xi| \to \infty$ (`fourierIntegral_example1Source`, `norm_fourierIntegral_example1Source` in `Examples.lean`). Hence $|\widehat{f}(\xi)|^2 (1 + \xi^2)^p = O(|\xi|^{2p - 2})$ is integrable on $\mathbb{R}$ whenever $p < 1/2$. In particular, `example1Source` belongs to $H^p(\mathbb{R})$ for every $0 < p < 1/2$ (`memSobolevHp_example1Source_of_lt_half`), disproving non-membership for $0 < p < 1/2$.
- **Formalization**: In `Examples.lean`, we prove the exact equivalence `memSobolevHp_example1Source_iff`:
  $$\mathrm{MemSobolevHp}\; p\; (\mathrm{realToComplexL2}\; \mathrm{example1SourceL2}) \iff p < \frac{1}{2},$$
  confirming both membership for $p < 1/2$ (`memSobolevHp_example1Source_of_lt_half`) and non-membership for all $p \ge 1/2$ (`not_memSobolevHp_example1Source_of_half_le`), including at the value $p = 1$ used in the numerical recovery experiments of Example 1 (Figure 1 and Table 1; `not_memSobolevHp_one_example1Source`).

## Source & Attribution

- **Title**: *Regularization operators for identifying the unknown source in the time-fractional convection-diffusion-reaction equation*
- **Author(s)**: Guillermo Federico Umbricht, Diana Rubio
- **Copyright**: Copyright © 2026 Guillermo Federico Umbricht, Diana Rubio (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.03055 (`arXiv:2604.03055v1` / `arXiv:2604.03055`); DOI: https://doi.org/10.1016/j.jco.2025.102013; *Journal of Complexity* 94 (2026), 102013
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations live in `namespace Papers.arxiv_2604_03055` and are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

Every mathematical definition, remark identity, lemma, proposition, theorem, analytical benchmark source, and proof argument in `Paper_GU_DR_17DIC2025.tex` (`arXiv:2604.03055v1`) is formalized on shared upstream carriers:

- **Function spaces & transforms**: `Lp ℂ 2 (volume : Measure ℝ)` and `Lp ℝ 2 (volume : Measure ℝ)` from Mathlib, angular-frequency unitary Fourier transforms `MeasureTheory.bochnerFourier` and `MeasureTheory.bochnerFourierInv` (`PaperLib.Analysis.Fourier.BochnerPlancherel`), fractional Sobolev spaces `TemperedDistribution.MemSobolev` (`Mathlib.Analysis.Distribution.Sobolev`), and unbounded partial linear inverse operators via `LinearPMap` (`Mathlib.LinearAlgebra.LinearPMap`).
- **Fractional calculus & PDE existence**: Caputo time-fractional derivatives via `MeasureTheory.caputoDeriv` (`PaperLib.Analysis.SpecialFunctions.RiemannLiouville`), left-continuity as $\alpha \to 1^-$ via `MeasureTheory.tendsto_caputoDeriv_nhdsLT_one` (`PaperLib.Analysis.SpecialFunctions.CaputoLimit`), one-sided Laplace multiplier identities (`PaperLib.Analysis.FractionalCalculus.Substantial`), and classical solution existence on $[0, \infty) \times \mathbb{R}$ via right-half-plane Hardy-space Paley–Wiener inversion (`PaperLib.Analysis.Complex.HardySpace.PaleyWiener` and `PaperLib.Analysis.LaplaceTransform.PaleyWiener.Basic`).
- **Numerical section scope**: In Section 4, the practical calibration $\delta_M = 1 + \delta$, the analytical benchmark sources of Examples 1 and 2 (Eqs. (54)–(55)), the exact closed-form Fourier transform of Example 1, and its sharp fractional Sobolev $H^p(\mathbb{R})$ membership threshold are proved analytically; empirical FFT/Monte Carlo simulation plots (Figures 1–2) and floating-point relative error tables (Tables 1–2) are numerical illustrations rather than mathematical theorems.

## Module Map & Source Correspondence

| Module | Contents & Source Correspondence (`arXiv:2604.03055v1`) |
|:--- |:--- |
| `Papers/arxiv_2604_03055/Defs.lean` | Definition 1 and Note 1 (Plancherel/Parseval property); Caputo derivative (Eq. (2)) and Gamma integral (Eq. (3)); symbols `freqZ` (Eq. (11)), `charRootH` (Eq. (13)), `invSourceSymbol` (Eq. (15)), `regFilterDenom`, `regSymbol` (Eq. (21)); constants `auxConstN` (Eq. (24)), `spatialDecayN` (Eq. (26)), `regBoundM` (Eq. (25)), `errConstK`, `aprioriMu` (Eq. (47)); Definition 3 (Eq. (46)) and equivalence `memSobolevHp_iff_memSobolev`; classical PDE problem `IsParabolicProblemSolution` (Eqs. (1), (4)–(6)). |
| `Papers/arxiv_2604_03055/AppendixBounds.lean` | Appendix A, Lemma 4 (`norm_inv_one_sub_cexp_neg_le`, `sqrt_re_le_re_cpow_half`) and Lemma 5 (`strictMonoOn_auxPiecewiseG`, `auxPiecewiseG_lt_two`, `inv_one_sub_rexp_neg_lt_two_mul_max`); principal-branch $(i\xi)^\alpha$ (Eq. (18)); Section 2.2, Remark 1 pure-diffusion case ($x_0 = \omega = 1, \beta = \nu = 0$, $0 < \alpha \le 1$: `freqZ_special_case`, `charRootH_special_case`, `invSourceSymbol_special_case`); Proposition 1 (Eqs. (19)–(20): `norm_invSourceSymbol_bounds`, `norm_invSourceSymbol_le`, `tendsto_norm_invSourceSymbol_cocompact`). |
| `Papers/arxiv_2604_03055/AuxiliaryLemmas.lean` | Section 3.2.1, Lemma 1 (Eq. (24): sharp equality-attained bounds and strict $\mu^{-2}$ bounds), Lemma 2 (Eqs. (25)–(33): `sSup_norm_regSymbol_lt`, `norm_regSymbol_lt`), consistency note (Note 3: `tendsto_regSymbol_div_invSourceSymbol`), and Lemma 3 (Eqs. (34)–(45): `norm_bias_weight_le`, `sSup_bias_weight_le`, plus sharpened positive-exponent bounds `norm_bias_weight_sharp_le`, `sSup_bias_weight_sharp_le`). |
| `Papers/arxiv_2604_03055/SourceIdentification.lean` | Spatial ODE uniqueness (`spatial_ode_unique`, `spatial_freq_ode_unique`), Caputo–Laplace–Fourier multiplier bridge (`fourierIntegral_caputoTimeDeriv`), Theorem 1 (Eqs. (8)–(15): `source_identification`), partial linear inverse operators `invSourceFreqPMap` and `invSourcePMap`, and Theorem 2 (Eqs. (16)–(18): `source_identification_ill_posed`). |
| `Papers/arxiv_2604_03055/RegularizationOperators.lean` | Definition 2 (`IsRegularizationStrategy`, `IsConvergentRegularizationMethod`), Note 2, Proposition 3.4 of Engl, Hanke, and Neubauer (`exists_simultaneous_apriori_convergentRegularizationMethod`, `exists_apriori_convergentRegularizationMethod`), bounded operators `regFreqCLM` and `regSourceCLM`, regularized approximations `regularizedSourceFreq` and `regularizedSource` (Eqs. (21), (23)), and Theorem 3 (Eq. (22): `convergent_regularization_operators`). |
| `Papers/arxiv_2604_03055/ParabolicExistence.lean` | Classical solution existence (`exists_classical_parabolicProblemSolution`) for every $0 < \alpha \le 1$ and $\omega, \beta, \nu, x_0 > 0$ on smooth non-trivial compactly supported causal source `canonicalSmoothSource` with $f \in H^p(\mathbb{R})$ for all $p \in \mathbb{R}$. |
| `Papers/arxiv_2604_03055/ErrorBound.lean` | Section 3.2.2 bias/noise decomposition, Theorem 4 (Eqs. (47)–(53): `estimation_error_lt`, `estimation_error_real_lt`, `analytical_bound_estimation_error`, `analytical_bound_estimation_error_real`), post-Theorem 4 asymptotic Notes 4 and 5 as $\delta \to 0^+$ and $p \to \infty$ (`tendsto_estimation_error_zero`, `lt_errConstK`, `tendsto_cota_final_rhs_atTop_p`, `norm_sub_regularizedSource_mu_one_pos`), and joint intended-domain non-vacuity (`exists_joint_nonvacuous_source_identification`). |
| `Papers/arxiv_2604_03055/Examples.lean` | Section 4.1 tolerance calibration $\delta_M = 1 + \delta$ (`aprioriMu_pos_of_one_add`, `aprioriMu_lt_one_of_one_add`), Example 1 (Eq. (54): `example1Source`, `fourierIntegral_example1Source`, sharp threshold `memSobolevHp_example1Source_iff`), and Example 2 (Eq. (55): `example2Source`, `continuousOn_example2Source`, `example2SourceL2_ne_zero`). |

See `## Formalization Notes` for statement discrepancies documented during formalization.
