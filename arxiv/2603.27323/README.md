# Formalization of `arXiv:2603.27323v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All citations below refer to `Article_2_FD.tex` (`arXiv:2603.27323v2`). All counterexamples are formalized on valid positive parameters and canonical distributions in `Papers/arxiv-2603.27323/Errata.lean`.

### 1. Omitted grouping parentheses in equations (8) and (10)

- **Source location**: Section 3, Theorem 3.2 (equation (8), lines 298–300), the final line of its proof (lines 348–350), and Corollary 3.1 (equation (10), lines 369–371, and its proof at lines 388–426).
- **Note**: In the proof of Theorem 3.2 (lines 338–340), raising the exponential factor to the power `b` produces
  $$\exp\left[-\frac{\lambda^{1-\tau}\bigl((x/\beta)^\gamma + \lambda\bigr)^\tau - \lambda}{\tau}\right]^b = \exp\left[-\frac{b\bigl(\lambda^{1-\tau}\bigl((x/\beta)^\gamma + \lambda\bigr)^\tau - \lambda\bigr)}{\tau}\right].$$
  In the subsequent display (line 348) and in equations (8) and (10), the grouping parentheses around `\lambda^{1-\tau}((x/\beta)^\gamma + \lambda)^\tau - \lambda` are omitted, leaving `b\lambda^{1-\tau}((x/\beta)^\gamma + \lambda)^\tau - \lambda` in the numerator of the exponent. This multiplies the literal density and hazard expressions by `exp(-(b - 1)\lambda / \tau)`.
- **Lean counterexample**: In `Papers/arxiv-2603.27323/Errata.lean`, `paperLiteralPDFReal` and `paperLiteralHazard` encode the ungrouped formulas. At valid parameters `(a, b, γ, β, λ, τ) = (1, 2, 1, 1, 1, 1)`:
  - `paperLiteralPDFReal_eq_exp_mul_betaModifiedWeibullPDFReal` isolates the spurious factor `Real.exp (-((b - 1) * lam / τ))`.
  - `paperLiteralPDFReal_at_one` and `betaModifiedWeibullPDFReal_at_one` evaluate to `2 * Real.exp (-3)` versus `2 * Real.exp (-2)` at `x = 1`.
  - `not_hasDerivAt_betaModifiedWeibullCDF_paperLiteralPDFReal` shows that the literal formula is not the derivative of `betaModifiedWeibullCDF` at `x = 1`.
  - `integral_paperLiteralPDFReal_counterexample` proves `∫ x, paperLiteralPDFReal 1 2 1 1 1 1 x = Real.exp (-1) ≠ 1`.
  - `paperLiteralHazard_at_one` and `paperLiteralHazard_ne_ratio_at_one` show the literal hazard at `x = 1` equals `2 * Real.exp (-1) ≠ 2 = f(1) / S(1)`.
- **Amended formalization**: `betaModifiedWeibullPDFReal` and `betaModifiedWeibullHazard` in `Papers/arxiv-2603.27323/BetaModifiedWeibull.lean` include the grouping parentheses `b * (lam ^ (1 - τ) * ((x / β) ^ γ + lam) ^ τ - lam)`, matching `hasDerivAt_betaModifiedWeibullCDF`, `integral_betaModifiedWeibullPDFReal_of_pos`, and `betaModifiedWeibullPDFReal_eq_hazard_mul_survival`.

### 2. Parameter range `-∞ < τ < ∞` in equations (1), (4), (5), Theorem 3.1, and equations (6)–(10)

- **Source location**: Section 2 (equation (1), line 142) and Section 3 (Proposition 3.1, Theorem 3.1, lines 252–253; equations (6)–(10)).
- **Note**: The parameter domain is stated as `-\infty < \tau < \infty` (with `0 < a, b, \gamma, \beta, \lambda < \infty`).
  - At `\tau = 0`, the denominator `\tau` in the exponent vanishes; the three-parameter generalized Weibull model arises only as the limit `\tau → 0` (Section 2, line 119; Table 1, line 563).
  - For `\tau < 0`, as `x → +∞` we have `((x/\beta)^\gamma + \lambda)^\tau → 0`, so `G(x)` converges to `1 - \exp(\lambda/\tau) < 1` and `F(x)` converges to `I_{1 - \exp(\lambda/\tau)}(a, b) < 1`. Thus neither `G` nor `F` is a proper cumulative distribution function, and the associated densities integrate to less than `1`.
- **Lean counterexample**: In `Papers/arxiv-2603.27323/Errata.lean`:
  - `not_isCdf_betaModifiedWeibullCDF_of_neg` establishes `¬ IsCdf (betaModifiedWeibullCDF a b γ β lam τ)` for all `0 < a, b, γ, β` and `τ < 0`.
  - At `(a, b, γ, β, lam, τ) = (1, 1, 1, 1, 1, -1)` (and `(γ, β, lam, τ) = (1, 1, 1, -1)`): `not_isCdf_betaModifiedWeibullCDF_neg_tau`, `not_isProbabilityMeasure_betaModifiedWeibullMeasure_neg_tau`, `betaModifiedWeibullMeasure_neg_tau_univ_lt_one`, `integral_betaModifiedWeibullPDFReal_neg_tau_lt_one`, and the corresponding `jeongWeibull*` theorems prove defective total mass `1 - Real.exp (-1) < 1`.
  - At `τ = 0`: `not_isCdf_betaModifiedWeibullCDF_zero_tau` and `not_isProbabilityMeasure_betaModifiedWeibullMeasure_zero_tau` record the degenerate zero behavior under Lean's `/ 0 = 0` guard.
- **Amended formalization**: `isProbabilityMeasure_jeongWeibullMeasure_iff` and `isProbabilityMeasure_betaModifiedWeibullMeasure_iff` characterize exact probability measures by `0 < τ` (alongside positivity of the remaining parameters), while `threeParamWeibullCDF` and `betaThreeParamWeibullCDF` formalize the `τ → 0` limit.

### 3. Large-`τ` limit row in Table 1 (row 2)

- **Source location**: Section 5, Table 1 (row 2, line 555).
- **Note**: Row 2 of Table 1 states that sending `\tau → \infty` yields the five-parameter Beta modified Weibull distribution (cf. Silva, Ortega, and Cordeiro, 2010). However, for any fixed `0 < a, b, γ, β, λ` and every `x > 0`, `((x/\beta)^\gamma + \lambda)/\lambda > 1`, so `\lambda^{1-\tau}((x/\beta)^\gamma + \lambda)^\tau / \tau → +\infty` as `\tau → +\infty`. Consequently `G(x) → 1` and `F(x) → I_1(a, b) = 1` for every `x > 0`, while `F(x) = 0` for `x ≤ 0`. Thus the `\tau → +\infty` pointwise limit is the parameter-free unit-step function (matching the Dirac point mass at `0` at every continuity point `x ≠ 0`), rather than a continuous five-parameter distribution.
- **Lean counterexample**: In `Papers/arxiv-2603.27323/Errata.lean` and `Papers/arxiv-2603.27323/SpecialCases.lean`:
  - `tendsto_betaModifiedWeibullCDF_atTop_tau_eq_pointMass` proves `Tendsto (fun τ ↦ betaModifiedWeibullCDF a b γ β lam τ x) atTop (𝓝 (pointMassZeroLimitCDF x))` for all `0 < a, b, β, lam` and `x : ℝ`.
  - `pointMassZeroLimitCDF_eq_cdf_dirac_of_ne_zero` and `tendsto_betaModifiedWeibullCDF_atTop_tau_eq_cdf_dirac_of_ne_zero` identify the limit with `cdf (Measure.dirac 0) x` for all `x ≠ 0`.
  - `not_continuous_pointMassZeroLimitCDF` and `not_isCdf_pointMassZeroLimitCDF` establish the jump discontinuity at `0`.
  - `silvaBetaModWeibullCDF_lt_tendsto_atTop_tau` formally separates the genuine five-parameter Beta modified Weibull CDF of Silva et al. (2010) (`silvaBetaModWeibullCDF < 1` at every `x > 0`) from the `\tau → +\infty` limit `1`.

### Additional Formalization Notes

- **Independence from `\lambda` when `\tau = 1`**: In Table 1 (rows 3–8 and 11–14), the `\tau = 1` sub-distributions set `\lambda = 1`. In fact, when `\tau = 1`, `\lambda^{1-\tau} = 1` and `\lambda` cancels out of `G(x; \gamma, \beta, \lambda, 1) = 1 - \exp(-(x/\beta)^\gamma)`, so `betaModifiedWeibullCDF`, `betaModifiedWeibullPDFReal`, and `betaModifiedWeibullMeasure` are independent of `\lambda > 0` (`betaModifiedWeibullCDF_tau_one_indep_lam`, `betaModifiedWeibullPDFReal_tau_one_indep_lam`, `betaModifiedWeibullMeasure_tau_one_indep_lam`).
- **Minor typographical slips in compiled prose**: Section 4 uses `\tau == 1` in several parameter listings (lines 460, 464, 470, 473, 506, 510, 516, 519), refers to `Figure 1a` and `Figure 1b` in the hazard-plot interpretation (lines 505 and 509, where Figure 2 has subfigures 2a and 2b), and names the exponentiated exponential distribution "Exponent of the exponential distribution" (lines 542, 561).

## Source & Attribution

- **Title**: *Property Of The Beta Modified Weibull Distribution With Six Parameters*
- **Author(s)**: Didier Alain Njamen Njomen, Fidel Djongreba Ndikwa
- **Copyright**: Copyright © 2026 Didier Alain Njamen Njomen, Fidel Djongreba Ndikwa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.27323 (`arXiv:2603.27323v2`); arXiv math.ST (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

*(Note: the `\title` command in `Article_2_FD.tex` spells "Wiebull", whereas the arXiv metadata and abstract use "Weibull".)*

## Overview and Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of the analytical and distributional results in `Article_2_FD.tex`, verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All analytical results in Sections 2, 3, and 5 (including Table 1) are formalized on canonical Mathlib and TauCeti measure-theoretic and special-function primitives (`MeasureTheory.Measure`, `ProbabilityTheory.IsCdf`, `ProbabilityTheory.beta`, `TauCeti.regularizedIncompleteBeta`, `TauCeti.Probability.weibullMeasure`, `TauCeti.Probability.expMeasure`, `TauCeti.Probability.chiMeasure`, `TauCeti.Probability.survivalFun`, and `TauCeti.Probability.hazardRate`). The four figure files (`density1.png`, `density2.png`, `risk1.png`, `risk2.png`) referenced in Section 4 are not included in the arXiv LaTeX source bundle, so Section 4 is represented formally by analytic proofs witnessing all five qualitative hazard-rate shapes (constant, strictly increasing, strictly decreasing, bathtub/U-shaped, and unimodal/inverted-U).

Three mathematical discrepancies in the compiled preprint—omitted grouping parentheses in equations `(8)` and `(10)`, inclusion of `\tau \le 0` in the stated parameter range, and the `\tau \to \infty` row of Table 1—are corrected in the main definitions/theorems and documented with compiling Lean counterexamples in `## Formalization Notes` and `Errata.lean`.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv-2603.27323.lean` | Umbrella module re-exporting all submodules |
| `Papers/arxiv-2603.27323/JeongWeibull.lean` | Density-to-CDF engine; Jeong (2006) 4-parameter baseline distribution, probability characterization, `τ = 1` Weibull reduction, and `τ → 0` / `τ → ±∞` limits |
| `Papers/arxiv-2603.27323/BetaModifiedWeibull.lean` | 6-parameter Beta modified Weibull CDF, survival, density, hazard, Borel measure, distortion bridge, Beta pushforward law, and Section 4 hazard-shape witnesses |
| `Papers/arxiv-2603.27323/SpecialCases.lean` | Section 5 & Table 1 sub-distributions (BW, BE, EW, EE, W4, W3, W, E, Rayleigh family) and `τ → +∞` vs. Silva et al. (2010) 5-parameter separation |
| `Papers/arxiv-2603.27323/Errata.lean` | Formal counterexamples on canonical distributions for the three source discrepancies |

## Source Correspondence

| Source section / label | Lean declarations |
|:--- |:--- |
| Section 2, equations (1)–(2) | `jeongWeibullCumHazard`, `jeongWeibullSurvival`, `jeongWeibullHazard`, `hazardRate_jeongWeibullMeasure_eq` |
| Section 2, equation (3) | `betaModifiedWeibullCDF_eq_cdf_betaMeasure`, `map_jeongWeibullCDF_betaModifiedWeibullMeasure` |
| Section 3, Proposition 3.1 (equations (4)–(5)) | `jeongWeibullCDF`, `jeongWeibullPDFReal`, `hasDerivAt_jeongWeibullCDF`, `isCdf_jeongWeibullCDF`, `isProbabilityMeasure_jeongWeibullMeasure_iff` |
| Section 3, Theorem 3.1 (equations (6)–(7)) | `betaModifiedWeibullCDF`, `betaModifiedWeibullSurvival`, `betaModifiedWeibullCDF_eq_integral`, `betaModifiedWeibullSurvival_eq_one_sub_integral`, `isCdf_betaModifiedWeibullCDF` |
| Section 3, Theorem 3.2 (equations (8)–(9)) | `betaModifiedWeibullPDFReal`, `betaModifiedWeibullPDFReal_eq_beta_chain`, `hasDerivAt_betaModifiedWeibullCDF`, `isProbabilityMeasure_betaModifiedWeibullMeasure_iff` |
| Section 3, Corollary 3.1 (equation (10)) | `betaModifiedWeibullHazard`, `betaModifiedWeibullHazard_eq_div_survival`, `betaModifiedWeibullPDFReal_eq_hazard_mul_survival`, `hazardRate_betaModifiedWeibullMeasure_eq` |
| Section 4 (hazard-rate shapes) | `betaModifiedWeibullHazard_constant_witness`, `betaModifiedWeibullHazard_strictMono_witness`, `betaModifiedWeibullHazard_strictAnti_witness`, `betaModifiedWeibullHazard_bathtub_witness`, `betaModifiedWeibullHazard_unimodal_witness` |
| Section 5 & Table 1 | `betaModifiedWeibullCDF_tau_one`, `betaModifiedWeibullCDF_betaExponential`, `betaModifiedWeibullCDF_exponentiatedWeibull`, `cdf_max_iid_weibullMeasure_eq_betaModifiedWeibullCDF`, `betaModifiedWeibullCDF_exponentiatedExponential`, `cdf_max_iid_expMeasure_eq_betaModifiedWeibullCDF`, `betaModifiedWeibullMeasure_fourParamWeibull`, `betaModifiedWeibullMeasure_weibull`, `betaModifiedWeibullMeasure_exponential`, `weibullMeasure_two_eq_chiMeasure`, `betaModifiedWeibullCDF_betaModifiedRayleigh`, `betaModifiedWeibullCDF_betaRayleigh`, `betaModifiedWeibullMeasure_modifiedRayleigh`, `betaModifiedWeibullMeasure_rayleigh`, `betaThreeParamWeibullCDF`, `tendsto_betaModifiedWeibullCDF_nhds_zero`, `tendsto_betaModifiedWeibullCDF_atTop_tau`, `silvaBetaModWeibullCDF` |
