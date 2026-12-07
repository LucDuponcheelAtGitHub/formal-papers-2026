# A Tight Channel-Capacity Lower Bound for the Simultaneous Wireless Information and Power Transfer Integrated Receiver (`arXiv:2604.18986v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical system model, Lemma 1, Proposition 1, Appendix
derivations, and Gamma-optimized channel-capacity lower bound of `arXiv:2604.18986v1`.

## Formalization Notes

The following mathematical statement discrepancies in the compiled LaTeX source
`WPTCE_2026_Submission_without_ACK.tex` (`arXiv:2604.18986v1`) were
identified during formalization, verified with Lean counterexamples on the Table I physical
parameter family, and repaired in `Papers.arxiv_2604_18986`.

### 1. Subscript index range in Eq. (5) (`WPTCE_2026_Submission_without_ACK.tex`, line 366)

- **Compiled source (`arXiv:2604.18986v1`)**: Following Eq. (4),
  $$y_{\mathrm{DC}} \approx k_2 |\tilde{x} + \tilde{n}_{\mathrm{th}}|^2 + k_4 |\tilde{x} + \tilde{n}_{\mathrm{th}}|^4 + n_{\mathrm{rec}},$$
  Eq. (5) defines the diode Taylor coefficients as
  $$k_i = \frac{i_s R_{\mathrm{ant}}^{i/2}}{i! (n v_t)^i}, \qquad i = 1, 2.$$
- **Note**: Eq. (4) uses the even-order rectification coefficients $k_2$ and $k_4$ (arising
  from the 2nd- and 4th-order Maclaurin terms of the Shockley diode curve $i_d(v_d) =
  i_s(e^{v_d/(n v_t)} - 1)$), so the intended index set in Eq. (5) is $i = 2, 4$ rather than
  $i = 1, 2$.
- **Counterexample and repair in Lean**: `Papers.arxiv_2604_18986.diodeCoeff` formalizes the
  general $i$-th order coefficient formula for all $i \in \mathbb{N}$, defines `k2 p := diodeCoeff p 2`
  and `k4 p := diodeCoeff p 4`, proves in `evenPart_diodeTaylorPoly_four` that the even part of the
  4th-order Maclaurin polynomial at voltage amplitude $\sqrt{R_{\mathrm{ant}}}\,r$ equals
  $k_2 r^2 + k_4 r^4$, and proves in `diodeCoeff_four_ne_one_tableOne` that
  `diodeCoeff (tableOneParams 50 100) 4 ≠ diodeCoeff (tableOneParams 50 100) 1`.

### 2. Omitted square on $a_4$ in the noncentrality denominator of Proposition 1, Eqs. (9) and (14) (`WPTCE_2026_Submission_without_ACK.tex`, lines 405–406 and 508)

- **Compiled source (`arXiv:2604.18986v1`)**: Proposition 1, Eq. (9) writes
  $$\mu_{y_{\mathrm{DC}}} = a_4 \sigma_u^2 \left(1 + \frac{(2 a_4 \mu_u + a_2)^2}{4 a_4 \sigma_u^2}\right) - \frac{a_2^2}{4 a_4}, \qquad
    \sigma_{y_{\mathrm{DC}}}^2 = 2 (a_4 \sigma_u^2)^2 \left(1 + 2 \frac{(2 a_4 \mu_u + a_2)^2}{4 a_4 \sigma_u^2}\right) + P_{\mathrm{rec}},$$
  and Appendix Eq. (14) writes the Stage-2 noncentral chi-squared noncentrality parameter as
  $$s_u = \frac{(2 a_4 \mu_u + a_2)^2}{4 a_4 \sigma_u^2}.$$
- **Note**: For $W \sim \mathcal{N}(\mu_u, \sigma_u^2)$, completing the square on
  $z = a_2 W + a_4 W^2$ gives
  $$a_2 W + a_4 W^2 = a_4 \sigma_u^2 \left(\frac{W + \frac{a_2}{2 a_4}}{\sigma_u}\right)^2 - \frac{a_2^2}{4 a_4}.$$
  Because $\frac{W + a_2/(2 a_4)}{\sigma_u} \sim \mathcal{N}\!\left(\frac{2 a_4 \mu_u + a_2}{2 a_4 \sigma_u}, 1\right)$,
  its square follows a 1-degree-of-freedom noncentral chi-squared distribution with noncentrality
  parameter
  $$s_u = \left(\frac{2 a_4 \mu_u + a_2}{2 a_4 \sigma_u}\right)^2 = \frac{(2 a_4 \mu_u + a_2)^2}{4 a_4^2 \sigma_u^2},$$
  containing $a_4^2$ rather than $a_4$ in the denominator. With the printed denominator
  $4 a_4 \sigma_u^2$, the term $a_4 \sigma_u^2 s_u$ in $\mu_{y_{\mathrm{DC}}}$ simplifies to
  $\frac{(2 a_4 \mu_u + a_2)^2}{4}$ (units $\mathrm{A}^2$ rather than $\mathrm{A}$) and disagrees
  with $\mathbb{E}[a_2 W + a_4 W^2] = a_2 \mu_u + a_4(\mu_u^2 + \sigma_u^2)$ and
  $\mathrm{Var}(a_2 W + a_4 W^2) + P_{\mathrm{rec}}$ whenever $a_4 \neq 1$.
- **Counterexamples and repair in Lean**: In `TransitionKernelApprox.lean`,
  `propOnePrintedS_eq_noncentrality_iff` proves that the printed ratio `propOnePrintedS p u`
  equals the true noncentrality `propOneNoncentrality p u` if and only if $a_4 = 1$; on the Table I
  benchmark `tableOneParams 50 100` at $u = 1$, `propOnePrintedS_ne_noncentrality_tableOne`,
  `propOnePrintedMeanY_ne_exact_tableOne`, and `propOnePrintedVarY_ne_exact_tableOne` refute
  equality with the exact Stage-2 noncentrality, mean, and variance. The repaired expressions
  `propOneNoncentrality`, `propOneMeanZ`, and `propOneVarZ` match the exact $\chi'^2_1(s_u)$
  pushforward law (`map_quad_gaussianReal_eq_affine_noncentralChiSqOne`) and moments
  (`integral_quad_gaussianReal_eq_propOneMeanZ`, `variance_quad_gaussianReal_eq_propOneVarZ`).

### 3. Minor notation and normalization notes (non-theorem prose/typographical items)

- **Lemma 1 proof (`WPTCE_2026_Submission_without_ACK.tex`, line 386)**: Besides the minor LaTeX
  superscript brace typo `2^(\frac{3}{2})`, vanishing skewness alone does not imply weak
  convergence to a normal distribution for general random variables; for the specific noncentral
  chi-squared family $\chi'^2_k(s)$, both the exact skewness formula and its $s \to \infty$ decay
  (`lemmaOne_skewness`, `lemmaOne_skewness_tendsto_zero`) as well as full weak, distributional, and
  uniform Kolmogorov–Smirnov convergence (`lemmaOne_weak_convergence`,
  `lemmaOne_kolmogorovSmirnov_tendsto_zero`) hold unconditionally and are proved via standardized
  moment-generating functions in `PaperLib.Probability.Distributions.NoncentralLimit`.
- **Appendix normalization and variable name (`WPTCE_2026_Submission_without_ACK.tex`, lines 502–504 and 520)**:
  Lines 502–504 refer to $h = |\sqrt{u} + \tilde{n}_{\mathrm{th}}|^2$ as having mean $\mu_u$ and
  variance $\sigma_u^2$, whereas $\mu_u$ and $\sigma_u^2$ in Eq. (10) are the mean and variance of
  the normalized $\chi'^2_2$ variable $W = \frac{2}{G_{\mathrm{LNA}} P_{\mathrm{th}}} h$ satisfying
  $k_2 h + k_4 h^2 = a_2 W + a_4 W^2$ (`rectifierPoly_eq_normalized`,
  `map_scaledNormSq_thermalNoiseLaw`). In Eq. (17) (line 520), the Gaussian exponent writes
  $(z - \mu_{z_u})^2$ for $(y_{\mathrm{DC}} - \mu_{z_u})^2$ (`propOneZLaw_conv_rectifierNoiseLaw`,
  `propOneTransitionPDFReal_eq_formula`).

## Source & Attribution

- **Title**: *A Tight Channel-Capacity Lower Bound for the Simultaneous Wireless Information and Power Transfer Integrated Receiver*
- **Author(s)**: Konstantinos Ntontin, Symeon Chatzinotas
- **Copyright**: Copyright © 2026 Konstantinos Ntontin, Symeon Chatzinotas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.18986 (`arXiv:2604.18986v1`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

All Lean declarations live in `namespace Papers.arxiv_2604_18986` (exported via
`Papers/arxiv_2604_18986.lean`) and are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero custom axioms or external megatheorems, stated on
canonical `Mathlib`, `TauCeti`, and `PaperLib` probability and information-theory carriers
(`MeasureTheory.Measure`, `ProbabilityTheory.Kernel`, `InformationTheory.channelMutualInfo`,
`TauCeti.Probability.noncentralChiSquaredMeasure`, `ProbabilityTheory.gaussianReal`,
`ProbabilityTheory.gammaMeasure`, `TauCeti.Probability.uniformMeasure`, and
`ProbabilityTheory.stdComplexGaussianMeasure`).

- **Formalized analytical results**: Every compiled analytical model equation, lemma, proposition,
  and proof step in Sections I–III and the Appendix — together with the Table I parameter family
  and Rayleigh, uniform, and 2nd-order comparison constructions of Section IV — is formalized. Two
  typographical/algebraic discrepancies in Eq. (5) and Eqs. (9)/(14) are repaired with compiling
  Table I counterexamples documented in `## Formalization Notes`.
- **Simulation boundary**: Numerical Blahut–Arimoto capacity curves and empirical bit-gap plots in
  Section IV (Fig. 6) are numerical simulation outputs rather than analytical theorems and are not
  claimed as closed-form inequalities beyond the proved universal dominance of the shape-optimized
  Gamma bound over the Rayleigh ($\alpha = 1$) bound and the pointwise 4th-order vs. 2nd-order
  rectifier dominance.

## Section-to-Module Mapping

| Source section (`arXiv:2604.18986v1`) | Lean module | Key declarations |
|:--- |:--- |:--- |
| Sections I–II (Eqs. (1)–(5)) & Section IV (Table I) | `Papers/arxiv_2604_18986/SystemModel.lean` | `SwiptParams`, `diodeCurrent`, `diodeTaylorPoly_eq_maclaurinSum`, `k2`, `k4`, `evenPart_diodeTaylorPoly_four`, `friisRxPower`, `thermalNoisePower`, `rectifierResponse4`, `rectifierBaseband4`, `rectifierBaseband2_lt_baseband4`, `tableOneParams`, `diodeCoeff_four_ne_one_tableOne` |
| Sections II–III (Noise laws & Eqs. (6)–(7)) | `Papers/arxiv_2604_18986/ChannelModel.lean` | `antennaThermalNoiseLaw`, `thermalNoiseLaw`, `rectifierNoiseLaw`, `swiptAmpKernel`, `swiptPowerKernel`, `swiptSecondOrderPowerKernel`, `channelMutualInfo_amp_eq_power`, `swiptAmpCapacityBits_eq_power`, `toReal_channelMutualInfoBits_eq_doubleIntegral` |
| Section III (Lemma 1 & Fig. 5) | `Papers/arxiv_2604_18986/NoncentralChiSqLemma.lean` | `lemmaOne_mean`, `lemmaOne_variance`, `lemmaOne_skewness`, `lemmaOne_skewness_tendsto_zero`, `lemmaOne_weak_convergence`, `lemmaOne_hasLaw_tendstoInDistribution`, `lemmaOne_kolmogorovSmirnov_tendsto_zero`, `lemmaOne_cdf_tendsto_zero`, `lemmaOne_sharpness_two_zero` |
| Section III (Proposition 1, Eqs. (8)–(10)) & Appendix (Eqs. (12)–(17)) | `Papers/arxiv_2604_18986/TransitionKernelApprox.lean` | `map_scaledNormSq_thermalNoiseLaw`, `integral_stageOneNoncentrality_eq`, `noncentralChiSquaredPDFReal_two_eq_besselI_zero`, `propOneNoncentrality`, `map_quad_gaussianReal_eq_affine_noncentralChiSqOne`, `integral_propOneNoncentrality_bounds`, `propOneZLaw_conv_rectifierNoiseLaw`, `propOneKernel`, `propOneTransitionPDFReal_eq_formula`, `tendsto_ks_quad_gaussian_propOneZLaw`, `propOnePrintedMeanY_ne_exact_tableOne` |
| Sections III–IV (Eq. (11) & Rayleigh/uniform/2nd-order bounds) | `Papers/arxiv_2604_18986/CapacityLowerBound.lean` | `swiptGammaInputLaw`, `swiptGammaInputPDF_of_nonneg`, `swiptGammaInputLaw_mem_powerInputSet`, `swiptRayleighPowerLaw_eq_gamma_one`, `swiptUniformPowerLaw_mem_powerInputSet`, `swiptGammaCapacityLowerBoundBits_le_capacity`, `swiptRayleighCapacityLowerBoundBits_le_gamma`, `channelMutualInfoBits_gamma_pos_of_cdf_ne` |
| Sections III–IV (End-to-end Proposition 1 & Table I synthesis) | `Papers/arxiv_2604_18986/PropOneCapacitySynthesis.lean` | `propOneGammaMarginalPDF`, `propOneKernel_comp_gammaInputLaw`, `propOneGammaCapacityLowerBoundBits_le_capacity`, `propOneGammaCapacityLowerBoundBits_pos`, `tableOne_endToEnd_synthesis` |

Reusable paper-independent results on noncentral chi-squared skewness decay and asymptotic normality
were contributed to `PaperLib/Probability/Distributions/NoncentralLimit.lean`.
