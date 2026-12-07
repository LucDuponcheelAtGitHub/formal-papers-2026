# Exact Simulation from Tempered Stable Distributions with Infinite Variation ($\alpha \ge 1$)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Michael Grabchak's paper `arXiv:2604.17732v1`, proving the analytical
foundations, Zolotarev integral representation, piecewise half-normal rejection envelopes, exactness
of simulation Algorithms 1--5, i.i.d. aggregation refinement, and right-skewed / two-sided /
discrete-spectral multivariate extensions on canonical `Mathlib`, `TauCeti`, and `PaperLib`
probability carriers.

## Source & Attribution

- **Title**: *Exact Simulation from Tempered Stable Distributions with Infinite Variation ($\alpha \ge 1$)*
- **Author(s)**: Michael Grabchak
- **Copyright**: Copyright © 2026 Michael Grabchak (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.17732 (`arXiv:2604.17732v1`, formalized version `arXiv:2604.17732v1`); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All modules compile without `sorry` and depend strictly on standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`). In particular:

- **Proved directly in Lean**: Nolan's Theorem 3.3 / Zolotarev integral representation for fully
  left-skewed $\alpha$-stable densities in the infinite-variation regime $\alpha \in [1, 2)$ is
  proved from Fourier inversion and Cauchy contour deformation (`ZolotarevIntegral.lean`), rather
  than assumed as an axiom.
- **Outside mathematical theorem scope**: Empirical Monte Carlo experiment counts and kernel
  density plots (Section 4, Table 1, Figures 1--2), systematic tuning-parameter optimization left
  for future work, and general infinite-spectral-measure LePage approximations referenced in Section 6
  are not mathematical theorems of the paper and are not formalized; Section 5's analytical
  small-$\ell$ divergence, $m$-fold aggregation laws and expected proposal costs, and explicit
  $\alpha = 1.5, \ell = 0.3, \varepsilon = 0.95$ benchmark improvement are formalized.
- **Source statement discrepancies**: Two minor typographical discrepancies in `arXiv:2604.17732v1`
  (Proposition 1 part 2's duplicated scale subscript and Algorithm 2 Step 2's missing square root
  on $\xi_\epsilon(\Theta)$) are formalized with concrete counterexamples and proved in corrected
  form; see [Formalization Notes](#formalization-notes).

## Module Map

| Module | Source Coverage | Main Declarations |
| :--- | :--- | :--- |
| `Papers.arxiv_2604_17732.TemperedStableLaw` | Section 2, Eqs. (1)--(3), Remark 2 | `leftStableMeasure`, `leftStablePDFReal`, `mgf_leftStableMeasure`, `measure_eq_of_mgf_eq_on_Ioi`, `tsNormConst`, `tsLeftPDFReal`, `tsLeftMeasure`, `mgf_tsLeftMeasure` |
| `Papers.arxiv_2604_17732.TemperedStableClosure` | Section 2 Brix contrast, Prop. 1, Remark 1, Section 5 Eq. (5), Section 6 | `support_leftStableMeasure_of_lt_one`, `not_exists_tsLeftPDFReal_le_mul_leftStablePDFReal`, `hasLaw_scale_tsLeftMeasure_of_ne_one`, `hasLaw_scale_shift_tsLeftMeasure_one`, `hasLaw_add_tsLeftMeasure`, `not_hasLaw_add_tsLeftMeasure_dup_sigma`, `hasLaw_iid_sum_tsLeftMeasure_of_ne_one`, `hasLaw_iid_sum_tsLeftMeasure_one`, `tsRightMeasure`, `ctsMeasure`, `multivariateDiscreteCTSMeasure` |
| `Papers.arxiv_2604_17732.ZolotarevAngle` | Section 2.1--2.2 $V(\theta)$, Lemma 1 part 1 | `zolotarevTheta0`, `zolotarevV`, `zolotarevV1`, `strictMonoOn_zolotarevV_left`, `strictAntiOn_zolotarevV_right`, `strictAntiOn_zolotarevV1`, `zolotarevV_pi_div_two_le`, `zolotarevV1_pi_div_two_le` |
| `Papers.arxiv_2604_17732.ZolotarevIntegral` | Section 2.1--2.2 Zolotarev density formula (Nolan Thm. 3.3) | `leftStablePDFReal_eq_integral_zolotarev_of_pos`, `leftStablePDFReal_eq_integral_zolotarev_of_neg`, `leftStablePDFReal_one_eq_integral_zolotarev` |
| `Papers.arxiv_2604_17732.StableJointLaw` | Section 2.1--2.2 joint density $f^*(x,\theta)$ | `stableJointPDFReal`, `stableJointMeasure`, `stableJointMeasure_map_fst_eq_leftStableMeasure`, `stableJointMeasure_map_snd_eq_uniform` |
| `Papers.arxiv_2604_17732.EnvelopeCalculus` | Section 2.1--2.2 Lemmas 2 and 3, Eq. (4) | `powerTilt`, `powerTiltMode`, `powerTilt_le_quadratic`, `rpow_mul_exp_neg_mul_le`, `expTilt`, `expTiltMode`, `expTilt_le_explicit_quadratic` |
| `Papers.arxiv_2604_17732.HalfNormalMixture` | Section 3 half-normal & rejection primitives | `shiftedHalfNormalPDFReal`, `shiftedHalfNormalMeasure`, `hasLaw_shiftedHalfNormal`, `halfNormalMixtureMeasure`, `hasLaw_halfNormalMixture`, `hasLaw_ite_uniform_le`, `densityRejectionRatio` |
| `Papers.arxiv_2604_17732.EnvelopeBounds` | Theorems 1 & 2, Lemma 1 part 2, Remark 3, Corollary 1, Section 5 | `tsJointPDFReal`, `tsJointMeasure`, `modeSharp`, `modeTheta`, `precisionXi`, `tsJointPDFReal_le_envConst1_mul_stableJointPDFReal`, `tsJointPDFReal_le_halfNormal_of_gt_one`, `tsJointPDFReal_one_le_halfNormal`, `proposalHMeasure`, `rejectionConstK`, `tsJointPDFReal_le_rejectionConstK_mul_proposalHPDFReal`, `tendsto_envConst1_atTop_nhdsGT_zero`, `aggregation_refinement_benchmark` |
| `Papers.arxiv_2604_17732.SimulationAlgorithms` | Section 3 Algorithms 1--5 & Prop. 2, Section 5 cost | `cmsSample`, `hasLaw_cmsSample`, `h2Sample`, `hasLaw_h2Sample`, `not_hasLaw_h2Sample_unscaled_xi`, `hSample`, `hasLaw_hSample`, `tsAcceptanceRatio`, `rejectionAcceptProb_tsAcceptanceRatio`, `rejectionAcceptedLaw_tsAcceptanceRatio`, `integral_trial_count_tsAcceptanceRatio`, `tsRejectionTrialMeasure`, `tsPostProcess`, `hasLaw_tsPostProcess`, `aggregatedExpectedProposals_eq_sum_trial_counts` |
| `Papers.arxiv_2604_17732` | Umbrella export | Public re-export of all nine submodules |

## Building & Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2604_17732'
lake exe axioms --module 'Papers.arxiv_2604_17732'
```

## Formalization Notes

This document records mathematical statement discrepancies identified in the source preprint
`arXiv:2604.17732v1` (`SimInfVar.tex`) by Michael Grabchak during
Lean 4 formalization, together with formalized counterexamples and the repaired statements proved
in `Papers/arxiv_2604_17732/`.

### 1. Proposition 1, Part 2: Duplicated Subscript in Independent-Sum Scale Parameter

- **Source location**: `SimInfVar.tex`, Section 2, Proposition 1
  (`\label{prop: get sigma}`, part 2, line 97, `arXiv:2604.17732v1`).
- **Printed statement**: For independent random variables
  $X_1 \sim \mathrm{TS}_-(\alpha, \ell, \sigma_1)$ and
  $X_2 \sim \mathrm{TS}_-(\alpha, \ell, \sigma_2)$, the conclusion states
  $X_1 + X_2 \sim \mathrm{TS}_-\bigl(\alpha, \ell, (\sigma_1^\alpha + \sigma_1^\alpha)^{1/\alpha}\bigr)$.
- **Discrepancy**: The second term inside the scale expression duplicates the subscript $\sigma_1$
  in place of $\sigma_2$. By Eq. (3), multiplying the moment generating
  functions of $X_1$ and $X_2$ sums $\sigma_1^\alpha + \sigma_2^\alpha$, so the true scale is
  $(\sigma_1^\alpha + \sigma_2^\alpha)^{1/\alpha}$.
- **Formalized counterexample**: `Papers.arxiv_2604_17732.not_hasLaw_add_tsLeftMeasure_dup_sigma`
  in `Papers/arxiv_2604_17732/TemperedStableClosure.lean` constructs independent coordinate
  projections $X_1 \sim \mathrm{TS}_-(1, 1, 1)$ and $X_2 \sim \mathrm{TS}_-(1, 1, 2)$ on the
  product probability space and proves that $X_1 + X_2$ does not follow
  $\mathrm{TS}_-\bigl(1, 1, (1^1 + 1^1)^{1/1}\bigr)$ (by evaluating the moment generating function
  at $z = 1$).
- **Repaired statements**: `Papers.arxiv_2604_17732.tsLeftMeasure_conv_tsLeftMeasure` and
  `Papers.arxiv_2604_17732.hasLaw_add_tsLeftMeasure` in
  `Papers/arxiv_2604_17732/TemperedStableClosure.lean` prove the exact convolution and independent
  sum laws with scale parameter $(\sigma_1^\alpha + \sigma_2^\alpha)^{1/\alpha}$.

### 2. Algorithm 2, Step 2: Missing Square Root on $\xi_\epsilon(\Theta)$

- **Source location**: `SimInfVar.tex`, Section 3, Algorithm 2
  (`\label{alg: h2}`, Step 2, line 385, `arXiv:2604.17732v1`).
- **Printed statement**: Given independent $\Theta \sim U(-\theta_0, \pi / 2)$ and $Z \sim N(0, 1)$,
  Step 2 sets $X = m_\epsilon(\Theta) + |Z| / \xi_\epsilon(\Theta)$.
- **Discrepancy**: The printed divisor omits the square root on $\xi_\epsilon(\Theta)$. As derived
  in the immediately following paragraph of Section 3 (lines 402--406), a shifted half-normal
  variable $\sigma |Z| + \mu$ with density
  $\sqrt{\frac{2}{\pi \sigma^2}} \exp\bigl(-\frac{(x - \mu)^2}{2 \sigma^2}\bigr)$ for $x > \mu$
  matches $h_2(x, \theta)$ (lines 358--359) only when $\mu = m_\epsilon(\Theta)$ and
  $\sigma = 1 / \sqrt{\xi_\epsilon(\Theta)}$, giving $X = m_\epsilon(\Theta) + |Z| / \sqrt{\xi_\epsilon(\Theta)}$.
- **Formalized counterexample**: `Papers.arxiv_2604_17732.not_hasLaw_h2Sample_unscaled_xi` in
  `Papers/arxiv_2604_17732/SimulationAlgorithms.lean` instantiates $\alpha = 1$, $\ell = \pi / 8$,
  and $\varepsilon = 1 / 2$ (where $\xi_\epsilon(\Theta) = 4 \ne \sqrt{\xi_\epsilon(\Theta)} = 2$)
  on the product probability space $U(-\pi / 2, \pi / 2) \otimes N(0, 1)$ and proves that
  $(m_\epsilon(\Theta) + |Z| / \xi_\epsilon(\Theta), \Theta)$ does not have law
  `proposalH2Measure 1 (π / 8) (1 / 2)`.
- **Repaired definition and theorem**: `Papers.arxiv_2604_17732.h2Sample` and
  `Papers.arxiv_2604_17732.hasLaw_h2Sample` in
  `Papers/arxiv_2604_17732/SimulationAlgorithms.lean` formalize
  $X = m_\epsilon(\Theta) + |Z| / \sqrt{\xi_\epsilon(\Theta)}$ and prove that $(X, \Theta)$ has
  exact bivariate density $h_2(x, \theta)$.
