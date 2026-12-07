# Two Friendly Proofs of the Berry--Esseen Theorem (`arXiv:2602.06234v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Two Friendly Proofs of the Berry--Esseen Theorem*
- **Author(s)**: Roman Vershynin
- **Copyright**: Copyright © 2026 Roman Vershynin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.06234 (`arXiv:2602.06234v2`); arXiv math.PR (2026), compiled source `berry-esseen.tex`
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

None.

## Scope & Verification

All definitions, lemmas, remarks, theorems, and corollaries in both parts of the compiled preprint (`berry-esseen.tex`, `arXiv:2602.06234v2`, Sections 1–11) are formalized completely and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), using canonical `Mathlib`, `TauCeti`, and `PaperLib` probability measures, Schwartz functions, Fourier transforms, characteristic functions, variances, cumulative distribution functions, convergence in distribution (`TendstoInDistribution`), and the canonical normal Stein equation API (`ProbabilityTheory.normalSteinOp`, `ProbabilityTheory.normalSteinSol`).

- **Part I (Fourier-analytic proof, Sections 1–5)** and **Part II (Stein's method following Bolthausen, Sections 6–11)** are formalized as logically independent module subgraphs: no Part II module imports any Part I module, matching the paper's self-contained structure.
- Every theorem is accompanied by explicit-constant and existential-constant versions matching the paper's statements, including unconditional `ℝ≥0∞` Lebesgue-integral formulations of `fourier: lem: smoothed discrepancy chf` and `fourier: thm: smoothing inequality` without any extra integrability hypothesis, alongside Bochner-integral versions.
- Non-vacuity witnesses are verified on distinct non-degenerate Gaussians (`N(0, 2) ≠ N(0, 1)`) for Esseen's smoothing inequality and the Stein piecewise-linear smoothing lemma, on the band-limited Schwartz probability density `smoothingKernel` for the counterexample to global characteristic-function approximation, on `steinSmoothing 0 1` for the Stein ODE bounds, on single and paired scaled Rademacher variables for `berryEsseenDelta` and the averaged increment bound, and on i.i.d. Rademacher sequences for both the Fourier-analytic and Stein's-method Berry--Esseen theorems, the uniform central limit theorem rate, and convergence in distribution.

## Source-to-Module Mapping

| Preprint item (`berry-esseen.tex`) | Lean declaration(s) | Module |
|:--- |:--- |:--- |
| Theorem 0.1 (`thm: berry-esseen`, Part I Fourier proof) | `gaussianTailIntegral_eq`, `berryEsseen_explicit`, `berryEsseen`, `berryEsseen_cdf`, `berryEsseen_rademacher_witness` | `Papers/arxiv-2602.06234/BerryEsseen.lean` |
| Eq. (0.1) (uniform CLT rate & CLT) | `berryEsseen_clt_rate`, `berryEsseen_clt_isBigO`, `berryEsseen_clt_tendsto`, `berryEsseen_clt_tendstoInDistribution`, `berryEsseen_clt_rademacher_witness`, `berryEsseen_clt_tendstoInDistribution_rademacher_witness` | `Papers/arxiv-2602.06234/BerryEsseen.lean` |
| Section 1.4 Rademacher example ($\mathbb{E} e^{itX} = \cos t$) | `charFun_rademacher_not_tendsto_zero` | `Papers/arxiv-2602.06234/CharacteristicFunctions.lean` |
| Smoothed indicator `1_{(-∞, 0]} * φ` | `smoothedIndicator`, `smoothedIndicator_eq_convolution`, `smoothingTailConstant`, `smoothingConstant` | `Papers/arxiv-2602.06234/SmoothingKernel.lean` |
| Lemma 3.1 (`fourier: lem: smoothing discrepancy`) | `sSup_abs_measureReal_le_smoothing`, `exists_smoothing_discrepancy_const` | `Papers/arxiv-2602.06234/SmoothingKernel.lean` |
| Band-limited kernel `φ = (𝓕 ψ)^2` | `smoothingKernel`, `fourier_smoothingKernel_support_subset`, `norm_fourier_smoothingKernel_le_one` | `Papers/arxiv-2602.06234/SmoothingKernel.lean` |
| Lemma 3.2 (`fourier: lem: smoothed discrepancy chf`) | `ofReal_sSup_abs_integral_smoothedIndicator_le`, `exists_ofReal_smoothing_kernel_discrepancy_le`, `sSup_abs_integral_smoothedIndicator_le`, `exists_smoothing_kernel_discrepancy_le` | `Papers/arxiv-2602.06234/Smoothing.lean` |
| Theorem 3.3 (`fourier: thm: smoothing inequality`) | `ofReal_esseen_smoothing_inequality`, `exists_ofReal_esseen_smoothing_inequality`, `esseen_smoothing_inequality_explicit`, `esseen_smoothing_inequality`, `esseen_smoothing_witness` | `Papers/arxiv-2602.06234/Smoothing.lean` |
| Lemma 4.1 (`fourier: lem: chf rv`) | `chf_eq_exp_sub_add_error`, `norm_chf_le_exp_sub_add_cubic`, `exists_chf_approx_bounds` | `Papers/arxiv-2602.06234/CharacteristicFunctions.lean` |
| Remark 4.2 (*No approximation everywhere*) | `exists_compact_charFun_not_uniform_approx` | `Papers/arxiv-2602.06234/CharacteristicFunctions.lean` |
| Lemma 4.3 (`fourier: lem: chf sum`) | `chf_sum_sub_gaussian_le`, `exists_chf_sum_sub_gaussian_le_of_sum_sq`, `exists_chf_sum_sub_gaussian_le` | `Papers/arxiv-2602.06234/CharacteristicFunctions.lean` |
| Section 6.2 Gaussian integration by parts | `stein_gaussian_ibp`, `stein_gaussian_ibp_hasLaw` | `Papers/arxiv-2602.06234/SteinSmoothing.lean` |
| Eq. (6.2) & Lemma 7.1 (`stein: lem: smoothing`) | `steinSmoothing`, `steinSmoothing_def`, `steinSmoothing_eq_max_min`, `stein_smoothing_lemma`, `stein_smoothing_witness` | `Papers/arxiv-2602.06234/SteinSmoothing.lean` |
| Section 8 Stein's ODE solution & uniqueness | `stein_ode_solution_eq_neg_Ioi`, `stein_ode_solution_solves`, `stein_ode_solution_unique` | `Papers/arxiv-2602.06234/SteinSmoothing.lean` |
| Lemma 9.1 (`stein: lem: ODE solution properties`) | `stein_ode_solution_bounds` | `Papers/arxiv-2602.06234/SteinSmoothing.lean` |
| Lemma 9.2 (`stein: lem: derivative varies`) | `stein_deriv_increment_bound`, `stein_ode_solution_witness` | `Papers/arxiv-2602.06234/SteinSmoothing.lean` |
| Definition 10.1 (`stein: def: delta n`) & variance reduction Eq. (10.3) | `berryEsseenDelta`, `berryEsseenDelta_def`, `ksDist_le_berryEsseenDelta`, `sum_abs_cube_gt_one_third_of_sq_gt_half`, `berryEsseenDelta_one_le`, `berryEsseenDelta_rademacher_witness` | `Papers/arxiv-2602.06234/SteinDelta.lean` |
| Lemma 10.2 (`stein: lem: f' varies slowly`) | `stein_averaged_increment_bound_leave_one_out`, `stein_averaged_increment_bound_explicit`, `stein_averaged_increment_bound`, `stein_averaged_increment_witness` | `Papers/arxiv-2602.06234/SteinBerryEsseen.lean` |
| Section 11 Bolthausen induction & Theorem 0.1 (`thm: berry-esseen`, Part II Stein proof) | `stein_diff_bound`, `berryEsseenDelta_recurrence`, `steinBerryEsseenConst`, `berryEsseenDelta_le`, `stein_berryEsseen_fin`, `stein_berryEsseen_explicit`, `stein_berryEsseen`, `stein_berryEsseen_rademacher_witness` | `Papers/arxiv-2602.06234/SteinBerryEsseen.lean` |
