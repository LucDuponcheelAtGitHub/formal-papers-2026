# A One-Sided McDiarmid-Type Inequality for Heavy Tails via Reverse KL Tensorization (`arXiv:2610.21103`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2610.21103v1` by Haruka Eshima, Amedeo Roberto Esposito, and Andrea Paudice.

## Formalization Notes

**Paper**: *A One-Sided McDiarmid-Type Inequality for Heavy Tails via Reverse KL Tensorization*
by Haruka Eshima, Amedeo Roberto Esposito, and Andrea Paudice (`arXiv:2610.21103v1`).

### 1. Lemma C.2: Missing Integrability and Finite-KL Hypotheses (`main_arxiv.tex`, lines 2337–2351)

- **Source location**: Appendix C, Lemma C.2 (`main_arxiv.tex`, lines 2337–2351 in `arXiv:2610.21103v1`).
- **Note**: Lemma C.2 assumes only that $\mu$ is a probability measure and $f$ is measurable with $\mathbb{E}_\mu[e^f] < \infty$, and then states
  $$\ln \mathbb{E}_\mu[e^f] = \sup_{\nu \ll \mu}\bigl\{\mathbb{E}_\nu[f] - D_{\mathrm{KL}}(\nu \Vert \mu)\bigr\}$$
  with the supremum attained at $d\tilde{\mu} \coloneqq e^f\,d\mu / \mathbb{E}_\mu[e^f]$, and equivalently $\mathbb{E}_\mu[\rho f] - \mathbb{E}_\mu[\rho\ln\rho] \le \ln\mathbb{E}_\mu[e^f]$ for every measurable $\rho \ge 0$ with $\mathbb{E}_\mu[\rho] = 1$. Without additional integrability or finite-divergence assumptions, both differences can take the indeterminate form $+\infty - (+\infty)$, so attainment at $\tilde{\mu}$ and the unguarded expressions fail even in $[-\infty, +\infty]$.
- **Counterexample (`Papers/arxiv_2610_21103/VariationalEntropy.lean`)**: `dvCounterexampleMeasure`, `dvCounterexampleFun`, and `dvCounterexample_refutes_unconditional_DV` construct $\Omega = \mathbb{N}$ with $\mu(\{k\}) = 2^{-(k+1)}$ and $f(k) = (k + 1)\ln 2 - 2\ln(k + 1) + 1 > 0$. Here $\mathbb{E}_\mu[e^f] = e \sum_{k=1}^\infty k^{-2} < \infty$, yet under $\tilde{\mu} = \mu.\mathrm{tilted}\, f$ both $\int f\,d\tilde{\mu} = +\infty$ (`¬ Integrable f ν`) and $D_{\mathrm{KL}}(\tilde{\mu} \Vert \mu) = +\infty$ (`klDiv ν μ = ⊤`), and for the corresponding density $\rho = e^f / \mathbb{E}_\mu[e^f] \ge 0$ with $\mathbb{E}_\mu[\rho] = 1$, both $\int \rho f\,d\mu = +\infty$ and $\int \rho\ln\rho\,d\mu = +\infty$.
- **Formalization**: `VariationalEntropy.lean` adds the minimal integrability and finiteness conditions eliminating $+\infty - (+\infty)$: `Integrable (fun x ↦ ρ x * f x) μ` and `Integrable (fun x ↦ ρ x * Real.log (ρ x)) μ` in `donskerVaradhan_density_le`, `Integrable f ν` and `InformationTheory.klDiv ν μ ≠ ⊤` in `donskerVaradhan_measure_le` and `donskerVaradhan_sSup_eq`, and `Integrable f (μ.tilted f)` in `donskerVaradhan_tilted_attainment`. Whenever $f$ is almost surely bounded above (`∀ᵐ x ∂μ, f x ≤ C`)—the regime used throughout the main reverse KL tensorization proof—both integrability conditions hold automatically (`donskerVaradhan_tilted_attainment_of_ae_le`).

## Source & Attribution

- **Title**: *A One-Sided McDiarmid-Type Inequality for Heavy Tails via Reverse KL Tensorization*
- **Author(s)**: Haruka Eshima, Amedeo Roberto Esposito, Andrea Paudice
- **Copyright**: Copyright © 2026 Haruka Eshima, Amedeo Roberto Esposito, Andrea Paudice (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.21103 (`arXiv:2610.21103v1`); arXiv math.ST (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled mathematical definition, assumption, theorem, proposition, lemma, corollary, and
quantitative remark in `main_arxiv.tex` (`arXiv:2610.21103v1`) is
formalized inside `namespace Papers.arxiv_2610_21103` and proved under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems and zero
open-conjecture or preprint hypotheses. Lemma C.2 requires minimal integrability
and finite-KL hypotheses to exclude $+\infty - (+\infty)$ indeterminacy; this statement discrepancy
and its explicit `ℕ` counterexample are documented in `## Formalization Notes`.
Qualitative literature comparison summaries (Table 1, Remark 3.3, Remark 3.12) contain prose
citations rather than additional mathematical claims beyond the formalized comparisons in Section 3.1,
Remark 3.8, Appendix B.1, and Appendix B.2.

## Module Map

| Module | Summary |
|:--- |:--- |
| `Papers/arxiv_2610_21103.lean` | Umbrella module re-exporting all formalization modules for `arXiv:2610.21103`. |
| `Papers/arxiv_2610_21103/CoordinateGap.lean` | Coordinatewise conditional expectations, `EReal` essential suprema `coordEssSup`, upper gaps `coordGap`, conditional $p$-th moments, uniform bound `mcdiarmidVarianceENN` (Assumption 3.1), hybrid telescoping vectors, almost-sure upper boundedness (Proposition A.1), $L^p$ membership and integrability (Proposition 3.2, part 1), and centered $L^p$ inequality (Remark A.2). |
| `Papers/arxiv_2610_21103/VariationalEntropy.lean` | Conditional-projection Pythagorean KL-entropy identity (Lemma C.1), Donsker–Varadhan variational formula and tilted attainment (Lemma C.2), `ℕ` counterexample to the unguarded statement (`dvCounterexample_refutes_unconditional_DV`), and reverse tilted KL representation. |
| `Papers/arxiv_2610_21103/SubsetProjections.lean` | Coordinate-subset conditional projections `subsetCondProj`, coordinate $\sigma$-algebras `subsetSigmaAlgebra`, subset weights `permPrecedingWeight` and `subsetTiltWeight`, Pascal factorial identity, and permutation-averaging telescoping identities. |
| `Papers/arxiv_2610_21103/ReverseKLTensorization.lean` | Reverse Kullback–Leibler tensorization (Proposition 3.4, Appendix A.2) in divergence, log-MGF, real essential supremum, and mutually-independent random-variable forms. |
| `Papers/arxiv_2610_21103/HeavyTailMcDiarmid.lean` | Scalar bound $e^{-u} \le 1 - u + u^p / p$ (eq. (5)), coordinatewise and global CGF bounds (eq. (6)), Chernoff bound (eq. (7)), and the one-sided heavy-tailed McDiarmid inequality (Theorem 3.1, eqs. (1)–(2)) including `V = 0` constancy, high-probability confidence bounds, tail–confidence equivalence, and pushforward versions for independent random variables. |
| `Papers/arxiv_2610_21103/ParetoSharpness.lean` | Heavy-tailed Pareto sharpness (Proposition 3.2, part 2) on `ProbabilityTheory.paretoMeasure 1 q` and `-ProbabilityTheory.sampleMean`, proving $0 < V < \infty$ with infinite $q$-th moment for all $q > p$, infinite variance at $q = 2$ for $1 < p < 2$, and joint non-vacuity. |
| `Papers/arxiv_2610_21103/EmpiricalMean.lean` | Upper-tail and high-probability concentration for `ProbabilityTheory.sampleMean` under independent non-i.i.d. (Corollary 3.6, eqs. (8)–(9)) and i.i.d. (Remark 3.7) one-sided bounded observations. |
| `Papers/arxiv_2610_21103/MedianOfMeans.lean` | Median-of-means concentration around its own expectation (Corollary 3.9, Remark 3.10) and around the population mean (Lemma A.4, Corollary 3.11, Corollary 3.13) on `ProbabilityTheory.centralSampleMedian`, `ProbabilityTheory.medianOfMeans`, and `InformationTheory.binaryKL`. |
| `Papers/arxiv_2610_21103/UniformRisk.lean` | Uniform population risk bounds over nonempty countable classes of unbounded nonnegative heavy-tailed losses (Corollary 3.14, eq. (16)) using `ProbabilityTheory.empiricalExpectation` and `ProbabilityTheory.populationRademacherComplexity`. |
| `Papers/arxiv_2610_21103/ForwardKLImpossibility.lean` | Herbst integral representation (eq. (4)), forward KL tensorization via `MeasureTheory.Measure.entropy_pi_le`, weaker forward-KL tail bound (Remark 3.5), and explicit two-point counterexample refuting uniform $C_p = (p - 1) / p$ (Proposition B.1). |
| `Papers/arxiv_2610_21103/PolynomialComparison.lean` | Replacement-envelope moment and Markov step sharpness, unconditional optimized polynomial tail bound (eq. (10)), attainment of the minimum over $Q \ge 1$, and strict dominance of the exponential bound (Remark 3.8, Appendix B.2). |

## Source Correspondence Summary

| Source item (`main_arxiv.tex`) | Primary Lean declarations (`Papers.arxiv_2610_21103`) |
|:--- |:--- |
| Assumption 3.1 | `coordEssSup`, `coordGapENN`, `coordGap`, `condGapMomentENN`, `mcdiarmidVarianceENN`, `mcdiarmidVariance` |
| Theorem 3.1 (eqs. (1)–(2)) | `probReal_sub_integral_ge_le_exp`, `measure_sub_integral_ge_le_exp`, `ae_eq_integral_of_mcdiarmidVarianceENN_eq_zero`, `measure_sub_integral_ge_eq_zero_of_mcdiarmidVarianceENN_eq_zero`, `probReal_sub_integral_le_confidence`, `tail_bound_iff_confidence_bound`, `probReal_map_sub_integral_ge_le_exp`, `probReal_map_sub_integral_le_confidence` |
| Proposition 3.2 | `memLp_of_mcdiarmidVarianceENN_lt_top`, `integrable_rpow_abs_of_mcdiarmidVarianceENN_lt_top`, `mcdiarmidVariance_neg_sampleMean_pareto`, `lintegral_rpow_abs_neg_sampleMean_pareto_eq_top`, `not_memLp_neg_sampleMean_pareto`, `pareto_neg_sampleMean_moment_sharpness` |
| Proposition 3.4 | `klDiv_tilted_le_essSup_sum_condTilted`, `ofReal_log_integral_exp_sub_integral_le_essSup`, `log_integral_exp_sub_integral_le_toReal_essSup`, `klDiv_map_tilted_le_essSup`, `ofReal_log_integral_exp_sub_integral_map_le_essSup` |
| Remark 3.5 & Proposition B.1 | `log_integral_exp_sub_integral_eq_herbst`, `toReal_klDiv_tilted_pi_le`, `probReal_sub_integral_ge_le_exp_forwardKL`, `reverseKL_exp_bound_lt_forwardKL_exp_bound`, `twoPointCounterexample_refutes_sharp_forwardKL`, `not_forall_condTilted_klDiv_le_sub_one_div_mul_condGapMoment` |
| Corollary 3.6 & Remark 3.7 (eqs. (8)–(9)) | `probReal_sampleMean_sub_integral_ge_le_exp`, `probReal_sampleMean_sub_integral_le_confidence`, `probReal_map_sampleMean_sub_integral_ge_le_exp`, `probReal_sampleMean_iid_sub_integral_ge_le_exp`, `probReal_sampleMean_iid_sub_integral_le_confidence` |
| Remark 3.8 & Appendix B.2 (eq. (10)) | `integral_replacementEnvelope_rpow_le`, `bernoulli_replacement_moments_sharpness`, `bernoulli_markov_step_sharpness`, `probReal_sampleMean_sub_integral_ge_le_min_iInf_polyTailTerm`, `isLeast_image_Ici_polyTailTerm`, `exp_mean_bound_lt_min_iInf_polyTailTerm` |
| Corollary 3.9 & Remark 3.10 (eqs. (11)–(12)) | `probReal_blockMoM_sub_integral_ge_le_exp`, `probReal_blockMoM_sub_integral_le_confidence`, `probReal_medianOfMeans_sub_integral_ge_le_exp`, `probReal_map_blockMoM_sub_integral_ge_le_exp` |
| Corollary 3.11 (eq. (13)) | `probReal_medianOfMeans_iid_rate`, `probReal_map_medianOfMeans_iid_rate`, `probReal_medianOfMeans_iid_le_confidence`, `probReal_map_medianOfMeans_iid_le_confidence` |
| Corollary 3.13 | `probReal_medianOfMeans_iid_sub_ge_le_choose_mul_pow`, `probReal_medianOfMeans_iid_sub_ge_le_choose_mul_exp`, `probReal_map_medianOfMeans_iid_sub_ge_le_choose_mul_pow`, `probReal_map_medianOfMeans_iid_sub_ge_le_choose_mul_exp` |
| Corollary 3.14 (eq. (16)) | `mcdiarmidVarianceENN_supRiskExcess_le`, `integral_supRiskExcess_le_two_mul_populationRademacherComplexity`, `uniform_risk_bound_confidence`, `probReal_map_uniform_risk_bound_confidence` |
| Proposition A.1 & Remark A.2 (eq. (17)) | `ae_le_const_of_mcdiarmidVarianceENN_lt_top`, `eLpNorm_prod_sub_le_of_mcdiarmid`, `eLpNorm_sub_integral_le_of_mcdiarmid` |
| Lemma A.4 | `probReal_medianOfMeans_iid_sub_ge_le_exp_binaryKL`, `probReal_medianOfMeans_iid_sub_ge_le_sqrt_three_div_two_pow` |
| Lemma C.1 & Lemma C.2 | `klDiv_withDensity_condExp_eq_entropy_sub`, `toReal_klDiv_withDensity_condExp_eq_entropy_sub`, `donskerVaradhan_sSup_eq`, `donskerVaradhan_tilted_attainment` |
