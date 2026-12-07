# TV over Bernoulli Products: The Small Parameter Regime

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ariel Avital, Aryeh Kontorovich, and George Salafatinos, *"TV over Bernoulli products: the small parameter regime"* (`arXiv:2602.21828v1`).

## Source & Attribution

- **Title**: *TV over Bernoulli products: the small parameter regime*
- **Author(s)**: Ariel Avital, Aryeh Kontorovich, George Salafatinos
- **Copyright**: Copyright © 2026 Ariel Avital, Aryeh Kontorovich, George Salafatinos (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.21828 (`arXiv:2602.21828v1`); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate lemmas, propositions, theorems, corollaries, and remark bounds in `arxiv.tex` (`arXiv:2602.21828v1`, Sections 1–4 and Appendix A) are formalized unconditionally in Lean 4, isolated inside `namespace Papers.arxiv_2602_21828` and re-exported through `Papers/arxiv_2602_21828.lean`.

## Module Overview

- `Papers/arxiv_2602_21828/TinyRegime.lean`:
  Product Bernoulli atom masses $P_S(y)$, leave-one-out zero masses $P_{-i}(y)$, signed and absolute Hamming-slice discrepancies $\delta_S(p, q)$ and $\Delta_k(p, q)$, the slice decomposition $2\,\mathrm{TV}(\mathrm{Ber}(p), \mathrm{Ber}(q)) = \sum_{k=0}^n \Delta_k(p, q)$, the global $\ell_1$ upper bound $\mathrm{TV}(\mathrm{Ber}(p), \mathrm{Ber}(q)) \le \|p - q\|_1$, and the tiny-regime ($\pvec, \qvec \in [0, 1/n^2]^n$) lower bound $\frac{1}{4}\,\|p - q\|_1 \le \mathrm{TV}(\mathrm{Ber}(p), \mathrm{Ber}(q))$ (Sections 1–3).
- `Papers/arxiv_2602_21828/LowSliceBounds.lean`:
  Small-regime threshold $\lambda_n = 1/(2n)$, maximal odds bound $\beta_n = 1/(2n - 1)$, $\ell_1$ control constant $K(n) = (2n - 1) / (n(1 - \lambda_n)^{n-1})$, the $0$-slice bound $\Delta_0 \le (2 - 1/n)\Delta_1$ via the Fundamental Theorem of Calculus, the $2$-slice bound $\Delta_2 \le \frac{3(n-1)}{2(2n-1)}\Delta_1$ via odds coordinates, and the $\ell_1$ control bound $\|p - q\|_1 \le K(n)\Delta_1$ via the Mean Value Theorem (Section 4, Theorems 4.1–4.2 and Lemma 4.3).
- `Papers/arxiv_2602_21828/PoissonBinomialExtremum.lean`:
  Elementary symmetric sum inequalities for odds coordinates, unimodal decay and coordinatewise monotonicity of Poisson–binomial singleton masses under $\sum_i r_i / (1 - r_i) \le 1$, the binomial extremal bound $\mathbb{P}[X = m] \le \binom{N}{m}\lambda^m(1 - \lambda)^{N - m}$ for $r_i \le \lambda \le 1/(N + 1)$, the recursive slice bound coefficients $B_k(n)$, their closed form for $2 \le k \le n$, and the exact identity $\sum_{k=2}^n B_k(n) = (n - 1)/n$ (Section 4, Lemma 4.4, Lemma 4.7, and Theorem 4.8).
- `Papers/arxiv_2602_21828/SmallRegime.lean`:
  Recursive slice inequality for $\Delta_k(p, q)$, universal domination $\Delta_k(p, q) \le B_k(n)\Delta_1(p, q)$, tail-slice bound $\sum_{k=2}^n \Delta_k(p, q) \le \frac{n-1}{n}\Delta_1(p, q)$, and the small-regime ($\pvec, \qvec \in [0, 1/(2n)]^n$, $n \ge 2$) characterization $\frac{1}{2}\Delta_1(p, q) \le \mathrm{TV}(\mathrm{Ber}(p), \mathrm{Ber}(q)) \le (2 - 1/n)\Delta_1(p, q)$ (Section 4, Lemma 4.5, Corollary 4.6, Theorem 4.9, and Section 1, Theorem 1.2).
- `Papers/arxiv_2602_21828/QuasiSymmetric.lean`:
  Quasi-symmetric scalar and coordinatewise parameter pairs straddling $1/2$, the finite-space Bhattacharyya–Hellinger upper bound, multiplicative tensorization of Bhattacharyya affinity across Bernoulli coordinates, the scalar affinity bound $1 - b(p, q)^2 \le 2(p - q)^2$, the Euclidean bound $\mathrm{TV}(\mathrm{Ber}(p), \mathrm{Ber}(q)) \le \sqrt{2}\,\|p - q\|_2$, the two-coordinate lower bound $3 / \sqrt{8}$ on the optimal universal constant, and tiny-regime counterexamples showing no dimension-free $\ell_2$ bound holds without quasi-symmetry (Appendix A, Definition A.1, Theorem A.2, Remark, and Lemmas A.3–A.5).

## Source-to-Lean Correspondence

| Paper Reference (`arxiv.tex`) | Lean Declaration (`Papers.arxiv_2602_21828.*`) | Module |
|:--- |:--- |:--- |
| Eq. `(1.1)` (`\eqref{eq:tv-delta}`) | `two_mul_probTvDist_bernoulliProdMeasure_eq_sum_sliceDiscrepancy`, `probTvDist_bernoulliProdMeasure_eq_half_sum_sliceDiscrepancy` | `TinyRegime` |
| Theorem 1.1 | `probTvDist_bernoulliProdMeasure_tiny_bounds`, `probTvDist_bernoulliProdMeasure_tiny_bounds_sum` | `TinyRegime` |
| Theorem 1.2 | `probTvDist_bernoulliProdMeasure_small_bounds`, `probTvDist_bernoulliProdMeasure_small_bounds_sum` | `SmallRegime` |
| Eq. `(2.1)` (`\eqref{eq:PS_def}`) | `atomMass`, `atomMass_empty`, `bernoulliProdMeasure_real_singleton_atomConfig`, `coe_poissonBinomialWeight_eq_atomMass` | `TinyRegime` |
| Definition 2.1 | `atomDiscrepancy`, `sliceDiscrepancy` | `TinyRegime` |
| Lemma 3.1 | `three_quarters_le_leaveOneOutZeroMass` | `TinyRegime` |
| Lemma 3.2 | `abs_leaveOneOutZeroMass_sub_le` | `TinyRegime` |
| Theorem 4.1 | `sliceDiscrepancy_zero_le_div_mul_of_small`, `sliceDiscrepancy_zero_le_of_small` | `LowSliceBounds` |
| Theorem 4.2 | `sliceDiscrepancy_two_le_of_small` | `LowSliceBounds` |
| Lemma 4.3 | `l1ControlFactor`, `sum_abs_le_l1ControlFactor_mul_sliceDiscrepancy_one`, `norm_toLp_one_sub_le_l1ControlFactor_mul_sliceDiscrepancy_one`, `eq_of_sliceDiscrepancy_one_eq_zero` | `LowSliceBounds` |
| Lemma 4.4 | `poissonBinomialMeasure_real_singleton_mono_update`, `poissonBinomialMeasure_real_singleton_mono_of_le`, `poissonBinomialMeasure_real_singleton_le_binomial`, `prob_sum_bernoulli_eq_mono_update`, `prob_sum_bernoulli_eq_mono_of_le`, `prob_sum_bernoulli_eq_le_of_le` | `PoissonBinomialExtremum` |
| Lemma 4.5 | `eq_and_sliceDiscrepancy_eq_zero_of_sliceDiscrepancy_one_eq_zero`, `sliceDiscrepancy_le_of_small`, `sliceDiscrepancy_div_sliceDiscrepancy_one_le_of_small` | `SmallRegime` |
| Corollary 4.6 | `sliceDiscrepancy_le_sliceBoundCoeff_mul_of_small` | `SmallRegime` |
| Lemma 4.7 | `sliceBoundCoeff`, `sliceBoundCoeff_eq_closed_form` | `PoissonBinomialExtremum` |
| Theorem 4.8 | `sum_sliceBoundCoeff` | `PoissonBinomialExtremum` |
| Theorem 4.9 | `sum_sliceDiscrepancy_two_le_of_small` | `SmallRegime` |
| Definition A.1 | `IsQuasiSymmetricScalar`, `IsQuasiSymmetric` | `QuasiSymmetric` |
| Theorem A.2 | `probTvDist_bernoulliProdMeasure_le_sqrt_two_mul_l2`, `probTvDist_bernoulliProdMeasure_le_sqrt_two_mul_sqrt_sum` | `QuasiSymmetric` |
| Remark after Theorem A.2 | `quasiSymmetric_constant_lower_bound_fin2`, `three_div_sqrt_eight_le_of_quasiSymmetric_l2_bound`, `probTvDist_gt_sqrt_two_mul_l2_of_tiny_regime`, `exists_not_isQuasiSymmetric_probTvDist_gt_mul_l2` | `QuasiSymmetric` |
| Lemma A.3 | `probTvDist_le_sqrt_one_sub_sq_sum_sqrt` | `QuasiSymmetric` |
| Lemma A.4 | `sum_sqrt_bernoulliProdMeasure_eq_prod`, `sum_sqrt_bernoulliProdMeasure_eq_prod_bernoulliAffinity` | `QuasiSymmetric` |
| Lemma A.5 | `bernoulliAffinity`, `one_sub_sq_bernoulliAffinity_eq`, `one_sub_sq_bernoulliAffinity_eq_div`, `one_sub_sq_bernoulliAffinity_le`, `IsQuasiSymmetricScalar.one_sub_sq_bernoulliAffinity_le` | `QuasiSymmetric` |
