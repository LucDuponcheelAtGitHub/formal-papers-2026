# Formalization of *Subset sums of power values over Galois rings*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Formalization notes for `manuscript.tex` (`arXiv:2610.28837`, Zijie Gu, *Subset sums of power values over Galois rings*):

None.

## Source & Attribution

- **Title**: *Subset sums of power values over Galois rings*
- **Author(s)**: Zijie Gu
- **Copyright**: Copyright © 2026 Zijie Gu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.28837 (`arXiv:2610.28837v1`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, lemmas, propositions, theorems, and remarks of `manuscript.tex` (`arXiv:2610.28837`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no external axioms or conjecture hypotheses.

For a prime $p$, integers $m, f \ge 1$ with $q = p^f$, and an exponent $d \ge 2$ with $p \nmid d$, the Galois ring $R = \mathrm{GR}(p^m, p^{mf})$ is represented canonically as `TruncatedWittVector p m (GaloisField p f)`, the $d$-th power subgroup $H = (\mathbb{F}_q^\times)^d$ uses `Units.nthPowerSubgroup`/`Units.nthPowerFinset`, and additive/multiplicative characters use Mathlib's `AddChar`, `MulChar`, and `gaussSum`.

## Main Results

- **Exact power-value decomposition and character sums (Proposition 1)**: valuation-layer decomposition $P = \bigsqcup_{j=0}^{J} \mu_{jd}(H_{m-jd})$, exact formulas for $N = |P|$, exact layer and twisted character sums $S(\psi)$ and $S_i(\psi)$, and conductor counts.
- **Finite-field estimate and uniform conductor bounds (Lemma 2, Section 4.2)**: multiplicative subgroup detector for $H$, uniform Gauss-sum bound $|\eta_H(\lambda)| \le K_H = \frac{1 + (g-1)\sqrt{q}}{g}$, and uniform conductor bounds $|S_i(\psi)| \le B_{\max\{c(\psi) - v_p(i), 0\}}$.
- **Conductor-grouped error inequality (Theorem 3, Lemma 4)**: exact Fourier inversion and formal power series cycle sieve yielding $\left|N_P(n, b) - q^{-m}\binom{N}{n}\right| \le q^{-m} \sum_{c=1}^{m} (q^c - q^{c-1}) C_c(n)$, uniform size and binomial comparisons, and $\rho_n(q) \le \mathcal{M}_n(q)$.
- **Exact order of the nonnegative majorant (Proposition 5, Remark 6)**: conductor exponent $\beta_r$, pattern gap $\Delta(c, k)$, exact minimum supported gap $\gamma$, uniform two-sided asymptotic order $\mathcal{M}_n(q) \asymp_{m, d, n} q^{-\gamma}$, and dominant-term strictness and asymptotics.
- **Uniform fixed-size rates and positivity (Theorem 7)**: explicit bound $\rho_n(q) \le \mathcal{M}_n(q) \le D_{m, g, n} q^{-\gamma}$ for $q^m \ge 4gn$, universal bound $O_{m, d, n}(q^{1 - n/2})$ for $n \ge 3$ with explicit constant $D_{m, d, n}$, sharper $g = 1$ rates, and explicit all-target positivity criteria.
- **Small-size obstructions and fixed-positive-size classification (Proposition 8, Theorem 9, Remark 10)**: exact target-zero pair count $N_P(2, 0)$ via the two-torsion count $T$, uniform ratio estimate $N_P(2, 0) / (q^{-m} \binom{N}{2}) = g + O_{m, d}(q^{-1})$, complete classification of uniform relative equidistribution for $n = 1$, $n = 2$, and $n \ge 3$, and failure at $n = 2$ along all extension degrees and for even exponents $d$.
- **Length-two specializations and index-one field exact formula (Appendix A & Proposition 11 in Appendix B)**: explicit length-two character sums and error inequality, exact count $N_P(n, b)$ for $m = 1, g = 1$, exact relative error $\rho_n(q)$ attained at $b = 0$, and uniform fixed-size asymptotic expansion.

## Section-to-Module Map

| Source section / result | Module | Key declarations |
|:--- |:--- |:--- |
| Sections 1–3, Prop. 1 (layers & counts), Lemma 4 ($N$, $\binom{N}{n}$) | `Papers/arxiv_2610_28837/GaloisRing.lean` | `GaloisRing`, `mulPowEquiv`, `powerValues_eq_biUnion_layerPowerValues`, `numPowerValues_eq_sum`, `card_conductor_eq`, `choose_numPowerValues_ge` |
| Sections 5–6, 8, Appendix B (formal power series sieve) | `Papers/arxiv_2610_28837/CycleSieve.lean` | `prodOneAddSeries`, `expCycleSeries`, `coeff_prodOneAddSeries_eq_coeff_expCycleSeries`, `coeff_expCycleSeries_eq_sum_cyclePartitions`, `sum_cyclePartitions_two_pow`, `coeff_of_one_add_X_mul_eq` |
| Sections 3–4, Prop. 1 (sums), Lemma 2, Appendix A | `Papers/arxiv_2610_28837/CharacterSums.lean` | `inducedFieldChar`, `sum_layerPowerValues_addChar`, `powerCharSum_eq`, `conductor_mulShift_natCast`, `twistedPowerCharSum_eq`, `indicator_nthPowerFinset_eq_sum_perpMulChars`, `norm_subgroupCharSum_le` |
| Sections 1, 5, 9, Prop. 8, Appendix B Prop. 11 | `Papers/arxiv_2610_28837/SmallSizeExact.lean` | `subsetSumCount_eq_fourier`, `UniformRelEquidistributed`, `not_uniformRelEquidistributed_one`, `subsetSumCount_two_zero`, `twoTorsionCount_eq`, `abs_pairZeroRatio_sub_subgroupIndex_le`, `subsetSumCount_field_index_one`, `uniformRelError_field_index_one`, `abs_uniformRelError_field_index_one_ratio_sub_one_le` |
| Sections 4.2, 5–6, Theorem 3, Lemma 4 ($A_r, B_r$), Appendix A | `Papers/arxiv_2610_28837/ConductorBounds.lean` | `conductorBound`, `norm_twistedPowerCharSum_le_conductorBound`, `conductorCycleCoeff`, `abs_subsetSumCount_sub_mainTerm_le`, `errorMajorant`, `uniformRelError_le_errorMajorant`, `conductorBound_le_rpow` |
| Section 7, Prop. 5 ($\gamma$), Remark 6 (strictness) | `Papers/arxiv_2610_28837/GapAnalysis.lean` | `conductorExponent`, `IsSupportedPattern`, `patternGap`, `minSupportedGap`, `minSupportedGap_le_patternGap`, `exists_patternGap_eq_minSupportedGap`, `patternGap_gt_of_conductor_gt_one`, `patternGap_one_eq_of_binary_field`, `patternGap_one_gt_of_nonsingleton` |
| Section 7, Prop. 5 ($\mathcal{M}_n(q)$ order), Remark 6 (singleton asymptotics) | `Papers/arxiv_2610_28837/MajorantComparison.lean` | `conductorBound_eq_zero_iff_conductorExponent_eq_top`, `conductorBound_bounds`, `errorMajorant_le_explicit`, `errorMajorant_ge_lower`, `errorMajorant_asymp`, `conductor_one_singleton_asymp` |
| Sections 8–9, Theorem 7, Theorem 9, Remark 10 | `Papers/arxiv_2610_28837/RatesAndClassification.lean` | `explicitRateConst`, `uniformRelError_le_explicit`, `uniformRelError_le_universal`, `subsetSumCount_pos_of_explicit_lt_one`, `subsetSumCount_pos_universal`, `fixed_positive_size_classification`, `not_uniformRelEquidistributed_two_all_degrees`, `not_uniformRelEquidistributed_two_of_even`, `witness_universal_positivity_ring`, `witness_equidistributed_two_binary_ring` |
| Top-level import umbrella | `Papers/arxiv_2610_28837.lean` | Re-exports all eight modules above |
