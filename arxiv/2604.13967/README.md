# A Class of Locally Differentially $4$-Uniform Power Functions with Niho Exponents (`arXiv:2604.13967v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of the preprint:

- **Authors**: Haode Yan and Kangquan Li
- **Title**: *A class of locally differentially $4$-uniform power functions with Niho exponents*
- **Preprint**: [`arXiv:2604.13967v1`](https://arxiv.org/abs/2604.13967) (submitted 2026-04-15, updated 2026-04-16)

All definitions, lemmas, theorems, remark evaluations, and numerical examples from the compiled TeX source (`locally4.tex`) are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2604_13967`, reusing the canonical differential-uniformity definitions (`Function.diffTableCount`, `Function.differentialUniformity`, `Function.IsDiffUniform`, `Function.IsAPN`) from `PaperLib.FieldTheory.Finite.DifferentialUniformity` and the binary Kloosterman extension identity from `PaperLib.NumberTheory.Kloosterman.WeilBound.ExtensionIdentity`.

## Source & Attribution

- **Title**: *A class of locally differentially $4$-uniform power functions with Niho exponents*
- **Authors**: Haode Yan (School of Science, Harbin Institute of Technology, Shenzhen) and Kangquan Li (College of Science, National University of Defense Technology, Changsha)
- **Copyright / Public-Domain Dedication**: Dedicated to the public domain by the authors under the CC0 1.0 Universal Public Domain Dedication (`2026`, Haode Yan and Kangquan Li).
- **Source**: <https://arxiv.org/abs/2604.13967> (`arXiv:2604.13967v1`)
- **Source Paper License**: Creative Commons CC0 1.0 Universal Public Domain Dedication (<https://creativecommons.org/publicdomain/zero/1.0/>; full legal code at <https://creativecommons.org/publicdomain/zero/1.0/legalcode>)
- **Disclaimer of Warranties**: Pursuant to Section 4(b) of the CC0 1.0 Universal legal code, the source work is provided "as-is", without representations or warranties of any kind.
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2604_13967/` and `Papers/arxiv_2604_13967.lean`, together with this `README.md`, constitute an AI-generated formalization adapted from `arXiv:2604.13967v1`. No endorsement by, or affiliation with, the original authors is implied.

## Formalization Notes

None.

## Mathematical Scope & Architecture

Over the finite field $\mathbb{F}_{q^2}$ of characteristic $2$ with $q = 2^m$, the paper studies the Niho power function
$$F(x) = x^d, \qquad d = 3q - 2,$$
establishing its local differential $4$-uniformity, its differential uniformity $\Delta_F = q$ for even $m$, and its complete differential spectrum $\mathrm{DS}_F = [\omega_0, \omega_2, \omega_4, \omega_q]$ for even $m \ge 4$ (together with the $m = 2$ case in Remark 1 and the $m = 4, 6, 8$ evaluations in Examples 1–3).

### Section-to-Module Mapping

| Paper section & source items | Lean 4 module | Main formalized results |
| :--- | :--- | :--- |
| **Section 1** (Introduction: canonical DDT $\delta_F(a,b)$ & uniformity $\Delta_F$, Definition 1 `\label{def1}`, Eq. `\label{omegaiomega}`, Lemma 1 `\label{i2omega}`, Definition 2, Niho exponent $d = 3q - 2$) | `Papers/arxiv_2604_13967/Defs.lean` | `IsPN`, `not_isPN_of_charTwo`, `diffTableCount_power_eq`, `differentialUniformity_power_eq_sup`, `spectrumOmega`, `diffSpectrum`, `sum_spectrumOmega`, `sum_mul_spectrumOmega`, `systemN4`, `sum_sq_mul_spectrumOmega`, `IsLocallyAPN`, `IsLocallyDiff4Uniform`, `fqFinset`, `fqUnitsFinset`, `unitCircleFinset`, `nihoExponent`, `nihoPowerFun` |
| **Section 2.1** (Lemmas on unit circle $U_{q+1}$: Lemma 2 `\label{xyz}` polar decomposition $\mathbb{F}_{q^2}^* = \mathbb{F}_q^* \cdot U_{q+1}$, Lemma 3 `\label{usum}` sum of four unit-circle elements) | `Papers/arxiv_2604_13967/Trinomial.lean` | `polarY`, `polarZ`, `existsUnique_mul_mem_fqUnits_unitCircle`, `eq_or_eq_of_mem_unitCircleFinset_of_add_eq`, `add_four_ne_zero_of_mem_unitCircleFinset`, `lemma3_sum_four_distinct_unitCircle_ne_zero` |
| **Section 2.2** (Value distribution of $f(x) = x^2 + x^{1-q} + x^{2-q}$: Theorem 1 `\label{image}`) | `Papers/arxiv_2604_13967/Trinomial.lean` | `trinomialF`, `trinomialPreimage`, `card_trinomialPreimage_zero`, `card_trinomialPreimage_one`, `card_trinomialPreimage_le_two`, `theorem1_trinomialPreimage`, `card_filter_ne_zero_trinomialF_sq_eq_le_two` |
| **Section 2.3** (Carlitz Kloosterman sum sequence $\tau_m$, Eq. `\label{taum}`, Table 2 `\label{tab:valuesoflambda}`) | `Papers/arxiv_2604_13967/CharSum.lean` | `tauSeq`, `tauSeq_rec`, `tauSeq_table2`, `tauIntSeq`, `eight_dvd_tauIntSeq_sub_one_of_even`, `tauSeq_eq_pow_add_pow`, `tauSeq_eq_sum_choose`, `abs_tauSeq_le_two`, `abs_tauSeq_lt_two_pow`, `stdAddChar₂`, `kloostermanSum_eq_neg_two_pow_mul_tauSeq`, `kloostermanSum_fq_sq_eq_neg_q_mul_tauSeq`, `kloostermanSum_fq_sq_eq_q_mul_tauSeq_add_two` |
| **Section 2.3 & Section 3** (Theorem 2 `\label{delta1}`, Theorem 3 `\label{deltab}`, Lemma 4 `\label{xiaeqn}` $n_3$ count, Lemma 5 `\label{N4}` zero-component decomposition) | `Papers/arxiv_2604_13967/UniformityBound.lean` | `nihoDiff`, `even_diffTableCount_nihoPowerFun_one`, `spectrumOmega_nihoPowerFun_eq_zero_of_odd`, `diffTableCount_nihoPowerFun_one_one`, `diffTableCount_nihoPowerFun_one_one_of_odd`, `nihoDiff_eq_trinomialF_sq_of_notMem_fqFinset`, `diffTableCount_nihoPowerFun_one_le_four`, `isLocallyDiff4Uniform_nihoPowerFun`, `differentialUniformity_nihoPowerFun`, `systemNr`, `systemN3`, `systemN4Units`, `systemN3_niho_of_even`, `systemN3_niho_of_odd`, `systemN4_eq_add_systemN3_add_systemN4Units`, `sameDiffPairs`, `systemN4_niho_eq_add_mul_sameDiffPairs` |
| **Section 2.3** (Quadratic character sums, Artin–Schreier fibers, off-diagonal $\xi$-parameterization, norm-trace reduction, Lemma 4 `\label{xiaeqn}` $n_4$ count, Lemma 5 `\label{N4}` $N_4$ count) | `Papers/arxiv_2604_13967/QuadricCharSum.lean`, `Papers/arxiv_2604_13967/FiberPairCount.lean`, `Papers/arxiv_2604_13967/OffDiagNormTrace.lean`, `Papers/arxiv_2604_13967/OffDiagCharSum.lean`, `Papers/arxiv_2604_13967/EquationSystem.lean` | `card_filter_sq_add_self_eq`, `kloostermanEq`, `fqSubfield`, `quadricCharSum`, `quadricCharSum_eq_of_even`, `quadricCharSum_eq_of_odd`, `offDiagXiFinset`, `card_filter_notMem_fqFinset_wMap_eq`, `sameDiffPairs_eq_offDiagXiFinset_charSum`, `sameDiffPairs_eq_of_even`, `sameDiffPairs_eq_of_odd`, `systemN4_niho_of_even`, `systemN4_niho_of_odd`, `systemN4Units_niho_of_even`, `systemN4Units_niho_of_odd`, `lemma4_systemN3_and_systemN4Units`, `lemma5_systemN4` |
| **Section 3** (Main Theorem 4 `\label{DS}`, Remark 1, Examples 1–3, concrete `GaloisField` instantiations) | `Papers/arxiv_2604_13967/DifferentialSpectrum.lean` | `spectrumOmega_nihoPowerFun_q`, `spectrumOmega_nihoPowerFun_zero`, `spectrumOmega_nihoPowerFun_two`, `spectrumOmega_nihoPowerFun_four`, `spectrumOmega_nihoPowerFun_eq_zero_of_notMem`, `diffSpectrum_nihoPowerFun`, `exists_diffTableCount_nihoPowerFun_eq_four`, `theorem4_differentialSpectrum`, `remark1_differentialSpectrum_m2`, `example1_differentialSpectrum_m4`, `example2_differentialSpectrum_m6`, `example3_differentialSpectrum_m8`, `galoisField_theorem4_differentialSpectrum` |
