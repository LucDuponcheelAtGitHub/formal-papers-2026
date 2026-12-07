# Prescribed Beurling Densities in Spectral Eigen-Subspaces

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Zheng-Yi Lu, *"Prescribed Beurling densities in spectral
eigen-subspaces"* (`arXiv:2610.26146v1`, source file `Beurling-density-260921.tex`), using standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

- [`Papers/arxiv_2610_26146.lean`](Papers/arxiv_2610_26146/): root export module re-exporting all
  twelve component modules.
- [`Fourier1D.lean`](Papers/arxiv_2610_26146/Fourier1D.lean): one-dimensional Fourier transforms (`fourierTransform`),
  orthogonality via `(Λ - Λ) \ {0} ⊆ zeroSet (fourierTransform μ)` (`(2.2)`), Parseval-sum
  spectrality characterization (`isSpectrum_iff_parsevalSum_eq_one`), countability of spectra of
  probability measures, and negation/translation invariance of spectra.
- [`SelfSimilarMeasure.lean`](Papers/arxiv_2610_26146/SelfSimilarMeasure.lean): one-dimensional equal-weight self-similar
  measures $\mu_{q,D}$ (`(1.1)`), partial convolutions $\mu_n$, digit masks $m_D$, infinite-product
  Fourier formula (`(2.1)`), uniform continuity of $\widehat{\mu}$ and $\widehat{\mu_{q,D}}$
  (Lemma 2.2), and limiting spectrality for nested partial-convolution spectra (Theorem 2.3).
- [`HadamardTriple1D.lean`](Papers/arxiv_2610_26146/HadamardTriple1D.lean): one-dimensional Hadamard triples $(q, D, L)$
  (Definition 1.1), integer Hadamard multiplier sets $\mathcal{T}$ (`(1.2)`), 4-way TFAE
  characterization and finite-stage spectrality for $\mu_n$ (Lemma 2.1), plus concrete
  instantiations on $(4, \{0, 2\}, \{0, 1\})$ and $(2, \{0, 1\}, \{0, 1\})$.
- [`BeurlingDensity.lean`](Papers/arxiv_2610_26146/BeurlingDensity.lean): open interval ball counting `maxBallCount`,
  upper $s$-Beurling density `upperBeurlingDensity` in `[0, ∞]`, Beurling dimension
  `beurlingDim`, similarity dimension $r_0 = \log m / \log q$, $b$-lacunary density vanishing
  (Lemma 3.5), digit words `DigitWord m n`, radix evaluation `wordEval`, increasing and
  prefix-closed word sequences (Definition 3.1), and digit-truncation closure.
- [`WordCounting.lean`](Papers/arxiv_2610_26146/WordCounting.lean): finite-scale localization of $M_{\Lambda(\mathcal{J})}(h)$
  (Lemma 4.1, Remark 4.2), polynomial bounds and $1 \le D_{r_0}^+(\Gamma) < \infty$ (Lemma 4.2),
  and two-sided block-sum interval-count estimates (Lemma 4.3).
- [`FourierSelection.lean`](Papers/arxiv_2610_26146/FourierSelection.lean): positive multipliers $\mathcal{T}_+$,
  recurrent enumerations (Definition 2.1), uniform two-translation Fourier selection on $[0, t]$
  (Lemma 2.4), perturbation-stable translation selection $\eta_t$ (Lemma 2.5), normalized
  frequency digit sets $L' \subseteq \{0, \dots, q - 2\}$ (Lemma 3.1), and stage-frequency
  Fourier bounds for $\psi_n^{(t)}(J, i)$ (Lemma 3.2).
- [`DigitTruncClosure.lean`](Papers/arxiv_2610_26146/DigitTruncClosure.lean): digit-truncation closure `digitTruncClosure`,
  prefix selection `smallestDigitFinset`, small-interval counting bounds, and asymptotic helpers
  for finite-stage calibration.
- [`FiniteStageCalibration.lean`](Papers/arxiv_2610_26146/FiniteStageCalibration.lean): finite-stage calibration
  (`eventually_finite_stage_calibration`, `exists_finite_stage_calibration`, Lemma 4.4).
- [`RecursiveCarry.lean`](Papers/arxiv_2610_26146/RecursiveCarry.lean): recursive carry frequencies `recursiveCarryFreq`
  and `recursiveCarryFreqSet`, nestedness $\Lambda_k \subseteq \Lambda_{k+1}$, and spectrality of
  $t\Lambda_k$ for $\mu_{m_k}$ (Lemma 3.3).
- [`SpectralExtension.lean`](Papers/arxiv_2610_26146/SpectralExtension.lean): single-stage (`spectralStageStep`) and
  recursive binary-tree spectral extension (`recursive_spectral_extension`) constructing
  continuum-many $q$-lacunary-extended spectra $\Lambda(I) = \Lambda(\mathcal{J}) \cup E(I)$
  (Theorem 3.4).
- [`DensityRealization.lean`](Papers/arxiv_2610_26146/DensityRealization.lean): logarithmic Beurling dimension criterion
  (Lemma 4.5 / `\label{thm4.6}`), calibrated stage sequences `IsCalibratedStageSeq` and
  prescribed-density word construction (Theorem 4.6 / `\label{thm4.7}`), and invariance of
  $D_u^+$ and $\dim_{\mathrm{Be}}$ under $b$-lacunary unions.
- [`MainTheorem.lean`](Papers/arxiv_2610_26146/MainTheorem.lean): spectral eigen-subspaces $V(\mu, \mathcal{A})$,
  $V^{(s)}(\mu, \mathcal{A})$, and $V^{(s)}_\zeta(\mu, \mathcal{A})$ (`(1.3)`), countability of
  individual spectra (Remark 4.7), the main continuum-cardinality theorem (Theorem 1.1),
  nonnegative-integer zero-minimum refinement, quarter-Cantor instantiation on
  $(4, \{0, 2\}, \{0, 1\})$, and necessity of $m < q$ on $(2, \{0, 1\}, \{0, 1\})$.

## Paper-to-Lean Correspondence

| Paper Reference | Description | Lean 4 Declaration(s) in `Papers.arxiv_2610_26146` |
|:--- |:--- |:--- |
| `(1.1)` / `(2.1)` | Self-similar measure $\mu_{q,D}$ and infinite product | `selfSimilarMeasure`, `selfSimilarPartialMeasure`, `digitMask` |
| `Definition 1.1` (`\label{de1.1}`) | One-dimensional Hadamard triple $(q, D, L)$ | `IsHadamardTriple1D` |
| `(1.2)` | Integer Hadamard multiplier set $\mathcal{T}$ | `hadamardMultipliers`, `intMultipliersReal` |
| `(1.3)` | Spectral eigen-subspaces $V, V^{(s)}, V^{(s)}_\zeta$ | `spectralEigenSubspace`, `spectralEigenSubspaceDim`, `spectralEigenSubspaceDensity` |
| `Theorem 1.1` (`\label{thm1.1}`) | $\#V^{(s)}_\zeta(\mu_{q,D}, \mathcal{T}) = 2^{\aleph_0}$ in $\mathbb{Z}_{\ge 0}$ with $0 \in \Lambda$ | `exists_continuum_family_spectralEigenSubspaceDensity`, `card_spectralEigenSubspaceDensity_eq_continuum`, `card_spectralEigenSubspaceDensity_nat_zero_eq_continuum` |
| `(2.2)` | Orthogonality via $(\Lambda - \Lambda)\setminus\{0\} \subseteq \mathcal{Z}(\widehat{\mu})$ | `isOrthogonalSpectrum_iff_sub_subset_zeroSet`, `isSpectrum_iff_parsevalSum_eq_one` |
| `Lemma 2.1` (`\label{thm2.1}`) | 4-way Hadamard TFAE and finite-stage spectrality for $\mu_n$ | `isHadamardTriple1D_tfae`, `isSpectrum_selfSimilarPartialMeasure_digitSumFinset`, `isSpectrum_selfSimilarPartialMeasure_intScale_digitSumFinset` |
| `Lemma 2.2` (`\label{thm2.2}`) | Uniform continuity of $\widehat{\mu}$ and $\widehat{\mu_{q,D}}$ | `uniformContinuous_fourierTransform_of_isCompact_support`, `uniformContinuous_fourierTransform_selfSimilarMeasure` |
| `Theorem 2.3` (`\label{thm2.3}`) | Limiting spectrality under uniform positive tail Fourier lower bound | `isSpectrum_selfSimilarMeasure_iUnion`, `isSpectrum_selfSimilarMeasure_iUnion_of_iInf_pos` |
| `Lemma 2.4` (`\label{thm2.4}`) | Uniform two-translation lower bound on $[0, t]$ | `exists_two_translations_fourierTransform_ge` |
| `Definition 2.1` (`\label{de2.1}`) | Recurrent enumeration of $\mathcal{T}_+$ | `hadamardMultipliersPos`, `IsRecurrentEnumeration`, `exists_recurrentEnumeration_hadamardMultipliersPos` |
| `Lemma 2.5` (`\label{thm2.5}`) | Perturbation-stable translation selection $\eta_t$ | `exists_perturbed_translation_selection` |
| `Lemma 3.1` (`\label{thm3.1}`) | Normalized digit set $L' \subseteq \{0, \dots, q - 2\}$ | `exists_normalized_hadamardTriple1D`, `exists_normalizedDigitMap_of_isHadamardTriple1D` |
| `(3.1)` / `Lemma 3.2` (`\label{thm3.2}`) | Stage frequencies $\psi_n^{(t)}(J, i)$ and power-shift lower bound | `psiFreq`, `psiFreq_mod_pow`, `norm_fourierTransform_psiFreq_ge`, `psiFreq_zero_of_le_delta`, `exists_pow_shift_fourierTransform_ge_sq` |
| `Definition 3.1` (`\label{de3.1}`) | Increasing and prefix-closed digit word sequences | `IsIncreasingWordSeq`, `IsPrefixClosedWordSeq`, `wordSpectrum` |
| `Lemma 3.3` (`\label{thm3.3}`) | Recursive carry frequencies $\lambda_k$ and spectrality of $t\Lambda_k$ | `recursiveCarryFreq`, `recursiveCarryFreqSet`, `recursiveCarryFreqSet_subset_succ`, `isSpectrum_intScale_recursiveCarryFreqSet` |
| `Theorem 3.4` (`\label{thm3.4}`) | Recursive binary-tree spectral extension | `spectralStageStep`, `recursive_spectral_extension` |
| `Lemma 3.5` (`\label{thm3.5}`) | $O(1 + \log h)$ bound and $D_u^+(E) = 0$ for $b$-lacunary $E$ | `exists_maxBallCount_le_one_add_log_of_isLacunary`, `upperBeurlingDensity_eq_zero_of_isLacunary`, `upperBeurlingDensity_insert_zero_eq_zero_of_isLacunary` |
| `Lemma 4.1` (`\label{thm4.1}`) / `Remark 4.2` | Finite-scale localization of $M_{\Lambda(\mathcal{J})}(h)$ and $M_\Gamma(h)$ | `maxBallCount_wordSpectrum_eq`, `maxBallCount_fullDigitSet_eq` |
| `Lemma 4.2` (`\label{thm4.2}`) | $M_\Gamma(h) \le C h^{r_0}$ and $1 \le D_{r_0}^+(\Gamma) < \infty$ | `exists_maxBallCount_fullDigitSet_le`, `one_le_upperBeurlingDensity_fullDigitSet`, `upperBeurlingDensity_fullDigitSet_lt_top`, `eventually_maxBallCount_fullDigitSet_div_le` |
| `Lemma 4.3` (`\label{thm4.3}`) | Two-sided block-sum interval-count estimate | `card_blockSum_inter_interval_sub_le` |
| `Lemma 4.4` (`\label{thm4.4}`) | Finite-stage density calibration | `eventually_finite_stage_calibration`, `exists_finite_stage_calibration` |
| `Lemma 4.5` (`\label{thm4.6}`) | Logarithmic Beurling dimension criterion | `beurlingDim_eq_of_le_mul_log`, `beurlingDim_eq_of_le_mul_log_frequently` |
| `Theorem 4.6` (`\label{thm4.7}`) | Prescribed-density word construction | `exists_wordSpectrum_prescribed_density`, `IsCalibratedStageSeq.beurlingDim_eq`, `IsCalibratedStageSeq.upperBeurlingDensity_eq` |
| `Remark 4.7` (`\label{re4.7}`) | Countability of every spectrum in $V^{(s)}_\zeta$ | `countable_of_mem_spectralEigenSubspace`, `countable_of_mem_spectralEigenSubspaceDensity` |

## Source & Attribution

- **Title**: *Prescribed Beurling densities in spectral eigen-subspaces*
- **Author**: Zheng-Yi Lu
- **Source**: `arXiv:2610.26146v1` (<https://arxiv.org/abs/2610.26146v1>)
- **Source License**: Public domain dedication under CC0 1.0 Universal
  (<https://creativecommons.org/publicdomain/zero/1.0/>; legal code at
  <https://creativecommons.org/publicdomain/zero/1.0/legalcode>).
- **Formalization Authors & License**: Formalized in Lean 4 by Google DeepMind; the Lean 4
  formalization code is licensed under Apache-2.0 (see `formalization.yaml`).
- **Warranty disclaimer**: Provided as-is without warranties of any kind (see CC0 1.0 Section 4).
- **Adaptation & non-endorsement notice**: Adapted from the source preprint into an AI-generated
  Lean 4 formalization. No endorsement by the original author is implied.
