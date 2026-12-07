# Spectrality of Factors of Product Spectral Measures

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mihail N. Kolountzakis, Chun-Kit Lai, Kailing Lai, and Jinjun Li, *"Spectrality of factors of product spectral measures"* (`arXiv:2607.01500`, `factor.tex`), under standard Lean axioms.

## Source & Attribution

- **Title**: *Spectrality of factors of product spectral measures*
- **Author(s)**: Mihail N. Kolountzakis, Chun-Kit Lai, Kailing Lai, Jinjun Li
- **Copyright**: Copyright © 2026 Mihail N. Kolountzakis, Chun-Kit Lai, Kailing Lai, Jinjun Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.01500v1 (`arXiv:2607.01500v1`); arXiv math.CA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All theorems, propositions, lemmas, corollaries, and examples from `factor.tex` are formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Foundations & Jorgensen–Pedersen Criterion (§1.1, §1.3, §1.4, Theorem 1.6)**: Fourier zero sets (`fourierZeroSet`), orthogonal exponential families (`IsExpOrthogonalSet`), spectra (`IsSpectrumOf`) and finite spectral measures (`IsFiniteSpectralMeasure`), bridges to normalized `MeasureTheory.IsSpectralPair` and `MeasureTheory.IsSpectralSet`, Bessel and Parseval spectral-sum criteria, entire holomorphic extension on $\mathbb{C}^d$ of $Q(\xi) = \sum_{\lambda \in \Lambda} |\widehat{\mu}(\xi + \lambda)|^2$ for compactly supported finite Borel measures, and product measures on $\mathbb{R}^{n+m}$.
- **Subgroup Zero-Set Containment (§1.3, §2, Theorem 1.2, Corollaries 1.3–1.4, Lemmas 2.1, 2.2, 2.4, Proposition 2.3)**: Three-way symmetric spectrum translation (`isSpectrumOf_union_translate_of_isExpOrthogonalSet`), piecewise local translations $\phi_t$ (`phiMap`, `isSpectrumOf_image_phiMap`), fiber spectrum decomposition (`isSpectrumOf_fiber_and_factor_of_subset_prodSet`), subgroup compression $\Lambda' \subseteq \Gamma \times \mathbb{R}^m$ (`exists_spectrum_subset_prodSet_addSubgroup`), factor spectrality when $\mathcal{Z}(\widehat{\mu}) \cup \{0\} = \Gamma$ (`isFiniteSpectralMeasure_and_isSpectrumOf_of_fourierZeroSet_union_zero_eq`), iterated products (`isFiniteSpectralMeasure_right_of_iteratedProdMeasure`), and the unit-cube product equivalence (`isFiniteSpectralMeasure_prodMeasure_restrict_unitCube_iff`, `isSpectralSet_prodSet_unitCube_iff`).
- **Complementary Pairs & Unions of Intervals (§1.5, §3, Theorem 1.5, Lemmas 3.1–3.2)**: Integer complementary pairs (`IsComplementaryPair`), C. Long's 1967 mixed-radix characterization (`LongDecomposition`, `exists_longDecomposition_of_isComplementaryPair`), Fourier zero partition of $\frac{1}{N}\mathbb{O}_N$ (`fourierZeroSet_intDiracMeasure_complementaryPair_partition`), explicit finite spectra $\Lambda_A, \Lambda_B \subseteq \frac{1}{N}\mathbb{Z}$, direct-sum completeness for packing convolutions (`isSpectrumOf_convFinsetDirac_add`), and product spectrality for $A + [0, 1]$ (`isFiniteSpectralMeasure_right_of_prodMeasure_restrict_intAddUnitCubeSet`, `isFiniteSpectralMeasure_prodMeasure_restrict_intAddUnitCubeSet_iff`, `isSpectralSet_prodSet_intAddUnitCubeSet_iff`, and the two-interval example $A = \{0, 2\}, B = \{0, 1\}$).
- **Examples & Failure of Weak Convergence (§4, §4.1, Examples 4.1–4.4)**: Parallelepiped products (`isFiniteSpectralMeasure_prodMeasure_restrict_parallelepiped_iff`), the three-interval fundamental domain $[0, \frac{1}{3}] \cup [\frac{5}{3}, 2] \cup [\frac{7}{3}, \frac{8}{3}]$ (`isFiniteSpectralMeasure_prodMeasure_restrict_threeIntervalSet_iff`), the rank-one lattice Fourier zero measure failing spectrality (`rankOneZeroMeasure`, `not_isFiniteSpectralMeasure_prodMeasure_rankOneZeroMeasure`), weak convergence of discrete sets (`WeaklyConvergesTo`), sparse line spectra on the 2D unit segment (`unitSegmentMeasure2D`, `weaklyConvergesTo_unitSegmentMeasure2D_sparseLine`), and the one-quarter Cantor measure (`quarterCantorMeasure`) whose spectra $\Lambda_n$ converge weakly to the non-spectral orthogonal set $\Lambda = \{0, 3\} + 4\{0, 3\} + \cdots$ (`weaklyConvergesTo_cantorApproxSpectrum_cantorLimitSet`, `not_isSpectrumOf_quarterCantorMeasure_cantorLimitSet`, `isSpectrumOf_quarterCantorMeasure_cantorApproxSpectrum`).

*(Note: Problem 1.1 in §1.2 is an open research question in dimensions 1 and 2 rather than an asserted theorem.)*

## Formalization Notes

- **Theorem 1.6 (`\label{Q}`, Jorgensen–Pedersen criterion)**: The existence of an entire analytic extension of $Q(\xi)$ on $\mathbb{C}^d$ (`exists_entire_extension_spectralSum`) uses the compact-support hypothesis on $\mu$, whereas the Bessel inequality equivalence $E(\Lambda)$ orthogonal $\iff Q(\xi) \le \|\mu\|^2$ (with summability, `isExpOrthogonalSet_iff_spectralSum_le`) and the Parseval-sum spectrum criterion (`isSpectrumOf_iff_spectralSum_eq`) hold for all finite Borel measures $\mu$.
- **Corollary 1.4 (`\label{interval}`, unit-cube product spectrality)**: The compact-support hypothesis on $\nu$ stated in the source is not needed mathematically, as Theorem 1.2(2) requires only that $\mu$ and $\nu$ be finite Borel measures. Both the general finite-measure equivalence (`isFiniteSpectralMeasure_prodMeasure_restrict_unitCube_iff`) and the exact compact-support wrapper (`isFiniteSpectralMeasure_prodMeasure_restrict_unitCube_iff_of_isCompact_support`) are provided.
- **Theorem 1.5 (`\label{product-tiling interval-intro}`) & Lemma 3.2 (`\label{lm:conv}`)**: Theorem 1.5 is formalized under `1 ≤ N` (excluding the degenerate `N = 0` empty-set case), and Lemma 3.2 includes the implicit `D.Nonempty` hypothesis required when normalizing by $\|\varrho \ast \delta_D\|$.

## Module Map

- `Papers/arxiv_2607_01500.lean`: Root umbrella module re-exporting all formalization leaves.
- `Papers/arxiv_2607_01500/Defs.lean`: Spectral measures, Jorgensen–Pedersen criteria (Theorem 1.6), entire analytic extension of $Q(\xi)$, and product Euclidean measures.
- `Papers/arxiv_2607_01500/Factors.lean`: Section 2 lemmas (Lemmas 2.1, 2.2, 2.4, Proposition 2.3), Theorem 1.2, Corollary 1.3, and Corollary 1.4.
- `Papers/arxiv_2607_01500/ComplementaryPair.lean`: Integer complementary pairs and C. Long's 1967 characterization theorem.
- `Papers/arxiv_2607_01500/DiscreteSpectrum.lean`: Lemma 3.1 Fourier zero partition, explicit complementary-pair spectra, and Lemma 3.2 convolution completeness.
- `Papers/arxiv_2607_01500/TilingIntervals.lean`: Claim on $[0, N] \times \nu$, Theorem 1.5 for $A + [0, 1]$, and the two-interval example.
- `Papers/arxiv_2607_01500/Examples.lean`: Parallelepipeds, Example 4.1 (three-interval fundamental domain), and Example 4.2 (rank-one lattice Fourier zeros without spectrality).
- `Papers/arxiv_2607_01500/WeakConvergence.lean`: Weak convergence of discrete sets, Example 4.3 (2D unit segment), and the one-quarter Cantor measure Fourier product lower bound.
- `Papers/arxiv_2607_01500/CantorWeakLimit.lean`: Example 4.4 weak convergence to $\Lambda = \{0, 3\} + 4\{0, 3\} + \cdots$, non-spectrality of $\Lambda$, and spectrality of $\Lambda_n$.
