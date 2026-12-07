# Spectrality of Convolution and Product Measures: A Block Decomposition Approach

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Ting Zhou, *Spectrality of convolution and product measures: a block decomposition approach* (`arXiv:2610.33987`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Formalization Notes

Every definition, lemma, theorem, corollary, and remark in the compiled source of Ting Zhou, *Spectrality of convolution and product measures: a block decomposition approach* (`arXiv:2610.33987`, `Spectrality_of_convolution_and_product_measures_a_block_decomposition_approach.tex`) was formalized in Lean 4 as stated without mathematical discrepancies.

For reference, the Lean declaration identifiers `thm2_8`, `thm2_9`, `thm2_10`, and `cor2_11` follow the LaTeX source labels, whereas in the compiled paper the shared numbering counter with Remarks 2.8 and 2.10 assigns them the rendered numbers Theorem 2.9, Theorem 2.11, Theorem 2.12, and Corollary 2.13, respectively. The correspondence table below uses the compiled numbers.

## Source & Attribution

- **Title**: *Spectrality of convolution and product measures: a block decomposition approach*
- **Author(s)**: Ting Zhou
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2610.33987 (`arXiv:2610.33987v1`); arXiv math.FA (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, lemma, theorem, corollary, and remark in the compiled TeX source (`Spectrality_of_convolution_and_product_measures_a_block_decomposition_approach.tex`) is formalized under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), without custom axioms or external axiomatized pillars.

## Module Architecture

- [`Papers/arxiv_2610_33987.lean`](Papers/arxiv_2610_33987/): Top-level module re-exporting all submodules.
- [`FourierSum.lean`](Papers/arxiv_2610_33987/FourierSum.lean): Section 1 definitions (`fourierZeroSet`, `IsOrthogonalSet`, `annihilatorSubgroup`) and Subsection 2.1 results (`lem2_1`, `lem2_2_i`, `lem2_2_ii`, `lem2_2_iii_continuous`, `lem2_2_iii_entire`, `lem2_2_iii_analytic` via `FourierAnalytic.lean`, and `lem2_3`).
- [`FourierAnalytic.lean`](Papers/arxiv_2610_33987/FourierAnalytic.lean): Complex-variable extensions of $\widehat{\mu}$ and $Q_{\mu,\Lambda}$ to $\mathbb{C}^d$, entirety for compactly supported $\mu$ (Lemma 2.2(iii)), and one-dimensional complex-line identity-theorem helpers.
- [`Convolution.lean`](Papers/arxiv_2610_33987/Convolution.lean): Subsection 2.2 subgroup characterization of spectral convolution measures (`thm2_4_iff`, `thm2_4_spectrum_structure`, `thm2_4_add_spectrum`, `thm1_1`), general block-partition characterization (`cor2_5`), and Wu-type factor spectrality (`cor2_6`).
- [`ConvolutionApps.lean`](Papers/arxiv_2610_33987/ConvolutionApps.lean): One-dimensional unit-interval convolution characterization (`cor2_7`) and the higher-dimensional non-lattice counterexample in Remark 2.8 (`rem_cor2_7_higher_dim`).
- [`CubeConvolution.lean`](Papers/arxiv_2610_33987/CubeConvolution.lean): Coordinate unit-segment factorization of $L_{[0,1]^d}$ and factor spectrality for unit-cube convolutions without compact-support assumptions (Theorem 2.9 / Theorem 1.2: `thm2_8`, `thm1_2`).
- [`ProductMeasures.lean`](Papers/arxiv_2610_33987/ProductMeasures.lean): Subsection 2.3 block-partition characterization for product measures (Theorem 2.11: `thm2_9`), subgroup-factor characterization and coset block structure (Theorem 2.12 / Theorem 1.3: `thm2_10`, `thm1_3`), and unit-cube product spectrality (Corollary 2.13: `cor2_11`).
- [`CubeConvolutionRemark.lean`](Papers/arxiv_2610_33987/CubeConvolutionRemark.lean): Converse-failure counterexample in Remark 2.10 showing $L_{[0,1]^d}$ is spectral while $L_{[0,1]^d} * L_{[0,1]^d}$ is non-spectral for every $d \ge 1$ (`rem_thm2_8_converse_fails`).

## Theorem Correspondence

| Paper reference | Lean declaration(s) | Module |
|:--- |:--- |:--- |
| Section 1, Eq. `(1.1)` | `fourierZeroSet`, `IsOrthogonalSet`, `isOrthogonalSet_iff_fourierZeroSet`, `annihilatorSubgroup` | `FourierSum.lean` |
| Lemma 2.1 | `lem2_1`, `support_subset_vadd_annihilatorSubgroup_of_norm_fourierMeasure_eq_one` | `FourierSum.lean` |
| Lemma 2.2(i)–(ii) | `lem2_2_i`, `lem2_2_ii` | `FourierSum.lean` |
| Lemma 2.2(iii) | `lem2_2_iii_continuous`, `lem2_2_iii_entire`, `lem2_2_iii_analytic` | `FourierSum.lean`, `FourierAnalytic.lean` |
| Lemma 2.3 (Eq. `(2.1)`) | `lem2_3` | `FourierSum.lean` |
| Theorem 2.4 (Eq. `(2.2)`) | `thm2_4_iff`, `thm2_4_spectrum_structure`, `thm2_4_add_spectrum` | `Convolution.lean` |
| Theorem 1.1 | `thm1_1` | `Convolution.lean` |
| Corollary 2.5 | `cor2_5` | `Convolution.lean` |
| Corollary 2.6 (Eq. `(1.3)` / `(2.6)`) | `cor2_6` | `Convolution.lean` |
| Corollary 2.7 | `cor2_7` | `ConvolutionApps.lean` |
| Remark 2.8 | `rem_cor2_7_higher_dim` | `ConvolutionApps.lean` |
| Theorem 2.9 | `thm2_8` | `CubeConvolution.lean` |
| Theorem 1.2 | `thm1_2` | `CubeConvolution.lean` |
| Remark 2.10 | `rem_thm2_8_converse_fails` | `CubeConvolutionRemark.lean` |
| Theorem 2.11 | `thm2_9` | `ProductMeasures.lean` |
| Theorem 2.12 | `thm2_10` | `ProductMeasures.lean` |
| Theorem 1.3 | `thm1_3` | `ProductMeasures.lean` |
| Corollary 2.13 | `cor2_11` | `ProductMeasures.lean` |
