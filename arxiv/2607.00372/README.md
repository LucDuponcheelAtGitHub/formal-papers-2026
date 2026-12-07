# Formalization of `arXiv:2607.00372v1` — *Peres--Schlag's nonempty-interior problem and a shifted-product variant for product sets*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record a minor hypothesis omission noted during the Lean 4 formalization of Guo-Dong Hong, Chong-Wei Liang, and Chun-Yen Shen, *"Peres--Schlag's nonempty-interior problem and a shifted-product variant for product sets"* (`arXiv:2607.00372v1`, `main-2.tex`). All main theorems (Theorems 1.1, 1.2, 1.4, 1.5, and 1.6) and Proposition 2.2 hold as stated under standard Lean axioms.

---

### 1. Omitted Nonemptiness Hypothesis in the Additive Cauchy--Davenport Inequality (Proposition 2.1)

1. **Source location**: `main-2.tex` (`arXiv:2607.00372v1`), Section 2.2, Proposition 2.1 (lines 391--395):
   > If $p$ is a prime and $A, B \subseteq \mathbb{F}_p$ are subsets, then
   > $$|A + B| \ge \min\{|A| + |B| - 1,\, p\}.$$
   > Moreover, if $A', B' \subseteq \mathbb{F}_p^\times$ are subsets with $|A'| + |B'| > p - 1$, then $A' B' = \mathbb{F}_p^\times$.

2. **Note**:
   The first sentence states the additive Cauchy--Davenport bound for arbitrary subsets $A, B \subseteq \mathbb{F}_p$ without the standard hypothesis that $A$ and $B$ are nonempty (compare the cited reference Tao and Vu, *Additive Combinatorics*, Chapter 5, Theorem 5.4, which assumes $A, B$ nonempty). When $A = \varnothing$ and $B = \mathbb{F}_p$ for any prime $p \ge 2$, the pointwise sumset is $A + B = \varnothing$ of cardinality $0$, whereas in exact integer arithmetic
   $$\min\{|A| + |B| - 1,\, p\} = \min\{0 + p - 1,\, p\} = p - 1 \ge 1 > 0 = |A + B|.$$
   By contrast, the second sentence of Proposition 2.1 requires no additional hypothesis: any subsets $A', B' \subseteq \mathbb{F}_p^\times$ satisfy $|A'| \le p - 1$ and $|B'| \le p - 1$, so $|A'| + |B'| > p - 1$ automatically implies $A' \ne \varnothing$ and $B' \ne \varnothing$. Likewise, every application of Proposition 2.1 in Sections 3 and 4 applies it to subsets with $|A| \ge (p + 1) / 2 \ge 1$, so no downstream result is affected.

3. **Compiled Lean counterexamples** (`Papers/arxiv_2607_00372/Defs.lean`):
   - `Papers.arxiv_2607_00372.card_empty_add_univ_lt_min`: proves for every prime $p$ (`[Fact p.Prime]`) that $A = \varnothing$ and $B = \mathrm{Finset.univ}$ in `ZMod p` satisfy `(#(A + B) : ℤ) < min ((#A : ℤ) + (#B : ℤ) - 1) (p : ℤ)`.
   - `Papers.arxiv_2607_00372.exists_empty_counterexample_cauchy_davenport`: concrete witness at $p = 3$ with $A = \varnothing$ and $B = \mathrm{Finset.univ}$.

4. **Repaired Lean theorems** (`Papers/arxiv_2607_00372/Defs.lean`):
   - `Papers.arxiv_2607_00372.card_add_ge_min` and `Papers.arxiv_2607_00372.intCast_card_add_ge_min`: prove the additive Cauchy--Davenport inequality under `(hA : A.Nonempty)` and `(hB : B.Nonempty)`.
   - `Papers.arxiv_2607_00372.mul_eq_univ_erase_zero_of_card_add_gt`: proves the multiplicative second part of Proposition 2.1 as stated, with no nonemptiness hypotheses beyond `0 ∉ A'`, `0 ∉ B'`, and `p - 1 < #A' + #B'`.

## Source & Attribution

- **Title**: *Peres--Schlag's nonempty-interior problem and a shifted-product variant for product sets*
- **Authors**: Guo-Dong Hong, Chong-Wei Liang, and Chun-Yen Shen
- **Source**: [https://arxiv.org/abs/2607.00372v1](https://arxiv.org/abs/2607.00372v1) (`arXiv:2607.00372v1`, `math.CO`, July 1, 2026; compiled LaTeX source `main-2.tex`)
- **Public-Domain Dedication**: Dedicated to the public domain by the authors under the CC0 1.0 Universal Public Domain Dedication (subject to any non-waivable rights retained under applicable law).
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication ([https://creativecommons.org/publicdomain/zero/1.0/](https://creativecommons.org/publicdomain/zero/1.0/); legal code: [https://creativecommons.org/publicdomain/zero/1.0/legalcode](https://creativecommons.org/publicdomain/zero/1.0/legalcode)).
- **Disclaimer of Warranties**: The source work is provided "as-is", without warranties or representations of any kind, as set forth in Section 4(b) of the CC0 1.0 Legal Code.
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2607_00372.lean` and `Papers/arxiv_2607_00372/*.lean`, together with `README.md`, constitute an AI-generated formalization adapted from `arXiv:2607.00372v1`. No endorsement by, or affiliation with, the original authors is implied.

## Scope

This directory contains a complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of all definitions, propositions, main theorems, and open conjectures in `arXiv:2607.00372v1`:

- **Axioms**: Every theorem in `Papers.arxiv_2607_00372` is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms. Both the Stevens--de Zeeuw Cartesian-product point--line incidence bound over $\mathbb{F}_p$ (Proposition 2.2, via Rudnev's three-dimensional point--plane incidence theorem in `PaperLib.Combinatorics.PointPlaneIncidence`) and the Borel Frostman finite-energy measure extraction in $\mathbb{R}$ (Section 5, via `PaperLib.MeasureTheory.Geometric.FrostmanLemma`) are proved unconditionally under standard Lean axioms.
- **Open conjectures**: Conjectures 1.3 and 1.7 are formalized as standalone `Prop` definitions (`Papers.arxiv_2607_00372.LinearProjectionInteriorConjecture` and `Papers.arxiv_2607_00372.ShiftedProductInteriorConjecture`); no theorem assumes any unproven conjecture.
- **Root umbrella**: `Papers/arxiv_2607_00372.lean` (`Papers.arxiv_2607_00372`).

## Mathematical Overview

1. **Preliminaries, Cauchy--Davenport & Symmetric-Difference Averaging (`Defs.lean`)**:
   - Proves the exponent improvement $\frac{3}{2n - 1} < \frac{2}{n}$ for $n \ge 3$ (`Papers.arxiv_2607_00372.three_div_two_mul_sub_one_lt_two_div`), the additive and multiplicative Cauchy--Davenport inequalities of Proposition 2.1 (`Papers.arxiv_2607_00372.card_add_ge_min`, `Papers.arxiv_2607_00372.intCast_card_add_ge_min`, `Papers.arxiv_2607_00372.mul_eq_univ_erase_zero_of_card_add_gt`), and the elementary half-density dilated-sumset covering $|A| \ge (p + 1)/2 \implies A + t A = \mathbb{F}_p$ for all $t \in \mathbb{F}_p^\times$ (`Papers.arxiv_2607_00372.add_smul_eq_univ_of_half_le`).
   - Establishes bridges between iterated pointwise dilated sumsets / shifted products and images of $A^n$ under linear forms and shifted-product maps (`Papers.arxiv_2607_00372.sum_smul_eq_image_piFinset`, `Papers.arxiv_2607_00372.prod_vadd_eq_image_piFinset`, `Papers.arxiv_2607_00372.prod_vadd_eq_image_pi`), translation and nonzero-dilation symmetric-difference averaging identities over `ZMod p`, and Conjectures 1.3 and 1.7 (`Papers.arxiv_2607_00372.LinearProjectionInteriorConjecture`, `Papers.arxiv_2607_00372.ShiftedProductInteriorConjecture`).
2. **Stevens--de Zeeuw Cartesian-Product Point--Line Incidence Estimate (`Incidence.lean`)**:
   - Classifies one-dimensional `AffineSubspace`s of $F \times F$ into `Papers.arxiv_2607_00372.verticalLine` and `Papers.arxiv_2607_00372.slopeInterceptLine` (`Papers.arxiv_2607_00372.eq_verticalLine_or_slopeInterceptLine_of_finrank_eq_one`) and proves Proposition 2.2 (`Papers.arxiv_2607_00372.exists_const_pointLineIncidences_product_le_zmod`): for all primes $p$, subsets $X, Y \subseteq \mathbb{F}_p$ with $|X| \le |Y|$, and line families $\mathcal{L}$ in $\mathbb{F}_p^2$ (with each $\ell \in \mathcal{L}$ having one-dimensional direction) satisfying $|X||Y|^2 \le |\mathcal{L}|^3$ and $|X||\mathcal{L}| \le p^2$,
     $$\mathcal{I}(X \times Y, \mathcal{L}) \le C \bigl(|X|^{3/4} |Y|^{1/2} |\mathcal{L}|^{3/4} + |\mathcal{L}|\bigr).$$
   - Includes a concrete configuration witness on `ZMod 5` and a sharpness theorem (`Papers.arxiv_2607_00372.not_exists_const_pointLineIncidences_product_without_char_cutoff`) showing that the characteristic cutoff $|X||\mathcal{L}| \le p^2$ cannot be omitted.
3. **Linear Projections of Product Sets over $\mathbb{F}_p$ (`LinearProjections.lean`)**:
   - Proves Theorem 1.1 (`Papers.arxiv_2607_00372.exists_prime_threshold_dilated_sumset_eq_univ_one_thousandth`, `Papers.arxiv_2607_00372.exists_eps_dilated_sumset_eq_univ`): for $\varepsilon_0 = 10^{-3}$ and sufficiently large primes $p$, $|A| > (\frac{1}{2} - \varepsilon_0) p$ implies $\exists t \in \mathbb{F}_p^\times$ with $A + t A = \mathbb{F}_p$.
   - Proves the $(n - 1)$-fold additive-energy complement bound (`Papers.arxiv_2607_00372.exists_dilated_sumset_compl_card_le`) and Theorem 1.2 (`Papers.arxiv_2607_00372.exists_dilated_sumset_n_fold_eq_univ`, `Papers.arxiv_2607_00372.exists_linear_projection_sum_smul_eq_univ`): for $n \ge 3$ and $\eta > 0$, $|A| \ge C p^{\frac{3}{2n-1} + \eta}$ implies $\exists t_2, \ldots, t_n \in \mathbb{F}_p^\times$ with $A + t_2 A + \cdots + t_n A = \mathbb{F}_p$, verified strictly below $(p + 1)/2$ and $p^{2/n}$ by `Papers.arxiv_2607_00372.exists_sub_half_density_dilated_sumset_witness` and `Papers.arxiv_2607_00372.exists_sub_peresSchlag_dilated_sumset_witness`.
4. **Shifted-Product Projections over $\mathbb{F}_p$ (`ShiftedProducts.lean`)**:
   - Proves Theorem 1.4 (`Papers.arxiv_2607_00372.exists_prime_threshold_shifted_product_eq_univ_one_thousandth`, `Papers.arxiv_2607_00372.exists_eps_shifted_product_eq_univ`): for $\varepsilon_0 = 10^{-3}$ and sufficiently large primes $p$, $|A| > (\frac{1}{2} - \varepsilon_0) p$ implies $\exists s, t \in \mathbb{F}_p$ with $(s + A)(t + A) = \mathbb{F}_p$.
   - Formalizes both multiplicative-energy averaging bounds (`Papers.arxiv_2607_00372.exists_shifted_product_card_sdiff_le_first`, `Papers.arxiv_2607_00372.exists_shifted_product_card_sdiff_le_second`, `Papers.arxiv_2607_00372.exists_shifted_product_card_sdiff_le`) and proves Theorem 1.5 (`Papers.arxiv_2607_00372.exists_shifted_product_n_fold_eq_univ`): for $n \ge 3$ and $\eta > 0$, $|A| \ge C p^{\frac{3}{2n-1} + \eta}$ implies $\exists t_1, \ldots, t_n \in \mathbb{F}_p$ with $(t_1 + A)\cdots(t_n + A) = \mathbb{F}_p$, together with sub-half-density and sub-$p^{2/3}$ witnesses.
5. **Euclidean Shifted-Product Projections (`Euclidean.lean`)**:
   - Extracts compact subsets carrying atomless Borel probability measures of finite Riesz $\sigma$-energy (`Papers.arxiv_2607_00372.exists_isCompact_probMeasure_rieszEnergy_lt_top`), proves the logarithmic oscillatory phase bound (`Papers.arxiv_2607_00372.norm_intervalIntegral_cexp_log_sub_le`), averaged $L^2$ Fourier decay (`Papers.arxiv_2607_00372.exists_intervalIntegral_norm_fourier_map_log_sq_le`), Tonelli shift selection (`Papers.arxiv_2607_00372.exists_shifts_lintegral_rpow_prod_fourier_lt_top`), and Gaussian Fourier inversion (`Papers.arxiv_2607_00372.exists_open_interval_subset_of_integrable_fourier`).
   - Proves Theorem 1.6 (`Papers.arxiv_2607_00372.exists_open_interval_subset_shifted_product`, `Papers.arxiv_2607_00372.exists_nonempty_interior_shifted_product`): for $n \ge 3$ and Borel $A \subseteq \mathbb{R}$ with $\dim_{\mathrm{H}} A > 2 / n$, some shifted product $(t_1 + A)\cdots(t_n + A)$ contains a nonempty open interval, instantiated on both $[0, 1]$ (`n ≥ 3`) and the measure-zero, nowhere-dense middle-third Cantor set at $n = 4$ (`Papers.arxiv_2607_00372.exists_open_interval_subset_shifted_product_middleThirdCantor`).

## Section-to-Module Mapping

| Source Item (`main-2.tex`, `arXiv:2607.00372v1`) | Lean Module | Key Declarations (`Papers.arxiv_2607_00372.*`) |
|:--- |:--- |:--- |
| Sec. 1, Projection bridges, $\frac{3}{2n-1} < \frac{2}{n}$, & half-density remark (lines 147--204) | `Defs.lean` | `three_div_two_mul_sub_one_lt_two_div`, `sum_smul_eq_image_piFinset`, `prod_vadd_eq_image_piFinset`, `prod_vadd_eq_image_pi`, `add_smul_eq_univ_of_half_le` |
| Sec. 1.1 & Sec. 3, Theorem 1.1 (lines 208--219, 448--599) | `LinearProjections.lean` | `exists_prime_threshold_dilated_sumset_eq_univ_one_thousandth`, `exists_eps_dilated_sumset_eq_univ`, `exists_sub_half_density_dilated_sumset_witness` |
| Sec. 1.1 & Sec. 3, Theorem 1.2 (lines 238--250, 605--739) | `LinearProjections.lean` | `exists_dilated_sumset_compl_card_le`, `exists_dilated_sumset_n_fold_eq_univ`, `exists_linear_projection_sum_smul_eq_univ`, `exists_sub_peresSchlag_dilated_sumset_witness` |
| Sec. 1.1, Conjecture 1.3 (lines 256--266) | `Defs.lean` | `LinearProjectionInteriorConjecture`, `linearProjectionInteriorConjecture_iff_ennreal` |
| Sec. 1.2 & Sec. 4, Theorem 1.4 (lines 278--290, 757--942) | `ShiftedProducts.lean` | `exists_prime_threshold_shifted_product_eq_univ_one_thousandth`, `exists_eps_shifted_product_eq_univ`, `exists_sub_half_density_shifted_product_witness` |
| Sec. 1.2 & Sec. 4, Theorem 1.5 (lines 296--308, 952--1142) | `ShiftedProducts.lean` | `exists_shifted_product_card_sdiff_le_first`, `exists_shifted_product_card_sdiff_le_second`, `exists_shifted_product_card_sdiff_le`, `exists_shifted_product_n_fold_eq_univ`, `exists_sub_peresSchlag_shifted_product_witness` |
| Sec. 1.2 & Sec. 5, Theorem 1.6 (lines 312--321, 1145--1318) | `Euclidean.lean` | `exists_isCompact_probMeasure_rieszEnergy_lt_top`, `norm_intervalIntegral_cexp_log_sub_le`, `exists_intervalIntegral_norm_fourier_map_log_sq_le`, `exists_shifts_lintegral_rpow_prod_fourier_lt_top`, `exists_open_interval_subset_of_integrable_fourier`, `exists_open_interval_subset_shifted_product`, `exists_nonempty_interior_shifted_product`, `exists_open_interval_subset_shifted_product_middleThirdCantor` |
| Sec. 1.2, Conjecture 1.7 (lines 328--338) | `Defs.lean` | `ShiftedProductInteriorConjecture`, `shiftedProductInteriorConjecture_iff_ennreal` |
| Sec. 2.2, Proposition 2.1 (lines 391--399) | `Defs.lean` | `card_add_ge_min`, `intCast_card_add_ge_min`, `card_empty_add_univ_lt_min`, `exists_empty_counterexample_cauchy_davenport`, `mul_eq_univ_erase_zero_of_card_add_gt` |
| Sec. 2.3, Proposition 2.2 (lines 403--421) | `Incidence.lean` | `exists_const_pointLineIncidences_product_le_zmod`, `exists_pointLineIncidences_product_zmod_five_witness`, `not_exists_const_pointLineIncidences_product_without_char_cutoff` |
