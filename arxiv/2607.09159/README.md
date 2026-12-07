# Asymptotic Formula for Multipartitions (`arXiv:2607.09159v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`namespace Papers.arxiv_2607_09159`) of Jayanta Barman and Kamalakshya Mahatab's paper *Asymptotic Formula for Multipartitions*, compiled from `VERSION-4.tex` (`arXiv:2607.09159v1`).

## Source & Attribution

- **Title**: *Asymptotic Formula for Multipartitions*
- **Author(s)**: Jayanta Barman, Kamalakshya Mahatab
- **Copyright**: Copyright © 2026 Jayanta Barman, Kamalakshya Mahatab (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.09159 (`arXiv:2607.09159v1`, v1 submitted 2026-07-10); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Coverage

- **Coverage**: Formalizes all compiled mathematical definitions, combinatorial equivalences, generating series, Cauchy contour integral representations, analytic Dedekind eta and moment estimates (Lemmas 3.1–3.6), the effective saddle-point approximation (Proposition 3.7), Theorem 1.1(i)–(ii), Theorem 1.2, Rademacher's asymptotic for $p(N)$ (Corollary 1.3), Murty's asymptotic for fixed $t \ge 1$ (Corollary 1.4), and the comparison with Meinardus's formula determining $\zeta(0)$, $\zeta'(0)$, and $\zeta(2)$.
- **Proof-step note**: A sign slip in an intermediate derivative formula inside the proof of Theorem 1.1(i) (`VERSION-4.tex:521`, `arXiv:2607.09159v1`) is recorded in [Formalization Notes](#formalization-notes); Theorem 1.1(i) itself holds verbatim via strict monotonicity (`deriv_mul_mu_one_div_sq_pos`).
- **Prose remarks excluded from claims**: Section 1 introductory remarks noting links to wreath-product character tables, Lie algebras, Ariki–Koike algebras, Hilbert schemes of points on surfaces, and gauge theory are expository context in the preprint rather than numbered statements.

## Canonical Carriers & Shared Dependencies

- Combinatorial partitions and multipartitions: `Nat.Partition` (`Mathlib.Combinatorics.Enumerative.Partition.Basic`), `Combinatorics.ColoredPartition` and `Combinatorics.weightedPartitionCount` (`PaperLib.Combinatorics.Enumerative.ColoredPartition`), and `MultiPartition` (`PaperLib.Combinatorics.Partition.MultiPartition`).
- Modular forms and special functions: `ModularForm.eta` (`Mathlib.NumberTheory.ModularForms.DedekindEta`), fundamental-domain modular estimates (`PaperLib.NumberTheory.Modular.TruncatedDomain`, `PaperLib.NumberTheory.ModularForms.HalfWeightEta`, `TauCeti.NumberTheory.ModularForms.DedekindEta`, `TauCeti.Analysis.SpecialFunctions.QPochhammer`), `ArithmeticFunction.sigma 1`, `riemannZeta`, and `Complex.Gamma`.

## Module Map

| Module | Contents |
| :--- | :--- |
| [../arxiv-2607.09159.lean](Papers/arxiv_2607_09159/) | Root module exporting all submodules below |
| [Multipartitions.lean](Papers/arxiv_2607_09159/Multipartitions.lean) | `Multipartition`, `multipartitionCount`, bijections to `ColoredPartition` and `MultiPartition`, $p_2(3) = 10$, James–Kerber convolution, Dedekind-eta generating series, Cauchy integral and arc decomposition |
| [EtaBounds.lean](Papers/arxiv_2607_09159/EtaBounds.lean) | Lemma 3.1 (small-$y$ modular inversion of $\eta(iy)$), Lemma 3.2 (minor-arc $\eta$-ratio integral bound), Lemma 3.3 (Tyler's perturbed Gaussian integral) |
| [EtaMoments.lean](Papers/arxiv_2607_09159/EtaMoments.lean) | Holomorphic `logEta`, Tyler's moments `mu`, $q$-expansions (Lemma 3.4), and modular-inversion expansions (Lemma 3.5) |
| [EtaMomentBounds.lean](Papers/arxiv_2607_09159/EtaMomentBounds.lean) | Imaginary-axis reality/monotonicity/limits of $\mu_1(iy)/y^2$, Lemma 3.6 ($\mu_2, \mu_3, \mu_4$ bounds), fourth-order horizontal Taylor expansion |
| [SaddlePoint.lean](Papers/arxiv_2607_09159/SaddlePoint.lean) | Proposition 3.7 (effective saddle-point formula with `3.48`), Theorem 1.1(i)–(ii) (`saddlePoint`, uniqueness, localization, uniform $O(y/t)$ asymptotic), and derivative sign verification |
| [SaddlePointBounds.lean](Papers/arxiv_2607_09159/SaddlePointBounds.lean) | Quadratic saddle-point equation, super-exponential tail bound on `saddleTailA1`, `y / y₀` ratio bounds, and explicit lower bound on $\mathrm{Re}(\mu_2(iy))$ |
| [SaddlePointExpansion.lean](Papers/arxiv_2607_09159/SaddlePointExpansion.lean) | Asymptotic expansions of `saddlePoint t N`, `(saddlePoint t N)⁻¹`, and `Re(μ₂(i y))` |
| [MainTermReduction.lean](Papers/arxiv_2607_09159/MainTermReduction.lean) | Factorization into `multipartitionMain t N * exp E₁ * exp (t v exp (-2π/y))` and decay of the $\eta$-tail factor for $t \le C_0 N^{1-\epsilon}$ |
| [MainResults.lean](Papers/arxiv_2607_09159/MainResults.lean) | Theorem 1.2 (`exists_multipartitionCount_asymptotic_of_lt`, `exists_multipartitionCount_asymptotic`), Murty's Corollary 1.4 (`murtyMain`, `exists_multipartitionCount_fixed_relError`, `multipartitionCount_fixed_isBigO`), Rademacher's Corollary 1.3 (`rademacherMain`, `exists_partition_rademacher_relError`, `partition_rademacher_isBigO`) |
| [MeinardusComparison.lean](Papers/arxiv_2607_09159/MeinardusComparison.lean) | Meinardus Dirichlet series $t\zeta(s)$ and main term (`meinardusMainTerm_eq`, `exists_multipartitionCount_meinardus_relError`), $\zeta(0), \zeta'(0), \zeta(2)$ values and uniqueness (`zeta_values_of_meinardus_match`), and joint non-vacuity checks |

## Source-to-Lean Correspondence

| Compiled source reference (`VERSION-4.tex`) | Primary Lean declaration(s) |
| :--- | :--- |
| Section 1 (`section1`, lines 85–91): $t$-multipartitions, $t$-colored partitions, $p_2(3)=10$, James–Kerber convolution | `Multipartition`, `multipartitionCount`, `multipartitionEquivColoredPartition`, `multipartitionEquivMultiPartition`, `multipartitionCount_two_three`, `multipartitionCount_eq_sum_prod_partition` |
| Section 1 (`eq-muk`, `eq-integral`, `eq-ptN1`, lines 117–139, 209–220) | `aCoeff`, `shiftedWeight`, `mu`, `hasSum_multipartitionCount_cexp`, `multipartitionCount_eq_integral`, `multipartitionCount_eq_central_add_minorArc` |
| Lemma 3.1 (`lemma-2.2`, lines 266–271) | `eta_mul_I_eq_ofReal`, `exists_eta_imag_small` |
| Lemma 3.2 (`proposition-error`, lines 288–315) | `norm_eta_imag_div_eta_le_of_le_nine_fiftieths`, `integral_minorArc_eta_ratio_le_of_le_nine_fiftieths`, `integral_minorArc_eta_ratio_le` |
| Lemma 3.3 (`lemma-tyler`, lines 317–322) | `integral_tyler_gaussian`, `integral_tyler_gaussian_const` |
| Lemma 3.4 (`eq-(2.1)`, lines 324–338) | `mu_qExpansion`, `deriv_mu_qExpansion` |
| Lemma 3.5 (`eq-mue`, lines 339–353) | `tylerP`, `tylerQ`, `mu_modularInversion`, `deriv_mu_modularInversion` |
| Lemma 3.6 (`lemma-mu234`, lines 370–409) & horizontal Taylor (`eq-tayfinal`) | `re_mu_two_ge_one_div_sixteen_of_le_nine_fiftieths`, `norm_mu_three_div_mu_two_lt`, `norm_mu_four_div_mu_two_lt`, `exists_eta_ratio_taylor_expansion_continuous` |
| Proposition 3.7 (`theorem-main`, lines 411–479) | `exists_multipartitionCount_saddle_approx`, `exists_multipartitionCount_saddle_approx_real` |
| Theorem 1.1(i)–(ii) (`theorem-1.2`, lines 142–153, 482–536) | `existsUnique_saddlePoint`, `saddlePoint`, `saddlePoint_spec`, `exists_multipartitionCount_saddlePoint_relError`, `exists_multipartitionCount_saddlePoint_asymptotic`, `multipartitionCount_saddlePoint_isBigO` |
| Section 4 (`eq-soly`, `eq-solyinve`, `eq-mub`, `eq-ptN4`, lines 538–588) | `saddlePoint_quadratic_eq`, `saddlePoint_expansion`, `inv_saddlePoint_expansion`, `re_mu_two_saddlePoint_asymptotic`, `exists_saddle_main_expansion`, `exists_eta_tail_bound_of_rpow_le` |
| Theorem 1.2 (`theorem-1.1`, lines 155–160, 588–592) | `multipartitionMain`, `exists_multipartitionCount_asymptotic_of_lt`, `exists_multipartitionCount_asymptotic` |
| Corollary 1.3 (`corollary-1.3`, lines 163–169) | `rademacherMain`, `murtyMain_one_left`, `exists_partition_rademacher_relError`, `partition_rademacher_isBigO` |
| Corollary 1.4 (`corollary-1.4`, lines 170–177) | `murtyMain`, `exists_multipartitionCount_fixed_relError`, `multipartitionCount_fixed_isBigO` |
| Meinardus comparison & $\zeta$ values (lines 178–187) | `meinardusDirichlet`, `meinardusParamMain`, `meinardusMainTerm`, `riemannZeta_special_values`, `meinardusMainTerm_eq`, `exists_multipartitionCount_meinardus_relError`, `multipartitionCount_meinardus_isBigO`, `zeta_values_of_meinardus_match` |

## Formalization Notes

Formalization notes for Jayanta Barman and Kamalakshya Mahatab, *Asymptotic Formula for Multipartitions* (`VERSION-4.tex`, `arXiv:2607.09159v1`).

### 1. Proof of Theorem 1.1(i): Sign of $\frac{d}{dy}\left(\frac{t \mu_1(i y)}{y^2}\right)$ (`VERSION-4.tex:521`)

- **Compiled statement (`VERSION-4.tex:519–523`, `\label{theorem-1.2}` part (i))**: Using the differential identity $\mu_2(z) = -2\mu_1(z) + z\mu_1'(z)$, line 521 writes
  $$\frac{d}{dy}\left(\frac{t\mu_1(iy)}{y^2}\right) = \frac{-t\mu_2(iy)}{y^3} < 0,$$
  and line 523 describes $\frac{t\mu_1(iy)}{y^2}$ as decreasing on $(0, \infty)$.
- **Actual identity and monotonicity**: Applying the chain rule along $z = i y$ gives $\frac{d}{dy}\mu_1(iy) = i\mu_1'(iy)$, so
  $$\frac{d}{dy}\left(\frac{t\mu_1(iy)}{y^2}\right) = t\frac{i\mu_1'(iy)\,y^2 - 2y\mu_1(iy)}{y^4} = t\frac{-2\mu_1(iy) + (iy)\mu_1'(iy)}{y^3} = +\frac{t\mu_2(iy)}{y^3} > 0$$
  for all $t > 0$ and $y > 0$ (since $\mu_2(iy) > 0$, and in particular $\mu_2(iy) \ge \frac{1}{16}$ for $0 < y \le \frac{9}{50}$). Thus $y \mapsto \frac{t\mu_1(iy)}{y^2}$ is strictly **increasing** on $(0, \infty)$ from $-\infty$ as $y \to 0^+$ to $\frac{t}{24}$ as $y \to \infty$ (matching the boundary limits recorded on line 513).
- **Resolution and impact**: The theorem statement (`\label{theorem-1.2}` part (i)) asserting existence and uniqueness of a positive saddle point $y > 0$ solving $y^2 M + t\mu_1(iy) = 0$ holds unconditionally as stated, and the proof in `SaddlePoint.lean` uses strict monotonicity (`strictMonoOn_mu_one_div_sq`) together with the boundary limits `tendsto_mu_one_div_sq_nhdsGT_zero` and `tendsto_mu_one_div_sq_atTop`.
- **Lean verification (standard Lean axioms)**:
  - `Papers.arxiv_2607_09159.hasDerivAt_mul_mu_one_div_sq`: establishes $\mathrm{HasDerivAt}\left(u \mapsto \frac{t\,\mathrm{Re}(\mu_1(iu))}{u^2}\right)\left(+\frac{t\,\mathrm{Re}(\mu_2(iy))}{y^3}\right)y$ for all $y > 0$.
  - `Papers.arxiv_2607_09159.deriv_mul_mu_one_div_sq_pos`: proves $0 < \frac{d}{dy}\left(\frac{t\,\mathrm{Re}(\mu_1(iy))}{y^2}\right)$ for all $t > 0$ and $y > 0$.
  - `Papers.arxiv_2607_09159.not_deriv_mul_mu_one_div_sq_neg_example`: concrete counterexample at $t = 1$, $y = 1$ refuting the negative derivative sign $\frac{d}{dy}\left(\frac{t\,\mathrm{Re}(\mu_1(iy))}{y^2}\right) < 0$.
