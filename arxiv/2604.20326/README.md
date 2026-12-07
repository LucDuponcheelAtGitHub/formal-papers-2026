# Formalization of `arxiv-2604.20326`

> This formalization is of v6 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Jianjun Jin,
*Sharp multiplier estimates for the higher-order Schwarzian derivatives of the Koebe function*
(`arXiv:2604.20326v6`, `Sharp_norm-N.tex`).

All 12 numbered statements in `Sharp_norm-N.tex` —
including Zhao's multiplier characterization (`Proposition 1.1`), Shimorin's and Donaire's
Bergman multiplier bounds (`Theorem 1.2` and `Theorem 1.4`), the explicit
Chu–Vandermonde polynomial representation and partial-fraction decomposition of $S_\kappa^{[p,q]}$
(`Lemma 2.3`, `Lemma 2.4`, `(2.10)`), the boundary asymptotics and
uniform bounds (`Lemma 2.6`), radial contraction (`Lemma 2.8`), the sharp squared
multiplier norm of $(1 - z^2)^{-(\beta-\alpha)/2}$ (`Lemma 2.9`, repaired), the main sharp
multiplier theorem for $S_\kappa^{[p,q]}$ (`Theorem 2.1`), Shimorin's sharp Koebe
Schwarzian multiplier norm (`Proposition 1.6`, repaired), Donaire's slice estimate
(`Lemma 3.2`), the growth-space bound (`Proposition 3.4` / `(3.2)`), and
Koebe growth-norm extremality (`Remark 3.5`) — are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`). Question 3.6 is formalized as a `Prop` definition; the final
Remark 3.7 and Question 3.8 added in `arXiv:2604.20326v6` are not formalized.

## Formalization Notes

Two missing-square discrepancies and several minor formula typos in `Sharp_norm-N.tex`
(`arXiv:2604.20326v6`) are documented with counterexamples and repairs in
[Formalization Notes](#formalization-notes).

During the Lean 4 formalization of Jianjun Jin, *"Sharp multiplier estimates for the higher-order
Schwarzian derivatives of the Koebe function"* (`arXiv:2604.20326v6`), two repairable
missing-square omissions and several minor typographical slips were identified in the compiled LaTeX
source (`Sharp_norm-N.tex`). All counterexamples, amended theorems, and downstream results below
compile with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
in [`MainTheorem.lean`](Papers/arxiv_2604_20326/MainTheorem.lean) and [`KoebeSchwarzian.lean`](Papers/arxiv_2604_20326/KoebeSchwarzian.lean).

### 1. Proposition 1.6 omits the square on the multiplier norm

In Section 1, Proposition 1.6 (`Sharp_norm-N.tex`) states:

> Let $\alpha > -1$. We have
> $$\|S_\kappa\|_{\mathbf{M}_{\alpha,\alpha+4}} = \frac{36(\alpha+3)(\alpha+5)}{(\alpha+2)(\alpha+4)}.$$

As noted in Remark 2.2 after Theorem 2.1 (`Sharp_norm-N.tex`),
setting $p = q = 1$ in Theorem 2.1 yields $\sqrt{\mathcal{N}_{\alpha,1,1}}$ on the
right-hand side, because $S_\kappa^{[1,1]} = \frac{1}{6} S_\kappa$ and
$\mathcal{N}_{\alpha,1,1} = \frac{(\alpha+3)(\alpha+5)}{(\alpha+2)(\alpha+4)}$. Thus the rational
expression $\frac{36(\alpha+3)(\alpha+5)}{(\alpha+2)(\alpha+4)}$ equals the **squared**
multiplier norm $\|S_\kappa\|_{\mathbf{M}_{\alpha,\alpha+4}}^2$ rather than
$\|S_\kappa\|_{\mathbf{M}_{\alpha,\alpha+4}}$.

- **Counterexample (`Papers.arxiv_2604_20326.not_prop_pro_sh_literal`)**: At $\alpha = 0$, the
  squared norm is $\frac{36 \cdot 3 \cdot 5}{2 \cdot 4} = \frac{135}{2}$, whereas the literal
  unsquared statement asserts $\|S_\kappa\|_{\mathbf{M}_{0,4}} = \frac{135}{2}$, contradicting
  $\frac{135}{2} \ne \left(\frac{135}{2}\right)^2$.
- **Amended statements**:
  - Squared form: `Papers.arxiv_2604_20326.prop_pro_sh_sq` proves
    $\|S_\kappa\|_{\mathbf{M}_{\alpha,\alpha+4}}^2 = 36 \frac{(\alpha+3)(\alpha+5)}{(\alpha+2)(\alpha+4)}$
    for all $\alpha > -1$.
  - Square-root form: `Papers.arxiv_2604_20326.prop_pro_sh_sqrt` proves
    $\|S_\kappa\|_{\mathbf{M}_{\alpha,\alpha+4}} = \sqrt{36 \frac{(\alpha+3)(\alpha+5)}{(\alpha+2)(\alpha+4)}}$
    for all $\alpha > -1$.

### 2. Lemma 2.9 omits the square on the multiplier norm

In Section 2, Lemma 2.9 (`Sharp_norm-N.tex`) states:

> Let $\beta > \alpha > -1$. Define $g_0(z) := (1 - z^2)^{-\frac{\beta-\alpha}{2}}, z \in \Delta$.
> Then we have
> $$\|g_0\|_{\mathbf{M}_{\alpha,\beta}} = \frac{1}{2^{\beta-\alpha}}\frac{\Gamma(\beta+2)}{\Gamma(\alpha+2)}\left[\frac{\Gamma(1+\alpha/2)}{\Gamma(1+\beta/2)}\right]^2.$$

The right-hand side is the **squared** multiplier norm $\|g_0\|_{\mathbf{M}_{\alpha,\beta}}^2$
(indeed, the author uses the squared identity when applying Lemma 2.9 in the proof of
Theorem 2.1).

- **Counterexample (`Papers.arxiv_2604_20326.not_lemma_rec_2_literal`)**: At $\alpha = 0$ and
  $\beta = 2$, the right-hand side evaluates to
  $\frac{1}{4}\frac{\Gamma(4)}{\Gamma(2)}\left[\frac{\Gamma(1)}{\Gamma(2)}\right]^2 = \frac{3}{2}$,
  whereas $\|g_0\|_{\mathbf{M}_{0,2}}^2 = \frac{3}{2} \ne \left(\frac{3}{2}\right)^2$.
- **Amended statements and downstream completion**:
  - Squared form: `Papers.arxiv_2604_20326.lemma_rec_2_sq` proves
    $\|g_0\|_{\mathbf{M}_{\alpha,\beta}}^2 = \frac{1}{2^{\beta-\alpha}}\frac{\Gamma(\beta+2)}{\Gamma(\alpha+2)}\left[\frac{\Gamma(1+\alpha/2)}{\Gamma(1+\beta/2)}\right]^2$
    for all $\beta > \alpha > -1$.
  - Square-root form: `Papers.arxiv_2604_20326.lemma_rec_2_sqrt` proves the corresponding
    unsquared norm equality with a square root on the right-hand side.
  - Downstream dependent: `Papers.arxiv_2604_20326.theorem_th_m_sq` and
    `Papers.arxiv_2604_20326.theorem_th_m` prove Theorem 2.1 in full generality using
    `lemma_rec_2_sq`.

### 3. Minor typographical slips in intermediate proof lines

The following local typographical slips in `Sharp_norm-N.tex` do not affect any theorem statements
and are corrected seamlessly inside the Lean proofs:

1. In the proof of Lemma 2.4, the denominator of the identity for $(q - d)!$ prints $(p - d)!$
   instead of $(q - d)!$.
2. In the proof of Theorem 2.1, in the intermediate inequality for
   $\|S_\kappa^{[p,q]}\|_{\mathbf{M}_{\alpha,\alpha+2p+2q}}^2$, the factor $(p + q - 1)!$ is missing
   its square (which is present in $[(p+q-1)!]^2$ in Theorem 2.1).
3. Lemma 3.2 lists an unused hypothesis $\alpha > -1$ before $p, q \in \mathbb{N}$
   (since the slice norm is taken in $\mathbf{A}_{2p}^2$); omitted as redundant in
   `Papers.arxiv_2604_20326.lemma_d_l`.
4. In the proof of Proposition 3.4, the test vector is written as
   $x_n = \frac{n!}{(n-p)!} z^{n-q}$ instead of $x_k = \frac{k!}{(k-p)!} z^{k-p}$ and
   $x_n = \frac{n!}{(n-q)!} z^{n-q}$.

### 4. Unformalized Remark 3.7 and Question 3.8 (`arXiv:2604.20326v6`)

Remark 3.7 (observing that inequality (3.1) in Lemma 3.2 is strict for all $f \in \mathcal{S}$
when $p \ge 2, q \in \mathbb{N}$) and Question 3.8 (asking whether
$\sup_{w \in \Delta} (1 - |w|^2)^{2q} \|G_f^{[p,q]}(\cdot, w)\|_{2p}^2 < (2p - 1)!(2q - 1)!$
holds for every $f \in \mathcal{S}$ when $p \ge 2, q \in \mathbb{N}$), added in
`arXiv:2604.20326v6`, are not formalized in the Lean modules.

## Source & Attribution

- **Title**: *Sharp multiplier estimates for the higher-order Schwarzian derivatives of the Koebe function*
- **Author(s)**: Jianjun Jin
- **Source**: [https://arxiv.org/abs/2604.20326](https://arxiv.org/abs/2604.20326) (latest arXiv record: [`arXiv:2604.20326v6`](https://arxiv.org/abs/2604.20326v6), 2026-05-29)
- **Copyright**: Copyright © 2026 Jianjun Jin (retained by the original author(s) / copyright holder(s) under CC BY 4.0).
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is provided under CC BY 4.0 subject to its disclaimer of warranties and limitation of liability (Section 5 of [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2604_20326.lean` and `Papers/arxiv_2604_20326/**/*.lean`) and accompanying [Formalization Notes](#formalization-notes) are a modified, adapted work generated autonomously by AI from the source preprint: informal definitions, lemmas, and theorems were translated into Lean 4 declarations with machine-checked proofs (with two missing-square discrepancies recorded in `## Formalization Notes`). Nothing in this formalization implies endorsement by, or affiliation with, the original authors or copyright holders.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** None (Brennan's conjecture `Papers.arxiv_2604_20326.brennanConjecture` and the Section 3 open question `Papers.arxiv_2604_20326.sharpHigherSchwarzianGrowthQuestion` are formalized as pure `Prop` definitions).

## Architecture

### `Mathlib` and `TauCeti` Foundations
- **Univalent Functions & Schwarzian Derivative (`TauCeti` + `PaperLib`)**:
  `Complex.IsSchlicht`, `Complex.koebeFun`, `Complex.isSchlicht_koebeFun`, and
  `TauCeti.schwarzian` (`PaperLib.Analysis.Complex.UnivalentDistortion.Koebe` and
  `TauCeti.Analysis.Complex.Conformal.Schwarzian`).
- **Weighted Bergman & Growth Spaces (`PaperLib`)**:
  `Complex.normalizedWeightedDiskAreaMeasure`, `Complex.NormalizedWeightedBergmanSpace`, and
  `Complex.DiskGrowthSpace` (`PaperLib.Analysis.Complex.WeightedBanach.BergmanParseval` and
  `PaperLib.Analysis.Complex.WeightedBanach.BergmanMultiplier`).
- **Special Functions & Combinatorics (`Mathlib`)**:
  `Real.Gamma`, `ascPochhammer`, `Complex.hasSum_negBinom`, and `iteratedDeriv`.

### Reusable `PaperLib` Infrastructure (Add-Only Leaves)
1. `PaperLib/Analysis/Complex/PowerSeriesAbelian.lean`:
   Terminating Chu–Vandermonde identities (`Field.sum_neg_nat_ascPochhammer_div_eq`,
   `Complex.sum_neg_nat_ascPochhammer_div_eq`), Gamma/factorial ratio asymptotics
   (`Real.tendsto_gamma_add_div_factorial_div_rpow`,
   `Real.tendsto_factorial_div_gamma_add_mul_rpow`), Abelian boundary asymptotics
   (`Real.tendsto_one_sub_rpow_mul_tsum_of_tendsto`), and negative-exponent uniform series bounds
   (`Real.exists_tsum_le_of_tendsto_of_lt_zero`).
2. `PaperLib/Analysis/Complex/WeightedBanach/BergmanParseval.lean`:
   Parseval identity for `Complex.NormalizedWeightedBergmanSpace 2 α`
   (`Complex.lintegral_norm_sq_normalizedWeightedDiskAreaMeasure_eq_tsum`), weight monotonicity, and
   the diagonal Bergman restriction inequality
   (`Complex.lintegral_norm_sq_diag_le_double_lintegral`).
3. `PaperLib/Analysis/Complex/WeightedBanach/BergmanMultiplier.lean`:
   `Complex.IsBergmanMultiplier`, `Complex.bergmanMultiplierNorm`, Zhao's growth-space multiplier
   characterization (`Complex.isBergmanMultiplier_iff_mem_diskGrowthSpace`), and radial dilation
   contraction (`Complex.bergmanMultiplierNorm_comp_const_mul_le`).
4. `PaperLib/Analysis/Complex/WeightedBanach/BergmanModelMultiplier.lean`:
   `Complex.bergmanModelMultiplierExponent`, `Complex.isBergmanMultiplier_one_sub_sq_cpow`, and
   exact upper bound `Complex.bergmanMultiplierNorm_one_sub_sq_cpow_sq_le`.
5. `PaperLib/Analysis/Complex/UnivalentDistortion/GrunskyKernel.lean`:
   Holomorphic Grunsky quotient `Complex.grunskyQuotient`, logarithmic kernel
   `Complex.grunskyKernel` (`F_f(z, w)`), Koebe kernel `F_κ(z, w) = log(1 - z w)`, and Grunsky
   matrix coefficients `Complex.grunskyMatrixCoeff`.
6. `PaperLib/Analysis/Complex/UnivalentDistortion/HigherSchwarzian.lean`:
   Two-variable and diagonal higher-order Schwarzian derivatives `Complex.higherSchwarzianGen`
   (`G_f^{[p,q]}`) and `Complex.higherSchwarzian` (`S_f^{[p,q]}`), symmetry
   (`Complex.higherSchwarzian_comm`), reduction `Complex.higherSchwarzian_one_one`, Grunsky series
   expansions, and the Koebe diagonal series identity (`Complex.hasSum_grunsky_koebe_diagonal`).
7. `PaperLib/Analysis/Complex/UnivalentDistortion/GrunskyBilinear.lean`:
   Exterior schlicht inversion (`Complex.hasExteriorSchlichtExpansion_inv_of_isSchlicht`),
   Faber–Grunsky bridge (`Complex.grunskyCoeff_eq_neg_mul_grunskyMatrixCoeff`), and finite,
   infinite, and bilinear Grunsky inequalities (`Complex.norm_tsum_grunskyMatrixCoeff_sq_le`).

## Main Declarations & Source Correspondence

| Source Reference (`Sharp_norm-N.tex`) | Mathematical Content | Lean 4 Declaration(s) | Module (`Papers.arxiv_2604_20326.*`) |
| --- | --- | --- | --- |
| Equation `(1.1)` | Integral means spectrum $\beta_f(t)$ | `integralMeansSpectrum`, `integralMeansSpectrum_def` | `Defs` |
| Section 1 | Universal integral means spectrum $B(t)$ | `universalIntegralMeansSpectrum`, `universalIntegralMeansSpectrum_def` | `Defs` |
| Proposition 1.1 | Zhao's multiplier characterization $\mathbf{M}_{\alpha,\beta} = \mathcal{B}_{(\beta-\alpha)/2}$ | `prop_th_1` | `Defs` |
| Theorem 1.2 | Shimorin's bound $\|S_f\|_{\mathbf{M}_{\alpha,\alpha+4}} \le 36 \frac{\alpha+3}{\alpha+1}$ | `isBergmanMultiplier_schwarzian`, `theorem_th_sh_sq`, `theorem_th_sh` | `DonaireAndExtremal` |
| Remark 1.3 | Brennan's conjecture $B(-2) = 1$ | `brennanConjecture`, `brennanConjecture_def` | `Defs` |
| Section 1 | Higher-order Schwarzians $G_f^{[p,q]}$, $S_f^{[p,q]}$, symmetry, $S_f^{[1,1]} = \frac{1}{6} S_f$ | `higherSchwarzian_comm`, `higherSchwarzian_one_one` | `Defs` |
| Theorem 1.4 | Donaire's bound $\|S_f^{[p,q]}\|_{\mathbf{M}_{\alpha,\alpha+2p+2q}}^2 \le (2p-1)!(2q-1)!\frac{\alpha+2\min\{p,q\}+1}{\alpha+1}$ | `isBergmanMultiplier_higherSchwarzian`, `theorem_th_d` | `DonaireAndExtremal` |
| Proposition 1.6 | Sharp Koebe Schwarzian norm (missing square repaired + literal disproof) | `prop_pro_sh_sq`, `prop_pro_sh_sqrt`, `not_prop_pro_sh_literal` | `MainTheorem` |
| Theorem 2.1 | Sharp Koebe multiplier norm $\|S_\kappa^{[p,q]}\|_{\mathbf{M}_{\alpha,\alpha+2p+2q}} = \sqrt{\mathcal{N}_{\alpha,p,q}}$ | `NConst`, `NConst_def`, `isBergmanMultiplier_higherSchwarzian_koebe`, `theorem_th_m_sq`, `theorem_th_m` | `Defs`, `MainTheorem` |
| Lemma 2.3 | Terminating Chu–Vandermonde identity ${}_2F_1(-n, a; c; 1) = (c-a)_n / (c)_n$ | `lemma_m`, `lemma_m_real` | `KoebeSchwarzian` |
| Lemma 2.4, `(2.1)`–`(2.2)` | Explicit polynomial formula for $S_\kappa^{[p,q]}(z)$ | `koebeSchwarzianCoeff`, `lemma_key_l` | `Defs`, `KoebeSchwarzian` |
| Lemma 2.6, `(2.3)`, `(2.4)` | Boundary asymptotic and uniform bound for $\|\sqrt{r} z^\Theta (1-rz^2)^{-\lambda}\|_\alpha^2$ | `lemma_l_2_asymp_base`, `lemma_l_2_asymp`, `lemma_l_2_asymp_pow`, `lemma_l_2_bdd` | `MainTheorem` |
| Lemma 2.8 | Radial dilation contraction $\|g_a\|_{\mathbf{M}_{\alpha,\beta}} \le \|g\|_{\mathbf{M}_{\alpha,\beta}}$ | `lemma_rec_1` | `MainTheorem` |
| Lemma 2.9 | Model multiplier norm (missing square repaired + literal disproof) | `lemma_rec_2_sq`, `lemma_rec_2_sqrt`, `not_lemma_rec_2_literal` | `MainTheorem` |
| `(2.10)` & Section 2 | Pointwise bound $|S_\kappa^{[p,q]}(z)| \le \frac{(p+q-1)!}{|1-z^2|^{p+q}}$ & partial-fraction decomposition | `koebe_higherSchwarzian_norm_le`, `koebe_higherSchwarzian_norm_le_all`, `koebe_higherSchwarzian_partialFrac`, `koebe_higherSchwarzian_norm_sq_lower` | `KoebeSchwarzian` |
| Lemma 3.2 & Remark 3.1 | Slice estimate for $G_f^{[p,q]}(\cdot, w)$ and Koebe diagonal series identity | `lemma_d_l_sharp`, `lemma_d_l`, `donairePqSeries_identity` | `DonaireAndExtremal` |
| Proposition 3.4, `(3.2)` | Growth-space bound $\|S_f^{[p,q]}\|_{\mathcal{B}_{p+q}} \le \sqrt{(2p-1)!(2q-1)!}$ | `higherSchwarzianGrowth`, `norm_higherSchwarzian_mul_rpow_le`, `prop_last_p` | `DonaireAndExtremal` |
| Remark 3.5 | Koebe extremality $\|S_\kappa^{[p,q]}\|_{\mathcal{B}_{p+q}} = (p+q-1)!$ and strict gap for $p \ne q$ | `koebe_higherSchwarzian_growthNorm`, `sqrt_factorial_gt_factorial` | `DonaireAndExtremal` |
| Question 3.6 | Open question on sharpening `(3.2)` to $(p+q-1)!$ for $p \ne q$ | `sharpHigherSchwarzianGrowthQuestion`, `sharpHigherSchwarzianGrowthQuestion_def` | `DonaireAndExtremal` |
