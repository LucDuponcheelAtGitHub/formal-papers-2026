# Formalization of `arXiv:2604.26026`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

> Idir Arab, Milto Hadjikyriakou, Paulo Eduardo Oliveira,
> *Stochastic Ordering of Dependent Systems under Transformation Models and Archimedean Copulas*,
> `arXiv:2604.26026` (2026).

## Scope

All compiled definitions, constructions, lemmas, propositions, theorems, corollaries, and examples
of `arXiv:2604.26026` are formalized inside `namespace Papers.arxiv_2604_26026` and exported by
`Papers/arxiv-2604.26026.lean`, proved solely under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

Seven minor discrepancies in the compiled source are documented in
[Formalization Notes](#formalization-notes), each accompanied by a compiling genuine-carrier counterexample in
`Papers/arxiv-2604.26026/Errata.lean` together with the corresponding sharp repaired statement.
In `general.tex:547-582`, the compiled source references an auxiliary figure `examp1.png`
illustrating the sign change of the Schur–Ostrowski expression for the 2-out-of-3 Clayton(1)
exponential system; the underlying mathematical non-Schur and sign-change statements are proved
analytically in `Papers/arxiv-2604.26026/KOutOfN.lean`.

## Module Map

### Paper Modules (`Papers/arxiv-2604.26026/`)

* **`Papers/arxiv-2604.26026.lean`**: root export module.
* **`Papers/arxiv-2604.26026/TransformModels.lean`**: distorted probability laws via
  `StieltjesFunction.measure`, transformation functionals `phrTransform` ($T_e$), `prhrTransform`
  ($T_c$), and `omoTransform` ($T_o$), derivative and monotonicity identities, and standard
  exponential baseline formulas.
* **`Papers/arxiv-2604.26026/ParallelAndSeries.lean`**:
  - Section 3.1 parallel systems: `parallelSystemLaw`, coordinatewise dominance (`thm:main0`,
    `parallel_stochDom_of_le_of_monotone`, `parallel_stochDom_of_le_of_antitone`), Remark
    (`monotoneOn_cdf_iff_stochDom_antitoneOn`), majorization dominance (`thm:main1`,
    `parallel_stochDom_of_majorizedBy`), $K_2$-ratio corollary (`cor:main1`,
    `parallel_stochDom_of_majorizedBy_VStar`), Clayton exponential example (`ex:exp`,
    `parallel_clayton_exp_stochDom_of_le`, `parallel_clayton_exp_stochDom_of_majorizedBy`), and
    box-constrained simplex extrema (`cor:boxconst`, `parallel_boxSimplex_extremal`).
  - Section 3.2 series systems: `seriesSystemLaw`, coordinatewise dominance (`thm:main0min`,
    `series_stochDom_of_le_of_antitone`, `series_stochDom_of_le_of_monotone`), majorization
    dominance (`thm:main1min`, `series_stochDom_of_majorizedBy` and dual
    `series_stochDom_of_majorizedBy_monotone_V`), $K_1$-ratio corollary (`cor:main1min`,
    `series_stochDom_of_majorizedBy_VStar`), and sharp repaired box-constrained simplex extrema
    (`series_boxSimplex_extremal_of_antitone_VStar`,
    `series_boxSimplex_extremal_of_monotone_VStar`).
* **`Papers/arxiv-2604.26026/KOutOfN.lean`**:
  - Section 3.3 $(n - k)$-out-of-$n$ systems: Lemma `dif_gen` (`iterForwardDiff_expansion_eq`,
    `iterForwardDiff_integral_eq`), Proposition `prop:heterogeneous-n-k`
    (`cdf_kOutOfNSystemLaw_eq_kOutOfNArchimedeanCdf`), Proposition `heterogeneous-derivative`
    (`coordDeriv_kOutOfNArchimedeanCdf`), Proposition `heterogeneous-difference`
    (`coordDeriv_kOutOfNArchimedeanCdf_eq_finsetForwardDiff`), Corollary `heterogeneous-sign`
    (unconditional weak sign theorems and strict sign equality
    `sign_coordDeriv_kOutOfNArchimedeanCdf_eq_sign_deriv`), Theorem
    `thm:heterogeneous-coordinatewise-comparison` (`kOutOfN_stochDom_of_le_of_monotone`,
    `kOutOfN_stochDom_of_le_of_antitone`), and the 2-out-of-3 Clayton(1) exponential non-Schur
    example (`twoOutOfThree_claytonOne_exp_not_schurConvex_and_not_schurConcave`,
    `twoOutOfThree_claytonOne_exp_schurOstrowski_sign_change`).
* **`Papers/arxiv-2604.26026/CopulaExamples.lean`**:
  - Section 2: Lemma `cop` (`archimedeanCopula_le_of_superadditive`), Example 1 (independence vs.
    Clayton, Frank, Gumbel, AMH), Example `ex:fams` (same-family concordance monotonicity across
    Clayton, Frank, Gumbel, AMH), Theorem `MO1` (`schurConvex_iff_symmetric_and_ostrowski`,
    `schurConcave_iff_symmetric_and_ostrowski`), and verified Table 2 identities (`table2_*`).
* **`Papers/arxiv-2604.26026/PhrPrhr.lean`**:
  - Section 4.1 PHR model: parallel coordinatewise and majorization (`prop:exp-parallel`), series
    coordinatewise and repaired majorization (`prop:seriesPHR` for positive and negative
    parameter regimes), and $(n - k)$-out-of-$n$ coordinatewise comparisons.
  - Section 4.2 PRHR model: parallel coordinatewise and majorization (`prop:exp-parallel-c`),
    series coordinatewise, and $(n - k)$-out-of-$n$ coordinatewise comparisons.
* **`Papers/arxiv-2604.26026/Omo.lean`**:
  - Section 4.3 oMO model: parallel coordinatewise and majorization (`prop:parallel`), repaired
    completely monotone drift-generator example (`sqrtDriftGen`,
    `omo_parallel_sqrtDrift_gumbel_stochDom`), exact Gumbel–AMH super-additivity characterization
    (`gumbel_amh_superadditive_iff`), repaired series coordinatewise (`omo_series_stochDom_of_le`),
    series majorization (`prop:seriesoMO`), and $(n - k)$-out-of-$n$ coordinatewise comparisons.
* **`Papers/arxiv-2604.26026/Errata.lean`**:
  - Genuine-carrier counterexamples for all seven discrepancies listed in [Formalization Notes](#formalization-notes)
    and intended-domain joint non-vacuity witnesses (`nonvacuous_parallel_phr_clayton_witness`,
    `nonvacuous_series_omo_clayton_witness`, `nonvacuous_kOutOfN_phr_witness`).

### Reusable Library Modules (`PaperLib/`)

* `PaperLib.Analysis.Convex.SchurOstrowski`: Schur–Ostrowski criteria on product domains and
  box-constrained simplex extremal majorization extending `Majorization.IsSchurConvexOn`.
* `PaperLib.NumericalAnalysis.FiniteDifference.IteratedForwardDiff`: basepoint iterated forward
  differences, subset-coefficient inclusion-exclusion identities, and box-integral formulas.
* `PaperLib.Probability.Copula.Multivariate.OrderStatistics`: CDFs of order statistics
  (`X_{n:n}`, `X_{1:n}`, and `X_{k:n}`) for copula- and survival-copula-coupled random vectors.
* `PaperLib.Probability.Copula.Archimedean.Multivariate`: McNeil–Nešlehová $d$-monotone
  multivariate Archimedean copulas, generalized inverses, differentiability, and Li–Fang
  concordance ordering.
* `PaperLib.Probability.Copula.Archimedean.{Clayton,FrankMultivariate,Gumbel,AmhMultivariate}`:
  multivariate Archimedean generator families, complete / finite-order $d$-monotonicity,
  closed-form inverses and derivatives, and concordance ordering.

## Source & Attribution

- **Title**: *Stochastic Ordering of Dependent Systems under Transformation Models and Archimedean Copulas*
- **Author(s)**: Idir Arab, Milto Hadjikyriakou, Paulo Eduardo Oliveira
- **Copyright**: Copyright © 2026 Idir Arab, Milto Hadjikyriakou, Paulo Eduardo Oliveira (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.26026 (`arXiv:2604.26026v1`); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

Source: Idir Arab, Milto Hadjikyriakou, Paulo Eduardo Oliveira,
*Stochastic Ordering of Dependent Systems under Transformation Models and Archimedean Copulas*,
`arXiv:2604.26026` (2026).

All discrepancies below are compiled claims in `arXiv:2604.26026` verified against
all standing hypotheses. Every discrepancy has a compiling counterexample on genuine probability
measures and valid Archimedean copula generators in
`Papers/arxiv-2604.26026/Errata.lean` (proved under standard Lean axioms) together with the
corresponding sharp repaired theorem.

### 1. Series box-constrained simplex corollary (`general.tex:226-243`)

* **Printed statement**: Under the assumption that $\bar{V}^*(\beta) =
  \frac{\partial}{\partial\beta}\bar{T}(\beta, F)(x) / (\bar{T}(\beta, F)(x)\,
  K(\phi(\bar{T}(\beta, F)(x))))$ is decreasing (antitone) in $\beta$ (the hypothesis of
  Corollary `cor:main1min`), the corollary states
  $X_{1:n}(\boldsymbol{\alpha}^*) \le_{\mathrm{st}} X_{1:n}(\boldsymbol{\alpha}) \le_{\mathrm{st}}
  X_{1:n}(\bar{\boldsymbol{\alpha}})$, where $\bar{\boldsymbol{\alpha}} \prec \boldsymbol{\alpha}
  \prec \boldsymbol{\alpha}^*$.
* **Discrepancy**: For series systems, Corollary `cor:main1min` implies that the survival function
  $\beta \mapsto \bar{F}_{X_{1:n}}(x) = \psi(\sum_i \phi(\bar{T}(\beta_i, F)(x)))$ is
  Schur-convex when $\bar{V}^*$ is decreasing, so $\bar{\boldsymbol{\alpha}} \prec \boldsymbol{\alpha}
  \prec \boldsymbol{\alpha}^*$ yields
  $X_{1:n}(\bar{\boldsymbol{\alpha}}) \le_{\mathrm{st}} X_{1:n}(\boldsymbol{\alpha}) \le_{\mathrm{st}}
  X_{1:n}(\boldsymbol{\alpha}^*)$ — the reverse direction of the printed inequalities.
* **Counterexample**: `Papers.arxiv_2604_26026.erratum_series_boxSimplex_counterexample`
  ($n = 2$, $[a, b] = [1, 3]$, $c = 4$, $\boldsymbol{\alpha}^* = (1, 3)$,
  $\bar{\boldsymbol{\alpha}} = (2, 2)$, independence copula $\psi(t) = e^{-t}$, oMO
  transformation with $\theta = 1$, and standard exponential baseline; at $x = \log 2$,
  $\bar{F}_{X_{1:2}(\boldsymbol{\alpha}^*)}(x) = 1/8 > 1/9 =
  \bar{F}_{X_{1:2}(\bar{\boldsymbol{\alpha}})}(x)$).
* **Repair**: Both sharp directions are proved in
  `Papers.arxiv_2604_26026.series_boxSimplex_extremal_of_antitone_VStar` (when $\bar{V}^*$ is
  antitone: $X_{1:n}(\bar{\boldsymbol{\alpha}}) \le_{\mathrm{st}} X_{1:n}(\boldsymbol{\alpha})
  \le_{\mathrm{st}} X_{1:n}(\boldsymbol{\alpha}^*)$) and
  `Papers.arxiv_2604_26026.series_boxSimplex_extremal_of_monotone_VStar` (when $\bar{V}^*$ is
  monotone: $X_{1:n}(\boldsymbol{\alpha}^*) \le_{\mathrm{st}} X_{1:n}(\boldsymbol{\alpha})
  \le_{\mathrm{st}} X_{1:n}(\bar{\boldsymbol{\alpha}})$).

### 2. Strict sign equality in Corollary `heterogeneous-sign` (`general.tex:470-482`)

* **Printed statement**: Assuming $\psi$ is $d$-monotone with $d \ge k + 3$ (`general.tex:471`),
  Corollary `heterogeneous-sign` asserts strict sign equality
  $\operatorname{sgn}(\partial_{\alpha_\ell} F_{X_{n-k:n}}(x)) =
  \operatorname{sgn}(\partial_{\alpha_\ell} T(\alpha_\ell, F)(x))$.
* **Discrepancy**: For a non-strict $d$-monotone generator whose support is finite,
  $(-1)^{k+1} \psi^{(k+1)}$ can vanish identically on the box of integration, making
  $\partial_{\alpha_\ell} F_{X_{n-k:n}}(x) = 0$ even while
  $\partial_{\alpha_\ell} T(\alpha_\ell, F)(x) > 0$.
* **Counterexample**: `Papers.arxiv_2604_26026.erratum_heterogeneous_sign_counterexample`
  ($n = 3$, $k = 1$, $d = 4$, Clayton generator with $\gamma = -1/3$, PHR transformation,
  standard exponential baseline, $\boldsymbol{\alpha} = (1, 1, 1)$, $x = -\log(26/27)$, where
  $F(x) = 1/27$).
* **Repair**: Unconditional weak sign agreement (which suffices for
  Theorem `thm:heterogeneous-coordinatewise-comparison`) is proved in
  `Papers.arxiv_2604_26026.coordDeriv_kOutOfNArchimedeanCdf_nonneg_of_deriv_nonneg`,
  `Papers.arxiv_2604_26026.coordDeriv_kOutOfNArchimedeanCdf_nonpos_of_deriv_nonpos`, and
  `Papers.arxiv_2604_26026.mul_coordDeriv_kOutOfNArchimedeanCdf_nonneg`; strict sign equality
  under the sharp condition $(-1)^{k+1} \psi^{(k+1)} > 0$ on $(0, \infty)$ is proved in
  `Papers.arxiv_2604_26026.sign_coordDeriv_kOutOfNArchimedeanCdf_eq_sign_deriv`.

### 3. Series PHR majorization direction and generator roles (`phr.tex:70-84`, `prop:seriesPHR`)

* **Printed statement**: Under $\boldsymbol{\beta} \succeq^m \boldsymbol{\alpha}$
  ($\boldsymbol{\alpha} \prec \boldsymbol{\beta}$), super-additivity of $\phi_2 \circ \psi_1$,
  and $3$-monotonicity of $\psi_2$, Proposition `prop:seriesPHR` claims
  $X_{1:n} \le_{\mathrm{st}} Y_{1:n}$ for Clayton ($\gamma_1 > 0$), Frank
  ($\gamma_1 \in \mathbb{R}$, `phr.tex:77`), Gumbel ($\gamma_1 \ge 1$), and AMH
  ($\gamma_1 > 0$, `phr.tex:81`, restricted to $(0, 1)$ by Table 1).
* **Discrepancy**: In the PHR model, $\bar{T}_e(\beta, F)(x) = (1 - F(x))^\beta$, so
  $\partial_\beta \bar{T}_e(\beta, F)(x) / \bar{T}_e(\beta, F)(x) = \log(1 - F(x)) < 0$ for
  $F(x) \in (0, 1)$. For all four positive-parameter copula families (Clayton $\gamma_1 > 0$,
  Frank $\gamma_1 > 0$, Gumbel $\gamma_1 \ge 1$, AMH $\gamma_1 \in (0, 1)$), $\bar{V}^*(\beta)$
  is therefore increasing rather than decreasing in $\beta$, which flips the required majorization
  direction from $\boldsymbol{\beta} \succeq^m \boldsymbol{\alpha}$ to
  $\boldsymbol{\alpha} \succeq^m \boldsymbol{\beta}$ ($\boldsymbol{\beta} \prec
  \boldsymbol{\alpha}$). (By contrast, for negative $d$-monotone Frank parameters $\gamma_1 < 0$,
  the printed direction $\boldsymbol{\alpha} \prec \boldsymbol{\beta}$ does hold.) In addition,
  Theorem `thm:main1min` applies Schur-monotonicity to $\psi_1$ (not $\psi_2$), so $3$-monotonicity
  is needed for $\psi_1$ (automatic for positive parameters), and in the proof for Frank
  (`phr.tex:96`), the derivative of $\bar{S}_e$ carries a factor $-\gamma_1$.
* **Counterexamples**: All four positive-parameter cases are refuted on genuine probability laws
  with $n = 2$, $\boldsymbol{\alpha} = (2, 2) \prec (1, 3) = \boldsymbol{\beta}$, $\psi_1 = \psi_2$,
  and standard exponential baseline in
  `Papers.arxiv_2604_26026.erratum_seriesPHR_clayton_counterexample`,
  `Papers.arxiv_2604_26026.erratum_seriesPHR_frank_counterexample`,
  `Papers.arxiv_2604_26026.erratum_seriesPHR_gumbel_counterexample`, and
  `Papers.arxiv_2604_26026.erratum_seriesPHR_amh_counterexample`.
* **Repair**: Proved for all four positive-parameter families under
  $\boldsymbol{\beta} \prec \boldsymbol{\alpha}$ in
  `Papers.arxiv_2604_26026.phr_series_clayton_stochDom_of_majorizedBy`,
  `Papers.arxiv_2604_26026.phr_series_frank_stochDom_of_majorizedBy`,
  `Papers.arxiv_2604_26026.phr_series_gumbel_stochDom_of_majorizedBy`, and
  `Papers.arxiv_2604_26026.phr_series_amh_stochDom_of_majorizedBy`, and for the negative
  $d$-monotone parameter regimes under $\boldsymbol{\alpha} \prec \boldsymbol{\beta}$ in
  `Papers.arxiv_2604_26026.phr_series_clayton_neg_stochDom_of_majorizedBy`,
  `Papers.arxiv_2604_26026.phr_series_frank_neg_stochDom_of_majorizedBy`, and
  `Papers.arxiv_2604_26026.phr_series_amh_neg_stochDom_of_majorizedBy`.

### 4. Gaussian-damped generator example (`omo.tex:129-135`)

* **Printed statement**: The example takes $\psi_1(t) = \exp(-t - c t^2)$ ($c > 0$) as a
  completely monotone Archimedean generator to compose with a Gumbel generator $\psi_2$.
* **Discrepancy**: For every $c > 0$, $t \mapsto \exp(-t - c t^2)$ is strictly log-concave
  ($(\log \psi_1)''(t) = -2c < 0$), whereas every non-zero completely monotone function is
  log-convex by Bernstein's theorem; in fact for $c > 1/2$, $\psi_1''(0^+) = 1 - 2c < 0$, so
  $\psi_1$ is not even convex ($2$-monotone) near $0$.
* **Counterexamples**: `Papers.arxiv_2604_26026.erratum_exp_neg_quad_not_completelyMonotone`
  (for all $c > 0$) and `Papers.arxiv_2604_26026.erratum_exp_neg_quad_not_convex_of_gt_half`
  (for all $c > 1/2$).
* **Repair**: Replacing the quadratic exponent with the Bernstein function $t \mapsto t + c t^{1/2}$
  yields the genuinely completely monotone generator $\psi_1(t) = \exp(-t - c t^{1/2})$ ($c > 0$),
  for which $\phi_{\mathrm{Gu}(\gamma_2)} \circ \psi_1$ is super-additive for all $\gamma_2 \ge 2$
  and gives the intended parallel oMO stochastic dominance theorem
  (`Papers.arxiv_2604_26026.isArchimedeanGenerator_sqrtDriftGen`,
  `Papers.arxiv_2604_26026.isSuperadditiveOnIci_gumbelInv_comp_sqrtDriftGen`,
  `Papers.arxiv_2604_26026.omo_parallel_sqrtDrift_gumbel_stochDom`).

### 5. Gumbel–AMH super-additivity example (`omo.tex:150-188`)

* **Printed statement**: The example claims that for the Gumbel generator $\psi_1(t) =
  \exp(-t^{1/\alpha})$ and the AMH generator $\psi_2$ ($\gamma_2 > 0$, i.e. $\gamma_2 \in (0, 1)$),
  $g_\alpha = \phi_2 \circ \psi_1$ is super-additive for all $\alpha \ge 1$ (`omo.tex:152-187`).
* **Discrepancy**: For every $\alpha > 1$ and $\gamma_2 \in (0, 1)$,
  $g_\alpha(t) \sim (1 - \gamma_2)^{-1} t^{1/\alpha}$ as $t \to 0^+$ with $1/\alpha < 1$, which
  implies $g_\alpha(2t) / (2 g_\alpha(t)) \to 2^{1/\alpha - 1} < 1$ as $t \to 0^+$. Thus
  $g_\alpha$ is never super-additive on $[0, \infty)$ for any $\alpha > 1$; super-additivity holds
  if and only if $\alpha = 1$.
* **Counterexample & exact characterization**:
  `Papers.arxiv_2604_26026.erratum_gumbel_amh_not_superadditive` and
  `Papers.arxiv_2604_26026.gumbel_amh_superadditive_iff`.

### 6. Coordinatewise series oMO super-additivity direction (`omo.tex:206-208`)

* **Printed statement**: The coordinatewise series oMO proposition assumes $\alpha_i \le \beta_i$
  and super-additivity of $\phi_2 \circ \psi_1$ while concluding
  $X_{1:n}(\boldsymbol{\alpha}) \ge_{\mathrm{st}} Y_{1:n}(\boldsymbol{\beta})$
  (i.e. $Y_{1:n}(\boldsymbol{\beta}) \le_{\mathrm{st}} X_{1:n}(\boldsymbol{\alpha})$).
* **Discrepancy**: Because $\bar{T}_o$ is antitone in $\beta$, Theorem `thm:main0min` for
  $Y_{1:n}(\boldsymbol{\beta}) \le_{\mathrm{st}} X_{1:n}(\boldsymbol{\alpha})$ under
  $\alpha_i \le \beta_i$ requires $C_{\psi_2} \le C_{\psi_1}$ on the survival copulas, which by
  Lemma `cop` holds when $\phi_1 \circ \psi_2$ (not $\phi_2 \circ \psi_1$) is super-additive
  (reversing the direction reverses the copula inequality and breaks
  $Y_{1:n}(\boldsymbol{\beta}) \le_{\mathrm{st}} X_{1:n}(\boldsymbol{\alpha})$ already when
  $\boldsymbol{\alpha} = \boldsymbol{\beta}$).
* **Counterexample**: `Papers.arxiv_2604_26026.erratum_omo_series_coordwise_counterexample`
  ($n = 2$, $\theta = 1$, $\boldsymbol{\alpha} = \boldsymbol{\beta} = (1, 1)$,
  $\psi_1 = \psi_{\Pi}$, $\psi_2 = \psi_{\mathrm{Cl}(1)}$, standard exponential baseline).
* **Repair**: Proved under super-additivity of $\phi_1 \circ \psi_2$ in
  `Papers.arxiv_2604_26026.omo_series_stochDom_of_le`.

### 7. Table 2 derivative and ratio entries (`applications.tex:20,30,33`)

* **Printed statements**: In Table 2 (`tab:Arch-fs`):
  1. Independence (`applications.tex:20`): $\psi'(t)$ is printed as $e^{-t}$ instead of $-e^{-t}$.
  2. Frank (`applications.tex:30`): $\psi'(t)$ is printed with an extra leading minus sign,
     $-\frac{1}{\gamma} \frac{e^{-t}(e^{-\gamma} - 1)}{e^{-t}(e^{-\gamma} - 1) + 1}$, instead of
     $\frac{1}{\gamma} \frac{e^{-t}(e^{-\gamma} - 1)}{e^{-t}(e^{-\gamma} - 1) + 1}$.
  3. Frank (`applications.tex:33`): $K(t) = -\psi(t)/\psi'(t)$ is printed as
     $-\frac{e^{-t}(e^{-\gamma} - 1)}{e^{-t}(e^{-\gamma} - 1) + 1}
     \log(e^{-t}(e^{-\gamma} - 1) + 1)$ (inverted and negated) instead of
     $\frac{e^{-t}(e^{-\gamma} - 1) + 1}{e^{-t}(e^{-\gamma} - 1)}
     \log(e^{-t}(e^{-\gamma} - 1) + 1)$.
* **Counterexamples**: `Papers.arxiv_2604_26026.erratum_table2_indep_deriv_ne`,
  `Papers.arxiv_2604_26026.erratum_table2_frank_deriv_ne`, and
  `Papers.arxiv_2604_26026.erratum_table2_frank_genRatioK_ne`.
* **Verified identities**: `Papers.arxiv_2604_26026.table2_indep_deriv`,
  `Papers.arxiv_2604_26026.table2_frank_deriv`, and
  `Papers.arxiv_2604_26026.table2_frank_genRatioK` (along with every other Table 2 entry in
  `Papers/arxiv-2604.26026/CopulaExamples.lean`).
