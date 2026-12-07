# Limit Theorems for $\theta$-Expansions and the Failure of the Strong Law (`arXiv:2601.13296v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All citations below refer to the compiled source `RSL-2025.tex` of
Andreas Rusu, Gabriela Ileana Sebe, and Dan Lascu, *Limit Theorems for $\theta$-expansions and the
Failure of the Strong Law* (`arXiv:2601.13296v1`, 2026-01-19). Every item is accompanied by a
compiling Lean 4 counterexample on genuine carriers in `Papers/arxiv_2601_13296/Errata.lean` and by
the corresponding amended statement or complete proof in the formalization.

### 1. Non-Termination Condition for Infinite $\theta$-Expansions (`RSL-2025.tex:82-91`)

- **Compiled source**: Section 1.1 (`RSL-2025.tex:82-91`, `arXiv:2601.13296v1`) states that the
  generalized Gauss map $T_\theta$ generates a unique infinite $\theta$-expansion
  $x = [\ell_1(x), \ell_2(x), \ell_3(x), \dots]_\theta$ with $\ell_n(x) \ge m$ for every
  $n \ge 1$ for *any irrational $x \in (0, \theta]$* (where $\theta \in (0, 1)$ is irrational with
  $\theta^2 = 1/m$ and $m$ non-square).
- **Note**: When $\theta = 1/\sqrt{m}$ is irrational, points of the form $x = q\theta$ with
  $q \in \mathbb{Q} \cap (0, 1]$ are irrational real numbers in $(0, \theta]$, yet $x/\theta \in
  \mathbb{Q}$ so the orbit of $x$ under $T_\theta$ reaches $0$ in finitely many steps and the
  expansion terminates. In particular, at $m = 2$, $\theta = 1/\sqrt{2} \in (0, 1)$, and
  $x = \theta / 2 = 1 / (2\sqrt{2}) \in (0, \theta]$, both $\theta$ and $x$ are irrational, yet
  $1 / (\theta x) = 4$, giving $\ell_1(x) = 4$, $T_\theta(x) = 0$, $T_\theta^n(x) = 0$ for all
  $n \ge 1$, and the finite expansion $x = 1 / (4\theta)$, so the second digit
  $\ell_2(x) = \lfloor 1 / (\theta T_\theta(x)) \rfloor$ is undefined.
- **Compiling counterexample**:
  `Papers.arxiv_2601_13296.erratum_irrational_terminating_expansion` in
  `Papers/arxiv_2601_13296/Errata.lean`.
- **Formalized statement**: Non-termination, $\ell_n(x) \ge m$ for all $n \ge 1$, convergence of
  finite convergents to $x$, and uniqueness of the infinite $\theta$-expansion hold under the sharp
  hypothesis $x / \theta \notin \mathbb{Q}$ (`Irrational (x / θ)`), proved in
  `Papers.arxiv_2601_13296.theta_expansion_of_irrational` and
  `Papers.arxiv_2601_13296.theta_expansion_unique`
  (`Papers/arxiv_2601_13296/DigitDistribution.lean`).

### 2. Unbounded Intermediate Sum in the Bounded Distortion Argument (`RSL-2025.tex:346-352`)

- **Compiled source**: In the proof of Proposition 2.3 (part (c),
  `RSL-2025.tex:346-352`, `arXiv:2601.13296v1`), the text derives
  $$
    \bigl|\log |(T_\theta^n)'(x)| - \log |(T_\theta^n)'(y)|\bigr|
    \le 2 C_1 |T_\theta^n(x) - T_\theta^n(y)| \sum_{j=0}^{n-1} \theta (i_{j+1} + 1) \beta^{-(n-j)}
  $$
  (with $\beta = 1 / \theta^2 = m > 1$) and states that the sum
  $\sum_{j=0}^{n-1} \theta (i_{j+1} + 1) \beta^{-(n-j)}$ is uniformly bounded in $n$ and in the
  cylinder $(i_1, \dots, i_n)$.
- **Note**: Because the digits $i_{j+1} \ge m$ are unbounded across cylinders, the sum is
  not uniformly bounded over admissible cylinders: already at $n = 1$ with $m = 2$,
  $\theta = 1/\sqrt{2}$, $\beta = 2$, the single term $\theta (i_1 + 1) \beta^{-1} =
  (i_1 + 1) / (2\sqrt{2})$ grows without bound as $i_1 \to \infty$.
- **Compiling counterexample**:
  `Papers.arxiv_2601_13296.erratum_distortion_sum_unbounded` in
  `Papers/arxiv_2601_13296/Errata.lean`.
- **Complete proof of the target claim**: Both the bounded distortion inequality (Equation (2.2))
  and Proposition 2.3 hold as stated. Using the exact Möbius cylinder
  parametrization $x = \theta \varphi_{m, a, n}(t)$, the formalization proves Equation (2.2)
  with the explicit uniform constant $C_d = 4 / \theta$ in
  `Papers.arxiv_2601_13296.bounded_distortion_iterate_thetaGaussMap`, and proves exponential
  $\psi$-mixing in `Papers.arxiv_2601_13296.psiMixing_thetaGaussMap`
  (`Papers/arxiv_2601_13296/PsiMixing.lean`).

### 3. Convergence in Probability vs. Almost-Sure Convergence in Section 4 (`RSL-2025.tex:572-579`)

- **Compiled source**: In Section 4 (`RSL-2025.tex:572-579`,
  `arXiv:2601.13296v1`), the text notes that Theorem 1.3 gives
  $S_{n,\theta} / (n \log n) \xrightarrow{\gamma_\theta} 1 / \log(1 + \theta^2)$ in probability and
  concludes that to prove the *almost-sure* limit of Theorem 1.4, it
  suffices to establish convergence in probability $L_{n,\theta} / (n \log n) \xrightarrow{\gamma_\theta} 0$
  (Lemma 4.1).
- **Note**: Convergence in $\gamma_\theta$-probability does not imply $\gamma_\theta$-almost
  sure convergence; for instance, the typewriter sequence of indicators on $[0, \theta]$ converges
  to $0$ in $\gamma_\theta$-probability while diverging at every point of $[0, \theta]$.
- **Compiling counterexample**:
  `Papers.arxiv_2601_13296.erratum_converge_in_prob_not_ae` in
  `Papers/arxiv_2601_13296/Errata.lean`.
- **Complete proof of Theorem 1.4**: Theorem 1.4 holds almost surely
  as stated. The formalization proves Lemma 4.1 (`tendsto_measure_thetaDigitMax_div_gt`) and supplies
  a full almost-sure proof of Theorem 1.4 in `Papers.arxiv_2601_13296.diamond_vaaler_strong_law`
  (`Papers/arxiv_2601_13296/DiamondVaaler.lean`), combining $\psi$-mixing double-exceedance
  Borel–Cantelli estimates at level $b_k = \lfloor n_k (\log n_k)^{3/4} \rfloor$ along geometric
  subsequences $n_k = \lfloor (1 + \delta)^k \rfloor$, Chebyshev's inequality with the $\psi$-mixing
  variance bound, monotonicity of $S_{n,\theta} - L_{n,\theta}$, and countable intersection over
  $\delta = 1 / (r + 1)$.

### 4. Alternative Denominator Bound in Section 5.2 (`RSL-2025.tex:774-775`)

- **Compiled source**: In Section 5.2 (`RSL-2025.tex:772-776`, `arXiv:2601.13296v1`), from
  $a(p + k) \ge a(p)$ for $k \ge 1$ the text writes both
  $1 / \sqrt{a(p) a(p + k)} \le 1 / a(p)$ and
  $1 / \sqrt{a(p) a(p + k)} \le 1 / (a(p))^{3/2}$ (while observing on line 787 that the first bound
  already suffices). In addition, lines 726 and 798 deduce almost-sure convergence of
  $\sum_{n=1}^\infty X_n / a(n)$ directly from $L^2$ convergence of the series.
- **Note**: For $a(p) > 1$ and $a(p + k) < a(p)^2$, the second inequality
  $1 / \sqrt{a(p) a(p + k)} \le 1 / (a(p))^{3/2}$ fails; for example, with the regular convergent
  norming sequence $a(n) = n^2$ at $p = 2, k = 1$, $1 / \sqrt{4 \cdot 9} = 1/6 > 1/8 = 1 / 4^{3/2}$.
  (Separately, line 713 writes $\mathbb{E}[\ell_n^*] = \mathbb{E}[\ell_1^*]$, whereas by
  stationarity $\mathbb{E}[\ell_n^*] = \mathbb{E}[\ell_1 \cdot \mathbf{1}_{\{\ell_1 \le a(n)\}}]$,
  which depends on $n$ through $a(n)$ as used immediately on line 715.)
- **Compiling counterexample**:
  `Papers.arxiv_2601_13296.erratum_cov_denominator_three_halves` in
  `Papers/arxiv_2601_13296/Errata.lean`.
- **Complete proof of Theorem 1.7**: Theorem 1.7 holds as stated. Using the
  valid bound $1 / \sqrt{a(p) a(p + k)} \le 1 / a(p)$ for Equation (5.3)
  (`summable_covariance_truncDigitAt_div_prod`) and bridging $L^2$ summability to almost-sure
  series convergence via Ottaviani's maximal inequality on $\psi$-mixing residue classes
  (`ProbabilityTheory.IsPsiMixing.ae_tendsto_sum_of_summable_variance`), followed by Kronecker's
  lemma, `Papers.arxiv_2601_13296.failure_of_strong_law`
  (`Papers/arxiv_2601_13296/StrongLawFailure.lean`) proves both branches completely under standard
  Lean axioms.

## Source & Attribution

- **Title**: *Limit Theorems for $\theta$-expansions and the Failure of the Strong Law*
- **Author(s)**: Andreas Rusu, Gabriela Ileana Sebe, Dan Lascu
- **Copyright**: Copyright © 2026 Andreas Rusu, Gabriela Ileana Sebe, Dan Lascu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.13296 (`arXiv:2601.13296v1`, 2026-01-19); arXiv `math.NT` (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization proves all definitions, lemmas, propositions, remarks, and main theorems of
`RSL-2025.tex` (`arXiv:2601.13296v1`) in Lean 4 **under standard
Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external axiom pillars and no
unproved hypotheses.

All paper-specific declarations live inside `namespace Papers.arxiv_2601_13296` and are exported
via `Papers/arxiv_2601_13296.lean`. The formalization states the dynamical system and limit theorems
directly on canonical shared `Mathlib`, `TauCeti`, and `PaperLib` carriers, using the exact
linear conjugacy $y \mapsto \theta y$ between the generalised Gauss system $(T_m, \mu_m)$ on
$[0, 1]$ and the $\theta$-expansion system $(T_\theta, \gamma_\theta)$ on $[0, \theta]$ for
$\theta > 0$ with $\theta^2 = 1/m$ ($m \in \mathbb{N}_+$, strictly generalizing $\theta \in (0, 1)$
to include the classical Gauss case $m = 1, \theta = 1$).

See `## Formalization Notes` for four verified statement and proof-step notes in `arXiv:2601.13296v1`,
each paired with a compiling counterexample in `Papers/arxiv_2601_13296/Errata.lean` and the
corresponding complete proof or sharp amended statement.

## Section-to-Module Mapping

| Paper section / result (`RSL-2025.tex`) | Lean module | Main declarations (`Papers.arxiv_2601_13296.*`) |
|:--- |:--- |:--- |
| §1.1 Def. 1.1, Eq. (1.1), Def. 1.2, $S_{n,\theta}$, $L_{n,\theta}$ | `Defs.lean` | `thetaGaussMap`, `thetaDigit`, `thetaCylinder1`, `thetaDigitSum`, `thetaDigitMax`, `thetaGaussDensity`, `thetaGaussMeasure`, `isProbabilityMeasure_thetaGaussMeasure` |
| §1.1 $\theta$-expansion, Remark 1.6, §2.1 Lemma 2.1 & Remark 2.2 | `DigitDistribution.lean` | `thetaGaussMeasure_eq_map_mul`, `measurePreserving_thetaGaussMap`, `ergodic_thetaGaussMap`, `theta_expansion_of_irrational`, `theta_expansion_unique`, `thetaGaussMeasure_real_thetaDigit_ge`, `thetaGaussMeasure_real_thetaDigit_ge_isEquivalent`, `not_integrable_thetaDigit_one`, `theta_expansion_system_witness` |
| §2.2 Prop. 2.3 (Eqs. (2.1)–(2.2)) & §3 Prop. 3.3 | `PsiMixing.lean` | `one_lt_abs_deriv_thetaGaussMap`, `bijOn_thetaGaussMap_thetaCylinder1`, `thetaGaussDensity_bounds`, `bounded_distortion_iterate_thetaGaussMap`, `isPsiMixing_thetaDigit`, `psiMixing_thetaGaussMap`, `psiMixing_covariance_bound`, `psiMixing_covariance_bound_stationary` |
| §3 Lemma 3.1, Lemma 3.2, Lemma 3.4, **Theorem 1.3** | `Khinchine.lean` | `truncDigit`, `truncDigitSum`, `remainderDigitSum`, `integral_truncDigit_isEquivalent`, `tendsto_measureReal_remainderDigitSum_div_gt`, `variance_truncDigitSum_le`, `tendsto_measureReal_truncDigitSum_div_sub_gt`, `khinchine_weak_law`, `khinchine_weak_law_real` |
| §4 Lemma 4.1, **Theorem 1.4** | `DiamondVaaler.lean` | `tendsto_measure_thetaDigitMax_div_gt`, `tendsto_measureReal_thetaDigitMax_div_gt`, `truncDigitSum_sub_le_sub_max_and_le`, `measureReal_two_digits_gt_le`, `diamond_vaaler_strong_law`, `diamond_vaaler_strong_law_Icc`, `diamond_vaaler_strong_law_witness` |
| §5 Cases 1–2, Remark 1.9, **Theorem 1.7** | `StrongLawFailure.lean` | `ae_frequently_le_thetaDigitSum_div`, `ae_limsup_thetaDigitSum_div_eq_top`, `kronecker_lemma`, `tendsto_sum_integral_truncDigitAt_div_zero`, `summable_variance_truncDigitAt_div_sq`, `summable_covariance_truncDigitAt_div_prod`, `ae_tendsto_centered_truncSumAt_div_zero`, `ae_tendsto_thetaDigitSum_div_zero`, `failure_of_strong_law`, `failure_of_strong_law_witness` |
| Compiling counterexamples for `## Formalization Notes` | `Errata.lean` | `erratum_irrational_terminating_expansion`, `erratum_distortion_sum_unbounded`, `erratum_converge_in_prob_not_ae`, `erratum_cov_denominator_three_halves` |

## Shared Library Modules Added

To support the proof chain cleanly on canonical shared carriers without duplicating general
ergodic-theoretic or probabilistic infrastructure inside the paper namespace, two paper-independent
library modules were added under standard Lean axioms:

- `PaperLib.Algebra.GeneralisedGaussKuzmin.DigitMixing`: generalised continuants, Möbius
  cylinder parametrization, uniform $8$-Lipschitz cylinder Jacobian, and full multiplicative
  $\psi$-mixing (`GenContFract.isPsiMixing_genGaussDigit`) for all integer scales $N \ge 1$.
- `PaperLib.Probability.CentralLimitTheorem.PsiMixingLaws`: $L^2$ covariance inequalities,
  right-infinite tail-block extension, Kolmogorov zero–one law, divergent second Borel–Cantelli
  theorem, finite-sum variance bound, Ottaviani maximal inequality, and almost-sure $L^2$ series
  convergence for multiplicatively $\psi$-mixing processes (`ProbabilityTheory.IsPsiMixing`).

## Building

```bash
lake build
```
