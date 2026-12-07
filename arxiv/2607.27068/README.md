# The Kaplan–Meier Estimator as a Limit Function of Efron's Self-Consistency Iterations

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Author**: Miroslav Bačák
- **Source**: `arXiv:2607.27068v2` (2026-07-30), `selfconsistency.tex`
- **MSC 2020**: Primary `62N02`; Secondary `47H10`
- **Umbrella module**: `Papers/arxiv-2607.27068.lean`

## Formalization Notes

The notes below record one statement discrepancy encountered while formalizing Miroslav Bačák,
*"The Kaplan–Meier estimator as a limit function of Efron's self-consistency iterations"*
(`arXiv:2607.27068v2`, `selfconsistency.tex`).

### 1. Example 3.3 ("Convergence issues", `selfconsistency.tex`, lines 291–295, `arXiv:2607.27068v2`)

#### Source Statement

For $m = 2$, $t_1 < t_2$, and $(\delta_1, \delta_2) = (1, 0)$, lines 292–294 state that on
$[t_2, \infty)$ one has $e(t) = 0$ and $\widehat{S}^{\mathrm{KM}}(t) = \frac{1}{2}$, while
$$\widehat{S}_k(t_2) = \frac{1}{2^{k-1}} \to 0 \quad (k \to \infty)$$
and, for $t \in (t_2, \infty)$,
$$\widehat{S}_k(t) = \frac{\widehat{S}_1(t)}{2^{k-1}} \to 0 \quad (k \to \infty).$$

#### Mathematical Analysis

On $[t_2, \infty)$, both $e(t) = 0$ and $\widehat{S}^{\mathrm{KM}}(t) = \frac{1}{2}$ hold as
stated (`Papers.arxiv_2607_27068.empiricalSurvival_fin_two_eq_zero_of_ge` and
`Papers.arxiv_2607_27068.kaplanMeier_fin_two_true_false_eq_half_of_ge`).

For Efron's iteration (2) on $[t_2, \infty)$, only the second observation ($i = 2$,
with $\delta_2 = 0$) contributes to the sum over $\{i : t_i \le t,\; \delta_i = 0\}$, giving
$$\widehat{S}_{k+1}(t) = \frac{1}{2}\,\frac{\widehat{S}_k(t)}{\widehat{S}_k(t_2)}, \qquad t \ge t_2$$
(`Papers.arxiv_2607_27068.efronMap_fin_two_true_false_of_ge`). Consequently:

- Whenever $\widehat{S}_1(t_2) > 0$, evaluating at $t = t_2$ yields $\widehat{S}_2(t_2) = \frac{1}{2}$,
  and at every subsequent step the factor of $\frac{1}{2}$ cancels against
  $\widehat{S}_k(t_2) = \frac{1}{2}$ in the denominator. Hence for all $k \ge 2$ (`1`-indexed) and
  all $t \ge t_2$, the iterates are stationary:
  $$\widehat{S}_k(t) = \frac{\widehat{S}_1(t)}{2 \widehat{S}_1(t_2)}, \qquad \widehat{S}_k(t_2) = \frac{1}{2} \to \frac{1}{2} = \widehat{S}^{\mathrm{KM}}(t_2) \ne 0.$$
- If $\widehat{S}_1(t_2) = 0$, then $\widehat{S}_1(t_2) = 0 \ne 1 = 2^{-(1-1)}$ at the initial step
  $k = 1$, while $\widehat{S}_k(t) = 0$ for all $k \ge 2$ and $t \ge t_2$.

Thus no starting function $\widehat{S}_1 : \mathbb{R} \to \mathbb{R}$ realizes the sequence
$\widehat{S}_k(t_2) = 2^{-(k-1)}$ for all $k \ge 1$.

#### Lean Counterexamples and Amended Results (`Papers/arxiv-2607.27068/Counterexamples.lean`)

- **Counterexamples**:
  - `Papers.arxiv_2607_27068.counterexample_efronIter_fin_two_true_false_logisticSurvival`: on any
    strictly ordered two-point dataset $t_0 < t_1$ (`Monotone t`, $m = 2 > 1$) with
    $\delta = (\mathrm{true}, \mathrm{false})$ and the smooth strictly positive survival function
    `logisticSurvival` ($x \mapsto (1 + e^x)^{-1}$), every `0`-indexed iterate from step $1$ onward
    satisfies `efronIter t ![true, false] logisticSurvival (k + 1) (t 1) = 1 / 2` for all
    $k \in \mathbb{N}$ (so the iterates at $t_1$ do not tend to $0$), and for every $x > t_1$ the
    iterates converge to the strictly positive limit
    $\mathrm{logisticSurvival}(x) / (2\,\mathrm{logisticSurvival}(t_1)) \ne 0$.
  - `Papers.arxiv_2607_27068.not_exists_efronIter_fin_two_true_false_eq_inv_two_pow`: no initial function
    $S_1 : \mathbb{R} \to \mathbb{R}$ satisfies
    `efronIter t ![true, false] S₁ k (t 1) = 1 / 2 ^ k` for all $k \in \mathbb{N}$.
- **Exact closed forms and qualitative repair**:
  - `Papers.arxiv_2607_27068.efronIter_fin_two_true_false_succ_of_ge_of_ne_zero` and
    `Papers.arxiv_2607_27068.efronIter_fin_two_true_false_succ_of_ge_of_eq_zero`: establish the exact
    stationary closed forms on $[t_1, \infty)$ in both cases $S_1(t_1) \ne 0$ and $S_1(t_1) = 0$.
  - `Papers.arxiv_2607_27068.exists_ge_not_tendsto_kaplanMeier_fin_two_true_false` and
    `Papers.arxiv_2607_27068.not_tendstoUniformlyOn_Ici_kaplanMeier_fin_two_true_false`: prove that the
    example's headline qualitative conclusion holds unconditionally — for **every** starting
    survival function $S_1$, there exists $x \in [t_1, \infty)$ at which Efron's iterates fail to
    converge to $\widehat{S}^{\mathrm{KM}}(x) = \frac{1}{2}$ (at $x = t_1$ if $S_1(t_1) = 0$, and at
    large $x > t_1$ where $S_1(x) < S_1(t_1)$ since $\lim_{x \to \infty} S_1(x) = 0$), so uniform
    convergence on $[t_1, \infty)$ to $\widehat{S}^{\mathrm{KM}}$ never holds.

## Source & Attribution

- **Title**: *The Kaplan-Meier estimator as a limit function of Efron's self-consistency iterations*
- **Author(s)**: Miroslav Bačák
- **Copyright**: Copyright © 2026 Miroslav Bačák (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.27068v2 (`arXiv:2607.27068v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Foundations

This directory contains a complete Lean 4 formalization of `arXiv:2607.27068v2` in Lean with
standard axioms (`propext`, `Classical.choice`, `Quot.sound`). No external megatheorems or
unproven conjecture hypotheses are used.

Every definition, proof step, main convergence theorem, and boundary example in Sections 1–3 of
`selfconsistency.tex` is formalized directly on the survival-analysis infrastructure in
`PaperLib.Statistics.Survival` (`ProbabilityTheory.survivalFun`,
`ProbabilityTheory.atRiskCount`, `ProbabilityTheory.eventCountAt`,
`ProbabilityTheory.eventTimeFinset`, `ProbabilityTheory.kaplanMeier`) and
`TauCeti.Probability` (`ProbabilityTheory.cdf`, `StieltjesFunction ℝ`,
`TauCeti.Probability.empiricalMeasureOfFintype`).

## Section-to-Module Mapping

| Paper section | Module | Contents |
|:--- |:--- |:--- |
| Sections 1–2 & Step 1 of Theorem 3.2 | `Papers/arxiv-2607.27068/Defs.lean` | Cumulative distribution functions (`IsCDF`), survival functions (`IsSurvivalFunction`), Stieltjes probability-measure characterizations, conditional survival identity, censored multiplicity (`censoredCountAt`), empirical survival (`empiricalSurvival`), Efron's self-consistency operator (`efronMap`), self-consistent estimators (`IsSelfConsistentEstimator`), Efron's iterations (`efronIter`), and preservation of survival functions (`isSurvivalFunction_efronMap`, `isSurvivalFunction_efronIter`). |
| Theorem 3.2, Steps 2a–3 (affine engine) | `Papers/arxiv-2607.27068/AffineIteration.lean` | Perturbed affine scalar iterations $s_{k+1} = a + b_k s_k$ bounded in $[0, 1]$, establishing $b_{\lim} < 1$ when $a > 0$ (`lt_one_of_tendsto_of_bdd_affine`) and uniform convergence on parameter sets to $a / (1 - b_{\lim})$ (`tendstoUniformlyOn_const_of_bdd_affine`, `tendstoUniformlyOn_const_of_nonempty_of_bdd_affine`, `tendsto_of_bdd_affine`). |
| Section 3, Theorem 3.2 (Steps 2–6) | `Papers/arxiv-2607.27068/Convergence.lean` | Global self-consistency of `kaplanMeier` (`efronMap_kaplanMeier`, `isSelfConsistentEstimator_kaplanMeier`), uniqueness of self-consistent estimators on `(-∞, maxObservedTime t)` (`eqOn_kaplanMeier_of_isSelfConsistentEstimator`), ordered-sample tie-block bounds (`firstTieIndex`, `lastTieIndex`) and Kaplan–Meier recursion, uniform convergence of `efronIter` to `kaplanMeier` on `(-∞, maxObservedTime t)` for arbitrary nonempty finite samples (`tendstoUniformlyOn_efronIter_kaplanMeier`) and monotone `Fin m` samples (`tendstoUniformlyOn_efronIter_kaplanMeier_fin`, `efron_selfConsistency_convergence`), and a concrete tied mixed-censoring witness (`efron_convergence_tied_mixed_witness`). |
| Section 3, Example 3.1, Example 3.3, and Example 3.4 | `Papers/arxiv-2607.27068/Counterexamples.lean` | Non-uniqueness of self-consistent estimators on `[t_m, ∞)` (`isSelfConsistentEstimator_dirac_snd`, `isSelfConsistentEstimator_of_eq_one_on_Iic`, `exists_ne_selfConsistentEstimator_fin_two`), exact tail iteration evaluation and repaired non-convergence theorem for $(\delta_1, \delta_2) = (1, 0)$ (`efronIter_fin_two_true_false_succ_of_ge_of_ne_zero`, `exists_ge_not_tendsto_kaplanMeier_fin_two_true_false`, `not_tendstoUniformlyOn_Ici_kaplanMeier_fin_two_true_false`), and convergence at $t_2$ to $1 = \widehat{S}^{\mathrm{KM}}(t_2)$ for $(\delta_1, \delta_2) = (0, 0)$ (`efronIter_fin_two_false_rec_of_eq_one_of_pos`, `efronIter_fin_two_false_tendsto_one_of_pos`, `exists_survivalFunction_efronIter_fin_two_false_tendsto_one`). |
