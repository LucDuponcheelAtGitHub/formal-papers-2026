# Comment on "Event-Triggered Stabilization of Linear Time-Delay Systems via Halanay-Type Inequality"

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Luke Jonker and Kexue Zhang, *Comment on "Event-Triggered Stabilization of Linear Time-Delay Systems via Halanay-Type Inequality"* (`arXiv:2608.30885`).

## Source & Attribution

- **Title**: *Comment on "Event-Triggered Stabilization of Linear Time-Delay Systems via Halanay-Type Inequality"*
- **Author(s)**: Luke Jonker, Kexue Zhang
- **Copyright**: Copyright © 2026 Luke Jonker, Kexue Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.30885 (`arXiv:2608.30885v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, intermediate proof steps, main theorems, and counterexamples in `arXiv:2608.30885` are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero megatheorems, and zero unproved hypotheses.

For positive constants $a, b, \alpha, \beta, r > 0$ satisfying $a > b + \alpha$ and a continuous trajectory $v : [-r, \infty) \to [0, \infty)$ whose upper right Dini derivative satisfies

$$D^+ v(t) \le -a v(t) + b \sup_{-r \le s \le 0} v(t + s) + \alpha \|v_0\|_r e^{-\beta t}, \qquad t \ge 0,$$

where $\|v_0\|_r = \sup_{-r \le s \le 0} v(s)$, the formalization establishes the exponential decay estimate

$$v(t) \le \|v_0\|_r e^{-\eta t}, \qquad t \ge 0,$$

with $\eta = \min\{\lambda, \beta\}$ and $\lambda > 0$ the unique root of $a = b e^{\lambda r} + \lambda + \alpha$.

## Module & Declaration Mapping

All declarations reside in `namespace Papers.arxiv_2608_30885`, re-exported via `Papers/arxiv_2608_30885.lean`:

| Paper Item (`On_a_Halanay-Type_Inequality.tex`) | Module | Main Lean Declarations |
|:--- |:--- |:--- |
| Perturbed characteristic root $\lambda_\varepsilon$, sub-rate $\eta_\varepsilon$, and inverse-continuity limit $\lambda_\varepsilon \to \lambda$, $\eta_\varepsilon \to \eta$ (`eq:lambda`, `eq:lambda-eps`, `eq:eta-eps`) | `Papers/arxiv_2608_30885/HalanayInequality.lean` | `perturbedDecayRate`, `exists_perturbed_eps_of_lt`, `existsUnique_pos_perturbed_char_root`, `halanayCharFun_perturbed_rate`, `perturbedDecayRate_pos`, `continuous_halanayRate_first`, `tendsto_halanayRate_sub_nhds`, `tendsto_perturbedDecayRate_nhds`, `tendsto_perturbedDecayRate_nhdsGT` |
| Barrier $w(t)$, normalized quotient $q(t)$, initial negativity, first contact $t^*$, window supremum, and left-neighborhood lower bound (`eq:w`–`eq:lower`) | `Papers/arxiv_2608_30885/HalanayInequality.lean` | `halanayBarrier`, `barrierRatio`, `halanayBarrier_zero_le_neg`, `halanayBarrier_lt_zero_on_Icc`, `exists_first_contact_time`, `delayWindowSup_exp_barrier_eq`, `delayWindowSup_le_on_Icc_contact`, `exists_left_interval_lower_bound` |
| Left-interval upper Dini estimates, forcing retention, Dini antitonicity on $[t^* - \delta, t^*]$, and strict $(\varepsilon, \xi)$-bound (`eq:key1`–`eq:eps-bound`) | `Papers/arxiv_2608_30885/HalanayInequality.lean` | `antitoneOn_Icc_of_continuousOn_of_upperRightDini_nonpos_Ioo`, `upperRightDini_halanayBarrier_le_key1`, `forcing_term_le_barrier`, `upperRightDini_halanayBarrier_le_key2`, `upperRightDini_halanayBarrier_nonpos`, `halanayBarrier_lt_zero_of_pos_eps`, `lt_perturbed_exp_bound` |
| Main Theorem — Lemma 1 (`eq:main`, `eq:conclusion`, `eq:lambda`) | `Papers/arxiv_2608_30885/HalanayInequality.lean` | `perturbed_halanay_inequality`, `perturbed_halanay_inequality_Ioi`, `perturbed_halanay_inequality_of_char_root` |
| Proof-gap clarifications for `[KZ2023]`, counterexample $w(t) = -\|t\|$, and $\min\{\lambda, \beta\}$ sharpness witnesses | `Papers/arxiv_2608_30885/HalanayInequality.lean` | `contact_pointwise_eq_at_zero_shift`, `upperRightDini_neg_abs_zero`, `strictMonoOn_neg_abs_Iic`, `strictMonoOn_neg_abs_Iio`, `kz2023_dini_sign_counterexample`, `forcing_rate_retention_sharpness`, `characteristic_rate_limited_witness` |
