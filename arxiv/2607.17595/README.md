# Concentration and Mean-Square Bounds for Contractive Stochastic Approximation (`arXiv:2607.17595v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Siddharth Chandak, *Concentration and Mean-Square Bounds for Contractive Stochastic Approximation: A Unified Elementary Approach* (`arXiv:2607.17595v1`, staged source `main_arXiv.tex`).

## Scope

- **Coverage**: Complete formalization of all definitions, assumptions, lemmas, and theorems across Sections 2–3 and Appendices A–D of the compiled source (`main_arXiv.tex`, stopping at `\end{document}` and excluding commented-out text), together with explicit-constant and repaired existential statements for the quantifier-order and strict-positivity issues recorded in `## Formalization Notes`, plus intended-domain non-vacuity witnesses on $(\mathbb{R}^2, \|\cdot\|_\infty)$.
- **Namespace**: All declarations live inside `namespace Papers.arxiv_2607_17595` and are re-exported by [`Papers/arxiv_2607_17595.lean`](Papers/arxiv_2607_17595/).

## Module Overview

| Paper Section / Result | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2 (`\eqref{SA-iter}`, Assumption `\ref{assu-contrac}`), Section 3 Lemma `\ref{lemma-drift}`, Appendix A.1 | [`AuxLemmas.lean`](Papers/arxiv_2607_17595/AuxLemmas.lean) | `stepsize`, `saIter`, `xi`, `xi_eq_sum`, `xi_eq_weightedNoiseSum`, `auxIter`, `lemma_drift_part_a`, `lemma_drift_delta_norm_le`, `lemma_drift_part_b`, `lemma_drift_unrolled` |
| Section 3.1 Lemma `\ref{lemma:xi_k_bound}`, Appendix A.2 (general norm equivalence) | [`AuxLemmas.lean`](Papers/arxiv_2607_17595/AuxLemmas.lean) | `normEquivEuclidean`, `normEquivPi`, `zeta1`, `zeta2`, `lemma_xi_k_bound` |
| Appendix D Lemmas `\ref{lemma:aux1}` & `\ref{lemma:aux2}` | [`AuxLemmas.lean`](Papers/arxiv_2607_17595/AuxLemmas.lean) | `lemma_aux1`, `lemma_aux1_of_le`, `lemma_aux2`, `lemma_aux2_sq` |
| Appendix A.2 tighter $\zeta_1(\ell_p, d)$ ($2 \le p < \infty$) & $\zeta_1(\ell_\infty, d)$ ($d \ge 3$) | [`SmoothLp.lean`](Papers/arxiv_2607_17595/SmoothLp.lean) | `piLpSqGrad`, `piLp_norm_add_sq_le`, `integral_norm_sum_mds_sq_le_lp`, `piLp_norm_inf_le`, `piLp_norm_le_card_rpow_mul_norm_inf`, `integral_norm_sum_mds_sq_le_linf`, `lemma_xi_k_bound_lp`, `lemma_xi_k_bound_linf` |
| Section 2.1 Theorem `\ref{thm-MSE}`, Section 3.1 Lemmas `\ref{lemma:MSE-induction-step-1}`–`\ref{lemma:MSE-induction-step-2}`, Appendix A.3–A.5 | [`MeanSquare.lean`](Papers/arxiv_2607_17595/MeanSquare.lean) | `mseC1`, `gamma2`, `mseC2`, `lemma_mse_induction_step_1`, `lemma_mse_induction_step_2`, `integral_one_add_norm_saIter_sq_le_gamma2`, `thm_mse_explicit`, `thm_mse` |
| Appendix C.1 Theorem `\ref{thm:MSE-additive}` | [`MeanSquare.lean`](Papers/arxiv_2607_17595/MeanSquare.lean) | `mseC5`, `thm_mse_additive_explicit`, `thm_mse_additive` |
| Section 2.2 Theorem `\ref{thm-conc}`, Section 3.2 Lemmas `\ref{lemma:conc-1}`–`\ref{lemma:conc-3}`, Appendix B.1–B.4 | [`Concentration.lean`](Papers/arxiv_2607_17595/Concentration.lean) | `gamma3`, `concA`, `concC3`, `concC4`, `eventA`, `eventB`, `eventC`, `mTilde`, `isMartingaleDifference_mTilde`, `lemma_conc_1_part_a_eq`, `lemma_conc_1_part_b`, `lemma_conc_2_part_a`, `lemma_conc_2_part_b`, `lemma_conc_3`, `thm_conc_explicit`, `thm_conc` |
| Appendix C.2 Theorem `\ref{thm:conc-additive}` | [`Concentration.lean`](Papers/arxiv_2607_17595/Concentration.lean) | `concC6`, `concC7`, `eventG`, `measureReal_compl_eventG_le`, `thm_conc_additive_explicit`, `thm_conc_additive` |
| Joint intended-domain non-vacuity & formalization notes counterexamples | [`Witnesses.lean`](Papers/arxiv_2607_17595/Witnesses.lean) | `Vec2Inf`, `witnessOp`, `witnessMeasure`, `witnessNoise`, `intended_domain_nonvacuity`, `erratum_thm_mse_quantifier_order`, `erratum_thm_conc_quantifier_order`, `erratum_thm_conc_additive_c6_zero` |

## Formalization Notes

All items below concern compiled statements in Siddharth Chandak, *Concentration and Mean-Square Bounds for Contractive Stochastic Approximation: A Unified Elementary Approach* (`arXiv:2607.17595v1`, `main_arXiv.tex`).

## Source & Attribution

- **Title**: *Concentration and Mean-Square Bounds for Contractive Stochastic Approximation: A Unified Elementary Approach*
- **Author(s)**: Siddharth Chandak
- **Copyright**: Copyright © 2026 Siddharth Chandak (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.17595 (`arXiv:2607.17595v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## 1. Quantifier order between $\mathfrak{c}_2$ and $h$ in Theorem 1

- **Source location**: Section 2.1, Theorem 1 (`\label{thm-MSE}`, `main_arXiv.tex`, lines 259–262) and Appendix A.5 (`main_arXiv.tex`, line 506).
- **Note**: Theorem 1 is stated as *"there exist constants $\mathfrak{c}_1, \mathfrak{c}_2 > 0$ such that if $h \ge \mathfrak{c}_1$, then $\mathbb{E}[\|x_k - x^*\|_c^2] \le \frac{\mathfrak{c}_2}{k+h}$"*, placing the existential quantifier for $\mathfrak{c}_2$ before the choice of $h \ge \mathfrak{c}_1$. However, the explicit expression derived in Appendix A.5 (line 506) is
  $$\mathfrak{c}_2 = 2h\|x_0 - x^*\|_c^2 + \frac{28\beta\sigma^2\Gamma_2\zeta_1(\|\cdot\|_c, d)}{\lambda'^2},$$
  which grows linearly with $h$. Whenever $x_0 \ne x^*$, evaluating the inequality at $k = 0$ gives $\|x_0 - x^*\|_c^2 \le \mathfrak{c}_2 / h$, which fails for every $h > \max(\mathfrak{c}_1, \mathfrak{c}_2 / \|x_0 - x^*\|_c^2)$ if $\mathfrak{c}_2$ is fixed independently of $h$.
- **Lean counterexample**: `Papers.arxiv_2607_17595.erratum_thm_mse_quantifier_order` in [`Witnesses.lean`](Papers/arxiv_2607_17595/Witnesses.lean) (constructed on $(\mathbb{R}^2, \|\cdot\|_\infty)$ with $f(x) = \frac{1}{2}x + (1, -1)$, $x^* = (2, -2)$, $x_0 = 0$, $\beta = 4$, $\sigma = 1$, and fair-coin Rademacher martingale-difference noise).
- **Repaired formalization**: `Papers.arxiv_2607_17595.thm_mse_explicit` (with explicit $\mathfrak{c}_2(h) = \text{mseC2}$) and `Papers.arxiv_2607_17595.thm_mse` ($\exists \mathfrak{c}_1 > 0,\; \forall h \ge \mathfrak{c}_1,\; \exists \mathfrak{c}_2 > 0,\; \forall k \ge 0,\; \mathbb{E}[\|x_k - x^*\|_c^2] \le \mathfrak{c}_2 / (k + h)$) in [`MeanSquare.lean`](Papers/arxiv_2607_17595/MeanSquare.lean).

## 2. Quantifier order between $\mathfrak{c}_4$ and $h$ in Theorem 2

- **Source location**: Section 2.2, Theorem 2 (`\label{thm-conc}`, `main_arXiv.tex`, lines 283–286) and Appendix B.4 (`main_arXiv.tex`, lines 623–624).
- **Note**: Theorem 2 states that *"for every $\delta \in (0, 1)$, there exist constants $\mathfrak{c}_3 = \Omega(\log(1/\delta))$ and $\mathfrak{c}_4 > 0$ such that if $h \ge \mathfrak{c}_3$, then $\mathbb{P}(\forall k \ge 0:\; \|x_k - x^*\|_c^2 \le \frac{\mathfrak{c}_4 \log(d(k+1)/\delta)}{k+h}) \ge 1 - \frac{\pi^2}{3}\delta$"*, quantifying $\mathfrak{c}_4$ before $h$. In Appendix B.4 (line 623), $\mathfrak{c}_4$ is explicitly defined as
  $$\mathfrak{c}_4 = \frac{2h\|x_0 - x^*\|_c^2}{\log(d/\delta)} + \frac{336\beta\zeta_2(\|\cdot\|_c, d)\sigma^2(1 + 2\|x^*\|_c^2 + 4\|x_0 - x^*\|_c^2)}{\lambda'^2},$$
  which depends linearly on $h$. As noted in Appendix B.4 (line 624), choosing $h = \Theta(\mathfrak{c}_3)$ keeps $h / \log(d/\delta) = O(1)$, whereas allowing arbitrary $h \ge \mathfrak{c}_3$ with $\mathfrak{c}_4$ independent of $h$ fails at $k = 0$ whenever $x_0 \ne x^*$ and $\delta \in (0, 3/\pi^2)$ by taking $h > \max(\mathfrak{c}_3, \mathfrak{c}_4 \log(d/\delta) / \|x_0 - x^*\|_c^2)$.
- **Lean counterexample**: `Papers.arxiv_2607_17595.erratum_thm_conc_quantifier_order` in [`Witnesses.lean`](Papers/arxiv_2607_17595/Witnesses.lean) (constructed on $(\mathbb{R}^2, \|\cdot\|_\infty)$ with $\delta = 1/8$ and the same contractive SA system).
- **Repaired formalization**: `Papers.arxiv_2607_17595.thm_conc_explicit` (with explicit $\mathfrak{c}_3(\delta) = \text{concC3}$ and $\mathfrak{c}_4(h, \delta) = \text{concC4}$) and `Papers.arxiv_2607_17595.thm_conc` ($\forall \delta \in (0, 1),\; \exists \mathfrak{c}_3 > 0,\; \mathfrak{c}_3 \ge A\log(1/\delta) \wedge \forall h \ge \mathfrak{c}_3,\; \exists \mathfrak{c}_4 > 0,\; \dots$) in [`Concentration.lean`](Papers/arxiv_2607_17595/Concentration.lean).

## 3. Positivity of $\mathfrak{c}_6$ when $x_0 = x^*$ in Theorem 11

- **Source location**: Appendix C.2, Theorem 11 (`\label{thm:conc-additive}`, `main_arXiv.tex`, lines 664–667 and line 690).
- **Note**: Theorem 11 asserts the existence of constants $\mathfrak{c}_6, \mathfrak{c}_7 > 0$ such that $\|x_k - x^*\|_c^2 \le \frac{\mathfrak{c}_6 + \mathfrak{c}_7 \log(d(k+1)/\delta)}{k+h}$ holds simultaneously for all $k \ge 0$ with probability at least $1 - \frac{\pi^2}{3}\delta$, and the proof (line 690) sets $\mathfrak{c}_6 = 2h\|x_0 - x^*\|_c^2$. When the initial iterate equals the fixed point ($x_0 = x^*$), this formula yields $\mathfrak{c}_6 = 0$, violating $\mathfrak{c}_6 > 0$.
- **Lean counterexample**: `Papers.arxiv_2607_17595.erratum_thm_conc_additive_c6_zero` in [`Witnesses.lean`](Papers/arxiv_2607_17595/Witnesses.lean).
- **Repaired formalization**: `Papers.arxiv_2607_17595.thm_conc_additive_explicit` proves the sharp bound with the literal numerator coefficient $2h\|x_0 - x^*\|_c^2$, and `Papers.arxiv_2607_17595.thm_conc_additive` witnesses strict positivity via $\mathfrak{c}_6 = 2h\|x_0 - x^*\|_c^2 + 1 > 0$ (`concC6`) in [`Concentration.lean`](Papers/arxiv_2607_17595/Concentration.lean).
