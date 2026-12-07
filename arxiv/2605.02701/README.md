# Robust and Fast Training via Per-Sample Clipping (`arXiv:2605.02701`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the theoretical results in Davide Nobile and Philipp Grohs, *Robust and Fast Training via Per-Sample Clipping* (`arXiv:2605.02701`, submitted `2026-06-23`). All theorems, propositions, lemmas, and corollaries are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

## Formalization Notes

During formalization of Davide Nobile and Philipp Grohs, *Robust and Fast Training via Per-Sample Clipping* (`neurips_2026.tex`, `arXiv:2605.02701`, submitted `2026-06-23`), the following minor numerical and logarithmic discrepancies were identified between displayed high-probability theorem statements and the expressions derived in their proofs:

1. **Missing $\log(T)$ term in the clipping scale $\alpha$ in `Theorem 3.3` (`neurips_2026.tex`, line 302) and `Corollary 3.4` (`neurips_2026.tex`, line 318)**:
   - *Source statement*: Lines 302 and 318 state $\alpha = \frac{\sigma}{(\log(1/\delta) + 1/4)^{1/p}}$, while the right-hand side of `Theorem 3.3` at line 304 contains $\log(1/\delta) + \log(T) + 1/4$.
   - *Derivation*: In Appendix C (lines 710–717), `Corollary C.2` is invoked at confidence parameter $\delta' = \frac{\delta}{T} e^{-1/4}$ so that $\log(1/\delta') = \log(T/\delta) + 1/4 = \log(1/\delta) + \log(T) + 1/4$ before applying a union bound over all $T$ iterations (`Eq. (13)`, line 715). For $T = 1$, $\log(T) = 0$ and the two formulas coincide (`psClipSGD_high_prob_convergence_one_step`).
   - *Formalization*: `psClipSGD_high_prob_convergence` and `psClipSGD_high_prob_convergence_const_step` in [`HighProb.lean`](Papers/arxiv_2605_02701/HighProb.lean) use $\alpha = \frac{\sigma}{(\log(1/\delta) + \log(T) + 1/4)^{1/p}}$ for general $T \ge 1$, and `psClipSGD_high_prob_convergence_one_step` specializes `Theorem 3.3` to $T = 1$ with $\alpha = \frac{\sigma}{(\log(1/\delta) + 1/4)^{1/p}}$.

2. **Leading constant, exponent placement, and $+ 1/4$ logarithmic shift in `Corollary 3.4` (`neurips_2026.tex`, line 320)**:
   - *Source statement*: With $\eta_t = 1/(2L)$ and $n = \lceil \max\{1, (\sigma^2 T / (\Delta_1 L))^{p/(2(p-1))}\} \rceil$, line 320 displays
     $$\frac{1}{T}\sum_{t=1}^T |\nabla F(x_t)|^2 \leq \left(3 + 49\big(\log(\delta^{-1}) + \log(T)\big)\right)^{\frac{2(p-1)}{p}} \frac{\Delta_1 L}{T}.$$
   - *Counterexample and derivation*: Substituting $\sum_{t=1}^T \eta_t = \frac{T}{2L}$ into `Theorem 3.3` produces $\frac{4\Delta_1 L}{T} + 49(\log(\delta^{-1}) + \log(T) + 1/4)^{\frac{2(p-1)}{p}} \frac{\Delta_1 L}{T}$, so the leading constant is $4$ rather than $3$, the exponent $\frac{2(p-1)}{p}$ applies only to the logarithmic factor, and the logarithmic argument includes $+ 1/4$ from the union bound at $\delta' = \frac{\delta}{T} e^{-1/4}$. When $T = 1$, $p = 101/100$, $\delta = e^{-1/100}$, $L = 1$, $\sigma = 1$, and $F(x) = \sqrt{1 + \|x\|^2} - 1$ on $\mathbb{R}^1$ initialized at $x_1 = \frac{1}{10} e_0$, the literal bound at line 320 evaluates to $(3.49)^{2/101} \Delta_1 < \frac{3}{400}$, which is strictly smaller than $|\nabla F(x_1)|^2 = \frac{1}{101}$.
   - *Formalization*: `corollary_3_4_literal_rhs_false` in [`ExamplesAndErrata.lean`](Papers/arxiv_2605_02701/ExamplesAndErrata.lean) formalizes this counterexample, and `psClipSGD_high_prob_convergence_const_step` in [`HighProb.lean`](Papers/arxiv_2605_02701/HighProb.lean) proves the amended bound with $(4 + 49(\log(\delta^{-1}) + \log(T) + 1/4)^{\frac{2(p-1)}{p}}) \frac{\Delta_1 L}{T}$. By contrast, in `Remark 3.5` (`Eq. (5)`, line 340), the derived bound $(4 + 49(\log(\delta^{-1}) + \log(T) + 1/4)^2)\frac{\Delta_1 L}{T}$ (`psClipSGD_high_prob_convergence_delta_indep_const_step_tight`) is strictly tighter than and directly implies the paper's literal bound $(3 + 49(\log(\delta^{-1}) + \log(T)))^2 \frac{\Delta_1 L}{T}$ (`psClipSGD_high_prob_convergence_delta_indep_const_step`).

3. **Explicit non-degeneracy and small-accuracy guards (`Corollary 3.2`, `Corollary 3.4`, `Remark 3.5`)**:
   - *Formalization*: The constant step-size theorems (`in_expectation_upper_bound`, `in_expectation_sample_complexity`, `psClipSGD_high_prob_convergence_const_step`, `psClipSGD_high_prob_convergence_delta_indep_const_step_tight`, `psClipSGD_high_prob_convergence_delta_indep_const_step`) include `0 < initGap F FStar x₁` ($\Delta_1 > 0$) to guard the denominator $\Delta_1 L$ in the batch-size definition $n = \lceil \max\{1, (\sigma^2 T / (\Delta_1 L))^{p/(2(p-1))}\} \rceil$. Additionally, `in_expectation_sample_complexity` (`Corollary 3.2`, lines 278–285) includes the standard small-accuracy regime condition $\varepsilon^2 \le 9\Delta_1 L$ so that $1 \le 9\Delta_1 L / \varepsilon^2$ and the multiplicative $O(\cdot)$ sample complexity bound $T n \le C (\frac{\Delta_1 L}{\varepsilon^2} + \frac{\Delta_1 L}{\varepsilon^2}(\frac{\sigma}{\varepsilon})^{p/(p-1)})$ holds without an additive $+1$ constant.

## Source & Attribution

- **Title**: *Robust and Fast Training via Per-Sample Clipping*
- **Author(s)**: Davide Nobile, Philipp Grohs
- **Copyright**: Copyright © 2026 Davide Nobile, Philipp Grohs (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.02701 (`arXiv:2605.02701v2`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized results**: Every mathematical definition, assumption, lemma, proposition, theorem, corollary, and remark in Sections 2–3 and Appendices A–C of `neurips_2026.tex`, including:
  - Standing `L`-smooth non-convex stochastic optimization assumptions (`Assumptions 2.1`) and the per-sample clipped gradient estimator $G(x_t, \alpha, \beta)$ and recursion (`Equation (2)`).
  - Kohler–Lucchi vector Bernstein concentration inequality (`Lemma A.1`).
  - Generic in-expectation clipped mean bound (`Lemma B.1`, `Corollary B.2`), deterministic telescoping iterate bound (`Proposition B.3`), weighted ergodic in-expectation convergence of PS-Clip-SGD (`Theorem 3.1`), and constant step-size / batch-size upper bound and sample complexity (`Corollary 3.2`).
  - Generic high-probability clipped mean bound (`Lemma C.1`, `Corollary C.2`), $T$-step union bound, high-probability convergence of PS-Clip-SGD (`Theorem 3.3`), constant step-size / batch-size upper bound (`Corollary 3.4`), and $\delta$-independent clipping threshold $\alpha = \sigma$ under $\delta \le e^{-3/4}$ (`Remark 3.5`).
  - Concrete non-vacuity instantiation on the smooth pseudo-Huber objective $F(x) = \sqrt{1 + \|x\|^2} - 1$ over $\mathbb{R}^2$ with symmetric nonzero gradient noise, plus a compiling counterexample for the literal displayed bound of `Corollary 3.4`.
- **Non-theorem empirical sections**: Section 4 and Appendix D report empirical training benchmarks (synthetic quadratic problem with Pareto noise, AlexNet on CIFAR-100, and GPT-2 on OpenWebText) and contain no mathematical theorem statements.

## Module Map

- [`Papers/arxiv_2605_02701/Defs.lean`](Papers/arxiv_2605_02701/Defs.lean): `OracleAssumptions` (`Assumptions 2.1`), `clipVec`, `psClipFactor`, `psClipEstimator`, `psClipSGDIterate` (`Equation (2)`), `L`-smooth quadratic upper bound, deterministic telescoping bound (`Proposition B.3`), and single-sample clipped bias and second-moment bounds.
- [`Papers/arxiv_2605_02701/VectorBernstein.lean`](Papers/arxiv_2605_02701/VectorBernstein.lean): Kohler–Lucchi vector Bernstein inequality (`Lemma A.1`) and truncated squared-excess exponential moment bounds.
- [`Papers/arxiv_2605_02701/InExpectation.lean`](Papers/arxiv_2605_02701/InExpectation.lean): `Lemma B.1`, `Corollary B.2`, `Theorem 3.1`, and `Corollary 3.2` (rate and sample complexity).
- [`Papers/arxiv_2605_02701/HighProb.lean`](Papers/arxiv_2605_02701/HighProb.lean): `Lemma C.1`, `Corollary C.2`, $T$-step union bound, `Theorem 3.3`, `Corollary 3.4`, and `Remark 3.5`.
- [`Papers/arxiv_2605_02701/ExamplesAndErrata.lean`](Papers/arxiv_2605_02701/ExamplesAndErrata.lean): smooth pseudo-Huber non-vacuity witness (`exists_nontrivial_psClipSGD_witness`) and compiling counterexample for `Corollary 3.4` (`corollary_3_4_literal_rhs_false`).
- `## Formalization Notes`: mathematical statement discrepancies identified during formalization.

## Source Correspondence

| Source Label (`neurips_2026.tex`) | Lean Declaration (`Papers.arxiv_2605_02701`) | Module |
|:--- |:--- |:--- |
| `Assumptions 2.1` (lines 222–235) | `OracleAssumptions`, `initGap` | `Defs.lean` |
| `Equation (2)` (lines 241–249) | `clipVec`, `psClipFactor`, `psClipEstimator`, `psClipSGDIterate` | `Defs.lean` |
| `Lemma A.1` (lines 495–514) | `measureReal_norm_average_ge_le_exp_add_quarter`, `measureReal_norm_average_ge_log_bound_le` | `VectorBernstein.lean` |
| `Lemma B.1` (lines 517–526) | `generic_clipped_mean_in_expectation` | `InExpectation.lean` |
| `Corollary B.2` (lines 559–565) | `generic_clipped_mean_in_expectation_known_params`, `psClipEstimator_in_expectation_error` | `InExpectation.lean` |
| `Proposition B.3` (lines 566–571) | `sum_stepsize_norm_gradient_sq_le` | `Defs.lean` |
| `Theorem 3.1` (lines 256–261) | `in_expectation_convergence_sgd` | `InExpectation.lean` |
| `Corollary 3.2` (lines 273–286) | `in_expectation_upper_bound`, `in_expectation_sample_complexity` | `InExpectation.lean` |
| `Lemma C.1` (lines 615–624) | `measureReal_norm_psClip_average_sub_mean_gt_le`, `measureReal_norm_psClip_average_sub_mean_le_ge` | `HighProb.lean` |
| `Corollary C.2` (lines 694–703) | `measureReal_norm_psClip_average_sub_mean_gt_le_of_eq_sigma`, `measureReal_norm_psClip_average_sub_mean_le_ge_of_eq_sigma` | `HighProb.lean` |
| `Theorem 3.3` (lines 301–307) | `psClipSGD_high_prob_convergence`, `psClipSGD_high_prob_convergence_one_step` | `HighProb.lean` |
| `Corollary 3.4` (lines 317–323) | `psClipSGD_high_prob_convergence_const_step` | `HighProb.lean` |
| `Remark 3.5` / `Eq. (5)` (lines 333–342) | `psClipSGD_high_prob_convergence_delta_indep`, `psClipSGD_high_prob_convergence_delta_indep_const_step_tight`, `psClipSGD_high_prob_convergence_delta_indep_const_step` | `HighProb.lean` |
