# Exponential Convergence of (Stochastic) Gradient Descent for Separable Logistic Regression (`arXiv:2602.18946v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, assumptions, lemmas, theorems, and proofs
in *Exponential Convergence of (Stochastic) Gradient Descent for Separable Logistic Regression*
(`arXiv:2602.18946v2`, version `v1`, `main.tex`). All results are
proved with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Formalization Notes

This note records mathematical statement and domain discrepancies identified in the compiled LaTeX
source `main.tex` (`arXiv:2602.18946v2`) while formalizing the results in Lean 4, together with the
amended Lean statements and machine-checked counterexamples in
`Papers/arxiv_2602_18946/WitnessesAndErrata.lean`.

1. **Unguarded $\tau_1 = 0$ Regime in Lemma A.3 (`main.tex:1041-1089`) and Eq. (59) (`main.tex:1309-1310`)**:
   - **Source statement**: Defines $\tau_1 \coloneqq \inf\{t \ge 0 : \ln(S_t) > -\sqrt{2 F(w_0)}\}$ and asserts without condition on $S_0$ that for all integers $t \le \tau_1$, $\ln^2(S_{t-1}) \ge 2 F(w_0)$, that
     $$\tau_1 \le 1 + \frac{-\sqrt{2 F(w_0)} - \ln(S_0)}{\ln(a)}, \qquad \ln(S_{\tau_1}) \le -\sqrt{2 F(w_0)} + \ln(b),$$
     and at $w_0 = 0$ (`main.tex:1308-1310`) that $\ln(S_0) < 0$ and
     $$\tau_2 < 2 + \frac{\gamma^2 + 2\ln^2(S_0)}{\gamma^2}\bigl(\sqrt{2} - \ln(S_0)\bigr).$$
   - **Note**: When $w_0 = 0$, $F(0) = 1$ and $S_0 = \gamma^2 / \ln 2$. Whenever $\gamma \ge \sqrt{\ln 2} \approx 0.8326$ (which is permitted by Assumption 3.1 since $\gamma \in (0, 1]$), $\ln(S_0) \ge 0 > -\sqrt{2}$, so $\tau_1 = 0$. At $\gamma = 1$ (`n = 2, d = 2`, $x_0 = (1,0), y_0 = 1$, $x_1 = (-1,0), y_1 = -1$, $w^\star = (1,0)$), $\ln(S_0) = -\ln(\ln 2) \approx 0.3665$, giving $\tau_1 = 0$ and $\tau_2 = 5$:
     - The stated $\tau_1$ upper bound evaluates to $1 + (-\sqrt{2} - 0.3665)/\ln(1 + 1/(2\cdot 0.3665^2)) \approx -0.147 < 0 = \tau_1$.
     - The overshoot upper bound gives $0.3665 = \ln(S_0) \le -\sqrt{2} + \ln(5/4) \approx -1.191$, which is false.
     - The $\tau_2$ upper bound in Eq. (59) gives $5 = \tau_2 < 2 + (1 + 2\cdot 0.3665^2)(\sqrt{2} - 0.3665) \approx 3.329$, which is false (and at $\gamma = \sqrt{\ln 2}$, $\ln(S_0) = 0$ makes $\ln(a) = \ln(1 + \gamma^2/0)$ undefined). Additionally, the index $t - 1$ in $S_{t-1}$ requires $1 \le t \le \tau_1$.
   - **Counterexample and formalization**: Disproved formally in `erratum_tau1_upper_false`, `erratum_overshoot_upper_false`, and `erratum_tau_final_bound_false` (`WitnessesAndErrata.lean`). In `GD.lean`, `gdTau1_bounds` includes the regime hypothesis $\ln(S_0) \le -\sqrt{2 F(w_0)}$ (and $1 \le t \le \tau_1$ in `gdSum_pre_tau1_rec`/`gdSum_pre_tau1_step`), while `gd_exponential_convergence` bypasses Eq. (59) and holds unconditionally for all $\gamma \in (0, 1]$.

2. **Formula $S_t = S_0 b^t$ and Strict Inequality in Lemma A.4 (`main.tex:1139-1158`)**:
   - **Source statement**: States $\sqrt{2 F(w_0)} \le \ln(S_{\tau_2}) \le \sqrt{2 F(w_0)} + \ln(b)$, "$S_t = S_0 b^t$, for every $0 \le 1 \le \tau_2$", and the strict upper bound $\tau_2 < 1 + \tau_1 + \frac{\sqrt{2 F(w_0)} - \ln(S_{\tau_1})}{\ln(b)}$ (Eq. (44) at `main.tex:1144-1148`, also Eq. (50) at `main.tex:1187-1189`).
   - **Note**: In addition to the typographical "$0 \le 1 \le \tau_2$" for $\tau_1 \le t \le \tau_2$, the product $S_0 b^t$ is only valid when $\tau_1 = 0$; whenever $\tau_1 \ge 1$ (e.g. $w_0 = 0, \gamma = 1/4$), the first step uses $a = 1 + \gamma^2 / (2 \ln^2 S_0) < b = 1 + \gamma^2 / 4$, so $S_1 = S_0 a \ne S_0 b^1$. (The proof itself derives the correct formula $S_t = S_{\tau_1} b^{t - \tau_1}$ in Eq. (48) at `main.tex:1170-1173`.) Furthermore, the upper bound on $\tau_2$ holds with non-strict $\le$ rather than strict $<$ because equality can occur when $\ln(S_{\tau_2 - 1}) = \sqrt{2 F(w_0)}$: on $(x_0, y_0) = ((1, 0), 1)$, $(x_1, y_1) = ((-1, 0), -1)$ with $w_0 = 0$, by the intermediate value theorem there exists $\gamma \in [9/10, 1]$ satisfying Assumption 3.1 with $\tau_1 = 0$, $\ln(S_5) = \sqrt{2}$, $\tau_2 = 6$, and $1 + \tau_1 + (\sqrt{2 F(0)} - \ln S_{\tau_1})/\ln b = 6 = \tau_2$. Under Assumption 3.1, $\ln(S_0) \le \sqrt{2 F(w_0)}$ always holds (`log_gdSum_zero_le_sqrt_expLoss`), so $\tau_2 \ge 1$ holds unconditionally.
   - **Counterexample and formalization**: Disproved formally in `erratum_tau_bound_formula_false` (at $t = 1, \gamma = 1/4$) and `erratum_tau2_strict_upper_false` (for strict $<$ at $\tau_2 = 6$) in `WitnessesAndErrata.lean`, and proved in the amended form $S_t = S_{\tau_1} b^{t - \tau_1}$ for $\tau_1 \le t \le \tau_2$ and unconditional non-strict $\tau_2 \le 1 + \tau_1 + \frac{\sqrt{2 F(w_0)} - \ln(S_{\tau_1})}{\ln(b)}$ in `gdSum_between_tau1_tau2` and `gdTau2_bounds` (`GD.lean`).

3. **Boundary Case $\varepsilon = 4n$ in the Strict Tail Bound of Theorem 3.4 (`main.tex:491-506`)**:
   - **Source statement**: For any $\delta \in (0, 1)$ (and $\varepsilon > 0$), states
     $$\mathbb{P}\!\left(\tau < \frac{1}{\delta} \cdot \frac{2n}{\gamma^2} \ln^2\!\Bigl(\frac{4n}{\varepsilon}\Bigr)\right) \ge 1 - \delta.$$
   - **Note**: At the boundary value $\varepsilon = 4n$, $\ln(4n / \varepsilon) = \ln 1 = 0$, so the right-hand side inside the probability is $0$, making the strict event $\{\tau < 0\}$ empty (probability $0 < 1 - \delta$) even though $\mathcal{L}(0) = \ln 2 < 4n = \varepsilon$ gives $\tau = 0$ everywhere.
   - **Counterexample and formalization**: Disproved formally at $n = 2, d = 2, \gamma = 1/\sqrt{2}, \varepsilon = 8, \delta = 1/2$ in `erratum_sgd_tail_at_4n_false` (`WitnessesAndErrata.lean`). In `SGD.lean`, `sgd_stoppingTime_expectation_le` holds for all $\varepsilon > 0$, `sgd_stoppingTime_tail_prob_fin` and `sgd_stoppingTime_tail_prob` establish the strict $<$ tail bound for all $\varepsilon > 0$ with $\varepsilon \ne 4n$ (covering the entire nontrivial regime $0 < \varepsilon < 4n$), and `sgd_stoppingTime_tail_prob_le` establishes the non-strict $\le$ tail bound for all $\varepsilon > 0$.

4. **Implicit Non-Empty Dataset Convention ($0 < n$)**:
   - **Source convention**: Throughout `main.tex`, the dataset $\{(\mathbf{x}_i, y_i)\}_{i=1}^n$ is indexed by $i \in [1, n]$ and averaged by $\frac{1}{n}\sum_{i=1}^n$, implicitly assuming $n \ge 1$.
   - **Formalization**: In Lean 4, `Fin 0` is empty and `(0 : ℝ)⁻¹ = 0` under Mathlib division totalization, which would otherwise collapse $\mathcal{L}(0) = 0$ and $F(0) = 0$. Every theorem relying on non-empty empirical averages or division by $n$ therefore carries the explicit domain guard `hn : 0 < n` across `Preliminaries.lean`, `GD.lean`, `SGD.lean`, and `BlockSGD.lean`.

## Source & Attribution

- **Title**: *Exponential Convergence of (Stochastic) Gradient Descent for Separable Logistic Regression*
- **Author(s)**: Sacchit Kale, Piyushi Manupriya, Pierre Marion, Francis Bach, Anant Raj
- **Copyright**: Copyright © 2026 Sacchit Kale, Piyushi Manupriya, Pierre Marion, Francis Bach, Anant Raj (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.18946 (`arXiv:2602.18946v2`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

| Module | Source Section | Content |
|:--- |:--- |:--- |
| `Papers.arxiv_2602_18946.Preliminaries` | Section 3.1 | Empirical and per-sample logistic losses, exponential surrogate $F(w)$, linear separability with margin $\gamma$ and unit-norm features, convexity, self-bounding gradient, scaled-comparator bound, Hessian Frobenius and eigenvalue bounds, $(1/4)$-smoothness of $\mathcal{L}$, and $1$-smoothness of $\ln \mathcal{L}$. |
| `Papers.arxiv_2602_18946.GD` | Section 3.2, Appendix A.1, Appendix B | Deterministic increasing step-size schedule $\eta_t$, cumulative sum $S_t$, GD iterates, monotone loss descent, adapted stable-phase bound, recurrence growth bounds, hitting-time brackets, and anytime convergence. |
| `Papers.arxiv_2602_18946.StochasticSetup` | Section 3.3, Appendix A.2 | Shifted canonical filtration $\mathcal{F}_t = \sigma(i_0, \dots, i_{t-1})$, independence and empirical-average conditional expectations, pre-stopping uniformity, measurable large-loss index selection, and telescoping stopping-time and Markov tail bounds. |
| `Papers.arxiv_2602_18946.SGD` | Section 3.3, Appendix A.2 | Adaptive SGD step-size $\eta_t = \min\{1/\varepsilon, 1/\mathcal{L}_{i_t}(w_t)\}$, iterates, hitting time $\tau$, one-step and stopped-process drift bounds, and expected and high-probability convergence guarantees. |
| `Papers.arxiv_2602_18946.BlockSGD` | Section 3.4, Appendix A.3 | Block Adaptive SGD doubling-trick schedule and iterates, activated block $k_\varepsilon$, post-activation hitting time $\tau$, and anytime probability, conditional/unconditional expected hitting-time, and total iteration-complexity bounds (Theorem 3.5 parts (i)–(iii)). |
| `Papers.arxiv_2602_18946.WitnessesAndErrata` | Sections 3.1–3.4, Appendix A.1 | Non-degenerate $n = 2, d = 2$ linearly separable dataset ($\gamma = 1/\sqrt{2}$) and infinite i.i.d. uniform product probability space jointly inhabiting all main theorems, plus compiling genuine-carrier counterexamples for source statement discrepancies. |

## Formalized Results

1. **Logistic Loss Smoothness, Self-Bounding Gradients & Comparator Bounds** (`Preliminaries.lean`, Section 3.1): Establishes convexity of $\mathcal{L}$, self-bounding gradient norm $\|\nabla \mathcal{L}(w)\| \le \min\{1, \mathcal{L}(w)\}$, Hessian Frobenius and spectral bounds $\lambda_{\max}(\mathbf{H}(w)) \le \|\mathbf{H}(w)\|_F \le \min\{1/4, \mathcal{L}(w)\}$, the Hessian Loewner bound $\nabla^2 \ln \mathcal{L}(w) \preceq \mathbf{I}$ (`logLossHessian`) and $1$-smoothness of $\ln \mathcal{L}$, and exponential comparator decay $\mathcal{L}(w_s + \beta w^\star) \le F(w_s) e^{-\beta \gamma}$.
2. **Anytime Exponential Convergence of Deterministic GD** (`GD.lean`, Section 3.2, Appendices A.1 & B): Proves $\mathcal{L}(w_t) \le 1/\eta_t$ and monotone loss decrease $\mathcal{L}(w_{t+1}) \le \mathcal{L}(w_t)$ for all $t \ge 0$ (Eq. (9), Theorem 3.3 Part 1), generalizes the stable-phase loss bound (Lemma 3.2), establishes stretched-exponential growth $\ln^3(S_t) = \Theta(t)$ and hitting-time brackets (Lemmas A.1–A.4, including the unconditional regime guarantee `log_gdSum_zero_le_sqrt_expLoss`), and proves $\mathcal{L}(w_t) \le C t^{2/3} \exp(-c t^{1/3})$ for all $t \ge 1$ with constants $c, C > 0$ depending only on $\gamma$ (Theorem 3.3 Part 2).
3. **Adaptive SGD Convergence** (`StochasticSetup.lean`, `SGD.lean`, Section 3.3, Appendix A.2, Theorem 3.4): Formalizes the shifted filtration $\mathcal{F}_t$, pre-stopping uniformity (Lemma A.5), measurable large-loss index selection (Lemma A.6), stopped-process uniform negative drift $-(2n)^{-1}$ before $\tau$ (Lemma A.8), telescoping integrability (Lemma A.7), and $\mathbb{E}[\tau] \le \frac{2n}{\gamma^2} \ln^2(\frac{4n}{\varepsilon})$ together with the $1 - \delta$ Markov tail bound.
4. **Block Adaptive SGD Anytime Convergence** (`BlockSGD.lean`, Section 3.4, Appendix A.3): Formalizes the doubling schedule $\varepsilon_k = \varepsilon_0 / 2^k$, block lengths $N_k = \lceil \frac{4n}{\delta \gamma^2} \ln^2(\frac{8n}{\delta \varepsilon_k}) \rceil$, pathwise comparator growth control across prior blocks, and all three parts of Theorem 3.5: (i) $\mathbb{P}(\min_{0 \le t \le s_{k_\varepsilon+1}} \mathcal{L}(w_t) \le \varepsilon) \ge 1 - \delta$, (ii) almost-sure conditional and unconditional expected hitting-time bounds $\mathcal{O}(\frac{n}{\gamma^2} \ln^2(\frac{n}{\delta \varepsilon}))$, and (iii) total iteration complexity $s_{k_\varepsilon+1} = \mathcal{O}(\frac{n}{\delta \gamma^2} \ln^3(\frac{n}{\delta \varepsilon}))$.

## Scope Notes

- All mathematical definitions, assumptions, lemmas, and theorems in `arXiv:2602.18946v2` are formalized with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Section 4 (`main.tex:700-833`, Figures 1–4 at `main.tex:682-773`) reports empirical synthetic and MNIST experiments, and Section 5 (`main.tex:835-840`) is a non-theorem discussion and conclusion; analytical non-vacuity of the main theorems is verified in `WitnessesAndErrata.lean` (`witness_all_main_theorems`).
- Minor boundary-regime discrepancies in intermediate statements of `arXiv:2602.18946v2` (such as $\tau_1 = 0$ when $\gamma \ge \sqrt{\ln 2}$, the base index $S_{\tau_1} b^{t-\tau_1}$ and strict $<$ in Lemma A.4, and the $\varepsilon = 4n$ edge case in the strict inequality of Theorem 3.4) are documented with machine-checked counterexamples (`erratum_tau1_upper_false`, `erratum_overshoot_upper_false`, `erratum_tau_final_bound_false`, `erratum_tau_bound_formula_false`, `erratum_tau2_strict_upper_false`, `erratum_sgd_tail_at_4n_false`) in `## Formalization Notes`.
