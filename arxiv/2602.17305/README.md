# Hyper-Contractivity and Entropy Decay in Discrete Time (`arXiv:2602.17305v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of Justin Salez, *"Hyper-contractivity and entropy decay in discrete time"* (`arXiv:2602.17305v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero external megatheorem or conditional conjecture hypotheses.

## Formalization Notes

The notes below record two minor sign/boundary discrepancies observed while formalizing Justin Salez, *"Hyper-contractivity and entropy decay in discrete time"* (`arXiv:2602.17305v1`, `draft.tex`). Neither affects the main theorem (`Theorem 1`), which holds unconditionally as stated.

### 1. Nonnegativity clipping in the finite-state mixing-time display (`draft.tex`, `arXiv:2602.17305v1`, Section 2, lines 113–119)

* **Compiled source statement**: On finite state spaces, for a measure-preserving Markov semigroup $(P_t)_{t \ge 0}$ satisfying $\|P_t f\|_{1 + e^{4\beta t}} \le \|f\|_2$ ($\beta > 0$) with minimum stationary mass $\pi_\star := \min_{x \in \mathbb{X}} \pi(x)$, line 114 writes
  $$\forall \varepsilon \in (0, 1), \quad \mathrm{t}_{\textsc{mix}}(\varepsilon) \le \frac{1}{4\beta}\left[\log\log\frac{1}{\pi_\star} + \log\frac{1}{\varepsilon^2}\right],$$
  where $\mathrm{t}_{\textsc{mix}}(\varepsilon) := \min\{t \ge 0 : \forall \mu \in \mathcal{P}(\mathbb{X}),\ \mathrm{d}_{\textsc{tv}}(\mu P_t, \pi) \le \varepsilon\}$.
* **Note**: Solving $e^{-4\beta t} \log(1 / \pi_\star) \le \varepsilon^2$ over $t \ge 0$ yields $t = \max\!\left(0, \frac{1}{4\beta}[\log\log(1 / \pi_\star) + \log(1 / \varepsilon^2)]\right)$. Whenever $\pi_\star > e^{-1}$ — for instance on the uniform two-point space $\mathbb{X} = \mathrm{Fin}\,2$ with $\pi = (1/2, 1/2)$, where $\pi_\star = 1 / 2$ and $\log(1 / \pi_\star) = \log 2 \in (0, 1)$ — and $\varepsilon \in (\sqrt{\log(1 / \pi_\star)}, 1)$, the quantity $\log\log(1 / \pi_\star) + \log(1 / \varepsilon^2) = \log(\varepsilon^{-2} \log 2)$ is strictly negative, whereas $\mathrm{t}_{\textsc{mix}}(\varepsilon) \ge 0$ by definition.
* **Lean counterexample**: In `Papers/arxiv-2602.17305/SemigroupMixing.lean`, the continuous-time symmetric flip generator `Matrix.flipGeneratorFinTwo` on `Fin 2` with uniform stationary distribution $\pi = (1/2, 1/2)$ satisfies `Matrix.IsMarkovGenerator`, stationarity `π ᵥ* flipGeneratorFinTwo = 0`, full support $\pi_\star = 1 / 2 > 0$, and $(2 \to 1 + e^{4 t})$-hyper-contractivity for all $t \ge 0$ at $\beta = 1 > 0$ (`Papers.arxiv_2602_17305.isHypercontractive_expKernel_flipGeneratorFinTwo`). At $\varepsilon = 9 / 10 \in (0, 1)$, `Papers.arxiv_2602_17305.not_ctmcMixingTime_flipGeneratorFinTwo_le_unclipped` proves that $\mathrm{t}_{\textsc{mix}}(9 / 10) = 0$ while $\frac{1}{4}[\log\log 2 + \log(100 / 81)] < 0$.
* **Amended statements**: `Papers/arxiv-2602.17305/SemigroupMixing.lean` proves:
  * `Papers.arxiv_2602_17305.ctmcMixingTime_le_max_zero_of_isHypercontractive`: for every nontrivial finite state space with strictly positive stationary distribution $\pi$ and every $\varepsilon \in (0, 1)$,
    $$\mathrm{t}_{\textsc{mix}}(\varepsilon) \le \max\!\left(0,\ \frac{1}{4\beta}\left[\log\log\frac{1}{\pi_\star} + \log\frac{1}{\varepsilon^2}\right]\right);$$
  * `Papers.arxiv_2602_17305.ctmcMixingTime_le_of_isHypercontractive_of_sq_le`, `Papers.arxiv_2602_17305.ctmcMixingTime_le_of_isHypercontractive_of_le_half`, and `Papers.arxiv_2602_17305.ctmcMixingTime_le_of_isHypercontractive_of_inf'_le_exp_neg_one`: the unclipped bound holds whenever $\varepsilon^2 \le \log(1 / \pi_\star)$, in particular for all $\varepsilon \in (0, 1 / 2]$ on any nontrivial finite state space and for all $\varepsilon \in (0, 1)$ whenever $\pi_\star \le e^{-1}$.

### 2. Parenthetical scalar convexity sign (`draft.tex`, `arXiv:2602.17305v1`, Section 3, line 156)

* **Compiled source statement**: In the proof of Theorem 1 (`Section 3`, line 156), the parenthetical justification for $\int f \varphi\,\mathrm{d}\pi \le \int f \log f\,\mathrm{d}\pi$ (under $\int e^\varphi\,\mathrm{d}\pi \le 1$ and $\int f\,\mathrm{d}\pi = 1$) writes *"or just the convexity estimate $u \log u \ge 1 - u$ applied to $u = f e^{-\varphi}$"*.
* **Note**: For every $u \in (0, 1)$, $u \log u < 0 < 1 - u$; the tangent-line convexity inequality for $u \mapsto u \log u$ at $u = 1$ has the opposite sign on the right-hand side, $u \log u \ge u - 1$ (which rearranges for $u = f e^{-\varphi}$ after multiplying by $e^\varphi$ to $f(\log f - \varphi) \ge f - e^\varphi$, integrating to $\int f \varphi\,\mathrm{d}\pi \le \int f \log f\,\mathrm{d}\pi + \int e^\varphi\,\mathrm{d}\pi - \int f\,\mathrm{d}\pi \le \int f \log f\,\mathrm{d}\pi$).
* **Lean counterexample and amended statement**: In `Papers/arxiv-2602.17305/EntropyContraction.lean`, `Papers.arxiv_2602_17305.not_one_sub_le_mul_log_of_mem_Ioo` proves $\neg(1 - u \le u \log u)$ for all $u \in (0, 1)$, `Papers.arxiv_2602_17305.sub_one_le_mul_log` proves $u - 1 \le u \log u$ for all $u \ge 0$, and `Papers.arxiv_2602_17305.integral_mul_le_integral_mul_log_of_integral_exp_le_one` deduces the displayed inequality $\int f \varphi\,\mathrm{d}\pi \le \int f \log f\,\mathrm{d}\pi$ on line 158.

## Source & Attribution

* **Title**: *Hyper-contractivity and entropy decay in discrete time*
* **Author**: Justin Salez
* **Copyright**: Copyright © 2026 Justin Salez, retained under the license below.
* **Source**: https://arxiv.org/abs/2602.17305 (exact formalized version: `arXiv:2602.17305v1`, 2026-02-19)
* **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), https://creativecommons.org/licenses/by/4.0/ (full legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
* **Disclaimer of Warranties**: The original work is licensed without warranties of any kind; see Section 5 (Disclaimer of Warranties and Limitation of Liability) of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
* **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv-2602.17305.lean` and `Papers/arxiv-2602.17305/*.lean`) and companion documentation (`README.md`) are an AI-generated formalization adapted from the source preprint by translating and formalizing its mathematical definitions, theorems, proofs, continuous-time comparisons, and benchmark examples in Lean 4. No endorsement by or affiliation with the original author or copyright holder is implied.

## Mathematical Overview and Scope

Let $(X, \mathcal{A}, \pi)$ be an arbitrary probability space and $T : X \times \mathcal{A} \to [0, 1]$ a measure-preserving Markov transition kernel ($\pi T = \pi$). The central result (`Theorem 1`) proves that for any parameters $1 \le p \le q$, the one-step $(p \to q)$-hyper-contractivity estimate
$$\|T g\|_{L^q(\pi)} \le \|g\|_{L^p(\pi)} \qquad \forall g \in L^p(\pi)$$
implies the one-step Kullback–Leibler relative-entropy contraction estimate
$$\mathrm{H}(\mu T \mid \pi) \le \frac{p}{q}\,\mathrm{H}(\mu \mid \pi) \qquad \forall \mu \in \mathcal{P}(X),$$
requiring neither reversibility nor analytic regularity of $T$.

All definitions, theorems, Section 2 semigroup/mixing comparisons, Section 3 duality-and-convexity steps, Remark 1 converse counterexamples, and Section 1 benchmark instantiations are proved under standard Lean axioms inside `namespace Papers.arxiv_2602_17305`:

| Source section (`draft.tex`, `arXiv:2602.17305v1`) | Lean module | Key formalized results |
|:--- |:--- |:--- |
| Section 1 (measure pushforward $\mu T$, kernel action $T f$, hyper-contractivity, entropy contraction) & Section 3 (adjoint $T^\star$) | `Papers/arxiv-2602.17305/TransitionKernel.lean` | Measure pushforward $\mu T$ (`Measure.bind`), exponential Jensen inequality $e^{T h} \le T(e^h)$ (`exp_markovStepOp_le_markovStepOp_exp`), $L^p(\pi)$ Banach contraction (`lpOp`, $\|T\|_{p \to p} = 1$), Radon–Nikodym adjoint $T^\star$ (`adjointOp`), pushforward density $\mathrm{d}(\mu T)/\mathrm{d}\pi =^{\text{a.e.}} T^\star(\mathrm{d}\mu/\mathrm{d}\pi)$, signed expectation duality $\int g(T^\star f)\,\mathrm{d}\pi = \int f(T g)\,\mathrm{d}\pi$, reversible self-adjointness, `IsHypercontractive`, and `HasEntropyContraction`. |
| Section 2 (`Theorem 1`, discrete iteration, `Remark 1`) & Section 3 (hyper-contractivity assumption and entropy-contraction goal) | `Papers/arxiv-2602.17305/EntropyContraction.lean` | Static hyper-contractivity to entropy contraction (`hasEntropyContraction_of_isHypercontractive`, `klDiv_bind_le_div_mul_of_isHypercontractive`, `klDiv_bind_le_of_eLpNorm_markovStepOp_le`), Section 3 exponential moment and Gibbs convexity lemmas, $n$-step geometric decay in relative entropy and total variation via Pinsker's inequality, and the reversible lazy-reset chain on $(\mathbb{N}, \pi_{\mathrm{geom}})$ (`exists_reversible_hasEntropyContraction_not_isHypercontractive`) showing regularity is necessary for any converse. |
| Section 2 (exponential hyper-contractivity, LSI, MLSI, exponential entropy decay, mixing time $\mathrm{t}_{\textsc{mix}}(\varepsilon)$) | `Papers/arxiv-2602.17305/SemigroupMixing.lean` | Single-instant static rate $2 / (1 + e^{4\beta t})$ (`klDiv_bind_le_two_div_one_add_exp`) and its strict improvement over $e^{-2\beta t}$ (`two_div_one_add_exp_four_mul_lt_exp_neg_two_mul`); finite-state continuous-time semigroup reduction $(\text{hyper-contractivity}) \implies \text{LSI} \implies \text{MLSI} \implies \text{entropy decay}$ (`hasLogSobolev_of_isHypercontractive_expKernel`, `HasLogSobolev.hasModifiedLogSobolev`, `HasModifiedLogSobolev.klDiv_bind_expKernel_le`); continuous-time mixing-time bounds (`ctmcMixingTime_le_max_zero_of_isHypercontractive` and unclipped corollaries) plus the `Fin 2` Bonami–Beckner witness. |
| Section 1 (hypercube & Ornstein–Uhlenbeck benchmarks) & Section 2 (non-reversible scope) | `Papers/arxiv-2602.17305/Examples.lean` | Bonami–Beckner noise kernel on the Boolean hypercube $\iota \to \mathrm{Bool}$ (`cubeNoiseKernel`, `hasEntropyContraction_cubeNoiseKernel_two_mul_sq`); Nelson's Ornstein–Uhlenbeck kernel on finite-dimensional Gaussian spaces (`ornsteinUhlenbeckKernel`, static rate $2 / (1 + e^{2 t})$ and sharp $e^{-2 t}$ rate via $p \to \infty$); and a non-reversible $(2 \to 4)$-hyper-contractive noisy directed cycle on `Fin 3` (`exists_nonreversible_isHypercontractive_hasEntropyContraction`). |

Umbrella module: `Papers/arxiv-2602.17305.lean` (`Papers.arxiv_2602_17305`).

## Formalization Notes and Notes

See `## Formalization Notes` for details and Lean references on two minor boundary/sign items in `arXiv:2602.17305v1`:
1. In the finite-state mixing-time display (`Section 2`, line 114), when $\pi_\star > e^{-1}$ (e.g. $\pi_\star = 1 / 2$ on `Fin 2`) and $\varepsilon \in (\sqrt{\log(1/\pi_\star)}, 1)$, $\log\log(1/\pi_\star) + \log(1/\varepsilon^2) < 0$ whereas $\mathrm{t}_{\textsc{mix}}(\varepsilon) = 0$; clipping with $\max(0, \dots)$ holds for all $\varepsilon \in (0, 1)$, and the unclipped bound holds whenever $\varepsilon^2 \le \log(1/\pi_\star)$ (in particular for all $\varepsilon \in (0, 1/2]$ on any nontrivial finite space).
2. In the parenthetical remark in `Section 3`, line 156, the scalar tangent inequality is written as $u \log u \ge 1 - u$ rather than $u \log u \ge u - 1$.
