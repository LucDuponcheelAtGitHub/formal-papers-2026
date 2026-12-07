# Algebraic $(s, t)$-Weak Tractability of Linear Tensor Product Problems in the Worst-Case Setting

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source file: `wt8.tex` (`arXiv:2606.13339`).

### 1. Domain of Uniform Boundedness of $b(x)$ (`wt8.tex`, Section 3, line 779)

- **Compiled source statement (`wt8.tex`, lines 776–779)**:
  For $x \in (0, 1)$, the proof writes $\ln j(x) = b(x) (\ln x^{-1})^t$ and states that under `(2.2)` ($\lim_{x \to 0^+} \ln j(x) / (\ln x^{-1})^t = 0$) there exists a constant $M$ such that
  $$\lim_{x \to 0^+} b(x) = 0 \quad \text{and} \quad 0 \le b(x) \le M \quad \text{for all } x \in (0, 1).$$
- **Note**:
  When the top eigenvalue multiplicity satisfies $m \ge 2$ (i.e., $\lambda_1 = \lambda_2 > 0$, which is permitted under the standing hypotheses $\lambda_1 > 1$ and $\lambda_2 > 0$ of Theorem 1.1), every $x \in (0, 1)$ satisfies $x^2 \lambda_1 < \lambda_1 = \lambda_2$, so $j(x) \ge 2$ and $\ln j(x) \ge \ln 2 > 0$. Because $(\ln x^{-1})^t \to 0^+$ as $x \to 1^-$ for every $t > 0$, it follows that
  $$\lim_{x \to 1^-} b(x) = \lim_{x \to 1^-} \frac{\ln j(x)}{(\ln x^{-1})^t} = +\infty.$$
  Hence $b(x)$ is not bounded above on the full open interval $(0, 1)$ whenever $m \ge 2$.
- **Formal counterexample**:
  - `Papers.arxiv_2606_13339.tendsto_bRatio_nhdsLT_one_of_eq` in [`Witnesses.lean`](Papers/arxiv_2606_13339/Witnesses.lean) proves $\lim_{x \to 1^-} b(x) = +\infty$ for any compact operator $S_1$ with $\lambda_1 = \lambda_2 > 0$ and any $t > 0$.
  - `Papers.arxiv_2606_13339.errata_wt8_line779_unbounded_on_Ioo` in [`Witnesses.lean`](Papers/arxiv_2606_13339/Witnesses.lean) instantiates this on the explicit compact diagonal operator `superExpMult2DiagOp` on $\ell^2(\mathbb{N}, \mathbb{R})$ with $\lambda_1 = \lambda_2 = e^2 > 1$ (which also satisfies `(1.3)` for every $t > 0$), disproving $\exists M,\, \forall x \in (0, 1),\, 0 \le b(x) \le M$.
- **Resolution in the proof**:
  In the remainder of the proof (`wt8.tex`, lines 785–845), $b$ is evaluated exclusively at points of the form $x = (\varepsilon / \lambda_1^{d/2})^{1/k}$ with $\varepsilon \in (0, 1)$, $d \in \mathbb{N}_+$, $1 \le k \le d$, and $\lambda_1 > 1$. Every such point satisfies
  $$0 < \left(\frac{\varepsilon}{\lambda_1^{d/2}}\right)^{1/k} \le \lambda_1^{-1/2} < 1,$$
  so all evaluation points lie in the compact-right subinterval $(0, r]$ with $r = \lambda_1^{-1/2} \in (0, 1)$. On $(0, r]$ for any $r \in (0, 1)$, $(\ln x^{-1})^t \ge (\ln r^{-1})^t > 0$ is bounded away from zero, so $0 \le b(x) \le M_r$ holds uniformly (`Papers.arxiv_2606_13339.exists_bdd_bRatio_on_Ioc` in [`EigenvalueDecay.lean`](Papers/arxiv_2606_13339/EigenvalueDecay.lean)). Using $r = \lambda_1^{-1/2}$ preserves all downstream inequalities in `wt8.tex` lines 785–855 and Theorem 1.1 unchanged.

## Source & Attribution

- **Title**: *A Note About Algebraic $(s, t)$-Weak Tractability Of Linear Tensor Product Problems In The Worst-Case Setting*
- **Author(s)**: Zirong Liu, Heping Wang
- **Copyright**: Copyright © 2026 Zirong Liu, Heping Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.13339 (`arXiv:2606.13339v1`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, preliminary lemmas, main theorems, remarks, and recalled background characterizations in Zirong Liu and Heping Wang, *A Note About Algebraic $(s, t)$-Weak Tractability Of Linear Tensor Product Problems In The Worst-Case Setting* (`arXiv:2606.13339`, `wt8.tex`), proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Tensor product setup & information complexity (`wt8.tex`, Section 1.1)**: $1$-indexed $d$-fold completed Hilbert tensor powers $H_d = H_1^{\widehat{\otimes} d}$ and $G_d = G_1^{\widehat{\otimes} d}$, compact tensor-power operators $S_d = S_1^{\widehat{\otimes} d}$, Gram operators $W_d = S_d^* S_d$, ordered squared singular values $\lambda_j$ and $\lambda_{d, j}$, worst-case error $e(n, d) = \sqrt{\lambda_{d, n+1}}$ under arbitrary continuous linear functionals $\Lambda^{\mathrm{all}}$, information complexity $n^X(\varepsilon, S_d)$ for $X \in \{\mathrm{ABS}, \mathrm{NOR}\}$ (`(1.1)`), and algebraic/exponential $(s, t)$-weak tractability (`ALG-(s, t)-WT` and `EXP-(s, t)-WT`).
- **Siedlecki–Weimar (`[SW15]`) characterizations (`wt8.tex`, Section 1.2)**: necessary and sufficient conditions for `ALG-(s, t)-WT` under `ABS` across $\lambda_1 < 1$ (`(1.2)`), $\lambda_1 = 1$ with top multiplicity $m = 1$ and $m > 1$, and $\lambda_1 > 1$ max-functional bounds and `[SW15, Lemma 3.12]`.
- **Preliminaries (`wt8.tex`, Section 2)**: univariate superlevel counting function $j(\varepsilon)$ (`(2.1)`), divergence criterion $j(\varepsilon) \to \infty \iff \forall j,\, \lambda_j > 0$, normalized problem $S_1' = \lambda_1^{-1/2} S_1$, **Lemma 2.1** (`(2.2)`), truncation index $a_\varepsilon(d)$, and **Lemma 2.2** (`(2.3)`).
- **Main theorem and remark (`wt8.tex`, Sections 1.2 & 3)**: **Theorem 1.1** (`ALG-(s, t)-WT` under `ABS` when $\lambda_1 > 1$ and $\lambda_2 > 0$ holds iff $t > 1$ and $\lim_{j \to \infty} (\ln(1/\lambda_j))^t / \ln j = \infty$) and **Remark 1** (equivalence with `ALG-(t, t)-WT` and with `EXP-(s, t)-WT` when $s > t$).
- **Non-vacuity and sharpness witnesses**: concrete compact diagonal operators on $\ell^2(\mathbb{N}, \mathbb{R})$ verifying joint satisfiability of Theorem 1.1 (`superExpDiagOp`), sharpness of $t > 1$ (`geomDiagOp`), sharpness of `(1.3)` (`slowLogDiagOp`), and the domain refinement documented in `## Formalization Notes`.

## Module Map

| Module | Contents |
|:--- |:--- |
| [`Papers/arxiv_2606_13339.lean`](Papers/arxiv_2606_13339/) | Top-level entry point re-exporting all modules of the formalization. |
| [`EigenvalueDecay.lean`](Papers/arxiv_2606_13339/EigenvalueDecay.lean) | Counting function $j(\varepsilon)$, extended-real decay `(1.3)`, polylogarithmic decay `(1.2)`, normalized ratio $b(x)$ on $(0, r]$, and multi-index superlevel bounds. |
| [`TensorProblem.lean`](Papers/arxiv_2606_13339/TensorProblem.lean) | $1$-indexed $d$-fold completed Hilbert tensor spaces and operators, Gram operators, compactness, and ordered squared singular values. |
| [`Complexity.lean`](Papers/arxiv_2606_13339/Complexity.lean) | $\Lambda^{\mathrm{all}}$ algorithms, worst-case error $e(n, d) = \sqrt{\lambda_{d, n+1}}$, information complexity `(1.1)`, and weak tractability predicates. |
| [`NormalizedProblem.lean`](Papers/arxiv_2606_13339/NormalizedProblem.lean) | Normalized operator $S_1'$, **Lemma 2.1**, truncation index $a_\varepsilon(d)$, **Lemma 2.2**, and logarithmic upper/lower complexity bounds. |
| [`MainTheorem.lean`](Papers/arxiv_2606_13339/MainTheorem.lean) | Proof of **Theorem 1.1** (necessity and sufficiency) and **Remark 1**. |
| [`SiedleckiWeimar.lean`](Papers/arxiv_2606_13339/SiedleckiWeimar.lean) | Section 1.2 Siedlecki–Weimar (`[SW15]`) classifications and bounds for $\lambda_1 < 1$, $\lambda_1 = 1$, and $\lambda_1 > 1$. |
| [`Witnesses.lean`](Papers/arxiv_2606_13339/Witnesses.lean) | Infinite-dimensional $\ell^2(\mathbb{N}, \mathbb{R})$ operator witnesses, sharpness counterexamples, and formal counterexample for `wt8.tex` line 779. |
