# Formalization of *A simple proof of rapid mixing on random regular graphs beyond uniqueness*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All line and label references below are to `main.tex` (`arXiv:2606.27545v1`).

### 1. Unrestricted $\log(1/\lambda)$ mixing-time bound in Theorem 1.1 (`thm:hard-core-model`)

#### Source location
- `main.tex`, lines 298–301 and lines 368–371 (`\begin{proof}[Proof of \cref{thm:hard-core-model}]`).

#### Note
Theorem 1.1 assumes $\delta \in (0, 1)$, an $n$-vertex graph $G$, and activity $\lambda$ (standing assumption $\lambda > 0$ from line 202) satisfying
$$\lambda \le \frac{1 - \delta}{-\lambda_{\min}(A_G) - 1},$$
and asserts $T_{\mathrm{mix}}(P_{\mathrm{GD}}) \le O\bigl(\frac{n^2}{\delta} \log \frac{1}{\lambda}\bigr)$. The proof (line 370) obtains
$$T_{\mathrm{mix}}(P_{\mathrm{GD}}) \le (1 + \lambda) n \delta^{-1} \log(4 / \mu_{\min})$$
and summarizes the remaining step as $\log(1 / \mu_{\min}) \le O(n \log(1 / \lambda))$.

Without an additional upper bound $\lambda \le c < 1$ (and ignoring the factor $1+\lambda$ as well as the additive $\log 4$), the inequality $T_{\mathrm{mix}}(P_{\mathrm{GD}}) \le C \frac{n^2}{\delta}\log(1/\lambda)$ fails on finite graphs for which $-\lambda_{\min}(A_G) - 1 < 1$, because the hypothesis $\lambda \le (1 - \delta)/(-\lambda_{\min}(A_G) - 1)$ admits values $\lambda \ge 1$ and sequences $\lambda \to 1^-$ where $\log(1/\lambda) \le 0$ or $\log(1/\lambda) \to 0^+$. In contrast, for every graph with $n \ge 1$ vertices (so $|\mathcal{I}(G)| \ge 2$), the worst-case initial total-variation distance at time $t = 0$ is at least $1/2 > 1/4$, forcing $T_{\mathrm{mix}}(P_{\mathrm{GD}}) \ge 1$.

Additionally, when $\lambda_{\min}(A_G) \ge -1$ (for instance, edgeless graphs where $\lambda_{\min}(A_G) = 0$, or disjoint unions of nonempty cliques where $\lambda_{\min}(A_G) = -1$), the denominator $-\lambda_{\min}(A_G) - 1$ is nonpositive. Expressing the local curvature condition directly as $0 \le (1 - \delta) + \lambda(1 + \lambda_{\min}(A_G))$ avoids this division restriction and agrees with $\lambda \le (1-\delta)/(-\lambda_{\min}(A_G) - 1)$ whenever $\lambda_{\min}(A_G) < -1$.

#### Lean counterexamples
In `Papers/arxiv_2606_27545/HardCoreMixing.lean`, the 3-vertex path graph $G = P_3$ (`SimpleGraph.pathGraph 3`, $n = 3$, connected) has $\lambda_{\min}(A_{P_3}) = -\sqrt{2} < -1$ (`minAdjEigenvalue_pathGraph_three`), so with $\delta = 1/4 \in (0, 1)$ the threshold is $\frac{3/4}{\sqrt{2} - 1} > 3/2 > 1$. Together with `one_le_strictMixingTime_of_nontrivial` and `one_le_mixingTime_of_nontrivial`, three explicit counterexamples satisfy every standing and local hypothesis of Theorem 1.1:
- **`hardCore_erratum_counterexample_at_one`** ($\lambda = 1$): $\lambda \le \frac{1-\delta}{-\lambda_{\min}(A_{P_3}) - 1}$ holds, yet for every $C > 0$, $C \frac{n^2}{\delta} \log(1/\lambda) = 0 < 1 \le T_{\mathrm{mix}}(P_{\mathrm{GD}})$.
- **`hardCore_erratum_counterexample_gt_one`** ($\lambda = 3/2 > 1$): $\lambda \le \frac{1-\delta}{-\lambda_{\min}(A_{P_3}) - 1}$ still holds, yet for every $C > 0$, $C \frac{n^2}{\delta} \log(1/\lambda) < 0 < 1 \le T_{\mathrm{mix}}(P_{\mathrm{GD}})$.
- **`hardCore_erratum_counterexample_lt_one`** ($\lambda \to 1^-$): for every $C > 0$, setting $\lambda = \exp(-\min(1/2, 1/(72 C))) \in (0, 1)$ satisfies $\lambda \le \frac{1-\delta}{-\lambda_{\min}(A_{P_3}) - 1}$ while $C \frac{n^2}{\delta}\log(1/\lambda) \le 1/2 < 1 \le T_{\mathrm{mix}}(P_{\mathrm{GD}})$.

#### Repaired formal statements
Using $Z_G(\lambda) \le (1 + \lambda)^n$ and $\lambda^{|I|} \ge \min(1, \lambda)^n$ gives $\mu_{\min} \ge (\min(1,\lambda)/(1+\lambda))^n$, yielding three exact repairs in `Papers/arxiv_2606_27545/HardCoreMixing.lean` (each proven for both `strictMixingTime` and `Matrix.mixingTime`, and under both $0 \le (1 - \delta) + \lambda(1 + \lambda_{\min}(A_G))$ and $\lambda_{\min}(A_G) < -1$ with $\lambda \le (1-\delta)/(-\lambda_{\min}(A_G)-1)$):
- **Global bound for all $\lambda > 0$** (`strictMixingTime_hardCore_le_uniform`, `strictMixingTime_hardCore_le_uniform_of_le`):
  $$T_{\mathrm{mix}}(P_{\mathrm{GD}}) \le 2(1+\lambda)\frac{n^2}{\delta}\log\left(2 + \lambda + \frac{1}{\lambda}\right).$$
- **Unit-interval bound for $\lambda \in (0, 1]$** (`strictMixingTime_hardCore_le_of_le_one`, `strictMixingTime_hardCore_le_of_le_one_of_le`):
  $$T_{\mathrm{mix}}(P_{\mathrm{GD}}) \le 6\frac{n^2}{\delta}\log\left(2 + \frac{1}{\lambda}\right).$$
- **Bounded-activity recovery for $\lambda \le c < 1$** (`strictMixingTime_hardCore_le_of_le_bound_of_le`, `exists_const_strictMixingTime_hardCore_le_of_le`): for every $c \in (0, 1)$, taking $C(c) = 6(1 + \log 2 / \log(1/c)) > 0$,
  $$T_{\mathrm{mix}}(P_{\mathrm{GD}}) \le C(c)\frac{n^2}{\delta}\log\frac{1}{\lambda}$$
  holds uniformly over all nonempty finite graphs $G$, $\delta > 0$, and $\lambda \in (0, c]$ satisfying the eigenvalue condition.

## Source & Attribution

- **Title**: *A simple proof of rapid mixing on random regular graphs beyond uniqueness*
- **Author(s)**: Andreas Göbel, Matthew Jenssen, Marcus Michelen, Marcus Pappik, Will Perkins, Leon Schiller
- **Copyright**: Copyright © 2026 Andreas Göbel, Matthew Jenssen, Marcus Michelen, Marcus Pappik, Will Perkins, Leon Schiller (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.27545 (`arXiv:2606.27545v1`); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All formalizable definitions, lemmas, and theorems of `main.tex` (`arXiv:2606.27545v1`) are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`s and no additional axioms:

- **Downward-closed Glauber spectral gap (`thm:main` / Theorem 1.2)**: Complete formalization of continuous-time Glauber dynamics $L$, integration by parts (`lem:ibp`), self-adjointness, spectral-gap equivalence via uniformization, conditioned families $(\mathcal{X}^{(v)}, \mu^{(v)}, L^{(v)})$, the commutator identity (`lem:commutator`), the Bochner-type inequality (`lem:bochner`), and the local PSD curvature criterion for $\gamma(L) \ge \delta$ (`le_glauberSpectralGap_of_posSemidef`, generalized to all $\delta \in \mathbb{R}$, alongside `poincare_of_posSemidef`).
- **Discrete-time comparison and mixing time**: Complete formalization of discrete-time Glauber dynamics $P_{\mathrm{GD}}$ (`eq:Glauber`), stochasticity, reversibility, nonnegativity of $\langle f, P_{\mathrm{GD}} f \rangle_\mu$, Dirichlet and spectral-gap comparisons (`eq:gapcomp`), primitivity, and $\log(4/\mu_{\min})$ mixing-time bounds for both the strict `< 1/4` paper convention (`strictMixingTime`) and the standard `≤ 1/4` convention (`Matrix.mixingTime`).
- **Hard-core model (`thm:hard-core-model` / Theorem 1.1)**: Formalized for arbitrary nonempty finite simple graphs $G$ via $\lambda_{\min}(A_G)$ using Cauchy eigenvalue interlacing on the residual induced graph $G^\sigma$, exactly matching the proof in the paper. (The introductory paragraph recalling Friedman's high-probability eigenvalue bound $\lambda_{\min}(A_G) = -2\sqrt{\Delta-1} + o_n(1)$ on random $\Delta$-regular graphs is informal background context rather than a theorem proved in the paper.)
- **Statement discrepancy in Theorem 1.1**: As discussed in `## Formalization Notes`, the stated bound $T_{\mathrm{mix}}(P_{\mathrm{GD}}) \le O((n^2/\delta)\log(1/\lambda))$ fails when $\lambda \ge 1$ or $\lambda \to 1^-$ under the unrestricted hypothesis $\lambda \le (1-\delta)/(-\lambda_{\min}(A_G) - 1)$. The formalization supplies both a global bound valid for all $\lambda > 0$ using $(1 + \lambda)\log(2 + \lambda + 1/\lambda)$ and bounded-activity theorems recovering $C(c)(n^2/\delta)\log(1/\lambda)$ whenever $\lambda \le c < 1$.

## Module Structure & Source Correspondence

| Module | Source section / label | Key Lean declarations |
|:--- |:--- |:--- |
| [DownwardClosedGlauber.lean](Papers/arxiv_2606_27545/DownwardClosedGlauber.lean) | Setup (`Main results`), `lem:ibp` | `IsDownwardClosed`, `IsFullSupportOn`, `birthRate`, `diffMinus`, `diffPlus`, `glauberGen`, `glauberSpectralGap`, `innerMu_neg_glauberGen`, `glauberGen_selfAdjoint`, `glauberSpectralGap_eq_sInf_dirichlet_ratio` |
| [DownwardClosedGlauber.lean](Papers/arxiv_2606_27545/DownwardClosedGlauber.lean) | Section 2: `lem:commutator`, `lem:bochner`, `th:main` | `condFamily`, `condMeasure`, `condGen`, `diffPlus_glauberGen`, `innerMu_glauberGen_self_ge`, `curvatureMatrix`, `bochner_curvature_ineq`, `poincare_of_posSemidef`, `le_glauberSpectralGap_of_posSemidef`, `finTwoUniform_nonvacuity` |
| [DiscreteComparison.lean](Papers/arxiv_2606_27545/DiscreteComparison.lean) | `eq:Glauber`, `eq:gapcomp`, $T_{\mathrm{mix}}$ | `glauberDiscrete`, `isStochasticMatrix_glauberDiscrete`, `isReversibleMeasure_glauberDiscrete`, `l2Inner_mulVec_glauberDiscrete_nonneg`, `dirichletEnergy_glauberDiscrete_eq_sum`, `dirichletEnergy_glauberDiscrete_ge`, `spectralGap_glauberDiscrete_ge`, `absSpectralGap_glauberDiscrete_ge`, `isPrimitive_glauberDiscrete`, `strictMixingTime`, `strictMixingTime_eq_sup'_sInf`, `strictMixingTime_quarter_glauberDiscrete_le_of_posSemidef`, `mixingTime_quarter_glauberDiscrete_le_of_posSemidef` |
| [HardCoreMixing.lean](Papers/arxiv_2606_27545/HardCoreMixing.lean) | Introduction, `thm:hard-core-model` & proof | `hardCoreZ`, `hardCoreMeasure`, `isDownwardClosed_indepSets`, `isFullSupportOn_hardCoreMeasure`, `birthRate_hardCoreMeasure`, `minAdjEigenvalue`, `minAdjEigenvalue_le_induce`, `activeVertices`, `quadratic_curvatureMatrix_hardCoreMeasure`, `posSemidef_curvatureMatrix_hardCoreMeasure_of_le`, `strictMixingTime_hardCore_le_log_mu_min`, `strictMixingTime_hardCore_le_uniform_of_le`, `exists_const_strictMixingTime_hardCore_le_of_le`, `pathGraph_three_hardCore_nonvacuity`, `hardCore_erratum_counterexample_at_one`, `hardCore_erratum_counterexample_gt_one`, `hardCore_erratum_counterexample_lt_one` |
| [../arxiv-2606.27545.lean](Papers/arxiv_2606_27545/) | Top-level umbrella | Re-exports all three paper modules |

## Verification

```bash
lake build
lake exe axioms --module 'Papers.arxiv_2606_27545'
```
