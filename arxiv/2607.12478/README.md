# Extension of the Safeguarding Stepsize Interval in Adaptive Gradient Descent

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Saneatsu Kagawa and Nobuo Yamashita
- **Source**: `arXiv:2607.12478v1` (https://arxiv.org/abs/2607.12478)
- **Namespace**: `Papers.arxiv_2607_12478`
- **Entrypoint**: `Papers/arxiv_2607_12478.lean`

## Scope

This directory formalizes the mathematical definitions, safeguarding stepsize intervals,
algorithms, lemmas, theorems, perturbation schedules, and regularized logistic regression problem
of `arXiv:2607.12478v1` in Lean 4 on canonical `Mathlib` and `PaperLib` inner-product-space and
Fréchet-gradient carriers.

All declarations are proved under **standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`) with zero `megatheorem` axioms and zero external conjecture hypotheses. The
empirical iteration-history plots and step-count summary in Section 5 (Figures 1–2 and Table 1 on
the `"coil2000"` dataset from OpenML) are numerical benchmark reports; the mathematical content of
Section 5 (the four perturbation schedules $\gamma_k^1, \gamma_k^2, \gamma_k^3, \gamma_k^4$ and
proofs of their strict positivity and summability $\sum_{k=1}^\infty \gamma_k < \infty$, the
$\ell_2$-regularized empirical logistic regression objective, proofs of its Fréchet
differentiability, closed-form gradient, $\lambda$-strong convexity, gradient local Lipschitzness,
unique global minimizer existence, and end-to-end global convergence of all six compared methods —
AdGD-1, AdGD-2, BB\_AdGD-1, BB\_AdGD-2, Extended BB\_AdGD-1, and Extended BB\_AdGD-2) is formalized
in `Papers/arxiv_2607_12478/Experiments.lean`.

Two localized technical discrepancies in Appendix A, Lemma 6 and Appendix B, Lemma 9 (Eq. (34)) of
`arXiv:2607.12478v1` are documented with compiling counterexamples and adjusted formulations in
`## Formalization Notes`.

## Module Structure

| Module | Paper Section(s) | Main Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2607_12478/Defs.lean` | Section 1–2, Appendix A | Gradient descent step `gdStep` & `IsGDStep` (Eq. (2)), standard identity Eq. (3) (`norm_gdStep_sub_sq_eq`, `norm_gdStep_sub_sq_le`, `IsGDStep.norm_sub_sq_le`), local Lipschitz estimate `localLip` (Eq. (4)), stepsize ratio `IsStepRatio` (Eq. (5)), positive part `posPart`, and Appendix A Lemmas 4 (`convexOn_iff_sub_ge_inner_gradient`), 5 (`inner_gradient_gdStep_le_norm_sq`), and 6 (`sub_sub_inner_gradient_ge_norm_sub_sq_div`, `sub_sub_inner_gradient_ge_on_convex`, `sub_sub_inner_gradient_ge_on_closedBall_of_isMinOn`, `lipschitz2_closed_convex_counterexample`). |
| `Papers/arxiv_2607_12478/StepsizeInterval.lean` | Section 2, Section 3 | Stepsize rules `adgd0Step`, `adgd1Step`, `adgd2Step` (Eqs. (6)–(8)), branch comparisons (`adgd0Step_le_adgd1Step`, `adgd1_second_branch_lt_adgd2_second_branch`, `adgd2_first_branch_lt_adgd1_first_branch`), trajectory predicates `IsAdGD0`, `IsAdGD1`, `IsAdGD2`, safeguarding interval endpoints `lowerBound1`, `upperBound1`, `lowerBound2`, `upperBound2` (Eqs. (9)–(11) for Extended AdGD-1, with Eq. (11) the interval condition $t_k \in [l_k^{(1)}, u_k^{(1)}]$, and Eqs. (23)–(25) for Extended AdGD-2, with Eq. (25) the interval condition $t_k \in [l_k^{(2)}, u_k^{(2)}]$), interval non-emptiness `lowerBound1_le_upperBound1` & `lowerBound2_le_upperBound2`, and extended trajectories `IsExtAdGD1` & `IsExtAdGD2`. |
| `Papers/arxiv_2607_12478/ExtendedAdGD1.lean` | Section 2, Section 3.2 | Extended AdGD-1 Lyapunov step Lemma 1 (Eqs. (12)–(14), `extAdGD1_lyapunov_step_le`), telescoping coefficients `extAdGD1CoeffB` (Eq. (16)), iterate boundedness Lemma 2 (Eqs. (15)–(18), `extAdGD1_mem_closedBall`, `extAdGD1_isBounded`), positive stepsize lower bound Lemma 3 (Eqs. (19)–(21), `extAdGD1_step_ge_min`), global convergence in Section 3.2 Theorem 3 (Eq. (22), `extAdGD1_isBounded_and_isMinOn_of_mapClusterPt`, `extAdGD1_exists_isMinOn_tendsto`), and Section 2 Theorem 1 (`adgd0_exists_isMinOn_tendsto`, `adgd1_exists_isMinOn_tendsto`). |
| `Papers/arxiv_2607_12478/ExtendedAdGD2.lean` | Section 2, Section 3.2, Appendix B | Extended AdGD-2 Lyapunov step Lemma 7 (Eqs. (29)–(30), with Eq. (29) the one-step Lyapunov inequality, `extAdGD2_lyapunov_step_le`), telescoping coefficients `extAdGD2CoeffC` (Eq. (32)), iterate boundedness Lemma 8 (Eqs. (31)–(33), `extAdGD2_mem_closedBall`, `extAdGD2_isBounded`), positive stepsize lower bound Lemma 9 (Eqs. (34)–(36), `extAdGD2_step_ge_min_of_one_third_le`, `extAdGD2_step_ge_min`, `extAdGD2_minstep_counterexample_of_theta0_lt_one_third`), global convergence in Section 3.2 Theorem 4 and Appendix B Theorem 5 (`extAdGD2_isBounded_and_isMinOn_of_mapClusterPt`, `extAdGD2_exists_isMinOn_tendsto`), and Section 2 Theorem 2 (`adgd2_exists_isMinOn_tendsto`). |
| `Papers/arxiv_2607_12478/BarzilaiBorwein.lean` | Section 4 | Barzilai–Borwein curvature estimates `bbLambda1` ($\lambda_k^{(1)}$) and `bbStep` ($t_{\mathrm{BB}} = \lambda_k^{(2)}$, Eq. (26)), nonnegativity on convex functions (`bbLambda1_nonneg`, `bbStep_nonneg`), three-point median projection `median3` ($\mathrm{mid}\{t_{\mathrm{BB}}, l_k, u_k\}$) and 3-case ordering classification (`median3_of_le_left`, `median3_of_mem_Icc`, `median3_of_right_le`, `median3_mem_Icc`), BB-safeguarded stepsizes `extBBAdGD1Step` (Eq. (27)) & `extBBAdGD2Step` (Eq. (28)), trajectory predicates `IsExtBBAdGD1`, `IsExtBBAdGD2`, `IsBBAdGD1`, `IsBBAdGD2`, and global convergence theorems (`extBBAdGD1_exists_isMinOn_tendsto`, `bbAdGD1_exists_isMinOn_tendsto`, `extBBAdGD2_exists_isMinOn_tendsto`, `bbAdGD2_exists_isMinOn_tendsto`). |
| `Papers/arxiv_2607_12478/Experiments.lean` | Section 5 | Four perturbation schedules `gammaSeq1`–`gammaSeq4` ($\gamma_k^1$–$\gamma_k^4$) with positivity (`gammaSeq1_pos`–`gammaSeq4_pos`) and summability (`summable_gammaSeq1`–`summable_gammaSeq4`), per-sample and $\ell_2$-regularized empirical logistic regression objectives `sampleLogisticLoss` & `logisticRegLoss` (via `Real.sigmoid`), differentiability and gradient (`hasGradientAt_logisticRegLoss`), $\lambda$-strong convexity (`strongConvexOn_logisticRegLoss`), gradient Lipschitzness (`locallyLipschitz_gradient_logisticRegLoss`), unique global minimizer (`existsUnique_isMinOn_logisticRegLoss`), and joint global convergence of all six Section 5 methods (`logisticReg_six_methods_global_convergence`). |

## Formalization Notes

This section records two localized mathematical discrepancies identified in the compiled LaTeX
source of Saneatsu Kagawa and Nobuo Yamashita, *Extension of the safeguarding stepsize interval in
Adaptive Gradient Descent* (`arXiv:2607.12478v1`, `main-2.tex`), together with their compiling
counterexamples and adjusted formulations in `namespace Papers.arxiv_2607_12478`. Neither
discrepancy affects the paper's main convergence theorems (Theorems 1–5; note that in `main-2.tex`,
Section 3.2 Theorem 3 establishes global convergence for Extended AdGD-1, whereas Section 3.2
Theorem 4 and Appendix B Theorem 5 state and prove global convergence for Extended AdGD-2).

---

### 1. Appendix A, Lemma 6 (`main-2.tex`, lines 734–740)

### Compiled Source Statement
In `main-2.tex`, lemmas use an independent global counter 1–9, so the third lemma of Appendix A is
Lemma 6 (`main-2.tex`, lines 734–740). Lemma 6 states (without proof, citing Theorem 2.1.5 in
Nesterov [9]) that if $\mathcal{C} \subset \mathbb{R}^d$ is a closed convex set and
$f : \mathcal{C} \to \mathbb{R}$ is a convex function whose gradient $\nabla f$ is $L$-Lipschitz
continuous on $\mathcal{C}$ (our counterexample below is a smooth convex quadratic on all of
$\mathbb{R}^2$, hence restricts to $\mathcal{C}$), then for all $x, y \in \mathcal{C}$,
$$f(x) - f(y) - \langle \nabla f(y), x - y \rangle \geq \frac{1}{2L} \|\nabla f(x) - \nabla f(y)\|^2.$$
In Nesterov's proof of Theorem 2.1.5 (for $\mathcal{C} = \mathbb{R}^d$), one defines the tilted
convex function $\phi(z) := f(z) - f(y) - \langle \nabla f(y), z - y \rangle \geq 0$ and evaluates
the $L$-smoothness upper bound between $x$ and the auxiliary gradient step
$$z^+ := x - \frac{1}{L} \nabla \phi(x) = x - \frac{1}{L} (\nabla f(x) - \nabla f(y)).$$
When $\mathcal{C}$ is a proper closed convex subset of $\mathbb{R}^d$, the auxiliary point $z^+$
need not belong to $\mathcal{C}$ even when $x, y \in \mathcal{C}$ (for example, when $\nabla f(x) -
\nabla f(y)$ has a component orthogonal to the affine hull of $\mathcal{C}$), and if $\nabla f$ has
a smaller Lipschitz constant along $\mathcal{C}$ than in directions transverse to $\mathcal{C}$,
the localized inequality on $\mathcal{C}$ can fail.

### Compiling Counterexample
- **Declaration**: `Papers.arxiv_2607_12478.lipschitz2_closed_convex_counterexample`
  (`Papers/arxiv_2607_12478/Defs.lean`, lines 443–509)
- **Construction**: On $E = \mathbb{R}^2$ (`EuclideanSpace ℝ (Fin 2)`) with $u = (1, 2)$, consider
  the continuously differentiable convex quadratic
  $$f(z_0, z_1) = \frac{1}{2} \langle u, z \rangle^2 = \frac{1}{2} (z_0 + 2 z_1)^2$$
  and the proper closed convex segment
  $$\mathcal{C} = [0, 1] \times \{0\} \subset \mathbb{R}^2.$$
  For all $a, b \in \mathcal{C}$, $a_1 = b_1 = 0$, so
  $$\|\nabla f(a) - \nabla f(b)\| = |a_0 - b_0| \, \|u\| = \sqrt{5} \, \|a - b\| \leq 3 \, \|a - b\|,$$
  meaning $\nabla f$ is $L$-Lipschitz on $\mathcal{C}$ with $L = 3 > 0$. However, at
  $x = (1, 0) \in \mathcal{C}$ and $y = (0, 0) \in \mathcal{C}$, one has $f(x) = 1/2$, $f(y) = 0$,
  $\nabla f(y) = (0, 0)$, and $\nabla f(x) = u = (1, 2)$, so
  $$f(x) - f(y) - \langle \nabla f(y), x - y \rangle = \frac{1}{2} < \frac{5}{6} = \frac{1}{2L} \|\nabla f(x) - \nabla f(y)\|^2.$$

### Adjusted formulations
- **Global or step-invariant $L$-smoothness**:
  `Papers.arxiv_2607_12478.sub_sub_inner_gradient_ge_norm_sub_sq_div` (`Defs.lean`, lines 290–334)
  and `Papers.arxiv_2607_12478.sub_sub_inner_gradient_ge_on_convex` (`Defs.lean`, lines 342–391)
  prove the two-point cocoercivity bound whenever $\nabla f$ is $L$-Lipschitz on the whole space or
  on a convex set $\mathcal{C}$ satisfying $x - \frac{1}{L}(\nabla f(x) - \nabla f(y)) \in
  \mathcal{C}$.
- **Minimizer-centered closed ball (exact setting used in Section 3.2 Theorem 3 and Appendix B Theorem 5)**:
  Every application of Lemma 6 in the paper (`main-2.tex`, lines 432–435 in the proof of Section 3.2
  Theorem 3 and line 927 in the proof of Appendix B Theorem 5) takes $\mathcal{C} = \overline{B}(x^*, R)$
  centered at a global minimizer $x^*$ ($\nabla f(x^*) = 0$) and evaluates the inequality at
  $x = x^*$ and $y = x^k \in \overline{B}(x^*, R)$. In this setting,
  `Papers.arxiv_2607_12478.sub_sub_inner_gradient_ge_on_closedBall_of_isMinOn` (`Defs.lean`,
  lines 399–421) proves that for every $y \in \overline{B}(x^*, R)$, the auxiliary point
  $$z^+ = x^* - \frac{1}{L}(\nabla f(x^*) - \nabla f(y)) = x^* + \frac{1}{L}\nabla f(y)$$
  automatically satisfies
  $$\|z^+ - x^*\| = \frac{1}{L}\|\nabla f(y) - \nabla f(x^*)\| \leq \|y - x^*\| \leq R,$$
  so $z^+ \in \overline{B}(x^*, R)$ by $L$-Lipschitzness on $\overline{B}(x^*, R)$, and hence
  $$f(x^*) - f(y) - \langle \nabla f(y), x^* - y \rangle \geq \frac{1}{2L} \|\nabla f(y)\|^2$$
  holds unconditionally for all $y \in \overline{B}(x^*, R)$ without any assumption on $f$ outside
  $\overline{B}(x^*, R)$.

---

### 2. Appendix B, Lemma 9 (Eq. (34), `main-2.tex` lines 864–915)

### Compiled Source Statement and Proof Step
In Appendix B, Lemma 9 (Eq. (34), `main-2.tex` lines 864–870) states that under the Extended AdGD-2
stepsize condition Eq. (25) (which assumes $t_0 > 0$ and $\theta_0 > 0$ in Section 3.2 Theorem 4 at
lines 484–488, or $\theta_0 \geq 0$ in Appendix B Theorem 5 at line 920), the stepsizes satisfy
$$t_k \geq \min\left\{t_0, \frac{\delta}{\sqrt{3} L}\right\} > 0 \quad (k = 0, 1, \ldots).$$
In the proof of the base case $k = 1$ (`main-2.tex`, line 897), the authors write
$$t_1 = \sqrt{\frac{2}{3} + \theta_0}\, t_0 \geq t_0 \quad (\because \theta_0 = 1/3),$$
invoking the specific parameter choice $\theta_0 = 1/3$ from Section 5 (`main-2.tex`, line 601).
When $0 \leq \theta_0 < 1/3$, one has $\sqrt{\frac{2}{3} + \theta_0} < 1$, so
$t_1 = \sqrt{\frac{2}{3} + \theta_0}\, t_0 < t_0$ whenever Case 1 (Eq. (35)) is active at $k = 1$.

### Compiling Counterexample
- **Declaration**:
  `Papers.arxiv_2607_12478.extAdGD2_minstep_counterexample_of_theta0_lt_one_third`
  (`Papers/arxiv_2607_12478/ExtendedAdGD2.lean`, lines 503–555)
- **Construction**: On $E = \mathbb{R}$ with $f(z) = \frac{1}{2} z^2$ ($L = 1$, $x^* = 0$),
  $\delta = 1/2 \in (0, 1)$, $\gamma_k \equiv 0$, $x^0 = 1$, $t_0 = 1/10$, and
  $\theta_0 = 1/6 \in (0, 1/3)$, the AdGD-2 / Extended AdGD-2 trajectory takes the first branch at
  $k = 1$ (since $2 t_0^2 L_1^2 - 1 = 2/100 - 1 < 0$), giving
  $$t_1 = \sqrt{\frac{2}{3} + \frac{1}{6}} \cdot \frac{1}{10} = \frac{\sqrt{5/6}}{10} < \frac{1}{10} = \min\left\{t_0, \frac{\delta}{\sqrt{3} L}\right\}.$$

### Adjusted formulations
- **Under $\theta_0 \geq 1/3$ (including the Section 5 initialization $\theta_0 = 1/3$ at line 601
  cited at line 897)**:
  `Papers.arxiv_2607_12478.extAdGD2_step_ge_min_of_one_third_le` (`ExtendedAdGD2.lean`,
  lines 444–453) proves the exact bound $t_k \geq \min\{t_0, \frac{\delta}{\sqrt{3} L}\}$ for all
  $k \in \mathbb{N}$.
- **For arbitrary $\theta_0 \geq 0$ (covering both $\theta_0 > 0$ in Section 3.2 Theorem 4 and
  $\theta_0 \geq 0$ in Appendix B Theorem 5 and Section 2 Theorem 2)**:
  `Papers.arxiv_2607_12478.extAdGD2_step_ge_min` (`ExtendedAdGD2.lean`, lines 457–467) proves the
  uniform positive lower bound
  $$t_k \geq \min\left\{\sqrt{\frac{2}{3}}\, t_0, \frac{\delta}{\sqrt{3} L}\right\} > 0 \quad \forall k \in \mathbb{N},$$
  because after any Case 1 update at $k \geq 1$, $\theta_k = \sqrt{\frac{2}{3} + \theta_{k-1}} \geq
  \sqrt{\frac{2}{3}} > \frac{1}{3}$, so no further contraction below
  $\sqrt{\frac{2}{3} + \theta_0}\, t_0$ can occur for $k \geq 2$. This uniform positive lower bound
  suffices to prove Theorems 4, 5, and 2 for all $\theta_0 \geq 0$.

## Source & Attribution

- **Title**: *Extension of the safeguarding stepsize interval in Adaptive Gradient Descent*
- **Authors / Creators**: Saneatsu Kagawa and Nobuo Yamashita
- **Copyright Notice**: Copyright © 2026 Saneatsu Kagawa, Nobuo Yamashita
- **Source**: https://arxiv.org/abs/2607.12478 (`arXiv:2607.12478v1`)
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`)
  - Canonical license URL: https://creativecommons.org/licenses/by/4.0/
  - Full legal code: https://creativecommons.org/licenses/by/4.0/legalcode
- **Disclaimer of Warranties**: The original work is provided "as-is" without warranties or
  representations of any kind, as set forth in Section 5 of the CC BY 4.0 license
  (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Adaptation / Modification Notice**: This directory and `Papers/arxiv_2607_12478.lean` are an
  adapted work (an AI-generated Lean 4 formalization and accompanying documentation) derived from
  the `arXiv:2607.12478v1` LaTeX source in the source archive. The mathematical
  definitions, lemmas, theorems, and proofs have been translated into Lean 4.
- **Non-Endorsement Notice**: Nothing in this formalization constitutes or implies any support,
  sponsorship, or endorsement by Saneatsu Kagawa, Nobuo Yamashita, or any affiliated institution.
