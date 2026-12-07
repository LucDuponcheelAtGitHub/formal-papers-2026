# Formalization of *Constrained Variable Projection for Structured Problems* (`arXiv:2606.23939`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of the mathematical theory in
Emanuele Zangrando, Sara Venturini, Francesco Rinaldi, and Francesco Tudisco,
*Constrained Variable Projection for Structured Problems* (`arXiv:2606.23939`).

All formalized results are proved under standard Lean axioms.

## Formalization Notes

Source: Emanuele Zangrando, Sara Venturini, Francesco Rinaldi, Francesco Tudisco,
*Constrained Variable Projection for Structured Problems*, `arXiv:2606.23939`
(`arxiv_preprint.tex`).

### 1. Lemma 5.2 (`\label{stepsize}`, equation `\label{eq:1lb}`, `arxiv_preprint.tex:1199-1229`)

### Compiled statement

Lemma 5.2 (`arxiv_preprint.tex:1199-1229`) states that both the stepsize lower bound
$$\alpha_t \ge \bar\alpha_t := \min\!\left\{1, \frac{g_t}{L \bar\Delta^2}\right\} \qquad \text{(equation \texttt{eq:1lb})}$$
and the sufficient decrease condition
$$\widehat f_U(\theta^{(t)}) - \widehat f_U(\theta^{(t+1)}) \ge \rho \bar\alpha_t g_t \qquad \text{(equation \texttt{eq:2ar})}$$
hold when $\alpha_t$ is chosen by the Armijo backtracking rule (`arxiv_preprint.tex:1186-1197`, with $\gamma \in (0, \tfrac12)$ and $\delta \in (0, 1)$) with $\rho = \gamma \min\{1, 2\delta(1-\gamma)\}$, keeping the original Lipschitz constant $L$.

### Discrepancy and formal counterexample

When $2\delta(1-\gamma) < 1$, equation (`eq:1lb`) does not hold in general for the original constant $L$. In `Papers/arxiv_2606_23939/Convergence.lean`, `Papers.arxiv_2606_23939.counterexample_lemma_stepsize_armijo_lower_bound` exhibits an explicit instance satisfying all standing hypotheses:

- $\mathcal{C}_A = \{0\} \subset \mathbb{R}$ ($\Delta_A = 0$, $\bar\Delta = 1$), $E_2 = \mathbb{R}$,
- $f(\theta_1, \theta_2) = \tfrac12 \theta_2^2$ with $1$-Lipschitz gradient $\nabla f(\theta_1, \theta_2) = (0, \theta_2)$ ($L = 1$),
- $\theta = (0, \tfrac12)$, BLMO output $\bar\theta = (0, -\tfrac12)$, gap $g = \tfrac12$,
- Armijo parameters $\gamma = \tfrac14 \in (0, \tfrac12)$ and $\delta = \tfrac14 \in (0, 1)$ (so $2\delta(1-\gamma) = \tfrac38 < 1$).

Here $\alpha = \delta^0 = 1$ fails the Armijo test ($f(\theta) - f(\theta + d) = 0 < \tfrac18$), while $\alpha = \delta^1 = \tfrac14$ passes ($f(\theta) - f(\theta + \tfrac14 d) = \tfrac{3}{32} \ge \tfrac{1}{32}$), so Armijo selects $\alpha = \tfrac14$, whereas $\bar\alpha = \min\{1, \tfrac{1/2}{1 \cdot 1}\} = \tfrac12 > \tfrac14$.

### Adjusted formulation and downstream impact

As the authors themselves observe inside the proof (`arxiv_preprint.tex:1396`), setting
$$c := \min\{1, 2\delta(1-\gamma)\} > 0, \qquad \tilde L := \frac{L}{c} \ge L$$
yields a valid Lipschitz constant $\tilde L$ for $\nabla \widehat f_U$ such that:

1. When $2\delta(1-\gamma) \ge 1$ ($c = 1$), the unrescaled lower bound (`eq:1lb`) holds verbatim (`Papers.arxiv_2606_23939.lemma_stepsize_armijo_verbatim_of_ge_one`).
2. For all $\gamma \in (0, \tfrac12)$ and $\delta \in (0, 1)$, the sufficient decrease condition (`eq:2ar`) holds verbatim with the original $L$ and $\rho = \gamma c$ (`Papers.arxiv_2606_23939.lemma_stepsize_armijo_sufficient_decrease`), and (`eq:1lb`) holds with $\tilde L$ (`Papers.arxiv_2606_23939.lemma_stepsize_armijo_repaired`).
3. Applying Theorem 5.1 (`Papers.arxiv_2606_23939.theorem_convergence`) to $(\tilde L, \gamma)$ cancels $c$ in $\tilde L / \gamma = L / (\gamma c) = L / \rho$ and recovers the exact stated convergence rate of Theorem 5.1 with the original $(L, \rho)$ (`Papers.arxiv_2606_23939.theorem_convergence_armijo`).

## Source & Attribution

- **Title**: *Constrained Variable Projection for Structured Problems*
- **Author(s)**: Emanuele Zangrando, Sara Venturini, Francesco Rinaldi, Francesco Tudisco
- **Copyright**: Copyright © 2026 Emanuele Zangrando, Sara Venturini, Francesco Rinaldi, Francesco Tudisco (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.23939 (`arXiv:2606.23939v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Mathematical Coverage

Every mathematical definition, proposition, theorem, lemma, and algebraic identity in Sections 3–6
of `arxiv_preprint.tex` is formalized faithfully:

- **Section 3.2 (General bilevel formulation)**: Tikhonov absorption into row-stacked least
  squares, positive definiteness and smallest-eigenvalue lower bound for $M_\lambda^\top M_\lambda$,
  full-column-rank characterization, Moore–Penrose pseudoinverse identification, unique closed-form
  lower-level minimizer, orthogonal range projector properties, and bilevel-to-single-level
  equivalence.
- **Section 3.3 (Reduced gradient & hypergradient)**: orthogonal decomposition of the generalized
  upper-level residual, chain rule, implicit differentiation of $\widehat w(\theta)$, generalized
  hypergradient formula with $\Gamma = M_U (M_L^\top M_L)^{-1}$, vanishing coupling term in the
  symmetric VarPro case, and vector–Jacobian product representation of the cross-Hessian action.
- **Section 3.4 (Structured lower-level constraints & Proposition 3.1)**: $Q$-norm quadratic
  completion, conjugation of the $Q$-metric projection to the Euclidean Chebyshev projection via
  $Q^{1/2}$, Gram-matrix normal equations and global $C^\infty$-smoothness for affine constraints,
  Proposition 3.1 (`proposition_differentiability_optimalconstrained`) characterizing global
  differentiability of $\Pi(M, y)$ on Chebyshev sets as affineness, and positive/negative witnesses.
- **Sections 4–5 (Algorithms 1–2, Theorem 5.1, Lemma 5.2)**: Block Linear Minimization Oracle
  (BLMO) existence and closed-form unconstrained normalized-gradient step, CR-VarPro feasibility
  invariance, exact equivalence between vanishing Frank–Wolfe gap $g_t = 0$ and product-set
  first-order stationarity, Theorem 5.1 (`theorem_convergence`) nonconvex convergence rate,
  Lemma 5.2 verification for canonical stepsizes (`lemma_stepsize_canonical`) and Armijo
  backtracking (including the discrepancy in equation `eq:1lb` when $2\delta(1-\gamma) < 1$,
  its formal counterexample `counterexample_lemma_stepsize_armijo_lower_bound`, the rescaled
  $\tilde L = L / c$ repair `lemma_stepsize_armijo_repaired` noted in the paper's proof, and the
  end-to-end Armijo convergence rate `theorem_convergence_armijo`), plus a joint non-vacuity
  witness. See `## Formalization Notes` for full details on the Lemma 5.2 repair.
- **Section 6 (Algebraic reformulations in Examples 2–3)**: closed-form unique lower-level solution
  and reduced objective for regularized dictionary learning (`dictLearning_lowerSol_isUniqueMin`),
  and scalar/batch scaling invariance for noiseless circular-convolution blind deconvolution
  (`blindDeconv_scale_invariance`, `blindDeconv_batch_scale_invariance`). Empirical MNIST/CIFAR-10
  and ResNet-18 training plots in Section 6 and prose conclusions in Section 7 carry no additional
  theorem statements.

## Module Map

- [`Papers/arxiv_2606_23939.lean`](Papers/arxiv_2606_23939/): top-level umbrella re-exporting all
  paper modules.
- [`Papers/arxiv_2606_23939/Defs.lean`](Papers/arxiv_2606_23939/Defs.lean): augmented objectives, normal/pseudoinverse/range
  projector definitions, $Q$-metric projection, `BlockSpace`, `IsBLMOOutput`, `fwGap`,
  `IsStationary`, `IsCRVarProSeq`, and `IsArmijoStep`.
- [`Papers/arxiv_2606_23939/BilevelVarPro.lean`](Papers/arxiv_2606_23939/BilevelVarPro.lean): Sections 3.2, 3.3, and
  Section 6 algebraic examples.
- [`Papers/arxiv_2606_23939/StructuredProjection.lean`](Papers/arxiv_2606_23939/StructuredProjection.lean): Section 3.4 and
  Proposition 3.1 (`proposition_differentiability_optimalconstrained`).
- [`Papers/arxiv_2606_23939/Convergence.lean`](Papers/arxiv_2606_23939/Convergence.lean): Sections 4–5, Theorem 5.1
  (`theorem_convergence`), Lemma 5.2 (`lemma_stepsize_canonical`, `lemma_stepsize_armijo_*`,
  `counterexample_lemma_stepsize_armijo_lower_bound`), and `theorem_convergence_armijo`.
- [`PaperLib/Analysis/InnerProductSpace/ChebyshevAffine.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/InnerProductSpace/ChebyshevAffine.lean):
  paper-independent theory of Motzkin's convexity theorem, Zarantonello's directional derivative
  formula, and global differentiability of Chebyshev/metric projections iff affine.
