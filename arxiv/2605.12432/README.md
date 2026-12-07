# Stochastic Block Coordinate and Function Alternation for Multi-Objective Optimization (`arXiv:2605.12432v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the Block-SMOO algorithm and its non-convex, convex, and
Polyak–Łojasiewicz convergence rate theorems from Trang H. Tran and Luis Nunes Vicente,
*Stochastic block coordinate and function alternation for multi-objective optimization and learning*
(`arXiv:2605.12432v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled LaTeX source of
Trang H. Tran and Luis Nunes Vicente, *Stochastic block coordinate and function alternation for
multi-objective optimization and learning* (`arXiv:2605.12432v1`, `main.tex`)
during formalization in Lean 4, together with the verified theorems and repairs in
`Papers/arxiv_2605_12432/`.

### 1. Global Compatibility of Assumptions 3.1, 3.2, and 3.4 on $\mathbb{R}^n$

- **Source location**: Section 3.1 (Assumptions 3.1 and 3.2, `main.tex:366-392`) and Section 3.3
  (Assumption 3.4 and Theorem 3.3, `main.tex:529-549`).
- **Note**: Assumption 3.2 imposes a uniform second-moment bound
  $\mathbb{E}_\xi[\|\nabla g_k(x, \xi)\|^2] \le \sigma^2$ globally for every $x \in \mathbb{R}^n$,
  which implies $\|\nabla F_m(x)\| \le \sigma$ everywhere on $\mathbb{R}^n$ (Lemma A.1(a)). When
  combined globally on $\mathbb{R}^n$ with $L$-smoothness ($L > 0$, Assumption 3.1) and the
  $\mu$-Polyak–Łojasiewicz inequality $2\mu(F_m(x) - F^*) \le \|\nabla F_m(x)\|^2$ ($\mu > 0$,
  Assumption 3.4), the PL inequality forces $F_m(x) - F^* \le \sigma^2 / (2\mu)$ globally on
  $\mathbb{R}^n$, whereas $L$-smoothness implies that gradient-ascent steps
  $y \mapsto y + \frac{1}{L}\nabla F_m(y)$ grow $F_m(y) - F^*$ geometrically by $(1 + \mu / L)^k$
  unless $F_m(x) = F^*$ identically. Thus no non-constant function on $\mathbb{R}^n$ can satisfy
  Assumptions 3.1, 3.2, and 3.4 simultaneously on all of $\mathbb{R}^n$.
- **Lean formalization & repair**:
  - `weightedSumObj_eq_const_of_assump_pl` (`Papers/arxiv_2605_12432/AssumptionsAndBounds.lean`)
    proves formally that global Assumptions 3.1, 3.2, and 3.4 on $\mathbb{R}^n$ (`0 < s`, `0 < p`)
    imply `∀ x : EuclideanSpace ℝ (Fin n), weightedSumObj m f x = fStar`.
  - `HasUnbiasedBoundedStochGradOn S` (`Papers/arxiv_2605_12432/AssumptionsAndBounds.lean`) and
    `thm_pl_on` (`Papers/arxiv_2605_12432/PLConvergence.lean`) localize the unbiasedness and
    bounded second-moment conditions to a measurable set $S \subseteq \mathbb{R}^n$ containing the
    iterates almost surely, recovering the exact $\mathcal{O}(1/T)$ bound of Theorem 3.3 for
    non-constant $\mu$-PL objectives.
  - `witness_joint_nonvacuity` (`Papers/arxiv_2605_12432/NonVacuityWitness.lean`) instantiates a
    non-constant quadratic bi-objective problem on $\mathbb{R}^2$ with $\mu = 1$ and
    $S = \overline{B}(x^*, 160)$ (with $\sigma = 162$) jointly satisfying all assumptions and
    Theorems 3.1–3.3.

### 2. Omitted Step-Budget Factor $p$ in Appendix B Gradient Discrepancy

- **Source location**: Appendix B (proof of Theorem 3.1, `main.tex:820-850`).
- **Note**: In `main.tex:820`, the negative descent term is written as
  $-\alpha_t \mathbb{E}[\sum_{i=0}^{s-1} \|\nabla_{\sigma(i+1)} F_m(x^{t,i,0})\|^2]$, whereas lines
  824–825 expand $\sum_{i=0}^{s-1} \nabla_{\sigma(i+1)} F_m(x^{t,i,0})^\top \nabla_{\sigma(i+1)} F_m(x^{t,i,0})$
  as $\sum_{i=0}^{s-1}\sum_{j=0}^{p-1} \nabla_{\sigma(i+1)} F_m(x^{t,i,0})^\top \nabla_{\sigma(i+1)} f_{\pi(j)}(x^{t,i,0})$,
  which equals $p \sum_{i=0}^{s-1} \|\nabla_{\sigma(i+1)} F_m(x^{t,i,0})\|^2$ (omitting the factor
  $p = \sum_{k=1}^q m_k$ on the $x^{t,i,0}$ gradient term). Similarly, in line 840,
  $2\sigma L \sum_{i=0}^{s-1}\sum_{j=0}^{p-1} j \alpha_t \sigma = \alpha_t L \sigma^2 s p(p-1)$
  matches the stated right-hand bound because $\sum_{j=0}^{p-1} j = p(p-1)/2$.
- **Lean formalization & repair**:
  - `innerGradDiscrepancy` and `repaired_inner_grad_error_bound_on`
    (`Papers/arxiv_2605_12432/NonConvexDescent.lean`) retain the exact factor $p$ on
    $\sum_{i=0}^{s-1} \|U_{\sigma_t(i)}^\dagger \nabla F_m(x^{t,i,0})\|^2$ and prove
    $\mathbb{E}[A^t] \le |\alpha_t| L \sigma^2 s p(p-1)$.
  - Since $p \ge 1$ for any non-empty inner schedule (`0 < p`), $-p \|u\|^2 \le -\|u\|^2 \le -\frac{1}{2}\|v\|^2 + \|u - v\|^2$
    (`budget_neg_norm_sq_le_neg_half_norm_sq_add_norm_sub_sq` in
    `Papers/arxiv_2605_12432/NonConvexDescent.lean` and `appendixB_scaled_vs_unscaled_inequality` in
    `Papers/arxiv_2605_12432/NonVacuityWitness.lean`), preserving `outer_descent_bound_nonconvex_on`
    (Eq. (3.1)) and Theorem 3.1 without change.

### 3. Division by $T(T-1)$ at $T = 1$ in Theorem 3.3

- **Source location**: Section 3.3, proof of Theorem 3.3 (`main.tex:583-587`).
- **Note**: After multiplying the one-step recursion by $t(t+1)$ and summing over
  $t = 0, \dots, T-1$, `main.tex:583-587` obtains
  $(T-1)T \mathbb{E}[F_m(x^{T,0,0}) - F^*] \le (T-1) \frac{4}{\mu^2} L \sigma^2 p^2 (s + \frac{2Ls^3}{3\mu})$
  and divides both sides by $T(T-1)$, which vanishes when $T = 1$.
- **Lean formalization & repair**:
  - `thm_pl_on` (`Papers/arxiv_2605_12432/PLConvergence.lean`) establishes Theorem 3.3 for every
    integer $T \ge 1$ (`0 < T`): for $T = 1$, $\alpha_0 = 2/\mu$ satisfies $1 - \alpha_0 \mu = -1 \le 0$,
    yielding $\mathbb{E}[F_m(x^{1,0,0}) - F^*] \le \alpha_0^2 C_{\mathrm{PL}} = \frac{4 L \sigma^2 p^2 (3\mu s + 2 L s^3)}{3 \cdot 1 \cdot \mu^3}$
    directly from the $t = 0$ step without dividing by $T - 1$; for $T \ge 2$, the $t(t-1)$
    telescoping argument applies with $T(T-1) > 0$.

### 4. Minor Typographical Index Slips in Appendices A and B

- **Source location**: Appendix A, Lemma A.1(b) (`main.tex:757`), and Appendix B (`main.tex:858`).
- **Note**: In `main.tex:757`, the second bound of Lemma A.1(b) prints
  $\mathbb{E}[\|x^{t,i,j+1} - x^{t,i,i}\|^2] \le \alpha_t^2 \sigma^2$ with $x^{t,i,i}$ in place of
  $x^{t,i,j}$ (stated accurately as $\|x^{t,i,j+1} - x^{t,i,j}\|^2$ in the proof on lines 783 and
  788). In `main.tex:858`, the trailing noise term prints $\alpha_t^2 L \sigma^2 p^2$ instead of
  $\alpha_t^2 L \sigma^2 s p^2$ from line 855 before factoring $s$ into the bracket on line 859.
- **Lean formalization**: `condExp_and_integral_norm_step_sq_le_on`
  (`Papers/arxiv_2605_12432/AssumptionsAndBounds.lean`) and `outer_descent_bound_nonconvex_on`
  (`Papers/arxiv_2605_12432/NonConvexDescent.lean`) formalize the intended expressions.

## Source & Attribution

- **Title**: *Stochastic block coordinate and function alternation for multi-objective optimization and learning*
- **Author(s)**: Trang H. Tran, Luis Nunes Vicente
- **Copyright**: Copyright © 2026 Trang H. Tran, Luis Nunes Vicente (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.12432 (`arXiv:2605.12432v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Notes

- **Formalized content**: Every mathematical definition, algorithm, assumption, auxiliary lemma,
  appendix proof, and convergence theorem in Sections 1–3 and Appendices A–C of
  `arXiv:2605.12432v1` (`Algorithm 1`, `Assumptions 3.1–3.4`, `Lemma A.1`, `Theorem 3.1`,
  `Theorem 3.2`, and `Theorem 3.3`) is formalized under standard Lean axioms on canonical
  `EuclideanSpace ℝ (Fin n)` and `MeasureTheory`/`ProbabilityTheory` filtration carriers,
  interoperating with `TauCeti.HasLipschitzGrad`, `TauCeti.IsPolyakLojasiewicz`, and
  `Multiobjective.weightedObj` / `Multiobjective.IsEfficient`.
- **Trajectory-localized stochastic gradient oracle (`HasUnbiasedBoundedStochGradOn`)**: Both the
  global statements (`thm_nonconvex`, `thm_convex`, `thm_pl`) and trajectory-localized versions
  (`thm_nonconvex_on`, `thm_convex_on`, `thm_pl_on`) are formalized; the localized version avoids
  the collapse of non-constant $\mu$-PL functions under global bounded gradients on $\mathbb{R}^n$
  (see `## Formalization Notes`).
- **Empirical section boundary**: Section 4 (Figures 1–2, Table 1) reports
  numerical experiments on synthetic and Beijing Air Quality reduced-rank regression datasets and
  is outside the theoretical formalization.

## Module Map

- [`Papers/arxiv_2605_12432.lean`](Papers/arxiv_2605_12432/): root export module importing all
  submodules below.
- [`BlockDecomposition.lean`](Papers/arxiv_2605_12432/BlockDecomposition.lean): orthogonal coordinate block partition
  `(U_1, ..., U_s) = I_n` (`BlockPartition`), step-budget schedules `|π⁻¹(k)| = m_k`
  (`HasStepBudget`, `exists_hasStepBudget`), frequency-weighted objective `F_m` (`weightedSumObj`),
  smoothness and convexity inheritance, and Pareto efficiency links.
- [`Algorithm.lean`](Papers/arxiv_2605_12432/Algorithm.lean): three-loop Block-SMOO iteration (`blockSmooIterate`,
  Algorithm 1), telescoping identities, special-case reductions (stochastic BCD, alternating
  function minimization, SGD), lexicographic filtration measurability (`lexStepIndex`,
  `stronglyMeasurable_blockSmooIterate`), and independence-Fubini conditional expectation.
- [`AssumptionsAndBounds.lean`](Papers/arxiv_2605_12432/AssumptionsAndBounds.lean): Assumptions 3.1–3.4, trajectory-localized
  oracle assumption `HasUnbiasedBoundedStochGradOn`, global PL/bounded-gradient collapse theorem
  (`weightedSumObj_eq_const_of_assump_pl`), and Lemma A.1 (`norm_grad_le_of_assump_on`,
  `condExp_and_integral_norm_step_sq_le_on`, `integral_norm_step_le_on`).
- [`StepDisplacement.lean`](Papers/arxiv_2605_12432/StepDisplacement.lean): conditional inner-product expectations along
  Block-SMOO steps (`condExp_inner_blockStep_ae_eq_on`) and multi-step displacement bounds
  (`integrable_norm_inner_diff_and_le_on`, `integrable_norm_block_diff_sq_and_le_on`,
  `integrable_norm_lex_diff_and_le_on`).
- [`IterateIntegrability.lean`](Papers/arxiv_2605_12432/IterateIntegrability.lean): automatic `L¹` integrability
  propagation for `F_m(x^{t,i,j})` and `‖x^{t,i,j} - x^*‖²` across all valid inner and outer
  steps.
- [`NonConvexDescent.lean`](Papers/arxiv_2605_12432/NonConvexDescent.lean): single-step and outer-cycle smoothness
  descent (`nonconvex_step_descent_on`, `nonconvex_outer_block_sum_descent_on`), repaired inner
  gradient discrepancy bound (`repaired_inner_grad_error_bound_on`), and one-cycle descent
  inequality (`outer_descent_bound_nonconvex_on`, `outer_descent_bound_nonconvex`).
- [`NonConvexConvergence.lean`](Papers/arxiv_2605_12432/NonConvexConvergence.lean): $\mathcal{O}(1/\sqrt{T})$ non-convex
  convergence rate for average and uniformly sampled outer iterates (Theorem 3.1:
  `thm_nonconvex_on`, `thm_nonconvex`, `thm_nonconvex_product`, `thm_nonconvex_deterministic_init`).
- [`ConvexConvergence.lean`](Papers/arxiv_2605_12432/ConvexConvergence.lean): $\mathcal{O}(1/\sqrt{T})$ convex
  optimality-gap convergence rate for averaged outer iterates (Theorem 3.2: `thm_convex_on`,
  `thm_convex`, `thm_convex_of_isGLB`, `thm_convex_deterministic_init`) and Pareto efficiency of
  minimizers (`isEfficient_minimizer_of_hasConvexBoundedIterates`).
- [`PLConvergence.lean`](Papers/arxiv_2605_12432/PLConvergence.lean): $\mathcal{O}(1/T)$ Polyak–Łojasiewicz optimality-gap
  convergence rate for diminishing step sizes $\alpha_t = 2 / (\mu(t + 1))$ (Theorem 3.3:
  `thm_pl_on`, `thm_pl`, `thm_pl_of_isGLB`, `thm_pl_deterministic_init`).
- [`NonVacuityWitness.lean`](Papers/arxiv_2605_12432/NonVacuityWitness.lean): concrete non-degenerate two-block,
  two-objective Rademacher stochastic witness on $\mathbb{R}^2$ jointly instantiating all
  assumptions and Theorems 3.1–3.3 (`witness_joint_nonvacuity`).
- `## Formalization Notes`: mathematical notes and verified repairs for `arXiv:2605.12432v1`.
