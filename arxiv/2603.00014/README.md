# Formalization of `arXiv:2603.00014v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Lipschitz-Free Mirror Descent Methods for Relatively Strongly Convex Functions with/without Absolute and Relative Inexactness** by Mohammad S. Alkousa and Fedor S. Stonyakin (`arXiv:2603.00014v1`).

## Source & Attribution

- **Title**: *Lipschitz-Free Mirror Descent Methods for Relatively Strongly Convex Functions with/without Absolute and Relative Inexactness*
- **Author(s)**: Mohammad S. Alkousa, Fedor S. Stonyakin
- **Copyright**: Copyright © 2026 Mohammad S. Alkousa, Fedor S. Stonyakin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.00014 (`arXiv:2603.00014v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, identities, convergence estimates, iteration complexity bounds, iterate distance bounds, and analytical moduli of the test objectives in Sections 2–5 (together with the motivating non-Lipschitz example in Section 1) of `main.tex` (`arXiv:2603.00014v1`) are formalized and proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Figures 1–6 in Section 5 are numerical simulation plots illustrating the theoretical bounds rather than formal mathematical statements. Three statement discrepancies in the source preprint (`\eqref{Fenchel_Young_ineq}`, `\eqref{lip_2}`, and Example `\ref{ex_1}`) are disproved by explicit Lean counterexamples under standard Lean axioms and repaired; see [Formalization Notes](#formalization-notes).

## Formalization Notes

Three compiled mathematical claims in `main.tex` (`arXiv:2603.00014v1`) do not hold verbatim under all standing hypotheses and were disproved by explicit counterexamples under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and repaired in the formalization:

1. **Missing square on $\|b\|_*$ in the Fenchel–Young inequality (`main.tex:114`, Eq. `\eqref{Fenchel_Young_ineq}`, `arXiv:2603.00014v1`)**:
   - **Source statement**: For any $a \in \mathbf{E}$, $b \in \mathbf{E}^*$, and $\lambda > 0$,
     $$|\langle a, b \rangle| \leq \frac{\|a\|^2}{2\lambda} + \frac{\lambda \|b\|_*}{2}.$$
   - **Counterexample & repair**: Under all standing hypotheses on any nontrivial real normed space (including finite-dimensional spaces such as $\mathbb{R}^2$), taking a unit vector $u \in \mathbf{E}$ and dual functional $f \in \mathbf{E}^*$ with $\|f\|_* = 1$ and $\langle f, u \rangle = 1$, and setting $a = 2u$, $b = 2f$, $\lambda = 1$, yields $|\langle a, b \rangle| = 4 > 3 = \frac{2^2}{2 \cdot 1} + \frac{1 \cdot 2}{2}$. Note that the paper's own proof of Theorem 3.1 (`main.tex:209`) applies the standard squared form $\frac{\gamma_k^2}{2}\|\nabla f(x_k)\|_*^2 + \frac{1}{2}\|x_k - x_{k+1}\|^2$. The uncorrected inequality is refuted in `Papers.arxiv_2603_00014.not_uncorrected_fenchel_young_ineq` (`Fundamentals.lean`), and the repaired squared form $|\langle a, b \rangle| \leq \frac{\|a\|^2}{2\lambda} + \frac{\lambda \|b\|_*^2}{2}$ is proved in `Papers.arxiv_2603_00014.fenchel_young_dual_ineq` and used in all downstream theorems.

2. **Subgradient norm bound on compact convex domains (`main.tex:126–129`, Eq. `\eqref{lip_2}`, `arXiv:2603.00014v1`)**:
   - **Source statement**: Referring to `\eqref{gfdsdfg8521}` (a label typo for `\eqref{lipschitz_cond}`), the text asserts the equivalent condition $\|\nabla f(x)\|_* \leq M_f$ where $\nabla f(x) \in \partial f(x)$ for all $x \in Q$.
   - **Counterexample & repair**: While bounded subgradients on $Q$ imply $M_f$-Lipschitz continuity on $Q$ (`isLipschitzOn_of_norm_subgradient_le`), the converse fails at boundary points $x \in Q \setminus \operatorname{int}(Q)$ (even when $f$ is $M_f$-Lipschitz on $Q$, $\mu$-strongly convex relative to $\psi(z) = \frac{1}{2}\|z\|^2$, and $g$ is a global subgradient selection on all of $\mathbf{E}$): for $Q = [0, 1] \subset \mathbb{R}$, $f(z) = \frac{1}{2}z^2 + 10\max(0, z - 1)$, $M_f = 1$, $\mu = 1$, and $g(1) = 11$, $f$ is $1$-Lipschitz on $Q$ yet $|g(1)| = 11 > 1$. This is proved in `Papers.arxiv_2603_00014.not_norm_subgradient_le_of_lipschitzOn_boundary` (`Fundamentals.lean`), and the valid forward directions are proved under interior/neighborhood/global hypotheses in `norm_subgradient_le_of_lipschitz_of_mem_interior`, `norm_subgradient_le_of_lipschitz`, and `norm_subgradient_le_of_lipschitzOn_of_subset_interior`.

3. **Lipschitz modulus in Example 5.1 (`main.tex:446`, Example `\ref{ex_1}`, `arXiv:2603.00014v1`)**:
   - **Source statement**: For $f(x) = \|x\|_2 + 2\gamma \|x\|_2^2$ on the closed Euclidean ball $Q = \{x \in \mathbb{R}^n : \|x\|_2 \leq R\}$, the text states that $f$ is strongly convex with $\mu = 2\gamma$ and Lipschitz continuous with $M_f = 1 + 2\gamma R$.
   - **Counterexample & repair**: While $f$ is $(2\gamma)$-strongly convex (in fact $(4\gamma)$-strongly convex, since $x \mapsto \frac{1}{2}\|x\|_2^2$ is $1$-strongly convex), the quadratic term $2\gamma \|x\|_2^2$ has gradient $4\gamma x$ of Euclidean norm $4\gamma R$ at $\|x\|_2 = R$. For any $n \geq 1$, $\gamma > 0$, and $R > 0$, evaluating at $x = (R / \sqrt{n}, \ldots, R / \sqrt{n})$ ($\|x\|_2 = R$) and $y = \frac{1}{2}x$ ($\|y\|_2 = R/2$) gives
     $$|f(x) - f(y)| = \frac{R}{2}(1 + 3\gamma R) > (1 + 2\gamma R)\frac{R}{2} = (1 + 2\gamma R)\|x - y\|_2.$$
     The unsharpened constant $M_f = 1 + 2\gamma R$ is refuted in `Papers.arxiv_2603_00014.not_isLipschitzOn_exampleOneObj_two_mul_gamma_mul_R` (`Examples.lean`), and the sharp Lipschitz modulus $M_f = 1 + 4\gamma R$ is proved in `Papers.arxiv_2603_00014.isLipschitzOn_exampleOneObj` and `Papers.arxiv_2603_00014.norm_exampleOneSubgrad_le`.

## Module Map

- [`Papers/arxiv_2603_00014.lean`](Papers/arxiv_2603_00014/): Umbrella module re-exporting all formalization components.
- [`Papers/arxiv_2603_00014/Defs.lean`](Papers/arxiv_2603_00014/Defs.lean): Subgradient selection (`IsSubgradientOn`), relative $\mu$-strong convexity (`IsRelativelyStronglyConvexOn`), Lipschitz continuity (`IsLipschitzOn`), mirror descent update relation and constructive sequence (`IsMirrorDescentStep`, `mirrorDescentSeq`), weighted ergodic average (`weightedIterateAverage`), and relative/absolute subgradient inexactness predicates (`IsRelativelyInexactSubgradOn`, `IsAbsolutelyInexactSubgradOn`).
- [`Papers/arxiv_2603_00014/Fundamentals.lean`](Papers/arxiv_2603_00014/Fundamentals.lean): Dual norm formula and finite-dimensional attainment (`dualNorm_eq_sSup`, `dualNorm_isGreatest_of_finiteDimensional`), quadratic Bregman lower bound (`bregmanDivergence_ge_half_norm_sq`), Chen–Teboulle three-points identity (`three_points_identity`), Fenchel–Young dual-pairing inequality (`fenchel_young_dual_ineq`, `not_uncorrected_fenchel_young_ineq`), Lipschitz subgradient norm bounds and boundary counterexample (`norm_subgradient_le_of_lipschitz`, `not_norm_subgradient_le_of_lipschitzOn_boundary`), and constrained minimizer optimality gap bounds (`mul_bregmanDivergence_le_sub_of_isMinOn`, `half_mul_norm_sq_le_sub_of_isMinOn`).
- [`Papers/arxiv_2603_00014/ExactMirrorDescent.lean`](Papers/arxiv_2603_00014/ExactMirrorDescent.lean): Exact step-size schedule `exactStepSize μ k = 2 / (μ * (k + 1))`, iterate uniqueness (`eq_mirrorDescentSeq_of_isMirrorDescentStep`), one-step mirror descent inequality (`exact_mirror_descent_one_step`), Lipschitz-free convergence rate (`mirror_descent_strongly_convex_rate`), classical Lipschitz specialization and $\mathcal{O}(M_f^2 / (\mu \varepsilon))$ complexity (`mirror_descent_strongly_convex_lipschitz_rate`, `mirror_descent_strongly_convex_iteration_complexity`, `exists_nat_mirror_descent_strongly_convex_iteration_complexity`), and iterate distance bounds (`mirror_descent_strongly_convex_bregman_bound`, `mirror_descent_strongly_convex_iterate_sq_bound`, `mirror_descent_strongly_convex_iterate_bound`, `mirror_descent_strongly_convex_lipschitz_iterate_sq_bound`, `mirror_descent_strongly_convex_lipschitz_iterate_bound`).
- [`Papers/arxiv_2603_00014/InexactMirrorDescent.lean`](Papers/arxiv_2603_00014/InexactMirrorDescent.lean): Inexact step-size schedule `inexactStepSize μ k = 4 / (μ * (k + 1))`, one-step and general inexact bounds (`inexact_mirror_descent_one_step`, `inexact_mirror_descent_general_rate`), relative and absolute inexactness convergence rates (`mirror_descent_relative_inexact_rate`, `mirror_descent_absolute_inexact_rate`), and iterate distance bounds (`mirror_descent_relative_inexact_iterate_sq_bound`, `mirror_descent_relative_inexact_iterate_bound`, `mirror_descent_absolute_inexact_iterate_sq_bound`, `mirror_descent_absolute_inexact_iterate_bound`).
- [`Papers/arxiv_2603_00014/Examples.lean`](Papers/arxiv_2603_00014/Examples.lean): Motivating non-Lipschitz example (`not_isLipschitzOn_neg_sqrt`), closed Euclidean ball domain and starting point (`euclideanBall`, `euclideanInitialPoint`), strong convexity and Lipschitz moduli of Example 1 (`exampleOneObj`) and Example 2 (`exampleTwoObj`), counterexamples for source discrepancies, and a concrete joint non-vacuity witness (`joint_nonvacuity_witness`).

## Main Results Correspondence

| Source Reference (`main.tex`) | Lean Declaration(s) |
| :--- | :--- |
| Section 1, $-\sqrt{x}$ non-Lipschitz on $[0, 1]$ (line 67) | `Papers.arxiv_2603_00014.not_isLipschitzOn_neg_sqrt` |
| Section 2, dual norm formula (line 83) | `Papers.arxiv_2603_00014.dualNorm_eq_sSup`, `dualNorm_isGreatest_of_finiteDimensional` |
| Section 2, Eq. `\eqref{eq_breg}` | `Papers.arxiv_2603_00014.bregmanDivergence_ge_half_norm_sq` |
| Section 2, Lemma `\ref{three_points_lemma}` (`\eqref{eq_three_points}`) | `Papers.arxiv_2603_00014.three_points_identity`, `three_points_identity_of_hasFDerivAt` |
| Section 2, Eq. `\eqref{Fenchel_Young_ineq}` (disproved & repaired) | `Papers.arxiv_2603_00014.not_uncorrected_fenchel_young_ineq`, `fenchel_young_dual_ineq` |
| Section 2, Eq. `\eqref{lipschitz_cond}` | `Papers.arxiv_2603_00014.IsLipschitzOn`, `isLipschitzOn_iff_lipschitzOnWith` |
| Section 2, Eq. `\eqref{gfdsdfg8521}` | `Papers.arxiv_2603_00014.IsRelativelyStronglyConvexOn` |
| Section 2, Eq. `\eqref{lip_2}` (boundary counterexample & repaired bounds) | `Papers.arxiv_2603_00014.isLipschitzOn_of_norm_subgradient_le`, `norm_subgradient_le_of_lipschitz_of_mem_interior`, `norm_subgradient_le_of_lipschitz`, `norm_subgradient_le_of_lipschitzOn_of_subset_interior`, `not_norm_subgradient_le_of_lipschitzOn_boundary` |
| Section 3, Algorithm `\ref{alg_mirror_descent}` | `Papers.arxiv_2603_00014.IsMirrorDescentStep`, `mirrorDescentSeq`, `mirrorDescentSeq_isMirrorDescentStep`, `eq_mirrorDescentSeq_of_isMirrorDescentStep` |
| Section 3, Eq. `\eqref{eq_2kjhg}` | `Papers.arxiv_2603_00014.exact_mirror_descent_one_step` |
| Section 3, Theorem `\ref{theo2_rate_projsubgrad_strongly}` (`\eqref{extime2_sub_strogly}`) | `Papers.arxiv_2603_00014.mirror_descent_strongly_convex_rate` |
| Section 3, Eq. `\eqref{classic_rate_bach}` & complexity | `Papers.arxiv_2603_00014.mirror_descent_strongly_convex_lipschitz_rate`, `mirror_descent_strongly_convex_iteration_complexity`, `exists_nat_mirror_descent_strongly_convex_iteration_complexity` |
| Section 3, Remark `\ref{remark_cov_variable}` (line 291) | `Papers.arxiv_2603_00014.mul_bregmanDivergence_le_sub_of_isMinOn`, `half_mul_norm_sq_le_sub_of_isMinOn` |
| Section 3, Remark `\ref{remark_cov_variable}` (`\eqref{estimate_variable_new}`, `\eqref{estimate_variable_old}`) | `Papers.arxiv_2603_00014.mirror_descent_strongly_convex_bregman_bound`, `mirror_descent_strongly_convex_iterate_sq_bound`, `mirror_descent_strongly_convex_iterate_bound`, `mirror_descent_strongly_convex_lipschitz_iterate_sq_bound`, `mirror_descent_strongly_convex_lipschitz_iterate_bound` |
| Section 4, Eqs. `\eqref{inexact_grad}`–`\eqref{B_inexact_mirror}` | `Papers.arxiv_2603_00014.IsRelativelyInexactSubgradOn`, `IsAbsolutelyInexactSubgradOn` |
| Section 4, Theorem `\ref{theo_free_mirror_strongly_inexact}` (1) (`\eqref{extime_relative_mirror_free}`) | `Papers.arxiv_2603_00014.mirror_descent_relative_inexact_rate` |
| Section 4, Theorem `\ref{theo_free_mirror_strongly_inexact}` (2) (`\eqref{extime_absol_mirror_free}`) | `Papers.arxiv_2603_00014.mirror_descent_absolute_inexact_rate` |
| Section 4, Remark (`\eqref{extime_var_relative}`, `\eqref{extime_var_absol}`) | `Papers.arxiv_2603_00014.mirror_descent_relative_inexact_iterate_sq_bound`, `mirror_descent_relative_inexact_iterate_bound`, `mirror_descent_absolute_inexact_iterate_sq_bound`, `mirror_descent_absolute_inexact_iterate_bound` |
| Section 5, Example `\ref{ex_1}` (with repaired $M_f$) | `Papers.arxiv_2603_00014.exampleOneObj`, `strongConvexOn_exampleOneObj`, `isRelativelyStronglyConvexOn_exampleOneObj`, `isMinOn_exampleOneObj_zero`, `norm_exampleOneSubgrad_le`, `isLipschitzOn_exampleOneObj`, `not_isLipschitzOn_exampleOneObj_two_mul_gamma_mul_R` |
| Section 5, Example `\ref{ex_2}` | `Papers.arxiv_2603_00014.exampleTwoObj`, `strongConvexOn_exampleTwoObj`, `isRelativelyStronglyConvexOn_exampleTwoObj`, `norm_exampleTwoSubgrad_le`, `isLipschitzOn_exampleTwoObj` |
| Joint non-vacuity witness | `Papers.arxiv_2603_00014.joint_nonvacuity_witness` |
