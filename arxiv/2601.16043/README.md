# Formalization of `arXiv:2601.16043`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Nam Van Tran, *"A Second-Order Dynamical System for Solving Generalized
Inverse Mixed Variational Inequality problems"* (`arXiv:2601.16043v1`, compiled LaTeX source
`bac-hai-GIMVIP-v3.tex`).

## Source & Attribution

- **Title**: A Second-Order Dynamical System for Solving Generalized Inverse Mixed Variational
  Inequality problems
- **Author(s)**: Nam Van Tran
- **Copyright**: Copyright © 2026 Nam Van Tran, retained under the Creative Commons Attribution
  4.0 International License.
- **Source**: https://arxiv.org/abs/2601.16043 (`arXiv:2601.16043v1`, `bac-hai-GIMVIP-v3.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  https://creativecommons.org/licenses/by/4.0/ (legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided without warranties in accordance with Section 5 of the
  Creative Commons Attribution 4.0 International License
  (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: This Lean 4 formalization
  (`Papers/arxiv_2601_16043.lean`, `Papers/arxiv_2601_16043/*.lean`, and
  `Papers/arxiv_2601_16043/README.md`) is an AI-generated adaptation translating the mathematical
  definitions, lemmas, propositions, theorems, remarks, and examples of the preprint into Lean 4.
  No endorsement by or affiliation with the original author or copyright holder is implied.

## Module Structure & Source Correspondence

| Module | Source correspondence (`bac-hai-GIMVIP-v3.tex`, `arXiv:2601.16043v1`) | Main declarations |
| :--- | :--- | :--- |
| [`PrelimAndFProj.lean`](Papers/arxiv_2601_16043/PrelimAndFProj.lean) | Sections 1–2: Eq. (1) (GIMVIP), Definitions 2.1–2.3, generalized $f$-projection (following Definition 2.3), Lemma 2.4, Proposition 2.5, Lemma 2.6 (Eq. (3), Eqs. (4)–(6)) | `IsGIMVIPSol`, `genFProj`, `isFirmlyNonexpansive_genFProj`, `inner_sub_genFProj_nonneg_of_const`, `residualOpA`, `aCorr`, `aOneCorr`, `isStronglyMonotoneOperator_residualOpA`, `inner_sub_residualOpA_ge`, `aCorr_mul_norm_sub_le_norm_residualOpA`, `inner_neg_residualOpA_le`, `existsUnique_isGIMVIPSol_of_aCorr_pos` |
| [`ExistenceUniqueness.lean`](Papers/arxiv_2601_16043/ExistenceUniqueness.lean) | Section 3: Theorem 3.1, second-order system Eq. (2), Definition 3.2, Theorem 3.3 | `existsUnique_isGIMVIPSol_of_contraction`, `secondOrderRHS`, `isCaratheodoryLipschitzOn_secondOrderRHS`, `IsStrongGlobalSol`, `existsUnique_isStrongGlobalSol` |
| [`ExponentialConvergence.lean`](Papers/arxiv_2601_16043/ExponentialConvergence.lean) | Section 4: Theorem 4.1, Remark 4.2 | `IsAdmissibleSchedule`, `exists_constant_schedule_valid`, `isStrongGlobalSol_exponential_decay`, `isStrongGlobalSol_tendsto`, `existsUnique_isStrongGlobalSol_exponential_convergence` |
| [`DiscreteLinearRate.lean`](Papers/arxiv_2601_16043/DiscreteLinearRate.lean) | Section 5: Lemma 5.1, inertial scheme Eqs. (17) and (19), non-inertial scheme Eq. (18), Theorem 5.2 | `fwdDiff`, `bwdDiff`, `bwdFwdDiff`, `fwdBwdDiff`, `bwdFwdDiff_eq_fwdBwdDiff`, `IsInertialDiscreteScheme`, `inertialSeq`, `IsNonInertialDiscreteScheme`, `isInertialDiscreteScheme_linear_rate`, `isInertialDiscreteScheme_tendsto`, `existsUnique_isInertialDiscreteScheme_linear_convergence` |
| [`ExampleAndCounterexamples.lean`](Papers/arxiv_2601_16043/ExampleAndCounterexamples.lean) | Section 6: Example 6.1, joint non-vacuity of Theorems 3.1/4.1/5.2, plus formal counterexamples for `## Formalization Notes` | `exampleK`, `exampleG`, `exampleT`, `exampleF`, `exampleF_isProperConvexLscOn`, `example_contraction_lt_one`, `example_aCorr_pos`, `example_isGIMVIPSol_iff`, `example_continuous_schedule_valid`, `example_discrete_params_valid`, `example_theorem31_unique_sol`, `example_theorem41_exponential_convergence`, `example_theorem52_linear_convergence`, `counterexample_lemma24_i`, `counterexample_lemma26_beta`, `counterexample_lemma26_on_K`, `counterexample_thm41_thm52_no_sol_with_aPaper`, `counterexample_thm41_thm52_euclidean2`, `counterexample_thm41_with_aPaper`, `counterexample_thm52_with_aPaper`, `counterexample_lemma51_zn` |

## Formalization Notes

Six minor statement discrepancies identified during formalization of `arXiv:2601.16043v1`—along
with their repaired Lean statements and machine-checked counterexamples on genuine Hilbert spaces—are
documented below.

1. **Co-coercivity inequality for the generalized $f$-projection (`Lemma 2.4(i)`, `bac-hai-GIMVIP-v3.tex:216-220`, `arXiv:2601.16043v1`)**:
   Lemma 2.4(i) states $\langle w - P_K^{\gamma f}(w),\, P_K^{\gamma f}(w) - v \rangle \ge 0$ for all
   $w \in H$ and $v \in K$ without requiring $f$ to be constant. When $f$ is non-constant, the
   optimality condition for $P_K^{\gamma f}(w) = \mathrm{prox}_{\gamma(f + \iota_K)}(w)$ is
   $\langle w - P_K^{\gamma f}(w),\, v - P_K^{\gamma f}(w) \rangle \le \gamma(f(v) - f(P_K^{\gamma f}(w)))$
   for all $v \in K$ (`eq_genFProj_iff_toReal`). Thus $\langle w - P_K^{\gamma f}(w),\, P_K^{\gamma f}(w) - v \rangle \ge 0$
   holds when $f$ is constant on $K$ (`inner_sub_genFProj_nonneg_of_const`), whereas firm
   nonexpansiveness (`isFirmlyNonexpansive_genFProj`) holds unconditionally.
   - Counterexample: `counterexample_lemma24_i` ($H = \mathbb{R}$, $K = [0, \infty)$, $f(v) = v$,
     $\gamma = 1$, $w = v = 1$, giving $P_K^{\gamma f}(1) = 0$ and inner product $-1 < 0$).

2. **Proposition 2.5, Theorem 3.1, Theorem 3.3, and Example 6.1 notation (`bac-hai-GIMVIP-v3.tex:260-287, 371-406, 751`, `arXiv:2601.16043v1`)**:
   Proposition 2.5 omits the standing positivity condition $\gamma > 0$ and writes $w^*$ in place
   of $g(w^*)$ in the concluding display (`bac-hai-GIMVIP-v3.tex:284`). Theorems 3.1 and 3.3
   implicitly carry the standing Section 2 assumptions that $K$ is nonempty and closed, $f$ is
   proper, convex, and lower semicontinuous on $K$, and $\gamma > 0$; Theorem 3.1 writes
   "$\zeta$-monotone" (`bac-hai-GIMVIP-v3.tex:374`) for $\zeta$-strong monotonicity (matching
   $1 - 2\zeta + \beta^2$ in condition (ii)); Theorem 3.3 writes $v_0$ in Eq. (12)
   (`bac-hai-GIMVIP-v3.tex:404`) for the initial velocity $w_1$ of Eq. (2); and Example 6.1
   refers to condition (ii) of Theorem 4.1 (`bac-hai-GIMVIP-v3.tex:751`) when checking
   condition (ii) of Theorem 3.1.

3. **Modulus constant $a$ in Lemma 2.6 (`bac-hai-GIMVIP-v3.tex:291-309`, Eq. (3), Eqs. (4)–(6), `arXiv:2601.16043v1`)**:
   Lemma 2.6 omits closedness of $K$ and defines
   $a := \lambda + \gamma \alpha - \frac{\eta^2}{2} - \frac{\gamma^2 \beta}{2} - \frac{1}{2}$
   (`aPaper`, linear in the Lipschitz constant $\beta$ of $g$). Expanding $\|g(w_1) - g(w_2)\|^2$
   produces $\beta^2 \|w_1 - w_2\|^2$, giving the repaired modulus
   $a_{\mathrm{corr}} := \lambda + \gamma \alpha - \frac{\eta^2}{2} - \frac{\gamma^2 \beta^2}{2} - \frac{1}{2}$
   (`aCorr`) and $a_1 := a_{\mathrm{corr}} / (2\eta + \gamma\beta)^2$ (`aOneCorr`).
   - Counterexample: `counterexample_lemma26_beta` ($H = K = \mathbb{R}$, $f = 0$, $T(w) = g(w) = 4w$,
     $\gamma = 1/2$, giving $a_{\mathrm{paper}} = 3 > 0$, unique solution $w^* = 0$, yet
     $\langle -A(1), 1 - 0 \rangle = -2 > -3$).

4. **Domain of operator hypotheses (`bac-hai-GIMVIP-v3.tex:291, 470-483, 628-636`, `arXiv:2601.16043v1`)**:
   Section 2 introduces operator monotonicity and Lipschitz assumptions on $K$, whereas the
   residual operator $A(w) = T(w) - P_K^{\gamma f}(T(w) - \gamma g(w))$ evaluates $T$ and $g$ at
   arbitrary $w \in H$ along continuous trajectories and discrete iterates outside $K$.
   Accordingly, Lemma 2.6 and Theorems 3.1, 3.3, 4.1, and 5.2 are formalized with global
   (`Set.univ`) operator hypotheses on $H$.
   - Counterexample: `counterexample_lemma26_on_K` ($H = \mathbb{R}$, $K = [0, \infty)$, $f = 0$,
     $T(w) = g(w) = 2w$ for $w \ge 0$ and $-1/2$ for $w < 0$, $\gamma = 1$, where all hypotheses hold
     on $K$ with $a_{\mathrm{corr}} = 3/2 > 0$ and unique solution $w^* = 0$, yet at $w = -1 \notin K$,
     $A(-1) = -1/2$ and $\|A(-1)\| = 1/2 < 3/2 = a_{\mathrm{corr}} \|-1 - 0\|$).

5. **Positivity condition $a > 0$ and schedule notation in Theorems 4.1 (`bac-hai-GIMVIP-v3.tex:470-483`) and 5.2 (`bac-hai-GIMVIP-v3.tex:628-636`)**:
   Theorems 4.1 and 5.2 assume $a > 0$ using `aPaper`, under which $a_{\mathrm{corr}}$ can be
   negative and both the coercivity step (Eq. (11) / Eq. (6)) and convergence conclusions
   fail in $\mathbb{R}$ and `EuclideanSpace ℝ (Fin 2)`; Theorem 4.1 also writes $\kappa$ for the
   lower bound $\kappa_0$ in $1 < \kappa \le \kappa(t)$ and $\mu(t)$ in place of $\rho(t)$ in the
   schedule statement and condition (ii) (`bac-hai-GIMVIP-v3.tex:477-479`). Both theorems are
   formalized using `aCorr > 0` (and $\kappa_0, \rho(t)$ in `IsAdmissibleSchedule`).
   - Counterexamples: `counterexample_thm41_thm52_no_sol_with_aPaper` ($H = \mathbb{R}$),
     `counterexample_thm41_thm52_euclidean2` ($H = \text{EuclideanSpace}\,\mathbb{R}\,(\text{Fin}\,2)$),
     `counterexample_thm41_with_aPaper` (exponentially diverging continuous trajectory under all
     literal Theorem 4.1 hypotheses with `aPaper > 0`), and `counterexample_thm52_with_aPaper`
     (non-convergent discrete sequence under all literal Theorem 5.2 hypotheses with `aPaper > 0`).

6. **Discrete difference product rule (Lemma 5.1, `bac-hai-GIMVIP-v3.tex:610-618`, `arXiv:2601.16043v1`)**:
   Lemma 5.1 writes an undefined sequence $z_n$ in the middle inner products of $\langle f, g \rangle^\Delta(n)$
   and $\langle f, g \rangle^\nabla(n)$; expanding the differences gives $f_n$ in place of $z_n$
   (`fwdDiff_inner`, `bwdDiff_inner`), and $w^{\Delta\nabla}(n) = w^{\nabla\Delta}(n)$ requires
   $n \ge 1$ (`bwdFwdDiff_eq_fwdBwdDiff`).
   - Counterexample: `counterexample_lemma51_zn` ($H = \mathbb{R}$, $f_n = 0$, $g_n = n$, $z_n = 1$ at $n = 0$).
