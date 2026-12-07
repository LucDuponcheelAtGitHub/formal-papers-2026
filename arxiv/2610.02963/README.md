# An Adaptive Symplectic Proximal Point Algorithm (`arXiv:2610.02963`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record two minor mathematical discrepancies identified in the compiled source `Manuscript.tex` (`arXiv:2610.02963`), along with compiling Lean counterexamples in [`Errata.lean`](Papers/arxiv_2610_02963/Errata.lean) and verified repairs in [`WeakAux.lean`](Papers/arxiv_2610_02963/WeakAux.lean) and [`StrongMonotone.lean`](Papers/arxiv_2610_02963/StrongMonotone.lean), as well as the totalization convention used to represent Algorithm 1 past loop termination in [`Defs.lean`](Papers/arxiv_2610_02963/Defs.lean).

### 1. Missing Monotonicity Hypothesis in Proposition A.1 (Cauchy Condensation Test)

- **Source location**: `Manuscript.tex` (`arXiv:2610.02963`), Appendix A, Proposition A.1 (lines 633–635).
- **Note**: Proposition A.1 states that for any nonnegative sequence $\{a_k\}$, $\sum_{k=0}^\infty a_k < +\infty$ if and only if $\sum_{k=0}^\infty 2^k a_{2^k} < +\infty$, omitting the standard hypothesis that $\{a_k\}$ is nonincreasing (`Antitone a`). Without monotonicity, both implications fail for nonnegative real sequences:
  1. Taking $a_k = 0$ when $k$ is a power of $2$ and $a_k = 1$ otherwise yields a nonnegative sequence with $\sum_{k=0}^\infty 2^k a_{2^k} = 0 < +\infty$ while $\sum_{k=0}^\infty a_k = +\infty$.
  2. Taking $a_{2^n} = 2^{-n}$ and $a_k = 0$ when $k$ is not a power of $2$ yields a nonnegative sequence with $\sum_{k=0}^\infty a_k = \sum_{n=0}^\infty 2^{-n} < +\infty$ while $\sum_{k=0}^\infty 2^k a_{2^k} = \sum_{n=0}^\infty 1 = +\infty$.
- **Lean counterexamples**: [`not_summable_of_summable_condensed_counterexample`](Papers/arxiv_2610_02963/Errata.lean#L75-L104) and [`summable_of_not_summable_condensed_counterexample`](Papers/arxiv_2610_02963/Errata.lean#L109-L157) in [`Errata.lean`](Papers/arxiv_2610_02963/Errata.lean).
- **Amended formalization**: [`cauchy_condensation_iff`](Papers/arxiv_2610_02963/WeakAux.lean#L185-L187) in [`WeakAux.lean`](Papers/arxiv_2610_02963/WeakAux.lean) adds `(ha_anti : Antitone a)`. Note that when Proposition A.1 is applied in Appendix A (Case 1 of Theorem A.6, lines 749–751), the sequence $b_k = 1 / \varphi_k$ ($k \ge 1$) is indeed antitone because $\varphi_{k+1} \ge \varphi_k + 1$, so [`tendsto_natCast_div_asppaPhi_zero_of_summable`](Papers/arxiv_2610_02963/WeakAux.lean#L191-L261) and Theorem A.6 hold unconditionally.

### 2. Omitted `- 2` in an Intermediate Branch Test in the Proof of the Strong-Monotonicity Theorem

- **Source location**: `Manuscript.tex` (`arXiv:2610.02963`), Section 3.2, proof of the strong-monotonicity convergence theorem (lines 472–473 and 478–486).
- **Note**: On line 473, the proof defines
  $$h_2(\sigma) = \frac{2(1 - \alpha)(r - 1 - c) + \bigl(r^2 - r - 2 - 2(r + 1)c\bigr)\sigma}{2 r^2},$$
  and then on line 478 states that if $r^2 - r - 2(r + 1)c \ge 0$ (omitting `- 2`), then $h_2(\sigma) \ge 0$ holds for all $\sigma > 0$, accordingly dropping the third upper bound $-\frac{2(1 - \alpha)(r - 1 - c)}{r^2 - r - 2 - 2(r + 1)c}$ in the branch on lines 483–486. Whenever $0 \le r^2 - r - 2(r + 1)c < 2$, the linear coefficient $r^2 - r - 2 - 2(r + 1)c$ is strictly negative, so $h_2(\sigma)$ becomes negative for sufficiently large $\sigma > 0$, even under the stated upper bound $\sigma \le \min\bigl\{\frac{2\mu + \mu^2}{r}, \frac{2(1 - \alpha)(r - 1 - c)}{1 + (r + 1)c}\bigr\}$.
  For example, on $A(x) = 10 x$ in $\mathbb{R}^2$ (maximally monotone and $10$-strongly monotone) with $(r, c, \alpha, \mu, \sigma) = (3/2, 1/10, 0, 10, 16/25)$, every standing assumption and the branch test $r^2 - r - 2(r + 1)c = 1/4 \ge 0$ and $\sigma = 16/25 \le \min\{80, 16/25\}$ hold, yet $h_2(\sigma) = -16/225 < 0$. (In the paper's completed-square expansion on lines 451–469, the coefficient $r^2 - r - 2 - 2(r + 1)c$ in $h_2(\sigma)$ on line 473 is algebraically exact, whereas $h_1(\sigma)$ on line 472 prints the linear coefficient $2(1 - \alpha)(r - 1 - c)$ instead of the exact coefficient $r - 2 - 2c - 2\alpha(r - 1 - c)$, which can be negative for $r > 1$ and $c \in (0, r - 1)$. By contrast, the Lean proof uses an alternative linear-substitution expansion in [`asppaStepQuad_eval_linear_growth`](Papers/arxiv_2610_02963/StrongMonotone.lean#L144-L186) that avoids completing the square on $\|z_k - x_{k+1}\|^2$, retaining the exact linear coefficient $2(1 - \alpha)(r - 1 - c)$ in the $\varphi_k^2$ term and yielding $2 r^2 - r - 2 - 2(r + 1)c > -r$ in the $\varphi_k$ term uniformly without a branch split.)
- **Lean counterexample**: [`theorem36_branch_condition_counterexample`](Papers/arxiv_2610_02963/Errata.lean#L172-L201) in [`Errata.lean`](Papers/arxiv_2610_02963/Errata.lean).
- **Status of the main theorem**: The theorem statement itself (Section 3.2, lines 440–447) remains completely true as stated, because sufficiently small $\sigma > 0$ makes $h_2(\sigma) > 0$ regardless of the sign of $r^2 - r - 2 - 2(r + 1)c$; it is proved in full in [`exists_pos_asppaPhi_succ_ge`](Papers/arxiv_2610_02963/StrongMonotone.lean#L211-L343) and [`isLittleO_norm_asppaA_succ_sq_inv_asppaPhi_sq`](Papers/arxiv_2610_02963/StrongMonotone.lean#L428-L443) in [`StrongMonotone.lean`](Papers/arxiv_2610_02963/StrongMonotone.lean).

### 3. Post-Halting Totalization of Algorithm 1

- **Source location**: `Manuscript.tex` (`arXiv:2610.02963`), Section 2, Algorithm 1 (lines 165–190).
- **Note**: Algorithm 1 breaks out of the loop and outputs $x_{k+1} \in \mathrm{zero}(A)$ whenever $a_{k+1} = 0$, leaving subsequent iterates undefined. To represent the trajectories as total functions on $\mathbb{N}$ in [`Defs.lean`](Papers/arxiv_2610_02963/Defs.lean) (`asppaStep`), once `aNext = 0` triggers `asppaHalted = true`, the totalized recursion freezes $x_m = x_{k+1} \in \mathrm{zero}(A)$, $z_m = z_k$, and $a_m = 0$ for all $m \ge k + 1$, while advancing $\varphi_{m+1} = 2 \varphi_m + 1$ for $m \ge k$. This agrees identically with Algorithm 1 on every active iteration (`asppaHalted = false` and $a_{k+1} \ne 0$) and preserves the unconditional growth properties $\varphi_{m+1} \ge \varphi_m + 1$ and $\varphi_{m+1} \ge (1 + \sigma) \varphi_m + 1$ ($\sigma \le 1$) past termination.

## Source & Attribution

- **Title**: *An Adaptive Symplectic Proximal Point Algorithm: Faster Convergence and Improved Numerical Performance*
- **Author(s)**: Yi Zhang
- **Copyright**: Copyright © 2026 Yi Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.02963 (`arXiv:2610.02963v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory formalizes Yi Zhang's paper on the Adaptive Symplectic Proximal Point Algorithm (ASPPA) for solving the monotone inclusion problem

$$0 \in A(x^*)$$

for a maximally monotone set-valued operator $A : H \to 2^H$ on a real Hilbert space $H$. All definitions, lemmas, propositions, theorems, corollaries, and optimization model equivalences in Sections 1–4 and Appendix A of `Manuscript.tex` are formalized inside namespace `Papers.arxiv_2610_02963` and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Two source discrepancies noted during formalization (a missing `Antitone` hypothesis in Proposition A.1 and an omitted `- 2` in an intermediate branch test in the proof of the strong-monotonicity theorem) are documented with compiling Lean counterexamples and repaired proofs in `## Formalization Notes` and [`Errata.lean`](Papers/arxiv_2610_02963/Errata.lean). Empirical numerical experiments and convergence plots (Section 4, Figures 1–5) and passing historical remarks in Section 1 are outside the scope of theorem formalization, whereas all mathematical optimization models and reformulations from Section 4 are formalized.

## Module Structure

| Module | Paper Section / Labels | Main Contents |
|:--- |:--- |:--- |
| [`Papers.arxiv_2610_02963.Defs`](Papers/arxiv_2610_02963/Defs.lean) | Sec. 1–2, Sec. 3.1 (Lemma 3.1, Eq. (3.1)), Eq. (A.4)–(A.5) | Adaptive quadratic step equation, `asppaX`/`asppaZ`/`asppaPhi`/`asppaA`/`asppaHalted`, loop-break semantics at $a_{k+1} = 0$, graph inclusion $a_k \in A(x_k)$, parameter growth $\varphi_{k+1} \ge \varphi_k + 1$, and well-definedness. |
| [`Papers.arxiv_2610_02963.ConvergenceRate`](Papers/arxiv_2610_02963/ConvergenceRate.lean) | Sec. 3.2 | Discrete Lyapunov energy `asppaLyapunov`, three-term nonnegativity, unconditional step-decay bound, last-iterate $O(1/\varphi_k^2)$ and $O(1/k^2)$ bounds on $\|a_k\|^2$, strong convergence $a_k \to 0$, summability for $\alpha \in (0, 1)$, and $\liminf_{k \to \infty} k^2 \|a_k\|^2 = 0$. |
| [`Papers.arxiv_2610_02963.StrongMonotone`](Papers/arxiv_2610_02963/StrongMonotone.lean) | Sec. 3.2 (Theorem 3.6), Sec. 4.1, Sec. 4.2 | Unique zero, exponential parameter growth $\varphi_{k+1} \ge (1 + \sigma) \varphi_k + 1$, geometric residual decay and $\|a_{k+1}\|^2 = o(1/\varphi_k^2)$, regularized Gram operator $\mu(M M^\top + I)$, Park–Ryu resolvent contraction $T$, LASSO Fenchel saddle equivalence, and infinite-dimensional/matrix witnesses. |
| [`Papers.arxiv_2610_02963.SplittingModels`](Papers/arxiv_2610_02963/SplittingModels.lean) | Sec. 4.2, Sec. 4.3 | Constrained ADMM-splitting equivalence for LASSO, Basis Pursuit primal problem, extended-real Lagrangian minimax saddle duality, saddle-point optimality characterization, and a $2 \times 3$ saddle-point witness. |
| [`Papers.arxiv_2610_02963.WeakAux`](Papers/arxiv_2610_02963/WeakAux.lean) | App. A (Eq. (A.1)–(A.3), Prop. A.1–A.3, Lemma A.5, Remark A.7) | Schedule-general `BetaSummable` and `AsppaBetaSummable`, SPPA ($\varphi_k = k$) verification (`betaSummable_of_forall_eq_natCast`), repaired Cauchy condensation test, ratio decay $k / \varphi_k \to 0$, shifted quasi-Fejér lemma, Opial's lemma in real Hilbert spaces, uniform boundedness of $\{z_k\}$, and Step 1 energy estimates. |
| [`Papers.arxiv_2610_02963.WeakConvergence`](Papers/arxiv_2610_02963/WeakConvergence.lean) | App. A (Prop. A.4, Theorem A.6, Eq. (A.6)–(A.9), Remark A.7) | Weak convergence $\{x_k\} \rightharpoonup x^* \in \mathrm{zero}(A)$ and full rate $\lim_{k \to \infty} k^2 \|a_k\|^2 = 0$ under `AsppaBetaSummable` and $\alpha \in (0, 1)$, original SPPA ($\varphi_k = k$) weak convergence (`tendsto_toWeakSpace_sppaX_and_natCast_sq_mul_norm_sppaA_sq`), and an infinite-dimensional $\ell^2(\mathbb{N})$ convex normal-cone witness. |
| [`Papers.arxiv_2610_02963.Errata`](Papers/arxiv_2610_02963/Errata.lean) | Prop. A.1, Sec. 3.2 proof lines 478–486 | Compiling Lean counterexamples documenting the source discrepancies in `## Formalization Notes`. |
