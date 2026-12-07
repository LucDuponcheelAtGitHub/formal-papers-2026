# Formalization of `arXiv:2603.15680v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Alois Schiessl, *A fixed-point iteration method for the number Pi with arbitrary odd order of convergence based on the sine function* (`arXiv:2603.15680v1`).

## Formalization Notes

Reference source: Alois Schiessl, *A fixed-point iteration method for the number Pi with arbitrary odd order of convergence based on the sine function*, `arXiv:2603.15680v1` (`fixedpoint_pi_by_sin.tex`).

### 1. Convexity hypothesis in the 1D $C^1$ Banach fixed-point lemma (Section 2.3, lines 458–475; German Section 5.3, lines 1236–1253)

- **Compiled statement**: In Section 2.3 ("Banach fixed point theorem"), the paper assumes that $U \subseteq \mathbb{R}$ is a closed subset and $F : U \to \mathbb{R}$ satisfies $F(U) \subseteq U$ and $|F'(x)| \le L$ for all $x \in U$ with $0 < L < 1$, and concludes that $F$ has a unique fixed point $x^* \in U$ to which every iteration $x_{n+1} = F(x_n)$ ($x_0 \in U$) converges.
- **Note**: Without requiring $U$ to be convex (i.e., a closed interval $[a, b]$), the derivative bound $|F'(x)| \le L$ on $U$ does not imply the Lipschitz contraction inequality $|F(x) - F(y)| \le L|x - y|$ across disconnected components of $U$.
- **Counterexample**: Let $U = \{0, 1\} \subseteq \mathbb{R}$ (closed) and $F(x) = x^2(3 - 2x)$. Then $F(0) = 0 \in U$, $F(1) = 1 \in U$, and $F'(x) = 6x(1 - x)$ satisfies $|F'(0)| = 0 \le 1/2$ and $|F'(1)| = 0 \le 1/2$, yet $F$ has two distinct fixed points $0, 1 \in U$ and the sequence starting at $x_0 = 1$ stays at $1 \ne 0$. (Formalized as `Papers.arxiv_2603_15680.banach_fixedPoint_nonconvex_counterexample` in `Papers/arxiv_2603_15680/Convergence.lean`.)
- **Resolution**: In its application (line 480), the paper takes $U_\delta = \{x \in \mathbb{R} : |x - \pi| \le \delta\} = [\pi - \delta, \pi + \delta]$, which is a nonempty closed interval. Theorem `Papers.arxiv_2603_15680.banach_fixedPoint_Icc` states the 1D $C^1$ Banach fixed-point theorem on a nonempty closed interval $[a, b] \subseteq \mathbb{R}$ ($a \le b$).

### 2. Minor typographical slips in the compiled TeX

- **Abstract (line 42; German line 53)**: Prints $x_{n+1} = x_n + S(x_n)$ instead of $x_{n+1} = S(x_n)$; the Main Theorem (line 109) and Sections 2–3 state $x_{n+1} = S(x_n) = x_n + \sum_{k=1}^P c_k \sin(x_n)^{2k-1}$.
- **Section 2.4 (lines 537 and 542; German lines 1313 and 1318)**: The prose refers to dividing by $(x_{n+1} - \pi)^{2P+1}$ and continuity of $S^{(P+1)}(x)$, whereas the accompanying displayed equations (lines 539 and 546) correctly use $(x_n - \pi)^{2P+1}$ and $S^{(2P+1)}(\xi_n)$.
- **Section 3 (line 576; German line 1352)**: Omits the leading $x +$ in $S(x) = \sum_{k=1}^P c_k \sin(x)^{2k-1}$, restoring it immediately in the recurrence on the next line.

### 3. Implicit domain conventions (Main Theorem and Section 2.4)

- **Positive integer parameter $P \ge 1$**: The paper uses the convention $\mathbb{N} = \{1, 2, \dots\}$ throughout (for $P = 0$, $S_0(x) = x$ is the identity map and does not converge to $\pi$). In Lean, where `ℕ` includes `0`, this is stated explicitly as `(hP : 1 ≤ P)`.
- **Non-degenerate starting value $x_0 \ne \pi$ in Section 2.4**: When dividing by $(x_n - \pi)^{2P+1}$ to evaluate the convergence-order quotient $(x_{n+1} - \pi)/(x_n - \pi)^{2P+1}$, the paper implicitly restricts to initial values $x_0 \ne \pi$ so that the denominator is nonzero. In `Papers.arxiv_2603_15680.iterate_fixedPointFun_order_of_convergence` and `Papers.arxiv_2603_15680.mainTheorem`, local convergence $S_P^{[n]}(x_0) \to \pi$ is proved for all $|x_0 - \pi| \le \delta$, while non-hitting ($S_P^{[n]}(x_0) \ne \pi$ for all $n$) and the exact convergence-order limit are proved under the explicit hypothesis `x₀ ≠ Real.pi`.

### 4. Smooth factorization of $\sin(x)$ at $\pi$ (Section 2.2.3; German Section 5.2.3)

- In Section 2.2.3, the paper factors $\sin(x) = (x - \pi)\bigl(-1 + \frac{\sin''(\xi)}{2}(x - \pi)\bigr)$ using the Lagrange remainder point $\xi$ (which depends implicitly on $x$) before applying the general Leibniz rule to the $(2P - 1)$-st power. To obtain a manifestly $C^\infty$ second factor on $\mathbb{R}$ without differentiating an implicitly chosen $\xi(x)$, `Papers/arxiv_2603_15680/Derivatives.lean` factors $\sin(x) = (x - \pi)\,\mathrm{dslope}(\sin, \pi)(x)$, which is $C^\infty$ on $\mathbb{R}$ (as $\sin$ is real-analytic) and evaluates to $\cos(\pi) = -1$ at $x = \pi$.

## Source & Attribution

- **Title**: *A fixed-point iteration method for the number Pi with arbitrary odd order of convergence based on the sine function*
- **Author(s)**: Alois Schiessl
- **Copyright**: Copyright © 2026 Alois Schiessl (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.15680 (`arXiv:2603.15680v1`); arXiv math.GM (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

All theorems and proofs are verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

For each positive integer $P \ge 1$ (`1 ≤ P`, following the paper's convention $\mathbb{N} = \{1, 2, \dots\}$), the paper defines the sine-based fixed-point iteration function
$$S_P(x) = x + \sum_{k=1}^{P} \left(\prod_{\ell=1}^{k-1} \frac{2\ell - 1}{2\ell}\right) \frac{\sin(x)^{2k-1}}{2k-1}.$$

Formalized mathematical results:

1. **Fixed-point property and higher derivatives at $\pi$** (`Papers/arxiv_2603_15680/Derivatives.lean`):
   - `fixedPointFun_pi`: $S_P(\pi) = \pi$.
   - `deriv_fixedPointFun` and `deriv_fixedPointFun_pi`: explicit formula for $S_P'(x)$ and $S_P'(\pi) = 0$.
   - `iteratedDeriv_two_fixedPointFun_eq_sub` and `iteratedDeriv_two_fixedPointFun`: telescoping decomposition $S_P''(x) = s_1(x) - s_2(x)$ into the closed form
     $$S_P''(x) = -(2P - 1)\left(\prod_{\ell=1}^{P-1} \frac{2\ell - 1}{2\ell}\right)\sin(x)^{2P-1}.$$
   - `iteratedDeriv_fixedPointFun_pi_of_le` and `iteratedDeriv_fixedPointFun_pi_top`: Taylor factorization $\sin(x) = (x - \pi)\,\mathrm{dslope}(\sin, \pi)(x)$, general Leibniz rule, and odd double-factorial cancellation yielding
     $$S_P^{(k)}(\pi) = 0 \quad (1 \le k \le 2P), \qquad S_P^{(2P+1)}(\pi) = \left(\prod_{\ell=1}^{P} (2\ell - 1)\right)^2.$$
2. **Local contraction and exact odd order of convergence** (`Papers/arxiv_2603_15680/Convergence.lean`):
   - `banach_fixedPoint_Icc`: one-dimensional $C^1$ Banach fixed-point theorem on a nonempty closed interval $[a, b] \subseteq \mathbb{R}$.
   - `fixedPointFun_sub_pi_eq_lagrange`: Taylor–Lagrange remainder identity
     $$S_P(x) - \pi = \frac{S_P^{(2P+1)}(\xi)}{(2P+1)!}(x - \pi)^{2P+1}$$
     for $\xi$ strictly between $\pi$ and $x$.
   - `iterate_fixedPointFun_tendsto_pi`, `iterate_fixedPointFun_order_of_convergence`, and `mainTheorem`: existence of a symmetric neighborhood $[\pi - \delta, \pi + \delta]$ ($\delta > 0$) on which $x_{n+1} = S_P(x_n)$ converges to $\pi$, remains distinct from $\pi$ whenever $x_0 \ne \pi$, and satisfies
     $$\lim_{n \to \infty} \frac{x_{n+1} - \pi}{(x_n - \pi)^{2P+1}} = \frac{1}{(2P+1)!}\left(\prod_{\ell=1}^{P} (2\ell - 1)\right)^2 > 0.$$
3. **Practical iteration scheme and specializations** (`Papers/arxiv_2603_15680/Computation.lean`):
   - `shiftedIterate` and `shiftedIterate_eq_iterate`: equivalence between the index-shifted recurrence $x_n = x_{n-1} + \sum_{k=1}^{P} c_k \sin(x_{n-1})^{2k-1}$ and $S_P^{[n]}(x_0)$.
   - `exists_shiftedIterate_diff_lt` and `abs_sub_pi_le_of_step_diff`: eventual satisfaction of the termination criterion $|x_{n+1} - x_n| < \varepsilon$ and the a posteriori error bound $|x - \pi| \le 2|S_P(x) - x|$ on the contraction neighborhood.
   - `fixedPointFun_one`, `asymptoticErrorConst_one`, `fixedPointFun_four`, and `asymptoticErrorConst_four`: closed-form expressions and exact asymptotic error constants $1/6$ (for $P = 1$, order $3$) and $35/1152$ (for $P = 4$, order $9$).

The German-language sections (Sections 4–6 of `fixedpoint_pi_by_sin.tex`) are a direct German translation of Sections 1–3 with identical definitions, theorem statements, and proofs. The Maple 2025.2 floating-point numerical runs and function plots in Sections 3.1–3.2 (and 6.1–6.2) are empirical computer-algebra illustrations rather than formal theorems, and are omitted accordingly.

## Module Map

- `Papers/arxiv_2603_15680.lean`: root module importing all submodules.
- `Papers/arxiv_2603_15680/Derivatives.lean`: definition of $S_P$, fixed-point property, closed-form first and second derivatives, and higher derivatives at $\pi$.
- `Papers/arxiv_2603_15680/Convergence.lean`: 1D $C^1$ Banach fixed-point theorem, Taylor–Lagrange expansion, exact convergence order $2P + 1$, and `mainTheorem`.
- `Papers/arxiv_2603_15680/Computation.lean`: index-shifted iteration, termination criterion, a posteriori error bound, and $P = 1, 4$ specializations.
- `## Formalization Notes`: statement discrepancies and formalization notes for `arXiv:2603.15680v1`.
