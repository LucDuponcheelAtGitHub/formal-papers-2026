# From Hamilton–Jacobi–Bellman to Riccati via Carleman: The Scalar Case (`arXiv:2610.04873v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Philip J. Elias, Qiyu Sun, and Nader Motee, *From Hamilton-Jacobi-Bellman to Riccati via Carleman: The Scalar Case* (`arXiv:2610.04873v1`, submitted `2026-10-04`, updated `2026-10-06`), from the compiled source `root.tex` (lines 1–1031; lines 1032–1630 follow `\end{document}` and are draft notes excluded from formalization).

All Lean definitions, theorems, and proofs use **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorems and zero conjecture axioms, and every paper declaration resides strictly in `namespace Papers.arxiv_2610_04873`. The formalization covers 100% of the analytical claims in Sections 2–5 and Appendices A.1–A.4—including the flow diagram in Figure `\ref{fig:concept}` (`figures/con_art.pdf`), Theorem 1, Corollary 1, Remark 1, Theorem 2, Theorem 3, Remark 2, and all three benchmark systems in Section 5—together with a Case-1 formal counterexample and adjusted formulation for a factor-of-2 discrepancy in the displayed truncated feedback formula at `root.tex:741` (see [Formalization Notes](#formalization-notes)). Numerical simulation plots (`figures/ex1_traj_N1.pdf`, `ex1_traj_N10.pdf`, `ex_2_Vx.pdf`, `ex2_gap_vs_N.pdf`, `glyco_rescue_ATP.pdf`, `glyco_rescue_PFK.pdf`) and MATLAB execution runs are outside formal verification, while all analytical properties of Examples 1–3 discussed around those figures are proved in Lean.

## Formalization Notes

### Formalization Formalization notes and Statement Discrepancies (`arXiv:2610.04873v1`)

This file documents mathematical statement discrepancies encountered while formalizing Philip J. Elias, Qiyu Sun, and Nader Motee, *From Hamilton-Jacobi-Bellman to Riccati via Carleman: The Scalar Case* (`arXiv:2610.04873v1`, submitted `2026-10-04`, updated `2026-10-06`) from the compiled LaTeX source `root.tex` (lines 1–1031; lines 1032–1630 follow `\end{document}` and are draft notes outside compiled scope).

---

### 1. Factor-of-2 Prefactor Discrepancy in the Truncated Feedback Formula (Case 1, Repaired)

- **Source location**: `root.tex`, Section 4 (`\label{sec:finitesection}`), lines 741–742 (`arXiv:2610.04873v1`).
- **Compiled text**:
  > "The truncated feedback $u_N^*(x) := -\frac{1}{r} g(x) U_N(x)$ inherits the bound with an extra factor $|g(x)|/(2r)$."
- **Note**:
  In Section 2 (`\eqref{eqn:uStar}`, line 232), the optimal control law is $u^*(x) = -\frac{1}{2r} g(x) V_x(x)$, and in Section 4 (`\eqref{UN.def}`, line 712; Theorem `\ref{HJBcoefficient.thm}`), the finite section $U_N(x) = 2 \Psi_N^\top \mathbf{\Pi}_N \mathbf{e}_1 = \sum_{k=1}^N v_k x^k$ approximates $V_x(x)$ itself (not $\frac{1}{2} V_x(x)$). By contrast, the Carleman matrix truncated controller in `\eqref{eqn:V_N}` (`root.tex:785`),
  \[
    u_N(x) = -\frac{1}{r} \Psi_N(x)^\top \mathbf{\Pi}_N \mathbf{g}_N,
  \]
  carries prefactor $-1/r$ because $\mathbf{\Pi}$ stores $\pi_{k+1}(\mathbf{P}) = v_k / 2$ rather than $v_k$. Using $-1/r$ instead of $-1/(2r)$ in $u_N^*(x) := -\frac{1}{r} g(x) U_N(x)$ causes $u_N^*(x)$ to converge to $2 u^*(x)$ rather than $u^*(x)$ whenever $u^*(x) \neq 0$, violating both the pointwise factor-$\frac{|g(x)|}{2r}|U_N(x) - V_x(x)|$ bound and the stated Theorem 3 error estimate.
- **Counterexample theorem (`Papers/arxiv-2610.04873/FiniteSection.lean`, standard Lean axioms only)**:
  `Papers.arxiv_2610_04873.erratum_uNStar_literal_counterexample` exhibits $(f(x) = x,\ g(x) = 1,\ q(x) = x^2,\ r = 1)$ with $\rho = 2$, $M = 10$, and $x = 1/2 \in (-2, 2)$, proving under all standing assumptions (including global nonnegativity of $q$, zero-state detectability, $g \neq 0$ everywhere, analyticity, and the Cauchy bound $|v_k| \le M \rho^{-k}$ for all $k \ge 1$) that:
  1. $U_N(1/2) = V_x(1/2) = 1 + \sqrt{2}$ for every $N \ge 1$,
  2. $\lvert -r^{-1} g(1/2) U_N(1/2) - u^*(1/2) \rvert > \frac{\lvert g(1/2) \rvert}{2r} \lvert U_N(1/2) - V_x(1/2) \rvert = 0$ for all $N \ge 1$,
  3. $\lvert -r^{-1} g(1/2) U_N(1/2) - u^*(1/2) \rvert > \frac{\lvert g(1/2) \rvert}{2r} M (1 - \lvert 1/2 \rvert/\rho)^{-1} (\lvert 1/2 \rvert/\rho)^N$ for all $N \ge 2$, and
  4. $N \mapsto -r^{-1} g(1/2) U_N(1/2)$ does not converge to $u^*(1/2) = -(1 + \sqrt{2})/2$.
- **Formalization**:
  Replacing $-1/r$ by $-1/(2r)$ in the definition $u_N^*(x) := -\frac{1}{2r} g(x) U_N(x)$ restores the exact stated error bound (`Papers.arxiv_2610_04873.uStarTrunc_repaired_bound`) and exponential convergence to $u^*(x)$ on $(-\rho, \rho)$ (`Papers.arxiv_2610_04873.tendsto_uStarTrunc_repaired`). Moreover, the Carleman matrix truncation $u_N(x) = -\frac{1}{r} \Psi_N^\top \mathbf{\Pi}_N \mathbf{g}_N$ from `\eqref{eqn:V_N}` (`root.tex:785`, `liftedFeedbackFin`) has the correct prefactor as written in the paper and converges to $u^*(x)$ on $(-\min(\rho, \rho_g), \min(\rho, \rho_g))$ (`Papers.arxiv_2610_04873.tendsto_liftedFeedbackFin`).

---

### 2. Notes on Implicit Domain Conventions in Section 5 Examples

- In Section 5, Example 1 (`root.tex:789–817`) and Example 2 (`root.tex:819–838`), the closed-form expressions for $V_x(x)$, $u^*(x)$, and the optimal closed-loop vector field apply on the local domain around the origin where $g$ is analytic and nonvanishing ($x < 3$ for Example 1 where $g(x) = (1 - x/3)^{-1}$, and $x \in (-\pi/2, \pi/2)$ for Example 2 where $g(x) = \sec(x)$), matching the real domain of `\eqref{eqn:V(x)}`. In Example 2, the expression $(1 + \sqrt{2})\sin(x)\cos(x)$ extends as an entire real and complex analytic function (`analyticOnNhd_ex2VxExact`, `analyticOnNhd_ex2VxComplex`) even though $f$ and $g$ have poles at $\pm \pi/2$.
- In Section 5, Example 3 (`root.tex:840–857`), the ATP concentration $y$ lives on $y > 0$ (`x = y - 1 > -1`), and the unstable uncontrolled equilibrium formula $y_u < 1$ with $\gamma(y_u) = 1$ holds under $0 < a < h$ (as noted in `glyco_unstable_equilibrium_exists_unique` and specialized to Figure 3 parameters $a = 1, h = 2$ in `glyco_fig3_equilibrium`).

## Source & Attribution

- **Title**: *From Hamilton-Jacobi-Bellman to Riccati via Carleman: The Scalar Case*
- **Author(s)**: Philip J. Elias, Qiyu Sun, Nader Motee
- **Copyright**: Copyright © 2026 Philip J. Elias, Qiyu Sun, Nader Motee (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.04873 (`arXiv:2610.04873v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture and Module Map

### Root Umbrella
- [`Papers/arxiv-2610.04873.lean`](Papers/arxiv_2610_04873/): exports all twelve paper modules.

### Paper Modules (`Papers/arxiv-2610.04873/`)
1. [`TaylorCoeff.lean`](Papers/arxiv_2610_04873/TaylorCoeff.lean): wraps `TauCeti.taylorSeries φ 0` into `taylorCoeff φ k`, establishing algebraic, derivative, composition, and `HasFPowerSeriesOnBall` coefficient sum identities.
2. [`Problem.lean`](Papers/arxiv_2610_04873/Problem.lean): formalizes the infinite-horizon scalar cost functional `\eqref{eqn:costFunctional}`, HJB minimization `\eqref{eqn:HJBmin}`–`\eqref{eqn:nonlinearHJB}`, the linearized Hamiltonian matrix and eigenvalues `±√Δ` (`\eqref{g0f1.requirement}`), and the scalar Riccati equation `\eqref{eqn:scalarRiccati}`.
3. [`ClosedForm.lean`](Papers/arxiv_2610_04873/ClosedForm.lean): constructs the analytic divided-difference lift `carlemanL` (`\eqref{l.def}`), closed-form value gradient `hjbValueDeriv` (`\eqref{eqn:V(x)}`), optimal feedback `hjbOptimalControl`, value function `hjbValueFun`, real-analyticity at the origin, and local uniqueness of the positive-curvature (`V_{xx}(0) > 0`) branch.
4. [`Stability.lean`](Papers/arxiv_2610_04873/Stability.lean): proves differentiability and positive definiteness of `V(x)`, strict monotonicity and exponential asymptotic stability of the closed-loop system `\eqref{closedloop.explicit}` via ODE comparison, finite- and infinite-horizon HJB verification (`V(x₀) = inf_u J(x₀, u)`), and Cauchy coefficient bounds `\eqref{vk.def}`.
5. [`CarlemanOperators.lean`](Papers/arxiv_2610_04873/CarlemanOperators.lean): formalizes the Carleman state lift `Ψ(x)`, bilinearized operators `A, B, D, b₀, Q`, anti-diagonal sums `π_m(P)`, lower-triangular Toeplitz matrix `Π`, eigenvector/multiplication identities `\eqref{APsi.BPsi.eqn}`, lifted ODE, `\eqref{Pic.identity}`, and chain-rule HJB reduction.
6. [`CarlemanLift.lean`](Papers/arxiv_2610_04873/CarlemanLift.lean): develops the formal power series bridge and proves **Theorem 1** (`\ref{HJBreformulation.theorem}`, formal, biconditional, and pointwise), the `(1, 1)` scalar Riccati reduction, and a polynomial witness showing anti-diagonal vanishing does not imply entrywise vanishing.
7. [`LiftedEquiv.lean`](Papers/arxiv_2610_04873/LiftedEquiv.lean): proves **Corollary 1** (`\ref{U.cor}`, forward and converse equivalence between the lifted Riccati equation and scalar HJB equation) and **Remark 1** (closed-loop Lyapunov dissipation and local equality with `V_x`).
8. [`CarlemanRecursion.lean`](Papers/arxiv_2610_04873/CarlemanRecursion.lean): proves **Theorem 2** (`\ref{HJBcoefficient.thm}`, existence and uniqueness of the positive-diagonal Toeplitz solution `carlemanPiSol`, `2π_{k+1} = v_k`), finite-section objects `Ψ_N, Π_N, U_N, u_N`, and finite-section exactness without truncation error.
9. [`FiniteSection.lean`](Papers/arxiv_2610_04873/FiniteSection.lean): proves **Theorem 3** (`\ref{finitesection.thm}`, sharp and stated exponential finite-section convergence bounds), the Case-1 counterexample and repair for `root.tex:741` (`erratum_uNStar_literal_counterexample`, `uStarTrunc_repaired_bound`), convergence of `u_N` from `\eqref{eqn:V_N}`, and **Remark 2** Schur operator-norm bounds on `ℓ^p` and weighted `ℓ^p_σ`.
10. [`Example1.lean`](Papers/arxiv_2610_04873/Example1.lean): formalizes **Section 5, Example 1** (`ẋ = x + x^2 + (1 - x/3)⁻¹ u`, `q(x) = x^2`, `r = 1`), closed forms on `x < 3`, complex disc analyticity for `|z| < √(6 - 3√2)`, Cauchy bounds, and the complex branch singularity blocking analytic continuation.
11. [`Example2.lean`](Papers/arxiv_2610_04873/Example2.lean): formalizes **Section 5, Example 2** (`ẋ = tan x + (sec x) u`, `q(x) = (1/2) sin^2 x`, `r = 1/2`), pole cancellation and entire analyticity of `V_x(x) = (1 + √2) sin x cos x`, infinite-radius Maclaurin convergence, and odd/even symmetry forcing even truncations to equal preceding odd ones.
12. [`Example3.lean`](Papers/arxiv_2610_04873/Example3.lean): formalizes **Section 5, Example 3** (autocatalytic glycolysis model `ẏ = u γ(y) - c`), shifted standing assumptions, global exponential ATP recovery from any `y(0) > 0`, unique unstable equilibrium `y_u ∈ (0, 1)` for `0 < a < h` (and Figure 3 parameters `a = 1, h = 2`), `u^*(y) → ∞` as `y → 0⁺`, and failure of every bounded polynomial controller (hence all finite Carleman truncations and LQR) near `y = 0`.

### Reusable Library Components
- [`PaperLib/Analysis/SequenceSpace/Schur.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/SequenceSpace/Schur.lean): discrete Schur's test (`1 ≤ p ≤ ∞`) on Mathlib's `lp` sequence spaces, lower-triangular Toeplitz Schur norms and operators, and weighted `ℓ^p_w` Schur bounds on `SequenceSpace.MatrixDomain`.
- Built atop `TauCeti.Analysis.Analytic.TaylorSeries` (`TauCeti.taylorSeries`), `PaperLib.Analysis.SequenceSpace.BKSpace`, `PaperLib.Analysis.ODE.LyapunovComparison`, and `PaperLib.Analysis.SpecialFunctions.TangentSeries`.

## Formalization note Summary

At `root.tex:741`, the displayed truncated feedback $u_N^*(x) := -\frac{1}{r} g(x) U_N(x)$ omits a factor of $\frac{1}{2}$ relative to $u^*(x) = -\frac{1}{2r} g(x) V_x(x)$ (`\eqref{eqn:uStar}`), whereas `\eqref{eqn:V_N}` (`root.tex:785`) has the right prefactor because $\mathbf{\Pi}$ absorbs the factor of $2$. Both the literal counterexample (`erratum_uNStar_literal_counterexample`) and the sharp amended theorem (`uStarTrunc_repaired_bound`, `tendsto_uStarTrunc_repaired`) are formalized in [`FiniteSection.lean`](Papers/arxiv_2610_04873/FiniteSection.lean) and detailed in [Formalization Notes](#formalization-notes).

## Verification

- Build all modules: `lake build PaperLib.Analysis.SequenceSpace.Schur`
- Run linters & module-system check: `lake exe runLinter --no-build PaperLib.Analysis.SequenceSpace.Schur` and `lake exe module-system 'Papers.arxiv_2610_04873' PaperLib.Analysis.SequenceSpace.Schur`
- Inspect axioms: `lake exe axioms --module 'Papers.arxiv_2610_04873'` and `lake exe axioms --module PaperLib.Analysis.SequenceSpace.Schur`
