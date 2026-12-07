# A Restatement of Fixed Point Existence: From Banach to Singh Contractions (`arXiv:2607.01261v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Nicola Fabiano and Zouaoui Bekri, *A Restatement of Fixed Point Existence: From Banach to Singh Contractions* (`arXiv:2607.01261v1`, compiled from `NZ-singh.tex`).

## Formalization Notes

The items below record statement discrepancies identified while formalizing Nicola Fabiano and Zouaoui Bekri, *A Restatement of Fixed Point Existence: From Banach to Singh Contractions* (`arXiv:2607.01261v1`, compiled from `NZ-singh.tex`). All counterexamples and amended statements are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Unweighted $C^1$ Norm Constant in Section 4 and Corollary 11

- **Source location**: `NZ-singh.tex`, Section 4 (`\label{sec:contrmaparg}`, lines 437–454) and Corollary 11 (`\label{cor:singh-sufficient-31}`, lines 470–481, proof lines 484–488).
- **Note**: In Section 3.2 (line 192), the space $C^1[\zeta, \eta]$ is equipped with the unweighted norm $\|\psi\|_{C^1} = \|\psi\|_\infty + \|\psi'\|_\infty$. Under this norm, the estimates in Section 4 (lines 432–443) yield the Lipschitz constant
  \[
    \tilde{\mu} = \Bigl(\frac{(\eta - \zeta)^2}{8} + \frac{\eta - \zeta}{2}\Bigr) \max(M, N)
  \]
  (or $\frac{(M + N)(\eta - \zeta)^2}{8} + \frac{(M + N)(\eta - \zeta)}{2}$), rather than $\mu = \frac{M(\eta - \zeta)^2}{8} + \frac{N(\eta - \zeta)}{2}$. Consequently, $\mu^p < \frac{1}{3}$ does not imply that $T$ is a Banach contraction with constant $\mu$ in the unweighted $C^1$ norm, nor does it imply the unweighted Singh inequality `\eqref{eq:singh-T1}` for any iterate order $p \ge 1$.
- **Counterexample & repairs in Lean (`Papers/arxiv_2607_01261/VectorBVP.lean`)**:
  - `exists_counterexample_cor_singh_sufficient_31`: for every integer $p \ge 1$, taking $[\zeta, \eta] = [0, \varepsilon]$ with $\varepsilon = 1 / (64 \cdot 16^p)$, $\xi_1 = \xi_2 = 0$, $M = 2 / \varepsilon^2$, $N = 1$, and $j(\tau, u, v) = M u$ satisfies $|\partial_\psi j| \le M$, $|\partial_{\psi'} j| \le N$, and $\mu^p = (1/4 + \varepsilon/2)^p < 1/3$, whereas $T^p$ violates the unweighted Singh inequality `\eqref{eq:singh-T1}` on $\psi \equiv 0$ and $\phi \equiv 1$ for every $a < 1/2$.
  - `cor_singh_sufficient_31_weighted`: equipping $C^1[\zeta, \eta]$ with the equivalent weighted norm $\|\psi\|_{w_1, w_2} = \max\bigl(\frac{8}{(\eta-\zeta)^2}\|\psi\|_\infty,\, \frac{2}{\eta-\zeta}\|\psi'\|_\infty\bigr)$ makes $T$ Lipschitz with exact constant $\mu = \frac{M(\eta-\zeta)^2}{8} + \frac{N(\eta-\zeta)}{2}$, preserving the hypothesis $\mu^p < 1/3$ and yielding unique $C^2[\zeta, \eta]$ solvability.
  - `cor_singh_sufficient_31_unweighted`: keeping the unweighted $C^1$ norm $\|\cdot\|_{C^1}$ and replacing $\mu$ by $\tilde{\mu} = \bigl(\frac{(\eta-\zeta)^2}{8} + \frac{\eta-\zeta}{2}\bigr) \max(M, N)$ recovers the unweighted Singh inequality `\eqref{eq:singh-T1}` and unique $C^2[\zeta, \eta]$ solvability.

### 2. Algebraic Simplification of the $p = 2$ Threshold in Example 12

- **Source location**: `NZ-singh.tex`, Example 12 (lines 523–525).
- **Note**: For $p = 2$, solving $(3|\lambda| R^2 / 8)^2 < 1/3$ gives
  \[
    \frac{3|\lambda| R^2}{8} < \frac{1}{\sqrt{3}} \iff |\lambda| R^2 < \frac{8}{3\sqrt{3}} \approx 1.5396,
  \]
  which strictly relaxes the $p = 1$ bound $|\lambda| R^2 < 8/9 \approx 0.8889$. The text instead writes $|\lambda| R^2 < \sqrt{8/(9\sqrt{3})} \approx 0.7$, which is stricter than $8/9$ and fails even when $(3|\lambda| R^2 / 8)^2 < 1/3$ holds.
- **Counterexample & repair in Lean (`Papers/arxiv_2607_01261/ScalarBVP.lean`)**:
  - `cubic_p2_threshold_iff` proves $(3|\lambda| R^2 / 8)^2 < 1/3 \iff |\lambda| R^2 < 8 / (3\sqrt{3})$ for all $\lambda \in \mathbb{R}$ and $R \ge 0$.
  - `cubic_p2_counterexample` proves that at $\lambda = 1$ and $R = 1$, $(3|\lambda| R^2 / 8)^2 = 9/64 < 1/3$ holds while $1 < \sqrt{8 / (9\sqrt{3})}$ is false.

### 3. Numerical Evaluation of the $p = 3$ Threshold in Example 15

- **Source location**: `NZ-singh.tex`, Example 15 (lines 633–635).
- **Note**: With $[\zeta, \eta] = [0, \pi/2]$ and $K = |\lambda|$, the exact $p = 3$ threshold $\bigl(|\lambda| \frac{\pi^2}{32}\bigr)^3 < \frac{1}{3}$ is equivalent to
  \[
    |\lambda| < \frac{32}{3^{1/3} \pi^2} \approx 2.2484,
  \]
  whereas the text approximates $(1/3)^{1/3} / 0.308 \approx 2.38$ (arising from evaluating $0.308^{-1}$ slightly too large).
- **Counterexample & repair in Lean (`Papers/arxiv_2607_01261/ScalarBVP.lean`)**:
  - `sine_p3_threshold_iff` proves $\bigl(|\lambda| \frac{\pi^2}{32}\bigr)^3 < \frac{1}{3} \iff |\lambda| < \frac{32}{3^{1/3} \pi^2}$.
  - `sine_p3_counterexample` proves that $\lambda = 235 / 100 = 2.35$ satisfies $|\lambda| < 2.38$ yet violates $\bigl(|\lambda| \frac{\pi^2}{32}\bigr)^3 < \frac{1}{3}$.

## Source & Attribution

- **Title**: *A Restatement of Fixed Point Existence: From Banach to Singh Contractions*
- **Author(s)**: Nicola Fabiano, Zouaoui Bekri
- **Copyright**: Copyright © 2026 Nicola Fabiano, Zouaoui Bekri (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.01261 (`arXiv:2607.01261v1`); arXiv math.FA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, theorems, lemmas, corollaries, and worked examples from the compiled preprint `NZ-singh.tex` are formalized and proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms. Where the preprint contains minor algebraic or norm-constant discrepancies (Section 4, Corollary 11, Example 12, and Example 15), both compiling counterexamples to the unamended statements and the sharp amended theorems are proved; see `## Formalization Notes`.

## Module Map

- [`Papers/arxiv_2607_01261.lean`](Papers/arxiv_2607_01261/): root umbrella importing all three paper modules.
- [`Papers/arxiv_2607_01261/GreenOperator.lean`](Papers/arxiv_2607_01261/GreenOperator.lean):
  - Positive-parameter equivalences for Banach, Kannan, and Singh contractions (Section 2, Definitions 3–5).
  - The Dirichlet Green's function $G(\tau, s)$ (`greenKernel`), its $\tau$-partial derivative $\partial G / \partial \tau$ (`greenKernelDeriv`), and exact $L^1$ suprema $\frac{(\eta - \zeta)^2}{8}$ and $\frac{\eta - \zeta}{2}$ (Lemmas 9 and 10).
  - Classical $C^2[\zeta, \eta]$ Dirichlet BVP solution predicates (`IsVectorBVPSolution`, `IsScalarBVPSolution`), the nonlinear Green integral operators `vectorGreenOp` on $C^1[\zeta, \eta]$ (Lemma 8) and `scalarGreenOp` on $C[\zeta, \eta]$, and two-way fixed-point / classical-solution equivalences.
- [`Papers/arxiv_2607_01261/VectorBVP.lean`](Papers/arxiv_2607_01261/VectorBVP.lean):
  - Theorem 6: existence and uniqueness of classical $C^2[\zeta, \eta]$ solutions to $\psi''(\tau) = -j(\tau, \psi(\tau), \psi'(\tau))$ with $\psi(\zeta) = \xi_1$, $\psi(\eta) = \xi_2$ when the $p$-th iterate of the Green operator satisfies the Singh contraction condition.
  - Theorem 7: Kannan contraction existence and uniqueness deduced at iterate order $p = 1$.
  - Section 4 contraction estimates and Theorem 1: componentwise Lipschitz bounds, weighted Banach contraction on $C^1[\zeta, \eta]$ with weights $w_1 = 8 / (\eta - \zeta)^2$ and $w_2 = 2 / (\eta - \zeta)$, and unique solvability under $\frac{M(\eta - \zeta)^2}{8} + \frac{N(\eta - \zeta)}{2} < 1$.
  - Corollary 11: mean-value Lipschitz bridge from partial-derivative bounds, weighted-norm and sharp unweighted-norm repairs, and an explicit counterexample for every order $p \ge 1$.
- [`Papers/arxiv_2607_01261/ScalarBVP.lean`](Papers/arxiv_2607_01261/ScalarBVP.lean):
  - Theorem 13: existence and uniqueness of classical $C^2[\zeta, \eta]$ solutions to $\psi''(\tau) = -j(\tau, \psi(\tau))$ with $\psi(\zeta) = \xi_1$, $\psi(\eta) = \xi_2$ for Singh contractions on $C[\zeta, \eta]$.
  - Theorem 2: classical Banach-contraction existence and uniqueness under $\alpha \frac{(\eta - \zeta)^2}{8} < 1$.
  - Corollary 14: sufficient condition $\bigl(K \frac{(\eta - \zeta)^2}{8}\bigr)^p < \frac{1}{3}$ from uniform $\psi$-derivative or Lipschitz bounds.
  - Example 12: closed-ball analysis of $\psi'' = -\lambda \psi^3$, $\psi(0) = \psi(1) = 0$ on $\|\psi\|_\infty \le R$, exact $p = 2$ threshold $|\lambda| R^2 < \frac{8}{3\sqrt{3}}$, and numerical counterexample at $\lambda = 1, R = 1$.
  - Example 15: global analysis of $\psi'' = -\lambda \sin(\psi)$, $\psi(0) = 0$, $\psi(\pi / 2) = 1$, exact $p = 3$ threshold $|\lambda| < \frac{32}{3^{1/3} \pi^2}$, and numerical counterexample at $\lambda = 2.35$.

### Supporting General Theory

- `PaperLib.Topology.FixedPoint.SinghContraction`: general metric and invariant-subset theory of Singh iterated Kannan contractions (`FixedPoint.IsSinghContraction`, `FixedPoint.IsSinghContractionOn`), Lipschitz bridges, full Picard orbit convergence, and separating examples.
- `PaperLib.Analysis.Calculus.C1ClosedInterval`: Banach space structure on $C^1([a, b], F)$ (`Calculus.C1IccMap`) with norm $\|f\|_\infty + \|f'\|_\infty$ and equivalent weighted norms (`Calculus.WeightedC1IccMap`).
