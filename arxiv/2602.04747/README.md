# Formalization of `arXiv:2602.04747v4`

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Bijan Bagchi and Anindya Ghose-Choudhury,
*Accessing Levinson-Smith and Liénard equations in a nonlinear framework of quantum mechanics*
(`arXiv:2602.04747v4`), proved entirely under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) using `Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Formalization Notes

This document records statement discrepancies and conventions observed in the compiled source
`main.tex` (`arXiv:2602.04747v4`) during Lean 4 formalization, together with verified
counterexamples and amended statements in `Papers/arxiv_2602_04747/`. (Note on Lean identifier
numbering: `IsLevinsonSmithODE12` formalizes equation `(18)`, while
`IsLienardODE11` formalizes equation `(19)`, `\label{nlqm12}`.)

### 1. Literal $y = 0$ Remark for Hyperbolic Solutions (`main.tex:142`)

- **Compiled statement**: `main.tex:142` states that `"the simpler case of y = 0 (or b = 0) pointed to y and x emerging as a combination of \tanh t and \cosh^{-2} t, respectively"`.
- **Note**: Setting $y \equiv 0$ in equations `(9)`–`(10)` (`\label{nlqm8}`–`\label{nlqm9}`, `main.tex:139–140`) with $b \neq 0$ forces $x(t) = -\mu N^2 / (4b)$ to be constant rather than proportional to $\mathrm{sech}^2(t)$. The intended specialization alongside $b = 0$ is $\mu = 0$.
- **Counterexample and formalization**: `Papers.arxiv_2602_04747.coupledNLQM_y_zero_forces_const_x` and `literalYZero_sech_sq_not_sol` in `Papers/arxiv_2602_04747/DynamicalSystem.lean` prove constancy of $x$ under $y \equiv 0$, $b \neq 0$ and refute any nonzero $A\,\mathrm{sech}^2(t)$ profile, while `coupledNLQM_mu_zero_tanh_sech` and `coupledNLQM_b_zero_tanh_sech` establish the $\mu = 0$ family $(y, x) = (N \tanh(bNt), \frac{N^2}{4}\mathrm{sech}^2(bNt))$ and the $b = 0$ family $(y, x) = (N \tanh(\mu Nt), C\,\mathrm{sech}^2(\mu Nt))$.

### 2. Jacobian Entry Ordering in Equation `(14)`, Trace Sign in Equation `(16)`, and Saddle Scope (`main.tex:163–181`)

- **Compiled statement**: Equation `(14)` (`\label{nlqm10}`, `main.tex:163–164`) writes
  $$\mathcal{J} = \begin{bmatrix} \mp 2(b+\mu)N & 4b \\ 0 & \mp 2\mu N \end{bmatrix}$$
  at $(x, y) = (0, \pm N)$, equation `(16)` (`main.tex:174`) states $\mathrm{tr}\, J = \pm 2N(b + 2\mu)$, and `main.tex:181` states that $(-\frac{\mu N^2}{4b}, 0)$ `"is of the saddle type and is therefore unstable for all the parametric regions"`.
- **Note**: In $(y, x)$ ordering the true Jacobian of `(9)`–`(10)` at $(y, x) = (\pm N, 0)$ is $\begin{bmatrix} \mp 2\mu N & 4b \\ 0 & \mp 2(b+\mu)N \end{bmatrix}$ (`jacobianYX`), while in $(x, y)$ ordering it is $\begin{bmatrix} \mp 2(b+\mu)N & 0 \\ 4b & \mp 2\mu N \end{bmatrix}$ (`jacobianXY`); equation `(14)` combines the $(x, y)$ diagonal order with the $(y, x)$ off-diagonal entry $4b$. Moreover, the trace at $(0, \pm N)$ is $\mp 2N(b + 2\mu)$, with the opposite sign to $\pm 2N(b + 2\mu)$ in equation `(16)`. In addition, the saddle classification and instability of $(-\frac{\mu N^2}{4b}, 0)$ fail when $\mu(b + \mu) \le 0$ (and require $N > 0, b \neq 0$): at $b = -2\mu$ with $\mu > 0$ and $N > 0$, the equilibrium has zero trace, positive determinant $2\mu^2 N^2 > 0$, and purely imaginary characteristic roots (matching the undamped Duffing regime in `main.tex:144–159`).
- **Counterexamples**:
  - `Papers.arxiv_2602_04747.literalJacobian_ne_jacobianYX` and `literalTraceClaim_false` in `Papers/arxiv_2602_04747/DynamicalSystem.lean` show that for $b \neq 0, N \neq 0$, `literalJacobianAtEq` differs from both `jacobianYX` and `jacobianXY`, and at $\mu = b = N = 1$ the true trace at $(y, x) = (1, 0)$ is `-6 ≠ 6`.
  - `Papers.arxiv_2602_04747.equilibrium_saddle_purely_imaginary_at_neg_two_mu` proves that at $b = -2\mu$ ($\mu > 0, N > 0$), `jacobianYX` has zero trace, strictly positive determinant $2\mu^2 N^2$, purely imaginary characteristic roots (`lam.re = 0`), and no positive real eigenvalue.
- **Formalization**: `jacobian_at_pm_N_invariants`, `isPlanarCharRoot_at_pm_N_iff`, `equilibrium_pos_N_isHurwitzStable`, `equilibrium_pos_N_isLocallyAsymptoticallyStable`, `equilibrium_neg_N_unstable`, `equilibrium_neg_N_not_isLyapunovStable`, `equilibrium_saddle_unstable`, and `equilibrium_saddle_not_isLyapunovStable` establish the exact trace $\mp 2N(b + 2\mu)$, determinant $4N^2\mu(b + \mu)$, Routh–Hurwitz stability/instability, and nonlinear Lyapunov stability/instability under $\mu > 0$, $b + \mu > 0$, $N > 0$ (and $b \neq 0$ for the saddle).

### 3. JLM Logarithmic Derivative Grouping (`main.tex:231`) and $x < 0$ Branch Domain (`main.tex:256`)

- **Compiled statement**: Equation `(22)` (`main.tex:231`) prints $J = \frac{d(\ln(x)^{-\Lambda})}{dx}$ where $\Lambda = \frac{2b+3\mu}{2(b+\mu)}$, and `main.tex:256` states that for $\Lambda > 0$, splitting the real axis into $x > 0$ and $x < 0$ makes the PDM system `(23)`–`(25)` (`\label{nlqm24}`–`\label{nlqm26}`) solvable on both branches without absolute values $|x|$.
- **Note**: Literally differentiating $(\ln x)^{-\Lambda}$ yields $-\Lambda (\ln x)^{-\Lambda - 1} / x \neq -\Lambda / x$; the intended formula is $\frac{d(\ln(x^{-\Lambda}))}{dx} = -\Lambda / x$. In addition, for generic parameters $(\mu, b)$ with non-integer exponents $-2\Lambda, -\mu/(\mu+b), b/(\mu+b)$ (such as $\mu = b = 1$), the real powers $x^{-2\Lambda}, x^{-\mu/(\mu+b)}, x^{b/(\mu+b)}$ are only real-valued on $x < 0$ when $x$ is replaced by $|x|$ with adjusted potential signs.
- **Counterexample and formalization**: `Papers.arxiv_2602_04747.literalJLM_deriv_ne` (with `hasDerivAt_literalJLM`) in `Papers/arxiv_2602_04747/LevinsonSmithSolutions.lean` proves `deriv (fun y ↦ Real.log y ^ (-jlmLambda 1 0)) (Real.exp 2) ≠ -jlmLambda 1 0 / Real.exp 2`, `hasDerivAt_log_jlm` formalizes the repaired derivative `d/dx log(x ^ (-Λ)) = -Λ / x` for $0 < x$, `pdmMass`, `pdmPotential`, and `pdmEnergy` formalize the $0 < x$ branch (`hasDerivAt_pdmEnergy_zero`, `pdmEnergy_eq_const_of_sol`), and `pdmPotentialNeg`, `pdmEnergyNeg`, `hasDerivAt_pdmEnergyNeg_zero`, and `pdmEnergyNeg_eq_const_of_sol` formalize the sign-adjusted $x < 0$ branch first integral.

### 4. Parameter $E = 10$ in Figure 1 for Equation `(30)` (`main.tex:279, 281, 328–333`, `sech_plots.pdf`)

- **Compiled statement**: Equation `(30)` (`\label{nlqm30}`, `main.tex:279`) explicitly requires $E < 8\mu^2$, whereas `main.tex:281` remarks on regularization for large $E$ and Figure 1 (`main.tex:328–333`, `sech_plots.pdf`) sets $E = 10, N = 1, \mu = 1, b = -2$ while plotting a positive curve peaking at $1.0$ for Equation `(30)`.
- **Note**: For $\mu = 1$ and $E = 10$, the hypothesis $E < 8\mu^2$ fails and equation `(30)` evaluates to $x(t) = -\mathrm{sech}^2(t) < 0$.
- **Counterexample and formalization**: `Papers.arxiv_2602_04747.xSol30_fig1_neg_at_E10` (and `xSol30_neg_of_gt`) in `Papers/arxiv_2602_04747/LevinsonSmithSolutions.lean` proves `xSol30 1 1 10 0 = -1`, while `xSol30_pos` and `xSol30_solves_nlqm12` verify positivity and ODE satisfaction under $E < 8\mu^2$, and `xSol32_fig1_at_E10` (`9/16`) and `xSol33_fig1_at_E10` (`1/4`) verify the remaining two Figure 1 intercepts.

### 5. Figure 2 Parameter Labels, Second Cusp, and Both-Axes Asymptote Claim (`main.tex:376, 381–397`, `plot_function_B1.png`, `plot_function_B2.png`)

- **Compiled statement**: For `y(\xi) = N / (\xi + B |\xi^2 - 1|^{1/2})` (`\label{nlqm21}`, eq. `(39)`, `main.tex:374`), `main.tex:376` states `"At \xi = 1, a cusp in the solution appears. For N = 1, the trajectory shows a definite tilt away from the negative \xi-axis in contrast to the positive side, while for both N=1 and N=2, the profile tends to overlap with both axes as asymptotes."`
- **Note**: In `main.tex:376` and Figure 2 (`plot_function_B1.png`, `plot_function_B2.png`, `main.tex:381–397`), the labels $N = 1, 2$ are misprinted for $B = 1, 2$ (and both panels display cusps at $\xi = 1$ and $\xi = -1$). Furthermore, the claim that the $B = 1$ curve approaches the horizontal axis as an asymptote as $\xi \to -\infty$ is false whenever $N \neq 0$: because $\xi + \sqrt{\xi^2 - 1} = -1 / (|\xi| + \sqrt{\xi^2 - 1}) \sim 1 / (2\xi)$ as $\xi \to -\infty$, one has $y(\xi)/\xi \to 2N$ and hence $|y(\xi)| \to \infty$ (with $y(-4) \approx -8$ for $N = 1$). Analogously, $y(\xi)/\xi \to 2N$ as $\xi \to +\infty$ when $B = -1$.
- **Counterexample and formalization**: `Papers.arxiv_2602_04747.ySol21_not_tendsto_zero_atBot_B_one`, `ySol21_not_tendsto_zero_atTop_B_neg_one`, `ySol21_B_one_atBot`, `ySol21_B_neg_one_atTop`, `ySol21_not_differentiableAt_one`, and `ySol21_not_differentiableAt_neg_one` in `Papers/arxiv_2602_04747/LienardSolutions.lean` formalize both cusps and slant asymptotes, while `ySol21_tendsto_zero_atTop` ($B \neq -1$) and `ySol21_tendsto_zero_atBot` ($B \neq 1$) establish decay to $0$ away from $B = \mp 1$.

## Source & Attribution

- **Title**: *Accessing Levinson-Smith and Liénard equations in a nonlinear framework of quantum mechanics*
- **Author(s)**: Bijan Bagchi, Anindya Ghose-Choudhury
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2602.04747 (`arXiv:2602.04747v4`); J Theor Exp Appl Phys, 2(4), 01-09 (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled mathematical definitions, two-state and generalized interaction matrices, conservation
and phase-invariance properties, dynamical system equilibria and Routh–Hurwitz / indirect Lyapunov
stability analyses, Jacobi elliptic `sn` solutions, Levinson–Smith / JLM / PDM first integrals and
quadrature forms, logarithmic-derivative recovery (eq. `(31)`), solitonic `sech²` families, and
Liénard / Abel / Bernoulli reductions and algebraic-radical solutions from `main.tex`
(`arXiv:2602.04747v4`, equations `(1)`–`(39)`, `\label{nlqm1}`–`\label{nlqm33}`) are formalized.
Discrepancies in Section 2 (`main.tex:142` `y = 0` remark, eq. `(14)` `\label{nlqm10}` Jacobian,
eq. `(16)` trace sign, and `main.tex:181` saddle-scope claim at $b = -2\mu$), Section 3.1
(eq. `(22)` JLM grouping, `x < 0` real-power branch, and Figure 1 `E = 10` for eq. `(30)`), and
Section 3.2 / Figure 2 (cusps at $\xi = \pm 1$ and slant asymptotes at $B = \pm 1$) are documented
with verified Lean counterexamples and amended statements in `## Formalization Notes`.

## Module Map

- `Papers/arxiv_2602_04747.lean`: Public umbrella module re-exporting all four formalization modules.
- `Papers/arxiv_2602_04747/QuantumSystem.lean`: Two-state NLQM (`nlqm1`–`nlqm5`), generalized interaction matrices `interactionMatrixSTilde` and `interactionMatrixT` (`nlqm6`–`nlqm7`), norm conservation, phase invariance (`twoStateNLQM_phase_invariant`, `generalizedNLQM_phase_invariant`), reduction to the coupled `(y, x)` system (`nlqm8`–`nlqm9`), shared ODE predicates (`IsLevinsonSmithODE12` for eq. `(18)` / `\label{nlqm11}` and `IsLienardODE11` for eq. `(19)` / `\label{nlqm12}`), and non-degenerate Hilbert space witnesses (`twoStateNLQM_witness`, `generalizedNLQM_witness`).
- `Papers/arxiv_2602_04747/DynamicalSystem.lean`: Coupled planar vector field, full equilibrium classification, Fréchet Jacobians via `ODE.prodMatrixCLM` (`PaperLib.Analysis.ODE.PlanarEquilibrium`), eq. `(14)` and eq. `(16)` trace-sign comparisons, literal `y = 0` counterexamples, `μ = 0` and `b = 0` hyperbolic solution families, Routh–Hurwitz and nonlinear Lyapunov stability/instability including `equilibrium_neg_N_not_isLyapunovStable` and `equilibrium_saddle_purely_imaginary_at_neg_two_mu` (`PaperLib.Analysis.ODE.{RouthHurwitz,PlanarStability,PlanarEquilibrium}`), forward/converse ODE reductions (`nlqm11`, `nlqm12`), and hyperbolic witness.
- `Papers/arxiv_2602_04747/LienardSolutions.lean`: Odd-odd symmetry of Liénard coefficients, canonical `ODE.IsLienardSol` equivalence and odd-odd time-reversal reflection symmetry (`PaperLib.Analysis.ODE.LienardCenter.Basic`), undamped `b = -2μ` reduction (`nlqm13`), Jacobi elliptic `sn` ODE (`nlqm14`) and exact solution (`nlqm15`, via `TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Basic`), Abel and Bernoulli transformations (`nlqm16`–`nlqm20`), and explicit algebraic-radical solution `ySol21` (`nlqm21`) across `|ξ| < 1` and `|ξ| > 1` with cusps at `ξ = ±1` and Figure 2 asymptote counterexamples.
- `Papers/arxiv_2602_04747/LevinsonSmithSolutions.lean`: General Levinson–Smith form (`nlqm22`–`nlqm23`), Jacobi Last Multiplier logarithmic derivative (with literal `(ln x)^(-Λ)` counterexample), position-dependent mass and potential first integrals on both `0 < x` (`pdmEnergy`) and `x < 0` (`pdmEnergyNeg`, `nlqm24`–`nlqm26`), energy conservation and quadrature equivalence (`nlqm27`–`nlqm28`, including `quadrature28_intervalIntegral`), `b = 0` logarithmic-derivative `y` recovery (eq. `(31)`, `coupledNLQM_b_zero_y_eq_log_deriv`, `solitonY31_properties`, `xSol30_log_deriv_recovery`), exact `sech²` solitonic solutions (`nlqm29`–`nlqm33`) with negative-branch derivatives on `t > 0`, coupled verification, Figure 1 parameter checks (`xSol30_fig1_neg_at_E10`, `xSol32_fig1_at_E10`, `xSol33_fig1_at_E10`), and decay as `t → ±∞`.
- `## Formalization Notes`: Verified discrepancies, Lean counterexamples, and amended statements.
