# Formalization of arXiv:2605.16594v1

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All notes below refer strictly to the compiled LaTeX text of `arXiv:2605.16594v1` (`main_arxiv.tex`, lines 1–1135). Note that Section 2 resets the equation counter (`\setcounter{equation}{0}`), so Section 1 contains Eq. (1), Section 2 contains Eqs. (1)–(27), Section 3 contains Eqs. (28)–(33), and Section 4 contains Eqs. (34)–(43). Each mathematical statement discrepancy is accompanied in `Papers/arxiv_2605_16594/Benchmarks.lean` (and `CompactScheme.lean` for Section 2 typographical notations) by both a machine-checked counterexample to the literal printed formula on genuine smooth carriers satisfying every standing assumption of the section and a machine-checked proof of the intended statement.

### 1. Omitted Superdiffusive Term ${}_0^C D_t^{\beta(x,t)} u(x,t)$ in Section 4.1.3, Eq. (36)

- **Source location**: `arXiv:2605.16594v1`, Section 4.1.3 (*TFMDWEs*, Eq. (36), `main_arxiv.tex` lines 635–647).
- **Note**: Section 4.1.3 studies the one-dimensional two-term equation with fractional orders $\alpha \in [0, 1]$ and $\beta \in [1, 2]$ (instantiated at $\alpha = 0.5$ and $\beta = 1.5$) and specifies the two-term forcing
  $$
    f(x, t) = \frac{\Gamma(4)}{\Gamma(4 - \alpha(x, t))}\,t^{3 - \alpha(x, t)}\sin(x)
            + \frac{\Gamma(4)}{\Gamma(4 - \beta(x, t))}\,t^{3 - \beta(x, t)}\sin(x)
            + t^3 \sin(x)
  $$
  corresponding to $u(x, t) = t^3 \sin(x)$. However, the displayed differential equation (36) writes only the single-term left-hand side ${}_0^C D_t^{\alpha(x, t)} u(x, t) = \partial_x^2 u(x, t) + f(x, t)$, omitting $+ {}_0^C D_t^{\beta(x, t)} u(x, t)$ (and the homogeneous initial velocity $u_t(x, 0) = 0$ satisfied by $u(x, t) = t^3 \sin(x)$). At $(\alpha, \beta) = (1/2, 3/2)$ and $(x, t) = (\pi/2, 1/2)$, the extra forcing summand $\frac{\Gamma(4)}{\Gamma(5/2)} (1/2)^{3/2} > 0$ makes the literal single-term equation fail for $u(x, t) = t^3 \sin(x)$.
- **Formalization**: `Benchmarks.lean` proves both the negative witness `twoTermBenchmark_not_singleTermEq` on $u(x, t) = t^3 \sin(x)$ at $(\alpha, \beta) = (1/2, 3/2)$, $(x, t) = (\pi/2, 1/2)$ and the repaired two-term identity `twoTermBenchmark_exact` showing ${}_0^C D_t^{\alpha(x, t)} u(x, t) + {}_0^C D_t^{\beta(x, t)} u(x, t) = \partial_x^2 u(x, t) + f(x, t)$ together with $u(x, 0) = u_t(x, 0) = 0$ and $u(0, t) = u(\pi, t) = 0$.

### 2. Spatial Dimension Factor $d$ in the Laplacian Forcing Term of Section 4.5 (*High-dimensional FPDE*)

- **Source location**: `arXiv:2605.16594v1`, Section 4.5 (*High-dimensional FPDE*, Eq. (41) and the unnumbered forcing display on `main_arxiv.tex` lines 810–824).
- **Note**: For the $d$-dimensional product profile $u(\mathbf{x}, t) = t^3 \prod_{i = 1}^d \sin(x_i)$ on $[0, \pi]^d \times [0, 1]$, each second partial derivative satisfies $\partial_{x_i}^2 u(\mathbf{x}, t) = -u(\mathbf{x}, t)$, so the spatial Laplacian is $\sum_{i = 1}^d \partial_{x_i}^2 u(\mathbf{x}, t) = -d\,t^3 \prod_{i = 1}^d \sin(x_i)$. Consequently, satisfying ${}_0^C D_t^{\alpha(t)} u = \sum_{i = 1}^d \partial_{x_i}^2 u + f$ requires the reaction/Laplacian cancellation term $+ d\,t^3 \prod_{i = 1}^d \sin(x_i)$ in $f$, whereas the unnumbered forcing display on lines 821–823 omits the factor $d$ and writes $+ t^3 \prod_{i = 1}^d \sin(x_i)$ (which agrees only when $d = 1$, and differs by $(1 - d) t^3 \prod_{i = 1}^d \sin(x_i) \neq 0$ in the $d = 2$ experiment on interior points such as $\mathbf{x} = (\pi/2, \pi/2)$, $t = 1/2$).
- **Formalization**: `Benchmarks.lean` proves both the $d = 2$ discrepancy witness `highDimBenchmark_printedForcing_ne_at_dim_two` at $\mathbf{x} = (\pi/2, \pi/2)$, $t = 1/2$, $\alpha = 1/2$ and the exact $d$-dimensional solution theorem `highDimBenchmark_exact` with forcing $\frac{\Gamma(4)}{\Gamma(4 - \alpha(t))} t^{3 - \alpha(t)} \prod_{i = 1}^d \sin(x_i) + d\,t^3 \prod_{i = 1}^d \sin(x_i)$ for all $d \ge 1$.

### 3. Continuity at $t = 0$ of the Piecewise Fractional Order $\alpha_{\mathrm{true}}(t)$ in Section 4.6.1

- **Source location**: `arXiv:2605.16594v1`, Section 4.6.1 (*Discontinuous fractional order*, Eq. (43), `main_arxiv.tex` lines 917–926).
- **Note**: Eq. (43) defines $\alpha_{\mathrm{true}}(t) = t$ for $0 \le t < 0.5$, $0.9$ for $0.5 \le t < 1$, and $0$ otherwise (including $t < 0$ and $t \ge 1$). Line 926 remarks that $\alpha_{\mathrm{true}}$ exhibits discontinuities at $t = 0$, $t = 0.5$, and $t = 1$. Because $\lim_{t \to 0^-} 0 = 0 = \lim_{t \to 0^+} t = \alpha_{\mathrm{true}}(0)$, the defined function on $\mathbb{R}$ is in fact continuous at $t = 0$ (where its one-sided derivative has a jump from $0$ to $1$), while having genuine jump discontinuities at $t = 1/2$ (jump $+0.4$) and $t = 1$ (jump $-0.9$).
- **Formalization**: `Benchmarks.lean` formalizes $\alpha_{\mathrm{true}}$ verbatim (`discontinuousAlphaTrue`) and proves `continuousAt_discontinuousAlphaTrue_zero`, `not_continuousAt_discontinuousAlphaTrue_half`, and `not_continuousAt_discontinuousAlphaTrue_one`.

### 4. Remainder Sign in Section 2 Semi-Discrete and Compact Decomposition (Eqs. (16)–(17))

- **Source location**: `arXiv:2605.16594v1`, Section 2.2 (`main_arxiv.tex` lines 258 and 267).
- **Note**: Lemmas 2.1 and 2.2 decompose the Caputo fractional derivatives as ${}_0^C D_t^\alpha v(t_n) = \delta_t^\alpha v^n + R_1[v(t_n)]$ and ${}_0^C D_t^\beta v(t_n) = \Delta_t^\beta v^n - \frac{2 b_{n-1}^{(\beta)}}{\tau^{\beta - 1}} v'(0) + R_2[v(t_n)]$. Substituting these identities into $K_1 \, {}_0^C D_t^\alpha u + K_2 \, {}_0^C D_t^\beta u = \partial_x^2 u + f$ yields the semi-discrete temporal remainder $-\bigl(K_1 R_t^1[u(x_i, t_n)] + K_2 R_t^2[u(x_i, t_n)]\bigr)$ and full compact truncation residual $R_i^n = -K_1 \mathcal{A}_x R_t^1[u(x_i, t_n)] - K_2 \mathcal{A}_x R_t^2[u(x_i, t_n)] + R_x^3[u(x_i, t_n)]$, whereas Eqs. (16)–(17) print $+ K_1 R_t^1 + K_2 R_t^2$.
- **Formalization**: `CompactScheme.lean` proves `twoTermSemiDiscrete_eq` and `twoTermCompact_eq` with the exact remainder signs `twoTermSemiDiscreteResidual` ($-(K_1 R_1 + K_2 R_2)$) and `twoTermCompactResidual`, and `Benchmarks.lean` proves `twoTermSemiDiscrete_printedSign_ne` on $u(x, t) = t^2 \sin(x)$ at $x = \pi/2$, $K_1 = K_2 = 1$, $\alpha = 1/2$, $\beta = 3/2$, $\tau = 1$, $n = 1$, demonstrating that the printed `+` sign violates the collocated semi-discrete identity.

### 5. Initial-Velocity Loss Term for $\beta \in (1, 2)$ in Sections 3–4 vs. Section 2 Eq. (2)

- **Source location**: Section 2 (`main_arxiv.tex` line 161, Eq. (2)) vs. Section 3 prose (`main_arxiv.tex` line 554) and Section 4.1.3 Eq. (36) (`main_arxiv.tex` lines 635–647).
- **Note**: While Section 2 prescribes both $u(x, 0) = \phi_0(x)$ and $u_t(x, 0) = \phi_1(x)$ for $\beta \in (1, 2)$, Section 3 prose mentions only $u(x, 0)$ in $\mathcal{L}_{ic}$.
- **Formalization**: `FPINNDeepONet.lean` preserves `fpinnInitialLoss` / `fpinnPhysicalLoss` / `fpinnTotalLoss` matching Section 3 verbatim (and bridging to `DeepOperator.piDeepONetPhysicalLoss` and `DeepOperator.piDeepONetTotalLoss`), and additionally provides `fpinnInitialVelocityLoss`, `fpinnTwoTermInitialLoss`, `fpinnTwoTermPhysicalLoss`, `fpinnTwoTermTotalLoss`, `fpinnTwoTermDiscretePhysicalLoss`, `fpinnTwoTermDiscreteTotalLoss`, their optimality/error-bound theorems, and `exists_exact_and_perturbed_fpinnTwoTermTotalLoss` penalizing both $u(x, 0) = \phi_0(x)$ and $u_t(x, 0) = \phi_1(x)$.

### 6. Minor Typographical Conventions Handled Quietly in Section 2

In Section 2.2 (`main_arxiv.tex` lines 279, 284, and 300), Section 2 Eq. (20) writes $\varphi_0(x_0), \varphi_1(x_M)$ for the temporal boundary data $\varphi_0(t_n), \varphi_1(t_n)$ (already written as $\varphi_0(t_n), \varphi_1(t_n)$ in Section 2 Eq. (23)), Section 2 Eq. (21) writes $\phi_i^1$ for $\phi_1(x_i)$, and Section 2 Eq. (25) (the $n = 1$ case of Remark 2.3) writes $\phi_i$ for $\phi_1(x_i)$ and $\delta_x^2 u_i^n + \mathcal{A}_x F_i^n$ on the right-hand side for the $n = 1$ level $\delta_x^2 u_i^1 + \mathcal{A}_x F_i^1$. `CompactScheme.lean` uses the mathematically consistent grid evaluations $\varphi_0(t_n)$, $\varphi_1(t_n)$, $\phi_1(x_i)$, and $n = 1$ directly.

## Source & Attribution

- **Title**: *fPINN-DeepONet: A Physics-Informed Operator Learning Framework for Multi-term Time-fractional Mixed Diffusion-wave Equations*
- **Authors**: Binghang Lu, Zhaopeng Hao (printed as `Zhao-peng Hao` in `main_arxiv.tex`), Christian Moya, and Guang Lin
- **Copyright**: Copyright © 2026 Binghang Lu, Zhaopeng Hao (`Zhao-peng Hao`), Christian Moya, and Guang Lin, retained under the source license below.
- **Source**: [https://arxiv.org/abs/2605.16594](https://arxiv.org/abs/2605.16594) (`arXiv:2605.16594v1`, submitted 2026-05-15)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — canonical summary [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) and full legal code [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original preprint is licensed without warranties of any kind pursuant to Section 5 (*Disclaimer of Warranties and Limitation of Liability*) of `CC BY 4.0` ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2605_16594/*.lean`) together with `README.md` constitute an AI-generated formalization adapted from `arXiv:2605.16594v1` that translates the mathematical definitions, discretization schemes, operator-learning architectures, benchmark equations, and proofs into machine-checked Lean 4. No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Mathematical Scope & Verification Summary

This directory formalizes the mathematical content of `arXiv:2605.16594v1` in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms:

1. **Multi-term and two-term time-fractional mixed diffusion-wave equations (Sections 1 & 2)**:
   - Continuous multi-term Caputo time-fractional mixed diffusion-wave operator
     $\sum_{i = 1}^s K_i \, {}_0^C D_t^{\alpha_i} u(\mathbf{x}, t) - \Delta u(\mathbf{x}, t) - f(\mathbf{x}, t)$
     (Section 1, Eq. (1)) on Euclidean spatial domains $\Omega \subseteq \mathbb{R}^d$ (`EuclideanSpace ℝ (Fin d)`) via `mixedCaputoTimeDeriv`, routing subdiffusive orders $\alpha_i < 1$ to `MeasureTheory.caputoDeriv`, integer orders $\alpha_i = 1$ and $\alpha_i = 2$ to classical `deriv` and `iteratedDeriv 2`, and superdiffusive orders $1 < \alpha_i < 2$ to `MeasureTheory.caputoDerivOrder 2`.
   - One-dimensional two-term initial-boundary value problem on $(0, L) \times (0, T]$ with $K_1, K_2 > 0$ and $0 < \alpha < 1 < \beta < 2$ (Section 2, Eqs. (1)–(3)).
   - The Sun–Wu $L_1$ Caputo difference operator $\delta_t^\alpha v^n$ (Lemma 2.1, Section 2 Eqs. (4)–(6)) with explicit positive constant $c_\alpha = \frac{1}{\Gamma(2 - \alpha)} + \frac{1}{8\,\Gamma(1 - \alpha)}$ and $\mathcal{O}(\tau^{2 - \alpha})$ truncation bound, and the modified $L_2$ Caputo difference operator $\Delta_t^\beta v^n$ (Lemma 2.2, Section 2 Eqs. (7)–(9)) with exact first-order $\frac{9 t_n^{2 - \beta}}{\Gamma(3 - \beta)} (\max_{0 \le k \le n - 1} \int_0^1 |v'''(t_k + \theta \tau)|\,\mathrm{d}\theta)\tau$ truncation bound.
   - Fourth-order Numerov spatial averaging $\mathcal{A}_x$ and compact finite-difference scheme (Section 2, Eqs. (15)–(23)), including the combined step-independent $\mathcal{O}(\tau + h^4)$ space-time truncation bound `abs_twoTermCompactResidual_le` directly from $C^6$ smoothness on $[0, L] \times [0, T]$ (and explicit bound version `abs_twoTermCompactResidual_le_of_bounds`, Section 2 Eq. (18)), unique solvability (`∃!`) of the implicit tridiagonal system at every time step $1 \le n \le N$, and exact reduction at the integer limit $(\alpha, \beta) = (1, 2)$ to the classical three-level backward difference scheme (Remark 2.3, Section 2 Eqs. (24)–(27)).

2. **Physics-informed DeepONet (`fPINN-DeepONet`) framework (Section 3)**:
   - Branch-trunk DeepONet operator realizations $G_\theta(u)(y) = \sum_{i = 1}^q b_i(u)\,t_i(y)$ (Section 3) over finite sensor grids (`DeepOperator.DeepONet`, `SensorDeepONet`), smooth query-space differentiability even on discontinuous branch inputs, and discrete $L_1$/$L_2$ Caputo physics residuals.
   - Composite fPINN-DeepONet physical loss $\mathcal{L}_{\mathrm{phy}} = \mathcal{L}_{\mathrm{res}} + \mathcal{L}_{\mathrm{ic}} + \mathcal{L}_{\mathrm{bc}}$, MSE data loss $\mathcal{L}_{\mathrm{data}}$, total loss $\mathcal{L} = \mathcal{L}_{\mathrm{phy}} + \mathcal{L}_{\mathrm{data}}$, and two-term initial-condition losses (`fpinnInitialVelocityLoss`, `fpinnTwoTermInitialLoss`, `fpinnTwoTermPhysicalLoss`, `fpinnTwoTermTotalLoss`, `fpinnTwoTermDiscretePhysicalLoss`, `fpinnTwoTermDiscreteTotalLoss`) incorporating $u_t(x, 0) = \phi_1(x)$, relative discrete $\ell^2$ error $\|\cdot\|_r$, nonnegativity and zero-loss characterization, global optimality of exact solutions, and formal one-epoch step specifications for both the fixed-order (Algorithm 1) and variable-order (Algorithm 2) fPINN-DeepONet training loops.

3. **Analytical benchmark families, inverse identifiability, and noise perturbations (Section 4)**:
   - Exact closed-form solution theorems over the full closed fractional-order ranges $\alpha \in [0, 1]$ and $\beta \in [1, 2]$ and $t \ge 0$ for the fixed- and variable-order FODE $u(t) = t^3$ (Section 4.1.1 Eq. (34) & Section 4.2.1 Eq. (37)), the 1D fixed-, time-variable- ($\alpha(t) = \frac{1}{2}\sin^2 t$), and space-time-variable-order ($\alpha(x, t) = \frac{1}{2}\sin(x)t^2$) FPDEs $u(x, t) = t^3 \sin(x)$ (Section 4.1.2 Eq. (35), Section 4.3 Eq. (38) & Eq. (39), Section 4.4 Eq. (40)), the 1D two-term TFMDWE (Section 4.1.3 Eq. (36)), and the $d$-dimensional variable-order FPDE $u(\mathbf{x}, t) = t^3 \prod_{i = 1}^d \sin(x_i)$ on $[0, \pi]^d \times [0, 1]$ (Section 4.5 Eq. (41)).
   - Strict monotonicity and injectivity of the fractional power-law response $\alpha \mapsto \frac{\Gamma(4)}{\Gamma(4 - \alpha)} t^{3 - \alpha}$ on $[0, 1]$ for $t \in (0, 1]$, establishing unique pointwise identifiability of unknown fractional orders $\alpha(t)$ and $\alpha(x, t)$ in the FODE and FPDE inverse problems across all of $[0, 1]$ (Sections 4.2.2, 4.3.2, 4.4.2 & 4.6.1).
   - Quantitative residual perturbation bounds under additive forcing noise $f = \hat{f} + \eta$ (Section 4.6 Eq. (42)), discontinuous fractional-order analysis on $[0, 1]$ (Section 4.6.1 Eq. (43)), and concrete intended-domain witnesses verifying simultaneous satisfiability of all two-term compact-scheme regularity and positivity hypotheses.
   - **Scope note on empirical plots and training tables**: Numerical training curves, PyTorch SGD/Adam empirical convergence values, and hyperparameter sweep tables in Sections 4–5 are empirical computational observations rather than mathematical theorems; all underlying differential equations, discrete approximations, loss functionals, exact benchmark solutions, and inverse-identifiability properties are formalized.

## Section-to-Module Mapping

| Paper Section (`arXiv:2605.16594v1`) | Lean Module | Principal Contents |
|:--- |:--- |:--- |
| Reused Caputo & Numerov discretizations | `PaperLib.NumericalAnalysis.CaputoDifference.{L1Scheme, L2Scheme, NumerovCompact}` | $L_1$ (`caputoL1Diff`) and modified $L_2$ (`caputoL2Diff`) Caputo difference schemes, truncation bounds, Numerov $\mathcal{A}_x$ Peano identity, and tridiagonal solvability |
| Reused operator-network foundations | `PaperLib.NumericalAnalysis.DeepOperator.{Defs, PhysicsInformed}` | `DeepOperator.DeepONet`, spatiotemporal scalar evaluation, physics-informed DeepONet losses, and relative $\ell^2$ error bridges |
| Section 1 (Eq. (1)) & Section 2 (Eqs. (1)–(27), Lemmas 2.1–2.2, Remark 2.3) | `Papers/arxiv_2605_16594/CompactScheme.lean` | Multi-term TFMDWE operator (`mixedCaputoTimeDeriv`), 1D two-term IBVP, exact space-time truncation decomposition (Section 2 Eqs. (16)–(17)), $\mathcal{O}(\tau + h^4)$ error bound from $C^6$ regularity (Section 2 Eq. (18)), unique compact-scheme solvability (Section 2 Eqs. (21)–(23)), and $(\alpha, \beta) = (1, 2)$ reduction (Remark 2.3, Section 2 Eqs. (24)–(27)) |
| Section 3 (Algorithms 1–2) | `Papers/arxiv_2605_16594/FPINNDeepONet.lean` | Continuous and discrete ($L_1$/$L_2$) fPINN-DeepONet residuals, single-IC and two-term IC (`u` and `u_t`) physical/data/total losses, consistency error between discrete and continuous residuals, and fixed/variable-order operator-learning formulations |
| Section 4 (Sections 4.1–4.6, Eqs. (34)–(43)) & intended-domain non-vacuity | `Papers/arxiv_2605_16594/Benchmarks.lean` | Exact solutions for fixed, variable, two-term, high-dimensional, and discontinuous-order benchmarks on closed $[0, 1]$ and $[1, 2]$, inverse-order identifiability, forcing-noise stability, statement-discrepancy counterexamples (including `twoTermSemiDiscrete_printedSign_ne`), and joint intended-domain witness |
