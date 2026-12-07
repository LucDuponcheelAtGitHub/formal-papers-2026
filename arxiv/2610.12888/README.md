# Numerical Smoothness and Error Analysis for Evolution Equations (`arXiv:2610.12888`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical claims in Tong Sun, *Numerical Smoothness and Error Analysis for Evolution Equations* (`arXiv:2610.12888`), that do not hold as stated under the paper's standing assumptions, together with formalized counterexamples and adjusted formulations.

### 1. Non-Commuting Matrix Exponential in Two-Solution Propagation (`chapter03.tex`, lines 261–263, Eq. (3.7))

- **Compiled statement**: Given two solutions $\mathbf{u}(t)$ and $\mathbf{v}(t)$ of the autonomous system $\mathbf{u}' = \mathbf{f}(\mathbf{u})$ on $[a, t]$, Section 3.3 solves the linear homogeneous variational system
  $$(\mathbf{u}(t) - \mathbf{v}(t))' = A(t)(\mathbf{u}(t) - \mathbf{v}(t)), \qquad A(t) := \int_0^1 \mathbf{f}'\bigl(\theta \mathbf{u}(t) + (1 - \theta)\mathbf{v}(t)\bigr)\,d\theta,$$
  by writing
  $$\mathbf{u}(t) - \mathbf{v}(t) = \exp\!\Bigl(\int_a^t \int_0^1 \mathbf{f}'\bigl(\theta \mathbf{u}(\chi) + (1 - \theta)\mathbf{v}(\chi)\bigr)\,d\theta\,d\chi\Bigr)[\mathbf{u}(a) - \mathbf{v}(a)].$$
- **Mathematical issue**: In dimension $d \ge 2$, the matrix exponential of the integrated generator $\exp(\int_a^t A(\chi)\,d\chi)$ equals the fundamental solution operator (left Dyson / Peano–Baker propagator $\Phi(t, a)$ satisfying $\partial_t \Phi(t, a) = A(t)\Phi(t, a)$ and $\Phi(a, a) = I$) when $A(\chi)$ commutes pairwise across times, but fails in general when $A(\chi_1)$ and $A(\chi_2)$ do not commute.
- **Formalized counterexamples**:
  - `Papers.arxiv_2610_12888.propag_matrix_exp_ne_sub_actual_sol` (`Papers/arxiv-2610.12888/VariationalPropagation.lean`): constructs the $C^\infty$ autonomous vector field $\mathbf{f}(w_0, w_1) = (1, 3w_0^2 + w_1)$ on $\mathbb{R}^2$ and two exact global solutions $\mathbf{u}(t) = (t, -3t^2 - 6t - 6)$ and $\mathbf{v}(t) = (t + 1, -3(t + 1)^2 - 6(t + 1) - 6)$. Over $[0, 1]$, $B := \int_0^1 A(\chi)\,d\chi = \bigl(\begin{smallmatrix} 0 & 0 \\ 6 & 1 \end{smallmatrix}\bigr)$ satisfies $B^2 = B$, so $\exp(B) = I + (e - 1)B$ and $(\exp(B)(\mathbf{u}(0) - \mathbf{v}(0)))_1 = 3e + 6 \ne 15 = (\mathbf{u}(1) - \mathbf{v}(1))_1$.
  - `Papers.arxiv_2610_12888.vdp_jacobian_noncommuting` and `Papers.arxiv_2610_12888.vdp_propag_matrix_exp_ne_linearPropagator` (`Papers/arxiv-2610.12888/VanDerPolPropagation.lean`): show that for the Van der Pol system with any $\mu \ne 0$, the Jacobians do not commute across phase-space points and $\exp(\int_0^t A(\chi)\,d\chi) \ne \Phi(t, 0)$ along $\mathbf{u}(t) = \mathbf{v}(t) = (t + 1, 0)$.
- **Formalization**:
  - `Papers.arxiv_2610_12888.sub_eq_linearPropagator_mulVec` (`Papers/arxiv-2610.12888/VariationalPropagation.lean`) proves the exact two-solution relation $\mathbf{u}(t) - \mathbf{v}(t) = \Phi(t, a)(\mathbf{u}(a) - \mathbf{v}(a))$ via the time-ordered propagator `TauCeti.linearPropagator (avgJacobian f u v) t a`.
  - `Papers.arxiv_2610_12888.linearPropagator_eq_exp_integral_of_commute` proves that $\Phi(t, a) = \exp(\int_a^t A(\chi)\,d\chi)$ holds whenever $\forall s_1 s_2, \mathrm{Commute}\,(A(s_1))\,(A(s_2))$ (in particular in dimension $1$ or for autonomous linear systems).

### 2. Commutator Remainder in the Error Propagation Matrix `P_n` (`chapter03.tex`, lines 298–312, Eq. (3.8))

- **Compiled statement**: Setting $M = \tau A_0 + \frac{\tau^2}{2} A_1 + \frac{\tau^3}{6} A_2$ where $A_0 = \mathbf{f}'$, $A_1 = \mathbf{f}''\mathbf{f}$, and $A_2 = \mathbf{f}'''(\mathbf{f}, \mathbf{f}) + \mathbf{f}''\mathbf{f}'\mathbf{f}$ at $\mathbf{u}_N(t_n)$, Section 3.3 writes the propagator in Eq. (3.7) as $e^{M + \mathcal{O}(\tau^4)}$ and expands $e^M = P_n + \mathcal{O}(\tau^4)$ with $P_n = I + M + \frac{1}{2}M^2 + \frac{1}{6}M^3$ to obtain $\mathbf{u}(t_{n+1}) - \tilde{\mathbf{u}}(t_{n+1}) = (P_n + \mathcal{O}(\tau^4))[\mathbf{u}(t_n) - \mathbf{u}_N(t_n)]$.
- **Mathematical issue**: Expanding $\frac{1}{2} M^2$ gives $\frac{\tau^2}{2} A_0^2 + \frac{\tau^3}{4}(A_0 A_1 + A_1 A_0) + \frac{\tau^4}{8} A_1^2 + \mathcal{O}(\tau^5)$, whereas the second-order Dyson/Picard iterate of $A(s) = A_0 + s A_1 + \frac{1}{2} s^2 A_2$ on $[0, \tau]$ is $\frac{\tau^2}{2} A_0^2 + \frac{\tau^3}{6} A_0 A_1 + \frac{\tau^3}{3} A_1 A_0 + \frac{\tau^4}{8} A_1^2 + \mathcal{O}(\tau^5)$. Consequently, $P_n$ differs from the exact propagator by the $\mathcal{O}(\tau^3)$ commutator $\frac{\tau^3}{12}(A_1 A_0 - A_0 A_1)$ in operator norm (which vanishes if and only if $A_0$ and $A_1$ commute). Because $\mathbf{u}(t_n) - \mathbf{u}_N(t_n) = \mathcal{O}(\tau^3)$, multiplying this $\mathcal{O}(\tau^3)$ operator discrepancy against $\mathbf{e}_n$ still yields an $\mathcal{O}(\tau^6)$ vector remainder, so the downstream short-time error analysis in Section 3.4 remains valid.
- **Formalized verification & repair**:
  - `Papers.arxiv_2610_12888.vdp_pnPropag_commutator_obstruction` (`Papers/arxiv-2610.12888/VariationalPropagation.lean`) proves the exact algebraic identity isolating the $\frac{\tau^3}{12}(A_1 A_0 - A_0 A_1)$ commutator difference.
  - `Papers.arxiv_2610_12888.norm_vdp_pnPropag_commutator_mulVec_le` proves that acting on an initial error $\mathbf{e}_0$ with $\|\mathbf{e}_0\| \le C |\tau|^3$ produces an $\mathcal{O}(|\tau|^6)$ remainder, feeding directly into the short-time global error bound `norm_globalError_le_cube`.

## Source & Attribution

- **Title**: *Numerical Smoothness and Error Analysis for Evolution Equations*
- **Author(s)**: Tong Sun
- **Copyright**: Copyright © 2026 Tong Sun (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.12888v1 (`arXiv:2610.12888v1`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all compiled mathematical definitions, lemmas, propositions, theorems,
and corollaries across Chapters 1–3 and the PDE error-splitting construction in Chapter 4 of
Tong Sun's lecture notes (`numericalSmoothness.tex`, lines 1–204,
including `chapter01.tex`, `chapter02.tex`, and `chapter03.tex`). All theorems are proved with
zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Chapter 4 (`numericalSmoothness.tex`, lines 64–140) consists of historical survey remarks and
open research directions, except for the three-part PDE error splitting (`lines 84–110`), which
is formalized in `Papers.arxiv_2610_12888.ErrorSplitting`. Illustrative numerical trajectory
plots in Chapters 1 and 3 are experimental figures rather than formal mathematical claims.

## Module Map

| Module | Source Location | Contents |
|:--- |:--- |:--- |
| `Papers/arxiv-2610.12888.lean` | Root export | Re-exports all 10 paper modules under `Papers.arxiv_2610_12888`. |
| `Papers/arxiv-2610.12888/ErrorSplitting.lean` | `chapter01.tex` (§§1.1–1.2), `numericalSmoothness.tex` (ll. 82–112) | Splitting 1 (`hat`, discrete Gronwall bounds across all `β` regimes), Splitting 2 (`tilde`, `ICtilde`), three-part PDE splitting, model decay `w' = λ w`, and stiff ODE `u' = 18(cos t - u)`. |
| `Papers/arxiv-2610.12888/TemporalSmoothness.lean` | `chapter02.tex` (§2.1, ll. 9–118) | Successive derivative recurrence `(B)`, temporal smoothness indicator `T^k`, integrating-factor formula, non-stiff growth bound, and linear stiff ODE weighted-average bound. |
| `Papers/arxiv-2610.12888/QuadraticForms.lean` | `chapter02.tex` (§§2.2–2.3, ll. 123–260, 285–292) | Piecewise polynomials on uniform grids, spatial smoothness indicator `S^p = (ℳ, 𝒟)`, positive-definite jump quadratic form `Q(D)`, central-cell jump bound, and `L¹`/`L²` coercivity scaling. |
| `Papers/arxiv-2610.12888/DualTaylorInterp.lean` | `chapter02.tex` (§2.3, ll. 213–284) | Dual midpoint partition, piecewise degree-`≤ p` Taylor interpolant `u^I`, and `L²`, `L¹`, `L^∞` interpolation bounds. |
| `Papers/arxiv-2610.12888/NecessityOfSmoothness.lean` | `chapter02.tex` (§2.3, ll. 285–369) | Necessity theorems `T2`, `T1`, `Tinfinity`, quadratic-form entrywise equivalence, and numerical `H^{p+1}`/`W^{p+1}_1`/`W^{p+1}_∞` smoothness corollaries. |
| `Papers/arxiv-2610.12888/SimultaneousApprox.lean` | `chapter02.tex` (§2.4, ll. 404–485) | Uniform coercivity of `Q_η` on `[0, 1] × S^p` and the simultaneous derivative approximation theorem on `[0, h]`. |
| `Papers/arxiv-2610.12888/AutonomousJetTensors.lean` | `chapter03.tex` (§3.1, ll. 61–122) | Symmetric multilinear Fréchet derivative tensors, Schwarz symmetry, coordinate contraction formula, and high-order autonomous ODE jet formulas. |
| `Papers/arxiv-2610.12888/RungeKuttaLocalError.lean` | `chapter03.tex` (§3.2, ll. 29–36, 125–236) | Classical 3-stage Kutta RK3 Butcher tableau, stage Taylor expansions, order-4 elementary differentials, and `O(|τ|^5)` local truncation error bound. |
| `Papers/arxiv-2610.12888/VariationalPropagation.lean` | `chapter03.tex` (§§3.3–3.4, ll. 242–375) | Line-averaged Jacobian, exact two-solution Dyson propagator, counterexamples/repairs for Eq. (3.7) and Eq. (3.8), discrete Duhamel error bound, and tangential/transverse frame. |
| `Papers/arxiv-2610.12888/VanDerPolPropagation.lean` | `chapter03.tex` (ll. 5–28, 46–56, 256–263, §3.5 ll. 381–457) | Second-order and first-order Van der Pol system, three upper-half phase regions, non-commuting Van der Pol Jacobian counterexample, Floquet unit multiplier, Liouville contraction factor, and weak-nonlinearity `-μ` integral. |

### Reusable `PaperLib` Module

- `PaperLib/Analysis/Sobolev/IntervalTaylor.lean`: Higher-order 1D interval Sobolev `C^k([a, b])` representatives, degree-`k` Taylor polynomials, and `L¹`, `L²`, `L^∞` remainder estimates on subintervals `[c, d] ⊆ [a, b]`.

See `## Formalization Notes` for formalization notes identified in the source preprint together with formal counterexamples and repairs.
