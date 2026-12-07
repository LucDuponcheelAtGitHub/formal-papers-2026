# `arxiv-2605.22019` — Stability Analysis of Pantograph Delay Differential Equations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, standard Lean axioms `propext`, `Classical.choice`, `Quot.sound`) formalization of:

> Sachin Bhalekar, *Stability Analysis of Pantograph Delay Differential Equations* (`arXiv:2605.22019`, staged source `main.tex`).

All declarations live in `namespace Pantograph` without custom axioms, `sorry`, or external theorem assumptions.

## Formalization Notes

Source checked: Sachin Bhalekar, *Stability Analysis of Pantograph Delay Differential Equations* (`arXiv:2605.22019`, staged source `main.tex`).

### Discrepancy 1: Absence of a Delay-Dependent Stability Band in Region 2 (`b < a < 0`) and in Theorem `\label{mgstab}`

1. **Source locations and verbatim quotes (`main.tex`, `arXiv:2605.22019`)**:
   - Section 2.5.2, Region 2 (`lines 308–309`, Table `\label{tab1}`, Figure `\label{f09}`):
     > **Region 2:** We consider $b<0$ and $b<a<-b$. We observe that, for each $a<0$, there exists $b_*<a$ such that, when $b\in(b_*, a)$, the system is stable for larger values of $q\in(0,1)$ (see Figure `\ref{f09}`) and unstable for smaller values of $q$ (see Figure `\ref{f10}`).
   - Section 3, Theorem 3.1 (`\label{mgstab}`, `lines 414–429`) and Section 3.1 (`lines 458–468`, Figure `\label{f15}`):
     > For system `(\ref{mg})`, the relevant bifurcation values of the parameter $\alpha$ are
     > $\alpha_1^*=\frac{\beta c}{c-2}$ and $\alpha_2^*=\frac{\beta^2 c}{b_*+\beta(c-1)}$,
     > where $b_*$ is the threshold value described in Table `\ref{tab1}`.
     > The nonzero equilibria $x_2^*$ satisfy the following stability classification:
     > - they are asymptotically stable for all $q\in(0, 1)$ if $\beta<\alpha<\alpha_1^*$;
     > - they are delay-dependent stable if $\alpha_1^*<\alpha<\alpha_2^*$;
     > - they are unstable for all $q\in(0, 1)$ if $\alpha>\alpha_2^*$.

2. **Mathematical explanation**:
   - For the scalar pantograph equation $\dot{x}(t) = a x(t) + b x(qt)$ with $a < 0$, $b < a$, and $0 < q < 1$, a short-time trajectory with $x(0) = 1$ decays initially at an exponential rate governed by $a + b < 0$, before polynomial-rate growth $t^{\kappa}$ ($\kappa = \log|b/a| / (-\log q) > 0$) dominates at larger times. Consequently, finite-horizon numerical plots can appear small near zero even though the exact solution is unbounded on $[0, \infty)$.
   - By analytic continuation of the Laplace transform $\hat{x}(s) = \int_0^\infty e^{-st} x(t)\,dt$ and its $q$-difference functional equation $(s - a)\hat{x}(s) = 1 + (b/q)\hat{x}(s/q)$, no solution with $x(0) = 1$ can remain bounded on $[0, \infty)$ when $a < 0$ and $b < a$: for every $q \in (0, 1)$, the zero solution of `\label{peq}` is unstable (`Pantograph.pantograph_unstable_of_lt_neg`).
   - In particular, at $(a, b, q) = (-3, -3.5, 0.9)$ from Figure `\label{f09}` (where Table `\label{tab1}` lists $b_* = -4.1$, so $b \in (b_*, a)$), and at the linearized $q$-Mackey--Glass parameters $\beta = 1$, $c = 10$, $\alpha = 1.28 \in (\alpha_1^*, \alpha_2^*) = (1.25, 25/19)$, $q = 0.7$ from Section 3.1 / Figure `\label{f15}` (which linearize to $a = -1$, $b = -1.1875 \in (-1.4, -1)$), the linear pantograph equation is unstable.

3. **Compiling Lean counterexamples (`Papers/arxiv_2605_22019/LaplaceInstability.lean`, `Papers/arxiv_2605_22019/MackeyGlass.lean`)**:
   - `Pantograph.not_isLyapunovStable_negThree_negSevenHalves_nineTenths`: proves `IsUnstable (-3) (-7 / 2) (9 / 10)` at the parameters of Figure `\label{f09}` and Table `\label{tab1}`.
   - `Pantograph.not_isLyapunovStable_negOne_negSevenFifths_nineteenTwentieths`: proves `IsUnstable (-1) (-7 / 5) (19 / 20)` at the Table `\label{tab1}` entry $(a, b_*) = (-1, -1.4)$.
   - `Pantograph.not_isLyapunovStable_mg_linearized_alpha_1_28_q_0_7`: proves `IsUnstable (-1) (mackeyGlassLinB (32 / 25) 1 10) (7 / 10)` at the Section 3.1 / Figure `\label{f15}` parameters $\alpha = 1.28$, $\beta = 1$, $c = 10$, $q = 0.7$.

4. **Sharp amended theorems (`Papers/arxiv_2605_22019/LaplaceInstability.lean`, `Papers/arxiv_2605_22019/MackeyGlass.lean`)**:
   - `Pantograph.pantograph_unstable_of_lt_neg`: for all $a < 0$, $b < a$, and $0 < q < 1$, `IsUnstable a b q`.
   - `Pantograph.mackeyGlass_eqPos_asympStable`: for $0 < \beta < \alpha < \alpha_1^*(\beta, c)$, $c > 2$, and $0 < q < 1$, the positive equilibrium $x_2^*$ of the nonlinear $q$-Mackey--Glass equation `\label{mg}` is locally asymptotically stable (`IsMGAsympStable α β c q (mackeyGlassEqPos α β c)`).
   - `Pantograph.mackeyGlass_linearized_eqPos_unstable`: for $0 < \beta$, $c > 2$, $\alpha > \alpha_1^*(\beta, c)$, and $0 < q < 1$, the linearized pantograph equation at $x_2^*$ is unstable for all $q \in (0, 1)$.

---

### Discrepancy 2: Missing Denominator Positivity Guard in $\alpha_2^*$

1. **Source location and verbatim quote (`main.tex`, `arXiv:2605.22019`)**:
   - Section 3, Theorem 3.1 (`\label{mgstab}`, `lines 414–429`) and Proof (`lines 446–453`):
     > $\alpha_2^*=\frac{\beta^2 c}{b_*+\beta(c-1)}$, where $b_*$ is the threshold value described in Table `\ref{tab1}`.
     > ... The second bifurcation value is obtained by solving $b=b_*$, namely,
     > $\frac{(\beta-\alpha)\beta c}{\alpha}+\beta=b_*$.
     > This gives the second bifurcation value of the parameter $\alpha$ as $\alpha_2^*=\frac{\beta^2 c}{b_*+\beta(c-1)}$.

2. **Mathematical explanation**:
   - Under the standing assumptions $\alpha > \beta > 0$ and $c > 2$ (`line 403`), the linearized delayed coefficient $b(\alpha) = \frac{(\beta - \alpha)\beta c}{\alpha} + \beta$ decreases from $0$ toward $-\beta(c - 1)$ as $\alpha \to \infty$. Thus $b(\alpha) = b_*$ has a positive solution $\alpha_2^* > \beta$ only when $b_* + \beta(c - 1) > 0$.
   - When $c > 2$ is sufficiently close to $2$, $b_* + \beta(c - 1)$ can be zero or negative: taking $\beta = 1$, $b_* = -1.4$ (the Table `\label{tab1}` entry for $a = -\beta = -1$), and $c = 2.2 > 2$ gives $b_* + \beta(c - 1) = -0.2 < 0$, so $\alpha_2^* = -11 < \beta < \alpha_1^* = 11$ (and at $c = 2.4$ the denominator vanishes). Without the guard $b_* + \beta(c - 1) > 0$, the condition $\alpha > \alpha_2^*$ holds throughout the asymptotically stable region $\beta < \alpha < \alpha_1^*$.

3. **Compiling Lean counterexample (`Papers/arxiv_2605_22019/MackeyGlass.lean`)**:
   - `Pantograph.alpha2Star_lt_beta_at_c_2_2`: proves `alpha2Star 1 (11 / 5) (-7 / 5) < 1` (specifically $\alpha_2^*(1, 2.2, -1.4) = -11 < 1 = \beta$).

4. **Sharp repaired algebraic equivalences (`Papers/arxiv_2605_22019/MackeyGlass.lean`)**:
   - `Pantograph.mackeyGlassLinB_eq_iff_of_guard`: for $\alpha > 0$ and $b_* + \beta(c - 1) > 0$, `mackeyGlassLinB α β c = b_* ↔ α = alpha2Star β c b_*`.
   - `Pantograph.mackeyGlassLinB_lt_iff_of_guard`: for $\alpha > 0$ and $b_* + \beta(c - 1) > 0$, `mackeyGlassLinB α β c < b_* ↔ alpha2Star β c b_* < α`.

## Source & Attribution

- **Title**: *Stability Analysis of Pantograph Delay Differential Equations*
- **Author(s)**: Sachin Bhalekar
- **Copyright**: Copyright © 2026 Sachin Bhalekar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.22019 (`arXiv:2605.22019v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Results

- **Linear pantograph equation**: Formalizes forward and global solutions of $\dot{x}(t) = a x(t) + b x(qt)$ ($0 < q < 1$), convergence and differentiability of the exact power series $x(t) = x(0) \sum_{n=0}^{\infty} \frac{t^n}{n!} \prod_{j=0}^{n-1}(a + b q^j)$, uniqueness on $[0, \infty)$ for $0 \le q \le 1$, exponential ansatz failure when $b \ne 0$ and $a + b \ne 0$, and canonical Lyapunov stability, asymptotic stability, and instability predicates.
- **Elementary instability & Lyapunov--Krasovskii stability**: Proves all three theorems faithfully and additionally resolves the paper's Region 1 open conjecture ($a < 0$, $a < b < -a$, $0 < q < 1$ implies asymptotic stability for every $q$) via maximum-principle trapping and an integrating-factor contraction iteration, alongside critical boundary stability at $b = -a$.
- **Lyapunov--Chetaev & Region 2 Laplace instability (`\label{CheTh}`, Section 2.5.2)**: Verifies the local Lyapunov--Chetaev derivative at $t = 0$, gives an unconditional proof of instability whenever $a + b > 0$, and proves instability across all $q \in (0, 1)$ in both halves of Region 2 ($a < 0, b < a$ via analytic continuation of the Laplace transform, and $a > 0, b < -a$).
- **Proportional-delay Mackey--Glass system**: Proves global Picard existence of nonnegative solutions on $[0, \infty)$, equilibrium identities for $x_1^* = 0$ and $x_2^* = ((\alpha - \beta)/\beta)^{1/c}$ (plus $-x_2^*$ for even integer $c = 2k$), nonlinear instability of $x_1^* = 0$, local nonlinear asymptotic stability of $x_2^*$ for $\beta < \alpha < \alpha_1^* = \beta c / (c - 2)$, linearized instability of $x_2^*$ for all $\alpha > \alpha_1^*$, and the guarded equivalence for $\alpha_2^*$. Discrepancies in the empirical delay-dependent region (`Table \ref{tab1}`, `Figure \ref{f09}`, and `\label{mgstab}`) are detailed in `## Formalization Notes`.
- **Predictor-corrector method (Appendix, `\label{1}`–`\label{11}`)**: Formalizes uniform grids, delayed linear interpolation, the implicit decoupling horizon $k = \lfloor 1/(1 - q) \rfloor$, explicit small-step recurrences ($n = 1, 2, 3$), and a quantitative $O(h)$ global convergence theorem on $[0, T]$.
- **Unformalized empirical plots**: Numerical trajectory figures, chaotic attractor visualizations, and empirical regression fits in Sections 2.5 and 3.1 are computational observations rather than mathematical theorems and are not formalized (though representative exact rational parameter checks are verified).

## Module Architecture

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2605_22019.lean` | Pure re-export umbrella for all six leaf modules. |
| `PantographEquation.lean` | Solution predicates `\label{peq}`, power series `\label{ssol}`, uniqueness on $[0, \infty)$, exponential obstruction, and stability predicates. |
| `ElementaryInstability.lean` | Series comparison instability criteria and monotone divergence witnesses. |
| `LyapunovKrasovskii.lean` | Lyapunov--Krasovskii functional and matrix theorem, unconditional Region 1 asymptotic stability, and critical boundary $b = -a$. |
| `LaplaceInstability.lean` | Lyapunov--Chetaev theorem, full Region 2 Laplace-transform instability, and Table `\label{tab1}` / Fig. `\label{f09}` counterexamples. |
| `MackeyGlass.lean` | Nonlinear $q$-Mackey--Glass equation, global Picard existence, nonlinear stability/instability of equilibria, sharp `\label{mgstab}` repair, and Section 3.1 benchmarks. |
| `PredictorCorrector.lean` | Trapezoidal predictor-corrector method (`\label{1}`–`\label{11}`), decoupling threshold $k = \lfloor 1/(1 - q) \rfloor$, small-step formulas, and $O(h)$ convergence. |

## Source Correspondence

| Source item (`main.tex`) | Lean declaration(s) (`Pantograph.*`) | Notes |
|:--- |:--- |:--- |
| Section 1, `\label{peq}` (lines 72–75) | `IsPantographSol`, `IsGlobalPantographSol`, `IsLyapunovStable`, `IsAsympStable`, `IsUnstable` | Pantograph equation on $[0, \infty)$ and $\mathbb{R}$, linearity, and stability predicates. |
| Section 1, `\label{ssol}` (lines 76–79) | `pantographProd`, `pantographCoeff`, `pantographSeries`, `hasDerivAt_pantographSeries`, `eqOn_pantographSeries_of_isPantographSol` | Entire power-series solution and global uniqueness on $[0, \infty)$. |
| Section 2.1 (lines 97–103) | `isPantographSol_exp_iff` | Exact characterization showing $e^{\lambda t}$ solves `\label{peq}` only when $b = 0$ or $a + b = 0$. |
| Section 2.2, Theorem `\label{thm1}` (lines 107–123) | `pow_lt_pantographProd_of_pos_pos`, `exp_lt_pantographSeries_of_pos_pos`, `pantograph_unstable_of_pos_pos` | Instability for $a > 0$, $b > 0$, $q \in (0, 1)$. |
| Section 2.2, Theorem `\label{thm2}` (lines 125–138) | `add_pow_lt_pantographProd_of_neg`, `exp_lt_pantographSeries_of_add_pos_of_neg`, `pantograph_unstable_of_add_pos_of_neg` | Instability for $a > -b > 0$, $q \in (0, 1)$. |
| Section 2.3, Theorem `\label{LyTh}` (lines 143–221) | `lyapunovKrasovskii`, `lyapunovMatrix`, `hasDerivWithinAt_lyapunovKrasovskii`, `lyapunovMatrix_neg_def`, `pantograph_asympStable_of_lyapunovKrasovskii` | Asymptotic stability for $a < 0$, $a < b < -a$, $b^2/a^2 < q < 1$. |
| Section 2.3 Note, Section 2.5.2 Region 1, Section 4 (lines 223, 306, 544) | `abs_le_initial_of_abs_lt_neg`, `pantograph_asympStable_of_abs_lt_neg`, `pantographSeries_neg_self`, `isLyapunovStable_neg_self`, `not_isAsympStable_neg_self` | Proves the paper's Region 1 conjecture for all $q \in (0, 1)$ and characterizes $b = -a$. |
| Section 2.4, Theorem `\label{CheTh}` (lines 228–244) | `lyapunovChetaev`, `hasDerivWithinAt_lyapunovChetaev_zero`, `pantograph_unstable_of_add_pos` | Local derivative at $t = 0$ and unconditional proof of instability for $a + b > 0$. |
| Section 2.5.1, Figs. `\label{f01}`–`\label{f08}` (lines 255–326) | `unstable_fig1_witness`, `unstable_fig2_witness`, `pantographSeries_negFour_five_fourFifths`, `unstable_fig03_witness`–`unstable_fig05_witness`, `asympStable_fig6_witness`–`asympStable_fig8_witness` | Exact rational trajectory and stability verifications. |
| Section 2.5.2 Region 2, Table `\label{tab1}`, Figs. `\label{f09}`, `\label{f12}` (lines 308–377) | `pantograph_unstable_of_lt_neg`, `pantograph_unstable_of_pos_of_lt_neg`, `not_isLyapunovStable_negThree_negSevenHalves_nineTenths`, `not_isLyapunovStable_negOne_negSevenFifths_nineteenTwentieths`, `unstable_fig12_witness` | Complete Region 2 instability and counterexamples to empirical delay-dependent stability (`## Formalization Notes`). |
| Section 3, `\label{mg}` & equilibria (lines 399–412) | `mackeyGlassGain`, `mackeyGlassRHS`, `IsMackeyGlassSol`, `IsMackeyGlassEvenSol`, `exists_isMackeyGlassSol`, `mackeyGlassEqPos`, `isMGEquilibrium_zero`, `isMGEquilibrium_eqPos`, `mackeyGlass_linearized_zero_unstable`, `mackeyGlass_zero_unstable` | Nonlinear $q$-Mackey--Glass system, global Picard existence, equilibria, and nonlinear instability of $0$. |
| Section 3, Theorem `\label{mgstab}` & Section 3.1 (lines 414–471) | `mackeyGlassLinB`, `alpha1Star`, `alpha2Star`, `mackeyGlass_eqPos_asympStable`, `mackeyGlass_linearized_eqPos_unstable`, `mackeyGlassLinB_lt_iff_of_guard`, `alpha1Star_one_ten`, `alpha2Star_one_ten`, `mackeyGlass_eqPos_asympStable_alpha_1_24`, `not_isLyapunovStable_mg_linearized_alpha_1_28_q_0_7`, `alpha2Star_lt_beta_at_c_2_2` | Sharp stability and instability classification, Section 3.1 benchmarks, and `\label{mgstab}` counterexamples (`## Formalization Notes`). |
| Appendix, `\label{1}`–`\label{11}` (lines 550–781) | `gridTime`, `delayIndex`, `delayFrac`, `delayInterp`, `pcImplicitHorizon`, `delayIndex_succ_le_pred_iff`, `pcState`, `pcSol`, `pcDelay`, `pcPred`, `pcDelayPred`, `pcSol_succ_of_le_horizon`, `pcSol_succ_of_gt_horizon`, `pcSol_error_le`, `pcSol_converges_of_lipschitz` | Delayed interpolation, $k = \lfloor 1/(1 - q) \rfloor$ decoupling threshold, small-step formulas, and $O(h)$ global convergence. |
