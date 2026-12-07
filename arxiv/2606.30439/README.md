# Formalization of *On a Generalized Compartment Model for Ethanol Metabolism in the Human Body*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source file: `HoangMT_July2026_Updated.tex` (`arXiv:2606.30439v2`).

### 1. Missing `f'(0) > 0` Condition in Section 3, Theorem 3.2

- **Location**: Section 3, Theorem 3.2 (lines 487–542), specifically lines 530 and 541 (and the algebraic display constant on lines 533 and 629).
- **Note**: The standing hypotheses of Section 3 are Property **(P)** ($f$ continuous and nonnegative on $[0, \infty)$ with $f(x) = 0 \iff x = 0$) and Property **(P\*)** ($f'(0)$ exists), together with the step-size bound Eq. (3.3). These hypotheses imply $f'(0) \ge 0$, but not $f'(0) > 0$; in particular, the fourth numerical benchmark rate $f_4(C) = \alpha C^2 / (1 + \beta C^3)$ in Table 1, Set 4 (line 709) satisfies both **(P)** and **(P\*)** with $f_4'(0) = 0$. When $f'(0) = 0$:
  1. Line 530 asserts $1 - \mathrm{Tr}(J_1) + \det(J_1) = b f'(0) (\Delta t)^2 > 0$, whereas the expression equals $0$.
  2. The matrix $J(E^*)$ has eigenvalue $\lambda = 1$ with eigenvector $(0, 1, 1)^\top$, so the spectral radius is not strictly less than $1$ and the linearization theorem (`[Stuart, Theorem 1.3.7]`) cited at line 541 does not apply.
  3. On an unrestricted neighborhood of $(0, 0, 0)$ in $\mathbb{R}^3$, the trivial equilibrium is not Lyapunov stable for $f_4$: arbitrarily small initial data $(0, -\varepsilon, -\varepsilon)$ with $\varepsilon > 0$ cannot remain in the ball of radius $1/2$ around the origin.
  4. Separately, the algebraic expansion of $1 + \mathrm{Tr}(J_1) + \det(J_1)$ on line 533 (and analogously for $P^*$ on line 629) prints a leading constant `1` in place of `4`; the exact identity is $1 + \mathrm{Tr}(J_1) + \det(J_1) = 4 - 4 b \Delta t - 2 f'(0) \Delta t + b f'(0) (\Delta t)^2 = 4(1 - b \Delta t - f'(0) \Delta t) + 2 f'(0) \Delta t + b f'(0) (\Delta t)^2$, which is strictly positive when $f'(0) > 0$.
- **Compiling Lean counterexample** (`Papers/arxiv_2606_30439/Benchmarks.lean`, using Table 1 Set 4 parameters $a = 2/25$, $b = 1/4$, $\alpha = 1/10$, $\beta = 1$, $S_0 = 1$, $\Delta t = 1$):
  - `Papers.arxiv_2606_30439.erratum_tableRate4_hypotheses`: verifies **(P)**, **(P\*)** with $f_4'(0) = 0$, and Eq. (3.3).
  - `Papers.arxiv_2606_30439.erratum_tableRate4_jacobian_not_schur`: proves $1 - \mathrm{Tr}(J_1) + \det(J_1) = 0$, $J \cdot (0, 1, 1)^\top = (0, 1, 1)^\top$, and $\neg J.\mathrm{IsSchurStable}$.
  - `Papers.arxiv_2606_30439.erratum_tableRate4_not_lyapunovStable` and `Papers.arxiv_2606_30439.erratum_tableRate4_not_locallyAsymptoticallyStable`: prove that $(0, 0, 0)$ is neither Lyapunov stable nor locally asymptotically stable in `EuclideanSpace ℝ (Fin 3)`.
- **Sharp amended statements**:
  1. Adding the sharp condition $f'(0) > 0$ restores all strict Jury inequalities, Schur stability of $J(E^*)$, and unrestricted local asymptotic stability in `EuclideanSpace ℝ (Fin 3)` (`Papers.arxiv_2606_30439.discreteEthanolStep_isLocallyAsymptoticallyStable_of_deriv_pos` in `Papers/arxiv_2606_30439/DiscreteStability.lean`).
  2. Without assuming $f'(0) > 0$, local asymptotic stability still holds **relative to the nonnegative orthant** `ODE.nonnegOrthant (Fin 3)` for any $S_0 > 0$, corresponding to Section 3, Theorem 3.5 (`Papers.arxiv_2606_30439.discreteEthanolStep_las_orthant` in `Papers/arxiv_2606_30439/DiscreteLaSalle.lean`, and instantiated on `tableRate4` in `Papers.arxiv_2606_30439.erratum_tableRate4_orthant_las_and_gas`).

### 2. Domain Restriction `[0, S₀]` in Section 3, Remark 3.4

- **Location**: Section 3, Remark 3.4 (lines 640–646).
- **Note**: From the compact-interval extrema $M = \max_{0 \le C \le S_0} g(C)$ (defined in Eq. (3.2)) and $m = \min_{0 \le C \le S_0} g(C)$ (defined in Eq. (3.6)), Remark 3.4 states $m C \le f(C) \le M C$ for all $C \ge 0$, citing the saturating Michaelis–Menten rate $f(C) = c C / (d + C)$ as an example. Because $m$ and $M$ are defined on $[0, S_0]$, the inequality holds for all $C \in [0, S_0]$, whereas for the Michaelis–Menten rate ($c, d > 0$, $S_0 \ge 0$), $m = c / (d + S_0)$ satisfies $f(C) < m C$ strictly for every $C > S_0$.
- **Compiling Lean counterexample** (`Papers/arxiv_2606_30439/DiscretePositivity.lean`):
  - `Papers.arxiv_2606_30439.michaelisMentenRate_lt_mul_quotientRateMin`: proves `michaelisMentenRate c d C < quotientRateMin (michaelisMentenRate c d) (c / d) S₀ * C` for all $c > 0$, $d > 0$, $S_0 \ge 0$, and $C > S_0$.
- **Sharp amended statement**:
  - `Papers.arxiv_2606_30439.mul_quotientRateMin_le_and_le_mul_quotientRateMax` (`Papers/arxiv_2606_30439/DiscretePositivity.lean`): proves `m * C ≤ f C ∧ f C ≤ M * C` for all $C \in [0, S_0]$ (and specialized to Michaelis–Menten in `Papers.arxiv_2606_30439.michaelisMentenRate_linear_sandwich`).

## Source & Attribution

- **Title**: *On a Generalized Compartment Model for Ethanol Metabolism in the Human Body*
- **Author(s)**: Manh Tuan Hoang, Thi Kim Quy Ngo, Benjamin Wacker
- **Copyright**: Copyright © 2026 Manh Tuan Hoang, Thi Kim Quy Ngo, Benjamin Wacker (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.30439 (`arXiv:2606.30439v2`); arXiv math.DS (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization verifies all analytical definitions, lemmas, theorems, remarks, and benchmark parameter checks in Sections 1–4 of `HoangMT_July2026_Updated.tex` (`arXiv:2606.30439v2`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). All declarations are isolated inside `namespace Papers.arxiv_2606_30439` and stated on canonical `Mathlib` and `PaperLib` carriers (`EuclideanSpace ℝ (Fin 3)`, `EuclideanSpace ℝ (Fin 2)`, `ODE.nonnegOrthant`, `ODE.IsGlobalForwardODESol`, `ODE.IsPositivelyInvariant`, `ODE.IsForwardInvariant`, `ODE.IsLyapunovStableOn`, `ODE.IsAsympStableOn`, `Matrix.IsSchurStable`, `Dynamics.IsDiscreteLyapunovStableIn`, `Dynamics.IsDiscreteLocallyAsymptoticallyStable`, and `Dynamics.IsDiscreteGloballyAsymptoticallyStableIn`).

The four-stage Runge–Kutta numerical integration plots in Section 4 are empirical illustrations and are not formally simulated; instead, the exact parameter families, local Lipschitz regularity, closed-form quotient extrema `m` and `M`, step-size admissibility, and theoretical stability guarantees for all Table 1 and Subsection 4.2 parameter sets are formally proved.

Two statement discrepancies in Section 3 (the missing `f'(0) > 0` hypothesis for the Jacobian linearization proof of local asymptotic stability in Theorem 3.2 and the `[0, S₀]` domain restriction for the linear lower bound in Remark 3.4) are documented with compiling counterexamples and sharp amended theorems in `## Formalization Notes`.

## Section-to-Module Mapping

| Source section | Lean module | Main formalized results |
|:--- |:--- |:--- |
| Section 1, Section 3 (Eqs. (3.1)–(3.2) and (3.6)), Table 1 | `Papers/arxiv_2606_30439/Rates.lean` | Property **(P)** (`IsMetabolismRate`), Michaelis–Menten, inhibitory/overload (threshold & monotonicity), Holling types I–IV, Table 1 rates 1–4, continuous quotient rate `quotientRate`, and compact-interval extrema `quotientRateMax` and `quotientRateMin`. |
| Section 1 (Eqs. (1.1), (1.4), (1.5)), Section 2 (Eqs. (2.1)–(2.3)), Section 3 equilibria | `Papers/arxiv_2606_30439/Basic.lean` | State constructors `state3` / `state2`, `totalEthanol`, compact sublevels `ethanolSublevel`, canonical zero-extension `zeroExtRate`, continuous-time fields (`ethanolField`, `wackerEthanolField`, `bloodLiverField`), discrete step `discreteEthanolStep`, dissipation identities, and uniqueness of the trivial equilibrium `(0, 0, 0)`. |
| Section 2: Lemma 2.1, well-posedness, Theorem 2.2 | `Papers/arxiv_2606_30439/ContinuousDynamics.lean` | Exact exponential decay `A(t) = A(0) e^{-at}`, boundary inwardness, sharp local positive and forward invariance of `ODE.nonnegOrthant (Fin 3)` (including `wackerEthanolField`, differentiable rates at `0`, locally Lipschitz rates on a neighborhood of `0`, and `zeroExtRate`), monotonicity of `A(t)` and `A(t) + B(t) + C(t)`, global existence and uniqueness, reduced 2D blood-liver quadratic Lyapunov stability/GAS, and full 3D global asymptotic stability of `(0, 0, 0)` on `ODE.nonnegOrthant (Fin 3)`. |
| Section 3: Lemma 3.1, Remark 3.4 | `Papers/arxiv_2606_30439/DiscretePositivity.lean` | Step-size condition `IsAdmissibleStepSize` (Eq. (3.3)), quotient-rate rewrite (Eq. (3.4)), biological relevance (positivity and monotonicity of `A_n` and `A_n + B_n + C_n`), sublevel invariance, linear sandwich bounds on `[0, S₀]`, and sharpness counterexample for `C > S₀` on `michaelisMentenRate`. |
| Section 3: Theorem 3.2, Theorem 3.3 | `Papers/arxiv_2606_30439/DiscreteStability.lean` | 2×2 Jury/Schur spectral criterion, 3×3 Jacobian and comparison matrix spectrum and Schur stability, repaired unrestricted local asymptotic stability under `f'(0) > 0`, entrywise comparison `x_n ≤ P^n x_0` (Eq. (3.7)), and matrix-comparison global asymptotic stability under `m > 0`. |
| Section 3: Theorem 3.5 | `Papers/arxiv_2606_30439/DiscreteLaSalle.lean` | Discrete-time LaSalle invariance principle on compact invariant sets, discrete Lyapunov function `V(x) = (A + B + C)^2` and variation formula (Eq. (3.8)), global asymptotic stability without `m > 0`, and orthant-relative local asymptotic stability without `f'(0) > 0`. |
| Section 4: Subsections 4.1–4.2, Table 1, Figures 9–12, and Section 3 counterexample | `Papers/arxiv_2606_30439/Benchmarks.lean` | Local Lipschitz regularity, positive invariance, and continuous-time well-posedness/GAS for Table 1 Sets 1–4, closed-form `m`/`M` and discrete LAS/GAS for Subsection 4.2 (`a = 0.08`, `b = 0.25`, `κ₁ = 0.5`, `κ₂ = 1`, `Δt = 1`), and compiling counterexample on `tableRate4` witnessing the `f'(0) = 0` discrepancy in Theorem 3.2. |
| Umbrella re-export | `Papers/arxiv_2606_30439.lean` | Public re-export of all seven modules. |

## Verification

Build and check the formalization with:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2606_30439
```
