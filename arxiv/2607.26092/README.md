# On some inequalities for weighted products and ratios of the sine function

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Mahu, Sehba, and Williams (`arXiv:2607.26092v1`).

## Formalization Notes

All citations below refer to the compiled LaTeX source `MSWJuly2026.tex` of Augustine L. Mahu, Benoît F. Sehba, and Cecilia D. Williams, *"On some inequalities for weighted products and ratios of the sine function"*, `arXiv:2607.26092v1`. Each item is accompanied by a compiling Lean 4 counterexample on canonical Mathlib carriers in [Examples.lean](Papers/arxiv_2607_26092/Examples.lean) and a proved amended statement.

### 1. Multi-Function Reverse Hölder Inequality (Lemma 2.2)

- **Source location**: `arXiv:2607.26092v1` (`MSWJuly2026.tex`, Section 2, Lemma 2.2, lines 124–132).
- **Note**: The lemma assumes $p_1, \dots, p_m \in \mathbb{R} \setminus \{0\}$ with $\sum_{i=1}^m 1/p_i = 1$ and states that the reverse Hölder inequality
  $$\int_X \prod_{i=1}^m f_i(x)\,d\mu(x) \ge \prod_{i=1}^m \left(\int_X f_i(x)^{p_i}\,d\mu(x)\right)^{1/p_i}$$
  holds whenever *at least one* $p_i \in (0, 1)$. When $m \ge 3$ and *two* exponents lie in $(0, 1)$ (while the remaining exponents are negative), the inequality reverses direction.
- **Counterexample**: Take $X = \mathrm{Fin}\,2$ equipped with counting measure $\mu$, $m = 3$, exponents $(p_0, p_1, p_2) = (1/2, 1/2, -1/3)$ (which satisfy $p_k \ne 0$, $\sum_{k=0}^2 1/p_k = 2 + 2 - 3 = 1$, and $p_0 \in (0, 1)$), and positive functions $f_0 = (1, 1/100)$, $f_1 = (1/100, 1)$, $f_2 = (1, 1)$. Then
  $$\int_X f_0 f_1 f_2\,d\mu = \frac{1}{100} + \frac{1}{100} = \frac{1}{50} = \frac{1600}{80000} < \frac{14641}{80000} = \left(1 + \frac{1}{10}\right)^2 \left(\frac{1}{10} + 1\right)^2 2^{-3}.$$
  Formalized in `erratum_reverseholder_counterexample` ([Examples.lean](Papers/arxiv_2607_26092/Examples.lean)).
- **Formalized statement**: Require the Hardy–Littlewood–Pólya exponent condition: a *unique* index $i_0 \in s$ with $0 < p_{i_0} < 1$ and $p_i < 0$ for all $i \in s \setminus \{i_0\}$ (alongside $\sum_{i \in s} 1/p_i = 1$ and integrability of $f_i^{p_i}$ and $\prod_{i \in s} f_i$). Proved in `prod_integral_rpow_le_integral_prod` ([Preliminaries.lean](Papers/arxiv_2607_26092/Preliminaries.lean)).

### 2. General Lower Bound for Multi-Numerator Sine Ratios (Theorem 3.2)

- **Source location**: `arXiv:2607.26092v1` (`MSWJuly2026.tex`, Section 3, Theorem 3.2, lines 289–303, and proof lines 321–335).
- **Note**: For $1 \le k < n$, $\alpha_i > 0$ with $A = \sum_{i=1}^k \alpha_i - \sum_{j=k+1}^n \alpha_j > 0$, $x_i \in (0, 1)$, and $M_{E,F} \in (0, 1)$, the theorem states that
  $$\sin^A(\pi M_{E,F}) \le \frac{\prod_{i=1}^k \sin^{\alpha_i}(\pi x_i)}{\prod_{j=k+1}^n \sin^{\alpha_j}(\pi x_j)}.$$
  The proof applies Lemma 2.2 with $p_i = A / \alpha_i > 0$ ($1 \le i \le k$) and $p_j = -A / \alpha_j < 0$ ($k + 1 \le j \le n$). For $k = 1$, $A = \alpha_1 - \sum_{j=2}^n \alpha_j < \alpha_1$ forces $p_1 \in (0, 1)$ and $p_j < 0$ for all $j \ge 2$, so the reverse Hölder hypothesis holds. For $k \ge 2$, however, $A$ can exceed $\alpha_1$ (so no $p_i$ lies in $(0, 1)$) or multiple $\alpha_i$ can exceed $A$ (so multiple $p_i$ lie in $(0, 1)$), and the inequality fails.
- **Counterexample**: Take $n = 3$, $k = 2$, $\alpha = (1, 3, 2)$ (so $A = 1 + 3 - 2 = 2 > 0$), $x = (1/6, 1/2, 1/2)$, and $(E, F) = (\emptyset, \emptyset)$. Then $M_{\emptyset,\emptyset} = (1 \cdot \frac{1}{6} + 3 \cdot \frac{1}{2} - 2 \cdot \frac{1}{2}) / 2 = \frac{1}{3} \in (0, 1)$, giving
  $$\sin^2(\pi / 3) = \frac{3}{4} > \frac{1}{2} = \frac{\sin^1(\pi / 6)\sin^3(\pi / 2)}{\sin^2(\pi / 2)}.$$
  Formalized in `erratum_lower_main_counterexample` ([Examples.lean](Papers/arxiv_2607_26092/Examples.lean)).
- **Amended statements**:
  1. For $k = 1$ ($n \ge 2$), the single-sine lower bound holds unconditionally under the stated hypotheses: `lowerReflectionMean_rpow_le_div_prod_sin_pi` ([ReflectionMethod.lean](Papers/arxiv_2607_26092/ReflectionMethod.lean)).
  2. For general $1 \le k < n$, splitting each denominator weight $\alpha_j$ proportionally across $i \in \{1, \dots, k\}$ as $\alpha_{i,j} = (\alpha_i / S_{\mathrm{num}})\alpha_j$ (where $S_{\mathrm{num}} = \sum_{i=1}^k \alpha_i$) yields a valid $k$-factor product lower bound: `prod_lowerReflectionMean_rpow_le_div_prod_sin_pi` ([ReflectionMethod.lean](Papers/arxiv_2607_26092/ReflectionMethod.lean)).

### 3. Three-Dimensional $(+, +, -)$ Lower Bound Corollary (Corollary 4.7)

- **Source location**: `arXiv:2607.26092v1` (`MSWJuly2026.tex`, Section 4.4.2, Corollary 4.7, lines 608–618).
- **Note**: Specializing Theorem 3.2 to $k = 2$, $n = 3$ with $\beta, \gamma, \delta > 0$, $\alpha = \beta + \gamma - \delta > 0$, and $U_{00}, U_{01}, U_{10}, U_{11} \in (0, 1)$, the corollary asserts
  $$\max\{\sin^\alpha(\pi U_{00}), \sin^\alpha(\pi U_{01}), \sin^\alpha(\pi U_{10}), \sin^\alpha(\pi U_{11})\} \le \frac{\sin^\beta(\pi x)\sin^\gamma(\pi y)}{\sin^\delta(\pi z)}.$$
- **Counterexample**: Take $(\beta, \gamma, \delta) = (1, 3, 2)$ ($\alpha = 2 > 0$) and $(x, y, z) = (1/6, 1/2, 1/2)$. Then $(U_{00}, U_{01}, U_{10}, U_{11}) = (1/3, 1/3, 2/3, 2/3) \in (0, 1)^4$, so the left-hand maximum is $\sin^2(\pi/3) = 3/4$, while the right-hand side is $1/2 < 3/4$. Formalized in `erratum_3d_lower_ppminus_counterexample` ([Examples.lean](Papers/arxiv_2607_26092/Examples.lean)).
- **Amended statements**: Splitting $\delta = \delta_1 + \delta_2$ with $0 < \delta_1 < \beta$ and $0 < \delta_2 < \gamma$ (in particular, the canonical proportional split $\delta_1 = \frac{\beta}{\beta+\gamma}\delta$, $\delta_2 = \frac{\gamma}{\beta+\gamma}\delta$) and multiplying the two resulting two-dimensional lower bounds gives a valid lower bound under $\beta + \gamma > \delta > 0$. Proved in `sin_pi_3d_lowerPPMinus_split_le_div` and `sin_pi_3d_lowerPPMinus_prop_le_div` ([ThreeDimLower.lean](Papers/arxiv_2607_26092/ThreeDimLower.lean)).

### 4. Branch Assignment in the Concrete Two-Dimensional Upper Bound (Proposition 5.1)

- **Source location**: `arXiv:2607.26092v1` (`MSWJuly2026.tex`, Section 5.1, Proposition 5.1, lines 676–690).
- **Note**: For $\beta = x + y$, $\gamma = y$, $U = \frac{(x+y)x + y^2}{x+2y}$, and $V = \frac{(x+y)x + y(1-y)}{x+2y}$, the piecewise formula writes $\min\{\sin^{x+2y}(\pi U), \sin^{x+2y}(\pi V)\} = \sin^{x+2y}(\pi V)$ if $(1-2y)(2x-1) \le 0$ and $\sin^{x+2y}(\pi U)$ if $(1-2y)(2x-1) \ge 0$, reversing the two branches from Corollary 4.2.
- **Counterexample**: At $(x, y) = (3/10, 7/10)$ (Row 1 of the table immediately following Proposition 5.1), we have $(1 - 2y)(2x - 1) = (-2/5)(-2/5) = 4/25 \ge 0$, $U = 79/170$, and $V = 3/10$. Since $0 < 3/10 < 79/170 < 1/2$, $\sin(\pi V) < \sin(\pi U)$, so $\min\{\sin^{17/10}(\pi U), \sin^{17/10}(\pi V)\} = \sin^{17/10}(\pi V) \ne \sin^{17/10}(\pi U)$ (matching the numerical table entry $0.697 < 0.990$). Formalized in `erratum_2d_upper_concrete_counterexample` ([Examples.lean](Papers/arxiv_2607_26092/Examples.lean)).
- **Formalized statement**: Swap $U$ and $V$ in the two branches so that the minimum equals $\sin^{x+2y}(\pi U)$ when $(1-2y)(2x-1) \le 0$ and $\sin^{x+2y}(\pi V)$ when $(1-2y)(2x-1) \ge 0$. Proved in `prop_2d_upper_concrete_min_eq_left`, `prop_2d_upper_concrete_min_eq_right`, and `prop_2d_upper_concrete_min_eq_ite` ([Examples.lean](Papers/arxiv_2607_26092/Examples.lean)).

### 5. Concrete Three-Dimensional $(+, +, -)$ Lower Bound (Proposition 5.5)

- **Source location**: `arXiv:2607.26092v1` (`MSWJuly2026.tex`, Section 5.5, Proposition 5.5, lines 857–867).
- **Note**: Inherited from Corollary 4.7 at $(\beta, \gamma, \delta) = (x, y, z)$ with $x + y > z$, the unsplit four-mean bound $\max\{C_U, C_V, C_W, C_Z\} \le \sin^x(\pi x)\sin^y(\pi y) / \sin^z(\pi z)$ does not hold in general.
- **Counterexample**: At $(x, y, z) = (1/2, 1/6, 1/3)$, we have $x + y = 2/3 > 1/3 = z$ and $(U_{00}, U_{01}, U_{10}, U_{11}) = (1/2, 5/6, 1/2, 5/6) \in (0, 1)^4$. Then $C_U = \sin^{1/3}(\pi/2) = 1$, so $\max\{C_U, C_V, C_W, C_Z\} \ge 1$, whereas
  $$\frac{\sin^{1/2}(\pi/2)\sin^{1/6}(\pi/6)}{\sin^{1/3}(\pi/3)} = \frac{1 \cdot (1/2)^{1/6}}{(\sqrt{3}/2)^{1/3}} = \left(\frac{2}{3}\right)^{1/6} < 1.$$
  Formalized in `erratum_3d_lower_ppminus_concrete_counterexample` ([Examples.lean](Papers/arxiv_2607_26092/Examples.lean)).
- **Formalized statement**: Splitting $z$ proportionally as $z_1 = \frac{x}{x+y}z$ and $z_2 = \frac{y}{x+y}z$ yields the four reflection means
  $$U_1 = \frac{x(x+y) - z^2}{x+y-z}, \quad V_1 = \frac{x(x+y) - z(1-z)}{x+y-z}, \quad U_2 = \frac{y(x+y) - z^2}{x+y-z}, \quad V_2 = \frac{y(x+y) - z(1-z)}{x+y-z},$$
  and whenever $U_1, V_1, U_2, V_2 \in (0, 1)$,
  $$\max\{\sin^{x-z_1}(\pi U_1), \sin^{x-z_1}(\pi V_1)\} \cdot \max\{\sin^{y-z_2}(\pi U_2), \sin^{y-z_2}(\pi V_2)\} \le \frac{\sin^x(\pi x)\sin^y(\pi y)}{\sin^z(\pi z)}.$$
  Proved in `prop_3d_lower_ppminus_concrete` ([Examples.lean](Papers/arxiv_2607_26092/Examples.lean)).

---

*Note on Section 5.4 (`MSWJuly2026.tex`, line 808)*: In Proposition 5.4, the display formula for $U_{11}$ is written as $\frac{x^2+xy+xz-y+y^2-z+z^2}{x}$ rather than $\frac{(x+y+z)(1-x)-y^2-z^2}{x}$. Since the sum of those two expressions is identically $1$, $U_{11} \in (0, 1)$ is equivalent to the specialized mean lying in $(0, 1)$ and $\sin(\pi U_{11})$ is unchanged; thus Proposition 5.4 holds verbatim as stated and is proved directly in `prop_3d_lower_mminus_concrete` ([Examples.lean](Papers/arxiv_2607_26092/Examples.lean)).

## Source & Attribution

- **Title**: *On some inequalities for weighted products and ratios of the sine function*
- **Author(s)**: Augustine L. Mahu, Benoît F. Sehba, Cecilia D. Williams
- **Copyright**: Copyright © 2026 Augustine L. Mahu, Benoît F. Sehba, Cecilia D. Williams (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.26092 (`arXiv:2607.26092v1`); arXiv math.GM (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Verification Scope

This formalization covers all definitions, lemmas, propositions, theorems, and corollaries in Sections 2–5 of `MSWJuly2026.tex` (`arXiv:2607.26092v1`), exported through [arxiv_2607_26092.lean](Papers/arxiv_2607_26092/) under `namespace Papers.arxiv_2607_26092`:

- **Axioms and completeness**: Every theorem and lemma is proved with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and no additional axioms.
- **Canonical mathematical representations**: Measure-space integrals use Mathlib's `MeasureSpace`, `Measure`, and Bochner integral `∫`; Beta functions use `ProbabilityTheory.beta` and the Euler Beta integral identity `∫ t in 0..1, t ^ (a - 1) * (1 - t) ^ (b - 1) = ProbabilityTheory.beta a b`; finite index sets use `Fin n` and `Finset`.
- **Amended statements and counterexamples**: Five statements in `arXiv:2607.26092v1` require tightened hypotheses, weight-splitting parameters, or corrected branch assignments (Lemma 2.2, Theorem 3.2, Corollary 4.7, Proposition 5.1, and Proposition 5.5). For each of these five items, [Examples.lean](Papers/arxiv_2607_26092/Examples.lean) provides a compiling Lean counterexample to the original formulation alongside the sharp amended theorem; see `## Formalization Notes` for full details.

## Section-to-Module Mapping

| Source Section (`MSWJuly2026.tex`) | Lean Module | Key Declarations |
| --- | --- | --- |
| Section 2 (Preliminaries: Beta reflection, Hölder, reverse Hölder, sine comparison) | [Preliminaries.lean](Papers/arxiv_2607_26092/Preliminaries.lean) | `integral_beta_refl_eq_pi_div_sin`, `integral_prod_le_prod_integral_rpow`, `prod_integral_rpow_le_integral_prod`, `sin_pi_div_ge_iff`, `sin_pi_div_eq_iff` |
| Section 3 (Reflection-substitution method: general upper and lower bounds, $2^{n-1}$ counting) | [ReflectionMethod.lean](Papers/arxiv_2607_26092/ReflectionMethod.lean) | `upperReflectionMean`, `card_reflectionSets_notMem_zero`, `prod_sin_pi_rpow_le_upperReflectionMean`, `prod_sin_rpow_le_sin_weighted_sum`, `lowerReflectionMean`, `lowerReflectionMean_rpow_le_div_prod_sin_pi`, `prod_lowerReflectionMean_rpow_le_div_prod_sin_pi` |
| Sections 4.1–4.2 (Two-dimensional upper and lower bounds and dominance criteria) | [TwoDimBounds.lean](Papers/arxiv_2607_26092/TwoDimBounds.lean) | `upperMean2D₀`, `upperMean2D₁`, `sin_pi_rpow_mul_le_min_upperMean2D`, `min_sin_pi_upperMean2D_eq_ite`, `sin_pi_upperMean2D_eq_iff`, `lowerMean2D₀`, `lowerMean2D₁`, `max_sin_pi_lowerMean2D_le_div`, `max_sin_pi_lowerMean2D_eq_ite`, `sin_pi_lowerMean2D_eq_iff` |
| Section 4.3 (Three-dimensional upper bounds and four-region dominance theorem) | [ThreeDimUpper.lean](Papers/arxiv_2607_26092/ThreeDimUpper.lean) | `upperMean3D₀₀`–`upperMean3D₁₁`, `prod_sin_pi_3d_le_min`, `sin_pi_upperMean3D₀₀_ge_₀₁_iff`–`sin_pi_upperMean3D₀₁_ge_₁₀_iff`, `min_sin_pi_3d_upper_eq_ite` |
| Section 4.4 (Three-dimensional $(+, -, -)$ and $(+, +, -)$ lower bounds) | [ThreeDimLower.lean](Papers/arxiv_2607_26092/ThreeDimLower.lean) | `lowerMMinusMean₀₀`–`lowerMMinusMean₁₁`, `max_sin_pi_3d_lowerMMinus_le_div`, `max_sin_pi_3d_lowerMMinus_eq_ite`, `lowerPPMinusMean₀₀`–`lowerPPMinusMean₁₁`, `max_sin_pi_3d_lowerPPMinus_eq_ite`, `sin_pi_3d_lowerPPMinus_split_le_div`, `sin_pi_3d_lowerPPMinus_prop_le_div` |
| Section 5 (Concrete propositions, Tables 1–5 witnesses, and counterexamples) | [Examples.lean](Papers/arxiv_2607_26092/Examples.lean) | `prop_2d_upper_concrete_le`, `prop_2d_upper_concrete_min_eq_ite`, `prop_2d_lower_concrete_le`, `prop_2d_lower_concrete_max_eq_ite`, `prop_3d_prodexamp`, `prop_3d_lower_mminus_concrete`, `prop_3d_lower_ppminus_concrete`, `witness_*`, `erratum_*_counterexample` |
