# New Ideas to the Design of Algorithms Based on Derivatives (`arXiv:2601.06146v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization (under standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`)
of **Flavio Barbosa and Fernando Nogueira**, *"New ideas to the design of algorithms based on
derivatives"*, `arXiv:2601.06146v1` (2026).

## Formalization Notes

The notes below record five algebraic, parameter, and prose discrepancies encountered while
formalizing **Flavio Barbosa and Fernando Nogueira**, *"New ideas to the design of algorithms
based on derivatives"*, `arXiv:2601.06146v1` (2026), together with the corresponding Lean 4
counterexamples and amended statements in `Papers/arxiv_2601_06146/`.

---

### 1. Parabolic Interpolation System $S_2$: Coefficients $a_1(x)$ and $a_0(x)$

- **Compiled source location (`arXiv:2601.06146v1`)**: Section 2, `barbosa_et_al.tex` lines
  115--136, system $S_2$ (Eq. (8)) and limit formulas Eq. (10) and Eq. (11)
  with weights $k_0 = 2x + 3\Delta$, $k_1 = 4x + 4\Delta$, and $k_2 = 2x + \Delta$.
- **Note**: Solving the three-point parabolic system
  $$S_2:\quad y(x + j\Delta) = a_2 (x + j\Delta)^2 + a_1 (x + j\Delta) + a_0 \qquad (j = 0, 1, 2)$$
  for $\Delta \neq 0$ yields
  $$a_2 = \frac{y(x) - 2 y(x + \Delta) + y(x + 2\Delta)}{2\Delta^2}, \qquad
    a_1 = -\frac{k_0 y(x) - k_1 y(x + \Delta) + k_2 y(x + 2\Delta)}{2\Delta^2},$$
  $$a_0 = \frac{(x + \Delta)(x + 2\Delta) y(x) - 2 x(x + 2\Delta) y(x + \Delta) + x(x + \Delta) y(x + 2\Delta)}{2\Delta^2}.$$
  In `arXiv:2601.06146v1`, Eq. (10) omits the overall minus sign (evaluating to
  $-(y'(x) - x y''(x))$ instead of $y'(x) - x y''(x)$), and Eq. (11) reuses the
  linear weights $k_0, k_1, k_2$ with positive signs in the numerator instead of the quadratic
  Lagrange weights $(x + \Delta)(x + 2\Delta)$, $-2x(x + 2\Delta)$, and $x(x + \Delta)$, so the
  printed quotient behaves like $\frac{4x + 4\Delta}{\Delta^2} y(x)$ and diverges as $\Delta \to 0$
  whenever $y(x) \neq 0$.
- **Lean counterexamples (`Papers.arxiv_2601_06146.GeneralizedDerivative`)**:
  - Smooth linear test function $y(t) = t$: `isQuadInterpSystem_id` shows $(a_2, a_1, a_0) = (0, 1, 0)$
    solves $S_2$ identically, whereas `printedQuadApproxA1_id_of_ne_zero`,
    `limUnder_printedQuadApproxA1_id`, and `limUnder_printedQuadApproxA1_id_ne_one` prove that the
    printed Eq. (10) expression equals $-1 \neq 1$ for every $\Delta \neq 0$ and in the limit
    $\Delta \to 0$ (and `limUnder_printedQuadApproxA1` proves it equals
    $-(\mathrm{deriv}\,y\,x - x\,\mathrm{iteratedDeriv}\,2\,y\,x)$ for every $C^2$ function $y$).
  - Smooth constant test function $y(t) = 1$: `isQuadInterpSystem_const_one` shows
    $(a_2, a_1, a_0) = (0, 0, 1)$ solves $S_2$ identically, whereas
    `tendsto_abs_printedQuadApproxA0_const_one_atTop`,
    `not_exists_tendsto_printedQuadApproxA0_const_one_one`, and
    `not_exists_tendsto_printedQuadApproxA0_const_one_zero` prove that the printed Eq. (11)
    quotient has no finite limit as $\Delta \to 0$ at $x = 1$ or $x = 0$ (diverging in magnitude to
    $+\infty$).
- **Amended statements (`Papers.arxiv_2601_06146.GeneralizedDerivative`)**:
  `quadApproxA1`, `quadApproxA0`, `isQuadInterpSystem_iff_of_ne_zero`, `tendsto_quadApproxA1`,
  `tendsto_quadApproxA0`, `quadDerivA1_eq`, `quadDerivA0_eq`, and `quadDerivator_eq` establish the
  exact unique solution of $S_2$ for $\Delta \neq 0$ and its $C^2$ limit matching the second-order
  Taylor polynomial `taylorWithinEval y 2 Set.univ x`.

---

### 2. Quadratic Gradient (Q-G) Update: Vertex Abscissa Denominator

- **Compiled source location (`arXiv:2601.06146v1`)**: Section 3, `barbosa_et_al.tex` lines
  310--325 (Eq. (20), $x_{n+1} = -\frac{a_1(x_n)}{a_2(x_n)}$, paired
  with the vertex ordinate Eq. (21), $y_{n+1} = -\frac{[a_1(x_n)]^2 - 4 a_2(x_n) a_0(x_n)}{4 a_2(x_n)}$,
  and Figure 2).
- **Note**: Section 3 defines $(x_{n+1}, y_{n+1})$ geometrically as the vertex of the
  Quadratic Derivator parabola $\mathfrak{D}(t) = a_2(x_n) t^2 + a_1(x_n) t + a_0(x_n)$. Setting
  $\mathfrak{D}'(t) = 2 a_2(x_n) t + a_1(x_n) = 0$ gives the vertex abscissa
  $$x_{n+1} = -\frac{a_1(x_n)}{2 a_2(x_n)} = x_n - \frac{y'(x_n)}{y''(x_n)},$$
  whose value $\mathfrak{D}(x_{n+1})$ is indeed the printed vertex ordinate
  $-\frac{[a_1(x_n)]^2 - 4 a_2(x_n) a_0(x_n)}{4 a_2(x_n)}$ in Eq. (21). Eq. (20) omits
  the factor of $2$ in the denominator, yielding $-a_1(x_n) / a_2(x_n) = 2(x_n - y'(x_n)/y''(x_n))$,
  which moves a nonzero critical point $x^* \neq 0$ to $2 x^* \neq x^*$. (The numerical experiments
  in Section 5.1 and Figure 4 use the intended vertex formula $-a_1(x_n) / (2 a_2(x_n))$.)
- **Lean counterexamples (`Papers.arxiv_2601_06146.IterativeMethods`)**:
  `printedQuadGradStep_ne_self_of_deriv_eq_zero` proves that for any $C^2$ function $y$ and any
  nonzero critical point $x^* \neq 0$ with $y'(x^*) = 0$ and $y''(x^*) \neq 0$,
  `printedQuadGradStep y x* ≠ x*` (specifically `printedQuadGradStep y x* = 2 * x*` by
  `printedQuadGradStep_eq_two_mul_of_deriv_eq_zero`). On the smooth convex quadratic
  $y(t) = (t - 1)^2$ with unique global minimum $x^* = 1$,
  `printedQuadGradStep_shifted_sq_counterexample` proves `printedQuadGradStep y 1 = 2 ≠ 1` and
  `deriv (quadDerivator y 0) (printedQuadGradStep y 0) = 2 ≠ 0`.
- **Amended statements (`Papers.arxiv_2601_06146.IterativeMethods`)**:
  `quadGradStep` ($-a_1(x) / (2 a_2(x))$), `deriv_quadDerivator_eq_zero_iff`,
  `quadDerivator_quadGradStep_eq_quadGradVertexVal`, `quadGradStep_eq_newton_deriv`,
  `quadGradStep_eq_self_iff`, `quadGradStep_quadratic`, and `tendsto_quadGradIter` verify exact
  parabola-vertex optimality, fixed-point correspondence with critical points, $1$-step quadratic
  exactness, and local quadratic convergence.

---

### 3. Benchmark Quartic Prose Description: Local Minima vs. Local Maximum Labels

- **Compiled source location (`arXiv:2601.06146v1`)**: Section 5, Eq. (24) (`barbosa_et_al.tex` lines
  408--413), compared with Section 5.1 (line 460) and Figure 4.
- **Note**: For the positively leading quartic
  $y(x) = x^4 - 21 x^3 + 149 x^2 - 419 x + 290$, $y'(x) = 4 x^3 - 63 x^2 + 298 x - 419$ vanishes at
  $x_1^* \approx 2.5957$, $x_2^* \approx 4.8732$, and $x_3^* \approx 8.2811$, where
  $y''(x) = 12 x^2 - 126 x + 298$ satisfies $y''(x_1^*) \approx +51.80 > 0$,
  $y''(x_2^*) \approx -31.05 < 0$, and $y''(x_3^*) \approx +77.50 > 0$. Thus $x_1^* \approx 2.60$
  and $x_3^* \approx 8.28$ are strict **local minima** and $x_2^* \approx 4.87$ is a strict **local
  maximum** — matching Figure 4 and Section 5.1 line 460 (*"The L-G method identified the two local
  minima, whereas the Q-G method successfully identified all local extrema of $y(x)$"*), whereas
  lines 412--413 inadvertently reverse the two labels (*"local maxima at $x = 2.60$ and $x = 8.28$,
  and a local minimum at $x = 4.87$"*).
- **Lean counterexamples & repaired classification (`Papers.arxiv_2601_06146.BenchmarkQuartic`)**:
  `exists_three_critical_points_benchmarkQuartic`,
  `mem_critical_intervals_of_deriv_benchmarkQuartic_eq_zero`, and
  `critical_benchmarkQuartic_two_decimal_rounding` isolate all real critical points of
  `benchmarkQuartic` to $(2.595, 2.600)$, $(4.870, 4.875)$, and $(8.280, 8.285)$;
  `critical_benchmarkQuartic_left_props`, `critical_benchmarkQuartic_mid_props`, and
  `critical_benchmarkQuartic_right_props` prove `IsLocalMin` and `¬ IsLocalMax` on the outer two
  critical points and `IsLocalMax` and `¬ IsLocalMin` on the middle critical point (and
  `not_isLocalMax_benchmarkQuartic_left_decimal`, `not_isLocalMin_benchmarkQuartic_mid_decimal`,
  `not_isLocalMax_benchmarkQuartic_right_decimal` likewise refute the swapped predicates at the
  exact rounded rationals $2.60$, $4.87$, and $8.28$).

---

### 4. Section 5.1 Linear Gradient Step Size: $a = 0.05$ vs. $a = 0.005$

- **Compiled source location (`arXiv:2601.06146v1`)**: Section 5.1 (`barbosa_et_al.tex` lines 436
  and 460) and Figure 4.
- **Note**: Line 436 states that $a = 0.05$ (`1 / 20`) was adopted for the L-G minimization
  update $x_{n+1} = x_n - a y'(x_n)$ (Eq. (18)), and line 460 reports that L-G converged to
  both local minima of `benchmarkQuartic` (with Figure 4 reporting mean $25$, peak $53$, and
  standard deviation $8.29$). On the unscaled `benchmarkQuartic` of Eq. (24), however,
  $y''(x_1^*) \approx 51.80 > 40 = 2 / 0.05$ and $y''(x_3^*) \approx 77.50 > 40$, so the linear
  stability multiplier $1 - a y''(x^*)$ has magnitude strictly greater than $1$ at **both** local
  minima when $a = 0.05$, rendering both minima repelling and causing trajectories (such as from
  $x_0 = 0$) to diverge to $\infty$. By contrast, $a = 0.005$ (`1 / 200`, or equivalently $a = 0.05$
  applied to $y(x) / 10$, matching the horizontal axis scale of Figure 4's left panel) satisfies
  $|1 - a y''(x^*)| < 1$ at both local minima and reproduces Figure 4's reported statistics ($25.00$
  mean, $53$ peak, $8.29$ sample standard deviation across $0, 0.2, \dots, 10.0$).
- **Lean counterexamples (`Papers.arxiv_2601_06146.BenchmarkQuartic`)**:
  `one_lt_abs_one_sub_twentieth_mul_iteratedDeriv_two_left` and
  `one_lt_abs_one_sub_twentieth_mul_iteratedDeriv_two_right` prove
  `1 < |1 - (1 / 20 : ℝ) * iteratedDeriv 2 benchmarkQuartic x|` throughout $(2.59, 2.60)$ and
  $(8.28, 8.29)$, and `tendsto_abs_linearGradMinIter_benchmarkQuartic_twentieth_zero_atTop` proves
  that `|linearGradMinIter benchmarkQuartic (1 / 20) n 0|` diverges to $+\infty$ as $n \to \infty$.
- **Amended statements (`Papers.arxiv_2601_06146.BenchmarkQuartic`)**:
  `abs_deriv_linearGradMinStep_benchmarkQuartic_two_hundredth_le_left`,
  `abs_deriv_linearGradMinStep_benchmarkQuartic_two_hundredth_le_right`,
  `tendsto_linearGradMinIter_benchmarkQuartic_two_hundredth_left`,
  `tendsto_linearGradMinIter_benchmarkQuartic_two_hundredth_right`, and
  `tendsto_linearGradMinIter_benchmarkQuartic_two_hundredth_grid` prove strict contraction and
  convergence of `linearGradMinIter benchmarkQuartic (1 / 200)` on closed balls of radius $1 / 5$
  around both local minima (including the Figure 4 grid points $x_0 = 2.6$ and $x_0 = 8.2$).

---

### 5. Section 5.2 C-NR Basin Boundary ($x = 5.25$) vs. Closest-Root Prose

- **Compiled source location (`arXiv:2601.06146v1`)**: Section 5.2 (`barbosa_et_al.tex` lines
  469--470) and Figure 5.
- **Note**: Summarizing Figure 5, lines 469--470 state that *"the C-NR method consistently
  converged to the root closest to the initial estimate, without oscillating or switching between
  different roots"*. While C-NR avoids the oscillatory basin switching of L-NR (cf.
  `linearNRStep_benchmarkQuartic_three`, where L-NR jumps from $x_0 = 3$ directly to the distant
  root $10$), the basin boundary of C-NR on `benchmarkQuartic` lies at the third-derivative zero
  $x = 21 / 4 = 5.25$ (`y'''(21 / 4) = 0`) rather than at the geometric midpoint $11 / 2 = 5.5$
  between the two real roots $1$ and $10$. Because
  $\mathfrak{D}_3(y, x)(t) = y(t) - (t - x)^4$, for every $x_0 \in (5.25, 5.5)$ — including the
  plotted Figure 5 grid point $x_0 = 5.4 = 27 / 5$ (where Figure 5 itself plots the blue C-NR
  convergence marker at $10$) — the root $1$ is strictly closer to $x_0$ than $10$
  ($|5.4 - 1| = 4.4 < 4.6 = |5.4 - 10|$), yet C-NR converges to $10$.
- **Lean counterexample & sharp basin theorem (`Papers.arxiv_2601_06146.BenchmarkQuartic`)**:
  `cubicDerivator_benchmarkQuartic_eq` proves
  `cubicDerivator benchmarkQuartic x t = benchmarkQuartic t - (t - x) ^ 4`;
  `tendsto_cubicNRIter_benchmarkQuartic_ten_of_gt` proves that `cubicNRIter benchmarkQuartic n x0`
  converges to `10` for **every** initial guess $x_0 > 21 / 4$; and
  `cubicNRIter_benchmarkQuartic_closest_root_counterexample` certifies at $x_0 = 27 / 5$ that
  $|(27 / 5) - 1| < |(27 / 5) - 10|$ while `cubicNRIter benchmarkQuartic n (27 / 5)` converges to
  `10`.

## Source & Attribution

- **Title**: *New ideas to the design of algorithms based on derivatives*
- **Author(s)**: Flavio Barbosa, Fernando Nogueira
- **Copyright**: Copyright © 2026 Flavio Barbosa, Fernando Nogueira (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.06146 (`arXiv:2601.06146v1`); arXiv math.GM (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All mathematical definitions, polynomial interpolation systems, limit identities, Cardano cubic
root formulas, iterative algorithms, geometric vertex/tangent characterizations, local convergence
rates, and analytical properties of the Section 5 benchmark quartic in `arXiv:2601.06146v1` are
formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`, with zero
imported external megatheorems or unproven conjecture hypotheses) inside
`namespace Papers.arxiv_2601_06146`.

In Section 5.1--5.2 (Figures 4--5), the source paper also reports empirical sample means, peaks,
and sample standard deviations of iteration counts over a numerical sweep of initial guesses. Those
floating-point sweep summary statistics are outside the analytical scope; in their place,
`BenchmarkQuartic.lean` proves exact basin convergence (`tendsto_quadGradIter` at all three extrema,
`tendsto_linearGradMinIter_benchmarkQuartic_two_hundredth_{left,right}` at both local minima,
`tendsto_cubicNRIter` near $1$ and $10$, and global convergence
`tendsto_cubicNRIter_benchmarkQuartic_ten_of_gt` across $(21 / 4, \infty)$) together with certified
$10^{-4}$ stopping-criterion (`meetsStoppingCriterion`) trajectories and iteration-count separations
comparing Q-G, L-G, C-NR, and L-NR on `benchmarkQuartic`.

Five algebraic, parameter, and prose discrepancies in `arXiv:2601.06146v1` (the $S_2$
finite-difference formulas for $a_1$ and $a_0$, a missing factor of $2$ in the printed Q-G abscissa
denominator, swapped `"local maxima"` / `"local minimum"` labels in Section 5's opening paragraph,
the Section 5.1 step size $a = 0.05$ versus $a = 0.005$, and the $x = 21 / 4 = 5.25$ C-NR basin
boundary versus the closest-root prose at $x_0 = 5.4$) are documented in `## Formalization Notes`
alongside Lean counterexamples and sharp amended theorems.

## Section-to-Module Mapping

| Source section (`arXiv:2601.06146v1`) | Lean module | Principal declarations & results |
|:--- |:--- |:--- |
| Section 2: Generalized Derivative (Eqs. (1)--(17), Figure 1) | `Papers/arxiv_2601_06146/GeneralizedDerivative.lean` | Finite-difference interpolation systems `isLinearInterpSystem`, `isQuadInterpSystem`, `isCubicInterpSystem`; $\Delta \to 0$ limits `linearDerivA0`/`A1`, `quadDerivA0`--`A2`, `cubicDerivA0`--`A3`; Derivator functions and polynomials; Taylor equivalences (`linearDerivator_eq_taylorWithinEval`, `quadDerivator_eq_taylorWithinEval`, `cubicDerivator_eq_taylorWithinEval`), order-$1/2/3$ osculation, polynomial exactness, and $S_2$ discrepancy counterexamples (`limUnder_printedQuadApproxA1_id_ne_one`, `tendsto_abs_printedQuadApproxA0_const_one_atTop`). |
| Appendix: Summary of Cardano's Equations (Eqs. (27)--(33)) | `Papers/arxiv_2601_06146/Cardano.lean` | Depressed-cubic reduction (`depressedCubicP`, `depressedCubicQ`, `evalCubic_cardanoBackSub`), `cubicCardanoDisc` (via `Real.depressedCubicRadicand`) and `cubic_discr_eq_neg_mul_cubicCardanoDisc`, closed-form radical root `cardanoGeneralRoot` ($\Delta \ge 0$, via `Real.signedCbrt` and `Real.cardanoRoot`), complete classification across $\Delta > 0$ (`existsUnique_realCubicRoot_of_pos`, `exists_complex_conj_roots_of_pos`), $\Delta = 0$ (`cubic_toPoly_eq_mul_sq_of_eq_zero`), and $\Delta < 0$ (`cardanoTrigGeneralRoot_injective`, `realCubicRootSet_eq_range_cardanoTrigGeneralRoot`), and closest-real-root selector `closestRealCubicRoot`. |
| Section 3: Formulation of Quadratic G Method (Eqs. (18)--(21), Figure 2) | `Papers/arxiv_2601_06146/IterativeMethods.lean` | `linearGradMinStep` / `linearGradMaxStep` and step-size contraction vs. overshooting divergence; `quadGradStep` and `quadGradVertexVal`, parabola-vertex optimality (`deriv_quadDerivator_eq_zero_iff`, `quadDerivator_quadGradStep_eq_quadGradVertexVal`), equivalence to Newton's method on `deriv y` (`quadGradStep_eq_newton_deriv`), $1$-step quadratic exactness, local quadratic convergence (`abs_quadGradStep_sub_le`, `tendsto_quadGradIter`), and counterexamples for `printedQuadGradStep`. |
| Section 4: Formulation of Cubic NR Method (Eqs. (22)--(23), Figure 3) | `Papers/arxiv_2601_06146/IterativeMethods.lean` | `linearNRStep`, relational `isGenNRStep`, Quadratic NR real-root obstruction (`not_exists_isGenNRStep_quadDerivator_of_disc_neg`, `quadNR_obstruction_witness`), `cubicNRStep` / `cubicNRIter` via `closestRealCubicRoot`, shift invariance (`cubicNRStep_eq_add_closestRealCubicRoot`), $1$-step cubic exactness (`eval_cubic_cubicNRStep`), and local fourth-order convergence (`abs_cubicNRStep_sub_le_fourth_order`, `tendsto_cubicNRIter`). |
| Section 5: Example of application (Eqs. (24)--(26), Figures 4--5) | `Papers/arxiv_2601_06146/BenchmarkQuartic.lean` | `benchmarkQuartic`, factorization `benchmarkQuartic_eq_mul` and real root set `{1, 10}`, critical-point isolation, two-decimal rounding (`critical_benchmarkQuartic_two_decimal_rounding`), and strict second-derivative extremum classification (`exists_three_critical_points_benchmarkQuartic`), Q-G quadratic basin convergence to all three extrema, L-G instability/divergence at $a = 1 / 20$ vs. contraction at $a = 1 / 200$, C-NR fourth-order basin convergence at $1$ and $10$, global C-NR convergence to $10$ on $(21 / 4, \infty)$ and counterexample at $x_0 = 27 / 5$, L-NR cross-basin jump at $x_0 = 3$, and certified `stopping_separation_benchmarkQuartic_*` bounds at tolerance $10^{-4}$ (`benchmarkTolerance`). |
| Umbrella export | `Papers/arxiv_2601_06146.lean` | Re-exports all four modules above. |
