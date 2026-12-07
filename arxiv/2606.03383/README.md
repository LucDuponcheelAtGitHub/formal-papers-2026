# A Recursive Domain- and Objective-Adaptive Frank-Wolfe Algorithm

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory, convergence theorems, acceleration results,
measurable-correspondence foundations, and application analyses from Marcel Kaiser and Tobias
Sutter, *"A Recursive Domain- and Objective-Adaptive Frank-Wolfe Algorithm"*
(`arXiv:2606.03383v2`).

## Source & Attribution

- **Title**: *A Recursive Domain- and Objective-Adaptive Frank-Wolfe Algorithm*
- **Author(s)**: Marcel Kaiser, Tobias Sutter
- **Copyright**: Copyright © 2026 Marcel Kaiser, Tobias Sutter (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.03383 (`arXiv:2606.03383v2`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations live inside `namespace Papers.arxiv_2606_03383`, exported by
[`Papers/arxiv-2606.03383.lean`](Papers/arxiv_2606_03383/), and are proved under standard Lean
axioms with no external axioms or `sorry`s.

- **Formalized mathematics**: Every mathematical definition, assumption, lemma, proposition,
  theorem, and mathematical remark in Sections 2–5 and Appendices A–B of `arXiv:2606.03383v2` is
  formalized, with six minor repairable statement discrepancies resolved via compiling
  counterexamples and proved sharp repairs documented under `## Formalization Notes` below.
- **Non-theorem empirical content**: Numerical simulation plots (Figures 3–4) and wall-clock runtime
  benchmarks (Table 1) in Section 5 are empirical experiments outside the theorem formalization;
  all theoretical propositions and theorems of Section 5 (moment-based and convex-hull domain
  approximations, quadratic convergence rates, Gelbrich distance properties, restricted Gelbrich
  ball measurability, Hausdorff stability, and Gelbrich ball convergence) are fully proved.

## Formalization Notes

Six minor repairable statement discrepancies observed in `main.tex`
(`arXiv:2606.03383v2`) are accompanied by compiling counterexamples under standard Lean axioms in
[`StatementNotes.lean`](Papers/arxiv_2606_03383/StatementNotes.lean) and proved sharp repairs in the corresponding
modules:

1. **Hoeffding denominator square (`THM:hoeffdingInequality`, `EQ:hoeffdingInequality`,
   `main.tex:3338-3344`, `arXiv:2606.03383v2`)**:
   Equation `EQ:hoeffdingInequality` omits the square on $(b_i - a_i)$ in the denominator
   $\sum_{i=1}^n (b_i - a_i)^2$.
   - *Disproof*: [`Papers.arxiv_2606_03383.counterexample_hoeffding_unsquared`](Papers/arxiv_2606_03383/StatementNotes.lean)
     takes $n = 1$, $Y_1 \sim \mathrm{Unif}\{0, 2\}$, $a_1 = 0$, $b_1 = 2$, and $\varepsilon = 1$,
     giving $\mathbb{P}[Y_1 - \mathbb{E}[Y_1] \ge 1] = 1/2 > e^{-1}$.
   - *Sharp repair*: [`Papers.arxiv_2606_03383.hoeffdingInequality_oneSided`](Papers/arxiv_2606_03383/UniformConcentration.lean)
     and [`Papers.arxiv_2606_03383.hoeffdingInequality`](Papers/arxiv_2606_03383/UniformConcentration.lean) prove the
     standard bound with denominator $\sum_{i=1}^n (b_i - a_i)^2$, supporting all downstream
     results (`empiricalMeanConstant`, `empiricalVarianceConstant`,
     `basicApproximationProperties`, `mbConvergenceRate`).

2. **Finite uniform curvature in Theorem 2 (`THM:errorBoundWithAdditionalAssumption`,
   `main.tex:1347-1354`) and real-valued
   `REM:adaptedConvergenceRate` (`main.tex:1395-1403`,
   `arXiv:2606.03383v2`)**:
   Assuming only that $f$ is $C^1$ and convex allows the uniform curvature constant $C \in [0, \infty]$
   to be infinite, whereas the proof at `main.tex:1362` uses a finite real $C$.
   - *Disproof*: [`Papers.arxiv_2606_03383.counterexample_convergenceRate_without_finiteCurv`](Papers/arxiv_2606_03383/StatementNotes.lean)
     takes $D = E = \{(x, y) \in \mathbb{R}^2 : 0 \le y \le 1,\ -y \le x \le \sqrt{2}\,y\}$ and
     $f(x, y) = \frac{10}{11}|x|^{11/10} + \frac{1}{2}y^2$, refuting any $O(\lambda_n)$ rate on
     $f(\mathbf{X}_n) - \mathrm{P}^\star$.
   - *Sharp repair*: [`Papers.arxiv_2606_03383.convergenceRate`](Papers/arxiv_2606_03383/Convergence.lean),
     [`Papers.arxiv_2606_03383.convergenceRate_explicit`](Papers/arxiv_2606_03383/Convergence.lean), and
     [`Papers.arxiv_2606_03383.adaptedConvergenceRate`](Papers/arxiv_2606_03383/Convergence.lean) add the explicit
     finite-curvature hypothesis (`unifCurvConst f gradF E < ⊤`, resp.
     `∀ ω, randCurvConst ... ω < ⊤`), while
     [`Papers.arxiv_2606_03383.adaptedConvergenceRate_ereal`](Papers/arxiv_2606_03383/Convergence.lean) and
     [`Papers.arxiv_2606_03383.adaptedConvergenceRate_zero_ereal`](Papers/arxiv_2606_03383/Convergence.lean) prove the
     unconditional $\overline{\mathbb{R}}$-valued bound for `REM:adaptedConvergenceRate`.

3. **Additive bias and base-case index in `PRO:advancedInductionBound`
   (`main.tex:1677-1690` and `2990-3048`, `arXiv:2606.03383v2`)**:
   In `EQ:inductionHypothesis`, the steady-state additive bias is $2 B_3$ (not $B_3$, since
   $(1 - \lambda_n / 2)(2 B_3) + B_3 \lambda_n = 2 B_3$), and the base-case equality $N = m$ when
   $2r \le 1$ requires $m = 0$ (where $\lambda_0 = 1$).
   - *Disproofs*: [`Papers.arxiv_2606_03383.counterexample_advancedInductionBound_additiveB3`](Papers/arxiv_2606_03383/StatementNotes.lean)
     (constant $T_n \equiv 160$ with $B_3 = 100$) and
     [`Papers.arxiv_2606_03383.counterexample_advancedInductionBound_baseCase_m_pos`](Papers/arxiv_2606_03383/StatementNotes.lean)
     ($m = 10$, $r = 1/2$, $T_{10} = 1000$, $T_{11} = 900$).
   - *Sharp repair*: [`Papers.arxiv_2606_03383.advancedInductionBound`](Papers/arxiv_2606_03383/Acceleration.lean) and
     [`Papers.arxiv_2606_03383.advancedInductionBound_uniform`](Papers/arxiv_2606_03383/Acceleration.lean) prove the
     bound with $+ 2 B_3$ for all $m \in \mathbb{N}_0$, $r \in [0, 1]$, and $B_3 \ge 0$ (with $+ 0$
     when $B_3 = 0$ in [`Papers.arxiv_2606_03383.advancedInductionBound_B3_zero`](Papers/arxiv_2606_03383/Acceleration.lean)),
     while [`Papers.arxiv_2606_03383.advancedInductionBound_zero_le_half`](Papers/arxiv_2606_03383/Acceleration.lean)
     proves $N = m$ when $m = 0$ and $2r \le 1$.

4. **Finite curvature in Theorem 4 (`THM:advancedConvergence`,
   `main.tex:1698-1710`, `arXiv:2606.03383v2`)**:
   Strong convexity and $C^1$ regularity on $D$ do not imply finite curvature $C_f < \infty$,
   which is required for the $O(\lambda_{n-1}^{2 r_1})$ accelerated rate. (Also, the explicit
   hitting-time formula in `EQ:hittnigTime` at `main.tex:1764` and the Section 5.1 display at
   `main.tex:2124` print exponent $r_1$ / $r^{\mathrm{CH}}$ instead of $1/r_1$ / $1/r^{\mathrm{CH}}$
   from `main.tex:3041`, which does not affect the existential statement of Theorem 4.)
   - *Disproof*: [`Papers.arxiv_2606_03383.counterexample_advancedConvergence_without_finiteCurv`](Papers/arxiv_2606_03383/StatementNotes.lean)
     takes $D = [-1, 1]$ and $f(x) = x^2 + |x|^{3/2}$, violating any $O(\lambda_{n-1}^2)$ rate.
   - *Sharp repair*: [`Papers.arxiv_2606_03383.advancedConvergence`](Papers/arxiv_2606_03383/Acceleration.lean) proves
     Theorem 4 with the exact stated bound $B \lambda_{n-1}^{2 r_1} + \frac{3}{2} \eta_1 L_f$ under
     `unifCurvConst f gradF D < ⊤`.

5. **Strong-convexity modulus $\alpha$ for $[a, b]$ in Section 5.1
   (`main.tex:2105`, `arXiv:2606.03383v2`)**:
   Line 2105 writes $\alpha = 4 / (b - a)$ for $D = [a, b]$ ($a < b$), whereas the sharp modulus
   under `DEF:stronglyConvexSet` is $2 / (b - a)$.
   - *Disproof*: [`Papers.arxiv_2606_03383.counterexample_stronglyConvex_Icc_four`](Papers/arxiv_2606_03383/StatementNotes.lean)
     evaluates `DEF:stronglyConvexSet` at $x = b$, $y = a$, $\lambda = 3/4$, $z = 1$, producing
     $b + (b - a)/8 \notin [a, b]$.
   - *Sharp repair*: [`Papers.arxiv_2606_03383.isStronglyConvexSet_Icc`](Papers/arxiv_2606_03383/UniformConcentration.lean)
     proves $\alpha = 2 / (b - a)$, and
     [`Papers.arxiv_2606_03383.chAcceleratedConvergence`](Papers/arxiv_2606_03383/UniformExample.lean) derives the
     accelerated rate of Theorem 4 for $\mathbf{D}^{\mathrm{CH}}$.

6. **Factorial factor in computable $c^{\mathrm{MB}}$ (`main.tex:1994-2001`,
   `arXiv:2606.03383v2`)**:
   Substituting $r^{\mathrm{MB}} = (m - 1)/(2m)$ and $\beta = 10^{-\tau}$ into
   `PRO:basicApproximationProperties` gives $(8 \cdot 10^\tau m!)^{1/(2m)}$ rather than
   $(2 \cdot 10^\tau m!)^{1/(2m)}$ printed at line 2000.
   - *Disproof*: [`Papers.arxiv_2606_03383.counterexample_mbConst_two_vs_eight`](Papers/arxiv_2606_03383/StatementNotes.lean).
   - *Sharp repair*: [`Papers.arxiv_2606_03383.mbConst_eq_factorial`](Papers/arxiv_2606_03383/UniformMoments.lean) proves
     $c^{\mathrm{MB}} = 6(b - a)(2 + (8 \cdot 10^\tau m!)^{1/(2m)})^2$.

## Module Map

| Module | Sections / Appendices | Contents |
| :--- | :--- | :--- |
| [`Correspondences.lean`](Papers/arxiv_2606_03383/Correspondences.lean) | Appendix A | Weak/closed measurability, Carathéodory functions, closure, convex hull, product, union, and intersection preservation |
| [`MeasurableSelection.lean`](Papers/arxiv_2606_03383/MeasurableSelection.lean) | Appendix A, B | Distance-function measurability, measurable graph, equivalences on compact-valued correspondences, Measurable Maximum Theorem, piecewise selection |
| [`Defs.lean`](Papers/arxiv_2606_03383/Defs.lean) | Sections 1–2 | `ConvexBody` domain space, `C1Convex` function space (`val`, `grad`, convexity, segment FTC), Hausdorff metric and measurability |
| [`Assumptions.lean`](Papers/arxiv_2606_03383/Assumptions.lean) | Sections 2–4 | Optimal value, open-loop step size `2 / (n + 2)`, uniform curvature (`EReal`), Lipschitz constant, strong convexity, Assumptions 1–6 |
| [`Algorithm.lean`](Papers/arxiv_2606_03383/Algorithm.lean) | Section 2, B.1 | Algorithms 1 and 2 (`StochasticFWRun`, `KnownObjFWRun`), random extension domain construction, measurable LMO subproblem selector |
| [`RandomTools.lean`](Papers/arxiv_2606_03383/RandomTools.lean) | Section 3.1–3.2, B.2 | Suboptimality gap, random curvature and Lipschitz processes, iteration descent upper bounds, lower error bounds |
| [`AnalysisTools.lean`](Papers/arxiv_2606_03383/AnalysisTools.lean) | Section 3.2, 3.4, B.2 | General induction bound, distance convexity, generalized sublevel balls (`LEM:generalizedBall`), Wills' theorem on boundary Hausdorff distance |
| [`Convergence.lean`](Papers/arxiv_2606_03383/Convergence.lean) | Section 3.3 | Asymptotic convergence (Theorem 1, `REM:adaptedAsymptoticConvergence`), quantitative rate (Theorem 2 under finite curvature, `REM:adaptedConvergenceRate`) |
| [`Morphology.lean`](Papers/arxiv_2606_03383/Morphology.lean) | Section 4.3, B.3 | Minkowski dilation and erosion, measurability of strong-convexity events and morphological maps, domain extension/contraction Hausdorff bounds |
| [`Acceleration.lean`](Papers/arxiv_2606_03383/Acceleration.lean) | Sections 4.1–4.2, B.3 | Outer-domain accelerated upper rate (Theorem 3), strong-convexity inner-product bounds, repaired accelerated induction bound, inner-domain accelerated rate (Theorem 4 under finite curvature) |
| [`UniformConcentration.lean`](Papers/arxiv_2606_03383/UniformConcentration.lean) | Section 5.1, B.4 | Interval convex bodies, sharp $[a, b]$ strong convexity, Hoeffding's inequality (repaired), empirical mean/variance concentration constants |
| [`UniformMoments.lean`](Papers/arxiv_2606_03383/UniformMoments.lean) | Section 5.1, B.4 | Moment-based domain approximation process $\mathbf{D}^{\mathrm{MB}}$, uniform extension domain, `PRO:basicApproximationProperties`, corrected $c^{\mathrm{MB}}$ |
| [`UniformExample.lean`](Papers/arxiv_2606_03383/UniformExample.lean) | Section 5.1, B.4 | Convex-hull domain approximation process $\mathbf{D}^{\mathrm{CH}}$, quadratic objective instance, and Section 5.1 convergence-rate corollaries |
| [`GelbrichBase.lean`](Papers/arxiv_2606_03383/GelbrichBase.lean) | Section 5.2, B.4 | PSD cone, Gelbrich distance, Powers–Størmer and matrix norm bounds, minimum eigenvalue (Weyl, concavity), shift bound, Bures–Wasserstein geodesics (`TauCeti.IsGeodesicSpace`) |
| [`GelbrichLQG.lean`](Papers/arxiv_2606_03383/GelbrichLQG.lean) | Section 5.2, B.4 | Restricted Gelbrich balls, product covariance process measurability, quantitative Gelbrich Hausdorff stability, convergence of Gelbrich balls, LQG Riccati/Kalman objective |
| [`StatementNotes.lean`](Papers/arxiv_2606_03383/StatementNotes.lean) | Sections 3–5, B | Compiling counterexamples for all six repairable source statement discrepancies documented in `## Formalization Notes` |
| [`NonVacuityWitnesses.lean`](Papers/arxiv_2606_03383/NonVacuityWitnesses.lean) | Sections 3–5, B | Non-degenerate multidimensional stochastic joint non-vacuity witnesses for the headline convergence and Gelbrich-ball theorems |
