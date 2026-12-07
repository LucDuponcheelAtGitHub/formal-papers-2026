# Radial symmetry of positive solutions of an integral system associated with the reversed Stein-Weiss inequality (`arXiv:2607.05922`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Tiantian Zhou and Yutian Lei, *"Radial symmetry of positive solutions of an integral system associated with the reversed Stein-Weiss inequality"* (`arXiv:2607.05922`, `math.AP`), proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Mathematical Overview

For $n \ge 1$, $\Lambda > 0$, $p_1, p_2 > 1$, and weights $\alpha, \beta \ge 0$, the paper studies positive $L^\infty_{\mathrm{loc}}(\mathbb{R}^n)$ solution pairs $(u, v)$ of the Euler–Lagrange integral system associated with the reversed Stein–Weiss inequality:
$$u(x) = \int_{\mathbb{R}^n} |x|^\alpha |x - y|^\Lambda v(y)^{-p_2} |y|^\beta \, dy, \qquad v(x) = \int_{\mathbb{R}^n} |x|^\beta |x - y|^\Lambda u(y)^{-p_1} |y|^\alpha \, dy.$$
Using the deweighted auxiliary functions $t(x) = |x|^{-\alpha} u(x)$, $s(x) = |x|^{-\beta} v(x)$, and $w(x) = |x|^{-\alpha/p_1} u(x)$ together with the method of moving planes in integral form, the formalization establishes:

1. **Global weighted integrability, growth bounds, and asymptotics (Lemma 2.1)**: global Lebesgue integrability of $(1 + \|y\|^\Lambda) v(y)^{-p_2} \|y\|^\beta$ and $(1 + \|y\|^\Lambda) u(y)^{-p_1} \|y\|^\alpha$, a.e.-to-everywhere continuous regularization, two-sided polynomial bounds $C^{-1}(1 + \|x\|^\Lambda) \le t(x), s(x) \le C(1 + \|x\|^\Lambda)$, and exact limits at infinity.
2. **Continuity, differentiability, and gradient formulas (Lemma 2.2)**: continuity of $t, s, u, v, w$ on $\mathbb{R}^n$, differentiability of $t$ and $s$ on $\mathbb{R}^n \setminus \{0\}$, and dominated-convergence / singular-cutoff integral formulas for $\nabla t(x)$ and $\nabla s(x)$ across both $\Lambda > 1$ and $0 < \Lambda \le 1$.
3. **Pointwise gradient estimates (Lemma 2.3)**: quantitative bounds on $\|\nabla t(x)\|$ and $\|\nabla s(x)\|$ near the origin $B_{h_0}(0) \setminus \{0\}$, on the intermediate annulus $B_{R_0}(0) \setminus B_{h_0}(0)$, and in the exterior region $\mathbb{R}^n \setminus B_{R_0}(0)$.
4. **Moving-plane reflection identities and radial symmetry (Lemma 2.4 & Theorem 1.1)**: half-space kernel-difference identities, a uniform weighted-$L^\infty$ small-volume contraction principle, moving-plane continuation from $-\infty$ to $0$ under $0 < \alpha + \beta$, and radial symmetry and radial monotonicity about the origin.
5. **Non-vacuity witness and boundary counterexample**: explicit closed-form radial solution `steinWeissRadialWitness` for $0 < \alpha + \beta$, and explicit shifted-bubble solution `steinWeissShiftedBubble` showing that Theorem 1.1 fails when $\alpha = \beta = 0$ (see `## Formalization Notes`).

## Module Map

- [`Papers/arxiv_2607_05922.lean`](Papers/arxiv_2607_05922/) — root export importing all formalization modules.
- [`Papers/arxiv_2607_05922/Defs.lean`](Papers/arxiv_2607_05922/Defs.lean) — `MemLocLinfty`, `reversedSteinWeissPot`, `IsAEPositiveSteinWeissSolution`, `IsPositiveSteinWeissSolution`, and auxiliary functions `steinWeissAuxT`, `steinWeissAuxS`, `steinWeissAuxW`.
- [`Papers/arxiv_2607_05922/MovingPlaneGeom.lean`](Papers/arxiv_2607_05922/MovingPlaneGeom.lean) — hyperplane reflections `movingPlane`, `movingHalfSpace`, `reflectMovingPlane`, `movingGreenDiff`, measure preservation, half-space integral splitting, and radial symmetry/monotonicity criteria.
- [`Papers/arxiv_2607_05922/Integrability.lean`](Papers/arxiv_2607_05922/Integrability.lean) — Lemma 2.1 ((2.1)–(2.2)): global weighted $L^1$ integrability, integral positivity, and uniform two-sided potential growth bounds.
- [`Papers/arxiv_2607_05922/Asymptotics.lean`](Papers/arxiv_2607_05922/Asymptotics.lean) — a.e.-to-pointwise continuous regularization, Lemma 2.1 ((2.3)) exact limits at infinity, Lemma 2.2 continuity on $\mathbb{R}^n$, and Lemma 2.4 reflected kernel-difference identities.
- [`Papers/arxiv_2607_05922/Differentiability.lean`](Papers/arxiv_2607_05922/Differentiability.lean) — parameter inequality (2.6), Riesz-kernel gradients, global gradient-kernel integrability, and Lemma 2.2 ((2.4)–(2.5)) differentiability and integral gradient formulas on $\mathbb{R}^n \setminus \{0\}$.
- [`Papers/arxiv_2607_05922/GradientBounds.lean`](Papers/arxiv_2607_05922/GradientBounds.lean) — Lemma 2.3 ((2.10)): quantitative bounds on $\|\nabla t(x)\|$ and $\|\nabla s(x)\|$ near the origin, on intermediate annuli, and at infinity.
- [`Papers/arxiv_2607_05922/MovingPlanes.lean`](Papers/arxiv_2607_05922/MovingPlanes.lean) — Theorem 1.1: weighted-$L^\infty$ small-volume contraction, Steps 1–4 of the method of moving planes, and pointwise and a.e. radial symmetry and radial monotonicity under $0 < \alpha + \beta$.
- [`Papers/arxiv_2607_05922/RadialWitness.lean`](Papers/arxiv_2607_05922/RadialWitness.lean) — closed-form radial solution witness `steinWeissRadialWitness` on $\mathbb{R}^2$ ($\alpha = \beta = 1$, $p_1 = p_2 = 2$, $\Lambda = 2$).
- [`Papers/arxiv_2607_05922/ShiftedBubble.lean`](Papers/arxiv_2607_05922/ShiftedBubble.lean) — closed-form shifted-bubble boundary counterexample `steinWeissShiftedBubble` on $\mathbb{R}^2$ ($\alpha = \beta = 0$, $p_1 = p_2 = 3$, $\Lambda = 2$).

## Scope

- All declarations reside strictly inside `namespace Papers.arxiv_2607_05922` and build on `Mathlib` and `TauCeti` carriers (`EuclideanSpace ℝ (Fin n)`, `MeasureTheory.volume`, `Function.IsRadial`, `TauCeti.MeasureTheory.Integral.NormRpow`, `TauCeti.Analysis.InnerProductSpace.NormPow`).
- Every theorem and counterexample is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.
- Theorem 1.1 requires the sharp non-degeneracy condition $0 < \alpha + \beta$; see `## Formalization Notes` for the counterexample at $\alpha = \beta = 0$.

## Formalization Notes

### 1. Missing non-degeneracy hypothesis (`0 < α + β`) in Theorem 1.1

- **Location in source**: `arXiv:2607.05922` (`20245.tex`), Section 1, Theorem 1.1, parameter conditions `(1.13)`–`(1.14)`, and Section 3, Step 3.
- **Statement in source**: Theorem 1.1 states that any positive solution pair $(u, v)$ of the reversed Stein–Weiss Euler–Lagrange integral system `(1.12)` satisfying
  $$n \ge 1, \quad \Lambda > 0, \quad \min\{p_1, p_2\} > 1, \quad 0 \le \alpha < \frac{n}{p_1 - 1}, \quad 0 \le \beta < \frac{n}{p_2 - 1},$$
  and
  $$\frac{1}{p_1 - 1} + \frac{1}{p_2 - 1} \le \frac{\alpha + \beta + \Lambda}{n}$$
  is radially symmetric and increasing about the origin.
- **Mathematical issue**: When $\alpha = 0$ and $\beta = 0$, the weights $|x|^\alpha$, $|y|^\beta$, $|x|^\beta$, and $|y|^\alpha$ in `(1.12)` are identically $1$, so the integral system reduces to the unweighted reversed Hardy–Littlewood–Sobolev Euler–Lagrange system `(1.8)`, which is invariant under spatial translations $x \mapsto x - x_0$ for arbitrary centers $x_0 \in \mathbb{R}^n$. Consequently, solutions need not be symmetric or monotone about the origin. (In the source paper, Lemma 2.1 assumes $\alpha, \beta > 0$, and Step 3 of the proof of Theorem 1.1 relies on strict positivity of at least one weight exponent so that $|y_{\lambda_0}|^{(1-p_2)\beta} - |y|^{(1-p_2)\beta} > 0$ or $|x|^{(1/p_1-1)\alpha} - |x_{\lambda_0}|^{(1/p_1-1)\alpha} < 0$ when $\lambda_0 < 0$.)
- **Formalized counterexample**: In `Papers/arxiv_2607_05922/ShiftedBubble.lean`, for $n = 2$, $\alpha = \beta = 0$, $p_1 = p_2 = 3$, and $\Lambda = 2$, the shifted-bubble pair
  $$u(x) = v(x) = \left(\frac{\pi}{2}\right)^{1/4} \left(1 + \|x - e_1\|^2\right)$$
  (`Papers.arxiv_2607_05922.steinWeissShiftedBubble`, centered at $e_1 = (1, 0)$) is proved to satisfy every printed parameter inequality in `(1.13)`–`(1.14)` and to solve `(1.12)` pointwise and almost everywhere (`isPositiveSteinWeissSolution_steinWeissShiftedBubble`, `isAEPositiveSteinWeissSolution_steinWeissShiftedBubble`), while failing origin-centered radial symmetry and radial monotonicity both pointwise (`steinWeissShiftedBubble_not_radialSymm`, `steinWeissShiftedBubble_not_radialMono`) and up to Lebesgue null sets (`steinWeissShiftedBubble_not_ae_radialSymm`, `steinWeissShiftedBubble_not_ae_radialMono`, `steinWeissShiftedBubble_counterexample`).
- **Formalization**: Requiring $0 < \alpha + \beta$ (equivalently, $\alpha > 0$ or $\beta > 0$ given $\alpha, \beta \ge 0$) excludes the translation-invariant $\alpha = \beta = 0$ case while permitting one weight exponent to vanish. Under $0 < \alpha + \beta$, Theorem 1.1 holds in full (`IsPositiveSteinWeissSolution.radialSymm_and_radialMono` and `IsAEPositiveSteinWeissSolution.exists_radialSymm_and_radialMono` in `Papers/arxiv_2607_05922/MovingPlanes.lean`), and `steinWeissRadialWitness` in `Papers/arxiv_2607_05922/RadialWitness.lean` provides an explicit non-degenerate radial solution ($n = 2$, $\alpha = \beta = 1$, $p_1 = p_2 = 2$, $\Lambda = 2$).

## Source & Attribution

- **Title**: *Radial symmetry of positive solutions of an integral system associated with the reversed Stein-Weiss inequality*
- **Author(s)**: Tiantian Zhou, Yutian Lei
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2607.05922 (`arXiv:2607.05922v1`); arXiv math.AP (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
