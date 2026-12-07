# A Simple Trigonometric Classification of Quintic Roots (`arXiv:2603.28352`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sawon Pratiher, *"A Simple Trigonometric Classification of Quintic Roots"* (`arXiv:2603.28352`).

## Formalization Notes

The notes below record four minor mathematical discrepancies identified while formalizing Sawon Pratiher, *"A Simple Trigonometric Classification of Quintic Roots"* (`arXiv:2603.28352`, `quintic_arxiv.tex`), together with Lean counterexamples and amended statements.

### 1. Section 2.1 (Line 49): Sign of the Tschirnhaus Depression Shift

- **Source statement**: Section 2.1 states that every monic quintic $z^5 + a_4 z^4 + a_3 z^3 + a_2 z^2 + a_1 z + a_0 = 0$ is converted to depressed form (with no fourth-degree term) by the Tschirnhaus substitution $t = z - a_4 / 5$.
- **Note**: Substituting $z = t + a_4 / 5$ (from $t = z - a_4 / 5$) expands $(t + a_4 / 5)^5 + a_4(t + a_4 / 5)^4 + \cdots$ to a polynomial whose $t^4$ coefficient is $2 a_4$ rather than $0$.
- **Lean counterexample & repair** ([Reduction.lean](Papers/arxiv_2603_28352/Reduction.lean)):
  - `Papers.arxiv_2603_28352.coeff_four_monicQuintic_comp_add` proves that substituting $z = t + a_4 / 5$ leaves $t^4$ coefficient $2 a_4$, and `Papers.arxiv_2603_28352.tschirnhaus_neg_shift_counterexample` evaluates $z^5 + 5 z^4$ at $z = t + 1$ to obtain $t^4$ coefficient $10 \ne 0$.
  - `Papers.arxiv_2603_28352.tschirnhausDepress` uses the opposite sign $t = z + a_4 / 5$ (i.e., $z = t - a_4 / 5$), which annihilates the $t^4$ coefficient (`coeff_four_tschirnhausDepress`) and preserves roots (`eval_tschirnhausDepress_iff`).

### 2. Section 2.5 (Lines 142–143): Necessity Condition for Exterior Roots

- **Source statement**: Prior to restricting to the generic case in Proposition 6, Section 2.5 states unconditionally that $P$ has at least one root on $(u, \infty)$ if and only if $P(u) < 0$ ($f(0) < 0$), and at least one root on $(-\infty, -u)$ if and only if $P(-u) > 0$ ($f(\pi) > 0$).
- **Note**: While $f(0) < 0$ is sufficient for a root in $(u, \infty)$ and $f(\pi) > 0$ is sufficient for a root in $(-\infty, -u)$, the converse holds only when the half-line carries at most one root and $f(0), f(\pi) \ne 0$ (as stated in Proposition 6). When a half-line contains two roots, $P$ can cross zero twice without changing sign at $\pm u$.
- **Lean counterexamples & repair** ([ExteriorAndCritical.lean](Papers/arxiv_2603_28352/ExteriorAndCritical.lean)):
  - `Papers.arxiv_2603_28352.counterexample_exterior_right_pos_f_zero` exhibits $(m, n, p, q) = (-5, 0, -336, 702)$ ($u = 2$), which has $f(0) = 11 > 0$ yet possesses two distinct roots in $(2, 4) \subset (u, \infty)$.
  - `Papers.arxiv_2603_28352.counterexample_exterior_left_neg_f_pi` exhibits $(m, n, p, q) = (-5, 0, -336, -702)$, which has $f(\pi) = -11 < 0$ yet possesses two distinct roots in $(-4, -2) \subset (-\infty, -u)$.
  - `Papers.arxiv_2603_28352.counterexample_exterior_boundary_zero` exhibits $(m, n, p, q) = (-5, 0, -116, 240)$, which has $f(0) = 0$ yet possesses a unique simple root $t = 3 \in (2, \infty)$.
  - `Papers.arxiv_2603_28352.exists_root_Ioi_of_quinticTrigF_zero_lt_zero` and `exists_root_Iio_of_quinticTrigF_pi_gt_zero` formalize the unconditional sufficiency directions, while `exteriorPosRootCount_eq_one_iff_of_le_one`, `exteriorNegRootCount_eq_one_iff_of_le_one`, and `exteriorRootCount_eq_indicators` formalize the generic equivalences.

### 3. Section 3, Remark 8 (Line 177): Discriminant Factor in the Biquadratic Formula

- **Source statement**: For $\alpha = 0$, the critical-point equation $80 x^4 - 60 x^2 + (\beta + 5) = 0$ is written with the closed-form solution $x^2 = (3 \pm \sqrt{9 - (\beta + 5)}) / 8$.
- **Note**: Completing the square $80 x^4 - 60 x^2 + (\beta + 5) = \frac{5}{4}((8 x^2 - 3)^2 - (9 - \frac{4}{5}(\beta + 5)))$ shows that the discriminant term is $9 - 4(\beta + 5)/5$ rather than $9 - (\beta + 5)$.
- **Lean counterexamples & repair** ([SpecialCases.lean](Papers/arxiv_2603_28352/SpecialCases.lean)):
  - `Papers.arxiv_2603_28352.counterexample_biquadratic_printed_plus` and `counterexample_biquadratic_printed_minus` verify that at $\beta = 0$, the printed candidates $x = \sqrt{5/8}$ and $x = \sqrt{1/8}$ both lie in $(-1, 1)$ yet evaluate $80 x^4 - 60 x^2 + 5$ to $-5/4 \ne 0$.
  - `Papers.arxiv_2603_28352.biquadratic_crit_eq_zero_iff` and `biquadratic_crit_roots_in_Ioo_iff` establish the exact characterization with $9 - 4(\beta + 5)/5$.

### 4. Section 7 (Line 293): Cubic Sign in the Hyperbolic Cosine Remark

- **Source statement**: Section 7 remarks that for $m \ge 0$, substituting $t = v \cosh \phi$ with $v = 2\sqrt{m/5}$ could in principle match the $\cosh^3 \phi$ coefficient via $16 \cosh^5 \phi - 20 \cosh^3 \phi + 5 \cosh \phi = \cosh(5\phi)$.
- **Note**: For $m > 0$ and $v = 2\sqrt{m/5}$, the rescaled cubic coefficient is $16 m / v^2 = +20$, which has the opposite sign to $-20 \cosh^3 \phi$ in the $\cosh(5\phi)$ identity.
- **Lean counterexamples & repair** ([SpecialCases.lean](Papers/arxiv_2603_28352/SpecialCases.lean)):
  - `Papers.arxiv_2603_28352.eval_hypScaleV_mul_cosh_eq` and `quinticHypF_ne_eval` prove that for $m > 0$, the rescaled quintic at $t = v \cosh \phi$ equals `quinticHypF m n p q φ + 40 * Real.cosh φ ^ 3` and therefore never matches `quinticHypF m n p q φ`.
  - `Papers.arxiv_2603_28352.chebyshev_five_sinh` and `quinticHypSinhF_eq_eval` prove that substituting $t = v \sinh \phi$ matches $+m t^3$ via $16 \sinh^5 \phi + 20 \sinh^3 \phi + 5 \sinh \phi = \sinh(5\phi)$.

## Source & Attribution

- **Title**: *A Simple Trigonometric Classification of Quintic Roots*
- **Author(s)**: Sawon Pratiher
- **Copyright**: Copyright © 2026 Sawon Pratiher (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.28352v1 (`arXiv:2603.28352v1`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Overview

This formalization covers all definitions, propositions, lemmas, theorems, corollaries, remarks, worked examples, and higher-degree comparisons in `arXiv:2603.28352`, proved in Lean 4 (`v4.36.0`) using Mathlib under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms. All declarations live inside `namespace Papers.arxiv_2603_28352` and are re-exported from [Papers/arxiv-2603.28352.lean](Papers/arxiv_2603_28352/).

Four minor statement discrepancies in the preprint—concerning the sign of the Tschirnhaus depression shift in Section 2.1, the generic hypothesis in the exterior-root equivalence in Section 2.5, a missing factor of $4/5$ in the biquadratic critical-point discriminant in Remark 8, and the sign of the cubic term in the hyperbolic cosine remark in Section 7—are documented with formal counterexamples and amended statements in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section | Content | Lean Module |
|:--- |:--- |:--- |
| Section 1 | Real root count parity ($N_{\mathrm{real}} \in \{1, 3, 5\}$) | [Classification.lean](Papers/arxiv_2603_28352/Classification.lean) |
| Sections 2.1–2.4 | Tschirnhaus depression, Vieta's root sum, $T_5(\cos\theta) = \cos(5\theta)$, substitution $t = u\cos\theta$ ($m < 0$), interior bijection, endpoint identities | [Reduction.lean](Papers/arxiv_2603_28352/Reduction.lean) |
| Section 2.5 | Third-derivative positivity $P'''(t) > 0$ for $\lvert t\rvert > u$, bound of at most $3$ roots per exterior half-line, generic exterior root count $N_{\mathrm{ext}} = \mathbf{1}_{f(0)<0} + \mathbf{1}_{f(\pi)>0}$ | [ExteriorAndCritical.lean](Papers/arxiv_2603_28352/ExteriorAndCritical.lean) |
| Section 3 | Critical-point reduction to $80x^4 - 60x^2 + 2\alpha x + (\beta + 5) = 0$, bounds of $\le 4$ interior critical points and $\le 5$ interior zeros, global bound $\lvert f(\theta) - \gamma\rvert \le \lvert\alpha\rvert + \lvert\beta\rvert + 1$ | [ExteriorAndCritical.lean](Papers/arxiv_2603_28352/ExteriorAndCritical.lean) |
| Section 3 (Remark 8) & Section 6 | Closed-form biquadratic solver for $n = 0$ ($\alpha = 0$) | [SpecialCases.lean](Papers/arxiv_2603_28352/SpecialCases.lean) |
| Section 4 & Section 4.1 | Classification theorems for $5$, $3$, and $1$ real roots and generic decision procedure | [Classification.lean](Papers/arxiv_2603_28352/Classification.lean) |
| Section 5 | Worked quintic examples: $t^5 - 5t^3 + 5t$ ($5$ real), $t^5 - 5t^3 + t - 5$ ($3$ real), and $t^5 - 5t^3 + t^2 + 2t + 5$ ($1$ real) | [Examples.lean](Papers/arxiv_2603_28352/Examples.lean) |
| Section 7 | Hyperbolic substitutions and degeneracy analysis for $m \ge 0$ | [SpecialCases.lean](Papers/arxiv_2603_28352/SpecialCases.lean) |
| Sections 8 & 9 | Quartic trigonometric reduction and general degree-$d$ Chebyshev cancellation | [Examples.lean](Papers/arxiv_2603_28352/Examples.lean) |
