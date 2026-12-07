# Lucas-Pantograph Type Exponential, Trigonometric, and Hyperbolic Functions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ronald Orozco López, *Lucas-Pantograph Type Exponential, Trigonometric,
and Hyperbolic Functions*, `arXiv:2601.15272v1` (submitted `2026-01-21`,
https://arxiv.org/abs/2601.15272).

## Scope

All definitions, propositions, theorems, corollaries, examples, and counterexamples in
`Papers.arxiv_2601_15272` and its companion `PaperLib` module
`PaperLib.Algebra.LinearRecurrence.LucasBinomial` are verified under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero open-conjecture
hypotheses. Thirteen typographical or algebraic discrepancies in the compiled preprint
`arXiv:2601.15272v1` are documented with compiling genuine-carrier counterexamples and sharp
repaired statements in [Formalization Notes](#formalization-notes) and [`Errata.lean`](Papers/arxiv_2601_15272/Errata.lean).

## Canonical Shared Carriers

The formalization states all objects on shared `Mathlib`, `TauCeti`, and `PaperLib` carriers:

- **Lucas & Horadam sequences**: `LinearRecurrence.lucasU`, `LinearRecurrence.lucasV`
  (`PaperLib.Algebra.LinearRecurrence.Lucas`), and `LinearRecurrence.horadam`
  (`PaperLib.Algebra.LinearRecurrence.Horadam`), matching the paper's recurrence
  `{n+2}_{s,t} = s {n+1}_{s,t} + t {n}_{s,t}` via `(p, q) = (s, -t)`.
- **Lucastorials & Lucasnomials**: `LinearRecurrence.lucasFactorial`,
  `LinearRecurrence.lucasBinomRoots`, and `LinearRecurrence.lucasBinom`
  (`PaperLib.Algebra.LinearRecurrence.LucasBinomial`), bridged to `QAnalogue.qInt`,
  `QAnalogue.qFactorial`, and `QAnalogue.qBinom` (`PaperLib.RingTheory.HabiroRing.QAnalogue`).
- **Quantum calculus & complex analysis**: `QCalculus.qDeriv` and `QCalculus.jacksonIntegral`
  (`PaperLib.Analysis.QCalculus.Basic`), principal complex square root `Complex.sqrt`
  (`TauCeti.Analysis.Complex.Sqrt`), and `Mathlib` complex differentiability (`Differentiable`,
  `HasDerivAt`, `deriv`) and infinite series (`Summable`, `tsum`).

## Module Map

- [`Papers/arxiv_2601_15272.lean`](Papers/arxiv_2601_15272/): Umbrella module re-exporting all
  paper submodules inside `namespace Papers.arxiv_2601_15272`.
- [`Calculus.lean`](Papers/arxiv_2601_15272/Calculus.lean) (**Section 2**): Characteristic roots `lucasRootPlus` (`φ`) and
  `lucasRootMinus` (`ϕ`), `RegularLucasParams`, distinct-root and parabolic Binet formulas
  (`lucasU_binet_distinct`, `lucasU_binet_parabolic`, `lucasU_binet_eq`), Lucas-Pascal recurrences,
  the Lucas derivative `lucasDeriv` / `lucasDerivST` (bridged to `QCalculus.qDeriv`), monomial,
  product, and quotient rules, the Lucas integral `lucasIntegral` / `lucasIntegralInterval`
  (bridged to `QCalculus.jacksonIntegral`), the Fundamental Theorem of Lucas-calculus (both under
  `ContinuousAt F 0` and under `DifferentiableAt 𝕜 F 0`), and Lucas integration by parts.
- [`DeformedBinomial.lean`](Papers/arxiv_2601_15272/DeformedBinomial.lean) (**Sections 1 & 3**): Quadratic binomial
  identities (`choose_two_add`, `choose_two_sub_int`), `(u, v)`-deformed Lucasnomial polynomials
  `lucasBinomAdd` and `lucasBinomSub`, analytic limits as `u → 0` and/or `v → 0`, compensated
  `(a * s, a ^ 2 * t)` scaling (`lucasBinomAdd_scale_all`), explicit evaluations for `n = 0..4`, the
  `(φ, ϕ)`-product formula (`lucasBinomAdd_roots_eq_prod`), Theorems 1–3, the deformed Lucasnomial
  zero `lucasBinomZero`, `u`-deformed multinomial numbers `lucasMultinom` / `lucasMultinomConst`
  (with explicit multi-index sum `lucasMultinom_eq_sum_antidiagonalTuple` and two-sided triple
  identity), and the Cauchy product `lucasSeqExp_mul_lucasSeqExp`.
- [`Exponential.lean`](Papers/arxiv_2601_15272/Exponential.lean) (**Section 4, Part I**): Power-series complex and Lucas
  differentiation, the Lucas-Pantograph exponential `lucasExp` and specializations (`lucasExpOne`,
  `lucasExpNegT`, `lucasExpPlus`, `lucasExpMinus`, plus the classical `(s, t) = (2, -1)` Pantograph
  specialization and its ODE `hasDerivAt_lucasExp_two_neg_one` / `deriv_lucasExp_two_neg_one`),
  entire convergence for `‖u‖ < ‖φ‖` and disk convergence for `‖u‖ ≤ ‖φ‖`, proportional
  functional-differential equation, definite Lucas-antiderivative, and Theorem 4
  (`iterate_lucasDerivST_lucasExp`).
- [`ExponentialBinomial.lean`](Papers/arxiv_2601_15272/ExponentialBinomial.lean) (**Section 4, Part II**): `(u, v)`-binomial
  Lucas exponential `lucasExpBinomAdd` and its factorizations `lucasExpBinomAdd_eq_mul` and
  `lucasExpBinomAdd_roots_eq_lucasExpPlus_mul_minus`, Proposition 1 (including
  `lucasExpPlus_mul_lucasExpMinus_neg_eq_one`), Theorems 5–6 (proportional functional-differential
  equation, integration by parts, and characteristic-root antiderivative), and Proposition 2
  (`lucasExpMultinom_eq_prod`).
- [`Trigonometric.lean`](Papers/arxiv_2601_15272/Trigonometric.lean) (**Sections 5.1–5.3**): `lucasSin`, `lucasCos`,
  `lucasTan`, `lucasCot`, `lucasSec`, `lucasCsc` and their canonical and `q`-calculus
  specializations, Theorem 7 (Lucas derivatives of all six functions), Corollary 1 (second-order
  proportional functional equation), Theorem 8 (Lucas-Pantograph-Euler formulas and Euler
  inversions), Theorem 9, and Proposition 3 (parity).
- [`TrigonometricIdentities.lean`](Papers/arxiv_2601_15272/TrigonometricIdentities.lean) (**Section 5.4**): `(u, v)`-binomial
  and `u`-multinomial trigonometric-Lucas functions (`lucasSinBinomAdd`, `lucasCosBinomAdd`,
  `lucasTanBinomAdd`, `lucasSinMultinom`, `lucasCosMultinom`, `lucasSinMultinomBinomAdd`,
  `lucasCosMultinomBinomAdd`, and difference/reciprocal counterparts), Theorems 10–16, and
  Corollary 2.
- [`TrigonometricPythagorean.lean`](Papers/arxiv_2601_15272/TrigonometricPythagorean.lean) (**Sections 5.5–5.8**):
  Corollary 3 (Lucas-Pythagorean identities), normalized functions `lucasSinTilde`..`lucasCscTilde`
  and their unit Pythagorean identities, Corollary 4 (double-angle formulas), Theorem 17 (special
  values at zeros `π_u` of `lucasSin`), an explicit zero witness `exists_lucasPi_three_neg_two` in
  `(4, 5)` for `(s, t) = (3, -2)`, and Corollary 5 (`π_u`-translation and exact periodicity of
  `lucasTanMultinomBinomAdd` and `lucasCotMultinomBinomAdd`).
- [`Hyperbolic.lean`](Papers/arxiv_2601_15272/Hyperbolic.lean) (**Section 6**): `lucasSinh`, `lucasCosh`, `lucasTanh`,
  `lucasCoth`, `lucasSech`, `lucasCsch`, Theorem 18 (imaginary-argument and negative-parameter
  bridges to trigonometric-Lucas functions), `(u, v)`-binomial hyperbolic functions, and Theorems
  19–21 (hyperbolic addition and subtraction formulas).
- [`Errata.lean`](Papers/arxiv_2601_15272/Errata.lean): Compiling counterexamples on `ℂ` under all standing assumptions for
  each item in [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Lucas-Pantograph Type Exponential, Trigonometric, and Hyperbolic Functions*
- **Author(s)**: Ronald Orozco López
- **Copyright**: Copyright © 2026 Ronald Orozco López (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.15272 (`arXiv:2601.15272v1`, `arXiv:2601.15272`, submitted `2026-01-21`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

This document records mathematical discrepancies identified in the compiled preprint
Ronald Orozco López, *Lucas-Pantograph Type Exponential, Trigonometric, and Hyperbolic Functions*,
`arXiv:2601.15272v1` (`main.tex`, submitted `2026-01-21`). Each
entry cites the exact compiled location, provides a compiling counterexample on `ℂ` satisfying the
standing assumptions (`s ≠ 0`, `t ≠ 0`, nonzero deformation parameters, convergent series, and
nonvanishing denominators) in `Papers/arxiv_2601_15272/Errata.lean`, and identifies the repaired
statement proved in the formalization.

1. **Section 2.3, Equation (19) (`main.tex` line 247)**
   - **Printed statement**: Defines the Lucas integral
     `∫_0^a f(x) d_{s,t} x = (φ - ϕ) a ∑_{k=0}^∞ (ϕ^k / φ^{k+1}) f((ϕ^k / φ^{k+1}) a)` under the
     condition `|ϕ / φ| > 1`.
   - **Discrepancy**: When `|ϕ / φ| > 1`, the geometric weights `ϕ^k / φ^{k+1}` grow exponentially
     in magnitude, so the series fails to converge even for the constant function `f(x) = 1` at
     `a = 1`.
   - **Counterexample**: `Papers.arxiv_2601_15272.errata_sec2_3_eq19_not_summable` (`s = -1`,
     `t = 2`, with defined characteristic roots `φ = lucasRootPlus (-1) 2 = 1` and
     `ϕ = lucasRootMinus (-1) 2 = -2`, so `|ϕ / φ| = 2 > 1`, `a = 1`, `f = 1`).
   - **Repaired statement**: Convergence requires `|ϕ / φ| < 1` (`‖ϕ‖ < ‖φ‖`), used throughout
     `Papers.arxiv_2601_15272.lucasIntegral_of_continuousAt_zero`,
     `Papers.arxiv_2601_15272.lucasIntegral_lucasDeriv_of_continuousAt_zero`,
     `Papers.arxiv_2601_15272.lucasIntegral_lucasDeriv_of_differentiableAt_zero`, and
     `Papers.arxiv_2601_15272.lucasIntegral_ibp` in `Papers/arxiv_2601_15272/Calculus.lean`
     (symmetric to `|φ / ϕ| < 1` in Equation (20), line 248).

2. **Section 3.1, Theorem 1(2) (`main.tex` line 317)**
   - **Printed statement**: `(x ⊕_{-u,-v} y)_{s,t}^{(2n+1)} = (-1)^n (x ⊕_{u,v} y)_{s,t}^{(n)}`.
   - **Discrepancy**: The right-hand side writes degree `(n)` instead of `(2n + 1)` (as shown by
     the paper's own proof at lines 323–328).
   - **Counterexample**: `Papers.arxiv_2601_15272.errata_thm1_item2_lhs_degree` (`s = 3`,
     `t = -2`, `u = 1`, `v = 1`, `x = 2`, `y = 0`, `n = 1`, giving `-8 ≠ -2`).
   - **Repaired statement**: `(x ⊕_{-u,-v} y)_{s,t}^{(2n+1)} = (-1)^n (x ⊕_{u,v} y)_{s,t}^{(2n+1)}`,
     proved as `Papers.arxiv_2601_15272.lucasBinomAdd_neg_odd` in
     `Papers/arxiv_2601_15272/DeformedBinomial.lean`.

3. **Section 3.1, Theorem 2(3) (`main.tex` line 336)**
   - **Printed statement**: `(x ⊕_{au,av} y)_{s,t}^{(n)} = a^{\binom{n}{2}} (x ⊕_{u,v} y)_{s,t}^{(n)}`.
   - **Discrepancy**: The `k`-th summand carries `a^{\binom{n-k}{2} + \binom{k}{2}}` rather than a
     uniform factor `a^{\binom{n}{2}}`; since `\binom{n-k}{2} + \binom{k}{2} = \binom{n}{2} - k(n - k)`,
     interior terms (`1 ≤ k ≤ n - 1`) have strictly smaller exponent of `a` for `n ≥ 2`.
   - **Counterexample**: `Papers.arxiv_2601_15272.errata_thm2_item3_uniform_power` (`s = 3`,
     `t = -2`, `u = 1`, `v = 1`, `a = 2`, `x = 1`, `y = 1`, `n = 2`, giving `7 ≠ 10`).
   - **Repaired statement**: Keeping explicit summand weights `a^{\binom{n-k}{2}} b^{\binom{k}{2}}`
     is proved as `Papers.arxiv_2601_15272.lucasBinomAdd_scale_params`, and rescaling
     `(u, v) ↦ (au, av)` together with compensating rescaling `(s, t) ↦ (as, a^2 t)` (`a ≠ 0`)
     is proved as `Papers.arxiv_2601_15272.lucasBinomAdd_scale_all`, both in
     `Papers/arxiv_2601_15272/DeformedBinomial.lean`.

4. **Section 3.2, Definition Equation (30) (`main.tex` line 422)**
   - **Printed statement**: `\overline{1}_{(u_1,u_2)}^{(n)} = (1 ⊕_{u_1,u_2} 0)_{s,t}^{(n)} = (0 ⊕_{u_1,u_2} 1)_{s,t}^{(n)} = 1`
     for all `n ≥ 1`.
   - **Discrepancy**: By Theorem 2(6)–(7), `(1 ⊕_{u_1,u_2} 0)_{s,t}^{(n)} = u_1^{\binom{n}{2}}`
     and `(0 ⊕_{u_1,u_2} 1)_{s,t}^{(n)} = u_2^{\binom{n}{2}}`, while the general multinomial sum
     (line 430) at `m = 1` gives `\overline{1}_{(u_1)}^{(n)} = u_1^{\binom{n}{2}}`; for `n ≥ 2`
     these depend non-trivially on `u_1` and `u_2` and do not equal `1` unless `u_1^{\binom{n}{2}} = 1`.
   - **Counterexample**: `Papers.arxiv_2601_15272.errata_sec3_2_eq30_singleton` (`s = 3`,
     `t = -2`, `u_1 = 1/2`, `u_2 = 3/2`, `n = 2`, where the expressions evaluate to `1/2`, `3/2`,
     and `1`).
   - **Repaired statement**: `\overline{1}_{(u_1)}^{(n)} = u_1^{\binom{n}{2}}`, proved as
     `Papers.arxiv_2601_15272.lucasMultinom_singleton` in
     `Papers/arxiv_2601_15272/DeformedBinomial.lean`.

5. **Section 4, Proposition 1, Equation (44) (`main.tex` line 500)**
   - **Printed statement**: `\exp_{s,t}(-x, u) = \exp_{s,t}(\overline{0}_{u,v} x) / \exp_{s,t}(x, v)`.
   - **Discrepancy**: Because `(\overline{0}_{u,v} x)^{(n)} = (x ⊖_{u,v} x)_{s,t}^{(n)} = (x ⊕_{u,v} (-x))_{s,t}^{(n)}`,
     Definition 6 yields `\exp_{s,t}(\overline{0}_{u,v} x) = \exp_{s,t}(x, u) \exp_{s,t}(-x, v)`,
     in which `u` pairs with `+x` and `v` pairs with `-x`.
   - **Counterexample**: `Papers.arxiv_2601_15272.errata_prop1_eq44_swapped_params` (`s = 3`,
     `t = -2`, `u = 1`, `v = 1/2`).
   - **Repaired statement**: `\exp_{s,t}(-x, v) = \exp_{s,t}(\overline{0}_{u,v} x) / \exp_{s,t}(x, u)`
     (equivalently `\exp_{s,t}(-x, u) = \exp_{s,t}(\overline{0}_{v,u} x) / \exp_{s,t}(x, v)`),
     proved as `Papers.arxiv_2601_15272.lucasExp_neg_eq_div_lucasExpBinomZero_right` and
     `Papers.arxiv_2601_15272.lucasExp_neg_eq_div_lucasExpBinomZero_left` in
     `Papers/arxiv_2601_15272/ExponentialBinomial.lean`.

6. **Section 4, Theorem 6(2), Equation (50) (`main.tex` lines 539–542)**
   - **Printed statement**: For `u = φ`, `v = ϕ`, `α ≠ φ`, `β ≠ -ϕ`,
     `∫ \exp_{s,t}((\alpha ⊕_{u,v} \beta) x) d_{s,t} x = \frac{\alpha \phi}{\alpha \phi + \beta \varphi} \exp_{s,t}((\frac{\alpha}{\varphi} ⊕ \frac{\beta}{\phi}) x)`.
   - **Discrepancy**: In the proof (lines 572–578), solving
     `(1 + \frac{\varphi \beta}{\alpha \phi}) I = \frac{\varphi}{\alpha} \exp_{s,t}((\frac{\alpha}{\varphi} ⊕ \frac{\beta}{\phi}) x)`
     multiplies `\frac{\varphi}{\alpha}` by `\frac{\alpha \phi}{\alpha \phi + \beta \varphi}`,
     canceling `α` and leaving numerator `φ ϕ = -t` rather than `α ϕ` (under nonvanishing
     denominator `α ϕ + β φ ≠ 0`).
   - **Counterexample**: `Papers.arxiv_2601_15272.errata_thm6_item2_eq50_prefactor` (`s = 3`,
     `t = -2`, `φ = 2`, `ϕ = 1`, `α = 1`, `β = 0`, where the Lucas derivative at `0` of the printed
     antiderivative is `1/2 ≠ 1`).
   - **Repaired statement**: Prefactor `(φ ϕ) / (α ϕ + β φ)` under `α ϕ + β φ ≠ 0`, proved in both
     antiderivative and definite-integral form as
     `Papers.arxiv_2601_15272.lucasDerivST_lucasExpBinomAdd_roots_antideriv` and
     `Papers.arxiv_2601_15272.lucasIntegral_lucasExpBinomAdd_roots_diag` in
     `Papers/arxiv_2601_15272/ExponentialBinomial.lean`.

7. **Section 5.1, Definition of `\mathrm{Cos}_{s,t}` (`main.tex` line 632)**
   - **Printed statement**: `\mathrm{Cos}_{s,t}(z) = \cos_{s,t}(x, 1) = \sum_{n=0}^\infty (-1)^n (-t)^{\binom{2n}{2}} \frac{z^{2n}}{\{2n\}_{s,t}!}`.
   - **Discrepancy**: The middle expression copies `\cos_{s,t}(x, 1)` from line 631 instead of
     `\cos_{s,t}(z, -t)`, which does not match the defining `(-t)^{\binom{2n}{2}}` series whenever
     `-t ≠ 1`.
   - **Counterexample**: `Papers.arxiv_2601_15272.errata_sec5_1_cos_neg_t_param` (`s = 11/4`,
     `t = -3/2`, `φ = 2`, `ϕ = 3/4`).
   - **Repaired statement**: `\mathrm{Cos}_{s,t}(z) = \cos_{s,t}(z, -t)`, formalized as
     `Papers.arxiv_2601_15272.lucasCosNegT` in `Papers/arxiv_2601_15272/Trigonometric.lean`.

8. **Section 5.1, `q`-Trigonometric Specializations (Equations (53)–(56), `main.tex` lines 640–647)**
   - **Printed statement**: Equates `\sin_{1,q}(x, \sqrt{q})`, `\cos_{1,q}(x, \sqrt{q})`,
     `\sin_{1,q}(x, q^2)`, and `\cos_{1,q}(x, q^2)` to non-alternating series with exponents
     `q^{\frac{1}{2}\binom{n}{2}}` and `q^{2\binom{n}{2}}` over `[2n+1]_q!` and `[2n]_q!`.
   - **Discrepancy**: First, `[m]_q!` arises from Lucas parameters `(s, t) = (1 + q, -q)` rather
     than `(1, q)`; second, the printed series omit the alternating sign `(-1)^n` and write
     `\binom{n}{2}` in place of `\binom{2n+1}{2}` (for sine) and `\binom{2n}{2}` (for cosine).
   - **Counterexample**: `Papers.arxiv_2601_15272.errata_sec5_1_q_trig_specializations` (`q = 1/4`,
     `x = 1/2`, for both `(s, t) = (1, q)` and `(s, t) = (1 + q, -q)`).
   - **Repaired statement**: `Papers.arxiv_2601_15272.lucasSin_qAnalogue_sqrt`,
     `Papers.arxiv_2601_15272.lucasCos_qAnalogue_sqrt`,
     `Papers.arxiv_2601_15272.lucasSin_qAnalogue_sq`, and
     `Papers.arxiv_2601_15272.lucasCos_qAnalogue_sq` in
     `Papers/arxiv_2601_15272/Trigonometric.lean`.

9. **Section 5.2, Cosine Euler Inversion (`main.tex` line 796)**
   - **Printed statement**: `\cos_{s,t}(x, u) = \frac{\exp_{s,t}(x, u) + \exp_{s,t}(-x, u)}{2}`.
   - **Discrepancy**: Averaging `\exp_{s,t}(x, u)` and `\exp_{s,t}(-x, u)` cancels odd powers
     without alternating signs, producing `\cosh_{s,t}(x, u) = \cos_{s,t}(x, -u)`; recovering
     `\cos_{s,t}(x, u)` from Theorem 8(2) requires parameter `-u`.
   - **Counterexample**: `Papers.arxiv_2601_15272.errata_sec5_2_cos_euler_sign` (`s = 3`,
     `t = -2`, `u = 1`).
   - **Repaired statement**: `\cos_{s,t}(x, u) = \frac{\exp_{s,t}(x, -u) + \exp_{s,t}(-x, -u)}{2}`,
     proved as `Papers.arxiv_2601_15272.lucasCos_eq_add_lucasExp_neg_param` in
     `Papers/arxiv_2601_15272/Trigonometric.lean`.

10. **Section 5.3, Proposition 3 (`main.tex` line 820)**
    - **Printed statement**: `\cot_{s,t}(-z, u) = \cot_{s,t}(z, u)`.
    - **Discrepancy**: Since `\cot_{s,t}(z, u) = \cos_{s,t}(z, u) / \sin_{s,t}(z, u)` is the ratio
      of an even function and an odd function, `\cot_{s,t}` is odd rather than even.
    - **Counterexample**: `Papers.arxiv_2601_15272.errata_prop3_cot_neg_sign` (`s = 3`, `t = -2`,
      `u = 1`, at a point `z` where both `\sin_{3,-2}(z, 1)` and `\cos_{3,-2}(z, 1)` are nonzero).
    - **Repaired statement**: `\cot_{s,t}(-z, u) = -\cot_{s,t}(z, u)`, proved as
      `Papers.arxiv_2601_15272.lucasCot_neg` in `Papers/arxiv_2601_15272/Trigonometric.lean`.

11. **Section 5.4, Theorem 16(4) (`main.tex` line 965)**
    - **Printed statement**: `\cos_{s,t}(\overline{n}_{\mathbf{u}} \ominus_{1,1} \overline{m}_{\mathbf{v}} y) = \cos_{s,t}(\overline{n}_{\mathbf{u}} x) \cos_{s,t}(\overline{m}_{\mathbf{v}} y) + \sin_{s,t}(\overline{n}_{\mathbf{u}} x) \sin_{s,t}(\overline{m}_{\mathbf{v}} y)`.
    - **Discrepancy**: The left-hand side omits the variable `x` after `\overline{n}_{\mathbf{u}}`,
      making the left-hand side independent of `x` while the right-hand side varies with `x`.
    - **Counterexample**: `Papers.arxiv_2601_15272.errata_thm16_item4_missing_x` (`s = 3`,
      `t = -2`, `u = 1`, `n = 1`, `m = 1`, `y = 0`).
    - **Repaired statement**: Restores `x` on the left-hand side as
      `\cos_{s,t}(\overline{n}_{\mathbf{u}} x \ominus_{1,1} \overline{m}_{\mathbf{v}} y)`, proved as
      `Papers.arxiv_2601_15272.lucasCosMultinomBinomSub_eq` and
      `Papers.arxiv_2601_15272.lucasCosMultinomConst_binomSub_eq` in
      `Papers/arxiv_2601_15272/TrigonometricIdentities.lean`.

12. **Section 5.8, Corollary 5(1)–(2) (`main.tex` lines 1082–1083)**
    - **Printed statement**:
      `\sin_{s,t}(\overline{n}_{\mathbf{u}} \pi_u \oplus_{1,v} x) = \cos_{s,t}^{n/2}(\overline{0}_{u,u} \pi_u) \sin_{s,t}(x, v)`
      and
      `\cos_{s,t}(\overline{n}_{\mathbf{u}} \pi_u \oplus_{1,v} x) = \cos_{s,t}^{n/2}(\overline{0}_{u,u} \pi_u) \cos_{s,t}(x, v)`.
    - **Discrepancy**: Theorem 17(2) (line 1029) establishes
      `\cos_{s,t}(\overline{n}_u \pi_u) = \pm \cos_{s,t}^{n/2}(\overline{0}_{u,u} \pi_u)`; for odd
      `n` at the first positive zero `π_1` of `\sin_{3,-2}(·, 1)`, `\cos_{3,-2}(\pi_1, 1)` is
      strictly negative while the principal square root `\sqrt{\cos_{3,-2}(\overline{0}_{1,1} \pi_1)}`
      is strictly positive, so omitting the `±` sign (or exact factor `\cos_{s,t}(\pi_u, u)^n`)
      reverses the sign.
    - **Counterexample**: `Papers.arxiv_2601_15272.errata_cor5_items1_2_missing_sign` (`s = 3`,
      `t = -2`, `u = 1`, `v = 1`, `n = 1`, using the zero `π_1 ∈ (4, 5)` from
      `Papers.arxiv_2601_15272.exists_lucasPi_three_neg_two`).
    - **Repaired statement**: Both the exact factor `\cos_{s,t}(\pi_u, u)^n` and the principal-root
      `±` disjunction are proved in
      `Papers.arxiv_2601_15272.lucasSinMultinomBinomAdd_lucasPi_eq`,
      `Papers.arxiv_2601_15272.lucasCosMultinomBinomAdd_lucasPi_eq`,
      `Papers.arxiv_2601_15272.lucasSinMultinomBinomAdd_lucasPi_eq_pm_sqrt`, and
      `Papers.arxiv_2601_15272.lucasCosMultinomBinomAdd_lucasPi_eq_pm_sqrt` in
      `Papers/arxiv_2601_15272/TrigonometricPythagorean.lean`.

13. **Section 6, Definition of `\mathrm{sech}_{s,t}` and `\mathrm{csch}_{s,t}` (`main.tex` line 1108)**
    - **Printed statement**: `\mathrm{sech}_{s,t}(z, u) = \frac{\sinh_{s,t}(z, u)}{\cosh_{s,t}(z, u)}`
      and `\mathrm{csch}_{s,t}(z, u) = \frac{\cosh_{s,t}(z, u)}{\sinh_{s,t}(z, u)}`.
    - **Discrepancy**: Line 1108 repeats the `\tanh_{s,t}` and `\coth_{s,t}` quotients from line
      1107 instead of the reciprocals `1 / \cosh_{s,t}(z, u)` and `1 / \sinh_{s,t}(z, u)` (contrast
      with the `(u, v)`-binomial definitions `1 / \cosh` and `1 / \sinh` at line 1129 and the
      trigonometric definitions at lines 701–721).
    - **Counterexample**: `Papers.arxiv_2601_15272.errata_sec6_sech_csch_quotient` (`s = 3`,
      `t = -2`, `u = 1`, at `z = 0` for `\mathrm{sech}_{s,t}` and `z = 1` for `\mathrm{csch}_{s,t}`).
    - **Repaired statement**: `\mathrm{sech}_{s,t}(z, u) = 1 / \cosh_{s,t}(z, u)` and
      `\mathrm{csch}_{s,t}(z, u) = 1 / \sinh_{s,t}(z, u)`, formalized as
      `Papers.arxiv_2601_15272.lucasSech` and `Papers.arxiv_2601_15272.lucasCsch` in
      `Papers/arxiv_2601_15272/Hyperbolic.lean`.
