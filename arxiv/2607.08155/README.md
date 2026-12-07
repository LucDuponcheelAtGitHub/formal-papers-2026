# Formalization of `arXiv:2607.08155v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the fourth-order difference equation family
$$x_{n+4} = \frac{x_n x_{n+3}}{a_n x_{n+1} + b_n x_n x_{n+2}},$$
its Lie point symmetry reduction, closed-form solutions, periodicity regimes, and equilibrium
stability analysis, proved completely under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Formalization Notes

1. **Equation (11) (`Folly_N_21.tex`, lines 114–119)**: When applying the differential operator
   $$L = \frac{\partial}{\partial x_n} - \frac{a_n x_{n+1} x_{n+3}}{b_n x_n^2 x_{n+2} + a_n x_n x_{n+1}} \frac{\partial}{\partial x_{n+3}}$$
   to the invariance equation $Q(n+4, \Omega) - \mathbf{X}^{[3]}\Omega = 0$, the printed
   fifth term carries an extraneous factor of $x_n$ in the numerator:
   $$-\frac{a_n x_n x_{n+1} x_{n+3}}{(b_n x_n x_{n+2} + a_n x_{n+1})^2} Q'(n, x_n).$$
   By the chain rule, $\partial_{x_n}\bigl(-Q(n, x_n)\,\Omega_{x_n}\bigr)$ produces
   $$-\frac{a_n x_{n+1} x_{n+3}}{(b_n x_n x_{n+2} + a_n x_{n+1})^2} Q'(n, x_n) + \frac{2 a_n b_n x_{n+1} x_{n+2} x_{n+3}}{(b_n x_n x_{n+2} + a_n x_{n+1})^3} Q(n, x_n),$$
   without the extra $x_n$ multiplying $Q'(n, x_n)$ (and the resulting expression is set equal to
   $0$). In `Folly_N_21.tex` lines 121–124 (Equation (12)), multiplying through by
   $(a_n x_{n+1} + b_n x_n x_{n+2})^3$ and differentiating twice with respect to $x_n$ uses the
   corrected coefficient, so all subsequent equations and theorems in the paper are unaffected.
   - **Formal counterexample**: `Papers.arxiv_2607_08155.erratum_eq14_counterexample` (kept under
     its declaration name for stability; targeting printed Equation (11)) in
     `Papers/arxiv_2607_08155/SymmetryReduction.lean` evaluates the printed Equation (11)
     expression on the genuine Lie point symmetry
     $Q(m, x) = \bigl(\cos(m\pi/3) + \frac{1}{\sqrt{3}}\sin(m\pi/3)\bigr) x$ of
     $x_{n+4} = \frac{x_n x_{n+3}}{x_{n+1} + x_n x_{n+2}}$ ($a_n = b_n = 1$) at
     $(n, x_0, x_1, x_2, x_3) = (0, 2, 1, 1, 1)$, obtaining $-1/9 \neq 0$.
   - **Formal repair**: `Papers.arxiv_2607_08155.lieElimination_eq` in
     `Papers/arxiv_2607_08155/SymmetryReduction.lean` proves the corrected identity.

2. **Remark 2.1 real-domain specialization (`Folly_N_21.tex`, lines 175–190)**: Over $\mathbb{R}$,
   Mathlib's `Real.log` is totalized so that $\exp(\log v) = |v|$ for $v \neq 0$ and
   $\exp(\log 0) = 1$, and $\exp(\cdot) > 0$. Consequently, the unified
   trigonometric-logarithmic representations `sol_unified_trig_log` and
   `sol_unified_trig_log_sixStep` in `Papers/arxiv_2607_08155/ExactSolutions.lean` explicitly assume
   `∀ k : ℕ, 0 < groupInvariant x k` (alongside $x_0, x_1 \neq 0$, which then forces $x_k \neq 0$
   for all $k$). In `sol_unified_trig_log_sixStep`, $\sin((6n + j - k - 1)\pi/3) =
   \sin((j - k - 1)\pi/3)$ by $2\pi$-periodicity of $\sin$, uniting Equations (26) and (27).

3. **Implicit non-degeneracy, regularity, and well-definedness hypotheses**:
   - *Symmetry classification (`SymmetryReduction.lean`)*: `lieElimination_eq` assumes
     differentiability of $Q(m, \cdot)$, $y_0 \neq 0$, and nonvanishing denominator;
     `lieSeparation_eq` assumes `ContDiff ℝ 3 (Q m)`, $y_0 \neq 0$, $a_n \neq 0$, and $y_3 \neq 0$;
     and `lieSymmetry_classification` assumes `∀ m, a m ≠ 0`, `∀ m, b m ≠ 0`, and
     `∀ m, ContDiff ℝ 3 (Q m)`. These assumptions are mathematically required: $C^3$ regularity
     justifies the third-order differential elimination, and if $b_n = 0$ identically then
     $Q(n, x) = x$ ($\alpha_n = 1$) is a Lie symmetry violating $\alpha_n - \alpha_{n+1} +
     \alpha_{n+2} = 0$.
   - *Solution domain and initial values (`ExactSolutions.lean`, `ConstantCoefficients.lean`,
     `PeriodicityStability.lean`)*: `IsEqSolution` explicitly requires nonvanishing denominators
     $a_n x_{n+1} + b_n x_n x_{n+2} \neq 0$ for all $n \in \mathbb{N}$, and the reduction,
     closed-form, and periodicity theorems explicitly require nonzero initial conditions
     $x_0, x_1, x_2, x_3 \neq 0$ so that $V_n = x_{n+1}/(x_n x_{n+2})$ is well-defined and
     nonzero for all $n$. In Section 4, `theorem_1_period_six` proves minimal period $6$ using only
     $x_0 \neq x_2$ and $x_0 \neq x_3$ (weaker than $x_i \neq x_{i+2}, x_i \neq x_{i+3}$ for all
     $i$), and `theorem_2_period_twelve` holds for arbitrary $b \in \mathbb{R}$ without requiring
     $b \neq 0$.
   - *Equilibrium analysis (`PeriodicityStability.lean`)*: `IsEquilibriumPoint` includes the
     nonvanishing-denominator condition $a\bar{x} + b\bar{x}^2 \neq 0$ (excluding the singular
     point $0$). `unique_equilibrium`, `linearizedCharPoly_from_jacobian`, and
     `theorem_3_nonhyperbolic_equilibrium` explicitly assume $b \neq 0$ (matching the standing
     assumption on the constant-coefficient equation in `Folly_N_21.tex:244`) so that
     $\bar{x} = (1-a)/b$ is well-defined; `linearizedCharPoly_from_jacobian` also verifies the
     Jacobian linearization directly at $\bar{x} = (1-a)/b$ (where `Folly_N_21.tex:306`
     inadvertently writes "near $0$").

## Source & Attribution

- **Title**: *Group reduction, formulas solutions and asymptotic behavior of a class of fourth order difference equations*
- **Author(s)**: Tshifhiwa Murovhi, Mensah Folly-Gbetoula, Anani Kwassi
- **Copyright**: Copyright © 2026 Tshifhiwa Murovhi, Mensah Folly-Gbetoula, Anani Kwassi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.08155v1 (`arXiv:2607.08155v1`); arXiv math.DS (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every formalizable definition, derivation, remark, closed-form formula, periodicity theorem, and
equilibrium stability theorem in the compiled preprint (`Folly_N_21.tex`, lines 1–348) is
formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), together with
concrete verification of the periodic orbits illustrated in Figures 1 and 2.

## Section-to-Module Mapping

| Paper Section | Compiled Source | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Section 1 (Background) | `Folly_N_21.tex:49-100` | `Papers/arxiv_2607_08155/SymmetryReduction.lean` | `forwardShift`, `prolongedGenerator`, `IsFourthOrderSolution`, `IsLieSymmetry` |
| Section 2.1 (Symmetries) | `Folly_N_21.tex:101-145` | `Papers/arxiv_2607_08155/SymmetryReduction.lean` | `eqRhs`, `IsEqSolution`, `lieElimination_eq`, `erratum_eq14_counterexample`, `lieSeparation_eq`, `lieSymmetry_classification`, `alphaRecurrence_complex_span`, `alphaRecurrence_real_span` |
| Section 2.2 & Remark 2.1 (Reduction & Solutions) | `Folly_N_21.tex:146-191` | `Papers/arxiv_2607_08155/ExactSolutions.lean` | `groupInvariant`, `prolongedGenerator_groupInvariant_eq_zero`, `groupInvariant_step`, `sol_step_six`, `groupInvariant_closedForm`, `sol_general_closedForm`, `sol_unified_trig_log` |
| Section 3 (1-Periodic $a_n, b_n$) | `Folly_N_21.tex:192-235` | `Papers/arxiv_2607_08155/ConstantCoefficients.lean` | `sol_constCoeff_closedForm`, `sol_constCoeff_normForm`, `sol_aEqOne_closedForm`, `sol_aEqOne_mod0`..`sol_aEqOne_mod5`, `sol_aNeOne_closedForm`, `sol_aEqNegOne_sixStep`, `sol_aEqNegOne_twelveStep` |
| Section 4 (Periodicity & Stability) | `Folly_N_21.tex:236-315` | `Papers/arxiv_2607_08155/PeriodicityStability.lean` | `theorem_1_period_six`, `fig1_example_periodicSix`, `theorem_2_period_twelve`, `theorem_2_explicit_cycle`, `theorem_2_minimal_period_twelve`, `fig2_example_periodicTwelve`, `unique_equilibrium`, `linearizedCharPoly_from_jacobian`, `linearizedCharPoly_factorization`, `theorem_3_nonhyperbolic_equilibrium` |
