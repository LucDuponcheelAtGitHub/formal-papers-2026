# Hybrid Ermakov-Ray-Reid/Painlevé II Symmetry Reduction: Application to a Class of Moving Boundary Problems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record two typographical discrepancies in compiled equations of Colin Rogers and Adriana C. Briozzo, *"Hybrid Ermakov-Ray-Reid/Painlevé II Symmetry Reduction: Application to a Class of Moving Boundary Problems"*, `arXiv:2605.26939v1` (`Roger_Briozzo_2026.tex`, lines 1–379), together with their amended formulations and smooth nonvanishing counterexamples formalized in `namespace Papers.arxiv_2605_26939`.

---

### 1. Leading Third-Derivative Symbol in Equation (2.5)

- **Source location**: `Roger_Briozzo_2026.tex`, Section 2, line 139, equation (2.5) (`arXiv:2605.26939v1`).
- **Printed statement**: After inserting the similarity representation $u = (t + a)^m \Phi(\xi)$, $v = (t + a)^m \Psi(\xi)$ into the first PDE component $(2.1)_1$ to obtain (2.4) (line 132, which carries $(t + a)^{m - 3n} \Phi'''$), equation (2.5) writes
  $$\Psi''' + (m + n)\Phi - n(\xi\Phi)' + \alpha\bigl[(\Phi^2 + \Psi^2)\Phi\bigr]' + \lambda\left[\frac{1}{\Phi^2\Psi}S(\Psi/\Phi)\right]' = 0$$
  before specializing to $m = -1/3$, $n = 1/3$, $\mu = -2$ in (2.6) (line 144), where the leading term is written with $\Phi'''$.
- **Note**: Factoring $(t + a)^{-4/3}$ out of (2.4) produces $\Phi'''$ rather than $\Psi'''$ in the leading third-derivative term; the difference between the printed expression and the reduced residual of $(2.1)_1$ is identically $\Psi'''(\xi) - \Phi'''(\xi)$.
- **Formalized counterexample and repair** ([`SymmetryReductionODE.lean`](Papers/arxiv_2605_26939/SymmetryReductionODE.lean)):
  - **Difference identity**: `Papers.arxiv_2605_26939.printedEq25Residual_sub_reducedThirdOrderGenResidual` proves that `printedEq25Residual` minus `reducedThirdOrderGenResidual` equals `iteratedDeriv 3 Ψ ξ - iteratedDeriv 3 Φ ξ`.
  - **Counterexample**: `Papers.arxiv_2605_26939.exists_solution_printedEq25Residual_ne_zero` constructs smooth nonvanishing profiles $\Phi(\xi) = \xi^2$ and $\Psi(\xi) = \xi^3$ on $(0, \infty)$ with smooth couplings $S, T$ (`α = 1`, `λ = 1`) solving the homogeneous hybrid Ermakov–Ray–Reid / Painlevé II system (2.8)–(2.9) ($\alpha_I = \alpha_{II} = 0$) and lifting via (2.2)–(2.3) to an exact classical solution of (2.1) ($\mu = -2$), while `printedEq25Residual` evaluates to $6 \neq 0$ at every $\xi > 0$.
  - **Formalized statement**: `Papers.arxiv_2605_26939.reducedThirdOrderGenResidual` (with $\Phi'''$) and `Papers.arxiv_2605_26939.mkdvCoupledFirstResidual_matched_similarityAnsatz`.

---

### 2. Coupling Coefficient and Numerator Exponent in Equation (3.13)

- **Source location**: `Roger_Briozzo_2026.tex`, Section 3, line 248, equation (3.13) (`arXiv:2605.26939v1`), citing Rogers and Schief (2016, *Meccanica* 51, 2967–2974, `[rogers2016b]`).
- **Printed statement**: For the homogeneous hybrid Ermakov–Ray–Reid / Painlevé II system (2.8)–(2.9) ($\alpha_I = \alpha_{II} = 0$) with Hamiltonian coupling parameterizations (3.12) ($S(w) = 2 w J(w) + w^2 J'(w)$ and $T(1/w) = -w^2 J'(w)$), equation (3.13) writes the Ermakov-type invariant as
  $$I = \frac{1}{2}(\Phi\Psi_\xi - \Phi_\xi\Psi)^2 + \frac{(\Phi^2 + \Psi)^2}{\Phi^2} J(\Psi/\Phi).$$
- **Note**: Comparing (2.8)–(2.9) with the cross-Wronskian elimination $\Psi \cdot (2.8) - \Phi \cdot (2.9) = 0$ shows two typographical discrepancies in (3.13):
  1. The potential term in (2.8)–(2.9) carries the coupling parameter $\lambda \in \mathbb{R}$, requiring a factor of $-\lambda$ in front of the $J(\Psi/\Phi)$ term (in `[rogers2016b]`, $\lambda = -1$ is absorbed into the sign convention).
  2. Even at $\lambda = -1$ (where $-\lambda = +1$), the prefactor numerator $(\Phi^2 + \Psi)^2$ is inhomogeneously typed in $(\Phi, \Psi)$ rather than $\Phi^2 + \Psi^2 = \Phi^2 (1 + (\Psi/\Phi)^2)$, whose $\xi$-derivative matches $\bigl[2 w J(w) + (1 + w^2) J'(w)\bigr] w'$.
- **Formalized counterexample and repair** ([`HamiltonianInvariant.lean`](Papers/arxiv_2605_26939/HamiltonianInvariant.lean)):
  - **Counterexample**: Using the smooth closed-form profiles $\Phi(\xi) = \xi / \sqrt{\xi + 1}$ and $\Psi(\xi) = \sqrt{\xi} / \sqrt{\xi + 1}$ on $(0, \infty)$ with smooth Hamiltonian potential $J(w) = \frac{w^4 + 3 w^2 + 1}{8 \lambda (1 + w^2)^3}$ and $\alpha = 1/3$, `Papers.arxiv_2605_26939.isERRPainleveIISolutionOn_witness` and `Papers.arxiv_2605_26939.isCoupledMKdVSolutionOn_witness` verify that $(\Phi, \Psi)$ solves (2.8)–(2.9) ($\alpha_I = \alpha_{II} = 0$) under (3.12) and lifts to (2.1) for every $\lambda \neq 0$. Evaluating at the Pythagorean points $\xi = 9/16$ and $\xi = 16/9$, `Papers.arxiv_2605_26939.printedErmakovInvariant_witness_ne_neg_one`, `Papers.arxiv_2605_26939.printedErmakovInvariant_witness_ne_one`, and `Papers.arxiv_2605_26939.not_const_printedErmakovInvariant_witness` prove that the printed (3.13) expression is non-constant on $(0, \infty)$ for every $\lambda \neq 0$ (including $\lambda = -1$ and $\lambda = 1$).
  - **Formalized statement**: `Papers.arxiv_2605_26939.ermakovInvariant` defines
    $$I(\xi) = \frac{1}{2}(\Phi\Psi_\xi - \Phi_\xi\Psi)^2 - \lambda \frac{\Phi^2 + \Psi^2}{\Phi^2} J(\Psi/\Phi),$$
    and `Papers.arxiv_2605_26939.hasDerivAt_ermakovInvariant`, `Papers.arxiv_2605_26939.ermakovInvariant_deriv_eq_zero`, and `Papers.arxiv_2605_26939.ermakovInvariant_const_of_isERRPainleveIISolutionOn` prove that $I'(\xi) = 0$ and $I$ is constant on every preconnected open domain $U$ for all homogeneous solutions of (2.8)–(2.9) under (3.12).

## Source & Attribution

- **Title**: *Hybrid Ermakov-Ray-Reid/Painlevé II Symmetry Reduction: Application to a Class of Moving Boundary Problems*
- **Author(s)**: Colin Rogers, Adriana C. Briozzo
- **Copyright**: Copyright © 2026 Colin Rogers, Adriana C. Briozzo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.26939 (`arXiv:2605.26939v1`); arXiv math.AP (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes the compiled LaTeX source of `arXiv:2605.26939v1` (`Roger_Briozzo_2026.tex`, lines 1–379) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero external megatheorems or unproven conjecture hypotheses. All definitions, lemmas, and theorems are placed inside `namespace Papers.arxiv_2605_26939` and act on genuine real-analytic function carriers (`ℝ → ℝ`, `ℝ → ℝ → ℝ`) using `deriv`, `iteratedDeriv`, `Real.rpow`, and `ContDiffOn`.

Two minor typographical statement discrepancies in intermediate/cited formulas of `arXiv:2605.26939v1` ((2.5) and (3.13)) are documented in `## Formalization Notes` alongside both their amended statements and smooth closed-form counterexamples on genuine carriers satisfying all standing assumptions of the paper.

## Mathematical Overview & Section-to-Module Mapping

| Source section (`Roger_Briozzo_2026.tex`) | Lean 4 module | Mathematical content |
|:--- |:--- |:--- |
| Section 2, (2.1)–(2.4) (lines 102–141) | [`SymmetryReduction.lean`](Papers/arxiv_2605_26939/SymmetryReduction.lean) | Coupled extended two-component mKdV PDE residuals (`mkdvCoupledFirstResidual`, `mkdvCoupledSecondResidual`), open-domain classical nonvanishing solution predicate (`IsCoupledMKdVSolutionOn`), similarity coordinate $\xi = x / (t + a)^n$ and scaling ansatz $u = (t + a)^m \Phi(\xi)$, $v = (t + a)^m \Psi(\xi)$ (`similarityVar`, `similarityAnsatz`, `similarityDomain`), spatial and temporal derivative chain rules, general-exponent insertion expansion (2.4), and unique scaling-exponent balance $(m, n, \mu) = (-1/3, 1/3, -2)$ (`scaling_exponents_iff`). |
| Section 2, (2.5)–(2.9) (lines 136–159) & Section 3 concluding specialization (lines 253–254) | [`SymmetryReductionODE.lean`](Papers/arxiv_2605_26939/SymmetryReductionODE.lean) | Reduced third-order ODE residuals (`reducedThirdOrderGenResidual`, `reducedThirdOrderFirstResidual`, `reducedThirdOrderSecondResidual`), matched PDE-to-ODE factorizations, first integration on preconnected open sets to the coupled second-order hybrid Ermakov–Ray–Reid / Painlevé II system (`errPainleveFirstLHS`, `errPainleveSecondLHS`, `IsERRPainleveIISolutionOn`, `exists_isERRPainleveIISolutionOn_of_reducedThirdOrder`), bidirectional PDE–ODE equivalence on the open similarity cone (`isCoupledMKdVSolutionOn_similarityAnsatz_iff`), leading-term comparison and smooth counterexample for printed (2.5) (`exists_solution_printedEq25Residual_ne_zero`), and temporal-modulation couplings (`temporalModulationCoupling`, `temporalModulationInverseCoupling`). |
| Section 3, (3.1)–(3.11) (lines 160–238) | [`MovingBoundary.lean`](Papers/arxiv_2605_26939/MovingBoundary.lean) | Moving boundary curves $\Sigma_k(t) = \gamma_k (t + a)^{1/3}$ (`movingBoundaryCurve`), open moving spacetime slab (`movingBoundaryRegion`), Stefan-type boundary flux operators (`movingBoundaryFirstFlux`, `movingBoundarySecondFlux`) and reduced boundary fluxes (`reducedBoundaryFirstFlux`, `reducedBoundarySecondFlux`), full moving boundary problem predicate (`SatisfiesMovingBoundaryProblem`), individual constraint reductions I–IV (`constraint_I_of_errPainleve`, `constraint_II_of_errPainleve`, `constraint_III_exponent_of_ne_zero`, `constraint_III_eq_Lm`, `constraint_IV_exponent_of_ne_zero`, `constraint_IV_eq_Mm`), and complete bidirectional characterization forcing $i = j = l = -1$, $L_m = P_m = \gamma_1 \Phi(\gamma_1)$, and $M_m = R_m = \gamma_2 \Psi(\gamma_2)$ (`satisfiesMovingBoundaryProblem_similarityAnsatz_iff`). |
| Section 3, (3.12)–(3.13) (lines 239–252) | [`HamiltonianInvariant.lean`](Papers/arxiv_2605_26939/HamiltonianInvariant.lean) | Rogers–Schief Hamiltonian coupling parameterizations $S(w) = 2 w J(w) + w^2 J'(w)$ and $T(1/w) = -w^2 J'(w)$ (`hamiltonianFirstCoupling`, `hamiltonianSecondCoupling`) and gradient structure (`hamiltonianPotential`, `hamiltonianFullPotential`), Wronskian `profileWronskian`, repaired Ermakov-type first integral `ermakovInvariant` and its conservation along homogeneous solutions (`hasDerivAt_ermakovInvariant`, `ermakovInvariant_const_of_isERRPainleveIISolutionOn`), and smooth closed-form witness profiles (`witnessPhi`, `witnessPsi`, `witnessHamiltonianJ`) disproving constancy of printed (3.13) (`exists_solution_printedErmakovInvariant_not_const`). |
| Joint umbrella synthesis | [`Umbrella.lean`](Papers/arxiv_2605_26939/Umbrella.lean) | Re-exports all four modules and proves `satisfiesMovingBoundaryProblem_hamiltonian_witness` and `exists_hamiltonian_movingBoundary_with_invariant`, showing that the closed-form Hamiltonian witness simultaneously satisfies the homogeneous hybrid Ermakov–Ray–Reid / Painlevé II system, admits a constant Ermakov-type invariant on $(0, \infty)$, and solves the Stefan-type moving boundary problem on $[\Sigma_1(t), \Sigma_2(t)]$ for all $t > 0$. |
