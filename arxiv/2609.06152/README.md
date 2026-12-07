# The Levin Method for the Summation of One-dimensional and Multidimensional Infinite Series

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of David Levin's preprint *The Levin Method for the Summation of
One-dimensional and Multidimensional Infinite Series* (`arXiv:2609.06152v2`), verified under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional
axioms.

## Scope & Verification Summary

The formalization covers all analytical, algebraic, and numerical-analysis constructions,
definitions, theorems, reductions, and closed-form examples in `arXiv:2609.06152v2`
(Subsections 2.1–2.2, Section 3, Subsections 3.1–3.4, and Subsections 4.1–4.5) under standard
Lean axioms:

- **Finite, infinite, and multidimensional oscillatory integrals** (Section 2, Subsection 4.1):
  Levin ODE and integral reduction, 1D and $d$-dimensional collocation linear systems and error
  bounds, the improper oscillatory integral $\int_0^\infty (x+1)^{-2} e^{ix}\,dx = \int_0^1
  e^{it/(1-t)}\,dt$ and its regularized ODE, the tensor-product differential operator $L^{(d)}$,
  and the alternating vertex formula on $[0, 1]^d$.
- **Series-to-functional-equation transformations** (Section 3, Subsections 4.2, 4.4): Möbius maps
  $T(t) = 1/(2-t)$, $B(t) = t/(1-t)$, and $t_n = n/(n+1)$; tail embeddings and forward-difference
  recurrences in 1D, 2D, and $d$D; functional equations on $[0, 1)^d$; and linear-phase
  factorizations.
- **Smooth non-oscillatory solutions: existence and uniqueness** (Subsections 3.1, 4.2, 4.4):
  proof of Theorem `ThmSmoothSolution` via $x = 1/(1-t)$ conjugation, summation by parts, and
  arbitrary-order Taylor peeling at $t = 1$ (showing $C^\infty([0, 1])$ existence, uniqueness among
  continuous solutions, $u(1) = 0$, and the conditionally convergent series representation
  $u(t) = -\sum_{n=0}^\infty z^n g(T^n(t))$), followed by iterated parameterized proofs in 2D and
  arbitrary dimension $d$.
- **Collocation, rational approximations, and Kronecker least squares** (Subsections 3.2–3.4, 4.3,
  4.5): collocation system equivalence; absolute convergence and dilogarithm relation for $\sum
  (n+1)^{-\alpha} e^{in\theta}$; polynomial matrix pencil degree bounds ($\deg N \le n - 1$,
  $\deg D \le n$) showing $S_n(z) = -u_n(0)$ is rational in $z$; Tal–Ezer mapped Chebyshev basis;
  Kronecker Frobenius least-squares equivalence and 1D multi-step `Matrix.pinv` reductions; and
  exact multiplicativity of the spectral norm, minimum singular value, and spectral condition number
  ($\kappa(D^{\otimes k}) = \kappa(D)^k$).
- **Exact closed-form evaluations of conditionally convergent 2D and 3D examples** (Subsections 4.3,
  4.5): algebraic reductions, continuous boundary extensions on $[0, 1]^2$ and $[0, 1]^3$, proofs
  of non-absolute convergence, and unconditional rectangular partial-sum proofs of
  $\sum_{n_1,n_2=0}^\infty e^{i(n_1+n_2)}/(n_1+n_2+1)^2 = -\log(1-e^i)/e^i$ and
  $\sum_{n_1,n_2,n_3=0}^\infty e^{i(n_1+n_2+n_3)}/(n_1+n_2+n_3+1)^3 = (-\log(1-e^i) +
  \operatorname{Li}_2(e^i))/(2e^i)$.

Tables of floating-point numerical approximations (Subsections 3.3, 4.3, and 4.5) and open
research directions (Section 5) are non-theorem empirical/expository remarks outside the theorem
scope; Section 5's open smoothness question for general nonlinear phases $q$ is likewise unproved
in the source preprint.

## Module Inventory

| Module | Source Coverage | Summary |
|:--- |:--- |:--- |
| [`Papers.arxiv_2609_06152`](Papers/arxiv_2609_06152/) | Full paper | Root export module |
| [`OscillatoryIntegrals`](Papers/arxiv_2609_06152/OscillatoryIntegrals.lean) | Sec. 2, Subsec. 4.1 | Finite, infinite, and $d$-D oscillatory integrals and collocation |
| [`SeriesFunctionalEq`](Papers/arxiv_2609_06152/SeriesFunctionalEq.lean) | Sec. 3, Subsec. 4.2, 4.4 | Möbius maps, tail recurrences, and 1D/2D/$d$-D functional equations |
| [`SmoothSeriesCalculus`](Papers/arxiv_2609_06152/SmoothSeriesCalculus.lean) | Subsec. 3.1 (prereqs) | Convex-domain termwise series derivatives, $T^n$ bounds, Taylor peeling |
| [`SmoothSolution1D`](Papers/arxiv_2609_06152/SmoothSolution1D.lean) | Subsec. 3.1 | 1D & parameterized `ThmSmoothSolution` existence, uniqueness, series |
| [`CollocationAndRational`](Papers/arxiv_2609_06152/CollocationAndRational.lean) | Subsec. 3.2–3.4 | 1D collocation, $(n+1)^{-\alpha} e^{in\theta}$ example, rational degree bounds |
| [`SmoothSolutionMulti`](Papers/arxiv_2609_06152/SmoothSolutionMulti.lean) | Subsec. 4.2, 4.4 | 2D & $d$-D linear-phase smooth existence, uniqueness, and series recovery |
| [`KroneckerLeastSquares`](Papers/arxiv_2609_06152/KroneckerLeastSquares.lean) | Subsec. 4.3, 4.5 | Tal–Ezer basis, Kronecker Frobenius LS, and $\kappa(D^{\otimes k}) = \kappa(D)^k$ |
| [`ClosedFormExamples`](Papers/arxiv_2609_06152/ClosedFormExamples.lean) | Subsec. 4.3, 4.5 | 2D & 3D RHS reductions, non-absolute convergence, exact rectangular sums |

## Source & Attribution

- **Title**: *The Levin Method for the Summation of One-dimensional and Multidimensional Infinite Series*
- **Author(s)**: David Levin
- **Copyright**: Copyright © 2026 David Levin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.06152 (`arXiv:2609.06152v2`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
