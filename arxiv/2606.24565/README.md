# An integral formula for the inhomogeneous Jordan--von Neumann equation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *An integral formula for the inhomogeneous Jordan--von Neumann equation*
- **Author(s)**: Alexandra Paicu, Dorian Popa, Mircea Dan Rus
- **Copyright**: Copyright © 2026 Alexandra Paicu, Dorian Popa, Mircea Dan Rus (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.24565 (`arXiv:2606.24565v1`); arXiv math.AP (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, lemmas, propositions, theorems, corollaries, remarks, and worked examples of `arXiv:2606.24565v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Inhomogeneous Jordan--von Neumann operator and cocycle condition (`Section 1`, `Section 2`)**:
   - The linear operators $\mathsf{Q}, \mathsf{L} : (\mathbb{R} \to \mathbb{R}) \to_{\mathbb{R}} (\mathbb{R}^2 \to \mathbb{R})$ defined by
     $$\mathsf{Q}[f](x, y) = f(x + y) + f(x - y) - 2 f(x) - 2 f(y), \qquad \mathsf{L}[f](x, y) = f(x + y) - f(x) - f(y).$$
   - Characterization of the linear and quadratic three-variable cocycle identities and the iterated cocycle identities $\mathsf{L}^{(2)}[g] = 0$ and $\mathsf{Q}^{(2)}[g] = 0$ (`Subsection 2.1`).
   - Necessity of the quadratic cocycle identity (`Theorem 1.1(i)`), proved both via explicit expansion into the four-point symmetric sum and via the iterated cocycle operator.
   - Axial identities for $C^1$ and $C^2$ cocycle solutions (`Lemma 2.1`): $g(x, 0) = g(0, 0)$, $(\partial_2 g)(x, 0) = (\partial_2 g)(0, 0)$, and $(\partial_2^2 g)(x, y) = \tfrac{1}{2}\big((\partial_2^2 g)(x + y, 0) + (\partial_2^2 g)(x - y, 0)\big) - (\partial_2^2 g)(y, 0)$.

2. **Explicit integral solution and regularity (`Section 1`, `Section 3`)**:
   - Full characterization (`Theorem 1.1`): for $g \in C^2(\mathbb{R}^2)$, there exists $f \in C^2(\mathbb{R})$ with $\mathsf{Q}[f] = g$ if and only if $g$ satisfies the three-variable cocycle identity, in which case
     $$f(x) = -\frac{1}{2} g(0, 0) - \frac{1}{2} (\partial_2 g)(0, 0) x + \frac{1}{2} \int_0^x (x - t) (\partial_2^2 g)(t, 0) \, \mathrm{d}t$$
     is a $C^2(\mathbb{R})$ solution and any other solution $f' : \mathbb{R} \to \mathbb{R}$ satisfies $f' - f \in \ker \mathsf{Q}$.
   - Equivalence with the iterated double-integral representation (`Remark 3.1`):
     $$f(x) = -\frac{1}{2} g(0, 0) - \frac{1}{2} (\partial_2 g)(0, 0) x + \frac{1}{2} \int_0^x \int_0^v (\partial_2^2 g)(t, 0) \, \mathrm{d}t \, \mathrm{d}v.$$
   - Regularity preservation (`Corollary 3.2`): if $g$ belongs to $C^k(\mathbb{R}^2)$ ($k \ge 2$), $C^\infty(\mathbb{R}^2)$, or the class of real polynomials in two variables (of total degree $d$), then $f$ belongs to $C^k(\mathbb{R})$, $C^\infty(\mathbb{R})$, or the class of real polynomials in one variable (of degree at most $d + 2$), respectively.

3. **Worked examples (`Section 4`)**:
   - `Example 4.1`: $g(x, y) = x^2 y^2 \implies f(x) = x^4 / 12$, with $\mathsf{Q}[x^4 / 12] = x^2 y^2$.
   - `Example 4.2`: $g(x, y) = 2 e^x \cosh y - 2 e^x - 2 e^y \implies f(x) = e^x - x^2 / 2$, agreeing with $e^x$ modulo $-\tfrac{1}{2} x^2 \in \ker \mathsf{Q}$.
   - `Example 4.3`: $g(x, y) = 2 \cos x \cos y - 2 \cos x - 2 \cos y \implies f(x) = \cos x + x^2 / 2$, agreeing with $\cos x$ modulo $\tfrac{1}{2} x^2 \in \ker \mathsf{Q}$.

*(Note: The unnumbered concluding subsection "Further directions" discusses open problems regarding purely algebraic, continuous $C^0$, and $C^1$ analogues; these are explicitly stated as open questions in the source and do not contain formal claims.)*

## Section-to-Module Mapping

| Source Location | Source Label / Statement | Lean Module | Key Declarations |
|---|---|---|---|
| Section 1, Eq. (1.1)–(1.3) | Operators $\mathsf{Q}, \mathsf{L}$, cocycles, integral formula | `Papers/arxiv-2606.24565/Defs.lean` | `jvnOperator`, `cauchyOperator`, `SatisfiesJvNCocycle`, `SatisfiesLinearCocycle`, `jvnIntegralSolution` |
| Section 1, Theorem 1.1 `(i)` | Cocycle necessity | `Papers/arxiv-2606.24565/Cocycle.lean` | `satisfiesJvNCocycle_jvnOperator`, `satisfiesJvNCocycle_of_eq_jvnOperator` |
| Section 2.1, Eq. (2.2)–(2.3) | Iterated cocycles $\mathsf{L}^{(2)}[g] = 0$, $\mathsf{Q}^{(2)}[g] = 0$ | `Papers/arxiv-2606.24565/Defs.lean`, `Cocycle.lean` | `SatisfiesIteratedCocycle`, `satisfiesIteratedCocycle_cauchyOperator`, `satisfiesIteratedCocycle_jvnOperator` |
| Section 2.2, Lemma 2.1 | Axial values and second-order partial identity | `Papers/arxiv-2606.24565/Cocycle.lean` | `SatisfiesJvNCocycle.eval_zero_right`, `partialTwo_zero_right`, `secondPartialTwo_eq` |
| Section 3, Eq. (3.1)–(3.3) | Derivatives and $C^{n+2}$ regularity of integral formula | `Papers/arxiv-2606.24565/IntegralFormula.lean` | `jvnIntegralSolution_zero`, `deriv_jvnIntegralSolution_zero`, `secondDeriv_jvnIntegralSolution`, `contDiff_jvnIntegralSolution` |
| Section 1 & 3, Theorem 1.1 `(ii)` | Sufficiency $\mathsf{Q}[f] = g$ and full equivalence | `Papers/arxiv-2606.24565/IntegralFormula.lean` | `jvnOperator_jvnIntegralSolution`, `jvnOperator_eq_iff_sub_mem_ker`, `main_theorem` |
| Section 3, Remark 3.1 | Equivalence with iterated double integral | `Papers/arxiv-2606.24565/Regularity.lean` | `jvnIntegralSolution_eq_jvnIteratedSolution` |
| Section 3, Corollary 3.2 | Preservation of $C^k$, $C^\infty$, and polynomial classes | `Papers/arxiv-2606.24565/Regularity.lean` | `jvnIntegralSolution_contDiff_nat`, `jvnIntegralSolution_contDiff_top`, `jvnIntegralSolution_isPolynomial` |
| Section 4, Example 4.1 | $g(x, y) = x^2 y^2$, $f(x) = x^4 / 12$ | `Papers/arxiv-2606.24565/Examples.lean` | `exampleQuarticG`, `satisfiesJvNCocycle_exampleQuarticG`, `jvnIntegralSolution_exampleQuarticG`, `jvnOperator_quartic` |
| Section 4, Example 4.2 | $g(x, y) = 2 e^x \cosh y - 2 e^x - 2 e^y$, $f(x) = e^x - x^2 / 2$ | `Papers/arxiv-2606.24565/Examples.lean` | `exampleExpG`, `jvnOperator_exp`, `jvnIntegralSolution_exampleExpG`, `neg_half_sq_mem_ker_jvnOperator`, `jvnOperator_exp_sub_half_sq` |
| Section 4, Example 4.3 | $g(x, y) = 2 \cos x \cos y - 2 \cos x - 2 \cos y$, $f(x) = \cos x + x^2 / 2$ | `Papers/arxiv-2606.24565/Examples.lean` | `exampleCosG`, `jvnOperator_cos`, `jvnIntegralSolution_exampleCosG`, `half_sq_mem_ker_jvnOperator`, `jvnOperator_cos_add_half_sq` |
