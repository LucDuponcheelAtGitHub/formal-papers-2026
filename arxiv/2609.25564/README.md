# Finite Rodríguez-Villegas Approximants to the Riemann $\xi$-Function

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Alisson M. Silva, *Finite Rodríguez-Villegas Approximants to the Riemann
$\xi$-Function* (`arXiv:2609.25564v1`), verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero custom axioms.

## Source & Attribution

- **Title**: *Finite Rodriguez-Villegas Approximants to the Riemann $ξ$-Function*
- **Author(s)**: Alisson M. Silva
- **Copyright**: Copyright © 2026 Alisson M. Silva (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.25564 (`arXiv:2609.25564v1`); arXiv math-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Module Map

Every theorem, proof argument, and algebraic/analytic identity in the compiled source
`arXiv:2609.25564v1` is formalized inside `namespace Papers.arxiv_2609_25564` under standard Lean
axioms on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`riemannXi`, `riemannBigXi`,
`riemannXiKernel`, `MeasureTheory.convolution`, `TauCeti.IsStieltjesFunction`,
`TauCeti.IsCompletelyMonotone`, `bernsteinApproximation`, `bernsteinPolynomial`,
`TendstoLocallyUniformlyOn`, `ExteriorAlgebra`, `PiTensorProduct`, `LinearMap.trace`,
`ProbabilityTheory.binomial`, and `ProbabilityTheory.variance`):

- [`Papers/arxiv-2609.25564.lean`](Papers/arxiv_2609_25564/): top-level umbrella module exporting
  the full formalization.
- [`Papers/arxiv-2609.25564/Defs.lean`](Papers/arxiv_2609_25564/Defs.lean): canonical definitions of the logarithmic theta
  kernel $\Phi$, hyperbolic-secant kernel $k$ and its Fourier kernel $\widehat{k}$, convolved weight
  $w_\xi = \Phi * k$, inverse logistic coordinate, open-interval profile and topological-limit
  extension $P_\xi$ on $[0, 1]$, Stieltjes profile $G$, Bernstein polynomials $B_E P_\xi$,
  reciprocal numerators $U_E(q)$, Hilbert--Poincaré power series $U_E(q) / (1 - q)^{E + 1}$, finite
  Rodríguez-Villegas transforms $Z_E(s)$, and $E$-mode fermionic Fock-space operators on
  $\mathcal{F}_E = \bigwedge^\bullet \mathbb{C}^E$.
- [`Papers/arxiv-2609.25564/ThetaLogisticProfile.lean`](Papers/arxiv_2609_25564/ThetaLogisticProfile.lean): Section 2
  results (Theorem 2.1): bilateral Fourier and Laplace identities for $\Phi$, $k$, and $w_\xi$;
  continuous extension, positivity, and symmetry $P_\xi(1 - x) = P_\xi(x)$ on $[0, 1]$; continuum
  Rodríguez-Villegas integral representation of $\xi(s)$ for $0 < \mathrm{Re}\,s < 1$; theta
  integral and Stieltjes representation $P_\xi(x) = G(x(1 - x))$; `TauCeti.IsStieltjesFunction`
  membership; and `TauCeti.IsCompletelyMonotone` smoothness and strict alternating-derivative
  integral formulas $(-1)^n G^{(n)}(p) > 0$ on $[0, \infty)$.
- [`Papers/arxiv-2609.25564/FiniteApproximants.lean`](Papers/arxiv_2609_25564/FiniteApproximants.lean): Section 3 results
  (Theorem 3.1): Hilbert--Poincaré power-series coefficient identity for $U_E(q) / (1 - q)^{E + 1}$;
  Möbius--Bernstein identity $U_E(q) = (1 - q)^E B_E P_\xi(-q / (1 - q))$ ($q \ne 1$); reciprocity
  $U_E(q) = q^E U_E(q^{-1})$ for even $E$ ($q \ne 0$); exact Beta and Gamma-reflection integral
  representation of $Z_E(s)$ on $0 < \mathrm{Re}\,s < 1$; functional equation $Z_E(1 - s) = Z_E(s)$;
  explicit compact-subset uniform error bound; and local uniform convergence $Z_E(s) \to \xi(s)$ on
  $\{s \in \mathbb{C} \mid 0 < \mathrm{Re}\,s < 1\}$.
- [`Papers/arxiv-2609.25564/FermionicRealization.lean`](Papers/arxiv_2609_25564/FermionicRealization.lean): Section 4 and
  Section 5 Gibbs-state identities (Theorem 4.1): exterior-power sector dimensions $\binom{E}{j}$
  and grading of $N$ and $(-1)^N$; supertrace realization $U_E(q) = \mathrm{Str}_{\mathcal{F}_E}
  (P_\xi(N / E) q^N)$; normalized grand-canonical Gibbs-trace and $\mathrm{Binomial}(E, x)$
  expectation identities for $B_E P_\xi(x)$; one-mode tensor-product factorization
  $e^{u N} / (1 + e^u)^E = \varrho_x^{\otimes E}$; binomial occupation mean $\mathbb{E}_x(N / E) = x$
  and variance $\mathrm{Var}_x(N / E) = x(1 - x) / E$ ($E > 0$); and particle--hole involution
  $C_E$ conjugation identities and Fock-space derivation of reciprocity.

## Formalization Notes

None.
