# On smooth elements in arithmetic semigroups (`arXiv:2609.29748`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Giovanna De Lauri, Dan Fretwell, and Jack Ye, *"On smooth elements in arithmetic semigroups"* (`arXiv:2609.29748`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

## Source & Attribution

- **Title**: *On smooth elements in arithmetic semigroups*
- **Author(s)**: Giovanna De Lauri, Dan Fretwell, Jack Ye
- **Copyright**: Copyright © 2026 Giovanna De Lauri, Dan Fretwell, Jack Ye (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.29748 (`arXiv:2609.29748v1`); arXiv math.NT (2026-09-24)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, lemmas, theorems, corollaries, and applications of `arXiv:2609.29748`:

- **Sections 1 & 3 (Setup, Notation, and Auxiliary Estimates)**: Arithmetic semigroups `(G, |·|, P)` with unique prime factorization and multiplicative norm `|·| : G → [1, ∞)` (Definition 3.1), Knopfmacher's Axiom A (`N_G(x) = A x^δ + O(x^η)` with `A > 0` and `0 ≤ η < δ`), Knopfmacher's Prime Number Theorem (`π_G(x) ~ x^δ / (δ log x)`), `y`-smooth elements and smooth-element counting function `Ψ_G(x, y)` (Definition 3.2), the Dickman–de Bruijn function `ρ(u)` (Definition 3.3), the generalized Mertens estimate (Lemma 3.1), and all five intermediate estimates (Lemmas 3.2–3.6: logarithmic power integrals, weighted prime sums, largest-prime-norm inclusion-exclusion, equal-norm prime collision tails, and Riemann–Stieltjes summation with Dickman weight).
- **Section 4 (The Main Theorem)**: Inductive proof of the uniform asymptotic
  $$\Psi_G(x, y) = A x^\delta \rho(u) + O\!\left(\frac{x^\delta}{\log x}\right), \qquad u = \frac{\log x}{\log y},$$
  uniformly for `y ≥ 2` and `0 < u ≤ U` as `x → ∞` (Theorem 4.1 / `thm:main`, also overviewed in Section 1), together with the asymptotic proportion corollary `Ψ_G(x, y) / N_G(x) = ρ(u) + O(1 / log x)` (Corollary 4.2 / `cor:smooth-proportion`) and non-vacuity of the joint `(x, y)` asymptotic filter.
- **Section 5 (Applications)**: Construction and isomorphism-class uniqueness of the arithmetic semigroups of finite abelian groups `G_{ab}` (`|F| = #F`, primes `ℤ/p^rℤ`, double Euler product `ζ_{G_{ab}}(s) = ∏_{r ≥ 1} ζ(rs)`) and finite semisimple associative rings `G_{sar}` (`|R| = #R`, primes `M_m(𝔽_{p^r})` via Wedderburn–Artin and Wedderburn's little theorem), verification of Axiom A with `(A_{G_{ab}}, 1, 1/2)` (Erdős–Szekeres) and `(α_1, 1, 1/2)` via Knopfmacher's asymptotic `N_{G_{sar}}(x) = α_1 x + α_2 x^{1/2} + O(x^{1/3} (log x)^2)` (Knopfmacher 1970, Theorem 3), and instantiation of Theorem 4.1 for `Ψ_{G_{ab}}(x, y)` and `Ψ_{G_{sar}}(x, y)`.

## Paper-to-Module Mapping

| Paper Section / Result | Lean Module | Key Declarations (`Papers.arxiv_2609_29748.*` unless noted) |
|:--- |:--- |:--- |
| §3.1 Arithmetic semigroups & Axiom A (`def:arithmetic-semigroup`) | `PaperLib.NumberTheory.Analytic.ArithmeticSemigroup.Basic` | `NumberTheory.ArithmeticSemigroup`, `NumberTheory.ArithmeticSemigroup.SatisfiesAxiomA`, `NumberTheory.pnatArithmeticSemigroup` |
| §3.3 Chebyshev & zeta functions | `PaperLib.NumberTheory.Analytic.ArithmeticSemigroup.Summation` | `NumberTheory.ArithmeticSemigroup.vonMangoldt`, `chebyshevPsi`, `chebyshevTheta`, `NumberTheory.semigroupZeta` |
| §3.3 Knopfmacher PNT & Mertens' estimate (`lem:mertens`) | `PaperLib.NumberTheory.Analytic.ArithmeticSemigroup.PrimeCounting` | `primeCount_isEquivalent`, `mertensConstant`, `exists_abs_primeSum_rpow_neg_sub_le` |
| §3.1–3.2 Smooth elements & Dickman `ρ` (`def:smooth`, `def:dickman`) | `Papers/arxiv_2609_29748/Defs.lean` | `IsSmooth`, `smoothFinset`, `smoothCount`, `dickmanRho_sub_dickmanRho_natCast`, `dickmanRho_eq_one_sub_log_of_Icc`, `dickmanRho_bounds_on_Icc` |
| §3.3 Lemmas 3.2–3.5 (`lem:integral`, `lem:weighted`, `lem:ie`, `lem:collision`) | `Papers/arxiv_2609_29748/Estimates.lean` | `exists_abs_integral_rpow_sub_one_div_log_sub_le`, `exists_weighted_primeSum_rpow_neg_le`, `weighted_primeSum_rpow_neg_isBigO`, `smoothCount_eq_one_add_sum_primeNormFinset`, `exists_tsum_primeMultiplicity_sq_mul_rpow_le` |
| §3.3 Lemma 3.6 (`lem:stieltjes`) | `Papers/arxiv_2609_29748/StieltjesEstimate.lean` | `exists_abs_stieltjes_dickman_primeSum_sub_le` |
| §1 & §4 Theorem 4.1 (`thm:main`) & Corollary 4.2 (`cor:smooth-proportion`) | `Papers/arxiv_2609_29748/MainTheorem.lean` | `exists_abs_smoothCount_sub_le`, `smoothCount_sub_isBigO`, `smoothCount_filter_neBot`, `exists_abs_smoothCount_div_elemCount_sub_dickmanRho_le`, `smoothCount_div_elemCount_sub_dickmanRho_isBigO` |
| §5 Example 1: Finite abelian groups `G_{ab}` & uniqueness | `Papers/arxiv_2609_29748/AbelianGroupClass.lean` | `FiniteAbelianGroupClass`, `FiniteAbelianGroupClass.nonempty_addEquiv_representative_iff`, `FiniteAbelianGroupClass.existsUnique_representative_addEquiv`, `abelianGroupArithmeticSemigroup`, `abelianGroupArithmeticSemigroup_not_additively_graded` |
| §5 Example 1: `G_{ab}` Euler product & Axiom A | `Papers/arxiv_2609_29748/AbelianGroups.lean` | `abelianGroupConstant`, `abelianGroupConstant_pos`, `abelianGroup_satisfiesAxiomA`, `semigroupZeta_abelianGroup_eq_tprod_riemannZeta` |
| §5 Example 2: Finite semisimple rings `G_{sar}` & Wedderburn–Artin uniqueness | `Papers/arxiv_2609_29748/SemisimpleRingClass.lean` | `FiniteSemisimpleRingClass`, `FiniteSemisimpleRingClass.nonempty_ringEquiv_ringRep_iff`, `FiniteSemisimpleRingClass.existsUnique_finiteSemisimpleRingClass_ringEquiv`, `semisimpleRingArithmeticSemigroup`, `semisimpleRingArithmeticSemigroup_not_additively_graded` |
| §5 Example 2: `α₁`, `α₂`, `ζ(1/2)`, & hyperbola estimate | `Papers/arxiv_2609_29748/SemisimpleRingZeta.lean` | `semisimpleRingAlpha1`, `semisimpleRingAlpha1_pos`, `semisimpleRingAlpha2`, `multipliable_semisimpleRingAlpha1`, `multipliable_semisimpleRingAlpha2` |
| §5 Example 2: Knopfmacher's asymptotic & Axiom A | `Papers/arxiv_2609_29748/SemisimpleRings.lean` | `knopfmacher_semisimpleRing_elemCount_asymptotic`, `semisimpleRing_satisfiesAxiomA` |
| §5 Smooth-element asymptotics for `G_{ab}` & `G_{sar}` | `Papers/arxiv_2609_29748.lean` | `smoothCount_isEquivalent_of_satisfiesAxiomA`, `smoothCount_abelianGroup_sub_isBigO`, `smoothCount_abelianGroup_isEquivalent`, `smoothCount_semisimpleRing_sub_isBigO`, `smoothCount_semisimpleRing_isEquivalent`, `main_theorem_joint_models_nonempty` |
