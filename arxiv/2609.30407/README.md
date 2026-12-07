# Supercharacter Theory and Applications to Ramanujan Sums over a Finite Frobenius Ring

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalized in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside
`namespace Papers.arxiv_2609_30407`.

## Source & Attribution

- **Title**: Supercharacter theory and applications to Ramanujan sums over a finite Frobenius ring
- **Authors**: Tung T. Nguyen, Nguyen Duy Tân, Enrique Treviño
- **e-Print**: [arXiv:2609.30407](https://arxiv.org/abs/2609.30407) (`arXiv:2609.30407v1`, 2026-09-24)
- **Copyright**: Copyright (c) 2026 the author(s)
- **License**: [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)
  ([Legal Code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Warranty Disclaimer**: Provided without warranties (see the CC BY 4.0 Legal Code).
- **Adaptation Notice**: Adapted (AI-generated Lean 4 formalization) from the source LaTeX
  manuscript; mathematical definitions, statements, and proofs have been translated and
  formalized in Lean 4. No endorsement by the original authors is implied.

## Scope

This formalization covers all definitions, propositions, lemmas, theorems, and corollaries of
Sections 2, 3, and 4 of `arXiv:2609.30407v1` under standard Lean axioms:

- **Subsection 2.1 (`subsec:supercharacter_group`: Supercharacter theory and supercharacter table of
  a finite abelian group)**: additive supercharacter theories `(𝒦, 𝒳)`, supercharacter evaluation,
  row and column orthogonality, determinant modulus `|det(S)|` (`thm:det-general`), dual
  superclass sums `Ω_K(X)`, reciprocity, reality under symmetric supercharacter theories, and dual
  orthogonality.
- **Subsection 2.2 (`subsec:supercharacter_ring`: Orthogonality relations for Ramanujan sums over a
  finite Frobenius ring)**: finite commutative Frobenius rings (`defn:frobenius`), non-degenerate
  `ℤ/nℤ`-linear functionals `ψ`, Pontryagin-type additive isomorphism `R ≃+ AddChar R ℂ`,
  equivalence with quasi-Frobenius rings, binary and finite product decompositions, Artinian local
  decomposition, simple-socle / unique-minimal-ideal characterizations, ring totient `φ(R)`, ring
  Möbius function `μ(R)`, generalized Ramanujan sums `c(g, R)` (`def:ramanujan_sums`), the
  unit-orbit supercharacter theory (`prop:supercharacter_associated_units`), Fekete polynomials,
  first and second orthogonality relations (`prop:first_orthogonal`, `prop:second_orthogonal`) via
  both supercharacter duality and unitary Cayley graphs / direct ring-theoretic proofs, and
  explicit formulas for the `k`-th moments `M_k(R)` (`def:k-moment`, `prop:k-moment`) including
  the graph-theoretic formula for `M_3(R)`.
- **Section 3 (`sec:determinant`: Ramanujan determinant)**: the Ramanujan matrix `C_R`,
  coincidence `S = C_R` with the unit-orbit supercharacter table (`thm:table-ramanujan`),
  determinant modulus `|det(C_R)| = |R|^{τ(R)/2}` (`thm:determinant`), Kronecker product
  factorization over `R₁ × R₂`, and the criterion `det(C_R) ≠ 0` if and only if `R` is a
  Frobenius ring.
- **Section 4 (`sec:Kluyver`: Kluyver's formula)**: Kluyver's ideal-divisor formula for `c(g, R)`
  over any finite commutative ring `R`.

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Subsection 2.1 (Supercharacters) | `Papers/arxiv_2609_30407/SupercharacterBasic.lean` | `AddSupercharacterTheory`, `addSupercharacter`, `row_orthogonality` |
| Subsection 2.1 (Supercharacter table & dual sums) | `Papers/arxiv_2609_30407/SupercharacterTable.lean` | `table`, `column_orthogonality`, `norm_det_table_of_card_eq`, `dualSuperclassSum`, `dual_orthogonality` |
| Subsection 2.2 (Finite Frobenius rings) | `Papers/arxiv_2609_30407/FrobeniusRing.lean` | `IsNondegFunctional`, `IsFrobeniusRing`, `frobTwistAddEquiv`, `isFrobeniusRing_iff_isQuasiFrobeniusRing` |
| Subsection 2.2 (Generalized Ramanujan sums) | `Papers/arxiv_2609_30407/RamanujanBasic.lean` | `ringTotient`, `ringMobius`, `ramanujanSum`, `ringRamanujanSum`, `unitSupercharacterTheory`, `feketePolynomial` |
| Subsection 2.2 (Orthogonality relations) | `Papers/arxiv_2609_30407/RamanujanOrthogonality.lean` | `sum_ramanujanSum_sq_via_supercharacter`, `sum_ringRamanujanSum_sq`, `sum_ramanujanSum_mul_via_supercharacter`, `sum_ringRamanujanSum_mul_eq_zero` |
| Subsection 2.2 (Moments of Ramanujan sums) | `Papers/arxiv_2609_30407/RamanujanMoments.lean` | `ramanujanMoment`, `ramanujanMoment_pi_local_frobenius`, `ramanujanMoment_three_via_cayleyGraph` |
| Section 3 (Ramanujan matrix & determinant) | `Papers/arxiv_2609_30407/RamanujanDeterminant.lean` | `ramanujanMatrix`, `supercharacterTable_eq_ramanujanMatrix`, `norm_det_ramanujanMatrix_of_isFrobeniusRing`, `det_ramanujanMatrix_prod`, `det_ramanujanMatrix_ne_zero_iff_isFrobeniusRing` |
| Section 4 (Kluyver's formula) | `Papers/arxiv_2609_30407/KluyverFormula.lean` | `kluyverSum`, `ringRamanujanSum_eq_kluyverSum` |
