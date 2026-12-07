# Semiring Identities in the Semigroup $B_2$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Semiring identities in the semigroup $B_2$*
- **Author(s)**: Vyacheslav Yu. Shaprynskii (`Vyacheslav Yu. Shaprynskiĭ`)
- **Copyright**: Copyright © 2026 Vyacheslav Yu. Shaprynskii (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.01706 (`arXiv:2604.01706v1`); arXiv math.GR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory contains a complete, unconditional formalization under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) of `arXiv:2604.01706`. No external megatheorems or
unproven hypotheses are assumed. All paper-specific declarations reside inside
`namespace Papers.arxiv_2604_01706` and are exported through `Papers/arxiv_2604_01706.lean`.

## Mathematical Summary & Section-to-Module Mapping

1. **`Papers/arxiv_2604_01706/Defs.lean`** — *Section 1 & Beginning of Section 2 (Algebraic
   Structures, Matrix Representations, and the System $\Sigma$)*:
   - Naturally semilattice-ordered inverse semigroups (`NaturallySemilatticeOrdered`), Schein's
     left and right distributivity of multiplication over greatest lower bounds (`mul_glb`,
     `glb_mul`), and the induced additively idempotent semiring structure (`toAddIdempSemiring`)
     together with order duality (`natLE_toAddIdempSemiring_iff`).
   - Rook monoids $\mathcal{R}_n$ (`RookMonoid n`), their $\{0, 1\}$-matrix representation
     (`RookMatrix n`, `rookMatrixEquiv`), and Garvackii's rook inequality
     $x_2 z_2 \le x_1 z_1 + x_1 z_2 + x_2 z_1$ in $\mathcal{R}_n$ for every $n \in \mathbb{N}$
     (`rookMonoid_rook_natLE`, `satisfies_rookFinEquations_rookMonoid`).
   - The $5$-element Brandt semiring $B_2$ (`B2Semiring` on
     `Semigroup.BrandtSemigroup PUnit (Fin 2)`), matrix units `e11, e12, e21, e22`, guarded
     row/column accessors `b2Row` and `b2Col`, addition and multiplication formulas (`b2_add_eq`,
     `b2_mul_eq`), combinatoriality (`isCombinatorial_b2Semiring`), semigroup identities
     $x^2 \approx x^3$, $x y x y x \approx x y x$, $x^2 y^2 \approx y^2 x^2$, the embedding
     `b2ToRook2` into $\mathcal{R}_2$, the $6$-element Brandt monoid $B_2^1$ (`B2Monoid`), and the
     $4$-element subsemiring $B_0$ (`B0Semiring`).
   - The finite equational system $\Sigma$ (`rookFinEquations`, `crossingFinEquations`,
     `sigmaAxioms`, `b2BasisAxioms`), syntactic derivability relations `DerivesSigma` and
     `DerivesSigmaLE`, soundness of $\Sigma$ in $B_2$ (`satisfies_sigmaAxioms_b2`, Lemma 1), and
     refutation of the crossing identity in $B_2^1$ and $\mathcal{R}_2$.

2. **`Papers/arxiv_2604_01706/EdgeClosure.lean`** — *Section 1 Edge-Closure Invariants & Section 2
   Deduction Sequences*:
   - Endpoint tags `EndTag` ($\{1, 2\}$), polynomial content `content` ($c(\mathbf{p})$),
     contiguous two-letter subwords `HasAdjPair`, generating edge relations `rho1`, `rho2`, `rho3`,
     equivalence closure `rho` ($\rho(\mathbf{p})$), quotient carrier `RhoQuotient`
     ($(c(\mathbf{p}) \times \{1, 2\}) / \rho(\mathbf{p})$), initial and terminal classes
     `initClass` ($\mathrm{Init}(\mathbf{p})$) and `termClass` ($\mathrm{Term}(\mathbf{p})$), and
     `SameB2Invariants`.
   - Syntactic reversal duality, finite decidability, and Lemma 3 (`exists_isRhoSeq_of_rho_of_ne`,
     `rho_iff_exists_isRhoSeq`, `rho1_iff_of_rhoStep`, `rho2_iff_of_rhoStep`,
     `rho3_iff_of_rhoStep`, `rho3Inv_iff_of_rhoStep`).

3. **`Papers/arxiv_2604_01706/Soundness.lean`** — *Section 2 Quotient Separation Valuations &
   Lemma 2*:
   - Word and polynomial evaluation rules in `B2Semiring`, quotient separation valuations `valPhi`
     ($\mathrm{val}_\varphi$) with `realize_valPhi_self`, characterization of nonzero evaluations
     (`realize_b2_ne_zero_iff_exists_valPhi`), transpose duality (`b2MulOppositeEquiv`), and
     Lemma 2 (`sameB2Invariants_of_satisfiesEquation_b2`).

4. **`Papers/arxiv_2604_01706/Completeness.lean`** — *Section 2 Syntactic Completeness of
   $\Sigma$*:
   - Reversal invariance of `DerivesSigma` and `DerivesSigmaLE`, Lemma 4
     (`exists_head_derivesSigmaLE_of_mem_initClass`), Corollary 1
     (`exists_last_derivesSigmaLE_of_mem_termClass`), Lemma 5
     (`exists_hasAdjPair_derivesSigmaLE_of_rho`), and Lemma 6 (`derivesSigma_of_sameB2Invariants`).

5. **`Papers/arxiv_2604_01706/MainResults.lean`** — *Theorems 1 & 2, Decidability, and Benchmarks*:
   - Theorem 2 (`satisfiesEquation_b2_iff_sameB2Invariants`, `satisfiesEquation_b2_iff`,
     `satisfiesEquation_b2_tfae`, `mem_finEqTheory_b2_iff`) and decidable identity checking
     (`instDecidableSatisfiesEquationB2`, `checkB2Identity`, `card_rhoQuotient_le`).
   - Theorem 1 (`satisfiesEquation_b2_iff_forall_aiSemiring`, `isBasisFor_b2BasisAxioms`,
     `isBasisFor_aiAxioms_union_sigmaAxioms`, `variety_b2_eq`, `isFinitelyBased_b2Semiring`,
     `isFinitelyBasedClass_variety_b2`).
   - Syntactic derivations from $\Sigma$ of the semigroup basis identities $x^2 \approx x^3$,
     $x y x y x \approx x y x$, and $x^2 y^2 \approx y^2 x^2$ (`derivesSigma_periodicity`,
     `derivesSigma_shortening`, `derivesSigma_sq_comm`), irredundancy witnesses for each of the
     four conditions in Theorem 2, and strict variety inclusion
     $\mathrm{Var}(B_0) \subsetneq \mathrm{Var}(B_2)$ (`variety_b0_ssubset_variety_b2`).
