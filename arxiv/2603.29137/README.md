# An Optimal 14-Symbol Hybrid Basis for BCH-Algebras

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mahesh Ramani and Shlok Kumar, *An Optimal 14-Symbol Hybrid Basis for
BCH-Algebras* (`arXiv:2603.29137v1`).

## Source & Attribution

- **Title**: *An Optimal 14-Symbol Hybrid Basis for BCH-Algebras*
- **Author(s)**: Mahesh Ramani, Shlok Kumar
- **Copyright**: Copyright © 2026 Mahesh Ramani, Shlok Kumar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.29137 (`arXiv:2603.29137v1`, version `arXiv:2603.29137v1`); arXiv math.LO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, lemmas, and theorems in `arXiv:2603.29137v1` are formalized inside
`namespace Papers.arxiv_2603_29137` on top of the canonical Hu–Li `BCHAlgebra` class and the
type-`(2, 0)` first-order algebraic signature `FirstOrder.Language.bch` /
`FirstOrder.Language.bchQuasivariety` in `PaperLib.Logic.QuantumAlgebra.BCHAlgebra`. Every
result is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no
external megatheorem axioms or conditional conjecture hypotheses.

1. **Axiomatic Equivalence (Sections 2–3)**:
   - Standard three-axiom BCH presentation `{B1, B2, B3}` (`x * x = 0`,
     `x * y = 0 ∧ y * x = 0 → x = y`, `(x * y) * z = (x * z) * y`) and two-axiom hybrid
     presentation `{G, A3}` (`((x * y) * z) * ((x * (z * 0)) * y) = 0` and antisymmetry).
   - Direction 1 (`lemma_one`, `lemma_two`, `lemma_three`, `lemma_four`, `axiom_G_of_bch`):
     derivation of `(G)` from `{B1, B2, B3}`.
   - Direction 2 (`lemma_five_left`, `lemma_five_right`, `lemma_five`, `lemma_six`,
     `axiom_B1_of_hybrid`, `lemma_seven`, `lemma_eight`, `axiom_B3_of_hybrid`): derivation of
     `(B1)` and `(B3)` from `{G, A3}`.
   - Theorem 1 (`equivHybridBCH`, `bchQuasivariety_models_iff_hybridBCHQuasivariety`): bijection
     `BCHAlgebra X ≃ HybridBCH X` preserving `0` and `*`, and first-order quasivariety model
     equivalence over `FirstOrder.Language.bch`, instantiated on the non-BCI proper BCH-algebra
     `BCHAlgebra.FourElemProperBCH`.
2. **Strict Minimality & 14-Symbol Optimality (Section 4)**:
   - Syntactic symbol-count calculus (`eqOpCount_eq_sub_two`,
     `eqSymbolCount_eq_two_mul_leafCount_sub_two`, `even_eqSymbolCount`,
     `not_eqSymbolCount_eq_thirteen`, `eqSymbolCount_lt_fourteen_iff`,
     `finEqSymbolCount_bchB1Eq`, `finEqSymbolCount_axiomGEq`): an equation with $L$ leaves has
     $L - 2$ binary operations and $2L - 2$ symbols, ruling out 13-symbol equations and showing
     that `(G)` has length $14$.
   - Arbitrary-arity reduction (`threeVar_reduction_of_zmod8_sound`): any equation with $L \le 7$
     leaves holding in `(ZMod 8, -, 0)` has balanced signed weights and reduces semantically across
     all type-`(2, 0)` structures to a three-variable equation over `Fin 3`.
   - Exhaustive finite-countermodel proof (`exists_finite_countermodel_of_lt_fourteen`,
     `not_axiomatizes_bch_of_symbolCount_lt_fourteen`,
     `not_axiomatizes_bch_of_eqSymbolCount_lt_fourteen`, `isLeast_hybrid_basis_symbolCount`):
     every equation of strictly fewer than $14$ ($\le 12$) symbols either fails in a finite
     BCH-algebra (`ZMod 8`, `TwoElemBoolBCH`, `FourElemBCHA`, `FourElemBCHB`) or holds alongside
     `(A3)` in a finite non-BCH structure (`ConstOneAlg`, `LeftProjAlg`, `ThreeElemM1`,
     `ThreeElemM2`, `ThreeElemM5`), establishing $14$ as the least (`IsLeast`) equational symbol
     count completing `(A3)` into a basis for BCH-algebras.

## Module Map

| File | Description |
|:--- |:--- |
| `Papers/arxiv_2603_29137.lean` | Top-level umbrella module re-exporting the formalization |
| `Papers/arxiv_2603_29137/Equivalence.lean` | Hybrid basis `{G, A3}`, Lemmas 1–8, and Theorem 1 |
| `Papers/arxiv_2603_29137/SymbolCount.lean` | `2L - 2` symbol-count calculus and `ZMod 8` 3-variable reduction |
| `Papers/arxiv_2603_29137/Countermodels.lean` | Finite BCH soundness and `(A3)` completeness countermodels |
| `Papers/arxiv_2603_29137/Minimality.lean` | Exhaustive `< 14`-symbol elimination and `IsLeast` optimality |
| `## Formalization Notes` | Formalization notes log (`None.`) |
