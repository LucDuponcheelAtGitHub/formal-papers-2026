# $D(N)$-Quadruples in Upper-Triangular $2 \times 2$ Integer Matrices

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, unconditional Lean 4 formalization under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) of all definitions, lemmas, propositions, theorems, corollaries,
remarks, and examples in Andrej Dujella and Zrinka Franušić, *$D(N)$-quadruples in upper-triangular
$2 \times 2$ integer matrices* (`arXiv:2608.29968v1`).

## Source & Attribution

- **Title**: *$D(N)$-quadruples in upper-triangular $2\times2$ integer matrices*
- **Author(s)**: Andrej Dujella, Zrinka Franušić
- **Copyright**: Copyright © 2026 Andrej Dujella, Zrinka Franušić (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.29968 (`arXiv:2608.29968v1`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

None. Every compiled definition, lemma, proposition, theorem, corollary, remark, and example in `Jordan_quadruples_11.tex` (`arXiv:2608.29968v1`) holds as stated and is formalized faithfully under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Scope & Canonical Carriers

- **Unconditional direct proofs**: Every declaration in `Papers.arxiv_2608_29968` is proved
  unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with
  zero `sorry`s and zero custom axioms or megatheorems. In particular, the congruence
  characterization of differences of two squares in $UT_2(\mathbb{Z})$ used in Corollary 6 and
  Section 4 (cited from Dujella and Franušić, `arXiv:2604.23404`) is proved directly in both
  directions (`isUTDiffOfSquares_iff`) in `DiffOfSquares.lean`.
- **Canonical carriers**: Built on Mathlib's `Matrix (Fin 2) (Fin 2) ℤ`, `Matrix (Fin 2) (Fin 2) ℚ`,
  `SymAlg (Matrix (Fin 2) (Fin 2) ℚ)`, `SymAlg (Matrix (Fin 2) (Fin 2) F)`,
  `Matrix.GeneralLinearGroup (Fin 2) ℤ`, `Matrix.IsUpperTriangular`, `Matrix.trace`, and
  `Matrix.det`. All declarations live inside `namespace Papers.arxiv_2608_29968`.

## Modules & Source Correspondence

(Numbering follows the compiled shared theorem counter in `arXiv:2608.29968v1`.)

| Module | Source section | Key formalized results |
| :--- | :--- | :--- |
| `Papers/arxiv_2608_29968/Defs.lean` | Section 2 | Standard-product $D(N)$-$m$-tuples (Def. 1, Example 1), Jordan product via `SymAlg` (non-associativity, general field characteristic $\neq 2$, Jordan identity), Jordan $D(N)$-$m$-tuples (Def. 2), Euler regular extensions, nilpotent degenerate families (Example 2), non-degeneracy (Def. 3), unimodular conjugation invariance (Lemma 1), non-degenerate parametric family (Example 3). |
| `Papers/arxiv_2608_29968/UpperTriangular.lean` | Section 3.1 | $UT_2(\mathbb{Z})$ via `Matrix.IsUpperTriangular`, square & Jordan formulas, closure/non-closure of Jordan product in $UT_2$, $2I$ non-$UT_2(\mathbb{Z})$ square root, upper-triangular Jordan $D(N)$-$m$-tuples (Def. 4), Euler extensions in $UT_2(\mathbb{Z})$, diagonal-swap involution, upper-right scaling invariance & non-degeneracy preservation (Lemma 2), Example 4. |
| `Papers/arxiv_2608_29968/DiffOfSquares.lean` | Section 3.2 | Degenerate construction (Lemma 3), favorable representations (Lemma 4), prototype quadruple theorem (Theorem 5), non-degeneracy criterion & witness (Remark 1), full necessary & sufficient congruence characterization (`isUTDiffOfSquares_iff`) and Case I–IV non-representability equivalence (`not_isUTDiffOfSquares_iff_cases`), Corollary 6, and Remark 3. |
| `Papers/arxiv_2608_29968/ModularObstructions.lean` | Section 4 | $\mathbb{Z}_2^2$-argument (Lemma 7) and non-existence modular obstructions for Case I (Proposition 8) and Case II (Propositions 9, 12, and 13). |
| `Papers/arxiv_2608_29968/ModSixteenObstructions.lean` | Section 4 | Modulo-$16$ non-existence obstructions for Case III (Proposition 15) and Case IV (Propositions 17 and 18). |
| `Papers/arxiv_2608_29968/ExplicitFamilies.lean` | Sections 4–5 | Explicit nonsingular non-degenerate quadruples (Prop. 10), maximal quintuple non-extendability in any order (Prop. 11), non-degenerate square-diagonal family (Prop. 14), scaled $(4, 2t, 4)$ family & difference-of-squares parity (Prop. 16), Section 4.5 classification & residual witnesses (Table 1), and Section 5 polynomial family. |
| `Papers/arxiv_2608_29968.lean` | All sections | Umbrella module re-exporting all six formalization modules. |
