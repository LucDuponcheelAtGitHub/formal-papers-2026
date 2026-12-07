# Translation Monoids and Recursive Evaluation in Finite Binary Algebras

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Volkan Yildiz's preprint *Translation Monoids and Recursive Evaluation in
Finite Binary Algebras* (`arXiv:2604.01486v1`, `MonoidCatalan.tex`),
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
`sorry`s and zero external axiom pillars.

## Formalization Notes

None.

All compiled definitions, theorems, propositions, corollaries, and examples in
`MonoidCatalan.tex` (`arXiv:2604.01486v1`) formalized faithfully
without statement modifications. Note that in the proof of `prop:min-rank-single-J-class`
(`RankIdeals.lean`), surjectivity of `(gf)|_{Im(g)}` on `Im(g)` is deduced directly from
`Im(gfg) ⊆ Im(g)` and `ρ(gfg) = r_min = ρ(g)`, completing the argument without altering the
statement.

## Source & Attribution

- **Title**: *Translation Monoids and Recursive Evaluation in Finite Binary Algebras*
- **Author(s)**: Volkan Yildiz
- **Copyright**: Copyright © 2026 Volkan Yildiz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.01486 (`arXiv:2604.01486v1`, formalized version `arXiv:2604.01486v1`); arXiv math.RA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Formalizes every definition, theorem, proposition, corollary, and worked example in
`MonoidCatalan.tex` (`arXiv:2604.01486v1`). Several structural
statements (`thm:context-in-translation-monoid`, `prop:C-equals-T`, `cor:rank-ideals`) are
established without unnecessary `[Fintype A]` or `1 ≤ r ≤ |A|` restrictions, specializing
directly to finite binary algebras.

## Module Structure

- `Papers/arxiv_2604_01486/Defs.lean`: Full binary bracketings `Bracketing n` (`BinaryTree Unit`)
  of Catalan cardinality `catalan (n - 1)`, term operations `evalTree` / `evalBracketing` (bridged
  to `FreeMagma.lift`), lexicographic evaluation words `evalWord`, bracketing-evaluation arrays
  `bracketingEvalArray`, subterm occurrences `SubtermPos`, one-hole contexts `OneHoleContext`,
  context maps `contextMap`, recursive blocks `evalBlock`, translation monoid
  `translationMonoid A ≤ Function.End A`, realised context maps `realisedContextMaps A`, rank
  `rank`, rank ideals `rankIdeal A r`, minimum rank `minRank A`, and minimum-rank layer
  `minRankIdeal A`.
- `Papers/arxiv_2604_01486/ContextMonoid.lean`: Proofs of `thm:context-in-translation-monoid`,
  `cor:recursive-blocks`, `prop:C-equals-T`, `cor:every-element-realized`, and
  `cor:all-ideals-and-Jclasses-realized`, plus non-vacuity witnesses.
- `Papers/arxiv_2604_01486/RankIdeals.lean`: Proofs of `prop:rank-monotonicity`, `cor:rank-ideals`,
  `prop:min-rank-single-J-class`, `cor:minimal-ideal` (identifying `minRankIdeal A` with
  `Semigroup.minimalIdeal (translationMonoid A)`), `prop:J-same-rank`, and
  `prop:no-eventual-collapse`.
- `Papers/arxiv_2604_01486/Examples.lean`: Full verification of Example 1 (two-element NAND algebra
  with evaluation words `[1, 1, 1, 1, 0, 0, 0, 1]` vs `[1, 0, 1, 0, 1, 0, 1, 1]` and recursive
  blocks `[1, 1]` vs `[0, 0]`) and Example 2 (`ex:rank-not-J`, three-element algebra with
  `|T(ThreeAlg)| = 7` and two distinct rank-2 Green $\mathcal{J}$-classes).
- `Papers/arxiv_2604_01486.lean`: Top-level public export module.
- `## Formalization Notes`: Formalization notes (`None.`).
