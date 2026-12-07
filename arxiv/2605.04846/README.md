# Cofinality of Regular Tournaments (`arXiv:2605.04846`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Omar Hatem, Sara Mohamed, Isabel Müller, Daoud Siniora
- **Title**: *Cofinality of Regular Tournaments*
- **Source**: `arXiv:2605.04846v1` (`arxiv.tex`)
- **Umbrella Module**: `Papers.arxiv_2605_04846` (`Papers/arxiv_2605_04846.lean`)

## Source & Attribution

- **Title**: *Cofinality of Regular Tournaments*
- **Author(s)**: Omar Hatem, Sara Mohamed, Isabel Müller, Daoud Siniora
- **Copyright**: Copyright © 2026 Omar Hatem, Sara Mohamed, Isabel Müller, Daoud Siniora (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.04846 (`arXiv:2605.04846`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, lemmas, propositions, theorems, corollaries, and
algorithms across Sections 1–5 of `arXiv:2605.04846` on finite directed graphs (`Digraph V`) and
natural-number matrices (`Matrix (Fin m) (Fin n) ℕ`). Every result is proved unconditionally in
standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`), with zero
`sorry`s and zero external axioms.

In particular:
- **Section 4 Gale–Ryser Theorem**: proved constructively in full `\lambda`-bounded generality via
  integral max-flow/min-cut (`TauCeti.Flow.exists_val_eq_arrowSum`), alongside the Griggs–Reid
  score-sequence induction proved unconditionally from Landau's criterion.
- **Section 5 Greedy Algorithm Conjecture**: the paper conjectures that its greedy algorithm always
  constructs a `(2n + 1)`-vertex Type-II regular tournament containing the input `n`-vertex
  tournament `V`. We formalize the algorithm faithfully (for both canonical sorting and arbitrary
  tie-breaking relabelings at step (iii)) and **prove the conjecture unconditionally** by
  establishing that leftmost greedy selection followed by sorting maintains the Gale–Ryser
  conjugate-majorization invariant.

## Section-to-Module Mapping

| Source Section / Item | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 1 (Main Theorems) | `TypeTwoCofinality` | `Digraph.cofinal_typeI_and_typeII_regularTournaments`, `Digraph.cofinal_regular_typeI_typeII_tournaments` |
| Sec. 2 (Preliminaries, Def. Regularity) | `Preliminaries` | `Digraph.isTournament_iff_irrefl_antisymm_total_distinct`, `Digraph.scoreSeq`, `Digraph.IsTournament.isTrans_iff_scoreSeq_eq_val`, `Digraph.charge`, `Digraph.IsTournament.even_card_iff_odd_charge`, `Digraph.IsRegularTournament`, `Digraph.IsRegularTournament.odd_card`, `Digraph.IsTournament.tfae_isRegularTournament`, `Digraph.IsTypeIRegularTournament`, `Digraph.IsTypeIIRegularTournament` |
| Sec. 3 (Lemma, Theorem) | `RegularCofinality` | `Digraph.extendRegularByTwo`, `Digraph.exists_embedding_regularTournament_card_add_two`, `Digraph.circulantOddTournament`, `Digraph.exists_embedding_regularTournament_of_odd_le`, `Digraph.exists_embedding_regularTournament` |
| Sec. 4 (Type-I Lemma, Def. Tournament Matrix, Block `B`) | `TypeOneCofinality` | `Digraph.typeICloneExtension`, `Digraph.exists_embedding_isTypeIRegularTournament`, `Digraph.IsTournamentMatrix`, `Digraph.isTournamentMatrix_iff_exists_isTournament`, `Digraph.typeIIBlockTournament`, `Digraph.IsTournament.typeIIBlockTournament_isTypeIIRegularTournament_iff` |
| Sec. 4 (Gale–Ryser `\label{gale-ryser}`) | `GaleRyserLambda` | `Matrix.exists_le_lam_matrix_of_antitone_iff`, `Matrix.exists_zeroOne_matrix_of_antitone_iff` |
| Sec. 4 (`(\dagger)`, `(\star)`, `(\ddagger)`, Griggs–Reid Thm.) | `GriggsReid` | `Digraph.SatisfiesGaleRyserCriterion`, `Digraph.SatisfiesComplementLandau`, `Digraph.SatisfiesGriggsReidCondition`, `Digraph.griggsReidNext`, `Digraph.isTournamentScoreSeq_griggsReidNext`, `Digraph.strict_griggsReidCondition_at_repeat`, `Digraph.satisfiesGriggsReidCondition_iff_griggsReidNext`, `Digraph.isTournamentScoreSeq_satisfiesGriggsReidCondition`, `Digraph.IsTournament.scoreSeq_satisfiesGaleRyserCriterion` |
| Sec. 4 (Type-II Cofinality Cor.) | `TypeTwoCofinality` | `Digraph.exists_typeIIBlockMatrix`, `Digraph.exists_embedding_isTypeIIRegularTournament` |
| Sec. 5 (Greedy Algorithm & Conjecture) | `GreedyTypeTwo` | `Digraph.greedyVertexEquiv`, `Digraph.greedyStep`, `Digraph.greedyTypeIIMatrix`, `Digraph.greedyTypeIITournament`, `Digraph.IsGreedyTypeIIRun`, `Digraph.IsGreedyTypeIIRun.typeIIBlockTournament_isTypeIIRegularTournament`, `Digraph.greedyTypeIITournament_isTypeIIRegularTournament`, `Digraph.exists_typeII_of_greedyAlgorithm` |
