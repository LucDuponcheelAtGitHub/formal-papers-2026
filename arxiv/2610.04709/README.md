# Formal Matrix Rings with the Involution Property (`arXiv:2610.04709`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

- **Lemma 1 (unused diagonal hypothesis)**: The source statement of Lemma 1 mentions the standing assumption that `R` and `S` have the involution property, which is not used in the proof (and is not yet available when Lemma 1 is invoked in the necessity direction of Proposition 1). The formalized statement `Papers.arxiv_2610_04709.lemma5_isInvolutionElem_iff` omits that unused hypothesis and therefore strictly generalizes the source statement.
- **Theorem numbering convention**: In `main__2_.tex`, each theorem-like environment uses its own independent counter, yielding Definitions 1--4, Lemma 1, Proposition 1, Theorem 1, Examples 1--2, and Counterexamples 1--2 (note that the source prose at L479 and L538 hardcodes `Proposition~6` when referring to Proposition 1). The Lean declaration names (`lemma5_*`, `proposition6_*`, `theorem7_*`, `example8_*`, `example9_*`, `counterexample10_*`, `counterexample11_*`) retain sequential environment numbering for stability.

## Source & Attribution

- **Title**: *Formal Matrix Rings with the Involution Property*
- **Author**: Valeriya Kirova (CR4AI, University MEPHI)
- **Copyright**: Copyright © 2026 Valeriya Kirova (retained by the author under the license below)
- **Source**: <https://arxiv.org/abs/2610.04709> (`arXiv:2610.04709v2`, staged source file `main__2_.tex`, submitted 2026-10-24, updated 2026-10-27)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The original work is licensed under CC BY 4.0 and provided as-is without warranties of any kind (see Section 5 of the CC BY 4.0 legal code at <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: This directory (`Papers/arxiv_2610_04709/`), `Papers/arxiv_2610_04709.lean`, and its `README.md` constitute an AI-generated Lean 4 formalization adapted from the source preprint, translating its definitions, constructions, lemmas, propositions, theorems, examples, and counterexamples into Lean 4. No endorsement by or affiliation with the original author or copyright holder is implied.

## Formalization Scope

Every definition, construction, lemma, proposition, theorem, example, and counterexample in the compiled text of `main__2_.tex` (`arXiv:2610.04709`) is formalized in Lean under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms.

## Module & Source Mapping

| Source item (`main__2_.tex`) | Lean module | Primary declaration(s) |
|:--- |:--- |:--- |
| Definitions 1--2 (left/right modules & bimodules) | `Papers/arxiv_2610_04709/Defs.lean` | `Module`, `SMulCommClass`, `Papers.arxiv_2610_04709.leftModule_axioms`, `Papers.arxiv_2610_04709.rightModule_axioms`, `Papers.arxiv_2610_04709.bimodule_axiom` |
| Section* Construction (Morita contexts, associativity converse, triangular & corner embeddings) | `Papers/arxiv_2610_04709/Defs.lean` | `Papers.arxiv_2610_04709.ofTensorMaps`, `Papers.arxiv_2610_04709.moritaContextOfBlockMulAssoc`, `Papers.arxiv_2610_04709.blockMul_assoc_mixed_assoc`, `Papers.arxiv_2610_04709.upperTriangularOfMorita`, `Papers.arxiv_2610_04709.lowerTriangularOfMorita`, `Papers.arxiv_2610_04709.cornerEmbedFst` |
| Definitions 3--4 (units, involutions, involution property) | `Papers/arxiv_2610_04709/Defs.lean` | `IsUnit`, `Ring.IsInvolutionElem`, `Ring.HasInvolutionProperty`, `Papers.arxiv_2610_04709.unit_unique_inv`, `Papers.arxiv_2610_04709.involution_one_and_neg_one` |
| Lemma 1 (involutions in `2 × 2` upper-triangular matrices) | `Papers/arxiv_2610_04709/UpperTriangular.lean` | `Papers.arxiv_2610_04709.lemma5_isInvolutionElem_iff` |
| Proposition 1 (`2 × 2` upper-triangular involution property iff) | `Papers/arxiv_2610_04709/UpperTriangular.lean` | `Papers.arxiv_2610_04709.proposition6_hasInvolutionProperty_iff` |
| Theorem 1 (formal matrix rings of arbitrary finite order) | `Papers/arxiv_2610_04709/FormalMatrix.lean` | `Papers.arxiv_2610_04709.morita_hasInvolutionProperty`, `Papers.arxiv_2610_04709.theorem7_hasInvolutionProperty_fin`, `Papers.arxiv_2610_04709.theorem7_hasInvolutionProperty`, `Papers.arxiv_2610_04709.theorem7_matrix` |
| Example 1 (fields of characteristic `≠ 2`) | `Papers/arxiv_2610_04709/Examples.lean` | `Papers.arxiv_2610_04709.example8_field_char_ne_two`, `Papers.arxiv_2610_04709.example8_witness` |
| Example 2 (`T₂(𝔽₃)` and explicit matrix decomposition) | `Papers/arxiv_2610_04709/Examples.lean` | `Papers.arxiv_2610_04709.example9_upperTriangular_zmod3`, `Papers.arxiv_2610_04709.example9_explicit_matrix_decomp` |
| Counterexample 1 (`𝔽₂` fails the involution property) | `Papers/arxiv_2610_04709/Examples.lean` | `Papers.arxiv_2610_04709.counterexample10_zmod2` |
| Counterexample 2 (`ℤ` and `T₂(ℤ)` fail the involution property) | `Papers/arxiv_2610_04709/Examples.lean` | `Papers.arxiv_2610_04709.counterexample11_int`, `Papers.arxiv_2610_04709.counterexample11_upperTriangular_int` |
