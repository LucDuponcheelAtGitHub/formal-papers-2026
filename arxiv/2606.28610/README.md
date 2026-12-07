# Chordality, Syzygies, and Shellability for Hypergraphic Analogues of Interval Graphs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Anton Dochtermann, Bennet Goeckner, Marta Pavelka
- **Preprint**: [`arXiv:2606.28610v1`](https://arxiv.org/abs/2606.28610) (`math.CO`)
- **Axioms**: Standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)

## Overview & Scope

This directory contains a complete Lean 4 formalization under standard Lean axioms of Anton Dochtermann, Bennet Goeckner, and Marta Pavelka's paper *Chordality, syzygies, and shellability for hypergraphic analogues of interval graphs* (`arXiv:2606.28610`), covering Sections 1–5 (all definitions, lemmas, propositions, theorems, corollaries, remarks, figures, and worked examples; Section 6 consists of open research questions together with the cited background Theorem 6.2 of Gilmore–Hoffman, which is unused in Sections 1–5). One minor inaccuracy in an intermediate lemma in the source preprint is repaired and documented with a compiling counterexample in `## Formalization Notes`.

## Module Map

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| [`Papers/arxiv_2606_28610.lean`](Papers/arxiv_2606_28610/) | Barrel re-export | Re-exports all nine formalization modules |
| [`Clutter.lean`](Papers/arxiv_2606_28610/Clutter.lean) | Section 2 (Definition 2.2) & Section 4 (Definitions 4.1, 4.2, 4.4; Lemma 4.6) | `Clutter`, `Clutter.toHypergraph`, `toClutter`, `compl`, `Clutter.ind`, `minimalNonfaces`, `minimalNonfaces_ind`, `ind_minimalNonfaces`, `dual`, `dual_isPure`, `dual_eq_alexanderDual`, `Clutter.del`, `Clutter.contract`, `del_del`, `contract_contract`, `del_contract`, `Clutter.IsMinorOn`, `IsMinorOn.exists_circuit_supset`, `Clutter.IsSimplicialVertex`, `Clutter.IsChordal` |
| [`UnderclosedCointerval.lean`](Papers/arxiv_2606_28610/UnderclosedCointerval.lean) | Section 3 (Definitions 3.1–3.2; Lemmas 3.3–3.4; Theorem 3.5) & Section 4 (Lemma 4.5) | `layer`, `IsCointervalOn`, `IsCointerval`, `Clutter.IsUnderclosedWith`, `Clutter.IsUnderclosed`, `IsUnderclosedWith.min_card_eq`, `IsUnderclosedWith.bot_mem_card_eq`, `IsCointerval.le_mem`, `isCointerval_iff_isUnderclosedWith_compl`, `IsUnderclosedOn.del`, `IsUnderclosedWith.delSubtype`, `IsUnderclosed.delSubtype` |
| [`Chordality.lean`](Papers/arxiv_2606_28610/Chordality.lean) | Section 2.2 & Section 4 (Lemma 4.7, Theorem 4.9, Proposition 4.10) | `circuitIdeal`, `circuitIdeal_eq_stanleyReisnerIdeal_ind`, `stanleyReisnerIdeal_eq_circuitIdeal_minimalNonfaces`, `IsUnderclosedWith.isSimplicialVertex_max'_of_isMinorOn`, `IsUnderclosed.isChordal`, `Clutter.coneOption`, `coneOption_isChordal_and_not_isUnderclosed` |
| [`VertexDecomposability.lean`](Papers/arxiv_2606_28610/VertexDecomposability.lean) | Section 2.1 (Provan–Billera shellability) | `IsFacet`, `IsSheddingVertex`, `IsVertexDecomposable`, `IsVertexDecomposable.isShellable`, `coneApex`, `isVertexDecomposable_coneApex` |
| [`DualDecomposability.lean`](Papers/arxiv_2606_28610/DualDecomposability.lean) | Section 4 (Corollary 4.13) & Section 5 | `dual_isVertexDecomposable_of_isUnderclosedWith`, `dual_isVertexDecomposable_of_isUnderclosed`, `dual_isShellable_of_isUnderclosed` |
| [`IndependenceShelling.lean`](Papers/arxiv_2606_28610/IndependenceShelling.lean) | Section 2.1 & Section 4 (Corollary 4.12) | `IsNonPureShellingOrder`, `IsNonPureShellable`, `Clutter.contractSubtype`, `Clutter.IsChordal.isNonPureShellable_ind`, `Clutter.IsUnderclosed.isNonPureShellable_ind` |
| [`LexShelling.lean`](Papers/arxiv_2606_28610/LexShelling.lean) | Section 5 (Theorem 5.1; Remark 5.2; Definition 5.3; Lemmas 5.4–5.5; Remark 5.8) | `IsAdjacent`, `isShellingOrder_iff_adjacent`, `LexLt`, `smallestMissing`, `secondSmallestMissing`, `initSet`, `finSet`, `bumpFacet`, `bumpFacet_properties`, `compl_bumpFacet_notMem_edges`, `IsLexShellingOrder`, `IsLexShellable`, `dual_isLexShellable_of_isUnderclosedWith`, `dual_isLexShellable_of_isUnderclosed`, `isHomologyFacet_of_ge_three` |
| [`Examples.lean`](Papers/arxiv_2606_28610/Examples.lean) | Examples 2.3, 3.6, 4.3, 4.8, Figure 1, & infinite coning family | `exDual_isChordal`, `exDual_isLexShellable`, `exUndercoint_isCointerval`, `exContractionC_contract_six_not_isUnderclosed`, `figC_isChordal`, `figC_not_isUnderclosed`, `exists_chordal_not_isUnderclosed_uniform` |
| [`ShellingExamples.lean`](Papers/arxiv_2606_28610/ShellingExamples.lean) | Remark 4.11, Examples 5.6, 5.7, 5.9, & Note 1 counterexample | `threeK2_isUnderclosed`, `threeK2_coneOption_not_isUnderclosed`, `exPandQ_computations`, `exIllustrate_computations`, `exCompleteShelling_lex_and_homology`, `erratum1_bumpFacet_inter_card_ne` |

## Formalization Notes

1. **Intersection cardinality in Lemma 5.4 (bullet 2)**
   - **Source statement**: For a facet $F$ of $\mathrm{dual}(\mathcal{C})$ of cardinality $|F| = d$ and $j \in F \setminus \mathrm{init}(F)$, bullet 2 of Lemma 5.4 writes $|F(j) \cap F| = d$ ("so that $F(j)$ and $F$ differ in one vertex").
   - **Note**: Since $F(j) = (F \setminus \{j\}) \cup \{i\}$ with $j \in F$ and $i \in V \setminus F$, the intersection $F(j) \cap F = F \setminus \{j\}$ has cardinality $d - 1$, not $d$ (which is already confirmed by Example 5.6, where $d = 6$ and $|F(7) \cap F| = |F(9) \cap F| = 5$).
   - **Counterexample and formalization**: Formalized in `erratum1_bumpFacet_inter_card_ne` (`Papers/arxiv_2606_28610/ShellingExamples.lean`), showing $|F| = 6$ and $|F(7) \cap F| = 5 \neq 6$ for $F = 124579$ on $[9]$; repaired in `bumpFacet_properties` (`Papers/arxiv_2606_28610/LexShelling.lean`) with `(bumpFacet F j h ∩ F).card = F.card - 1`.

## Source & Attribution

- **Title**: *Chordality, syzygies, and shellability for hypergraphic analogues of interval graphs*
- **Authors**: Anton Dochtermann, Bennet Goeckner, Marta Pavelka
- **Copyright**: Copyright © 2026 Anton Dochtermann, Bennet Goeckner, and Marta Pavelka.
- **Source**: [`https://arxiv.org/abs/2606.28610`](https://arxiv.org/abs/2606.28610) (`arXiv:2606.28610`)
- **License**: Creative Commons Attribution 4.0 International ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); full legal code at [`https://creativecommons.org/licenses/by/4.0/legalcode`](https://creativecommons.org/licenses/by/4.0/legalcode)), provided without warranties (see Section 5 of CC BY 4.0).
- **Modification / Adaptation Notice**: The Lean 4 files in `Papers/arxiv_2606_28610/` and `Papers/arxiv_2606_28610.lean`, together with `README.md`, constitute an AI-generated formalization adapted from the source preprint `arXiv:2606.28610`.
- **Non-Endorsement Notice**: No endorsement of this formalization by the original authors is implied.
