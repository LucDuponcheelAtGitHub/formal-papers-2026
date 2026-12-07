# Challenging Benchmarks for Diagrammatic Equivalence of Circuits in TPTP and SMT-LIB

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical foundations, first-order encodings, and benchmark-generation correctness results from Sections 2–4 of *Challenging Benchmarks for Diagrammatic Equivalence of Circuits in TPTP and SMT-LIB* (`arXiv:2608.27087v1`) by Julie Cailler, Noé Delorme, and Sophie Tourret.

All formal declarations live inside `namespace Papers.arxiv_2608_27087` and are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Scope

* **Formalized (Sections 2–4):** Typed circuit syntax $\mathbf{Circ}_\Sigma$, the ten coherence laws of Figure 2, the induced Mathlib `CategoryTheory.SymmetricCategory` structure on circuit equivalence classes, permutation circuit semantics (PCE) and simplified permutation circuits (SPCE, Figure 3), Coxeter completeness and decidability of both SPCE and PCE, full faithfulness of $\mathbf{Perm} \hookrightarrow \mathbf{Circ}_\varnothing$, provable incompleteness of left-to-right oriented `(inter)` (Section 3.2.2 Remark), Example 1 inconsistency of unguarded `(seqid)`, exact properness analysis of `(inter)`, guarded first-order encodings `Enc1` (Figure 4) and `Enc2` (Figure 5) with equational/semantic soundness, completeness, and consistency via canonical quotient-with-error models, SPCE rectangular ASCII grid cut-tree invariance, subgrid rewrite soundness, and all concrete circuit examples from Figures 6–7, 9, 10, and 11–12.
* **Out of mathematical scope:** Section 5 empirical solver benchmarks (`cvc5`/`Vampire` Grid'5000 runtimes and Cactus/scatter plots) and external Python/TPTP/SMT-LIB benchmark-script artifacts on Zenodo contain no mathematical claims to formalize.

## Module Overview & Paper Correspondence

| Paper Reference (`main.tex`) | Lean Module | Key Declarations |
| --- | --- | --- |
| Sec. 2.1 (`main.tex:141–291`), Fig. 2, Problem 1 | [Circuits.lean](Papers/arxiv_2608_27087/Circuits.lean) | `CircuitSignature`, `emptySignature`, `taggedSignature`, `cliffordSignature`, `Circ`, `TotalCirc`, `CircEquiv`, `CircEquiv.nat_right`, `CircEquiv.sym_hexagon_left`, `CircEquiv.sym_hexagon_right`, `CircQuot`, `CircObj`, `instSymmetricCategoryCircObj` |
| Sec. 2.1 (`main.tex:150`), Sec. 2.2 (`main.tex:294–406`), Fig. 3 | [PermutationCircuits.lean](Papers/arxiv_2608_27087/PermutationCircuits.lean) | `blockSwap`, `parEquiv`, `pceEquiv`, `pcePerm`, `pce_dom_eq_cod`, `pcePerm_of_circEquiv`, `not_seq_comm`, `not_par_comm`, `Perm`, `instIsEmptyPermZero`, `PermEquiv`, `PermEquiv.swap_id`, `PermEquiv.seqid_left`, `PermEquiv.seqid_right`, `PermEquiv.exists_word` |
| Sec. 2.2 Problems 2–3 (`main.tex:306–339`), Sec. 3.2.2 Remark (`main.tex:654–661`) | [PermutationCompleteness.lean](Papers/arxiv_2608_27087/PermutationCompleteness.lean) | `CoxEquiv`, `CoxEquiv.iff_wordPerm_eq`, `spce_complete`, `spce_surjective`, `instDecidablePermEquiv`, `pce_complete`, `pce_surjective`, `permEquiv_iff_circEquiv_toCirc`, `instDecidablePceEquiv`, `PermL2R`, `braidLen3_mono_of_permL2R`, `not_permL2R_complete` |
| Sec. 3.1–3.2.1 (`main.tex:415–584`), Example 1 (`main.tex:464–467`), Fig. 4 | [Encodings.lean](Papers/arxiv_2608_27087/Encodings.lean) | `EncTerm`, `EncTerm.properEquivTotalCirc`, `EncTerm.unguarded_seqid_inconsistent`, `EncTerm.inter_proper_lhs_to_rhs`, `EncTerm.inter_proper_rhs_not_implies_lhs`, `EncTerm.inter_proper_rhs_to_lhs_of_guard`, `Enc1Equiv`, `Enc1Equiv.proper_iff`, `Enc1Model`, `canonicalEnc1Model`, `enc1Equiv_iff_circEquiv`, `enc1Model_sound_and_complete`, `enc1_consistent`, `enc1_pce_sound_and_complete` |
| Sec. 3.2.2 (`main.tex:585–653`), Fig. 5 | [SimplifiedEncoding.lean](Papers/arxiv_2608_27087/SimplifiedEncoding.lean) | `SpceTerm`, `SpceTerm.properEquivSigmaPerm`, `Enc2Equiv`, `Enc2Equiv.proper_iff`, `Enc2Model`, `canonicalEnc2Model`, `enc2Equiv_iff_permEquiv`, `enc2Model_sound_and_complete`, `enc2_spce_perm_sound_and_complete`, `enc2_consistent` |
| Sec. 4 (`main.tex:682–978`), Figs. 6–7, 9, 10, 11–12 | [Generators.lean](Papers/arxiv_2608_27087/Generators.lean) | `SpceCell`, `SpceCut`, `SpceCut.toPerm_eq_gridTrace`, `spceCut_translation_invariant`, `spce_subgrid_rewrites_sound`, `fig7_spce_equiv`, `fig9_pce_patterns_equiv`, `fig10_pce_equiv`, `pce_id_decomp_equiv`, `pce_id_decomp_example`, `fig12_ce_equiv`, `clifford_nondegenerate_witness` |
| Package umbrella | [../arxiv_2608_27087.lean](Papers/arxiv_2608_27087/) | Public re-export of all six submodules |

## Source & Attribution

- **Title:** *Challenging Benchmarks for Diagrammatic Equivalence of Circuits in TPTP and SMT-LIB*
- **Author(s):** Julie Cailler, Noé Delorme, Sophie Tourret
- **Copyright:** Copyright © 2026 Julie Cailler, Noé Delorme, Sophie Tourret (retained under CC BY 4.0).
- **Source:** https://arxiv.org/abs/2608.27087 (`arXiv:2608.27087`)
- **Source Paper License:** Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Formalization License:** Apache License 2.0 (`Apache-2.0`)
- **Disclaimer of Warranties:** Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice:** AI-generated mathematical formalization adapted from the source preprint; no endorsement by or affiliation with the original authors or copyright holders is implied.
