# Formalization of *Scott topologies on meet-continuous domains* (`arXiv:2609.21274v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record minor typographical misprints noticed in the compiled LaTeX source `Scott_topologies_on_meet_continuous_domains.tex` (`arXiv:2609.21274v1`). None of these affect the mathematical validity of the paper's statements or proofs, and all statements are formalized in `Papers.arxiv_2609_21274` using the intended notation.

1. **Notation symbol typo $B_{A,v}, B_{A,p}, B_{P,b}$ for $D_{A,v}, D_{A,p}, D_{P,b}$ (`Scott_topologies_on_meet_continuous_domains.tex`, lines 286 and 406)**:
   - Equation `\label{eq:upper-bound-sets}` (line 259) defines the common-upper-bound section $D_{A,x} = \mathord{\downarrow}(\mathord{\uparrow}x \cap A)$, and Lemma `\label{lem:upper-bound-sections}` (line 281) refers to $D_{A,x}$.
   - In the proof of Lemma `\label{lem:upper-bound-sections}` (line 286) and in Example `\label{ex:Ldcpo-not-strong}` (line 406), the text writes $B_{A,v}$, $B_{A,p}$, and $B_{P,b}$ instead of $D_{A,v}$, $D_{A,p}$, and $D_{P,b}$.
   - In `Papers/arxiv_2609_21274/UpperBoundsAndSobriety.lean`, the common-upper-bound section is uniformly denoted `upperBoundSection A x` ($D_{A,x}$).

2. **Spelling typo `"acsending"` (`Scott_topologies_on_meet_continuous_domains.tex`, line 446)**:
   - In the statement of Lemma `\label{lem:semilattice-isolation}` (line 446), `"ascending"` is misspelled as `"acsending"`.
   - Formalized cleanly in `Papers/arxiv_2609_21274/SemilatticeExtraction.lean` (`semilattice_isolation`).

## Source & Attribution

- **Title**: *Scott topologies on meet-continuous domains*
- **Author(s)**: Xiaoquan Xu
- **Copyright**: Copyright © 2026 Xiaoquan Xu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.21274 (`arXiv:2609.21274v1`); arXiv math.LO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint (`Scott_topologies_on_meet_continuous_domains.tex`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

Every result in `Papers.arxiv_2609_21274` is formalized unconditionally in Lean 4. In particular, Proposition 2.4, cited from the companion work of Xu and Ji (`arXiv:2609.19612v1`), is proved directly and unconditionally in `Papers.arxiv_2609_21274.CompleteLatticeInput` using the meet-semilattice extraction lemmas from Section 6 (`Papers.arxiv_2609_21274.SemilatticeExtraction`), Zorn maximal ideals, join translation, and the countable Scott test-family product criterion (`PaperLib.Order.Domain.MeetContinuous`).

The two open problems stated in Section 1 (`\label{quest:mc-dcpo-product}` and `\label{quest:mc-dcpo-sober}`) remain open in the paper and are formalized as explicit `Prop` definitions (`ScottProductQuestion` and `ScottSobrietyQuestion`) rather than assumptions of the proved theorems.

## Module Structure & Source Correspondence

- **`Papers/arxiv_2609_21274.lean`**: Top-level entry module re-exporting all six formalization modules.
- **`Papers/arxiv_2609_21274/Basic.lean`**:
  - Section 1 open questions: `ScottProductQuestion`, `ScottSobrietyQuestion`
  - Section 2 cofinal chains & meet-continuity: `upperBounds_eq_of_cofinal`, `isLUB_iff_of_cofinal`, `cofinal_chain_of_countable_directed`, `strictly_ascending_cofinal_seq_of_no_top`, `isMeetContinuous_iff_isLUB_inf_image`, `isMeetContinuous_iff_inf_directedSup`
  - Reusable sub-dcpo and Scott-subspace bridges for Scott-closed and Scott-open subsets (`isDirectedComplete_of_isClosed_scott`, `scott_eq_induced_of_isClosed`, `isDirectedComplete_of_isOpen_scott`, `scott_eq_induced_of_isOpen`, `quasiSober_of_scott_isClosed`)
- **`Papers/arxiv_2609_21274/SemilatticeExtraction.lean`**:
  - Section 6 meet-semilattice extraction: `semilattice_isolation`, `semilattice_puncture`
- **`Papers/arxiv_2609_21274/CompleteLatticeInput.lean`**:
  - Section 2 complete-lattice input (`\label{prop:lattice-input}` (1)–(3)): `completeLattice_exists_countable_completeScottTestFamily`, `scott_prod_eq_of_countable_test_families`, `completeLattice_quasiSober`
- **`Papers/arxiv_2609_21274/LocalTestsAndBottom.lean`**:
  - Section 3 $L$-dcpos and local test families: `isDirectedComplete_Iic`, `scott_Iic_eq_induced`, `isMeetContinuous_iff_forall_Iic`, `countable_local_test_union`, `ldcpo_exists_countable_completeScottTestFamily`, `ldcpo_prod_scott`, `ldcpo_finite_product_scott`
  - Section 4 adjoining a bottom element and bounded completeness: `isDirectedComplete_withBot`, `isOpen_scott_withBot_iff`, `isMeetContinuous_withBot_iff`, `quasiSober_withBot_iff`, `isLDcpo_withBot_of_nonempty_Iic`, `bottom_free_local_product_scott`, `bounded_complete_finite_product_scott`, `bounded_complete_quasiSober`
- **`Papers/arxiv_2609_21274/UpperBoundsAndSobriety.lean`**:
  - Section 5 common upper bounds and sobriety: `upperBoundSection`, `commonUpperIn`, `upperBoundSections_iff_isClosed_commonUpperIn`, `quasiSober_iff_upperBoundSections_of_scott_sq`, `quasiSober_iff_sequential_upperBound_of_scott_sq`, `LawsonXuPt`, `instIsAlgebraicPreorderLawsonXuPt`, `not_isClosed_upperBoundSection_lawsonXuPt_b`, `isAlgebraicPreorder_withBot_lawsonXuPt`, `isLDcpo_withBot_lawsonXuPt` (`\label{ex:Ldcpo-not-strong}` & Figure 1), `conditional_sobriety_of_strongDSpace`, `conditional_sobriety_of_hasPropertyR`, `conditional_sobriety_of_wellFiltered_coherent`, `conditional_sobriety_of_upperSemicompact` (`\label{cor:conditional-sobriety}` (1)–(4)), `sober_of_finite_upperBound_generators`
- **`Papers/arxiv_2609_21274/ArbitraryProducts.lean`**:
  - Section 7 arbitrary products and least elements: `minimalComponentBot`, `minimal_component_decomposition`, `finite_support_product_scott`, `arbitrary_L_dcpo_product_scott_necessity`, `arbitrary_L_dcpo_product_scott_iff`, `arbitrary_power_scott_iff`, `TwoAntichain`
