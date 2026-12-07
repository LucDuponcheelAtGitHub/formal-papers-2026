# Closure Operators on Semilattice-Ordered Semigroups and Spectrality of Induced Operations

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Damian Siejwa, *Closure operators on semilattice-ordered semigroups and
spectrality of induced operations* (`arXiv:2607.25674v2`).

## Source & Attribution

- **Title**: *Closure operators on semilattice-ordered semigroups and spectrality of induced operations*
- **Author(s)**: Damian Siejwa
- **Copyright**: Copyright © 2026 Damian Siejwa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.25674 (`arXiv:2607.25674v2`); arXiv math.RA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, lemma, proposition, theorem, corollary, remark, and example in `arXiv:2607.25674v2`
is formalized in full generality and proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`s and zero auxiliary axioms. In particular,
Lawson's theorem that every compact Hausdorff semitopological semilattice is a topological
semilattice (cited in Proposition 4.15 from Gierz et al., *Continuous Lattices and Domains*,
Theorem VII-4.8) is proved from first principles in
`PaperLib/Topology/Algebra/CompactSemilattice.lean`.

## Formalization Notes

None.

## Module Structure

| Module | Paper Section | Contents |
| :--- | :--- | :--- |
| `Papers.arxiv_2607_25674.Defs` | Section 2 | `IsSemilatticeOrderedSemigroup`, `IsAlgebraicClosure`, `IsMultiplicativeClosure`, `IsOrderCompatibleClosure`, patch-topology preliminaries, Finocchiaro's ultrafilter criterion, `HullKernel S`, `ClosedSpace c`, `inducedOp`, `rightTrans`, `leftTrans`, `FinitelyGeneratedClosed` |
| `Papers.arxiv_2607_25674.SpectralClosure` | Section 3 | Quasi-compactness of subbasic opens (Lemma 3.1), spectrality and retrocompactness of `ClosedSpace c` iff `c` is algebraic (Theorem 3.2), and non-algebraic/non-spectral unit interval counterexample (Example 3.3) |
| `Papers.arxiv_2607_25674.InducedOperations` | Section 4.1 | Preimage structure and associativity (Prop. 4.2), joint spectrality criterion (Prop. 4.3), counterexample on `(ℤ, +, max)` (Example 4.4), translation spectrality criteria (Prop. 4.5, Cor. 4.6), `X_fin` criterion and 4-way TFAE (Prop. 4.8, Cor. 4.9), WQO criteria and Hoare preorder WQO (Props. 4.11, 4.13, Cor. 4.14), and semilattice separate-to-joint spectrality (Prop. 4.15) |
| `Papers.arxiv_2607_25674.IdentityClosure` | Section 4.2 | Finite decomposition property equivalence for `cl = id` (Def. 4.16, Thm. 4.17), nonzero ideals of Dedekind domains with exact decomposition counts (Example 4.18), noncommutative modals `ℕ × L` (Example 4.19), and factor-set characterizations (Prop. 4.20, Cors. 4.21, 4.22) |
| `Papers.arxiv_2607_25674.SemigroupClosures` | Section 5.0–5.2 | Downward, finite-join, and radical closures, Remark 5.1, order-compatibility iff closed sets are downsets (Prop. 5.2), downward-join closure `A^dj` (Props. 5.3, 5.4), Calude power joins `x^{(n)}` and join-radical closure `√[∨] A` (Props. 5.5, 5.6, Lemma 5.7, Prop. 5.8, Example 5.9) |
| `Papers.arxiv_2607_25674.JoinBiIdeals` | Section 5.3 | Join-bi-ideals and join-bi-ideal closure `ℬ(A)` (Def. 5.10, Props. 5.11–5.14), distributive lattices (Example 5.15), and three-element non-multiplicativity counterexample (Example 5.16) |
| `Papers.arxiv_2607_25674.Applications` | Section 6 | Spectral inclusions `X_ℬ ↪ X_dj ↪ X_{√[∨]}` (Prop. 6.1), joint spectrality under WQO (Prop. 6.2), and construction + principal-ideal classification of `CounterexampleS = Z ⊕ E` (Example 6.3) |
| `Papers.arxiv_2607_25674.TranslationCounterexample` | Section 6 | Spectrality of all left and right translations on `X_dj(CounterexampleS)` and non-spectrality of `⋆_dj` (Example 6.3) |
| `Papers.arxiv_2607_25674` | Umbrella | Re-exports all eight paper modules |

## Correspondence Table of Main Results

| Source Item | Lean Declaration |
| :--- | :--- |
| Lemma 2.3 | `Papers.arxiv_2607_25674.spectrality_implies_continuity_in_the_patch_topology` |
| Theorem 2.4 | `Papers.arxiv_2607_25674.spectral_space_with_patch_top_is_compact` |
| Lemma 2.6 | `Papers.arxiv_2607_25674.closed_in_patch_and_stable_under_specialization_is_closed` |
| Theorem 2.8 | `Papers.arxiv_2607_25674.ultrafilter_criterion` |
| Lemma 3.1 | `Papers.arxiv_2607_25674.quasi_compactness_of_subbasic_opens` |
| Theorem 3.2 | `Papers.arxiv_2607_25674.construction_of_spectral_space` |
| Example 3.3 | `Papers.arxiv_2607_25674.not_spectralSpace_closedSpace_unitIntervalSupClosure` |
| Proposition 4.2 | `Papers.arxiv_2607_25674.the_form_of_the_inverse_image_of_closed_subbasic_set`, `Papers.arxiv_2607_25674.the_inverse_image_of_subbasic_closed_set_open_in_patch_topology`, `Papers.arxiv_2607_25674.semigroupClosedSpaceOfMultiplicative` |
| Proposition 4.3 | `Papers.arxiv_2607_25674.criterion_for_joint_spectrality` |
| Example 4.4 | `Papers.arxiv_2607_25674.not_isSpectralMap_inducedMap_intAddMax` |
| Proposition 4.5 | `Papers.arxiv_2607_25674.criterion_for_separate_spectrality`, `Papers.arxiv_2607_25674.criterion_for_left_translation_spectrality` |
| Corollary 4.6 | `Papers.arxiv_2607_25674.spectrality_of_star_implies_spectrality_of_all_translations` |
| Proposition 4.8 | `Papers.arxiv_2607_25674.spectrality_of_star_in_terms_of_finitely_generated_subsets` |
| Corollary 4.9 | `Papers.arxiv_2607_25674.equivalent_conditions_on_spectrality` |
| Proposition 4.11 | `Papers.arxiv_2607_25674.well_quasi_order_implies_spectrality` |
| Proposition 4.13 | `Papers.arxiv_2607_25674.wellQuasiOrderedLE_finitelyGeneratedClosed` |
| Corollary 4.14 | `Papers.arxiv_2607_25674.isSpectralMap_inducedMap_of_orderCompatible_wellQuasiOrdered` |
| Proposition 4.15 | `Papers.arxiv_2607_25674.separate_spectrality_implies_joint_for_semilattices` |
| Theorem 4.17 | `Papers.arxiv_2607_25674.spectrality_is_equivalent_to_finite_decomposition_property` |
| Example 4.18 | `Papers.arxiv_2607_25674.card_decompSet_nonzeroIdeal`, `Papers.arxiv_2607_25674.isSpectralMap_inducedMap_nonzeroIdeal` |
| Example 4.19 | `Papers.arxiv_2607_25674.card_decompSet_natModal`, `Papers.arxiv_2607_25674.isSpectralMap_inducedMap_natModal_iff_finite` |
| Proposition 4.20 | `Papers.arxiv_2607_25674.isSpectralMap_translation_id_iff_finite_fac` |
| Corollary 4.21 | `Papers.arxiv_2607_25674.isSpectralMap_inducedMap_id_tfae` |
| Corollary 4.22 | `Papers.arxiv_2607_25674.isSpectralMap_id_iff_rightTrans_univ_of_comm`, `Papers.arxiv_2607_25674.isSpectralMap_id_iff_rightTrans_univ_of_isLeftCancelMul`, `Papers.arxiv_2607_25674.isSpectralMap_id_iff_leftTrans_univ_of_isRightCancelMul` |
| Proposition 5.2 | `Papers.arxiv_2607_25674.order_compatibility_is_equivalent_to_all_closed_subsets_being_down_sets` |
| Proposition 5.3 | `Papers.arxiv_2607_25674.equivalent_form_of_downward_join_closure` |
| Proposition 5.4 | `Papers.arxiv_2607_25674.downward_join_closure_is_algebraic` |
| Proposition 5.5 | `Papers.arxiv_2607_25674.power_proposition` |
| Proposition 5.6 | `Papers.arxiv_2607_25674.product_of_powers` |
| Lemma 5.7 | `Papers.arxiv_2607_25674.join_radical_doesnt_change_downsets` |
| Proposition 5.8 | `Papers.arxiv_2607_25674.join_radical_closure_is_algebraic` |
| Example 5.9 | `Papers.arxiv_2607_25674.join_radical_closure_is_not_multiplicative` |
| Definition 5.10 | `Papers.arxiv_2607_25674.IsJoinBiIdeal` |
| Proposition 5.11 | `Papers.arxiv_2607_25674.isJoinBiIdeal_sInter`, `Papers.arxiv_2607_25674.isJoinBiIdeal_iInter` |
| Proposition 5.12 | `Papers.arxiv_2607_25674.join_radical_is_contained_in_bi_ideal` |
| Proposition 5.13 | `Papers.arxiv_2607_25674.joinRadical_absorption` |
| Proposition 5.14 | `Papers.arxiv_2607_25674.join_bi_ideal_closure_is_algebraic` |
| Example 5.15 | `Papers.arxiv_2607_25674.isSpectralMap_inducedMap_distribLattice` |
| Example 5.16 | `Papers.arxiv_2607_25674.join_bi_ideal_closure_is_not_multiplicative` |
| Proposition 6.1 | `Papers.arxiv_2607_25674.closedSubspaceSet_joinBiIdeal_subset_dj_subset_joinRadical`, `Papers.arxiv_2607_25674.isSpectralMap_joinBiIdealToDjInclusion`, `Papers.arxiv_2607_25674.isSpectralMap_djToJoinRadicalInclusion` |
| Proposition 6.2 | `Papers.arxiv_2607_25674.isSpectralMap_dj_and_joinBiIdeal_of_wellQuasiOrderedLE` |
| Example 6.3 | `Papers.arxiv_2607_25674.separate_spectrality_does_not_imply_joint` |
