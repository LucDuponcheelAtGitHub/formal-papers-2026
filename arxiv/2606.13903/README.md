# Degree-Four Vector-Coordinate SoS Cannot Detect the MUB Upper Bound (`arXiv:2606.13903`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Degree-Four Vector-Coordinate SoS Cannot Detect the MUB Upper Bound*
- **Author(s)**: Shreyhaan Sarkar
- **Copyright**: Copyright © 2026 Shreyhaan Sarkar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.13903 (`arXiv:2606.13903v1`); arXiv math.CO (2026-06-11)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all formal definitions, lemmas, theorems, corollaries, and concrete remark witnesses of `mub_degree4_sos_lower_bound_arxiv_final.tex` (Sections 1–10). Every result is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms.

All paper-specific declarations live inside `namespace Papers.arxiv_2606_13903`.

## Section-to-Module Map

| Source section | Lean module | Main declarations |
|:--- |:--- |:--- |
| Sec. 1–3 (Introduction, Randomstrasse101 encoding, vector-coordinate MUB systems & classical equivalence) | [`VectorSystem.lean`](Papers/arxiv_2606_13903/VectorSystem.lean) | `CoordIdx`, `IsMUBSystem`, `quarticMUBEqSet`, `lmiMatrixPoly`, `isMUBSystem_iff_eval_quarticMUBEqSet`, `isMUBSystem_iff_eval_lmi_posSemidef`, `totalDegree_quarticCrossPoly_eq_four` |
| Sec. 4 (Degree-four pseudoexpectations, complexification & refutations) | [`PseudoExpectation.lean`](Papers/arxiv_2606_13903/PseudoExpectation.lean) | `IsDegreeFourPseudoExpectation`, `SatisfiesDegreeFourEq`, `SatisfiesDegreeFourLMI`, `HasDegreeFourEqRefutation`, `HasDegreeFourMixedRefutation`, `not_hasDegreeFourEqRefutation_of_pseudoExpectation`, `not_hasDegreeFourMixedRefutation_of_pseudoExpectation`, `satisfiesDegreeFourEq_of_totalDegree_four` |
| Sec. 5 (Haar pseudoexpectation, second moments & phase invariance) | [`HaarMoments.lean`](Papers/arxiv_2606_13903/HaarMoments.lean) | `unitaryProdMeasure`, `haarPseudoExpectation`, `haarExpectation_normSqInnerPoly`, `haarPseudoExpectation_satisfies_quarticMUBEqSet`, `integral_phaseRotate_eq`, `integral_circle_zpow` |
| Sec. 6 (`thm:affine-multiplier`: Affine Haar multiplier bound) | [`AffineMultiplier.lean`](Papers/arxiv_2606_13903/AffineMultiplier.lean) | `eq_affine_decomp`, `haarExpectation_normSq_affine`, `haarExpectationℂ_conj_mul_inner_mul_affine`, `affine_haar_multiplier_bound`, `affine_haar_multiplier_l2_bound` |
| Sec. 8 (`thm:projector-bound`: Centered projector Gram SoS refutation) | [`ProjectorSeparation.lean`](Papers/arxiv_2606_13903/ProjectorSeparation.lean) | `centeredProjector`, `finrank_tracelessHermSubmodule`, `mubCenteredGramCoords`, `centeredGramEqSet`, `projector_degree4_sos_refutation`, `card_le_add_one_of_isMUBSystem` |
| Sec. 5, 7, 8 (`cor:separation`), 9 (Main lower bounds, `d = 6, m = 7`, MUB witness) | [`LowerBounds.lean`](Papers/arxiv_2606_13903/LowerBounds.lean) | `quartic_mub_no_degree4_refutation`, `lmi_mub_no_degree4_refutation`, `formulation_separation`, `quartic_mub_no_degree4_refutation_six_seven`, `lmi_mub_no_degree4_refutation_six_seven`, `mubWitnessTwoTwo` |
| Sec. 10 (Scope and limitations; formulation-dependence discussion) | [`ProjectorSeparation.lean`](Papers/arxiv_2606_13903/ProjectorSeparation.lean), [`LowerBounds.lean`](Papers/arxiv_2606_13903/LowerBounds.lean) | Narrative comparison summarized formally via `formulation_separation` (`¬ HasDegreeFourEqRefutation (quarticMUBEqSet m d)`, `¬ HasDegreeFourMixedRefutation (sameBasisEqSet m d) (lmiFamily m d)`, `HasDegreeFourEqRefutation (centeredGramEqSet m d)`) |
| Umbrella export | [`../arxiv-2606.13903.lean`](Papers/arxiv_2606_13903/) | Public re-export of all submodules |
