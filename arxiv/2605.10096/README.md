# Randomly Shifted Steinhaus Longimeters and Buffon Discrepancy (`arXiv:2605.10096`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Samuel Korsky's paper *Randomly Shifted Steinhaus Longimeters and Buffon Discrepancy* (`arXiv:2605.10096`).

## Source & Attribution

- **Title**: *Randomly Shifted Steinhaus Longimeters and Buffon Discrepancy*
- **Author(s)**: Samuel Korsky
- **Copyright**: Copyright © 2026 Samuel Korsky (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.10096 (`arXiv:2605.10096v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, intermediate constructions, and all five compiled results (`lem:angular`, `lem:endpoint`, `lem:length`, `prop:random`, `thm:main`) in `Buffon_Discrepancy.tex` (`arXiv:2605.10096`) are formalized strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no imported megatheorems or conjecture hypotheses.

- **Ambient planar geometry & lines**: Planar regions are represented as `ConvexBody (EuclideanSpace ℝ (Fin 2))` with nonempty interior, and Buffon discrepancy `buffonDiscrepancy` takes the essential supremum over `OrientedLine (EuclideanSpace ℝ (Fin 2))` equipped with the rigid-motion-invariant kinematic measure `OrientedLine.kinematicMeasure` (whose carrier and measure are invariant under orientation reversal, matching unoriented planar line space).
- **Random shifts**: Independent uniform shifts on `[0, 1)` are modeled by the product probability measure `uniformShiftMeasure n` of `n` copies of `TauCeti.Probability.uniformMeasure 0 1` (under which `[0, 1)` carries full probability `1`).

## Module Map

| Module | Source correspondence | Main declarations |
| :--- | :--- | :--- |
| [`Papers/arxiv_2605_10096.lean`](Papers/arxiv_2605_10096/) | Full paper re-export | Imports all seven submodules below |
| [`Defs.lean`](Papers/arxiv_2605_10096/Defs.lean) | Sections 1–2 | `IsFiniteSegmentUnion`, `buffonDiscrepancy`, `dirVec`, `shiftedLineFamily`, `steinhausSet`, `projMin`, `projMax`, `intersectionCount`, `endpointErrorTerm`, `totalEndpointError`, `uniformShiftMeasure` |
| [`AngularQuadrature.lean`](Papers/arxiv_2605_10096/AngularQuadrature.lean) | Section 3 (`lem:angular`) | `angular_quadrature`, `angular_quadrature_chord_scaled` |
| [`EndpointError.lean`](Papers/arxiv_2605_10096/EndpointError.lean) | Section 4 (`lem:endpoint`) | `uniform_endpoint_error_event`, `uniform_endpoint_error`, `uniform_endpoint_error_sSup` |
| [`LengthConcentration.lean`](Papers/arxiv_2605_10096/LengthConcentration.lean) | Section 2 (length additivity), Section 5 (`lem:length`) | `steinhausSet_isFiniteSegmentUnion`, `hausdorffMeasure_real_steinhausSet_eq_sum`, `sliceLength`, `integral_sliceLength`, `sliceLength_concaveOn`, `length_concentration_event`, `length_concentration` |
| [`KinematicGeneric.lean`](Papers/arxiv_2605_10096/KinematicGeneric.lean) | Sections 1 & 6 (kinematic null sets and generic chords) | `kinematicMeasure_dir_eq_zero`, `kinematicMeasure_hit_singleton_eq_zero`, `hausdorffMeasure_real_line_inter_convexBody_le_diam`, `IsFiniteSegmentUnion.ae_discrepancy_le_buffonDiscrepancy`, `nonSupportingShifts`, `ae_generic_line_discrepancy` |
| [`DiscrepancyBound.lean`](Papers/arxiv_2605_10096/DiscrepancyBound.lean) | Section 6 (`prop:random`) | `random_steinhaus_discrepancy_and_length`, `random_steinhaus_discrepancy_and_length_exists` |
| [`MainTheorem.lean`](Papers/arxiv_2605_10096/MainTheorem.lean) | Section 1 (`thm:main`), Section 7 | `buffon_discrepancy_upper_bound` |

## Formalization Notes

See [Formalization Notes](#formalization-notes) (`None.`).

None. All compiled mathematical definitions, lemmas, propositions, and theorems in `Buffon_Discrepancy.tex` (`arXiv:2605.10096`) hold as stated under the paper's standing assumptions.
