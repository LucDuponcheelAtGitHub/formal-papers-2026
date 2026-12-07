# North-East Lattice Paths with Few Collinear Vertices (`arXiv:2607.02832v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Samuel Korsky, *North-East Lattice Paths with Few Collinear Vertices* (`arXiv:2607.02832v1`).

## Formalization Notes

- **Paper**: Samuel Korsky, *North-East Lattice Paths with Few Collinear Vertices*, `arXiv:2607.02832v1` (`https://arxiv.org/abs/2607.02832`).

None.

## Source & Attribution

- **Title**: *North-East Lattice Paths with Few Collinear Vertices*
- **Author(s)**: Samuel Korsky
- **Copyright**: Copyright © 2026 Samuel Korsky (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.02832 (`arXiv:2607.02832v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, lemma, and theorem in the compiled source `Gerver.tex` (`arXiv:2607.02832v1`) is formalized and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms. The formalization reuses `Mathlib` affine geometry, finite uniform probability spaces (`uniformOn`, `Measure.pi`, `iIndepFun`), and asymptotics, together with `PaperLib.NumberTheory.Farey.Neighbors` (`Rat.fareyFinset`, `Rat.IsConsecutiveFarey`, `Rat.AreFareyNeighbors`, `Rat.mediant`).

## Module Map

| Module | Source Coverage | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2607_02832.lean` | Umbrella export | Re-exports all seven modules |
| [`Defs.lean`](Papers/arxiv_2607_02832/Defs.lean) | §§1, 3, 4, 5.1 | `NorthEastPath`, `AvoidsCollinear`, `intervalDensity`, `centralDensityRange`, `maxNoCollinearMoves` (`A(k)`), `ofDiagWalk`, `lShapePath` |
| [`Encoding.lean`](Papers/arxiv_2607_02832/Encoding.lean) | §3 | `affineCoordEquiv`, `diagCoordEquiv`, `slopeSeq`, `card_filter_slopeSeq_le`, `le_seqRange_of_card_fiber_le` |
| [`FareyApprox.lean`](Papers/arxiv_2607_02832/FareyApprox.lean) | §4 | `exists_coprime_farey_mediant_approx`, `exists_coprime_farey_mediant_approx_int` |
| [`UpperBound.lean`](Papers/arxiv_2607_02832/UpperBound.lean) | §4 | `exists_proper_subinterval_density_increment`, `intervalDensity_mem_centralDensityRange_of_gt`, `isGreatest_maxNoCollinearMoves`, `eventually_log_maxNoCollinearMoves_le`, `exists_isLittleO_log_maxNoCollinearMoves_le` |
| [`DyadicProcess.lean`](Papers/arxiv_2607_02832/DyadicProcess.lean) | §§5.1–5.3 | `dyadicMeasure`, `iIndepFun_dyadicVar`, `rawHeight`, `roundedHeight`, `globalDiagWalk`, `realizedPath`, `exists_dyadicIndex_subset_Ico`, `prob_roundedHeight_gap_eq_le` |
| [`DyadicMoment.lean`](Papers/arxiv_2607_02832/DyadicMoment.lean) | §5.4 | `levelCount`, `expect_tsum_choose_levelCount_le`, `exists_const_expect_tsum_choose_levelCount_le` |
| [`LowerBound.lean`](Papers/arxiv_2607_02832/LowerBound.lean) | §5.5 | `exists_dir_card_le_levelCount_of_collinear`, `prob_exists_levelCount_ge_le`, `prob_exists_nonvertical_levelCount_ge_le`, `exists_dyadicSample_avoidsCollinear`, `totalPathLen_le_maxNoCollinearMoves`, `exists_pos_eventually_le_log_maxNoCollinearMoves` |
