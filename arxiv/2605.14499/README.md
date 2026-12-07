# Hitting Axis-Parallel Segments with Weighted Points

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Hitting Axis-Parallel Segments with Weighted Points* by Rajiv Raman, Siddhartha Sarkar, and Jatin Yadav (`arXiv:2605.14499`).

All definitions, lemmas, theorems, corollaries, and appendices (Sections 1–6 and Appendices A–D) in `main.tex` are formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_2605_14499`.

## Source & Attribution

- **Title**: *Hitting Axis-Parallel Segments with Weighted Points*
- **Author(s)**: Rajiv Raman, Siddhartha Sarkar, Jatin Yadav
- **Copyright**: Copyright © 2026 Rajiv Raman, Siddhartha Sarkar, Jatin Yadav (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.14499 (`arXiv:2605.14499v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Result Mapping

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2605_14499.*`) | Module |
| :--- | :--- | :--- |
| Lemma 2.1 (`main.tex:362`) | `phase1_prob_selected` | `Rounding.lean` |
| Lemma 2.2 (`main.tex:374`) | `phase1_hits_all_horizontal`, `phase1_prob_hits_horizontal` | `Rounding.lean` |
| Lemma 2.3 (`main.tex:395`) | `phase1_expected_cost_eq_lp` | `Rounding.lean` |
| Lemma 2.4 (`main.tex:429`) | `runMass_bounds_of_indep` | `StochasticDom.lean` |
| Lemma 2.5 & Appendix A (`main.tex:462, 1219`) | `stochastic_sum_dominance` | `StochasticDom.lean` |
| Theorem 1.1 (`main.tex:152, 491`) | `weighted_axis_parallel_approx` | `Rounding.lean` |
| Lemma 2.6 (`main.tex:535`) | `unweighted_condExp_blockCost_le` | `Unweighted.lean` |
| Lemma 2.7 (vertical-line repair lemma, `main.tex:577`) | `unweighted_line_phase2_expected_cost_le` | `Unweighted.lean` |
| Theorem 1.2 (`main.tex:164, 609`) | `unweighted_axis_parallel_approx` | `Unweighted.lean` |
| Theorem 1.5 (`main.tex:206, 637`) | `horSeg_vertLine_weighted_approx` | `Rounding.lean` |
| Theorem 3.1 & Theorem 1.4 (`main.tex:195, 711`) | `gapInstance_lpOpt_eq_eight`, `gapInstance_opt_eq_ten`, `gapInstance_integrality_gap`, `exists_integrality_gap_ge_five_fourths` | `IntegralityGap.lean` |
| Lemma 4.1 (`main.tex:768`) | `d_orient_heavy_block_prob_le` | `Directions.lean` |
| Eq. (1) & Theorem 1.3 (`main.tex:182, 816, 821`) | `d_orient_master_approx`, `d_orient_weighted_approx` | `Directions.lean` |
| Corollary 4.2 (`main.tex:829`) | `union_of_segments_weighted_approx` | `Directions.lean` |
| Definition 5.1 (`k`-restricted family, `main.tex:852`) | `IsKRestricted`, `ValidKRestricted` | `KRestrictedExchange.lean`, `KRestrictedPTAS.lean` |
| Lemma 5.2 (`main.tex:887`) | `exchangeGraph_local_exchange`, `exchangeGraph_hereditary_separator`, `exchange_graph_exists` | `KRestrictedExchange.lean` |
| Theorem 1.8 (`main.tex:244, 928`) | `localSearch_approx_of_isKRestricted`, `kRestrictedHittingSetProblem_PTAS` | `KRestrictedLocalSearch.lean`, `KRestrictedPTAS.lean` |
| Theorem 1.6 (`main.tex:220, 942`) | `horSegVertLine_lReduction`, `horSegVertLine_ptas_implies_max2SAT3_ptas` | `APXHardness.lean` |
| Appendix B tightness & Eq. (2) (`main.tex:1255, 1303`) | `gridTightnessInstance_opt_and_lpOpt`, `gridTightnessInstance_phase2_bounds`, `gridTightnessInstance_phase2_tendsto` | `UnweightedTightness.lean` |
| Appendix C derandomization theorem (`main.tex:1308, 1363`) | `deterministic_weighted_axis_parallel_approx`, `deterministic_unweighted_axis_parallel_approx`, `deterministic_d_orient_weighted_approx` | `Derandomization.lean` |
| Appendix D `L`-reduction definition (`main.tex:1378`) | `LReductionDef` (1:1 recall of `Cslib.Complexity.LReduction`) | `ThreeSlopeLineCover.lean` |
| Theorem 1.7 & Appendix D (`main.tex:234, 1375, 1386`) | `special3SC_to_3SLC_lReduction`, `discrete3SlopeLineCover_ptas_implies_special3SC_ptas` | `ThreeSlopeLineCover.lean` |

## Module Structure

- `Papers/arxiv_2605_14499.lean` — package entrypoint re-exporting all 19 submodules.
- `Papers/arxiv_2605_14499/Defs.lean` — geometric carriers (`HorSeg`, `VertSeg`, `VertLine`, `AxisParallelInstance`, `HorSegVertLineInstance`), natural LP relaxations, shifted-lattice line rounding, and exact 1D interval stabbing bounds.
- `Papers/arxiv_2605_14499/StochasticDom.lean` — product unit-uniform probability space, stochastic sum dominance (reusing `CslibFrontier.Probability.StochasticDomination.Basic`), exponential tail bounds, and unselected run mass bounds.
- `Papers/arxiv_2605_14499/Rounding.lean` — two-phase randomized rounding for weighted axis-parallel segments (`1 + 2/e`) and horizontal segments + vertical lines (`1 + 1/e`).
- `Papers/arxiv_2605_14499/Unweighted.lean` — refined unweighted repair-cost analysis achieving `1 + 1/(e - 1)`.
- `Papers/arxiv_2605_14499/UnweightedTightness.lean` — `k^2 × k^2` grid family proving asymptotic tightness `1/(e - 1)` for Phase II.
- `Papers/arxiv_2605_14499/IntegralityGap.lean` — 16-point / 22-segment instance with `LP = 8` and `OPT = 10`, establishing integrality gap `5/4`.
- `Papers/arxiv_2605_14499/DirGeometry.lean` & `Papers/arxiv_2605_14499/Directions.lean` — `d`-orientation geometry (`Dir2D`, `DirSeg`, `DOrientInstance`), `(ln d + ln ln d + 7)`-approximation, and `UnionSegInstance` corollary (`h * (ln d + ln ln d + 7)`).
- `Papers/arxiv_2605_14499/Derandomization.lean` — conditional-expectation derandomization over finitely many breakpoint cells on `[0, 1)`.
- `Papers/arxiv_2605_14499/GridPlanar.lean`, `PlanarSeparatorCore.lean`, & `PlanarSeparator.lean` — self-contained proof of grid Wagner-planarity (`gridGraph_isWagnerPlanar`) and the weighted Lipton–Tarjan planar separator theorem (`exists_weighted_planar_separator`, building on `PaperLib.Combinatorics.StructuralDecomposition.*` planar-map and Wagner-planarity API).
- `Papers/arxiv_2605_14499/KRestrictedExchange.lean`, `KRestrictedLocalSearch.lean`, & `KRestrictedPTAS.lean` — `k`-restricted consecutive-pair exchange graph, hereditary `3/4`-balanced separator via grid-minor planarization, Mustafa–Ray local-search analysis, and polynomial-time local-search `Cslib.Complexity.NPOptimizationProblem.PTAS`.
- `Papers/arxiv_2605_14499/APXHardnessDefs.lean` & `APXHardness.lean` — discrete `NPOptimizationProblem` carriers for `Max-2SAT(3)` and horizontal-segment / vertical-line hitting set, plus polynomial-time `LReduction`.
- `Papers/arxiv_2605_14499/ThreeSlopeLineCover.lean` — discrete `NPOptimizationProblem` carriers for `Special-3SC` and Discrete 3-Slope Line Cover, plus exact-optimum polynomial-time `LReduction`.
- `Papers/arxiv_2605_14499/Witnesses.lean` — unconditional non-degenerate joint non-vacuity witnesses (`card ≥ 2`, non-uniform positive weights, genuine intersections, `K₄` cubic graph, 3-clause `Max-2SAT(3)` instance, and 3×3 weighted grid graph) for all custom instance carriers.

## Upstream Reuse

- **Mathlib**: measure theory and Lebesgue integration (`MeasureTheory`, `ProbabilityTheory`), finite combinatorics (`SimpleGraph`, `Finset`), real analysis (`Real.exp`, `Real.log`, `Real.sqrt`, `Filter.Tendsto`), and polynomials.
- **CslibFrontier**: stochastic dominance (`CslibFrontier.Probability.StochasticDomination.Basic`), `NPOptimizationProblem`, `PTAS`, `LReduction` (`CslibFrontier.Computability.Complexity.{Classes.ApproximationSchemes,Reduction.LinearApproximation}`), and multi-tape Turing-machine polynomial-time certificates (`CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.*`).
- **PaperLib**: planar rotation systems, Euler formula, chord splitting, and Wagner planarity (`PaperLib.Combinatorics.StructuralDecomposition.{PlanarMap,PlanarRotation,ThomassenPlanarMap,NearTriangulation,WagnerEdgeSurgery,PlanarTwoSum}`).
