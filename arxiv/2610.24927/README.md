# Metric Preservation Under Approximate Algebraic Laws

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Author**: Daksh Pandey
- **Source**: `arXiv:2610.24927v1` (`main.tex`, October 2026)
- **Umbrella module**: `Papers.arxiv_2610_24927` (`Papers/arxiv_2610_24927.lean`)
- **Axioms**: standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`); zero additional axioms, open conjectures, or `sorry`s.

## Formalization Notes

- In Section 2 (`Papers.arxiv_2610_24927.FreeRealization`) and Section 3 (`Papers.arxiv_2610_24927.PreservationGeometry`), `QuantPresentation.pathDist`, `FreeRealization`, and the simultaneous preservation criterion do not require $\mathrm{diam}(X) \le 1$ on the input generator space $X$ (cost-one term edges already bound the output realization's diameter by $1$), so those declarations are stated at natural `[PseudoMetricSpace X]` generality. In Section 5 (`Papers.arxiv_2610_24927.DistanceTruncation`, `dist_freeAvgEta_eq_min` and its corollaries), the hypothesis `Metric.diam (Set.univ : Set X) ≤ 1` matching the paper's convention is retained explicitly.
- In Section 2, `IsAdmissibleRealization` pairs `[BoundedSpace M]` with `Metric.diam (Set.univ : Set M) ≤ 1` so that Mathlib's `Metric.diam` never defaults on an unbounded space (`ENNReal.toReal ⊤ = 0`).
- No mathematical discrepancies were encountered in `arXiv:2610.24927v1`.

## Source & Attribution

- **Title**: *Metric preservation under approximate algebraic laws*
- **Author(s)**: Daksh Pandey
- **Copyright**: Copyright © 2026 Daksh Pandey (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.24927 (`arXiv:2610.24927`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all formalizable mathematical content of Sections 2–6 of the paper (Sections 1 and 7 are introductory and concluding prose). All metric algebras, free realizations, quotient and completion constructions, Kuratowski embeddings into $\ell^\infty(X)$, closed convex hulls, metric tripods, and asymptotic estimates are constructed directly on canonical Mathlib, `TauCeti`, and `PaperLib` types (`FirstOrder.Language`, `MetricSpace`, `BoundedSpace`, `Metric.diam`, `SeparationQuotient`, `UniformSpace.Completion`, `lp`, `closedConvexHull`, `Asymptotics.IsBigO`, and `MetricTripod`). All paper-specific declarations live in `namespace Papers.arxiv_2610_24927`.

## Section-to-Module Mapping

| Paper Section & Results | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2: Definition 2.1 (Admissible realization), Theorem 2.2 (Maximal compatible pseudometric), Theorem 2.3 (Free complete realization), Corollary 2.4 (Exact semantic distances) | `Papers.arxiv_2610_24927.FreeRealization` | `WeightedSignature`, `IsWeightedAlgebra`, `QuantLaw`, `GroundConstraint`, `QuantPresentation`, `IsAdmissibleRealization`, `TermContext`, `TermPath`, `QuantPresentation.pathDist`, `TermSpace`, `QuantPresentation.le_pathDist_of_compatible`, `TermQuot`, `FreeRealization`, `freeEta`, `freeLift`, `existsUnique_nonexpansive_hom`, `QuantPresentation.pathDist_eq_sSup_admissible`, `freeRealization_attains_semantic_distances` |
| Section 3: Proposition 3.1 (Simultaneous preservation criterion), Proposition 3.2 (Concavity and monotonicity), Theorem 3.3 (Geometry of preservation budgets), Theorem 3.4 (Continuity of free distances), Example 3.5 (Single ground constraint), Proposition 3.6 (Fixed-resolution finite-fragment principle) | `Papers.arxiv_2610_24927.PreservationGeometry` | `ProtectedBound`, `PreservesBounds`, `exists_admissible_preserving_iff_pathDist`, `exists_admissible_isometry_iff_pathDist`, `ParamPresentation`, `ParamPath`, `ParamPresentation.paramPathDist`, `ParamPresentation.paramPathDist_mono`, `ParamPresentation.concaveOn_paramPathDist`, `ParamPresentation.feasibleBudgets`, `ParamPresentation.feasibleBudgets_eq_inter_halfspaces`, `ParamPresentation.isClosed_feasibleBudgets`, `ParamPresentation.convex_feasibleBudgets`, `ParamPresentation.mem_feasibleBudgets_of_le`, `ParamPresentation.not_mem_feasibleBudgets_iff_exists_path_lt`, `ConvexProdCarrier.semantic_convexity`, `ParamPresentation.continuousOn_paramPathDist`, `ParamPresentation.abs_paramPathDist_sub_le`, `TwoPtUnit`, `oneGroundParamPres_paramPathDist_eq_min`, `exists_admissible_preserving_of_finite_fragments` |
| Section 4: Lemma 4.1 (Forced division of distance), Proposition 4.2 (Associative strict contractions), Theorem 4.3 (Associativity obstruction) | `Papers.arxiv_2610_24927.AssociativityObstruction` | `IsWeightedAvgOp`, `eAssocDefect`, `assocDefect`, `dist_left_weightedAvg_eq`, `dist_right_weightedAvg_eq`, `subsingleton_of_idem_assoc_contractive`, `associativity_obstruction_bounds`, `normedConvexAvg`, `assocDefect_normedConvexAvg_eq`, `UnitMetricTripod`, `tripodMidpoint`, `assocDefect_tripodMidpoint_eq_two_mul`, `HalfMetricTripod` |
| Section 5: Theorem 5.1 (Exact generator-distance truncation), Corollary 5.2 (Exact preservation thresholds), Corollary 5.3 (Protected generator distances), Example 5.4 (Midpoint weights) | `Papers.arxiv_2610_24927.DistanceTruncation` | `AvgLang`, `avgPresentation`, `FreeAvg`, `freeAvgEta`, `TruncatedSpace`, `truncatedKuratowski`, `TruncatedKuratowskiHull`, `dist_freeAvgEta_eq_min`, `subsingleton_freeAvg_zero`, `injective_freeAvgEta_of_pos`, `isometry_freeAvgEta_iff`, `exists_admissible_avg_preserving_iff`, `MidpointTwoPt.dist_freeAvgEta_midpointTwoPt`, `unitInterval_truncation_witness` |
| Section 6.1–6.2: Proposition 6.1 (Diameter obstruction with two defects), Remark 6.2 (Two-parameter frontier) | `Papers.arxiv_2610_24927.AssociativityObstruction` | `robust_dist_left_le`, `robust_dist_right_le`, `boundedSpace_of_two_defects`, `robust_diam_le`, `robust_diam_le_normalized`, `two_parameter_frontier_half`, `constHalfOp`, `assocDefect_constHalfOp` |
| Section 6.3: Theorem 6.3 (Non-Lipschitz boundary dependence), Remark 6.4 (Finite paths and limiting identification) | `Papers.arxiv_2610_24927.LadderInstability` | `LadderGen`, `LadderSpace`, `ladderPresentation`, `ladderPathDist`, `ladderDistFun`, `ladderPathDist_eq_sInf`, `continuousMin_le_ladderPathDist`, `ladderPathDist_le_continuousMin_add`, `abs_ladderPathDist_sub_le`, `isBigO_ladderDist_sub`, `continuousWithinAt_ladderDistFun_zero`, `tendsto_ladderDistFun_div_atTop`, `not_exists_lipschitzOnWith_ladderDistFun_Icc`, `ladder_zero_every_path_cost_pos`, `ladderFinitePresentation`, `ladderFinitePresentation_pathDist_zero` |
