# Sharper Zarankiewicz and Diagonal Bipartite Ramsey Bounds (`arXiv:2609.32937`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Dhruv Mubayi's preprint *"Sharper Zarankiewicz and Diagonal Bipartite Ramsey Bounds"* (`arXiv:2609.32937`, 2026-09-26).

## Formalization Notes

Compiled source reviewed: `bipartite_ramsey.tex` (lines `1–2099`, ending at `\end{document}`), *Sharper Zarankiewicz and Diagonal Bipartite Ramsey Bounds* by Dhruv Mubayi (`arXiv:2609.32937`, 2026-09-26).

None.

## Source & Attribution

- **Title**: *Sharper Zarankiewicz and Diagonal Bipartite Ramsey Bounds*
- **Author(s)**: Dhruv Mubayi
- **Copyright**: Copyright © 2026 Dhruv Mubayi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.32937 (`arXiv:2609.32937v1`, 2026-09-26); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Verification

Every compiled mathematical definition, lemma, theorem, and corollary in `bipartite_ramsey.tex` (lines `1–2099`, stopping strictly at `\end{document}`) is formalized completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` placeholders and zero additional axioms. Trailing post-`\end{document}` text (lines `2100–2397`) lies outside the compiled document and is excluded. Historical literature bounds cited for context in Section 1 are background references rather than results proved in the paper, while the diagonal Kővári–Sós–Turán comparison is also verified directly in `MainResults.lean`.

## Main Theorems

All headline declarations live in `namespace Papers.arxiv_2609_32937`:

- **Dense Zarankiewicz theorem**: `isContained_completeBipartiteGraph_of_card_edgeFinset_ge_half` (and `isContained_completeBipartiteGraph_of_card_edgeFinset_ge_half_nat`, `isContained_completeBipartiteGraph_of_card_edgeFinset_ge_half_fin`, `isContained_completeBipartiteGraph_of_two_mul_card_bipEdges_ge`) — for `t ≥ 1` and `N ≥ 2 ^ (t + 81)`, any bipartite subgraph `G ≤ completeBipartiteGraph L R` on parts of size `N` with at least `N ^ 2 / 2` edges contains `K_{t, t}`.
- **Zarankiewicz upper bound (`Section 1`)**: `zarankiewicz_lt_half_sq` and `two_mul_zarankiewicz_lt_sq` — `SimpleGraph.zarankiewicz N N t t < N ^ 2 / 2` for `t ≥ 1` and `N ≥ 2 ^ (t + 81)`, contrasted with `zarankiewicz_diag_kst_le`.
- **Diagonal bipartite Ramsey bound**: `bipartiteRamseyNumber_diag_le` (and `isEdgeRamsey₂_completeBipartiteGraph_two_pow`) — `bipartiteRamseyNumber t t ≤ 2 ^ (t + 81)` for every `t ≥ 1`.
- **Fixed-density biclique bound (`Section 1`, `Section 6.2`)**: `isContained_completeBipartiteGraph_of_fixed_density` — for `t ≥ 1`, `0 < ρ < 1`, and `N ≥ 2 ^ 41 * (ρ * (1 - ρ)) ^ (-20) * ρ ^ (-t)`, a balanced bipartite graph of density `ρ` on parts of size `N` contains `K_{t, t}`.
- **Biclique potential criterion**: `isContained_completeBipartiteGraph_of_potential_gt` — `potentialThreshold k < potential k G → K_{k, k} ⊑ G` for every `k ≥ 1`.
- **One-step density theorem**: `one_step_expected_reduction`, `one_step_expected_gt_threshold`, and `exists_adj_potential_residualLink_gt`.
- **Joint non-vacuity witnesses**: `exists_half_density_graph_witness` (split graph at density `1 / 2`) and `exists_one_step_witness` (inner-product graph over `Fin (2 ^ 82 + 81) → ZMod 2` at `k = 2 ^ 82`) confirm simultaneous satisfiability of the main theorem and one-step theorem hypotheses on concrete finite graphs.

## Section-to-Module Mapping

| Source Section / Labels | Module | Key Declarations |
|:--- |:--- |:--- |
| Definitions (`\label{sec:ideas}`, `b(s, t)`) | [Defs.lean](Papers/arxiv_2609_32937/Defs.lean) | `harmonicMean`, `bipEdges`, `bipDensity`, `fullLink`, `residualLink`, `uncorrectedPotential`, `potential`, `edgeExpectation`, `potentialThreshold`, `bipartiteRamseyNumber` |
| Appendix A, Section 2.3, Section 6 scalar bounds | [ScalarInequalities.lean](Papers/arxiv_2609_32937/ScalarInequalities.lean) | `sum_mul_log_le_log_sum`, `avg_log_le_log_avg`, `psi`, `sq_sub_div_two_mul_le_psi`, `exp_sum_inv_sq_lt_two`, `rpow_sub_rpow_le`, `twenty_mul_log_one_sub_ge`, `small_deletion_bound`, `error_coeff_bound` |
| Section 3 | [FullLinkInequality.lean](Papers/arxiv_2609_32937/FullLinkInequality.lean) | `logGain`, `commonNeighborsCount`, `weightedCommonNeighbors`, `leftIrregularity`, `rightIrregularity`, `commonIrregularity`, `leftIrregularity_add_rightIrregularity_add_commonIrregularity_le_logGain`, `edgeExpectation_log_harmonicMean_mul_rpow_ge` |
| Section 4 part 1 | [Deletion.lean](Papers/arxiv_2609_32937/Deletion.lean) | `card_bipEdgesBetween_fullLink_eq_add_residual`, `fullLinkDensity_eq_pivot`, `residualLinkDensity_le_fullLinkDensity`, `harmonicMean_mul_fullLinkDensity_rpow_le`, `harmonicMean_mul_fullLinkDensity_pow_le` |
| Section 2.4 & Section 4 part 2 | [CoarseCriterion.lean](Papers/arxiv_2609_32937/CoarseCriterion.lean) | `uncorrectedPotential_le_edgeExpectation_fullLink`, `uncorrectedPotential_sub_two_le_edgeExpectation_residualLink`, `isContained_completeBipartiteGraph_of_uncorrectedPotential_gt` |
| Section 5 | [LinkStability.lean](Papers/arxiv_2609_32937/LinkStability.lean) | `leftDegreeSqError`, `rightDegreeSqError`, `fourCycleError`, `fourCycleError_le`, `linkEdgeError`, `sum_linkEdgeError_sq_le`, `sum_bipEdges_linkEdgeError_le`, `edgeExpectation_fullLinkDensity_sub_nonneg`, `edgeExpectation_fullLinkDensity_sub_le`, `edgeExpectation_fullLinkDensity_sub_sq_le` |
| Section 6.1–6.2, Section 1 fixed-density bound | [OneStep.lean](Papers/arxiv_2609_32937/OneStep.lean) | `log_potential_residualLink_add_ge`, `one_step_expected_reduction`, `exists_adj_potential_residualLink_gt`, `isContained_completeBipartiteGraph_of_potential_gt`, `isContained_completeBipartiteGraph_of_fixed_density` |
| Section 1 & Section 6.3 | [MainResults.lean](Papers/arxiv_2609_32937/MainResults.lean) | `sum_powersetCard_card_bipEdgesBetween`, `isContained_completeBipartiteGraph_of_card_edgeFinset_ge_half`, `zarankiewicz_lt_half_sq`, `zarankiewicz_diag_kst_le`, `bipartiteRamseyNumber_diag_le`, `exists_half_density_graph_witness`, `exists_one_step_witness` |
