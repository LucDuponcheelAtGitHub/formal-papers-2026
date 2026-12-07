# Another proof that the two color bipartite Ramsey number is $O(2^t)$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yury Person, *Another proof that the two color bipartite Ramsey number is $O(2^t)$* (`arXiv:2609.40288`).

## Scope

Every definition, combinatorial invariant, lemma, theorem, and corollary in `bipRamsey_new.tex` is formalized unconditionally in `namespace Papers.arxiv_2609_40288` using only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), stated on canonical `SimpleGraph` bipartite carriers (`completeBipartiteGraph`, subgraph containment `⊑`, `SimpleGraph.bipartiteRamsey`, and `SimpleGraph.zarankiewicz`).

## Module Overview

- `Papers/arxiv_2609_40288.lean` — Top-level entry point re-exporting all modules below.
- `Papers/arxiv_2609_40288/Defs.lean` — Positive part `posPart`, logarithmic target step function `gStep` ($g_b(r) = 1 + \lceil 3 \log_b r \rceil$), bipartite common neighborhoods (`commonNeighborsLeft`, `commonNeighborsRight`), edge density `bipartiteEdgeDensity`, biclique containment `HasBiclique` and equivalence with `completeBipartiteGraph (Fin t) (Fin t) ⊑ G`, Section 3 `BookCoreInvariant` (and its step/completion lemmas), and asymmetric/multi-color bipartite Ramsey numbers (`asymBipartiteRamsey`, `multiBipartiteRamsey`) proved equal to `SimpleGraph.bipartiteRamsey` at $q = 2$.
- `Papers/arxiv_2609_40288/AuxiliaryLemmas.lean` — Section 2 Lemma 2.1 (`commonNeighborsLeft_avg_ge`, `commonNeighborsRight_avg_ge`, `sum_choose_degree_inr_le_of_not_hasBiclique`, `sum_choose_degree_inl_le_of_not_hasBiclique`, and the Zarankiewicz remark `card_edgeFinset_le_kst_rect`), Lemma 2.2 (`integral_posPart_one_sub_le`, `avg_posPart_one_sub_le`, `scaledDegreeVar`, `avg_scaledDegreeVar_pow_le`), and Section 4 counting helpers (`choose_div_choose_le_div_pow`, `exists_high_commonNeighborsRight_card_ge`, `bipartiteEdgeDensity_le_inducedBipartite_filter_right`).
- `Papers/arxiv_2609_40288/RecursiveEstimates.lean` — Analytic and numerical inequalities for Lemma 4.1 (`b_mul_cube_le_pow_gStep`, `gStep_le_two_add_three_logb_two`, `n1_ge_56_mul_b_mul_cube`, `terminal_common_neighbors_gt`, `separation_lt_of_gStep_ge_57`, `lossLog`, `lossBoundJ`, `lossAuxF`, `lambda_lt_lossBoundJ`, `lossBoundJ_succ_le`, `lossBoundJ_57_lt`, `sum_lossBoundJ_lt`, `sixty_two_mul_prod_gt_56`, `spine_factor_ge`, `inherited_degree_ge`, `one_step_loss_ge_of_sub`).
- `Papers/arxiv_2609_40288/InitializationEstimates.lean` — Analytic and numerical inequalities for the initialization of Theorem 1.1 (`small_target_common_neighbors_gt`, `initW`, `initB`, `init_gStep_le_div_three`, `target_ge_4096_of_gStep_ge_57`, `init_gStep_div_lt_one_div_hundred`, `init_delta_lt`, `init_high_count_ge`, `init_alpha_ge`, `init_beta_gt_63`, `init_H_rough`, `init_inherited_density_ge`, `init_small_s_common_neighbors_gt`, `init_large_s_alpha_gt_62`).
- `Papers/arxiv_2609_40288/RecursiveCore.lean` — Section 4 Lemma 4.1 (`recursive_density_terminal`, `recursive_density_step`, `recursive_density_bound`, `recursive_density_bound_of_ge`).
- `Papers/arxiv_2609_40288/DensityBound.lean` — Theorem 1.1 (`density_bound`, `density_bound_hasBiclique`), Corollary 1.2 (`bipartiteRamsey_le_128_mul_two_pow`, `multiBipartiteRamsey_two_le`), Corollary 5.1 (`exists_monochromatic_biclique_of_card_ge`, `multiBipartiteRamsey_le`), Corollary 5.2 (`zarankiewicz_lt`, `zarankiewicz_diag_lt`), and non-vacuity witnesses (`nonvacuous_density_bound`, `nonvacuous_recursive_density_bound`).

## Main Result Correspondence

| Paper Result | Lean Declaration (`Papers.arxiv_2609_40288`) |
|---|---|
| Theorem 1.1 (Density bound) | `density_bound`, `density_bound_hasBiclique` |
| Corollary 1.2 ($b_2(t) \le 128 \cdot 2^t$) | `bipartiteRamsey_le_128_mul_two_pow`, `multiBipartiteRamsey_two_le` |
| Lemma 2.1 (Common-neighbor averaging) | `commonNeighborsLeft_avg_ge`, `sum_choose_degree_inr_le_of_not_hasBiclique` (+ interchanged) |
| Lemma 2.2 (Lower-tail moment estimate) | `integral_posPart_one_sub_le`, `avg_posPart_one_sub_le`, `avg_scaledDegreeVar_pow_le` |
| Section 3 Invariant `\eqref{eq:invariant}` | `BookCoreInvariant`, `BookCoreInvariant.hasBiclique_of_residual`, `BookCoreInvariant.step` |
| Lemma 4.1 (Recursive density statement) | `recursive_density_bound` |
| Corollary 5.1 (More than two colors) | `multiBipartiteRamsey_le`, `exists_monochromatic_biclique_of_card_ge` |
| Corollary 5.2 (Zarankiewicz bound) | `zarankiewicz_lt`, `zarankiewicz_diag_lt` |

## Source & Attribution

- **Title**: *Another proof that the two color bipartite Ramsey number is $O(2^t)$*
- **Author(s)**: Yury Person
- **Copyright**: Copyright © 2026 Yury Person (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.40288 (`arXiv:2609.40288v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
