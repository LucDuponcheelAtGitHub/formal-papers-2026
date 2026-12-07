# Lean 4 Formalization of *A Proof of the Chen--Raspaud Conjecture* (`arXiv:2608.15257`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

A complete Lean 4 formalization of Qi Wu and Yong Lu, *A Proof of the Chen--Raspaud Conjecture* (`arXiv:2608.15257`), carried out entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on canonical `Mathlib` and `PaperLib` graph-theoretic and Hamming-distance carriers.

## Formalization Notes

Source: Qi Wu and Yong Lu, *A Proof of the Chen--Raspaud Conjecture* (`arXiv:2608.15257`, `A_Proof_of_the_Chen__Raspaud_Conjecture.tex`).

None.

## Source & Attribution

- **Title**: *A Proof of the Chen--Raspaud Conjecture*
- **Author(s)**: Qi Wu, Yong Lu
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2608.15257 (`arXiv:2608.15257v1`); arXiv math.CO (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Self-contained literature prerequisites**: Results quoted without proof in the paper—Klostermeyer--Zhang's path-extension criterion (`lem:thread`), Choi's structural reductions and star/triangular replacements (`lem:structure`, `lem:star`, `lem:triangle`), and Denley's odd-girth formula for `KG(2k + 1, k)`—are fully proved in Lean 4 under standard Lean axioms.
- **Canonical carriers**: Results are stated directly on `SimpleGraph`, `SimpleGraph.kneserGraph`, `SimpleGraph.eoddGirth` / `SimpleGraph.oddGirth`, `SimpleGraph.egirth` / `SimpleGraph.girth`, `SimpleGraph.maxAverageDegree`, `SimpleGraph.IsTopologicallyPlanar`, and `hammingDist`.
- **Totalized `ℕ`-valued girth/odd-girth guards**: Because `SimpleGraph.girth` and `SimpleGraph.oddGirth` evaluate to `0` on acyclic and bipartite graphs respectively, main statements are provided primarily via `ℕ∞`-valued `eoddGirth` and `egirth` together with equivalent disjunctive forms (`G.IsBipartite ∨ 2 * k + 1 ≤ G.oddGirth` and `G.IsAcyclic ∨ 4 * k + 2 ≤ G.girth`).
- **Expository remarks**: Section 1 historical background (`k = 2, 3, 4` prior cases and the vertex-transitive fractional chromatic number formula via Erdős--Ko--Rado) and comparative planar odd-girth remarks following Corollary 5.1 are background context rather than paper claims.

## Source-to-Lean Result Map

| Source item | Description | Lean declaration(s) | Module |
|:--- |:--- |:--- |:--- |
| Section 1 (`(a:b)`-coloring) | Homomorphism to `KG(a, b)` iff valid `b`-subset coloring | `nonempty_hom_kneserGraph_iff` | `Threads.lean` |
| Section 1 (Denley's formula) | `og(KG(2k + 1, k)) = 2k + 1` (`1 ≤ k`) | `eoddGirth_kneserGraph_two_mul_add_one`, `oddGirth_kneserGraph_two_mul_add_one` | `LocalDischarging.lean` |
| Section 1 (Greedy `k = 1` case) | `mad(G) < 3` implies `3`-colorable / `(3 : 1)`-colorable | `colorable_three_of_maxAverageDegree_lt_three`, `nonempty_hom_kneserGraph_three_one_of_maxAverageDegree_lt_three` | `LocalDischarging.lean` |
| Section 1 (`KG(5,2) ↛ KG(9,4)`) | Odd-girth monotonicity under homomorphisms & nonexistence of `KG(5, 2) →g KG(9, 4)` | `hom_eoddGirth_le`, `hom_oddGirth_le`, `isEmpty_hom_kneserGraph_five_two_nine_four` | `Threads.lean`, `LocalDischarging.lean` |
| `conj:CR`, `thm:main` | Chen--Raspaud theorem (`2 ≤ k`, extended & `oddGirth` forms) | `nonempty_hom_kneserGraph_of_eoddGirth_of_maxAverageDegree_lt`, `chen_raspaud_theorem`, `chen_raspaud_theorem_of_oddGirth` | `MainTheorem.lean` |
| `eq:compatible`, `lem:thread` | `t`-compatibility & Klostermeyer--Zhang path criterion | `IsThreadCompatible`, `isThreadCompatible_of_two_mul_le`, `pathGraph_hom_kneserGraph_iff_isThreadCompatible`, `walk_isPath_exists_kneserGraph_coloring_iff_isThreadCompatible` | `Threads.lean` |
| Section 2 (`G_k`, `G_0`) | Four-stage minimal counterexample & degree-one / component pruning | `threePlusCount`, `IsCRCounterexample`, `IsFourStageOptimalCounterexample`, `exists_choi_minimal_counterexample`, `nonempty_hom_kneserGraph_of_threePlusCount_lt` | `MinimalCounterexample.lean` |
| `lem:structure` | No `2k`-thread and no pendent cycle in `G_0` | `choi_structural_reduction` | `MinimalCounterexample.lean` |
| Section 2 (Potential $\rho$) | Potential $\rho_k(H) = (2k + 1)\|V\| - 2k\|E\|$ vs `mad < 2 + 1/k` | `graphPotential`, `maxAverageDegree_lt_iff_forall_induce_graphPotential_pos`, `maxAverageDegree_lt_iff_forall_subgraph_one_le_graphPotential` | `GraphPotential.lean` |
| `lem:star` | Choi's star replacement | `choi_star_replacement`, `nonempty_hom_kneserGraph_induce_compl_removedVerts_of_star` | `ReplacementPotential.lean` |
| `lem:triangle` | Choi's triangular replacement | `choi_triangular_replacement` | `ReplacementPotential.lean` |
| `lem:triangle-star`, `eq:triangle-star-diff` | Triangle--star replacement extension & core bookkeeping | `graphPotential_core_sub_restored_eq`, `triangle_star_replacement`, `nonempty_hom_kneserGraph_induce_compl_removedVerts_of_triangle_star` | `CoreBookkeeping.lean`, `ReplacementPotential.lean` |
| `eq:quotaform`, `eq:distancebound`, `eq:pairoverlap` | Thread-target set quotas & Hamming-distance bridges | `threadTarget`, `isThreadCompatible_iff_le_card_inter_threadTarget`, `isThreadCompatible_add_iff_hammingDist_threadTarget_le`, `isThreadCompatible_add_iff_quota_pairOverlap` | `QuotaTheorem.lean` |
| `eq:charge`, `eq:deficient`, `eq:totalquota`, `J` | Discharging charge, deficient lists & constraint graph | `vertexFinalCharge`, `IsDeficientThreadList`, `vertexFinalCharge_lt_iff_isDeficientThreadList`, `isDeficientThreadList_iff_totalQuota`, `quotaConstraintGraph`, `quotaConstraintGraph_empty_or_star_or_triangle` | `LocalDischarging.lean` |
| `lem:hamming` | Common point for Hamming balls under total-demand bound | `exists_hammingDist_add_le_of_sum_le`, `exists_hammingDist_add_le`, `exists_hammingDist_add_le_of_card_eq` | `HammingBalls.lean` |
| `lem:paircover` | Weighted pair-cover cardinality inequality | `pairCover_weighted_card_bound`, `pairCover_weighted_sub_card_bound` | `PairCover.lean` |
| `thm:quota` | Constant-weight quota theorem | `exists_subset_card_eq_le_card_inter` | `QuotaTheorem.lean` |
| `cor:local` | No `3⁺`-vertex of `G_0` has a deficient thread list | `not_isDeficientThreadList_of_choi_minimal` | `MainTheorem.lean` |
| Section 5 (`sec:discharging`) | Charge conservation & average-degree lower bound | `sum_degrees_eq_discharging_sum`, `two_add_inv_le_averageDegree_of_no_deficient`, `two_add_inv_le_maxAverageDegree_of_no_deficient` | `LocalDischarging.lean` |
| `cor:planar` | Planar girth corollary (`4k + 2 ≤ girth`) | `nonempty_hom_kneserGraph_of_isTopologicallyPlanar_of_le_egirth`, `chen_raspaud_planar_corollary`, `chen_raspaud_planar_corollary_of_girth` | `MainTheorem.lean` |
| Domain & sharpness witnesses | Positive witnesses (`C_{2k+1}`, `C_{4k+2}`) and sharpness (`C_{2k-1}`, `K_4`) | `chen_raspaud_nonbipartite_witness_cycleGraph`, `chen_raspaud_planar_witness_cycleGraph`, `chen_raspaud_eoddGirth_sharpness_cycleGraph`, `chen_raspaud_planar_girth_sharpness_completeGraph_fin_four` | `MainTheorem.lean` |

## Module Inventory

1. `Papers/arxiv_2608_15257.lean` — Root umbrella importing all 14 modules below.
2. `Papers/arxiv_2608_15257/HammingBalls.lean` — Boolean indicator bridges and Lemma 3.1 (`lem:hamming`).
3. `Papers/arxiv_2608_15257/PairCover.lean` — Graphs without disjoint edges and Lemma 3.2 (`lem:paircover`).
4. `Papers/arxiv_2608_15257/Threads.lean` — Kneser `(a:b)`-colorings, odd-girth homomorphism monotonicity, and `lem:thread`.
5. `Papers/arxiv_2608_15257/GraphPotential.lean` — Potential $\rho_k$, `mad` equivalence, threads, strong threads, and pendent cycles.
6. `Papers/arxiv_2608_15257/ThreadExtensions.lean` — Extensions of threads to strong maximal threads and uniqueness along degree-two chains.
7. `Papers/arxiv_2608_15257/IncidentThreads.lean` — Incident strong maximal threads, star-deletion bookkeeping, and degree-two double counting.
8. `Papers/arxiv_2608_15257/QuotaTheorem.lean` — Thread-target quota bridges and Theorem 4.1 (`thm:quota`).
9. `Papers/arxiv_2608_15257/MinimalCounterexample.lean` — Choi's four-stage minimal counterexample, pruning, and `lem:structure`.
10. `Papers/arxiv_2608_15257/Replacements.lean` — General replacement graph `replacementGraph` (including repeated far ends) and link geometry.
11. `Papers/arxiv_2608_15257/CorePruning.lean` — Edgeless deletion and degree-`≤ 1` fresh-vertex core pruning.
12. `Papers/arxiv_2608_15257/CoreBookkeeping.lean` — Edgeless-core potential lower bound and `\eqref{eq:triangle-star-diff}`.
13. `Papers/arxiv_2608_15257/ReplacementPotential.lean` — Star, triangular, and triangle--star replacements (`lem:star`, `lem:triangle`, `lem:triangle-star`).
14. `Papers/arxiv_2608_15257/LocalDischarging.lean` — Deficient lists, quota gluing, global discharging, Denley's formula, and `k = 1` greedy case.
15. `Papers/arxiv_2608_15257/MainTheorem.lean` — Local reducibility (`cor:local`), Chen--Raspaud theorem (`thm:main`), planar corollary (`cor:planar`), and sharpness witnesses.
