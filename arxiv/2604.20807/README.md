# Formal Primal-Dual Algorithm Analysis (`arXiv:2604.20807`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

A complete Lean 4 (`v4.36.0`) formalization of all definitions, algorithms, lemmas, and theorems
presented in *Formal Primal-Dual Algorithm Analysis* (`arXiv:2604.20807`), proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and
zero external axioms.

## Source & Attribution

- **Title**: *Formal Primal-Dual Algorithm Analysis*
- **Author(s)**: Mohammad Abdulaziz, Thomas Ammer
- **Copyright**: Copyright © 2026 Mohammad Abdulaziz and Thomas Ammer (`\Copyright{Mohammad Abdulaziz and Thomas Ammer}`)
- **Source**: https://arxiv.org/abs/2604.20807 (`arXiv:2604.20807v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Architecture

Following the paper's matrix-LP primal-dual architecture, weak duality and complementary slackness
are established at the matrix level (reusing
`CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearProgramming`), then translated to finite
graphs (`SimpleGraph V`) via vertex-edge incidence matrices and matching indicator vectors.

All stated algorithms, lemmas, and theorems in `main.tex` are formalized:

| Source item (`main.tex`) | Lean declaration(s) (`Papers.arxiv_2604_20807`) | Notes |
| :--- | :--- | :--- |
| Section 1 LP weak duality & CS (`main.tex:567-570`) | `weak_duality_max`, `approx_complementary_slackness_eq`, `approx_complementary_slackness_optimality`, `complementary_slackness_optimality_max` | Matrix LP core delegating to `CslibFrontier` |
| Lemma 1 — Weight-Maximality (`lem:maxwbpmatchcrit`, `main.tex:653-655`) | `isMaxWeightMatching_of_feasible_potential` | General real weights, proved via incidence matrix LP |
| Algorithm 1 — `NaiveMaxWeightMatching` (`algo:naive`, `main.tex:668-685`) | `naiveInitPotential`, `naiveEps`, `NaiveStep`, `NaiveTerminatesWith`, `naiveStep`, `naiveIter` | Uses non-zero Hall witnesses per `main.tex:662` |
| Lemma 2 — Primal-dual adjustment (`lemma:pdadjustment`, `main.tex:688-693`) | `pdaUpdate`, `pda_adjustment` | Preserves feasibility and exact potential sum change |
| Lemma 3 — Correctness & termination of Algorithm 1 (`lemma:naivecorr`, `main.tex:699-702`) | `naive_partial_correctness`, `naive_terminates_acc`, `naive_terminates` | Partial correctness + well-founded termination for all `α`-multiple weights |
| Section 3 equality-LP WD/CS & Lemma 4 (`lem:minperfbpmatchcrit`, `main.tex:775-784`) | `weak_duality_min_eq`, `complementary_slackness_optimality_min_eq`, `isMinWeightPerfectMatching_of_mpFeasible_potential` | General real weights and unrestricted potentials |
| Section 3 max-weight to min-weight perfect reduction (`main.tex:786-789`) | `completeBipartiteCopy`, `extWeight`, `extractBipartiteMatching`, `isMaxWeightMatching_extractBipartiteMatching` | Balanced complete bipartite extension on `V ⊕ V` |
| Algorithm 2 — `HungarianMethod` & `(P1)`–`(P3)` (`algo:hungarian`, `main.tex:791-821`) | `PathSearchFlag`, `PathSearchResult`, `PathSearchSpec`, `hungarianLoop`, `hungarianMethod` | Well-founded termination on `|L| - |M|` |
| Lemma 5 — Correctness & termination of HM (`main.tex:823-826`) | `hungarianMethod_correct`, `hungarianMethod_returns_minWeight_of_exists_perfect`, `hungarianMethod_eq_none_iff` | Proved abstractly under `(P1)`–`(P3)` |
| Section 3 concrete alternating-forest `PathSearch` (`main.tex:828-835`) | `alternatingForestPathSearch`, `alternatingForestPathSearchSpec`, `hungarianMethodConcrete`, `hungarianMethodConcrete_correct` | Unconditional end-to-end instantiation |
| Algorithm 3 — `RANKING` (`algo:ranking`, `main.tex:852-865`) | `rankingStep`, `rankingDetOnGraph`, `expectedRankingSize`, `expectedRankingSize_eq_cslib` | Bridged 1:1 to `CslibFrontier` `RANKING` |
| Section 4 randomized primal-dual bound (`main.tex:878-896`) | `expected_primal_dual_bound`, `ranking_grid_bound_via_matrix_lp` | Matrix-LP expectation bound on DJK duals |
| Theorem 1 — Competitive ratio of `RANKING` (`main.tex:873-876`) | `ranking_expected_size_ge`, `ranking_competitive_ratio` | Exact `1 - 1 / e` ratio (`0 < n` guards division) |
| Joint non-vacuity witnesses | `witness_lemma1_maxWeightMatching`, `witness_lemma2_and_lemma3_naive`, `witness_lemma4_and_lemma5_hungarian`, `witness_theorem6_ranking` | Concrete 4-vertex asymmetric bipartite instances |

Note: Section 4 briefly mentions separate formalizations of vertex-weighted online matching and
AdWords without stating theorems in `main.tex`; those unstated developments are outside the
compiled theorem inventory of `main.tex`.

## Modules

- `Papers/arxiv_2604_20807/LinearProgram.lean`: Matrix weak duality, approximate and exact
  complementary slackness, equality-constrained min-LP duality, and finite-expectation randomized
  primal-dual bounds.
- `Papers/arxiv_2604_20807/MatchingLP.lean`: Matchings, bipartitions, potentials, slacks, tight
  subgraphs, incidence-matrix LP translations, Lemmas 1 and 4, and the max-weight to min-weight
  perfect matching reduction.
- `Papers/arxiv_2604_20807/NaiveMatching.lean`: Lemma 2 (primal-dual adjustment), Mendelsohn–Dulmage
  and Hall witness existence (via `Mathlib.Combinatorics.Hall.Finite`), Algorithm 1, and Lemma 3.
- `Papers/arxiv_2604_20807/HungarianMethod.lean`: Augmenting paths, the `(P1)`–`(P3)` `PathSearch`
  specification, Algorithm 2, Lemma 5, and a concrete verified alternating-forest `PathSearch`.
- `Papers/arxiv_2604_20807/OnlineMatching.lean`: Algorithm 3 (`RANKING`), exact correspondence with
  `CslibFrontier.Algorithms.Online.BipartiteMatching.Ranking`, the matrix-LP randomized primal-dual
  derivation, and Theorem 1.
- `Papers/arxiv_2604_20807/Witnesses.lean`: Non-degenerate concrete 4-vertex joint-hypothesis
  witnesses for all headline results.
- `Papers/arxiv_2604_20807.lean`: Top-level public export module.

## Upstream Declarations Reused

- `CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearProgramming`:
  `Matrix.dotProduct_le_dotProduct_of_nonneg_of_mulVec_le`
- `CslibFrontier.Algorithms.Online.BipartiteMatching.Ranking`:
  `minByKey`, `rankingDet`, `rankingAlg`, `rankingGridDet`, `rankingGridAlg`, `djkDualLeft`,
  `djkDualRight`, `sum_djkDual_eq_card`, `sum_djkDual_update_ge`, `ranking_competitive_ratio`
- `Mathlib.Combinatorics.Hall.Finite`:
  `Finset.all_card_le_biUnion_card_iff_existsInjective'`
- `Mathlib.Combinatorics.SimpleGraph.Bipartite`, `Mathlib.Combinatorics.SimpleGraph.Finite`:
  `SimpleGraph`, `SimpleGraph.IsBipartiteWith`, `SimpleGraph.edgeFinset`
