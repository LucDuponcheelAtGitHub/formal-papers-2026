# On the Assadi–Liu–Tarjan Auction Algorithm for Bipartite Matching (`arXiv:2607.07439`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of every theorem, lemma, corollary, and algorithm in *On the Assadi–Liu–Tarjan Auction Algorithm for Bipartite Matching: Simplification, Alternative Analysis, and Hard Instance* (`arXiv:2607.07439`) by Christian Konrad, Kheeran K. Naidu, Archie Walton, and Eric Wang. All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *On the Assadi Liu Tarjan Auction Algorithm for Bipartite Matching: Simplification, Alternative Analysis, and Hard Instance*
- **Author(s)**: Christian Konrad, Kheeran K. Naidu, Archie Walton, Eric Wang
- **Copyright**: Copyright © 2026 Christian Konrad, Kheeran K. Naidu, Archie Walton, Eric Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.07439 (`arXiv:2607.07439`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

All declarations live in `namespace Papers.arxiv_2607_07439`, reusing canonical bipartite matching, augmenting-path, and graph definitions from `CslibFrontier` (`Cslib.Algorithms.Lean.MaxFlow.IsMatching`, `IsMaxMatching`, `IsAugmentingPath`, `matchedLeft`, `matchedRight`, `Cslib.Algorithms.Online.BipartiteMatching.IsMaximalMatching`) and `Mathlib` (`SimpleGraph.pathGraph`, `SimpleGraph.IsBipartiteWith`).

- [`Papers/arxiv_2607_07439/Algorithm.lean`](Papers/arxiv_2607_07439/Algorithm.lean): Relational specification of the simplified unfrozen ALT algorithm (`ALTStep`, `ALTRun`), frozen variants (`ALTStepFrozen`, `ALTRunFrozen`, `ALTStepFrozenLt`, `ALTRunFrozenLt`), existence of executions (`exists_altRun`, `exists_altRunFrozen`), prefix property (`ALTRun.take`), Basic Properties **P1**–**P3**, and the matching-cost invariant (`ALTRun.cost_le_cMin_add_one`).
- [`Papers/arxiv_2607_07439/Analysis.lean`](Papers/arxiv_2607_07439/Analysis.lean): Symmetric-difference augmenting-path decomposition (`IsSymmDiffAugPath`, `augPathStarts`, `card_matching_add_card_augPathStarts_eq`), Lemma 1, Corollary 2, Theorem 3, the `K_{2,1}` counterexample witness (`counterexample_k21_large_matching_rounds`), and the joint non-vacuity witness (`analysis_nonvacuity_witness`).
- [`Papers/arxiv_2607_07439/HardPath.lean`](Papers/arxiv_2607_07439/HardPath.lean): Bipartite path graph `hardPathGraph x` on `6x - 2` vertices, isomorphism `hardPathSimpleGraphIsoPathGraph` to `SimpleGraph.pathGraph (6 * x - 2)`, uniqueness of the maximum matching `hardPathMaxMatching x`, single-hole transitions (`holeMatching`, `step_hole_right`, `step_hole_left`, `step_hole_zero_finish`), execution segment composition (`ALTSegment`), and the four setup rounds (`setup_segment`).
- [`Papers/arxiv_2607_07439/HardInstance.lean`](Papers/arxiv_2607_07439/HardInstance.lean): Rightward and leftward sweeps, induction over all `x - 1` sweeps, full execution construction (`hardPath_execution_exists`, `hardRounds x = 3x^2 - 2x + 3`, max counter `≤ 2x`), Theorem 4, and Corollary 5.

## Formalized Results

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2607_07439` |
| :--- | :--- |
| Algorithm 1 (`alg:1-eps`, L118–135) & freezing variants (L140, L142) | `ALTState`, `cMin`, `demandGraph`, `demandGraphFrozen`, `ALTStep`, `ALTRun`, `ALTRunFrozen`, `exists_altRun`, `ALTRun.take` |
| Basic Properties **P1**–**P3** & saturation (L156–163) | `ALTRun.matchedRight_mono`, `ALTRun.card_matching_mono`, `ALTRun.cost_mono`, `ALTRun.cMin_mono`, `ALTRun.cMin_succ_of_unmatched`, `IsSaturated` |
| Lemma 1 (`lem:aug-path-length`, L186–203) | `cMin_le_of_isSymmDiffAugPath`, `card_augPathStarts_ge_le`, `card_augPathStarts_ge_le_real` |
| Corollary 2 (`cor:approx`, L217–225) | `approx_of_card_low_cMin_le`, `approx_of_card_low_cMin_unmatched_le` |
| Theorem 3 (L228–252) | `alt_approx_theorem`, `alt_approx_theorem_ceil`, `alt_approx_theorem_floor`, `alt_approx_of_rounds_ge` |
| Hard path instance & setup rounds (L263–626) | `hardPathGraph`, `hardPathSimpleGraphIsoPathGraph`, `eq_hardPathMaxMatching_of_isMaxMatching`, `setup_segment`, `hardPath_execution_exists` |
| Theorem 4 (`lem:lower_max`, L628–636) | `alt_lower_bound_max_matching` |
| Corollary 5 (L641–648) | `alt_lower_bound_approx` |

## Formalization Notes

- **Corollary 2 (`cor:approx`, `main.tex:217-225`)**: `approx_of_card_low_cMin_le` formalizes Corollary 2 directly under the sharp hypothesis on `S_r = augPathStarts G (states r).matching OPT` (the starting vertices of augmenting paths in `M_r ⊕ OPT`), matching the proof's actual requirement and the `S_r`-based formulation. Since `S_r ⊆ A_OPT \ A(M_r)`, `approx_of_card_low_cMin_unmatched_le` follows immediately for the unmatched-`A_OPT` hypothesis.
- **Theorem 3 progress argument (`main.tex:237` in the staged v1 draft)**: In the earlier v1 draft (`main.tex:237`), the proof of Theorem 3 bounded `|N_r|` and unmatched saturated `A`-vertices without restricting to augmenting-path starts `S_r` and `\hat{N}_r`. On the complete bipartite graph `K_{2,1}` with `ε = 1 / 2`, `|OPT| = 1`, and `R = 196 = 49 / ε^2`, `Papers.arxiv_2607_07439.counterexample_k21_large_matching_rounds` illustrates why that unrestricted bound fails when `G` has no perfect matching (`|N_r| = 1 ≥ (ε / 3) |OPT|` in every round, `X = 196 > 144 = 36 / ε^2`, and at round `13` an unmatched `A_OPT`-vertex is saturated, `1 > (ε / 6) |OPT| = 1 / 12`), motivating the restriction to `S_r` and `\hat{N}_r` in the revised proof. Theorem 3 itself (`alt_approx_theorem`) is proved unconditionally for any `R ≥ 12 / ε^2` rounds (covering both `⌈49 / ε^2⌉` and `⌊49 / ε^2⌋`) in `alt_approx_of_rounds_ge` by partitioning `U_r = { a ∈ A_OPT \ A(M_r) : c_min(a) < 2 / ε }` directly into vertices matched in `N_r` (whose `B`-partners lie in `B(M_R)` and satisfy `c^r(b) = c_min^r(a) < ⌈2 / ε⌉`) and vertices left unmatched (whose `c_min` increments by `1` via Property **P3**).
