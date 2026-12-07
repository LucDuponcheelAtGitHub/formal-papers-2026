# Hardness of Approximation of Rank Aggregation on Ulam Metric

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Hardness of Approximation of Rank Aggregation on Ulam Metric*
- **Author(s)**: Sk Ruhul Azgor, Diptarka Chakraborty, Le Van Cuong, Debarati Das, Tien Long Nguyen
- **Copyright**: Copyright © 2026 Sk Ruhul Azgor, Diptarka Chakraborty, Le Van Cuong, Debarati Das, Tien Long Nguyen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.29180 (`arXiv:2608.29180v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes `arXiv:2608.29180` in Lean 4 (`v4.36.0`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

The paper establishes explicit constant-factor and additive inapproximability bounds for rank aggregation under the Ulam metric (`d_U(x, y) = |Σ| - LCS(x, y)`), even when the input consists of only four permutations (`m = 4`):

1. **Multiplicative hardness of Ulam median (Theorem 1.1)**: unless `P = NP`, for any `ε > 0`, no polynomial-time algorithm approximates Ulam median within a factor of `51 / 50 - ε`, even for `m = 4` input permutations.
2. **Additive hardness of Ulam median (Theorem 1.2)**: unless `P = NP`, for any `0 < ε ≤ 1 / 300`, no polynomial-time algorithm computes an `ε m n`-additive approximation of Ulam median on `m` permutations over an alphabet of size `n`, even for `m = 4`.
3. **Multiplicative and additive hardness of Ulam center (Theorems 1.3 and 1.4)**: via a polynomial-time cyclic-block reduction (Lemma 4.1) preserving both `m` and the exact optimum value (`OPT_ctr(C(Π)) = OPT_med(Π)`), neither a `(51 / 50 - ε)`-multiplicative approximation (`ε > 0`) nor an `ε n`-additive approximation (`0 < ε ≤ 1 / 300`) exists in polynomial time for Ulam center with `m = 4` unless `P = NP`.

General textbook theory for rankings, Ulam metric space structure, longest-common-subsequence block decompositions, Lipschitz subset variation, and cyclic median-to-center duality is developed in `PaperLib/Combinatorics/Permutation/UlamMetric.lean` (`namespace PaperLib`). Håstad's optimal `(1 - δ)` vs. `(1 / 2 + δ)` inapproximability of MAX-E3-LIN-2 (Theorem 2.2) is bridged directly from `Cslib.Complexity.GapExactThreeLin_npHard` in `CslibFrontier.Computability.PCP.Approximation.Hastad.Hardness`, and all reductions and objective evaluations are certified on multi-tape Turing machines via `Turing.MultiTapeTM.ComputableInPolyTime`.

## Module Structure & Source Correspondence

- `Papers/arxiv_2608_29180.lean`: top-level umbrella module re-exporting all formalization modules.
- `Papers/arxiv_2608_29180/Defs.lean`:
  - **Lemma 2.1**: `Papers.arxiv_2608_29180.lem_two_permutation_score`, `Papers.arxiv_2608_29180.lem_two_permutation_score_isGreatest` (recalling `PaperLib.Ranking.twoRankingScore_eq_card_add_lcsLength`).
  - **Concrete TM encodings & polynomial-time objectives**: `encRanking`, `encUlamInstance`, `IsRankingInstance`, `IsRankingOf`, `computableInPolyTime_lcsLength`, `computableInPolyTime_listUlamDist`, `computableInPolyTime_listMedianCost`, `computableInPolyTime_listCenterRadius`.
  - **Theorem 2.2**: `Papers.arxiv_2608_29180.GapExactThreeLin_nonempty_npHard`, `Papers.arxiv_2608_29180.thm_hastad_lin`.
- `Papers/arxiv_2608_29180/MedianGadgets.lean`:
  - **Lemma 3.1**: `Papers.arxiv_2608_29180.localScore_values`, `Papers.arxiv_2608_29180.lem_score_table`, `Papers.arxiv_2608_29180.sum_parityClassList_localScore`.
  - **Polarity balance (Equation (1)) & polynomial-time reduction**: `card_varPolSet_false_eq_true`, `sum_card_varPolSet_eq_six_mul`, `reduceMaxE3Lin`, `computableInPolyTime_reduceMaxE3Lin`.
  - **Lemma 3.2**: `Papers.arxiv_2608_29180.lem_block_decomposition`.
  - **Lemma 3.3**: `Papers.arxiv_2608_29180.lem_equation_score`.
  - **Lemma 3.4**: `Papers.arxiv_2608_29180.lem_beta_lcs`.
  - **Lemma 3.6**: `Papers.arxiv_2608_29180.lem_replacement`.
- `Papers/arxiv_2608_29180/AnchorPartition.lean`:
  - **Lemma 3.5**: `Papers.arxiv_2608_29180.lem_anchor_block`.
  - **Lemma 3.7**: `Papers.arxiv_2608_29180.lem_partition_score`.
  - **Lemma 3.8**: `Papers.arxiv_2608_29180.lem_affine_opt_rankings`, `Papers.arxiv_2608_29180.lem_affine_opt`.
- `Papers/arxiv_2608_29180/Hardness.lean`:
  - **Theorem 1.1**: `Papers.arxiv_2608_29180.thm_four_input_hardness`.
  - **Theorem 1.2**: `Papers.arxiv_2608_29180.thm_median_additive_hardness`.
  - **Lemma 4.1**: `Papers.arxiv_2608_29180.lem_median_to_center`.
  - **Theorem 1.3**: `Papers.arxiv_2608_29180.thm_center_hardness`.
  - **Theorem 1.4**: `Papers.arxiv_2608_29180.thm_center_additive_hardness`.
  - **Intended-domain non-vacuity witness**: `Papers.arxiv_2608_29180.nonvacuity_four_input_reduction`.
