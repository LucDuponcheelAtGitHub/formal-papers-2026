# Formalization of *Another Way to Lower the Bound for Distinct Squares*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This package formalizes the results of Eitatsu Tomita and Tomohiro I, *"Another Way to Lower the Bound for Distinct Squares"* (`arXiv:2602.12711v1`), in Lean 4 (`v4.36.0`). All definitions and theorems live under `namespace Papers.arxiv_2602_12711` and are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with one sharp boundary adjustment to Lemma 10 documented in [Formalization Notes](#formalization-notes) below.

## Source & Attribution

- **Title**: *Another Way to Lower the Bound for Distinct Squares*
- **Author(s)**: Eitatsu Tomita, Tomohiro I
- **Copyright**: Copyright © 2026 Eitatsu Tomita and Tomohiro I
- **Source**: https://arxiv.org/abs/2602.12711v1 (`arXiv:2602.12711v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules

- `Papers/arxiv_2602_12711.lean`: Root module re-exporting all submodules.
- `Papers/arxiv_2602_12711/Words.lean`: Words, integer and fractional powers, periods, primitive words, conjugacy classes, Lyndon words (`lyndon_smallest_period`), and the disjoint square decomposition `|SQ_w| = ∑_{z ∈ Lyn_w} |SQ_w(z)|`.
- `Papers/arxiv_2602_12711/Rauzy.lean`: Directed graph cycle-vectors and independent cycle sets over `Mathlib.Combinatorics.Graph`, `TauCeti.Combinatorics.Graph.Orientation`, and `PaperLib.Combinatorics.Graph.{Tree,CycleSpace}`; Berge's cyclomatic theorem (`berge_cyclomatic_isGreatest`); Rauzy graphs `Γ_w(ℓ)` and `Γ_w`; elementary directed circuits modulo cyclic shift; and `rauzy_max_independent_cycles` (`|w|`).
- `Papers/arxiv_2602_12711/CircuitSets.lean`: Conjugate-power reduction (`conjPowers_pred_subset_factors`), Rauzy-graph circuits (`conjCircuitWalk_isCycle`, `conjCircuitWalk_arcSet`), circuit sets `CS_w(z)`, linear independence of `⋃_{z ∈ Lyn_w} CS_w(z)` (`linearIndependent_unionCircuitSet`), `|⋃_{z ∈ Lyn_w} CS_w(z)| ≤ |w|` (`card_unionCircuitSet_le`), per-order slice bounds (`card_unionCircuitSetAtOrder_le`), and Lemma 7 (`card_squaresWithRoot_eq`, `card_circuitSet_ge`).
- `Papers/arxiv_2602_12711/MainBounds.lean`: Average square loads (`avgLoad_le`), order-indexed circuit load bounds (`circuitLoad_le_of_order`), counterexample and sharp repairs for Lemma 10, Lemma 11 (`sqs_long_harmonic_bound`, `sqs_long_log_bound`, `sqs_long_theta_log`), Theorem 2 (`distinct_squares_le_sub_log`, `distinct_squares_le_sub_theta_log`), and non-degenerate witnesses.

## Formalized Results

| Source Item (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2602_12711.*`) |
| :--- | :--- |
| Fractional powers, conjugates, `[z]_m` (`main.tex:146-170`) | `fracPow`, `conjClass`, `conjPowers`, `example_conjPowers_aab` |
| Lemma 1 (`main.tex:179-184`) | `lyndon_smallest_period`, `lyndon_isPeriod_iff` |
| Lyndon root decomposition `SQ_w = ⋃ SQ_w(z)` (`main.tex:195-204`) | `lyndonFactors`, `squaresWithRoot`, `squaresWithRoot_pairwiseDisjoint`, `squares_eq_biUnion_squaresWithRoot`, `card_squares_eq_sum_squaresWithRoot` |
| Theorem 1 (`main.tex:224-228`) | `berge_cyclomatic_isGreatest`, `card_le_cyclomaticNumber_of_isIndependentCycleSet` |
| Rauzy graphs `Γ_w(ℓ)`, `Γ_w`, Lemma 2 (`main.tex:236-251`) | `rauzyGraph`, `fullRauzyGraph`, `fullRauzyGraph_cyclomaticNumber`, `rauzy_max_independent_cycles` |
| Lemma 3 (`main.tex:260-264`) | `conjPowers_pred_subset_factors`, `conjPowers_subset_factors_of_le` |
| Lemma 4 (`main.tex:267-298`) | `conjCircuitWalk`, `conjCircuitWalk_follows`, `conjCircuitWalk_arcSet`, `conjCircuitWalk_isCycle`, `one_le_cyclomaticNumber_rauzyGraph_of_conjPowers` |
| Definition of `CS_w(z)` (`main.tex:307-311`) | `IsInCircuitSet`, `circuitSet`, `mem_circuitSet_iff`, `card_circuitSet_eq` |
| Lemma 5 (`main.tex:319-343`) | `circuitSet_pairwiseDisjoint`, `card_unionCircuitSet_eq_sum`, `linearIndependent_unionCircuitSet`, `exists_independentCycleSet_unionCircuitSet` |
| Lemma 6 (`main.tex:346-348`) | `card_unionCircuitSet_le`, `card_unionCircuitSetAtOrder_le` |
| Lemma 7 (`main.tex:352-397`) | `maxSquareHalfMult`, `maxMultRootCount`, `card_squaresWithRoot_eq`, `card_circuitSet_ge` |
| Average load `avg_w(z)` (`main.tex:410-416`) | `avgLoad`, `circuitLoad`, `sum_circuitLoad_unionCircuitSet` |
| Lemma 8 (`main.tex:423-450`) | `avgLoad_le` |
| Lemma 9 (`main.tex:454-459`) | `circuitLoad_le_of_order`, `circuitLoad_le_of_order_general` |
| Lemma 10 (`main.tex:463-475`) | `lemma_sqs_short_counterexample` (disproof of literal inequality); `sqs_short_bound`, `sqs_short_bound_natSqrt`, `sqs_short_le_sub_sqrt`, `sqs_short_le_sub_sqrt_of_sq`, `sqs_short_log_bound` (sharp repairs) |
| Lemma 11 (`main.tex:478-501`) | `sqs_long_harmonic_bound`, `sqs_long_log_bound`, `sqs_long_theta_log` |
| Theorem 2 (`main.tex:505-508`) | `distinct_squares_le_sub_log`, `distinct_squares_le_sub_theta_log` |

## Formalization Notes

- **Boundary integrality adjustment in Lemma 10 (`main.tex:463-475`, `arXiv:2602.12711v1`)**:
  The statement of Lemma 10 asserts that if a word `w` of length `n` contains no square of length `≥ 2√n`, then `|SQ_w| ≤ n - √n`. In the proof (`main.tex:468`), the strict bound `2|z| < 2√n` is tightened to `|z| ≤ √n - 1`, which requires `√n` to be an integer. For non-square lengths `n`, the literal inequality `|SQ_w| ≤ n - √n` does not hold in general; for instance, for `w = aa` (`n = 2`), every square in `w` has length `2 < 2√2`, while `|SQ_w| = 1 > 2 - √2` (proved under standard Lean axioms in `Papers.arxiv_2602_12711.lemma_sqs_short_counterexample`).

  The charging argument yields two sharp, equivalent-strength statements, both formalized and used to prove Theorem 2 unconditionally for all lengths `n`:
  1. **Original hypothesis** (`Papers.arxiv_2602_12711.sqs_short_bound` and `Papers.arxiv_2602_12711.sqs_short_bound_natSqrt`): if `w` contains no square of length `≥ 2√n`, then `|SQ_w| ≤ n - n / (√n + 1)` (and for `n ≥ 1`, `|SQ_w| ≤ n - n / (⌊√(n - 1)⌋ + 1)`), which implies `|SQ_w| ≤ n - (1/4) log n` (`Papers.arxiv_2602_12711.sqs_short_log_bound`).
  2. **Original conclusion** (`Papers.arxiv_2602_12711.sqs_short_le_sub_sqrt` and `Papers.arxiv_2602_12711.sqs_short_le_sub_sqrt_of_sq`): if `w` contains no square of length `> 2(√n - 1)` — or if `n = k²` is a perfect square and `w` contains no square of length `≥ 2√n` — then `|SQ_w| ≤ n - √n` holds verbatim.

  All downstream results, including the main theorem (Theorem 2: `Papers.arxiv_2602_12711.distinct_squares_le_sub_log` and `Papers.arxiv_2602_12711.distinct_squares_le_sub_theta_log`), hold unconditionally for every finite word over any alphabet with `[DecidableEq α]`.
