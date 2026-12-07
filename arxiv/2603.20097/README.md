# Formalization of `arXiv:2603.20097v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Reducing the Incentive to Tank: The Ex Post Gold Plan** by Bret Benesh.

## Formalization Notes

This file records three boundary and empirical-table discrepancies (plus minor prose notation slips)
identified in the compiled source `ExPostGoldPlan.tex`
(`arXiv:2603.20097v1`, `2026-03-20`), together with compiling counterexamples on 82-game season
trajectories and lottery standings and the corresponding amended statements proved in
`Papers/arxiv_2603_20097/`.

---

## Source & Attribution

- **Title**: Reducing the Incentive to Tank: The Ex Post Gold Plan
- **Author**: Bret Benesh (Department of Mathematics, College of Saint Benedict and Saint John's University)
- **Source**: [arXiv:2603.20097v1](https://arxiv.org/abs/2603.20097) (`arXiv:2603.20097v1`, publication date `2026-03-20` in `math.OC`; staged source `ExPostGoldPlan.tex` and `SOURCE_LICENSE.txt`)
- **Copyright**: Copyright © 2026 Bret Benesh (retained under the source license)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — [License Deed](https://creativecommons.org/licenses/by/4.0/) | [Legal Code](https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: In accordance with Section 5 of the CC BY 4.0 legal code, the source work and this adapted formalization are provided as-is without warranties of any kind.
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2603_20097.lean` and `Papers/arxiv_2603_20097/*.lean`) and companion documentation (`README.md`) are an AI-generated mathematical formalization adapted from the source preprint.
- **Non-Endorsement**: Neither the original author nor the licensor endorses this adapted work or its maintainers.

## Scope

This formalization covers all mathematical definitions, mechanism comparisons, strategic dominance and uncertainty properties, structural variations, counterfactual analyses, and empirical NBA draft-lottery evaluations in `arXiv:2603.20097v1` (`ExPostGoldPlan.tex`, `2026-03-20`). Qualitative policy commentary and brief prose literature-review descriptions in Section 2 (passing mentions of Lenten 2016, Lenten–Smith–Boys 2018, and Banchio–Munro 2021) contain no standalone mathematical claims beyond the Gold Plan and Ex Post Gold Plan mechanisms formalized in full below. Boundary and empirical-table discrepancies identified in `arXiv:2603.20097v1` are documented with compiling counterexamples and sharp amended statements in `## Formalization Notes`. Note that `SOURCE_LICENSE.txt` records the `2026-03-20` `math.OC` release (`arXiv:2603.20097v1`) without a separate `arxiv_metadata.json` file.

## Module and Source Map

| Source section / label | Lean module | Main declarations |
|:--- |:--- |:--- |
| Section 1 (`ExPostGoldPlan.tex:40–54`, fixed-pivot two-phase plans and current NBA `T_p = n` policy) | `Papers/arxiv_2603_20097/Mechanism.lean` | `winsUpTo`, `lossesUpTo`, `totalWins`, `totalLosses`, `winsAfter`, `fixedPivotScore`, `fixedPivotScore_end_eq_totalLosses`, `fixedPivotScore_const_false`, `fixedPivotScore_update_before`, `fixedPivotScore_update_after`, `optimalFixedPivotTrajectory`, `fixedPivotScore_le`, `fixedPivotScore_eq_iff` |
| Sections 2 & 3 (`ExPostGoldPlan.tex:55–79`, Gold Plan mathematical elimination, Ex Post Gold Plan REWIND algorithm, earlier-pivot order statistics, asynchronous conference schedules, and 3-team matchup obstruction) | `Papers/arxiv_2603_20097/Mechanism.lean` | `sweepFrom`, `maxPossibleWins`, `IsGoldEliminated`, `isGoldEliminated_iff_lt_losses_add`, `goldPivotOpt`, `goldScore`, `goldScore_le_totalWins`, `goldScore_const_false`, `goldPivot_le_of_lossesUpTo_le`, `goldScore_update_before`, `goldScore_update_after`, `rewindTarget`, `rewindDateOpt`, `rewindWinsOpt`, `rewindScore`, `rewindScore_le_totalWins`, `rewindScore_const_false`, `rewindDate_le_of_lossesUpTo_le`, `rewindScore_eq_totalWins_sub_winsUpTo`, `rewindDateOpt_eq_some_iff_least_exPostElim`, `rewindDate_le_goldPivot_of_le`, `conferenceGoldElim_implies_rewindTarget_le`, `conferenceGoldElim_async_implies_rewindDate_le`, `exists_conferenceGoldElim_witness`, `ScheduledMatch`, `realizedWins`, `schedule_interaction_eliminates_teamA`, `exists_three_way_tie_without_headToHead` |
| Section 4 & Section 6 (`ExPostGoldPlan.tex:36, 81–94, 138–145, 156–164`, marginal REWIND identities, global REWIND optimum, half-season win threshold, and three-phase strategic partition under uncertain `L`) | `Papers/arxiv_2603_20097/OptimalStrategy.lean` | `rewindScore_update_false_eq_add`, `rewindScore_update_true_le_false_of_le`, `rewindScore_update_true_lt_false_iff`, `rewindScore_update_true_eq_succ`, `optimalRewindTrajectory`, `rewindScore_eq_sub_rewindTarget_iff`, `totalWins_optimalRewindTrajectory_ge_half`, `nba_optimal_wins_ge_half_of_le_forty`, `nba_optimal_wins_at_forty_one`, `expectedRewindScore`, `phaseOne_loss_dominates`, `phaseThree_win_dominates`, `phaseTwo_exists_outcome_reversal`, `exists_phaseTwo_reversal_witness`, `nbaBoundary41Trajectory`, `nba_loss_41_uncertain_counterexample`, `uncertainPhaseGames`, `uncertainPhaseGames_eq_add`, `phaseTwo_game_count_ge`, `nba_phaseTwo_game_count_ge_thirteen`, `nbaBoundary41_uncertainPhaseGames` |
| Section 5 (`ExPostGoldPlan.tex:132–152`, play-in seed `7th–10th` generalization, injured-contender lower-seed mitigation, five-seed lottery uncertainty, and bijective hybrid top-four lottery with sharp fifth-pick floor) | `Papers/arxiv_2603_20097/Variations.lean` | `rewindTarget_strictMono`, `rewindScore_antitone`, `rewindDate_mono_of_le`, `injuredContender_rewindScore_zero_of_lower_seed`, `nba_injuredContender_sixth_vs_tenth`, `seedLotteryExpectedScore`, `seedLotteryExpectedScore_update_true_le_false`, `seedLotteryExpectedScore_update_true_eq_add_sum`, `seedLotteryExpectedScore_update_false_lt_true`, `seedLottery_exists_weight_reversal`, `exists_seedLottery_weight_reversal_witness`, `hybridDraftSlot`, `hybridDraftSlot_lt`, `hybridDraftSlot_injective`, `hybridDraftSlot_bijective`, `hybridDraftSlot_le_add_card`, `worst_record_drafts_at_most_fifth`, `worst_record_drafts_fifth_of_notMem`, `exists_hybridLottery_nba14_witness` |
| Section 4 Case Study & Section 7 Appendix (`ExPostGoldPlan.tex:95–130, 247–351`) | `Papers/arxiv_2603_20097/EmpiricalNBA.lean` | `por2024Trajectory`, `pho2024Wins`, `por2024_milestones`, `por2024_current_nba_metric`, `por2024_gold_plan_metric`, `por2024_ex_post_gold_metric`, `por2024_table1_comparison`, `por2024_jan29_actual_lose_optimal`, `por2024_jan29_counterfactual_win_optimal`, `por2024_jan29_reversal_of_milestones`, `SeasonLotteryRow`, `realizeRowTrajectory_spec`, `rewindBeats`, `computedRewindRank`, `nba_tables_printed_ranking_consistent`, `nba2022_complete_verification`, `nba2023_printed_det_discrepancy`, `nba2023_restored_complete_verification`, `nba2024_printed_tor_rank_discrepancy`, `nba2024_repaired_ranks`, `nba2025_complete_verification`, `nba2025_utah_and_philadelphia_drops` |

## Verification

- Build: `lake build`
- Lint & axiom audit: `lake exe runLinter --no-build`
- Module system: `lake env .lake/build/bin/module-system 'Papers.arxiv_2603_20097'`

## 1. Upper Loss Boundary and Game Span of the Uncertain Second Phase (`ExPostGoldPlan.tex:83–91`)

- **Source location**: `ExPostGoldPlan.tex`
  (`arXiv:2603.20097v1`), Section 4, lines 83–91.
- **Note**: Under the historical sixth-seed loss range $L \in [28, 41]$ (so the REWIND Target
  $L + 1$ ranges over $[29, 42]$), item 1 (line 86) places the certain-loss phase between the $0$th
  and $29$th loss, item 2 (line 87) places the uncertain second phase *"between their $30$th loss
  and $41$nd loss"* (stating on line 91 that it *"spans $12$ games"*), and item 3 (line 88) places
  the certain-win third phase *"after the $42$nd loss"*. When a team has already suffered its $41$st
  loss and has not yet suffered its $42$nd loss (entering a game with $41$ cumulative losses), the
  optimal incentive is still uncertain over $L \in [28, 41]$: if $L = 40$ (target $41$), winning
  increases the REWIND Score by $+1$, whereas if $L = 41$ (attained by the 2014–2015 Milwaukee
  Bucks, target $42$), winning occurs prior to $T_i$ and losing can strictly increase the REWIND
  Score by shifting a subsequent win past the $42$nd loss. Moreover, passing across cumulative loss
  states $29, 30, \dots, 41$ requires $13$ loss games plus every game won during that interval, so
  the number of games in the uncertain phase is bounded below by $L_{\max} - L_{\min} = 13$ rather
  than fixed at $12$.
- **Formal counterexample**:
  `Papers.arxiv_2603_20097.nba_loss_41_uncertain_counterexample` and
  `Papers.arxiv_2603_20097.nba_loss_41_rewindScore_values` on the explicit 82-game trajectory
  `Papers.arxiv_2603_20097.nbaBoundary41Trajectory`
  (`Papers/arxiv_2603_20097/OptimalStrategy.lean`), showing that at game $42$ with $41$ prior
  losses, winning beats losing under $L = 40 \in [28, 41]$ while losing beats winning ($1 > 0$)
  under $L = 41 \in [28, 41]$.
- **Amended statements**:
  - `Papers.arxiv_2603_20097.phaseOne_loss_dominates` (`lossesUpTo g t.val ≤ L_min`),
    `Papers.arxiv_2603_20097.phaseTwo_exists_outcome_reversal`
    (`rewindTarget L_min ≤ lossesUpTo g t.val ≤ L_max`, i.e., $29 \le l \le 41$ for $[28, 41]$),
    and `Papers.arxiv_2603_20097.phaseThree_win_dominates`
    (`rewindTarget L_max ≤ lossesUpTo g t.val`, i.e., $l \ge 42$) partition all game states cleanly
    and exhaustively (`Papers/arxiv_2603_20097/OptimalStrategy.lean`).
  - `Papers.arxiv_2603_20097.uncertainPhaseGames_eq_add`,
    `Papers.arxiv_2603_20097.phaseTwo_game_count_ge`,
    `Papers.arxiv_2603_20097.nba_phaseTwo_game_count_ge_thirteen`, and
    `Papers.arxiv_2603_20097.nbaBoundary41_uncertainPhaseGames` prove the exact game-count identity
    $\text{uncertainPhaseGames} = (L_{\max} - L_{\min}) + \text{wins}_{\text{Phase 2}} \ge
    L_{\max} - L_{\min}$ (giving $\ge 13$ games for `[28, 41]`, attained with equality `13` on
    `nbaBoundary41Trajectory`) whenever total losses reach $L_{\max} + 1$.

---

## 2. Printed `17--35` Detroit Record in the 2022–2023 Appendix Table (`ExPostGoldPlan.tex:283, 290, 299`)

- **Source location**: `ExPostGoldPlan.tex`
  (`arXiv:2603.20097v1`), Section 7 (Appendix), 2022–2023 table, row 1 (line 283), row 8 (line 290),
  and caption (line 299); note also two minor Section 4 prose slips on line 95 (`21--67` for
  Portland's `21--61` record in Table 1 lines 111 and 116) and line 100 (`$W_{POR2024}$` for the
  REWIND Wins symbol `$R_{POR2024} = 15$`).
- **Note**: In the 2022–2023 Appendix table, Actual Rank 1 (`DET`, line 283) is printed with
  record `17--35` (`52` games rather than `82`, a digit transcription slip for Detroit's `17--65`
  season). Under the literal printed loss count `35`:
  1. `35` is strictly below the Eastern Conference REWIND Target `38` (`line 299`, from Brooklyn's
     `45--37` sixth-seed record), so no trajectory with `35` total losses ever reaches a `38`th
     loss (`rewindDateOpt g 37 = none`);
  2. Under the Appendix tie-breaking rule (*"All tie-breakers were determined by total losses"*,
     line 249), Indiana (`IND`, line 290, `35--47`, `REWIND Score = 4`) has `47 > 35` losses and
     therefore ranks ahead of `DET` (`REWIND Score = 4`), giving `DET` rank `8` rather than its
     printed `REWIND Rank = 7`.
- **Formal counterexample**:
  `Papers.arxiv_2603_20097.nba2023_printed_det_discrepancy`
  (`Papers/arxiv_2603_20097/EmpiricalNBA.lean`).
- **Formalized statement**:
  Restoring Detroit's 82-game record `17--65` in `Papers.arxiv_2603_20097.nba2023RestoredTable`,
  `Papers.arxiv_2603_20097.nba2023_restored_complete_verification` proves that all 14 rows satisfy
  `wins + losses = 82`, are realizable as 82-game trajectories on `Fin 82 → Bool` against the
  2022–2023 conference REWIND Targets, and match all 14 printed `REWIND Rank` entries identically.

---

## 3. Printed `REWIND Rank = 1` for Toronto in the 2023–2024 Appendix Table (`ExPostGoldPlan.tex:308–324`)

- **Source location**: `ExPostGoldPlan.tex`
  (`arXiv:2603.20097v1`), Section 7 (Appendix), 2023–2024 table, lines 308–324 (specifically row 6,
  `TOR`, on line 313).
- **Note**: In the 2023–2024 Appendix table, Toronto (`TOR`, line 313) has printed `Record =
  25--57`, `REWIND Wins = 19`, and `REWIND Score = 6` (`25 - 19 = 6`), yet is listed at
  `REWIND Rank = 1` (`Rank Change = +5` and first entry of `REWIND Ranking`), ahead of nine teams
  with strictly larger printed REWIND Scores — `HOU` (`16`), `SAS` (`15`), `DET` (`11`),
  `CHO` (`11`), `BRK` (`10`), `GSW` (`10`), `MEM` (`9`), `WAS` (`8`), and `ATL` (`7`) — as well as
  `POR` (`REWIND Score = 6`, `61 > 57` total losses under the total-losses tie-breaker).
- **Formal counterexample**:
  `Papers.arxiv_2603_20097.nba2024_printed_tor_rank_discrepancy`
  (`Papers/arxiv_2603_20097/EmpiricalNBA.lean`), proving that `10` teams in `nba2024Table` strictly
  beat `TOR` under `rewindBeats`, so `computedRewindRank nba2024Table 5 = 11 ≠ 1`.
- **Formalized statement**:
  `Papers.arxiv_2603_20097.nba2024_repaired_ranks` (`Papers/arxiv_2603_20097/EmpiricalNBA.lean`)
  establishes the exact 14-team REWIND ranking induced by the printed 2023–2024 records and REWIND
  Wins (`HOU = 1`, `SAS = 2`, `DET = 3`, `CHO = 4`, `BRK = 5`, `GSW = 6`, `MEM = 7`, `WAS = 8`,
  `ATL = 9`, `POR = 10`, `TOR = 11`, `CHI = 12`, `UTA = 13`, `SAC = 14`).
