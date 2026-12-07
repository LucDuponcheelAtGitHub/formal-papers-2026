# Formalization of `arXiv:2610.33035v1`: *An autocomplete model for elections*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical theory in Moon Duchin and Kristopher Tapp, *An autocomplete model for elections* (`arXiv:2610.33035v1`), proved entirely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Source & Attribution

- **Title**: *An autocomplete model for elections*
- **Author(s)**: Moon Duchin, Kristopher Tapp
- **Copyright**: Copyright © 2026 Moon Duchin, Kristopher Tapp (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.33035 (`arXiv:2610.33035v1`); arXiv cs.SI (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical coverage**: All formal definitions, remarks, examples, propositions, theorems, and corollaries in Sections 2–8 and Appendices A–D of `arXiv:2610.33035v1` are formalized faithfully on canonical `Mathlib`, `TauCeti` (normalized Wasserstein earth-mover distance), and `PaperLib` (stochastic-matrix stationarity, Shannon entropy, and Diaconis–Graham footrule distance) carriers. Empirical dataset benchmarks and plots over the 282 Scottish local elections (`fig:train-test`, `tab:spectrum-pentland` sample numbers, `fig:completion`, `fig:STV-k4`, `fig:dist-to-P`, `fig:STV-k3`, `fig:limits`, and `F:loop1`–`F:loop3`) rely on external election datasets and are not part of the formal theorem suite, while all underlying evaluation metrics (`normalizedWassersteinDist`, `expectedCoverage`, `expectedNovelty`, `expectedFreqSpectrum`, `positionwiseDist`, `cyclicity`, `pairComparisonHeuristic`) and identities are proved in Lean 4.

## Module Map

| Module | Scope (`arXiv:2610.33035v1`) |
| :--- | :--- |
| `Papers/arxiv_2610_33035.lean` | Umbrella export (`Papers.arxiv_2610_33035`) |
| `Papers/arxiv_2610_33035/Defs.lean` | §2, §3, §4.2, §8: ballots, profiles, `successionMatrix`, `BallotDist`, `example3Profile` |
| `Papers/arxiv_2610_33035/SteadyState.lean` | §4.1–4.2: ergodicity, `prop:steady_state`, `rem:shrink`, `D:cyclicity`, ordered profiles |
| `Papers/arxiv_2610_33035/Generation.lean` | §3: raw walks, `reject`/`terminate`/`keepFirst`/`lerw`/`sarw`, sample path example |
| `Papers/arxiv_2610_33035/MaxEntropy.lean` | §8 & App. A: `maxEntropyDist`, `P:lagrange`, `genBallotDist`, `iterateSuccession` |
| `Papers/arxiv_2610_33035/BallotStats.lean` | §4.1–4.2 & App. B: `rem:shrink`, first-place preservation, `P:ballot_shrinking` |
| `Papers/arxiv_2610_33035/BallotStatsExamples.lean` | App. B: Examples 1–2 (`reject` and `sarw` ballot-length increases) |
| `Papers/arxiv_2610_33035/StoppingWeightsBase.lean` | App. B & D: `CanReachFromStar`, simple paths/cycles, suffix absorption, `terminate`/`keepFirst` stopping weights |
| `Papers/arxiv_2610_33035/StoppingWeights.lean` | §4.2 & App. B/D: `P:increase_stop_weights`, `thm:stopping-weights`, `tab:ballot-stats` |
| `Papers/arxiv_2610_33035/LengthTuningBase.lean` | §5: `tunedStoppingWeight`, `tunedMatrix`, recursive remaining-length operators |
| `Papers/arxiv_2610_33035/LengthTuning.lean` | §5: `P:target_length` (`target_ballot_length_attainable`) |
| `Papers/arxiv_2610_33035/ComparingModels.lean` | §6 & §6.2: Succession, Positional, and H2H models + completion variants + fn. 2 |
| `Papers/arxiv_2610_33035/ProfileMetrics.lean` | §7 & App. C: `normalizedWassersteinDist`, coverage, novelty, spectrum, `positionwiseDist` |
| `Papers/arxiv_2610_33035/IterationDynamics.lean` | §8 & App. D: `Φ_R`, unachievable distribution, `def:fixed-twosided`, `R:closure` |
| `Papers/arxiv_2610_33035/IterationLimits.lean` | §8 & App. D: `P:invariants`, `prop:fixed`, `Ex:delay`, `prop:limits-acyclic`, `C:cyclicity`, `thm:iteration`, `prop:reject-limits` |
| `Papers/arxiv_2610_33035/IterationTwoCand.lean` | §8 & App. D (`app:twocands`): `prop:twocand`, bullet-free `φ`, pairwise heuristic `φ_{ij}` |

## Source Correspondence

- **§2–§3 (`Defs.lean`, `Generation.lean`)**: `Ballot`, `NonemptyBallot`, `Profile`, `extendedWalk`, `HasAdj`, `successionMatrix`, `isStochasticMatrix_successionMatrix`, `example3_successionMatrix_entries`, `RawWalk`, `terminateWalk`, `keepFirstWalk`, `lerwWalk`, `section3_samplePath_example`, `sarwBallotProb`, `sum_rejectBallotProb_eq_one`, `sum_terminateBallotProb_eq_one`, `sum_keepFirstBallotProb_eq_one`, `sum_lerwBallotProb_eq_one`, `sum_sarwBallotProb_eq_one`.
- **§4.1–4.2 (`SteadyState.lean`, `BallotStats.lean`, `StoppingWeightsBase.lean`, `StoppingWeights.lean`)**: `irreducible_successionMatrix`, `aperiodic_successionMatrix`, `steadyState_isStationary` (`prop:steady_state`), `avgBallotLength_eq_inv_steadyState_none` / `tsum_rawWalk_length_eq_avgBallotLength` (`rem:shrink`), `uniform_isStationary_of_all_complete`, `cyclicity`, `cyclicity_eq_neg_log_det`, `cyclicity_eq_zero_iff_isAcyclic` (`D:cyclicity`), `isOrderedProfile_iff_isAcyclicMatrix`, `iterateSuccession_none_some`, `full_circulation_ballot_statistics` (`thm:stopping-weights`), `ballot_length_not_preserved_reject_and_sarw` (`tab:ballot-stats`).
- **§5 (`LengthTuningBase.lean`, `LengthTuning.lean`)**: `tunedStoppingWeight`, `tunedMatrix`, `tunedExpectedLength`, `target_ballot_length_attainable` (`P:target_length`), `terminate_target_length_iff`.
- **§6 (`ComparingModels.lean`)**: `successionBallotDist`, `sarwCompletionDist`, `sarwCompletion_complete`, `posBallotDist`, `posCompletionDist`, `posCompletion_complete`, `posCappedCompletionDist`, `h2hMatrix`, `h2hRawDist`, `h2hRawDist_empty_possible` (footnote 2), `h2hBallotDist`, `h2hCompletionDist`, `h2hCompletion_complete`.
- **§7 & Appendix C (`ProfileMetrics.lean`)**: `empiricalDist`, `distSuccessionMatrix_empiricalDist`, `impartialCultureDist`, `impartialCultureAllDist`, `footruleDiam`, `perm_footruleDist_le_diam`, `exists_perm_footruleDist_eq_diam`, `pessimisticBordaDist`, `normalizedWassersteinDist`, `expectedCoverage`, `empiricalCoverage`, `expectedNovelty`, `bootstrap_novelty_zero`, `expectedFreqSpectrum`, `sum_expectedFreqSpectrum_eq_card`, `sum_pos_expectedFreqSpectrum_eq_distinct`, `sum_mul_expectedFreqSpectrum_eq_N`, `positionwiseMatrix`, `sum_positionwiseMatrix_col`, `sum_positionwiseMatrix_row`, `positionwiseDist`.
- **Appendix A & B (`MaxEntropy.lean`, `BallotStats.lean`, `BallotStatsExamples.lean`, `StoppingWeightsBase.lean`, `StoppingWeights.lean`)**: `existsUnique_maxEntropyDist`, `lagrange_gibbs_factorization` (`P:lagrange`), `ballot_shrinking_of_not_isOrderedProfile` (`P:ballot_shrinking`), `reject_ballot_length_can_increase`, `sarw_ballot_length_can_increase`, `CanReachFromStar`, `stoppingWeight_terminate_le_and_lt`, `stoppingWeight_keepFirst_le_and_lt`, `stoppingWeight_iterateSuccession_le`, `stoppingWeight_iterateSuccession_lt` (`P:increase_stop_weights`).
- **§8 & Appendix D (`IterationDynamics.lean`, `IterationLimits.lean`, `IterationTwoCand.lean`)**: `unachievable_ballotDist_example`, `genBallotDist_eq_of_isAcyclic`, `isAcyclicMatrix_iff_isOrderedDist_gen`, `isOrderedDist_iff_isAcyclicMatrix_distSuccession`, `isAcyclicMatrix_iterateSuccession`, `isOrderedDist_gen_distSuccession` (`R:closure`), `iteration_invariants_and_monotonicity` (`P:invariants`), `full_circulation_iteration_strict_stopping`, `iterateSuccession_eq_self_iff_isAcyclic` (`prop:fixed`), `isFixedDist_gen_of_isOrderedDist`, `orderedDist_delay_example` (`Ex:delay`), `iteration_limitPoints_acyclic_and_terminate_unique` (`prop:limits-acyclic`), `tendsto_cyclicity_orbit_zero` (`C:cyclicity`), `iteration_dynamics_main` (`thm:iteration`), `reject_limitPoints_no_reachable_cycle` (`prop:reject-limits`), `genBallotDist_terminate_eq_sarw_fin2`, `genBallotDist_twoCand`, `twoCandPhi_zero_bullet`, `pairComparisonHeuristic_twoCand_eq_twoCandPhi`, `two_candidate_exact_limit`, `two_candidate_exact_limit_profile` (`prop:twocand`).

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2610_33035'
lake exe axioms --module 'Papers.arxiv_2610_33035'
```

## Formalization Notes

Moon Duchin and Kristopher Tapp, *An autocomplete model for elections* (`arXiv:2610.33035v1`).
