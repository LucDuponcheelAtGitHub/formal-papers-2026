# A Linear Variance Bound for Ballistic Deposition (`arXiv:2609.24056`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Timothy Sudijono, *A Linear Variance Bound for Ballistic Deposition*
(`arXiv:2609.24056`, `main.tex`). All compiled definitions,
lemmas, propositions, and theorems in `main.tex` are formalized and proved under **standard Lean
axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external
axioms/megatheorems. Note that `Papers.arxiv_2609_24056.linear_variance_bound` proves Theorem 1.1
for every dimension `d : ℕ`, generalizing the paper's `d ≥ 1` assumption.

## Source & Attribution

- **Title**: *A Linear Variance Bound for Ballistic Deposition*
- **Author(s)**: Timothy Sudijono
- **Copyright**: Copyright © 2026 Timothy Sudijono (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.24056 (`arXiv:2609.24056v1`); arXiv math.PR
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

- `Papers/arxiv-2609.24056.lean`: top-level export importing all paper submodules.
- `Papers/arxiv-2609.24056/LatticeDynamics.lean`: finite-box lattice adjacency (`boxAdj`,
  `subBoxAdj`), ballistic deposition (`bdUpdate`), next-arrival surface (`nextArrivalSurface`),
  autonomous dynamics (`naUpdate`), and deterministic `prop:next_arrival_markov`.
- `Papers/arxiv-2609.24056/TropicalDuality.lean`: `seedProfile`, `flatBoxProfile`, capped states
  `capProfile`, support/radius/height observables (`supportFinset`, `supportRadius`, `boxHeightSup`),
  and `(max, +)` tropical duality (`tropicalPair`).
- `Papers/arxiv-2609.24056/LPPPaths.lean`: discrete `UpdatePath`, `HitChain`, and continuous-time
  piecewise-constant `LatticePath`, proving `eq:LPP_characterization`.
- `Papers/arxiv-2609.24056/PoissonClock.lean`: independent rate-1 Poisson clocks
  (`siteClockMeasure`, `latticeClockMeasure`), `GoodSiteClocks`, and origin-ring splitting
  (`splitOriginClock`).
- `Papers/arxiv-2609.24056/UniformClock.lean`: rate-`|V|` uniform marked Poisson process
  (`unifClockMeasure`), Poisson ring-count law, and time-reversal symmetry (`reverseAtTime`).
- `Papers/arxiv-2609.24056/ClockStep.lean`, `ClockMerging.lean`, `RingCoincidence.lean`:
  competing-exponential clock merging (`measurePreserving_latStep`, `measurePreserving_latToUnif`)
  and pathwise equality of site-clock and uniformized ring lists (`unifMarkList_latToUnif_eq`).
- `Papers/arxiv-2609.24056/UniformShift.lean`: discrete stopping-index shifts (`shiftUnif`) and
  continuous-time filtration / past-future independence (`clockFiltration`,
  `indepFun_unifTruncate_shift`).
- `Papers/arxiv-2609.24056/PathBounds.lean`: finite-box exponential path tail bounds
  (`unif_path_bounds`, `measureReal_naUnifHeight_flat_ge_le`).
- `Papers/arxiv-2609.24056/FiniteDuality.lean`: continuous-time finite-box processes
  (`bdBoxState`, `naBoxState`), `prop:next_arrival_markov`, `eq:LPP_characterization`,
  `eq:duality_reexpressed`, `lemma:delayed_seed_identity`, and `eq:duality_penrose`.
- `Papers/arxiv-2609.24056/HittingTimes.lean`: hitting times `T_n` (`hittingTime`), finite capped
  state space (`CapState`), stochastic dominance by `Gamma(n, 1)`, `eq:jumps_simplex`
  (`sum_jumpDelta_eq_one`, `jumpDelta_mem_Icc`), and remaining-time martingale
  (`martingale_remainingTimeMartingale`).
- `Papers/arxiv-2609.24056/HittingConcentration.lean`: exponential supermartingales
  (`supermartingale_expSupermartingale`) and Chernoff tail estimates
  (`exponential_concentration_hitting_times`).
- `Papers/arxiv-2609.24056/InfiniteVolume.lean`, `InfiniteVolumeDuality.lean`: monotone
  finite-box stabilization on `ℤ^d` (`naInfState`, `bdInfState`, `naInfHeight`, `naInfRadius`,
  `bdInfHeightAt`), coupling bound (`eq:infinite_volume_coupling`), infinite-volume
  `prop:next_arrival_markov`, `lemma:delayed_seed_identity`, and `eq:duality_reexpressed`.
- `Papers/arxiv-2609.24056/MeanSpacings.lean`: discrete strong Markov property at `hittingIndex`,
  `0 ≤ μ_{n+1} - μ_n ≤ 1`, stopped support bound (`expected_support_size_le`), and
  `lemma:mean_spacings` (`mean_spacings`).
- `Papers/arxiv-2609.24056/LinearVariance.lean`: finite-box and infinite-volume Bernstein
  concentration (`unifHeight_concentration`, `naInfHeight_concentration`), `L¹`/`L²`
  integrability, and Theorem 1.1 (`linear_variance_bound`).

## Correspondence with Compiled TeX

| Compiled source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2609_24056` |
|:--- |:--- |
| Ballistic deposition & next-arrival updates (`eq:ballistic_deposition_update`, `eq:next_arrival_surface`, `eq:next_arrival_height_autonomous_dynamics`) | `bdUpdate`, `nextArrivalSurface`, `naUpdate`, `bdBoxState`, `bdInfState` |
| Proposition 2.1 (`prop:next_arrival_markov`) | `nextArrivalSurface_bdUpdate`, `nextArrivalSurface_bdBoxState`, `ae_nextArrivalSurface_bdInfState` |
| Delayed dual identity & Penrose duality (`lemma:delayed_seed_identity`, `eq:duality_penrose`, `eq:duality_reexpressed`) | `identDistrib_naBoxHeight_delayed`, `identDistrib_bdBoxHeightAt_delayed`, `identDistrib_bdBoxHeightAt_naBoxHeight`, `identDistrib_naInfHeight_delayed`, `identDistrib_bdInfHeightAt_delayed`, `identDistrib_bdInfHeightAt_naInfHeight` |
| LPP path characterization (`eq:LPP_characterization`) & Fig. 1 | `UpdatePath`, `LatticePath`, `applyUpdates_seedProfile_eq_sSup`, `applyUpdates_seedProfile_eq_sSup_latticePath`, `naBoxState_seed_eq_sSup_latticePath` |
| Path bounds (`lemma:path_bounds`) | `unif_path_bounds`, `measureReal_naUnifHeight_flat_ge_le`, `measureReal_naInfRadius_seed_ge_le`, `measureReal_naInfHeight_seed_ge_le` |
| Simplex jump identity (`eq:jumps_simplex`) & martingale `M_t` | `sum_jumpDelta_eq_one`, `jumpDelta_mem_Icc`, `remainingTimeMartingale`, `condRemainingTime_ae_eq_condExp`, `martingale_remainingTimeMartingale` |
| Exponential concentration (`prop:exponential_concentration_hitting_times`) | `exponential_concentration_hitting_times`, `measureReal_hittingTime_ge_mean_add_le`, `measureReal_hittingTime_le_mean_sub_le` |
| Stopped support & mean spacings (`eq:expected_support_size`, `lemma:mean_spacings`, `eq:mu_spacing_lower_bound`) | `expected_support_size_le`, `mean_spacings` |
| Height concentration & coupling (`eq:concentration_on_H_t`, `eq:infinite_volume_coupling`) | `unifHeight_concentration`, `naInfHeight_concentration`, `measureReal_naTruncState_ne_naInfState_le` |
| Theorem 1.1 (`thm:linear_variance_bound`, `eq:bernstein_type_bound_on_height`, `eq:bd_linear_variance`) | `linear_variance_bound` |

## Formalization Notes

- **Dimension generalization in Theorem 1.1**: `Papers.arxiv_2609_24056.linear_variance_bound` is proved for all `d : ℕ`, generalizing the `d ≥ 1` hypothesis in `main.tex`.
- **Source discrepancies**: None.
