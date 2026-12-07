# Learning Adaptive SED for Heterogeneous Load Balancing (`arXiv:2609.06881v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Learning Adaptive SED for heterogeneous load balancing*
- **Author(s)**: Sanne van Kempen, Jaron Sanders, Fiona Sloothaak, Maarten G. Wolf
- **Copyright**: Copyright © 2026 Sanne van Kempen, Jaron Sanders, Fiona Sloothaak, Maarten G. Wolf (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.06881 (`arXiv:2609.06881v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization verifies the complete mathematical theory of *Learning Adaptive SED for heterogeneous load balancing* (`arXiv:2609.06881v1`) in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` placeholders and no custom axioms or additional axiomatic assumptions. All paper-specific declarations reside in `namespace Papers.arxiv_2609_06881`, built over canonical `Mathlib` and `TauCeti` probability spaces, martingales, stopping times, and Markov-chain foundations together with the reusable countable-state uniformization module `PaperLib/Probability/MarkovProcess/CountableUniformization.lean`.

The formalization covers **every** compiled definition, algorithm, lemma, proposition, corollary, theorem, and proof in Sections 2–5 and Appendices A–B of `arXiv:2609.06881v1` (`\label{lem:SED_agrees}`, and `\label{lem:dynkin}`), plus a concrete joint non-vacuity witness (`thm_regret_ub_nonvacuous`) and four verified source-preprint errata counterexamples (documented in [Formalization Notes](#formalization-notes)). Section 6 (`NumericalResults.tex`) reports empirical Monte Carlo simulations only and contains no mathematical statements.

## Module Map

### Reusable Uniformization Foundation (`PaperLib`)

| Module | Contents & Role |
| :--- | :--- |
| [`PaperLib/Probability/MarkovProcess/CountableUniformization.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/MarkovProcess/CountableUniformization.lean) | Countable-state bounded-rate uniformization (`IsBoundedRateGenerator`, `countableUniformizedKernel`, `countableUniformizedProcess`), path regularity and hitting times, Stroock–Varadhan martingale problem, and bounded/nonnegative stopped Dynkin formulas (`stopped_dynkin_of_bdd`, `stopped_dynkin_of_nonneg`). |

### Paper Formalization (`Papers/arxiv_2609_06881/`)

Root entry module: [`Papers/arxiv_2609_06881.lean`](Papers/arxiv_2609_06881/).

| Module | Source Labels | Key Declarations |
| :--- | :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2609_06881/Defs.lean) | `\label{eq:SEDr_dec}`–`\label{lem:SED_agrees}`, `\label{lem:lyap_subgeom_drift}` | `rStar`, `sedDecision`, `sedOptimalSet`, `uVal`, `lem_sed_agrees`, `lem_number_approximation`, `sedRateKernel`, `sedGenerator`, `lyapunovPhi`, `lem_lyap_subgeom_drift`, `betaBound`, `gammaBound`. |
| [`ConcentrationAndExcursion.lean`](Papers/arxiv_2609_06881/ConcentrationAndExcursion.lean) | `\label{eq:def_alpha_k}`, `\label{eq:p_bnd_t0}` | `alphaThresh`, `safetyRadius`, `mm1ReachProb`, `mm1Scale`, `vStar`, `lem_copulas`, `ville_supermartingale_exists_ge`, `poissonMeasure_real_Ici_self_ge_half`. |
| [`SystemSpace.lean`](Papers/arxiv_2609_06881/SystemSpace.lean) | `ModelDescription.tex`, `Appendix.tex` | Marked Poisson uniformization probability space `(SystemSample, systemMeasure)`, `epochFiltration`, `shiftSample`, `restartSample`, `epochArrivals`, stopped arrival martingales. |
| [`SEDProcess.lean`](Papers/arxiv_2609_06881/SEDProcess.lean) | `\label{eq:Q_discrete_drift_op}`, `\label{eq:def_first_entrance_time}` | `sedUniformizedKernel`, `sedEpochChain`, `sedQueueProcess`, `sedEntranceTime`, `sedBusyReturnTime`, renewal-restart identities. |
| [`SEDStability.lean`](Papers/arxiv_2609_06881/SEDStability.lean) | `\label{lem:dynkin}`, `\label{cor:stab_cond}` | `lem_dynkin_bdd`, `lem_dynkin`, `lem_hitting_time_finite_moments`, `sedUniformizedKernel_isIrreducible`, `cor_stab_cond`. |
| [`SEDHitting.lean`](Papers/arxiv_2609_06881/SEDHitting.lean) | `\label{lem:martingale}`, `\label{lem:hitting_probability}` | `sedEmbeddedKernel`, `expLyapunovW`, `sedStoppedW`, `lem_martingale`, `lem_hitting_probability`. |
| [`SEDBusyOverflow.lean`](Papers/arxiv_2609_06881/SEDBusyOverflow.lean) | `\label{eq:bnd_empty_before_arr}`, `\label{lem:overflow_bp}` | `emptyProbP_le_hit_zero_before_boundary`, `lem_overflow_bp`. |
| [`SEDMoments.lean`](Papers/arxiv_2609_06881/SEDMoments.lean) | `\label{lem:bnd_hit_0B}` | `ae_sedEntranceTime_zero_union_boundarySetB_ne_top`, `lem_bnd_hit_0B`. |
| [`LASEDModel.lean`](Papers/arxiv_2609_06881/LASEDModel.lean) | `\label{alg:LASED}`, `\label{eq:alg_updates}` | `LasedSummary`, `initLasedSummary`, `updateLasedSummary`, `singleEpisodeRun`, `singleEpisodeEndEpoch`, FCFS service-duration telescoping, forced-exploration and exploitation-only decompositions. |
| [`LASEDEpisodes.lean`](Papers/arxiv_2609_06881/LASEDEpisodes.lean) | `\label{alg:LASED}`, `\label{eq:dep_geq_alpha}` | `exploitChain_eq_sedEpochChain`, `lasedEpisodePair`, `episodeStartEpoch`, `lasedSummaryAt`, `lasedRBar`, `min_lasedCumDepartures_ge`. |
| [`LASEDFiltration.lean`](Papers/arxiv_2609_06881/LASEDFiltration.lean) | `\label{sec:exploration}`, `Appendix.tex` | `episodeFiltration`, joint uncurried measurability of episode observables, `condExp_singleEpisode_eq_integral`. |
| [`LASEDRegretSplit.lean`](Papers/arxiv_2609_06881/LASEDRegretSplit.lean) | `\label{eq:regret_split}`, `\label{eq:E_regret_split}` | `episodeRegret`, `lasedRegret`, `lasedQueueProcess`, `explrEvent`, `misEvent`, `ovfEvent`, `ovfEvent_iff_continuous_queue`, `lasedRegret_le_sum_events`, `integral_lasedRegret_le`. |
| [`SEDBusyReturnMoments.lean`](Papers/arxiv_2609_06881/SEDBusyReturnMoments.lean) | `\label{lem:E_B_bnd}`, `\label{eq:bnd_B_squared_final}` | `ae_sedEntranceTime_zero_ne_top`, `ae_episodeStartEpoch_ne_top`, `lem_E_B_bnd`, `integrable_sedBusyEpochTime_and_sq`. |
| [`EstimationConcentration.lean`](Papers/arxiv_2609_06881/EstimationConcentration.lean) | `\label{lem:rhat_subexp}`, `\label{lem:est_error}` | `expServiceMartingale`, `martingale_expServiceMartingale`, `lem_rhat_subexp`, `lem_est_out_of_range`, `lem_est_error`. |
| [`EpisodeExcursion.lean`](Papers/arxiv_2609_06881/EpisodeExcursion.lean) | `\label{app:proof_lem_at_least_one_departure}` | `probReal_sed_excursion_ge` ($M/M/1$ harmonic-scale excursion lower bound). |
| [`EpisodeTermination.lean`](Papers/arxiv_2609_06881/EpisodeTermination.lean) | `\label{eq:def_good_episode}` | `ae_singleEpisodeEndEpoch_ne_top`, `goodEpisodeEvent`, `measurableSet_goodEpisodeEvent_episodeFiltration`. |
| [`ExplorationBound.lean`](Papers/arxiv_2609_06881/ExplorationBound.lean) | `\label{lem:at_least_one_departure}`, `\label{lem:exploration}` | `lem_at_least_one_departure`, `lem_exploration`. |
| [`MainRegretOverflow.lean`](Papers/arxiv_2609_06881/MainRegretOverflow.lean) | `\label{lem:overflow}`, `\label{eq:def_inf_sup_p_xi_theta}` | `thetaStar`, `pStar`, `xiStar`, `lem_overflow_inter`, `lem_overflow_cond`, `lem_overflow`, `lem_overflow_exists`. |
| [`MainRegretArrivals.lean`](Papers/arxiv_2609_06881/MainRegretArrivals.lean) | `\label{lem:bnd_arrivals_episode}` | `alphaThresh_one`, `integrable_episodeArrivals_and_sq`, `uniform_episodeArrivals_sq_bound`, `lem_bnd_arrivals_episode_filtration`, `lem_bnd_arrivals_episode`. |
| [`MainRegret.lean`](Papers/arxiv_2609_06881/MainRegret.lean) | `\label{thm:regret_ub}` | `thm_regret_ub`, `thm_regret_ub_nonvacuous`, `erratum_disagree_ql_ratio`, `erratum_uValCandidates_empty`, `erratum_init_rBar_notMem_Icc`, `erratum_overflow_floor_ineq`. |

## Key Formalized Theorems & Verification

- **`Papers.arxiv_2609_06881.thm_regret_ub`** (`MainRegret.lean`): Under `0 < μMin < μMax`, `μ₁, μ₂ ∈ ℚ ∩ (μMin, μMax)`, subcritical arrival rate `0 < lam < μ₁ + μ₂`, and exploration threshold `alphaThresh k = ⌈(ln (k + 1))^4⌉₊`, the expected cumulative LASED regret `∫ ω, (lasedRegret μMin μMax alphaThresh (rStar μ₁ μ₂) n ω : ℝ) ∂(systemMeasure lam μ₁ μ₂)` is uniformly bounded across all `n` and converges to a finite limit as `n → ∞`.
- **`Papers.arxiv_2609_06881.thm_regret_ub_nonvacuous`** (`MainRegret.lean`): Jointly satisfies all hypotheses and conclusions of `thm_regret_ub` on the heterogeneous concrete system `(lam = 1, μ₁ = 1, μ₂ = 3/2, μMin = 1/2, μMax = 2)`.
- **`Papers.arxiv_2609_06881.erratum_*`** (`MainRegret.lean`): Four `0-sorry` standard-Lean-axioms theorems confirming the repairs and counterexamples detailed in [Formalization Notes](#formalization-notes).

## Formalization Notes

This note documents minor discrepancies identified in the source preprint *Learning Adaptive SED for heterogeneous load balancing* (`arXiv:2609.06881v1`) during Lean 4 formalization, all of which are repairable and leave the main regret bound intact. Each discrepancy is backed by a formal `0-sorry` standard-Lean-axioms counterexample theorem in `namespace Papers.arxiv_2609_06881` inside `MainRegret.lean`.

1. **Missing boundary-tie disjunct in `\eqref{eq:disagree_ql_ratio}` (`ModelDescription.tex:44-50`, `arXiv:2609.06881v1`)**
   - **Discrepancy**: Equation `\eqref{eq:disagree_ql_ratio}` writes
     `D_{\mathrm{SED}(\hat{r})}(q) \notin \mathcal{D}_{\mathrm{SED}(r)}(q) \iff \bigl(\frac{q_2+1}{q_1+1} - r\bigr)\bigl(\frac{q_2+1}{q_1+1} - \hat{r}\bigr) < 0`.
     Under server-1 tie breaking (`\eqref{eq:SEDr_dec}`), whenever `(q_2 + 1)/(q_1 + 1) = \hat{r} < r`, the approximate policy routes to server 1 even though only server 2 is optimal for `\mathrm{SED}(r)`, while the product equals `0` rather than being strictly negative.
   - **Formal counterexample & repair**: `Papers.arxiv_2609_06881.erratum_disagree_ql_ratio` (`MainRegret.lean`) witnesses this at `r = 2`, `rHat = 1`, `q = (0, 0)`. The exact equivalence `sedDecision_notMem_sedOptimalSet_iff` (`Defs.lean`) includes the equality-boundary disjunct, and `\label{lem:SED_agrees}` (`lem_sed_agrees`) holds unchanged.

2. **Empty candidate minimum in `\eqref{eq:def_u_M}` at `(r, m) = (1, 0)` (`ModelDescription.tex:60-66`, `arXiv:2609.06881v1`)**
   - **Discrepancy**: Equation `\eqref{eq:def_u_M}` defines `u_r(m)` as the minimum of `|(q_2+1)/(q_1+1) - r|` over `q_1, q_2 ∈ {0, …, m}` satisfying `q_2 + 1 ≠ r(q_1 + 1)`. At `(r, m) = (1, 0)`, the only candidate `(0, 0)` lies on `q_2 + 1 = 1 · (q_1 + 1)`, so the candidate set is empty.
   - **Formal counterexample & repair**: `Papers.arxiv_2609_06881.erratum_uValCandidates_empty` (`MainRegret.lean`) proves `uValCandidates 1 0 = ∅`. Setting `uVal 1 0 := 1` (`Defs.lean`) preserves `uVal_pos`, `uVal_antitone`, `tendsto_uVal_atTop`, and `lem_sed_agrees`.

3. **Initial `\bar{r}_1` need not lie in `[r_{\min}, r_{\max}]` (`\label{alg:LASED}` line 3, `RegretBound.tex:17`; `Appendix.tex:1813`, `Appendix_RegretUB.tex:73`, `arXiv:2609.06881v1`)**
   - **Discrepancy**: `\label{alg:LASED}` initializes `\bar{r}_1 = (r_{\max} - r_{\min}) / 2`, whereas `Appendix.tex:1813` and `Appendix_RegretUB.tex:73` assert `\bar{r}_k ∈ [r_{\min}, r_{\max}]` for all episodes `k ≥ 1`. Whenever `μ_max < 3 μ_min`, `(r_max - r_min)/2 < r_min`.
   - **Formal counterexample & repair**: `Papers.arxiv_2609_06881.erratum_init_rBar_notMem_Icc` (`MainRegret.lean`) verifies `(initLasedSummary 2 3).rBar ∉ Set.Icc (rMinParam 2 3) (rMaxParam 2 3)` (`5/12 < 2/3`). Because episode `k = 1` always starts with `N_1^{(1)} = N_2^{(1)} = 0 < 1 = \alpha(1)` (`alphaThresh_one`) and thus triggers forced exploration (`LASEDRegretSplit.lean`), exploitation never uses `\bar{r}_1`; clipped updates guarantee `lasedRBar_mem_Icc` for all `k ≥ 2` (`LASEDEpisodes.lean`), so `lem_overflow`, `lem_bnd_arrivals_episode`, and `thm_regret_ub` hold with no change to the algorithm or main theorem.

4. **Sign error in the floor-shift exponent in `Appendix_RegretUB.tex:58-60` (`arXiv:2609.06881v1`)**
   - **Discrepancy**: `Appendix_RegretUB.tex:58-60` bounds `p_*^{-1} \exp(-\theta_* (m(k) - \xi_*)) ≤ p_*^{-1} \exp(\theta_* (\xi_* - 1)) \exp(-\theta_* c_1 \ln k)`. Because `m(k) = ⌊c_1 \ln k⌋ ≤ c_1 \ln k < c_1 \ln k + 1`, the inequality is strictly reversed for every `k ≥ 1` and `c_1 > 0`.
   - **Formal counterexample & repair**: `Papers.arxiv_2609_06881.erratum_overflow_floor_ineq` (`MainRegret.lean`) proves the strict reverse inequality for all valid system parameters and `k ≥ 1`. Using the valid lower bound `c_1 \ln k - 1 < ⌊c_1 \ln k⌋` yields the valid constant `\exp(\theta_* (\xi_* + 1))` (`ovf_prob_asymptotic` in `MainRegret.lean`), preserving the `k^{-3}` overflow bound and `thm_regret_ub`.
