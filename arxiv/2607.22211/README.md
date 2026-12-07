# Closed-Loop Generative Selection: Convergence, Memory, and Noisy Oracles (`arXiv:2607.22211v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Closed-Loop Generative Selection: Convergence, Memory, and Noisy Oracles*
- **Author(s)**: Konstantin Fackeldey, Christof Schütte
- **Copyright**: Copyright © 2026 Konstantin Fackeldey, Christof Schütte (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.22211 (`arXiv:2607.22211v1`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory formalizes the mathematical definitions, propositions, lemmas, theorems,
corollaries, algorithms, and proofs of `paper-FINAL-for-SubmissionArxiv.tex`
(`arXiv:2607.22211v1`), inside `namespace Papers.arxiv_2607_22211` on canonical `Mathlib`,
`TauCeti`, and `PaperLib` carriers. All formalized theorems and counterexamples are proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Empirical benchmarks, simulation tables, and figure-only plot discussions (§4.4 numerical plot
discussion, §5.3 empirical profiles, §6.2 numerical Pareto plots, §7.1 empirical noise
tables, and §8 open research directions) are outside theorem-proof scope; the analytical table
in Example 4.20 (`bottleneck_table_bounds`) and numerical verification in Table 1
(`nmExample_firstPeakDepth`) are formally proved. Several source claims that fail literally under
the paper's standing assumptions are shown not to hold as stated via counterexample and proved in
sharp amended form (see [`## Formalization Notes`](#formalization-notes)).

## Module Map

- [Papers/arxiv_2607_22211.lean](Papers/arxiv_2607_22211/): top-level umbrella module exporting
  all submodules below.
- [Framework.lean](Papers/arxiv_2607_22211/Framework.lean) (`§§2.1–2.3`): population state space `Population`, fitness levels
  and absorbing targets (`optimalFitness`, `targetSet`, `numLevels`, `levelVal`, `targetLevel`,
  `levelNat`), elitism (`IsTopN`, `defaultTopN`), kernel transitions (`stepPMF`, `HasUniformFloor`,
  `GenKernelSpace`), the augmented Markov chain (`augmentedChainLaw`, `isMarkovChain_augmentedChain`),
  and the general adaptive history path law (`adaptivePathLaw`).
- [OneMaxModel.lean](Papers/arxiv_2607_22211/OneMaxModel.lean) (`§2.4`): `OneMax` benchmark on `Fin n → Bool`, exact
  binomial level and escape-set cardinalities (`card_levelSet_oneMax`, `card_escapeSet_oneMax`),
  product marginal probability kernels (`oneMaxSingleKernel`, `oneMaxWindowKernel`,
  `oneMaxFullKernel`, `oneMaxUniformKernel`), uniform floor bounds, and a concrete `Fin 3 → Bool`
  witness.
- [Baseline.lean](Papers/arxiv_2607_22211/Baseline.lean) (`§§3.1–3.2`): baseline convergence (`base_conv_adaptive`,
  `base_conv_static`), geometric-tail and inhomogeneous filtered sojourn domination lemmas
  (`geometric_tail_hittingTime`, `inhomogeneous_sojourn_le`, `layered_hittingTime_bound`),
  static and pool-dependent layered hitting-time bounds (`base_htb_pool_dependent`,
  `base_htb_static`), and `landscapeDifficulty`.
- [Hypervolume.lean](Papers/arxiv_2607_22211/Hypervolume.lean) (`§3.3`): Lebesgue hypervolume (`hypervolume`,
  `popHypervolume`, `hypervolume_mono`, `hypervolume_lt_insert_of_not_dominated`), hypervolume
  elitism (`IsHVTopN`, `defaultHVTopN`), compiling counterexamples to literal Theorem 3.12,
  sharp replacement repair (`hv_conv_and_htb`, `hv_conv_and_htb_window`), monotone memory
  hierarchy transfer, and the Pareto non-domination rank variant.
- [FullMemory.lean](Papers/arxiv_2607_22211/FullMemory.lean) (`§4.1`): full-memory history process (`historyProcess`,
  `fullMemoryPathLaw`, `isMarkovChain_historyProcess`), convergence (`full_conv`), full-memory
  layered bound (`full_htb`), baseline comparison (`full_htb_le_uniformBaseline`), and online
  regret-to-sojourn conversion (`regret_to_sojourn_fullMemory`, summability of $O(s^{-1-\delta})$
  vs. non-summability of $s^{-1/2}$).
- [WindowMemory.lean](Papers/arxiv_2607_22211/WindowMemory.lean) (`§§4.2–4.4`): sliding-window chain (`windowProcess`,
  `windowPathLaw`, `isMarkovChain_windowProcess`), $m = 1$ reduction
  (`windowPathLaw_one_eq_staticChainLaw`), convergence and layered bound (`window_conv`,
  `window_htb`), monotone learning (`IsMonotoneLearner`), counterexample to literal
  expected-hitting-time monotonicity and positive single-transient-level exactness, monotone chain
  and window hierarchy (`monotone_chain_windowEscapeProb`, `memory_hierarchy_layeredBound`,
  `tendsto_windowLayeredBound`), and `memoryAdjustedDifficulty`.
- [MemoryHierarchyBridge.lean](Papers/arxiv_2607_22211/MemoryHierarchyBridge.lean) (§4.4, Theorem 4.21): bridges
  `FullMemory` (`full_htb`, `fullBatchEscapeProb`) to `WindowMemory` (`limitBatchEscapeProb`,
  `windowBatchEscapeProb`, `uniformBaselineEscapeProb`) via both the 6-stage limit-dominant theorem
  `memory_hierarchy_fullMemory_bridge` and the tail-restricted growing-window hierarchy
  `tailFull_hierarchy_of_growingWindow`, while disproving literal `F t h = Gfam (t + 1) h` under
  Definition 4.4's `inf_{t ≥ 0}` (`exists_counterexample_literal_fullMemory_vs_windowHierarchy`).
- [ProfileAnalysis.lean](Papers/arxiv_2607_22211/ProfileAnalysis.lean) (`§4.3–§6.1`): saturation model (`satProb`),
  sojourn saturation (`satSojournSeries`, `tendsto_satSojournSeries`, counterexample refuting
  limit $1 / p_k^\infty$), bottleneck table (`bottleneck_table_bounds`) and relief
  (`tendsto_inv_satProb`), learning-profile exit time (`profileExitTime`), marginal sign law and
  unimodal optimality (`firstPeakDepth_isGlobalMin`), bias–variance profiles
  (`biasVarProfile_unimodal_of_lt`, `nmExample_firstPeakDepth`), counterexamples to literal
  Corollaries 5.7 and 5.9, and `evalCost_mono` / `evalCost_strictMono`.
- [NonMonotone.lean](Papers/arxiv_2607_22211/NonMonotone.lean) (`§§5.1–5.2`): within-level window compositions
  (`profileWindowSet`, `strictProfileWindowSet`), literal level-$k$ learning profile
  (`learningProfile`), inhomogeneous sojourn domination and non-monotone layered bound (`nm_sojourn`,
  `nm_exit`, strict improvement `profileExitTime_learningProfile_lt_inv_windowBatchEscapeProb`),
  exactness under composition-homogeneity and per-level positive single-proposal escape
  (`nm_exact_sojourn`, `nm_exact`), monotone recovery (`nm_recover_from_profile_mono`), and
  structural refutations of non-strict window nesting, `HasSharedProfile` finite-depth collapse,
  and uniform-positivity vs. `NoLevelSkipping` incompatibility (`profileWindowSet_anti`,
  `learningProfile_mono_in_j`, `not_hasSharedProfile_of_strictAnti`,
  `isCompositionHomogeneous_const`, `not_noLevelSkipping_of_uniformPositivity`,
  `hasSharedProfile_mono_in_j`, `hasSharedProfile_optimal_depth_eventually_const`,
  `not_hasSharedProfile_optimal_depth_of_strictMonoOn`).
- [NonMonotoneAdaptive.lean](Papers/arxiv_2607_22211/NonMonotoneAdaptive.lean) (`§§5.1–5.2`, repaired strict-profile and
  level-adaptive theory): disjoint reachable window sets (`disjoint_strictProfileWindowSet`),
  `strictLearningProfile`, `effectiveLearningProfile`, `levelSojournTarget`, sharp non-monotone
  sojourn/exit/exactness (`strict_nm_sojourn`, `strict_nm_exit`, `strict_nm_exact_sojourn`,
  `strict_nm_exact`), constructive profile realization (`HasStrictSharedProfile`,
  `exists_strictSharedProfile_realizing`), marginal value of memory (`nm_margin_shared`), and
  level-adaptive memory dominance (`levelAdaptiveKernel`, `levelAdaptivePathLaw`,
  `levelAdaptive_conv`, `levelAdaptive_nm_exit`, `levelAdaptive_dominates_fixed`,
  `levelAdaptive_strict_dominates_fixed`).
- [EvaluationAndNoisy.lean](Papers/arxiv_2607_22211/EvaluationAndNoisy.lean) (`§§6.1–6.2`): evaluation counts (`evalCount`,
  `expected_evalCount_le_poolDependent`, `expected_evalCount_le_static`), minimal budget
  (`minbudget_evalCost_mono`, `pareto_frontier_eval_round`), and coupled EM-SGS (`EmsgsState`,
  `emsgsCoupledPathLaw`, `emsgsRealizedProposal`, `emsgsCoupledCache`, `distinctEvalCount`,
  `earlyStopRounds`, `prop_emsgs`, `prop_emsgs_optimal_depth`, `prop_emsgs_strict`,
  `prop_emsgs_strict_optimal_depth`).
- [NoisyClosedLoop.lean](Papers/arxiv_2607_22211/NoisyClosedLoop.lean) (`§§7.1–7.2`): coupled price of noise
  (`price_of_noise_subgaussian`), $\varepsilon$ double entry (`topLevelCertGap`,
  `topLevelCertGap_discrete_and_optimal`, `topLevelCertGap_continuous_worstCase`), R-EM-SGS cache
  and sequential certification loop (`cacheRecordQuery`, `remsgsInitCache`, `remsgsIncumbent`,
  `remsgsCertifyLoop`, `remsgsCertifyLoop_stop_witness`, `remsgsRoundStep`,
  `remsgsAdaptiveStepPMF`, `remsgsRun`, `remsgs_anytime_false_stop_scaled_le`,
  `remsgs_multiRound_false_stop_le`, `remsgs_complete_at_cap`, `remsgsRun_false_stop_le`,
  `remsgsRun_complete_singleton_at_cap`), heavy-tailed closed-loop price of noise
  (`price_of_noise_finiteVariance_mom`, `price_of_noise_fractionalMoment`,
  `price_of_noise_signTest`), robust scale diagnostics (`iqr`, `mad`, `heavyTailRatio`), and
  canonical `TauCeti.Probability.Quantile` fitness (`quantile_add_noise_eq`,
  `quantile_add_noise_le_iff`, `quantile_objective_conv_and_htb`).
- [HeavyTailedEstimators.lean](Papers/arxiv_2607_22211/HeavyTailedEstimators.lean) (`§7.1–§7.2`): sub-Gaussian Hoeffding
  replication (`lcb`, `ucb`, `prop_rep_threshold`, `prop_rep_lcb_certify`, `prop_rep_ordering`,
  `prop_rep_ordering_union_and_lcb_ucb`, counterexample `exists_counterexample_prop_rep_pair_ordering`)
  and heavy-tailed sample-mean, median-of-means, truncated-mean/Bernstein, and median-sign-test
  bounds (`prop_heavy_subgaussian`, `prop_heavy_finiteVariance_mom`,
  `prop_heavy_fractionalMoment_mom`, `prop_heavy_fractionalMoment_bernstein`,
  `prop_heavy_signTest`).
- [JointWitnesses.lean](Papers/arxiv_2607_22211/JointWitnesses.lean): concrete intended-domain joint witnesses across
  `OneMax` ($\{0, 1\}^3$), non-monotone strict/exact 3-level chains (including multi-level
  no-skipping `nm_exact`, `strict_nm_exact`, `prop_emsgs_optimal_depth`, and
  `prop_emsgs_strict_optimal_depth`), 2-objective hypervolume (`Fin 3` into `Fin 2 → ℝ`), and
  Rademacher-noisy R-EM-SGS loop certification.

## Formalization Notes

This note records statements in `paper-FINAL-for-SubmissionArxiv.tex`
(`arXiv:2607.22211v1`) whose literal formulations admit counterexamples under the paper's standing
assumptions, together with the counterexample theorems and amended theorems proved under standard
Lean axioms in `Papers/arxiv_2607_22211/`.

1. **Hypervolume target definition and union-gain escape set (§3.3, Theorem 3.12, `paper-FINAL-for-SubmissionArxiv.tex:846-899`, `arXiv:2607.22211v1`)**:
   - *Source claim*: Defines $\mathcal{N}_\varepsilon^{\mathrm{HV}} = \{P \in \Omega_N : \mathcal{H}(P) \ge \mathcal{H}^* - \varepsilon\}$ with $\mathcal{H}^* = \mathcal{H}(\mathcal{X})$, partitions $\mathcal{H}^* - (\mathcal{H}^* - \varepsilon)$ into bands, and sets $A_k^+(\mathrm{HV}) = \{y \in \mathcal{X} : \mathcal{H}(P \cup \{y\}) \ge \mathcal{H}(P) + \Delta f_k\}$, stating in Theorem 3.12 that any proposal $y \in A_k^+(\mathrm{HV})$ forces $\ell^{\mathrm{HV}}(P_{t+1}) \ge k + 1$.
   - *Counterexamples*:
     - **Target emptiness**: Under strict reference dominance $r < \Phi(x)$ and uniform positivity, $\mathcal{H}^* = \mathcal{H}(\mathcal{X})$ need not be $\varepsilon$-attainable by size-$N$ populations when the Pareto front has more than $N$ mutually non-dominated points. In `Papers.arxiv_2607_22211.exists_counterexample_hv_target_empty` (`Hypervolume.lean`), $X = \{0, 1\}$, $N = 1$, $r = 0$, $\Phi(0) = (2, 1)$, $\Phi(1) = (1, 2)$, $\varepsilon = 1/2$ gives $\mathcal{H}^* = 3$ while $\mathcal{H}(P) = 2$ for every $P \in \Omega_1$, so $\mathcal{N}_{1/2}^{\mathrm{HV}} = \emptyset$ and the hitting time is $\infty$ with probability $1$.
     - **Union gain without size-$N$ replacement gain**: Even when the target is attainable ($H_{\mathrm{target}} = \max_{P \in \Omega_N} \mathcal{H}(P)$), adding $y$ to $P \cup \{y\}$ can raise $\mathcal{H}(P \cup \{y\})$ without any size-$N$ subset $Q \subseteq P \cup \{y\}$ achieving that gain. In `Papers.arxiv_2607_22211.exists_counterexample_hv_union_gain_without_replacement_gain` (`Hypervolume.lean`), $X = \mathrm{Fin}\,4$, $N = 2$, $r = 0$, $\Phi = ((3,1), (1,3), (2,2), (3,3))$, $P_0 = \{0, 1\}$ has $\mathcal{H}^* = \max_{P \in \Omega_2} \mathcal{H}(P) = 9$, $\mathcal{H}(P_0) = 5$, and $\mathcal{H}(P_0 \cup \{2\}) = 6$, yet every size-$2$ subset $Q \subseteq P_0 \cup \{2\}$ has $\mathcal{H}(Q) = 5$.
   - *Repair*: `hv_conv_and_htb` and `hv_conv_and_htb_window` (`Hypervolume.lean`) use the replacement escape set `hvReplacementEscapeSet` (existence of a size-$N$ subset $Q \subseteq P \cup \{y\}$ crossing band $k + 1$) relative to an attainable target hypervolume $H_{\mathrm{target}}$ (for example `optimalPopHypervolume r Φ N - ε` via `hvTargetSet_optimalPopHypervolume_nonempty`).

2. **Literal expected hitting-time monotonicity under Assumption 6 (§4.3, Theorem 4.16, `paper-FINAL-for-SubmissionArxiv.tex:1209-1231`, `arXiv:2607.22211v1`)**:
   - *Source claim*: Theorem 4.16 proves $q_k^m \ge q_k^{m-1}$ and $p_k^m \ge p_k^{m-1}$ under Assumption 6 and concludes that $\mathbb{E}[\tau_\varepsilon \mid m\text{-step}] \le \mathbb{E}[\tau_\varepsilon \mid (m-1)\text{-step}]$.
   - *Counterexample*: Monotonicity of worst-case escape infima and layered upper bounds does not force ordering of the actual expected hitting times across multi-level trajectories when higher probability of jumping into a slower intermediate level offsets improved worst-case exit bounds. `Papers.arxiv_2607_22211.exists_counterexample_monotoneLearner_expected_hittingTime` (`WindowMemory.lean`) constructs a $4$-state chain on `Fin 4` ($N = 1$, $M = 1$, $\varepsilon = 0$, $\alpha = 1/16$) satisfying `IsMonotoneLearner`, where the $1$-step chain reaches the optimum strictly faster in expectation than the $2$-step chain.
   - *Repair*: `windowSingleEscapeProb_mono` and `windowLayeredBound_anti` (`WindowMemory.lean`) establish monotonicity of $q_k^m$, $p_k^m$, and the layered upper bound $\sum_k 1 / p_k^m$; `expected_hittingTime_anti_of_single_transient_level` proves exact expected hitting-time monotonicity in the single-transient-level / level-constant regime.

3. **Saturation sojourn limit (§4.3, Proposition 4.19(a), `paper-FINAL-for-SubmissionArxiv.tex:1278-1283`, `arXiv:2607.22211v1`)**:
   - *Source claim*: States that as $m \to \infty$, $\mathbb{E}[\tau_{k+1} - \tau_k] = A_k(m) + B_k(m) / p_k^m \to 1 / p_k^\infty$.
   - *Counterexample*: Because the transient sum $A_k(m) = \sum_{s=0}^{m-1} \prod_{j=0}^{s-1} (1 - p_k^j)$ retains early rounds where $p_k^j < p_k^\infty$, the limit as $m \to \infty$ is $\sum_{s=0}^\infty \prod_{j=0}^{s-1} (1 - p_k^j) > 1 / p_k^\infty$ whenever $p_k^0 < p_k^\infty$. `Papers.arxiv_2607_22211.satSojournSeries_not_tendsto_inv_pInf` (`ProfileAnalysis.lean`) proves this for $M = 1$, $q_k^0 = 1/10$, $q_k^\infty = 9/10$, $c_k = 1$.
   - *Repair*: `tendsto_satSojournSeries` (`ProfileAnalysis.lean`) proves convergence to $\sum_{s=0}^\infty \prod_{j=0}^{s-1}(1 - p_k^j)$, together with `inv_lt_tsum_tailProd` establishing the strict inequality $> 1 / p_k^\infty$ whenever $p_k^0 < p_k^\infty$.

4. **Growing-history full-memory vs. finite-window hierarchy under Definition 4.4 (§4.4, Theorem 4.21, `paper-FINAL-for-SubmissionArxiv.tex:1366-1387`, `arXiv:2607.22211v1`)**:
   - *Source claim*: States the memory-hierarchy chain $\sum_k 1 / p_k^\infty \le \dots \le \sum_k 1 / p_k^m \le \dots \le \sum_k 1 / p_k^1 \le \sum_k 1 / p_k^0$ comparing full memory (Definition 4.4, Theorem 4.5) to finite-window learners $G^m$ (`IsMonotoneLearner`).
   - *Counterexample*: When a full-memory learner matches the finite-window family along growing trajectories via $F_t(h) = G^{t+1}(h)$, taking the global infimum $\inf_{t \ge 0}$ in Definition 4.4 includes the $t = 0$ startup round, forcing $q_k^\infty(F) \le q_k^1$. Consequently, if $q_k^1 < q_k^2$, the leftmost inequality reverses strictly even when `HasFullUniformPositivity`, `HasWindowUniformPositivity`, and `IsMonotoneLearner` all hold (`Papers.arxiv_2607_22211.exists_counterexample_literal_fullMemory_vs_windowHierarchy` on `Fin 3` in `MemoryHierarchyBridge.lean`).
   - *Repair*: `MemoryHierarchyBridge.lean` proves the 6-stage chain `memory_hierarchy_fullMemory_bridge` under limit-dominance `IsFullWindowLimitDominant` linking `FullMemory.full_htb` to `fullBatchEscapeProb`, `limitBatchEscapeProb`, `windowBatchEscapeProb`, and `uniformBaselineEscapeProb`, and proves `tailFull_hierarchy_of_growingWindow` showing that restricting the full-memory infimum to tails $t \ge m - 1$ (`tailFullSingleEscapeProb`, `asympFullSingleEscapeProb`) recovers the monotone hierarchy for `F t h = Gfam (t + 1) h` at every $m \ge 1$.

5. **Recovery of $m_k^\star = \infty$ under weak monotonicity (§5.2, Corollary 5.7, `paper-FINAL-for-SubmissionArxiv.tex:1740-1746`, `arXiv:2607.22211v1`)**:
   - *Source claim*: States that if $\rho_k(\cdot)$ is non-decreasing ($\rho_k(m+1) \ge \rho_k(m)$), then $m_k^\star = \min\{m \ge 1 : \rho_k(m+1) \le \rho_k(m)\} = \infty$.
   - *Counterexample*: Whenever $\rho_k$ is non-decreasing with a flat step $\rho_k(m_0 + 1) = \rho_k(m_0)$ (such as a constant profile), $m_k^\star \le m_0 < \infty$. `Papers.arxiv_2607_22211.exists_monotone_firstPeakDepth_ne_top` (`ProfileAnalysis.lean`) exhibits $\rho \equiv 1/2$, which is non-decreasing yet has `firstPeakDepth ρ = 1 ≠ ⊤`.
   - *Repair*: `profileExitTime_antitoneOn_of_monotoneOn` and `nm_recover_from_profile_mono` (`ProfileAnalysis.lean`, `NonMonotone.lean`) prove that $T_k(\cdot)$ is non-increasing on $[1, \infty)$ under weak monotonicity, and `firstPeakDepth_eq_top_of_strictMonoOn` proves $m_k^\star = \infty$ under strict monotonicity.

6. **Strict inequality criterion in adaptive depth dominance (§5.2, Corollary 5.9, `paper-FINAL-for-SubmissionArxiv.tex:1830-1848`, `arXiv:2607.22211v1`)**:
   - *Source claim*: States strict inequality $\sum_k T_k(m_k^\star) < \sum_k T_k(m^\star)$ whenever the first-peak depths $m_k^\star$ are not all equal.
   - *Counterexample*: When a profile ties at its minimum ($T_1(1) = T_1(2)$ because $\rho_1(1) = \rho_1(2)$), two levels can have distinct first-peak depths $m_1^\star = 1 \ne 2 = m_2^\star$ while fixed depth $m^\star = 2$ simultaneously minimizes both levels and yields equality $\sum_k T_k(m_k^\star) = \sum_k T_k(m^\star)$. `Papers.arxiv_2607_22211.exists_biasVar_tied_peak_equal_adaptive_vs_fixed` (`ProfileAnalysis.lean`) constructs a two-level clamped bias–variance instance verifying `firstPeakDepth ρ₁ = 1 ≠ 2 = firstPeakDepth ρ₂` with $T_1(1) + T_2(2) = T_1(2) + T_2(2)$.
   - *Repair*: `sum_profileExitTime_adaptive_lt_of_no_common_min`, `sum_profileExitTime_adaptive_lt_of_unique_mins` (`ProfileAnalysis.lean`), and `levelAdaptive_dominates_fixed` / `levelAdaptive_strict_dominates_fixed` (`NonMonotoneAdaptive.lean`) establish weak dominance in general and strict inequality when no single fixed depth minimizes all levels simultaneously (or when per-level minimizers are unique and not all equal).

7. **Two-molecule ordering sample-complexity constant (§7.1, Proposition 7.1, `paper-FINAL-for-SubmissionArxiv.tex:2194-2205`, `arXiv:2607.22211v1`)**:
   - *Source claim*: Proposition 7.1 states that $r \ge 2 \sigma^2 \gamma^{-2} \ln(2 / \delta)$ independent queries per molecule suffice to order two molecules separated by true mean gap $\gamma = \mu_1 - \mu_2 > 0$ with error probability $\le \delta$.
   - *Counterexample*: With $r$ queries per molecule, the difference of sample means $\widehat\varphi_r(x_1) - \widehat\varphi_r(x_2)$ has variance proxy $2 \sigma^2 / r$ (assuming independence) or requires half-gap $\gamma / 2$ per molecule (union bound), whereas $2 \sigma^2 \gamma^{-2} \ln(2 / \delta)$ only ensures $c_r(\delta) \le \gamma$. `Papers.arxiv_2607_22211.exists_counterexample_prop_rep_pair_ordering` (`HeavyTailedEstimators.lean`) constructs two independent Rademacher-noisy sequences of length $r = 10$ with $\sigma = 1$, $\gamma = 1$, $\delta = 3/200$ satisfying $2 \sigma^2 \gamma^{-2} \ln(2 / \delta) \le 10$, for which the empirical ordering error probability is $21700 / 1048576 > 3 / 200 = \delta$.
   - *Repair*: `prop_rep_threshold` (single-threshold decisions at $r \ge 2 \sigma^2 \gamma^{-2} \ln(2 / \delta)$), `prop_rep_lcb_certify`, `prop_rep_ordering` (independent pair ordering at $4 \sigma^2 \gamma^{-2} \ln(1 / \delta)$), and `prop_rep_ordering_union_and_lcb_ucb` (union-bound ordering at $8 \sigma^2 \gamma^{-2} \ln(4 / \delta)$ and confident `UCB < LCB` separation at $32 \sigma^2 \gamma^{-2} \ln(2 / \delta)$) in `HeavyTailedEstimators.lean`.

8. **Non-strict older-pool condition in Definition 5.1, `HasSharedProfile` collapse, and composition homogeneity (§5.1–§5.2, §6.2, Definition 5.1, `paper-FINAL-for-SubmissionArxiv.tex:1584-1597`, Proposition 5.5, `paper-FINAL-for-SubmissionArxiv.tex:1672-1687`, Proposition 6.5, `paper-FINAL-for-SubmissionArxiv.tex:2076-2094`, `arXiv:2607.22211v1`)**:
   - *Source claim*: Definition 5.1 defines the within-level window set $\mathcal{W}_k(j)$ by requiring $\ell(Q_i) = k$ for $i \ge m - j + 1$ and the non-strict inequality $\ell(Q_i) \le k$ for $i < m - j + 1$, while §5.1–§5.2 and §6.2 treat $\rho_k(j) = \inf_{S \in \mathcal{W}_k(j)} G^m(A_k^+ \mid S)$ as supporting non-monotone (U-shaped or degrading) variation in $j$ (Theorem 5.6, Corollary 5.9, Proposition 6.5) and non-constant composition-homogeneous profiles (Proposition 5.5).
   - *Counterexamples*:
     - **Nested window sets and literal shared-profile collapse**: Because $\ell(Q_i) = k$ implies $\ell(Q_i) \le k$, the sets $\mathcal{W}_k(j)$ nest decreasingly ($\mathcal{W}_k(j_2) \subseteq \mathcal{W}_k(j_1)$ for $j_1 \le j_2$), forcing the literal infimum $j \mapsto \rho_k(j)$ to be non-decreasing on every inhabited level (`Papers.arxiv_2607_22211.profileWindowSet_anti`, `Papers.arxiv_2607_22211.learningProfile_mono_in_j`, `Papers.arxiv_2607_22211.hasSharedProfile_mono_in_j` in `NonMonotone.lean`). Consequently, no window family can realize a strictly decreasing step $\rho_k(j+1) < \rho_k(j)$ under literal `HasSharedProfile` (`Papers.arxiv_2607_22211.not_hasSharedProfile_of_strictAnti`), any finite minimizer $d \ge 1$ of `profileExitTime (ρ k) M` under `HasSharedProfile` forces $\rho_k$ to be constant for all $m \ge d$ (`Papers.arxiv_2607_22211.hasSharedProfile_optimal_depth_eventually_const`), strictly increasing profiles admit no finite optimal depth under `HasSharedProfile` (`Papers.arxiv_2607_22211.not_hasSharedProfile_optimal_depth_of_strictMonoOn`), and since the constant window $(P, \dots, P)$ belongs to $\mathcal{W}_k(j)$ for every $j$, literal composition homogeneity forces $\rho_k(j) = \rho_k(1)$ for all $1 \le j \le m$ (`Papers.arxiv_2607_22211.isCompositionHomogeneous_const`).
   - *Repair*: `NonMonotone.lean` proves all upper bounds valid for the literal definition (`nm_sojourn`, `nm_exit`), and `EvaluationAndNoisy.lean` states `prop_emsgs_optimal_depth` directly across the learner family `Gfam` (`m ↦ profileExitTime (learningProfile ... (Gfam m) k) 1 m`) without imposing literal `HasSharedProfile`. For genuinely non-monotone / U-shaped shared profiles, `NonMonotoneAdaptive.lean` and `EvaluationAndNoisy.lean` formalize the disjoint reachable window sets `strictProfileWindowSet` ($\ell(Q_i) < k$ for $i < m - j + 1$), `strictLearningProfile`, `effectiveLearningProfile`, `levelSojournTarget`, and `HasStrictSharedProfile`, proving constructive realization of general U-shaped/non-monotone profiles (`exists_strictSharedProfile_realizing`), sharp sojourn/exit/exactness bounds (`strict_nm_sojourn`, `strict_nm_exit`, `strict_nm_exact`), marginal depth sign laws (`nm_margin_shared`), level-adaptive dominance (`levelAdaptive_dominates_fixed`, `levelAdaptive_strict_dominates_fixed`), and optimal-depth coupled EM-SGS including both inequalities of Proposition 6.5 (`prop_emsgs_strict`, `prop_emsgs_strict_optimal_depth`).

9. **Uniform positivity vs. no-level-skipping in Proposition 5.5 (§5.1, Proposition 5.5, `paper-FINAL-for-SubmissionArxiv.tex:1672-1687`, `arXiv:2607.22211v1`)**:
   - *Source claim*: Proposition 5.5 states exact sojourn and hitting-time identities under the standing assumptions (including Assumption 5, uniform proposal floor $\alpha > 0$) alongside composition-homogeneity and no-level-skipping.
   - *Counterexample*: On every multi-level landscape with $\ell(P_0) + 2 \le K(\varepsilon)$ and $M \ge 1$, a global uniform proposal floor $\alpha > 0$ (`HasWindowUniformPositivity`) assigns probability at least $\alpha^M > 0$ at step $0$ to drawing an optimal molecule in $\mathcal{N}_\varepsilon$ across all $M$ proposals, jumping directly to $\Omega^*$ and violating `NoLevelSkipping` (`Papers.arxiv_2607_22211.not_noLevelSkipping_of_uniformPositivity` in `NonMonotone.lean`).
   - *Repair*: `nm_exact_sojourn`, `nm_exact` (`NonMonotone.lean`) and `strict_nm_exact_sojourn`, `strict_nm_exact` (`NonMonotoneAdaptive.lean`) replace global uniform positivity with per-level positive single-proposal escape ($\forall k \in [\ell(P_0), K(\varepsilon)),\, q_k^m > 0$), which is jointly satisfiable with `NoLevelSkipping` and composition-homogeneity on genuine multi-level landscapes (verified constructively on `Fin 3` in `JointWitnesses.lean`).
