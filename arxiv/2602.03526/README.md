# Q-Learning for 3D Coverage in VCSEL-based Optical Wireless Systems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Hossein Safi, Rizwana Ahmad, Iman Tavakkolnia, and Harald Haas,
*Q-Learning for 3D Coverage in VCSEL-based Optical Wireless Systems* (`arXiv:2602.03526v1`).

## Source & Attribution

- **Title**: *Q-Learning for 3D Coverage in VCSEL-based Optical Wireless Systems*
- **Author(s)**: Hossein Safi, Rizwana Ahmad, Iman Tavakkolnia, Harald Haas
- **Copyright**: Copyright © 2026 Hossein Safi, Rizwana Ahmad, Iman Tavakkolnia, Harald Haas
  (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.03526 (`arXiv:2602.03526v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, propositions, theorems, benchmark configurations, and complexity
bounds across Sections II–V of `arXiv:2602.03526v1` are formalized and proved in Lean under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero
external axioms:

- **Probability-space almost-sure stochastic Q-learning convergence**: `StochasticQLearning.lean`,
  `Benchmarks.lean`, and `SampleBenchmark.lean` establish genuine probability-space almost-sure
  sample-path convergence of Algorithm 1 under randomized `ε`-greedy action selection
  (`epsGreedyPMF`). Specifically: (i) on the canonical infinite-product noise space
  `(ℕ → ℝ × A, alg1SampleMeasure A)` (`unitUniform × uniformOfFinset`), `epsGreedySelect`
  pushes forward to `(epsGreedyPMF ...).toMeasure` exactly (`map_epsGreedySelect_stepNoiseMeasure`),
  and both episodic `alg1Train` on `finEpisodeEnv` / `table1VCSELEnv` and continuing
  `continuingStochasticQ` converge almost surely to their optimal Q-tables with greedy policies
  eventually achieving `IsOptimalDivergence` at every receiver height; (ii) on any filtered
  probability space `(Ω, mΩ, μ)` with filtration `ℱ`, any `ℱ`-adapted action process whose
  conditional law given `ℱ_t` equals `epsGreedyPMF` converges almost surely
  (`ae_tendsto_alg1Train_finEpisodeEnv_of_condLaw_epsGreedyPMF`, with canonical satisfaction
  verified in `condExp_indicator_alg1StochasticAct_eq_epsGreedyPMF`); and (iii) for general
  stochastic exogenous height transitions `P s a = P₀ s`, asynchronous Robbins–Monro Q-learning
  converges almost surely (`ae_tendsto_watkins_vcselOptQValue`).
- **Empirical MATLAB runs & unspecified parameters**: Section V reports empirical MATLAB numerical
  simulation curves and coverage numbers (Figs. 1–2 and Table II for a `225`-element `15 × 15`
  VCSEL array over `2000` episodes), while compiled Table I / Fig. 1 leave the receiver noise
  power `N₀` and discrete action set `𝒜` unspecified. The formalization instantiates every compiled
  Table I parameter (`15 × 15` emitters, `8 × 8 × 3` m room, `0.2` m grid over the `4` Table II
  receiver heights, `Γ_th = 5` dB, `α = 0.1`, `γ = 0.9`, `2000` episodes), proves joint
  consistency and both deterministic-sweep and almost-sure stochastic `ε`-greedy convergence for
  arbitrary `N₀ > 0` and finite nonempty `actions`, and constructs a concrete `10`-action
  (`5°–14°` in `1°` steps), non-degenerate (`N₀ = 10⁻⁷` W, with `0 < coverageFrac < 1` and
  `0 < vcselReward < 100` at `h_r = 1.0` m and `h_r = 2.0` m) sample benchmark witness.

## Module Structure

| Module | Source Section | Contents |
|---|---|---|
| [`Papers/arxiv_2602_03526.lean`](Papers/arxiv_2602_03526/) | Umbrella | Re-exports `SystemModel`, `Optimization`, `QLearning`, `StochasticQLearning`, `Benchmarks`, `SampleBenchmark`, and `Complexity`. |
| [`SystemModel.lean`](Papers/arxiv_2602_03526/SystemModel.lean) | Section II (, Eqs. (1)–(6)) | Unit beam direction `beamDir`, 3D link geometry (`gridVec`, `gridDist`, `angularDiff`), Gaussian and far-field irradiance (`gaussianIrradiance`, `farFieldIrradiance`), off-axis unimodality and unique maximizer `√2 * θDiff`, 2D power conservation (`integral_gaussianIrradiance_plane_eq`), directional-cone FoV gate equivalence, concentrator gain, `VCSELArray`, `ReceiverOptics`, `receivedPowerFarField`. |
| [`Optimization.lean`](Papers/arxiv_2602_03526/Optimization.lean) | Section III (, Eqs. (7)–(10)) | Dominant-beam SINR (`dominantIndex`, `sinr`, `gridSinr`), tie-breaking invariance, serving-beam switch kink non-differentiability witnesses (`exists_sinr_not_differentiableAt_switch`, `exists_gridSinr_not_differentiableAt_switch`), discrete spatial coverage (`coverageFrac`, `coveragePct`, `holePct`), `IsOptimalDivergence`, zero derivative away from thresholds, jump non-differentiability, and non-concavity / non-convexity witnesses (`exists_coverageFrac_not_differentiableAt`, `exists_coverageFrac_not_concaveOn`, `exists_coverageFrac_not_convexOn`). |
| [`QLearning.lean`](Papers/arxiv_2602_03526/QLearning.lean) | Section IV (, Eqs. (11)–(18), Algorithm 1) | Coverage-hole reward `coverageReward`, multi-step state distribution `stateDist`, discounted cumulative return `discountedReturn` and exact identity `discountedReturn_eq_sum_policyValue`, exogenous-transition contextual-bandit reduction (`isGreedyPolicy_iff_myopic`, `policyValue_eq_optValue_iff_myopic`, `discountedReturn_isMax_iff_myopic`), Q-Bellman contraction (`optQValue`, `qBellmanOp`, `contractingWith_qBellmanOp`), synchronous damped Q-iteration (`dampedQStep`), asynchronous deterministic sweep convergence (`applyDetSweep`), Robbins–Monro stochastic Q-iteration convergence (`tendsto_optQValue_of_contraction`), exponential `ε`-greedy schedule (`epsSchedule`, `epsGreedyPMF`, `epsGreedySelect`), and episodic training loop (`DetEpisodeEnv`, `alg1Step`, `alg1Run`, `alg1Trace`, `alg1Episode`, `alg1Train`, `alg1TrainSteps`, `alg1Policy`). |
| [`StochasticQLearning.lean`](Papers/arxiv_2602_03526/StochasticQLearning.lean) | Section IV | Probability-space almost-sure stochastic sample-path Q-learning convergence under `ε`-greedy sampling: infinite-visitation sample-path convergence (`asyncDetQ`, `finEpisodeEnv`, `finEpisodicOptQ`), canonical product noise space `(ℕ → ℝ × A, alg1SampleMeasure A)`, exact pushforward law `map_epsGreedySelect_stepNoiseMeasure`, canonical filtration `alg1Filtration`, conditional-law convergence `ae_tendsto_alg1Train_finEpisodeEnv_of_condLaw_epsGreedyPMF`, canonical conditional-law satisfaction `condExp_indicator_alg1StochasticAct_eq_epsGreedyPMF`, and general stochastic-transition Watkins–Dayan Q-learning (`ae_tendsto_watkins_optQValue`). |
| [`Benchmarks.lean`](Papers/arxiv_2602_03526/Benchmarks.lean) | Sections III–V (Table I ) | End-to-end coverage-to-MDP bridge (`vcselHole`, `vcselReward`, `vcsel_qLearning_solves_coverage_opt`, deterministic sweep convergence, and almost-sure stochastic `ε`-greedy convergence `ae_tendsto_continuingStochasticQ_vcselOptQValue`, `ae_tendsto_alg1Train_finEpisodeEnv_vcsel_stochastic`, `ae_tendsto_alg1Train_finEpisodeEnv_vcsel_of_condLaw_epsGreedyPMF`, `ae_tendsto_watkins_vcselOptQValue`) and parameterized `15 × 15 = 225`-VCSEL, `1681`-grid-point, `4`-height Table I instantiation (`table1VCSELArray`, `table1RxOpt`, `table1Grids`, `table1Trans`, `table1VCSELEnv`, `ae_tendsto_alg1Train_table1VCSELEnv_stochastic`) with parameterized joint intended-domain non-vacuity (`table1_joint_hypotheses_satisfied`). |
| [`SampleBenchmark.lean`](Papers/arxiv_2602_03526/SampleBenchmark.lean) | Sections IV–V (`Algorithm 1`, Tables I–II) | Non-degenerate sample instantiation (`sampleNoisePower = 10⁻⁷` W, `sampleActions` `5°–14°`) with strict interior coverage (`sample_coverageFrac_pos`, `sample_coverageFrac_lt_one`), episodic backward-induction fixed point (`table1EpisodicOptQ = finEpisodicOptQ`), deterministic cyclic and almost-sure stochastic `ε`-greedy convergence (`sampleBenchmark_alg1Train_ae_eventually_optimal`) of `alg1Train` directly on `table1VCSELEnv` (`maxSteps = 4`), and concrete joint witness (`sampleBenchmark_joint_hypotheses_satisfied`). |
| [`Complexity.lean`](Papers/arxiv_2602_03526/Complexity.lean) | Section V.B & Table III | Exhaustive-search precomputation and coverage evaluator (`esPowerGrid`, `esEvalCoverage`, `esOptimalPolicy`), grounded offline/online/memory complexity counts (`esOfflineOps`, `esCoverageEvalOps`, `rlOfflineOps := alg1TrainSteps`, `onlineLookupTrace`, `onlineLookupOps`, `qTableMemory`, `esTableMemory`, `qAndPolicyMemory`), joint `IsBigO` / `IsLittleO` scaling theorems, and concrete `8000 < 3782250` comparison (`sample_rlOfflineOps_lt_esOfflineOps`). |
