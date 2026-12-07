# Bridging Semantics and Behavior: An Agent-Based Evolutionary Model of Topic Competition with BERTopic (`arXiv:2608.20996v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical model, stochastic evolutionary game dynamics, time-series
smoothing operators, evaluation metrics, and quantitative case-study invariants in **I. Blekanov,
E. Gubar, and X. Fan**, *Bridging Semantics and Behavior: An Agent-Based Evolutionary Model of
Topic Competition with BERTopic* (`arXiv:2608.20996v1`).

## Source & Attribution

- **Title**: *Bridging Semantics and Behavior: An Agent-Based Evolutionary Model of Topic Competition with BERTopic*
- **Authors**: Blekanov I., Gubar E., Fan X. (St. Petersburg State University)
- **Copyright**: Copyright © 2026 Blekanov I., Gubar E., Fan X. (retained under the Creative Commons Attribution 4.0 International license)
- **Source**: https://arxiv.org/abs/2608.20996 (formalized version: `arXiv:2608.20996v1`, submitted 2026-08-21)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0), https://creativecommons.org/licenses/by/4.0/ (full legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original work is licensed without warranties of any kind, as set forth in Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 formalization (`Papers/arxiv_2608_20996.lean` and `Papers/arxiv_2608_20996/*.lean`) and companion documentation (`README.md`) are an AI-generated adaptation translating and formalizing the mathematical definitions, equations, stochastic dynamics, and quantitative invariants of the source preprint in Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Formalized mathematical content**:
  1. **Post-processing & decile engagement payoffs (Section 3.3, Section 4.4)**: 10-tier decile
     engagement rankings, unweighted individual post payoffs (`\eqref{post_payoff}`) and average
     topic payoffs (`\eqref{topic_payoff}`), interaction-weighted post and topic payoffs
     (`\eqref{eq:payoff_weighted}`, `\eqref{eq:weighted_topic_payoff}`) for $\beta, \gamma, \delta
     \in [1, 3]$, base-case reduction at $\beta = \gamma = \delta = 1$, sharp $[1, 10]$ and
     $[1, 30]$ range characterizations, strict additive lower bounds under repost-heavy
     $(1, 1.5, 2.5)$ and comment-heavy $(1, 2.5, 1.5)$ weightings, and exact Euclidean-balanced
     integer decile-rank corpus realizations (`canonicalTopicCorpus`).
  2. **Finite-population evolutionary game & noisy pairwise imitation protocol (Sections 3.4–3.5)**:
     finite-population strategy counts and simplex shares (`\eqref{eq:population_share}`),
     synchronous random pairwise matching and imitate-if-better revision with behavioral noise
     (`Algorithm 1`, `\ref{alg:update}`) formulated as genuine probability mass function (`PMF`)
     Markov kernels for both independent-opponent comparison (Section 3.4 prose) and
     interaction-partner comparison, zero-revision stasis, pure-noise uniformization, strict
     one-step positivity for $\rho, \eta > 0$, noiseless monomorphic absorption vs. positive-noise
     escape, positive-affine payoff invariance, and expected population-share simplex preservation.
  3. **Additive vs. convex-weighted payoff matrices & $\alpha$-sensitivity regimes
     (Sections 3.4–3.5, 4.2, 4.4)**: additive baseline ($A_{ij} = P_i + P_j$) and convex-weighted
     ($A_{ij} = \alpha P_i + (1 - \alpha) P_j$) payoff matrices, matrix symmetry trichotomy
     ($\alpha = 1/2$ or constant $P$), **exact Markov-kernel and multi-step trajectory equivalence**
     between the weighted model at $\alpha = 1/2$ and the additive baseline across all populations,
     revision rates, and noise levels, logistic self-reinforcing expected-share drift in the
     self-perception limit $\alpha = 1$, and exact rational encounter crossover thresholds
     $\alpha^* \in (0, 1)$ governing piecewise-constant open chambers and jump transitions in
     $\alpha$.
  4. **Moving-average smoothing, RMSE/nRMSE metrics & climate-change case studies
     (Section 3.5, Section 4)**: sliding-window moving-average filters (`W = 4, 5, 7` on 52-point
     12-hour series), single-spike outlier damping, probability-simplex invariance, dynamic-range
     contraction (`gridRange`), multi-topic trajectory RMSE and range-normalized nRMSE (including
     the range-contraction mechanism explaining simultaneous RMSE decrease and nRMSE increase), and
     concrete instantiations on Case Study 1 (October 2024: `20,556` posts across 3 topics, exact
     verification of Equation `\eqref{eq:baseline_payoff_matrix}`, Table 1 & Table 9 corpus
     realizations within $5 \times 10^{-7}$, chamber equality between $\alpha = 0.3$ and
     $\alpha = 0.4$, and `310`-agent `[249, 34, 27]` Markov trajectories) and Case Study 2
     (December 2024: `11,459` posts, seasonal top-topic reversal, Table 6 corpus realization,
     `340`-agent `[250, 58, 32]` Markov trajectories, and exact baseline equivalence at the
     empirical optimum $\alpha = 0.5$).
- **Empirical boundary**: Crawling raw Chinese-language Weibo posts, neural text embedding and
  clustering via `bert-base-chinese`, PCA, HDBSCAN, and C-TF-IDF in BERTopic (Sections 1, 2, 3.1,
  3.2), and finite-seed Monte Carlo simulation runs in NetLogo reported in Figures 2–7 and
  Tables 2–8 (Section 4) are empirical data-processing and numerical simulation procedures rather
  than deductive mathematical claims, and lie outside formal proof.

## Section-to-Module Mapping

| Paper Section / Item (`cas-sc-template.tex`) | Lean Module(s) | Key Declarations |
|:--- |:--- |:--- |
| Sections 1–2, 3.1–3.2 (Introduction, literature review, Weibo crawling & BERTopic pipeline) | *(Empirical / expository prose)* | Scoped outside deductive formalization |
| Section 3.3 (`\eqref{post_payoff}`, `\eqref{topic_payoff}`, `\eqref{eq:payoff_weighted}`, `\eqref{eq:weighted_topic_payoff}`) | `Papers/arxiv_2608_20996/PostPayoff.lean` | `PostRanks`, `postPayoff`, `topicPayoff`, `weightedPostPayoff`, `weightedTopicPayoff`, `canonicalTopicCorpus` |
| Section 3.4 (`\eqref{eq:population_share}`, Algorithm 1 `\ref{alg:update}`) | `PaperLib/Optimization/EvolutionaryGame/ImitationDynamics.lean`, `Papers/arxiv_2608_20996/TopicDynamics.lean` | `strategyCount`, `populationShare`, `imitationStepPMF`, `partnerImitationStepPMF`, `imitationTrajectoryPMF`, `expectedPopulationShare` |
| Section 3.5 (Additive & weighted payoff matrices, `prob-revision`, `noise`, RMSE & nRMSE) | `Papers/arxiv_2608_20996/TopicDynamics.lean`, `Papers/arxiv_2608_20996/MovingAverage.lean` | `additiveTopicMatrix`, `weightedTopicMatrix`, `imitationStepPMF_weighted_half_eq_additive`, `crossoverAlpha`, `trajectoryRMSE`, `trajectoryNRMSE` |
| Section 4.1–4.4 (`\eqref{eq:baseline_payoff_matrix}`, Tables 1, 6, 9, `W = 4, 5, 7` smoothing, Case Studies 1 & 2) | `Papers/arxiv_2608_20996/MovingAverage.lean`, `Papers/arxiv_2608_20996/CaseStudies.lean` | `movingAverage`, `smoothedShareTrajectory`, `octInitConfig`, `decInitConfig`, `octBaselineMatrixEq6`, `additiveTopicMatrix_octPayoff1_eq_eq6`, `octCorpus`, `decCorpus`, `octSimulatedShareTrajectory`, `decSimulatedShareTrajectory` |
| Umbrella re-export | `Papers/arxiv_2608_20996.lean` | Re-exports all modules above |
