# Deterministic Johnson--Lindenstrauss Projections from Pisot $\beta$-Transformations for Zero-Knowledge Private Routing

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

1. **Section 3, sampling-gap threshold (`arxiv.tex:66`, `arXiv:2608.13078v1`)**:
   - *Published statement*: Following Lemma 1, the text writes that
     $g \ge \log(4C/\varepsilon)/\log(1/\theta)$ gives
     $b(g) := 2C\theta^g / (1 - \theta^g) \le \varepsilon / 2$.
   - *Discrepancy*: The threshold $g \ge \log(4C/\varepsilon)/\log(1/\theta)$ ensures only the
     numerator inequality $2C\theta^g \le \varepsilon / 2$ (formalized as
     `Papers.arxiv_2608_13078.two_mul_pow_le_half_eps_of_gap`), omitting the denominator factor
     $(1 - \theta^g)^{-1} > 1$. When $C = 1$, $\theta = 1/2$, $\varepsilon = 1/2$, and $g = 3$, one
     has $g = \log(4C/\varepsilon)/\log(1/\theta) = 3$, whereas $b(3) = 2/7 > 1/4 = \varepsilon/2$.
   - *Counterexample & adjusted formulation*: Proved as
     `Papers.arxiv_2608_13078.not_biasBound_le_half_eps_of_paper_gap` in
     `Papers/arxiv_2608_13078/Moments.lean`. The exact necessary and sufficient threshold is
     $g \ge \log((4C + \varepsilon)/\varepsilon)/\log(1/\theta)$, proved in
     `Papers.arxiv_2608_13078.biasBound_le_half_eps_iff` and
     `Papers.arxiv_2608_13078.biasBound_le_half_eps_of_gap`.

2. **Section 3, Lemma 2 proof sketch (`arxiv.tex:72`, `arXiv:2608.13078v1`)**:
   - *Published statement*: The proof sketch of Lemma 2 states that distinct
     rows $i \ne i'$ are separated by orbit lag at least $gd|i - i'|$, giving covariance bound
     $C(B^2 d)^2 \theta^{gd|i - i'|}$.
   - *Discrepancy*: Because row $i$ occupies orbit indices $\{(id + j)g : 0 \le j < d\}$, for any
     $d \ge 2$ and $g \ge 1$ the final entry of row $i$ (at time $((i + 1)d - 1)g$) and the first
     entry of row $i + 1$ (at time $(i + 1)dg$) are separated by lag $g$, not $gd$.
   - *Counterexample & adjusted formulation*: Proved as
     `Papers.arxiv_2608_13078.not_row_orbit_lag_ge_mul_d` in
     `Papers/arxiv_2608_13078/Moments.lean`. The sharp minimum separation between distinct rows
     $i < i'$ is $g(d(i' - i - 1) + 1)$ (`Papers.arxiv_2608_13078.row_orbit_separation_le`),
     which still sums as a convergent geometric tail yielding the Lemma 2(a) $O(d^2)/m$ variance
     bound with constant $(B^4 + 2 C_4 \theta^g / (1 - \theta^{gd})) d^2$
     (`Papers.arxiv_2608_13078.lem_var_sup_norm` and
     `Papers.arxiv_2608_13078.lem_var_sup_norm_betaMap`).

3. **Section 3, Proposition 1 (`arxiv.tex:98-103`, `arXiv:2608.13078v1`)**:
   - *Published statement*: Proposition 1 states without restricting the query
     location that any input perturbation $\eta$ with
     $\|\eta\|_2 < \rho := \min_{i \ne j}\|\Phi(c_i - c_j)\|_2 / (2\|\Phi\|_{\mathrm{op}})$
     cannot change the nearest projected centroid.
   - *Discrepancy*: For an arbitrary query $v \in \mathbb{R}^d$ located close to the Voronoi
     bisector between two centroids, a perturbation $\eta$ with $\|\eta\|_2 < \rho$ can cross the
     midpoint and change the nearest projected centroid. For example, with
     $\Phi = \mathrm{id}_{\mathbb{R}^2}$, $c_0 = 0$, $c_1 = e_0$, $\varepsilon = 1/4$ (so
     $\rho = 1/2$), the query $v = \frac{2}{5} e_0$ is strictly closer to $c_0$ than $c_1$, yet
     $\eta = \frac{1}{5} e_0$ satisfies $\|\eta\|_2 = 1/5 < 1/2 = \rho$ and moves $v + \eta =
     \frac{3}{5} e_0$ strictly closer to $c_1$.
   - *Counterexample & adjusted formulation*: Proved as
     `Papers.arxiv_2608_13078.not_prop_rob_arbitrary_query` in
     `Papers/arxiv_2608_13078/SeedAndRobustness.lean`. The proof of Proposition 1 holds verbatim
     for centroid queries $v = c_k$ (`Papers.arxiv_2608_13078.prop_rob`), and extends to any
     arbitrary query $v$ satisfying the half-gap margin
     $\|\Phi(v) - \Phi(c_k)\|_2 + \|\Phi\|_{\mathrm{op}}\|\eta\|_2 < \frac{1}{2}\min_{i \ne j}
     \|\Phi(c_i - c_j)\|_2$ (`Papers.arxiv_2608_13078.prop_rob_query_margin`) or the exact
     Voronoi margin
     $2\|\Phi\|_{\mathrm{op}}\|\eta\|_2 < \|\Phi(v) - \Phi(c_j)\|_2 - \|\Phi(v) - \Phi(c_k)\|_2$
     (`Papers.arxiv_2608_13078.prop_rob_voronoi_margin`).

## Source & Attribution

- **Title**: *Deterministic Johnson--Lindenstrauss Projections from Pisot $β$-Transformations for Zero-Knowledge Private Routing*
- **Author(s)**: I. Dey, I. Cherkaoui
- **Copyright**: Copyright © 2026 I. Dey, I. Cherkaoui (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.13078 (`arXiv:2608.13078v1`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This package formalizes the mathematical constructions, Lemmas 1–2, Theorem 1 (Parts (a) and (b)),
Proposition 1, the golden-ratio and plastic-number Pisot examples, and the Section 4 analytical
reproducibility and circuit-constraint results of `arXiv:2608.13078v1`. Every paper-specific
declaration lives inside `namespace Papers.arxiv_2608_13078` and uses canonical carriers
(`TauCeti.IsPisot`, `Dynamics.betaMap`, `Dynamics.parryMeasure`, `Dynamics.IsBetaNumber`,
`Dynamics.perronFrobeniusBeta`, `EuclideanSpace ℝ (Fin d)`, `ContinuousLinearMap`,
`ProbabilityTheory.variance`, and `ProbabilityTheory.covariance`).

Three minor inaccuracies in `arXiv:2608.13078v1` (the denominator-free bias gap threshold on line
66, the adjacent-row orbit separation bound in the proof sketch of Lemma 2 on line 72, and the
unqualified arbitrary-query wording of Proposition 1 on lines 98–103) are resolved via explicit
counterexample theorems and sharp amended theorems documented in `## Formalization Notes`. Section 5
("Numerical Results", Table I and empirical plots in Figs. 1–3) reports experimental benchmarks
and lies outside the theorem inventory.

## Reusable `PaperLib` Modules

- `PaperLib/Dynamics/IntervalMap/PisotBetaOrbit.lean`:
  - Schmidt's theorem (1980) that every $x \in \mathbb{Q}[\beta]$ has a finite, eventually periodic
    forward orbit under `Dynamics.betaMap β` when $\beta$ is a Pisot number
    (`Dynamics.finite_range_betaMap_iterate_of_isPisot`,
    `Dynamics.eventually_periodic_betaMap_of_isPisot`).
  - Bertrand's theorem (1977) that every Pisot number is a Parry $\beta$-number admitting a finite
    half-open Markov refinement of $[0, 1)$ (`Dynamics.isBetaNumber_of_isPisot`,
    `Dynamics.exists_finite_markov_refinement_of_isPisot`).
- `PaperLib/Dynamics/IntervalMap/BetaSpectralGap.lean`:
  - Perron–Frobenius transfer operator `Dynamics.perronFrobeniusBeta`, bounded-variation norm
    `Dynamics.bvNormIco`, adjointness duality with `Dynamics.betaMap β`, exact $\beta = 2$ base
    case (`Dynamics.bvNormIco_perronFrobeniusBeta_two_iterate_sub_le`), and $\beta = 1$ sharpness
    (`Dynamics.not_spectralGap_perronFrobeniusBeta_one`).
  - Hofbauer–Keller (1982) spectral gap for all $\beta > 1$ derived from the general
    Ruelle–Perron–Frobenius theorem on $\mathrm{BV}([0, 1))$
    (`Dynamics.hofbauerKeller_betaMap_spectralGap`), together with uniform BV power boundedness
    (`Dynamics.exists_betaMap_bv_powerBound`) and exponential two-point and four-point correlation
    decay (`Dynamics.exists_betaMap_twoPoint_corrDecay`,
    `Dynamics.exists_betaMap_fourPoint_corrDecay`).

## Module Map

- `Papers/arxiv_2608_13078/Defs.lean`:
  - Centered, normalized coordinate observable `coordMean`, `coordStdDev`, `coordObservable`, with
    Parry-measure positivity of standard deviation, mean zero, unit variance, a.e. sup-norm bound,
    and bounded variation on $[0, 1)$ for every $\beta > 1$.
  - Lag-$k$ autocorrelation `autocorrelation`, spectral-gap decay `HasSpectralGapDecay` (Equation 1), bias bound `biasBound`, fourth-order joint cumulant `fourthCumulant` with
    Wick decomposition (`covariance_mul_eq_wick_add_fourthCumulant`), `HasSummableFourthCumulants`,
    and `HasFourPointDecay`.
  - Subsampled orbit matrix `pisotMatrix`, rows `pisotRow`, row energies `rowEnergy`, linear
    projection `pisotProjectionCLM` ($\Phi(v) = Av/\sqrt{m}$), squared-norm estimator
    `sqNormEstimator` (Equation 2), pairwise centroid distortion
    `HasPairwiseDistortion`, minimum inter-centroid gap `minInterCentroidGap`, and certifiable
    robustness radius `robustnessRadius`.
- `Papers/arxiv_2608_13078/Moments.lean`:
  - **Lemma 1**: `lem_bias_general`, `lem_bias`,
    `abs_expectation_sqNormEstimator_sub_one_le_biasBound`, together with the counterexample
    `not_biasBound_le_half_eps_of_paper_gap` and adjusted formulation `biasBound_le_half_eps_iff` /
    `biasBound_le_half_eps_of_gap`.
  - **Lemma 2**: row-covariance and fourth-order expansions
    (`variance_sqNormEstimator_eq_sum_cov`, `cov_rowEnergy_eq_sum_fourth_order`), adjacent-row lag
    counterexample `not_row_orbit_lag_ge_mul_d` and sharp separation `row_orbit_separation_le`,
    elementary sup-norm $O(d^2)/m$ variance bound (`lem_var_sup_norm` and unconditional
    `lem_var_sup_norm_betaMap`), and dimension-free $O(1)/m$ variance bound
    `lem_var_dimension_free` derived from `HasSpectralGapDecay` and `HasSummableFourthCumulants`
    with $V_0 = 2(1 + b(g))^2 + K_4$.
- `Papers/arxiv_2608_13078/PisotExamples.lean`:
  - Unconditional `HasSpectralGapDecay` and `HasFourPointDecay` for
    `coordObservable (Dynamics.parryMeasure β)` for all $\beta > 1$
    (`exists_hasSpectralGapDecay_betaMap_coordObservable`,
    `exists_hasFourPointDecay_betaMap_coordObservable`,
    `exists_finite_markov_and_corrDecay_of_isPisot`).
  - Exact $\beta = 2$ Bernoulli-polynomial eigenfunction calculation for
    `coordObservable (Dynamics.parryMeasure 2)`: $r_k = 2^{-k}$, exact fourth-order cumulant
    $\kappa_4(t_1, t_2, t_3, t_4) = -(6/5) 2^{-(t_2 - t_1)} 4^{-(t_3 - t_2)} 8^{-(t_4 - t_3)}$,
    uniform fourth-cumulant summability (`hasSummableFourthCumulants_betaMap_two_coordObservable`
    with $K_4 = 3072/35$), and concrete four-point decay
    (`hasFourPointDecay_betaMap_two_coordObservable` with $C_4 = 16/5, \theta = 1/2$).
- `Papers/arxiv_2608_13078/Reproducibility.lean`:
  - **Section 4**: branch and cylinder error amplification $\beta^n$,
    IEEE-754 float64 Lyapunov divergence threshold $52 \log 2 / \log \beta$
    (`lyapunov_error_threshold`), general Pisot finite-orbit/Markov closure
    (`pisot_finite_orbit_and_markov`), concrete golden-ratio and plastic-number Pisot proofs
    (`pisot_goldenRatio_finite_orbit_and_markov`, `exists_plasticNumber_isPisot`,
    `pisot_plasticNumber_finite_orbit_and_markov`), exact rational logistic map
    $L(x) = 4x(1 - x)$ denominator growth $\mathrm{den}(L^k(1/3)) = 3^{2^k}$ vs. linear
    $\beta$-adic bit cost (`logisticMap_iterate_one_third_den`,
    `beta_adic_bit_cost_linear_vs_logistic_exp`), and online ZK routing constraint reduction
    (`zk_routing_constraint_reduction`).
- `Papers/arxiv_2608_13078/SeedAndRobustness.lean`:
  - **Theorem 1**:
    - Part (a) wired directly to Lemmas 1 and 2 (`thm_seed_part_a`, `exists_good_public_seed` in
      the dimension-free regime; `thm_seed_part_a_sup_norm`, `exists_good_public_seed_sup_norm` in
      the sup-norm regime; unconditional `exists_good_public_seed_betaMap` for all $\beta > 1$;
      $O(N^2 m)$ pair-checking count `two_mul_card_upperCentroidPairs_mul_le`).
    - Part (b) wired directly to Lemma 1 under the paper's explicit conditional Bernstein tail
      hypothesis (`thm_seed_part_b`, `thm_seed_part_b_of_log_div`,
      `exists_good_public_seed_of_bernstein`).
  - **Proposition 1**: projected gap lower bound (`prop_rob_gap_bound`,
    `robustnessRadius_ge_of_hasPairwiseDistortion`), centroid-query stability (`prop_rob`),
    Voronoi-margin stability (`prop_rob_query_margin`, `prop_rob_voronoi_margin`), and the
    arbitrary-query counterexample (`not_prop_rob_arbitrary_query`).
  - Non-degenerate joint non-vacuity witnesses on $\mathbb{R}^2$ (`pisot_two_joint_nonvacuity`
    for the full `coordObservable (Dynamics.parryMeasure 2)` pipeline through Lemma 1, Lemma 2,
    Theorem 1(a), and Proposition 1; `thm_seed_part_b_joint_nonvacuity` for Theorem 1(b) with an
    explicit Perron–Frobenius MGF Bernstein proof).
- `Papers/arxiv_2608_13078.lean`: top-level umbrella module re-exporting all five submodules.
