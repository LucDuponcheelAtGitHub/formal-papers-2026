# Noisy $k$-means++ is Not *too* Noisy (`arXiv:2608.02318`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Poojan Shah, *"Noisy $k$-means++ is Not too Noisy"* (`arXiv:2608.02318`). Every compiled definition, algorithm, lemma, theorem, and corollary in the preprint is formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero megatheorems and zero `sorry`s.

## Source & Attribution

- **Title**: *Noisy k-means++ is Not too Noisy*
- **Author(s)**: Poojan Shah
- **Copyright**: Copyright © 2026 Poojan Shah (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.02318 (`arXiv:2608.02318v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Main Results Formalized

All declarations live in `namespace Papers.arxiv_2608_02318` and are exported through `Papers/arxiv_2608_02318.lean`:

1. **Main upper bound (Theorem 1.1, `thm:main`)**: For every nonempty finite Euclidean point set $X \subset \mathbb{R}^d$, $1 \le k \le |X|$, and noise parameter $\varepsilon \in [0, 1)$ with $r = (1+\varepsilon)/(1-\varepsilon)$, Algorithm 1 ($\varepsilon$-noisy $k$-means++) satisfies
   $$\mathbf{E}[\varphi(X, C)] \le 8 r^4 (\ln k + 2)\,\mathrm{OPT}_k(X),$$
   and for $0 \le \varepsilon \le 1/2$, $\mathbf{E}[\varphi(X, C)] \le 8 (1 + 160\varepsilon)(\ln k + 2)\,\mathrm{OPT}_k(X)$. Proved both for general filtration-adapted processes (`noisy_kmeanspp_expected_cost_bound`, `noisy_kmeanspp_expected_cost_bound_small_eps`) and for explicit discrete adaptive adversaries (`noisy_kmeanspp_adaptive_adversary_bound`, `noisy_kmeanspp_adaptive_adversary_bound_small_eps`), together with a concrete non-degenerate Euclidean non-vacuity witness (`noisy_kmeanspp_nonvacuity_witness`).
2. **Improved $\beta$-sampling game bound (Theorem 3.1, `thm:improved-sampling`)**: For any $\beta$-sampling game with $\beta \ge 1$, the expected remaining average weight satisfies $\mathbf{E}[\rho_m] \le \beta^2 \rho_0$ (`BetaSamplingGame.improved_sampling_bound`), proved via dynamic threshold classes, the high-low supermartingale, and Lebesgue tail integration.
3. **Linear-in-$\varepsilon$ lower bound (Theorem 5.1, `thm:linear-noise-lower-bound`)**: For every $k \ge 2$ and $\varepsilon \in [0, 1)$, there exists a family of well-separated Euclidean simplex instances and a valid $\varepsilon$-noisy adaptive adversary whose ratio of noisy to exact $k$-means++ expected cost converges as $\Delta / \delta \to \infty$ to $1 + \frac{\mathcal{H}_k - 1}{\mathcal{H}_k}\varepsilon \ge 1 + \frac{\varepsilon}{3}$ (`linear_noise_lower_bound`, `tendsto_dpCost_ratio`).
4. **Total-variation lower bounds (Theorem 5.6, `thm:tv-no-guarantee`; Corollary 5.7, `cor:vanishing-tv`)**: For any total-variation budget $\eta \in (0, 1)$ and any $M \in \mathbb{R}$, there is a 4-point Euclidean 2-means instance and support-preserving $\eta$-TV-close distribution with expected approximation ratio at least $M$ (`tv_no_guarantee`), and a sequence of instances with vanishing TV distance $\eta_m \to 0$ whose approximation ratio diverges to $+\infty$ (`vanishing_tv_unbounded_ratio`).

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2608_02318.lean` | Public umbrella importing all nine leaf modules |
| `Papers/arxiv_2608_02318/Defs.lean` | Euclidean $k$-means cost, centroids, optimal partitions, noisy distributions, harmonic bounds, bounded supermartingales (Lemma 2.3) |
| `Papers/arxiv_2608_02318/SamplingGame.lean` | $\beta$-sampling game (Definition 2.1), exact $\beta = 1$ supermartingale (Lemma 2.4), Section 2.2 warm-up bound |
| `Papers/arxiv_2608_02318/ThresholdAnalysis.lean` | Dynamic threshold classes (Definition 3.2), high-low probability & supermartingale (Lemmas 3.3–3.4), tail integration (Lemma 3.5), Theorem 3.1 |
| `Papers/arxiv_2608_02318/AdaptiveAdversary.lean` | Algorithm 1, general filtration process `NoisyKMeansProcess` (Definition 4.4), discrete `AdaptiveAdversary` semantics and `exactD2Adversary` |
| `Papers/arxiv_2608_02318/PotentialAnalysis.lean` | Covered/uncovered decomposition (Definition 4.3), single-cluster seeding bounds (Lemmas 4.1–4.2), covered cost (Lemma 4.5), potential bound (Lemma 4.6) |
| `Papers/arxiv_2608_02318/MainTheorem.lean` | Sampling-game reduction (`uncoveredSamplingGame`), future/total uncovered bounds (Lemmas 4.7–4.8), Theorem 1.1, non-vacuity witness |
| `Papers/arxiv_2608_02318/SimplexInstance.lean` | Separated high-dimensional simplex instance $X_{k,m,\delta,\Delta}$, optimal partition theorem, state cost formula (Lemma 5.2) |
| `Papers/arxiv_2608_02318/LinearLowerBound.lean` | Valid $\varepsilon$-noisy adversary `linearLowerAdversary`, DP recurrence (Lemma 5.3), cost–waste relation (Lemma 5.4), waste bounds (Lemma 5.5), Theorem 5.1 |
| `Papers/arxiv_2608_02318/TVLowerBound.lean` | 4-point 2-means TV instance, exact optimal cost, perturbed kernel, Theorem 5.6, and Corollary 5.7 |

## Statement Correspondence

All Lean identifiers below are in `namespace Papers.arxiv_2608_02318`.

| Source item (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Theorem 1.1 (`thm:main`, L118–128) | `noisy_kmeanspp_expected_cost_bound`, `noisy_kmeanspp_expected_cost_bound_small_eps`, `noisy_kmeanspp_adaptive_adversary_bound`, `noisy_kmeanspp_adaptive_adversary_bound_small_eps` | `MainTheorem` |
| Algorithm 1 (`alg:noisy`, L154–172) | `NoisyKMeansProcess`, `AdaptiveAdversary`, `AdaptiveAdversary.toProcess` | `AdaptiveAdversary` |
| Definition 2.1 (`def:sampling-game`, L179–216) | `BetaSamplingGame`, `BetaSamplingGame.avgWeight` | `SamplingGame` |
| Definition 2.2 (Supermartingale, L222–230) | `IsBoundedSupermartingale` | `Defs` |
| Lemma 2.3 (`lem:tower`, L232–238) | `bounded_supermartingale_tower` | `Defs` |
| Lemma 2.4 (`lem:beta-one`, L243–248) | `BetaSamplingGame.avgWeight_supermartingale_of_beta_eq_one`, `BetaSamplingGame.avgWeight_condExp_le_of_beta_eq_one` | `SamplingGame` |
| Section 2.2 warm-up bound (L300–415) | `BetaSamplingGame.warmup_supermartingale`, `BetaSamplingGame.warmup_avgWeight_bound` | `SamplingGame` |
| Theorem 3.1 (`thm:improved-sampling`, L421–428) | `BetaSamplingGame.improved_sampling_bound` | `ThresholdAnalysis` |
| Definition 3.2 (`def:decomposition`, L437–460) | `BetaSamplingGame.highClass`, `BetaSamplingGame.midClass`, `BetaSamplingGame.lowClass`, `BetaSamplingGame.highLowStat`, `BetaSamplingGame.tailFrac` | `ThresholdAnalysis` |
| Lemma 3.3 (`lem:high-low-prob`, L467–486) | `BetaSamplingGame.high_low_prob_le`, `BetaSamplingGame.condHighProb_ge` | `ThresholdAnalysis` |
| Lemma 3.4 (`lem:high-low-super-martingale`, L521–531) | `BetaSamplingGame.highLowStat_supermartingale`, `BetaSamplingGame.highLowStat_condExp_succ_le`, `BetaSamplingGame.highLowStat_condExp_le` | `ThresholdAnalysis` |
| Lemma 3.5 (`lem:tail`, L625–629) | `BetaSamplingGame.avgWeight_eq_integral_tailFrac` | `ThresholdAnalysis` |
| Lemma 4.1 (`lem:first-center`, L737–740) | `first_center_cluster_setIntegral_le`, `first_center_cluster_bound` | `PotentialAnalysis` |
| Lemma 4.2 (`lem:other-centers`, L742–745) | `other_centers_cluster_setIntegral_le`, `other_centers_cluster_bound` | `PotentialAnalysis` |
| Definition 4.3 (`def:cover-uncover`, L749–763) | `coveredClusters`, `uncoveredClusters`, `coveredPoints`, `uncoveredPoints`, `uncoveredCount`, `wastedInd`, `uncoveredAvgCost`, `potential` | `PotentialAnalysis` |
| Definition 4.4 (`def:filtration`, L766–784) | `NoisyKMeansProcess`, `naturalFiltration` | `AdaptiveAdversary` |
| Lemma 4.5 (`lem:covered-clusters`, L788–790) | `covered_clusters_bound` | `PotentialAnalysis` |
| Lemma 4.6 (`lem:upper-bound-potential`, L805–811) | `potential_upper_bound` | `PotentialAnalysis` |
| Lemma 4.7 (`lem:future-uncovered`, L842–851) | `uncoveredSamplingGame`, `future_uncovered_bound` | `MainTheorem` |
| Lemma 4.8 (`lem:uncovered-upper-bound`, L1019–1024) | `uncovered_upper_bound` | `MainTheorem` |
| Theorem 5.1 (`thm:linear-noise-lower-bound`, L1067–1071) | `linear_noise_lower_bound`, `tendsto_dpCost_ratio` | `LinearLowerBound` |
| Lemma 5.2 (`lem:cost`, L1095–1098) | `simplex_kmeansCost_eq`, `simplex_hit_unhit_costs`, `simplexPartition_isOptimal` | `SimplexInstance` |
| Lemma 5.3 (`lem:dp-recurrence`, L1106–1112) | `dpCost_recurrence`, `dpCost_terminal`, `tailExpectedCost_linearLowerAdversary_eq_dpCost`, `linearLowerAdversary_expectedCost_eq_dpCost` | `LinearLowerBound` |
| Lemma 5.4 (`lem:cost-waste-relation`, L1164–1166) | `dpCost_eq_waste_relation`, `dpCost_eq_waste_relation_general` | `LinearLowerBound` |
| Lemma 5.5 (`lem:upper-lower-bound`, L1170–1176) | `dpWaste_zero_le`, `dpWaste_le`, `dpWaste_ge` | `LinearLowerBound` |
| Theorem 5.6 (`thm:tv-no-guarantee`, L1217–1226) | `tv_no_guarantee`, `tvDataset_optCost_eq`, `tvPerturbedStep_dist_eq`, `tvPerturbedStep_ratio_ge` | `TVLowerBound` |
| Corollary 5.7 (`cor:vanishing-tv`, L1284–1295) | `vanishing_tv_unbounded_ratio` | `TVLowerBound` |

## Upstream Libraries Used

- **Mathlib**: Euclidean geometry (`EuclideanSpace`, `PiLp`), finite sets and big operators, measure theory, filtrations, conditional expectation (`MeasureTheory.condExp`), Bochner integration, `PMF` probability mass functions, calculus and filter limits (`HasDerivAt`, `Filter.Tendsto`).
- **CSLib / cslib-frontier**: `Cslib.Probability.PMF.uniformOfFintype`, `Cslib.Probability.PMF.sum_bind_mul`, `Cslib.Probability.PMF.sum_map_mul`, `CslibFrontier.Probability.PMF.tvDist`, `CslibFrontier.Probability.PMF.tvDist_eq_half_sum_abs_toReal`.
