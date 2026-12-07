# Strategically Robust Aggregative Games (`arXiv:2604.23669v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

- **Authors**: Andreas Feik, Nicolas Lanzetti, Saverio Bolognani, Florian Dörfler, and Dario Paccagnan
- **Title**: *Strategically Robust Aggregative Games*
- **Preprint**: `arXiv:2604.23669v1` (`cs.GT`, `math.OC`, 2026)

## Scope

This directory formalizes the mathematical definitions, assumptions, lemmas, propositions,
theorems, corollaries, examples, and analytical EV charging results of `arXiv:2604.23669v1` under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with two source discrepancies
documented, refuted, and repaired in `## Formalization Notes`:

1. **Aggregative games, optimal-transport ambiguity sets, and pure strategically robust Wardrop
   equilibria (Section II-A, `Defs.lean`)**:
   - $N$-player aggregative games $\mathcal{G}(\{\mathcal{X}^i, J^i\}_{i=1}^N, \sigma)$, standing
     convex game assumptions (Assumption 1), and compact aggregate supersets
     $\mathcal{X}_\sigma \supseteq \sigma(\mathcal{X}^1 \times \cdots \times \mathcal{X}^N)$
     (Assumption 2).
   - Borel probability distributions $\mathcal{P}(\mathcal{X}_\sigma)$ supported on
     $\mathcal{X}_\sigma$, type-$p$ Wasserstein distance $W_p(\mu, \delta_\sigma)$ to the nominal
     Dirac distribution $\delta_\sigma$ via `TauCeti.wassersteinEDist`, single-marginal integral
     characterization
     $W_p(\mu, \delta_\sigma)^p = \int_{\mathcal{X}_\sigma} \|\hat\sigma - \sigma\|^p \,\mathrm{d}\mu(\hat\sigma)$,
     and Wasserstein ambiguity balls $\mathcal{B}_\varepsilon(\delta_\sigma)$.
   - Definition 1 (`IsStrategicallyRobustWardropEquilibrium`), interpolation at $\varepsilon = 0$
     (collapse of $\mathcal{B}_0(\delta_\sigma)$ to $\{\delta_\sigma\}$ and recovery of standard
     Wardrop equilibria) and at large $\varepsilon$ exceeding the diameter of $\mathcal{X}_\sigma$
     (collapse to worst-case security strategies over $\mathcal{X}_\sigma$).
2. **Existence of pure strategically robust Wardrop equilibria and equivalent augmented game
   (Sections II-B, II-C, Appendices A & B, `Defs.lean` & `Existence.lean`)**:
   - Strong Wasserstein distributionally robust optimization (DRO) duality at a Dirac center
     $\delta_\sigma$ on a compact set $\mathcal{X}_\sigma$ with dual multiplier upper bound
     $M^i = 2 \max_{x^i \in \mathcal{X}^i, \sigma \in \mathcal{X}_\sigma} |J^i(x^i, \sigma)| / \varepsilon^p$
     and two-point Dirac mixture primal attainment in $\mathcal{B}_\varepsilon(\delta_\sigma)$.
   - Proposition 1 (`isConvexAggregativeGame_augmentedGame` and
     `isStrategicallyRobustWardropEquilibrium_iff_exists_augmentedGame_isWardropEquilibrium`):
     equivalence between pure strategically robust Wardrop equilibria of $\mathcal{G}$ and standard
     pure Wardrop equilibria of the finite-dimensional augmented convex aggregative game
     $\mathcal{G}_\varepsilon$.
   - Theorem 1 (`exists_isStrategicallyRobustWardropEquilibrium`) and Appendix A Steps 1–4:
     convexity and joint continuity of $\bar{J}^i(x^i, \sigma)$, Berge regularity of $r_{\mathrm{sr}}^i$,
     closed-graph and convex-value regularity of $\Omega(x) = \prod_{i=1}^N r_{\mathrm{sr}}^i(\sigma(x))$,
     and existence of a pure strategically robust Wardrop equilibrium via Kakutani's fixed-point
     theorem (`GameTheory.kakutani_fixed_point`), together with the player-specific robustness
     extension (`IsHeterogeneousStrategicallyRobustWardropEquilibrium`, `heterogeneousAugmentedGame`,
     `exists_isHeterogeneousStrategicallyRobustWardropEquilibrium`).
3. **Proximal-best response algorithm (Section II-D, `ProximalBestResponse.lean`)**:
   - Well-posedness of proximal-best response steps (`exists_isProximalBestResponseStep`), exact
     equivalence of fixed points with standard Wardrop equilibria of $\mathcal{G}_\varepsilon$
     (`isWardropEquilibrium_augmentedGame_iff_isProximalBestResponseFixedPoint`), and convergence of
     iterates to a pure strategically robust Wardrop equilibrium of $\mathcal{G}$
     (`isStrategicallyRobustWardropEquilibrium_of_tendsto_isProximalBestResponseStep`).
4. **Convex conjugate reformulation and affine-price games (Section II-C, Appendices C & D,
   `ConvexReformulation.lean`, `FiniteDimDuality.lean`, `ConvexDualAttainment.lean`,
   `AffineGames.lean`)**:
   - Corollary 1 (`corollary1DualObjective`, `augmentedCost_le_corollary1DualObjective`) built on
     canonical `TauCeti` Fenchel conjugates, `TauCeti.recessionFun` closed perspectives, and
     `TauCeti.dualNormPerspective`, together with the non-attainment counterexample without
     constraint qualification (`corollary1_not_attained_without_slater`) and adjusted formulations both
     unconditionally via `sInf` in finite dimensions (`augmentedCost_eq_sInf_corollary1DualObjective`)
     and via exact attainment (`IsLeast`) on arbitrary real normed spaces under Slater's condition
     (`exists_nonneg_corollary1DualObjective_eq_augmentedCost`, `isLeast_corollary1DualObjective`).
   - Example 1 and Appendix D (`partialCostConjugate_affinePriceGame`,
     `perspectiveConjugateEReal_boxLowerConstraint`, `perspectiveConjugateEReal_boxUpperConstraint`,
     `affineDualObjective`, `affineDualObjectiveReal`,
     `affinePriceGame_augmentedCost_eq_sInf_affineDualObjective`, `isLeast_affineDualObjective`,
     `isLeast_affineDualObjectiveReal`, and concrete $N = 2, n = 2$ example
     `affinePriceGame_example_witness`).
5. **EV charging and coordination via robustification (Section III, `EVCharging.lean`)**:
   - Section III-A general EV charging game (`evChargingGame`), verification of Assumptions 1 and 2,
     existence of equilibria, closed-form worst-case/dual costs and large-$\sigma_{\max}$
     invariance (`evChargingGame_worstCaseCost_eq_of_sufficiently_large_sigma_max`,
     `evChargingGame_isStrategicallyRobustWardropEquilibrium_iff_of_sufficiently_large_sigma_max`,
     `evChargingGame_augmentedCost_eq_closed_form`), and the noon-indexed $N = 100, n = 24$ case
     study (`caseStudyEVGame`, `exists_caseStudyEV_strategicallyRobustWardropEquilibrium`).
   - Sections III-B & III-C social cost (`evSocialCost`), average-cost identity when $d_k = 0$,
     price of anarchy (`evPriceOfAnarchy`, `one_le_evPriceOfAnarchy`), and analytical verification
     in the $N$-player 24-hour two-regime EV charging game (`twoRegimeEVGame`): minimum social cost
     $\frac{27}{4}c$, standard Wardrop equilibrium $\mathrm{PoA}(0) = 4/3$, refutation of
     $\mathrm{PoA} = 1$ for all $0 \le \varepsilon < 3/2$ including $\varepsilon = 6/5$ (symmetric
     equilibrium has $\mathrm{PoA} = 76/75$), and sharp perfect coordination $\mathrm{PoA}(3/2) = 1$
     with strictly lower realized nominal cost $\frac{27}{4}c < 9c$ for every player (instantiated
     also at $N = 100, c = 3/20$). The numerical CVXPY/MOSEK plots (`figures/plot_charging_*.tex`
     and `results/*.csv`) are empirical numerical experiments; see `## Formalization Notes` for the
     $\varepsilon$ versus $\varepsilon^2$ note on `results/aggregative_poa_charging_game_N=100_poa.csv`.

## Section-to-Module Mapping

| Paper Section / Item | Lean Module | Primary Declarations |
|:--- |:--- |:--- |
| Section II, Assumption 1 | `Papers/arxiv_2604_23669/Defs.lean` | `AggregativeGame`, `AggregativeGame.jointActionSet`, `AggregativeGame.aggregateImage`, `IsConvexAggregativeGame`, `IsConvexAggregativeGame.jointActionSet_compact`, `IsConvexAggregativeGame.aggregateImage_compact` |
| Section II-A, Assumption 2 | `Papers/arxiv_2604_23669/Defs.lean` | `IsCompactAggregateSpace`, `isCompactAggregateSpace_aggregateImage` |
| Section II-A, Ambiguity set $W_p(\mu, \delta_\sigma)$ & $\mathcal{B}_\varepsilon(\delta_\sigma)$ | `Papers/arxiv_2604_23669/Defs.lean` | `probMeasuresOn`, `wassersteinDistToDirac`, `ambiguitySet`, `wassersteinDistToDirac_eq_eLpNorm`, `mem_ambiguitySet_iff_lintegral_le`, `mem_ambiguitySet_iff_integral_le`, `dirac_mem_ambiguitySet_of_dist_le` |
| Section II-A, Definition 1 (Eq. (1)) & remarks | `Papers/arxiv_2604_23669/Defs.lean`, `Papers/arxiv_2604_23669/Existence.lean` | `AggregativeGame.expectedCost`, `AggregativeGame.worstCaseCost`, `AggregativeGame.IsStrategicallyRobustWardropEquilibrium`, `AggregativeGame.IsWardropEquilibrium`, `AggregativeGame.IsSecurityStrategy`, `ambiguitySet_zero_eq_singleton_dirac`, `AggregativeGame.worstCaseCost_zero`, `AggregativeGame.isStrategicallyRobustWardropEquilibrium_zero_iff`, `ambiguitySet_eq_probMeasuresOn_of_dist_le`, `AggregativeGame.worstCaseCost_eq_sSup_of_dist_le`, `AggregativeGame.isStrategicallyRobustWardropEquilibrium_iff_isSecurityStrategy_of_dist_le`, `AggregativeGame.IsHeterogeneousStrategicallyRobustWardropEquilibrium`, `AggregativeGame.exists_isHeterogeneousStrategicallyRobustWardropEquilibrium` |
| Section II-B, Theorem 1 & Appendix A Steps 1–4 | `Papers/arxiv_2604_23669/Existence.lean` | `AggregativeGame.convexOn_worstCaseCost`, `AggregativeGame.continuousOn_worstCaseCost`, `AggregativeGame.nonempty_strategicallyRobustBestResponse`, `AggregativeGame.isCompact_strategicallyRobustBestResponse`, `AggregativeGame.convex_strategicallyRobustBestResponse`, `AggregativeGame.hasClosedGraphOn_strategicallyRobustBestResponse`, `AggregativeGame.jointStrategicallyRobustBestResponse`, `AggregativeGame.hasClosedGraphOn_jointStrategicallyRobustBestResponse`, `AggregativeGame.exists_isStrategicallyRobustWardropEquilibrium` |
| Section II-C, Proposition 1 (Eq. (2)) & Appendix B | `Papers/arxiv_2604_23669/Defs.lean`, `Papers/arxiv_2604_23669/Existence.lean` | `AggregativeGame.dualBound`, `AggregativeGame.augmentedActionSet`, `AggregativeGame.augmentedCost`, `AggregativeGame.augmentedGame`, `AggregativeGame.expectedCost_le_augmentedCost`, `AggregativeGame.worstCaseCost_le_augmentedCost`, `AggregativeGame.augmentedCost_zero_lt_of_dualBound_lt`, `AggregativeGame.continuous_augmentedCost`, `AggregativeGame.convexOn_augmentedCost`, `AggregativeGame.exists_mem_Icc_dualBound_augmentedCost_eq_worstCaseCost`, `AggregativeGame.worstCaseCost_eq_sInf_augmentedCost_Icc`, `AggregativeGame.isConvexAggregativeGame_augmentedGame`, `AggregativeGame.isStrategicallyRobustWardropEquilibrium_iff_exists_augmentedGame_isWardropEquilibrium`, `AggregativeGame.heterogeneousAugmentedGame`, `AggregativeGame.isHeterogeneousStrategicallyRobustWardropEquilibrium_iff_exists_augmentedGame` |
| Section II-C, Corollary 1 (Eq. (3)) & Appendix C | `Papers/arxiv_2604_23669/ConvexReformulation.lean`, `Papers/arxiv_2604_23669/FiniteDimDuality.lean`, `Papers/arxiv_2604_23669/ConvexDualAttainment.lean` | `AggregativeGame.partialCostConjugate`, `convexConstraintAggregateSpace`, `perspectiveConjugateEReal`, `dualNormOptPenalty`, `fenchelConjugate_mul_norm_sub_eq_dualNormOptPenalty`, `corollary1DualObjective`, `augmentedCost_le_corollary1DualObjective`, `corollary1_not_attained_without_slater`, `augmentedCost_eq_sInf_corollary1DualObjective`, `exists_nonneg_corollary1DualObjective_eq_augmentedCost`, `isLeast_corollary1DualObjective`, `exists_nonneg_corollary1DualObjective_eq_augmentedCost_of_coe` |
| Section II-C, Example 1 & Appendix D | `Papers/arxiv_2604_23669/AffineGames.lean` | `hadamardProd`, `affinePrice`, `affinePriceCost`, `affinePriceGame`, `boxAggregateSpace`, `boxLowerConstraint`, `boxUpperConstraint`, `boxConstraints`, `convexConstraintAggregateSpace_boxConstraints`, `partialCostConjugate_affinePriceGame`, `fenchelConjugate_boxLowerConstraint`, `perspectiveConjugateEReal_boxLowerConstraint`, `fenchelConjugate_boxUpperConstraint`, `perspectiveConjugateEReal_boxUpperConstraint`, `affineDualObjective`, `affineDualObjectiveReal`, `affineDualObjective_of_pos`, `corollary1DualObjective_boxAffine_eq`, `affinePriceGame_augmentedCost_le_affineDualObjective`, `affinePriceGame_augmentedCost_eq_sInf_affineDualObjective`, `exists_nonneg_affineDualObjective_eq_augmentedCost`, `isLeast_affineDualObjective`, `isLeast_affineDualObjectiveReal`, `affinePriceGame_example_witness` |
| Section II-D, Solution Methods | `Papers/arxiv_2604_23669/ProximalBestResponse.lean` | `AggregativeGame.proximalBestResponseObjective`, `AggregativeGame.IsProximalBestResponseStep`, `AggregativeGame.convex_augmentedActionSet`, `AggregativeGame.exists_isProximalBestResponseStep`, `AggregativeGame.isWardropEquilibrium_augmentedGame_iff_isProximalBestResponseFixedPoint`, `AggregativeGame.isStrategicallyRobustWardropEquilibrium_of_isProximalBestResponseFixedPoint`, `AggregativeGame.isStrategicallyRobustWardropEquilibrium_of_tendsto_isProximalBestResponseStep` |
| Section III-A, EV Charging Formulation & Large-$\sigma_{\max}$ Invariance | `Papers/arxiv_2604_23669/EVCharging.lean` | `evActionSet`, `evPrice`, `evAggregate`, `evCost`, `evChargingGame`, `evBoxAggregateSpace`, `isConvexAggregativeGame_evChargingGame`, `isCompactAggregateSpace_evBoxAggregateSpace`, `exists_evChargingGame_isStrategicallyRobustWardropEquilibrium`, `evChargingGame_worstCaseCost_eq_of_sufficiently_large_sigma_max`, `evChargingGame_isStrategicallyRobustWardropEquilibrium_iff_of_sufficiently_large_sigma_max`, `evChargingGame_augmentedCost_eq_closed_form`, `evChargingGame_augmentedCost_eq_of_sufficiently_large_sigma_max`, `caseStudyUpperBound`, `caseStudyEVGame`, `isConvexAggregativeGame_caseStudyEVGame`, `exists_caseStudyEV_strategicallyRobustWardropEquilibrium` |
| Sections III-B & III-C, Social Cost, PoA & Two-Regime Coordination | `Papers/arxiv_2604_23669/EVCharging.lean` | `evSocialCost`, `evSocialCost_zero_baseDemand_eq_avg_cost`, `evPriceOfAnarchy`, `one_le_evPriceOfAnarchy`, `evPriceOfAnarchy_eq_one_iff`, `twoRegimeUpperBound`, `twoRegimeAlpha`, `twoRegimeBeta`, `twoRegimeEVCost`, `twoRegimeEVGame`, `twoRegimeEVStdProfile`, `twoRegimeEVOptProfile`, `twoRegimeEVSymProfile`, `isConvexAggregativeGame_twoRegimeEVGame`, `isCompactAggregateSpace_twoRegimeEVGame`, `twoRegimeEVGame_worstCaseCost_eq`, `twoRegimeEVGame_sInf_socialCost_eq`, `isStrategicallyRobustWardropEquilibrium_twoRegimeEVSymProfile`, `isWardropEquilibrium_twoRegimeEVStdProfile`, `twoRegimeEVGame_priceOfAnarchy_std_eq`, `not_isStrategicallyRobustWardropEquilibrium_twoRegimeEVOptProfile_six_fifths`, `twoRegimeEVGame_priceOfAnarchy_ne_one_of_lt_three_halves`, `twoRegimeEVGame_priceOfAnarchy_sym_six_fifths_eq`, `isStrategicallyRobustWardropEquilibrium_twoRegimeEVOptProfile`, `twoRegimeEVGame_priceOfAnarchy_opt_eq_one`, `twoRegimeEVGame_nominal_cost_opt_lt_std`, `twoRegimeEV_caseStudy_refutation_at_six_fifths`, `twoRegimeEV_caseStudy_no_poA_one_six_fifths`, `twoRegimeEV_caseStudy_coordination_at_three_halves` |

## Formalization Notes

1. **Missing constraint qualification for dual attainment in Corollary 1 and Eq. (3)
   (`chapters/2_theory.tex:186-210`)**:
   - *Source discrepancy*: Corollary 1 states that when $J^i(x^i, \cdot)$ is concave and
     $\mathcal{X}_\sigma = \{\sigma \in \mathbb{R}^n : f_k(\sigma) \le 0 \;\forall k\}$ with lower
     semicontinuous convex constraints $f_k : \mathbb{R}^n \to \mathbb{R} \cup \{+\infty\}$, the
     augmented cost $\tilde{J}_\varepsilon^i((x^i, \lambda^i), \sigma)$ equals the minimum (`\min`)
     of the Fenchel–Lagrangian dual objective over $v, z_k \in \mathbb{R}^n$ and
     $\tau_k \in \mathbb{R}_{\ge 0}$, without stating a constraint qualification such as Slater's
     condition. Without a constraint qualification, the dual infimum need not be attained.
   - *Formalized counterexample* (under standard Lean axioms):
     `Papers.arxiv_2604_23669.corollary1_not_attained_without_slater`
     (`Papers/arxiv_2604_23669/ConvexReformulation.lean`) constructs a convex aggregative game on
     `EuclideanSpace ℝ (Fin 1)` ($N = 1$, $J^0(x, \sigma) = \sigma_0 + 1$, smooth quadratic
     constraint $f_0(\sigma) = \sigma_0^2 \le 0$ giving compact nonempty $\mathcal{X}_\sigma = \{0\}$,
     $p = 2$, $\varepsilon = 1$, $\lambda = 1$, $\sigma = 0$) where the augmented cost is $2$ while
     `corollary1DualObjective` is strictly greater than $2$ for all $(v, z, \tau \ge 0)$.
   - *Adjusted formulations*:
     - Unconditional finite-dimensional strong `sInf` duality (`\inf` replacing `\min`):
       `Papers.arxiv_2604_23669.augmentedCost_eq_sInf_corollary1DualObjective`
       (`Papers/arxiv_2604_23669/FiniteDimDuality.lean`).
     - Exact dual attainment (`\min` / `IsLeast`) on general real normed spaces under Slater's
       condition ($\exists \sigma_0,\; \forall k,\; f_k(\sigma_0) < 0$ with $f_k$ locally bounded
       above around $\sigma_0$) and continuous concave $J^i(x^i, \cdot)$:
       `Papers.arxiv_2604_23669.exists_nonneg_corollary1DualObjective_eq_augmentedCost`,
       `Papers.arxiv_2604_23669.isLeast_corollary1DualObjective`, and
       `Papers.arxiv_2604_23669.exists_nonneg_corollary1DualObjective_eq_augmentedCost_of_coe`
       (`Papers/arxiv_2604_23669/ConvexDualAttainment.lean`).

2. **Perfect-coordination robustness level $\varepsilon = 1.2$ versus $\varepsilon^* = 3/2$ in
   the two-regime EV charging model (`chapters/3_ev_charging.tex:36,122`,
   `figures/plot_charging_PoA.tex`)**:
   - *Source discrepancy*: For the $N$-player, $24$-hour EV charging game of Section III-C with zero
     base demand ($d_k = 0$), constant price $p_k(\sigma_k) = c$ ($c = 0.15$) on 9 overnight hours
     (5pm–1am), linear price $p_k(\sigma_k) = c\,\sigma_k$ on 9 overnight hours (2am–10am),
     $\bar{x}_k^i = 2$ on those 18 hours ($0$ on 11am–4pm), and required energy $\theta^i = 9$,
     Section III-C (`chapters/3_ev_charging.tex:122`) and Figure 5 (`chapters/3_ev_charging.tex:36`)
     state that players achieve perfect coordination ($\mathrm{PoA} = 1$) at $\varepsilon = 1.2$.
     Under the paper's type-$2$ Wasserstein ambiguity set $W_2(\mu, \delta_\sigma) \le \varepsilon$
     with $\sigma_{\max} \ge 2$, $\varepsilon = 6/5$ does not sustain the socially optimal profile or
     any $\mathrm{PoA} = 1$ equilibrium (in `results/aggregative_poa_charging_game_N=100_poa.csv`,
     the empirical CVXPY plot achieves $\mathrm{PoA} \approx 1$ near $\sqrt{3/2} \approx 1.225$,
     consistent with evaluating the dual program with $\varepsilon^2$ in place of $\varepsilon$).
   - *Formalized refutations* (under standard Lean axioms in `Papers/arxiv_2604_23669/EVCharging.lean`):
     - `Papers.arxiv_2604_23669.not_isStrategicallyRobustWardropEquilibrium_twoRegimeEVOptProfile_six_fifths`:
       the socially optimal profile ($1/2$ on all 18 active hours) is not a strategically robust
       Wardrop equilibrium at $\varepsilon = 6/5$ for any $N > 0$ and $c > 0$.
     - `Papers.arxiv_2604_23669.twoRegimeEVGame_priceOfAnarchy_ne_one_of_lt_three_halves` and
       `Papers.arxiv_2604_23669.twoRegimeEV_caseStudy_no_poA_one_six_fifths`: for every
       $0 \le \varepsilon < 3/2$ (in particular $\varepsilon = 6/5$, including $N = 100, c = 3/20$),
       no strategically robust Wardrop equilibrium (symmetric or asymmetric) achieves $\mathrm{PoA} = 1$.
     - `Papers.arxiv_2604_23669.twoRegimeEVGame_priceOfAnarchy_sym_six_fifths_eq` and
       `Papers.arxiv_2604_23669.twoRegimeEV_caseStudy_refutation_at_six_fifths`: at
       $\varepsilon = 6/5$, the symmetric equilibrium puts $2/5$ on constant-price hours and $3/5$
       on linear-price hours and yields $\mathrm{PoA} = 76/75 > 1$.
   - *Adjusted formulation*: Exact coordination ($\mathrm{PoA} = 1 < 4/3 = \mathrm{PoA}(0)$, with strictly
     lower nominal cost $\frac{27}{4}c < 9c$ for every player) holds at $\varepsilon^* = 3/2$,
     formalized in
     `Papers.arxiv_2604_23669.isStrategicallyRobustWardropEquilibrium_twoRegimeEVOptProfile`,
     `Papers.arxiv_2604_23669.twoRegimeEVGame_priceOfAnarchy_opt_eq_one`,
     `Papers.arxiv_2604_23669.twoRegimeEVGame_nominal_cost_opt_lt_std`, and
     `Papers.arxiv_2604_23669.twoRegimeEV_caseStudy_coordination_at_three_halves`.

## Source & Attribution

- **Title**: *Strategically Robust Aggregative Games*
- **Author(s)**: Andreas Feik, Nicolas Lanzetti, Saverio Bolognani, Florian Dörfler, Dario Paccagnan
- **Copyright**: Copyright © 2026 Andreas Feik, Nicolas Lanzetti, Saverio Bolognani, Florian Dörfler, Dario Paccagnan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.23669 (`arXiv:2604.23669v1`); arXiv cs.GT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
