# Formalization of *Cover meets Robbins while Betting on Bounded Data: $\ln n$ Regret and Almost Sure $\ln\ln n$ Regret* (`arXiv:2604.20172v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Cover meets Robbins while Betting on Bounded Data: $\ln n$ Regret and Almost Sure $\ln\ln n$ Regret*
- **Author(s)**: Shubhada Agrawal, Aaditya Ramdas
- **Copyright**: Copyright © 2026 Shubhada Agrawal, Aaditya Ramdas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.20172 (`arXiv:2604.20172v3`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This package formalizes the full bounded-data (`X_t ∈ [0, 1]`) theory of `arXiv:2604.20172v3` (`Bounded_CR_main.tex`, `Bounded_CR_content_revised.tex`, and `Bounded_CR_Appendix.tex`) with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), inside `namespace Papers.arxiv_2604_20172`:

- **Canonical carriers reused**:
  - `PaperLib.Statistics.CoinBetting.MixtureMartingale` (`mixtureProcess`, `isTestMartingale_mixtureProcess`, `ae_mixtureProcess_eq_integral`, `uniformIccMeasure`)
  - `PaperLib.Statistics.Sequential.ConfidenceSequence` (`bettingWealthProcess`, `stronglyAdapted_bettingWealthProcess`, `isTestMartingale_bettingWealthProcess`, `IsTestSupermartingale`, `IsEProcess.measureReal_exists_one_div_le`)
  - `PaperLib.InformationTheory.KullbackLeibler.BoundedMeanProjection` (`InformationTheory.klInfEq`, `klInfGe`, `klInfLe`, `klDualObj`, `klDualSup`)
  - `PaperLib.Probability.Concentration.HartmanWintner.Basic` (`ProbabilityTheory.iIndepFun.ae_hartman_wintner`)
  - `TauCeti.Probability.Independence.InfinitePi` (`TauCeti.Probability.iIndepFun_eval_infinitePi`, `MeasureTheory.Measure.identDistrib_eval_infinitePi`)
  - `TauCeti.Probability.Process.EmpiricalMeasure` (`TauCeti.Probability.empiricalMeasure`)
  - `TauCeti.Probability.StrongLaw` (`TauCeti.Probability.strong_law_ae_infinitePi`)
- **Note on Table 1 (`\label{tab:comparison}`, Appendix G)**: The bounded-data rows summarize results formalized across the modules below; the sub-Gaussian rows cite prior work (`agrawal2025regret`) as background comparison (and Row 7's Hedge combines `agrawal2025regret`'s sub-Gaussian components via the general hedging inequality of `aggregateWealth` / `prop:BOB` in [`BestOfBothWorlds.lean`](Papers/arxiv_2604_20172/BestOfBothWorlds.lean)).

## Formalization Notes

None.

## Module Map

All modules live under `Papers/arxiv_2604_20172/` and are re-exported by [`Papers/arxiv_2604_20172.lean`](Papers/arxiv_2604_20172/).

1. [`BettingSetup.lean`](Papers/arxiv_2604_20172/BettingSetup.lean) (Sec. 2 `sec:prelims`, App. D `app:bettinggame`) — Betting domain `betInterval m₀`, `singleBetWealth`, `optimalWealth`, `optimalBet`, `mixtureWealth`, `regret`, `villeEvent`, `limsupBoundedEvent`, `lilEvent`, elementary logarithm/exponential inequalities, and quadratic predictable variation `perRoundEVar` for test martingales.
2. [`UniformMixture.lean`](Papers/arxiv_2604_20172/UniformMixture.lean) (Sec. 3 `sec:logregret`, App. A `app:proof_warmuplogTregret`) — Uniform mixture `uniformMixtureWealth`, `O(ln n)` regret (`th:ville_gaussianmixture`), pathwise lower bound `1/2 * ln V_n - O(1)` (`lem:cover-lower`), Ville/LIL supermartingale events, and non-vacuity witness `exists_nontrivial_coverLower_example`.
3. [`RobbinsPrior.lean`](Papers/arxiv_2604_20172/RobbinsPrior.lean) (Sec. 4 `sec:regretbound`, Eq. `eq:mixwealthbdd`, App. B) — Normalization constant `robbinsConstant`, normalized modified Robbins density `robbinsPrior` on `betInterval m₀` (`∫ robbinsPrior = 1`), `robbinsMixtureWealth`, and local quadratic regret bounds (`lem:regbound1`, `lem:regbound2.5`).
4. [`RobbinsSmallDrift.lean`](Papers/arxiv_2604_20172/RobbinsSmallDrift.lean) (App. B) — Small-drift `optimalBet` bounds (`lem:boundlambdastar`, `lem:boundryimpliesratiobound`) and interior/boundary regret bounds (`lem:bound_smalldrift_interior`, `lem:bound_smalldrift_bdry`).
5. [`RobbinsMedDrift.lean`](Papers/arxiv_2604_20172/RobbinsMedDrift.lean) (App. B) — Medium-drift `optimalBet` localization and iterated-logarithm regret bounds (`lem:bounded_meddrift`, `cor:bounded_meddrift_loglog_Kalpha`).
6. [`RobbinsLargeDrift.lean`](Papers/arxiv_2604_20172/RobbinsLargeDrift.lean) (App. B) — Large-drift optimal wealth lower bound (`lem:lbwealthstar`) and regret bound (`lem:bounded_largedrift`).
7. [`RobbinsRegret.lean`](Papers/arxiv_2604_20172/RobbinsRegret.lean) (Sec. 4, Thm. `th:bddregretbound`) — Exhaustive 4-branch pathwise regret bound, Ville-event `O(ln ln V_n + ln(1/α))` regret (`robbinsMixture_regret_ville`), `robbinsMeasure`, test-martingale/supermartingale guarantees, and antithetic `≤ 1` bound `robbinsMixtureWealth_antithetic_le_one`.
8. [`RobbinsIteratedLog.lean`](Papers/arxiv_2604_20172/RobbinsIteratedLog.lean) (Sec. 4, Thm. `th:lilasregretV`, App. B.1 `app:proof_lilasregret`) — Eventual `(1 + o(1)) ln ln V_n` regret and SLLN on `lilEvent` and almost surely under test-supermartingale laws with `V_n → ∞`.
9. [`RobbinsRegretSharpness.lean`](Papers/arxiv_2604_20172/RobbinsRegretSharpness.lean) (Sec. 4, Rem. `rem:regret-sharpness`) — Sharpness of the leading constant `1`: construction of an antithetic `b / √k` sequence attaining `limsup R_n / ln ln V_n = 1` (`exists_antithetic_sqrt_subiterLog_regret`, `limsup_robbinsMixture_regret_div_log_log_eq_one_of_lilEvent`), almost-sure equality under test-supermartingale laws, and unconditional i.i.d. stochastic sharpness (`ae_limsup_robbinsMixture_regret_div_log_log_eq_one_of_iid`, `ae_limsup_robbinsMixture_regret_div_log_log_eq_one_of_infinitePi`).
10. [`KlInfContinuity.lean`](Papers/arxiv_2604_20172/KlInfContinuity.lean) (Sec. 5 `sec:growthrate`) — `klInfEq` positivity and dual representation on `probMeasuresOnIcc`, continuity of `Q ↦ (klInfEq Q m₀).toReal`, and a.s. empirical convergence under i.i.d. laws (`TauCeti.Probability.empiricalMeasure`).
11. [`OrabonaJunPrior.lean`](Papers/arxiv_2604_20172/OrabonaJunPrior.lean) (App. E `app:OJ`) — Restricted Robbins prior `ojPrior` on `[-1, 1]`, restricted comparator `ojOptimalWealth` and `ojMixtureWealth`, `ojRegret`, and quadratic/interior comparator bounds.
12. [`OrabonaJunRegret.lean`](Papers/arxiv_2604_20172/OrabonaJunRegret.lean) (App. E.1 Thm. `th:bddregretbound_OJ`, App. E.2 `app:OJRegretFull`) — Restricted `O(ln ln V_n)` regret (`th:bddregretbound_OJ`), full-comparator comparison (`cor:WnstarWRTWnstarOJ`, `prop:lilregretoje_alpha`), and linear regret on `X_i ≡ 1` (`rem:linearOJregret`, `ojMixture_linear_regret_on_ones`).
13. [`GrowthRates.lean`](Papers/arxiv_2604_20172/GrowthRates.lean) (Sec. 4 Rem. `rem:lognRobbinsregret`, Sec. 5 `eq:loggrowthrate`, `eq:modrobbinsgrowthrate`, App. E.2 Rem. `rem:linearOJregret`) — `O(ln n)` regret for modified Robbins (`robbinsMixture_regret_le_log_add_one`), optimal `klInfEq` i.i.d. growth rates for `uniformMixtureWealth` and `robbinsMixtureWealth`, exact `klInfEq (dirac 1) m₀ = log (1 / m₀)`, and suboptimal growth of `ojMixtureWealth` on `δ₁` (`ae_ojMixture_suboptimal_growth_on_dirac_one`).
14. [`BestOfBothWorlds.lean`](Papers/arxiv_2604_20172/BestOfBothWorlds.lean) (Sec. 6.2 `sec:BOB`, Prop. `prop:BOB`, App. C `app:proof_prop:BOB`) — Hedge `bobWealth = aggregateWealth s₀ (uniformMixtureWealth) (ojMixtureWealth)`, `O(ln n)` worst-case regret, `O(ln ln V_n)` Ville-event regret, and optimal `klInfEq` growth rate (`ae_bobWealth_prop_summary`).
15. [`SupermartingaleCounterexample.lean`](Papers/arxiv_2604_20172/SupermartingaleCounterexample.lean) (App. F `app:supermartingale`, Eq. `eq:supermg-condition`) — Supermartingale step equivalence, adaptive `{0, 1}^ℕ` laws `counterexampleLaw` and `continuousCounterexampleLaw` with `P_δ(X_n = 1 | ℱ_{n-1}) = m₀ + δ · sign(A_{n-1})`, separations of `IsTestSupermartingale` from `Martingale` for both two-point and all four continuous mixtures, and the joint domain non-vacuity theorem `exists_nontrivial_joint_domain_example`.

## Verification

Build the entire formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with:

```bash
lake build
```
