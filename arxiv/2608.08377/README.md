# Price Information Is Not Enough: Ordering and Decision Rules in Storage Bidding

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, theorems, propositions, corollaries, and
analytical mechanisms in Brieuc Le Roux-Tardif, *Price Information Is Not Enough: Ordering and
Decision Rules in Storage Bidding* (`arXiv:2608.08377v1`).

## Scope

- Every declaration in `Papers.arxiv_2608_08377` is proved under **standard Lean axioms**
  (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.
- All mathematical definitions, assumptions, lemmas, propositions, theorems, corollaries, and
  analytical constructions in Sections III–VII and Appendices A–B are formalized across the eleven
  submodules listed below. Empirical French day-ahead market backtest figures in Sections V–VI
  (`results_macros.tex`, plotted in Figures 2–3) are experimental measurements from historical
  price series and sit outside the mathematical theorem scope, while every analytical mechanism
  (AWGN channel capacity upper bounds, conjugate diagonal Gaussian posterior optimality, large-noise
  convergence to climatology, non-monotonicity and misspecified shrinkage loss, `[0, 100]` ordinal
  bidding, extreme-swap revenue destruction, and intra-day state-of-charge binding counterexamples)
  is formalized and proved.

## Formalization Notes

None. (No compiled mathematical discrepancies were found in `arXiv:2608.08377v1`. On degenerate
constant settlement price vectors where all pairwise spreads vanish, `spreadRankScore` totalizes
`0 / 0` to `0`.)

## Module Map

- [`Papers/arxiv_2608_08377.lean`](Papers/arxiv_2608_08377/) — root export module importing all
  eleven submodules.
- [`Papers/arxiv_2608_08377/FeasibleSet.lean`](Papers/arxiv_2608_08377/FeasibleSet.lean) — Section III.A and Appendix A:
  daily revenue $\langle x, p \rangle$ (Eq. 1), throughput $L(X) = \max_{x \in X} \|x\|_1$ (Eq. 2)
  on `Optimization.l1Norm`, support function $h_X(p)$ (Eq. 3) on
  `VariationalAnalysis.supportFun`, Borel-measurable optimal schedule selector
  `optSchedule` via `MeasureTheory.measurableArgmaxSelector`, convexity, positive homogeneity, and
  $L(X)$-Lipschitz continuity for $\|\cdot\|_\infty$.
- [`Papers/arxiv_2608_08377/PhysicalAsset.lean`](Papers/arxiv_2608_08377/PhysicalAsset.lean) — Assumption 1 and Section V.A:
  state-of-charge trajectory $e_k$, physical storage schedule sets $X$ (`physicalStorageSet`) and
  $X_{\mathrm{excl}}$ (`physicalStorageSetWithExclusion`), compactness, strict inclusion and
  non-convexity under simultaneous charge/discharge exclusion, throughput bound
  $L(X) \le (1 + 1/\eta^2) B$, positivity of throughput, and exact calibration
  $L(X) = 111/17 \in (6.529, 6.530)$ for the $1\,\mathrm{MW}/2\,\mathrm{MWh}$, $\eta^2 = 0.85$,
  $1.5$-cycle asset.
- [`Papers/arxiv_2608_08377/RankScore.lean`](Papers/arxiv_2608_08377/RankScore.lean) — Section VII.C: spread-weighted rank
  score $\mathrm{SR}(\hat p, \pi)$ (Eq. 8), $[-1, 1]$ bounds, concordant/discordant extrema
  ($\pm 1$), invariance under strictly increasing transformations, joint Borel measurability, and
  zero expectation under an independent uniformly random ordering.
- [`Papers/arxiv_2608_08377/DecisionProblem.lean`](Papers/arxiv_2608_08377/DecisionProblem.lean) — Section III.B and
  Appendix A: native probability space $(\Omega, \mathcal{F}, P)$ model with $\sigma(C)$ and
  $\sigma(C, S)$, posterior-mean sufficiency for $J(g, S)$ and $V(S \mid C)$ (Eq. 4), optimal
  measurable policies and $(C, S)$-rules attaining $V(S \mid C)$, conditional Jensen hierarchy
  $V_0 \le V(S \mid C) \le V_\star$, and `MeasureTheory.condExp` / `ProbabilityTheory.condDistrib`
  disintegration bridges.
- [`Papers/arxiv_2608_08377/RelaxedTransport.lean`](Papers/arxiv_2608_08377/RelaxedTransport.lean) — Section IV.C and
  Appendix B: intra-day state-of-charge relaxation $\tilde X \supseteq X$ (`relaxedStorageSet`),
  energy transport plans $m_{ij} \ge 0$, marginal realizability, and continuous-knapsack greedy
  sorted-pairing schedules.
- [`Papers/arxiv_2608_08377/InformationBound.lean`](Papers/arxiv_2608_08377/InformationBound.lean) — Sections IV.A, VI.H,
  and Appendix A: conditionally $s$-sub-Gaussian price laws (Assumption 2), Hoeffding's
  bounded-price lemma ($s = \Omega / 2$), Bobkov–Götze transport–entropy and Kantorovich–Rubinstein
  Wasserstein-1 bounds, KL disintegration of `InformationTheory.condMutualInfoRV`, the
  Euros-per-nat theorem $0 \le V(S \mid C) - V_0 \le \min\{V_\star - V_0, L(X) s
  \sqrt{2 I(S; \Pi \mid C)}\}$ (Theorem 1, Eq. 5), the minimum-information requirement
  (Corollary 2, Eq. 6), model-implied falsification clauses, and a joint non-vacuity witness on
  $X_{\mathrm{excl}}$.
- [`Papers/arxiv_2608_08377/OrdinalSufficiency.lean`](Papers/arxiv_2608_08377/OrdinalSufficiency.lean) — Sections IV.C,
  VI.C, and Appendix B: continuous-knapsack optimality, Borel measurability of
  `canonicalGreedySchedule`, ordinal sufficiency on $\tilde X$ (Proposition 3), rank sufficiency and
  single-pair inversion loss $\delta(1 + 1/\eta^2)(p_j - p_i)$ (Corollary 4), mismatched-transfer
  bounds, and an explicit MSE-vs-order separation witness.
- [`Papers/arxiv_2608_08377/ExtremeSwap.lean`](Papers/arxiv_2608_08377/ExtremeSwap.lean) — Sections IV.C, VI.E, and
  Conclusion: extreme-entry swap operator `swapExtreme` and revenue destruction below `0`, $V_0$,
  and $V(S \mid C)$ on $\tilde X$, $X$, and $X_{\mathrm{excl}}$, `[0, 100]` ordinal bidder
  `linRankBid` attaining $V_\star$ on $\tilde X$ and $X_{\mathrm{excl}}$ while erasing the
  spread-profitability threshold, and an explicit intra-day state-of-charge binding non-ordinality
  counterexample on $X$ and $X_{\mathrm{excl}}$.
- [`Papers/arxiv_2608_08377/GaussianCapacity.lean`](Papers/arxiv_2608_08377/GaussianCapacity.lean) — Sections V.B–C and
  VI.H: isotropic AWGN signal model $S = \Pi + \varepsilon$ (`HasIsotropicAWGN`), per-interval and
  pooled AWGN mutual information ceilings, nested Gaussian garbling monotonicity, upper-bound
  plug-in soundness for Eq. 5 and Section VI.H, conjugate diagonal Gaussian posterior optimality, and
  a joint non-vacuity witness.
- [`Papers/arxiv_2608_08377/DecisionRules.lean`](Papers/arxiv_2608_08377/DecisionRules.lean) — Sections V.C, VI.C, and
  VI.H: naive (`naiveBid`), pooled Gaussian shrinkage (`pooledShrinkageBid`), and heteroscedastic
  Gaussian shrinkage (`heteroscedasticShrinkageBid`) decision rules, together with pointwise and
  expected-revenue convergence of shrinkage plug-in policies to $V_0$ as $\sigma \to \infty$ for
  arbitrary compact nonempty feasible sets $X$.
- [`Papers/arxiv_2608_08377/GaussianFailureWitnesses.lean`](Papers/arxiv_2608_08377/GaussianFailureWitnesses.lean) —
  Sections V.C, VI.C, and VI.H: constructive probability-space witnesses on $X_{\mathrm{excl}}$
  showing (i) strict non-monotonicity of heteroscedastic shrinkage plug-in revenue in both noise
  $\sigma$ and mutual information $I(S; \Pi \mid C)$ with a dip below $V_0$ at intermediate noise,
  and (ii) misspecified Gaussian shrinkage earning strictly less than both the naive rule and
  climatology $V_0$.

## Source & Attribution

- **Title**: *Price Information Is Not Enough: Ordering and Decision Rules in Storage Bidding*
- **Author(s)**: Brieuc Le roux Tardif
- **Copyright**: Copyright © 2026 Brieuc Le roux Tardif (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.08377 (`arXiv:2608.08377v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
