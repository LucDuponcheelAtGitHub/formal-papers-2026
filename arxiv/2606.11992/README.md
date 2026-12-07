# Formalization of arXiv:2606.11992v1 (`On the hitting time of Hamiltonicity in bipartite Dirac graphs`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of every compiled definition, lemma, proposition, claim, theorem, corollary, and concluding problem from `arXiv:2606.11992v1` (`arxiv__1_.tex`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` placeholders and zero extra axioms. All declarations sit inside `namespace Papers.arxiv_2606_11992`.

## Source & Attribution

- **Title**: *On the hitting time of Hamiltonicity in bipartite Dirac graphs*
- **Author(s)**: Yiting Wang
- **Copyright**: Copyright © 2026 Yiting Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.11992 (`arXiv:2606.11992v1`); arXiv math.CO (2026) (formalized from the June 2026 initial submission `v1`, `arxiv__1_.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

- **Standard Lean axioms only**: Every result in `Papers/arxiv-2606.11992/` compiles cleanly under `propext`, `Classical.choice`, and `Quot.sound` using canonical `SimpleGraph`, `MeasureTheory`, `ProbabilityTheory`, binomial tail, SetBernoulli/Janson, multiplicative Chernoff, and binomial median infrastructure from `Mathlib`, `TauCeti`, and `PaperLib`.
- **Proposition 2.5 (`arxiv__1_.tex` lines 319–327, `arXiv:2606.11992v1`)**: The compiled source states that for $X \sim \mathrm{Bin}(n, p)$ and $t < np$, $\Pr(X \le t) \le t \binom{n}{t} p^t (1-p)^{n-t}$. Because the lower-tail sum $\sum_{\ell = 0}^{t} p_\ell$ includes $\ell = 0$, it has $t + 1$ summands rather than $t$; at $(n, p, t) = (2, 2/3, 1)$, all standing hypotheses hold strictly ($0 < t$, $0 < p < 1$, and $1 < 4/3$), yet $\Pr(\mathrm{Bin}(2, 2/3) \le 1) = 5/9 > 4/9$. Both the strict counterexample (`Papers.arxiv_2606_11992.binomial_real_le_not_le_mul_pmf_counterexample`) and the sharp corrected bound with factor `t + 1` valid for all $t \le np$ (`Papers.arxiv_2606_11992.binomial_real_le_le_succ_mul_pmf`) are formalized in `Papers/arxiv-2606.11992/Inequalities.lean` and used downstream.
- **Proposition 2.10 (`arxiv__1_.tex` lines 362–369, `arXiv:2606.11992v1`)**: The compiled statement omits the balancedness hypothesis $|A| = |B|$ (though the section's applications are to balanced bipartite graphs). Without $|A| = |B|$, both equivalences fail on $K_{2,3}$ (`Papers.arxiv_2606_11992.contain_twoFactor_unbalanced_counterexample`), where the $A$-side condition holds for all $S \subseteq A$ yet no spanning $2$-factor exists ($4 \ne 6$) and $T = B$ fails the $B$-side condition ($2 < 3$). The repaired equivalences (`Papers.arxiv_2606_11992.exists_twoFactor_iff_hall_left`, `exists_twoFactor_iff_hall_left_real`, `exists_twoFactor_iff_hall_right`, `exists_twoFactor_iff_hall_right_real`) in `Papers/arxiv-2606.11992/TwoFactors.lean` explicitly assume `IsBalancedBipartite G A B n`.
- **Dirac margin `ε > 0`**: `main_hitting_time_eq`, `existence_booster_pair`, `many_boosters`, `hitting_time_window_nat`, `small_property`, and `two_factor_exists` assume `0 < ε`, strictly generalizing the paper's `ε ∈ (0, 1/2]` / `ε ∈ (0, 1)` (since balancedness on `2n` vertices forces `δ(G) ≤ n`, hence `ε ≤ 1/2` for `n ≥ 1`, as recorded by `eps_le_half_of_eventually_balanced_dirac`).
- **Theorem 1.1 cycle-length convention**: `moon_moser_isHamiltonian` explicitly assumes `2 ≤ n` (`2n ≥ 4`), matching the standard simple-graph convention that every simple cycle has length at least `3` (witnessed by `not_isHamiltonian_completeBipartite_one` for `K_{1, 1}`).
- **Proposition 4.1 and Problems 4.2–4.3**: Proposition 4.1 (`prop_counter_example`) is established per `m ≥ 3` (`tauTwo_lt_tauHam_moonMoserCounterexample`), uniformly away from zero (`exists_pos_prob_tauTwo_lt_tauHam_moonMoser`), and as an explicit refutation of high-probability hitting-time coincidence (`not_whp_tauTwo_eq_tauHam_moonMoser`). The two open questions of Section 4 are formulated as universe-polymorphic `Prop` definitions `RegularSublinearMarginProblem.{u}` and `RegularMoonMoserProblem.{u}`, along with `regularSublinearMarginProblem_of_regularMoonMoserProblem`.

## Module Map

- [Papers/arxiv-2606.11992.lean](Papers/arxiv_2606_11992/) — Umbrella module re-exporting all 21 submodules.
- [Defs.lean](Papers/arxiv_2606_11992/Defs.lean) — Balanced bipartite graphs, `(α n, 2)`-expanders, 2-factors, almost 2-factors, two-sided Pósa rotations, strongly maximal paths, booster pairs, random subgraph models `G_p` / `G_m`, edge-ordering process `G_t`, hitting times `τ_2` / `τ_ℋ`, and `tauTwo_le_tauHam`.
- [Inequalities.lean](Papers/arxiv_2606_11992/Inequalities.lean) — Propositions 2.4–2.8: binomial estimates, Proposition 2.5 sharp lower tail + counterexample, multiplicative and large-deviation Chernoff bounds, and the hypergeometric Janson inequality.
- [RandomModels.lean](Papers/arxiv_2606_11992/RandomModels.lean) — Propositions 2.1 and 2.3 and monotone coupling of uniform random subgraphs (`subgraphBinomial_mono_of_monotone`, `subgraphBinomial_anti_of_antitone`).
- [BinomialChebyshev.lean](Papers/arxiv_2606_11992/BinomialChebyshev.lean) — Proposition 2.2: Chebyshev window transfer from `G_m` to `G_p` in both `O(√(e(G) p (1 - p)))` (`whp_binomial_of_whp_uniform_O`) and diverging-window (`whp_binomial_of_whp_uniform_window`) forms.
- [TwoFactors.lean](Papers/arxiv_2606_11992/TwoFactors.lean) — Proposition 2.10 (balancedness-repaired criteria + `contain_twoFactor_unbalanced_counterexample`) and Theorem 1.1 (`moon_moser_isHamiltonian`, `not_isHamiltonian_completeBipartite_one`, `moon_moser_sharpness`).
- [PosaRotation.lean](Papers/arxiv_2606_11992/PosaRotation.lean) — Lemma 3.12, Claim 3.13, and Claim 3.14 (`N_R(X) ⊆ X'`).
- [LongestPath.lean](Papers/arxiv_2606_11992/LongestPath.lean) — Proposition 3.15: strongly maximal balanced path of length `L(G)` in an optimal almost 2-factor.
- [BoosterCounting.lean](Papers/arxiv_2606_11992/BoosterCounting.lean) — Lemma 3.18: `Ω(ε n^3)` booster pairs with universal `c > 0` (`C = c ε`) and bounded edge overlap `≤ 2 n`.
- [HittingWindowHelpers.lean](Papers/arxiv_2606_11992/HittingWindowHelpers.lean) — Asymptotic `log n / n` helpers and exact binomial degree product factorization (`subgraphBinomial_deg_le_real_eq`, `subgraphBinomial_all_left_deg_ge_two_real_eq_prod`).
- [HittingTimeWindow.lean](Papers/arxiv_2606_11992/HittingTimeWindow.lean) — Lemma 3.1 (exact `hitting_time_window` `p_- e(G) ≤ τ_2(G) ≤ p_+ e(G)` with high probability) and Corollary 3.2 (`cor_monotonicity`).
- [HypergeometricTail.lean](Papers/arxiv_2606_11992/HypergeometricTail.lean) — Hypergeometric and two-stage edge-ordering counting helpers for Lemma 3.3.
- [SmallPropertiesWindow.lean](Papers/arxiv_2606_11992/SmallPropertiesWindow.lean) — Maximum degree `Δ(G_τ) ≤ 20 log n`, low-degree count `|SMALL(G_τ)| ≤ n^{(1-ε)/2}`, and hitting-window asymptotics.
- [SmallProperties.lean](Papers/arxiv_2606_11992/SmallProperties.lean) — Lemma 3.3: short-cycle and short-path avoidance around `SMALL(G_τ)`.
- [SampledExpander.lean](Papers/arxiv_2606_11992/SampledExpander.lean) — Claim 3.6: random star-sampling and `4`-expansion outside `SMALL(G_τ)`.
- [SparseExpander.lean](Papers/arxiv_2606_11992/SparseExpander.lean) — Claims 3.7 and 3.8: small-vertex neighborhood union and component-merging edges.
- [TwoFactorExistence.lean](Papers/arxiv_2606_11992/TwoFactorExistence.lean) — Lemma 3.5, Claim 3.10, Lemma 3.9, and Lemma 3.4.
- [BoosterExistence.lean](Papers/arxiv_2606_11992/BoosterExistence.lean) — Lemma 3.17: existence of a booster pair in `G_{τ_2}` for every good sparse expander.
- [MainTheorem.lean](Papers/arxiv_2606_11992/MainTheorem.lean) — Theorem 1.2: deterministic booster-closure induction (`isHamiltonian_of_booster_closure`), `main_hitting_time_eq`, and `main_hitting_time_eq_completeBipartite` (`K_{n, n}` non-vacuity).
- [Threshold.lean](Papers/arxiv_2606_11992/Threshold.lean) — Corollary 1.3: monotone coupling in `p`, `sharp_threshold_hamiltonian`, `sharp_threshold_not_hamiltonian`, `sharp_threshold`, and `sharp_threshold_completeBipartite`.
- [Counterexample.lean](Papers/arxiv_2606_11992/Counterexample.lean) — Proposition 4.1: `moonMoserCounterexampleGraph` on `4 m + 2` vertices and per-`m` positive probability of `τ_2(G) < τ_ℋ(G)`.
- [CounterexampleAsymptotic.lean](Papers/arxiv_2606_11992/CounterexampleAsymptotic.lean) — Uniform lower bound `exists_pos_prob_tauTwo_lt_tauHam_moonMoser`, `not_whp_tauTwo_eq_tauHam_moonMoser`, `RegularSublinearMarginProblem`, and `RegularMoonMoserProblem`.

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2606_11992'
```
