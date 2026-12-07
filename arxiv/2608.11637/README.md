# Uniform Local Asymptotics for Lévy Processes with Subexponential Jumps (`arXiv:2608.11637v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Hao Wu and Wei Xu, *Uniform Local Asymptotics for Lévy Processes with Subexponential Jumps* (`arXiv:2608.11637v2`, `26LocalProbSub1001.tex`, 1,658 compiled lines).

## Formalization Notes

Formalization target: Hao Wu and Wei Xu, *Uniform Local Asymptotics for Lévy Processes with Subexponential Jumps*, `arXiv:2608.11637v2` (`26LocalProbSub1001.tex`, arXiv math.PR, 2026-10-02).

### 1. Proposition 3.7, display (3.40) (Section 3.2, lines 1396–1408)

#### Source Statement

Under Condition 1.1 and the Section 2 normalization $\overline{\nu}(1) = 1$, Proposition 3.7, second assertion (3.40) (lines 1403–1406), states:

> For any $\theta > 0$, $K \ge 0$, and $\delta_1 \ge \delta_0 > 0$, there exists a constant $C > 0$ such that for all $n \ge 1$, $x \ge \theta n$, and $\delta \in [\delta_0, \delta_1]$,
> $$\sup_{|y| \le K b(x)} \mathbf{P}\big(\widetilde{S}_n \in x - y + \varDelta_\delta\big) \le C \cdot n \cdot \nu\big(x + \varDelta_\delta\big),$$
> where $\widetilde{S}_n = \sum_{i=1}^n (Y_i - m)$, $Y_i \sim \mathbf{1}_{\{y > 1\}} \nu(dy)$, and $m = \mathbf{E}[Y_1]$.

#### Formalization Observation

As stated, the universal quantifier over all $n \ge 1$ and $x \ge \theta n$ omits a large-level threshold $x \ge x_0$ for small $n$:

1. In the preprint's proof (lines 1438–1445), the uniform limit (3.39) yields the ratio bound for $n \ge N$ (with $x \ge \theta n \ge \theta N$ automatically large when $N$ is chosen large enough), and for $1 \le n < N$ the argument invokes Proposition 3.6, display (3.36), which holds for $x \ge x_0$ rather than for every $x \ge \theta n$.
2. When $\nu$ is supported on $(1, \infty)$ (for instance $\nu(dx) = \mathbf{1}_{\{x > 1\}} 3 x^{-4}\,dx$, which satisfies $\nu((1, \infty)) = 1$ and Condition 1.1 with $\alpha = 2$), taking $n = 1$, $\theta = 1/10$, $K = 0$, $\delta_0 = 1/2$, $\delta_1 = 1$, $x = 1/10 \ge \theta \cdot 1$, $\delta = 1/2$, and $y = 0$ gives $(x, x + \delta] = (1/10, 3/5] \subseteq (-\infty, 1]$, so $\nu((x, x + \delta]) = 0$ and the right-hand side equals $0$ for every $C > 0$. Meanwhile, $m = \mathbf{E}[Y_1] = 3/2 > 1$, so $(x + m, x + m + \delta] = (8/5, 21/10] \subseteq (1, \infty)$ and $\mathbf{P}(\widetilde{S}_1 \in (x, x + \delta]) = \mathbf{P}(Y_1 \in (x + m, x + m + \delta]) > 0$.

#### Compiling Counterexample and Amended Theorem

- **Counterexample (`Papers.arxiv_2608_11637.erratum_prop_305_unrestricted_counterexample` in [`MainResults.lean`](Papers/arxiv_2608_11637/MainResults.lean))**: proves under standard Lean axioms that the centered pure-jump Pareto process (`paretoLaw`, `paretoProcess`, `paretoLevyMeasure 3`) satisfies `IsCenteredLevyProcess`, `SatisfiesMainCondition` (with normalized `b`), and `(paretoLevyMeasure 3).real (Ioi 1) = 1`, yet admits no $C > 0$ satisfying the unrestricted `n ≥ 1`, `x ≥ (1 / 10) * n` inequality.
- **Adjusted formulation (`Papers.arxiv_2608_11637.prop_305_bound` in [`CenteredBigJumpWalk.lean`](Papers/arxiv_2608_11637/CenteredBigJumpWalk.lean))**: proves under standard Lean axioms that there exist $C > 0$ and $x_0 > 0$ such that the bound holds for all $n \ge 1$ and all $x \ge \max(x_0, \theta n)$. All downstream applications in Lemma 3.2 (`lemma_301_tendsto`, `lemma_301_bound`) and Theorem 1.3 (`main_theorem`) operate in the asymptotic regime $t \ge t_0$, $x \ge \theta t$ where $x \ge x_0$ holds automatically, so the main results of the paper are unaffected.

## Source & Attribution

- **Title**: *Uniform Local Asymptotics for Lévy Processes with Subexponential Jumps*
- **Author(s)**: Hao Wu, Wei Xu
- **Copyright**: Copyright © 2026 Hao Wu, Wei Xu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.11637 (`arXiv:2608.11637v2`); arXiv math.PR (2026, submitted 2026-10-02)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Verification Scope

All compiled definitions, conditions, examples, propositions, lemmas, theorems, and corollaries in `26LocalProbSub1001.tex` are formalized with zero `sorry`s and **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero external axiomatized theorems.

One statement discrepancy was identified in Proposition 3.7, display (3.40) (lines 1396–1408): the preprint omits a large-level threshold $x \ge x_0$ for the uniform linear upper bound when $1 \le n < N$. A compiling counterexample on a valid centered Pareto Lévy process is proved in `Papers.arxiv_2608_11637.erratum_prop_305_unrestricted_counterexample`, and the amended statement for $x \ge \max(x_0, \theta n)$ is proved in `Papers.arxiv_2608_11637.prop_305_bound`. See `## Formalization Notes` for details.

Non-vacuity is witnessed directly on the intended domain via the centered pure-jump Pareto Lévy process `paretoProcess` with Lévy measure `paretoLevyMeasure 3` (`isCenteredLevyProcess_paretoProcess`, `exists_satisfiesMainCondition_paretoProcess`, `main_theorem_pareto_witness`, and `main_corollary_pareto_witness`).

## Module Map

### Paper Modules (`Papers/arxiv-2608.11637/`)

Root import barrel: [`Papers/arxiv-2608.11637.lean`](Papers/arxiv_2608_11637/). All declarations live inside `namespace Papers.arxiv_2608_11637`.

| Module | Mathematical Contents |
|:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2608_11637/Defs.lean) | Shifted window `localWindow`, centered Lévy process predicate `IsCenteredLevyProcess`, Condition 1.1 (`SatisfiesFluctuationScale`, `SatisfiesLocalHeavyTail`, `SatisfiesMainCondition`), Section 2 normalization `IsNormalizedScale` and `exists_isNormalizedScale_eventuallyEq` |
| [`Auxiliary.lean`](Papers/arxiv_2608_11637/Auxiliary.lean) | Weak law `tendsto_prob_abs_div_ge_zero`, fluctuation-scale construction `exists_fluctuationScale_of_centeredLevy`, Example 1.2 oscillating Pareto counterexample `oscillatingParetoLevyMeasure`, and Propositions 2.1–2.6 (`prop_204`, `prop_2070`, `prop_207`, `prop_205_*`, `prop_202`, `prop_203`) |
| [`MarginalLaws.lean`](Papers/arxiv_2608_11637/MarginalLaws.lean) | Lévy–Itô marginal laws `smallJumpLaw` and `bigJumpLaw`, characteristic functions, semigroup convolution factorization `map_eq_smallJumpLaw_conv_bigJumpLaw`, window disintegration, and Laplace transforms |
| [`BigJumpMoment.lean`](Papers/arxiv_2608_11637/BigJumpMoment.lean) | Condition 1.1(1) one-sided moment equivalence `integrable_posPart_rpow_iff` and big-jump $L^\alpha$ growth bound `integral_abs_rpow_bigJumpLaw_le` |
| [`SmallJumpMoments.lean`](Papers/arxiv_2608_11637/SmallJumpMoments.lean) | Lemma 3.1(1)–(2) (`lemma_302_part1`, `lemma_302_part2`) and Proposition 3.4 (`prop_306`) |
| [`SmallJumpMartingale.lean`](Papers/arxiv_2608_11637/SmallJumpMartingale.lean) | Lemma 3.1(3)–(4) (`lemma_302_part3`, `lemma_302_part4`) and short-time tightness `tendsto_smallJumpLaw_abs_ge_shortTime` |
| [`RegularVariationEquivalence.lean`](Papers/arxiv_2608_11637/RegularVariationEquivalence.lean) | Proposition 3.3 (`prop_ConditionEquivalence`) and the concrete Pareto Lévy process non-vacuity witness (`paretoLevyMeasure`, `paretoLaw`, `paretoProcess`, `exists_satisfiesMainCondition_paretoProcess`) |
| [`SubexpDensityTransfer.lean`](Papers/arxiv_2608_11637/SubexpDensityTransfer.lean) | Normalized big-jump probability measure `bigJumpProbMeasure` and transfer of local long-tailedness, almost decrease, and subexponential/O-regular variation |
| [`BigJumpWalks.lean`](Papers/arxiv_2608_11637/BigJumpWalks.lean) | Proposition 3.5 (`prop_3041`), local subexponentiality `isLocalSubexponential_bigJumpProbMeasure`, and Proposition 3.6 (`prop_304_tendsto`, `prop_304_bound`) |
| [`CenteredBigJumpWalk.lean`](Papers/arxiv_2608_11637/CenteredBigJumpWalk.lean) | Centered big-jump walk law `centeredBigJumpProbMeasure`, convolution shift identity, Proposition 3.7(1) (`prop_305_tendsto`), and amended Proposition 3.7(2) (`prop_305_bound`) |
| [`BigJumpCompoundPoisson.lean`](Papers/arxiv_2608_11637/BigJumpCompoundPoisson.lean) | Poisson-mixture series expansion `bigJumpLaw_real_Ioc_hasSum` and Lemma 3.2 (`lemma_301_tendsto`, `lemma_301_bound`) |
| [`MainTheorem.lean`](Papers/arxiv_2608_11637/MainTheorem.lean) | Theorem 1.3 (`main_theorem`) proving uniform local asymptotics over $s \in (0, t]$, $x \ge \theta t$, $\lvert y\rvert \le K b(x)$, and $\delta \in [\delta_0, \infty]$ |
| [`MainResults.lean`](Papers/arxiv_2608_11637/MainResults.lean) | Post-Theorem 1.3 probability-ratio consequences (`tendsto_prob_one_div_levy_window`, `main_theorem_prob_one_unshifted`, `main_theorem_prob_one`), Corollary 1.4 (`main_corollary`), Pareto witnesses (`main_theorem_pareto_witness`, `main_corollary_pareto_witness`), and `erratum_prop_305_unrestricted_counterexample` |

### Reusable Mathematical Library Additions (`PaperLib/`)

| Module | Mathematical Contents |
|:--- |:--- |
| [`PaperLib/Analysis/Asymptotics/ORegularVariation.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Asymptotics/ORegularVariation.lean) | Almost decreasing functions (`IsAlmostDecreasing`), O-regular variation (`IsORegularlyVarying`), and subexponential densities (`IsSubexponentialDensity`) |
| [`PaperLib/Probability/ExtremeValue/LocalSubexponential.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/ExtremeValue/LocalSubexponential.lean) | Local long-tailedness (`IsLocalLongTailed`), local subexponentiality (`IsLocalSubexponential`), convolution-power equivalence, and Kesten-type uniform local bounds (`IsLocalSubexponential.exists_kesten_bound`) |
| [`PaperLib/Probability/ExtremeValue/LocalSubexponentialPower.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/ExtremeValue/LocalSubexponentialPower.lean) | Sufficient power-moment local subexponentiality criteria (`isLocalSubexponential_of_rpow_mul`) and convolution-power restriction bounds |
| [`PaperLib/Probability/RandomWalk/LocalSubexponentialWalk.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/RandomWalk/LocalSubexponentialWalk.lean) | Uniform local large-deviation asymptotics for centered random walks with finite $\alpha$-th moment (`tendsto_convolutionPower_div_of_centered_rpow_moment`) |
| [`PaperLib/Probability/RandomWalk/ParetoWalkAsymptotics.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/RandomWalk/ParetoWalkAsymptotics.lean) | Concrete Pareto walk witness and non-zero-mean counterexample (`tendsto_convolutionPower_div_of_centered_rpow_moment_pareto_three`, `exists_not_tendsto_convolutionPower_div_of_nonzero_mean`) |

## Source Correspondence

| Source Item (`26LocalProbSub1001.tex`) | Lean Declaration(s) | Status |
|:--- |:--- |:--- |
| Abstract display (L119–121) | `main_theorem_prob_one_unshifted` | Proved |
| Condition 1.1 ((1.2), (1.3), L225–246) | `SatisfiesFluctuationScale`, `SatisfiesLocalHeavyTail`, `SatisfiesMainCondition`, `integrable_posPart_rpow_iff` | Proved |
| Scale construction ((1.4), L254–278) | `tendsto_prob_abs_div_ge_zero`, `exists_fluctuationScale_of_centeredLevy` | Proved |
| Example 1.2 (L280–294) | `oscillatingParetoLevyMeasure`, `not_satisfiesLocalHeavyTail_oscillatingParetoLevyMeasure` | Proved |
| Theorem 1.3 ((1.5), L310–315) | `main_theorem` (+ `main_theorem_pareto_witness`) | Proved |
| Section 1.1 consequences (L317–323) | `tendsto_prob_one_div_levy_window`, `main_theorem_prob_one` | Proved |
| Corollary 1.4 ((1.6), L330–345, L1057–1074) | `main_corollary` (+ `main_corollary_pareto_witness`) | Proved |
| Section 2 normalization (L375–378) | `IsNormalizedScale`, `exists_isNormalizedScale_eventuallyEq` | Proved |
| Proposition 2.1 (L380–388) | `prop_204` | Proved |
| Proposition 2.2 ((2.1), L391–418) | `prop_2070` | Proved |
| Proposition 2.3 ((2.2), L424–460) | `prop_207` | Proved |
| Proposition 2.4 ((2.4), (2.5), L462–521) | `prop_205_insensitivity`, `prop_205_ratio_bound`, `prop_205_ratio_biSup_lt_top` | Proved |
| Proposition 2.5 (L528–548) | `prop_202` | Proved |
| Proposition 2.6 (L552–579) | `prop_203` | Proved |
| Lemma 3.1 (L653–677, L1079–1293) | `lemma_302_part1`, `lemma_302_part2`, `lemma_302_part3`, `lemma_302_part4` | Proved |
| Lemma 3.2 ((3.1), (3.2), L680–692, L1447–1647) | `lemma_301_tendsto`, `lemma_301_bound` | Proved |
| Proposition 3.3 ((3.24), L959–1052) | `prop_ConditionEquivalence` | Proved |
| Proposition 3.4 (L1112–1235) | `prop_306` | Proved |
| Proposition 3.5 (L1318–1338) | `prop_3041` | Proved |
| Proposition 3.6 ((3.35), (3.36), L1340–1394) | `prop_304_tendsto`, `prop_304_bound` | Proved |
| Proposition 3.7(1) ((3.39), L1396–1437) | `prop_305_tendsto` | Proved |
| Proposition 3.7(2) ((3.40), L1403–1408, L1438–1445) | `prop_305_bound` (repaired), `erratum_prop_305_unrestricted_counterexample` | Repaired (see `## Formalization Notes`) |
