# Fine Properties of Besov Functions $B^r_{q,\infty}$ in Metric Spaces

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Paz Hashash and Arkady Poliakovsky, *Fine properties of Besov functions $B^r_{q,\infty}$ in metric spaces*, `arXiv:2603.12954v1` (compiled LaTeX source `Fine_properties_of_Besov_functions_-_13.3.2026.tex`, lines 1–2559).

All Lean definitions and theorems reside inside `namespace Papers.arxiv_2603_12954` and are proved from scratch under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external `megatheorem` axioms.

## Formalization Notes

The notes below record mathematical discrepancies between the compiled source preprint
(*Fine properties of Besov functions $B^r_{q,\infty}$ in metric spaces*, Paz Hashash and Arkady
Poliakovsky, `arXiv:2603.12954v1`, file `Fine_properties_of_Besov_functions_-_13.3.2026.tex`,
lines 1–2559) and the verified Lean 4 formalization in `Papers/arxiv_2603_12954/`.

### 1. Proposition 7.2 (`prop:properties of the ln-measure`, lines 1270–1303)

#### Compiled claim and reasoning in `arXiv:2603.12954v1`

In Section 7 (`Fine_properties_of_Besov_functions_-_13.3.2026.tex`, lines 1270–1303),
Proposition 7.2 (`prop:properties of the ln-measure`) states that for any metric space
$X$, $s \in [0, \infty)$, and $\beta \in (0, \infty)$, the set function
$\zeta(A) := g_{s,\beta}(\operatorname{diam} A)$ satisfies all four Carathéodory admissibility
conditions (`eq:property of zeta1`, `eq:property of zeta`, `eq:property of zeta3`, and
`eq:property of zeta5`). Its proof asserts (lines 1278 and 1300) that
$\zeta(B_\sigma(x)) = g_{s,\beta}(2\sigma)$ for every $x \in X$ and $0 < \sigma < 1/2$, and
concludes from this identity that $0 < \zeta(B_\sigma(x)) < \infty$, that
$\zeta(B_\sigma(x)) = \zeta(B_\sigma(y))$ for all $x, y \in X$, and that
$x \mapsto \zeta(B_\sigma(x))$ is constant.

#### Counterexamples

Under the stated generality of Proposition 7.2 (an arbitrary metric space $X$, or even a compact
connected Ahlfors $1$-regular metric space), both the diameter identity
$\operatorname{diam}(B_\sigma(x)) = 2\sigma$ and the stated consequences fail:

1. **Discrete two-point metric space `{0, 1} ⊂ ℝ` (`not_isCaratheodoryAdmissible_logGauge_twoPoint`)**:
   In `Papers/arxiv_2603_12954/LogHausdorff.lean`, we prove that on the two-point metric space
   `({(0 : ℝ), 1} : Set ℝ)` (with total extended diameter `1`, proved in
   `ediam_univ_twoPointReal`), for every $s, \beta \in \mathbb{R}$ and every parameter tuple
   $(I, \lambda, \gamma)$ with $I > 0$, the set function
   $A \mapsto \mathrm{logGauge}\ s\ \beta\ (\mathrm{ediam}\ A)$ fails
   `IsCaratheodoryAdmissible`. Indeed, for any radius $0 < R < \min(1, I)$, the closed ball
   $\overline{B}(0, R)$ is the singleton $\{0\}$ of diameter $0$, so
   $\zeta(\overline{B}(0, R)) = g_{s,\beta}(0) = 0$, violating positivity condition
   `eq:property of zeta1` ($0 < \zeta(\overline{B}(x, R)) < \infty$).
2. **Compact connected Ahlfors $1$-regular interval `[0, 1]` (`exists_ne_logGauge_closedBall_unitInterval`)**:
   In `Papers/arxiv_2603_12954/LogHausdorff.lean`, we prove that on `Set.Icc (0 : ℝ) 1` endowed
   with restricted Lebesgue measure (`isAhlforsRegular_unitInterval`), for radius
   $\sigma = 1/4 < 1/2$, the boundary ball $\overline{B}(0, 1/4) = [0, 1/4]$ has diameter $1/4$
   whereas the interior ball $\overline{B}(1/2, 1/4) = [1/4, 3/4]$ has diameter $1/2$.
   Consequently, for every $s \ge 0$ and $\beta > 0$,
   $\zeta(\overline{B}(0, 1/4)) \neq \zeta(\overline{B}(1/2, 1/4))$, giving a counterexample to the claimed
   center-independence $\zeta(\overline{B}(x, \sigma)) = g_{s,\beta}(2\sigma) = \zeta(\overline{B}(y, \sigma))$.

#### Adjusted formulation formalized

Both downstream applications in the paper only use $\zeta(A) = g_{s,\beta}(\operatorname{diam} A)$
on Ahlfors $s_0$-regular metric measure spaces of positive diameter (or more generally on spaces
whose small closed balls satisfy a linear lower diameter bound
$\kappa R \le \operatorname{diam}(\overline{B}(x, R))$ for some $\kappa > 0$ and $0 < R < R_0$),
and only need the relaxed center-shift comparability inequality
$\zeta(\overline{B}(x, R)) \le \lambda' \zeta(\overline{B}(y, R))$ (`IsCenterShiftComparable`)
rather than exact constancy in $x$. In `Papers/arxiv_2603_12954/LogHausdorff.lean` and
`Papers/arxiv_2603_12954/BesovAverage.lean`, we prove the sharp amended statements:

* `exists_ediam_closedBall_ge_of_isAhlforsRegular`: on any Ahlfors $s_0$-regular space ($s_0 > 0$),
  closed balls of radius $0 < R < \operatorname{diam}(X)$ satisfy $\kappa R \le \operatorname{diam}(\overline{B}(x, R))$
  for an explicit constant $\kappa > 0$.
* `isCaratheodoryAdmissible_logGauge_of_diam_closedBall_ge` and
  `isCaratheodoryAdmissible_logGauge_of_isAhlforsRegular`: under a linear lower diameter bound on
  small balls (and in particular on any Ahlfors $s_0$-regular space with $s_0 > 0$ and positive
  total diameter), $A \mapsto \mathrm{logGauge}\ s\ \beta\ (\mathrm{ediam}\ A)$ ($s \ge 0$, $\beta > 0$)
  satisfies `IsCaratheodoryAdmissible` (`eq:property of zeta1` and `eq:property of zeta`) together
  with global center-shift comparability across arbitrary centers $x, y \in X$
  (`isCenterShiftComparable_logGauge_of_isAhlforsRegular`).
* `measurable_logGauge_ediam_closedBall_of_properSpace` and
  `measurable_logGauge_ediam_closedBall_of_normedSpace`: Borel measurability of
  $x \mapsto \mathrm{logGauge}\ s\ \beta\ (\mathrm{ediam}(\overline{B}(x, R)))$ holds on proper
  opens-measurable pseudometric spaces and nontrivial real normed spaces.
* `besov_double_laverage_part1`, `besov_double_laverage_part2`, and `besov_double_laverage_part3` in
  `Papers/arxiv_2603_12954/BesovAverage.lean` are proved directly under `IsCenterShiftComparable`
  without requiring `x ↦ ζ (closedBall x R)` to be constant or Borel measurable (`eq:property of zeta5`
  is bypassed via `Measure.withDensity`), so all downstream Besov and Lebesgue-point theorems
  (Theorems 5.2, 1.4, 8.5, and 1.7) hold without any additional hypotheses on `X`.

## Source & Attribution

- **Title**: *Fine properties of Besov functions $B^r_{q,\infty}$ in metric spaces*
- **Author(s)**: Paz Hashash, Arkady Poliakovsky
- **Copyright**: Copyright © 2026 Paz Hashash, Arkady Poliakovsky (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.12954 (`arXiv:2603.12954v1`); arXiv math.FA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Canonical Shared Carriers

Instead of rebuilding metric-measure foundations locally, the formalization builds directly on canonical upstream types and predicates:

- **Ahlfors $s$-regularity**: `MeasureTheory.IsAhlforsRegular`, `IsAhlforsRegularWith`, `lowerAhlforsRegularConstant`, `upperAhlforsRegularConstant`, `Real.instIsAhlforsRegularOneVolume` (`PaperLib.Analysis.MetricMeasure.AhlforsRegular`), bridged explicitly to the paper's diameter-bounded phrasing (`IsPaperAhlforsRegular`).
- **Doubling metric spaces**: `Metric.IsDoubling` (`PaperLib.Topology.MetricSpace.Doubling`).
- **Closed-ball Lebesgue points & metric densities**: `MeasureTheory.IsClosedBallLebesguePoint` (`PaperLib.MeasureTheory.Covering.ApproximateContinuity`), `MeasureTheory.upperBallDensity`, `MeasureTheory.lowerBallDensity` (`PaperLib.MeasureTheory.Geometric.MetricDensity`).
- **Hausdorff measure, Hausdorff dimension, & Vitali covering**: `MeasureTheory.Measure.hausdorffMeasure` (`μH[d]`), `MeasureTheory.Measure.mkMetric'`, `MeasureTheory.dimH` (`Mathlib.MeasureTheory.Measure.Hausdorff`, `Mathlib.Topology.MetricSpace.HausdorffDimension`), `Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall` (`Mathlib.MeasureTheory.Covering.Vitali`).

## Module Map

| Module | Contents |
| --- | --- |
| [`Papers/arxiv_2603_12954.lean`](Papers/arxiv_2603_12954/) | Top-level umbrella re-exporting all six formalization modules |
| [`Defs.lean`](Papers/arxiv_2603_12954/Defs.lean) | Core spaces ($B^r_{q,\infty}$, $BV$, $W^{1,q}$, $W^{r,q}$, $W^{r,q}_{\mathrm{loc}}$), Lebesgue-point hierarchy, Carathéodory construction, Ahlfors bridge, and ball densities |
| [`CaratheodoryDensity.lean`](Papers/arxiv_2603_12954/CaratheodoryDensity.lean) | Vitali covering wrapper, weighted family countability, upper-density lemmas for measure sequences, and Borel measurability of double ball averages |
| [`LogHausdorff.lean`](Papers/arxiv_2603_12954/LogHausdorff.lean) | Carathéodory–Hausdorff equivalence, logarithmic Hausdorff measure $\Lambda^{s,\beta}$, Proposition 7.2 formalization note counterexamples & adjusted formulation, comparison $\Lambda^{s,\beta} \le \mathcal{H}^s$, and dimension equality $\dim_{\mathcal{H}} = \Lambda_{\dim}$ |
| [`BesovAverage.lean`](Papers/arxiv_2603_12954/BesovAverage.lean) | Three-part abstract double-average Carathéodory framework, $\mathcal{H}^{s-rq}$-$\sigma$-finiteness of exceptional points for $B^r_{q,\infty}$, `BV`/`W^{1,q}` specializations, and discontinuous `BV(ℝ)` Heaviside step witness |
| [`SobolevAverage.lean`](Papers/arxiv_2603_12954/SobolevAverage.lean) | Rational reduction and Borel measurability of closed-ball suprema, multi-exponent vanishing estimates, and $\mathcal{H}^{s-rq}$-a.e. average Lebesgue point theorem for $W^{r,q}_{\mathrm{loc}}$ |
| [`LebesguePoints.lean`](Papers/arxiv_2603_12954/LebesguePoints.lean) | Continuous-to-sequential `limsup` reduction, $\Lambda^{s-rq,\beta}$-negligibility and $\dim_{\mathcal{H}}(\mathcal{N}) \le s - rq$ for Besov mappings into complete metric spaces, $W^{r,q} \subset B^r_{q,\infty}$ inclusion, and concrete `(ℝ, volume)` sharpness witnesses |

## Paper-to-Lean Result Correspondence

| Source Reference (`arXiv:2603.12954v1`) | Lean Declarations (`Papers.arxiv_2603_12954`) |
| --- | --- |
| Def. 1.1 (`def:lower average Lebesgue point`), Eqs. (1.2)–(1.3) | `IsLebesguePointAt`, `IsLebesguePoint`, `IsAvgLebesguePoint`, `IsGenAvgLebesguePoint`, `isLebesguePointAt_one_iff_isClosedBallLebesguePoint`, `isAvgLebesguePoint_iff_tendsto_oscillation`, `isGenAvgLebesguePoint_iff_liminf_oscillation` |
| Def. 1.2 (`def:Besov functions`), Rem. 1.1 | `besovEnergy`, `besovSeminorm`, `MemBesov`, `MemBV`, `MemSobolevOne` |
| Def. 1.3 (Ahlfors $s$-regularity) | `IsPaperAhlforsRegular`, `isAhlforsRegular_iff_isPaperAhlforsRegular`, `IsAhlforsRegular.hasPosFiniteBalls` |
| Thm. 1.4 & Thm. 5.2 (general avg. Lebesgue points of $B^r_{q,\infty}$) | `exists_sigmaFinite_hausdorffMeasure_seq_liminf_eq_zero`, `exists_sigmaFinite_hausdorffMeasure_isGenAvgLebesguePoint`, `MemBV.exists_sigmaFinite_hausdorffMeasure_isGenAvgLebesguePoint`, `MemSobolevOne.exists_sigmaFinite_hausdorffMeasure_isGenAvgLebesguePoint` |
| Def. 1.5 (Fractional Sobolev spaces $W^{r,q}$, $W^{r,q}_{\mathrm{loc}}$) | `sobolevEnergyOn`, `sobolevEnergy`, `MemFractionalSobolev`, `MemFractionalSobolevLoc` |
| Thm. 1.6 & Thm. 6.2 (avg. Lebesgue points of $W^{r,q}_{\mathrm{loc}}$) | `ae_hausdorffMeasure_limsup_double_lintegral_eq_zero`, `ae_hausdorffMeasure_isAvgLebesguePoint`, `hausdorffMeasure_nonAvgLebesgueSet_eq_zero`, `MemFractionalSobolev.hausdorffMeasure_nonAvgLebesgueSet_eq_zero` |
| Thm. 1.7 & Thm. 8.5 (Lebesgue points of $B^r_{q,\infty}$ into complete $Y$) | `nonLebesgueSet`, `nonLebesgueSet_eq_compl_isLebesguePoint`, `logHausdorffMeasure_nonLebesgueSet_eq_zero`, `ae_logHausdorffMeasure_isLebesguePoint`, `dimH_nonLebesgueSet_le`, `exists_dimH_le_isLebesguePoint` |
| Rem. 1.2 & Rem. 8.1 ($W^{r,q} \subset B^r_{q,\infty}$) | `besovEnergy_le_mul_sobolevEnergy`, `MemFractionalSobolev.memBesov`, `exists_dimH_le_isLebesguePoint_of_memFractionalSobolev` |
| Sec. 2 (Carathéodory construction & admissibility) | `caratheodoryApprox`, `caratheodoryOuter`, `caratheodoryMeasure`, `IsCaratheodoryAdmissible` |
| Lem. 2.1 (`lem:Vitali Covering Lemma`) | `exists_disjoint_closedBall_subfamily_five_cover` |
| Lem. 3.1 (`lem:countability of families of sets`) | `countable_of_positive_finset_sum_ennreal_le`, `countable_of_finset_sum_le` |
| Lem. 3.2 (`lem:estimate Hausdorff measure of sup of measures of balls`) | `caratheodoryApprox_ten_mul_le`, `caratheodoryApprox_ten_mul_le_ofReal` |
| Lem. 3.3, Rem. 3.1, Lem. 3.4 (upper density lemmas) | `upperDimDensity`, `lowerDimDensity`, `mul_caratheodoryMeasure_le_liminf`, `setLIntegral_caratheodoryMeasure_le_liminf` |
| Lem. 4.1 (`lem:the upper density lemma ...:limsupversion`) | `tendsto_limsup_sup_nhdsGT_zero`, `caratheodoryMeasure_eq_zero_of_tsum_lt_top` |
| Lem. 4.2 & Cor. 4.3 (USC & Borel double average) | `upperSemicontinuous_closedBall`, `measurable_closedBall`, `measurable_double_laverage_closedBall`, `measurable_double_average_closedBall_real` |
| Thm. 4.4 (`thm:Besov constant controls double average integral`) | `IsLocalAhlforsRegularOn`, `IsCenterShiftComparable`, `besovScaleIntegral`, `besov_double_laverage_part1`, `besov_double_laverage_part2`, `besov_double_laverage_part3` |
| Def. 5.1 (`def:Hausdorff measures`) | `caratheodoryMeasure_ediam_rpow_eq_hausdorffMeasure` |
| Lem. 6.1 (`lem:contability of sup of Borel functions`) | `iSup_closedBall_div_eq_rat`, `measurable_iSup_closedBall_div` |
| Def. 7.1 (`def:ln-Hausdorff measures`) | `logGauge`, `strictMonoOn_logGauge_Iic_one`, `logHausdorffApprox`, `logHausdorffMeasure`, `logHausdorffApprox_eq_inf_cover` |
| Prop. 7.2 (`prop:properties of the ln-measure`, see `## Formalization Notes`) | `not_isCaratheodoryAdmissible_logGauge_twoPoint`, `exists_ne_logGauge_closedBall_unitInterval`, `isCaratheodoryAdmissible_logGauge_of_diam_closedBall_ge`, `isCaratheodoryAdmissible_logGauge_of_isAhlforsRegular`, `measurable_logGauge_ediam_closedBall_of_properSpace` |
| Prop. 7.3 (`\Lambda^{s,\beta} \le \mathcal{H}^s`) | `logHausdorffApprox_le_hausdorffApprox`, `logHausdorffMeasure_le_hausdorffMeasure` |
| Def. 7.4 & Prop. 7.5 ($\mathcal{H}_{\dim} = \Lambda_{\dim}$) | `paperDimH`, `logDimH`, `paperDimH_eq_dimH`, `hausdorffMeasure_add_le_logHausdorffMeasure`, `logHausdorffMeasure_le_hausdorffMeasure_sub`, `logDimH_eq_dimH`, `paperDimH_eq_logDimH`, `dimH_le_of_logHausdorffMeasure_eq_zero` |
| Lem. 8.1 & Lem. 8.2 (subsequences & `D = D_seq`) | `tendsto_comp_atTop_nhds_zero`, `tendsto_ennreal_comp_atTop_nhds_zero`, `limsup_log_rpow_div_pos_eq_seq` |
| Lem. 8.3 ($\Lambda^{s-rq,\beta}(D_\alpha) = 0$) | `weightedOscillationSet`, `weightedOscillationSet_eq_seq`, `logHausdorffMeasure_weightedOscillationSet_eq_zero`, `dimH_weightedOscillationSet_le` |
| Lem. 8.4 (Cauchy criterion from summable steps) | `cauchySeq_of_summable_dist`, `cauchySeq_of_tsum_edist_lt_top` |
| Non-vacuity & sharpness witnesses on $(\mathbb{R}, \mathrm{volume})$ | `memBV_indicator_Ici_zero`, `not_isGenAvgLebesguePoint_indicator_Ici_zero`, `memBV_indicator_Icc_zero_one`, `nonLebesgueSet_indicator_Icc_zero_one`, `dimH_nonLebesgueSet_indicator_Icc_zero_one`, `tentFun`, `memFractionalSobolev_tentFun`, `memBesov_tentFun` |

## Formalization Context

- **Discrepancy note (`## Formalization Notes`)**: Proposition 7.2 in `arXiv:2603.12954v1` asserts on an arbitrary metric space that $\zeta(B_\sigma(x)) = g_{s,\beta}(2\sigma)$ for $0 < \sigma < 1/2$, which fails on isolated-point spaces such as `{0, 1} ⊂ ℝ` (`not_isCaratheodoryAdmissible_logGauge_twoPoint`) and fails center-independence on `[0, 1]` (`exists_ne_logGauge_closedBall_unitInterval`). Both admissibility and center-shift comparability hold on any Ahlfors $s_0$-regular space of positive diameter (`isCaratheodoryAdmissible_logGauge_of_isAhlforsRegular`, `isCenterShiftComparable_logGauge_of_isAhlforsRegular`), and Theorem 4.4 bypasses measurability of $x \mapsto \zeta(\overline{B}(x, R))$ via `Measure.withDensity`, leaving every downstream theorem in Sections 4, 5, and 8 valid without restriction.
- **Bounded-diameter Remark 8.1**: On Ahlfors $s$-regular spaces with positive finite diameter $D$, the inclusion $W^{r,q}(X, \mu; Y) \subset B^r_{q,\infty}(X, \mu; Y)$ uses $\overline{B}(x, D/2) \subseteq \overline{B}(x, t)$ for $t \ge D$, giving the uniform constant $2^{rq+s}/c$ across all scales $t > 0$ (`besovEnergy_le_mul_sobolevEnergy`).
