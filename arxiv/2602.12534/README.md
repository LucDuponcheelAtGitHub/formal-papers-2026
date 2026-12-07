# Linear Regression with Unknown Truncation Beyond Gaussian Features (`arXiv:2602.12534v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Linear Regression with Unknown Truncation Beyond Gaussian Features* (`arXiv:2602.12534v2`, `main.tex`).

## Source & Attribution

- **Title**: *Linear Regression with Unknown Truncation Beyond Gaussian Features*
- **Author(s)**: Alexandros Kouridakis, Anay Mehrotra, Alkis Kalavasis, Constantine Caramanis
- **Copyright**: Copyright © 2026 Alexandros Kouridakis, Anay Mehrotra, Alkis Kalavasis, Constantine Caramanis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.12534 (`arXiv:2602.12534v2`); arXiv stat.ML (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Faithfulness & errata**: All compiled mathematical definitions, assumptions, algorithms (`alg:wStar`, `alg:piu`, `alg:unions`, `alg:gradientSampler`, `alg:psgd`), lemmas, propositions, theorems, and corollaries in `arXiv:2602.12534v2` (`main.tex`) are formalized with zero `sorry`s. Where a compiled claim or intermediate step in `arXiv:2602.12534v2` fails under the stated assumptions, we formalize the sharp repaired version alongside an explicit compiling counterexample satisfying all standing model assumptions; see [Formalization Notes](#formalization-notes).
- **Non-theorem figures**: Illustrative figures in the preprint (`figures/smoothness_plot.pdf`, `figures/algo_example.pdf`, `figures/southern-plugging.png`) carry no mathematical definitions or theorem statements beyond the surrounding prose and algorithms, and are not separately formalized.

## Main Theorems & Non-Vacuity

| Source Item (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2602_12534.*`) | Role |
| :--- | :--- | :--- |
| `thm:main` (L366–385) | `main_parameter_estimation`, `mainSampleSize`, `algMain`, `algMainWork` | End-to-end $\zeta$-estimation guarantee with $\mathrm{poly}^{\mathrm{poly}}$ sample complexity and $\le 10^{15} N^7$ work |
| `infthm:main` (L125–132) | `informal_main_theorem` | Confidence-$0.99$ polynomial-regime specialization at $R = c (d + 1)^p$ |
| `thm:reduction` (L1550–1615, L2766–2802) | `reduction_parameter_estimation`, `reduction_parameter_estimation_schedule` | Phase II parameter estimation given an approximate truncation set $S \approx S^\star$ |
| `thm:setLearningGuarantee` (L1500–1535) | `measureReal_clippedTruncationSetEstimator_guarantees` | Phase I clipped union-of-intervals learning guarantee (`alg:unions`) |
| `cor:Gaussian`, `rem:generalityLee24` (L885–924) | `gaussian_parameter_estimation`, `productTruncation_parameter_estimation` | Multivariate Gaussian features $\mathcal{N}(\mu, \Sigma)$ and product truncation $S_X^\star \times S_Y^\star$ |
| `cor:knownSurvivalSet`, `rem:improving` (L932–951, L3324–3328) | `knownSurvivalSet_parameter_estimation`, `knownSurvivalSet_general_parameter_estimation` | Estimation with known survival set $S^\star$ bypassing Phase I |
| `sec:asmpConservation` (L5053–5106) | `necessity_of_identifiability`, `exists_indistinguishable_truncatedModelMeasure_of_unidentifiable` | Total-variation indistinguishability showing necessity of observed second-moment identifiability |
| Joint non-vacuity (`thm:main`) | `nonGaussian_twoInterval_joint_witness` | Non-Gaussian 4-point base measure in $d = 2$ with $w^\star \neq 0$ and two-interval $S^\star = [-3,-1] \cup [1,3]$ inhabiting all joint hypotheses of `main_parameter_estimation` |

## Module Map

All 35 leaf modules live in `Papers/arxiv-2602.12534/` under `namespace Papers.arxiv_2602_12534` and are exported by `Papers/arxiv-2602.12534.lean`:

1. `Defs.lean` — Truncated regression model (`survivalProb`, `expectedSurvivalProb`, `obsFeatureMeasure`, `responseMarginalMass`), union-of-intervals and $(s, q)$-smoothness definitions, $\psi_1/\psi_2$ Orlicz bridges, standing assumptions (`HasSurvivalMass`, `IsSubGaussianFeature`, `HasIdentifiableObsSecondMoment`, `HasFeatureMomentBounds`), and basic expectation-shift inequalities (`fact:expectationBounds`, `fact:expectationShift`, `lem:xMeanDistanceBound`).
2. `TruncatedGaussian.lean` — Univariate truncated Gaussian bounds (`lem:gaussianMeanDistanceBound`, `lem:truncatedVarianceLB`, `lem:survivalProbabilityBounds`, `lem:productMeanDistanceBound`).
3. `TruncatedGaussianSubgaussian.lean` — Sub-Gaussianity and concentration of univariate truncated Gaussians (`lem:truncatedNormalSubgaussianity`, `prop:truncatedGaussianConcentration`).
4. `TruncatedGaussianComparison.lean` — Change of measure and expectation comparison between truncated Gaussians (`prop:changeOfMeasure`, `lem:expectationDifferenceBound`).
5. `SubGaussianFeatures.lean` — Joint truncated model `truncatedModelMeasure` and feature/response sub-Gaussianity and sub-exponentiality (`lem:truncatedXSubgaussianity`, `lem:untruncatedSubExp`, `lem:truncatedSubExp`).
6. `WarmStartConcentration.lean` — OLS warm-start estimator `olsEstimator`, projection ball `projectionBall`, vector/matrix concentration (`lem:vectorConcentration`, `lem:matrixConcentration`), and warm-start closeness (`lem:wTildeWStarCloseness`, `lem:wHatWTidleCloseness`, `lem:wHatWStarCloseness`).
7. `PerturbedNLL.lean` — Perturbed negative log-likelihood `perturbedNLL`, first/second derivatives (`lem:gradientHessian`), and convexity (`convexOn_perturbedNLL`).
8. `LocalStrongConvexity.lean` — Pointwise Hessian lower bound (`lem:strongConvexity`), repaired local strong convexity on `projectionBall` (`cor:strongConvexity`), and $\Lambda^4$-exponent counterexample (`counterexample_strongConvexity_lambda_pow_four`).
9. `PerturbedNLLCloseness.lean` — Repaired gradient norm bound at $w^\star$ (`lem:gradientNormBound`), $\Lambda^2$-scaling counterexample (`counterexample_gradientNormBound_lambda_sq`), and minimizer closeness (`lem:closeness`).
10. `UnionOfIntervalsVC.lean` — Exact VC dimension $2m$ for unions of $m$ intervals (with shattering witnesses refuting $k + 1$), uniform convergence, and realizable VC generalization bounds.
11. `PositiveOnlySetLearning.lean` — Repaired positive-only set learners `algPiu` (`alg:piu`, `thm:piu`) and `greedyUnionOfIntervals` (`alg:unions`, `thm:unionsOfIntervalsPAC`).
12. `PositiveOnlyCounterexamples.lean` — Formal counterexamples to the `v1` $1/\varepsilon$ and $(k - 1)/\varepsilon$ gap-removal counts (`not_pac_learner_six_intervals`, `not_greedyUnionOfIntervals_five`, `not_algPiu_five`).
13. `ResponseSmoothness.lean` — Response marginals `responseMarginalMeasure` and `baseResponseMeasure`, positive-oracle identity, smoothness transfer (`lem:smoothness`), and counterexample `counterexample_snd_truncatedModelMeasure_ne_cond_responseMarginalMeasure`.
14. `PositiveOnlyTwoMeasure.lean` — Two-measure positive/unlabeled transfer for `greedyUnionOfIntervals`.
15. `TruncationSetLearning.lean` — Warm-start and clipped Phase I truncation-set learning guarantees (`cor:setEstimation`, `lem:intervalBound`, `thm:setLearningGuarantee`).
16. `TruncatedGaussianSampler.lean` — Subset TV identity and constructive 1D truncated-Gaussian rejection sampler (`lem:truncatedGaussianSampler`).
17. `SurvivalLowerBound.lean` — Survival probability lower bound on $\mathcal{D}_{\mathrm{obs}}$ (`lem:survivalProbabilityLowerBound`) and DGT19 gradient-sampler runtime (`cor:gradientSamplerRuntime`).
18. `PSGDConvergence.lean` — Algorithm 5 (`alg:psgd`), pre-/post-average convergence (`lem:psgdConvergence`), `counterexample_psgdConvergence_postAvg_iterates_only`, quadratic growth (`cor:psgdBounds`), and majority-ball boosting (`cor:psgdHighProbability`).
19. `GradientSampler.lean` — Algorithm 4 (`alg:gradientSampler`) and total-variation coupling bounds (`lem:tvDistanceBound`).
20. `GradientSamplerBounds.lean` — Repaired gradient bias bound (`lem:gradientSamplerBiasBound`) and counterexample `counterexample_pointwise_survivalProb_in_goodEvent` (`lem:secondMomentBoundAux`).
21. `GradientSamplerSecondMoment.lean` — Repaired auxiliary and full gradient second-moment bounds (`lem:secondMomentBoundAux`, `lem:gradientSecondMomentBound`).
22. `SamplingErrataCounterexamples.lean` — Five 1D genuine-carrier counterexamples for clipping radius `L2001–2002`, $\mathcal{D}_{\mathrm{obs}}$ moment invocations (`L4372`, `L4737`, `L4944`), small-$\Lambda$ survival/second-moment bounds, and omitted $w^\star \in \mathcal{P}$ in `cor:gradientSamplerRuntime`.
23. `IdentifiabilityNecessity.lean` — `sec:asmpConservation` lower-bound construction showing necessity of `HasIdentifiableObsSecondMoment`.
24. `JointMeasurability.lean` — Joint Borel measurability of projections, DGT19 kernels, gradient sampler, boosted PSGD, and product-slice independence helpers.
25. `EndpointExtraction.lean` — Constructive measurable endpoint extraction (`clippedTruncationSetLeft`, `clippedTruncationSetRight`) for Phase I outputs.
26. `PhaseTwoBounds.lean` — Shared parameter schedules, assumption monotonicity lemmas, and block independence combinators for Phase II.
27. `PhaseTwoPSGD.lean` — Shared boosted-PSGD driver `psgd_given_warmStart_and_set` under scale-free cutoff $R_S^2 \varepsilon^{1/4} \le 1$.
28. `ReductionTheorem.lean` — Phase II reduction algorithm `algReduction`, realized work `algReductionWork`, and `reduction_parameter_estimation` (`thm:reduction`).
29. `ReductionSchedule.lean` — Explicit $\exp(\mathrm{poly}) \cdot \widetilde{O}(\dots)$ bounds for `thm:reduction` (`reduction_parameter_estimation_schedule`).
30. `MainAlgorithm.lean` — Algorithm 1 (`alg:wStar`) schedules, `algMain`, and realized work `algMainWork`.
31. `MainSchedule.lean` — Explicit $\mathrm{poly}^{\mathrm{poly}}$ sample-size bound and $\le 10^{15} N^7$ work bound for `thm:main`.
32. `MainTheorem.lean` — End-to-end parameter estimation theorems `main_parameter_estimation` (`thm:main`) and `informal_main_theorem` (`infthm:main`).
33. `NonVacuityWitness.lean` — Joint non-vacuity witness `nonGaussian_twoInterval_joint_witness` on a 4-point non-Gaussian 2D base measure and 2-interval survival set.
34. `GaussianFeatures.lean` — Gaussian feature (`cor:Gaussian`) and product-truncation (`rem:generalityLee24`) corollaries.
35. `KnownSurvivalSet.lean` — Known survival set specialization (`cor:knownSurvivalSet`, `rem:improving`).

## Formalization Notes

### Statement and Proof Discrepancies in `arXiv:2602.12534v2`

This document records mathematical discrepancies and formalization choices identified during the Lean 4 formalization of Alexandros Kouridakis, Anay Mehrotra, Alkis Kalavasis, and Constantine Caramanis, *Linear Regression with Unknown Truncation Beyond Gaussian Features* (`arXiv:2602.12534v2`, `main.tex`). Every discrepancy listed below has a verified counterexample in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) satisfying all standing model assumptions of the paper, together with a proved repair.

### 1. VC Dimension of Unions of $k$ Intervals (`subsubsec:setLearningCorrectness`, `main.tex` L1682)

- **Source claim**: The proof states $\mathrm{VC}(\mathcal{H}_k) = k + 1$.
- **Discrepancy**: On $\mathbb{R}$, the class $\mathcal{H}_k$ of indicators of unions of at most $k$ intervals has VC dimension $2k$ (equal to $k + 1$ only at $k = 1$, and strictly larger $2k > k + 1$ for all $k \ge 2$).
- **Counterexamples**: `Papers.arxiv_2602_12534.not_hasVCDimLe_unionOfIntervalsClass_pred` (for $k \ge 1$, $\mathrm{VC}(\mathcal{H}_k) \not\le 2k - 1$) and `Papers.arxiv_2602_12534.not_hasVCDimLe_unionOfIntervalsClass_add_one` (for $k \ge 2$, $\mathrm{VC}(\mathcal{H}_k) \not\le k + 1$) in `UnionOfIntervalsVC.lean`.
- **Repair**: `hasVCDimLe_unionOfIntervalsClass` ($\mathrm{VC}(\mathcal{H}_k) \le 2k$) and `shatters_two_mul_unionOfIntervalsClass` (`UnionOfIntervalsVC.lean`); the sample-complexity constants in `PositiveOnlySetLearning.lean` use $2k$ in place of $k + 1$.

### 2. Iteration/Interval Counts and Endpoint Indexing in Positive-Only Set Learning (`alg:piu` L571 & L1682; `thm:unionsOfIntervalsPAC` L598; `alg:unions` L616 & L628–631 & L1676–1682; `thm:setLearningGuarantee` L1520; `cor:setEstimation` L1879)

- **Source claim**: In `main.tex` (`v2`), `alg:piu` runs for $T = (\varepsilon s)^{-q}$ rounds, `alg:unions` and `thm:unionsOfIntervalsPAC` discard $r = (k - 1)/(\varepsilon s)^q$ gaps (outputting at most $(k - 1)/(\varepsilon s)^q + 1$ intervals), and `thm:setLearningGuarantee` and `cor:setEstimation` state $k \varepsilon^{-\widetilde{O}(\dots)}$ intervals. In addition, `alg:unions` (L630) and the proof in `subsubsec:setLearningCorrectness` (L1678) write $(y^{(j_\ell)}, y^{(j_{\ell+1})})$. (An earlier draft `v1` stated $T = 1/\varepsilon$ and $r = (k - 1)/\varepsilon$.)
- **Discrepancy**: While `v2` (`main.tex`) already incorporates the $(\varepsilon s)^{-q}$ scaling, the smooth mass per discarded gap requires an additional $2 \cdot 2^q$ constant factor in $T$ and $r$, and $(y^{(j_\ell)}, y^{(j_{\ell+1})})$ should be the consecutive gap $(y^{(j_\ell)}, y^{(j_\ell + 1)})$.
- **Counterexamples**: For $k = 2$, $s = 1/2$, $q = 10$, $\varepsilon = 1/5$, and $\delta = 1/10$, `Papers.arxiv_2602_12534.not_pac_learner_six_intervals`, `Papers.arxiv_2602_12534.not_greedyUnionOfIntervals_five`, and `Papers.arxiv_2602_12534.not_algPiu_five` (`PositiveOnlyCounterexamples.lean`) prove that the `v1` counts $1/\varepsilon$ and $(k - 1)/\varepsilon$ fail (no positive-only learner outputting at most $6 = (k - 1)/\varepsilon + 1$ intervals, nor `greedyUnionOfIntervals 5` or `algPiu 5`, can achieve error $\le 1/5$ with probability $\ge 9/10$ for any sample size $n$).
- **Repair**: `algPiu` uses $T = \lceil 2 (2 / (\varepsilon s))^q \rceil$ (`measureReal_algPiu_symmDiff_le`, `PositiveOnlySetLearning.lean`) and `greedyUnionOfIntervals` discards `setLearningNumRemoved k s q ε = ⌈2 (k - 1) (2 / (ε s))^q⌉` consecutive gaps $(y^{(j_\ell)}, y^{(j_\ell + 1)})$ (`measureReal_greedyUnionOfIntervals_symmDiff_le`, `PositiveOnlySetLearning.lean`), yielding the corresponding repaired interval count in `TruncationSetLearning.lean` (`measureReal_clippedTruncationSetEstimator_guarantees`), consistent with the $(1/\varepsilon)^{O(q)}$ sample size stated in the paper.

### 3. Positive-Sample Response Marginal vs. $\mathcal{D}_y(w^\star)\vert_{S^\star}$ (`main.tex` L680 & L1845)

- **Source claim**: The prose identifies positive response samples $y \sim \mathcal{D}^\star_+$ with $\mathcal{D}_y(w^\star)\vert_{S^\star}$ (where $\mathcal{D}_y(w; \cdot) = \mathbb{E}_{x \sim \mathcal{D}_{\mathrm{obs}}}[\mathcal{N}(\cdot; \langle w, x \rangle, 1)]$).
- **Discrepancy**: In the truncated regression model $(x, y) \sim \mathcal{D}_{\mathrm{trunc}}$, covariates $x \sim \mathcal{D}_{\mathrm{obs}}$ carry one factor of $p(x, w^\star; S^\star)$ and $y \mid x$ is normalized by $1 / p(x, w^\star; S^\star)$, so the marginal law of $y$ equals $(\mathcal{D}_{y,\mathrm{base}}(w^\star))[\cdot \mid S^\star]$ (where $\mathcal{D}_{y,\mathrm{base}}(w^\star) = \mathbb{E}_{x \sim \mathcal{D}}[\mathcal{N}(\cdot; \langle w^\star, x \rangle, 1)]$ integrates over untruncated $x \sim \mathcal{D}$) rather than $(\mathcal{D}_y(w^\star))[\cdot \mid S^\star]$ (which weights covariates by $p(x, w^\star; S^\star)^2$).
- **Counterexample**: `Papers.arxiv_2602_12534.counterexample_snd_truncatedModelMeasure_ne_cond_responseMarginalMeasure` (`ResponseSmoothness.lean`), a 1D two-point witness satisfying all standing assumptions where the two measures differ.
- **Repair**: `snd_truncatedModelMeasure_eq_cond_baseResponseMeasure` identifies the true positive oracle law, and `responseMarginalMass_le_snd_truncatedModelMeasure_of_subset` (`ResponseSmoothness.lean`, consumed in `PositiveOnlyTwoMeasure.lean`) proves that $\mathcal{D}_y(w^\star; A) \le (\mathcal{D}_{\mathrm{trunc}, y})(A)$ for every measurable $A \subseteq S^\star$, enabling direct transfer of `alg:unions` without sample-complexity loss.

### 4. Missing $\|w^\star\|_2$ Factor in Clipping-Radius Proof (`thm:setLearningGuarantee` proof, `main.tex` L2001–2002)

- **Source claim**: Applying `lem:xMeanDistanceBound` inside `thm:setLearningGuarantee`, the proof writes $\lvert\langle w^\star, \hat{\mu} \rangle\rvert + L \le \lvert\langle w^\star, \mu \rangle\rvert + \Lambda / \alpha + L$.
- **Discrepancy**: By Cauchy–Schwarz and `lem:xMeanDistanceBound` ($\|\hat{\mu} - \mu\|_2 \le \Lambda / \alpha$), the discrepancy term is $\|w^\star\|_2 (\Lambda / \alpha)$ rather than $\Lambda / \alpha$. Note that the theorem statement (`main.tex` L1523) already exhibits the $(1 + \|w^\star\|_2)$ scaling.
- **Counterexample**: `Papers.arxiv_2602_12534.counterexample_inner_wStar_mean_sub_obsMean_gt` (`SamplingErrataCounterexamples.lean`), a 1D Rademacher witness with $\|w^\star\|_2 = 20$ and $\Lambda / \alpha = 6$ where $\lvert\langle w^\star, \hat{\mu} - \mu \rangle\rvert > 18 > 6$.
- **Repair**: `setLearningClipRadius` in `TruncationSetLearning.lean` incorporates the factor $\|w^\star\|_2 (\Lambda / \alpha)$, matching `thm:setLearningGuarantee` L1522–1532.

### 5. Exponent of $\Lambda$ in Local Strong Convexity (`cor:strongConvexity`, `eq:epsRequirement` `main.tex` L2275–2287 & `eq:strongConvexityConstant` `main.tex` L2289–2303)

- **Source claim**: `cor:strongConvexity` states a strong-convexity modulus with $\exp(-\Theta(M^4 \Lambda^4 / (\rho^6 \alpha^3)))$ (and matching $\varepsilon$ threshold).
- **Discrepancy**: Substituting the projection ball radius $\|w - w^\star\|_2 \le 12 \Lambda / (\rho^2 \alpha)$ into `lem:strongConvexity` squares the ball radius, yielding $\Lambda^2$ rather than $\Lambda^4$ in the exponent; when $\Lambda \ll 1$, $\Lambda^2 \gg \Lambda^4$, so the $\Lambda^4$ formula gives an exponentially larger constant than actually holds.
- **Counterexample**: `Papers.arxiv_2602_12534.counterexample_strongConvexity_lambda_pow_four` (`LocalStrongConvexity.lean`), showing that for every constant $c > 0$ there exist 1D two-point models with $\Lambda \ll 1$ whose Hessian on $\mathcal{P}$ is smaller than $c (\alpha^5 \rho^{10} / \Lambda^8) \exp(-45 M^4 \Lambda^4 / (\rho^6 \alpha^3))$.
- **Repair**: `strongConvexOn_perturbedNLL_closedBall` (`LocalStrongConvexity.lean`) proves the sharp $\Lambda^2$-exponent modulus and matching $\varepsilon$-requirement.

### 6. Small-$\Lambda$ Prefactor in Gradient Norm and Minimizer Closeness (`lem:gradientNormBound` `main.tex` L2312–2324 & `lem:closeness` `main.tex` L2326–2342)

- **Source claim**: `lem:gradientNormBound` states $\lVert \nabla \widetilde{\mathcal{L}}_S(w^\star) \rVert_2 \le \widetilde{O}((\Lambda^2 / \alpha)(1 + \|w^\star\|_2)(\|\mu\|_2 + \sigma)\sqrt{d}\varepsilon^{1/6})$.
- **Discrepancy**: Combining the good-event and tail bounds gives $(\Lambda + \Lambda^2) / \alpha$ rather than $\Lambda^2 / \alpha$, so pure $\Lambda^2 / \alpha$ scaling fails as $\Lambda \to 0$.
- **Counterexample**: `Papers.arxiv_2602_12534.counterexample_gradientNormBound_lambda_sq` (`PerturbedNLLCloseness.lean`).
- **Repair**: `norm_gradPerturbedNLL_wStar_le_of_radius_bound` and `norm_wStar_sub_isMinOn_le` (`PerturbedNLLCloseness.lean`).

### 7. Survival Lower Bound: Invoking `asmp:moments` under $\mathcal{D}_{\mathrm{obs}}$ and Small-$\Lambda$ Absorption (`lem:survivalProbabilityLowerBound`, `main.tex` L2452–2467 & L4372)

- **Source claim**: At `main.tex` L4372, the proof bounds $\mathbb{E}_{\mathcal{D}_{\mathrm{obs}}}[p_S(x)^2 \langle w - w^\star, x \rangle^2]$ via `asmp:moments` without a $1/\alpha$ factor, and L2455–2465 absorbs additive constants into $\Lambda^{12} \sigma^2 / (\rho^8 \alpha^6 (\alpha - \varepsilon)^2)$.
- **Discrepancies**:
  1. `asmp:moments` holds under the untruncated measure $\mathcal{D}$; passing from $\mathcal{D}_{\mathrm{obs}}$ to $\mathcal{D}$ incurs a factor of $1/\alpha$ (`main.tex` L4372; the same omission recurs in `lem:gradientSamplerBiasBound` L4737 and `lem:secondMomentBoundAux` L4944).
  2. In the small-$\Lambda = \rho$ regime ($\Lambda = M = \rho = r \ll 1$), $\Lambda^{12} / \rho^8 = r^4 \to 0$ whereas additive constants such as $2 + 2 \log(1 / (\alpha - \varepsilon))$ remain $\Omega(1)$.
- **Counterexamples**: `Papers.arxiv_2602_12534.counterexample_obsFeatureMeasure_moment_bound` (refuting the three $\mathcal{D}_{\mathrm{obs}}$ `asmp:moments` claims at L4372, L4737, and L4944) and `Papers.arxiv_2602_12534.counterexample_survivalProbabilityLowerBound_small_lambda` (refuting L2455–2465 for every universal constant $C > 0$ as $r \to 0$) in `SamplingErrataCounterexamples.lean`.
- **Repair**: `survivalProb_lower_bound_obsFeatureMeasure` (`SurvivalLowerBound.lean`) preserves both the $1/\alpha$ factor and explicit additive terms valid for all $\Lambda \ge 0, \rho > 0$.

### 8. Omitted $w^\star \in \mathcal{P}$ Hypothesis in Gradient-Sampler Runtime (`cor:gradientSamplerRuntime`, `main.tex` L2469–2485)

- **Source claim**: `cor:gradientSamplerRuntime` assumes $w \in \mathcal{P}$ without explicitly requiring $w^\star \in \mathcal{P}$ (unlike `lem:survivalProbabilityLowerBound` and `lem:gradientSecondMomentBound`).
- **Discrepancy**: When $w^\star \notin \mathcal{P}$, the center $\hat{w}$ and iterate $w \in \mathcal{P}$ can be arbitrarily far from $w^\star$, making $p(x, w; S)$ arbitrarily small and the DGT19 rejection step count arbitrarily large.
- **Counterexample**: `Papers.arxiv_2602_12534.counterexample_gradientSamplerRuntime_missing_hwStar` (`SamplingErrataCounterexamples.lean`), showing that for every bound $B \in \mathbb{R}$ there exists $w = \hat{w} \in \mathcal{P}$ violating the runtime bound with $\mathcal{D}_{\mathrm{obs}}$-probability $1$.
- **Repair**: `gradientSampler_steps_poly_bound_obsFeatureMeasure` (`SurvivalLowerBound.lean`) explicitly includes `wStar ∈ projectionBall wHat Λ ρ α`.

### 9. Factor of $\alpha^{-1/2}$ and Small-Parameter Terms in Gradient Bias (`lem:gradientSamplerBiasBound`, `main.tex` L2487–2503 & L4737)

- **Source claim**: `lem:gradientSamplerBiasBound` bounds the gradient bias by $\widetilde{O}((1 + \|w^\star\|_2)(\sigma^2 + \|\mu\|_2^2)(\Lambda^2 / \alpha^{5/4})\sqrt{d}\varepsilon^{1/4})$.
- **Discrepancy**: At L4737, the proof writes $\mathbb{E}_{\mathcal{D}_{\mathrm{obs}}}[\|x\|_2^2] \le \Lambda^2 d$ directly from `asmp:moments`; passing through $\mathcal{D}$ introduces an additional $1/\alpha$ inside the Cauchy–Schwarz square root, changing $\alpha^{-5/4}$ to $\alpha^{-7/4}$ (while small-$\Lambda$ and $\varepsilon \in [1/3, \alpha)$ regimes also require uncollapsed $(1 + \Lambda^2)$ and $\sqrt{\varepsilon/\alpha} + \varepsilon^{1/4}$ terms).
- **Counterexample**: `Papers.arxiv_2602_12534.counterexample_obsFeatureMeasure_moment_bound` (`SamplingErrataCounterexamples.lean`) refutes the L4737 step $\mathbb{E}_{\mathcal{D}_{\mathrm{obs}}}[\|x\|_2^2] \le \Lambda^2 d$.
- **Repair**: `gradientSamplerBiasBound` and `gradientSamplerBiasBound_of_le_one_third` (`GradientSamplerBounds.lean`).

### 10. Pointwise Survival Lower Bound and Moment/Exponent Scaling in Gradient Second Moment (`lem:secondMomentBoundAux` L4846–4852 & L4944; `lem:gradientSecondMomentBound` L2505–2527)

- **Source claims**:
  1. In `lem:secondMomentBoundAux` (`main.tex` L4846–4852), the proof deduces from $\mathbb{E}_{\mathcal{D}_{\mathrm{obs}}}[p_{S^\star}(x)] \ge \alpha$ that $p_S(x) \ge \alpha - \sqrt{\varepsilon} \ge \alpha^2 / 2$ pointwise for all $x \in \mathcal{A} = \{x \mid p_{S^\star \triangle S}(x) \le \sqrt{\varepsilon}\}$.
  2. At `main.tex` L4944 and in `lem:gradientSecondMomentBound` (L2505–2527), `asmp:moments` is invoked under $\mathcal{D}_{\mathrm{obs}}$ without $1/\alpha$ and constants are absorbed into $M^4 \Lambda^4$, producing $\alpha^{-2}$ instead of $\alpha^{-3}$ and scaling as $M^4 \Lambda^4 \to 0$ when $\Lambda, M \to 0$.
- **Counterexamples**:
  - `Papers.arxiv_2602_12534.counterexample_pointwise_survivalProb_in_goodEvent` (`GradientSamplerBounds.lean`), a 1D two-point model with $\mathcal{D}_{\mathrm{obs}}(\{x_1\}) = 3/4$ where $p_{S^\star}(x_1) < 10^{-4}$ while $\mathbb{E}_{\mathcal{D}_{\mathrm{obs}}}[p_{S^\star}] \ge 1/6$.
  - `Papers.arxiv_2602_12534.counterexample_obsFeatureMeasure_moment_bound` (`SamplingErrataCounterexamples.lean`), refuting L4944 directly.
  - `Papers.arxiv_2602_12534.counterexample_gradientSecondMomentBound_small_lambda_M` (`SamplingErrataCounterexamples.lean`), showing for every constant $C > 0$ and polylog exponent $p \in \mathbb{N}$ a 1D Dirac model with $\Lambda = M = \rho = r_p \ll 1$ where the true second moment is $\ge r_p^2 / 108$ while the $O(r_p^4 \log^p(1 / r_p))$ bound is strictly smaller.
- **Repair**: `secondMomentBoundAux_of_radius`, `gradientSecondMomentBound`, and `gradientSecondMomentBound_of_one_le` (`GradientSamplerSecondMoment.lean`) replace the pointwise claim on $\mathcal{A}$ with a split on $\mathcal{B} = \{2\sqrt{\varepsilon} \le p_{S^\star}(x) \land p_{S^\star \triangle S}(x) \le \sqrt{\varepsilon}\}$ versus $\mathcal{B}^c$, integrate $p_{S^\star}(x)\log(1/p_{S^\star}(x)) \le 1$ against $\mathcal{D}$, and carry the valid $(1 + M^4)(1 + \Lambda^4) / (\rho^4 \alpha^3)$ scaling.

### 11. Iterate Indexing and Post-Update Average in Biased PSGD Convergence (`lem:psgdConvergence`, `main.tex` L2560–2588)

- **Source claim**: `lem:psgdConvergence` states bounds for $g(w^{(t)})$ conditioned on $w^{(t-1)}$ against $\nabla \widetilde{\mathcal{L}}_S(w^{(t)})$ for $t \in [T]$, and concludes the optimization-error bound for the post-update average $\bar{w} = \frac{1}{T} \sum_{t=1}^T w^{(t)}$.
- **Discrepancy**: Algorithm 5 (`alg:psgd`, L2552) queries $g^{(t)}$ at the pre-update iterate $w^{(t-1)}$, so its unbiased/bounded-bias approximation holds against $\nabla f(w^{(t-1)})$ for $t \in [T]$ and yields the standard convergence bound directly for the pre-update average $\frac{1}{T}\sum_{t=0}^{T-1} w^{(t)}$; without either an additional gradient norm / step bound on the last iterate $w^{(T)}$ or controlling $\nabla f(w^{(t)})$ directly, the unshifted post-update average $\frac{1}{T}\sum_{t=1}^T w^{(t)}$ does not follow from assumptions at $t \in [T]$ alone.
- **Counterexample**: `Papers.arxiv_2602_12534.counterexample_psgdConvergence_postAvg_iterates_only` (`PSGDConvergence.lean`).
- **Repair**: `psgdConvergence_preAvg` proves the unconditional pre-update average bound; `psgdConvergence_postAvg_of_grad_bound` and `psgdConvergence_oracle_postAvg` (`PSGDConvergence.lean`) prove the post-update average bound via the step-size bound at $t = T$, which feeds cleanly into `cor_psgdBounds_postAvg`, `cor_psgdHighProbability_postAvg`, and `algMain`.

### 12. Countability Hypothesis for Abstract Positive-Only Learning (`thm:piu`, `PositiveOnlySetLearning.lean`)

- **Formalization note**: `measureReal_algPiu_symmDiff_le` adds an explicit `ℋ.Countable` measurability hypothesis to ensure that the empirical suprema over the abstract concept class $\mathcal{H}$ are measurable without imposing additional topological structure on $\mathcal{X}$. For the concrete union-of-intervals class `unionOfIntervalsClass k` used in `thm:unionsOfIntervalsPAC` and throughout the main theorem (`thm:main`), `UnionOfIntervalsVC.lean` instead constructs a countable pointwise-dense rational-endpoint subclass (`exists_countable_approx_unionOfIntervalsClass`), so no countability assumption on `unionOfIntervalsClass k` is needed.
