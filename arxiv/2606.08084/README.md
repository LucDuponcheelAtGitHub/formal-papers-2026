# Assessing Model Calibration with Boosting Trees

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Selim Gatti, *Assessing model calibration with boosting trees* (`arXiv:2606.08084v2`), compiled source `Manuscript.tex` (`\end{document}` at line 2182).

## Source & Attribution

- **Title**: *Assessing model calibration with boosting trees*
- **Author(s)**: Selim Gatti
- **Copyright**: Copyright © 2026 Selim Gatti (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.08084 (`arXiv:2606.08084v2`); arXiv math.ST
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, proposition, example, remark, mathematical construction, asymptotic theorem, and theoretical property of the Section 4 methods in the compiled `v2` manuscript is formalized strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms or external axiomatized theorems. All Lean declarations reside inside `namespace Papers.arxiv_2606_08084` and build on shared `Mathlib` and `TauCeti` carriers (together with `PaperLib.Probability.Kernel.CondExpKernel` and `PaperLib.Statistics.IsotonicRegression.{Basic,Pava}`).

- **Revision `v2` alignment**: Compared to `v1`, the `v2` revision adopts the terminology *strong calibration* ($T_n^{\mathrm{sc}}$), weakens Propositions 2.2 and 2.5 from $L^2(\mathbb{P})$ to $L^1(\mathbb{P})$ with an explicit Appendix A proof for Proposition 2.2, folds the auto-calibration convergence statement into Section 3.4 prose (Eqs. (3.6)–(3.7), `Manuscript.tex:671-681`), specifies the unweighted mean-space linear interpolation $\widetilde{\mu}^{\mathrm{boost}}_{\ell,\mathcal{B}}$ directly in Section 3.4 (Eq. (3.8), `L691-705`), updates Section 4.4 to construct $\widetilde{\mu}^{\mathrm{boost}}_{\ell,\mathcal{B}}$ and $h_{\ell,\mathcal{B}}$ directly on the mean-estimate space (`L1045-1065`), writes out the Poisson deviance loss (`L835-837`), empirical auto-calibration (`L1041-1044`), and exposure-weighted test residuals (`L875-884`), and adds Appendices B–C. All corresponding `L¹`, mean-space interpolation, deviance-loss, and exposure-weighted CLT theorems are formalized alongside the `L²` characterizations (Remark 2.3, `Manuscript.tex:243-245`).
- **Empirical experiments**: Sections 4.1–4.6 (`Tables 1–8` and the empirical plots in `FinalPlots/`) and Appendices B–C report numerical insurance dataset experiments (Swiss synthetic MTPL and French real MTPL datasets) and Monte Carlo simulation outputs; the underlying theoretical definitions and mathematical properties (dataset split partitions, Poisson claim frequency, Poisson deviance loss, homogeneous mean, unweighted/weighted averages and piecewise linear recalibration, isotonic recalibration and step extension, convex-blend $L^2$ risk monotonicity, exposure-weighted Studentized CLTs, and the Denuit et al. accumulation statistic) are formalized in `Defs.lean`, `NumericalModelTheory.lean`, and `BoostingProcedure.lean`.
- **Statement notes**: Two statement notes in compiled `v2` prose (Remark 3.3 at `Manuscript.tex:650-653` and Section 4.2 at `Manuscript.tex:885`) are witnessed by standard-Lean-axioms counterexamples and proved in sharp repaired form in `ErrataCounterexamples.lean`, `BoostingProcedure.lean`, and `NumericalModelTheory.lean`; see [Formalization Notes](#formalization-notes).

## Modules

| File | Scope |
| :--- | :--- |
| [`../arxiv_2606_08084.lean`](Papers/arxiv_2606_08084/) | Top-level entry module re-exporting all submodules |
| [`Defs.lean`](Papers/arxiv_2606_08084/Defs.lean) | Core predicates (`IsCalibrated`, `IsAutoCalibrated`, `IsExposureCalibrated`, `IsExposureAutoCalibrated`, `IsEmpiricallyAutoCalibrated`) and statistics/constructions (`trueCondMean`, `sampleMean`, `besselSampleVar`, `testStat`, `DatasetSplit`, `DatasetSplit.ofFinCounts`, `exists_nontrivial_datasetSplit`, `boostingIterate`, `signTestWeight`) |
| [`Calibration.lean`](Papers/arxiv_2606_08084/Calibration.lean) | Section 2.1–2.2: `trueCondMean = E[Y \| X]`, Eq. (2.1), `L¹` and `L²` Proposition 2.2 characterizations, $L^2$ orthogonality (Remark 2.3), and law invariance |
| [`AutoCalibration.lean`](Papers/arxiv_2606_08084/AutoCalibration.lean) | Section 2.3 & Section 3.4: strong calibration implies auto-calibration, interval/cohort identities, tail-interval (`Iic`/`Ici`) characterizations, `L¹` and `L²` Proposition 2.5 characterizations, and law invariance |
| [`ToyExample.lean`](Papers/arxiv_2606_08084/ToyExample.lean) | Example 2.6: 3-point covariate space `{A, B, C}` witness separating strong calibration from auto-calibration |
| [`ConditionalTests.lean`](Papers/arxiv_2606_08084/ConditionalTests.lean) | Single-function SLLN for sample variance (`Appendix A`) and Studentized CLT under strong calibration and auto-calibration |
| [`AsymptoticTests.lean`](Papers/arxiv_2606_08084/AsymptoticTests.lean) | Conditional i.i.d. kernel law, conditional Studentized CLT, unconditional weak convergence, Proposition 3.1, Section 3.4 auto-calibration CLT (Eq. (3.6)), and Appendix A |
| [`BoostingProcedure.lean`](Papers/arxiv_2606_08084/BoostingProcedure.lean) | Section 3.1–3.4 testing procedures, `IsCalTestWeight`, `IsAutoCalTestWeight`, `condBoostMean`, `recalMean`, Remark 3.2, `prop_theory_cal_of_boostingIterate`, two-sided Gaussian critical values and asymptotic level-$\alpha$ rejection, factorization and level-set obstruction, Denuit et al. statistic (Eq. (3.9)), `exists_boostingIterate_signTestWeight_witness`, and joint `[StandardBorelSpace]` non-vacuity witness |
| [`NumericalModelTheory.lean`](Papers/arxiv_2606_08084/NumericalModelTheory.lean) | Section 3.4 & Sections 4.1–4.6 theory: `synthetic_case1_split_cards` and `synthetic_case2_split_cards` (`60%/20%/20%` and `80%/10%/10%` dataset splits), Poisson claim expectation, conditional calibration, `exists_poisson_exposure_calibrated_witness`, and exposure-weighted Studentized CLTs, `poissonDevianceLoss` (`L(S, μ)`), homogeneous mean (Eq. (4.1)), unweighted/weighted averages and mean-space piecewise linear interpolation (`meanUnweightedInterp`, `meanWeightedInterp`), isotonic PAVA empirical auto-calibration and step extension, and Section 4.6 convex blend |
| [`ErrataCounterexamples.lean`](Papers/arxiv_2606_08084/ErrataCounterexamples.lean) | Standard-Lean-axioms counterexamples and sharp repairs for Remark 3.3 (`L650-653`) and Section 4.2 (`L885`) |
| [Formalization Notes](#formalization-notes) | Detailed documentation of the two `v2` statement notes and sharp repairs |

## Source Correspondence

| Compiled Source Item (`Manuscript.tex`) | Primary Lean Declaration(s) |
| :--- | :--- |
| Section 2.1 (`L207-210`): true conditional mean | `Papers.arxiv_2606_08084.trueCondMean`, `trueCondMean_ae_eq_condExp` |
| Definition 2.1 (`L221-227`) & Eq. (2.1) (`L229-232`) | `Papers.arxiv_2606_08084.IsCalibrated`, `isCalibrated_iff_ae_eq_trueCondMean`, `isCalibrated_iff_setIntegral`, `isCalibrated_iff_integral_indicator_mul` |
| Proposition 2.2 (Eq. (2.2), `L234-242`, Appendix A `L1901-1937`) & Remark 2.3 ($L^2$ orthogonality, `L243-245`) | `Papers.arxiv_2606_08084.integral_sub_mul_eq_zero_of_isCalibrated`, `isCalibrated_iff_integral_mul_of_integrable`, `isCalibrated_iff_integral_mul_integrable`, `isCalibrated_iff_integral_mul`, `isCalibrated_iff_integral_mul_unguarded`, `sq_integral_sub_eq_add_of_isCalibrated`, `sq_integral_sub_le_of_isCalibrated` |
| Definition 2.4 (`L251-257`), Eq. (2.3) & cohort identities (`L259-284`) | `Papers.arxiv_2606_08084.IsAutoCalibrated`, `IsCalibrated.isAutoCalibrated`, `IsAutoCalibrated.setIntegral_Icc`, `IsAutoCalibrated.integral_eq`, `IsAutoCalibrated.setIntegral_eq_singleton` |
| Proposition 2.5 (Eq. (2.4), `L288-296`) | `Papers.arxiv_2606_08084.integral_sub_mul_eq_zero_of_isAutoCalibrated`, `isAutoCalibrated_iff_integral_mul_of_integrable`, `isAutoCalibrated_iff_integral_mul_integrable`, `isAutoCalibrated_iff_integral_mul`, `isAutoCalibrated_iff_integral_mul_unguarded` |
| Example 2.6 (`L301-364`): 3-element covariate space | `Papers.arxiv_2606_08084.Covariate`, `toyMeasure`, `not_isCalibrated_toyMuHat₁`, `not_isCalibrated_toyMuHat₂`, `toy_isCalibrated_iff_eq`, `isAutoCalibrated_toyMuHat₁`, `isAutoCalibrated_toyMuHat₂`, `toyExample_witness` |
| Section 3.1–3.2 (`L408-587`) & Figure 1 (`L445-517`) | `Papers.arxiv_2606_08084.DatasetSplit`, `DatasetSplit.ofFinCounts`, `exists_nontrivial_datasetSplit`, `boostingIterate`, `signTestWeight` |
| Proposition 3.1 (Eqs. (3.3)–(3.5), `L594-611`) & Appendix A (`L1939-1969`) | `Papers.arxiv_2606_08084.prop_theory_cal`, `ae_condExpKernel_map_eq_frozen`, `conditionally_iid_given_boosting`, `ae_condExpKernel_tendstoInDistribution_testStat_cal`, `tendstoInDistribution_of_ae_frozen` |
| Remark 3.2 (`L613-616`) | `Papers.arxiv_2606_08084.prop_theory_cal_fixed_boosting_size`, `prop_theory_cal_of_boostingSample` |
| Section 3.3 procedure (`L621-648`), boosting-iterate CLT, & Remark 3.3 (`L650-653`) | `Papers.arxiv_2606_08084.IsCalTestWeight`, `prop_theory_cal_of_boostingIterate`, `twoSidedNormalCrit`, `tendsto_prob_twoSided_rejection_cal`, `exists_boostingIterate_signTestWeight_witness`, `testStat_const_mul_counterexample`, `prop_theory_cal_const_sign_witness`, `abs_testStat_const_mul_twoSided` |
| Section 3.4 auto-calibration CLT (Eqs. (3.6)–(3.7), `L667-681`) | `Papers.arxiv_2606_08084.prop_theory_auto_cal`, `ae_condExpKernel_tendstoInDistribution_testStat_auto_cal`, `tendsto_prob_twoSided_rejection_auto_cal`, `joint_boosting_asymptotic_witness` |
| Section 3.4 procedure (Eq. (3.8), `L683-776`), Remark 3.4 (`L737-752`), & Denuit et al. (Eq. (3.9)) | `Papers.arxiv_2606_08084.condBoostMean`, `recalMean`, `meanUnweightedInterp`, `IsAutoCalTestWeight`, `isAutoCalTestWeight_signTestWeight`, `abs_testStat_eq_of_isAutoCalTestWeight_eq`, `existsUnique_factorOnRange`, `exists_measurable_factor_of_comap`, `exists_measurable_boosting_factor_of_comap`, `exists_conflicting_biases_on_levelSet`, `isAutoCalibrated_iff_setIntegral_Iic`, `isAutoCalibrated_iff_setIntegral_Ici`, `accumCurve`, `denuitSupStat` |
| Section 4.1 (`L780-820`) & Section 4.2 dataset splits (`L860-863`) | `Papers.arxiv_2606_08084.DatasetSplit.ofFinCounts`, `synthetic_case1_split_cards`, `synthetic_case2_split_cards` |
| Section 4.2 (`L822-885`): Poisson claims, deviance loss, homogeneous mean (Eq. (4.1), `L845-849`), & exposure weighting | `Papers.arxiv_2606_08084.IsExposureCalibrated`, `IsExposureAutoCalibrated`, `poisson_claim_expectation`, `condExp_natCast_of_condDistrib_eq_poisson`, `poisson_claim_condExp_and_calibration`, `exists_poisson_exposure_calibrated_witness`, `isExposureCalibrated_iff_isCalibrated_of_poisson_condDistrib`, `tendstoInDistribution_exposure_testStat_of_isExposureCalibrated`, `tendstoInDistribution_exposure_testStat_of_isExposureAutoCalibrated`, `indep_exposure_not_implies_unweighted_calibration`, `isExposureCalibrated_iff_isCalibrated_of_indepFun`, `isExposureAutoCalibrated_iff_isAutoCalibrated_of_condExp_mul`, `poissonUnitDeviance_eq_paper`, `poissonDevianceLoss`, `homMean` |
| Section 4.3 (`L890-1035`): Poisson deviance & sign test weight (`c = 0.01`) | `Papers.arxiv_2606_08084.poissonUnitDeviance`, `poissonDeviance`, `poissonDevianceLoss`, `signTestWeight`, `isCalTestWeight_signTestWeight` |
| Section 4.4 (`L1037-1285`): empirical auto-calibration, mean-space weighted interpolation, & isotonic recalibration | `Papers.arxiv_2606_08084.IsEmpiricallyAutoCalibrated`, `isEmpiricallyAutoCalibrated_homMean`, `empWeightedAvg`, `meanWeightedInterp`, `piecewiseLinearInterp`, `piecewiseLinearRecal`, `autoCal_factor_of_piecewiseLinear`, `isEmpiricallyAutoCalibrated_isotoneLSE`, `isEmpiricallyAutoCalibrated_isotoneStandardPava`, `isotoneStepExt`, `isEmpiricallyAutoCalibrated_isotoneStepExt` |
| Section 4.5 (`L1288-1489`): Power of the tests (100 simulations & null asymptotic normality) | `Papers.arxiv_2606_08084.prop_theory_cal`, `prop_theory_auto_cal`, `tendsto_prob_twoSided_rejection_cal`, `tendsto_prob_twoSided_rejection_auto_cal`, `tendstoInDistribution_exposure_testStat_of_isExposureCalibrated`, `tendstoInDistribution_exposure_testStat_of_isExposureAutoCalibrated` |
| Section 4.6 (`L1491-1521`; convex-blend model at `L1491-1498`): Sensitivity of the tests | `Papers.arxiv_2606_08084.convexBlendModel`, `sq_integral_sub_convexBlendModel_mono`, `sq_integral_sub_convexBlendModel_eq_add_of_isCalibrated` |

## Formalization Notes

Formalization notes for Selim Gatti, *Assessing model calibration with boosting trees* (`arXiv:2606.08084v2`), relative to the compiled LaTeX source `Manuscript.tex` (`\end{document}` at line 2182).

All counterexamples and repaired theorems referenced below are proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in [`ErrataCounterexamples.lean`](Papers/arxiv_2606_08084/ErrataCounterexamples.lean), [`BoostingProcedure.lean`](Papers/arxiv_2606_08084/BoostingProcedure.lean), and [`NumericalModelTheory.lean`](Papers/arxiv_2606_08084/NumericalModelTheory.lean).

---

### 1. Sign Dependence of $T_n^{\mathrm{sc}}$ Under Constant Test Functions (Remark 3.3, `Manuscript.tex:650-653`)

- **Compiled claim** (Remark 3.3, `Manuscript.tex:650-653`):
  When $\widehat{\mu}_\ell(\mathbf{X}) = \widehat{\mu}^{\mathrm{boost}}_{\ell,\mathcal{B}}(\mathbf{X})$ $\mathbb{P}$-a.s., Step 2 assigns $g_{\ell,\mathcal{B}}(\mathbf{x}) \equiv c \in \mathbb{R} \setminus \{0\}$ (`Manuscript.tex:634`). Remark 3.3 comments that *"in this situation, the value of the test statistic $T_n^{\textrm{sc}}$ would not depend on the choice of the constant $c$."* (The same constant branch $h_{\ell,\mathcal{B}}(m) = c \in \mathbb{R} \setminus \{0\}$ occurs in Section 3.4 Step 2 at `Manuscript.tex:720` when $\widetilde{\mu}^{\mathrm{boost}}_{\ell,\mathcal{B}}(m) = m$.)
- **Discrepancy**:
  Scaling residuals $R_i = Y_i - \widehat{\mu}_\ell(\mathbf{X}_i)$ by $c \neq 0$ scales the sample mean $\bar{Z}$ by $c$ while scaling the sample standard deviation $\sqrt{S_Z^2 / n}$ by $|c|$. Consequently,
  $$T_n(c \cdot R) = \mathrm{sign}(c)\, T_n(R)$$
  (`Papers.arxiv_2606_08084.testStat_const_mul_of_pos` and `Papers.arxiv_2606_08084.testStat_const_mul_of_neg`). In particular, negative constants $c < 0$ negate the signed statistic $T_n^{\mathrm{sc}}$ relative to $c > 0$.
- **Verified counterexamples**:
  - Deterministic witness: `Papers.arxiv_2606_08084.testStat_const_mul_counterexample` (`R = [0, 2, ...]`, `n = 2`), where $T_2(1 \cdot R) = 1 \neq -1 = T_2((-1) \cdot R)$.
  - Full probabilistic witness satisfying all hypotheses of Proposition 3.1 (i.i.d. sequence on `Fin 2 → Bool × Bool`, strongly calibrated `μhat`, `0 < Var < ∞`): `Papers.arxiv_2606_08084.prop_theory_cal_const_sign_witness` proves strictly positive probability for $T_2^{\mathrm{sc}}(1) \neq T_2^{\mathrm{sc}}(-1)$.
- **Sharp repair**:
  The absolute value $|T_n^{\mathrm{sc}}|$ (and $|T_n^{\mathrm{ac}}|$)—and therefore the two-sided rejection decision $|T_n^{\mathrm{sc}}| > \Phi^{-1}(1 - \alpha/2)$ in Step 4 (`Manuscript.tex:642-646`, and `Manuscript.tex:729-733`)—is invariant under every nonzero constant $c \neq 0$, and the signed statistic is invariant under all $c > 0$:
  - `Papers.arxiv_2606_08084.abs_testStat_const_mul`
  - `Papers.arxiv_2606_08084.abs_testStat_const_mul_twoSided`
  - `Papers.arxiv_2606_08084.abs_testStat_eq_of_isCalTestWeight_eq`
  - `Papers.arxiv_2606_08084.abs_testStat_eq_of_isAutoCalTestWeight_eq`

---

### 2. Independence Between Exposure `v` and Covariates `X` Does Not Imply Unweighted Calibration (Section 4.2, `Manuscript.tex:885`)

- **Compiled claim** (Section 4.2, `Manuscript.tex:865-885`):
  After defining exposure-weighted strong calibration $\mathbb{E}[v\widehat{\mu}_\ell(\mathbf{X}) \mid \mathbf{X}] = \mathbb{E}[v Y \mid \mathbf{X}]$ a.s. and exposure-weighted auto-calibration $\mathbb{E}[v\widehat{\mu}_\ell(\mathbf{X}) \mid \widehat{\mu}_\ell(\mathbf{X})] = \mathbb{E}[v Y \mid \widehat{\mu}_\ell(\mathbf{X})]$ a.s., line 885 states that the unweighted definitions in Section 2 can be retrieved from these two exposure-weighted equations *"by assuming, for example, that $v$ is independent of $\mathbf{X}$ or $v = 1, \mathbb{P}\text{-a.s.}$"*
- **Discrepancy**:
  While $v = 1$ $\mathbb{P}$-a.s. does recover the unweighted definitions (when $\widehat{\mu}_\ell(\mathbf{X})$ is integrable), marginal independence of $v$ and $\mathbf{X}$ alone does **not** suffice for general $(Y, \mathbf{X}, v)$: $v$ can remain correlated with the response $Y$, distorting $\mathbb{E}[vY \mid \mathbf{X}]$ away from $\mathbb{E}[v \mid \mathbf{X}]\mathbb{E}[Y \mid \mathbf{X}]$.
- **Verified counterexample**:
  `Papers.arxiv_2606_08084.indep_exposure_not_implies_unweighted_calibration` constructs a probability space `Bool × Bool` with exposure $v(\omega) \in \{1/2, 1\} \subset (0, 1]$ (`IndepFun v X P`), response $Y(\omega) \in \{0, 1\}$, and constant predictor $\widehat{\mu} \equiv 2/3$ satisfying both `IsExposureCalibrated` and `IsExposureAutoCalibrated`, yet failing both `IsCalibrated` and `IsAutoCalibrated` (since $\mathbb{E}[Y] = 1/2 \neq 2/3 = \mathbb{E}[\widehat{\mu}(\mathbf{X})]$).
- **Sharp repairs**:
  1. Almost-sure unit exposure $v = 1$ $\mathbb{P}$-a.s. (with $\widehat{\mu}(\mathbf{X})$ integrable): `Papers.arxiv_2606_08084.isExposureCalibrated_iff_isCalibrated_of_ae_one`, `Papers.arxiv_2606_08084.isExposureAutoCalibrated_iff_isAutoCalibrated_of_ae_one`.
  2. Joint independence of $v$ from $(Y, \mathbf{X})$ with $\mathbb{E}[v] \neq 0$: `Papers.arxiv_2606_08084.isExposureCalibrated_iff_isCalibrated_of_indepFun`, `Papers.arxiv_2606_08084.isExposureAutoCalibrated_iff_isAutoCalibrated_of_indepFun`.
  3. Conditional factorization $\mathbb{E}[vY \mid \mathcal{G}] = \mathbb{E}[v \mid \mathcal{G}]\,\mathbb{E}[Y \mid \mathcal{G}]$ a.s. with $\mathbb{E}[v \mid \mathcal{G}] \neq 0$ a.s.: `Papers.arxiv_2606_08084.isExposureCalibrated_iff_isCalibrated_of_condExp_mul` ($\mathcal{G} = \sigma(\mathbf{X})$) and `Papers.arxiv_2606_08084.isExposureAutoCalibrated_iff_isAutoCalibrated_of_condExp_mul` ($\mathcal{G} = \sigma(\widehat{\mu}(\mathbf{X}))$).
  4. Under the Section 4.2 Poisson conditional law $N \mid (\mathbf{X}, v) \sim \mathrm{Poi}(\mu^*(\mathbf{X}) v)$ with $Y = N / v$ ($v > 0$) and $\mathbb{E}[v \mid \mathbf{X}] \neq 0$ a.s.: `Papers.arxiv_2606_08084.isExposureCalibrated_iff_isCalibrated_of_poisson_condDistrib`.
