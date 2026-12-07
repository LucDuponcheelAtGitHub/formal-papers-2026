# Inverting Poisson–Laguerre Tessellations (`arXiv:2606.02065v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *"Inverting Poisson–Laguerre tessellations"* by Thomas van der Jagt, Geurt Jongbloed, and Martina Vittorietti (`arXiv:2606.02065v1`).

## Source & Attribution

- **Title**: *Inverting Poisson-Laguerre tessellations*
- **Author(s)**: Thomas van der Jagt, Geurt Jongbloed, Martina Vittorietti
- **Copyright**: Copyright © 2026 Thomas van der Jagt, Geurt Jongbloed, Martina Vittorietti (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.02065 (`arXiv:2606.02065v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

During formalization of `main.tex` (`arXiv:2606.02065v1`), four minor typographical/omitted-hypothesis issues in the preprint were identified, refuted by explicit counterexamples on canonical Euclidean spaces, and repaired with full proofs of all downstream results:

1. **Unit-ball volume constant $\kappa_d$ (`main.tex:138`, `arXiv:2606.02065v1`)**:
   - *Source issue*: `main.tex:138` prints $\kappa_d = \frac{2\pi^{d/2}}{\Gamma(d/2 + 1)}$ with a spurious factor of `2` (the $(d-1)$-dimensional sphere surface area rather than the $d$-dimensional unit-ball volume used throughout `(4)` and `(6)` and in $p_F$ at `main.tex:352`).
   - *Lean disproof & repair*: `kappa_typo_counterexample` (`Papers/arxiv-2606.02065/OverparameterizationCounterexample.lean`) refutes the spurious factor `2` in `d = 2`, while `unitBallVol` (`Papers/arxiv-2606.02065/Defs.lean`) defines $\kappa_d = \pi^{d/2}/\Gamma(d/2+1)$ and `unitBallVol_eq_volumeReal_closedBall` / `unitBallVol_two` verify equality with `volume.real (Metric.closedBall 0 1)`.

2. **Sign of quadratic and inner-product terms in Theorem 2 and $f_0$ (`main.tex:291` and `main.tex:341`, `arXiv:2606.02065v1`)**:
   - *Source issue*: Theorem 2 (`main.tex:291`) prints $h_i' = \lambda h_i + \lambda(\lambda - 1)\|x_i\|^2 + 2\lambda\langle x_i, c\rangle + z$ with `+` signs on the quadratic and inner-product terms (whereas preserving Laguerre cells under $x_i' = \lambda x_i + c$ requires `-` signs, as used in the proof at `main.tex:324`). Similarly, the inverse transformation $f_0(x, h)$ at `main.tex:341` reverses those two signs.
   - *Lean disproofs & repairs*: `overparameterization_laguerre_hard_counterexample` (`Papers/arxiv-2606.02065/OverparameterizationCounterexample.lean`) constructs an explicit regular, general-position countable planar site family $\varphi$ and diagram-equivalent $\psi$ refuting the literal `+`-sign transformation; `overparameterization_laguerre_hard`, `overparameterization_laguerre_hard_indexed`, and `overparameterization_laguerre_hard_nonvacuity` (`Papers/arxiv-2606.02065/Overparameterization.lean`) prove Theorem 2 for the repaired transformation `Metric.laguerreTransform`. In Section 4, `f0_literal_not_diagram_invariant` (`Papers/arxiv-2606.02065/OverparameterizationCounterexample.lean`) refutes diagram invariance of the literal `main.tex:341` formula, and `f0`, `fInv`, `f0Homeomorph`, `fInv_f0_eq`, and `laguerreCell_support_map_f0` (`Papers/arxiv-2606.02065/Defs.lean`) implement the repaired inverse pair.

3. **Connectedness on bounded domains (`main.tex:328–330`, Remark 3, `arXiv:2606.02065v1`)**:
   - *Source issue*: Remark 3 asserts that Theorem 2 extends to a bounded domain $A \subset \mathbb{R}^d$ whenever each generator's cell intersects $\mathrm{int}(A)$ with nonempty interior, omitting connectivity of the restricted facet and ridge-link graphs inside $\mathrm{int}(A)$.
   - *Lean disproof & repair*: `bounded_domain_overparameterization_counterexample` (`Papers/arxiv-2606.02065/OverparameterizationBounded.lean`) exhibits two diagram-equivalent 3-site configurations on $A = [0, 4] \times [-1, 1]$ not related by any global `Metric.laguerreTransform`, while `bounded_domain_overparameterization_repaired` and `bounded_domain_overparameterization_repaired_nonvacuity` prove the full equivalence under explicit `RestrictedFacetAdj` and `RestrictedRidgeAdj` connectivity in `interior A`.

4. **Centered generator average in the closed-form $\hat{\lambda}_n$ identity (`main.tex:651–660`, `arXiv:2606.02065v1`)**:
   - *Source issue*: In the proof of Theorem 4 (`main.tex:654–660`), the transformed-window generator average $\frac{1}{\nu_d(W_n)} \sum_{(x,h) \in f_0(\eta)} \mathbf{1}_{W_n^0}(x) v_{x,h} x$ is written as $A_n$, which omits the centering and scaling $\tilde{A}_n = \lambda_0^{-1}(A_n - D_n c_0)$ when $c_0 \neq 0$ (the asymptotic consistency conclusions of Theorem 4 remain valid because $\tilde{A}_n$ is uniformly tight / a.s. bounded whenever $A_n$ is, since $D_n \to 1$ a.s.).
   - *Lean repair*: `hatLambda_eq_profile_formula` (`Papers/arxiv-2606.02065/WlsEstimatorIdentities.lean`) proves the exact algebraic identity in terms of `tildeA = lam0⁻¹ • (An W μ - Dn W μ • c0)`, and `thm_consistent_inversion` (`Papers/arxiv-2606.02065/ConsistentInversion.lean`) proves both weak and strong consistency for arbitrary $c_0 \in \mathbb{R}^d$.

## Source-to-Lean Correspondence

### Reusable Library Modules (`PaperLib/`)

| Mathematical Content | `PaperLib` Module & Declarations |
|---|---|
| Laguerre power, cells, diagrams, half-spaces, transforms, empty-ball regions, cone coverings | [`PaperLib.Probability.StochasticGeometry.LaguerreTessellation.Basic`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/StochasticGeometry/LaguerreTessellation/Basic.lean): `Metric.laguerreWeightPower`, `Metric.laguerreCell`, `Metric.openLaguerreCell`, `Metric.laguerreDiagram`, `Metric.laguerreHalfSpace`, `Metric.openLaguerreHalfSpace`, `Metric.laguerreTransform`, `Metric.laguerreEmptyBallRegion`, `Metric.stdConeFamily` |
| Shift mixing and ergodicity for marked/unmarked Poisson random measures | [`PaperLib.Probability.Ergodic.PoissonMixing`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/Ergodic/PoissonMixing.lean): `ProbabilityTheory.tendsto_poissonLaw_prod_inter_preimage_markedShift`, `ProbabilityTheory.poissonLaw_prod_eq_zero_or_one_of_markedShift_invariant`, `ProbabilityTheory.isErgodicAddAction_markedShift_poissonLaw_prod`, `ProbabilityTheory.tendsto_poissonLaw_inter_preimage_shift`, `ProbabilityTheory.isErgodicAddAction_shift_poissonLaw` |
| Convex averaging sequences, spatial Birkhoff averages, Tempelman & Daley–Vere-Jones Prop. 13.4.I | [`PaperLib.Probability.Ergodic.SpatialErgodic`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/Ergodic/SpatialErgodic.lean): `Convex.IsAveragingSeq`, `MeasureTheory.spatialBirkhoffAvg`, `IsPoissonRandomMeasure.ae_tendsto_spatialAvg_markedShift`, `IsPoissonRandomMeasure.ae_tendsto_reduced_spatialAvg_markedShift_ennreal` |

### Paper Modules (`Papers/arxiv-2606.02065/`)

| Source Reference (`main.tex`) | Mathematical Statement | Lean Declaration & Module |
|---|---|---|
| Section 2, Def. 1 (`144–150`) | Poisson point process on $(\mathbb{X}, \mathcal{X})$ with intensity $\Lambda$ | `IsPoissonProcess`, `isPoissonProcess_iff` (`Defs.lean`) |
| Section 2 (`138`, repaired) | Unit-ball volume $\kappa_d$ & disproof of factor `2` | `unitBallVol`, `unitBallVol_eq_volumeReal_closedBall`, `unitBallVol_two` (`Defs.lean`), `kappa_typo_counterexample` (`OverparameterizationCounterexample.lean`) |
| Section 2.2 (`170`) | Crystallization growth characterization of $C((x, h), \varphi)$ | `crystallization_iff_mem_laguerreCell` (`SupportMeasurability.lean`) |
| Section 2.3 (`211–222`) | Regularity and general position conditions & a.s. satisfaction | `IsRegularSiteSet`, `IsGeneralPositionSiteSet` (`OverparameterizationGeometry.lean`), `ae_isRegularSiteSet`, `ae_isRegular_and_isGeneralPosition` (`WlsExpectedCriterion.lean`), `ae_isGeneralPositionSiteSet` (`AsymptoticLimits.lean`) |
| Section 2.3, `(3)`–`(4)` (`226–230`) | Exclusion set $A_{x,h,y}$ & cell inclusion probability | `setA` (`SupportMeasurability.lean`), `point_inclusion_probability`, `ennreal_point_inclusion_probability` (`TessellationMoments.lean`) |
| Section 2.3, `(5)`–`(6)` (`234–240`) | Robbins' moment theorem & unit expected cell volume | `robbins_moment`, `ennreal_robbins_moment`, `mean_cell_volume1` (`TessellationMoments.lean`) |
| Section 3, Lemma 1 (`247–254`) | Forward invariance of Laguerre diagram under `laguerreTransform` | `overparameterization_laguerre_easy`, `overparameterization_laguerre_easy_set` (`Overparameterization.lean`) |
| Section 3, Remark 1 (`272–279`) | Unique fixed point $c' = c / (1 - \lambda)$ for $\lambda \neq 1$ | `overparameterization_laguerre_easy_shifted` (`Overparameterization.lean`) |
| Section 3, Remark 2 & Fig. 1 (`76–88, 281–283`) | 2D planar overparameterization witness & diagram coincidence | `fig1_overparameterization_witness` (`Overparameterization.lean`) |
| Section 3, Theorem 2 (`287–294, 324`) | Literal `+`-sign counterexample & repaired global rigidity theorem + non-vacuity | `overparameterization_laguerre_hard_counterexample` (`OverparameterizationCounterexample.lean`), `overparameterization_laguerre_hard`, `overparameterization_laguerre_hard_indexed`, `overparameterization_laguerre_hard_nonvacuity` (`Overparameterization.lean`) |
| Section 3, Remark 3 (`328–330`) | Bounded-domain counterexample & repaired facet/ridge connectivity characterization | `bounded_domain_overparameterization_counterexample`, `bounded_domain_overparameterization_repaired`, `bounded_domain_overparameterization_repaired_nonvacuity` (`OverparameterizationBounded.lean`) |
| Section 4.1, `(12)` (`341–349, 393`) | Literal $f_0$ counterexample & repaired $f_0, f_{\mathrm{inv}}, W_n^0, T_n(\lambda, c)$ | `f0`, `fInv`, `f0Homeomorph`, `transformedWindow`, `critFun`, `critFun_eq` (`Defs.lean`), `f0_literal_not_diagram_invariant` (`OverparameterizationCounterexample.lean`) |
| Section 4.1, Lemma 2 (`354–356`) | Tail bound $p_F(y) \leq (\kappa_d \|y\|^d)^{-1}$ and finite moments $\int \|y\|^q p_F(y)\,dy < \infty$ | `pF` (`Defs.lean`), `pF_moments_lemma` (`CellPairBounds.lean`) |
| Section 4.1, Lemma 3 (`358–363`) | Explicit formula for $\mathbb{E}[T_n(\lambda, c)]$ and global minimum at $(\lambda_0, c_0)$ | `criterion_function_expected_value_lemma` (`WlsExpectedCriterion.lean`) |
| Section 4.2 (`390`) | Strict global minimality of $(\lambda_0, c_0)$ for $\mathbb{E}[T_n(\lambda, c)]$ | `expected_critFun_strictMinOn` (`AsymptoticLimits.lean`) |
| Section 4.2, `(13)`–`(16)` (`395–457`) | Reconstructed point process $\hat{\eta}_n^*$, WLS objective, $(\hat{\lambda}_n, \hat{c}_n)$, normal equations | `reconstructedPointProcess` (`EdgeCorrectedEstimation.lean`), `wlsObj` (`Defs.lean`), `hatLambda`, `hatC`, `critFun_eq_const_add_wlsObj`, `hatDenom_pos_of_two_generators`, `hatLambda_hatC_isMinOn`, `wlsDesignMatrix`, `wlsRhsVec`, `hatLambda_hatC_normal_eq` (`WlsEstimators.lean`) |
| Section 4.3, Lemma 4 (`463–469`) | Ball-in-cell inclusion criterion via `laguerreEmptyBallRegion` | `ball_in_cell_lemma` (`WlsEstimatorIdentities.lean`) |
| Section 4.3, Lemma 5 (`480–484`) | Cell-in-ball containment via cone covering | `cell_in_ball_lemma` (`WlsEstimatorIdentities.lean`) |
| Section 4.3, Theorem 3 (`488–493`) | Almost-sure pointwise convergence $T_n(\lambda, c) \to T(\lambda, c)$ | `criterion_func_asymptotics` (`WlsCriterionAsymptotics.lean`) |
| Section 4.3, Lemma 6, `(17)`–`(18)` (`497–504`) | Almost-sure limits $D_n \to 1$ and $B_n \to 0$ | `Dn`, `Bn` (`Defs.lean`), `ae_tendsto_Dn`, `ae_tendsto_Bn`, `lemma_common_limits` (`AsymptoticLimits.lean`) |
| Section 4.3, `(20)`–`(22)` (`530–542`) | Profile minimizer $\bar{\lambda}_n(c)$ and quadratic optimality bound | `lambdaOfC`, `Mn` (`Defs.lean`), `critFun_sub_lambdaOfC_eq` (`WlsEstimatorIdentities.lean`) |
| Section 4.3, Lemma 7 (`545–547`) | Almost-sure divergence $M_n \to \infty$ | `Mn_eq`, `Mn0_limit_lemma` (`AsymptoticLimits.lean`) |
| Section 4.3, Corollary 1 (`571–573`) | Strong consistency $\bar{\lambda}_n(c) \to \lambda_0$ a.s. | `corr_consistentcy_lambda_c` (`AsymptoticLimits.lean`) |
| Section 5, `(28)` (`630–636`) | Mean generator vector $A_n$ and $\mathbb{E}[A_n] = c(W_n)$ | `An` (`Defs.lean`), `integral_An_eq_centroid` (`AnMoments.lean`) |
| Section 5, Theorem 4 (`639–672`) | Closed-form $(\hat{\lambda}_n, \hat{c}_n)$ identities; weak and strong consistency | `hatLambda_eq_profile_formula`, `hatC_eq_simplified` (`WlsEstimatorIdentities.lean`), `thm_consistent_inversion` (`ConsistentInversion.lean`) |
| Section 5, Example 1 (`680–693`) | Behavior of $\bar{A}_n$: $L^2$ and in-probability convergence for $d \geq 3$; 2D CLT | `barAn`, `tendsto_integral_norm_sq_barAn_cubeWindow`, `tendstoInMeasure_barAn_cubeWindow`, `tendstoInDistribution_barAn_cubeWindow_two` (`PoissonMeanExample.lean`) |
| Section 5, Proposition 1 (`697–703`) | Second-moment bound for cell volumes via 2-point inclusion | `prop_second_moment_bound` (`CellVolumeBounds.lean`) |
| Section 5, Lemma 8 (`707–709`) | Uniform finiteness $\mathbb{E}[\nu_d(C((x, h), \eta))^p] < \alpha_p < \infty$ for all $p \in \mathbb{N}$ | `lemma_individual_second_moment_finite` (`CellVolumeBounds.lean`) |
| Section 5, Theorem 5 (`711–714`) | Finiteness of integrated $p$-th cell volume moments $\beta_p < \infty$ | `thm_integrated_second_moment` (`CellVolumeBounds.lean`) |
| Section 5, Lemma 9 (`716–719`) | Uniform bound $\mathbb{E}[v_{x_1,h_1}(\eta+\delta_{(x_2,h_2)}) v_{x_2,h_2}(\eta+\delta_{(x_1,h_1)})] \leq 4$ | `lemma_bound_product_cell_volumes` (`CellPairBounds.lean`) |
| Section 5, `(34)` (`746–748`) | General bivariate-Mecke $L^2$ upper bound on $\mathbb{E}[\|A_n\|^2]$ | `an_simple_l2_bound` (`AnMoments.lean`) |
| Section 5, Theorem 6 (`751–762`) | Exponentially decaying stabilization radius $R_x(\eta)$ | `stabilization_theorem` (`Stabilization.lean`) |
| Section 5, Lemma 10 (`766–770`) | Poisson $L^2$-Poincaré inequality | `poincare_inequality_lemma` (`Stabilization.lean`) |
| Section 5, Theorem 7 (`774–778`) | Quantitative $O(n^{-(1 - 2/d)})$ bound for $\mathbb{E}[\|A_n\|^2]$, $L^2$ convergence ($d \geq 3$), tightness ($d \geq 2$), and consistency | `thm_an_L2_bound` (`AnConsistencyBound.lean`), `consistent_inversion_of_bounded_weights` (`ConsistentInversion.lean`) |
| Section 6, `(35)`–`(38)` (`793–984`) | Edge-corrected estimator $(\bar{\lambda}_n, \bar{c}_n)$, simulation weight distributions, self-inclusion count, empirical CDF $\bar{G}_n$, and $\bar{F}_{n,0}$ inversion | `barLambda`, `barC`, `barLambda_barC_isMinOn`, `simUniformWeightMeasure`, `simDiscreteWeightMeasure`, `etaZero`, `expectedSelfInclusionCount_eq`, `barGn`, `barFnZero`, `barFnZero_mono`, `barFnZero_apply_jump` (`EdgeCorrectedEstimation.lean`) |
