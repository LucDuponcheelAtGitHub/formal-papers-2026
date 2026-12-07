# Dynamic Generalized Gromov–Wasserstein Optimal Transport (`arXiv:2609.20008v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory in **Dynamic Generalized Gromov-Wasserstein Optimal
Transport** (`arXiv:2609.20008v2`) by Junda Ying, Zhiwei Zeng, Peijie Zhou, and Lei Zhang.

## Source & Attribution

- **Title**: *Dynamic Generalized Gromov-Wasserstein Optimal Transport*
- **Author(s)**: Junda Ying, Zhiwei Zeng, Peijie Zhou, Lei Zhang
- **Copyright**: Copyright © 2026 Junda Ying, Zhiwei Zeng, Peijie Zhou, Lei Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.20008 (`arXiv:2609.20008v2`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) section are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized version**: `arXiv:2609.20008v2` (`preprint_version.tex`).
- **Mathematical coverage**: Formalizes all numbered propositions, theorems, remarks, equations, and mathematical appendices of `arXiv:2609.20008v2` inside `namespace Papers.arxiv_2609_20008`, stated on shared `Mathlib`, `TauCeti`, and `PaperLib` optimal-transport and measure-theoretic carriers (`TauCeti.IsCoupling`, `TauCeti.wassersteinEDist`, `TauCeti.gromovWassersteinEDist`, `TauCeti.IsContinuityEquation`, `ProbabilityTheory.condDistrib`, and `MeasureTheory.IsDiscreteCoupling`).
- **Non-mathematical sections omitted**: Empirical benchmark tables, biological dataset pre-processing descriptions, and neural network architecture/runtime logs (Section 6, Appendices B.1–B.2, B.5, C, D.4–D.9, and narrative overview prose in Sections 1–2 and 7) contain no mathematical propositions or proofs and are outside formalization scope.
- **Source statement notes**: Two localized statement discrepancies in Appendix D.2.1 (`preprint_version.tex`, lines 1639 and 1653 of `arXiv:2609.20008v2`) are recorded with compiling counterexamples and sharp repaired characterizations in [Formalization Notes](#formalization-notes).

## Section-to-Module Mapping

| Source Section (`arXiv:2609.20008v2`) | Lean Module | Key Formalized Results |
| :--- | :--- | :--- |
| Section 3 (`sec:preliminaries`, Eqs. 1–4) | [`StaticAndDynamicOT.lean`](Papers/arxiv_2609_20008/StaticAndDynamicOT.lean) | Static OT (`staticOT`, `staticOT_edist_sq_eq_wassersteinEDist_sq`), general static QOT (`generalStaticQOT`), GW-OT specialization (`generalStaticQOT_gwECost`), additive cost splitting (`generalStaticQOT_add_split`), Benamou–Brenier dynamic OT (`dynamicOT_eq_half_wassersteinEDist_sq`, `dynamicOT_eq_staticOT`), and travelling Dirac paths (`travellingDirac`, `isLeast_travellingDirac_kineticAction`, `isContinuityEquation_travellingDirac`) |
| Section 4.1 & Appendix A.1 (`thm:static dynamic equivalence`, Eqs. 5–11) | [`DynamicQOT.lean`](Papers/arxiv_2609_20008/DynamicQOT.lean) | Travelling pair curves and path action (`pathAction`, `realPathAction`), static QOT (`qotStatic`), dynamic QOT (`qotDynamic`), two-particle BB-form (`qotBB`), conditional-velocity Jensen reduction (`qotStatic_le_qotDynamic`, `qotBB_le_qotDynamic`), and $\mathrm{QOT}_S = \mathrm{QOT}_D \ge \mathrm{QOT}_{BB}$ (`qotStatic_eq_qotDynamic_and_ge_qotBB`) |
| Appendix F (`app:BB-form`, Eqs. 125–135) | [`CompatibleBB.lean`](Papers/arxiv_2609_20008/CompatibleBB.lean) | Tensor-product couplings $\Pi^2(\mu_0, \mu_1) \subsetneq \Pi(\mu_0 \otimes \mu_0, \mu_1 \otimes \mu_1)$ (`tensorTwoParticleCouplings_ssubset`), path-space QOT-compatible BB flows (`qotCompatibleBB`), and $\mathrm{QOT}_{BB} \le \mathrm{QOT}_S = \mathrm{QOT}_D \le \mathrm{QOT}_C$ (`qotBB_le_qotStatic_eq_qotDynamic_le_qotCompatibleBB`) |
| Section 4.2, Appendix A.2 & A.3 setup (`prop:SUDO path`, `prop:RK path` part 1) | [`TractableLagrangian.lean`](Papers/arxiv_2609_20008/TractableLagrangian.lean) | Barycenter / relative-displacement (C-Q) decomposition (`interactionLagrangian_eq_cqLagrangian`), unique linear-barycenter optimality (`barycenter_kinetic_eq_iff_eq_travellingDirac`, `eq_travellingDirac_of_eulerLagrange_barycenter`), angular-momentum conservation and planar confinement (`mem_span_endpoints_of_not_parallel`, `mem_span_endpoints_of_radialPotential_not_parallel`), velocity convexity of $\lvert\frac{\mathrm{d}}{\mathrm{d}t}\phi(q_t)\rvert^2$, and closed-form polar action (`rkAnalyticPathAction`) |
| Section 4.2 & Appendix A.3 (`prop:RK path` lower bound) | [`RKLagrangianLowerBound.lean`](Papers/arxiv_2609_20008/RKLagrangianLowerBound.lean) | Radial-speed interaction (`radialSpeedSq`, `rkLagrangian`, `ennrealRKLagrangian`), velocity convexity and coercivity (`isVelocityConvexLagrangian_ennrealRKLagrangian`, `isVelocityCoerciveLagrangian_ennrealRKLagrangian`), and unconditional lower bound (`rkAnalyticPathAction_le_realPairCurveAction`, `ofReal_rkAnalyticPathAction_le_pathAction`) |
| Section 4.2 & Appendix A.3 (`prop:RK path` attainment) | [`RKPathOptimality.lean`](Papers/arxiv_2609_20008/RKPathOptimality.lean) | Slit-plane regularity of the analytic polar curve, jointly measurable optimal travelling pair family in dimension $\ge 2$ (`isTravellingPairFamily_rkOptimalPair`), exact path action evaluation (`realPathAction_rkLagrangian`, `pathAction_ennrealRKLagrangian`), and Theorem 4.1 instantiation (`qotStatic_eq_qotDynamic_and_ge_qotBB_ennrealRKLagrangian`) |
| Section 4.2 (`thm:GW-OT`, `eq:modality separation`), Appendices A.4, B.3, D.1.1, D.1.3 & D.3 | [`GWLimitAndModalitySeparation.lean`](Papers/arxiv_2609_20008/GWLimitAndModalitySeparation.lean) | $\lambda = 0$ reduction to standard OT (`qotStatic_ennrealRKLagrangian_zero`, `realQOTStatic_rkLagrangian_zero`), quantitative $\mathcal{O}(\lambda^{-1})$ bounds and $\lambda \to +\infty$ limit to GW-OT (`tendsto_inv_mul_realQOTStatic_rkLagrangian`, `tendsto_inv_mul_qotStatic_ennrealRKLagrangian_gwEDist`), modality separation and spatial–gene Lagrangian (`pathAction_separableLagrangian`, `qotStatic_eq_qotDynamic_and_ge_qotBB_ennrealSpatialGene`), FGW-OT pure-rotation separation (`gwCost_rotation_zero_lt_rkAnalyticPathAction`, `rotationWitness_spec`), and OT-CFM reduction (`otCFM_minimizer_eq_displacementMarginalVelocity`, `otCFM_attains_dynamicOT_of_isOptimalCoupling`) |
| Appendices D.1.2 & D.1.4 | [`PureRadialGWAndOneDim.lean`](Papers/arxiv_2609_20008/PureRadialGWAndOneDim.lean) | Pure-distortion standard GW-OT in dimension $d \ge 2$ and rotational non-uniqueness (`qotStatic_ennrealPureRadialLagrangian_eq_gromovWassersteinEDist`, `pureRadialLagrangian_rotation_nonunique`), and 1D GW-OT and radial-kinetic reductions (`realPathAction_radialSpeedSq_real`, `oneDim_radialSpeed_eq_gwCost_iff`, `realPathAction_rkLagrangian_real`, `rkAnalyticPathAction_lt_realPathAction_rkLagrangian_real`) |
| Appendix D.2 & D.2.1 (`app:IGW-OT`) | [`IGWAndOneDimReductions.lean`](Papers/arxiv_2609_20008/IGWAndOneDimReductions.lean) | IGW-OT velocity convexity and dimension-$\ge 2$ equivalence (`qotStatic_ennrealIGWLagrangian_eq_igwStaticQOT`), universal $C^1$ boundary-delay splice (`igwSpliceSigma`), exact 1D IGW-OT formula and attainment characterization (`realPathAction_igwLagrangian_real`, `igw_1d_attained_iff`), and polarization identities (`polarization_diff_sq_sqrt_two`, `polarization_diff_sq_half`) |
| Section 5.1 & Appendices A.5–A.6 (`thm:pair marginalization`, `thm:particle marginalization`) | [`MarginalizationAndMeanField.lean`](Papers/arxiv_2609_20008/MarginalizationAndMeanField.lean) | Two-particle marginalization (`isContinuityEquation_pairMarginalFlow`, `pairMarginalFlow_zero_of_prod_coupling`, `pairMarginalFlow_one_of_prod_coupling`), single-particle marginalization (`isContinuityEquation_particleMarginalFlow`, `particleMarginalFlow_zero_of_fst_isCoupling`, `particleMarginalFlow_one_of_fst_isCoupling`) |
| Section 5.1 & Appendix A.7 (`prop:error bound`) | [`MeanFieldErrorBound.lean`](Papers/arxiv_2609_20008/MeanFieldErrorBound.lean) | Mean-field $\mathcal{W}_1$ error bound $\mathcal{W}_1(\rho_t, \hat{\rho}_t) \le \frac{e^{3Lt} - 1}{3} M$ (`meanField_w1_error_bound_explicit_of_flows`, `meanField_w1_error_bound`) and concrete two-point intended-domain instantiation (`meanField_w1_error_bound_twoPoint_witness`) |
| Section 5.2 & Appendix A.8 (`thm:solve dynamic QOT`) | [`FlowMatching.lean`](Papers/arxiv_2609_20008/FlowMatching.lean) | Hilbert-space conditional regression variance decomposition (`integral_cfm_eq_marginal_add_const_of_condExp`), two-particle CFM loss (`pairCFMLoss_eq_pairMarginalLoss_add_const_of_pairMarginalVelocity`), and dynamic QOT flow generation (`solve_dynamic_qot_of_pairCFM_minimizer`) |
| Section 5.2, Appendix A.9 (`thm:particle loss`) & Appendix B.7 (`app:GW-CFM`) | [`ParticleFlowMatching.lean`](Papers/arxiv_2609_20008/ParticleFlowMatching.lean) | Single-particle CFM loss, Fréchet derivative and gradient equivalence (`fderiv_particleCFMLoss_eq_fderiv_particleMarginalLoss_of_particleMarginalVelocity`, `gradient_particleCFMLoss_eq_gradient_particleMarginalLoss_of_particleMarginalVelocity`), symmetric two-particle affine combinations (`particleCFMLoss_convex_combo_eq`), and GW-CFM / FGW-CFM displacement baseline (`isMinOn_displacementCFMLoss`) |
| Section 5.2, Appendix A.10 (`thm:bf loss`) & Appendix E (`velocity decomposition gauges`) | [`VelocityDecomposition.lean`](Papers/arxiv_2609_20008/VelocityDecomposition.lean) | Interaction velocity regression (`isMinOn_interactionCFMLoss_of_condExp`, `isMinOn_interactionCFMLoss_of_condDistrib`), self-driven losses (`selfDrivenMarginalLoss_eq_pair_integral`), and necessary and sufficient conditional mean-independence criterion (`pairMarginalVelocity₁_eq_selfDriven_add_interaction_iff`, `pairMarginalVelocity₁_eq_selfDriven_add_interaction_iff_spacetimeMap`, `pairMarginalVelocity₁_eq_stateOnly_add_interaction`) |
| Appendix B.8 (`app:static QOT solver`) | [`DiscreteSolver.lean`](Papers/arxiv_2609_20008/DiscreteSolver.lean) | Discrete static QOT objective and Fréchet derivative (`hasFDerivAt_discreteQOTObjective`), Frank–Wolfe step feasibility (`isEmpiricalCoupling_frankWolfeStep`), unbiased Monte Carlo gradient estimator (`sum_prod_mul_mcGradEstimator_eq_discreteQOTGrad`), bidirectional sparse KNN graph (`card_bidirectionalKNNEdges_le`), infeasibility witness (`not_exists_isSparseEmpiricalCoupling_infeasibleKNNEdges`), greedy repair (`isSparseEmpiricalCoupling_greedyRepairedCoupling`), and masked Sinkhorn updates |
| Appendices B.4 & B.6 (`app:toy details`, `app:Evaluation metrics`) | [`EvaluationMetrics.lean`](Papers/arxiv_2609_20008/EvaluationMetrics.lean) | Marginal and scale-invariant fused Wasserstein metrics (`fusedSquaredCost_scale_invariant`, `fusedEuclideanW2EDist_scale_invariant`), spatially coupled expression MSE and gluing existence (`scEMSE_spatialOptimal_marginal`, `exists_isSpatialOptimalCoupling`), and synthetic 2D rigid-rotation dynamics and distortion bounds (`pairDistortion_syntheticRotationTrajectory`, `pairDistortion_le_of_pointwise_err`) |

## Formalization Notes

### Statement Notes (`arXiv:2609.20008v2`)

This section documents two localized mathematical statement discrepancies identified while formalizing
Appendix D.2.1 (*IGW-OT — The 1D case*) of Junda Ying, Zhiwei Zeng, Peijie Zhou, and Lei Zhang,
*Dynamic Generalized Gromov-Wasserstein Optimal Transport* (`arXiv:2609.20008v2`,
`preprint_version.tex`), together with their compiling Lean 4
counterexamples and repaired theorems in
[`IGWAndOneDimReductions.lean`](Papers/arxiv_2609_20008/IGWAndOneDimReductions.lean).

---

### 1. Attainment Criterion for 1D Inner-Product GW-OT (`preprint_version.tex`, line 1653, `arXiv:2609.20008v2`)

- **Compiled source location**: Appendix D.2.1 (*The 1D case*), `preprint_version.tex` lines
  1644–1653 (`arXiv:2609.20008v2`), immediately following Equation (114):
  > *"When $d=1$, consider $\mathcal{L}=\Big(\frac{\mathrm{d}}{\mathrm{d}t}(x_ty_t)\Big)^2$, by
  > direct calculation, one can easily check that the corresponding static cost is
  > $\mathcal{A}(x_0,x_1,y_0,y_1) = (|x_0y_0|+|x_1y_1|)^2$ if $x_0x_1<0, y_0y_1<0$, and
  > $(x_1y_1-x_0y_0)^2$ otherwise. The infimum is attained when $x_0y_0x_1y_1\neq 0$ or
  > $x_0y_0=x_1y_1=0$, but may not be attainable when $x_0y_0=0, x_1y_1\neq 0$ or
  > $x_0y_0\neq 0, x_1y_1=0$."*
- **Discrepancy**: The piecewise infimum formula (Equation (114)) holds verbatim (proved in
  `Papers.arxiv_2609_20008.realPathAction_igwLagrangian_real`), and non-attainment when only one
  of $x_0 y_0, x_1 y_1$ vanishes also holds when the other coordinate changes sign or starts from
  $(0, 0)$. However, in the opposite-sign regime $x_0 x_1 < 0$ and $y_0 y_1 < 0$ — where
  $x_0 y_0 x_1 y_1 = (x_0 x_1)(y_0 y_1) > 0 \neq 0$ — the infimum $(|x_0 y_0| + |x_1 y_1|)^2$ is
  **never** attained by any $C^1$ travelling pair $(x_t, y_t)$. By the intermediate value theorem,
  both $x$ and $y$ vanish on $[0, 1]$, so $Z = \{t \in [0, 1] \mid x_t y_t = 0\}$ is nonempty with
  $0 < t_1 = \inf Z \le \sup Z = t_2 < 1$. Achieving equality in
  $\int_0^{t_1} ((x_t y_t)')^2\,\mathrm{d}t + \int_{t_2}^1 ((x_t y_t)')^2\,\mathrm{d}t \ge
  \frac{|x_0 y_0|^2}{t_1} + \frac{|x_1 y_1|^2}{1 - t_2} \ge (|x_0 y_0| + |x_1 y_1|)^2$
  requires $t_1 + (1 - t_2) = 1$, hence $t_1 = t_2$. That forces $x(t_1) = y(t_1) = 0$ at the same
  instant $t_1$, so $(x y)'(t_1) = x'(t_1) y(t_1) + x(t_1) y'(t_1) = 0$ by the product rule,
  contradicting constant nonzero slope $|(x y)'| \equiv |x_0 y_0| / t_1 > 0$ on $[0, t_1]$.
  Conversely, when $x_0 y_0 = 0$ and $x_1 y_1 \neq 0$ with $x_0 x_1 > 0$ (i.e. $y_0 = 0$ while
  $x_0, x_1$ share the same nonzero sign), the infimum *is* attained via $x_t = (1 - t)x_0 + t x_1
  \neq 0$ and $y_t = t x_1 y_1 / x_t$.
- **Compiling counterexample**: `Papers.arxiv_2609_20008.igw_1d_counterexample_opp_signs` (and
  general opposite-sign strict inequality `Papers.arxiv_2609_20008.igw_1d_strict_gt_of_opp_signs`)
  in [`IGWAndOneDimReductions.lean`](Papers/arxiv_2609_20008/IGWAndOneDimReductions.lean) at $(x_0, x_1, y_0, y_1) =
  (1, -1, -1, 1)$ (the very reflection configuration discussed at line 1642 of the source):
  $x_0 y_0 x_1 y_1 = 1 \neq 0$ and `realPathAction igwLagrangian (1, -1) (-1, 1) = 4`, yet
  `4 < realPairCurveAction igwLagrangian x y` for every $C^1$ travelling pair curve $(x, y)$.
- **Sharp repaired statement**: `Papers.arxiv_2609_20008.igw_1d_attained_iff` proves that on
  $E = \mathbb{R}$, the 1D IGW-OT infimum `igw1DCost x₀ x₁ y₀ y₁` is attained by a $C^1$
  travelling pair curve if and only if
  $$(x_0 y_0 = 0 \wedge x_1 y_1 = 0) \;\lor\; x_0 x_1 > 0 \;\lor\; y_0 y_1 > 0.$$

---

### 2. Polarization Normalization Factor in Appendix D.2.1 (`preprint_version.tex`, line 1639, `arXiv:2609.20008v2`)

- **Compiled source location**: Appendix D.2.1 (*The 1D case*), `preprint_version.tex` lines
  1639–1640 (`arXiv:2609.20008v2`):
  > *"Let $\bm{p}_t=\frac{\bm{x}_t+\bm{y}_t}{\sqrt{2}},
  > \bm{q}_t=\frac{\bm{x}_t-\bm{y}_t}{\sqrt{2}}$, we have
  > $\langle\bm{x}_t,\bm{y}_t\rangle=\Vert\bm{p}_t\Vert^2-\Vert\bm{q}_t\Vert^2$."*
- **Discrepancy**: With $\bm{p}_t = (\bm{x}_t + \bm{y}_t)/\sqrt{2}$ and $\bm{q}_t =
  (\bm{x}_t - \bm{y}_t)/\sqrt{2}$, expanding squared norms gives
  $\|\bm{p}_t\|^2 - \|\bm{q}_t\|^2 = \frac{1}{2}(\|\bm{x}_t + \bm{y}_t\|^2 -
  \|\bm{x}_t - \bm{y}_t\|^2) = 2\langle \bm{x}_t, \bm{y}_t\rangle$ rather than
  $\langle \bm{x}_t, \bm{y}_t\rangle$ (a factor-of-$2$ slip in the denominator: $\frac{1}{2}$ vs.
  $\frac{1}{\sqrt{2}}$). Note that the subsequent linearity deduction in line 1640 remains valid
  after dividing both sides by $2$, or equivalently after defining
  $\bm{p}_t = \frac{\bm{x}_t + \bm{y}_t}{2}$ and $\bm{q}_t = \frac{\bm{x}_t - \bm{y}_t}{2}$.
- **Compiling counterexample**: `Papers.arxiv_2609_20008.igw_polarization_counterexample` in
  [`IGWAndOneDimReductions.lean`](Papers/arxiv_2609_20008/IGWAndOneDimReductions.lean) evaluates $x = 1, y = 1 \in
  \mathbb{R}$, where $\|(x + y)/\sqrt{2}\|^2 - \|(x - y)/\sqrt{2}\|^2 = 2 \neq 1 = \langle x, y\rangle$.
- **Sharp repaired statements**: `Papers.arxiv_2609_20008.polarization_diff_sq_sqrt_two` proves
  $\|(x + y)/\sqrt{2}\|^2 - \|(x - y)/\sqrt{2}\|^2 = 2\langle x, y\rangle$, and
  `Papers.arxiv_2609_20008.polarization_diff_sq_half` proves
  $\|(x + y)/2\|^2 - \|(x - y)/2\|^2 = \langle x, y\rangle$ in every real inner product space $E$.
