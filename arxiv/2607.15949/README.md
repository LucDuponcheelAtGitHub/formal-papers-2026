# Gaussian Behaviors and Stochastic Data-Driven Control (`arXiv:2607.15949v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, propositions, lemmas, and theorems in
*Gaussian behaviors and stochastic data-driven control* (`arXiv:2607.15949v1`), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The following two statement discrepancies were identified while formalizing
`main.tex` (`arXiv:2607.15949v1`):

### 1. Numerator Degrees of Freedom in Lemma 1 (`main.tex:566`)

- **Compiled statement**: In Section 4.2 (`main.tex`, lines 557–567), for
  $w_{\mathrm{free}} \in \mathbb{R}^d$ and $w_{\mathrm{dep}} \in \mathbb{R}^{q L - d}$ estimated
  from $D$ trajectories, the confidence ellipsoid radius is stated as
  $$
    r(\varepsilon) := \frac{D \cdot (q L - d)}{D - q L + 1} F_{d,\, D - q L + 1}(1 - \varepsilon),
  $$
  where the numerator degrees of freedom of the inverse Fisher--Snedecor quantile are written as $d$
  (the dimension of the conditioning variables $w_{\mathrm{free}}$) rather than $q L - d$ (the
  dimension of the predicted response variables $w_{\mathrm{dep}}$).
- **Discrepancy and counterexample**: By Hotelling's $T^2$ calibration for multivariate linear
  regression with $d$ predictors, $p = q L - d$ responses, and $D$ observations, the quadratic form
  $(w_{\mathrm{dep}} - \widehat{M} w_{\mathrm{free}})^\top \widehat{\Sigma}_{\mathrm{pred}}^{-1}
  (w_{\mathrm{dep}} - \widehat{M} w_{\mathrm{free}}) / \bigl(1 + w_{\mathrm{free}}^\top
  (W^{\mathrm{free}} (W^{\mathrm{free}})^\top)^{-1} w_{\mathrm{free}}\bigr)$
  is distributed as $\frac{D (q L - d)}{D - q L + 1} F_{q L - d,\, D - q L + 1}$. When
  $d \neq q L - d$, substituting $F_{d,\, D - q L + 1}^{-1}(1 - \varepsilon)$ fails to achieve
  coverage $1 - \varepsilon$. Specifically, for $d = 1$, $q L - d = 2$, $D = 4$, and
  $\varepsilon = 1/4$, one has $F_{1, 2}^{-1}(3/4) = 18/7 < 3 = F_{2, 2}^{-1}(3/4)$, yielding
  exact coverage $F_{2, 2}(18/7) = 18/25 = 0.72 < 0.75 = 1 - \varepsilon$ (formalized in
  `ProbabilityTheory.exists_fin2_hotellingT2_naiveF_undercoverage_witness` in
  `PaperLib/Statistics/Multivariate/MultivariateRegressionJoint.lean` and
  `Papers.arxiv_2607_15949.exists_confidenceEllipsoid_naiveF_undercoverage_witness` in
  `Papers/arxiv_2607_15949/SystemIdentification.lean`).
- **Formalization**: Replacing $F_{d,\, D - q L + 1}^{-1}(1 - \varepsilon)$ with
  $F_{q L - d,\, D - q L + 1}^{-1}(1 - \varepsilon)$ in `confidenceEllipsoidRadius` restores exact
  coverage $1 - \varepsilon$ under both joint random-design Gaussian sampling
  (`measureReal_confidenceEllipsoid_joint_eq`) and fixed-design sampling
  (`measureReal_confidenceEllipsoid_fixed_eq`).

### 2. Regularization Multiplier in Theorem 3 (`main.tex:951`)

- **Compiled statement**: In Section 6.2 (`main.tex`, lines 950–952), Theorem 3 states that if
  $(u_{\mathrm{f}}^\star, y_{\mathrm{f}}^\star, g^\star)$ is a minimizer of the regularized DeePC
  problem with $\mathcal{Y} = \mathbb{R}^{p T_{\mathrm{i}}}$ and projection
  regularizer $h(g) = \|(I - W_{\mathrm{pu}}^\dagger W_{\mathrm{pu}}) g\|_2^2$, then
  $(u_{\mathrm{f}}^\star, y_{\mathrm{f}}^\star)$ is a minimizer of the relaxed optimistic problem
  with $\lambda = \lambda_g \frac{2}{D}$. (In addition, the ambient space of
  the future output constraint set $\mathcal{Y}$ is $\mathbb{R}^{p T_{\mathrm{f}}}$ rather than
  $\mathbb{R}^{p T_{\mathrm{i}}}$.)
- **Discrepancy and counterexample**: Because $\widehat{\Sigma}_{\mathrm{pred}} = \frac{1}{D}
  Y_{\mathrm{f}} (I - W_{\mathrm{pu}}^\dagger W_{\mathrm{pu}}) Y_{\mathrm{f}}^\top$ and neither
  `h(g)` (`main.tex:274`) nor the relaxed optimistic objective (`main.tex:944`) carries a $1/2$ factor,
  minimizing $\lambda_g h(g)$ over $g$ subject to $W_{\mathrm{pu}} g = [w_{\mathrm{ini}}^\top \
  u_{\mathrm{f}}^\top]^\top$ and $Y_{\mathrm{f}} g = y_{\mathrm{f}}$ equals
  $\frac{\lambda_g}{D} \|y_{\mathrm{f}} - \widehat{M} [w_{\mathrm{ini}}^\top \
  u_{\mathrm{f}}^\top]^\top\|_{\widehat{\Sigma}_{\mathrm{pred}}^{-1}}^2$. Using
  $\lambda = \lambda_g \frac{2}{D}$ doubles the penalty weight. For example, taking $m = 1$,
  $p = 1$, $T_{\mathrm{ini}} = 0$, $T_{\mathrm{f}} = 1$, $D = 2$, $W = I_2$, $\lambda_g = 1$,
  $\alpha = 1$, $R = 1$, $Q = 1$, $u_{\mathrm{ref}} = 0$, $y_{\mathrm{ref}} = 1$, and
  $\mathcal{U} = \mathcal{Y} = \mathbb{R}$, the unique DeePC minimizer has
  $(u_{\mathrm{f}}^\star, y_{\mathrm{f}}^\star) = (0, 1/2)$, whereas the optimistic problem with
  $\lambda = \lambda_g (2/D) = 1$ attains strictly smaller objective at $(0, 1/3)$
  ($-1/3 < -1/4$), formalized in `Papers.arxiv_2607_15949.counterexample_deepc_eqv_two_div_D`
  in `Papers/arxiv_2607_15949/UncertainControl.lean`.
- **Formalization**: With $\lambda = \lambda_g / D$, $\mathcal{Y} = \mathbb{R}^{p T_{\mathrm{f}}}$,
  full row rank of $W_{\mathrm{pu}}$, and $\widehat{\Sigma}_{\mathrm{pred}} \succ 0$,
  $(u_{\mathrm{f}}^\star, y_{\mathrm{f}}^\star)$ extends to a DeePC minimizer if and only if
  $(u_{\mathrm{f}}^\star, y_{\mathrm{f}}^\star)$ minimizes the relaxed optimistic problem with
  $\lambda = \lambda_g / D$ (`isDeePCMinimizer_univ_iff_isOptimisticMinimizer`).

## Source & Attribution

- **Title**: *Gaussian behaviors and stochastic data-driven control*
- **Author(s)**: András Sasfi, Alberto Padoan, Ivan Markovsky, Florian Dörfler
- **Copyright**: Copyright © 2026 András Sasfi, Alberto Padoan, Ivan Markovsky, Florian Dörfler (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.15949 (`arXiv:2607.15949v1`); arXiv eess.SY (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized content**: All definitions, structural assumptions, propositions, lemmas, theorems,
  and analytical remarks in Sections 2–6 and the analytical objective formulas in Section 7 of
  `main.tex` (`arXiv:2607.15949v1`) are formalized under standard
  Lean axioms, together with supporting multivariate statistical foundations (`HotellingT2`,
  `MultivariateRegression`, and `MultivariateRegressionJoint` in `PaperLib.Statistics.Multivariate`).
- **Numerical case studies**: The Python/CVXPY/MOSEK Monte Carlo experiments in Section 7
  (double spring-mass-damper and HVAC thermal building simulations) are empirical numerical
  illustrations rather than mathematical theorems; their underlying analytical formulas
  (such as the MSM-SMPC objective and random-walk forecast error covariance) are formalized, while
  the numerical solver runs themselves are outside scope.
- **Formalization notes**: Two minor statement discrepancies in `arXiv:2607.15949v1` (Lemma 1's
  numerator degrees of freedom and Theorem 3's regularization scaling factor) are documented with
  compiling counterexamples and adjusted formulations in `## Formalization Notes`.

## Module Map

- `Papers/arxiv_2607_15949.lean`: Root umbrella module importing all paper components.
- `Papers/arxiv_2607_15949/Preliminaries.lean` (Subsections 2.1–2.2):
  - `weightedSqNorm`, `weightedNorm`: weighted quadratic semi-norms $\|x\|_P^2 = x^\top P x$,
    `CFC.sqrt` factorizations, convexity/strict convexity, inverse identities, Cauchy--Schwarz,
    and $\mathrm{tr}(Q K S K^\top)$ convexity.
  - `StochasticStateSpace`, `outputSeq_eq_observability_add_toeplitz`: discrete-time stochastic
    LTI state-space rollout $y = \mathcal{O}_L x_0 + \mathcal{T}_L^{\mathrm{u}} u + \mathcal{T}_L^\xi \xi + \eta$.
- `Papers/arxiv_2607_15949/BehavioralControlPrelims.lean` (Subsections 2.3–2.4):
  - `DeterministicBehavior`, `IsShiftInvariantBehavior`, `HasDataMatrixRepr`,
    `stateSpaceDeterministicBehavior`: deterministic finite-horizon LTI behaviors and shift-invariance.
  - `trajectorySplitEquiv`, `subspacePredictor`, `IsSPCFeasible`, `IsSPCMinimizer`,
    `IsDeePCFeasible`, `deepcProjReg`, `IsDeePCMinimizer`,
    `isSPCFeasible_iff_exists_isDeePCFeasible_of_mulVec_injective`: SPC, DeePC, and their rank equivalence.
- `Papers/arxiv_2607_15949/GaussianBehaviors.lean` (Section 3):
  - `GaussianBehavior`, `HasGaussianDecomposition`, `HasPointwiseGaussianDecomposition`,
    `IsAdmissibleTrajectoryLaw` (Definition 1).
  - `stateSpaceGaussianBehavior`, `finrank_stateSpaceBehavior_of_injective`,
    `hasGaussianDecomposition_stateSpace`, `hasGaussianDecomposition_stateSpace_of_step` (Subsection 3.2).
  - `zeroCovGaussianBehavior`, `kernelConditionalCov`, `kernel_equivalence_measure` (Subsection 3.3, Proposition 1).
- `Papers/arxiv_2607_15949/SystemIdentification.lean` (Section 4):
  - `IsEndogenousGaussianSample`, `hasLaw_trajectory_add_exogenous` (Assumption 1).
  - `condPredMatrix`, `condPredCov`, `empPredMatrix`, `empPredCov`,
    `condPredMatrix_sampleJointCov_eq_empPredMatrix`, `condPredCov_sampleJointCov_eq_empPredCov`,
    `inducedPredGaussianBehavior`, `empPredMatrix_subspacePredictor` (Subsection 4.1, Assumption 2, Proposition 2, Remark 1).
  - `confidenceEllipsoidRadius`, `measureReal_confidenceEllipsoid_joint_eq`,
    `measureReal_confidenceEllipsoid_fixed_eq`, `tendsto_weightedSqNorm_inv_smul_atTop` (Subsection 4.2, Lemma 1).
  - `embedForecastNoise`, `forecastAugmentedGaussianBehavior`, `hasGaussianDecomposition_proxyTrajectory`,
    `hasLaw_cumulativeForecastError` (Subsection 4.3 and Subsection 7.2).
- `Papers/arxiv_2607_15949/AleatoricControl.lean` (Section 5):
  - `normalChanceFactor`, `chanceConstraint_gaussianReal_iff`,
    `chanceConstraint_inner_multivariateGaussian_iff`, `cvarChanceFactor`,
    `normalChanceFactor_le_cvarChanceFactor` (Subsection 5.1, Lemma 2, Remark 3).
  - `integral_weightedSqNorm_multivariateGaussian`, `isFeedforwardCCMinimizer_iff_detQP`,
    `isFeedforwardCCMinimizer_half_iff_isSPCMinimizer` (feedforward chance-constrained MPC and SPC recovery).
  - `IsCausalFeedbackGain`, `causalFeedbackSubmodule`, `ufPolicy`, `yfPolicy`,
    `isAffineFeedbackCCMinimizer_iff_isConvexReformMinimizer`,
    `convexOn_affineFeedbackReformObjective`, `convex_affineFeedbackReformFeasible` (Subsection 5.2, Theorem 1).
- `Papers/arxiv_2607_15949/UncertainControl.lean` (Section 6 & Subsection 7.1):
  - `uncertaintyEllipsoid`, `convex_uncertaintyEllipsoid`.
  - `robustSurrogateCost`, `predictiveControlCost_le_robustSurrogateCost`,
    `strictConvexOn_robustSurrogateCost`, `convexOn_robustSurrogateCost_lambda`,
    `measureReal_predictiveControlCost_le_of_ellipsoid_bound` (Subsection 6.1, Theorem 2, Remark 4).
  - `optimisticObjective`, `deepcMinNormGenerator`, `isDeePCMinimizer_univ_iff_isOptimisticMinimizer`,
    `counterexample_deepc_eqv_two_div_D` (Subsection 6.2, Theorem 3).
  - `msmSmpcObjective`, `convexOn_msmSmpcObjective` (Subsection 7.1).
