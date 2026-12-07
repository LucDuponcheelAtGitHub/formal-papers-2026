# Wasserstein Robust Performative Prediction via Lagrangian Relaxation (`arXiv:2602.06730v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Siyi Wang, Zifan Wang, and Karl H. Johansson, *Wasserstein Robust
Performative Prediction via Lagrangian Relaxation* (`arXiv:2602.06730v2`, submitted `2026-07-01`,
updated `2026-07-02`).

## Source & Attribution

- **Title**: *Wasserstein Robust Performative Prediction via Lagrangian Relaxation*
- **Authors**: Siyi Wang, Zifan Wang, and Karl H. Johansson (Department of Decision and Control
  Systems, School of Electrical Engineering and Computer Science, KTH Royal Institute of
  Technology, Stockholm, Sweden)
- **Source**: https://arxiv.org/abs/2602.06730 (`arXiv:2602.06730v2`, submitted `2026-07-01`,
  updated `2026-07-02`; compiled LaTeX source
  `main.tex`
  with included files `1Intro.tex`, `2prelim.tex`, `3algorithm.tex`, `3analysis.tex`,
  `4simulation.tex`, `5conclusion.tex`, and `6appendix.tex`)
- **Copyright / Public-Domain Dedication**: Dedicated to the public domain by the authors under the
  Creative Commons CC0 1.0 Universal Public Domain Dedication; no separate copyright reservation
  notice appears in the compiled LaTeX source.
- **Source Paper License**: Creative Commons CC0 1.0 Universal Public Domain Dedication (`CC0 1.0`),
  https://creativecommons.org/publicdomain/zero/1.0/ (full legal code:
  https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Pursuant to Section 4(b) of the CC0 1.0 Universal legal code, the
  original work is provided "as-is", without warranties or representations of any kind.
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2602_06730/`,
  [`Papers/arxiv_2602_06730.lean`](Papers/arxiv_2602_06730/), and [`README.md`](README.md)
  constitute an AI-generated formalization adapted and translated into Lean 4 from the
  `arXiv:2602.06730v2` source manuscript. No endorsement by, or affiliation with, the original
  authors or their institutions is implied.

## Scope

- **Mathematical scope**: Formalizes all formalizable definitions, assumptions, lemmas, and theorems
  in Sections II, III, IV, and the Appendix (`2prelim.tex`, `3algorithm.tex`, `3analysis.tex`,
  `6appendix.tex`) strictly inside `namespace Papers.arxiv_2602_06730`, building on reusable
  Hilbert-space convex projection, Danskin minimax envelope, and `1`-Wasserstein performative
  prediction infrastructure (`PaperLib.Analysis.Convex.StrongQuasiconvexProjection`,
  `PaperLib.Optimization.Minimax.DanskinEnvelope`,
  `PaperLib.Optimization.Performative.Sensitivity`, and
  `PaperLib.Optimization.Performative.Stability`).
- **Empirical simulation scope (Section V, `4simulation.tex`)**: Section V reports numerical
  experiments on the external *Give Me Some Credit* Kaggle dataset. While empirical dataset plots
  are outside formal theorem scope, the analytical ingredients of Section V — multi-dimensional
  strategic feature manipulation $\xi \mapsto b - \varepsilon \theta$ and the non-constant
  decision-dependent quadratic penalty $\lambda(\theta) = 30 + 0.1\|\theta\|^2$ — are instantiated
  on `EuclideanSpace ℝ (Fin 2)` in [`Suboptimality.lean`](Papers/arxiv_2602_06730/Suboptimality.lean)
  (`Papers.arxiv_2602_06730.exists_quadratic_penalty_performative_witness`), confirming that the
  hypotheses of Theorems 1, 2, and 3 are jointly consistent with $\varepsilon > 0$, $L_\lambda > 0$,
  $H_\lambda > 0$, $\mu > 0$, and non-constant $\hat{\mathbb{P}}(\theta)$ and $\lambda(\theta)$.
- **Hypothesis sharpness**: [`Sharpness.lean`](Papers/arxiv_2602_06730/Sharpness.lean) provides constructive witnesses on
  canonical Euclidean and Borel probability-measure carriers demonstrating that none of the key
  regularity or step-size assumptions (loss strong convexity in Assumption 2, the RRM inner-drift
  coupling term in Theorem 1, strict penalty/surrogate concavity positivity in Assumptions 4–5, and
  the strict upper step-size bound in Theorem 2) can be dropped or weakened to equality.

## Section-to-Module Mapping

| Manuscript Section / Label | Module | Key Declarations (`Papers.arxiv_2602_06730.*`) |
| :--- | :--- | :--- |
| §II-A Performative prediction (`2prelim.tex:4-9`) | [`Defs.lean`](Papers/arxiv_2602_06730/Defs.lean) | `performativeRisk`, `IsPerformativeOptimal`, `IsPerformativeStable`, `exists_performativeStable_not_optimal_and_optimal_not_stable` |
| §II-B–C DRO & DR performative prediction (`eq:amb set`, `eq:primal DRO`, `eq:performative opt`), & §III Lagrangian surrogates (`eq:Lagrangian`, `eq:trans cost`, `eq:robust surrogate`, `eq:p optimum`, `eq:p stable point`) | [`Defs.lean`](Papers/arxiv_2602_06730/Defs.lean) | `supportedProbMeasures`, `sqDistCost`, `realTransportCost`, `ambiguityBall`, `primalDroRisk`, `IsPrimalDroOptimal`, `IsPrimalDroStable`, `lagrangianDroObj`, `robustSurrogate`, `worstCaseSurrogate`, `advPerturbation`, `decoupledRisk`, `IsRobustPerformativeOptimum`, `IsRobustPerformativeStable` |
| §II-C Primal DRO non-coincidence (`2prelim.tex:121`), §III Lemma 1 (`lemma:DRO`), & §III Lemma 2 (`lemma:wasserstein`) | [`Duality.lean`](Papers/arxiv_2602_06730/Duality.lean) | `exists_primalDroStable_not_optimal_and_optimal_not_stable`, `realTransportCost_sqDistCost_eq_sq_wassersteinEDist_two`, `primalDroRisk_sqDistCost_le_add_lagrangianDroObj`, `lagrangianDroObj_eq_integral_sup_flipped`, `lagrangianDroObj_eq_decoupledRisk`, `lagrangianDroObj_sqDistCost_eq_decoupledRisk`, `isMinOn_lagrangianDroObj_iff_isRobustPerformativeOptimum`, `isMinOn_lagrangianDroObj_sqDistCost_iff_isRobustPerformativeOptimum`, `counterexample_lemma_dro_asymmetric_cost`, `toReal_wassersteinEDist_one_eq_inv_mul_sSup_of_supported` |
| §III Assumptions 1–5, convex projection, approximate selectors, and rate constants (`assumption:distribution sensitivity`–`assumption:concave`, `eq:maximizer z`) | [`Defs.lean`](Papers/arxiv_2602_06730/Defs.lean) | `projOn`, `norm_projOn_sub_projOn_le`, `projOn_sub_smul_eq_self_iff`, `IsLossSmoothOn`, `IsLossConcaveOn`, `IsSurrogateConcaveOn`, `IsPenaltyRegularOn`, `IsApproxAdvSelector`, `phiLipThetaTheta`–`rgdErrorBound` (with `Performative.IsEpsilonSensitive` from `PaperLib.Optimization.Performative.Sensitivity`) |
| §III Surrogate concavity sufficiency, Lemma 3 (`lemma:phi Lipschitzs`), Lemma 4 (`lemma:f Lipschitz`), & §IV Lemma 5 (`lemma:L_xi_f Lipschitz`) | [`SurrogateRegularity.lean`](Papers/arxiv_2602_06730/SurrogateRegularity.lean) | `strongConcaveOn_robustSurrogate_zeta`, `isSurrogateConcaveOn_of_isLossConcaveOn`, `isSurrogateConcaveOn_of_lipschitzGrad_snd`, `strongConvexOn_robustSurrogate_theta`, `strongConvexOn_worstCaseSurrogate_theta`, `strongConvexOn_decoupledRisk_snd`, `norm_gradient_robustSurrogate_theta_sub_theta_le` (and 4 sibling bounds), `existsUnique_isMaxOn_robustSurrogate`, `hasGradientAt_worstCaseSurrogate_theta`, `norm_advPerturbation_sub_theta_le`, `norm_gradient_worstCaseSurrogate_sub_theta_le`, `norm_advPerturbation_sub_xi_le`, `norm_gradient_worstCaseSurrogate_sub_xi_le`, `hasGradientAt_decoupledRisk_snd`, `abs_worstCaseSurrogate_sub_xi_le` |
| §III-A Repeated risk minimization & Theorem 1 (`eq:Alg risk minimization`, `theo:risk minimization`) | [`RiskMinimization.lean`](Papers/arxiv_2602_06730/RiskMinimization.lean) | `rrmObj`, `inexactRrmOp`, `exactRrmOp`, `norm_exactRrmOp_sub_le`, `existsUnique_isRobustPerformativeStable`, `norm_inexactRrmOp_sub_exactRrmOp_le`, `norm_inexactRrmOp_sub_stable_le`, `norm_inexactRrmOp_iterate_sub_stable_le`, `norm_exactRrmOp_iterate_sub_stable_le`, `tendsto_exactRrmOp_iterate_stable`, `exists_strict_inexactRrmOp_witness` |
| §III-B Repeated gradient descent & Theorem 2 (`eq:gradient estimate`, `eq:repeat gradient descent`, `theo:gradient descent`) | [`GradientDescent.lean`](Papers/arxiv_2602_06730/GradientDescent.lean) | `rgdGradEst`, `inexactRgdOp`, `exactRgdOp`, `isApproxAdvSelector_advPerturbation`, `rgdRate_lt_one_iff`, `rgdRate_lt_one_of_stepsize`, `norm_inexactRgdOp_sub_exactRgdOp_le`, `norm_exactRgdOp_sub_le`, `norm_inexactRgdOp_sub_stable_le`, `existsUnique_isRobustPerformativeStable_of_rgdRate_lt_one`, `norm_inexactRgdOp_iterate_sub_stable_le`, `norm_inexactRgdOp_iterate_sub_stable_le_of_stepsize`, `norm_exactRgdOp_iterate_sub_stable_le`, `tendsto_exactRgdOp_iterate_stable`, `exists_rgd_linear_convergence_witness` |
| §IV Suboptimality guarantee, Theorem 3 (`theorem:suboptimality`, `eq:suboptimality gap`, `eq:function subopt bound`), & §V analytical witness | [`Suboptimality.lean`](Papers/arxiv_2602_06730/Suboptimality.lean) | `abs_decoupledRisk_sub_fst_le`, `continuousOn_decoupledRisk_diag`, `exists_isRobustPerformativeOptimum`, `norm_sub_le_of_isRobustPerformativeStable_of_optimum`, `decoupledRisk_sub_le_of_isRobustPerformativeStable_of_optimum`, `suboptimality_of_isRobustPerformativeStable_of_optimum`, `exists_quadratic_penalty_performative_witness` |
| Hypothesis-sharpness witnesses (`arXiv:2602.06730v2`) | [`Sharpness.lean`](Papers/arxiv_2602_06730/Sharpness.lean) | `sharpness_without_loss_strongConvexity`, `sharpness_rrmRate_coupling_term`, `sharpness_zero_penalty_boundary`, `sharpness_rgd_stepsize_boundary` |
| Root umbrella export | [`Papers/arxiv_2602_06730.lean`](Papers/arxiv_2602_06730/) | Re-exports all seven modules above |

## Formalization Notes

- **General-cost argument order in Lemma 1 (`3algorithm.tex:14-28`,
  `\label{eq:p optimum}` vs `2prelim.tex:18-20`, `arXiv:2602.06730v2`)**: In `2prelim.tex:18-20`,
  the Wasserstein transport cost $\mathrm{W}_c(\mathbb{P}, \hat{\mathbb{P}}(\theta)) =
  \inf_{\pi \in \Pi(\mathbb{P}, \hat{\mathbb{P}}(\theta))} \int c(\xi, \zeta)\, d\pi(\xi, \zeta)$
  pairs $\xi \sim \mathbb{P}$ in the first slot and $\zeta \sim \hat{\mathbb{P}}(\theta)$ in the
  second slot, and `2prelim.tex:20` requires only nonnegativity, lower semicontinuity, and
  $c(\xi, \xi) = 0$ without requiring symmetry $c(\xi, \zeta) = c(\zeta, \xi)$. However,
  `3algorithm.tex:20` defines $f(\theta, \xi) = \sup_{\zeta \in \Xi}[l(\theta, \zeta) -
  \lambda(\theta) c(\xi, \zeta)]$ with the arguments of $c$ transposed. For asymmetric costs
  satisfying all standing hypotheses of `2prelim.tex:5,20,22` and `3algorithm.tex:15`, Lemma 1
  (`lagrangianDroObj = decoupledRisk`) and its downstream optimality characterization do not hold in general, as witnessed by
  `Papers.arxiv_2602_06730.counterexample_lemma_dro_asymmetric_cost` in
  [`Duality.lean`](Papers/arxiv_2602_06730/Duality.lean) (using $c(\xi, \zeta) = |\xi - \zeta| + \frac{1}{2}(\xi - \zeta)$
  on $\Theta = \Xi = [0, 1]$ with $\hat{\mathbb{P}}(\theta) = \delta_0$). In [`Duality.lean`](Papers/arxiv_2602_06730/Duality.lean),
  we formalize both sharp resolutions: (1) for general (possibly asymmetric) costs,
  `lagrangianDroObj_eq_integral_sup_flipped` (and `_of_measurableSet`) establishes the exact
  strong-duality identity $\mathbb{E}_{\zeta \sim \hat{\mathbb{P}}(\theta)}[\sup_{\xi \in \Xi}
  (l(\theta, \xi) - \lambda(\theta) c(\xi, \zeta))]$ with the original cost argument order; and
  (2) for symmetric costs (`hc_symm : ∀ ξ ∈ Ξ, ∀ ζ ∈ Ξ, c ξ ζ = c ζ ξ`),
  `lagrangianDroObj_eq_decoupledRisk` and
  `isMinOn_lagrangianDroObj_iff_isRobustPerformativeOptimum` recover the stated form, which holds
  unconditionally for the paper's squared Euclidean cost $c(\xi, \zeta) = \|\xi - \zeta\|^2$
  (`3algorithm.tex:64-67`) in `lagrangianDroObj_sqDistCost_eq_decoupledRisk`
  and `isMinOn_lagrangianDroObj_sqDistCost_iff_isRobustPerformativeOptimum`.
