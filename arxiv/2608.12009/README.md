# Formalization of `arXiv:2608.12009`: Ada-BPSG

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the finite-dimensional normed-space algorithms, variance bounds,
convergence theorems, and optimization geometry examples from Chenhan Jin, Shengze Xu, Binghui Xie,
Kaiwen Zhou, Fan Jia, James Cheng, and Tieyong Zeng, *"Adaptive Bregman Proximal Stochastic
Gradient with a Stabilized Barzilai--Borwein Step Size"* (`arXiv:2608.12009`).

All declarations live strictly inside `namespace Papers.arxiv_2608_12009` and are verified
with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Adaptive Bregman Proximal Stochastic Gradient with a Stabilized Barzilai--Borwein Step Size*
- **Author(s)**: Chenhan Jin, Shengze Xu, Binghui Xie, Kaiwen Zhou, Fan Jia, James Cheng, Tieyong Zeng
- **Copyright**: Copyright © 2026 Chenhan Jin, Shengze Xu, Binghui Xie, Kaiwen Zhou, Fan Jia, James Cheng, Tieyong Zeng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.12009 (`arXiv:2608.12009v1`); arXiv math.OC
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

The formalization covers all compiled mathematical definitions, constructions, algorithmic rules,
intermediate lemmas, examples, remarks, variance bounds, and convergence guarantees in
`sections/01_introduction.tex`, `sections/02_algorithm.tex`, `sections/03_theory.tex`,
`sections/04_experiment.tex` (problem formulations, smoothness/Hessian identities, and regularity
analysis), and `sections/10_appendix.tex` (proofs and Algorithm 2):

- **Algorithms & Exact Equivalence**: Algorithm 1 (`alg:stc_schm`, Ada-BPSG), the Euclidean SAGA-BB
  specialization, deterministic safeguard invariants, filtration measurability, and Algorithm 2
  (`alg:impt`, $O(n)$ scalar-table method for linear-prediction losses) proved trajectory-equivalent
  to Algorithm 1.
- **Core Theory**: `1`-strongly convex Bregman kernels in finite-dimensional real normed spaces,
  smooth adaptability, the three-point proximal inequality (`lem:prox-three-point`), Assumption 1
  (`assump`, Items 1–6) and compact-$\operatorname{dom} h$ localization, sampling second-moment
  constants ($\sigma_b = 1$ in Hilbert spaces, $\sigma_b = b$ in general normed spaces), SAGA
  variance bounds (`VB` and `nonconvexVariance`), Abel-summation monotonicity remark
  (`rem:monotone`), Theorem 1 ($O(n/K)$ convex ergodic rate), Theorem 2 (restarted linear rate
  under relative quadratic growth plus Bregman and squared-norm bounds), and Theorem 3 ($O(1/K)$
  nonconvex expected squared Bregman proximal residual bound).
- **Problem Models & Non-Vacuity Witnesses**: Example `ex:entropy` on $\ell_1 / \ell_\infty$
  (non-Hilbert geometry, Pinsker `1`-strong convexity of negative entropy on the probability simplex,
  KL divergence asymmetry, closed-form softmax proximal step, and $\sigma_b \ge 4/3 > 1$ strictness),
  §4.2 simplex-constrained Poisson inverse problem with a concrete non-Euclidean joint witness for
  Theorems 1, 3, and Algorithm 2, §2.2/§4.1 regularized logistic regression Hessian and self-bounding
  properties, §4.4 sparse NMF quartic kernel strong convexity, $(tU, t^{-1}V)$ rescaling
  invariance, unbounded sublevel sets, and box-constrained compactness, plus a concrete Euclidean
  compact-$\operatorname{dom} h$ witness verifying Theorem 2.

Numerical benchmark experiments, empirical step-size diagnostics, dataset evaluations (LibSVM,
Samson hyperspectral unmixing, ORL faces), and heuristic local-cap relaxations beyond the
theoretical safeguard in §§2.2, 4.1–4.4, 5, and Appendix A.3 are empirical/numerical and lie outside
theorem-proving scope; for sparse NMF (§4.4), the relative smoothness scale $\bar L \ge 1$ of the
bilinear matrix objective with respect to the quartic kernel is only cited by the paper as falling
outside its convex-regularizer assumptions (`sections/04_experiment.tex:166`).

## Canonical Upstream Carriers Reused

- `bregmanDivergence`, `bregmanDivergence_three_point`, `bregmanDivergence_inv_two_mul_norm_sq`
  (`PaperLib.Analysis.FormalizedPaper.BregmanDivergence`)
- `Optimization.IsRelativelySmoothOn`, `Optimization.IsRelativelyWeaklyConvexOn`,
  `Optimization.quarticKernel`, `Optimization.strongConvexOn_quarticKernel`
  (`PaperLib.Optimization.FirstOrder.RelativeSmoothness`)
- `Optimization.bbStepLong`, `Optimization.bbStepShort`
  (`PaperLib.Optimization.FirstOrder.BarzilaiBorwein`)
- `Optimization.strongConvexOn_half_norm_sq`
  (`PaperLib.Optimization.FirstOrder.BregmanProximal`)
- `TauCeti.strongDualPairing`, `TauCeti.subdifferential`, `TauCeti.IsStronglyConvexWrt`,
  `TauCeti.IsSmoothWrt`, `TauCeti.IsProper`, `TauCeti.convex_setOf_ne_top`
  (`PaperLib.Optimization.Convex.{FenchelRockafellar,NormedConvexDuality}`,
  `TauCeti.Analysis.Convex.{Subdifferential,EffectiveDomain}`)
- `TauCeti.Probability.sampleWithoutReplacement` (`TauCeti.Probability.PopulationSampling.Finite`)
- `TauCeti.etvDist_sq_le_two_mul_klDiv`, `TauCeti.klDiv_eq_ofReal_sum_log_singleton`
  (`TauCeti.InformationTheory.KullbackLeibler.{Pinsker,Finite}`)
- `PiLp 1 (fun _ : Fin d ↦ ℝ)`, `Convexity.StdSimplex`, `EuclideanSpace ℝ (Fin d)`
  (`Mathlib.Analysis.Normed.Lp.PiLp`, `Mathlib.Analysis.Convex.StdSimplex`,
  `Mathlib.Analysis.InnerProductSpace.PiL2`)

## Module Map

| Module | Role |
|:--- |:--- |
| [Papers/arxiv_2608_12009.lean](Papers/arxiv_2608_12009/) | Public umbrella module re-exporting all 9 submodules |
| [Basic.lean](Papers/arxiv_2608_12009/Basic.lean) | Dual norm, Young inequalities, DGFs, smooth adaptability, Bregman prox, `lem:prox-three-point`, linearization gaps |
| [Sampling.lean](Papers/arxiv_2608_12009/Sampling.lean) | Mediant identity, stabilized BB candidate, clipping/monotone safeguard, without-replacement `batchMeasure`, filtration `condExp` |
| [Algorithm.lean](Papers/arxiv_2608_12009/Algorithm.lean) | Algorithm 1 (`adaBpsgRun`), invariants, $\mathcal{F}_k$-measurability, Euclidean SAGA-BB, Algorithm 2 (`adaBpsgScalarRun`) & equivalence |
| [Variance.lean](Papers/arxiv_2608_12009/Variance.lean) | $\sigma_b$ bounds (`1` in Hilbert, `b` general), Assumption 1 (`IsAdaBpsgCommon`/`IsAdaBpsgConvex`), compact-$\operatorname{dom} h$, `VB` & `nonconvexVariance` |
| [ConvexConvergence.lean](Papers/arxiv_2608_12009/ConvexConvergence.lean) | Remark `rem:monotone` Abel summation, Theorem 1 ergodic $O(n/K)$ rate, Theorem 2 restarted linear rate & distance bounds |
| [NonconvexConvergence.lean](Papers/arxiv_2608_12009/NonconvexConvergence.lean) | Gradient mapping $\mathcal{G}_\eta$, normalized residual $\mathcal{R}_k$, $\Gamma_b$, table-distance recursion, Theorem 3 nonconvex rate |
| [EntropySimplex.lean](Papers/arxiv_2608_12009/EntropySimplex.lean) | Example `ex:entropy` ($\ell_1/\ell_\infty$, non-Hilbert, Pinsker KL strong convexity, softmax prox, strict $\sigma_b \ge 4/3 > 1$) |
| [PoissonSimplex.lean](Papers/arxiv_2608_12009/PoissonSimplex.lean) | §4.2 Poisson simplex inverse problem, exact $M$/smooth adaptability, Algorithm 2 equivalence, joint non-Euclidean witness |
| [Instances.lean](Papers/arxiv_2608_12009/Instances.lean) | §2.2/§4.1 logistic Hessian & curvature, §4.4 NMF quartic kernel & rescaling/box compactness, Euclidean Theorem 2 witness |

## Source-to-Lean Correspondence

| Paper Reference | Formalized Declaration(s) |
|:--- |:--- |
| §1 `\eqref{Problem}`, `\eqref{SGD_update}`, `\eqref{BPSG_update}` | `finiteSumObj`, `compositeObj`, `compositeObjReal`, `bregmanProx`, `compositeBregmanProxObj_euclid` |
| §2.1 `\eqref{BBmethods}` (BB1 / BB2) | `Optimization.bbStepLong`, `Optimization.bbStepShort`, `bb_residual_optimality` |
| §2.2 Logistic Hessian $H_k$ & $p_i(x)$ | `logisticCurvatureWeight`, `logisticComp`, `logisticFiniteSumHessian`, `fderiv_fderiv_finiteSumObj_logisticComp` |
| §2.3 Mediant, `\eqref{stableBB}`, `\eqref{clippedBB}`, monotone safeguard | `mediant_eq_weighted_avg`, `mediant_le_max`, `bbCandidate`, `bbCandidate_le_inv_mul_inv`, `clipInterval`, `safeguardStep`, `stepSchedule` |
| §2.4 Algorithm 1 (`alg:stc_schm`, Ada-BPSG) & SAGA-BB | `AdaBpsgIterate`, `adaBpsgInit`, `adaBpsgStep`, `adaBpsgRun`, `adaBpsgStepSizeRun`, `adaBpsgGradEstRun` |
| §2.5 & App. A.2 Algorithm 2 (`alg:impt`) $O(n)$ equivalence | `AdaBpsgScalarIterate`, `adaBpsgScalarInit`, `adaBpsgScalarStep`, `adaBpsgScalarRun`, `adaBpsgScalarRun_equiv` |
| §3.1 `prelimi`: dual norm, $\mathcal{F}_k$, DGF, smooth adaptability | `strongDual_norm_eq_sSup`, `batchFiltration`, `condExp_batchSeqMeasure_of_le`, `IsDGFOn`, `IsDGF`, `IsSmoothAdaptableOn` |
| §3.1 Example `ex:entropy` ($\ell_1/\ell_\infty$, KL, softmax, $\sigma_b > 1$) | `L1Space`, `strongDual_l1_norm_eq`, `not_innerProductSpace_l1Space`, `isDGFOn_negEntropy`, `bregmanDivergence_negEntropy_eq_kl`, `bregmanDivergence_negEntropy_asymm`, `bregmanProx_negEntropy_eq_softmaxProx`, `not_samplingSecondMoment_l1Space_one` |
| §3.2 Safeguarded step-size invariants | `adaBpsgStepSizeRun_mem_Icc`, `adaBpsgStepSizeRun_mono`, `stronglyMeasurable_adaBpsgStepSizeRun` |
| §3.2 Remark `rem:monotone` | `abel_sum_sub_le_of_antitone`, `abel_sum_sub_le_first`, `sum_integral_inv_stepSize_mul_bregman_sub_le` |
| §3.3 Assumption `assump` (Items 1–6) & compact-$\operatorname{dom} h$ | `SamplingSecondMoment`, `samplingSecondMoment_general`, `samplingSecondMoment_innerProductSpace`, `IsAdaBpsgCommon`, `IsAdaBpsgConvex`, `exists_isAdaBpsgCommon_of_isCompact_dom`, `exists_isAdaBpsgRestartAssump_of_isCompact_dom` |
| §3.4 Linearization gaps & Lemma `VB` | `componentLinGap`, `avgLinGap`, `regLinGap`, `adaBpsgGradEst_unbiased`, `convex_saga_variance_bound_apply`, `convex_saga_variance_bound` |
| §3.5 Theorem `theo1` & Remark `rem:guarantee` | `ergodicAvgIterate`, `theorem_1_one_step_condExp`, `theorem_1_sum_expected_gap`, `theorem_1_ergodic_rate`, `coe_compositeObjReal_ergodicAvgIterate` |
| §3.5 Theorem `theo2` (RQG, linear rate, Bregman & norm bounds) | `IsRelativeQuadraticGrowth`, `AbConst`, `adaBpsgRestartIter`, `theorem_2_restarted_linear_rate`, `theorem_2_bregman_bound`, `theorem_2_sq_norm_bound`, `euclidWitness_theorem_2` |
| §3.6 Gradient mapping $\mathcal{G}_\eta$, residual $\mathcal{R}_k$ | `bregmanGradMap`, `fullGradProxNext`, `bregmanProxResidual`, `bregmanProxResidual_eq_zero_iff` |
| §3.6 Lemma `nonconvexVariance` | `nonconvex_saga_variance_bound_apply`, `nonconvex_saga_variance_bound` |
| §3.6 Theorem `theo3` | `gammaB`, `tableSqDist`, `tableSqDist_condExp_le`, `nonconvex_lyapunov_condExp_le`, `theorem_3_nonconvex_residual_avg`, `theorem_3_nonconvex_residual` |
| §4.1 Regularized logistic regression model | `logisticComp`, `strongConvexOn_logisticComp`, `isSmoothWrt_logisticComp`, `lipschitz_fderiv_logisticComp`, `self_bound_logisticComp` |
| §4.2–4.3 Poisson simplex problem `\eqref{simplex-poisson}` & witness | `poissonScalarLoss`, `poissonComp`, `poissonComp_fderiv_lip`, `poissonComp_self_bound`, `poisson_isSmoothAdaptableOn`, `poisson_adaBpsg_step_softmax`, `poisson_scalar_equiv_smoothExt`, `poisson_witness_joint` |
| §4.4 Sparse NMF quartic kernel & rescaling/box compactness | `nmfQuarticKernel`, `nmfQuarticKernel_eq_quarticKernel`, `strongConvexOn_nmfQuarticKernel`, `isDGF_nmfQuarticKernel`, `nmf_rescaling_mul_eq`, `not_bddAbove_nmfSublevel`, `isCompact_sparseNmfBoxSet` |
| App. A.1 Lemma `lem:prox-three-point` | `three_point_prox_ineq_real`, `three_point_prox_ineq_ereal` |
