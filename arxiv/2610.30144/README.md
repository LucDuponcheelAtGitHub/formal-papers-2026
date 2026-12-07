# Forward Tangent-Centered Sinkhorn DRO (`arXiv:2610.30144v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Junjie Guo, *Forward Tangent-Centered Sinkhorn DRO: Exact Nominal
Recovery from Optimal Transport to KL* (`arXiv:2610.30144v1`, 2026).

All mathematical definitions, lemmas, propositions, and theorems in
`main.tex` and `appendix.tex` are
formalized in `Papers.arxiv_2610_30144` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with no `sorry`s and no additional axioms.

## Source & Attribution

- **Title**: *Forward Tangent-Centered Sinkhorn DRO: Exact Nominal Recovery from Optimal Transport to KL*
- **Author(s)**: Junjie Guo
- **Copyright**: Copyright © 2026 Junjie Guo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.30144 (`arXiv:2610.30144v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Non-Theorem Sections

- **Formalized claims**: Every mathematical definition, lemma, proposition, and theorem in
  Sections 2–5 (`prop:raw-center`, `prop:canonical`, `thm:plan-kl`, `eq:product-decomposition`,
  `prop:reference-invariance`, `thm:dual`, `thm:limits`, `thm:hessian`, `thm:calibration`) and
  Appendices A–G and H.1 (`lem:semidual`, `eq:raw-min-value-app`, `appendix.tex:140`,
  `appendix.tex:184`, `appendix.tex:186`, `lem:self-potential-app`, `lem:explicit-curvature`,
  `eq:high-hessian-app`, `eq:T-h-relation-app`, `eq:tc-symmetric-relation-app`,
  `eq:lambda-derivative-app`) is proved in full inside `Papers.arxiv_2610_30144`.
- **Dimensional and domain conventions**: The asymptotic quantile-continuity and plug-in / Monte
  Carlo coverage theorems in `PluginCalibration.lean` include the benign non-degeneracy hypothesis
  `m ≥ 2` so the simplex tangent dimension `m - 1 ≥ 1` is positive and the limiting generalized
  chi-square distribution is continuous and atomless (for `m = 1`, $\Delta_1$ is a singleton with
  $H = 0$ and zero divergence). Auxiliary finite-sample and estimator helpers generalize add-$a$
  smoothing to `0 ≤ a` (covering `a > 0`), and cost matrices `C` are formalized over general real
  entries (covering $\mathbb{R}_+^{m \times m}$). Real-valued totalizations (such as
  `0 * log 0 = 0` in `discreteKLDiv` and omitting `0 ≤ q j` in `interiorSimplexEps` when
  `0 < ε`) agree identically on the intended domain ($\Delta_m^\circ$, $\gamma > 0$,
  $\varepsilon > 0$, $R > 0$).
- **Table, figures, and controlled numerical experiments**: Table 1 (`tab:comparison`,
  `main.tex:228-245`) is a qualitative comparison table summarizing the theoretical properties
  proved in Sections 2–4. Section 6 (`main.tex:356-401`, including Figure 1 `fig:geometry`,
  Table 2 `tab:coverage`, and the primal–dual numerical residual check generated with
  `anc/reproduce.py` using seed `20260725`) and Appendix H.2 (`appendix.tex:505-515`) report
  controlled floating-point numerical validations rather than mathematical theorems and are not
  formalized. Section 7 (`Limitations and conclusion`) and Appendix I (`Statement on the use of
  language models`, `appendix.tex:516-518`) are prose sections.

## Module Architecture

Root umbrella module: `Papers/arxiv_2610_30144.lean` (`Papers.arxiv_2610_30144`).

| Module | Mathematical scope |
| :--- | :--- |
| `Defs.lean` | Simplices $\Delta_m, \Delta_m^\circ, \Delta_m(\epsilon)$, tangent space $\mathcal{T}$, entropic OT $T_\gamma$, Gibbs kernel, semi-dual $A_{\gamma,p}$, $D_\gamma^{\mathrm{TC}}$, ambiguity sets, DRO primal/dual objectives, $M_{\gamma,p}$, $H_{\gamma,p}$, add-$a$ estimator, and finite-sample radii |
| `SemiDual.lean` | Transport polytope nonemptiness, optimal coupling $\Pi_\gamma^{q,p}$ existence/positivity/uniqueness, semi-dual supremum (`lem:semidual`), derivatives of $A_{\gamma,p}$, and relative gradient of $T_\gamma(\cdot, p)$ |
| `RawCenterAndCanonical.lean` | Raw fixed-reference optimizer $\Pi^\circ, q_\gamma^\circ(p)$, closed-form minimum value (`eq:raw-min-value-app`), and high-/low-temperature limits (`prop:raw-center`) |
| `PlanGeometry.lean` | Canonical affine correction (`prop:canonical`), exact plan-KL identity, KL chain rule, global Bregman identity, KL/TV lower bounds, convexity, and ambiguity-set nonemptiness/compactness/zero-budget collapse (`thm:plan-kl`) |
| `ReferenceInvariance.lean` | Product-reference Bregman decomposition (`eq:product-decomposition`), symmetric Sinkhorn debiasing relation (`eq:tc-symmetric-relation-app`), diagonal-scaling and cost-potential invariance (`prop:reference-invariance`), and fixed-reference plan-KL (`appendix.tex:140`) |
| `RobustDualCore.lean` | Normalized self-potential gauge, coupling-budget reformulation, zero-budget nominal recovery, Lagrangian weak duality, $\lambda$-derivative (`eq:lambda-derivative-app`), strong duality at a positive minimizer, and worst-case plan uniqueness (`thm:dual`) |
| `RobustDualSensitivity.lean` | General `sInf` scalar strong duality for all $\rho > 0$ (`thm:dual`), joint convexity in $(\theta, \lambda)$, envelope Fréchet derivative and subgradients (`appendix.tex:184`), and arbitrary fixed-reference DRO duality (`appendix.tex:186`) |
| `LowTempLimits.lean` | Basic entropy sandwich (`eq:T-W-basic-app`), symmetric bounded self-potential (`lem:self-potential-app`), uniform low-temperature OT convergence (`thm:limits`), and OT-DRO risk bound (`eq:risk-low-bound`) |
| `HighTempLimits.lean` | Product-reference Pinsker bound (`eq:R-bound-app`), uniform high-temperature KL limit (`thm:limits`), fixed-radius collapse (`main.tex:271`), symmetric Hausdorff set convergence, and KL-DRO risk convergence (`main.tex:282`) |
| `LocalMetric.lean` | Positive definiteness of $M_{\gamma,p}$ on $\mathcal{T}$, Moore–Penrose pseudoinversion $H_{\gamma,p} = \gamma M_{\gamma,p}^\dagger$, and Fisher information lower bound (`thm:hessian`) |
| `SecondOrderExpansion.lean` | Smooth local inverse potential chart on the simplex affine hull and second-order Taylor expansion of $D_\gamma^{\mathrm{TC}}(q \Vert p)$ (`thm:hessian`, `main.tex:309-310`) |
| `InteriorCurvature.lean` | Uniform interior curvature bound (`lem:explicit-curvature`), exact Fisher metric at $C = 0$, and high-temperature convergence $\gamma^{-1} H_{\gamma,p} \to (\mathrm{Diag}(p) - p p^{\mathsf T})^\dagger$ (`eq:high-hessian-app`) |
| `FiniteSampleCalibration.lean` | Multinomial add-$a$ Hoeffding + bias $\ell_2$ deviation bound and $(1 - \delta)$ finite-sample containment radius (`thm:calibration`, `eq:rn`, `eq:fs-radius`) |
| `TwoVarChart.lean` | Two-variable implicit-function potential chart $(r, q) \mapsto U(r, q)$, continuity of $M_{\gamma,r}$ and $H_{\gamma,r}$ at $p^\star \in \Delta_m^\circ$, and continuous interior retraction |
| `TwoVarTaylor.lean` | Uniform two-variable second-order Taylor remainder (`eq:random-taylor-app`, `appendix.tex:394-399`) |
| `AsymptoticCalibration.lean` | Multinomial add-$a$ CLT $\sqrt{n}(\widetilde p_n - p^\star) \Rightarrow \mathcal{N}(0, \Sigma^\star)$ and scaled divergence convergence $2n D_\gamma^{\mathrm{TC}}(p^\star \Vert \widetilde p_n) \Rightarrow Z^{\mathsf T} H_{\gamma, p^\star} Z$ (`thm:calibration`, `eq:asymptotic`) |
| `GeneralizedChiSquare.lean` | Weighted Hessian rank $m - 1$, generalized chi-square spectral law $\sum_{r=1}^{m-1} \lambda_r \chi^2_{1, r}$, exact $C = 0$ and $\gamma \to \infty$ $\chi^2_{m-1}$ limits, CDF continuity, strict monotonicity on $[0, \infty)$, and positive quantile modulus |
| `PluginCalibration.lean` | Oracle asymptotic coverage, simplex continuity of eigenvalues and quantiles, plug-in consistency and coverage, Monte Carlo conditional quantile consistency and coverage (`thm:calibration`), and concrete `Fin 3` joint-space non-vacuity witness |

## Source Correspondence

| Source Label / Location | Key Lean Declaration(s) in `Papers.arxiv_2610_30144` |
| :--- | :--- |
| `lem:semidual` (`appendix.tex:9-48`) | `optimalPlan`, `semiDualPotential`, `eotValue_eq_sSup_semidual`, `hasFDerivAt_logPartitionA`, `hessianLogPartitionA_quadraticForm`, `semiDualPotential_unique_mod_ones`, `hasFDerivWithinAt_eotValue` |
| `prop:raw-center`, `eq:raw-min-value-app` (`main.tex:114-123`, `appendix.tex:62-65`) | `rawCenterPlan_isMinOn_colConstraint`, `rawCenter_isMinOn_simplex`, `eotValue_rawCenter_eq`, `tendsto_rawCenter_atTop`, `l1Norm_rawCenter_sub_le` |
| `prop:canonical` (`main.tex:136-142`) | `affineCorrectedDiv`, `prop_canonical` |
| `thm:plan-kl` (`main.tex:146-172`) | `tcDivergence_eq_planKL`, `planKL_eq_marginalKL_add_condRowKL`, `bregmanRemainder_eotValue_eq_planKL`, `tcDivergence_ge_marginalKL_and_l1`, `convexOn_tcDivergence`, `tcAmbiguitySet_zero_and_subset_klBall`, `tcAmbiguitySet_nonempty_compact_convex` |
| `eq:product-decomposition`, `eq:tc-symmetric-relation-app` (`main.tex:179-182`, `appendix.tex:416-468`) | `eotValue_eq_productRefEotValue_add`, `hasFDerivWithinAt_productRefEotValue`, `tcDivergence_eq_productBregman_add_marginalKL`, `hasFDerivWithinAt_neg_half_diag_eotValue`, `tcDivergence_eq_symmetricSinkhornDiv_sub_bregman`, `tcDivergence_eq_symmetricSinkhornDiv_sub_bregman_of_hasFDerivWithinAt` |
| `prop:reference-invariance`, `appendix.tex:140` (`main.tex:185-188`, `appendix.tex:123-140`) | `fixedRefEotValue_diag_scaling`, `fixedRefTcDivergence_diag_scaling_sub`, `fixedRefSemiDualPotential_diag_scaling`, `prop_reference_invariance`, `tcDivergence_add_row_col_potentials`, `fixedRefEotValue_eq_sSup_semidual`, `fixedRefTcDivergence_eq_planKL`, `fixedRefTcDivergence_ge_marginalKL_and_l1` |
| `thm:dual`, `eq:lambda-derivative-app` (`main.tex:203-226`, `appendix.tex:142-186`) | `tcDivergence_le_iff_exists_coupling`, `droPrimalRisk_zero`, `hasDerivAt_droDualObjective`, `strongDuality_of_isMinOn`, `strongDuality_sInf`, `droWorstPlan_unique`, `droWorstMarginal_unique`, `convexOn_droDualObjective`, `hasFDerivAt_droPrimalRisk`, `hasFDerivAt_droPrimalRisk_of_isMinOn`, `subgradient_droPrimalRisk`, `fixedRef_strongDuality_sInf`, `hasFDerivAt_fixedRefDroPrimalRisk`, `hasFDerivAt_fixedRefDroPrimalRisk_of_isMinOn` |
| `lem:self-potential-app`, `thm:limits`, `eq:risk-low-bound` (`main.tex:253-282`, `appendix.tex:188-300`) | `exists_bounded_selfPotential`, `abs_tcDivergence_sub_discreteOTCost_le`, `sSup_abs_tcDivergence_sub_discreteOTCost_le`, `abs_droPrimalRisk_sub_otDroRisk_le`, `tendsto_sSup_abs_inv_mul_tcDivergence_sub_marginalKL`, `tcAmbiguitySet_fixed_rho_collapse`, `hausdorff_tendsto_tcAmbiguitySet_klBall`, `tendsto_droPrimalRisk_mul_atTop`, `tendsto_sSup_abs_droPrimalRisk_mul_sub_klDroRisk`, `tendsto_droPrimalRisk_mul_atTop_of_fixed` |
| `thm:hessian`, `lem:explicit-curvature`, `eq:high-hessian-app` (`main.tex:303-315`, `appendix.tex:304-356, 407-415`) | `localCovarianceM_quadraticForm_eq_mul_hessian`, `localCovarianceM_quadraticForm_pos`, `inv_smul_localCovarianceM_mulVec_localMetricH`, `localMetricH_quadraticForm_pos`, `tendsto_tcDivergence_sub_quadraticForm_nhdsWithin`, `fisher_information_le_localMetricH`, `tcDivergence_le_of_mem_interiorSimplexEps`, `inv_smul_localMetricH_zero_cost_quadraticForm`, `tendsto_inv_smul_localMetricH_atTop` |
| `thm:calibration` (`main.tex:322-355`, `appendix.tex:358-415`) | `finiteSample_tcDivergence_confidence`, `uniform_twoVar_tcDivergence_taylor`, `tendstoInDistribution_addASmoothEstimator_gaussian`, `tendstoInDistribution_tcDivergence_quadraticForm`, `hasLaw_quadFormLp_generalizedChiSquare`, `exists_generalizedChiSquare_spectral`, `hasLaw_quadFormLp_zero_cost`, `tendstoInDistribution_inv_smul_quadFormLp_atTop`, `tendsto_asymptotic_coverage_generalizedChiSquare`, `tendsto_plugin_coverage`, `tendsto_monteCarlo_quantile_inProbability`, `tendsto_plugin_monteCarlo_coverage`, `nonVacuityWitness_calibration` |

## Formalization Notes

None.
