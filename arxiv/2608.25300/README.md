# CARE-SAV: A Conditioning-Aware Random-Feature Framework for Energy-Stable Simulation of Gradient Flows

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization (`namespace Papers.arxiv_2608_25300`) of `arXiv:2608.25300v1` (`CARE-SAV0824.tex`), proved entirely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Source & Attribution

- **Title**: *CARE-SAV: A Conditioning-Aware Random-Feature Framework for Energy-Stable Simulation of Gradient Flows*
- **Author(s)**: Bingcheng Hu, Zhaoxiang Li
- **Copyright**: Copyright © 2026 Bingcheng Hu, Zhaoxiang Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.25300 (`arXiv:2608.25300v1`, version formalized: `arXiv:2608.25300v1`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Summary

- **Axioms and completeness**: Every declaration in `Papers.arxiv_2608_25300` depends solely on the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). All theoretical definitions, constructions, lemmas, propositions, theorems, corollaries, and algorithm equivalences in Sections 2–5 and Appendices A–F, plus the Section 6 space-time metrics, Remark 1, all five benchmark gradient-flow PDE models, and the Appendix J Fourier pseudospectral ETDRK4 reference solver, are formalized faithfully on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers. Experimental timing/accuracy plots and CPU benchmark tables (Section 6 tables/figures and Appendix I parameter-sensitivity tables) are empirical runtime reports rather than mathematical claims and are outside formal proof scope.
- **Section 5.3 Lemma 5.1 erratum & sharp formulation**: In `CARE-SAV0824.tex` (`arXiv:2608.25300v1`, lines 758–776 and 1348–1356), Eq. `\label{eq:main2_lem1}` of Lemma 5.1 states the target-space truncation bound without restricting to injective nodal sampling on $V_M^{\mathrm{RF}}$ while defining $\Lambda_M(X) = \infty$ when sampling is non-injective. When sampling is non-injective and $\varepsilon_{M,N,K}^{\mathrm{QR}} = 0$, the product $\infty \cdot 0$ makes the bound fail; see [Formalization Notes](#formalization-notes), the genuine Gaussian RBF counterexample `Papers.arxiv_2608_25300.counterexample_careTruncation_nonInjective`, and the sharp repaired estimate `Papers.arxiv_2608_25300.inf_norm_sub_careSpace_le_careApproxBound` under `IsNodalSamplingInjective` (which propagates to Theorem 5.3 in `Convergence.lean`).

## Module Map

| Module | Paper Sections / Results | Key Declarations (`Papers.arxiv_2608_25300.*`) |
| :--- | :--- | :--- |
| [Papers/arxiv_2608_25300.lean](Papers/arxiv_2608_25300/) | Umbrella export | Re-exports all 17 leaf modules below |
| [SAVFramework.lean](Papers/arxiv_2608_25300/SAVFramework.lean) | Sec. 1.1, Sec. 2 (Eqs. 1.1, 2.1–2.10) | `IsGradientFlowOperators`, `freeEnergy_dissipation_nonpos`, `continuousSAV_iff_gradientFlow`, `savModifiedEnergy_sub_eq`, `savModifiedEnergy_le` |
| [GaussianFeatures.lean](Papers/arxiv_2608_25300/GaussianFeatures.lean) | Sec. 3.1 (Eqs. 3.1–3.4), App. D (nonperiodic) | `euclideanGaussianFeature`, `periodizedGaussianFeature`, `rfTrialSpace`, `span_euclideanGaussianContinuousMap_closure_eq_top`, `span_euclideanGaussianLp_closure_eq_top` |
| [GaussianDensity.lean](Papers/arxiv_2608_25300/GaussianDensity.lean) | Sec. 3.1 (Eq. 3.2), Sec. 5.3 Lem. 5.2, App. D | `periodizedGaussianTorusLp`, `torusToCellLpEquiv`, `span_periodizedGaussianTorus_closure_eq_top`, `ae_closure_iUnion_euclideanGaussianContinuousMap_eq_univ`, `ae_closure_iUnion_periodizedGaussianCellIcoLp_eq_univ` |
| [RankRevealingQR.lean](Papers/arxiv_2608_25300/RankRevealingQR.lean) | Sec. 3.2 (Eq. 3.5) | `IsGreedyCPQR`, `IsThinCPQR`, `exists_greedy_cpqr`, `cpqrEffectiveDim`, `isUnit_leading_of_cpqrEffectiveDim`, `opNorm_sub_proj_le_of_isThinCPQR` |
| [CAREBasis.lean](Papers/arxiv_2608_25300/CAREBasis.lean) | Sec. 3.1–3.2 (Eq. 3.6) | `QuadratureRule`, `quadInner`, `quadNorm`, `careTransform`, `careBasisFun`, `careSpace`, `careMassMatrix_eq_one`, `linearIndependent_careBasisFun` |
| [CAREProjection.lean](Papers/arxiv_2608_25300/CAREProjection.lean) | Sec. 3.3, Prop. 5.2 (1–2), Lem. 5.1, App. B–C | `l2CondNumber_careMassMatrix`, `isUnit_and_l2CondNumber_perturbed_careMassMatrix_le`, `careProj`, `careGalerkin_iff_coeffODE`, `inf_quadNorm_sub_careSpace_le`, `inf_norm_sub_careSpace_le_careApproxBound`, `counterexample_careTruncation_nonInjective` |
| [CARESAVScheme.lean](Papers/arxiv_2608_25300/CARESAVScheme.lean) | Sec. 4.1–4.3, Alg. 4.1, Assump. 1, Prop. 5.1 | `IsAdmissibleCARESAVOperators`, `careSAVWeakGramMatrix`, `IsSemidiscreteCARESAV`, `IsCARESAVStep`, `careSAVStep`, `careSAVRollout`, `isCARESAVStep_careSAVRollout` |
| [CARESAVStability.lean](Papers/arxiv_2608_25300/CARESAVStability.lean) | Sec. 5.1–5.2 (Thms. 5.1–5.2, Prop. 5.1, Cor. 5.1), App. A | `careSAVBlockMatrix`, `existsUnique_isCARESAVStep`, `isUnit_careSAVSystemMatrix_and_denom_ge_one`, `careSAVDiscreteEnergy_dissipation_law`, `careSAVDiscreteMass_eq_of_isCARESAVStep` |
| [SpatialConsistency.lean](Papers/arxiv_2608_25300/SpatialConsistency.lean) | Sec. 4.1, Sec. 5.3, App. E | `graphNorm`, `GraphSpace`, `graphLift`, `careScalarDefect_eq`, `careMobilityDefect_eq`, `carePotentialDefect_eq`, `care_spatial_consistency_le` |
| [TemporalTruncation.lean](Papers/arxiv_2608_25300/TemporalTruncation.lean) | Sec. 5.3 (Thm. 5.3 proof bounds) | `norm_cnMidpoint_sub_eval_le`, `norm_discreteDiff_sub_deriv_le`, `norm_cnExtrapolate_sub_eval_le`, `norm_startup_sub_midpoint_le`, `twoStep_discrete_gronwall_le` |
| [PerturbationStability.lean](Papers/arxiv_2608_25300/PerturbationStability.lean) | Sec. 5.3 Lem. 5.3, App. F | `IsPerturbedCARESAVStep`, `careSAVPerturbMatrix`, `isUnit_and_l2_opNorm_inv_careSAVPerturbMatrix_le`, `careSAVStateError_succ_le`, `exists_careSAV_perturbation_stability` |
| [ReferenceResiduals.lean](Papers/arxiv_2608_25300/ReferenceResiduals.lean) | Sec. 5.3 Thm. 5.3 | `careSAVRefResidualC`, `careSAVRefResidualD`, `careSAVRefResidualR`, `isPerturbedCARESAVStep_projected_trajectory`, `careSAV_reference_residual_succ_le` |
| [Convergence.lean](Papers/arxiv_2608_25300/Convergence.lean) | Sec. 5.3 Thm. 5.3 | `careSAVCoeffErrorConst`, `careSAVGlobalErrorConst`, `careSAV_coefficient_error_estimate`, `careSAV_fully_discrete_error_estimate`, `careSAV_fully_discrete_error_estimate_univ`, `exists_gaussian_L2_careSAV_convergence_witness` |
| [PeriodicCalculus.lean](Papers/arxiv_2608_25300/PeriodicCalculus.lean) | Sec. 6 (Eq. 6.1) & periodic 1D/2D calculus | `spaceTimeRelL2Error`, `spaceTimeMaxLInfError`, `spaceTimeRelL2Error_le_spaceTimeMaxLInfError`, `IsPeriodic2D`, `periodic2D_integral_mul_laplacian_symm`, `hasDerivAt_dirichletEnergy2D` |
| [BenchmarkModels.lean](Papers/arxiv_2608_25300/BenchmarkModels.lean) | Sec. 6.1–6.3 (AC, CH, PFC) | `allenCahnEnergy`, `deriv_allenCahnEnergy_nonpos`, `cahnHilliardEnergy`, `hasDerivAt_cahnHilliardMass`, `swiftHohenbergOp`, `pfcEnergy`, `deriv_pfcEnergy_nonpos` |
| [EpitaxyGrainModels.lean](Papers/arxiv_2608_25300/EpitaxyGrainModels.lean) | Sec. 6.4 (MBE, Remark 1) & Sec. 6.5 (Grain Growth) | `mbeEnergy`, `deriv_mbeEnergy_nonpos`, `mbeExactSol_satisfies_forced_mbe`, `not_antitoneOn_mbeEnergy_mbeExactSol`, `grainGrowthEnergy`, `deriv_grainGrowthEnergy_nonpos` |
| [SpectralReference.lean](Papers/arxiv_2608_25300/SpectralReference.lean) | Sec. 5.2 Prop. 5.2, Sec. 6 symbols, App. J ETDRK4 | `conditioning_of_careSAV_formulation`, `conditioning_of_careSAV_singularValues`, `spectralETDRK4Step`, `twoThirdsDealias`, `pfcSymbol_neg_half_unstable`, `exists_periodicGaussian_careSAV_pipeline` |

## Formalization Notes

- **Paper**: *CARE-SAV: A Conditioning-Aware Random-Feature Framework for Energy-Stable Simulation of Gradient Flows*
- **Authors**: Bingcheng Hu, Zhaoxiang Li
- **Source**: `arXiv:2608.25300v1` (`CARE-SAV0824.tex`, https://arxiv.org/abs/2608.25300)

---

### 1. Lemma 5.1, Eq. `\label{eq:main2_lem1}` — Injectivity of Nodal Sampling on $V_M^{\mathrm{RF}}$

- **Compiled source location**: Section 5.3, lines 758–776 (`\label{lem:CARE truncation estimate}`, Eq. `\label{eq:main2_lem1}`), and Appendix C (`\label{sec:pf:lem:CARE truncation estimate}`, lines 1348–1356) of `CARE-SAV0824.tex` (`arXiv:2608.25300v1`).
- **Statement in the paper**: Section 5.3 defines the sampling lift on the candidate random-feature space $V_M^{\mathrm{RF}} = \mathrm{span}\{\varphi_1, \dots, \varphi_M\}$ by
  $$\Lambda_M(X) := \sup_{0 \ne v \in V_M^{\mathrm{RF}}} \frac{\|v\|_X}{\|v\|_{Q,N}},$$
  explicitly specifying *"with $\Lambda_M(X) = \infty$ when nodal sampling is not injective on $V_M^{\mathrm{RF}}$"*, and defines
  $$\mathfrak{a}_{M,N,K}^X(f) := \inf_{\boldsymbol{a} \in \mathbb{R}^M} \Bigl[\|f - \boldsymbol{\varphi}^{\mathsf{T}}\boldsymbol{a}\|_X + \Lambda_M(X)\,\varepsilon_{M,N,K}^{\mathrm{QR}}\,\|\boldsymbol{a}\|_2\Bigr].$$
  Lemma 5.1 then states Eq. `\label{eq:main2_lem1}`,
  $$\inf_{v_K \in V_K^{\mathrm{CARE}}} \|f - v_K\|_X \le \mathfrak{a}_{M,N,K}^X(f),$$
  without assuming that nodal sampling is injective on $V_M^{\mathrm{RF}}$.
- **Observation**: When nodal sampling is not injective on $V_M^{\mathrm{RF}}$ (so $\Lambda_M(X) = \infty$) and the retained CPQR columns $Q_K$ already span the column space of the weighted feature matrix $A_{M,N} = W_N^{1/2}\Phi_{M,N}$ (so $\varepsilon_{M,N,K}^{\mathrm{QR}} = \|(I_N - Q_K Q_K^{\mathsf{T}}) A_{M,N}\|_2 = 0$ with $K < \dim V_M^{\mathrm{RF}}$), choosing any $f = \boldsymbol{\varphi}^{\mathsf{T}}\boldsymbol{a} \in V_M^{\mathrm{RF}} \setminus V_K^{\mathrm{CARE}}$ makes $\|f - \boldsymbol{\varphi}^{\mathsf{T}}\boldsymbol{a}\|_X = 0$ while the penalty term $\Lambda_M(X)\,\varepsilon_{M,N,K}^{\mathrm{QR}}\,\|\boldsymbol{a}\|_2$ takes the indeterminate form $\infty \cdot 0$. Under standard extended-real arithmetic in $[0, \infty]$ (where $\infty \cdot 0 = 0$), the right-hand side $\mathfrak{a}_{M,N,K}^X(f)$ evaluates to $0$, whereas $\inf_{v_K \in V_K^{\mathrm{CARE}}} \|f - v_K\|_X > 0$ because $V_K^{\mathrm{CARE}}$ is a closed finite-dimensional subspace not containing $f$.
- **Formalized counterexample and sharp statement**:
  - **Counterexample**: `Papers.arxiv_2608_25300.counterexample_careTruncation_nonInjective` (`Papers/arxiv_2608_25300/CAREProjection.lean`) constructs two Euclidean Gaussian radial basis features $\varphi_0(x) = \exp(-\|x\|^2 / 2)$ and $\varphi_1(x) = \exp(-2\|x\|^2)$ on the compact interval $\Omega = \overline{B_1(0)} \subset \mathbb{R}^1$ with target Hilbert space $X = L^2(\Omega)$ (`Lp ℝ 2 (volume.restrict Ω)`) and the $N = 2$ symmetric positive-weight quadrature rule at $x_0 = -1/2$, $x_1 = 1/2 \in \Omega$ with weights $w_0 = w_1 = 1$ ($M = N = 2$). For every CPQR tolerance $\tau \in (0, 1]$, greedy column-pivoted QR (`IsThinCPQR`) selects effective dimension $K = 1$ (`cpqrEffectiveDim R τ = 1`) with $\varepsilon_{2,2,1}^{\mathrm{QR}} = 0$, while nodal sampling is non-injective on $V_2^{\mathrm{RF}}$ (`samplingLiftENNReal Q φ ι = ⊤`). For $f = \varphi_1|_{\Omega} \in L^2(\Omega)$, both the real-valued `careApproxBound` and the extended-real $\mathbb{R}_{\ge 0}^\infty$ infimum equal $0$, whereas $\inf_{v_K \in V_1^{\mathrm{CARE}}} \|f - v_K\|_{L^2(\Omega)} > 0$.
  - **Sharp theorem**: `Papers.arxiv_2608_25300.inf_norm_sub_careSpace_le_careApproxBound` (`Papers/arxiv_2608_25300/CAREProjection.lean`) proves that under injective nodal sampling on $V_M^{\mathrm{RF}}$ (`IsNodalSamplingInjective Q φ ι`), $\Lambda_M(X) < \infty$ (`bddAbove_samplingLift_and_norm_le`) and Eq. `\label{eq:main2_lem1}` holds for every $f \in X$; meanwhile, the discrete nodal estimate Eq. `\label{eq:main1_lem1}` holds unconditionally (`inf_quadNorm_sub_careSpace_le`).
