# Formalization of *A Static Mean Field Game for Optimal Renewable Energy Investment*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of Deniz Sezer, Shanukie Vithana, Sara Hastings-Simon,
and Souren Iwazian, *"A Static Mean Field Game for Optimal Renewable Energy Investment"*
(`arXiv:2607.03976`, `StaticMFG.tex`, 2026-07-04).

## Source & Attribution

- **Title**: *A Static Mean Field Game for Optimal Renewable Energy Investment*
- **Author(s)**: Deniz Sezer, Shanukie Vithana, Sara Hastings-Simon, Souren Iwazian
- **Copyright**: Copyright © 2026 Deniz Sezer, Shanukie Vithana, Sara Hastings-Simon, Souren Iwazian (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.03976 (`arXiv:2607.03976v1`); arXiv math.OC
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical scope**: Every formalizable mathematical definition, equation, proposition, lemma, theorem, and remark in compiled `StaticMFG.tex` is formalized inside `namespace Papers.arxiv_2607_03976` on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.
- **Discrepancy repairs & empirical boundaries**: Five local statement/proof discrepancies identified in `StaticMFG.tex` (Theorem 2's omitted density constraint and proof strict-gap inequality, Theorem 3's omitted positive-definiteness and `0 ≤ sig` conditions together with the Section 7 sign typo $\hat{\sigma} = -5.901$, the fixed-$N$ $\delta$-threshold step in Appendix A.1's proof of Theorem 1, and the 2D radial Bochner claim for the dampened oscillation kernel in Section 6) are formally countered under standard Lean axioms in `ErrataCounterexamples.lean` and repaired in the corresponding proof modules (see [Formalization Notes](#formalization-notes)). Empirical AESO/ACIS tables, geographic figures, R `quadprog` runs, and policy-discussion prose in Sections 3–7 are outside formal theorem scope; their underlying mathematical formulas, covariance-kernel structures, and Section 7 policy-restriction monotonicity are formalized in `WindAndCovariance.lean` and `PotentialGame.lean`.

## Module Map

| File | Role |
| :--- | :--- |
| [Papers/arxiv_2607_03976.lean](Papers/arxiv_2607_03976/) | Umbrella module re-exporting all seven leaves |
| [Defs.lean](Papers/arxiv_2607_03976/Defs.lean) | Section 2.1 wind field, covariance matrix, $\tilde{\mu}$, payoff $F/\tilde{F}$, empirical distribution, and `IsMFGSolution` (Definition 1) |
| [FarkasLifting.lean](Papers/arxiv_2607_03976/FarkasLifting.lean) | Lemma 4 (`thm:Farkas_Lemma`, Appendix A.3) via Farkas duality and polytope equivalence $P_1 = P_2$ |
| [NashLimit.lean](Papers/arxiv_2607_03976/NashLimit.lean) | $N$-player $\varepsilon_N$-Nash equilibrium (Definition 2), compactness, and Theorem 1 (`thm:epsilon_N-Nash`, Appendix A.1) + witness |
| [VariationalIneq.lean](Papers/arxiv_2607_03976/VariationalIneq.lean) | Repaired Theorem 2 (`thm:MFE`, Appendix A.2) variational inequality and Remark 1 (`rmk:additionalconstraints`) characterizations |
| [WindAndCovariance.lean](Papers/arxiv_2607_03976/WindAndCovariance.lean) | Sections 3–6 revenue, empirical covariance, log-wind profile, IDW, constrained sigmoid, quantiles, NLS/WLS/Frobenius metrics, and hybrid PCA + 1D Bochner covariance PSD |
| [PotentialGame.lean](Papers/arxiv_2607_03976/PotentialGame.lean) | Section 2.2 potential $G/\tilde{G}$, gradient $\nabla G = F$, Theorem 3 (`thm:potential`), QP/KKT & VI bridges, QP-to-MFG lifts, Section 7 monotonicity, and witness |
| [ErrataCounterexamples.lean](Papers/arxiv_2607_03976/ErrataCounterexamples.lean) | Explicit counterexample theorems under standard Lean axioms for all documented discrepancies |
| [Formalization Notes](#formalization-notes) | Formal mathematical discrepancy notes, repaired statements, and counterexample mapping |

## Source Correspondence

| Source Reference (`StaticMFG.tex`) | Formalized Declarations (`Papers.arxiv_2607_03976.*`) |
| :--- | :--- |
| Sec. 2.1 (`StaticMFG.tex:275-320`, `eq:Total_capacity_constraint`, `eq:density_constraint`, `eq:CapacityFactorEq`) | `expectedCF`, `windCovMatrix`, `windCovMatrix_posSemidef`, `windCovMatrix_eq_tauCeti_covMatrix`, `toProbMeasure`, `tildeMu`, `IsFeasibleDensity`, `saturatedSites`, `tildeF`, `payoffF`, `empiricalDist`, `agentRevenue`, `agentRevenue_eq_div_payoffF`, `agentCap`, `sum_agentCap_mem_Icc` |
| Definition 1 (`def:MFG_solution`, `322-332`) | `IsMFGSolution`, `isMFGSolution_iff` |
| Definition 2 (`def:epsilon_N-Nash`, `334-339`) | `replaceDist`, `IsEpsNashAt`, `IsEpsNashSequence`, `tildeMu_replaceDist_apply` |
| Theorem 1 (`thm:epsilon_N-Nash`, `342-345`, App. A.1 `1562-1636`) | `isCompact_feasibleProbDist`, `isMFGSolution_of_tendsto_isEpsNash`, `exists_tendsto_isMFGSolution_of_isEpsNash`, `exists_isEpsNashSequence_witness` |
| Theorem 2 (`thm:MFE`, `350-355`, App. A.2 `1638-1708`) | `sum_payoffF_mul_eq_sum_tildeF_mul`, `tildeF_ge_of_saturated`, `tildeF_le_of_not_saturated`, `variationalIneq_tildeF_of_isMFGSolution`, `variationalIneq_of_isMFGSolution` |
| Remark 1 (`rmk:additionalconstraints`, `359-373`) | `isMFGSolution_iff_variationalIneq_of_sum_eq_cMaxCap`, `isMFGSolution_of_variationalIneq_of_sum_eq_cMinCap`, `isMFGSolution_iff_variationalIneq_of_const_cap` |
| Sec. 2.2 Potential & QP (`401-443`, `516-527`) | `feasibleJointDistSet`, `convex_feasibleJointDistSet`, `potentialG`, `reducedPotential`, `potentialG_eq_reducedPotential`, `reducedPotential_eq_neg_qpObj`, `hasGradientAt_potentialG`, `concaveOn_reducedPotential`, `strictConcaveOn_reducedPotential`, `isQPPrimalOpt_boxSum_iff_isMaxOn_reducedPotential`, `isMaxOn_reducedPotential_iff_exists_isQPKKT`, `isVariationalInequalitySol_feasibleSiteCapacitySet_of_isMFGSolution` |
| Theorem 3 (`thm:potential`, `444-455`) | `isMaxOn_reducedPotential_of_isMFGSolution`, `eq_of_isMaxOn_reducedPotential_of_posDef`, `existsUnique_isMaxOn_reducedPotential_of_isMFGSolution`, `isMaxOn_reducedPotential_iff_eq_tildeMu_of_isMFGSolution`, `isMaxOn_potentialG_of_isMFGSolution`, `isMFGSolution_of_isMaxOn_reducedPotential_of_sum_eq_cMaxCap`, `isMFGSolution_iff_isMaxOn_reducedPotential_of_const_cap`, `unique_tildeMu_isMFGSolution_of_const_cap_posDef`, `exists_nondegenerate_mfg_potential_witness` |
| Lemma 4 (`thm:Farkas_Lemma`, `458-492`, App. A.3 `1710-1886`) | `liftingMatrix`, `liftingRhs`, `exists_nonneg_liftingMatrix_mulVec_iff`, `exists_probDist_tildeMu_eq`, `feasibleSiteCapacitySet`, `tildeMu_image_probDist_feasible_eq`, `convex_feasibleSiteCapacitySet`, `isCompact_feasibleSiteCapacitySet` |
| Secs. 3–4 Revenue & Regression (`553-668`) | `hourlyRevenue`, `normalizedYearlyRevenue`, `empiricalMeanCF`, `empiricalSubsetMean`, `empiricalPairwiseCov`, `empiricalCovMatrix`, `empiricalCovMatrix_posSemidef_of_const_obs`, `regressionPredictedRevenue`, `regressionPredictedRevenue_eq_tildeF` |
| Secs. 5.1–5.2 Wind Profile, IDW, Sigmoid & OOS (`714-965`) | `logWindSpeed`, `roughnessLengthEst`, `logWindSpeed_eq_iff_roughnessLengthEst_eq`, `invDistWeight`, `idwWindSpeed`, `idwWindSpeed_invDist_mem_Icc`, `constrainedSigmoidCF`, `constrainedSigmoidCF_mem_Icc`, `windCovMatrix_constrainedSigmoidCF_posSemidef`, `normEmpiricalCF`, `empiricalSpeedMeasure`, `empiricalQuantile`, `lowThresholdProb`, `highThresholdProb`, `thresholdWindMin`, `thresholdWindMax`, `thresholdWindMin_le_thresholdWindMax`, `sigmoidNlsObj`, `oosMeanBias`, `oosMeanCFAPE` |
| Sec. 6 Hybrid Covariance Model (`1002-1064`) | `dampenedOscKernel`, `isPositiveDefiniteSub_dampenedOscKernel_real`, `posSemidef_dampenedOscKernel_real_dist`, `pcaRank3Cov`, `residualVar`, `residualVar_nonneg_of_spectral_decomp`, `hybridResidualCov`, `hybridFullCov`, `hybridFullCov_posSemidef`, `hybridFullCov_posSemidef_of_collinear`, `wlsResidualKernelObj`, `wlsResidualKernelObj_eq_card_mul`, `wlsResidualKernelObj_eq_zero_iff`, `covRelativeFrobError` |
| Sec. 7 Policy Restriction (`1139-1164`) | `policyRestricted_reducedPotential_le` |

## Formalization Notes

This document records mathematical discrepancies encountered when formalizing Deniz Sezer,
Shanukie Vithana, Sara Hastings-Simon, and Souren Iwazian, *"A Static Mean Field Game for
Optimal Renewable Energy Investment"* (`arXiv:2607.03976`, `StaticMFG.tex`,
2026-07-04). All counterexamples below are formalized and proved strictly under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) in
[ErrataCounterexamples.lean](Papers/arxiv_2607_03976/ErrataCounterexamples.lean) under all standing assumptions of the
source text.

---

### 1. Theorem 2 (`thm:MFE`): Missing Site Density Constraint and Proof Strict-Gap Claim

### Statement discrepancy (`StaticMFG.tex:350-355`, `StaticMFG.tex:1638-1665`)

1. **Omitted density constraint (`StaticMFG.tex:351`)**: Theorem 2 states
   that for an MFG solution $\mu$, the variational inequality $\sum_{c,x} F((c,x),\mu)m(c,x) \le
   \sum_{c,x} F(c,x,\mu)\mu(c,x)$ holds for every probability measure $m$ such that $\tilde{m}$
   satisfies the total capacity constraint `(1)` (`eq:Total_capacity_constraint`) and $\sum_x
   \tilde{m}(x) = \sum_x \tilde{\mu}(x)$. It omits the site density constraint $\tilde{m}(x) \le
   C_{\max}$ (`eq:density_constraint`), which is invoked inside Appendix A.2 at
   `StaticMFG.tex:1645` ($\tilde{m}(x) \le C_{\max} = \tilde{\mu}(x)$ for $x \in X_{\max}$). Without
   this hypothesis, placing excess capacity above $C_{\max}$ on a high-payoff site can strictly
   increase total payoff even when the wind covariance matrix is positive definite.
2. **Proof strict-gap assertion (`StaticMFG.tex:1665`)**: The proof of Theorem 2 asserts
   $\inf_{x \in X_{\max}} \tilde{F}(x, \tilde{\mu}) - \sup_{x \in X_{\max}^c} \tilde{F}(x,
   \tilde{\mu}) > 0$ from $\mu$ being an MFG solution. Definition 1 (`def:MFG_solution`,
   `StaticMFG.tex:326-331`) gives weak inequalities $\ge$, allowing ties between saturated and
   unsaturated sites; additionally, either $X_{\max}$ or $X_{\max}^c$ may be empty.

### Formalized counterexamples and repair

- **Counterexamples**:
  - `Papers.arxiv_2607_03976.theorem2_literal_without_density_false`: constructs a uniform
    3-state probability space with `PosDef` covariance, `cap = ![1, 2]`, `cMax = 4 / 3`, an MFG
    solution $\mu$, and a distribution $m$ satisfying `sum = sum` and total-capacity bounds whose
    payoff strictly exceeds that of $\mu$.
  - `Papers.arxiv_2607_03976.mfe_proof_strict_gap_false`: constructs an MFG solution on two
    sites where $0 \in X_{\max}$, $1 \notin X_{\max}$, $\tilde{F} > 0$ everywhere, and $\inf_{X_{\max}}
    \tilde{F} - \sup_{X_{\max}^c} \tilde{F} = 0$.
- **Repair**: `Papers.arxiv_2607_03976.variationalIneq_tildeF_of_isMFGSolution` and
  `Papers.arxiv_2607_03976.variationalIneq_of_isMFGSolution` ([VariationalIneq.lean](Papers/arxiv_2607_03976/VariationalIneq.lean))
  add `IsFeasibleDensity cap cMax m`, deduce `0 < cMax` from `hcap : ∀ i, 0 < cap i`, `IsProbDist μ`,
  and `IsFeasibleDensity cap cMax μ` (so `cMax = 0` cannot occur under standing hypotheses and
  is handled vacuously), handle `X_max = ∅` and `X_max^c = ∅`, and use weak monotonicity
  $\tilde{F}(y) \le \tilde{F}(x)$.

---

### 2. Remark 1 (`rmk:additionalconstraints`): Minimum-Capacity Realizability

### Formalization note (`StaticMFG.tex:359-373`)

When $c^1 < c^k$ and $\sum_x \tilde{\mu}(x) = \tilde{C}$, concluding $\tilde{F}(x, \tilde{\mu}) \ge 0$
at active sites from the MFG solution conditions requires that a strictly smaller capacity option
($c^1 = \tilde{c} < \tilde{C}$) is available in the action set $\mathbb{C}$. Additionally,
`StaticMFG.tex:361` requires $\tilde{F}(x, \tilde{\mu}) \ge 0$ on all sites with $\tilde{\mu}(x) > 0$,
whereas `StaticMFG.tex:444` states it only on $X_{\max}$ (the two agree whenever `0 < tildeMu cap μ x`
implies `x ∈ X_max` or at `C = cMaxCap` under positive capacities).

- **Repair**: `Papers.arxiv_2607_03976.isMFGSolution_iff_variationalIneq_of_sum_eq_cMaxCap`
  ([VariationalIneq.lean](Papers/arxiv_2607_03976/VariationalIneq.lean)) assumes `cMin ∈ Set.range cap` and characterizes
  MFG solutions via `tildeF ≥ 0` on `{x | 0 < tildeMu cap μ x}`.

---

### 3. Theorem 3 (`thm:potential`): Uniqueness Requires `PosDef` and Optimality Requires `0 ≤ sig` (Sign Typo at `StaticMFG.tex:1162`)

### Statement discrepancy (`StaticMFG.tex:444-455`, `StaticMFG.tex:1162`)

1. **Uniqueness requires positive definiteness (`StaticMFG.tex:444-455`)**: Theorem 3
   claims that for an MFG solution $\mu$, $\boldsymbol{w}^* = \tilde{\mu}$ is the *unique*
   solution of the potential maximization problem `optimize`. Because $\mathbf{C}$ in general is
   only positive semidefinite (e.g., perfectly correlated sites), the reduced potential
   $\tilde{G}(w)$ is concave but not strictly concave unless $\sigma > 0$ and $\mathbf{C}$ is
   strictly positive definite (`Matrix.PosDef`).
2. **Sign condition on $\sigma$ and numerical sign typo (`StaticMFG.tex:444-455, 1162`)**: Theorem 3
   does not state $\sigma \ge 0$ (or $\sigma > 0$ for uniqueness), and Section 7 (`StaticMFG.tex:1162`)
   prints $\hat{\sigma} = -5.901$ rather than the positive full-sample OLS estimate $\hat{\sigma} =
   5.901$ reported in Table `tab:regression_results` (`StaticMFG.tex:692, 701`). When $\sigma < 0$,
   $\tilde{G}$ is strictly convex (even for `PosDef` covariance), so an MFG solution can fail even
   to maximize $\tilde{G}$.

### Formalized counterexamples and repair

- **Counterexamples**:
  - `Papers.arxiv_2607_03976.theorem3_uniqueness_false_of_posSemidef_singular`: exhibits two
    distinct vectors $w_1 = \tilde{\mu} \ne w_2$ in $P_2$ both maximizing `reducedPotential` under
    singular positive-semidefinite wind covariance.
  - `Papers.arxiv_2607_03976.theorem3_optimality_false_of_neg_sig`: exhibits a `PosDef`
    3-state instance with $\sigma = -1 < 0$, $\tilde{F} > 0$ everywhere, and an MFG solution $\mu$
    whose capacity allocation $\tilde{\mu}$ has strictly smaller `reducedPotential` than a
    feasible corner $w'$.
- **Repair**: `Papers.arxiv_2607_03976.isMaxOn_reducedPotential_of_isMFGSolution` proves global
  optimality for `0 ≤ sig`, and `eq_of_isMaxOn_reducedPotential_of_posDef`,
  `existsUnique_isMaxOn_reducedPotential_of_isMFGSolution`, and
  `isMaxOn_reducedPotential_iff_eq_tildeMu_of_isMFGSolution` establish that `tildeMu cap μ` is the
  unique maximizer under `0 < sig` and `(windCovMatrix P W).PosDef`
  ([PotentialGame.lean](Papers/arxiv_2607_03976/PotentialGame.lean)).

---

### 4. Proof of Theorem 1 (`thm:epsilon_N-Nash`): Fixed-$N$ $\delta$-Neighborhood Estimate in Appendix A.1

### Proof discrepancy (`StaticMFG.tex:1579-1584`)

In the proof of Theorem 1, Appendix A.1 defines $\delta = \min(\tilde{c}, (\tilde{C} - \tilde{c})/k)$
and $A_N = \{x : \tilde{\mu}_N(x) \ge C_{\max} - \delta / N\}$, and claims that for any $y$ with
$\tilde{\mu}(y) < C_{\max}$ and sufficiently large $m$, $y \notin A_{N_m}$ implies that the
deviated profile $\mu_{N_m}^i[c', y]$ is density-feasible for all $c' \in \mathbb{C}$. However,
$\delta$ can be strictly smaller than $c'$ (for example, $k = 2$, $\tilde{c} = 1$, $\tilde{C} = 3$,
$c' = 3$, $\delta = 1$), so $\tilde{\mu}_N(y) < C_{\max} - \delta / N$ does not prevent
$\tilde{\mu}_N(y) + c' / N > C_{\max}$.

### Formalized counterexample and repair

- **Counterexample**: `Papers.arxiv_2607_03976.theorem1_proof_delta_threshold_insufficient` exhibits
  an explicit $N = 4$, $k = 2$ action profile with `tildeMu < cMax - delta / 4` at site $0$ whose
  unilateral replacement violates `IsFeasibleDensity`.
- **Repair**: Theorem 1 (`isMFGSolution_of_tendsto_isEpsNash` and
  `exists_tendsto_isMFGSolution_of_isEpsNash`, [NashLimit.lean](Papers/arxiv_2607_03976/NashLimit.lean)) is true and proved
  directly via $\tilde{\mu}_{N_m}(y) \to \tilde{\mu}(y) < C_{\max}$, so $\tilde{\mu}_{N_m}(y) +
  c' / N_m \le C_{\max}$ holds for sufficiently large $m$ by limit passage rather than the fixed-$N$
  $\delta / N$ margin.

---

### 5. Section 6 (`eq:covariance_kernel`): Radial Positive Definiteness in $\mathbb{R}^2$ via Bochner's Theorem

### Statement discrepancy (`StaticMFG.tex:1032`, `StaticMFG.tex:1050`)

Section 6 introduces the spatially dampened oscillation kernel $C_X(h) = e^{-\lambda \|h\|}
\cos(\theta \|h\|)$ (`\eqref{eq:covariance_kernel}`) and states (`StaticMFG.tex:1032`) that it
satisfies Bochner's theorem as a continuous, stationary, positive-definite covariance function on
$\mathbb{R}^2$, ensuring positive semidefiniteness of the hybrid covariance matrix
$\boldsymbol{C} = \boldsymbol{\Phi}^3 \boldsymbol{\Lambda}_3 (\boldsymbol{\Phi}^3)^\top +
\boldsymbol{R}$ (`StaticMFG.tex:1050`).

While $r \mapsto e^{-\lambda |r|}\cos(\theta |r|)$ is unconditionally positive definite on
$\mathbb{R}^1$ for all $\lambda \ge 0, \theta \in \mathbb{R}$ (proved in
`WindAndCovariance.lean` as `isPositiveDefiniteSub_dampenedOscKernel_real` via the characteristic
function of a Cauchy measure), a 1D positive-definite function composed with the Euclidean norm on
$\mathbb{R}^2$ need not be positive definite on $\mathbb{R}^2$ whenever $\lambda \pi / \theta <
\ln 2$: at three equidistant sites forming an equilateral triangle of side $\pi / \theta$, all
off-diagonal correlations equal $-e^{-\lambda \pi / \theta} < -1/2$, making the quadratic form on
$(1, 1, 1)$ strictly negative.

### Formalized counterexamples and repair

- **Counterexamples**:
  - `Papers.arxiv_2607_03976.not_posSemidef_dampenedOscKernel_twoD`: unit equilateral triangle in
    `EuclideanSpace ℝ (Fin 2)` with $\lambda = 1/10$ and $\theta = \pi$.
  - `Papers.arxiv_2607_03976.not_isPositiveDefiniteSub_dampenedOscKernel_twoD`: refutes
    `TauCeti.IsPositiveDefiniteSub` on `EuclideanSpace ℝ (Fin 2)` for the same parameters.
  - `Papers.arxiv_2607_03976.not_posSemidef_hybridFullCov_twoD` and
    `Papers.arxiv_2607_03976.not_posSemidef_hybridFullCov_twoD_nontrivial_pca`: show
    `hybridFullCov` itself fails `Matrix.PosSemidef` in $\mathbb{R}^2$ both under simplified
    parameters and when $(\mathbf{\Phi}^3, \mathbf{\Lambda}_3)$ are the top-3 eigenvectors and
    eigenvalues (capturing 87.5% of total variance) of a positive-definite correlation matrix.
  - `Papers.arxiv_2607_03976.not_posSemidef_dampenedOscKernel_twoD_of_lt_log_two`: general
    counterexample for any $\lambda \ge 0$, $\theta > 0$ with $\lambda \pi / \theta < \ln 2$.
- **Repair / Scope**: `Papers.arxiv_2607_03976.hybridFullCov_posSemidef` takes positive
  semidefiniteness of the residual kernel matrix as an explicit hypothesis, and
  `hybridFullCov_posSemidef_of_collinear` proves unconditional positive semidefiniteness whenever
  the locations are collinear (embedded along a line in $\mathbb{R}^d$).
