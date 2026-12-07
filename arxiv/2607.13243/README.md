# `arxiv-2607.13243`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *MCMC Methods for Parameter Inference in Structurally Nonidentifiable Models* (`arXiv:2607.13243v1`).

## Source & Attribution

- **Title**: *MCMC Methods for Parameter Inference in Structurally Nonidentifiable Models*
- **Author(s)**: Xuyuan Wang, Donglin Han, Michael Y. Li
- **Copyright**: Copyright © 2026 Xuyuan Wang, Donglin Han, Michael Y. Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.13243 (`arXiv:2607.13243v1`); arXiv stat.ME (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Faithfulness**: All mathematical definitions, lemmas, propositions, theorems, algorithms, proposal families, analytical ODE identifiability proofs, and joint-satisfiability witnesses from Sections 2, 3, and 4 of `arXiv:2607.13243v1` are formalized on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers inside `namespace Papers.arxiv_2607_13243`.
- **Empirical content**: Numerical MCMC experiments, diagnostic summary tables (the SI and HIV convergence tables), and simulation plots (Figures 1–5) in Section 4 are empirical benchmarks rather than mathematical theorems; the analytical conservation, trajectory uniqueness, scaling invariance, Jacobian minor, and structural non-identifiability results of Sections 4.1–4.2, as well as explicit intended-domain joint-satisfiability witnesses for the main theoretical convergence theorems, are formalized in [ODECaseStudies.lean](Papers/arxiv_2607_13243/ODECaseStudies.lean) and [CaseStudies.lean](Papers/arxiv_2607_13243/CaseStudies.lean).
- **Formalization discrepancies**: Ten mathematical discrepancies in `arXiv:2607.13243v1` are repaired in the main formalization and refuted by compiling counterexample theorems under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`); see [Formalization Notes](#formalization-notes).

## Formalization Notes

- **Theorem 3.1 (`GeometricMCMC.lean`)**: The informal theorem statement tacitly assumes that $\Theta \subset \mathbb{R}^d$ is compact with $0 < \operatorname{vol}(\Theta) < \infty$, the target density $\pi$ is continuous and strictly positive (and normalized) on $\Theta$, and the transition proposal $q_P$ is continuous, strictly positive, and normalized on $\Theta$. These conditions are made explicit in `thm_geoergodic` and `thm_geoergodic_gaussian` and verified jointly on a concrete compact domain in `exampleGeoErgodicGaussian`.
- **Assumption 3.1(i) (`PseudoMarginalMCMC.lean`)**: Line 2577 of the source LaTeX writes "a rational map of generic rank $p$" where $q$ is the dimension of the identifiable space $\mathcal{C} \subseteq \mathbb{R}^q$ ($p$ denotes the ODE parameter dimension in Section 2). The formalization uses generic rank $q$.

The notes below document mathematical discrepancies found in the source preprint *MCMC Methods for Parameter Inference in Structurally Nonidentifiable Models* by Xuyuan Wang, Donglin Han, and Michael Y. Li (`arXiv:2607.13243v1`, `Journal_of_Computational_and_Graphical_Statistics_template.tex`). Each entry is verified by a standalone counterexample theorem proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `Papers.arxiv_2607_13243`.

---

### 1. Vector vs. coordinate equality in structural identifiability (Definition 2.1)

- **Location**: `Journal_of_Computational_and_Graphical_Statistics_template.tex:148-157` (`arXiv:2607.13243v1`).
- **Discrepancy**: Definition 2.1 begins *"A parameter $\theta_i$, for $i \in \{1, 2, \dots, p+n\}$"*, yet defines structural global identifiability via full-vector equality $\Sigma(\boldsymbol{\theta}) = \Sigma(\boldsymbol{\theta}^*) \Rightarrow \boldsymbol{\theta} = \boldsymbol{\theta}^*$ rather than coordinate equality $\theta_i = \theta_i^*$ (and similarly in the local non-identifiability clause). An individual coordinate $\theta_i$ can be structurally globally identifiable even when the full parameter vector is not.
- **Counterexample**: `Papers.arxiv_2607_13243.erratum_def_noniden` in [ErrataGeometryCounterexamples.lean](Papers/arxiv_2607_13243/ErrataGeometryCounterexamples.lean) exhibits a constant-zero ODE with observation $y(t) = \beta$, where $\theta_0 = \beta$ is structurally globally identifiable (`IsStructurallyGloballyIdentifiableCoord`) while $(\beta, x_0)$ is not (`¬ IsStructurallyGloballyIdentifiable`).
- **Formalization**: Both coordinate-wise (`IsStructurallyGloballyIdentifiableCoord`, `IsStructurallyNonIdentifiableCoord`) and full-vector (`IsStructurallyGloballyIdentifiable`) predicates are formalized in [Identifiability.lean](Papers/arxiv_2607_13243/Identifiability.lean).

---

### 2. Swapped inverse arguments in geometric MH acceptance ratio (Lemma 3.1, Equation (12))

- **Location**: `Journal_of_Computational_and_Graphical_Statistics_template.tex:450-476` (`arXiv:2607.13243v1`).
- **Discrepancy**: Equation (12) in Lemma 3.1 prints the Metropolis–Hastings acceptance ratio as
  $$\alpha(\boldsymbol{\theta}, \boldsymbol{\theta}') = 1 \wedge \frac{\pi(\boldsymbol{\theta}')\, q_P(\widetilde{\boldsymbol{\theta}} \mid \boldsymbol{\theta}')}{\pi(\boldsymbol{\theta})\, q_P(\widetilde{\boldsymbol{\theta}}' \mid \boldsymbol{\theta})}, \qquad \widetilde{\boldsymbol{\theta}} = T_M^{-1}(\boldsymbol{\theta}'), \quad \widetilde{\boldsymbol{\theta}}' = T_M^{-1}(\boldsymbol{\theta}).$$
  Because the composite proposal $Q = T_M \circ P$ has density $q(\boldsymbol{\theta}, \boldsymbol{\theta}') = q_P(T_M^{-1}(\boldsymbol{\theta}') \mid \boldsymbol{\theta})$ (when $T_M$ is volume-preserving), the backward density from $\boldsymbol{\theta}'$ to $\boldsymbol{\theta}$ is $q_P(T_M^{-1}(\boldsymbol{\theta}) \mid \boldsymbol{\theta}')$, so the arguments $\widetilde{\boldsymbol{\theta}}$ and $\widetilde{\boldsymbol{\theta}}'$ are swapped relative to the proof. Using the displayed formula directly violates detailed balance.
- **Counterexample**: `Papers.arxiv_2607_13243.erratum_lem_mhgeo_swapped_not_reversible` in [ErrataGeometryCounterexamples.lean](Papers/arxiv_2607_13243/ErrataGeometryCounterexamples.lean) constructs an explicit 1D Laplace target and shift $T_M(x) = x + 1$ showing that the swapped acceptance probability fails reversibility.
- **Formalization**: Repaired in `Papers.arxiv_2607_13243.geoAcceptProb` and `Papers.arxiv_2607_13243.lem_mhgeo_isReversible` in [GeometricKernel.lean](Papers/arxiv_2607_13243/GeometricKernel.lean).

---

### 3. Proposal composition order and cross-reference in Algorithm 2

- **Location**: `Journal_of_Computational_and_Graphical_Statistics_template.tex:933-998` (`arXiv:2607.13243v1`).
- **Discrepancy**: Lines 948–974 of Algorithm 2 apply the RATTLE teleportation map $T_M$ *before* sampling from the local proposal $q_P$ (yielding $P \circ T_M$), reversing the order $Q = T_M \circ P$ analyzed in Equation (11) and Lemma 3.1. In addition, line 976 cites Equation (15) (from Section 3.2) instead of Equation (12).
- **Counterexample**: `Papers.arxiv_2607_13243.erratum_alg_IAGMCMC_order` in [ErrataGeometryCounterexamples.lean](Papers/arxiv_2607_13243/ErrataGeometryCounterexamples.lean) constructs an isotropic Gaussian transition proposal $q_P$ (`TauCeti.Probability.multivariateGaussianPDFReal` with unit covariance) and an explicit volume-preserving bijection $T_M(x_0, x_1) = (x_0, x_1 + x_0)$ on $\mathbb{R}^2$ ($|\det DT_M| = 1$) for which `iaGeometricProposalKernel ≠ geoProposalKernel`.
- **Formalization**: Both `geoProposalKernel` ($T_M \circ P$) and `iaGeometricProposalKernel` ($P \circ T_M$) are formalized in [GeometricKernel.lean](Papers/arxiv_2607_13243/GeometricKernel.lean).

---

### 4. Local vs. global fiber graph intersection in Lemma 3.3

- **Location**: `Journal_of_Computational_and_Graphical_Statistics_template.tex:1101-1177` (`arXiv:2607.13243v1`).
- **Discrepancy**: Line 1164 asserts $\mathcal{M}_{\boldsymbol{c}} \cap (U \times \mathbb{R}^q) = \{(\boldsymbol{\theta}_{\mathcal{I}}, \boldsymbol{g}_{\boldsymbol{c}}(\boldsymbol{\theta}_{\mathcal{I}})) : \boldsymbol{\theta}_{\mathcal{I}} \in U\}$, omitting the local neighborhood $V \subset \mathbb{R}^q$ around $\boldsymbol{\theta}_{\mathcal{D}}^*$ that appears in the proof. When $\boldsymbol{F}_{\boldsymbol{c}}(\boldsymbol{\theta}_{\mathcal{I}}, \cdot) = 0$ has multiple roots, intersecting with $U \times \mathbb{R}^q$ includes additional branches that cannot coincide with a single graph $\boldsymbol{g}_{\boldsymbol{c}}$.
- **Counterexample**: `Papers.arxiv_2607_13243.erratum_lem_3_2_global_fiber` in [ErrataGeometryCounterexamples.lean](Papers/arxiv_2607_13243/ErrataGeometryCounterexamples.lean) verifies all hypotheses of Lemma 3.3 at $(1, 1)$ for $\xi(\theta_0, \theta_1) = \theta_1^2 - \theta_0$, yet $(1, -1)$ also lies on the $c = 0$ fiber over $1 \in U$.
- **Formalization**: `Papers.arxiv_2607_13243.exists_local_graph_of_regular` in [LocalGraph.lean](Papers/arxiv_2607_13243/LocalGraph.lean) formalizes the sharp local graph representation on $U \times V$.

---

### 5. Singularity of independent-block Gram matrix in Example 2 (Section 3.2.2)

- **Location**: `Journal_of_Computational_and_Graphical_Statistics_template.tex:2062-2095` (`arXiv:2607.13243v1`).
- **Discrepancy**: Example 2 defines a local Gaussian proposal covariance $\underline{\Sigma} = \varepsilon_1 G(\boldsymbol{\theta}')^{-1} + \varepsilon_2 I$ with $G(\boldsymbol{\theta}') = (D_{\mathcal{I}} \boldsymbol{F}_{\boldsymbol{c}}(\boldsymbol{\theta}'))^\top (D_{\mathcal{I}} \boldsymbol{F}_{\boldsymbol{c}}(\boldsymbol{\theta}')) \in \mathbb{R}^{(d-q)\times(d-q)}$. Since $D_{\mathcal{I}}\boldsymbol{F}_{\boldsymbol{c}}(\boldsymbol{\theta}') \in \mathbb{R}^{q \times (d-q)}$ has rank at most $q$, $G(\boldsymbol{\theta}')$ is necessarily singular whenever $d - q > q$, even at regular points.
- **Counterexample**: `Papers.arxiv_2607_13243.erratum_ex2_indepGram_singular` in [ErrataGeometryCounterexamples.lean](Papers/arxiv_2607_13243/ErrataGeometryCounterexamples.lean) demonstrates $\det G = 0$ and $\neg G.\mathrm{PosDef}$ for $\xi(\theta_0, \theta_1, \theta_2) = \theta_0 + \theta_1 + \theta_2$ ($d = 3, q = 1$).
- **Formalization**: `Papers.arxiv_2607_13243.localGaussianCov_posDef` in [CoordinatePartitionProposals.lean](Papers/arxiv_2607_13243/CoordinatePartitionProposals.lean) adds the explicit invertibility/positive-definiteness hypothesis on $G(\boldsymbol{\theta}')$.

---

### 6. Variance inequality and constant dependence in Lemma 3.5

- **Location**: `Journal_of_Computational_and_Graphical_Statistics_template.tex:2229-2469` (`arXiv:2607.13243v1`).
- **Discrepancy**:
  1. In the proof (line 2331), the paper claims $\|\varphi\|_\infty \le 1 \implies \operatorname{Var}_{q_{\boldsymbol{c}}}[w\varphi] \le \operatorname{Var}_{q_{\boldsymbol{c}}}[w]$. This is false whenever $w$ has smaller variance than its second moment (e.g. $w \equiv 1$ and $\varphi = \pm 1$ with mean $0$, giving $\operatorname{Var}[w\varphi] = 1 > 0 = \operatorname{Var}[w]$; the valid bound is $\operatorname{Var}[w\varphi] \le \mathbb{E}[w^2]$).
  2. The lemma statement (lines 2243–2244) asserts that $C(\boldsymbol{c})$ depends *only* on the second moment $\mathbb{E}_{q_{\boldsymbol{c}}}[w^2]$. Because importance resampling normalizes by $Z_{\boldsymbol{c}} = \mathbb{E}_{q_{\boldsymbol{c}}}[w] > 0$, no bound of the form $C(\mathbb{E}[w^2]) / \sqrt{N}$ can hold uniformly as $Z_{\boldsymbol{c}} \to 0$.
- **Counterexample**: `Papers.arxiv_2607_13243.erratum_lem_3_4_variance_and_uniform_const` in [ErrataCounterexamples.lean](Papers/arxiv_2607_13243/ErrataCounterexamples.lean) exhibits both counterexamples on a 1D Euclidean fiber $\{1\} \times (1, 2] \subset \mathbb{R}^2$ with strictly positive weights ($w > 0$): $w \equiv 1$ with $\varphi = \pm 1$ gives $\operatorname{Var}[w\varphi] = 1 > 0 = \operatorname{Var}[w]$, and a family of normalized-$M_2$ ($M_2 = 1$) step weights with shrinking normalizing constant $Z \to 0$ breaks any universal bound $C(M_2)/\sqrt{N}$.
- **Formalization**: Repaired in `Papers.arxiv_2607_13243.resamplingTVConst` and `Papers.arxiv_2607_13243.tvDist_resampledLaw_le` in [ImportanceResampling.lean](Papers/arxiv_2607_13243/ImportanceResampling.lean), making the explicit dependence on $(Z_{\boldsymbol{c}}, \mathbb{E}[w^2])$ exact.

---

### 7. Omitted coarea Jacobian in Section 3.2.3 unnormalized marginal density

- **Location**: `Journal_of_Computational_and_Graphical_Statistics_template.tex:2478-2485` (`arXiv:2607.13243v1`).
- **Discrepancy**: Line 2480 defines $\tilde{\pi}_{\mathcal{C}}(\boldsymbol{c}) := \int_{\mathcal{M}_{\boldsymbol{c}}} \tilde{\pi}(\boldsymbol{\theta})\,d\boldsymbol{\theta}$, omitting the coarea Jacobian denominator $J_{\boldsymbol{\xi}}(\boldsymbol{\theta})$ required by Equation (6) and the coarea disintegration formula.
- **Counterexample**: `Papers.arxiv_2607_13243.erratum_sec3_2_3_omitted_jacobian` in [ErrataGeometryCounterexamples.lean](Papers/arxiv_2607_13243/ErrataGeometryCounterexamples.lean) proves for $\xi(\theta_0, \theta_1) = 2\theta_0$ on $[0, 1]^2$ that the true coarea marginal is $1/2$ whereas the Jacobian-free Hausdorff integral equals $1$.
- **Formalization**: `Papers.arxiv_2607_13243.unnormalizedMarginal` in [MarginalEstimator.lean](Papers/arxiv_2607_13243/MarginalEstimator.lean) includes the coarea Jacobian factor $J_{\boldsymbol{\xi}}(\boldsymbol{\theta})^{-1}$.

---

### 8. Omitted estimator factor in Theorem 3.2(i) invariant measure

- **Location**: `Journal_of_Computational_and_Graphical_Statistics_template.tex:2653-2665`, `2743-2749` (`arXiv:2607.13243v1`).
- **Discrepancy**: Theorem 3.2(i) states that the pseudo-marginal kernel $\widetilde{P}$ preserves $\Pi(d\boldsymbol{c}, dU) \propto \tilde{\pi}_{\mathcal{C}}(\boldsymbol{c})\,\mu_{N, \boldsymbol{c}}(dU)$. However, the Metropolis–Hastings acceptance probability uses the importance-sampling estimator $\widehat{\tilde{\pi}}_{\mathcal{C}}(\boldsymbol{c}, U)$ rather than $\tilde{\pi}_{\mathcal{C}}(\boldsymbol{c})$, so the stationary measure on the augmented space $\mathcal{C} \times E^N$ is $\widehat{\Pi}(d\boldsymbol{c}, dU) \propto \widehat{\tilde{\pi}}_{\mathcal{C}}(\boldsymbol{c}, U)\,\mu_{N, \boldsymbol{c}}(dU)\,d\boldsymbol{c}$ (whose $\boldsymbol{c}$-marginal is $\pi_{\mathcal{C}}$ by unbiasedness).
- **Counterexample**: `Papers.arxiv_2607_13243.erratum_thm_weak_tv_unweighted_not_invariant` in [ErrataCounterexamples.lean](Papers/arxiv_2607_13243/ErrataCounterexamples.lean) instantiates a continuous `PseudoMarginalAssumptions 2 1 2` model on $\Theta = [1, 2]^2 \subset \mathbb{R}^2$ ($\xi(\theta_0, \theta_1) = \theta_0$, uniform $[1, 2]$ fiber sampling, non-constant weight $w(\boldsymbol{c}, \boldsymbol{\theta}) = \max(1, \theta_0 + \theta_1)$) and proves that the unweighted probability measure $\Pi_0(d\boldsymbol{c}, dU) \propto \tilde{\pi}_{\mathcal{C}}(\boldsymbol{c})\,\mu_{2,\boldsymbol{c}}(dU)$ is not invariant under `pseudoMarginalKernel`.
- **Formalization**: Repaired in `Papers.arxiv_2607_13243.pseudoMarginalTarget`, `invariant_pseudoMarginalKernel`, and `map_fst_pseudoMarginalTarget_eq` in [PseudoMarginalKernel.lean](Papers/arxiv_2607_13243/PseudoMarginalKernel.lean).

---

### 9. Conditional fiber distribution and $k = 0$ bound in Theorem 3.2(iii)

- **Location**: `Journal_of_Computational_and_Graphical_Statistics_template.tex:2683-2713`, `2772-2845` (`arXiv:2607.13243v1`).
- **Discrepancy**:
  1. The total-variation inequality of Theorem 3.2(iii) is stated for every $k \ge 0$, yet at $k = 0$ an arbitrary initial augmented state $(\boldsymbol{c}_0, U_0)$ with $\boldsymbol{c}_0 \sim \pi_{\mathcal{C}}$ can still put deterministic or badly concentrated fiber samples $U_0$, yielding $d_{\mathrm{TV}}(\mathcal{L}(\boldsymbol{\theta}_0), \pi) > 0$ even when $d_{\mathrm{TV}}(\mathcal{L}(\boldsymbol{c}_0), \pi_{\mathcal{C}}) = 0$ and resampling with $N = 1$ from $\mu_{1, \boldsymbol{c}}$ is exact.
  2. The proof of Theorem 3.2(iii) conditions on $\boldsymbol{c}_k$ and applies Lemma 3.5 directly to $\widehat{\pi}_N(\cdot \mid \boldsymbol{c}_k)$, which requires $U_k \mid \boldsymbol{c}_k \sim \mu_{N, \boldsymbol{c}_k}$. For the coupled Markov chain $(\boldsymbol{c}_k, U_k)$ generated by the IA-PMCMC algorithm, MH acceptance/rejection couples $U_k$ with $\boldsymbol{c}_k$, so $\mathcal{L}(U_k \mid \boldsymbol{c}_k) \neq \mu_{N, \boldsymbol{c}_k}$ in general (only as $k \to \infty$ does $\mathcal{L}(\boldsymbol{\theta}_k) \to \pi$ in TV).
- **Counterexample**: `Papers.arxiv_2607_13243.erratum_thm_weak_tv_k0_and_coupled_conditional` in [ErrataCounterexamples.lean](Papers/arxiv_2607_13243/ErrataCounterexamples.lean) instantiates continuous `PseudoMarginalAssumptions 2 1 1` models on $\Theta = [1, 2]^2 \subset \mathbb{R}^2$ ($\xi(\theta_0, \theta_1) = \theta_0$, uniform $[1, 2]$ fiber sampling), proving both that for $w \equiv 1$ at $k = 0$ with $\rho_0 = \pi_{\mathcal{C}} \times \delta_{U_0}$ one has $d_{\mathrm{TV}}(\mathcal{L}(\boldsymbol{c}_0), \pi_{\mathcal{C}}) = 0$ and exact resampling while $d_{\mathrm{TV}}(\mathcal{L}(\boldsymbol{\theta}_0), \pi) = 2 > 0$, and that for $w(\boldsymbol{c}, \boldsymbol{\theta}) = \max(1, \theta_1)$ under Line 1 initialization of the IA-PMCMC algorithm ($\rho_0 = \rho_{\mathcal{C}} \otimes \mu_{1,\boldsymbol{c}}$) the $k = 1$ joint law satisfies $\rho_1 \neq (\rho_1.\mathrm{fst}) \otimes \mu_{1,\boldsymbol{c}}$ (falsifying the proof's step $U_k \mid \boldsymbol{c}_k \sim \mu_{N,\boldsymbol{c}_k}$).
- **Formalization**: [PseudoMarginalMCMC.lean](Papers/arxiv_2607_13243/PseudoMarginalMCMC.lean) formalizes the exact finite-$N$ TV bound for freshly resampled marginals (`tvDist_resampledMarginalLaw_le`), the stationary reconstruction identity `jointResamplingKernel_comp_pseudoMarginalTarget_eq`, the coupled $k$-step TV decomposition `tvDist_reconstructedChainLaw_le`, and the asymptotic convergence `tendsto_tvDist_reconstructedChainLaw_zero`.

---

### 10. HIV identifiable combination typo in Section 4.2 prose and Figure 5

- **Location**: `Journal_of_Computational_and_Graphical_Statistics_template.tex:3457`, `3493`, `3496` (`arXiv:2607.13243v1`).
- **Discrepancy**: Line 3347 (and filename `posterior_lambdaN_over_c.eps`) correctly identifies $\lambda N / c$ as an identifiable parameter combination for the HIV ODE model. Later, lines 3457, 3493, and 3496 print $\lambda c / N$, which is not invariant under the scaling symmetry $(\lambda, N) \mapsto (\alpha\lambda, N/\alpha)$ and is structurally non-identifiable.
- **Counterexample**: `Papers.arxiv_2607_13243.erratum_sec4_2_hiv_combination_typo` in [ErrataGeometryCounterexamples.lean](Papers/arxiv_2607_13243/ErrataGeometryCounterexamples.lean) exhibits two parameters in the Section 4.2 HIV prior parameter box that agree on $(\beta, \rho, \delta, c, \lambda N / c)$ while differing on $\lambda c / N$.
- **Formalization**: `Papers.arxiv_2607_13243.hivCombinationMap6` and `Papers.arxiv_2607_13243.hivCombinationMap9` in [ODECaseStudies.lean](Papers/arxiv_2607_13243/ODECaseStudies.lean) use the true combination $\lambda N / c$.

## Module Map

Root export module: [Papers/arxiv_2607_13243.lean](Papers/arxiv_2607_13243/).

| Module | Paper Section / Results | Main Declarations |
|---|---|---|
| [Identifiability.lean](Papers/arxiv_2607_13243/Identifiability.lean) | Sec. 2 (Definition 2.1, Eq. (3)), Sec. 3 intro (Eqs. (4)–(8)) | `ParametricODEModel`, `IsStructurallyGloballyIdentifiableCoord`, `IsStructurallyGloballyIdentifiable`, `IsStructurallyNonIdentifiableCoord`, `RationalCombinationMap`, `identifiableLevelSet`, `levelSetPoly`, `coareaJacobian`, `marginalPosteriorDensity`, `conditionalPosteriorDensity`, `lintegral_posterior_eq_lintegral_marginal` |
| [GenericIdentifiability.lean](Papers/arxiv_2607_13243/GenericIdentifiability.lean) | Sec. 2–3 intro (Eqs. (5)–(6), generic rank $q$) | `unnormalizedLikelihood`, `normalizedPosterior_div_eq_on_identifiableLevelSet`, `isStructurallyNonIdentifiableCoord_of_minor_det_ne_zero`, `exists_isStructurallyNonIdentifiableCoord_of_generic_rank_lt`, `volume_not_surjective_fderiv_eq_zero`, `lintegral_posterior_eq_lintegral_marginal_of_generic_rank` |
| [GeometricProposal.lean](Papers/arxiv_2607_13243/GeometricProposal.lean) | Sec. 3.1 (Eqs. (9)–(10)) | `tangentSpace`, `normalSpace`, `normalProj`, `normalProjMatrix`, `transCovOp`, `transCovMatrix`, `transProposalDensity`, `transProposalKernel` |
| [GeometricKernel.lean](Papers/arxiv_2607_13243/GeometricKernel.lean) | Sec. 3.1 (Algorithm 1, Eq. (11), Lemma 3.1, Eqs. (12)–(13), Algorithm 2) | `IsRattleTeleportStep`, `IsRattleTeleportNSteps`, `geoProposalKernel`, `geoAcceptProb`, `geoMCMCKernel`, `lem_mhgeo_isReversible`, `lem_mhgeo_invariant`, `iaGeometricProposalKernel`, `iaGeometricMCMCKernel` |
| [GeometricMCMC.lean](Papers/arxiv_2607_13243/GeometricMCMC.lean) | Sec. 3.1 (Theorem 3.1) | `restrictedTargetMeasure`, `restrictedGeoMCMCKernel`, `isDoeblinMinorized_restrictedGeoMCMCKernel`, `thm_geoergodic`, `thm_geoergodic_gaussian` |
| [MarginalEstimator.lean](Papers/arxiv_2607_13243/MarginalEstimator.lean) | Sec. 3.2 intro (Lemma 3.2, Eq. (14)), Sec. 3.2.1 | `unnormalizedMarginal`, `levelSetProposalMeasure`, `pseudoMarginalEst`, `pseudoMarginalEst_unbiased`, `uniformLevelSetDensity`, `uniformLevelSet_pseudoMarginalEst_unbiased` |
| [LocalGraph.lean](Papers/arxiv_2607_13243/LocalGraph.lean) | Sec. 3.2.2 (Lemma 3.3) | `partitionIndexEquiv`, `partitionEquiv`, `indepDeriv`, `depDeriv`, `priorSensitivityMatrix`, `exists_local_graph_of_regular`, `normDet_graphParam_eq_coareaJacobian_div_abs_det`, `lintegral_localGraph_eq` |
| [CoordinatePartition.lean](Papers/arxiv_2607_13243/CoordinatePartition.lean) | Sec. 3.2.2 (Lemma 3.4, Algorithm 3) | `rootFiber`, `rootCount`, `regularPartitionLocus`, `coordPartitionDensity`, `coordPartitionMeasure_eq_withDensity`, `ae_pos_coordPartitionDensity`, `coordPartitionOptionMeasure`, `algCoordPartitionWeight_simplified`, `algCoordPartitionEst_unbiased` |
| [CoordinatePartitionProposals.lean](Papers/arxiv_2607_13243/CoordinatePartitionProposals.lean) | Sec. 3.2.2 Examples 1–2 | `coordBox`, `boxUniformDensity`, `boxUniform_coordPartitionDensity_eq`, `indepGramMatrix`, `localGaussianCov`, `localGaussianDensity`, `isProbabilityMeasure_localGaussian`, `localGaussian_coordPartitionDensity_eq` |
| [ImportanceResampling.lean](Papers/arxiv_2607_13243/ImportanceResampling.lean) | Sec. 3.2.3 (importance resampling, Lemma 3.5, $L^2$ weight condition) | `normalizedImportanceWeight`, `resamplingMeasure`, `resampledLaw`, `resamplingTVConst`, `tvDist_resampledLaw_le_explicit`, `tvDist_resampledLaw_le`, `memLp_importanceWeight_of_integrable_sq_div` |
| [PseudoMarginalKernel.lean](Papers/arxiv_2607_13243/PseudoMarginalKernel.lean) | Sec. 3.2.3 (IA-PMCMC algorithm, Eq. (14)) | `iidFiberKernel`, `pseudoMarginalRefMeasure`, `pseudoMarginalEstimator`, `integral_pseudoMarginalEstimator_eq`, `variance_pseudoMarginalEstimator_eq`, `pseudoMarginalKernel`, `pseudoMarginalTarget`, `isReversible_pseudoMarginalKernel`, `invariant_pseudoMarginalKernel`, `map_fst_pseudoMarginalTarget_eq`, `reconstructedChainLaw`, `resampledMarginalLaw` |
| [PseudoMarginalMCMC.lean](Papers/arxiv_2607_13243/PseudoMarginalMCMC.lean) | Sec. 3.2.3 (Assumption 3.1, Theorem 3.2, uniform regularity corollary) | `tendsto_tvDist_pow_pseudoMarginalKernel_comp_zero`, `isHarrisRecurrent_pseudoMarginalKernel`, `tvDist_resampledMarginalLaw_le`, `jointResamplingKernel_comp_pseudoMarginalTarget_eq`, `tvDist_reconstructedChainLaw_le`, `tendsto_tvDist_reconstructedChainLaw_zero`, `PseudoMarginalAssumptions`, `thm_uniformlyRegular_foliation_ergodic` |
| [ODECaseStudies.lean](Papers/arxiv_2607_13243/ODECaseStudies.lean) | Sec. 4.1 (Eq. (1), SI model), Sec. 4.2 (HIV ODE model and prior box) | `siReducedModel`, `si_conservation`, `si_riccati_unique_on_Icc`, `siReducedModel_isStructurallyNonIdentifiableCoord`, `not_isStructurallyGloballyIdentifiable_siReducedModel`, `hivODEModel`, `hivCombinationMap6`, `hivCombinationMap9`, `hivODEModel_trajectory_unique`, `hivODEModel_isTrajectory_hivScale9` |
| [CaseStudies.lean](Papers/arxiv_2607_13243/CaseStudies.lean) | Sec. 4.2 (HIV minors & non-identifiability), joint witnesses | `hivODEModel_isObsEquivalentOn_of_combination9_eq`, `hiv9_minor_det_excl4_ne_zero`, `hivODEModel_isStructurallyNonIdentifiableCoord_4`, `not_isStructurallyGloballyIdentifiable_hivODEModel`, `exampleGeoErgodicGaussian`, `examplePseudoMarginal_convergence_and_ergodic` |
| [ErrataGeometryCounterexamples.lean](Papers/arxiv_2607_13243/ErrataGeometryCounterexamples.lean) | Formalization Notes 1–5, 7, 10 counterexamples | `erratum_def_noniden`, `erratum_lem_mhgeo_swapped_not_reversible`, `erratum_alg_IAGMCMC_order`, `erratum_lem_3_2_global_fiber`, `erratum_ex2_indepGram_singular`, `erratum_sec3_2_3_omitted_jacobian`, `erratum_sec4_2_hiv_combination_typo` |
| [ErrataCounterexamples.lean](Papers/arxiv_2607_13243/ErrataCounterexamples.lean) | Formalization Notes 6, 8, 9 counterexamples | `erratum_lem_3_4_variance_and_uniform_const`, `erratum_thm_weak_tv_unweighted_not_invariant`, `erratum_thm_weak_tv_k0_and_coupled_conditional` |
