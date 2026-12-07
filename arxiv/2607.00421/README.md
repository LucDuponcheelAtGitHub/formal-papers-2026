# Formalization of *When Self-Protection Backfires: Adaptive Contact Behavior Expands the Endemic Basin in an Addiction Model with Nonlinear Relapse*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

### Formalization Note 1: Parameter Box in Sentence 2 of Lemma `\ref{lem:m1pos}` (`arXiv:2607.00421v1` v1)

#### Source Location

- **Compiled source**: `adaptive_sar_model.tex` (`arXiv:2607.00421v1` v1), Section `\label{sec:general}`, Lemma `\label{lem:m1pos}` ("Mixing dominates behavior", Sentence 2).
- **Lean formalization**: [`ErratumLemM1Pos.lean`](Papers/arxiv_2607_00421/ErratumLemM1Pos.lean) (`lem_m1pos_counterexample_kappa_one`, `lem_m1pos_counterexample_baseline_kappa`, `repaired_lem_m1pos_uniform_regime`, `repaired_lem_m1pos_small_prevalence`), building on [`BifurcationComparison.lean`](Papers/arxiv_2607_00421/BifurcationComparison.lean) (`one_le_adaptiveBranchModifier_of_sufficient`, `one_lt_adaptiveBranchModifier_of_sufficient`).

#### Description of Discrepancy

In Lemma `\ref{lem:m1pos}`, Sentence 1 states the sufficient condition

$$\frac{2 K_{\max} L_p}{\kappa_u} \le \frac{c_0\, a (1 - \rho)}{a + \tilde{s}^*(a)}$$

for the behavioral mixing factor $M(a)$ to satisfy $M(a) \ge 1$ along the slow-manifold endemic branch $a \in (0, \bar{a})$. Sentence 1 is exact and proved unconditionally in `one_le_adaptiveBranchModifier_of_sufficient` (and strictly `1 < adaptiveBranchModifier p q a` for $b^a < b^s$ in `one_lt_adaptiveBranchModifier_of_sufficient`).

Sentence 2 of Lemma `\ref{lem:m1pos}` states that this conservative inequality holds throughout the parameter box $\tau \le 24$ days and $\beta \le 0.045$. That quantitative box claim is too wide for the conservative bound $2 K_{\max} L_p / \kappa_u$:

1. For the CRRA flow utility $u^s(C) = (b^s C - C^2)^{\gamma_u}$ with $c_0 = b^s / 2$, the static utility and strong-concavity modulus satisfy the exact rational identity
   $$\frac{2 u^s(c_0)}{\kappa_u} = \frac{c_0^2}{\gamma_u}$$
   (`two_mul_susceptibleStaticUtility_div_strongConcavity`). At the Table 1 baseline values ($b^s = 10$, $c_0 = 5$, $\gamma_u = 0.25$, $\delta = 0.9999$, $\gamma = 0.0027$) with $\tau = 24 \le 24$,
   $$\frac{2 K_{\max}(24)}{\kappa_u} = \delta\,\frac{c_0^2}{\gamma_u}\sum_{j=0}^{23} \bigl(\delta e^{-\gamma}\bigr)^j > 2{,}322.$$
2. Evaluating at $\beta = 0.045 \le 0.045$, the Table 1 epidemiological rates ($\gamma = 0.0027$, $\phi = 0.0044$, $\mu = 0.00015$, $\nu = 0.8$), $b^a = 6.67$ ($\rho = 0.667$), and the fold-region addicted fraction $a = 0.13 \in (0, \bar{a})$ ($\tilde{s}^*(0.13) = 351/722$, $s^*(0.13) = 27714/72200$, $\bar{a} \approx 0.431$):
   - The right-hand side is
     $$\frac{c_0\, a(1 - \rho)}{a + \tilde{s}^*(a)} = \frac{120{,}213}{342{,}200} \approx 0.351295.$$
   - Even at the baseline transmission scale $\kappa = 1/3$ (where the Table 1 rate $\beta_0 = 0.009$ gives $\beta_0 \kappa = 0.003\,\mathrm{day}^{-1}$), the global Lipschitz constant is $L_p^{\sup} \approx 0.0004902$ and the tighter interval Lipschitz constant satisfies $L_p(C^{s*}) \ge L_p(c_0) \approx 0.0001755$, giving
     $$\frac{2 K_{\max} L_p^{\sup}}{\kappa_u} > 1.13 > 0.3513, \qquad \frac{2 K_{\max} L_p(C^{s*})}{\kappa_u} > 0.40 > 0.3513$$
     (and even larger at $\kappa = 1$).
   - Note that the paper's main qualitative conclusion ($M(a) > 1$ near the fold and $\mathcal{R}_c^b < \mathcal{R}_c^{\mathrm{cl}}$) is unaffected: solving the first-order condition directly without the conservative bound $K_{\max}$ and without global Lipschitz linearization yields a small contact reduction $\Delta \ll c_0 - C_{\mathrm{crit}}^s$ and hence $M(a) > 1$.

#### Lean Counterexamples and Amended Statements

- **Compiling counterexamples on admissible parameters (`ErratumLemM1Pos.lean`)**:
  - `lem_m1pos_counterexample_kappa_one`: instantiates admissible `EpidemiologicalParams` and `BehavioralParams` at Table 1 values with $\kappa = 1$, $\beta = 0.045$, $\tau = 24$, and $a = 0.13 \in (0, \bar{a})$, proving strict violation of Sentence 2 for both `addictionProbLipschitzBound` ($L_p^{\sup}$) and `addictionProbIntervalLipschitz` ($L_p(C^{s*})$).
  - `lem_m1pos_counterexample_baseline_kappa`: proves the same strict violation at the Table 1 baseline scale $\kappa = 1/3$ ($\beta_0 \kappa = 0.003\,\mathrm{day}^{-1}$).
- **Amended parameter-regime theorems (`ErratumLemM1Pos.lean`)**:
  - `repaired_lem_m1pos_uniform_regime`: proves that whenever $b^a < b^s$ and
    $$\frac{2 K_{\max}(\tau)\,\beta\kappa}{\kappa_u} \le c_0^2\,\rho(1 - \rho),$$
    the sufficient inequality of Lemma `\ref{lem:m1pos}` holds uniformly across the entire endemic branch $a \in (0, \bar{a})$, yielding $M(a) > 1$ on $(0, \bar{a})$ and $\mathcal{R}_c^b < \mathcal{R}_c^{\mathrm{cl}}$.
  - `repaired_lem_m1pos_small_prevalence`: proves that whenever $b^a < b^s$ and
    $$\frac{2 K_{\max}(\tau)\,\beta\kappa(1 + \gamma/\mu)}{\kappa_u} < c_0^2\,(1 - \rho)(\rho + \gamma/\mu),$$
    the sufficient inequality holds on a non-empty right neighborhood $(0, a_0) \subseteq (0, \bar{a})$ of $a = 0^+$.

## Source & Attribution

- **Title**: *When Self-Protection Backfires: Adaptive Contact Behavior Expands the Endemic Basin in an Addiction Model with Nonlinear Relapse*
- **Author(s)**: Fabio Sanchez
- **Copyright**: Copyright © 2026 Fabio Sanchez (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.00421 (`arXiv:2607.00421v1` v1); arXiv math.DS (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Mathematical Overview & Scope

This directory contains a complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of the analytical results and finite-population CTMC foundation of Fabio Sanchez (`arXiv:2607.00421v1` v1; numerical continuation tables and Gillespie Monte Carlo simulations in §6.1–§6.5 are empirical), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms.

The formalization establishes:

1. **Calibrated Proportional-Mixing SAR Model & Mixing-Factor Collapse**:
   - The 3-compartment SAR population simplex $\Delta = \{(s, a, \tilde{s}) \in \mathbb{R}_{\ge 0}^3 : s + a + \tilde{s} = 1\}$, addiction-free equilibrium $\mathrm{afeState} = (1, 0, 0)$, nonlinear relapse/deterrence function $g(\tilde{s}) = \kappa / (1 + \nu \tilde{s})$, basic reproduction number $\mathcal{R}_0 = \beta\kappa / (\mu + \gamma)$, relapse reproduction number $\mathcal{R}_\varphi = \varphi / (\mu + \gamma)$, and turnover reproduction number $\mathcal{R}_\mu = \mu / (\mu + \gamma)$.
   - Calibration limit $\lim_{a \to 0^+} \lambda(c_0; 1, a, 0) / a = \beta\kappa$ under $\beta_{\mathrm{bio}} = \beta / c_a$ (`tendsto_forceOfAddiction_div_a_afe`) and exact algebraic factorization $\lambda(C^s; s, a, \tilde{s}) = \beta g(\tilde{s}) a \cdot M(C^s; s, a, \tilde{s})$ (`forceOfAddiction_eq_classical_mul_mixingFactor`) with strict static amplification $M(c_0; s, a, \tilde{s}) > 1$ whenever $b^a < b^s$ and $0 < a < 1$ (`one_lt_staticMixingFactor`).
2. **Finite-Horizon Behavioral Dynamic Program & Interior Optimality**:
   - Concave flow utility $u^s(C) = (b^s C - C^2)^{\gamma_u}$, closed-form geometric series formula for the addicted value function $V_k(a)$ (`addictedValue_eq_closedForm`), backward-induction Bellman operator `bellmanObj`, value ordering $V_k(a) < V_k(s)$ (`addictedValue_lt_susceptibleValue`), interior first-order optimality `bellman_foc_eq_zero`, strict positivity of optimal contact `optimalContact_pos_of_gammau_lt_one`, and weak and strict self-protective contact-reduction upper bounds $c_0 - C^{s*} \le 2 K_{\max} L_p / \kappa_u$ (`contactReduction_le`, with strict $<$ in `contactReduction_lt` when $C^{s*} < c_0$ and $a > 0$).
3. **Adaptive SAR ODE Well-Posedness, Invariance of $\mathcal{R}_0$, and Nonlinear Threshold Stability**:
   - Full coupled adaptive ODE vector field `adaptiveVectorField`, exact $O(a)$ contact-reduction and $O(a^2)$ force-of-addiction perturbation bounds (`optimalContact_reduction_le_linear`, `optimalContact_reduction_le_sq`, `forceOfAddiction_optimalContact_sub_static_le_sq`), local Lipschitz regularity `exists_lipschitzOnWith_adaptiveVectorField`, global flow construction via radial retraction `adaptiveLocalFlow`, and local positive invariance of $\Delta$ (`adaptiveLocalFlow_mem_simplex3`).
   - Explicit Jacobian `afeJacobianMatrix`, characteristic polynomial $\det(X I - J(1, 0, 0)) = (X + \mu)^2 (X - (\mu + \gamma)(\mathcal{R}_0 - 1))$ (`charpoly_afeJacobianMatrix_eq_R0`) proving complete invariance of $\mathcal{R}_0$ across all behavioral parameters, Fréchet differentiability `hasFDerivAt_adaptiveVectorField_afe`, full nonlinear local asymptotic stability with explicit exponential decay for $\mathcal{R}_0 < 1$ (`afeState_asymptoticallyStable_of_R0_lt_one`), and nonlinear instability along $\Delta$ for $\mathcal{R}_0 > 1$ (`afeState_unstable_of_R0_gt_one`).
4. **General Comparison Principle for the Saddle-Node Fold, Mixing-Form Dichotomy & Formalization note Repair**:
   - Exact algebraic equivalence along endemic equilibria $\mathcal{R}_0 = \mathcal{R}_{0,\mathrm{cl}}(a) / M(a)$ (`endemicBalance_iff`), general comparison principle proving that any behavioral modifier $M(a) \ge 1$ (with strict inequality at the minimizer) strictly lowers the saddle-node fold threshold $\mathcal{R}_0^* < \mathcal{R}_{0,\mathrm{cl}}^*$ (`foldThreshold_lt_classical`), non-unimodal branch counterexample (`nonunimodal_comparison_witness`), frequency-dependent vs. conditional proportional mixing dichotomy (`mixing_form_dichotomy`), critical contact threshold $C_{\mathrm{crit}}^s = c_0 (a \rho + \tilde{s}) / (a + \tilde{s})$ (`criticalSusceptibleContact`), and sufficient condition `one_lt_adaptiveBranchModifier_of_sufficient` establishing $M(a) > 1$ along the endemic branch.
   - Formalized counterexamples to the $\tau \le 24$, $\beta \le 0.045$ conservative box claim in Sentence 2 of Lemma `\ref{lem:m1pos}` (`lem_m1pos_counterexample_kappa_one`, `lem_m1pos_counterexample_baseline_kappa`) together with sharp repaired uniform and small-prevalence parameter-regime theorems (`repaired_lem_m1pos_uniform_regime`, `repaired_lem_m1pos_small_prevalence`); see `## Formalization Notes`.
5. **Castillo–Chavez–Song Center-Manifold Analysis at $\mathcal{R}_0 = 1$**:
   - Critical rate $\beta_c = (\mu + \gamma)/\kappa$, CCS coefficients $a_{\mathrm{CCS}} = a_{\mathrm{cl}} + (2\mu^2(\gamma+\mu)/\gamma^2) m_1$ and $b_{\mathrm{CCS}} = \kappa\mu/\gamma > 0$, null eigenvectors, second-order center-manifold normal-form Taylor expansion (`ccs_secondOrder_taylor`), quadratic $O(a^2)$ slow-manifold contact reduction (`adaptiveBranchContact_sub_le_sq`), exact right-hand branch slopes $M'(0^+) = 1 - \rho$ and $(\mathcal{R}_{\mathrm{cl}}/M)'(0^+) = -(\gamma^2/(2\mu^2(\mu+\gamma))) a_{\mathrm{CCS}}(1 - \rho)$, branch policy continuity under uniform second-derivative concavity (`continuousOn_branchOptimalContact_of_secondDeriv`), existence of sub-threshold ($\mathcal{R}_0 < 1$) endemic equilibria whenever $a_{\mathrm{CCS}} > 0$ (`exists_subthreshold_endemic_of_ccs_pos`), and a concrete backward-shift witness (`ccs_backward_shift_witness`).
6. **Contact-Elasticity Decomposition, Co-Movement Ordering, and Finite-Population CTMC**:
   - Contact-elasticity identity $(C^s / \lambda)(\partial\lambda / \partial C^s) = (a C^a + \tilde{s} C^r) / \bar{C} \in (0, 1)$ (`contactElasticity_eq`), optimal-policy mixing amplification (`one_lt_mixingFactor_optimalContact`), kernel co-movement ordering (`kernel_comovement_ordering`), and finite-population continuous-time Markov chain on $N_0 \Delta \cap \mathbb{Z}_{\ge 0}^3$: exact generator `ctmcGenerator` bridged to canonical `Matrix.IsMarkovGenerator`, `ProbabilityTheory.IsStochasticMatrix`, and `ProbabilityTheory.IsMatrixTransitionSemigroup`, Kolmogorov forward ODE `hasDerivAt_ctmcTransitionMatrix`, exact expected drift `ctmc_expected_drift_eq`, Kurtz mean-field convergence `tendsto_classicalCTMC_expected_drift`, and strict establishment-rate amplification `adaptiveInitJumpRate_gt_classical`.

---

## Module Structure & Source Correspondence

| Module | Paper Sections / Results | Main Declarations |
| --- | --- | --- |
| [`Model.lean`](Papers/arxiv_2607_00421/Model.lean) | §2.1–2.2, Lemma `lem:calib`, Lemma `lem:Mfactor` | `EpidemiologicalParams`, `BehavioralParams`, `simplex3`, `afeState`, `basicReprodNum`, `forceOfAddiction`, `tendsto_forceOfAddiction_div_a_afe`, `mixingFactor`, `forceOfAddiction_eq_classical_mul_mixingFactor`, `one_lt_staticMixingFactor` |
| [`DynamicProgram.lean`](Papers/arxiv_2607_00421/DynamicProgram.lean) | §3.1–3.4, Appendix A | `flowUtility`, `addictedValue`, `addictedValue_eq_closedForm`, `bellmanObj`, `susceptibleValue`, `optimalContact`, `addictedValue_lt_susceptibleValue`, `bellman_foc_eq_zero`, `contactReduction_le`, `contactReduction_lt` |
| [`AdaptiveSystem.lean`](Papers/arxiv_2607_00421/AdaptiveSystem.lean) | §2.3, §4.1 ($O(a)$ & $O(a^2)$ bounds) | `adaptiveEffectiveRate`, `adaptiveVectorField`, `adaptiveVectorField_coord_sum`, `adaptiveVectorField_afe`, `optimalContact_reduction_le_linear`, `optimalContact_reduction_le_sq`, `forceOfAddiction_optimalContact_sub_static_le_sq` |
| [`PolicyLipschitz.lean`](Papers/arxiv_2607_00421/PolicyLipschitz.lean) | §4.1 (transition sensitivity) | `coordCLM`, `reducingFn_sub_abs_le`, `addictionProb_x_sub_abs_le`, `addictionProbIntervalLipschitz_x_sub_abs_le` |
| [`LocalFlowInvariance.lean`](Papers/arxiv_2607_00421/LocalFlowInvariance.lean) | §2.3, §4.1 (flow & invariance of $\Delta$) | `exists_lipschitzOnWith_adaptiveEffectiveRate`, `exists_lipschitzOnWith_adaptiveVectorField`, `adaptiveLocalFlow`, `hasDerivAt_adaptiveLocalFlow`, `adaptiveLocalFlow_mem_simplex3` |
| [`ThresholdStability.lean`](Papers/arxiv_2607_00421/ThresholdStability.lean) | §4.1, Theorem `thm:R0` | `afeJacobianMatrix`, `charpoly_afeJacobianMatrix`, `charpoly_afeJacobianMatrix_eq_R0`, `hasFDerivAt_adaptiveVectorField_afe`, `afeState_asymptoticallyStable_of_R0_lt_one`, `afeState_unstable_of_R0_gt_one` |
| [`BifurcationComparison.lean`](Papers/arxiv_2607_00421/BifurcationComparison.lean) | §5.1–5.3, Lemma `lem:branch`, Theorem `thm:general`, Corollary `cor:dichotomy`, Lemmas `lem:delta`, `lem:m1pos` (Sentence 1) | `reformedBranch`, `susceptibleBranch`, `maxAddictedPrevalence`, `classicalBranchCurve`, `endemicBalance_iff`, `foldThreshold`, `classicalFoldThreshold`, `foldThreshold_lt_classical`, `mixing_form_dichotomy`, `criticalSusceptibleContact`, `adaptiveBranchModifier`, `one_lt_adaptiveBranchModifier_of_sufficient` |
| [`CenterManifoldExpansion.lean`](Papers/arxiv_2607_00421/CenterManifoldExpansion.lean) | §5.4 (`\ref{subsec:ccs}`, Eq. `\eqref{eq:ccs}`) | `criticalBeta`, `classicalCCS_a`, `adaptiveCCS_a`, `adaptiveCCS_b`, `ccsRightEigenvector`, `ccsLeftEigenvector`, `afeJacobianCLM_ccsRightEigenvector`, `ccs_secondOrder_taylor` |
| [`BranchSlopeCCS.lean`](Papers/arxiv_2607_00421/BranchSlopeCCS.lean) | §5.4 (`\ref{subsec:ccs}`, Eq. `\eqref{eq:ccs}`) | `branchContact_sub_le_sq_of_le_beta`, `adaptiveBranchContact_sub_le_sq`, `tendsto_adaptiveBranchModifier_deriv_zero`, `tendsto_adaptiveBranchCurve_deriv_zero` |
| [`BranchContinuityCCS.lean`](Papers/arxiv_2607_00421/BranchContinuityCCS.lean) | §5.4 (`\ref{subsec:ccs}` continuity) | `continuousOn_branchOptimalContact_of_secondDeriv` |
| [`SubthresholdBranchBounds.lean`](Papers/arxiv_2607_00421/SubthresholdBranchBounds.lean) | §5.4 (`\ref{subsec:ccs}` uniform bounds) | `uniform_branchContact_sub_sq`, `subthreshold_branchModifier_lower`, `subthreshold_secondDeriv_bound` |
| [`SubthresholdEndemicCCS.lean`](Papers/arxiv_2607_00421/SubthresholdEndemicCCS.lean) | §5.4 (`\ref{subsec:ccs}` equilibrium existence) | `adaptiveVectorField_branchState_eq_zero`, `exists_subthreshold_endemic_of_ccs_pos`, `ccs_backward_shift_witness` |
| [`ErratumLemM1Pos.lean`](Papers/arxiv_2607_00421/ErratumLemM1Pos.lean) | Lemma `lem:m1pos` (Sentence 2 formalization note & repairs) | `valueDiffUpperBound_eq_geomSum`, `two_mul_susceptibleStaticUtility_div_strongConcavity`, `lem_m1pos_counterexample_kappa_one`, `lem_m1pos_counterexample_baseline_kappa`, `repaired_lem_m1pos_uniform_regime`, `repaired_lem_m1pos_small_prevalence` |
| [`MechanismAndStochastic.lean`](Papers/arxiv_2607_00421/MechanismAndStochastic.lean) | §6.5, §7, §7.1 | `contactElasticity`, `contactElasticity_eq`, `frequencyForceOfAddiction`, `proportional_mixing_static_premium`, `one_lt_mixingFactor_optimalContact`, `kernel_comovement_ordering`, `CTMCState`, `ctmcGenerator`, `isMarkovGenerator_ctmcGenerator`, `ctmcTransitionMatrix`, `isStochasticMatrix_ctmcTransitionMatrix`, `isMatrixTransitionSemigroup_ctmcTransitionMatrix`, `hasDerivAt_ctmcTransitionMatrix`, `ctmc_expected_drift_eq`, `tendsto_classicalCTMC_expected_drift`, `adaptiveInitJumpRate_gt_classical` |
| [`arxiv-2607.00421.lean`](Papers/arxiv_2607_00421/) | Root export umbrella | Re-exports all fourteen formalization modules |
