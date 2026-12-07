# When Protection Hurts: A Cytokine Storm Theory of Supply Chain Overreaction (`arXiv:2610.33750v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Gurkirat Wadhwa**, *"When Protection Hurts: A Cytokine Storm Theory of Supply Chain Overreaction"*, `arXiv:2610.33750v1` (`math.OC`, 2026).

## Source & Attribution

- **Title**: *When Protection Hurts: A Cytokine Storm Theory of Supply Chain Overreaction*
- **Author**: Gurkirat Wadhwa (Industrial Engineering and Operations Research, IIT Bombay)
- **Copyright**: Copyright © 2026 Gurkirat Wadhwa (retained under the Creative Commons Attribution 4.0 International license)
- **Source**: https://arxiv.org/abs/2610.33750 (`arXiv:2610.33750v1`, `math.OC`, 2026-10-24)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — https://creativecommons.org/licenses/by/4.0/ (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original paper is provided without warranties of any kind, as set forth in Section 5 of the CC BY 4.0 legal code (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2610_33750.lean` and `Papers/arxiv_2610_33750/*.lean`) and accompanying documentation (`Papers/arxiv_2610_33750/README.md`) are an AI-generated formalization adapted and translated from the source preprint. No endorsement by, or affiliation with, the original author or copyright holder is implied.

## Mathematical Scope

Every mathematical definition, proposition, corollary, and theorem in the compiled paper (`arXiv:2610.33750v1`), together with analytical and certified numerical benchmarks corresponding to the single-firm and network experiments in Section 6, is formalized unconditionally in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external `megatheorem` axioms, and zero unproven conjecture assumptions.

## Overview of Formalized Results

1. **Single-Firm Protective Response & Cytokine Storm Model (`Defs.lean`)**:
   - Realized mitigated exogenous loss $L_D(R) = D e^{-\mu R}$ (`SupplyChainStorm.mitigatedLoss`), quadratic response-induced loss $L_R(R) = \theta R^2$ (`SupplyChainStorm.responseInducedLoss`), total loss $L(R) = D e^{-\mu R} + \theta R^2$ (`SupplyChainStorm.totalLoss`), the Cytokine Storm Index $\mathrm{CSI}(R) = \theta R^2 / D$ (`SupplyChainStorm.cytokineStormIndex`), and the Supply Chain Cytokine Storm regime $\mathrm{CSI}(R) > 1 \iff \theta R^2 > D$ (`SupplyChainStorm.IsCytokineStorm`, `SupplyChainStorm.isCytokineStorm_iff_lt_mul_sq`).
   - Optimal nonnegative response $R^\star$ (`SupplyChainStorm.optimalResponse`), closed-form critical storm threshold $R_c = \sqrt{D/\theta}$ (`SupplyChainStorm.criticalResponse`), proportional heuristic $R = \alpha D$ (`SupplyChainStorm.proportionalResponse`), and critical proportional gain $\alpha_c = 1/\sqrt{D\theta}$ (`SupplyChainStorm.criticalProportionalGain`).
2. **Single-Firm Optimization, Comparative Statics, and Storm Thresholds (`SingleFirmAnalysis.lean`)**:
   - **Strict convexity and unique optimal response (Proposition 1)**: strict convexity of $L(R)$ on $[0, \infty)$ and on $\mathbb{R}$ (`SupplyChainStorm.strictConvexOn_totalLoss`, `SupplyChainStorm.strictConvexOn_univ_totalLoss`), existence and uniqueness of the constrained minimizer $R^\star > 0$ (`SupplyChainStorm.existsUnique_minimizer_totalLoss`, `SupplyChainStorm.optimalResponse_pos`), equivalence with the first-order optimality condition $2\theta R^\star = \mu D e^{-\mu R^\star}$ (`SupplyChainStorm.isMinOn_totalLoss_iff_foc`, `SupplyChainStorm.optimalResponse_foc`), and the closed-form representation $R^\star = \frac{1}{\mu} W_0\!\left(\frac{\mu^2 D}{2\theta}\right)$ via the principal branch `Real.lambertW` (`SupplyChainStorm.optimalResponse_eq_lambertW`).
   - **Comparative statics (Proposition 2)**: explicit implicit-function-theorem strict derivatives $\partial R^\star / \partial D = \mu e^{-\mu R^\star} / (2\theta + \mu^2 D e^{-\mu R^\star}) > 0$ and $\partial R^\star / \partial \theta = -2 R^\star / (2\theta + \mu^2 D e^{-\mu R^\star}) < 0$, together with global strict monotonicity in $D$ and strict antitonicity in $\theta$ on $(0, \infty)$ (`SupplyChainStorm.hasStrictDerivAt_optimalResponse_D`, `SupplyChainStorm.hasStrictDerivAt_optimalResponse_theta`, `SupplyChainStorm.comparative_statics_optimalResponse`, `SupplyChainStorm.strictMonoOn_optimalResponse_D`, `SupplyChainStorm.strictAntiOn_optimalResponse_theta`).
   - **Critical thresholds and storm-free optimum (Propositions 3–4, Corollary 1)**: storm characterization $\mathrm{CSI}(R) > 1 \iff R > R_c$ for $R \ge 0$ (`SupplyChainStorm.isCytokineStorm_iff_gt_criticalResponse`), storm-free optimality $R^\star < R_c$ and $\mathrm{CSI}(R^\star) \le (2e)^{-1} < 1$ (`SupplyChainStorm.optimalResponse_lt_criticalResponse`, `SupplyChainStorm.cytokineStormIndex_optimalResponse_le`, `SupplyChainStorm.not_isCytokineStorm_optimalResponse`), proportional-heuristic storm onset $\alpha > \alpha_c$ (`SupplyChainStorm.isCytokineStorm_proportionalResponse_iff`), and certified numerical benchmarks for $D = 10, \mu = 0.30, \theta = 0.10$ (`SupplyChainStorm.optimalResponse_benchmark_bounds`, `SupplyChainStorm.proportional_heuristic_table_benchmark`).
3. **Network Contagion & Spectral Cascade Dichotomy (`Defs.lean`, `NetworkCascade.lean`)**:
   - Multi-firm loss $L(\mathbf{R}) = \sum_i (D_i e^{-\mu R_i} + \theta R_i^2)$ (`SupplyChainStorm.networkLoss`), network Cytokine Storm Index $\mathrm{CSI}(\mathbf{R}) = (\sum_i \theta R_i^2)/(\sum_i D_i)$ (`SupplyChainStorm.networkCSI`, `SupplyChainStorm.IsNetworkCytokineStorm`), behavioral fixed-point system $\mathbf{R} = \mathbf{b} + \beta A \mathbf{R}$ (`SupplyChainStorm.IsNetworkEquilibrium`, `SupplyChainStorm.networkEquilibrium`), and iterative dynamics $\mathbf{R}^{(0)} = 0$, $\mathbf{R}^{(t+1)} = \mathbf{b} + \beta A \mathbf{R}^{(t)}$ (`SupplyChainStorm.networkDynamics`).
   - **Network cascade dichotomy (Theorem 1)**: on canonical irreducible nonnegative matrices (`Matrix.IsIrreducible`) with spectral radius `Matrix.perronRoot`, for $\beta \rho(A) < 1$ ($\beta \ge 0$, $\mathbf{b} \ge 0$) the system admits a unique nonnegative solution $\mathbf{R}^\star = (I - \beta A)^{-1} \mathbf{b} = \sum_{k=0}^\infty \beta^k A^k \mathbf{b}$ and $\mathbf{R}^{(t)} \to \mathbf{R}^\star$ (`SupplyChainStorm.network_cascade_subcritical`); for $\beta \rho(A) \ge 1$ and any $\mathbf{b} \ge 0, \mathbf{b} \ne 0$, pairing with a strictly positive left Perron eigenvector (`SupplyChainStorm.exists_pos_left_eigenvector_dotProduct_networkDynamics`) yields divergence to $+\infty$ of the total network response $\sum_i R_i^{(t)}$, supremum norm $\|\mathbf{R}^{(t)}\|$, every individual firm's response $R_i^{(t)}$, and the network Cytokine Storm Index (`SupplyChainStorm.tendsto_sum_networkDynamics_atTop`, `SupplyChainStorm.tendsto_norm_networkDynamics_atTop`, `SupplyChainStorm.tendsto_apply_networkDynamics_atTop`, `SupplyChainStorm.tendsto_networkCSI_networkDynamics_atTop`, `SupplyChainStorm.eventually_isNetworkCytokineStorm_networkDynamics`), illustrated on an explicit connected three-firm network under both regimes and under a single-firm localized shock (`SupplyChainStorm.threeFirm_subcritical_converges`, `SupplyChainStorm.threeFirm_localized_shock_storm`).

## Section-to-Module Mapping

| Paper Section | Lean Module(s) |
|:--- |:--- |
| Section 3: Model (, Definitions 1–4, §3.2) | `Papers/arxiv_2610_33750/Defs.lean` |
| Section 4: Analysis (, Propositions 1–4, Corollary 1) | `Papers/arxiv_2610_33750/SingleFirmAnalysis.lean` |
| Section 5: Network Extension (, Theorem 1) | `Papers/arxiv_2610_33750/Defs.lean`, `Papers/arxiv_2610_33750/NetworkCascade.lean` |
| Section 6: Numerical Illustration and Discussion (, §6.1–§6.3) | `Papers/arxiv_2610_33750/SingleFirmAnalysis.lean`, `Papers/arxiv_2610_33750/NetworkCascade.lean` |
| Umbrella Export | `Papers/arxiv_2610_33750.lean` |
| Formalization notes (`None.`) | `## Formalization Notes` |
