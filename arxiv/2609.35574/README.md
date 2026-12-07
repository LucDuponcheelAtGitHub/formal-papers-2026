# Quantitative Stability, Coercivity and Uniqueness of Optimal Transport Plans

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source paper: William Ford, *Quantitative Stability, Coercivity and Uniqueness of Optimal Transport Plans*, `arXiv:2609.35574v1`.

1. **Theorem 4.2 (Arbitrary marginal coercivity) — missing $0 < R_{\mathcal{Y}}$ hypothesis for the stated constant**
   - **Compiled claim**: Theorem 4.2 assumes $\mathcal{X}, \mathcal{Y} \subset \mathbb{R}^d$ ($d \ge 2$) are compact and convex and states $W_q(\gamma_0, \gamma_1) \le C \bigl(|\int \langle x, y\rangle\,d(\gamma_0 - \gamma_1)| + R_{\mathcal{Y}} W_1(\rho_0, \rho_1) + R_{\mathcal{X}} W_1(\mu_0, \mu_1)\bigr)^{\theta / (q(1+\theta))}$ with $C^q = D_{\mathcal{X}}^{q-1+1/(1+\theta)} R_{\mathcal{Y}}^{-\theta/(1+\theta)} + D_{\mathcal{Y}}^q (1 + c_d M R_{\mathcal{X}}^{d-1+\theta}) (D_{\mathcal{Y}} R_{\mathcal{X}})^{-\theta/(1+\theta)}$, obtained in the final unnumbered display of the proof of Theorem 4.2 by absorbing $D_{\mathcal{X}}^{q-1} W_1(\rho_0, \rho_1)$ via $R_{\mathcal{Y}}^{-\theta/(1+\theta)} (R_{\mathcal{Y}} W_1(\rho_0, \rho_1))^{\theta/(1+\theta)}$.
   - **Counterexample (`Papers.arxiv_2609_35574.erratum_thm4_2_singleton_zero` in `Errata.lean`)**: On $\mathbb{R}^2$, take $\mathcal{X} = \overline{B}_1(0)$ and the singleton $\mathcal{Y} = \{0\}$ (so $R_{\mathcal{Y}} = 0$ and $D_{\mathcal{Y}} = 0$), with $\rho_0 = \mathrm{planarUnitDiskProb}$ ($M = 1, \theta = 1$), $\rho_1 = \delta_{e_0}$, $\mu_0 = \mu_1 = \delta_0$, and $\gamma_1 = \rho_1 \otimes \mu_1 \in \Pi(\rho_1, \mu_1)$. All standing and local assumptions of Theorem 4.2 hold, yet the final unnumbered display in the proof of Theorem 4.2 divides by $R_{\mathcal{Y}}^{\theta/(1+\theta)} = 0$, both the paper's bracket $|\int \langle x, y\rangle\,d(\gamma_0 - \gamma_1)| + R_{\mathcal{Y}} W_1(\rho_0, \rho_1) + R_{\mathcal{X}} W_1(\mu_0, \mu_1)$ and its constant evaluate to $0$, while $W_q(\gamma_0, \gamma_1) > 0$ for every $q \ge 1$.
   - **Adjusted formulation (`planW_optimalPlan_le_arbMarginalCoercivity` in `PlanCoercivity.lean`)**: Adding `0 < setRadius Y` ($R_{\mathcal{Y}} > 0$) preserves the exact paper constant and bound (while `planW_le_introCoercivity` / `planW_two_le_introCoercivity` hold unconditionally for all compact $\mathcal{X}, \mathcal{Y}$).

2. **Theorem 4.8 (Bi-marginal stability of optimal plans) — missing $0 < D_{\mathcal{Y}}$ hypothesis for the stated constant and pre-coercivity step**
   - **Compiled claim**: Theorem 4.8 states $W_q(\gamma_{\rho_0 \to \mu_0}, \gamma_{\rho_1 \to \mu_1}) \le C(W_1(\rho_0, \rho_1) + W_1(\mu_0, \mu_1))^{\theta / (q(1+\theta))}$ where $C = 2 \max(D_{\mathcal{X}}, D_{\mathcal{Y}})^{\theta / (q(1+\theta))} C'$ and $C'$ is the constant from Theorem 4.2 with $R_{\mathcal{X}}, R_{\mathcal{Y}}$ replaced by $D_{\mathcal{X}}, D_{\mathcal{Y}}$; the proof translates $\mathcal{X}, \mathcal{Y}$ so $0 \in \mathcal{X}' \cap \mathcal{Y}'$ and applies Theorem 4.2 in the intermediate pre-coercivity inequality in the proof of Theorem 4.8.
   - **Counterexample (`Papers.arxiv_2609_35574.erratum_thm4_7_singleton_target` in `Errata.lean`)**: On $\mathbb{R}^2$, for any $y_0 \in \mathbb{R}^2$, take $\mathcal{X} = \overline{B}_1(0)$ and $\mathcal{Y} = \{y_0\}$ ($D_{\mathcal{Y}} = 0$), $\rho_0 = \mathrm{planarUnitDiskProb}$ ($M = 1, \theta = 1$), $\rho_1 = \delta_{e_0}$, $\mu_0 = \mu_1 = \delta_{y_0}$, and $\gamma_1 = \rho_1 \otimes \mu_1$. Then all stated hypotheses of Theorem 4.8 hold, yet the paper's constant $C$ evaluates to $0$ (via $D_{\mathcal{Y}}^{-\theta/(1+\theta)}$ at $D_{\mathcal{Y}} = 0$) while $W_q(\gamma_{\rho_0 \to \mu_0}, \gamma_1) > 0$. Furthermore, after the proof's translation to $0 \in \mathcal{X}' \cap \mathcal{Y}' = \overline{B}_1(0) \cap \{0\}$, the entire bracket in the intermediate pre-coercivity inequality vanishes while $W_q(\gamma_0', \gamma_1') > 0$, so no finite constant makes that intermediate inequality valid when $D_{\mathcal{Y}} = 0$.
   - **Adjusted formulation (`planW_optimalPlan_le_preCoercivity` and `planW_optimalPlan_le_biMarginalStability` in `MapAndPlanStability.lean`, plus `planW_optimalPlan_le_introPlanStability`, `planW_two_optimalPlan_le_introPlanStability`, and `planW_optimalPlan_le_biMarginalStability_alt` in `KantorovichStrongConvexity.lean`)**: Guarding Theorem 4.8 and its intermediate pre-coercivity inequality with `0 < Metric.diam Y` ($D_{\mathcal{Y}} > 0$) preserves the paper's exact constant and proof; alternatively, Introduction Plan Stability and Appendix A.1 (`planW_optimalPlan_le_biMarginalStability_alt`) establish bi-marginal plan stability unconditionally even when $D_{\mathcal{Y}} = 0$.

## Source & Attribution

- **Title**: *Quantitative Stability, Coercivity and Uniqueness of Optimal Transport Plans*
- **Author(s)**: William Ford
- **Copyright**: Copyright © 2026 William Ford (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.35574 (`arXiv:2609.35574v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete Lean 4 formalization of `arXiv:2609.35574v1`, proved strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`). All paper declarations live inside `namespace Papers.arxiv_2609_35574` and build directly on canonical `Mathlib`, `TauCeti`, and paper-independent `PaperLib` carriers:

- `PaperLib/MeasureTheory/OptimalTransport/BrenierMcCann.lean`: Brenier--McCann quadratic optimal transport theorem and planar unit-disk Ahlfors regularity.
- `PaperLib/Analysis/Sobolev/OptimalPoincare/{Interval,PlanarBisection,ConvexDomain}.lean`: 1D interval Poincaré inequality, Payne--Weinberger planar bisection, and convex-domain $L^1$--$W^{1,1}$ Poincaré inequality.

## Module Map

- `Papers/arxiv_2609_35574.lean`: Top-level umbrella re-exporting all 15 paper modules.
- `Defs.lean`: Euclidean carrier `Euc`, `setRadius`, `unitBallVol`, `quantRegConst`, `planExp`, upper Ahlfors regularity `IsUpperAhlforsMeasure` ($A(M, \theta)$), and supported probability measures `IsSupportedProbOn`.
- `OptimalPlans.lean`: Marginal $r$-Wasserstein distance `marginalW`, Kantorovich--Rubinstein Lipschitz comparison, quadratic optimality `IsQuadraticOptimalPlan`, and unique `optimalPlan` / `optimalMap` under $A(M, \theta)$.
- `PlanDistance.lean`: Plan $q$-Wasserstein distance `planW`, coupling characterization, Monge graph-plan $L^q(\rho)$ comparison, `optimalPlanDiam`, and translation invariance.
- `FenchelGap.lean`: Local subgradient oscillation `subgradOsc`, extended/real Fenchel gaps `efenchelGap`/`fenchelGap`, and Lemma 2.4 (`norm_sub_le_subgradOsc_add_fenchelGap_div`).
- `DualPotentials.lean`: Restricted conjugate `dualConj`, `IsRestrictedBrenierPair`, `semidualFunctional`, `semidualMin`, `kantorovichFunctional`, and `jensenDivergence`.
- `PlanCoupling.lean`: Disintegrated coupling `coupledPlan` ($\pi_\beta$) and Lemma 2.5 in the common-subgradient and Fenchel-gap regimes.
- `QuantitativeRegularity.lean`: Half-ball integral Lemma 2.1, Theorem 2.2 ($L^q$ subgradient oscillation regularity under $A(M, \theta)$), and Remark 2.3 sharpness example.
- `QuantitativeUniqueness.lean`: Theorem 3.1 (`optimalPlanDiam_le_quantUnique`), Remark 3.2 and Introduction quantitative uniqueness, and Theorem 3.3 same-subgradient plan control.
- `PlanCoercivity.lean`: Lemma 4.1, Theorem 4.2 arbitrary-marginal coercivity (with sharp boundary guard $0 < R_{\mathcal{Y}}$), Remark 4.3 and Introduction coercivity, and Theorem 4.4 almost-regular coercivity.
- `MapAndPlanStability.lean`: Theorem 4.5 map coercivity, Theorem 4.6 and Introduction map stability, and Theorem 4.8 (with sharp boundary guard $0 < D_{\mathcal{Y}}$) and Introduction bi-marginal plan stability.
- `KantorovichStrongConvexity.lean`: Appendix A.1 alternative plan stability without $D_{\mathcal{Y}} > 0$, Section A.2 convexity/Lipschitz/Gâteaux differentiability of $\mathcal{K}_\rho$, and Theorem A.1 strong convexity of $\mathcal{K}_\rho$.
- `SharpnessUniqueness.lean`: Support-distance lower bounds on `planW`, collapsing construction on $[-1, 1]^d$, Proposition 5.1, and exponent optimality for Theorems 3.1 and 3.3.
- `MultiscaleStabilityExample.lean`: Explicit multiscale cell construction $\rho, \mu_0, \mu_n, T_n^{\mathrm{sub}}$ and optimal/suboptimal plan properties.
- `SharpnessStability.lean`: Affine embedding into arbitrary compact convex sets with nonempty interior, Proposition 5.2, Proposition 5.3, and exponent optimality for Theorems 4.2, 4.4, 4.6, and 4.8.
- `Errata.lean`: Compiling $\mathbb{R}^2$ counterexamples demonstrating the necessity of the singleton-target boundary guards in Theorems 4.2 and 4.8, plus a simultaneous planar-disk non-vacuity instantiation of all main theorems.

## Scope

All declarations in `Papers/arxiv_2609_35574/` and the companion `PaperLib/` leaves depend solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`, zero external axioms, and zero unproved hypotheses. Two singleton-target edge cases in Theorems 4.2 and 4.8 of the source paper (`R_Y > 0` and `D_Y > 0`) are guarded in the corresponding theorem statements and proved sharp in `Errata.lean` and `## Formalization Notes`.
