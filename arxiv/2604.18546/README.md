# Wasserstein Distributionally Robust Risk-Sensitive Estimation via Conditional Value-at-Risk

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **arXiv:2604.18546v2** (*Wasserstein Distributionally Robust Risk-Sensitive Estimation via Conditional Value-at-Risk*, by Feras Al Taha and Eilyan Bitar), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Wasserstein Distributionally Robust Risk-Sensitive Estimation via Conditional Value-at-Risk*
- **Author(s)**: Feras Al Taha, Eilyan Bitar
- **Copyright**: Copyright © 2026 Feras Al Taha, Eilyan Bitar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.18546 (`arXiv:2604.18546v2`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Scope

The paper studies the estimation of an unknown signal $\bm{x} \in \mathbb{R}^n$ from an observation vector $\bm{y} \in \mathbb{R}^m$ using an affine estimator $\psi(\bm{y}) = A\bm{y} + b$ ($A \in \mathbb{R}^{n \times m}$, $b \in \mathbb{R}^n$) under distributional ambiguity. Letting $\bm{z} := (\bm{x}, \bm{y}) \in \mathbb{R}^{n+m}$ and $\mathcal{M}(\mathbb{R}^d)$ denote the space of Borel probability measures on $\mathbb{R}^d$ with finite second moments, the ambiguity set is the type-2 Wasserstein ball
$$
\mathcal{P} := \big\{ P \in \mathcal{M}(\mathbb{R}^d) \;\big|\; W_2(P, P_0) \le r \big\}
$$
of radius $r \ge 0$ centered at a nominal distribution $P_0 \in \mathcal{M}(\mathbb{R}^d)$. Performance is evaluated by the worst-case Conditional Value-at-Risk (CVaR) at risk level $\alpha \in (0, 1]$ of the squared error loss $\ell_\psi(\bm{z}) := \|\bm{x} - \psi(\bm{y})\|^2$:
$$
\inf_{\psi \in \mathcal{A}} \sup_{P \in \mathcal{P}} \mathrm{CVaR}_P^\alpha\big(\ell_\psi(\bm{z})\big).
$$

**Formalization scope**:
- **Formalized in full (Sections 2, 3, and Appendix A)**: Every formal definition, regularity assumption, theorem, and deferred proof in the paper is formalized in Lean 4 using standard axioms (`propext`, `Classical.choice`, `Quot.sound`):
  1. **Problem formulation (Section 2)**: Type-2 Wasserstein distance and ambiguity ball (`Formulation.lean`).
  2. **General Wasserstein strong duality & Assumption 1 (Section 3.1)**: Regularity condition `SatisfiesAssumption1` and type-2 Wasserstein expectation strong duality for upper semicontinuous losses (`WassersteinDuality.lean`).
  3. **Worst-case CVaR strong duality (Section 3.1, Theorem 1)**: Two-dimensional convex dual reformulation of $\sup_{P \in \mathcal{P}} \mathrm{CVaR}_P^\alpha(\ell(\bm{z}))$ (`StrongDuality.lean`).
  4. **Quadratic worst-case CVaR strong duality (Section 3.1, Theorem 2 & Appendix A.1)**: Closed-form Moreau envelope over the positive-definite pencil domain $\Gamma := \{\gamma \ge 0 \mid \gamma I - Q \succ 0\}$ and convex dual reformulation for possibly nonconvex quadratic losses $\bm{z}^\top Q \bm{z} + 2 q^\top \bm{z}$ (`QuadraticDuality.lean`).
  5. **Semidefinite programming reformulation (Section 3.2, Theorem 3 & Appendix A.2)**: Exact equivalence with a tractable semidefinite program via two-step Schur complement decompositions when $P_0$ is uniformly supported on $\{z_1, \dots, z_N\} \subseteq \mathbb{R}^{n+m}$ (`SDPReformulation.lean`).
- **Non-formalized empirical sections**: Section 1 provides introductory motivation and literature context, Section 4 evaluates the SDP numerically on PJM wholesale electricity market price and load data, and Section 5 provides concluding remarks.

## Module Structure & Source Correspondence

All declarations live in `namespace Papers.arxiv_2604_18546` and are re-exported by the umbrella module [`Papers/arxiv-2604.18546.lean`](Papers/arxiv_2604_18546/).

| Module | Source Reference (`arXiv:2604.18546v2`) | Key Formalized Contents |
|:--- |:--- |:--- |
| [`Formulation.lean`](Papers/arxiv_2604_18546/Formulation.lean) | Section 2 (Problem Formulation), Definitions 1–2, Eqs. (1)–(4) | `concatVec`, `fstVec`, `sndVec`, `IsFiniteSecondMomentProb`, `wasserstein2DistSq`, `wasserstein2Dist`, `wasserstein2Ball`, `AffineEstimator`, `squaredErrorLoss`, `cvar`, `cvar_eq_rvExpectedShortfall`, `cvar_one_eq_integral`, `worstCaseCVaR`, `drRiskSensitiveEstOpt` |
| [`WassersteinDuality.lean`](Papers/arxiv_2604_18546/WassersteinDuality.lean) | Section 3.1 (Dual Reformulation of Worst-Case CVaR), Assumption 1 | `SatisfiesAssumption1`, uniform moment/expectation bounds, `exists_dual_le_sSup_integral_wasserstein2Ball` |
| [`StrongDuality.lean`](Papers/arxiv_2604_18546/StrongDuality.lean) | Section 3.1, Theorem 1 (Strong Duality), Eqs. (5)–(6) | `dualConjugatePhi`, `cvarDualObj`, `cvar_le_cvarDualObj`, `worstCaseCVaR_le_cvarDualObj`, `cvar_strong_duality` |
| [`QuadraticDuality.lean`](Papers/arxiv_2604_18546/QuadraticDuality.lean) | Section 3.1, Theorem 2 (Quadratic Worst-Case CVaR Strong Duality), Eqs. (7)–(8), Appendix A.1 | `quadLoss`, `quadLoss_satisfiesAssumption1`, `pencilMatrix`, `quadDualDomain`, `quadDualIntegrand`, `quadDualOptValue`, `dualConjugatePhi_eq_of_mem_quadDualDomain`, `convexOn_cvar_quadDualIntegrand`, `cvar_quad_strong_duality` |
| [`SDPReformulation.lean`](Papers/arxiv_2604_18546/SDPReformulation.lean) | Section 3.2, Theorem 3 (SDP Reformulation), Eqs. (9a)–(9c), Appendix A.2 | `estimatorBlockMatrix`, `squaredErrorLoss_eq_quadLoss_add`, `sdpLmiOne`, `sdpLmiOne_posDef_iff`, `sdpLmiTwo`, `sdpLmiTwo_posSemidef_iff`, `sdpObj`, `IsSdpFeasible`, `sdpOptValue`, `isSdpFeasible_nonempty`, `bddBelow_sdpObj`, `drRiskSensitiveEstOpt_eq_sdpOptValue`, `exists_nondegenerate_sdp_feasible_witness` |

## Verification

To build and verify the formalization from the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2604_18546'
lake exe axioms --module 'Papers.arxiv_2604_18546'
```
