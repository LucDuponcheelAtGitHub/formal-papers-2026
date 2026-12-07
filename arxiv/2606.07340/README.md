# Explicit Convergence Regions of PID-Damped Accelerated Gradient Methods in Nonconvex Optimization

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2606.07340v1` (*Explicit Convergence Regions of PID-Damped Accelerated Gradient Methods in Nonconvex Optimization*, `math.OC`, 2026) under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record mathematical inaccuracies in `autosam.tex` (`arXiv:2606.07340v1`) identified during formalization, together with compiling counterexamples and adjusted formulations.

### 1. Theorem 1 — Unclipped $\delta$-Interval (Section 3.2, Equations (19)–(20))

- **Compiled Location**: `autosam.tex`, lines 404–419 (Theorem 1, Equations (19)–(20)), and Appendix A.4, lines 726–740 (Equation (32)).
- **Statement in Paper**: Theorem 1 states that under parameters $(\alpha, \beta, \gamma)$ satisfying Equation (19), the relaxed system satisfies $\text{KYPC}(\mathbf{\hat{A}}, \mathbf{\hat{M}})$ when the relaxation parameter $\delta$ is chosen from the open interval in Equation (20):
  $$\delta \in \left(\max\left\{-1 - \beta,\; -\frac{2\gamma(1 + \beta)}{2\gamma + \alpha}\right\},\; 0\right).$$
- **Mathematical Issue**: While this interval is necessary and sufficient for Prerequisite 2 (strict Schur stability of $\mathbf{\hat{A}}$ when $\beta < 1$), Corollary 1 (Prerequisite 3) additionally requires the upper-left entry $r_1 = -(\gamma^2\lambda + 2\gamma\delta + \mu\delta^2)$ of $\mathbf{\hat{M}}$ to be nonnegative. As derived in Equation (32) of Appendix A.4, $r_1 \ge 0$ holds if and only if
  $$-\frac{\gamma(1 + \sqrt{1 - \mu\lambda})}{\mu} \le \delta \le -\frac{\lambda\gamma}{1 + \sqrt{1 - \mu\lambda}}.$$
  Because $-\frac{\lambda\gamma}{1 + \sqrt{1 - \mu\lambda}} < 0$ whenever $\mu, \lambda, \gamma > 0$, values of $\delta$ in the upper subinterval $\left(-\frac{\lambda\gamma}{1 + \sqrt{1 - \mu\lambda}}, 0\right)$ satisfy Equation (20) but yield $r_1 < 0$, violating Prerequisite 3 of $\text{KYPC}(\mathbf{\hat{A}}, \mathbf{\hat{M}})$.
- **Formalized Counterexample**: `Papers.arxiv_2606_07340.theorem1_paper_claim_counterexample` (`Papers/arxiv_2606_07340/SystemRelaxation.lean`) instantiates the quadratic objective $f(\boldsymbol{x}) = \frac{1}{2}\|\boldsymbol{x}\|^2$ on $\mathbb{R}^1$ (`SatisfiesGlobalRC f 0 1 1`, so $\mu = 1$, $\lambda = 1$) with $\alpha = 1/2$, $\beta = 0$, $\gamma = 1/2$, and $\delta = -1/4$. All parameter inequalities in Equation (19) hold and $\delta = -1/4 \in (-2/3, 0)$ lies in the interval of Equation (20), yet $r_1 = -1/16 < 0$, so `¬ SatisfiesRelaxedKYPC (1/2) 0 (1/2) (-1/4) 1 1`.
- **Formalization**: Intersecting the Jury Schur stability interval from Prerequisite 2 with the closed $r_1 \ge 0$ interval from Prerequisite 3 gives the exact necessary and sufficient interval for $\text{KYPC}(\mathbf{\hat{A}}, \mathbf{\hat{M}})$ (`theorem1_delta_iff` and `theorem1_param_range` in `Papers/arxiv_2606_07340/SystemRelaxation.lean`):
  $$\delta \in \left(\max\left\{-1 - \beta,\; -\frac{2\gamma(1 + \beta)}{2\gamma + \alpha}\right\},\; 0\right) \cap \left[-\frac{\gamma(1 + \sqrt{1 - \mu\lambda})}{\mu},\; -\frac{\lambda\gamma}{1 + \sqrt{1 - \mu\lambda}}\right].$$
  Using a closed lower bound for $r_1 \ge 0$ ensures the intersection remains non-empty at the boundary $\mu\lambda = 1$ (where $-\frac{\gamma(1+\sqrt{1-\mu\lambda})}{\mu} = -\frac{\lambda\gamma}{1+\sqrt{1-\mu\lambda}} = -\gamma/\mu$). Under Equation (19), this repaired interval is strictly non-empty, so the existence statement (`∃ δ, SatisfiesRelaxedKYPC α β γ δ μ lam`) in Theorem 1 remains valid.

### 2. Theorem 1 — Jury Step-3 Discrepancy and $\beta < 1$ Hypothesis (Section 3.2, Equation (19), Appendix A.4)

- **Compiled Location**: `autosam.tex`, lines 404–419 (Theorem 1, Equation (19)), and Appendix A.4, lines 720–729.
- **Mathematical Issue**: In Appendix A.4 (Jury step 3), the paper intersects $|\det(\mathbf{\hat{A}}_{2\times2})| < 1$ (i.e., $-1 - \beta < \delta < 1 - \beta$) with $\delta < 0$ and concludes $\beta \in (-1, 1)$. In fact, the intersection $-1 - \beta < \delta < \min\{0, 1 - \beta\}$ is non-empty for all $\beta > -1$; values $\beta \ge 1$ can still satisfy $\text{KYPC}(\mathbf{\hat{A}}, \mathbf{\hat{M}})$ provided $\delta < 1 - \beta$.
- **Formalization**: `Papers/arxiv_2606_07340/SystemRelaxation.lean` captures the unrestricted equivalence for arbitrary $\beta \in \mathbb{R}$ in `relaxedA_isSchurStable_iff_general` and `theorem1_delta_iff_general`, and restricts the biconditionals `theorem1_delta_iff` and `theorem1_param_range` to `hβ : β < 1` so that the Equivalence matches Equation (19).

## Source & Attribution

- **Title**: *Explicit Convergence Regions of PID-Damped Accelerated Gradient Methods in Nonconvex Optimization*
- **Author(s)**: Ailun Jian, Xun Li, Weigang Sun, Gaohang Yu
- **Copyright**: Copyright © 2026 Ailun Jian, Xun Li, Weigang Sun, Gaohang Yu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.07340 (`arXiv:2606.07340v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

- **`PaperLib/Optimization/Control/DiscreteKYP.lean`**: Reusable discrete-time Kalman–Yakubovich–Popov lemma (`Matrix.exists_isSymm_discreteKYP_iff`), strict positive-definite KYPC corollary (`Matrix.exists_posDef_discreteKYP_iff`), and strict contraction perturbation (`Matrix.exists_rho_lt_one_discreteKYP_of_exists_posDef`), proved unconditionally from `Mathlib`, `TauCeti`, and `PaperLib.Optimization.Control.DiscreteLyapunov.Stein`.
- **`Papers/arxiv_2606_07340.lean`**: Root umbrella module importing and re-exporting all paper modules.
- **`Papers/arxiv_2606_07340/Defs.lean`**: Global and local Regularity Conditions $\mathrm{RC}(\mu, \lambda, \epsilon)$, unified third-order PID-damped accelerated gradient recurrence (`gdParams`, `hbParams`, `nagParams`, `pidParams`, `pidTraj`), look-ahead Nesterov expansion (`nag_query_recurrence`), unrelaxed and relaxed state-space matrices (`sysA`, `sysB`, `sysC`, `sysD`, `relaxedA`, `relaxedB`, `relaxedC`, `relaxedD`), and exact trajectory correspondence (`relaxedTraj_eq_pidTraj`).
- **`Papers/arxiv_2606_07340/LyapunovStability.lean`**: Kronecker-decoupled LTI state-space dynamics (`pidStateTraj_kronecker_step`, `relaxedTraj_kronecker_step`), quadratic constraint (`lemma1_quad_constraint`), condition number $\kappa(\mathbf{P})$ (`condNum`) and Rayleigh quotient inequalities, linear convergence via LMI (`lemma2_stability`, `lemma2_relaxed_stability`), KYP lemma (`lemma3_kyp`), and KYPC corollary (`coro1_kypc`, `exists_rho_lt_one_of_strict_LMI`).
- **`Papers/arxiv_2606_07340/SystemRelaxation.lean`**: Modified quadratic constraint (`lemma4_relaxed_qc`), Jury Schur stability characterization of $\mathbf{\hat{A}}$ (`relaxedA_isSchurStable_iff`, `relaxedA_isSchurStable_iff_general`), KYP feasibility conditions (`theorem1_param_range`, `theorem1_delta_iff`, `theorem1_delta_iff_general`, `theorem1_paper_claim_counterexample`), and local RC initialization (`lemma5_local_rc_init`).
- **`Papers/arxiv_2606_07340/TransferFDI.lean`**: Explicit open-loop transfer function $H(z)$ (`lemma6_transfer_function`) and scalar frequency-domain quadratic polynomial equivalence (`theorem2_fdi_polynomial`).
- **`Papers/arxiv_2606_07340/ConvergenceRegions.lean`**: Explicit three-dimensional analytical convergence regions $\Omega_u$ and $\Omega_d$ (`fdiPoly_neg_of_inOmegaU`, `fdiPoly_neg_of_inOmegaD`), Heavy Ball $\gamma = 0$ boundary convergence (`hb_boundary_linear_convergence`), main convergence region theorem (`theorem3_analytical_convergence_region`), and the Section 5.2 ill-conditioned quadratic valley benchmark (`testQuadraticValley`, `testQuadraticValley_satisfiesGlobalRC`, `testQuadraticValley_phase_transition_witnesses`).

## Paper-to-Lean Result Correspondence

| Paper Reference (`autosam.tex`, `arXiv:2606.07340v1`) | Lean Declaration (`namespace Papers.arxiv_2606_07340`) | Module |
| --- | --- | --- |
| Definition 1 (Equation (2)) | `SatisfiesGlobalRC`, `SatisfiesLocalRC`, `SatisfiesGlobalRC.mul_le_one`, `SatisfiesLocalRC.norm_gradient_le` | `Defs.lean` |
| Unified PID recurrence & specializations (Equations (5)–(7)) | `PIDParams`, `gdParams`, `hbParams`, `nagParams`, `pidParams`, `pidQuery`, `pidTraj` | `Defs.lean` |
| LTI state-space model & matrices (Equations (8)–(10)) | `sysA`, `sysB`, `sysC`, `sysD`, `pidStateTraj_kronecker_step` | `Defs.lean`, `LyapunovStability.lean` |
| Lemma 1 (Equation (11)) | `qcMult`, `lemma1_quad_constraint`, `lemma1_quad_constraint_of_rc_ineq` | `Defs.lean`, `LyapunovStability.lean` |
| Lemma 2 (Equations (12), (31)) | `condNum`, `UnrelaxedLMIHolds`, `RelaxedLMIHolds`, `lemma2_stability`, `lemma2_relaxed_stability` | `LyapunovStability.lean` |
| Lemma 3 (Equations (13)–(14)) | `lemma3_kyp` (via `Matrix.exists_isSymm_discreteKYP_iff`) | `LyapunovStability.lean` |
| Corollary 1 | `SatisfiesKYPC`, `coro1_kypc`, `exists_rho_lt_one_of_strict_LMI` | `LyapunovStability.lean` |
| Look-ahead NAG reformulation (Equation (16)) | `nag_query_recurrence` | `Defs.lean` |
| Relaxed system matrices & trajectory (Equation (17)) | `relaxedA`, `relaxedB`, `relaxedC`, `relaxedD`, `relaxedTraj`, `relaxedTraj_eq_pidTraj`, `relaxedTraj_kronecker_step` | `Defs.lean`, `LyapunovStability.lean` |
| Lemma 4 (Equation (18)) | `relaxedR1`, `relaxedR2`, `relaxedQCMult`, `lemma4_relaxed_qc`, `lemma4_relaxed_qc_local` | `Defs.lean`, `SystemRelaxation.lean` |
| Jury Schur stability & Theorem 1 (Equations (19)–(20)) | `relaxedA_isSchurStable_iff`, `relaxedA_isSchurStable_iff_general`, `SatisfiesRelaxedKYPC`, `theorem1_param_range`, `theorem1_delta_iff`, `theorem1_delta_iff_general`, `theorem1_paper_claim_counterexample` | `SystemRelaxation.lean` |
| Lemma 5 (Equation (21)) | `localInitRadius`, `lemma5_local_rc_init` | `SystemRelaxation.lean` |
| Lemma 6 (Equations (22)–(23)) | `sysA11`, `sysA12`, `sysB1`, `transferH`, `lemma6_transfer_function` | `TransferFDI.lean` |
| Theorem 2 (Equations (24)–(25)) | `gamma2`, `gamma1`, `gamma0`, `fdiPoly`, `theorem2_fdi_polynomial` | `TransferFDI.lean` |
| Theorem 3 (Equations (26)–(27)) | `upperStepBound`, `discDelta`, `inOmegaU`, `inOmegaD`, `inOmega`, `fdiPoly_neg_of_inOmegaU`, `fdiPoly_neg_of_inOmegaD`, `hb_boundary_linear_convergence`, `theorem3_analytical_convergence_region` | `ConvergenceRegions.lean` |
| Section 5.2 Quadratic Valley Benchmark (Equation (28)) | `testQuadraticValley`, `testQuadraticValley_satisfiesGlobalRC`, `testQuadraticValley_phase_transition_witnesses` | `ConvergenceRegions.lean` |

## Scope & Verification Notes

- **Axioms**: Every declaration in `Papers.arxiv_2606_07340` and `PaperLib.Optimization.Control.DiscreteKYP` is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Scope**: All mathematical definitions, lemmas, propositions, theorems, and the Section 5.2 quadratic valley parameter benchmarks (Equation (28)) are formalized. Section 5 trajectory plots (Figures 2–4) are empirical numerical simulations rather than mathematical claims; see `## Formalization Notes` for the exact interval endpoint refinement and $\beta < 1$ adjustment in Theorem 1.
