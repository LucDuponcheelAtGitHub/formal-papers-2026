# Formalization of `arXiv:2601.22849`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

**Title:** Robust Rigid Body Assembly via Contact-Implicit Optimal Control with Exact Second-Order Derivatives
**Authors:** Christian Dietz, Sebastian Albrecht, Gianluca Frison, Moritz Diehl, Armin Nurkanović
**arXiv:** `arXiv:2601.22849v1` (<https://arxiv.org/abs/2601.22849>)
**License:** CC BY 4.0 (<https://creativecommons.org/licenses/by/4.0/>)

## Overview

This directory contains a complete Lean 4 formalization of the mathematical definitions, constructions, propositions, and derivations in Dietz et al. (`arXiv:2601.22849v1`), built on canonical carriers from `Mathlib`, `TauCeti`, and `PaperLib` (including `PaperLib.Optimization.LinearProgramming.BarrierCentralPath`, added alongside this formalization).

### Modules

- [`Papers/arxiv_2601_22849.lean`](Papers/arxiv_2601_22849/): umbrella export module.
- [`Defs.lean`](Papers/arxiv_2601_22849/Defs.lean): rigid-body coordinates (`Pose`, `Velocity`, `RigidPhase`), Hamilton quaternion rotations and kinematic map `Q(q)`, halfspace polytopes (`PlacedPolytope`, Assumptions 1–2), and pair-LP collision detection primitives.
- [`CollisionDetection.lean`](Papers/arxiv_2601_22849/CollisionDetection.lean): pair-LP feasibility and strict primal/dual regularity, rank-4 constraint matrix (`pairLPMatrix_rank_eq_four`), Proposition 1 (`contDiff_smoothSDF`, `exactSDF_le_smoothSDF`, `tendsto_smoothSDF`, `exactSDF_nonneg_subset_smoothSDF_nonneg`), and the 2D point-polytope example (`pointPolytope2DSDF_fig2Cuboid`, `fig2Cuboid_level_sets`).
- [`CollisionBarrier.lean`](Papers/arxiv_2601_22849/CollisionBarrier.lean): logarithmic-barrier interpretation (Remark 1: `coordGrad_altSmoothSDF_eq_contactNormalApprox`, `tendsto_altSmoothSDF`), compactness of primal/dual optimal sets and saddle bounds for Hogan's theorem, and row-rescaled KKT equivalence (Section 3.D).
- [`HoganDerivative.lean`](Papers/arxiv_2601_22849/HoganDerivative.lean): parametric LP directional derivative (`tendsto_exactSDF_dirDeriv`), convergence of the contact normal approximation (`tendsto_contactNormalApprox_of_unique_optimal`), and concrete counterexamples for Section 3.
- [`ContactDerivatives.lean`](Papers/arxiv_2601_22849/ContactDerivatives.lean): first- and second-order implicit-function and adjoint sensitivity formulas for `contactInfoApprox` (Section 3.C, selection-vector identity `contactNormalApprox_eq_neg_partialJacU_transpose_mulVec`), Appendix A derivation, and concrete non-vacuity and discrepancy witnesses.
- [`ImpedanceAndCost.lean`](Papers/arxiv_2601_22849/ImpedanceAndCost.lean): isotropic Cartesian impedance controller (`impedanceWrench`, `rotStiffnessDeltaFull_eq_isotropic`), pose/state perturbation operators (`posePerturb`, `posePerturbInv`, `statePerturb`, `statePerturbInv`), OCP running/terminal cost terms (`totalOCPCost`, `contDiffOn_totalOCPCost`), and homotopy schedules (`HomotopyParams`, `homotopyUpdate`, `homotopyParam`).
- [`DynamicsAndControl.lean`](Papers/arxiv_2601_22849/DynamicsAndControl.lean): continuous-time complementarity Lagrangian system (Section 4), Moreau semi-implicit Euler time-stepping (Section 4), quaternion norm drift under explicit/implicit Euler integration, equivalence with Moreau's convex quadratic program and dual Delassus LCP, Scholtes smoothing/relaxation maps (`H_{σ,τ}`, `G_{σ,τ}`) and `C^∞` smoothness, and the multi-scenario contact-implicit OCP (Section 5).
- [`BoxContactSymmetry.lean`](Papers/arxiv_2601_22849/BoxContactSymmetry.lean): `x`-axis separation bounds and `y`/`z` reflection symmetry of `altSmoothSDF` for axis-aligned box polytopes (`box_x_gap_le_exactSDF`, `box_xAxis_normal_eq_zero`).
- [`AssemblyWitnesses.lean`](Papers/arxiv_2601_22849/AssemblyWitnesses.lean): non-degenerate multi-polytope joint-hypothesis witnesses for the continuous-time complementarity Lagrangian system (Section 4), Moreau time-stepping discretization (Section 4), and Scholtes-relaxed/smoothed multi-scenario OCP (Section 5).

Section 6 and Appendix B report numerical solver timings and physical UR10e robot experiments (with Table 2 numerical parameters instantiated in our non-vacuity witnesses).

## Source & Attribution

- **Title:** Robust Rigid Body Assembly via Contact-Implicit Optimal Control with Exact Second-Order Derivatives
- **Authors:** Christian Dietz, Sebastian Albrecht, Gianluca Frison, Moritz Diehl, Armin Nurkanović
- **Original copyright:** © 2026 Christian Dietz, Sebastian Albrecht, Gianluca Frison, Moritz Diehl, Armin Nurkanović (retained under CC BY 4.0)
- **Source URL:** <https://arxiv.org/abs/2601.22849> (`arXiv:2601.22849v1`)
- **License:** Creative Commons Attribution 4.0 International (CC BY 4.0), <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties:** Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Adaptation Notice:** This work is an AI-generated Lean 4 adaptation translating and formalizing the mathematical definitions, statements, and proofs of the source paper (`provided without warranties`). No endorsement by the original authors is implied.

## Formalization Notes

The following minor, repairable discrepancies in `arXiv:2601.22849v1` were identified, witnessed with concrete counterexamples under standard Lean axioms, and repaired in the formalization:

1. **Missing factor of 2 in the smooth SDF $\Phi_\tau(q)$ (Section 3.A) and contact-information vector $w_\tau(q)$ (Section 3.C):** The collision-detection LP (Section 3.A) defines $\Phi_0(q) = \min_{p,\alpha} 2\alpha$, whereas the smooth distance definition sets $\Phi_\tau(q) = \alpha_\tau(q)$ and the contact-information vector places $\alpha_\tau(q)$ in the first entry of $w_\tau$. Without the factor of $2$, $\alpha_\tau(q) \to \frac{1}{2}\Phi_0(q)$ as $\tau \to 0^+$ and can violate $\Phi_\tau(q) \ge \Phi_0(q)$ (Proposition 1). Formalized counterexamples: `Papers.arxiv_2601_22849.erratum_literal_smoothdistfunc` and `Papers.arxiv_2601_22849.erratum_contactInfo_factor_two`. Repaired definitions `smoothSDF` and `contactInfo` use $2\alpha_\tau(q) = c^\top z_\tau(q)$.
2. **Column dimension and rank of $A(q)$ (Section 3.A, Proposition 1):** Section 3.A writes $A(q) \in \mathbb{R}^{n_{\mathrm{g}} \times 3}$ (for $z = (p,\alpha) \in \mathbb{R}^4$) and states that $A(q)$ has rank $3$, whereas under Assumption 1 the $n_{\mathrm{g}} \times 4$ matrix $A(q)$ has full column rank $4$ (`pairLPMatrix_rank_eq_four`). Formalized counterexample: `Papers.arxiv_2601_22849.erratum_pairLPMatrix_rank_four_ne_three`.
3. **Directional derivative scaling and one-sided limit (Section 3.B):** The directional derivative formula in Section 3.B divides by $h\|d\|$ on the left-hand side while omitting $1/\|d\|$ on the right-hand side $\min_{z \in \bar{Z}_0(q)} \max_{\lambda \in \bar{\Lambda}_0(q)} d^\top \partial_q g(z,q)^\top \lambda$, and writes $h \to 0$ instead of the right-hand limit $h \to 0^+$ (at kinks, the two-sided limit fails to exist). Formalized counterexample: `Papers.arxiv_2601_22849.erratum_dirderv_scaling_and_twosided`. The repaired theorem `tendsto_exactSDF_dirDeriv` proves convergence of $(\Phi_0(q + hd) - \Phi_0(q))/h$ as $h \to 0^+$.
4. **Dual multiplier scaling (Section 3.D):** Under row rescaling $\widetilde{A}(q) = \mathrm{diag}(\zeta_l) A(q)$ and $\widetilde{b}(q) = \mathrm{diag}(\zeta_l) b(q)$ ($\zeta_l > 0$), Section 3.D states $\lambda = \mathrm{diag}(\zeta_l^{-1})\widetilde{\lambda}$, whereas dual feasibility $c + A(q)^\top \lambda = c + \widetilde{A}(q)^\top \widetilde{\lambda} = 0$ requires $\lambda = \mathrm{diag}(\zeta_l)\widetilde{\lambda}$. Formalized counterexample: `Papers.arxiv_2601_22849.erratum_rescaled_multiplier_inv`. Repaired equivalences are proved in `isIneqCentralPathPoint_rescaled_iff` and `rescaledPairKKTMap_eq_zero_iff`.
5. **Adjoint equation sign discrepancy (Appendix A vs. Section 3.C):** Appendix A solves $A(q)^\top r_\gamma = +s_\gamma$, whereas Section 3.C solves $\partial_\gamma F^\top r_\gamma = -s_\gamma$ while substituting into the same second-order sensitivity formula. Because that formula is linear in $r_\gamma$, Appendix A's sign yields the negated directional Hessian $-\langle s_\gamma, \mathrm{D}_{q,q}^2 \gamma \rangle$. Formalized counterexamples: `Papers.arxiv_2601_22849.appendixA_sign_discrepancy` and `Papers.arxiv_2601_22849.erratum_appendixA_adjoint_sign_discrepancy`.
