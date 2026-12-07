# Calculations for a general maximum principle: 1993 notes on the normalized parabolic $p$-Laplacian (`arXiv:2609.13209v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

1. **Intermediate cross-term coefficient in the Cauchy–Schwarz lower bound** (`garofalo-1993-notes-scan.pdf`, Part II conclusion, PDF p. 10 / reading p. 6):
   - **Original statement**: In the scratch calculation bounding $a_{ij} u_{ki} u_{kj}$ before setting $DP = 0$, the handwritten notes write
     $$a_{ij} u_{ki} u_{kj} \ge \frac{1}{4|Du|^2 \Lambda}\Big[|DP|^2 + 4f^2 |Du|^2 + 2f\langle Du, DP\rangle\Big] = \frac{f^2}{\Lambda} + \frac{|DP|^2}{4|Du|^2 \Lambda} + \langle B, DP\rangle.$$
   - **Mathematical issue**: Expanding $DP = 2\Lambda H_u(Du) - 2f Du$ gives $2\Lambda H_u(Du) = DP + 2f Du$, so
     $$4\Lambda^2 |H_u(Du)|^2 = |DP + 2f Du|^2 = |DP|^2 + 4f^2 |Du|^2 + 4f\langle Du, DP\rangle,$$
     with cross-term coefficient $4f$ rather than $2f$ inside the bracket (so that dividing by $4|Du|^2\Lambda$ yields $\frac{f}{|Du|^2\Lambda}\langle Du, DP\rangle = \langle B, DP\rangle$ with $B = \frac{f}{|Du|^2\Lambda} Du$).
   - **Impact on main results**: At any spatial critical point $DP = 0$, the inner product $\langle Du, DP\rangle$ vanishes identically, so the stationary Bochner identity and inequality
     $$-P_t + (d_{ij}P_i)_j = 2\left(a_{ij}u_{ki}u_{kj} - \frac{f^2}{\Lambda}\right) \ge 0$$
     at the conclusion of Parts II and III (PDF p. 10 and PDF p. 4) hold without change.
   - **Formalization & counterexample**:
     - Counterexample with $DP \ne 0$: [`Papers.arxiv_2609_13209.erratum_p10_cross_term_counterexample`](Papers/arxiv_2609_13209/MaximumPrinciple.lean) constructs $E = \mathbb{R}$, $\Phi(s) = \frac{1}{2}s$ ($\Phi' \equiv \frac{1}{2} > 0$, $\Lambda \equiv \frac{1}{2} > 0$), $f \equiv -1$, and the global smooth solution $u(t, x) = \frac{1}{2}x^2 + 3t$ of $a_{ij}(\nabla u)u_{ij} = f(u) + \Phi'(\|\nabla u\|^2)u_t$ at $(t, x) = (0, 1)$, where $a_{ij}u_{ki}u_{kj} = \frac{1}{2}$ while the unadjusted bracket expression evaluates to $\frac{7}{2} > \frac{1}{2}$.
     - Amended inequality: [`Papers.arxiv_2609_13209.trace_diffusionOp_comp_hessianOperator_sq_ge_gradient_functional`](Papers/arxiv_2609_13209/MaximumPrinciple.lean) proves the sharp bound with the exact cross-term $\frac{f(u)}{\|\nabla u\|^2 \Lambda(\|\nabla u\|^2)}\langle \nabla u, \nabla P\rangle$.

## Source & Attribution

- **Title**: *Calculations for a general maximum principle: 1993 notes on the normalized parabolic $p$-Laplacian*
- **Author(s)**: Nicola Garofalo
- **Copyright**: Copyright © 2026 Nicola Garofalo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.13209 (`arXiv:2609.13209v1`); arXiv math.AP (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes Nicola Garofalo's *Calculations for a general maximum principle: 1993 notes on the normalized parabolic $p$-Laplacian* (`arXiv:2609.13209v1`), comprising Section 1 of `Garofalo-1993-notes-arxiv.tex` and all three parts of the ten-page September 1993 handwritten facsimile `garofalo-1993-notes-scan.pdf` (presented in reading order `pages={5-10,1-4}`):

1. **General quasilinear parabolic class & normalized $p$-Laplacian** (Section 1, equations (1), (2), (3)):
   - Structure function $\Lambda(s) = 2s\Phi''(s) + \Phi'(s)$, quasilinear diffusion operator $A(\Phi, v)w = 2\Phi''(\|v\|^2)\langle v, w\rangle v + \Phi'(\|v\|^2)w$, and normalized diffusion operator $D(\Phi, v) = \Lambda(\|v\|^2)^{-1} A(\Phi, v)$.
   - Spectral decomposition ($A(\Phi, v)v = \Lambda(\|v\|^2)v$ and $A(\Phi, v)w = \Phi'(\|v\|^2)w$ for $w \perp v$), positive semidefiniteness for $\Phi' \ge 0, \Lambda \ge 0$, divergence-to-trace equivalence $\mathrm{div}(\Phi'(\|\nabla u\|^2)\nabla u) = \mathrm{tr}(A(\Phi, \nabla u) \circ H_u)$, and specialization to the parabolic $p$-Laplacian $\Phi_p(s) = \frac{2}{p}s^{p/2}$ and normalized parabolic $p$-Laplacian $u_t = \Delta u + (p-2)\|\nabla u\|^{-2}\Delta_\infty u$ with eigenvalues $p - 1$ and $1$.
2. **Part I — One-dimensional maximum principle check** (`garofalo-1993-notes-scan.pdf`, PDF p. 5, reading p. 1):
   - Verification for $P(t, x) = \psi(u_x^2) - 2F(u)$ with $\psi' = \Lambda$ and $F' = f$ along $\Lambda(u_x^2) u_{xx} = f(u) + \Phi'(u_x^2) u_t$ that $P_x = 0$ and $u_x \ne 0$ force $\Lambda(u_x^2) u_{xx} = f(u)$ and $\Phi'(u_x^2) u_t = 0$ (hence $u_t = 0$ whenever $\Phi'(u_x^2) \ne 0$).
3. **Part II & Part III — Multidimensional Bochner identities and parabolic maximum principle inequality** (`garofalo-1993-notes-scan.pdf`, equations (1)–(16) on PDF pp. 6–10 and September 6, 1993 refined derivation (31)–(41) on PDF pp. 1–4):
   - Normalized equation $d_{ij} u_{ij} = \frac{f(u)}{\Lambda} + \frac{\Phi'}{\Lambda} u_t$ (equation (4)), spatial gradient $\nabla P = 2\Lambda H_u(\nabla u) - 2f(u)\nabla u$ (equation (6)), time derivative $P_t = 2\Lambda \langle \nabla u_t, \nabla u\rangle - 2f(u)u_t$ (equation (7)), and stationary relations $\Delta_\infty u = \frac{f}{\Lambda}\|\nabla u\|^2$ (equations (11), (39)) and $\langle \nabla u_t, \nabla u\rangle = \frac{f}{\Lambda}u_t$ (equations (12), (38)).
   - Structure divergence identity $d_{ij,j} u_i = \frac{2\Phi''}{\Lambda}(\|\nabla u\|^2\Delta u - \Delta_\infty u)$ (equations (14), (35)) and its PDE reduction $d_{ij,j} u_i = \frac{2\Phi''\|\nabla u\|^2}{\Lambda}u_t$ via both derivations (equations (15)–(16) and equations (36)–(40)).
   - Differentiated PDE in direction $w$ (equations (5), (32)) and exact Bochner divergence identity $\mathrm{div}(D(\Phi, \nabla u) \cdot \nabla P) = 2(\mathrm{tr}(A(\Phi, \nabla u) \circ H_u^2) - f(u)^2/\Lambda(\|\nabla u\|^2))$ at $\nabla P = 0, P_t = 0$ (equations (8), (10), (13), (31), (33), (41)).
   - Hilbert–Schmidt Cauchy–Schwarz coercivity bound and concluding parabolic Bochner inequality $-P_t + \mathrm{div}(D(\Phi, \nabla u) \cdot \nabla P) \ge 0$ (PDF p. 10 and p. 4).

## Module Map

| Module | Source Reference | Key Declarations |
|:--- |:--- |:--- |
| [`Operators.lean`](Papers/arxiv_2609_13209/Operators.lean) | Section 1 (eqs. (1)–(3)), scan eqs. (1)–(4), (9), (15), (34) | `structureFn`, `diffusionOp`, `normalizedDiffusionOp`, `diffusionOp_self`, `diffusionOp_of_inner_eq_zero`, `inner_diffusionOp_nonneg`, `inner_normalizedDiffusionOp_self`, `trace_diffusionOp_comp_hessianOperator`, `trace_fderiv_deriv_smul_gradient_eq`, `pLaplacianPotential`, `trace_diffusionOp_pLaplacianPotential_eq_classicalPLaplacian`, `normalizedPLaplacianOp`, `classicalPLaplacian_div_norm_rpow` |
| [`OneDimCheck.lean`](Papers/arxiv_2609_13209/OneDimCheck.lean) | Scan Part I (PDF p. 5, reading p. 1) | `auxiliaryFunctional1D`, `deriv_auxiliaryFunctional1D_space`, `deriv_auxiliaryFunctional1D_space_mul`, `structureFn_mul_secondDeriv_eq_of_deriv_auxiliaryFunctional1D_eq_zero`, `timeDeriv_eq_zero_of_oneDimPDE`, `timeDeriv_eq_zero_of_oneDimPLaplacian` |
| [`BochnerIdentity.lean`](Papers/arxiv_2609_13209/BochnerIdentity.lean) | Scan Part II eqs. (4)–(16) (PDF pp. 6–9) & Part III eqs. (31)–(41) (PDF pp. 1–3) | `timeDeriv`, `auxiliaryFunctional`, `normalizedParabolicPDE`, `gradient_auxiliaryFunctional`, `timeDeriv_auxiliaryFunctional`, `infinityLaplacian_of_gradient_auxiliaryFunctional_eq_zero`, `inner_gradient_timeDeriv_of_timeDeriv_auxiliaryFunctional_eq_zero`, `normalizedDiffusionDivInner_eq`, `normalizedDiffusionDivInner_eq_of_stationary`, `differentiatedParabolicPDE`, `bochnerDivTerm_eq_general`, `bochnerDivTerm_eq_of_stationary` |
| [`MaximumPrinciple.lean`](Papers/arxiv_2609_13209/MaximumPrinciple.lean) | Scan Part II conclusion (PDF p. 10) & Part III conclusion (PDF p. 4) | `trace_diffusionOp_comp_hessianOperator_sq_eq`, `norm_sq_mul_trace_sq_ge`, `trace_diffusionOp_comp_hessianOperator_sq_ge_norm_sq`, `trace_diffusionOp_comp_hessianOperator_sq_ge_gradient_functional`, `bochner_parabolic_inequality_of_stationary`, `normalizedPLaplacian3_planar_nonvacuity`, `erratum_p10_cross_term_counterexample` |

## Scope & Verification

All definitions and theorems are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms, formulated over finite-dimensional real inner product spaces (`InnerProductSpace ℝ E`, `FiniteDimensional ℝ E`) using canonical `Mathlib`, `TauCeti`, and `PaperLib` operators (`TauCeti.hessianOperator`, `TauCeti.PDE.infinityLaplacian`, `TauCeti.PDE.classicalPLaplacian`, `Laplacian.laplacian`). A minor algebraic coefficient slip in an intermediate scratch expression on PDF p. 10 (which vanishes at $\nabla P = 0$ and leaves the main stationary Bochner inequality unaffected) is documented with a verified counterexample and repair in `## Formalization Notes`.
