# Formalization of `arXiv:2604.12922v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

### 1. Section 3.3 (`NGMRESNSE_SIAMR1.tex`): Discrete $L^2$-norm $\gamma_{k+1}^{L^2}$ estimates and quadratic-term factor $M$

- **Location**: Section 3.3 (*More on the choice of the optimization norm*), `NGMRESNSE_SIAMR1.tex` (`arXiv:2604.12922v2`).
- **Issue**:
  1. In the second displayed inequality of each pair (in 2D and in 3D) in Section 3.3, the paper writes
     $$\|g(u_{k+1}^h)\|_{L^2} \le \gamma_{k+1}^{L^2}\kappa\|g(u_k^h)\|_{L^2} + C_{\mathrm{inv}}(h)\, M \nu^{-2} |\bar{\alpha}|(|\bar{\alpha}| + 1)\|g(u_k^h)\|_{V'}^2.$$
     Passing from $\gamma_{k+1}^{L^2}\|g(\tilde{u}_{k+1}^h)\|_{L^2}$ to $\gamma_{k+1}^{L^2}\kappa\|g(u_k^h)\|_{L^2}$ applies the $V'$-norm Picard contraction $\|g(\tilde{u}_{k+1})\|_{V'} \le \kappa \|g(u_k)\|_{V'}$ of Lemma 2.1 in the $L^2$ norm. However, the $V'$-contraction does not hold in $L^2$: because the stiffness form $A$ amplifies high-frequency modes relative to the $L^2$ form $L$, an Oseen–Picard step can satisfy $\|g(\tilde{u}_{k+1})\|_{L^2} > \kappa \|g(u_k)\|_{L^2}$ and violate the displayed $\gamma_{k+1}^{L^2}\kappa\|g(u_k^h)\|_{L^2}$ inequality (both with and without the extra factor $M$ in the quadratic term) even under all standing assumptions.
  2. In all four displayed inequalities of Section 3.3, the quadratic term carries an extra factor $M$ alongside the inverse-inequality constant $C_{\mathrm{inv}}(h)$ ($C(\log(h^{-1}))^{1/2}$ in 2D and $C h^{-1/2}$ in 3D). In the proof of Theorem 3.1 (`m0A1`), the factor $M$ comes from bounding $\|w_{k+1}\cdot\nabla w_{k+1}\|_{V'} \le M\|\nabla w_{k+1}\|^2$; when the $L^2$ norm is bounded directly by the inverse inequality $\|w_{k+1}^h\cdot\nabla w_{k+1}^h\|_{L^2} \le C_{\mathrm{inv}}(h)\|\nabla w_{k+1}^h\|^2$ in Section 3.3, $C_{\mathrm{inv}}(h)$ replaces $M$ rather than multiplying it (for $M < 1$ the extra factor $M$ is strictly stronger and does not follow from the inverse inequality alone).
- **Formalized counterexample**: `Papers.arxiv_2604_12922.exists_counterexample_L2_gamma_kappa_bound` (`Papers/arxiv_2604_12922/PicardAndDepthZero.lean`), proved under standard Lean axioms. On $\mathbb{R}^3$ with $L = I$, $A = \mathrm{diag}(1, 1, 100)$, $b(u, v, w) = u_0(v_1 w_2 - v_2 w_1)$, $\nu = 1$, $M = 1/10$, $F = 1$, $C_{\mathrm{inv}} = 1$, $\kappa = 1/10$, $u_k = (1/10, 1, 0)$, and exact Oseen–Picard step $\tilde{u}_{k+1} = (0, 10000/10001, -10/10001)$ with exact $L^2$-norm minimizer $\alpha = 300050002/500060102$ and $\bar{\alpha} = 2/3$, all standing hypotheses hold, yet $\kappa\|g(u_k)\|_{L^2} < \|g(\tilde{u}_{k+1})\|_{L^2}$ and $\|g(u_{k+1})\|_{L^2}$ strictly exceeds both the without-$M$ and with-$M$ $\gamma_{k+1}^{L^2}\kappa\|g(u_k)\|_{L^2}$ right-hand sides.
- **Formalization**: Retain $\gamma_{k+1}^{L^2}\|g(\tilde{u}_{k+1}^h)\|_{L^2}$ in the linear term and $C_{\mathrm{inv}}(h)\nu^{-2}\bar{\alpha}(1+\bar{\alpha})\|g(u_k^h)\|_{V'}^2$ (without the extraneous factor $M$) in the quadratic term:
  $$\|g(u_{k+1}^h)\|_{L^2} \le \theta_{k+1}^{L^2}\|g(u_k^h)\|_{L^2} + C_{\mathrm{inv}}(h)\nu^{-2}\bar{\alpha}(1+\bar{\alpha})\|g(u_k^h)\|_{V'}^2,$$
  $$\|g(u_{k+1}^h)\|_{L^2} \le \gamma_{k+1}^{L^2}\|g(\tilde{u}_{k+1}^h)\|_{L^2} + C_{\mathrm{inv}}(h)\nu^{-2}\bar{\alpha}(1+\bar{\alpha})\|g(u_k^h)\|_{V'}^2.$$
  These amended bounds are proved in `Papers.arxiv_2604_12922.dualFormNorm_L2_nsNonlinearResidual_depthZero_theta`, `dualFormNorm_L2_nsNonlinearResidual_depthZero_gamma`, `dualFormNorm_L2_nsNonlinearResidual_depthZero_2D`, `dualFormNorm_L2_nsNonlinearResidual_depthZero_3D`, `dualFormNorm_L2_nsNonlinearResidual_depthZero_gamma_2D`, and `dualFormNorm_L2_nsNonlinearResidual_depthZero_gamma_3D` (`Papers/arxiv_2604_12922/PicardAndDepthZero.lean`). Note that all main results in Sections 2 and 3.1–3.2 (Lemma 2.1, Theorem 3.1, Lemma 3.4, Lemma 3.5, Theorem 3.6) use the $V'$ optimization norm and are unaffected.

## Source & Attribution

- **Title**: *Convergence analysis and proof of acceleration for NGMRES applied to the Picard iteration for Navier-Stokes equations*
- **Author(s)**: Yunhui He, Leo G Rebholz
- **Copyright**: Copyright © 2026 Yunhui He, Leo G Rebholz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.12922v2 (`arXiv:2604.12922v2`); arXiv math.NA
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview and Verification Scope

This directory contains a Lean 4 formalization of all mathematical definitions, algorithms, lemmas,
theorems, and analytical remarks in `NGMRESNSE_SIAMR1.tex` (`arXiv:2604.12922v2`) under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axioms and no
`sorry`s. All declarations live strictly inside `namespace Papers.arxiv_2604_12922` and reuse the
canonical shared carriers from `PaperLib.Analysis.FixedPoint.{Defs,Basic}` and
`PaperLib.Analysis.PDE.SteadyNavierStokes.{AbstractOseen,SobolevVelocity,TemamForm,SaddlePoint}`
(including the infinite-dimensional divergence-free Sobolev velocity space
`TauCeti.PDE.solenoidalH10Submodule Ω`, the gradient inner-product form `galerkinGradForm`, the
skew-symmetric Temam convective form `galerkinTemamForm`, and the Lax–Milgram Oseen–Picard operator
`solenoidalOseenPicardMap`).

Section 4 of `NGMRESNSE_SIAMR1.tex` consists of finite-element numerical experiments and
convergence plots (2D/3D driven cavity and stenotic artery) rather than formal mathematical claims;
Section 5 of `NGMRESNSE_SIAMR1.tex` summarizes conclusions and future directions. Every
analytical claim in Sections 1–3 is formalized. In Section 3.3 of `NGMRESNSE_SIAMR1.tex`,
the displayed discrete $L^2$-norm $\gamma_{k+1}^{L^2}\kappa\|g(u_k^h)\|_{L^2}$ inequality is
refuted by `Papers.arxiv_2604_12922.exists_counterexample_L2_gamma_kappa_bound`, and the sharp
repaired 2D and 3D bounds (retaining $\gamma_{k+1}^{L^2}\|g(\tilde{u}_{k+1}^h)\|_{L^2}$ and
dropping the extraneous factor $M$ from the quadratic term) are proved; see `## Formalization Notes` for details.

## Module Map

| File | Role |
|:--- |:--- |
| `Papers/arxiv_2604_12922.lean` | Public umbrella re-exporting all submodules |
| `Papers/arxiv_2604_12922/Defs.lean` | Dual-norm API (`eq:def-V'norm`, `bbounds2`), nonlinear residual $g(v)$, Algorithms 2.1 & 3.1, exact Alg 2.1 $\leftrightarrow$ Alg 3.1 equivalence, gain factors $\theta_{k+1}$ and $\gamma_{k+1}$, positive/negative witnesses |
| `Papers/arxiv_2604_12922/PicardAndDepthZero.lean` | Lemma 2.1 (`wg1`, `wg2`), Theorem 3.1 (`thm0`: $m = 0$ bounds in $\theta_{k+1}$ and $\gamma_{k+1}$), Section 3.3 repaired discrete $L^2$-norm residual bounds (2D & 3D, both $\theta_{k+1}^{L^2}$ and $\gamma_{k+1}^{L^2}$) and counterexample `exists_counterexample_L2_gamma_kappa_bound` |
| `Papers/arxiv_2604_12922/GeneralDepth.lean` | Lemma 3.4 (`eg1`), Lemma 3.5 (`glemma`, `Glem`), Theorem 3.6 (`thmm`: general depth $m \ge 1$ bounds in $\theta_{k+1}$ and $\gamma_{k+1}$, both single-step and sequence forms) |
| `Papers/arxiv_2604_12922/SobolevInstantiation.lean` | Concrete infinite-dimensional instantiation on `TauCeti.PDE.solenoidalH10Submodule Ω` ($d \in \{2, 3\}$), Hilbert-space $V'$-minimizer existence, instantiated main theorems, and concrete unit-ball joint non-vacuity |

## Claim-by-Claim Correspondence

| Source Item (`NGMRESNSE_SIAMR1.tex`) | Lean Declaration(s) in `Papers.arxiv_2604_12922` |
|:--- |:--- |
| Section 2.1 (`eq:def-V'norm`, `bbounds`, `bbounds2`) | `dualFormNorm_eq_sSup_div`, `dualFormNorm_convective_le`, `galerkinTemamForm_solenoidal_eq_convective`, `exists_sobolevConvectiveConst` |
| Section 2.2 (`NSEPic`, `Picbound`, `Picresid`, nonlinear residual $g(v)$) | `nsNonlinearResidual`, `nsNonlinearResidual_eq_zero_iff_isWeakSteadyNSSolution`, `picardResidual`, `solenoidalOseenPicardMap_spec` |
| **Lemma 2.1** (`wg1`, `wg2`) | `formNorm_picardResidual_le`, `nsNonlinearResidual_picard_eq`, `dualFormNorm_nsNonlinearResidual_picard_le`, `lemma_picard_nonlinear_residual`, `sobolev_lemma_picard_nonlinear_residual` |
| **Algorithm 2.1** (`alg:NGMRES`, `eq:xkp1-NG`, `eq:min-NG`) | `ngmresUnconstrainedComb`, `ngmresUnconstrainedResidual`, `IsNGMRESUnconstrainedMinimizer` |
| **Algorithm 3.1** (`ngmresalg`) & Alg 2.1 $\leftrightarrow$ Alg 3.1 equivalence | `IsDualAffineMinimizer`, `ngmresResidualTuple`, `isNGMRESUnconstrainedMinimizer_iff_isDualAffineMinimizer`, `ngmresGainTheta`, `ngmresGainGamma`, `IsNGMRESStep`, `IsNGMRESStepZero`, `exists_isDualAffineMinimizer_solenoidal` |
| **Theorem 3.1** (`thm0`, `gwidentity`, `m0A1`) | `nsNonlinearResidual_depthZero_eq`, `dualFormNorm_nsNonlinearResidual_depthZero_le_comb`, `thm_ngmres_depthZero_theta`, `thm_ngmres_depthZero_gamma`, `thm_ngmres_depthZero`, `sobolev_thm_ngmres_depthZero` |
| **Lemma 3.4** (`eg1`) | `iterateDiff`, `formNorm_iterateDiff_le` |
| **Lemma 3.5** (`glemma`, `Glem`, `GI0`) | `histDiff`, `histDiffPrefixSum`, `ngmres_sub_picard_eq`, `ngmresRemainder`, `ngmresRemainder_eq_compact`, `nsNonlinearResidual_generalDepth_eq` |
| **Theorem 3.6** (`thmm`) | `ngmresGeneralDepthConst`, `dualFormNorm_ngmresRemainder_le`, `thm_ngmres_generalDepth_explicit`, `thm_ngmres_generalDepth`, `thm_ngmres_generalDepth_seq`, `sobolev_thm_ngmres_generalDepth` |
| Section 3.3 ($L^2$-norm residual optimization bounds in 2D & 3D; see `## Formalization Notes`) | `dualFormNorm_L2_nsNonlinearResidual_depthZero_theta`, `dualFormNorm_L2_nsNonlinearResidual_depthZero_gamma`, `dualFormNorm_L2_nsNonlinearResidual_depthZero_2D`, `dualFormNorm_L2_nsNonlinearResidual_depthZero_3D`, `dualFormNorm_L2_nsNonlinearResidual_depthZero_gamma_2D`, `dualFormNorm_L2_nsNonlinearResidual_depthZero_gamma_3D`, `exists_counterexample_L2_gamma_kappa_bound` |
| Intended-domain non-vacuity on $\Omega = B(0, 1) \subset \mathbb{R}^d$ ($d = 2, 3$) | `exists_nonvacuous_sobolev_ngmres_unitBall` |
