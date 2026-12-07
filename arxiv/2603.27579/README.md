# Formalization of arXiv:2603.27579v1

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Weihao Tang and Hongjin He, *A Robust Low-Rank Prior Model for Structured Cartoon-Texture Image Decomposition with Heavy-Tailed Noise* (`arXiv:2603.27579v1`, compiled source `RLRP_0329.tex`).

## Formalization Notes

All notes below refer strictly to the compiled source `RLRP_0329.tex` (`arXiv:2603.27579v1`).

### 1. Strict inequality and domain restriction in Eq. (5) (lines 175–177)

- **Source statement**: `RLRP_0329.tex` defines the infinity-norm ball with strict inequality
  $$\mathbb{B}^\infty_\tau = \{x : \max_i |x_i| < \tau\}$$
  and writes $\mathrm{Clip}_\tau(\bm{a}) := \mathrm{sign}(\bm{a}) \cdot \min(|\bm{a}|, \tau)$ for $\bm{a} \in \mathbb{B}^\infty_\tau$.
- **Note**: On the strict open set $\mathbb{B}^\infty_\tau$, the proximal projection infimum $\inf_{x \in \mathbb{B}^\infty_\tau} \frac{1}{2}\|x - \bm{a}\|^2$ is not attained whenever $\max_i |a_i| \ge \tau$, and restricting Eq. (5) to $\bm{a} \in \mathbb{B}^\infty_\tau$ makes the projection trivial ($\mathrm{Clip}_\tau(\bm{a}) = \bm{a}$) while leaving outside inputs undefined.
- **Counterexample**: [`openBall_prox_not_attained_witness`](Papers/arxiv_2603_27579/Subproblems.lean#L1227) constructs $B = \{x \in \mathbb{R}^1 : |x_0| < 1\}$ and $a = 2$, proving no $x \in B$ attains the infimum of $\|x - a\|^2 / 2$ over $B$.
- **Formalization**: Define `clipScalar` and `clipPi` on all inputs over the closed $\ell_\infty$ ball $\{x : \forall i,\, |x_i| \le \tau\}$ (`isProxMin_clipPi_iff` in [`HuberProximal.lean`](Papers/arxiv_2603_27579/HuberProximal.lean#L266)).

### 2. Printed second block of Eq. (16) in Algorithm 1 (line 329)

- **Source statement**: Line 329 prints the prediction update Eq. (16) expanding Eq. (15) ($\tilde{\lambda}^k = \lambda^k - \frac{\beta}{s}(Au^{k+1} + Bv^k + Cw^k)$) as
  $$\tilde{\lambda}_2^k = \lambda_1^k - \frac{\beta}{s}(u^{k+1} + v^{k+1} - z^k).$$
- **Note**: Expanding the second block row of $\lambda^k - \frac{\beta}{s}(Au^{k+1} + Bv^k + Cw^k)$ gives $\lambda_2^k - \frac{\beta}{s}(u^{k+1} + v^k - z^k)$, using $\lambda_2^k$ (not $\lambda_1^k$) and $v^k$ (not $v^{k+1}$, since $v^{k+1}$ is only generated after $\tilde{\lambda}^k$ in the $u \to \lambda \to v \to w$ order of Eq. (17)–(21)).
- **Counterexample**: [`printed_prel_neq_ppsml_witness`](Papers/arxiv_2603_27579/RLRPPartiallyParallel.lean#L961) evaluates [`printedPreLambda2`](Papers/arxiv_2603_27579/RLRPPartiallyParallel.lean#L954) vs. the second component of Eq. (15) on $1 \times 1$ matrices ($\lambda_1^k = I, \lambda_2^k = 0, u^{k+1} = 0, v^k = 0, v^{k+1} = 2I, z^k = 0, \beta = 1, s = 3$), showing $1/3 \neq 0$.
- **Formalization**: Specialize Algorithm 1 directly from the exact block expansion of Eq. (15) (`isPPSMTrajectory_rlrp_iff` and `rlrp_ppsm_convergence_and_rate` in [`RLRPPartiallyParallel.lean`](Papers/arxiv_2603_27579/RLRPPartiallyParallel.lean#L322)).

### 3. Coordinatewise shrinkage/clipping vs. isotropic TV in Eq. (19) (lines 374–376) and Eq. (27) (lines 531–532)

- **Source statement**: Section 2 (line 168) specifies the isotropic TV norm $(|\nabla u|)_i = \sqrt{(\nabla_x u)_i^2 + (\nabla_y u)_i^2}$, while Eq. (19) prints $\tilde{y}^k = \mathrm{shrink}(-\bm{a}_y^k, \frac{\tau}{r\beta})$ and Eq. (27) prints $\lambda_1^{k+1} = \mathrm{Clip}_\tau(\lambda_1^k + \sigma \nabla \bar{u}^k)$ using the scalar operators Eq. (6) and Eq. (5).
- **Note**: Componentwise scalar `shrink` solves the anisotropic $\ell_1$ TV subproblem (`isMin_ySubproblem_anisotropic_iff`), not the coupled 2D Euclidean isotropic TV subproblem (`isMin_ySubproblem_isotropic_iff`), and componentwise scalar `Clip_\tau` projects onto the $\ell_\infty$ box (`IsAnisotropicDualFeasible`, $|\lambda_{1,x}| \le \tau, |\lambda_{1,y}| \le \tau$) rather than the Euclidean ball (`IsIsotropicDualFeasible`, $\sqrt{\lambda_{1,x}^2 + \lambda_{1,y}^2} \le \tau$) dual to isotropic TV.
- **Counterexamples**:
  - [`printed_yUpdate_not_isotropic_minimizer_witness`](Papers/arxiv_2603_27579/Subproblems.lean#L928) shows at $1 \times 1$, $\tau = r = \beta = 1$, $a_y = (-1, -1)$ that componentwise shrinkage gives $(0, 0)$ with isotropic objective $1 > \sqrt{2} - 1/2$.
  - [`printed_dualUpdate1_not_isotropic_feasible_witness`](Papers/arxiv_2603_27579/Subproblems.lean#L1199) exhibits a $2 \times 2$ image $u$ with $\nabla u(0,0) = (1,1)$ where componentwise $\mathrm{Clip}_1(\nabla u)$ at $(0,0)$ is $(1,1)$, violating $\sqrt{1^2 + 1^2} \le 1$.
- **Formalization**: Formalize both the isotropic operators `vectorSoftThreshold2D` (`isMin_ySubproblem_isotropic_iff`) and `projBall2D` (`isMin_lambda1Subproblem_isotropic_iff`, used in `isPDHGTrajectory_rlrp_iff`) and the anisotropic variants (`isMin_ySubproblem_anisotropic_iff`, `isMin_lambda1Subproblem_anisotropic_iff`).

### 4. Threshold and quadratic-branch typo in the Huber proximal display after Eq. (20) (lines 386–389)

- **Source statement**: Lines 386–389 print
  $$\mathrm{prox}_{\beta \rho_c(\cdot)}(x) = \begin{cases} \mathrm{prox}_{\frac{\beta}{2}\|\cdot\|}(x), & |x| \le c, \\ \mathrm{prox}_{c\beta\|\cdot\|_1}(x), & |x| > c. \end{cases}$$
- **Note**: By convex optimality (and Moreau's identity with the unnumbered Huber-conjugate proximal display following Eq. (28) at lines 537–544), the correct piecewise formula switches at $|x| \le (1 + \beta)c$ with quadratic-regime value $\frac{x}{1 + \beta}$ and linear-regime value $x - \beta c\,\mathrm{sign}(x)$.
- **Counterexample**: [`printed_proxHuber_not_minimizer_witness`](Papers/arxiv_2603_27579/HuberProximal.lean#L783) evaluates [`printedProxHuberScalar`](Papers/arxiv_2603_27579/HuberProximal.lean#L776) at $c = 1, \beta = 1, x = 3/2$ (where $c < |x| \le (1+\beta)c$), giving $1/2$ with objective $5/8$, strictly worse than `proxHuberScalar 1 1 (3 / 2) = 3 / 4` (objective $9/16$).
- **Formalization**: Define [`proxHuberScalar`](Papers/arxiv_2603_27579/HuberProximal.lean#L521) with threshold $(1 + \beta)c$ and prove exact optimality (`isProxMin_proxHuberScalar_iff`) and Moreau's identity (`moreau_huber_identity`).

### 5. Missing initial extrapolation condition $\bar{\bm{x}}^0 = \bm{x}^0$ in Algorithm 2 and Theorem 2 (lines 565, 578–587)

- **Source statement**: Algorithm 2 (line 565) takes arbitrary initial $(u^0, v^0, \lambda_1^0, \lambda_2^0, \bar{u}^0, \bar{v}^0)$ without stating $\bar{\bm{x}}^0 = \bm{x}^0$ (which Section 4 line 608 sets for $(\bar{u}^0, u^0)$), and **Theorem 2(b)** (lines 582–587) bounds
  $$\frac{\|\bm{\lambda}^k - \hat{\bm{\lambda}}\|^2}{2\sigma} + \frac{\|\bm{x}^k - \hat{\bm{x}}\|^2}{2\eta} \le C \left(\frac{\|\bm{\lambda}^0 - \hat{\bm{\lambda}}\|^2}{2\sigma} + \frac{\|\bm{x}^0 - \hat{\bm{x}}\|^2}{2\eta}\right)$$
  with $C \le (1 - \eta\sigma\|K\|^2)^{-1}$. *(Minor typographical note: lines 569–570 also print $\lambda_1^{k+1}$ twice with Eq. (27) twice and Eq. (29) twice instead of Eq. (28) and Eq. (30).)*
- **Note**: Without $\bar{\bm{x}}^0 = \bm{x}^0$, the step-0 cross term $\langle K(\bar{\bm{x}}^0 - \bm{x}^0), \bm{\lambda}^1 - \hat{\bm{\lambda}} \rangle$ is non-zero, so the stated bound with $C = (1 - \eta\sigma\|K\|^2)^{-1}$ can fail already at $k = 1$ even when $(x^0, \lambda^0)$ is a saddle point.
- **Counterexamples**:
  - [`pdhg_bar_x0_ne_x0_counterexample`](Papers/arxiv_2603_27579/PrimalDualHybridGradient.lean#L1434) constructs a full infinite `IsPDHGTrajectory` (`step^[k] (0, 2, 0)`) on $X = Y = \mathbb{R}$, $K = I$, $G = F^* = 0$, $\eta = \sigma = 1/2$ with saddle point $(0, 0)$, $x^0 = \lambda^0 = 0$, and $\bar{x}^0 = 2$, strictly violating the `(1 - η * σ * ‖K‖ ^ 2)⁻¹` bound at $k = 1$.
  - [`rlrp_pdhg_bar_x0_ne_x0_counterexample`](Papers/arxiv_2603_27579/RLRPPrimalDual.lean#L1249) constructs a full infinite RLRP `IsPDHGTrajectory` (`rlrpStep^[k] (0, xBar0, 0)`) on $2 \times 2$ matrices with nontrivial diagonal downsampling $\Phi \neq I$, $\tau = \mu = c = 1$, $b_0 = 0$, $\eta = \sigma = 1/4$, saddle point $(0, 0)$, $x^0 = \lambda^0 = 0$, and $\bar{x}^0 = (0, E_{00}) \neq x^0$, strictly violating the bound at $k = 1$.
- **Formalization**: Include the explicit hypothesis `hxBar0 : xBar 0 = x 0` in `theorem_2_pdhg_bounded`, `theorem_2_pdhg_convergence`, `theorem_2_pdhg_ergodic_gap`, `theorem_2_pdhg_weak_cluster_point`, `theorem_2_pdhg`, and `rlrp_pdhg_convergence_and_rate`.

## Source & Attribution

- **Title**: *A Robust Low-Rank Prior Model for Structured Cartoon-Texture Image Decomposition with Heavy-Tailed Noise*
- **Author(s)**: Weihao Tang, Hongjin He
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2603.27579 (`arXiv:2603.27579v1`); arXiv cs.CV (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, variational reformulations, subproblem optimality characterizations, and convergence theorems in Sections 2 and 3 of `RLRP_0329.tex` (Eq. (4)–(33), Algorithm 1, **Theorem 1**, Algorithm 2, and **Theorem 2**, including complete internal proofs of both convergence theorems cited from Hou–He–Yang 2016 and Chambolle–Pock 2011) are formalized with zero `sorry`s under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms or conjectures.

Section 4 reports Python numerical image-restoration experiments (SNR/SSIM tables and figures across denoising, inpainting, and deblurring benchmarks), which lie outside mathematical theorem scope; Sections 2–3 contain all theoretical results of the preprint, and minor statement discrepancies encountered in the text are documented with compiling counterexamples and adjusted formulations in `## Formalization Notes`.

## Canonical Shared Infrastructure Used

- Frobenius matrix norm and inner product: `Matrix (Fin m) (Fin n) ℝ` with `Matrix.Norms.Frobenius` (`TauCeti.Analysis.Matrix.Frobenius`)
- Matrix nuclear norm and singular-value thresholding: `Matrix.nuclearNorm`, `Matrix.singularValueThreshold`, `Matrix.isMin_nuclearProxObj_iff_eq_singularValueThreshold` (`PaperLib.Analysis.Matrix.NuclearNorm`, `PaperLib.Analysis.Matrix.MatrixShrinkage`)
- Scalar and vector soft thresholding: `Real.softThreshold` (`PaperLib.Statistics.HighDimensional.SoftThresholding`)
- Scalar Huber loss and Fenchel conjugates: `VariationalAnalysis.huberLoss` (`PaperLib.Optimization.VariationalAnalysis.InfimalConvolution`), `TauCeti.fenchelConjugate` (`TauCeti.Analysis.Convex.Subdifferential`)
- Direct method / finite-dimensional compactness and weak-topology closure: `PaperLib.Analysis.Variational.DirectMethod`, `PaperLib.Optimization.FirstOrder.BregmanIteration`, `TauCeti.Analysis.LocallyConvex.WeakSpace`

## Module Map

| Module | Content & Source Correspondence |
|:--- |:--- |
| `Papers/arxiv_2603_27579.lean` | Umbrella module re-exporting all formalization leaves |
| [`HuberProximal.lean`](Papers/arxiv_2603_27579/HuberProximal.lean) | Scalar/matrix Huber loss (Eq. (8)), Fenchel conjugates (Eq. (9)), clipping/shrinkage (Eq. (5)–(6)), Huber and conjugate proximal operators (Eq. (20) and the unnumbered display following Eq. (28)), Moreau identity, and proximal threshold counterexample |
| [`Model.lean`](Papers/arxiv_2603_27579/Model.lean) | Discrete gradient/divergence ($\nabla$, $\nabla^\top$), operator-norm bound $\|\nabla u\|^2 \le 8\|u\|^2$, isotropic and anisotropic TV (Section 2), RLRP objective (Eq. (10)), convexity, and existence of minimizers for $\Phi = I$ |
| [`Subproblems.lean`](Papers/arxiv_2603_27579/Subproblems.lean) | Closed-form optimality for `u`, `v`, `y`, `z`, $\lambda_1$, $\lambda_2$ subproblems (Eq. (14)–(20), Eq. (27)–(30)), isotropic vs. anisotropic TV operators (`vectorSoftThreshold2D`, `projBall2D`), saddle-point equivalence (Eq. (25)), and Eq. (5), Eq. (19), Eq. (27) counterexamples |
| [`PartiallyParallelSplitting.lean`](Papers/arxiv_2603_27579/PartiallyParallelSplitting.lean) | Abstract 3-block separable splitting (Eq. (12)–(13), Eq. (22)), positive-definite metric $Q$ for $rs > 2$, Algorithm 1 (`IsPPSMTrajectory`), and **Theorem 1** (`theorem_1_ppsm_convergence_and_rate`) |
| [`RLRPPartiallyParallel.lean`](Papers/arxiv_2603_27579/RLRPPartiallyParallel.lean) | Specialization of Algorithm 1 and **Theorem 1** to RLRP with $\Phi = I$ (Eq. (11)), `isPPSMTrajectory_rlrp_iff`, `rlrp_ppsm_convergence_and_rate`, concrete $2 \times 2$ witness (`rlrp_ppsm_twoByTwo_joint_witness`), and Eq. (16) discrepancy witness |
| [`PrimalDualHybridGradient.lean`](Papers/arxiv_2603_27579/PrimalDualHybridGradient.lean) | General Hilbert-space Chambolle–Pock PDHG (Eq. (25)–(26), Algorithm 2), **Theorem 2** parts (a)–(c) (`theorem_2_pdhg`), and $\bar{\bm{x}}^0 \neq \bm{x}^0$ counterexample |
| [`RLRPPrimalDual.lean`](Papers/arxiv_2603_27579/RLRPPrimalDual.lean) | Specialization of Algorithm 2 and **Theorem 2** to RLRP with general linear $\Phi$ (Section 3.3, Eq. (27)–(32)), `isPDHGTrajectory_rlrp_iff`, `rlrp_pdhg_convergence_and_rate`, $2 \times 2$ $\Phi \neq I$ witness (`rlrp_pdhg_twoByTwo_joint_witness`), and RLRP $\bar{\bm{x}}^0 \neq \bm{x}^0$ counterexample (`rlrp_pdhg_bar_x0_ne_x0_counterexample`) |

All declarations in every module reside strictly within `namespace Papers.arxiv_2603_27579`.
