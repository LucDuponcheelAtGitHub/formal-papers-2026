# A Singular Profile for the Relativistic Heat Cost and the Special Lagrangian Curvature Equation (`arXiv:2607.26970v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Xiaotian Wu, *"A singular profile for the relativistic heat cost and the special Lagrangian curvature equation"* (`arXiv:2607.26970v1`, July 29, 2026).

## Formalization Notes

1. **Branch selection in the optimal-transport to special Lagrangian curvature bridge (Lemma 4.1, Section 4)**

   - **Compiled statement**: For $\Theta \in (0, \pi/2)$, Lemma 4.1 states that if $u$ is a smooth solution of the relativistic optimal transport equation (1.3) with $a = \tan\Theta$ and $\lambda = 1 / \cos^2\Theta$ on a ball $B \subset \mathbb{R}^2$, then its graph $\mathcal{M} = \{(z, u(z)) : z \in B\}$ is a smooth solution of the special Lagrangian curvature equation $\arctan \kappa_1 + \arctan \kappa_2 = \Theta$ (1.4).

   - **Note**: For a graphical surface $\mathcal{M} = \{(z, u(z)) : z \in B\} \subset \mathbb{R}^3$ oriented by the upward unit normal $\nu = (1 + |\nabla u|^2)^{-1/2}(-\nabla u, 1)$, the relativistic optimal transport matrix satisfies
     $$
     M(z) := \frac{\tan\Theta}{\sqrt{1 + |\nabla u|^2}} \left(I - \frac{\nabla u \otimes \nabla u}{1 + |\nabla u|^2}\right) D^2 u + I = I - \tan\Theta \, W(z),
     $$
     where $W(z)$ is the Weingarten map whose eigenvalues are $-\kappa_1, -\kappa_2$. Thus $\det M(z) = (1 + \tan\Theta \cdot \kappa_1)(1 + \tan\Theta \cdot \kappa_2) = 1 / \cos^2\Theta$ expands to $\sin(\Theta - (\arctan \kappa_1 + \arctan \kappa_2)) = 0$. Since $\Theta \in (0, \pi/2)$ and $\arctan \kappa_1 + \arctan \kappa_2 \in (-\pi, \pi)$, this equation has **two** smooth solution branches:
     $$
     \arctan \kappa_1 + \arctan \kappa_2 = \Theta \quad (\text{where } \mathrm{tr}\, M(z) > 0)
     \qquad \text{and} \qquad
     \arctan \kappa_1 + \arctan \kappa_2 = \Theta - \pi \quad (\text{where } \mathrm{tr}\, M(z) < 0).
     $$
     Without an additional branch-selection hypothesis (such as $c$-convexity or positivity of $\mathrm{tr}\, M(z)$ at one point of the connected ball $B$), smooth solutions of (1.3) on $B$ can lie entirely on the $\Theta - \pi$ branch.

   - **Compiling counterexample**: In `Papers/arxiv_2607_26970/GraphCurvature.lean`, the upper spherical cap
     $$
     u_{\mathrm{cap}}(z) = \sqrt{\tan^2(\Theta/2) - |z|^2}, \qquad z \in B_{\frac{1}{2}\tan(\Theta/2)}(0) \subset \mathbb{R}^2
     $$
     (`Papers.arxiv_2607_26970.sphericalCapCounterexample` on `Metric.ball 0 (sphericalCapRadius Θ)`) is proved to be a smooth ($C^\infty$) classical solution of (1.3) with $a = \tan\Theta$ and $\lambda = 1 / \cos^2\Theta$ (`isSmoothOTSolution_sphericalCapCounterexample`), while having constant special Lagrangian phase $\arctan \kappa_1 + \arctan \kappa_2 = \Theta - \pi \neq \Theta$ throughout the ball (`specialLagrangianPhase_sphericalCapCounterexample`, `not_isSmoothSLCESolution_sphericalCapCounterexample`). Conversely, the lower spherical cap $z \mapsto -\sqrt{\cot^2(\Theta/2) - |z|^2}$ (`lowerSphericalCap`) lies on the $\Theta$ branch (`isSmoothOTAndSLCESolution_lowerSphericalCap`).

   - **Formalization**: In `Papers/arxiv_2607_26970/GraphCurvature.lean`, we formalize both the exact two-branch pointwise equivalence (`otPDEMatrix_det_eq_inv_cos_sq_iff`) and three sharp branch-selected bridge theorems:
     1. `isSmoothSLCESolution_of_isSmoothOTSolution_of_trace_pos` (assuming `0 < (otPDEMatrix (Real.tan Θ) u z).trace` on $\Omega$),
     2. `isSmoothSLCESolution_on_ball_of_isSmoothOTSolution_of_center_trace_pos` (assuming `0 < (otPDEMatrix (Real.tan Θ) u z₀).trace` at the center $z_0$ of a ball $B_\eta(z_0)$, propagated by connectedness), and
     3. `isSmoothSLCESolution_of_isSmoothOTSolution_of_isCConvexOn` (assuming $u$ is $c$-convex for $a = \tan\Theta$ on $\Omega$).
     For the paper's perturbed profiles $u_\varepsilon$ in Section 4, $\mathcal{A}_\varepsilon(0) = \varepsilon / (a + \varepsilon) > 0$ and $\ddot{r}_\varepsilon(0) > 0$ imply `0 < (otPDEMatrix (Real.tan Θ) u_ε 0).trace` (`otPDEMatrix_pertProfile_trace_zero_pos` in `Papers/arxiv_2607_26970/SpecialLagrangian.lean`), so every $u_\varepsilon$ lies on the $\Theta$ branch (`isSmoothSLCESolution_pertProfile_ball`) and Theorem 1.2 holds unconditionally.

## Source & Attribution

- **Title**: *A singular profile for the relativistic heat cost and the special Lagrangian curvature equation*
- **Author(s)**: Xiaotian Wu
- **Copyright**: Copyright © 2026 Xiaotian Wu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.26970 (`arXiv:2607.26970`); arXiv math.AP (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate lemmas, and main theorems (Theorems 1.1 and 1.2) of `arXiv:2607.26970v1` are formalized and verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms. A minor branch-selection condition omitted in the statement of Lemma 4.1 is documented with a compiling counterexample and adjusted formulations in `## Formalization Notes`.

## Module Map

All declarations live in `namespace Papers.arxiv_2607_26970` and are re-exported from [`Papers/arxiv_2607_26970.lean`](Papers/arxiv_2607_26970/):

| Module | Contents |
|:--- |:--- |
| [`Preliminaries.lean`](Papers/arxiv_2607_26970/Preliminaries.lean) | Coordinate decomposition `(x', t) ∈ ℝ^{n-1} × ℝ`, $C^{1,\alpha}$ gradient Hölder predicate (`IsC1HolderOn`), relativistic cost `relativisticCost`, $c$-linear functions, $c$-convexity (`IsCConvexOn`), set-valued and smooth $c$-normal maps (`cNormalSet`, `cNormalMap`), Aleksandrov generalized solutions (`IsGeneralizedSolution`), classical Monge–Ampère PDE matrix (`otPDEMatrix`), and the Lorentzian reverse triangle inequality (`sqrt_add_sq_sub_norm_add_sq_ge`). |
| [`AutonomousSystem.lean`](Papers/arxiv_2607_26970/AutonomousSystem.lean) | Slope-parametrized autonomous ODE system (`IsODESystemSolution`), reduced second-order scalar meridian ODE (`SatisfiesMeridianODE`), exact first-integral solution (`odeTime`, `odeRadius`, `odeScriptA`), uniqueness (`exists_unique_isODESystemSolution`), and quadratic Taylor asymptotic $\mathcal{A}(s) = s^2 / 2 + o(s^2)$ (`odeScriptA_isLittleO_sq`). |
| [`RadialReduction.lean`](Papers/arxiv_2607_26970/RadialReduction.lean) | Rotationally symmetric profile $u(x', t) = \sqrt{r(t)^2 - |x'|^2}$ (`radialProfile`), radial scaling and axial shift (`radialFactorProfile`, `radialShiftProfile`), $c$-normal map formula $T_u(x', t) = (A(t)x', B(t))$, block upper-triangular Jacobian determinant $\det D T_u = A(t)^{n-1}\dot{B}(t)$, trace, center Hessian, and smooth PDE reduction (`isSmoothOTSolution_radialProfile_iff`). |
| [`RadialVerification.lean`](Papers/arxiv_2607_26970/RadialVerification.lean) | 1D-to-$n$D $c$-convexity engine (`isCConvexOn_radialProfile`), reparametrized Borel pushforward slicing (`volume_image_reparametrized_eq`), positive and sharp negative $C^{1,\alpha}$ gradient Hölder regularity criteria (`isC1HolderOn_radialProfile`, `not_isC1HolderOn_radialProfile`), and uniform $C^0$ convergence on balls (`tendstoUniformlyOn_radialProfile`). |
| [`SingularAndPerturbedODE.lean`](Papers/arxiv_2607_26970/SingularAndPerturbedODE.lean) | Inverse slope function $s(t)$ on $(-T, T)$ (`odePhaseInv`), fractional-power asymptotics $t(s) = a \lambda^{-1} 2^{-(n-1)} (2n-1)^{-1} s^{2n-1} + o(s^{2n-1})$ (`odeTime_asymp`) and $s(t) = \gamma\,\mathrm{sgn}(t)|t|^{1/(2n-1)} + o(|t|^{1/(2n-1)})$ (`odePhaseInv_asymp`), $C^1$ regularity of $r(t) = R(s(t))$, $C^{0, 1/(2n-1)}$ Hölder regularity of $s$ (`exists_holder_odePhaseInv`), and the reparametrized identity $\mathcal{A}(s)^{n-1}\mathcal{B}'(s) = \lambda t'(s)$. |
| [`SingularProfile.lean`](Papers/arxiv_2607_26970/SingularProfile.lean) | Singular ball radius $\eta \in (0, \min(T, a/8))$ (`singularRadius`), geometric separation bounds, Aleksandrov generalized solution verification (`isGeneralizedSolution_singularProfile`), exact $C^{1, 1/(2n-1)}$ regularity (`isC1HolderOn_singularProfile`, `not_isC1HolderOn_singularProfile`), and Theorem 1.1 (`exists_generalizedSolution_singular_exact_holder`, `exists_generalizedSolution_unit_exact_holder`). |
| [`GraphCurvature.lean`](Papers/arxiv_2607_26970/GraphCurvature.lean) | Graphical surface parametrization in $\mathbb{R}^3$, extrinsic Weingarten matrix identity `otPDEMatrix_eq_one_add_smul_neg_weingartenMatrix`, intrinsic tangent-plane principal curvatures (`graphPrincipalCurvatures`), two-branch characterization $\arctan \kappa_1 + \arctan \kappa_2 \in \{\Theta, \Theta - \pi\}$ (`otPDEMatrix_det_eq_inv_cos_sq_iff`), spherical-cap counterexample (`sphericalCapCounterexample`), and branch-selected bridge theorems (`isSmoothSLCESolution_on_ball_of_isSmoothOTSolution_of_center_trace_pos`, `isSmoothSLCESolution_of_isSmoothOTSolution_of_isCConvexOn`). |
| [`PerturbedODE.lean`](Papers/arxiv_2607_26970/PerturbedODE.lean) | $\varepsilon$-perturbed trajectories $(t_\varepsilon, R_\varepsilon)$ with displaced initial radius $R_\varepsilon(0) = a + \varepsilon$ in dimension $n = 2$ (`pertTime`, `pertRadius`, `pertMeridian`), strict positivity $\mathcal{A}_\varepsilon > 0$, $C^\infty$ smoothness and scalar meridian ODE for $r_\varepsilon$, quantitative $O(\varepsilon)$ bounds, and uniform convergence $r_\varepsilon \to r$ on $[-\eta, \eta]$ (`tendstoUniformlyOn_pertMeridian`). |
| [`SpecialLagrangian.lean`](Papers/arxiv_2607_26970/SpecialLagrangian.lean) | Smooth $\varepsilon$-perturbed profiles $u_\varepsilon$ solving the relativistic optimal transport PDE and the two-dimensional special Lagrangian curvature equation on $B_\eta(0)$ (`isSmoothSLCESolution_pertProfile_ball`), center Hessian blowup $D^2 u_\varepsilon(0)_{1,1} \to +\infty$, and Theorem 1.2 (`exists_smoothSLCESolution_seq_tendstoUniformlyOn_exact_holder`, `exists_smoothSLCESolution_seq_ge_one_tendstoUniformlyOn_exact_holder`). |

## Main Results

- **Reverse triangle inequality (Lemma 2.6)**: `Papers.arxiv_2607_26970.sqrt_add_sq_sub_norm_add_sq_ge` (`Preliminaries.lean`).
- **Autonomous system & quadratic Taylor asymptotic (Lemmas 3.2 and 3.3)**: `Papers.arxiv_2607_26970.exists_unique_isODESystemSolution` and `Papers.arxiv_2607_26970.odeScriptA_isLittleO_sq` (`AutonomousSystem.lean`), `Papers.arxiv_2607_26970.odePhaseInv_asymp` (`SingularAndPerturbedODE.lean`).
- **Singular profile, Aleksandrov solution & sharp regularity (Lemmas 3.6, 3.7, and 3.8)**: `Papers.arxiv_2607_26970.isGeneralizedSolution_singularProfile`, `Papers.arxiv_2607_26970.isC1HolderOn_singularProfile`, and `Papers.arxiv_2607_26970.not_isC1HolderOn_singularProfile` (`SingularProfile.lean`).
- **Theorem 1.1**: `Papers.arxiv_2607_26970.exists_generalizedSolution_singular_exact_holder` and `Papers.arxiv_2607_26970.exists_generalizedSolution_unit_exact_holder` (`SingularProfile.lean`).
- **Relativistic optimal transport to special Lagrangian curvature bridge (Lemma 4.1)**: `Papers.arxiv_2607_26970.isSmoothSLCESolution_on_ball_of_isSmoothOTSolution_of_center_trace_pos` and `Papers.arxiv_2607_26970.isSmoothSLCESolution_of_isSmoothOTSolution_of_isCConvexOn` (`GraphCurvature.lean`).
- **Theorem 1.2**: `Papers.arxiv_2607_26970.exists_smoothSLCESolution_seq_tendstoUniformlyOn_exact_holder` and `Papers.arxiv_2607_26970.exists_smoothSLCESolution_seq_ge_one_tendstoUniformlyOn_exact_holder` (`SpecialLagrangian.lean`).

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2607_26970
lake exe axioms --module Papers.arxiv_2607_26970
```
