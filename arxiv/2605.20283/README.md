# Fast Algorithms for Interpolation with Clamped $L$-Splines of Order Four

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **O. Kounchev, H. Render, G. Simeonov, and Ts. Tsachev**, *"Fast algorithms for interpolation with clamped $L$-splines of order four"*, `arXiv:2605.20283` (`v1`).

## Formalization Notes

Source: O. Kounchev, H. Render, G. Simeonov, and Ts. Tsachev, *"Fast algorithms for interpolation with clamped $L$-splines of order four"*, `arXiv:2605.20283` (`v1`), compiled file `CLAMPLED__SPLINES__v_17__OK___ARXIV__CORRECT.tex`.

### 1. Row- vs. Column-Index Order in the Prose Formula for $\widetilde{Q}$ (Section 3, lines 370–372)

- **Source location**: `CLAMPLED__SPLINES__v_17__OK___ARXIV__CORRECT.tex`, Section 3, unnumbered display at lines 370–372 (between the definition of $\widetilde{R}$ at lines 349–365 and the displayed matrix $\widetilde{Q}$ at lines 381–395).
- **Observation**: At lines 309–311, the right-hand side of the $j$-th interior knot continuity equation ($j = 2, \dots, n - 1$) is derived as
  $$-g_{j-1}\frac{d}{dt}A_{j-1}^{[2]}(t_j) + g_j\left(\frac{d}{dt}A_j^{[2]}(t_j) - \frac{d}{dt}B_{j-1}^{[2]}(t_j)\right) + g_{j+1}\frac{d}{dt}B_j^{[2]}(t_j),$$
  and at lines 334–335 the linear system is written without a matrix transpose on $\widetilde{Q}$ as $\widetilde{R}\widetilde{\gamma}^T = \widetilde{Q}\mathbf{g}^T + \mathbf{d}^T$, matching the displayed tridiagonal matrix at lines 381–395 whose $j$-th row is $(0, \dots, \widetilde{Q}_{j, j-1}, \widetilde{Q}_{j, j}, \widetilde{Q}_{j, j+1}, \dots, 0)$. In the intervening prose display at lines 370–372, however, the off-diagonal entries are written with transposed subscripts (carried over from the transposed $n \times (n - 2)$ matrix $Q$ in Theorem 4, Eq. (10), where the system is $Q^T \mathbf{g} = R\gamma$):
  $$\widetilde{Q}_{j-1, j} = -\frac{d}{dt}A_{j-1}^{[2]}(t_j) \quad \text{and} \quad \widetilde{Q}_{j+1, j} = \frac{d}{dt}B_j^{[2]}(t_j).$$
- **Counterexample under standing assumptions**: `Papers.arxiv_2605_20283.clampedQLiteral_counterexample` in `Papers/arxiv_2605_20283/ClampedSpline.lean` instantiates $\xi = 1 > 0$, $n = 3$ strictly increasing knots $t = (0, 1, 2)$, nodal data $\mathbf{g} = (1, 0, 0)$, and clamped slopes $d_1 = d_2 = 0$. For the unique clamped interpolating $L_1^2$-spline $g$ on $[0, 2]$ with nodal $L_1$-vector $\widetilde{\gamma}_i = L_1 g(t_i)$, the middle row ($j = 2$, zero-based index `1`) of $(\widetilde{R}\widetilde{\gamma})_2$ equals $1 / \sinh(1) \neq 0$, whereas $(\widetilde{Q}_{\mathrm{lit}}\mathbf{g} + \mathbf{d})_2 = 0$ when the interior off-diagonal entries are placed at $(j - 1, j)$ and $(j + 1, j)$ (`clampedQLiteral`).
- **Resolution in Lean**: `Papers.arxiv_2605_20283.clampedQ` in `Papers/arxiv_2605_20283/ClampedSystem.lean` places the interior off-diagonal entries at row-major positions $\widetilde{Q}_{j, j-1} = -\frac{d}{dt}A_{j-1}^{[2]}(t_j)$ and $\widetilde{Q}_{j, j+1} = \frac{d}{dt}B_j^{[2]}(t_j)$, matching lines 309–311, 334–335, and 381–395, and `IsClampedLSpline.clampedR_mulVec_eq` proves $\widetilde{R}\widetilde{\gamma} = \widetilde{Q}\mathbf{g} + \mathbf{d}$ for all $\xi > 0$ and all clamped $L_\xi^2$-splines.

## Source & Attribution

- **Title**: *Fast algorithms for interpolation with clamped $L$-splines of order four*
- **Author(s)**: O. Kounchev, H. Render, G. Simeonov, Ts. Tsachev
- **Copyright**: Copyright © 2026 O. Kounchev, H. Render, G. Simeonov, Ts. Tsachev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.20283 (`arXiv:2605.20283v1`, `v1`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations live in `namespace Papers.arxiv_2605_20283` and are verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external `megatheorem`s or conditional conjecture hypotheses:

- **Section 1 (Differential operators and $L_\xi^2$-splines)**: definitions of $L_\xi = \frac{d^2}{dt^2} - \xi^2$ and $L_\xi^2 = L_\xi \circ L_\xi$, $C^2[t_1, t_n]$ piecewise $L_\xi^2$-splines (`IsLSpline`), nodal interpolation (`IsInterpolatingLSpline`), natural boundary conditions $L_\xi g(t_1) = L_\xi g(t_n) = 0$ (`IsNaturalLSpline`), and clamped boundary conditions $g'(t_1) = d_1, g'(t_n) = d_2$ (`IsClampedLSpline`), together with homogeneous Dirichlet uniqueness for $L_\xi v = 0$ on $[a, b]$ for all $\xi \ge 0$.
- **Section 2 (Natural $L_\xi^2$-splines and local panel basis)**: hyperbolic fundamental kernels $\Phi_\xi, \psi_\xi$ with $L_\xi \Phi_\xi = \psi_\xi$ and $\xi \to 0^+$ polynomial limits; Proposition 1 local four-parameter panel representation $\psi_j$ (`IsLSpline.eq_panelSpline_on_Icc`); Theorems 2--4 tridiagonal system $Q^T \mathbf{g} = R\gamma$ with explicit entries in terms of $\rho$ and $\sigma$, symmetry, positivity, strict row diagonal dominance of $R$, and unique reconstruction of the natural interpolating $L_\xi^2$-spline (`existsUnique_naturalInterpolatingLSpline`). Notice that the explicit hyperbolic formulas divide by $\xi$ and $\sinh(\xi(t_{j+1} - t_j))$ and are therefore stated for $\xi > 0$ and strictly increasing knots $t_1 < \dots < t_n$.
- **Section 3 (Clamped $L_\xi^2$-splines and strict row diagonal dominance of $\widetilde{R}$)**: derivation of the $n \times n$ tridiagonal linear system $\widetilde{R}\widetilde{\gamma} = \widetilde{Q}\mathbf{g} + \mathbf{d}$ from interior $C^1$ knot matching and clamped endpoint slopes (`clamped_slope_match_iff`, `IsClampedLSpline.clampedR_mulVec_eq`), closed-form expressions via $\rho$ and $\sigma$ with $0 < \sigma(\xi, s) < \frac{1}{2}\rho(\xi, s)$, the main theorem proving strict row diagonal dominance and invertibility of $\widetilde{R}$ (`clampedR_isStrictlyRowDiagDominant`, `isUnit_clampedR`, `det_clampedR_ne_zero`, `mulVec_clampedR_bijective`), and explicit unique spline reconstruction $\widetilde{\gamma} = \widetilde{R}^{-1}(\widetilde{Q}\mathbf{g} + \mathbf{d})$ (`clampedGamma`, `clampedSpline`, `existsUnique_clampedInterpolatingLSpline`). See `## Formalization Notes` for a formalization note on the row/column subscript order in the prose formula for the off-diagonal entries of $\widetilde{Q}$.
- **Section 4 (Numerical illustration)**: the seven-knot grid on $[0, 1]$ with $\xi = 5$, $f(t) = \sin(25 t)$, and $d_1 = d_2 = 25$ is formalized as a concrete invertibility and unique-interpolation theorem (`clampedR_sevenKnotGrid_isUnit`, `existsUnique_clampedSpline_sinBenchmark`), alongside exact spline recovery of $\cosh(\xi s) + s\sinh(\xi s)$; the visual Matlab plot `FIGURE__1__2.png` referenced in Section 4 is a graphical illustration outside the formal theorem scope.

## Module Map

| File | Contents |
|:--- |:--- |
| `Papers/arxiv_2605_20283.lean` | Top-level umbrella re-exporting all modules of the formalization. |
| `Papers/arxiv_2605_20283/Operators.lean` | Operators `diffOpL`, `diffOpLWithin`, `diffOpL2`; predicates `IsLSpline`, `IsInterpolatingLSpline`, `IsNaturalLSpline`, `IsClampedLSpline`; maximum principle / Dirichlet uniqueness `eq_zero_of_diffOpL_eq_zero`. |
| `Papers/arxiv_2605_20283/HyperbolicBasis.lean` | Kernels `phiXi`, `psiXi`; cardinal basis `basisA2`, `basisB2`, `basisA1`, `basisB1` and `panelSpline`; coupling functions `rhoFun`, `sigmaFun`, `sigmaFun_lt_half_rhoFun`, and endpoint derivatives. |
| `Papers/arxiv_2605_20283/PanelGluing.lean` | Cubic-spline $\xi \to 0^+$ limits; Proposition 1 panel representation `IsLSpline.eq_panelSpline_on_Icc`; global $C^2$ assembly `piecewisePanelSpline`. |
| `Papers/arxiv_2605_20283/NaturalSpline.lean` | Matrices `naturalR` and `naturalQ`, symmetry, tridiagonality, positivity, strict row diagonal dominance, $Q^T \mathbf{g} = R\gamma$, and unique natural spline reconstruction. |
| `Papers/arxiv_2605_20283/ClampedSystem.lean` | Clamped matrices `clampedR`, `clampedQ`, `clampedRHS`, closed-form entries, tridiagonality, and the main theorem `clampedR_isStrictlyRowDiagDominant` and `isUnit_clampedR`. |
| `Papers/arxiv_2605_20283/ClampedSpline.lean` | System equivalence `clamped_slope_match_iff`, `clampedGamma`, `clampedSpline`, `existsUnique_clampedInterpolatingLSpline`, exact kernel recovery, seven-knot $\sin(25 t)$ benchmark, and `clampedQLiteral_counterexample`. |
