# Metric-Free Riemannian Optimization (`arXiv:2606.09465v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jonas Püschel, *Metric-Free Riemannian Optimization* (`arXiv:2606.09465v2`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record verified mathematical discrepancies in `arXiv:2606.09465v2`, together with the amended formulations and compiling counterexamples verified in Lean 4 under standard Lean axioms.

### 1. Differentiated Exponential Retraction vs. Parallel Transport (Section 2.3)

- **Source location**: Section 2.3 (prose following Equation (10)).
- **Compiled statement**: *"In the special case of $\mathcal{R}$ being the exponential map, the differentiated retraction transport corresponds to the parallel transport by construction."*
- **Note**: For a Riemannian exponential map $\mathcal{R}_x(v) = \exp_x(v)$, the differential $D(\exp_x)_v$ equals Levi–Civita parallel transport along $t \mapsto \exp_x(tv)$ at $v = 0$ and along the radial direction $v$ itself, but on manifolds of nonzero curvature it does not generally coincide with parallel transport on directions orthogonal to a nonzero step $v$ (by the Gauss lemma and Jacobi-field curvature equations). In particular, $D(\exp_x)_v$ need not be isometric.
- **Counterexample and formalization**: In `Papers/arxiv_2606_09465/MetricFreeRiemannian.lean`, `Papers.arxiv_2606_09465.s2ExpRetraction_diffTransport_erratum` exhibits the base point $p_0 = (1, 0, 0) \in S^2$, step $v_0 = (0, \pi/2, 0)$, and unit vector $w_0 = (0, 0, 1)$, proving that the differentiated exponential retraction transport scales $w_0$ to norm $2 / \pi \ne 1$, whereas `Optimization.VectorTransport.parallelTransport` is isometric and preserves norm $1$.

### 2. Inverted Fletcher–Reeves Conjugate-Gradient Ratio (Section 3)

- **Source location**: Section 3, Algorithm 1 (line 9) and Algorithm 2 (line 9).
- **Compiled statement**: Algorithm 1 ($\langle \cdot, \cdot \rangle_M$-CG) and Algorithm 2 (PCG) write $\beta_k = \frac{\langle g_k, g_k \rangle_M}{\langle g_{k+1}, g_{k+1} \rangle_M}$ and $\beta_k = \frac{r_k^T g_k}{r_{k+1}^T g_{k+1}}$, placing step $k$ in the numerator and step $k+1$ in the denominator rather than the standard Fletcher–Reeves ratio $\frac{\langle g_{k+1}, g_{k+1} \rangle_M}{\langle g_k, g_k \rangle_M} = \frac{r_{k+1}^T g_{k+1}}{r_k^T g_k}$. (In Section 4.5 of `arXiv:2606.09465v2`, Equations (27a)–(27c) and Equations (29a)–(29c) already print the standard non-inverted Fletcher–Reeves and Dai–Yuan ratios.)
- **Note**: Inverting the Fletcher–Reeves ratio breaks $A$-conjugacy of consecutive conjugate-gradient directions in the linear quadratic case whenever $\|g_{k+1}\|_M \ne \|g_k\|_M$, although the algebraic equivalence between Algorithm 1 and Algorithm 2 holds for any update rule.
- **Counterexample and formalization**:
  - In `Papers/arxiv_2606_09465/EuclideanPCG.lean`, `mCGIter_eq_pcgIter` verifies the algebraic equivalence between Algorithm 1 and Algorithm 2 as printed, while `printed_cg_ratio_not_conjugate` proves on the positive definite system $A = \mathrm{diag}(1, 2)$, $M = I_2$, $b = 0$, $x_0 = (1, 1)^T$ that the printed ratio produces $\langle d_1, A d_0 \rangle = 6545 / 36 \ne 0$. Using the standard Fletcher–Reeves ratio (`mCGIterStd`, `pcgIterStd`), `mCGIterStd_eq_pcgIterStd`, `pcgIterStd_first_conjugate`, and `std_fr_cg_conjugate_and_converges` restore $A$-conjugacy and exact convergence in two steps.
  - In `Papers/arxiv_2606_09465/MetricFreeLineSearch.lean` and `Papers/arxiv_2606_09465/BanachFinsler.lean`, the standard Fletcher–Reeves and Dai–Yuan parameters matching Equations (27a)–(27c) and (29a)–(29c) (`eucFR`, `riemFR`, `mfFR`, `eucDY`, `riemDY`, `mfDY`, `finslerBetaFR`, `finslerBetaDY`) are formalized alongside auxiliary inverted/previous-gradient variants (`eucPrintedFR`, `riemPrintedFR`, `mfPrintedFR`, `eucPrintedDY`, `riemPrintedDY`, `mfPrintedDY`, `finslerPrintedBetaFR`, `finslerPrintedBetaDY`, separated on $(g = 1, g' = 2, d = 1)$ in `printedFR_DY_erratum`: $1/4 \ne 4$ for FR and $1 \ne 4$ for DY).

### 3. Missing Absolute-Value Bars in Strong Curvature Conditions and Curvature Checks (Sections 4.3 and 6.1)

- **Source locations**:
  - Section 4.3, Equations (22a)–(22c) (strong curvature conditions).
  - Section 6.1, Algorithm 3 (gradient step and return condition) and Algorithm 4 (return condition).
- **Compiled statements**:
  - Equations (22a)–(22c) omit the left-hand absolute-value bars, writing e.g. $Df(\mathcal{R}_{x_k}(\alpha d_k))[\mathcal{T}_{\alpha d_k}(d_k)] \le c_2 |Df(x_k)[d_k]|$ without guaranteeing the lower slope bound $-c_2 |Df(x_k)[d_k]| \le Df(\mathcal{R}_{x_k}(\alpha d_k))[\mathcal{T}_{\alpha d_k}(d_k)]$.
  - Conversely, Algorithm 3 and Algorithm 4 retain left-hand absolute-value bars in their return conditions but omit them on the right-hand side ($|\mathcal{T}_{\alpha d}(d)^T M \hat g| \le c_2 d^T M g$ and $|\mathcal{T}_{\alpha d}(d)^T \hat r| \le c_2 d^T r$). Additionally, Algorithm 3 prints $\hat x M^{-1} \hat x$ instead of $\hat x^T M^{-1} \hat x$ in the denominator of $\hat g$.
- **Note**: Omitting the left-hand absolute value in Equations (22a)–(22c) allows arbitrarily steep negative trial slopes to pass without satisfying weak curvature or strong Wolfe; omitting the right-hand absolute value in Algorithms 3 and 4 makes the right-hand side strictly negative along every descent direction ($d^T M g = d^T r < 0$), so for $c_2 > 0$ no step size can ever pass.
- **Counterexamples and formalization**:
  - In `Papers/arxiv_2606_09465/MetricFreeLineSearch.lean`, `printedStrongCurvature_erratum` proves on $f(x) = (x - 1)^2$ at $x = 0$, $d = 1$, $c_2 = 1/2$, $\alpha = 1/100$ that Armijo ($c_1 = 1/4$) and all three printed one-sided conditions (`eucPrintedStrongCurvature`, `riemPrintedStrongCurvature`, `mfPrintedStrongCurvature`) hold while weak curvature, standard strong curvature (`eucStrongCurvature`, `riemStrongCurvature`, `mfStrongCurvature`), and `Optimization.SatisfiesStrongWolfe` fail. `mfStrongCurvature_iff_weak_and_printed` formalizes the exact repair when $Df(x)[d] \le 0$.
  - In `Papers/arxiv_2606_09465/SphereModel.lean`, `not_curvCheckMetricFreePrinted_of_descent` and `not_curvCheckClassicalPrinted_of_descent` prove the general impossibility along descent directions for $c_2 > 0$, `sphere_printed_curvature_erratum_witness` exhibits a concrete $S^1$ step where both printed checks (`curvCheckClassicalPrinted`, `curvCheckMetricFreePrinted`) fail while both repaired checks (`curvCheckClassicalStrong`, `curvCheckMetricFreeStrong`) succeed, and `curvCheckClassicalStrong_iff_curvCheckMetricFreeStrong` proves equivalence of the repaired algorithms.

### 4. Barzilai–Borwein Numerator Index and Unparenthesized Difference (Section 4.4)

- **Source locations**: Section 4.4, Equation (24b) (Riemannian $\alpha_k^{\mathrm{long}}$) and Equation (24c) (metric-free $\alpha_k^{\mathrm{short}}$).
- **Compiled statements**:
  - Equation (24b) prints $\alpha_k^{\mathrm{long}} = \frac{\alpha_{k-1}\|\mathrm{grad}\,f(x_k)\|_{x_{k-1}}^2}{\langle \mathcal{T}(\mathrm{grad}\,f(x_{k-1})),\, \mathcal{T}(\mathrm{grad}\,f(x_{k-1})) - \mathrm{grad}\,f(x_k) \rangle_{x_k}}$ with $\mathrm{grad}\,f(x_k)$ inside the norm at $x_{k-1}$ instead of $\mathrm{grad}\,f(x_{k-1})$.
  - Equation (24c) prints $\alpha_k^{\mathrm{short}} = \frac{\alpha_{k-1} Df(x_{k-1})[\mathrm{grad}\,f(x_{k-1})] - Df(x_k)[\mathcal{T}(\mathrm{grad}\,f(x_{k-1}))]}{Df(x_{k-1})[\mathrm{grad}\,f(x_{k-1})] + Df(x_k)[\mathrm{grad}\,f(x_k) - 2\mathcal{T}(\mathrm{grad}\,f(x_{k-1}))]}$ without parentheses multiplying $\alpha_{k-1}$ across both numerator terms.
- **Note**: In both expressions, the intended formula replaces $x_k - x_{k-1}$ by $-\alpha_{k-1}\mathrm{grad}\,f(x_{k-1})$, giving $\alpha_{k-1}\|\mathrm{grad}\,f(x_{k-1})\|_{x_{k-1}}^2$ in Equation (24b) and $\alpha_{k-1}\bigl(Df(x_{k-1})[\mathrm{grad}\,f(x_{k-1})] - Df(x_k)[\mathcal{T}(\mathrm{grad}\,f(x_{k-1}))]\bigr)$ in Equation (24c).
- **Counterexamples and formalization**: `Papers/arxiv_2606_09465/MetricFreeLineSearch.lean` formalizes both the repaired (`riemBBLong`, `mfBBLong`, `riemBBShort`, `mfBBShort`) and printed (`riemPrintedBBLong`, `mfPrintedBBShort`) expressions, proves exact Euclidean and isometric-transport equivalence for the amended formulas (`eucBBLong_eq_riemBBLong`, `riemBBLong_eq_mfBBLong`, `eucBBShort_eq_riemBBShort`, `riemBBShort_eq_mfBBShort`), and separates the printed expressions from the true Barzilai–Borwein step size on $f(x) = \frac{1}{2} x^2$ in `bb_errata_counterexamples` ($1/4 \ne 1$ and $3/4 \ne 1$).

## Source & Attribution

- **Title**: *Metric-Free Riemannian Optimization*
- **Author(s)**: Jonas Püschel
- **Copyright**: Copyright © 2026 Jonas Püschel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.09465 (`arXiv:2606.09465v2`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Assumptions

All formalized results in this project are proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms, external pillar axioms, or open-conjecture hypotheses.

- **Formalized mathematical content (Sections 2–5 and Section 6.1)**:
  - **Section 2 (Preliminaries)**: strong (Hilbert) and finite-dimensional Riemannian gradients, weak-Riemannian non-existence on incomplete pre-Hilbert manifolds (`weakRiemannian_not_exists_mgradient`), Euclidean and retraction line-search steps (`eucLineStep`, `riemLineStep`), retractions, local inverse retractions, homogeneous/linear/isometric vector transports, differentiated retraction transport, and the line-search slope chain rule along retraction rays.
  - **Section 3 (Euclidean PCG via Metric Change)**: quadratic energy functional $\mathcal{E}(x) = \frac{1}{2} x^T A x - x^T b$, `M`-induced inner product, `M`-gradient $M^{-1}(Ax - b)$ and `M`-Hessian $M^{-1} A$, step-size equivalence, and full iterate equivalence between $\langle \cdot, \cdot \rangle_M$-CG and classical PCG (both for the printed update scalar and for the standard Fletcher–Reeves ratio, with one-step $A$-conjugacy and two-step convergence on a concrete $2\times 2$ witness).
  - **Section 4 (Metric-Free Riemannian Optimization)**: metric-change Riesz representation and `TauCeti.WithMetric` gradient transformation, transported difference vs. split gradient pairings (isometric coincidence and non-isometric counterexample), invariance of Euclidean second derivatives vs. curvature dependence of geodesic second derivatives, descent / sufficient descent / angle conditions, Armijo / Goldstein / weak & strong curvature conditions and `Optimization.SatisfiesWeakWolfe` / `SatisfiesStrongWolfe` bridges, Polyak and Barzilai–Borwein step sizes, backtracking slopes, and RCG parameters (HS, FR, PRP, DY, and hybrid).
  - **Section 5 (Banach & Finsler Manifolds)**: cotangent differential section $Df : M \to T^*M$, vector-back transports, cotangent connections, the Banach Newton equation $Q_{Df(x)} \circ D^2 f(x)(\delta x) + Df(x) = 0$, Banach line-search compatibility (`IsArmijoStep`, `IsGoldsteinStep`, `IsWeakCurvatureStep`, `IsStrongCurvatureStep`, and strong-Wolfe step existence via `exists_satisfiesStrongWolfe_of_hasDerivAt_of_bddBelow`), Golomb–Tapia metric/Finsler gradients (`NormedSpace.metricGradientSet`, closedness, convexity, reflexivity existence, strict-convexity uniqueness, Hilbert/Riemannian singleton reduction), Finsler optimization parameter identities, and sharpness witnesses on $\ell^4$, $\ell^\infty$, and $\ell^1$.
  - **Section 6.1 (Sphere Eigenvalue Model Problem)**: 1D/2D discrete Dirichlet Laplacians (`Matrix.poissonTridiag`, `Matrix.laplacian2D`, `NumericalAnalysis.dirichletLaplacian2DMatrix`), positive definiteness and $\lambda_{\min} \to 0$ as $m \to \infty$, Rayleigh quotient minimization on $S^d$, Euclidean and `M`-metric gradients (`sphereEucGrad`, `sphereMGrad`, `TauCeti.WithMetric`), radial projection retraction, equivalence of classical and metric-free strong-curvature checks, and counterexamples to the unguarded printed checks.
- **Empirical experiments (Section 6.2)**: Section 6.2 reports empirical Julia (`Manopt.jl` / `LimitedLDLFactorization.jl`) CPU timings and matrix-vector multiplication counts (`test_table.tex`, `test_plot.tex`) rather than mathematical theorems, and lies outside the scope of formal mathematical proof.
- **Statement discrepancies**: Verified printed formula discrepancies in `arXiv:2606.09465v2`—along with compiling counterexamples and amended formulations—are documented in `## Formalization Notes`.

## Module Map

### Supporting Reusable Library Modules (`PaperLib/`)

| Module | Contents |
|:--- |:--- |
| `PaperLib.Analysis.NormedSpace.MetricGradient` | Golomb–Tapia metric gradient sets in seminormed/normed spaces, norm-squared variational characterization, duality-map equivalence, closedness/convexity, existence in reflexive spaces, uniqueness under strict convexity, inner-product/Hilbert identification, scalar function steepest ascent/descent, and $\ell^2$/$\ell^\infty$/$\ell^1$/$c_{00}$ witnesses |
| `PaperLib.Optimization.FirstOrder.RiemannianRetraction` | $C^1$ retractions (`Optimization.Retraction`), local inverse retractions (`Optimization.InverseRetraction`), vector transports (`Optimization.VectorTransport`, `IsLinearVectorTransport`, `IsIsometricVectorTransport`), differentiated retraction transport, line-search slope chain rule, Euclidean and complete Riemannian (`riemannianExp`, `riemannianLog`, `geodesicParallelTransport`) instances, and sharpness witnesses |

### Paper Formalization Modules (`Papers/arxiv_2606_09465/`)

| Module | Paper Section | Contents |
|:--- |:--- |:--- |
| `Papers.arxiv_2606_09465` (`Papers/arxiv_2606_09465.lean`) | Umbrella | Top-level re-export of all paper formalization modules |
| `Papers.arxiv_2606_09465.EuclideanPCG` | Section 3 | Quadratic energy, `M`-gradient, `M`-Hessian, $\langle \cdot, \cdot \rangle_M$-CG vs. PCG iterate equivalence, standard Fletcher–Reeves conjugacy, and counterexample to printed FR ratio |
| `Papers.arxiv_2606_09465.MetricFreeRiemannian` | Sections 2.1, 2.3, 4.1–4.2 | Strong and finite-dimensional Riemannian gradients, metric change (`WithMetric`), transported vs. split pairings, second-order curvature dependence, search direction conditions, and `S²` counterexample for differentiated exponential vs. parallel transport |
| `Papers.arxiv_2606_09465.MetricFreeLineSearch` | Sections 4.3–4.5 | Armijo/Goldstein/Wolfe curvature equivalences, Polyak and Barzilai–Borwein step sizes, backtracking slopes, RCG parameters (HS, FR, PRP, DY, hybrid), and counterexamples for printed curvature, BB, and inverted FR/DY variants |
| `Papers.arxiv_2606_09465.BanachFinsler` | Section 5 | Cotangent differential section, vector-back transports, cotangent connection, Banach Newton equation, Banach Wolfe compatibility, Finsler metrics/gradients, Finsler optimization reductions, and $\ell^4$/$\ell^\infty$/$\ell^1$ witnesses |
| `Papers.arxiv_2606_09465.SphereModel` | Section 6.1 | 1D/2D discrete Dirichlet Laplacians ($\lambda_{\min} \to 0$), sphere Rayleigh minimization, Euclidean/`M`-metric gradients on $S^d$, radial projection retraction, curvature-check equivalence, and $S^1$ counterexample |
