# A Neural Operator View on U-Nets for Inverse Imaging Problems (`arXiv:2608.05839v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All items below refer to the compiled LaTeX source `main.tex` of Alexander Auras, Martin Burger, Samira Kabri, Michael Moeller, and Michael Schopf-Kuester, *A neural operator view on U-Nets for inverse imaging problems* (`arXiv:2608.05839v1`).

### 1. Redundant Outer $\mathcal{F}^{-1}$ in Corollary 3 (`aa_cor:exacttrigoconv`, `main.tex` line 366)

- **Source statement**: For trigonometric polynomials $\kappa, u : \mathbb{T}^2 \to \mathbb{C}$ with coefficients $\hat{\kappa}, \hat{u} \in \mathbb{C}^{m \times m}$ and $n \ge m$, Corollary 3 (`aa_cor:exacttrigoconv`) writes
  $$(\kappa * u)^n = \mathcal{F}^{-1}\bigl(\hat{\kappa} \operatorname{\hat{\ast}} u^n\bigr).$$
- **Note**: By Eq. (12) (`aa_eq:spectralConvolution`, `main.tex` line 358), the spectral convolution $\hat{\kappa} \operatorname{\hat{\ast}} u^n$ is already defined with an outer $\mathcal{F}^{-1}$, so it already returns grid values in the spatial domain rather than Fourier coefficients. Applying a second $\mathcal{F}^{-1}$ multiplies the $(0,0)$-mode by $n^2$ and reflects grid indices.
- **Counterexample & repair (`Papers/arxiv_2608_05839/SpectralConvolution.lean`)**:
  - `exacttrigoconv_misprint_counterexample` verifies that for $m = 1$, $n = 2$, and constant trigonometric polynomials $\kappa \equiv 1$, $u \equiv 1$ ($\hat{\kappa} = \hat{u} = 1$ on $[1]^2$), $\mathcal{F}^{-1}(\hat{\kappa} \operatorname{\hat{\ast}} u^2)_{(0,0)} = 4 \neq 1 = (\kappa * u)^2_{(0,0)}$.
  - `sampleTorusGrid_torusConv_trigPoly2D_eq_spectralConv` proves the amended identity $(\kappa * u)^n = \hat{\kappa} \operatorname{\hat{\ast}} u^n$ for all $0 < n$ and $m \le n$.

### 2. Omitted Zero-Padding on $[n]^2 \setminus [m]^2$ in Corollary 4 (`aa_cor:conversion`, `main.tex` line 396)

- **Source statement**: In the second identity of Corollary 4 (`aa_cor:conversion`),
  $$\hat{\kappa} \operatorname{\hat{\ast}} u = \frac{1}{n^2}\,(\mathcal{F}^{-1}\hat{\kappa}^n) * u,$$
  `main.tex` line 396 defines $\hat{\kappa}^n$ by
  $$\hat{\kappa}_k^n := \hat{\kappa}_k \text{ if } k \in [m]^2 \quad \text{and} \quad \hat{\kappa}_k^n := \hat{\kappa}_k \text{ if } k \in [n]^2 \setminus [m]^2.$$
- **Note**: Defining $\hat{\kappa}_k^n := \hat{\kappa}_k$ on $[n]^2 \setminus [m]^2$ repeats the $[m]^2$ branch instead of zero-padding $\hat{\kappa}$ outside $[m]^2$ (`main.tex` line 353). When $\hat{\kappa}$ is nonzero on $[n]^2 \setminus [m]^2$, the two sides disagree.
- **Counterexample & repair (`Papers/arxiv_2608_05839/SpectralConvolution.lean`)**:
  - `conversion_unpadded_misprint_counterexample` verifies that for $m = 1$, $n = 2$, $\hat{\kappa} \equiv 1$, and unit impulse $u = \mathbf{1}_{\{(0,0)\}}$, $(\hat{\kappa} \operatorname{\hat{\ast}} u)_{(-1,0)} = 1/4$, whereas using the unpadded $\hat{\kappa}$ on $[2]^2$ gives $\frac{1}{4}(\mathcal{F}^{-1}\hat{\kappa} * u)_{(-1,0)} = 0 \neq 1/4$.
  - `spectralConv_eq_discConvCirc_idft2D` proves the amended identity using `zeroPadGrid m κHat`.

### 3. Threshold Radius, Kernel Orientation & Boundary-Circle Sign Precision in Example 3 (`aa_ex:jumpexample`, `main.tex` lines 581–595)

- **Source statement**: For $u = c\,\mathbf{1}_{\overline{B_{1/4}(0)}}$ on $\Omega = (-0.5, 0.5)^2$, `main.tex` lines 581–585 consider $\kappa = (0, 1, -1)^T$ approximating $\partial_1 u$ and state that $\lim_{l \to \infty} \mathrm{Diff}^{l \cdot n}(\kappa, u^{l \cdot n})_{l \cdot i} = \partial_1 u(i/n)$ "as long as $i > 0$ or $\|i/n\| \neq 1/4$. However, if $i \le 0$ and $\|i/n\| = 4$, the differential layer approximates the jump and the above limit is infinity." Subsequently, `main.tex` lines 589 and 595 evaluate the jump at $\|i/n\| \ge 1/4$ and $\|(i_1, i_2 - 1)/n\| < 1/4$ with output $n\,c$ (resp. $c$).
- **Note**:
  1. **Radius `1/4` vs. `4`**: The circle of discontinuity is $\partial B_{1/4}(0)$ ($\|i/n\| = 1/4$), not $\|i/n\| = 4$ (every $i \in [n]^2$ satisfies $\|i/n\| < 1 < 4$).
  2. **Kernel orientation and sign (`main.tex:581` vs. `main.tex:589, 595`)**: Under the $3 \times 3$ matrix stencil convention of Example 2 (`aa_ex:dirderivative`, `main.tex:536–546`, where $(0, 0)$ is the center entry, $j_1$ is the row index, and $j_2$ is the column index), the literal column kernel $\kappa = (0, 1, -1)^T$ from `main.tex:581` is `jumpDiffKernelHoriz` (`dirDerivKernel 0 1 0`: $(0, 0) \mapsto 1$, $(1, 0) \mapsto -1$, moment $(1, 0)$, approximating $+\partial_1 u$), which yields $\mathrm{Diff}^n(\kappa_{\mathrm{horiz}}, u^n)_i = n(u^n_i - u^n_{(i_1 - 1, i_2)})$. No axis rotation, transpose, or reflection of $(0, 1, -1)^T$ changes the center entry $(0, 0)$ from $+1$ to $-1$. By contrast, the jump evaluation at $\|i/n\| \ge 1/4$ and $\|(i_1, i_2 - 1)/n\| < 1/4$ with positive output $+n\,c$ (resp. $+c$) in `main.tex:589, 595` shifts the second coordinate and flips the sign to $u^n_{(i_1, i_2 - 1)} - u^n_i$, which corresponds to the negated second-axis kernel `jumpDiffKernelVert` (`(0, 1) ↦ 1`, `(0, 0) ↦ -1`, i.e., `dirDerivKernel (-1) 0 0` or the negated horizontal row $(0, -1, 1)$, moment $(0, -1)$, approximating $-\partial_2 u$). Moreover, because $u = c\,\mathbf{1}_{\overline{B_{1/4}(0)}}$ equals $c$ on the closed disk $\|x\| \le 1/4$, the exact positive jump occurs at $\|i/n\| > 1/4$ and $\|(i_1, i_2 - 1)/n\| \le 1/4$ for `jumpDiffKernelVert`, and at $\|i/n\| \le 1/4$ and $\|(i_1 - 1, i_2)/n\| > 1/4$ for `jumpDiffKernelHoriz`.
  3. **Interior vs. boundary-circle coordinate sign**: Away from the circle ($\|i/n\| \neq 1/4$), the limit vanishes for every $i \in [n]^2$ regardless of sign. On the circle $\|i/n\| = 1/4$, the limit depends on the single directional coordinate rather than componentwise inequalities $i > 0$ or $i \le 0$: for the literal column kernel $\kappa = (0, 1, -1)^T$ (`jumpDiffKernelHoriz`, $+\partial_1 u$), the limit is $0$ whenever $i_1 > 0$ and diverges to $+\infty$ (for $c > 0$) whenever $i_1 \le 0$; for the negated second-axis kernel `jumpDiffKernelVert` ($-\partial_2 u$), the limit is $0$ whenever $i_2 > 0$, while for $i_2 \le 0$ and $c > 0$ the signed sequence equals $-(l \cdot n)\,c \to -\infty$ and its magnitude diverges to $+\infty$.
- **Formal verification & repair (`Papers/arxiv_2608_05839/JumpBVExample.lean`)**:
  - `norm_gridPoint_lt_four_of_mem` proves $\|i/n\| < 1$ and $\|i/n\| \neq 4$ for every $i \in [n]^2$.
  - `tendsto_diffConvLayer_jumpDiffKernelHoriz_of_norm_ne` and `tendsto_diffConvLayer_jumpDiffKernelVert_of_norm_ne` prove $\lim_{l \to \infty} \mathrm{Diff}^{l \cdot n}(\kappa, u^{l \cdot n})_{l \cdot i} = 0$ for every $n > 0$ and $i \in [n]^2$ with $\|i/n\| \neq 1/4$.
  - `tendsto_diffConvLayer_jumpDiffKernelHoriz_of_norm_eq_quarter_of_pos` / `_of_nonpos` and `tendsto_diffConvLayer_jumpDiffKernelVert_of_norm_eq_quarter_of_pos` / `_of_nonpos` (plus `tendsto_abs_diffConvLayer_jumpDiffKernelVert_of_norm_eq_quarter_of_nonpos` and concrete $n = 4$ witnesses) formalize the exact boundary-circle coordinate-sign dichotomy.
  - `discConvZero_jumpDiffKernelHoriz_eq_of_pos_jump` / `_of_neg_jump`, `exists_pos_jump_gridPoint_horiz`, `tendsto_supNorm_diffConvLayer_jumpDiffKernelHoriz`, and `tendsto_discConvZero_jumpDiffKernelHoriz_smoothRadialFun` (together with their `jumpDiffKernelVert` counterparts and $n = 5, c = 2$ witnesses) formalize the jump-height evaluation, sup-norm blowup, and smooth-radial vanishing for both kernels.

### 4. Sign and Cancellation Omissions in Footnote 5 (`main.tex` lines 630–631)

- **Source statement**: Choosing $u^n_{-j}(t_0) = \kappa_j \neq 0$ and $0$ elsewhere, Footnote 5 writes $\|u^n(t_0)\| = \kappa_j$ and
  $$\|u^n(t_1)\| \ge \bigl||\kappa_j| - |c|\,(\Delta t / \Delta x^\alpha)\,\kappa_j^2\bigr|.$$
- **Note**: For $\kappa_j < 0$, the sup-norm is $\|u^n(t_0)\|_\infty = |\kappa_j| \neq \kappa_j$. Moreover, when $j \neq (0,0)$, the initial spike at $-j$ can cancel against the update at $-j$ (for example when $\kappa_{(0,0)} < 0$ and $\kappa_j < 0$), so $\|u^n(t_1)\|_\infty$ need not satisfy $\bigl||\kappa_j| - |c|\,(\Delta t / \Delta x^\alpha)\,\kappa_j^2\bigr|$; evaluating at index $(0,0)$ instead gives the unconditional lower bound $\|u^n(t_1)\|_\infty \ge |u^n(t_1)_{(0,0)}| \ge |c|\,(\Delta t / \Delta x^\alpha)\,\kappa_j^2 - |\kappa_j|$, which still diverges to $+\infty$ as $|c|\,(\Delta t / \Delta x^\alpha) \to \infty$.
- **Counterexample & repair (`Papers/arxiv_2608_05839/DifferentialLayer.lean`)**:
  - `footnote5_literal_counterexample` verifies that for $n = 3$, $m = 3$, $\alpha = 1$, $\kappa_{(0,0)} = -10$, $\kappa_{(1,0)} = -1$, $j = (1,0)$, $c = 1/30$, and $\Delta t = 1$, we have $\|u^3(t_0)\|_\infty = 1 \neq -1 = \kappa_j$ and $\|u^3(t_1)\|_\infty = 1/10 < 9/10 = \bigl||\kappa_j| - |c|\,(\Delta t / \Delta x)\,\kappa_j^2\bigr|$.
  - `supNorm_finDiffReluStep_dirac_ge` and `tendsto_supNorm_finDiffReluStep_dirac` prove the repaired lower bound $|c\,\Delta t|\,n^\alpha\,\kappa_j^2 - |\kappa_j| \le \|u^n(t_1)\|_\infty$ and resulting divergence to $+\infty$.

### 5. Circular Boundary Model & 2D Generalization in Subsection 5.1 (`main.tex` lines 645–665)

- **Note**: Subsection 5.1 presents the projected-gradient-as-CNN toy example on 1D discretizations in $\mathbb{R}^n$, with discrete convolution $\tilde{A}u = \tilde{k} * u$ treated as self-adjoint for a symmetric Gaussian kernel $\tilde{k}$. In `Papers/arxiv_2608_05839/ProjectedGradientCNN.lean`, the 1D formulation is formalized on `ZMod n → ℝ` (explicitly identified with $\mathbb{R}^n$ via `zmod1DEquivFin : (ZMod n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)` and `euclideanZMod1DEquivFin : EuclideanSpace ℝ (ZMod n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)`) using circular discrete convolution `convOpCirc1D` so that `convOpCirc1D` is exact $\ell^2$-self-adjoint for symmetric kernels and satisfies `convOpCirc1D n n (circConvKernel1D m n kTilde) = convOpCirc1D m n kTilde ∘ convOpCirc1D m n kTilde` (`projGradStep1D_eq_cnnNet1Step1D`, `projGradStep1D_eq_cnnNet2Step1D`). The module also retains the 2D circular-grid generalization (`ZMod n × ZMod n → ℝ`: `projGradStep`, `cnnNet1Step`, `cnnNet2Step`).

## Source & Attribution

- **Title**: *A neural operator view on U-Nets for inverse imaging problems*
- **Author(s)**: Alexander Auras, Martin Burger, Samira Kabri, Michael Moeller, Michael Schopf-Kuester
- **Copyright**: Copyright © 2026 Alexander Auras, Martin Burger, Samira Kabri, Michael Moeller, Michael Schopf-Kuester (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.05839 (`arXiv:2608.05839v1`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers **every mathematical definition, lemma, proposition, theorem, corollary, and analytical example** in `main.tex` (`arXiv:2608.05839v1`, Sections 2–5.1). All declarations are enclosed inside `namespace Papers.arxiv_2608_05839` and proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.

- **Formalized mathematical content (Sections 2–5.1)**:
  - **Section 2 (Discrete U-Net)**: zero-centered index sets $[n]$ and $[n]^2$, spatial domain $\Omega = (-0.5, 0.5)^2$, modular identifications $[n] \simeq \mathbb{Z}/n\mathbb{Z}$, zero and circular padding modes, discrete convolution (Eq. (4), `aa_eq:discconvn`), receptive-field localization, and multi-channel convolutional blocks with and without bias (Eq. (5), `aa_eq:cnnconvlayer`).
  - **Subsection 3.1.1 (Discrete Fourier analysis & trigonometric interpolation)**: continuous convolution on $\Omega$ and $\mathbb{T}^2$ (Eq. (6), `aa_eq:contconv`), uniform $O(1/n)$ midpoint quadrature convergence (Eq. (7), `aa_eq:discreteIntegralApproximation`), 2D DFT and IDFT (Eqs. (8)–(9), `aa_eq:dft`, `aa_eq:idft`) bridged to `AddChar.dft`/`AddChar.dftInv` on $(\mathbb{Z}/n\mathbb{Z})^2$, exact DFT recovery for trigonometric polynomials, trigonometric interpolation (Eq. (11), `aa_eq:trigointerp`), and the Discrete Convolution Theorem (Theorem 2, `aa_thm:discconvthm`).
  - **Subsections 3.1.2–3.1.3 (Spectral convolutions & Spectral U-Net)**: spectral convolutional layers (Eq. (12), `aa_eq:spectralConvolution`), exact trigonometric-polynomial convolution (Corollary 3, `aa_cor:exacttrigoconv`, amended statement + counterexample to the extra $\mathcal{F}^{-1}$ misprint), multi-channel spectral blocks (Eq. (13), `aa_eq:fnoconvlayer`), failure of pointwise ReLU to preserve trigonometric polynomials or trigonometric-interpolation equivariance, spatial-to-spectral and spectral-to-spatial conversion (Corollary 4, `aa_cor:conversion`, amended statement + counterexample to the unpadded $\hat{\kappa}^n$ misprint), identity-approximation obstruction for $m < n$, and the Spectral U-Net architecture (Definition 1, `aa_def:spectralunet`) with zero-kernel residual identity preservation and trigonometric-interpolation resizing.
  - **Subsection 3.2 (Interpolating local kernels)**: piecewise bilinear kernel interpolation (Eq. (14), `aa_eq:bilinInterp`), compact support, interior and global continuity, convex bounds, exact reproduction and unique parameter determination for bilinear polynomials $k(x,y) = ax + by + cxy + d$ (Eq. (15), `aa_eq:bilinPoly`), and peak-height deficit and mass spreading on discretized Dirac identity kernels.
  - **Section 4 & Subsection 4.2 (Differential operators & PDE stability)**: zero-mean differential kernels (Eq. (16), `aa_eq:zeromeankernel`), $\mathrm{Diff}^n(\kappa, u)$ convergence to $\tilde{\kappa}\,u + \langle b, \nabla u \rangle$ (Lemma 5, `aa_lem:diffconvergence`, and Corollary 6), directional-derivative stencil, explicit finite-difference ReLU schemes (Eqs. (18)–(19), `aa_eq:residual_cnn`, `aa_eq:findiffscheme`), CFL step-count blowup, and conditional-stability failure ($\Delta t = 1/c$, Footnote 5 counterexample and corrected bound).
  - **Subsection 4.1 (Feature extraction in $BV(\Omega)$)**: $BV(\Omega)$ characterization and distributional divergence integration by parts, jump indicator $u = c\,\mathbf{1}_{\overline{B_{1/4}(0)}}$, finite vector-valued Radon distributional derivative measure $Du$ and exact Borel-set Gauss–Green formula over $\partial B_{1/4}(0)$, differential-layer sup-norm divergence $\|\mathrm{Diff}^n(\kappa, u^n)\|_\infty \to \infty$, coordinate-sign boundary-circle limits on $\|i/n\| = 1/4$, unscaled convolution jump height $\pm c$ recovery and sign compression, and vanishing interior limit of unscaled convolution on smooth radial functions with non-zero gradient.
  - **Subsection 5.1 (Projected gradient descent as CNN layers)**: 1D $\mathbb{R}^n$ (`ZMod n → ℝ` via `zmod1DEquivFin`) and 2D circular-grid (`ZMod n × ZMod n → ℝ`) circular convolution adjoint and self-adjointness, directional derivative of the nonnegative $\ell^1$-regularized least-squares objective, Euclidean projection onto $\{u \ge 0\}$ via ReLU, and exact equivalence of projected gradient descent (Eq. (22), `aa_eq:gradProj`) with the two residual CNN formulations (Eq. (23), `aa_eq:gradProj_net1`; Eq. (24), `aa_eq:gradProj_net2`).
- **Non-mathematical experimental content excluded**: Subsection 5.2 ("Limited angle CT post-processing", lines 750–916) reports empirical neural-network training benchmarks, GPU memory measurements, and MSE plots on simulated Radon-transform ellipses with no mathematical theorems or proofs, and is therefore outside formalization scope.

## Module Map

| Module | Source Section | Summary |
|:--- |:--- |:--- |
| `Papers/arxiv_2608_05839/ZeroCenteredGrid.lean` | Section 2 | Zero-centered indices `[n]`, `[n]^2`, $\Omega = (-0.5, 0.5)^2$, `gridPoint`, `ZMod n` equivalences |
| `Papers/arxiv_2608_05839/DiscreteConvolution.lean` | Section 2 | Zero/circular padding, `discConvZero`/`Circ`, `aa_ex:localizingkernel`, multi-channel conv blocks |
| `Papers/arxiv_2608_05839/DiscreteFourier.lean` | Subsection 3.1.1 | Torus convolution, midpoint quadrature, `dft2D`/`idft2D`, `aa_lem:exactdft`, `trigInterp`, `aa_thm:discconvthm` |
| `Papers/arxiv_2608_05839/SpectralConvolution.lean` | Subsections 3.1.2–3.1.3 | `spectralConv`, `aa_cor:exacttrigoconv`, ReLU band-limit failure, `aa_cor:conversion`, identity obstruction |
| `Papers/arxiv_2608_05839/SpectralUNet.lean` | Subsection 3.1.3 | `SpectralUNetParams`, `aa_def:spectralunet`, zero-kernel residual identity, `trigResize` variant |
| `Papers/arxiv_2608_05839/BilinearKernel.lean` | Subsection 3.2 | `bilinKernelInterp`, compact support, continuity, `bilinPoly` reproduction, Dirac kernel failure |
| `Papers/arxiv_2608_05839/DifferentialLayer.lean` | Section 4 & 4.2 | `diffConvLayer`, `aa_lem:diffconvergence`, `aa_ex:dirderivative`, CFL scheme & Footnote 5 instability |
| `Papers/arxiv_2608_05839/JumpBVMeasure.lean` | Subsection 4.1 | `BV(Ω)` divergence, Radon measure `jumpDistributionalDeriv` ($Du$), Borel-set Gauss–Green formulas |
| `Papers/arxiv_2608_05839/JumpBVExample.lean` | Subsection 4.1 | `aa_ex:jumpexample` boundary-circle limits, jump blowup, unscaled conv, `smoothRadialFun` vanishing |
| `Papers/arxiv_2608_05839/ProjectedGradientCNN.lean` | Subsection 5.1 | 1D (`ℝ^n`) & 2D circular adjoint, LASSO derivative, ReLU projection, Eqs. (22)–(24) equivalence |
