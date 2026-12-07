# Formalization of arXiv:2608.01304v1 — *High-order WENO-based semi-implicit Newton-type fast sweeping methods for static Hamilton-Jacobi equations*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Source paper**: Yuan Liu and Jianliang Qian, *High-order WENO-based semi-implicit Newton-type fast sweeping methods for static Hamilton-Jacobi equations*, `arXiv:2608.01304v1` (`report_staticHJ_arxiv.tex`)
- **Root module**: `Papers/arxiv-2608.01304.lean` (`Papers.arxiv_2608_01304`)

## Formalization Notes

The notes below record four statement discrepancies in the compiled LaTeX source `report_staticHJ_arxiv.tex` of Yuan Liu and Jianliang Qian, *High-order WENO-based semi-implicit Newton-type fast sweeping methods for static Hamilton-Jacobi equations*, `arXiv:2608.01304v1` (2026), together with compiling Lean 4 counterexamples on genuine carriers satisfying all standing and local assumptions of the paper and the amended statements proved in `Papers/arxiv-2608.01304/`.

---

### Discrepancy 1: Omission of $-2 T^{\mathrm{old}}_{i,j}$ Inside the Diffusive Numerators of the Point-Wise Sweeping Formula (Eq. (2.10))

1. **Compiled source location (`arXiv:2608.01304v1`)**:
   - `report_staticHJ_arxiv.tex`, Section 2, Eq. (2.10) (lines 214–222):
     \[
       T^{\mathrm{new}}_{i,j} = T^{\mathrm{old}}_{i,j} + \left(\frac{1}{\frac{\alpha^x}{\Delta x}+\frac{\alpha^y}{\Delta y}}\right)\Biggl[ f_{ij} - H\left(\frac{T_{i+1,j}-T_{i-1,j}}{2\Delta x}, \frac{T_{i,j+1}-T_{i,j-1}}{2\Delta y}\right) + \alpha^x \frac{T_{i+1,j}+T_{i-1,j}}{2\Delta x} + \alpha^y \frac{T_{i,j+1}+T_{i,j-1}}{2\Delta y} \Biggr].
     \]

2. **Note**:
   Solving the discrete Lax–Friedrichs equation $F_{ij}(T) = 0$ from Eq. (2.8) (lines 202–207) for the center value $T_{i,j}$ can be written equivalently either in residual-correction form
   \[
     T^{\mathrm{new}}_{i,j} = T^{\mathrm{old}}_{i,j} - \left(\frac{\alpha^x}{\Delta x} + \frac{\alpha^y}{\Delta y}\right)^{-1} F_{ij}(T^{\mathrm{old}})
     = T^{\mathrm{old}}_{i,j} + \left(\frac{\alpha^x}{\Delta x} + \frac{\alpha^y}{\Delta y}\right)^{-1}\Biggl[ f_{ij} - H(\cdots) + \alpha^x \frac{T_{i+1,j}+T_{i-1,j}-2T^{\mathrm{old}}_{i,j}}{2\Delta x} + \alpha^y \frac{T_{i,j+1}+T_{i,j-1}-2T^{\mathrm{old}}_{i,j}}{2\Delta y} \Biggr]
   \]
   or, after cancelling $T^{\mathrm{old}}_{i,j}$ against $-\left(\frac{\alpha^x}{\Delta x} + \frac{\alpha^y}{\Delta y}\right) T^{\mathrm{old}}_{i,j}$, in simplified closed form without the leading $T^{\mathrm{old}}_{i,j} +$ term (as in Kao, Osher, and Qian 2004; Zhang, Zhao, and Qian 2006). Eq. (2.10) retains the leading $T^{\mathrm{old}}_{i,j} +$ while omitting $-2 T^{\mathrm{old}}_{i,j}$ from both diffusive numerators. Consequently, whenever $\frac{\alpha^x}{\Delta x} + \frac{\alpha^y}{\Delta y} \neq 0$, the printed right-hand side exceeds the Gauss–Seidel update by $T^{\mathrm{old}}_{i,j}$, so any nonzero discrete steady state ($F_{ij}(T) = 0$ with $T_{i,j} \neq 0$) is mapped to $2 T_{i,j} \neq T_{i,j}$.

3. **Compiling Lean counterexample**:
   In `Papers/arxiv-2608.01304/ErrataCounterexamples.lean` (and `Papers/arxiv-2608.01304/GeneralizedEikonal.lean`):
   - `Papers.arxiv_2608_01304.literalPointwiseLFStep`: transcribes the printed right-hand side of Eq. (2.10).
   - `Papers.arxiv_2608_01304.literalPointwiseLFStep_sub_pointwiseLFStep`: proves that `literalPointwiseLFStep - pointwiseLFStep = tOld` whenever $\frac{\alpha^x}{\Delta x} + \frac{\alpha^y}{\Delta y} \neq 0$.
   - `Papers.arxiv_2608_01304.erratum1_h8_strict_viscosity_counterexample`: on a $3 \times 3$ grid for `generalizedEikonal2D (1/2) (1/4) 2` ($F = 2 > 0$, moving-fluid velocity $\mathbf{v} = (\frac{1}{2}, \frac{1}{4})$, $\Delta x = \Delta y = 1 > 0$, strict viscosity parameters $\alpha^x = \frac{5}{2} > \frac{5}{4} = 1 + |v_1 / F|$ and $\alpha^y = \frac{9}{4} > \frac{9}{8} = 1 + |v_2 / F|$), the smooth affine traveltime $T_{i,j} = \frac{3}{5} i + \frac{4}{5} j + 1$ with $f \equiv \frac{3}{4}$ satisfies `lfResidual2D = 0` and is fixed by `pointwiseLFStep` and `pointwiseLFUpdate` ($T_{1,1} = \frac{12}{5}$), whereas `literalPointwiseLFStep` evaluates to $\frac{24}{5} \neq \frac{12}{5}$.

4. **Amended formalization**:
   `Papers.arxiv_2608_01304.pointwiseLFStep` and `Papers.arxiv_2608_01304.pointwiseLFUpdate` in `Papers/arxiv-2608.01304/GeneralizedEikonal.lean`, linked by `Papers.arxiv_2608_01304.pointwiseLFStep_eq_pointwiseLFUpdate`, `Papers.arxiv_2608_01304.pointwiseLFStep_eq_self_iff`, and `Papers.arxiv_2608_01304.pointwiseLFStep_mono`.

---

### Discrepancy 2: Sign of the Diagonal Term in the Column-Wise Nonlinear Equation (Eq. (3.4))

1. **Compiled source location (`arXiv:2608.01304v1`)**:
   - `report_staticHJ_arxiv.tex`, Section 3.1, Eq. (3.4) (lines 239–247):
     \[
       F_{ij}(T^*_{i-1,j}, T^*_{i,j}, T^*_{i+1,j}) = H\left(\frac{T^*_{i+1,j}-T^*_{i-1,j}}{2\Delta x}, \frac{T_{i,j+1}-T_{i,j-1}}{2\Delta y}\right) - \alpha^x \frac{T^*_{i+1,j}+T^*_{i-1,j}}{2\Delta x} - \alpha^y \frac{T_{i,j+1}+T_{i,j-1}}{2\Delta y} - \left(\frac{\alpha^x}{\Delta x}+\frac{\alpha^y}{\Delta y}\right) T^*_{i,j} - f_{i,j}.
     \]

2. **Note**:
   Expanding the diffusive terms $-\alpha^x \frac{T_{i+1,j}+T_{i-1,j}-2T_{i,j}}{2\Delta x} - \alpha^y \frac{T_{i,j+1}+T_{i,j-1}-2T_{i,j}}{2\Delta y}$ in Eq. (2.8) (lines 202–207) produces $+\left(\frac{\alpha^x}{\Delta x} + \frac{\alpha^y}{\Delta y}\right) T^*_{i,j}$, matching the positive Jacobian diagonal $a_i = \frac{\partial F_{i,j}}{\partial T_{i,j}} = \frac{\alpha^x}{\Delta x} + \frac{\alpha^y}{\Delta y}$ in Eq. (3.7) (line 289). Eq. (3.4) prints a minus sign on $-\left(\frac{\alpha^x}{\Delta x}+\frac{\alpha^y}{\Delta y}\right) T^*_{i,j}$, shifting $F_{ij}$ by $-2\left(\frac{\alpha^x}{\Delta x}+\frac{\alpha^y}{\Delta y}\right) T^*_{i,j}$ and giving $\frac{\partial F_{i,j}}{\partial T_{i,j}} = -\left(\frac{\alpha^x}{\Delta x}+\frac{\alpha^y}{\Delta y}\right) < 0$.

3. **Compiling Lean counterexample**:
   In `Papers/arxiv-2608.01304/ErrataCounterexamples.lean` (and `Papers/arxiv-2608.01304/LineNewtonJacobian.lean`):
   - `Papers.arxiv_2608_01304.literalColResidualComponent`, `Papers.arxiv_2608_01304.literalColResidualVec`, and `Papers.arxiv_2608_01304.literalColJacobian`: transcribe printed Eq. (3.4) and its Fréchet derivative (`Papers.arxiv_2608_01304.hasFDerivAt_literalColResidualVec`).
   - `Papers.arxiv_2608_01304.erratum2_h10_strict_viscosity_counterexample`: on the same $3 \times 3$ generalized Eikonal setup ($F = 2 > 0$, $\mathbf{v} = (\frac{1}{2}, \frac{1}{4})$, $\Delta x = \Delta y = 1$, $\alpha^x = \frac{5}{2} > \frac{5}{4}$, $\alpha^y = \frac{9}{4} > \frac{9}{8}$, $T_{i,j} = \frac{3}{5} i + \frac{4}{5} j + 1$, $f \equiv \frac{3}{4}$), `lfResidual2D = 0` and repaired `colResidualVec = 0`, whereas `literalColResidualVec` evaluates to $-\frac{114}{5} \neq 0$ and its Fréchet derivative diagonal is $-\frac{19}{4} < 0$ (opposing `colNewtonJacobian` diagonal $+\frac{19}{4} > 0$).

4. **Amended formalization**:
   `Papers.arxiv_2608_01304.colResidualComponent` and `Papers.arxiv_2608_01304.colResidualVec` in `Papers/arxiv-2608.01304/LineNewtonJacobian.lean`, verified equivalent to `Papers.arxiv_2608_01304.lfResidual2D` (`Papers.arxiv_2608_01304.colResidualVec_apply_eq_lfResidual2D`) and differentiated to `Papers.arxiv_2608_01304.colNewtonJacobian` (`Papers.arxiv_2608_01304.hasFDerivAt_colResidualVec`).

---

### Discrepancy 3: Artificial Viscosity Coefficient $\alpha^x$ Printed in Place of $\alpha^y$ in the Row-Wise Jacobian (Eqs. (3.11)–(3.13))

1. **Compiled source location (`arXiv:2608.01304v1`)**:
   - `report_staticHJ_arxiv.tex`, Section 3.1, Eqs. (3.11)–(3.13) (lines 312–316):
     \[
       a_j = \frac{\alpha^x}{\Delta x} + \frac{\alpha^y}{\Delta y}, \qquad
       b_j = \frac{\partial F_{i,j}}{\partial T_{i,j-1}} = -\left(\frac{\partial H}{\partial v}\right)_{i,j} \cdot \frac{1}{2\Delta y} - \frac{\alpha^x}{2\Delta y}, \qquad
       c_j = \frac{\partial F_{i,j}}{\partial T_{i,j+1}} = \left(\frac{\partial H}{\partial v}\right)_{i,j} \cdot \frac{1}{2\Delta y} - \frac{\alpha^x}{2\Delta y}.
     \]

2. **Note**:
   Differentiating $F_{ij}(T)$ in Eq. (2.8) with respect to $T_{i,j-1}$ and $T_{i,j+1}$ differentiates the $y$-direction diffusive term $-\alpha^y \frac{T_{i,j+1}+T_{i,j-1}-2T_{i,j}}{2\Delta y}$, producing $-\frac{\alpha^y}{2\Delta y}$ rather than $-\frac{\alpha^x}{2\Delta y}$. When $\alpha^x$ is used in $b_j$ and $c_j$, the viscosity bounds $\alpha^x > \max|\partial H / \partial u|$ and $\alpha^y > \max|\partial H / \partial v|$ no longer imply strict diagonal dominance or invertibility of $\nabla \mathbf{F}_i$ in Eq. (3.10) (line 297): on anisotropic grids or $x$-aligned flows where $\alpha^x / (2\Delta y) \ge \alpha^x / \Delta x + \alpha^y / \Delta y$, the printed matrix $\nabla \mathbf{F}_i$ can lose diagonal dominance and become singular.

3. **Compiling Lean counterexample**:
   In `Papers/arxiv-2608.01304/ErrataCounterexamples.lean` (and `Papers/arxiv-2608.01304/LineNewtonJacobian.lean`):
   - `Papers.arxiv_2608_01304.literalRowJacobian`: transcribes printed Eqs. (3.11)–(3.13).
   - `Papers.arxiv_2608_01304.erratum3_h15_singular_jacobian_counterexample`: for $N = 4$ ($2 \times 2$ interior row), `generalizedEikonal2D (1/2) 0 1` ($F = 1 > 0$, $\mathbf{v} = (\frac{1}{2}, 0)$), $\Delta x = 4 > 0$, $\Delta y = 1 > 0$, strict viscosity parameters $\alpha^x = 8 > \frac{3}{2} = 1 + |v_1 / F|$ and $\alpha^y = 2 > 1 = 1 + |v_2 / F|$, and smooth-locus gradient $(u, v) = (1, 0)$ where $\frac{\partial H}{\partial v} = 0$, the printed matrix `literalRowJacobian` equals $\begin{pmatrix} 4 & -4 \\ -4 & 4 \end{pmatrix}$, failing strict row diagonal dominance and having $\det = 0$ with nonzero kernel vector $(1, 1)^\top$, whereas repaired `rowNewtonJacobian` equals $\begin{pmatrix} 4 & -1 \\ -1 & 4 \end{pmatrix}$, which is strictly row diagonally dominant with positive Thomas pivots and $\det = 15 > 0$.

4. **Amended formalization**:
   `Papers.arxiv_2608_01304.rowNewtonJacobian` and `Papers.arxiv_2608_01304.rowNewtonStep` in `Papers/arxiv-2608.01304/LineNewtonJacobian.lean`, accompanied by `Papers.arxiv_2608_01304.hasFDerivAt_rowResidualVec`, `Papers.arxiv_2608_01304.isStrictlyRowDiagDominant_rowNewtonJacobian`, `Papers.arxiv_2608_01304.thomasPivots_pos_rowNewtonJacobian`, and `Papers.arxiv_2608_01304.det_pos_rowNewtonJacobian`.

---

### Discrepancy 4: Coefficient $3433$ Printed in Place of $3443$ in WENO7 Smoothness Indicator $\beta_2$ (Eq. (3.22))

1. **Compiled source location (`arXiv:2608.01304v1`)**:
   - `report_staticHJ_arxiv.tex`, Section 3.3.2, Eq. (3.22) (lines 480–482):
     \begin{align*}
       \beta_2 ={}& \frac{\Delta^+_x T_{i-2,j}}{\Delta x}\left(547\frac{\Delta^+_x T_{i-2,j}}{\Delta x}-2522\frac{\Delta^+_x T_{i-1,j}}{\Delta x}+1922\frac{\Delta^+_x T_{i,j}}{\Delta x}-494\frac{\Delta^+_x T_{i+1,j}}{\Delta x}\right) \\
       &+\frac{\Delta^+_x T_{i-1,j}}{\Delta x}\left(3433\frac{\Delta^+_x T_{i-1,j}}{\Delta x}-5966\frac{\Delta^+_x T_{i,j}}{\Delta x}+1602\frac{\Delta^+_x T_{i+1,j}}{\Delta x}\right) \\
       &+\frac{\Delta^+_x T_{i,j}}{\Delta x}\left(2843\frac{\Delta^+_x T_{i,j}}{\Delta x}-1642\frac{\Delta^+_x T_{i+1,j}}{\Delta x}\right)+267\left(\frac{\Delta^+_x T_{i+1,j}}{\Delta x}\right)^2.
     \end{align*}

2. **Note**:
   By mirror symmetry of the four WENO7 substencils on $[-1, 0]$ (Balsara and Shu, *J. Comput. Phys.* 160 (2000), 405–452, cited at line 470) — and as already printed in $\beta_1$ on line 477 — the integer-scaled $L^2(-1, 0)$ smoothness indicator $240 \sum_{l=1}^3 \int_{-1}^0 (p_2^{(l)}(x))^2 \, \mathrm{d}x$ has coefficient $3443$ on $\left(\frac{\Delta^+_x T_{i-1,j}}{\Delta x}\right)^2$. Printing $3433$ subtracts $10\left(\frac{\Delta^+_x T_{i-1,j}}{\Delta x}\right)^2$ from the positive semidefinite quadratic form:
   - On smooth affine traveltime $T(x, y) = x$ (where every divided difference equals $1$), the printed formula gives $\beta_2 = 547 - 2522 + 1922 - 494 + 3433 - 5966 + 1602 + 2843 - 1642 + 267 = -10 < 0$ instead of $0$.
   - For every $\varepsilon_{\mathrm{weno}} > 0$, on the smooth linear function $T(x, y) = \sqrt{\varepsilon_{\mathrm{weno}} / 10}\, x$, the printed indicator yields $\varepsilon_{\mathrm{weno}} + \beta_2 = 0$, causing division by zero in $\alpha_2 = d_2 / (\varepsilon_{\mathrm{weno}} + \beta_2)^2$ (Eq. (3.18), line 448).
   - At $\varepsilon_{\mathrm{weno}} = 10^{-9}$ on $T(x, y) = x$, all denominators $(\varepsilon_{\mathrm{weno}} + \beta_k)^2$ are nonzero, yet $\beta_0 = \beta_1 = \beta_3 = 0$ and $\beta_2 = -10$ prevent $\omega_k$ from recovering the optimal seventh-order linear weights $d_k$ ($\omega_2 \approx 5.14 \times 10^{-21} \neq \frac{18}{35}$).

3. **Compiling Lean counterexample**:
   In `Papers/arxiv-2608.01304/ErrataCounterexamples.lean`:
   - `Papers.arxiv_2608_01304.literalWeno7Beta2`, `Papers.arxiv_2608_01304.literalWeno7Beta`, and `Papers.arxiv_2608_01304.literalWeno7Weights`: transcribe printed $\beta_2$ and the resulting WENO7 nonlinear weights.
   - `Papers.arxiv_2608_01304.literalWeno7Beta2_eq_sub_ten_sq`: proves `literalWeno7Beta2 D = NumericalAnalysis.hjWeno7Beta D 2 - 10 * (D 3) ^ 2`.
   - `Papers.arxiv_2608_01304.erratum4_w6_weno7_beta2_counterexample`: proves (1) negativity `literalWeno7Beta2 (fun _ ↦ 1) = -10 < 0` on $T(x) = x$, (2) exact denominator vanishing $\varepsilon + \beta_2 = 0$ for every $\varepsilon > 0$ on $T(x) = \sqrt{\varepsilon / 10}\, x$, and (3) $\omega_2 \neq \frac{18}{35}$ at $\varepsilon_{\mathrm{weno}} = 10^{-9}$ on $T(x) = x$, alongside `NumericalAnalysis.hjWeno7Beta_eq_240_mul_balsaraShuBeta` and optimal weight recovery for the repaired indicator.

4. **Amended formalization**:
   `NumericalAnalysis.hjWeno7Beta` in `PaperLib/NumericalAnalysis/FiniteDifference/HjWeno/Weno7.lean` (and `Papers.arxiv_2608_01304.gridWeno7XMinus` in `Papers/arxiv-2608.01304/HighOrderWenoSchemes.lean`), proved equal to $240$ times the exact Balsara–Shu $L^2(-1, 0)$ integral (`NumericalAnalysis.hjWeno7Beta_eq_240_mul_balsaraShuBeta`), nonnegative (`NumericalAnalysis.hjWeno7Beta_nonneg`), and zero if and only if all four divided differences coincide (`NumericalAnalysis.hjWeno7Beta_eq_zero_iff`).

---

### Minor Exposition & Notation Notes (Non-Hypothesis Clarifications)

- **Semi-implicit vs. exact WENO Jacobian phrasing (`report_staticHJ_arxiv.tex`, line 147 vs. lines 225–233 and 1635)**: Section 1 (line 147) remarks in summary prose that incorporating higher-order WENO approximations preserves the tridiagonal Jacobian $\nabla \mathbf{F}_j$, whereas Section 3 (lines 225–233) and Section 5 (line 1635) state the precise semi-implicit formulation: high-order WENO reconstructions enter the Lax–Friedrichs residual explicitly while the Newton matrix $\nabla \mathbf{F}_j$ / $\nabla \mathbf{F}_i$ retains the first-order Lax–Friedrichs discretization (Eqs. (3.1)–(3.2), (3.7)–(3.9), (3.11)–(3.13)). `Papers/arxiv-2608.01304/HighOrderWenoSchemes.lean` formalizes this semi-implicit Newton–WENO update and proves that the exact Fréchet Jacobian of the fifth-order linear WENO5 Lax–Friedrichs residual is genuinely non-tridiagonal (bandwidth $> 1$), confirming why the first-order semi-implicit Jacobian is essential.
- **Example 4.2 equation cross-reference (`report_staticHJ_arxiv.tex`, Example 4.2, line 740)**: cites Eq. (1.2) with $\mathbf{v} = 0$ and $f(x, y) = 1$ for $T(x, y) = \sqrt{x^2 + y^2}$, which satisfies $\|\nabla T\| = 1$, i.e., the standard isotropic Eikonal equation (Eq. (1.3)) with $f = 1$ or equivalently Eq. (1.2) with $F \equiv 1$ and $f = 0$ (`Papers/arxiv-2608.01304/NumericalBenchmarks.lean`).
- **Example 4.7 WENO9 mesh-size text vs. caption (`report_staticHJ_arxiv.tex`, Example 4.7, line 1389 vs. Figure 4.2, line 1433)**: prose on line 1389 writes $h = 0.025$ for WENO9 while the caption of Figure 4.2 writes $h = 0.0025$; our analytical wave-speed bounds, reflection symmetry across $x = 0.5$, and viscosity domination in `Papers/arxiv-2608.01304/NumericalBenchmarks.lean` hold for every $h > 0$.

## Source & Attribution

- **Title**: *High-order WENO-based semi-implicit Newton-type fast sweeping methods for static Hamilton-Jacobi equations*
- **Authors**: Yuan Liu and Jianliang Qian
- **Source**: [`https://arxiv.org/abs/2608.01304`](https://arxiv.org/abs/2608.01304) (`arXiv:2608.01304v1`, dated `2026-08-02`)
- **Copyright & Public Domain Dedication**: Dedicated to the public domain (2026) by the original authors under **CC0 1.0 Universal**
- **Source Paper License**: CC0 1.0 Universal ([`https://creativecommons.org/publicdomain/zero/1.0/`](https://creativecommons.org/publicdomain/zero/1.0/), legal code at [`https://creativecommons.org/publicdomain/zero/1.0/legalcode`](https://creativecommons.org/publicdomain/zero/1.0/legalcode))
- **Disclaimer of Warranties**: The source work is provided as-is without warranties of any kind under Section 4(b) of CC0 1.0 Universal ([`https://creativecommons.org/publicdomain/zero/1.0/legalcode`](https://creativecommons.org/publicdomain/zero/1.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules together with `README.md` are an AI-generated formalization adapted from `arXiv:2608.01304v1`, translating and formally verifying the mathematical formulations, algorithms, analytical benchmarks, and discrepancy counterexamples in Lean 4. No endorsement by or affiliation with the original authors or institutions is implied.

## Scope

- **Formalized mathematical scope**: Covers the mathematical formulations, algorithms, and analytical properties of Sections 1–5 of `arXiv:2608.01304v1`: the continuous static Hamilton–Jacobi and generalized Eikonal BVP in $\mathbb{R}^n$ and $\mathbb{R}^2$, Lax–Friedrichs numerical Hamiltonians and monotone point-wise Gauss–Seidel sweeping, column- and row-wise tridiagonal Newton Jacobians with strict row diagonal dominance, Thomas algorithm solvability, Varah $\ell_\infty$ bounds, Algorithms 1–3 with transpose duality and steady-state fixed-point characterizations, fifth-, seventh-, and ninth-order HJ-WENO derivative reconstructions and semi-implicit Newton–WENO sweeps, exact non-tridiagonality of the fifth-order linear WENO5 Jacobian, the 3D $i$-line Newton solver and 4-direction sweep complexity, and analytical PDE/WENO/viscosity verification of all eight benchmark examples in Section 4.
- **Outside formal scope**: Empirical floating-point grid-refinement runs, iteration counts, CPU timings, plotted convergence tables, and contour plots from Section 4 are formalized through their analytical exact solutions, WENO truncation-error rates, symmetries, and Jacobian stability bounds rather than executed as floating-point PDE simulations inside Lean.

## Reusable Supporting Infrastructure (`PaperLib/`)

| Module | Lines | Main Results |
|:--- | ---: |:--- |
| `PaperLib/NumericalAnalysis/LinearAlgebra/Tridiagonal.lean` | 828 | General (nonsymmetric) tridiagonal matrices (`Matrix.tridiag`), strict row diagonal dominance criteria, $O(n)$ Thomas solver (`Matrix.thomasSolve`) with exact `LU` factorization and determinant product formula, positive pivot preservation, Varah $\ell_\infty$ bounds (`Matrix.norm_thomasSolve_le_of_pos_le_rowDomMargin`), and $3 \times 3$ pivot-breakdown witnesses |
| `PaperLib/NumericalAnalysis/FiniteDifference/HjWeno/Weights.lean` | 598 | General `r`-stencil WENO nonlinear weights (`wenoRawWeight`, `wenoWeights`, `wenoRecon`), `fdStencilOp`, arbitrary-order $\mathcal{O}(h^p)$ Taylor consistency (`fdStencilOp_sub_deriv_isBigO`), Balsara–Shu $L^2(-1, 0)$ smoothness indicators (`balsaraShuBeta`), and `r = 2` WENO3 witness |
| `PaperLib/NumericalAnalysis/FiniteDifference/HjWeno/Weno5.lean` | 650 | Fifth-order HJ-WENO5 left/right reconstructions (`hjWeno5Left`, `hjWeno5Right`), Jiang–Shu indicators (`hjWeno5Beta`), quadratic Lagrange Balsara–Shu equivalence, degree-3/degree-5 exactness, $\mathcal{O}(h^5)$ Taylor consistency, and multi-D cubic exactness |
| `PaperLib/NumericalAnalysis/FiniteDifference/HjWeno/Weno7.lean` | 798 | Seventh-order HJ-WENO7 reconstructions (`hjWeno7Left`, `hjWeno7Right`), repaired Balsara–Shu smoothness indicators (`hjWeno7Beta_eq_240_mul_balsaraShuBeta`), nonnegativity, degree-4/degree-7 exactness, and $\mathcal{O}(h^7)$ Taylor consistency |
| `PaperLib/NumericalAnalysis/FiniteDifference/HjWeno/Weno9.lean` | 960 | Ninth-order HJ-WENO9 reconstructions (`hjWeno9Left`, `hjWeno9Right`), integer-scaled Balsara–Shu smoothness indicators (`hjWeno9Beta_eq_5040_mul_balsaraShuBeta`), degree-5/degree-9 exactness, and nonlinear $\mathcal{O}(h^5)$ / linear $\mathcal{O}(h^9)$ consistency |
| `PaperLib/NumericalAnalysis/FiniteDifference/HjWeno.lean` | 61 | Topic umbrella re-exporting `Weights`, `Weno5`, `Weno7`, and `Weno9` |

## Source-to-Lean Correspondence

| Paper Item (`report_staticHJ_arxiv.tex`) | Primary Lean Module(s) | Key Declarations |
|:--- |:--- |:--- |
| §1–2 Continuous BVP, generalized/isotropic Eikonal & Lipschitz/derivative bounds (Eqs. (1.1)–(1.3), (2.1), (2.5), lines 117–190) | `Papers/arxiv-2608.01304/GeneralizedEikonal.lean` | `Papers.arxiv_2608_01304.IsClassicalStaticHJSolutionOn`, `Papers.arxiv_2608_01304.generalizedEikonalHam`, `Papers.arxiv_2608_01304.isotropicEikonalHam`, `Papers.arxiv_2608_01304.generalizedEikonal2D`, `Papers.arxiv_2608_01304.abs_generalizedEikonalHam_sub_le`, `Papers.arxiv_2608_01304.generalizedEikonalDerivU`, `Papers.arxiv_2608_01304.regEikonalDerivU`, `Papers.arxiv_2608_01304.lfViscosityParam`, `Papers.arxiv_2608_01304.abs_generalizedEikonalDerivU_lt_lfViscosityParam` |
| §2 Lax–Friedrichs flux, stencil residual & point-wise sweeping (Eqs. (2.2)–(2.10), lines 170–222) | `Papers/arxiv-2608.01304/GeneralizedEikonal.lean` | `Papers.arxiv_2608_01304.lfNumHam`, `Papers.arxiv_2608_01304.lfNumHam_consistent`, `Papers.arxiv_2608_01304.lfNumHam_antitone_uPlus`, `Papers.arxiv_2608_01304.lfNumHam_monotone_uMinus`, `Papers.arxiv_2608_01304.lfCellStencilResidual`, `Papers.arxiv_2608_01304.lfResidual2D`, `Papers.arxiv_2608_01304.pointwiseLFUpdate`, `Papers.arxiv_2608_01304.pointwiseLFStep`, `Papers.arxiv_2608_01304.pointwiseLFStep_eq_self_iff`, `Papers.arxiv_2608_01304.pointwiseLFStep_mono` |
| §3.1 First-order differences, line-wise Newton Jacobians, Thomas stability & outflow BCs (Eqs. (3.1)–(3.15), lines 228–323) | `Papers/arxiv-2608.01304/LineNewtonJacobian.lean` | `Papers.arxiv_2608_01304.firstOrderDiffXMinus`, `Papers.arxiv_2608_01304.colResidualVec`, `Papers.arxiv_2608_01304.rowResidualVec`, `Papers.arxiv_2608_01304.colNewtonJacobian`, `Papers.arxiv_2608_01304.rowNewtonJacobian`, `Papers.arxiv_2608_01304.hasFDerivAt_colResidualVec`, `Papers.arxiv_2608_01304.hasFDerivAt_rowResidualVec`, `Papers.arxiv_2608_01304.thomasPivots_pos_colNewtonJacobian`, `Papers.arxiv_2608_01304.norm_colNewtonStep_sub_le`, `Papers.arxiv_2608_01304.boundaryExtrap`, `Papers.arxiv_2608_01304.applyAllColBoundaryExtrap` |
| §3.2 Algorithms 1–3 (column, row, column-row sweeps), §4.1 symmetry & complexity (Algorithms 1–3, lines 324–430, 560–738) | `Papers/arxiv-2608_01304/SweepingAlgorithms.lean` | `Papers.arxiv_2608_01304.updateSingleColumn`, `Papers.arxiv_2608_01304.updateSingleRow`, `Papers.arxiv_2608_01304.colForwardSweep`, `Papers.arxiv_2608_01304.alg1ColSweepIter`, `Papers.arxiv_2608_01304.alg2RowSweepIter`, `Papers.arxiv_2608_01304.alg3ColRowSweepIter`, `Papers.arxiv_2608_01304.alg2RowSweepIter_eq_transpose_alg1ColSweepIter`, `Papers.arxiv_2608_01304.IsDiscreteSteadyState`, `Papers.arxiv_2608_01304.colForwardSweep_eq_self_iff`, `Papers.arxiv_2608_01304.alg1FlopCount_le`, `Papers.arxiv_2608_01304.alg3FlopCount_le` |
| §3.3 WENO5/7/9 grid operators & §§1, 3, 5 semi-implicit Newton–WENO sweeps (Eqs. (3.16)–(3.25), WENO9, lines 147, 225–233, 431–545, 1635) | `Papers/arxiv-2608_01304/HighOrderWenoSchemes.lean` | `Papers.arxiv_2608_01304.gridWeno5XMinus`, `Papers.arxiv_2608_01304.gridWeno7XMinus`, `Papers.arxiv_2608_01304.gridWeno9XMinus`, `Papers.arxiv_2608_01304.WenoDerivDir`, `Papers.arxiv_2608_01304.weno5GridResidual2D_affine`, `Papers.arxiv_2608_01304.wenoAlg1ColSweepIter`, `Papers.arxiv_2608_01304.wenoAlg2RowSweepIter`, `Papers.arxiv_2608_01304.wenoAlg3ColRowSweepIter`, `Papers.arxiv_2608_01304.IsWenoDiscreteSteadyState`, `Papers.arxiv_2608_01304.wenoColForwardSweep_eq_self_iff`, `Papers.arxiv_2608_01304.linearWeno5ColJacobian`, `Papers.arxiv_2608_01304.not_isTridiagonal_linearWeno5ColJacobian` |
| §4 3D line-wise solver & Examples 4.1–4.8 analytical benchmarks (Section 4, lines 555–1625) | `Papers/arxiv-2608_01304/NumericalBenchmarks.lean` | `Papers.arxiv_2608_01304.generalizedEikonal3D`, `Papers.arxiv_2608_01304.lfNumHam3D`, `Papers.arxiv_2608_01304.lineNewtonJacobian3D`, `Papers.arxiv_2608_01304.norm_lineNewtonStep3D_sub_le`, `Papers.arxiv_2608_01304.sweep3D_thomasFlopCount_le`, `Papers.arxiv_2608_01304.isClassicalStaticHJSolutionOn_ex1_punctured`, `Papers.arxiv_2608_01304.isClassicalStaticHJSolutionOn_ex2_isotropic`, `Papers.arxiv_2608_01304.isClassicalStaticHJSolutionOn_ex2_generalized`, `Papers.arxiv_2608_01304.isClassicalStaticHJSolutionOn_ex3`, `Papers.arxiv_2608_01304.isClassicalStaticHJSolutionOn_ex4`, `Papers.arxiv_2608_01304.isClassicalStaticHJSolutionOn_ex5`, `Papers.arxiv_2608_01304.isClassicalStaticHJSolutionOn_ex6`, `Papers.arxiv_2608_01304.ex7_generalizedEikonal2D_reflectHalfX_invariant`, `Papers.arxiv_2608_01304.isStrictlyRowDiagDominant_ex8_lineNewtonJacobian3D` |
| Compiled source discrepancies (Eqs. (2.10), (3.4), (3.11)–(3.13), (3.22)) | `Papers/arxiv-2608.01304/ErrataCounterexamples.lean` | `Papers.arxiv_2608_01304.erratum1_h8_strict_viscosity_counterexample`, `Papers.arxiv_2608_01304.erratum2_h10_strict_viscosity_counterexample`, `Papers.arxiv_2608_01304.erratum3_h15_singular_jacobian_counterexample`, `Papers.arxiv_2608_01304.erratum4_w6_weno7_beta2_counterexample` |

## Paper Module Breakdown

| Module | Lines |
|:--- | ---: |
| `Papers/arxiv-2608.01304/GeneralizedEikonal.lean` | 1,407 |
| `Papers/arxiv-2608.01304/LineNewtonJacobian.lean` | 1,190 |
| `Papers/arxiv-2608.01304/SweepingAlgorithms.lean` | 1,478 |
| `Papers/arxiv-2608.01304/HighOrderWenoSchemes.lean` | 1,479 |
| `Papers/arxiv-2608.01304/NumericalBenchmarks.lean` | 1,464 |
| `Papers/arxiv-2608.01304/ErrataCounterexamples.lean` | 645 |
| `Papers/arxiv-2608.01304.lean` (umbrella) | 140 |
| **Paper total** | **7,803** |
| **New reusable `PaperLib` total (6 modules)** | **3,895** |
