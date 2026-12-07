# `arxiv-2606.22671` — Interpolations: A Linear Algebra Approach

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 formalization under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) of:

> Andronick Arutyunov and Nikolay Korgin, *"Interpolations: a linear algebra approach"*
> (`arXiv:2606.22671v1`, `splines-eng.tex`).

## Mathematical Overview

This formalization develops the unified dual-space framework for pointwise interpolation schemes of
Arutyunov and Korgin (`arXiv:2606.22671v1`), all inside `namespace Papers.arxiv_2606_22671`:

1. **Pointwise interpolation schemes and dual bases (Sections 1–2 & 5.1)**: Grids (`IsGrid`),
   continuous piecewise linear interpolation on finite and integer grids
   (`existsUnique_piecewiseLinear_on_panels`, `existsUnique_intGrid_piecewiseLinear`), derivative
   and integral functionals on $\mathbb{R}_n[t]$ (`polyDerivEval`, `polySpaceDerivEval`,
   `polyIntervalIntegral`), finite-dimensional dual bases and direct-sum extensions
   (`finrank_dual_eq`, `dual_decomp_sum`, `basisToDualEquiv`, `isCompl_range_extendDual`,
   `dualBasis_directSumBasis`), monomial, shifted-monomial, Taylor, and Lagrange dual bases
   (`dualBasis_monomialBasis`, `dualBasis_shiftedMonomialBasis`, `taylor_polySpace_eq_sum`,
   `lagrangeDualBasis`, `existsUnique_lagrange_polySpace`), general pointwise interpolation schemes
   (`PointwiseInterpScheme`, `existsUnique_interpolant_of_dualBasis`,
   `degree_interpolant_le_of_polyFuncSpace`, `trigOrder_le_of_trigSpace`), and the inverse-column
   matrix representation (`dualEvalMatrix`, `repr_primalBasisOfDual_eq_inv_col`,
   `primalBasisOfDual_eq_sum_inv_col`).
2. **Two-point Hermite splines, global $C^n$ splines, and affine solution spaces (Sections 1.1 &
   3)**: Root-multiplicity divisibility (`pow_X_sub_C_dvd_iff_polyDerivEval_eq_zero`,
   `mul_pow_X_sub_C_dvd_iff`), direct-sum decompositions
   $\mathbb{R}_{2n+1}[t]^* = R_1 \oplus R_2$ and $\mathbb{R}_{2n+1}[t] = V_1 \oplus V_2$
   (`isCompl_hermiteDualSubspace`, `isCompl_hermitePrimalSubspace`), two-point Hermite existence,
   uniqueness, and scheme well-posedness (`existsUnique_hermite_polySpace`,
   `existsUnique_hermiteScheme_interpolant`), global $C^n$ piecewise Hermite splines on finite
   grids (`globalHermiteSpline`, `contDiff_globalHermiteSpline`,
   `iteratedDeriv_globalHermiteSpline_node`), and affine solution spaces
   $\mathcal{A} = p_* + \mathcal{A}_0$ on $\mathbb{R}_m[t]$ (`mem_hermiteHomogeneousSubspace_iff`,
   `hermiteSolutionSet_eq_vadd`, `finrank_hermiteHomogeneous_inf_polySpace`,
   `degree_hermiteInterpolant_le`).
3. **Closed-form spline bases, 3D curves, and confluent Vandermonde matrices (Sections 4 & 5.1)**:
   Explicit linear ($n = 0$), cubic ($n = 1$), and quintic ($n = 2$) Hermite dual bases
   (`existsUnique_linearHermite`, `existsUnique_cubicHermite`, `existsUnique_quinticHermite`),
   $d$-dimensional and 3D vector Hermite polynomial curves (`hermiteVecPoly`, `hermiteVec3D`,
   `existsUnique_hermiteVec3D`), and the confluent Vandermonde matrix $\mathbf{A}_n$
   (`confluentVandermonde`, `isUnit_confluentVandermonde`,
   `coeff_hermiteBasis_eq_confluentVandermonde_inv`).
4. **Trigonometric Hermite and Lagrange schemes (Sections 5.2 & 6.1)**: Two-point order-$1$
   trigonometric Hermite interpolation in $\mathbb{T}_2[t]$ (`trigTwoHermiteScheme`,
   `trigHermiteMatrix`, `det_trigHermiteMatrix_factored`, `two_mul_det_trigHermiteMatrix`,
   `det_trigHermiteMatrix_nonneg`, `det_trigHermiteMatrix_le_eight`,
   `det_trigHermiteMatrix_pos_iff`, `existsUnique_trigTwoHermite`), panelwise examples on
   $\{1,2,3,4,5\}$ and $\{0,2,4,6\}$ (`example_sinFiveAddFive_grid`, `example_cubicPoly_grid`),
   dimension $\dim_{\mathbb{R}} \mathbb{T}_n = 2n + 1$ (`finrank_trigSpace`), and half-angle
   odd-node trigonometric Lagrange interpolation in $\mathbb{T}_n$ (`trigLagrangeScheme`,
   `trigLagrangeBasis`, `trigLagrangeMatrix`, `isUnit_trigLagrangeMatrix_iff`,
   `existsUnique_trigLagrange`).
5. **Heterogeneous asynchronous sensor interpolation (Section 6.2)**: Cubic polynomial
   interpolation $\{t_1, t_2 \mid t_3 \mid t_4 \mid \mathbb{R}_3[t]\}$ for asynchronous position,
   velocity, and acceleration measurements (`sensorPolyScheme`, `sensorPolyMatrix`,
   `det_sensorPolyMatrix`, `sensorBasis₁`–`sensorBasis₄`, `existsUnique_sensorPoly`,
   `existsUnique_sensorPolyScheme`, `sensorPolyScheme_piecewise_not_differentiable`,
   `sensorPolyScheme_witness_strictGrid`) and its zero-mean trigonometric analogue
   $\{t_1, t_2 \mid t_3 \mid t_4 \mid \mathbb{T}_2[t]\}$ (`sensorTrigScheme`, `sensorTrigMatrix`,
   `det_sensorTrigMatrix_ne_zero_iff`, `existsUnique_sensorTrigScheme`,
   `sensorTrigScheme_witness_strictGrid`).

## Module Structure

- `Papers/arxiv_2606_22671.lean`: Top-level umbrella re-exporting all five submodules.
- `Papers/arxiv_2606_22671/DualScheme.lean`: Grids, piecewise linear splines, polynomial and
  trigonometric function spaces, dual bases, direct-sum extensions, general pointwise
  interpolation schemes (`PointwiseInterpScheme`), and inverse-column dual-basis formulas.
- `Papers/arxiv_2606_22671/HermiteSplines.lean`: Two-point Hermite existence and uniqueness, direct
  sums $R_1 \oplus R_2$ and $V_1 \oplus V_2$, global $C^n$ piecewise Hermite splines, and affine
  solution spaces $\mathcal{A} = p_* + \mathcal{A}_0$.
- `Papers/arxiv_2606_22671/HermiteBases.lean`: Closed-form linear, cubic, and quintic Hermite
  basis polynomials, 3D vector Hermite curves, and confluent Vandermonde matrices $\mathbf{A}_n$.
- `Papers/arxiv_2606_22671/TrigonometricSchemes.lean`: Two-point trigonometric Hermite
  interpolation in $\mathbb{T}_2[t]$ and odd-node trigonometric Lagrange interpolation in
  $\mathbb{T}_n$.
- `Papers/arxiv_2606_22671/HeterogeneousSensors.lean`: Asynchronous position/velocity/acceleration
  interpolation in $\mathbb{R}_3[t]$ and $\mathbb{T}_2[t]$.

## Mathlib Reuse

Built directly on canonical `Mathlib` structures and theorems: `Polynomial.degreeLE`,
`Polynomial.taylor`, `Polynomial.hasseDeriv`, `Module.Dual`, `Module.Basis.dualBasis`,
`Lagrange.nodal`, `Lagrange.basis`, `Matrix.det`, `Matrix.inv`, `AffineSubspace`, `ContDiff`, and
`iteratedDeriv`.

## Formalization Notes

Source: `splines-eng.tex` (`arXiv:2606.22671v1`,
*"Interpolations: a linear algebra approach"*, Andronick Arutyunov and Nikolay Korgin).

### 1. Derivative-Order Index Formula `[i]` in Section 2.4

1. **Exact source location**: `splines-eng.tex`, Section 2.4, line 604:
   > Introduce the notation
   > $$[i] := \max_{j=1..s+1}\{\,k_j \mid k_j < i\,\}.$$

2. **Explanation**: In Definition 2 (lines 189–194), the $i$-th
   constraint evaluates the $r$-th derivative $p_*^{(r)}(t_i)$ where $r \in \{0, \ldots, s\}$ is
   the number of block cutoffs $k_j < i$ (with $0$-indexed positions $k_1 < \cdots < k_s \le N$).
   Taking $\max\{k_j \mid k_j < i\}$ instead returns the largest cutoff value $k_j$ itself rather
   than the block count $r$. For example, with $k_1 = 2, k_2 = 3$, at 0-based index $i = 3$ (the
   fourth constraint, which lies in block $2$ and differentiates twice, or with 1-based $k_1 = 2,
   k_2 = 3, i = 3$ where $i$ lies in block $1$ with derivative order $1$),
   $\max\{k_j \mid k_j < 3\} = 2 \neq 1$.

3. **Compiling counterexample and repair**: In `Papers/arxiv_2606_22671/DualScheme.lean`:
   - `PointwiseInterpScheme.derivOrder` formalizes the block count from Definition 2.
   - `paperBracketFormula_discrepancy` exhibits an explicit valid scheme with cutoffs $k_1 = 2,
     k_2 = 3$ where `derivOrder` evaluates to $1$ at index $3$ while the printed maximum evaluates
     to $2$.

### 2. Dimension of the Bounded-Degree Affine Solution Space in Section 3.2

1. **Exact source location**: `splines-eng.tex`, Section 3.2, line 829:
   > Thus, for interpolation problems of type (13), solutions always exist and form an
   > affine space of dimension $m - 2n$.

2. **Explanation**: The polynomial space $\mathbb{R}_m[t]$ has dimension $m + 1$, and the $2n + 2$
   independent Hermite conditions $p^{(j)}(t_i) = \alpha_{i,j}$ ($i = 1, 2$, $j = 0, \ldots, n$)
   impose $2n + 2$ linearly independent equations when $t_1 \neq t_2$ and $m \ge 2n + 1$. The
   dimension of the affine solution space $\mathcal{A} \cap \mathbb{R}_m[t]$ is therefore
   $(m + 1) - (2n + 2) = m - (2n + 1)$, which is one less than $m - 2n$. At $n = 0, m = 1$ (linear
   interpolation at two distinct points), the solution is unique (dimension $0$), whereas
   $m - 2n = 1$.

3. **Compiling counterexample and repair**: In `Papers/arxiv_2606_22671/HermiteSplines.lean`:
   - `finrank_hermiteHomogeneous_inf_polySpace` proves
     $\dim_{\mathbb{R}}(\mathcal{A}_0 \cap \mathbb{R}_m[t]) = m - (2n + 1)$ for all $t_1 \neq t_2$
     and $m \ge 2n + 1$.
   - `hermiteBoundedAffineDim_discrepancy` verifies the $n = 0, m = 1$ witness on $t_1 = 0 < t_2 = 1$
     where the dimension equals $0 \neq 1 - 2 \cdot 0$.

### 3. Linear Factor Signs in Cubic Hermite Basis Polynomials $p^3_{t_1,0}$ and $p^3_{t_2,0}$ in Section 4.2

1. **Exact source location**: `splines-eng.tex`, Section 4.2, lines 883–896:
   > $$p^{3}_{t_1,0}(t) := \frac{(t - t_2)^2\,(-2t + t_2 - 3t_1)}{(t_1 - t_2)^3}, \qquad
   >   p^{3}_{t_2,0}(t) := \frac{(t - t_1)^2\,(-2t + t_1 - 3t_2)}{(t_2 - t_1)^3}.$$

2. **Explanation**: Evaluating the printed expression for $p^3_{t_1,0}(t)$ at $t = t_1$ gives
   $(t_1 - t_2)^2 (-5 t_1 + t_2) / (t_1 - t_2)^3 = (-5 t_1 + t_2) / (t_1 - t_2)$, which equals
   $-1 \neq 1$ at $t_1 = 0, t_2 = 1$, with $(p^3_{t_1,0})'(0) = 4 \neq 0$ and
   $p^3_{t_2,0}(1) = -5 \neq 1$. Replacing $-2t + t_2 - 3t_1$ by $-2t + 3t_1 - t_2$ (and
   symmetrically $-2t + 3t_2 - t_1$ in $p^3_{t_2,0}$) restores the standard cubic Hermite basis
   satisfying $p^3_{t_i,0}(t_j) = \delta_{i,j}$ and $(p^3_{t_i,0})'(t_j) = 0$.

3. **Compiling counterexample and repair**: In `Papers/arxiv_2606_22671/HermiteBases.lean`:
   - `cubicBasisPaper₁₀` and `cubicBasisPaper₂₀` define the printed polynomials, and
     `cubicBasisPaper_counterexample` proves that on the strict grid $t_1 = 0 < t_2 = 1$ they
     evaluate to $-1 \neq 1$ and $-5 \neq 1$ with derivative $4 \neq 0$.
   - `cubicBasis₁₀`, `cubicBasis₁₁`, `cubicBasis₂₀`, `cubicBasis₂₁`, `cubicBasis₁₀_endpoints`,
     and `existsUnique_cubicHermite` formalize the repaired cubic Hermite basis and unique
     interpolant.

### 4. Column Count $2n - 1$ vs. $2n + 1$ in Confluent Vandermonde Display Eq. (26) in Section 5.1

1. **Exact source location**: `splines-eng.tex`, Section 5.1, lines 1244–1252 (Eq. (26)) and
   Corollary 5.1.1 (lines 1258–1263):
   > $$\mathbf{A}_n := \begin{pmatrix}
   > 1 & t_1 & t_1^2 & \dots & t_1^{2n-1}\\
   > \vdots & & & & \vdots\\
   > 1 & t_2 & t_2^2 & \dots & t_2^{2n-1}\\
   > \vdots & & & & \vdots
   > \end{pmatrix}.$$

2. **Explanation**: Corollary 5.1.1 applies $\mathbf{A}_n^{-1}$ to
   the order-$n$ two-point Hermite scheme on $\mathbb{R}_{2n+1}[t]$, which has $2n + 2$ constraints
   and monomial basis $1, t, \ldots, t^{2n+1}$ ($2n + 2$ columns). Truncating the display at
   $t_i^{2n-1}$ gives only $2n$ columns (for $n = 1$, $t_i^1$, leaving cubic Hermite conditions
   unsolvable in $\mathbb{R}_1[t]$).

3. **Compiling counterexample and repair**: In `Papers/arxiv_2606_22671/HermiteBases.lean`:
   - `confluentVandermondePaper_size_discrepancy` proves $\dim_{\mathbb{R}} \mathbb{R}_{2n+1}[t] =
     2n + 2 \neq 2n$ and shows that for $n = 1$ on $t_1 = 0 < t_2 = 1$ no polynomial in
     $\mathbb{R}_1[t]$ satisfies $p(0) = 0, p'(0) = 1, p(1) = 0, p'(1) = 0$.
   - `confluentVandermonde`, `isUnit_confluentVandermonde`, and
     `coeff_hermiteBasis_eq_confluentVandermonde_inv` formalize the full $(2n + 2) \times (2n + 2)$
     confluent Vandermonde matrix and its inverse-column coefficient formula.

### 5. Full-Angle vs. Half-Angle Sine Product in Odd-Node Trigonometric Lagrange Interpolation in Section 6.1

1. **Exact source location**: `splines-eng.tex`, Section 6.1, lines 1408–1415:
   > $$z_i^*(t) := \prod_{\substack{j=1\\ j\neq i}}^{2n+1} \sin(t - t_j).$$

2. **Explanation**: A product of $2n$ factors $\sin(t - t_j)$ is a trigonometric polynomial of
   degree $2n$ (containing $\cos(2nt)$ and $\sin(2nt)$), not degree $n$, so in general
   $z_i^*, z_i \notin \mathbb{T}_n$. Using the half-angle factors $\sin((t - t_j)/2)$ produces
   products of $2n$ half-angle factors, which expand to integer harmonics $k \in \{-n, \ldots, n\}$
   and therefore lie in $\mathbb{T}_n$ while still vanishing at $t_j$ ($j \neq i$) and remaining
   nonzero at $t_i$ whenever the nodes are pairwise distinct modulo $2\pi$.

3. **Compiling counterexample and repair**: In `Papers/arxiv_2606_22671/TrigonometricSchemes.lean`:
   - `trigLagrangeStarPaper`, `trigLagrangeBasisPaper`, `errataTrigGrid`,
     `trigLagrangeStarPaper_notMem_trigSpace`, `trigLagrangeBasisPaper_notMem_trigSpace`, and
     `errata_trigLagrangePaper_counterexample` prove that for $n = 2 > 1$ on the strict grid
     $(0, \pi/6, \pi/3, 2\pi/3, 5\pi/6) \subset [0, 2\pi]$, $z_1^*(0) = 3/16 \neq 0$ yet neither
     $z_1^*$ nor $z_1$ belongs to $\mathbb{T}_2$.
   - `trigLagrangeStar`, `trigLagrangeBasis`, `trigLagrangeBasis_mem_trigSpace`, and
     `existsUnique_trigLagrange` formalize the half-angle trigonometric Lagrange basis and
     Proposition 6.1 (including Eq. (30)) for all $n \in \mathbb{N}$.

### 6. Sign Slip in Eq. (31) and Matrix Entries in $\mathbf{A}_t$ in Section 6.2

1. **Exact source location**: `splines-eng.tex`, Section 6.2:
   - Lines 1457, 1478, 1499, 1521, 1541–1556, and Proposition 6.2 (line 1571):
     $$|\mathbf{A}_p| = -2(t_1-t_2)\bigl(t_1^2+t_1t_2+t_2^2 - 3t_4(t_1+t_2+2t_3) - 3t_3^2 \bigr).$$
   - Lines 1600–1605:
     $$\mathbf{A}_t := \begin{pmatrix}
     \sin t_1 & \sin(2t_1) & \cos t_1 & \cos(2t_1)\\
     \sin t_2 & \sin(2t_2) & \cos t_2 & \cos(2t_2)\\
     \cos t_3 & 2\cos(2t_3)& -\sin t_3 & -2\cos(2t_3)\\
     -\sin t_4 & -2\cos(2t_4)& -\cos t_4 & -2\cos(2t_4)
     \end{pmatrix}.$$

2. **Explanation**:
   - Expanding $\det \mathbf{A}_p$ yields
     $-2(t_1 - t_2)(t_1^2 + t_1 t_2 + t_2^2 - 3 t_4(t_1 + t_2 - 2 t_3) - 3 t_3^2)$, with $-2 t_3$
     inside the $t_4$ factor rather than $+2 t_3$. At pairwise distinct nodes
     $(t_1, t_2, t_3, t_4) = (0, 3, 1, 2)$, the printed formula equals $-144 \neq 0$, whereas
     $\det \mathbf{A}_p = 0$, the nonzero cubic $t(t - 3)^2$ satisfies all four homogeneous
     conditions, and data $(0, 0, 0, 1)$ admits no cubic solution.
   - Differentiating the basis $(\sin t, \sin(2t), \cos t, \cos(2t))$ once at $t_3$ and twice at
     $t_4$ gives row 3 equal to $(\cos t_3, 2\cos(2t_3), -\sin t_3, -2\sin(2t_3))$ and row 4 equal
     to $(-\sin t_4, -4\sin(2t_4), -\cos t_4, -4\cos(2t_4))$, whereas lines 1603–1604 print
     $-2\cos(2t_3)$, $-2\cos(2t_4)$, and $-2\cos(2t_4)$. At pairwise distinct
     $(0, \pi/2, \pi/4, \pi)$, the printed matrix is nonsingular while $\sin(2t) \neq 0$ lies in
     the kernel of all four functionals.

3. **Compiling counterexamples and repairs**: In `Papers/arxiv_2606_22671/HeterogeneousSensors.lean`:
   - `sensorPolyDetPaper` and `sensorPolyPaperDet_counterexample` witness the $(0, 3, 1, 2)$
     failure of both uniqueness and existence; `det_sensorPolyMatrix` and
     `existsUnique_sensorPoly` prove the exact determinant factorization and Proposition 6.2.
   - `sensorTrigMatrixPaper` and `sensorTrigMatrixPaper_discrepancy` witness the
     $(0, \pi/2, \pi/4, \pi)$ and $(0, \pi/2, \pi/4, \pi/2)$ discrepancies; `sensorTrigMatrix`,
     `det_sensorTrigMatrix_ne_zero_iff`, and `existsUnique_sensorTrigScheme` formalize the true
     derivative evaluation matrix and unique solvability.

## Source & Attribution

- **Title**: *Interpolations: a linear algebra approach*
- **Author(s)**: Andronick Arutyunov, Nikolay Korgin
- **Copyright**: Copyright © 2026 Andronick Arutyunov, Nikolay Korgin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.22671 (`arXiv:2606.22671`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
