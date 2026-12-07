# Formalization of `arXiv:2602.10689v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All references below are to the compiled LaTeX source `draft1_simulation_v1.tex` of Changjian Xie, Yingxi Miao, and Haocheng Yang, *"An Efficient Energy Stable Structure Preserving Method for The Landau-Lifshitz Equation"* (`arXiv:2602.10689v1`). In every case, the underlying matrix/operator formulation in the paper is sound and the discrepancy is confined to an explicit coordinate transcription or sign/operator inversion formula.

### 1. Section 3, line 266 — `(1, 3)` entry of the Crank–Nicolson right-hand matrix

- **Source location**: Section 3 ("Proposed method"), displayed matrix factorization on line 266.
- **Note**: In the explicit $3 \times 3$ matrix factorization of $\mathbf{m}^{n+1} = (I + \beta C)^{-1}(I - \beta C)\mathbf{m}^n$ ($\beta = \frac{1}{2}\Delta t$), the `(1, 3)` (0-indexed `(0, 2)`) entry of the second matrix factor $I - \beta C$ is printed as $\frac{1}{2}\Delta t a_3$ rather than $\frac{1}{2}\Delta t a_2$ (which appears consistently in the corresponding component $m_1^n + \frac{1}{2}\Delta t(a_2 m_3^n - a_3 m_2^n)$ on line 250).
- **Lean witness & repair** ([CayleyStep.lean](Papers/arxiv_2602_10689/CayleyStep.lean)):
  - Counterexample: `Papers.arxiv_2602_10689.printedRhsMatrixLine266_counterexample` (showing that for $\Delta t = 2$, $\mathbf{a} = (0, 1, 0)^T$, and unit vector $\mathbf{m}^n = (0, 0, 1)^T$, using `printedRhsMatrixLine266` violates both unit-norm preservation and `IsCrankNicolsonPrecessionStep`).
  - Amended statements: `Papers.arxiv_2602_10689.one_sub_half_dt_crossRightMatrix_zero_two` and `Papers.arxiv_2602_10689.inv_one_add_mul_one_sub_half_dt_crossRightMatrix`.

### 2. Section 3, lines 281–285 — Quadratic coefficients in the explicit $3 \times 3$ Cayley matrix $A$

- **Source location**: Section 3 ("Proposed method"), displayed $3 \times 3$ matrix $A$ on lines 281–285.
- **Note**: When expanding $A = (I + \beta C)^{-1}(I - \beta C)$ in coordinates, the quadratic off-diagonal terms are printed as $\beta^2 a_i a_j$ instead of $2\beta^2 a_i a_j$, and the diagonal entries are printed as $1 + \beta^2 a_i^2$ (the diagonal entries of the adjugate $(I + \beta C)^{-1}$) rather than $1 + \beta^2(a_i^2 - a_j^2 - a_k^2)$ for $\{i, j, k\} = \{1, 2, 3\}$.
- **Lean witness & repair** ([CayleyStep.lean](Papers/arxiv_2602_10689/CayleyStep.lean)):
  - Counterexample: `Papers.arxiv_2602_10689.printedCayleyMatrixLines281_counterexample` (showing that for $\beta = 1$, $\mathbf{a} = (1, 0, 0)^T$, and unit vector $\mathbf{m}^n = (0, 1, 0)^T$, `printedCayleyMatrixLines281` is not orthogonal and maps $\mathbf{m}^n$ to a vector of squared norm $5/4$).
  - Amended statements: `Papers.arxiv_2602_10689.explicitCayleyMatrix` and `Papers.arxiv_2602_10689.skewCayleyMatrix_crossRightMatrix_eq_explicitCayleyMatrix`.

### 3. Section 3, line 287 — Identification of the scale factor $S$

- **Source location**: Section 3 ("Proposed method"), line 287.
- **Note**: Line 287 writes $S = \det(A) = 1 + \beta^2(a_1^2 + a_2^2 + a_3^2)$. Since $A = (I + \beta C)^{-1}(I - \beta C)$ is special orthogonal, $\det(A) = 1$, whereas $S = \det(I + \beta C) = \det(I - \beta C) = 1 + \beta^2(a_1^2 + a_2^2 + a_3^2)$.
- **Lean witness & repair** ([CayleyStep.lean](Papers/arxiv_2602_10689/CayleyStep.lean)):
  - Counterexample: `Papers.arxiv_2602_10689.cayleyScaleFactor_ne_det_explicitCayleyMatrix_witness` and `Papers.arxiv_2602_10689.cayleyScaleFactor_ne_det_explicitCayleyMatrix_of_ne_zero` (showing $S \neq \det(A)$ whenever $\beta \neq 0$ and $\mathbf{a} \neq 0$).
  - Amended statements: `Papers.arxiv_2602_10689.det_one_add_smul_crossRightMatrix` and `Papers.arxiv_2602_10689.det_explicitCayleyMatrix`.

### 4. Section 3, lines 475–479 (and lines 415, 555) — Right-hand vector in undamped Method B

- **Source location**: Section 3 ("Proposed method"), preserving iteration of undamped Method B (lines 466–480), Gauss–Seidel sweep second equation (lines 415, 458, 550, 617, 660), and damped Method A damping step (line 555).
- **Note**:
  - In undamped Method B (lines 453–481), after computing $\mathbf{m}^{*,n+1} = (I - \Delta t \Delta_h)^{-1}\tilde{\mathbf{m}}^{n+1}$ (line 463), the preserving iteration uses $\Delta_h \mathbf{m}^{*,n+1}$ in the left-hand matrix (lines 467–471) while retaining $\Delta_h \tilde{\mathbf{m}}^{n+1}$ from Method A in the right-hand vector (lines 475–479). Using $\Delta_h \mathbf{m}^{*,n+1}$ symmetrically on both sides (as in Scheme III on line 349 and the damped/full-LLG preserving steps on lines 573, 644, 675) yields a true skew-symmetric Crank–Nicolson step.
  - Additionally, line 415 (and lines 458, 550, 617, 660) prints $\tilde{m}_1^{n+1} \cdot m_3^n$ in place of $\tilde{g}_1^{n+1} \cdot m_3^n$ (compare GSPM line 406), and line 555 prints a typographical factor $a$ before $\alpha$ ($m_i^{*,n+1} = \tilde{m}_i^{n+1} + a \alpha \Delta t \Delta_h m_i^{*,n+1}$, where $a = 1$ in line 622).
- **Lean witness & repair** ([DiscreteSchemes.lean](Papers/arxiv_2602_10689/DiscreteSchemes.lean)):
  - Counterexample: `Papers.arxiv_2602_10689.undampedMethodBStepPrinted_not_norm_preserving` (exhibiting a two-node 1D Neumann-grid witness where the mismatched right-hand vector violates unit-norm preservation).
  - Amended statements: `Papers.arxiv_2602_10689.undampedMethodBStep` and `Papers.arxiv_2602_10689.dotProduct_self_undampedMethodBStep` (together with `Papers.arxiv_2602_10689.gaussSeidelPredictor_sub_printed_one`).

### 5. Section 4.1, line 701 — Manufactured forcing term $\mathbf{f}_e$

- **Source location**: Section 4.1 ("Accuracy and efficiency tests"), line 701.
- **Note**: Line 701 states that the exact manufactured solutions satisfy the re-expressed LLG equation (Section 2, line 186; $\epsilon = 1$) when the forcing term is $\mathbf{f}_e = \partial_t \mathbf{m}_e + \mathbf{m}_e \times \Delta \mathbf{m}_e + \alpha \mathbf{m}_e \times (\mathbf{m}_e \times \Delta \mathbf{m}_e)$. In that equation (line 186), however, $\mathbf{f}$ enters inside $-\mathbf{m} \times (\Delta \mathbf{m} + \mathbf{f}) - \alpha \mathbf{m} \times (\mathbf{m} \times (\Delta \mathbf{m} + \mathbf{f}))$; setting $\mathbf{r} = \partial_t \mathbf{m}_e + \mathbf{m}_e \times \Delta \mathbf{m}_e + \alpha \mathbf{m}_e \times (\mathbf{m}_e \times \Delta \mathbf{m}_e)$, the forcing term satisfying $-\mathbf{m}_e \times \mathbf{f}_{\mathrm{true}} - \alpha \mathbf{m}_e \times (\mathbf{m}_e \times \mathbf{f}_{\mathrm{true}}) = \mathbf{r}$ on the unit sphere $|\mathbf{m}_e| = 1$ is $\mathbf{f}_{\mathrm{true}} = \frac{1}{1 + \alpha^2}(\alpha \mathbf{r} + \mathbf{m}_e \times \mathbf{r})$.
- **Lean witness & repair** ([Benchmarks.lean](Papers/arxiv_2602_10689/Benchmarks.lean)):
  - Counterexample: `Papers.arxiv_2602_10689.printedManufacturedForcing_counterexample` (showing at $(t, x) = (0, 1/2)$ with $\alpha = 0$ that `printedManufacturedForcing` does not satisfy the re-expressed LLG equation).
  - Amended statements: `Papers.arxiv_2602_10689.exactManufacturedForcing` and `Papers.arxiv_2602_10689.llgVectorField_exactManufacturedForcing`.

## Source & Attribution

- **Title**: *An Efficient Energy Stable Structure Preserving Method for The Landau-Lifshitz Equation*
- **Author(s)**: Changjian Xie, Yingxi Miao, Haocheng Yang
- **Copyright**: Copyright © 2026 Changjian Xie, Yingxi Miao, Haocheng Yang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.10689 (`arXiv:2602.10689v1`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This directory contains a Lean 4 formalization (verified **under standard Lean axioms**: `propext`, `Classical.choice`, and `Quot.sound`, with zero `sorry`s) of the mathematical definitions, continuous PDE identities, discrete structure-preserving time-stepping algorithms, norm-preservation theorems, and manufactured benchmark solutions in Changjian Xie, Yingxi Miao, and Haocheng Yang, *"An Efficient Energy Stable Structure Preserving Method for The Landau-Lifshitz Equation"* (`arXiv:2602.10689v1`).

Specifically, the formalization covers:

1. **Continuous micromagnetic model (Section 2)**: the Landau–Lifshitz–Gilbert (LLG) equation (lines 152–154), homogeneous Neumann boundary conditions (lines 156–158), Gibbs free energy functional (lines 165–168), uniaxial effective field with dimensionless exchange (`ε`) and anisotropy (`q`) parameters, 3D Newtonian-kernel magnetostatic stray field (line 176), unit-sphere Laplacian orthogonality `m · Δm = -|∇m|²`, equivalence between the cross-product (lines 185–187) and expanded (lines 188–191) LLG formulations, continuous unit-length conservation `|m(t)| = |m(0)|`, and the 1D Neumann-boundary Gibbs free energy dissipation law `dE/dt = -μ₀ M_s² α ∫₀¹ |m × h_eff|² dx ≤ 0`.
2. **Skew-symmetric Cayley transform & linear precession (Section 3, lines 227–334)**: unique solvability of the Crank–Nicolson precession step (line 233), explicit $3 \times 3$ Rodrigues–Cayley update matrix, general $n \times n$ real skew-symmetric Cayley transform `A = (I + β C)⁻¹ (I - β C)` (line 308), orthogonality `Aᵀ A = I`, special orthogonality `det A = 1`, Euclidean inner-product and $L^2$ isometry, and step-size-independent induced $2$-norm `‖A‖₂ = 1`.
3. **Structure-preserving time-stepping schemes (Section 3, lines 335–677)**: Crank–Nicolson semi-discretizations (Schemes I, II, III; lines 339, 344, 349), equivalence between the Laplacian and resolvent forms of the Gauss–Seidel projection method (GSPM), undamped and damped structure-preserving Methods A and B (line 543), the four-stage full LLG structure-preserving method, unconditional single-step and multi-step pointwise unit-sphere invariance `‖m_h^n(x)‖₂ = 1` for arbitrary step sizes `Δt`, discrete $L^2$ norm invariance, and steady-state invariance on discrete Neumann grids.
4. **Analytical benchmarks & discrete error norms (Section 4, lines 684–1137)**: 1D and 3D manufactured exact solutions, verification of their unit-sphere and homogeneous Neumann boundary conditions, exact inversion of the manufactured forcing term, unit-sphere verification for all eleven 1D and 3D initial conditions, and formal definitions and nonnegativity/invariance properties of the discrete $L^\infty$, $L^2$, $H^1$, and $L^\infty$ unit-norm defect functionals reported in Tables 1–9.

Empirical floating-point runtime measurements and numerical convergence tables in Section 4 (which the paper treats as computational experiments while deferring rigorous convergence analysis to future work in Section 5) are outside the scope of deductive theorems.

## Module Map

All declarations are isolated inside `namespace Papers.arxiv_2602_10689` and exported by [Papers/arxiv-2602.10689.lean](Papers/arxiv_2602_10689/):

| Source Section | Lean Module | Contents |
|:--- |:--- |:--- |
| Section 2 (lines 146–191), Section 3 (lines 223–226, 537–540) | [ContinuousLLG.lean](Papers/arxiv_2602_10689/ContinuousLLG.lean) | Continuous LLG formulations (lines 152–154, 185–191), Gibbs free energy (lines 165–168), stray field (line 176), unit-sphere conservation, and 1D Neumann energy dissipation |
| Section 3 (lines 288–334) | [SkewCayley.lean](Papers/arxiv_2602_10689/SkewCayley.lean) | General $n \times n$ skew-symmetric Cayley transform (line 308), orthogonality, special orthogonality, Euclidean isometry, and induced $2$-norm `‖A‖₂ = 1` |
| Section 3 (lines 227–287) | [CayleyStep.lean](Papers/arxiv_2602_10689/CayleyStep.lean) | $3 \times 3$ cross-product matrix, Crank–Nicolson precession step (line 233), closed-form Rodrigues–Cayley matrix, and Section 3 coordinate repairs |
| Sections 2–4 (lines 156–158, 335–677, 684–882) | [DiscreteLaplacian.lean](Papers/arxiv_2602_10689/DiscreteLaplacian.lean) | Discrete vector grid fields, symmetric negative-semidefinite 1D and 3D Neumann Laplacians, resolvents `(I - η L)⁻¹`, and $L^2$ contractivity |
| Section 3 (lines 335–677) | [DiscreteSchemes.lean](Papers/arxiv_2602_10689/DiscreteSchemes.lean) | Schemes I–III, GSPM equivalence, undamped/damped Methods A & B, four-stage full LLG method, multi-step unit-norm invariance, and line 475–479 repair |
| Section 4 (lines 684–1137) | [Benchmarks.lean](Papers/arxiv_2602_10689/Benchmarks.lean) | 1D/3D exact manufactured solutions, Neumann boundary proofs, line 701 forcing-term repair, 11 initial conditions, and discrete error/defect norms |
