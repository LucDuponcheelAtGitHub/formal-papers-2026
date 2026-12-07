# Efficient Multigrid Methods for Semi-Implicit Landau–Lifshitz Schemes in Micromagnetic Simulations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of the governing PDE models, semi-implicit
first-order backward differentiation formula (BDF1) discretizations, aggregation-based algebraic
multigrid (AMG) coarsening operators, economical variable-preconditioned Generalized Conjugate
Residual (GCR / GMRESR) solver, spectral and conditioning analysis, and micromagnetic benchmark
initial configurations from `arXiv:2608.09102v1`.

## Formalization Notes

The notes below record two mathematical discrepancies encountered while formalizing `arXiv:2608.09102v1`
(`draft1_simulation_v1.tex`), together with compiling Lean 4
counterexamples on the paper's discrete BDF1 carriers and the corresponding amended statements.

---

### 1. Omitted Initial Approximation $\mathbf{u}_0$ in Step 13 of Algorithm 1

- **Source location**: `arXiv:2608.09102v1`, `draft1_simulation_v1.tex`, Section 3.1.2,
  lines 449–452 and Algorithm 1, lines 459–475.
- **Description of discrepancy**: Algorithm 1 takes a general initial approximation $\mathbf{u}_0$
  as input (line 459), initializes $\mathbf{r}_0 = \mathbf{b} - A\mathbf{u}_0$ (line 462), and
  states the postcondition $\mathbf{r}_m = \mathbf{b} - A\mathbf{u}_m$ (lines 450 and 461). However,
  line 474 defines the final iterate as
  \[
    \mathbf{u}_m = \begin{bmatrix} \mathbf{z}_1 & \cdots & \mathbf{z}_m \end{bmatrix}
    \bigl(\Gamma^{-1}\mathbf{a}\bigr)
  \]
  without adding $\mathbf{u}_0$ (reproducing the zero-initial-guess formula from Notay, *Electron.
  Trans. Numer. Anal.* 37 (2010), 123–146, where $\mathbf{u}_0 =
  \mathbf{0}$ and $\mathbf{r}_0 = \mathbf{b}$). Because $\mathbf{r}_m = \mathbf{r}_0 - C\mathbf{a} =
  (\mathbf{b} - A\mathbf{u}_0) - A Z (\Gamma^{-1}\mathbf{a}) =
  \mathbf{b} - A\bigl(\mathbf{u}_0 + Z(\Gamma^{-1}\mathbf{a})\bigr)$, omitting $\mathbf{u}_0 +$
  shifts the true linear residual by $A\mathbf{u}_0$:
  \[
    \mathbf{b} - A\bigl(Z(\Gamma^{-1}\mathbf{a})\bigr) = \mathbf{r}_m + A\mathbf{u}_0,
  \]
  which equals $\mathbf{r}_m$ if and only if $A\mathbf{u}_0 = \mathbf{0}$. In time-stepping
  simulations warm-started at the previous unit-length magnetization state $\mathbf{u}_0 =
  \boldsymbol{m}_h^n$, $A\mathbf{u}_0 \ne \mathbf{0}$.
- **Compiling Lean counterexample**:
  - `Papers.arxiv_2608_09102.bdf1EconUpdate_omitted_init_residual_eq`
    (`Papers/arxiv_2608_09102/MultigridSolver.lean`): proves the exact identity
    `b - A *ᵥ (Z *ᵥ (Γ⁻¹ *ᵥ gcrCoeff C r₀)) = gcrResidual C r₀ + A *ᵥ u₀` and the equivalence
    with `A *ᵥ u₀ = 0`.
  - `Papers.arxiv_2608_09102.bdf1EconUpdate_omitted_init_ne_residual_neumann2`
    (`Papers/arxiv_2608_09102/MultigridSolver.lean`): on the 1D damped BDF1 full-LLG linear system
    with discrete Neumann Laplacian `-Matrix.neumannLaplacian1D 2` warm-started at the Section 4
    unit-length initial state `u₀ = toVecField (fun i ↦ initTrivial1D i)`, constructs a valid
    GCR factorization `(Z, C, Γ)` where `b - A *ᵥ (Z *ᵥ (Γ⁻¹ *ᵥ gcrCoeff C r₀)) ≠ gcrResidual C r₀`.
- **Formalized statement**: Defining the economical GCR iterate as
  $\mathbf{u}_m = \mathbf{u}_0 + Z(\Gamma^{-1}\mathbf{a})$ (`Matrix.gcrEconUpdate`, wrapped for BDF1
  in `Papers.arxiv_2608_09102.bdf1PreconGCRSolve`) satisfies $\mathbf{b} - A\mathbf{u}_m = \mathbf{r}_m$
  unconditionally for every $\mathbf{u}_0$ (`Matrix.IsGCRFactorization.residual_gcrEconUpdate_eq`,
  `Papers.arxiv_2608_09102.bdf1PreconGCRSolve_residual_eq`), agrees with $\mathbf{u}_m = Z(\Gamma^{-1}\mathbf{a})$
  at $\mathbf{u}_0 = \mathbf{0}$ (`Matrix.gcrEconUpdate_zero_init`,
  `Matrix.IsGCRFactorization.residual_gcrEconUpdate_zero_init`), and coincides with recursive
  standard GCR/GMRESR (`Matrix.IsGCRFactorization.gcrEconUpdate_eq_standardGCR`).

---

### 2. Complex Eigenvalues of the Undamped BDF1 System Matrix in Section 4.1

- **Source location**: `arXiv:2608.09102v1`, `draft1_simulation_v1.tex`, Section 4.1,
  line 529 (discussion of Figure 3).
- **Description of discrepancy**: Discussing the 1D undamped ($\alpha = 0$) BDF1 system matrix
  $A = I + \Delta t\,\boldsymbol{m}_h^n \times \Delta_h$ (Eq. (8), lines
  245–269), line 529 states: *"All eigenvalues lie along the real axis with zero imaginary
  components... The matrix A arising from BDF1 discretization possesses eigenvalues spread over a
  large range along the negative real axis."* Because the pointwise cross-product matrix
  $\widehat{\boldsymbol{m}}_i$ is real skew-symmetric while the discrete Laplacian $\Delta_h$ is
  real symmetric negative semidefinite, $\boldsymbol{m}_h^n \times \Delta_h$ has purely imaginary
  nonzero eigenvalues rather than negative real eigenvalues (for $\Delta t > 0$ and $\alpha \ge 0$,
  both symmetric diffusion $I - \Delta t\,\Delta_h$ and pure Gilbert damping without precession
  $I + \alpha\,\Delta t\,\boldsymbol{m}_h^n \times (\boldsymbol{m}_h^n \times \Delta_h)$ have
  strictly positive real eigenvalues $\ge 1$—specifically $1 - \Delta t\,\lambda \ge 1$ and, for
  constant $\boldsymbol{m}_0$, $1 - \alpha\,\Delta t\,\lambda \ge 1$ on eigenvalues $\lambda \le 0$
  of $\Delta_h$—whereas negative real eigenvalues arise for $\Delta_h$ itself or a sign-flipped
  operator such as $-I + \Delta t\,\Delta_h$). In
  particular, for any spatially constant unit magnetization $\boldsymbol{m}_0$ (such as the
  Section 4 1D initial profile $\boldsymbol{m}_0 = (0, 0, 1)^\top$, lines 702 and 713) and any
  nonzero real eigenvalue $\lambda \ne 0$ of $\Delta_h$ with $\Delta t \ne 0$, the eigenvalues of
  $A = I + \Delta t\,(\boldsymbol{m}_0 \times \Delta_h)$ on the plane orthogonal to
  $\boldsymbol{m}_0$ are $1 \pm i\,\Delta t\,\lambda$, which have real part $+1$ and nonzero
  imaginary part $\pm \Delta t\,\lambda \ne 0$.
- **Compiling Lean counterexamples**:
  - `Papers.arxiv_2608_09102.exists_nonreal_eigenvalue_bdf1UndampedMatrix_const`
    (`Papers/arxiv_2608_09102/BDF1Scheme.lean`): proves that for every unit vector `m₀`, every
    `dt ≠ 0`, and every nonzero real eigenpair `L *ᵥ w = lam • w` (`w ≠ 0`, `lam ≠ 0`),
    `bdf1UndampedMatrix dt (fun _ ↦ m₀) L` has a complex eigenvalue `μ` with `μ.re = 1`,
    `μ.im = dt * lam`, and `μ.im ≠ 0`.
  - `Papers.arxiv_2608_09102.hasEigenvalue_bdf1UndampedMatrix_neumann2` and
    `Papers.arxiv_2608_09102.hasEigenvalue_bdf1UndampedMatrix_dirichlet2`
    (`Papers/arxiv_2608_09102/BDF1Scheme.lean`): concrete 1D finite-difference instantiations with
    `m₀ = ![0, 0, 1]` on `-Matrix.neumannLaplacian1D 2` (eigenvalues $1 \pm 2i\,\Delta t$) and
    `-Matrix.dirichletLaplacian1D 2 1` (eigenvalues $1 \pm i\,\Delta t$ and $1 \pm 3i\,\Delta t$).
  - `Papers.arxiv_2608_09102.hasEigenvalue_bdf1UndampedMatrix_nonconst_neumann2`
    (`Papers/arxiv_2608_09102/BDF1Scheme.lean`): spatially varying unit magnetization
    `nonconstUnitMag2` (`m 0 = (0, 0, 1)`, `m 1 = (1, 0, 0)`) on `-Matrix.neumannLaplacian1D 2`,
    exhibiting the non-real eigenvalue $1 + i\sqrt{2}\,\Delta t$.
- **Formalized statement**: For arbitrary spatially varying magnetization $\boldsymbol{m}$,
  `bdf1UndampedMatrix`, `bdf1DampedMatrix` ($0 \le \alpha\,\Delta t$), and `bdf1FullLLGMatrix`
  are unconditionally invertible (`IsUnit`) whenever $-\Delta_h$ is positive semidefinite
  (`isUnit_bdf1DampedMatrix`, `isUnit_bdf1UndampedMatrix`, `isUnit_bdf1FullLLGMatrix`), satisfy the
  adjoint fixed-point identity $A^\top \boldsymbol{m} = \boldsymbol{m}$ with exact eigenvalue $1$
  (`bdf1DampedMatrix_transpose_mulVec_toVecField`, `hasEigenvalue_one_bdf1DampedMatrix`), satisfy the
  commutator accretivity bound
  $\bigl(1 - \tfrac{1}{2}|\Delta t|\,\|[M, B]\|\bigr)\|\mathbf{v}\|^2 \le \mathbf{v}^\top A\mathbf{v}$
  (`le_dotProduct_bdf1UndampedMatrix_mulVec`, sharp for spatially varying $\boldsymbol{m}$ when
  $\Delta t > 2$ by `bdf1UndampedMatrix_nonconst_not_accretive`), and exhibit $\ell^2$ operator-norm
  and condition-number growth $\sqrt{1 + \tfrac{2}{3}(\Delta t\,\lambda)^2} = \mathcal{O}(|\Delta t|/h^2)$
  (`sqrt_le_opNorm_and_cond_bdf1Undamped`, `one_le_opNorm_inv_bdf1DampedMatrix`). For spatially
  constant unit magnetization $\boldsymbol{m}_0$, $A$ has exact longitudinal eigenvalue $1$
  (`hasEigenvalue_bdf1DampedMatrix_const_one`) and transverse complex conjugate eigenvalues
  $(1 - \alpha \Delta t\,\lambda) \pm i\,\Delta t\,\lambda$
  (`exists_nonreal_eigenvalue_bdf1DampedMatrix_const`), sharp constant-$\boldsymbol{m}_0$ coercivity
  `1`, and $\sqrt{1 + (\Delta t\,\lambda)^2}$ spatial conditioning growth
  (`sqrt_one_add_sq_le_opNorm_and_cond_bdf1Undamped_const`), compressing linearly toward $I$ as
  $\Delta t \to 0$ (`opNorm_sub_one_bdf1UndampedMatrix_le`).

---

### 3. Box-Domain Exchange Energy Laws and Magnetostatic Stray-Field Convention (Section 2)

- **Exchange energy conservation & dissipation** (`draft1_simulation_v1.tex`, lines 214–217):
  On axis-aligned rectangular box domains `euclideanBox a b` $\subset \mathbb{R}^d$, Green's first
  identity is proved unconditionally under standard Lean axioms (from Fubini's theorem and the
  Fundamental Theorem of Calculus), yielding exchange-energy conservation for $C^2$ undamped LL
  solutions (`hasDerivAt_exchangeEnergy_undampedLL`, `exchangeEnergy_const_of_undampedLL`) and exact
  dissipation / monotonicity for damped LL solutions (`deriv_exchangeEnergy_dampedLL`,
  `deriv_exchangeEnergy_dampedLL_nonpos`) under zero-flux (`IsZeroFluxBoxBC`, implied by
  homogeneous Neumann `isZeroFluxBoxBC_of_neumann` or stationary Dirichlet
  `isZeroFluxBoxBC_of_dirichlet`) or periodic (`IsBoxPeriodic`) boundary conditions.
- **Magnetostatic stray potential** (`draft1_simulation_v1.tex`, Eq. (6), lines 232–234):
  `strayPotential` defines the $\nabla_x |x - y|^{-1}$ integral and proves exact equivalence with the
  $-\nabla_y |x - y|^{-1}$ convention (`strayPotential_eq_neg_gradY` via
  `partialDeriv_inv_norm_sub_left_eq_neg_right`).

## Source & Attribution

- **Title**: *Efficient Multigrid Methods for Semi-implicit Landau-Lifshitz Schemes in Micromagnetic Simulations*
- **Author**: Changjian Xie (School of Mathematics and Physics, Xi'an Jiaotong-Liverpool University)
- **Source**: https://arxiv.org/abs/2608.09102 (`arXiv:2608.09102v1`, `draft1_simulation_v1.tex`)
- **Copyright**: Copyright © 2026 Changjian Xie, retained under the Creative Commons license below.
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`, https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Pursuant to Section 5 of CC BY 4.0, the original work is provided "as-is" and "as-available", without warranties of any kind.
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2608_09102/`, together with `README.md`, are an AI-generated formal mathematical adaptation of the source preprint `arXiv:2608.09102v1`. No endorsement by, or affiliation with, the original author is implied.

## Scope

- **Formalized mathematical scope**: Every mathematical model, discretization formula, matrix block structure, coarsening identity, iterative solver algorithm, and analytical spectral/initial-condition property in Sections 2, 3, and 4 of `arXiv:2608.09102v1` is formalized in Lean 4. Empirical wall-clock timing tables (`Tables 1–12`) and floating-point solver trajectory plots (`Figures 1–14`) in Section 4 are numerical experiment outputs rather than formal mathematical theorems; the analytical properties underlying Section 4 (eigenvalue locus, $\mathcal{O}(|\Delta t|/h^2)$ spatial conditioning growth, $\mathcal{O}(|\Delta t|)$ temporal spectrum compression, nonvanishing denominator of the projection step, collapse of the $\sin(0)$ initial profile to $(0, 0, 1)$, and unit-sphere properties of the `C1`, `S`, `C`, and `Flower` initial states) are all proved formally.

## Section-to-Module Mapping

| Paper Section (`draft1_simulation_v1.tex`) | Lean Module(s) | Key Formalized Contents |
|:--- |:--- |:--- |
| Reusable aggregation AMG coarsening (`Section 3.1.1`) | `PaperLib.NumericalAnalysis.LinearAlgebra.Aggregation` | Piecewise-constant Boolean prolongation `Matrix.aggProlongation`, disjoint families & partitions (`IsAggregateFamily`, `IsAggregatePartition`), diagonal Gram matrix, semiring column-rank injectivity, direct block-sum Galerkin formula `(A_c)_{ij} = ∑_{k ∈ G_i} ∑_{l ∈ G_j} A_{kl}`, symmetry/SPD/coercivity inheritance, and non-symmetric strictly accretive coarse invertibility |
| Reusable variable-preconditioned GCR / GMRESR (`Section 3.1.2`) | `PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.PreconditionedGCR` | Upper-triangular GCR factorizations `Matrix.IsGCRFactorization` (`A Z = C Γ`), Modified Gram–Schmidt step extension (`extend_mgs`), stepwise residual recursion (`gcrResStep`) with Pythagorean norm drop, economical update `gcrEconUpdate`, minimal-residual `IsLeast` optimality, and exact equivalence with recursive standard GCR/GMRESR (`gcrStandardUpdate`) |
| Section 2: Continuous LL / LLG governing PDEs | `Papers.arxiv_2608_09102.ContinuousModel` | Precession `llPrecession`, Gilbert damping `llDamping`, torque `llRhs`, vector triple-product & component formulas, `TauCeti.crossProductMatrix` bridge, spatial calculus operators (`partialDeriv`, `gradSq`, `vecLaplacian`, `exchangeEnergy`), PDE solution predicates (`IsUndampedLLSolution`, `IsDampedLLSolution`, `IsFullLLGSolution`), unit-length conservation, unconditional box-domain Green's-identity exchange-energy conservation & dissipation (`IsZeroFluxBoxBC`, `IsBoxPeriodic`), unconditional smooth 1D helical spin-wave solution `helicalWave1D`, anisotropy/source/stray fields (`strayPotential_eq_neg_gradY`), and Permalloy dimensionless constants |
| Sections 2.1–2.2 & Section 4.1 spectrum | `Papers.arxiv_2608_09102.BDF1Scheme` | Block operators `toVecField`, `blockLaplacian`, `discreteCrossMatrix`; undamped, damped, and full LLG semi-implicit BDF1 matrices (`bdf1UndampedMatrix`, `bdf1DampedMatrix`, `bdf1FullLLGMatrix`, `bdf1FullLLGRhs`) with exact $3 \times 3$ block entries and componentwise difference equivalences; pointwise orthogonality and Pythagorean norm growth `1 ≤ ‖u i‖₂²`; symmetric-part commutator identity and sharpness counterexample `bdf1UndampedMatrix_nonconst_not_accretive`; general-`m` unconditional invertibility (`isUnit_bdf1DampedMatrix`, `isUnit_bdf1UndampedMatrix`, `isUnit_bdf1FullLLGMatrix`), adjoint fixed point & eigenvalue `1`; constant-`m₀` strict accretivity and exact complex eigenvalues $(1 - \alpha \Delta t\,\lambda) \pm i\,\Delta t\,\lambda$; concrete `neumannLaplacian1D` and `dirichletLaplacian1D` instantiations |
| Section 3 & Section 4.1 conditioning | `Papers.arxiv_2608_09102.MultigridSolver` | `bdf1CoarseMatrix`, Boolean row-sparsity bounds, component-preserving `blockAggregates`, general-`m` and constant-`m₀` coarse coercivity amplification & `IsUnit` invertibility (`coercive_bdf1CoarseMatrix_*`, `isUnit_bdf1CoarseMatrix_*`), `bdf1TwoGridError`, $\mathcal{O}(n_0)$ V-cycle work bounds (`vCycleWork_bdf1_le`, factors $4$ and $\ge 3$), `IsVariablePreconGCR`, `bdf1PreconGCRSolve`, early-stopping tolerance guarantees, general-`m` & constant-`m₀` accretive GCR/GMRES contraction (`exists_oneStep_bdf1*_gcr_contraction*`, `norm_sub_gmresIterate_bdf1*_le`), `one_le_opNorm_inv_bdf1DampedMatrix`, $\mathcal{O}(|\Delta t|/h^2)$ condition-number growth (`sqrt_le_opNorm_and_cond_bdf1Undamped*`), and end-to-end concrete execution witnesses |
| Section 4: Initial profiles & projection | `Papers.arxiv_2608_09102.InitialConditions` | Spherical profile `initSmoothProfile`, polar-angle-$0$ profiles `initTrivial1D`/`2D`/`3D` proved identically equal to $(0, 0, 1)$, smooth non-constant 3D `initC1State3D`, piecewise-constant `initSState`, `initCState`, and `initFlowerState` with unit-length and branch-disjointness theorems, and unit-sphere normalization `normalizeVec` |

## Verification

```bash
lake build --no-ansi -q PaperLib.NumericalAnalysis.LinearAlgebra.Aggregation PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.PreconditionedGCR Papers.arxiv_2608_09102.ContinuousModel Papers.arxiv_2608_09102.BDF1Scheme Papers.arxiv_2608_09102.MultigridSolver Papers.arxiv_2608_09102.InitialConditions
lake exe runLinter --no-build PaperLib.NumericalAnalysis.LinearAlgebra.Aggregation PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.PreconditionedGCR Papers.arxiv_2608_09102.ContinuousModel Papers.arxiv_2608_09102.BDF1Scheme Papers.arxiv_2608_09102.MultigridSolver Papers.arxiv_2608_09102.InitialConditions
lake exe module-system PaperLib.NumericalAnalysis.LinearAlgebra.Aggregation PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.PreconditionedGCR Papers.arxiv_2608_09102.ContinuousModel Papers.arxiv_2608_09102.BDF1Scheme Papers.arxiv_2608_09102.MultigridSolver Papers.arxiv_2608_09102.InitialConditions
lake exe axioms --module Papers.arxiv_2608_09102.ContinuousModel Papers.arxiv_2608_09102.BDF1Scheme Papers.arxiv_2608_09102.MultigridSolver Papers.arxiv_2608_09102.InitialConditions
```
