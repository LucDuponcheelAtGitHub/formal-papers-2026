# A Globally Convergent Variational Framework for Mode Number Detection via Spectral Cutting Curves

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the variational supporting-baseline, boundary-value, Lagrangian-duality, discretization, extrapolation, and mode-thresholding theory of `arXiv:2601.01343v3`.

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing Chenjie Zhong, Zhipeng Li, Shangzhi Xu, Xiaohu Li, Luodan Zhang, and Jianjun Yuan, *A Globally Convergent Variational Framework for Mode Number Detection via Spectral Cutting Curves* (`arXiv:2601.01343v3`), together with compiling Lean 4 counterexamples satisfying all standing assumptions of the paper and sharp amended theorems proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Theorem 2.3 Inhomogeneous Equation Cross-Reference

- **Source location (`arXiv:2601.01343v3`)**: `main.tex`, Section 2.4.2, Theorem 2.3, referencing Eq. (2.14) (Section 2.3).
- **Note**: Theorem 2.3 states that under `α(x) > 0`, every solution of Eq. (2.14) (`2 α'' g'' + 4 α' g⁽³⁾ + 2 α g⁽⁴⁾ = β - λ + μ`) with homogeneous clamped boundary conditions `g(a) = g(b) = g'(a) = g'(b) = 0` is identically zero. The proof, however, integrates `(2 α g'')'' = 0`—i.e., the *homogeneous* Euler–Poisson equation with zero right-hand side—rather than Eq. (2.14) with non-zero forcing `β - λ + μ`. For literal Eq. (2.14), the clamped homogeneous problem has a unique *non-zero* solution whenever `β - λ + μ ≠ 0`.
- **Lean counterexample**: `Papers.arxiv_2601_01343.literalFinal_homog_counterexample` in [BoundaryValueProblem.lean](Papers/arxiv_2601_01343/BoundaryValueProblem.lean) (with constant weights `α ≡ 1`, `β ≡ 1` and multipliers `λ = 0`, `μ = 0` on `(0, 1)`): the function
  `g(x) = x² (1 - x)² / 48`
  is `C⁴`, satisfies `0 ≤ g(x) ≤ 1` on `[0, 1]`, satisfies `g(0) = g(1) = g'(0) = g'(1) = 0`, and solves literal Eq. (2.14) (`2 α'' g'' + 4 α' g⁽³⁾ + 2 α g⁽⁴⁾ = 1 = β - λ + μ`) everywhere on `ℝ`, yet `g(1 / 2) = 1 / 768 ≠ 0`.
- **Formalization**:
  - `homog_eulerPoisson_eq_zero` and `eqOn_of_isDivergenceEulerPoissonOn` ([BoundaryValueProblem.lean](Papers/arxiv_2601_01343/BoundaryValueProblem.lean)) prove zero-solution uniqueness for the homogeneous divergence-form equation `(2 α g'')'' = 0` requiring only continuity `α ∈ C([a, b])`, `α > 0` (removing the unstated `α ∈ C²([a, b])` requirement in expanded Eq. (2.13)), with classical specialization `homog_eulerPoisson_classical_eq_zero`.
  - `solveEulerPoissonClassical` and `VariationalBaseline.clampedQuadraticMin_eq_classical` ([GreenSolverAndRegularity.lean](Papers/arxiv_2601_01343/GreenSolverAndRegularity.lean)) prove existence, uniqueness, `C⁴` regularity (when `α ∈ C²`), and weak–classical equivalence for the inhomogeneous problem `(2 α g'')'' = β - λ + μ`.

---

### 2. Corollary 2.4 Five-Point Discrete System Invertibility

- **Source location (`arXiv:2601.01343v3`)**: `main.tex`, Section 2.4.2, Corollary 2.4, referencing Eq. (2.16) (Section 2.3 and Section 3.1) and Supplementary Section 1 (`ex_supplement.tex`).
- **Note**: Corollary 2.4 asserts that every discrete linear system of Eq. (2.16) (`[(2 A⁽²⁾ α) ⊙ G⁽²⁾ + (4 A⁽¹⁾ α) ⊙ G⁽³⁾ + 2 α ⊙ G⁽⁴⁾; B] g = c`) always admits a unique solution whenever `α > 0`. For non-constant positive weights `α`, however, the non-symmetric five-point coupling terms `(2 A⁽²⁾ α) ⊙ G⁽²⁾` and `(4 A⁽¹⁾ α) ⊙ G⁽³⁾` can cancel the central fourth-difference diagonal of `2 α ⊙ G⁽⁴⁾`, making the square `(N + 1) × (N + 1)` matrix singular even for smooth strictly positive functions `α ≥ 1`.
- **Lean counterexamples**: In [DiscreteAndThreshold.lean](Papers/arxiv_2601_01343/DiscreteAndThreshold.lean):
  - `discretePaperMatrix_four_singular` constructs `N = 4` with strictly positive weights `α = ![1, 37 / 4, 5, 37 / 4, 1]`, showing `discretePaperMatrix 4 _ α *ᵥ ![0, 0, 1, 0, 0] = 0`, hence `¬ IsUnit (discretePaperMatrix 4 _ α)`.
  - `discretePaperMatrix_four_singular_interpolant` constructs the smooth (`C^∞`) function
    `αfn(x) = 5 + 96 (x - 1/2)² - 448 (x - 1/2)⁴ ≥ 1` on `[0, 1]`
    whose uniform grid samples `(αfn (i / 4))_{i=0}^4` reproduce that exact singular `N = 4` matrix.
- **Adjusted formulations**: Both proved in [DiscreteAndThreshold.lean](Papers/arxiv_2601_01343/DiscreteAndThreshold.lean):
  1. `isUnit_discretePaperMatrix_const`: for constant positive weights `α ≡ α₀ > 0` and every `4 ≤ N`, the paper's five-point matrix `discretePaperMatrix N _ (fun _ ↦ α₀)` is invertible (`IsUnit`), proved via discrete integration by parts factoring the interior rows through `D₂ᵀ D₂`.
  2. `posDef_divFormMatrix` and `isUnit_divFormMatrix`: the symmetric divergence-form discretization
     `divFormMatrix N α = (fdD2 N)ᵀ * Matrix.diagonal (fun j ↦ 2 * α j) * fdD2 N + (fdB N)ᵀ * fdB N`
     is symmetric positive definite (`Matrix.PosDef`), hence invertible with strictly positive determinant, for **every** `2 ≤ N` and **every** strictly positive weight vector `α : Fin (N - 1) → ℝ`.

---

### 3. Theorem 2.6 Unweighted Fejér Monotonicity for Unequal Stepsizes

- **Source location (`arXiv:2601.01343v3`)**: `main.tex`, Algorithm 1 (Section 2.3), Eq. (2.20), and Section 2.4.3, Theorem 2.6 (Eqs. (2.27) and (2.36)).
- **Note**: Algorithm 1 and Eq. (2.20) use two independent dual stepsizes `θ` (for `λ`) and `γ` (for `μ`). In Theorem 2.6, the proof substitutes `η = max {θ, γ}` and derives the unweighted `L² × L²` Fejér monotonicity bound Eq. (2.36) (`‖(λ* - λ_{k+1}, μ* - μ_{k+1})‖₂² ≤ ‖(λ* - λ_k, μ* - μ_k)‖₂²`). When `θ ≠ γ`, replacing `(θ, γ)` by a scalar `η` breaks both Eq. (2.27) and unweighted Fejér monotonicity: the unweighted `L² × L²` distance to a dual optimizer can strictly increase in a single step even when both `θ` and `γ` are well inside `(0, 1 / L_G)`.
- **Lean counterexample**: `Papers.arxiv_2601_01343.unequal_stepsize_unweighted_fejer_counterexample` in [DualWeightedRepair.lean](Papers/arxiv_2601_01343/DualWeightedRepair.lean), constructed on `erratum3Baseline` (`(a, b) = (0, 1)`, `α ≡ 1`, `β ≡ 1`, `f = 0`, `bc = ((0, 0), (0, 0))`, `g0 = 0`): for dual optimizer `z* = (1, 0) ∈ P.dualOptSet`, feasible initial multiplier `z₀ = (2, 2)`, and admissible unequal stepsizes `0 < γ = 1 / 4 < θ = 1 < 1 / L_G = π⁴`, one step of Algorithm 1 strictly increases the unweighted norm and distance:
  `‖z₀ - z*‖² < ‖P.dualAscentStep θ γ z₀ - z*‖²` and `dist z₀ z* < dist (P.dualAscentStep θ γ z₀) z*`.
- **Formalization**: [DualWeightedRepair.lean](Papers/arxiv_2601_01343/DualWeightedRepair.lean) equips `DualSpace a b` with the stepsize-weighted inner product `weightedInner θ γ` and squared norm `weightedNormSq θ γ (λ, μ) = θ⁻¹ ‖λ‖² + γ⁻¹ ‖μ‖²`, proving for **all** `0 < θ, γ ≤ 1 / L_G`:
  - `weighted_two_mul_dualFun_sub_step_le` and `weighted_isFejerMonotone_dualAscentSeq` (weighted Fejér monotonicity in `weightedNormSq θ γ`);
  - `weighted_dualFun_sub_dualAscentSeq_le` (unconditional `O(1 / k)` dual gap bound);
  - `tendsto_dualFun_dualAscentSeq_unequal` (unconditional dual objective convergence `G(z_k) → P.primalObj P.primalMinimizer`); and
  - `existsUnique_mem_dualOptSet_and_tendsto_weak_unequal` (weighted Opial weak convergence whenever `P.dualOptSet.Nonempty`).

---

### 4. Dual Optimizer Attainment in `L²(a, b) × L²(a, b)` Despite Zero Duality Gap

- **Source location (`arXiv:2601.01343v3`)**: Supplementary Section 2.3 (`ex_supplement.tex`) and `main.tex`, Section 2.4.3, Theorem 2.6.
- **Note**: Supplementary Section 2.3 applies the convex separating hyperplane theorem to the epigraph set `S` to deduce existence of dual multipliers `(λ*, μ*)` in the `L²` function space achieving the dual supremum, and Theorem 2.6 assumes existence of an `L²` maximizer `(λ*, μ*)`. While zero duality gap (`sSup (G '' nonnegCone) = P.primalObj P.primalMinimizer`) holds unconditionally on `L²(a, b) × L²(a, b)`, the separating functional from epigraph separation lies in the dual of `C⁰([a, b])` (Radon measures) rather than `L²`: when the optimal baseline `g*` touches `f` on an interior plateau with third-derivative jumps, the Lagrange multiplier contains Dirac point-mass components and cannot belong to `L²(a, b)`.
- **Lean counterexample**: `Papers.arxiv_2601_01343.erratum4_dualOptSet_empty` in [DualNonAttainment.lean](Papers/arxiv_2601_01343/DualNonAttainment.lean), constructed via `VariationalBaseline.ofH2Spectrum` on `erratum4Baseline` (`(a, b) = (0, 1)`, constant weights `α ≡ 1`, `β ≡ 11664`, smooth `C²` strictly positive spectrum `f ≥ 1` on `[0, 1]` touching `2` on `[1 / 3, 2 / 3]`, and clamped boundary conditions `bc = h2ClampedTraceL zero_lt_one f = ((1, 1), (0, 0))` matching Eq. (2.15)): all standing assumptions of the paper hold and strong duality `sSup (G '' nonnegCone) = P.primalObj P.primalMinimizer` holds by `strongDuality_dualFun` (with exact primal minimizer `g* = 1 + e4G` touching `f` on `[1 / 3, 2 / 3]`), yet
  `erratum4Baseline.dualOptSet = ∅`.
- **Formalization**: Strong duality (`strongDuality_dualFun` in [LagrangeDuality.lean](Papers/arxiv_2601_01343/LagrangeDuality.lean)), dual objective convergence (`tendsto_dualFun_dualAscentSeq` in [DualAscentConvergence.lean](Papers/arxiv_2601_01343/DualAscentConvergence.lean) and `tendsto_dualFun_dualAscentSeq_unequal` in [DualWeightedRepair.lean](Papers/arxiv_2601_01343/DualWeightedRepair.lean)), and Theorem 2.7 strong `H²(a, b)` and uniform `C¹([a, b])` primal convergence (`tendsto_primalSeq`, `tendsto_primalSeq_unequal`, `tendstoUniformly_h2RepL_primalSeq` in [PrimalConvergenceAndWorkflow.lean](Papers/arxiv_2601_01343/PrimalConvergenceAndWorkflow.lean)) are proved **unconditionally**, without requiring `P.dualOptSet.Nonempty`. Theorems concerning iterate convergence in `L²(a, b) × L²(a, b)` (`isFejerMonotone_dualAscentSeq`, `existsUnique_mem_dualOptSet_and_tendsto_weak`, `exists_subseq_tendstoUniformly_dualAscentSeq`, and their weighted counterparts) take `P.dualOptSet.Nonempty` as an explicit hypothesis.

## Source & Attribution

- **Title**: *A Globally Convergent Variational Framework for Mode Number Detection via Spectral Cutting Curves*
- **Author(s)**: Chenjie Zhong, Zhipeng Li, Shangzhi Xu, Xiaohu Li, Luodan Zhang, Jianjun Yuan
- **Copyright**: Copyright © 2026 Chenjie Zhong, Zhipeng Li, Shangzhi Xu, Xiaohu Li, Luodan Zhang, Jianjun Yuan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.01343 (`arXiv:2601.01343v3`); arXiv math-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical scope**: Formalizes all definitions, lemmas, theorems, corollaries, and algorithmic convergence results in Sections 2.3, 2.4.1–2.4.4, 3.1–3.4, and Supplementary Sections 1–2 (`ex_supplement.tex`) of `arXiv:2601.01343v3`, including four statement discrepancies resolved with compiling counterexamples and adjusted formulations in `## Formalization Notes`.
- **Empirical experiments**: Section 4 and Supplementary Section 3 (`ex_supplement.tex`) report empirical MATLAB/SVMD/VMD benchmarks and MIT-BIH ECG plots rather than mathematical theorems; those numerical experiments are outside the formal theorem scope, while `demoSignalBaseline` and `demoSignal_convergence_and_extrapolation` in [PrimalConvergenceAndWorkflow.lean](Papers/arxiv_2601_01343/PrimalConvergenceAndWorkflow.lean) certify joint satisfiability of all workflow hypotheses on a concrete non-constant smooth spectrum with spatially varying weights.

## Module Architecture

| Module | Mathematical Contents |
|:--- |:--- |
| [SobolevInterval.lean](Papers/arxiv_2601_01343/SobolevInterval.lean) | Canonical `H²(a, b) = W^{2,2}(a, b)` space, value/derivative/clamped trace maps, Wirtinger coercivity |
| [ProblemAndConvexity.lean](Papers/arxiv_2601_01343/ProblemAndConvexity.lean) | `VariationalBaseline` setup (Eqs. (2.4), (2.5), (2.15)) and Lemma 2.1 (convexity) |
| [PrimalWellPosedness.lean](Papers/arxiv_2601_01343/PrimalWellPosedness.lean) | Strong convexity, coercivity, `clampedQuadraticMin`, Lipschitz stability, unique `primalMinimizer` |
| [BoundaryValueProblem.lean](Papers/arxiv_2601_01343/BoundaryValueProblem.lean) | Euler–Poisson ODE (Eqs. (2.10)–(2.14)), Theorem 2.3 uniqueness, Note 1 counterexample |
| [GreenSolverAndRegularity.lean](Papers/arxiv_2601_01343/GreenSolverAndRegularity.lean) | Inhomogeneous Green solver `solveEulerPoissonClassical`, `C⁴` upgrade, weak–classical equivalence |
| [DiscreteAndThreshold.lean](Papers/arxiv_2601_01343/DiscreteAndThreshold.lean) | Five-point stencil matrices (`fdG1`–`fdG4`, `fdB`), Hadamard broadcasting, Corollary 2.4 counterexample + repairs (Note 2), Gaussian KDE peak existence |
| [LagrangeDuality.lean](Papers/arxiv_2601_01343/LagrangeDuality.lean) | Dual Hilbert space `L²(a, b) × L²(a, b)`, Lagrangian Eq. (2.6), Lemma 2.2 concavity, `L`-smoothness Eq. (2.23), unconditional strong duality |
| [DualAscentConvergence.lean](Papers/arxiv_2601_01343/DualAscentConvergence.lean) | Lemma 2.5 projection inequality, proximal-gradient equivalence, Theorem 2.6 (`O(1 / k)` bound, Opial weak convergence, Cases I–IV including direct monotonicity via Eq. (2.29) in Case IV, Arzelà–Ascoli uniform convergence) |
| [DualWeightedRepair.lean](Papers/arxiv_2601_01343/DualWeightedRepair.lean) | Note 3 unequal-stepsize counterexample and `weightedNormSq` repair for all `0 < θ, γ ≤ 1 / L_G` |
| [DualNonAttainment.lean](Papers/arxiv_2601_01343/DualNonAttainment.lean) | Note 4 witness `erratum4Baseline` showing `dualOptSet = ∅` despite zero duality gap |
| [SmoothExtrapolation.lean](Papers/arxiv_2601_01343/SmoothExtrapolation.lean) | Section 3.2 cubic-Hermite `H²` boundary extrapolation and `smoothExtendBaseline` |
| [PrimalConvergenceAndWorkflow.lean](Papers/arxiv_2601_01343/PrimalConvergenceAndWorkflow.lean) | Unconditional Theorem 2.7 strong `H²` / uniform `C¹` convergence (`O(1 / √k)` rates), stopping criterion, Algorithm 1+2 workflow, non-constant witness `demoSignalBaseline` |

## Source-to-Lean Correspondence

| Paper Reference (`arXiv:2601.01343v3`) | Lean Module & Key Declaration(s) |
|:--- |:--- |
| Sec. 2.3, Eqs. (2.4), (2.5), (2.15) | [ProblemAndConvexity.lean](Papers/arxiv_2601_01343/ProblemAndConvexity.lean): `VariationalBaseline`, `VariationalBaseline.ofH2Spectrum`, `VariationalBaseline.primalObj`, `VariationalBaseline.feasibleSet` |
| Sec. 2.3, Eq. (2.6) | [LagrangeDuality.lean](Papers/arxiv_2601_01343/LagrangeDuality.lean): `DualSpace`, `nonnegCone`, `VariationalBaseline.lagrangian`, `VariationalBaseline.dualFun` |
| Sec. 2.3, Eqs. (2.10)–(2.14) | [BoundaryValueProblem.lean](Papers/arxiv_2601_01343/BoundaryValueProblem.lean): `eulerPoissonLHS`, `IsDivergenceEulerPoissonOn`, `eulerPoissonLHS_eq_deriv_twice` |
| Sec. 2.4.1, Lemma 2.1 & Supp. Sec. 2.1 | [ProblemAndConvexity.lean](Papers/arxiv_2601_01343/ProblemAndConvexity.lean): `VariationalBaseline.primalObj_convex_comb`, `VariationalBaseline.convexOn_primalObj`, `VariationalBaseline.convex_feasibleSet`; [PrimalWellPosedness.lean](Papers/arxiv_2601_01343/PrimalWellPosedness.lean): `VariationalBaseline.existsUnique_primalMinimizer` |
| Sec. 2.4.1, Lemma 2.2 & Supp. Sec. 2.2–2.3 | [LagrangeDuality.lean](Papers/arxiv_2601_01343/LagrangeDuality.lean): `VariationalBaseline.concaveOn_dualFun`, `VariationalBaseline.strongDuality_dualFun`; [DualNonAttainment.lean](Papers/arxiv_2601_01343/DualNonAttainment.lean): `erratum4_dualOptSet_empty` |
| Sec. 2.4.2, Theorem 2.3 | [BoundaryValueProblem.lean](Papers/arxiv_2601_01343/BoundaryValueProblem.lean): `homog_eulerPoisson_eq_zero`, `homog_eulerPoisson_classical_eq_zero`, `literalFinal_homog_counterexample`; [GreenSolverAndRegularity.lean](Papers/arxiv_2601_01343/GreenSolverAndRegularity.lean): `solveEulerPoissonClassical`, `VariationalBaseline.clampedQuadraticMin_eq_classical` |
| Sec. 2.4.2, Corollary 2.4, Sec. 3.1 & Supp. Sec. 1 | [DiscreteAndThreshold.lean](Papers/arxiv_2601_01343/DiscreteAndThreshold.lean): `fdG1`–`fdG4`, `fdB`, `colHadamard`, `colHadamard_mulVec`, `discretePaperMatrix`, `discretePaperMatrix_four_singular`, `isUnit_discretePaperMatrix_const`, `divFormMatrix`, `posDef_divFormMatrix` |
| Sec. 2.3, Algorithm 1 & Sec. 2.4.3, Eq. (2.20) | [DualAscentConvergence.lean](Papers/arxiv_2601_01343/DualAscentConvergence.lean): `VariationalBaseline.dualAscentStep`, `VariationalBaseline.dualAscentSeq`, `VariationalBaseline.dualAscentStep_eq_proxGradStep` |
| Sec. 2.4.3, Lemma 2.5 & Eq. (2.21) | [DualAscentConvergence.lean](Papers/arxiv_2601_01343/DualAscentConvergence.lean): `coneProjL2`, `coneProj`, `integral_sub_max_zero_mul_le_zero`, `inner_sub_coneProjL2_le_zero`, `coneProj_eq_metricProj` |
| Sec. 2.4.3, Theorem 2.6 & Eqs. (2.23), (2.29), (2.36) | [LagrangeDuality.lean](Papers/arxiv_2601_01343/LagrangeDuality.lean): `VariationalBaseline.dualGrad`, `VariationalBaseline.hasLipschitzGrad_neg_dualFun`; [DualAscentConvergence.lean](Papers/arxiv_2601_01343/DualAscentConvergence.lean): `dualFun_dualAscentStep_sub_ge`, `dualFun_sub_dualAscentSeq_le`, `tendsto_dualFun_dualAscentSeq`, `isFejerMonotone_dualAscentSeq`, `existsUnique_mem_dualOptSet_and_tendsto_weak`, `inner_dualGrad_dualOpt_eq_zero`, `dualAscentStep_eq_self_of_mem_dualOptSet`, `exists_subseq_tendstoUniformly_dualAscentSeq`; [DualWeightedRepair.lean](Papers/arxiv_2601_01343/DualWeightedRepair.lean): `unequal_stepsize_unweighted_fejer_counterexample`, `weightedNormSq`, `weighted_isFejerMonotone_dualAscentSeq`, `tendsto_dualFun_dualAscentSeq_unequal` |
| Sec. 2.4.4, Theorem 2.7 | [PrimalConvergenceAndWorkflow.lean](Papers/arxiv_2601_01343/PrimalConvergenceAndWorkflow.lean): `VariationalBaseline.primal_coercivity_le_dualGap`, `VariationalBaseline.tendsto_primalSeq`, `VariationalBaseline.tendsto_primalSeq_unequal`, `VariationalBaseline.primalSeq_sub_norm_le_inv_sqrt`, `VariationalBaseline.tendstoUniformly_h2RepL_primalSeq`, `VariationalBaseline.tendsto_primalSeq_succ_sub_zero` |
| Sec. 3.2, Boundary extrapolation | [SmoothExtrapolation.lean](Papers/arxiv_2601_01343/SmoothExtrapolation.lean): `hermiteLeftExt`, `hermiteRightExt`, `smoothExtendH2`, `smoothExtendH2_ge`, `VariationalBaseline.smoothExtendBaseline` |
| Sec. 3.3, KDE thresholding, Eqs. (3.6)–(3.7) | [DiscreteAndThreshold.lean](Papers/arxiv_2601_01343/DiscreteAndThreshold.lean): `stdGaussianKernel`, `kdeDensity`, `exists_isMaxOn_kdeDensity`, `modeProtrusion`, `modeSupport` |
| Sec. 3.4, Algorithm 2 (Whole Workflow) | [PrimalConvergenceAndWorkflow.lean](Papers/arxiv_2601_01343/PrimalConvergenceAndWorkflow.lean): `VariationalBaseline.tendsto_stopping_ratio_zero`, `VariationalBaseline.exists_stopping_ratio_lt`, `VariationalBaseline.workflow_global_convergence_and_threshold`, `demoSignalBaseline`, `demoSignal_convergence_and_extrapolation`, `demoSignal_workflow` |
