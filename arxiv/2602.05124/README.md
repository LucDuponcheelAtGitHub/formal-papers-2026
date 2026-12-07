# Formalization of `arXiv:2602.05124v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 formalization under standard Lean axioms of:

> **Yesom Park and Stanley Osher**, *Scalable Fixed-Point Framework for High-Dimensional
> Hamilton–Jacobi Equations*, `arXiv:2602.05124v1` (`main.tex`).

## Source & Attribution

- **Title**: *Scalable Fixed-Point Framework for High-Dimensional Hamilton–Jacobi Equations*
- **Author(s)**: Yesom Park, Stanley Osher
- **Copyright**: Copyright © 2026 Yesom Park, Stanley Osher (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.05124 (`arXiv:2602.05124v1`); *SIAM Journal on Scientific Computing* (2026), DOI: https://doi.org/10.1137/25m1828213
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

All declarations live strictly in `namespace Papers.arxiv_2602_05124`.

| Module | Scope |
| :--- | :--- |
| `Papers/arxiv_2602_05124.lean` | Top-level umbrella re-exporting all five paper modules |
| `Papers/arxiv_2602_05124/FixedPointHopfLax.lean` | Section 2.1 & Theorem 2.1: Hopf–Lax functionals (`TauCeti.hopfLax` & `TauCeti.PDE.hopfLaxEvo` bridge), Picard operator & Algorithm 2.1, global contraction & variational optimality, Bolza optimal control, classical and evolutionary viscosity Hamilton–Jacobi PDE |
| `Papers/arxiv_2602_05124/ErrorComplexity.lean` | Theorems 2.2 & 2.3: residual minimizer/gradient/control error bounds, Theorem 2.2(2) counterexample & sharp repairs, linear contraction, guarded logarithmic iteration complexity & `=Θ[𝓝[>] 0]` asymptotics |
| `Papers/arxiv_2602_05124/MultiInit.lean` | Section 2.3 & Theorem 2.4: multi-initialization candidate selection, local contractions vs forward-invariant basins, Theorem 2.4 & finite-`N` product counterexamples, and sharp Borel/density/hypercube probabilistic completeness |
| `Papers/arxiv_2602_05124/SmoothBenchmarks.lean` | Section 3.1: isotropic Burgers' quadratic HJ (classical & viscosity), anisotropic SPD LQR optimal control (plus non-commuting SPD minimizer counterexample & unconditional value formula), and cubic Hamiltonian Legendre duality & unique variational minimizer |
| `Papers/arxiv_2602_05124/KinkBenchmarks.lean` | Sections 3.2 & 3.3: non-smooth initial data (`x |x|`, `x² log(2 + |x|)`, `x² log(1 + |x|)`) and `d`-dimensional steady (`-‖x‖₁`) & unsteady (`∑ min(x_i, 0)`) kink closed-form viscosity solutions with `2^d` orthant multi-initialization completeness |

## Source-to-Lean Correspondence

| Source Item (`main.tex`) | Key Lean Declarations (`Papers.arxiv_2602_05124.*`) |
| :--- | :--- |
| Eq. (2.1) | `hasGradientAt_hopfLaxVal`, `hasDerivAt_hopfLaxVal`, `hamiltonJacobi_pde_hopfLaxVal`, `tendsto_hopfLaxVal_nhdsGT_zero`, `isEvolutiveHJSolutionOn_hopfLaxVal` |
| Eq. (2.2) | `hopfLaxConjugateObj`, `hopfLaxConjugateVal`, `hopfLaxRealObj`, `hopfLaxVal`, `hopfLaxVal_eq_hopfLax`, `hopfLaxVal_eq_hopfLax_of_lipschitz`, `hopfLaxVal_eq_hopfLaxEvo_of_lipschitz` |
| Eqs. (2.3)–(2.4) & Algorithm 2.1 | `picardHopfLaxOp`, `picardHopfLaxIter`, `picardHopfLaxResidual`, `picardHopfLaxAlg`, `exists_picardHopfLaxAlg_eq_of_exists_lt`, `picardHopfLaxAlg_eq_of_forall_le` |
| Eqs. (2.5)–(2.6) | `optimalControl`, `optimalControl_eq_gradient`, `optimalControlCost`, `isGLB_optimalControlCost_hopfLax`, `optimalControlCost_optimalControl_le` |
| Theorem 2.1 | `contractingWith_picardHopfLaxOp`, `hopfLaxMinimizer`, `fixedPoint_convergence_hopfLax`, `fixedPoint_convergence_hopfLax_real` |
| Theorem 2.2 | `norm_picardHopfLaxIter_sub_hopfLaxMinimizer_le_residual`, `counterexample_unrepaired_solution_error`, `abs_hopfLaxVal_sub_hopfLaxIterVal_le`, `abs_hopfLaxVal_sub_hopfLaxIterVal_le_quad`, `witness_solution_error_repairs_euclidean`, `norm_gradient_hopfLaxVal_sub_hopfLaxIterGrad_le`, `picardHopfLaxAlg_error_bounds_of_exists_lt` |
| Theorem 2.3 | `norm_picardHopfLaxIter_sub_hopfLaxMinimizer_le_pow`, `norm_picardHopfLaxResidual_le_pow`, `norm_picardHopfLaxResidual_le_of_log_div_le`, `picardIterationBound`, `norm_picardHopfLaxResidual_le_of_picardIterationBound_le`, `isBigO_picardIterationBound`, `isTheta_picardIterationBound` |
| Section 2.3 | `multiInitIter`, `multiInitSelect`, `isMinOn_multiInitSelect_of_isMinOn`, `hypercube`, `uniformHypercubeMeasure` |
| Theorem 2.4 | `IsLocalContractionAt`, `IsForwardInvariantContractionOn`, `counterexample_unrepaired_probabilistic_completeness`, `counterexample_finite_N_product_formula`, `probabilistic_completeness_of_mem_support`, `probabilistic_completeness_withDensity_interior`, `probabilistic_completeness_forwardInvariant`, `probabilistic_completeness_uniformHypercube`, `witness_probabilistic_completeness_euclidean` |
| Section 3.1.1 Burgers' HJ (Table 2) | `burgersQuad`, `hopfLaxVal_burgersQuad`, `hamiltonJacobi_pde_burgersQuad`, `isEvolutiveHJSolutionOn_burgersQuad`, `picardHopfLaxIter_burgersQuad`, `tendsto_picardHopfLaxIter_burgersQuad` |
| Section 3.1.2 LQR (Eqs. (3.2)–(3.3), Table 3) | `posDef_smul_transpose_mul_self_add_one`, `lqrHamiltonian`, `hopfLaxRealObj_lqr_strict_min`, `lqr_minimizer_eq_of_commute`, `hopfLaxVal_lqr`, `lqr_bolza_minimizer`, `counterexample_lqr_noncommuting_minimizer`, `tendsto_picardHopfLaxIter_lqr`, `witness_lqr_convergence_fin2` |
| Section 3.1.3 Cubic Hamiltonian (Table 4) | `cubicHamiltonian`, `cubicInitCost`, `fenchelConjugate_cubicHamiltonian`, `picardHopfLaxOp_cubic`, `existsUnique_min_hopfLaxRealObj_cubic` |
| Section 3.2 Non-Smooth Initial Data (Figures 1–2) | `absQuadInit`, `hasDerivAt_absQuadInit`, `isGLB_optimalControlCost_absQuadInit`, `logQuadInit`, `isGLB_optimalControlCost_logQuadInit`, `logOneQuadInit`, `isGLB_optimalControlCost_logOneQuadInit` |
| Section 3.3 Steady & Unsteady Kinks (Tables 5–6) | `steadyKinkInit`, `hopfLaxVal_steadyKinkInit`, `isEvolutiveHJSolutionOn_steadyKinkInit`, `isLocalContractionAt_steadyKinkOp`, `steadyKink_multiInit_completeness`, `unsteadyKinkInit`, `hopfLaxVal_unsteadyKinkInit`, `isEvolutiveHJSolutionOn_unsteadyKinkInit`, `isLocalContractionAt_unsteadyKinkOp`, `unsteadyKink_multiInit_completeness` |

## Formalization Notes

Below is the full documentation, compiling Lean counterexamples, and sharp repairs for:
1. **Theorem 2.2, Part 2** (`Papers.arxiv_2602_05124.counterexample_unrepaired_solution_error` vs
   `Papers.arxiv_2602_05124.abs_hopfLaxVal_sub_hopfLaxIterVal_le` and
   `Papers.arxiv_2602_05124.abs_hopfLaxVal_sub_hopfLaxIterVal_le_quad`).
2. **Theorem 2.4** (`Papers.arxiv_2602_05124.counterexample_unrepaired_probabilistic_completeness`
   and `Papers.arxiv_2602_05124.counterexample_finite_N_product_formula` vs
   `Papers.arxiv_2602_05124.probabilistic_completeness_of_mem_support`,
   `Papers.arxiv_2602_05124.probabilistic_completeness_withDensity_interior`, and
   `Papers.arxiv_2602_05124.probabilistic_completeness_forwardInvariant`).
3. **Section 3.1.2, Eq. (3.3)** (`Papers.arxiv_2602_05124.counterexample_lqr_noncommuting_minimizer`
   vs `Papers.arxiv_2602_05124.hopfLaxRealObj_lqr_strict_min`,
   `Papers.arxiv_2602_05124.lqr_minimizer_eq_of_commute`, and unconditional
   `Papers.arxiv_2602_05124.hopfLaxVal_lqr`).

Yesom Park and Stanley Osher, *Scalable Fixed-Point Framework for High-Dimensional Hamilton–Jacobi
Equations* (`main.tex`, `arXiv:2602.05124v1`).

Each entry below documents: (1) the exact source location in `arXiv:2602.05124v1`, (2) the
mathematical explanation of why the literal statement fails, (3) a compiling Lean 4 counterexample
satisfying all remaining original hypotheses, and (4) sharp repaired Lean 4 theorems alongside
valid special cases.

---

### 1. Theorem 2.2, Part 2 — Solution Value Error Bound

1. **Source location**: `main.tex` (`arXiv:2602.05124v1`), Theorem 2.2,
   Item 2 (lines 401–406) and proof Step 2 (lines 445–460).
2. **Mathematical explanation**: Under the assumptions of Theorem 2.1 (`H` strictly convex with
   `L_H`-Lipschitz gradient, `g` convex with `L_g`-Lipschitz gradient, `t > 0`, `L_F := t L_H L_g < 1`)
   together with `L_{H*}`-Lipschitz continuity of `H*` on the relevant domain, Item 2 claims
   \[
     |u(x, t) - u^{(k)}(x, t)| \le \frac{L_{H^\ast}/t + L_g}{1 - L_F}\,\|r^{(k)}\|.
   \]
   Lines 456–457 of the proof contain two distinct errors:
   - **Time-factor cancellation slip**: the proof simplifies
     \(t\,L_{H^\ast}\,\frac{\|y^{(k)} - y^\ast\|}{t}\) to \((L_{H^\ast}/t)\,\|y^{(k)} - y^\ast\|\)
     instead of \(L_{H^\ast}\,\|y^{(k)} - y^\ast\|\), which underestimates the Legendre term whenever
     \(t > 1\).
   - **Gradient-Lipschitz vs value-Lipschitz conflation**: the proof bounds
     \(|g(y^\ast) - g(y^{(k)})| \le L_g\,\|y^{(k)} - y^\ast\|\), whereas Theorem 2.1 assumes only
     that \(\nabla g\) (not \(g\) itself) is \(L_g\)-Lipschitz.
3. **Compiling Lean counterexample**:
   `Papers.arxiv_2602_05124.counterexample_unrepaired_solution_error`
   (`Papers/arxiv_2602_05124/ErrorComplexity.lean`), on `EuclideanSpace ℝ (Fin 1)` with
   `errataHamiltonian p = (1 / 2) * ‖p‖ ^ 2` (`L_H = 1`, `H*(q) = (1 / 2) * ‖q‖ ^ 2`),
   `errataInitCost y = 10 * y 0 + (1 / 40) * ‖y‖ ^ 2` (`L_g = 1 / 20`), `t = 10 > 0`
   (`L_F = 1 / 2 < 1`), Algorithm 2.1's initialization `x = y₀ = 0`, `k = 0`, and `H*`
   `10`-Lipschitz on `Metric.closedBall 0 10` (containing both `t⁻¹ • (x - y*) = (20 / 3) • e₀` and
   `t⁻¹ • (x - y₀) = 0`), where the literal RHS equals `210` while
   `|u(0, 10) - u^{(0)}(0, 10)| = 1000 / 3 > 210`.
   *(Note: Item 1 and Item 3 of Theorem 2.2 require **no** repair — in particular, Item 3's
   factor-free bound `‖∇_x u(x, t) - ∇g(y^{(k)})‖ ≤ L_g ‖r^{(k)}‖` holds unconditionally via
   Baillon–Haddad cocoercivity of `∇g` and monotonicity of `∇H`, proved in
   `Papers.arxiv_2602_05124.norm_gradient_hopfLaxVal_sub_hopfLaxIterGrad_le` with constant tightness
   proved in `Papers.arxiv_2602_05124.sharpness_gradient_error_constant`.)*
4. **Sharp repaired theorems** (`Papers/arxiv_2602_05124/ErrorComplexity.lean`):
   - **Sharp Repair A (value-Lipschitz `g`)**:
     `Papers.arxiv_2602_05124.abs_hopfLaxVal_sub_hopfLaxRealObj_le`,
     `Papers.arxiv_2602_05124.abs_hopfLaxVal_sub_hopfLaxIterVal_le`, and
     `Papers.arxiv_2602_05124.abs_hopfLaxVal_sub_hopfLaxIterVal_le_of_lipschitzOnWith` prove
     \[
       |u(x, t) - u^{(k)}(x, t)| \le \frac{L_{H^\ast} + M_g}{1 - L_F}\,\|r^{(k)}\|
     \]
     whenever `g` has pairwise / local Lipschitz modulus `M_g` between `y*` and `y^{(k)}`.
   - **Sharp Repair B (pure Theorem 2.1 `C^{1,1}` hypotheses, zero extra assumption on `g`)**:
     `Papers.arxiv_2602_05124.abs_hopfLaxVal_sub_hopfLaxIterVal_le_quad` and
     `Papers.arxiv_2602_05124.abs_hopfLaxVal_sub_hopfLaxIterVal_le_quad_max` prove
     \[
       |u(x, t) - u^{(k)}(x, t)|
         \le \frac{L_{H^\ast} + \|\nabla g(y^\ast)\|}{1 - L_F}\,\|r^{(k)}\|
           + \frac{L_g}{2\,(1 - L_F)^2}\,\|r^{(k)}\|^2.
     \]

---

### 2. Theorem 2.4 — Probabilistic Completeness of Multi-Initialization

1. **Source location**: `main.tex` (`arXiv:2602.05124v1`), Theorem 2.4
   (lines 704–737) and proof (lines 739–773, specifically lines 745–746, 754, and 764–767).
2. **Mathematical explanation**: Theorem 2.4 fails as literally stated for two structural reasons,
   and its proof contains an additional finite-sample independence error:
   - **Support coverage gap**: a sampling law `ρ` absolutely continuous with respect to Lebesgue
     measure and supported on some compact `Ω` with `μ(Ω) > 0` can be supported entirely outside a
     local basin `B_i` (`B_i ∩ Ω = ∅`), giving `p_i = 0` rather than `p_i > 0` (lines 745–746).
   - **Lack of forward invariance of open local contraction sets**: even when `Ω ⊆ B_1` and
     `p_1 = 1`, an arbitrary open set `B_1 ∋ y_1*` on which `G` is `κ_1`-Lipschitz (`κ_1 < 1`) need
     not satisfy `G(B_1) ⊆ B_1` (for instance, an asymmetric open interval `(-1, 10)` around `0`
     under `G(y) = -y/2` on `[-1, ∞)` maps `8 ↦ -4 ∉ (-1, 10)`), so trajectories starting in
     `Ω ⊆ B_1` can escape `B_1` in one step and diverge or oscillate forever (contrary to
     lines 719 and 764–767; by contrast, open metric balls `ball(y_i*, r) ⊆ B_i` centered at
     `y_i*` *are* forward-invariant).
   - **Negative dependence across disjoint basins**: line 754 writes the joint finite-`N` coverage
     probability as the product `∏_{i=1}^M (1 - (1 - p_i)^N)`, which is false for `M ≥ 2` disjoint
     basins under a shared sample of size `N` (e.g., for `N = 1 < M`, the true probability is `0`
     while the product is `∏_i p_i > 0`); `lim_{N → ∞} ℙ_N = 1` holds instead by the union bound
     `1 - ∑_{i=1}^M (1 - p_i)^N ≤ ℙ_N ≤ 1`.
3. **Compiling Lean counterexamples**:
   - `Papers.arxiv_2602_05124.counterexample_unrepaired_probabilistic_completeness`
     (`Papers/arxiv_2602_05124/MultiInit.lean`), constructing a continuous piecewise-affine map
     `counterexampleG` on `EuclideanSpace ℝ (Fin 1)` with unique global fixed point `0`, open
     `(1 / 2)`-contraction neighborhood `counterexampleBasin = (-1, 10)` of positive Lebesgue volume,
     and uniform probability measure `counterexampleSampleMeasure` (`≪ volume`) supported on the
     compact set `counterexampleOmega = [8, 9] ⊆ counterexampleBasin` (`volume = 1`), for which every
     even iterate stays in `[8, ∞)` and the event that *any* i.i.d. initialization converges to `0`
     has measure `0` both for every finite `N` and over `ℕ`.
   - `Papers.arxiv_2602_05124.counterexample_finite_N_product_formula`
     (`Papers/arxiv_2602_05124/MultiInit.lean`), refuting line 754's product identity at `M = 2`,
     `N = 1` on `[-1, 1] ⊆ EuclideanSpace ℝ (Fin 1)` with disjoint open intervals `(-1, 0)` and
     `(0, 1)` of mass `1 / 2` each (`ℙ_1 = 0 ≠ 1 / 4 = ∏_i (1 - (1 - p_i)^1)`).
4. **Sharp repaired theorems** (`Papers/arxiv_2602_05124/MultiInit.lean`):
   - `Papers.arxiv_2602_05124.IsLocalContractionAt.exists_ball_mapsTo_and_tendsto`: extracts a
     forward-invariant metric ball `Metric.ball (yStar i) r ⊆ B i` with linear convergence.
   - `Papers.arxiv_2602_05124.probabilistic_completeness_of_mem_support`: proves both
     `ℙ_N → 1` (via the union bound on `Measure.infinitePi`) and almost-sure infinite-sample
     completeness on any Borel metric space whenever `yStar i ∈ μ.support`.
   - `Papers.arxiv_2602_05124.probabilistic_completeness_withDensity_interior`: repairs the
     Lebesgue-density statement on `EuclideanSpace ℝ (Fin d)` under `yStar i ∈ interior Ω` and
     `0 < ρ` a.e. on `Ω`.
   - `Papers.arxiv_2602_05124.probabilistic_completeness_forwardInvariant`: proves completeness
     under `IsForwardInvariantContractionOn` when `B i ⊆ Ω` is measurable with `0 < volume (B i)`.
   - `Papers.arxiv_2602_05124.probabilistic_completeness_uniformHypercube` and
     `Papers.arxiv_2602_05124.ae_tendsto_energy_multiInitSelect_withDensity_interior`:
     specialize to uniform sampling on `[-α, α]^d` (instantiated on the Section 3.3 steady and
     unsteady kink PDE benchmarks in `KinkBenchmarks.lean`) and end-to-end optimal energy recovery.

---

### 3. Section 3.1.2, Eq. (3.3) — Non-Commuting SPD LQR Minimizer Formula

1. **Source location**: `main.tex` (`arXiv:2602.05124v1`),
   Section 3.1.2, equation (3.3) on line 862 (following Eq. (3.2), lines 850–874).
2. **Mathematical explanation**: For symmetric positive definite matrices `Q, R ∈ ℝ^{d × d}` with
   Hamiltonian `H(p) = (1 / 2) pᵀ R⁻¹ p` and initial cost `g(y) = (1 / 2) yᵀ Q y`, one has
   `∇H(p) = R⁻¹ p` and `∇g(y) = Q y`. Hence the column-vector fixed-point / optimality equation
   `y = x - t ∇H(∇g(y)) = x - t R⁻¹ Q y` solves uniquely to
   \[
     y^\ast = (I + t R^{-1} Q)^{-1} x,
   \]
   not `(I + t Q R⁻¹)⁻¹ x` as written on line 862 (where the row-vector matrix `(R⁻¹ Q)ᵀ = Q R⁻¹`
   from line 868's row-vector iteration `y^{(k+1)} = x - t y^{(k)} (R^{-1} Q)ᵀ` was left untransposed).
   When `Q` and `R` do not commute, `(I + t Q R⁻¹)⁻¹ x ≠ (I + t R⁻¹ Q)⁻¹ x` for generic `x ≠ 0`.
   By contrast, line 863's value formula `u(x, t) = (1 / 2) xᵀ (I + t Q R⁻¹)⁻¹ Q x` **is** exact
   even without commutativity because `(I + t Q R⁻¹)⁻¹ Q = (Q⁻¹ + t R⁻¹)⁻¹ = Q (I + t R⁻¹ Q)⁻¹`.
3. **Compiling Lean counterexample**:
   `Papers.arxiv_2602_05124.counterexample_lqr_noncommuting_minimizer`
   (`Papers/arxiv_2602_05124/SmoothBenchmarks.lean`), exhibiting `2 × 2` SPD matrices `Q` and `R` at
   `t = 1` and `x = e₀` such that `(1 + Q * R⁻¹)⁻¹ x ≠ (1 + R⁻¹ * Q)⁻¹ x` and `(1 + Q * R⁻¹)⁻¹ x`
   does not minimize `hopfLaxRealObj (lqrHamiltonian R) (lqrInitCost Q) 1 x`.
4. **Sharp repaired theorems** (`Papers/arxiv_2602_05124/SmoothBenchmarks.lean`):
   - `Papers.arxiv_2602_05124.hopfLaxRealObj_lqr_strict_min` and
     `Papers.arxiv_2602_05124.lqr_bolza_minimizer`: prove `y* = (I + t • (R⁻¹ * Q))⁻¹ x` is the
     unique strict global minimizer of both the Hopf–Lax and Bolza LQR problems for all SPD `Q, R`
     and `0 < t`.
   - `Papers.arxiv_2602_05124.lqr_minimizer_eq_of_commute`: proves `(1 + t • (R⁻¹ * Q))⁻¹ x`
     equals `(1 + t • (Q * R⁻¹))⁻¹ x` whenever `Commute Q R`.
   - `Papers.arxiv_2602_05124.hopfLaxVal_lqr`: proves unconditionally (without `Commute Q R`)
     that `u(x, t) = (1 / 2) * ⟪x, Matrix.toEuclideanLin ((1 + t • (Q * R⁻¹))⁻¹ * Q) x⟫_ℝ`.

---

### Minor Notational & Typographical Clarifications

- **Theorem 2.3** (`main.tex`, lines 497–502 vs 530–538): the theorem
  prose writes "the number of iterations required to achieve a residual norm `‖r^{(k)}‖ ≤ ε`
  satisfies `k ≥ log((1 + L_F) ‖y^{(0)} - y*‖ / ε) / (-log L_F)`", whereas the proof (lines 530–538:
  "To achieve `‖r^{(k)}‖ ≤ ε`, it suffices that …") establishes **sufficiency** of that iteration
  budget (and `O(log(1/ε))` upper complexity), formalized with explicit guards against `L_F = 0` and
  `y₀ = y*` in `Papers.arxiv_2602_05124.norm_picardHopfLaxResidual_le_of_log_div_le`,
  `Papers.arxiv_2602_05124.norm_picardHopfLaxResidual_le_of_picardIterationBound_le`,
  `Papers.arxiv_2602_05124.isBigO_picardIterationBound`, and
  `Papers.arxiv_2602_05124.isTheta_picardIterationBound` (with exact tightness witness
  `Papers.arxiv_2602_05124.sharpness_iteration_complexity_bound`).
- **Section 3.2.2, Figure 2** (`main.tex`, line 1015 vs line 1025): the display definition
  on line 1015 specifies `g(x) = x^2 \log(2 + |x|)` (formalized as
  `Papers.arxiv_2602_05124.logQuadInit` in `KinkBenchmarks.lean`), whereas the Figure 2 caption on
  line 1025 and the plotted initial curve (`Figures/fixed_pt_log.png`, where `u(±1, 0) = log 2 ≈ 0.693`)
  use `g(x) = x^2 \log(1 + |x|)` (formalized alongside `logQuadInit` as
  `Papers.arxiv_2602_05124.logOneQuadInit` in `KinkBenchmarks.lean`).

## Verification

- **Axioms**: Standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), `0` `sorry`, `0`
  custom or megatheorem axioms.
- **Targets**: `lake build`,
  `lake exe runLinter --no-build`,
  `lake env .lake/build/bin/module-system Papers.arxiv_2602_05124`.
