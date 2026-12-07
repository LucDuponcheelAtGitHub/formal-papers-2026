# Formalization of arXiv:2605.09717v1

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Gilles Germain, *The general regularisation scheme applied to conditional density estimation* (`arXiv:2605.09717v1`, `paper_CDE.tex`).

All definitions, propositions, lemmas, theorems, models, and counterexamples in this formalization are verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms.

## Formalization Notes

All references below are to the compiled text of Gilles Germain, *The general regularisation scheme applied to conditional density estimation* (`arXiv:2605.09717v1`, `paper_CDE.tex`). Each item is accompanied by a compiling formalization counterexample on a genuine reproducing kernel Hilbert space (`RKHS.OfKernel`) in `Papers/arxiv_2605_09717/Errata.lean` (all inside `namespace Papers.arxiv_2605_09717`, proved under standard Lean axioms).

### 1. Fréchet gradient of `𝔻(f, f_*)` (`paper_CDE.tex`, lines 271 & 286)

- **Compiled text**: Line 265 defines `𝔻(f, f_*) := ‖f - f_*‖_Z`. Line 271 states that the Fréchet gradient of `f ↦ 𝔻(f, f_*)` in `L²(Z)` is `2(f - f_*)`, and line 286 states that the Fréchet gradient of `f ↦ 𝔻(f, f_*)` in `H` is `ℒ f - ℒ f_*`.
- **Note**: As written, `f ↦ ‖f - f_*‖_Z` is not Fréchet differentiable at `f_*` (in `L²(Z)` or `H`), and away from `f_*` its derivative is the unit-norm linear functional `v ↦ ⟨(f - f_*) / ‖f - f_*‖_Z, v⟩` rather than `2(f - f_*)` or `ℒ f - ℒ f_*`. Those expressions are instead the Fréchet gradients of the *squared* discrepancy `f ↦ 𝔻(f, f_*)² = ‖f - f_*‖_Z²` (namely `2(I_k f - f_*)` in `L²(Z)` and `2(ℒ_H f - ℒ f_*)` in `H`, matching the factor `2` in `∇F(f) = 2(ℒ f - b)` on line 557).
- **Counterexample and formalization**: `erratum_frechet_grad_discrepancyZ` (`Errata.lean`) constructs a one-point RKHS (`κ = 1`, `μZ = δ₀`, `f_* = 0`), proving non-differentiability of `f ↦ discrepancyZ I_k 0 f` at `0` in `H`, non-differentiability of `x ↦ ‖x - 0‖` at `0` in `L²(μZ)`, and strict disagreement of the derivatives at `f = 2 • e₀` (`‖M‖ = 1 ≠ 4` in `L²(μZ)`, and `innerSL ℝ e₀ e₀ = 1 ≠ 2` in `H`). `Framework.lean` proves `hasFDerivAt_discrepancy_sq` for `discrepancyZ I_k fStarL2 f ^ 2` with derivative `innerSL ℝ (2 • (I_k† (I_k f) - I_k† fStarL2))`.

### 2. Squared Assumption `(A4)` constant (`paper_CDE.tex`, lines 352, 367, 404, 783)

- **Compiled text**: Assumption `(A4)` (line 255) requires the Hilbert-space norm bound `‖T₂ k(·, v)‖_H ≤ C` for all `v ∈ V`. Section 2.1.1 (line 352), Section 2.1.2 (line 367), Section 2.1.4 (line 404), and Section 3 (line 783) report `C = κ² ‖q_Z‖_∞²`, `C = κ²`, `C = κ² B²`, and `C = κ² ‖q_U‖_∞²` respectively.
- **Note**: Line 350 computes the *squared* norm `‖T₂ k(·, x)‖_H² = q_Z(x)² k(x, x) ≤ κ² ‖q_Z‖_∞²`. Taking square roots gives the true norm bounds `κ ‖q_Z‖_∞`, `κ`, `κ B`, and `κ ‖q_U‖_∞`; when `κ < 1`, squaring underestimates the norm.
- **Counterexample and formalization**: `erratum_A4_squared_constant` (`Errata.lean`) uses the one-point RKHS with `κ = 1 / 2` (`k(0, 0) = 1 / 4`), `q_Z = 1`, and `B = 1`, giving `‖e₀‖ = 1 / 2 > 1 / 4 = κ²`. The sharp bounds `κ * MZ`, `κ`, `κ * B`, and `κ * MU` are proved in `densityEstimation_A4_norm_le`, `densityRatioEstimation_A4_norm_le`, `regression_A4_norm_le` (`Examples.lean`), and `cde_A4_norm_le` (`ConditionalDensity.lean`).

### 3. Factor-of-2 omission in Tikhonov representer formula Eq. (12) (`paper_CDE.tex`, lines 531–536 and Appendix B lines 1327–1335)

- **Compiled text**: Section 2.2.1 seeks the minimizer of `D̂(f) + λ ‖f‖_H²` over `H` (`\hat{f}_λ = (L̂ + λ I)⁻¹ b̂`) and asserts Eq. (9) with `f₀ = 0`, `β = 2 / (n λ)`, and `α = -(4 / λ)(2 K + n_z λ I_{n_z})⁻¹ B̂`.
- **Note**: In Appendix B (line 1328), the penalty term `λ ‖f‖_H²` differentiates to `2 λ (α, β)` rather than `λ (α, β)` (an extra factor of `1 / 2` relative to the objective of Theorem A.2 in Sriperumbudur et al.). As a result, the stated `(α, β)` solves `(L̂ + (λ / 2) I) f = b̂` and fails to minimize `D̂(f) + λ ‖f‖_H²`.
- **Counterexample and formalization**: `erratum_tikhonov_eq_alpha` (`Errata.lean`) exhibits a one-point RKHS (`κ = 1`, `n_z = n = 1`, `λ = 1`) where the paper's formula gives `f_paper = (2 / 3) • e₀` with `D̂(f_paper) + ‖f_paper‖² = -4 / 9 > -1 / 2 = D̂(f_true) + ‖f_true‖²` (`f_true = (1 / 2) • e₀`), and satisfies `(L̂ + (1 / 2) I) f_paper = b̂`. `grsEstimator_tikhonov_eq_grsAnsatz` (`Regularisation.lean`) proves the repaired coefficients `β = (nV * λ)⁻¹` and `α = -λ⁻¹ • (K + (nZ * λ) I)⁻¹ B̂`.

### 4. Landweber step-size lower bound and qualification constants (`paper_CDE.tex`, lines 555–556)

- **Compiled text**: Section 2.2.2 assumes `(δ_i)_{i ∈ ℕ} ⊂ [0, 1 / κ²]` and states that `g_t` (with `t = ⌊1 / λ⌋`) has `B = 1 / κ²`, `D = γ = 1`, `γ_ν = 1` for `ν ∈ [0, 1]`, and `γ_ν = ν^ν` for `ν > 1`.
- **Note**: Two conditions are missing:
  1. Allowing `δ_i = 0` yields `g_t ≡ 0`, which has zero qualification (no `γ_ν > 0` works even for `ν = 1`).
  2. Even with uniformly positive step sizes `δ_i = δ ∈ (0, 1 / κ²]`, the qualification inequality `|1 - σ g_{⌊1/λ⌋}(σ)| σ^ν ≤ γ_ν λ^ν` depends on `δ_min = inf_i δ_i` (via `(ν / (e δ_min))^ν`) and `κ²` (when `t = ⌊1 / λ⌋ = 0`, i.e., `λ > 1`), rather than holding with `γ_ν = ν^ν` independently of `δ_min` (where Yao et al. absorbed `δ` into `λ = (δ t)⁻¹`).
- **Counterexample and formalization**: `erratum_landweber_qualification_constants` (`Errata.lean`) proves both failures (`δ₀ = 0` has no qualification constant at `ν = 1`, and `δ₁ = 1 / 100` violates `γ₂ = 2² = 4` at `λ = 1 / 10`, `σ = 1`). `hasQualification_landweber` (`Regularisation.lean`) proves infinite qualification under `0 < δ_min ≤ δ_i ≤ κ⁻²` with constant `max ((κ²)^ν) ((2 ν / (e δ_min))^ν)`.

### 5. Mixed empirical/population Landweber bias decay (`paper_CDE.tex`, line 568)

- **Compiled text**: Line 566–568 states that if `f₀ = ℒ^ν u` for `ν > 0` and `u ∈ L²(Z)`, then `‖(I - L̂ g_t(L̂)) f₀‖_Z ≤ ‖u‖_Z γ_ν t^{-ν}` for all `t ∈ ℕ`.
- **Note**: Pairing the *empirical* filter `I - L̂ g_t(L̂)` with a *population* source element `f₀ = ℒ^ν u` cannot hold uniformly without an `L̂ - ℒ` perturbation error term (since `f₀` can lie in `ker L̂` while `ℒ u ≠ 0`, making `(I - L̂ g_t(L̂)) f₀ = f₀` constant in `t`), and `t^{-ν}` also fails at `t = 0`.
- **Counterexample and formalization**: `erratum_landweber_mixed_bias_line_568` (`Errata.lean`) uses a two-point Kronecker RKHS (`κ = 1`, uniform measure, `δ ≡ 1`, `u = e₀`, `f₀ = ℒ_H u = ℒ_H¹ u`, `I_k f₀ = ℒ_{L²}¹ (I_k u)`) and sample `zSample = ![1]`, where `L̂ f₀ = 0` gives `‖I_k((I - L̂ g_t(L̂)) f₀)‖ = (2 √2)⁻¹` for all `t : ℕ`, violating `‖I_k u‖ · 1 · t⁻¹` at `t = 0` and for all `t ≥ 3`. `norm_one_sub_landweber_empiricalCovOp_apply_rpow_le` and `norm_one_sub_landweber_integralOpL2_apply_rpow_le` (`Regularisation.lean`) prove the corresponding unmixed bounds for `t > 0`.

### 6. Sign and factor-of-2 mismatch in Landweber `(α^{(t)}, β^{(t)})` recurrence (`paper_CDE.tex`, lines 570–575)

- **Compiled text**: To represent the Landweber iterate `f̂_t = (I - L̂ g_t(L̂)) f₀ + g_t(L̂) b̂` in the ansatz Eq. (9), lines 570–575 write `β^{(t)} = -(2 / n) ∑_{i=0}^{t-1} δ_i` and `α^{(t+1)} = α^{(t)} - (2 δ_t / n_z) [F₀ + K α^{(t)} + n B̂ β^{(t)}]`.
- **Note**: Here `f̂_t` steps by `-δ_t (L̂ f̂_t - b̂)` (using half the gradient `L̂ f - b̂` of `D̂ / 2`), whereas the coefficient recurrence introduces an extra factor of `2` and the opposite sign in `β^{(t)}`. At `t = 1` with `f₀ = 0`, `f̂_1 = δ₀ b̂`, whereas the stated formulas give `β^{(1)} = -2 δ₀ / n`, `α^{(1)} = 0`, and ansatz `(-2 δ₀) b̂`.
- **Counterexample and formalization**: `erratum_landweber_beta_sign_lines_570_575` (`Errata.lean`) exhibits a one-point RKHS (`κ = 1`, `n_z = n = 1`, `δ ≡ 1`, `f₀ = 0`) where `landweberIterate ... 1 = e₀ ≠ (-2) • e₀` and `landweberIterate ... 2 = e₀ ≠ 0` under the paper's formulas. `landweberIterate_eq_grsAnsatz` (`Regularisation.lean`) proves the exact identity with `landweberBeta nV δ t = nV⁻¹ ∑_{i=0}^{t-1} δ_i` and `α^{(t+1)} = α^{(t)} - (δ_t / nZ) • (F₀ + K α^{(t)} + nV β^{(t)} B̂)`.

### 7. Strict suprema in Definition 2.1 (`paper_CDE.tex`, lines 459, 526, 555–556)

- **Compiled text**: Definition 2.1 (line 459) calls a family `g_λ : [0, κ²] → ℝ` (`λ ∈ (0, κ²)`) a regulariser if there exist `B, D, γ > 0` such that `sup_{0 < σ ≤ κ²} |σ g_λ(σ)| < D`, `sup_{0 < σ ≤ κ²} |g_λ(σ)| < B / λ`, and `sup_{0 < σ ≤ κ²} |1 - σ g_λ(σ)| < γ` for all `0 < λ ≤ κ²`. Section 2.2.1 (line 526) then gives `B = D = γ = 1` for Tikhonov `g_λ(σ) = (σ + λ)⁻¹`, and Section 2.2.2 (lines 555–556) gives `B = 1 / κ²`, `D = γ = 1` for Landweber with `(δ_i) ⊂ [0, 1 / κ²]`.
- **Note**: With strict `<` on the suprema, neither Tikhonov (`B = D = γ = 1`) nor Landweber (`B = κ⁻², D = γ = 1`) satisfies Definition 2.1:
  1. For Tikhonov and any `κ > 0`, `λ ∈ (0, κ²]`, `sup_{0 < σ ≤ κ²} |1 - σ / (σ + λ)| = 1` (approached as `σ → 0⁺`) and `sup_{0 < σ ≤ κ²} |1 / (σ + λ)| = 1 / λ`, violating `< 1` and `< 1 / λ`.
  2. For Landweber with `κ ≥ 1` and `δ_i = κ⁻²`, at `λ = 1` (`t = 1`) the endpoint `σ = κ²` yields `|σ g_1(σ)| = 1` (violating `< D = 1`), and whenever `κ > 1` and `λ ∈ (1, κ²)` (`t = ⌊1/λ⌋ = 0`), `g_t ≡ 0` yields `|1 - σ g_t(σ)| = 1` on `(0, κ²]` (violating `< γ = 1`).
  Moreover, compact operators `A ≥ 0` may have eigenvalue `σ = 0`, requiring non-strict bounds `≤ D`, `≤ B / λ`, `≤ γ` over `[0, κ²]`.
- **Counterexample and formalization**: `erratum_def21_strict_inequalities` (`Errata.lean`) proves that Tikhonov (`κ = 1, B = D = γ = 1`, `λ = 1 / 2`) satisfies `IsRegulariser` with non-strict bounds while attaining `sSup = 1` and `sSup = 1 / (1 / 2)` on `(0, 1]`, and that Landweber (`κ = 2, δ ≡ 1 / 4`, realized on `OnePtRKHS 2` where `‖L̂‖ = 4 = κ²`) satisfies `IsRegulariser` while violating `< D` at `λ = 1, σ = 4` and `< γ` everywhere on `(0, 4]` at `λ = 2`. `IsRegulariser` (`Regularisation.lean`) formalizes the standard non-strict bounds `≤ D`, `≤ B / λ`, `≤ γ` for `λ ∈ (0, κ²]` and `σ ∈ [0, κ²]`.

## Source & Attribution

- **Title**: *The general regularisation scheme applied to conditional density estimation*
- **Author(s)**: Gilles Germain
- **Copyright**: Copyright © 2026 Gilles Germain (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.09717 (`arXiv:2605.09717v1`); arXiv math.ST (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Notes

- **Formalized mathematical content**: All compiled mathematical definitions, structural identities, examples, regulariser properties, concentration inequalities, convergence-rate theorems, conditional density estimation results, synthetic probability models, and variance comparisons in `paper_CDE.tex` (lines 1–1534 up to `\end{document}`) are formalized under standard Lean axioms in `Papers/arxiv_2605_09717.lean` and its nine submodules, backed by reusable reproducing kernel Hilbert space, functional calculus, operator perturbation, and Hilbert-space concentration modules in `PaperLib`.
- **Amended statement discrepancies**: Seven compiled formula/bound discrepancies identified during formalization (regarding the Fréchet gradient of `𝔻`, squared `(A4)` constants, literal strict suprema `<` in Definition 2.1, a factor of `2` in Tikhonov representer coefficients Eq. (12), Landweber step-size positivity and qualification constants, mixed empirical/population Landweber bias decay, and the Landweber `(α^{(t)}, β^{(t)})` recurrence) are accompanied by explicit RKHS counterexamples in `Papers/arxiv_2605_09717/Errata.lean` and documented with their amended statements in `## Formalization Notes`. In particular, `IsRegulariser` uses non-strict inequalities `≤ D`, `≤ B / λ`, `≤ γ` on `σ ∈ [0, κ²]` (verified in `erratum_def21_strict_inequalities` and matching `B = D = γ = 1` for Tikhonov and `B = κ⁻², D = γ = 1` for Landweber).
- **Non-theorem empirical & quoted external items**: Numerical simulation tables and real-data benchmark evaluations (`Section 3.3` Tables 1–4, `Appendix A.2` Table 5), heuristic parameter-selection rules (median heuristics), and external literature results quoted for context without proof in the paper (Corollary 5.1 of Lu & Pereverzyev on effective-dimension rates in Remark 2.5, Hyndman's `n^{-2/3}` rate for Nadaraya–Watson in Section 3.2, and Mathé & Pereverzev's existence of source index functions in Section 2.3) are not claimed as proved theorems of this paper. The underlying mathematical definitions (`IsIndexFunction`, `IsOperatorMonotoneOn`, `effectiveDimension`, product/Gaussian kernels, CDO/KMD/NW estimators, and all synthetic generative distributions) are formalized.

## Module Map

| Module | Paper Section(s) | Key Formalized Contents |
|:--- |:--- |:--- |
| `Papers.arxiv_2605_09717` | Umbrella | Re-exports all nine modules under `namespace Papers.arxiv_2605_09717`. |
| `Papers.arxiv_2605_09717.Framework` | Sec. 2.1 | Setting `(S2)` product-grid flattening Eq. (1), `discrepancyZ`/`discrepancyK`, objectives Eqs. (10)–(11), `popRHS`/`empRHS`, `popRHS = I_k† f_*`, Fréchet derivatives, existence/uniqueness of `f_H`, `L²` square-root reduction. |
| `Papers.arxiv_2605_09717.Examples` | Sec. 2.1.1–2.1.4 | `(A1)`, `(A3)`, and repaired `(A4)` bounds for density estimation, density ratio estimation, score estimation (Stein/Fisher integration by parts), and bounded regression (`(A1)` via conditional expectation and `(A3)` for all `f ∈ L²(X)`). |
| `Papers.arxiv_2605_09717.Regularisation` | Sec. 2.2.1–2.2.2, App. B | `IsRegulariser`, `HasQualification`, qualification interpolation, `grsEstimator`/`grsAnsatz`, Tikhonov filter (exact qualification `= 1`, variational optimality, repaired Eq. (12)), Landweber iteration (infinite qualification, operator and repaired coefficient recurrences, bias decay). |
| `Papers.arxiv_2605_09717.LineSearch` | Sec. 2.2.3, App. B | Exact line search step sizes `δ^{(1)}` and `δ^{(2)}` (Eq. (13)), quadratic optimality, ordering Eq. (14), and infinite-dimensional Kronecker RKHS unboundedness witness. |
| `Papers.arxiv_2605_09717.Concentration` | Sec. 2.3, App. B | `IsIndexFunction`, `IsOperatorMonotoneOn`, `HasHolderSourceCond`, `effectiveDimension` (`𝒩(λ)`), compactness/norm equality `‖L_H‖ = ‖L_{L2}‖ ≤ κ²`, and concentration Lemmas 2.2–2.3 under `(S1)` and `(S2)`. |
| `Papers.arxiv_2605_09717.Asymptotics` | Sec. 2.3, App. B | Theorem 2.4 deterministic and high-probability convergence rates in `H` and `L²(Z)` under `(S1)` and `(S2)`, `1 ≤ κ` corollaries, Remark 2.5 equal-sample `m = n` rates, and infinite-dimensional joint witness. |
| `Papers.arxiv_2605_09717.KernelEstimators` | Sec. 3.1–3.3 | Product-kernel Kronecker/matrix factorizations (`K v = K_X F K_U`, `L = L_X ∘ L_U`), CDO weights and positive definiteness, KMD and Gaussian approximate-identity `h_Y → 0⁺` limit, Nadaraya–Watson and ReLU normalization, Gaussian circle mixture, CIR, `AR(d)` / `AR(1)` stationary law, and Beta models. |
| `Papers.arxiv_2605_09717.ConditionalDensity` | Sec. 3, App. A.1 | CDE change-of-measure identity, `(A3)`/`(A4)` via `cdeOp` and `cdeKerTarget`, CDE GRS convergence rates, non-degenerate `Fin 2 × Fin 2` joint witness, and Appendix A.1 `θ₁` vs `θ₂` unbiasedness, variance decomposition, and Jensen/asymptotic comparison. |
| `Papers.arxiv_2605_09717.Errata` | Cross-section | Seven explicit RKHS and filter counterexamples proving the exact scope of each discrepancy listed in `## Formalization Notes`. |

Supporting paper-independent library modules added in `PaperLib`:
* `PaperLib.Analysis.InnerProductSpace.CompactCalculus` (bounded spectral functional calculus `compactFunCalc` and Landweber filter polynomials)
* `PaperLib.Analysis.InnerProductSpace.PowerPerturbation` (operator Hölder/Lipschitz fractional-power perturbation bounds via Balakrishnan–Löwner integrals)
* `PaperLib.Analysis.PositiveDefinite.IntegralOperator` (scalar RKHS `L²`-inclusion, `integralOpH`/`integralOpL2`, Hilbert–Schmidt column representation, and compactness)
* `PaperLib.Probability.Concentration.HilbertBernstein` (logarithmic Caponnetto–De Vito Hilbert Bernstein and two-sample product-grid U-statistic concentration)
