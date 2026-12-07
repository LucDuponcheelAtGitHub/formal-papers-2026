# Formalization of *A Relaxed Gradient Step Denoiser for Splitting Methods in Poisson Inverse Problems* (`arXiv:2607.26864v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of
Alessandro Benfenati, *A Relaxed Gradient Step Denoiser for Splitting Methods in Poisson Inverse
Problems* (`arXiv:2607.26864v2`).

## Formalization Notes

All references below are to the compiled manuscript `ARXIV.tex` (`arXiv:2607.26864v2`). Compiling
counterexamples on genuine Euclidean carriers satisfying every standing assumption of the paper
(`IsBlurMatrix H`, `0 < b`, `g ∈ nonnegOrthant m`, `0 < γ`, `0 < α`, `α * L ≤ 1`, and globally
convex `L`-smooth potential `ψ_ϑ`) are formalized in `Papers/arxiv_2607_26864/Errata.lean`.

### 1. Omitted Background Shift `+ b` in the `w₁^{k+1}` and `λ^{k+1}` Updates (Algorithms 1–3)

- **Source location (`arXiv:2607.26864v2`)**: Section 2.1, Algorithm 1 (`PIDSPLIT+`) and
  Algorithm 2 (`PnPSplit⁺`); Section 2.2, Algorithm 3 (`GSDSplit⁺`).
- **Note**: In Section 2.1, the linear constraint `M x = w` with `M = (Hᵀ, I_d, I_d)ᵀ` and
  `w = (w₁ᵀ - b, w₂ᵀ, w₃ᵀ)ᵀ` encodes `H x = w₁ - b`, i.e., `w₁ = H x + b`, and the `x`-subproblem
  update in Algorithms 1–3 uses `w₁^k - b - λ₁^k`. However, the `w₁^{k+1}` update in Algorithms 1–3
  writes `H x^{k+1} + λ₁^k` without the background term `+ b`, and the multiplier update
  `λ^{k+1} = λ^k + M x^{k+1} - w^{k+1}` omits the `- b` shift in the first block.
- **Counterexample (`Papers.arxiv_2607_26864.erratum_printed_step_not_fixedPt_at_b_pos`)**:
  For `m = n = 1`, `H = [[1]]`, `b = 1 > 0`, `g = (1)`, `γ = 1`, `α = 1`, and `ψ = 0`, the exact
  primal stationary triple `(x★, w★, λ★) = ((0), ((1), (0), (0)), 0)` satisfies `pnpPrimalZeroAt`
  and is a fixed point of the shifted update `gsdSplitPlusStep`, whereas the literally printed
  update `gsdSplitPlusPrintedStep` maps `(w★, λ★)` to `w₁^{1} = (-1 + √5) / 2 ≠ 1` and fails to
  preserve stationarity.
- **Formalized statement**: Retaining `+ b` in `w₁^{k+1} = prox_{γ KL(·, g)}(H x^{k+1} + b + λ₁^k)`
  and `λ^{k+1} = λ^k + (M x^{k+1} + (b · 1, 0, 0)) - w^{k+1}` (`pidsplitPlusStep`,
  `pnpSplitPlusStep`, `gsdSplitPlusStep`) restores exact equivalence with three-block ADMM on
  `∂KL(w₁' + b, g) × (γ⁻¹ • A)(w₂) × N_{ℝ_+^n}(w₃)`.

### 2. Step-Size Factor `γ⁻¹` on the Denoiser Monotone Operator When `γ ≠ 1` (Proposition 2.2 & Corollary 2.4)

- **Source location (`arXiv:2607.26864v2`)**: Section 2.1, Proposition 2.2 (citing
  `[benfenati2025plug, Prop. 2]`) and Section 2.2, Corollary 2.4.
- **Note**: In Algorithm 2 and Algorithm 3, the denoiser `D_ϑ` (respectively `D_{ϑ,α}`) is held
  fixed independently of the ADMM penalty parameter `γ`: `w₂^{k+1} = D_{ϑ,α}(x^{k+1} + λ₂^k)`. If
  `D_{ϑ,α} = J_{G_{ϑ,α}} = (I + G_{ϑ,α})⁻¹` is the unit-step resolvent of `G_{ϑ,α}`, then
  `D_{ϑ,α} = (I + γ (γ⁻¹ G_{ϑ,α}))⁻¹ = J_{γ (γ⁻¹ G_{ϑ,α})}`. Because the KL proximity step uses
  parameter `γ`, any steady-state limit `(x̃, ŵ, λ̂)` satisfies `λ̂₂ ∈ G_{ϑ,α}(x̃)` and
  `Hᵀ ∇KL(H x̃ + b, g) + γ⁻¹ λ̂₂ + u_N = 0` (`u_N ∈ N_{ℝ_+^n}(x̃)`), i.e.,
  `0 ∈ Hᵀ ∇KL(H x̃ + b, g) + γ⁻¹ G_{ϑ,α}(x̃) + N_{ℝ_+^n}(x̃)`, rather than the unscaled inclusion
  `0 ∈ Hᵀ ∇KL(H x̃ + b, g) + G_{ϑ,α}(x̃) + N_{ℝ_+^n}(x̃)` stated in Proposition 2.2 and
  Corollary 2.4 (which holds when `γ = 1` or when `G_{ϑ,α}` is defined as the `γ`-resolvent
  generator `γ⁻¹(D_{ϑ,α}⁻¹ - I)`).
- **Counterexample (`Papers.arxiv_2607_26864.erratum_unscaled_inclusion_fails_for_gamma_ne_one`)**:
  For `m = n = 1`, `H = [[1]]`, `b = 1 > 0`, `g = (3)`, `γ = 2`, `α = 1`, and convex `1`-smooth
  `ψ(x) = (1 / 4) ‖x‖²` (`G_{ϑ,1}(x) = {x}`), every `GSDSplit⁺` trajectory converges strongly to
  `x̃ = (1)`, which satisfies `0 ∈ Hᵀ ∇KL(H x̃ + b, g) + (1 / 2) G_{ϑ,1}(x̃) + N_{ℝ_+}(x̃)`
  (`(1 - 3/2) + (1/2) · 1 = 0`), whereas the unscaled inclusion evaluates to `1 / 2 ≠ 0`.
- **Formalized statement**: Proved with explicit `γ⁻¹` scaling in `pnpSplitPlus_convergence` and
  `gsdSplitPlus_convergence`, together with the unscaled `γ = 1` specializations
  `pnpSplitPlus_convergence_unit_gamma` and `gsdSplitPlus_convergence_unit_gamma`.

### 3. Nonemptiness of the Primal Stationary Zero Set (Proposition 2.2 & Corollary 2.4)

- **Source location (`arXiv:2607.26864v2`)**: Section 2.1, Proposition 2.2 and Section 2.2,
  Corollary 2.4.
- **Note**: Proposition 2.2 and Corollary 2.4 state that for every firmly nonexpansive denoiser
  `D_ϑ` (or every convex `L`-smooth potential `ψ_ϑ` with `0 < α ≤ 1 / L`) and every initialization,
  the iterates `{x^k}`, `{w^k}`, `{λ^k}` converge provided condition (i) or condition (ii)
  (Equation (6), which holds automatically since `Hᵀ H + 2 I ≻ 0`) is satisfied, without explicitly
  assuming that the composite monotone inclusion has a solution (nonempty zero set). When the
  denoiser has no fixed point compatible with the data fidelity and nonnegativity constraint, no
  stationary limit exists and the iterates can diverge.
- **Counterexample (`Papers.arxiv_2607_26864.erratum_divergent_when_zeroSet_empty`)**:
  For `m = n = 1`, `H = [[1]]`, `b = 1 > 0`, `g = (0) ∈ nonnegOrthant 1`, `γ = 1`, `α = 1`, and
  convex `1`-smooth `ψ(x) = -2 x` (`D_{ϑ,1}(x) = x + 2`, `G_{ϑ,1}(x) = {-2}`), every standing
  hypothesis and the quadratic uniqueness condition Equation (6) hold, yet the primal inclusion has
  empty zero set and the `GSDSplit⁺` primal sequence satisfies `x^{k+2} = (k + 2) / 3 → +∞`.
- **Formalized statement**: Explicitly assuming existence of at least one primal stationary point
  (`∃ xBar, pnpPrimalZeroAt H b g γ A xBar`) yields full strong convergence of `(x^k, w^k, λ^k)` in
  `pnpSplitPlus_convergence` and `gsdSplitPlus_convergence`.

## Source & Attribution

- **Title**: *A Relaxed Gradient Step Denoiser for Splitting Methods in Poisson Inverse Problems*
- **Author(s)**: Alessandro Benfenati
- **Copyright**: Copyright © 2026 Alessandro Benfenati (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.26864 (`arXiv:2607.26864v2`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized mathematical scope**: Covers all mathematical definitions, equations, lemmas,
  propositions, corollaries, remarks, and residual characterizations across Sections 1–4 of
  `arXiv:2607.26864v2` (the Poisson MAP model with generalized Kullback–Leibler fidelity, the
  three-block ADMM splitting `PIDSPLIT+`, `PnPSplit⁺` convergence via operator Douglas–Rachford
  splitting, the smoothed LeakyReLU activation and Input Convex Neural Network regularity bounds,
  the relaxed Gradient Step Denoiser `D_{ϑ,α} = Id - α ∇ψ_ϑ`, Baillon–Haddad firm
  nonexpansiveness for `0 < α ≤ 1 / L`, `GSDSplit⁺` strong convergence with vanishing primal and
  dual residuals, fixed-point / minimizer equivalences, and the sampled FNE margin `m_k(α)`).
- **Out of formal scope**: Empirical neural-network training experiments and PSNR/SSIM/runtime
  tables/figures on DIV2K and BSD500 image datasets (Section 3.2 and Section 4 benchmarks).
- **Statement discrepancies**: Three statement-level discrepancies in the splitting updates and
  convergence statements of `arXiv:2607.26864v2` are documented with compiling counterexamples on
  genuine Euclidean carriers and sharp amended theorems in `## Formalization Notes` and
  [`Errata.lean`](Papers/arxiv_2607_26864/Errata.lean).

## Paper-to-Module Mapping

All paper declarations live inside `namespace Papers.arxiv_2607_26864` and are re-exported by
[`Papers/arxiv_2607_26864.lean`](Papers/arxiv_2607_26864/).

| Paper section / item (`arXiv:2607.26864v2`) | Lean module | Key declarations (`Papers.arxiv_2607_26864.*`) |
|:--- |:--- |:--- |
| Sec. 1 & Sec. 2.1 (Equations (1)–(3), Algorithm 1) | [`PoissonKL.lean`](Papers/arxiv_2607_26864/PoissonKL.lean) | `IsBlurMatrix`, `nonnegOrthant`, `orthantProj`, `poissonKLScalar`, `poissonKL`, `poissonDataFidelity`, `hasGradientAt_poissonDataFidelity_of_pos`, `convexOn_poissonDataFidelity`, `not_exists_lipschitzOnWith_klGrad_Ioi`, `posDef_transpose_mul_self_add_two`, `pidsplitXUpdate`, `klProxScalar`, `klProxVec`, `klProxVec_eq_proximalOp`, `pidsplitPlusStep` |
| Sec. 2.1 (Definition 2.1, Algorithm 2, Proposition 2.2, Equation (6)) | [`PnPSplitting.lean`](Papers/arxiv_2607_26864/PnPSplitting.lean) | `isFirmlyNonexpansive_iff_norm_sq_le_inner`, `exists_isMaximalMonotone_resolvent_one_of_isFirmlyNonexpansive`, `pnpSplitPlusStep`, `IsPnPSplitPlusTrajectory`, `existsUnique_isMinOn_mineProp`, `pnpSplitPlus_convergence`, `pnpSplitPlus_convergence_of_unique_ls`, `pnpSplitPlus_convergence_unit_gamma` |
| Sec. 1, Sec. 2.2 & Sec. 4 (Equations (4)–(5) & (7), Lemma 2.3, Algorithm 3, Corollary 2.4, Remarks 1–2, `m_k(α)`) | [`RelaxedGSD.lean`](Papers/arxiv_2607_26864/RelaxedGSD.lean) | `gsdOp`, `relaxedGsdOp`, `relaxedGsdOp_eq_convexComb`, `sub_relaxedGsdOp`, `isFirmlyNonexpansive_relaxedGsdOp`, `isFirmlyNonexpansive_relaxedGsdOp_of_le_one_div`, `gsdMaximalOp`, `isMaximalMonotone_gsdMaximalOp`, `resolvent_gsdMaximalOp_one`, `gsdSplitPlusStep`, `IsGSDSplitPlusTrajectory`, `primalResidual`, `dualResidual`, `gsdSplitPlus_convergence`, `gsdSplitPlus_convergence_unit_gamma`, `exists_gsdSplitPlus_smoothICNN_witness_fin2`, `fixedPoints_relaxedGsdOp_eq_zeroSet`, `zeroSet_grad_eq_setOf_isMinOn`, `relaxedGsdOp_absorb_beta`, `sampledFneMargin`, `sampledFneMargin_nonneg_iff` |
| Sec. 3.1 (Equations (8)–(9), `R_{\mathrm{FNE}}`, Remark 3) | [`SmoothedICNN.lean`](Papers/arxiv_2607_26864/SmoothedICNN.lean) | `logisticSigmoid`, `leakyRelu`, `smoothedLeakyRelu`, `hasDerivAt_smoothedLeakyRelu`, `hasDerivAt_deriv_smoothedLeakyRelu`, `contDiff_smoothedLeakyRelu`, `monotone_smoothedLeakyRelu`, `convexOn_smoothedLeakyRelu`, `tendsto_smoothedLeakyRelu_atTop`, `abs_smoothedLeakyRelu_sub_leakyRelu_le`, `conv2dZeroPadMatrix`, `icnnPotential`, `convexOn_icnnPotential`, `exists_hasLipschitzGrad_icnnPotential`, `exists_smooth_icnnPotential_paper_params_fin2`, `gsdSampleLoss_eq_residual_sq`, `fneSpectralPenalty`, `fneSpectralPenalty_eq_zero_iff`, `exists_zero_sampled_fneSpectralPenalty_not_global_lipschitz_one` |
| Counterexamples to statement discrepancies | [`Errata.lean`](Papers/arxiv_2607_26864/Errata.lean) | `erratum_printed_step_not_fixedPt_at_b_pos`, `erratum_unscaled_inclusion_fails_for_gamma_ne_one`, `erratum_divergent_when_zeroSet_empty` |
