# Interpolating between Tikhonov regularization and spectral cutoff (`arXiv:2602.09505v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Martin Sæbye Carøe, Mirza Karamehmedović, and Pierre Maréchal,
*"Interpolating between Tikhonov regularization and spectral cutoff"* (`arXiv:2602.09505v1`,
2026-02-10), rooted at namespace `Papers.arxiv_2602_09505` and exported through
[`Papers/arxiv_2602_09505.lean`](Papers/arxiv_2602_09505/).

## Formalization Notes

### 1. Domain of Filter Assumptions `(A2)` and `(A3)` in Theorem 2

- **Source location**: `arXiv:2602.09505v1`, Section 2.1, Theorem 2 (`\label{spectral-reg}`,
  `main.tex`, lines 414–431).
- **Note**: In the statement of Theorem 2, the filter function $q \colon \mathbb{R}_+^* \times \mathbb{R}_+ \to \mathbb{C}$ is required to satisfy both:
  1. **(A2)**: for every $\sigma \in \mathbb{R}_+ = [0, \infty)$, $|q(\alpha, \sigma)| \le c_\alpha \sigma$, and
  2. **(A3)**: for every $\sigma \in \mathbb{R}_+ = [0, \infty)$, $\lim_{\alpha \downarrow 0} q(\alpha, \sigma) = 1$.

  Evaluating `(A2)` at the boundary point $\sigma = 0 \in \mathbb{R}_+$ yields $|q(\alpha, 0)| \le c_\alpha \cdot 0 = 0$, hence $q(\alpha, 0) = 0$ for every $\alpha > 0$. Consequently, $\lim_{\alpha \downarrow 0} q(\alpha, 0) = 0 \ne 1$, which contradicts `(A3)` at $\sigma = 0$. In particular, the Tikhonov filter $q_0(\alpha, \sigma) = \sigma^2 / (\alpha + \sigma^2)$ and the interpolating family $q_\tau(\alpha, \sigma)$ satisfy $q_\tau(\alpha, 0) = 0$ for all $\alpha > 0$ and therefore cannot satisfy `(A3)` at $\sigma = 0$.
- **Compiling Counterexamples**:
  - `Papers.arxiv_2602_09505.not_exists_filter_bound_and_limit_at_zero` (in
    [`SpectralRegularization.lean`](Papers/arxiv_2602_09505/SpectralRegularization.lean)) proves that no scalar function $q \colon \mathbb{R}_+^* \times \mathbb{R}_+ \to \mathbb{K}$ can simultaneously satisfy `(A2)` and `(A3)` on $[0, \infty)$.
  - `Papers.arxiv_2602_09505.tikhonov_filter_counterexample_at_zero` (in
    [`SpectralRegularization.lean`](Papers/arxiv_2602_09505/SpectralRegularization.lean)) constructs an explicit ill-posed injective multiplication operator $(Tf)(x) = x f(x)$ on the infinite-dimensional separable real Hilbert space $L^2((0, 1))$ satisfying all standing hypotheses of Theorem 2 together with the Tikhonov filter $q_0(\alpha, s) = s^2 / (\alpha + s^2)$, showing that $q_0$ satisfies `(A1)` and `(A2)` on $[0, \infty)$ and `(A3)` on $(0, \infty)$, while `(A3)` fails at $s = 0$.
- **Formal Repair**: As noted in the remark following Theorem 2 (`main.tex`, lines 492–493) and in Theorem 1, the singular-value multiplier $\sigma$ satisfies $\sigma(x) > 0$ $\mu$-almost everywhere. Restricting `(A1)`, `(A2)`, and `(A3)` to $\sigma \in \mathbb{R}_+^* = (0, \infty)$ (or to the essential range of $\sigma$) resolves the boundary contradiction at $\sigma = 0$, is satisfied by $q_0$, $q_\infty$, and $q_\tau$ for all $\tau \ge 0$, and suffices for the dominated-convergence proof in `Papers.arxiv_2602_09505.tendsto_spectralRegOp_unboundedMoorePenrose` and `Papers.arxiv_2602_09505.isRegularization_spectralRegOp`.

## Source & Attribution

- **Title**: *Interpolating between Tikhonov regularization and spectral cutoff*
- **Author(s)**: Martin Sæbye Carøe, Mirza Karamehmedović, Pierre Maréchal
- **Copyright**: Copyright © 2026 Martin Sæbye Carøe, Mirza Karamehmedović, Pierre Maréchal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.09505 (`arXiv:2602.09505v1`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, propositions, theorems, and corollaries in `Papers.arxiv_2602_09505` are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero
additional axioms or `sorry`s.

- **Formal mathematical coverage**: Every formal mathematical statement and proof in
  `main.tex` (Sections 1, 2.1, 2.2, the discrete convolution and
  spectral filtering formulas of Section 3, and Appendix A) is formalized on canonical `Mathlib` and
  `TauCeti` Hilbert-space, `L²`, `LinearPMap`, and Fourier–Plancherel carriers.
- **Boundary condition repair**: In Section 2.1, Theorem 2, Assumptions
  `(A2)` and `(A3)` are stated for all $\sigma \in \mathbb{R}_+ = [0, \infty)$ rather than
  $\sigma \in \mathbb{R}_+^* = (0, \infty)$, which is inconsistent at $\sigma = 0$. See
  `## Formalization Notes` for the compiling counterexample and sharp positive-locus repair.
- **Empirical simulations**: The numerical tables and figures in Section 3 (1D synthetic signal
  experiments and 2D multi-frequency Helmholtz mesh simulations) are empirical simulation plots
  rather than formal theorems; the underlying discrete convolution
  and spectral filtering operator are formalized in
  `DeconvolutionAndInterpolation.lean`.

## Module Map

| Module | Lines | Mathematical Content |
|:--- |:---: |:--- |
| [`Papers/arxiv_2602_09505.lean`](Papers/arxiv_2602_09505/) | 50 | Public umbrella re-exporting all seven modules |
| [`SelfAdjointMultiplication.lean`](Papers/arxiv_2602_09505/SelfAdjointMultiplication.lean) | 1,099 | Spectral representation of bounded self-adjoint and positive injective operators on separable Hilbert spaces on `L²(ℕ × ℝ, μ)` |
| [`PseudoinverseRegularization.lean`](Papers/arxiv_2602_09505/PseudoinverseRegularization.lean) | 1,484 | `L²` bounded/unbounded multiplication operators, minimum modulus, densely defined Moore–Penrose pseudoinverse `T†`, ill-posedness criteria, regularization definition, and SVE identities |
| [`SpectralRegularization.lean`](Papers/arxiv_2602_09505/SpectralRegularization.lean) | 1,487 | Singular value expansion existence (Theorem 1), general spectral regularization (Theorem 2) + `σ = 0` counterexample, and compact operator specialization (Corollary 1) |
| [`InterpolatingFilters.lean`](Papers/arxiv_2602_09505/InterpolatingFilters.lean) | 482 | Tikhonov filter `q_0`, spectral cutoff `q_∞`, interpolating filter family `q_τ`, steepness monotonicity, endpoint limits `τ = 0` and `τ → ∞`, and filter bounds |
| [`PenaltyOperators.lean`](Papers/arxiv_2602_09505/PenaltyOperators.lean) | 539 | Unbounded penalty operators `H` and `H_α`, inverse graph characterization, closedness (Appendix A), domain density, and self-adjointness |
| [`PenaltyVariational.lean`](Papers/arxiv_2602_09505/PenaltyVariational.lean) | 610 | Variational objective `(1/2)‖g - Tf‖² + (1/2)‖H_α f‖²`, normal equation, strict global optimality of `f_α`, and non-generalized-Tikhonov scaling (`τ > 0`) |
| [`DeconvolutionAndInterpolation.lean`](Papers/arxiv_2602_09505/DeconvolutionAndInterpolation.lean) | 1,153 | `L²(E; ℂ)` convolution operator `T_γ`, Fourier–Plancherel SVE `T_γ = U⁻¹ [σ] U`, Riemann–Lebesgue ill-posedness, Parseval identity, Gaussian witness, and discrete filtering |

## Paper-to-Lean Correspondence

| Paper Location (`main.tex`) | Mathematical Result | Primary Lean Declaration(s) |
|:--- |:--- |:--- |
| Section 1, eqs. (1)–(3) | Minimum modulus, non-closed range, and unboundedness of `T†` | `reducedMinModulus`, `minModulus`, `unboundedMoorePenrose`, `minModulus_eq_zero_iff_not_isClosed_range`, `not_isClosed_range_iff_unbounded_moorePenrose` |
| Section 2.1, Theorem 1 | Singular value expansion `T = W [σ] V*` for injective bounded operators on separable Hilbert spaces | `SingularValueExpansion`, `singularValueExpansionOfInjective`, `exists_singularValueExpansion`, `exists_singularValueExpansion_real` |
| Section 2.1, pp. 3–4 | Factorizations `T* = V [σ] W*`, `T*T = V [σ²] V*`, `T† = V [σ⁻¹] W*`, and non-closed range criterion | `SingularValueExpansion.adjoint_eq`, `SingularValueExpansion.adjoint_comp_self_eq`, `SingularValueExpansion.unboundedMoorePenrose_apply`, `SingularValueExpansion.not_isClosed_range_iff_not_ae_bddBelow` |
| Section 2.1, p. 4 | Regularization definition via parameter choice rules and pointwise convergence criterion | `IsRegularization`, `isRegularization_iff_uniform`, `isRegularization_of_tendsto_unboundedMoorePenrose` |
| Section 2.1, Theorem 2 | Boundedness `‖R_α‖ ≤ c_α` and regularization property of `R_α = V [σ⁻¹ q(α, σ)] W*` (plus `σ = 0` boundary disproof) | `spectralRegOp`, `norm_spectralRegOp_le`, `tendsto_spectralRegOp_unboundedMoorePenrose`, `isRegularization_spectralRegOp`, `not_exists_filter_bound_and_limit_at_zero`, `tikhonov_filter_counterexample_at_zero` |
| Section 2.1, Corollary 1 | Discrete SVE and spectral regularization for injective compact operators + counting-measure realization | `CompactSingularExpansion`, `exists_compactSingularExpansion`, `exists_nat_compactSingularExpansion`, `compactSpectralRegOp`, `norm_compactSpectralRegOp_le`, `isRegularization_compactSpectralRegOp`, `CompactSingularExpansion.toSingularValueExpansion` |
| Section 2.1, pp. 5–6 | `L²` deconvolution `T_γ f = γ * f`, Fourier–Plancherel SVE, Riemann–Lebesgue ill-posedness, and Parseval identity | `convolutionOp`, `convolutionOp_eq_fourierMultiplierCLM`, `deconvolutionSVE`, `not_isClosed_range_convolutionOp`, `minModulus_convolutionOp_eq_zero`, `parseval_tikhonov_functional`, `gaussianDeconvolution_joint_witness` |
| Section 2.2, eq. (4) | Filters `q_0`, `q_∞`, and `q_τ(α, σ)`, bounds `(A1)`–`(A3)`, steepness monotonicity, and endpoint limits | `tikhonovFilter`, `cutoffFilter`, `interpFilter`, `interpFilter_zero`, `tendsto_interpFilter_atTop`, `strictAntiOn_interpFilter_of_lt_sqrt`, `strictMonoOn_interpFilter_of_sqrt_lt`, `interpFilter_le_inv_sqrt_mul` |
| Section 2.2, eq. (5) | Variational minimization of `(1/2)‖g - Tf‖² + (1/2)‖H_α f‖²`, normal equation, and non-generalized-Tikhonov scaling | `interpObjective`, `interpMinimizer`, `normal_eq_interpMinimizer`, `interpObjective_sub_minimizer`, `existsUnique_isLeast_interpObjective`, `not_exists_linear_alpha_penalty` |
| Section 3, eqs. (6)–(7) | Discrete zero-padded convolution and unitary discrete spectral filtering reconstruction | `zeroPad`, `discreteConv`, `discreteForwardOp`, `discreteSpectralFilterOp`, `discreteSpectralFilterOp_eq_spectralRegOp`, `discreteSpectralFilterOp_eq_interpMinimizer` |
| Appendix A | Closedness (and self-adjointness) of the unbounded penalty operators `H` and `H_α` | `penaltyInvOp`, `penaltyDomain`, `penaltyOpUnit`, `penaltyOp`, `isClosed_penaltyOpUnit`, `isClosed_penaltyOp`, `adjoint_penaltyOpUnit`, `adjoint_penaltyOp` |
