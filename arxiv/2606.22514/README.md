# PI-DOSnet: A Physics-Informed Deep Operator-Splitting Network for Evolution Partial Differential Equations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical architecture, physics-informed loss functionals, iterative long-time inference criterion, von Neumann linear stability analysis, low-order Taylor approximation error bounds, and analytical benchmark PDE identities from Jizu Huang, Yue Qian, and Tao Zhou, *PI-DOSnet: A Physics-Informed Deep Operator-Splitting Network for Evolution Partial Differential Equations* (`arXiv:2606.22514v1`).

## Formalization Notes

The notes below record two mathematical statement discrepancies identified while formalizing Jizu Huang, Yue Qian, and Tao Zhou, *PI-DOSnet: A Physics-Informed Deep Operator-Splitting Network for Evolution Partial Differential Equations* (`arXiv:2606.22514v1`, `pidosnet.tex`). Each item is accompanied by a compiling counterexample on canonical mathematical spaces and a sharp amended theorem in `namespace Papers.arxiv_2606_22514`.

### 1. Section 3.3, Line 385: Dissipative Linear Stability Requires `q_θ dt ≤ 2`

- **Source location**: `pidosnet.tex`, Section 3.3 (*Linear stability analysis*), line 385 (`arXiv:2606.22514v1`).
- **Note**: Under the standing assumptions `q_θ > 0` and `dt > 0` for the linear test equation `u_t = -q_θ u + λ u` with block amplification factor `ξ = (1 - q_θ dt + (q_θ dt)² / 2) exp(λ dt)`, line 385 states that whenever `Re(λ) ≤ 0`, PI-DOSnet is unconditionally stable (`|ξ| ≤ 1`). Because the linear substep uses the explicit second-order Taylor polynomial `1 - s + s² / 2` (`s = q_θ dt`), which strictly exceeds `1` whenever `s > 2`, stability fails for large step sizes even when `Re(λ) ≤ 0` or `Re(λ) < 0`.
- **Formal counterexamples ([`Stability.lean`](Papers/arxiv_2606_22514/Stability.lean))**:
  - `not_isLinearlyStable_zero_lam_of_two_lt`: For `λ = 0` (`Re(λ) = 0 ≤ 0`) and any `q > 0` and `dt > 2 / q` (so `dt > 0`), `|ξ| = 1 - q dt + (q dt)² / 2 > 1`, so `¬ IsLinearlyStable q dt 0`.
  - `not_isLinearlyStable_strictly_dissipative_witness`: Even for strictly dissipative `λ = -1` (`Re(λ) = -1 < 0`) with `q = 3 > 0` and `dt = 2 > 0`, `|ξ| = 13 exp(-2) > 1`, so `¬ IsLinearlyStable 3 2 (-1)`.
- **Amended statements ([`Stability.lean`](Papers/arxiv_2606_22514/Stability.lean))**:
  - `isLinearlyStable_of_re_nonpos_of_mul_le_two`: Linear stability `|ξ| ≤ 1` holds whenever `0 ≤ dt`, `0 ≤ q dt ≤ 2`, and `Re(λ) ≤ 0`.
  - `forall_re_nonpos_isLinearlyStable_iff` and `forall_re_neg_isLinearlyStable_iff`: For `q > 0` and `dt > 0`, linear stability holds for all `λ ∈ ℂ` with `Re(λ) ≤ 0` (equivalently, for all `λ ∈ ℂ` with `Re(λ) < 0`) if and only if `q dt ≤ 2`.

### 2. Section 3.4, Theorem 3.1 and Eq. (36), Line 470: Time-Step Dependence of the `exp(dt ‖L‖)` Prefactor

- **Source location**: `pidosnet.tex`, Section 3.4 (*Error analysis of low-order Taylor expansion*), Theorem 3.1 and Eq. (36), line 470 (`arXiv:2606.22514v1`).
- **Note**: Theorem 3.1 states that for any compact self-adjoint operator `L` on a Hilbert space `X` and any `u ∈ X` with `‖u‖ ≤ C₀`,
  $$\|e^{dt \cdot \mathcal{L}} u - (\mathcal{I} + dt \cdot \mathcal{L} + \tfrac{dt^2}{2}\mathcal{L}^2) u\|_{\mathcal{X}} \le C \, dt^3,$$
  where `C` depends only on `‖u‖` and `‖L‖`. In Eq. (36) (line 470), the proof bounds
  $$\left(\frac{|dt \lambda_1|^3}{6} e^{dt |\lambda_1|}\right)^2 \sum_{k \ge 1} |u_k|^2 \le C \, dt^6,$$
  absorbing `exp(2 dt |λ₁|)` into a `dt`-independent constant `C`. When `L` has a positive eigenvalue (`λ₁ > 0`), `exp(dt |λ₁|)` grows exponentially with `dt`, so no single `dt`-independent constant `C` can hold across all `dt > 0` without either bounding `dt ≤ dtMax` or assuming `L` is dissipative (`⟪L v, v⟫ ≤ 0`).
- **Formal counterexample ([`SpectralTaylorError.lean`](Papers/arxiv_2606_22514/SpectralTaylorError.lean))**:
  - `not_exists_global_cubic_bound_harmonicDiagOp` and `exists_infiniteDim_compact_selfAdjoint_taylor_witness`: On the infinite-dimensional real Hilbert space `ℓ²(ℕ, ℝ)`, the compact self-adjoint harmonic diagonal operator `L` (`(L x)_n = x_n / (n + 1)`) has operator norm `‖L‖ = 1` and eigenvector `u = e₀` (`‖u‖ = 1 ≤ 1`) with eigenvalue `1`. Since `exp(dt) - (1 + dt + dt² / 2) ≥ dt⁴ / 24` for all `dt ≥ 0`, there is no `C ∈ ℝ` such that `‖exp(dt L) u - (I + dt L + (dt² / 2) L²) u‖ ≤ C dt³` holds for all `dt > 0`.
- **Amended statements ([`SpectralTaylorError.lean`](Papers/arxiv_2606_22514/SpectralTaylorError.lean))**:
  - `norm_exp_sub_taylorLinearLayer_le_global`: For every compact self-adjoint operator `L` on a Hilbert space `X`, every `dt ∈ ℝ`, and every `u ∈ X`,
    $$\|\exp(dt L) u - (I + dt L + \tfrac{dt^2}{2} L^2) u\| \le \left(\frac{\|L\|^3}{6} e^{|dt| \|L\|} \|u\|\right) |dt|^3.$$
  - `norm_exp_sub_taylorLinearLayer_le_of_compact_isSelfAdjoint`: On any bounded time-step horizon `dt ∈ [0, dtMax]`, the `dt`-independent constant `C = (‖L‖³ / 6) exp(dtMax ‖L‖) C₀` yields `‖exp(dt L) u - (I + dt L + (dt² / 2) L²) u‖ ≤ C dt³` whenever `‖u‖ ≤ C₀`.
  - `norm_exp_sub_taylorLinearLayer_le_of_nonpos`: When `L` is additionally dissipative (`⟪L v, v⟫_ℝ ≤ 0` for all `v ∈ X`), the global `dt`-independent bound `((‖L‖³ / 6) C₀) dt³` holds for all `dt ≥ 0` without any upper bound on `dt`.

## Source & Attribution

- **Title**: *PI-DOSnet: A Physics-Informed Deep Operator-Splitting Network for Evolution Partial Differential Equations*
- **Author(s)**: Jizu Huang, Yue Qian, Tao Zhou
- **Copyright**: Copyright © 2026 Jizu Huang, Yue Qian, and Tao Zhou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.22514 (`arXiv:2606.22514v1`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, theorems, counterexamples, and amended statements in this formalization are proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2606_22514`.

- **Formalized mathematical content**:
  - **Operator splitting, DOSnet, and PI-DOSnet architecture (Sections 2.1–2.2, 3.1, and 4.4)**: Multi-interval Lie–Trotter and Strang splitting rollouts and `C₀`-semigroup bridges; DOSnet Operator Splitting Blocks, Autoflow composition, and empirical `L²` loss; second-order and first-order Taylor linear operator layers; automatic initial-condition satisfaction at `t = 0`; automatic-differentiation time-derivative consistency at `t = 0`; and the two-channel real–imaginary decomposition of complex linear operators.
  - **Physics-informed loss functionals and iterative long-time inference (Sections 2.3 and 3.1–3.2)**: Spatio-temporal PDE residual and collocation loss equivalences with physics-informed neural network losses; iterative multi-horizon rollout `pidosnetLongTimePredict` and exact semigroup reproduction; and the quantitative inference residual mean-square error criterion `R_t ≤ ε · R_T`.
  - **Linear stability analysis (Section 3.3)**: Real-eigenvalue block amplification factors, stability boundaries, dimensionless stability regions, strict expansion on `q dt ∈ [0, 1]`, intersection over `(0, 1)` equal to the closed left half-plane, unconditional instability for `q dt ≥ 2` on the open right half-plane, dissipative stability (`Re(λ) ≤ 0`) counterexamples and sharp `q dt ≤ 2` characterization, logarithmic CFL step-size conditions for `Re(λ) > 0`, and Remark 3.1 complex-eigenvalue (`q ∈ ℂ`) spectral CFL bounds.
  - **Low-order Taylor approximation error analysis (Section 3.4 and Section 4.3)**: Decomposition into Taylor truncation error `ε₁` and operator discrepancy `ε₂`; translational equivariance (`Definition 3.1`), algebraic closure laws, and discrete convolution stencil realizations of the second-order (3-point) and fourth-order (5-point) finite-difference 1D Laplacians; explicit `O(dt³ + dt h²)` space-time approximation bounds for the 1D heat equation; and Theorem 3.1 Hilbert-basis spectral remainder bounds for compact self-adjoint operators alongside bounded-horizon and dissipative `O(dt³)` repairs.
  - **Analytical properties of the benchmark PDEs (Section 4)**: Exact traveling-wave shift solution and periodic boundary preservation for the 1D convection equation; nonnegativity and the energy dissipation law `dE/dt = -∫_{-1}^1 (u_t)² dx ≤ 0` for the 1D Allen–Cahn equation; and dimensionless rescaling and `U(1)` phase-invariant solitary-wave fidelity for the 1D Gross–Pitaevskii equation.
- **Boundary of formalization**: Empirical PyTorch training experiments, runtime timings, and numerical error tables in Section 4 (Algorithms 1–2 execution logs and Tables 1–4) are computational experiments rather than deductive mathematical theorems and are outside the scope of this formalization. Two statement refinements required for full mathematical validity in Sections 3.3 and 3.4 are documented with formal counterexamples and amended theorems in `## Formalization Notes`.

## Module Map

- [`Papers/arxiv_2606_22514.lean`](Papers/arxiv_2606_22514/): Root umbrella module re-exporting all formalization submodules.
- [`Papers/arxiv_2606_22514/Architecture.lean`](Papers/arxiv_2606_22514/Architecture.lean): Multi-interval operator splitting, DOSnet Autoflow, PI-DOSnet second-order Taylor linear layers, exact `t = 0` initial-condition and automatic-differentiation identities, and complex real–imaginary channel decomposition (Sections 2.1–2.2, 3.1, and 4.4).
- [`Papers/arxiv_2606_22514/Inference.lean`](Papers/arxiv_2606_22514/Inference.lean): Spatio-temporal PDE residual and collocation losses, iterative multi-horizon rollout, and inference residual MSE acceptance criterion (Sections 2.3 and 3.1–3.2).
- [`Papers/arxiv_2606_22514/Stability.lean`](Papers/arxiv_2606_22514/Stability.lean): Von Neumann linear stability analysis for real `q > 0`, stability regions, dissipative stability counterexamples and sharp `q dt ≤ 2` repair, and logarithmic CFL condition (Section 3.3).
- [`Papers/arxiv_2606_22514/ComplexStability.lean`](Papers/arxiv_2606_22514/ComplexStability.lean): Complex linear-operator eigenvalues `q ∈ ℂ` and finite-spectrum CFL characterization (Section 3.3, Remark 3.1).
- [`Papers/arxiv_2606_22514/TaylorError.lean`](Papers/arxiv_2606_22514/TaylorError.lean): Error splitting `ε₁ + ε₂`, translational equivariance (`Definition 3.1`), discrete convolution stencils, and the `O(dt³ + dt h²)` 1D heat equation finite-difference bound (Section 3.4 and Section 4.3).
- [`Papers/arxiv_2606_22514/SpectralTaylorError.lean`](Papers/arxiv_2606_22514/SpectralTaylorError.lean): Compact self-adjoint Hilbert-basis spectral Taylor remainder bounds (`Theorem 3.1`), bounded-horizon and dissipative `O(dt³)` repairs, and an infinite-dimensional `ℓ²(ℕ, ℝ)` sharpness counterexample (Section 3.4).
- [`Papers/arxiv_2606_22514/BenchmarkPDEs.lean`](Papers/arxiv_2606_22514/BenchmarkPDEs.lean): Analytical identities for the 1D periodic convection equation, 1D Allen–Cahn free energy dissipation, and 1D Gross–Pitaevskii solitary-wave fidelity (Section 4).
- `## Formalization Notes`: Statement discrepancies identified during formalization, formal counterexamples, and amended theorems.
