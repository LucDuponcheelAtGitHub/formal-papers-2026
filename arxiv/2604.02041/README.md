# Stable Hermite Transforms via the Golub--Welsch Algorithm

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Marcus Webb and Georg Maierhofer, *Stable Hermite transforms via the Golub--Welsch algorithm* (`arXiv:2604.02041v2`, 2026), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All items below refer to the compiled LaTeX source (`main.tex`) of Marcus Webb and Georg Maierhofer, *Stable Hermite transforms via the Golub--Welsch algorithm* (`arXiv:2604.02041v2`, 2026).

### 1. Off-by-one subdiagonal and superdiagonal index in the Hermite Jacobi matrix (Section 2.3, Equation (11) and Lemma 2.2)

- **Source location**: `main.tex`, lines 299–317 (Equation (11) and Lemma 2.2).
- **Note**: For 0-based indices `i, j ∈ {0, 1, ..., N - 1}`, Equation (11) defines the superdiagonal and subdiagonal entries of `J` as `J_{i, i+1} = √(i / 2)` and `J_{j+1, j} = √(j / 2)`. At `i = 0`, this gives `J_{0,1} = J_{1,0} = 0` (making `J = 0` for `N = 2`), whereas the three-term recurrence in Equation (2) (`main.tex`, line 170) and the reference MATLAB implementation `diag(sqrt(.5:.5:(N-1)/2), 1)` (`main.tex`, line 528) use `√((i + 1) / 2)`.
- **Counterexample & Repair (`Papers/arxiv_2604_02041/GolubWelsch.lean`)**: `naiveHermiteJacobiMatrix_two_ne` proves at `N = 2` that the literal 0-based matrix `naiveHermiteJacobiMatrix 2` does not equal `Q * diag(x) * Qᵀ`. `hermiteJacobiMatrix` uses `√((i + 1) / 2)`, and `hermiteJacobiMatrix_eigendecomposition` proves `J = Q * diag(x) * Qᵀ` for all `N : ℕ`.

### 2. Off-by-one sign exponent in Algorithm 2 (Section 2.3, Algorithm 2)

- **Source location**: `main.tex`, line 374 (Algorithm 2).
- **Note**: When translating the 1-based MATLAB line `Q = Q .* sign(Q(N,:)) .* (-1).^(N+1:2*N)` (`main.tex`, line 530) to 0-based indexing `j = 0, 1, ..., N - 1`, line 374 writes `Q_{:,j} = Q_{:,j} sign(Q_{N,j}) (-1)^{N+j}` (with 1-based row index `N` and exponent `N + j`). In 0-based indexing, the final row is `N - 1`, and for `j = N - 1` the positive sign requires `(-1)^0 = 1`, which corresponds to `(-1)^{N - 1 - j}` (equivalently `(-1)^{N + 1 + j}`); using `(-1)^{N + j}` negates every column of `Q` and yields `D Qᵀ = -T`.
- **Counterexample & Repair (`Papers/arxiv_2604_02041/GolubWelsch.lean`)**: `naiveSignOrthFactor_two_ne` proves at `N = 2` that `D * (naiveSignOrthFactor 2)ᵀ ≠ T`. `hermiteOrthFactor_lastRow_mul_sign` proves `Q_{N-1, j} * (-1)^{N - 1 - j} = (√N)⁻¹ > 0`, and `golubWelschNormalizeSigns_eq_hermiteOrthFactor_of_eigendecomp` proves that normalizing with `(-1)^{N - 1 - j}` uniquely recovers `Q`.

### 3. Starting index of the de-scaling loop in Algorithm 1 (Section 2.1, Algorithm 1)

- **Source location**: `main.tex`, lines 243–246 (Algorithm 1).
- **Note**: The de-scaling loop in lines 243–245 runs `For j = 1, 2, ..., N - 1`, omitting `j = 0`. Consequently, column `0` remains `h_0 = π^{-1/4}` rather than `ψ_0(x_k) = π^{-1/4} exp(-x_k^2 / 2)` whenever `N ≥ 2` (in addition, at `j = N - 1` the sum `∑_{i=1}^j s_i` reads `s_{N-1}`, which is `0` since the scaling loop runs up to `N - 2`).
- **Counterexample & Repair (`Papers/arxiv_2604_02041/Bunck.lean`)**: `bunckTransformMatrixUnshifted_ne_hermiteTransformMatrix` (and `bunckTransformMatrixUnshifted_two_ne` at `N = 2`) proves that omitting `j = 0` from the de-scaling loop fails to produce `T` for every `N ≥ 2`. `bunckTransformMatrix` de-scales all columns `j = 0, 1, ..., N - 1` (with `s_{N-1} = 0`), and `bunckTransformMatrix_eq_hermiteTransformMatrix` proves `bunckTransformMatrix N = hermiteTransformMatrix N` for all `N : ℕ`.

## Source & Attribution

- **Title**: *Stable Hermite transforms via the Golub--Welsch algorithm*
- **Author(s)**: Marcus Webb, Georg Maierhofer
- **Copyright**: Copyright © 2026 Marcus Webb, Georg Maierhofer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.02041v2 (`arXiv:2604.02041v2`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, lemmas, algorithms, special-function identities, and downstream PDE split-step conservation theorems in `arXiv:2604.02041v2` are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with three minor 1-based-to-0-based indexing slips documented with compiling counterexamples and amended theorems in `## Formalization Notes`. In `Papers/arxiv_2604_02041/ParabolicCylinder.lean`, the two-term Airy evaluator `airyHermiteApprox` (used for the `N > 200` branch of the Golub--Welsch evaluator) is defined and its Stirling prefactor asymptotics (`tendsto_hermite_olverStirlingH_ratio`, `tendsto_hermite_olverStirlingH_raw`, and `appendixA_prefactor_eq`) are proved, while the DLMF 12.10.35 Airy asymptotic error bound itself is not formalized. Empirical floating-point timing and accuracy plots in Section 4.1 (Figures 3–4) and numerical simulation plots in Section 4.2 (Figure 5) are experimental benchmark figures rather than mathematical theorems and are outside the scope of formal proof.

## Module Structure

| Module | Source Coverage | Main Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2604_02041/Transform.lean` | Sections 1.1, 2 (preamble), 2.2 (Lemma 2.1, Equation (10)), 2.3, 5 | Hermite functions `ψₙ`, transform matrix `T`, Gauss--Hermite quadrature exactness, Szegő and `ψ_{N-1}` weight formulas, `T⁻¹ = Tᵀ W`, orthogonal decomposition `T = D Qᵀ` and `T⁻¹ = Q D⁻¹`, weight extraction from `D` or `Q`, and closed-form `N = 2` non-vacuity benchmarks. |
| `Papers/arxiv_2604_02041/ParabolicCylinder.lean` | Section 2.3 (Equation (12) and DLMF 12.10.35), Appendix A | Weber parabolic cylinder functions `U(a, x)`, Weber ODE `U'' = (x²/4 + a)U`, Wronskian basis theorem, DLMF 12.7.2 Hermite reduction, Olver–Airy Liouville–Green phase and eikonal identities, Stirling prefactor asymptotics, and Appendix A two-term Airy evaluator. |
| `Papers/arxiv_2604_02041/Bunck.lean` | Section 2.1 (Algorithm 1, Equation (9)) | Unscaled exponentially rescaled recurrence, Bunck's adaptive log-threshold recurrence, scaling invariant, `O(1)` intermediate magnitude bound `|hⱼ| ≤ 10`, full transform reconstruction `T`, and counterexample for the `j = 0` de-scaling loop bound. |
| `Papers/arxiv_2604_02041/GolubWelsch.lean` | Section 2.3 (Equation (11), Lemma 2.2, Algorithm 2), Appendix A | Symmetric tridiagonal Jacobi matrix `J`, eigendecomposition `J = Q Λ Qᵀ`, final-row sign law `(-1)^{N-1-j}`, sign-normalized eigenvector uniqueness, reflection-symmetric diagonal assembly, Clenshaw backward algorithm, Gershgorin node bound `|xₖ| < √(2N - 1)`, and counterexamples for 0-based index slips. |
| `Papers/arxiv_2604_02041/GrossPitaevskii.lean` | Section 4.2 (Equations (13)–(15)) | Quantum harmonic oscillator diagonal action on `ψₙ`, exact linear and nonlinear split-step flows for the 1D Gross--Pitaevskii equation, equivalence of direct and Golub--Welsch collocation steps, exact discrete `L²` norm conservation, and Gaussian wave-packet initial data witness. |
| `Papers/arxiv_2604_02041.lean` | Umbrella export | Root module importing and re-exporting all five submodules. |
