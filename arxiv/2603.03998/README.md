# Spectrally Corrected Polynomial Approximation for Quantum Singular Value Transformation

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2603.03998v2`, verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero additional axioms or unproven hypotheses.

## Formalization Notes

This document records statement discrepancies encountered while formalizing
`arXiv:2603.03998v2` (*Spectrally Corrected Polynomial Approximation for Quantum Singular Value
Transformation* by Krishnan Suresh), together with the corresponding counterexamples and repaired
statements verified under standard Lean axioms in `Papers/arxiv_2603_03998/Errata.lean`.

---

### 1. Equioscillation Point Count for Odd-Degree Inverse Minimax Polynomials

- **Location in `arXiv:2603.03998v2`**: Section 2.2.1 (*Remez polynomial*, `main.tex:210–216`,
  following Equation (5)).
- **Source statement**: For the odd-polynomial minimax problem
  $p^* = \arg\min_{p \in \mathcal{P}_d^{\mathrm{odd}}} \max_{x \in [a, 1]} |x p(x) - 1|$ of odd
  degree $d = 2n - 1$, Section 2.2.1 states that $x p^*(x) - 1$ attains its maximum magnitude with
  alternating signs at $d + 2$ points in $[a, 1]$.
- **Note**: In the unweighted degree-$d$ Chebyshev equioscillation theorem on $[a, 1]$ over
  the $(d + 1)$-dimensional space $\mathcal{P}_d$, the alternating-set size is $(d + 1) + 1 = d + 2$.
  Here $\mathcal{P}_d^{\mathrm{odd}} = \{x q(x^2) : \deg q \le n - 1\}$ has dimension
  $n = (d + 1) / 2$, and under the bijection $u = x^2 \in [a^2, 1]$ the residual $x p(x) - 1 =
  u q(u) - 1$ belongs to a Haar subspace of dimension $n$. Consequently, the exact alternating-set
  size is $n + 1 = (d + 3) / 2$, and equioscillation at $d + 2 = 2n + 1$ points on $[a, 1]$ is
  impossible for every $n \ge 1$ and $0 < a < 1$.
- **Lean counterexample & amended statement** (`Papers/arxiv_2603_03998/Errata.lean`):
  - `Papers.arxiv_2603_03998.erratum_remez_not_equioscillating_d_add_two`: proves that for every
    $0 < a < 1$, $n \ge 1$, and $p \in \mathcal{O}_n$, $x p(x) - 1$ cannot equioscillate at
    $(2n - 1) + 2$ points on $[a, 1]$.
  - `Papers.arxiv_2603_03998.erratum_remez_degree_one_counterexample`: for $a = 1 / 2$ and
    $n = 1$ ($d = 1$, $d + 2 = 3$), the unique minimax polynomial $p^*(x) = \frac{8}{5} x$ achieves
    minimax error $3 / 5$, equioscillates at $n + 1 = 2$ points ($1 / 2$ and $1$), and admits no
    $3$-point equioscillation.
  - `Papers.arxiv_2603_03998.repaired_remez_equioscillation_count`: establishes optimality if and
    only if $x p(x) - 1$ equioscillates at $n + 1 = ((2n - 1) + 3) / 2$ points on $[a, 1]$.

---

### 2. Subnormalization Domain on $[-1, 1]$ vs. $[-1, -a] \cup [a, 1]$

- **Location in `arXiv:2603.03998v2`**: Section 2.2 (*Polynomial approximation*, `main.tex:168–175`,
  Equation (1)).
- **Source statement**: Requirement 2 imposes $|p(x)| \le 1$ for all $x \in [-1, 1]$ via
  $p(x) = \hat{p}(x) / \tau$ with $\tau = \max_{x \in [-1, -a] \cup [a, 1]} |\hat{p}(x)|$.
- **Note**: Maximizing $|\hat{p}(x)|$ only over $[-1, -a] \cup [a, 1]$ omits the interior
  gap $(-a, a) \subset [-1, 1]$. An odd polynomial $\hat{p}$ satisfying $|x \hat{p}(x) - 1| \le
  \varepsilon$ on $[a, 1]$ can attain a strictly larger magnitude inside $(-a, a)$ than on
  $[-1, -a] \cup [a, 1]$, causing $|p(x)| > 1$ on $[-1, 1]$. In `Papers/arxiv_2603_03998/Defs.lean`,
  `polySubnormFactor` captures the literal $[-1, -a] \cup [a, 1]$ definition in Equation (1) while
  `polySubnormFactorFull` provides the repaired $[-1, 1]$ supremum.
- **Lean counterexample & amended statement** (`Papers/arxiv_2603_03998/Errata.lean`):
  - `Papers.arxiv_2603_03998.erratum_subnorm_domain_counterexample`: on $a = 1 / 2$, the odd
    degree-$5$ polynomial $\hat{p}(x) = 7x - 14x^3 + 8x^5$ satisfies
    $|x \hat{p}(x) - 1| \le 3 / 8$ on $[1 / 2, 1]$ and
    $\tau = \max_{[-1, -1/2] \cup [1/2, 1]} |\hat{p}| = 2$, yet $|\hat{p}(7 / 16)| > 2$, so
    $\hat{p} / \tau$ violates $|p(x)| \le 1$ on $[-1, 1]$.
  - `Papers.arxiv_2603_03998.repaired_bounded_normalizePoly_full`: for $\tau > 0$,
    $|\hat{p}(x) / \tau| \le 1$ holds for all $x \in [-1, 1]$ if and only if
    $\sup_{x \in [-1, 1]} |\hat{p}(x)| \le \tau$ (`polySubnormFactorFull`).

---

### 3. Double $\tau$-Normalization Between Post-Selection Probability and Compliance Recovery

- **Location in `arXiv:2603.03998v2`**: Section 2.2 (Equation (2), `main.tex:170–180`) and
  Section 5.2 (Equation (16), `main.tex:629–635`).
- **Source statement**: Equation (2) defines $P_{\mathrm{succ}} =
  \|p(\mathbf{A})\mathbf{b}\|^2 / \tau^2$ where $p = \hat{p} / \tau$ is already normalized by
  $\tau$, and Equation (16) recovers the QSVT compliance as
  $C_{\mathrm{QSVT}} = (\mathbf{b}^\top \mathbf{u}_{\mathrm{QSVT}})\,\tau\,\sqrt{P_{\mathrm{succ}}}$.
- **Note**: Because the QSVT unitary block-encodes $p(\mathbf{A}) = \hat{p}(\mathbf{A}) /
  \tau$ directly, the post-selection probability is $\|p(\mathbf{A})\mathbf{b}\|^2 =
  \|\hat{p}(\mathbf{A})\mathbf{b}\|^2 / \tau^2$. Dividing $\|p(\mathbf{A})\mathbf{b}\|^2$ by
  $\tau^2$ a second time in Equation (2) makes
  $\tau \sqrt{P_{\mathrm{succ}}} = \|p(\mathbf{A})\mathbf{b}\| =
  \|\hat{p}(\mathbf{A})\mathbf{b}\| / \tau$, so $C_{\mathrm{QSVT}}$ equals
  $\mathbf{b}^\top \hat{p}(\mathbf{A}) \mathbf{b} / \tau$ rather than
  $\mathbf{b}^\top \hat{p}(\mathbf{A}) \mathbf{b}$ whenever $\tau \ne 1$. In
  `Papers/arxiv_2603_03998/Defs.lean`, `qsvtPostSelectProbLit` records the literal Equation (2)
  expression while `qsvtPostSelectProb` records the un-double-normalized success probability
  compatible with Equation (16).
- **Lean counterexample & amended statement** (`Papers/arxiv_2603_03998/Errata.lean`):
  - `Papers.arxiv_2603_03998.qsvtCompliance_with_lit_postSelectProb` and
    `Papers.arxiv_2603_03998.erratum_double_tau_compliance_counterexample`: on
    $\mathbf{A} = \mathrm{diag}(1 / 2, 1)$, $\mathbf{b} = (1, 0)^\top$, and exact odd cubic
    interpolant $\hat{p}(x) = 5x - 4x^3$ ($\hat{p}(1/2) = 2$, $\hat{p}(1) = 1$, $\tau \ge 2 > 1$),
    classical compliance is $C = 2$, whereas substituting Equation (2) into
    Equation (16) yields $2 / \tau \ne 2$.
  - `Papers.arxiv_2603_03998.repaired_qsvtCompliance_algebraic` and
    `Papers.arxiv_2603_03998.repaired_qsvtCompliance_recovery`: with
    $P_{\mathrm{succ}} = \|p(\mathbf{A})\mathbf{b}\|^2 =
    \|\hat{p}(\mathbf{A})\mathbf{b}\|^2 / \tau^2$ (`qsvtPostSelectProb`),
    $C_{\mathrm{QSVT}} = \mathbf{b}^\top \hat{p}(\mathbf{A}) \mathbf{b}$ holds identically and
    recovers $C = \mathbf{b}^\top \mathbf{A}^{-1} \mathbf{b}$ under exact eigenvalue interpolation.

---

### 4. Nonsingularity Hypothesis for Higher-Degree Chebyshev Spectral Extension

- **Location in `arXiv:2603.03998v2`**: Section 6.4 (*Future directions — Spectral extension*,
  `main.tex:1019–1025`).
- **Source statement**: Extending a base polynomial $p_0$ by $K$ higher odd Chebyshev terms of
  degrees $d_0 + 2, d_0 + 4, \dots, d_0 + 2K$ yields a square $K \times K$ linear system whose
  solution satisfies the $K$ eigenvalue interpolation constraints while leaving existing
  coefficients unchanged.
- **Note**: Unlike the lowest odd Chebyshev system $\{T_1, \dots, T_{2K-1}\}$ (which spans
  $x\,\mathbb{R}[x^2]_{< K}$ and is nonsingular on any $K$ distinct positive eigenvalues), higher
  odd Chebyshev polynomials $T_{2n_0+1}, \dots, T_{2(n_0+K)-1}$ ($n_0 \ge 1$) have interior zeros in
  $(0, 1)$, so the $K \times K$ extension matrix can be singular for positive eigenvalues in
  $[a, 1]$.
- **Lean counterexample & amended statement** (`Papers/arxiv_2603_03998/Errata.lean`):
  - `Papers.arxiv_2603_03998.erratum_spectralExtMatrix_singular_counterexample`: for $n_0 = 1$,
    $K = 1$, and $\lambda_1 = \sqrt{3} / 2 \in [1 / 2, 1]$, $T_3(\sqrt{3} / 2) = 0$, so the
    $1 \times 1$ extension matrix vanishes identically and the degree-$1$ Remez base polynomial
    $p_0(x) = \frac{8}{5} x$ admits no extension coefficient $e_0 \in \mathbb{R}$ satisfying
    $\lambda_1 (p_0 + e_0 T_3)(\lambda_1) = 1$.
  - `Papers.arxiv_2603_03998.repaired_spectralExtPoly_interpolation` (and
    `Papers.arxiv_2603_03998.mul_spectralExtPoly_eval` in `PoissonQSVT.lean`): proves unique
    solvability and exact interpolation under the explicit nonsingularity guard
    `IsUnit (spectralExtMatrix n₀ lam)`.

---

### 5. Continuous Error Profile and Remez Equioscillation Under Spectral Extension

- **Location in `arXiv:2603.03998v2`**: Section 6.4 (*Future directions — Spectral extension*,
  `main.tex:1019–1025`).
- **Source statement**: Extending a base polynomial $p_0$ by $K$ higher odd Chebyshev terms of
  degrees $d_0 + 2, d_0 + 4, \dots, d_0 + 2K$ *"preserves the continuous error profile of the base
  polynomial exactly --- including the equioscillation of the Remez polynomial --- at the cost of
  increasing the degree by $2K$."*
- **Note**: Solving the square $K \times K$ system for the higher-degree coefficients
  $e_0, \dots, e_{K-1}$ leaves the lower odd Chebyshev **coefficients** $c_0, \dots, c_{n_0-1}$ of
  $p_0$ untouched, but whenever the base residual $\mathbf{r} \ne \mathbf{0}$ (so $p_0$ does not
  already interpolate $1/\lambda_k$ at all target eigenvalues), the added tail
  $\sum_{\ell=0}^{K-1} e_\ell T_{2(n_0+\ell)+1}(x)$ is nonzero and strictly alters the pointwise
  residual $|x p_{\mathrm{ext}}(x) - 1|$ (driving it to $0$ at each $\lambda_k$) as well as any
  Remez equioscillation pattern.
- **Lean counterexample & amended statement** (`Papers/arxiv_2603_03998/Errata.lean`):
  - `Papers.arxiv_2603_03998.erratum_spectralExtPoly_not_preserve_error_profile`: proves in
    general that whenever `IsUnit (spectralExtMatrix n₀ lam)` and `spectralResidual lam p₀ ≠ 0`,
    `spectralExtPoly n₀ lam p₀ ≠ p₀` and at least one target eigenvalue $\lambda_k$ has its
    residual strictly changed to $0$.
  - `Papers.arxiv_2603_03998.erratum_spectralExtPoly_remez_counterexample`: on $a = 1 / 2$,
    $n_0 = 1$, $K = 1$, $\lambda_1 = 1 \in [1 / 2, 1]$, and the unique degree-$1$ Remez minimax
    polynomial $p^*(x) = \frac{8}{5} x$ (which equioscillates at $2$ points with uniform error
    $3 / 5$), `spectralExtMatrix 1 ![1]` is invertible and yields
    $p_{\mathrm{ext}}(x) = \frac{17}{5} x - \frac{12}{5} x^3$, whose pointwise residual at $x = 1$
    drops from $3 / 5$ to $0$, whose uniform error on $[1 / 2, 1]$ changes from $3 / 5$ to
    $3 / 10$, and which fails both $2$-point and $3$-point equioscillation on $[1 / 2, 1]$.
  - `Papers.arxiv_2603_03998.repaired_spectralExtPoly_preserves_base_chebyshev_coeff` (and
    `Papers.arxiv_2603_03998.oddChebyshevEquiv_symm_spectralExtPoly_left` in `PoissonQSVT.lean`):
    establishes the exact invariant preserved by spectral extension—namely the first $n_0$ odd
    Chebyshev coefficients of $p_0$.

## Source & Attribution

- **Title**: *Spectrally Corrected Polynomial Approximation for Quantum Singular Value Transformation*
- **Author(s)**: Krishnan Suresh
- **Copyright**: Copyright © 2026 Krishnan Suresh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.03998 (`arXiv:2603.03998v2`); arXiv quant-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations live inside `namespace Papers.arxiv_2603_03998` and are proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on canonical `Mathlib`,
`TauCeti`, and `PaperLib` carriers.

- **Technical Background (Section 2)**:
  - Unitary block encodings of real `N × N` matrices using `a` ancilla qubits (`QSVTBlockEncoding`),
    the Euclidean operator-norm subnormalization bound `‖A‖ ≤ α` (`QSVTBlockEncoding.l2_opNorm_le`),
    and the explicit 1-ancilla Halmos Hermitian dilation (`exists_qsvtBlockEncoding_one`).
  - QSVT odd-polynomial parity, boundedness on `[-1, 1]`, subnormalization, and continuous inverse
    approximation accuracy on `[a, 1]` (`IsQSVTPoly`, `isQSVTPoly_witness`,
    `not_isQSVTPoly_of_lt_one_sub`, `polySubnormFactor`, `polySubnormFactorFull`, `normalizePoly`).
  - Variational characterizations of the odd Remez minimax polynomial (`existsUnique_remezMinimaxPoly`)
    with its zero-slack perturbation property (`invWeightedBestError_lt_add_of_ne_zero`), and the
    Mang `θ = arccos x` weighted cosine `L²([0, arccos a])` least-squares system
    (`posDef_mangGramMatrix`, `existsUnique_mangCoeff`).
- **Pure Spectral Polynomial (Section 3)**:
  - Orthonormal eigenbasis expansions of `p(A)b` and `A⁻¹b`, equivalence between linear-system
    residual bounds and discrete accuracy at the eigenvalues of `A`
    (`forall_residual_norm_le_iff_hasDiscreteAccuracy`, `forall_qsvtPolyVec_eq_inv_mulVec_iff`),
    Moore–Penrose minimum-`ℓ²`-norm odd Chebyshev interpolation (`pureSpectralCoeff`,
    `pureSpectralPoly`, `pureSpectralCoeff_minNorm`, `pureSpectralPoly_eq_dedupNodes`), exact
    solution recovery and unit fidelity including repeated eigenvalues (`qsvtPolyVec_pureSpectralPoly`,
    `qsvtFidelity_pureSpectralPoly`), and formalization of all three practical
    limitations (uncorrected-eigenvalue sensitivity, degree growth `d = 2⌈n_factor · N⌉ - 1`, and
    eigenvalue-perturbation sensitivity vs. continuous base-polynomial accuracy).
- **Spectrally Corrected Polynomial (Section 4)**:
  - The four-step min-norm spectral correction (`spectralResidual`, `spectralGramMatrix`,
    `spectralMultipliers`, `spectralCorrCoeff`, `spectralCorrPoly`, `spectralCorrectedPoly`),
    positive definiteness and invertibility of the `K × K` Gram matrix `G = (Λ_K B_K)(Λ_K B_K)ᵀ`
    for `K ≤ n₀` distinct positive eigenvalues (`posDef_spectralGramMatrix`,
    `isUnit_spectralGramMatrix`), parity and odd-Chebyshev degree-bound preservation
    (`isOddPoly_spectralCorrectedPoly`, `spectralCorrectedPoly_mem_oddPolySubmodule`,
    `natDegree_spectralCorrectedPoly_le`), exact interpolation (`mul_spectralCorrectedPoly_eval`),
    and unique minimum-`ℓ²`-norm optimality (`spectralCorrCoeff_minNorm`).
  - Continuous inter-eigenvalue error bound (Proposition 4.2 / `prop:bound`:
    `abs_mul_spectralCorrectedPoly_sub_one_le`, `abs_mul_spectralCorrectedPoly_sub_one_le_of_mem_Icc`,
    `abs_mul_spectralCorrectedPolyPinv_sub_one_le`, and joint-hypothesis witness
    `prop_bound_nonvacuity_witness`).
  - Rank deficiency under repeated eigenvalues (`det_spectralGramMatrix_eq_zero_of_eq`,
    `not_posDef_spectralGramMatrix_of_eq`), lossless exact deduplication (`dedupNodes`) and greedy
    `δ`-merging (`mergeNodes`), coincidence of the Moore–Penrose pseudoinverse correction with the
    nonsingular `K_eff × K_eff` deduplicated Gram solve (`spectralCorrectedPolyPinv_eq_dedupNodes`),
    the subnormalization lower bound `τ ≥ κ` (`kappa_le_polySubnormFactor_of_mul_eval_eq_one`), and
    Examples 1, 2, and 3 (`spectralExample1`, `spectralExample2`, `spectralExample3`).
- **Poisson Discretizations, QSVT Metrics, Perturbation Stability & Spectral Extension (Sections 5 & 6.4)**:
  - Closed-form eigenvalues, strict monotonicity, positive definiteness, condition numbers,
    `4(N + 1)² / π²` asymptotic scaling, normalized spectra in `(0, 1]`, and `N₁(N₁ + 1) / 2`
    symmetry degeneracy for 1D and 2D finite-difference Dirichlet Poisson matrices on interior grid
    spacing `h = 1 / (N + 1)` (`poisson1DEig_eq`, `poisson2DEig_eq`, `poisson2DCond_eq_poisson1DCond`,
    `tendsto_poisson1DCond_scaling`, `poisson2DEig_card_distinct_le_and_lt`, plus concrete `N = 4`
    and `N₁ = 16` instances).
  - Quantum-to-classical bridge for `postSelectProb` and `pureStateFidelity`, explicit 1-ancilla
    Halmos unitary block encoding of `p(A) = pHat(A) / τ` (`l2_opNorm_aeval_le_of_isQSVTPolyBounded`,
    `exists_qsvtBlockEncoding_aeval_one`), scale invariance of `qsvtFidelity`, exact compliance
    recovery `C_{QSVT} = bᵀ p̂(A) b`, relative compliance bound `|C_{QSVT} - C| / |C| ≤ E_{eig}`
    (`qsvtCompliance_rel_error_le_maxEigResidual`), state fidelity lower bounds `1 - ε² ≤ F` and
    `((1 - ε)/(1 + ε))² ≤ F` (`one_sub_sq_le_qsvtFidelity`, `div_sq_le_qsvtFidelity`), and the
    end-to-end joint-hypothesis witness (`qsvt_end_to_end_pipeline_witness`).
  - Multiplicative eigenvalue perturbation stability `λ̂_k = λ_k (1 + δ_k)` with explicit Lipschitz
    `O(η)` residual bounds and convergence to zero as `δ → 0`
    (`abs_mul_spectralCorrectedPoly_perturbedEig_sub_one_le_linear`,
    `exists_linear_bound_spectralCorrectedPoly_perturbedEig`,
    `tendsto_spectralCorrectedPoly_perturbedEig_residual_zero`).
  - Higher-degree odd Chebyshev spectral extension (`spectralExtPoly`), exact interpolation under
    nonsingularity (`mul_spectralExtPoly_eval`), preservation of existing base Chebyshev
    coefficients (`oddChebyshevEquiv_symm_spectralExtPoly_left`), and degree bound `d₀ + 2K`
    (`natDegree_spectralExtPoly_le`).

Empirical floating-point benchmark tables and QSP phase-finding numerical runs (`pyqsp`/Qiskit
timings and plotted error curves in Section 5) are numerical illustrations; their underlying
mathematical definitions, exact spectral formulas, and analytical error/fidelity/compliance bounds
are formalized in full, and subtle statement discrepancies in `arXiv:2603.03998v2` are documented
with counterexamples and amended theorems in `## Formalization Notes` and `Errata.lean`.

## Module Structure

| File | Description |
|:--- |:--- |
| `Papers/arxiv_2603_03998.lean` | Top-level umbrella exporting all modules for `arXiv:2603.03998v2` |
| `Papers/arxiv_2603_03998/Defs.lean` | Core QSVT, spectral correction, deduplication, metric, and extension definitions |
| `Papers/arxiv_2603_03998/SpectralCorrection.lean` | Proofs for Sections 2–4 (Proposition 4.2 / `prop:bound`, Gram optimality, degeneracy, Examples 1–3) |
| `Papers/arxiv_2603_03998/PoissonQSVT.lean` | Proofs for Sections 5 & 6.4 (1D/2D Poisson spectra, QSVT metrics, perturbations, extension) |
| `Papers/arxiv_2603_03998/Errata.lean` | Counterexamples and sharp amended theorems for statement discrepancies |
| `## Formalization Notes` | Collegial notes on statement discrepancies in `arXiv:2603.03998v2` |
