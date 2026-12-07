# Kinetic-based regularization: Learning spatial derivatives and PDE applications (`arXiv:2603.06380v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (with standard Lean axioms `propext`, `Classical.choice`, and
`Quot.sound`) of Abhisek Ganguly, Santosh Ansumali, and Sauro Succi, *Kinetic-based
regularization: Learning spatial derivatives and PDE applications*.

## Source & Attribution

- **Title**: *Kinetic-based regularization: Learning spatial derivatives and PDE applications*
- **Author(s)**: Abhisek Ganguly, Santosh Ansumali, Sauro Succi
- **Copyright**: Copyright © 2026 Abhisek Ganguly, Santosh Ansumali, and Sauro Succi (retained under
  CC BY 4.0).
- **Source**: [https://arxiv.org/abs/2603.06380](https://arxiv.org/abs/2603.06380)
  (`arXiv:2603.06380v1`, submitted 2026-03-06, `math.NA`; compiled source in
  `iclr2026_conference.tex`).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legal code:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2603_06380.lean`,
  `Papers/arxiv_2603_06380/*.lean`) and companion `README.md` (`## Formalization Notes`) are an
  AI-generated mathematical formalization adapted from the source preprint, translating and
  formalizing its mathematical definitions, derivations, algorithms, benchmark test functions, error
  metrics, non-uniform finite-difference convergence bounds, and conservative PDE discretizations
  into Lean 4.
- **Non-Endorsement Notice**: No endorsement by or affiliation with the original authors or
  copyright holders is implied.

## Scope & Overview

This formalization covers the formal mathematical definitions, analytical derivations, algebraic
identities, benchmark test functions, error metrics, finite-difference convergence bounds, and
conservative finite-volume/MacCormack/Roe PDE discretizations from the compiled LaTeX source
(`iclr2026_conference.tex`, `arXiv:2603.06380v1`), verified under
standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`.

As detailed in `## Formalization Notes` below, three printed formula expressions in Appendix A.1–A.3 of
`iclr2026_conference.tex` (`arXiv:2603.06380v1`)—namely the unrepaired second-order correction
expression in Lemma A.1.1 (`\label{eq:new_2nd_corr}`, Eq. (6), lines 274–301) and Algorithm 1
(`\label{alg:kbr_explicit}`, lines 305–339), the literal explicit Laplacian and gradient expressions
in Appendix A.2 (Eqs. (12)–(13) at lines 378–390, Eq. (18) at lines 424–432, and Algorithm 2
`\label{alg:kbr_explicit_derivative}` at lines 434–481), and the transposed right-hand side display
vector $B$ in Appendix A.3 (lines 500–515)—diverge from exact quadratic reproduction as printed and
are formalized via explicit Gaussian-kernel counterexamples together with their sharp repaired
formulas and all downstream theorems.

- **Formalized mathematical content**:
  - $D$-dimensional, 1D, and 2D local quadratic models, exact Fréchet/gradient/Hessian identities,
    and Kronecker-delta summation forms (`QuadraticModel`).
  - Discrete moment consistency, second-moment bias variance identities, and existence and
    uniqueness of the Gaussian KBR Lagrange multiplier on the open convex hull of any non-constant
    stencil (`KernelMoments`).
  - Original KBR second-order self-correction bias, Gaussian-kernel counterexamples to the literal
    printed Eq. (6) and Algorithm 1 expressions, the repaired Lemma A.1.1 exact second-order
    reproduction theorem (`kbrExactSecondOrder_quadratic` and
    `kbrExactSecondOrder_quadratic_stencil`), Algorithm 1 quadratic residual analysis, and joint
    non-vacuity witnesses (`SecondOrderCorrection`).
  - Repaired explicit Laplacian and gradient extraction schemes, Gaussian-kernel counterexamples to
    the literal printed explicit formulas, coordinate-centering equivalence, end-to-end coupling
    with `kbrExactSecondOrder` on unseen points, exact equivalence with 3-point non-uniform FD and
    second-/first-order `C³` convergence bounds, and all-Gaussian joint witnesses
    (`ExplicitScheme`).
  - 1D and 2D implicit KBR linear systems, universal non-singularity of the 1D Gaussian KBR
    implicit matrix proved via Rolle's theorem and Vandermonde factorization, exact equivalence with
    3-point non-uniform FD and second-/first-order `C³` convergence bounds, Gaussian-kernel
    counterexamples to the transposed display right-hand side in Appendix A.3, and a positive
    normalized 6-point 2D Gaussian KBR witness (`ImplicitScheme`).
  - Camel and Rastrigin benchmark functions (positivity/nonnegativity, unit integral of the Camel
    density over $\mathbb{R}^D$, smoothness, and derivatives), normalized RMSE and shock-capturing
    metrics, non-uniform 3-point finite-difference convergence orders ($\mathcal{O}(h_- h_+)$ for
    $\phi'$ and $\mathcal{O}(\max(h_-, h_+))$ for $\phi''$ with cubic sharpness), Burgers'
    Riemann Lax shock, standard MacCormack and KBR-MacCormack discrete mass balances, 1D Euler
    bridges, Sod shock tube admissibility, and KBR-Roe discrete conservation (`BenchmarksAndPDE`).
- **Empirical & simulation scope note**: Empirical neural-network (DNN/PINN) training curves,
  hyperparameter sweeps, floating-point simulation plots, and numerical benchmark tables reported in
  Section 3 and Appendix A.4 are computational experiments rather than mathematical theorems and are
  not executed inside Lean.
- **Extracted reusable `PaperLib` modules**: General non-uniform 3-point finite-difference
  convergence theory (`PaperLib.NumericalAnalysis.FiniteDifference.NonuniformThreePoint`) and
  1D ideal-gas compressible Euler & Roe Riemann solver theory
  (`PaperLib.NumericalAnalysis.FiniteVolume.Euler1DRoe`) are formalized in `PaperLib/` and
  recalled 1-to-1 in `BenchmarksAndPDE.lean`.

## Formalization Notes

Three printed formula expressions in Appendix A.1–A.3 of
`iclr2026_conference.tex` (`arXiv:2603.06380v1`) diverge from
exact quadratic reproduction as written. For each item below, the formalization proves explicit
zero-`sorry` counterexamples under standard Lean axioms on genuine real-number and radial Gaussian
KBR kernel carriers (`gaussianKBRWeight` with `0 < θ` and converged Lagrange multipliers)
satisfying the paper's standing assumptions, together with standing-hypothesis non-vacuity
witnesses and sharp repaired theorems.

### 1. Exact Second-Order Correction: Evaluation Point, Sign, and Training Stencil (Appendix A.1, Lemma A.1.1, Eq. (6), Proof Lines 296–300, and Algorithm 1)

- **Source location**: `iclr2026_conference.tex` (`arXiv:2603.06380v1`),
  Appendix A.1, Lemma A.1.1 (`\label{eq:new_2nd_corr}`,
  lines 274–281), its proof (lines 283–301), and Algorithm 1 (`\label{alg:kbr_explicit}`,
  lines 305–339).
- **Mathematical analysis**:
  1. In Eq. (6) (line 278), proof line 297, and Algorithm 1 (line 331), the numerator inside the
     correction sum evaluates the first-order predictor at the test point $\phi^{(1)}(x)$ instead of
     at each training point $\phi^{(1)}(x_i)$. For a quadratic polynomial $\phi(t) = a + b t + c t^2$,
     $\phi(x_i) - \phi^{(1)}(x) = b(x_i - x) + c(x_i^2 - x^2 - \Theta(x))$, which leaves an
     uncanceled linear term proportional to $b$ and does not simplify to $-c\,\Theta(x_i)$. In proof
     line 298, the expansion $\phi(x_i) - \phi^{(1)}(x) = c\bigl(x_i^2 - (x_i^2 + \Theta(x_i))\bigr)$
     corresponds to $\phi(x_i) - \phi^{(1)}(x_i)$ rather than $\phi(x_i) - \phi^{(1)}(x)$.
  2. Eq. (6) (lines 277–278) subtracts the correction sum,
     $\hat{\phi}^{(2)}(x) = \phi^{(1)}(x) - \Theta(x)\sum_i \frac{\phi(x_i) - \phi^{(1)}(x)}{\Theta(x_i)} P(\|\tilde{\xi}_i\|,\theta)$,
     and proof line 298 simplifies $\frac{x_i^2 - (x_i^2 + \Theta(x_i))}{\Theta(x_i)}$ to $+1$ instead
     of $-1$. With training-point predictions $\phi^{(1)}(x_i)$ in the numerator, subtraction yields
     $\phi(x) + 2c\,\Theta(x)$ rather than $\phi(x)$ (Algorithm 1 line 334 instead adds the
     correction term, while still using $\phi^{(1)}(x)$ and test-point weights in $\Theta(x_i)$,
     making it exact for even quadratics $a + c x^2$ when $\Theta(x_i) \neq 0$, but not when $b \neq 0$).
  3. Furthermore, if training predictions $\phi^{(1)}(x_i)$ and variances $\Theta(x_i)$ are formed
     using nonnegative first-moment-consistent weights on the *same* stencil $\{x_i\}$, then
     $\Theta(x_i) = 0$ at the minimum and maximum stencil nodes
     (`Papers.arxiv_2603_06380.secondMomentError_eq_zero_of_isFirstMomentConsistent_of_nonneg_of_forall_le`
     and
     `Papers.arxiv_2603_06380.secondMomentError_eq_zero_of_isFirstMomentConsistent_of_nonneg_of_forall_ge`),
     and strictly positive weights cannot achieve first-moment consistency at extremal nodes
     (`Papers.arxiv_2603_06380.not_isFirstMomentConsistent_of_pos_at_min`,
     `Papers.arxiv_2603_06380.not_isFirstMomentConsistent_of_pos_at_max`). Consequently, using
     strictly positive Gaussian KBR weights with $\Theta(x_i) \neq 0$ at every active node requires
     either an extended training stencil $y$ whose open convex hull contains all active nodes
     $x_i$, or signed first-moment-consistent training weights on $x$.
- **Lean 4 counterexamples (all-Gaussian KBR weights, `SecondOrderCorrection.lean`)**:
  - `Papers.arxiv_2603_06380.not_lemma_A_1_1_literal`: direct negation of the universally
    quantified literal Lemma A.1.1 statement (`\label{eq:new_2nd_corr}`, lines 274–281) under all
    standing hypotheses (`0 < θ`, `x₀ ∉ {x_i}`, converged Lagrange multiplier
    `IsFirstMomentConsistent x (gaussianKBRWeight x θ xTilde) x₀`, and nonzero
    `secondMomentError x P (x i)`).
  - `Papers.arxiv_2603_06380.kbrPaperEq6_counterexample_testvar_sq`: on `x = ![0, 2]`, `θ = 1`,
    unseen `x₀ = 1 / 2`, literal Eq. (6) with test-weight variances `secondMomentError x P (x i)`
    yields `7 / 4 ≠ 1 / 4` on $\phi(t) = t^2$.
  - `Papers.arxiv_2603_06380.kbrPaperEq6_counterexample_sq`: on `x = ![0, 2]` inside
    `y = ![-2, 0, 2, 4]`, `θ = 1`, unseen `x₀ = 1 / 2`, literal Eq. (6) with extended-stencil
    Gaussian training variances yields `1 ≠ 1 / 4` on $\phi(t) = t^2$.
  - `Papers.arxiv_2603_06380.kbrPaperEq6_counterexample_linear`: on `x = ![0, 2]` inside asymmetric
    `y = ![-1, 0, 2, 10]`, `θ = 1`, `x₀ = 1 / 2`, literal Eq. (6) with extended-stencil Gaussian
    training variances satisfies `< 1 / 2` (hence `≠ 1 / 2`) on $\phi(t) = t$.
  - `Papers.arxiv_2603_06380.kbrPaperEq6_counterexample_testvar_linear`: on `x = ![0, 1, 2]`,
    `θ = 1 / Real.log 2`, `xTilde = 0`, unseen `x₀ = 2 / 5`, literal Eq. (6) with test-weight
    variances yields `298 / 429 ≠ 2 / 5` on $\phi(t) = t$.
  - `Papers.arxiv_2603_06380.kbrPaperSignErr_counterexample_sq`: on `x = ![0, 2]`,
    `y = ![-2, 0, 2, 4]`, `θ = 1`, `x₀ = 1 / 2`, subtracting with $\phi^{(1)}(x_i)$ yields
    `7 / 4 ≠ 1 / 4` on $\phi(t) = t^2$.
  - `Papers.arxiv_2603_06380.kbrAlgOne_linear_counterexample`: on `x = ![0, 1, 2]`,
    `θ = 1 / Real.log 2`, `xTilde = 0`, unseen `x₀ = 2 / 5`, literal Algorithm 1 yields
    `226 / 2145 ≠ 2 / 5` on $\phi(t) = t$.
- **Repaired statements and non-vacuity witnesses**:
  Replacing $\phi^{(1)}(x)$ with $\phi^{(1)}(x_i)$ (and $\Theta(x_i)$ with the training-point
  second-moment error at $x_i$, nonzero at active nodes) and adding the correction term
  (equivalently subtracting with numerator $\phi^{(1)}(x_i) - \phi(x_i)$):
  $$\hat{\phi}^{(2)}(x) = \phi^{(1)}(x) + \Theta(x) \sum_i \frac{\phi(x_i) - \phi^{(1)}(x_i)}{\Theta(x_i)} P(\|\tilde{\xi}_i\|, \theta)$$
  reproduces every quadratic polynomial $\phi(t) = a + b t + c t^2$ identically
  (`Papers.arxiv_2603_06380.kbrExactSecondOrder_quadratic`,
  `Papers.arxiv_2603_06380.kbrExactSecondOrder_quadratic_stencil`,
  `Papers.arxiv_2603_06380.kbrExactSecondOrder_eq_sub`), with joint non-vacuity witnesses
  `Papers.arxiv_2603_06380.kbrExactSecondOrder_gaussian_witness` and
  `Papers.arxiv_2603_06380.kbrExactSecondOrder_singleStencil_witness`.

### 2. Explicit Derivative Scheme: Laplacian Difference and Gradient Offset (Appendix A.2, Eqs. (12)–(13), Eq. (18), and Algorithm 2)

- **Source location**: `iclr2026_conference.tex` (`arXiv:2603.06380v1`),
  Appendix A.2, Eqs. (12)–(13) (lines 379–390), Eq. (18) (lines 424–432),
  and Algorithm 2 (`\label{alg:kbr_explicit_derivative}`, lines 463–476).
- **Mathematical analysis**:
  1. Line 380 (Eq. (12)) writes $\phi^{(0)}(x_0) - \phi^{(1)}(x_0) = c\,\Theta(x_0)$ and deduces
     in Eq. (13) (line 384) and Algorithm 2 (line 463) that
     $\phi''(x_0) = \frac{2}{\Theta(x_0)}[\phi^{(0)}(x_0) - \phi^{(1)}(x_0)]$. However,
     subtracting Eq. (16) from Eq. (15) yields Eq. (17) (line 417):
     $\phi^{(0)}(x_0) - \phi^{(1)}(x_0) = b(\hat{x}_0 - x_0) + c\bigl(\Theta^{(0)}(x_0) - \Theta(x_0)\bigr)$,
     so $\frac{2}{\Theta(x_0)}[\phi^{(0)}(x_0) - \phi^{(1)}(x_0)]$ differs from $2c$ whenever
     $b(\hat{x}_0 - x_0) \neq 0$ or $\Theta^{(0)}(x_0) \neq 2\Theta(x_0)$. (Likewise, substituting
     a known $\phi(x_0)$ into $\phi^{(0)}(x_0) - \phi(x_0)$ retains $b(\hat{x}_0 - x_0)$ and
     $\Theta^{(0)}(x_0)$, whereas $\phi^{(1)}(x_0) - \phi(x_0) = c\,\Theta(x_0)$.)
  2. Solving Eq. (17) for $b$ yields
     $b = \frac{1}{\hat{x}_0 - x_0}\bigl(\phi^{(0)}(x_0) - \phi^{(1)}(x_0) - \frac{\phi''(x_0)}{2}[\Theta^{(0)}(x_0) - \Theta(x_0)]\bigr)$.
     Because Eq. (14) (line 397) gives $\phi'(x_0) = b + 2c x_0 = b + \phi''(x_0)\,x_0$, Eq. (18)
     (lines 424–432) and Algorithm 2 (lines 468–475) compute $b = \phi'(0)$ and omit the shift
     $+\phi''(x_0)\,x_0$.
- **Lean 4 counterexamples (radial Gaussian KBR weights, `ExplicitScheme.lean`)**:
  On `x = ![0, 1, 2]`, `θ = 1`, `x₀ = 1 / 2` with uncorrected radial Gaussian weights
  `P₀ = gaussianKBRWeight x 1 (1 / 2)` (`weightSum P₀ = 1`, `1 / 2 < firstMoment x P₀`) and
  converged Gaussian weights `P = gaussianKBRWeight x 1 xTilde`:
  - `Papers.arxiv_2603_06380.explicitLaplacianPaperLiteral_counterexample_linear`: for $\phi(t) = t$,
    the literal Laplacian formula is strictly positive (`0 < ...`), hence `≠ 0`.
  - `Papers.arxiv_2603_06380.explicitLaplacianPaperLiteral_counterexample_sq`: for $\phi(t) = t^2$,
    the literal Laplacian formula is strictly less than `2` (`< 2`), hence `≠ 2`.
  - `Papers.arxiv_2603_06380.explicitGradientPaperLiteral_counterexample_sq`: for $\phi(t) = t^2$ at
    $x_0 = 1/2$, even given the exact second derivative `2`, the literal gradient formula yields
    `0 ≠ 1 = deriv (fun t ↦ t ^ 2) (1 / 2)`.
- **Repaired statements and non-vacuity witnesses**:
  1. Using $\phi^{(1)}(x_0) - \hat{\phi}^{(2)}(x_0)$ (or known $\phi(x_0)$ in place of
     $\hat{\phi}^{(2)}(x_0)$), $\phi''(x_0) = \frac{2}{\Theta(x_0)}\bigl(\phi^{(1)}(x_0) - \hat{\phi}^{(2)}(x_0)\bigr)$
     recovers $2c$ (`Papers.arxiv_2603_06380.explicitLaplacian_quadratic_eq_secondDeriv` and
     `Papers.arxiv_2603_06380.explicitLaplacian_kbrExactSecondOrder_quadratic`).
  2. Adding $+\phi''(x_0)\,x_0$ (or equivalently evaluating in shifted coordinates centered at
     $x_0 = 0$) recovers $\phi'(x_0) = b + 2c x_0$ (`Papers.arxiv_2603_06380.explicitGradient_quadratic_eq_deriv`,
     `Papers.arxiv_2603_06380.explicitGradientCentered_eq_explicitGradient`,
     `Papers.arxiv_2603_06380.explicitGradient_kbrExactSecondOrder_quadratic`,
     `Papers.arxiv_2603_06380.explicitScheme_gaussian_witness`, and
     `Papers.arxiv_2603_06380.explicitScheme_kbrExactSecondOrder_gaussian_witness`).

### 3. Implicit Derivative Scheme: Transposed Perturbation Entries in Display Vector `B` (Appendix A.3, Lines 500–515)

- **Source location**: `iclr2026_conference.tex` (`arXiv:2603.06380v1`),
  Appendix A.3, displayed linear system `A X = B` (lines 500–515) versus
  Algorithm 3 (`\label{alg:kbr_implicit_matrix}`, lines 542–559).
- **Mathematical analysis**:
  In lines 501–505, row 2 of `A` evaluates moments using $\tilde{\xi}^-_i$ and row 3 using
  $\tilde{\xi}^+_i$, whereas lines 512–514 write `B = [\hat{\phi}(x_0), \hat{\phi}^+(x_0), \hat{\phi}^-(x_0)]^T`
  with the second and third entries transposed. Algorithm 3 (lines 544–558) orders both `A` and `B`
  consistently as `(center, -, +)`.
- **Lean 4 counterexamples (perturbed Gaussian KBR weights, `ImplicitScheme.lean`)**:
  On `x = ![0, 1, 2]` with `θ = 1`, `ε = 1 / 40 = 0.025 * √1`, and perturbed `gaussianKBRWeight` rows:
  - `Papers.arxiv_2603_06380.implicitRHSPaperSwapped_counterexample`: at `x₀ = 1` (`xTilde = 1`),
    `A.det ≠ 0` and `IsFirstMomentConsistent x P 1`, yet solving `A X = B_swapped` for
    $\phi(t) = t$ yields `X 1 = -1 ≠ 1`.
  - `Papers.arxiv_2603_06380.implicitRHSPaperSwapped_offCenter_gaussian_counterexample`: at unseen
    `x₀ = 1 / 2` with the unique converged Lagrange multiplier `xTilde`, `A.det ≠ 0` yet
    `A⁻¹ *ᵥ B_swapped ≠ ![0, 1, 0]`.
- **Repaired statements and non-vacuity witnesses**:
  With `B = [\hat{\phi}(x_0), \hat{\phi}^-(x_0), \hat{\phi}^+(x_0)]^T` matching `A` and
  Algorithm 3, solving $AX = B$ when $\det A \neq 0$ recovers $[a, b, c]^T$, $\phi'(x_0)$, and
  $\phi''(x_0)$ identically (`Papers.arxiv_2603_06380.implicitCoeffs1D_quadratic`,
  `Papers.arxiv_2603_06380.implicitGradient1D_quadratic`,
  `Papers.arxiv_2603_06380.implicitLaplacian1D_quadratic`,
  `Papers.arxiv_2603_06380.det_gaussianImplicitMatrix1D_ne_zero`, and
  `Papers.arxiv_2603_06380.implicitScheme1D_gaussian_witness`).

## Section-to-Module Mapping

All paper declarations live in `namespace Papers.arxiv_2603_06380` and are re-exported by
[`Papers/arxiv_2603_06380.lean`](Papers/arxiv_2603_06380/).

| Source Section (`iclr2026_conference.tex`) | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Section 2 (Methodology, Eq. (1)–(2)) & Appendix A.3 (2D Formulation) | [`QuadraticModel.lean`](Papers/arxiv_2603_06380/QuadraticModel.lean) | `quadraticField`, `hasFDerivAt_quadraticField`, `gradient_quadraticField_of_isSymm`, `kronecker_firstPartial_identity`, `secondPartial_quadraticField`, `quadratic1D`, `quadratic2D` |
| Appendices A.1–A.3 (Moment consistency & Gaussian KBR weights) | [`KernelMoments.lean`](Papers/arxiv_2603_06380/KernelMoments.lean) | `weightSum`, `firstMoment`, `secondMomentError`, `IsFirstMomentConsistent`, `kbrWeightedSum`, `gaussianKBRWeight`, `existsUnique_lagrangeMultiplier_gaussianKBRWeight` |
| Appendix A.1 (Exact Second-Order KBR, Lemma A.1.1, Eq. (6), Alg. 1) | [`SecondOrderCorrection.lean`](Papers/arxiv_2603_06380/SecondOrderCorrection.lean) | `kbrOrigSecondOrder`, `kbrExactSecondOrder`, `kbrExactSecondOrder_quadratic`, `kbrExactSecondOrder_gaussian_witness`, `kbrExactSecondOrder_singleStencil_witness`, `kbrAlgOne_quadratic_residual`, `not_lemma_A_1_1_literal`, `kbrPaperEq6_counterexample_sq` |
| Section 2, Section 3 (line 150), & Appendix A.2 (Explicit derivative scheme, Alg. 2) | [`ExplicitScheme.lean`](Papers/arxiv_2603_06380/ExplicitScheme.lean) | `explicitLaplacian`, `explicitGradient`, `explicitGradientCentered_eq_explicitGradient`, `explicitLaplacian_kbrExactSecondOrder_quadratic`, `explicitGradient_kbrExactSecondOrder_quadratic`, `explicitGradient_error_le`, `explicitLaplacian_error_le`, `explicitScheme_kbrExactSecondOrder_gaussian_witness` |
| Section 3 (line 150) & Appendix A.3 (Implicit 1D & 2D derivative schemes, Alg. 3) | [`ImplicitScheme.lean`](Papers/arxiv_2603_06380/ImplicitScheme.lean) | `implicitMatrix1D`, `implicitCoeffs1D_quadratic`, `det_gaussianImplicitMatrix1D_ne_zero`, `implicitGradient1D_gaussian_error_le`, `implicitLaplacian1D_gaussian_error_le`, `implicitScheme1D_gaussian_witness`, `gaussianUnnorm2D_eq_gaussianKernel`, `gaussianKBRWeight2D`, `implicitMatrix2D`, `implicitGradient2D_quadratic_eq_gradient`, `implicitScheme2D_gaussian_witness` |
| Section 3 & Appendix A.4 (Test functions, FD orders, error metrics, Burgers/Euler PDEs) | [`BenchmarksAndPDE.lean`](Papers/arxiv_2603_06380/BenchmarksAndPDE.lean) | `camelFunction`, `integral_camelFunction_eq_one`, `rastriginFunction`, `normalizedMaxRMSE`, `totalVariationWindow`, `nonUniformFD1_error_le`, `nonUniformFD2_error_le`, `macCormackUniformStep`, `sum_zmod_macCormackUniformStep`, `kbrMacCormackUniformStep`, `euler1DFlux`, `sodShockInit`, `roeFlux`, `kbrRoeFlux`, `sum_Icc_conservativeUpdate_kbrRoe` |
