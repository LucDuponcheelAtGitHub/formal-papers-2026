# Fast Inversion of the Generalized Fisher Transformation of Correlation Matrices

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, constructions, theorems, propositions,
corollaries, and proofs in Ilya Archakov and Peter Reinhard Hansen, *"Fast inversion of the
generalized Fisher transformation of correlation matrices"* (`arXiv:2609.19028v2`).

## Source & Attribution

- **Title**: *Fast inversion of the generalized Fisher transformation of correlation matrices*
- **Author(s)**: Ilya Archakov, Peter Reinhard Hansen
- **Copyright**: Copyright © 2026 Ilya Archakov, Peter Reinhard Hansen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.19028 (`arXiv:2609.19028v2`); arXiv stat.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every declaration in `Papers/arxiv_2609_19028/` and its supporting `PaperLib/` leaves is proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero
`sorry`s and zero custom axioms. Empirical runtime benchmarks and numerical simulation tables from
the preprint are outside the scope of mathematical theorem formalization.

## Module Map

All declarations live under `namespace Papers.arxiv_2609_19028`:

- [`Defs.lean`](Papers/arxiv_2609_19028/Defs.lean): Correlation matrix carrier `CorrMat`, strictly
  lower-triangular vectorization `vecl`, symmetric reconstruction `symmWithDiag`, matrix exponential
  and logarithm (`matExp`, `matLog`), generalized Fisher transformation `gft`, variational
  objective `varObj`, log-diagonal residual `logDiagResidual`, Fréchet Hessian `hessianMat`, and
  Bregman Lyapunov function `descentLyapunov`.
- [`Variational.lean`](Papers/arxiv_2609_19028/Variational.lean): Variational characterization and
  real-analytic invertibility (Section 2, Theorem 1 and Corollary 1): $C^\omega$ smoothness,
  gradient $\nabla f(x) = \mathrm{diag}(e^{A[x; z]}) - \mathbf{1}$, positive-definite Hessian
  $H(x) \succ 0$, strict convexity, coercivity, unique minimizer $x^{\ast}(z)$, real-analyticity
  of $z \mapsto x^{\ast}(z)$, bijectivity of $\gamma : \mathcal{C}_n \to \mathbb{R}^d$, and
  real-analyticity of $\gamma^{-1}$.
- [`SpectralBounds.lean`](Papers/arxiv_2609_19028/SpectralBounds.lean): Spectral properties of $H(x)$
  (Section 3, Theorem 2): $H(x)\mathbf{1} = d$, Loewner bounds
  $\lambda_{\min}(E) I \preceq H(x) \preceq D \preceq \lambda_{\max}(E) I$, diagonally scaled
  Hessian $D^{-1/2} H(x) D^{-1/2} \preceq I$ with top eigenvalue $1$ and eigenvector
  $D^{1/2}\mathbf{1}$, condition number bounds $\kappa(H(x)) \le \kappa(E)$ and
  $\kappa(D^{-1/2} H(x) D^{-1/2}) \le \kappa(E)$, specialization at $x^{\ast}(z)$, and fixed-point
  Jacobian bound $\|I - H^{\ast}\|_2 \le 1 - \lambda_{\min}(C) < 1$.
- [`ReducedObjective.lean`](Papers/arxiv_2609_19028/ReducedObjective.lean): Scale-eliminated reduced
  objective $F(y) = n + n \log(\mathrm{tr}(e^{A[y; z]})/n)$ (Appendix Section S5): exact
  minimization of $c \mapsto f(y + c\mathbf{1})$, gradient $\nabla F$ (`hasFDerivAt_reducedObj`,
  `fderiv_reducedObj_apply`), Hessian $\nabla^2 F$ (`hasFDerivAt_gradReducedObj`,
  `reducedHessian_eq_of_normalized`), and shift invariance along $\mathbf{1}$
  (`reducedHessian_add_const`).
- [`QuadratureAndVariants.lean`](Papers/arxiv_2609_19028/QuadratureAndVariants.lean): Quadrature
  preconditioning and alternative formulations (Sections 4–6 and Supplementary Material S2, S5, S6):
  row-wise log-sum-exp residual identity, symmetric `expm1` divided differences, Fréchet derivative
  and descent of the merit function $\psi(x) = \frac{1}{2}\|\ell(x)\|^2$ under inexact Newton steps
  (`hasFDerivAt_residualMerit`, `fderiv_residualMerit_apply`, `psi_descent_of_inexact_newton`),
  reduced-Hessian exact kernel $\ker(M_{\mathrm{red}}) = \mathrm{span}(\mathbf{1})$ and bounds
  $0 \preceq H - \frac{1}{n}dd' \preceq D - \frac{1}{n}dd' \preceq \frac{n}{2} I$
  (`reducedObj_hessian_bounds`, `reducedHessian_bounds`), global $\frac{n}{2}$-Lipschitz gradient
  (`gradReducedObj_lipschitz`), quadrature preconditioner $M_r$ positivity, midpoint bound, spectral
  certificate $M_r \preceq H(x) \preceq \beta_r(\Delta) M_r$, and two-point Gauss--Legendre
  underestimation of $\exp$.
- [`AlgorithmProperties.lean`](Papers/arxiv_2609_19028/AlgorithmProperties.lean): Algebraic
  identities and fixed-point descent (Section 4, Equations (7)–(10) and Proposition 1):
  Daleckii--Krein Hessian-vector and Fréchet diagonal derivative formulas, shift equivariance,
  Fréchet derivatives of the log-diagonal residual (`hasFDerivAt_logDiagResidual`,
  `logResidualJacobian_uniqueMinimizer`) and fixed-point map (`hasFDerivAt_fixedPointMap`),
  exactness of the linear residual model along $\mathbf{1}$, trace normalization, and strict Bregman
  descent $f(x - \ell(x)) \le f(x) - \sum_i (e^{\ell_i(x)} - 1 - \ell_i(x))$ via the
  Golden--Thompson inequality.
- [`TangentPredictor.lean`](Papers/arxiv_2609_19028/TangentPredictor.lean): Off-diagonal directional
  derivative `offDiagExpDeriv` and its Daleckii--Krein representation, implicit differentiation
  $H(x^{\ast}(z)) \mathrm{D}x^{\ast}(z) = -B(z, x^{\ast}(z))$ (`fderiv_uniqueMinimizer_equation`),
  quadratic Taylor remainder bound (`uniqueMinimizer_taylor_bound`), and one-step tangent predictor
  decomposition (`tangentPredictor`, `tangentPredictor_firstOrder_decomp`) with local uniform
  perturbation bounds (`tangentPredictor_local_bounds`, `tangentPredictor_error_of_res_mul`).
- [`GlobalConvergence.lean`](Papers/arxiv_2609_19028/GlobalConvergence.lean): Global convergence,
  tangent predictor error bounds, and non-descent counterexample (Sections 4–5 and Supplementary
  Material S1, S5): global convergence of GFT-FP and $\theta$-safeguarded accelerated iterations to
  $x^{\ast}(z)$, local quadratic Newton decrease ratio
  $\frac{1}{2}\|\ell\|^2 \le \frac{1}{2}\ell' H^{\ast-1} \ell$, Taylor expansion
  $V(x) = \frac{1}{2}\|\ell(x)\|^2 + O(\|\ell(x)\|^3)$, $O(\|\Delta z\|^2)$ Taylor remainder for
  $x^{\ast}$ (`uniqueMinimizer_taylor_isBigO`, `uniqueMinimizer_taylor_isLittleO`), first-order
  tangent predictor error bounds at $x_{\mathrm{prev}}$
  (`tangentPredictor_firstOrder_error`, `tangentPredictor_firstOrder_error_precond`),
  log-determinant identity $\log \det \gamma^{-1}(z) = \mathbf{1}' x^{\ast}(z)$, and an explicit
  $3 \times 3$ symmetric matrix witness showing $H(x)\delta = -D(x)\ell(x)$ need not be a descent
  direction for $f$.

## Supporting `PaperLib` Modules

- [`PaperLib/Analysis/Matrix/SchurProduct.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Matrix/SchurProduct.lean):
  Schur product theorem (`Matrix.PosSemidef.hadamard`, `Matrix.PosDef.hadamard`) and Hadamard
  row-sum identity `(A ⊙ B) *ᵥ 1 = (A * Bᵀ).diag`.
- [`PaperLib/Analysis/Matrix/GoldenThompson.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Matrix/GoldenThompson.lean):
  Golden--Thompson trace inequality for Hermitian and real symmetric matrices
  (`Matrix.IsHermitian.re_trace_exp_add_le`, `Matrix.IsSymm.trace_exp_add_le_trace_exp_mul_exp`).

## Formalization Notes

None.
