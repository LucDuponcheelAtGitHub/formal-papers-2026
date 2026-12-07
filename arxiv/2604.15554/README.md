# Natural Gradient Descent with Momentum (`arXiv:2604.15554v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory of natural gradient descent and functional
momentum methods (Natural Heavy-Ball, Quasi-Natural Heavy-Ball, Natural Heavy-Ball with
Functional Difference, and Natural Nesterov I & II) on parametrized function-space manifolds.

## Formalization Notes

Formalization notes for Anthony Nouy and Agustín Somacal, *"Natural gradient descent with
momentum"*, `arXiv:2604.15554v1` (https://arxiv.org/abs/2604.15554). All core definitions,
lemmas, and propositions of Sections 2–4 (Lemma 3.1, Proposition 3.1, Propositions 4.1–4.2, and
Definitions 4.1, 4.2, 4.3, 4.4, 4.5) hold as stated under standard smoothness and positivity
hypotheses (`ContDiffAt ℝ 2` on the parameterization map, positive step sizes $h_{k-1} > 0$, and
nonnegative inertial coefficients $\beta_k \ge 0$). Three minor typographical discrepancies in
illustrative example and benchmark formulas in `main.tex` (`arXiv:2604.15554v1`) are recorded
below together with Lean counterexamples and amended identities.

1. **Cross-entropy Hessian Gram integral measure (`main.tex`, Section 3.3, Example 3.1(iv),
   lines 378–382, `arXiv:2604.15554v1`)**:
   - **Printed formula**: For cross-entropy density estimation
     $\mathcal{L}(v) = -\int_{\mathcal{X}} \log(v(x))\,\mathrm{d}\mu(x)$ where the target
     distribution $\mu$ has density $u$ with respect to the reference measure $\nu$
     ($\mathrm{d}\mu = u\,\mathrm{d}\nu$, Example 2.2(iv), lines 167–173), the Hessian-induced
     Gram matrix entry is written as
     $$G^{(k)}_{ij} = \int_{\mathcal{X}} \psi^{(k)}_i(x)\,\psi^{(k)}_j(x)\,\frac{u(x)}{v(x)^2}\,\mathrm{d}\mu(x).$$
   - **Note**: Integrating $\frac{u(x)}{v(x)^2}$ against $\mathrm{d}\mu = u\,\mathrm{d}\nu$
     introduces an extra factor of $u(x)$, whereas differentiating
     $\mathcal{L}'(v)(w) = -\int_{\mathcal{X}} w(x)\frac{u(x)}{v(x)}\,\mathrm{d}\nu(x)$ (line 172)
     a second time yields integration against $\mathrm{d}\nu$ (or $\frac{1}{v(x)^2}$ against
     $\mathrm{d}\mu$).
   - **Counterexample & amended statement**:
     `Papers.arxiv_2604_15554.crossEntropyHessian_dmu_counterexample` (in
     `Papers/arxiv_2604_15554/NaturalGradient.lean`) exhibits a two-point space
     $\mathcal{X} = \mathrm{Fin}\,2$ with counting reference measure $\nu$, positive unit-mass
     target density $u = (\tfrac{1}{4}, \tfrac{3}{4})$ ($\int u\,\mathrm{d}\nu = 1$), target
     measure $\mathrm{d}\mu = u\,\mathrm{d}\nu$, and unit-mass probability density model
     $D(\theta) = (\theta_0, 1 - \theta_0)$ at $\theta_0 = \tfrac{1}{2}$
     ($\int D(\theta_0)\,\mathrm{d}\nu = 1$), for which
     $H_{\mathcal{L}}(D(\theta_0))(\psi_0, \psi_0) = 4$ while the printed $\mathrm{d}\mu$ integral
     evaluates to $\tfrac{5}{2} \neq 4$. The dominated second-directional-derivative calculus
     identity and repaired measure-change identity
     $$\int_{\mathcal{X}} \psi_i(x)\,\psi_j(x)\,\frac{1}{v(x)^2}\,\mathrm{d}\mu(x)
       = \int_{\mathcal{X}} \psi_i(x)\,\psi_j(x)\,\frac{u(x)}{v(x)^2}\,\mathrm{d}\nu(x)$$
     are proved in `Papers.arxiv_2604_15554.hasDerivAt_crossEntropyLoss_secondDeriv` and
     `Papers.arxiv_2604_15554.crossEntropyHessian_repaired_eq`.

2. **1D linear advection–diffusion exact solution (`main.tex`, Section 5.4.1, lines 1213–1217,
   `arXiv:2604.15554v1`)**:
   - **Printed formula**: For $-\mu u''(x) + u'(x) = 1$ on $\Omega = [0, 1]$ with homogeneous
     Dirichlet boundary conditions $u(0) = u(1) = 0$ ($\mu = 0.2$), line 1216 displays
     $$u(x) = -\frac{e^{1/\mu}}{e^{1/\mu} - 1} + x + e^{1/\mu} - 1.$$
   - **Note**: The displayed expression omits the $x$-dependence in $e^{x/\mu}$ and does
     not vanish at $x = 0$ or $x = 1$.
   - **Counterexample & amended statement**:
     `Papers.arxiv_2604_15554.advDiffPrintedSol_one_fifth_zero_ne_zero` (in
     `Papers/arxiv_2604_15554/NaturalNesterov.lean`) verifies that at $\mu = \tfrac{1}{5}$ the
     printed expression is nonzero at $x = 0$. The boundary-layer solution
     $$u(x) = x - \frac{e^{x/\mu} - 1}{e^{1/\mu} - 1}$$
     is proved for every $\mu > 0$ to be smooth (`contDiff_advDiffExactSol`), to satisfy the
     Dirichlet boundary conditions $u(0) = u(1) = 0$ (`advDiffExactSol_zero`,
     `advDiffExactSol_one`), and to solve $-\mu u''(x) + u'(x) = 1$ everywhere
     (`advDiffExactSol_pde`).

3. **1D nonlinear reaction–diffusion forcing sign (`main.tex`, Section 5.4.2, lines 1240–1245,
   `arXiv:2604.15554v1`)**:
   - **Printed formula**: For $A(u)(x) := -u''(x) + u(x)^3$ on $\Omega = [-1, 1]$ with Neumann
     boundary conditions $u'(-1) = u'(1) = 0$ and exact solution $u(x) = \cos(\pi x)$, line 1241
     writes the right-hand side as $f(x) = \pi^2 \cos(\pi x) - \cos^3(\pi x)$.
   - **Note**: For $u(x) = \cos(\pi x)$, $-u''(x) = \pi^2 \cos(\pi x)$, so
     $-u''(x) + u(x)^3 = \pi^2 \cos(\pi x) + \cos^3(\pi x)$ (with $+ \cos^3(\pi x)$ rather than
     $- \cos^3(\pi x)$).
   - **Counterexample & amended statement**:
     `Papers.arxiv_2604_15554.reacDiffExactSol_printed_rhs_counterexample` (in
     `Papers/arxiv_2604_15554/NaturalNesterov.lean`) shows at $x = 0$ that
     $-u''(0) + u(0)^3 = \pi^2 + 1 \neq \pi^2 - 1$, while `deriv_reacDiffExactSol_neg_one`,
     `deriv_reacDiffExactSol_one`, `reacDiffExactSol_pde_add`, and `reacDiffExactSol_pde_sub`
     establish the homogeneous Neumann boundary conditions and both repaired operator identities
     $-u''(x) + u(x)^3 = \pi^2 \cos(\pi x) + \cos^3(\pi x)$ and
     $-u''(x) - u(x)^3 = \pi^2 \cos(\pi x) - \cos^3(\pi x)$.

## Source & Attribution

- **Title**: *Natural gradient descent with momentum*
- **Author(s)**: Anthony Nouy, Agustín Somacal
- **Copyright**: Copyright © 2026 Anthony Nouy, Agustín Somacal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.15554 (`arXiv:2604.15554v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every mathematical definition, lemma, proposition, remark identity, and analytical example in
Sections 2–4 and Appendices A–C of `arXiv:2604.15554v1`, together with the analytical step-size
clipping, boundary-condition neural ansätze, and exact 1D PDE solutions in Section 5, is
formalized and proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero custom axioms or `sorry` placeholders. Empirical convergence plots and
Monte Carlo benchmark runs in Section 5 and Appendix C are numerical experiments rather than
mathematical theorem statements and lie outside the formalization scope.

## Section-to-Module Mapping

All paper-specific declarations reside in `namespace Papers.arxiv_2604_15554`:

| Paper Section (`arXiv:2604.15554v1`) | Lean Module | Key Formalized Results |
|:--- |:--- |:--- |
| Sections 2 & 3 (core carriers) | `Papers/arxiv_2604_15554/Defs.lean` | `modelClass`, `excessLoss`, `integralLoss`, `empiricalMeasure`, `empiricalLoss`, `hilbertGrad`, `natGradDir`, `natGradStep`, `manifoldGradW`, `manifoldGrad`, `paramRetraction`, `tangentRetraction` |
| Section 2 (Problem setting, Examples 2.1–2.2) | `Papers/arxiv_2604_15554/ProblemSetting.lean` | Linear subspace and shallow neural network model classes (`shallowNNMap` on $\mathbb{R}^{(n+2)k+1}$ with partial derivatives in $c, a_i, b_i, A_{ij}$), Leibniz integral differentiation (`hasFDerivAt_integralLoss`), empirical parameter gradients, and all six loss examples including Kullback–Leibler cross-entropy excess loss (`excessLoss_crossEntropyLoss_eq_toReal_klDiv`) |
| Section 3 (Sections 3.1–3.4) | `Papers/arxiv_2604_15554/NaturalGradient.lean` | Penalized Taylor optimality for GD, SPD-preconditioned GD, and Newton; Gauss–Newton decomposition (`newtonHessian_eq_gaussNewton_add_curvature`); minimum-norm optimality of over-parametrized NGD (`natGradStep_min_norm_optimality`); spectral cutoff, Tikhonov ($\varepsilon \to 0^+$ and $\varepsilon \to +\infty$), and spectral flooring regularizations; Example 3.1 Hessian Gram formulas (`posSemidef_weightedHessianGram`, `hasDerivAt_integralLoss_secondDeriv_eq_weightedHessianGram`, `hasDerivAt_crossEntropyLoss_secondDeriv`); Lemma 3.1 (`manifoldGradW_eq_starProjection_riesz`, `manifoldGrad_eq_starProjection_hilbertGrad`); Remark 3.4 one-step convergence (`natGradStep_ellipticQuad_linear_one`); Remark 3.5 Galerkin–Newton identity; Proposition 3.1 (`natGradFlowW_iff_starProjection`, `natGradFlow_hilbert_iff_starProjection`) |
| Sections 4.1–4.2, 5.1 & Appendices A–B (Definitions 4.1–4.3, Propositions 4.1–4.2) | `Papers/arxiv_2604_15554/NaturalHeavyBall.lean` | Classical Heavy-Ball ODE and discrete recurrence; continuous projected functional Heavy-Ball system; Natural Heavy-Ball (`nhbMomentum`, `nhbParamStep`, `nhbFuncStep`), least-squares projection (`nhb_leastSquares_iff`, `nhb_leastSquares_minNorm`), Quasi-Natural Heavy-Ball (`qnhbMomentum`), and Natural Heavy-Ball with Functional Difference (`nhbFdMomentum`); curvature approximation bounds `qnhb_approx_isLittleO` / `qnhb_approx_le_of_step_small` (Proposition 4.1) and `nhbFd_approx_isLittleO` / `nhbFd_approx_le_of_step_small` (Proposition 4.2), flat-manifold exactness, and curved-manifold witness |
| Sections 4.3, 5.1, 5.4 & Appendix C (Definitions 4.4–4.5) | `Papers/arxiv_2604_15554/NaturalNesterov.lean` | Classical Nesterov step; cross-Gram and functional-difference drifts (`nesterovDriftCross`, `nesterovDriftFD`); Natural Nesterov I (`nnIParamStep`, `nnIFuncStep`), Natural Nesterov II (`nnIIParamStep`, `nnIIFuncStep`, single-basepoint Riesz representation), tangent-evaluation, and Quasi-Natural Nesterov (`QNN-I`, `QNN-II`); linear-subspace coincidence (`linearSpace_all_six_variants_func_eq`) and classical Nesterov reduction; gradient norm clipping (`clippedStepSize`); Dirichlet and Neumann boundary-enforcing neural ansätze (`dirichletAnsatz`, `deriv_neumannAnsatz_boundary`) and exact 1D PDE solutions (`advDiffExactSol_pde`, `reacDiffExactSol_pde_add`) |
| Paper umbrella | `Papers/arxiv_2604_15554.lean` | Re-exports all modules of `Papers.arxiv_2604_15554` |

## Shared Prerequisite Modules

General, paper-independent finite-family Gram Moore–Penrose projection, spectral whitening,
regularized Gram inverses, and second-order parametric Gauss–Newton / Taylor calculus are
formalized in:

- `PaperLib/Optimization/FirstOrder/GramProjection.lean`
- `PaperLib/Optimization/FirstOrder/GaussNewtonCalculus.lean`

## Source Notes & Formula Discrepancies

See `## Formalization Notes` for three minor typographical discrepancies in Example 3.1(iv) and
Sections 5.4.1–5.4.2 of `arXiv:2604.15554v1`, together with compiling counterexamples and
amended identities.
