# Self-Similar Smoothing of a Discontinuity by Degenerate Cross-Diffusion

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Michael C. Dallaston, *"Self-similar smoothing of a discontinuity by
degenerate cross-diffusion"* (`arXiv:2606.15228`), proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All references are to the compiled LaTeX source `article.tex`
(`arXiv:2606.15228v2`, submitted 2026-08-30, updated 2026-09-01). All counterexamples and amended
statements are formalized in [`Errata.lean`](Papers/arxiv_2606_15228/Errata.lean).

### 1. Sign of $2\log 2$ in $a_{12}$ and the Two-Term Expansion of $\delta(\epsilon)$

- **Source location**: `article.tex:286` (Eq. (21)), propagating to
  `article.tex:407` (Eq. (33a)) and `article.tex:432`.
- **Note**: From the closed-form second-order negative-$\eta$ profile $g_2(\eta)$ in Eq. (19b)
  (`article.tex:274-277`), direct differentiation gives
  $$-\left.\frac{dg_2}{d\eta}\right|_{\eta \to 0^-} = \frac{5\pi - 2 + 2\log 2}{3\sqrt{2}\pi^{3/2}},$$
  whereas `article.tex:286` (Eq. (21)) prints a minus sign on $2\log 2$:
  $\frac{5\pi - 2 - 2\log 2}{3\sqrt{2}\pi^{3/2}}$. Propagating this sign into
  $\frac{\ell_1}{2} = -\frac{1}{2a_{11}^2} - \frac{a_{12}}{a_{11}^3}$ produces
  $-\frac{4\pi - 1 - \log 2}{6}$ at `article.tex:407` (Eq. (33a), and $\delta \approx 0.206$ at
  $\epsilon = 10^{-6}$ at `article.tex:432`), whereas the consistent value from $g_2$ is
  $-\frac{4\pi - 1 + \log 2}{6}$ (giving $\delta \approx 0.189$ at $\epsilon = 10^{-6}$). Note that
  $a_{12}$ cancels identically in the two-term series for $\eta^*$ (`article.tex:412`, Eq. (33b))
  and $a_1$ (`article.tex:417`, Eq. (33c)), so those two expansions are unaffected.
- **Counterexample and formalization**:
  - `Papers.arxiv_2606_15228.erratum_a12_sign_counterexample` proves that
    `Papers.arxiv_2606_15228.negEtaG2` solves
    the exact forced linear ODE $g_2'' + \eta g_2' = -(f_1 g_1')'$ on $(-\infty, 0)$ with
    $g_2(-\infty) = g_2(0^-) = 0$ and satisfies $-\lim_{\eta \to 0^-} g_2'(\eta) = a_{12}$, with
    `a12PrintedConst < a12Const` and `deltaRepairedCoeff2 < deltaPrintedCoeff2`, and shows on the
    asymptotic witness from `Papers.arxiv_2606_15228.exists_twoTerm_inversion_witness` that the
    two-term inversion holds with `deltaRepairedCoeff2` and fails with `deltaPrintedCoeff2`.
  - `Papers.arxiv_2606_15228.erratum_delta_numerical_estimate_ten_neg_six` verifies at
    $\epsilon = 10^{-6}$ that the printed coefficient gives $\delta \in (0.205, 0.207)$ while
    `deltaRepairedCoeff2` gives $\delta \in (0.189, 0.190)$.
  - `Papers.arxiv_2606_15228.erratum_a12_and_delta_repaired` proves the repaired coefficient and
    two-term $\delta(\epsilon)$ expansion.

### 2. Sign of $a_1$ in the Near-Zero Inner Boundary Display

- **Source location**: `article.tex:169-178` (Eq. (13), boundary display following Eq. (12a–c)).
- **Note**: Substituting the near-zero expansion Eq. (11) (`article.tex:142`),
  $f(\eta) = a_0 + a_1 \eta \log|\eta| + a_2^\pm \eta + \dots$ and
  $g(\eta) = a_0 - a_1 \eta + \dots$, into $\eta = \pm\Delta\eta$ ($\Delta\eta > 0$) and into the
  scaled flux $h = f g'$ yields $g^\pm = a_0 \mp a_1 \Delta\eta$ and
  $h^\pm \to -a_0 a_1$ as $\Delta\eta \to 0^+$. Lines 173–174 instead print
  $g^\pm = a_0 \pm a_1 \Delta\eta$ and $h^\pm = a_0 a_1$.
- **Counterexample and formalization**:
  - `Papers.arxiv_2606_15228.erratum_innerBC_sign_counterexample` proves for all $a_0 > 0, a_1 > 0$
    and all $\Delta\eta > 0$ that the local expansion satisfies $f(\pm\Delta\eta) - (\pm\Delta\eta)
    f'(\pm\Delta\eta) = g(\pm\Delta\eta)$, yet $g(\Delta\eta) \ne a_0 + a_1 \Delta\eta$,
    $g(-\Delta\eta) \ne a_0 - a_1 \Delta\eta$, and $f(\pm\Delta\eta) g'(\pm\Delta\eta) \to -a_0 a_1
    \ne a_0 a_1$ as $\Delta\eta \to 0^+$.
  - `Papers.arxiv_2606_15228.erratum_innerBC_repaired` records the consistent signs $g^\pm = a_0 \mp a_1
    \Delta\eta$ and limiting flux $-a_0 a_1$.

### 3. Missing Time Factor in the Centerline Value of $u$

- **Source location**: `article.tex:193-195` (unnumbered display in Section 2.3).
- **Note**: Line 194 states $u(x_0^*, t) = v(x_0^*, t) = a_0$. Under the similarity
  ansatz $u(x, t) = t f((x - x_0^*)/t)$, $v(x, t) = g((x - x_0^*)/t)$ (Eq. (7), `article.tex:119`)
  with $f(0) = g(0) = a_0$, one has $u(x_0^*, t) = t a_0$ (so $u(x_0^*, t) \to 0$ as $t \to 0^+$),
  which differs from $a_0$ whenever $a_0 \ne 0$ and $t \ne 1$.
- **Counterexample and formalization**:
  - `Papers.arxiv_2606_15228.erratum_centerline_u_counterexample` proves $u(x_0^*, t) \ne a_0$
    whenever $a_0 = f(0) \ne 0$ and $t \ne 1$, and
    `Papers.arxiv_2606_15228.erratum_centerline_u_pde_witness` exhibits a global affine-constant
    solution of `IsIdealizedCrossDiffusionSol` witnessing $u(x_0^*, t) = t a_0 \ne a_0$.
  - `Papers.arxiv_2606_15228.erratum_centerline_u_repaired` proves $u(x_0^*, t) = t a_0$ and
    $u(x_0^*, t) / t = a_0$ for $t \ne 0$.

## Source & Attribution

- **Title**: Self-similar smoothing of a discontinuity by degenerate cross-diffusion
- **Author**: Michael C. Dallaston
- **Source**: [https://arxiv.org/abs/2606.15228](https://arxiv.org/abs/2606.15228) (`arXiv:2606.15228v2`,
  submitted 2026-08-30, updated 2026-09-01)
- **Copyright**: Copyright © 2026 Michael C. Dallaston (retained by the author under the license)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source work and this formalization are provided "as-is" without
  warranties of any kind (see Section 5 of CC BY 4.0 at
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules, and `README.md` are an
  AI-generated formalization adapted from the source preprint, translating its PDE/ODE models,
  analytical reductions, explicit special-function perturbation calculations, matching relations, and
  asymptotic series inversions into Lean 4.
- **Non-Endorsement**: No endorsement by or affiliation with the original author or copyright holder
  is implied.

## Mathematical Scope

This formalization covers every rigorous mathematical definition, PDE-to-ODE reduction, qualitative
and non-existence theorem, exact perturbation solution, implicit inner solution, Van Dyke matching
calculation, asymptotic series inversion, Section 4 flux/power-law extension, and verified source
discrepancy from `article.tex` using only standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

- **Exact and unconditional results proved in Lean**:
  - Equivalence between the idealized degenerate cross-diffusion PDE
    ($u_t = v$, $v_t = (u v_x)_x$) and the similarity ODE system ($f - \eta f' = g$,
    $-\eta g' = (f g')'$) on open subsets away from $\eta = 0$, the $t \to 0^+$ step initial
    condition limit, centerline values at $x = x_0^*$, equivalence with the first-order
    $(f, g, h)$ system, and the exact linear-constant solution.
  - Far-field linearization in terms of $\mathrm{erf}(\eta/\sqrt{2C_0})$ and near-zero singular
    structure $f = a_0 + a_1 \eta \log|\eta| + a_2^\pm \eta$, $g = a_0 - a_1 \eta$ (continuous but
    non-differentiable at $0$ when $a_1 \ne 0$).
  - Qualitative global ODE theorems on any $C^1$/positive similarity solution: strict monotonicity of
    $g$ and $f$, ordering $g < f$ on $(-\infty, 0)$ and $\epsilon < f < g$ on $(0, \infty)$,
    strict concavity of $g$ on $(-\infty, 0)$, existence of a steepest-slope apparent interface
    $\eta^* > 0$ satisfying $(\eta^*)^2 = g(\eta^*) - f(\eta^*)$ and $f'(\eta^*) = -\eta^*$,
    left-side gluing/non-comparison observations, and an unconditional proof that **no positive-speed
    moving interface** $\eta_0 > 0$ with $f, g \to 0^+$ can exist for the idealized system.
  - Explicit negative-$\eta$ perturbation hierarchy ($g_1$, $f_1$, $g_2$ via $\mathrm{erf}$ and
    $\mathrm{Ei}$), boundary limits at $-\infty$ and $0^-$, uniqueness, and exact slopes
    $a_{11} = \sqrt{2/\pi}$ and $a_{12} = (5\pi - 2 + 2\log 2)/(3\sqrt{2}\pi^{3/2})$.
  - Outer rescaled hierarchy ($f_0, f_1, g_0, g_1, g_2, g_3$) with existence and uniqueness on
    $[0, \xi_0^*)$.
  - Inner rescaling, first-integral reduction to $\hat f' = -\xi^* \log \hat f$, and global
    construction of the implicit logarithmic-integral solution $z = z_0 - (\xi^*)^{-1}\mathrm{li}(\hat f)
    = z_0 - (\xi^*)^{-1}\mathrm{Ei}(\log \hat f)$ on $\mathbb{R}$.
  - Van Dyke inner-outer matching equations, automatic cancellation of the $(\xi_0^* - \xi)^{-1}$
    pole, and rigorous $\epsilon \to 0^+$ asymptotic inversion for $\delta(\epsilon)$, $\eta^*(\epsilon)$,
    and $a_1(\epsilon)$ (showing $a_{12}$ cancels identically in $\eta^*$ and $a_1$), alongside
    concrete joint non-vacuity witnesses.
  - Exact PDE-to-ODE similarity reduction and affine-constant global witness for the Section 4
    $\phi(v)\partial_x u$ cross-diffusion extension ($u_t = v$, $v_t = (u v_x + \phi(v) u_x)_x$),
    and exact positive moving-interface traveling-wave solution for the power-law modification
    $u_t = v$, $v_t = (u^m v_x)_x$ with $0 < m < 1$ and speed $\dot x^* = \frac{1-m}{m} U_0^m$.
  - Compiling counterexamples and amended theorems for three verified mathematical discrepancies
    (see `## Formalization Notes`).
- **Outside the formalization scope** (not proved as theorems in the source paper itself):
  - Numerical MATLAB finite-volume PDE simulations and AUTO-07p boundary-value continuation curves
    (Sections 2.2–2.3 and 3.4).
  - Global existence of exact BVP solutions to the nonlinear similarity ODE system for arbitrary
    $\epsilon \in (0, 1)$, and rigorous remainder estimates justifying that exact BVP solutions
    satisfy the formal matched asymptotic expansions as $\epsilon \to 0^+$.

## Module Mapping

| Source Section / Equations | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1, Eq. (1), (3a–b), (5), (6); Section 2.1–2.3, Eq. (7)–(9), (12a–c); Section 4, $\phi(v) u_x$ extension, Eq. (36) | [Defs.lean](Papers/arxiv_2606_15228/Defs.lean) | `IsIdealizedCrossDiffusionSol`, `IsCrossDiffusionFluxExtSol`, `IsSimilarityOdeSol`, `isIdealizedCrossDiffusionSol_similarity_iff`, `isCrossDiffusionFluxExtSol_similarity_iff`, `hasStepInitialCondition_of_hasSimilarityFarField`, `isSimilarityOdeSolOn_iff_isFirstOrderSimSolOn`, `powerLawTravelingWave_solves_pde` |
| Abstract, Section 1, Sections 2.1–2.3, Eq. (10)–(11) | [SimilarityStructure.lean](Papers/arxiv_2606_15228/SimilarityStructure.lean) | `farFieldLinearG`, `eq_farFieldLinearG_of_ode`, `nearZeroF`, `nearZeroG`, `isSimilarityOdeSol_piecewise_glue`, `similarity_strictAnti_g`, `similarity_exists_apparentInterface`, `no_positive_moving_interface`, `no_positive_moving_interface_pde` |
| Section 3.1, Eq. (16)–(21) | [NegativeAsymptotics.lean](Papers/arxiv_2606_15228/NegativeAsymptotics.lean) | `negative_perturbation_hierarchy`, `negEtaG1`, `negEtaF1`, `negEtaG2`, `a11Const`, `a12Const`, `eq_negEtaG1_of_ode`, `eq_negEtaG2_of_ode`, `tendsto_neg_deriv_negEtaG2_nhdsLT_zero` |
| Section 3.3, Eq. (30)–(33c) | [MatchingAndSeries.lean](Papers/arxiv_2606_15228/MatchingAndSeries.lean) | `innerOuter_log_expansion`, `outer_f1_div_f0_eq`, `matching_eq_iff`, `etaTwoTermCoeff_simplify`, `isLittleO_twoTerm_inversion_delta`, `isLittleO_twoTerm_inversion_etaStar`, `isLittleO_twoTerm_inversion_a1`, `exists_twoTerm_inversion_witness` |
| Sections 3.2–3.4, Eq. (22)–(29), (33a–c), (35) | [OuterAndInner.lean](Papers/arxiv_2606_15228/OuterAndInner.lean) | `IsOuterRescaledSolOn`, `outerF0`–`outerG3`, `eq_outerG3_of_ode`, `IsInnerOdeSolOn`, `isInnerOdeSol_reduction`, `innerF`, `innerG`, `hasDerivAt_innerF`, `isInnerOdeSolOn_innerF_innerG`, `deltaTwoTerm_explicit`, `etaStarTwoTerm_explicit`, `a1TwoTerm_explicit`, `outerNumericalFit_eq` |
| Statement Discrepancies & Repairs | [Errata.lean](Papers/arxiv_2606_15228/Errata.lean) | `erratum_a12_sign_counterexample`, `erratum_a12_and_delta_repaired`, `erratum_delta_numerical_estimate_ten_neg_six`, `erratum_innerBC_sign_counterexample`, `erratum_innerBC_repaired`, `erratum_centerline_u_counterexample`, `erratum_centerline_u_repaired` |
| Umbrella Re-Export | [arxiv-2606.15228.lean](Papers/arxiv_2606_15228/) | Re-exports all six submodules |

## Routine Notation Notes

A few minor typographical slips in the source LaTeX are harmonized silently in the main definitions:
- `article.tex:157` writes $h(\eta) = u(\eta) v'(\eta)$ and `article.tex:161-162` writes $f$ in place of $f^\pm$ (`Papers.arxiv_2606_15228.IsFirstOrderSimSolOn` uses $h = f g'$ and $f$ uniformly on each branch).
- `article.tex:249` (Eq. (17)) writes $1 + \delta f_1(\eta) + \delta f_2(\eta) + \ldots$ instead of $1 + \delta f_1(\eta) + \delta^2 f_2(\eta) + \ldots$ (`Papers.arxiv_2606_15228.negative_perturbation_hierarchy` uses $\delta^2 f_2$).
- `article.tex:317` (Eq. (23d)) writes $\left.\frac{df_0}{d\xi}\right|_{\xi=\xi^*}$ for evaluation at $\xi = \xi_0^*$ (both coincide since $f_0$ is affine).
- `article.tex:438` writes $0 < \eta < \eta_0$ for $0 < \eta < \eta^*$, and `article.tex:440` (Eq. (35)) writes $1 - \delta + \delta^2 \sqrt{2/\pi} \log(1 - \eta/\eta^*)$ as a numerical-fit approximation where `outerG0 + δ outerG1 + δ^2 outerG2` evaluates to $1 - \delta + \delta \eta^* \sqrt{2/\pi} \log(1 - \eta/\eta^*)$ (`Papers.arxiv_2606_15228.outerNumericalFit_eq`).
- `article.tex:487` writes $\dot x_0^* = (1 - m) A^m / m$ using $A$ in place of $U_0$ from line 485 (`Papers.arxiv_2606_15228.powerLawTravelingWave_solves_pde` uses $U_0$).
