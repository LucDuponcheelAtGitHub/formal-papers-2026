# Geometric desingularisation of the sharp-to-smooth travelling wave transition (`arXiv:2608.23489v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing Zak Sattar, *Geometric desingularisation of the sharp-to-smooth travelling wave transition* (`arXiv:2608.23489v2`).

### 1. Closed Endpoint $\varepsilon = 0$ in Theorem 1 (Section 1)

- **Compiled source statement (Theorem 1, Section 1 of `arXiv:2608.23489v2`)**:
  > For $\varepsilon \in [0, \varepsilon_0)$ with sufficiently small $\varepsilon_0$ and positive integer $n$, Eq. (1.1) admits a smooth monotone front solution connecting $u = 1$ and $u = 0$, with speed $c = \frac{1}{\sqrt{1+n}} + \varepsilon$.

- **Note**:
  Including $\varepsilon = 0$ in the half-open interval $[0, \varepsilon_0)$ yields the minimal wave speed $c = c_{\min} = \frac{1}{\sqrt{1+n}}$. At this speed, the travelling-wave solution is the sharp front `sharpFrontProfile n` (given in Section 1, Eq. (1.2) for $n = 1$, and generalised to all $n \ge 1$ in Section 2), which vanishes identically for $\eta \ge 0$ and fails differentiability at $\eta = 0$. As noted in Remark 3 (Section 2), this sharp front is piecewise $C^{0,1}$ with a derivative jump at $\eta = 0$ for $n = 1$, and $C^{0,1/n}$ with $U'(\eta) \to -\infty$ as $\eta \to 0^-$ for $n \ge 2$. In fact, no globally differentiable monotone front solution exists at $c = c_{\min}$ for any $n \ge 1$. Smooth ($C^\infty$) strictly positive monotone travelling fronts exist on the open interval $\varepsilon \in (0, \varepsilon_0)$ (indeed for all $\varepsilon > 0$).

- **Disproofs under standard Lean axioms (`Papers/arxiv_2608_23489/SharpFront.lean`)**:
  Under the standing hypothesis `hn : 1 ≤ n` (inhabited on every positive integer, e.g. $n = 1$), the following standard-Lean-axioms theorems refute smooth/differentiable front existence at $\varepsilon = 0$:
  - `Papers.arxiv_2608_23489.not_differentiableAt_sharpFrontProfile_zero`: `sharpFrontProfile n` is not differentiable at $\eta = 0$.
  - `Papers.arxiv_2608_23489.not_exists_smooth_monotone_front_at_minSpeed`: no globally differentiable antitone profile connecting $1$ to $0$ solves the travelling-wave ODE on $\{U > 0\}$ at speed `minWaveSpeed n`.
  - `Papers.arxiv_2608_23489.not_exists_antitone_isTravellingWaveODESol_minWaveSpeed`: no classical $C^2$ antitone solution of the travelling-wave ODE connecting $1$ to $0$ exists at speed `minWaveSpeed n`.
  - `Papers.arxiv_2608_23489.not_exists_isSmoothMonotoneFront_minWaveSpeed` and `Papers.arxiv_2608_23489.not_exists_isSmoothMonotonePDEFront_minWaveSpeed`: no smooth monotone front (or PDE front `IsSmoothMonotonePDEFront n (pertWaveSpeed n 0) u`) exists at $\varepsilon = 0$.

- **Adjusted formulation (`Papers/arxiv_2608_23489/SmoothTransition.lean`)**:
  - `Papers.arxiv_2608_23489.exists_smooth_monotone_front` and `Papers.arxiv_2608_23489.exists_smooth_monotone_PDE_front` prove existence of $C^\infty$ strictly decreasing monotone travelling fronts connecting $1$ to $0$ for every $n \ge 1$ and $\varepsilon > 0$.
  - `Papers.arxiv_2608_23489.thm1_sharp_to_smooth_transition` formalizes the full sharp-to-smooth transition: for every $n \ge 1$, there exists $\varepsilon_0 > 0$ such that smooth monotone PDE fronts exist for all $\varepsilon \in (0, \varepsilon_0)$, no smooth monotone PDE front exists at $\varepsilon = 0$, and at $\varepsilon = 0$ the sharp front `sharpFrontProfile n` satisfies the boundary limits, the ODE away from $\eta = 0$, and non-differentiability at $\eta = 0$.

## Source & Attribution

- **Title**: *Geometric desingularisation of the sharp-to-smooth travelling wave transition*
- **Author(s)**: Zak Sattar
- **Copyright**: Copyright © 2026 Zak Sattar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.23489 (`arXiv:2608.23489v2`); arXiv math.AP (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Verification Scope

This directory formalizes in Lean 4 (`namespace Papers.arxiv_2608_23489`) the mathematical results of Zak Sattar's paper *Geometric desingularisation of the sharp-to-smooth travelling wave transition* (`arXiv:2608.23489v2`). All definitions and proofs are verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms.

Formalized mathematical content covers every analytical section, definition, lemma, proposition, theorem, and mathematical remark of `arXiv:2608.23489v2`:

- The degenerate Fisher–KPP PDE $u_t = (u^n u_x)_x + u(1 - u^n)$, travelling-wave ODE, desingularised and shifted phase-space vector fields, and global reparametrization back to smooth travelling fronts (`Defs.lean`).
- The explicit $\varepsilon = 0$ sharp front profile, its regularity dichotomy ($C^{0,1}$ with a derivative jump at $\eta = 0$ for $n = 1$, $C^{0,1/n}$ with $U'(\eta) \to -\infty$ as $\eta \to 0^-$ for $n \ge 2$), minimal-speed uniqueness, and non-existence of globally differentiable fronts at $c = c_{\min}$ (`SharpFront.lean`).
- The $O(\varepsilon)$ outer perturbation expansion $h_1(U)$, scaling integral $\alpha(n)$, Euler Beta/Gamma closed forms, exact values for $n = 1, 2, 3$, strict monotonicity, and $\lim_{n \to \infty} \alpha(n) = 1$ (`OuterExpansion.lean`).
- The weighted blow-up hemisphere, charts $K_1, K_2, K_3$, transition homeomorphisms $\kappa_{12}, \kappa_{23}$, and integral-curve conjugacies (`BlowUpCharts.lean`).
- Construction of the singular heteroclinic orbit $\overline{\Gamma}$ across $K_1, K_2, K_3$ (Proposition 11), the separatrix $W_2^{\rm s}(Q_2^0)$, finite-time $w_2 = 0$ crossing below the separatrix, and the exit map $u_2^{\rm out}(\delta) = \alpha(n)\delta + O(\delta^{2+n})$ (`SingularOrbitK12.lean`, `SingularOrbit.lean`).
- Linearizations (Lemmas 7–9), local $C^1$ center manifold at $Q_3^+$, Lemma 10 power-series expansion, and invariant-level reduction (Proposition 12) via `PaperLib.Dynamics.CenterManifoldReduction.Localization` (`ChartLinearization.lean`, `CenterManifoldK3.lean`).
- Persistence, a priori trapping bounds, and global uniqueness up to time translation of the perturbed heteroclinic orbit connecting $Q^-$ and $Q^+$ for every $\varepsilon > 0$ (Proposition 12, `PerturbedODE.lean`, `PerturbedFlow.lean`, `PerturbedOrbit.lean`, `PerturbedUniqueness.lean`), established directly via planar shooting, trapping invariance, and backward comparison (without requiring the intermediate matched-asymptotic exit formulas $\hat{P}_1^{\rm out}$ and $\hat{P}_2^{\rm in}$).
- Theorem 1 (repaired sharp-to-smooth transition), Remark 2 (general wave-speed perturbations $c = c_{\min} + \mu(\varepsilon)$), Remark 3 (sharp vs. smooth regularity dichotomy), and Remark 4 (exact leading-edge decay $U' = -U/c + O(U^{n+1})$ and $\lim_{\eta \to +\infty} U'(\eta) = 0$) (`SmoothTransition.lean`).

**Notes on scope**:
- In Theorem 1 (Section 1), the source writes $\varepsilon \in [0, \varepsilon_0)$, whereas at the endpoint $\varepsilon = 0$ ($c = c_{\min}$) no globally differentiable monotone front exists; see `## Formalization Notes` for the endpoint disproof (`not_exists_isSmoothMonotonePDEFront_minWaveSpeed`) and the sharp statement (`thm1_sharp_to_smooth_transition`).
- Remarks 5 and 6 (Section 2.1) are prose comparisons with Sherratt's asymptotic scaling and notation conventions; numerical illustration figures (Figures 1–5) are visual illustrations not formalized as theorems.

## Module Map

| File | Summary & Key Declarations (`Papers.arxiv_2608_23489`) |
|:--- |:--- |
| [`Papers/arxiv_2608_23489.lean`](Papers/arxiv_2608_23489/) | Root export importing all 13 modules |
| [`Defs.lean`](Papers/arxiv_2608_23489/Defs.lean) | Wave speeds (`minWaveSpeed`, `pertWaveSpeed`), PDE/ODE predicates (`IsDegenerateFisherKPPSol`, `IsTravellingWaveODESol`, `IsSmoothMonotoneFront`, `IsSmoothMonotonePDEFront`), phase-space vector fields (`desingPhaseField`, `pertPhaseField2D`, `pertPhaseField`), equilibria, and `IsHeteroclinicSolUW.isSmoothMonotoneFront_reparam` |
| [`OuterExpansion.lean`](Papers/arxiv_2608_23489/OuterExpansion.lean) | Leading-order integral (`pertAlpha`, `pertAlpha_eq_gamma`, `pertAlpha_one`, `pertAlpha_two`, `pertAlpha_three`, `pertAlpha_strictMono`, `tendsto_pertAlpha_atTop`) and $O(\varepsilon)$ outer profile (`pertProfileH1`, `hasDerivAt_pertProfileH1`, asymptotics) |
| [`BlowUpCharts.lean`](Papers/arxiv_2608_23489/BlowUpCharts.lean) | Weighted blow-up (`blowUpHemisphere`, `blowUpMap`), charts (`chartK1Field`, `chartK2Field`, `chartK3Field`), transitions (`transitionK12Homeomorph`, `transitionK23Homeomorph`), equilibria, and conjugacy theorems |
| [`SharpFront.lean`](Papers/arxiv_2608_23489/SharpFront.lean) | Sharp front (`sharpFrontProfile`, `sharpHeteroclinicUW`), regularity dichotomy (`lipschitzWith_sharpFrontProfile_one_exact`, `tendsto_deriv_sharpFrontProfile_nhdsLT_atBot`, `memHolder_sharpFrontProfile`), and minimal-speed non-existence (`not_exists_smooth_monotone_front_at_minSpeed`, `not_exists_isSmoothMonotonePDEFront_minWaveSpeed`) |
| [`SingularOrbitK12.lean`](Papers/arxiv_2608_23489/SingularOrbitK12.lean) | Singular segments $\Gamma_1^\pm, \Gamma_2$ (`singularOrbitK1Minus`, `singularOrbitK1Plus`, `singularOrbitK2`), separatrix `stableSeparatrixK2`, finite-time crossing below $W_2^{\rm s}(Q_2^0)$, and `exitU2Out` |
| [`SingularOrbit.lean`](Papers/arxiv_2608_23489/SingularOrbit.lean) | Chart $K_3$ singular orbits (`singularOrbitK3Minus`, `singularOrbitK3Plus`) and Proposition 11 (`exists_singularHeteroclinicOrbit`) |
| [`ChartLinearization.lean`](Papers/arxiv_2608_23489/ChartLinearization.lean) | Jacobians, eigenvalues, and eigenvectors at $Q_1^-, P_1$ (`lemma7_equilQ1Minus_spectrum`, `lemma7_equilP1_spectrum`), $Q_2^0$ (`lemma8_equilQ2Zero_spectrum`), and $Q_3^+, P_3$ (`lemma9_equilQ3Plus_spectrum`, `lemma9_equilP3_spectrum`) |
| [`CenterManifoldK3.lean`](Papers/arxiv_2608_23489/CenterManifoldK3.lean) | Local $C^1$ center manifold (`IsLocalC1CenterManifoldQ3Plus`, `exists_local_c1_centerManifold_equilQ3Plus`), Lemma 10 (`centerManifoldQ3Plus_eps_zero_isBigO`), and Proposition 12 reduction (`exists_centerManifoldQ3Plus_invariantLevelSet_isBigO`) |
| [`PerturbedODE.lean`](Papers/arxiv_2608_23489/PerturbedODE.lean) | Autonomous ODE existence, Grönwall stability, forward/backward trapping extension, and cutoff flow (`exists_forward_sol_of_invariant`, `exists_global_cutoff_sol`) |
| [`PerturbedFlow.lean`](Papers/arxiv_2608_23489/PerturbedFlow.lean) | Trapping region `inRegionR`, invariance (`inRegionR_forward_invariant`), and convergence to $Q^+$ (`tendsto_equilQPlus_of_forward_inRegionR`) |
| [`PerturbedOrbit.lean`](Papers/arxiv_2608_23489/PerturbedOrbit.lean) | Proposition 12 existence of perturbed heteroclinic orbits for $\varepsilon > 0$ (`exists_perturbedHeteroclinicOrbit_of_pos`, `exists_perturbedHeteroclinicOrbit`) |
| [`PerturbedUniqueness.lean`](Papers/arxiv_2608_23489/PerturbedUniqueness.lean) | Proposition 12 a priori phase-space bounds (`heteroclinic_bounds_of_pos`) and global uniqueness up to translation (`unique_perturbedHeteroclinicOrbit`) |
| [`SmoothTransition.lean`](Papers/arxiv_2608_23489/SmoothTransition.lean) | Smooth front existence (`exists_smooth_monotone_front`, `exists_smooth_monotone_PDE_front`), Theorem 1 (`thm1_sharp_to_smooth_transition`), Remark 2 (`exists_smooth_monotone_front_general_speed`), Remark 3 (`regularity_dichotomy_sharp_vs_smooth`), and Remark 4 (`smoothFront_leadingEdge_decay`) |

## Building and Checking

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2608_23489
lake exe axioms --module Papers.arxiv_2608_23489
```
