# Stabilized Corrections for Mixed Precision Runge–Kutta Methods (`arXiv:2607.10967`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization (with standard axioms `propext`, `Classical.choice`, `Quot.sound` and no
`sorry`) of the mathematical framework, singly diagonally implicit Runge–Kutta (SDIRK) schemes,
mixed-precision correction analysis, Fourier spectral PDE models, and hardware compute-roof
calculations in:

> César Herrera, John Driscoll, Sigal Gottlieb, Zachary J. Grant, Tej Sai Kakumanu, and Andrew
> Christlieb, *"Performance Evaluation of Stabilized Corrections for Mixed Precision Runge--Kutta
> Methods"*, `arXiv:2607.10967` (`math.NA`, publication date 2026-08-25).

## Formalization Notes

None.

All compiled mathematical definitions, Runge–Kutta Butcher tableaus (`SDIRK2`, `SDIRK3`,
`SDIRK4`), error-mitigation statements, fixed-point and stabilized correction identities, PDE test
problem specifications, and hardware compute-roof formulas in
`conference_101719.tex` (publication date `2026-08-25`, strictly
before `\end{document}` and excluding `\begin{comment}` and `%`-commented draft material) hold
as stated under the paper's standing assumptions.

Formalization notes:
- Section 2.1 displays the coefficient matrices $\mathbf{A}$ and weight vectors $\mathbf{b}$ for
  `SDIRK2`, `SDIRK3`, and `SDIRK4` without explicitly printing the stage abscissa vectors
  $c_i = \sum_j a_{ij}$; in the formalization these are supplied via standard node consistency
  (`c = (1/2)`, `c = (γ, 1 - γ)`, and `c = ((1 + α)/2, 1/2, (1 - α)/2)`).
- Section 5 rounds $56 \cdot 2.00 \times 10^9 \cdot 2 \cdot 8 \cdot 2 = 3.584 \times 10^{12}$
  FLOP/s to $\approx 3.6\text{ TFLOP/s}$, $14.336 \times 10^{12}$ FLOP/s to
  $\approx 14.3\text{ TFLOP/s}$, and $56 \cdot 2.00 \times 10^9 \cdot 1024 = 114.688 \times 10^{12}$
  FLOP/s to $114.69\text{ TFLOP/s}$; the exact rational values and rounded enclosures are verified
  in `Papers/arxiv_2607_10967/ComputeRoof.lean`.

## Source & Attribution

- **Title**: *Performance Evaluation of Stabilized Corrections for Mixed Precision Runge--Kutta Methods*
- **Authors / Creators**: César Herrera, John Driscoll, Sigal Gottlieb, Zachary J. Grant,
  Tej Sai Kakumanu, and Andrew Christlieb
- **Source**: [`arXiv:2607.10967v2`](https://arxiv.org/abs/2607.10967) (`math.NA`, 2026-08-25;
  staged compiled source `conference_101719.tex`)
- **Copyright**: Copyright © 2026 the authors, retained under the source license.
- **License**: Creative Commons Attribution 4.0 International
  ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); full legal text at
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Disclaimer of Warranties**: Provided on an "as-is" basis without warranties or
  representations of any kind, as set forth in Section 5 of the CC BY 4.0 license
  ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modification / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2607_10967/` and
  `Papers/arxiv_2607_10967.lean`, together with this `README.md`, are an
  AI-generated formalization adapted from the source preprint. Mathematical definitions, scheme
  coefficients, error estimates, PDE models, and compute-roof calculations were translated and
  machine-checked in Lean 4.
- **Non-Endorsement Notice**: Neither the original authors nor any affiliated institutions
  endorse this formalization or any modifications made herein.

## Formalization Scope

This formalization covers all deductive mathematical content in the compiled source of
`conference_101719.tex` (strictly before `\end{document}`, excluding uncompiled `\begin{comment}`
blocks and `%`-commented draft material):

- **Included**:
  - IEEE-754 half (`Float16`, $p = 11$), single (`Float32`, $p = 24$), double (`Float64`, $p = 53$),
    and quadruple (`Float128`, $p = 113$) precisions, machine epsilons, Newton stopping
    tolerances ($10\,\epsilon_{\mathrm{mach}}$), iteration bounds, and all seven precision pairings;
  - The three SDIRK tableaus (`SDIRK2` implicit midpoint, `SDIRK3` Nørsett 1974, `SDIRK4`
    Crouzeix 1979), exact classical orders $2, 3, 4$ (with strict sharpness barriers), SDIRK
    structure, rank-1 Burrage–Butcher algebraic stability, $A$-stability, non-$L$-stability, and
    nonlinear $B$-stability;
  - Uncorrected mixed-precision DIRK $\mathcal{O}(\epsilon \Delta t)$ global error estimates and
    small-$\Delta t$ perturbation-dominance regime;
  - Explicit fixed-point corrections ($\mathcal{O}(\epsilon \Delta t^{k+1})$ global error
    mitigation, $\alpha \Delta t L < 1$ convergence, and explicit divergence/oscillation
    witnesses when $\alpha \Delta t L \ge 1$);
  - Linearly implicit stabilized corrections (algebraic equivalence between the stage equation and
    residual preconditioning $y_{[k+1]} = y_{[k]} + \Phi r_{[k]}$, recovery of explicit
    corrections at $J = 0$, static Jacobian $\Phi_J$ 1-step linear exactness and nonlinear
    stability, and Lax–Milgram Hilbert-space $\Phi_{\mathrm{EIN}}$ resolvent contractivity
    $\|\Phi_{\mathrm{EIN}}\| \le 1$ with stiff multi-stage error mitigation independent of
    $\|\mathcal{L}\|$);
  - Continuous and $N_x$-point Fourier spectral PDE models for inviscid Burgers' equation on
    $(0, 2\pi)$ (including $2\pi$-periodic classical solution on $[0, 0.7]$ strictly prior to
    shock formation at $T_b = 1$, exact Fréchet Jacobian, $\Phi_{\mathrm{EIN}}$ well-posedness,
    and Neumann invertibility of $\Phi_J$ in the study regimes) and the porous medium equation on
    $(-\pi, \pi)$ (degenerate initial datum, classical periodic PDE predicate, exact harmonic
    expansion and continuous second-derivative matching for $N_x \ge 7$, unconditional
    $\Phi_{\mathrm{EIN}}$ and $\Phi_J$ well-posedness, and rigorous explanation of SDIRK4
    explicit Nyquist instability at $N_x = 50, \Delta t = 10^{-2}$ vs. $\Phi_{\mathrm{EIN}}$
    damping);
  - Section 5 Xeon Platinum 8480+ AVX-512 FMA and AMX compute-roof formulas, vector-lane counts,
    memory-traffic ratios, and speedup decomposition inequalities.
- **Outside deductive scope**:
  - Empirical execution times, hardware speedups, and measured $\ell^\infty$ errors produced by
    running Julia `v1.11.4` on an Intel Xeon Platinum 8480+ CPU in Section 4 (`Tables 1–7`,
    `Figures 1–5`) are experimental benchmark measurements rather than deductive mathematical
    theorems.

## Module Architecture

| Module | Source correspondence | Summary of contents |
|:--- |:--- |:--- |
| `Papers.arxiv_2607_10967.PrecisionAndSchemes` | Sections 2.1–2.2, 3, 4 | IEEE-754 precisions, Newton settings, `PrecisionPairing`, `sdirk2Tableau`, `sdirk3Tableau`, `sdirk4Tableau`, order and stability proofs, study parameter sets |
| `Papers.arxiv_2607_10967.CorrectionMethods` | Sections 2.0–2.2 (`sec:methods`, `eq:ivp`, `eq:mp`, `eq:exp-fp`) | Fréchet-to-Lipschitz bridge, `IsContractiveBoundedDeriv`, uncorrected MP-DIRK global error, and explicit correction mitigation & divergence |
| `Papers.arxiv_2607_10967.StabilizedCorrections` | Section 2.3 (`eq:stab-corr`, `eq:stab-update`) | Residual preconditioning equivalence, explicit recovery, static Jacobian $\Phi_J$, Lax–Milgram $\Phi_{\mathrm{EIN}}$, and stiff multi-stage mitigation |
| `Papers.arxiv_2607_10967.PDEModels` | Sections 2.3, 3, 4 (`sec:results`) | Inviscid Burgers' pre-breaking flow & spectral stabilization; porous medium spectral model, harmonic exactness, unconditional $\Phi_J$/$\Phi_{\mathrm{EIN}}$, and SDIRK4 Nyquist analysis |
| `Papers.arxiv_2607_10967.ComputeRoof` | Section 5 | AVX-512 vector lanes (`8`, `16`, `32`), Xeon 8480+ FP64/FP16/AMX compute roofs (`3.584`, `14.336`, `114.688` TFLOP/s), storage ratios, and speedup decomposition |
| `Papers.arxiv_2607_10967` | Umbrella | Re-exports all five paper modules (`namespace Papers.arxiv_2607_10967`) |

Supporting reusable theory in `PaperLib` includes:
- `PaperLib.NumericalAnalysis.TimeIntegration.SDIRK` (`IsSDIRK`, `IsOrderFour`, Nørsett
  3rd-order and Crouzeix 4th-order SDIRK tableaus with algebraic and $A$-stability)
- `PaperLib.NumericalAnalysis.TimeIntegration.MixedPrecisionDIRK` (Banach/Hilbert-space
  mixed-precision DIRK error propagation, explicit corrections, and Lax–Milgram EIN resolvents)
- `PaperLib.NumericalAnalysis.FiniteDifference.FourierSpectral` (cyclic DFT-diagonalized
  $D_x$ and $D_{xx}$ real spectral differentiation matrices, dissipativity, trigonometric
  exactness, and sharp Nyquist spectral norms)
- `PaperLib.NumericalAnalysis.FloatingPoint.Binade` (IEEE-style binade unit roundoff and
  machine epsilon)
- `PaperLib.Analysis.PDE.PeriodicBurgers` (pre-breaking periodic classical Burgers flow and
  gradient blow-up)

## Verification

Built and checked with Lean `v4.36.0` (`warningAsError = true`), `runLinter`, `module-system`,
`axioms`, and static hygiene checks:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system PaperLib
lake exe axioms --module 'Papers.arxiv_2607_10967'
```
