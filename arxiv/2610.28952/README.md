# On the Road Again: How the $N$-Lane TASEP and Local Reservoirs Drive Jamming in Axonal Transport

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Gustav Jennetten** and **Bhargav R. Karamched**, *"On the Road Again: How the $N$-Lane TASEP and Local Reservoirs Drive Jamming in Axonal Transport"*, `arXiv:2610.28952v1` (2026).

## Formalization Notes

Gustav Jennetten and Bhargav R. Karamched, *"On the Road Again: How the $N$-Lane TASEP and Local Reservoirs Drive Jamming in Axonal Transport"*, `arXiv:2610.28952v1` (2026).

None.

## Source & Attribution

- **Title**: *On the Road Again: How the $N$-Lane TASEP and Local Reservoirs Drive Jamming in Axonal Transport*
- **Author(s)**: Gustav Jennetten, Bhargav R. Karamched
- **Copyright**: Copyright © 2026 Gustav Jennetten, Bhargav R. Karamched (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.28952 (`arXiv:2610.28952v1`); arXiv math-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every mathematical definition, PDE reduction, phase-diagram classification, bifurcation analysis, Rankine–Hugoniot shock condition, and steady-state capacity bound in the compiled manuscript (`main_JPCL.tex`, `arXiv:2610.28952v1`) is formalized inside `namespace Papers.arxiv_2610_28952` and verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external `megatheorem` axioms, and zero unproved conjecture hypotheses.

Numerical Gillespie stochastic simulation curves and heatmaps plotted for illustration in Figures 2c–e and 3e–f (as well as external Supplementary Material referenced in prose footnotes but absent from `arXiv:2610.28952v1`) are empirical/external illustrations rather than theorem statements; the exact analytical phase classifications, thresholds, bulk densities, and shock velocities at the plotted parameter benchmarks ($(N, \Omega_A, \Omega_D) = (5, 0.5, 0.1)$ and $(N, \alpha, \beta) = (4, 0.8, 0.2)$) are proved directly.

## Module Map

- `Papers/arxiv_2610_28952.lean`: top-level umbrella re-exporting all modules of the formalization.
- `Papers/arxiv_2610_28952/LinearModel.lean` (*Linear Model*, Eqs. 1–5): $N$-lane linear advection-diffusion system coupled to a stationary off-track state $\rho_0$, summation to the two-variable $(\rho_0, \rho_T)$ system, quasi-stationary reaction equilibrium projection, fast-reaction zero-sum $O(\delta)$ fluctuation balance, effective flux $J = v_{\mathrm{eff}}\rho - D_{\mathrm{eff}}\partial_x\rho$, strict monotonicity in $N$, and large-$N$ saturation $N\omega_A / (N\omega_A + \omega_D) \to 1$.
- `Papers/arxiv_2610_28952/MultiTrackReduction.lean` (*Multi-Track TASEP*, Figure 1 and Eqs. 6–12): discrete $N$-track TASEP configuration space on $M$ sites with local off-track reservoirs, finite-state Markov generator across all five transition rules, exact Ehrenfest occupancy drift identities and isotropic mean-field moment closure, nonlinear reaction-balance bijections $f_0 : [0, \infty) \to [0, \infty)$ and $f_a : [0, 1) \to [0, \infty)$ with closed-form inverses, total conservation law, equivalence of the leading-order isotropic conservation-diffusion PDE and the timescale-rescaled TASEP equation (built on `ProbabilityTheory.tasepFlux`), and $O(\delta)$ transverse Jacobian inversion.
- `Papers/arxiv_2610_28952/OpenBoundaryPhase.lean` (*Multi-Track Phase Diagram*, Figure 2 and Eqs. 13–14): open-boundary equilibrium conditions $\bar{\rho}(0) = \alpha$ and $\bar{\rho}(L) = 1 - \beta$, partition into Low-Density (LD), High-Density (HD), and Maximal-Current (MC) regimes, spatial constancy of steady-state flux, linear capacity scaling $J \le N/4$, coordinate transformation $(\rho(0), \rho(L)) = (f_a(\bar{\rho}(0)), f_a(\bar{\rho}(L)))$, monotone expansion of LD and shrinkage of HD as $N$ grows, MC threshold growth $\rho_{\mathrm{crit}}(N) = N/2 + \Omega_D/\Omega_A$, and Figure 2 parameter benchmarks.
- `Papers/arxiv_2610_28952/SaddleNodeJamming.lean` (*Alternate Boundary Conditions* & *Conclusion*, Figure 3 and Eqs. 15–19): localized somatic reservoir injection at $x = 0$ and clamped exit density $\max(0, 1 - \beta)$ at $x = L$, left-boundary equilibria $\bar{\rho}_\pm = \frac{1}{2}(1 \pm \sqrt{1 - 4\alpha/N})$ with linear stability/instability, subcritical saddle-node bifurcation at $\alpha = N/4$ instantiated via `Bifurcation.exists_saddleNode_subcritical`, unbounded off-track reservoir growth $\rho_0(\tau) \to +\infty$ for $\alpha > N/4$, characteristic wave speed $v_g = \Phi'(f_a(\bar{\rho}))$ and Rankine–Hugoniot shock speed $v_s$ derived from `TauCeti.PDE.rankineHugoniotSpeed`, shock destabilization criterion $\beta < \bar{\rho}_-$, alternate-boundary phase diagram (`LD`, `C/HD`, `C/MC`), critical boundary flux $\alpha_{\mathrm{crit}}(N, \beta)$, neurodegenerative track-degradation jamming transition, spatial heterogeneity ($N_1 > N_2$) interface bottleneck, and Figure 3 benchmark verification.
