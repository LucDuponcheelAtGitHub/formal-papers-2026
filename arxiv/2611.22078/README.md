# `arxiv-2611.22078`: Residual-Driven Lattice Boltzmann Equation. Part I: Framework and Nonlinear Solution Methods

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`, `module` system) of Xingzhou Ji and Li-Shi Luo, *Residual-Driven Lattice Boltzmann Equation. Part I: Framework and Nonlinear Solution Methods* (`arXiv:2611.22078v1`). All public declarations reside in `namespace Papers.arxiv_2611_22078` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

## Formalization Notes

Staged source: `main.tex` (`arXiv:2611.22078v1`), Xingzhou Ji and Li-Shi Luo, *Residual-Driven Lattice Boltzmann Equation. Part I: Framework and Nonlinear Solution Methods*.

Every item below cites the compiled source text strictly before `\end{document}` in `arXiv:2611.22078v1`, is accompanied by a compiling Lean 4 counterexample satisfying all standing assumptions of the paper, and is paired with amended theorems under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### Note 1: Omitted $O(\delta_t)$ Collision Term $-\omega \delta_t f_\alpha^{(2)}$ in Componentwise Chapman–Enskog Equations

1. **Exact location in `arXiv:2611.22078v1`**: Appendix A, equations `\label{eq:ce-first-form}` (`main.tex`, lines 2260–2276, specifically line 2273) and `\label{eq:ce-final-form}` (lines 2290–2306, specifically line 2294):
   - `\label{eq:ce-first-form}` writes:
     $$\tensorfont{K}_\alpha f_\alpha^{(0)} + \delta_t \left[\tensorfont{K}_\alpha f_\alpha^{(1)} + \frac{1}{2}(\bm{\xi}_\alpha \cdot \bm{\nabla})^2 f_\alpha^{(0)} + \bm{\xi}_\alpha \cdot \bm{\nabla} \frac{\partial f_\alpha^{(0)}}{\partial t}\right] = -\omega f_\alpha^{(1)} + O(\delta_t^2 + \delta_T^\kappa + \varepsilon_{\mathrm{NL}}).$$
   - `\label{eq:ce-final-form}` writes:
     $$\tensorfont{K}_\alpha f_\alpha^{(0)} = -\omega f_\alpha^{(1)} + \frac{\nu}{c_{\mathrm{s}}^2}\left[(\bm{\xi}_\alpha \cdot \bm{\nabla})^2 + 2\bm{\xi}_\alpha \cdot \bm{\nabla}\partial_t\right] f_\alpha^{(0)} + \frac{\delta_t}{\omega} \frac{\partial^2 f_\alpha^{(0)}}{\partial t^2} + O(\delta_t^2 + \delta_T^\kappa + \varepsilon_{\mathrm{NL}}).$$

2. **Note**: Substituting the expansion $f_\alpha = f_\alpha^{(0)} + \delta_t f_\alpha^{(1)} + \delta_t^2 f_\alpha^{(2)} + \cdots$ (`\label{eq:ce-distribution}`, lines 2240–2245) into the collision term $-\frac{\omega}{\delta_t}(f_\alpha - f_\alpha^{(0)})$ of `\label{eq:ce-taylor}` (line 2224) yields
   $$-\frac{\omega}{\delta_t}(f_\alpha - f_\alpha^{(0)}) = -\omega f_\alpha^{(1)} - \omega \delta_t f_\alpha^{(2)} + O(\delta_t^2).$$
   The term $-\omega \delta_t f_\alpha^{(2)}$ is of order $O(\delta_t)$ rather than $O(\delta_t^2)$ whenever $f_\alpha^{(2)} \neq 0$, so omitting it leaves an $O(\delta_t)$ discrepancy in componentwise equations `\label{eq:ce-first-form}` and `\label{eq:ce-final-form}` for individual discrete velocities $\alpha$.

   When taking the zeroth moment ($\sum_{\alpha=0}^8$) and first moment ($\sum_{\alpha=0}^8 \bm{\xi}_\alpha \cdot$) to derive the continuity equation `\label{eq:ce-mass}` and momentum equation `\label{eq:ce-momentum}`, this omitted term cancels identically by the compatibility conditions `\label{eq:ce-noneq-moments}` ($\sum_\alpha f_\alpha^{(2)} = 0$ and $\sum_\alpha \bm{\xi}_\alpha f_\alpha^{(2)} = \bm{0}$), so the macroscopic hydrodynamic equations and modified-equation comparisons remain valid as stated.

3. **Compiling Lean counterexample on genuine D2Q9 steady Couette flow** (`Papers/arxiv_2611_22078/ChapmanEnskogExpansion.lean`):
   - `Papers.arxiv_2611_22078.couetteF0`, `Papers.arxiv_2611_22078.couetteF1`, `Papers.arxiv_2611_22078.couetteF2`, and `Papers.arxiv_2611_22078.couetteF`: smooth steady Couette solution with $c = 1$, $\omega = 1$, $\hat{p} = 0$, $\bm{u}(t, r) = (r_1, 0)$, and exact truncated expansion $f_\alpha = f_\alpha^{(0)} + \delta_t f_\alpha^{(1)} + \delta_t^2 f_\alpha^{(2)}$.
   - `Papers.arxiv_2611_22078.erratum1_couette_compat`: verifies that `couetteF1` and `couetteF2` satisfy all compatibility conditions `\label{eq:ce-noneq-moments}` ($\sum_\alpha f_\alpha^{(m)} = 0$ and $\sum_\alpha \bm{\xi}_\alpha f_\alpha^{(m)} = \bm{0}$ for $m = 1, 2$).
   - `Papers.arxiv_2611_22078.erratum1_couette_fixed_point`: proves that `couetteF` is an exact steady fixed point ($\varepsilon_{\mathrm{NL}} = 0$, $\partial_t = 0$) of the D2Q9 BGK pull-collision-streaming operator for every lattice step $\delta_t \in \mathbb{R}$.
   - `Papers.arxiv_2611_22078.erratum1_couette_f2_five` & `Papers.arxiv_2611_22078.erratum1_couette_ce_gap`: proves $f_5^{(2)} = \frac{1}{12} \neq 0$ and shows that the left-hand side minus the un-repaired right-hand side of both `\label{eq:ce-first-form}` and `\label{eq:ce-final-form}` at $\alpha = 5$ equals $-\frac{\delta_t}{12}$ identically for every $\delta_t \in \mathbb{R}$, rather than $O(\delta_t^2)$.

4. **Repaired Lean theorems** (`Papers/arxiv_2611_22078/ChapmanEnskogExpansion.lean`, `Papers/arxiv_2611_22078/ChapmanEnskogHydrodynamics.lean`):
   - `Papers.arxiv_2611_22078.ce_first_form_identity`, `Papers.arxiv_2611_22078.ce_first_order_noneq_bound` (with Couette chaining witness `Papers.arxiv_2611_22078.ce_first_order_noneq_bound_couette_witness`), and `Papers.arxiv_2611_22078.ce_final_form_identity`: state the componentwise Chapman–Enskog identities and leading-order non-equilibrium bound with $-\omega f_\alpha^{(1)} - \omega \delta_t f_\alpha^{(2)}$ and the $O(\delta_t)$ transport-diffusion bracket retained explicitly.
   - `Papers.arxiv_2611_22078.ce_mass_identity` and `Papers.arxiv_2611_22078.ce_momentum_identity`: deduce the continuity and momentum equations `\label{eq:ce-mass}` and `\label{eq:ce-momentum}` cleanly by cancelling $-\omega \delta_t f_\alpha^{(2)}$ via `\label{eq:ce-noneq-moments}`.

## Source & Attribution

- **Title**: Residual-Driven Lattice Boltzmann Equation. Part I: Framework and Nonlinear Solution Methods
- **Authors**: Xingzhou Ji, Li-Shi Luo
- **Copyright**: Copyright © 2026 Xingzhou Ji, Li-Shi Luo (retained under the source license)
- **Source**: [`arXiv:2611.22078v1`](https://arxiv.org/abs/2611.22078) (`https://arxiv.org/abs/2611.22078`, submitted 2026-11-17)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — [`https://creativecommons.org/licenses/by/4.0/`](https://creativecommons.org/licenses/by/4.0/) (Legal Code: [`https://creativecommons.org/licenses/by/4.0/legalcode`](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source work and this adaptation are provided as-is without warranties of any kind; see Section 5 of the CC BY 4.0 Legal Code at [`https://creativecommons.org/licenses/by/4.0/legalcode`](https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2611_22078.lean` and `Papers/arxiv_2611_22078/*.lean`) and the accompanying `README.md` are an AI-generated formalization adapted from the source preprint, translating its mathematical definitions, formulas, and derivations into Lean 4. No endorsement by or affiliation with the original authors is implied.

---

## Scope & Mathematical Coverage

- **Formalized scope**: All mathematical definitions, discrete lattice isotropy identities, collision-streaming and residual operators, explicit and implicit physical-time integration schemes, split pseudo-time iteration, weighted fixed-point iteration, FAS multigrid transfer operators, constant-viscosity relaxation, recursive `L`-level FAS V/W-cycles (with concrete periodic D2Q9 BGK instantiation), Newton–Krylov / JFNK Fréchet differentiability and finite-difference convergence, Section 4 mathematical metrics and W-cycle work-unit complexity formulas, and Appendix A Chapman–Enskog hydrodynamic derivations and modified-equation comparisons in `main.tex` (`arXiv:2611.22078v1`).
- **Outside formal theorem scope**: Empirical CFD solver benchmarks, measured execution times, iteration counts, and numerical simulation plots/tables in Section 4 (Tables 1–2, 4–6; Figures 3–13) are experimental measurements rather than formal mathematical theorems. All mathematical definitions and formulas in Section 4 (`relativeL2Diff`, `wCycleWorkSum`, `parabolicInletProfile`, `reynoldsNumber`, `machNumber`, `dragCoeff`, `liftCoeff`, `pressureDiff`) are formalized.
- **Note**: Equations `\label{eq:ce-first-form}` and `\label{eq:ce-final-form}` in `arXiv:2611.22078v1` omit an $O(\delta_t)$ collision term $-\omega \delta_t f_\alpha^{(2)}$; see `## Formalization Notes` for the compiling steady Couette counterexample and the amended statements.

---

## Module Architecture & Line Counts

| Module | Lines | Scope |
|:--- | ---: |:--- |
| `Papers/arxiv_2611_22078.lean` | 81 | Umbrella re-export module and package overview |
| `Papers/arxiv_2611_22078/D2Q9Model.lean` | 625 | D2Q9 lattice velocities/weights, sound speed, viscosity, D2Q9 & PLBE equilibria, isotropy tensors (`0`, `2`, `4`, all odd ranks), equilibrium moments, and BGK conservation |
| `Papers/arxiv_2611_22078/ResidualOperator.lean` | 596 | Infinite/periodic lattice fields, pull-form collision-streaming operators, push-pull equivalence, scaled/unscaled residuals, nonlinear stopping stability, and Section 4 metrics & flow parameters |
| `Papers/arxiv_2611_22078/TransferOperators.lean` | 909 | 2D cell-centered scalar/vector grids, Dirichlet zero boundary extension, `Φ_p`, `Φ_b`, `P_b = 4 Φ_b^*`, exact `ℓ²`/`h²`-scaled adjointness, contraction bounds, and closed-form W-cycle work-unit formula `W^*` |
| `Papers/arxiv_2611_22078/TimeIntegration.lean` | 463 | Explicit RK2/Heun (`heunStep`), AB2, forward Euler, general multistep & BDF2 physical-time operators/residuals, split pseudo-time iteration, fixed-point equivalence, and `PeriodicField 2 2 9` witness |
| `Papers/arxiv_2611_22078/NonlinearSolvers.lean` | 870 | Weighted fixed-point iteration, FAS constant-viscosity relaxation `4ω / (2 + ω)` (`< 2` preservation, PLBE match), recursive `L`-level FAS V/W-cycle + periodic D2Q9 instantiation, and Newton–Krylov / JFNK Fréchet differentiability |
| `Papers/arxiv_2611_22078/SpacetimeCalculus.lean` | 784 | Spacetime differential operators (`∂_t`, `ξ_α · ∇`, `∂_i`, `Δ`, `∇ ·`, `K_α`), pull fields, `C^k` commutation/linearity, and quantitative Lagrange-remainder Taylor expansion of the pull residual |
| `Papers/arxiv_2611_22078/ChapmanEnskogExpansion.lean` | 637 | Repaired Chapman–Enskog identities retaining `-ω δ_t f_α^{(2)}`, leading-order non-equilibrium bound with Couette chaining witness, and steady Couette counterexample (`erratum1_couette_ce_gap`) |
| `Papers/arxiv_2611_22078/ChapmanEnskogHydrodynamics.lean` | 983 | Tensor divergences `ceP` and `ceQ`, incompressible continuity and Navier–Stokes momentum identities, low-Mach macroscopic error bounds, and primitive LBE modified-equation discrepancy |
| **Total** | **5,948** | **9 `.lean` files (`0` `sorry`, all `≤ 983` lines and `≤ 100` cols)** |

---

## Reusable Infrastructure Used

- **`PaperLib`**: `heunStep` (`PaperLib.NumericalAnalysis.TimeIntegration.ExplicitHeun`), identified directly with `rk2LbeStep` via `rk2LbeStep_eq_heunStep`.
- **`Mathlib`**: `EuclideanSpace ℝ (Fin d)` (`InnerProductSpace.PiL2`), `ZMod`, `ContDiff`, `HasFDerivAt` / `fderiv` (symmetry of mixed partials and Fréchet derivatives), `taylor_mean_remainder_lagrange_iteratedDeriv`, `intervalIntegral`, and `Finset` / `GeomSum`.

---

## Complete Source Correspondence (`main.tex`, `arXiv:2611.22078v1`)

| Source Item (`main.tex`) | Mathematical Content | Lean Declarations (`namespace Papers.arxiv_2611_22078`) | Module |
|:--- |:--- |:--- |:--- |
| Section 2.1, Eqs. `\label{eqn:vectorf}`, `\label{eqn:fzero}` (L283–433) | D2Q9 discrete velocities/weights, BGK collision, equilibrium distribution, lattice viscosity, pull collision-streaming map `T_δ`, push-pull equivalence, mass & momentum conservation, constant fixed points | `d2q9C`, `d2q9Xi`, `soundSpeed`, `d2q9Weight`, `lbeViscosity`, `macroDensityPressure`, `macroVelocity`, `d2q9Equilibrium`, `bgkCollision`, `bgkCollisionScaled`, `bgkCollisionScaled_sum_eq_zero`, `bgkCollisionScaled_momentum_eq_zero`, `LatticeField`, `PeriodicField`, `latticeCollisionStream`, `periodicCollisionStream`, `periodicCollisionStream_push_eq_localCollision`, `periodicCollisionStream_const_eq_self_iff` | `D2Q9Model`, `ResidualOperator` |
| Section 2.2, Eqs. `\label{eq:A-operator}`, `\label{eq:unscaled-residual}` (L445–503) | Scaled residual `A_δ(f) = (f - T_δ(f)) / δ_t`, unscaled residual `R(f) = f - T_δ(f)`, fixed-point characterizations | `scaledResidual`, `unscaledResidual`, `smul_scaledResidual_eq_unscaledResidual`, `fixedPoint_iff_unscaledResidual_eq_zero`, `fixedPoint_iff_scaledResidual_eq_zero` | `ResidualOperator` |
| Section 2.3, Eqs. `\label{eq:physical-evolution}`–`\label{eq:steady-residual}` (L507–726) | Explicit RK2/Heun, AB2, forward Euler recovery of `T_δ`, multistep `D_T`, implicit residual `G^{n+1}`, BDF2 specialization, split pseudo-time iteration, fixed-point equivalence, steady reduction | `rk2LbeStage`, `rk2LbeStep`, `rk2LbeStep_eq_heunStep`, `ab2LbeStep`, `forwardEulerLbeStep`, `forwardEulerLbeStep_eq_self_of_eq`, `multistepTimeOp`, `bdf2TimeOp`, `bdf2TimeOp_eq_multistepTimeOp`, `implicitResidual`, `bdf2ImplicitResidual`, `IsPseudoTimeSplitStep`, `pseudoTimeSplitStep`, `bdf2PseudoStep`, `pseudoTimeSplitStep_fixedPoint_iff`, `pseudoTimeSplitStep_steady_eq_self`, `periodicField_steady_bdf2PseudoStep_sanity` | `TimeIntegration` |
| Section 2.4, Eqs. `\label{eq:error-decomposition}`, `\label{eq:nonlinear-stopping}` (L843–903) | Normalized nonlinear stopping criterion and residual-to-solution stability bound | `normalizedResidualRatio`, `SatisfiesNonlinearTol`, `normalizedResidualRatio_nonneg`, `normalizedResidualRatio_eq_zero_iff`, `norm_sub_le_of_residualStability` | `ResidualOperator` |
| Section 3.1, Eq. `\label{eq:weighted-fixed-point}` (L915–972) | Weighted fixed-point iteration, convex combination form, `λ = 1` primitive recovery, PLBE equilibrium & viscosity equivalence | `weightedFixedPointStep`, `weightedFixedPointStep_eq_convex`, `weightedFixedPointStep_one`, `weightedFixedPointStep_fixedPoint_iff`, `plbeEquilibrium`, `plbeEquilibrium_one`, `lbeViscosity_eq_mul_of_plbe` | `NonlinearSolvers`, `D2Q9Model` |
| Section 3.2, Eqs. `\label{eq:implemented-defect}`, `\label{alg:fas}` (L974–1195) | FAS defect & smoother, constant-viscosity coarse relaxation `4ω / (2 + ω)`, cell-centered transfer operators `Φ_p`, `Φ_b`, `P_b = 4 Φ_b^*`, exact adjointness & contraction bounds, recursive `L`-level FAS V/W-cycles, concrete periodic D2Q9 instantiation | `CellGrid`, `CellVecGrid`, `zeroExt`, `stateRestrict`, `bilinearRestrict`, `bilinearRestrictAdjoint`, `bilinearProlong`, `coarseOmegaConstVisc`, `coarseOmegaConstVisc_bounds`, `plbe_coarse_viscosity_eq`, `fasDefect`, `fasSmoother`, `fasCycle`, `fasCycle_fixedPoint`, `d2q9MultigridResidual`, `fasCycle_d2q9MultigridResidual_const_equilibrium` | `TransferOperators`, `NonlinearSolvers` |
| Section 3.3, Eqs. `\label{eq:residual-jacobian}`, `\label{eq:exact-newton}` (L1197–1262) | Residual Jacobian `J(f) = I - T'(f)`, exact Fréchet derivative, damped Newton step (with differentiability & positive damping guards and nontrivial witness), JFNK directional finite differences on periodic D2Q9 L² space | `residualJacobian`, `hasFDerivAt_unscaledResidual`, `fderiv_unscaledResidual_eq_residualJacobian`, `tendsto_unscaledResidual_fd`, `IsDampedNewtonStep`, `isDampedNewtonStep_zero_of_fixedPoint`, `isDampedNewtonStep_nontrivial_witness`, `d2q9PeriodicL2Map`, `differentiable_d2q9PeriodicL2Map`, `tendsto_d2q9PeriodicL2Map_fd` | `NonlinearSolvers` |
| Section 4, Eqs. `\label{eq:wcycle_work}`, `\label{tab:wcycle_work}` & L1285–1296, L1760–1813, L1926–1949 | Relative L² metric, closed-form W-cycle work units (`12.5` at 5 levels, `20.3125` at 7 levels), parabolic inlet profile & mean `(2/3) U_m`, `Re`, `Ma`, `C_D`, `C_L`, `Δp` | `relativeL2Diff`, `wCycleWorkSum`, `wCycleWorkSum_eq`, `wCycleWorkSum_five_levels`, `wCycleWorkSum_seven_levels`, `parabolicInletProfile`, `mean_parabolicInletProfile`, `reynoldsNumber`, `machNumber`, `dragCoeff`, `liftCoeff`, `pressureDiff` | `ResidualOperator`, `TransferOperators` |
| Appendix A.1 `\label{app:lattice-identities}`, Eqs. `\label{eq:lattice-tensor}`, `\label{eq:eq-third-moment}` (L2127–2200) | Lattice velocity tensors (`0`, `2`, `4`, all odd ranks) and D2Q9 & PLBE equilibrium moments (`0`–`3`) | `latticeTensor`, `latticeTensor_zero`, `latticeTensor_two`, `latticeTensor_four`, `latticeTensor_odd_eq_zero`, `d2q9Equilibrium_moment_zero`, `d2q9Equilibrium_moment_one`, `d2q9Equilibrium_moment_two`, `d2q9Equilibrium_moment_three`, `plbeEquilibrium_moment_zero`–`three` | `D2Q9Model` |
| Appendix A.2 `\label{app:ce-expansion}`, Eqs. `\label{eq:ce-taylor}`, `\label{eq:ce-final-form}` (L2202–2306) | Spacetime operators, quantitative Taylor expansion of pull residual, repaired CE identities retaining `-ω δ_t f_α^{(2)}`, leading-order non-equilibrium bound with Couette chaining witness, steady Couette Note 1 counterexample (`-δ_t / 12` at `α = 5`) | `timeDeriv`, `spaceDirDeriv`, `partialCoord`, `laplacian2D`, `div2D`, `transportOp`, `pullField`, `pullCollisionStream`, `pullResidual_taylor_identity`, `pullResidual_taylor_bound`, `ce_first_form_identity`, `ce_first_order_noneq_bound`, `ce_first_order_noneq_bound_couette_witness`, `ce_final_form_identity`, `couetteF`, `erratum1_couette_compat`, `erratum1_couette_fixed_point`, `erratum1_couette_f2_five`, `erratum1_couette_ce_gap` | `SpacetimeCalculus`, `ChapmanEnskogExpansion` |
| Appendix A.3–A.5 `\label{app:ce-mass}`–`\label{app:ce-comparison}`, Eqs. `\label{eq:ce-noneq-moments}`–`\label{eq:ce-momentum-lbe}` (L2308–2529) | Compatibility cancellation of `-ω δ_t f_α^{(2)}`, `P` and `Q` tensors, continuity and Navier–Stokes momentum identities, low-Mach macroscopic error bounds, and exact `δ_t / 2` / `δ_t / (2 c_s²)` discrepancies against primitive LBE modified equations | `ceP`, `ceP_eq_moment`, `ce_mass_identity`, `ce_divergence_bound`, `ceQ`, `ceQ_eq_moment`, `ce_momentum_identity`, `ce_ns_identity`, `ce_macroscopic_bounds`, `temporalCoeff_momentum_diff`, `temporalCoeff_momentum_ne`, `temporalCoeff_mass_diff`, `temporalCoeff_mass_ne` | `ChapmanEnskogHydrodynamics` |
