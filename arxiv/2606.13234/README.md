# Formalization of `arXiv:2606.13234v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Switching Hamiltonian Monte Carlo for sampling from mixture distributions*
- **Author(s)**: A. Sharma
- **Copyright**: Copyright © 2026 A. Sharma (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.13234 (`arXiv:2606.13234v1`); arXiv stat.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes all mathematical definitions, numerical integrator constructions, operator adjoints, geometric ergodicity results, second-order weak error expansions, convergence-rate corollaries, and a joint Section 6 Gaussian-mixture witness from `main.tex` (`arXiv:2606.13234v1`). All declarations live in `namespace Papers.arxiv_2606_13234` and are exported through `Papers/arxiv_2606_13234.lean`.

A minor typographical discrepancy in the proof of Theorem 4.4 (`main.tex:1264`, printing `1/2 [B, [B, E]]` instead of `1/12 [B, [B, E]]` in the primal splitting-defect operator) is documented under `## Formalization Notes` below, refuted under all standing hypotheses by `Papers.arxiv_2606_13234.erratum1264_sebesTaylor_counterexample`, and repaired in `opS_cal` and `erratum1264_sebesTaylor_repaired_bound`.

Section 6 (`main.tex:1385–1439`, Table 1 and Figure 1) presents an empirical Monte Carlo convergence illustration comparing `[SEBES]` against the switching Langevin algorithm; the empirical simulation table and plot are non-proof numerical illustration, while the exact Section 6 two-component bivariate Gaussian mixture model (`α₁ = 0.7`, `α₂ = 0.5`, `m₁ = (1, 1)`, `m₂ = (-2, -1)`, `Σ₁`, `Σ₂`) is formalized and verified to satisfy all standing hypotheses simultaneously in `Papers/arxiv_2606_13234/Witnesses.lean`.

## Formalization Notes

### Coefficient of $[\mathrm{B}, [\mathrm{B}, \mathrm{E}]]$ in the primal `[SEBES]` Taylor expansion (`main.tex:1264`, `arXiv:2606.13234v1`)

- **Location:** `main.tex`, lines 1250–1265 (Proof of Theorem 4.4, `sebes_error_expansion_thrm`, `arXiv:2606.13234v1`).
- **Source statement:** In the expansion of the five-stage symmetric splitting operator $\mathrm{T}_{\mathrm{S}}(h/2)\mathrm{T}_{\mathrm{E}}(h/2)\mathrm{T}_{\mathrm{B}}(h)\mathrm{T}_{\mathrm{E}}(h/2)\mathrm{T}_{\mathrm{S}}(h/2)$ at order $h^3$, line 1264 prints
  $$\mathcal{S} = \frac{1}{2}[\mathrm{B}, [\mathrm{B}, \mathrm{E}]] - \frac{1}{24}[\mathrm{E}, [\mathrm{E}, \mathrm{B}]] + \frac{1}{12}[\mathrm{B} + \mathrm{E}, [\mathrm{B} + \mathrm{E}, \mathrm{S}]] - \frac{1}{24}[\mathrm{S}, [\mathrm{S}, \mathrm{B} + \mathrm{E}]].$$
- **Mathematical discrepancy:** The true coefficient of $[\mathrm{B}, [\mathrm{B}, \mathrm{E}]]$ in the five-stage symmetric Strang splitting is $\frac{1}{12}$, not $\frac{1}{2}$ (a typographical discrepancy in line 1264; the paper's own adjoint operator $\mathcal{S}^*$ in Theorem 4.4 at `main.tex:605` and in the adjoint pairing at `main.tex:1307` carries the correct $\frac{1}{12}[\mathrm{B}^*, [\mathrm{B}^*, \mathrm{E}^*]]$). The difference between the true operator $\mathcal{S}$ and the printed formula $\mathcal{S}_{\mathrm{printed}}$ is $-\frac{5}{12}[\mathrm{B}, [\mathrm{B}, \mathrm{E}]]$.
- **Verified counterexample (under all standing hypotheses):** On the paper's own Section 6 bivariate two-component Gaussian mixture (`exp6Potential`, `exp6Weights`, `exp6Q` in `Papers/arxiv_2606_13234/Witnesses.lean`), satisfying all standing assumptions (`IsAssumption1`, `IsAssumption2`, `IsAssumption3`, `SatisfiesDetailedBalance`, `IsStationarySwitching`, and `LambdaCondition`) and evaluated on an explicit smooth compactly supported test function `erratum1264TestFn` at `z₀ = ((0, 0), 0)`:
  - `Papers.arxiv_2606_13234.commOp_B_B_E_erratum1264TestFn_eq` computes $[\mathrm{B}, [\mathrm{B}, \mathrm{E}]] f(z_0) = 200 / 9801 \neq 0$;
  - `Papers.arxiv_2606_13234.opS_cal_ne_opS_cal_paperTypo_exp6` proves `opS_cal ≠ opS_cal_paperTypo` pointwise at `z₀`;
  - `Papers.arxiv_2606_13234.erratum1264_sebesTaylor_counterexample` proves (under standard Lean axioms) that dividing the five-stage Taylor residual formed with `opS_cal_paperTypo` by $h^3$ converges to $-250 / 29403 \neq 0$ as $h \to 0$, and hence admits no $\mathcal{O}(h^4)$ remainder bound on any interval $(0, h_0]$.
- **Sharp repair and downstream impact:** Replacing $\frac{1}{2}$ by $\frac{1}{12}$ in the primal operator (`Papers.arxiv_2606_13234.opS_cal`) restores the exact $\mathcal{O}(h^4)$ expansion (`Papers.arxiv_2606_13234.erratum1264_sebesTaylor_repaired_bound`) and matches the paper's adjoint operator `opSStar_cal`. All downstream results — Theorem 4.4 (`sebes_error_expansion_thrm`) and Corollary 4.5 (`cor_sebes_convergence`) — hold verbatim with the repaired $\frac{1}{12}$ coefficient.

## Source Correspondence

| Source item (`main.tex`, `arXiv:2606.13234v1`) | Lean 4 declaration (`namespace Papers.arxiv_2606_13234`) | Module |
|---|---|---|
| Mixture Boltzmann–Gibbs density $\rho$, measure $\mu$, generator $Q(x)$, detailed balance & stationarity (Sec. 2, lines 149–205) | `boltzmannUnnorm`, `boltzmannDensity`, `targetMeasure`, `IsMarkovSwitchingMatrix`, `SatisfiesDetailedBalance`, `IsStationarySwitching` | `Defs.lean` |
| Stationary Fokker–Planck equation $\mathcal{A}^* \rho = 0$ (Sec. 2, lines 191–205) | `opAStar_boltzmannDensity_eq_zero`, `opAStar_boltzmannDensity_eq_zero_of_detailedBalance` | `StationaryFokkerPlanck.lean` |
| Assumption 1 (`assump_1_well_posed`, lines 208–215) | `IsAssumption1` | `Defs.lean` |
| Assumption 2 (`assump_2_ergo`, lines 216–222) | `IsAssumption2` | `Defs.lean` |
| Continuous-time switching semigroup minorization (Sec. 2, lines 224–273) | `switching_semigroup_minorization`, `switching_semigroup_minorization_witness` | `StationaryFokkerPlanck.lean` |
| `[E, B]` exact subflows $\mathscr{S}_h^{\mathrm{B}}$, $\mathscr{S}_h^{\mathrm{E}}$ and Cholesky equivalence (Sec. 3.1, lines 276–323) | `bStep`, `bKernel`, `eJumpStep`, `eCholeskyStep`, `eCholeskyCondKernel_eq_eJumpCondKernel`, `eKernel`, `ebePhaseKernel`, `bebPhaseKernel`, `ebeKernel`, `bebKernel` | `Integrators.lean`, `OrderStats.lean`, `SplittingSchemes.lean` |
| Switching step $\mathscr{S}_h^{\mathrm{S}}$, uniformization, Gillespie SSA, and rank-one closed form (Sec. 3.2, lines 328–435) | `sKernel`, `sUniformizedKernel_eq_sKernel`, `sGillespieKernel_eq_sKernel`, `rankOneGenerator` | `SwitchingIntegrators.lean` |
| Six symmetric `[E, B, S]` splitting schemes and uniformization/Gillespie equivalences (Sec. 3.2, lines 360–410) | `sebesKernel`, `sbebsKernel`, `besebKernel`, `bsesbKernel`, `esbseKernel`, `ebsbeKernel`, `sebesUniformized_eq_sebesKernel`, `sebesGillespie_eq_sebesKernel`, `besebUniformized_eq_besebKernel`, `besebGillespie_eq_besebKernel` | `SplittingSchemes.lean` |
| Quadratic Lyapunov function $W = 1 + \mathcal{V}$ and refreshment condition (`eqn_swi_hmc_lyapunov`, `condi_swi_hmc_lambda`, lines 460–470) | `lyapunovQuad`, `lyapunovW`, `LambdaCondition`, `lyapA`, `lyapB`, `lyapC` | `Defs.lean`, `LyapunovParams.lean` |
| Theorem 4.1 (`sebes_geom_erg_thrm`, lines 466–484) | `sebes_geom_erg_thrm`, `sebes_geom_erg_uniform` | `GeometricErgodicity.lean` |
| Lemma 4.2 (`lemma_uniform_minor_sebes`, lines 486–500) | `lemma_uniform_minor_sebes` | `Minorization.lean` |
| Lemma 4.3 (`lemma_lyapunov_ebe`, lines 503–512) | `lemma_lyapunov_ebe`, `lemma_lyapunov_sebes`, `lyapunov_drift_sebes` | `LyapunovDrift.lean`, `SplittingSchemes.lean` |
| Weighted spaces $L^\infty_\mathcal{V}$, $L^{1,\mathcal{V}}$, operators $\mathrm{E}, \mathrm{B}, \mathrm{S}, \mathcal{A}, \mathcal{S}$, formal adjoints, discrete Poisson equation (Sec. 4, lines 515–591) | `normLInfV`, `InLInfV`, `normL1V`, `InL1V`, `opB`, `opR`, `opE`, `opS`, `opA`, `opS_cal`, `opSStar_cal`, `statePairing`, `discretePoissonSol`, `discretePoissonSol_equation`, `normLInfV_discretePoissonSol_le_uniform` | `Defs.lean`, `FokkerPlanckOps.lean`, `FokkerPlanckAdjoints.lean`, `DiscretePoisson.lean` |
| Assumption 3 (`swi_decay_assump`, lines 574–577) | `IsAssumption3` | `Defs.lean` |
| Theorem 4.4 (`sebes_error_expansion_thrm`, lines 593–610) | `sebes_error_expansion_thrm` | `ErrorExpansion.lean` |
| Weighted TV, TV, bounded-Lipschitz, and `1`-Wasserstein metrics & Corollary 4.5 (`cor_sebes_convergence`, lines 611–656) | `weightedTVDistV`, `tvDistNorm`, `boundedLipschitzDist`, `cor_sebes_convergence` | `Defs.lean`, `ErrorExpansion.lean` |
| Section 6 bivariate Gaussian-mixture joint witness & `main.tex:1264` counterexample/repair (Sec. 6, lines 1385–1412; Sec. 5.2, line 1264) | `exists_section6_gaussian_mixture_joint_witness`, `erratum1264_sebesTaylor_repaired_bound`, `erratum1264_sebesTaylor_counterexample` | `Witnesses.lean` |

## Module Structure

- `Papers/arxiv_2606_13234.lean`: root export module importing all 25 implementation modules.
- `Papers/arxiv_2606_13234/Defs.lean`: state spaces, Boltzmann–Gibbs mixture target, standing Assumptions 1–3, `LambdaCondition`, quadratic Lyapunov function, and weighted norms/metrics.
- `Papers/arxiv_2606_13234/OrderStats.lean`: uniform order-statistic measures, jump-spacing coefficients (`coeffA`, `coeffB`, `sigmaVV`, `sigmaXX`, `sigmaXV`), and Poisson moment identities.
- `Papers/arxiv_2606_13234/QuantIFT.lean`: discrete Gronwall inequalities, quantitative inverse function theorem on closed balls, Gaussian preimage lower bounds, and Hairer–Mattingly skeleton-to-all-steps ergodicity transfer.
- `Papers/arxiv_2606_13234/FokkerPlanckOps.lean`, `FokkerPlanckAdjoints.lean`, `StationaryFokkerPlanck.lean`: generators `opB`/`opR`/`opE`/`opS`/`opA`, nested commutators, formal Lebesgue adjoints, stationarity $\mathcal{A}^* \rho = 0$, and continuous-time switching semigroup minorization.
- `Papers/arxiv_2606_13234/Integrators.lean`, `SwitchingIntegrators.lean`, `SplittingSchemes.lean`: exact `B`, `E` (jump and Cholesky representations), and `S` (matrix exponential, uniformization, Gillespie SSA, rank-one) kernels, semigroup laws, and all six symmetric `[E, B, S]` splitting schemes.
- `Papers/arxiv_2606_13234/MinorizationMaps.lean`, `MinorizationTrajectories.lean`, `Minorization.lean`: quantitative IFT flow-map Jacobian estimates and uniform-in-`h` Doeblin minorization (Lemma 4.2).
- `Papers/arxiv_2606_13234/LyapunovParams.lean`, `LyapunovDrift.lean`, `GeometricErgodicity.lean`: explicit quadratic Lyapunov weights, one-step and skeleton drift bounds (Lemma 4.3), and uniform-in-`h` geometric ergodicity of `[SEBES]` (Theorem 4.1).
- `Papers/arxiv_2606_13234/DiscretePoisson.lean`, `RegularityClasses.lean`, `GibbsDecay.lean`, `SebesTaylorStar.lean`, `EKernelMoments.lean`, `EKernelRegularity.lean`, `ErrorExpansionSB.lean`, `ErrorExpansionE.lean`, `ErrorExpansion.lean`: discrete Poisson equation and uniform `L^∞_V` bounds, polynomial-weighted Gibbs regularity classes, adjoint Taylor expansion `T^*_SEBES`, five-stage adjoint Taylor stripping, weak error representation (Theorem 4.4), and `O(h^2)` convergence in weighted TV, TV, bounded-Lipschitz, and `1`-Wasserstein metrics (Corollary 4.5).
- `Papers/arxiv_2606_13234/Witnesses.lean`: Section 6 bivariate Gaussian-mixture non-vacuity witness and Case-1 counterexample/repair for `main.tex:1264`.
