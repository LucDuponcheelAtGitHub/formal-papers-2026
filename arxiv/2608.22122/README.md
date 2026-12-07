# From Individual-Based Stochastic Epidemics to Heterogeneous SIR Equations (`arXiv:2608.22122v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the paper *From Individual-Based Stochastic Epidemics to Heterogeneous SIR Equations* (`arXiv:2608.22122v1`, math.PR, 2026) by Olga Izyumtseva, Wasiur R. KhudaBukhsh, M. Gabriela M. Gomes, and Grzegorz A. Rempala.

All definitions and theorems live in `namespace Papers.arxiv_2608_22122` and are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom or literature axioms.

## Source & Attribution

- **Title**: *From Individual-Based Stochastic Epidemics to Heterogeneous SIR Equations*
- **Author(s)**: Olga Izyumtseva, Wasiur R. KhudaBukhsh, M. Gabriela M. Gomes, Grzegorz A. Rempala
- **Copyright**: Copyright © 2026 Olga Izyumtseva, Wasiur R. KhudaBukhsh, M. Gabriela M. Gomes, Grzegorz A. Rempala (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.22122v1 (`arXiv:2608.22122v1`); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Coverage & Scope

Every formalizable mathematical definition, proposition, theorem, remark, and proof in the compiled source (`main.tex`) is formalized under standard Lean axioms:

- **Section 2 (`sec:model`)**: Finite-population mixed-Sellke model (`MixedSellkeEpidemic`), susceptibility Laplace transform `G(a)`, derivative `G'(a)`, global Lipschitz continuity, conditional and marginal threshold survival laws (`sellkeThresholdOfPair_expMeasure_Ioi`, `mixedSellkeThresholdLaw_Ioi_ofReal`), and an explicit product probability-space witness (`mixedSellkeEpidemicOfMeasure` on `(MixedSellkeSampleSpace, mixedSellkeMeasure μ)`) satisfying all assumptions jointly (`nonvacuous_mixedSellke_gamma`).
- **Section 3 & Appendix A (`sec:limit`, `thm:1`, `app:general-proof`)**: Random-sample-size Glivenko–Cantelli convergence (`tendstoInMeasure_empiricalThresholdSurvival_sup`) via Vapnik–Chervonenkis shattering bounds, functional law of large numbers for the Poisson recovery clock (`tendstoInMeasure_recoveryMartingale_sup`), perturbed integral equation and Grönwall stability bound, and Theorem 1 (`tendsto_mixedSellke_fluidLimit`, `tendsto_mixedSellke_fluidLimit_euclidean`).
- **Sections 3.1–3.5 (`prop:selection`, `thm:final_size`, Remark)**: Compartmental ODE representation (`hasDerivAt_detSusceptible`, `hasDerivAt_detInfectious`, `hasDerivAt_detRemoved`), tilted susceptibility measure `μ_a` and mean `λ̄(a)`, selection identity (`hasDerivAt_tiltedSusceptibilityMean`, `tiltedSusceptibilityMean_antitoneOn`), closed 3D compartment equations via `ψ(x) = -G'(G⁻¹(x)) / x`, initial growth and reproduction numbers `R_eff(0)` and `R_0`, final-size relation and heterogeneity reduction (`finalPressure_le_homogeneous`, `finalRemoved_le_homogeneous`, strict inequalities under nondegeneracy and `ι₀ > 0`), the harmonic-mean normalization Remark (`harmonicSusceptibilityRate`, reversal witness `exists_finalRemoved_lt_heterogeneous_of_harmonic`, divergence for `ℙ(Λ = 0) > 0` and `Gamma(α, κ)` with `α ≤ 1`), and conditional/marginal survival laws (`conditionalSurvival_eq_exp`, `marginalSurvival_eq_susceptibilityLaplace`, `hasDerivAt_conditionalHazard`).
- **Section 4 (`sec:examples`)**: All five finite-dimensional ODE closures — Gamma power-law closure and homogeneous limit `α → ∞`, Poisson logarithmic closure and resistant atom `e^(-θ)`, Negative-Binomial overdispersed difference-of-powers closure (`E[Λ] < Var(Λ)` and atom `p^r`), Finite-Discrete `(m + 2)`-dimensional multigroup closure, and Inverse-Gaussian rational-logarithmic closure. Figure 1 (`main.tex:1198-1216`, `fig:susceptibility-ode-comparison`) is an illustrative numerical comparison plot (`figures/susceptibility_ode_comparison.png`, not packaged in the arXiv source tarball) whose underlying analytical incidence coefficients and ODE closures are proved in `ExamplesContinuous.lean` and `ExamplesDiscrete.lean`.

## Module Map

- `Papers/arxiv-2608.22122.lean`: Root entrypoint importing all 14 modules below.
- `Papers/arxiv-2608.22122/LaplaceTransform.lean`: Susceptibility Laplace transform `G`, derivatives `G'`, `G''`, global Lipschitz bound, tilted measure `μ_a`, tilted mean `λ̄(a)`, selection identity (`prop:selection`), inverse `G⁻¹`, and closed-form incidence coefficient `ψ`.
- `Papers/arxiv-2608.22122/DeterministicODE.lean`: Unique global solution `detPressure` (`A(t)`) to the one-dimensional IVP and induced `detSusceptible`, `detRemoved`, `detInfectious` trajectories.
- `Papers/arxiv-2608.22122/DeterministicLimit.lean`: Compartmental ODEs, integral equations, closed 3D system in `(s, ι, r)`, initial growth and reproduction numbers, and limiting pressure/final size `(A_∞, s_∞, r_∞)`.
- `Papers/arxiv-2608.22122/FinalSizeAndSurvival.lean`: Final-size comparison (`thm:final_size`), harmonic-mean normalization Remark and inverse-moment analyses, and individual conditional/marginal survival and hazard identities.
- `Papers/arxiv-2608.22122/MixedSellkeModel.lean`: Conditional and marginal Sellke threshold laws, `MixedSellkeEpidemic` model specification, empirical survival, recovery martingale, and pathwise perturbation identity.
- `Papers/arxiv-2608.22122/StochasticEstimates.lean`: Random-sample-size Glivenko–Cantelli uniform convergence (`G_N →^P G`) and Poisson recovery functional LLN (`sup |M_N| →^P 0`).
- `Papers/arxiv-2608.22122/PerturbedIntegralGronwall.lean`: Uniformly vanishing perturbation estimate `sup |η_N| →^P 0` and Grönwall bound for `|A_N(t) - A(t)|`.
- `Papers/arxiv-2608.22122/FluidLimit.lean`: Theorem 1 (`thm:1`) uniform-on-compacts fluid limit in probability (`tendsto_mixedSellke_fluidLimit`, `tendsto_mixedSellke_fluidLimit_euclidean`).
- `Papers/arxiv-2608.22122/MixedSellkeSampleSpace.lean`: Canonical product sample space `(ℕ → ℝ × ℝ) × (ℕ → ℝ≥0)` carrying i.i.d. `(Λ_j, E_j)` pairs and unit-rate Poisson interarrival clock `Y_R`.
- `Papers/arxiv-2608.22122/MixedSellkePressure.lean`: Deterministic-pressure compartment counters, extinction pressure, elapsed time primitive, and pathwise inverted pressure `A_N(t, ω)`.
- `Papers/arxiv-2608.22122/MixedSellkeWitness.lean`: Verification of all `MixedSellkeEpidemic` fields (`mixedSellkeEpidemicOfMeasure`) and joint `Gamma(2, 2)` non-vacuity witness (`nonvacuous_mixedSellke_gamma`).
- `Papers/arxiv-2608.22122/ExamplesContinuous.lean`: Gamma power-law closure (`α → ∞` homogeneous limit) and Inverse-Gaussian rational-logarithmic closure.
- `Papers/arxiv-2608.22122/ExampleNegBin.lean`: Negative-Binomial PMF, mean/variance overdispersion, resistant atom, and difference-of-powers closure.
- `Papers/arxiv-2608.22122/ExamplesDiscrete.lean`: Poisson logarithmic closure (with resistant atom and divergent inverse moment) and Finite-Discrete `(m + 2)`-dimensional multigroup ODE closure.
