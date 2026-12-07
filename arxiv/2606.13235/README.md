# arXiv:2606.13235 — Analysis of a nonisothermal Maxwell--Stefan system with degenerate thermal conductivity

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Analysis of a nonisothermal Maxwell--Stefan system with degenerate thermal conductivity*
- **Author(s)**: Stefanos Georgiadis
- **Copyright**: Copyright © 2026 Stefanos Georgiadis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.13235 (`arXiv:2606.13235`, `arXiv:2606.13235v1`); arXiv math.AP (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization (`Papers.arxiv_2606_13235`) uses **only standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) — zero custom axioms and zero `sorry`s.

Because Theorems 2 and 3 do not hold under the paper's standing assumptions `(A1)--(A5)` and `\sum_{i=1}^n \rho_i = 1` for non-constant initial temperatures, this formalization proves **formal refutations (`¬ Theorem2Statement`, `¬ Theorem3Statement`)** on a concrete three-species system satisfying all standing hypotheses `(A1)--(A5)` and `D_{ij} = D_{ji} > 0`, omits the strictly dependent downstream existence and limit-passage arguments, formalizes the sound Section 1 and Section 3 algebraic, conductivity, initial-data truncation, and renormalized-testing estimates ([`RenormalizedTruncation.lean`](Papers/arxiv_2606_13235/RenormalizedTruncation.lean)), and verifies non-vacuity via an explicit homogeneous `WeakSolution` for constant initial temperature `θ^0 ≡ 1` ([`constantDatumWeakSolution`](Papers/arxiv_2606_13235/Refutation.lean)).

## Mathematical Summary

1. **Setup and target definitions ([`Defs.lean`](Papers/arxiv_2606_13235/Defs.lean))**:
   - Canonical carriers: `Space3 := EuclideanSpace ℝ (Fin 3)`, `W1pSpace Ω p := TauCeti.W1p volume Ω p`, `H1Space Ω := W1pSpace Ω 2`, `H1Dual Ω := StrongDual ℝ (H1Space Ω)`, `ApproxTestSpace Ω := W1pSpace Ω (ENNReal.ofReal (16/5))`, `ApproxTestDual Ω := StrongDual ℝ (ApproxTestSpace Ω)`, `IsBoundedLipschitzDomain`, `HasSpaceTimeWeakGrad`, `MemBochnerL2H1`, `TestFunction` (`𝓓`), and `RadonSignedMeasure`.
   - Standing assumptions `(A1)--(A5)` (`SystemAssumptions`), constitutive laws (`degenerateConductivity`, `idealGasEnthalpy`, `speciesPartialPressure`), distributional Maxwell--Stefan linear system (`IsMaxwellStefanLinearSystem`), zero-sum constraint (`IsZeroFluxSum`), degenerate heat flux (`IsDegenerateHeatFlux`), `WeakSolution`, `Theorem2Statement`, regularized `ApproxSolution` (`∂_t θ^{σ,ε} ∈ L^{16/11}(0, T; W^{-1, 16/11}(Ω))`), and `Theorem3Statement`.
2. **Structural collapse ([`LinearSystemCollapse.lean`](Papers/arxiv_2606_13235/LinearSystemCollapse.lean))**:
   - Summing Eq. (1.3) over `i ∈ {1, ..., n}` cancels the friction left-hand side pointwise by symmetry `D_{ij} = D_{ji}` (`maxwellStefan_skew_sum_zero`).
   - Summing the right-hand side with `\sum_i \rho_i = 1` gives `\langle \nabla\theta, \Phi \rangle = 0` in `\mathcal{D}'((0, T) \times \Omega, \mathbb{R}^3)` (`spatialGradDistPairing_temp_eq_zero`).
   - Consequently, for connected bounded Lipschitz `\Omega`, every `WeakSolution` and every `ApproxSolution` has zero spatial weak temperature gradient (`WeakSolution.hasSpaceTimeWeakGrad_zero`, `ApproxSolution.grads_ae_zero`), zero heat flux `J_e = 0` a.e. (`WeakSolution.heatFlux_ae_zero`, `ApproxSolution.heatFlux_ae_zero`), and forces the initial temperature to satisfy `\int_\Omega \theta^0 v = c_0 \int_\Omega v` for all `v ∈ H^1(\Omega)` (`WeakSolution.initialTemp_orthogonal_h1`) or for `\theta^\sigma(\cdot, 0)` against all `v ∈ W^{1, 16/5}(\Omega)` (`ApproxSolution.initialTemp_orthogonal_w1p`).
3. **Formal disproofs and non-vacuity ([`Refutation.lean`](Papers/arxiv_2606_13235/Refutation.lean))**:
   - On `Ω = B(0, 1) ⊂ ℝ³`, `n = 3`, `D = 1`, `T = 1`, `α = 1/2`, `ρ_i^0 = 1/3`, and smooth non-constant `θ^0(x) = 1 + ‖x‖²` (`counterexampleAssumptions`, verified non-constant in `counterexample_theta0_not_ae_const`), no `WeakSolution` exists (`not_exists_weakSolution_counterexample`) and no `ApproxSolution` exists for `0 < σ < 1/2` (`not_exists_approxSolution_of_small_sigma_counterexample`), formally refuting `Theorem2Statement` (`not_theorem2Statement`) and `Theorem3Statement` (`not_theorem3Statement`), while any `ApproxSolution` has vanishing thermal entropy production (`approxHeatDissipation_ae_zero`).
   - For spatially constant initial temperature `θ^0 ≡ 1` (`constantDatumAssumptions`), an explicit homogeneous `WeakSolution` satisfies both regularity and the entropy inequality (`constantDatum_weakSolution_regularity_entropy`).
4. **Sound algebraic and truncation estimates ([`RenormalizedTruncation.lean`](Papers/arxiv_2606_13235/RenormalizedTruncation.lean))**:
   - Vanishing of the enthalpy-flux sum `∑_j (h_j / ρ_j) J_j = 0` (`enthalpyFluxSum_eq_zero`), Section 3 dissipation identities (`approxHeatDissipation_pointwise`, `renormEnergy_dissipation_pointwise`, `approxHeatFlux_coeff_decomp`), exact `(α + 2)` normalization scaling between Eq. (3.9) and Eq. (3.8) (`renormEnergy_prelim_coeff_scaling`), truncated test-function bounds Eq. (3.10) (`truncBeta`, `truncAntideriv`, `tendsto_truncAntideriv_atTop`), regularized initial-data bounds and `L^1` convergence of `log θ^σ` (`approxInitialDensity_bounds`, `tendsto_approxInitialDensity`, `approxInitialTemp_mem_Icc`, `log_approxInitialTemp_eq`, `abs_log_approxInitialTemp_le`, `tendsto_log_approxInitialTemp`), quadratic conductivity growth bounds (`approxConductivity_bounds`), density-entropy bounds (`density_entropy_term_bounds`, `density_entropy_integral_bounds`), logarithmic growth (`log_le_one_add_rpow`), and the compactness exponent identity (`compactness_exponent_identity`).

See [Formalization Notes](#formalization-notes) for detailed mathematical discrepancies between the source preprint and the formalized statements.

## Formalization Notes

This note records mathematical discrepancies identified during the Lean 4 formalization of Stefanos Georgiadis, *Analysis of a nonisothermal Maxwell--Stefan system with degenerate thermal conductivity* (`arXiv:2606.13235v1`, `main.tex`). All refutations and algebraic verifications below are formally machine-checked under standard Lean axioms in [`Papers/arxiv_2606_13235/`](.).

### 1. Collapse of the Maxwell--Stefan Linear System and Refutation of Theorems 2 and 3

* **Source locations**: `main.tex`: Eq. (1.3) (`main.tex:87`), Eq. (1.4) (`main.tex:88`), constitutive relations (`main.tex:102--106`), Definition 1 (`main.tex:188--199`), Theorem 2 (`main.tex:201--220`), Theorem 3 (`main.tex:222--246`), and Section 3 approximate formulation (`main.tex:270--284`).
* **Formal Lean declarations**:
  [`maxwellStefan_skew_sum_zero`](Papers/arxiv_2606_13235/LinearSystemCollapse.lean),
  [`spatialGradDistPairing_temp_eq_zero`](Papers/arxiv_2606_13235/LinearSystemCollapse.lean),
  [`WeakSolution.initialTemp_orthogonal_h1`](Papers/arxiv_2606_13235/LinearSystemCollapse.lean),
  [`ApproxSolution.initialTemp_orthogonal_w1p`](Papers/arxiv_2606_13235/LinearSystemCollapse.lean),
  [`counterexampleAssumptions`](Papers/arxiv_2606_13235/Refutation.lean),
  [`counterexample_theta0_not_ae_const`](Papers/arxiv_2606_13235/Refutation.lean),
  [`not_exists_weakSolution_counterexample`](Papers/arxiv_2606_13235/Refutation.lean),
  [`not_exists_approxSolution_of_small_sigma_counterexample`](Papers/arxiv_2606_13235/Refutation.lean),
  [`not_theorem2Statement`](Papers/arxiv_2606_13235/Refutation.lean), and
  [`not_theorem3Statement`](Papers/arxiv_2606_13235/Refutation.lean).
* **Discrepancy**:
  Under the standing assumptions `(A5)` (`R_i = c_i = 1`) and `ρ = ∑_{i=1}^n ρ_i = 1` (`main.tex:104--106`), the thermodynamic driving forces are given by `d_i = \nabla(ρ_i θ)` (`main.tex:102`). Summing Eq. (1.3) (`main.tex:87`) over `i = 1, ..., n` cancels the left-hand side identically because `D_{ij} = D_{ji} > 0` (`maxwellStefan_skew_sum_zero`), whereas summing the right-hand side gives
  $$\sum_{i=1}^n \nabla(\rho_i \theta) = \nabla\Bigl(\sum_{i=1}^n \rho_i\,\theta\Bigr) = \nabla\theta = 0 \quad \text{in } \mathcal{D}'((0, T) \times \Omega, \mathbb{R}^3)$$
  (`spatialGradDistPairing_temp_eq_zero`). For any connected domain `Ω`, this forces `θ(t, ·)` to be spatially constant for a.e. `t`. By Eq. (1.5), `J_e = -κ(θ) ∇θ = 0` a.e., so the weak energy equation Eq. (2.2) reduces to `∂_t θ = 0` in `L^2(0, T; (H^1(Ω))^*)` (and in `L^{16/11}(0, T; (W^{1, 16/5}(Ω))^*)` for the approximate system at `main.tex:282`). Combining these implies `θ(t, x) = c_0` a.e. on `(0, T) × Ω` and forces the initial datum `θ^0` to satisfy `\int_\Omega θ^0(x) v(x) dx = c_0 \int_\Omega v(x) dx` for all `v ∈ H^1(Ω)` (`WeakSolution.initialTemp_orthogonal_h1`), and similarly forces `θ^σ(·, 0)` to be orthogonal to mean-zero `W^{1, 16/5}(Ω)` functions (`ApproxSolution.initialTemp_orthogonal_w1p`).
  - Physically, in an ideal-gas mixture under `R_i = 1` and `p = ρ θ = ∑_i ρ_i θ`, the Gibbs--Duhem / Dalton pressure gradient is `\nabla p = \nabla\theta`; balancing only the `n` friction equations Eq. (1.3) without an independent pressure variable or bulk momentum equation forces `\nabla p = 0`, which freezes `θ` to a constant when `∑_i ρ_i = 1` is normalized.
* **Counterexample**:
  `counterexampleAssumptions` sets `n = 3`, `Ω = B(0, 1) ⊂ ℝ³`, `T = 1`, `α = 1/2`, `D_{ij} = 1`, `ρ_i^0 = 1/3`, and `θ^0(x) = 1 + ‖x‖²` (verified non-constant a.e. in `counterexample_theta0_not_ae_const`). All standing hypotheses `(A1)--(A5)` hold, yet testing `H^1` orthogonality against `v(x) = 1 + ‖x‖² - c_0` yields `1 + ‖x‖² = c_0` a.e. on `B(0, 1)`, a contradiction (`not_exists_weakSolution_counterexample`, refuting `Theorem2Statement` at `main.tex:201--220`).
  - The same obstruction applies to every Section 3 approximate solution `ApproxSolution` (Eq. (1.3) and Eq. (2.2) with `J_e^{σ,ε} = -κ^ε(θ^{σ,ε}) ∇θ^{σ,ε}` and `∂_t θ^{σ,ε} ∈ L^{16/11}(0, T; W^{-1, 16/11}(Ω))`), forcing all three approximate temperature gradients `∇(θ^{σ_m,ε_m})^{α/2}`, `∇ log θ^{σ_m,ε_m}`, and `∇θ^{σ_m,ε_m}` to vanish a.e. (`ApproxSolution.grads_ae_zero`, `approxHeatDissipation_ae_zero`) and forcing `θ^{σ_m}` to coincide with a constant a.e. on `Ω`. Once `0 < σ_m < 1/2`, `θ^{σ_m}(x) = min(max(1 + ‖x‖², σ_m), σ_m^{-1}) = 1 + ‖x‖²` on `B(0, 1)`, proving `IsEmpty (ApproxSolution counterexampleAssumptions σ ε)` (`not_exists_approxSolution_of_small_sigma_counterexample`) and refuting `Theorem3Statement` at `main.tex:222--246` (`not_theorem3Statement`).
  - Conversely, when `θ^0 ≡ 1` is constant (`constantDatumAssumptions`), the homogeneous constant state solves `WeakSolution`, `SatisfiesExistenceRegularity`, and `SatisfiesEntropyInequality` (`constantDatum_weakSolution_regularity_entropy`).
* **Formalized negations and downstream results not formalized**:
  - **Theorem 2 (`main.tex:201--220`, `arXiv:2606.13235v1`)**: the literal statement as formalized is negated in `Papers.arxiv_2606_13235.not_theorem2Statement` (via `Papers.arxiv_2606_13235.not_exists_weakSolution_counterexample` on `Papers.arxiv_2606_13235.counterexampleAssumptions` with `n = 3`, `Ω = B(0, 1) ⊂ ℝ³`, `ρ_i^0 = 1/3`, `θ^0(x) = 1 + ‖x‖²`). Downstream results not formalized because they depend on Theorem 2: Section 3's existence assertion for regularized approximate solutions (Eqs. (3.3)–(3.4), `main.tex:279--283`; Eq. (3.5), `main.tex:286--297`) and the subsequent uniform a priori estimates, Aubin--Lions--Dubinskii temperature compactness, weak-limit identification, and passage to the limit as `σ, ε → 0` (`main.tex:304--580`), all of which presuppose approximate solutions for general `(A2)` initial data.
  - **Theorem 3 (`main.tex:222--246`, `arXiv:2606.13235v1`)**: the literal statement as formalized is negated in `Papers.arxiv_2606_13235.not_theorem3Statement` (via `Papers.arxiv_2606_13235.not_exists_approxSolution_of_small_sigma_counterexample`, showing `IsEmpty (ApproxSolution counterexampleAssumptions σ ε)` for every `0 < σ < 1/2`). Downstream results not formalized because they depend on Theorem 3: Section 4's weak-\* extraction of the Radon entropy-production measure `μ` and defect measure `\mathfrak m` (`main.tex:587--666`), which assumes a sequence of approximate solutions `(ρ^m, θ^m, J^m)` with `σ_m, ε_m → 0`.

### 2. Dual Space Pairing for Homogeneous Neumann Conditions (`main.tex:198`, `main.tex:204--210`, `main.tex:282`)

* **Source locations**: `main.tex`, Definition 1 (`main.tex:191--198`), Theorem 2 (`main.tex:204--211`), `main.tex:282`, and `main.tex:394--404`.
* **Discrepancy**:
  `main.tex:198` describes the duality brackets `\langle \cdot, \cdot \rangle` for test functions `φ, ψ ∈ L^2(0, T; H^1(Ω))` as the pairing `W^{-1,2}(Ω) × H^1(Ω)`, where `W^{-1,2}(Ω)` standardly denotes `(H_0^1(Ω))^*` rather than `(H^1(Ω))^*` (and similarly `main.tex:282` writes `W^{-1, 16/11}(Ω)`). Under the no-flux Neumann boundary conditions `(A3)` (`main.tex:183`, `main.tex:404`), testing with arbitrary `H^1(Ω)` (resp. `W^{1, 16/5}(Ω)`) functions requires `∂_t ρ_i, ∂_t θ ∈ L^2(0, T; (H^1(Ω))^*)` (resp. `∂_t θ^{σ,ε} ∈ L^{16/11}(0, T; (W^{1, 16/5}(Ω))^*)`), which are the strong dual spaces `H1Dual Ω := StrongDual ℝ (H1Space Ω)` and `ApproxTestDual Ω := StrongDual ℝ (ApproxTestSpace Ω)` used in `Defs.lean`.
