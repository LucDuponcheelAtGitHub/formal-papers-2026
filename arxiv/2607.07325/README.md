# Taming nonlinear energy diffusion: The case of time-crystal energy condensates

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical model and analytical derivations in P. I. Hurtado and G. Cortés-Guillén, *Taming nonlinear energy diffusion: The case of time-crystal energy condensates* (`arXiv:2607.07325v1`).

## Source & Attribution

- **Title**: *Taming nonlinear energy diffusion: The case of time-crystal energy condensates*
- **Author(s)**: P. I. Hurtado, G. Cortés-Guillén
- **Copyright**: Copyright © 2026 P. I. Hurtado, G. Cortés-Guillén (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.07325 (`arXiv:2607.07325v1`); arXiv cond-mat.stat-mech (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, identities, asymptotic expansions, integral evaluations, and stability results in Sections II–IV of `arXiv:2607.07325v1` (`controlling-energy-diffusion-subm-v3.tex`) are formalized in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`). Figures 1–4 report empirical kinetic Monte Carlo simulation trajectories and numerical measurements, which lie outside the deductive scope of the formalization.

## Module Overview

- [`Papers/arxiv_2607_07325.lean`](Papers/arxiv_2607_07325/): Root export module re-exporting all four formalization components.
- [`Papers/arxiv_2607_07325/MicroscopicModel.lean`](Papers/arxiv_2607_07325/MicroscopicModel.lean): Periodic 1D lattice configurations on `ZMod L`, pair energies, escape rates, pair selection probabilities, exponential waiting-time density, stochastic energy-conserving collision updates (Eq. (1)), microscopic energy current (Eq. (4)), local detailed balance (Eqs. (2)–(3)), and uniqueness and unbiased `χ → 0` limit of the exponentially tilted collision density (Eq. (5)).
- [`Papers/arxiv_2607_07325/MasterEquationAndCurrent.lean`](Papers/arxiv_2607_07325/MasterEquationAndCurrent.lean): Continuous-time Markov jump generator (Eqs. (6)–(8)), exact bond-cancellation derivation of the discrete continuity equation (Eqs. (9)–(10)), closed-form average collision parameter via integration by parts (Eq. (11)), weak-field `χ = E / L` expansion with remainder bounds (Eq. (12)), and the diffusive hydrodynamic scaling limit `∂_t ρ + ∂_x j = 0` (Eq. (13)).
- [`Papers/arxiv_2607_07325/HydrodynamicCoefficients.lean`](Papers/arxiv_2607_07325/HydrodynamicCoefficients.lean): Local equilibrium product measure (Eq. (14)), first-order gradient expansion and symmetrization (Eqs. (15)–(17)), change-of-variables derivation of the polar transport integrals (Eqs. (18)–(19)), diffusivity `D(ρ)` and mobility `σ(ρ)` transport coefficients (Eqs. (20)–(22)), Einstein-like relation `σ(ρ) = 2 ρ^2 D(ρ)`, and closed-form power-law kernel transport coefficients for `β > -3` and `β = 0` (Eqs. (23)–(24)).
- [`Papers/arxiv_2607_07325/PackingFieldTimeCrystal.lean`](Papers/arxiv_2607_07325/PackingFieldTimeCrystal.lean): Complex `m`th-order spatial packing order parameter `z_m[ρ]` (Eq. (26)), `m`th-order packing field `ℰ_x^{(m)}[ρ]` in polar and coordinate-free forms (Eq. (25)), dynamic multi-mode field superpositions (Eq. (28)), linear stability analysis around homogeneous profiles with critical coupling `λ_c^{(m)} = 4π m D(ρ₀) ρ₀ / σ(ρ₀) = 2π m ρ₀⁻¹` (Eq. (27)), and exact traveling-wave solutions of the linearized hydrodynamic PDE.
- `## Formalization Notes`: Notes on compiled source statements (`None.`).
