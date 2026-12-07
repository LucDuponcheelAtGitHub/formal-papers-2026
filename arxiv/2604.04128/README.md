# Quantization of Lagrangian Descriptors

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Quantization of Lagrangian Descriptors* (`arXiv:2604.04128`).

## Source & Attribution

- **Title**: *Quantization of Lagrangian Descriptors*
- **Author(s)**: Javier Jiménez-López, V. J. García-Garrido
- **Copyright**: Copyright © 2026 Javier Jiménez-López, V. J. García-Garrido (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.04128 (`arXiv:2604.04128v1`); arXiv math.DS (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions and proofs in `Papers/arxiv_2604_04128/` are verified in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

The formalization covers every analytical definition and derivation in `final_version.tex`:
- **Classical Lagrangian descriptors** (`Section 2`, `Eqs. (1)–(3)`): Hamiltonian vector fields on canonical symplectic phase space (`TauCeti.stdSymplecticForm`), the general Lagrangian descriptor integral `ℒ(x, t₀, T)`, and the `M_{1/2}` velocity-norm integrand.
- **Path-integral & Lefschetz thimble formalism** (`Section 3`, `Eqs. (4)–(14)`): Natural mechanical Hamiltonians with symmetric positive-definite mass matrices, configuration-space action functionals, Legendre identity, quadratic kinetic expansion of `ΔS[η; q_cl]`, normalized thimble expectation values, product centered Gaussian moment identities, normalized transverse level-set coordinates, and the root-mean-square broadening functional.
- **1-DoF Hamiltonian saddle & quantum manifold broadening** (`Section 4`, `Eqs. (15)–(35)`): Linearized saddle Hamiltonian `H(q, p) = (λ / 2)(p² - q²)`, eigenvalues `±λ`, flow invariance of the unstable (`𝒲^u`) and stable (`𝒲^s`) manifolds, action separation under the Euler-Lagrange equation and Dirichlet boundary conditions, Dirichlet Sturm-Liouville eigenfunctions `ϕ_n(t) = (1 / √T) sin(k_n (t + T))`, `L²([-T, T])`-orthonormality and derivative orthogonality, steepest-descent contour rotation `c_n = e^{iπ/4} y_n`, instantaneous transverse variance `⟨|δu(t)|²⟩` (Eq. (32)), root-mean-square manifold broadening `σ_rms = √(N / (4 T λ))` for both `𝒲^u` and `𝒲^s` (Eq. (33)), the cutoff-independent ratio `σ_rms^{(1)} / σ_rms^{(2)} = √((λ₂ T₂) / (λ₁ T₁))` (Eq. (34)), and classical saddle Lagrangian descriptor evaluation (Eq. (35)).

Numerical colormap and Monte Carlo sampling plots (`Fig. 1` and `Fig. 2` in the preprint) illustrate the analytical broadening formula numerically and are outside the scope of the formal theorems.

## Formalization Notes

- **Classical saddle Lagrangian descriptor prefactor (Eq. (35))**: Substituting the 1-DoF saddle Hamiltonian vector field `(q̇, ṗ) = (λ p, λ q)` from Eq. (15) into the `M_{1/2}` Lagrangian descriptor definition in Eqs. (1)–(3) yields `ℒ_cl(q₀, p₀, T) = √λ ∫_{-T}^{T} (|q_cl(t)|^{1/2} + |p_cl(t)|^{1/2}) dt` for `λ ≥ 0`. The displayed Eq. (35) in the preprint omits the constant prefactor `√λ`, which cancels in normalized comparisons between classical and quantum descriptors. The formalized theorem `Papers.arxiv_2604_04128.saddleClassicalLD_eq` retains the exact `√λ` prefactor following directly from Eqs. (1)–(3).
- **Argument order in Eq. (17)**: In Eq. (17) of the preprint, the phase-space action integrand is printed as `p q̇ - H(p, q)` with reversed argument order relative to `H(q, p)` in Eq. (15), whereas the resulting configuration-space action in Eq. (18) uses `H(q, p) = (λ / 2)(p² - q²)`. The formalization follows the intended `H(q, p)` convention of Eqs. (15) and (18).

## Module Structure

- [`Papers/arxiv_2604_04128.lean`](Papers/arxiv_2604_04128/): Root module re-exporting all formalization submodules.
- [`Papers/arxiv_2604_04128/Defs.lean`](Papers/arxiv_2604_04128/Defs.lean): Definitions of Lagrangian descriptors, actions, thimble expectations, transverse coordinates, and 1-DoF saddle spectral-thimble objects.
- [`Papers/arxiv_2604_04128/Formalism.lean`](Papers/arxiv_2604_04128/Formalism.lean): General properties of Hamiltonian vector fields, Lagrangian descriptors, Legendre transforms, product Gaussian expectations, and transverse coordinates.
- [`Papers/arxiv_2604_04128/SaddleSpectral.lean`](Papers/arxiv_2604_04128/SaddleSpectral.lean): 1-DoF saddle phase-space geometry, quadratic action separation, Dirichlet Sturm-Liouville spectral expansion, and steepest-descent thimble rotation.
- [`Papers/arxiv_2604_04128/Broadening.lean`](Papers/arxiv_2604_04128/Broadening.lean): Transverse fluctuation variance, mode-energy cancellation, `σ_rms = √(N / (4 T λ))`, cutoff-independent ratio, and classical saddle Lagrangian descriptor.
