# Variance of the $SIS$ Epidemic on Networks: A Diffusion Approximation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical derivations in Lucija Nora Farkaš, Sebastian Morel Balbi, Hrvoje Štefančić, István Zoltán Kiss, and Vinko Zlatić, *Variance of the $SIS$ Epidemic on Networks: A Diffusion Approximation* (`arXiv:2607.03300v1`).

## Source & Attribution

- **Title**: *Variance of the $SIS$ Epidemic on Networks: A Diffusion Approximation*
- **Author(s)**: Lucija Nora Farkaš, Sebastian Morel Balbi, Hrvoje Štefančić, István Zoltán Kiss, Vinko Zlatić
- **Copyright**: Copyright © 2026 Lucija Nora Farkaš, Sebastian Morel Balbi, Hrvoje Štefančić, István Zoltán Kiss, Vinko Zlatić (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.03300 (`arXiv:2607.03300v1`); arXiv cond-mat.stat-mech (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Formalization Overview

All mathematical definitions, identities, derivatives, and matrix derivations in Sections 2.1–3.2 (and the analytical threshold and sample-covariance formulas in Section 3.3) of `arXiv:2607.03300v1` are formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` placeholders:

1. **Exact Continuous-Time Markov Chain (CTMC) $SIS$ Dynamics & AME Framework (Sections 2.1–2.3)**:
   - Vertex and half-edge conservation laws ($S + N_I = |V|$, $X_{II} + 2X_{SI} + X_{SS} = \sum_i k_i$), total network infection and recovery rates ($\beta[SI]$ and $\gamma N_I$), absorbing all-susceptible configuration, and decompositions of $[SI]$, $X_{SS}$, $[SSI]$, and $[ISI]$ over degree-neighborhood compartments $X_{S_{k,m}}$.
   - Gleeson's approximate master equation (AME) marginal identities ($1 - \rho_k = \sum_{m=0}^k \phi(S, m \mid k)$, $\phi(S) = 1 - \rho$), uniform recovery rate closure ($\gamma_S = \gamma_I = \gamma$), discrete probability-conservation telescoping across $m \in \{0, \dots, k\}$, and the total ODE count $(2 + k_{\max} + k_{\min})(1 + k_{\max} - k_{\min})$.
   - Exact single-event 3D jump vectors $\Delta \mathbf{X}_i^{S \to I}$ and $\Delta \mathbf{X}_i^{I \to S}$, the unclosed 3D generator drift system for $(X_S, X_{SI}, X_{SS})$, and the exact variance evolution identity for $\frac{d}{dt}\Var(S)$.

2. **Hypergeometric Neighborhood Closure, Closed Drift, Jacobian & Diffusion Matrices (Section 3.1 & Tables 1–3)**:
   - Exact finite-population falling-factorial and joint falling-factorial moments of the hypergeometric distribution (`PaperLib.Probability.Distributions.HypergeometricMoments`), yielding the hypergeometric wedge expectations and large-$N$ macroscopic closures in terms of the normalized $r$-star motif factor $\kappa_S^{(r)}$.
   - Equivalence of $\kappa_S^{(r)}$ with conditional falling-factorial and binomial expectations $\langle (k)_r \mid S \rangle / \langle k \mid S \rangle^r$.
   - Exact entrywise partial derivatives of the reduced 3D closed drift matching every entry of the $3 \times 3$ Jacobian matrix $\mathbf{J}$ (Table 1).
   - Exact falling-factorial polynomial decompositions of the rate-weighted event jump outer products, proving that large-$N$ hypergeometric closure recovers every entry of the infection diffusion matrix $\mathbf{B}^{S \to I}$ (Table 2) and recovery diffusion matrix $\mathbf{B}^{I \to S}$ (Table 3), as well as symmetry of $\mathbf{B} = \mathbf{B}^{S \to I} + \mathbf{B}^{I \to S}$ and preservation of symmetry under the Lyapunov operator $\mathbf{J}\mathbf{C} + \mathbf{C}\mathbf{J}^{\mathsf{T}} + \mathbf{B}$.

3. **Wedge-Factor Sensitivity, $k$-Regular Specialization & Analytical Section 3.3 Identities (Sections 3.2–3.3)**:
   - Probability generating function $\psi(\vartheta)$ representation of $\kappa_S^{(r)}$ in the pure $SI$ ($\gamma = 0$) limit and exact derivative $\partial \kappa_S^{(2)} / \partial \phi(S) = \phi(S)^{-1}[\kappa_S^{(2)}(1 - 2\kappa_S^{(2)}) + \kappa_S^{(3)}]$ (with vanishing partial derivatives with respect to $\phi([SI])$ and $\phi([SS])$).
   - General specialization to $k$-regular degree distributions ($\kappa_S^{(2)} = 1 - k^{-1}$, $\kappa_S^{(3)} = (1 - k^{-1})(1 - 2k^{-1})$, and vanishing derivative with respect to $\phi(S)$ and $\phi(S, k)$ for both $SI$ and $SIS$) and the general degree-resolved partial derivative $\partial \kappa_S^{(2)} / \partial \phi(S, k)$.
   - Homogeneous mean-field threshold ratio $\beta / \beta_c = 2$ when $\beta_c = \gamma / k$ and $\beta k = 2\gamma$, symmetry and positive semidefiniteness of the empirical initial sample covariance $\mathbf{C}(0)$, and concrete $k$-regular ($K_4$) and heterogeneous-degree witnesses verifying joint satisfiability.

Empirical Gillespie stochastic simulations and numerical trajectory plots in Section 3.3 are computational experiments outside the formal mathematical theorems.

## Module Map

- `Papers/arxiv_2607_03300.lean`: root umbrella module exporting all formalization leaves.
- `Papers/arxiv_2607_03300/Defs.lean`: CTMC observables, jump vectors, AME densities and drifts, star-motif factors, closed drift, Jacobian, diffusion matrices, PGF, and Lyapunov RHS.
- `Papers/arxiv_2607_03300/StochasticModel.lean`: exact CTMC conservation laws, compartment decompositions, AME mass conservation, unclosed 3D generator drift, and variance ODE.
- `Papers/arxiv_2607_03300/DiffusionClosure.lean`: hypergeometric closure moments, macroscopic wedge closures, `starFactor` equivalences, Jacobian verification, and diffusion matrix derivations.
- `Papers/arxiv_2607_03300/WedgeSensitivity.lean`: $SI$ generating-function sensitivity derivatives, general $k$-regular specialization, degree-resolved partial derivative, threshold scaling, and non-vacuity checks.
- `PaperLib/Probability/Distributions/HypergeometricMoments.lean`: complementary cross-moments and joint falling-factorial moments for `TauCeti.Probability.hypergeometricMeasure`.
