# Continuous Dual Maximizers for Fixed-Reference Entropy-Regularized Wasserstein Barycenters

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Chamila Malagoda Gamage, *Continuous Dual Maximizers for Fixed-Reference Entropy-Regularized Wasserstein Barycenters* (`arXiv:2609.20316v1`).

## Source & Attribution

- **Title**: *Continuous Dual Maximizers for Fixed-Reference Entropy-Regularized Wasserstein Barycenters*
- **Author(s)**: Chamila Malagoda Gamage
- **Copyright**: Copyright © 2026 Chamila Malagoda Gamage (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.20316 (`arXiv:2609.20316v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalized Results

All definitions, lemmas, propositions, theorems, and corollaries of `arXiv:2609.20316v1` are formalized in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Primal Problem, Existence, and Uniqueness** (`Defs.lean`, `PrimalExistence.lean`):
   - Fixed-reference entropy-regularized barycenter functional $\mathcal{F}_\epsilon(\boldsymbol{\gamma})$ and infimum value $\mathsf{EBC}_{\epsilon,\eta}(\nu_1,\dots,\nu_p)$ over probability couplings with fixed first marginals $\nu_i$ and common second marginal on compact metric spaces.
   - Weak compactness of the feasible coupling set, weak lower semicontinuity and strict convexity of $\mathcal{F}_\epsilon$, and existence and uniqueness of the optimal tuple $(\gamma_{1,\epsilon},\dots,\gamma_{p,\epsilon})$ and barycenter $\nu_\epsilon$.
2. **Primal--Dual Gap and Weak Duality** (`DualityGap.lean`):
   - Exact Fenchel--Bregman gap identity between $\mathcal{F}_\epsilon(\boldsymbol{\gamma})$ and $\epsilon + J_\epsilon(\boldsymbol{\phi},\boldsymbol{\psi})$ for admissible continuous potentials $(\boldsymbol{\phi},\boldsymbol{\psi}) \in \mathcal{A}_C$, weak duality, and characterization of zero gap via $\frac{d\gamma_i}{d\xi_i} = \exp((\phi_i+\psi_i-c_i)/\epsilon)$ $\xi_i$-almost everywhere.
3. **Source and Barycentric Target Transforms** (`SourceTransform.lean`, `TargetTransform.lean`):
   - Variational monotonicity and strict characterization for the source transform $\mathcal{T}_i$ and barycentric target transform $\mathcal{B}_i$, translation invariance, sup-norm bounds, continuity moduli, and Gibbs integral normalization.
4. **Continuous Dual Attainment, Regularity, and Strong Value Duality** (`DualBounds.lean`, `DualAttainment.lean`, `StrongDuality.lean`):
   - Existence of a continuous dual maximizer $(\boldsymbol{\phi}^*,\boldsymbol{\psi}^*) \in \mathcal{A}_C$ via source transformation, additive gauge normalization, barycentric target transformation, and Arzelà--Ascoli compactness.
   - Transform fixed-point identities $\phi_i^* = \mathcal{T}_i\psi_i^*$, $\psi_i^* = \mathcal{B}_i(\boldsymbol{\phi}^*)$, modulus bounds, and Lipschitz regularity when the costs $c_i$ are Lipschitz.
   - Strong value duality $\mathsf{EBC}_{\epsilon,\eta}(\nu_1,\dots,\nu_p) = \epsilon + \sup_{(\boldsymbol{\phi},\boldsymbol{\psi})\in\mathcal{A}_C} J_\epsilon(\boldsymbol{\phi},\boldsymbol{\psi})$.
5. **Primal--Dual Relations, Barycenter Density, and Gauge Uniqueness** (`OptimalityRelations.lean`):
   - Exponential Gibbs representation of every optimal transport plan, the barycentric Schrödinger marginal equations, explicit continuous strictly positive density $\frac{d\nu_\epsilon}{d\eta}(y) = \prod_{j=1}^p A_j^*(y)^{\lambda_j}$, mutual absolute continuity between $\nu_\epsilon$ and $\eta$, and uniqueness of continuous dual maximizers modulo additive gauge shifts $\sum_{i=1}^p \lambda_i a_i = 0$.

## Module Layout

- `Papers/arxiv_2609_20316.lean`: Root module importing and re-exporting all formalization components.
- `Papers/arxiv_2609_20316/Defs.lean`: Core definitions, admissible potential structure, entropic transforms, continuity moduli, and equational API.
- `Papers/arxiv_2609_20316/PrimalExistence.lean`: Existence and uniqueness of optimal transport plans and barycenter.
- `Papers/arxiv_2609_20316/DualityGap.lean`: Primal--dual Fenchel--Bregman gap identity and weak duality.
- `Papers/arxiv_2609_20316/SourceTransform.lean`: Source entropic transform variational optimality, translation invariance, bounds, and Gibbs normalization.
- `Papers/arxiv_2609_20316/TargetTransform.lean`: Reverse and barycentric target transform optimality, continuity moduli, and uniform bounds.
- `Papers/arxiv_2609_20316/DualBounds.lean`: Additive gauge invariance, weighted soft-maximum nonnegativity, upper boundedness, and two-sided dual value bounds.
- `Papers/arxiv_2609_20316/DualAttainment.lean`: Continuous dual attainment via Arzelà--Ascoli and regularity of dual maximizers.
- `Papers/arxiv_2609_20316/StrongDuality.lean`: Gibbs plan construction and strong value duality.
- `Papers/arxiv_2609_20316/OptimalityRelations.lean`: Primal--dual optimality system, barycenter density, gauge uniqueness, and non-vacuity witness.
