# A Lie-Jordan Geometric Formulation of Lindblad Dynamics (`arXiv:2607.04052v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A Lie-Jordan Geometric Formulation of Lindblad Dynamics*
- **Author(s)**: Leonel Bixano, Victor Alberto Cruz-Barriguete, Guillermo López-Alvarez, V. G. Ibarra-Sierra, José Luis Cardoso, Juan Carlos Sandoval-Santana, Alejandro Kunold
- **Copyright**: Copyright © 2026 Leonel Bixano, Victor Alberto Cruz-Barriguete, Guillermo López-Alvarez, V. G. Ibarra-Sierra, José Luis Cardoso, Juan Carlos Sandoval-Santana, Alejandro Kunold (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.04052 (`arXiv:2607.04052v1`); arXiv quant-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, algebraic identities, propositions, lemmas, channel realizations, and Appendix A derivations in `paper-arxiv.tex` (`arXiv:2607.04052v1`), all placed strictly inside `namespace Papers.arxiv_2607_04052`.

- **Canonical carriers**: Finite-dimensional operators are represented on `Matrix ι ι ℂ`, density matrices via `Matrix.IsDensityMatrix`, Hilbert–Schmidt geometry via `Matrix.frobeniusInnerProductSpace` and `OrthonormalBasis`, GKLS generators via `Matrix.gklsGenerator` / `Matrix.IsQDSGenerator` / `Matrix.tracelessSubmodule` / `Matrix.superopExp`, and qubit Pauli matrices via `TauCeti.pauli` and `Mathlib.LinearAlgebra.CrossProduct`.

## Module Map

- [`Papers/arxiv-2607.04052.lean`](Papers/arxiv_2607_04052/): umbrella module exporting all sections and Appendix A.
- [`HilbertSchmidt.lean`](Papers/arxiv_2607_04052/HilbertSchmidt.lean) (Section 2): finite-dimensional operator space $\mathcal{B}(\mathcal{H}) \simeq M_d(\mathbb{C})$, Hermitian operators and state space $\mathcal{S}(\mathcal{H})$, Hilbert–Schmidt inner product and Frobenius equivalence, orthonormal bases, dual coframes $\{\theta^\mu\}$, Parseval/component formulas, and adapted bases with $h_0 = \mathbb{I}/\sqrt{d}$.
- [`LieJordanAlgebra.lean`](Papers/arxiv_2607_04052/LieJordanAlgebra.lean) (Section 3): commutator, anticommutator, Jordan product, Lie and Jordan structure tensors $C_{\mu\nu}{}^\lambda$ and $B_{\mu\nu}{}^\lambda$, ordered-product reconstructions $B \pm C$, superoperators $e_\mu$ and $\widetilde{e}_\mu$, Lie–Jordan derivation identity, closure identities, and mixed tensor $D_{\mu\nu\sigma}{}^\delta$.
- [`LindbladDynamics.lean`](Papers/arxiv_2607_04052/LindbladDynamics.lean) (Sections 4–5): von Neumann component vectorization and $C_{\mu\nu}{}^0 = 0$, intermediate Lie–Jordan linear model, universal trilinear dissipative map $\mathcal{D}(X, Y) Z = XZY - \frac{1}{2}\{YX, Z\}$, universal tensor $\mathcal{D}_{\mu\nu\sigma}{}^\delta$, physical GKLS blocks and Kossakowski contraction, and universal trace annihilation $\mathrm{Tr}[\mathcal{D}(X, Y) Z] = 0$.
- [`InternalTransports.lean`](Papers/arxiv_2607_04052/InternalTransports.lean) (Section 6): internal left and right transports $\nabla^{(\pm)}_\mu$, left and right regular action theorems, ordered Jordan correction $\nabla^{(-J)}_{\mu\nu}$, transport and symmetrized transport forms of $\mathcal{D}_{\mu\nu}$, mixed left–right commutativity $[\nabla^{(-)}_\nu, \nabla^{(+)}_\mu] = 0$, $(3, 1)$-tensorial transformation law and real orthogonality of Hermitian basis changes, affine linear connections with GKLS tangency and positive state-space invariance, and the dictionary with Bixano et al. (`arXiv:2606.26477`).
- [`StructuralProperties.lean`](Papers/arxiv_2607_04052/StructuralProperties.lean) (Section 7): Hermitian conjugation rules for $\mathcal{D}(X, Y)$, $\mathcal{D}_{\mu\nu}$, and $\mathfrak{D}_{\alpha\beta}$, Hermiticity preservation of the Kossakowski-contracted dissipator and full GKLS generator, reality of $K_\sigma{}^\delta$ and $\mathbb{L}_\sigma{}^\delta$, Hilbert–Schmidt superoperator adjoint $\mathcal{S}^\ddagger$, identity annihilation $\mathfrak{D}_{\alpha\beta}^\ddagger(\mathbb{I}) = 0$, and Schrödinger–Heisenberg trace duality.
- [`QubitRealization.lean`](Papers/arxiv_2607_04052/QubitRealization.lean) (Section 8): normalized Pauli Hilbert–Schmidt basis $(h_0, h_1, h_2, h_3)$, qubit structure tensors $B_{\mu\nu}{}^\lambda$ and $C_{\mu\nu}{}^\lambda$, universal qubit blocks $\mathcal{D}_{\mu\nu}$, pure-dephasing and amplitude-damping channels, $4 \times 4$ superoperator matrices, unitality vs. non-unitality, and Bloch-vector differential equations.
- [`SuperoperatorBlocks.lean`](Papers/arxiv_2607_04052/SuperoperatorBlocks.lean) (Appendix A): independent eight-block Lie–Jordan superoperator derivation of $L_\alpha \rho L_\beta^\dagger$, commutator-block cancellation, and associative collapse to the ordered-product formula.
