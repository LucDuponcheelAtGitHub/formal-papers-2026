# Three Quantum Latin Squares of Order 6 with Cardinalities 13, 15, and 17

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Three Quantum Latin Squares of Order 6 with Cardinalities 13, 15, and 17*
- **Author(s)**: Zhipeng Xu
- **Copyright**: Copyright © 2026 Zhipeng Xu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.15540 (`arXiv:2605.15540v2`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This formalization covers all definitions, explicit array constructions, coordinate representations, orthonormality proofs, and exact cardinality calculations in Zhipeng Xu's preprint *Three Quantum Latin Squares of Order 6 with Cardinalities 13, 15, and 17* (`arXiv:2605.15540`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) without conditional hypotheses or additional axioms.

A quantum Latin square of order $n$, denoted $\mathrm{QLS}(n)$, is an $n \times n$ array $\Phi = (\ket{\phi_{ij}})_{0 \le i,j \le n-1}$ of unit vectors in $\mathbb{C}^n$ (`EuclideanSpace ℂ (Fin n)`) whose rows and columns each form an orthonormal basis of $\mathbb{C}^n$. Identifying two vectors when $\ket{u} = e^{\mathrm{i}\theta}\ket{v}$ for some $\theta \in \mathbb{R}$, the cardinality $\mathrm{card}(\Phi)$ is the number of distinct global-phase equivalence classes appearing in $\Phi$. The formalization constructs and verifies three explicit order-$6$ arrays:

1. **Cardinality $13$ ($\Phi_{13}$)**: Built from an orthogonal direct-sum decomposition $\mathbb{C}^6 = U \oplus V$ with $\dim U = 4$ and $\dim V = 2$, combining three iterated $2 \times 2$ Hadamard bases of $U$ with two bases of $V$.
2. **Cardinality $15$ ($\Phi_{15}$)**: Built from five two-dimensional coordinate-plane Hadamard pairs $(0,1), (0,4), (1,2), (2,3), (2,4)$ together with five computational basis vectors $\ket{0}, \ket{1}, \ket{3}, \ket{4}, \ket{5}$.
3. **Cardinality $17$ ($\Phi_{17}$)**: Built from seven two-dimensional coordinate-plane Hadamard pairs $(0,1), (0,3), (0,4), (1,2), (1,5), (2,3), (2,4)$ together with three computational basis vectors $\ket{3}, \ket{4}, \ket{5}$.

## Module Structure & Source Mapping

| Source Section | Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1 (`Definitions and background`) | `Papers.arxiv_2605_15540.Preliminaries` | `IsQLS`, `QLS`, `PhaseSim`, `qlsCard`, `qlsCard_eq_card_image`, `ket6`, `pVec`, `qVec`, `vec6`, `orthonormal_uv_split`, `CoordAtom6`, `atomVec6`, `orthonormal_atomVec6`, `qlsCard_eq_of_atomCodes` |
| Section 2 (`A QLS(6) of cardinality 13`) | `Papers.arxiv_2605_15540.Cardinality13` | `subspaceU`, `subspaceV`, `vecA`..`vecW`, `basisU0`..`basisV1`, `phi13Array`, `isQLS_phi13Array`, `phi13`, `phi13_card`, `exists_qls6_card_13` |
| Section 3 (`A QLS(6) of cardinality 15`) | `Papers.arxiv_2605_15540.Cardinality15` | `phi15Array`, `phi15Grid`, `phi15List`, `isQLS_phi15Array`, `phi15`, `phi15_card`, `exists_qls6_card_15` |
| Section 4 (`A QLS(6) of cardinality 17`) | `Papers.arxiv_2605_15540.Cardinality17` | `phi17Array`, `phi17Grid`, `phi17List`, `isQLS_phi17Array`, `phi17`, `phi17_card`, `exists_qls6_card_17` |
| Abstract & Combined Results | `Papers.arxiv_2605_15540.Main` | `phi13_phi15_phi17_cards`, `three_qls6_card_13_15_17` |
| Topic Umbrella | `Papers.arxiv_2605_15540` | Re-exports all paper modules above |
