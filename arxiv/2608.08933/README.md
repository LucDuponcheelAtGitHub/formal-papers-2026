# Formalization of *The Maximum of $\mathrm{per}(I - A)$ in Odd Order* (`arXiv:2608.08933v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yair Lavi, *"The Maximum of $\mathrm{per}(I - A)$ in Odd Order"* (`arXiv:2608.08933v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no external axioms or conditional hypotheses.

## Source & Attribution

- **Title**: *The Maximum of $\mathrm{per}(I - A)$ in Odd Order*
- **Author(s)**: Yair Lavi
- **Copyright**: Copyright © 2026 Yair Lavi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.08933 (`arXiv:2608.08933v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every theorem, proposition, lemma, corollary, remark example, and intermediate identity in `arXiv:2608.08933v1` is formalized inside `namespace Papers.arxiv_2608_08933` under standard Lean axioms:

- **Theorem 1.1 (`kim_roush_conjecture`)**: For every integer $k \ge 1$, the maximum of $\mathrm{per}(I - A)$ over the Birkhoff polytope $\Omega_{2k+1}$ (`doublyStochastic ℝ (Fin (2 * k + 1))`) equals $3 \cdot 2^{k - 2}$, attained by $A_\star = \tfrac{1}{2}(J_3 - I_3) \oplus P_2^{\oplus (k - 1)}$ (`aStar k`); equality holds for $A \in \Omega_{2k+1}$ if and only if $A = P A_\star P^{\mathsf{T}}$ for a permutation matrix $P = \sigma.\mathrm{permMatrix}\;\mathbb{R}$; and the set of distinct maximizers is finite of cardinality $\binom{2k + 1}{3} (2k - 3)!!$ with $(-1)!! = 1$ (`Int.doubleFactorial (2 * (k : ℤ) - 3)`).
- **Section 2 & 3 (`Defs.lean`, `Expansion.lean`, `TopLayer.lean`)**: Map product masses $\mu_A(f)$, cycle counts $c(f)$, even-cycle layer masses $m_c(A)$ and $M(A)$, mutual-pair hafnians $H_S(A)$, $(3, 2, \dots, 2)$-permutation mass $Q_3(A)$, Proposition 3.1 (`even_cycle_expansion`, `even_cycle_expansion_odd`), Lemma 3.2 (`layer_reduction`), and Lemma 3.3 (`top_layer_structure`).
- **Section 4 (`ThreeTwoPerms.lean`, `TransposeSymm.lean`)**: Orientation-sum decomposition of $Q_3(A)$ and disjointness $Q_3 \le 1 - M$, local triangle charge $K_T(A)$, cubic form $\Phi(x, y, z)$, Lemma 4.1 (`local_transpose_identity`), Theorem 4.2 (`transpose_symmetrization`), and Remark 4.3 (`remark_unaveraged_local_charge_false`).
- **Section 5 (`SymmetricCharge.lean`)**: Released-path weights and total mass $B$, Lemma 5.1 (`two_mul_evenCycleMass_le_releasedMass` and slack formula), residual map reconstruction and Lemma 5.2 (`completion_identity`), and Theorem 5.3 (`symmetric_triangle_charge`).
- **Sections 6 & 7 (`EqualityBlock.lean`, `MainTheorem.lean`)**: Row-stochastic permanent bound $2^{\lfloor n / 2 \rfloor}$ and even-order doubly stochastic maximum $2^m$, Corollary 5.4 (`triangle_charge_inequality`), sharpness evaluation $(M, m_k, Q_3) = (3/4, 3/4, 1/4)$ at $A_\star$, support dichotomy from $Q_3 = 1 - M$, Birkhoff directed-triangle extraction, block isolation $A = A_1 \oplus A_2$, involution block structure $A_2 = P_2^{\oplus(k-1)}$, zero-diagonal $3 \times 3$ doubly stochastic parameterization $A_1 = x C + (1 - x) C^{\mathsf{T}}$ with $\mathrm{per}(I_3 - A_1) = 6x(1 - x)$, conjugation classification, and exact enumeration of distinct maximizers.

General matrix permanent multiplicativity for block-triangular/block-diagonal matrices and matrix hafnians are developed in `PaperLib/LinearAlgebra/Permanent/BlockDiagonal.lean` and `PaperLib/LinearAlgebra/Permanent/Hafnian.lean`.

## Module Map

| File | Contents |
|:--- |:--- |
| `Papers/arxiv-2608.08933.lean` | Top-level umbrella re-exporting all modules of the formalization |
| `Papers/arxiv-2608.08933/Defs.lean` | Map product masses, functional-digraph cycles, `evenCycleMass`, `mutualPairHafnian`, `threeCycleMass`, and `aStar` |
| `Papers/arxiv-2608.08933/Expansion.lean` | Proposition 3.1 (even-cycle expansion) and Lemma 3.2 (layer reduction) |
| `Papers/arxiv-2608.08933/TopLayer.lean` | Canonical bijection on top maps and Lemma 3.3 (top-layer structure) |
| `Papers/arxiv-2608.08933/ThreeTwoPerms.lean` | `(3, 2, ..., 2)`-map parameterization, `3`-to-`1` fiber multiplicity, `(4.2)`, and `(4.3)` |
| `Papers/arxiv-2608.08933/TransposeSymm.lean` | Local kernel `K_T`, `\Phi`, Lemma 4.1, Theorem 4.2, and Remark 4.3 counterexample |
| `Papers/arxiv-2608.08933/SymmetricCharge.lean` | Released-path mass `B`, Lemma 5.1, residual maps, Lemma 5.2, and Theorem 5.3 |
| `Papers/arxiv-2608.08933/EqualityBlock.lean` | Section 7 support dichotomy, Birkhoff triangle, block isolation, and conjugation to `aStar` |
| `Papers/arxiv-2608.08933/MainTheorem.lean` | Corollary 5.4, Section 6 upper bound and `aStar` evaluation, maximizer enumeration, and Theorem 1.1 |
| `## Formalization Notes` | Formalization notes log (`None.`) |
