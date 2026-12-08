# Transpose Symmetry of Injectivity over Commutative Semirings

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Transpose Symmetry of Injectivity over Commutative Semirings** (`arXiv:2608.16205`).

## Source & Attribution

- **Title**: *Transpose Symmetry of Injectivity over Commutative Semirings*
- **Author(s)**: Sixuan Gu, Wei Qi, Yaoyu Cheng
- **Copyright**: Copyright © 2026 Sixuan Gu, Wei Qi, Yaoyu Cheng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.16205 (`arXiv:2608.16205v1`); arXiv math.RA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, lemmas, theorems, corollaries, and proofs of `arXiv:2608.16205` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Non-unital, non-cancellative setting**: Commutative semirings without a multiplicative identity are modeled via Mathlib's `NonUnitalCommSemiring R`, unital commutative semirings via `CommSemiring R`, and $n \times n$ matrices via `Matrix (Fin n) (Fin n) R` acting on `Fin n → R` via `Matrix.mulVec`.
- **Parity calculus (Section 2)**: Even and odd determinant halves $\Delta_e(M)$ ($e \in \mathbb{Z}/2\mathbb{Z}$) for matrices of positive size $r \ge 1$ using nonempty products in `WithOne R`, together with column-swap parity shift, vanishing difference on equal columns, and paritywise Laplace expansion along the last column (Lemma 2).
- **Separation lemmas (Sections 3–4)**: Parity-minor symmetrizers $L^e_{I, J}(v)$ and downward induction proving entrywise summand separation $a_{pq} x_q = a_{pq} y_q$ when $A^T$ is injective and $Ax = Ay$ (Lemma 3), followed by balanced minor relations $\operatorname{Bal}_{r,s}(M)$ and downward descent proving scalar one-column separation $r = s$ (Lemma 5).
- **Main results and consequences (Sections 1 & 5)**:
  - **Theorem 1**: Transpose symmetry of injectivity ($x \mapsto Ax$ is injective iff $x \mapsto A^T x$ is injective for $n \ge 1$), and the equivalent coincidence of left- and right-cancellative elements (`IsLeftRegular A ↔ IsRightRegular A`) in $M_n(R)$.
  - **Corollary 7 (Reutenauer--Straubing)**: Every unital commutative semiring is stably finite (`AB = 1 → BA = 1` and `IsStablyFiniteRing R`).
  - **Lemma 8 (Scaled reversal)**: Parity-split adjugate identity (5.1) over non-unital commutative semirings via positive-degree multivariate polynomial evaluation, yielding $YA = \operatorname{diag}(T, \ldots, T)$ whenever $AB = \operatorname{diag}(t_1, \ldots, t_n)$ ($n \ge 2$).
  - **Theorem 9**: Transpose symmetry of surjectivity ($x \mapsto Ax$ is surjective iff $x \mapsto A^T x$ is surjective for $n \ge 1$).
  - **Corollary 10**: Any commutative semiring admitting a surjective square matrix of positive size is unital (`IsUnital R`), and every such surjective matrix is invertible (`IsUnit A`).

## Section-to-Module Mapping

| Paper Section / Item | Lean Module | Key Declarations (`Papers.arxiv_2608_16205`) |
|:--- |:--- |:--- |
| Section 1, Display (1.1) | `Papers/arxiv_2608_16205/MainTheorems.lean` | `bool_allOnes_zero_kernel_not_injective` |
| Section 1 & 5, Theorem 1 | `Papers/arxiv_2608_16205/MainTheorems.lean` | `mulVec_injective_of_transpose`, `mulVec_injective_iff_transpose` |
| Section 1, Semigroup cancellation | `Papers/arxiv_2608_16205/MainTheorems.lean` | `isLeftRegular_iff_mulVec_injective`, `isRightRegular_iff_transpose_mulVec_injective`, `isLeftRegular_iff_isRightRegular` |
| Section 2, Equation (2.1) & Lemma 2 | `Papers/arxiv_2608_16205/ParityDet.lean` | `finNonemptyProd`, `permParity`, `parityDet`, `parityDet_swapCols`, `parityDet_eq_of_eq_cols`, `parityDet_laplace_lastCol` |
| Section 3, Equations (3.1)–(3.8) & Lemma 3 | `Papers/arxiv_2608_16205/Separation.lean` | `parityMinorSymmetrizer`, `parityMinorSymmetrizer_eq`, `summand_separation` |
| Section 4, Equations (4.1)–(4.5) & Lemma 5 | `Papers/arxiv_2608_16205/Separation.lean` | `Bal`, `bal_iff`, `one_column_separation` |
| Section 5.1, Corollary 7 | `Papers/arxiv_2608_16205/MainTheorems.lean` | `mul_eq_one_comm`, `isStablyFiniteRing_of_commSemiring` |
| Section 5.2, Equation (5.1) & Lemma 8 | `Papers/arxiv_2608_16205/ScaledReversal.lean` | `parity_adjugate_identity`, `scaledReversalMatrix`, `scaled_reversal` |
| Section 5.2, Theorem 9 | `Papers/arxiv_2608_16205/MainTheorems.lean` | `IsProdSum`, `mulVec_surjective_of_transpose`, `mulVec_surjective_iff_transpose` |
| Section 5.2, Corollary 10 | `Papers/arxiv_2608_16205/MainTheorems.lean` | `isUnital_of_mulVec_surjective`, `isUnit_of_mulVec_surjective` |

## Related formalizations

- **transpose-injectivity (Lean 4 formalization by Sixuan Gu, Wei Qi, and Yaoyu Cheng)** ([https://github.com/wqirocks/transpose-injectivity](https://github.com/wqirocks/transpose-injectivity)) — Authors' original Lean 4 formalization accompanying arXiv:2608.16205 (2026); this Lean 4 package is an independent AI-generated formalization from the paper.
