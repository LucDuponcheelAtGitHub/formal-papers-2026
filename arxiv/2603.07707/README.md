# On an infinite sequence of strongly regular digraphs with parameters $(9(2n+3), 3(2n+3), 2n+4, 2n+1, 2n+4)$

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (under standard Lean axioms `propext`, `Classical.choice`, `Quot.sound`) of the results in Viktor A. Byzov and Igor A. Pushkarev, *On an infinite sequence of strongly regular digraphs with parameters $(9(2n+3), 3(2n+3), 2n+4, 2n+1, 2n+4)$*, `arXiv:2603.07707v2`.

## Formalization Notes

Checked against `article.tex` (`arXiv:2603.07707v2`, compiled scope up to `\end{document}` at line 447).

None.

## Source & Attribution

- **Title**: *On an infinite sequence of strongly regular digraphs with parameters $(9(2n+3), 3(2n+3), 2n+4, 2n+1, 2n+4)$*
- **Authors**: Viktor A. Byzov and Igor A. Pushkarev
- **Copyright**: Copyright © 2026 Viktor A. Byzov and Igor A. Pushkarev (retained under CC BY 4.0)
- **Source**: [https://arxiv.org/abs/2603.07707](https://arxiv.org/abs/2603.07707) (`arXiv:2603.07707v2`, March 2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); full legal text at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source work and this adapted formalization are provided without warranties of any kind (see Section 5 of [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications & Non-Endorsement**: The Lean 4 modules under `Papers/arxiv_2603_07707/`, `Papers/arxiv_2603_07707.lean`, and `Papers/arxiv_2603_07707/README.md` constitute an AI-generated formalization adapted from the source preprint `arXiv:2603.07707v2`. Mathematical statements, definitions, and proofs have been translated into Lean 4 (including an unconditional proof for $n \ge 2$ of the Section 4 automorphism-group conjecture). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized scope**: Covers all formal definitions, lemmas, algebraic congruences, examples, the infinite family theorem (`\label{th:main}`, $n \ge 2$), concrete strongly regular digraph realizations for $n = 1, 2, 3, 4, 5$, and a complete, unconditional proof for all $n \ge 2$ of the Section 4 Conjecture:
  $$\mathrm{Aut}(D_n) \cong C_2 \times (C_2^{2n+2} \rtimes C_{2n+3}).$$
- **Computational remarks outside the prover**: Empirical solver runtimes (`pychoco`) and exhaustive enumeration counts of nonisomorphic graphs in Table 1 report external software experiments and are not claimed as machine-checked exhaustive enumerations; concrete realizations for $n = 1, \dots, 5$ (including the previously open $(63, 21, 8, 5, 8)$ and $(81, 27, 10, 7, 10)$ parameters) and the Table 1 automorphism group orders for $n = 2, \dots, 5$ are proved directly.

## Module Structure

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2603_07707.lean` | Entry-point module importing all formalized paper modules |
| `Papers/arxiv_2603_07707/Preliminaries.lean` | Matrix DSRG equivalence (Defs. 1–2), binary matrix recovery, compactification homomorphisms, and the `dsrg(8, 3, 2, 1, 1)` example |
| `Papers/arxiv_2603_07707/SearchExperiment.lean` | Compactified DSRG congruences, $x = 1$ reduction, candidate matrix $C_n$, and search constraints (1)–(7) |
| `Papers/arxiv_2603_07707/SequenceMatrix.lean` | Quotient polynomials $P, Q, R, S$, compactified sequence $A_n(x)$, and shift/wrap-around identities |
| `Papers/arxiv_2603_07707/SequenceMatrixEntries.lean` | Verification of $A_n(1) = C_n$, constraints (1)–(7), explicit entrywise decompactification, and loopless binary proof |
| `Papers/arxiv_2603_07707/CongruenceTop.lean` | Quadratic matrix $W_n(x) = A_n(x)^2 + 3 A_n(x)$ and top-row congruences $W_n(x)[0, c] = (2n+4) Q(x)$ ($c \in \{0, 1, 5, 6\}$) |
| `Papers/arxiv_2603_07707/CongruenceBot.lean` | Bottom-row congruences $W_n(x)[6, c] = (2n+4) Q(x)$ and full quadratic congruence $W_n(x) = (2n+4) Q(x) J_9$ |
| `Papers/arxiv_2603_07707/InfiniteSequence.lean` | Main theorem for $n \ge 2$ and concrete Table 1 realizations for $n = 1, \dots, 5$ |
| `Papers/arxiv_2603_07707/CycleGroupAction.lean` | Cyclic shift action on the zero-sum binary hyperplane and semidirect splitting $C_2^{2n+3} \rtimes C_{2n+3} \cong C_2 \times (C_2^{2n+2} \rtimes C_{2n+3})$ |
| `Papers/arxiv_2603_07707/TwinAutomorphisms.lean` | Cyclic-shift and twin-flip automorphisms and injective semidirect embedding into $\mathrm{Aut}(D_n)$ for $n \ge 2$ |
| `Papers/arxiv_2603_07707/AutomorphismsOrbit.lean` | Out-neighborhood equivalence rigidity and pointwise fixation of blocks $6, 7, 8$ for $n \ge 2$ |
| `Papers/arxiv_2603_07707/Automorphisms.lean` | Top-block invariance, surjectivity onto $\mathrm{Aut}(D_n)$, unconditional proof of the Section 4 conjecture for $n \ge 2$, and Table 1 group cardinalities |

Supporting reusable combinatorial and algebraic infrastructure resides in `PaperLib.Combinatorics.AssociationScheme.Defs`, `PaperLib.Combinatorics.Digraph.Connectivity`, `PaperLib.Combinatorics.DirectedStronglyRegular.Basic`, `PaperLib.Combinatorics.Digraph.Twin`, `PaperLib.LinearAlgebra.Matrix.RowCirculantAlgebra`, and `PaperLib.LinearAlgebra.Matrix.BlockCirculant`.

## Source Correspondence

| Source (`article.tex`) | Lean declaration(s) |
|:--- |:--- |
| Section 2, Definition 1 | `Digraph.IsDSRGWith` (`PaperLib.Combinatorics.DirectedStronglyRegular.Basic`) |
| Section 2, Definition 2 | `Papers.arxiv_2603_07707.IsDSRGMatrixWith`, `Papers.arxiv_2603_07707.isDSRGWith_iff_isDSRGMatrixWith` |
| Section 2, `(0, 1)`-matrix digraph recovery | `AssociationScheme.IsZeroOneMatrix`, `AssociationScheme.matrixRel`, `Digraph.ofArcSet`, `Papers.arxiv_2603_07707.adjMatrix_ofArcSet_matrixRel` |
| Section 2, Eq. (1) & circulant isomorphism | `Matrix.adjoinRootEquivRowCirculant` (`PaperLib.LinearAlgebra.Matrix.RowCirculantAlgebra`) |
| Section 2, compactification compatibility | `Papers.arxiv_2603_07707.blockCompactify`, `Papers.arxiv_2603_07707.blockCompactify_add`, `Papers.arxiv_2603_07707.blockCompactify_mul` |
| Section 2, Eqs. (2)–(3) ($\mathrm{dsrg}(8, 3, 2, 1, 1)$) | `Papers.arxiv_2603_07707.exampleEightCompactMatrix`, `Papers.arxiv_2603_07707.exampleEightMatrix`, `Papers.arxiv_2603_07707.exampleEightDSRG`, `Papers.arxiv_2603_07707.isProperDSRGWith_exampleEightDSRG` |
| Section 3, Eqs. (4)–(9) | `Papers.arxiv_2603_07707.adjMatrix_sq_add_three_smul_of_isDSRGWith`, `Papers.arxiv_2603_07707.isDSRGWith_byzovPushkarev_iff_compact`, `Papers.arxiv_2603_07707.evalOne_sq_add_three_smul_eq`, `Papers.arxiv_2603_07707.evalOne_mul_allOnes_eq` |
| Section 3, Lemma 3 | `Papers.arxiv_2603_07707.byzovPushkarevCandidateMatrix`, `Papers.arxiv_2603_07707.byzovPushkarevCandidateMatrix_sq_add_three_smul`, `Papers.arxiv_2603_07707.byzovPushkarevCandidateMatrix_mul_allOnes`, `Papers.arxiv_2603_07707.allOnes_mul_byzovPushkarevCandidateMatrix` |
| Section 3, constraints (1)–(7) | `Papers.arxiv_2603_07707.IsByzovPushkarevSearchMatrix` |
| Section 3, Table 1 (`n = 1`, `(45, 15, 6, 3, 6)`) | `Papers.arxiv_2603_07707.byzovPushkarevCompactMatrixOne`, `Papers.arxiv_2603_07707.isByzovPushkarevSearchMatrix_one`, `Papers.arxiv_2603_07707.byzovPushkarevDigraphOne`, `Papers.arxiv_2603_07707.isProperDSRGWith_byzovPushkarevDigraphOne` |
| Section 3, Table 1 (`n = 2..5` parameters) | `Papers.arxiv_2603_07707.exists_isProperDSRGWith_63_21_8_5_8`, `Papers.arxiv_2603_07707.exists_isProperDSRGWith_81_27_10_7_10`, `Papers.arxiv_2603_07707.exists_isProperDSRGWith_99_33_12_9_12`, `Papers.arxiv_2603_07707.exists_isProperDSRGWith_117_39_14_11_14` |
| Section 4, polynomials & Lemma 4 | `Papers.arxiv_2603_07707.byzovPushkarevPolyP`, `Papers.arxiv_2603_07707.byzovPushkarevPolyQ`, `Papers.arxiv_2603_07707.byzovPushkarevPolyR`, `Papers.arxiv_2603_07707.byzovPushkarevPolyS`, `Papers.arxiv_2603_07707.root_pow_mul_byzovPushkarevPolyQ`, `Papers.arxiv_2603_07707.byzovPushkarevPolyP_mul_polyQ`, `Papers.arxiv_2603_07707.byzovPushkarevPolyQ_sq`, `Papers.arxiv_2603_07707.one_sub_X_mul_sum_range_P`, `Papers.arxiv_2603_07707.one_sub_X_mul_sum_range_Q` |
| Section 4, Eq. (14) | `Papers.arxiv_2603_07707.byzovPushkarevCompactMatrix`, `Papers.arxiv_2603_07707.byzovPushkarevAdjMatrix`, `Papers.arxiv_2603_07707.evalOne_byzovPushkarevCompactMatrix`, `Papers.arxiv_2603_07707.isByzovPushkarevSearchMatrix_compactMatrix`, `Papers.arxiv_2603_07707.isLooplessBinaryMatrix_byzovPushkarevAdjMatrix` |
| Section 4, Theorem 5 | `Papers.arxiv_2603_07707.byzovPushkarevCompactMatrix_sq_add_three_smul`, `Papers.arxiv_2603_07707.byzovPushkarevDigraph`, `Papers.arxiv_2603_07707.adjMatrix_byzovPushkarevDigraph`, `Papers.arxiv_2603_07707.isProperDSRGWith_byzovPushkarevDigraph`, `Papers.arxiv_2603_07707.isDSRGWith_byzovPushkarevDigraph` |
| Section 4, Conjecture (`lines 394–396`) & Table 1 (`n = 2..5` groups) | `Papers.arxiv_2603_07707.byzovPushkarevCycleAction`, `Papers.arxiv_2603_07707.injective_byzovPushkarevCycleAction`, `Papers.arxiv_2603_07707.byzovPushkarevShiftIso`, `Papers.arxiv_2603_07707.byzovPushkarevFlipIso`, `Papers.arxiv_2603_07707.byzovPushkarevAutEquiv`, `Papers.arxiv_2603_07707.isomorphism_automorphismGroup_byzovPushkarevDigraph`, `Papers.arxiv_2603_07707.card_automorphismGroup_byzovPushkarevDigraph`, `Papers.arxiv_2603_07707.card_automorphismGroup_byzovPushkarevDigraph_two`–`five` |
