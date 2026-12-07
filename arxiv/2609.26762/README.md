# Formalization of `arXiv:2609.26762v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Manjul Bhargava, *The existence and uniqueness of magic-faced hypercubes,
and applications to Khajuraho most-perfect magic squares, cubes, and hypercubes*
(`arXiv:2609.26762v2`, 2026-11-13, updated from `v1`), proved completely under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorems and zero `sorry`s.

## Formalization Notes

Source: Manjul Bhargava, *The existence and uniqueness of magic-faced hypercubes, and applications
to Khajuraho most-perfect magic squares, cubes, and hypercubes* (`arXiv:2609.26762v2`,
`magicfacedhypercubesarxivsubmission2.tex`; earlier `v1` pin: `magicfacedhypercubesarxivsubmission.tex`).

During formalization, five minor boundary or typographical discrepancies in compiled statements
were identified. In each case, a formal counterexample to the literal statement and a sharp
corrected statement are proved under standard Lean axioms, and all downstream results of the paper
hold without modification.

1. **Theorem `thm:coordinates` and Remark `rem:fourier` (`magicfacedhypercubesarxivsubmission2.tex:1393-1404`, `1469`) — low-dimensional boundary $n \in \{0, 1\}$.**
   - *Source statement*: Asserts for general $n$ that the parameterization
     $A = A(a_\emptyset, b_0, \dots, b_n)$ is unique and that $\dim_F U_n(F) = n + 2$ over any
     field $F$ of characteristic $\neq 2$.
   - *Discrepancy*: For $n = 0$, the space of all functions on $Q_0$ has dimension $2^0 = 1 \neq 2$,
     and $A(0, 1) = A(0, 0)$. For $n = 1$, the space of all functions on $Q_1$ has dimension
     $2^1 = 2 \neq 3$, and $A(0, 0, 1) = A(0, 0, 0)$.
   - *Formalized counterexamples and adjusted formulation*:
     `Papers.arxiv_2609_26762.not_finrank_faceMagicSubmodule_zero` and
     `Papers.arxiv_2609_26762.not_finrank_faceMagicSubmodule_one` (`Coordinates.lean`); the sharp
     uniqueness and dimension theorems `existsUnique_coordHypercube_of_isFaceMagic`,
     `faceMagicLinearEquiv`, and `finrank_faceMagicSubmodule` are proved for all $n \ge 2$ (while
     existence of a coordinate representation `exists_coordHypercube_of_isFaceMagicWith` holds for
     all $n \ge 0$ over general rings `[Ring R]` with `IsUnit (2 : R)`).

2. **Theorem `thm:associative` (`magicfacedhypercubesarxivsubmission2.tex:281-283`) — boundary case $n = 1$.**
   - *Source statement*: States that if $n$ is odd, then no associative magic-faced hypercube of
     dimension $n$ exists.
   - *Discrepancy*: When $n = 1$, antipodal pairs coincide with the unique coordinate direction
     $j = 1$, so the two 1-dimensional magic-faced hypercubes $(1, 2)$ and $(2, 1)$ are associative
     (with antipodal sum $3 = 2^1 + 1$).
   - *Formalized counterexample and adjusted formulation*:
     `Papers.arxiv_2609_26762.exists_associative_magicFaced_one` witnesses the $n = 1$ solution;
     `not_exists_associative_magicFaced_of_odd` proves non-existence for every odd $n \ge 3$
     (`Classification.lean`).

3. **Lemma `lemma1` (`magicfacedhypercubesarxivsubmission2.tex:1526-1528`) — boundary case $n = 0$.**
   - *Source statement*: States for any even integer $n \ge 0$ that if the $2^n$ even-sized subset
     sums of $B = \{b_0, \dots, b_n\}$ equal $\{0, \dots, 2^n - 1\}$, then
     $B = \{0\} \cup \{1, 2, 4, \dots, 2^{n-1}\}$.
   - *Discrepancy*: When $n = 0$, $B = \{b_0\}$ has only the empty even-sized subset $\emptyset$ with
     sum $0$, so any $b_0 \in \mathbb{R}$ (for instance $b_0 = 1$) gives the even-sized subset sum
     $\{0\}$, not only $b_0 = 0$.
   - *Formalized counterexample and adjusted formulation*:
     `Papers.arxiv_2609_26762.not_lemma1_zero` exhibits $b_0 = 1$ at $n = 0$;
     `evenSubsetSums_eq_range_zero` gives the exact $n = 0$ characterization and
     `evenSubsetSums_eq_range_of_even_ge_two` proves Lemma `lemma1` for all even $n \ge 2$
     (`EvenSubsetSums.lean`).

4. **Proposition `lem:odd`(c) (`magicfacedhypercubesarxivsubmission2.tex:1694-1700`, display line `1699`) — self-referential variable typo.**
   - *Source statement*: For $n = 4$, writes the anomalous branch as
     $\{b_1, b_2, b_3, b_4\} = \{\tfrac{15-b_0}{2}, \tfrac{15-b_0}{2}-b_1, \tfrac{15-b_0}{2}-b_2, \tfrac{15-b_0}{2}-b_3\}$.
   - *Discrepancy*: The variables $b_1, b_2, b_3$ on the right-hand side should be $c_1, c_2, c_3$,
     the three elements of $\{1, 2, 4, 8\} \setminus \{b_0\}$, as in the paper's own proof
     (`magicfacedhypercubesarxivsubmission2.tex:1804-1806`) and Table 1 (`1808-1821`). For
     example, with $b_0 = 8$ and $(b_1, b_2, b_3, b_4) = (-\tfrac{1}{2}, \tfrac{3}{2}, \tfrac{5}{2}, \tfrac{7}{2})$,
     the literal right-hand side evaluates to $\{\tfrac{7}{2}, 4, 2, 1\} \neq \{-\tfrac{1}{2}, \tfrac{3}{2}, \tfrac{5}{2}, \tfrac{7}{2}\}$.
   - *Formalized counterexample and adjusted formulation*:
     `Papers.arxiv_2609_26762.erratum_lem_odd_c_literal` provides a counterexample to the literal
     display at $b_0 = 8$; `oddTranslateSums_eq_range_four` and
     `oddTranslateSums_eq_range_four_table` prove the exact classification matching the proof and
     Table 1 (`SubsetSums.lean`).

5. **Corollary `cor:entries` (`magicfacedhypercubesarxivsubmission2.tex:1937-1943`) — compact vs. most-perfect entry multisets.**
   - *Source statement*: States that over a ring $R$ in which $2$ is invertible, a multiset $E$ of
     $2^{2m}$ elements arises as the entries of a *most-perfect* magic hypercube of dimension $m$
     and order $4$ if and only if $E$ is a translate of the even-sized subset sums of some
     $(2m + 1)$-tuple $\{b_0, \dots, b_{2m}\}$.
   - *Discrepancy*: The even-sized subset sums of $\{b_0, \dots, b_{2m}\}$ characterize *compact*
     order-4 magic hypercubes (arbitrary $b_0$), whereas *most-perfect* (compact and complete)
     order-4 magic hypercubes correspond to associative face-magic $2m$-cubes, which require
     $b_0 = 0$ and therefore have entry multisets equal to translates of *all* subset sums of a
     $2m$-tuple $\{b_1, \dots, b_{2m}\}$. For instance, at $m = 1$, $a = 0$, $(b_0, b_1, b_2) =
     (1, 2, 4)$ gives the even-sized subset sums $\{0, 3, 5, 6\}$, which cannot be partitioned into
     two pairs of equal sum, so no complete (hence no most-perfect) order-4 hypercube over
     $\mathbb{Q}$ has entry multiset $\{0, 3, 5, 6\}$.
   - *Formalized counterexample and adjusted formulation*:
     `Papers.arxiv_2609_26762.not_cor_entries_literal` proves the $m = 1$ counterexample over
     $\mathbb{Q}$; `exists_isOrder4Compact_multiset` and `exists_isOrder4MostPerfect_multiset`
     establish both sharp characterizations (`Additional.lean`).

## Source & Attribution

- **Title**: *The existence and uniqueness of magic-faced hypercubes, and applications to Khajuraho most-perfect magic squares, cubes, and hypercubes*
- **Author(s)**: Manjul Bhargava
- **Copyright**: Copyright © 2026 Manjul Bhargava (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.26762 (`arXiv:2609.26762v2`); arXiv math.NT
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All theorems, propositions, lemmas, corollaries, remarks, figures, and examples in the compiled
`v2` manuscript (`magicfacedhypercubesarxivsubmission2.tex`) are formalized inside
`namespace Papers.arxiv_2609_26762` on canonical shared carriers (`SimpleGraph.hypercubeGraph`,
`SimpleGraph.cubeAntipode`, `SimpleGraph.enhancedHypercubeGraph`, `SimpleGraph.foldedGraph`,
`SimpleGraph.torusGraph`, `SimpleGraph.hypercubeAutMulEquivSignedPerm`, `TauCeti.WreathProduct`,
`SignedPerm`, `Matrix.IsNormalMagicSquare`, `SimpleGraph.boxProd`, `SemidirectProduct`) and proved
under standard Lean axioms only. Five minor boundary or typographical discrepancies in the source
preprint are documented with formal counterexamples and adjusted formulations in
[Formalization Notes](#formalization-notes); all downstream main theorems hold as stated.

## Module Structure

| Module | Contents |
| --- | --- |
| `Papers/arxiv-2609.26762.lean` | Top-level umbrella re-exporting all ten modules |
| `Papers/arxiv-2609.26762/Defs.lean` | Hypercube face-magic and associative predicates on canonical `SimpleGraph.hypercubeGraph` and `SimpleGraph.cubeAntipode`, $FQ_n$ (`SimpleGraph.enhancedHypercubeGraph n 1`) and $H_j FQ_n$, symmetry groups `FoldedAutGroup` and `HierarchicalAutGroup`, `Hyperoctahedral` (`TauCeti.WreathProduct`), Gray code graph isomorphism $C_4^m \cong Q_{2m}$ (`SimpleGraph.torusGraph`), order-4 compact/pandiagonal/pan-$r$-agonal/complete/most-perfect predicates, Khajuraho square |
| `Papers/arxiv-2609.26762/Coordinates.lean` | Section 2: coordinate parameterization (`thm:coordinates`, low-dimensional counterexamples at $n = 0, 1$) over general rings (`[Semiring R]`/`[Ring R]`) and fields, and automatic folded/hierarchical face-magicness (`thm:extra`) |
| `Papers/arxiv-2609.26762/Fourier.lean` | Section 2: Walsh–Fourier characterization over arbitrary abelian groups with bijective doubling, including Fourier proofs of `thm:extra`, associativity ($b_0 = 0$), and `H_j FQ_n` (`rem:fourier`) |
| `Papers/arxiv-2609.26762/GraphAut.lean` | Algebraic quotient $FQ_n \cong \mathbb{F}_2^{n+1}/\langle\mathbf{1}\rangle$, graph automorphism groups $\mathrm{Aut}(Q_n) \cong W(B_n)$, $\mathrm{Aut}(FQ_n) \cong C_2^n \rtimes S_{n+1}$ (even $n$), $\mathrm{Aut}(H_j FQ_n) \cong (C_2^{n-1} \rtimes S_n) \times C_2$ (odd $n$), and graph-embedding classifications |
| `Papers/arxiv-2609.26762/EvenSubsetSums.lean` | Section 4 (Part 1): auxiliary binary subset-sum lemma (`lem:auxiliary`), even-sized subset-sum classification (`lem:even`), Lemma `lemma1` (and $n = 0$ boundary counterexample) |
| `Papers/arxiv-2609.26762/SubsetSums.lean` | Section 4 (Part 2): odd-translate subset-sum classification (`lem:odd`, including the $n = 4$ table and literal display counterexample), Lemma `lemma2`, and characteristic-zero plus large-characteristic transfer (`rem:char0`) |
| `Papers/arxiv-2609.26762/Classification.lean` | Section 3: proofs of Theorems `thm:main`, `thm:folded`, `thm:folded2`, canonical `SimpleGraph.foldedGraph` bridges, subgroup permutation embeddings, non-existence of mismatched folded structures, and Theorem `thm:associative` (including the $n = 1$ boundary witness) |
| `Papers/arxiv-2609.26762/Additional.lean` | Section 6: order-4/hypercube bridges, pan-$r$-agonality (`thm:ragonal`) and non-normal entry multisets over rings (`thm:entries`, adjusted formulations and counterexample for `cor:entries`), and the $\mathbb{F}_{17}$ tesseract and Khajuraho-variant counterexamples (`ex:f17`, `fig:khajuraho_f17`) |
| `Papers/arxiv-2609.26762/MostPerfect.lean` | Section 5 & Section 1 applications: Theorems `thm:final1`, `thm:final2`, Corollary `thm:countmostperfect` (and Knecht's $m = 3$ count $46080$), Theorem `thm:implications`, Theorem `thm:1920`, and Theorem `thm:384orbit` (Khajuraho square and Coxeter's question, bridged to `Matrix.IsNormalMagicSquare`) |
| `Papers/arxiv-2609.26762/Durer.lean` | Section 6 (`subsec:durer`, `fig:durer`): Dürer's 1514 *Melencolia I* magic square (`Matrix.IsNormalMagicSquare`, associative, partial subsquares/pandiagonals, Barbeau's coincidence, non-compact/non-complete), no-`15`–`14`-adjacency in any of the $384$ integer most-perfect squares, and the characteristic-17 Dürer tribute square satisfying all seven integer-level properties (Items 1–7) |

## Main Theorem Correspondence

| Paper Item | Lean Declaration (`Papers.arxiv_2609_26762.*`) |
| --- | --- |
| Theorem `thm:main` | `exists_isMagicFaced`, `isMagicFaced_face_const`, `isMagicFaced_iff_existsUnique_foldedAut`, `card_magicFaced_even`, `isMagicFaced_with_dir_iff_existsUnique_hierarchicalAut`, `isMagicFaced_with_dir_iff_existsUnique_hierarchicalAutGroup`, `card_magicFaced_odd`, `foldedAutGroupToPerm_injective`, `hierarchicalAutGroupToPerm_injective` |
| Theorem `thm:folded` | `isGraphMagicFaced_folded_of_isMagicFaced`, `exists_isGraphMagicFaced_hierarchical_of_isMagicFaced` |
| Theorem `thm:folded2` | `isGraphMagicFaced_folded_iff_existsUnique_aut`, `magicFacedEquivFoldedEmbedding`, `isGraphMagicFaced_hierarchical_iff_existsUnique_aut`, `magicFacedEquivHierarchicalEmbedding` |
| Remark (L261–263) | `not_exists_isGraphMagicFaced_folded_of_odd`, `not_exists_isGraphMagicFaced_hierarchical_of_even` |
| Remark (L266–270) | `foldedHypercubeGraph_iso_quot`, `foldedHypercubeGraph_iso_foldedGraph` |
| Theorem `thm:associative` | `isMagicFaced_and_isAssociative_iff_existsUnique_hypercubeAut`, `card_associative_magicFaced_even`, `not_exists_associative_magicFaced_of_odd`, `exists_associative_magicFaced_one` |
| Theorem `thm:1920` | `card_magicFaced_four`, `card_order4Compact_two`, `card_foldedAutGroup_four`, `isOrder4Compact_two_magic_const` |
| Theorem `thm:384orbit` | `khajurahoMatrix_isNormalMagicSquare`, `khajurahoSquare_isOrder4MostPerfect`, `card_order4MostPerfect_two`, `card_torusAut_two`, `isOrder4MostPerfect_two_iff_existsUnique_khajuraho_torusAut`, `isOrder4MostPerfect_two_iff_existsUnique_khajuraho_hyperoctahedral` |
| Theorem `thm:final1` | `exists_isOrder4Compact`, `isOrder4Compact_iff_existsUnique_foldedAut`, `isOrder4Compact_iff_existsUnique_foldedGraphAut` |
| Theorem `thm:final2` | `exists_isOrder4MostPerfect`, `isOrder4MostPerfect_iff_existsUnique_torusAut`, `isOrder4MostPerfect_iff_existsUnique_hyperoctahedral` |
| Corollary `thm:countmostperfect` | `card_order4Compact`, `card_order4MostPerfect`, `card_order4MostPerfect_three` |
| Theorem `thm:implications` | `isOrder4Compact_implies_pandiagonal_of_odd`, `isOrder4Compact_and_pandiagonal_implies_mostPerfect_of_even`, `card_order4CompactPandiagonal_odd`, `card_order4CompactPandiagonal_even` |
| Theorem `thm:coordinates` | `coordHypercube_isFaceMagicWith`, `exists_coordHypercube_of_isFaceMagicWith`, `coordHypercube_injective`, `existsUnique_coordHypercube_of_isFaceMagic`, `faceMagicLinearEquiv`, `finrank_faceMagicSubmodule`, `faceMagicBasis`, `not_finrank_faceMagicSubmodule_zero`, `not_finrank_faceMagicSubmodule_one` |
| Theorem `thm:extra` | `isGraphFaceMagicWith_foldedHypercubeGraph_of_even`, `isGraphFaceMagicWith_hierarchicalFoldedHypercubeGraph_of_odd`, `coordHypercube_b_eq_zero_of_isGraphFaceMagicWith_hierarchicalFoldedHypercubeGraph` |
| Remark `rem:fourier` | `walshFourier_inversion`, `isFaceMagic_iff_walshFourier_eq_zero`, `walshFourier_faceMagic_expansion`, `two_mul_coordHypercube_eq_walshSum`, `walshFourier_coordHypercube`, `coordHypercube_b_eq_walshFourier`, `coordHypercube_b_eq_walshFourier_field`, `coordHypercube_isGraphFaceMagicWith_foldedHypercubeGraph_fourier`, `isGraphFaceMagicWith_foldedHypercubeGraph_of_isFaceMagicWith_fourier`, `coordHypercube_isAssociative_iff_b_zero_fourier`, `coordHypercube_isGraphFaceMagicWith_hierarchicalFoldedHypercubeGraph_fourier`, `coordHypercube_isGraphFaceMagic_hierarchicalFoldedHypercubeGraph_iff_fourier` |
| Lemma `lemma1` & Prop. `lem:even` | `evenSubsetSums_eq_range_zero`, `evenSubsetSums_eq_range_one`, `evenSubsetSums_eq_range_three`, `evenSubsetSums_eq_range_two_or_ge_four`, `evenSubsetSums_eq_range_of_even_ge_two`, `not_lemma1_zero` |
| Lemma `lem:auxiliary` | `subsetSums_eq_range_iff`, `subsetSums_eq_range_iff_perm` |
| Lemma `lemma2` & Prop. `lem:odd` | `oddTranslateSums_eq_range_one`, `oddTranslateSums_eq_range_two`, `oddTranslateSums_eq_range_four`, `oddTranslateSums_eq_range_four_table`, `oddTranslateSums_eq_range_three_or_ge_five`, `oddTranslateSums_eq_range_of_odd`, `erratum_lem_odd_c_literal` |
| Remark `rem:char0` | `evenSubsetSums_eq_range_of_even_ge_two_charZero`, `oddTranslateSums_eq_range_of_odd_charZero`, `evenSubsetSums_eq_range_of_even_ge_two_large_char`, `oddTranslateSums_eq_range_of_odd_large_char`, `evenSubsetSums_exceptional_f17`, `evenSubsetSums_large_char_threshold_ge_seventeen` |
| Theorem `thm:ragonal` | `panRAgonal_of_odd`, `panRAgonal_self_of_even_iff`, `not_panRAgonal_of_even_lt`, `coordHypercube_panRAgonal_sum_odd`, `coordHypercube_panRAgonal_sum_even` |
| Theorem `thm:entries` & Cor. `cor:entries` | `exists_isFaceMagic_multiset_even`, `exists_isFaceMagic_multiset_odd`, `exists_isOrder4Compact_multiset`, `exists_isOrder4MostPerfect_multiset`, `not_cor_entries_literal` |
| Example `ex:f17` & Fig. `fig:khajuraho_f17` | `f17StandardTesseract_multiset`, `f17ExoticTesseract_multiset`, `f17StandardSquare_isMostPerfect`, `f17ExoticSquare_isMostPerfect`, `f17StandardSquare_in_khajuraho_orbit`, `f17ExoticTesseract_not_foldedAut_equiv`, `f17ExoticTesseract_not_hypercubeAut_equiv`, `f17KhajurahoExoticMatrix`, `f17KhajurahoExoticSquare`, `f17KhajurahoExoticSquare_in_exotic_orbit`, `f17KhajurahoExoticSquare_multiset`, `f17KhajurahoExoticSquare_isMostPerfect`, `f17KhajurahoExoticSquare_not_foldedAut_equiv`, `f17KhajurahoExoticSquare_not_hypercubeAut_equiv`, `f17KhajurahoExoticSquare_not_hyperoctahedral_equiv`, `f17KhajurahoExoticSquare_not_torusAut_khajuraho_equiv` |
| Subsection `subsec:durer` & Fig. `fig:durer` | `durerMatrix_isNormalMagicSquare`, `durerMatrix_centrallySymmetric`, `durerSquare_subsquares_partial`, `durerSquare_not_compact`, `durerSquare_pandiagonals_partial`, `durerSquare_not_complete`, `durerSquare_not_isOrder4MostPerfect`, `durerSquare_fifteen_fourteen_adj`, `durerDiagEntries_barbeau`, `khajurahoSquare_not_adj_fifteen_fourteen`, `adj_dichotomy_of_isOrder4MostPerfect_two`, `not_adj_fifteen_fourteen_of_isOrder4MostPerfect`, `not_matrix_adj_fifteen_fourteen_of_isOrder4MostPerfect`, `durerF17Square_isMostPerfectWith`, `durerF17Square_in_exotic_orbit`, `durerF17Square_not_foldedAut_equiv`, `durerF17Square_not_hypercubeAut_equiv`, `durerF17Square_not_hyperoctahedral_equiv`, `durerF17Square_not_torusAut_khajuraho_equiv`, `durerF17_item1_fifteen_fourteen_adj`, `durerF17_item2_row_col_sums`, `durerF17_item2_subsquares_pandiagonals_complete`, `durerF17_item3_pandiagonal_sets_barbeau`, `durerF17_item4_thirtyFour_rows_cols_sq_sum`, `durerF17_item5_crosswise_row_col`, `durerF17_item6_thirtyFour_subsquares_pair`, `durerF17_item7_crosswise_subsquares_general`, `durerF17_item7_crosswise_subsquares_explicit` |
