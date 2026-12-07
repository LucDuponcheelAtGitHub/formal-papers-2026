# Graphs of Moore–Penrose Inverse of Matrices Possessing the Treeangle Property

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of A. M. Encinas, K. Kranthi Priya, and K. C. Sivakumar, *Graphs of
Moore-Penrose inverse of matrices possessing the treeangle property* (`arXiv:2609.25983v1`), proved
entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Graphs of Moore-Penrose inverse of matrices possessing the treeangle property*
- **Author(s)**: A. M. Encinas, K. Kranthi Priya, K. C. Sivakumar
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain
  Dedication.
- **Source**: https://arxiv.org/abs/2609.25983 (`arXiv:2609.25983v1`); arXiv math.RA (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication
  (https://creativecommons.org/publicdomain/zero/1.0/, legal code:
  https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of
  CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`)
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Canonical Carriers & Scope

- **Canonical carriers**: Graphs and trees are represented via `SimpleGraph`, `SimpleGraph.IsTree`,
  `SimpleGraph.pathGraph`, `SimpleGraph.IsPendant`, and `SimpleGraph.IsTree.uniquePath`; associated
  support graphs use `Matrix.symmSupportGraph`; Moore–Penrose pseudoinverses use `Matrix.pinv` and
  `Matrix.IsMoorePenroseInverse`; and tridiagonality uses `Matrix.IsTridiagonal`.

## Formalization Notes

1. **Theorem 1.4 (`klein1`, `Treeangle_property_paper_preprint.tex:160–170`, `arXiv:2609.25983v1`) — Strict vs. Weak $\Gamma$-Treediagonality of $A^{-1}$**:
   - Line 127 defines $A = (a_{ij}) \in \mathbf{M}_n(\mathbb{R})$ to be $\Gamma$-treediagonal when
     (i) $a_{ij} = a_{ji} = 0$ for all $i \neq j$ with $\{v_i, v_j\} \notin E(\Gamma)$, and
     (ii) at least one of $a_{ij}$ or $a_{ji}$ is nonzero whenever $\{v_i, v_j\} \in E(\Gamma)$.
     Theorem 1.4 assumes only that $A$ is nonsingular, satisfies the $\Gamma$-treeangle property,
     and has $a_{ii} \neq 0$ at interior vertices, and concludes that $A^{-1}$ is $\Gamma$-treediagonal.
     Without requiring $a_{ij} \neq 0 \lor a_{ji} \neq 0$ on edges of $\Gamma$, condition (ii) can fail.
   - **Counterexample**: `Papers.arxiv_2609_25983.klein_direct_strict_counterexample` and
     `Papers.arxiv_2609_25983.klein_direct_strict_literal_false` in
     [Papers/arxiv_2609_25983/Section1.lean](Papers/arxiv_2609_25983/Section1.lean) verify that for $n = 3$ and
     $\Gamma = P_3$, $A = I_3$ is invertible, satisfies the $P_3$-treeangle property, and has
     nonzero diagonal entries, yet $A^{-1} = I_3$ vanishes on all edges of $P_3$.
   - **Repair**: `klein_direct_weak_and_formula` and `klein_direct_formula_of_nontrivial` prove
     $d_{ij} \neq 0$ on edges, weak $\Gamma$-treediagonality of $A^{-1}$, and all entry formulas in
     equation (`invfor`) unconditionally (with $n \ge 2$ for the piecewise formula so every vertex
     has degree $\ge 1$); `klein_direct_strict` proves strict $\Gamma$-treediagonality under the
     additional edge-nonvanishing hypothesis $\forall \{i, j\} \in E(\Gamma),\, a_{ij} \neq 0 \lor a_{ji} \neq 0$.

2. **Lemma 1.8 (`nztreeangle`, `Treeangle_property_paper_preprint.tex:256–278`, `arXiv:2609.25983v1`) — Interior-Diagonal Nonvanishing Hypothesis**:
   - Lemma 1.8 states that if $A \in \mathbf{M}_n(\mathbb{R})$ ($n \ge 3$) satisfies the
     $\Gamma$-treeangle property for a tree $\Gamma$ and $a_{st} = a_{ts} = 0$ for some edge
     $\{v_s, v_t\} \in E(\Gamma)$, then $A$ is block diagonal with treeangle blocks on the two
     subtrees of $\Gamma \setminus \{\{v_s, v_t\}\}$. Its proof (line 271) divides by
     $a_{tt} a_{(t+1)(t+1)}$, silently using that diagonal entries at interior vertices of $\Gamma$
     are nonzero.
   - **Counterexample**: `Papers.arxiv_2609_25983.nztreeangle_counterexample` and
     `Papers.arxiv_2609_25983.nztreeangle_literal_false` in
     [Papers/arxiv_2609_25983/Section1.lean](Papers/arxiv_2609_25983/Section1.lean) verify that on $\Gamma = P_3$ ($n = 3$)
     with edge $\{v_2, v_3\}$ (0-based $\{1, 2\}$), the matrix
     $A = \begin{pmatrix} 0 & 1 & 1 \\ 0 & 0 & 0 \\ 0 & 0 & 0 \end{pmatrix}$
     satisfies the $P_3$-treeangle property and $a_{23} = a_{32} = 0$, yet $a_{13} = 1 \neq 0$ and
     $A$ admits no nontrivial block-diagonal permutation partition.
   - **Repair**: `nztreeangle_repaired` and `isBlockDiagonalSplit_of_nztreeangle` in
     [Papers/arxiv_2609_25983/Section1.lean](Papers/arxiv_2609_25983/Section1.lean) establish the block-diagonal
     decomposition and subtree treeangle inheritance under the interior-diagonal assumption
     $a_{vv} \neq 0$ whenever $\deg_\Gamma(v) > 1$.

3. **Section 2 Standing Assumptions and Proof Index Notes (`Treeangle_property_paper_preprint.tex:281–758`, `arXiv:2609.25983v1`)**:
   - **Standing edge-nonvanishing convention (Remark 1.9, line 281)**: Remark 1.9 restricts
     subsequent Section 2 attention to $\Gamma$-treeangle matrices satisfying $a_{ij} \neq 0 \lor
     a_{ji} \neq 0$ on every edge $\{v_i, v_j\} \in E(\Gamma)$. Theorem 2.1 (`AdagG`, line
     305), Corollary 2.8 (`mptree`, line 649), and Theorem 2.10 (`dag1`, line 719)
     include this hypothesis explicitly as `hEdge`. Note that `pinv_eq_treeangle_block`
     (equation `Adagfor`), `AdagG_part1`, `mppenta` (Theorem 2.6, for all $n + 1 > 2$), and
     `dag1_mpr_weak` hold without `hEdge`. (The remark at line 287 on linearly dependent nonzero
     columns giving identical neighborhoods in $G(A)$ applies to $A^\dagger$ here because both
     its last column and last row are scalar multiples of column $r$ and row $r$.)
   - **Proof index transpositions in Theorem 2.1**: In the proof of Theorem 2.1
     (`Treeangle_property_paper_preprint.tex:426–433` and `443–447`), equations (`eqsi`)/(`eqsi1`)
     and the prose labels `(a)`/`(b)` transpose $(n+1, r)$ and $(r, n+1)$ relative to
     equation (`Adagfor`) (lines 420–423) and the theorem statement (lines 311–313). The formalization
     matches the theorem statement (`AdagG`) and equation (`Adagfor`) (`pinv_eq_treeangle_block`,
     `pinv_last_r_eq`, `pinv_r_last_eq`).
   - **Disjunction phrasing in Corollary 2.8 (`mptree`, lines 649–652)**: Items 1 ("If
     $s_r \neq 0$, then $H$ is empty") and 2 ("If $s_r = 0$, then $H$ is singleton") express the
     exclusive dichotomy $(s_r \neq 0 \land H = \emptyset) \lor (s_r = 0 \land |H| = 1)$, formalized
     directly in `mptree` and `mptree_iff_ncard`.

4. **Computational Values in Example 1.7 and Remark 2.7 (`Treeangle_property_paper_preprint.tex:240, 643`, `arXiv:2609.25983v1`)**:
   - **Example 1.7 (`Treeangle_property_paper_preprint.tex:240`)**: The text writes
     $b_{32} b_{24} = -20$, omitting the factor $(1/10)^2$ from $A^\dagger = \frac{1}{10}(\cdots)$.
     The exact product is $b_{32} b_{24} = -1/5$ (`ex17Mat_pinv_mul_right`,
     `ex17Mat_pinv_mul_right_ne_neg_twenty` in [Papers/arxiv_2609_25983/Examples.lean](Papers/arxiv_2609_25983/Examples.lean)),
     leaving $b_{22} b_{34} = 0 \neq b_{32} b_{24}$ and `ex17Mat_pinv_not_hasTreeangle` intact.
   - **Remark 2.7 (`Treeangle_property_paper_preprint.tex:643`)**: The text states $s_4 = 1/2$,
     confusing $(A^\dagger)_{44} = 1/2$ (`rem27Mat_pinv_3_3`) with
     $s_4 = \frac{1}{a_{44}}\bigl(1 + \frac{a_{43}a_{34}}{d_{43}}\bigr) = 1$ (`rem27Mat_sScalar`,
     `rem27Mat_sScalar_ne_half` in [Papers/arxiv_2609_25983/Examples.lean](Papers/arxiv_2609_25983/Examples.lean)). Both
     $H = \emptyset$ and tridiagonality of $A^\dagger$ hold as stated (`rem27Mat_newEdgesH`,
     `rem27Mat_pinv_isTridiagonal`).

## Module Map

- [Papers/arxiv_2609_25983.lean](Papers/arxiv_2609_25983/): Umbrella export module for
  `Papers.arxiv_2609_25983`.
- [Papers/arxiv_2609_25983/Section1.lean](Papers/arxiv_2609_25983/Section1.lean): Graph preliminaries, `symmSupportGraph`
  characterization, reducibility, Remarks 1.1–1.3, Klein's direct and converse inversion theorems
  (Theorems 1.4 and 1.5) with strict-treediagonality counterexample, full-rank factorization
  identities, and repaired Lemma 1.8 / Remark 1.9 block-diagonal splitting.
- [Papers/arxiv_2609_25983/GraphStructure.lean](Papers/arxiv_2609_25983/GraphStructure.lean): Schur complement
  factorization, explicit full-rank factorization and block formula (`Adagfor`) for
  `A.pinv`, Theorem 2.1 (`AdagG`), and Remark 2.2 on principal submatrix singularity and
  permutation invariance.
- [Papers/arxiv_2609_25983/TreeCharacterization.lean](Papers/arxiv_2609_25983/TreeCharacterization.lean): Theorem 2.6
  (`mppenta`), Corollary 2.8 (`mptree`), Theorem 2.10 (`dag1`) with Claim,
  and an explicit joint non-vacuity witness (`dag1_joint_hypotheses_inhabited`).
- [Papers/arxiv_2609_25983/Examples.lean](Papers/arxiv_2609_25983/Examples.lean): Concrete verifications for Examples 1.6,
  1.7, 2.3 (`ex12`), 2.5 (`ex122`), 2.9, and 2.11, and Remarks 2.4 (`lps`)
  and 2.7.
- Supporting reusable `PaperLib` module:
  - `PaperLib.LinearAlgebra.Matrix.Treeangle`: Universe-polymorphic definitions and general
    theorems for weakly treediagonal, treediagonal, treeangle, triangle-property, and pentadiagonal
    matrices, Barrett's singularity criterion, Klein's direct and converse theorems, and
    block/permutation `Matrix.pinv` identities.

## Source Correspondence

| Compiled Source Item (`Treeangle_property_paper_preprint.tex`) | Formalized Declaration(s) (`Papers.arxiv_2609_25983` / `Matrix`) |
| :--- | :--- |
| Section 1, Graph & matrix defs (L111–136) | `exists_two_isPendant_of_isTree`, `Matrix.IsWeaklyTreediagonal`, `Matrix.IsTreediagonal`, `isTreediagonal_iff_supportGraph_eq`, `IsReducible`, `IsIrreducible`, `exists_isTreediagonal_and_isReducible` |
| Section 1, Remark 1.1 (`diagtree`, L137–142) | `Matrix.IsTreediagonal.diagonal_mul_mul_diagonal`, `treediagonal_diagonal_mul_diagonal` |
| Section 1, Treeangle & triangle defs (L144–150) | `Matrix.HasTreeangle`, `Matrix.HasTriangleProperty`, `Matrix.HasTriangleProperty.hasTreeangle_pathGraph`, `Matrix.HasTreeangle.hasTriangleProperty_of_pathGraph`, `pairMinor` |
| Section 1, Remark 1.2 (`psub`, L152–154) | `Matrix.HasTriangleProperty.submatrix_strictMono`, `triangleProperty_principal_submatrix` |
| Section 1, Remark 1.3 (`inv`, L156–158) | `Matrix.HasTriangleProperty.det_eq_zero_of_minor_eq_zero`, `singular_of_triangleProperty_minor_zero` |
| Section 1, Theorem 1.4 (`klein1`, L160–170) | `klein_direct_weak_and_formula`, `klein_direct_formula_of_nontrivial`, `klein_direct_strict`, `klein_direct_strict_counterexample`, `klein_direct_strict_literal_false` |
| Section 1, Theorem 1.5 (`klein2`, L172–174) | `klein_converse`, `klein_converse_weak` |
| Section 1, Full-rank factorization (L176–186) | `exists_fullRank_factorization_of_ne_zero`, `pinv_eq_of_fullRank_mul`, `pinv_eq_pinv_mul_pinv_of_fullRank_mul` |
| Section 1, Example 1.6 (`ex1`, L188–225) | `ex16Graph`, `ex16Mat`, `ex16Mat_hasTreeangle`, `ex16Mat_pinv`, `ex16Mat_pinv_edgeSet`, `ex16Mat_pinv_supportGraph_not_isTree` |
| Section 1, Example 1.7 (L227–241) | `ex17Mat`, `ex17Mat_isTreediagonal`, `ex17Mat_pinv`, `ex17Mat_pinv_mul_right`, `ex17Mat_pinv_not_hasTreeangle` |
| Section 1, Lemma 1.8 (`nztreeangle`, L256–278) | `nztreeangle_repaired`, `isBlockDiagonalSplit_of_nztreeangle`, `nztreeangle_counterexample`, `nztreeangle_literal_false` |
| Section 1, Remark 1.9 (`rnztreeangle`, L279–282) | `pinv_fromBlocks_diag_real`, `pinv_blockDiagonal_real`, `pinv_blockDiagonal'_real`, `pinv_submatrix_bridgeSplitEquiv` |
| Section 2, Theorem 2.1 (`AdagG`, L304–448) | `schurComplementLast`, `det_eq_det_leading_mul_schur`, `exists_fullRank_factorization_treeangle`, `pinv_eq_treeangle_block`, `pendantColNbrEdges`, `pendantRowNbrEdges`, `newEdgesH`, `sScalar`, `AdagG_part1`, `AdagG_part2_ne_zero`, `AdagG_part2_eq_zero`, `AdagG` |
| Section 2, Remark 2.2 (L450–452) | `principalSubmatrix_singular_of_ne`, `other_pendant_principalSubmatrix_singular`, `leadingPrincipal_submatrix_singular_of_isPendant`, `supportGraph_pinv_conj_perm` |
| Section 2, Example 2.3 (`ex12`, L454–533) | `ex23Graph`, `ex23Mat1`, `ex23Mat2`, `ex23Mat1_pinv`, `ex23Mat2_pinv`, `ex23Mat1_pinv_edgeSet_eq_sdiff_union`, `ex23Mat2_pinv_edgeSet_eq_union` |
| Section 2, Remark 2.4 (`lps`, L535–546) | `ex23Graph_pendants`, `ex23Mat1_submatrix_zero_det`, `ex23Mat1_submatrix_three_det`, `ex23Mat1_submatrix_four_det`, `ex23Mat1_leadingPrincipal_isUnit` |
| Section 2, Example 2.5 (`ex122`, L548–615) | `ex25Graph`, `ex25Mat1`, `ex25Mat2`, `ex25Mat1_pinv`, `ex25Mat2_pinv`, `ex25Mat1_pinv_edgeSet_eq_sdiff_union`, `ex25Mat2_pinv_edgeSet_eq_union` |
| Section 2, Theorem 2.6 (`mppenta`, L619–626) | `isUnit_leadingPrincipal_of_rank_eq`, `sScalar_pathGraph_eq_and_ne_zero`, `mppenta` |
| Section 2, Remark 2.7 (L628–644) | `rem27Mat`, `rem27Mat_hasTriangleProperty`, `rem27Mat_pinv`, `rem27Mat_pinv_isTridiagonal`, `rem27Mat_sScalar`, `rem27Mat_sScalar_ne_half`, `rem27Mat_newEdgesH` |
| Section 2, Corollary 2.8 (`mptree`, L648–672) | `disjoint_edgeSet_newEdgesH`, `mptree`, `mptree_iff_ncard` |
| Section 2, Example 2.9 (L675–714) | `ex29Graph`, `ex29Graph1`, `ex29Mat`, `ex29Mat_hasTreeangle`, `ex29Mat_sScalar_eq_zero`, `ex29Mat_newEdgesH`, `ex29Mat_pinv`, `ex29Mat_pinv_isTreediagonal` |
| Section 2, Theorem 2.10 (`dag1`, L718–758) | `IsPendantRankOneForm`, `dag1_claim_last_col_zero`, `dag1_mp`, `dag1_mpr_weak`, `dag1_mpr`, `dag1` |
| Section 2, Example 2.11 (L760–786) | `ex211Graph`, `ex211Mat`, `ex211Mat_hasTreeangle`, `ex211Mat_pinv`, `ex211Mat_pinv_isTreediagonal`, `dag1_joint_hypotheses_inhabited` |
