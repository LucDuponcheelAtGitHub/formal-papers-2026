# Diagonal $F$-Threshold of Binomial Edge Ideals (`arXiv:2608.28083v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of *Diagonal F-threshold of binomial edge
ideals* by Giancarlo Rinaldo and Francesco Romeo (`arXiv:2608.28083v1`). All declarations reside
in `namespace Papers.arxiv_2608_28083`, are re-exported by `Papers/arxiv_2608_28083.lean`,
and are proved entirely under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero `sorry`s and zero external custom axioms.

## Source & Attribution

- **Title**: *Diagonal F-threshold of binomial edge ideals*
- **Author(s)**: Giancarlo Rinaldo, Francesco Romeo
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2608.28083v1 (`arXiv:2608.28083v1`); arXiv math.AC (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Module Map

Every compiled definition, lemma, proposition, theorem, corollary, remark, and example in
`arXiv:2608.28083v1` (`F-threshold-BEI.tex` through `Block.tex`) is formalized,
including the HHHKR reduced Gröbner basis of $J_G$ and Proposition 2.3 for
$(\mathfrak{m}^{[k]}, J_G)$ proved from first principles:

| Module | Paper Section / Labels | Main Formalized Results |
| :--- | :--- | :--- |
| `Defs.lean` | `Introduction.tex`, `Preliminaries.tex` (`eq: M(u)`) | `binomialEdgeIdeal`, `varsMaximalIdeal`, `varsBracketPow`, `fThreshold`, `diagNu`, `diagFThreshold` |
| `Reduction.lean` | `Preliminaries.tex` (Lemmas 2.1, 2.2) | `fThreshold_tensorProduct_eq_add`, `BinomEquiv`, `diagNu_ring_indep`, `diagNu_sum`, `monomial_mem_of_edge_sum_ge` |
| `Cycles.lean` | `Preliminaries.tex` (Lemma 2.4, Corollary 2.5, Theorem 2.6) | `tendsto_diagFThreshold`, `diagFThreshold_eq_fThreshold_quotient`, `card_le_diagFThreshold`, `diagFThreshold_K2`, `diagFThreshold_odd_cycle` |
| `CombinatorialFormula.lean` | Chip-transfer characterization | `combThreshold`, `diagNu_eq_combThreshold_mul_pred`, `diagFThreshold_eq_combThreshold` |
| `GroebnerBasis.lean`, `PathReduction.lean`, `GroebnerCriterion.lean` | `Preliminaries.tex` (HHHKR admissible paths) | `IsAdmissiblePath`, `admissibleGroebnerSet`, `isReducedGroebnerBasis_admissibleGroebnerSet` |
| `BracketGroebner.lean` | `Preliminaries.tex` (Proposition 2.3) | `reducedGroebnerBasis_bracketSup_spec` (reduced Gröbner basis $\mathcal{M} \cup \mathcal{B}$ of $(\mathfrak{m}^{[k]}, J_G)$) |
| `IndepAndMatching.lean` | `IndMatch.tex` (Lemmas 3.1, 3.2, Proposition 3.3, Corollary 3.4, Theorem 3.5, Remark 3.6) | `two_mul_indepNum_le_diagFThreshold`, `diagFThreshold_le_subgraph`, `diagFThreshold_of_exists_isPerfectMatching`, `diagFThreshold_le_two_mul_card_sub_matchingNum`, `diagFThreshold_bipartite`, `diagFThreshold_cycleGraph`, `diagFThreshold_pathGraph` |
| `CIMatchings.lean` | `Bounds.tex` (Definition 4.1, Proposition 4.2) | `IsCliqueMatching`, `cliqueMatchingNumber`, `cliqueMatchingNumber_induce_sdiff_whisker`, `CIMatching`, `two_mul_aVal_add_bVal_le_diagFThreshold`, `diagFThreshold_le_two_mul_card_sub_bVal` |
| `CIMatchingMaximality.lean` | `Bounds.tex` (Example 4.7, Lemma 4.8, Algorithm 4.9, Lemma 4.10, Lemma 4.11, Remark 4.12, Proposition 4.13, Corollary 4.14, Remark 4.15, Example 4.16) | `not_isReduced_of_exists_unique_neighbor_in_A`, `exists_isLMaximal_mem_verts_of_whisker`, `not_isRMaximal_of_isLMaximal_of_aVal_pos`, `enlarged_compl_subset_A_iff_eq`, `cor_LR_repair`, `diagFThreshold_bipartite_eq_two_mul_card_sub_cliqueMatchingNumber`, and verified counterexamples (`P_3`, `C_4`, `C_5`) |
| `GraphFamilies.lean` | `Block.tex` (Theorem 5.7, Example 5.8, Lemma 5.9, Proposition 5.10) | `diagFThreshold_of_isKFactor_two`, `diagFThreshold_of_spanning_cycles`, `diagFThreshold_petersenGraph`, `diagFThreshold_whisker`, `diagFThreshold_pendantClique_mem` |
| `BlockCovers.lean` | `Block.tex` (Propositions 5.1, 5.2, Corollary 5.3) | `vertexJoin`, `IsBlockStar`, `diagFThreshold_blockStar`, `blockCliqueCover`, `cliqueMatchingNumber_eq_card_of_isBlockGraph_whiskerFree`, `diagFThreshold_of_isBlockGraph_atMostOneWhisker` |
| `BlockGraphs.lean` | `Block.tex` (Remark 5.4, Proposition 5.5, Theorem 5.6, Theorem 5.11) | `IsBlockForest`, `exists_isLMaximal_remLMax`, `exists_cliqueMatching_of_isLMaximal_of_isBlockGraph`, `diagFThreshold_of_isBlockGraph`, `diagFThreshold_of_isCycleWithWhiskers` |

## Formalization Notes

Three mathematical discrepancies in `Bounds.tex` and four boundary-condition repairs in
`Preliminaries.tex`, `Bounds.tex`, and `Block.tex` are documented below, each with formal
witnesses or repairs in `namespace Papers.arxiv_2608_28083`. All downstream results in
Sections 4 and 5 hold unconditionally as formalized.

---

### 1. Reduction Algorithm 4.9 (`Bounds.tex:87–97`)

- **Compiled claim (`Bounds.tex:87–97`)**: Given a $CI$-matching $P$, Step (1) sets
  $F = \{v \in V(G) \setminus V(P) : |N(v) \cap A_P| = 1\} = \{v_1, \ldots, v_\ell\}$ and
  Step (2) simultaneously forms
  $P' = (A_P \setminus \{w_1, \ldots, w_\ell\}, B_P \cup \{\{v_i, w_i\}_{i=1,\ldots,\ell}\})$,
  claiming to output a *reduced* $CI$-matching upon termination ($F = \varnothing$).
- **Discrepancies**:
  1. *Simultaneous clique collision*: Distinct vertices $v_1 \neq v_2 \in F$ can share the same
     unique neighbor $w_1 = w_2 \in A_P$, in which case the added edges $\{v_1, w_1\}$ and
     $\{v_2, w_2\}$ are not vertex-disjoint and do not form a clique matching.
     - Formal counterexample on $P_3 = \mathrm{pathGraph}\ 3$ with $P = (\{1\}, \varnothing)$:
       `Papers.arxiv_2608_28083.algorithm_simultaneous_conflict_pathGraph_three`
       (`Papers/arxiv_2608_28083/CIMatchingMaximality.lean`).
  2. *Termination does not imply reducedness*: A $CI$-matching $P$ can satisfy $F = \varnothing$
     (so the algorithm terminates immediately and returns $P$) while still failing to be
     reduced.
     - Formal counterexample on $C_4 = \mathrm{cycleGraph}\ 4$ with $P = (\{0, 2\}, \varnothing)$
       (equivalent to $P' = (\varnothing, \{\{0, 1\}, \{2, 3\}\})$ with $b_{P'} = 4 > 0 = b_P$):
       `Papers.arxiv_2608_28083.algorithm_fixedPoint_not_isReduced_cycleGraph_four`
       (`Papers/arxiv_2608_28083/CIMatchingMaximality.lean`).
- **Repair**: Performing single-vertex reductions one at a time (`CIMatching.reduceStep`)
  preserves equivalence, strictly decreases $a_P$ while increasing $b_P$ by $2$, and
  terminates in an equivalent $CI$-matching with $F = \varnothing$:
  `Papers.arxiv_2608_28083.exists_equiv_forall_unique_neighbor_false`.

---

### 2. Corollary 4.14 (`Bounds.tex:184–189`)

- **Compiled claim (`Bounds.tex:184–189`)**: Let $G$ be a connected graph satisfying one of
  the two equivalent conditions of Proposition 4.13 (with $a_P > 0$). Then $G$
  has a $CI$-matching $P$ that is simultaneously $L$-maximal and $R$-maximal, and
  $c_G(\mathfrak{m}) = 2n - b(G)$.
- **Discrepancy**: While the threshold equality $c_G(\mathfrak{m}) = 2n - b(G)$ is true, the
  assertion that $G$ admits a single $CI$-matching that is *both* $L$-maximal and $R$-maximal
  is false (and conflicts with Lemma 4.11 whenever no clique-coverable
  $L$-maximal $CI$-matching exists).
  - Formal witness that $P_3 = \mathrm{pathGraph}\ 3$ satisfies both equivalent conditions of
    Proposition 4.13 with $P = (\{0, 2\}, \varnothing)$ ($a_P = 2 > 0$) and
    $B' = \{\{0, 1\}\}$:
    `Papers.arxiv_2608_28083.pathGraph_three_satisfies_prop_eq`.
  - Formal disproof that $P_3$ admits any $CI$-matching that is both $L$-maximal and
    $R$-maximal:
    `Papers.arxiv_2608_28083.not_exists_isLMaximal_and_isRMaximal_pathGraph_three`
    (`Papers/arxiv_2608_28083/CIMatchingMaximality.lean`).
- **Sharp repair**: Under the hypotheses of Proposition 4.13 and either
  equivalent condition, $P$ is $L$-maximal, the enlarged clique matching $B'$ defines an
  $R$-maximal $CI$-matching (so $b' = b(G)$), $v_G(k) = (2n - b(G))(k - 1)$ for all $k \ge 1$,
  and $c_G(\mathfrak{m}) = 2n - b(G)$:
  `Papers.arxiv_2608_28083.cor_LR_repair` and
  `Papers.arxiv_2608_28083.cor_LR_repair_of_eq`.

---

### 3. Introductory Claim for Example 4.16 ($C_5$, `Bounds.tex:193–195`)

- **Compiled claim (`Bounds.tex:193–195`)**: The sentence introducing Example 4.16
  states: *"We provide an example of graph that does not admit a CI-matching that is both
  $L$-maximal and $R$-maximal"*, and takes $G = C_5$.
- **Discrepancy**: On $C_5$, every $CI$-matching $Q$ satisfies $2a_Q + b_Q \le 4$ and
  $b_Q \le 4 = b(C_5)$. Consequently, the clique matching
  $P' = (\varnothing, \{\{0, 1\}, \{2, 3\}\})$ achieves both $2a_{P'} + b_{P'} = 4$ and
  $b_{P'} = 4$, so $C_5$ **does** admit a $CI$-matching that is simultaneously $L$-maximal and
  $R$-maximal.
  - Formal disproof on `SimpleGraph.cycleGraph 5`:
    `Papers.arxiv_2608_28083.c5P'_isLMaximal_and_isRMaximal` and
    `Papers.arxiv_2608_28083.exists_isLMaximal_and_isRMaximal_cycleGraph_five`
    (`Papers/arxiv_2608_28083/CIMatchingMaximality.lean`).
- **Note**: The quantitative computations in the body of Example 4.16 remain completely
  valid and are formalized: $P = (\{0\}, \{\{2, 3\}\})$ is $L$-maximal with
  $2a_P + b_P = 4$, its enlargement $B' = \{\{0, 1\}, \{2, 3\}\}$ leaves $A' = \{4\}$ with
  $2a' + b' = 6$, and $c_{C_5}(\mathfrak{m}) = 5$ lies strictly between $4$ and $6$
  (`c5P_isLMaximal`, `isEnlargedCliqueMatching_c5P_c5B'`, `two_mul_c5B'_compl_add_size`,
  `diagFThreshold_cycleGraph_five`). Meanwhile, $P_3$ (item 2 above) does provide an actual
  example of a connected graph admitting no $CI$-matching that is both $L$-maximal and
  $R$-maximal.

---

### 4. Boundary-Condition Repairs

- **Proposition 2.3 (`Preliminaries.tex:87–104`)**: Adds the hypothesis `2 ≤ k` (`hk : 2 ≤ k`)
  in `reducedGroebnerBasis_bracketSup_spec`, `admissibleGroebnerSet_subset_reducedGroebnerBasis_bracketSup`,
  and `isMonomial_of_mem_reducedGroebnerBasis_bracketSup_sdiff`. At $k = 1$,
  $(\mathfrak{m}^{[1]}, J_G) = \mathfrak{m}$ (`varsBracketPow_one_sup_binomialEdgeIdeal`), so
  its reduced Gröbner basis consists solely of the degree-$1$ variables $\{x_i, y_i\}$ and
  contains none of the binomials of $J_G$.
- **Lemma 4.11 (`Bounds.tex:131–140`)**: Adds `[Nontrivial V]` in
  `not_isRMaximal_of_isLMaximal_of_aVal_pos` to exclude the one-vertex graph $K_1$, on which
  $(\{0\}, \varnothing)$ is both $L$-maximal and $R$-maximal with $a_P = 1 > 0$
  (`k1_isLMaximal_isRMaximal_aVal_pos`).
- **Proposition 5.2 (`Block.tex:30–60`)**: Adds `2 ≤ Fintype.card V` in
  `isCliqueMatching_blockCliqueCover`, `cliqueMatchingVerts_blockCliqueCover`,
  `cliqueMatchingSize_blockCliqueCover`, and
  `cliqueMatchingNumber_eq_card_of_isBlockGraph_freeVerts_mem` to exclude $K_1$, on which
  every block has cardinality $1 < 2$ and $b(K_1) = 0 \ne 1$.
- **Corollary 5.3 (`Block.tex:61–70`)**: Adds `2 ≤ Fintype.card V` in
  `cliqueMatchingNumber_eq_card_of_isBlockGraph_whiskerFree`,
  `diagNu_of_isBlockGraph_whiskerFree`, `diagFThreshold_of_isBlockGraph_whiskerFree`,
  `cliqueMatchingNumber_of_isBlockGraph_atMostOneWhisker`,
  `diagNu_of_isBlockGraph_atMostOneWhisker`, and
  `diagFThreshold_of_isBlockGraph_atMostOneWhisker` to exclude $K_1$ (where $b(K_1) = 0 \ne 1$
  and $c_{K_1}(\mathfrak{m}) = 2 \ne 1$).
