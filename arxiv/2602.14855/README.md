# A Pragmatic Method for Comparing Clusterings with Overlaps and Outliers

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, properties, robustness analysis, and
graph-aware extensions from the preprint *A Pragmatic Method for Comparing Clusterings with Overlaps
and Outliers* (`arXiv:2602.14855v2`).

## Source & Attribution

- **Title**: *A Pragmatic Method for Comparing Clusterings with Overlaps and Outliers*
- **Author(s)**: Ryan DeWolfe, Paweł Prałat, François Théberge
- **Copyright**: Copyright © 2026 Ryan DeWolfe, Paweł Prałat, François Théberge (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.14855 (`arXiv:2602.14855v2`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions and proofs compile with zero `sorry`s under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), formalized inside `namespace Papers.arxiv_2602_14855`:

- **Formalized**:
  - **Section 3 (*The Method*)**: finite clusterings with overlaps and outliers (`Clustering`,
    `Clustering.outliers`), precision/recall/$F_1$/$F^*$ scores (`precisionScore`, `recallScore`,
    `f1Score`, `fStar`), exact bidirectional algebraic equivalence and order-preservation between
    $F_1$ and $F^*$ (`fStar_eq_f1Score_div`, `f1Score_eq_two_mul_fStar_div`,
    `fStar_le_fStar_iff_f1Score_le_f1Score`), coincidence with canonical `Finset.jaccardSimilarity`
    (`fStar_eq_jaccardSimilarity_of_mem`, `asymFStarWO_eq_jaccardSimilarity`), best-match cluster
    score (`clusterMatchScore`), asymmetric/symmetric cluster-weighted scores (`asymWeightedFStar`,
    `symWeightedFStar`), outlier-aware scores (`asymFStarWO`, `fStarWO`), and an overlapping+outlier
    witness on `Fin 4` (`witness_fStarWO_overlapping_outliers`).
  - **Section 4 (*Properties*)**: Proposition 1 (label invariance under both cluster-index
    relabelling and object bijections, $[0, 1]$ normalization and `fStarWO C₁ C₂ = 1 ↔ C₁ = C₂`,
    symmetry, and distinction between outliers and singleton clusters), Proposition 2 and its Remark
    ($1 - F^*_{wo}$ and $1 - F^*_w$ fail the triangle inequality on `Fin 3` and cannot induce a
    `PseudoMetricSpace` or `MetricSpace` on `Clustering α` whenever `3 ≤ Fintype.card α`, in
    contrast to `Finset.jaccardMetricSpace`), and the repaired robustness analysis of Theorem 3
    (`thm:robust`) and Lemma 4 (`lem:two`), including both uniform constant bounds and varying-`n`
    `Asymptotics.IsBigO ⊤` formulations (`isBigO_asymWeightedFStar_singleObjectEdit`,
    `isBigO_asymWeightedFStar_singleObjectEdit_nat`, `isBigO_fStarWO_singleObjectEdit`), the
    bounded-count and bounded-membership $\mathcal{O}(1/|X|)$ corollaries
    (`isBigO_fStarWO_inv_card_of_count_le`, `abs_fStarWO_sub_le_inv_card_of_maxMembership_le`,
    `isBigO_fStarWO_inv_card_of_maxMembership_le`), and a multi-edit witness on `Fin 4`
    (`witness_fStarWO_robust_edits`).
  - **Appendix A (*Proof of Theorem 3*)**: Lemmas 5–6 (`lem:one`, `lem:three`) and the full $K = 4$
    single-object stability proof (`exists_const_fStarWO_robust`), together with compiling
    counterexamples (`Counterexamples.lean`) clarifying two unguarded boundary conditions in the
    preprint statements (see `## Formalization Notes` below).
  - **Section 5.2 (*Graph Aware Clustering Comparison*)**: induced edge clusterings $\mathcal{E}_G$,
    induced vertex clusterings $\mathcal{C}_G$, Galois connection and closure operator
    $\bar{\mathcal{E}}_G = \mathcal{E}_G \circ \mathcal{C}_G$, invariance of induced edge
    clusterings under closure (`edgeClusteringClosure_inducedEdgeClustering`), outlier
    characterization as inter-cluster edges, isomorphism invariance of `graphEdgeFStarWO` and
    `graphClosedEdgeFStarWO`, and a concrete `Fin 5` overlapping-triangle witness.
- **Outside formalization scope**:
  - The empirical Monte-Carlo clustering experiments in Section 5.1 (Figures 1–2), the empirical
    ABCD/Leiden plot in Section 5.2 (Figure 3), and the Python implementation listing in Appendix B
    (`code.py`) are not formalized.

## Formalization Notes

Notice that `main.tex` uses a shared theorem counter (`\newtheorem{prop}[thm]{Proposition}` and
`\newtheorem{lem}[thm]{Lemma}`), so `thm:robust` is numbered **Theorem 3** and `lem:two` is
numbered **Lemma 4** in the compiled preprint (`arXiv:2602.14855v2`). Two minor boundary conditions
in the stated robustness results were clarified during formalization, with compiling counterexamples
under all standing hypotheses and sharp repaired theorems:

1. **Pre-edit vs. post-edit matching count $\gamma$ when removing an object (Theorem 3, `main.tex:209–223` and `main.tex:453–460`, `arXiv:2602.14855v2`)**:
   When an object $x \in C_1$ is removed from a cluster $C_1 \in \mathcal{C}^{(1)}$ (producing
   $\tilde{C}_1 = C_1 \setminus \{x\} \neq \emptyset$ with $\tilde{C}_1 \notin \mathcal{C}^{(1)}$,
   so $|\tilde{\mathcal{C}}^{(1)}| = |\mathcal{C}^{(1)}|$), Theorem 3 defines
   $\gamma = |\{C \in \mathcal{C}^{(2)} : C \text{ matched with } C_1 \text{ or } x \in C\}|$
   in terms of matches with the pre-edit cluster $C_1 \in \mathcal{C}^{(1)}$. Appendix A
   (`main.tex:454`) reduces the removal case by symmetry to the addition case, but $\gamma$ is not
   invariant under exchanging $(\mathcal{C}^{(1)}, C_1)$ and
   $(\tilde{\mathcal{C}}^{(1)}, \tilde{C}_1)$: for $C \in \mathcal{C}^{(2)}$ with $x \notin C$ and
   $C \cap C_1 \neq \emptyset$, removing $x$ increases $F^*(C, \cdot)$ from $F^*(C, C_1)$ to
   $F^*(C, \tilde{C}_1)$, so $\tilde{C}_1$ can newly become the best match in
   $\tilde{\mathcal{C}}^{(1)}$ for clusters that neither contained $x$ nor matched $C_1$ in
   $\mathcal{C}^{(1)}$.
   - **Counterexample (`Papers.arxiv_2602_14855.errata_thm_robust_removal_asymmetry`)**:
     In `Papers/arxiv_2602_14855/Counterexamples.lean`, for any $m \ge 1$ on $X$ of size
     $n = 4m + 4$, taking $C_1 = \{a_0, a_1, a_2, a_3\}$, $x = a_3$,
     $\mathcal{C}^{(1)} = \{C_1\} \cup \{D_k : 0 \le k < m\}$ with
     $D_k = \{a_0, a_1, a_2, b_{k,0}, b_{k,2}, b_{k,3}\}$, and
     $\mathcal{C}^{(2)} = \{E_k : 0 \le k < m\}$ with
     $E_k = \{a_0, a_1, a_2, b_{k,0}, b_{k,1}\}$ satisfies all standing assumptions ($n > 0$,
     $B = 5m > 0$, $|\tilde{\mathcal{C}}^{(1)}| = |\mathcal{C}^{(1)}| = m + 1$, $x \in C_1$,
     $C_1 \setminus \{x\} \notin \mathcal{C}^{(1)}$) and gives $\gamma = 0$, while
     $|F^*_{wo}(\mathcal{C}^{(1)}, \mathcal{C}^{(2)}) -
     F^*_{wo}(\tilde{\mathcal{C}}^{(1)}, \mathcal{C}^{(2)})| \ge 1/140 - 7/(2n) > K / n$
     for every $K \in \mathbb{R}$ once $m > 35(\max(K, 0) + 4)$.
   - **Sharp repair**: Formalized in `Papers/arxiv_2602_14855/Robustness.lean` as
     `Papers.arxiv_2602_14855.abs_fStarWO_sub_removeFromCluster_le` (and the removal branch of
     `Papers.arxiv_2602_14855.exists_const_fStarWO_robust`), replacing `gammaAdd` with
     `gammaRemove C₁ C₂ c x hce`, the number of clusters $C \in \mathcal{C}^{(2)}$ that either
     contain $x$ or match with $C_1 \setminus \{x\}$ in $\tilde{\mathcal{C}}^{(1)}$.

2. **Cluster-collision (merge) and nonemptiness conditions under single-object edits (Theorem 3, `main.tex:209–223`, Lemma 4, `main.tex:229–234`, and Appendix A, `main.tex:380–383`, `main.tex:403–431`, `main.tex:453–460`, `arXiv:2602.14855v2`)**:
   Section 3 (`main.tex:103`) defines a clustering as a *set* of distinct nonempty subsets of $X$.
   When $x \notin C_1$ is added to an existing cluster $C_1 \in \mathcal{C}^{(1)}$ and
   $C_1 \cup \{x\}$ already belongs to $\mathcal{C}^{(1)}$—or symmetrically when $x \in C_1$ is
   removed from a cluster $C_1 \in \mathcal{C}^{(1)}$ and $C_1 \setminus \{x\} \neq \emptyset$
   already belongs to $\mathcal{C}^{(1)}$—replacing $C_1$ merges two clusters:
   $|\tilde{\mathcal{C}}^{(1)}| = |\mathcal{C}^{(1)}| - 1 \neq |\mathcal{C}^{(1)}|$, and the total
   cluster mass drops by $|C_1|$ rather than changing by $1$. This violates the $A + 1$ denominator
   step in the proof of Lemma 4 (`main.tex:415–417`), and places the edit into the "Otherwise"
   branch of Theorem 3 (`main.tex:219–222`) governed by $\Gamma = |\{C \in \mathcal{C}^{(2)} :
   x \in C\}|$, even though merging two clusters can shift both $\hat{F}^*_w$ and $F^*_{wo}$ by a
   fixed constant when $\Gamma = 0$. In addition, Lemma 4's $\mathcal{O}(1 / A)$ bound requires
   $A > 0$ ($\mathcal{C}^{(1)} \neq \emptyset$) so that $1 / A$ does not reduce to Lean's
   totalized division-by-zero value `0`.
   - **Counterexamples (`Papers.arxiv_2602_14855.errata_lem_two_merge`,
     `Papers.arxiv_2602_14855.errata_thm_robust_merge`,
     `Papers.arxiv_2602_14855.errata_lem_two_remove_merge`,
     `Papers.arxiv_2602_14855.errata_thm_robust_remove_merge`, and
     `Papers.arxiv_2602_14855.lem_two_empty_counterexample`)**: In
     `Papers/arxiv_2602_14855/Counterexamples.lean`, for any $m \ge 1$ on
     $X = \mathrm{Fin}(2m + 1)$ partitioned into $S$ (size $m$), $\{x\}$, and $T$ (size $m$) with
     $B = S \cup \{x\}$, taking $\mathcal{C}^{(1)} = \{S, B, T\}$ ($A = 3m + 1$) and
     $\mathcal{C}^{(2)} = \{T\}$ ($B_{\mathrm{tot}} = m > 0$, $\Gamma = 0$) gives
     $|\hat{F}^*_w(\mathcal{C}^{(1)}, \mathcal{C}^{(2)}) -
     \hat{F}^*_w(\tilde{\mathcal{C}}^{(1)}, \mathcal{C}^{(2)})| \ge 1/12$ and
     $|F^*_{wo}(\mathcal{C}^{(1)}, \mathcal{C}^{(2)}) -
     F^*_{wo}(\tilde{\mathcal{C}}^{(1)}, \mathcal{C}^{(2)})| \ge 1/24$ both when adding $x$ to
     $S$ and when removing $x$ from $B$, exceeding $K / A$ and $K / (2m + 1)$ for every
     $K \in \mathbb{R}$ once $m > 12 \max(K, 0)$. For $\mathcal{C}^{(1)} = \emptyset$, adding a
     singleton cluster $\{0\}$ matching $\mathcal{C}^{(2)} = \{\{0\}\}$ shifts $\hat{F}^*_w$ from
     `0` to `1` while `K / 0 = 0` (`lem_two_empty_counterexample`).
   - **Sharp repair**: Formalized in `Papers/arxiv_2602_14855/Robustness.lean` as
     `Papers.arxiv_2602_14855.abs_asymWeightedFStar_sub_addToCluster_le`,
     `Papers.arxiv_2602_14855.abs_asymWeightedFStar_sub_removeFromCluster_le`,
     `Papers.arxiv_2602_14855.exists_const_asymWeightedFStar_move_le`, and
     `Papers.arxiv_2602_14855.exists_const_fStarWO_robust`, making the non-collision hypotheses
     (`insert x c ∉ C₁` for addition, `c.erase x ∉ C₁` for non-singleton removal) and the
     nonemptiness guard (`C₁.clusters.Nonempty` in Lemma 4) explicit, with joint non-vacuity
     verified in `Papers.arxiv_2602_14855.witness_fStarWO_robust_edits`.

## Module Structure

| Source section (`main.tex`, `arXiv:2602.14855v2`) | Lean module | Key declarations |
| :--- | :--- | :--- |
| Section 3 (*The Method*, lines 100–156) | `Papers/arxiv_2602_14855/Defs.lean` | `Clustering`, `f1Score`, `fStar`, `fStar_eq_f1Score_div`, `f1Score_eq_two_mul_fStar_div`, `asymFStarWO_eq_jaccardSimilarity`, `clusterMatchScore`, `asymWeightedFStar`, `symWeightedFStar`, `asymFStarWO`, `fStarWO`, `witness_fStarWO_overlapping_outliers` |
| Section 4 (*Properties*, lines 158–206) | `Papers/arxiv_2602_14855/Properties.lean` | `clusteringOfLabeling`, `fStarWO_clusteringOfLabeling_relabel`, `fStarWO_label_invariant`, `fStarWO_mem_Icc`, `fStarWO_eq_one_iff_eq`, `singletonizeOutliers`, `not_exists_pseudoMetricSpace_fStarWODist`, `not_exists_pseudoMetricSpace_fStarWDist` |
| Section 4 & Appendix A (lines 208–239, 361–532) | `Papers/arxiv_2602_14855/Robustness.lean` | `addToCluster`, `removeFromCluster`, `addSingletonCluster`, `removeSingletonCluster`, `ValidSingleObjectEdit`, `exists_const_asymWeightedFStar_move_le`, `isBigO_asymWeightedFStar_singleObjectEdit`, `isBigO_asymWeightedFStar_singleObjectEdit_nat`, `robustBound`, `exists_const_fStarWO_robust`, `isBigO_fStarWO_singleObjectEdit`, `isBigO_fStarWO_inv_card_of_count_le`, `abs_fStarWO_sub_le_inv_card_of_maxMembership_le`, `isBigO_fStarWO_inv_card_of_maxMembership_le`, `witness_fStarWO_robust_edits` |
| Section 4 & Appendix A (boundary counterexamples) | `Papers/arxiv_2602_14855/Counterexamples.lean` | `errata_thm_robust_removal_asymmetry`, `errata_lem_two_merge`, `errata_thm_robust_merge`, `errata_lem_two_remove_merge`, `errata_thm_robust_remove_merge`, `lem_two_empty_counterexample` |
| Section 5.2 (*Graph Aware Clustering Comparison*, lines 308–342) | `Papers/arxiv_2602_14855/GraphAware.lean` | `inducedEdgeClustering`, `inducedVertexClustering`, `edgeClusteringClosure`, `edgeClusteringClosure_inducedEdgeClustering`, `graphEdgeFStarWO`, `graphClosedEdgeFStarWO`, `graphEdgeFStarWO_iso_invariant`, `witness_graphEdgeFStarWO_strictly_between_zero_and_one` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2602_14855.Defs Papers.arxiv_2602_14855.Properties Papers.arxiv_2602_14855.Robustness Papers.arxiv_2602_14855.Counterexamples Papers.arxiv_2602_14855.GraphAware
```
