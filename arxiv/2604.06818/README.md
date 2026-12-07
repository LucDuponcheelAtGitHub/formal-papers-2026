# Bounds for (Strong) Roman $k$-Dominations (`arXiv:2604.06818`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of *Bounds for (strong) Roman $k$-dominations* by Fahimeh Khosh-Ahang Ghasr (`arXiv:2604.06818`, *Discrete Mathematics*, DOI `10.1016/j.disc.2026.115168`).

> **Scope note (statement-scope repairs and partial refutations):**
> - In Theorem 2.3(4), the $n \ge 3$ hypothesis was omitted; `K_1` (`n = 1`) and `K_2` (`n = 2`) violate the stated bounds, while the bounds hold for every connected graph of order $n \ge 3$ (proved via Corollary 3.2).
> - In Theorem 3.4, the characterization for trees holds for all $k \ge 2$, the characterization for connected graphs holds for $k \in \{2, 4, 6\}$, and the $\Leftarrow$ direction holds for all $k \ge 2$; however, the non-tree $\Rightarrow$ direction is refuted under all standing and local hypotheses for every odd $k \ge 3$ and every even $k \ge 8$ by the connected 8-vertex corona $C_4 \circ K_1$ (`Papers.arxiv_2604_06818.not_strongRomanDominationNumber_eq_iff_branch_or_cycleFive`).
> - In Theorem 3.5, the characterization for trees holds for all $k \ge 2$ and the characterization for connected graphs holds for all $k \ge 4$; however, the non-tree $\Rightarrow$ direction is refuted under all standing and local hypotheses for $k \in \{2, 3\}$ by $C_4 \circ K_1$ (`Papers.arxiv_2604_06818.not_romanDominationNumber_eq_iff_isP4BranchGraph`).

## Source & Attribution

- **Title**: *Bounds for (strong) Roman k-dominations*
- **Author(s)**: Fahimeh Khosh-Ahang Ghasr
- **Copyright**: Copyright © 2026 Fahimeh Khosh-Ahang Ghasr (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.06818 (`arXiv:2604.06818v1`); DOI: https://doi.org/10.1016/j.disc.2026.115168; Discrete Mathematics
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

1. **Omitted $n \ge 3$ guard in Theorem 2.3(4)** (`manuscript.tex:179–183`, `arXiv:2604.06818`):
   Theorem 2.3(4) is stated without $n \ge 3$ under the standing hypotheses ($k \ge 2$, finite connected simple graph $G$ of order $n$). On $K_1$ (`n = 1`) and $K_2$ (`n = 2`), both bounds fail for all $k \ge 2$ (`Papers.arxiv_2604_06818.not_bound_four_even`, `Papers.arxiv_2604_06818.not_bound_four_odd`, `strongRomanDominationNumber_unique_gt_bound`, `romanDominationNumber_unique_gt_bound`, `romanDominationNumber_pathGraph_two_gt_bound`, `strongRomanDominationNumber_pathGraph_two_gt_bound`). Under the sharp hypothesis $n \ge 3$, every case of Theorem 2.3(4) holds as a consequence of Corollary 3.2 (`romanDominationNumber_le_bound_four_even`, `strongRomanDominationNumber_le_bound_four_even`, `romanDominationNumber_le_bound_four_odd`, `strongRomanDominationNumber_le_bound_four_odd`, `domination_bounds_four_rat`).
2. **Non-tree $\Rightarrow$ scope of Theorems 3.4 and 3.5**:
   - **Theorem 3.4** (`manuscript.tex:490`, `arXiv:2604.06818`; non-tree $\Rightarrow$ direction for odd $k \ge 3$ and even $k \ge 8$): the literal statement admits a counterexample under all standing and local hypotheses, negated in `Papers.arxiv_2604_06818.not_strongRomanDominationNumber_eq_iff_branch_or_cycleFive` (counterexample witness `Papers.arxiv_2604_06818.strongRomanDominationNumber_cycleGraph_four_corona_bot_counterexample`, standing-hypothesis non-vacuity `Papers.arxiv_2604_06818.nonvacuity_standing_hypotheses`). Verified positive cases: all trees for $k \ge 2$ (`strongRomanDominationNumber_eq_iff_of_isTree`), connected graphs for $k \in \{2, 4, 6\}$ (`strongRomanDominationNumber_eq_iff_cycleFive_or_isP5BranchGraph`), and the $\Leftarrow$ direction for all $k \ge 2$ (`strongRomanDominationNumber_eq_of_branch_or_cycleFive`). Dependent downstream results: None (all remaining results in the paper are independent of the non-tree $\Rightarrow$ claim and are formalized in full).
   - **Theorem 3.5** (`manuscript.tex:763`, `arXiv:2604_06818`; non-tree $\Rightarrow$ direction for $k \in \{2, 3\}$): the literal statement admits a counterexample under all standing and local hypotheses, negated in `Papers.arxiv_2604_06818.not_romanDominationNumber_eq_iff_isP4BranchGraph` (counterexample witness `Papers.arxiv_2604_06818.romanDominationNumber_cycleGraph_four_corona_bot_counterexample`, standing-hypothesis non-vacuity `Papers.arxiv_2604_06818.nonvacuity_standing_hypotheses_roman`). Verified positive cases: all trees for $k \ge 2$ (`romanDominationNumber_eq_iff_isP4BranchTree`) and connected graphs for $k \ge 4$ (`romanDominationNumber_eq_iff_isP4BranchGraph`). Dependent downstream results: None (all remaining results in the paper are independent of the non-tree $\Rightarrow$ claim and are formalized in full).
   - Notice that adding a root-to-non-root chord between branches of a branch tree can preserve $\gamma_k^s$ or $\gamma_k$ without creating another spanning branch tree; in particular, $C_4 \circ K_1$ is a $P_4 \circ K_1$ spanning $\{P_4\}$-branch tree with an added leaf-to-leaf chord rather than root-to-root edges.
3. **Source language and diagrams**:
   The source manuscript is in English. Inline TikZ diagrams (Figures 1–5) were inspected and their combinatorial structures and branch weightings are faithfully formalized directly on `SimpleGraph` and `Fin`-indexed vertex assignments.

## Architecture & Module Map

### Shared Foundation Modules (`PaperLib`)

- `PaperLib.Combinatorics.SimpleGraph.StrongRoman`: `SimpleGraph.IsRomanDomFunc`, `SimpleGraph.IsStrongRomanDomFunc`, `SimpleGraph.romanKDominationNumber`, `SimpleGraph.strongRomanDominationNumber`, normalization (`exists_isStrongRomanDomFunc_zero_or_two_mul_ge`), domination comparison, and scaling inequalities.
- `PaperLib.Combinatorics.SimpleGraph.RomanReduction`: pendant-leaf zero normalization, pendant attachment/deletion invariance, and subdivided-pendant neighbor bounds (`subdivideLeafNeighbors`).
- `PaperLib.Combinatorics.SimpleGraph.BranchGraph`: rooted-product structural lemmas (`PaperLib.Combinatorics.SignedGraph.RootedProduct`), path Jordan centers (`center_pathGraph_four`, `center_pathGraph_five`), and $\mathcal{B}$-branch graph/tree predicates (`IsBranchGraph`, `IsBranchTree`, `IsP4BranchGraph`, `IsP5BranchGraph`, `IsP45BranchGraph`).

### Paper Modules (`Papers.arxiv_2604_06818`)

| Module | Contents |
| --- | --- |
| `Papers.arxiv_2604_06818` | Re-exports all paper modules below. |
| `Papers.arxiv_2604_06818.Basic` | Upper-bound coefficients (`romanUpperNum`, `romanUpperCoeff`, `strongRomanNumer`, `strongRomanDen`, `strongRomanUpperCoeff`), Lemma 2.1, Proposition 2.2, Theorem 2.3(1)–(3), Lemma 2.4, Lemma 2.5. |
| `Papers.arxiv_2604_06818.SmallGraphs` | Small-order counterexamples on $K_1, K_2$ for Theorem 2.3(4), plus star, double-star, $P_4$, $P_5$, and $C_4$ bounds. |
| `Papers.arxiv_2604_06818.CycleFive` | Exact values and strict bounds on $C_5$ and $P_5$ (Lemma 3.3(1)). |
| `Papers.arxiv_2604_06818.Corona` | Exact $\gamma_k(C_4 \circ K_1)$ and $\gamma_k^s(C_4 \circ K_1)$. |
| `Papers.arxiv_2604_06818.BranchBounds` | Rooted-product domination gluing and Lemma 3.3(1)–(5), Theorem 3.5 ($\Leftarrow$). |
| `Papers.arxiv_2604_06818.TreeDecomposition` | Rooted-tree sector pruning, penultimate degree cases, and spider sector bounds. |
| `Papers.arxiv_2604_06818.TreeBounds` | Theorem 3.1, Corollary 3.2, single-step equality decompositions, and repaired Theorem 2.3(4) for $n \ge 3$. |
| `Papers.arxiv_2604_06818.StrongExtremal` | Theorem 3.4 (trees $k \ge 2$, connected $k \in \{2,4,6\}$, unified $\Leftarrow$ for $k \ge 2$, and $C_4 \circ K_1$ refutation). |
| `Papers.arxiv_2604_06818.RomanExtremal` | Theorem 3.5 (trees $k \ge 2$, connected $k \ge 4$, and $C_4 \circ K_1$ refutation for $k \in \{2,3\}$). |

## Source-to-Lean Correspondence

| Manuscript item | Source location | Lean declaration(s) |
| --- | --- | --- |
| Lemma 2.1 | `manuscript.tex:157–159` | `exists_optimal_strongRomanDomFunc_normalized` |
| Proposition 2.2 | `manuscript.tex:160–163` | `strongRomanDominationNumber_between_dominationNumber` |
| Theorem 2.3(1)–(3) | `manuscript.tex:172–178` | `romanDominationNumber_mul_le_of_pos`, `strongRomanDominationNumber_mul_le_of_pos`, `romanDominationNumber_mul_add_one_fiber_bound`, `strongRomanDominationNumber_mul_add_one_zero_bound` |
| Theorem 2.3(4) | `manuscript.tex:179–183` | `not_bound_four_even`, `not_bound_four_odd` (unconstrained $n$); `romanDominationNumber_le_bound_four_even`, `strongRomanDominationNumber_le_bound_four_even`, `romanDominationNumber_le_bound_four_odd`, `strongRomanDominationNumber_le_bound_four_odd`, `domination_bounds_four_rat` (repaired for $n \ge 3$) |
| Lemma 2.4 | `manuscript.tex:239–245` | `exists_optimal_romanDomFunc_leaf_eq_zero`, `exists_optimal_strongRomanDomFunc_leaf_eq_zero`, `romanDominationNumber_attachPendants_eq`, `strongRomanDominationNumber_attachPendants_eq`, `romanDominationNumber_deleteLeaf_eq`, `strongRomanDominationNumber_deleteLeaf_eq` |
| Lemma 2.5 | `manuscript.tex:254–260` | `ncard_leafNeighbors_eq_zero_of_subdivide`, `ncard_leafNeighbors_le_one_of_subdivide` |
| Theorem 3.1 | `manuscript.tex:292–304` | `romanDominationNumber_le_of_isTree`, `strongRomanDominationNumber_le_of_isTree`, `romanDominationNumber_rat_le_of_isTree`, `strongRomanDominationNumber_rat_le_of_isTree` |
| Corollary 3.2 | `manuscript.tex:376–391` | `romanDominationNumber_le_of_connected`, `strongRomanDominationNumber_le_of_connected`, `romanDominationNumber_rat_le_of_connected`, `strongRomanDominationNumber_rat_le_of_connected` |
| Lemma 3.3(1)–(5) | `manuscript.tex:449–458` | `strongRomanDominationNumber_cycleGraph_five_eq_bound`, `strongRomanDominationNumber_eq_of_isP5BranchGraph_two_four_six`, `strongRomanDominationNumber_eight_eq_of_isP5BranchGraph`, `strongRomanDominationNumber_eq_of_isP5BranchGraph`, `strongRomanDominationNumber_eq_of_isP4BranchGraph`, `strongRomanDominationNumber_eight_eq_of_isP45BranchGraph` |
| Theorem 3.4 | `manuscript.tex:490–498` | `strongRomanDominationNumber_eq_iff_of_isTree`, `strongRomanDominationNumber_rat_eq_iff_of_isTree`, `strongRomanDominationNumber_eq_iff_cycleFive_or_isP5BranchGraph`, `strongRomanDominationNumber_rat_eq_iff_cycleFive_or_isP5BranchGraph`, `strongRomanDominationNumber_eq_of_branch_or_cycleFive`, `strongRomanDominationNumber_rat_eq_of_branch_or_cycleFive`, `not_strongRomanDominationNumber_eq_iff_branch_or_cycleFive` |
| Theorem 3.5 | `manuscript.tex:763–765` | `romanDominationNumber_eq_iff_isP4BranchTree`, `romanDominationNumber_rat_eq_iff_isP4BranchTree`, `romanDominationNumber_eq_iff_isP4BranchGraph`, `romanDominationNumber_rat_eq_iff_isP4BranchGraph`, `not_romanDominationNumber_eq_iff_isP4BranchGraph` |
