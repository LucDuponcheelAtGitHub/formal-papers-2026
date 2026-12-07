# A 920-Block Explicit Construction Guaranteeing a Triple Intersection with Every 6-Subset of [60]

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (under standard Lean axioms) of the combinatorics preprint:

- **Paulo Henrique Cunha Gomes**, *"A 920-block explicit construction guaranteeing a triple intersection with every 6-subset of [60]"*, `arXiv:2601.06179v1` (`math.CO`, 2026).

## Formalization Notes

In Section 2 (`main.tex:75`, `arXiv:2601.06179v1`), the set union `\mathcal{B} = \mathcal{B}_A \cup \mathcal{B}_C \cup \{G_1, \dots, G_{10}\}` is stated to have cardinality `455 + 455 + 10 = 920`. Because `{G_1, \dots, G_{10}} ⊆ \mathcal{B}_A \cup \mathcal{B}_C`, the literal union has cardinality `910` (`Papers.arxiv_2601_06179.card_constructedBlocks_ne_920`, `Papers.arxiv_2601_06179.card_constructedBlocks`), sharpening `97 ≤ M ≤ 920` to `97 ≤ M ≤ 910` (`Papers.arxiv_2601_06179.minTripleCoverSize_mem_Icc_97_910`) while preserving Theorem 1 and all downstream claims with zero omitted results.

### 1. Overlap of Base Blocks with Pair-Triple Families (`|\mathcal{B}| = 910` vs. `920`)

- **Source location**: `arXiv:2601.06179v1` (`main.tex`), Section 2 (lines 67–75; also echoed in the title, abstract line 25, Section 3 line 79, Section 4 line 119, and Section 7 line 142).
- **Source statement**: After constructing the `455`-element families $\mathcal{B}_A = \{P_i \cup P_j \cup P_k : 1 \le i < j < k \le 15\}$ and $\mathcal{B}_C = \{Q_i \cup Q_j \cup Q_k : 1 \le i < j < k \le 15\}$ and defining the ten consecutive $6$-element base blocks $G_1 = \{1, \dots, 6\}, \dots, G_{10} = \{55, \dots, 60\}$, the preprint defines the set union
  $$\mathcal{B} = \mathcal{B}_A \cup \mathcal{B}_C \cup \{G_1, \dots, G_{10}\}$$
  and states $|\mathcal{B}| = 455 + 455 + 10 = 920$.
- **Note**: The union $(\mathcal{B}_A \cup \mathcal{B}_C) \cup \{G_1, \dots, G_{10}\}$ is not disjoint. For each $1 \le m \le 5$,
  $$G_m = \{6m - 5, \dots, 6m\} = P_{3m - 2} \cup P_{3m - 1} \cup P_{3m} \in \mathcal{B}_A,$$
  and for each $6 \le m \le 10$,
  $$G_m = \{6m - 5, \dots, 6m\} = Q_{3(m-5) - 2} \cup Q_{3(m-5) - 1} \cup Q_{3(m-5)} \in \mathcal{B}_C.$$
  Hence $\{G_1, \dots, G_{10}\} \subseteq \mathcal{B}_A \cup \mathcal{B}_C$, so as a set of $6$-subsets of $[60]$ the constructed family satisfies $\mathcal{B} = \mathcal{B}_A \cup \mathcal{B}_C$ and has exact cardinality $|\mathcal{B}| = 455 + 455 = 910 \neq 920$ (whereas $920$ counts the multiset/disjoint-sum size prior to deduplicating $\{G_1, \dots, G_{10}\}$). Note also that Theorem 1's proof in Section 3 only uses blocks from $\mathcal{B}_A \cup \mathcal{B}_C$.
- **Counterexample and formalization**:
  - Inclusion and overlap of base blocks: `Papers.arxiv_2601_06179.baseBlock_mem_blocksA`, `Papers.arxiv_2601_06179.baseBlock_mem_blocksC`, `Papers.arxiv_2601_06179.baseBlocks_subset_blocksA_union_blocksC`, and `Papers.arxiv_2601_06179.card_inter_blocksA_union_blocksC_baseBlocks` (`#((blocksA ∪ blocksC) ∩ baseBlocks) = 10`) in `Papers/arxiv_2601_06179/Construction.lean`.
  - Disproof of $|\mathcal{B}| = 920$: `Papers.arxiv_2601_06179.card_constructedBlocks_ne_920` (`#constructedBlocks ≠ 920`).
  - Sharp repaired cardinality, multiset count, and upper bounds: `Papers.arxiv_2601_06179.card_constructedBlocks` (`#constructedBlocks = 910`), `Papers.arxiv_2601_06179.card_constructedBlockMultiset` (`constructedBlockMultiset.card = 920`), `Papers.arxiv_2601_06179.minTripleCoverSize_mem_Icc_97_910` (`97 ≤ minTripleCoverSize ∧ minTripleCoverSize ≤ 910`), alongside `Papers.arxiv_2601_06179.minTripleCoverSize_mem_Icc_97_920` (`97 ≤ minTripleCoverSize ∧ minTripleCoverSize ≤ 920`) and an explicit `920`-block superset `Papers.arxiv_2601_06179.exists_family_card_920_isTripleIntersectingFamily`.

## Source & Attribution

- **Title**: *A 920-block explicit construction guaranteeing a triple intersection with every 6-subset of [60]*
- **Author(s)**: Paulo Henrique Cunha Gomes
- **Copyright**: Copyright © 2026 Paulo Henrique Cunha Gomes (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.06179 (`arXiv:2601.06179v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every section and mathematical claim of `arXiv:2601.06179v1` is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero imported megatheorems or unproved hypotheses:

- **Johnson graph covering-radius formulation (Section 1)**: On `[60] = {1, ..., 60}` (`groundSet`), `IsTripleIntersectingFamily` characterizes `6`-uniform families meeting every `6`-subset of `[60]` in at least `3` elements and is proved equivalent both to pointwise distance `≤ 3` in the Johnson graph `J(60, 6)` (`SimpleGraph.johnsonGraph (↥groundSet) 6`, `isTripleIntersectingFamily_iff_johnsonGraph_coveringRadius_three`) and, for nonempty families, to `coveringRadius ≤ 3` (`isTripleIntersectingFamily_iff_coveringRadius_le_three`).
- **Explicit pair-triple construction and cardinality analysis (Section 2)**: `[60]` is partitioned into `halfA = {1, ..., 30}` and `halfC = {31, ..., 60}`, each partitioned into `15` consecutive pairs (`pairA`, `pairC`), generating two disjoint `455`-block `6`-uniform families `blocksA` and `blocksC` (`\binom{15}{3} = 455`), together with the ten consecutive `6`-sets `baseBlock 1, ..., baseBlock 10` (`baseBlocks`). As recorded in `## Formalization Notes`, all ten base blocks already belong to `blocksA ∪ blocksC` (`baseBlocks_subset_blocksA_union_blocksC`, `card_inter_blocksA_union_blocksC_baseBlocks`), so the set union `constructedBlocks = blocksA ∪ blocksC ∪ baseBlocks` has exact cardinality `910` rather than `920` (`card_constructedBlocks`, `card_constructedBlocks_ne_920`); the multiset sum `constructedBlockMultiset` has cardinality `920` (`card_constructedBlockMultiset`), and padding with `10` cross-half `6`-subsets also gives an explicit `920`-block set family (`exists_family_card_920_isTripleIntersectingFamily`).
- **Main triple-intersection theorem (Section 3, Theorem 1)**: Every `6`-subset `S ⊆ [60]` intersects at least one block `B ∈ constructedBlocks` in at least three elements (`exists_mem_constructedBlocks_card_inter_ge_three`, `isTripleIntersectingFamily_constructedBlocks`), and the lifted code of `constructedBlocks` in `J(60, 6)` has exact covering radius `3` (`coveringRadius_constructedBlocks`).
- **Counting lower bound and minimality interval (Section 4)**: Every `6`-block `B ⊆ [60]` covers `N = \sum_{i=3}^{6} \binom{6}{i}\binom{54}{6-i} = 517,870` `6`-subsets (`singleBlockCoverCount_eq`, `card_powersetCard_filter_triple_inter_eq`). Dividing `\binom{60}{6} = 50,063,860` (`choose_60_6_eq`) by `517,870` gives the ceiling lower bound `97 ≤ #ℱ` for every triple-intersecting family (`card_ge_97_of_isTripleIntersectingFamily`) and bounds the minimum covering size `M` (`minTripleCoverSize`) by `97 ≤ M ≤ 910` (`minTripleCoverSize_mem_Icc_97_910`) and hence `97 ≤ M ≤ 920` (`minTripleCoverSize_mem_Icc_97_920`).
- **`(5, 5)` partition viewpoint (Section 5)**: Grouping `G_1, ..., G_{10}` into `(G_1 ∪ ⋯ ∪ G_5, G_6 ∪ ⋯ ∪ G_{10})` recovers `(halfA, halfC)`, forces `\max(|S ∩ A|, |S ∩ C|) ≥ 3` (`card_inter_halfA_add_card_inter_halfC`), decomposes each `G_m` into three disjoint pairs (`baseBlockPairs`), and generalizes to arbitrary `(5, 5)` partitions of `baseBlocks` (`isTripleIntersectingFamily_of_five_five_partition`).
- **`(3, 3, 4)` partition obstruction (Section 6)**: For every `(3, 3, 4)` partition `(𝒢₁, 𝒢₂, 𝒢₃)` of `baseBlocks`, there exists a `(2, 2, 2)`-balanced `6`-subset `S ⊆ [60]` (`exists_balanced_sixSubset_of_three_three_four_partition`) meeting every block contained inside a single group in at most `2` elements (`obstruction_of_three_three_four_partition`, `not_isTripleIntersectingFamily_pairTriples_of_three_three_four_partition`, plus concrete witnesses `canonical_three_three_four_obstruction` and `canonical_three_three_four_pairTriples_obstruction`).

## Module Layout

| File | Source Sections | Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2601_06179/Construction.lean` | Sections 1–3 (Theorem 1) | Ground set `[60]`, Johnson graph `J(60, 6)` radius-`3` equivalence and exact covering radius `3`, `blocksA` / `blocksC` / `baseBlocks` / `constructedBlocks`, `910` vs `920` overlap and multiset/superset analysis, and Theorem 1. |
| `Papers/arxiv_2601_06179/BoundsAndPartitions.lean` | Sections 4–6 | Ball volume `N = 517,870`, lower bound `97 ≤ M`, upper bounds `M ≤ 910 ≤ 920`, `(5, 5)` base-block partition viewpoint, and `(3, 3, 4)` balanced-subset obstruction. |
| `Papers/arxiv_2601_06179.lean` | Full paper | Top-level umbrella re-exporting `Construction` and `BoundsAndPartitions`. |
| `PaperLib/Combinatorics/SimpleGraph/JohnsonCovering.lean` | General combinatorics | Reusable Johnson-ball characterization, sphere/ball volume identities, ceiling covering bound, and general `Finset.pairTriples` pigeonhole covering construction. |
