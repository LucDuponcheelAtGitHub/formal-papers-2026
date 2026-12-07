# An Alternative Proof of Dilworth's Theorem via Local Chain Merges (`arXiv:2606.06513v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *An Alternative Proof of Dilworth's Theorem via Local Chain Merges*
- **Author(s)**: Tao Zhang
- **Copyright**: Copyright © 2026 Tao Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.06513 (`arXiv:2606.06513v3`); arXiv cs.DM (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory formalizes Tao Zhang's note *An Alternative Proof of Dilworth's Theorem via Local Chain Merges* (`arXiv:2606.06513v3`) in Lean 4 using standard axioms (`propext`, `Classical.choice`, `Quot.sound`), with no additional axioms and no open-conjecture assumptions.

The formalization covers every definition, lemma, theorem, and corollary in `main.tex`:

1. **Coloring Schemes, Monochromatic Bottom Segments, and Legal Merges** (`Papers/arxiv_2606_06513/ChainMerge.lean`):
   - **Coloring scheme**: Given a finite poset $S$ (more generally, any finite subset `s : Finset P` of a partial order `P`) and an initial $k$-chain partition $\mathcal{C}$, `partitionColor` and `IsPartitionColoring` capture colorings in which two elements share a color if and only if they belong to the same chain in $\mathcal{C}$.
   - **Monochromatic bottom segments and legal merges**: `bottomSegment` extracts the maximal monochromatic initial segment of a finite chain. When two distinct chains $D_1, D_2 \in \mathcal{C}'$ have minimal elements of the same color and bottom segments $B_1, B_2$ with $\max B_1 < \max B_2$, `IsLegalMerge` merges $B_1$ into $D_2$ (dropping $D_1 \setminus B_1$ when empty) and preserves the chain-partition property (`IsLegalMerge.isChainPartitionOn`, `isChain_union_bottomSegment`).
   - **Segment potential $\Phi$ and finite termination (`Lemma`)**: `segCount` counts maximal monochromatic order-convex segments of a chain (`segCount_eq_card_monochromaticSegments`), and `totalSegments` defines the potential $\Phi(\mathcal{C}') = \sum_{C \in \mathcal{C}'} \mathrm{segCount}(C)$. Each legal merge strictly decreases $\Phi$ by $1$ (`IsLegalMerge.totalSegments_add_one`), while $\Phi(\mathcal{C}') \ge |\mathcal{C}|$ (`card_le_totalSegments_partitionColor`), yielding finite termination at a chain partition whose minimal elements have pairwise distinct colors (`exists_canReachByLegalMerges_distinctMinimalColors`, `exists_legalMerge_sequence_of_chainPartition`).

2. **Inductive Proof of Dilworth's Theorem and Structural Corollary** (`Papers/arxiv_2606_06513/DilworthProof.lean`):
   - **Dilworth's Theorem (`Theorem [Dilworth]`)**: Proved directly by strong induction on $|S|$ using Zhang's local chain-merge construction (`exists_chainPartitionOn_card_eq_maxAntichainCard`, `exists_chainPartitionOn_of_forall_antichain_le`, `dilworth_chainPartition_via_chainMerge`, `minChainCover_eq_antichainWidth_via_chainMerge`), without invoking external proofs of Dilworth's theorem. Deleting a maximal element $e \in S$, partitioning $S' = S \setminus \{e\}$ into $k$ chains $\mathcal{C}$, applying the induction hypothesis and the legal-merge lemma to $U = \{c \in S' \mid c \npreceq e\}$ to obtain $r'' \le k$ chains $\mathcal{U}''$ with distinct minimal colors, and pairing each chain of $\mathcal{U}''$ with the corresponding lower slice $L_i = \{c \in C_i \mid c \preceq e\}$ yields either a $k$-chain partition of $S$ (when $r'' < k$) or a $(k+1)$-chain partition alongside a $(k+1)$-element antichain in $S$ (when $r'' = k$).
   - **Structural Corollary (`Corollary`)**: Combining the legal-merge lemma with a minimal chain partition $\mathcal{C}$ of size $w = \mathrm{antichainWidth}(P)$ shows that every chain partition $\mathcal{C}'$ of a finite poset $P$ transforms via finitely many legal merges into a minimal chain partition $\mathcal{C}''$ with $|\mathcal{C}''| = \mathrm{minChainCover}(P) = \mathrm{antichainWidth}(P)$ (`exists_legalMerge_to_minimal_chainPartition`, `exists_legalMerge_seq_to_minimal_chainPartition`, `exists_legalMerge_to_minimal_of_isPartitionColoring`).

## Module Map

| Source section / result (`main.tex`) | Lean module | Main declarations |
|:--- |:--- |:--- |
| *Coloring and Legal Merges* (lines 27–31) | [`ChainMerge.lean`](Papers/arxiv_2606_06513/ChainMerge.lean) | `IsChainPartitionOn`, `IsChainColoring`, `partitionColor`, `bottomSegment`, `IsLegalMerge` |
| `Lemma` & potential $\Phi$ (lines 32–38) | [`ChainMerge.lean`](Papers/arxiv_2606_06513/ChainMerge.lean) | `segCount`, `totalSegments`, `IsLegalMerge.totalSegments_add_one`, `exists_canReachByLegalMerges_distinctMinimalColors`, `exists_legalMerge_sequence_of_chainPartition` |
| `Theorem [Dilworth]` (lines 48–61) | [`DilworthProof.lean`](Papers/arxiv_2606_06513/DilworthProof.lean) | `lowerSlice`, `upperSlice`, `upperSubposet`, `exists_chainPartitionOn_card_eq_maxAntichainCard`, `dilworth_chainPartition_via_chainMerge`, `minChainCover_eq_antichainWidth_via_chainMerge` |
| `Corollary` (lines 64–72) | [`DilworthProof.lean`](Papers/arxiv_2606_06513/DilworthProof.lean) | `IsPartitionColoring`, `exists_legalMerge_to_minimal_chainPartitionOn`, `exists_legalMerge_to_minimal_chainPartition`, `exists_legalMerge_seq_to_minimal_chainPartition`, `exists_legalMerge_to_minimal_of_isPartitionColoring` |
| Umbrella export | [`../arxiv-2606.06513.lean`](Papers/arxiv_2606_06513/) | Re-exports `ChainMerge` and `DilworthProof` |
