# A Note on the Laplacian Eigenvectors of Threshold Graphs (`arXiv:2605.03645v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of all definitions, lemmas, propositions, theorems, and corollaries
from James L. Borg, Irene Sciriha, and Zoia Sherman, *"A Note on the Laplacian Eigenvectors of
Threshold Graphs"* (`arXiv:2605.03645v2`, submitted 2026-05-06), verified under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record three minor statement discrepancies identified while formalizing
James L. Borg, Irene Sciriha, and Zoia Sherman, *"A Note on the Laplacian Eigenvectors of
Threshold Graphs"* (`arXiv:2605.03645v2`, `SpectralTechnqsNSGVertxLab.tex`). For each item, the
formalization provides both a Lean proof refuting the literal wording on a concrete graph and a
proof of the intended theorem under the corrected hypothesis.

### 1. Intra-Cell Twin Homogeneity and Parity in Nested Cell Partitions (Theorem 2.4)

- **Source location**: `SpectralTechnqsNSGVertxLab.tex`, Section 2.1, Theorem 2.4 (lines 209–222,
  `arXiv:2605.03645v2`).
- **Note**: The literal statement considers a graph $G$ with an odd number $r$ of distinct
  degrees inducing an equitable vertex partition into alternating cliques $A_{2k+1}$ and cocliques
  $A_{2k}$, requiring strict closed-neighborhood nesting $N[v_1] \subset N[v_3] \subset \dots \subset N[v_r]$
  on clique cells and strict open-neighborhood nesting $N(v_{r-1}) \subset N(v_{r-3}) \subset \dots \subset N(v_2)$
  on coclique cells. However, without also requiring intra-cell twin homogeneity (that vertices
  in the same cell are closed twins $N[u] = N[v]$ in cliques and open twins $N(u) = N(v)$ in
  cocliques), non-threshold graphs can satisfy every literal hypothesis. In addition, the formal
  statement explicitly restricts to odd $r$ (with even $r$ only noted informally at line 222).
- **Formalized counterexample & repair**:
  - `nestedCounterexampleGraph` (`Fin 12`), `nestedCounterexampleGraph_degree_eq_iff`,
    `card_range_degree_nestedCounterexampleGraph`, `isEquitablePartition_nestedCounterexampleGraph`,
    `nestedCounterexampleGraph_cells_alternating`, `nestedCounterexampleGraph_closed_nesting`,
    `nestedCounterexampleGraph_open_nesting`, and `not_isThresholdGraph_nestedCounterexampleGraph`
    in [`NestedBlockCharacterizations.lean`](Papers/arxiv_2605_03645/NestedBlockCharacterizations.lean) verify all literal
    hypotheses on a connected 12-vertex non-threshold graph with 5 distinct degrees
    (`{2, 5, 7, 9, 11}`) and an induced $P_4$.
  - `IsRepairedNestedPartition`, `card_range_degree_of_isRepairedNestedPartition`, and
    `repaired_theoNested_iff` in
    [`NestedBlockCharacterizations.lean`](Papers/arxiv_2605_03645/NestedBlockCharacterizations.lean) prove the equivalence
    (including cross-cell degree distinctness `G.degree u = G.degree v ↔ π u = π v`) for
    arbitrary cell-type parity (`firstClique : Bool`) once intra-cell twin homogeneity is
    included.

### 2. Off-Diagonal Block Convention in BCS Adjacency Matrices (Theorem 2.5)

- **Source location**: `SpectralTechnqsNSGVertxLab.tex`, Section 2.1, Theorem 2.5 and the
  subsequent unnumbered block-matrix display (lines 226–261, `arXiv:2605.03645v2`; note that the
  TeX label `NSGBlockAdjacency` at line 261 is placed outside the Theorem 2.5 environment after
  the display equation).
- **Note**: Theorem 2.5 states (lines 226–233) that the diagonal blocks $B_{ii}$ alternate
  between cliques and cocliques and that for each row $i$, the off-diagonal blocks
  $B_{i(i+1)}, B_{i(i+2)}, \dots, B_{ir}$ alternate between $\mathbf{J}$ and $\mathbf{0}$ starting
  with $\mathbf{J}$ if $B_{ii}$ is a clique and $\mathbf{0}$ if $B_{ii}$ is a coclique. Because
  consecutive diagonal blocks alternate, this rule implies $B_{ij} = \mathbf{J}$ for $i < j$ iff
  $B_{jj}$ is a *coclique*, which conflicts both with threshold graphs and with the paper's own
  display equation at lines 251–259 ($B_{i1} = \dots = B_{i(i-1)} = \mathbf{J}$ iff $B_{ii}$ is a
  clique, i.e., $B_{ij} = \mathbf{J}$ iff $B_{jj}$ is a clique for $i < j$).
- **Formalized counterexample & repair**:
  - `HasPaperLiteralBlockAdj`, `hasPaperLiteralBlockAdj_offDiag_iff`, `c212Graph`,
    `isThresholdGraph_c212Graph`, and `not_hasPaperLiteralBlockAdj_c212Graph` in
    [`NestedBlockCharacterizations.lean`](Papers/arxiv_2605_03645/NestedBlockCharacterizations.lean) prove that the
    threshold graph $C(2, 1, 2)$ admits no surjective partition satisfying the literal
    starting-block rule, while `blockAdjCounterexample` ($K_3 \sqcup K_2$ on `Fin 5`) satisfies
    `HasPaperLiteralBlockAdj` (`hasPaperLiteralBlockAdj_blockAdjCounterexample`) yet fails to be a
    threshold graph via an induced $2K_2$ (`not_isThresholdGraph_blockAdjCounterexample`).
  - `HasThresholdBlockAdj` and `isThresholdGraph_iff_hasThresholdBlockAdj` in
    [`NestedBlockCharacterizations.lean`](Papers/arxiv_2605_03645/NestedBlockCharacterizations.lean) formalize and prove
    the characterization under the corrected column-cell rule ($B_{ij} = \mathbf{J}$ iff cell $j$
    is a clique for $i < j$, matching lines 251–259).

### 3. Fixed BCS Vertex Labelling in the Commutative Laplacian Algebra (Theorem 3.6)

- **Source location**: `SpectralTechnqsNSGVertxLab.tex`, Section 3, Theorem 3.6 (lines 603–605,
  `arXiv:2605.03645v2`).
- **Note**: Theorem 3.6 states that the space of Laplacian matrices of threshold graphs of
  order $n$ is a commutative algebra. On a fixed vertex set `Fin n`, this holds for threshold graphs
  sharing a common creation-sequence vertex ordering (simultaneously diagonalized by the standard
  orthogonal eigenbasis $B_n$); if arbitrary vertex permutations are allowed on `Fin n`, two
  isomorphic threshold graphs on `Fin 3` need not have commuting Laplacian matrices. Moreover,
  because every Laplacian annihilates the all-ones vector, the span of creation-sequence threshold
  Laplacians forms an $(n - 1)$-dimensional commutative non-unital subalgebra (and generates a
  commutative unital subalgebra containing $I_n$).
- **Formalized counterexample & repair**:
  - `not_commute_unaligned_threshold_lapMatrix` in
    [`ThresholdLaplacianAlgebra.lean`](Papers/arxiv_2605_03645/ThresholdLaplacianAlgebra.lean) proves on `Fin 3` that
    `thresholdSeqGraph ![false, true, false]` and its image under `Equiv.swap 1 2` are both
    threshold graphs whose Laplacian matrices do not commute.
  - `commute_lapMatrix_thresholdSeqGraph`, `thresholdLaplacianSpan_eq_span_bcs`,
    `finrank_thresholdLaplacianSpan`, `mul_mem_thresholdLaplacianSpan`,
    `thresholdLaplacianNonUnitalSubalgebra`, `one_notMem_thresholdLaplacianNonUnitalSubalgebra`,
    `finrank_thresholdLaplacianNonUnitalSubalgebra`,
    `commute_of_mem_thresholdLaplacianNonUnitalSubalgebra`, `thresholdLaplacianAlgebra`, and
    `commute_of_mem_thresholdLaplacianAlgebra` in
    [`ThresholdLaplacianAlgebra.lean`](Papers/arxiv_2605_03645/ThresholdLaplacianAlgebra.lean) formalize and prove the
    aligned-labelling commutative subalgebra theorem.

## Source & Attribution

- **Title**: *A Note on the Laplacian Eigenvectors of Threshold Graphs*
- **Authors**: James L. Borg, Irene Sciriha, Zoia Sherman
- **Copyright**: Copyright © 2026 James L. Borg, Irene Sciriha, and Zoia Sherman (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2605.03645 (`arXiv:2605.03645v2`, 2026-05-06)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/
  (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original work and this adaptation are provided without
  warranties of any kind, as set forth in Section 5 of CC BY 4.0
  (https://creativecommons.org/licenses/by/4.0/legalcode#s5).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2605_03645/*.lean`,
  `README.md`, and `## Formalization Notes`) is an AI-generated adaptation translating the
  mathematical statements and proofs of the preprint into Lean 4. No endorsement by or affiliation
  with the original authors or copyright holders is implied.

## Overview & Module Structure

All declarations live inside `namespace Papers.arxiv_2605_03645` and are stated on canonical
`SimpleGraph`, `Matrix`, and `YoungDiagram` representations:

| Module | Mathematical Scope |
|:--- |:--- |
| [`Papers/arxiv_2605_03645/CreativeSequences.lean`](Papers/arxiv_2605_03645/CreativeSequences.lean) | Binary creative sequences (`IsBinaryCreativeSeq`, `thresholdSeqGraph_eq_iff_of_bcs`), compact creative sequences (`CompactCreativeSeq`), and equitable cell partitions (`isEquitablePartition_toGraphWith`). |
| [`Papers/arxiv_2605_03645/AntiregularGraphs.lean`](Papers/arxiv_2605_03645/AntiregularGraphs.lean) | Connected antiregular threshold graphs `C(2, 1, ..., 1)` (`antiregularCCS`, `antiregularGraph`, `antiregularBCS`), distinct degree count (`card_range_degree_antiregularGraph`), and even-order monotonic degree sequences (`antiregularGraph_even_sorted_degrees`). |
| [`Papers/arxiv_2605_03645/NestedBlockCharacterizations.lean`](Papers/arxiv_2605_03645/NestedBlockCharacterizations.lean) | Nested neighborhood partition characterization (`IsRepairedNestedPartition`, `card_range_degree_of_isRepairedNestedPartition`, `repaired_theoNested_iff`) and off-diagonal block adjacency matrix characterization (`HasThresholdBlockAdj`, `isThresholdGraph_iff_hasThresholdBlockAdj`). |
| [`Papers/arxiv_2605_03645/FerrersDiagrams.lean`](Papers/arxiv_2605_03645/FerrersDiagrams.lean) | Degree-sequence Ferrers–Young diagrams (`degreeDiagram`), Durfee-square condition (`HasThresholdDurfeeCond`), and threshold diagram shape (`HasThresholdFYDShape`, `hasThresholdDurfeeCond_iff_hasThresholdFYDShape`). |
| [`Papers/arxiv_2605_03645/ConjugateSpectrum.lean`](Papers/arxiv_2605_03645/ConjugateSpectrum.lean) | Laplacian spectrum of threshold graphs equals `0` together with the conjugate degree sequence (`HasConjugateLaplacianSpectrum`, `hasConjugateLaplacianSpectrum_of_isThresholdGraph`). |
| [`Papers/arxiv_2605_03645/FerrersSpectrumTFAE.lean`](Papers/arxiv_2605_03645/FerrersSpectrumTFAE.lean) | Five-way equivalence (`tfae_threshold_ferrers_spectrum`) between the Durfee-square condition, the Ferrers–Young diagram shape, `{P₄, C₄, 2K₂}`-freeness, the conjugate Laplacian spectrum, and threshold graphs, plus the `C(2,3,4,5)` witness. |
| [`Papers/arxiv_2605_03645/LaplacianEigenbasis.lean`](Papers/arxiv_2605_03645/LaplacianEigenbasis.lean) | Universal standard orthogonal Laplacian eigenbasis `B_n` (`standardLaplacianEigvec`, `standardLaplacianBasis`), antiregular spectrum (`laplacianSpectrumMultiset_antiregularGraph`), uniqueness of its primitive integer eigenbasis (`unique_primitive_integer_eigenbasis_antiregular`), and simultaneous eigenbasis characterization (`isThresholdGraph_iff_exists_standardLaplacianEigenbasis`). |
| [`Papers/arxiv_2605_03645/ThresholdLaplacianAlgebra.lean`](Papers/arxiv_2605_03645/ThresholdLaplacianAlgebra.lean) | Nonzero eigenvalue multiplicities from compact creative sequences (`count_laplacianSpectrumMultiset_toGraph`, `laplacianSpectrumMultiset_compactCreativeSeq`) and the `(n - 1)`-dimensional commutative algebra of aligned BCS threshold Laplacians (`finrank_thresholdLaplacianSpan`, `thresholdLaplacianNonUnitalSubalgebra`, `thresholdLaplacianAlgebra`). |

## Source-to-Lean Correspondence

| Paper Result (`arXiv:2605.03645v2`) | Lean Declaration(s) |
|:--- |:--- |
| Section 2.1, Definitions 2.1–2.2 (BCS & CCS definitions, equitable partition) | `IsBinaryCreativeSeq`, `thresholdSeqGraph_eq_iff_of_bcs`, `IsThresholdGraph.exists_iso_bcs`, `CompactCreativeSeq`, `CompactCreativeSeq.isEquitablePartition_toGraphWith` |
| Section 2.1, Definition 2.3 (Connected antiregular threshold graph) | `antiregularCCS`, `antiregularGraph`, `connected_antiregularGraph`, `isThresholdGraph_antiregularGraph`, `card_range_degree_antiregularGraph`, `antiregularGraph_even_sorted_degrees` |
| Theorem 2.4 | `IsRepairedNestedPartition`, `card_range_degree_of_isRepairedNestedPartition`, `repaired_theoNested_iff`, `nestedCounterexampleGraph`, `not_isThresholdGraph_nestedCounterexampleGraph` (see `## Formalization Notes`) |
| Theorem 2.5 (and subsequent block-matrix display) | `HasThresholdBlockAdj`, `isThresholdGraph_iff_hasThresholdBlockAdj`, `c212Graph`, `not_hasPaperLiteralBlockAdj_c212Graph`, `blockAdjCounterexample`, `not_isThresholdGraph_blockAdjCounterexample` (see `## Formalization Notes`) |
| Theorem 2.6 | `hasThresholdDurfeeCond_iff_hasThresholdFYDShape`, `hasConjugateLaplacianSpectrum_of_isThresholdGraph`, `tfae_threshold_ferrers_spectrum`, `c2345Graph_threshold_and_spectrum_witness` |
| Lemma 3.1 | `laplacianSpectrumMultiset_antiregularGraph` |
| Theorem 3.2 & Eq. (1) | `standardLaplacianEigvecInt`, `standardLaplacianEigvec`, `standardLaplacianBasisMatrix`, `gcd_standardLaplacianEigvecInt_eq_one`, `dotProduct_standardLaplacianEigvec_eq_zero`, `unique_primitive_integer_eigenbasis_antiregular` |
| Definition 3.3 (referencing Eq. (1)) | `standardLaplacianBasisMatrix`, `standardLaplacianBasis` |
| Theorem 3.4 | `mulVec_standardLaplacianEigvec_thresholdSeqGraph`, `isThresholdGraph_iff_exists_standardLaplacianEigenbasis` |
| Corollary 3.5 | `bcsLaplacianEigenvalue_eq_cellEigenvalue`, `CompactCreativeSeq.cellEigenvalue_injective`, `laplacianSpectrumMultiset_compactCreativeSeq`, `count_laplacianSpectrumMultiset_toGraph` |
| Theorem 3.6 | `commute_lapMatrix_thresholdSeqGraph`, `finrank_thresholdLaplacianSpan`, `mul_mem_thresholdLaplacianSpan`, `thresholdLaplacianNonUnitalSubalgebra`, `finrank_thresholdLaplacianNonUnitalSubalgebra`, `commute_of_mem_thresholdLaplacianNonUnitalSubalgebra`, `thresholdLaplacianAlgebra`, `commute_of_mem_thresholdLaplacianAlgebra` (see `## Formalization Notes`) |
