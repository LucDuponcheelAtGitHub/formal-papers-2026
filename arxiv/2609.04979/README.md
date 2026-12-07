# The Pons–Batle Identity for Counting Tree-Child Networks

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Hao Yu and Louxin Zhang, *A Short Combinatorial Proof of the Pons--Batle Identity for Counting Tree-Child Networks* (`arXiv:2609.04979v1`).

## Source & Attribution

- **Title**: *A Short Combinatorial Proof of the Pons--Batle Identity for Counting Tree-Child Networks*
- **Author(s)**: Hao Yu, Louxin Zhang
- **Copyright**: Copyright © 2026 Hao Yu, Louxin Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.04979 (`arXiv:2609.04979v1`); arXiv math.CO
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

A binary phylogenetic network $N$ on a finite set of taxa $L$ is *tree-child* if every non-leaf vertex has at least one non-reticulation child (equivalently, every non-root vertex has a path of tree nodes to a leaf). Let $a_{n,k}$ denote the number of isomorphism classes of tree-child networks with $k$ reticulations on $n$ taxa. Pons and Batle (2021) conjectured, and Yu and Zhang (2026) gave a short purely combinatorial proof of, the recurrence:

$$
  a_{n,k} = (n - k + 1)\,a_{n,k-1} + \frac{n(2n + k - 3)}{n - k}\,a_{n-1,k}
  \qquad (n \ge 2,\; 0 \le k < n).
$$

The proof classifies leaves into *child leaves* (children of reticulations), *side leaves* (siblings of reticulations), *non-free leaves* (the union of child and side leaves, counted globally by $H(n,k)$), and *free leaves* (counted globally by $\Gamma(n,k)$), establishes an equivalent identity $H(n,k) = \Phi(n,k) := k\,a_{n,k} + (n-k)(n-k+1)\,a_{n,k-1}$, and shows by strong induction on $n$ that $H(n,k)$ and $\Phi(n,k)$ satisfy the same two-component forcing recurrence arising from the root-split decomposition.

## Formalization Notes

None.

## Module Structure

All declarations live in `namespace Papers.arxiv_2609_04979`, built on `PaperLib.Combinatorics.Digraph.{Basic,Acyclic}` and `Mathlib`:

| Module | Contents |
| :--- | :--- |
| [Papers/arxiv_2609_04979.lean](Papers/arxiv_2609_04979/) | Public umbrella module re-exporting all submodules |
| [Network.lean](Papers/arxiv_2609_04979/Network.lean) | Binary phylogenetic networks, tree-child property, free nodes/edges, vertex and edge counting (`Proposition prop21`) |
| [NetworkIso.lean](Papers/arxiv_2609_04979/NetworkIso.lean) | Label-preserving network isomorphisms, transport, relabeling, quotient `TCNetwork`, and `tcCount` ($a_{n,k}$) |
| [Suppression.lean](Papers/arxiv_2609_04979/Suppression.lean) | Degree-2 vertex suppression (`suppressDigraph`, `suppressNetwork`) and degree/tree-child preservation |
| [KernelCombinatorics.lean](Papers/arxiv_2609_04979/KernelCombinatorics.lean) | Combinatorial kernels $K_0, \dots, K_4$ (`Definition def:fourkernels`), kernel identities (`Lemma lem:kernelid`), `BucketPartition`, `SeqInsertionChoice`, and `TargetChoice` |
| [RootSplit.lean](Papers/arxiv_2609_04979/RootSplit.lean) | Root split $(e_1, e_2)$ (`Definition` in §2), legal partition $(V_{src}, V_{tgt})$ (`Lemma lem:legal`), suppressed component networks `srcNetwork`, `tgtNetwork`, and functoriality under isomorphism |
| [LeafCounting.lean](Papers/arxiv_2609_04979/LeafCounting.lean) | Child/side/non-free/free leaves (`IsChildLeaf`, `IsSideLeaf`, `IsFreeLeaf`), counts $H(n,k)$ and $\Gamma(n,k)$, marked tree-edge bijection (`Lemma lem12` / `eqn55`), and equivalence of `PonsBatleIdentity` with `CountHIdentity` (`Theorem thm:52` / `eqn66`) |
| [EdgeInsertionChoices.lean](Papers/arxiv_2609_04979/EdgeInsertionChoices.lean) | Combinatorial parameterization of cross-edge bucket partitions and target edge choices (`Definition def:kernel`) |
| [EdgeInsertionDigraph.lean](Papers/arxiv_2609_04979/EdgeInsertionDigraph.lean) | Underlying digraph `mergeInsertDigraph` of cross-edge insertion and acyclicity |
| [EdgeInsertionNet.lean](Papers/arxiv_2609_04979/EdgeInsertionNet.lean) | Reconstructed network `mergeInsertNet`, degree calculations, tree-child preservation, and reticulation count |
| [EdgeInsertionSplit.lean](Papers/arxiv_2609_04979/EdgeInsertionSplit.lean) | Induced root split `mergeRootSplit` and recovery of the component networks (`Lemma lem:trace` forward direction) |
| [EdgeInsertion.lean](Papers/arxiv_2609_04979/EdgeInsertion.lean) | Isomorphism invariance and injectivity/surjectivity of cross-edge insertion (`Lemma lem:trace`) |
| [RootSplitRecord.lean](Papers/arxiv_2609_04979/RootSplitRecord.lean) | Isomorphism classes of root-split networks `RootSplitTC` and weighted fiber sum |
| [RootSplitInverse.lean](Papers/arxiv_2609_04979/RootSplitInverse.lean) | Inverse reconstruction from a root split to cross-edge insertion (`Lemma lem:trace` inverse) |
| [RootSplitRecurrence.lean](Papers/arxiv_2609_04979/RootSplitRecurrence.lean) | Bijection `rootSplitBundleEquiv` and root-split recurrence for $a_{n,k}$ (`Proposition prop:split` / `eq:formB`) |
| [NonFreeLeafInsertion.lean](Papers/arxiv_2609_04979/NonFreeLeafInsertion.lean) | Leaf freeness under cross-edge insertion, weighted bucket/target sums, and relabeling invariance |
| [NonFreeForcing.lean](Papers/arxiv_2609_04979/NonFreeForcing.lean) | Forcing recurrence for $H(n,k)$ (`Proposition prop:forcing` / `eq:forcing`) |
| [CandidateRecurrence.lean](Papers/arxiv_2609_04979/CandidateRecurrence.lean) | Candidate quantities $D(n,k), U(n,k), \Phi(n,k)$ (`Definition def:cand`) and recurrences (`Lemma lem:twomark` / `eq:twomark`, `Proposition prop:candidate` / `eq:candrec`) |
| [PonsBatle.lean](Papers/arxiv_2609_04979/PonsBatle.lean) | Main proof $H(n,k) = \Phi(n,k)$ and the Pons–Batle recurrence in $\mathbb{N}$ and $\mathbb{Q}$ (`Theorem` in §6, `eqn66`, `conjecture`) plus non-vacuity witness |

## Paper-to-Lean Correspondence

| Paper Item | Location (`PB_Proof.tex`) | Lean Declaration (`Papers.arxiv_2609_04979.*`) |
| :--- | :--- | :--- |
| Main identity `conjecture` | `PB_Proof.tex:50` | `PonsBatleIdentity`, `PonsBatleIdentityRat`, `ponsBatle_recurrence_nat`, `ponsBatle_recurrence_rat` |
| Proposition `prop21` | `PB_Proof.tex:110-120` | `card_treeNodes`, `card_nonFreeTreeNodes`, `card_freeTreeNodes`, `card_freeNodes`, `card_treeEdges`, `card_vertices_eq` |
| Definition (Root split) | `PB_Proof.tex:173-204` | `RootSplit`, `RootSplit.isCaseT`, `RootSplit.isCaseR` |
| Lemma `lem:legal` | `PB_Proof.tex:206-213` | `RootSplit.srcNetwork`, `RootSplit.tgtNetwork`, `RootSplit.srcNetwork_isTreeChild`, `RootSplit.tgtNetwork_isTreeChild`, `RootSplit.crossCount_le_sub_of_isCaseT`, `RootSplit.crossCount_le_sub_of_isCaseR` |
| Definition `def:kernel` | `PB_Proof.tex:302-313` | `kernelK0`, `BucketPartition`, `TargetChoice` |
| Lemma `lem:trace` | `PB_Proof.tex:317-352` | `mergeInsertNet`, `mergeInsertNet_isTreeChild`, `mergeInsertNet_eq_of_toTCNetwork_eq`, `rootSplitBundleEquiv` |
| Proposition `prop:split` (`eq:formB`) | `PB_Proof.tex:423-428` | `rootSplit_recurrence` |
| Lemma `lem12` (`eqn55`) | `PB_Proof.tex:493-499` | `freeLeafEquivMarkedTreeEdge`, `countGamma_eq` |
| Theorem `thm:52` (`eqn66`) | `PB_Proof.tex:512-518` | `CountHIdentity`, `ponsBatleIdentity_iff_countHIdentity_of_le`, `forall_ponsBatleIdentity_iff_forall_countHIdentity` |
| Definition `def:fourkernels` | `PB_Proof.tex:543-554` | `kernelK1`, `kernelK2`, `kernelK3`, `kernelK4` |
| Lemma `lem:kernelid` | `PB_Proof.tex:558-560` | `kernelK0_eq_K1_add_K3`, `kernelK0_eq_K2_add_K4`, `mul_kernelK0_eq_mul_K4` |
| Proposition `prop:forcing` (`eq:forcing`) | `PB_Proof.tex:576-583` | `nonFreeLeafCount_recurrence` |
| Definition `def:cand` | `PB_Proof.tex:663-671` | `candD`, `candU`, `candPhi` |
| Lemma `lem:twomark` (`eq:twomark`) | `PB_Proof.tex:677-683` | `candD_recurrence` |
| Proposition `prop:candidate` (`eq:candrec`) | `PB_Proof.tex:793-800` | `candPhi_recurrence` |
| Theorem (Main Theorem, §6) | `PB_Proof.tex:869-872` | `countH_eq_candPhi`, `countHIdentity_holds`, `ponsBatleIdentity_holds`, `ponsBatleIdentityRat_holds`, `ponsBatle_nonvacuous` |
