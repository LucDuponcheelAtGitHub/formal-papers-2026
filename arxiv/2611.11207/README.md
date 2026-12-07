# On the König-Egerváry Theorem for $k$-Trees (`arXiv:2611.11207v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On the K\H{o}nig-Egerv\'{a}ry theorem for $k$-trees*
- **Author(s)**: Pingshan Li
- **Copyright**: Copyright © 2026 Pingshan Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2611.11207 (`arXiv:2611.11207v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Main Correspondence

| Compiled Source Item (`K-E-theorem_for_trees.tex`) | Lean 4 Declaration(s) (`namespace Papers.arxiv_2611_11207`) |
|:--- |:--- |
| Section 1: $k$-tree, $\nu_k(G)$, $\tau_k(G)$, $\nu_k \le \tau_k$, $\mathcal{J}_k$ | `IsKTreeSubgraph`, `genKMatchingNum`, `genKVertexCoverNum`, `genKMatchingNum_le_genKVertexCoverNum`, `InClassJ` |
| Section 1, Theorem 1.1 (L130–131) | `isAcyclic_inClassJ`, `isAcyclic_genKMatchingNum_eq`, `isTree_genKMatchingNum_eq` |
| Section 2: Cover characterization (L139) | `isGenKVertexCover_iff_forall_component_ncard_lt` |
| Section 2: $\mathrm{Tio}_k(H)$ and $\mathrm{Sub}_k(H)$ (L142–152) | `IsTio`, `IsSub`, `IsSub.isTio` |
| Section 2, Lemma 2.1 (L157–162) | `tio_genKMatchingNum_eq`, `tio_genKVertexCoverNum_eq` |
| Section 2, Lemma 2.2(i) (L197) | `cycle_length_dvd_of_inClassJ` |
| Section 2, Lemma 2.2(ii) (L198) | `isMinimumGenKVertexCover_cycleGraph_mul_iff` |
| Section 2, Lemma 2.2(iii) (L199) | `cycle_dist_dvd_of_inClassJ`, `cycle_iso_mod_eq_of_inClassJ` |
| Section 2, Theorem 2.3 (L237–239) | `whitney_earDecomposition_iff`, `whitney_earDecomposition_initial_cycle` |
| Section 3: Blocks, endblocks, $X_i$, $\mathcal{H}_k$, `(1)`, `(2)` (L243–265) | `IsTrivialBlock`, `IsNontrivialBlock`, `IsEndblock`, `attachmentSet`, `InClassH`, `small_condition_iff`, `small_region_iff` |
| Section 3, Main Theorem (Theorem 3.1): $\mathcal{J}_k = \mathcal{H}_k$ for $k \ge 3$ (L268–269) | `konig_egervary_k_tree`, `necessity_inClassH_of_inClassJ`, `sufficiency_inClassJ_of_inClassH` |

## Module Layout

- [Papers/arxiv-2611.11207.lean](Papers/arxiv_2611_11207/) — top-level umbrella module exporting all paper modules.
- [Defs.lean](Papers/arxiv_2611_11207/Defs.lean) — core definitions ($k$-trees, $\nu_k$, $\tau_k$, $\mathcal{J}_k$, $\mathrm{Tio}_k(H)$, $\mathrm{Sub}_k(H)$) and component additivity.
- [ForestAndTio.lean](Papers/arxiv_2611_11207/ForestAndTio.lean) — Theorem 1.1 (forests in $\mathcal{J}_k$) and Lemma 2.1 ($\mathrm{Tio}_k(H)$ reduction).
- [CycleAndEar.lean](Papers/arxiv_2611_11207/CycleAndEar.lean) — Lemma 2.2(i)–(iii) and Theorem 2.3 (Whitney ear decomposition).
- [StructureClass.lean](Papers/arxiv_2611_11207/StructureClass.lean) — blocks, cut-vertices, endblocks, attachment sets $X_i$, $\mathcal{H}_k$, `(1)`, `(2)`.
- [Necessity.lean](Papers/arxiv_2611_11207/Necessity.lean), [PathCycleIso.lean](Papers/arxiv_2611_11207/PathCycleIso.lean), [NecessitySubdivision.lean](Papers/arxiv_2611_11207/NecessitySubdivision.lean), [NecessityBranchSubdivision.lean](Papers/arxiv_2611_11207/NecessityBranchSubdivision.lean), [NecessityComplete.lean](Papers/arxiv_2611_11207/NecessityComplete.lean) — Claims 1–3, chordless cycles, degree-2 branch-path subdivision construction, and necessity $\mathcal{J}_k \subseteq \mathcal{H}_k$.
- [Hereditary.lean](Papers/arxiv_2611_11207/Hereditary.lean) — hereditary property of $\mathcal{H}_k$ under induced subgraphs.
- [BlockReductions.lean](Papers/arxiv_2611_11207/BlockReductions.lean) — tree characterization and inductive reductions for block cases (i), (ii), and (iii).
- [Sufficiency.lean](Papers/arxiv_2611_11207/Sufficiency.lean) — sufficiency $\mathcal{H}_k \subseteq \mathcal{J}_k$ and the main theorem `konig_egervary_k_tree`.
