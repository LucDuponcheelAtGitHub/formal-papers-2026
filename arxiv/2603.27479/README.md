# Thick Difference Sets of Haar Null Compact Sets in Locally Compact Groups

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Chuck Akemann**, *"Thick Difference Sets of Haar Null Compact Sets in Locally Compact Groups"*, `arXiv:2603.27479v1`.

## Source & Attribution

- **Title**: Thick Difference Sets of Haar Null Compact Sets in Locally Compact Groups
- **Author**: Chuck Akemann (Department of Mathematics, University of California, Santa Barbara)
- **Copyright**: Copyright © 2026 Chuck Akemann, retained under the Creative Commons Attribution 4.0 International license.
- **Source**: https://arxiv.org/abs/2603.27479 (`arXiv:2603.27479v1`, submitted 2026-03-29; `G_G_final.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — canonical URL: https://creativecommons.org/licenses/by/4.0/ ; legal code: https://creativecommons.org/licenses/by/4.0/legalcode
- **Disclaimer of Warranties**: The original work is provided "as-is" without warranties or representations of any kind, as set forth in Section 5 of the CC BY 4.0 legal code (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv-2603.27479/` (together with `Papers/arxiv-2603.27479.lean`, and `README.md`) constitute an AI-generated formalization adapted from `arXiv:2603.27479v1`, translating the mathematical definitions, lemmas, theorems, and proofs into machine-checked Lean 4. No endorsement by, or affiliation with, the original author is implied.

## Mathematical Scope

Every theorem and lemma in `G_G_final.tex` is formalized on standard locally compact Hausdorff Borel topological groups (`[Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]`) and arbitrary left Haar measures (`[m.IsHaarMeasure]`), without imposing regularity or second-countability assumptions:

- **Main Theorem (`\label{thm:main}`)**: For every non-discrete locally compact Hausdorff group $G$ with Haar measure $m$ and every open neighborhood $O$ of $1 \in G$, there exists a compact set $K \subseteq O$ such that $m(K) = 0$ and $K K^{-1} \in \mathcal{N}(1)$ (`MeasureTheory.exists_compact_subset_open_haar_eq_zero_mul_inv_mem_nhds_one`, plus the filter neighborhood version `MeasureTheory.exists_compact_subset_haar_eq_zero_mul_inv_mem_nhds_one` and the necessary-and-sufficient characterization `MeasureTheory.exists_compact_haar_eq_zero_mul_inv_mem_nhds_one_iff_not_discreteTopology`).

## Section-to-Module Mapping

| Source section (`G_G_final.tex`) | Module | Key Lean declarations |
|:--- |:--- |:--- |
| Section 2, Lemma `[Pullback of null sets]` (lines 56–69) | `Papers/arxiv-2603.27479/PullbackNull.lean` | `MeasureTheory.isCompact_and_haar_preimage_eq_zero_of_isCompact_ker`, `MeasureTheory.haar_preimage_eq_zero_of_isCompact_ker`, `TopologicalGroup.isCompact_preimage_of_isCompact_ker`, `TopologicalGroup.exists_open_nhds_one_quotient_preimage_subset`, `MeasureTheory.isHaarMeasure_comap_openSubgroup` |
| Section 3, Lemma (Lie case, lines 73–116) | `Papers/arxiv-2603.27479/LieCase.lean` | `MeasureTheory.cantorSet_sub_self`, `LieGroup.exists_compact_subset_haar_eq_zero_mul_inv_mem_nhds_one`, `TopologicalGroup.HasSmoothRealLieStructure.exists_compact_subset_haar_eq_zero_mul_inv_mem_nhds_one`, `TopologicalGroup.IsFiniteDimRealLieGroup.exists_compact_subset_haar_eq_zero_mul_inv_mem_nhds_one` |
| Section 4, Lemma `[Finite difference bases]` & Lemma (Profinite case, lines 120–228) | `Papers/arxiv-2603.27479/ProfiniteCase.lean` (with `PaperLib/GroupTheory/DifferenceBasis/`) | `Group.exists_mul_inv_eq_univ_natCard_le`, `Group.exists_finset_mul_inv_eq_univ_card_le`, `TopologicalGroup.exists_openNormalSubgroup_le_and_relIndex_ge`, `TopologicalGroup.exists_compact_subset_haar_eq_zero_mul_inv_mem_nhds_one_of_profinite` |
| Section 2, Theorem (`\label{thm:main}`, lines 46–54) & Section 5, Proof of the main theorem (lines 230–257) | `Papers/arxiv-2603.27479/MainTheorem.lean` | `TopologicalGroup.totallyDisconnectedSpace_or_exists_isLieQuotientKernel_not_discrete`, `MeasureTheory.exists_compact_subset_open_haar_eq_zero_mul_inv_mem_nhds_one`, `MeasureTheory.exists_compact_subset_haar_eq_zero_mul_inv_mem_nhds_one`, `MeasureTheory.exists_compact_haar_eq_zero_mul_inv_mem_nhds_one_iff_not_discreteTopology` |
| Umbrella export | `Papers/arxiv-2603.27479.lean` | Re-exports all four paper modules |

## Verification Commands

```bash
lake build --no-ansi -q PaperLib.GroupTheory.DifferenceBasis 'Papers.«arxiv-2603.27479»'
lake exe runLinter --no-build PaperLib.GroupTheory.DifferenceBasis 'Papers.«arxiv-2603.27479»'
lake exe axioms --module PaperLib.GroupTheory.DifferenceBasis
lake exe axioms --module 'Papers.«arxiv-2603.27479»'
```
