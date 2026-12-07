# Large Complete Minors from a Cheeger Condition (`arXiv:2609.15414v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Large Complete Minors from a Cheeger Condition*
- **Author(s)**: Chengli Li, Leyou Xu, Bo Zhou
- **Copyright**: Copyright © 2026 Chengli Li, Leyou Xu, Bo Zhou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.15414 (`arXiv:2609.15414v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, lemmas, claims, theorems, corollaries, and open-problem resolutions in `arXiv:2609.15414v1` (`large-complete-minors.tex`) inside `namespace Papers.arxiv_2609_15414`.

- **Foundational carriers**: Finite simple graphs `SimpleGraph V`, induced subgraphs `SimpleGraph.induce`, graph minors `SimpleGraph.IsMinor` and Hadwiger numbers `SimpleGraph.hadwigerNumber`, edge-isoperimetric constants `SimpleGraph.edgeIsoperimetric` and `SimpleGraph.restrictedEdgeIsoperimetric`, cut-edge counts `SimpleGraph.cutEdgeCount` and `SimpleGraph.edgeCutCount`, vertex boundaries `SimpleGraph.vertexBoundaryFinset`, stationary lazy random walks `SimpleGraph.lazyWalkLaw` (via `TauCeti.Probability.markovChainLaw`), and real adjacency eigenvalues `SimpleGraph.adjEigenvalues`.
- **Axiom profile**: All proofs of the paper's results—including the stationary lazy random walk avoidance bound (Lemma 2.2), the partial connected hitting-set corollary (Corollary 2.3), remainder subgraph extraction (Lemma 3.1), large-neighborhood connected branches (Lemmas 3.2 and 3.3), scale hitting sets (Lemma 3.4), the scale recursive partition (Equation (3)) and minor lemma (Lemma 4.1), the main Cheeger minor theorem (Theorem 1.4), the spectral corollary (Corollary 1.5), Theorem 1.1, and the affirmative answer to Krivelevich and Nenadov's question (Question 1.3)—together with the cited results imported from `PaperLib.Combinatorics.SpectralGraph.{RestrictedCheeger,LazyWalkAvoidance,ConnectedHitting}` and `PaperLib.Combinatorics.GraphMinor.ExpanderCompleteMinor` (Theorem 2.4 of Kostochka–Thomason, Lemma 2.1 of Krivelevich–Nenadov, and Theorem 1.2 of Krivelevich–Nenadov), are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Section-to-Module Map

| Source Section / Item | Lean Module | Main Declarations (`Papers.arxiv_2609_15414.*`) |
|:--- |:--- |:--- |
| Section 2 (Lemmas 2.1–2.2, Corollary 2.3, Theorem 2.4) & Section 1 (Theorem 1.2) | [`Preliminaries.lean`](Papers/arxiv_2609_15414/Preliminaries.lean) | `kn_connected_hitting`, `stationary_lazy_walk_avoid_le`, `stationary_lazy_walk_avoid_law_le`, `partial_connected_hitting`, `kostochka_thomason`, `kn_sqrt_minor` |
| Section 3 (Lemmas 3.1–3.3) | [`ConnectedBranches.lean`](Papers/arxiv_2609_15414/ConnectedBranches.lean) | `remainder_subgraph`, `connected_subset_large_vertexBoundaryFinset`, `exists_stable_connected_branches` |
| Section 3 (Lemma 3.4) | [`ScaleHitting.lean`](Papers/arxiv_2609_15414/ScaleHitting.lean) | `exists_connected_hitting_at_scale` |
| Section 4 (Lemma 4.1, Equation (3)) | [`ScaleMinor.lean`](Papers/arxiv_2609_15414/ScaleMinor.lean) | `prefixUnion`, `scale_recursive_partition`, `minor_at_scale` |
| Sections 1 & 4 (Theorem 1.1, Question 1.3, Theorem 1.4, Corollary 1.5) | [`MainTheorem.lean`](Papers/arxiv_2609_15414/MainTheorem.lean) | `large_complete_minor_of_cheeger`, `spectral_complete_minor`, `krivelevichNenadov_strong_cheeger_minor`, `krivelevichNenadov_question`, `krivelevichNenadov_question_affirmative`, `cheeger_minor_witness_completeBipartiteGraph`, `spectral_minor_witness_completeBipartiteGraph` |
