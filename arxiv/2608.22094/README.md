# Almost Every Graph Is Reconstructible from Its Token Graphs

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Yuanming Luo**, *"Almost Every Graph Is Reconstructible from Its Token Graphs"* (`arXiv:2608.22094`, 2026). All definitions, lemmas, theorems, and probabilistic estimates in the compiled source `proofread_token_graphs.tex` are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Almost Every Graph Is Reconstructible from Its Token Graphs*
- **Author(s)**: Yuanming Luo
- **Copyright**: Copyright © 2026 Yuanming Luo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.22094 (`arXiv:2608.22094v2`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every result in `arXiv:2608.22094`—including the cited token-graph edge-count formula (Fabila-Monroy et al., 2012) and the automorphism group classification of finite Johnson graphs (Ramras–Donovan, 2011; Ganesan, 2018)—is proved from first principles under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external `megatheorem` axioms or conditional conjecture hypotheses.

## Module Structure

- `Papers/arxiv_2608_22094/Admissible.lean` (`Papers.arxiv_2608_22094.Admissible`):
  - `admissiblePair`, `admissibleEdgeSet`, `admissibleAugment`, `edgeSet_admissibleAugment`, `admissibleAugmentIso`, and `TokenGraphReconstructible`.
  - **Lemma 1**: `admissibleAugment_tokenGraph` proving $C(F_k(G)) = F_k(C(G))$.
- `Papers/arxiv_2608_22094/Reconstruction.lean` (`Papers.arxiv_2608_22094.Reconstruction`):
  - **Theorem 2**: `tokenGraphReconstructible_of_admissibleAugment_eq_top` proving that if $C(G) = K_n$, then $G$ satisfies the token graph reconstruction property.
  - Concrete finite witnesses `tokenGraphReconstructible_seven_minus_edge` ($K_7 - e$) and `admissibleAugment_six_minus_edge_ne_top` ($K_6 - e$).
- `Papers/arxiv_2608_22094/BinomialCommonNeighbors.lean` (`Papers.arxiv_2608_22094.BinomialCommonNeighbors`):
  - Equivalence `erdosRenyiMeasure_eq_binomialRandom` between `ProbabilityTheory.erdosRenyiMeasure` and Mathlib's `SimpleGraph.binomialRandom` (`G(V, p)`).
  - Exact $\mathrm{Bin}(|V| - 2, 1/4)$ distribution of common-neighbor counts for distinct vertices in $G(V, 1/2)$ (`hasLaw_commonNeighborCount_erdosRenyi`, `hasLaw_commonNeighborCount_binomialRandom`) and exact lower-tail formula $(3/4)^{n-2} \sum_{j=0}^4 \binom{n-2}{j} 3^{-j}$ (`erdosRenyiMeasure_half_real_commonNeighborCount_le_four`, `binomialRandom_half_real_commonNeighborCount_le_four`).
- `Papers/arxiv_2608_22094/Probabilistic.lean` (`Papers.arxiv_2608_22094.Probabilistic`):
  - Individual probability $1/4$ (`erdosRenyiMeasure_half_real_mem_commonNeighbors`) and mutual independence (`iIndepSet_mem_commonNeighbors_erdosRenyi`) of common-neighbor indicators for $w \notin \{u, v\}$.
  - Pair-tail bound `isBigO_commonNeighborCount_le_four_tail` ($O(n^4 (3/4)^n)$), union bound `erdosRenyiMeasure_half_real_admissibleAugment_ne_top_le`, asymptotic decay `isBigO_erdosRenyiMeasure_admissibleAugment_ne_top` ($O(n^6 (3/4)^n)$), and limit `tendsto_erdosRenyiMeasure_admissibleAugment_ne_top` ($\mathbb{P}(C(G_n) \neq K_n) \to 0$).
  - **Main Theorems**: `tendsto_erdosRenyiMeasure_admissibleAugment_eq_top`, `almostAll_admissibleAugment_eq_top`, `almostAll_tokenGraphReconstructible`, `tendsto_erdosRenyiMeasure_tokenGraphReconstructible`, and `tendsto_binomialRandom_tokenGraphReconstructible`.
- `Papers/arxiv_2608_22094.lean` (`Papers.arxiv_2608_22094`): top-level umbrella module re-exporting all modules above.

### Shared Background Modules

- `PaperLib.Combinatorics.SimpleGraph.TokenGraph`: $k$-token graphs `SimpleGraph.tokenGraph`, functoriality, complement symmetry, and the Fabila-Monroy et al. edge-count formula `SimpleGraph.card_edgeFinset_tokenGraph`.
- `PaperLib.Combinatorics.SimpleGraph.JohnsonAutomorphism`: star and co-star cliques and the Ramras–Donovan / Ganesan classification `SimpleGraph.johnsonGraph_aut_classification` of automorphisms of finite Johnson graphs.
- `PaperLib.Combinatorics.SimpleGraph.ClusteringCoefficient`, `PaperLib.Combinatorics.SimpleGraph.RandomGraph`, and `PaperLib.Combinatorics.SimpleGraph.LabeledAsymptotics`: `SimpleGraph.commonNeighborCount`, `ProbabilityTheory.erdosRenyiMeasure`, and `SimpleGraph.AlmostAll`.
