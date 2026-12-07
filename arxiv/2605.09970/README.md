# A Fast Hierarchical Splitting Approach for Non-Adaptive Learning of Random Hypergraphs

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A Fast Hierarchical Splitting Approach for Non-Adaptive Learning of Random Hypergraphs*
- **Author(s)**: Huy Pham, Hoang Ta
- **Copyright**: Copyright © 2026 Huy Pham, Hoang Ta (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.09970 (`arXiv:2605.09970v2`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This Lean 4 formalization covers Huy Pham and Hoang Ta, *"A Fast Hierarchical Splitting Approach for Non-Adaptive Learning of Random Hypergraphs"* (`arXiv:2605.09970v2`), studying non-adaptive exact recovery of Erdős–Rényi $3$-uniform random hypergraphs $H \sim \mathrm{ER}(n, q)$ with edge probability $q = \Theta(n^{-3(1-\theta)})$ ($\theta \in (0, 1)$) and expected edge count $\bar{m} = q \binom{n}{3} = \Theta(n^{3\theta})$ under hyperedge-detecting group queries.

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms:

- **Algorithms & Main Theorem (Theorem 1)**: Formalizes the hierarchical ternary-splitting test design (`Algorithm 1`), the deterministic coarse-to-fine decoder (`Algorithm 2`), and the exact-recovery and complexity bounds (`theorem_main_pow_three` on $n = 3^L$, and `theorem_main` for arbitrary $n \in \mathbb{N}$ via dummy-vertex padding to $3^{\lceil \log_3 n \rceil}$). Specifically, for $C_1 \ge 155$, $C_2 = C_1^3$, and $C' > 4$:
  - the total number of queries is $\mathcal{O}(\bar{m} \log n)$;
  - with joint $(H, D)$ probability $1 - o(1)$ as $n \to \infty$, the decoder outputs $\widehat{H} = H$ using $\mathcal{O}(\bar{m}^{5/3} \log n)$ candidate-triple checks when $\theta > 2/3$, and $\mathcal{O}(\bar{m}^{5/3} \log^2 \bar{m} \log n)$ candidate-triple checks when $\theta \le 2/3$.
- **Supporting Lemmas (`Lemmas 1–5`)**: Formalizes the ternary block hierarchy and Definition 1 typical hypergraphs (`LevelHypergraph`), the finite-sample concentration and asymptotic typicality proof of Lemma 1 (`TypicalEnvelopes`, `TypicalSetProb`, `TypicalAsymptotics`), deterministic absence of false negatives in Lemma 2 (`HierarchicalSplitting`), single-round collision and four-event false-positive fiber bounds (`SingleRoundFiber`), conditional expectation and variance bounds in Lemmas 3 and 4 (`LevelAnalysis`), and the simultaneous candidate-set bound $|\mathcal{PD}^{(\ell)}| \le 168 E_{\max}$ in Lemma 5 (`CandidateSetSize`).
- **Discussion (`Section 4`)**: Formalizes the binomial lower bound $\binom{k^2}{k} \ge k^k$ (`k_pow_k_le_choose_sq`) from Section 4.1 explaining the exponential-in-$k$ blow-up of naive $k$-uniform child refinement. Informal narrative discussions in Section 4.1 (sketching general $k$-uniform parameter scaling) and Section 4.2 (discussing potential acceleration under an unconstructed family of $\varepsilon$-almost $3$-wise independent permutations) are not formalized as standalone theorems beyond `k_pow_k_le_choose_sq`.

## Module & Source Correspondence

| Source Reference (`arXiv:2605.09970v2`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2.2 (Level Hypergraphs), Section 2.3 (Typical Hypergraphs, Definition 1) | `Papers.arxiv_2605_09970.LevelHypergraph` | `blockOf`, `blockSet`, `IsDefectiveBlock`, `IsDefectivePair`, `IsDefectiveTriple`, `levelHypergraph`, `nu1`, `nu2`, `deg11`, `deg12`, `deg21`, `card_levelHypergraph_edges_le`, `minLevel`, `eMax`, `IsTypical`, `IsUpperTypical` |
| Section 2 (Problem Setup), Section 3.1 (Testing Procedure, Algorithm 1), Section 3.2 (Decoding Procedure, Algorithm 2), Lemma 2 (No False Negatives) | `Papers.arxiv_2605_09970.HierarchicalSplitting` | `queryOutcome`, `numBuckets`, `numRounds`, `finalMacroRounds`, `RoundDesign`, `LevelDesign`, `FullDesign`, `totalTestCount`, `refineTriple`, `pdSet`, `decodeHypergraph`, `decodingOps`, `lemma_no_false_negatives_level`, `lemma_no_false_negatives` |
| Appendix C (Analysis of level hypergraph), single-round collision and false-positive decomposition | `Papers.arxiv_2605_09970.SingleRoundFiber` | `roundUnifMeasure`, `levelUnifMeasure`, `unidentifiedTripleIndicator`, `prob_notElimLevelSet`, `prob_notElimLevelSet_inter`, `prob_sameBucketSet_inter_le`, `prob_fpRoundSet_le` |
| Section 3.3, Lemma 3 (Expectation bound), Lemma 4 (Variance bound), Appendix C | `Papers.arxiv_2605_09970.LevelAnalysis` | `prob_notElimLevelSet_le_inv_336`, `lemma_expectation_unidentified_le`, `covariance_unidentified_off_diag_le`, `lemma_variance_unidentified_le` |
| Appendix B (Proof of Lemma 1: Typical Set Probability), edge-monotone counting variables | `Papers.arxiv_2605_09970.TypicalEnvelopes` | `nu2Upper`, `deg11Upper`, `deg12Upper`, `deg21Upper`, `levelEdgeUpper`, `IsStrongUpperTypical` |
| Appendix B (Proof of Lemma 1: Typical Set Probability), finite-sample Chernoff and union bounds | `Papers.arxiv_2605_09970.TypicalSetProb` | `expectedEdges`, `prob_not_card_edges_bounds`, `prob_not_nu1_bound`, `prob_not_nu2Upper_bound`, `prob_not_deg11Upper_bound`, `prob_not_deg12Upper_bound`, `prob_not_deg21Upper_bound`, `prob_not_levelEdgeUpper_bound`, `prob_not_isStrongUpperTypical_le` |
| Section 2.1 (dummy-vertex padding), Section 2.3, Lemma 1 (Typicality), Appendix B | `Papers.arxiv_2605_09970.TypicalAsymptotics` | `canonicalEps`, `lemma_typical_pow_three`, `padLevel`, `padEmbed`, `expectedEdges_padLevel_bounds`, `lemma_padded_upperTypical` |
| Section 3.3, Lemma 5 (Candidate set size bound) | `Papers.arxiv_2605_09970.CandidateSetSize` | `fullUnifMeasure`, `chebyshev_finset_prob_le`, `pdSet_indep_snd`, `card_initPD_le_168_eMax`, `goodPDSet`, `lemma_bounds_size_PD_prob`, `lemma_bounds_size_PD` |
| Section 2.1, Section 3.3, Theorem 1 (Main theorem), Section 4.1 | `Papers.arxiv_2605_09970.MainTheorem` | `successSet`, `prob_not_successSet_le`, `fixed_hypergraph_recovery_prob`, `decodeHypergraphPadded`, `decodingOpsPadded`, `theorem_main_pow_three`, `theorem_main`, `k_pow_k_le_choose_sq` |
