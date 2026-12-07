# Propagation Processes on (Hyper)graphs: Where Zero Forcing and Burning Meet (`arXiv:2602.13149v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Aida Abiad and Pax Mallee, *"Propagation processes on (hyper)graphs: where zero forcing and burning meet"* (`arXiv:2602.13149v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Source: Aida Abiad and Pax Mallee, *"Propagation processes on (hyper)graphs: where zero forcing and burning meet"*, `main.tex` (`arXiv:2602.13149v1`).

### 1. Uncolored-Neighbor Lemma (`\label{lemma:zfp-neighbor-uncolored}`, Section 2.1, lines 274–277)

- **Source statement**: For a graph $G$ of order $n \ge 2$ with minimum degree $\delta \ge 1$ and a minimum zero forcing set $B$ of $G$, *"for each $v \in V(G)$, there is at least one vertex $w \in V(G) \setminus B$ that is adjacent to $v$."*
- **Note**: The conclusion is stated for every vertex $v \in V(G)$, rather than every vertex $v \in B$ (as discussed in the paragraph immediately preceding the lemma on line 271 and proved in Amos, Caro, Davila, and Pepper, `\cite{k-forcing-upper}`). On $G = K_2$ (`completeGraph (Fin 2)`), all hypotheses hold ($n = 2 \ge 2$, $\delta(K_2) = 1 \ge 1$, $B = \{0\}$ is a minimum zero forcing set with $|B| = 1 = Z(K_2)$), yet the vertex $v = 1 \in V(K_2) \setminus B$ has only $0 \in B$ as a neighbor, so it has no neighbor in $V(K_2) \setminus B$.
- **Lean counterexample**: `Papers.arxiv_2602_13149.erratum_zfp_neighbor_uncolored_counterexample` in `Papers/arxiv_2602_13149/Preliminaries.lean` constructs `completeGraph (Fin 2)` with `B = {0}` and `v = 1`, verifying every hypothesis (`2 ≤ Fintype.card (Fin 2)`, `1 ≤ G.minDegree`, `G.IsZeroForcingSet B`, `B.ncard = G.zeroForcingNumber`) and giving a counterexample to `∃ w, w ∉ B ∧ G.Adj 1 w`.
- **Formalized statement**: Restricting `v` to `v ∈ B` restores validity (`Papers.arxiv_2602_13149.zfp_neighbor_uncolored_repaired` in `Papers/arxiv_2602_13149/Preliminaries.lean`, deduced from `SimpleGraph.exists_adj_notMem_of_minDegree_pos` in `PaperLib/Combinatorics/GrundyDomination/ZeroForcingComponents.lean`). Moreover, `2 ≤ Fintype.card V` follows automatically from `1 ≤ G.minDegree` (`Papers.arxiv_2602_13149.two_le_card_of_one_le_minDegree`).

## Source & Attribution

- **Title**: *Propagation processes on (hyper)graphs: where zero forcing and burning meet*
- **Author(s)**: Aida Abiad, Pax Mallee
- **Copyright**: Copyright © 2026 Aida Abiad, Pax Mallee (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.13149 (`arXiv:2602.13149v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

All definitions, lemmas, propositions, theorems, examples, and the final corollary of `main.tex` (`arXiv:2602.13149v1`) are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2602_13149`:

- **Section 2 statement discrepancy**: In `\label{lemma:zfp-neighbor-uncolored}`, the source text states the uncolored-neighbor property for every vertex `v ∈ V(G)` rather than every vertex `v ∈ B` in the minimum zero forcing set. A compiling counterexample on `completeGraph (Fin 2)` and the amended statement on `v ∈ B` are provided in `Papers/arxiv_2602_13149/Preliminaries.lean` and documented in `## Formalization Notes`.
- **Example 3.6 figure/text vertex labeling**: In `\label{example:more-than-one-hyperedge-equality}`, the text defines `h₁ = {v₂, v₃, v₄}` and `h₂ = {v₁, v₂, v₃, v₄}`, whereas the accompanying TikZ diagram depicts `h₁ = {v₁, v₂, v₃}` (isomorphic via swapping `v₁` and `v₄`). `exampleThreeSixHypergraph` follows the text specification.
- **Section 4 strong-product parameters**: In `burningNumber_strongProd_completeGraph_fin_eq`, the complete graph factor `completeGraph (Fin n)` carries the standard nonemptiness assumption `1 ≤ n`. For `\label{coro:burningnumbernotDS}`, `areCospectral_strongProd_completeGraph_ne_burningNumber` states the parametric lifting under the proof's redundant-last-source hypothesis, and `exists_infinite_cospectral_nonIso_ne_burningNumber` proves unconditionally that infinitely many pairwise non-isomorphic cospectral pairs with distinct burning numbers exist (`cospectralPairLeft ⊠ K_n` and `cospectralPairRight ⊠ K_n` for `1 ≤ n`).

## Module Structure

- `Papers/arxiv_2602_13149.lean`: Root export module importing all five paper modules (`arXiv:2602.13149v1`).
- `Papers/arxiv_2602_13149/Preliminaries.lean` (Section 2):
  - Connected-component additivity of the zero forcing number (`zeroForcingNumber_eq_sum_fin_components`).
  - Counterexample and amended version of the uncolored-neighbor lemma (`erratum_zfp_neighbor_uncolored_counterexample`, `two_le_card_of_one_le_minDegree`, `zfp_neighbor_uncolored_repaired`).
  - Redundant fire sources (`IsRedundantSource`, `isRedundantSource_last_iff_init_covers`), the 8-vertex burning witness (`figThreeGraph`, `burningNumber_figThreeGraph`, `isRoundBurningSeq_figThreeGraph_redundant`, `isRoundBurningSeq_figThreeGraph_nonredundant`), and Bonato's pairwise-distance characterization (`alternative_burning_characterization`, `connected_alternative_burning_characterization`).
  - `2`-uniform hypergraph burning and lazy burning reductions (`isUniform_two_nonSingletonBurnStep_eq`, `isUniform_two_burningNumber_eq_primalGraph_induce`, `isUniform_two_lazyBurningNumber_eq_sum_fin_components`), the 4-vertex hypergraph example (`figOneHypergraph`, `lazyBurningNumber_figOneHypergraph`), and `b_L(H) ≤ b(H)` (`hypergraph_lazyBurningNumber_le_burningNumber`).
- `Papers/arxiv_2602_13149/HypergraphLeviBound.lean` (Section 3):
  - Incidence graph characterization of lazy burning (`isLazyBurningSet_iff_isZeroForcingSet_leviGraph`) and the Bonato et al. bound `Z(IG(H)) ≤ b_L(H) + |E(H)|` (`zeroForcingNumber_leviGraph_le_lazyBurningNumber_add_size`).
  - Improved zero forcing sets on `figOneHypergraph.leviGraph` (`isZeroForcingSet_figOneHypergraph_leviGraph_pair`, `zeroForcingNumber_figOneHypergraph_leviGraph`, `isZeroForcingSet_figOneHypergraph_leviGraph_improved`).
- `Papers/arxiv_2602_13149/HypergraphBurningZeroForcing.lean` (Section 3):
  - Components containing non-singleton hyperedges (`nontrivialEdgeComponents`), component additivity of `Z(IG(H))` (`zeroForcingNumber_leviGraph_eq_sum_components`), and the sharp component-improved bound `Z(IG(H)) ≤ b_L(H) + |E(H)| - k` (`zeroForcingNumber_leviGraph_add_nontrivialEdgeComponents_le`, `zeroForcingNumber_leviGraph_le_improved`).
- `Papers/arxiv_2602_13149/HypergraphTightness.lean` (Section 3):
  - 7-vertex two-component tightness witness (`exampleThreeFourHypergraph`, `exampleThreeFour_eq_improved_bound`).
  - Single-full-edge component equality theorem and infinite pairwise non-isomorphic equality family (`eq_improved_bound_of_single_full_edge_components`, `exists_infinite_hypergraphs_eq_improved_bound`).
  - Single-component multi-edge tightness witness (`exampleThreeSixHypergraph`, `exampleThreeSix_eq_improved_bound`).
- `Papers/arxiv_2602_13149/CospectralBurning.lean` (Section 4):
  - Shifted Kronecker adjacency matrix identity (`adjMatrix_strongProd`), strong product spectrum (`spectrumMultiset_strongProd_eq`, `mem_spectrum_strongProd_iff`), and cospectrality preservation (`areCospectral_strongProd_left`).
  - Burning number preservation under `· ⊠ K_n` when an optimal round-by-round burning sequence ends in a redundant source (`isRoundBurningSeq_strongProd_top_of_redundant_last`, `burningNumber_strongProd_completeGraph_fin_eq`).
  - Redundancy behavior on `P_{m²}` and `K_n` (`not_isRedundantSource_last_pathGraph_sq`, `exists_isRoundBurningSeq_completeGraph_fin_redundant_last`).
  - Cospectral non-isomorphic 6-vertex pair with `b(G) = 2` and `b(H) = 3` (`cospectralPairLeft`, `cospectralPairRight`, `charpoly_cospectralPairLeft`, `charpoly_cospectralPairRight`, `areCospectral_cospectralPair`, `isEmpty_iso_cospectralPair`, `burningNumber_cospectralPairLeft`, `burningNumber_cospectralPairRight`), parametric lifting (`areCospectral_strongProd_completeGraph_ne_burningNumber`), and infinite family (`exists_infinite_cospectral_nonIso_ne_burningNumber`).

## Reusable Foundations

General mathematical infrastructure supporting this formalization resides in:

- `PaperLib/Combinatorics/GrundyDomination/ZeroForcingComponents.lean`: zero forcing restriction to adjacency-closed subsets, connected-component additivity (`SimpleGraph.zeroForcingNumber_eq_sum_connectedComponent`), and the uncolored-neighbor theorem (`SimpleGraph.exists_adj_notMem_of_minDegree_pos`).
- `PaperLib/Combinatorics/Hypergraph/Burning.lean`: hypergraph lazy burning, round-by-round burning, Levi lift equivalence, `b_L ≤ b`, component additivity, and `2`-uniform evaluation.
- `PaperLib/Combinatorics/SimpleGraph/BurningSequence.lean`: round-by-round graph burning sequences, Bonato's pairwise-distance characterization, and strong-product metric ball bounds.
- `PaperLib/Combinatorics/SpectralGraph/StrongProductSpectrum.lean`: shifted Kronecker adjacency factorization, Hermitian Kronecker characteristic polynomials, real strong product spectra, and cospectrality preservation.

## Building

```bash
lake build
```
