# Antimagicness of Join Graphs (`arXiv:2609.35245v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Grégoire Beaudoire, Cédric Bentz, and Christophe Picouleau,
*Antimagicness of join graphs* (`arXiv:2609.35245v1`).

## Source & Attribution

- **Title**: *Antimagicness of join graphs*
- **Authors**: Grégoire Beaudoire, Cédric Bentz, and Christophe Picouleau (Conservatoire National
  des Arts et Métiers, CEDRIC laboratory, Paris, France)
- **Copyright / Public-Domain Dedication**: Dedicated to the public domain by the authors under the
  Creative Commons CC0 1.0 Universal Public Domain Dedication (`SOURCE_LICENSE.txt`, 2026-09-28; no
  separate copyright notice is supplied in `cograph-4.tex`).
- **Source**: https://arxiv.org/abs/2609.35245 (`arXiv:2609.35245v1`, `arXiv math.CO`, 2026-09-28;
  compiled source `cograph-4.tex`)
- **Source Paper License**: Creative Commons CC0 1.0 Universal Public Domain Dedication (`CC0 1.0`),
  https://creativecommons.org/publicdomain/zero/1.0/ (legal code:
  https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: The source work is provided on an "as-is" basis, without warranties
  or conditions of any kind, as set out in Section 4(b) of the CC0 1.0 Universal legal code
  (https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv-2609.35245.lean` and
  `Papers/arxiv-2609.35245/*.lean`) together with `README.md` constitute an
  AI-generated formalization adapted from the source preprint, translating its mathematical
  definitions, statements, and proofs into Lean 4. No endorsement by or affiliation with the
  original authors or their institution is implied.

## Mathematical Scope

All definitions, intermediate inequalities, main theorems, corollaries, and formalizable concluding
remarks in the compiled preprint (`cograph-4.tex`) are formalized in
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero
imported `megatheorem` axioms:

- **Antimagic edge labelings & the Hartsfield–Ringel conjecture**: Bijective edge labelings
  $f : E(G) \to \{1, \dots, |E(G)|\}$ (`SimpleGraph.IsBijectiveEdgeLabeling`), induced vertex sums
  $\sigma(u)$ (`SimpleGraph.inducedWeight`), antimagic labelings and antimagic graphs
  (`SimpleGraph.IsAntimagicLabeling`, `SimpleGraph.IsAntimagic`), non-antimagicness of $K_2$
  (`SimpleGraph.not_isAntimagic_completeGraph_fin_two`), and Conjecture 1.1 of Hartsfield and
  Ringel (1990) stated as the `Prop` predicate `SimpleGraph.AntimagicConjecture`.
- **Join graphs, cographs, cotrees & binarization (Section 1)**: Characterization of join graphs
  $G = G_1 \otimes G_2$ (`Papers.arxiv_2609_35245.IsJoinGraph`) via nontrivial complete bipartitions
  and disconnected complements (`Papers.arxiv_2609_35245.isJoinGraph_iff_not_connected_compl`);
  multi-way cograph decomposition trees and alternating cotrees
  (`Papers.arxiv_2609_35245.CotreeDecomp`, `Papers.arxiv_2609_35245.CotreeDecomp.IsBranching`,
  `Papers.arxiv_2609_35245.CotreeDecomp.IsAlternating`, Properties 1–4), Diner et al. cotree
  binarization (`Papers.arxiv_2609_35245.CotreeDecomp.binarize`,
  `Papers.arxiv_2609_35245.CotreeDecomp.binarizeIso`), and exact equivalences with finite nonempty
  $P_4$-free graphs (`Papers.arxiv_2609_35245.isCograph_iff_exists_isAlternating_cotreeDecomp`,
  `Papers.arxiv_2609_35245.isCograph_iff_exists_isBinary_cotreeDecomp`); decomposition of connected
  cographs as joins of cographs
  (`Papers.arxiv_2609_35245.IsCograph.exists_isCograph_join_iso_of_connected`,
  `Papers.arxiv_2609_35245.IsCograph.isJoinGraph_of_connected`); and canonical join families
  including wheel graphs $W_k = C_k \otimes K_1$ (`Papers.arxiv_2609_35245.joinWheelGraph`) with
  the exact cograph threshold at $k = 5$
  (`Papers.arxiv_2609_35245.isCograph_joinWheelGraph_of_le_four`,
  `Papers.arxiv_2609_35245.not_isCograph_joinWheelGraph`).
- **Two-stage labeling & iterative conflict swaps (Section 2, Theorem 2.1)**: Stage-1 vertex-weight
  sorting (`Papers.arxiv_2609_35245.exists_sorted_fin_join_iso`), Stage-2 cross-edge labeling
  (`Papers.arxiv_2609_35245.twoStageLabeling`), consecutive weight-gap inequalities
  $\sigma(v_{i+1}) - \sigma(v_i) \ge n_2^2 \ge 9$ (Equation 2.1,
  `Papers.arxiv_2609_35245.inducedWeight_twoStageLabeling_inl_sub_ge_sq`) and
  $\sigma(w_{j+1}) - \sigma(w_j) \ge n_1 \ge 3$ (Equation 2.2,
  `Papers.arxiv_2609_35245.inducedWeight_twoStageLabeling_inr_sub_ge_card`), small-part join cases
  ($n_1 \le 2$ or $n_2 \le 2$), the iterative label-swap loop and terminal $w_{n_2}$ resolution for
  $n_1, n_2 \ge 3$ (`Papers.arxiv_2609_35245.isAntimagic_join_fin_of_three_le`), and Theorem 2.1
  proving that every finite join graph with $|V| \ge 3$ is antimagic
  (`Papers.arxiv_2609_35245.IsJoinGraph.isAntimagic`).
- **Join-family corollaries & concluding results (Corollary 2.2 & Section 3)**: Antimagicness on
  $|V| \ge 3$ for complete graphs $K_n$ (`Papers.arxiv_2609_35245.isAntimagic_completeGraph`),
  complete bipartite graphs $K_{n, m}$
  (`Papers.arxiv_2609_35245.isAntimagic_completeBipartiteGraph`), complete multipartite graphs
  $K_{n_1, \dots, n_k}$ (`Papers.arxiv_2609_35245.isAntimagic_completeMultipartiteGraph`), wheel
  graphs $W_k$ ($k \ge 2$, `Papers.arxiv_2609_35245.isAntimagic_joinWheelGraph`), connected
  cographs (`Papers.arxiv_2609_35245.IsCograph.isAntimagic_of_connected`), graphs with disconnected
  complement (`Papers.arxiv_2609_35245.isAntimagic_of_not_connected_compl`), complements of
  disconnected graphs (`Papers.arxiv_2609_35245.isAntimagic_compl_of_not_connected`), the combined
  disjunction `Papers.arxiv_2609_35245.isAntimagic_of_join_family`, join graphs not isomorphic to
  $K_2$ (`Papers.arxiv_2609_35245.IsJoinGraph.isAntimagic_of_isEmpty_iso_completeGraph_fin_two`),
  and disjoint unions of cliques $K_{i_1} \oplus \dots \oplus K_{i_p}$ with
  $3 \le i_1 \le \dots \le i_p$ (`SimpleGraph.isAntimagic_sigmaSum_completeGraph`).

## Section-to-Module Mapping

| Source section (`cograph-4.tex`) | Module | Key declarations |
|:--- |:--- |:--- |
| Section 1 (lines 90–100, Conjecture 1.1) | `PaperLib/Combinatorics/SimpleGraph/Antimagic.lean` | `SimpleGraph.AntimagicConjecture`, `SimpleGraph.not_isAntimagic_completeGraph_fin_two`, `SimpleGraph.EdgeLabeling.swap` |
| Section 1 (lines 107–142, join graphs, cotrees & binarization) | `Papers/arxiv_2609_35245/JoinGraph.lean` | `Papers.arxiv_2609_35245.IsJoinGraph`, `Papers.arxiv_2609_35245.CotreeDecomp`, `Papers.arxiv_2609_35245.CotreeDecomp.binarizeIso`, `Papers.arxiv_2609_35245.isCograph_iff_exists_isAlternating_cotreeDecomp`, `Papers.arxiv_2609_35245.IsCograph.isJoinGraph_of_connected`, `Papers.arxiv_2609_35245.joinWheelGraph` |
| Section 2 (lines 151–169, Equations 2.1–2.2) | `Papers/arxiv_2609_35245/TwoStageLabeling.lean` | `Papers.arxiv_2609_35245.exists_sorted_fin_join_iso`, `Papers.arxiv_2609_35245.twoStageLabeling`, `Papers.arxiv_2609_35245.inducedWeight_twoStageLabeling_inl_sub_ge_sq`, `Papers.arxiv_2609_35245.inducedWeight_twoStageLabeling_inr_sub_ge_card` |
| Section 2 (lines 147–226, Theorem 2.1 & Corollary 2.2) | `Papers/arxiv_2609_35245/AntimagicJoin.lean` | `Papers.arxiv_2609_35245.isAntimagic_join`, `Papers.arxiv_2609_35245.IsJoinGraph.isAntimagic`, `Papers.arxiv_2609_35245.isAntimagic_of_join_family`, `Papers.arxiv_2609_35245.antimagic_join_cycleGraph_five_witness` |
| Section 3 (lines 227–232, Conclusion) | `Papers/arxiv_2609_35245/AntimagicJoin.lean`, `PaperLib/Combinatorics/SimpleGraph/Antimagic.lean` | `Papers.arxiv_2609_35245.IsJoinGraph.isAntimagic_of_isEmpty_iso_completeGraph_fin_two`, `Papers.arxiv_2609_35245.isAntimagic_compl_of_not_connected`, `SimpleGraph.isAntimagic_sigmaSum_completeGraph` |
| Umbrella re-export | `Papers/arxiv-2609.35245.lean` | Re-exports `JoinGraph`, `TwoStageLabeling`, and `AntimagicJoin` |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2609_35245'
lake exe module-system PaperLib Papers
```
