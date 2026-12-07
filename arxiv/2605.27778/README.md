# Dimensions of Mycielskians of Cycles (`arXiv:2605.27778`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Brian Chung and Mike Krebs, *Dimensions of Mycielskians of cycles*.

## Source & Attribution

- **Title**: *Dimensions of Mycielskians of cycles*
- **Author(s)**: Brian Chung, Mike Krebs
- **Copyright**: Copyright © 2026 Brian Chung and Mike Krebs (retained under the Creative Commons Attribution 4.0 International license; no separate copyright line appears in the compiled preprint source).
- **Source**: [https://arxiv.org/abs/2605.27778v1](https://arxiv.org/abs/2605.27778v1) (`arXiv:2605.27778v1`, submitted `2026-05-26`, updated `2026-05-28`; LaTeX source in `main.tex`).
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`, [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)); full legal code at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: The source work and this adaptation are provided without warranties of any kind (see Section 5 of the CC BY 4.0 license at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv-2605.27778.lean`, `Papers/arxiv-2605.27778/*.lean`) and accompanying documentation (`Papers/arxiv-2605.27778/README.md`) are an AI-generated formalization adapted from the source preprint, translating its definitions, examples, lemmas, theorems, and proofs into Lean 4.
- **Non-Endorsement Notice**: No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, examples, lemmas, vector equations, and theorems in the compiled LaTeX source (`main.tex`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom or non-standard axioms.

For the 3-dimensional upper bound $\dim(M(C_n)) \le 3$ (Lemma 2.1), the paper illustrates a three-level embedding of $M(C_7)$ (Figure 3). For a general $n \ge 3$, requiring $F$ to lie at unit distance from the inner ring forces the inner ring radius $r_p \le 1$, which together with unit-length edges between $A_j$ and $A'_{j+1}$ forces the outer ring radius $r_u \le r_p + 1 \le 2$. With an un-stepped regular $n$-gon at angles $2\pi j/n$ ($r_u = 1/(2\sin(\pi/n))$), keeping the outer ring within unit distance of an inner ring of radius $r_p \le 1$ already fails for $n \ge 11$ (and for Figure 3's coplanar $F$ and inner ring $r_p = 1$, also for $n \in \{3, 4, 5, 6\}$, leaving positive height $h > 0$ only for $n \in \{7, 8, 9\}$). The formalization therefore proves Lemma 2.1 uniformly for all $n \ge 3$ using a coprime star-polygon angle step $2\pi d(n)/n$ with $\alpha = \pi d(n)/n \in [\pi/6, \pi/2)$, inner radius $r_p = 1/2$, $z_F = -\sqrt{3}/2$, outer radius $r_u = 1/(2\sin\alpha)$, and $h > 0$.

## Module & Source Mapping

| Source item (`main.tex`) | Lean declaration(s) | Module |
|:--- |:--- |:--- |
| Ambient graph $U_n$ & $\dim(G)$ (Section 1.2) | `SimpleGraph.unitDistGraph`, `Papers.arxiv_2605_27778.eunitDim`, `Papers.arxiv_2605_27778.unitDim` | `Papers/arxiv_2605_27778/Dimension.lean` |
| Example 1.2 ($\dim(C_n) = 2$) | `Papers.arxiv_2605_27778.cycleGraphUnitDistEmbeddingPlane`, `Papers.arxiv_2605_27778.unitDim_cycleGraph` | `Papers/arxiv_2605_27778/Dimension.lean` |
| Example 1.3 ($\dim(K_n) = n - 1$) | `Papers.arxiv_2605_27778.isUnitDistRealizable_top_sub_one`, `Papers.arxiv_2605_27778.not_isUnitDistRealizable_top_of_lt`, `Papers.arxiv_2605_27778.unitDim_top` | `Papers/arxiv_2605_27778/Dimension.lean` |
| Definition 1.4 ($M(G)$) | `Papers.arxiv_2605_27778.mycielskian`, `Papers.arxiv_2605_27778.mycielskianEmbedding`, `Papers.arxiv_2605_27778.unitDim_le_mycielskian` | `Papers/arxiv_2605_27778/Mycielskian.lean` |
| Example 1.5 ($M(C_5)$) | `Papers.arxiv_2605_27778.CliqueFree.mycielskian`, `Papers.arxiv_2605_27778.colorable_succ_mycielskian_iff`, `Papers.arxiv_2605_27778.cliqueFree_three_mycielskian_cycleGraph_five`, `Papers.arxiv_2605_27778.chromaticNumber_mycielskian_cycleGraph_five` | `Papers/arxiv_2605_27778/Mycielskian.lean` |
| Example 1.6 ($\dim(M(C_{10})) = 2$) | `Papers.arxiv_2605_27778.mycielskianCycleTenUnitDistEmbeddingPlane`, `Papers.arxiv_2605_27778.unitDim_mycielskian_cycleGraph_ten` | `Papers/arxiv_2605_27778/Mycielskian.lean` |
| Lemma 2.1 ($\dim(M(C_n)) \le 3$) | `Papers.arxiv_2605_27778.mycielskianCycleGraphUnitDistEmbeddingThree`, `Papers.arxiv_2605_27778.unitDim_mycielskian_cycleGraph_le_three` | `Papers/arxiv_2605_27778/Mycielskian.lean` |
| Planar unit-rhombus lemma | `Papers.arxiv_2605_27778.sub_eq_neg_sub_of_unit_four_cycle`, `Papers.arxiv_2605_27778.sub_eq_sub_of_unit_four_cycle` | `Papers/arxiv_2605_27778/VecNeg.lean` |
| Section 3 auxiliary graph $\mathrm{VecNeg}(G)$ | `Papers.arxiv_2605_27778.vecNegGraph`, `Papers.arxiv_2605_27778.vecNegGraph_walk_sub_eq` | `Papers/arxiv_2605_27778/VecNeg.lean` |
| Theorem 3.1 (Section 3) | `Papers.arxiv_2605_27778.three_le_unitDim_of_not_isBipartite_vecNegGraph`, `Papers.arxiv_2605_27778.three_le_unitDim_of_even_walk_vecNegGraph`, `Papers.arxiv_2605_27778.three_le_unitDim_of_vecNegGraph` | `Papers/arxiv_2605_27778/VecNeg.lean` |
| Example 3.2 (Möbius ladders $M_k$, Figure 4) | `Papers.arxiv_2605_27778.mobiusLadder`, `Papers.arxiv_2605_27778.mobiusLadderIsoCycleWithDiagonals`, `Papers.arxiv_2605_27778.not_isBipartite_vecNegGraph_mobiusLadder`, `Papers.arxiv_2605_27778.three_le_unitDim_mobiusLadder` | `Papers/arxiv_2605_27778/VecNeg.lean` |
| Section 2 equations `(1)`–`(10)` | `Papers.arxiv_2605_27778.mycielskian_cycleGraph_eq_one` .. `Papers.arxiv_2605_27778.mycielskian_cycleGraph_eq_ten` | `Papers/arxiv_2605_27778/MainTheorem.lean` |
| Theorem 1.1 (Section 1 & Section 2) | `Papers.arxiv_2605_27778.not_isUnitDistRealizable_mycielskian_cycleGraph_plane`, `Papers.arxiv_2605_27778.unitDim_mycielskian_cycleGraph` | `Papers/arxiv_2605_27778/MainTheorem.lean` |
| Section 3 walk recast of Theorem 1.1 | `Papers.arxiv_2605_27778.vecNegGraph_witness_mycielskian_cycleGraph` | `Papers/arxiv_2605_27778/MainTheorem.lean` |
| Paper umbrella | Re-exports all four modules | `Papers/arxiv-2605.27778.lean` |

## Building & Checking

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2605_27778'
```
