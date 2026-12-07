# Formalization of `arXiv:2606.22828`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization of Wanfang Chen, Jianfeng Hou, Xizhi Liu, Yixiao Zhang, and Hongbin Zhao,
*"Turán numbers of $4$-uniform tight even cycles minus one edge"* (`arXiv:2606.22828`).

## Source & Attribution

- **Title**: *Turán numbers of $4$-uniform tight even cycles minus one edge*
- **Author(s)**: Wanfang Chen, Jianfeng Hou, Xizhi Liu, Yixiao Zhang, Hongbin Zhao
- **Copyright**: Copyright © 2026 Wanfang Chen, Jianfeng Hou, Xizhi Liu, Yixiao Zhang, Hongbin Zhao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.22828 (`arXiv:2606.22828v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Foundational Assumptions

All mathematical definitions, facts, claims, lemmas, propositions, and theorems in Sections 1–5
and Appendix A of `main.tex` (`arXiv:2606.22828`) are verified
in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero
`sorry`s, custom axioms, megatheorems, or open-conjecture assumptions. In particular, both the
$C_{10}^4$ and $C_6^{4-}$ flag algebra certificates of Section 3 and Appendix A are verified
inside Lean by finite six-vertex case analysis, quadratic averaging, and rational SOS slack
bounds on canonical `TauCeti.UniformHypergraph` carriers.

In Section 5 (`Concluding remarks`), Table 1 summarizes rounded numerical upper bounds for other
tight cycles ($C_6^4$, $C_{11}^4$, $C_{13}^4$, $C_7^{4-}$, $C_9^{4-}$, $C_{11}^{4-}$) computed
externally in companion `.ipynb` flag algebra scripts alongside open questions; those numerical
table entries and informal open questions are non-theorem remarks outside the Lean formalization,
while Proposition 5.1 (`prop:full-cycle-extra-edges`, linear extra edges above $b_4(n)$ for
$C_{4k+2}^4$) is formalized unconditionally in `ExtraEdges.lean`.

## Module Map

- `Papers/arxiv_2606_22828.lean` — Top-level umbrella module exporting all paper modules.
- `Papers/arxiv_2606_22828/Preliminaries.lean` — `tightCycleMinus`, `expandedTriangle`,
  `oddBipartite`, `IsCompleteOddBipartite`, parity characterization (`FACT:odd-label`), `b4`
  formula and non-uniqueness, and odd-bipartite lower bounds (`lem:odd-bip-Fk-free`).
- `Papers/arxiv_2606_22828/BlowupAndRemoval.lean` — Blowup removal (`LEM:blowup_lemma`, using
  canonical `TauCeti.UniformHypergraph.uniformBlowup` and `singleTuranDensity_uniformBlowup`),
  induced hypergraph removal (`LEM:removal_lemma`), cycle blowup embeddings
  (`LEM:cycle-blowup-embeddings`), zero-density $C_{10}^4$ configurations
  (`LEM:C10-zero-density-configs`), and $6$-vertex templates $Q_0,\dots,Q_5$
  (`FACT:six-vertex-odd-bipartite-types`).
- `Papers/arxiv_2606_22828/AppendixHamilton.lean` — Sorted degree sequences and Chvátal's
  six-vertex Hamilton path criterion (`LEM:appendix-path-chvatal`) on Mathlib's
  `SimpleGraph.Walk.IsHamiltonian` via `SimpleGraph.isHamiltonian_of_chvatal`.
- `Papers/arxiv_2606_22828/AppendixDisjointPairs.lean` — Six-vertex disjoint-edge-pair bound
  `2M ≤ 3m` for $P_6$-free graphs (`LEM:appendix-P6-disjoint-pairs`).
- `Papers/arxiv_2606_22828/AppendixGraphLemmas.lean` — Complement-pair bijection and equality-case
  rigidity (`2M = 3m`) to complete odd-bipartite $4$-graphs.
- `Papers/arxiv_2606_22828/SixVertexStructure.lean` — Local-to-global odd-bipartite rigidity
  (`LEM:final_structure`), $T_3$ uniqueness (`CLM:T3_facts`, `CLM:T3_unique`), and six-vertex
  removal stability (`PROP:structure_from_six_vertex`).
- `Papers/arxiv_2606_22828/SixVertexC6Minus.lean` — Direct quadratic-average upper bound
  $\pi(C_6^{4-}) \le 1/2$ (`PROP:appendix-C6minus-upper`), `LEM:density_C6minus`,
  `LEM:no_6vertex_C6minus`, and $C_6^{4-}$ stability (`THM:stabi_C6minus`).
- `Papers/arxiv_2606_22828/SixVertexC10.lean` — Finite `Fin 6` rational SOS slack certificate
  and zero-slack dichotomy (`Q_0,\dots,Q_5`) for $C_{10}^4$.
- `Papers/arxiv_2606_22828/C10Stability.lean` — Global SOS slack averaging, $\pi(C_{10}^4)=1/2$
  (`LEM:density_C10`, `LEM:no_6vertex_C10`), and density/stability for $C_{4k+2}^4$ with $k \ge 2$
  (`THM:main_C_4k+2`).
- `Papers/arxiv_2606_22828/ColoredThreeGraphs.lean` — Two-colored $3$-graphs, `oddTriples`,
  `evenTriples`, forbidden families `configP` and `configJ` (`lem:P-to-J-homomorphisms`), and
  link characterization of $\mathcal{J}$-freeness.
- `Papers/arxiv_2606_22828/JFreeLinkStability.lean` — Good-pair double counting, label propagation,
  monochromatic cores, and $\mathcal{J}$-free local link stability (`clm:many-good-pairs` through
  `lem:J-free-local-link-stability`).
- `Papers/arxiv_2606_22828/LocalLinkStability.lean` — Colored blowup supersaturation and removal
  (`clm:few-J-copies`) and general local link stability (`lem:local-link-stability`).
- `Papers/arxiv_2606_22828/LinkExtension.lean` — Minimum-degree reduction (`lem:min-degree-reduction`),
  blowup-removal bridge, and $\mathcal{P}$-link extension (`lem:P-extension`).
- `Papers/arxiv_2606_22828/OddPartitionBounds.lean` — Maximum odd-bipartite partitions, global
  bad/missing edge bounds (`clm:BM-upper`), part balance (`clm:part-size`), and vertex-wise
  control (`clm:vertex-missing`).
- `Papers/arxiv_2606_22828/LocalForcing.lean` — Same-part and crossing local forcing around bad
  edges (`clm:local-forcing`).
- `Papers/arxiv_2606_22828/PairBadAndPotential.lean` — Pairwise bad-edge codegree bound
  (`clm:pair-bad`), potential function `badPotential`, double counting, and triple-wise potential
  lower bound (`clm:B-of-T-all`).
- `Papers/arxiv_2606_22828/ExtraEdges.lean` — Petal-augmented odd-bipartite $4$-graphs proving
  $\mathrm{ex}(n, C_{4k+2}^4) \ge b_4(n) + \Omega(n)$ (`prop:full-cycle-extra-edges`).
- `Papers/arxiv_2606_22828/MainTheorems.lean` — Reduced minimum-degree extremal theorem,
  $\mathrm{ex}(n, C_{4k+2}^{4-}) = b_4(n)$ and exact extremal characterization (`THM:main_C_4k+2minus`),
  and concrete intended-domain non-vacuity checks.

## Verification

Verified on frozen `HEAD` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
with scoped `lake build`, `lake exe runLinter --no-build`,
`lake exe module-system`, and `lake exe axioms --module`.
