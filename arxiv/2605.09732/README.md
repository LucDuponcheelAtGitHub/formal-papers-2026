# TreeWidzard: An Engine for Width-Based Dynamic Programming and Automated Theorem Proving (`arXiv:2605.09732v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mateus de Oliveira Oliveira and Sam Urmian, *"TreeWidzard: An Engine for Width-Based Dynamic Programming and Automated Theorem Proving"*, `arXiv:2605.09732v1`.

## Formalization Notes

- **Paper**: *TreeWidzard: An Engine for Width-Based Dynamic Programming and Automated Theorem Proving*
- **Authors**: Mateus de Oliveira Oliveira, Sam Urmian
- **Source Version**: `arXiv:2605.09732v1` (https://arxiv.org/abs/2605.09732)

None.

## Source & Attribution

- **Title**: *TreeWidzard: An Engine for Width-Based Dynamic Programming and Automated Theorem Proving*
- **Author(s)**: Mateus de Oliveira Oliveira, Sam Urmian
- **Copyright**: Copyright © 2026 Mateus de Oliveira Oliveira, Sam Urmian (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.09732 (`arXiv:2605.09732v1`); arXiv cs.DS (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, theorems, propositions, DP-core specifications, invariants, optimizations, and counterexamples in `arXiv:2605.09732v1` are formalized inside `namespace Papers.arxiv_2605_09732` and proved under standard Lean axioms (`propext`, `Classical.choice`, and `Quot.sound`), with zero additional megatheorems or conditional conjecture hypotheses. Concrete graph carriers (`SimpleGraph`, `SimpleGraph.Colorable`, `SimpleGraph.indepNum`, `SimpleGraph.maxDegree`, `SimpleGraph.treewidth`, `SimpleGraph.pathwidth`, `SimpleGraph.diamondGraph`, `SimpleGraph.starGraph`, `SimpleGraph.cycleGraph`, `SimpleGraph.completeGraph`, `SimpleGraph.pathGraph`, and `Nat.bell`) are reused from `Mathlib` and `PaperLib`.

Empirical engine telemetry (thread-level wall-clock execution details and intermediate BFS iteration counts in command-line transcripts) and text-file parser I/O are software-execution artifacts rather than mathematical claims; the mathematical semantics of input decompositions, property formulas (evaluated over exact real arithmetic `ℝ` rather than IEEE-754 floating-point approximations), DP-core transitions, symmetry-breaking state canonization, and premise pruning are formalized directly.

## Module Overview

- `Papers/arxiv-2605.09732.lean`: top-level umbrella exporting all formalization modules.
- `Papers/arxiv-2605.09732/ITDSemantics.lean`: instruction alphabet $\Sigma_k$, rooted instruction trees (`ITDTerm`), active-label sets (`activeBag`), $k$-instructive tree and path decompositions (`IsValidITD`, `IsValidIPD`), bottom-up multigraph (`itdEdgeMult`) and simple-graph (`itdGraph`) semantics, trailing `forgetAll` normalization, and the 4-vertex diamond graph IPD and joined ITD examples (Section 2, Section 3.2.2, Appendix A.3).
- `Papers/arxiv-2605.09732/WidthEquivalence.lean`: exact equivalences $\mathrm{tw}(G) \le k \iff \exists \tau \in \mathrm{ITD}_k,\; G(\tau) \cong G$ and $\mathrm{pw}(G) \le k \iff \exists \tau \in \mathrm{IPD}_k,\; G(\tau) \cong G$ on finite simple graphs, plus PACE tree decompositions and exact widths for the diamond graph and $P_5$ (Section 2, Section 3.2.1, Appendix A.1–A.2).
- `Papers/arxiv-2605.09732/DPCore.lean`: generic `DPCore` structure, bottom-up witness evaluation (`evalWitnesses`, `maxWitnessSetSize`, `finalWitnesses`), acceptance (`accepts`, `acceptsBool`), numeric invariant evaluation (`evalInv` for `bool`, `max`, and `min` cores), isomorphism invariance (`IsIsoInvariant`), and property-file algebraic and logical formula semantics (`NumExpr`, `NumExpr.WellDefined`, `PropFormula`) (Section 2, Section 3.1, Appendix A.4).
- `Papers/arxiv-2605.09732/ATPSymmetryPruning.lean`: label-permutation action on ITDs (`permTerm`, `itdGraphPermIso`), relabel-equivariant DP-cores (`IsRelabelEquivariant`), bounded-width ATP soundness and refutational completeness over $\mathrm{ITD}_k$, $\mathrm{IPD}_k$, and canonized symmetry-broken state spaces (`ReachableDPState`, `ReachableCanonDPState`, `canonByKey`, `atp_canon_state_space_iff`), finite state-space criteria, subterm subgraph embeddings, and premise pruning (`IsDownwardClosedOnITD`, `isDownwardClosedOnITD_of_subgraphClosed`, `premise_pruning_iff`) (Section 1.1, Section 3.4, Section 6, Appendix B.1–B.2).
- `Papers/arxiv-2605.09732/ChromaticCore.lean`: the `ChromaticNumber_AtMost` decision DP-core, canonical partition witnesses (`ChromaticWitness`), delimiter-separated hashing and undelimited collision witness, soundness and completeness for $c$-colorability, sharp Bell-number witness-set ceilings ($B_5 = 52$, and $51$ for $k = 4, c = 4$), concrete state canonization (`chromaticCanonState`) and state-space finiteness, $(k + 1)$-colorability of graphs of treewidth $\le k$, the $K_5$ counterexample at treewidth $4$, and diamond-graph $3$-colorability model checking (Section 3.2, Section 3.4, Section 4).
- `Papers/arxiv-2605.09732/IndependenceCore.lean`: the `IndependenceNumber` maximization DP-core (`independenceNumberCoreRaw`, `independenceNumberCore`), dominance-pruning `clean` commutation, reachable trace-cardinality invariant (`used_card_le_size_of_mem_evalWitnesses`), soundness and completeness for $\alpha(G(\tau))$, $2^{k+1}$ witness-set ceiling, and diamond-graph invariant evaluation (Section 3.3, Section 5).
- `Papers/arxiv-2605.09732/VertexCountCore.lean`: the `VertexCount` invariant DP-core, singleton witness invariant, unboundedness over $\mathrm{IPD}_k$ and $\mathrm{ITD}_k$, finite witness-set and state-space recovery under vertex-bound premise pruning (plus sharpness of subgraph-closedness via `premise_pruning_incomplete_example`), the general $c$-colorability bound $\alpha(G) > |V(G)| / c - 1$, the $C_{15}$ and $K_4$ counterexamples refuting degree-to-independence implications, and multi-core compositional property specifications combining `ChromaticNumber_AtMost`, `IndependenceNumber`, and `VertexCount` (Section 3.1, Section 3.4.2, Appendix A.4.2, Appendix B, Appendix C).
