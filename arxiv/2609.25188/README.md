# Formalization of *Causal graph rewriting* (`arXiv:2609.25188v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

This document records mathematical discrepancies identified during the formalization of Pablo
Arrighi, Marin Costes, and Luidnel Maignan, *Causal graph rewriting* (`arXiv:2609.25188v1`), in
`Papers/arxiv_2609_25188/`, under standard Lean axioms.

### 1. Boundary and Dangling-Edge Preservation (Lemma 3.3 & Corollary 5.1)

- **Compiled source location (`arXiv:2609.25188v1`)**:
  - `main.tex`, Definition 3.10 (`\label{def : locality}`, lines
    1562–1573), Lemma 3.3 (`\label{lem:border edges are preserved}`, lines 1625–1636), and
    Corollary 5.1 (`\label{cor:* easy name preservation}`, lines 2230–2241).
- **Note**:
  Definition 3.10 requires a local rule `A_x` to preserve only disk borders
  (`B_{A_x G_{\mathcal{N}_x}} = B_{G_{\mathcal{N}_x}}`), without requiring that every internal
  spatial position of the disk `G_{\mathcal{N}_x}` be retained in `A_x G_{\mathcal{N}_x}`.
  However, a rule can delete a boundary vertex `u \in \mathrm{I}_G` (where `G = H_{\mathcal{N}_x}`,
  `V_G \subseteq \mathrm{I}_H`) from `A_x G` while keeping all edges incident to `u` in
  `H_{\overline{\mathcal{N}_x}}` and preserving `(A_x G).border = G.border` (when `G`'s border
  vertices remain attached to a distinct retained vertex or to the deleted vertex's sibling ports).
  In that case:
  1. `A_x H = (A_x G) \sqcup H_{\overline{\mathcal{N}_x}}` remains well-defined, with `u`
     becoming a border vertex of `A_x H` rather than an internal vertex of `A_x G`;
  2. `u \notin \mathrm{I}_{A_x G}`, violating
     `\forall u \in \mathrm{I}_G, \lfloor u \rfloor \in \mathcal{N}_x \setminus \mathcal{N}_x^- \implies u \in \mathrm{I}_{A_x G}`;
  3. any dangling edge `e` connecting `u` to `\mathrm{B}_G` disappears from
     `\mathrm{E}_{A_x G} \setminus (\mathrm{I}_{A_x G} : \pi)^2`, violating
     `E_G \setminus (I_G : \pi)^2 = E_{A_x G} \setminus (I_{A_x G} : \pi)^2`.
  Corollary 5.1 inherits the same gap even for length-1 sequences `\omega = [x]`.
- **Formalized Counterexample (`Papers/arxiv_2609_25188/Errata.lean`)**:
  Over positions `ℤ`, three-port alphabet `Fin 3`, boolean states `Bool`, and the closed universal
  family `Set.univ : Set (CausalGraph ℤ (Fin 3) Bool)`:
  - `errataNbhdScheme` selects the two-position triad cone `{x, y}` around a past root `u` at
    `x` with internal vertex `u_y` at `y` (`(u:0, u_y:0), (u:1, v_z:1), (u_y:2, v_z:2)`).
  - `errataLocalRule` satisfies all axioms of `LocalRule errataNbhdScheme` (including
    renaming-invariance, disk-complement compatibility, closed-family membership, and exact disk
    border preservation `errataDiskAct_border`), yet rewrites `{u, u_y}` to a single vertex
    `⟨u.time + 1, x⟩` connected to `v_z` via port `1`, deleting `u_y`.
  - On `errataAmbientGraph` (`internal = {0.0, 0.1, 0.2}`) and its disk
    `G = errataNbhdScheme.disk 0 errataAmbientGraph` (`internal = {0.0, 0.1}`, `border = {0.2}`,
    `G.verts ⊆ errataAmbientGraph.internal`), `lemma_3_3_unmodified_counterexample` proves that
    `⟨0, 1⟩ ∈ G.internal` lies on the boundary of `{0, 1}`, yet `⟨0, 1⟩ ∉ (errataLocalRule 0 G).internal`
    and `G.danglingEdges ≠ (errataLocalRule 0 G).danglingEdges` (and similarly for
    `actSeq errataLocalRule [0] G`), while `errataAmbientGraph_apply_zero_interface` verifies that
    `⟨0, 1⟩` becomes a border vertex of `errataLocalRule 0 errataAmbientGraph`.
- **Formalized Repair (`LocalRules.lean` & `SequentialLocality.lean`)**:
  1. Unconditionally (`posSet_internal_apply_subset`, `mem_internal_apply_of_mem_boundary_of_mem_posSet`,
     and sequentially `posSet_internal_actSeq_seqDisk_subset`,
     `mem_internal_actSeq_seqDisk_of_mem_boundary_of_mem_posSet`), position preservation holds and
     every internal boundary vertex whose spatial position is retained preserves its exact name.
  2. Under the explicit hypothesis `LocalRule.PreservesInternalPositions`
     (`∀ x G ∈ N.dom x, Name.posSet (N.disk x G).internal ⊆ Name.posSet (A x (N.disk x G)).internal`),
     full boundary-vertex and dangling-edge preservation holds in both the single-step setting
     (`boundary_and_danglingEdges_preserved`) and the sequential setting
     (`seqDisk_boundary_and_danglingEdges_preserved`). All concrete rules in the paper satisfy
     this hypothesis (`preservesInternalPositions_psLocalRule`,
     `preservesInternalPositions_caSimLocalRule`, and `tdLocalRule_preservesInternalPositions`).

## Source & Attribution

- **Title**: *Causal graph rewriting*
- **Author(s)**: Pablo Arrighi, Marin Costes, Luidnel Maignan
- **Copyright**: Copyright © 2026 Pablo Arrighi, Marin Costes, Luidnel Maignan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.25188 (`arXiv:2609.25188v1`); arXiv cs.FL (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory formalizes the mathematical definitions, constructions, examples, lemmas, theorems,
and corollaries of Pablo Arrighi, Marin Costes, and Luidnel Maignan, *Causal graph rewriting*
(`arXiv:2609.25188v1`), in Lean 4 inside `namespace Papers.arxiv_2609_25188`, proved solely
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). All results build on
canonical `Mathlib` types and foundational graph/dynamics APIs in `PaperLib`
(`PaperLib.Combinatorics.Digraph.ChainFinite`, `PaperLib.Combinatorics.Digraph.PortGraph`,
and `PaperLib.Dynamics.CellularAutomaton.Basic`).

### Scope Notes

- Sections 2.1, 3, 4, and 5 are formalized in full. Section 2.2 ("Informal Description of the
  Model", Examples 2.4–2.5) serves in the preprint as an informal preview whose precise graphs and
  rewrite operator are formalized in Section 3 (`Graphs.lean`, `GraphExamples.lean`, and
  `ParticleSystemRules.lean`).
- As documented in `## Formalization Notes` and `Papers/arxiv_2609_25188/Errata.lean`,
  the boundary-preservation statements in Lemma 3.3 and Corollary 5.1 do not hold from border
  preservation (`(A x (N.disk x G)).border = (N.disk x G).border`) alone without retaining
  internal spatial positions; `LocalRules.lean` and `SequentialLocality.lean` prove both the
  unconditional position/retained-boundary results and the full boundary/dangling-edge preservation
  theorems under the explicit hypothesis `LocalRule.PreservesInternalPositions` (which is proved
  for all concrete rules in the paper).

## Module Map

| Module | Source Coverage | Key Formalized Items |
|:--- |:--- |:--- |
| `BlockDecomposition.lean` | Sec. 2.1 (Ex. 2.1–2.3) | `caSpaceTimeDiagram`, `ParticleState`, `particleSyncCA`, `swapGate`, `particleBlockLayer2_comp_layer1` |
| `Graphs.lean` | Sec. 3.1 (Defs. 3.1–3.7, Rmks. 3.1–3.4, Lem. 3.1) | `Name`, `PortName`, `IsCausalGraph`, `CausalGraph`, `induce`, `inducePos`, `Compatible`, `join`, `interior`, `boundary`, `Renaming`, `IsClosedFamily`, `closedClosure` |
| `GraphExamples.lean` | Sec. 3.1 (Ex. 3.1–3.3, Fig. 6) | `Port2`, `firstGraph`, non-graph counterexamples (`nonGraph*`), `firstGraph_split_three_six`, `psClosedFamily`, `alternatingLineGraph`, `flipPastVertex` |
| `LocalRules.lean` | Sec. 3.2 & Sec. 4.1 (Defs. 3.8–3.10, Rmks. 3.5–3.7, Ex. 3.5, Lems. 3.2–3.3, Defs. 4.1–4.2) | `IsForwardCone`, `NeighbourhoodScheme`, `nonExtensiveNbhd`, `LocalRule`, `posSet_internal_apply_subset`, `LocalRule.PreservesInternalPositions`, `boundary_and_danglingEdges_preserved`, `actSeq`, `ValidSeq`, `spaceTimeDiagram` |
| `UnboundedNeighbourhood.lean` | Sec. 3.2 (Ex. 3.6) | `unboundedNbhdScheme`, `infiniteNbhdExampleGraph`, `unboundedNbhdScheme_unbounded` |
| `ParticleSystemRules.lean` | Ex. 3.4, Ex. 3.7, Ex. 4.1, Ex. 5.1, Ex. 5.2 | `psNbhdScheme`, `psNbhdExampleGraph`, `twoPortLocalRule`, `psLocalRule`, `psSeqExampleGraph`, `validSeq_psSeqExampleGraph_five_three`, `not_validSeq_psSeqExampleGraph_six_five_three`, `seqNbhd_psOmegaExampleGraph_6745`, `psOmegaExampleGraph_starLocal_6745` |
| `CellularAutomatonSim.lean` | Sec. 4.2 (Ex. 4.2, Thm. 4.1) | `CAState`, `radiusHalfCA`, `caSimLocalRule`, `caSimInit`, `CAInv`, `caSim_theorem`, `boolXor_trace_theorem` |
| `TimeDilationDefs.lean` | Sec. 4.3 (ports, states, closed family) | `TDPort`, `TDState`, `tdClosedFamily`, `tdLineGraph`, `HasTDLineStructure`, forest/bridge invariants |
| `TimeDilationScheme.lean` | Sec. 4.3 (neighbourhood & flip/dilate op) | `tdNbhdScheme`, `flipOrDilateTDVertex` |
| `TimeDilationRule.lean` | Sec. 4.3 (Ex. 4.3, `Dynamic_ex2_{1..4}`) | `flipOrDilateTDVertex_mem_tdClosedFamily`, `tdLocalRule`, `tdLocalRule_apply_{red,green,normal}` |
| `TimeDilation.lean` | Sec. 4.3 (`Space_time_diagram_ex2`) | `tdSpaceTimeInit`, `tdSpaceTimeSchedule`, `tdSpaceTime_blocked_at_one`, `tdSpaceTimeDiagram_two_to_one` |
| `SequentialLocality.lean` | Sec. 5 (Defs. 5.1–5.2, Lems. 5.1–5.4, Thm. 5.1, Cor. 5.1) | `seqNbhd`, `seqNbhd_mono`, `IsStarLocal`, `IsStarExtensive`, `isStarLocal_and_isStarExtensive`, `seqDisk_boundary_and_danglingEdges_preserved` |
| `Errata.lean` | Lem. 3.3 & Cor. 5.1 counterexample | `errataNbhdScheme`, `errataLocalRule`, `lemma_3_3_unmodified_counterexample`, `errataAmbientGraph_apply_zero_interface` |
