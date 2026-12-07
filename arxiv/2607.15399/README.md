# OpenAI's proof of the Cycle Double Cover Theorem (`arXiv:2607.15399v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Jim Geelen's notes *OpenAI's proof of the Cycle Double Cover Theorem* (`arXiv:2607.15399v1`, 2026-07-16; compiled LaTeX source `cycle_double_cover.tex`).

## Source & Attribution

- **Title**: *OpenAI's proof of the Cycle Double Cover Theorem*
- **Author(s)**: Jim Geelen
- **Copyright**: Copyright © 2026 Jim Geelen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.15399 (`arXiv:2607.15399v1`, submitted 2026-07-16); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, reductions, claims, and theorems in `cycle_double_cover.tex` (`Sections 1–3`) **completely and unconditionally under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero extra axioms:

- **Jaeger's 8-flow theorem** (cited in Section 1 as `Jaeger~\cite{Jaeger}`): proved unconditionally under standard Lean axioms in `PaperLib.Combinatorics.NowhereZeroFlow.Jaeger` (`Graph.Orientation.exists_isNowhereZeroFlow_fin3_zmod2`), together with Jaeger's 4-flow theorem (`Graph.Orientation.exists_isNowhereZeroFlow_fin2_zmod2`) via Nash-Williams/Tutte spanning-tree packing and fundamental-cycle lifting.
- **Main theorem scope**: Proved for all finite bridgeless multigraphs (`Graph α β` with `[Finite V(G)] [Finite E(G)]`) and all finite simple graphs (`SimpleGraph V` with `[Finite V]`, both for actual-edge bridgelessness without requiring connectedness and for `SimpleGraph.IsEdgeConnected 2`), yielding an unconditional proof of `SimpleGraph.CycleDoubleCoverConjecture`.

## Module Architecture

Every paper declaration lives inside `namespace Papers.arxiv_2607_15399` on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`Graph α β`, `SimpleGraph V`, `Graph.Orientation`, `Graph.Orientation.IsNowhereZeroFlow`, `SimpleGraph.HasCycleDoubleCover`, `SimpleGraph.CycleDoubleCoverConjecture`):

| Module | Source section | Key declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2607_15399/EdgeBicolouring.lean` | §1 (lines 74–75) | `HasCycleDoubleCover`, `IsEdgeBicolouring`, `HasEdgeBicolouring`, `SimpleIsEdgeBicolouring`, `SimpleHasEdgeBicolouring`, `hasEdgeBicolouring_iff_hasCycleDoubleCover`, `simpleHasEdgeBicolouring_iff_hasCycleDoubleCover`, `hasCycleDoubleCover_ofSimpleGraph_iff` |
| `Papers/arxiv_2607_15399/CubicUncontraction.lean` | §2 (line 83) | `looplessCore`, `looplessCore_loopless`, `looplessCore_not_isBridge`, `hasCycleDoubleCover_of_looplessCore`, `cubicBlowup`, `cubicBlowup_loopless`, `cubicBlowup_degree_eq_three`, `cubicBlowup_not_isBridge`, `hasEdgeBicolouring_of_cubicBlowup`, `hasCycleDoubleCover_of_hasEdgeBicolouring_cubicBlowup_looplessCore` |
| `Papers/arxiv_2607_15399/LinearFormulation.lean` | §2 (lines 84–117) | `loopless_of_cubic_of_isNowhereZeroFlow`, `cubicIncEquiv`, `cubicAlpha`, `cubicBeta`, `even_count_cubicAlpha_cubicBeta`, `cubicAlpha_add_cubicBeta_eq`, `IsFeasiblePotential`, `potentialBicolouring`, `isEdgeBicolouring_potentialBicolouring`, `exists_isFeasiblePotential_iff_oriented`, `exists_isFeasiblePotential_iff` |
| `Papers/arxiv_2607_15399/LinearDuality.lean` | §3 (lines 119–170) | `potentialLinearMap`, `potentialRHS`, `exists_dual_witness_of_notMem_range_potentialLinearMap`, `sum_potentialLinearMap_dotProduct_eq`, `sum_inc_eq_zero_and_dotProduct_eq_zero_of_forall_eq_zero`, `cubicAlpha_dotProduct_eq_of_inc`, `exists_vertex_delta`, `existsUnique_ne_zero_orthogonal_f2_cube`, `zero_or_two_ne_zero_of_delta_eq_zero`, `even_ncard_inc_ne_zero_of_delta_eq_zero`, `mem_range_potentialLinearMap`, `exists_isFeasiblePotential`, `hasEdgeBicolouring_of_cubic_of_isNowhereZeroFlow`, `hasCycleDoubleCover_of_cubic_of_isNowhereZeroFlow` |
| `Papers/arxiv_2607_15399/CycleDoubleCover.lean` | §1 (lines 70–79) | `forall_not_isBridge_of_hasCycleDoubleCover`, `hasCycleDoubleCover_of_forall_not_isBridge`, `hasCycleDoubleCover_iff_forall_not_isBridge`, `hasEdgeBicolouring_of_forall_not_isBridge`, `hasEdgeBicolouring_iff_forall_not_isBridge`, `simpleGraph_hasCycleDoubleCover_of_forall_not_isBridge_edgeSet`, `simpleGraph_hasCycleDoubleCover_iff_forall_not_isBridge_edgeSet`, `simpleGraph_hasCycleDoubleCover_of_isEdgeConnected_two`, `cycleDoubleCoverConjecture` |
| `Papers/arxiv_2607_15399.lean` | Root | Re-exports all five modules above |

## Concrete Non-Vacuity & Sharpness Witnesses

- **Non-cubic looped disconnected multigraph**: `hasCycleDoubleCover_nonCubic_looped_disconnected` constructs a disconnected, looped, non-cubic bridgeless multigraph with vertex degrees `4`, `2`, and `2`, verifying both `HasEdgeBicolouring` and `HasCycleDoubleCover`.
- **Non-planar 4-regular simple graph (`K_5`)**: `hasCycleDoubleCover_completeGraph_fin5` verifies `2`-edge-connectivity and 4-regularity of `⊤ : SimpleGraph (Fin 5)` and derives `SimpleHasEdgeBicolouring` and `SimpleGraph.HasCycleDoubleCover`.
- **Digon uncontraction & 3-edge theta**: `cubicBlowup_banana_bool_fin2` checks the degree-2 blowup regime on `B_2`, and `hasCycleDoubleCover_theta_bool_fin3` checks an explicit nowhere-zero `(Fin 3 → ZMod 2)`-flow on `B_3`.
- **Bridge obstructions (`B_1` and `K_2`)**: `not_hasCycleDoubleCover_banana_one` and `not_simpleHasEdgeBicolouring_completeGraph_fin2` prove sharpness of the bridgeless hypothesis.

## Verification

Build and check all modules under `Papers/arxiv-2607.15399` and the supporting flow module:

```bash
lake build PaperLib.Combinatorics.NowhereZeroFlow.Jaeger
lake exe axioms --module 'Papers.arxiv_2607_15399'
lake exe axioms --module PaperLib.Combinatorics.NowhereZeroFlow.Jaeger
```
