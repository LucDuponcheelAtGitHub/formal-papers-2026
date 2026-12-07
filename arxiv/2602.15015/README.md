# Expander Decomposition with Almost Optimal Overhead

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Nikhil Bansal, Arun Jambulapati, and Thatchaphol Saranurak,
*Expander Decomposition with Almost Optimal Overhead* (`arXiv:2602.15015v1`).

Every compiled definition, fact, proposition, lemma, and theorem of `main.tex`
is formalized and proved in full under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), including both the exact LP-duality analysis of Algorithm 1 and an unconditional
multi-tape Turing-machine polynomial-time (`Turing.MultiTapeTM.ComputableInPolyTime`) realization
of Theorems 1.1 and 3.1 via exact-integer Multiplicative Weights Updates (MWU), Bellman–Ford
shortest paths, and deterministic Garg–Vazirani–Yannakakis (GVY) ball carving.

## Source & Attribution

- **Title**: *Expander Decomposition with Almost Optimal Overhead*
- **Author(s)**: Nikhil Bansal, Arun Jambulapati, Thatchaphol Saranurak
- **Copyright**: Copyright © 2026 Nikhil Bansal, Arun Jambulapati, Thatchaphol Saranurak (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.15015 (`arXiv:2602.15015v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Formalization Code License**: Apache License 2.0 (`Apache-2.0`)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Main Results

All declarations live in `namespace Papers.arxiv_2602_15015`.

| Paper claim (`main.tex`) | Lean declaration(s) | Module | Notes |
| :--- | :--- | :--- | :--- |
| **Theorem 1.1** | `thm_main_intro`, `thm_main_intro_exact` | `PolyTimeED.lean`, `AlgorithmAnalysis.lean` | Polynomial-time `ComputableInPolyTime` bound `φ · (log₂ n · exp(115 √(log₂ log₂ n))) · m`; exact LP bound with constant `80` |
| **Fact 2.1** | `fact_product_demand`, `routable_of_productDemand_routable` | `ProductDemand.lean` | Two-hop fractional routing of any `A`-respecting demand through `D_A` with congestion `2 / φ` |
| **Theorem 3.1** | `thm_main_body`, `thm_main_body_exact` | `PolyTimeED.lean`, `AlgorithmAnalysis.lean` | Polynomial-time `ComputableInPolyTime` weighted decomposition with `\|C\| ≤ φ \|A\| log₂ \|A\| exp(60 √(log₂ log₂ \|A\|))` for `\|A\| ≥ 3`; exact LP constant `39` |
| **Concurrent-Flow LP Duality** (Section 3.1) | `concurrent_flow_weak_duality`, `concurrent_flow_strong_duality`, `concurrent_flow_lp_dichotomy`, `mwuConcurrentFlow_none_spec`, `mwuConcurrentFlow_some_spec` | `ConcurrentFlowLP.lean`, `PolyTimeMWU.lean`, `PolyTimeMWUDefs.lean` | Exact strong LP duality via `CslibFrontier` linear programming, plus polynomial-time 2-approximate integer MWU primal/dual solver |
| **Lemma 3.2** | `sparse_neighborhood_cover`, `edCarveAll_spec` | `Clustering.lean`, `PolyTimeEDClusterProofs.lean` | Deterministic GVY ball carving with `4 log₂(2\|T\|)` (`8 log₂ \|T\|` for `\|T\| ≥ 2`) cut bound |
| **Algorithm 1** | `polyTimeED`, `polyTimeFlowExpanderDecomp`, `edRunParts`, `edSplitCluster` | `PolyTimeEDDefs.lean`, `PolyTimeEDComplexity.lean`, `PolyTimeEDLoop.lean` | Fully executable exact-integer partition-refinement algorithm certified `ComputableInPolyTime` |
| **Proposition 3.4** | `prop_bound_radius`, `edRadiusScale_eq` | `ScaleVoting.lean`, `PolyTimeEDClusterProofs.lean` | For every `x ∈ supp(A)`, `1 ≤ i_x ≤ L` |
| **Proposition 3.5** | `prop_bound_size`, `edMassScale_eq` | `ScaleVoting.lean`, `PolyTimeEDClusterProofs.lean` | For every `x ∈ supp(A)`, `1 ≤ j_x ≤ L` |
| **Proposition 3.6** | `expander_decomp_algorithm1`, `edRunParts_spec`, `isFlowExpanding_induce_of_isExpanderDecompOn` | `AlgorithmAnalysis.lean`, `PolyTimeEDLoop.lean`, `DecompInvariant.lean` | Every connected component `U` of `G - C` is `φ`-flow-expanding in `(G - C)[U]` and `G[U]` |
| **Lemma 3.7** | `heavy_cut_lemma`, `edHeavySweepCut_spec` | `HeavyCut.lean`, `PolyTimeEDSubProofs.lean` | Heavy-ball sweep cut achieves `\|δ(S')\| ≤ 12 φ min(A(S'), A(V \ S'))` in polynomial time |
| **Lemma 3.8** | `lem_cluster_cut` | `ScaleVoting.lean` | Total carved cluster boundary `≤ 16 φ 8^L γ² \|A\| log₂(\|A\| / a_{j*-2})` |
| **Lemma 3.9** | `lem_bound_size_cluster` | `ScaleVoting.lean` | Each carved cluster satisfies `A(S) ≤ a_{j*-2}` |
| **Lemma 3.10** | `lem_balanced_enough` | `ScaleVoting.lean` | Union of carved clusters covers mass `A(V(S)) ≥ \|A\| / L²` |
| **Lemma 3.11** | `expander_decomp_algorithm1`, `edRunParts_spec` | `AlgorithmAnalysis.lean`, `PolyTimeEDLoop.lean` | Potential telescoping bound `\|C\| ≤ φ β(\|A\|) \|A\| log₂ \|A\|` with `β(\|A\|) = exp(O(√(log₂ log₂ \|A\|)))` |
| **Lemma 4.1** | `heavy_component_sweep_cut`, `heavy_component_sweep_cut_gen` | `HeavyCut.lean` | General heavy-component sweep cut from `K` with `A(K) ≥ \|A\|/3`, `diam_ℓ(K) ≤ 1/(4 φ \|A\|)` |

Section 5 (*Open Questions*) states two unproved open conjectures—**Conjecture 5.1** (all-or-nothing
flow) and **Conjecture 5.2** (tree flow sparsifiers)—which are posed as open directions and are not
claimed or proved in the paper.

## Upstream Reuse

This formalization builds directly on canonical `Mathlib` and `CslibFrontier` carriers and theorems:

- **`Mathlib`**: `SimpleGraph`, `SimpleGraph.Walk`, `SimpleGraph.ConnectedComponent`,
  `SimpleGraph.deleteEdges`, `SimpleGraph.induce`, `SimpleGraph.Iso`, `SimpleGraph.interedges`,
  `SimpleGraph.degree`, `Sym2`, `Finset`, `ENNReal`, `Real.logb`, `Real.exp`, `Real.sqrt`.
- **`CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearProgramming`**: finite-dimensional
  strong linear programming duality (`strong_duality_of_feasible_bounded`), used directly to prove
  exact concurrent multicommodity flow duality (`ConcurrentFlowLP.lean`).
- **`CslibFrontier.Computability.Complexity.Problems.Graph`** &
  **`CslibFrontier.Computability.Machines.Turing.MultiTape.*`**: canonical encoded graph carrier
  `Cslib.Complexity.Graph` (`induced`, `distinctVertices`, `vertexEquiv`, `adjBool`) and multi-tape
  Turing machine polynomial-time computability (`Turing.MultiTapeTM.ComputableInPolyTime`) with
  encodings `encGraph`, `encNat`, `encUnary`, `encList`, `encPair`, `encOption`, used directly to
  certify polynomial-time computability of Bellman–Ford, integer MWU, GVY ball carving, `polyTimeED`,
  and `polyTimeFlowExpanderDecomp`.

## Module Structure

- `Defs.lean`: Cuts, demands, product demand `D_A`, multicommodity flows, routability,
  cut/flow expansion, edge lengths, weighted shortest-path distances, metric balls, and diameter.
- `ProductDemand.lean`: Fact 2.1 (`fact_product_demand`), flow-to-cut expansion implications, and
  base-case / monotonicity lemmas.
- `ConcurrentFlowLP.lean`: Weak and strong duality for the concurrent multicommodity flow LP via
  `CslibFrontier`'s LP duality theorem.
- `Clustering.lean`: Deterministic Garg–Vazirani–Yannakakis ball growing and Lemma 3.2
  (`sparse_neighborhood_cover`).
- `HeavyCut.lean`: Level-cut telescoping, Lemma 4.1 (`heavy_component_sweep_cut`), and Lemma 3.7
  (`heavy_cut_lemma`).
- `ScaleVoting.lean`: Exact scale thresholds, `edBeta`/`edBetaExact`, Propositions 3.4–3.5,
  winning scale class, maximal packing net, and Lemmas 3.8–3.10.
- `DecompInvariant.lean`: Recursive decomposition invariant `IsExpanderDecompOn` and component-wise
  flow expansion transfer (`isFlowExpanding_induce_of_isExpanderDecompOn`).
- `AlgorithmAnalysis.lean`: Exact LP analysis of Algorithm 1 (Proposition 3.6, Lemma 3.11,
  `thm_main_body_exact`, `thm_main_intro_exact`).
- `PolyTimeShortestPath.lean`: Exact-integer Bellman–Ford shortest paths, all-pairs distances,
  reachability components, correctness proofs, and `ComputableInPolyTime` certificates.
- `PolyTimeMWUDefs.lean`, `PolyTimeMWU.lean`, `PolyTimeMWUComplexity.lean`: Exact-integer
  2-approximate Multiplicative Weights Updates concurrent-flow solver, dual and primal soundness,
  and `ComputableInPolyTime` certificate.
- `PolyTimeEDDefs.lean`: Executable exact-integer definitions of Algorithm 1 (`polyTimeED`,
  `polyTimeFlowExpanderDecomp`), integer scale parameters `(γ̂, L̂)`, and list-partition
  conservation laws.
- `PolyTimeEDSubComplexity.lean`, `PolyTimeEDScaleComplexity.lean`, `PolyTimeEDComplexity.lean`:
  Unconditional `ComputableInPolyTime` certificates for every subroutine through
  `computableInPolyTime_polyTimeED` and `computableInPolyTime_polyTimeFlowExpanderDecomp`.
- `PolyTimeEDSubProofs.lean`, `PolyTimeEDClusterProofs.lean`, `PolyTimeEDSubgraph.lean`,
  `PolyTimeEDLoop.lean`: End-to-end correctness and potential-drop analysis of the executable
  integer algorithm.
- `PolyTimeED.lean`: Graph isomorphism bridge `edGraphIso`, output/degree decoding, headline
  Theorems 3.1 (`thm_main_body`) and 1.1 (`thm_main_intro`), and non-degenerate witnesses on `K₄`
  and a 6-vertex barbell graph.

## Formalization Notes

- **Two complementary realizations**: `AlgorithmAnalysis.lean` formalizes Algorithm 1 directly on
  exact real LP solutions (`thm_main_body_exact` with constant `39` and `thm_main_intro_exact` with
  constant `80`), while `PolyTimeED.lean` formalizes an exact-integer polynomial-time realization
  whose 2-approximate MWU oracle (`φ' = 2 φ`) and integer power-of-two scale parameters yield
  explicit constants `60` (`thm_main_body`) and `115` (`thm_main_intro`), matching the
  `exp(O(√(log₂ log₂ n)))` asymptotic bound of Theorem 3.1 and Lemma 3.11.
- **Small-parameter edge cases**: In Lemma 3.2 (`sparse_neighborhood_cover`), we state the cut
  bound with `4 log₂(2|T|)` so it holds uniformly for all nonempty terminal sets including `|T| = 1`
  (and `4 log₂(2|T|) ≤ 8 log₂ |T|` for all `|T| ≥ 2`). In Theorems 1.1 and 3.1, the base cases
  `|A| ≤ 1` (`|C| = 0`) and `m = 1` (`|A| = 2`) are discharged explicitly alongside the main
  `|A| ≥ 3` regime.
- **Sweep-cut orientation**: In Lemma 4.1 (`heavy_component_sweep_cut`), ordering vertices by
  nondecreasing distance `π(v) = dist_ℓ(v, K)` places `K` inside each prefix `S_k`, whose cut size
  and product demand coincide identically with those of the complementary suffix `V \ S_k`.
- **Non-degenerate witnesses**: `PolyTimeED.lean` includes unconditional witnesses on the 6-vertex,
  7-edge barbell graph (`barbellGraph_expander_decomp`, `barbellGraph_flow_expander_decomp`) and on
  the complete graph `K₄` (`completeGraph_fin4_isFlowExpander`, `completeGraph_fin4_isCutExpander`,
  `completeGraph_fin4_unitEdgeLength`), verifying that the hypotheses of the headline theorems and
  core expansion predicates are jointly satisfiable on non-degenerate graphs.
