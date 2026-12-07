# Formalization of `arXiv:2603.18347`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Jeanne Clelland and Kristopher Tapp, *"Bonsai: A class of effective methods for independent sampling of graph partitions"* (`arXiv:2603.18347`).

All mathematical definitions, characterizations, propositions, algorithmic equivalences, and worked examples in Sections 2, 3, 4.1, 4.2, and Appendix A of the source preprint are formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Section 5 (*Empirical results*, `main.tex` lines 437–668) presents computational histograms and boxplots on grid graphs and Pennsylvania/North Carolina VTD maps and contains no formal mathematical theorems.

## Source & Attribution

- **Title**: *Bonsai: A class of effective methods for independent sampling of graph partitions*
- **Author(s)**: Jeanne Clelland, Kristopher Tapp
- **Copyright**: Copyright © 2026 Jeanne Clelland, Kristopher Tapp (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.18347 (`arXiv:2603.18347`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules

| Module | Role |
| :--- | :--- |
| `Papers.arxiv_2603_18347` | Top-level public re-export module |
| `Papers.arxiv_2603_18347.Defs` | Populations, ideal population `I`, deviation `δ`, connected partitions, balanced & exact plans, spanning trees, and quotient multigraphs `G / P` |
| `Papers.arxiv_2603_18347.TreeGluing` | Master tree gluing/cutting bijection and 2-part / 3-part quotient spanning-tree formulas |
| `Papers.arxiv_2603_18347.ExactCut` | Exact-balance valid cut edges, splittable/unsplittable spanning trees, odds `Ω(S)`, complete cuttability (`k - 1` valid cuts), and plan-inducing tree counts |
| `Papers.arxiv_2603_18347.CompleteCut` | Rejection sampling identity, spanning-tree distribution, Complete Cut (`alg:perfect-balance-0`), and Proposition 1 |
| `Papers.arxiv_2603_18347.BonsaiExact` | Algorithm 1 (`alg:perfect-balance-1`), Algorithm 2 (`alg:perfect-balance-2`), and their exact distributional equivalence |
| `Papers.arxiv_2603_18347.SplittingOrder` | Laminar splitting orders, quotient split counts `C(A)`, and Proposition `P:P2` (Appendix A exact distribution formula) |
| `Papers.arxiv_2603_18347.AppendixAExample` | Appendix A four-district worked example (`P₁ P₂ P₃` telescoping product and inter-district edge factorization) |
| `Papers.arxiv_2603_18347.BonsaiImperfect` | Tolerance multipliers `φ`, imperfect-balance cut triples, `φ = 1` / `ε < 0.25` simplification, "most balanced" criterion, Algorithm 3 (`alg:imperfect-balance-3`), and Proposition `P:snow` |
| `Papers.arxiv_2603_18347.PathExample` | 20-vertex path example of Section 4.2 (Figure `F:brainstorm`) |
| `Papers.arxiv_2603_18347.Witnesses` | Concrete non-degenerate intended-domain witnesses jointly inhabiting all main theorem hypotheses |

## Source-to-Lean Mapping

All declarations live in `namespace Papers.arxiv_2603_18347`.

| Source item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| §2 (L75–76, Eq. `E:popdev`): ideal population `I`, connected district plans, strict/closed balance | `regionPop`, `idealPop`, `popDev`, `IsConnectedPartition`, `IsBalancedPlan`, `IsStrictBalancedPlan`, `IsExactPlan`, `IsStrictBalancedPlan.toIsBalancedPlan`, `isExactPlan_iff_isBalancedPlan_zero` |
| §2 (L78–80): spanning-tree distribution `Prob(P) ~ ∏ ST(Dᵢ)` | `spanningTreeWeight`, `exactPlans`, `spanningTreeDistPMF`, `spanningTreeDistPMF_apply` |
| §3 (L86–88): valid cut edges and complete cuttability (`k - 1` valid cut edges) | `IsValidExactCutEdge`, `IsValidExactCutEdgeTop`, `IsCompletelyCuttable`, `isCompletelyCuttable_iff_card_validExactCutEdges` |
| §3 (`alg:perfect-balance-0`, L93–110): Complete Cut rejection sampler | `rejectionLoopWeight`, `rejectionLoopWeight_eq_uniformOfFinset`, `completeCutPMF`, `completeCutPMF_eq_rejectionLoop`, `completeCutPMF_support_isExactPlan` |
| §3 Proposition 1 (L116–124): `Prob(P) ~ ST(G/P) · ∏ ST(Dᵢ)` | `quotientMultigraph`, `quotientSpanningTreeCount`, `card_completelyCuttableTrees_inducing_plan`, `completeCutPMF_apply_eq`, `completeCutPMF_proportional` |
| §4.1 (`alg:perfect-balance-1`, L173–211): Make all possible cuts simultaneously | `bonsaiStepProb`, `bonsaiStepProb_eq_rejectionLoop`, `bonsaiStepProb_eq_formula`, `bonsaiAllCutsProb` |
| §4.1 (`alg:perfect-balance-2`, L215–268): Single-cut Bonsai with subtree reuse & equivalence with Algorithm 1 for any selector | `ExactCutSelector`, `allValidCutsPartition_eq_biUnion_of_single_cut`, `bonsaiSingleCutProb`, `bonsaiSingleCutTopProb`, `bonsaiSingleCutTopProb_eq_bonsaiAllCutsProb` |
| §4.2 (L328–345, Eq. `define-delta`): tolerance multiplier `1 ≤ φ(n) ≤ n` & valid imperfect cut triples | `IsToleranceMultiplier`, `isToleranceMultiplier_one`, `isToleranceMultiplier_id`, `ImperfectCutTriple`, `IsValidImperfectCutTriple`, `validImperfectCutTriples` |
| §4.2 (`alg:imperfect-balance-3`, L352–396): Bonsai with imperfect population balance & output soundness | `ImperfectCutSelector`, `uniformImperfectCutSelector`, `bonsaiImperfectProb`, `bonsaiImperfectTopProb`, `bonsaiImperfectTopProb_pos_isBalancedPlan` |
| §4.2 (L398): "most balanced" lexicographic criterion minimizing `\|k₁ - k₂\|` then `max(δ₁, δ₂)` | `tripleCountDiff`, `tripleMaxDev`, `IsMostBalancedTriple` |
| §4.2 (L400): `φ = 1`, `ε < 0.25` unique-count & rounding simplification | `eq_round_of_popDev_le`, `unique_count_of_popDev_le`, `sum_eq_of_popDev_le_third`, `unique_imperfectCutTriple_of_phi_one` |
| §4.2 Example & Fig. `F:brainstorm` (L404–406): 20-vertex path (`9`/`11` pop, `k = 20`, `ε = 0.1`) | `path20`, `path20Pop`, `path20_idealPop`, `path20_unique_balancedPlan`, `path20_e2_unique_mostBalanced`, `path20_e2_unpartitionable`, `path20_e1_valid_and_partitionable` |
| §4.2 Proposition `P:snow` (L416–426): full-support reachability of every valid plan (in any splitting order) under `φ(n) = n` | `BinarySplittingTree`, `exists_binarySplittingTree_of_connectedPartition`, `popDev_biUnion_le_card_mul`, `bonsaiImperfectProb_pos_along_order`, `bonsaiImperfectTopProb_pos_of_isBalancedPlan`, `bonsaiImperfectTopProb_pos_of_isStrictBalancedPlan` |
| App. A (L711–730): laminar splitting orders, quotient split counts `C(A)`, 2- & 3-part formulas, `Ω(S) = ST₀(S)/ST₊(S)` | `IsSplittingOrder`, `splittingOrders`, `splitsOf`, `nontrivialCollectionsOf`, `splitQuotientCount`, `quotientSpanningTreeCount_pair`, `quotientSpanningTreeCount_triple`, `unsplittableOdds` |
| App. A Proposition `P:P2` (L732–738): exact sampling distribution of Algorithm 1 | `splittingOrderWeight`, `bonsaiAllCutsProb_eq_splittingOrder_sum` |
| App. A Example (L741–770): 4-district chain telescoping product `P₁ P₂ P₃` & edge factorization | `fourDistrictChain`, `appendixA_fourDistrict_stepProbs`, `appendixA_fourDistrict_edgeFactorization` |
| Joint non-vacuity witnesses (`K₄` exact `k = 2`, `K₄` Appendix A `k = 4`, `path20` imperfect `k = 20`) | `uniformExactCutSelector`, `completelyCuttableTrees_nonempty_of_isExactPlan`, `witness_K4_exact`, `witness_K4_appendixA`, `witness_path20_imperfect` |

## Upstream Carriers Reused

- **`Mathlib`**: `SimpleGraph`, `SimpleGraph.IsTree`, `SimpleGraph.IsAcyclic`, `SimpleGraph.deleteEdges`, `SimpleGraph.pathGraph`, `SimpleGraph.isTree_pathGraph`, `Graph`, `Graph.restrict`, `Graph.IsLink`, `round`, `PMF`.
- **`PaperLib`**: `PaperLib.Combinatorics.Graph.Tree` (`Graph.IsTree`, `Graph.IsSpanningTree`, `Graph.Connected.exists_isSpanningTree`, `Graph.isTree_iff_connected_and_ncard_vertexSet_eq`, `Graph.IsTree.simple`).
- **`Cslib`**: `Cslib.Probability.PMF` (`Cslib.Probability.PMF.uniformOfFinset`, `Cslib.Probability.PMF.mem_support_uniformOfFinset_iff`).
- **`CslibFrontier`**: `CslibFrontier.Foundations.Combinatorics.SimpleGraph.MinimumSpanningTree` (`SimpleGraph.IsSpanningTree`).
