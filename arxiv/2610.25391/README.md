# Rapid Mixing for Sampling Colorings of Random Graphs up to Tree Uniqueness Threshold (`arXiv:2610.25391v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Zhidan Li and Kuan Yang, *"Rapid Mixing for Sampling Colorings of Random Graphs up to Tree Uniqueness Threshold"* (`arXiv:2610.25391v2`, 2026).

All formalizable compiled definitions, lemmas, propositions, theorems, corollaries, and proofs in `arXiv:2610.25391v2` are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`, zero external megatheorems, and zero edits to `PaperLib/`. All declarations reside strictly in `namespace Papers.arxiv_2610_25391`.

## Source & Attribution

- **Title**: *Rapid Mixing for Sampling Colorings of Random Graphs up to Tree Uniqueness Threshold*
- **Author(s)**: Zhidan Li, Kuan Yang
- **Copyright**: Copyright © 2026 Zhidan Li, Kuan Yang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.25391 (`arXiv:2610.25391v2`); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

None.

## Scope & Canonical Infrastructure

- **Canonical carriers reused**: `SimpleGraph`, `SimpleGraph.Subgraph`, `SimpleGraph.Connected`, `SimpleGraph.IsTree`, `BinomialRandomGraph`, `ProbabilityTheory.poissonPMF`, `MeasureTheory.Measure`, and `Mathlib` matrices/eigenvalues alongside `PaperLib` modules (`SimpleCycle`, `Cayley`, `CycleSpace`, `Degeneracy`, `PendantPruning`, `Recoloring`, `TreeMeasure`, `BinomialRandomGraph.{Basic,Correlation}`, `Bennett`, `MonotoneCoupling`, `FiniteMixing`, `RelaxationTime`) and `TauCeti` Poisson/product-measure primitives (`CommonPrefix`, `Bind`, `Poisson.{Basic,SizeBias}`, `InfinitePi`).
- **Expository sections**: Section 1.2 (*Discussion*: remarks on fewer than $d$ colors and deterministic approximate counting), Section 1.3 (*Organization of this paper*), and the AI disclosure paragraph contain no formal theorem/lemma statements; the Section 1.1 sharpness remark on `thm:coupling-independence` and `cor:spectral-independence` is formalized via `independence_lower_bounds`.

## Key Results

| Source label (`arXiv:2610.25391v2`) | Main Lean declaration(s) in `Papers.arxiv_2610_25391` | Module |
| :--- | :--- | :--- |
| `thm:rapid-mixing` (`section/introduction.tex:40`, `section/rapid-mixing.tex:815`) | `rapid_mixing`, `rapid_mixing_deterministic`, `uniformListColoringDist_hasSingleSiteConnectedSupport` | `RapidMixing` |
| `def:coupling-independence` (`section/introduction.tex:75`), `IsSpectrallyIndependent` (`section/introduction.tex:59`) | `IsCouplingIndependent`, `couplingIndep`, `IsSpectrallyIndependent`, `isSpectrallyIndependent_of_isCouplingIndependent` | `CouplingSpectral` |
| `thm:coupling-independence` (`section/introduction.tex:92`), `cor:spectral-independence` (`section/introduction.tex:102`) | `coupling_independence`, `spectral_independence`, `many_good_nodes_to_boundary` (`lem:many-good-nodes-to-boundary`) | `CouplingIndependence` |
| `lem:locally-tree-or-unicyclic` (`section/random-graph-property.tex:15`), `lem:two-surplus-tree-probability` (`:23`), `lem:joint-degree-bound` (`:88`) | `locally_tree_or_unicyclic_tendsto`, `two_surplus_tree_probability`, `joint_degree_bound` | `RandomGraphLocality` |
| `lem:high-degree-small-occupancy` (`section/random-graph-property.tex:79`) | `high_degree_small_occupancy_tendsto` | `HighDegOccupancy` |
| `def:strong-spatial-mixing` (`section/coupling-independence.tex:12`), `def:total-influence-decay` (`:20`), `prop:SSM-TID-on-tree` (`:29`), `lem:CLMM-list-coloring-extension` (`appendix/CLMM-clarification.tex:5`) | `HasStrongSpatialMixing`, `HasTotalInfluenceDecay`, `tree_coloring_ssm_and_tid`, `tree_list_coloring_ssm_and_tid`, `unpinned_tree_ssm`, `unpinned_tree_tid` | `TreeSSMDefs`, `TreeSSM`, `TreeSSMTID` |
| `cor:local-TID-on-tree` (`section/coupling-independence.tex:80`), `eq:local-decay-parameter` | `local_tid_on_tree`, `cor_local_tid_on_tree`, `local_decay_parameter_le` | `LocalTID`, `LocalTIDScales`, `LocalTIDEmbedding` |
| `lem:Wasserstein-distance-recursive-bound` (`section/coupling-independence.tex:259`) | `wasserstein_distance_recursive_bound` | `WassersteinRecursion` |
| `lem:rerooting` (`section/coupling-independence.tex:350`), `prop:decomposed-message-property` (`:590`) | `treeMessage_reroot_le`, `treeMessage_le_add_mul`, `treeMessage_le_div`, `prop_decomposed_message_property` | `TreeMessage`, `TreeMessageReroot`, `ContractedTree` |
| `lem:CI-by-local-message` (`section/coupling-independence.tex:422`), `eq:strong-CI-by-local-message`, `eq:bad-component-message-expansion` | `local_ci_by_local_message` | `LocalCI` |
| `lem:message-estimation` (`section/coupling-independence.tex:660`), `eq:tree-message-joint-tail`, `eq:unicyclic-message-joint-tail` | `message_estimation`, `prob_treeBallEvent_localTreeMsgY_gt_le`, `prob_unicyclicCoreEvent_localTreeMsgY_gt_le` | `ExplorationCoupling`, `TreeBallMessageTail`, `MessageEstimation` |
| `prop:GWT-message-well-definedness-finiteness` (`section/coupling-independence.tex:704`) | `gwTree_message_well_definedness_finiteness` | `GWTreeMessageWellDefined` |
| `prop:independence-lower-bounds` (`section/coupling-independence.tex:1468`) | `spectralIndep`, `independence_lower_bounds`, `decorated_path_exists_whp` | `DecoratedPathGraph`, `DecoratedPathEnum`, `DecoratedPathMoment`, `IndependenceLowerBounds` |
| `lem:list-recoloring-connectivity` (`section/rapid-mixing.tex:10`) | `exists_and_isRecoloringConnected_of_degeneracy` | `DegeneracyRecoloring` |
| `lem:Markov-chain-comparison` (`section/rapid-mixing.tex:109`), `lem:relaxation-time-to-mixing-time` (`:120`), `fact:tensor-product-entropic-factoriation` (`:136`), `rem:variance-tensorization` (`:140`) | `markov_chain_comparison`, `relaxationTime_glauberTransition_le`, `relaxation_time_to_mixing_time`, `tensor_product_entropic_factorization`, `tensor_product_variance_factorization` | `MarkovComparison` |
| `lem:marginal-boundedness-to-entropic-factorization` (`section/rapid-mixing.tex:155`), `thm:entropic-factorization` (`:192`), `prop:entropic-factorization-to-relaxation-time` (`:214`) | `entropic_factorization_of_isMarginallyBounded`, `exists_block_entropic_factorization`, `block_entropic_factorization_remark`, `discRelaxationTime_le_of_entropic_factorization` | `EntropicContraction`, `EntropicFactorization`, `BlockEntropic` |
| `lem:buffered-percolation` (`section/rapid-mixing.tex:236`) | `buffered_percolation`, `buffered_percolation_good_prob_ge` | `BufferedPercolation`, `BufferedPercolationMain` |
| `prop:marginal-lower-bound` (`section/rapid-mixing.tex:376`), `cor:buffered-conditional-connectivity` (`:434`), `prop:buffered-distribution-spectral-independence` (`:482`) | `buffered_extension_and_marginal_lower_bound`, `buffered_marginal_boundedness`, `buffered_conditional_connectivity`, `buffered_distribution_spectral_independence` | `BufferedMarginals`, `BufferedPercolation` |
| `lem:small-block` (`section/rapid-mixing.tex:503`), `prop:buffered-entropic-factorization` (`:549`) | `small_block_size_bound`, `buffered_entropic_factorization`, `buffered_entropic_factorization_rpow_le`, `buffered_entropic_factorization_high_prob` | `SmallBlockEntropic`, `SmallBlockEntropicMain` |
| `lem:block-operator-spectral-gap` (`section/rapid-mixing.tex:628`), `prop:single-block-relaxation-time` (`:687`) | `block_operator_spectral_gap`, `block_operator_relaxation_time_le`, `single_block_relaxation_time` | `BlockComparison`, `SingleBlockPoincare` |
| `lem:Poisson-inequality` (`appendix/Poisson-estimation.tex:5`), `lem:population-moment` (`:79`), `prop:moments-block-random-variable` (`:175`), `prop:block-message-bound` (`:278`) | `poisson_inequality_moments`, `population_lp_le`, `exists_pos_integrable_exp_blockVarLaw`, `moments_block_random_variable`, `blockBoundMatrix_spectralRadius_lt_one`, `block_message_bound` | `PoissonGW`, `GWBlockTree`, `GWBlockMessageMajorant`, `GWBlockMessageLp`, `GWBlockMessage`, `GWTreeMessageDefs`, `GWTreeMessageCoupling`, `GWTreeMessageBound` |

## Module Map (54 Modules)

### Core Graph, Coloring, and Spin Primitives
- `GraphBalls`: graph closed balls, spheres, closed neighborhoods, and harmonic-sum bounds.
- `ColoringCore`: list-coloring instances, proper list colorings, `FeasibleListInstance`, uniform distributions, and conditional marginals (`section/notation.tex`).
- `TreeOrUnicyclic`: tree-or-unicyclic graph characterization, cyclomatic bounds, and path–ball intersection bounds.
- `DegeneracyRecoloring`: degeneracy orderings, greedy list-coloring existence, and recoloring graph connectivity (`lem:list-recoloring-connectivity`).
- `SpinPrimitives`: pinning masses, conditional and marginal spin distributions, expectation, variance, entropy, and heat-bath operators.
- `CouplingSpectral`: Hamming `Wasserstein-1` distance, coupling independence, influence matrix, and spectral independence (`def:coupling-independence`, `prop:buffered-distribution-spectral-independence`).
- `WassersteinCouplingHelpers`: Wasserstein-1 coupling glue and list-coloring conditioning bridges.

### Tree Strong Spatial Mixing, Total Influence Decay, and Local Messages
- `TreePaths`: rooted tree paths, children, descendants, and subtree decompositions.
- `TreeMessage`: marked-tree message-passing recursion and bad-component expansions (`eq:message-passing-recursion`, `eq:bad-component-message-expansion`).
- `TreeMessageReroot`: rerooting and decomposed message bounds (`lem:rerooting`, `prop:decomposed-message-property`).
- `TreeSSMDefs`: `HasStrongSpatialMixing`, `HasTotalInfluenceDecay`, and unpinned tree TID bounds.
- `TreeRecursion`: exact tree-coloring marginal recursion, feasibility, and marginal lower bounds.
- `TreeFisherRao`: Fisher–Rao Jacobian contraction and tree path covariance decay.
- `TreeSSM`: unpinned multi-boundary strong spatial mixing on trees.
- `RefinedTreeSSM`: refined `q`-independent strong spatial mixing on trees.
- `TreeSSMTID`: strong spatial mixing and total influence decay on forests and trees (`prop:SSM-TID-on-tree`, `lem:CLMM-list-coloring-extension`).
- `LocalTID`: refined `q`-independent tree total influence decay parameters and subtree TID bounds.
- `LocalTIDScales`: local tree scales, decay parameter inequalities, and ball-conditioning helpers (`eq:local-decay-parameter`).
- `LocalTIDEmbedding`: embedding of tree-like local balls for `cor:local-TID-on-tree`.
- `WassersteinRecursion`: recursive Wasserstein-1 coupling bound on tree-like neighborhoods (`lem:Wasserstein-distance-recursive-bound`).
- `ContractedTree`: contracted tree construction on tree-or-unicyclic neighborhoods and `prop:decomposed-message-property`.
- `LocalCI`: coupling independence controlled by local marked-tree messages (`lem:CI-by-local-message`, `eq:strong-CI-by-local-message`).

### Random Graphs, Galton–Watson Message Tails, Coupling Independence, and Lower Bounds
- `RandomGraphDefs`: `G(n, d/n)` edge probabilities, cutoffs `erL` and `erCutoffD`, high-degree vertices, and local events (`sec:random-graph-property`).
- `RandomGraphLocality`: two-surplus probability, local tree-or-unicyclic event, and joint degree moment bounds (`lem:locally-tree-or-unicyclic`, `lem:two-surplus-tree-probability`, `lem:joint-degree-bound`).
- `HighDegOccupancy`: small occupancy of high-degree vertices along long paths (`lem:high-degree-small-occupancy`).
- `PoissonGW`: Poisson concentration, conditional moments, and heterogeneous Galton–Watson population moments (`lem:Poisson-inequality`, `lem:population-moment`).
- `GWBlockTree`: block-tree decomposition and block offspring exponential moments (`prop:moments-block-random-variable`).
- `GWBlockMessageMajorant`: block-tree residual series and power-series majorants (`prop:block-message-bound`).
- `GWBlockMessageLp`: spectral radius `< 1` for the block-bound matrix and uniform `L^P` bounds.
- `GWBlockMessage`: block-tree message exponential moment bounds (`prop:block-message-bound`).
- `GWTreeMessageDefs`: marked Galton–Watson and block-tree message definitions and depth splitting.
- `GWTreeMessageCoupling`: coupling of marked Galton–Watson trees to block trees.
- `GWTreeMessageBound`: exponential moment bounds for block-tree messages.
- `GWTreeMessageWellDefined`: well-definedness and finite exponential moments of `X` and `Y` (`prop:GWT-message-well-definedness-finiteness`).
- `ExplorationCoupling`: `Binomial ⪯ Poisson` domination and adaptive BFS exploration coupling for tree and unicyclic neighborhoods.
- `TreeBallMessageTail`: local tree-ball events, compound-Poisson MGF bounds, and tree-ball message tails (`eq:tree-message-joint-tail`).
- `MessageEstimation`: unicyclic core events and full local message estimation (`lem:message-estimation`, `eq:unicyclic-message-joint-tail`).
- `CouplingIndependence`: high-probability `O(log n)` coupling and spectral independence (`lem:many-good-nodes-to-boundary`, `thm:coupling-independence`, `cor:spectral-independence`).
- `DecoratedPathGraph`: canonical decorated paths and overlap geometry.
- `DecoratedPathEnum`: exact enumeration and first-moment count of decorated paths.
- `DecoratedPathMoment`: second-moment existence whp of isolated decorated paths and global `q`-colorability.
- `IndependenceLowerBounds`: spectral independence constant `spectralIndep` and `Ω(log n)` lower bounds (`prop:independence-lower-bounds`).

### Glauber Dynamics, Buffered Factorization, and Rapid Mixing
- `MarkovComparison`: Dirichlet forms, relaxation/mixing times, Glauber transition kernel, Markov chain comparison, and product tensorization (`lem:Markov-chain-comparison`, `lem:relaxation-time-to-mixing-time`, `fact:tensor-product-entropic-factoriation`, `rem:variance-tensorization`).
- `EntropicContraction`: one-step entropy contraction from spectral independence.
- `EntropicFactorization`: entropic factorization from spectral independence and marginal boundedness (`lem:marginal-boundedness-to-entropic-factorization`).
- `BlockEntropic`: block entropic factorization and spectral gap (`thm:entropic-factorization`, `prop:entropic-factorization-to-relaxation-time`).
- `BufferedMarginals`: high-degree buffers, extension property, marginal lower bounds, conditional connectivity, and marginal spectral independence (`cor:buffered-conditional-connectivity`, `prop:buffered-distribution-spectral-independence`).
- `BufferedPercolation`: buffered isolated vertex lower bound, `prop:marginal-lower-bound`, and percolation joint measure.
- `BufferedPercolationMain`: full buffered percolation lemma (`lem:buffered-percolation`).
- `SmallBlockEntropic`: small-block conditional tail bound (`lem:small-block`).
- `SmallBlockEntropicMain`: buffered single-site entropic factorization (`prop:buffered-entropic-factorization`).
- `BlockComparison`: block operator variance/Dirichlet-energy decomposition and spectral gap (`lem:block-operator-spectral-gap`).
- `SingleBlockPoincare`: single-block conditional support connectivity and Poincaré relaxation-time bound (`prop:single-block-relaxation-time`).
- `RapidMixing`: global single-site support connectivity, deterministic polynomial mixing, and main theorem `rapid_mixing` (`thm:rapid-mixing`).
