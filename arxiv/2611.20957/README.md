# Branch-and-Cut for Maximum $k$-Independent Sets with Spectral Bounds (`arXiv:2611.20957v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical foundations, valid inequalities, spectral bounds, graph reductions, and branch-and-cut correctness proofs from Aida Abiad, Julian Golak, and Arne Schulz, *"Branch-and-Cut for Maximum $k$-Independent Sets with Spectral Bounds"* (`arXiv:2611.20957v1`).

## Scope

- **Scope**: Formalizes all mathematical definitions, formulations, algorithms, propositions, theorems, analytical remarks, and illustrative counterexamples in **Sections 2–5** of `arXiv:2611.20957v1` (`main.tex`, lines 91–682). **Sections 6–7** (computational results and conclusion) and **Appendices A–B** (benchmark tables comparing formulations and cut-configuration ablations) consist exclusively of empirical C++/CPLEX experimental evaluations and are outside the mathematical formalization scope.

## Source & Attribution

- **Title**: Branch-and-Cut for Maximum $k$-Independent Sets with Spectral Bounds
- **Author(s)**: Aida Abiad, Julian Golak, Arne Schulz
- **Copyright**: Copyright © 2026 Aida Abiad, Julian Golak, Arne Schulz (retained under the Creative Commons Attribution 4.0 International license; no separate copyright line was supplied in `main.tex`).
- **Source**: [https://arxiv.org/abs/2611.20957](https://arxiv.org/abs/2611.20957) (`arXiv:2611.20957v1`, submitted 2026-11-16).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — canonical license: [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/), legalcode: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: The source material and this adapted formalization are provided *as-is* without warranties of any kind (see CC BY 4.0 Section 5 at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules, `Papers/arxiv-2611.20957.lean`, and `README.md` are an AI-generated formalization adapted from the source preprint (modifications by Formal Papers: mathematical definitions, propositions, theorems, algorithms, and proofs translated and formalized in Lean 4). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview & Source Correspondence

Supporting spectral graph theory (real adjacency inertia Cauchy interlacing and interval certification, Haemers/Godsil–Newman/Harant–Richter ratio bounds for arbitrary graphs $G \neq \bot$, and isolated-vertex decomposition) lives in `PaperLib.Combinatorics.SpectralGraph.RatioIndependence`. Paper-specific modules under `Papers.«arxiv-2611.20957»` map one-to-one onto Sections 2–5:

| Paper Section / Labels | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 2–2.1 (`eq:power-clique-equivalence`, `obj`–`Con5`, `objN`–`ConN5`, `prop:fixed-size-exactness`, `eq:y-bounded-by-z`, `ConN3`) | `Papers.«arxiv-2611.20957».Formulation` | `auxGraph`, `distIndepNum_eq_cliqueNum_auxGraph`, `MartinsDFFeasible`, `FixedSizeLPFeasible`, `FixedSizeIntFeasible`, `fixedSizeIntFeasible_iff`, `fixedSizeLPFeasible_zero_le_and_le_z`, `FixedSizeNoZIntFeasible`, `FixedSizeImplIntFeasible` |
| Sec. 2.2 (`Alg:GR`, `prop:peeling`, `fig:E1`, bridge example) | `Papers.«arxiv-2611.20957».Reduction` | `IsQTrussSubgraph`, `qTruss`, `PeelingStep`, `algGRRun`, `eq_qTruss_of_reflTransGen_of_terminal`, `cliqueSubgraph_le_qTruss`, `qTruss_anti`, `figE1Graph`, `twoTrianglesBridge` |
| Sec. 3 (`eq:rank-certificate`, `prop:z-scaling`, `pi`/`ac`, `prop:rank-lifting`, `cvi`, `SPcut`, `eq:path-parity-cuts`, `fig:SP`) | `Papers.«arxiv-2611.20957».CombinatorialCuts` | `ValidForCliques`, `ValidScaledCut`, `rank_certificate_iff`, `validScaledCut_of_validForCliques`, `anticlique_validScaledCut`, `HasBoundedPredDeg`, `rankLifting_validScaledCut`, `card_inter_support_le_two_of_isChordless`, `spCut_validScaledCut`, `evenSupport_validScaledCut`, `oddSupport_validScaledCut` |
| Sec. 4.1 (`thm:inertia_bound`, `thm:haemers_bound`, `thm:godsil_newman_bound`, `thm:harant_richter_bound`, `eq:spectral-qmax`, `eq:certified-inertia`, `eq:certified-ratio-bounds`) | `Papers.«arxiv-2611.20957».SpectralBounds` | `gkIsolatedVertices`, `haemersBound`, `godsilNewmanBound`, `harantRichterBound`, `regular_bounds_eq_hoffman`, `spectralQMax`, `distIndepNum_le_spectralQMax`, `certifiedInertiaBound`, `indepNum_le_floor_inf'_certified`, `matching1000_uncertified_counterexample` |
| Sec. 4.2–4.3 (`sb`, `sb-cut`, `sb-cut-scaled`, `prop:nonselected-validity`, `nsv-scaled`, `nsv`, `nsv-legacy`) | `Papers.«arxiv-2611.20957».SpectralCuts` | `spectralRankBound`, `spectralRankCut_validScaledCut`, `adjInertiaBound_cycleGraph_five`, `compl_cycleGraph_five_chromaticNumber`, `c5Apex_heuristic_skip_witness`, `spectralRankBound_mono`, `safe_scaled_pruning`, `spectralRankLifting_validScaledCut`, `nonselected_validity`, `nonselected_unscaled_valid`, `restricted_bound_insufficient_witness`, `nsv_legacy_redundant`, `c5Apex_nsv_violation_witness` |
| Sec. 5 (`thm:framework-correctness`, cut reuse & zero-extension) | `Papers.«arxiv-2611.20957».SequentialFramework` | `zeroExtendSubgraph`, `fixedSizeIntFeasible_zeroExtendSubgraph`, `validScaledCut_qTruss_spanningCoe_of_le`, `spCut_validScaledCut_subgraph_coe`, `nsvScaledCut_target_dependence_witness`, `SubproblemIntFeasible`, `subproblem_optimality`, `sequentialScan`, `framework_correctness`, `framework_correctness_canonical`, `pathGraph_four_two_sequentialScan` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.«arxiv-2611.20957»'
```
