# Identification of Nonlinear Acyclic Networks in Continuous Time from Nonzero Initial Conditions and Full Excitations

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of continuous-time identifiability conditions and derivative-based dictionary regression algorithms for nonlinear acyclic networks.

## Source & Attribution

- **Title**: *Identification of Nonlinear Acyclic Networks in Continuous Time from Nonzero Initial Conditions and Full Excitations*
- **Authors**: Ramachandran Anantharaman, Renato Vizuete, Julien M. Hendrickx, and Alexandre Mauroy
- **Copyright**: Copyright © 2026 the author(s), retained under the Creative Commons Attribution 4.0 International license (no separate verbatim copyright line appears in `main.tex`).
- **Source**: [https://arxiv.org/abs/2603.03943](https://arxiv.org/abs/2603.03943) (`arXiv:2603.03943v2`; staged source `main.tex`, dated `2026-09-28` in `SOURCE_LICENSE.txt`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0), [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Both the original preprint and this adaptation are provided as-is without warranties of any kind (see Section 5 of the CC BY 4.0 Legal Code, [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2603_03943.lean`, `Papers/arxiv_2603_03943/*.lean`, and `Papers/arxiv_2603_03943/README.md`) is an AI-generated adapted work that translates and formally proves the mathematical definitions, identifiability theorems, recovery algorithms, and noiseless numerical benchmarks from the source LaTeX preprint in Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All Lean declarations in `Papers.arxiv_2603_03943` are proved with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), built over `Mathlib`, `TauCeti`, and reusable graph/least-squares modules in `PaperLib`.

- **Covered**:
  - Continuous-time nonlinear network ODE system $\dot{x}_i = \sum_{j \in \mathcal{N}_i} f_{i,j}(x_j) + u_i$, unique global trajectory operator via well-founded recursion on finite DAGs, entire real-analyticity and joint $C^\infty$ smoothness, ancestor localization, vertex-removal trajectory invariance, parametric differentiation under the integral sign, output measurement matrix $C \in \{0,1\}^{p \times n}$, and edge/network identifiability predicates (Section 2).
  - Analytic function classes $\mathcal{F}_Z$ (`IsZeroAnalytic`) and $\mathcal{F}_{Z,NL}$ (`IsPureNonlinearAnalytic`), shift-invariance / one-function identifiability (`Lemma 1`), path-graph identifiability (`Proposition 1`), and oriented-tree identifiability (`Theorem 1`) across general excitations, zero initial conditions with constant inputs, and multiple initial conditions with zero inputs (Section 3), plus non-path oriented tree (`inStar 2`) and 3-node path benchmarks.
  - Linear superposition non-identifiability counterexample on the 4-node diamond DAG, vertex-removal reduction (`Lemma 2` and Appendix proof), and general DAG identifiability in $\mathcal{F}_{Z,NL}$ (`Theorem 2`, Section 4).
  - Finite dictionary regression (`Assumption 3`), Vandermonde nonsingularity, sequential multi-step path/tree identification (`Algorithm 1`), triangle/diamond/parallel-bridge/bridge+chord/equal-length parallel-chain second- and higher-order derivative formulas and joint recovery (`Algorithm 2`), and exact noiseless coefficient recovery for Numerical Examples 1 and 2 (Sections 5.1–5.3).
- **Explicit standing hypotheses & unformalized empirical experiments**:
  - Bidirectional sink-measurement necessity (`isNetworkIdentifiable*_isOrientedTree_iff` and `isNetworkIdentifiable*_isAcyclic_iff`) makes explicit `[Nontrivial V]` (`|V| ≥ 2`, excluding edgeless 1-node graphs) and weak connectivity (`D.toSimpleGraphInclusive.Connected`, stated in Section 2); sufficiency holds unconditionally on all finite oriented trees and finite DAGs.
  - Sections 1 (Introduction) and 6 (Conclusions) are informal discussion prose.
  - Empirical Monte Carlo simulations with uniform random sampling over `[-1, 1]`, additive Gaussian measurement noise, discrete-time sampling grids, Savitzky–Golay finite-difference filtering, and empirical RMSE Tables 1–2 (Sections 5.3.1–5.3.2) are outside this deterministic formalization.

## Module Architecture & Section Correspondence

| Source Location (`main.tex`) | Lean Module | Key Formalized Contents |
|:--- |:--- |:--- |
| Section 2, 3, 4 (DAG infrastructure) | `Papers.arxiv_2603_03943.AcyclicDigraphOps` | `inNeighborFinset`, `wellFounded_transGen_adj`, `HasUniquePath`, `exists_inNeighbor_hasUniquePath`, `removeVertex`, `exists_directedPathFromTo_sink_of_adj`, `isAcyclic_orientedPath` |
| Section 2 (`\mathcal{F}_Z`), 3 (`Lemma 1`), 4 (`\mathcal{F}_{Z,NL}`) | `Papers.arxiv_2603_03943.AnalyticClasses` | `IsZeroAnalytic`, `IsPureNonlinearAnalytic`, `analyticOnNhd_primitive_zero`, `eqOn_of_comp_add_eq`, `identification_one_function`, `eq_of_comp_add_mul_eq_nonneg` |
| Section 2, Appendix Leibniz rules | `Papers.arxiv_2603_03943.NetworkDynamics` | `IsNetworkSolution`, `networkTrajectory`, `eq_networkTrajectory_of_isNetworkSolution`, `edgeIntegralPart`, `analyticOnNhd_networkTrajectory`, `contDiff_networkTrajectory_constInput`, `IsMeasurementMatrix`, `MeasuredFunctions`, `IsValidEdgeFamily`, `IsEdgeIdentifiable`, `IsNetworkIdentifiable`, `not_isNetworkIdentifiable_of_unmeasured_sink` |
| Section 3, `Proposition 1`, `Theorem 1` | `Papers.arxiv_2603_03943.TreesIdentifiability` | `exists_isSource_and_isSink_of_isAcyclic`, `isNetworkIdentifiable_orientedPath_iff`, `networkTrajectory_orientedPath_eq_of_isOrientedTree`, `isNetworkIdentifiable_of_isOrientedTree`, `isNetworkIdentifiable_isOrientedTree_iff`, `ex1TreeEdges`, `inStar2Edges` |
| Section 4, Appendix (`Lemma 2`, `Theorem 2`) | `Papers.arxiv_2603_03943.DagsIdentifiability` | `diamondDigraph`, `diamondDigraph_linear_shift_eq`, `not_isNetworkIdentifiable_diamondDigraph_isZeroAnalytic`, `removal_node_constInput`, `zeroICConstInput_propagate_inNeighbor`, `multiICZeroInput_propagate_inNeighbor`, `isNetworkIdentifiable_isAcyclic_iff`, `ex2Edges` |
| Section 5 (`Assumption 3`, higher-order derivatives) | `Papers.arxiv_2603_03943.DictionaryRegression` | `dictComb`, `dictDesignMatrix`, `isLeastSquaresSol_dictDesignMatrix_iff`, `eq_of_isLeastSquaresSol_dictDesignMatrix`, `pinv_dictDesignMatrix_eq_of_injective`, `monomialDict_mulVecLin_injective`, `iteratedDeriv_comp_sub_eq_of_eq_lt`, `iteratedDeriv_networkTrajectory_zeroInput_sub_eq` |
| Section 5.1 (`Algorithm 1`) & Section 5.3.1 (`Example 1`) | `Papers.arxiv_2603_03943.PathAlgorithms` | `orientedPath_four_step1_recovery`–`step3_recovery`, `tailEdges`, `orientedPath_alg_iteratedDeriv_diff`, `orientedPath_alg_step_recovery`, `orientedTree_path_alg_iteratedDeriv`, `ex1_step1_recovery`, `ex1_step2_recovery` |
| Section 5.2 (`Algorithm 2`) & Section 5.3.2 (`Example 2`) | `Papers.arxiv_2603_03943.DagAlgorithms` | `triangleDigraph_iteratedDeriv_two_zero`, `diamondDigraph_iteratedDeriv_two_three_zero`, `parallelBridgeDigraph`, `bridgeDesignMatrix`, `parallelBridge_step2_joint_recovery`, `bridgeChord_iteratedDeriv_two_three_zero`, `parallelChainsDigraph`, `parallelChains_source_joint_recovery`, `ex2_step1_recovery`, `ex2_step2_joint_recovery` |
| Umbrella re-export | `Papers.arxiv_2603_03943` | Publicly imports all eight submodules above |

## Build & Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2603_03943'
```
