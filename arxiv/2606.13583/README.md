# Testing Bipartiteness in Logarithmic Rounds (`arXiv:2606.13583`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

A complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of Yumou Fei and Ronitt Rubinfeld,
*"Testing Bipartiteness in Logarithmic Rounds"* (`arXiv:2606.13583v1`), proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Testing Bipartiteness in Logarithmic Rounds*
- **Author(s)**: Yumou Fei, Ronitt Rubinfeld
- **Copyright**: Copyright © 2026 Yumou Fei, Ronitt Rubinfeld (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.13583v1 (`arXiv:2606.13583v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Libraries Reused

This formalization builds directly on canonical carriers and theorems from `Mathlib`, `TauCeti`,
`Cslib`, and `CslibFrontier`:

- **Goemans–Williamson Gaussian hyperplane rounding**:
  `CslibFrontier.Algorithms.Lean.MaxCut.GoemansWilliamson` (`hyperplaneSide`, `cutValue`,
  `stdGaussian`, `expected_cutValue_hyperplane`) paired with Gram factorization from
  `TauCeti.Analysis.Matrix.GramFactorization` (`exists_gram_of_posSemidef`).
- **Weighted cuts & multigraphs**: `Cslib.WeightedCut` (`IsMultigraph`, `rowDeg`,
  `totalDoubledWeight`, `cutWeight`).
- **Probability & statistical distance**: `Cslib.Probability.PMF` (`uniformOfFintype`),
  `Cslib.Probability.StatisticalDistance` (`PMF.dist_eq`), `CslibFrontier.Probability.IID`
  (`iid`), `CslibFrontier.Probability.PMF.{Uniform,Event,ToReal}`.
- **Multi-pass streaming model**: `CslibFrontier.Computability.Streaming.MultiPass`
  (`Cslib.Streaming.MultiPass`, `MultiPass.Randomized`, `MultiPass.Randomized.SpaceLE`,
  `Algorithm.exists_injOn_of_subset_finset`).
- **Probabilistic oracle computation & query complexity**:
  `CslibFrontier.Languages.Probabilistic.Oracle` (`ProbComp`, `ProbOracleComp`, `OracleComp.evalWith`)
  and `CslibFrontier.Languages.Probabilistic.Oracle.QueryCount` (`ProbOracleComp.IsQueryBounded`).
- **Graphs, matrices & analysis**: `Mathlib.Combinatorics.SimpleGraph.{Bipartite,Finite}`,
  `Mathlib.LinearAlgebra.Matrix.PosDef`, `Mathlib.Analysis.Convex.Function`,
  `Mathlib.Analysis.SpecialFunctions.Log.Base`.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2606_13583.Defs` | Multigraphs, Max-Cut value (Def. 1.4), `BasicSDP_A` (Def. 2.1), `L²(μ)` (Defs. 2.5–2.9), operators `P, W, S, Q_r, R_r` (Def. 3.1), local bipartition functions `f_{v, r}` (Def. 3.4). |
| `Papers.arxiv_2606_13583.BasicLemmas` | Appendix A (Lemmas A.2–A.5): binomial even/odd total variation bound, `L²(μ)` square-root norm inequalities, two-point information inequality, calculus monotonicity lemma. |
| `Papers.arxiv_2606_13583.BirthdayParadox` | Appendix A (Lemma A.1): cross-collision birthday-paradox bound. |
| `Papers.arxiv_2606_13583.GoemansWilliamson` | Section 2.1 Remark 3 (unit-diagonal relaxation) and Theorem 2.2 (Goemans–Williamson near-bipartite rounding). |
| `Papers.arxiv_2606_13583.RandomWalkAlgorithm` | Sections 2.2–2.3 (Algorithm 1 `BipTest`, Proposition 2.3 one-sided completeness, Proposition 2.10) and Section 3.1 (Lemma 3.2, Corollary 3.3). |
| `Papers.arxiv_2606_13583.Analysis` | Sections 3.2–3.5 and Theorem 2.4: approximate SDP construction (Prop. 3.5, Cor. 3.6), parity removal (Lem. 3.7, Cor. 3.8), Jensen–Shannon / Hellinger mixing decay (Lem. 3.9, Cor. 3.10), Theorem 3.11, and Theorem 2.4. |
| `Papers.arxiv_2606_13583.Streaming` | Definition 1.5, Knuth reservoir sampling, and Theorem 1.7 (`O_ε(log n)`-pass, `O_ε(√n log n)`-space streaming algorithm). |
| `Papers.arxiv_2606_13583.AdjacencyListModel` | Definitions 1.1–1.2, `ε`-farness vs. `val_MC(G) ≤ 1 - ε` equivalence, and oracle random-walk subroutines. |
| `Papers.arxiv_2606_13583.EdgeSampler` | Self-contained `O_η(√n)`-query multi-scale near-uniform degree-proportional vertex sampler in the adjacency-list model. |
| `Papers.arxiv_2606_13583.AdjacencyListTester` | Theorem 1.3 and Remark 1 (`O_ε(√n)` walks of length `O_ε(log n)` and `O_ε(√n log n)` total oracle queries). |
| `Papers.arxiv_2606_13583.Witnesses` | Concrete non-degenerate witnesses (`K_3` on `Fin 3`, `C_4` on `Fin 4`, `K_3` SDP optimum, valid oracles, edge streams) instantiating the main theorems. |

## Paper-to-Lean Declaration Map

All declarations below live in `namespace Papers.arxiv_2606_13583` (re-exported by
`Papers.arxiv_2606_13583`).

| Paper item (`main.tex` line) | Lean declaration(s) | Status |
| :--- | :--- | :--- |
| Def. 1.1: Adjacency-list model (`L143–149`) | `AdjListQuery`, `adjListSpec`, `IsValidAdjListOracle`, `evalAdjList` | Formalized |
| Def. 1.2: Property tester (`L151–160`) | `IsFarFromBipartite`, `IsAdjListBipTester` | Formalized |
| Thm. 1.3 (Informal) & Remark 1 (`L173–180`) | `adjListBipTester`, `thm_main_informal` | Proved unconditionally |
| Def. 1.4 & Eq. (1.1): Max-Cut value (`L186–197`) | `cutFrac`, `maxCutVal` | Formalized |
| §1.1 `ε`-farness / Max-Cut equivalence (`L199`) | `far_from_bipartite_iff_maxCutVal_le` | Proved unconditionally |
| Def. 1.5: Max-Cut gap problem (`L201–205`) | `SolvesMaxCutGap` | Formalized |
| Thm. 1.7: Multi-pass streaming algorithm (`L238–240`) | `bipTestStreaming`, `bipTestStreaming_run_eq`, `bipTestStreamingAux_spaceLE`, `thm_streaming` | Proved unconditionally |
| Def. 2.1 & Eqs. (2.1)–(2.2): `BasicSDP_A` (`L294–321`) | `IsBasicSDPFeasible`, `sdpObjective`, `basicSDPOpt` | Formalized |
| Remark 3 (unit-diagonal sufficiency, `L323–325`) | `exists_unitDiag_of_isBasicSDPFeasible` | Proved unconditionally |
| Thm. 2.2 (Goemans–Williamson Thm. 3.1.1, `L329–331`) | `goemans_williamson_of_feasible`, `goemans_williamson_near_bipartite` | Proved unconditionally |
| Alg. 1 (`BipTest`, `L337–356`) | `bipTestNumWalks`, `bipTestNumStarts`, `HasParityClash`, `bipTestIter`, `bipTestOneRound`, `bipTest` | Formalized |
| Prop. 2.3 (one-sided completeness, `L360–362`) | `bipTestIter_accept_of_bipartite`, `bipTest_accept_of_bipartite` | Proved unconditionally |
| Thm. 2.4 (Main theorem, `L370–372`) | `thm_main` | Proved unconditionally |
| Def. 2.5 (Stationary distribution `μ`, `L404–414`) | `degWeight`, `stationaryDist` | Formalized |
| Def. 2.6 (`L²(μ)` inner product space, `L418–432`) | `innerMu`, `l1NormMu`, `l2NormMu`, `lpNormMu` | Formalized |
| Def. 2.7 (Probability density function, `L434–440`) | `IsProbDensity`, `densityPMF` | Formalized |
| Def. 2.8 (Point-mass density `δ_v`, `L444–453`) | `pointMass`, `isProbDensity_pointMass`, `densityPMF_pointMass` | Formalized |
| Def. 2.9 (Markov operator `P`, `L457–462`) | `markovOp` | Formalized |
| Prop. 2.10 (Endpoint distribution, `L466–468`) | `simpleWalkStep`, `simpleWalkDist`, `prop_distribution_of_endpoint` | Proved unconditionally |
| Def. 3.1 (Operators `W, S, Q_r, R_r`, `L492–497`) | `lazyOp`, `signOp`, `evenOp`, `oddOp` | Formalized |
| Lem. 3.2 (Even/odd clash, `L499–505`) | `lem_even_odd_clash` | Proved unconditionally |
| Cor. 3.3 (Expected `L¹` separation, `L521–526`) | `cor_even_odd_clash` | Proved unconditionally |
| Def. 3.4 (Local bipartition function `f_v^(r)`, `L541–546`) | `localBipFn` | Formalized |
| Prop. 3.5 & Eq. (3.1) (Approximate SDP matrix `X`, `L550–561`) | `approxSDPMatrix`, `prop_approximate_solution` | Proved unconditionally |
| Cor. 3.6 (SDP value lower bound, `L583–588`) | `cor_approximate_solution` | Proved unconditionally |
| Lem. 3.7 (`Q_{2t}` vs. `P R_{2t}`, `L615–620`) | `lem_Q_vs_PR` | Proved unconditionally |
| Cor. 3.8 (Parity removal bound, `L633–638`) | `cor_Q_vs_PR` | Proved unconditionally |
| Lem. 3.9 (Relative entropy / Hellinger mixing, `L678–683`) | `relEntropyMu`, `relEntropy_contraction_hellinger`, `lem_JS_Hellinger` | Proved unconditionally |
| Cor. 3.10 & Eq. (3.7) (Averaged mixing bound, `L717–722`) | `cor_JS_Hellinger` | Proved unconditionally |
| Thm. 3.11 (SDP soundness theorem, `L743–745`) | `thm_SDP` | Proved unconditionally |
| Lem. A.1 (Birthday paradox, `L786–796`) | `pairMixturePMF`, `HasCrossCollision`, `birthday_cross_collision` | Proved unconditionally |
| Lem. A.2 (Binomial distributions, `L806–808`) | `binomProb`, `binomPMF`, `binomEvenPMF`, `binomOddPlusOnePMF`, `binomial_even_odd_tv_eq` | Proved unconditionally |
| Lem. A.3 (Norm inequalities, `L824–830`) | `norm_sqrt_sub_le`, `inner_sqrt_le` | Proved unconditionally |
| Lem. A.4 & Eq. (A.1) (Information inequality, `L845–850`) | `phiInfo`, `two_point_information_ineq` | Proved unconditionally |
| Lem. A.5 (Basic calculus, `L876–878`) | `basic_calculus_antitone` | Proved unconditionally |

Two cited motivational background statements in Section 1 (Theorem 1.6 on polynomial-time SDP
solvability, whose rounding core is formalized in full as `goemans_williamson_near_bipartite` in
Theorem 2.2, and Theorem 1.8, the `o(log n)`-pass streaming lower bound of Fei–Minzer–Wang)
together with the two open questions in Section 1.3 (Problems 1.9–1.10) are non-original
background/open-problem context and are outside the paper's proved claims.

## Formalization Notes

- **Self-contained near-uniform vertex sampler (`Papers/arxiv_2606_13583/EdgeSampler.lean`)**: The
  proof of Theorem 1.3 in Section 2.2 invokes an `O_η(√n)`-query near-uniform edge sampler
  (Eden–Rosenbaum 2018) to sample starting vertices within small total variation distance of the
  stationary distribution `μ`. To keep the entire formalization self-contained and unconditional
  under standard Lean axioms, `EdgeSampler.lean` constructs and proves an explicit multi-scale
  light-edge rejection sampler (`sampleNearUniformVertex`) achieving total variation distance at
  most `2η` to `μ` on any `n`-vertex simple graph without isolated vertices (against any valid
  adversarial adjacency-list oracle) using at most `O_η(√n)` queries.
- **Closed-boundary soundness in `thm_streaming` and `thm_main_informal`**: Theorem 2.4
  (`thm_main`) yields `1 - ε ≤ maxCutVal A` whenever `BipTest` rejects with probability `≤ 2/3`.
  Running `BipTest` with accuracy parameter `ε / 2` in `thm_streaming` (Theorem 1.7) and
  `thm_main_informal` (Theorem 1.3) preserves the asymptotic `O_ε` bounds while ensuring strict
  rejection probability `> 2/3` on the closed no-instance boundary `maxCutVal A ≤ 1 - ε`.
