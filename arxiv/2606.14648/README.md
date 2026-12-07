# Which Directions Matter? Sparse Design for Affine Robust Optimization (`arXiv:2606.14648v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory from Pedro Chumpitaz-Flores, My Duong, Juan S. Borrero, and Kaixun Hua, *Which Directions Matter? Sparse Design for Affine Robust Optimization* (`arXiv:2606.14648v1`).

## Scope

All compiled mathematical definitions, structural propositions, theorems, lemmas, and corollaries of `arXiv:2606.14648v1` are formalized in `Papers.arxiv_2606_14648` ([`Papers/arxiv_2606_14648/`](Papers/arxiv_2606_14648/)). Experimental benchmark evaluations, empirical plots, and runtime tables in Sections 5–7 and Appendix H are empirical non-theorem material outside the formal proof scope, though the mathematical definitions and deterministic monotonicity/discretization inequalities introduced in Appendices H.3–H.4 (`empiricalDiscretizationErr`, `certifiedAccuracy`) are formalized.

## Module Map

| Module | Summary |
|:--- |:--- |
| [`Formulation.lean`](Papers/arxiv_2606_14648/Formulation.lean) | Atomic uncertainty sets $U_S(r)$, support $h_S(s)$, coverage $F(S; \mathcal{T})$, affine robust problem, value gaps, certified accuracy, 2D disk witness |
| [`Certificates.lean`](Papers/arxiv_2606_14648/Certificates.lean) | Dictionary pseudometric $d_{\mathcal{D}}$, $\varepsilon$-net bridges, dual-norm grid construction, average-to-worst bridge, empirical discretization error, 2D witness |
| [`GreedySelection.lean`](Papers/arxiv_2606_14648/GreedySelection.lean) | Polymatroid submodularity of $F$, $(1 - e^{-1})$ greedy guarantee, Algorithm 1 adaptive greedy loop, post-insertion stopping counterexample, inexact greedy analysis |
| [`Calibration.lean`](Papers/arxiv_2606_14648/Calibration.lean) | Budget-family counts, DKW union-bound finite-sample calibration, fixed-cardinality calibration, post-selection integration, split-conformal coverage, 2D witness |
| [`RobustLP.lean`](Papers/arxiv_2606_14648/RobustLP.lean) | Epigraph primal/dual robust LP strong duality, relevant face & global directional sufficiency, null-atom no-free-lunch counterexample & repair, `[0, 1]^2` witness |
| [`BinaryCoverage.lean`](Papers/arxiv_2606_14648/BinaryCoverage.lean) | Finite $\{0, 1\}$ coverage carrier `BinaryDirCoverageInstance`, Euclidean objective equivalence, decision language, polynomial-time encodings |
| [`Complexity.lean`](Papers/arxiv_2606_14648/Complexity.lean) | Polynomial-time many-one reductions with `MaxKCover`, $\mathrm{NP}$-hardness, $(1 - e^{-1} + \varepsilon)$ inapproximability, polynomial-time greedy algorithm, triangle witness |

Supporting paper-independent concentration prerequisites in `PaperLib` (proved under standard Lean axioms):
- `PaperLib.Probability.Concentration.BirnbaumTingey` — Birnbaum–Tingey (1951) exact linear-boundary empirical CDF crossing polynomial and simplex integral identity under standard Lean axioms.
- `PaperLib.Probability.Concentration.DvoretzkyKieferWolfowitz` — Distribution-free DKW-to-Birnbaum–Tingey reduction, unconditional $n = 1$ / prefactor / exponent sharpness theorems, Massart's (1990) tight exponential bound `ProbabilityTheory.massart_birnbaumTingeyExact_le_exp`, and the one-sided and two-sided DKW–Massart inequalities under standard Lean axioms.

### Axiom Dependencies

All declarations across `Formulation.lean`, `Certificates.lean`, `GreedySelection.lean`, `Calibration.lean`, `RobustLP.lean`, and `BinaryCoverage.lean`—as well as the $\mathrm{NP}$-hardness reduction (Theorem 4.3) and deterministic polynomial-time $(1 - e^{-1})$-approximation greedy algorithm (Theorem 4.5) in `Complexity.lean`—depend solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). The $(1 - e^{-1} + \varepsilon)$ inapproximability results in `Complexity.lean` (`binaryDirCoverage_pEqNP_of_polyTime_approx`, `binaryDirCoverage_hardness_of_approx`, and the hardness half of `greedy_approximation_optimal_corollary`, corresponding to Theorem 4.4 and Corollary 4.6) additionally depend on a single external `PaperLib` theorem axiom: `PaperLib.Computability.dinurSteurer_threeSAT_to_setCover` (via `PaperLib.Computability.Complexity.MaxKCover.feige_maxKCover_inapproximability`).

## Paper-to-Lean Correspondence

| Paper Location (`arXiv:2606.14648v1`) | Lean Identifier(s) | Module |
|:--- |:--- |:--- |
| Sec. 2.1: Atomic set $U_S(r)$ & support $h_S(s)$ (Eqs. (1)–(2)) | `atomicSet`, `atomicSet_eq_smul_convexHull`, `dirSupport`, `sSup_inner_atomicSet_eq` | [`Formulation.lean`](Papers/arxiv_2606_14648/Formulation.lean) |
| Sec. 2.2: Affine problem (Assump. 2.1, Eqs. (3)–(4)) & convexity remark (Rmk. 2.2) | `AffineRobustProblem`, `robustObj`, `exists_isMinOn_robustObj`, `convexOn_robustObj`, `exists_min_subsetDesign` | [`Formulation.lean`](Papers/arxiv_2606_14648/Formulation.lean) |
| Sec. 2.3 & App. D.1–D.2: Alignment deficit, pointwise & value gaps (Prop. 2.3, Eqs. (5)–(6), Cor. 2.4) | `alignDeficit`, `robustObj_univ_sub_eq`, `optGap_le_of_isMinOn`, `optVal_eq_of_alignDeficit_eq_zero`, `isMinOn_univ_of_isMinOn_of_alignDeficit_eq_zero` | [`Formulation.lean`](Papers/arxiv_2606_14648/Formulation.lean) |
| Sec. 3.1 & App. D.3: Pseudometric $d_{\mathcal{D}}$ (Eq. (7)) & $\varepsilon$-net bridge (Thm. 3.1) | `dictPseudometric`, `IsENet`, `abs_dirSupport_sub_le_dictPseudometric`, `abs_alignDeficit_sub_le`, `enet_bridge_pointwise`, `enet_bridge_optGap` | [`Certificates.lean`](Papers/arxiv_2606_14648/Certificates.lean) |
| Sec. 3.1: Dual-norm Lipschitz grid construction (Rmk. 3.2) | `dictDualNorm`, `dictDualNormOfEquiv`, `isENet_image_of_lipschitz`, `isENet_image_of_le_div`, `isENet_image_of_continuousLinearMap`, `isENet_of_partition_diam_le` | [`Certificates.lean`](Papers/arxiv_2606_14648/Certificates.lean) |
| Sec. 3.2–3.3 & App. D.4: Finite-sample DKW calibration (Eq. (8), Thm. 3.3) | `budgetFamily`, `card_budgetFamily_eq`, `dkwDeviation`, `calibratedRadius`, `finite_family_directional_calibration_iid`, `finite_sample_directional_calibration` | [`Calibration.lean`](Papers/arxiv_2606_14648/Calibration.lean) |
| Sec. 3.3: Exact-cardinality, post-selection & split-conformal coverage | `finite_sample_directional_calibration_exact_card`, `post_selection_calibration_and_certificate`, `adaptiveGreedy_calibration_and_certificate`, `greedyCoverage_calibration_and_certificate`, `splitConformalRadius`, `splitConformal_marginal_coverage_iid`, `splitConformal_marginal_coverage` | [`Calibration.lean`](Papers/arxiv_2606_14648/Calibration.lean) |
| Sec. 4.1 & App. D.5: Coverage $F(S; \mathcal{T})$ (Eq. (9)) & submodularity (Prop. 4.1) | `supportCoverage`, `isSubmodular_dirSupport`, `isSubmodular_supportCoverage`, `isPolymatroidFn_supportCoverage` | [`Formulation.lean`](Papers/arxiv_2606_14648/Formulation.lean), [`GreedySelection.lean`](Papers/arxiv_2606_14648/GreedySelection.lean) |
| Sec. 4.2: Adaptive greedy (Alg. 1), formalization note counterexample & worst-case baseline (Rmk. 4.2) | `adaptiveGreedyStep`, `adaptiveGreedyRun`, `optVal_eq_of_adaptiveGreedy_stopped`, `literalPostInsertStopped`, `postInsert_stopping_counterexample`, `maxAlignDeficit`, `greedyMaxGapSet` | [`GreedySelection.lean`](Papers/arxiv_2606_14648/GreedySelection.lean) |
| Sec. 4.3 & App. D.6, D.7, D.9: $\{0,1\}$ coverage (Eq. (10)) $\mathrm{NP}$-hardness & inapproximability (Thms. 4.3–4.4) | `BinaryDirCoverageInstance`, `binaryDirCoverageDecisionLanguage`, `polyTimeManyOneReducible_maxKCover_binaryDirCoverage`, `binaryDirCoverageDecisionLanguage_isNPHard`, `binaryDirCoverage_hardness_of_approx` | [`BinaryCoverage.lean`](Papers/arxiv_2606_14648/BinaryCoverage.lean), [`Complexity.lean`](Papers/arxiv_2606_14648/Complexity.lean) |
| Sec. 4.3 & App. D.8–D.9: $(1 - e^{-1})$ greedy guarantee & optimality (Thm. 4.5, Cor. 4.6, Rmk. 4.7) | `greedyCoverageSet`, `supportCoverage_greedyCoverageSet_ge`, `optValGap_greedyCoverageSet_le`, `binaryGreedyCoverageSet`, `computableInPolyTime_binaryGreedyCoverageSet`, `isApprox_binaryGreedyCoverageSet`, `greedy_approximation_optimal_corollary` | [`GreedySelection.lean`](Papers/arxiv_2606_14648/GreedySelection.lean), [`Complexity.lean`](Papers/arxiv_2606_14648/Complexity.lean) |
| App. E: Average-to-worst bridge (Prop. E.1, Cor. E.2) | `avgDeficit`, `localOccupancy`, `max_alignDeficit_le_avgDeficit_add`, `max_alignDeficit_le_sInf`, `optValGap_le_surrogateGap_add`, `optValGap_le_surrogateGap_sInf` | [`Certificates.lean`](Papers/arxiv_2606_14648/Certificates.lean) |
| App. F: Robust LP template (Assump. F.1, Eqs. (11)–(12), Prop. F.2), relevant face (Def. F.3), directional sufficiency (Thm. F.4, Eq. (13)), no-free-lunch note & repair (Thm. F.5) | `IsEpigraphPrimalOptimal`, `IsRobustDualOptimal`, `robustLP_strong_duality`, `relevantFace`, `global_directional_sufficiency`, `noFreeLunch_without_nullAtom_counterexample`, `noFreeLunch_repaired`, `lpToAffineRobustProblem` | [`RobustLP.lean`](Papers/arxiv_2606_14648/RobustLP.lean) |
| App. G: Inexact greedy (Assump. G.1, Thm. G.2, Rmk. G.3) & certified stopping rule (Eq. (14)) | `IsInexactGreedySeq`, `inexact_greedy_poly_bound`, `inexact_greedy_exp_bound`, `supportCoverage_inexact_greedy_poly_bound`, `supportCoverage_inexact_greedy_exp_bound`, `inexactGreedy_of_additive_oracle_error`, `optValGap_le_tau_of_stopping_rule` | [`GreedySelection.lean`](Papers/arxiv_2606_14648/GreedySelection.lean) |
| App. H.3–H.4: Empirical discretization error & certified accuracy | `empiricalDiscretizationErr`, `empiricalDiscretizationErr_mono_net`, `classifierPenalty`, `certifiedAccuracy`, `certifiedAccuracy_anti`, `pos_margin_add_of_mem_atomicSet` | [`Certificates.lean`](Papers/arxiv_2606_14648/Certificates.lean), [`Formulation.lean`](Papers/arxiv_2606_14648/Formulation.lean) |

## Formalization Notes

The notes below record two mathematical discrepancies found while formalizing Pedro Chumpitaz-Flores, My Duong, Juan S. Borrero, and Kaixun Hua, *Which Directions Matter? Sparse Design for Affine Robust Optimization* (`arXiv:2606.14648v1`), together with machine-checked counterexamples and amended theorems in `Papers.arxiv_2606_14648`.

### 1. Post-insertion stopping check without re-solving in Algorithm 1

- **Location in `arXiv:2606.14648v1`**: Section 4.2, Algorithm 1 (`content/1_Method.tex`, lines 460–478; steps 4–9 at lines 467–472).
- **Statement**: In each iteration $t$, step 4 computes $x_t \in \mathrm{Argmin}_{x \in X} \Phi_S(x)$ for the *pre-insertion* subset $S$, step 6 sets $s_t \gets q(x_t)$ and $\mathcal{T} \gets \mathcal{T} \cup \{s_t\}$, step 7 selects $i_t \in [N] \setminus S$, step 8 updates $S \gets S \cup \{i_t\}$, and step 9 then tests the certifiable stopping condition ($\Delta_S(s_t) = 0$ and zero remaining best marginal gain in $F(\cdot; \mathcal{T})$) on the updated $S$ without re-solving for $x_S$.
- **Why the literal sequence fails to certify value equality**: Corollary 2.4 certifies $\Phi_S^\star = \Phi_{[N]}^\star$ from $\Delta_S(q(x_S)) = 0$ when $x_S$ minimizes $\Phi_S$ over $X$, not when $s_t = q(x_t)$ is computed at the *previous* subset's minimizer before updating $S \gets S \cup \{i_t\}$. After adding $i_t$, the post-insertion subset $S' = S \cup \{i_t\}$ can cover the old direction $s_t$ ($\Delta_{S'}(s_t) = 0$) and leave zero remaining marginal gain on $\mathcal{T} \cup \{s_t\}$ while a minimizer of $\Phi_{S'}$ achieves a strictly smaller robust objective than $\Phi_{[N]}^\star$.
- **Counterexample (`Papers/arxiv_2606_14648/GreedySelection.lean`)**: `Papers.arxiv_2606_14648.postInsert_stopping_counterexample` (using `literalPostInsertStopped`) constructs a convex compact interval instance $X = [-1, 1] \subseteq \mathbb{R}^1$ (`Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1`) with $p = 2$, $N = 2$, dictionary $d_0 = (1, 0)$, $d_1 = (0, 1)$, radius $r = 1$, $b(x) = x / 2$, and $q(x) = (1 - x, 1 + x)$:
  1. Starting from $S = \emptyset$, $x_0 = -1$ minimizes $\Phi_\emptyset$ on $X$ (optimal value $-1/2$), yielding $s_0 = q(x_0) = (2, 0)$.
  2. Greedy selection on $\{s_0\}$ uniquely picks $i_0 = 0$, updating to $S' = \{0\}$.
  3. On $S' = \{0\}$ and $\mathcal{T}' = \{s_0\}$, `literalPostInsertStopped` holds: $\Delta_{\{0\}}(s_0) = 0$ and $F(\{0, 1\}; \{s_0\}) - F(\{0\}; \{s_0\}) = 2 - 2 = 0$.
  4. Nevertheless, $\inf_{x \in X} \Phi_{\{0\}}(x) = 1 / 2$ (attained at $x = 1$), whereas $\inf_{x \in X} \Phi_{[2]}(x) = 1$ (attained at $x = 0$), so stopping yields a strict gap $1/2 < 1$.
- **Proved repair (`Papers/arxiv_2606_14648/GreedySelection.lean`)**: `Papers.arxiv_2606_14648.adaptiveGreedyStep` and `Papers.arxiv_2606_14648.optVal_eq_of_adaptiveGreedy_stopped` evaluate the stopping test ($\Delta_S(q(x_t)) = 0$ and zero remaining marginal gains on $\mathcal{T} \cup \{s_t\}$) on the pre-insertion subset $S$ matching $x_t$ (equivalently, re-solving $x_{S'}$ after updating $S' \gets S \cup \{i_t\}$ and testing $\Delta_{S'}(q(x_{S'})) = 0$), which certifies $\inf_{x \in X} \Phi_{[N]}(x) = \inf_{x \in X} \Phi_S(x)$.

### 2. Omitted null atom in Appendix F, Theorem F.5

- **Location in `arXiv:2606.14648v1`**: Appendix F, Theorem F.5 (`content/0_appendix_theo_2.tex`, lines 214–290).
- **Statement**: The theorem assumes strict convex-hull inclusion without adjoining the null atom $d_0 = 0$,
  $$\operatorname{conv}\{d_i : i \in S\} \subsetneq \operatorname{conv}\{d_i : i \in [N]\},$$
  and concludes that for some nonempty bounded polyhedron $X \subset \mathbb{R}^n$ and any $K > 0$, one can choose $(A, b, c_0, M, r)$ such that $z_{[N]}^\star - z_S^\star \ge K$.
- **Why the literal hypothesis fails**: The robust uncertainty sets $U_S(r) = r\,\operatorname{conv}(S_0)$ and $U_{[N]}(r) = r\,\operatorname{conv}([N]_0)$ include the null atom $d_0 = 0$ (`S_0 = S ∪ {0}` and `[N]_0 = [N] ∪ {0}`). When every direction $d_i$ points opposite to the separating normal $q$ ($\max_{i \in [N]} \langle d_i, q\rangle \le 0$ and $\max_{j \in S} \langle d_j, q\rangle \le 0$), adjoining $0$ raises both maxima to $0$, violating the inequality in the proof (line 274). In fact, $\operatorname{conv}\{d_i : i \in S\} \subsetneq \operatorname{conv}\{d_i : i \in [N]\}$ can hold even when $\operatorname{conv}(S_0) = \operatorname{conv}([N]_0)$, in which case $U_S(r) = U_{[N]}(r)$ for all $r > 0$ and the value gap is identically $0$.
- **Counterexample (`Papers/arxiv_2606_14648/RobustLP.lean`)**: `Papers.arxiv_2606_14648.noFreeLunch_without_nullAtom_counterexample` takes $p = 1$, $N = 2$, $d_1 = -2$, $d_2 = -1$, and $S = \{1\}$ (nonempty). Then $\operatorname{conv}\{-2\} = \{-2\} \subsetneq [-2, -1] = \operatorname{conv}\{-2, -1\}$, yet adjoining $d_0 = 0$ gives $\operatorname{conv}\{0, -2\} = [-2, 0] = \operatorname{conv}\{0, -2, -1\}$, so $z_{[2]}^\star - z_{\{1\}}^\star = 0 < 1$ for all $m, n \ge 1$, every nonempty bounded polyhedron $X \subset \mathbb{R}^n$, every $(c_0, M)$, and every $r > 0$.
- **Proved repair (`Papers/arxiv_2606_14648/RobustLP.lean`)**: `Papers.arxiv_2606_14648.noFreeLunch_repaired` replaces the hypothesis by strict inclusion of the null-augmented convex hulls,
  $$\operatorname{conv}\{d_i : i \in S_0\} \subsetneq \operatorname{conv}\{d_i : i \in [N]_0\},$$
  yielding $\max_{i \in [N]_0} \langle d_i, q\rangle - \max_{j \in S_0} \langle d_j, q\rangle > 0$ and realizing $z_{[N]}^\star - z_S^\star \ge K$ on the nonempty bounded polyhedron $X = \{x \in \mathbb{R}^1 : x \le 1,\ -x \le -1\}$ for every $K > 0$.

## Source & Attribution

- **Title**: *Which Directions Matter? Sparse Design for Affine Robust Optimization*
- **Authors / Attribution parties**: Pedro Chumpitaz-Flores, My Duong, Juan S. Borrero, Kaixun Hua
- **Source identifier**: `arXiv:2606.14648v1` (<https://arxiv.org/abs/2606.14648>; submitted 2026-06-12; categories `cs.LG`, `math.OC`)
- **Copyright notice**: Copyright © 2026 Pedro Chumpitaz-Flores, My Duong, Juan S. Borrero, Kaixun Hua (retained under CC BY 4.0).
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Warranty disclaimer**: The original work and this adapted formalization are provided without warranties of any kind (see CC BY 4.0 Section 5, <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation notice**: This Lean 4 formalization (`Papers/arxiv_2606_14648/`) and accompanying documentation (`README.md`) constitute an AI-generated adapted translation of the definitions, statements, and proofs from the `arXiv:2606.14648v1` LaTeX source into formal Lean 4 code. No prior third-party modifications were present in the source distribution.
- **Non-endorsement notice**: Nothing in this repository suggests or implies that the original authors or licensors endorse this formalization or the adapter (CC BY 4.0 Section 2(a)(5)(B)).
