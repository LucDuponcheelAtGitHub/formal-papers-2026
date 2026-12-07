# Formalization of `arXiv:2602.10696v3`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of *Robust Assortment Optimization from Observational Data* (`arXiv:2602.10696v3`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no additional axioms or external theorem postulates.

## Formalization Notes

All four statement discrepancies recorded below occur in the compiled LaTeX source of Miao Lu, Yuxuan Han, Han Zhong, Zhengyuan Zhou, and Jose Blanchet, *Robust Assortment Optimization from Observational Data* (`arXiv:2602.10696v3`). Each item includes the exact compiled source location, the minimal counterexample verified in Lean 4 inside [`Papers.arxiv_2602_10696.Errata`](Papers/arxiv_2602_10696/Errata.lean), and the amended formulation used throughout the formalization.

---

### 1. Intersection bound in Lemma A.2 (`tex/appendix/computation.tex:140–142`)

- **Source statement**: Lemma A.2 states that for any fixed $t \ge 0$, the number of intersection points among the curves $\{g_i(t, \lambda)\}_{\lambda \ge 0, i \in [N]}$ is strictly less than $N(N - 1)/2$, without explicitly requiring $r_i > t$, $v_i > 0$, or pairwise distinct $(v_i, r_i)$ in the lemma statement (though distinct $(v_i, r_i)$ appears in the proof at line 147, and $r_i > t$ is used in Case 2.1 via $\log(v_i(r_i - t))$ at line 167).
- **Note**:
  1. Even under $v_i > 0$, $r_i > t$, and pairwise distinct $(v_i, r_i)$, two curves can intersect once on $(0, \infty)$, so the number of intersections on $(0, \infty)$ can equal $N(N - 1)/2$ rather than being strictly smaller (for $N = 2$, $2(2-1)/2 = 1$).
  2. Without pairwise distinct $(v_i, r_i)$ or $r_i > t$ (or when including $\lambda = 0$ where $g_i(t, 0) = 0$ for all $r_i > t$), two curves can coincide on all of $(0, \infty)$ and yield infinitely many intersections.
- **Counterexamples (`Errata.lean`)**:
  - `erratum_curveIntersections_sharp_at_two`: with $N = 2$, $t = 0$, $v = (2, 1)$, and $r = (1, 3)$ (satisfying $v_i > 0$, $r_i > t$, and $(v_0, r_0) \ne (v_1, r_1)$), `(curveIntersections v r 1 0 Finset.univ).ncard = 2 * (2 - 1) / 2 = 1`.
  - `erratum_curveIntersections_infinite_of_equal_rev`: with $N = 2$, $t = 0$, $v = (1, 1)$, and $r = (0, 0)$, the intersection set on $(0, \infty)$ equals $(0, \infty)$ and is infinite.
- **Amended formulation (`ComputationCurves.lean`)**: `pairwise_intersection_subsingleton`, `ncard_curveIntersections_le`, and `ncard_curveIntersections_le_univ` prove the sharp non-strict upper bound $\le |A|(|A| - 1)/2$ on $(0, \infty)$ under $0 < v_i$, $t < r_i$, and pairwise distinct $(v_i, r_i)$ on $A$, while `ncard_curveIntersectionsZeroCont_le` handles the continuous $\lambda \to 0^+$ extension at $t = 0$ when $v_i$ are pairwise distinct.

---

### 2. Inner-loop tolerance $\varepsilon_G$ and monotonicity of $B(S, \mathbf{v})$ in Theorem A.5 (`tex/appendix/computation.tex:271, 324–327`)

- **Source statement**: Theorem A.5 sets the inner evaluation tolerance to $\varepsilon_G = \frac{v_0 \varepsilon}{4 B(\emptyset, \mathbf{v})}$, and line 324 claims that minimizing $\sum_{i \in S_+} v_i(\exp((t^\star - r_i)/\lambda) - \exp((t^\star - r_i - \varepsilon/4)/\lambda))$ over $S \subseteq \mathcal{N}(t), |S| \le K, 0 \le \lambda \le B(S, \mathbf{v})$ is bounded below by the minimum over $0 \le \lambda \le B(\emptyset, \mathbf{v})$ of the $S = \emptyset$ term.
- **Note**: For $0 < \rho_0 < \log(1 + 1/v_{\mathrm{tot}})$, the dual upper bound
  $$B(S, \mathbf{v}) = \frac{r_{\max}}{\log\!\big(v(S_+)/(v(S_+) - a^\dagger(\rho_0, \mathbf{v}))\big)}$$
  is strictly **increasing** in $v(S_+)$ (and thus strictly increasing in $S$ whenever $v(S) > 0$), so $B(\emptyset, \mathbf{v}) < B([N], \mathbf{v})$ and $[0, B(\emptyset, \mathbf{v})] \subsetneq [0, B(S, \mathbf{v})]$. Because the $\lambda$-minimum of $\exp(t^\star/\lambda) - \exp((t^\star - \varepsilon/4)/\lambda)$ over $[0, B(S, \mathbf{v})]$ is attained at the larger right endpoint $\lambda = B(S, \mathbf{v})$ and can be much smaller than $\frac{\varepsilon}{4 B(\emptyset, \mathbf{v})}$, setting $\varepsilon_G = \frac{v_0 \varepsilon}{4 B(\emptyset, \mathbf{v})}$ violates the crucial gap inequality $G(R^\star) - G(R^\star - \varepsilon/4) \ge \varepsilon_G$.
- **Counterexamples (`Errata.lean`)**:
  - `erratum_varyingDualBound_strict_mono`: exhibits $N = 1$, $v_1 = 2$, $r_{\max} = 1$, $a^\dagger = 1 - 10^{-5}$ with $B(\emptyset, \mathbf{v}) < B([1], \mathbf{v})$.
  - `erratum_computation_new_epsG_counterexample`: on $N = 1$, $K = 1$, $v_1 = 2$, $r_1 = 1$, $a^\dagger = 1 - 10^{-5}$, $\varepsilon = 1/100 < R^\star/2$, proves $G(R^\star) - G(R^\star - \varepsilon/4) < \frac{v_0 \varepsilon}{4 B(\emptyset, \mathbf{v})}$.
- **Amended formulation (`ComputationEval.lean`, `Computation.lean`)**: `varyingDualBound_mono_assortment` and `varyingDualBound_le_univ` establish $B(S, \mathbf{v}) \le B([N], \mathbf{v})$ for all $S \subseteq [N]$; `solveOptAssortmentVarying`, `thm_computation_new_correctness`, and `thm_computation_new_complexity` replace $B(\emptyset, \mathbf{v})$ with $B([N], \mathbf{v})$ (setting $\varepsilon_G = \frac{\varepsilon}{4 B([N], \mathbf{v})}$ with $v_0 = 1$), restoring both $\varepsilon$-optimality and $\widetilde{\mathcal{O}}(N^2)$ complexity.

---

### 3. Zero-attraction items in Lemma 5.5 and Lemmas D.1–D.4 (`tex/sketches.tex:11–14`, `tex/appendix/lemmas.tex:3–164`, and Algorithms 1–2)

- **Source statement**: Lemma 5.5 and Lemmas D.1–D.4 state that every $j \in S^\star$ in any optimal robust assortment $S^\star$ satisfies the item revenue lower bound ($r_j \ge R_\rho(S^\star; \mathbf{v}) + \lambda^\star \rho$ in Example 1, and its dual analog in Example 2) and conclude monotonicity ($R(S^\star_{\mathbf{v}}; \mathbf{v}) \le R(S^\star_{\mathbf{v}}; \mathbf{v}')$ whenever $\mathbf{v} \le \mathbf{v}'$), without excluding items with $v_j = 0$ from $S^\star$ (or breaking ties against $v_j^{\mathrm{LCB}} = 0$ in Algorithms 1–2).
- **Note**: Adding or retaining an item $j$ with $v_j = 0$ does not change the MNL choice probabilities or robust expected revenue, so without tie-breaking against zero-attraction items, an optimal assortment $S^\star$ can contain an item $j$ with $v_j = 0$ and $r_j = 0$. That item violates the optimal-item revenue threshold, and increasing $v'_j > 0$ shifts probability mass onto zero-revenue item $j$, strictly decreasing the robust expected revenue.
- **Counterexamples (`Errata.lean`)**:
  - `erratum_const_opt_and_mono_counterexample`: for Example 1 with $N = 2$, $K = 2$, $r = (10, 0)$, $v = (1, 0) \le (1, 10) = v'$, $\rho = 1/4$, the assortment $S^\star = \{0, 1\}$ is optimal under $v$, contains item $1$ violating $r_1 \ge R_\rho(S^\star; v) + \lambda \rho$ for all $\lambda \ge 0$, and satisfies $R_\rho(S^\star; v') < R_\rho(S^\star; v)$.
  - `erratum_varying_opt_and_mono_counterexample`: the analogous counterexample for Example 2 (`pr2bvObj`) with $\rho_0 = 1/10$ and $v_{\mathrm{tot}} = 1$.
- **Amended formulation (`AlgorithmDefs.lean`, `Monotonicity.lean`)**: `IsPR2BCOutput` and `IsPR2BVOutput` exclude zero-LCB items from $\widehat{S}$ (`∀ j ∈ S_hat, 0 < vLCB S_seq choices η j`), and the optimal-item and monotonicity lemmas (`const_opt_dual_item_ge`, `constRobustRevenue_mono_of_opt`, `varying_opt_dual_item_ge`, `pr2bvObj_mono_of_opt`) explicitly assume `∀ j ∈ S_star, 0 < v j`, which holds automatically for `IsPR2BCOutput` and `IsPR2BVOutput`.

---

### 4. Scope and denominator indicator in Lemma D.6 (`tex/appendix/lemmas.tex:182–195, 218, 222`, and Theorems B.1, C.1)

- **Source statement**: Lemma D.6 assumes item-wise coverage for items $i \in S^\star$, yet states that with probability at least $1 - 2\delta$ the effective-weight concentration inequality and $v_i \le 2 v_i^{\mathrm{LCB}}$ hold "for any item $i \in [N]$", and writes the effective-weight denominator at lines 189, 218, and 222 (as well as in Theorems B.1 and C.1) as $\sum_{k=1}^n \mathbf{1}\{i_k \in S_k\} (1 + \sum_{j \in S_k} v_j)^{-1}$ instead of $\sum_{k=1}^n \mathbf{1}\{i \in S_k\} (1 + \sum_{j \in S_k} v_j)^{-1}$.
- **Note**:
  1. Any item $i \notin S^\star$ never observed in $\{S_k\}$ satisfies $v_i^{\mathrm{LCB}} = 0$ identically, so $v_i \le 2 v_i^{\mathrm{LCB}}$ cannot hold when $v_i > 0$.
  2. Reading $\mathbf{1}\{i_k \in S_k\}$ literally (where the no-purchase choice $i_k = 0$ is not in $S_k \subseteq [N]$), the printed denominator vanishes on the positive-probability all-no-purchase trajectory; moreover, even after restricting to trajectories where the printed denominator is strictly positive, adding frequent observations of an unrelated assortment $\{1\}$ inflates the printed denominator while leaving item $0 \in S^\star$ unrefined, violating the printed $1 - 2\delta$ deviation bound.
- **Counterexamples (`Errata.lean`)**:
  - `erratum_lem_concentration_2_unobserved_item`: exhibits $N = 2$, $K = 1$, $S^\star = \{1\}$, $S_k \equiv \{1\}$ satisfying `HasItemwiseCoverage`, where unobserved item $0 \notin S^\star$ has $v_0^{\mathrm{LCB}} = 0 < v_0 / 2$ deterministically.
  - `erratum_no_purchase_indicator_zero`: exhibits an all-no-purchase `ValidChoices` trajectory of strictly positive probability on which the printed denominator equals $0$ while `effectiveWeight v S_seq 1 = 5000 > 0`.
  - `erratum_printed_indicator_fails_high_prob`: with $N = 2$, $K = 1$, $\delta = 1/5$, $r = (2, 0)$, $v = (1, 1)$, $n_0 = 4100$ trials of $\{0\}$, and $M = 16000000$ trials of $\{1\}$, satisfies `HasItemwiseCoverage` on $S^\star = \{0\}$ while the printed deviation inequality (even restricted to strictly positive printed denominators) holds with probability $< 1 - 2\delta = 3/5$.
- **Amended formulation (`AlgorithmDefs.lean`, `Concentration.lean`, `UpperBounds*`)**: `effectiveWeight v S_seq i` uses the intended indicator $\mathbf{1}\{i \in S_k\}$, and `lem_concentration_2`, `lem_concentration_2_sharp`, `thm_algorithm_design_1_general`, and `thm_algorithm_design_general_2` quantify over $i \in S^\star$.

## Source & Attribution

- **Title**: *Robust Assortment Optimization from Observational Data*
- **Author(s)**: Miao Lu, Yuxuan Han, Han Zhong, Zhengyuan Zhou, Jose Blanchet
- **Copyright**: Copyright © 2026 Miao Lu, Yuxuan Han, Han Zhong, Zhengyuan Zhou, Jose Blanchet (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.10696 (`arXiv:2602.10696v3`); arXiv stat.ML (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Fidelity

This formalization covers **all** compiled mathematical definitions, constructions, algorithms, propositions, theorems, lemmas, and appendix proofs in `main.tex` up to `\end{document}`:

- **KL-DRO Assortment Framework & Duality (Sections 2.1–2.2, 3; Appendix A.1–A.2)**: MNL choice distributions (`mnlPMF`), constant and varying KL-ball robust expected revenues (`constRobustRevenue`, `varyingRobustRevenue`), strong KL-DRO duality (`robustRevenue_eq_sSup_pmfDualObj`, Proposition 2.1), prior conditioning equivalence (`varyingRobustRevenue_eq_priorRobustRevenue`, `varyingRobustRevenue_eq_pr2bvObj`), unconstrained prefix optimality (`exists_prefix_isOptAssortment_constRobustRevenue`, `exists_prefix_isOptAssortment_varyingRobustRevenue`, Proposition 3.1), and uniform-revenue top-`K` optimality (`isOptAssortment_constRobustRevenue_of_uniform`, `isOptAssortment_varyingRobustRevenue_of_uniform`, Proposition 3.2).
- **Polynomial-Time Planning Algorithms (Section 3, Appendix A.3)**: generalized curve intersections (`ncard_curveIntersections_le`, amended Lemma A.2), quasiconvexity (`quasiconvexOn_gAssortmentShift`), inner interval evaluator `evalApproxG` (Algorithm 4), outer bisection solvers `solveOptAssortmentVarying` (Algorithm 3) and `solveOptAssortmentConst`, non-robust `ρ = 0` Dinkelbach bisection `nonRobustBisect`, and repaired polynomial-time correctness and `O(N² polylog)` evaluation complexity (`thm_computation_new_correctness`, `thm_computation_new_complexity`, Theorem A.5; `prop_optimal_set_general_varying`, `prop_optimal_set_general_const`, Proposition 3.3).
- **Data-Driven Algorithms, Upper Bounds & Technical Lemmas (Sections 4, 5.1.1, 5.2.1, 5.3; Appendices B.1–B.2, C.1–C.2, D)**: offline product dataset measure (`datasetMeasure`), rank-breaking estimators (`pHat`, `pLCB`, `vLCB`), Algorithms 1–2 (`IsPR2BCOutput`, `IsPR2BVOutput`), robust item-wise coverage (`HasItemwiseCoverage`), sharp Bernoulli KL-Bernstein and effective-weight concentration (`lem_concentration`, `lem_concentration_2`, Lemmas D.5–D.6), envelope bound (Lemma D.7), optimal-item and monotonicity lemmas (`const_opt_dual_item_ge`, `constRobustRevenue_mono_of_opt`, `varying_opt_dual_item_ge`, `pr2bvObj_mono_of_opt`, Lemma 5.5 and Lemmas D.1–D.4), and both sharp-constant and paper-constant general/non-uniform/uniform suboptimality bounds (`thm_algorithm_design_1_general`, `thm_algorithm_design_1_nonuniform`, `thm_algorithm_design_1_uniform`, `thm_algorithm_design_general_2`, `thm_algorithm_design_2_nonuniform`, `thm_algorithm_design_2_uniform`, Theorems 5.1, 5.3, B.1, and C.1).
- **Minimax Lower Bounds (Sections 5.1.2, 5.2.2; Appendices B.3, C.3, D)**: sparse `K`-subset packing (`exists_sparse_packing`, Lemma B.2), non-uniform and uniform hard instance families (`hardDivParams`, `hardUniParams`), pairwise KL bounds (Lemmas B.5 and B.8), finite Fano lower bound (`fano_finite_lower_bound`, Lemma D.8), `[4K]` reductions (Lemma C.3), and matching minimax lower bounds for both constant and varying robust set sizes (`thm_lower_bound_1_nonuniform`, `thm_lower_bound_1_uniform`, `thm_lower_bound_new_1_nonuniform`, `thm_lower_bound_new_1_uniform`, Theorems 5.2 and 5.4).
- **Non-Vacuity & Source Discrepancy Counterexamples**: joint intended-domain witnesses for Theorems 5.1–5.4, Theorem A.5, and Proposition 3.3 (`Witnesses.lean`), plus compiling counterexamples and amended formulations for four discrepancies identified in the source text (`## Formalization Notes` and `Errata.lean`).
- **Simulation / Empirical Plots Boundary**: the numerical simulation plots in Section 1 (Figure 1), Section 2.2 (Figure 2, `pics/cardinality_comparison.pdf` averaging empirical `|S⋆|` across 5 random instances), and Section 6 (`tex/experiments.tex`, Figures 3–8) report empirical Monte Carlo experiments rather than mathematical theorems and are outside the scope of the Lean formalization (while the algebraic comparison `le_varyingRadius` in Section 2.2 and all theoretical claims referenced in Section 6 are formalized).

## Canonical Upstream Carriers Reused

- `PMF (Fin (N + 1))` (`Mathlib.Probability.ProbabilityMassFunction.Constructions`)
- `InformationTheory.klDiv` and `InformationTheory.binaryKL` (`Mathlib.InformationTheory.KullbackLeibler.Basic`, `PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds`)
- `MeasureTheory.Measure.pi` (`Mathlib.MeasureTheory.Constructions.Pi`)
- `QuasiconvexOn` (`Mathlib.Analysis.Convex.Quasiconvex`)
- Gibbs free-energy duality (`MeasureTheory.isGreatest_integral_sub_toReal_klDiv` from `PaperLib.Analysis.GibbsMeasuresAs.FreeEnergy`) and finite KL formula (`TauCeti.klDiv_eq_ofReal_sum_log_singleton` from `TauCeti.InformationTheory.KullbackLeibler.Finite`)
- Multiplicative and KL-Chernoff bounds (`PaperLib.Probability.Concentration.{MultiplicativeChernoff,ChernoffKL}`), sequential information divergence identity (`PaperLib.Statistics.Sequential.InformationBound`), Fano's inequality (`PaperLib.Statistics.HighDimensional.MetricFano`), sparse packing (`PaperLib.Statistics.HighDimensional.SparsePacking`), binary Jeffreys/KL bounds (`PaperLib.InformationTheory.KullbackLeibler.BinaryJeffreys`), and Bernoulli distribution lemmas (`TauCeti.Probability.Distributions.Bernoulli.Basic`).

## Module Map

| Module | Summary & Key Declarations | Source Correspondence |
|:--- |:--- |:--- |
| `Papers.arxiv_2602_10696` | Root umbrella re-exporting all 18 submodules | `main.tex` |
| `Defs` | Choice model `mnlPMF`, `priorPMF`, `expectedRevenue`, `klBall`, `robustRevenue`, Examples 1–2 (`constRobustRevenue`, `varyingRadius`, `varyingRobustRevenue`, `priorRobustRevenue`) | `tex/preliminaries.tex` (§2.1–§2.2) |
| `ObjectiveDefs` | Dual objectives (`pmfDualObj`, `constDualObj`, `varyingDualObj`, `varyingDualBound`, `pr2bvObj`) and constrained optimization (`IsOptAssortment`, `optAssortmentValue`, `subOpt`, `symmDiffCard`) | `tex/preliminaries.tex`, `tex/algorithm.tex`, `tex/appendix/computation.tex` |
| `AlgorithmDefs` | Offline `datasetMeasure`, `ValidChoices`, rank-breaking (`obsCount`, `tauCount`, `tauZeroCount`, `pHat`, `pLCB`, `vLCB`), `effectiveWeight`, `IsPR2BCOutput`, `IsPR2BVOutput`, `HasItemwiseCoverage` | `tex/preliminaries.tex` (§2.3), `tex/algorithm.tex` (§4, Algs 1–2) |
| `Duality` | Strong KL-DRO duality (Proposition 2.1), conditioning equivalence, unconstrained prefix optimality (Proposition 3.1), uniform-revenue top-`K` optimality (Proposition 3.2) | `tex/preliminaries.tex` (§2.1–§3), `tex/appendix/computation.tex` (App. A.1–A.2) |
| `Monotonicity` | Optimal-item thresholds and optimal-assortment monotonicity for Examples 1–2 (amended Lemma 5.5 and Lemmas D.1–D.4) | `tex/sketches.tex` (§5.3), `tex/appendix/lemmas.tex` (App. D) |
| `Concentration` | Binary KL-Bernstein inversion, rank-breaking concentration (`lem_concentration`, `lem_concentration_2`, Lemmas D.5–D.6), envelope bound (Lemma D.7) | `tex/appendix/lemmas.tex` (App. D) |
| `PackingAndKL` | Gilbert–Varshamov sparse packing (Lemma B.2), hard classes `𝒱`/`𝒱_uni`, KL bounds (Lemmas B.5, B.8), Fano inequality (Lemma D.8), minimax `Δ` rates (Lemmas B.4, B.7) | `tex/appendix/proof_main_jin.tex` (App. B.3), `tex/appendix/lemmas.tex` (App. D) |
| `ComputationCurves` | Shifted curves `gCurveShift`, repaired intersection bound (Lemma A.2), derivative unimodality & `QuasiconvexOn`, `gMinFun` / `gMinVarying` | `tex/appendix/computation.tex` (App. A.3) |
| `ComputationEval` | Monotonicity `varyingDualBound_mono_assortment` (`B(S, v) ≤ B([N], v)`), `selectTopK`, 1D bisection `minimizeGOnInterval`, approximate `G`-evaluator `evalApproxG` (Alg 4) | `tex/appendix/computation.tex` (App. A.3, Alg 4) |
| `Computation` | Outer bisection `solveOptAssortmentVarying` (Alg 3), `solveOptAssortmentConst`, `nonRobustBisect`, repaired Theorem A.5 (`thm_computation_new_{correctness,complexity}`), Proposition 3.3 (`prop_optimal_set_general_*`) | `tex/preliminaries.tex` (§3, Prop. 3.3), `tex/appendix/computation.tex` (App. A.3, Alg. 3, Thm. A.5) |
| `LowerBoundsConst` | Example 1 `[4K]` reductions, Step-2.1 dual bounds, and minimax lower bounds (`thm_lower_bound_1_nonuniform`, `thm_lower_bound_1_uniform`, Theorem 5.2) | `tex/theory.tex` (§5.1.2), `tex/appendix/proof_main_jin.tex` (App. B.3) |
| `LowerBoundsVary` | Example 2 `v_tot`/`a†` bounds, `[4K]` reductions (Lemma C.3), Step-2.1 dual bounds, minimax lower bounds (`thm_lower_bound_new_1_{nonuniform,uniform}`, Theorem 5.4) | `tex/theory.tex` (§5.2.2), `tex/appendix/proof_main_new.tex` (App. C.3) |
| `UpperBoundsCommon` | `minObsCount`, `cRho`, shared perturbation inequalities, logarithmic & effective-weight sums | `tex/appendix/proof_main_jin.tex`, `tex/appendix/proof_main_new.tex` |
| `UpperBoundsSharp` | Sharp-constant versions of Theorems B.1 and C.1 (`8, 16` and `4, 8`) | `tex/appendix/proof_main_jin.tex`, `tex/appendix/proof_main_new.tex` |
| `UpperBoundsConst` | General, non-uniform (`O(K)`), and uniform (`O(√K)`) upper bounds for PR²B-C (Theorems B.1 and 5.1) | `tex/theory.tex` (§5.1.1), `tex/appendix/proof_main_jin.tex` (App. B.1–B.2) |
| `UpperBoundsVary` | General, non-uniform, and uniform upper bounds for PR²B-V (Theorems C.1 and 5.3) | `tex/theory.tex` (§5.2.1), `tex/appendix/proof_main_new.tex` (App. C.1–C.2) |
| `Witnesses` | Joint non-vacuity and concrete dataset witnesses for Theorems 5.1–5.4, Theorem A.5, and Proposition 3.3 | Cross-cutting |
| `Errata` | Compiling counterexamples on genuine MNL instances for all four source statement discrepancies | `## Formalization Notes` |
