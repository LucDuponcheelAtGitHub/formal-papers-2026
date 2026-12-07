# Maximum Spanning Trees of Random Geometric Graphs With Independent Edge Weights (`arXiv:2608.08529v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This folder contains a formalization in Lean 4 of Ghurumuruhan Ganesan, *Maximum Spanning Trees of Random Geometric Graphs With Independent Edge Weights* (`arXiv:2608.08529v1`, `max_wt_mst15.tex`), compiled entirely inside `namespace Papers.arxiv_2608_08529`.

All definitions, theorems, illustrative asymptotic examples, the deterministic-location variance remark, and the five formal counterexamples in `Errata.lean` are verified with zero `sorry`s strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero external megatheorem or conjecture axioms. All source discrepancies identified during formalization (the `max` vs. `sSup` quantile definition, the Erdős–Rényi lower summation index `l = 1`, the closed-ray bound at atoms, the exponential `IsTailRegular` constant `C = (A₁ / A₂) ^ (s / α)`, and the quantifier order in Theorem 1(b)) are amended in the main theorems and documented with formal counterexamples in [Formalization Notes](#formalization-notes) and [`Errata.lean`](Papers/arxiv_2608_08529/Errata.lean).

## Formalization Notes

This document records the source statement discrepancies and clarifications encountered while formalizing Ghurumuruhan Ganesan, *Maximum Spanning Trees of Random Geometric Graphs With Independent Edge Weights* (`arXiv:2608.08529v1`, `max_wt_mst15.tex`). Every amended formulation holds under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), and each of the five discrepancies below is accompanied by a formal counterexample theorem proved under standard Lean axioms in [`Errata.lean`](Papers/arxiv_2608_08529/Errata.lean).

### Formalized Statement Discrepancies

### 1. Non-Existence of `max` in `\eqref{h_def}` (`max_wt_mst15.tex:204`)

- **Source text**: Defines $H(z) := \max \{x : F_c(x) \ge 1/z\}$ for $z > 0$, where $F_c(x) = \mathbb{P}(W(f) > x)$ is the strictly right-open complementary cumulative distribution function.
- **Note**: When the edge-weight distribution has atoms, the set $\{x > 0 : F_c(x) \ge 1/z\}$ need not be closed from the right and need not admit a maximum.
- **Formal counterexample**: `Papers.arxiv_2608_08529.erratum_h_def_not_isGreatest` proves that for $\mu_W = \frac{1}{2}\delta_1 + \frac{1}{2}\delta_2$ (a positive probability measure satisfying `IsTailRegular μW 1 2 4`) and $z = 4/3$, $\{x > 0 : (4/3)^{-1} \le F_c(x)\} = (0, 1)$ has no greatest element.
- **Formalization**: `Quantile.lean` defines `weightQuantile μW z := sSup {x : ℝ | 0 < x ∧ z⁻¹ ≤ ccdf μW x}` (defaulting to `0` on empty sets), which agrees with the maximum whenever a greatest element exists and yields `inv_le_ccdf_half_weightQuantile`, `ccdf_lt_inv_of_weightQuantile_lt`, and `measureReal_Ici_lt_inv_of_gt_weightQuantile`.

### 2. Lower Summation Limit $l = 3$ in `\eqref{gilma}` and `\eqref{gilpa}` (`max_wt_mst15.tex:337-342`)

- **Source text**: Bounds the disconnection probability of the Erdős–Rényi subgraph $G_i$ on $n_i$ vertices by summing over labeled trees of size $3 \le l \le n_i / 2$:
  $$\mathbb{P}(E_{\mathrm{con}}^c(i, \mathcal{V}) \mid n_i) \le \sum_{l=3}^{n_i/2} \binom{n_i}{l} l^{l-2} p_n^{l-1} (1 - p_n)^{l(n_i - l)}.$$
- **Note**: Disconnected graphs whose smallest connected component has size $l = 1$ (an isolated vertex) or $l = 2$ (an isolated edge) are omitted. For $2 \le n_i \le 5$ and $0 < p < 1$, the sum over $l \ge 3$ is empty ($0$) while disconnection occurs with positive probability; even for larger $n_i$ (e.g., $n_i = 6, p = 1/100$), the $l \ge 3$ sum underestimates the probability of an isolated vertex.
- **Formal counterexample**: `Papers.arxiv_2608_08529.erratum_gilma_sum_from_three_false` proves that for $n_i = 2$ and $0 < p < 1$, the disconnection probability equals $1 - p > 0$ while both `\eqref{gilma}` and `\eqref{gilpa}` sums over `Finset.Icc 3 (2 / 2)` vanish.
- **Formalization**: `ChernoffAndConnectivity.lean` proves `measureReal_not_connected_le_sum`, `measureReal_not_connected_le_geometric`, and `measureReal_not_connected_le_exp` with lower index `l = 1` (covering sizes $1 \le l \le n_i / 2$).

### 3. Closed-Ray Bound `\eqref{betty_gilpin}` at Atoms and Small Quantiles (`max_wt_mst15.tex:539-542`)

- **Source text**: Claims for any edge $f$ and integer $j \ge 1$ (with $y_n = H(n r_n^2 p_n)$) that
  $$\mathbb{P}_{\mathrm{nei}}(W(f) \ge 2 j y_n) \le \frac{C}{j^s} \mathbb{P}(W(f) \ge 2 y_n) \le \frac{C}{j^s} \cdot \frac{1}{n r_n^2 p_n}.$$
- **Note**: Two edge cases affect this bound: (a) if $2 y_n \le x_0$, the tail-regularity assumption `\eqref{dilpax}` (stated for $x > x_0$) does not yet apply at $x = 2 y_n$; (b) at an atom of $\mu_W$, the closed-ray probability $\mathbb{P}(W(f) \ge 2 y_n)$ can strictly exceed $F_c(2 y_n)$ and $1 / (n r_n^2 p_n)$ (and likewise at $2 j y_n$).
- **Formal counterexample**: `Papers.arxiv_2608_08529.erratum_betty_gilpin_false` constructs $\mu_W = \frac{2}{3}\delta_1 + \frac{1}{3}\delta_{10}$ satisfying `IsTailRegular μW 1 100 3` and shows that at $z = 2, j = 2$, `weightQuantile μW 2 = 1` and $\mu_W([4, \infty)) = 1/3 > 1/16 = C / (j^s z)$.
- **Formalization**: `Quantile.lean` (`IsTailRegular.measureReal_Ici_two_mul_le`) establishes the bound once $(3/2) H(z) > x_0$ (using $F_c((3/2) H(z)) \le 1/z$ by monotonicity and closed-ray comparison at $(3/2) < 2$), and `UpperTailMoments.lean` (`exists_quantile_threshold`) supplies a finite threshold $Z_0(\mu_W, C, x_0, s) \ge 2$ above which $\mu_W([2 j H(z), \infty)) \le C / (j^s z)$ holds uniformly across both bounded-support and unbounded-tail distributions.

### 4. Constant $C = 1$ in the Exponential `\eqref{dilpax}` Illustration (`max_wt_mst15.tex:242`)

- **Source text**: Under $e^{-A_1 x^\alpha} \le F_c(x) \le e^{-A_2 x^\alpha}$ for large $x$, asserts for every $s > 0$, $a > 1$, and large $x$ that
  $$F_c(a x) \le e^{-A_2 a^\alpha x^\alpha} \le \frac{1}{a^s} e^{-A_1 x^\alpha} \le \frac{1}{a^s} F_c(x).$$
- **Note**: When $A_2 < A_1$ and $1 < a < (A_1 / A_2)^{1/\alpha}$, we have $A_2 a^\alpha < A_1$, so $e^{-A_2 a^\alpha x^\alpha} > e^{-A_1 x^\alpha} > a^{-s} e^{-A_1 x^\alpha}$ for every $x > 0$ and $s > 0$. Moreover, an exponential-tail staircase measure with $A_2 < A_1$ can fail `\eqref{dilpax}` with $C = 1$ for every $x_0' > 0$ and $s > 0$.
- **Formal counterexample**: `Papers.arxiv_2608_08529.erratum_exponential_dilpax_const_one_false` proves both the pointwise violation of $a^{-s} e^{-A_1 x^\alpha} \ge e^{-A_2 (a x)^\alpha}$ for all $1 < a < (A_1 / A_2)^{1/\alpha}$ and that the probability measure $\mu_W = \sum_{k=0}^{\infty} p_k \delta_{2^k}$ (with dyadic tail masses matching $e^{-2^k}$) satisfies `IsExponentialTail μW 2 1 1 1` while failing `IsTailRegular μW 1 x₀' s` for all $x_0' > 0$ and $s > 0$.
- **Formalization**: `Examples.lean` proves `IsExponentialTail.isTailRegular_general` for all $0 < A_2 \le A_1$ and $s > 0$ with scaling constant $C = (A_1 / A_2)^{s/\alpha}$ (specializing to $C = 1$ when $A_1 = A_2$ in `IsExponentialTail.isTailRegular`, while `IsExponentialTail.eventually_ccdf_mul_le` recovers constant $1$ when $a > (A_1 / A_2)^{1/\alpha}$).

### 5. Quantifier Order over Edge-Weight Laws in Theorem 1(b) (`max_wt_mst15.tex:213-222`)

- **Source text**: States Theorem 1(b) with constants $\gamma_2, \gamma_3 > 0$ without explicitly clarifying whether $\gamma_2$ may depend on the distribution $F_c$ (via $x_0$ and the lower quantile behavior $H(2)$) or only on $(\epsilon_1, \epsilon_2, C, x_0, s)$.
- **Note**: Because the proof absorbs an $O(n^2 e^{-C_1 n r_n^2 p_n})$ bad-event error into $\gamma_2 n H(n r_n^2 p_n)$, if $(\gamma_2, M)$ were chosen uniformly over all positive $(C, x_0, s)$-tail-regular measures $\mu_W$, one could still keep $n r_n^2 p_n \ge M \log n$ fixed while shrinking almost all weight mass near $0$ (making $H(n r_n^2 p_n) \to 0$) and placing small Pareto mass $1 / (2 n r_n^2 p_n)$ at weight $\ge 1$, violating $\mathbb{E}[\tau_n] \le \gamma_2 n H(n r_n^2 p_n)$.
- **Formal counterexample**: `Papers.arxiv_2608_08529.erratum_thm_mst_max_upper_uniform_over_laws_false` proves that for every $\gamma_2 > 0$ and $M > \gamma_2$, there exist $n \ge 2$, $r \in (0, 1)$, $p \in (0, 1]$ with $M \log n \le n r^2 p$, a bounded-density law $\mu_X$ (`HasBoundedSquareDensity μX 1 1`), and a $(1, 1, 4)$-tail-regular positive law $\mu_W$ such that $\gamma_2 n H(n r^2 p) < \mathbb{E}[\tau_n]$.
- **Formalization**: `UpperDeviation.lean` provides both forms: `thm_mst_max_upper` (fixing $\mu_W$ before $\gamma_2$, matching standard asymptotic notation where $F_c$ is fixed and $n \to \infty$) and `thm_mst_max_upper_uniform` (giving $(\gamma_2, \gamma_3)$ depending only on $\epsilon_1, \epsilon_2, C, x_0, s$ together with the explicit law-dependent regime threshold $Z_0(\mu_W) \le n r^2 p$).

### Proof & Remark Clarifications

1. **Bounded-support edge-weight laws in Theorem 1(b) (`max_wt_mst15.tex:569,640`)**: The intermediate steps $H(n r_n^2 p_n) \ge \epsilon_0$ and $H(2)/2 \le 2 H(n r_n^2 p_n)$ still allow compactly supported laws (whose support ends below $2 x_0$), where `\eqref{dilpax}` holds trivially with $F_c(2 x_0) = 0$. `exists_quantile_threshold` in `UpperTailMoments.lean` handles both bounded-support and unbounded-tail laws uniformly.
2. **Sparsity regime and exponent $\zeta$ in Theorem 2 and examples (`max_wt_mst15.tex:659,675,680-683,691`)**: Although the remarks after Theorem 2 and in the examples mention $n r_n^2 p_n^2 \ge M \log n$ ($2\theta + 2\beta < 1$), the proof of Theorem 2 only uses $n r_n^2 p_n \ge M \log n$ ($2\theta + \beta < 1$). Both `thm_var_est` (`VarianceBounds.lean`) and `powerLaw_l2_convergence` / `exponential_l2_convergence` (`ExampleAsymptotics.lean`) are proved under the weaker condition $n r_n^2 p_n \ge M \log n$ (and $2\theta + \beta < 1$); in addition, `exponential_l2_convergence` holds for all $\zeta > 1/\alpha$ (whereas the intermediate display $\exp(-D_1 (\log n)^2)$ in `\eqref{tau_expo_est}` takes $\zeta \alpha \ge 2$).
3. **Deterministic-location remark following Theorem 2 (`max_wt_mst15.tex:661`)**: The remark states that when vertex locations $X$ are fixed, $\operatorname{Var}(\tau_n)$ is bounded by a constant multiple of $n \sigma_{\mathrm{wt}}^2 = n H(n r_n^2 p_n)^2$. Because arbitrary deterministic point sets (such as collinear or clustered configurations) cannot guarantee cell-by-cell connectivity and bounded maximum degree, `FixedLocationModel.lean` formalizes the exact grid-cell occupancy assumption (`IsRegularVertexConfig`), proves its non-vacuity (`exists_isRegularVertexConfig`), and `FixedLocationVariance.lean` proves `thm_var_est_fixed_locations` for all regular configurations.
4. **Minor typographical notes**: At `max_wt_mst15.tex:516`, $\pi x^2 / 4 \ge x^2 / 2$ and $\pi x^2 \le 4 x^2$ denote ball areas of radius $r_n$ (`volumeReal_ball_inter_unitSquare_bounds` in `Model.lean`). At `max_wt_mst15.tex:712`, $I_{\mathrm{wt}}$ refers to the single-edge replacement term $\mathbb{E}(\tau_n - \tau_n^{(n+1)})^2$ (`sum_integral_sub_tauRemEdge_sq_le` in `VarianceBounds.lean`).

## Source & Attribution

- **Title**: *Maximum Spanning Trees of Random Geometric Graphs With Independent Edge Weights*
- **Author(s)**: Ghurumuruhan Ganesan
- **Copyright**: Copyright © 2026 Ghurumuruhan Ganesan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.08529 (`arXiv:2608.08529v1`, 2026-08-09); arXiv math.PR
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Main Results

- **Deviation & Expectation Bounds (`LowerDeviation.lean`, `UpperDeviation.lean`)**:
  - **Theorem 1(a)** (`thm_mst_max_lower`, `thm_mst_max_lower_deviation`, `thm_mst_max_lower_lintegral`, `thm_mst_max_lower_expectation`): connectivity and lower deviation/expectation scaling $\tau_n \ge \gamma_1 n H(\gamma_1 n r_n^2 p_n)$ for positive edge weights when $n r_n^2 p_n \ge M \log n$.
  - **Theorem 1(b)** (`thm_mst_max_upper`, `thm_mst_max_upper_uniform`, `thm_mst_max_upper_deviation`, `thm_mst_max_upper_expectation`): connectivity and upper deviation/expectation scaling $\tau_n \le \gamma_2 n H(n r_n^2 p_n)$ under tail regularity `IsTailRegular μW C x₀ s` ($s > 2$), both with $\mu_W$ fixed before $\gamma_2$ and uniformly over weight laws once $n r_n^2 p_n \ge Z_0(\mu_W)$.
- **Variance Bound (`VarianceDecomposition.lean`, `VertexDeletionVariance.lean`, `VarianceBounds.lean`)**:
  - **Theorem 2** (`thm_var_est_of_two_lt` for $s > 2$ and `thm_var_est` for $s > 3$): Efron–Stein martingale variance bound $\operatorname{Var}(\tau_n) \le \gamma n (\sigma_{\mathrm{loc}}^2 + \sigma_{\mathrm{wt}}^2)$ separating vertex-location and edge-state/weight contributions.
- **Fixed-Location Remark (`FixedLocationModel.lean`, `FixedLocationConcentration.lean`, `FixedLocationVariance.lean`)**:
  - **Theorem 2 remark** (`thm_var_est_fixed_locations_of_two_lt` for $s > 2$ and `thm_var_est_fixed_locations` for $s > 3$): for deterministic vertex configurations `X : Fin n → Point2` satisfying grid-cell regularity `IsRegularVertexConfig` (non-vacuity proved in `exists_isRegularVertexConfig`), $\operatorname{Var}(\tau_n) \le \gamma n H(n r_n^2 p_n)^2$ under edge-state and weight randomness.
- **Power-Law & Stretched-Exponential Examples (`Examples.lean`, `ExampleAsymptotics.lean`)**:
  - Two-sided power-law (`IsPowerLawTail`) and stretched-exponential (`IsExponentialTail`) quantile asymptotics, high-probability scaling (`powerLaw_whp_deviation`, `exponential_whp_deviation`), $L^2$-convergence $\tau_n / \mathbb{E}[\tau_n] \to 1$ (`powerLaw_l2_convergence`, `exponential_l2_convergence`), and the joint Pareto-4 + uniform-square non-vacuity witness (`exists_joint_hasBoundedSquareDensity_isTailRegular`).
- **Source Discrepancies (`Errata.lean`, `## Formalization Notes`)**:
  - Five formal counterexamples under standard Lean axioms verifying the statement repairs used throughout the formalization.

## Module Map

The root export file [`Papers/arxiv_2608_08529.lean`](Papers/arxiv_2608_08529/) imports all 21 leaf modules:

| Module | Contents |
|:--- |:--- |
| [`Quantile.lean`](Papers/arxiv_2608_08529/Quantile.lean) | `ccdf`, `sSup`-based `weightQuantile`, `IsTailRegular`, closed-ray bounds, `L¹`/`L²` integrability, uniform ray second-moment estimate |
| [`ChernoffAndConnectivity.lean`](Papers/arxiv_2608_08529/ChernoffAndConnectivity.lean) | Alon–Spencer concentration, capped exponential-tilting Chernoff bounds, Erdős–Rényi disconnection estimates from $l = 1$ |
| [`GraphTree.lean`](Papers/arxiv_2608_08529/GraphTree.lean) | `deleteEdge`, `graphWeight`, `maxSpanningTreeWeight`, chain partition stitching, single-vertex/edge deletion bounds |
| [`Model.lean`](Papers/arxiv_2608_08529/Model.lean) | `Point2`, `unitSquare`, `HasBoundedSquareDensity`, snake-ordered sub-square grid (`gridSideCount`, `cellSquare`, `cellOf`), `BRGGSample`, `brggMeasure`, `brggGraph`, `maxTreeWeight` |
| [`CellOccupancy.lean`](Papers/arxiv_2608_08529/CellOccupancy.lean) | `(X, Z)` vs. `W` decoupling (`brggXZMeasure`, `brggWMeasure`), grid occupancy event `eventVert` |
| [`ConcentrationEvents.lean`](Papers/arxiv_2608_08529/ConcentrationEvents.lean) | Cell connectivity (`eventCon`), cross-edge (`eventCross`), and combined connectivity (`eventTot`) tail bounds |
| [`DegreeConcentration.lean`](Papers/arxiv_2608_08529/DegreeConcentration.lean) | `vertexDegree`, `edgeCount`, degree concentration (`eventNei`), moments of `edgeCount`, integrability of `maxTreeWeight` |
| [`GreedyWalk.lean`](Papers/arxiv_2608_08529/GreedyWalk.lean) | Greedy heavy-edge cell walk (`greedyStepVertex`, `greedyGoodCount`), spanning-tree lower bound, star/free edge locality |
| [`GreedyPathMoment.lean`](Papers/arxiv_2608_08529/GreedyPathMoment.lean) | Measurability and inductive exponential moment lower-tail bound for `greedyGoodCount` |
| [`UpperTailMoments.lean`](Papers/arxiv_2608_08529/UpperTailMoments.lean) | Dyadic edge binning (`badEdgeCount`, `heavyEdgeCount`), `exists_quantile_threshold`, squared-weight majorant expectation (`s > 2`) |
| [`LowerDeviation.lean`](Papers/arxiv_2608_08529/LowerDeviation.lean) | Theorem 1(a) (`thm_mst_max_lower`, `thm_mst_max_lower_deviation`, `thm_mst_max_lower_lintegral`, `thm_mst_max_lower_expectation`) |
| [`UpperDeviation.lean`](Papers/arxiv_2608_08529/UpperDeviation.lean) | Theorem 1(b) (`thm_mst_max_upper`, `thm_mst_max_upper_uniform`, `thm_mst_max_upper_deviation`, `thm_mst_max_upper_expectation`) |
| [`VarianceDecomposition.lean`](Papers/arxiv_2608_08529/VarianceDecomposition.lean) | Efron–Stein coordinate equivalence (`BRGGCoord`), leave-one-out proxies `tauRemVertex`/`tauRemEdge`, `variance_maxTreeWeight_le_efronStein` |
| [`VertexDeletionVariance.lean`](Papers/arxiv_2608_08529/VertexDeletionVariance.lean) | Step 1 (`I_loc`) per-vertex Efron–Stein bound (`integral_sub_tauRemVertex_sq_le`, `vertex_step_per_coord_le`) |
| [`VarianceBounds.lean`](Papers/arxiv_2608_08529/VarianceBounds.lean) | Step 2 (`I_wt`) edge-deletion bound (`sum_integral_sub_tauRemEdge_sq_le`) and Theorem 2 (`thm_var_est_of_two_lt`, `thm_var_est`) |
| [`Examples.lean`](Papers/arxiv_2608_08529/Examples.lean) | `IsPowerLawTail`, `IsExponentialTail`, quantile bounds, rate inequalities, and Pareto-4 joint witness `exists_joint_hasBoundedSquareDensity_isTailRegular` |
| [`ExampleAsymptotics.lean`](Papers/arxiv_2608_08529/ExampleAsymptotics.lean) | High-probability scaling and $L^2$-convergence (`powerLaw_whp_deviation`, `exponential_whp_deviation`, `powerLaw_l2_convergence`, `exponential_l2_convergence`) |
| [`FixedLocationModel.lean`](Papers/arxiv_2608_08529/FixedLocationModel.lean) | Fixed-location product measure `brggFixedMeasure`, Efron–Stein inequality `variance_tauFixed_le_efronStein`, `IsRegularVertexConfig`, `exists_isRegularVertexConfig` |
| [`FixedLocationConcentration.lean`](Papers/arxiv_2608_08529/FixedLocationConcentration.lean) | Fixed-location connectivity (`eventTotFixed`) and degree concentration (`eventNeiFixed`) bounds |
| [`FixedLocationVariance.lean`](Papers/arxiv_2608_08529/FixedLocationVariance.lean) | Fixed-location squared-weight majorant, edge-deletion step, and `thm_var_est_fixed_locations` |
| [`Errata.lean`](Papers/arxiv_2608_08529/Errata.lean) | Five formal counterexamples under standard Lean axioms (`erratum_*`) |

Upstream canonical libraries reused include `Mathlib` (notably `EuclideanSpace ℝ (Fin 2)`, `SimpleGraph`, `Measure.pi`, `paretoMeasure`, `ProbabilityTheory.bernoulliMeasure`, `Var[X; μ]`), `TauCeti` (`TauCeti.Combinatorics.SimpleGraph.Acyclic`), and three `PaperLib` modules:
- `PaperLib.Combinatorics.LabeledTree.Cayley` (`SimpleGraph.fintypeCard_isTree`)
- `PaperLib.Probability.Concentration.MultiplicativeChernoff`
- `PaperLib.Probability.SpikedSampleCovariance.ProductSpiked.ResolventVariance` (`ProbabilityTheory.variance_le_sum_integral_sub_sq_efronStein`)

## Source Correspondence

| Source Reference (`max_wt_mst15.tex`) | Lean Declaration(s) |
|:--- |:--- |
| Section 2, `\eqref{x_dist}`–`\eqref{f_eq}` | `bernoulliBoolMeasure`, `ccdf`, `HasBoundedSquareDensity`, `BRGGSample`, `brggMeasure`, `brggGraph`, `maxTreeWeight` |
| Section 2, `\eqref{h_def}` (line 204) | `weightQuantile` (repaired `sSup`; disproved `max` in `erratum_h_def_not_isGreatest`) |
| Theorem 1(a), `\eqref{low_dev}` (lines 206–212) | `thm_mst_max_lower`, `thm_mst_max_lower_deviation`, `thm_mst_max_lower_lintegral`, `thm_mst_max_lower_expectation` |
| Theorem 1(b), `\eqref{dilpax}`, `\eqref{up_dev}` (lines 213–222) | `IsTailRegular`, `thm_mst_max_upper`, `thm_mst_max_upper_uniform`, `thm_mst_max_upper_deviation`, `thm_mst_max_upper_expectation` |
| Power-law example, `\eqref{tau_n_power_law}` (lines 235–240) | `IsPowerLawTail`, `IsPowerLawTail.isTailRegular`, `IsPowerLawTail.weightQuantile_bounds`, `powerLaw_whp_deviation` |
| Exponential example, `\eqref{tau_n_exponential}` (lines 242–246) | `IsExponentialTail`, `IsExponentialTail.isTailRegular`, `IsExponentialTail.isTailRegular_general`, `IsExponentialTail.weightQuantile_bounds`, `exponential_whp_deviation` |
| Alon–Spencer concentration, `\eqref{conc_est_f}` (lines 297–301) | `measureReal_abs_sum_sub_ge_le`, `hasLaw_binomial_abs_sub_ge_le` |
| Figure 1 (`squares.eps`), `\eqref{e_vert_i_def}`–`\eqref{e_vert_est}` (lines 304–332) | `gridSideCount`, `cellSquare`, `cellOf`, `eventVert`, `exists_const_measureReal_compl_eventVert_le` |
| Erdős–Rényi connectivity, `\eqref{gilma}`–`\eqref{e_tot_est}` (lines 335–379) | `edgeGraph`, `measureReal_not_connected_le_sum`, `measureReal_not_connected_le_geometric`, `measureReal_not_connected_le_exp`, `eventCon`, `eventCross`, `eventTot`, `exists_const_measureReal_compl_eventTot_le` |
| Partition stitching & greedy walk, `\eqref{neha_tits}`–`\eqref{tau_nn_ax}` (lines 382–495) | `sum_maxSpanningTreeWeight_induce_le_of_chain`, `greedyStepVertex`, `greedyGoodCount`, `measureReal_greedyGoodCount_le_twelfth_le` |
| Degree concentration & binning, `\eqref{e_nei_est}`–`\eqref{betty_gilpin}` (lines 508–573) | `volumeReal_ball_inter_unitSquare_bounds`, `eventNei`, `exists_const_measureReal_compl_eventNei_le`, `maxTreeWeight_le_binned_sum`, `exists_quantile_threshold`, `IsTailRegular.measureReal_Ici_two_mul_le` |
| Upper deviation events, `\eqref{e_low_est}`–`\eqref{jelly}` (lines 576–640) | `badEdgeCount`, `heavyEdgeCount`, `thm_mst_max_upper_uniform`, `thm_mst_max_upper` |
| Theorem 2, `\eqref{sigma_loc_exp}` (lines 654–658) | `thm_var_est_of_two_lt` (`s > 2`), `thm_var_est` (`s > 3`) |
| Fixed-location Theorem 2 remark (line 661) | `brggFixedMeasure`, `IsRegularVertexConfig`, `exists_isRegularVertexConfig`, `thm_var_est_fixed_locations_of_two_lt`, `thm_var_est_fixed_locations` |
| Power-law $L^2$ convergence, `\eqref{l2_conv_power}` (lines 667–676) | `powerLaw_l2_upper_and_tendsto`, `powerLaw_l2_convergence` |
| Exponential $L^2$ convergence, `\eqref{tau_expo_est}`, `\eqref{l2_conv_expo}` (lines 680–691) | `exponential_l2_upper_and_tendsto`, `exponential_l2_convergence` |
| Efron–Stein decomposition & Step 1, Figure 2 (`sub_tree4.eps`), `\eqref{var_est_am}`–`\eqref{i_loc_est_tot}` (lines 693–826) | `variance_maxTreeWeight_le_efronStein`, `tauRemVertex`, `maxSpanningTreeWeight_le_induce_compl_singleton_add`, `IsTailRegular.setIntegral_sq_Ioi_le`, `integral_sub_tauRemVertex_sq_le`, `vertex_step_per_coord_le` |
| Step 2 edge deletion, `\eqref{madai_ax}`–`\eqref{i_one_est_ax}` (lines 829–902) | `tauRemEdge`, `sub_maxSpanningTreeWeight_deleteEdge_nonneg`, `sub_maxSpanningTreeWeight_deleteEdge_le`, `sum_tree_sq_le_four_mul_add_sum_heavy`, `integral_tree_sq_sum_le`, `sum_integral_sub_tauRemEdge_sq_le` |

## Statement Clarifications

Five formal counterexamples under standard Lean axioms are proved in [`Errata.lean`](Papers/arxiv_2608_08529/Errata.lean) and detailed in [Formalization Notes](#formalization-notes), alongside clarifications on bounded-support weight laws, the weaker sparsity assumption $n r_n^2 p_n \ge M \log n$ ($2\theta + \beta < 1$) and threshold $\zeta > 1/\alpha$ in Theorem 2 and the $L^2$-convergence examples, and deterministic cell regularity (`IsRegularVertexConfig`) in the fixed-location remark.

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2608_08529'
lake exe axioms --module 'Papers.arxiv_2608_08529'
```
