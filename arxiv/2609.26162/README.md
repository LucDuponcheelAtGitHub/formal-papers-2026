# Extremal Spanning Trees of Random Marked Graphs with Independent Edge Weights (`arXiv:2609.26162v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`, `module` system) of Ghurumuruhan Ganesan, *"Extremal Spanning Trees of Random Marked Graphs with Independent Edge Weights"* (`mst_cmb_pap16.tex`, `arXiv:2609.26162v1`).

## Formalization Notes

The notes below record statement discrepancies and missing boundary/domain hypotheses encountered while formalizing Ghurumuruhan Ganesan, *"Extremal Spanning Trees of Random Marked Graphs with Independent Edge Weights"* (`arXiv:2609.26162v1`, `mst_cmb_pap16.tex`). Each entry cites the exact compiled location in `mst_cmb_pap16.tex` (`arXiv:2609.26162v1`), provides a compiling counterexample or boundary domain-ill-definedness lemma on the paper's canonical probability space, and describes the corresponding repaired Lean theorem.

---

### 1. Theorem 2.3(a): Shared Constant $\theta$ in Threshold and Deviation Bound

- **Compiled source**: `mst_cmb_pap16.tex`, Section 2, Theorem 2.3(a) (`thm_spat_mast`, lines 336–338, eq. `(2.18)`); Section 6 (line 1238).
- **Note**: The statement of Theorem 2.3(a) uses a single constant $\theta > 0$ in both the connectivity threshold $p \ge \theta (\log n)/n$ and the lower bound
  $$\mathbb{P}\!\left(E_{con} \cap \left\{\chi_n \ge \theta n (np)^{\alpha/2}\right\}\right) \ge 1 - e^{-\theta np} - n \exp(-\theta/p).$$
  For $0 < \theta < 1$, choosing $p_n = \theta (\log n)/n$ sits below the random-graph connectivity threshold, so $\mathbb{P}(E_{con}) \to 0$; for $\theta \ge 1$, taking deterministic unit weights $W \equiv 1$, $\alpha = 0$, and $p_n = n^{-1/2}$ gives $\chi_n \le n - 1 < \theta n$, making the event empty for all $n \ge 2$. In Section 6 (line 1238), the proof itself chooses a separate large constant $M > 0$ for $np \ge M \log n$.
- **Counterexample**: [`thm_spat_mast_a_single_theta_counterexample`](Papers/arxiv_2609_26162/SpatialMast.lean) verifies that for every $\theta > 0$ there is a sequence $p_n \to 0$ with $\theta (\log n)/n \le p_n < 1$ violating `(2.18)` for all large $n$.
- **Formalization**: [`thm_spat_mast_a`](Papers/arxiv_2609_26162/SpatialMast.lean) and [`thm_spat_mast`](Papers/arxiv_2609_26162/SpatialMast.lean) introduce separate existential constants $M > 0$ (for $p \ge M (\log n)/n$) and $\theta > 0$ (for the bound `(2.18)`).

### 2. Corollary 2: Tail Exponent for $L^2$ Convergence and Proof/Display Typos

- **Compiled source**: `mst_cmb_pap16.tex`, Section 2, Corollary 2 (`cor_example_two`, lines 358–370, eq. `(2.20)`); Section 7 (lines 1347, 1386, 1395, 1397).
- **Statement discrepancies**:
  1. **Second-moment regime ($s > 1$ vs. $s > 2$)**: Corollary 2(a) (lines 361–365) assumes $s > 1$ in `(2.20)` while asserting both two-sided high-probability bounds (derived in Section 7 via Chebyshev and Theorem 2.2, which assumes $s > 3$) and $L^2$ convergence $\chi_n / \mathbb{E}\chi_n \to 1$. For $1 < s \le 2$, Pareto($s$)-tailed edge weights satisfy `(2.20)` while having $\mathbb{E}[W^2] = \infty$, so $\chi_n \notin L^2$ for every $n \ge 2$.
  2. **Omitted $\mathbb{E}$ and notation swaps**: In Corollary 2(b) (line 368), the expectation display writes $C_1 n (np)^{\alpha/2} \le \chi_n \le C_2 n (np)^{\alpha/2}$ without $\mathbb{E}$ (compare line 367 with $\nu_n$, Theorem 2.3(b) `(2.19)`, and Section 7 line 1395); lines 1395 and 1397 also print $\tau_n$ instead of $\chi_n$.
  3. **Unstated continuity invocation**: Section 7 (line 1347) treats large-$x$ continuity of $F_c$ as part of Corollary 2, though `(2.20)` gives two-sided power-law tail bounds without continuity.
- **Counterexample**: [`cor_example_two_a_not_memLp_two`](Papers/arxiv_2609_26162/MastSpatialCorollary.lean) constructs, for any $1 < s \le 2$ and $0 < \alpha < 2/(s+1)$, an exact Pareto($s$) law with $\mathbb{P}(W > x) = x^{-s}$ ($x \ge 1$) such that $\mathbb{E}[\chi_n^2] = \infty$ and $\chi_n \notin L^2$ for all $n \ge 2$.
- **Formalization**: [`cor_example_two_a`](Papers/arxiv_2609_26162/MastSpatialCorollary.lean) proves the full two-sided high-probability, expectation, and $L^2$ conclusions under $2 < s$, [`cor_example_two_a_expectation`](Papers/arxiv_2609_26162/MastSpatialCorollary.lean) preserves $1 < s$ for the full two-sided high-probability bounds and two-sided expectation bounds (everything except $L^2$ convergence, which fails for $1 < s \le 2$), and both avoid assuming continuity of $F_c$ by building a direct witness for `thm_max_cst_low_of_witness`. [`cor_example_two_b`](Papers/arxiv_2609_26162/MastSpatialCorollary.lean) and [`cor_example_two_b_exp`](Papers/arxiv_2609_26162/MastSpatialCorollary.lean) state the expectation bounds on $\mathbb{E}\chi_n$.

### 3. Theorem 2.4: Domain Guard Avoiding Undefined Endpoint $H(1)$ at $p = \lambda (\log n)/n$

- **Compiled source**: `mst_cmb_pap16.tex`, Section 2, eq. `(2.21)` (`h_def`, line 381) and Theorem 2.4 (`thm_min_cst_weak`, lines 392–404, eqs. `(2.23)`–`(2.25)`).
- **Note**: Theorem 2.4 assumes $p \ge \lambda (\log n)/n$ and defines $\varphi_n(\lambda) := H(\lambda (\log n)/(np))$, where $H(z) := \max\{x > 0 : F(x) \le z\}$. At the boundary $p = \lambda (\log n)/n$, the argument $\lambda (\log n)/(np)$ equals $1$. Because $F(x) \le 1$ for every $x \in \mathbb{R}$ and **every** probability measure $\nu$ (whether bounded- or unbounded-support), $\{x > 0 : F(x) \le 1\} = (0, \infty)$ is never bounded above, so $\max\{x > 0 : F(x) \le 1\}$ fails to exist in $\mathbb{R}$; its extended-real supremum is $H(1) = +\infty$ (under which the upper bounds `(2.23)` and `(2.24)` hold trivially rather than failing).
- **Domain lemma**: [`thm_min_cst_weak_boundary_counterexample`](Papers/arxiv_2609_26162/MstWeak.lean) proves `¬ BddAbove {x : ℝ | 0 < x ∧ cdf ν x ≤ 1}` for every probability measure $\nu$, verifies Conditions `(I)` and `(II)` and $H(z) \to +\infty$ as $z \to 1^-$ for $\mathrm{Exp}(1)$ edge weights and unit cost factor, and shows that at $p_n = \lambda (\log n)/n$ (for any $\lambda > 0$), $\lambda (\log n)/(np_n) = 1$ hits the undefined endpoint.
- **Formalization**: [`thm_min_cst_weak`](Papers/arxiv_2609_26162/MstWeak.lean) requires $2\lambda (\log n)/n \le p$ as a domain guard so that $\lambda (\log n)/(np) \le 1/2 < 1$ stays strictly inside the finite domain of $H$.

### 4. Corollary 3 (Example 2): Inverted Role of $g_n = o(1)$ Under `(2.12)`

- **Compiled source**: `mst_cmb_pap16.tex`, Section 2, Example 2 & Corollary 3 (`cor_mst_repeat`, lines 409–425, eqs. `(2.26)`–`(2.27)`); Section 11 (line 2025).
- **Note**: Example 2 (line 409) cites `(2.12)`, where $\mathbb{P}(X_i = 0) = g_n = 1 - \mathbb{P}(X_i = 1)$ and $X_i = 0$ indicates that terminal $a_i$ has a repeater, while setting $g_n = o(1)$ to *"install as many repeaters as possible"* (line 415) and bounding $\mathbb{E}r^2(x, X_1) \le 1 + h_n^2 g_n$ in Section 11 (line 2025). Under literal `(2.12)` with $g_n = o(1)$, terminals fail to have repeaters with probability $1 - g_n \to 1$, so penalty $h_n \to \infty$ applies on almost all edges and `(2.26)`–`(2.27)` fail.
- **Counterexample**: [`cor_mst_repeat_literal_gn_counterexample`](Papers/arxiv_2609_26162/MstRepeaterCorollary.lean) takes $g_n = (n+2)^{-2}$, $h_n = n + 2$, $\beta = 1/2$, and uniform $[0, 1]$ weights under literal `(2.12)`, proving that every hypothesis of Corollary 3 holds while both upper bounds `(2.26)` and `(2.27)` fail for all $\delta_2 > 0$ and all sufficiently large $n$.
- **Formalization**: [`cor_mst_repeat`](Papers/arxiv_2609_26162/MstRepeaterCorollary.lean) assigns the small probability $q_n = o(1)$ to the non-repeater mark ($\mathbb{P}(X_i = 1) = q_n$, $\mathbb{P}(X_i = 0) = 1 - q_n$), matching the Section 11 bound $\mathbb{E}r^2(x, X_1) \le 1 + h_n^2 q_n$.

### 5. Theorem 2.5: Edge-Weight Moment Hypothesis and Lower-Index / Boundary `H(1)` Guard

- **Compiled source**: `mst_cmb_pap16.tex`, Section 2, Theorem 2.5 (`thm_min_cst_strong`, lines 433–451, eqs. `(2.28)`–`(2.31)`); Section 9 (lines 1793, 1804, 1895, 1903).
- **Statement discrepancies**:
  1. **Omitted finite-moment hypothesis in `(2.30)`**: Hypotheses `(A)` and `(B)` restrict $F(x)$ only near the origin ($0 < x < x_0 / k$) without controlling the upper tail, whereas Section 9 line 1903 (`thmix_ax_3`) applies Cauchy–Schwarz on $E_{nice}^c$, which uses $\mathbb{E}[W^2] < \infty$. Without an integrable weight hypothesis, $\mathbb{E}[\tau_n]$ can be $+\infty$.
  2. **Boundary $np = \kappa \log n$ and starting index $j_0 = \kappa (\log n)/p$ in `(2.31)`**: Allowing $np = \kappa \log n$ puts $\varphi_n = H(1)$, and starting the sums in `(2.31)` at $j = \kappa (\log n)/p$ evaluates $H(\kappa (\log n)/(jp)) = H(1)$ at the initial term even when $np > \kappa \log n$. For every probability measure $\nu$, $\{x > 0 : F(x) \le 1\} = (0, \infty)$ is not bounded above, so $H(1)$ fails to exist in $\mathbb{R}$, while at $np = \kappa \log n$ both $\nu_{wt}$ and $\mu_{wt}$ become empty sums ($\nu_{wt} = \mu_{wt} = 0$, making $\nu_{wt}^2 / (\kappa \mu_{wt})$ an indeterminate $0/0$). In Section 9 (lines 1793, 1804, 1895), the proof operates strictly above the threshold and indexes only strictly positive terms.
- **Counterexamples & domain lemma**:
  - [`thm_min_cst_strong_not_integrable_counterexample`](Papers/arxiv_2609_26162/MstStrong.lean) exhibits a positive weight law satisfying `(A)` and `(B)` (`CdfLogScaling`) with $\mathbb{E}[W] = \infty$, so $\mathbb{E}[\tau_n] = \infty$ for all $n \ge 2$ and $p \in (0, 1)$.
  - [`thm_min_cst_strong_boundary_counterexample`](Papers/arxiv_2609_26162/MstStrong.lean) proves `¬ BddAbove {x : ℝ | 0 < x ∧ cdf ν x ≤ 1}` for every probability measure $\nu$, and for $\mathrm{Exp}(1)$ weights verifies both the empty-sum degeneracy ($\nu_{wt} = \mu_{wt} = 0$) and argument $1$ at $p_n = \kappa (\log n)/n$ and the literal $j_0 = \kappa (\log n)/p = m$ evaluation at argument $1$ for even sizes $n = 2m$ above threshold.
- **Formalization**: [`thm_min_cst_strong_prob`](Papers/arxiv_2609_26162/MstStrong.lean) proves the probability bound `(2.29)` without upper-tail moment assumptions, [`thm_min_cst_strong`](Papers/arxiv_2609_26162/MstStrong.lean) proves both `(2.29)` and `(2.30)` under `Integrable (fun w ↦ w ^ 2) μW`, and both require $4\kappa (\log n)/n \le p$ while starting `nuWt`/`muWt` at $\lfloor \kappa (\log n)/p \rfloor + 1$.

### 6. Theorem 2.6: Omitted Supercritical Edge-Probability Hypothesis

- **Compiled source**: `mst_cmb_pap16.tex`, Section 2, Theorem 2.6 (`thm_spat_mst`, lines 476–488, eqs. `(2.34)`–`(2.35)`); Section 10 (lines 1910, 1949, 1957, 2012).
- **Note**: The printed statement of Theorem 2.6 omits the homogeneous supercritical edge-probability condition $p(u, v) = p \ge M (\log n)/n$ ($0 < p < 1$) that Section 10 assumes throughout (`sec_pf_thm_spat_mst`). Without it, subcritical edge probabilities yield disconnected graphs with $\mathbb{E}[\tau_n] = o(n / (np)^{\alpha/2})$, violating `(2.34)` and `(2.35)`.
- **Counterexample**: [`thm_spat_mst_subcritical_counterexample`](Papers/arxiv_2609_26162/SpatialMst.lean) takes uniform $[0, 1]^2$ marks, deterministic weights $W \equiv 1$, $\alpha = 1$, and $p_n = (n + 2)^{-3}$, verifying all printed hypotheses of Theorem 2.6 while both connectivity `(2.34)` and the expectation lower bound `(2.35)` fail for all large $n$.
- **Formalization**: [`thm_spat_mst`](Papers/arxiv_2609_26162/SpatialMst.lean) includes the homogeneous supercritical hypothesis $\exists M > 0,\; M (\log n)/n \le p$ for $p \in (0, 1)$.

## Source & Attribution

- **Title**: *Extremal Spanning Trees of Random Marked Graphs with Independent Edge Weights*
- **Author(s)**: Ghurumuruhan Ganesan
- **Copyright**: Copyright © 2026 Ghurumuruhan Ganesan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.26162 (`arXiv:2609.26162`); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Version formalized**: `arXiv:2609.26162v1` (`mst_cmb_pap16.tex`, 2,434 lines up to `\end{document}`).
- **Namespace**: All declarations are isolated inside `namespace Papers.arxiv_2609_26162` across the concrete module leaves under [`Papers/arxiv_2609_26162/`](Papers/arxiv_2609_26162/).
- **Coverage & statement discrepancies**: All 16 numbered/labelled compiled statements (Theorems 2.1–2.6, Corollaries 1–4, Lemmas 1–6 across Sections 2–11) are formalized with full proofs. Six statements (`thm_spat_mast` part (a), `cor_example_two`, `thm_min_cst_weak`, `cor_mst_repeat`, `thm_min_cst_strong`, and `thm_spat_mst`) required sharpened hypotheses or domain/index guards relative to the literal preprint display; each discrepancy is paired with a compiling counterexample or domain-ill-definedness lemma and a repaired formalization documented in `## Formalization Notes`.

## Module Map

| Module | Contents |
|:--- |:--- |
| [`SpanningTree.lean`](Papers/arxiv_2609_26162/SpanningTree.lean) | Deterministic `edgeCost`, `maxSpanningTreeCost`, `minSpanningTreeCost`, matchings, edge/vertex deletion surgery, path extension, partition stitching, and bipartite cut lemmas |
| [`Distributions.lean`](Papers/arxiv_2609_26162/Distributions.lean) | Multiplicative Chernoff & Azuma–Hoeffding inequalities (`lemmax_a`, `lemmax_b`), generalized inverse CCDF/CDF calculus (`ccdf`, `invCcdf`, `invCdf`, `lemma_hz_a/b/c`), minimum-order-statistic expectation bounds (`CdfLogScaling`, `lemma_z`, `lemma_z_min`), and explicit weight distributions |
| [`SpatialGeometry.lean`](Papers/arxiv_2609_26162/SpatialGeometry.lean) | Unit square `[0, 1]^2` (`EuclideanSpace ℝ (Fin 2)`), `HasBoundedUnitSquareDensity`, grid cell tilings (`gridCell`), `spatialMastFactor`, `spatialMstFactor`, and spatial tail/CDF domination bounds |
| [`RandomMarkedGraph.lean`](Papers/arxiv_2609_26162/RandomMarkedGraph.lean) | Canonical product space `GraphConfig`, `graphMeasure`, projections (`vertexMark`, `edgeState`, `edgeWeight`), `randomGraph`, `mastCost`, `mstCost`, coordinate independence, Efron–Stein deletion bound (`variance_le_sum_delete_sq`), and vertex permutation invariance |
| [`GraphConnectivity.lean`](Papers/arxiv_2609_26162/GraphConnectivity.lean) | `UniformEdgeProb`, `BoundedAvgEdgeProb`, deleted-vertex degree concentration (`lemma_deg_a`) and connectivity (`lemma_deg_b`, `prob_induce_connected_const`) |
| [`MastLower.lean`](Papers/arxiv_2609_26162/MastLower.lean) | Section 4 MAST lower-bound machinery (`mast_lower_bound_weak`, `thm_max_cst_low_of_witness`, `thm_max_cst_low`) |
| [`MastUpper.lean`](Papers/arxiv_2609_26162/MastUpper.lean) | Section 5 dyadic segmentation & Efron–Stein variance bounds (`mastCost_expectation_le_of_tail`, `mastCost_variance_le_of_tail`, `lemma_max_cst_up`, `thm_max_cst_up`) |
| [`SpatialMastUpper.lean`](Papers/arxiv_2609_26162/SpatialMastUpper.lean) | Spatial MAST upper-tail moments, logarithmic factor `spatialMastNu`, `thm_spat_mast_b`, and `1 ≤ α` infinite-second-moment theorem (`spatialMast_edgeCostMeasure_sq_not_integrable`) |
| [`SpatialMastHeavyTail.lean`](Papers/arxiv_2609_26162/SpatialMastHeavyTail.lean) | Sharp `1 < s` spatial MAST heavy-tail high-probability upper bound (`spatialMast_whp_upper_of_heavy_tail`) via single-level truncation and Efron–Stein variance estimation |
| [`SpatialMast.lean`](Papers/arxiv_2609_26162/SpatialMast.lean) | Section 6 grid-matching MAST lower bound (`thm_spat_mast_a`), combined Theorem 2.3 (`thm_spat_mast`), and single-$\theta$ counterexample (`thm_spat_mast_a_single_theta_counterexample`) |
| [`MastRepeaterCorollary.lean`](Papers/arxiv_2609_26162/MastRepeaterCorollary.lean) | Example 1 & Corollary 1 (`cor_repeat_mast`) across the full regime $n^{-\beta} \le p_n < 1$ |
| [`MastSpatialCorollary.lean`](Papers/arxiv_2609_26162/MastSpatialCorollary.lean) | Corollary 2 spatial MAST phase transition (`cor_example_two_a`, `cor_example_two_a_expectation`, `cor_example_two_b`, `cor_example_two_b_exp`) and $1 < s \le 2$ $L^2$ counterexample (`cor_example_two_a_not_memLp_two`) |
| [`MstLightSubgraph.lean`](Papers/arxiv_2609_26162/MstLightSubgraph.lean) | Section 8 MST lower deviation (`lemma_mst_low`) and effective-light subgraph connectivity (`lightSubgraph`, `lightSubgraph_connected_and_deg`) |
| [`MstWeakMajorant.lean`](Papers/arxiv_2609_26162/MstWeakMajorant.lean) | Deterministic bridgeless MST fourth-moment majorant (`bridgelessMaj`, `fourth_moment_bridgelessMaj_le`) for Efron–Stein truncation |
| [`MstWeak.lean`](Papers/arxiv_2609_26162/MstWeak.lean) | Section 8 Condition-`(I)` upper/variance bounds (`mst_upper_and_var_of_cond_I`), Theorem 2.4 (`thm_min_cst_weak`), and boundary domain-ill-definedness lemma (`thm_min_cst_weak_boundary_counterexample`) |
| [`GreedyPath.lean`](Papers/arxiv_2609_26162/GreedyPath.lean) | Section 9 deterministic greedy minimum-weight path construction, binomial unexplored-degree tail, and conditional order-statistic domination (`prob_pathWtSum_gt_le_sum_minLaw`) |
| [`MstStrong.lean`](Papers/arxiv_2609_26162/MstStrong.lean) | Section 9 strong MST bounds (`nuWt`, `muWt`, `thm_min_cst_strong_prob`, `thm_min_cst_strong`), infinite-mean counterexample (`thm_min_cst_strong_not_integrable_counterexample`), and boundary/index domain lemma (`thm_min_cst_strong_boundary_counterexample`) |
| [`MstRepeaterCorollary.lean`](Papers/arxiv_2609_26162/MstRepeaterCorollary.lean) | Example 2 & Corollary 3 (`cor_mst_repeat`) and literal `(2.12)` counterexample (`cor_mst_repeat_literal_gn_counterexample`) |
| [`SpatialMst.lean`](Papers/arxiv_2609_26162/SpatialMst.lean) | Section 10 spatial MST bounds (`thm_spat_mst`) and subcritical counterexample (`thm_spat_mst_subcritical_counterexample`) |
| [`MstSpatialCorollary.lean`](Papers/arxiv_2609_26162/MstSpatialCorollary.lean) | Section 11 Corollary 4 spatial MST phase transition (`cor_example_two_mst_a`, `cor_example_two_mst_b`) |

## Main Results Index

| Paper Item | Source Label | Formalized Lean Declaration(s) |
|:--- |:--- |:--- |
| Lemma 1 | `lemmax` | `lemmax_a`, `lemmax_b` (`Distributions.lean`) |
| Lemma 2 | `lemma_hz` | `lemma_hz_a`, `lemma_hz_b`, `lemma_hz_c` (`Distributions.lean`) |
| Lemma 3 | `lemma_deg` | `lemma_deg_a`, `lemma_deg_b` (`GraphConnectivity.lean`) |
| Theorem 2.1 | `thm_max_cst_low` | `thm_max_cst_low` (`MastLower.lean`) |
| Lemma 4 | `lemma_max_cst_up` | `lemma_max_cst_up` (`MastUpper.lean`) |
| Theorem 2.2 | `thm_max_cst_up` | `thm_max_cst_up` (`MastUpper.lean`) |
| Theorem 2.3 | `thm_spat_mast` | `thm_spat_mast_a`, `thm_spat_mast_b`, `thm_spat_mast` (`SpatialMast.lean`, `SpatialMastUpper.lean`) |
| Corollary 1 | `cor_repeat_mast` | `cor_repeat_mast` (`MastRepeaterCorollary.lean`) |
| Corollary 2 | `cor_example_two` | `cor_example_two_a`, `cor_example_two_a_expectation`, `cor_example_two_b`, `cor_example_two_b_exp` (`MastSpatialCorollary.lean`) |
| Lemma 5 | `lemma_mst_low` | `lemma_mst_low` (`MstLightSubgraph.lean`) |
| Theorem 2.4 | `thm_min_cst_weak` | `thm_min_cst_weak` (`MstWeak.lean`) |
| Corollary 3 | `cor_mst_repeat` | `cor_mst_repeat` (`MstRepeaterCorollary.lean`) |
| Lemma 6 | `lemma_z` | `lemma_z`, `lemma_z_min` (`Distributions.lean`) |
| Theorem 2.5 | `thm_min_cst_strong` | `thm_min_cst_strong_prob`, `thm_min_cst_strong` (`MstStrong.lean`) |
| Theorem 2.6 | `thm_spat_mst` | `thm_spat_mst` (`SpatialMst.lean`) |
| Corollary 4 | `cor_example_two_mst` | `cor_example_two_mst_a`, `cor_example_two_mst_b` (`MstSpatialCorollary.lean`) |

## Building & Checking

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --root Papers
```
