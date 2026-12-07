# Forman–Ricci Curvature on Contact-Sequence Temporal Networks via Spatiotemporal Prism Complexes (`arXiv:2605.15685`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, constructions, lemmas, propositions, theorems, corollaries, and proofs of Taiki Yamada, *Forman--Ricci Curvature on Contact-Sequence Temporal Networks via Spatiotemporal Prism Complexes* (`arXiv:2605.15685`), verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with no additional axioms or open-conjecture hypotheses.

## Formalization Notes

Source: Taiki Yamada, *Forman--Ricci Curvature on Contact-Sequence Temporal Networks via Spatiotemporal Prism Complexes*, `arXiv:2605.15685` (`main.tex`).

All counterexamples below compile on genuine `ContactSequence` and `PreAbstractSimplicialComplex` carriers under standard Lean axioms while satisfying all standing assumptions of the preprint (including loopless finite contact sets and strictly decreasing positive temporal weight functions $g : (0, \infty) \to (0, \infty)$).

---

### 1. Sign of the Pointwise Curvature Discrepancy (`\label{prop:discrepancy}`, `\label{cor:prism_specialization}`(ii))

- **Location in `main.tex`**: Section III.B, Proposition `\label{prop:discrepancy}` (lines 468–485), Remark `\label{eq:summand_factored}` (lines 487–494), and Corollary `\label{cor:prism_specialization}`(ii) / `\label{eq:temp_diag_disc}` (lines 517–520).
- **Statement in preprint**: Proposition `\label{prop:discrepancy}` writes
  $$\mathcal{F}(e) - \mathcal{F}_{\mathrm{aug}}(e) = \sum_{\hat e \in \mathcal{P}(e)} \left[\sqrt{\frac{w(e)\,w(v(\hat e))^2}{w(\hat e)}} - w(e)\sqrt{\frac{w(e)}{w(\hat e)}}\right] = \sum_{\hat e \in \mathcal{P}(e)} \sqrt{\frac{w(e)}{w(\hat e)}}\bigl[w(v(\hat e)) - w(e)\bigr],$$
  and Corollary `\label{cor:prism_specialization}`(ii) specializes this to $\sum_{\hat e \in \mathcal{P}(e)} \sqrt{w(e)/w(\hat e)}(1 - w(e))$.
- **Note**: In Definition `\label{def:forman_orig}` (`\label{eq:forman_orig}`, lines 346–354), the parallel-edge contribution carries a minus sign (`- \sum_{\hat\alpha \parallel \alpha} |\cdots|`). In the display following Proposition `\label{prop:discrepancy}` (lines 482–484), that parallel-edge sum is written with a `+` sign (and without dividing by $w(e)$ inside the outer $w(e)\{\cdots\}$ factor), reversing the sign of $\mathcal{F}(e) - \mathcal{F}_{\mathrm{aug}}(e)$. When $w(e) < w(v(\hat e)) = 1$, we have $\mathcal{F}(e) - \mathcal{F}_{\mathrm{aug}}(e) < 0$ (consistent with Section IV.B, line 816, and Figure `\label{fig:dt_dep}`, lines 908–910, which report $\overline{\mathcal{F}} < \overline{\mathcal{F}_{\mathrm{aug}}}$ and $\mathcal{F}(e) - \mathcal{F}_{\mathrm{aug}}(e) < 0$), whereas the printed right-hand side is strictly positive.
- **Counterexample in Lean**: `Papers.arxiv_2605_15685.prop_discrepancy_and_prism_specialization_sign_counterexample` (`Papers/arxiv_2605_15685/Counterexamples.lean`).
- **Amended theorems**: `Papers.arxiv_2605_15685.formanCurvature_sub_augmentedFormanCurvature_eq` and `Papers.arxiv_2605_15685.formanCurvature_sub_augmentedFormanCurvature_eq_factored` (`Papers/arxiv_2605_15685/WeightedForman.lean`), together with `Papers.arxiv_2605_15685.formanCurvature_sub_augmentedFormanCurvature_of_isTemporalOrDiagonal`, `formanCurvature_sub_augmentedFormanCurvature_of_isTemporalEdge`, and `formanCurvature_sub_augmentedFormanCurvature_of_isDiagonalEdge` (`Papers/arxiv_2605_15685/PrismDiscrepancy.lean`), prove the exact identity with factor $(w(e) - w(v(\hat e)))$ and $(w(e) - 1)$.

---

### 2. Non-Vanishing Condition and Time-Gap Factorization on Temporal and Diagonal Edges (`\label{cor:prism_specialization}`(ii))

- **Location in `main.tex`**: Section III.B, Corollary `\label{cor:prism_specialization}`(ii) (line 521: *"In particular, the discrepancy is non-zero when $g(\Delta t) \neq 1$"*), and Section IV.E, `\label{eq:hg_decomp}` (lines 893–898).
- **Note**:
  1. **Empty parallel set**: Even when $g(\Delta t) \neq 1$ and $\frac{1}{2}g(\Delta t) \neq 1$ (for instance $g(\Delta t) = (1 + \Delta t)^{-1}$ at $\Delta t = 1$), a temporal or diagonal edge $e$ with $\mathcal{P}(e) = \emptyset$ has zero discrepancy ($\mathcal{F}(e) = \mathcal{F}_{\mathrm{aug}}(e)$ by Corollary `\label{cor:no_parallel}`). For the persistent single-edge contact sequence on two nodes over two slices, the diagonal edge $\{(0,0),(1,1)\}$ shares a prism triangle with every adjacent $1$-simplex, so $\mathcal{P}(e) = \emptyset$ and $\mathcal{F}(e) - \mathcal{F}_{\mathrm{aug}}(e) = 0$.
  2. **Diagonal half-attenuation**: Under the default weights of Section II.C (`\label{ssec:prism}`, lines 302–307), diagonal edges carry weight $w(e) = \frac{1}{2}g(\Delta t)$, whereas the standing assumption on $g$ specifies only $g : \mathbb{R}_{>0} \to \mathbb{R}_{>0}$ strictly decreasing (line 511, without requiring $g \le 1$). For $g(\Delta t) = 4/(1 + \Delta t)$ at $\Delta t = 1$, we have $g(\Delta t) = 2 \neq 1$ and $\mathcal{P}(e) \neq \emptyset$, yet $w(e) = \frac{1}{2}g(\Delta t) = 1$ gives $\mathcal{F}(e) = \mathcal{F}_{\mathrm{aug}}(e)$.
  3. **Absolute-value factorization `\label{eq:hg_decomp}`**: Writing $|\mathcal{F}(e) - \mathcal{F}_{\mathrm{aug}}(e)| = (1 - g(\Delta t))\sqrt{g(\Delta t)} \sum_{\hat e \in \mathcal{P}(e)} 1/\sqrt{w(\hat e)}$ requires $w(e) \le 1$ (so $|w(e) - 1| = 1 - w(e) \ge 0$) and uses $w(e) = g(\Delta t)$ for temporal edges vs. $w(e) = \frac{1}{2}g(\Delta t)$ for diagonal edges.
- **Counterexamples in Lean**:
  - `Papers.arxiv_2605_15685.cor_prism_specialization_empty_parallel_counterexample` (`Papers/arxiv_2605_15685/Counterexamples.lean`)
  - `Papers.arxiv_2605_15685.cor_prism_specialization_diagonal_weight_two_counterexample` (`Papers/arxiv_2605_15685/Counterexamples.lean`)
  - `Papers.arxiv_2605_15685.eq_hg_decomp_counterexample_gt_one_and_diagonal` (`Papers/arxiv_2605_15685/Counterexamples.lean`)
- **Amended theorems**: `Papers.arxiv_2605_15685.formanCurvature_ne_augmentedFormanCurvature_of_isTemporalEdge`, `formanCurvature_ne_augmentedFormanCurvature_of_isDiagonalEdge`, `abs_discrepancy_isTemporalEdge_eq_hGapFactor`, and `abs_discrepancy_isDiagonalEdge_eq_hGapFactor` (`Papers/arxiv_2605_15685/PrismDiscrepancy.lean`).

---

### 3. Vertex-Order Compatibility and Prism Injection in Persistent-Simplex Monotonicity

- **Location in `main.tex`**: Section III.C, Theorem `\label{prop:monotonicity}` (`\label{eq:monotonicity_main}`, lines 615–691).
- **Note**:
  1. **Order dependence of Hatcher's prism subdivision**: Hatcher's prism operator $\mathrm{Pr}(\sigma; t, t')$ (`\label{def:prism_op}`, lines 242–255) depends on the total order on $V$: top simplices have the staircase form $\{(v_0, t), \ldots, (v_i, t), (v_i, t'), \ldots, (v_n, t')\}$. In the proof of Theorem `\label{prop:monotonicity}` (lines 667–673), the author assumes that whenever $\{u, v, w_*\} \in F_{t_k} \cap F_{t_{k+s_*}}$ with $u < v$, the prism over $\{u, v, w_*\}$ contains a $2$-simplex spanning $e^{(k)} = \{(u, t_k), (v, t_k)\}$ and $(w_*, t_{k+s_*})$ (or the swapped endpoint). However, when $u < w_* < v$, every staircase top simplex of $\mathrm{Pr}(\{u, w_*, v\}; t, t')$ transitions from slice $t$ to slice $t'$ at a single pivot: for $t < t'$, the subsets of slice $t_k = t'$ appearing as faces of top simplices with at least two vertices in slice $t'$ and one vertex in slice $t$ must form a suffix of $(u, w_*, v)$, which excludes $\{u, v\}$; symmetrically for $t_k = t$, prefixes of $(u, w_*, v)$ exclude $\{u, v\}$. On the complete $3$-node contact sequence over active times $0, 1, 2$ with $K = 1$, the persistent edge $e = \{0, 2\}$ at slice $t_1 = 1$ satisfies both `(A1)` and `(A2)`, yet $|\mathrm{cof}_2^{\mathrm{prism}}(e^{(1)})| = 2$ while $|\mathcal{P}_{\mathrm{prism}}(e^{(1)})| \ge 4$, so $\mathcal{F}_{\mathcal{K}_{\mathrm{ST}}}(e^{(1)}) - \mathcal{F}_{F_1}(e) \le -2 < 0$.
  2. **Endpoint swap in $\Phi(\hat e)$**: Line 670 writes $\Phi(\hat e) := \{(u, t_k), (v, t_k), (w_*, t_{k+s_*})\}$ and states on line 672 that its three edges are $e^{(k)}$, $\hat e$, and $\{(v, t_k), (w_*, t_{k+s_*})\}$. By Lemma `\label{lem:reduction}`, if $\Phi(\hat e) \in \mathcal{K}_{\mathrm{ST}}^{(2)}$ contained both $e^{(k)}$ and $\hat e$, then $\hat e$ could not be parallel to $e^{(k)}$. Under `(A2)` and no strictly intermediate vertex $u < w < v$ in the persistent simplex, every $\hat e \in \mathcal{P}_{\mathrm{prism}}(e^{(k)})$ is in fact a temporal edge $\{(u, t_k), (u, t')\}$ with $t' < t_k$ or $\{(v, t_k), (v, t')\}$ with $t_k < t'$ (`parallelPrism_mem_eq_temporal`), and the valid prism $2$-coface swaps to the *opposite* endpoint of $e$: $\{(u, t_k), (v, t_k), (v, t')\}$ when $\hat e = \{(u, t_k), (u, t')\}$ ($t' < t_k$), and $\{(u, t_k), (v, t_k), (u, t')\}$ when $\hat e = \{(v, t_k), (v, t')\}$ ($t_k < t'$).
- **Counterexamples in Lean**:
  - `Papers.arxiv_2605_15685.prop_monotonicity_counterexample_without_orderCompat` (`Papers/arxiv_2605_15685/MonotonicitySharpness.lean`)
  - `Papers.arxiv_2605_15685.literal_prism_phi_not_parallel` (`Papers/arxiv_2605_15685/MonotonicitySharpness.lean`)
- **Amended theorems**: `Papers.arxiv_2605_15685.prismPhi`, `card_parallelPrism_le_card_cof₂Prism`, `monotonicity_ge_zero`, `monotonicity_eq_zero_iff`, `prop_monotonicity`, and `prop_monotonicity_of_ne` (`Papers/arxiv_2605_15685/Monotonicity.lean`), with non-vacuity of both strict inequality ($> 0$) and equality ($= 0$) verified in `monotonicity_nonvacuity_strict_and_eq` (`Papers/arxiv_2605_15685/MonotonicitySharpness.lean`).

---

### 4. Alternating Forman Sum vs. Euler Characteristic and Inclusion–Exclusion Coefficient

- **Location in `main.tex`**: Section III.D, Theorem `\label{prop:gauss_bonnet}` (`\label{eq:GB_decomp}`, lines 704–717), and Appendix A, Lemma `\label{lem:forman_GB}` (lines 1086–1095), Section `\label{app:GB_proof}` (lines 1248–1328), and `\label{eq:R_explicit}` (lines 1335–1345).
- **Note**:
  1. **First equality $\mathfrak{F}(K) = \chi(K)$**: For the combinatorial Forman–Ricci curvature $\mathcal{F}(\alpha)$ of Definition `\label{def:forman_orig}` under unit weights $w \equiv 1$, the codimension-$1$ coface and face counts cancel pairwise in the alternating sum $\mathfrak{F}(K) = \sum_{p \ge 0} (-1)^p \sum_{\alpha \in K^{(p)}} \mathcal{F}(\alpha)$, leaving $-\sum_{\alpha \in K} (-1)^{\dim \alpha} |\mathcal{P}(\alpha)|$ (`formanAlternatingSum_unit_eq_neg_sum_parallel`) rather than $\chi(K) = \sum_{p \ge 0} (-1)^p |K^{(p)}|$. (Forman's discrete Gauss–Bonnet theorem in [Forman 2003, Theorem 4.1] applies to a distinct cellular curvature invariant, not to the alternating sum of Ricci curvature $\mathcal{F}(\alpha)$ under unit weights.) Already on a single-contact prism complex $\mathcal{K}_{\mathrm{ST}}(\mathcal{C})$ ($K = 1$), $\mathfrak{F}(\mathcal{K}_{\mathrm{ST}}) = -2 \neq 1 = \chi(\mathcal{K}_{\mathrm{ST}})$; and on the closed boundaryless $2$-sphere $\partial \Delta^3$ (where every edge lies in exactly $2$ triangles), $\mathfrak{F}(\partial \Delta^3) = -24 \neq 2 = \chi(\partial \Delta^3)$.
  2. **Coefficient $-2$ vs. $-1$ and vanishing remainder $\mathcal{R}(\mathcal{C}) = 0$ in `\label{app:GB_proof}` / `\label{eq:GB_decomp}`**: In Theorem `\label{prop:gauss_bonnet}` (line 713), the second equality states $\chi(\mathcal{K}_{\mathrm{ST}}) = \sum_{t \in T(\mathcal{C})} \chi(F_t) - \sum_{(t,t') \in \mathcal{T}_K} \chi(F_t \cap F_{t'}) + \mathcal{R}(\mathcal{C})$, whereas Appendix `\label{app:GB_proof}` (lines 1248–1250 and 1321–1326) derives a factor of $-2$ before $\sum_{(t,t') \in \mathcal{T}_K} \chi(F_t \cap F_{t'})$ because Type (SS) treats two spacetime snapshot subcomplexes $X_{i_1}, X_{i_2} \subseteq \mathcal{K}_{\mathrm{ST}}$ at distinct times $t_{i_1} < t_{i_2}$ as intersecting in $F_{t_{i_1}} \cap F_{t_{i_2}}$, whereas in $V \times \mathbb{R}$ their vertex sets $V_{t_{i_1}} \times \{t_{i_1}\}$ and $V_{t_{i_2}} \times \{t_{i_2}\}$ are disjoint ($X_{i_1} \cap X_{i_2} = \emptyset$, $\chi = 0$). Furthermore, every pairwise intersection of distinct prism stacks $\mathrm{Pr}_{i_1, j_1} \cap \mathrm{Pr}_{i_2, j_2}$ and every higher-order ($|A| \ge 3$) intersection is either empty or supported on a single time slice $t_l$ inside $X_l$, causing all remainder terms to cancel identically ($\mathcal{R}(\mathcal{C}) = 0$ for every contact sequence $\mathcal{C}$ and slice gap $K$). On the two-slice persistent-edge contact sequence ($M = 2$, $K = 1$), all three sums in `\label{eq:R_explicit}` have empty index sets while $\sum_t \chi(F_t) - 2\sum_{(t,t') \in \mathcal{T}_1} \chi(F_t \cap F_{t'}) = 2 - 2 = 0 \neq 1 = \chi(\mathcal{K}_{\mathrm{ST}})$.
- **Counterexamples in Lean**:
  - `Papers.arxiv_2605_15685.gauss_bonnet_alternating_sum_prism_counterexample` (`Papers/arxiv_2605_15685/Counterexamples.lean`)
  - `Papers.arxiv_2605_15685.forman_gauss_bonnet_closed_sphere_counterexample` (`Papers/arxiv_2605_15685/Counterexamples.lean`)
  - `Papers.arxiv_2605_15685.appendix_gauss_bonnet_coeff_two_counterexample` (`Papers/arxiv_2605_15685/Counterexamples.lean`)
- **Amended theorems**: `Papers.arxiv_2605_15685.formanAlternatingSum_unit_eq_neg_sum_parallel`, `ContactSequence.eulerChar_prismStack_eq`, `ContactSequence.eulerChar_spatiotemporalPrismComplex_eq`, and `ContactSequence.eulerChar_spatiotemporalPrismComplex_eq_spatial` (`Papers/arxiv_2605_15685/GaussBonnet.lean`), establishing the exact parameter-free Euler characteristic identity
  $$\chi\bigl(\mathcal{K}_{\mathrm{ST}}(\mathcal{C})\bigr) = \sum_{t \in T(\mathcal{C})} \chi(F_t) - \sum_{(t,t') \in \mathcal{T}_K} \chi\bigl(F_t \cap F_{t'}\bigr)$$
  with zero remainder for all finite contact sequences $\mathcal{C}$ and all $K \in \mathbb{N}$.

## Source & Attribution

- **Title**: *Forman--Ricci Curvature on Contact-Sequence Temporal Networks via Spatiotemporal Prism Complexes*
- **Author(s)**: Taiki Yamada
- **Copyright**: Copyright © 2026 Taiki Yamada (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.15685 (`arXiv:2605.15685v1`); arXiv math.DG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Statement Notes

- **Axiomatic foundation**: Every declaration in `Papers.arxiv_2605_15685` compiles and is verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axiomatized pillars and no conditional conjecture hypotheses.
- **Canonical shared carriers**: Simplicial complexes, flag complexes, ordered prism subdivisions, and Euler characteristics are formulated directly on upstream `PreAbstractSimplicialComplex`, `SimpleGraph`, `SimpleGraph.supportedCliqueComplex`, `Finset.cylinderStaircase`, `PreAbstractSimplicialComplex.orderedProd`, `PreAbstractSimplicialComplex.IsCone`, and `PreAbstractSimplicialComplex.eulerChar`.
- **Statement discrepancies and repairs (`## Formalization Notes`)**: Four mathematical statement discrepancies in `main.tex` are documented in `## Formalization Notes` alongside compiling counterexamples on genuine carriers under all standing hypotheses and sharp amended theorems:
  1. Sign reversal in the pointwise curvature discrepancy (`\label{prop:discrepancy}`, `\label{cor:prism_specialization}`(ii)).
  2. Non-emptiness of $\mathcal{P}(e)$, diagonal half-attenuation $\frac{1}{2}g(\Delta t) \neq 1$, and $w(e) \le 1$ in Corollary `\label{cor:prism_specialization}`(ii) and `\label{eq:hg_decomp}`.
  3. Vertex-order compatibility (absence of strictly intermediate persistent vertices $u < w < v$) and endpoint swap in $\Phi(\hat e)$ for persistent-simplex monotonicity.
  4. Non-equality of the unit-weight alternating Forman–Ricci sum $\mathfrak{F}(K)$ and $\chi(K)$ (`\label{lem:forman_GB}`, first equality of `\label{prop:gauss_bonnet}`), and exact Euler characteristic decomposition $\chi(\mathcal{K}_{\mathrm{ST}}(\mathcal{C})) = \sum_{t \in T(\mathcal{C})} \chi(F_t) - \sum_{(t,t') \in \mathcal{T}_K} \chi(F_t \cap F_{t'})$ with coefficient $-1$ (correcting the $-2$ in Appendix `\label{app:GB_proof}`) and vanishing remainder $\mathcal{R}(\mathcal{C}) = 0$.
- **Empirical simulations boundary**: Section IV reports numerical statistics, histograms, and scatter plots on random Erdős–Rényi, activity-driven, and bursty synthetic contact streams as well as the SocioPatterns Hypertext 2009 empirical dataset; those empirical benchmarks and plots are non-theorem experimental illustrations, whereas the analytical time-gap modulation identity and concavity/extremum analysis of $h(g) = (1 - g)\sqrt{g}$ in Section IV.E are formalized in `WeightedForman.lean` and `PrismDiscrepancy.lean`.

## Module Map

All declarations reside in `namespace Papers.arxiv_2605_15685` and are re-exported by [`Papers/arxiv_2605_15685.lean`](Papers/arxiv_2605_15685/):

| Module | Source sections / labels | Highlights |
|:--- |:--- |:--- |
| [`WeightedForman.lean`](Papers/arxiv_2605_15685/WeightedForman.lean) | §II.D, §III.A, §III.B, §IV.E | `IsParallel`, `isParallel_one_simplex_iff`, `formanCurvature`, `augmentedFormanCurvature`, `formanCurvature_eq_augmentedFormanCurvature_of_const`, `formanCurvature_sub_augmentedFormanCurvature_eq_factored`, `hGapFactor`, `hGapFactor_lt_max` |
| [`ContactPrism.lean`](Papers/arxiv_2605_15685/ContactPrism.lean) | §II.A–C | `ContactSequence`, `instantaneousGraph`, `spatialFlagComplex`, `spacetimeFlagComplex`, `hatcherPrism`, `prismStack`, `spatiotemporalPrismComplex`, `edge_classification`, `edge_classification_disjoint`, `defaultPrismWeight` |
| [`PrismDiscrepancy.lean`](Papers/arxiv_2605_15685/PrismDiscrepancy.lean) | §III.B, §IV.E | `formanCurvature_eq_augmentedFormanCurvature_of_isSpatialEdge`, `formanCurvature_sub_augmentedFormanCurvature_of_isTemporalEdge`, `formanCurvature_sub_augmentedFormanCurvature_of_isDiagonalEdge`, `abs_discrepancy_isTemporalEdge_eq_hGapFactor`, `abs_discrepancy_isDiagonalEdge_eq_hGapFactor`, `prismDiscrepancy_nonvacuity_witness` |
| [`PrismCoupling.lean`](Papers/arxiv_2605_15685/PrismCoupling.lean) | §III.C | `cof₂Prism`, `parallelPrism`, `omegaPrism`, `deltaPrism`, `formanCurvature_spacetimeEdge_eq_add_deltaPrism`, `formanCurvature_spatialEdge_sub_eq_card_sub` |
| [`Monotonicity.lean`](Papers/arxiv_2605_15685/Monotonicity.lean) | §III.C | `parallelPrism_mem_eq_temporal`, `prismPhi`, `card_parallelPrism_le_card_cof₂Prism`, `monotonicity_ge_zero`, `monotonicity_eq_zero_iff`, `prop_monotonicity`, `prop_monotonicity_of_ne` |
| [`MonotonicitySharpness.lean`](Papers/arxiv_2605_15685/MonotonicitySharpness.lean) | §III.C | `monotonicity_nonvacuity_strict_and_eq`, `prop_monotonicity_counterexample_without_orderCompat`, `literal_prism_phi_not_parallel` |
| [`GaussBonnet.lean`](Papers/arxiv_2605_15685/GaussBonnet.lean) | §III.D, Appendix A | `formanAlternatingSum`, `formanAlternatingSum_unit_eq_neg_sum_parallel`, `eulerChar_biSup_eq`, `isCone_hatcherPrism`, `eulerChar_hatcherPrism`, `eulerChar_hatcherPrism_inf_spacetimeFlagComplex`, `ContactSequence.eulerChar_prismStack_eq`, `ContactSequence.eulerChar_spatiotemporalPrismComplex_eq`, `gaussBonnet_nonvacuity_witness` |
| [`Counterexamples.lean`](Papers/arxiv_2605_15685/Counterexamples.lean) | `## Formalization Notes` counterexamples | `prop_discrepancy_and_prism_specialization_sign_counterexample`, `cor_prism_specialization_empty_parallel_counterexample`, `cor_prism_specialization_diagonal_weight_two_counterexample`, `eq_hg_decomp_counterexample_gt_one_and_diagonal`, `gauss_bonnet_alternating_sum_prism_counterexample`, `forman_gauss_bonnet_closed_sphere_counterexample`, `appendix_gauss_bonnet_coeff_two_counterexample` |
