# Associated Primes of Powers of Closed Neighborhood Ideals and Diameters of Graphs (`arXiv:2604.23428`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ha Thi Thu Hien and Thanh Vu, *Associated primes of powers of closed neighborhood ideals and diameters of graphs* (`arXiv:2604.23428`, 2026), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Associated primes of powers of closed neighborhood ideals and diameters of graphs*
- **Author(s)**: Ha Thi Thu Hien, Thanh Vu
- **Copyright**: Copyright © 2026 Ha Thi Thu Hien, Thanh Vu (retained under CC BY 4.0).
- **Source**: <https://arxiv.org/abs/2604.23428> (`arXiv:2604.23428v2`); arXiv math.AC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (<https://creativecommons.org/licenses/by/4.0/>, legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Notes

- **Scope**: Formalizes all compiled definitions, constructions, lemmas, remarks, and theorems of `asspowersneighborhoodideals.tex` (`arXiv:2604.23428`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), including:
  - The repaired monomial-colon characterization for `MvPolynomial.idealOfVars V k ∈ associatedPrimes _ (MvPolynomial V k ⧸ J ^ t)` on squarefree monomial ideals `J`.
  - Connected-component decomposition for $\mathfrak{m} \in \operatorname{Ass}(S / NI(G)^t)$, the depth-zero equivalence $\operatorname{depth}_{\mathfrak{m}}(S/I) = 0 \iff \mathfrak{m} \in \operatorname{Ass}(S/I)$, connectedness for $t = 2$ without isolated vertices, a $t = 3$ disconnected non-isolated witness, and component diameter bounds.
  - The 12-vertex building-block graph $G_1$ (`extremeUnitGraph`) and its $t$-copy bridge chain $G_t$ (`extremeGraph`), establishing $\operatorname{diam}(G_t) = 7t - 1$, $\mathfrak{m} \in \mathrm{Ass}(S / NI(G_t)^{t+1})$ for all $t \ge 1$, and strict separation from the sum of single-copy closed neighborhood ideals for $t \ge 2$.
  - Extraction of $\lfloor \operatorname{diam}(G)/3 \rfloor + 1$ vertices with pairwise disjoint closed neighborhoods in any connected graph $G$.
  - The main sharp upper bound $\operatorname{diam}(G) \le 7t - 8$ whenever $G$ is finite and connected, $t \ge 2$, and $\mathfrak{m} \in \mathrm{Ass}(S / NI(G)^t)$, with sharpness attained by $G_{t-1}$ for every $t \ge 2$.
  - Arbitrarily large associated-prime stability index $\operatorname{astab}(NI(G_t)) \ge t + 1$ (in particular $\ge t$) proved directly from Brodmann's asymptotic stability theorem (`PaperLib.RingTheory.ReesAlgebra.BrodmannStability`).
  - The analogous sharp edge-ideal diameter bound $\operatorname{diam}(G) \le 4t - 5$ for $t \ge 2$ and sharpness via the 5-vertex triangle-with-two-leaves chain $H_{t-1}$ (`edgeIdealExtremeGraph`), with all cited background claims on dominating supports, non-bipartite components, and vertex-count bounds proved directly from Gallai–Edmonds decomposition (`PaperLib.Combinatorics.SimpleGraph.GallaiEdmonds`).

## Formalization Notes

All line numbers and labels refer to `asspowersneighborhoodideals.tex` (`arXiv:2604.23428`).

1. **Section 1, $t = 2$ connectedness remark (`asspowersneighborhoodideals.tex:298`, `arXiv:2604.23428`)**:
   - *Source text*: Contrasts $t \ge 3$ with $t = 2$ by stating that, unlike $t = 2$, a disconnected graph $G$ may satisfy $\mathfrak{m} \in \operatorname{Ass}(S/NI(G)^t)$ when $t \ge 3$.
   - *Mathematical subtlety*: If $G$ contains isolated vertices, $x_v \in NI(G)$ so $\mathfrak{m} \in \operatorname{Ass}(S / NI(G)^2)$ can still hold for disconnected graphs such as $\overline{K_2}$ (`⊥ : SimpleGraph (Fin 2)`). With the additional assumption that $G$ has no isolated vertices, $\mathfrak{m} \in \operatorname{Ass}(S / NI(G)^2)$ forces $G$ to be connected.
   - *Formalization*: `Papers.arxiv_2604_23428.not_connected_of_idealOfVars_mem_associatedPrimes_closedNeighborhoodIdeal_sq` verifies the $\overline{K_2}$ counterexample; `Papers.arxiv_2604_23428.connected_of_idealOfVars_mem_associatedPrimes_closedNeighborhoodIdeal_sq_of_no_isolated` proves connectedness under no isolated vertices; and `Papers.arxiv_2604_23428.exists_disconnected_no_isolated_closedNeighborhoodIdeal_cube` provides a disconnected non-isolated witness at $t = 3$.

2. **Lemma 2.1 (`\label{lem_quotient}`, `asspowersneighborhoodideals.tex:305-307`, `arXiv:2604.23428`)**:
   - *Source text*: States that for a squarefree monomial ideal $J$, $\mathfrak{m} \in \operatorname{Ass}(S / J^t)$ if and only if there exists a monomial $f$ with $\deg_i(f) < t$ for all $i$ and $J : f = \mathfrak{m}$.
   - *Mathematical subtlety*: The colon ideal omits the power exponent on $J$; the exact characterization uses $J^t : f = \mathfrak{m}$ rather than $J : f = \mathfrak{m}$, since for $t \ge 2$ one can have $\mathfrak{m} \in \operatorname{Ass}(S / J^t)$ while $\mathfrak{m} \notin \operatorname{Ass}(S / J)$.
   - *Formalization*: `Papers.arxiv_2604_23428.not_lem_quotient_literal` and `Papers.arxiv_2604_23428.not_lem_quotient_literal_monomial` refute the literal statement on `Ideal.triangleEdgeIdeal` ($t = 2$), and `Papers.arxiv_2604_23428.not_lem_quotient_literal_closedNeighborhoodIdeal` refutes it even when specialized to $J = NI(G_1)$. The sharp equivalence with $(J ^ t).\mathrm{colon}$ is proved in `Papers.arxiv_2604_23428.closedNeighborhood_idealOfVars_mem_associatedPrimes_pow_iff`.

3. **Prose diameter formula for $G_t$ (`asspowersneighborhoodideals.tex:309, 427`, `arXiv:2604.23428`)**:
   - *Source text*: Line 309 writes $\operatorname{diam}(G_t) = 7t - 8$, whereas Lemma 2.2 (`\label{lem_extreme_graph}`, line 410) states and proves $\operatorname{diam}(G_t) = 7t - 1$ (and $G_{t-1}$ attains $7(t-1) - 1 = 7t - 8$). Line 427 also writes $i = 2, \ldots, s$ where the copy count is $t$.
   - *Formalization*: `Papers.arxiv_2604_23428.not_extremeGraph_diam_eq_seven_t_sub_eight` shows `(extremeGraph t).diam ≠ 7 * t - 8` for all $t \ge 1$, while `Papers.arxiv_2604_23428.extremeGraph_diam` and `Papers.arxiv_2604_23428.idealOfVars_mem_associatedPrimes_extremeGraph_closedNeighborhoodIdeal` prove $\operatorname{diam}(G_t) = 7t - 1$ and $\mathfrak{m} \in \operatorname{Ass}(S/NI(G_t)^{t+1})$ for all $t \ge 1$.

4. **Proof of Theorem 1.2, Step 3 (`asspowersneighborhoodideals.tex:510-512`, `arXiv:2604.23428`)**:
   - *Source text*: Letting $W_1, \ldots, W_s$ be the connected components of $G[W]$, $U_i = N_G[W_i]$, and $V_i = N_G[U_i]$, Step 3 asserts $\operatorname{dist}_G(V_i, V_j) \le s - 1$.
   - *Mathematical subtlety*: The component-intersection graph has diameter at most $s - 1$ in component-hopping steps, not in raw graph distance $\operatorname{dist}_G(V_i, V_j)$, since shortest paths between $V_i$ and $V_j$ traverse interiors of intermediate sets $V_m$.
   - *Formalization*: `Papers.arxiv_2604_23428.not_thm_diam_step3_dist_le_sub_one` instantiates $G = G_3$ ($t = 4$, $s = 3$) and proves $8 \le \operatorname{dist}_{G_3}(x, y)$ for all $x \in V_0$, $y \in V_2$. The covering diameter bound `Papers.arxiv_2604_23428.diam_le_sum_add_of_cover` bypasses this step via induction on paths in the component-intersection graph.

5. **Proof of Theorem 1.2, Step 4 (`asspowersneighborhoodideals.tex:518-532`, `arXiv:2604.23428`)**:
   - *Source text*: Applies Lemma 2.4 to each component $W_i$ of $G[W]$ to extract $\lfloor \operatorname{diam}(W_i) / 3 \rfloor + 1$ vertices with pairwise disjoint closed neighborhoods in $G$, summing to $\le t - 1$.
   - *Mathematical subtlety*: Induced distances in $G[W_i]$ can exceed $G$-distances (when shortcuts leave $W$), and distinct components $W_i, W_j$ of $G[W]$ can lie at $G$-distance $2$ (sharing a neighbor in $U \setminus W$).
   - *Formalization*: `Papers.arxiv_2604_23428.not_thm_diam_step4_extremeUnitGraph` witnesses $\operatorname{diam}(G_1[W]) = 3$ on $G_1$ ($t = 2$, $s = 1$), and `Papers.arxiv_2604_23428.not_thm_diam_step4_disjointC5` constructs the 21-vertex graph `step4CounterexampleGraph` ($t = 2$, $G[W] = C_5 \sqcup C_5$, $s = 2$) refuting $\sum_{i=1}^s (\lfloor d_i/3 \rfloor + 1) \le t - 1$ for any component diameter function $d_i$. `Papers.arxiv_2604_23428.diam_le_of_idealOfVars_mem_associatedPrimes_closedNeighborhoodIdeal` proves $\operatorname{diam}(G) \le 7t - 8$ unconditionally by decomposing $W$ into connected components of the distance-at-most-2 graph $H$ on $W$ together with `diam_le_sum_add_of_cover`.

6. **Proof of Theorem 2.7 (`asspowersneighborhoodideals.tex:552, 554`, `arXiv:2604.23428`)**:
   - *Source text*: Line 552 writes $\operatorname{diam}(V_i) \le \operatorname{diam}(U_i) + 1$ for $V_i = N_G[U_i]$ (using $\operatorname{diam}(U_i) + 2$ in line 557), and line 554 writes $\operatorname{dist}_G(V_i, V_j) \le s - 1$.
   - *Formalization*: `Papers.arxiv_2604_23428.not_thm_edgeIdeal_diam_closedNeighbor_le_add_one` refutes the $+1$ bound on $H_1$ ($t = 2$, $\operatorname{diam}(H_1[U_1]) = 1$, $\operatorname{diam}(V_1) = 3$), and `Papers.arxiv_2604_23428.not_thm_edgeIdeal_dist_le_sub_one` refutes $\operatorname{dist}_G(V_i, V_j) \le s - 1$ on $H_3$ ($t = 4$, $s = 3$, $\operatorname{dist} \ge 5$). `Papers.arxiv_2604_23428.diam_le_of_idealOfVars_mem_associatedPrimes_edgeIdeal` proves $\operatorname{diam}(G) \le 4t - 5$ directly via `dist_mem_setClosedNeighborSet_le` (sharp $+2$) and `diam_le_sum_add_of_cover`.

## Module Map

| Source Section | Lean Module | Key Declarations |
| --- | --- | --- |
| Sec. 2 (Bridge chains, cover metric) | [`Defs.lean`](Papers/arxiv_2604_23428/Defs.lean) | `chainGraph`, `chainGraph_diam_eq`, `dist_mem_setClosedNeighborSet_le`, `dist_mem_setClosedNeighborSet_two_le`, `diam_le_sum_add_of_cover` |
| Sec. 2 (Extremal families $G_t, H_m$) | [`ExtremalGraphs.lean`](Papers/arxiv_2604_23428/ExtremalGraphs.lean) | `extremeUnitGraph`, `extremeGraph`, `extremeGraph_diam`, `edgeIdealExtremeUnitGraph`, `edgeIdealExtremeGraph`, `edgeIdealExtremeGraph_diam` |
| Sec. 2 (`\label{lem_quotient}`, copy-sum) | [`ExtremeGraphAssoc.lean`](Papers/arxiv_2604_23428/ExtremeGraphAssoc.lean) | `closedNeighborhood_idealOfVars_mem_associatedPrimes_pow_iff`, `idealOfVars_mem_associatedPrimes_extremeGraph_closedNeighborhoodIdeal`, `closedNeighborhoodIdeal_extremeGraph_ne_iSup_copies` |
| Sec. 1–2 (`\label{lem_disjoint_ind}`, stability) | [`ClosedNeighborhoodDiam.lean`](Papers/arxiv_2604_23428/ClosedNeighborhoodDiam.lean) | `exists_card_pairwise_disjoint_closedNeighborSet_of_diam`, `diam_le_of_idealOfVars_mem_associatedPrimes_closedNeighborhoodIdeal`, `closedNeighborhoodIdeal_diam_le_and_sharp`, `succ_le_assocPrimesStabilityIndex_closedNeighborhoodIdeal_extremeGraph`, `exists_le_assocPrimesStabilityIndex_closedNeighborhoodIdeal` |
| Sec. 1 (Components, depth 0, disconnected $t \ge 3$) | [`ComponentDecomposition.lean`](Papers/arxiv_2604_23428/ComponentDecomposition.lean) | `idealOfVars_mem_associatedPrimes_closedNeighborhoodIdeal_pow_iff_components`, `connected_of_idealOfVars_mem_associatedPrimes_closedNeighborhoodIdeal_sq_of_no_isolated`, `component_diam_le_of_idealOfVars_mem_associatedPrimes_closedNeighborhoodIdeal`, `idealOfVars_depth_eq_zero_iff_mem_associatedPrimes`, `exists_disconnected_no_isolated_closedNeighborhoodIdeal_cube` |
| Sec. 2 (Edge-ideal powers & matching) | [`EdgeIdealCloneMatching.lean`](Papers/arxiv_2604_23428/EdgeIdealCloneMatching.lean) | `edgeIdeal_isSquarefreeMonomialIdeal`, `monomial_mem_edgeIdeal_pow_iff`, `edgeIdeal_colon_setClosedNeighborSet_eq_univ`, `monomial_weightOf_mem_edgeIdeal_pow_iff`, `bipartite_gallaiEdmondsComps_card_eq_one` |
| Sec. 2 (Gallai–Edmonds analysis) | [`EdgeIdealGallaiEdmonds.lean`](Papers/arxiv_2604_23428/EdgeIdealGallaiEdmonds.lean) | `not_isBipartite_component_of_edgeIdeal_colon`, `sum_card_components_le_of_edgeIdeal_colon` |
| Sec. 2 (Theorem 2.7: $\operatorname{diam}(G) \le 4t - 5$) | [`EdgeIdealDiameter.lean`](Papers/arxiv_2604_23428/EdgeIdealDiameter.lean) | `non_bipartite_diam_le_card_sub_two`, `diam_le_of_idealOfVars_mem_associatedPrimes_edgeIdeal`, `idealOfVars_mem_associatedPrimes_edgeIdealExtremeGraph`, `diam_le_and_sharp_of_edgeIdeal`, `edgeIdealExtremeUnitGraph_associatedPrimes_witness` |
| Statement & Step 3 counterexamples | [`Counterexamples.lean`](Papers/arxiv_2604_23428/Counterexamples.lean) | `triangleEdgeIdeal_eq_edgeIdeal_top`, `not_lem_quotient_literal`, `not_lem_quotient_literal_monomial`, `not_lem_quotient_literal_closedNeighborhoodIdeal`, `not_connected_of_idealOfVars_mem_associatedPrimes_closedNeighborhoodIdeal_sq`, `not_extremeGraph_diam_eq_seven_t_sub_eight`, `not_thm_diam_step3_dist_le_sub_one` |
| Step 4 & Theorem 2.7 step counterexamples | [`CounterexamplesSteps.lean`](Papers/arxiv_2604_23428/CounterexamplesSteps.lean) | `not_thm_diam_step4_extremeUnitGraph`, `Step4Vertex`, `step4CounterexampleGraph`, `not_thm_diam_step4_disjointC5`, `not_thm_edgeIdeal_diam_closedNeighbor_le_add_one`, `not_thm_edgeIdeal_dist_le_sub_one` |
| Root barrel | [`../arxiv-2604.23428.lean`](Papers/arxiv_2604_23428/) | Re-exports all ten modules under `namespace Papers.arxiv_2604_23428` |
