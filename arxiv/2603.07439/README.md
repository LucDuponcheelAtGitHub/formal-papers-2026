# 2-Switch: Transition and Stability on Forests and Pseudoforests

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2603.07439v3` (*2-switch: transition and stability on forests and pseudoforests*, 2026) under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) on canonical `Mathlib` and `PaperLib` `SimpleGraph` carriers.

## Formalization Notes

During formalization of Victor N. Schvöllner, Adrián Pastine, and Daniel A. Jaume, *2-switch: transition and stability on forests and pseudoforests* (`arXiv:2603.07439v3`, `2-switch_-_transition_and_stability_on_forests_and_pseudoforests__BICA_style_.tex`), five compiled statements were found to require additional side conditions, symmetric clauses, or weaker bounds (each witnessed by a compiling counterexample on canonical `SimpleGraph` carriers in [Errata.lean](Papers/arxiv_2603_07439/Errata.lean) and resolved in the main formalization modules), and Lemma 3.2 was given an explicit `F ≠ F'` guard for the degenerate edgeless case.

### 1. Forest Distance Upper Bound (Theorem 3.5, Section 3)

- **Compiled claim**: For distinct forests $F, F' \in \mathcal{F}(d)$, the distance between $F$ and $F'$ in $\mathcal{F}(d)$ is at most $|E(F') - E(F)| - 1$, derived from the claim that each iteration of Algorithm 1 (Transition Algorithm) increases $|E(F') \cap E(F_i)|$ by at least $1$.
- **Note**: Even for distinct nontrivial trees $T_1 \neq T_2$ realizing the same degree sequence, trimming $\Lambda(T_1, T_2)$ can leave shared internal edges in the core, and an f-switch creating a shared leaf can remove another shared edge elsewhere, so $|E(F') \cap E(\tau(F))|$ need not increase and the distance in $\mathcal{F}(d)$ can strictly exceed $|E(F') \setminus E(F)| - 1$.
- **Counterexample witness**: [`errata_transbosques_nontrivial_trees`](Papers/arxiv_2603_07439/Errata.lean) constructs two 8-vertex trees `errataTree1` and `errataTree2` (both isomorphic to $P_8$ with degree sequence `![1, 2, 2, 2, 2, 1, 2, 2]`), having $|E(T_2) \setminus E(T_1)| = 3$ and $|E(T_1) \cap E(T_2)| = 4$, yet proves that every f-switch on `errataTree1` shares at most $4$ edges with `errataTree2` (`errataTree_fswitch_inter_le_four`) and hence the exact distance in $\mathcal{F}(d)$ is `3 > 3 - 1 = 2` (`errataTree_dist_eq_three`).
- **Amended formalization**: [`transbosques_iteratedCore`](Papers/arxiv_2603_07439/Forests.lean) proves the sharp bound $\mathrm{dist}_{\mathcal{F}(d)}(F, F') \le |E(F'[\mathrm{iteratedCore}(F, F')])| - 1$ for $F \neq F'$, together with the edge-count bound [`transbosques`](Papers/arxiv_2603_07439/Forests.lean) ($\le |E(F')| - 1$) and the exact $|E(F') \setminus E(F)| - 1$ bound [`transbosques_of_disjoint_iteratedCore`](Papers/arxiv_2603_07439/Forests.lean) and [`transbosques_of_disjoint`](Papers/arxiv_2603_07439/Forests.lean) when no shared edges remain in `iteratedCore F F'`.

### 2. P-Switch Characterization Part (2) (Theorem 5.4(2), Section 5)

- **Compiled claim**: If $ab \in E(\mathrm{For}(U))$ and $cd \in E(\mathrm{For}(U'))$ for distinct unicyclic components $U \neq U'$ of a pseudoforest $G$, then $\tau = \binom{a\ b}{c\ d}$ is a p-switch if and only if the components of $U \dot{\cup} U' - ab - cd$ containing $b$ and $c$ are both trees.
- **Note**: The condition is asymmetric in $(a, b)$ and $(c, d)$ because a p-switch also succeeds when the components of $U \dot{\cup} U' - ab - cd$ containing $a$ and $d$ are both trees (while $b$ and $c$ both lie in the cycle components).
- **Counterexample witness**: [`errata_pswitchcaract_part2`](Papers/arxiv_2603_07439/Errata.lean) exhibits `errataPSwitchGraph` ($U \sqcup U'$ on `Fin 8`, each component a triangle with a pendant edge) and `errataPSwitch = ⟨3, 2, 6, 7⟩` (`IsPSwitch`), where the residual components containing `b = 2` and `c = 6` each contain a triangle $K_3$ and are not acyclic.
- **Amended formalization**: [`pswitchcaract_part2`](Papers/arxiv_2603_07439/PSwitchCharacterization.lean) states the exact symmetric necessary and sufficient condition: $\tau$ is a p-switch iff either the residual components containing `b` and `c` are both acyclic (trees) or those containing `a` and `d` are both acyclic.

### 3. P-Switch Characterization Part (3) (Theorem 5.4(3), Section 5)

- **Compiled claim**: After Parts (1) and (2), *"In any other case, $\tau$ is a p-switch."*
- **Note**: When $ab$ and $cd$ lie in the **same** connected component of $\mathrm{For}(U)$ inside a unicyclic component $U$, switching $ab$ and $cd$ can join two distinct branches rooted at a cycle vertex of $U$, creating a second cycle in the component and violating the pseudoforest property.
- **Counterexample witness**: [`errata_pswitchcaract_part3_same_for_component`](Papers/arxiv_2603_07439/Errata.lean) constructs a 7-vertex unicyclic graph `errataSameForGraph` (triangle `{0, 1, 2}` with paths `2-3-4` and `2-5-6`) and valid 2-switch `errataSameForSwitch = ⟨3, 4, 5, 6⟩`, where both edges lie in the same component of `forestSubgraph` via `3 - 2 - 5`, yet applying the switch creates a second triangle `{2, 3, 5}` alongside `{0, 1, 2}`.
- **Amended formalization**: [`pswitchcaract_part3`](Papers/arxiv_2603_07439/PSwitchCharacterization.lean) states the sharp characterization covering every case outside Parts (1) and (2), requiring the residual separation condition `pswitchcaract_part3_of_separates` when both removed edges lie in the same component of $\mathrm{For}(U)$.

### 4. Forest Reduction With Isolated Vertices (Lemma 6.5, Section 6)

- **Compiled claim**: Every pseudoforest $G$ with $\mathrm{cyc}(G) < \kappa(G)$ can be transformed into a forest by a sequence of p-switches.
- **Note**: When $G$ has isolated vertices, the extra acyclic component(s) can force $\mathrm{cyc}(G) < \kappa(G)$ even though the non-isolated subgraph consists solely of unicyclic components. Its proof assumes $E(F_G) \neq \varnothing$ to pick an edge $e_1 \in E(F)$, which fails when $F$ has no edges.
- **Counterexample witness**: [`errata_pseudo_to_forest_isolated`](Papers/arxiv_2603_07439/Errata.lean) exhibits $K_3 \sqcup K_1$ (`errataK3PlusIsolate`) on `Fin 4` with degree sequence `![2, 2, 2, 0]`, showing `cycleCount = 1 < 2 = componentCount` while no acyclic graph on `Fin 4` realizes `![2, 2, 2, 0]`.
- **Amended formalization**: [`pseudo_to_forest`](Papers/arxiv_2603_07439/Pseudoforests.lean) adds `G.IsIsolateFree`. Theorem 6.6 ([`pseudoTransition`](Papers/arxiv_2603_07439/Pseudoforests.lean)) remains unconditional for all finite vertex types and degree sequences by restricting first to `{v | 0 < d v}`.

### 5. Edge-Covering Stability via Gallai's Identity (Corollary 8.7, Subsection 8.1)

- **Compiled claim**: For every graph $G$, an edge-cover exists and satisfies Gallai's identity $\epsilon(G) = |G| - \mu(G)$, from which $\epsilon$ is stable.
- **Note**: A graph with an isolated vertex admits no edge-cover at all, so Gallai's identity $\epsilon(G) + \mu(G) = |G|$ requires $G$ to have no isolated vertices.
- **Counterexample witness**: [`errata_edgecover_isolated`](Papers/arxiv_2603_07439/Errata.lean) exhibits a single edge with two isolated vertices on `Fin 4` (`errataSingleEdgeFin4`), verifying `edgeCoverFinsets = ∅` and `edgeCoverNumber G + G.maxMatchingSize = 0 + 1 ≠ 4`.
- **Amended formalization**: [`edgeCoverNumber_add_maxMatchingSize`](Papers/arxiv_2603_07439/StabilityMatchingPath.lean) and [`edgecover_stable_of_forall_pos_deg`](Papers/arxiv_2603_07439/StabilityMatchingPath.lean) require `IsIsolateFree` (`∀ v, 1 ≤ d v`), while [`edgecover_stable`](Papers/arxiv_2603_07439/StabilityMatchingPath.lean) also establishes unconditional stability under the totalized `sInf ∅ = 0` convention because 2-switches preserve isolated vertices.

### 6. Shared-Leaf Creation Guard for Edgeless Forests (Lemma 3.2, Section 3)

- **Compiled claim**: Let $F, F' \in V(\mathcal{F}(d))$. If $\Lambda(F, F') = \varnothing$, then there exists an f-switch $\tau$ on $F$ such that $\Lambda(\tau(F), F') \neq \varnothing$.
- **Note**: In the degenerate edgeless case $F = F' = \bot$ (every vertex isolated), $\Lambda(F, F') = \varnothing$ holds vacuously, yet no valid 2-switch exists on $F$. In the proof of Theorem 3.3 (`IPTT`) and Algorithm 1 (`forestTransitionAlg`), Lemma 3.2 is only invoked when $F \neq F'$.
- **Amended formalization**: [`ponerhojascompartidas`](Papers/arxiv_2603_07439/Forests.lean) includes the explicit hypothesis `hne : F ≠ F'` to exclude the degenerate edgeless case while keeping Theorem 3.3 (`IPTT`) and Algorithm 1 completely unconditional.

## Source & Attribution

- **Title**: *2-switch: transition and stability on forests and pseudoforests*
- **Author(s)**: Victor N. Schvöllner, Adrián Pastine, Daniel A. Jaume
- **Copyright**: Copyright © 2026 Victor N. Schvöllner, Adrián Pastine, Daniel A. Jaume (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.07439 (`arXiv:2603.07439v3`); `arXiv` math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All results are proved in `namespace Papers.arxiv_2603_07439` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external `megatheorem` axioms.
- Cited literature results appearing in the paper (Berge's 2-switch theorem, Taylor's connected 2-switch theorem, Gallai's matching/edge-cover identity, the Bevis–Gutman forest adjacency-rank identity, the AIM path-covering / zero-forcing inequality and forest equality, and the Brešar et al. Z-Grundy domination identity) are all proved from first principles on canonical `Mathlib` and `PaperLib` definitions.
- Five statement discrepancies discovered during formalization (Theorem 3.5 `transbosques`, Theorem 5.4 parts (2) and (3) `pswitchcaract`, Lemma 6.5 `pseudo_to_forest`, and Corollary 8.7 `edgecover_stable` via Gallai's identity with isolated vertices) are amended in the main proof modules under sharp side conditions and witnessed by compiling counterexamples in [Errata.lean](Papers/arxiv_2603_07439/Errata.lean), alongside the explicit `F ≠ F'` guard on Lemma 3.2 (`ponerhojascompartidas`) (see `## Formalization Notes`). Theorem 6.6 (`pseudoTransition`, connectedness of $\mathcal{P}(d)$) still holds unconditionally for every finite vertex type and degree sequence.

## Module Map

Root module: [../arxiv_2603_07439.lean](Papers/arxiv_2603_07439/Umbrella.lean)

1. [Defs.lean](Papers/arxiv_2603_07439/Defs.lean): 2-switches (`TwoSwitch`), constrained 2-switches (`IsTSwitch`, `IsFSwitch`, `IsUSwitch`, `IsPSwitch`), realization graphs ($\mathcal{G}(d)$, $\mathcal{K}(d)$, $\mathcal{F}(d)$, $\mathcal{U}(d)$, $\mathcal{P}(d)$, bipartite/non-bipartite induced subgraphs), trimmable leaves $\Lambda(G, H)$, cycle/forest decomposition ($\mathrm{Cyc}(G)$, $\mathrm{For}(G)$), cyclicity, stability, interval property, edge-covering number $\epsilon(G)$, and path-covering number $\pi(G)$.
2. [Forests.lean](Papers/arxiv_2603_07439/Forests.lean): Sections 2 and 3 — t-switch and f-switch path characterizations, component-count invariance across $\mathcal{F}(d)$, leaf-trimming lifting (`tauiL`), shared-leaf creation (`ponerhojascompartidas` for $F \neq F'$), connectedness of $\mathcal{F}(d)$ (`IPTT`), the forest transition algorithm (`forestTransitionAlg`), `etaneq1`, and the repaired forest distance upper bounds (`transbosques_iteratedCore`, `transbosques`, `transbosques_of_disjoint`).
3. [BergeTaylor.lean](Papers/arxiv_2603_07439/BergeTaylor.lean): Section 1 — Berge's 2-switch theorem (`BergeTeo`, connectedness of $\mathcal{G}(d)$), Taylor's constrained 2-switch theorem (`Teo_Tay`, connectedness of $\mathcal{K}(d)$), and the Section 1 tree and unicyclic corollaries ($\mathcal{F}(d)$ when containing a tree, and $\mathcal{U}(d)$).
4. [UnicyclicSwitches.lean](Papers/arxiv_2603_07439/UnicyclicSwitches.lean): Section 4 — cycle/forest decomposition properties of unicyclic graphs, `lem_tswitch_U_sub_e`, `lem2_tswitch_U_sub_e`, and the u-switch characterization (`uswitchcaract`).
5. [PSwitches.lean](Papers/arxiv_2603_07439/PSwitches.lean): Section 5 structural foundation — switch inclusions, cyclicity $\le 1$, `lem2switchpswitch_part1`, `lem2switchpswitch_part2`, `twoSwitch_in_C_U_eq_pswitch`, `lema2switchpswitch`, and `isPSwitch_iff_forall_mem_forestSubgraph`.
6. [PSwitchCharacterization.lean](Papers/arxiv_2603_07439/PSwitchCharacterization.lean): Section 5 — full p-switch characterization (`pswitchcaract_part1`, repaired `pswitchcaract_part2`, repaired `pswitchcaract_part3`, and `pswitchcaract`).
7. [Pseudoforests.lean](Papers/arxiv_2603_07439/Pseudoforests.lean): Section 6 — `pseudosize`, `zeta` and `zeta_constant`, `coro_ciclos`, `pseudo_to_unic`, `pseudo_to_forest` (`IsIsolateFree`), and unconditional connectedness of $\mathcal{P}(d)$ (`pseudoTransition`).
8. [BipartiteCounterexamples.lean](Papers/arxiv_2603_07439/BipartiteCounterexamples.lean): Section 7 and Figures 1–2 — infinite counterexample families $B_n, B'_n$ ($n \ge 3$) and $N_k, N'_k$ ($k \ge 4$) proving disconnectedness of the bipartite and non-bipartite realization subgraphs.
9. [StabilityGeneral.lean](Papers/arxiv_2603_07439/StabilityGeneral.lean): Section 8 general stability and interval theory (`printparamgeneral`, `stable_implies_int_prop`, `lemastable`), the Figure 3 diameter counterexample (`contradiam`), and Subsections 8.2, 8.3, 8.4, and 8.6 (independence, vertex-covering, clique, domination, component count, and chromatic numbers).
10. [StabilityMatchingPath.lean](Papers/arxiv_2603_07439/StabilityMatchingPath.lean): Subsections 8.1 and 8.5 — matching stability (`matchlem1`, `matchlem2`, `matching_stable`), Gallai's identity (`edgeCoverNumber_add_maxMatchingSize`) and edge-covering stability (`edgecover_stable`, `edgecover_stable_of_forall_pos_deg`), the Bevis–Gutman forest adjacency-rank theorem and `rank_null`, path-covering stability (`Teo_Stability_PathCovering`), the AIM path-covering / zero-forcing relations (`zero_forc_stable`), `zgrundydom_teo_citado`, `zgrundy_stable`, and the corresponding interval properties.
11. [Errata.lean](Papers/arxiv_2603_07439/Errata.lean): compiling counterexamples on canonical `SimpleGraph` carriers for all five statement discrepancies documented in `## Formalization Notes`.
