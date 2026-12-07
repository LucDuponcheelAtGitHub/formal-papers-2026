# A Structural Approach to Burning Number (`arXiv:2606.04178`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Jean Guillaume and Tyriana Williams**, *A Structural Approach to Burning
Number* (`arXiv:2606.04178v3`), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) and zero `sorry`s or custom axioms.

## Formalization Notes

The notes below record statement discrepancies, standing-assumption clarifications, and
visual-figure observations encountered while formalizing Jean Guillaume and Tyriana Williams, *A
Structural Approach to Burning Number* (`arXiv:2606.04178v3`, `JoSS_Revised_Manuscript.tex`,
https://arxiv.org/abs/2606.04178). All counterexamples below are nontrivial finite simple graphs
satisfying the paper's Section 1 standing assumptions (`|V| ≥ 2`, simple, finite, undirected); in
Theorem 3.1, this nontriviality assumption is made explicit via `[Nontrivial V]` (as witnessed by
`Papers.arxiv_2606_04178.card_sub_two_le_maxDegree_and_burningNumber_eq_one_unit`).

---

### 1. Section 3.3, Theorem 3.5: Disconnected $\{K_2 + 2K_1, P_4, C_4\}$-Free Graphs

#### Source statement (`arXiv:2606.04178v3`, Section 3.3, Theorem 3.5)

> **Theorem 3.5.** Let $G$ be a $\{K_2 + 2K_1, P_4, C_4\}$-free graph. Then $b(G) \le 3$.
> Moreover, $b(G) = 3$ only if $G$ is a $2K_2$, which is a disconnected graph.
>
> *Proof.* Let $G$ be a connected $\{K_2 + 2K_1, P_4, C_4\}$-free graph. Thus, $G$ has at least a
> dominating vertex. Then by Theorem 3.1, $b(G) = 2$. Otherwise, $G$ comprises two independent
> edges and $b(G) = 3$.

#### Note

For *connected* nontrivial $\{K_2 + 2K_1, P_4, C_4\}$-free graphs, the proof's argument is sound
and yields $b(G) = 2$ (hence well-burnability). When $G$ is *disconnected*, however, three distinct
families of $\{K_2 + 2K_1, P_4, C_4\}$-free graphs arise beyond $2K_2$:

1. **Edgeless graphs $\overline{K}_n$ ($n \ge 4$)**: Since each of $K_2 + 2K_1$, $P_4$, and $C_4$
   contains at least one edge, every edgeless graph $\overline{K}_n$ is $\{K_2 + 2K_1, P_4, C_4\}$-free,
   yet $b(\overline{K}_n) = n$. For $n = 4$, $b(\overline{K}_4) = 4 > 3$, giving a counterexample to the unguarded
   bound $b(G) \le 3$.
2. **One connected $\{K_2 + K_1, P_4, C_4\}$-free component plus one isolated vertex ($H + K_1$)**:
   Adding a single isolated vertex to any nontrivial connected graph $H$ whose edges meet every
   third vertex (such as $K_r$ for $r \ge 2$, or the $4$-vertex diamond graph) produces a
   disconnected edge-bearing $\{K_2 + 2K_1, P_4, C_4\}$-free graph with $b(H + K_1) = 2 \ne 3$
   (burning a universal vertex of $H$ in round $1$ and the isolated vertex in round $2$).
3. **Disjoint unions of two cliques $K_r + K_s$ ($r, s \ge 2$, $r + s \ge 5$)**: Any $4$-vertex
   subset of $K_r + K_s$ meets the two cliques in $(4, 0)$, $(3, 1)$, $(2, 2)$, $(1, 3)$, or
   $(0, 4)$ vertices, inducing $K_4$, $K_3 + K_1$, or $2K_2$ ($6$, $3$, or $2$ edges) and never
   $K_2 + 2K_1$ ($1$ edge), $P_4$, or $C_4$. Yet $\Delta(K_r + K_s) = \max(r, s) - 1 < r + s - 2$,
   so $b(K_r + K_s) = 3$ while $K_r + K_s \not\cong 2K_2$ whenever $r + s \ge 5$ (for instance
   $2K_3 = K_3 + K_3$ on $6$ vertices).

#### Formal counterexamples & adjusted formulation (`Papers/arxiv_2606_04178/ThresholdCovered.lean`)

- **Counterexamples**:
  - `Papers.arxiv_2606_04178.emptyGraph_four_thresholdCovered_burningNumber_four` ($\overline{K}_4$
    is $\{K_2 + 2K_1, P_4, C_4\}$-free with $b(\overline{K}_4) = 4 > 3$) and
    `Papers.arxiv_2606_04178.not_forall_isThresholdCovered_burningNumber_le_three`.
  - `Papers.arxiv_2606_04178.diamond_sum_bot_thresholdCovered_burningNumber_two`
    ($\mathrm{diamond} + K_1$ is disconnected, non-edgeless, and $\{K_2 + 2K_1, P_4, C_4\}$-free
    with $b = 2$).
  - `Papers.arxiv_2606_04178.two_k3_thresholdCovered_burningNumber_three_not_iso_twoK2` ($2K_3$ on
    `Fin 3 ⊕ Fin 3` is $\{K_2 + 2K_1, P_4, C_4\}$-free with $b(2K_3) = 3$ and $2K_3 \not\cong
    2K_2$) and `Papers.arxiv_2606_04178.not_forall_isThresholdCovered_burningNumber_eq_three_iso_twoK2`.
- **Sharp amended theorems**:
  - `Papers.arxiv_2606_04178.IsThresholdCovered.disconnected_structure`: every disconnected
    $\{K_2 + 2K_1, P_4, C_4\}$-free graph is either edgeless ($\bot$), of the form $H + K_1$ for a
    nontrivial connected $\{K_2 + 2K_1, P_4, C_4\}$-free graph $H$, or isomorphic to $K_r + K_s$
    ($r, s \ge 2$).
  - `Papers.arxiv_2606_04178.IsThresholdCovered.burningNumber_le_three`: $b(G) \le 3$ holds
    whenever $G \ne \bot$ or $|V| \le 3$.
  - `Papers.arxiv_2606_04178.IsThresholdCovered.burningNumber_eq_three_iff`: $b(G) = 3$ holds if
    and only if either $G = \bot$ with $|V| = 3$, or $G \cong K_r + K_s$ with $r, s \ge 2$.
  - `Papers.arxiv_2606_04178.IsThresholdCovered.nonempty_iso_twoK2Graph_of_card_four`:
    on $|V| = 4$ vertices, $b(G) = 3$ uniquely forces $G \cong 2K_2$.

---

### 2. Section 2 & Section 5: Sequential Construction and Split/Non-Split Remarks on $\{K_2 + 2K_1, P_4, C_4\}$-Free Graphs

#### Source statements (`arXiv:2606.04178v3`, Section 2 and Section 5)

> (Section 2) Note that $\{K_2 + 2K_1, P_4, C_4\}$-free graphs can be constructed sequentially from
> a $2K_2$ by repeatedly adding as many *dominating* vertices as needed.
>
> (Section 2 / Section 5) The paper likewise treats $\{K_2 + 2K_1, P_4, C_4\}$-free graphs
> as containing $2K_2$ and lying outside split graphs.

#### Discrepancies

1. **Sequential dominating-vertex remark (Section 2)**: Adding dominating vertices
   (`SimpleGraph.coneGraph`) to $2K_2$ preserves `IsThresholdCovered`
   (`Papers.arxiv_2606_04178.IsThresholdCovered.coneGraph` and
   `Papers.arxiv_2606_04178.isThresholdCovered_twoK2Graph`), and every cone graph has a universal
   (dominating) vertex (`Papers.arxiv_2606_04178.exists_isUniversal_coneGraph`). However, not
   every $\{K_2 + 2K_1, P_4, C_4\}$-free graph (nor even every non-split one) arises from $2K_2$ by
   adding dominating vertices: $2K_3 = K_3 + K_3$ has $6 > 4$ vertices, is $\{K_2 + 2K_1, P_4, C_4\}$-free
   and non-split, and has *no* universal vertex (`Papers.arxiv_2606_04178.not_all_isThresholdCovered_from_twoK2_cones`).
2. **Threshold-covered vs. split graphs (Sections 2 and 5)**: While $2K_2$ and $2K_3$ are
   threshold covered and non-split, not every $\{K_2 + 2K_1, P_4, C_4\}$-free graph is non-split:
   for instance, every complete graph $K_n$ and the $4$-vertex diamond graph are simultaneously
   threshold covered and split (`Papers.arxiv_2606_04178.diamondGraph_isThresholdCovered_and_isSplit`).

---

### 3. Section 4.2, Figure 6: Density Comparison and Diameter Substitution in the $10$-User Network (`10Peoplesocialmedia.png`)

#### Source statement (`arXiv:2606.04178v3`, Section 4.2)

> The simulated network below comprises 10 users. Visibly, it is less sparse and has a higher
> density than the previous one. Again, using brute force, it can be determined that the *burning
> number* of the graph is $3$, which can be verified using theorem 2.2. More specifically, we have
> that:
> $$\lceil \sqrt{4 + 1} \rceil \le b(G) \le 2 + 1$$
> [Table: $n = 10$, $\mathrm{Rad} = 2$, $\mathrm{Diam} = 3$, $b(G) = 3$.]

#### Discrepancies

1. **Edge density between $5$-user and $10$-user simulations (Section 4.2)**: The graph depicted in
   Figure 5 (`5Peoplesocialmedia.png`) is $P_5$ (`4` edges on `5` vertices, density $4 / \binom{5}{2}
   = 2/5$), and the exact graph depicted in Figure 6 (`10Peoplesocialmedia.png`, formalized as
   `Papers.arxiv_2606_04178.socialSimTenGraph`) has `18` edges on `10` vertices, so its edge
   density is $18 / \binom{10}{2} = 18/45 = 2/5$, **equal** to $P_5$ rather than strictly higher
   (`Papers.arxiv_2606_04178.socialSimTenGraph_density_eq_pathFive`). Moreover, removing the tight
   bottom chord `{1, 5}` yields `socialSimTenNoChordGraph` with `17` edges and strictly lower
   density $17/45 < 2/5$ while preserving $\mathrm{Rad} = 2$, $\mathrm{Diam} = 3$, and $b(G) = 3$
   (`Papers.arxiv_2606_04178.socialSimTenNoChordGraph_invariants`). Density strictly increases
   only in the later steps $10 \to 25 \to 50$ (`socialSim_density_monotonicity`).
2. **Diameter substitution under the square root (Section 4.2)**: The table records diameter $d = 3$
   and radius $r = 2$, whereas the displayed inequality substitutes $4$ in place of $d = 3$ under
   the square root (carrying over $\lceil \sqrt{4 + 1} \rceil$ from Section 4.1). With $d = 3$ and
   $r = 2$, Theorem 2.2 yields only $\lceil \sqrt{3 + 1} \rceil = 2 \le b(G) \le 2 + 1 = 3$ (as in
   Section 4.3), which does not by itself force $b(G) = 3$: there exist connected
   $10$-vertex graphs with $\mathrm{Rad} = 2$ and $\mathrm{Diam} = 3$ having $b(G) = 2$ as well as
   $b(G) = 3$.

#### Formal witnesses & sharp bounds (`Papers/arxiv_2606_04178/SocialNetworks.lean`)

- `Papers.arxiv_2606_04178.socialSimTenGraph_invariants` and
  `Papers.arxiv_2606_04178.socialSimTenGraph_density_eq_pathFive`: exact `18`-edge Figure 6 graph
  with `graphDensity = 2 / 5 = graphDensity (pathGraph 5)`, $\mathrm{rad} = 2$, $\mathrm{diam} = 3$,
  `center = {2, 3, 6, 8}`, and $b = 3$ (certified via Theorem 3.1 from $\Delta = 5 < 10 - 2$).
- `Papers.arxiv_2606_04178.socialSimTenBurnTwoGraph_counterexample`: connected $10$-vertex graph
  with $\mathrm{rad}(G) = 2$, $\mathrm{diam}(G) = 3$, and $b(G) = 2 \ne 3$.
- `Papers.arxiv_2606_04178.two_le_and_burningNumber_le_three_of_connected_diam_three_radius_two`:
  sharp Theorem 2.2 deduction $2 \le b(G) \le 3$ from $\mathrm{diam}(G) = 3$ and $\mathrm{rad}(G) = 2$.

---

### 4. Section 4.4, Figure 8 (`50Peoplesocialmedia.png`): Visual Layout vs. Reported Radius $1$

#### Observation (`arXiv:2606.04178v3`, Section 4.4)

Section 4.4 reports $(n, \mathrm{Rad}, \mathrm{Diam}, b(G)) = (50, 1, 2, 2)$ and correctly notes
that $\mathrm{Rad} = 1$ implies $\mathrm{Diam} \le 2$ and (together with $\mathrm{Diam} = 2$) gives
$b(G) = 2$ (`Papers.arxiv_2606_04178.burningNumber_eq_two_of_connected_diam_two_radius_one`).
Direct visual inspection of the staged `50Peoplesocialmedia.png` image, however, reveals clear
visible non-edges incident to every vertex (`891` occluded and `21` overlapping vertex pairs
notwithstanding), indicating that the drawn image has no universal vertex ($\mathrm{Rad} \ge 2$
in the bitmap rather than $\mathrm{Rad} = 1$ as tabulated). To realize the mathematically consistent
table parameters $(50, 1, 2, 2)$ faithfully in Lean,
`Papers.arxiv_2606_04178.socialSimFiftyGraph` constructs a `coneGraph` over a $24$-regular
circulant on `Fin 49` (`|E| = 637`, density $13/25$, `rad = 1`, `diam = 2`, `center = {49}`,
`b = 2`).

## Source & Attribution

- **Title**: *A Structural Approach to Burning Number*
- **Author(s)**: Jean Guillaume, Tyriana Williams
- **Copyright**: Copyright © 2026 Jean Guillaume, Tyriana Williams (retained under `CC BY 4.0`).
- **Source**: [https://arxiv.org/abs/2606.04178](https://arxiv.org/abs/2606.04178) (`arXiv:2606.04178v3`, `JoSS_Revised_Manuscript.tex`); arXiv `math.CO`
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  `CC BY 4.0`; see [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2606_04178.lean` and
  `Papers/arxiv_2606_04178/`, together with this `README.md`, constitute an
  AI-generated formal mathematical adaptation and translation of the `arXiv:2606.04178v3` preprint
  into Lean 4 (distributed under Apache-2.0), including explicit formalization of tacit standing
  hypotheses, figure-extracted graph invariants, and repaired statements for edge cases noted in
  `## Formalization Notes`.
- **Non-Endorsement**: No endorsement by or affiliation with the original authors or copyright
  holders is implied.

## Mathematical Scope

Every mathematical definition, structural characterization, corollary, visual-figure analysis, and
metric/simulation deduction in Sections 1–4 of `arXiv:2606.04178v3` (`JoSS_Revised_Manuscript.tex`)
— together with the formally stated Section 2 background results (Theorems 2.1–2.3, Conjecture 2.4,
Hamiltonian path and cycle well-burnability, and threshold/split characterizations) — is formalized
on `SimpleGraph V`. Only passing literature survey mentions ($n$-hypercube burning number
$\lceil n/2 \rceil + 1$ from Alon 1992 and `NP`-completeness on trees of maximum degree $3$ from
Bonato et al. 2016 in Section 1; well-burnability of caterpillars, trees with at most one vertex of
degree $\ge 3$, and trees without degree-$2$ vertices from Dhanyamol et al. 2026 cited in passing in
Section 2), Section 5 prose conclusion remarks containing no new formal theorems, and the external
Python/Jupyter random-graph generator script (linked in Section 4) are outside the formalization
scope:

- **Staged PNG network figures vs. external Python script**: All five PNG network figures referenced
  in the compiled LaTeX source (`SmallFacebookNetwork.png` in Section 1 / Figure 1, and
  `5Peoplesocialmedia.png`, `10Peoplesocialmedia.png`, `25Peoplesocialmedia.png`,
  `50Peoplesocialmedia.png` in Section 4 / Figures 5–8) are present in the staged source and
  inspected directly. Only the external Python/Jupyter random-graph generator script is outside the
  formalization scope. Figure 1 (`SmallFacebookNetwork.png`, `50` sky-blue nodes `1..50`, `0` isolated
  nodes) exhibits `761` collinear disk occlusions and `9` overlapping vertex pairs, making full
  edge recovery impossible from the raster image (Section 1 makes no metric or burning claim on
  Figure 1). Figures 5 and 6 are reconstructed explicitly in Lean (`pathGraph 5` and
  `socialSimTenGraph`, plus the no-chord variant `socialSimTenNoChordGraph`), while Figures 7 and 8
  are analyzed via visible-edge / clear-non-edge constraints (`three_le_burningNumber_of_maxDegree_lt_twentyThree`
  and `socialSimTwentyFiveGraph`) and `coneGraph`-over-circulant realizations (`socialSimFiftyGraph`).

1. **Graph burning, strict sequences, paths, cycles, metric bounds, and tree reduction**
   (`PaperLib.Combinatorics.SimpleGraph.GraphBurning`,
   `PaperLib.Combinatorics.SimpleGraph.BurningBounds`,
   `PaperLib.Combinatorics.SimpleGraph.BurningSequence`,
   `PaperLib.Combinatorics.SimpleGraph.ThresholdDecomposition`, and
   `Papers.arxiv_2606_04178.Preliminaries`):
   - Strict unburned-choice burning sequences (`Papers.arxiv_2606_04178.IsStrictBurningSeq`),
     equivalence of optimal length with `SimpleGraph.IsBurningSeq`
     (`Papers.arxiv_2606_04178.exists_isStrictBurningSeq_burningNumber`,
     `Papers.arxiv_2606_04178.burningNumber_eq_sInf_isStrictBurningSeq`), and equivalence with
     `SimpleGraph.IsRoundBurningSeq`
     (`Papers.arxiv_2606_04178.isStrictBurningSeq_iff_isRoundBurningSeq`).
   - Figure 2 spider graph (`Papers.arxiv_2606_04178.spiderSixGraph`) with strict $3$-round and
     optimal $2$-round burning sequences
     (`Papers.arxiv_2606_04178.isStrictBurningSeq_spiderSixGraph_three`,
     `Papers.arxiv_2606_04178.isStrictBurningSeq_spiderSixGraph_two`,
     `Papers.arxiv_2606_04178.burningNumber_spiderSixGraph`,
     `Papers.arxiv_2606_04178.isWellBurnable_spiderSixGraph`).
   - Theorem 2.1: $b(P_n) = \lceil\sqrt{n}\rceil$ and $b(C_n) = \lceil\sqrt{n}\rceil$
     (`Papers.arxiv_2606_04178.pathGraph_burningNumber_eq`,
     `Papers.arxiv_2606_04178.cycleGraph_burningNumber_eq`).
   - Theorem 2.2: $\lceil\sqrt{d + 1}\rceil \le b(G) \le r + 1$ on connected finite simple graphs
     (`Papers.arxiv_2606_04178.connected_burningNumber_bounds`).
   - Theorem 2.3 (Tree Reduction Theorem) and Conjecture 2.4 (Burning Number Conjecture):
     $b(G) = \min_{T} b(T)$ over spanning trees $T$ of $G$
     (`Papers.arxiv_2606_04178.tree_reduction_exists_spanningTree`,
     `Papers.arxiv_2606_04178.tree_reduction_isLeast`), the open predicate
     `Papers.arxiv_2606_04178.BurningNumberConjecture` (transparent alias of
     `SimpleGraph.BurningNumberConjecture`, kept as a `Prop` definition rather than an axiom), its
     reduction to trees (`Papers.arxiv_2606_04178.burningNumberConjecture_reduces_to_trees`),
     conditional path maximality
     (`Papers.arxiv_2606_04178.burningNumber_le_pathGraph_of_conjecture`), and unconditional
     well-burnability of graphs admitting a Hamiltonian cycle or Hamiltonian path
     (`Papers.arxiv_2606_04178.isWellBurnable_of_isHamiltonian`,
     `Papers.arxiv_2606_04178.isWellBurnable_of_walk_isHamiltonian`,
     `Papers.arxiv_2606_04178.isWellBurnable_of_exists_walk_isHamiltonian`,
     `Papers.arxiv_2606_04178.pathGraph_three_hamiltonian_walk_and_not_isHamiltonian`).
   - Constructive and forbidden-subgraph properties of threshold graphs, split graphs, and
     $\{K_2 + 2K_1, P_4, C_4\}$-free (threshold-covered) graphs
     (`Papers.arxiv_2606_04178.isThresholdGraph_iff_forbidden_subgraphs`,
     `Papers.arxiv_2606_04178.isSplit_iff_forbidden_subgraphs`,
     `Papers.arxiv_2606_04178.IsThresholdGraph.coneGraph`,
     `Papers.arxiv_2606_04178.IsThresholdGraph.exists_isUniversal_or_isIsolated`,
     `Papers.arxiv_2606_04178.IsThresholdCovered`).
2. **Characterization of burning number $2$** (`Papers.arxiv_2606_04178.MaxDegreeTwo`):
   - Theorem 3.1: for any nontrivial finite simple graph $G$ of order $n$, $b(G) = 2 \iff
     \Delta(G) \ge n - 2$
     (`Papers.arxiv_2606_04178.burningNumber_eq_two_iff_card_sub_two_le_maxDegree`,
     `Papers.arxiv_2606_04178.burningNumber_eq_two_iff_card_le_maxDegree_add_two`).
3. **Connected and disconnected split graphs** (`Papers.arxiv_2606_04178.SplitBurning`):
   - Theorem 3.2 and well-burnability: every connected finite split graph satisfies $b(G) \le 3$
     with $b(G) = 3 \iff \Delta(G) < n - 2$ (for $|V| \ge 2$) and is well-burnable
     (`Papers.arxiv_2606_04178.IsSplit.burningNumber_le_three`,
     `Papers.arxiv_2606_04178.IsSplit.burningNumber_eq_three_iff`,
     `Papers.arxiv_2606_04178.IsSplit.isWellBurnable`), yielding Corollary 3.3 for connected
     threshold graphs (`Papers.arxiv_2606_04178.IsThresholdGraph.isWellBurnable_of_isSplit`).
   - Theorem 3.4: unique nontrivial component decomposition of disconnected split graphs and exact
     burning-number bounds in Case 1 ($G = \bot$, $b(G) = |V|$) and Case 2 ($G_c$ plus $k$ isolated
     vertices: $b(G) \le 3$ for $k \le 2$ and $b(G) = k + 1$ for $k \ge 3$;
     `Papers.arxiv_2606_04178.IsSplit.disconnected_burningNumber_cases`).
4. **$\{K_2 + 2K_1, P_4, C_4\}$-free (threshold-covered) graphs**
   (`Papers.arxiv_2606_04178.ThresholdCovered`):
   - Connected case: universal-vertex existence, $b(G) = 2$, and well-burnability
     (`Papers.arxiv_2606_04178.IsThresholdCovered.exists_isUniversal`,
     `Papers.arxiv_2606_04178.IsThresholdCovered.burningNumber_eq_two`,
     `Papers.arxiv_2606_04178.IsThresholdCovered.isWellBurnable`).
   - Disconnected case & amended Theorem 3.5: complete classification into $\bot$, $H + K_1$, and
     $K_r + K_s$ ($r, s \ge 2$)
     (`Papers.arxiv_2606_04178.IsThresholdCovered.disconnected_structure`), proving $b(G) \le 3$
     whenever $G \ne \bot$ or $|V| \le 3$, characterizing $b(G) = 3$ via $K_r + K_s$ (or
     $\overline{K}_3$), and recovering uniqueness of $2K_2$ at $|V| = 4$
     (`Papers.arxiv_2606_04178.IsThresholdCovered.nonempty_iso_twoK2Graph_of_card_four`).
5. **Graph density, metric monotonicity, center, and social-media network simulations**
   (`Papers.arxiv_2606_04178.SocialNetworks`):
   - Edge density $|E(G)| / \binom{|V|}{2}$ (`Papers.arxiv_2606_04178.graphDensity`),
     radius/diameter anti-monotonicity (`Papers.arxiv_2606_04178.radius_anti_of_le`,
     `Papers.arxiv_2606_04178.diam_anti_of_le`), center vs. universal vertices via
     `SimpleGraph.center` (`Papers.arxiv_2606_04178.isUniversal_mem_center`,
     `Papers.arxiv_2606_04178.center_eq_setOf_isUniversal`), and the high-density diameter-two
     and burning-number threshold
     (`Papers.arxiv_2606_04178.diam_le_two_of_two_mul_card_edgeFinset_gt`,
     `Papers.arxiv_2606_04178.burningNumber_le_three_of_graphDensity_gt`).
   - Concrete network realizations and invariant certifications for Figures 5–8:
     - **Figure 5 (`5Peoplesocialmedia.png`, $n = 5$)**: `pathGraph_five_social_simulation`
       (`|E| = 4`, density $2/5$, `rad = 2`, `diam = 4`, `center = {2}`, `b = 3`, strict `![0, 4, 2]`).
     - **Figure 6 (`10Peoplesocialmedia.png`, $n = 10$)**: `socialSimTenGraph_invariants`
       (`|E| = 18`, density $18/45 = 2/5$, `maxDegree = 5`, `rad = 2`, `diam = 3`,
       `center = {2, 3, 6, 8}`, `b = 3`, strict `![0, 6, 9]`),
       `socialSimTenGraph_density_eq_pathFive`, `socialSimTenNoChordGraph_invariants`, and
       `socialSimTenBurnTwoGraph_counterexample`.
     - **Figure 7 (`25Peoplesocialmedia.png`, $n = 25$)**: visual lower bound (`maxDegree ≤ 22` from
       clear visible non-edges at every vertex yields $b \ge 3$ via
       `three_le_burningNumber_of_maxDegree_lt_twentyThree`) and concrete `134`-edge graph
       `socialSimTwentyFiveGraph_invariants` realizing the Section 4.3 table parameters
       (`(25, 2, 3, ≤ 3)` with density $67/150 > 2/5$, `maxDegree = 19`, `rad = 2`, `diam = 3`,
       `center = {0, 7, 19, 23, 24}ᶜ`, `b = 3`, strict `![0, 3, 23]`; heavy line-of-sight occlusion
       in the raster image precludes unique edge recovery).
     - **Figure 8 (`50Peoplesocialmedia.png`, $n = 50$)**: `socialSimFiftyGraph_invariants`
       realizing the reported Section 4.4 table `(50, 1, 2, 2)` via a `coneGraph` over a
       $24$-regular `Fin 49` circulant (`|E| = 637`, density $13/25 > 67/150$, `rad = 1`, `diam = 2`,
       `center = {49}`, `b = 2`, strict `![49, 0]`) and `socialSim_density_monotonicity`.

## Section-to-Module Mapping

| Paper section (`arXiv:2606.04178v3`) | Lean module(s) |
|:--- |:--- |
| Section 1 (Introduction, Figure 1 visual note, Figure 2 spider) | `PaperLib.Combinatorics.SimpleGraph.GraphBurning`, `PaperLib.Combinatorics.SimpleGraph.BurningSequence`, `Papers.arxiv_2606_04178.Preliminaries`, `Papers.arxiv_2606_04178.SocialNetworks` |
| Section 2 (Theorems 2.1–2.3, Conjecture 2.4, graph classes, density) | `PaperLib.Combinatorics.SimpleGraph.BurningBounds`, `PaperLib.Combinatorics.SimpleGraph.ThresholdDecomposition`, `Papers.arxiv_2606_04178.Preliminaries`, `Papers.arxiv_2606_04178.ThresholdCovered`, `Papers.arxiv_2606_04178.SocialNetworks` |
| Section 3.1 (Theorem 3.1: $b(G) = 2 \iff \Delta(G) \ge n - 2$) | `Papers.arxiv_2606_04178.MaxDegreeTwo` |
| Section 3.2 (Theorems 3.2 & 3.4, Corollary 3.3: split & threshold graphs) | `Papers.arxiv_2606_04178.SplitBurning` |
| Section 3.3 (Theorem 3.5: $\{K_2 + 2K_1, P_4, C_4\}$-free graphs) | `Papers.arxiv_2606_04178.ThresholdCovered` |
| Section 4 (Subsections 4.1–4.4, Figures 5–8: social network simulations) | `Papers.arxiv_2606_04178.SocialNetworks` |

See `## Formalization Notes` for statement discrepancies, visual-figure observations, and formalization notes.
