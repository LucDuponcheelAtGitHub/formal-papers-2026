# Eternal Vertex Cover Problem on Halin Graphs (`arXiv:2607.23155`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 (`v4.36.0`, `module` system) formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of Jasine Babu, Pratik Ghosal, and Cipriyano Simoes, *Eternal Vertex Cover Problem on Halin Graphs* (`arXiv:2607.23155`).

## Source & Attribution

- **Title**: *Eternal Vertex Cover Problem on Halin Graphs*
- **Author(s)**: Jasine Babu, Pratik Ghosal, Cipriyano Simoes
- **Copyright**: Copyright © 2026 Jasine Babu, Pratik Ghosal, Cipriyano Simoes (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.23155 (`arXiv:2607.23155`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

For a finite graph $G$, let $\mathrm{mvc}(G)$ denote the minimum vertex cover number and $\mathrm{evc}(G)$ the eternal vertex cover number (the minimum number of guards required to defend against any infinite sequence of edge attacks via simultaneous moves to adjacent vertices). For an infinite family $\mathcal{F}$ of unlabeled finite graphs, let
$$
\rho(\mathcal{F}) = \sup\left\{ r \in \mathbb{R} \;\middle|\; \text{for infinitely many } G \in \mathcal{F} \text{ with } \mathrm{mvc}(G) > 0,\; \frac{\mathrm{evc}(G)}{\mathrm{mvc}(G)} \ge r \right\}.
$$
This package formalizes all definitions, observations, claims, lemmas, theorems, corollaries, and linear-time algorithms in Babu–Ghosal–Simoes (`arXiv:2607.23155`) for the family $\mathcal{H}$ of Halin graphs and its subfamily of caterpillar Halin graphs:

1. **General Halin bounds (Section 4)**: $\lceil n/2 \rceil \le \mathrm{mvc}(G) \le \mathrm{evc}(G) \le \lceil 3n/4 \rceil$, giving $\rho(\mathcal{H}) \le 3/2$ (tight at $K_4$ where $\mathrm{evc}(K_4) = 3 = 3n/4$), exactness $\mathrm{evc}(W) = \mathrm{mvc}(W)$ for wheel graphs, and improved $\mathrm{evc}(G) \le \frac{4}{3}\mathrm{mvc}(G)$ bounds for high-$\mathrm{mvc}$, many-leaf, and internal-degree-$\ge 4$ Halin graphs via Algorithm 1.
2. **Asymptotic lower bound (Section 3)**: Construction of the infinite Halin family $G_r$ ($r \ge 1$) via explicit planar rotation systems, unique minimum vertex cover $\mathrm{mvc}(G_r) = 3r + 2$, block-averaging analysis, and $\mathrm{evc}(G_r) \ge 3.5 r + 1$, proving $\frac{7}{6} \le \rho(\mathcal{H}) \le \frac{3}{2}$.
3. **Caterpillar Halin graphs (Section 5)**: Canonical spine decomposition, an explicit 7-vertex counterexample to the literal Algorithm 2 specification at `main.tex:884` (`clm:classes_of_same_size`), a sharp repair of Algorithm 2, full spine/cycle reconfiguration moves, and the unconditional bound $\mathrm{evc}(G) \le \frac{4}{3}\mathrm{mvc}(G)$ for every caterpillar Halin graph (yielding $\rho(\mathcal{H}_{\mathrm{cat}}) \le 4/3$).
4. **Linear-time Word-RAM certification (Sections 4–5)**: Concrete standard word-RAM programs (`Cslib.WordRAM`) realizing Algorithm 1 and repaired Algorithm 2 in $O(|V|)$ instructions (`≤ 24 |V| + 26` and `≤ 36 |P(T)| + 34 |V(C)| + 51` instructions, respectively), proved to match the mathematical configurations and bounds.

## Upstream Reuse

This formalization builds directly on canonical upstream carriers without duplicating them:

- `Mathlib.Combinatorics.SimpleGraph.VertexCover`: `SimpleGraph.IsVertexCover`, `SimpleGraph.vertexCoverNum`
- `PaperLib.Combinatorics.StructuralDecomposition.PlanarRotation`: `SimpleGraph.PlanarRotation`, `SimpleGraph.dartRev`, `SimpleGraph.PlanarRotation.facePerm`
- `CslibFrontier.Computability.WordRAM.{Basis,Defs,Structured,CountingLoop,ListOutput}`: `Cslib.WordRAM.{Code,Program,Data,ExecWithin,ComputesListInTime,Fits,outputList}`
- `Mathlib.Combinatorics.SimpleGraph.*`: `SimpleGraph`, `SimpleGraph.IsTree`, `SimpleGraph.Walk`, `SimpleGraph.IsIndepSet`, `SimpleGraph.Iso`

## Module Structure

All declarations live inside `namespace Papers.arxiv_2607_23155` and are re-exported by `Papers/arxiv_2607_23155.lean`:

| Module | Contents |
| --- | --- |
| `Defs.lean` | `mvc`, `CanDefend`, `IsEternalVertexCoverClass`, `evc`, `evcNat`, `UnlabeledGraph`, `rho`, `HalinGraph` (planar rotation + outer cycle), `IsHalin`, `HalinFamily`, `IsFanCenter`, `IsCaterpillarTree`, `IsCaterpillarHalin`, `CaterpillarHalinFamily` |
| `HalinStructure.lean` | Tree-leaf/internal partition, handshaking bounds, `mkTreePlanarRotation`, `half_ceil_le_mvc` (`obs:mvchalin`), `exists_two_fanCenters`, `exists_minVertexCover_no_three_consec` (`main.tex:868-873`) |
| `GeneralBounds.lean` | Cycle shifts (`def:cyclemovements`), `fullcyclemove_*` (`obs:fullcyclemove`), Algorithm 1 (`algo1C1`–`algo1Size`), `evcNat_le_algo1Size` (`clm:evc<k`), `algo1Size_le_three_quarters_ceil` (`clm:nbound`), `halin_general_bounds` (`thm:bound1`), `rho_halin_le_three_halves`, `evcNat_eq_mvc_of_wheel`, `algo1_four_thirds_of_high_mvc_or_many_leaves` (`thm:improvedboundalgo1`), `algo1_four_thirds_of_internal_deg_ge_four`, `isHalin_completeGraph_four_and_evc` |
| `LowerBoundTree.lean` | Underlying tree $T_r$ of $G_r$ (`LowerBoundVert r`, `lowerBoundTree r`) and explicit planar rotation system `lbRotPerm` with verified outer face cycle `lbFacePerm_sameCycle` |
| `LowerBoundGraph.lean` | Halin graph structure `halinLowerBound r`, `lowerBoundGraph r`, unit decomposition, `mvc_lowerBoundGraph` and `unique_minVertexCover_lowerBoundGraph` (`clm:unit-mvc`) |
| `LowerBound.lean` | $G_1$ exactness (`g1_mvc_and_evc`), `three_units_ge_four`, `four_units_guard_lower_bound` (`lem:four_units`), `IsBlock` (`main.tex:515-520`), `block_cover_and_at_most_two_threes` (`obs:block_prop`), `block_notlast_sum_ge` (`lem:block_notlast`), `block_last_sum_ge` (`lem:block_last`), `lowerBoundGraph_evc_ge`, `seven_sixths_le_rho_halin`, `rho_halin_bounds` |
| `CaterpillarSpine.lean` | `CaterpillarSpine`, `exists_caterpillarSpine`, `exists_childRoot_leaf_consec_root_leaves`, literal Algorithm 2 (`algo2LiteralF`–`algo2LiteralC2`), 7-vertex counterexample `counterexHalin` + `counterexMVC_spec`, and counterexample proof `algo2Literal_not_isVertexCover_counterexample` |
| `CaterpillarMoves.lean` | Repaired Algorithm 2 (`algo2F`–`algo2Class`), `algo2_far_mem_C1_and_root_mem_C2` (`obs:f_in_c1`), `algo2_unocc_cycle_neighbor_C1`/`C2` (`lem:neighbour_of_child_of_hole_in_C1`), `algo2_isVertexCover_and_same_size` (`clm:classes_of_same_size`), spine/cycle movements (`def:spinemovements`), `fullspinemove_*` (`lem:fullspinemove`), `splitspinemove_*` (`lem:splitspinemove`), `splitcyclemove_*` (`lem:spiltcyclemove`) |
| `CaterpillarBounds.lean` | `algo2_isEternalVertexCoverClass` (`clm:caterpillarproof`), `algo2_card_le_four_thirds` (`lem:size_of_c1`), `caterpillarHalin_evc_le_four_thirds_mvc` (`thm:main_caterpillar_bound`), `rho_caterpillarHalin_le_four_thirds`, `caterpillarHalin_nonvacuity_witness` |
| `Algo1WordRAM.lean` | Standard word-RAM program `algo1Program`, `algo1_computesListInTime` ($\le 24|V| + 26$ steps), `algo1_wordRAM_correct`, `algo1_improved_wordRAM_correct` |
| `Algo2WordRAM.lean` | Standard word-RAM program `algo2Program`, `Algo2Instance`, `algo2_computesListInTime` ($\le 36|P(T)| + 34|V(C)| + 51$ steps) |
| `Algo2Correctness.lean` | `CaterpillarSpine.leafParentIdx`, `mkAlgo2Instance`, `algo2_wordRAM_correct`, `algo2_wordRAM_counterex_witness` |

## Result Map

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2607_23155.*`) | Status |
| --- | --- | --- |
| §2 Definitions (`mvc`, `evc`, `ρ(ℱ)`, Halin, fan, caterpillar Halin) | `mvc`, `CanDefend`, `IsEternalVertexCoverClass`, `evc`, `evcNat`, `rho`, `HalinGraph`, `IsHalin`, `HalinFamily`, `HalinGraph.IsFanCenter`, `IsCaterpillarHalin`, `CaterpillarHalinFamily` | Faithful |
| §3 Graph family $G_r$ (`main.tex:182-339`) | `LowerBoundVert`, `lowerBoundTree`, `halinLowerBound`, `lowerBoundGraph`, `isHalin_lowerBoundGraph`, `g1_mvc_and_evc` | Faithful |
| Claim `clm:unit-mvc` (`main.tex:341-346`) | `mvc_lowerBoundGraph`, `unique_minVertexCover_lowerBoundGraph` | Faithful |
| Lemma `lem:four_units` (`main.tex:349-514`) | `four_units_guard_lower_bound` (plus `three_units_ge_four`) | Faithful |
| Definition (Block) (`main.tex:515-520`) | `HasBlockForm`, `IsBlock` | Faithful (see Notes) |
| Observation `obs:block_prop` (`main.tex:524-526`) | `block_cover_and_at_most_two_threes` | Faithful |
| Lemma `lem:block_notlast` (`main.tex:528-535`) | `block_notlast_sum_ge` | Faithful |
| Lemma `lem:block_last` (`main.tex:538-540`) | `block_last_sum_ge` | Faithful |
| Theorem (`main.tex:544-550`, $\mathrm{evc}(G_r) \ge 3.5 r + 1$, $\rho(\mathcal{H}) \ge 7/6$) | `lowerBoundGraph_evc_ge`, `exists_lowerBoundGraph_ratio_ge`, `seven_sixths_le_rho_halin`, `rho_halin_bounds` | Faithful |
| Algorithm `algo:evchalin11` (`main.tex:572-593`) | `algo1C1`, `algo1C2`, `algo1Class`, `algo1Size`, `algo1Program`, `algo1_computesListInTime`, `algo1_wordRAM_correct` | Faithful |
| Observation `obs:mvchalin` (`main.tex:597-599`) | `HalinGraph.half_ceil_le_mvc` (strengthened via `HalinGraph.card_add_one_le_two_mul_mvc`) | Faithful |
| Definition `def:cyclemovements` (`main.tex:603-614`) | `anticlockwiseShift`, `restrictedAnticlockwiseShift`, `clockwiseShift`, `restrictedClockwiseShift` | Faithful |
| Observation `obs:fullcyclemove` (`main.tex:616-623`) | `fullcyclemove_anticlockwise`, `fullcyclemove_restrictedClockwise`, `fullcyclemove_clockwise`, `fullcyclemove_restrictedAnticlockwise` | Faithful |
| Claim `clm:evc<k` (`main.tex:625-645`) | `algo1_isEternalVertexCoverClass`, `evcNat_le_algo1Size` | Faithful |
| Claim `clm:nbound` (`main.tex:648-662`) | `four_mul_algo1Size_le_three_mul_card`, `algo1Size_le_three_quarters_ceil` | Faithful |
| Theorem `thm:bound1` (`main.tex:665-670`) | `halin_general_bounds`, `rho_halin_le_three_halves`, `algo1_computesListInTime`, `algo1_wordRAM_correct` | Faithful |
| Remark (`main.tex:672-674`, $K_4$ tightness) | `halinK4`, `isHalin_completeGraph_four_and_evc` | Faithful |
| Theorem `thm:improvedboundalgo1` (`main.tex:689-695`) | `algo1_four_thirds_of_high_mvc_or_many_leaves`, `algo1_improved_wordRAM_correct` | Faithful (see Notes) |
| Corollary (`main.tex:697-701`, internal degree $\ge 4$) | `algo1_four_thirds_of_internal_deg_ge_four` | Faithful |
| Observation (`main.tex:868-871`, no 3 consecutive cycle vertices in $S$) | `HalinGraph.exists_minVertexCover_no_three_consec` | Faithful |
| Algorithm `algo:main` (`main.tex:875-894`) & Claim `clm:classes_of_same_size` (`main.tex:926-944`) | Literal counterexample: `algo2Literal_not_isVertexCover_counterexample` + `counterexMVC_spec`; repaired algorithm: `algo2F`–`algo2Class`, `algo2_isVertexCover_and_same_size`, `algo2Program`, `algo2_computesListInTime`, `algo2_wordRAM_correct` | Repaired (see Notes) |
| Observation `obs:f_in_c1` (`main.tex:901-903`) | `algo2_far_mem_C1_and_root_mem_C2` | Faithful (on repaired Algo 2) |
| Lemma `lem:neighbour_of_child_of_hole_in_C1` (`main.tex:905-922`) | `algo2_unocc_cycle_neighbor_C1`, `algo2_unocc_cycle_neighbor_C2` | Faithful (on repaired Algo 2) |
| Claim `clm:caterpillarproof` (`main.tex:946-948`, `main.tex:1632-1738`) | `algo2_isEternalVertexCoverClass` | Faithful (on repaired Algo 2; see Notes) |
| Definition `def:spinemovements` (`main.tex:952-961`) | `holeChildExchange`, `holeParentExchange`, `splitSpineMove12`, `splitSpineMove21` | Faithful |
| Lemma `lem:fullspinemove` (`main.tex:964-1005`) | `fullspinemove_C1_to_C2`, `fullspinemove_C2_to_C1` | Faithful |
| Lemma `lem:splitspinemove` (`main.tex:1007-1111`) | `splitspinemove_C1_to_C2`, `splitspinemove_C2_to_C1` | Faithful |
| Lemma `lem:spiltcyclemove` (`main.tex:1368-1388`) | `splitcyclemove_C1_to_C2`, `splitcyclemove_C2_to_C1` | Faithful |
| Lemma `lem:size_of_c1` (`main.tex:1741-1760`) | `algo2_card_le_four_thirds` | Faithful (on repaired Algo 2) |
| Theorem `thm:main_caterpillar_bound` (`main.tex:1765-1767`) | `caterpillarHalin_evc_le_four_thirds_mvc`, `rho_caterpillarHalin_le_four_thirds`, `algo2_computesListInTime`, `algo2_wordRAM_correct` | Faithful (on repaired Algo 2) |

## Formalization Notes

1. **Boundary condition for the root vertex $r$ in Algorithm 2 (`main.tex:884`, `clm:classes_of_same_size` at `main.tex:926-935`, `arXiv:2607.23155`)**:
   - In the literal pseudocode of Algorithm 2 (`main.tex:884`), the set $F$ of added spine guards excludes both endpoints $f$ and $r$ of the spine ($u \in V(P(T)) \setminus (S \cup \{f, r\})$). When $r \notin S$ and its spine child $c(r) = f$ has a cycle neighbor in $S$, excluding $r$ from $F$ leaves $r \notin P_1$, hence $c(r) \notin P_2$, so $C_2$ fails to cover the tree edge between $c(r)$ and an uncovered cycle leaf attached to $c(r)$ (which contradicts `clm:classes_of_same_size`).
   - This is certified unconditionally under standard Lean axioms in `Papers.arxiv_2607_23155.algo2Literal_not_isVertexCover_counterexample` together with the explicit 7-vertex non-wheel caterpillar Halin graph `counterexHalin` and minimum vertex cover witness `counterexMVC_spec` ($S = \{1, 2, 3, 5\}$, $\mathrm{mvc} = 4$, no three consecutive cycle vertices in $S$, yet literal $C_2 = \{0, 3, 4, 6\}$ misses the edge $1\text{--}5$).
   - **Sharp repair**: Define $F'$ (`algo2F`) to retain the multiple-cycle-neighbor rule for internal spine vertices $u \notin \{r, f\}$ while allowing $u = r$ into $F'$ whenever $r \notin S$ and $c(r)$ has a cycle neighbor $c_{t_c} \in S$. In the charging proof of Lemma `lem:size_of_c1` (`algo2_card_le_four_thirds`), because $r$ is a fan center with at least two distinct cycle leaves $c_{t_{r1}}, c_{t_{r2}}$ (both forced into $S$ when $r \notin S$), $r \in C_1 \setminus S$ is charged to $\{c(r), c_{t_{r1}}, c_{t_c}\} \subseteq S$, while $r$'s second leaf $c_{t_{r2}} \in S$ is reserved for $f$ (charged to $\{c_{t_{f1}}, c_{t_{f2}}, c_{t_{r2}}\}$ whenever $f \notin S$). These 3-element subsets of $S$ remain pairwise disjoint across all $v \in C_1 \setminus S$, so $3|C_1| \le 4|S|$ and every downstream result (`obs:f_in_c1` through `thm:main_caterpillar_bound` and the linear-time Word-RAM certification `algo2_wordRAM_correct`) hold unconditionally.

2. **Proof of Theorem `thm:improvedboundalgo1`(ii) (`main.tex:682-687`, `arXiv:2607.23155`)**:
   - In the proof of Theorem `thm:improvedboundalgo1`(ii) ($l \ge 2n/3$, `main.tex:682-687`), the paper combines $k \le n - \lfloor l/2 \rfloor$ with $l \ge \lceil 2n/3 \rceil$ to write $\mathrm{evc}(G) \le 2n/3$, and then invokes $\mathrm{mvc}(G) \ge \lceil n/2 \rceil$ to conclude $\mathrm{evc}(G) \le \frac{4}{3}\mathrm{mvc}(G)$. When $n \equiv 1 \pmod{3}$ and $l = \lceil 2n/3 \rceil = (2n+1)/3$, however, $n - \lfloor l/2 \rfloor = (2n+1)/3 > 2n/3$. For odd $n \equiv 1 \pmod{6}$, $\mathrm{mvc}(G) \ge \lceil n/2 \rceil = (n+1)/2$ still suffices, whereas for even $n \equiv 4 \pmod{6}$ (e.g., $n = 4, l = 3$), $\lceil n/2 \rceil = n/2$ gives $\frac{4}{3}\lceil n/2 \rceil = 2n/3 < (2n+1)/3$.
   - Our proof of both clauses of Theorem `thm:improvedboundalgo1` (`algo1_four_thirds_of_high_mvc_or_many_leaves`) and the accompanying Corollary 1 (`algo1_four_thirds_of_internal_deg_ge_four`) closes this rounding gap cleanly for all $n$ by using the sharp Halin lower bound $2\,\mathrm{mvc}(G) \ge n + 1$ (`HalinGraph.card_add_one_le_two_mul_mvc`, proved via $2\alpha(G) \le n - 1$ in `HalinGraph.two_mul_indep_le_card_sub_one`), which gives $\mathrm{mvc}(G) \ge n/2 + 1$ for even $n \equiv 4 \pmod{6}$.

3. **Block prefix and spine-split boundary conventions (`main.tex:515-520`, `main.tex:1724`, `arXiv:2607.23155`)**:
   - In Section 3 (`main.tex:515-520`), allowing a block $U_i, \ldots, U_j$ to have an empty prefix of 3-guard units ($i \le k \le j + 1$) handles the case where all units in a maximal segment carry $\ge 4$ guards, and combining `lem:four_units` with `three_units_ge_four` handles $r \in \{1, 2, 3\}$ uniformly.
   - In Claim `clm:caterpillarproof` Case 2a (`main.tex:1724`), when the attacked edge is incident to $a = r$ in $C_1$ (or $a = f$ in $C_2$), allowing the degenerate upper/lower split index $j = i = 0$ (resp. $j = i = \mathrm{farIdx}$) in `splitspinemove_C1_to_C2` and `splitspinemove_C2_to_C1` covers the boundary uniformly.

## Verification

```bash
lake build
lake exe module-system Papers.arxiv_2607_23155
lake exe axioms --module Papers.arxiv_2607_23155
lake exe runLinter --no-build
```
