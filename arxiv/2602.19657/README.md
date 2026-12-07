# Exploration of Always $S$-Connected Temporal Graphs (`arXiv:2602.19657`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Exploration of Always $S$-Connected Temporal Graphs* by Duncan Adamson and Paul G Spirakis (`arXiv:2602.19657v1`). Every compiled definition, lemma, theorem, and corollary in the source preprint (`main.tex`) is formalized in `namespace Papers.arxiv_2602_19657` and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` and zero custom axioms.

## Source & Attribution

- **Title**: *Exploration of Always $S$-Connected Temporal Graphs*
- **Author(s)**: Duncan Adamson, Paul G Spirakis
- **Copyright**: Duncan Adamson and Paul Spirakis
- **Source**: https://arxiv.org/abs/2602.19657 (`arXiv:2602.19657v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

A temporal graph $\mathcal{G} = (G_1, \dots, G_T)$ on a finite vertex set $V$ is *always $S$-connected* for $S \subseteq V$ if in every snapshot $G_t$ each vertex lies in the same connected component as some vertex of $S$. Generalizing the always-connected exploration machinery to always $S$-connected temporal graphs yields an $m$-agent exploration bound (Theorem 1) and, via strict $(r, b)$-divisions and multi-to-single-agent simulation, improved single-agent exploration bounds for always-connected temporal graphs of bounded treewidth (Theorem 2), outerplanar temporal graphs (Theorem 5), temporal $m \times n$ grids (Theorem 6 and Corollary 2), and temporal interval graphs with few large maximal cliques (Corollary 3).

All Section 3 and Section 4 application results (Theorems 1, 2, 3, 5, 6 and Corollaries 1, 2, 3) are proved directly in their literal asymptotic forms; Theorem 4 is proved unconditionally with the corrected `+ n^2 b \log(n) / r` second term and in its literal `+ n^2 \log(n) / r` form under the balanced regime $n \le r^{3/2} b^3$ (which holds across all Section 4 applications). Four intermediate lemmas whose literal statements admit counterexamples under all standing hypotheses are accompanied by compiling disproofs and sharp repairs (detailed in [Formalization Notes](#formalization-notes)), from which all downstream theorems are derived. Commented-out sections in `main.tex` (Planar Graphs at lines 424–439 and Hardness / missing-one-edge grids at lines 489–537) are outside the compiled paper scope.

### Upstream Reuse

The formalization builds directly on canonical upstream graph-theory carriers and theorems rather than re-proving them:

- **Mathlib**: `SimpleGraph`, `SimpleGraph.Walk`, `SimpleGraph.Connected`, `SimpleGraph.IsClique`, `Maximal`, `SimpleGraph.pathGraph`, `SimpleGraph.boxProd`, `SimpleGraph.completeGraph`, `completeBipartiteGraph`.
- **TauCeti**: `TauCeti.Combinatorics.SimpleGraph.Connectivity.Menger` (`SimpleGraph.menger_vertex` used in the $K_4$-minor-free treewidth-$\le 2$ proof).
- **CslibFrontier**: `CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.{Basic,Bounds,Nice}` (`SimpleGraph.TreeDecomposition`, `SimpleGraph.treewidth`, `SimpleGraph.NiceTree`, `SimpleGraph.exists_niceTree_of_treewidth_le`, `SimpleGraph.treewidth_eq_zero_iff`).
- **PaperLib**: `PaperLib.Combinatorics.SimpleGraph.Outerplanar.Basic` (`SimpleGraph.IsOuterplanar`, `SimpleGraph.IsOuterplanar.not_isMinor_completeGraph_fin4`), `PaperLib.Combinatorics.GraphMinor.Contraction` (`SimpleGraph.IsMinor.ncard_edgeSet_le`), and `PaperLib.Combinatorics.SimpleGraph.IntervalGraph.Basic` (`PaperLib.Combinatorics.IntervalGraph.IsIntervalGraph`, `IsClosedIntervalRepr`, `isClosedIntervalRepr_iff_max_le_min`, `isIntervalGraph_iff_exists_isClosedIntervalRepr`, `IsIntervalRepr.biInter_nonempty_of_isClique`). *(Note: `PaperLib`'s `Chordal.JunctionTree` and `CliquePath` publicly import `PaperLib.Combinatorics.GraphMinor.Treewidth`, whose `SimpleGraph.Iso.treewidth_eq` clashes with `CslibFrontier`'s `SimpleGraph.Iso.treewidth_eq` when `Witnesses.lean` or `runLinter`/`axioms` loads both, so `maximalCliques` uses Mathlib's `Maximal G.IsClique` and `IntervalExploration.lean` orders clique bags privately from `IntervalGraph.Basic`.)*

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2602_19657/Defs.lean` | `TemporalGraph`, `underlying`, `avgDegree`, `IsAlwaysConnected`, `IsAlwaysSConnected`, `TemporalWalk`, exploration predicates |
| `Papers/arxiv_2602_19657/Tools.lean` | Lemma 1 (reachability), Lemma 2 (multi-to-single agent), Lemma 3 (there and back again), isolated-vertex lower-bound reduction |
| `Papers/arxiv_2602_19657/SConnectedLemmas.lean` | Lemma 4 (subset point-to-point reachability), counterexamples and repairs for Lemmas 5, 6, and 7 |
| `Papers/arxiv_2602_19657/SConnectedExploration.lean` | Theorem 1 and Corollary 1 |
| `Papers/arxiv_2602_19657/Divisions.lean` | `RBDivision`, `RBDivision.IsStrict`, `sep_card_le_of_subset_biUnion_boundary`, `degenerateUniv`, multi-agent and single-agent exploration (Theorems 3 and 4) |
| `Papers/arxiv_2602_19657/Treewidth.lean` | Average-degree bound via treewidth, strict $(\lceil n^{2/3}\rceil, 6k)$-division (Lemma 8), Theorem 2 |
| `Papers/arxiv_2602_19657/Outerplanar.lean` | Treewidth $\le 2$ for $K_4$-minor-free and outerplanar graphs, outerplanar temporal exploration (Theorem 5) |
| `Papers/arxiv_2602_19657/Grids.lean` | `gridGraph`, $O(n^2)$ fallback, strict $(\ell m, 2m)$-division, general and constant-width temporal grid exploration (Theorem 6 and Corollary 2) |
| `Papers/arxiv_2602_19657/IntervalGraphs.lean` | `IsIntervalRepr`, `IsIntervalGraph`, `IsMaximalClique`, `maximalCliques` (via `Maximal G.IsClique`), `≤ n` maximal-cliques bound (Lemma 9), `exists_cliquePath`, and $P_{m^3}^2$ division counterexample (Lemma 10) over `PaperLib.Combinatorics.SimpleGraph.IntervalGraph.Basic` |
| `Papers/arxiv_2602_19657/IntervalExploration.lean` | Clique-prefix threshold existence, sharp strict $(4\lceil n^{2/3}\rceil, 2\chi_k)$-division via `exists_cliquePath` (repaired Lemma 10), interval-graph exploration (Corollary 3) |
| `Papers/arxiv_2602_19657/Witnesses.lean` | Concrete, non-degenerate, time-varying temporal graphs inhabiting the joint hypotheses of the main theorems |

## Main Results

All declarations live in `namespace Papers.arxiv_2602_19657`.

| Source item (`main.tex` line) | Lean declaration(s) | Status |
| :--- | :--- | :--- |
| Def. Always $S$-Connected (`163–165`) | `TemporalGraph.IsAlwaysSConnected` | Faithful |
| Problem 1 (`181–184`) | `TemporalGraph.IsExplorableFrom`, `IsExplorableBy`, `IsSingleAgentExplorable` | Faithful |
| Lemma 1 (Lemma 2.1 in Erlebach et al., `231–234`) | `exists_temporalWalk_of_connected_snapshots`, `exists_temporalWalk_of_connected_snapshots_sharp` | Faithful |
| Lemma 2 (Lemma 2.2 in Erlebach et al., `236–239`) | `single_agent_of_multi_agent_exploration`, `single_agent_of_multi_agent_exploration_asymp` | Faithful |
| Sec. 2.2 lower-bound reduction (`241–249`) | `appendIsolated`, `isAlwaysSConnected_appendIsolated`, `not_isExplorableFrom_appendIsolated` | Faithful |
| Lemma 3 (`263–266`, `272`) | `exists_agent_reach_and_return`, `isExplorableReturning_by_there_and_back` | Faithful |
| Lemma 4 (`274–278`) | `exists_temporalWalk_in_subset`, `exists_temporalWalk_in_subset_nat` | Faithful |
| Lemma 5 (`312–315`) | `counterexample_small_set_big_impact`, `exists_small_dominating_subset` | Repaired (see Notes) |
| Lemma 6 (`331–334`) | `counterexample_path_length`, `exists_long_temporalWalk_core`, `exists_long_temporalWalk_sqrt` | Repaired (see Notes) |
| Lemma 7 (`342–345`) | `counterexample_splitting_X_by_go_and_return`, `exists_go_and_return_subset` | Repaired (see Notes) |
| Theorem 1 (`124–128`, `353–357`) | `exploring_S_always_connected`, `exploring_S_always_connected_sharp` | Faithful |
| Corollary 1 (`370–375`) | `total_exploration_m_agents` | Faithful |
| Def. $(r,b)$-Division (`383–391`) | `regionBoundary`, `RBDivision`, `RBDivision.IsStrict`, `RBDivision.sep_card_le_of_subset_biUnion_boundary` | Sharpened (see Notes) |
| Theorem 3 (`393–398`) | `exploration_of_strictDivision_multi_agent`, `exploration_of_strictDivision_multi_agent_sharp` | Faithful |
| Theorem 4 (`405–408`) | `exploration_of_strictDivision_single_agent`, `exploration_of_strictDivision_single_agent_literal` | Repaired (see Notes) |
| Lemma 8 (Treewidth division, `416–418`) | `exists_strictDivision_of_treewidth`, `exists_strictDivision_of_treewidth_general` | Faithful |
| Theorem 2 (`134–137`, `420–422`) | `treewidth_exploration`, `treewidth_exploration_eq` | Faithful |
| Theorem 5 (Outerplanar graphs, `443–445`) | `treewidth_le_two_of_isOuterplanar`, `outerplanar_exploration` | Faithful |
| Theorem 6 (Temporal grids, `449–455`) | `gridGraph`, `exists_strictDivision_gridGraph`, `grid_exploration` | Faithful |
| Corollary 2 (Constant-width grids, `457–459`) | `grid_exploration_const_m` | Faithful |
| Lemma 9 (Interval maximal cliques $\le n$, `465–467`) | `IsIntervalRepr`, `IsIntervalGraph`, `IsMaximalClique`, `maximalCliques`, `card_maximalCliques_le_card`, `exists_cliquePath` | Faithful |
| Lemma 10 (Interval division, `476–478`) | `counterexample_interval_division`, `exists_interval_clique_threshold`, `exists_strictDivision_intervalGraph` | Repaired (see Notes) |
| Corollary 3 (Interval exploration, `484–486`) | `intervalGraph_exploration` | Faithful |

### Modeling Conventions

- **Targeted manuscript version (`arXiv:2602.19657v1`)**: All statements, exponents (`m^3`, `b^3`, `b^4`, `k^{5.5}`), treewidth boundary parameter (`6k` in Lemma 8 at `main.tex:416-418`), and Section 4 applications (Outerplanar, Grids, and Interval Graphs at `main.tex:441-486`) match `arXiv:2602.19657v1` as staged in `.source/main.tex` and pinned in `formalization.yaml`.
- **Grid divisions (`Grids.lean`)**: Separating vertical strips of width $\ell$ in an $m \times n$ grid places a separator column on both the left and right of interior strips, yielding a strict $(\ell m, 2m)$-division (`exists_strictDivision_gridGraph`) and preserving the exact literal asymptotic bounds in `grid_exploration` (Theorem 6) and `grid_exploration_const_m` (Corollary 2).
- **Nonempty lifetime**: Following the paper's standing convention $\mathcal{G} = (G_1, \dots, G_T)$, theorems whose bound is multiplied by a positive power of `G.avgDegree` carry the explicit hypothesis `1 ≤ T`, ensuring that `G.avgDegree ≥ 1` on connected graphs with `n ≥ 2` and avoiding degeneracy at `T = 0`.

## Formalization Notes

During formalization of `arXiv:2602.19657v1` (`.source/main.tex`), four intermediate lemmas were found to require sharpened hypotheses or constants (each accompanied by a compiling counterexample theorem under standard Lean axioms and a sharp repair preserving every headline theorem), and two Section 4 formulations required explicit non-degeneracy or exponent-accounting adjustments:

1. **Dominating-set size in Lemma 5 (`main.tex:312-315`, `arXiv:2602.19657v1`)**:
   The stated upper bound $2k \log |X|$ omits the contribution of the $m - 1$ components in $S$ that may remain isolated from one another across all snapshots. On $m = 20$ disjoint static triangles (`Fin 20 × Fin 3`, $n = 60$, $\Delta = 2$, $k = 1$, $T = 241 = 2\Delta n / k + 1$, $X = V$ with $|X| = 60 \ge 2m + 2 = 42$), every dominating subset $X' \subseteq X$ must contain at least one vertex per component, forcing $|X'| \ge 20 > 2k \log |X|$ for both natural and base-2 logarithms. This is proved in `Papers.arxiv_2602_19657.counterexample_small_set_big_impact`, and the sharp repaired bound $|X'| \le (k + m - 1)(\lfloor \log_2 |X| \rfloor + 1)$ is proved in `Papers.arxiv_2602_19657.exists_small_dominating_subset`.

2. **Minimum target size in Lemma 6 (`main.tex:331-334`, `arXiv:2602.19657v1`)**:
   Without a lower bound comparing $|X|$ to $m^2 \log |X|$, an always $S$-connected temporal graph consisting of $m$ disjoint static edges ($K_2$) has every temporal walk confined to at most $2$ vertices while $\sqrt{|X| / (\Delta \log |X|)} / 16$ can be arbitrarily large. On `Fin 10000 × Fin 2` ($m = 10000$, $n = 20000$, $T = nm = 2 \times 10^8$, $\Delta = 1$, $X = V$), every temporal walk covers at most $2$ vertices whereas $\sqrt{|X| / (\Delta \log |X|)} / 16 > 2$ under both $\ln$ and $\log_2$. This is proved in `Papers.arxiv_2602_19657.counterexample_path_length`. Under the explicit regime hypothesis $m^2 (\lfloor \log_2 |X| \rfloor + 1) \le |X|$ (matching the epoch condition used in the proof of Theorem 1), the repaired walk-length bound is proved in `Papers.arxiv_2602_19657.exists_long_temporalWalk_sqrt` (via `exists_long_temporalWalk_core`).

3. **Block lifetime in Lemma 7 (`main.tex:342-345`, `arXiv:2602.19657v1`)**:
   With literal lifetime $T = 2nm^2$ partitioned into $2m + 1$ blocks, each block has length $\lfloor 2nm^2 / (2m + 1) \rfloor < mn$, which can be strictly shorter than the $n - 1$ steps required to traverse a path even when $m = 1$. On the static path $P_6$ (`Fin 6`, $S = \{0\}$, $m = 1$, $T = 2 \cdot 6 \cdot 1^2 = 12$, block length $4$), vertex $5$ is unreachable from $0$ within the first block of $4$ snapshots. This is proved in `Papers.arxiv_2602_19657.counterexample_splitting_X_by_go_and_return`. With block length $B \ge mn$ and total lifetime $T \ge (2m + 1)B$ (matching the epoch length $P = 4\Delta(2m+1)mn$ used in the proof of Theorem 1), the repaired splitting lemma is proved in `Papers.arxiv_2602_19657.exists_go_and_return_subset`.

4. **Separator-size bound in strict $(r, b)$-divisions (`main.tex:383-391`, `arXiv:2602.19657v1`)**:
   The literal definition of strict $(r, b)$-division (`main.tex:390`) bounds only the number of regions (`O(n / r)`) without explicitly bounding `|S|`. Without a bound on `|S|`, every finite graph admits the degenerate `(r, b)`-division `S = V`, `regions = ∅` (`RBDivision.degenerateUniv`), which satisfies `|regions| = 0 ≤ c · n / r` yet leaves `0` components for the region-by-region exploration argument of Theorem 3 (`main.tex:400-403`) and would trivially validate Lemma 10. Accordingly, `RBDivision.IsStrict c` requires both `|regions| ≤ c · n / r` and `|sep| ≤ c · (n / r) · b`, which is satisfied automatically whenever every separator vertex borders at least one region (`RBDivision.sep_card_le_of_subset_biUnion_boundary`) and holds for all division constructions in the paper (`exists_strictDivision_of_treewidth`, `exists_strictDivision_gridGraph`, `exists_strictDivision_intervalGraph`, `witness_treewidth_outerplanar_division`).

5. **Second summand in Theorem 4 (`main.tex:405-412`, `arXiv:2602.19657v1`)**:
   Applying Lemma 2 (`(T + n) k log n` with `k = b`) to Theorem 3 (`T = O(n r^{1/2} b^3 \Delta^{3/2} \log^{3/2}(r) + n^2 / r)`) multiplies both summands by `b \log n`, giving the unconditional bound $O(n r^{1/2} b^4 \Delta^{3/2} \log^{3/2}(r) \log n + n^2 b \log(n) / r)$ proved in `Papers.arxiv_2602_19657.exploration_of_strictDivision_single_agent` (where `main.tex:407` omitted the factor `b` in the second term). Whenever $n \le r^{3/2} b^3$ (which holds in every Section 4 application, where $r \ge n^{2/3}$), the factor `b` is absorbed into the first summand, recovering the exact literal bound with `+ n^2 \log(n) / r` in `Papers.arxiv_2602_19657.exploration_of_strictDivision_single_agent_literal`.

6. **Boundary size in Lemma 10 (Interval Graph Division Lemma, `main.tex:476-482`, `arXiv:2602.19657v1`)**:
   Cutting a clique path at cliques of size $\le \chi_k$ bounds each interior region's boundary by the union of its left and right cut cliques ($2\chi_k$ vertices), rather than a single clique of size $\chi_k$. On the squared paths $P_{m^3}^2$ (`squaredPathGraph (m ^ 3)`), which are interval graphs whose maximal cliques all have size $\chi_i = 3 < m^2 = n^{2/3}$, every interior region avoiding $\{0, 1, n - 2, n - 1\}$ has at least $4$ neighbors outside it, so no strict $(4 \lceil n^{2/3} \rceil, \chi_k)$-division exists for any strictness constant $c > 0$. This is proved in `Papers.arxiv_2602_19657.counterexample_interval_division`. The sharp repaired strict $(4 \lceil n^{2/3} \rceil, 2\chi_k)$-division (with strictness constant $8$) is proved in `Papers.arxiv_2602_19657.exists_strictDivision_intervalGraph` and directly implies the exact literal exploration bound in `Papers.arxiv_2602_19657.intervalGraph_exploration` (Corollary 3).
