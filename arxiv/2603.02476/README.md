# Lozenge Tiling by Computing Distances (`arXiv:2603.02476`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Lozenge Tiling by Computing Distances* by Jean-Marie Favreau, Yan Gerard, Pascal Lafourcade, and Léo Robert (`arXiv:2603.02476`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

Every compiled theorem, proposition, corollary, claim, and remark in `main.tex` is formalized in `namespace Papers.arxiv_2603_02476`. Theorem `thm:dc` includes an explicit modulo-3 height-congruence refinement (documented with a compiling counterexample and sharp repair in `## Formalization Notes` below); all downstream feasibility characterizations and algorithmic complexity bounds hold verbatim.

## Source & Attribution

- **Title**: *Lozenge Tiling by Computing Distances*
- **Author(s)**: Jean-Marie Favreau, Yan Gerard, Pascal Lafourcade, Léo Robert
- **Copyright**: Copyright © 2026 Jean-Marie Favreau, Yan Gerard, Pascal Lafourcade, Léo Robert (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.02476 (`arXiv:2603.02476v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

- `Papers/arxiv_2603_02476/TriangularGrid.lean` — 3D integer cube lattice `Cube`, isometric projection `Cube.proj` onto `TriVertex`, positive edges `PosEdge`, unit triangles `TriFace`, unit square faces `SquareFace` (Remark `remark`), regions `Region`, lozenge tilings `Tiling` / `TilingSolution`, full triangular grid `fullTriGrid`, and regular hexagons `hexagon n` with exact boundary, triangle, and vertex cardinalities ($6n$, $6n^2$, $3n^2 + 3n + 1$).
- `Papers/arxiv_2603_02476/SimpleConnectivity.lean` — Discrete walk homotopy `WalkHomotopic`, `Region.IsSimplyConnected`, closed 1-cochains, potential existence and uniqueness up to additive constant, Thurston's height-function lift (`thurston_roof_lift`, Theorem `thurstontheorem`), and simple connectivity of `hexagon n` ($n \ge 1$) and `fullTriGrid`.
- `Papers/arxiv_2603_02476/BoundaryConnectedness.lean` — Dual-ray cochain witnessing that a punctured hexagon is not simply connected (`puncturedHexagon_not_isSimplyConnected`), discrete Green's theorem, and boundary connectedness of finite simply connected regions (`boundary_connected_of_isSimplyConnected`).
- `Papers/arxiv_2603_02476/AscendantDicut.lean` — Directed cuts `IsDicut`, ascendant digraph `ascendantDigraph` ($\mathcal{H}_R$), acyclicity and $\mathbb{Z}$-periodicity, `roof_defines_dicut`, enhanced ascendant digraph `enhancedDigraph` ($\mathcal{H}_R^{X_1, X_2}$), and Proposition `propi` (`dicut_yields_tilingSolution`, `tiling_isSolution_iff_dicut`, `dicut_unique_up_to_shift`).
- `Papers/arxiv_2603_02476/DifferenceConstraints.lean` — Weighted difference constraint graph `dcEdge` ($DC(R, X_1, X_2)$), absorbing cycles `HasNegCycle`, counterexample `thm_dc_unconstrained_counterexample`, repaired bijection `tilingEquivCongruentDC` (Theorem `thm:dc`), unconstrained feasibility equivalence `nonempty_tiling_iff_nonempty_dc`, and the Absorbing Cycles Corollary (`tilable_iff_no_neg_cycle`).
- `Papers/arxiv_2603_02476/BellmanFordTiling.lean` — Timed Bellman–Ford wrapper `bellmanFordTimed` over upstream `CslibFrontier.Algorithms.Lean.BellmanFord.Basic` in `Cslib.Algorithms.Lean.TimeM ℕ`, the $O(|R^2|^2)$ Bellman–Ford tiling solver (`solveTilingBellmanFord`), exact positive-grid shortest-path formula `posGridDist`, contracted graph $G^{+-}$ (`contractedEdge`, `contractedAdjList`), Claim `cl` (`infinite_dc_feasible_iff_contracted`), and Corollary `col` (`decideInfiniteTiling`, $O(|X_1 \cup X_2|^3)$).
- `Papers/arxiv_2603_02476/ThurstonBoundary.lean` — Boundary vertex bound $|V(\partial R)| \le |\partial R|$, Thurston's boundary shortcut characterization (`not_tilable_iff_exists_boundary_shortcut`), horizontal ray bounds (`exists_horizontal_rays_to_boundary`), multi-source relaxation lemmas, and the extremal-dicut sandwich structure `ExtremalHeights`.
- `Papers/arxiv_2603_02476/BoundaryHeights.lean` — Bounded-degree adjacency lists `boundaryAdjList`, `posAdjList`, and `revPosAdjList`, the $O(|\partial R|)$ DFS boundary-traversal front end (`visitBoundary`, `computeBoundaryHeights`), cardinality bound $|R^0| \le 16|\partial R|^2$, and logarithmic bounds.
- `Papers/arxiv_2603_02476/ExtremalDicuts.lean` — Timed Dijkstra wrapper `dijkstraTimed` over upstream `CslibFrontier.Algorithms.Lean.Dijkstra.Memory`, Thurston's $O(|R| \log |R|)$ algorithm (`thurstonSolve`), and Step 1 of the Advancing Surface algorithm (`computeExtremalHeights`) computing lower and upper extremal height bounds in $O(|R| \log |R|) \subseteq O(|\partial R| \cdot |R^2|)$ time.
- `Papers/arxiv_2603_02476/AdvancingSurface.lean` — Timed DFS wrapper `dfsTimed` over upstream `CslibFrontier.Algorithms.Lean.DFS.Basic`, the finite intermediate cube band `CubeBand`, Step 2 (`advancingSurfaceFromBounds`), Theorem `wall` (`advancingSurface`, $O(|\partial R| \cdot |R^2|)$), closed-form empty/full $n \times n \times n$ cube bounds (`hexExtremalHeights`), Corollary `maincalissons` (`calissonAdvancingSurface`, $O(n^3)$), and concrete solvable/unsolvable non-vacuity witnesses (`calisson_hex2_solvable_witness`, `calisson_hex2_unsolvable_witness`, `infinite_grid_witnesses`).

## Mapping of Source Results

| Source result (`main.tex`) | Lean declaration(s) (`Papers.arxiv_2603_02476.*`) | Module |
| :--- | :--- | :--- |
| Theorem `wall` (`main.tex:332–336`, `1013–1075`) | `advancingSurface`, `advancingSurface_isSome_iff`, `advancingSurface_time_bound` ($O(\lvert\partial R\rvert \cdot \lvert R^2\rvert)$) | `AdvancingSurface.lean` |
| Corollary `maincalissons` (`main.tex:340–344`, `1076–1081`) | `calissonAdvancingSurface`, `calissonAdvancingSurface_isSome_iff`, `calissonAdvancingSurface_time_bound` ($\le 287 n^3$) | `AdvancingSurface.lean` |
| Theorem `thm:dc` (`main.tex:421–428`, `936`) | `tilingEquivCongruentDC`, `congruent_dc_edge_not_overlapped_iff`, `nonempty_tiling_iff_nonempty_dc`, `thm_dc_unconstrained_counterexample` (see `## Formalization Notes`) | `DifferenceConstraints.lean` |
| Bellman–Ford Corollary (`main.tex:456–462`, `966–984`) | `solveTilingBellmanFord`, `solveTilingBellmanFord_isSome_iff`, `solveTilingBellmanFord_time_bound` ($O(\lvert R^2\rvert^2)$) | `BellmanFordTiling.lean` |
| Corollary `col` (`main.tex:468–474`, `1192–1215`) | `decideInfiniteTiling`, `decideInfiniteTiling_correct`, `decideInfiniteTiling_time_bound` ($O(\lvert X_1 \cup X_2\rvert^3)$), `decideInfiniteTiling_time_bound_of_nonempty` | `BellmanFordTiling.lean` |
| Theorem `thurstontheorem` (`main.tex:561–571`) | `thurston_roof_lift` (plus `puncturedHexagon_not_isSimplyConnected` for Fig. `excluded`) | `SimpleConnectivity.lean`, `BoundaryConnectedness.lean` |
| Remark `remark` (`main.tex:617–621`) | `SquareFace.proj_corners_eq` | `TriangularGrid.lean` |
| Claim (`main.tex:655–657`) | `roof_defines_dicut` | `AscendantDicut.lean` |
| Proposition `propi` (`main.tex:801–804`) | `dicut_yields_tilingSolution`, `tiling_isSolution_iff_dicut`, `dicut_unique_up_to_shift` | `AscendantDicut.lean` |
| Absorbing Cycles Corollary (`main.tex:947–952`) | `tilable_iff_no_neg_cycle` | `DifferenceConstraints.lean` |
| Section 5.2 Thurston's Algorithm (`main.tex:984–1012`) | `not_tilable_iff_exists_boundary_shortcut`, `computeBoundaryHeights`, `thurstonSolve`, `thurstonSolve_isSome_iff`, `thurstonSolve_time_bound` ($O(\lvert R^2\rvert \log \lvert R^2\rvert)$) | `ThurstonBoundary.lean`, `BoundaryHeights.lean`, `ExtremalDicuts.lean` |
| Section 5.3 Step 1 (`main.tex:1025–1049`) | `computeExtremalHeights`, `computeExtremalHeights_isSome_iff`, `computeExtremalHeights_time_bound_logLinear` ($O(\lvert R^2\rvert \log \lvert R^2\rvert)$), `computeExtremalHeights_time_bound` ($O(\lvert\partial R\rvert \cdot \lvert R^2\rvert)$) | `ExtremalDicuts.lean` |
| Claim `cl` & $G^+$ Distance Formula (`main.tex:1149–1190`) | `infinite_dc_feasible_iff_contracted`, `posGridDist`, `posGridDist_proj_eq`, `posGridDist_le_posWalk_length`, `exists_posWalk_eq_posGridDist` | `BellmanFordTiling.lean` |

## Formalization Notes

- **Modulo-3 lattice height congruence in Theorem `thm:dc` (`main.tex:421–428, 936`, `arXiv:2603.02476`):**
  The statement of Theorem `thm:dc` asserts a one-to-one correspondence between solutions of `Tiling(R, X₁, X₂)` and *all* integer-valued functions $h : R^0 \to \mathbb{Z}$ satisfying the difference constraint system $DC(R, X_1, X_2)$ up to an additive constant. Under the literal integer constraint system (where every positive grid edge $u \to v$ carries weight $+1$ and boundary/constraint reverse edges carry weight $-1$), the additive-constant quotient of all integer solutions is strictly larger than the set of tilings because a cube $c = (x, y, z) \in \mathbb{Z}^3$ projecting to $v = \varphi(x, y, z) = (x - z, y - z)$ satisfies $x + y + z \equiv (x - z) + (y - z) \pmod{3}$, whereas an arbitrary integer solution of $DC(R, X_1, X_2)$ need not preserve this residue class modulo $3$ (only its differences along edges must be $\le 1$).

  - **Counterexample (`Papers.arxiv_2603_02476.thm_dc_unconstrained_counterexample`):** On the unit regular hexagon $\varhexagon_1$ (`hexagon 1`) with $X_1 = X_2 = \emptyset$, there are exactly $2$ lozenge tilings (corresponding to the two valid heights $h(0, 0) \in \{-3, 0\}$ relative to fixed boundary values), whereas the intermediate values $h(0, 0) \in \{-2, -1\}$ also satisfy every inequality of $DC(\varhexagon_1, \emptyset, \emptyset)$ (`hexOneCounterexampleHeight_isDCSolution`), yielding $4$ distinct additive-constant classes of integer solutions and precluding any bijection `TilingSolution (hexagon 1) ∅ ∅ ≃ DCSolutionModConst (hexagon 1) ∅ ∅`.
  - **Repaired bijection (`Papers.arxiv_2603_02476.tilingEquivCongruentDC`):** Restricting to solutions satisfying Thurston's congruence condition `IsHeightCongruent R h` (equivalently, $h(v) - h(u) \equiv \mathrm{baseHeight}(v) - \mathrm{baseHeight}(u) \pmod{3}$ for all $u, v \in R^0$, i.e. heights induced by 3D lattice cubes) restores the exact one-to-one correspondence up to an additive constant (`tilingEquivCongruentDC`), with edge non-overlap characterized by `h(e.tgt) - h(e.src) = 1` (`congruent_dc_edge_not_overlapped_iff`).
  - **Downstream invariance:** Every edge weight in $DC(R, X_1, X_2)$ is automatically congruent modulo $3$ to the base-height change of its endpoints (`dcEdge_weight_modEq`). Consequently, any feasible unconstrained DC solution can be rounded upward to a congruent dicut (`dicut_of_dcSolution`), so unconstrained DC feasibility is strictly equivalent to tilability (`nonempty_tiling_iff_nonempty_dc`), and Bellman–Ford shortest-path distances from a single source preserve congruence automatically. Every downstream theorem and corollary in the paper (Absorbing Cycles Corollary, Bellman–Ford Corollary, Claim `cl`, Corollary `col`, Theorem `wall`, and Corollary `maincalissons`) therefore holds verbatim.

- **Explicit domain-validity hypotheses and timed setup accounting (`main.tex:307–315, 1004–1012`):**
  - The problem description (`main.tex:307–310`) assumes `X₁` and `X₂` act on edges of $R$, and explicitly requires two adjacent lozenges in $R$ along every edge of $X_2$ ("interior saliency constraints", `main.tex:313`). Accordingly, finite-region theorems carry the standard domain hypotheses `X₁ ⊆ R.edges` (preventing spurious cross-exterior constraints on non-convex regions) and `X₂ ⊆ R.intEdges`, and hexagon results carry `1 ≤ n` (since `hexagon 0` contains no unit triangles).
  - Timed finite-region and infinite-grid solvers enumerate vertex sets from `R.IsFinite` / `Finset` via `Set.Finite.toFinset` / `Finset.toList` (`noncomputable` in Lean) and account for the $O(|R|)$ / $O(|X_1 \cup X_2|)$ vertex-enumeration setup inside `TimeM ℕ`.
  - In `thurstonSolve` and `computeExtremalHeights`, boundary heights $h_B$ are shifted by $M = \min_{b \in V(\partial R)} h_B(b)$ (and $M' = \max_{b \in V(\partial R)} h_B(b)$ for the lower cut) from a super-source so that all edge weights are nonnegative integers, running upstream `Cslib.Algorithms.Lean.Dijkstra.Memory.run` directly in $O(|R| \log |R|)$ time.

## Upstream Reuse

This formalization directly builds upon upstream verified algorithms and data structures:

- `Cslib.Algorithms.Lean.TimeM` (`TimeM ℕ`, `TimeM.tick`, return-value and running-time monadic laws) for formal running-time bounds across all algorithms.
- `CslibFrontier.Algorithms.Lean.BellmanFord.Basic` (`bellmanFord`, `round`, `relax`, `init`, `check`, `Walk`, `walkWeight`, `NegCycleReachable`, `IsShortestDist`, `bellmanFord_eq_none_iff`, `isShortestDist_of_bellmanFord_eq_some`) for the $O(|R^2|^2)$ Bellman–Ford solver and the $O(|X_1 \cup X_2|^3)$ infinite-grid decision procedure.
- `CslibFrontier.Algorithms.Lean.Dijkstra.Memory` (`Cslib.Algorithms.Lean.Dijkstra.Memory.run`, `run_spec`, `memCost`) for the $O(|R| \log |R|)$ Thurston solver (`thurstonSolve`) and Step 1 of the Advancing Surface algorithm (`computeExtremalHeights`).
- `CslibFrontier.Algorithms.Lean.DFS.Basic` (`DFS.State`, `DFS.Edge`, `DFS.visit`, `DFS.dfs`, `DFS.mem_dfs_visited_iff`) for Step 2 of the Advancing Surface algorithm (`Theorem wall` and `Corollary maincalissons`).
- `Mathlib.Combinatorics.Digraph.Basic` (`Digraph`) and standard `Mathlib` finset/order/integer libraries.

## Building

```bash
lake build
```
