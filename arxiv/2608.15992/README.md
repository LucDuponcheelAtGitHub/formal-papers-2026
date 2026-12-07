# Two conjectures on graphs and their edge-path matrices (`arXiv:2608.15992`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Metrose Metsidik and Xian'an Jin, *"Two conjectures on graphs and their edge-path matrices"* (`arXiv:2608.15992`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record four statement discrepancies identified in the compiled LaTeX source (`Two_conjectures_on_graphs_and_their_edge-path_matrices-arXiv.tex`) of Metrose Metsidik and Xian'an Jin, *"Two conjectures on graphs and their edge-path matrices"* (`arXiv:2608.15992`), together with compiling counterexamples and sharp amended theorems formalized in `Papers/arxiv_2608_15992/Errata.lean`, as well as explicit non-degeneracy and connectivity boundary guards used in the Lean statements.

None of these four discrepancies affects the truth of the paper's main theorems (Conjecture 1.1, Conjecture 1.2, Theorem 2.7, Theorem 2.9, Corollary 2.10, Corollary 2.11, Corollary 2.12, or Theorem 3.3), which are proved under standard Lean axioms in `CactusBounds.lean`, `StrictBound.lean`, and `Eulerian.lean`.

---

### 1. Isoperimetric Cut Bound (Claim 2.5) and Matching Deletion (Lemma 2.4)

- **Source location**: Section 2, Lemma 2.4 (lines 181–183) and Claim 2.5 (lines 231–240).
- **Note**:
  - Claim 2.5 asserts that for any subset `X` of vertices of a circulant graph `G = Cir(n, S)` with `|S| = q ≥ 4` and `l ∈ S`, the boundary size `|∂X|` is bounded below by the boundary size of an interval of cardinality `|X|`. When `S` does not generate `ℤ / nℤ` (or generates a sparse subgroup), a coset/union-of-cosets subset `X` can have strictly smaller edge boundary than an interval of the same size.
  - Consequently, Lemma 2.4 — which states that deleting any matching `F` with `|F| < ⌊n / 2⌋` leaves `q` edge-disjoint paths between any two uncovered vertices whenever `q ≥ 4` and `l ∈ S` — does not hold at `q = 4` for `n ∈ {8, 9}`.
- **Counterexamples (`Errata.lean`)**:
  - `claim_stronger_counterexample_eight` and `ml_1001_counterexample_eight`: on `G = Cir(8, {2, 3, 5, 6})` (`n = 8`, `q = 4`, `l = 3 ∈ S`), the `4`-subset `X = {0, 1, 3, 5}` has cut size `8 < 10`, and deleting the `3`-edge matching `F = {s(0, 2), s(1, 3), s(4, 6)}` (`|F| = 3 < 4`) leaves uncovered vertices `5, 7` separated by the `3`-edge cut `{0, 3, 5, 6}`, with at most `3 < 4` edge-disjoint paths.
  - `claim_stronger_counterexample_nine` and `ml_1001_counterexample_nine`: on `G = Cir(9, {1, 4, 5, 8})` (`n = 9`, `q = 4`, `l = 4 ∈ S`), the `4`-subset `X = {0, 1, 2, 5}` has cut size `8 < 10`, and deleting the `3`-edge matching `F = {s(0, 8), s(1, 2), s(3, 4)}` (`|F| = 3 < 4`) leaves uncovered vertices `5, 6` separated by the `3`-edge cut `{0, 1, 4, 5}`, with at most `3 < 4` edge-disjoint paths.
- **Adjusted formulation (`Errata.lean`)**:
  - `circulantGraphFin_deleteEdges_matching_isEdgeReachable`: strengthening `4 ≤ |S|` to the sharp density threshold `n / 2 + 1 ≤ |S|` guarantees `|S|` edge-disjoint paths between any two uncovered vertices after deleting any matching `F`.

---

### 2. Degree-Two Subgraph Deletion (Lemma 2.6)

- **Source location**: Section 2, Lemma 2.6 (lines 355–357).
- **Note**:
  - Lemma 2.6 asserts that for `G = Cir(n, S)` with `q = |S|`, `n ≠ 6`, `l ∈ S`, and (when `n` is even) `r ∈ S`, deleting the edges of any subgraph `H ⊆ G` with `|E(H)| < n`, `Δ(H) ≤ 2`, and `H` not `2`-regular preserves `t` edge-disjoint paths (`t ∈ {q - 1, q}`) between any two vertices whose remaining degrees are at least `t`.
  - When `q` is small relative to `n`, a small cut `X` can lose up to `2|X| - 2` edges to `H` without making `H` `2`-regular, reducing connectivity below `t`.
- **Counterexamples (`Errata.lean`)**:
  - `ml_1002_counterexample_seven`: on `G = Cir(7, {1, 3, 4, 6})` (`n = 7`, `q = 4`, `l = 3 ∈ S`), removing the `3`-edge path `H` with edge set `{s(0, 1), s(0, 4), s(1, 2)}` (`|E(H)| = 3 < 7`, `Δ(H) ≤ 2`, `H` not `2`-regular) leaves vertices `3` and `5` of full degree `4 = q` separated by the `3`-edge cut `{0, 2, 3, 6}`, giving a counterexample to `4`-edge-reachability (`t = 4`).
  - `ml_1002_counterexample_ten`: on `G = Cir(10, {2, 3, 4, 6, 7, 8})` (`n = 10`, `q = 6`, `l = 3 ∈ S`, `r = 4 ∈ S`), removing the `6`-edge subgraph `H` with edge set `{s(1, 4), s(4, 7), s(6, 9), s(9, 2), s(6, 3), s(8, 1)}` (`|E(H)| = 6 < 10`, `Δ(H) ≤ 2`, `H` not `2`-regular) leaves vertices `0` and `5` of full degree `6 = q` separated by the `4`-edge cut `{0, 2, 4, 6, 8}`, giving a counterexample to both `6`- and `5`-edge-reachability (`t ∈ {5, 6}`).
- **Adjusted formulation (`Errata.lean`)**:
  - `circulantGraphFin_deleteEdges_sub_maxDegree_two_isEdgeReachable`: requiring `n / 2 + 2 ≤ |S|` guarantees `t`-edge-reachability (`t ∈ {q - 1, q}`) between any two vertices of degree at least `t` in `G - E(H)`.

---

### 3. Nonexistence of `Q_9^3` and `Q_9^4` in Claim 2.8 (Case B)

- **Source location**: Section 2, Claim 2.8 (lines 597–605) and Case B of its proof (lines 637–649).
- **Note**:
  - A super `q`-wheel `Q_n^q = Cir(n - 1, S) ∨ K_1` requires `|S| = q - 1`, `l(n - 1) ∈ S`, and (when `n - 1` is even) `r(n - 1) ∈ S`.
  - For `n = 9`, we have `n - 1 = 8`, `l(8) = 3`, and `r(8) = 2`. Symmetry `s ∈ S ↔ 8 - s ∈ S` forces `{2, 3, 5, 6} ⊆ S`, so `|S| ≥ 4` and `q ≥ 5`. Thus no super `3`-wheel `Q_9^3` or super `4`-wheel `Q_9^4` exists, and Case B cannot obtain an edge-maximal `3`- or `4`-cactus on `9` vertices by deleting a `2`-factor from `Q_9^5` or `Q_9^6` (moreover, the unique `Q_9^6` has `S = {2, 3, 4, 5, 6}`, which is edge-disjoint from `Cir(8, {1, 7})`).
- **Counterexamples and explicit `9`-vertex extremal witnesses (`Errata.lean`)**:
  - `not_isSuperWheel_nine_three` and `not_isSuperWheel_nine_four` prove that no graph on `Fin 9` satisfies `IsSuperWheel G 3` or `IsSuperWheel G 4`.
  - `superWheel_nine_six_disjoint_cir_one` proves that any `Q_9^6` has `S = {2, 3, 4, 5, 6}` and is edge-disjoint from `Cir(8, {1, 7})`.
  - `witness_nine_three_cactus_extremal` (`Cir(8, {1, 7}) ∨ K_1`) and `witness_nine_four_cactus_extremal` (`Cir(8, {1, 4, 7}) ∨ K_1`) construct single-block `3`- and `4`-cacti on `9` vertices attaining the extremal sizes `16` and `20`.

---

### 4. Odd-Degree Vertex Edge-Path Parity (Lemma 3.1)

- **Source location**: Section 3, Lemma 3.1 (lines 736–738) and its proof (lines 740–770).
- **Note**:
  - Lemma 3.1 asserts that if `v` has odd degree in a simple graph `G`, then there is an odd number of edge-disjoint paths between `v` and at least one **neighbor** of `v`.
  - In the proof (lines 746–766), closed trails formed by a `v`–`u_i` path plus the edge `v u_i` are indexed by unordered pairs `{u_i, u_j}` of neighbors of `v`; two distinct closed trails can share the same unordered pair of neighbors `{u_i, u_j}` (forming a multiset rather than a simple family of `2`-element subsets), so the set-union inclusion–exclusion count does not apply directly.
- **Counterexample (`Eulerian.lean`, `Errata.lean`)**:
  - `completeBipartiteGraph_two_three_counterexample`: on the complete bipartite graph `K_{2,3}` (`completeBipartiteGraph (Fin 2) (Fin 3)`), vertex `.inl 0` has odd degree `3`, every neighbor `.inr j` (`j ∈ {0, 1, 2}`) has degree `2` and edge-path entry `EP(K_{2,3})(.inl 0, .inr j) = 2` (even), whereas the non-neighbor `.inl 1` has `EP(K_{2,3})(.inl 0, .inl 1) = 3` (odd).
  - `ml_2222_pair_family_three_neighbors` illustrates the inclusion–exclusion parity gap on `{ {0, 1}, {1, 2}, {0, 2} }`.
- **Adjusted formulation (`Eulerian.lean`)**:
  - `exists_ne_odd_edgePathMatrix_of_odd_degree`: replacing "neighbor of `v`" with any distinct vertex `u ≠ v` yields a true statement proved via Gomory–Hu cut trees, which suffices without modification to complete the proof of Theorem 3.3.

---

### 5. Non-Degeneracy and Connectivity Boundary Guards

In Lean 4, empty, single-vertex, or degenerate-parameter cases are made explicit where the paper implicitly assumes non-degenerate graphs:

- **Theorem 2.1 (`edgePathMatrix_eq_two_smul_offDiagOnes_iff_isTwoCactus`)**: assumes `[Nontrivial V]`, excluding the single-vertex graph `K_1` where `EP(K_1) = 0 = 2(J_1 - I_1)` holds vacuously while `K_1` has no cycle block.
- **Proposition 2.2 (`twoCactus_edge_bounds`, `twoCactus_edge_bounds_rat`)**: assumes `[Nontrivial V]`, excluding `K_1` where `1 ≤ 0` fails.
- **Lemma 2.3 (`edgePathMatrix_eq_smul_offDiagOnes_iff_isKCactus`)**: assumes `[Nonempty V]` and `1 ≤ q`, excluding `q = 0` where disconnected edgeless graphs satisfy `EP(G) = 0` without being connected.
- **Theorem 2.9 (`ncard_edgeSet_bounds_of_edgePathMatrix_eq`, `ncard_edgeSet_bounds_of_edgePathMatrix_eq_rat`)**: assumes `[Nontrivial V]`, excluding `K_1` where `q / 2 ≤ 0` fails for `q ≥ 1`.
- **Conjecture 1.1 / Corollary 2.11 (`ncard_edgeSet_le_of_edgePathMatrix_le_rat`)**: the rational form assumes `[Nonempty V]` to exclude `n = 0`, while the cleared-denominator natural-number form (`two_mul_ncard_edgeSet_le_of_edgePathMatrix_le`) requires no `[Nonempty V]` guard.
- **Conjecture 1.2 / Theorem 3.3 (`isEulerianGraph_iff_forall_even_edgePathMatrix`, `isEulerianGraph_iff_forall_even_edgePathMatrix_of_isActiveConnected`)**: makes explicit the connectivity / active-connectivity assumption (`G.Connected` or `G.IsActiveConnected`, matching Theorem 3.2), whose necessity is witnessed on `C_3 ⊕g C_3` by `sharpness_isActiveConnected_sum_cycleGraph_three`.

## Source & Attribution

- **Title**: *Two conjectures on graphs and their edge-path matrices*
- **Author(s)**: Metrose Metsidik, Xian'an Jin
- **Copyright**: Copyright © 2026 Metrose Metsidik, Xian'an Jin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.15992 (`arXiv:2608.15992v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

The formalization covers all definitions, propositions, lemmas, theorems, corollaries, and remarks in the compiled LaTeX source (`Two_conjectures_on_graphs_and_their_edge-path_matrices-arXiv.tex`, `arXiv:2608.15992`), verified entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Edge-path matrices and `k`-cacti (Sections 1–2)**:
   - Formalizes `edgePathMatrix G` (`EP(G)`), `offDiagOnes V` (`J - I`), the tree characterization `isTree_iff_edgePathMatrix_eq_offDiagOnes`, and the predicates `IsTwoCactus` and `IsKCactus`.
   - Proves that `EP(G) = q(J_n - I_n)` characterizes `q`-cacti (Lemma 2.3, `edgePathMatrix_eq_smul_offDiagOnes_iff_isKCactus`, under `[Nonempty V]` and `1 ≤ q`), that `EP(G) = 2(J_n - I_n)` characterizes `2`-cacti (Theorem 2.1, `edgePathMatrix_eq_two_smul_offDiagOnes_iff_isTwoCactus`, under `[Nontrivial V]`), and that nontrivial finite `2`-cacti satisfy `n ≤ |E(G)| ≤ 3(n - 1)/2` (Proposition 2.2, `twoCactus_edge_bounds`, `twoCactus_edge_bounds_rat`).
2. **Circulants, super `q`-wheels, Conjecture 1.1, and strict bounds (Section 2)**:
   - Formalizes circulant graphs `circulantGraphFin n S`, parameters `circulantParamL` and `circulantParamR`, cone graphs, and super `q`-wheels `superWheel m S` (`IsSuperWheel`).
   - Proves **Conjecture 1.1 / Corollary 2.11** (`EP(G) ≤ q(J_n - I_n) → |E(G)| ≤ (q + 1)(n - 1)/2`, `two_mul_ncard_edgeSet_le_of_edgePathMatrix_le` and `ncard_edgeSet_le_of_edgePathMatrix_le_rat`), the single-block `q`-cactus upper bound (Theorem 2.7, `two_mul_ncard_edgeSet_le_of_isKCactus_of_blockCount_eq_one`), the two-sided bounds `nq/2 ≤ |E(G)| ≤ (q + 1)(n - 1)/2` when `EP(G) = q(J_n - I_n)` (Theorem 2.9, `ncard_edgeSet_bounds_of_edgePathMatrix_eq`, under `[Nontrivial V]`), the equality `|E(G)| = (q + 1)(n - 1)/2` when every block is a super `q`-wheel (Corollary 2.10, `two_mul_ncard_edgeSet_eq_of_forall_isBlock_isSuperWheel`), and the strict inequality `|E(G)| < (q + 1)(n - 1)/2` when `EP(G) < q(J_n - I_n)` (Corollary 2.12, `two_mul_ncard_edgeSet_lt_of_edgePathMatrix_lt`).
   - Formalizes both closing remarks of Section 2: minimal `q`-edge-connectivity of graphs with `EP(G) = q(J_n - I_n)` alongside the exact comparison against Mader's bound `q(n - q)` (Remark 2.13, `isMinimallyEdgeConnected_of_edgePathMatrix_eq`, `mader_minus_kCactus_bound_eq_rat`), and the sharp multigraph upper bound `|E(G)| ≤ q(n - 1)` achieved by `pathBananaGraph n q` (Remark 2.14, `ncard_edgeSet_le_of_loopless_edgeReachability_le`, `pathBananaGraph_witness`).
3. **Eulerian graphs and Conjecture 1.2 (Section 3)**:
   - Proves **Conjecture 1.2 / Theorem 3.3**: under the standard graph-theoretic connectivity convention of Section 3 (explicit in Euler's theorem, Theorem 3.2, and generalized here to active connectivity `G.IsActiveConnected` allowing isolated vertices; sharpness on `C_3 ⊕g C_3` proved in `sharpness_isActiveConnected_sum_cycleGraph_three`), a finite simple graph is Eulerian if and only if every entry of `edgePathMatrix G` is even (`isEulerianGraph_iff_forall_even_edgePathMatrix_of_isActiveConnected`, `isEulerianGraph_iff_forall_even_edgePathMatrix`), together with the local edge-connectivity formulation (`isEulerianGraph_iff_forall_even_edgeReachability`).
4. **Source statement discrepancies and adjusted formulations (`## Formalization Notes`)**:
   - Four intermediate claims/lemmas in the preprint (Lemma 2.4, Claim 2.5, Lemma 2.6, Claim 2.8 Case B, and Lemma 3.1) admit concrete finite counterexamples under the stated hypotheses; all four counterexamples and sharp amended theorems are proved in `Papers/arxiv_2608_15992/Errata.lean` and documented in `## Formalization Notes`. Because our proofs of the main theorems (Conjecture 1.1, Theorem 2.7, Theorem 2.9, Corollary 2.10, Corollary 2.11, Corollary 2.12, and Theorem 3.3) use Gomory–Hu cut trees and Mader's extremal degree-sum bound rather than those four intermediate steps, all main results of the paper hold under standard Lean axioms.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2608_15992.lean` | Umbrella module re-exporting all formalization modules |
| `Papers/arxiv_2608_15992/Defs.lean` | `edgePathMatrix`, `offDiagOnes`, tree characterization, `IsTwoCactus`, `IsKCactus`, circulant parameters `l`/`r`, `superWheel`, `IsSuperWheel`, `IsEulerianGraph` |
| `Papers/arxiv_2608_15992/CirculantCactus.lean` | Vertex-transitive & circulant edge-path matrices, `k`-cactus & `2`-cactus characterizations (Theorem 2.1, Lemma 2.3), and `2`-cactus edge bounds (Proposition 2.2) |
| `Papers/arxiv_2608_15992/SuperWheels.lean` | Cone-graph cut/block/edge-path lifting and super `q`-wheel theorems |
| `Papers/arxiv_2608_15992/CactusBounds.lean` | Conjecture 1.1 / Corollary 2.11, single-block `q`-cactus bound (Theorem 2.7), two-sided bounds (Theorem 2.9), and super `q`-wheel block equality (Corollary 2.10) |
| `Papers/arxiv_2608_15992/ContractionRigidity.lean` | Set-contraction and cut-tree sub-cut helpers for Mader equality-rigidity induction |
| `Papers/arxiv_2608_15992/StrictBound.lean` | Strict inequality corollary (Corollary 2.12): `EP(G) < q(J - I) → |E(G)| < (q + 1)(n - 1)/2` |
| `Papers/arxiv_2608_15992/MultigraphExtremal.lean` | Remarks 2.13–2.14: minimal `q`-edge-connectivity, Mader's bound comparison, and sharp multigraph bound `q(n - 1)` |
| `Papers/arxiv_2608_15992/Eulerian.lean` | Odd-degree parity lemma (Lemma 3.1 repair), Euler's theorem (Theorem 3.2), Conjecture 1.2 / Theorem 3.3, and edge-connectivity parity equivalence |
| `Papers/arxiv_2608_15992/Errata.lean` | Compiling counterexamples and adjusted formulations for the four source statement discrepancies |

## Source-to-Lean Correspondence

| Compiled source item (`arXiv:2608.15992`) | Lean 4 declaration(s) in `Papers.arxiv_2608_15992` |
|:--- |:--- |
| Edge-path matrix `EP(G)` and `J - I` (§1) | `edgePathMatrix`, `offDiagOnes` (`Defs.lean`) |
| Tree characterization `EP(G) = J - I` (§1) | `isTree_iff_edgePathMatrix_eq_offDiagOnes` (`Defs.lean`) |
| Conjecture 1.1 | `two_mul_ncard_edgeSet_le_of_edgePathMatrix_le`, `ncard_edgeSet_le_of_edgePathMatrix_le_rat` (`CactusBounds.lean`) |
| Conjecture 1.2 | `isEulerianGraph_iff_forall_even_edgePathMatrix_of_isActiveConnected`, `isEulerianGraph_iff_forall_even_edgePathMatrix` (`Eulerian.lean`) |
| Theorem 2.1 (Akbari et al.; `[Nontrivial V]`) | `edgePathMatrix_eq_two_smul_offDiagOnes_iff_isTwoCactus` (`CirculantCactus.lean`) |
| Proposition 2.2 (`[Nontrivial V]`) | `twoCactus_edge_bounds` (`CirculantCactus.lean`), `twoCactus_edge_bounds_rat` (`CactusBounds.lean`) |
| Lemma 2.3 (`[Nonempty V]`, `1 ≤ q`) | `edgePathMatrix_eq_smul_offDiagOnes_iff_isKCactus` (`CirculantCactus.lean`) |
| Circulants `Cir(n, S)` & parameters `l`, `r` (§2) | `circulantGraphFin`, `circulantParamL`, `circulantParamR`, `isKCactus_circulantGraphFin_of_coprime` (`Defs.lean`, `CirculantCactus.lean`) |
| Lemma 2.4 & Claim 2.5 | Counterexamples `claim_stronger_counterexample_eight`, `ml_1001_counterexample_eight`, `claim_stronger_counterexample_nine`, `ml_1001_counterexample_nine` & adjusted formulation `circulantGraphFin_deleteEdges_matching_isEdgeReachable` (`Errata.lean`; see `## Formalization Notes`) |
| Lemma 2.6 | Counterexamples `ml_1002_counterexample_seven`, `ml_1002_counterexample_ten` & adjusted formulation `circulantGraphFin_deleteEdges_sub_maxDegree_two_isEdgeReachable` (`Errata.lean`; see `## Formalization Notes`) |
| Theorem 2.7 | `two_mul_ncard_edgeSet_le_of_isKCactus_of_blockCount_eq_one`, `ncard_edgeSet_le_of_isKCactus_of_blockCount_eq_one_rat` (`CactusBounds.lean`) |
| Super `q`-wheel `Q_n^q` & Claim 2.8 | `superWheel`, `IsSuperWheel`, `IsSuperWheel.isKCactus_and_blockCount_eq_one` (`Defs.lean`, `SuperWheels.lean`); Case B counterexamples `not_isSuperWheel_nine_three`, `not_isSuperWheel_nine_four`, `superWheel_nine_six_disjoint_cir_one`, and extremal witnesses `witness_nine_three_cactus_extremal`, `witness_nine_four_cactus_extremal` (`Errata.lean`; see `## Formalization Notes`) |
| Theorem 2.9 (`[Nontrivial V]`) | `ncard_edgeSet_bounds_of_edgePathMatrix_eq`, `ncard_edgeSet_bounds_of_edgePathMatrix_eq_rat` (`CactusBounds.lean`) |
| Corollary 2.10 | `two_mul_ncard_edgeSet_eq_of_forall_isBlock_isSuperWheel`, `ncard_edgeSet_eq_of_forall_isBlock_isSuperWheel_rat`, `twoSuperWheelFourGraph_witness` (`CactusBounds.lean`) |
| Corollary 2.11 (`EP(G) ≤ q(J_n - I_n)`) | `two_mul_ncard_edgeSet_le_of_edgePathMatrix_le`, `ncard_edgeSet_le_of_edgePathMatrix_le_rat` (`CactusBounds.lean`) |
| Corollary 2.12 (`EP(G) < q(J_n - I_n)`) | `two_mul_ncard_edgeSet_lt_of_edgePathMatrix_lt`, `ncard_edgeSet_lt_of_edgePathMatrix_lt_rat` (`StrictBound.lean`) |
| Remark 2.13 (minimal `q`-edge-connectivity & Mader's gap) | `IsMinimallyEdgeConnected`, `isMinimallyEdgeConnected_of_edgePathMatrix_eq`, `mader_minus_kCactus_bound_eq_rat`, `mader_minus_kCactus_bound_pos` (`MultigraphExtremal.lean`) |
| Remark 2.14 (multigraph bound `q(n - 1)`) | `ncard_edgeSet_le_of_loopless_edgeReachability_le`, `ncard_edgeSet_le_of_loopless_edgeReachability_eq`, `pathBananaGraph_witness` (`MultigraphExtremal.lean`) |
| Lemma 3.1 | Counterexample `completeBipartiteGraph_two_three_counterexample`, parity witness `ml_2222_pair_family_three_neighbors`, & adjusted formulation `exists_ne_odd_edgePathMatrix_of_odd_degree` (`Eulerian.lean`, `Errata.lean`; see `## Formalization Notes`) |
| Theorem 3.2 (Euler) | `euler_theorem`, `euler_theorem_of_isActiveConnected` (`Eulerian.lean`) |
| Theorem 3.3 & local edge-connectivity corollary | `isEulerianGraph_iff_forall_even_edgePathMatrix`, `isEulerianGraph_iff_forall_even_edgePathMatrix_of_isActiveConnected`, `isEulerianGraph_iff_forall_even_edgeReachability` (`Eulerian.lean`) |
