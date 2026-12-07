# Canonical Ramsey Theorem for Graphs with Clean Intersections

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Matías Azócar Carvajal, Ayush Basu, Christian Reiher, Vojtěch Rödl, Giovanne Santos, and Mathias Schacht, *Canonical Ramsey theorem for graphs with clean intersections* (`arXiv:2606.16955`).

## Formalization Notes

The notes below record statement discrepancies observed while formalizing *Canonical Ramsey theorem for graphs with clean intersections* (`arXiv:2606.16955v1`, submitted 2026-06-15, updated 2026-06-16; compiled source `canonical-clean.tex`). Sections 1–2, 3.1–3.2, and 4–7 exhibit no formalization discrepancies. Every Section 3.3 discrepancy below involves a lower bound on the branch-length parameter `k` that is too small to rule out self-loops, copy collapses, vertex-ordering contradictions, or non-clean intersections; the main downstream propositions (Proposition 2.5, Theorem 2.4, Theorem 1.1) choose `k >= 9` and are unaffected.

Machine-checked counterexamples on genuine ordered simple-graph carriers and repaired proofs live in `Papers/arxiv_2606_16955/SmallKCounterexamples.lean` and the Section 3.3 pattern modules (`PatternsMatching.lean`, `PatternsCrossing.lean`, `PatternsPathTwo.lean`, `PatternsTwoMonoCherries.lean`).

---

### 1. Separated matching construction (Definition 3.8, Lemma 3.9, `k = 1`)

- **Source location**: `canonical-clean.tex`, lines 1778–1836 (Definition 3.8) and lines 1918–1930 (Lemma 3.9).
- **Source statement**: Both the construction of `\ccZ_F^k(e,e';f)` and the monochromaticity clause of Lemma 3.9 are stated for every integer `k >= 1`.
- **Note**: At `k = 1`, the cycle has length `3` (`{F₀, F₁, F₂}`), and `F₁` maps `(e, e')` to `(e', x₂y₂)` while `F₂` maps `(e, e')` to `(f, x₂y₂)`. Whenever `min e' = max f` and the vertices `min e` and `max e` have disagreeing adjacencies to `min e'` inside `F₀`, `F₁` and `F₂` impose contradictory adjacency requirements between `max f` and `x₂` in the induced host graph `Z`.
- **Counterexample (`sepP4`)**: Take the monotone 4-vertex path `sepP4` on `Fin 4` with edges `01, 12, 23`, matching pair `e = 01`, `e' = 23`, and target edge `f = 12`. Then `F₁` forces `¬ Z.Adj (F₀ 2) x₂` (since `¬ sepP4.Adj 0 2`) whereas `F₂` forces `Z.Adj (F₀ 2) x₂` (since `sepP4.Adj 1 2`), yielding a contradiction (`separated_k_eq_one_impossible` in `SmallKCounterexamples.lean`).
- **Formalization**: Require `k >= 2` (so the `S`-cycle length is `l = k + 2 >= 4` with vertex-disjoint consecutive skeleton edges), formalized in `separatedBranch_isSCycle` and `separatedSystem_forcing` in `PatternsMatching.lean`.

### 2. Overtop matching construction (Definition 3.8 variant, Lemma 3.10, `k = 1`)

- **Source location**: `canonical-clean.tex`, lines 1973–2005 (overtop modification of Definition 3.8) and lines 2008–2020 (Lemma 3.10).
- **Source statement**: Stated for all integers `k >= 1`.
- **Note**: At `k = 1`, `F₁` places `(e, e')` on `(e', x₂y₂)` while `F₂` places `(e, e')` on `(f, x₂y₂)`, which imposes contradictory adjacency conditions between `x₂` and `min e'` in `Z`.
- **Counterexample (`overtopFin5`)**: Take `overtopFin5` on `Fin 5` with edges `01, 12, 23, 14`, overtop matching `e = 23`, `e' = 14`, and `f = 01`. Here `F₁` forces `Z.Adj x₂ (F₀ 1)` (from `overtopFin5.Adj 1 2`) while `F₂` forces `¬ Z.Adj x₂ (F₀ 1)` (from `¬ overtopFin5.Adj 1 3`), yielding a contradiction (`overtop_k_eq_one_impossible` in `SmallKCounterexamples.lean`).
- **Formalization**: Require `k >= 2` (`overtopBranch_isSCycle`, `overtopSystem_forcing` in `PatternsMatching.lean`).

### 3. Crossing matching construction (Definition 3.11, Lemma 3.12, `k = 1`)

- **Source location**: `canonical-clean.tex`, lines 2027–2099 (Definition 3.11) and lines 2191–2203 (Lemma 3.12).
- **Source statement**: Defined for `k >= 1`, placing `x₁ < x₂ < y₁ <= max V(F₀) < x₃ < ... < y_{k+1}` and `min f < x_{k+2} < max f`, `x_{k+1} < y_{k+2} < y_{k+1}`.
- **Note**: When `k = 1`, `x_{k+2} = x₃` and `x_{k+1} = x₂`, so the last copy `F₂ = F_{k+1}` maps `(e, e')` to `(e₃, e₂) = (x₃y₃, x₂y₂)`. Thus `F₂` requires `min e = F₂(min e) = x₃ < x₂ = F₂(min e')`, directly contradicting `x₂ < y₁ <= max V(F₀)` and `min f < x₃` whenever `y₁ <= min f`.
- **Counterexample (`crossingFin5`)**: Take `crossingFin5` on `Fin 5` with edges `02, 13, 34`, crossing matching `e = 02`, `e' = 13`, and `f = 34`. Then `x₂ < F₀ 3 = min f < x₃`, contradicting `x₃ < x₂` from `F₂` (`crossing_k_eq_one_impossible` in `SmallKCounterexamples.lean`).
- **Formalization**: Require `k >= 2` (`crossingBranch_isSCycle`, `crossingSystem_forcing` in `PatternsCrossing.lean`).

### 4. Monotone `2`-path `ptwo` construction (Definition 3.13, Lemma 3.14, `k = 1, 2, 3`)

- **Source location**: `canonical-clean.tex`, lines 2241–2291 (Definition 3.13) and lines 2381–2393 (Lemma 3.14).
- **Source statement**: Stated for all integers `k >= 1`, forming `\ccY_F^k(e,e';f) = {F₀, ..., F_{k+2}}` with `e_i = x_i x_{i+1}` (`2 <= i <= k+1`), `e_0 = f`, `e_1 = e'`, and `e_{k+2}` joining `max f` with `x_{k+1}`.
- **Discrepancies at `k = 1`, `k = 2`, and `k = 3`**:
  1. **`k = 1`**: The formula sets `x_{k+1} = x₂`, which already lies in `F₀` as `max e'`. Whenever `max f = max e'`, the added edge `e₃` joins `max f` to `x₂ = max f`, producing a self-loop outside `E(Z)` (`ptwo_k_eq_one_self_loop` on `K₃` in `SmallKCounterexamples.lean`).
  2. **`k = 2`**: Copy `F₂` uses `(e₂, e₃)` for `(e, e')` while `F₃ = F_{k+1}` uses `(e₄, e₃) = ((max f) x₃, x₃ x₄)` for `(e, e')`. Whenever `max f = x₂ = max e'`, `e₂ = x₂ x₃ = e₄` so `(F₂, e, e')` and `(F₃, e, e')` share the exact same three-vertex path `x₂ - x₃ - x₄`. On `K₃`, `F₂` and `F₃` coincide (`ptwo_k_eq_two_k3_collapse`); on the 4-vertex path `ptwoP4` (`03, 12, 23` with `e = 12`, `e' = 23`, `f = 03`), `F₂` and `F₃` intersect in the non-edge `{F₀ 3, x₃, x₄}` of size `3`, violating `HasCleanIntersection` (`ptwo_k_eq_two_ptwoP4_not_clean`).
  3. **`k = 3`**: On `ptwoP4` (`03, 12, 23`, `e = 12`, `e' = 23`, `f = 03`), `F₂` maps `(1, 2, 3)` to `(F₀ 3, x₃, x₄)` and therefore forces `¬ Z.Adj (F₀ 3) x₄` (since `¬ ptwoP4.Adj 1 3`), whereas `F₄ = F_{k+1}` maps `e = 12` to `e₅ = (F₀ 3) x₄` and therefore forces `Z.Adj (F₀ 3) x₄` (`ptwo_k_eq_three_impossible` in `SmallKCounterexamples.lean`).
- **Formalization**: Require `k >= 4` for the `ptwo` construction and forcing lemma (`ptwoSystem_isIndCopyIn`, `ptwoSystem_forcing` in `PatternsPathTwo.lean`), while conformity uses `k >= max {9, min {2 og(F) + 1, 4n + 3}, 2n + 5}` as stated (`ptwoSystem_isConform`).

### 5. Alternating two-cherry construction (Definition 3.17, Lemma 3.18, `k = 1`)

- **Source location**: `canonical-clean.tex`, lines 2598–2657 (Definition 3.17) and lines 2760–2773 (Lemma 3.18).
- **Source statement**: Stated for all integers `k >= 1`, picking `y₁ ∈ {x₁, x₂} \ f`, adding `y₂, ..., y_{2k-1}`, and connecting `min f` to `y_{2k-1}` via `\tilde e_{2k}`.
- **Note**: At `k = 1`, `2k - 1 = 1` so no new vertices are added (`y_{2k-1} = y₁`), `F₁` maps `(e₁', e₀')` to `(y₁ x₀, y₁ (min f))` (while `F₂` maps `(e₁, e₀)` to `((min f) y₁, f)`), and `\tilde e₂ = (min f) y₁` connects two existing vertices of `F₀` that need not be adjacent in `F₀`.
- **Counterexample (`c4Graph`)**: Take the 4-cycle `c4Graph` on `Fin 4` with edges `01, 02, 13, 23`, left cherry `e₀ = 01`, `e₁ = 02` (`x₀ = 0, x₁ = 1, x₂ = 2`), right cherry `e₀' = 23`, `e₁' = 13`, and suitable target `f = 13`. Then `y₁ ∈ {1, 2} \ f` forces `y₁ = 2`, so the required edge `\tilde e₂ = s(F₀ 1, F₀ 2)` of `F₁` forces `Z.Adj (F₀ 1) (F₀ 2)`, contradicting `¬ c4Graph.Adj 1 2` (`two_mono_cherries_k_eq_one_impossible` in `SmallKCounterexamples.lean`).
- **Formalization**: Require `k >= 2` (`twoMonoCherriesBranch_isSCycle`, `twoMonoCherriesSystem_forcing` in `PatternsTwoMonoCherries.lean`).

## Source & Attribution

- **Title**: *Canonical Ramsey theorem for graphs with clean intersections*
- **Author(s)**: Matías Azócar Carvajal, Ayush Basu, Christian Reiher, Vojtěch Rödl, Giovanne Santos, Mathias Schacht
- **Copyright**: Copyright © 2026 Matías Azócar Carvajal, Ayush Basu, Christian Reiher, Vojtěch Rödl, Giovanne Santos, Mathias Schacht (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.16955 (`arXiv:2606.16955v1`, submitted 2026-06-15, updated 2026-06-16); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All definitions, intermediate lemmas, constructions, and theorems in Sections 1–7 of `arXiv:2606.16955` (`canonical-clean.tex`) are formalized with zero `sorry` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), reusing canonical ordered-graph, odd-girth, and structural-Ramsey infrastructure (`SimpleGraph.OrderedCopy`, `SimpleGraph.oddGirth` / `SimpleGraph.eoddGirth`, `FirstOrder.Language.nesetrilRodl_relational`) and `Mathlib` simple graphs, Hales–Jewett, and finite combinatorics:

- **Main results (Sections 1–2 & 7)**: `exists_clean_canRamsey` (Theorem 1.1), `exists_conform_canRamsey` (Theorem 2.4), `exists_conform_hom_canonical` (Proposition 2.5), the bipartite `P₄` sharpness bound `bipartite_not_canRamsey_path4` (Section 1.2), and the Section 7.2 remarks `ordEdgeRamseyArrow_implies_canRamsey_of_card_edgeSet_le_two` (`|E(F)| ≤ 2`) and `exists_noncanonical_coloring_of_three_le_edges` (`|E(F)| ≥ 3`), together with the joint non-vacuity check `joint_nonvacuity_witness` on `K₃`.
- **Section 3.3 lower bounds (`## Formalization Notes`)**: Five Section 3.3 pattern-forcing constructions (`separated`, `overtop`, `crossing`, `ptwo`, `two-mono-cherries`) state `k ≥ 1` in the source text despite failing for small `k`; `Papers/arxiv_2606_16955/SmallKCounterexamples.lean` proves counterexamples on genuine ordered simple graphs (`sepP4`, `overtopFin5`, `crossingFin5`, `K₃`, `ptwoP4`, `c4Graph`), and the forcing lemmas are proved with sharp amended bounds (`2 ≤ k` for `separated`, `overtop`, `crossing`, `two-mono-cherries`; `4 ≤ k` for `ptwo`). Because `exists_conform_hom_canonical` sets `k = max 9 (max (4 * n + 3) (2 * n + 5)) ≥ 9`, the main theorems hold unconditionally as stated.
- **Section 7 remarks**: Section 7.1 discusses open generalizations (exact girth preservation, hypergraphs, Prömel–Voigt classes) as heuristic conjectures rather than theorems. In Section 7.2, the paper's unproved question `OrdEdgeRamseyArrow` vs `CanRamsey` and the formalized `|E(F)| ≤ 2` / `|E(F)| ≥ 3` statements are included; the paper's negative answer for `F`-systems cites Proposition 9.1 of the unpublished "to appear" monograph `[RR-girth]` (Reiher–Rödl, *The girth Ramsey theorem*), which is outside the published dependency scope and not axiomatized.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2606_16955.lean` | Root export module for `Papers.arxiv_2606_16955` |
| `Papers/arxiv_2606_16955/Defs.lean` | `OrderedIndCopy`, canonical/non-strict colorings, `HasCleanIntersection`, `IsNInduced`, `IsConform`, `CanRamsey`, `main_implies_simple` |
| `Papers/arxiv_2606_16955/OrderedRamsey.lean` | Ordered graph Ramsey theorem (`OrdGraphRamseyArrow`, `exists_ordered_graph_ramsey` / Theorem 5.8) |
| `Papers/arxiv_2606_16955/HalesJewett.lean` | `PartiteGraph`, `PartiteConglomerate`, `PartiteMonoArrow`, Hales–Jewett power `HJVertex` (Claim 4.3, Proposition 4.4) |
| `Papers/arxiv_2606_16955/SubgraphHelpers.lean` | `copySubgraph`, `IsIndCopyIn`, `copySet`, `subgraphEdistSet`, walk excursion extraction |
| `Papers/arxiv_2606_16955/ExtensionsBasic.lean` | Union of conform systems over a shared copy (`isConform_union` / Lemma 3.1, `isConform_biSup`) |
| `Papers/arxiv_2606_16955/ExtensionsSimple.lean` | Simple extensions intersecting in `≤ 1` vertex or an edge (`isConform_simple_ext` / Fact 3.2) |
| `Papers/arxiv_2606_16955/ExtensionsDistanceHelpers.lean` | Walk-splitting, dart-pulling, and clique-bound helpers for Section 3.1 extensions |
| `Papers/arxiv_2606_16955/ExtensionsDisjoint.lean` | Vertex+edge (`isConform_extend_ve` / Lemma 3.3) and two-edge (`isConform_extend_2m` / Lemma 3.4) extensions |
| `Papers/arxiv_2606_16955/ExtensionsPathTwoHelpers.lean` | Parity-labeling odd-cycle helpers for `P₂`-attached extensions |
| `Papers/arxiv_2606_16955/ExtensionsPathTwo.lean` | `P₂`-attached extension theorem (`isConform_extend_P2` / Lemma 3.5) |
| `Papers/arxiv_2606_16955/PicturesBasic.lean` | Finite universe transport, `FSystem`, `WeakConglomerate`, `Picture`, `constituentSys`, `pictureZero` |
| `Papers/arxiv_2606_16955/PicturesAmalg.lean` | Picture amalgamation `Picture.amalg`, clean partite helpers (Lemma 5.4, Claim 5.5, Lemma 5.9), clique-number and color step |
| `Papers/arxiv_2606_16955/CleanPartite.lean` | Finite picture iteration engine, Clean Partite Lemma (Proposition 5.6), and warm-up (Proposition 5.2) |
| `Papers/arxiv_2606_16955/Scycle.lean` | `S`-cycles of copies (`IsSCycle`), `n`-conformity (Lemma 3.7), and lexicographic order extension `ExtVert` |
| `Papers/arxiv_2606_16955/PatternsMatchingHelpers.lean` | Shared `S`-cycle skeleton construction, cyclic propagation, and branch amalgamation helpers |
| `Papers/arxiv_2606_16955/PatternsBranchUnion.lean` | Six two-edge ordered patterns (`distinct_edges_pattern_cases`), `OrderedEdge`, `branchUnionGraph`, `scycleBranchGraph` |
| `Papers/arxiv_2606_16955/PatternsMatching.lean` | `separated` and `overtop` matching gadgets and forcing/conformity lemmas (Lemma 3.9, Lemma 3.10) |
| `Papers/arxiv_2606_16955/PatternsCrossing.lean` | `crossing` matching gadget and forcing/conformity lemmas (Lemma 3.12) |
| `Papers/arxiv_2606_16955/PatternsPathTwo.lean` | `ptwo` gadget `Y_F^k` and forcing/conformity lemmas (Definition 3.13, Lemma 3.14) |
| `Papers/arxiv_2606_16955/PatternsCherries.lean` | Left-cherry gadget `S_F^k` and forcing/conformity lemmas (Definition 3.15, Lemma 3.16) |
| `Papers/arxiv_2606_16955/PatternsRightCherries.lean` | Order-dual right-cherry gadget and forcing/conformity lemmas (Lemma 3.16 dual) |
| `Papers/arxiv_2606_16955/PatternsTwoMonoCherries.lean` | Alternating two-cherry `S`-cycle gadget (Definition 3.17, Lemma 3.18) |
| `Papers/arxiv_2606_16955/SmallKCounterexamples.lean` | Genuine-carrier counterexamples for small `k` in Section 3.3 (`sepP4`, `overtopFin5`, `crossingFin5`, `K₃`, `ptwoP4`, `c4Graph`) |
| `Papers/arxiv_2606_16955/ConformConglomerate.lean` | `n`-inducedness & odd-girth transfer across amalgamation (Lemma 6.1, Corollary 6.3, Proposition 6.4, Proposition 2.6) |
| `Papers/arxiv_2606_16955/MainTheorems.lean` | `exists_conform_hom_canonical`, `exists_conform_canRamsey`, `exists_clean_canRamsey`, Section 1.2 & 7.2 remarks, non-vacuity check |

## Main Declarations

| Source statement | Lean declaration | Module |
|:--- |:--- |:--- |
| Theorem 1.1 | `exists_clean_canRamsey` | `MainTheorems.lean` |
| Theorem 2.4 | `exists_conform_canRamsey` | `MainTheorems.lean` |
| Proposition 2.5 | `exists_conform_hom_canonical` | `MainTheorems.lean` |
| Proposition 2.6 | `exists_conform_ordered_conglomerate` | `ConformConglomerate.lean` |
| Proposition 6.4 | `exists_ups_conglomerate` | `ConformConglomerate.lean` |
| Proposition 5.6 | `exists_clean_partite_conglomerate` | `CleanPartite.lean` |
| Proposition 5.2 | `exists_clean_ordered_conglomerate_warmup` | `CleanPartite.lean` |
| Theorem 5.8 | `exists_ordered_graph_ramsey` | `OrderedRamsey.lean` |
| Proposition 4.4 | `exists_hj_conglomerate` | `HalesJewett.lean` |
| Lemma 3.7 | `isConform_of_isSCycle` | `Scycle.lean` |
| Lemma 3.1 | `isConform_union` | `ExtensionsBasic.lean` |
| Fact 3.2 | `isConform_simple_ext` | `ExtensionsSimple.lean` |
| Lemma 3.3, Lemma 3.4 | `isConform_extend_ve`, `isConform_extend_2m` | `ExtensionsDisjoint.lean` |
| Lemma 3.5 | `isConform_extend_P2` | `ExtensionsPathTwo.lean` |
| Sec. 1.2 (`P₄` bipartite) | `bipartite_not_canRamsey_path4` | `MainTheorems.lean` |
| Sec. 7.2 (`≤ 2` / `≥ 3` edges) | `ordEdgeRamseyArrow_implies_canRamsey_of_card_edgeSet_le_two`, `exists_noncanonical_coloring_of_three_le_edges` | `MainTheorems.lean` |
