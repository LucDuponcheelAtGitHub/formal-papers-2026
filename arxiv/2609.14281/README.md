# Formalization of `arXiv:2609.14281`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Tuza's Ryser-conjecture claim for four-partite hypergraphs with matching number two*
- **Author(s)**: Patrick White
- **Copyright**: Copyright © 2026 Patrick White (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.14281 (`arXiv:2609.14281v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Mathematical Overview

This Lean 4 development formalizes Patrick White's proof of the $(r, \nu) = (4, 2)$ case of Ryser's conjecture (`arXiv:2609.14281`, compiled source `ryser42.tex`):

> Every $4$-partite $4$-uniform hypergraph $H$ with $\nu(H) = 2$ satisfies $\tau(H) \le 6$.

All modules in `Papers.arxiv_2609_14281` and the supporting library modules in
`PaperLib.Combinatorics.Hypergraph` (`IntersectingFourPartite`, `IntersectingRyser`,
`FivePartiteProjection`, `FivePartiteStars`, `IntersectingFivePartite`, and `ProjPlaneFour`) are
verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero
custom axioms and zero `sorry`s.

### Scope & Clarifications
- **Main theorem (`thm:main`)**: Proved unconditionally under standard Lean axioms first for finite hypergraphs (`ryser_four_of_matchingNum_le_two_finite`, `ryser_four_two_finite`) following Steps 1–5 of Section 3 (`ryser42.tex:119-171`), and then lifted via a finite-subhypergraph hitting-set compactness argument (`vertexCoverNum_le_of_forall_finset_subhypergraph`) to arbitrary ground types `V : Type*` (`ryser_four_of_matchingNum_le_two`, `ryser_four_two`) as well as in the repository's `RyserConjectureFor 4` form on `Fin n` (`ryserConjectureFor_four_of_matchingNum_le_two`).
- **Low-rank and intersecting theorems (`r ≤ 5`)**: Proved unconditionally under standard Lean axioms in `PaperLib.Combinatorics.Hypergraph`: `r = 2, 3` (`IntersectingRyser`), Gyárfás's `r = 4` theorem (`IntersectingFourPartite`, `IsPartite.vertexCoverNum_le_three_of_intersecting`), and Tuza's `r = 5` intersecting theorem (`IntersectingFivePartite`, `IsPartite.vertexCoverNum_le_four_of_intersecting` and `intersectingRyserConjectureFor_five`), with sharpness witnessed by `truncatedProjPlaneThree` (`τ = 3`) and `truncatedProjPlaneFour` (`τ = 4`).
- **Section 4 remarks**:
  - Remarks 4.1–4.2: Both the `6`-edge Mansour–Song–Yuster extremal (`msySix`) and Henderson's `9`-edge truncated projective plane `PG(2, 3)` (`truncatedProjPlaneThree`) and their disjoint double copies (`msySixDouble`, `truncatedProjPlaneThreeDouble`) are constructed and verified to satisfy `ν = 2`, `τ = 6`, and `ν(B_∅) = 6` in every `2 | 2` split. A minor discrepancy in Remark 4.2 concerning projected edge counts (`6` and `9` rather than `8`) is logged with Lean proofs in [Formalization Notes](#formalization-notes).
  - Remark 4.4 (general `(r, 2)` and `(5, 2)`): Proved as the disjointness-neighborhood reduction `disjointNeighborhood_bound_of_matchingNum_le_two` and `vertexCoverNum_le_two_mul_sub_one_of_intersecting_bound` for `r ≥ 2`, taking the canonical open-conjecture predicate `Hypergraph.IntersectingRyserConjectureFor r` (`IntersectingRyser`) as an explicit `Prop` hypothesis binder (open for `r ≥ 6`; no conjecture axioms are assumed). Instantiating with Gyárfás's (`r = 4`) and Tuza's (`r = 5`) intersecting theorems yields the unconditional bounds `vertexCoverNum_le_seven_of_isPartite_four_matchingNum_le_two` (`τ ≤ 7` at `r = 4`) and `vertexCoverNum_le_nine_of_isPartite_five_matchingNum_le_two` (`τ ≤ 9` at `r = 5`), with joint non-vacuity verified in `remarkFourFour_five_two_nonvacuous` via `disjointDoubleCopy truncatedProjPlaneFour` (`IsPartite 5`, `ν = 2`, `τ = 8 ≤ 9`).
- **Section 5 ("Methods")**: Narrative commentary on how the proof was discovered via LLM/MILP runs is non-mathematical background and is omitted, as are external bibliographic remarks in Remark 4.3.

## Module Architecture

| Module | Contents | Source Correspondence |
| :--- | :--- | :--- |
| [`PaperLib.Combinatorics.Hypergraph.IntersectingFourPartite`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Hypergraph/IntersectingFourPartite.lean) | Explicit `r`-partition API (`Hypergraph.IsPartiteWith`), `twoPartProj`, König's theorem on projections, Gyárfás's `r = 4` intersecting theorem (`τ ≤ 3`), and `truncatedProjPlaneThree` | Cited prerequisite (Gyárfás / Tuza `r = 4`) |
| [`PaperLib.Combinatorics.Hypergraph.IntersectingRyser`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Hypergraph/IntersectingRyser.lean) | Canonical `Hypergraph.IntersectingRyserConjectureFor` and `IntersectingRyserConjecture` predicates, `r = 1` refutation, and `r = 2, 3, 4` intersecting bounds | Open conjecture (`r ≥ 6`) & low-rank prerequisites |
| [`PaperLib.Combinatorics.Hypergraph.FivePartiteProjection`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Hypergraph/FivePartiteProjection.lean) | Projection-matching and fiber-cardinality machinery for `5`-partite intersecting hypergraphs (`fiveTupleFiber`, `exists_image_card_le_two_of_pairwise`) | Prerequisite for Tuza `r = 5` |
| [`PaperLib.Combinatorics.Hypergraph.FivePartiteStars`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Hypergraph/FivePartiteStars.lean) | Constant-coordinate (`5-0` star) and `4-1` split cover bounds (`τ ≤ 4`) for `5`-partite intersecting hypergraphs | Prerequisite for Tuza `r = 5` |
| [`PaperLib.Combinatorics.Hypergraph.IntersectingFivePartite`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Hypergraph/IntersectingFivePartite.lean) | `3-2` split analysis and full unconditional proof of Tuza's `r = 5` intersecting theorem (`IsPartite.vertexCoverNum_le_four_of_intersecting`, `intersectingRyserConjectureFor_five`) | Cited prerequisite (Tuza / DKMS `r = 5`) |
| [`PaperLib.Combinatorics.Hypergraph.ProjPlaneFour`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Hypergraph/ProjPlaneFour.lean) | Truncated projective plane `PG(2, 4)` minus a point (`truncatedProjPlaneFour`, `16` edges on `20` vertices, `ν = 1`, `τ = 4`) | Sharpness witness for `r = 5` |
| [`Papers.arxiv_2609_14281.Basic`](Papers/arxiv_2609_14281/Basic.lean) | `disjointNeighborhood` (`D(e)`), `edgeBase` (`b(h)`), `edgeLabel` (`ℓ(h)`), `restrictedProjGraph` (`B_S`), bipartite min-max identity, and finite-subhypergraph cover compactness lift | Section 2 setup & `lem:minmax` (`ryser42.tex:63-78`) |
| [`Papers.arxiv_2609_14281.ProjectionLemma`](Papers/arxiv_2609_14281/ProjectionLemma.lean) | `bipartite_pairwise_inter_star`, `projectionLemma_of_four_edges`, `projectionLemma`, `projectionCorollary` | `lem:proj` & `cor:proj` (`ryser42.tex:80-113`) |
| [`Papers.arxiv_2609_14281.MainTheorem`](Papers/arxiv_2609_14281/MainTheorem.lean) | Steps 1–5 (`disjointNeighborhood_vertexCoverNum_eq_three`, `exists_seven_edges_disjoint_bases`, `forall_edge_meets_two_labels`, label cover `T`, Cases 1–3), `ryser_four_two`, `ryserConjectureFor_four_of_matchingNum_le_two` | `thm:main` & Section 3 (`ryser42.tex:53-55,116-171`) |
| [`Papers.arxiv_2609_14281.RemarksAndObstructions`](Papers/arxiv_2609_14281/RemarksAndObstructions.lean) | `msySix`, `disjointDoubleCopy`, `msySixDouble`, `truncatedProjPlaneThreeDouble`, `mainTheorem_tight_and_nonvacuous`, projection edge counts, Remark 4.4 `(r, 2)` reductions (`r ≥ 2`), unconditional `(5, 2)` bound `τ ≤ 9`, and `remarkFourFour_five_two_nonvacuous` | Section 4 Remarks 4.1, 4.2, 4.4 (`ryser42.tex:174-191`) |
| [`Papers.arxiv_2609_14281`](Papers/arxiv_2609_14281/) | Root export umbrella | — |

## Key Formalized Statements

- `Papers.arxiv_2609_14281.bipartiteMinMax_identity` (`lem:minmax`):
  `H.vertexCoverNum = ⨅ S : {S : Set V // S ⊆ P 2 ∪ P 3}, S.1.encard + (restrictedProjGraph H P S.1).matchingNum`.
- `Papers.arxiv_2609_14281.projectionLemma` (`lem:proj`):
  for an intersecting `4`-partite hypergraph `F` with `4 ≤ (F.twoPartProj P 0 1).matchingNum`, `F.vertexCoverNum ≤ 2`.
- `Papers.arxiv_2609_14281.projectionCorollary` (`cor:proj`):
  for an intersecting `4`-partite hypergraph `F` with `3 ≤ F.vertexCoverNum` and `i ≠ j`, `(F.twoPartProj P i j).matchingNum ≤ 3`.
- `Papers.arxiv_2609_14281.ryser_four_two` (`thm:main`):
  for any `H : Hypergraph V` with `H.IsPartite 4` and `H.matchingNum = 2`, `H.vertexCoverNum ≤ 6`.
- `Papers.arxiv_2609_14281.ryserConjectureFor_four_of_matchingNum_le_two`:
  for any `H : Hypergraph (Fin n)` with `H.IsPartite 4` and `H.matchingNum ≤ 2`, `H.vertexCoverNum ≤ 3 * H.matchingNum`.
- `Papers.arxiv_2609_14281.mainTheorem_tight_and_nonvacuous`:
  joint non-vacuity and sharpness witness (`msySixDouble`), satisfying `IsPartite 4`, `matchingNum = 2`, `vertexCoverNum = 6`, and `(twoPartProj P i j).matchingNum = 6` for all `i ≠ j`.
- `Papers.arxiv_2609_14281.vertexCoverNum_le_two_mul_sub_one_of_intersecting_bound` (Remark 4.4):
  for any `r ≥ 2` assuming `Hypergraph.IntersectingRyserConjectureFor r`, every `r`-partite hypergraph `H` with `H.matchingNum ≤ 2` satisfies `H.vertexCoverNum ≤ 2 * r - 1`.
- `Papers.arxiv_2609_14281.vertexCoverNum_le_nine_of_isPartite_five_matchingNum_le_two` & `remarkFourFour_five_two_nonvacuous` (Remark 4.4):
  unconditional `τ ≤ 9` bound for `5`-partite hypergraphs with `ν ≤ 2`, jointly witnessed by `disjointDoubleCopy truncatedProjPlaneFour` (`IsPartite 5`, `ν = 2`, `τ = 8 ≤ 9`).

## Formalization Notes

Source evaluated: Patrick White, *"Tuza's Ryser-conjecture claim for four-partite hypergraphs with matching number two"*, `arXiv:2609.14281` (`ryser42.tex`, dated 2026-09-13).

### Statement Discrepancies

### 1. Projection edge counts of the Remark 4.1 extremals in Remark 4.2 (`ryser42.tex:182`)

- **Compiled source statement** (`ryser42.tex`, Section 4, Remark 4.2, line 182):
  > *"The double copies above have projected matching number $3+3=6$ in every $2|2$ split: each intersecting extremal projects to $K_{3,3}$ minus an edge (matching number~$3$), and the two copies use disjoint vertex sets."*
- **Nature of the discrepancy**: The matching-number assertion is accurate: both the `6`-edge Mansour–Song–Yuster extremal (`msySix`) and Henderson's `9`-edge truncated projective plane $\mathrm{PG}(2,3)$ minus a point (`truncatedProjPlaneThree`) have projected matching number `3` in every `2 | 2` split (`twoPartProj_matchingNum_msySix`, `twoPartProj_matchingNum_truncatedProjPlaneThree`), and their disjoint double copies therefore have projected matching number `6` in every `2 | 2` split (`msySixDouble_twoPartProj_matchingNum`, `truncatedProjPlaneThreeDouble_twoPartProj_matchingNum`). However, neither of the two intersecting extremals named in Remark 4.1 (`ryser42.tex:178`) projects to $K_{3,3}$ minus a single edge (`8` edges):
  - `msySix` has `6` edges total (`edgeSet_ncard_msySix : E(msySix).ncard = 6`) and projects in every `2 | 2` split to a `6`-edge subgraph of $K_{3,3}$, not `8` edges.
  - `truncatedProjPlaneThree` has `9` edges total (`edgeSet_ncard_truncatedProjPlaneThree : E(truncatedProjPlaneThree).ncard = 9`) and projects in every `2 | 2` split onto the complete bipartite graph $K_{3,3}$ itself (`9` edges), not `8` edges. (By contrast, deleting a single hyperedge from `truncatedProjPlaneThree`—yielding the `8`-edge subfamilies mentioned in Section 5, `ryser42.tex:199,201`—does project to $K_{3,3}$ minus an edge.)
- **Formalized counterexamples in Lean** (`Papers/arxiv_2609_14281/RemarksAndObstructions.lean`):
  - `Papers.arxiv_2609_14281.edgeSet_ncard_msySix`: proves `E(msySix).ncard = 6`.
  - `Papers.arxiv_2609_14281.twoPartProj_edgeSet_ncard_msySix`: proves for all `i ≠ j : Fin 4` that `E(msySix.twoPartProj msySixParts i j).ncard = 6` (`≠ 8`).
  - `Papers.arxiv_2609_14281.edgeSet_ncard_truncatedProjPlaneThree`: proves `E(truncatedProjPlaneThree).ncard = 9`.
  - `Papers.arxiv_2609_14281.twoPartProj_edgeSet_ncard_truncatedProjPlaneThree`: proves for all `i ≠ j : Fin 4` that `E(truncatedProjPlaneThree.twoPartProj truncatedProjPlaneThreeParts i j).ncard = 9` (`≠ 8`).
- **Resolution**: Formalized the exact edge counts (`6` for `msySix` and `9` for `truncatedProjPlaneThree`) together with the full matching-number and threshold-obstruction conclusions (`ν_proj = 3` for each copy and `ν_proj = 6` for both double copies across every `2 | 2` split).
