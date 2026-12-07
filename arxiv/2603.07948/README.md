# The Li-Chao Tree: Algorithm Specification and Analysis (`arXiv:2603.07948`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the definitions, algorithms, correctness proofs, and time/space
complexity analysis in Chao Li, *"The Li-Chao Tree: Algorithm Specification and Analysis"*
(`arXiv:2603.07948`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Source & Attribution

- **Title**: *The Li-Chao Tree: Algorithm Specification and Analysis*
- **Author(s)**: Chao Li
- **Copyright**: Copyright © 2026 Chao Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.07948 (`arXiv:2603.07948v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

This formalization covers **all** mathematical definitions, algorithms, correctness lemmas/theorems,
complexity propositions, and structural remarks in Section 1–3 of `arXiv:2603.07948`, as well as
the worked example in Figures 2–4 and the mathematical lower-hull property of the "All on Hull"
benchmark family in Section 4 (`main.tex:529`). The empirical CPU timing measurements in Tables 1–2
(`Section 4`) are hardware benchmarks rather than formal claims and are not formalized; the cited
background theorem of Rényi and Sulanke (`main.tex:528`) used to motivate the expected random hull
size is likewise empirical-setup context rather than a theorem proved in the paper.

All algorithms are implemented over Mathlib's `BinaryTree` (`Mathlib.Data.Tree.Basic`) storing
`Option (Line R)` over any strictly ordered commutative ring `R` (covering `ℤ`, `ℚ`, and `ℝ`),
with query values in `WithTop R` (`⊤` representing `+∞`) and time complexity tracked via
`Cslib.Algorithms.Lean.TimeM ℕ` (`Cslib.Algorithms.Lean.TimeM`). All asymptotic bounds are
established both as explicit non-asymptotic inequalities in `Nat.clog 2 C` (`⌈log₂ C⌉`) and as
formal `Asymptotics.IsBigO` statements over `Filter.atTop`.

## Modules

- [`Papers/arxiv_2603_07948.lean`](Papers/arxiv_2603_07948/) — Root export module.
- [`Papers/arxiv_2603_07948/Defs.lean`](Papers/arxiv_2603_07948/Defs.lean) — `Line`, `Line.toAffineMapEquiv`,
  `LineSegment`, `LiChaoTree` (`BinaryTree (Option (Line R))`), `mid`, `intervalSize`,
  `intervalDepth`, Algorithms 1–3 (`insert`/`insertM`, `query`/`queryM`,
  `segmentInsert`/`segmentInsertM`), `canonicalCount`, and `GridDomain` rescaling.
- [`Papers/arxiv_2603_07948/Correctness.lean`](Papers/arxiv_2603_07948/Correctness.lean) — Intersection formula,
  interval-halving core insight, Lemma 1 (`linear_domination`), Lemma 2 (`routing_domination_step`),
  Definition 1's midpoint-minimum invariant (`midpoint_min_invariant`), Theorem 1
  (`query_insert`, `query_insertList`, `query_insertList_min_spec`,
  `query_insertList_eq_finset_min'`), tie-breaking and duplicate invariance, maximum-query negation
  duality, `GridDomain` rescaling correctness, and Lemma 3 (`query_segmentInsert`,
  `query_segmentInsertList`, `query_segmentInsertList_min_spec`).
- [`Papers/arxiv_2603_07948/Complexity.lean`](Papers/arxiv_2603_07948/Complexity.lean) — Tree height bounds,
  Proposition 1 exact and `Asymptotics.IsBigO` time complexity (`O(log C)` for line insertion,
  query, and canonical-interval count; `O(log² C)` for segment insertion), Proposition 2 `O(N)`
  space complexity for full-line insertions, and the `O(N log C)` space bound for segment
  insertions.
- [`Papers/arxiv_2603_07948/ExamplesAndNotes.lean`](Papers/arxiv_2603_07948/ExamplesAndNotes.lean) — Worked example from
  Figures 2–4, proof of the Section 4 "All on Hull" parabola property, concrete `GridDomain` and
  segment witnesses, and compiling counterexamples for the formalization notes below.

## Source-to-Lean Map

All declarations below live in `namespace Papers.arxiv_2603_07948`.

| Paper item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| Introduction: max queries by negation (`L67`) | `Line.eval_neg`, `max_query_via_negation` |
| Section 2.3: line intersection formula (`L112`) | `line_intersection_formula` |
| Section 3.1: Core Insight (`L122-128`) | `line_eq_of_eval_eq_of_ne`, `exists_half_domination` |
| Definition 1 (`def:lict`, `L175-183`) | `LiChaoTree`, `emptyTree`, `MidpointMinInv`, `midpoint_min_invariant` |
| Remark: non-integer queries (`L189`) | `GridDomain`, `GridDomain.rescaleLine`, `grid_query_correct`, `grid_segment_query_correct` |
| Algorithm 1 (`alg:insert`, `L203-227`) | `insert`, `insertM`, `insertM_ret`, `insertList` |
| Remark: tie-breaking & duplicates (`L229`) | `insert_tie_keeps_resident`, `query_insert_duplicate` |
| Figures 2–4 worked example (`L231-357`) | `figure_example_query_five`, `figure_example_complexity_witness` |
| Algorithm 2 (`alg:query`, `L296-316`) | `query`, `queryM`, `queryM_ret` |
| Algorithm 3 (`alg:segment-insert`, `L363-379`) | `segmentInsert`, `segmentInsertM`, `segmentInsertM_ret`, `segmentInsertList`, `canonicalCount` |
| Definition: Coordinate Universe (`L387-393`) | `intervalSize`, `intervalDepth`, `GridDomain`, `GridDomain.universeSize_eq_coordRange_div_precision`, `height_insertList_le` |
| Lemma 1 (`lem:linear-dom`, `L399-408`) | `linear_domination`, `linear_domination_convex_comb` |
| Lemma 2 (`lem:routing-dom`, `L410-416`) | `routing_domination_left`, `routing_domination_right`, `routing_domination_step` |
| Theorem 1 (`thm:query-correct`, `L418-435`) | `query_insert`, `query_insertList`, `query_insertList_min_spec`, `query_insertList_eq_finset_min'` |
| Lemma 3 (`lem:segment-correct`, `L437-443`) | `query_segmentInsert`, `query_segmentInsertList`, `query_segmentInsertList_min_spec` |
| Proposition 1 (`prop:time-complexity`, `L447-462`) | `insertM_time_le`, `queryM_time_le`, `canonicalCount_le`, `segmentInsertM_time_le`, `insertM_time_isBigO_log`, `queryM_time_isBigO_log`, `canonicalCount_isBigO_log`, `segmentInsertM_time_isBigO_log_sq` |
| Proposition 2 (`prop:space-complexity`, `L464-470`) | `numNodes_insert_le`, `numNodes_insertList_le`, `numNodes_insertList_isBigO` |
| Remark: segment space complexity (`L471-472`) | `numNodes_segmentInsert_le`, `numNodes_segmentInsertList_le`, `numNodes_segmentInsertList_isBigO` |
| Section 4.1: "All on Hull" parabola family (`L529`) | `allOnHullLine`, `allOnHull_dual_parabola`, `allOnHull_strict_min_at`, `allOnHull_query_eq` |

## Formalization Notes

Three boundary-convention clarifications arose when translating the pseudocode of Algorithms 1–3 in
`arXiv:2603.07948` (`main.tex`) into terminating, exact Lean 4
definitions. In all three cases, adopting the standard disjoint integer interval split `[l, m]` /
`[m + 1, r]` (with leaf condition `l = r`, matching `main.tex:187,201`) and reducing precision-`ε`
queries to integer indices `[0, C - 1]` via `GridDomain.rescaleLine` (matching Remark
`main.tex:189`) restores every correctness and complexity theorem unconditionally.

1. **Integer division with right-child interval `[m, r]` (`main.tex:180,212,218,224,305,313,375,377`).**
   In the integer-coordinate setting (`main.tex:187,201`: `l, r ∈ ℤ`, `ε = 1`, leaf condition
   `r - l < 1 ↔ l = r`, midpoint `m = l + ⌊(r - l) / 2⌋`), writing the right child's interval as
   `[m, r]` rather than `[m + 1, r]` fails to shrink `[l, l + 1]`: here `r - l = 1` does not
   trigger `r - l < 1`, `m = l`, and `lef = midf` holds for every pair of lines, so Algorithm 1
   unconditionally recurses onto `[m, r] = [l, l + 1]`. This is verified in
   `Papers.arxiv_2603_07948.literal_int_right_child_stalls`. Using disjoint closed integer
   children `[l, m]` and `[m + 1, r]` yields strict termination, exact depth `⌈log₂ C⌉`, and
   exact correctness.

2. **Continuous real bisection stopping at `r - l < ε` (`main.tex:180,201,212-225,305-314,418-420`).**
   If Algorithms 1 and 2 are instead interpreted literally with exact real division
   `m = l + (r - l) / 2 ∈ ℝ` and leaf cutoff `r - l < ε` (`literalRealInsert`,
   `literalRealQuery`), termination holds for every `ε > 0`, but Theorem 1 (`thm:query-correct`)
   does not hold even at integer query points with `ε = 1`: at a leaf `[0, 0.5]` (`0.5 < 1`), the
   midpoint `m = 0.25` differs from the integer query point `x₀ = 0`, so dropping the loser at `m`
   can discard a steeper line that is strictly optimal at `x₀ = 0`. Theorem
   `Papers.arxiv_2603_07948.literal_real_bisection_query_counterexample` proves that inserting the
   six integer-coefficient lines `f₀(x) = 0, f₁(x) = x - 1, f₂(x) = 2x - 2, f₃(x) = 4x - 3,
   f₄(x) = 8x - 4, f₅(x) = 16x - 5` into `[0, 8]` with `ε = 1` yields query value `-4` at `x₀ = 0`
   instead of the true minimum `f₅(0) = -5`. Rescaling the precision-`ε` grid onto `[0, C - 1]`
   before building the discrete tree (`GridDomain`, `grid_query_correct`) ensures every leaf
   corresponds to a single grid coordinate `l = r = m`, eliminating this discrepancy.

3. **Missing base-case guard and shared midpoint in Algorithm 3 under real bisection (`main.tex:363-379`).**
   Under exact real bisection with `[l, m]` and `[m, r]`, Algorithm 3 (`alg:segment-insert`) omits
   a `r - l < ε` base case; for `[xl, xr] = [1, 3]` on `[0, 8]`, every interval `[1 - 2⁻ᵏ, 1]`
   (`k ∈ ℕ`) fails both the disjointness guard (`3 < l ∨ 1 < 1`) and the containment guard
   (`1 ≤ l ∧ 1 ≤ 3`), recursing indefinitely (`literal_real_segment_insert_nontermination_chain`).
   Additionally, because Algorithm 2 branches left on `x ≤ m`, a line stored at the right child
   `[4, 8]` of `[0, 8]` is not visited when querying the shared boundary point `x = 4`
   (`literal_real_segment_boundary_miss`). With disjoint integer children `[l, m]` and `[m + 1, r]`,
   every partial-overlap node satisfies `l < r`, Algorithm 3 always terminates cleanly, and
   `query_segmentInsertList` establishes Lemma 3 unconditionally.
