# Robust Bichromatic Classification in 3D Using Planes and Slices

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Grittin Nuntasombat, Nattawut Phetmak, and Jittat Fakcharoenphol,
*Robust Bichromatic Classification in 3D Using Planes and Slices* (`arXiv:2607.19754`), proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and
zero megatheorem axioms.

## Source & Attribution

- **Title**: *Robust Bichromatic Classification in 3D Using Planes and Slices*
- **Author(s)**: Grittin Nuntasombat, Nattawut Phetmak, Jittat Fakcharoenphol
- **Copyright**: © 2025 IEEE
- **Source**: https://arxiv.org/abs/2607.19754 (`arXiv:2607.19754v1`); DOI: https://doi.org/10.1109/ECTI-CON64996.2025.11100624
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

This formalization covers the compiled source `Papers/arxiv_2607_19754/main.tex` (lines
1–965, ending at `\end{document}`). All sound definitions, structural lemmas (Lemmas 3.2 and 3.5 as
stated, together with explicit counterexamples and sharp repairs for Lemmas 3.1, 3.3, and 3.4), and
all sound algorithmic theorems (Theorem 3.6 for wedges and diwedges in $O(n^6)$ time, Theorem 4.1
for halfplanes minimizing red or blue outliers in $O(n^3)$ time, Theorem 5.1 for slices minimizing
red outliers in $O(n^3 \log n)$ time, and Theorem 5.3 for slices minimizing total outliers in
$O(n^5)$ time) are formalized and proved unconditionally under standard Lean axioms, without any
general-position assumptions.

During formalization, we found that the vertex-sweep algorithm and $O(n^2)$-faces complexity
analysis in Section 5.2 (*Slice Classifier: Blue Outliers*, `main.tex:887-925`) do not hold in
general. We commit explicit `sorry`-free refutations under standard Lean axioms, omit the strictly
dependent Theorem 5.2 (`main.tex:922-924`), and supply a verified $O(n^5)$ replacement algorithm
`Papers.arxiv_2607_19754.slice_blue_repaired_O_n5`.

## Formalization Notes

The following discrepancies in compiled `Papers/arxiv_2607_19754/main.tex`
(`arXiv:2607.19754`) are documented with compiling `sorry`-free disproof theorems under standard
Lean axioms:

1. **Lemma 3.1 (`lem:3pointsforslice`, `main.tex:697-704`, `arXiv:2607.19754`)** — The stated
   characterization requires one bounding plane of an optimal slice to pass through at least one
   red point, and asserts that its two bullet conditions hold with exclusive-or ("one and only
   one"). When `B` is the 4-vertex standard 3D simplex and `R = {(1/4, 1/4, 1/4)}` lies strictly
   inside `conv(B)`, every feasible slice minimizing `k_R` (`k_B = 0`) contains the red point
   strictly in its interior, so no optimal slice has either bounding plane passing through a red
   point (`Papers.arxiv_2607_19754.not_lemma_3_1_literal`). Moreover, the two bullets are not
   mutually exclusive (`Papers.arxiv_2607_19754.not_lemma_3_1_exclusive_or`). The sharp repair
   `Papers.arxiv_2607_19754.lemma_3_1_repaired_canonical_slice` drops the forced red-point
   incidence and exclusive-or wording, proving for `|R ∪ B| ≥ 4` that an optimal slice can always
   be tightened into `IsCanonicalSlice` (a zero-thickness plane on `≥ 3` points, a non-collinear
   `(3, 1)` slice, or a linearly independent `(2, 2)` slice), which suffices for Theorem 5.3.
2. **Lemma 3.3 (`lem:general_algo`, `main.tex:725-728`, `arXiv:2607.19754`)** — The literal
   statement claims that both bounding planes of an optimal wedge or diwedge intersect at least one
   red point and at least one blue point. On the same simplex-plus-interior-red-point instance
   under `k_R` minimization (`k_B = 0`), no optimal wedge has either bounding plane passing through
   a red point (`Papers.arxiv_2607_19754.not_lemma_3_3_literal`). The sharp repairs
   `Papers.arxiv_2607_19754.lemma_3_3_repaired_wedge` and
   `Papers.arxiv_2607_19754.lemma_3_3_repaired_diwedge` establish that for `|R ∪ B| ≥ 3`, both
   bounding planes can be tightened to contain at least 3 points of `R ∪ B`, which suffices for
   both `O(n⁶)` algorithms in Theorem 3.6.
3. **Lemma 3.4 (`lem:red_cell`, `main.tex:740-743`, `arXiv:2607.19754`)** — The literal statement
   asserts that both dual endpoints of an optimal blue-outlier slice can be extended to lie on red
   dual planes. When `B` is the 3D simplex and `R = {(0, 0, -10)}`, the optimal slice achieves
   `k_B = 0` inside a vertically unbounded cell of `A(R*)`, whereas forcing both dual endpoints
   onto the single red dual plane collapses the slice to a plane that cannot contain all four
   non-coplanar blue points (`Papers.arxiv_2607_19754.not_lemma_3_4_literal`). The sharp repair
   `Papers.arxiv_2607_19754.lemma_3_4_repaired_red_cell` separates vertically bounded cells (where
   both endpoints extend onto red planes) from vertically unbounded cells (where a feasible
   halfplane achieves at least as small `k_B`).
4. **Section 5.2 (`sect:slice_blue`, `main.tex:887-925`, `arXiv:2607.19754`)** — Both the
   vertex-only `x*`-sweep algorithm and its `O(n²)` face-count complexity claim admit
   counterexamples in the formalization:
   - **Section 5.2 vertex-only `x*`-sweep algorithm (`main.tex:896-903`, `arXiv:2607.19754`)** —
     Negated by `Papers.arxiv_2607_19754.section5_2_vertex_sweep_insufficient`: on a concrete
     non-degenerate 6-point instance (`|R| = 2`, `|B| = 4`, `Disjoint R B`), a zero-outlier slice
     (`k_R = 0`, `k_B = 0`) exists at `x* = 0`, and every zero-outlier slice satisfies
     `|x*| ≤ 11 / 101`, while `A(R* ∪ B*)` has at least one 3-plane vertex and every 3-plane
     vertex `v` satisfies `31 / 101 ≤ |v 0|`. Thus no slice on any vertex sweep plane `x* = v 0`
     is optimal (optimal `(2, 2)` slices are pinned by 4-plane events between 3-plane vertices).
   - **Section 5.2 `O(n²)` active-face bound (`main.tex:920`, `arXiv:2607.19754`)** — Negated by
     `Papers.arxiv_2607_19754.section5_2_red_cells_cubic_lower_bound`: for every `m : ℕ`, a
     `3m`-point red set `R` yields at least `(m + 1)³` pairwise distinct open 3D cells in
     `A(R*)`.
   - **Section 5.2 `O(n²)`-faces × `O(n)`-blue-lines sweep update analysis (`main.tex:917-920`,
     `arXiv:2607.19754`)** — Negated by
     `Papers.arxiv_2607_19754.section5_2_blue_cell_incidences_cubic_lower_bound`: for every
     `m : ℕ`, disjoint `R` (`|R| = 3m`) and `B` (`|B| = m`) exhibit at least `m * (m + 1)²`
     pairwise distinct `(open red cell, blue plane)` interior incidences.

   Accordingly, the strictly dependent downstream result Theorem 5.2 (`main.tex:922-924`, which
   depends on Section 5.2, disproved by
   `Papers.arxiv_2607_19754.section5_2_vertex_sweep_insufficient`) is not formalized. As a
   verified replacement, `Papers.arxiv_2607_19754.slice_blue_repaired_O_n5` solves the exact
   blue-outlier slice minimization problem unconditionally in `O(n⁵)` Real-RAM ticks.

## Module Structure & Upstream Reuse

All declarations live under `namespace Papers.arxiv_2607_19754`, exported via
`Papers/arxiv_2607_19754.lean`:

- `Defs.lean`: 3D primal/dual geometry (`Point3 := EuclideanSpace ℝ (Fin 3)`), oriented planes,
  slices, wedges, diwedges, outlier counters, `OutlierMode`, `IsOptimalClassifier`, duality
  equivalences, `upperEnvelope`, `lowerEnvelope`, `InRedCell`, `OnRedPlane`, and Real-RAM
  step-counted combinators built directly on `Cslib.Algorithms.Lean.TimeM` and
  `Cslib.Algorithms.Lean.TimeM.mergeSort`.
- `PlaneTightening.lean`: sign-preserving plane tightening (`tighten_plane_three_points`,
  `tighten_plane_noncollinear`), Lemma 3.2 (`lemma_3_2_canonical_halfplane`), repaired Lemma 3.3
  (`lemma_3_3_repaired_wedge`, `lemma_3_3_repaired_diwedge`), and Lemma 3.5
  (`lemma_3_5_halfplane_upperEnvelope`, `lemma_3_5_slice_envelopes`, `lemma_3_5_wedge_envelopes`).
- `OptimalClassifiers.lean`: counterexamples (`not_lemma_3_1_literal`,
  `not_lemma_3_1_exclusive_or`, `not_lemma_3_3_literal`, `not_lemma_3_4_literal`), repaired Lemma
  3.4 (`lemma_3_4_repaired_red_cell`), and repaired Lemma 3.1
  (`lemma_3_1_repaired_canonical_slice`).
- `PencilBasis.lean`, `PencilSweep.lean`, `GeneralAlgorithm.lean`: rotational plane-pencil sweep
  and `O(n⁶)` general algorithms for wedges and diwedges (`theorem_3_6_wedge`,
  `theorem_3_6_diwedge`).
- `UpperEnvelopeGraph.lean`, `UpperEnvelopePlanar.lean`, `HalfplaneCandidates.lean`,
  `HalfplaneAlgorithm.lean`: Euler-bound upper-envelope edge complexity `≤ 3 |B|`
  (`card_upperEnvelopeGraph_edges_le`), 2D polyhedron dichotomy, and `O(n³)` halfplane algorithms
  (`theorem_4_1_halfplane_red`, `theorem_4_1_halfplane_blue`).
- `IntervalSweep1D.lean`, `ConvexChain2D.lean`, `Poly2DChain.lean`, `SliceRedAlgorithm.lean`:
  1D interval coalescing/sweep, 2D convex upper/lower envelopes, 2D polygon-chain intersection, and
  the `O(n³ log n)` red-outlier slice algorithm (`theorem_5_1_slice_red`).
- `SliceBothAlgorithm.lean`: `O(n⁵)` general slice algorithm (`theorem_5_3_slice_both`,
  `slice_blue_repaired_O_n5`).
- `Section5_2Refutations.lean`: three public Section 5.2 refutations and unconditional
  non-degenerate joint-hypothesis non-vacuity witnesses (`nonvacuity_headline_theorems`).

Upstream libraries reused: Mathlib (`EuclideanSpace ℝ (Fin 3)`, `Finset`, `SimpleGraph`,
`Nat.clog`, `Lex`, `Convex`, `interior`) and Cslib (`Cslib.Algorithms.Lean.TimeM`,
`TimeM.mergeSort` and its correctness/sorting/time theorems).

## Fidelity Table

| Source label (file:line) | Lean declaration(s) | Hypotheses: source vs Lean | Conclusion: source vs Lean | Definitions used | Fidelity rules checked | Verdict |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| Section 1 Problem setup (`main.tex:135-153`) | `Point3`, `Plane3`, `SliceClassifier`, `WedgeClassifier`, `DiwedgeClassifier`, `redOutliers`, `blueOutliers`, `totalOutliers`, `OutlierMode`, `IsFeasibleFor`, `outlierScore`, `IsOptimalClassifier` | Exact 3D point sets `R B : Finset Point3`, three outlier modes, and four classifier families with zero extra assumptions. | Exact interior-based red outlier count, exterior-based blue outlier count, closed regions, and optimality predicate. | `EuclideanSpace ℝ (Fin 3)`, `Finset`, `interior`, `Plane3` | Genuine Euclidean carriers, closed/open interior separation verified (`Plane3.interior_closedHalfspace`, `DiwedgeClassifier.interior_region`), zero toy proxies. | `FAITHFUL` |
| Section 2.1 Duality & envelopes (`main.tex:483-491`) | `NonVerticalPlane`, `dualPlaneEval`, `primal_above_iff_dual_below`, `primal_ge_iff_dual_le`, `primal_on_iff_dual_on`, `primal_below_iff_dual_above`, `upperEnvelope`, `lowerEnvelope`, `mem_sliceOfDualSegment_iff` | Any `p : Point3`, non-vertical plane `h : NonVerticalPlane`, nonempty `P : Finset Point3`, and dual coordinates `(x, y)`. | Exact duality `p* : z = ax + by - c`, `h* = (a', b', -c')`, order-reversal equivalences, and pointwise sup/inf envelopes. | `NonVerticalPlane`, `Finset.sup'`, `Finset.inf'` | Sign conventions match `main.tex:483-486` verbatim; nonemptiness guards `hP : P.Nonempty` prevent totalization defaults. | `FAITHFUL` |
| Lemma 3.1 (`lem:3pointsforslice`, `main.tex:697-704`) | `not_lemma_3_1_literal`, `not_lemma_3_1_exclusive_or`, `IsCanonicalSlice`, `lemma_3_1_repaired_canonical_slice` | `mode : OutlierMode`, `R B : Finset Point3`, `4 ≤ (R ∪ B).card`, optimal slice `s`. | Disproofs refute forced red-point incidence and exclusive-or; repair yields optimal `s'` satisfying `IsCanonicalSlice (R ∪ B) s'`. | `SliceClassifier`, `IsOptimalClassifier`, `onPlaneCount`, `cross3` | Counterexamples proved under standard Lean axioms; joint non-vacuity verified in `nonvacuity_headline_theorems`. | `SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes)` |
| Lemma 3.2 (`lem:cannonical-halfplane`, `main.tex:717-720`) | `lemma_3_2_canonical_halfplane` | `mode : OutlierMode`, `R B : Finset Point3`, `3 ≤ (R ∪ B).card`, optimal halfplane `h`. | Exists optimal `h'` with `3 ≤ onPlaneCount (R ∪ B) h'`. | `Plane3`, `IsOptimalClassifier`, `onPlaneCount` | Exact binder parity (tacit `≥ 3` points needed for 3 distinct points); non-vacuity verified in `nonvacuity_headline_theorems`. | `FAITHFUL` |
| Lemma 3.3 (`lem:general_algo`, `main.tex:725-728`) | `not_lemma_3_3_literal`, `lemma_3_3_repaired_wedge`, `lemma_3_3_repaired_diwedge` | `mode : OutlierMode`, `R B : Finset Point3`, `3 ≤ (R ∪ B).card`, optimal wedge `w` or diwedge `d`. | Disproof refutes forced red-point incidence; repairs yield optimal `w'`/`d'` with both planes hitting `≥ 3` points of `R ∪ B`. | `WedgeClassifier`, `DiwedgeClassifier`, `IsOptimalClassifier`, `onPlaneCount` | Counterexample proved under standard Lean axioms; joint non-vacuity verified in `nonvacuity_headline_theorems`. | `SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes)` |
| Lemma 3.4 (`lem:red_cell`, `main.tex:740-743`) | `not_lemma_3_4_literal`, `lemma_3_4_repaired_red_cell` | `R B : Finset Point3`, optimal blue-outlier non-vertical slice `sliceOfDualSegment a b z_lo z_hi hz`. | Disproof refutes forced double red-plane contact on unbounded cells; repair proves `InRedCell` plus bounded-cell double contact or unbounded-cell halfplane dominance. | `InRedCell`, `OnRedPlane`, `sliceOfDualSegment`, `IsOptimalClassifier` | Counterexample proved under standard Lean axioms; joint non-vacuity verified on a bounded cell in `nonvacuity_headline_theorems`. | `SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes)` |
| Lemma 3.5 (`blue_surface`, `main.tex:752-755`) | `lemma_3_5_halfplane_upperEnvelope`, `lemma_3_5_slice_envelopes`, `lemma_3_5_wedge_envelopes` | `R B : Finset Point3`, `hB : B.Nonempty`, optimal red-outlier halfplane, slice, or between-planes wedge. | Shrinking dual endpoint(s) onto `U(B*)` and `L(B*)` preserves optimality and attains envelope heights. | `upperEnvelope`, `lowerEnvelope`, `NonVerticalPlane`, `sliceOfDualSegment` | Exact envelope tightness for all three classifier types; joint non-vacuity verified in `nonvacuity_headline_theorems`. | `FAITHFUL` |
| Theorem 3.6 (`main.tex:779-781`) | `solveWedgeT`, `theorem_3_6_wedge`, `solveDiwedgeT`, `theorem_3_6_diwedge` | `mode : OutlierMode`, `R B : List Point3`, `hR : R.Nodup`, `hB : B.Nodup` (no general-position assumption). | Returns optimal wedge/diwedge for `R.toFinset, B.toFinset` in `≤ 200 * (n⁶ + 1)` `TimeM ℕ` ticks (`n = |R| + |B|`). | `TimeM`, `WedgeClassifier`, `DiwedgeClassifier`, `IsOptimalClassifier` | Explicit Real-RAM step accounting via `Cslib.Algorithms.Lean.TimeM`; works for arbitrary degenerate/collinear inputs; non-vacuity verified. | `GENERALIZES` |
| Theorem 4.1 (`main.tex:817-819`) | `card_upperEnvelopeGraph_edges_le`, `solveHalfplaneRedT`, `theorem_4_1_halfplane_red`, `solveHalfplaneBlueT`, `theorem_4_1_halfplane_blue` | `R B : List Point3`, `hR : R.Nodup`, `hB : B.Nodup` (no general-position or non-verticality assumption). | Returns optimal halfplane minimizing `k_R` (`≤ 1800 * (n³ + 1)` ticks) or `k_B` (`≤ 1801 * (n³ + 1)` ticks); covers all orientations via 6 axis transforms. | `TimeM`, `SimpleGraph`, `upperEnvelope`, `Plane3`, `IsOptimalClassifier` | Full planar Euler edge bound proved from scratch (`≤ 3 |B|`); exact `O(n³)` Real-RAM bound without assuming general position; non-vacuity verified. | `GENERALIZES` |
| Theorem 5.1 (`main.tex:883-885`) | `solveSliceRedT`, `theorem_5_1_slice_red` | `R B : List Point3`, `hR : R.Nodup` (no `B.Nodup`, general-position, or non-verticality assumption). | Returns optimal slice minimizing `k_R` (`k_B = 0`) in `≤ 15000 * (n³ * Nat.clog 2 (n + 2) + 1)` `TimeM ℕ` ticks. | `TimeM`, `TimeM.mergeSort`, `SliceClassifier`, `ClosedInterval`, `PLChain`, `Poly2D` | Exact `O(n³ log n)` Real-RAM complexity via 2D convex-chain polygon sweeping and 6-direction coverage; non-vacuity verified. | `GENERALIZES` |
| Section 5.2 Algorithm & complexity analysis (`main.tex:887-920`) | `IsArrangementVertex`, `section5_2_vertex_sweep_insufficient`, `section5_2_red_cells_cubic_lower_bound`, `section5_2_blue_cell_incidences_cubic_lower_bound` | Concrete 6-point non-degenerate instance (`|R| = 2`, `|B| = 4`, `Disjoint R B`) and parametric `3m`-red/`m`-blue grid families for all `m : ℕ`. | Proves vertex-only `x*`-sweep misses optimal slices (`|v 0| ≥ 31/101` vs `|x*| ≤ 11/101`), `A(R*)` has `≥ (m+1)³` open cells, and `(red cell, blue plane)` incidences are `≥ m(m+1)²`. | `IsArrangementVertex`, `InRedCell`, `OnRedPlane`, `sliceOfDualSegment` | All three refutations proved unconditionally under standard Lean axioms with `∃ v, IsArrangementVertex (R ∪ B) v` non-vacuity built in. | `SOURCE_REFUTED (disproved by Papers.arxiv_2607_19754.section5_2_vertex_sweep_insufficient; logged in README.md ## Formalization Notes)` |
| Theorem 5.2 (`main.tex:922-924`) | `section5_2_vertex_sweep_insufficient`, `section5_2_red_cells_cubic_lower_bound`, `section5_2_blue_cell_incidences_cubic_lower_bound`; verified replacement `slice_blue_repaired_O_n5` | Depends strictly on the refuted Section 5.2 `O(n³ log n)` vertex-sweep algorithm and `O(n²)` face count. | Downstream of refuted Section 5.2 (not formalized as `O(n³ log n)`); `slice_blue_repaired_O_n5` provides a verified `O(n⁵)` solver for the same problem. | `SliceClassifier`, `IsOptimalClassifier` | Zero conditional wrappers; strictly dependent result excluded and disclosed in `## Formalization Notes`. | `DOWNSTREAM_OF_REFUTED (Section 5.2 -> Papers.arxiv_2607_19754.section5_2_vertex_sweep_insufficient)` |
| Theorem 5.3 (`main.tex:947-949`) | `solveSliceGeneralT`, `theorem_5_3_slice_both`, `slice_blue_repaired_O_n5` | `R B : List Point3`, `hR : R.Nodup`, `hB : B.Nodup` (no general-position assumption). | Returns optimal slice minimizing `k = k_R + k_B` (and analogously `k_B`) in `≤ 80 * (n⁵ + 1)` `TimeM ℕ` ticks. | `TimeM`, `SliceClassifier`, `IsCanonicalSlice`, `IsOptimalClassifier` | Uses repaired Lemma 3.1 (`IsCanonicalSlice`) to handle all degenerate, `(3, 1)`, and `(2, 2)` slices in `O(n⁵)` time; non-vacuity verified. | `GENERALIZES` |
