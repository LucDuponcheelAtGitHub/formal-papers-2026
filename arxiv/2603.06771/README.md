# Efficient Neighbourhood Search in 3D Point Clouds Through Space-Filling Curves and Linear Octrees

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization (`Papers.arxiv_2603_06771`) of the mathematical definitions, geometric
criteria, 3D space-filling curves, linear octree construction and search algorithms, best-first
$k$-nearest-neighbour search, kNN locality histograms, and analytical memory-overhead model in
Viñambres et al., *Efficient Neighbourhood Search in 3D Point Clouds Through Space-Filling Curves
and Linear Octrees* (`arXiv:2603.06771`).

## Source & Attribution

- **Title**: *Efficient Neighbourhood Search in 3D Point Clouds Through Space-Filling Curves and Linear Octrees*
- **Author(s)**: Pablo D. Viñambres, Miguel Yermo, Silvia R. Alcaraz, Oscar G. Lorenzo, Francisco F. Rivera, José C. Cabaleiro
- **Copyright**: Copyright © 2026 Pablo D. Viñambres, Miguel Yermo, Silvia R. Alcaraz, Oscar G. Lorenzo, Francisco F. Rivera, José C. Cabaleiro (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.06771 (`arXiv:2603.06771`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules

- `Papers/arxiv-2603.06771.lean` — Umbrella module re-exporting all submodules.
- `Papers/arxiv-2603.06771/Defs.lean` — Search kernels (Definition 1), 3D axis-aligned boxes,
  coordinate clamping, octant subdivision, discrete grids $S_l = [0, 2^l)^3$, point
  discretisation, and recursive/continuous SFC predicates (Definition 2).
- `Papers/arxiv-2603.06771/GeometryKernels.lean` — Exact minimizer theorem for coordinate
  clamping (`boxDist_eq_infDist`), boundary characterization (`clampToBox_mem_frontier_of_not_mem_openBox`),
  and exact box-containment (`boxContainedInKernel_iff`) and box-intersection
  (`boxIntersectsKernel_iff`) criteria for `sphere`, `circle`, `cube`, and `square` kernels.
- `Papers/arxiv-2603.06771/SpaceFillingCurves.lean` — General recursive SFC bijectivity and
  contiguous code-interval theory, 3D Morton (Z-order) encoding/decoding (`mortonEquiv`),
  worked example `(3, 7, 2) ↦ 190` (`mortonEncode_example_3_7_2`), discontinuity of 3D Morton
  for all $l \ge 2$ (`not_isContinuousSFC_morton`), and the reverse-SFC impossibility theorem
  (`exists_adj_code_gap_ge`, `no_unit_step_reverse_sfc`, `sfc_reverse_gap_unbounded`).
- `Papers/arxiv-2603.06771/HilbertCurve.lean` — 3D Hilbert SFC (`hilbertEncode`, `hilbertDecode`,
  `hilbertEquiv`) built on the 3-bit Binary Reflected Gray Code and eight involutive cube
  symmetries, proved both recursive (`isRecursiveSFC_hilbert`) and continuous with orthogonal $L_1$
  step $1$ (`hilbertDecode_step_l1`, `isContinuousSFC_hilbert`).
- `Papers/arxiv-2603.06771/LinearOctree.lean` — Pointer-free linear octree structure
  (`IndexRange`, `LinearOctree`, `ValidLinearOctree`), SFC-sorted construction
  (`buildLinearOctree`, `buildLinearOctree_valid`, `buildLeafCodeBoundaries_spec`), and exact
  equivalence of `neighboursLin`, `neighboursPrune`, and `neighboursStruct` with `searchKernel`.
- `Papers/arxiv-2603.06771/KNNSearch.lean` — Best-first priority-queue kNN traversal
  (`linOctKNN`) and exact $k$-nearest-neighbour correctness (`linOctKNN_correct`).
- `Papers/arxiv-2603.06771/LocalityHistogram.lean` — kNN locality histograms $H_k$ (Definition 3),
  exact identities $D_k(i, d) \le 2$, $H_k(0) = N$, $\sum_{d=0}^{N-1} H_k(d) = kN$, end-to-end
  instantiation on `linOctKNN` (`knnLocalityHistogram_linOctKNN_properties`), Fisher-Pearson
  skewness $G_1$, and the Section 7.5 analytical memory-overhead model (Equation (1) & Table 4).
- `Papers/arxiv-2603.06771/Witnesses.lean` — Concrete non-degenerate 8-point 3D clouds in
  `[0, 8]³` at octree level $L = 2$ jointly witnessing all structures, predicates, and headline
  theorems (`nonvacuity_box_clamping_and_kernels`, `nonvacuity_morton_hilbert_sfc`,
  `nonvacuity_morton_octree_and_queries`, `nonvacuity_hilbert_octree_knn_and_histogram`).

## Formalized Definitions and Results

| Paper Item (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2603_06771.*`) | Summary |
| :--- | :--- | :--- |
| §3.2 Def. 1 (`main.tex:356-365`) | `KernelKind`, `searchKernel`, `sphereKernel`, `circleKernel`, `cubeKernel`, `squareKernel` | 3D/2D $L_2$ and $L_\infty$ fixed-radius search kernels and inclusion hierarchy |
| §3.3 Clamping (`main.tex:391-400`) | `clampToBox`, `boxDist`, `clampToBox_unique_minimizer`, `boxDist_eq_infDist`, `clampToBox_mem_frontier_of_not_mem_openBox` | Unique closest point on an octant box equals `Metric.infDist` and lies on the boundary when outside |
| §3.3 `linOctKNN` (`main.tex:379-401`) | `linOctKNN`, `linOctKNN_correct` | Best-first octree kNN search terminates and returns `min k n` exact distance-sorted nearest neighbours |
| §4 Def. 2 (`main.tex:429-453`) | `Grid3D`, `discretizePoint`, `IsRecursiveSFC`, `IsContinuousSFC`, `IsRecursiveSFC.octantPath_code_interval`, `sorted_code_interval_contiguous` | 3D grid discretisation, recursive & continuous SFCs, and contiguous code intervals under SFC sorting |
| §4.1 3D Morton (`main.tex:503-512`) | `mortonEncode`, `mortonDecode`, `mortonEquiv`, `mortonEncode_example_3_7_2`, `isRecursiveSFC_morton`, `not_isContinuousSFC_morton` | Bit-interleaved 3D Morton bijection, `(3, 7, 2) ↦ 190`, recursive property, and discontinuity for $l \ge 2$ |
| §4.2 3D Hilbert (`main.tex:513-517`) | `hilbertOctant`, `hilbertEncode`, `hilbertDecode`, `hilbertEquiv`, `isRecursiveSFC_hilbert`, `hilbertDecode_step_l1`, `isContinuousSFC_hilbert` | 3D Hilbert bijection via Gray codes and involutive cube symmetries; proved recursive and continuous ($L_1$ step $1$) |
| §5.1 Linear Octree (`main.tex:526-568`) | `LinearOctree`, `ValidLinearOctree`, `buildLinearOctree_valid`, `buildLeafCodeBoundaries_spec`, `boxContainedInKernel_iff`, `boxIntersectsKernel_iff`, `neighboursLin_image_eq_searchKernel`, `neighboursPrune_image_eq_searchKernel`, `neighboursStruct_image_eq_searchKernel`, `neighboursStruct_branch_of_contained` | Pointer-free linear octree construction, exact kernel-box containment/intersection criteria, and soundness/completeness of all three fixed-radius algorithms |
| §5.2 Def. 3 & $G_1$ (`main.tex:589-609`) | `knnDistCount`, `knnLocalityHistogram`, `knnDistCount_le_two`, `knnLocalityHistogram_zero`, `sum_knnLocalityHistogram`, `knnLocalityHistogram_linOctKNN_properties`, `fisherPearsonSkewness`, `fisherPearsonSkewness_eq_centralMoment_div`, `exists_adj_code_gap_ge`, `no_unit_step_reverse_sfc` | Locality histogram identities $D_k(i, d) \le 2$, $H_k(0) = N$, $\sum H_k(d) = kN$, Fisher-Pearson skewness $G_1$, and quantitative reverse-SFC impossibility ($2^{2l} \le 12 |C(u) - C(v)|$) |
| §7.5 Eq. (1) & Table 4 (`main.tex:984-1043`) | `memoryOverhead`, `totalMemoryBytes`, `totalMemoryBytes_eq_mul_one_add_overhead`, `memoryOverhead_table4_values`, `memoryOverhead_table4_order` | Analytical octree memory overhead $\omega = (T_p + \rho T_o)/32$, exact rational values for Table 4 and compressed `linOctree`, and strict compactness ordering |

## Upstream Reuse

- **Mathlib**: `EuclideanSpace ℝ (Fin 3)` (`Mathlib.Analysis.InnerProductSpace.PiL2`),
  `BoxIntegral.Box (Fin 3)` (`Mathlib.Analysis.BoxIntegral.Box.Basic`), and `Metric.infDist`
  (`Mathlib.Topology.MetricSpace.HausdorffDistance`).

## Scope Notes

- Sections 6 and 7 of the paper report empirical C++/OpenMP runtime benchmarks and cache-miss
  measurements on real-world LiDAR point clouds (*Paris-Lille-3D*, *DALES*, *Semantic3D*,
  *Speulderbos*). Those hardware measurements are experimental observations rather than formal
  mathematical theorems and are outside the scope of formal proof; the analytical memory-overhead
  model of Section 7.5 (Equation (1), Table 4, and the centre-free compression bound) is
  formalized in `LocalityHistogram.lean`.
- In `main.tex:598`, the inline identity $H_k(0) = N$ relies on the standing convention that every
  query finds its own distinct point index ($i \in \mathcal{N}_k(i)$), which is proved
  automatically for `linOctKNN` on any injective point cloud with $1 \le k \le N$ in
  `self_mem_of_isKNNSet` and `knnLocalityHistogram_linOctKNN_properties`.
