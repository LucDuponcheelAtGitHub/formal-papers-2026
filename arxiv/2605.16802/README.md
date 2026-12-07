# Unbounded Mean Convex Domains in Euclidean Space (`arXiv:2605.16802`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
of Jian Ge's *Unbounded mean convex domains in Euclidean space* (`arXiv:2605.16802`).

## Source & Attribution

- **Title**: *Unbounded mean convex domains in Euclidean space*
- **Author(s)**: Jian Ge
- **Copyright**: Copyright © 2026 Jian Ge (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.16802 (`arXiv:2605.16802v1`); arXiv math.DG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized scope**: Every definition, lemma, corollary, equation, and the main theorem
  (resolving Gromov's conjecture for unbounded mean-convex domains in $\mathbb{R}^n$) of
  `MC.tex` (`arXiv:2605.16802`), together with concrete Euclidean
  slab, sphere/ball, curved non-flat 4D unbounded mean-convex, and disconnected-domain benchmarks.
- **Mathematical highlights**:
  - Domains `X ⊆ EuclideanSpace ℝ (Fin n)` are open subsets whose topological boundary
    `frontier X` is locally cut out by a $C^2$ defining function `φ` with nonvanishing gradient
    (`HasC2Boundary X`).
  - Outward unit normal `outwardUnitNormal X x`, tangent hyperplane `tangentSpace X x`, second
    fundamental form `secondFundForm X x`, unnormalized mean curvature `meanCurvature X x`, and
    intrinsic submanifold Hessians `submanifoldHessian` / `prodSubmanifoldHessian` are defined
    directly from ambient derivatives and verified on Euclidean balls
    (`meanCurvature (ballDomain c r) x = (n - 1) / r`, where `ballDomain c r = Metric.ball c r`),
    slabs (`meanCurvature = 0`), and the
    curved 4D domain `curvedSlabDomain4` (`0 < meanCurvature` everywhere on `curvedUpperBoundary4`).
  - Segment interior inclusion (`openSegment ℝ x y ⊆ X` when disjoint from `frontier X`) is proved
    under standard Lean axioms via a smooth Urysohn separator of the disjoint closed boundary
    parts `S` and `frontier X \ S` combined with a radial Poincaré primitive, avoiding external
    Jordan–Brouwer separation axioms.

## Module Architecture

| Module | Contents | Source correspondence |
|---|---|---|
| [`Papers/arxiv_2605_16802.lean`](Papers/arxiv_2605_16802/) | Public umbrella export | — |
| [`BoundaryGeometry.lean`](Papers/arxiv_2605_16802/BoundaryGeometry.lean) | `IsLocalC2Defining`, `HasC2Boundary`, `outwardUnitNormal`, `tangentSpace`, `secondFundForm`, `meanCurvature`, `IsMeanConvex`, `submanifoldHessian`, `prodSubmanifoldHessian` | `MC.tex` §0 |
| [`SegmentSeparation.lean`](Papers/arxiv_2605_16802/SegmentSeparation.lean) | Local $C^2$ boundary graphs, `IsBoundaryComponent`, `openSegment_subset_of_disjoint_frontier`, dimension bound `2 ≤ n`, $C^2$ boundary curves, first & second variation along curves | `MC.tex` §1 (`cor:InwardLooking`, `lem:Hessofr`) |
| [`PenalizedDistance.lean`](Papers/arxiv_2605_16802/PenalizedDistance.lean) | Penalty `φ(p) = √(1 + ‖p‖²)`, `‖∇φ‖ ≤ 1`, `‖Hess φ‖ ≤ 1`, `F_ε`, `isProperMap_penalizedDist`, minimizers, `openSegment_disjoint_frontier_of_isMinOn`, `normal_alignment_bounds`, `tendsto_normal_alignment_of_isMinOn`, matched orthonormal bases | `MC.tex` §1 (`(1.1)`–`(1.6)`, `lem:properness`–`lem:NormalConvergence`) |
| [`SecondVariation.lean`](Papers/arxiv_2605_16802/SecondVariation.lean) | `prodSubmanifoldHessian_dist_eq`, `dist_hessian_remainder_nonneg` (`\eqref{eq:KEY01}`), `prodSubmanifoldHessian_sqrt_dist_le` (`\eqref{eq:H01}`), second variations of `φ` and `F_ε`, variational inequality `sum_meanCurvature_le_of_isMinOn` (`(1.13)`), `not_exists_pos_le_meanCurvature`, `inf_meanCurvature_eq_zero` | `MC.tex` §1 (`lem:Hessofr`, `(1.7)`–`(1.13)`, `thm:Main`) |
| [`Examples.lean`](Papers/arxiv_2605_16802/Examples.lean) | `slabDomain`, `ballDomain`, `curvedSlabDomain4`, `disconnectedMeanConvexWitness_sharpness` | `MC.tex` §0 benchmarks |
| [`MainTheorem.lean`](Papers/arxiv_2605_16802/MainTheorem.lean) | `unbounded_meanConvex_inf_meanCurvature_eq_zero`, `slabDomain_instantiates_mainTheorem`, `curvedSlabDomain4_instantiates_mainTheorem` | `MC.tex` §0 (`thm:Main`) |

## Main Declarations

- `Papers.arxiv_2605_16802.unbounded_meanConvex_inf_meanCurvature_eq_zero`:
  for a connected unbounded open domain `X ⊆ EuclideanSpace ℝ (Fin n)` with $C^2$ boundary and
  nonnegative outward mean curvature (`IsMeanConvex X`) whose frontier `frontier X` is
  disconnected, every connected boundary component `S` satisfies `sInf (meanCurvature X '' S) = 0`.
- `Papers.arxiv_2605_16802.unbounded_meanConvex_not_meanCurvature_separated_from_zero`:
  no connected component `S` of `frontier X` has mean curvature uniformly bounded below by a
  positive constant `c > 0`.
- `Papers.arxiv_2605_16802.curvedSlabDomain4_instantiates_mainTheorem`:
  non-flat curved 4D unbounded mean-convex domain instantiation on `curvedSlabDomain4`, where
  `0 < meanCurvature curvedSlabDomain4 x` holds strictly at every point of `curvedUpperBoundary4`
  while `sInf (meanCurvature curvedSlabDomain4 '' curvedUpperBoundary4) = 0`.
- `Papers.arxiv_2605_16802.slabDomain_instantiates_mainTheorem`:
  explicit non-vacuity instantiation on open slabs `slabDomain n a b` (`2 ≤ n`, `a < b`).
- `Papers.arxiv_2605_16802.ballDomain_meanCurvature`:
  exact curvature formula `meanCurvature (ballDomain c r) x = ((n : ℝ) - 1) / r` on Euclidean
  spheres `frontier (ballDomain c r) = Metric.sphere c r`.
- `Papers.arxiv_2605_16802.disconnectedMeanConvexWitness_sharpness`:
  sharpness witness showing connectedness of `X` cannot be dropped.
