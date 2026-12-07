# Formalization of *A Note on the Point-Clothoid Distance Algorithm* (`arXiv:2609.10179`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Haibin Ye, Hao Ge, and Gong Cheng, *A Note on the Point-Clothoid Distance Algorithm* (`arXiv:2609.10179`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *A Note on the Point-Clothoid Distance Algorithm*
- **Author(s)**: Haibin Ye, Hao Ge, Gong Cheng
- **Copyright**: Copyright © 2026 Haibin Ye, Hao Ge, Gong Cheng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.10179 (`arXiv:2609.10179v1`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Namespace**: All declarations are placed strictly inside `namespace Papers.arxiv_2609_10179`.
- **Canonical carriers**: Geometry is built on `EuclideanSpace ℝ (Fin 2)` and Mathlib's `Convex`, `StrictConvexOn`, `IsLocalMinOn`, `IsLocalMaxOn`, and `Set.ncard`, bridged to `PaperLib.Geometry.Euclidean.PlanarCurve` (`EuclideanGeometry.planarUnitTangent`, `planarUnitNormal`, `planarSignedCurvature`, `planarEvolute`), `PaperLib.Geometry.Euclidean.AnnulusTrilateration` (`EuclideanGeometry.rot90`), and `PaperLib.Optimization.NonlinearProgramming.SecondOrder` (`Optimization.IsStrictLocalMinOn`).
- **Scope coverage**: Formalizes every mathematical definition, construction, lemma, proposition, theorem, corollary, and proof in `main.tex` (Sections 2–4 and Appendices A–C), including Algorithm 1 (`candidateSelection`), its half-plane geometric interpretation, and its correctness guarantees, together with an analytic proof of the three-stationary-point counterexample (`k = 1/2`, `k₀ = 0`, `Δθ = 9π/5`, `q = (0.233, 0.881)`). The empirical grid iteration counts and runtime timing benchmarks in Section 4 (`tab:performance`, `fig:iterations-maps`) are experimental evaluations rather than mathematical theorems and lie outside the formal theorem inventory.

## Module Structure

- `Papers/arxiv_2609_10179.lean`: Root export module re-exporting all submodules below.
- `Papers/arxiv_2609_10179/Defs.lean`: Arc-length clothoid parametrization (`angle`, `curvature`, `point`), evolute (`evolute`), canonical planar-curve bridges, squared-distance derivatives (`sqDist`, `sqDistDeriv`, `sqDistSecondDeriv`, `sqDistThirdDeriv`), normal/evolute-tangent equivalence (`onClothoidNormal`, `onEvoluteTangent`), and `stationarySet`.
- `Papers/arxiv_2609_10179/SupportingLines.lean`: Appendix A supporting-line bound for closed convex planar sets (`lem:aux-lemma`, `supportingLines_ncard_le_two`).
- `Papers/arxiv_2609_10179/AuxiliaryTangency.lean`: Auxiliary tangency bounds (`prop:y<0`, `prop:y>f(x)`, `cor:convex-extension`) for strictly convex monotone `$C^2$` graph branches.
- `Papers/arxiv_2609_10179/GraphTangencyBounds.lean`: General graph-tangency bound (`prop:all-points`, `tangentLines_ncard_le_two`) and Table 1 boundary and open-graph uniqueness results.
- `Papers/arxiv_2609_10179/Normalization.lean`: Classification of stationary points (`Optimization.IsStrictLocalMinOn`, `IsStrictLocalMaxOn`, stationary-inflection exclusion), isolation and finiteness (`finite_stationarySet`), and rigid-motion/reversal normalization (`exists_normalized_reduction`, `stationarySet_ncard_le_sTwoPi`).
- `Papers/arxiv_2609_10179/EvoluteIntegrals.lean`: Tangent-angle reparametrization (`sAlpha`, `divParam`), evolute `θ`-integral formulas, `k₀ = 0` limits at `s → 0⁺`, and positivity of `x(s_{2π})` and `x_e(s_α)`.
- `Papers/arxiv_2609_10179/DivisionInequalities.lean`: Unconditional horizontal and vertical inequalities between evolute division points (`divX_*`, `divY_*`).
- `Papers/arxiv_2609_10179/EvoluteSeparation.lean`: Linked division inequality `x₁ ≤ x₄ → y₃ < y₀` for `k₀ > 0`, limiting `k₀ = 0` inequality `x₁ < x₄`, and branch separation (`evolute_four_above_seg0`).
- `Papers/arxiv_2609_10179/EvoluteSegments.lean`: Four-segment evolute partition (`segInterval`, `evoluteSegment`), endpoint affine frames (`bwdFrame`, `fwdFrame`, `limFwdFrame`), strict convexity (`lem:convexity`), and Table 1 segmentwise bounds (`segBound`, `segTangentParams_ncard_le_segBound`).
- `Papers/arxiv_2609_10179/PlaneSubdivision.lean`: Plane subdivision into Cases A, B, and C, junction corrections (`junctionCorr`), and global tangency count (`lem:global-tangency-count`, `totalTangentBound_le_three`, `mem_strip_of_totalTangentBound_eq_three`, `totalTangentBound_evolute_le_two`).
- `Papers/arxiv_2609_10179/Counterexample.lean`: Analytic verification under standard Lean axioms of the three-stationary-point configuration (`counterexample_stationarySet_ncard_eq_three`).
- `Papers/arxiv_2609_10179/MainTheorems.lean`: Limiting evolute tangent (`k₀ = 0`), headline theorems (`thm:main`, `thm:main-prime`, `stationarySet_ncard_le_three`, `evoluteTangents_ncard_le_three`), endpoint derivative signs and `min-max-min` classification (`three_localExtrema_order_min_max_min`), half-plane characterization, and Algorithm 1 (`candidateSelection`, `candidateSelection_inactive_exact`, `candidateSelection_global_min_of_branch_capture`, `inactive_branch_joint_witness`).
- `## Formalization Notes`: Formalization notes for the source preprint (`None.`).
