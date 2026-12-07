# Non-Colliding Billiards in the Plane (`arXiv:2605.23575`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of *Non-colliding billiards in the plane* (`arXiv:2605.23575`, submitted May 27, 2026; compiled LaTeX source `rods2__1_.tex`).

## Formalization Notes

None. All formalizable definitions, lemmas, theorems, corollaries, and open questions in `rods2__1_.tex` (`arXiv:2605.23575`, submitted 2026-05-27) are mathematically sound and formalized faithfully without modification of mathematical content.

## Source & Attribution

- **Title**: *Non-colliding billiards in the plane*
- **Author(s)**: Itai Benjamini, Alexander Shamov, Barak Weiss
- **Copyright**: Copyright © 2026 Itai Benjamini, Alexander Shamov, Barak Weiss (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.23575v2 (`arXiv:2605.23575v2`); arXiv math.DS (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Every formalizable definition, lemma, theorem, corollary, open problem, and remark in `rods2__1_.tex` (Sections 1–3) is formalized under `namespace Papers.arxiv_2605_23575`.
- **Axioms**: Every proved declaration in `Papers/arxiv-2605.23575.lean` and its submodules is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). The paper's open problems (`OpenProblemErgodic`, `OpenProblemIsotropic`, `OpenProblemErgodicWithLowerSpeedBound`, `OpenProblemIsotropicWithLowerSpeedBound`, `OpenProblemTopologicalCylinder`, `OpenProblemTopologicalCylinderIsometry`, and `QuestionDiscrete`) are formalized as explicit `Prop` predicates rather than axioms.

## Section-to-Module Map

| Source section (`rods2__1_.tex`) | Lean module | Main declarations |
|:--- |:--- |:--- |
| Umbrella re-export | [`Papers/arxiv-2605.23575.lean`](Papers/arxiv_2605_23575/) | Re-exports all four paper modules |
| Section 1 (pp. 1–2): Uniform discreteness, hard-core evolution, ergodic & isotropic open problems, stationary remark | [`WorldlineCylinder.lean`](Papers/arxiv_2605_23575/WorldlineCylinder.lean) | `Plane`, `Space3`, `isUniformlyDiscrete_iff_sInf_pos`, `SatisfiesHardCore`, `IsMarkedConfiguration`, `timeEvolveConfig`, `translateConfig`, `rotateConfig`, `OpenProblemErgodic`, `OpenProblemIsotropic`, `OpenProblemErgodicWithLowerSpeedBound`, `OpenProblemIsotropicWithLowerSpeedBound`, `exists_ergodic_timeInvariant_hardCore_zeroVel` |
| Section 1 (pp. 2–3): Worldline lemma (`lem:worldline-cylinder`), Chabauty–Fell cylinder packing space, topological cylinder open problem, and lattice bridge | [`CylinderPacking.lean`](Papers/arxiv_2605_23575/CylinderPacking.lean) | `worldline`, `verticalCylinder`, `IsCircularCylinder`, `cylinderAxisSubmodule`, `worldlineCylinder`, `worldline_cylinder_lemma`, `cylinderPackingSet`, `cylSpace`, `IsNonparallelCylinderPacking`, `exists_isMinimalSet_cylSpace_translation`, `exists_isMinimalSet_cylSpace_isometry`, `OpenProblemTopologicalCylinder`, `OpenProblemTopologicalCylinderIsometry`, `exists_nonempty_nonparallel_worldlinePacking_intLattice` |
| Section 2 (`q:discrete`, `thm:lattice`, `cor:lattice-billiards`): Closest approach, discrete question, monotone-coordinate construction, Galilean shift | [`LatticeBilliards.lean`](Papers/arxiv_2605_23575/LatticeBilliards.lean) | `rot90Matrix`, `closestApproachDist`, `closestApproachDist_eq_abs_inner_rot90_div`, `QuestionDiscreteFor`, `QuestionDiscrete`, `intLatticeSet`, `latticeSepMap`, `latticeSepMap_theorem`, `questionDiscreteFor_intLatticeSet`, `explicitShiftedVel`, `corollary_lattice_billiards_shifted`, `corollary_lattice_billiards` |
| Section 3 (`thm:no-universal`): Connected far-pair domain, direction cones, cluster set at infinity, angular separation, circle packing, impossibility theorem, sharpness | [`NoUniversalField.lean`](Papers/arxiv_2605_23575/NoUniversalField.lean) | `farPairDomain`, `isConnected_farPairDomain`, `dirCone`, `mem_dirCone_sub_of_one_lt_norm`, `clusterSetAtInfty`, `infinite_clusterSetAtInfty`, `planarArg`, `angular_separation_of_cone`, `circle_packing_bound`, `not_exists_bounded_continuous_universal_separation`, `not_exists_boundedContinuousFunction_universal_separation`, `not_exists_bounded_continuous_velocity_field_closest_approach`, `sharpness_unbounded_identity`, `sharpness_bounded_domain` |

## Key Formalized Results & Non-Vacuity Witnesses

1. **Ergodic & isotropic non-colliding billiards (Section 1)**: Marked point configurations live on the locally finite configuration space `PointConfig (Plane × Plane)`, equipped with measurable time evolution `timeEvolveConfig`, spatial translations `translateConfig` (`ErgodicVAdd`), and simultaneous rotations `rotateConfig`. `exists_ergodic_timeInvariant_hardCore_zeroVel` constructs an explicit stationary zero-velocity lattice process on `ℝ² / 2ℤ²`, confirming why pairwise distinct velocities are necessary.
2. **Space-time worldlines and Chabauty–Fell cylinder packings (Section 1)**: `worldline_cylinder_lemma` proves the `1 / √(1 + M²)` worldline separation bound, disjoint interiors for `0 < ρ ≤ 1 / (2 √(1 + M²))`, pairwise nonparallel axes under distinct velocities, and the `[arctan m, arctan M]` direction-angle annulus. `cylSpace ρ` (`closure (cylinderPackingSet ρ)` in `ChabautyCloseds Space3`) is shown compact and invariant under translations and Euclidean isometries, with Birkhoff minimal-set existence (`exists_isMinimalSet_cylSpace_translation`, `exists_isMinimalSet_cylSpace_isometry`) and empty fixed-point minimal sets (`isMinimalSet_singleton_bot_*`). `exists_nonempty_nonparallel_worldlinePacking_intLattice` connects the Section 2 shifted lattice construction to give a concrete nonempty, nonparallel packing in `cylinderPackingSet ρ`.
3. **Integer-lattice velocity construction (Section 2)**: `latticeSepMap_theorem` proves that `(φ(x₁), φ(x₂))` for bounded strictly increasing `φ : ℤ → ℝ` is bounded, injective, and satisfies `c * ‖w x - w y‖ < |⟨x - y, w x - w y⟩|` for every `c ∈ (0, 1)`. Taking `φ(n) = arctan n` and `v = -I w` yields `corollary_lattice_billiards`, and adding the constant shift `(4, 0)` yields `corollary_lattice_billiards_shifted` with speeds uniformly bounded in `[4 - π / √2, 4 + π / √2] ⊂ (0, ∞)`.
4. **Impossibility of a universal bounded continuous field (Section 3)**: `not_exists_bounded_continuous_universal_separation` rules out any bounded continuous `w : ℝ² → ℝ²` satisfying `c * ‖w x - w y‖ < |⟨x - y, w x - w y⟩|` (`c > 0`) for all `‖x - y‖ > 1` (with `BoundedContinuousFunction` and velocity-field closest-approach corollaries). `sharpness_unbounded_identity` and `sharpness_bounded_domain` verify that dropping either boundedness or the global domain makes the inequality satisfiable.
