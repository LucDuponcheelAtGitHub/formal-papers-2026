# Helly's Theorem--A Very Early Introduction (`arXiv:2604.01237v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Helly's Theorem--A Very Early Introduction*
- **Author(s)**: Eric L. Grinberg
- **Copyright**: Copyright © 2026 Eric L. Grinberg (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.01237 (`arXiv:2604.01237v1`); arXiv math.HO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This directory formalizes Eric L. Grinberg, *Helly's Theorem--A Very Early Introduction* (`arXiv:2604.01237v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero external megatheorems or conditional hypotheses.

Following the paper's pedagogical and geometric program—including its closing remark avoiding Radon's and Carathéodory's theorems—every theorem in the formalization is proved directly via the elementary affine and Euclidean arguments of the source text rather than deduced from general convex-hull Helly machinery:

1. **Overdetermined linear systems, affine planes, and dimension (§§2–5.1)**:
   - Linear equations `LinearEquation K n` in `n` unknowns over a scalar ring or field `K`, solution affine subspaces in `Fin n → K`, consistency, degeneracy, nondegeneracy, the hyperplane direction dimension `n - 1`, explicit degenerate examples (`0x + 0y + 0z = 1` and `0x + 0y + 0z = 0`), and equivalence with matrix-vector equations `Matrix.mulVec A x = b`.
   - The four-equation tetrahedral system (`x = 0`, `y = 0`, `z = 0`, `x + y + z = 1`) in `ℝ³`, unique solutions of its four 3-equation subsystems, and the Proposition establishing consistency of every 3-equation subsystem alongside inconsistency of the full system.
   - **Theorem 1 (Helly for Planes in `ℝ³`)**, proved directly via the intersection geometry of planes, lines, and points in `Fin 3 → ℝ`, together with the §2 contrapositive four-equation inconsistency witness for overdetermined systems.
   - **Follow-up exercises (§5.1)**: Helly's theorem for lines in `ℝ²` (`N ≥ 3`, 3-equation subsystems) and the general affine-subspace / `(k + 1)`-equation Helly theorem in `k` unknowns over an **arbitrary field** `K` (including unordered fields such as `ℂ` or `ZMod p`) proved by induction on codimension via `Module.finrank`.

2. **Planar disks, Venn diagrams, and Minimalist Helly (§6)**:
   - Closed Euclidean disks `PlanarDisk` / `IsPlanarDisk` of positive radius in `EuclideanSpace ℝ (Fin 2)` and the `SetsMeet` relation.
   - Exact verification of the three TikZ Venn-diagram disks (`vennDiskA`, `vennDiskB`, `vennDiskC`), proving pairwise proper intersection with empty triple intersection.
   - Complete classification of how two meeting planar disks intersect: proper lens intersection (two distinct boundary-circle points and nonempty interior), osculation (unique common point), or containment (`PlanarDisk.setsMeet_trichotomy`).
   - **Theorem 2 (Minimalist Helly)** for finite collections of `N ≥ 3` planar disks, proved directly without Radon's or Carathéodory's theorems by induction on `N`, compact closest-point pairs, variational inner-product separation, and case analysis on arc-interior perpendiculars versus corner tangent rays.
   - Formalization of the four triangular faces of any 3-simplex `Δ : Affine.Simplex ℝ E 3` (instantiated in `EuclideanSpace ℝ (Fin 3)` by `stdTetrahedron`), proving that every three faces meet while all four have empty intersection, and deducing that no four planar disks can realize the intersection pattern of a tetrahedron's faces.

## Section-to-Module Mapping

| Source section (`arXiv:2604.01237v1`) | Lean module | Principal declarations (`namespace Papers.arxiv_2604_01237`) |
|:--- |:--- |:--- |
| §2 Overdetermined systems: sampling for consistency | `Papers/arxiv_2604_01237/LinearEquations.lean` | `systemOfMatrix`, `isSystemConsistent_univ_iff_exists_mulVec`, `exists_inconsistent_four_subsystem_of_inconsistent` |
| §3 Conventions and notations | `Papers/arxiv_2604_01237/LinearEquations.lean` | `LinearEquation`, `LinearEquation.solutionAffineSubspace`, `LinearEquation.IsConsistent`, `LinearEquation.IsDegenerate`, `LinearEquation.IsNondegenerate`, `inconsistentDegenerateExample`, `consistentDegenerateExample` |
| §4 A tetrahedral example & Proposition | `Papers/arxiv_2604_01237/LinearEquations.lean` | `tetrahedronSystem`, `tetrahedronEquationSet`, `tetrahedronSystem_three_consistent_and_inconsistent`, `tetrahedronEquationSet_three_consistent_and_inconsistent` |
| §5 Four equations suffice (Theorem 1) | `Papers/arxiv_2604_01237/LinearEquations.lean` | `finrank_direction_inf_two_planes_r3`, `existsUnique_mem_inf_line_plane_r3`, `helly_planes_r3`, `helly_planes_r3_finset`, `helly_planes_r3_nonvacuous` |
| §5.1 Follow-up exercises | `Papers/arxiv_2604_01237/LinearEquations.lean` | `helly_lines_r2`, `helly_lines_r2_finset`, `helly_affineSubspaces`, `helly_linear_systems`, `helly_linear_systems_finset` |
| §6 Recalling Venn Diagrams (Theorem 2, figures & remark) | `Papers/arxiv_2604_01237/PlanarDisks.lean` | `SetsMeet`, `PlanarDisk`, `IsPlanarDisk`, `vennDisks_pairwise_meet_and_not_all_meet`, `PlanarDisk.setsMeet_trichotomy`, `minimalist_helly_family`, `minimalist_helly`, `minimalist_helly_nonvacuous`, `tetrahedralFace_three_inter_nonempty`, `tetrahedralFace_iInter_eq_empty`, `no_planar_disk_venn_matching_tetrahedron` |
| Paper umbrella | `Papers/arxiv_2604_01237.lean` | Public re-export of `LinearEquations` and `PlanarDisks` |
