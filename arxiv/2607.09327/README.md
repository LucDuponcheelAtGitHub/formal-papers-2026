# Subexponential Algorithm for High Multiplicity Fair Division of Mixed Instances via Stereometry

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of `arXiv:2607.09327` by Yuriy Dementiev, Fedor Pribytkov, and Danil Sagunov.

## Source & Attribution

- **Title**: *Subexponential Algorithm for High Multiplicity Fair Division of Mixed Instances via Stereometry*
- **Author(s)**: Yuriy Dementiev, Fedor Pribytkov, Danil Sagunov
- **Copyright**: Copyright © 2026 Yuriy Dementiev, Fedor Pribytkov, Danil Sagunov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.09327 (`arXiv:2607.09327v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

This formalization establishes all sound definitions, algorithms, complexity bounds, and 3D spherical-image geometry results from `arXiv:2607.09327` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), and commits unconditional `sorry`-free disproofs of four irreparably false key claims in the preprint (**Theorem 1**, **Section 6 Merging**, **Lemma 5**, and **Section 5 Balancedness**). Because **Lemma 2** (correctness of `ConstructEF`) and **Theorem 3** (`thm:algorithm`) depend directly on the refuted **Theorem 1**, those two downstream results are omitted.

## Module Structure

| Module | Source reference (`main.tex`) | Main contents |
| --- | --- | --- |
| `Papers.arxiv_2607_09327.Defs` | §2 (`main.tex:309-417`) | Bundles, valuations, feasibility, envy-freeness, `mergeAlloc`, `boundingBox`, `efPolyhedron` (`TauCeti.IsConvexPolyhedron`, `Cslib.Polyhedra.IsPolytope`), non-vacuity witness |
| `Papers.arxiv_2607_09327.ExhaustiveSearch` | §3.1 Algorithm 2 (`main.tex:595-626`) | `exhaustiveSearch` in `Cslib.Algorithms.Lean.TimeM`, soundness, completeness, `(K+1)^(3n)` runtime bound, witness |
| `Papers.arxiv_2607_09327.Complexity` | §3.2 (`main.tex:660-722`), §4 Lemma 6 (`main.tex:876-890`) | `lem_enum_complexity` (Lemma 6), `subexp_recurrence_bound`, `subexp_recurrence_bound_paper_params` |
| `Papers.arxiv_2607_09327.SphericalImage` | §5 Def. 1 (`main.tex:901-906`), §5 Thm. 7 (`main.tex:910-923`) | `unitSphere`, `sphericalImage`, geodesic arcs, `IsVertex`, `IsEdge`, `IsFacet`, `IsFaceDiagonal`, `facetNormal`, covering, spherical convexity, disjoint interiors, face-diagonal spherical images |
| `Papers.arxiv_2607_09327.PolytopeEdges` | §4 Lemma 5 (Prop. 5, `main.tex:836-837`), §5 Thm. 7 (`main.tex:910-923`) | `isEdge_exists_two_facets`, `thm_spherical` (Alexandrov's Theorem 7), `isEdge_of_subpolytope`, `not_isEdge_superpolytope_of_faceDiagonal` |
| `Papers.arxiv_2607_09327.SeparatorCurve` | §5 (`main.tex:927-991`) | `SeparatorCycle`, `gammaVertex`, `gammaArc`, `gammaCurve`, `gammaVertex_injective`, `gammaArc_inter_eq`, `lem_regular` (Lemma 8: `TauCeti.IsJordanCurve`) |
| `Papers.arxiv_2607_09327.SeparatorSeparation` | §5 (`main.tex:947, 993-1020`) | `gammaCurve_separates_sphere`, `lem_nocross` (Lemma 9), `lem_nocross_same_region`, `cube_separatorCycle_witness` |
| `Papers.arxiv_2607_09327.Refutations` | §3 Thm. 1 (`main.tex:424-443`), §6 (`main.tex:1047-1073`) | `not_merge_for_any_nontrivial_split`, `not_thm_main`, `cube_merging_counterexample` |
| `Papers.arxiv_2607_09327.RefutationsGeom` | §4 Lemma 5 (`main.tex:798-800, 824-839`), §5 (`main.tex:1022-1045`) | `not_thm_enumerate_length_bound`, `not_thm_enumerate_checkAllocation_large_n`, `not_divide_balanced`, `not_divide_balanced_paper_const` |
| `Papers.arxiv_2607_09327` | Barrel root | Re-exports all submodules above |

## Formalization Notes

1. **Theorem 1 (`thm:main`, `main.tex:424-443`, `arXiv:2607.09327`) and Section 6 Merging (`sec:merge`, `main.tex:1047-1073`, `arXiv:2607.09327`)**:
   - In `main.tex:1062`, the merging argument asserts that because `a_L` and `a_R` are not adjacent in `P'`, every face of `P'` adjacent to `H_R` belongs to an agent `s ∈ S` and "lies on the correct side of `H_L`". However, `X_L` being envy-free on `L` only guarantees that the single bundle point `x_s ∈ F_s` lies in the half-space `H_L⁻ = {x | ⟪v_L, x⟫ ≤ ⟪v_L, x_L⟫}`, not that the entire facet `F_s` is contained in `H_L⁻`. Consequently, a point `x_R` on an adjacent facet `F_R` can satisfy `⟪v_s, x_R⟫ ≤ ⟪v_s, x_s⟫` for every `s ∈ S` while strictly violating `⟪v_L, x_R⟫ ≤ ⟪v_L, x_L⟫`.
   - `Papers.arxiv_2607_09327.cube_merging_counterexample` exhibits this exact mechanism on the 3D cube `P' = [0, 10]³` with 5 agents (`S = {0, 1, 2}`, `a_L = 3`, `a_R = 4`), where `X_L` and `X_R` are feasible and envy-free on `L` and `R` and agree on `S`, and the top-square cycle `C` produces the spherical curve `Γ = gammaCurve C = {w ∈ 𝕊² | |w₀| + |w₁| = w₂}` strictly separating `u_L` from `u_R` on `𝕊²`, yet agent `a_L` strictly envies `a_R` (`u_3(x_3) = 110 < 120 = u_3(x_4)`) in `X_L ∪ X_R`.
   - `Papers.arxiv_2607_09327.not_thm_main` (together with `Papers.arxiv_2607_09327.not_merge_for_any_nontrivial_split`) negates the literal statement unconditionally for every `C₁ : ℝ`, every `C₂ < 1`, and every threshold `N₀ : ℕ` on strictly positive, integer-valued, pairwise non-collinear valuations with a feasible strictly envy-free allocation `X`, even restricting `X_L, X_R` to feasible allocations. Using Pythagorean triples `(a_i, b_i, D)` on a circular cone for any `n ≥ 3`, every non-trivial split `L ∪ R = univ`, `L ∩ R = S` with `|L|, |R| < n` admits feasible EF sub-allocations `X_L` (lowering one bundle in `L \ S` by `1` in coordinate `2`) and `X_R` (moving one bundle in `R \ S` to the cone apex `(0, 0, 2MD)`) whose union fails envy-freeness.
   - Downstream results not formalized (depend on Theorem 1 / `thm:main`): **Lemma 2** (`main.tex:581-583`, correctness of `ConstructEF`) and **Theorem 3** (`thm:algorithm`, `main.tex:697-699`, existence of a subexponential algorithm for finding EF allocations).

2. **Lemma 5 (`thm:enumerate`, `main.tex:824-839`, and `CheckAllocation` `main.tex:798-800`, `arXiv:2607.09327`)**:
   - At `n = 1`, `P = [0, 2]³` is a 3D cube, whereas `√(8|A|) = √8 < 3`, so no simple cycle (`|C| ≥ 3`) satisfies the length bound `|C| ≤ √(8|A|)` (`Papers.arxiv_2607_09327.not_thm_enumerate_length_bound`).
   - For every `n ≥ 4`, identical valuations `v_i = (1, 1, 1)` and `x_i = (1, 1, 1)` yield the 3-simplex `efPolyhedron` `P = {x ≥ 0 | x₀ + x₁ + x₂ ≤ 3}` with only 4 vertices; any facet of `P` contains 3 of the 4 vertices and therefore intersects every simple cycle (`|C| ≥ 3`) in at least 2 vertices, violating the final `CheckAllocation` condition (`main.tex:798-800`) that `H_{4ℓ+1}` contains no vertex of `C` (`Papers.arxiv_2607_09327.not_thm_enumerate_checkAllocation_large_n`).

3. **Section 5 Balancedness (`main.tex:1022-1045`, `arXiv:2607.09327`)**:
   - In `main.tex:1026-1037`, the argument equates the number of agents `|A|` with the number of facets/vertices of the polyhedron `P` (using Miller's separator on the 1-skeleton of `P`). However, even for strictly positive, pairwise linearly independent integer valuations, up to `n - 3` agent half-spaces can be redundant at a single vertex of `P` (contributing no facet of `P` at all).
   - `Papers.arxiv_2607_09327.not_divide_balanced` (and its specialization `Papers.arxiv_2607_09327.not_divide_balanced_paper_const` to `C₂ = 11 / 12` for all `n ≥ 37`, including all `n > 1200`) places `n - 3` strictly positive, integer-valued, pairwise non-collinear agents inside a connected subcone of `s(v*)` disjoint from every possible chord of `Γ` on `P`, forcing all `n - 3` redundant agents into the same open region of `𝕊² \ Γ` for every separator cycle `C` on `P` and violating `|L|, |R| ≤ C₂ n` for every `C₂ < 1` and `n ≥ 3` with `3 < (1 - C₂) * n`.

4. **Proof detail in Lemma 8 (`lem:regular`, `main.tex:975`, `arXiv:2607.09327`) and Lemma 9 (`lem:nocross`, `main.tex:1006-1014`, `arXiv:2607.09327`)**:
   - The informal argument for Lemma 8 treats every edge of `Γ` as lying in the interior of some `s(v_i)`. When two consecutive steps of `C` are face diagonals of two facets `F₁, F₂` sharing an edge `e*` at `v_i`, the corresponding edge of `Γ` lies on the boundary geodesic `s(e*) = s(v_i) ∩ s(w)`. Both Lemma 8 (`Papers.arxiv_2607_09327.lem_regular`) and Lemma 9 (`Papers.arxiv_2607_09327.lem_nocross`, `Papers.arxiv_2607_09327.lem_nocross_same_region`) hold unconditionally and are proved in full generality by handling both interior and boundary-geodesic edges directly.

5. **External cited theorem and notation**:
   - **Theorem 4 (Miller, `thm:miller`, `main.tex:808-813`)** is a cited external theorem (Miller 1986) invoked in the preprint solely in the arguments for Lemma 5 and §5 Balancedness; no formalized result in this package depends on it.
   - In §2 (`main.tex:369`), the geometric description writes `u_i ∈ ℝ_{\ge 0}^3` even though the paper considers mixed instances (`v_i ∈ ℝ^3 \ {0}`). Our definitions accept arbitrary `v : α → Vec3`, and our counterexamples use strictly positive (or non-negative) pairwise non-collinear integer vectors so they apply to both goods-only and mixed instances.

## Upstream Dependencies Reused

- **`Mathlib`**: `EuclideanSpace`, `Metric.sphere`, `convexHull`, `Set.extremePoints`, `IsExposed`, `affineSpan`, `vectorSpan`, `OrthonormalBasis`, `stereographic'`, `Complex.orthonormalBasisOneI`, `intermediate_value_Icc`.
- **`TauCeti`**: `TauCeti.IsConvexPolyhedron`, `TauCeti.isConvexPolyhedron_setOf_forall`, `TauCeti.IsJordanCurve`, `TauCeti.isJordanCurve_image_Icc`, `TauCeti.filledHull`, `TauCeti.IsJordanCurve.isConnected_filledHull_sdiff`, `TauCeti.isConnected_compl_filledHull`.
- **`Cslib`**: `Cslib.Algorithms.Lean.TimeM` (exact runtime-instrumented monad used for Algorithm 2 `exhaustiveSearch`).
- **`CslibFrontier`**: `Cslib.Polyhedra.IsPolytope`, `Cslib.Polyhedra.IsPolytopeFace`, `Cslib.Polyhedra.IsPolytope.eq_convexHull_extremePoints`, `Cslib.Polyhedra.IsPolytopeFace.inter_affineSpan_eq`.
