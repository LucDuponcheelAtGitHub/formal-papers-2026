module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Alexa, "The Discrete Harmonic Center
   of a Quadrilateral", arXiv:2609.00917, https://arxiv.org/abs/2609.00917. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_00917.AlternativeCharacterizations
public import Papers.arxiv_2609_00917.BicentricMapping
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Hull

/-!
# Center Comparisons, Miquel Point, Degenerate Quadrilaterals, and Quadrilateral Bridges

Formalization of the quadrilateral discussion in Section 9, together with the convex-kernel,
canonical-parallelogram, and tangential-circumcenter-collinearity prose bridges from Sections 2,
7, and 8 of Marc Alexa's *"The Discrete Harmonic Center of a Quadrilateral"*
(`arXiv:2609.00917`):

* **Quadrilateral prose bridges**:
  - Convex kernel identity (`kernel_eq_interior_hull_of_isStrictlyPosConvex`): for any strictly
    positively convex quadrilateral, `kernel Q` coincides via `complexToPlane` with the interior
    of the convex hull `(Q.map complexToPlane).hull ℝ`.
  - Parallelogram similarity normalization
    (`IsParallelogram.exists_simAffineMap_canonicalParallelogram`): every parallelogram with
    distinct opposite corners `Q 0 ≠ Q 2` is the image of `canonicalParallelogram q` under a
    similarity `simAffineMap a b` sending `0` to `diagonalMidpoint Q`, with `q.im ≠ 0` iff
    `Q 1 ∉ line[ℝ, Q 0, Q 2]`.
  - Josefsson–Dalcín tangential quadrilateral characterization
    (`mem_line_fanCircumcenter_of_fixedPoint_mem_kernel`,
    `IsTangential.fanCircumsphere_tangent_and_collinear_circumcenter`,
    `IsTangential.fanCircumsphere_tangent_and_collinear_circumcenter_of_isStrictlyPosConvex`):
    for a tangential quadrilateral, opposite fan circumcircles formed with the incenter meet with
    tangency at the incenter, and opposite fan circumcenters are collinear with the incenter.
* **Center comparisons**: Diagonal intersection equals a discrete harmonic center iff the
  quadrilateral is a parallelogram (`fixedPoint_diagInter_imp_isParallelogram`,
  `fixedPoint_diagInter_imp_isParallelogram'`); strictly positively convex non-parallelogram
  kites where the vertex centroid (`vertexCentroidQuad`, `vertexCentroidQuad_optEnergy_min`) and
  area centroid (`areaCentroidQuad`, `areaCentroidQuad_optEnergy_min`) are the unique discrete
  harmonic centers; triangulation independence of the planar area centroid
  (`areaCentroid_eq_altDiag`).
* **Miquel point**: The midpoint of the two fixed points of the Möbius involution is
  `involutionMidpoint Q`, satisfying the root-average identity, spiral-similarity identities, and
  concyclicity with opposite-side intersections (`involutionMidpoint_eq_avg_fixedPoints`,
  `involutionMidpoint_spiral_similarity`, `miquel_concyclic_of_intersections`).
* **Edge collapse and straight-angle degeneracy**: Edge-collapse limit of the fixed-point
  quadratic (`involutionQuad_edgeCollapse_tendsto`), and an explicit convex-degenerate
  straight-angle quadrilateral (`straightAngleQuad`, `straightAngleQuad_isSimple`,
  `straightAngleQuad_optEnergy_min`) whose discrete harmonic center lies strictly in the kernel
  and uniquely minimizes `optEnergy` for non-affine corner data.

## Main declarations

* `Papers.arxiv_2609_00917.kernel_eq_interior_hull_of_isStrictlyPosConvex`,
  `Papers.arxiv_2609_00917.IsParallelogram.exists_simAffineMap_canonicalParallelogram`,
  `Papers.arxiv_2609_00917.mem_line_fanCircumcenter_of_fixedPoint_mem_kernel`,
  `Papers.arxiv_2609_00917.IsTangential.fanCircumsphere_tangent_and_collinear_circumcenter`.
* `Papers.arxiv_2609_00917.vertexCentroid`, `Papers.arxiv_2609_00917.areaCentroid`,
  `Papers.arxiv_2609_00917.areaCentroid_eq_altDiag`,
  `Papers.arxiv_2609_00917.fixedPoint_diagInter_imp_isParallelogram`,
  `Papers.arxiv_2609_00917.vertexCentroidQuad`,
  `Papers.arxiv_2609_00917.vertexCentroidQuad_optEnergy_min`,
  `Papers.arxiv_2609_00917.areaCentroidQuad`,
  `Papers.arxiv_2609_00917.areaCentroidQuad_optEnergy_min`.
* `Papers.arxiv_2609_00917.involutionMidpoint`,
  `Papers.arxiv_2609_00917.involutionMidpoint_eq_avg_fixedPoints`,
  `Papers.arxiv_2609_00917.involutionMidpoint_spiral_similarity`,
  `Papers.arxiv_2609_00917.miquel_concyclic_of_intersections`.
* `Papers.arxiv_2609_00917.involutionQuad_edgeCollapse_tendsto`,
  `Papers.arxiv_2609_00917.straightAngleQuad`,
  `Papers.arxiv_2609_00917.straightAngleQuad_isSimple`,
  `Papers.arxiv_2609_00917.straightAngleQuad_optEnergy_min`.

## Source correspondence

* `rippa_insertion.tex` (Section 2, line `107`): `kernel_eq_interior_hull_of_isStrictlyPosConvex`.
* `rippa_insertion.tex` (Section 7, line `589`):
  `IsParallelogram.exists_simAffineMap_canonicalParallelogram`.
* `rippa_insertion.tex` (Section 8, lines `795–797`, Remark 3):
  `mem_line_fanCircumcenter_of_fixedPoint_mem_kernel`,
  `IsTangential.fanCircumsphere_tangent_and_collinear_circumcenter`,
  `IsTangential.fanCircumsphere_tangent_and_collinear_circumcenter_of_isStrictlyPosConvex`.
* `rippa_insertion.tex` (Section 1, line `86`; Section 9, lines `885–887`): center-comparison
  theorems and kite witnesses, Miquel point midpoint and concyclicity, and edge-collapse and
  straight-angle quadrilateral limits.

## Formalization Notes

* **`rippa_insertion.tex` Section 1 (line `86`) and Section 9 (line `885`)**: The prose remarks
  state that the discrete harmonic center coincides with the vertex centroid, area centroid, or
  diagonal intersection only for parallelograms. Pointwise coincidence with the diagonal
  intersection indeed forces `Q` to be a parallelogram (`fixedPoint_diagInter_imp_isParallelogram`),
  and affine covariance fails outside parallelograms; however, pointwise coincidence with the
  vertex centroid or area centroid can occur on strictly positively convex non-parallelogram
  kites. Specifically, `vertexCentroidQuad` (`![17, 7i, -1, -7i]`) has discrete harmonic center
  equal to its vertex centroid `4` (`vertexCentroidQuad_optEnergy_min`), and `areaCentroidQuad`
  (`![2, √(13/3) i, -1, -√(13/3) i]`) has discrete harmonic center equal to its area centroid
  `1 / 3` (`areaCentroidQuad_optEnergy_min`).
-/

public section

open Complex EuclideanGeometry Matrix
open scoped Affine ComplexConjugate EuclideanGeometry InnerProductSpace MatrixGroups OnePoint

namespace Papers.arxiv_2609_00917

/-! ### Quadrilateral Bridges: Convex Kernel, Parallelograms, and Tangential Collinearity -/

private lemma mem_openEdgeHalfPlane_complexToPlane_iff (Q : Polygon ℂ 4) (z : ℂ) (k : Fin 4) :
    complexToPlane z ∈ (Q.map complexToPlane).openEdgeHalfPlane stdPlaneOrientation k ↔
      0 < triSignedArea Q z k := by
  have hrot : finRotate 4 k = k + 1 := by fin_cases k <;> rfl
  rw [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def, Polygon.map_apply, Polygon.map_apply,
    hrot, complexToPlane_vsub, complexToPlane_vsub, stdPlaneOrientation_areaForm_complexToPlane]
  have harea : (star (Q (k + 1) - Q k) * (z - Q k)).im = 2 * triSignedArea Q z k := by
    rw [two_mul_triSignedArea_eq]
    simp only [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.sub_re, Complex.sub_im]
    ring
  rw [harea]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma complexToPlane_mem_hull_of_mem_kernel {Q : Polygon ℂ 4} {w : ℂ}
    (hw : w ∈ kernel Q) : complexToPlane w ∈ (Q.map complexToPlane).hull ℝ := by
  have hA : ∀ k : Fin 4, 0 < 2 * triSignedArea Q w k := fun k ↦ by
    linarith [mem_kernel_iff.mp hw k]
  set D : ℝ := (star (Q 2 - Q 0) * (w - Q 0)).im
  have hcomb : ∃ c : Fin 4 → ℝ, (∀ k : Fin 4, 0 ≤ c k) ∧ (∑ k : Fin 4, c k = 1) ∧
      ∑ k : Fin 4, c k • Q k = w := by
    rcases le_or_gt 0 D with hD | hD
    · set a₀ := 2 * triSignedArea Q w 2
      set a₂ := 2 * triSignedArea Q w 3
      set S := a₀ + a₂ + D
      have hS_pos : 0 < S := by linarith [hA 2, hA 3]
      let c : Fin 4 → ℝ := ![a₀ / S, 0, a₂ / S, D / S]
      refine ⟨c, fun k ↦ ?_, ?_, ?_⟩
      · fin_cases k <;> dsimp [c] <;> positivity [le_of_lt (hA 2), le_of_lt (hA 3)]
      · rw [Fin.sum_univ_four]; dsimp [c]; field_simp [hS_pos.ne']; ring
      · rw [Fin.sum_univ_four]; dsimp [c]
        have hid : (a₀ : ℂ) * Q 0 + (a₂ : ℂ) * Q 2 + (D : ℂ) * Q 3 = (S : ℂ) * w := by
          dsimp [S, a₀, a₂, D]
          rw [two_mul_triSignedArea_eq, two_mul_triSignedArea_eq,
            show (2 : Fin 4) + 1 = 3 from rfl, show (3 : Fin 4) + 1 = 0 from rfl]
          apply Complex.ext <;>
          · simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
              Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im,
              Complex.sub_re, Complex.sub_im]
            ring
        have hmul : (S : ℂ)⁻¹ * ((a₀ : ℂ) * Q 0 + (a₂ : ℂ) * Q 2 + (D : ℂ) * Q 3) = w := by
          rw [hid, inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hS_pos.ne')]
        push_cast
        linear_combination hmul
    · set b₂ := 2 * triSignedArea Q w 0
      set b₀ := 2 * triSignedArea Q w 1
      set S := b₀ + (-D) + b₂
      have hS_pos : 0 < S := by linarith [hA 0, hA 1]
      let c : Fin 4 → ℝ := ![b₀ / S, (-D) / S, b₂ / S, 0]
      refine ⟨c, fun k ↦ ?_, ?_, ?_⟩
      · have hnD : 0 ≤ -D := by linarith
        fin_cases k <;> dsimp [c] <;> positivity [le_of_lt (hA 0), le_of_lt (hA 1)]
      · rw [Fin.sum_univ_four]; dsimp [c]; field_simp [hS_pos.ne']; ring
      · rw [Fin.sum_univ_four]; dsimp [c]
        have hid : (b₀ : ℂ) * Q 0 + ((-D : ℝ) : ℂ) * Q 1 + (b₂ : ℂ) * Q 2 = (S : ℂ) * w := by
          dsimp [S, b₀, b₂, D]
          rw [two_mul_triSignedArea_eq, two_mul_triSignedArea_eq,
            show (0 : Fin 4) + 1 = 1 from rfl, show (1 : Fin 4) + 1 = 2 from rfl]
          apply Complex.ext <;>
          · simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
              Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im,
              Complex.sub_re, Complex.sub_im]
            ring
        have hmul : (S : ℂ)⁻¹ * ((b₀ : ℂ) * Q 0 + ((-D : ℝ) : ℂ) * Q 1 + (b₂ : ℂ) * Q 2) = w := by
          rw [hid, inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hS_pos.ne')]
        push_cast at hmul ⊢
        linear_combination hmul
  obtain ⟨c, hc0, hc1, hcw⟩ := hcomb
  have hmap : complexToPlane w = ∑ k : Fin 4, c k • (Q.map complexToPlane) k := by
    rw [← hcw]
    ext i
    fin_cases i <;> simp [Fin.sum_univ_four, Complex.real_smul]
  rw [Polygon.hull_def, hmap]
  exact (convex_convexHull ℝ _).sum_mem (fun k _ ↦ hc0 k) (by simpa using hc1)
    (fun k _ ↦ subset_convexHull ℝ _ ⟨k, rfl⟩)

/-- For a strictly positively convex quadrilateral `Q`, a point `z : ℂ` lies in `kernel Q` if and
only if `complexToPlane z` lies in the interior of the convex hull `(Q.map complexToPlane).hull ℝ`.
-/
theorem kernel_eq_interior_hull_of_isStrictlyPosConvex {Q : Polygon ℂ 4}
    (hQ : (Q.map complexToPlane).IsStrictlyPosConvex stdPlaneOrientation) (z : ℂ) :
    z ∈ kernel Q ↔ complexToPlane z ∈ interior ((Q.map complexToPlane).hull ℝ) := by
  set poly := Q.map complexToPlane
  have hint_eq : interior (poly.hull ℝ) =
      ⋂ k : Fin 4, poly.openEdgeHalfPlane stdPlaneOrientation k := by
    refine Set.Subset.antisymm ?_ ?_
    · calc interior (poly.hull ℝ)
          ⊆ interior (⋂ k : Fin 4, poly.closedEdgeHalfPlane stdPlaneOrientation k) :=
            interior_mono (Polygon.hull_subset_iInter_closedEdgeHalfPlane hQ.isWeaklyPosConvex)
        _ = ⋂ k : Fin 4, interior (poly.closedEdgeHalfPlane stdPlaneOrientation k) :=
            interior_iInter_of_finite _
        _ = ⋂ k : Fin 4, poly.openEdgeHalfPlane stdPlaneOrientation k :=
            Set.iInter_congr fun k ↦ poly.interior_closedEdgeHalfPlane_eq_openEdgeHalfPlane
              stdPlaneOrientation (hQ.isWeaklyPosConvex.hasNondegenerateEdges k)
    · refine (isOpen_iInter_of_finite fun k ↦
        poly.isOpen_openEdgeHalfPlane stdPlaneOrientation k).subset_interior_iff.mpr ?_
      intro x hx
      let w : ℂ := complexPlaneEquiv.symm x
      have hw_eq : complexToPlane w = x := by
        simpa only [complexPlaneEquiv_apply] using complexPlaneEquiv.apply_symm_apply x
      have hw_ker : w ∈ kernel Q := by
        rw [mem_kernel_iff]
        intro k
        rw [← mem_openEdgeHalfPlane_complexToPlane_iff, hw_eq]
        exact Set.mem_iInter.mp hx k
      rw [← hw_eq]
      exact complexToPlane_mem_hull_of_mem_kernel hw_ker
  rw [hint_eq, Set.mem_iInter, mem_kernel_iff]
  exact forall_congr' fun k ↦ (mem_openEdgeHalfPlane_complexToPlane_iff Q z k).symm

private lemma line_param_of_mem_span_pair {z a b : ℂ} (hz : z ∈ line[ℝ, a, b]) :
    ∃ t : ℝ, z = ((1 - t : ℝ) : ℂ) * a + (t : ℂ) * b := by
  obtain ⟨t, ht⟩ := (vadd_left_mem_affineSpan_pair (k := ℝ)).mp (vsub_vadd z a ▸ hz)
  simp only [vsub_eq_sub, Complex.real_smul] at ht
  refine ⟨t, ?_⟩
  push_cast
  linear_combination -ht

/-- Every parallelogram `Q` with `Q 0 ≠ Q 2` is mapped from a canonical parallelogram
`canonicalParallelogram q = ![1, q, -1, -q]` by an orientation-preserving complex similarity
`simAffineMap a b` (`a ≠ 0`) sending `0` (the diagonal intersection of `canonicalParallelogram q`)
to `diagonalMidpoint Q`, with `q.im ≠ 0` iff `Q 1 ∉ line[ℝ, Q 0, Q 2]`. -/
theorem IsParallelogram.exists_simAffineMap_canonicalParallelogram {Q : Polygon ℂ 4}
    (hP : IsParallelogram Q) (h02 : Q 0 ≠ Q 2) :
    ∃ a b q : ℂ,
      a ≠ 0 ∧
      (canonicalParallelogram q).map (simAffineMap a b) = Q ∧
      simAffineMap a b 0 = diagonalMidpoint Q ∧
      diagonalMidpoint (canonicalParallelogram q) = 0 ∧
      (q.im ≠ 0 ↔ Q 1 ∉ line[ℝ, Q 0, Q 2]) := by
  let b : ℂ := diagonalMidpoint Q
  let a : ℂ := Q 0 - b
  let q : ℂ := (Q 1 - b) / a
  have hb : b = (Q 0 + Q 2) / 2 := by
    dsimp only [b]
    rw [diagonalMidpoint_def, midpoint_eq_smul_add, invOf_eq_inv, Complex.real_smul]
    push_cast
    ring
  have ha_eq : a = (Q 0 - Q 2) / 2 := by
    dsimp only [a]; rw [hb]; ring
  have ha : a ≠ 0 := by
    rw [ha_eq]
    exact div_ne_zero (sub_ne_zero.mpr h02) two_ne_zero
  have hP_eq : Q 0 + Q 2 = Q 1 + Q 3 := (isParallelogram_def Q).mp hP
  refine ⟨a, b, q, ha, ?_, ?_, ?_, ?_⟩
  · ext k
    rw [Polygon.map_apply, simAffineMap_apply]
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · rw [canonicalParallelogram_zero]; dsimp only [a]; ring
    · rw [canonicalParallelogram_one]; dsimp only [q]
      rw [mul_div_cancel₀ _ ha]; ring
    · rw [canonicalParallelogram_two]; dsimp only [a]; rw [hb]; ring
    · rw [canonicalParallelogram_three]; dsimp only [q]
      rw [mul_neg, mul_div_cancel₀ _ ha]; rw [hb]
      linear_combination hP_eq
  · rw [simAffineMap_apply, mul_zero, zero_add]
  · rw [diagonalMidpoint_def, canonicalParallelogram_zero, canonicalParallelogram_two,
      midpoint_eq_smul_add, add_neg_cancel, smul_zero]
  · refine not_congr ⟨fun hq0 ↦ ?_, fun hmem ↦ ?_⟩
    · set qr : ℝ := q.re
      have hqr : q = (qr : ℂ) := Complex.ext rfl (by simpa using hq0)
      have hQ1 : Q 1 = AffineMap.lineMap (Q 0) (Q 2) ((1 - qr) / 2) := by
        have hmul : Q 1 = a * q + b := by
          dsimp only [q]; rw [mul_div_cancel₀ _ ha]; ring
        rw [AffineMap.lineMap_apply_module, Complex.real_smul, Complex.real_smul, hmul, hqr,
          ha_eq, hb]
        push_cast
        ring
      rw [hQ1]
      exact AffineMap.lineMap_mem_affineSpan_pair _ _ _
    · obtain ⟨t, ht⟩ := line_param_of_mem_span_pair hmem
      have hq_real : q = ((1 - 2 * t : ℝ) : ℂ) := by
        dsimp only [q]
        rw [div_eq_iff ha, ht, hb, ha_eq]
        push_cast
        ring
      rw [hq_real, Complex.ofReal_im]

/-- At any fixed point `v ∈ kernel Q` of the Möbius involution of a simple quadrilateral `Q`, `v`
lies on the affine line connecting each pair of opposite fan circumcenters `fanCircumcenter Q v k`
and `fanCircumcenter Q v (k + 2)`. -/
theorem mem_line_fanCircumcenter_of_fixedPoint_mem_kernel {Q : Polygon ℂ 4}
    (hS : Q.IsSimple ℝ) {v : ℂ} (hvK : v ∈ kernel Q)
    (hfix : involutionGL hS.injective • (v : OnePoint ℂ) = v) (k : Fin 4) :
    v ∈ line[ℝ, fanCircumcenter Q v k, fanCircumcenter Q v (k + 2)] ∧
    complexToPlane v ∈
      line[ℝ, complexToPlane (fanCircumcenter Q v k),
        complexToPlane (fanCircumcenter Q v (k + 2))] := by
  have hAk_pos : 0 < triSignedArea Q v k := mem_kernel_iff.mp hvK k
  have hAk2_pos : 0 < triSignedArea Q v (k + 2) := mem_kernel_iff.mp hvK (k + 2)
  have hA : ∀ j : Fin 4, triSignedArea Q v j ≠ 0 := fun j ↦ (mem_kernel_iff.mp hvK j).ne'
  have hv_ne : ∀ j : Fin 4, Q j ≠ v := fun j hj ↦
    hA j (by rw [triSignedArea_def, spokeVec_def, hj, sub_self, star_zero, zero_mul,
      Complex.zero_im, mul_zero])
  have hP : IsParallelogram (invertedPolygon Q v) :=
    (involutionGL_fixedPoint_iff_isParallelogram_invertedPolygon hS.injective hv_ne).mp hfix
  set w := invertedCorner Q v
  have hP' : w 0 + w 2 = w 1 + w 3 := by
    have hp := (isParallelogram_def (invertedPolygon Q v)).mp hP
    simpa only [invertedPolygon_apply] using hp
  have hedge : w (k + 2 + 1) - w (k + 2) = -(w (k + 1) - w k) := by
    fin_cases k
    · change w 3 - w 2 = -(w 1 - w 0); linear_combination -hP'
    · change w 0 - w 3 = -(w 2 - w 1); linear_combination hP'
    · change w 1 - w 0 = -(w 3 - w 2); linear_combination -hP'
    · change w 2 - w 1 = -(w 0 - w 3); linear_combination hP'
  set ak := (star (w k) * w (k + 1)).im
  set ak2 := (star (w (k + 2)) * w (k + 2 + 1)).im
  have hak_neg : ak < 0 := by
    have h4 := four_mul_triSignedArea_eq_invertedCorner (hv_ne k) (hv_ne (k + 1))
    have hden_pos : 0 < ‖w k‖ ^ 2 * ‖w (k + 1)‖ ^ 2 := by
      have hwk : w k ≠ 0 := by
        rw [show w k = invertedCorner Q v k from rfl, invertedCorner_def]
        exact one_div_ne_zero (sub_ne_zero.mpr (hv_ne k))
      have hwk1 : w (k + 1) ≠ 0 := by
        rw [show w (k + 1) = invertedCorner Q v (k + 1) from rfl, invertedCorner_def]
        exact one_div_ne_zero (sub_ne_zero.mpr (hv_ne (k + 1)))
      positivity
    have hmul : 4 * triSignedArea Q v k * (‖w k‖ ^ 2 * ‖w (k + 1)‖ ^ 2) = -2 * ak := by
      rw [h4, div_mul_cancel₀ _ hden_pos.ne']
    nlinarith
  have hak2_neg : ak2 < 0 := by
    have h4 := four_mul_triSignedArea_eq_invertedCorner (hv_ne (k + 2)) (hv_ne (k + 2 + 1))
    have hden_pos : 0 < ‖w (k + 2)‖ ^ 2 * ‖w (k + 2 + 1)‖ ^ 2 := by
      have hwk : w (k + 2) ≠ 0 := by
        rw [show w (k + 2) = invertedCorner Q v (k + 2) from rfl, invertedCorner_def]
        exact one_div_ne_zero (sub_ne_zero.mpr (hv_ne (k + 2)))
      have hwk1 : w (k + 2 + 1) ≠ 0 := by
        rw [show w (k + 2 + 1) = invertedCorner Q v (k + 2 + 1) from rfl, invertedCorner_def]
        exact one_div_ne_zero (sub_ne_zero.mpr (hv_ne (k + 2 + 1)))
      positivity
    have hmul :
        4 * triSignedArea Q v (k + 2) * (‖w (k + 2)‖ ^ 2 * ‖w (k + 2 + 1)‖ ^ 2) = -2 * ak2 := by
      rw [h4, div_mul_cancel₀ _ hden_pos.ne']
    nlinarith
  have hak_c : (ak : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hak_neg.ne
  have hak2_c : (ak2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hak2_neg.ne
  have hratio : fanCircumcenterOffset Q v (k + 2) =
      ((-ak / ak2 : ℝ) : ℂ) * fanCircumcenterOffset Q v k := by
    rw [fanCircumcenterOffset_eq_invertedCorner (hA k),
      fanCircumcenterOffset_eq_invertedCorner (hA (k + 2))]
    change Complex.I * star (w (k + 2 + 1) - w (k + 2)) / (2 * (ak2 : ℂ)) =
      ((-ak / ak2 : ℝ) : ℂ) * (Complex.I * star (w (k + 1) - w k) / (2 * (ak : ℂ)))
    rw [hedge, star_neg]
    push_cast
    field_simp [hak_c, hak2_c]
  let r : ℝ := -ak / ak2
  have hratio' : fanCircumcenterOffset Q v (k + 2) = (r : ℂ) * fanCircumcenterOffset Q v k :=
    hratio
  have hr_neg : r < 0 := div_neg_of_pos_of_neg (by linarith) hak2_neg
  have h1r : 1 - r ≠ 0 := by linarith
  let t : ℝ := 1 / (1 - r)
  have hv_line : AffineMap.lineMap (fanCircumcenter Q v k) (fanCircumcenter Q v (k + 2)) t = v := by
    rw [AffineMap.lineMap_apply_module, fanCircumcenter_def, fanCircumcenter_def, hratio',
      Complex.real_smul, Complex.real_smul]
    dsimp only [t]
    push_cast
    have h1r_c : (1 : ℂ) - (r : ℂ) ≠ 0 := by exact_mod_cast h1r
    field_simp [h1r_c]
    ring
  have hmem_c : v ∈ line[ℝ, fanCircumcenter Q v k, fanCircumcenter Q v (k + 2)] :=
    Set.mem_of_eq_of_mem hv_line.symm
      (AffineMap.lineMap_mem_affineSpan_pair t
        (fanCircumcenter Q v k) (fanCircumcenter Q v (k + 2)))
  refine ⟨hmem_c, ?_⟩
  have hlm : ∀ a b : ℂ,
      AffineMap.lineMap (complexToPlane a) (complexToPlane b) t =
        complexToPlane (AffineMap.lineMap a b t) := fun a b ↦ by
    ext i
    fin_cases i <;> simp [AffineMap.lineMap_apply_module, Complex.real_smul]
  have hv_plane : AffineMap.lineMap (complexToPlane (fanCircumcenter Q v k))
      (complexToPlane (fanCircumcenter Q v (k + 2))) t = complexToPlane v := by
    rw [hlm, hv_line]
  exact Set.mem_of_eq_of_mem hv_plane.symm
    (AffineMap.lineMap_mem_affineSpan_pair t
      (complexToPlane (fanCircumcenter Q v k))
      (complexToPlane (fanCircumcenter Q v (k + 2))))

/-- Josefsson–Dalcín characterization for a simple tangential quadrilateral `Q` with incenter `c`
and distinct consecutive unit edge directions: opposite fan circumcircles formed with `c` meet with
tangency at `complexToPlane c`, and opposite fan circumcenters are collinear with `c`. -/
theorem IsTangential.fanCircumsphere_tangent_and_collinear_circumcenter
    {Q : Polygon ℂ 4} {c : ℂ} {r : ℝ} (hS : Q.IsSimple ℝ) (hT : IsTangential Q c r)
    (hdir : ∀ k : Fin 4, unitEdgeDir Q k ≠ unitEdgeDir Q (k - 1)) :
    (∃ L₀₂ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)),
      Module.finrank ℝ L₀₂.direction = 1 ∧
      (fanCircumsphere Q c 0).IsTangentAt (complexToPlane c) L₀₂ ∧
      (fanCircumsphere Q c 2).IsTangentAt (complexToPlane c) L₀₂) ∧
    (∃ L₁₃ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)),
      Module.finrank ℝ L₁₃.direction = 1 ∧
      (fanCircumsphere Q c 1).IsTangentAt (complexToPlane c) L₁₃ ∧
      (fanCircumsphere Q c 3).IsTangentAt (complexToPlane c) L₁₃) ∧
    c ∈ line[ℝ, fanCircumcenter Q c 0, fanCircumcenter Q c 2] ∧
    c ∈ line[ℝ, fanCircumcenter Q c 1, fanCircumcenter Q c 3] ∧
    complexToPlane c ∈
      line[ℝ, complexToPlane (fanCircumcenter Q c 0), complexToPlane (fanCircumcenter Q c 2)] ∧
    complexToPlane c ∈
      line[ℝ, complexToPlane (fanCircumcenter Q c 1), complexToPlane (fanCircumcenter Q c 3)] := by
  have hcK : c ∈ kernel Q := hT.mem_kernel
  have hA : ∀ k : Fin 4, triSignedArea Q c k ≠ 0 := fun k ↦ (mem_kernel_iff.mp hcK k).ne'
  have hfix : involutionGL hS.injective • (c : OnePoint ℂ) = c :=
    hT.involutionGL_fixedPoint hS.injective hdir
  obtain ⟨ht02, ht13, -⟩ := isSimple_fixedPoint_fanCircumsphere_tangent hS hfix hA
  obtain ⟨hl02, hpl02⟩ := mem_line_fanCircumcenter_of_fixedPoint_mem_kernel hS hcK hfix 0
  obtain ⟨hl13, hpl13⟩ := mem_line_fanCircumcenter_of_fixedPoint_mem_kernel hS hcK hfix 1
  exact ⟨ht02, ht13, hl02, hl13, hpl02, hpl13⟩

/-- Strictly positively convex tangential quadrilateral specialization of
`IsTangential.fanCircumsphere_tangent_and_collinear_circumcenter`, deriving simplicity and
non-collinearity of consecutive edges automatically from strict positive convexity. -/
theorem IsTangential.fanCircumsphere_tangent_and_collinear_circumcenter_of_isStrictlyPosConvex
    {Q : Polygon ℂ 4} {c : ℂ} {r : ℝ}
    (hConv : (Q.map complexToPlane).IsStrictlyPosConvex stdPlaneOrientation)
    (hT : IsTangential Q c r) :
    (∃ L₀₂ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)),
      Module.finrank ℝ L₀₂.direction = 1 ∧
      (fanCircumsphere Q c 0).IsTangentAt (complexToPlane c) L₀₂ ∧
      (fanCircumsphere Q c 2).IsTangentAt (complexToPlane c) L₀₂) ∧
    (∃ L₁₃ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)),
      Module.finrank ℝ L₁₃.direction = 1 ∧
      (fanCircumsphere Q c 1).IsTangentAt (complexToPlane c) L₁₃ ∧
      (fanCircumsphere Q c 3).IsTangentAt (complexToPlane c) L₁₃) ∧
    c ∈ line[ℝ, fanCircumcenter Q c 0, fanCircumcenter Q c 2] ∧
    c ∈ line[ℝ, fanCircumcenter Q c 1, fanCircumcenter Q c 3] ∧
    complexToPlane c ∈
      line[ℝ, complexToPlane (fanCircumcenter Q c 0), complexToPlane (fanCircumcenter Q c 2)] ∧
    complexToPlane c ∈
      line[ℝ, complexToPlane (fanCircumcenter Q c 1), complexToPlane (fanCircumcenter Q c 3)] :=
  hT.fanCircumsphere_tangent_and_collinear_circumcenter
    ((Polygon.isSimple_map_iff complexToPlane_injective).mp hConv.isSimple)
    (fun k ↦ hT.unitEdgeDir_ne_prev_of_isStrictlyPosConvex hConv k)

/-! ### Center Comparisons: Diagonal Intersection, Vertex Centroid, and Area Centroid -/

/-- The vertex centroid `(Q 0 + Q 1 + Q 2 + Q 3) / 4` of a planar quadrilateral. -/
@[nolint defsWithUnderscore]
noncomputable def vertexCentroid (Q : Polygon ℂ 4) : ℂ :=
  (Q 0 + Q 1 + Q 2 + Q 3) / 4

/-- Definitional expansion of `vertexCentroid`. -/
theorem vertexCentroid_def (Q : Polygon ℂ 4) :
    vertexCentroid Q = (Q 0 + Q 1 + Q 2 + Q 3) / 4 := by rfl

/-- The planar area centroid of a quadrilateral `Q`, computed from the `(0, 2)` diagonal
triangulation. -/
@[nolint defsWithUnderscore]
noncomputable def areaCentroid (Q : Polygon ℂ 4) : ℂ :=
  let A₁ := (1 / 2 : ℝ) * (star (Q 1 - Q 0) * (Q 2 - Q 0)).im
  let A₂ := (1 / 2 : ℝ) * (star (Q 2 - Q 0) * (Q 3 - Q 0)).im
  ((A₁ : ℂ) * ((Q 0 + Q 1 + Q 2) / 3) + (A₂ : ℂ) * ((Q 0 + Q 2 + Q 3) / 3)) /
    ((A₁ + A₂ : ℝ) : ℂ)

/-- Definitional expansion of `areaCentroid`. -/
theorem areaCentroid_def (Q : Polygon ℂ 4) :
    areaCentroid Q =
      let A₁ := (1 / 2 : ℝ) * (star (Q 1 - Q 0) * (Q 2 - Q 0)).im
      let A₂ := (1 / 2 : ℝ) * (star (Q 2 - Q 0) * (Q 3 - Q 0)).im
      ((A₁ : ℂ) * ((Q 0 + Q 1 + Q 2) / 3) + (A₂ : ℂ) * ((Q 0 + Q 2 + Q 3) / 3)) /
        ((A₁ + A₂ : ℝ) : ℂ) := by rfl

/-- Triangulation independence of `areaCentroid` across the diagonals `(0, 2)` and `(1, 3)`. -/
theorem areaCentroid_eq_altDiag (Q : Polygon ℂ 4) :
    let B₁ := (1 / 2 : ℝ) * (star (Q 2 - Q 1) * (Q 3 - Q 1)).im
    let B₂ := (1 / 2 : ℝ) * (star (Q 3 - Q 1) * (Q 0 - Q 1)).im
    areaCentroid Q =
      ((B₁ : ℂ) * ((Q 1 + Q 2 + Q 3) / 3) + (B₂ : ℂ) * ((Q 1 + Q 3 + Q 0) / 3)) /
        ((B₁ + B₂ : ℝ) : ℂ) := by
  intro B₁ B₂
  rw [areaCentroid_def]
  dsimp only
  have hden : (1 / 2 : ℝ) * (star (Q 1 - Q 0) * (Q 2 - Q 0)).im +
      (1 / 2 : ℝ) * (star (Q 2 - Q 0) * (Q 3 - Q 0)).im = B₁ + B₂ := by
    dsimp only [B₁, B₂]
    simp only [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.sub_re, Complex.sub_im]
    ring
  have hdiv3 : ∀ w : ℂ, w / 3 = ((1 / 3 : ℝ) : ℂ) * w := fun w ↦ by push_cast; ring
  have hnum : (((1 / 2 : ℝ) * (star (Q 1 - Q 0) * (Q 2 - Q 0)).im : ℝ) : ℂ) *
        ((Q 0 + Q 1 + Q 2) / 3) +
      (((1 / 2 : ℝ) * (star (Q 2 - Q 0) * (Q 3 - Q 0)).im : ℝ) : ℂ) *
        ((Q 0 + Q 2 + Q 3) / 3) =
      ((B₁ : ℂ) * ((Q 1 + Q 2 + Q 3) / 3) + (B₂ : ℂ) * ((Q 1 + Q 3 + Q 0) / 3)) := by
    dsimp only [B₁, B₂]
    rw [hdiv3, hdiv3, hdiv3, hdiv3]
    apply Complex.ext <;>
    · simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re,
        Complex.conj_im, Complex.sub_re, Complex.sub_im]
      ring
  rw [hnum, hden]

/-- If the diagonal intersection `P` of a quadrilateral with non-parallel diagonals is a root of
the Coulomb rational function `coulombRational Q P = 0` away from the corners, then `Q` is a
parallelogram. -/
theorem fixedPoint_diagInter_imp_isParallelogram {Q : Polygon ℂ 4}
    (hdiag : (star (Q 2 - Q 0) * (Q 3 - Q 1)).im ≠ 0)
    {P : ℂ} (hP02 : P ∈ line[ℝ, Q 0, Q 2]) (hP13 : P ∈ line[ℝ, Q 1, Q 3])
    (hP_ne : ∀ k : Fin 4, P ≠ Q k) (hcoul : coulombRational Q P = 0) :
    IsParallelogram Q := by
  obtain ⟨t, ht⟩ := line_param_of_mem_span_pair hP02
  obtain ⟨s, hs⟩ := line_param_of_mem_span_pair hP13
  have hd02 : Q 2 - Q 0 ≠ 0 := fun h ↦ hdiag (by simp [h])
  have hd13 : Q 3 - Q 1 ≠ 0 := fun h ↦ hdiag (by simp [h])
  have hQ0_P : Q 0 - P = ((-t : ℝ) : ℂ) * (Q 2 - Q 0) := by rw [ht]; push_cast; ring
  have hQ2_P : Q 2 - P = ((1 - t : ℝ) : ℂ) * (Q 2 - Q 0) := by rw [ht]; push_cast; ring
  have hQ1_P : Q 1 - P = ((-s : ℝ) : ℂ) * (Q 3 - Q 1) := by rw [hs]; push_cast; ring
  have hQ3_P : Q 3 - P = ((1 - s : ℝ) : ℂ) * (Q 3 - Q 1) := by rw [hs]; push_cast; ring
  have ht0 : t ≠ 0 := fun h ↦ hP_ne 0 (by symm; rw [← sub_eq_zero, hQ0_P, h]; simp)
  have ht1 : 1 - t ≠ 0 := fun h ↦ hP_ne 2 (by symm; rw [← sub_eq_zero, hQ2_P, h]; simp)
  have hs0 : s ≠ 0 := fun h ↦ hP_ne 1 (by symm; rw [← sub_eq_zero, hQ1_P, h]; simp)
  have hs1 : 1 - s ≠ 0 := fun h ↦ hP_ne 3 (by symm; rw [← sub_eq_zero, hQ3_P, h]; simp)
  rw [coulombRational_def, Fin.sum_univ_four] at hcoul
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl] at hcoul
  norm_num at hcoul
  rw [hQ0_P, hQ1_P, hQ2_P, hQ3_P] at hcoul
  have hre_eq : ((-1 / t + 1 / (1 - t) : ℝ) : ℂ) * (Q 3 - Q 1) =
      ((-1 / s + 1 / (1 - s) : ℝ) : ℂ) * (Q 2 - Q 0) := by
    have hmul := congrArg (· * ((Q 2 - Q 0) * (Q 3 - Q 1))) hcoul
    rw [zero_mul] at hmul
    have ht0' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0
    have hs0' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs0
    have ht1' : (1 : ℂ) - (t : ℂ) ≠ 0 := by exact_mod_cast ht1
    have hs1' : (1 : ℂ) - (s : ℂ) ≠ 0 := by exact_mod_cast hs1
    push_cast at hmul ⊢
    field_simp [hd02, hd13, ht0', ht1', hs0', hs1'] at hmul ⊢
    linear_combination hmul
  have ht_half : t = 1 / 2 := by
    have him := congrArg (fun w ↦ (star (Q 2 - Q 0) * w).im) hre_eq
    have hL : (star (Q 2 - Q 0) * (((-1 / t + 1 / (1 - t) : ℝ) : ℂ) * (Q 3 - Q 1))).im =
        (-1 / t + 1 / (1 - t)) * (star (Q 2 - Q 0) * (Q 3 - Q 1)).im := by
      rw [show star (Q 2 - Q 0) * (((-1 / t + 1 / (1 - t) : ℝ) : ℂ) * (Q 3 - Q 1)) =
        ((-1 / t + 1 / (1 - t) : ℝ) : ℂ) * (star (Q 2 - Q 0) * (Q 3 - Q 1)) by ring,
        Complex.im_ofReal_mul]
    have hR : (star (Q 2 - Q 0) * (((-1 / s + 1 / (1 - s) : ℝ) : ℂ) * (Q 2 - Q 0))).im = 0 := by
      rw [show star (Q 2 - Q 0) * (((-1 / s + 1 / (1 - s) : ℝ) : ℂ) * (Q 2 - Q 0)) =
        ((-1 / s + 1 / (1 - s) : ℝ) : ℂ) * (star (Q 2 - Q 0) * (Q 2 - Q 0)) by ring,
        Complex.im_ofReal_mul, show (star (Q 2 - Q 0) * (Q 2 - Q 0)).im = 0 by
          simp [Complex.mul_im]; ring, mul_zero]
    rw [hL, hR] at him
    have htf : -1 / t + 1 / (1 - t) = 0 := (mul_eq_zero.mp him).resolve_right hdiag
    field_simp [ht0, ht1] at htf
    linarith
  have hs_half : s = 1 / 2 := by
    have him := congrArg (fun w ↦ (star (Q 3 - Q 1) * w).im) hre_eq
    have hL : (star (Q 3 - Q 1) * (((-1 / t + 1 / (1 - t) : ℝ) : ℂ) * (Q 3 - Q 1))).im = 0 := by
      rw [show star (Q 3 - Q 1) * (((-1 / t + 1 / (1 - t) : ℝ) : ℂ) * (Q 3 - Q 1)) =
        ((-1 / t + 1 / (1 - t) : ℝ) : ℂ) * (star (Q 3 - Q 1) * (Q 3 - Q 1)) by ring,
        Complex.im_ofReal_mul, show (star (Q 3 - Q 1) * (Q 3 - Q 1)).im = 0 by
          simp [Complex.mul_im]; ring, mul_zero]
    have hR : (star (Q 3 - Q 1) * (((-1 / s + 1 / (1 - s) : ℝ) : ℂ) * (Q 2 - Q 0))).im =
        (-1 / s + 1 / (1 - s)) * (star (Q 3 - Q 1) * (Q 2 - Q 0)).im := by
      rw [show star (Q 3 - Q 1) * (((-1 / s + 1 / (1 - s) : ℝ) : ℂ) * (Q 2 - Q 0)) =
        ((-1 / s + 1 / (1 - s) : ℝ) : ℂ) * (star (Q 3 - Q 1) * (Q 2 - Q 0)) by ring,
        Complex.im_ofReal_mul]
    have hdiag' : (star (Q 3 - Q 1) * (Q 2 - Q 0)).im ≠ 0 := by
      intro h; apply hdiag
      rw [← neg_eq_zero]
      convert h using 1
      simp only [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
    rw [hL, hR] at him
    have hsf : -1 / s + 1 / (1 - s) = 0 := (mul_eq_zero.mp him.symm).resolve_right hdiag'
    field_simp [hs0, hs1] at hsf
    linarith
  rw [isParallelogram_def]
  have hP1 : 2 * P = Q 0 + Q 2 := by rw [ht, ht_half]; push_cast; ring
  have hP2 : 2 * P = Q 1 + Q 3 := by rw [hs, hs_half]; push_cast; ring
  exact hP1.symm.trans hP2

/-- Version of `fixedPoint_diagInter_imp_isParallelogram` stated directly in terms of fixed points
of `involutionGL`. -/
theorem fixedPoint_diagInter_imp_isParallelogram' {Q : Polygon ℂ 4} (hQ : Function.Injective Q)
    (hdiag : (star (Q 2 - Q 0) * (Q 3 - Q 1)).im ≠ 0)
    {P : ℂ} (hP02 : P ∈ line[ℝ, Q 0, Q 2]) (hP13 : P ∈ line[ℝ, Q 1, Q 3])
    (hfix : involutionGL hQ • (P : OnePoint ℂ) = P) : IsParallelogram Q :=
  fixedPoint_diagInter_imp_isParallelogram hdiag hP02 hP13
    (fun k ↦ ne_vertex_of_fixedPoint hQ hfix k)
    (coulombRational_eq_zero_of_fixedPoint hQ hfix)

/-- A strictly positively convex non-parallelogram kite `![17, 7i, -1, -7i]` whose discrete
harmonic center coincides with its vertex centroid `4`. -/
@[nolint defsWithUnderscore]
noncomputable def vertexCentroidQuad : Polygon ℂ 4 :=
  ⟨![17, 7 * Complex.I, -1, -7 * Complex.I]⟩

/-- Definitional expansion of `vertexCentroidQuad`. -/
theorem vertexCentroidQuad_def :
    vertexCentroidQuad = ⟨![17, 7 * Complex.I, -1, -7 * Complex.I]⟩ := by rfl

/-- Zeroth vertex of `vertexCentroidQuad`. -/
@[simp] theorem vertexCentroidQuad_zero : vertexCentroidQuad 0 = 17 := by rfl

/-- First vertex of `vertexCentroidQuad`. -/
@[simp] theorem vertexCentroidQuad_one : vertexCentroidQuad 1 = 7 * Complex.I := by rfl

/-- Second vertex of `vertexCentroidQuad`. -/
@[simp] theorem vertexCentroidQuad_two : vertexCentroidQuad 2 = -1 := by rfl

/-- Third vertex of `vertexCentroidQuad`. -/
@[simp] theorem vertexCentroidQuad_three : vertexCentroidQuad 3 = -7 * Complex.I := by rfl

/-- `vertexCentroidQuad` is strictly positively convex in the Euclidean plane. -/
theorem vertexCentroidQuad_isStrictlyPosConvex :
    (vertexCentroidQuad.map complexToPlane).IsStrictlyPosConvex stdPlaneOrientation := by
  have hfin : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide
  rw [isStrictlyPosConvex_complexToPlane_iff]
  intro i k hki hkr
  rcases hfin i with rfl | rfl | rfl | rfl <;> rcases hfin k with rfl | rfl | rfl | rfl
  all_goals try exact absurd rfl hki
  all_goals try exact absurd rfl hkr
  all_goals
    (simp only [show finRotate 4 0 = 1 from rfl, show finRotate 4 1 = 2 from rfl,
       show finRotate 4 2 = 3 from rfl, show finRotate 4 3 = 0 from rfl,
       vertexCentroidQuad_zero, vertexCentroidQuad_one, vertexCentroidQuad_two,
       vertexCentroidQuad_three]
     norm_num)

/-- `vertexCentroidQuad` is not a parallelogram. -/
theorem vertexCentroidQuad_not_isParallelogram : ¬ IsParallelogram vertexCentroidQuad := by
  rw [isParallelogram_def]
  intro h
  have hre := congrArg Complex.re h
  simp only [vertexCentroidQuad_zero, vertexCentroidQuad_one, vertexCentroidQuad_two,
    vertexCentroidQuad_three, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.neg_re] at hre
  norm_num at hre

/-- The vertex centroid of `vertexCentroidQuad` equals `4`. -/
theorem vertexCentroid_vertexCentroidQuad : vertexCentroid vertexCentroidQuad = 4 := by
  rw [vertexCentroid_def, vertexCentroidQuad_zero, vertexCentroidQuad_one, vertexCentroidQuad_two,
    vertexCentroidQuad_three]
  ring

private lemma mem_kernel_of_cases {Q : Polygon ℂ 4} {z : ℂ}
    (h0 : 0 < (star (Q 0 - z) * (Q 1 - z)).im)
    (h1 : 0 < (star (Q 1 - z) * (Q 2 - z)).im)
    (h2 : 0 < (star (Q 2 - z) * (Q 3 - z)).im)
    (h3 : 0 < (star (Q 3 - z) * (Q 0 - z)).im) : z ∈ kernel Q := by
  rw [mem_kernel_iff]
  intro k
  fin_cases k <;> rw [triSignedArea_def, spokeVec_def, spokeVec_def]
  · exact mul_pos (by norm_num) h0
  · exact mul_pos (by norm_num) h1
  · exact mul_pos (by norm_num) h2
  · exact mul_pos (by norm_num) h3

/-- The vertex centroid `4` lies in `kernel vertexCentroidQuad`. -/
theorem four_mem_kernel_vertexCentroidQuad : (4 : ℂ) ∈ kernel vertexCentroidQuad := by
  apply mem_kernel_of_cases <;>
  · simp only [vertexCentroidQuad_zero, vertexCentroidQuad_one, vertexCentroidQuad_two,
      vertexCentroidQuad_three, Complex.mul_im]
    norm_num

/-- `coulombRational vertexCentroidQuad 4 = 0`. -/
theorem coulombRational_vertexCentroidQuad : coulombRational vertexCentroidQuad 4 = 0 := by
  rw [coulombRational_def, Fin.sum_univ_four]
  simp only [vertexCentroidQuad_zero, vertexCentroidQuad_one, vertexCentroidQuad_two,
    vertexCentroidQuad_three, Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 4).val = 3 from rfl]
  norm_num
  apply Complex.ext <;>
  · simp [Complex.div_re, Complex.div_im, Complex.normSq_apply]; norm_num

/-- On the strictly positively convex non-parallelogram `vertexCentroidQuad`, the vertex centroid
`4` lies in the kernel and minimizes `optEnergy` for every boundary datum (uniquely for non-affine
data). -/
theorem vertexCentroidQuad_optEnergy_min :
    (vertexCentroidQuad.map complexToPlane).IsStrictlyPosConvex stdPlaneOrientation ∧
    ¬ IsParallelogram vertexCentroidQuad ∧
    vertexCentroid vertexCentroidQuad = 4 ∧
    (4 : ℂ) ∈ kernel vertexCentroidQuad ∧
    (∀ f : Fin 4 → ℝ,
      IsMinOn (fun z ↦ optEnergy vertexCentroidQuad z f) (kernel vertexCentroidQuad) 4) ∧
    (∀ f : Fin 4 → ℝ, ¬ isAffineData vertexCentroidQuad f → ∀ z ∈ kernel vertexCentroidQuad,
      IsMinOn (fun w ↦ optEnergy vertexCentroidQuad w f) (kernel vertexCentroidQuad) z →
      z = 4) := by
  have hS : vertexCentroidQuad.IsSimple ℝ :=
    (Polygon.isSimple_map_iff complexToPlane_injective).mp
      vertexCentroidQuad_isStrictlyPosConvex.isSimple
  have hne : ∀ k : Fin 4, (4 : ℂ) ≠ vertexCentroidQuad k := fun k hk ↦ by
    fin_cases k <;>
    · have hre := congrArg Complex.re hk
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, vertexCentroidQuad_zero,
        vertexCentroidQuad_one, vertexCentroidQuad_two, vertexCentroidQuad_three, Complex.mul_re,
        Complex.I_re, Complex.I_im, Complex.neg_re] at hre
      norm_num at hre
  have hfix := (coulombRational_eq_zero_iff_fixedPoint hS.injective hne).mp
    coulombRational_vertexCentroidQuad
  have hmin : ∀ f : Fin 4 → ℝ,
      IsMinOn (fun z ↦ optEnergy vertexCentroidQuad z f) (kernel vertexCentroidQuad) 4 :=
    fun f _ hz ↦ optEnergy_min_of_fixedPoint_mem_kernel hS four_mem_kernel_vertexCentroidQuad
      hfix f hz
  exact ⟨vertexCentroidQuad_isStrictlyPosConvex, vertexCentroidQuad_not_isParallelogram,
    vertexCentroid_vertexCentroidQuad, four_mem_kernel_vertexCentroidQuad, hmin,
    fun f hnaff z hz hminz ↦ unique_min_optEnergy_of_nonAffine hnaff hz
      four_mem_kernel_vertexCentroidQuad hminz (hmin f)⟩

/-- A strictly positively convex non-parallelogram kite `![2, √(13/3) i, -1, -√(13/3) i]` whose
discrete harmonic center coincides with its area centroid `1 / 3`. -/
@[nolint defsWithUnderscore]
noncomputable def areaCentroidQuad : Polygon ℂ 4 :=
  ⟨![2, ((Real.sqrt (13 / 3) : ℝ) : ℂ) * Complex.I, -1,
     -((Real.sqrt (13 / 3) : ℝ) : ℂ) * Complex.I]⟩

/-- Definitional expansion of `areaCentroidQuad`. -/
theorem areaCentroidQuad_def :
    areaCentroidQuad =
      ⟨![2, ((Real.sqrt (13 / 3) : ℝ) : ℂ) * Complex.I, -1,
         -((Real.sqrt (13 / 3) : ℝ) : ℂ) * Complex.I]⟩ := by rfl

/-- Zeroth vertex of `areaCentroidQuad`. -/
@[simp] theorem areaCentroidQuad_zero : areaCentroidQuad 0 = 2 := by rfl

/-- First vertex of `areaCentroidQuad`. -/
@[simp] theorem areaCentroidQuad_one :
    areaCentroidQuad 1 = ((Real.sqrt (13 / 3) : ℝ) : ℂ) * Complex.I := by rfl

/-- Second vertex of `areaCentroidQuad`. -/
@[simp] theorem areaCentroidQuad_two : areaCentroidQuad 2 = -1 := by rfl

/-- Third vertex of `areaCentroidQuad`. -/
@[simp] theorem areaCentroidQuad_three :
    areaCentroidQuad 3 = -((Real.sqrt (13 / 3) : ℝ) : ℂ) * Complex.I := by rfl

/-- `areaCentroidQuad` is strictly positively convex in the Euclidean plane. -/
theorem areaCentroidQuad_isStrictlyPosConvex :
    (areaCentroidQuad.map complexToPlane).IsStrictlyPosConvex stdPlaneOrientation := by
  have hs_pos : 0 < Real.sqrt (13 / 3) := Real.sqrt_pos.mpr (by norm_num)
  have hfin : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide
  rw [isStrictlyPosConvex_complexToPlane_iff]
  intro i k hki hkr
  rcases hfin i with rfl | rfl | rfl | rfl <;> rcases hfin k with rfl | rfl | rfl | rfl
  all_goals try exact absurd rfl hki
  all_goals try exact absurd rfl hkr
  all_goals
    (simp only [show finRotate 4 0 = 1 from rfl, show finRotate 4 1 = 2 from rfl,
       show finRotate 4 2 = 3 from rfl, show finRotate 4 3 = 0 from rfl,
       areaCentroidQuad_zero, areaCentroidQuad_one, areaCentroidQuad_two,
       areaCentroidQuad_three]
     generalize Real.sqrt (13 / 3) = s at hs_pos ⊢
     simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
       Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.neg_re,
       Complex.neg_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]
     linarith)

/-- `areaCentroidQuad` is not a parallelogram. -/
theorem areaCentroidQuad_not_isParallelogram : ¬ IsParallelogram areaCentroidQuad := by
  rw [isParallelogram_def]
  intro h
  have hre := congrArg Complex.re h
  simp only [areaCentroidQuad_zero, areaCentroidQuad_one, areaCentroidQuad_two,
    areaCentroidQuad_three, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.neg_re, Complex.one_re, Complex.re_ofNat] at hre
  norm_num at hre

/-- The planar area centroid of `areaCentroidQuad` equals `1 / 3`. -/
theorem areaCentroid_areaCentroidQuad : areaCentroid areaCentroidQuad = 1 / 3 := by
  have hs_pos : 0 < Real.sqrt (13 / 3) := Real.sqrt_pos.mpr (by norm_num)
  rw [areaCentroid_def]
  dsimp only
  have hA1 : (1 / 2 : ℝ) * (star (areaCentroidQuad 1 - areaCentroidQuad 0) *
      (areaCentroidQuad 2 - areaCentroidQuad 0)).im = (3 / 2 : ℝ) * Real.sqrt (13 / 3) := by
    simp only [areaCentroidQuad_zero, areaCentroidQuad_one, areaCentroidQuad_two]
    generalize Real.sqrt (13 / 3) = s
    simp [Complex.mul_im]; ring
  have hA2 : (1 / 2 : ℝ) * (star (areaCentroidQuad 2 - areaCentroidQuad 0) *
      (areaCentroidQuad 3 - areaCentroidQuad 0)).im = (3 / 2 : ℝ) * Real.sqrt (13 / 3) := by
    simp only [areaCentroidQuad_zero, areaCentroidQuad_two, areaCentroidQuad_three]
    generalize Real.sqrt (13 / 3) = s
    simp [Complex.mul_im]; ring
  rw [hA1, hA2]
  have hden : (((3 / 2 : ℝ) * Real.sqrt (13 / 3) + (3 / 2 : ℝ) * Real.sqrt (13 / 3) : ℝ) : ℂ) ≠
      0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  rw [div_eq_iff hden]
  simp only [areaCentroidQuad_zero, areaCentroidQuad_one, areaCentroidQuad_two,
    areaCentroidQuad_three]
  generalize Real.sqrt (13 / 3) = s
  apply Complex.ext <;>
  · simp; ring

/-- The area centroid `1 / 3` lies in `kernel areaCentroidQuad`. -/
theorem one_third_mem_kernel_areaCentroidQuad : (1 / 3 : ℂ) ∈ kernel areaCentroidQuad := by
  have hs_pos : 0 < Real.sqrt (13 / 3) := Real.sqrt_pos.mpr (by norm_num)
  apply mem_kernel_of_cases <;>
  · simp only [areaCentroidQuad_zero, areaCentroidQuad_one, areaCentroidQuad_two,
      areaCentroidQuad_three]
    generalize Real.sqrt (13 / 3) = s at hs_pos ⊢
    simp [Complex.mul_im]
    linarith

/-- `coulombRational areaCentroidQuad (1 / 3) = 0`. -/
theorem coulombRational_areaCentroidQuad : coulombRational areaCentroidQuad (1 / 3) = 0 := by
  have hsq : Real.sqrt (13 / 3) ^ 2 = 13 / 3 := Real.sq_sqrt (by norm_num)
  rw [coulombRational_def, Fin.sum_univ_four]
  simp only [areaCentroidQuad_zero, areaCentroidQuad_one, areaCentroidQuad_two,
    areaCentroidQuad_three, Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 4).val = 3 from rfl]
  generalize Real.sqrt (13 / 3) = s at hsq ⊢
  norm_num
  have hs2 : 1 / 9 + s * s = 40 / 9 := by nlinarith
  apply Complex.ext
  · simp only [Complex.add_re, Complex.div_re, Complex.normSq_apply, Complex.sub_re,
      Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im,
      Complex.zero_re]
    norm_num
    rw [hs2]; norm_num
  · simp only [Complex.add_im, Complex.div_im, Complex.normSq_apply, Complex.sub_re,
      Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im,
      Complex.zero_im]
    norm_num
    ring

/-- On the strictly positively convex non-parallelogram `areaCentroidQuad`, the area centroid
`1 / 3` lies in the kernel and minimizes `optEnergy` for every boundary datum (uniquely for
non-affine data). -/
theorem areaCentroidQuad_optEnergy_min :
    (areaCentroidQuad.map complexToPlane).IsStrictlyPosConvex stdPlaneOrientation ∧
    ¬ IsParallelogram areaCentroidQuad ∧
    areaCentroid areaCentroidQuad = 1 / 3 ∧
    (1 / 3 : ℂ) ∈ kernel areaCentroidQuad ∧
    (∀ f : Fin 4 → ℝ,
      IsMinOn (fun z ↦ optEnergy areaCentroidQuad z f) (kernel areaCentroidQuad) (1 / 3)) ∧
    (∀ f : Fin 4 → ℝ, ¬ isAffineData areaCentroidQuad f → ∀ z ∈ kernel areaCentroidQuad,
      IsMinOn (fun w ↦ optEnergy areaCentroidQuad w f) (kernel areaCentroidQuad) z →
      z = 1 / 3) := by
  have hS : areaCentroidQuad.IsSimple ℝ :=
    (Polygon.isSimple_map_iff complexToPlane_injective).mp
      areaCentroidQuad_isStrictlyPosConvex.isSimple
  have hs_pos : 0 < Real.sqrt (13 / 3) := Real.sqrt_pos.mpr (by norm_num)
  have hne : ∀ k : Fin 4, (1 / 3 : ℂ) ≠ areaCentroidQuad k := fun k hk ↦ by
    fin_cases k
    · have hre := congrArg Complex.re hk; simp at hre; norm_num at hre
    · have him := congrArg Complex.im hk
      simp only [Fin.mk_one, areaCentroidQuad_one] at him
      generalize Real.sqrt (13 / 3) = s at hs_pos him
      simp at him; linarith
    · have hre := congrArg Complex.re hk; simp at hre; norm_num at hre
    · have him := congrArg Complex.im hk
      simp only [Fin.reduceFinMk, areaCentroidQuad_three] at him
      generalize Real.sqrt (13 / 3) = s at hs_pos him
      simp at him; linarith
  have hfix := (coulombRational_eq_zero_iff_fixedPoint hS.injective hne).mp
    coulombRational_areaCentroidQuad
  have hmin : ∀ f : Fin 4 → ℝ,
      IsMinOn (fun z ↦ optEnergy areaCentroidQuad z f) (kernel areaCentroidQuad) (1 / 3) :=
    fun f _ hz ↦ optEnergy_min_of_fixedPoint_mem_kernel hS one_third_mem_kernel_areaCentroidQuad
      hfix f hz
  exact ⟨areaCentroidQuad_isStrictlyPosConvex, areaCentroidQuad_not_isParallelogram,
    areaCentroid_areaCentroidQuad, one_third_mem_kernel_areaCentroidQuad, hmin,
    fun f hnaff z hz hminz ↦ unique_min_optEnergy_of_nonAffine hnaff hz
      one_third_mem_kernel_areaCentroidQuad hminz (hmin f)⟩

/-! ### Miquel Point, Spiral Similarity, and Opposite-Side Concyclicity -/

/-- The midpoint `(z₀ z₂ - z₁ z₃) / (z₀ + z₂ - z₁ - z₃)` of the two fixed points of the Möbius
involution of a non-parallelogram `Q`, coinciding with the Miquel point of its complete
quadrilateral. -/
@[nolint defsWithUnderscore]
noncomputable def involutionMidpoint (Q : Polygon ℂ 4) : ℂ :=
  (Q 0 * Q 2 - Q 1 * Q 3) / (Q 0 + Q 2 - Q 1 - Q 3)

/-- Definitional expansion of `involutionMidpoint`. -/
theorem involutionMidpoint_def (Q : Polygon ℂ 4) :
    involutionMidpoint Q = (Q 0 * Q 2 - Q 1 * Q 3) / (Q 0 + Q 2 - Q 1 - Q 3) := by rfl

/-- The midpoint `(z₁ + z₂) / 2` of the two distinct roots of `coulombRational Q` equals
`involutionMidpoint Q`. -/
theorem involutionMidpoint_eq_avg_fixedPoints {Q : Polygon ℂ 4}
    (hnp : Q 0 + Q 2 - Q 1 - Q 3 ≠ 0) {z₁ z₂ : ℂ} (hne : z₁ ≠ z₂)
    (hz₁ : ∀ k : Fin 4, z₁ ≠ Q k) (hz₂ : ∀ k : Fin 4, z₂ ≠ Q k)
    (h1 : coulombRational Q z₁ = 0) (h2 : coulombRational Q z₂ = 0) :
    (z₁ + z₂) / 2 = involutionMidpoint Q := by
  have hdiv : ∀ z : ℂ, (∀ k : Fin 4, z ≠ Q k) → coulombRational Q z = 0 →
      (Q 0 + Q 2 - Q 1 - Q 3) * z ^ 2 - 2 * (Q 0 * Q 2 - Q 1 * Q 3) * z +
        (Q 0 * Q 2 * (Q 1 + Q 3) - Q 1 * Q 3 * (Q 0 + Q 2)) = 0 := by
    intro z hzne hcz
    rw [coulombRational_eq_div hzne, div_eq_zero_iff] at hcz
    have hd_ne : (Q 0 - z) * (Q 1 - z) * (Q 2 - z) * (Q 3 - z) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_ <;>
        exact sub_ne_zero.mpr (hzne _).symm
    have hnum := hcz.resolve_right hd_ne
    rw [coulombNumer_def] at hnum
    linear_combination -hnum
  have hq1 := hdiv z₁ hz₁ h1
  have hq2 := hdiv z₂ hz₂ h2
  have hdiff : (z₁ - z₂) * ((Q 0 + Q 2 - Q 1 - Q 3) * (z₁ + z₂) -
      2 * (Q 0 * Q 2 - Q 1 * Q 3)) = 0 := by
    linear_combination hq1 - hq2
  have hlin := (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hne)
  rw [involutionMidpoint_def, div_eq_div_iff (two_ne_zero : (2 : ℂ) ≠ 0) hnp]
  linear_combination hlin

/-- Spiral similarity of the Miquel point `M = involutionMidpoint Q`: `M` is the center of the
direct spiral similarities mapping `Q 0 Q 1 ↦ Q 3 Q 2` and `Q 1 Q 2 ↦ Q 0 Q 3`. -/
theorem involutionMidpoint_spiral_similarity {Q : Polygon ℂ 4}
    (hnp : Q 0 + Q 2 - Q 1 - Q 3 ≠ 0)
    (hm1 : involutionMidpoint Q - Q 1 ≠ 0) (hm2 : involutionMidpoint Q - Q 2 ≠ 0)
    (h23 : Q 2 - Q 3 ≠ 0) :
    (involutionMidpoint Q - Q 0) / (involutionMidpoint Q - Q 1) =
      (involutionMidpoint Q - Q 3) / (involutionMidpoint Q - Q 2) ∧
    (involutionMidpoint Q - Q 1) / (involutionMidpoint Q - Q 2) =
      (Q 1 - Q 0) / (Q 2 - Q 3) := by
  set M := involutionMidpoint Q
  have hM : M * (Q 0 + Q 2 - Q 1 - Q 3) = Q 0 * Q 2 - Q 1 * Q 3 := by
    rw [show M = (Q 0 * Q 2 - Q 1 * Q 3) / (Q 0 + Q 2 - Q 1 - Q 3) from rfl,
      div_mul_cancel₀ _ hnp]
  constructor
  · rw [div_eq_div_iff hm1 hm2]
    linear_combination -hM
  · rw [div_eq_div_iff hm2 h23]
    linear_combination hM

/-- Opposite-side concyclicity of the Miquel point `M = involutionMidpoint Q`: if `E` lies on the
intersection of lines `(Q 0, Q 1)` and `(Q 2, Q 3)` away from the corners, then the cross ratios
of `(M, Q 1, Q 2, E)` and `(M, Q 0, Q 3, E)` are non-zero and purely real (establishing
concyclicity of the four points). -/
theorem miquel_concyclic_of_intersections {Q : Polygon ℂ 4}
    (hnp : Q 0 + Q 2 - Q 1 - Q 3 ≠ 0)
    (hm0 : involutionMidpoint Q - Q 0 ≠ 0) (hm1 : involutionMidpoint Q - Q 1 ≠ 0)
    (hm2 : involutionMidpoint Q - Q 2 ≠ 0) (hm3 : involutionMidpoint Q - Q 3 ≠ 0)
    {E : ℂ} (hE01 : E ∈ line[ℝ, Q 0, Q 1]) (hE23 : E ∈ line[ℝ, Q 2, Q 3])
    (hE_ne : ∀ k : Fin 4, E ≠ Q k) :
    let M := involutionMidpoint Q
    (((M - Q 1) * (E - Q 2)) / ((M - Q 2) * (E - Q 1)) ≠ 0 ∧
      (((M - Q 1) * (E - Q 2)) / ((M - Q 2) * (E - Q 1))).im = 0) ∧
    (((M - Q 0) * (E - Q 3)) / ((M - Q 3) * (E - Q 0)) ≠ 0 ∧
      (((M - Q 0) * (E - Q 3)) / ((M - Q 3) * (E - Q 0))).im = 0) := by
  intro M
  obtain ⟨t, ht⟩ := line_param_of_mem_span_pair hE01
  obtain ⟨s, hs⟩ := line_param_of_mem_span_pair hE23
  have hE_1 : E - Q 1 = ((t - 1 : ℝ) : ℂ) * (Q 1 - Q 0) := by rw [ht]; push_cast; ring
  have hE_0 : E - Q 0 = (t : ℂ) * (Q 1 - Q 0) := by rw [ht]; push_cast; ring
  have hE_2 : E - Q 2 = ((-s : ℝ) : ℂ) * (Q 2 - Q 3) := by rw [hs]; push_cast; ring
  have hE_3 : E - Q 3 = ((1 - s : ℝ) : ℂ) * (Q 2 - Q 3) := by rw [hs]; push_cast; ring
  have h10 : Q 1 - Q 0 ≠ 0 := fun h ↦
    hE_ne 0 (sub_eq_zero.mp (by rw [hE_0, h, mul_zero]))
  have h23 : Q 2 - Q 3 ≠ 0 := fun h ↦
    hE_ne 2 (sub_eq_zero.mp (by rw [hE_2, h, mul_zero]))
  have hEt1 : t - 1 ≠ 0 := fun h ↦
    hE_ne 1 (sub_eq_zero.mp (by rw [hE_1, h]; simp))
  have hEt0 : t ≠ 0 := fun h ↦
    hE_ne 0 (sub_eq_zero.mp (by rw [hE_0, h]; simp))
  have hM : M * (Q 0 + Q 2 - Q 1 - Q 3) = Q 0 * Q 2 - Q 1 * Q 3 := by
    rw [show M = involutionMidpoint Q from rfl, involutionMidpoint_def, div_mul_cancel₀ _ hnp]
  have hsim12 : (M - Q 1) / (M - Q 2) = (Q 1 - Q 0) / (Q 2 - Q 3) := by
    rw [div_eq_div_iff hm2 h23]
    linear_combination hM
  have hsim03 : (M - Q 0) / (M - Q 3) = (Q 1 - Q 0) / (Q 2 - Q 3) := by
    rw [div_eq_div_iff hm3 h23]
    linear_combination hM
  have hne1 : ((M - Q 1) * (E - Q 2)) / ((M - Q 2) * (E - Q 1)) ≠ 0 :=
    div_ne_zero (mul_ne_zero hm1 (sub_ne_zero.mpr (hE_ne 2)))
      (mul_ne_zero hm2 (sub_ne_zero.mpr (hE_ne 1)))
  have hne2 : ((M - Q 0) * (E - Q 3)) / ((M - Q 3) * (E - Q 0)) ≠ 0 :=
    div_ne_zero (mul_ne_zero hm0 (sub_ne_zero.mpr (hE_ne 3)))
      (mul_ne_zero hm3 (sub_ne_zero.mpr (hE_ne 0)))
  have hEt1_c : ((t - 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hEt1
  have hEt0_c : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hEt0
  have hcr1 : ((M - Q 1) * (E - Q 2)) / ((M - Q 2) * (E - Q 1)) =
      ((-s / (t - 1) : ℝ) : ℂ) := by
    rw [← div_mul_div_comm (M - Q 1) (M - Q 2) (E - Q 2) (E - Q 1), hsim12, hE_2, hE_1]
    push_cast
    field_simp [h10, h23, hEt1_c]
  have hcr2 : ((M - Q 0) * (E - Q 3)) / ((M - Q 3) * (E - Q 0)) =
      (((1 - s) / t : ℝ) : ℂ) := by
    rw [← div_mul_div_comm (M - Q 0) (M - Q 3) (E - Q 3) (E - Q 0), hsim03, hE_3, hE_0]
    push_cast
    field_simp [h10, h23, hEt0_c]
  exact ⟨⟨hne1, by rw [hcr1, Complex.ofReal_im]⟩, ⟨hne2, by rw [hcr2, Complex.ofReal_im]⟩⟩

/-! ### Edge Collapse and Straight-Angle Degeneracy -/

/-- Edge-collapse limit: as vertex `Q a 3` converges to vertex `Q₀ 0` (and `Q a 0..2 → Q₀ 0..2`
with `Q₀ 1 ≠ Q₀ 2`), any family `z a` solving the fixed-point quadratic of `Q a` converges to the
collapsed vertex `Q₀ 0`. -/
theorem involutionQuad_edgeCollapse_tendsto {α : Type*} {F : Filter α}
    (Q : α → Polygon ℂ 4) (Q₀ : Fin 3 → ℂ) (z : α → ℂ)
    (hQ0 : Filter.Tendsto (fun a ↦ Q a 0) F (nhds (Q₀ 0)))
    (hQ1 : Filter.Tendsto (fun a ↦ Q a 1) F (nhds (Q₀ 1)))
    (hQ2 : Filter.Tendsto (fun a ↦ Q a 2) F (nhds (Q₀ 2)))
    (hQ3 : Filter.Tendsto (fun a ↦ Q a 3) F (nhds (Q₀ 0)))
    (h12 : Q₀ 1 ≠ Q₀ 2)
    (hquad : ∀ᶠ a in F,
      ((Q a 1 - Q a 2) + (Q a 3 - Q a 0)) * (z a) ^ 2 -
        2 * (Q a 1 * (Q a 3 - Q a 0) + Q a 0 * (Q a 1 - Q a 2)) * z a +
        (Q a 1 * Q a 2 * (Q a 3 - Q a 0) + Q a 0 * Q a 3 * (Q a 1 - Q a 2)) = 0) :
    Filter.Tendsto z F (nhds (Q₀ 0)) := by
  let A : α → ℂ := fun a ↦ (Q a 1 - Q a 2) + (Q a 3 - Q a 0)
  let B : α → ℂ := fun a ↦ Q a 1 * (Q a 3 - Q a 0) + Q a 0 * (Q a 1 - Q a 2)
  let C : α → ℂ := fun a ↦ Q a 1 * Q a 2 * (Q a 3 - Q a 0) + Q a 0 * Q a 3 * (Q a 1 - Q a 2)
  let p := Q₀ 0
  let A₀ := Q₀ 1 - Q₀ 2
  have hA : Filter.Tendsto A F (nhds A₀) := by
    have := (hQ1.sub hQ2).add (hQ3.sub hQ0)
    simpa [A, A₀] using this
  have hB : Filter.Tendsto (fun a ↦ 2 * (B a - A a * p)) F (nhds 0) := by
    have ht : Filter.Tendsto (fun a ↦ 2 * (B a - A a * p)) F
        (nhds (2 * ((Q₀ 1 * (p - p) + p * A₀) - (A₀ + (p - p)) * p))) :=
      Filter.Tendsto.const_mul 2 (((hQ1.mul (hQ3.sub hQ0)).add (hQ0.mul (hQ1.sub hQ2))).sub
        (((hQ1.sub hQ2).add (hQ3.sub hQ0)).mul_const p))
    have h0 : (2 : ℂ) * ((Q₀ 1 * (p - p) + p * A₀) - (A₀ + (p - p)) * p) = 0 := by ring
    rwa [h0] at ht
  have hC : Filter.Tendsto (fun a ↦ C a - 2 * B a * p + A a * p ^ 2) F (nhds 0) := by
    have ht : Filter.Tendsto (fun a ↦ C a - 2 * B a * p + A a * p ^ 2) F
        (nhds ((Q₀ 1 * Q₀ 2 * (p - p) + p * p * A₀) -
          2 * (Q₀ 1 * (p - p) + p * A₀) * p + (A₀ + (p - p)) * p ^ 2)) :=
      ((((hQ1.mul hQ2).mul (hQ3.sub hQ0)).add ((hQ0.mul hQ3).mul (hQ1.sub hQ2))).sub
        ((Filter.Tendsto.const_mul 2 ((hQ1.mul (hQ3.sub hQ0)).add
          (hQ0.mul (hQ1.sub hQ2)))).mul_const p)).add
        (((hQ1.sub hQ2).add (hQ3.sub hQ0)).mul_const (p ^ 2))
    have h0 : (Q₀ 1 * Q₀ 2 * (p - p) + p * p * A₀) -
        2 * (Q₀ 1 * (p - p) + p * A₀) * p + (A₀ + (p - p)) * p ^ 2 = 0 := by ring
    rwa [h0] at ht
  set c : ℝ := ‖A₀‖ / 2
  have hA0_pos : 0 < ‖A₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h12)
  have hc_pos : 0 < c := by dsimp [c]; linarith
  have hA_lb : ∀ᶠ a in F, c ≤ ‖A a‖ := by
    have hc_lt : c < ‖A₀‖ := by dsimp [c]; linarith
    filter_upwards [(hA.norm).eventually (eventually_gt_nhds hc_lt)] with a ha
    exact ha.le
  have hbound : ∀ᶠ a in F, ‖z a - p‖ ^ 2 ≤
      (‖2 * (B a - A a * p)‖ * ‖z a - p‖ + ‖C a - 2 * B a * p + A a * p ^ 2‖) / c := by
    filter_upwards [hquad, hA_lb] with a ha hAa
    have hid : A a * (z a - p) ^ 2 =
        2 * (B a - A a * p) * (z a - p) - (C a - 2 * B a * p + A a * p ^ 2) := by
      linear_combination ha
    have hnorm : ‖A a‖ * ‖z a - p‖ ^ 2 ≤
        ‖2 * (B a - A a * p)‖ * ‖z a - p‖ + ‖C a - 2 * B a * p + A a * p ^ 2‖ := by
      calc ‖A a‖ * ‖z a - p‖ ^ 2
          = ‖A a * (z a - p) ^ 2‖ := by rw [norm_mul, norm_pow]
        _ = ‖2 * (B a - A a * p) * (z a - p) - (C a - 2 * B a * p + A a * p ^ 2)‖ := by rw [hid]
        _ ≤ ‖2 * (B a - A a * p) * (z a - p)‖ + ‖C a - 2 * B a * p + A a * p ^ 2‖ :=
            norm_sub_le _ _
        _ = ‖2 * (B a - A a * p)‖ * ‖z a - p‖ + ‖C a - 2 * B a * p + A a * p ^ 2‖ := by
            rw [norm_mul]
    rw [le_div_iff₀ hc_pos]
    nlinarith [sq_nonneg ‖z a - p‖]
  have hsmall : ∀ᶠ a in F, ‖2 * (B a - A a * p)‖ / c ≤ 1 / 2 := by
    have ht0 : Filter.Tendsto (fun a ↦ ‖2 * (B a - A a * p)‖ / c) F (nhds 0) := by
      simpa using hB.norm.div_const c
    filter_upwards [ht0.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with a ha
    exact ha.le
  have hCsmall : ∀ᶠ a in F, ‖C a - 2 * B a * p + A a * p ^ 2‖ / c ≤ 1 := by
    have ht0 : Filter.Tendsto (fun a ↦ ‖C a - 2 * B a * p + A a * p ^ 2‖ / c) F (nhds 0) := by
      simpa using hC.norm.div_const c
    filter_upwards [ht0.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1))] with a ha
    exact ha.le
  have hbdd : ∀ᶠ a in F, ‖z a - p‖ ≤ 2 := by
    filter_upwards [hbound, hsmall, hCsmall] with a hb hs hcs
    have hle : ‖z a - p‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖z a - p‖ + 1 := by
      calc ‖z a - p‖ ^ 2
          ≤ (‖2 * (B a - A a * p)‖ / c) * ‖z a - p‖ +
              ‖C a - 2 * B a * p + A a * p ^ 2‖ / c := by
              convert hb using 1; ring
        _ ≤ (1 / 2 : ℝ) * ‖z a - p‖ + 1 :=
            add_le_add (mul_le_mul_of_nonneg_right hs (norm_nonneg _)) hcs
    nlinarith [norm_nonneg (z a - p)]
  have hsq_tendsto : Filter.Tendsto (fun a ↦ ‖z a - p‖ ^ 2) F (nhds 0) := by
    have hrhs : Filter.Tendsto
        (fun a ↦ (‖2 * (B a - A a * p)‖ * 2 + ‖C a - 2 * B a * p + A a * p ^ 2‖) / c) F
        (nhds 0) := by
      simpa using ((hB.norm.mul_const 2).add hC.norm).div_const c
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs
      (Filter.Eventually.of_forall fun a ↦ sq_nonneg _) ?_
    filter_upwards [hbound, hbdd] with a ha hb
    have hnum_le : ‖2 * (B a - A a * p)‖ * ‖z a - p‖ + ‖C a - 2 * B a * p + A a * p ^ 2‖ ≤
        ‖2 * (B a - A a * p)‖ * 2 + ‖C a - 2 * B a * p + A a * p ^ 2‖ := by
      linarith [mul_le_mul_of_nonneg_left hb (norm_nonneg (2 * (B a - A a * p)))]
    exact ha.trans (div_le_div_of_nonneg_right hnum_le hc_pos.le)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa using hsq_tendsto.sqrt

/-- Convex-degenerate quadrilateral `![0, 4, 4 + 2i, 2 + i]` with interior angle `π` at vertex `3`
(the midpoint of vertices `2` and `0`). -/
@[nolint defsWithUnderscore]
noncomputable def straightAngleQuad : Polygon ℂ 4 :=
  ⟨![0, 4, 4 + 2 * Complex.I, 2 + Complex.I]⟩

/-- Definitional expansion of `straightAngleQuad`. -/
theorem straightAngleQuad_def :
    straightAngleQuad = ⟨![0, 4, 4 + 2 * Complex.I, 2 + Complex.I]⟩ := by rfl

/-- Zeroth vertex of `straightAngleQuad`. -/
@[simp] theorem straightAngleQuad_zero : straightAngleQuad 0 = 0 := by rfl

/-- First vertex of `straightAngleQuad`. -/
@[simp] theorem straightAngleQuad_one : straightAngleQuad 1 = 4 := by rfl

/-- Second vertex of `straightAngleQuad`. -/
@[simp] theorem straightAngleQuad_two : straightAngleQuad 2 = 4 + 2 * Complex.I := by rfl

/-- Third vertex of `straightAngleQuad`. -/
@[simp] theorem straightAngleQuad_three : straightAngleQuad 3 = 2 + Complex.I := by rfl

/-- `straightAngleQuad` has pairwise distinct vertices. -/
theorem straightAngleQuad_injective : Function.Injective straightAngleQuad := by
  have hfin : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide
  intro i j hij
  rcases hfin i with rfl | rfl | rfl | rfl <;> rcases hfin j with rfl | rfl | rfl | rfl
  all_goals try rfl
  all_goals
    (exfalso
     rw [Complex.ext_iff] at hij
     simp only [straightAngleQuad_zero, straightAngleQuad_one, straightAngleQuad_two,
       straightAngleQuad_three, Complex.zero_re, Complex.zero_im, Complex.add_re, Complex.add_im,
       Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.re_ofNat,
       Complex.im_ofNat] at hij
     norm_num at hij)

/-- Vertex `3` of `straightAngleQuad` is the midpoint of vertices `2` and `0` (interior angle `π`).
-/
theorem straightAngleQuad_vertex_three_midpoint :
    straightAngleQuad 3 =
      (1 / 2 : ℝ) • straightAngleQuad 2 + (1 / 2 : ℝ) • straightAngleQuad 0 := by
  rw [Complex.ext_iff]
  simp only [straightAngleQuad_zero, straightAngleQuad_two, straightAngleQuad_three,
    Complex.real_smul, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.zero_re,
    Complex.zero_im, Complex.re_ofNat, Complex.im_ofNat]
  norm_num

/-- `straightAngleQuad` is a simple polygon (`Polygon.IsSimple ℝ`). -/
theorem straightAngleQuad_isSimple : straightAngleQuad.IsSimple ℝ := by
  have hfin : ∀ y : Fin 4, y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 := by decide
  refine ⟨fun i ↦ straightAngleQuad_injective.ne (by fin_cases i <;> decide),
    fun i j x hij hxi hxj ↦ ?_⟩
  obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := hxi
  obtain ⟨t, ⟨ht0, ht1⟩, heq⟩ := hxj
  rw [AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module,
    Complex.real_smul, Complex.real_smul, Complex.real_smul, Complex.real_smul] at heq
  have hre := congrArg Complex.re heq
  have him := congrArg Complex.im heq
  rcases hfin i with rfl | rfl | rfl | rfl <;> rcases hfin j with rfl | rfl | rfl | rfl
  all_goals try exact absurd rfl hij
  all_goals
    simp only [show finRotate 4 0 = 1 from rfl, show finRotate 4 1 = 2 from rfl,
      show finRotate 4 2 = 3 from rfl, show finRotate 4 3 = 0 from rfl,
      straightAngleQuad_zero, straightAngleQuad_one, straightAngleQuad_two,
      straightAngleQuad_three, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, Complex.zero_re, Complex.zero_im, Complex.re_ofNat,
      Complex.im_ofNat] at hre him
  · left; refine ⟨rfl, ?_⟩
    rw [AffineMap.lineMap_apply_module, show s = 1 by linarith]; simp
  · exfalso; linarith
  · right; refine ⟨rfl, ?_⟩
    rw [AffineMap.lineMap_apply_module, show s = 0 by linarith]; simp
  · right; refine ⟨rfl, ?_⟩
    rw [AffineMap.lineMap_apply_module, show s = 0 by linarith]; simp
  · left; refine ⟨rfl, ?_⟩
    rw [AffineMap.lineMap_apply_module, show s = 1 by linarith]; simp
  · exfalso; linarith
  · exfalso; linarith
  · right; refine ⟨rfl, ?_⟩
    rw [AffineMap.lineMap_apply_module, show s = 0 by linarith]; simp
  · left; refine ⟨rfl, ?_⟩
    rw [AffineMap.lineMap_apply_module, show s = 1 by linarith]; simp
  · left; refine ⟨rfl, ?_⟩
    rw [AffineMap.lineMap_apply_module, show s = 1 by linarith]; simp
  · exfalso; linarith
  · right; refine ⟨rfl, ?_⟩
    rw [AffineMap.lineMap_apply_module, show s = 0 by linarith]; simp

/-- The point `14/5 + (2/5)i` lies strictly in `kernel straightAngleQuad`. -/
theorem straightAngleQuad_mem_kernel :
    ((14 / 5 : ℝ) : ℂ) + ((2 / 5 : ℝ) : ℂ) * Complex.I ∈ kernel straightAngleQuad := by
  apply mem_kernel_of_cases <;>
  · simp only [straightAngleQuad_zero, straightAngleQuad_one, straightAngleQuad_two,
      straightAngleQuad_three, Complex.mul_im]
    norm_num

/-- `coulombRational straightAngleQuad (14/5 + (2/5)i) = 0`. -/
theorem straightAngleQuad_coulombRational :
    coulombRational straightAngleQuad (((14 / 5 : ℝ) : ℂ) + ((2 / 5 : ℝ) : ℂ) * Complex.I) =
      0 := by
  rw [coulombRational_def, Fin.sum_univ_four]
  simp only [straightAngleQuad_zero, straightAngleQuad_one, straightAngleQuad_two,
    straightAngleQuad_three, Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 4).val = 3 from rfl]
  norm_num
  apply Complex.ext <;>
  · simp [Complex.div_re, Complex.div_im, Complex.normSq_apply]; norm_num

/-- On the convex-degenerate straight-angle quadrilateral `straightAngleQuad`, the fixed point
`14/5 + (2/5)i` lies strictly in the kernel and minimizes `optEnergy` for every boundary datum
(uniquely for non-affine data). -/
theorem straightAngleQuad_optEnergy_min :
    let zStar : ℂ := ((14 / 5 : ℝ) : ℂ) + ((2 / 5 : ℝ) : ℂ) * Complex.I
    straightAngleQuad.IsSimple ℝ ∧
    zStar ∈ kernel straightAngleQuad ∧
    coulombRational straightAngleQuad zStar = 0 ∧
    (∀ f : Fin 4 → ℝ, IsMinOn (fun z ↦ optEnergy straightAngleQuad z f)
      (kernel straightAngleQuad) zStar) ∧
    (∀ f : Fin 4 → ℝ, ¬ isAffineData straightAngleQuad f → ∀ z ∈ kernel straightAngleQuad,
      IsMinOn (fun w ↦ optEnergy straightAngleQuad w f) (kernel straightAngleQuad) z →
      z = zStar) := by
  intro zStar
  have hfin : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide
  have hne : ∀ k : Fin 4, zStar ≠ straightAngleQuad k := fun k hk ↦ by
    rcases hfin k with rfl | rfl | rfl | rfl <;>
    · have hre := congrArg Complex.re hk
      simp only [zStar, straightAngleQuad_zero, straightAngleQuad_one, straightAngleQuad_two,
        straightAngleQuad_three, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.zero_re, Complex.re_ofNat] at hre
      norm_num at hre
  have hfix := (coulombRational_eq_zero_iff_fixedPoint straightAngleQuad_isSimple.injective hne).mp
    straightAngleQuad_coulombRational
  have hmin : ∀ f : Fin 4 → ℝ,
      IsMinOn (fun z ↦ optEnergy straightAngleQuad z f) (kernel straightAngleQuad) zStar :=
    fun f _ hz ↦ optEnergy_min_of_fixedPoint_mem_kernel straightAngleQuad_isSimple
      straightAngleQuad_mem_kernel hfix f hz
  exact ⟨straightAngleQuad_isSimple, straightAngleQuad_mem_kernel,
    straightAngleQuad_coulombRational, hmin,
    fun f hnaff z hz hminz ↦ unique_min_optEnergy_of_nonAffine hnaff hz
      straightAngleQuad_mem_kernel hminz (hmin f)⟩

end Papers.arxiv_2609_00917
