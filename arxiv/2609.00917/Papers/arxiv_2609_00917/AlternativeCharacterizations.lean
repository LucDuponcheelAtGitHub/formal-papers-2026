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

public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Geometry.Euclidean.PerpBisector
public import Papers.arxiv_2609_00917.FanCircumcircles

import PaperLib.Geometry.Euclidean.RadicalAxis
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Dual Quadrilateral, Coulomb Potential, and Quadratic Hopf Differential

Formalization of the second half of Section 7 of Marc Alexa's *"The Discrete Harmonic Center of
a Quadrilateral"* (`arXiv:2609.00917`), building on
`Papers.arxiv_2609_00917.FanCircumcircles`:

* **Dual quadrilateral**: the dual quadrilateral `dualQuad` of fan circumcenters `o_k` with edges
  along the perpendicular bisectors of the spoke segments, unique diagonal intersection `D(z)` via
  `existsUnique_inter_of_not_parallel_finrank_two`, equivalence between opposite circumcircle
  tangency and `D(z) = z`, and proof that `D(v) = v` at every non-degenerate fixed point `v` of
  `σ` for a simple quadrilateral.
* **Coulomb potential, complex potential, and quadratic Hopf differential**: the real harmonic
  potential `Ψ(z)`, rational complex field `R(z)`, real Fréchet derivative and Wirtinger derivative
  `2 ∂_z Ψ = -R(z)`, identification of zeros of `R` with fixed points of `σ`, global and local
  holomorphic potentials `W(z)`, charge neutrality and pole residues, and exact double-zero/
  double-pole structure of `(dW)^2 = R^2(z) dz^2`.
* **Concrete non-vacuity witnesses**: `kiteQuad` (`![11, 2i, -1, -2i]` at `v = 1`) and
  `rhombusQuad` (`canonicalParallelogram (2i)` at `v = 0`).

## Main declarations

* `Papers.arxiv_2609_00917.dualQuad`,
  `Papers.arxiv_2609_00917.dualQuad_edgeSet_subset_perpBisector`,
  `Papers.arxiv_2609_00917.ProperDualDiags`,
  `Papers.arxiv_2609_00917.dualDiagInter`,
  `Papers.arxiv_2609_00917.fanCircumsphere_tangent_iff_dualDiagInter_eq`,
  `Papers.arxiv_2609_00917.isSimple_fixedPoint_dualDiagInter_eq`.
* `Papers.arxiv_2609_00917.coulombPotential`,
  `Papers.arxiv_2609_00917.coulombRational`,
  `Papers.arxiv_2609_00917.hasFDerivAt_coulombPotential`,
  `Papers.arxiv_2609_00917.coulombRational_eq_zero_iff_fixedPoint`,
  `Papers.arxiv_2609_00917.complexPotential`,
  `Papers.arxiv_2609_00917.localComplexPotential`,
  `Papers.arxiv_2609_00917.quadHopfDiff`,
  `Papers.arxiv_2609_00917.deriv_deriv_quadHopfDiff_ne_zero_of_fixedPoint`,
  `Papers.arxiv_2609_00917.tendsto_sub_sq_mul_quadHopfDiff`.
* `Papers.arxiv_2609_00917.kiteQuad`, `Papers.arxiv_2609_00917.rhombusQuad`.

## Source correspondence

* `rippa_insertion.tex` (Section 7, compiled lines `619–733`):
  - Dual quadrilateral and Proposition 6 (lines `619–685`):
    `dualQuad`, `dualQuad_edgeSet_subset_perpBisector`, `ProperDualDiags`, `dualDiagInter`,
    `fanCircumsphere_tangent_iff_dualDiagInter_eq`, `isSimple_fixedPoint_dualDiagInter_eq`.
  - Coulomb potential, Proposition 7, complex potential, and quadratic Hopf differential
    (lines `688–733`): `coulombPotential`, `coulombRational`, `hasFDerivAt_coulombPotential`,
    `wirtinger_coulombPotential_eq`, `coulombRational_eq_zero_iff_fixedPoint`, `complexPotential`,
    `localComplexPotential`, `charge_neutrality_complex`, `quadHopfDiff`,
    `deriv_deriv_quadHopfDiff_ne_zero_of_fixedPoint`, `tendsto_sub_sq_mul_quadHopfDiff`.

## Implementation notes

* **Sign convention in Eq. (694)**: Eq. (694) writes `2 ∂_z Ψ = ∑ (-1)^k / (z_k - z) =: -R(z)`,
  whereas `W'(z) = -R(z)` (Eq. 724) and `R(0) = ∑ (-1)^k / z_k` (Eq. 790) use
  `R(z) = ∑ (-1)^k / (z_k - z)`, matching `2 ∂_z Ψ = W'(z) = ∑ (-1)^k / (z - z_k) = -R(z)`.
  With `coulombRational Q z = ∑ (-1)^k / (Q k - z)`, `2 ∂_z Ψ = -R(z)` and `W'(z) = -R(z)` hold
  identically.

## Formalization Notes

None.
-/

public section

open Complex Filter
open scoped Affine ComplexConjugate EuclideanGeometry MatrixGroups OnePoint
open scoped RealInnerProductSpace Topology

namespace Papers.arxiv_2609_00917

private lemma im_conj_mul_self_zero (w : ℂ) : (star w * w).im = 0 := by
  simp [Complex.mul_im]; ring

private lemma im_conj_mul_eq_det' (u v : ℂ) :
    (star u * v).im = u.re * v.im - u.im * v.re := by
  simp only [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring

private lemma star_mul_self_eq_norm_sq (w : ℂ) :
    star w * w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

private lemma re_div_ofReal (w : ℂ) (r : ℝ) : (w / (r : ℂ)).re = w.re / r := by
  rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.re_mul_ofReal, div_eq_mul_inv]

/-! ### Section 7.3: Dual Quadrilateral and Diagonal Intersection Characterization -/

/-- The dual quadrilateral `o_0, o_1, o_2, o_3` formed by the circumcenters of the four fan
triangles in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose, nolint defsWithUnderscore] noncomputable def dualQuad (Q : Polygon ℂ 4) (z : ℂ) :
    Polygon (EuclideanSpace ℝ (Fin 2)) 4 :=
  ⟨fun k => (fanCircumsphere Q z k).center⟩

theorem dualQuad_def (Q : Polygon ℂ 4) (z : ℂ) :
    dualQuad Q z = ⟨fun k => (fanCircumsphere Q z k).center⟩ := rfl

@[simp]
theorem dualQuad_apply (Q : Polygon ℂ 4) (z : ℂ) (k : Fin 4) :
    dualQuad Q z k = (fanCircumsphere Q z k).center := rfl

theorem dualQuad_mem_perpBisector_prev {Q : Polygon ℂ 4} {z : ℂ} {k : Fin 4}
    (hAp : triSignedArea Q z (k - 1) ≠ 0) :
    dualQuad Q z (k - 1) ∈
      AffineSubspace.perpBisector (complexToPlane z) (complexToPlane (Q k)) := by
  rw [AffineSubspace.mem_perpBisector_iff_dist_eq', dualQuad_apply]
  have hz : complexToPlane z ∈ fanCircumsphere Q z (k - 1) := complexToPlane_mem_fanCircumsphere
  have hk : complexToPlane (Q k) ∈ fanCircumsphere Q z (k - 1) := by
    have hsucc : (k - 1 : Fin 4) + 1 = k := sub_add_cancel k 1
    simpa only [hsucc] using complexToPlane_vertex_succ_mem_fanCircumsphere hAp
  rw [EuclideanGeometry.mem_sphere] at hz hk
  exact hz.trans hk.symm

theorem dualQuad_mem_perpBisector_self {Q : Polygon ℂ 4} {z : ℂ} {k : Fin 4}
    (hAk : triSignedArea Q z k ≠ 0) :
    dualQuad Q z k ∈
      AffineSubspace.perpBisector (complexToPlane z) (complexToPlane (Q k)) := by
  rw [AffineSubspace.mem_perpBisector_iff_dist_eq', dualQuad_apply]
  have hz : complexToPlane z ∈ fanCircumsphere Q z k := complexToPlane_mem_fanCircumsphere
  have hk : complexToPlane (Q k) ∈ fanCircumsphere Q z k :=
    complexToPlane_vertex_mem_fanCircumsphere hAk
  rw [EuclideanGeometry.mem_sphere] at hz hk
  exact hz.trans hk.symm

/-- Each edge of `dualQuad Q z` lies along the perpendicular bisector of the corresponding spoke
segment `(z, Q k)`. -/
theorem dualQuad_edgeSet_subset_perpBisector {Q : Polygon ℂ 4} {z : ℂ} {k : Fin 4}
    (hAp : triSignedArea Q z (k - 1) ≠ 0) (hAk : triSignedArea Q z k ≠ 0) :
    (dualQuad Q z).edgeSet ℝ (k - 1) ⊆
      AffineSubspace.perpBisector (complexToPlane z) (complexToPlane (Q k)) := by
  intro p hp
  rw [Polygon.edgeSet, finRotate_apply, show (k - 1 : Fin 4) + 1 = k by rw [sub_add_cancel]] at hp
  exact AffineSubspace.mem_of_wbtw hp (dualQuad_mem_perpBisector_prev hAp)
    (dualQuad_mem_perpBisector_self hAk)

/-- Proper intersection condition for the diagonals of `dualQuad Q z`: distinct endpoints on each
diagonal and non-parallel diagonal lines. -/
@[expose, nolint defsWithUnderscore] def ProperDualDiags (Q : Polygon ℂ 4) (z : ℂ) : Prop :=
  dualQuad Q z 0 ≠ dualQuad Q z 2 ∧
  dualQuad Q z 1 ≠ dualQuad Q z 3 ∧
  ¬ line[ℝ, dualQuad Q z 0, dualQuad Q z 2] ∥ line[ℝ, dualQuad Q z 1, dualQuad Q z 3]

theorem properDualDiags_def (Q : Polygon ℂ 4) (z : ℂ) :
    ProperDualDiags Q z ↔
      dualQuad Q z 0 ≠ dualQuad Q z 2 ∧
      dualQuad Q z 1 ≠ dualQuad Q z 3 ∧
      ¬ line[ℝ, dualQuad Q z 0, dualQuad Q z 2] ∥ line[ℝ, dualQuad Q z 1, dualQuad Q z 3] :=
  Iff.rfl

/-- Existence and uniqueness of the intersection `D(z)` of the dual quadrilateral diagonals when
`ProperDualDiags Q z` holds. -/
theorem existsUnique_dualDiagInter {Q : Polygon ℂ 4} {z : ℂ} (hD : ProperDualDiags Q z) :
    ∃! p : EuclideanSpace ℝ (Fin 2),
      p ∈ line[ℝ, dualQuad Q z 0, dualQuad Q z 2] ∧
      p ∈ line[ℝ, dualQuad Q z 1, dualQuad Q z 3] := by
  rcases hD with ⟨h02, h13, hpar⟩
  have hdim02 : Module.finrank ℝ line[ℝ, dualQuad Q z 0, dualQuad Q z 2].direction = 1 := by
    rw [direction_affineSpan, vectorSpan_pair_rev,
      finrank_span_singleton (vsub_ne_zero.mpr h02.symm)]
  have hdim13 : Module.finrank ℝ line[ℝ, dualQuad Q z 1, dualQuad Q z 3].direction = 1 := by
    rw [direction_affineSpan, vectorSpan_pair_rev,
      finrank_span_singleton (vsub_ne_zero.mpr h13.symm)]
  exact EuclideanGeometry.existsUnique_inter_of_not_parallel_finrank_two
    ⟨dualQuad Q z 0, left_mem_affineSpan_pair ℝ _ _⟩
    ⟨dualQuad Q z 1, left_mem_affineSpan_pair ℝ _ _⟩
    hdim02 hdim13 hpar

/-- The unique intersection `D(z)` of the diagonals of `dualQuad Q z` when they properly
intersect. -/
@[nolint defsWithUnderscore]
noncomputable def dualDiagInter {Q : Polygon ℂ 4} {z : ℂ} (hD : ProperDualDiags Q z) :
    EuclideanSpace ℝ (Fin 2) :=
  (existsUnique_dualDiagInter hD).choose

theorem dualDiagInter_mem_left {Q : Polygon ℂ 4} {z : ℂ} (hD : ProperDualDiags Q z) :
    dualDiagInter hD ∈ line[ℝ, dualQuad Q z 0, dualQuad Q z 2] :=
  (existsUnique_dualDiagInter hD).choose_spec.1.1

theorem dualDiagInter_mem_right {Q : Polygon ℂ 4} {z : ℂ} (hD : ProperDualDiags Q z) :
    dualDiagInter hD ∈ line[ℝ, dualQuad Q z 1, dualQuad Q z 3] :=
  (existsUnique_dualDiagInter hD).choose_spec.1.2

theorem eq_dualDiagInter_iff {Q : Polygon ℂ 4} {z : ℂ} (hD : ProperDualDiags Q z)
    {p : EuclideanSpace ℝ (Fin 2)} :
    p = dualDiagInter hD ↔
      p ∈ line[ℝ, dualQuad Q z 0, dualQuad Q z 2] ∧
      p ∈ line[ℝ, dualQuad Q z 1, dualQuad Q z 3] :=
  ⟨fun h => h ▸ ⟨dualDiagInter_mem_left hD, dualDiagInter_mem_right hD⟩,
   fun hp =>
     (existsUnique_dualDiagInter hD).unique hp (existsUnique_dualDiagInter hD).choose_spec.1⟩

/-- Opposite circumcircles meet with tangency at `z` if and only if `D(z) = z` (whenever the
diagonals of the dual quadrilateral properly intersect). -/
theorem fanCircumsphere_tangent_iff_dualDiagInter_eq {Q : Polygon ℂ 4} {z : ℂ}
    (hA : ∀ k : Fin 4, triSignedArea Q z k ≠ 0) (hD : ProperDualDiags Q z) :
    ((fanCircumsphere Q z 0).orthRadius (complexToPlane z) =
        (fanCircumsphere Q z 2).orthRadius (complexToPlane z) ∧
      (fanCircumsphere Q z 1).orthRadius (complexToPlane z) =
        (fanCircumsphere Q z 3).orthRadius (complexToPlane z)) ↔
      dualDiagInter hD = complexToPlane z := by
  have h02 := orthRadius_eq_orthRadius_iff_mem_line
    complexToPlane_mem_fanCircumsphere complexToPlane_mem_fanCircumsphere
    (fanCircumsphere_radius_pos (hA 0)).ne' (fanCircumsphere_radius_pos (hA 2)).ne' hD.1
  have h13 := orthRadius_eq_orthRadius_iff_mem_line
    complexToPlane_mem_fanCircumsphere complexToPlane_mem_fanCircumsphere
    (fanCircumsphere_radius_pos (hA 1)).ne' (fanCircumsphere_radius_pos (hA 3)).ne' hD.2.1
  simp_rw [← dualQuad_apply] at h02 h13
  rw [h02, h13, eq_comm, ← eq_dualDiagInter_iff hD]

/-- Tangent-line `IsTangentAt` version of the dual-diagonal intersection characterization. -/
theorem fanCircumsphere_isTangentAt_iff_dualDiagInter_eq {Q : Polygon ℂ 4} {z : ℂ}
    (hA : ∀ k : Fin 4, triSignedArea Q z k ≠ 0) (hD : ProperDualDiags Q z) :
    ((∃ L₀₂ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)),
        Module.finrank ℝ L₀₂.direction = 1 ∧
        (fanCircumsphere Q z 0).IsTangentAt (complexToPlane z) L₀₂ ∧
        (fanCircumsphere Q z 2).IsTangentAt (complexToPlane z) L₀₂) ∧
      (∃ L₁₃ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)),
        Module.finrank ℝ L₁₃.direction = 1 ∧
        (fanCircumsphere Q z 1).IsTangentAt (complexToPlane z) L₁₃ ∧
        (fanCircumsphere Q z 3).IsTangentAt (complexToPlane z) L₁₃)) ↔
      dualDiagInter hD = complexToPlane z := by
  have ht02 := orthRadius_eq_orthRadius_iff_exists_tangent (finrank_euclideanSpace_fin)
    complexToPlane_mem_fanCircumsphere complexToPlane_mem_fanCircumsphere
    (fanCircumsphere_radius_pos (hA 0)).ne' (fanCircumsphere_radius_pos (hA 2)).ne'
  have ht13 := orthRadius_eq_orthRadius_iff_exists_tangent (finrank_euclideanSpace_fin)
    complexToPlane_mem_fanCircumsphere complexToPlane_mem_fanCircumsphere
    (fanCircumsphere_radius_pos (hA 1)).ne' (fanCircumsphere_radius_pos (hA 3)).ne'
  rw [← ht02, ← ht13]
  exact fanCircumsphere_tangent_iff_dualDiagInter_eq hA hD

/-- For a simple quadrilateral `Q` at a finite fixed point `v` of `σ` with non-degenerate fan
triangles, the dual diagonals properly intersect and `D(v) = v`. -/
theorem isSimple_fixedPoint_properDualDiags {Q : Polygon ℂ 4} (hS : Q.IsSimple ℝ)
    {v : ℂ} (hfix : involutionGL hS.injective • (v : OnePoint ℂ) = v)
    (hA : ∀ k : Fin 4, triSignedArea Q v k ≠ 0) :
    ProperDualDiags Q v := by
  have hv : ∀ j : Fin 4, Q j ≠ v := fun j h =>
    spokeVec_ne_zero_of_triSignedArea_ne_zero hA j (by rw [spokeVec_def, h, sub_self])
  have hP : IsParallelogram (invertedPolygon Q v) :=
    (involutionGL_fixedPoint_iff_isParallelogram_invertedPolygon hS.injective hv).mp hfix
  have hnoncol := not_collinear_invertedCorner_of_isSimple hS hv hfix
  set w := invertedCorner Q v
  have hP' : w 0 + w 2 = w 1 + w 3 := by simpa [isParallelogram_def, w] using hP
  have hw_inj : Function.Injective w := fun i j hij => by
    have hsub : Q i - v = Q j - v := by simpa [w, invertedCorner_def] using congrArg Inv.inv hij
    exact hS.injective (sub_left_inj.mp hsub)
  have h01 : w 1 - w 0 ≠ 0 := sub_ne_zero.mpr (hw_inj.ne (by decide))
  have h12 : w 2 - w 1 ≠ 0 := sub_ne_zero.mpr (hw_inj.ne (by decide))
  have hdet_w : (star (w 1 - w 0) * (w 2 - w 1)).im ≠ 0 := by
    intro him0
    apply hnoncol
    have hrel : w 2 - w 1 =
        (((star (w 1 - w 0) * (w 2 - w 1)).re / ‖w 1 - w 0‖ ^ 2 : ℝ) : ℂ) * (w 1 - w 0) := by
      have hm : star (w 1 - w 0) * (w 2 - w 1) =
          ((star (w 1 - w 0) * (w 2 - w 1)).re : ℂ) := Complex.ext rfl (by simpa using him0)
      have hng : ((‖w 1 - w 0‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr h01))
      have hcancel : (w 1 - w 0) * star (w 1 - w 0) = ((‖w 1 - w 0‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm]; exact star_mul_self_eq_norm_sq _
      calc w 2 - w 1 = ((w 1 - w 0) * (star (w 1 - w 0) * (w 2 - w 1))) /
            ((‖w 1 - w 0‖ ^ 2 : ℝ) : ℂ) := by
            rw [← mul_assoc, hcancel, mul_div_cancel_left₀ _ hng]
        _ = ((w 1 - w 0) * ((star (w 1 - w 0) * (w 2 - w 1)).re : ℂ)) /
              ((‖w 1 - w 0‖ ^ 2 : ℝ) : ℂ) := by nth_rw 1 [hm]
        _ = _ := by rw [Complex.ofReal_div, Complex.ofReal_pow]; ring
    set r := (star (w 1 - w 0) * (w 2 - w 1)).re / ‖w 1 - w 0‖ ^ 2
    rw [collinear_iff_of_mem (Set.mem_range_self (0 : Fin 4))]
    refine ⟨w 1 - w 0, fun x hx => ?_⟩
    rcases hx with ⟨k, rfl⟩
    fin_cases k
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp [vadd_eq_add]⟩
    · refine ⟨1 + r, ?_⟩
      rw [vadd_eq_add, Complex.real_smul]; push_cast; linear_combination hrel
    · refine ⟨r, ?_⟩
      rw [vadd_eq_add, Complex.real_smul]; push_cast
      have hw3 : w 3 = w 0 + w 2 - w 1 := by linear_combination -hP'
      rw [hw3]; linear_combination hrel
  set a0 := (star (w 0) * w 1).im
  set a1 := (star (w 1) * w 2).im
  set a2 := (star (w 2) * w 3).im
  set a3 := (star (w 3) * w 0).im
  have ha0 : a0 ≠ 0 := im_conj_invertedCorner_ne_zero (hA 0)
  have ha1 : a1 ≠ 0 := im_conj_invertedCorner_ne_zero (hA 1)
  have ha2 : a2 ≠ 0 := im_conj_invertedCorner_ne_zero (hA 2)
  have ha3 : a3 ≠ 0 := im_conj_invertedCorner_ne_zero (hA 3)
  have ha02_eq : a0 + a2 = (star (w 1 - w 0) * (w 2 - w 1)).im := by
    have hw3 : w 3 = w 0 + w 2 - w 1 := by linear_combination -hP'
    simp only [a0, a2, hw3, im_conj_mul_eq_det', Complex.sub_re, Complex.sub_im, Complex.add_re,
      Complex.add_im]
    ring
  have ha13_eq : a1 + a3 = (star (w 1 - w 0) * (w 2 - w 1)).im := by
    have hw3 : w 3 = w 0 + w 2 - w 1 := by linear_combination -hP'
    simp only [a1, a3, hw3, im_conj_mul_eq_det', Complex.sub_re, Complex.sub_im, Complex.add_re,
      Complex.add_im]
    ring
  have ha02 : a0 + a2 ≠ 0 := by rw [ha02_eq]; exact hdet_w
  have ha13 : a1 + a3 ≠ 0 := by rw [ha13_eq]; exact hdet_w
  have ho02 : fanCircumcenter Q v 2 - fanCircumcenter Q v 0 =
      ((-(a0 + a2) / (2 * a0 * a2) : ℝ) : ℂ) * (Complex.I * star (w 1 - w 0)) := by
    rw [fanCircumcenter_def, fanCircumcenter_def]
    have hsub : v + fanCircumcenterOffset Q v 2 - (v + fanCircumcenterOffset Q v 0) =
        fanCircumcenterOffset Q v 2 - fanCircumcenterOffset Q v 0 := by ring
    rw [hsub, fanCircumcenterOffset_eq_invertedCorner (hA 2),
      fanCircumcenterOffset_eq_invertedCorner (hA 0), show (2 : Fin 4) + 1 = 3 by rfl,
      show (0 : Fin 4) + 1 = 1 by rfl, show w 3 - w 2 = -(w 1 - w 0) by linear_combination -hP',
      star_neg]
    have ha0c : (a0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha0
    have ha2c : (a2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha2
    change Complex.I * -star (w 1 - w 0) / (2 * (a2 : ℂ)) -
        Complex.I * star (w 1 - w 0) / (2 * (a0 : ℂ)) = _
    push_cast; field_simp [ha0c, ha2c]; ring
  have ho13 : fanCircumcenter Q v 3 - fanCircumcenter Q v 1 =
      ((-(a1 + a3) / (2 * a1 * a3) : ℝ) : ℂ) * (Complex.I * star (w 2 - w 1)) := by
    rw [fanCircumcenter_def, fanCircumcenter_def]
    have hsub : v + fanCircumcenterOffset Q v 3 - (v + fanCircumcenterOffset Q v 1) =
        fanCircumcenterOffset Q v 3 - fanCircumcenterOffset Q v 1 := by ring
    rw [hsub, fanCircumcenterOffset_eq_invertedCorner (hA 3),
      fanCircumcenterOffset_eq_invertedCorner (hA 1), show (3 : Fin 4) + 1 = 0 by rfl,
      show (1 : Fin 4) + 1 = 2 by rfl, show w 0 - w 3 = -(w 2 - w 1) by linear_combination hP',
      star_neg]
    have ha1c : (a1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha1
    have ha3c : (a3 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha3
    change Complex.I * -star (w 2 - w 1) / (2 * (a3 : ℂ)) -
        Complex.I * star (w 2 - w 1) / (2 * (a1 : ℂ)) = _
    push_cast; field_simp [ha1c, ha3c]; ring
  have hc02_ne : -(a0 + a2) / (2 * a0 * a2) ≠ 0 :=
    div_ne_zero (neg_ne_zero.mpr ha02) (mul_ne_zero (mul_ne_zero two_ne_zero ha0) ha2)
  have hc13_ne : -(a1 + a3) / (2 * a1 * a3) ≠ 0 :=
    div_ne_zero (neg_ne_zero.mpr ha13) (mul_ne_zero (mul_ne_zero two_ne_zero ha1) ha3)
  have hd02_ne : dualQuad Q v 0 ≠ dualQuad Q v 2 := fun h => by
    have h1 : fanCircumcenter Q v 2 - fanCircumcenter Q v 0 = 0 :=
      sub_eq_zero.mpr (complexToPlane_injective h).symm
    rw [ho02, mul_eq_zero] at h1
    rcases h1 with h1 | h1
    · exact hc02_ne (Complex.ofReal_eq_zero.mp h1)
    · exact h01 (star_injective (by
        simpa using (mul_eq_zero.mp h1).resolve_left Complex.I_ne_zero))
  have hd13_ne : dualQuad Q v 1 ≠ dualQuad Q v 3 := fun h => by
    have h1 : fanCircumcenter Q v 3 - fanCircumcenter Q v 1 = 0 :=
      sub_eq_zero.mpr (complexToPlane_injective h).symm
    rw [ho13, mul_eq_zero] at h1
    rcases h1 with h1 | h1
    · exact hc13_ne (Complex.ofReal_eq_zero.mp h1)
    · exact h12 (star_injective (by
        simpa using (mul_eq_zero.mp h1).resolve_left Complex.I_ne_zero))
  refine ⟨hd02_ne, hd13_ne, fun hpar => ?_⟩
  have hdir := hpar.direction_eq
  have hv13 : dualQuad Q v 3 -ᵥ dualQuad Q v 1 ∈
      (line[ℝ, dualQuad Q v 0, dualQuad Q v 2]).direction := by
    rw [hdir, direction_affineSpan, vectorSpan_pair_rev]
    exact Submodule.mem_span_singleton_self _
  rw [direction_affineSpan, vectorSpan_pair_rev, Submodule.mem_span_singleton] at hv13
  obtain ⟨r, hr⟩ := hv13
  have hr_c : fanCircumcenter Q v 3 - fanCircumcenter Q v 1 =
      (r : ℂ) * (fanCircumcenter Q v 2 - fanCircumcenter Q v 0) := by
    apply complexToPlane_injective
    have hL : complexToPlane (fanCircumcenter Q v 3 - fanCircumcenter Q v 1) =
        dualQuad Q v 3 -ᵥ dualQuad Q v 1 := by
      rw [dualQuad_apply, dualQuad_apply, fanCircumsphere_center, fanCircumsphere_center,
        complexToPlane_vsub]
    have hR : complexToPlane ((r : ℂ) * (fanCircumcenter Q v 2 - fanCircumcenter Q v 0)) =
        r • (dualQuad Q v 2 -ᵥ dualQuad Q v 0) := by
      ext i; fin_cases i <;> simp [dualQuad_apply, vsub_eq_sub]
    rw [hL, hR, hr]
  rw [ho13, ho02] at hr_c
  set c02 := -(a0 + a2) / (2 * a0 * a2)
  set c13 := -(a1 + a3) / (2 * a1 * a3)
  have hst_rel : Complex.I * star (w 2 - w 1) =
      ((r * c02 / c13 : ℝ) : ℂ) * (Complex.I * star (w 1 - w 0)) := by
    have hc13c : (c13 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc13_ne
    calc Complex.I * star (w 2 - w 1)
        = (c13 : ℂ)⁻¹ * ((c13 : ℂ) * (Complex.I * star (w 2 - w 1))) := by
          rw [inv_mul_cancel_left₀ hc13c]
      _ = (c13 : ℂ)⁻¹ * ((r : ℂ) * ((c02 : ℂ) * (Complex.I * star (w 1 - w 0)))) := by
          rw [hr_c]
      _ = ((r * c02 / c13 : ℝ) : ℂ) * (Complex.I * star (w 1 - w 0)) := by
          push_cast; ring
  have hconj_rel : star (w 2 - w 1) = ((r * c02 / c13 : ℝ) : ℂ) * star (w 1 - w 0) :=
    mul_left_cancel₀ Complex.I_ne_zero (by linear_combination hst_rel)
  have hw_rel : w 2 - w 1 = ((r * c02 / c13 : ℝ) : ℂ) * (w 1 - w 0) := by
    have hs := congrArg star hconj_rel
    rw [star_star, star_mul, star_star, Complex.star_def, Complex.conj_ofReal, mul_comm] at hs
    exact hs
  apply hdet_w
  rw [hw_rel, show star (w 1 - w 0) * (((r * c02 / c13 : ℝ) : ℂ) * (w 1 - w 0)) =
      ((r * c02 / c13 : ℝ) : ℂ) * (star (w 1 - w 0) * (w 1 - w 0)) by ring,
    Complex.im_ofReal_mul, im_conj_mul_self_zero, mul_zero]

theorem isSimple_fixedPoint_dualDiagInter_eq {Q : Polygon ℂ 4} (hS : Q.IsSimple ℝ)
    {v : ℂ} (hfix : involutionGL hS.injective • (v : OnePoint ℂ) = v)
    (hA : ∀ k : Fin 4, triSignedArea Q v k ≠ 0) :
    dualDiagInter (isSimple_fixedPoint_properDualDiags hS hfix hA) = complexToPlane v :=
  (fanCircumsphere_tangent_iff_dualDiagInter_eq hA
    (isSimple_fixedPoint_properDualDiags hS hfix hA)).mp
    ⟨fanCircumsphere_orthRadius_eq_of_fixedPoint hS.injective hfix hA 0,
     fanCircumsphere_orthRadius_eq_of_fixedPoint hS.injective hfix hA 1⟩

/-! ### Section 7.4: Coulomb Potential, Complex Potential, and Quadratic Hopf Differential -/

/-- Planar Coulomb potential `Ψ(z) = ∑ k, (-1)^k * log ‖z - Q k‖` for alternating unit charges
`(1, -1, 1, -1)` at the corners of `Q`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def coulombPotential (Q : Polygon ℂ 4) (z : ℂ) : ℝ :=
  ∑ k : Fin 4, (-1 : ℝ) ^ k.val * Real.log ‖z - Q k‖

theorem coulombPotential_def (Q : Polygon ℂ 4) (z : ℂ) :
    coulombPotential Q z = ∑ k : Fin 4, (-1 : ℝ) ^ k.val * Real.log ‖z - Q k‖ := rfl

/-- Complex rational field `R(z) = ∑ k, (-1)^k / (Q k - z)` governing `2 ∂_z Ψ = -R(z)` and
`W'(z) = -R(z)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def coulombRational (Q : Polygon ℂ 4) (z : ℂ) : ℂ :=
  ∑ k : Fin 4, ((-1 : ℝ) ^ k.val : ℂ) / (Q k - z)

theorem coulombRational_def (Q : Polygon ℂ 4) (z : ℂ) :
    coulombRational Q z = ∑ k : Fin 4, ((-1 : ℝ) ^ k.val : ℂ) / (Q k - z) := rfl

/-- Continuous `ℝ`-linear functional `v ↦ Re(w * v)` on `ℂ`. -/
@[expose, nolint defsWithUnderscore] noncomputable def coulombGradMap (w : ℂ) : ℂ →L[ℝ] ℝ :=
  Complex.reCLM.comp (ContinuousLinearMap.mul ℝ ℂ w)

@[simp]
theorem coulombGradMap_apply (w v : ℂ) : coulombGradMap w v = (w * v).re := rfl

private lemma hasFDerivAt_normSq_sub (c z : ℂ) :
    HasFDerivAt (fun w : ℂ => ‖w - c‖ ^ 2)
      (2 • Complex.reCLM.comp (ContinuousLinearMap.mul ℝ ℂ (star (z - c)))) z := by
  have hc : HasFDerivAt (fun w : ℂ => w - c) (ContinuousLinearMap.id ℝ ℂ) z := by
    simpa using (hasFDerivAt_id z).sub_const c
  have hre := (Complex.reCLM.hasFDerivAt.comp z hc).fun_mul (Complex.reCLM.hasFDerivAt.comp z hc)
  have him := (Complex.imCLM.hasFDerivAt.comp z hc).fun_mul (Complex.imCLM.hasFDerivAt.comp z hc)
  have hfun : (fun w : ℂ => ‖w - c‖ ^ 2) =
      fun w => Complex.reCLM (w - c) * Complex.reCLM (w - c) +
        Complex.imCLM (w - c) * Complex.imCLM (w - c) := by
    ext w; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; rfl
  rw [hfun]
  refine (hre.fun_add him).congr_fderiv (by
    ext v
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.mul_apply', ContinuousLinearMap.id_apply, Complex.reCLM_apply,
      Complex.imCLM_apply, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      nsmul_eq_mul, Nat.cast_ofNat, Function.comp_apply]
    ring)

private lemma hasFDerivAt_log_norm_sub {c z : ℂ} (hz : z ≠ c) :
    HasFDerivAt (fun w : ℂ => Real.log ‖w - c‖)
      (coulombGradMap (1 / (z - c))) z := by
  have hfun : (fun w : ℂ => Real.log ‖w - c‖) =
      fun w => (1 / 2 : ℝ) * Real.log (‖w - c‖ ^ 2) := by
    ext w; rw [Real.log_pow]; ring
  rw [hfun]
  have hnz : ‖z - c‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz))
  have hlog := ((Real.hasDerivAt_log hnz).comp_hasFDerivAt z
    (hasFDerivAt_normSq_sub c z)).const_mul (1 / 2 : ℝ)
  refine hlog.congr_fderiv (by
    ext v
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply',
      Complex.reCLM_apply, coulombGradMap_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
    have hinv : (1 / (z - c)) = star (z - c) / ((‖z - c‖ ^ 2 : ℝ) : ℂ) := by
      have hcancel : (z - c) * star (z - c) = ((‖z - c‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm]; exact star_mul_self_eq_norm_sq _
      have hn : ((‖z - c‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnz
      rw [eq_div_iff hn, ← hcancel]
      field_simp [sub_ne_zero.mpr hz]
    have hprod : (1 / (z - c)) * v = (star (z - c) * v) / ((‖z - c‖ ^ 2 : ℝ) : ℂ) := by
      rw [hinv]; ring
    rw [hprod, re_div_ofReal]
    field_simp [hnz])

/-- Real Fréchet derivative of `coulombPotential Q`: for every `z ∉ Set.range Q`,
`D Ψ(z)(v) = Re(-R(z) * v)`. -/
theorem hasFDerivAt_coulombPotential {Q : Polygon ℂ 4} {z : ℂ} (hz : ∀ k : Fin 4, z ≠ Q k) :
    HasFDerivAt (coulombPotential Q) (coulombGradMap (-coulombRational Q z)) z := by
  have hterm : ∀ k : Fin 4, HasFDerivAt (fun w : ℂ => (-1 : ℝ) ^ k.val * Real.log ‖w - Q k‖)
      (coulombGradMap (-(((-1 : ℝ) ^ k.val : ℂ) / (Q k - z)))) z := fun k => by
    refine ((hasFDerivAt_log_norm_sub (hz k)).const_mul ((-1 : ℝ) ^ k.val)).congr_fderiv (by
      ext v
      simp only [smul_apply, coulombGradMap_apply, smul_eq_mul]
      have hneg : -(((-1 : ℝ) ^ k.val : ℂ) / (Q k - z)) =
          ((-1 : ℝ) ^ k.val : ℂ) * (1 / (z - Q k)) := by
        have hzq : Q k - z = -(z - Q k) := by ring
        rw [hzq]; field_simp [sub_ne_zero.mpr (hz k)]
      rw [hneg, mul_assoc, ← Complex.re_ofReal_mul]
      push_cast; rfl)
  have hsum := HasFDerivAt.sum (u := Finset.univ) fun k _ => hterm k
  have hfun : coulombPotential Q =
      ∑ k : Fin 4, fun w => (-1 : ℝ) ^ k.val * Real.log ‖w - Q k‖ := by
    ext w; simp [coulombPotential_def]
  rw [hfun]
  refine hsum.congr_fderiv (by
    ext v
    simp only [coulombGradMap_apply, sum_apply, coulombRational_def, Finset.sum_neg_distrib,
      neg_mul, Complex.neg_re, Finset.sum_mul, Complex.re_sum])

theorem fderiv_coulombPotential_eq {Q : Polygon ℂ 4} {z : ℂ} (hz : ∀ k : Fin 4, z ≠ Q k) :
    fderiv ℝ (coulombPotential Q) z = coulombGradMap (-coulombRational Q z) :=
  (hasFDerivAt_coulombPotential hz).fderiv

/-- Wirtinger identity `2 ∂_z Ψ = ∂_x Ψ - i ∂_y Ψ = -R(z)` away from the corners. -/
theorem wirtinger_coulombPotential_eq {Q : Polygon ℂ 4} {z : ℂ} (hz : ∀ k : Fin 4, z ≠ Q k) :
    (fderiv ℝ (coulombPotential Q) z 1 : ℂ) -
      Complex.I * (fderiv ℝ (coulombPotential Q) z Complex.I : ℂ) = -coulombRational Q z := by
  rw [fderiv_coulombPotential_eq hz, coulombGradMap_apply, coulombGradMap_apply]
  apply Complex.ext <;> simp

/-- Critical point characterization for the Coulomb potential: away from the corners,
`D Ψ(z) = 0 ↔ R(z) = 0`. -/
theorem fderiv_coulombPotential_eq_zero_iff {Q : Polygon ℂ 4} {z : ℂ}
    (hz : ∀ k : Fin 4, z ≠ Q k) :
    fderiv ℝ (coulombPotential Q) z = 0 ↔ coulombRational Q z = 0 := by
  constructor
  · intro h0
    have hw := wirtinger_coulombPotential_eq hz
    rw [h0] at hw
    simp only [zero_apply, Complex.ofReal_zero, mul_zero, sub_zero] at hw
    exact neg_eq_zero.mp hw.symm
  · intro hR
    rw [fderiv_coulombPotential_eq hz, hR, neg_zero]
    ext v; simp

/-- Explicit quadratic numerator of `coulombRational Q z`:
`((Q 0 + Q 2 - 2 z)(Q 1 - z)(Q 3 - z) - (Q 1 + Q 3 - 2 z)(Q 0 - z)(Q 2 - z))`. -/
@[expose, nolint defsWithUnderscore] def coulombNumer (Q : Polygon ℂ 4) (z : ℂ) : ℂ :=
  ((Q 1 - Q 2) + (Q 3 - Q 0)) * z ^ 2 -
    2 * (Q 1 * (Q 3 - Q 0) + Q 0 * (Q 1 - Q 2)) * z +
    (Q 1 * Q 2 * (Q 3 - Q 0) + Q 0 * Q 3 * (Q 1 - Q 2))

theorem coulombNumer_def (Q : Polygon ℂ 4) (z : ℂ) :
    coulombNumer Q z =
      ((Q 1 - Q 2) + (Q 3 - Q 0)) * z ^ 2 -
        2 * (Q 1 * (Q 3 - Q 0) + Q 0 * (Q 1 - Q 2)) * z +
        (Q 1 * Q 2 * (Q 3 - Q 0) + Q 0 * Q 3 * (Q 1 - Q 2)) := rfl

theorem coulombNumer_eq_cubic_sub (Q : Polygon ℂ 4) (z : ℂ) :
    coulombNumer Q z =
      (Q 0 + Q 2 - 2 * z) * (Q 1 - z) * (Q 3 - z) -
        (Q 1 + Q 3 - 2 * z) * (Q 0 - z) * (Q 2 - z) := by
  rw [coulombNumer_def]; ring

theorem coulombRational_eq_div {Q : Polygon ℂ 4} {z : ℂ} (hz : ∀ k : Fin 4, z ≠ Q k) :
    coulombRational Q z =
      coulombNumer Q z / ((Q 0 - z) * (Q 1 - z) * (Q 2 - z) * (Q 3 - z)) := by
  have hd : ∀ k : Fin 4, Q k - z ≠ 0 := fun k => sub_ne_zero.mpr (hz k).symm
  rw [coulombRational_def, Fin.sum_univ_four, coulombNumer_eq_cubic_sub]
  norm_num
  field_simp [hd 0, hd 1, hd 2, hd 3]
  ring

/-- Away from the corners of `Q`, `coulombRational Q z = 0` iff `z` is a finite fixed point of
`σ = involutionGL hQ`. -/
theorem coulombRational_eq_zero_iff_fixedPoint {Q : Polygon ℂ 4} (hQ : Function.Injective Q)
    {z : ℂ} (hz : ∀ k : Fin 4, z ≠ Q k) :
    coulombRational Q z = 0 ↔ involutionGL hQ • (z : OnePoint ℂ) = z := by
  have hd : (Q 0 - z) * (Q 1 - z) * (Q 2 - z) * (Q 3 - z) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (hz 0).symm)
      (sub_ne_zero.mpr (hz 1).symm)) (sub_ne_zero.mpr (hz 2).symm))
      (sub_ne_zero.mpr (hz 3).symm)
  rw [coulombRational_eq_div hz, div_eq_zero_iff, or_iff_left hd, coulombNumer_def,
    involutionGL_smul_coe_eq_self_iff]

theorem ne_vertex_of_fixedPoint {Q : Polygon ℂ 4} (hQ : Function.Injective Q) {v : ℂ}
    (hfix : involutionGL hQ • (v : OnePoint ℂ) = v) (k : Fin 4) : v ≠ Q k := by
  intro h
  rw [h, involutionGL_smul_vertex hQ, OnePoint.coe_eq_coe] at hfix
  have hne : k + 2 ≠ k := by fin_cases k <;> decide
  exact hne (hQ hfix)

theorem coulombRational_eq_zero_of_fixedPoint {Q : Polygon ℂ 4} (hQ : Function.Injective Q)
    {v : ℂ} (hfix : involutionGL hQ • (v : OnePoint ℂ) = v) :
    coulombRational Q v = 0 :=
  (coulombRational_eq_zero_iff_fixedPoint hQ (ne_vertex_of_fixedPoint hQ hfix)).mpr hfix

theorem fderiv_coulombPotential_eq_zero_of_fixedPoint {Q : Polygon ℂ 4}
    (hQ : Function.Injective Q) {v : ℂ} (hfix : involutionGL hQ • (v : OnePoint ℂ) = v) :
    fderiv ℝ (coulombPotential Q) v = 0 :=
  (fderiv_coulombPotential_eq_zero_iff (ne_vertex_of_fixedPoint hQ hfix)).mpr
    (coulombRational_eq_zero_of_fixedPoint hQ hfix)

theorem coulombRational_diagonalMidpoint_eq_zero {Q : Polygon ℂ 4} (hP : IsParallelogram Q)
    (hv : ∀ k : Fin 4, diagonalMidpoint Q ≠ Q k) :
    coulombRational Q (diagonalMidpoint Q) = 0 := by
  have hmid : diagonalMidpoint Q = (Q 0 + Q 2) / 2 := by
    rw [diagonalMidpoint_def, midpoint_eq_smul_add, invOf_eq_inv, Complex.real_smul]
    push_cast; ring
  have hP' : Q 0 + Q 2 = Q 1 + Q 3 := (isParallelogram_def Q).mp hP
  rw [coulombRational_eq_div hv, coulombNumer_eq_cubic_sub, hmid]
  have hz02 : Q 0 + Q 2 - 2 * ((Q 0 + Q 2) / 2) = 0 := by ring
  have hz13 : Q 1 + Q 3 - 2 * ((Q 0 + Q 2) / 2) = 0 := by linear_combination -hP'
  rw [hz02, hz13]
  simp

/-- Global slit-plane complex potential `W(z) = ∑ k, (-1)^k * log (z - Q k)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def complexPotential (Q : Polygon ℂ 4) (z : ℂ) : ℂ :=
  ∑ k : Fin 4, ((-1 : ℝ) ^ k.val : ℂ) * Complex.log (z - Q k)

theorem complexPotential_def (Q : Polygon ℂ 4) (z : ℂ) :
    complexPotential Q z = ∑ k : Fin 4, ((-1 : ℝ) ^ k.val : ℂ) * Complex.log (z - Q k) := rfl

/-- The real part of `complexPotential Q z` equals `coulombPotential Q z`. -/
theorem complexPotential_re (Q : Polygon ℂ 4) (z : ℂ) :
    (complexPotential Q z).re = coulombPotential Q z := by
  rw [complexPotential_def, coulombPotential_def, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Complex.ofReal_pow, Complex.re_ofReal_mul, Complex.log_re]

/-- On the slit-plane domain `∀ k, z - Q k ∈ Complex.slitPlane`, `complexPotential Q` has complex
derivative `-R(z)`. -/
theorem hasDerivAt_complexPotential {Q : Polygon ℂ 4} {z : ℂ}
    (hsp : ∀ k : Fin 4, z - Q k ∈ Complex.slitPlane) :
    HasDerivAt (complexPotential Q) (-coulombRational Q z) z := by
  have hterm : ∀ k : Fin 4,
      HasDerivAt (fun w : ℂ => ((-1 : ℝ) ^ k.val : ℂ) * Complex.log (w - Q k))
        (-(((-1 : ℝ) ^ k.val : ℂ) / (Q k - z))) z := fun k => by
    have hlog := ((hasDerivAt_id z).sub_const (Q k)).clog (hsp k)
    have hmul := hlog.const_mul ((-1 : ℝ) ^ k.val : ℂ)
    refine hmul.congr_deriv ?_
    have hne : z - Q k ≠ 0 := Complex.slitPlane_ne_zero (hsp k)
    have hzq : Q k - z = -(z - Q k) := by ring
    dsimp only [id]
    rw [hzq]; field_simp [hne]
  have hsum := HasDerivAt.sum (u := Finset.univ) fun k _ => hterm k
  have hfun : complexPotential Q =
      ∑ k : Fin 4, fun w => ((-1 : ℝ) ^ k.val : ℂ) * Complex.log (w - Q k) := by
    ext w; simp [complexPotential_def]
  rw [hfun]
  refine hsum.congr_deriv ?_
  simp only [coulombRational_def, Finset.sum_neg_distrib]

/-- Local holomorphic branch `W_{z₀}(z)` of the complex potential around any `z₀ ∉ Set.range Q`,
calibrated so that `Re(W_{z₀}(z)) = Ψ(z)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def localComplexPotential (Q : Polygon ℂ 4) (z₀ z : ℂ) : ℂ :=
  (coulombPotential Q z₀ : ℂ) +
    ∑ k : Fin 4, ((-1 : ℝ) ^ k.val : ℂ) * Complex.log ((z - Q k) / (z₀ - Q k))

theorem localComplexPotential_def (Q : Polygon ℂ 4) (z₀ z : ℂ) :
    localComplexPotential Q z₀ z =
      (coulombPotential Q z₀ : ℂ) +
        ∑ k : Fin 4, ((-1 : ℝ) ^ k.val : ℂ) * Complex.log ((z - Q k) / (z₀ - Q k)) := rfl

theorem localComplexPotential_re {Q : Polygon ℂ 4} {z₀ z : ℂ}
    (hz₀ : ∀ k : Fin 4, z₀ ≠ Q k) (hz : ∀ k : Fin 4, z ≠ Q k) :
    (localComplexPotential Q z₀ z).re = coulombPotential Q z := by
  rw [localComplexPotential_def, Complex.add_re, Complex.ofReal_re, Complex.re_sum,
    coulombPotential_def]
  have hsum : ∑ k : Fin 4, (((-1 : ℝ) ^ k.val : ℂ) * Complex.log ((z - Q k) / (z₀ - Q k))).re =
      ∑ k : Fin 4, (-1 : ℝ) ^ k.val * Real.log ‖z - Q k‖ -
        ∑ k : Fin 4, (-1 : ℝ) ^ k.val * Real.log ‖z₀ - Q k‖ := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Complex.ofReal_pow, Complex.re_ofReal_mul, Complex.log_re, norm_div,
      Real.log_div (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hz k)))
        (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hz₀ k)))]
    ring
  rw [hsum, coulombPotential_def]
  ring

private lemma div_sub_mem_slitPlane_of_dist_lt {z₀ z c : ℂ} (hc : z₀ ≠ c)
    (hdist : ‖z - z₀‖ < ‖z₀ - c‖) : (z - c) / (z₀ - c) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  have hdiv : (z - c) / (z₀ - c) = 1 + (z - z₀) / (z₀ - c) := by
    have hne : z₀ - c ≠ 0 := sub_ne_zero.mpr hc
    field_simp [hne]; ring
  rw [hdiv, Complex.add_re, Complex.one_re]
  have hre : |((z - z₀) / (z₀ - c)).re| ≤ ‖(z - z₀) / (z₀ - c)‖ := Complex.abs_re_le_norm _
  have hlt : ‖(z - z₀) / (z₀ - c)‖ < 1 := by
    rw [norm_div, div_lt_one (norm_pos_iff.mpr (sub_ne_zero.mpr hc))]
    exact hdist
  linarith [neg_le_of_abs_le hre]

theorem hasDerivAt_localComplexPotential {Q : Polygon ℂ 4} {z₀ z : ℂ}
    (hz₀ : ∀ k : Fin 4, z₀ ≠ Q k) (hdist : ∀ k : Fin 4, ‖z - z₀‖ < ‖z₀ - Q k‖) :
    HasDerivAt (localComplexPotential Q z₀) (-coulombRational Q z) z := by
  have hterm : ∀ k : Fin 4,
      HasDerivAt (fun w : ℂ => ((-1 : ℝ) ^ k.val : ℂ) * Complex.log ((w - Q k) / (z₀ - Q k)))
        (-(((-1 : ℝ) ^ k.val : ℂ) / (Q k - z))) z := fun k => by
    have hq : HasDerivAt (fun w : ℂ => (w - Q k) / (z₀ - Q k)) (1 / (z₀ - Q k)) z :=
      ((hasDerivAt_id z).sub_const (Q k)).div_const (z₀ - Q k)
    have hlog := hq.clog (div_sub_mem_slitPlane_of_dist_lt (hz₀ k) (hdist k))
    have hmul := hlog.const_mul ((-1 : ℝ) ^ k.val : ℂ)
    refine hmul.congr_deriv ?_
    have hz0 : z₀ - Q k ≠ 0 := sub_ne_zero.mpr (hz₀ k)
    have hz : z - Q k ≠ 0 := fun h => by
      have hk := hdist k
      rw [show z - z₀ = (z - Q k) - (z₀ - Q k) by ring, h, zero_sub, norm_neg] at hk
      exact lt_irrefl _ hk
    have hzq : Q k - z = -(z - Q k) := by ring
    rw [hzq]; field_simp [hz0, hz]
  have hsum := HasDerivAt.sum (u := Finset.univ) fun k _ => hterm k
  have hadd := (hasDerivAt_const z (coulombPotential Q z₀ : ℂ)).fun_add hsum
  have hfun : localComplexPotential Q z₀ =
      fun w => (coulombPotential Q z₀ : ℂ) +
        ∑ k : Fin 4, ((-1 : ℝ) ^ k.val : ℂ) * Complex.log ((w - Q k) / (z₀ - Q k)) := by
    ext w; simp [localComplexPotential_def]
  rw [hfun]
  refine hadd.congr_deriv ?_
  simp only [coulombRational_def, Finset.sum_neg_distrib, zero_add]

theorem hasDerivAt_localComplexPotential_at {Q : Polygon ℂ 4} {z₀ : ℂ}
    (hz₀ : ∀ k : Fin 4, z₀ ≠ Q k) :
    HasDerivAt (localComplexPotential Q z₀) (-coulombRational Q z₀) z₀ :=
  hasDerivAt_localComplexPotential hz₀ (fun k => by
    simpa only [sub_self, norm_zero, norm_pos_iff] using sub_ne_zero.mpr (hz₀ k))

private lemma charge_neutrality_real : ∑ k : Fin 4, (-1 : ℝ) ^ k.val = 0 := by
  rw [Fin.sum_univ_four]; norm_num

/-- Charge neutrality (sum of residues of `dW = -R(z) dz` at the four corners) in `ℂ`. -/
theorem charge_neutrality_complex : ∑ k : Fin 4, ((-1 : ℝ) ^ k.val : ℂ) = 0 := by
  rw [Fin.sum_univ_four]; norm_num

/-- Simple-pole residue of `W'(z) = -R(z)` at corner `Q k` equals `(-1)^k`. -/
theorem tendsto_sub_mul_neg_coulombRational {Q : Polygon ℂ 4} (hQ : Function.Injective Q)
    (k : Fin 4) :
    Tendsto (fun z : ℂ => (z - Q k) * (-coulombRational Q z))
      (𝓝[≠] (Q k)) (𝓝 (((-1 : ℝ) ^ k.val : ℂ))) := by
  have hne : ∀ j : Fin 4, j ≠ k → Q j - Q k ≠ 0 := fun j hjk => sub_ne_zero.mpr (hQ.ne hjk)
  have hcont : ContinuousAt
      (fun z : ℂ => (((-1 : ℝ) ^ k.val : ℂ) -
        (z - Q k) * ∑ j ∈ Finset.univ.erase k, ((-1 : ℝ) ^ j.val : ℂ) / (Q j - z))) (Q k) := by
    refine ContinuousAt.sub continuousAt_const
      (ContinuousAt.mul (continuousAt_id.sub continuousAt_const) ?_)
    exact tendsto_finsetSum _ fun j hj =>
      (continuousAt_const.div (continuousAt_const.sub continuousAt_id)
        (hne j (Finset.ne_of_mem_erase hj))).tendsto
  have hev : (fun z : ℂ => (z - Q k) * (-coulombRational Q z)) =ᶠ[𝓝[≠] (Q k)]
      fun z : ℂ => ((-1 : ℝ) ^ k.val : ℂ) -
        (z - Q k) * ∑ j ∈ Finset.univ.erase k, ((-1 : ℝ) ^ j.val : ℂ) / (Q j - z) := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [coulombRational_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
    have h1 : (z - Q k) * (-(((-1 : ℝ) ^ k.val : ℂ) / (Q k - z))) =
        ((-1 : ℝ) ^ k.val : ℂ) := by
      have hzq : Q k - z = -(z - Q k) := by ring
      rw [hzq]; field_simp [sub_ne_zero.mpr hz]
    rw [neg_add, mul_add, h1, mul_neg]
    ring
  have ht := (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm
  simpa using ht

/-- Asymptotic decay at infinity from charge neutrality:
`z ^ 2 * (-R(z)) → Q 0 - Q 1 + Q 2 - Q 3` as `z → ∞` (`cocompact ℂ`). -/
theorem tendsto_sq_mul_neg_coulombRational_cocompact (Q : Polygon ℂ 4) :
    Tendsto (fun z : ℂ => z ^ 2 * (-coulombRational Q z)) (cocompact ℂ)
      (𝓝 (Q 0 - Q 1 + Q 2 - Q 3)) := by
  have hterm : ∀ k : Fin 4,
      Tendsto (fun z : ℂ => ((-1 : ℝ) ^ k.val : ℂ) * Q k / (1 - Q k / z))
        (cocompact ℂ) (𝓝 (((-1 : ℝ) ^ k.val : ℂ) * Q k)) := fun k => by
    have hinv : Tendsto (fun z : ℂ => z⁻¹) (cocompact ℂ) (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simp only [norm_inv]
      exact tendsto_inv_atTop_zero.comp tendsto_norm_cocompact_atTop
    have hdiv : Tendsto (fun z : ℂ => Q k / z) (cocompact ℂ) (𝓝 0) := by
      simpa only [div_eq_mul_inv, mul_zero] using tendsto_const_nhds.mul hinv
    have hden : Tendsto (fun z : ℂ => 1 - Q k / z) (cocompact ℂ) (𝓝 1) := by
      simpa using tendsto_const_nhds.sub hdiv
    convert (tendsto_const_nhds (x := ((-1 : ℝ) ^ k.val : ℂ) * Q k)).div hden one_ne_zero using 1
    simp
  have hsum : Tendsto
      (fun z : ℂ => ∑ k : Fin 4, ((-1 : ℝ) ^ k.val : ℂ) * Q k / (1 - Q k / z))
      (cocompact ℂ) (𝓝 (Q 0 - Q 1 + Q 2 - Q 3)) := by
    have h4 := (((hterm 0).add (hterm 1)).add (hterm 2)).add (hterm 3)
    have hval : ((-1 : ℝ) ^ (0 : Fin 4).val : ℂ) * Q 0 +
        ((-1 : ℝ) ^ (1 : Fin 4).val : ℂ) * Q 1 +
        ((-1 : ℝ) ^ (2 : Fin 4).val : ℂ) * Q 2 +
        ((-1 : ℝ) ^ (3 : Fin 4).val : ℂ) * Q 3 = Q 0 - Q 1 + Q 2 - Q 3 := by
      norm_num; ring
    rw [hval] at h4
    refine h4.congr (fun z => ?_)
    rw [Fin.sum_univ_four]
  have hev_ne0 : ∀ᶠ z : ℂ in cocompact ℂ, z ≠ 0 := by
    filter_upwards [(isCompact_closedBall (0 : ℂ) 0).compl_mem_cocompact] with z hz
    exact norm_pos_iff.mp (by simpa [Metric.mem_closedBall, dist_zero_right] using hz)
  have hev_neQ : ∀ k : Fin 4, ∀ᶠ z : ℂ in cocompact ℂ, z ≠ Q k := fun k => by
    filter_upwards [(isCompact_closedBall (0 : ℂ) ‖Q k‖).compl_mem_cocompact] with z hz h
    exact hz (by simp [Metric.mem_closedBall, h])
  have hev :
      (fun z : ℂ => ∑ k : Fin 4, ((-1 : ℝ) ^ k.val : ℂ) * Q k / (1 - Q k / z)) =ᶠ[cocompact ℂ]
      fun z : ℂ => z ^ 2 * (-coulombRational Q z) := by
    filter_upwards [hev_ne0, hev_neQ 0, hev_neQ 1, hev_neQ 2, hev_neQ 3] with z hz0 h0 h1 h2 h3
    have hzk : ∀ k : Fin 4, z - Q k ≠ 0 := fun k => sub_ne_zero.mpr (by
      fin_cases k <;> assumption)
    have hcharge0 : ∑ k : Fin 4, ((-1 : ℝ) ^ k.val : ℂ) * (z ^ 2 / z) = 0 := by
      rw [← Finset.sum_mul, charge_neutrality_complex, zero_mul]
    rw [coulombRational_def, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib,
      ← sub_zero (∑ k : Fin 4, -(z ^ 2 * (((-1 : ℝ) ^ k.val : ℂ) / (Q k - z))))]
    nth_rw 1 [← hcharge0]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h1k : 1 - Q k / z ≠ 0 := by
      have : 1 - Q k / z = (z - Q k) / z := by field_simp [hz0]
      rw [this]; exact div_ne_zero (hzk k) hz0
    have hqk : Q k - z = -(z - Q k) := by ring
    rw [hqk]
    field_simp [hz0, hzk k, h1k]
    ring
  exact hsum.congr' hev

/-- Exact uniqueness of the finite zero of `R` for a parallelogram (`IsParallelogram Q`):
`R z = 0` iff `z = diagonalMidpoint Q` (the second fixed point of `σ` is at `∞`). -/
theorem coulombRational_eq_zero_iff_of_isParallelogram {Q : Polygon ℂ 4}
    (hQ : Function.Injective Q) (hP : IsParallelogram Q) {z : ℂ} (hz : ∀ k : Fin 4, z ≠ Q k) :
    coulombRational Q z = 0 ↔ z = diagonalMidpoint Q := by
  have hP' : Q 0 + Q 2 = Q 1 + Q 3 := (isParallelogram_def Q).mp hP
  have hA0 : ((Q 1 - Q 2) + (Q 3 - Q 0)) = 0 := by linear_combination -hP'
  have hB : -2 * (Q 1 * (Q 3 - Q 0) + Q 0 * (Q 1 - Q 2)) ≠ 0 := by
    have hBsq : (-2 * (Q 1 * (Q 3 - Q 0) + Q 0 * (Q 1 - Q 2))) ^ 2 =
        -4 * (involutionMatrix Q).det := by
      rw [involutionMatrix_det]
      have hQ3 : Q 3 = Q 0 + Q 2 - Q 1 := by linear_combination -hP'
      rw [hQ3]; ring
    intro h0
    rw [h0, zero_pow two_ne_zero] at hBsq
    exact involutionMatrix_det_ne_zero hQ (by linear_combination hBsq / 4)
  have hd : (Q 0 - z) * (Q 1 - z) * (Q 2 - z) * (Q 3 - z) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (hz 0).symm)
      (sub_ne_zero.mpr (hz 1).symm)) (sub_ne_zero.mpr (hz 2).symm))
      (sub_ne_zero.mpr (hz 3).symm)
  rw [coulombRational_eq_div hz, div_eq_zero_iff, or_iff_left hd, coulombNumer_def, hA0, zero_mul,
    zero_sub]
  have hmid : diagonalMidpoint Q = (Q 0 + Q 2) / 2 := by
    rw [diagonalMidpoint_def, midpoint_eq_smul_add, invOf_eq_inv, Complex.real_smul]
    push_cast; ring
  have hnum_fac : -(2 * (Q 1 * (Q 3 - Q 0) + Q 0 * (Q 1 - Q 2)) * z) +
      (Q 1 * Q 2 * (Q 3 - Q 0) + Q 0 * Q 3 * (Q 1 - Q 2)) =
      -2 * (Q 1 * (Q 3 - Q 0) + Q 0 * (Q 1 - Q 2)) * (z - diagonalMidpoint Q) := by
    rw [hmid]
    have hQ3 : Q 3 = Q 0 + Q 2 - Q 1 := by linear_combination -hP'
    rw [hQ3]; ring
  rw [hnum_fac, mul_eq_zero, or_iff_right hB, sub_eq_zero]

/-- For a non-parallelogram injective quadrilateral `Q`, `R` has exactly two distinct zeros in `ℂ`,
and every zero of `R` in `ℂ \ Set.range Q` is one of them. -/
theorem exists_two_coulombRational_zeros_of_not_isParallelogram {Q : Polygon ℂ 4}
    (hQ : Function.Injective Q) (hnP : ¬ IsParallelogram Q) :
    ∃ z₁ z₂ : ℂ, z₁ ≠ z₂ ∧ (∀ k : Fin 4, z₁ ≠ Q k) ∧ (∀ k : Fin 4, z₂ ≠ Q k) ∧
      coulombRational Q z₁ = 0 ∧ coulombRational Q z₂ = 0 ∧
      ∀ z : ℂ, (∀ k : Fin 4, z ≠ Q k) → coulombRational Q z = 0 → z = z₁ ∨ z = z₂ := by
  obtain ⟨w₁, w₂, hwne, hfix⟩ := exists_two_fixedPoints_involutionGL hQ
  have hw1_fin : w₁ ≠ ∞ := fun h => by
    have h1 := (hfix w₁).mpr (Or.inl rfl)
    rw [h, involutionGL_smul_infty_eq_infty_iff] at h1
    exact hnP h1
  have hw2_fin : w₂ ≠ ∞ := fun h => by
    have h2 := (hfix w₂).mpr (Or.inr rfl)
    rw [h, involutionGL_smul_infty_eq_infty_iff] at h2
    exact hnP h2
  obtain ⟨z₁, hz₁⟩ : ∃ z₁ : ℂ, w₁ = (z₁ : OnePoint ℂ) := by
    induction w₁ using OnePoint.rec with
    | infty => exact absurd rfl hw1_fin
    | coe x => exact ⟨x, rfl⟩
  obtain ⟨z₂, hz₂⟩ : ∃ z₂ : ℂ, w₂ = (z₂ : OnePoint ℂ) := by
    induction w₂ using OnePoint.rec with
    | infty => exact absurd rfl hw2_fin
    | coe x => exact ⟨x, rfl⟩
  subst hz₁ hz₂
  have hzne : z₁ ≠ z₂ := fun h => hwne (congrArg OnePoint.some h)
  have h1fix : involutionGL hQ • (z₁ : OnePoint ℂ) = z₁ := (hfix z₁).mpr (Or.inl rfl)
  have h2fix : involutionGL hQ • (z₂ : OnePoint ℂ) = z₂ := (hfix z₂).mpr (Or.inr rfl)
  refine ⟨z₁, z₂, hzne, ne_vertex_of_fixedPoint hQ h1fix, ne_vertex_of_fixedPoint hQ h2fix,
    coulombRational_eq_zero_of_fixedPoint hQ h1fix,
    coulombRational_eq_zero_of_fixedPoint hQ h2fix, fun z hz hR => ?_⟩
  have hzfix := (coulombRational_eq_zero_iff_fixedPoint hQ hz).mp hR
  rcases (hfix z).mp hzfix with h | h <;> simp only [OnePoint.coe_eq_coe] at h
  · exact Or.inl h
  · exact Or.inr h

/-- The quadratic Hopf differential coefficient `(dW / dz)^2 = R(z)^2`. -/
@[expose, nolint defsWithUnderscore] noncomputable def quadHopfDiff (Q : Polygon ℂ 4) (z : ℂ) : ℂ :=
  (coulombRational Q z) ^ 2

theorem quadHopfDiff_def (Q : Polygon ℂ 4) (z : ℂ) :
    quadHopfDiff Q z = (coulombRational Q z) ^ 2 := rfl

theorem hasDerivAt_coulombRational {Q : Polygon ℂ 4} {z : ℂ} (hz : ∀ k : Fin 4, z ≠ Q k) :
    HasDerivAt (coulombRational Q)
      (∑ k : Fin 4, ((-1 : ℝ) ^ k.val : ℂ) / (Q k - z) ^ 2) z := by
  have hterm : ∀ k : Fin 4, HasDerivAt (fun w : ℂ => ((-1 : ℝ) ^ k.val : ℂ) / (Q k - w))
      (((-1 : ℝ) ^ k.val : ℂ) / (Q k - z) ^ 2) z := fun k => by
    have hsub : HasDerivAt (fun w : ℂ => Q k - w) (-1) z :=
      ((hasDerivAt_const z (Q k)).sub (hasDerivAt_id z)).congr_deriv (by ring)
    have hinv := hsub.inv (sub_ne_zero.mpr (hz k).symm)
    have hmul := hinv.const_mul ((-1 : ℝ) ^ k.val : ℂ)
    refine hmul.congr_deriv ?_
    ring
  have hsum := HasDerivAt.sum (u := Finset.univ) fun k _ => hterm k
  have hfun : coulombRational Q =
      ∑ k : Fin 4, fun w => ((-1 : ℝ) ^ k.val : ℂ) / (Q k - w) := by
    ext w; simp [coulombRational_def]
  rw [hfun]
  exact hsum

/-- At every finite fixed point `v` of `σ`, `quadHopfDiff Q` vanishes to at least second order:
`quadHopfDiff Q v = 0` and `HasDerivAt (quadHopfDiff Q) 0 v`. -/
theorem hasDerivAt_quadHopfDiff_of_fixedPoint {Q : Polygon ℂ 4} (hQ : Function.Injective Q)
    {v : ℂ} (hfix : involutionGL hQ • (v : OnePoint ℂ) = v) :
    quadHopfDiff Q v = 0 ∧ HasDerivAt (quadHopfDiff Q) 0 v := by
  have hv := ne_vertex_of_fixedPoint hQ hfix
  have hR0 := coulombRational_eq_zero_of_fixedPoint hQ hfix
  refine ⟨by rw [quadHopfDiff_def, hR0, zero_pow two_ne_zero], ?_⟩
  have hderiv := (hasDerivAt_coulombRational hv).pow 2
  have hfun : quadHopfDiff Q = fun w => coulombRational Q w ^ 2 := by
    ext w; simp [quadHopfDiff_def]
  rw [hfun]
  refine hderiv.congr_deriv ?_
  rw [hR0]; ring

/-- Simple root of `R(z)` at any finite fixed point `v` of `σ`: `deriv (coulombRational Q) v ≠ 0`.
-/
theorem deriv_coulombRational_ne_zero_of_fixedPoint {Q : Polygon ℂ 4}
    (hQ : Function.Injective Q) {v : ℂ} (hfix : involutionGL hQ • (v : OnePoint ℂ) = v) :
    deriv (coulombRational Q) v ≠ 0 := by
  have hv := ne_vertex_of_fixedPoint hQ hfix
  let A := (Q 1 - Q 2) + (Q 3 - Q 0)
  let B := -2 * (Q 1 * (Q 3 - Q 0) + Q 0 * (Q 1 - Q 2))
  let C := Q 1 * Q 2 * (Q 3 - Q 0) + Q 0 * Q 3 * (Q 1 - Q 2)
  let D : ℂ → ℂ := fun w => (Q 0 - w) * (Q 1 - w) * (Q 2 - w) * (Q 3 - w)
  have hD_ne : D v ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (hv 0).symm)
      (sub_ne_zero.mpr (hv 1).symm)) (sub_ne_zero.mpr (hv 2).symm))
      (sub_ne_zero.mpr (hv 3).symm)
  have hP0 : A * v ^ 2 + B * v + C = 0 := by
    have hR0 := coulombRational_eq_zero_of_fixedPoint hQ hfix
    rw [coulombRational_eq_div hv, div_eq_zero_iff, or_iff_left hD_ne, coulombNumer_def] at hR0
    convert hR0 using 1
    dsimp only [A, B, C]; ring
  have hP'_ne : 2 * A * v + B ≠ 0 := by
    have hdisc : (2 * A * v + B) ^ 2 - 4 * A * (A * v ^ 2 + B * v + C) =
        -4 * (involutionMatrix Q).det := by
      have hM : (involutionMatrix Q).det =
          (Q 1 * (Q 3 - Q 0) + Q 0 * (Q 1 - Q 2)) * (-(Q 1 * (Q 3 - Q 0) + Q 0 * (Q 1 - Q 2))) -
          (-(Q 1 * Q 2 * (Q 3 - Q 0) + Q 0 * Q 3 * (Q 1 - Q 2))) *
            ((Q 1 - Q 2) + (Q 3 - Q 0)) := by
        rw [involutionMatrix_det]; ring
      rw [hM]; dsimp only [A, B, C]; ring
    intro h0
    rw [h0, hP0, zero_pow two_ne_zero, mul_zero, sub_zero] at hdisc
    exact involutionMatrix_det_ne_zero hQ (by linear_combination hdisc / 4)
  have hopen : {w : ℂ | ∀ k : Fin 4, w ≠ Q k} ∈ 𝓝 v := by
    have hset : {w : ℂ | ∀ k : Fin 4, w ≠ Q k} = ⋂ k : Fin 4, {Q k}ᶜ := by
      ext w; simp
    rw [hset]
    exact (isOpen_iInter_of_finite fun k => isOpen_compl_singleton).mem_nhds
      (Set.mem_iInter.mpr hv)
  have hev : coulombRational Q =ᶠ[𝓝 v] fun w => (A * w ^ 2 + B * w + C) / D w := by
    filter_upwards [hopen] with w hw
    rw [coulombRational_eq_div hw, coulombNumer_def]
    congr 1; dsimp only [A, B, C]; ring
  have hP_deriv : HasDerivAt (fun w : ℂ => A * w ^ 2 + B * w + C) (2 * A * v + B) v := by
    have h1 : HasDerivAt (fun w : ℂ => A * w ^ 2) (A * (2 * v ^ 1)) v :=
      ((hasDerivAt_pow 2 v).const_mul A)
    have h2 : HasDerivAt (fun w : ℂ => B * w) B v := by
      simpa using (hasDerivAt_id v).const_mul B
    have h12 := (h1.fun_add h2).fun_add (hasDerivAt_const v C)
    refine h12.congr_deriv ?_; ring
  have hD_diff : DifferentiableAt ℂ D v := by fun_prop
  have hdiv := hP_deriv.div hD_diff.hasDerivAt hD_ne
  have hderiv_eq : HasDerivAt (coulombRational Q) ((2 * A * v + B) / D v) v := by
    refine (hdiv.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [hP0, zero_mul, sub_zero, sq]
    field_simp [hD_ne]
  rw [hderiv_eq.deriv]
  exact div_ne_zero hP'_ne hD_ne

/-- Exact double-zero property of the quadratic Hopf differential `(dW)^2 = R(z)^2 dz^2` at every
finite fixed point `v` of `σ`: `R(v)^2 = 0`, `(d/dz)(R^2)(v) = 0`, and
`(d^2/dz^2)(R^2)(v) ≠ 0`. -/
theorem deriv_deriv_quadHopfDiff_ne_zero_of_fixedPoint {Q : Polygon ℂ 4}
    (hQ : Function.Injective Q) {v : ℂ} (hfix : involutionGL hQ • (v : OnePoint ℂ) = v) :
    quadHopfDiff Q v = 0 ∧
      deriv (quadHopfDiff Q) v = 0 ∧
      deriv (deriv (quadHopfDiff Q)) v ≠ 0 := by
  have h0 := hasDerivAt_quadHopfDiff_of_fixedPoint hQ hfix
  refine ⟨h0.1, h0.2.deriv, ?_⟩
  have hv := ne_vertex_of_fixedPoint hQ hfix
  have hopen : {w : ℂ | ∀ k : Fin 4, w ≠ Q k} ∈ 𝓝 v := by
    have hset : {w : ℂ | ∀ k : Fin 4, w ≠ Q k} = ⋂ k : Fin 4, {Q k}ᶜ := by
      ext w; simp
    rw [hset]
    exact (isOpen_iInter_of_finite fun k => isOpen_compl_singleton).mem_nhds
      (Set.mem_iInter.mpr hv)
  let dR : ℂ → ℂ := fun w => ∑ k : Fin 4, ((-1 : ℝ) ^ k.val : ℂ) / (Q k - w) ^ 2
  have hev : deriv (quadHopfDiff Q) =ᶠ[𝓝 v] fun w => 2 * coulombRational Q w * dR w := by
    filter_upwards [hopen] with w hw
    have hR := hasDerivAt_coulombRational hw
    have hQ_deriv : HasDerivAt (quadHopfDiff Q) (2 * coulombRational Q w * dR w) w := by
      have hfun : quadHopfDiff Q = fun z => coulombRational Q z ^ 2 := by
        ext z; simp [quadHopfDiff_def]
      rw [hfun]
      exact (hR.pow 2).congr_deriv (by ring)
    rw [hQ_deriv.deriv]
  have hdR_diff : DifferentiableAt ℂ dR v := by
    dsimp only [dR]
    refine DifferentiableAt.fun_sum fun k _ => ?_
    refine DifferentiableAt.div (differentiableAt_const _) ?_
      (pow_ne_zero 2 (sub_ne_zero.mpr (hv k).symm))
    fun_prop
  have hR_deriv : HasDerivAt (coulombRational Q) (dR v) v := hasDerivAt_coulombRational hv
  have hR0 := coulombRational_eq_zero_of_fixedPoint hQ hfix
  have hprod : HasDerivAt (fun w => 2 * coulombRational Q w * dR w)
      ((2 * dR v) * dR v + (2 * coulombRational Q v) * deriv dR v) v :=
    (hR_deriv.const_mul 2).mul hdR_diff.hasDerivAt
  have h2_deriv : HasDerivAt (deriv (quadHopfDiff Q)) (2 * (dR v) ^ 2) v := by
    refine (hprod.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [hR0]; ring
  rw [h2_deriv.deriv]
  have hdR_ne : dR v ≠ 0 := by
    rw [← hR_deriv.deriv]
    exact deriv_coulombRational_ne_zero_of_fixedPoint hQ hfix
  exact mul_ne_zero two_ne_zero (pow_ne_zero 2 hdR_ne)

/-- Double-pole behavior of `(dW)^2 = R(z)^2 dz^2` at every corner `Q k`:
`(z - Q k)^2 * R(z)^2 → ((-1)^k)^2 = 1` as `z → Q k`. -/
theorem tendsto_sub_sq_mul_quadHopfDiff {Q : Polygon ℂ 4} (hQ : Function.Injective Q)
    (k : Fin 4) :
    Tendsto (fun z : ℂ => (z - Q k) ^ 2 * quadHopfDiff Q z) (𝓝[≠] (Q k)) (𝓝 1) := by
  have h1 := tendsto_sub_mul_neg_coulombRational hQ k
  have h2 := h1.pow 2
  have hpow : (((-1 : ℝ) ^ k.val : ℂ)) ^ 2 = 1 := by
    fin_cases k <;> norm_num
  rw [hpow] at h2
  refine h2.congr' (Eventually.of_forall fun z => ?_)
  dsimp only
  rw [quadHopfDiff_def]
  ring

/-! ### Section 7.5: Concrete Non-Vacuity Witnesses -/

/-- Concrete strictly convex non-parallelogram kite `(11, 2i, -1, -2i)` with `1 ∈ kernel`,
fixed point `1` of `σ`, `R(1) = 0`, and dual-diagonal intersection `D(1) = 1`. -/
@[expose, nolint defsWithUnderscore] def kiteQuad : Polygon ℂ 4 :=
  ⟨![11, 2 * Complex.I, -1, -2 * Complex.I]⟩

theorem isStrictlyPosConvex_kiteQuad :
    (kiteQuad.map complexToPlane).IsStrictlyPosConvex EuclideanGeometry.stdPlaneOrientation := by
  rw [isStrictlyPosConvex_complexToPlane_iff]
  intro i k hki hkr
  fin_cases i <;> fin_cases k <;> simp_all [kiteQuad] <;> norm_num

theorem isSimple_kiteQuad : kiteQuad.IsSimple ℝ :=
  (Polygon.isSimple_map_iff complexToPlane_injective).mp isStrictlyPosConvex_kiteQuad.isSimple

theorem one_mem_kernel_kiteQuad : (1 : ℂ) ∈ kernel kiteQuad := by
  rw [mem_kernel_iff]
  intro k
  rw [← mul_pos_iff_of_pos_left (by norm_num : (0 : ℝ) < 2), two_mul_triSignedArea_eq]
  fin_cases k <;> norm_num [kiteQuad]

theorem not_isParallelogram_kiteQuad : ¬ IsParallelogram kiteQuad := by
  rw [isParallelogram_def]
  intro h
  have hre := congrArg Complex.re h
  norm_num [kiteQuad] at hre

theorem coulombRational_kiteQuad_one : coulombRational kiteQuad 1 = 0 := by
  rw [coulombRational_def, Fin.sum_univ_four]
  apply Complex.ext <;>
    simp [kiteQuad, Complex.div_re, Complex.div_im, Complex.normSq_apply] <;>
    norm_num

theorem fixedPoint_kiteQuad_one :
    involutionGL isSimple_kiteQuad.injective • ((1 : ℂ) : OnePoint ℂ) = (1 : ℂ) :=
  (coulombRational_eq_zero_iff_fixedPoint isSimple_kiteQuad.injective
    (fun k h => by
      fin_cases k <;> dsimp [kiteQuad] at h
      · exact absurd (congrArg Complex.re h) (by norm_num)
      · exact absurd (congrArg Complex.im h) (by norm_num)
      · exact absurd (congrArg Complex.re h) (by norm_num)
      · exact absurd (congrArg Complex.im h) (by norm_num))).mp coulombRational_kiteQuad_one

theorem kiteQuad_one_witness :
    kiteQuad.IsSimple ℝ ∧
      ¬ IsParallelogram kiteQuad ∧
      (1 : ℂ) ∈ kernel kiteQuad ∧
      coulombRational kiteQuad 1 = 0 ∧
      fderiv ℝ (coulombPotential kiteQuad) 1 = 0 ∧
      involutionGL isSimple_kiteQuad.injective • ((1 : ℂ) : OnePoint ℂ) = (1 : ℂ) ∧
      (fanCircumsphere kiteQuad 1 0).orthRadius (complexToPlane 1) =
        (fanCircumsphere kiteQuad 1 2).orthRadius (complexToPlane 1) ∧
      (fanCircumsphere kiteQuad 1 1).orthRadius (complexToPlane 1) =
        (fanCircumsphere kiteQuad 1 3).orthRadius (complexToPlane 1) ∧
      dualDiagInter (isSimple_fixedPoint_properDualDiags isSimple_kiteQuad fixedPoint_kiteQuad_one
        (fun k => (mem_kernel_iff.mp one_mem_kernel_kiteQuad k).ne')) = complexToPlane 1 ∧
      quadHopfDiff kiteQuad 1 = 0 ∧
      deriv (quadHopfDiff kiteQuad) 1 = 0 ∧
      deriv (deriv (quadHopfDiff kiteQuad)) 1 ≠ 0 := by
  have hA : ∀ k : Fin 4, triSignedArea kiteQuad 1 k ≠ 0 :=
    fun k => (mem_kernel_iff.mp one_mem_kernel_kiteQuad k).ne'
  have hD := isSimple_fixedPoint_dualDiagInter_eq isSimple_kiteQuad fixedPoint_kiteQuad_one hA
  have hhopf := deriv_deriv_quadHopfDiff_ne_zero_of_fixedPoint isSimple_kiteQuad.injective
    fixedPoint_kiteQuad_one
  exact ⟨isSimple_kiteQuad, not_isParallelogram_kiteQuad, one_mem_kernel_kiteQuad,
    coulombRational_kiteQuad_one,
    fderiv_coulombPotential_eq_zero_of_fixedPoint
      isSimple_kiteQuad.injective fixedPoint_kiteQuad_one,
    fixedPoint_kiteQuad_one,
    fanCircumsphere_orthRadius_eq_of_fixedPoint isSimple_kiteQuad.injective fixedPoint_kiteQuad_one
      hA 0,
    fanCircumsphere_orthRadius_eq_of_fixedPoint isSimple_kiteQuad.injective fixedPoint_kiteQuad_one
      hA 1,
    hD, hhopf.1, hhopf.2.1, hhopf.2.2⟩

/-- Concrete non-cyclic rhombus `canonicalParallelogram (2 * Complex.I)` (`‖2i‖ = 2 ≠ 1`)
witnessing the non-cyclic parallelogram tangency characterization, dual-diagonal intersection, and
Coulomb equilibrium at `v = 0`. -/
@[expose, nolint defsWithUnderscore]
def rhombusQuad : Polygon ℂ 4 := canonicalParallelogram (2 * Complex.I)

theorem zero_mem_kernel_rhombusQuad : (0 : ℂ) ∈ kernel rhombusQuad := by
  rw [mem_kernel_iff]
  intro k
  rw [← mul_pos_iff_of_pos_left (by norm_num : (0 : ℝ) < 2), two_mul_triSignedArea_eq]
  fin_cases k <;> norm_num [rhombusQuad, canonicalParallelogram_def]

theorem rhombusQuad_zero_witness :
    (2 * Complex.I).im ≠ 0 ∧ ‖2 * Complex.I‖ ≠ 1 ∧
      (∀ k : Fin 4, triSignedArea rhombusQuad 0 k ≠ 0) ∧
      coulombRational rhombusQuad 0 = 0 ∧
      ((fanCircumsphere rhombusQuad 0 0).orthRadius (complexToPlane 0) =
          (fanCircumsphere rhombusQuad 0 2).orthRadius (complexToPlane 0) ∧
        (fanCircumsphere rhombusQuad 0 1).orthRadius (complexToPlane 0) =
          (fanCircumsphere rhombusQuad 0 3).orthRadius (complexToPlane 0)) ∧
      ProperDualDiags rhombusQuad 0 := by
  have him : (2 * Complex.I).im ≠ 0 := by simp
  have hnorm : ‖2 * Complex.I‖ ≠ 1 := by simp
  have hA : ∀ k : Fin 4, triSignedArea rhombusQuad 0 k ≠ 0 :=
    fun k => (mem_kernel_iff.mp zero_mem_kernel_rhombusQuad k).ne'
  have hS : rhombusQuad.IsSimple ℝ := by
    have hpos : (rhombusQuad.map complexToPlane).IsStrictlyPosConvex
        EuclideanGeometry.stdPlaneOrientation := by
      rw [isStrictlyPosConvex_complexToPlane_iff]
      intro i k hki hkr
      fin_cases i <;> fin_cases k <;>
        simp_all [rhombusQuad, canonicalParallelogram_def]; norm_num
    exact (Polygon.isSimple_map_iff complexToPlane_injective).mp hpos.isSimple
  have hfix : involutionGL hS.injective • ((0 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) :=
    (involutionGL_canonicalParallelogram_fixedPoint_iff him ((0 : ℂ) : OnePoint ℂ)).mpr
      (Or.inl rfl)
  have hcr : coulombRational rhombusQuad 0 = 0 := by
    have hdm : diagonalMidpoint (canonicalParallelogram (2 * Complex.I)) = 0 := by
      simp [diagonalMidpoint_def, midpoint_eq_smul_add, invOf_eq_inv]
    have hc := coulombRational_diagonalMidpoint_eq_zero
      (isParallelogram_canonicalParallelogram (2 * Complex.I))
      (fun k h => by
        rw [hdm, canonicalParallelogram_def] at h
        fin_cases k <;> dsimp at h
        · exact absurd (congrArg Complex.re h) (by norm_num)
        · exact absurd (congrArg Complex.im h) (by norm_num)
        · exact absurd (congrArg Complex.re h) (by norm_num)
        · exact absurd (congrArg Complex.im h) (by norm_num))
    rw [hdm] at hc
    exact hc
  exact ⟨him, hnorm, hA, hcr,
    (canonicalParallelogram_tangency_iff_eq_zero him hnorm hA).mpr rfl,
    isSimple_fixedPoint_properDualDiags hS hfix hA⟩

end Papers.arxiv_2609_00917
