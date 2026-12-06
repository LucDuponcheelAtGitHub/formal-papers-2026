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

public import Papers.arxiv_2609_00917.MobiusInvolution

/-!
# Special Cases (Part 1): Tangential Quadrilaterals

Formalization of the tangential-quadrilateral half of Section 8 of Marc Alexa's *"The Discrete
Harmonic Center of a Quadrilateral"* (`arXiv:2609.00917`):

* **Tangential quadrilaterals (Proposition 8)**: unit edge directions `unitEdgeDir`, incircle
  predicate `IsTangential`, signed-distance corner inversion identity, proof that the incenter
  lies in `kernel Q` and minimizes `optEnergy Q · f` on `kernel Q` (uniquely for non-affine
  `f`), and rational non-parallelogram witness `tangentialTrapezoid`.

## Source correspondence

* `rippa_insertion.tex` (Section 8, lines `735–797`): Proposition 8 (`IsTangential`,
  `IsTangential.optEnergy_min`).

## Implementation notes

In Eq. (742) of `rippa_insertion.tex`, the signed distance of the edge through `z_k` to the
incenter `0` is written `r = Im(z_k \bar u_k)` alongside positive area `A_k > 0`; for a
counterclockwise quadrilateral `A_k = (1/2) |e_k| Im(\bar s_k u_k) > 0`, so `Im(z_k \bar u_k)` is
`-r_inradius < 0` while `Im(\bar z_k u_k) = r_inradius > 0`.

## Formalization Notes

None.
-/

public section

open Complex EuclideanGeometry Matrix
open scoped ComplexConjugate EuclideanGeometry MatrixGroups OnePoint RealInnerProductSpace

namespace Papers.arxiv_2609_00917

private lemma complex_star_mul_eq_norm_sq' (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, normSq_eq_norm_sq, Complex.ofReal_pow]

/-! ### Section 8.1: Tangential Quadrilaterals -/

section Tangential

/-- Unit directed edge vector `u_k = e_k / |e_k|` of a quadrilateral `Q`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def unitEdgeDir (Q : Polygon ℂ 4) (k : Fin 4) : ℂ :=
  edgeVec Q k / (‖edgeVec Q k‖ : ℂ)

theorem unitEdgeDir_def (Q : Polygon ℂ 4) (k : Fin 4) :
    unitEdgeDir Q k = edgeVec Q k / (‖edgeVec Q k‖ : ℂ) := rfl

/-- If `edgeVec Q k ≠ 0`, `unitEdgeDir Q k` has unit norm. -/
theorem norm_unitEdgeDir {Q : Polygon ℂ 4} {k : Fin 4} (he : edgeVec Q k ≠ 0) :
    ‖unitEdgeDir Q k‖ = 1 := by
  rw [unitEdgeDir_def, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
    div_self (norm_ne_zero_iff.mpr he)]

/-- If `edgeVec Q k ≠ 0`, `unitEdgeDir Q k * star (unitEdgeDir Q k) = 1`. -/
theorem unitEdgeDir_mul_star {Q : Polygon ℂ 4} {k : Fin 4} (he : edgeVec Q k ≠ 0) :
    unitEdgeDir Q k * star (unitEdgeDir Q k) = 1 := by
  rw [complex_star_mul_eq_norm_sq', norm_unitEdgeDir he, one_pow, Complex.ofReal_one]

/-- Algebraic corner inversion formula under the signed-distance convention `Im((Q k - c) *
star (u k)) = r'`, matching `z_k = 2 i r' / (star u_k + star u_{k-1})` whenever consecutive edges
are neither equal nor opposite. -/
theorem tangential_corner_eq_of_signedDist {Q : Polygon ℂ 4} {c : ℂ} {r' : ℝ} {k : Fin 4}
    (he0 : edgeVec Q k ≠ 0) (he1 : edgeVec Q (k - 1) ≠ 0)
    (h1 : ((Q k - c) * star (unitEdgeDir Q k)).im = r')
    (h2 : ((Q k - c) * star (unitEdgeDir Q (k - 1))).im = r')
    (hne : unitEdgeDir Q k ≠ unitEdgeDir Q (k - 1))
    (hsum : unitEdgeDir Q k + unitEdgeDir Q (k - 1) ≠ 0) :
    Q k - c = (2 * Complex.I * (r' : ℂ)) /
      (star (unitEdgeDir Q k) + star (unitEdgeDir Q (k - 1))) := by
  set z := Q k - c; set u := unitEdgeDir Q k; set v := unitEdgeDir Q (k - 1)
  have hu : u * star u = 1 := unitEdgeDir_mul_star he0
  have hv : v * star v = 1 := unitEdgeDir_mul_star he1
  have him_eq : ∀ w : ℂ, 2 * Complex.I * (w.im : ℂ) = w - star w := fun w ↦ by
    apply Complex.ext <;> simp; ring
  have heq1 : 2 * Complex.I * (r' : ℂ) = z * star u - star z * u := by
    rw [← h1, him_eq]; simp only [star_mul, star_star]; ring
  have heq2 : 2 * Complex.I * (r' : ℂ) = z * star v - star z * v := by
    rw [← h2, him_eq]; simp only [star_mul, star_star]; ring
  have hmul1 : 2 * Complex.I * (r' : ℂ) * star u = z * (star u) ^ 2 - star z := by
    calc 2 * Complex.I * (r' : ℂ) * star u = (z * star u - star z * u) * star u := by rw [heq1]
      _ = z * (star u) ^ 2 - star z * (u * star u) := by ring
      _ = z * (star u) ^ 2 - star z := by rw [hu, mul_one]
  have hmul2 : 2 * Complex.I * (r' : ℂ) * star v = z * (star v) ^ 2 - star z := by
    calc 2 * Complex.I * (r' : ℂ) * star v = (z * star v - star z * v) * star v := by rw [heq2]
      _ = z * (star v) ^ 2 - star z * (v * star v) := by ring
      _ = z * (star v) ^ 2 - star z := by rw [hv, mul_one]
  have hdiff_ne : star u - star v ≠ 0 :=
    fun h0 ↦ hne (star_injective (sub_eq_zero.mp h0))
  have hsum_ne : star u + star v ≠ 0 := fun h0 ↦ hsum (by
    have := congrArg star h0; simpa [star_add] using this)
  have hcancel : 2 * Complex.I * (r' : ℂ) = z * (star u + star v) :=
    mul_right_cancel₀ hdiff_ne (by linear_combination hmul1 - hmul2)
  exact (eq_div_iff hsum_ne).mpr hcancel.symm

private lemma complexToPlane_injective' : Function.Injective complexToPlane := fun a b h ↦ by
  apply Complex.ext
  · simpa using congrArg (fun p ↦ p 0) h
  · simpa using congrArg (fun p ↦ p 1) h

/-- A counterclockwise quadrilateral `Q : Polygon ℂ 4` is **tangential** with incenter `c` and
positive inradius `r > 0` if all edges are nonzero and every corner satisfies the unit-normal
incircle signed-distance equations `Im(star (Q k - c) * u_k) = r` and
`Im(star (Q k - c) * u_{k-1}) = r`. -/
structure IsTangential (Q : Polygon ℂ 4) (c : ℂ) (r : ℝ) : Prop where
  radius_pos : 0 < r
  edgeVec_ne_zero : ∀ k : Fin 4, edgeVec Q k ≠ 0
  signedDist_curr : ∀ k : Fin 4, (star (Q k - c) * unitEdgeDir Q k).im = r
  signedDist_prev : ∀ k : Fin 4, (star (Q k - c) * unitEdgeDir Q (k - 1)).im = r

theorem isTangential_iff {Q : Polygon ℂ 4} {c : ℂ} {r : ℝ} :
    IsTangential Q c r ↔
      0 < r ∧ (∀ k : Fin 4, edgeVec Q k ≠ 0) ∧
        (∀ k : Fin 4, (star (Q k - c) * unitEdgeDir Q k).im = r) ∧
        (∀ k : Fin 4, (star (Q k - c) * unitEdgeDir Q (k - 1)).im = r) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- For any counterclockwise tangential quadrilateral, `2 * A_k(c) = ‖e_k‖ * r > 0`. -/
theorem IsTangential.two_mul_triSignedArea {Q : Polygon ℂ 4} {c : ℂ} {r : ℝ}
    (hT : IsTangential Q c r) (k : Fin 4) :
    2 * triSignedArea Q c k = ‖edgeVec Q k‖ * r := by
  have he := hT.edgeVec_ne_zero k
  have hnorm : (‖edgeVec Q k‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr he)
  have hedge : edgeVec Q k = (‖edgeVec Q k‖ : ℂ) * unitEdgeDir Q k := by
    rw [unitEdgeDir_def, mul_div_cancel₀ _ hnorm]
  rw [triSignedArea_def, spokeVec_def, spokeVec_def,
    show Q (k + 1) - c = (Q k - c) + edgeVec Q k by rw [edgeVec_def]; ring]
  have him0 : (star (Q k - c) * (Q k - c)).im = 0 := by
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_im]
  rw [mul_add, Complex.add_im, him0, zero_add]
  nth_rw 1 [hedge]
  rw [show star (Q k - c) * ((‖edgeVec Q k‖ : ℂ) * unitEdgeDir Q k) =
      (‖edgeVec Q k‖ : ℂ) * (star (Q k - c) * unitEdgeDir Q k) by ring,
    Complex.im_ofReal_mul, hT.signedDist_curr k]
  ring

/-- The incenter of a tangential quadrilateral lies in `kernel Q`. -/
theorem IsTangential.mem_kernel {Q : Polygon ℂ 4} {c : ℂ} {r : ℝ} (hT : IsTangential Q c r) :
    c ∈ kernel Q := by
  rw [mem_kernel_iff]
  intro k
  have h2 := hT.two_mul_triSignedArea k
  have hpos : 0 < ‖edgeVec Q k‖ * r :=
    mul_pos (norm_pos_iff.mpr (hT.edgeVec_ne_zero k)) hT.radius_pos
  linarith

/-- Consecutive unit edge vectors of a tangential quadrilateral are never opposite. -/
theorem IsTangential.unitEdgeDir_add_prev_ne_zero {Q : Polygon ℂ 4} {c : ℂ} {r : ℝ}
    (hT : IsTangential Q c r) (k : Fin 4) :
    unitEdgeDir Q k + unitEdgeDir Q (k - 1) ≠ 0 := by
  intro h0
  have hprev : unitEdgeDir Q (k - 1) = -unitEdgeDir Q k := eq_neg_of_add_eq_zero_right h0
  have hc1 := hT.signedDist_curr k; have hc2 := hT.signedDist_prev k
  rw [hprev, mul_neg, Complex.neg_im, hc1] at hc2
  linarith [hT.radius_pos]

/-- Strict positive convexity implies consecutive unit edge directions are distinct. -/
theorem IsTangential.unitEdgeDir_ne_prev_of_isStrictlyPosConvex {Q : Polygon ℂ 4} {c : ℂ} {r : ℝ}
    (hT : IsTangential Q c r)
    (hConv : (Q.map complexToPlane).IsStrictlyPosConvex stdPlaneOrientation) (k : Fin 4) :
    unitEdgeDir Q k ≠ unitEdgeDir Q (k - 1) := by
  intro heq
  have hpos := hConv.areaForm_edgeVec_pos (k - 1)
  have hrot : finRotate 4 (k - 1) = k := by fin_cases k <;> rfl
  rw [hrot] at hpos
  have harea : stdPlaneOrientation.areaForm ((Q.map complexToPlane).edgeVec (k - 1))
      ((Q.map complexToPlane).edgeVec k) =
      (star (edgeVec Q (k - 1)) * edgeVec Q k).im := by
    simp only [Polygon.edgeVec_def, Polygon.map_apply, stdPlaneOrientation_areaForm_apply,
      vsub_eq_sub, PiLp.sub_apply, complexToPlane_apply, Fin.isValue]
    have hrot' : finRotate 4 k = k + 1 := by fin_cases k <;> rfl
    have hsub : k - 1 + 1 = k := sub_add_cancel k 1
    rw [hrot, hrot', edgeVec_def, edgeVec_def, hsub, Complex.star_def, Complex.mul_im,
      Complex.conj_re, Complex.conj_im]
    simp only [Complex.sub_re, Complex.sub_im, show ((1 : Fin 2) = 0) ↔ False by decide,
      ite_true, ite_false]
    ring
  rw [harea] at hpos
  have hedge1 : edgeVec Q (k - 1) = (‖edgeVec Q (k - 1)‖ : ℂ) * unitEdgeDir Q (k - 1) := by
    rw [unitEdgeDir_def, mul_div_cancel₀ _
      (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hT.edgeVec_ne_zero (k - 1))))]
  have hedge2 : edgeVec Q k = (‖edgeVec Q k‖ : ℂ) * unitEdgeDir Q k := by
    rw [unitEdgeDir_def, mul_div_cancel₀ _
      (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hT.edgeVec_ne_zero k)))]
  have him : (star (edgeVec Q (k - 1)) * edgeVec Q k).im = 0 := by
    rw [hedge1, hedge2, heq, star_mul, Complex.star_def, Complex.conj_ofReal]
    rw [show (starRingEnd ℂ (unitEdgeDir Q (k - 1)) * (‖edgeVec Q (k - 1)‖ : ℂ)) *
        ((‖edgeVec Q k‖ : ℂ) * unitEdgeDir Q (k - 1)) =
      ((‖edgeVec Q (k - 1)‖ * ‖edgeVec Q k‖ : ℝ) : ℂ) *
        (starRingEnd ℂ (unitEdgeDir Q (k - 1)) * unitEdgeDir Q (k - 1)) by push_cast; ring]
    rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.im_ofReal_mul, Complex.ofReal_im, mul_zero]
  linarith

/-- Explicit corner vector identity `Q k - c = -(2 i r) / (star u_k + star u_{k-1})`. -/
theorem IsTangential.corner_eq {Q : Polygon ℂ 4} {c : ℂ} {r : ℝ} (hT : IsTangential Q c r)
    {k : Fin 4} (hne : unitEdgeDir Q k ≠ unitEdgeDir Q (k - 1)) :
    Q k - c = -(2 * Complex.I * (r : ℂ)) /
      (star (unitEdgeDir Q k) + star (unitEdgeDir Q (k - 1))) := by
  have hneg : ∀ j : Fin 4, ((Q k - c) * star (unitEdgeDir Q j)).im =
      -(star (Q k - c) * unitEdgeDir Q j).im := fun j ↦ by
    have hconj : star ((Q k - c) * star (unitEdgeDir Q j)) =
        star (Q k - c) * unitEdgeDir Q j := by rw [star_mul, star_star, mul_comm]
    rw [← hconj, Complex.star_def, Complex.conj_im, neg_neg]
  have hres := tangential_corner_eq_of_signedDist (hT.edgeVec_ne_zero k)
    (hT.edgeVec_ne_zero (k - 1)) (by rw [hneg k, hT.signedDist_curr k])
    (by rw [hneg (k - 1), hT.signedDist_prev k]) hne (hT.unitEdgeDir_add_prev_ne_zero k)
  simpa [Complex.ofReal_neg, mul_neg, neg_div] using hres

/-- Alternating reciprocal sum `R(z) = ∑_k (-1)^k / (z_k - z)` vanishes iff `z` satisfies the
fixed-point quadratic of `involutionMatrix Q`. -/
theorem alternating_recip_eq_zero_iff_involution_quad {Q : Polygon ℂ 4} {z : ℂ}
    (hne : ∀ k : Fin 4, Q k - z ≠ 0) :
    (∑ k : Fin 4, ((-1 : ℂ) ^ (k : ℕ)) / (Q k - z) = 0) ↔
      ((Q 1 - Q 2) + (Q 3 - Q 0)) * z ^ 2 -
        2 * (Q 1 * (Q 3 - Q 0) + Q 0 * (Q 1 - Q 2)) * z +
        (Q 1 * Q 2 * (Q 3 - Q 0) + Q 0 * Q 3 * (Q 1 - Q 2)) = 0 := by
  have hsum : ∑ k : Fin 4, ((-1 : ℂ) ^ (k : ℕ)) / (Q k - z) =
      ((Q 0 - z)⁻¹ - (Q 1 - z)⁻¹) + ((Q 2 - z)⁻¹ - (Q 3 - z)⁻¹) := by
    rw [Fin.sum_univ_four]
    simp only [Fin.val_zero, Fin.val_one, show (2 : Fin 4).val = 2 by rfl,
      show (3 : Fin 4).val = 3 by rfl]
    norm_num [one_div]; ring
  have hprod : (Q 0 - z) * (Q 1 - z) * (Q 2 - z) * (Q 3 - z) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (hne 0) (hne 1)) (hne 2)) (hne 3)
  have hid : (((Q 0 - z)⁻¹ - (Q 1 - z)⁻¹) + ((Q 2 - z)⁻¹ - (Q 3 - z)⁻¹)) *
      ((Q 0 - z) * (Q 1 - z) * (Q 2 - z) * (Q 3 - z)) =
      ((Q 1 - Q 2) + (Q 3 - Q 0)) * z ^ 2 -
        2 * (Q 1 * (Q 3 - Q 0) + Q 0 * (Q 1 - Q 2)) * z +
        (Q 1 * Q 2 * (Q 3 - Q 0) + Q 0 * Q 3 * (Q 1 - Q 2)) := by
    field_simp [hne 0, hne 1, hne 2, hne 3]; ring
  rw [hsum]
  exact ⟨fun h0 ↦ by rw [h0, zero_mul] at hid; exact hid.symm,
    fun hq ↦ by rw [hq] at hid; exact (mul_eq_zero.mp hid).resolve_right hprod⟩

/-- Telescoping cancellation proving `involutionGL hQ • (c : OnePoint ℂ) = c` for a tangential
quadrilateral's incenter `c`. -/
theorem IsTangential.involutionGL_fixedPoint {Q : Polygon ℂ 4} {c : ℂ} {r : ℝ}
    (hQ : Function.Injective Q) (hT : IsTangential Q c r)
    (hdir : ∀ k : Fin 4, unitEdgeDir Q k ≠ unitEdgeDir Q (k - 1)) :
    involutionGL hQ • (c : OnePoint ℂ) = c := by
  have hc_ker : c ∈ kernel Q := hT.mem_kernel
  have hne : ∀ k : Fin 4, Q k - c ≠ 0 := fun k ↦ by
    rw [← spokeVec_def]
    exact spokeVec_ne_zero_of_triSignedArea_ne_zero (fun j ↦ (mem_kernel_iff.mp hc_ker j).ne') k
  rw [involutionGL_smul_coe_eq_self_iff, ← alternating_recip_eq_zero_iff_involution_quad hne]
  have hr_ne : (2 * Complex.I * (r : ℂ)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr hT.radius_pos.ne')
  have hterm : ∀ k : Fin 4, ((-1 : ℂ) ^ (k : ℕ)) / (Q k - c) =
      -(2 * Complex.I * (r : ℂ))⁻¹ *
        (((-1 : ℂ) ^ (k : ℕ)) * (star (unitEdgeDir Q k) + star (unitEdgeDir Q (k - 1)))) := by
    intro k; rw [hT.corner_eq (hdir k)]; field_simp [hr_ne]
  simp_rw [hterm, ← Finset.mul_sum]
  have hsum_zero : ∑ k : Fin 4,
      ((-1 : ℂ) ^ (k : ℕ)) * (star (unitEdgeDir Q k) + star (unitEdgeDir Q (k - 1))) = 0 := by
    rw [Fin.sum_univ_four]
    simp only [Fin.val_zero, Fin.val_one, show (2 : Fin 4).val = 2 by rfl,
      show (3 : Fin 4).val = 3 by rfl, show (0 : Fin 4) - 1 = 3 by rfl,
      show (1 : Fin 4) - 1 = 0 by rfl, show (2 : Fin 4) - 1 = 1 by rfl,
      show (3 : Fin 4) - 1 = 2 by rfl]
    norm_num; ring
  rw [hsum_zero, mul_zero]

/-- For a simple tangential quadrilateral `Q` with incenter `c`, `hopfDiff Q f c = 0`, and `c`
minimizes `optEnergy Q · f` over `kernel Q` for every `f` (uniquely for non-affine `f`). -/
theorem IsTangential.hopfDiff_eq_zero {Q : Polygon ℂ 4} {c : ℂ} {r : ℝ}
    (hS : Q.IsSimple ℝ) (hT : IsTangential Q c r)
    (hdir : ∀ k : Fin 4, unitEdgeDir Q k ≠ unitEdgeDir Q (k - 1)) (f : Fin 4 → ℝ) :
    hopfDiff Q f c = 0 :=
  hopfDiff_eq_zero_of_fixedPoint hS (hT.involutionGL_fixedPoint hS.injective hdir)
    (fun k ↦ (mem_kernel_iff.mp hT.mem_kernel k).ne')
    (cotWeightSum_pos_of_mem_kernel hT.mem_kernel).ne' f

theorem IsTangential.optEnergy_min {Q : Polygon ℂ 4} {c : ℂ} {r : ℝ}
    (hS : Q.IsSimple ℝ) (hT : IsTangential Q c r)
    (hdir : ∀ k : Fin 4, unitEdgeDir Q k ≠ unitEdgeDir Q (k - 1)) (f : Fin 4 → ℝ) :
    IsMinOn (fun z ↦ optEnergy Q z f) (kernel Q) c :=
  fun _ hz ↦ optEnergy_min_of_fixedPoint_mem_kernel hS hT.mem_kernel
    (hT.involutionGL_fixedPoint hS.injective hdir) f hz

theorem IsTangential.optEnergy_strict_min_of_nonAffine {Q : Polygon ℂ 4} {c : ℂ} {r : ℝ}
    (hS : Q.IsSimple ℝ) (hT : IsTangential Q c r)
    (hdir : ∀ k : Fin 4, unitEdgeDir Q k ≠ unitEdgeDir Q (k - 1)) {f : Fin 4 → ℝ}
    (hf : ¬ isAffineData Q f) {z : ℂ} (hz : z ∈ kernel Q) (hne : z ≠ c) :
    optEnergy Q c f < optEnergy Q z f := by
  have hmin := hT.optEnergy_min hS hdir f
  by_contra hle
  have hle' : optEnergy Q z f ≤ optEnergy Q c f := not_lt.mp hle
  have hmid_mem : (1 / 2 : ℝ) • c + (1 / 2 : ℝ) • z ∈ kernel Q :=
    convex_kernel Q hT.mem_kernel hz (by norm_num) (by norm_num) (by norm_num)
  have hsc := (strictConvexOn_optEnergy hf).2 hT.mem_kernel hz hne.symm
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hm : optEnergy Q c f ≤ optEnergy Q ((1 / 2 : ℝ) • c + (1 / 2 : ℝ) • z) f := hmin hmid_mem
  simp only [smul_eq_mul] at hsc hm; linarith

theorem IsTangential.optEnergy_min_of_isStrictlyPosConvex {Q : Polygon ℂ 4} {c : ℂ} {r : ℝ}
    (hConv : (Q.map complexToPlane).IsStrictlyPosConvex stdPlaneOrientation)
    (hT : IsTangential Q c r) (f : Fin 4 → ℝ) :
    IsMinOn (fun z ↦ optEnergy Q z f) (kernel Q) c :=
  hT.optEnergy_min ((Polygon.isSimple_map_iff complexToPlane_injective').mp hConv.isSimple)
    (fun k ↦ hT.unitEdgeDir_ne_prev_of_isStrictlyPosConvex hConv k) f

/-- Rational tangential right trapezoid `(1 - i, 1 + i, -1/3 + i, -3 - i)` circumscribing the
unit circle (`c = 0`, `r = 1`). It is strictly convex, simple, and not a parallelogram. -/
@[expose, nolint defsWithUnderscore]
noncomputable def tangentialTrapezoid : Polygon ℂ 4 :=
  ⟨![1 - Complex.I, 1 + Complex.I, (-1 / 3 : ℝ) + Complex.I, (-3 : ℝ) - Complex.I]⟩

/-- Vertex `0` of `tangentialTrapezoid`. -/
theorem tangentialTrapezoid_zero : tangentialTrapezoid 0 = 1 - Complex.I := rfl

/-- Vertex `1` of `tangentialTrapezoid`. -/
theorem tangentialTrapezoid_one : tangentialTrapezoid 1 = 1 + Complex.I := rfl

/-- Vertex `2` of `tangentialTrapezoid`. -/
theorem tangentialTrapezoid_two : tangentialTrapezoid 2 = (-1 / 3 : ℝ) + Complex.I := rfl

/-- Vertex `3` of `tangentialTrapezoid`. -/
theorem tangentialTrapezoid_three : tangentialTrapezoid 3 = (-3 : ℝ) - Complex.I := rfl

theorem tangentialTrapezoid_isStrictlyPosConvex :
    (tangentialTrapezoid.map complexToPlane).IsStrictlyPosConvex stdPlaneOrientation := by
  refine ⟨by norm_num, fun i k hki hkr ↦ ?_⟩
  rw [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def, Polygon.map_apply,
    Polygon.map_apply, Polygon.map_apply, vsub_eq_sub, vsub_eq_sub,
    stdPlaneOrientation_areaForm_apply]
  simp only [finRotate_apply, PiLp.sub_apply, complexToPlane_apply]
  fin_cases i <;> fin_cases k <;> simp_all [tangentialTrapezoid] <;> norm_num

theorem tangentialTrapezoid_isSimple : tangentialTrapezoid.IsSimple ℝ :=
  (Polygon.isSimple_map_iff complexToPlane_injective').mp
    tangentialTrapezoid_isStrictlyPosConvex.isSimple

theorem tangentialTrapezoid_not_isParallelogram : ¬ IsParallelogram tangentialTrapezoid := by
  intro hp
  have h := congrArg Complex.re ((isParallelogram_def _).mp hp)
  simp [tangentialTrapezoid] at h; norm_num at h

private lemma edgeVec_tangentialTrapezoid (k : Fin 4) :
    edgeVec tangentialTrapezoid k =
      ![2 * Complex.I, ((-4 / 3 : ℝ) : ℂ),
        ((-8 / 3 : ℝ) : ℂ) + (-2 : ℝ) * Complex.I, ((4 : ℝ) : ℂ)] k := by
  fin_cases k <;> dsimp <;>
  · simp only [edgeVec_def, tangentialTrapezoid]
    apply Complex.ext <;> simp <;> norm_num

private lemma norm_edgeVec_tangentialTrapezoid (k : Fin 4) :
    ‖edgeVec tangentialTrapezoid k‖ = ![2, 4 / 3, 10 / 3, 4] k := by
  rw [edgeVec_tangentialTrapezoid]
  fin_cases k <;> dsimp
  · rw [Complex.norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]
  · rw [Complex.norm_real, Real.norm_of_nonpos (by norm_num)]; norm_num
  · rw [Complex.norm_def, Complex.normSq_apply]
    have hre : (((-8 / 3 : ℝ) : ℂ) + (-2 : ℝ) * Complex.I).re = -8 / 3 := by simp
    have him : (((-8 / 3 : ℝ) : ℂ) + (-2 : ℝ) * Complex.I).im = -2 := by simp
    rw [hre, him, show (-8 / 3 : ℝ) * (-8 / 3) + (-2) * (-2) = (10 / 3) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  · norm_num

theorem tangentialTrapezoid_isTangential : IsTangential tangentialTrapezoid 0 1 := by
  have he : ∀ k : Fin 4, edgeVec tangentialTrapezoid k ≠ 0 := fun k h0 ↦ by
    have hn := norm_edgeVec_tangentialTrapezoid k
    rw [h0, norm_zero] at hn
    fin_cases k <;> norm_num at hn
  have hdir : ∀ k : Fin 4, unitEdgeDir tangentialTrapezoid k =
      ![Complex.I, -1, (-4 / 5 : ℝ) + (-3 / 5 : ℝ) * Complex.I, 1] k := fun k ↦ by
    rw [unitEdgeDir_def, norm_edgeVec_tangentialTrapezoid k, edgeVec_tangentialTrapezoid k]
    fin_cases k <;> dsimp <;>
    · rw [div_eq_iff (by norm_num)]
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> norm_num
  refine ⟨by norm_num, he, fun k ↦ ?_, fun k ↦ ?_⟩ <;>
  · rw [hdir]
    fin_cases k <;> dsimp <;>
    · simp only [tangentialTrapezoid, sub_zero, Complex.mul_im, Complex.conj_re, Complex.conj_im]
      norm_num

theorem tangentialTrapezoid_min_at_zero (f : Fin 4 → ℝ) :
    IsMinOn (fun z ↦ optEnergy tangentialTrapezoid z f) (kernel tangentialTrapezoid) 0 :=
  tangentialTrapezoid_isTangential.optEnergy_min_of_isStrictlyPosConvex
    tangentialTrapezoid_isStrictlyPosConvex f

end Tangential

end Papers.arxiv_2609_00917
