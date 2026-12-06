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

public import PaperLib.Geometry.Euclidean.RadicalAxis
public import Mathlib.Geometry.Euclidean.Circumcenter
public import Papers.arxiv_2609_00917.MobiusInvolution
public import Papers.arxiv_2609_00917.TangentialQuadrilateral

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Special Cases: Tangential and Cyclic Quadrilaterals

Formalization of Section 8 of Marc Alexa's *"The Discrete Harmonic Center of a Quadrilateral"*
(`arXiv:2609.00917`):

* **Tangential quadrilaterals (Proposition 8)**: unit edge directions `unitEdgeDir`, incircle
  predicate `IsTangential`, signed-distance corner inversion identity, proof that the incenter
  lies in `kernel Q` and minimizes `optEnergy Q · f` on `kernel Q` (uniquely for non-affine
  `f`), and rational non-parallelogram witness `tangentialTrapezoid`.
* **Cyclic quadrilaterals (Lemma 7, Proposition 9, Remarks)**: orthogonal spheres
  `IsOrthogonalSpheres`, fixed-point characterization on orthogonal hyperbolic diagonals, radical
  axis collinearity of `(Γ.center, P, z*, z̃*)`, power-of-a-point closed-form radii
  `(R/d)(R ± √(R^2 - d^2))`, rational witness `cyclicRationalQuad`, triangulation-independent
  `circumcenterOfMass`, and non-collinearity counterexample on non-cyclic `tangentialTrapezoid`.

## Source correspondence

* `rippa_insertion.tex` (Section 8): Proposition 8 (`IsTangential`, `IsTangential.optEnergy_min`),
  Lemma 7 (`collinear_of_orthogonal_hyperbolic_diagonals`), Proposition 9
  (`dist_center_fixedPoints_eq`), Remark on `circumcenterOfMass`
  (`not_collinear_circumcenterOfMass_tangentialTrapezoid`).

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

private lemma complexToPlane_dist (z w : ℂ) :
    dist (complexToPlane z) (complexToPlane w) = dist z w := by
  rw [Complex.dist_eq, EuclideanSpace.dist_eq]
  have h0 : (complexToPlane z 0 - complexToPlane w 0) = (z - w).re := by simp
  have h1 : (complexToPlane z 1 - complexToPlane w 1) = (z - w).im := by simp
  rw [Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, h0, h1, Complex.norm_eq_sqrt_sq_add_sq]
  simp [sq_abs]

private lemma complexToPlane_injective : Function.Injective complexToPlane := by
  intro z w h
  have := complexToPlane_dist z w
  rw [h, dist_self, eq_comm, dist_eq_zero] at this
  exact this

private lemma complexToPlane_affineSpan_pair {a b w : ℂ} :
    complexToPlane w ∈ line[ℝ, complexToPlane a, complexToPlane b] ↔ w ∈ line[ℝ, a, b] := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq, mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨t, complexToPlane_injective ?_⟩
    rw [← ht]
    ext i
    fin_cases i <;> simp [AffineMap.lineMap_apply_module, Complex.real_smul]
  · rintro ⟨t, rfl⟩
    refine ⟨t, ?_⟩
    ext i
    fin_cases i <;> simp [AffineMap.lineMap_apply_module, Complex.real_smul]

private lemma complex_norm_sq_eq (z : ℂ) : (star z * z).re = ‖z‖ ^ 2 := by
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

private lemma complex_norm_sub_sq (z w : ℂ) :
    ‖z - w‖ ^ 2 = ‖z‖ ^ 2 - 2 * (star w * z).re + ‖w‖ ^ 2 := by
  have hre : (star w * z).re = (star z * w).re := by
    rw [← Complex.conj_re (star w * z), ← Complex.star_def, star_mul, star_star, mul_comm]
  have hexp : (star (z - w) * (z - w)).re =
      (star z * z).re - (star z * w).re - (star w * z).re + (star w * w).re := by
    rw [star_sub, sub_mul, mul_sub, mul_sub, Complex.sub_re, Complex.sub_re, Complex.sub_re]
    ring
  rw [← complex_norm_sq_eq (z - w), ← complex_norm_sq_eq z, ← complex_norm_sq_eq w, hexp, hre]
  ring

private lemma complex_star_mul_eq_norm_sq (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, normSq_eq_norm_sq, Complex.ofReal_pow]

/-! ### Section 8.2: Cyclic Quadrilaterals, Hyperbolic Diagonals, and Circumcenter of Mass -/

section Cyclic

/-- Two Euclidean spheres `s₁, s₂` meet **orthogonally** when `dist s₁.center s₂.center ^ 2 =
s₁.radius ^ 2 + s₂.radius ^ 2`. -/
@[nolint defsWithUnderscore]
def IsOrthogonalSpheres {P : Type*} [MetricSpace P] (s₁ s₂ : Sphere P) : Prop :=
  dist s₁.center s₂.center ^ 2 = s₁.radius ^ 2 + s₂.radius ^ 2

theorem isOrthogonalSpheres_def {P : Type*} [MetricSpace P] (s₁ s₂ : Sphere P) :
    IsOrthogonalSpheres s₁ s₂ ↔
      dist s₁.center s₂.center ^ 2 = s₁.radius ^ 2 + s₂.radius ^ 2 := Iff.rfl

theorem IsOrthogonalSpheres.symm {P : Type*} [MetricSpace P] {s₁ s₂ : Sphere P}
    (h : IsOrthogonalSpheres s₁ s₂) : IsOrthogonalSpheres s₂ s₁ := by
  simpa only [IsOrthogonalSpheres, dist_comm, add_comm] using h

theorem IsOrthogonalSpheres.power_center_eq {P : Type*} [MetricSpace P] {s₁ s₂ : Sphere P}
    (h : IsOrthogonalSpheres s₁ s₂) :
    s₂.power s₁.center = s₁.radius ^ 2 := by
  rw [Sphere.power, h]; ring

theorem IsOrthogonalSpheres.center_ne {P : Type*} [MetricSpace P] {s₁ s₂ : Sphere P}
    (h : IsOrthogonalSpheres s₁ s₂) (hr : 0 < s₁.radius) :
    s₁.center ≠ s₂.center := by
  intro heq
  rw [isOrthogonalSpheres_def, heq, dist_self, zero_pow two_ne_zero] at h
  linarith [sq_pos_of_pos hr, sq_nonneg s₂.radius]

private lemma complex_orth_re_dot {O o : ℂ} {R r : ℝ} (horth : dist o O ^ 2 = R ^ 2 + r ^ 2)
    {z : ℂ} (hzo : dist z o = r) (hzO : dist z O = R) :
    (star (o - O) * (z - O)).re = R ^ 2 := by
  have ho'2 : ‖o - O‖ ^ 2 = R ^ 2 + r ^ 2 := by rw [← Complex.dist_eq, horth]
  have hzO2 : ‖z - O‖ ^ 2 = R ^ 2 := by rw [← Complex.dist_eq, hzO]
  have hzo2 : ‖(z - O) - (o - O)‖ ^ 2 = r ^ 2 := by
    rw [show (z - O) - (o - O) = z - o by ring, ← Complex.dist_eq, hzo]
  linarith [complex_norm_sub_sq (z - O) (o - O)]

private lemma complex_orth_circle_eq {O o : ℂ} {R r : ℝ} (hR : 0 < R)
    (horth : dist o O ^ 2 = R ^ 2 + r ^ 2) {a b w : ℂ} (hab : a ≠ b)
    (haO : dist a O = R) (hbO : dist b O = R)
    (hao : dist a o = r) (hbo : dist b o = r) (hwo : dist w o = r) :
    star (w - O) * (((a - O) + (b - O)) * (w - O) - 2 * (a - O) * (b - O)) =
      2 * (R ^ 2 : ℂ) * (w - O) - (R ^ 2 : ℂ) * ((a - O) + (b - O)) := by
  set a' := a - O; set b' := b - O; set z := w - O; set o' := o - O
  have hnorm_a' : ‖a'‖ = R := by simpa [a', Complex.dist_eq] using haO
  have hnorm_b' : ‖b'‖ = R := by simpa [b', Complex.dist_eq] using hbO
  have hre_a : (star o' * a').re = R ^ 2 := complex_orth_re_dot horth hao haO
  have hre_b : (star o' * b').re = R ^ 2 := complex_orth_re_dot horth hbo hbO
  have hsum_ne : a' + b' ≠ 0 := fun h0 ↦ by
    have h0' : (star o' * (a' + b')).re = 0 := by rw [h0, mul_zero, Complex.zero_re]
    rw [mul_add, Complex.add_re, hre_a, hre_b] at h0'
    linarith [sq_pos_of_pos hR]
  have him_ne : (star a' * b').im ≠ 0 := by
    intro him
    have haa : a' * star a' = ((R ^ 2 : ℝ) : ℂ) := by rw [complex_star_mul_eq_norm_sq, hnorm_a']
    have ha_ne : star a' ≠ 0 := star_ne_zero.mpr (norm_pos_iff.mp (by rw [hnorm_a']; exact hR))
    set u : ℝ := (star a' * b').re / R ^ 2
    have hcol : b' = u • a' := by
      have hmul : star a' * b' = ((star a' * b').re : ℂ) := by
        apply Complex.ext <;> [rfl; exact him]
      apply mul_left_cancel₀ ha_ne
      rw [hmul, Complex.real_smul, show star a' * ((u : ℂ) * a') =
        (u : ℂ) * (a' * star a') by ring, haa]
      dsimp [u]; push_cast; field_simp [hR.ne']
    have htabs : |u| = 1 := mul_right_cancel₀ hR.ne' (by
      have hn := congrArg norm hcol
      simpa [norm_smul, Real.norm_eq_abs, hnorm_b', hnorm_a'] using hn.symm)
    rcases abs_eq zero_le_one |>.mp htabs with ht1 | ht1
    · rw [ht1, one_smul] at hcol
      exact hab (sub_eq_zero.mp (by linear_combination -hcol))
    · exact hsum_ne (by rw [hcol, ht1, neg_one_smul, add_neg_cancel])
  set v := 2 * a' * b' / (a' + b')
  have ha'0 : a' ≠ 0 := norm_pos_iff.mp (by rw [hnorm_a']; exact hR)
  have hb'0 : b' ≠ 0 := norm_pos_iff.mp (by rw [hnorm_b']; exact hR)
  have hstar_a : star a' = (R ^ 2 : ℂ) / a' := eq_div_of_mul_eq ha'0 (by
    rw [mul_comm, complex_star_mul_eq_norm_sq, hnorm_a', Complex.ofReal_pow])
  have hstar_b : star b' = (R ^ 2 : ℂ) / b' := eq_div_of_mul_eq hb'0 (by
    rw [mul_comm, complex_star_mul_eq_norm_sq, hnorm_b', Complex.ofReal_pow])
  have hstar_v : star v = 2 * (R ^ 2 : ℂ) / (a' + b') := by
    have hsum_star : star (a' + b') = (R ^ 2 : ℂ) * (a' + b') / (a' * b') := by
      rw [star_add, hstar_a, hstar_b]; field_simp [ha'0, hb'0]; ring
    change (starRingEnd ℂ) (2 * a' * b' / (a' + b')) = _
    rw [map_div₀, map_mul, map_mul, map_ofNat]
    change 2 * star a' * star b' / star (a' + b') = _
    rw [hsum_star, hstar_a, hstar_b]
    field_simp [ha'0, hb'0, hsum_ne, hR.ne']
  have hre_va : (star v * a').re = R ^ 2 := by
    rw [hstar_v, show 2 * (R ^ 2 : ℂ) / (a' + b') * a' =
      ((2 * R ^ 2 / ‖a' + b'‖ ^ 2 : ℝ) : ℂ) * (a' * star (a' + b')) by
        have hden : (a' + b') * star (a' + b') = ((‖a' + b'‖ : ℂ) ^ 2) := by
          rw [complex_star_mul_eq_norm_sq, Complex.ofReal_pow]
        have hsn : star (a' + b') ≠ 0 := star_ne_zero.mpr hsum_ne
        push_cast; rw [← hden]; field_simp [hsum_ne, hsn]]
    have hnorm2 : ‖a' + b'‖ ^ 2 = 2 * R ^ 2 + 2 * (a' * star b').re := by
      have h1 := complex_norm_sub_sq a' (-b')
      have hre : (star (-b') * a').re = -(a' * star b').re := by
        rw [star_neg, neg_mul, Complex.neg_re, mul_comm]
      rw [sub_neg_eq_add, norm_neg, hnorm_a', hnorm_b', hre] at h1; linarith
    have hnum_re : (a' * star (a' + b')).re = (‖a' + b'‖ ^ 2) / 2 := by
      have haa : (a' * star a').re = R ^ 2 := by
        rw [complex_star_mul_eq_norm_sq, hnorm_a', Complex.ofReal_re]
      rw [star_add, mul_add, Complex.add_re, haa, hnorm2]; linarith
    rw [Complex.re_ofReal_mul, hnum_re]
    field_simp [norm_ne_zero_iff.mpr hsum_ne]
  have hre_vb : (star v * b').re = R ^ 2 := by
    have hsum_ab : (star v * (a' + b')).re = 2 * R ^ 2 := by
      rw [hstar_v, show 2 * (R ^ 2 : ℂ) / (a' + b') * (a' + b') = ((2 * R ^ 2 : ℝ) : ℂ) by
        push_cast; field_simp [hsum_ne], Complex.ofReal_re]
    rw [mul_add, Complex.add_re, hre_va] at hsum_ab; linarith
  have hcomm : ∀ x y : ℂ, (star x * y).re = (star y * x).re := fun x y ↦ by
    rw [← Complex.conj_re (star x * y), ← Complex.star_def, star_mul, star_star, mul_comm]
  have ho_eq : o' = v := sub_eq_zero.mp (eq_zero_of_re_conj_mul_eq_zero him_ne
    (by rw [hcomm, star_sub, sub_mul, Complex.sub_re, hre_a, hre_va, sub_self])
    (by rw [hcomm, star_sub, sub_mul, Complex.sub_re, hre_b, hre_vb, sub_self]))
  have hnorm_rel : z * star z + (R ^ 2 : ℂ) = star o' * z + o' * star z := by
    have ho'2 : ‖o'‖ ^ 2 = R ^ 2 + r ^ 2 := by simpa [o', Complex.dist_eq] using horth
    have hw2 : ‖z - o'‖ ^ 2 = r ^ 2 := by
      rw [show z - o' = w - o by dsimp [z, o']; ring, ← Complex.dist_eq, hwo]
    have hre : ‖z‖ ^ 2 + R ^ 2 = 2 * (star o' * z).re := by linarith [complex_norm_sub_sq z o']
    have hre_c : ((‖z‖ ^ 2 : ℝ) : ℂ) + ((R ^ 2 : ℝ) : ℂ) = 2 * ((star o' * z).re : ℂ) := by
      exact_mod_cast hre
    have him_eq : 2 * ((star o' * z).re : ℂ) = star o' * z + o' * star z := by
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring
    rw [complex_star_mul_eq_norm_sq z, ← Complex.ofReal_pow, hre_c, him_eq]
  rw [ho_eq, hstar_v] at hnorm_rel
  have hmul := congrArg (· * (a' + b')) hnorm_rel
  dsimp [v] at hmul
  field_simp [hsum_ne] at hmul
  simp only [← Complex.star_def] at hmul
  linear_combination hmul

/-- Any intersection point `w` of two Euclidean circles passing through opposite corner pairs
`(Q 0, Q 2)` and `(Q 1, Q 3)` and orthogonal to the circumcircle `Γ` of a cyclic quadrilateral
`Q` is a fixed point of `involutionGL hQ`. -/
theorem cyclic_orthogonal_inter_fixedPoint {Q : Polygon ℂ 4} (hQ : Function.Injective Q)
    {O : ℂ} {R : ℝ} (hR : 0 < R) (hcyc : ∀ k : Fin 4, dist (Q k) O = R)
    {o₀₂ o₁₃ : ℂ} {r₀₂ r₁₃ : ℝ}
    (horth02 : dist o₀₂ O ^ 2 = R ^ 2 + r₀₂ ^ 2)
    (horth13 : dist o₁₃ O ^ 2 = R ^ 2 + r₁₃ ^ 2)
    (hQ0 : dist (Q 0) o₀₂ = r₀₂) (hQ2 : dist (Q 2) o₀₂ = r₀₂)
    (hQ1 : dist (Q 1) o₁₃ = r₁₃) (hQ3 : dist (Q 3) o₁₃ = r₁₃)
    {w : ℂ} (hw02 : dist w o₀₂ = r₀₂) (hw13 : dist w o₁₃ = r₁₃) :
    involutionGL hQ • (w : OnePoint ℂ) = w := by
  have he02 := complex_orth_circle_eq hR horth02 (hQ.ne (by decide)) (hcyc 0) (hcyc 2) hQ0 hQ2 hw02
  have he13 := complex_orth_circle_eq hR horth13 (hQ.ne (by decide)) (hcyc 1) (hcyc 3) hQ1 hQ3 hw13
  set a := Q 0 - O; set b := Q 2 - O; set c := Q 1 - O; set d := Q 3 - O; set z := w - O
  have hcross : ((a + b) * z - 2 * a * b) * (2 * (R ^ 2 : ℂ) * z - (R ^ 2 : ℂ) * (c + d)) =
      ((c + d) * z - 2 * c * d) * (2 * (R ^ 2 : ℂ) * z - (R ^ 2 : ℂ) * (a + b)) := by
    calc ((a + b) * z - 2 * a * b) * (2 * (R ^ 2 : ℂ) * z - (R ^ 2 : ℂ) * (c + d))
        = ((a + b) * z - 2 * a * b) * (star z * ((c + d) * z - 2 * c * d)) := by rw [he13]
      _ = ((c + d) * z - 2 * c * d) * (star z * ((a + b) * z - 2 * a * b)) := by ring
      _ = ((c + d) * z - 2 * c * d) * (2 * (R ^ 2 : ℂ) * z - (R ^ 2 : ℂ) * (a + b)) := by rw [he02]
  have hR2 : 2 * (R ^ 2 : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hR.ne'))
  have hpoly : 2 * (R ^ 2 : ℂ) *
      (((Q 1 - Q 2) + (Q 3 - Q 0)) * w ^ 2 -
        2 * (Q 1 * (Q 3 - Q 0) + Q 0 * (Q 1 - Q 2)) * w +
        (Q 1 * Q 2 * (Q 3 - Q 0) + Q 0 * Q 3 * (Q 1 - Q 2))) = 0 := by
    have hexp : 2 * (R ^ 2 : ℂ) * (((c + d) - (a + b)) * z ^ 2 - 2 * (c * d - a * b) * z +
        (c * d * (a + b) - a * b * (c + d))) = 0 := by linear_combination -hcross
    rw [← hexp]; dsimp [a, b, c, d, z]; ring
  rw [involutionGL_smul_coe_eq_self_iff]
  exact (mul_eq_zero.mp hpoly).resolve_left hR2

/-- Three distinct points on a Euclidean sphere cannot be collinear. -/
theorem not_collinear_of_mem_sphere {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P] {s : Sphere P} {a b c : P}
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ¬ Collinear ℝ ({a, b, c} : Set P) := by
  intro hcol
  have hmem : c ∈ line[ℝ, a, b] :=
    hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hab
  obtain ⟨t, ht⟩ := (vadd_left_mem_affineSpan_pair (k := ℝ)).mp (vsub_vadd c a ▸ hmem)
  have hc_eq : c = t • (b -ᵥ a) +ᵥ a := by rw [ht, vsub_vadd]
  have hdist : dist c s.center ^ 2 = s.radius ^ 2 := by rw [EuclideanGeometry.mem_sphere.mp hc]
  have ha2 : dist a s.center ^ 2 = s.radius ^ 2 := by rw [EuclideanGeometry.mem_sphere.mp ha]
  have hb2 : dist b s.center ^ 2 = s.radius ^ 2 := by rw [EuclideanGeometry.mem_sphere.mp hb]
  have hmid : 2 * inner ℝ (b -ᵥ a) (a -ᵥ s.center) = -dist b a ^ 2 := by
    have : b -ᵥ s.center = (b -ᵥ a) + (a -ᵥ s.center) := (vsub_add_vsub_cancel b a s.center).symm
    rw [dist_eq_norm_vsub V b s.center] at hb2
    rw [dist_eq_norm_vsub V a s.center] at ha2
    rw [dist_eq_norm_vsub V b a]
    rw [this, norm_add_sq_real] at hb2; linarith
  have hc_norm : dist c s.center ^ 2 =
      dist a s.center ^ 2 + 2 * t * inner ℝ (b -ᵥ a) (a -ᵥ s.center) + t ^ 2 * dist b a ^ 2 := by
    rw [hc_eq, dist_eq_norm_vsub V _ s.center, vadd_vsub_assoc, norm_add_sq_real,
      real_inner_smul_left, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      ← dist_eq_norm_vsub V a s.center, ← dist_eq_norm_vsub V b a]
    ring
  have hquad : t * (t - 1) * dist b a ^ 2 = 0 := by
    rw [show 2 * t * inner ℝ (b -ᵥ a) (a -ᵥ s.center) =
      t * (2 * inner ℝ (b -ᵥ a) (a -ᵥ s.center)) by ring, hmid] at hc_norm
    linarith
  have hba : dist b a ^ 2 ≠ 0 := pow_ne_zero 2 (dist_ne_zero.mpr hab.symm)
  rcases mul_eq_zero.mp ((mul_eq_zero.mp hquad).resolve_right hba) with rfl | ht1
  · exact hac (by simpa using hc_eq.symm)
  · exact hbc (by rw [sub_eq_zero.mp ht1, one_smul, vsub_vadd] at hc_eq; exact hc_eq.symm)

/-- Radical-axis collinearity for cyclic quadrilaterals: given a cyclic quadrilateral with
vertices `z₀, z₁, z₂, z₃` on `Γ`, diagonal intersection `P`, and two orthogonal circles `γ₀₂`
(through `z₀, z₂`) and `γ₁₃` (through `z₁, z₃`) meeting at distinct `z*, z̃*`, the points
`(Γ.center, P, z*, z̃*)` all lie on `γ₀₂.radicalAxis γ₁₃ = line[ℝ, z*, z̃*]`. -/
theorem collinear_of_orthogonal_hyperbolic_diagonals
    {Γ γ₀₂ γ₁₃ : Sphere (EuclideanSpace ℝ (Fin 2))}
    {z₀ z₁ z₂ z₃ P zStar zTilde : EuclideanSpace ℝ (Fin 2)}
    (hR : 0 < Γ.radius) (hz0 : z₀ ∈ Γ) (hz1 : z₁ ∈ Γ) (hz2 : z₂ ∈ Γ) (hz3 : z₃ ∈ Γ)
    (h02_ne : z₀ ≠ z₂) (h13_ne : z₁ ≠ z₃) (h01_ne : z₀ ≠ z₁) (h12_ne : z₁ ≠ z₂)
    (horth02 : IsOrthogonalSpheres Γ γ₀₂) (horth13 : IsOrthogonalSpheres Γ γ₁₃)
    (hz0' : z₀ ∈ γ₀₂) (hz2' : z₂ ∈ γ₀₂) (hz1' : z₁ ∈ γ₁₃) (hz3' : z₃ ∈ γ₁₃)
    (hzStar02 : zStar ∈ γ₀₂) (hzStar13 : zStar ∈ γ₁₃)
    (hzTilde02 : zTilde ∈ γ₀₂) (hzTilde13 : zTilde ∈ γ₁₃) (hz_ne : zStar ≠ zTilde)
    (hP02 : P ∈ line[ℝ, z₀, z₂]) (hP13 : P ∈ line[ℝ, z₁, z₃]) :
    Collinear ℝ ({Γ.center, P, zStar, zTilde} : Set (EuclideanSpace ℝ (Fin 2))) ∧
      γ₀₂.radicalAxis γ₁₃ = line[ℝ, zStar, zTilde] ∧
      Γ.center ∈ γ₀₂.radicalAxis γ₁₃ ∧ P ∈ γ₀₂.radicalAxis γ₁₃ := by
  have hc02 : Γ.center ≠ γ₀₂.center := horth02.center_ne hR
  have hc13 : Γ.center ≠ γ₁₃.center := horth13.center_ne hR
  have hcc : γ₀₂.center ≠ γ₁₃.center := by
    intro heq
    have hs : γ₀₂ = γ₁₃ := (Sphere.center_eq_iff_eq_of_mem hzStar02 hzStar13).mp heq
    have hrad : Γ.radicalAxis γ₀₂ = line[ℝ, z₀, z₂] :=
      Sphere.radicalAxis_eq_affineSpan_of_mem_of_mem_of_ne hc02 hz0 hz0' hz2 hz2' h02_ne
    have hz1_line : z₁ ∈ line[ℝ, z₀, z₂] :=
      hrad ▸ Sphere.mem_radicalAxis_of_mem_of_mem hz1 (hs ▸ hz1')
    exact not_collinear_of_mem_sphere hz1 hz0 hz2 h01_ne.symm h12_ne h02_ne
      (collinear_insert_of_mem_affineSpan_pair hz1_line)
  have hrad_zz : γ₀₂.radicalAxis γ₁₃ = line[ℝ, zStar, zTilde] :=
    Sphere.radicalAxis_eq_affineSpan_of_mem_of_mem_of_ne hcc
      hzStar02 hzStar13 hzTilde02 hzTilde13 hz_ne
  have hO_mem : Γ.center ∈ γ₀₂.radicalAxis γ₁₃ := by
    rw [Sphere.mem_radicalAxis_iff, horth02.power_center_eq, horth13.power_center_eq]
  have hP_mem : P ∈ γ₀₂.radicalAxis γ₁₃ := by
    have h1 : P ∈ γ₀₂.radicalAxis Γ := by
      rw [Sphere.radicalAxis_comm,
        Sphere.radicalAxis_eq_affineSpan_of_mem_of_mem_of_ne hc02 hz0 hz0' hz2 hz2' h02_ne]
      exact hP02
    have h2 : P ∈ Γ.radicalAxis γ₁₃ := by
      rwa [Sphere.radicalAxis_eq_affineSpan_of_mem_of_mem_of_ne hc13 hz1 hz1' hz3 hz3' h13_ne]
    exact Sphere.radicalAxis_inf_le_radicalAxis γ₀₂ Γ γ₁₃ ⟨h1, h2⟩
  exact ⟨collinear_insert_insert_of_mem_affineSpan_pair (hrad_zz ▸ hO_mem) (hrad_zz ▸ hP_mem),
    hrad_zz, hO_mem, hP_mem⟩

private lemma sphere_power_line_param {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P] {s : Sphere P} {a b q : P}
    (ha : a ∈ s) (hb : b ∈ s) {t : ℝ} (hq : q = t • (b -ᵥ a) +ᵥ a) :
    s.power q = t * (t - 1) * dist a b ^ 2 := by
  have ha2 : dist a s.center ^ 2 = s.radius ^ 2 := by rw [EuclideanGeometry.mem_sphere.mp ha]
  have hb2 : dist b s.center ^ 2 = s.radius ^ 2 := by rw [EuclideanGeometry.mem_sphere.mp hb]
  have hmid : 2 * inner ℝ (b -ᵥ a) (a -ᵥ s.center) = -dist b a ^ 2 := by
    have : b -ᵥ s.center = (b -ᵥ a) + (a -ᵥ s.center) := (vsub_add_vsub_cancel b a s.center).symm
    rw [dist_eq_norm_vsub V b s.center] at hb2
    rw [dist_eq_norm_vsub V a s.center] at ha2
    rw [dist_eq_norm_vsub V b a]
    rw [this, norm_add_sq_real] at hb2; linarith
  have hq2 : dist q s.center ^ 2 =
      dist a s.center ^ 2 + 2 * t * inner ℝ (b -ᵥ a) (a -ᵥ s.center) + t ^ 2 * dist b a ^ 2 := by
    rw [hq, dist_eq_norm_vsub V _ s.center, vadd_vsub_assoc, norm_add_sq_real,
      real_inner_smul_left, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      ← dist_eq_norm_vsub V a s.center, ← dist_eq_norm_vsub V b a]
    ring
  rw [Sphere.power, hq2, ha2, show 2 * t * inner ℝ (b -ᵥ a) (a -ᵥ s.center) =
    t * (2 * inner ℝ (b -ᵥ a) (a -ᵥ s.center)) by ring, hmid, dist_comm b a]; ring

private lemma sbtw_of_line_param {z₀ v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0)
    {tA tB tC : ℝ} (hAB : tA < tB) (hBC : tB < tC) :
    Sbtw ℝ (tA • v +ᵥ z₀) (tB • v +ᵥ z₀) (tC • v +ᵥ z₀) := by
  let u := (tB - tA) / (tC - tA)
  have hu0 : 0 < u := div_pos (by linarith) (by linarith)
  have hu1 : u < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hu_eq : (1 - u) * tA + u * tC = tB := by
    dsimp [u]; field_simp [show tC - tA ≠ 0 by linarith]; ring
  have hline : AffineMap.lineMap (tA • v +ᵥ z₀) (tC • v +ᵥ z₀) u = tB • v +ᵥ z₀ := by
    rw [AffineMap.lineMap_apply_module, vadd_eq_add, vadd_eq_add]
    calc (1 - u) • (tA • v + z₀) + u • (tC • v + z₀)
        = ((1 - u) * tA + u * tC) • v + z₀ := by module
      _ = tB • v + z₀ := by rw [hu_eq]
  have hne : ∀ s t : ℝ, s ≠ t → s • v +ᵥ z₀ ≠ t • v +ᵥ z₀ := fun s t hst h ↦ by
    have hv0 : (s - t) • v = 0 := by
      rw [sub_smul]; exact sub_eq_zero.mpr (by simpa [vadd_eq_add] using h)
    rcases smul_eq_zero.mp hv0 with h0 | h0
    · exact hst (sub_eq_zero.mp h0)
    · exact hv h0
  exact ⟨⟨u, ⟨hu0.le, hu1.le⟩, hline⟩, hne tB tA hAB.ne', hne tB tC hBC.ne⟩

private lemma dist_center_fixedPoints_of_one_orth_circle
    {Γ γ : Sphere (EuclideanSpace ℝ (Fin 2))}
    {P zStar zTilde : EuclideanSpace ℝ (Fin 2)}
    (hR : 0 < Γ.radius) (horth : IsOrthogonalSpheres Γ γ)
    (hzStar : zStar ∈ γ) (hzTilde : zTilde ∈ γ) (hz_ne : zStar ≠ zTilde)
    (hO_line : Γ.center ∈ line[ℝ, zStar, zTilde]) (hP_line : P ∈ line[ℝ, zStar, zTilde])
    (hP_radG : P ∈ Γ.radicalAxis γ)
    (hOP_pos : Γ.center ≠ P) (hOP_lt : dist Γ.center P < Γ.radius)
    (hle : dist Γ.center zStar ≤ dist Γ.center zTilde) :
    dist Γ.center zStar * dist Γ.center zTilde = Γ.radius ^ 2 ∧
    dist P zStar * dist P zTilde = Γ.radius ^ 2 - dist Γ.center P ^ 2 ∧
    Sbtw ℝ zStar P zTilde ∧ Sbtw ℝ Γ.center P zTilde ∧ Sbtw ℝ Γ.center zStar P ∧
    dist Γ.center zStar =
      (Γ.radius / dist Γ.center P) * (Γ.radius - Real.sqrt (Γ.radius ^ 2 - dist Γ.center P ^ 2)) ∧
    dist Γ.center zTilde =
      (Γ.radius / dist Γ.center P) *
        (Γ.radius + Real.sqrt (Γ.radius ^ 2 - dist Γ.center P ^ 2)) := by
  have hr_nn : 0 ≤ γ.radius := Sphere.radius_nonneg_of_mem hzStar
  have hpowO : γ.power Γ.center = Γ.radius ^ 2 := horth.power_center_eq
  have hleO : γ.radius ≤ dist Γ.center γ.center :=
    (Sphere.power_nonneg_iff_radius_le_dist_center hr_nn).mp (hpowO ▸ sq_nonneg _)
  have hmulO : dist Γ.center zStar * dist Γ.center zTilde = Γ.radius ^ 2 := by
    rw [Sphere.mul_dist_eq_power_of_radius_le_dist_center hr_nn hO_line hzStar hzTilde hleO, hpowO]
  have hpowP : γ.power P = dist Γ.center P ^ 2 - Γ.radius ^ 2 := by
    rw [← Sphere.mem_radicalAxis_iff.mp hP_radG, Sphere.power, dist_comm P Γ.center]
  have hpowP_neg : γ.power P < 0 := by
    rw [hpowP, sub_neg]; exact pow_lt_pow_left₀ hOP_lt dist_nonneg two_ne_zero
  have hleP : dist P γ.center ≤ γ.radius :=
    (Sphere.power_nonpos_iff_dist_center_le_radius hr_nn).mp hpowP_neg.le
  have hmulP : dist P zStar * dist P zTilde = Γ.radius ^ 2 - dist Γ.center P ^ 2 := by
    rw [Sphere.mul_dist_eq_neg_power_of_dist_center_le_radius hr_nn hP_line hzStar hzTilde hleP,
      hpowP]; ring
  obtain ⟨tP, htP⟩ := (vadd_left_mem_affineSpan_pair (k := ℝ)).mp (vsub_vadd P zStar ▸ hP_line)
  have hP_eq : P = tP • (zTilde -ᵥ zStar) +ᵥ zStar := by rw [htP, vsub_vadd]
  obtain ⟨tO, htO⟩ :=
    (vadd_left_mem_affineSpan_pair (k := ℝ)).mp (vsub_vadd Γ.center zStar ▸ hO_line)
  have hO_eq : Γ.center = tO • (zTilde -ᵥ zStar) +ᵥ zStar := by rw [htO, vsub_vadd]
  have hzz_sq : 0 < dist zStar zTilde ^ 2 := sq_pos_of_pos (dist_pos.mpr hz_ne)
  have htP_prod : tP * (tP - 1) < 0 := by
    have hq := sphere_power_line_param hzStar hzTilde hP_eq; nlinarith
  have htP_0 : 0 < tP := by nlinarith
  have htP_1 : tP < 1 := by nlinarith
  have htO_prod : 0 < tO * (tO - 1) := by
    have hq := sphere_power_line_param hzStar hzTilde hO_eq
    have : 0 < γ.power Γ.center := hpowO ▸ sq_pos_of_pos hR
    nlinarith
  have htO_neg : tO < 0 := by
    have h1 : dist Γ.center zStar = |tO| * dist zStar zTilde := by
      rw [hO_eq, dist_eq_norm_vsub (EuclideanSpace ℝ (Fin 2)), vadd_vsub, norm_smul,
        Real.norm_eq_abs, ← dist_eq_norm_vsub (EuclideanSpace ℝ (Fin 2)) zTilde zStar, dist_comm]
    have h2 : dist Γ.center zTilde = |1 - tO| * dist zStar zTilde := by
      rw [dist_comm, hO_eq, dist_eq_norm_vsub (EuclideanSpace ℝ (Fin 2)),
        show zTilde -ᵥ (tO • (zTilde -ᵥ zStar) +ᵥ zStar) = (1 - tO) • (zTilde -ᵥ zStar) by
          rw [vsub_eq_sub, vadd_eq_add, vsub_eq_sub]; module,
        norm_smul, Real.norm_eq_abs, ← dist_eq_norm_vsub (EuclideanSpace ℝ (Fin 2)) zTilde zStar,
        dist_comm]
    have habs : |tO| ≤ |1 - tO| := le_of_mul_le_mul_right (by linarith) (dist_pos.mpr hz_ne)
    rcases mul_pos_iff.mp htO_prod with ⟨h1', _⟩ | ⟨h1', _⟩
    · rw [abs_of_pos h1', abs_of_neg (by linarith)] at habs; linarith
    · exact h1'
  have hv_ne : zTilde -ᵥ zStar ≠ 0 := fun h ↦ hz_ne (vsub_eq_zero_iff_eq.mp h).symm
  have hsbtw_zPz : Sbtw ℝ zStar P zTilde := by
    have h := sbtw_of_line_param (z₀ := zStar) hv_ne htP_0 htP_1
    rwa [zero_smul, zero_vadd, one_smul, vsub_vadd, ← hP_eq] at h
  have hsbtw_OPz : Sbtw ℝ Γ.center P zTilde := by
    have h := sbtw_of_line_param (z₀ := zStar) hv_ne (by linarith : tO < tP) htP_1
    rwa [one_smul, vsub_vadd, ← hO_eq, ← hP_eq] at h
  have hsbtw_OzP : Sbtw ℝ Γ.center zStar P := by
    have h := sbtw_of_line_param (z₀ := zStar) hv_ne htO_neg htP_0
    rwa [zero_smul, zero_vadd, ← hO_eq, ← hP_eq] at h
  have hline_add : ∀ a b c : EuclideanSpace ℝ (Fin 2), Wbtw ℝ a b c →
      dist a b + dist b c = dist a c := fun a b c ⟨t, ⟨ht0, ht1⟩, ht⟩ ↦ by
    rw [← ht]
    have h1 : dist a (AffineMap.lineMap a c t) = t * dist a c := by
      rw [dist_comm, AffineMap.lineMap_apply_module, dist_eq_norm,
        show (1 - t) • a + t • c - a = t • (c - a) by module,
        norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0, ← dist_eq_norm c a, dist_comm]
    have h2 : dist (AffineMap.lineMap a c t) c = (1 - t) * dist a c := by
      rw [AffineMap.lineMap_apply_module, dist_eq_norm,
        show (1 - t) • a + t • c - c = (1 - t) • (a - c) by module,
        norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht1), ← dist_eq_norm a c]
    rw [h1, h2]; ring
  have hPzS : dist P zStar = dist Γ.center P - dist Γ.center zStar := by
    have := hline_add Γ.center zStar P hsbtw_OzP.wbtw; rw [dist_comm P zStar]; linarith
  have hPzT : dist P zTilde = dist Γ.center zTilde - dist Γ.center P := by
    have := hline_add Γ.center P zTilde hsbtw_OPz.wbtw; linarith
  set x := dist Γ.center zStar; set y := dist Γ.center zTilde
  set d := dist Γ.center P; set R := Γ.radius
  have hd_pos : 0 < d := dist_pos.mpr hOP_pos
  have hsum : d * (x + y) = 2 * R ^ 2 := by
    have hmulP' : (d - x) * (y - d) = R ^ 2 - d ^ 2 := by
      simpa [x, y, d, R, hPzS, hPzT] using hmulP
    linear_combination hmulP' + hmulO
  set s := Real.sqrt (R ^ 2 - d ^ 2)
  have hs_sq : s ^ 2 = R ^ 2 - d ^ 2 := Real.sq_sqrt (by nlinarith [hOP_lt, hd_pos])
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by nlinarith [hOP_lt, hd_pos])
  set x₁ := (R / d) * (R - s); set x₂ := (R / d) * (R + s)
  have hsum_eq : x + y = 2 * R ^ 2 / d := eq_div_of_mul_eq hd_pos.ne' (by linarith)
  have hsum12 : x₁ + x₂ = 2 * R ^ 2 / d := by dsimp [x₁, x₂]; field_simp [hd_pos.ne']; ring
  have hprod12 : x₁ * x₂ = R ^ 2 := by dsimp [x₁, x₂]; field_simp [hd_pos.ne']; nlinarith [hs_sq]
  have hquad_x : (x - x₁) * (x - x₂) = 0 := by
    rw [show (x - x₁) * (x - x₂) = x ^ 2 - (x₁ + x₂) * x + x₁ * x₂ by ring, hsum12, hprod12,
      ← hsum_eq, ← hmulO]
    ring
  have hxx1 : x = x₁ := by
    rcases mul_eq_zero.mp hquad_x with h | h
    · exact sub_eq_zero.mp h
    · have hx2 : x = x₂ := sub_eq_zero.mp h
      have hx2_gt : 2 * R ^ 2 / d < 2 * x₂ := by
        have h2 : 2 * x₂ - 2 * R ^ 2 / d = 2 * (R / d) * s := by
          dsimp [x₂]; field_simp [hd_pos.ne']; ring
        linarith [show (0 : ℝ) < 2 * (R / d) * s by positivity]
      linarith [show 2 * x ≤ x + y by linarith]
  exact ⟨hmulO, hmulP, hsbtw_zPz, hsbtw_OPz, hsbtw_OzP, hxx1, by linarith⟩

/-- Power-of-a-point identities `|O z*| |O z̃*| = R^2` and `|P z*| |P z̃*| = R^2 - |O P|^2`,
betweenness ordering along the radical axis, and closed-form distances
`(R/d)(R ± √(R^2 - d^2))` for the orthogonal-diagonal intersections of a cyclic quadrilateral. -/
theorem dist_center_fixedPoints_eq {Γ γ₀₂ γ₁₃ : Sphere (EuclideanSpace ℝ (Fin 2))}
    {z₀ z₁ z₂ z₃ P zStar zTilde : EuclideanSpace ℝ (Fin 2)}
    (hR : 0 < Γ.radius) (hz0 : z₀ ∈ Γ) (hz1 : z₁ ∈ Γ) (hz2 : z₂ ∈ Γ) (hz3 : z₃ ∈ Γ)
    (h02_ne : z₀ ≠ z₂) (h13_ne : z₁ ≠ z₃) (h01_ne : z₀ ≠ z₁) (h12_ne : z₁ ≠ z₂)
    (horth02 : IsOrthogonalSpheres Γ γ₀₂) (horth13 : IsOrthogonalSpheres Γ γ₁₃)
    (hz0' : z₀ ∈ γ₀₂) (hz2' : z₂ ∈ γ₀₂) (hz1' : z₁ ∈ γ₁₃) (hz3' : z₃ ∈ γ₁₃)
    (hzStar02 : zStar ∈ γ₀₂) (hzStar13 : zStar ∈ γ₁₃)
    (hzTilde02 : zTilde ∈ γ₀₂) (hzTilde13 : zTilde ∈ γ₁₃) (hz_ne : zStar ≠ zTilde)
    (hP02 : P ∈ line[ℝ, z₀, z₂]) (hP13 : P ∈ line[ℝ, z₁, z₃])
    (hOP_pos : Γ.center ≠ P) (hOP_lt : dist Γ.center P < Γ.radius)
    (hle : dist Γ.center zStar ≤ dist Γ.center zTilde) :
    dist Γ.center zStar * dist Γ.center zTilde = Γ.radius ^ 2 ∧
    dist P zStar * dist P zTilde = Γ.radius ^ 2 - dist Γ.center P ^ 2 ∧
    Sbtw ℝ zStar P zTilde ∧ Sbtw ℝ Γ.center P zTilde ∧ Sbtw ℝ Γ.center zStar P ∧
    dist Γ.center zStar =
      (Γ.radius / dist Γ.center P) * (Γ.radius - Real.sqrt (Γ.radius ^ 2 - dist Γ.center P ^ 2)) ∧
    dist Γ.center zTilde =
      (Γ.radius / dist Γ.center P) *
        (Γ.radius + Real.sqrt (Γ.radius ^ 2 - dist Γ.center P ^ 2)) := by
  have hc02 : Γ.center ≠ γ₀₂.center := horth02.center_ne hR
  obtain ⟨_, hrad_zz, hO_rad, hP_rad⟩ := collinear_of_orthogonal_hyperbolic_diagonals
    hR hz0 hz1 hz2 hz3 h02_ne h13_ne h01_ne h12_ne horth02 horth13
    hz0' hz2' hz1' hz3' hzStar02 hzStar13 hzTilde02 hzTilde13 hz_ne hP02 hP13
  have hP_radG : P ∈ Γ.radicalAxis γ₀₂ := by
    rwa [Sphere.radicalAxis_eq_affineSpan_of_mem_of_mem_of_ne hc02 hz0 hz0' hz2 hz2' h02_ne]
  exact dist_center_fixedPoints_of_one_orth_circle hR horth02 hzStar02 hzTilde02 hz_ne
    (hrad_zz ▸ hO_rad) (hrad_zz ▸ hP_rad) hP_radG hOP_pos hOP_lt hle

private lemma exists_orthogonal_circle_of_chord {O a b : ℂ} {R : ℝ} (hR : 0 < R)
    (ha : dist a O = R) (hb : dist b O = R) (hab : a ≠ b) (hnd : a + b ≠ 2 * O) :
    ∃ o : ℂ, ∃ r : ℝ, 0 < r ∧ dist o O ^ 2 = R ^ 2 + r ^ 2 ∧ dist a o = r ∧ dist b o = r := by
  set a' := a - O; set b' := b - O
  have hna : ‖a'‖ = R := by simpa [a', Complex.dist_eq] using ha
  have hnb : ‖b'‖ = R := by simpa [b', Complex.dist_eq] using hb
  have hsum_ne : a' + b' ≠ 0 := fun h ↦ hnd (by linear_combination h)
  have hdiff_ne : a' - b' ≠ 0 := sub_ne_zero.mpr (fun h ↦ hab (by linear_combination h))
  have hsum_pos : 0 < ‖a' + b'‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hsum_ne)
  have hdiff_pos : 0 < ‖a' - b'‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hdiff_ne)
  have hpar : ‖a' + b'‖ ^ 2 + ‖a' - b'‖ ^ 2 = 4 * R ^ 2 := by
    have h1 := complex_norm_sub_sq a' (-b'); have h2 := complex_norm_sub_sq a' b'
    rw [sub_neg_eq_add, norm_neg, star_neg, neg_mul, Complex.neg_re] at h1
    rw [hna, hnb] at h1 h2; linarith
  set o' := 2 * a' * b' / (a' + b'); set o := O + o'
  have ho_norm : ‖o'‖ ^ 2 = 4 * R ^ 4 / ‖a' + b'‖ ^ 2 := by
    simp only [o', norm_div, norm_mul, Complex.norm_ofNat, hna, hnb, div_pow, mul_pow]; ring
  have hr2_eq : ‖o'‖ ^ 2 - R ^ 2 = R ^ 2 * ‖a' - b'‖ ^ 2 / ‖a' + b'‖ ^ 2 := by
    rw [ho_norm, div_sub' hsum_pos.ne']
    congr 1; linear_combination -R ^ 2 * hpar
  have hr2_pos : 0 < dist o O ^ 2 - R ^ 2 := by
    have hdo : dist o O = ‖o'‖ := by simp [o]
    rw [hdo, hr2_eq]; positivity
  refine ⟨o, Real.sqrt (dist o O ^ 2 - R ^ 2), Real.sqrt_pos.mpr hr2_pos,
    by rw [Real.sq_sqrt hr2_pos.le]; ring, ?_, ?_⟩
  · have hda : dist a o = ‖a' - o'‖ := by rw [Complex.dist_eq]; congr 1; ring
    have ha_sub : a' - o' = a' * (a' - b') / (a' + b') := by dsimp [o']; field_simp [hsum_ne]; ring
    rw [hda, ha_sub, norm_div, norm_mul, hna, eq_comm,
      Real.sqrt_eq_iff_eq_sq hr2_pos.le (by positivity)]
    have hdo : dist o O = ‖o'‖ := by simp [o]
    rw [hdo, hr2_eq, div_pow, mul_pow]
  · have hdb : dist b o = ‖b' - o'‖ := by rw [Complex.dist_eq]; congr 1; ring
    have hb_sub : b' - o' = -(b' * (a' - b')) / (a' + b') := by
      dsimp [o']; field_simp [hsum_ne]; ring
    rw [hdb, hb_sub, norm_div, norm_neg, norm_mul, hnb, eq_comm,
      Real.sqrt_eq_iff_eq_sq hr2_pos.le (by positivity)]
    have hdo : dist o O = ‖o'‖ := by simp [o]
    rw [hdo, hr2_eq, div_pow, mul_pow]

private lemma exists_two_inter_line_sphere {s : Sphere (EuclideanSpace ℝ (Fin 2))}
    {a b P : EuclideanSpace ℝ (Fin 2)} (hab : a ≠ b) (hPa : P ∈ line[ℝ, a, b])
    (hPs : dist P s.center < s.radius) :
    ∃ w₁ w₂ : EuclideanSpace ℝ (Fin 2), w₁ ≠ w₂ ∧ w₁ ∈ s ∧ w₂ ∈ s ∧
      w₁ ∈ line[ℝ, a, b] ∧ w₂ ∈ line[ℝ, a, b] := by
  have hd_pos : 0 < dist b a := dist_pos.mpr hab.symm
  let u : EuclideanSpace ℝ (Fin 2) := (1 / dist b a) • (b -ᵥ a)
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hd_pos),
      ← dist_eq_norm_vsub (EuclideanSpace ℝ (Fin 2)) b a, one_div_mul_cancel hd_pos.ne']
  let β : ℝ := ⟪u, P -ᵥ s.center⟫
  have hrad_pos : 0 < s.radius ^ 2 - dist P s.center ^ 2 := by
    nlinarith [dist_nonneg (x := P) (y := s.center), hPs]
  let δ : ℝ := Real.sqrt (β ^ 2 + (s.radius ^ 2 - dist P s.center ^ 2))
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (by positivity)
  have hδ_sq : δ ^ 2 = β ^ 2 + (s.radius ^ 2 - dist P s.center ^ 2) :=
    Real.sq_sqrt (by positivity)
  obtain ⟨tP, htP⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hPa
  have hmem : ∀ t : ℝ, (t • u +ᵥ P) ∈ line[ℝ, a, b] := fun t ↦ by
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    refine ⟨t * (1 / dist b a) + tP, ?_⟩
    dsimp only [u]
    rw [AffineMap.lineMap_apply_module, ← htP, AffineMap.lineMap_apply_module, vadd_eq_add,
      vsub_eq_sub, smul_smul]
    module
  have hsph : ∀ t : ℝ, t ^ 2 + 2 * β * t + dist P s.center ^ 2 = s.radius ^ 2 →
      (t • u +ᵥ P) ∈ s := fun t ht ↦ by
    rw [EuclideanGeometry.mem_sphere, dist_eq_norm_vsub (EuclideanSpace ℝ (Fin 2)) _ s.center,
      vadd_vsub_assoc]
    have hsq : ‖t • u + (P -ᵥ s.center)‖ ^ 2 = s.radius ^ 2 := by
      rw [norm_add_sq_real, real_inner_smul_left, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        hu_norm, one_pow, mul_one, ← dist_eq_norm_vsub (EuclideanSpace ℝ (Fin 2)) P s.center]
      change t ^ 2 + 2 * (t * β) + dist P s.center ^ 2 = s.radius ^ 2; linarith
    have hs_pos : 0 < s.radius := lt_of_le_of_lt dist_nonneg hPs
    nlinarith [norm_nonneg (t • u + (P -ᵥ s.center))]
  refine ⟨(-β - δ) • u +ᵥ P, (-β + δ) • u +ᵥ P, ?_,
    hsph (-β - δ) (by linear_combination hδ_sq), hsph (-β + δ) (by linear_combination hδ_sq),
    hmem _, hmem _⟩
  intro heq
  have hv := congrArg (· -ᵥ P) heq
  rw [vadd_vsub, vadd_vsub, ← sub_eq_zero, ← sub_smul] at hv
  rcases smul_eq_zero.mp hv with h0 | h0
  · linarith
  · rw [h0, norm_zero] at hu_norm; norm_num at hu_norm

private lemma exists_two_inter_spheres_of_rad_lt {s₁ s₂ : Sphere (EuclideanSpace ℝ (Fin 2))}
    {P : EuclideanSpace ℝ (Fin 2)} (hr₂ : 0 ≤ s₂.radius) (hc : s₁.center ≠ s₂.center)
    (hP : P ∈ s₁.radicalAxis s₂) (hPs : dist P s₁.center < s₁.radius) :
    ∃ w₁ w₂ : EuclideanSpace ℝ (Fin 2), w₁ ≠ w₂ ∧ w₁ ∈ s₁ ∧ w₂ ∈ s₁ ∧ w₁ ∈ s₂ ∧ w₂ ∈ s₂ := by
  have hdim : Module.finrank ℝ (s₁.radicalAxis s₂).direction = 1 :=
    Sphere.finrank_direction_radicalAxis_of_center_ne hc
  have hnt : Nontrivial (s₁.radicalAxis s₂).direction := Module.nontrivial_of_finrank_eq_succ hdim
  obtain ⟨v, hv0⟩ := exists_ne (0 : (s₁.radicalAxis s₂).direction)
  have hv_ne : (v : EuclideanSpace ℝ (Fin 2)) ≠ 0 := fun h ↦ hv0 (Subtype.ext h)
  have hb_ne : P ≠ (v : EuclideanSpace ℝ (Fin 2)) +ᵥ P := fun h ↦ by
    have := congrArg (· -ᵥ P) h; rw [vsub_self, vadd_vsub] at this; exact hv_ne this.symm
  have hb_mem : (v : EuclideanSpace ℝ (Fin 2)) +ᵥ P ∈ s₁.radicalAxis s₂ :=
    AffineSubspace.vadd_mem_of_mem_direction v.2 hP
  obtain ⟨w₁, w₂, hne, hw1s1, hw2s1, hw1l, hw2l⟩ :=
    exists_two_inter_line_sphere hb_ne (left_mem_affineSpan_pair ℝ P _) hPs
  have hle : line[ℝ, P, (v : EuclideanSpace ℝ (Fin 2)) +ᵥ P] ≤ s₁.radicalAxis s₂ :=
    affineSpan_le.mpr (Set.pair_subset_iff.mpr ⟨hP, hb_mem⟩)
  have hs2_mem : ∀ w ∈ s₁, w ∈ s₁.radicalAxis s₂ → w ∈ s₂ := fun w hw1 hwr ↦ by
    have hpow : s₂.power w = 0 := by
      rw [← Sphere.mem_radicalAxis_iff.mp hwr, Sphere.power, EuclideanGeometry.mem_sphere.mp hw1,
        sub_self]
    rw [EuclideanGeometry.mem_sphere]
    exact (sq_eq_sq₀ dist_nonneg hr₂).mp (sub_eq_zero.mp (by simpa [Sphere.power] using hpow))
  exact ⟨w₁, w₂, hne, hw1s1, hw2s1, hs2_mem w₁ hw1s1 (hle hw1l), hs2_mem w₂ hw2s1 (hle hw2l)⟩

private lemma planeToComplex_surj (p : EuclideanSpace ℝ (Fin 2)) :
    ∃ z : ℂ, complexToPlane z = p :=
  ⟨⟨p 0, p 1⟩, by ext i; fin_cases i <;> simp⟩

private lemma cyclic_diameter_inter_fixedPoint {Q : Polygon ℂ 4} (hQ : Function.Injective Q)
    {O : ℂ} {R : ℝ} (hR : 0 < R) (hcyc : ∀ k : Fin 4, dist (Q k) O = R)
    (hdiam : Q 0 + Q 2 = 2 * O) {o₁₃ : ℂ} {r₁₃ : ℝ}
    (horth13 : dist o₁₃ O ^ 2 = R ^ 2 + r₁₃ ^ 2)
    (hQ1 : dist (Q 1) o₁₃ = r₁₃) (hQ3 : dist (Q 3) o₁₃ = r₁₃)
    {w : ℂ} (hw02 : complexToPlane w ∈ line[ℝ, complexToPlane (Q 0), complexToPlane (Q 2)])
    (hw13 : dist w o₁₃ = r₁₃) :
    involutionGL hQ • (w : OnePoint ℂ) = w := by
  have he13 := complex_orth_circle_eq hR horth13 (hQ.ne (by decide)) (hcyc 1) (hcyc 3) hQ1 hQ3 hw13
  obtain ⟨s, hs⟩ :=
    mem_affineSpan_pair_iff_exists_lineMap_eq.mp (complexToPlane_affineSpan_pair.mp hw02)
  set q₀ := Q 0 - O; set a := Q 1 - O; set b := Q 3 - O; set z := w - O
  have hq2 : Q 2 - O = -q₀ := by linear_combination hdiam
  have hz_eq : z = ((1 - 2 * s : ℝ) : ℂ) * q₀ := by
    have hs' : w - O = ((1 - s : ℝ) : ℂ) * (Q 0 - O) + (s : ℂ) * (Q 2 - O) := by
      have := congrArg (· - O) hs
      rw [AffineMap.lineMap_apply_module, Complex.real_smul, Complex.real_smul] at this
      push_cast at this ⊢; linear_combination -this
    change w - O = _
    rw [hs', hq2]; dsimp [q₀]; push_cast; ring
  have hq0_norm : star q₀ * q₀ = ((R ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, complex_star_mul_eq_norm_sq, ← Complex.dist_eq, hcyc 0, Complex.ofReal_pow]
  have hstar_z : star z * q₀ ^ 2 = ((R ^ 2 : ℝ) : ℂ) * z := by
    rw [hz_eq, star_mul, Complex.star_def, Complex.conj_ofReal]
    calc star q₀ * ((1 - 2 * s : ℝ) : ℂ) * q₀ ^ 2
        = ((1 - 2 * s : ℝ) : ℂ) * (star q₀ * q₀) * q₀ := by ring
      _ = ((R ^ 2 : ℝ) : ℂ) * (((1 - 2 * s : ℝ) : ℂ) * q₀) := by rw [hq0_norm]; ring
  have hmul := congrArg (· * q₀ ^ 2) he13
  have hmul' : ((R ^ 2 : ℝ) : ℂ) * (z * ((a + b) * z - 2 * a * b)) =
      ((R ^ 2 : ℝ) : ℂ) * (2 * z * q₀ ^ 2 - q₀ ^ 2 * (a + b)) := by
    calc ((R ^ 2 : ℝ) : ℂ) * (z * ((a + b) * z - 2 * a * b))
        = (star z * q₀ ^ 2) * ((a + b) * z - 2 * a * b) := by rw [hstar_z]; ring
      _ = star z * ((a + b) * z - 2 * a * b) * q₀ ^ 2 := by ring
      _ = (2 * (R ^ 2 : ℂ) * z - (R ^ 2 : ℂ) * (a + b)) * q₀ ^ 2 := hmul
      _ = ((R ^ 2 : ℝ) : ℂ) * (2 * z * q₀ ^ 2 - q₀ ^ 2 * (a + b)) := by push_cast; ring
  have hR2 : ((R ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hR.ne')
  have hquad_z := mul_left_cancel₀ hR2 hmul'
  rw [involutionGL_smul_coe_eq_self_iff]
  have hQ2_val : Q 2 = 2 * O - Q 0 := by linear_combination hdiam
  dsimp [a, b, q₀, z] at hquad_z
  rw [hQ2_val]
  linear_combination hquad_z

private def rotPolygon (Q : Polygon ℂ 4) : Polygon ℂ 4 := ⟨fun k ↦ Q (k + 1)⟩

private lemma rotPolygon_injective {Q : Polygon ℂ 4} (hQ : Function.Injective Q) :
    Function.Injective (rotPolygon Q) := fun _ _ h ↦ add_right_cancel (hQ h)

private lemma involutionGL_rotPolygon_smul {Q : Polygon ℂ 4} (hQ : Function.Injective Q)
    (w : OnePoint ℂ) :
    involutionGL (rotPolygon_injective hQ) • w = involutionGL hQ • w := by
  have hpgl :
      involutionPGL (polygonEmb (rotPolygon_injective hQ)) = involutionPGL (polygonEmb hQ) := by
    refine (involutionPGL_unique fun k ↦ ?_).symm
    change involutionPGL (polygonEmb hQ) • polygonEmb hQ (k + 1) = polygonEmb hQ (k + 2 + 1)
    rw [involutionPGL_smul_apply, add_right_comm]
  rw [← OnePoint.pglMk_smul, ← involutionPGL_eq_mk_involutionGL, hpgl,
    involutionPGL_eq_mk_involutionGL, OnePoint.pglMk_smul]

private lemma not_both_diameters_of_center_ne {Q : Polygon ℂ 4} (hQ : Function.Injective Q)
    {O P : ℂ} {R : ℝ} (hcyc : ∀ k : Fin 4, dist (Q k) O = R)
    (hP02 : complexToPlane P ∈ line[ℝ, complexToPlane (Q 0), complexToPlane (Q 2)])
    (hP13 : complexToPlane P ∈ line[ℝ, complexToPlane (Q 1), complexToPlane (Q 3)])
    (hOP : O ≠ P) : ¬ (Q 0 + Q 2 = 2 * O ∧ Q 1 + Q 3 = 2 * O) := by
  rintro ⟨hd02, hd13⟩
  have hO_line : ∀ {a b : ℂ}, a + b = 2 * O → complexToPlane P ∈ line[ℝ, complexToPlane a,
      complexToPlane b] → ∃ u : ℝ, u ≠ 0 ∧ a - O = u • (P - O) := fun {a b} hab hPab ↦ by
    obtain ⟨t, ht⟩ :=
      mem_affineSpan_pair_iff_exists_lineMap_eq.mp (complexToPlane_affineSpan_pair.mp hPab)
    have ht' : (1 - t) • (a - O) + t • (b - O) = P - O := by
      rw [AffineMap.lineMap_apply_module] at ht
      rw [← ht]; module
    have hb : b - O = -(a - O) := eq_neg_of_add_eq_zero_left (by linear_combination hab)
    have hPO : P - O = (1 - 2 * t) • (a - O) := by
      rw [← ht', hb, smul_neg]
      module
    have hne0 : (1 - 2 * t : ℝ) ≠ 0 := fun h0 ↦ hOP.symm (sub_eq_zero.mp (by
      rw [hPO, h0, zero_smul]))
    refine ⟨(1 - 2 * t)⁻¹, inv_ne_zero hne0, ?_⟩
    rw [hPO, smul_smul, inv_mul_cancel₀ hne0, one_smul]
  obtain ⟨u0, hu0_ne, hu0⟩ := hO_line hd02 hP02
  obtain ⟨u1, _, hu1⟩ := hO_line hd13 hP13
  have hQ1_mem : complexToPlane (Q 1) ∈ line[ℝ, complexToPlane (Q 0), complexToPlane (Q 2)] := by
    rw [complexToPlane_affineSpan_pair, mem_affineSpan_pair_iff_exists_lineMap_eq]
    refine ⟨(u0 - u1) / (2 * u0), ?_⟩
    have hQ2 : Q 2 - O = -(Q 0 - O) := eq_neg_of_add_eq_zero_left (by linear_combination hd02)
    have hcoeff : (1 - (u0 - u1) / (2 * u0)) * u0 + ((u0 - u1) / (2 * u0)) * (-u0) = u1 := by
      field_simp [hu0_ne]; ring
    rw [AffineMap.lineMap_apply_module]
    have hdiff : (1 - (u0 - u1) / (2 * u0)) • Q 0 + ((u0 - u1) / (2 * u0)) • Q 2 - O =
        Q 1 - O := by
      calc (1 - (u0 - u1) / (2 * u0)) • Q 0 + ((u0 - u1) / (2 * u0)) • Q 2 - O
          = (1 - (u0 - u1) / (2 * u0)) • (Q 0 - O) +
              ((u0 - u1) / (2 * u0)) • (Q 2 - O) := by module
        _ = ((1 - (u0 - u1) / (2 * u0)) * u0 + ((u0 - u1) / (2 * u0)) * (-u0)) •
              (P - O) := by rw [hQ2, hu0, smul_neg, smul_smul, smul_smul]; module
        _ = Q 1 - O := by rw [hcoeff, hu1]
    exact sub_left_inj.mp hdiff
  have hcol : Collinear ℝ
      ({complexToPlane (Q 1), complexToPlane (Q 0), complexToPlane (Q 2)} :
        Set (EuclideanSpace ℝ (Fin 2))) :=
    collinear_insert_of_mem_affineSpan_pair hQ1_mem
  let Γ : Sphere (EuclideanSpace ℝ (Fin 2)) := ⟨complexToPlane O, R⟩
  have hmem : ∀ k : Fin 4, complexToPlane (Q k) ∈ Γ := fun k ↦ by
    rw [EuclideanGeometry.mem_sphere, complexToPlane_dist, hcyc k]
  exact not_collinear_of_mem_sphere (hmem 1) (hmem 0) (hmem 2)
    (fun h ↦ hQ.ne (by decide) (complexToPlane_injective h))
    (fun h ↦ hQ.ne (by decide) (complexToPlane_injective h))
    (fun h ↦ hQ.ne (by decide) (complexToPlane_injective h)) hcol

/-- Existence of finite orthogonal hyperbolic-diagonal circles `γ₀₂, γ₁₃` for any cyclic
quadrilateral whose diagonals are not diameters. -/
theorem cyclic_exists_orthogonal_hyperbolic_diagonals {Q : Polygon ℂ 4} (hQ : Function.Injective Q)
    {O : ℂ} {R : ℝ} (hR : 0 < R) (hcyc : ∀ k : Fin 4, dist (Q k) O = R)
    (h02 : Q 0 + Q 2 ≠ 2 * O) (h13 : Q 1 + Q 3 ≠ 2 * O) :
    ∃ γ₀₂ γ₁₃ : Sphere (EuclideanSpace ℝ (Fin 2)),
      0 < γ₀₂.radius ∧ 0 < γ₁₃.radius ∧
      IsOrthogonalSpheres ⟨complexToPlane O, R⟩ γ₀₂ ∧
      IsOrthogonalSpheres ⟨complexToPlane O, R⟩ γ₁₃ ∧
      complexToPlane (Q 0) ∈ γ₀₂ ∧ complexToPlane (Q 2) ∈ γ₀₂ ∧
      complexToPlane (Q 1) ∈ γ₁₃ ∧ complexToPlane (Q 3) ∈ γ₁₃ := by
  obtain ⟨o₀₂, r₀₂, hr02, ho02, hQ0, hQ2⟩ :=
    exists_orthogonal_circle_of_chord hR (hcyc 0) (hcyc 2) (hQ.ne (by decide)) h02
  obtain ⟨o₁₃, r₁₃, hr13, ho13, hQ1, hQ3⟩ :=
    exists_orthogonal_circle_of_chord hR (hcyc 1) (hcyc 3) (hQ.ne (by decide)) h13
  refine ⟨⟨complexToPlane o₀₂, r₀₂⟩, ⟨complexToPlane o₁₃, r₁₃⟩, hr02, hr13, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isOrthogonalSpheres_def, complexToPlane_dist, dist_comm]; exact ho02
  · rw [isOrthogonalSpheres_def, complexToPlane_dist, dist_comm]; exact ho13
  · rw [EuclideanGeometry.mem_sphere, complexToPlane_dist]; exact hQ0
  · rw [EuclideanGeometry.mem_sphere, complexToPlane_dist]; exact hQ2
  · rw [EuclideanGeometry.mem_sphere, complexToPlane_dist]; exact hQ1
  · rw [EuclideanGeometry.mem_sphere, complexToPlane_dist]; exact hQ3

private lemma cyclic_one_diam_fixedPoints {Q : Polygon ℂ 4} (hQ : Function.Injective Q)
    {O P : ℂ} {R : ℝ} (hR : 0 < R) (hcyc : ∀ k : Fin 4, dist (Q k) O = R)
    (hd02 : Q 0 + Q 2 = 2 * O) (hnd13 : Q 1 + Q 3 ≠ 2 * O)
    (hP02 : complexToPlane P ∈ line[ℝ, complexToPlane (Q 0), complexToPlane (Q 2)])
    (hP13 : complexToPlane P ∈ line[ℝ, complexToPlane (Q 1), complexToPlane (Q 3)])
    (hOP_pos : O ≠ P) (hOP_lt : dist O P < R) :
    ∃ zStar zTilde : ℂ, zStar ≠ zTilde ∧
      involutionGL hQ • (zStar : OnePoint ℂ) = zStar ∧
      involutionGL hQ • (zTilde : OnePoint ℂ) = zTilde ∧
      dist O zStar ≤ dist O zTilde ∧
      Collinear ℝ ({complexToPlane O, complexToPlane P, complexToPlane zStar,
        complexToPlane zTilde} : Set (EuclideanSpace ℝ (Fin 2))) ∧
      dist O zStar * dist O zTilde = R ^ 2 ∧
      dist P zStar * dist P zTilde = R ^ 2 - dist O P ^ 2 ∧
      Sbtw ℝ (complexToPlane zStar) (complexToPlane P) (complexToPlane zTilde) ∧
      Sbtw ℝ (complexToPlane O) (complexToPlane P) (complexToPlane zTilde) ∧
      Sbtw ℝ (complexToPlane O) (complexToPlane zStar) (complexToPlane P) ∧
      dist O zStar = (R / dist O P) * (R - Real.sqrt (R ^ 2 - dist O P ^ 2)) ∧
      dist O zTilde = (R / dist O P) * (R + Real.sqrt (R ^ 2 - dist O P ^ 2)) := by
  obtain ⟨o₁₃, r₁₃, hr13, ho13, hQ1, hQ3⟩ :=
    exists_orthogonal_circle_of_chord hR (hcyc 1) (hcyc 3) (hQ.ne (by decide)) hnd13
  let Γ : Sphere (EuclideanSpace ℝ (Fin 2)) := ⟨complexToPlane O, R⟩
  let γ₁₃ : Sphere (EuclideanSpace ℝ (Fin 2)) := ⟨complexToPlane o₁₃, r₁₃⟩
  have horth13 : IsOrthogonalSpheres Γ γ₁₃ := by
    rw [isOrthogonalSpheres_def, complexToPlane_dist, dist_comm]; exact ho13
  have hc13 : Γ.center ≠ γ₁₃.center := horth13.center_ne hR
  have hQ1Γ : complexToPlane (Q 1) ∈ Γ := by
    rw [EuclideanGeometry.mem_sphere, complexToPlane_dist]; exact hcyc 1
  have hQ3Γ : complexToPlane (Q 3) ∈ Γ := by
    rw [EuclideanGeometry.mem_sphere, complexToPlane_dist]; exact hcyc 3
  have hQ1γ : complexToPlane (Q 1) ∈ γ₁₃ := by
    rw [EuclideanGeometry.mem_sphere, complexToPlane_dist]; exact hQ1
  have hQ3γ : complexToPlane (Q 3) ∈ γ₁₃ := by
    rw [EuclideanGeometry.mem_sphere, complexToPlane_dist]; exact hQ3
  have hPrad : complexToPlane P ∈ Γ.radicalAxis γ₁₃ := by
    rw [Sphere.radicalAxis_eq_affineSpan_of_mem_of_mem_of_ne hc13 hQ1Γ hQ1γ hQ3Γ hQ3γ
      (fun h ↦ hQ.ne (by decide) (complexToPlane_injective h))]
    exact hP13
  have hpowP : γ₁₃.power (complexToPlane P) < 0 := by
    rw [← Sphere.mem_radicalAxis_iff.mp hPrad, Sphere.power, complexToPlane_dist, dist_comm P O,
      sub_neg]
    exact pow_lt_pow_left₀ hOP_lt dist_nonneg two_ne_zero
  have hPdist : dist (complexToPlane P) γ₁₃.center < γ₁₃.radius := by
    rw [← Sphere.power_neg_iff_dist_center_lt_radius hr13.le]; exact hpowP
  obtain ⟨w₁, w₂, hw_ne, hw1γ, hw2γ, hw1l, hw2l⟩ := exists_two_inter_line_sphere
    (fun h ↦ hQ.ne (by decide) (complexToPlane_injective h)) hP02 hPdist
  obtain ⟨u₁, hu₁⟩ := planeToComplex_surj w₁
  obtain ⟨u₂, hu₂⟩ := planeToComplex_surj w₂
  subst hu₁ hu₂
  have hu_ne : u₁ ≠ u₂ := fun h ↦ hw_ne (congrArg complexToPlane h)
  have hu1_fix := cyclic_diameter_inter_fixedPoint hQ hR hcyc hd02 ho13 hQ1 hQ3 hw1l
    (by simpa [γ₁₃, EuclideanGeometry.mem_sphere, complexToPlane_dist] using hw1γ)
  have hu2_fix := cyclic_diameter_inter_fixedPoint hQ hR hcyc hd02 ho13 hQ1 hQ3 hw2l
    (by simpa [γ₁₃, EuclideanGeometry.mem_sphere, complexToPlane_dist] using hw2γ)
  have hO_span : complexToPlane O ∈ line[ℝ, complexToPlane (Q 0), complexToPlane (Q 2)] := by
    rw [complexToPlane_affineSpan_pair, mem_affineSpan_pair_iff_exists_lineMap_eq]
    refine ⟨1 / 2, ?_⟩
    rw [AffineMap.lineMap_apply_module, Complex.real_smul, Complex.real_smul]
    push_cast; linear_combination hd02 / 2
  have h_orient : ∀ zS zT : ℂ, zS ≠ zT →
      involutionGL hQ • (zS : OnePoint ℂ) = zS → involutionGL hQ • (zT : OnePoint ℂ) = zT →
      complexToPlane zS ∈ γ₁₃ → complexToPlane zT ∈ γ₁₃ →
      complexToPlane zS ∈ line[ℝ, complexToPlane (Q 0), complexToPlane (Q 2)] →
      complexToPlane zT ∈ line[ℝ, complexToPlane (Q 0), complexToPlane (Q 2)] →
      dist O zS ≤ dist O zT →
      ∃ zStar zTilde : ℂ, zStar ≠ zTilde ∧
        involutionGL hQ • (zStar : OnePoint ℂ) = zStar ∧
        involutionGL hQ • (zTilde : OnePoint ℂ) = zTilde ∧
        dist O zStar ≤ dist O zTilde ∧
        Collinear ℝ ({complexToPlane O, complexToPlane P, complexToPlane zStar,
          complexToPlane zTilde} : Set (EuclideanSpace ℝ (Fin 2))) ∧
        dist O zStar * dist O zTilde = R ^ 2 ∧
        dist P zStar * dist P zTilde = R ^ 2 - dist O P ^ 2 ∧
        Sbtw ℝ (complexToPlane zStar) (complexToPlane P) (complexToPlane zTilde) ∧
        Sbtw ℝ (complexToPlane O) (complexToPlane P) (complexToPlane zTilde) ∧
        Sbtw ℝ (complexToPlane O) (complexToPlane zStar) (complexToPlane P) ∧
        dist O zStar = (R / dist O P) * (R - Real.sqrt (R ^ 2 - dist O P ^ 2)) ∧
        dist O zTilde = (R / dist O P) * (R + Real.sqrt (R ^ 2 - dist O P ^ 2)) := by
    intro zS zT hzST hzS_fix hzT_fix hzSγ hzTγ hzSl hzTl hle
    have h_mem_zz : ∀ {w : ℂ},
        complexToPlane w ∈ line[ℝ, complexToPlane (Q 0), complexToPlane (Q 2)] →
        complexToPlane w ∈ line[ℝ, complexToPlane zS, complexToPlane zT] := fun {w} hw ↦ by
      obtain ⟨s₁, hs1⟩ :=
        mem_affineSpan_pair_iff_exists_lineMap_eq.mp (complexToPlane_affineSpan_pair.mp hzSl)
      obtain ⟨s₂, hs2⟩ :=
        mem_affineSpan_pair_iff_exists_lineMap_eq.mp (complexToPlane_affineSpan_pair.mp hzTl)
      obtain ⟨s, hs⟩ :=
        mem_affineSpan_pair_iff_exists_lineMap_eq.mp (complexToPlane_affineSpan_pair.mp hw)
      have hs12 : s₂ - s₁ ≠ 0 := fun h0 ↦ hzST (by rw [← hs1, ← hs2, sub_eq_zero.mp h0])
      rw [complexToPlane_affineSpan_pair, mem_affineSpan_pair_iff_exists_lineMap_eq]
      refine ⟨(s - s₁) / (s₂ - s₁), ?_⟩
      rw [← hs1, ← hs2, ← hs]
      simp only [AffineMap.lineMap_apply_module]
      have hc1 : (1 - (s - s₁) / (s₂ - s₁)) * (1 - s₁) + (s - s₁) / (s₂ - s₁) * (1 - s₂) =
          1 - s := by field_simp [hs12]; ring
      have hc2 : (1 - (s - s₁) / (s₂ - s₁)) * s₁ + (s - s₁) / (s₂ - s₁) * s₂ = s := by
        field_simp [hs12]; ring
      calc (1 - (s - s₁) / (s₂ - s₁)) • ((1 - s₁) • Q 0 + s₁ • Q 2) +
            ((s - s₁) / (s₂ - s₁)) • ((1 - s₂) • Q 0 + s₂ • Q 2)
          = ((1 - (s - s₁) / (s₂ - s₁)) * (1 - s₁) + (s - s₁) / (s₂ - s₁) * (1 - s₂)) • Q 0 +
              ((1 - (s - s₁) / (s₂ - s₁)) * s₁ + (s - s₁) / (s₂ - s₁) * s₂) • Q 2 := by module
        _ = (1 - s) • Q 0 + s • Q 2 := by rw [hc1, hc2]
    have hO_zz : Γ.center ∈ line[ℝ, complexToPlane zS, complexToPlane zT] :=
      h_mem_zz hO_span
    have hP_zz : complexToPlane P ∈ line[ℝ, complexToPlane zS, complexToPlane zT] :=
      h_mem_zz hP02
    have hcol : Collinear ℝ ({complexToPlane O, complexToPlane P, complexToPlane zS,
        complexToPlane zT} : Set (EuclideanSpace ℝ (Fin 2))) :=
      collinear_insert_insert_of_mem_affineSpan_pair hO_zz hP_zz
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := dist_center_fixedPoints_of_one_orth_circle hR horth13
      hzSγ hzTγ (fun h ↦ hzST (complexToPlane_injective h)) hO_zz hP_zz hPrad
      (fun h ↦ hOP_pos (complexToPlane_injective h))
      (by simpa [Γ, complexToPlane_dist] using hOP_lt)
      (by simpa [Γ, complexToPlane_dist] using hle)
    exact ⟨zS, zT, hzST, hzS_fix, hzT_fix, hle, hcol,
      by simpa [Γ, complexToPlane_dist] using h1,
      by simpa [Γ, complexToPlane_dist] using h2,
      h3, h4, h5,
      by simpa [Γ, complexToPlane_dist] using h6,
      by simpa [Γ, complexToPlane_dist] using h7⟩
  rcases le_total (dist O u₁) (dist O u₂) with hle | hle
  · exact h_orient u₁ u₂ hu_ne hu1_fix hu2_fix hw1γ hw2γ hw1l hw2l hle
  · exact h_orient u₂ u₁ hu_ne.symm hu2_fix hu1_fix hw2γ hw1γ hw2l hw1l hle

/-- Unconditional Lemma 7 and Proposition 9 for cyclic quadrilaterals whose diagonals intersect
strictly inside the circumcircle away from `O`, covering both the general case (via constructed
orthogonal circles `γ₀₂, γ₁₃`) and the diameter-diagonal edge case. -/
theorem cyclic_collinear_and_dist_center_fixedPoints_eq {Q : Polygon ℂ 4}
    (hQ : Function.Injective Q) {O P : ℂ} {R : ℝ} (hR : 0 < R)
    (hcyc : ∀ k : Fin 4, dist (Q k) O = R)
    (hP02 : complexToPlane P ∈ line[ℝ, complexToPlane (Q 0), complexToPlane (Q 2)])
    (hP13 : complexToPlane P ∈ line[ℝ, complexToPlane (Q 1), complexToPlane (Q 3)])
    (hOP_pos : O ≠ P) (hOP_lt : dist O P < R) :
    ∃ zStar zTilde : ℂ, zStar ≠ zTilde ∧
      involutionGL hQ • (zStar : OnePoint ℂ) = zStar ∧
      involutionGL hQ • (zTilde : OnePoint ℂ) = zTilde ∧
      dist O zStar ≤ dist O zTilde ∧
      Collinear ℝ ({complexToPlane O, complexToPlane P, complexToPlane zStar,
        complexToPlane zTilde} : Set (EuclideanSpace ℝ (Fin 2))) ∧
      dist O zStar * dist O zTilde = R ^ 2 ∧
      dist P zStar * dist P zTilde = R ^ 2 - dist O P ^ 2 ∧
      Sbtw ℝ (complexToPlane zStar) (complexToPlane P) (complexToPlane zTilde) ∧
      Sbtw ℝ (complexToPlane O) (complexToPlane P) (complexToPlane zTilde) ∧
      Sbtw ℝ (complexToPlane O) (complexToPlane zStar) (complexToPlane P) ∧
      dist O zStar = (R / dist O P) * (R - Real.sqrt (R ^ 2 - dist O P ^ 2)) ∧
      dist O zTilde = (R / dist O P) * (R + Real.sqrt (R ^ 2 - dist O P ^ 2)) := by
  by_cases hd02 : Q 0 + Q 2 = 2 * O
  · have hnd13 : Q 1 + Q 3 ≠ 2 * O := fun h ↦
      not_both_diameters_of_center_ne hQ hcyc hP02 hP13 hOP_pos ⟨hd02, h⟩
    exact cyclic_one_diam_fixedPoints hQ hR hcyc hd02 hnd13 hP02 hP13 hOP_pos hOP_lt
  · by_cases hd13 : Q 1 + Q 3 = 2 * O
    · have hnd_rot : rotPolygon Q 1 + rotPolygon Q 3 ≠ 2 * O := by
        change Q 2 + Q 0 ≠ 2 * O; rwa [add_comm]
      have hP_rot : complexToPlane P ∈
          line[ℝ, complexToPlane (rotPolygon Q 1), complexToPlane (rotPolygon Q 3)] := by
        change complexToPlane P ∈ line[ℝ, complexToPlane (Q 2), complexToPlane (Q 0)]
        rwa [Set.pair_comm] at hP02
      obtain ⟨zStar, zTilde, hz_ne, hzS_fix, hzT_fix, hle, hcol, hmO, hmP, hs1, hs2, hs3,
        hdS, hdT⟩ := cyclic_one_diam_fixedPoints (rotPolygon_injective hQ) hR
        (fun k ↦ hcyc (k + 1)) hd13 hnd_rot
        (by simpa [rotPolygon] using hP13) hP_rot hOP_pos hOP_lt
      exact ⟨zStar, zTilde, hz_ne,
        by rwa [← involutionGL_rotPolygon_smul hQ],
        by rwa [← involutionGL_rotPolygon_smul hQ],
        hle, hcol, hmO, hmP, hs1, hs2, hs3, hdS, hdT⟩
    · obtain ⟨o₀₂, r₀₂, hr02, ho02, hQ0, hQ2⟩ :=
        exists_orthogonal_circle_of_chord hR (hcyc 0) (hcyc 2) (hQ.ne (by decide)) hd02
      obtain ⟨o₁₃, r₁₃, hr13, ho13, hQ1, hQ3⟩ :=
        exists_orthogonal_circle_of_chord hR (hcyc 1) (hcyc 3) (hQ.ne (by decide)) hd13
      let Γ : Sphere (EuclideanSpace ℝ (Fin 2)) := ⟨complexToPlane O, R⟩
      let γ₀₂ : Sphere (EuclideanSpace ℝ (Fin 2)) := ⟨complexToPlane o₀₂, r₀₂⟩
      let γ₁₃ : Sphere (EuclideanSpace ℝ (Fin 2)) := ⟨complexToPlane o₁₃, r₁₃⟩
      have horth02 : IsOrthogonalSpheres Γ γ₀₂ := by
        rw [isOrthogonalSpheres_def, complexToPlane_dist, dist_comm]; exact ho02
      have horth13 : IsOrthogonalSpheres Γ γ₁₃ := by
        rw [isOrthogonalSpheres_def, complexToPlane_dist, dist_comm]; exact ho13
      have hQ0Γ : complexToPlane (Q 0) ∈ Γ := by
        rw [EuclideanGeometry.mem_sphere, complexToPlane_dist]; exact hcyc 0
      have hQ1Γ : complexToPlane (Q 1) ∈ Γ := by
        rw [EuclideanGeometry.mem_sphere, complexToPlane_dist]; exact hcyc 1
      have hQ2Γ : complexToPlane (Q 2) ∈ Γ := by
        rw [EuclideanGeometry.mem_sphere, complexToPlane_dist]; exact hcyc 2
      have hQ3Γ : complexToPlane (Q 3) ∈ Γ := by
        rw [EuclideanGeometry.mem_sphere, complexToPlane_dist]; exact hcyc 3
      have hQ0γ : complexToPlane (Q 0) ∈ γ₀₂ := by
        rw [EuclideanGeometry.mem_sphere, complexToPlane_dist]; exact hQ0
      have hQ2γ : complexToPlane (Q 2) ∈ γ₀₂ := by
        rw [EuclideanGeometry.mem_sphere, complexToPlane_dist]; exact hQ2
      have hQ1γ : complexToPlane (Q 1) ∈ γ₁₃ := by
        rw [EuclideanGeometry.mem_sphere, complexToPlane_dist]; exact hQ1
      have hQ3γ : complexToPlane (Q 3) ∈ γ₁₃ := by
        rw [EuclideanGeometry.mem_sphere, complexToPlane_dist]; exact hQ3
      have hc02 : Γ.center ≠ γ₀₂.center := horth02.center_ne hR
      have hc13 : Γ.center ≠ γ₁₃.center := horth13.center_ne hR
      have hcc : γ₀₂.center ≠ γ₁₃.center := fun heq ↦ by
        have hP_radG1 : complexToPlane P ∈ Γ.radicalAxis γ₀₂ := by
          rw [Sphere.radicalAxis_eq_affineSpan_of_mem_of_mem_of_ne hc02 hQ0Γ hQ0γ hQ2Γ hQ2γ
            (fun h ↦ hQ.ne (by decide) (complexToPlane_injective h))]; exact hP02
        have hr02_eq : r₀₂ = r₁₃ := by
          have h1 : γ₀₂.power (complexToPlane O) = γ₁₃.power (complexToPlane O) :=
            horth02.power_center_eq.trans horth13.power_center_eq.symm
          rw [Sphere.power, Sphere.power, show γ₁₃.center = γ₀₂.center from heq.symm] at h1
          exact (sq_eq_sq₀ hr02.le hr13.le).mp (by linarith)
        have hγ_eq : γ₀₂ = γ₁₃ := Sphere.ext heq hr02_eq
        have hrad02 : Γ.radicalAxis γ₀₂ = line[ℝ, complexToPlane (Q 0), complexToPlane (Q 2)] :=
          Sphere.radicalAxis_eq_affineSpan_of_mem_of_mem_of_ne hc02 hQ0Γ hQ0γ hQ2Γ hQ2γ
            (fun h ↦ hQ.ne (by decide) (complexToPlane_injective h))
        have hQ1_line : complexToPlane (Q 1) ∈
            line[ℝ, complexToPlane (Q 0), complexToPlane (Q 2)] :=
          hrad02 ▸ Sphere.mem_radicalAxis_of_mem_of_mem hQ1Γ (hγ_eq ▸ hQ1γ)
        exact not_collinear_of_mem_sphere hQ1Γ hQ0Γ hQ2Γ
          (fun h ↦ hQ.ne (by decide) (complexToPlane_injective h))
          (fun h ↦ hQ.ne (by decide) (complexToPlane_injective h))
          (fun h ↦ hQ.ne (by decide) (complexToPlane_injective h))
          (collinear_insert_of_mem_affineSpan_pair hQ1_line)
      have hPrad1 : complexToPlane P ∈ γ₀₂.radicalAxis Γ := by
        rw [Sphere.radicalAxis_comm,
          Sphere.radicalAxis_eq_affineSpan_of_mem_of_mem_of_ne hc02 hQ0Γ hQ0γ hQ2Γ hQ2γ
            (fun h ↦ hQ.ne (by decide) (complexToPlane_injective h))]
        exact hP02
      have hPrad2 : complexToPlane P ∈ Γ.radicalAxis γ₁₃ := by
        rw [Sphere.radicalAxis_eq_affineSpan_of_mem_of_mem_of_ne hc13 hQ1Γ hQ1γ hQ3Γ hQ3γ
          (fun h ↦ hQ.ne (by decide) (complexToPlane_injective h))]
        exact hP13
      have hP_rad : complexToPlane P ∈ γ₀₂.radicalAxis γ₁₃ :=
        Sphere.radicalAxis_inf_le_radicalAxis γ₀₂ Γ γ₁₃ ⟨hPrad1, hPrad2⟩
      have hP_dist02 : dist (complexToPlane P) γ₀₂.center < γ₀₂.radius := by
        rw [← Sphere.power_neg_iff_dist_center_lt_radius hr02.le,
          Sphere.mem_radicalAxis_iff.mp hPrad1, Sphere.power, complexToPlane_dist, dist_comm P O,
          sub_neg]
        exact pow_lt_pow_left₀ hOP_lt dist_nonneg two_ne_zero
      obtain ⟨w₁, w₂, hw_ne, hw1_02, hw2_02, hw1_13, hw2_13⟩ :=
        exists_two_inter_spheres_of_rad_lt hr13.le hcc hP_rad hP_dist02
      obtain ⟨u₁, hu₁⟩ := planeToComplex_surj w₁
      obtain ⟨u₂, hu₂⟩ := planeToComplex_surj w₂
      subst hu₁ hu₂
      have hu_ne : u₁ ≠ u₂ := fun h ↦ hw_ne (congrArg complexToPlane h)
      have hfix : ∀ u, complexToPlane u ∈ γ₀₂ → complexToPlane u ∈ γ₁₃ →
          involutionGL hQ • (u : OnePoint ℂ) = u := fun u hu02 hu13 ↦
        cyclic_orthogonal_inter_fixedPoint hQ hR hcyc ho02 ho13 hQ0 hQ2 hQ1 hQ3
          (by simpa [γ₀₂, EuclideanGeometry.mem_sphere, complexToPlane_dist] using hu02)
          (by simpa [γ₁₃, EuclideanGeometry.mem_sphere, complexToPlane_dist] using hu13)
      have h_pack : ∀ zS zT : ℂ, zS ≠ zT →
          complexToPlane zS ∈ γ₀₂ → complexToPlane zS ∈ γ₁₃ →
          complexToPlane zT ∈ γ₀₂ → complexToPlane zT ∈ γ₁₃ →
          dist O zS ≤ dist O zT →
          ∃ zStar zTilde : ℂ, zStar ≠ zTilde ∧
            involutionGL hQ • (zStar : OnePoint ℂ) = zStar ∧
            involutionGL hQ • (zTilde : OnePoint ℂ) = zTilde ∧
            dist O zStar ≤ dist O zTilde ∧
            Collinear ℝ ({complexToPlane O, complexToPlane P, complexToPlane zStar,
              complexToPlane zTilde} : Set (EuclideanSpace ℝ (Fin 2))) ∧
            dist O zStar * dist O zTilde = R ^ 2 ∧
            dist P zStar * dist P zTilde = R ^ 2 - dist O P ^ 2 ∧
            Sbtw ℝ (complexToPlane zStar) (complexToPlane P) (complexToPlane zTilde) ∧
            Sbtw ℝ (complexToPlane O) (complexToPlane P) (complexToPlane zTilde) ∧
            Sbtw ℝ (complexToPlane O) (complexToPlane zStar) (complexToPlane P) ∧
            dist O zStar = (R / dist O P) * (R - Real.sqrt (R ^ 2 - dist O P ^ 2)) ∧
            dist O zTilde = (R / dist O P) * (R + Real.sqrt (R ^ 2 - dist O P ^ 2)) := by
        intro zS zT hzST hzS02 hzS13 hzT02 hzT13 hle
        have hcol := (collinear_of_orthogonal_hyperbolic_diagonals hR hQ0Γ hQ1Γ hQ2Γ hQ3Γ
          (fun h ↦ hQ.ne (by decide) (complexToPlane_injective h))
          (fun h ↦ hQ.ne (by decide) (complexToPlane_injective h))
          (fun h ↦ hQ.ne (by decide) (complexToPlane_injective h))
          (fun h ↦ hQ.ne (by decide) (complexToPlane_injective h))
          horth02 horth13 hQ0γ hQ2γ hQ1γ hQ3γ hzS02 hzS13 hzT02 hzT13
          (fun h ↦ hzST (complexToPlane_injective h)) hP02 hP13).1
        obtain ⟨hmO, hmP, hs1, hs2, hs3, hdS, hdT⟩ := dist_center_fixedPoints_eq hR hQ0Γ hQ1Γ hQ2Γ
          hQ3Γ (fun h ↦ hQ.ne (by decide) (complexToPlane_injective h))
          (fun h ↦ hQ.ne (by decide) (complexToPlane_injective h))
          (fun h ↦ hQ.ne (by decide) (complexToPlane_injective h))
          (fun h ↦ hQ.ne (by decide) (complexToPlane_injective h))
          horth02 horth13 hQ0γ hQ2γ hQ1γ hQ3γ hzS02 hzS13 hzT02 hzT13
          (fun h ↦ hzST (complexToPlane_injective h)) hP02 hP13
          (fun h ↦ hOP_pos (complexToPlane_injective h))
          (by simpa [Γ, complexToPlane_dist] using hOP_lt)
          (by simpa [Γ, complexToPlane_dist] using hle)
        exact ⟨zS, zT, hzST, hfix zS hzS02 hzS13, hfix zT hzT02 hzT13, hle, hcol,
          by simpa [Γ, complexToPlane_dist] using hmO,
          by simpa [Γ, complexToPlane_dist] using hmP,
          hs1, hs2, hs3,
          by simpa [Γ, complexToPlane_dist] using hdS,
          by simpa [Γ, complexToPlane_dist] using hdT⟩
      rcases le_total (dist O u₁) (dist O u₂) with hle | hle
      · exact h_pack u₁ u₂ hu_ne hw1_02 hw1_13 hw2_02 hw2_13 hle
      · exact h_pack u₂ u₁ hu_ne.symm hw2_02 hw2_13 hw1_02 hw1_13 hle

/-- Rational non-parallelogram cyclic quadrilateral on the circle of radius `5` centered at `0`:
`(7/5 - 24i/5, 4 - 3i, 4 + 3i, 7/5 + 24i/5)`, with diagonal intersection `P = 3`, interior fixed
point `z* = 5/3 ∈ kernel`, and exterior fixed point `z̃* = 15`. -/
@[nolint defsWithUnderscore] noncomputable def cyclicRationalQuad : Polygon ℂ 4 :=
  ⟨![((7 / 5 : ℝ) : ℂ) + ((-24 / 5 : ℝ) : ℂ) * Complex.I,
     ((4 : ℝ) : ℂ) + ((-3 : ℝ) : ℂ) * Complex.I,
     ((4 : ℝ) : ℂ) + ((3 : ℝ) : ℂ) * Complex.I,
     ((7 / 5 : ℝ) : ℂ) + ((24 / 5 : ℝ) : ℂ) * Complex.I]⟩

theorem cyclicRationalQuad_on_circle (k : Fin 4) : dist (cyclicRationalQuad k) 0 = 5 := by
  fin_cases k <;> dsimp <;>
  · simp only [dist_zero_right, cyclicRationalQuad, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons,
      Complex.norm_def, Complex.normSq_apply]
    norm_num
    rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

theorem cyclicRationalQuad_isStrictlyPosConvex :
    (cyclicRationalQuad.map complexToPlane).IsStrictlyPosConvex stdPlaneOrientation := by
  refine ⟨by norm_num, fun i k hki hkr ↦ ?_⟩
  rw [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def, Polygon.map_apply,
    Polygon.map_apply, Polygon.map_apply, vsub_eq_sub, vsub_eq_sub,
    stdPlaneOrientation_areaForm_apply]
  simp only [finRotate_apply, PiLp.sub_apply, complexToPlane_apply]
  fin_cases i <;> fin_cases k <;> simp_all [cyclicRationalQuad] <;> norm_num

theorem cyclicRationalQuad_isSimple : cyclicRationalQuad.IsSimple ℝ :=
  (Polygon.isSimple_map_iff complexToPlane_injective).mp
    cyclicRationalQuad_isStrictlyPosConvex.isSimple

theorem cyclicRationalQuad_not_isParallelogram : ¬ IsParallelogram cyclicRationalQuad := by
  intro hp
  have h := congrArg Complex.im ((isParallelogram_def _).mp hp)
  simp [cyclicRationalQuad] at h; norm_num at h

theorem cyclicRationalQuad_prop9_witness :
    let zStar : ℂ := ((5 / 3 : ℝ) : ℂ)
    let zTilde : ℂ := ((15 : ℝ) : ℂ)
    let o02 : ℂ := ((25 / 3 : ℝ) : ℂ) + ((-25 / 9 : ℝ) : ℂ) * Complex.I
    let o13 : ℂ := ((25 / 3 : ℝ) : ℂ) + ((25 / 9 : ℝ) : ℂ) * Complex.I
    let P : ℂ := ((3 : ℝ) : ℂ)
    zStar ∈ kernel cyclicRationalQuad ∧ zTilde ∉ kernel cyclicRationalQuad ∧
    IsOrthogonalSpheres ⟨complexToPlane 0, 5⟩ ⟨complexToPlane o02, 65 / 9⟩ ∧
    IsOrthogonalSpheres ⟨complexToPlane 0, 5⟩ ⟨complexToPlane o13, 65 / 9⟩ ∧
    dist (cyclicRationalQuad 0) o02 = 65 / 9 ∧ dist (cyclicRationalQuad 2) o02 = 65 / 9 ∧
    dist (cyclicRationalQuad 1) o13 = 65 / 9 ∧ dist (cyclicRationalQuad 3) o13 = 65 / 9 ∧
    dist zStar o02 = 65 / 9 ∧ dist zStar o13 = 65 / 9 ∧
    dist zTilde o02 = 65 / 9 ∧ dist zTilde o13 = 65 / 9 ∧
    complexToPlane P ∈ line[ℝ, complexToPlane (cyclicRationalQuad 0),
      complexToPlane (cyclicRationalQuad 2)] ∧
    complexToPlane P ∈ line[ℝ, complexToPlane (cyclicRationalQuad 1),
      complexToPlane (cyclicRationalQuad 3)] ∧
    (∀ f : Fin 4 → ℝ, IsMinOn (fun z ↦ optEnergy cyclicRationalQuad z f)
      (kernel cyclicRationalQuad) zStar) := by
  intro zStar zTilde o02 o13 P
  have hker : zStar ∈ kernel cyclicRationalQuad := by
    rw [mem_kernel_iff]; intro k
    rw [← mul_pos_iff_of_pos_left (by norm_num : (0 : ℝ) < 2), two_mul_triSignedArea_eq]
    fin_cases k <;> norm_num [cyclicRationalQuad, zStar]
  have hnot : zTilde ∉ kernel cyclicRationalQuad := by
    rw [mem_kernel_iff]; intro h
    have h0 := h 0
    rw [← mul_pos_iff_of_pos_left (by norm_num : (0 : ℝ) < 2), two_mul_triSignedArea_eq] at h0
    norm_num [cyclicRationalQuad, zTilde] at h0
  have hd_val : ∀ a b : ℂ, (a.re - b.re) ^ 2 + (a.im - b.im) ^ 2 = (65 / 9 : ℝ) ^ 2 →
      dist a b = 65 / 9 := fun a b h ↦ by
    rw [Complex.dist_eq, Complex.norm_def, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im]
    rw [show (a.re - b.re) * (a.re - b.re) + (a.im - b.im) * (a.im - b.im) =
      (a.re - b.re) ^ 2 + (a.im - b.im) ^ 2 by ring, h, Real.sqrt_sq (by norm_num)]
  have ho02 : IsOrthogonalSpheres ⟨complexToPlane 0, 5⟩ ⟨complexToPlane o02, 65 / 9⟩ := by
    rw [isOrthogonalSpheres_def, complexToPlane_dist, Complex.dist_eq,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [o02]; norm_num
  have ho13 : IsOrthogonalSpheres ⟨complexToPlane 0, 5⟩ ⟨complexToPlane o13, 65 / 9⟩ := by
    rw [isOrthogonalSpheres_def, complexToPlane_dist, Complex.dist_eq,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [o13]; norm_num
  have hQ0 : dist (cyclicRationalQuad 0) o02 = 65 / 9 :=
    hd_val _ _ (by simp [cyclicRationalQuad, o02]; norm_num)
  have hQ2 : dist (cyclicRationalQuad 2) o02 = 65 / 9 :=
    hd_val _ _ (by simp [cyclicRationalQuad, o02]; norm_num)
  have hQ1 : dist (cyclicRationalQuad 1) o13 = 65 / 9 :=
    hd_val _ _ (by simp [cyclicRationalQuad, o13]; norm_num)
  have hQ3 : dist (cyclicRationalQuad 3) o13 = 65 / 9 :=
    hd_val _ _ (by simp [cyclicRationalQuad, o13]; norm_num)
  have hzS02 : dist zStar o02 = 65 / 9 := hd_val _ _ (by simp [zStar, o02]; norm_num)
  have hzS13 : dist zStar o13 = 65 / 9 := hd_val _ _ (by simp [zStar, o13]; norm_num)
  have hzT02 : dist zTilde o02 = 65 / 9 := hd_val _ _ (by simp [zTilde, o02]; norm_num)
  have hzT13 : dist zTilde o13 = 65 / 9 := hd_val _ _ (by simp [zTilde, o13]; norm_num)
  have hP02 : complexToPlane P ∈ line[ℝ, complexToPlane (cyclicRationalQuad 0),
      complexToPlane (cyclicRationalQuad 2)] := by
    rw [complexToPlane_affineSpan_pair, mem_affineSpan_pair_iff_exists_lineMap_eq]
    refine ⟨8 / 13, ?_⟩
    rw [AffineMap.lineMap_apply_module, Complex.real_smul, Complex.real_smul]
    apply Complex.ext <;> simp [cyclicRationalQuad, P] <;> norm_num
  have hP13 : complexToPlane P ∈ line[ℝ, complexToPlane (cyclicRationalQuad 1),
      complexToPlane (cyclicRationalQuad 3)] := by
    rw [complexToPlane_affineSpan_pair, mem_affineSpan_pair_iff_exists_lineMap_eq]
    refine ⟨5 / 13, ?_⟩
    rw [AffineMap.lineMap_apply_module, Complex.real_smul, Complex.real_smul]
    apply Complex.ext <;> simp [cyclicRationalQuad, P] <;> norm_num
  have ho02' : dist o02 0 ^ 2 = 5 ^ 2 + (65 / 9) ^ 2 := by
    rw [dist_comm, ← complexToPlane_dist]; exact ho02
  have ho13' : dist o13 0 ^ 2 = 5 ^ 2 + (65 / 9) ^ 2 := by
    rw [dist_comm, ← complexToPlane_dist]; exact ho13
  have hfix : involutionGL cyclicRationalQuad_isSimple.injective • (zStar : OnePoint ℂ) = zStar :=
    cyclic_orthogonal_inter_fixedPoint cyclicRationalQuad_isSimple.injective
      (by norm_num : (0 : ℝ) < 5) cyclicRationalQuad_on_circle ho02' ho13'
      hQ0 hQ2 hQ1 hQ3 hzS02 hzS13
  refine ⟨hker, hnot, ho02, ho13, hQ0, hQ2, hQ1, hQ3, hzS02, hzS13, hzT02, hzT13, hP02, hP13,
    fun f _ hz ↦ optEnergy_min_of_fixedPoint_mem_kernel cyclicRationalQuad_isSimple hker hfix f hz⟩

/-- Explicit Euclidean circumcenter of a non-collinear planar triangle `(a, b, c) : ℂ`. -/
@[nolint defsWithUnderscore] noncomputable def planarCircumcenter (a b c : ℂ) : ℂ :=
  a + Complex.I * ((((‖c - a‖ ^ 2 : ℝ) : ℂ) * (b - a) -
      ((‖b - a‖ ^ 2 : ℝ) : ℂ) * (c - a))) /
    ((2 * (star (b - a) * (c - a)).im : ℝ) : ℂ)

theorem planarCircumcenter_dist_eq {a b c : ℂ} (hA : (star (b - a) * (c - a)).im ≠ 0) :
    dist a (planarCircumcenter a b c) = dist b (planarCircumcenter a b c) ∧
    dist a (planarCircumcenter a b c) = dist c (planarCircumcenter a b c) := by
  set u := b - a; set v := c - a; set D := (star u * v).im
  set w := planarCircumcenter a b c - a
  have hw : w = Complex.I * (((‖v‖ ^ 2 : ℝ) : ℂ) * u - ((‖u‖ ^ 2 : ℝ) : ℂ) * v) /
      ((2 * D : ℝ) : ℂ) := by dsimp [w, planarCircumcenter, u, v, D]; ring
  have h2D : (2 * D : ℝ) ≠ 0 := mul_ne_zero two_ne_zero hA
  have hre_u : 2 * (star u * w).re = ‖u‖ ^ 2 := by
    rw [hw]
    have hnum : star u * (Complex.I * (((‖v‖ ^ 2 : ℝ) : ℂ) * u - ((‖u‖ ^ 2 : ℝ) : ℂ) * v)) =
        Complex.I * (((‖v‖ ^ 2 : ℝ) : ℂ) * (star u * u) - ((‖u‖ ^ 2 : ℝ) : ℂ) * (star u * v)) := by
      ring
    rw [mul_div_assoc', hnum, show (Complex.I * (((‖v‖ ^ 2 : ℝ) : ℂ) * (star u * u) -
        ((‖u‖ ^ 2 : ℝ) : ℂ) * (star u * v))) / ((2 * D : ℝ) : ℂ) =
      (((2 * D)⁻¹ : ℝ) : ℂ) * (Complex.I * (((‖v‖ ^ 2 : ℝ) : ℂ) * (star u * u) -
        ((‖u‖ ^ 2 : ℝ) : ℂ) * (star u * v))) by push_cast; ring, Complex.re_ofReal_mul]
    have huu : star u * u = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    have him_uu : (((‖v‖ ^ 2 : ℝ) : ℂ) * ((‖u‖ ^ 2 : ℝ) : ℂ)).im = 0 := by
      rw [← Complex.ofReal_mul, Complex.ofReal_im]
    have him_uv : (((‖u‖ ^ 2 : ℝ) : ℂ) * (star u * v)).im = ‖u‖ ^ 2 * D := by
      rw [Complex.im_ofReal_mul]
    rw [huu, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub,
      Complex.sub_im, him_uu, him_uv, zero_sub, neg_neg]
    field_simp [h2D]
  have hre_v : 2 * (star v * w).re = ‖v‖ ^ 2 := by
    rw [hw]
    have hnum : star v * (Complex.I * (((‖v‖ ^ 2 : ℝ) : ℂ) * u - ((‖u‖ ^ 2 : ℝ) : ℂ) * v)) =
        Complex.I * (((‖v‖ ^ 2 : ℝ) : ℂ) * (star v * u) - ((‖u‖ ^ 2 : ℝ) : ℂ) * (star v * v)) := by
      ring
    rw [mul_div_assoc', hnum, show (Complex.I * (((‖v‖ ^ 2 : ℝ) : ℂ) * (star v * u) -
        ((‖u‖ ^ 2 : ℝ) : ℂ) * (star v * v))) / ((2 * D : ℝ) : ℂ) =
      (((2 * D)⁻¹ : ℝ) : ℂ) * (Complex.I * (((‖v‖ ^ 2 : ℝ) : ℂ) * (star v * u) -
        ((‖u‖ ^ 2 : ℝ) : ℂ) * (star v * v))) by push_cast; ring, Complex.re_ofReal_mul]
    have hvv : star v * v = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    have hvu : (star v * u).im = -D := by
      simp only [D, Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
    have him_vv : (((‖u‖ ^ 2 : ℝ) : ℂ) * ((‖v‖ ^ 2 : ℝ) : ℂ)).im = 0 := by
      rw [← Complex.ofReal_mul, Complex.ofReal_im]
    have him_vu : (((‖v‖ ^ 2 : ℝ) : ℂ) * (star v * u)).im = -(‖v‖ ^ 2 * D) := by
      rw [Complex.im_ofReal_mul, hvu]; ring
    rw [hvv, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub,
      Complex.sub_im, him_vv, him_vu, sub_zero, neg_neg]
    field_simp [h2D]
  have hw_dist : ∀ z : ℂ, dist z (planarCircumcenter a b c) = ‖(z - a) - w‖ := fun z ↦ by
    rw [Complex.dist_eq]; congr 1; dsimp [w]; ring
  have hcomm : ∀ x y : ℂ, (star x * y).re = (star y * x).re := fun x y ↦ by
    rw [← Complex.conj_re (star x * y), ← Complex.star_def, star_mul, star_star, mul_comm]
  have hbu : ‖u - w‖ ^ 2 = ‖w‖ ^ 2 := by linarith [complex_norm_sub_sq u w, hcomm w u]
  have hcv : ‖v - w‖ ^ 2 = ‖w‖ ^ 2 := by linarith [complex_norm_sub_sq v w, hcomm w v]
  exact ⟨by rw [hw_dist a, hw_dist b, sub_self, zero_sub, norm_neg]
            exact (sq_eq_sq₀ (norm_nonneg w) (norm_nonneg (u - w))).mp hbu.symm,
         by rw [hw_dist a, hw_dist c, sub_self, zero_sub, norm_neg]
            exact (sq_eq_sq₀ (norm_nonneg w) (norm_nonneg (v - w))).mp hcv.symm⟩

/-- Agreement of `complexToPlane (planarCircumcenter a b c)` with Mathlib's
`Affine.Triangle.circumcenter`. -/
theorem complexToPlane_planarCircumcenter (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {a b c : ℂ} (ha : complexToPlane a = t.points 0) (hb : complexToPlane b = t.points 1)
    (hc : complexToPlane c = t.points 2) :
    complexToPlane (planarCircumcenter a b c) = t.circumcenter := by
  have hA : (star (b - a) * (c - a)).im ≠ 0 := by
    intro him
    have ha0 : a ≠ b := fun h ↦
      (t.independent.injective.ne (by decide : (0 : Fin 3) ≠ 1)) (by rw [← ha, ← hb, h])
    have hbn : (‖b - a‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (sub_ne_zero.mpr ha0.symm))
    have hmul : star (b - a) * (c - a) = ((star (b - a) * (c - a)).re : ℂ) := by
      apply Complex.ext <;> [rfl; exact him]
    set s : ℝ := (star (b - a) * (c - a)).re / ‖b - a‖ ^ 2
    have hca : c - a = (s : ℂ) * (b - a) := by
      have hba : (b - a) * star (b - a) = ((‖b - a‖ ^ 2 : ℝ) : ℂ) :=
        complex_star_mul_eq_norm_sq _
      apply mul_left_cancel₀ (star_ne_zero.mpr (sub_ne_zero.mpr ha0.symm))
      rw [hmul, mul_left_comm, mul_comm (star (b - a)) (b - a), hba]
      dsimp [s]; push_cast; field_simp [hbn]
    have hline : c = AffineMap.lineMap a b s := by
      rw [AffineMap.lineMap_apply_module]; simp only [Complex.real_smul]
      push_cast; linear_combination hca
    have hpt : t.points 2 = (1 - s) • t.points 0 + s • t.points 1 := by
      rw [← ha, ← hb, ← hc, hline, AffineMap.lineMap_apply_module]
      ext i; fin_cases i <;> simp [Complex.real_smul]
    have hcomb := (affineIndependent_iff_linearIndependent_vsub ℝ t.points 0).mp t.independent
    have h0 : (s • (t.points 1 -ᵥ t.points 0) - (t.points 2 -ᵥ t.points 0)) = 0 := by
      rw [vsub_eq_sub, vsub_eq_sub, hpt]; ext i; simp [PiLp.sub_apply]; ring
    have hsum : ∑ i : {x : Fin 3 // x ≠ 0},
        (if i.1 = 1 then s else -1) • (t.points i.1 -ᵥ t.points 0) = 0 := by
      rw [Fintype.sum_eq_add (⟨1, by decide⟩ : {x : Fin 3 // x ≠ 0}) ⟨2, by decide⟩ (by decide)
        (fun x ⟨hx1, hx2⟩ ↦ by
          rcases x with ⟨x, hx0⟩; fin_cases x
          · exact absurd rfl hx0
          · exact absurd rfl hx1
          · exact absurd rfl hx2)]
      simp only [Fin.isValue, ↓reduceIte, show (2 : Fin 3) ≠ 1 by decide, neg_smul, one_smul,
        ← sub_eq_add_neg]
      exact h0
    have hz := Fintype.linearIndependent_iff.mp hcomb
      (fun i ↦ if i.1 = 1 then s else -1) hsum ⟨2, by decide⟩
    simp at hz
  obtain ⟨hd1, hd2⟩ := planarCircumcenter_dist_eq hA
  set p := complexToPlane (planarCircumcenter a b c)
  have hdist_eq : ∀ i : Fin 3, dist (t.points i) p = dist a (planarCircumcenter a b c) := fun i ↦ by
    fin_cases i <;> dsimp
    · rw [← ha, complexToPlane_dist]
    · rw [← hb, complexToPlane_dist, ← hd1]
    · rw [← hc, complexToPlane_dist, ← hd2]
  have hp_span : p ∈ affineSpan ℝ (Set.range t.points) := by
    have htop : affineSpan ℝ (Set.range t.points) = ⊤ :=
      t.independent.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by
        rw [Fintype.card_fin, finrank_euclideanSpace_fin])
    rw [htop]; trivial
  exact t.eq_circumcenter_of_dist_eq hp_span hdist_eq

/-- **Circumcenter of mass** of a quadrilateral `Q : Polygon ℂ 4`. -/
@[nolint defsWithUnderscore] noncomputable def circumcenterOfMass (Q : Polygon ℂ 4) : ℂ :=
  let A₁ := (1 / 2 : ℝ) * (star (Q 1 - Q 0) * (Q 2 - Q 0)).im
  let A₂ := (1 / 2 : ℝ) * (star (Q 2 - Q 0) * (Q 3 - Q 0)).im
  ((A₁ : ℂ) * planarCircumcenter (Q 0) (Q 1) (Q 2) +
    (A₂ : ℂ) * planarCircumcenter (Q 0) (Q 2) (Q 3)) / ((A₁ + A₂ : ℝ) : ℂ)

/-- **Triangulation independence of circumcenter of mass** across `(0-2)` and `(1-3)`. -/
theorem circumcenterOfMass_eq_altDiag (Q : Polygon ℂ 4)
    (hA1 : (star (Q 1 - Q 0) * (Q 2 - Q 0)).im ≠ 0)
    (hA2 : (star (Q 2 - Q 0) * (Q 3 - Q 0)).im ≠ 0)
    (hB1 : (star (Q 2 - Q 1) * (Q 3 - Q 1)).im ≠ 0)
    (hB2 : (star (Q 3 - Q 1) * (Q 0 - Q 1)).im ≠ 0) :
    let B₁ := (1 / 2 : ℝ) * (star (Q 2 - Q 1) * (Q 3 - Q 1)).im
    let B₂ := (1 / 2 : ℝ) * (star (Q 3 - Q 1) * (Q 0 - Q 1)).im
    circumcenterOfMass Q =
      ((B₁ : ℂ) * planarCircumcenter (Q 1) (Q 2) (Q 3) +
        (B₂ : ℂ) * planarCircumcenter (Q 1) (Q 3) (Q 0)) / ((B₁ + B₂ : ℝ) : ℂ) := by
  dsimp only [circumcenterOfMass]
  have harea_eq : (star (Q 1 - Q 0) * (Q 2 - Q 0)).im + (star (Q 2 - Q 0) * (Q 3 - Q 0)).im =
      (star (Q 2 - Q 1) * (Q 3 - Q 1)).im + (star (Q 3 - Q 1) * (Q 0 - Q 1)).im := by
    simp only [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.sub_re, Complex.sub_im]; ring
  have hdenom_eq : ((1 / 2 : ℝ) * (star (Q 1 - Q 0) * (Q 2 - Q 0)).im +
      (1 / 2 : ℝ) * (star (Q 2 - Q 0) * (Q 3 - Q 0)).im : ℝ) =
      ((1 / 2 : ℝ) * (star (Q 2 - Q 1) * (Q 3 - Q 1)).im +
      (1 / 2 : ℝ) * (star (Q 3 - Q 1) * (Q 0 - Q 1)).im : ℝ) := by linarith
  have hterm : ∀ x y z : ℂ, (star (y - x) * (z - x)).im ≠ 0 →
      (((1 / 2 : ℝ) * (star (y - x) * (z - x)).im : ℝ) : ℂ) * planarCircumcenter x y z =
        (((1 / 2 : ℝ) * (star (y - x) * (z - x)).im : ℝ) : ℂ) * x +
          ((1 / 4 : ℝ) : ℂ) * Complex.I *
            (((‖z - x‖ ^ 2 : ℝ) : ℂ) * (y - x) - ((‖y - x‖ ^ 2 : ℝ) : ℂ) * (z - x)) := by
    intro x y z hne
    set D := (star (y - x) * (z - x)).im
    have hD_c : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hne
    change (((1 / 2 : ℝ) * D : ℝ) : ℂ) * planarCircumcenter x y z = _
    dsimp [planarCircumcenter]; rw [mul_add]; congr 1
    change (((1 / 2 : ℝ) * D : ℝ) : ℂ) *
      (Complex.I * ((((‖z - x‖ ^ 2 : ℝ) : ℂ) * (y - x) - ((‖y - x‖ ^ 2 : ℝ) : ℂ) * (z - x))) /
        ((2 * D : ℝ) : ℂ)) = _
    push_cast; field_simp [hD_c]; ring
  have hnum_eq : (((1 / 2 : ℝ) * (star (Q 1 - Q 0) * (Q 2 - Q 0)).im : ℝ) : ℂ) *
        planarCircumcenter (Q 0) (Q 1) (Q 2) +
      (((1 / 2 : ℝ) * (star (Q 2 - Q 0) * (Q 3 - Q 0)).im : ℝ) : ℂ) *
        planarCircumcenter (Q 0) (Q 2) (Q 3) =
      (((1 / 2 : ℝ) * (star (Q 2 - Q 1) * (Q 3 - Q 1)).im : ℝ) : ℂ) *
        planarCircumcenter (Q 1) (Q 2) (Q 3) +
      (((1 / 2 : ℝ) * (star (Q 3 - Q 1) * (Q 0 - Q 1)).im : ℝ) : ℂ) *
        planarCircumcenter (Q 1) (Q 3) (Q 0) := by
    rw [hterm _ _ _ hA1, hterm _ _ _ hA2, hterm _ _ _ hB1, hterm _ _ _ hB2]
    simp only [← complex_star_mul_eq_norm_sq]
    apply Complex.ext <;>
    · simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
  rw [hnum_eq, hdenom_eq]

/-- For a cyclic quadrilateral (`∀ k, dist (Q k) O = R`), `circumcenterOfMass Q = O`. -/
theorem circumcenterOfMass_eq_of_cyclic {Q : Polygon ℂ 4} {O : ℂ} {R : ℝ}
    (hcyc : ∀ k : Fin 4, dist (Q k) O = R)
    (hA1 : (star (Q 1 - Q 0) * (Q 2 - Q 0)).im ≠ 0)
    (hA2 : (star (Q 2 - Q 0) * (Q 3 - Q 0)).im ≠ 0)
    (hsum : (1 / 2 : ℝ) * (star (Q 1 - Q 0) * (Q 2 - Q 0)).im +
      (1 / 2 : ℝ) * (star (Q 2 - Q 0) * (Q 3 - Q 0)).im ≠ 0) :
    circumcenterOfMass Q = O := by
  have hcc : ∀ i j k : Fin 4, (star (Q j - Q i) * (Q k - Q i)).im ≠ 0 →
      planarCircumcenter (Q i) (Q j) (Q k) = O := by
    intro i j k hne
    set C := planarCircumcenter (Q i) (Q j) (Q k)
    obtain ⟨hdij, hdik⟩ := planarCircumcenter_dist_eq hne
    have hre_sub : ∀ p q : Fin 4, dist (Q p) C = dist (Q q) C →
        (star (Q q - Q p) * (C - O)).re = 0 := by
      intro p q hdpq
      have hnorm_p : ‖(Q p - O) - (C - O)‖ ^ 2 = ‖(Q q - O) - (C - O)‖ ^ 2 := by
        rw [show (Q p - O) - (C - O) = Q p - C by ring,
          show (Q q - O) - (C - O) = Q q - C by ring, ← Complex.dist_eq, ← Complex.dist_eq, hdpq]
      have hL := complex_norm_sub_sq (Q p - O) (C - O)
      have hR := complex_norm_sub_sq (Q q - O) (C - O)
      have hpR : ‖Q p - O‖ = R := by rw [← Complex.dist_eq, hcyc p]
      have hqR : ‖Q q - O‖ = R := by rw [← Complex.dist_eq, hcyc q]
      have h1 : (star (C - O) * (Q p - O)).re = (star (Q p - O) * (C - O)).re := by
        rw [← Complex.conj_re (star (C - O) * (Q p - O)), ← Complex.star_def, star_mul,
          star_star, mul_comm]
      have h2 : (star (C - O) * (Q q - O)).re = (star (Q q - O) * (C - O)).re := by
        rw [← Complex.conj_re (star (C - O) * (Q q - O)), ← Complex.star_def, star_mul,
          star_star, mul_comm]
      rw [hpR, h1] at hL; rw [hqR, h2] at hR
      have hre : (star ((Q q - O) - (Q p - O)) * (C - O)).re = 0 := by
        rw [star_sub, sub_mul, Complex.sub_re]; linarith
      simpa [show (Q q - O) - (Q p - O) = Q q - Q p by ring] using hre
    exact sub_eq_zero.mp (eq_zero_of_re_conj_mul_eq_zero hne (hre_sub i j hdij) (hre_sub i k hdik))
  set A₁ := (1 / 2 : ℝ) * (star (Q 1 - Q 0) * (Q 2 - Q 0)).im
  set A₂ := (1 / 2 : ℝ) * (star (Q 2 - Q 0) * (Q 3 - Q 0)).im
  change ((A₁ : ℂ) * planarCircumcenter (Q 0) (Q 1) (Q 2) +
    (A₂ : ℂ) * planarCircumcenter (Q 0) (Q 2) (Q 3)) / ((A₁ + A₂ : ℝ) : ℂ) = O
  rw [hcc 0 1 2 hA1, hcc 0 2 3 hA2]
  have hsum_c : ((A₁ + A₂ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsum
  push_cast at hsum_c ⊢; field_simp [hsum_c]

/-- Non-collinearity counterexample on the non-cyclic `tangentialTrapezoid`: the discrete harmonic
center `z* = 0`, diagonal intersection `P = (1/2) i`, and `circumcenterOfMass` (`re = -2/3`) are
not collinear. -/
theorem not_collinear_circumcenterOfMass_tangentialTrapezoid :
    let P : ℂ := ((1 / 2 : ℝ) : ℂ) * Complex.I
    let zStar : ℂ := 0
    let M : ℂ := circumcenterOfMass tangentialTrapezoid
    P ∈ line[ℝ, tangentialTrapezoid 0, tangentialTrapezoid 2] ∧
    P ∈ line[ℝ, tangentialTrapezoid 1, tangentialTrapezoid 3] ∧
    (∀ f : Fin 4 → ℝ, IsMinOn (fun z ↦ optEnergy tangentialTrapezoid z f)
      (kernel tangentialTrapezoid) zStar) ∧
    M.re = -2 / 3 ∧
    ¬ Collinear ℝ ({M, P, zStar} : Set ℂ) := by
  intro P zStar M
  have hP02 : P ∈ line[ℝ, tangentialTrapezoid 0, tangentialTrapezoid 2] := by
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]; refine ⟨3 / 4, ?_⟩
    rw [AffineMap.lineMap_apply_module, Complex.real_smul, Complex.real_smul,
      tangentialTrapezoid_zero, tangentialTrapezoid_two]
    apply Complex.ext <;> simp [P] <;> norm_num
  have hP13 : P ∈ line[ℝ, tangentialTrapezoid 1, tangentialTrapezoid 3] := by
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]; refine ⟨1 / 4, ?_⟩
    rw [AffineMap.lineMap_apply_module, Complex.real_smul, Complex.real_smul,
      tangentialTrapezoid_one, tangentialTrapezoid_three]
    apply Complex.ext <;> simp [P] <;> norm_num
  have hMre : M.re = -2 / 3 := by
    dsimp [M, circumcenterOfMass]
    have hA1 : (1 / 2 : ℝ) * (starRingEnd ℂ (tangentialTrapezoid 1 - tangentialTrapezoid 0) *
        (tangentialTrapezoid 2 - tangentialTrapezoid 0)).im = 4 / 3 := by
      rw [tangentialTrapezoid_zero, tangentialTrapezoid_one, tangentialTrapezoid_two]
      simp only [Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im,
        Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im]
      norm_num
    have hA2 : (1 / 2 : ℝ) * (starRingEnd ℂ (tangentialTrapezoid 2 - tangentialTrapezoid 0) *
        (tangentialTrapezoid 3 - tangentialTrapezoid 0)).im = 4 := by
      rw [tangentialTrapezoid_zero, tangentialTrapezoid_two, tangentialTrapezoid_three]
      simp only [Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im,
        Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im]
      norm_num
    have hdiv_re : ∀ (z : ℂ) (d : ℝ), d ≠ 0 → (z / (d : ℂ)).re = z.re / d := fun z d hd ↦ by
      rw [div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm, Complex.re_ofReal_mul]; ring
    have hc1 : planarCircumcenter (tangentialTrapezoid 0) (tangentialTrapezoid 1)
        (tangentialTrapezoid 2) = ((1 / 3 : ℝ) : ℂ) := by
      rw [planarCircumcenter]
      have hden : ((2 * (star (tangentialTrapezoid 1 - tangentialTrapezoid 0) *
          (tangentialTrapezoid 2 - tangentialTrapezoid 0)).im : ℝ) : ℂ) = ((16 / 3 : ℝ) : ℂ) := by
        congr 1
        rw [tangentialTrapezoid_zero, tangentialTrapezoid_one, tangentialTrapezoid_two]
        simp [Complex.mul_im]; norm_num
      rw [hden, add_comm, ← eq_sub_iff_add_eq, eq_comm,
        eq_div_iff (Complex.ofReal_ne_zero.mpr (by norm_num))]
      simp only [← Complex.normSq_eq_norm_sq]
      rw [tangentialTrapezoid_zero, tangentialTrapezoid_one, tangentialTrapezoid_two]
      apply Complex.ext <;>
        simp [Complex.normSq_apply, Complex.mul_im, Complex.mul_re,
          Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im] <;>
        norm_num
    have hc2 : planarCircumcenter (tangentialTrapezoid 0) (tangentialTrapezoid 2)
        (tangentialTrapezoid 3) = ((-1 : ℝ) : ℂ) + ((-8 / 9 : ℝ) : ℂ) * Complex.I := by
      rw [planarCircumcenter]
      have hden : ((2 * (star (tangentialTrapezoid 2 - tangentialTrapezoid 0) *
          (tangentialTrapezoid 3 - tangentialTrapezoid 0)).im : ℝ) : ℂ) = ((16 : ℝ) : ℂ) := by
        congr 1
        rw [tangentialTrapezoid_zero, tangentialTrapezoid_two, tangentialTrapezoid_three]
        simp [Complex.mul_im]; norm_num
      rw [hden, add_comm, ← eq_sub_iff_add_eq, eq_comm,
        eq_div_iff (Complex.ofReal_ne_zero.mpr (by norm_num))]
      simp only [← Complex.normSq_eq_norm_sq]
      rw [tangentialTrapezoid_zero, tangentialTrapezoid_two, tangentialTrapezoid_three]
      apply Complex.ext <;>
        simp [Complex.normSq_apply, Complex.mul_im, Complex.mul_re,
          Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im] <;>
        norm_num
    rw [hA1, hA2, hc1, hc2, show ((4 / 3 : ℝ) + 4 : ℝ) = (16 / 3 : ℝ) by norm_num,
      hdiv_re _ _ (by norm_num)]
    simp [Complex.add_re, Complex.mul_re]
    norm_num
  have hnot_col : ¬ Collinear ℝ ({M, P, zStar} : Set ℂ) := by
    intro hcol
    have hmem : M ∈ line[ℝ, zStar, P] :=
      hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) (fun h0 ↦ by
        have := congrArg Complex.im h0; simp [zStar, P] at this)
    obtain ⟨t, ht⟩ := (vadd_left_mem_affineSpan_pair (k := ℝ)).mp (vsub_vadd M zStar ▸ hmem)
    have hre_M := congrArg Complex.re ht
    simp only [vsub_eq_sub, zStar, sub_zero, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, P, Complex.mul_im, Complex.I_re, Complex.I_im,
      mul_zero, zero_mul, add_zero] at hre_M
    linarith
  exact ⟨hP02, hP13, tangentialTrapezoid_min_at_zero, hMre, hnot_col⟩

end Cyclic

end Papers.arxiv_2609_00917
