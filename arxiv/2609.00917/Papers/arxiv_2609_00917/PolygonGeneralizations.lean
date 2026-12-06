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

public import PaperLib.Geometry.Polygon.Convex.Basic
public import Papers.arxiv_2609_00917.DataIndependence
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Hull

/-!
# General `n`-Gons: Triangles (`n = 3`) and Polygons with `n ≥ 5`

Formalization of the general `n`-gon (`n = 3` and `n ≥ 5`) discussion in Section 9 of Marc Alexa's
*"The Discrete Harmonic Center of a Quadrilateral"* (`arXiv:2609.00917`), under standard Lean
axioms:

* **General `n`-gons and triangles (`n = 3`)**: Fan Dirichlet energy `dirichletEnergyN` and
  optimal star-triangulation energy `optEnergyN` agreeing with `dirichletEnergy` and `optEnergy`
  at `n = 4`; affine boundary data constancy (`optEnergyN_affine_const`); and triangle position-
  and-data independence (`optEnergyN_three_const_on_kernel`).
* **Polygons with `n ≥ 5`**: Exact co-rank `n - 3` of affine vertex data in the plane
  (`finrank_ortho_affineEval2D`, `two_le_finrank_ortho_affineEval2D`), together with an explicit
  strictly positively convex pentagon (`pentagonP5`, `pentagon_no_common_minimizer`) admitting
  boundary data vectors with distinct optimal insertion points.

## Main declarations

* `Papers.arxiv_2609_00917.triSignedAreaN`, `Papers.arxiv_2609_00917.kernelN`,
  `Papers.arxiv_2609_00917.dirichletEnergyN`, `Papers.arxiv_2609_00917.optValueN`,
  `Papers.arxiv_2609_00917.optEnergyN`, `Papers.arxiv_2609_00917.convexOn_optEnergyN`,
  `Papers.arxiv_2609_00917.optEnergyN_affine_const`,
  `Papers.arxiv_2609_00917.optEnergyN_three_const_on_kernel`.
* `Papers.arxiv_2609_00917.affineEvalMapN`, `Papers.arxiv_2609_00917.affineSubspaceN`,
  `Papers.arxiv_2609_00917.finrank_ortho_affineEval2D`,
  `Papers.arxiv_2609_00917.two_le_finrank_ortho_affineEval2D`,
  `Papers.arxiv_2609_00917.pentagonP5`,
  `Papers.arxiv_2609_00917.pentagon_no_common_minimizer`.

## Source correspondence

* `rippa_insertion.tex` (Section 9, compiled lines `887–888`): `dirichletEnergyN`, `optEnergyN`,
  `optEnergyN_three_const_on_kernel`, `finrank_ortho_affineEval2D`, `pentagonP5`, and
  `pentagon_no_common_minimizer`.

## Formalization Notes

None.
-/

public section

open Complex EuclideanGeometry Matrix
open scoped ComplexConjugate EuclideanGeometry RealInnerProductSpace

namespace Papers.arxiv_2609_00917

/-! ### General `n`-Gons and Triangles (`n = 3`) -/

/-- Fan triangle signed area `A_k(z) = (1/2) Im(conj(P_k - z) * (P_{k+1} - z))` for an `n`-gon. -/
@[nolint defsWithUnderscore]
noncomputable def triSignedAreaN (n : ℕ) [NeZero n] (P : Polygon ℂ n) (z : ℂ) (k : Fin n) : ℝ :=
  (1 / 2 : ℝ) * (star (P k - z) * (P (k + 1) - z)).im

/-- Definitional unfolding of `triSignedAreaN`. -/
theorem triSignedAreaN_def (n : ℕ) [NeZero n] (P : Polygon ℂ n) (z : ℂ) (k : Fin n) :
    triSignedAreaN n P z k = (1 / 2 : ℝ) * (star (P k - z) * (P (k + 1) - z)).im := by rfl

/-- Kernel `K = {z ∈ ℂ | ∀ k, 0 < A_k(z)}` of an `n`-gon. -/
@[nolint defsWithUnderscore]
def kernelN (n : ℕ) [NeZero n] (P : Polygon ℂ n) : Set ℂ :=
  {z : ℂ | ∀ k : Fin n, 0 < triSignedAreaN n P z k}

/-- Definitional unfolding of `kernelN`. -/
theorem kernelN_def (n : ℕ) [NeZero n] (P : Polygon ℂ n) :
    kernelN n P = {z : ℂ | ∀ k : Fin n, 0 < triSignedAreaN n P z k} := by rfl

/-- Membership criterion for `kernelN`. -/
@[simp]
theorem mem_kernelN_iff {n : ℕ} [NeZero n] {P : Polygon ℂ n} {z : ℂ} :
    z ∈ kernelN n P ↔ ∀ k : Fin n, 0 < triSignedAreaN n P z k := by rfl

/-- Gradient coefficient `c_k = u (P_{k+1} - P_k) - f_k (P_{k+1} - z) + f_{k+1} (P_k - z)` for
an `n`-gon. -/
@[nolint defsWithUnderscore]
noncomputable def gradCoeffN (n : ℕ) [NeZero n] (P : Polygon ℂ n) (z : ℂ) (u : ℝ) (f : Fin n → ℝ)
    (k : Fin n) : ℂ :=
  (u : ℂ) * (P (k + 1) - P k) - (f k : ℂ) * (P (k + 1) - z) + (f (k + 1) : ℂ) * (P k - z)

/-- Definitional unfolding of `gradCoeffN`. -/
theorem gradCoeffN_def (n : ℕ) [NeZero n] (P : Polygon ℂ n) (z : ℂ) (u : ℝ) (f : Fin n → ℝ)
    (k : Fin n) :
    gradCoeffN n P z u f k =
      (u : ℂ) * (P (k + 1) - P k) - (f k : ℂ) * (P (k + 1) - z) +
        (f (k + 1) : ℂ) * (P k - z) := by
  rfl

/-- Fan Dirichlet energy `E_D(z, u; f)` for an `n`-gon. -/
@[nolint defsWithUnderscore]
noncomputable def dirichletEnergyN (n : ℕ) [NeZero n] (P : Polygon ℂ n) (z : ℂ) (u : ℝ)
    (f : Fin n → ℝ) : ℝ :=
  ∑ k : Fin n, ‖gradCoeffN n P z u f k‖ ^ 2 / (4 * triSignedAreaN n P z k)

/-- Definitional unfolding of `dirichletEnergyN`. -/
theorem dirichletEnergyN_def (n : ℕ) [NeZero n] (P : Polygon ℂ n) (z : ℂ) (u : ℝ)
    (f : Fin n → ℝ) :
    dirichletEnergyN n P z u f =
      ∑ k : Fin n, ‖gradCoeffN n P z u f k‖ ^ 2 / (4 * triSignedAreaN n P z k) := by rfl

/-- Cotangent spoke weight `ω_k` for an `n`-gon. -/
@[nolint defsWithUnderscore]
noncomputable def spokeWeightN (n : ℕ) [NeZero n] (P : Polygon ℂ n) (z : ℂ) (k : Fin n) : ℝ :=
  (star (P (k + 1) - P k) * (P (k + 1) - z)).re / (4 * triSignedAreaN n P z k) +
    (star (-(P k - P (k - 1))) * (P (k - 1) - z)).re / (4 * triSignedAreaN n P z (k - 1))

/-- Definitional unfolding of `spokeWeightN`. -/
theorem spokeWeightN_def (n : ℕ) [NeZero n] (P : Polygon ℂ n) (z : ℂ) (k : Fin n) :
    spokeWeightN n P z k =
      (star (P (k + 1) - P k) * (P (k + 1) - z)).re / (4 * triSignedAreaN n P z k) +
        (star (-(P k - P (k - 1))) * (P (k - 1) - z)).re /
          (4 * triSignedAreaN n P z (k - 1)) := by
  rfl

/-- Sum of spoke weights `ℓ(z)` for an `n`-gon. -/
@[nolint defsWithUnderscore]
noncomputable def cotWeightSumN (n : ℕ) [NeZero n] (P : Polygon ℂ n) (z : ℂ) : ℝ :=
  ∑ k : Fin n, spokeWeightN n P z k

/-- Definitional unfolding of `cotWeightSumN`. -/
theorem cotWeightSumN_def (n : ℕ) [NeZero n] (P : Polygon ℂ n) (z : ℂ) :
    cotWeightSumN n P z = ∑ k : Fin n, spokeWeightN n P z k := by rfl

/-- Discrete harmonic center value `u^*(z; f)` for an `n`-gon. -/
@[nolint defsWithUnderscore]
noncomputable def optValueN (n : ℕ) [NeZero n] (P : Polygon ℂ n) (z : ℂ) (f : Fin n → ℝ) : ℝ :=
  (∑ k : Fin n, spokeWeightN n P z k * f k) / cotWeightSumN n P z

/-- Definitional unfolding of `optValueN`. -/
theorem optValueN_def (n : ℕ) [NeZero n] (P : Polygon ℂ n) (z : ℂ) (f : Fin n → ℝ) :
    optValueN n P z f = (∑ k : Fin n, spokeWeightN n P z k * f k) / cotWeightSumN n P z := by rfl

/-- Optimal star-triangulation Dirichlet energy `E^*(z; f) = E_D(z, u^*(z; f); f)` for an
`n`-gon. -/
@[nolint defsWithUnderscore]
noncomputable def optEnergyN (n : ℕ) [NeZero n] (P : Polygon ℂ n) (z : ℂ) (f : Fin n → ℝ) : ℝ :=
  dirichletEnergyN n P z (optValueN n P z f) f

/-- Definitional unfolding of `optEnergyN`. -/
theorem optEnergyN_def (n : ℕ) [NeZero n] (P : Polygon ℂ n) (z : ℂ) (f : Fin n → ℝ) :
    optEnergyN n P z f = dirichletEnergyN n P z (optValueN n P z f) f := by rfl

/-- Agreement of `triSignedAreaN` at `n = 4` with `triSignedArea`. -/
theorem triSignedAreaN_four_eq (Q : Polygon ℂ 4) (z : ℂ) (k : Fin 4) :
    triSignedAreaN 4 Q z k = triSignedArea Q z k := by
  rw [triSignedAreaN, triSignedArea_def, spokeVec_def, spokeVec_def]

/-- Agreement of `kernelN` at `n = 4` with `kernel`. -/
theorem kernelN_four_eq (Q : Polygon ℂ 4) : kernelN 4 Q = kernel Q := by
  ext z; simp only [mem_kernelN_iff, mem_kernel_iff, triSignedAreaN_four_eq]

/-- Agreement of `dirichletEnergyN` at `n = 4` with `dirichletEnergy`. -/
theorem dirichletEnergyN_four_eq (Q : Polygon ℂ 4) (z : ℂ) (u : ℝ) (f : Fin 4 → ℝ) :
    dirichletEnergyN 4 Q z u f = dirichletEnergy Q z u f := by
  rw [dirichletEnergyN, dirichletEnergy_def]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [triSignedAreaN_four_eq, gradCoeffN, gradCoeff_def, edgeVec_def, spokeVec_def,
      spokeVec_def]

/-- Agreement of `spokeWeightN` at `n = 4` with `spokeWeight`. -/
theorem spokeWeightN_four_eq (Q : Polygon ℂ 4) (z : ℂ) (k : Fin 4) :
    spokeWeightN 4 Q z k = spokeWeight Q z k := by
  rw [spokeWeightN, spokeWeight_def, triSignedAreaN_four_eq, triSignedAreaN_four_eq, edgeVec_def,
    edgeVec_def, spokeVec_def, spokeVec_def, sub_add_cancel]

/-- Agreement of `optValueN` at `n = 4` with `optValue`. -/
theorem optValueN_four_eq (Q : Polygon ℂ 4) (z : ℂ) (f : Fin 4 → ℝ) :
    optValueN 4 Q z f = optValue Q z f := by
  simp only [optValueN, optValue_def, cotWeightSumN, cotWeightSum_def, spokeWeightN_four_eq]

/-- Agreement of `optEnergyN` at `n = 4` with `optEnergy`. -/
theorem optEnergyN_four_eq (Q : Polygon ℂ 4) (z : ℂ) (f : Fin 4 → ℝ) :
    optEnergyN 4 Q z f = optEnergy Q z f := by
  rw [optEnergyN, optEnergy_def, optValueN_four_eq, dirichletEnergyN_four_eq]

private lemma cotWeightSumN_eq_sum (n : ℕ) [NeZero n] (P : Polygon ℂ n) (z : ℂ) :
    cotWeightSumN n P z = ∑ k : Fin n, ‖P (k + 1) - P k‖ ^ 2 / (4 * triSignedAreaN n P z k) := by
  have hshift : ∑ k : Fin n,
      (star (-(P k - P (k - 1))) * (P (k - 1) - z)).re / (4 * triSignedAreaN n P z (k - 1)) =
      ∑ k : Fin n,
        (star (-(P (k + 1) - P k)) * (P k - z)).re / (4 * triSignedAreaN n P z k) :=
    Fintype.sum_equiv (Equiv.subRight (1 : Fin n)) _ _ fun _ ↦ by
      simp only [Equiv.subRight_apply, sub_add_cancel]
  rw [cotWeightSumN]
  simp_rw [spokeWeightN, Finset.sum_add_distrib, hshift, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← add_div, ← Complex.add_re, show star (P (k + 1) - P k) * (P (k + 1) - z) +
      star (-(P (k + 1) - P k)) * (P k - z) = star (P (k + 1) - P k) * (P (k + 1) - P k) by
    rw [star_neg, neg_mul, ← sub_eq_add_neg, ← mul_sub]; congr 1; ring,
    Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private lemma dirichletEnergyN_eq_quad_u (n : ℕ) [NeZero n] (P : Polygon ℂ n) (z : ℂ)
    (u : ℝ) (f : Fin n → ℝ) :
    dirichletEnergyN n P z u f =
      cotWeightSumN n P z * u ^ 2 - 2 * u * (∑ k : Fin n, spokeWeightN n P z k * f k) +
        dirichletEnergyN n P z 0 f := by
  have hshift_f : ∑ k : Fin n,
      ((star (-(P k - P (k - 1))) * (P (k - 1) - z)).re /
        (4 * triSignedAreaN n P z (k - 1))) * f k =
      ∑ k : Fin n,
        ((star (-(P (k + 1) - P k)) * (P k - z)).re /
          (4 * triSignedAreaN n P z k)) * f (k + 1) :=
    Fintype.sum_equiv (Equiv.subRight (1 : Fin n)) _ _ fun _ ↦ by
      simp only [Equiv.subRight_apply, sub_add_cancel]
  have hlin_sum : ∑ k : Fin n, spokeWeightN n P z k * f k =
      ∑ k : Fin n, ((star (P (k + 1) - P k) * (P (k + 1) - z)).re * f k -
        (star (P (k + 1) - P k) * (P k - z)).re * f (k + 1)) / (4 * triSignedAreaN n P z k) := by
    simp_rw [spokeWeightN, add_mul, Finset.sum_add_distrib, hshift_f, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, star_neg, neg_mul, Complex.neg_re]
    ring
  rw [cotWeightSumN_eq_sum, hlin_sum, dirichletEnergyN, dirichletEnergyN, Finset.sum_mul,
    Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsq : ‖gradCoeffN n P z u f k‖ ^ 2 = u ^ 2 * ‖P (k + 1) - P k‖ ^ 2 -
      2 * u * ((star (P (k + 1) - P k) * (P (k + 1) - z)).re * f k -
        (star (P (k + 1) - P k) * (P k - z)).re * f (k + 1)) + ‖gradCoeffN n P z 0 f k‖ ^ 2 := by
    simp only [gradCoeffN, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.star_def,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, add_zero]
    ring
  rw [hsq]; ring

/-- Positivity of the spoke weight sum `cotWeightSumN n P z` for `z ∈ kernelN n P`. -/
theorem cotWeightSumN_pos_of_mem_kernel (n : ℕ) [NeZero n] {P : Polygon ℂ n} {z : ℂ}
    (hz : z ∈ kernelN n P) : 0 < cotWeightSumN n P z := by
  rw [cotWeightSumN_eq_sum]
  refine Finset.sum_pos (fun k _ ↦ ?_) Finset.univ_nonempty
  have he : P (k + 1) - P k ≠ 0 := fun h ↦ by
    have hk := hz k
    have hsp : P (k + 1) - z = P k - z := by rw [← sub_eq_zero]; linear_combination h
    simp only [triSignedAreaN, hsp, Complex.star_def, Complex.mul_im, Complex.conj_re,
      Complex.conj_im] at hk
    linarith
  exact div_pos (pow_pos (norm_pos_iff.mpr he) 2) (mul_pos (by norm_num) (hz k))

/-- Exact quadratic completion of `dirichletEnergyN` around `optValueN` on `kernelN n P`. -/
theorem dirichletEnergyN_eq_optEnergyN_add (n : ℕ) [NeZero n] {P : Polygon ℂ n} {z : ℂ}
    (hz : z ∈ kernelN n P) (u : ℝ) (f : Fin n → ℝ) :
    dirichletEnergyN n P z u f =
      optEnergyN n P z f + cotWeightSumN n P z * (u - optValueN n P z f) ^ 2 := by
  have hpos := cotWeightSumN_pos_of_mem_kernel n hz
  rw [optEnergyN, dirichletEnergyN_eq_quad_u n P z u f,
    dirichletEnergyN_eq_quad_u n P z (optValueN n P z f) f]
  have hu : cotWeightSumN n P z * optValueN n P z f = ∑ k : Fin n, spokeWeightN n P z k * f k :=
    mul_div_cancel₀ _ hpos.ne'
  linear_combination 2 * (u - optValueN n P z f) * hu

/-- Lower bound `optEnergyN n P z f ≤ dirichletEnergyN n P z u f` for `z ∈ kernelN n P`. -/
theorem dirichletEnergyN_ge_optEnergyN (n : ℕ) [NeZero n] {P : Polygon ℂ n} {z : ℂ}
    (hz : z ∈ kernelN n P) (u : ℝ) (f : Fin n → ℝ) :
    optEnergyN n P z f ≤ dirichletEnergyN n P z u f := by
  rw [dirichletEnergyN_eq_optEnergyN_add n hz u f]
  nlinarith [cotWeightSumN_pos_of_mem_kernel n hz, sq_nonneg (u - optValueN n P z f)]

/-- Real-affinity of `z ↦ triSignedAreaN n P z k`. -/
theorem triSignedAreaN_affine (n : ℕ) [NeZero n] (P : Polygon ℂ n) {s t : ℝ} (hst : s + t = 1)
    (z₁ z₂ : ℂ) (k : Fin n) :
    triSignedAreaN n P (s • z₁ + t • z₂) k =
      s * triSignedAreaN n P z₁ k + t * triSignedAreaN n P z₂ k := by
  have ht : t = 1 - s := by linarith
  subst ht
  simp only [triSignedAreaN, Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.real_smul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.one_re, Complex.one_im, zero_mul, sub_zero, add_zero]
  ring

/-- Openness of `kernelN n P` in `ℂ`. -/
theorem isOpen_kernelN (n : ℕ) [NeZero n] (P : Polygon ℂ n) : IsOpen (kernelN n P) := by
  have hset : kernelN n P = ⋂ k : Fin n, {z : ℂ | 0 < triSignedAreaN n P z k} := by
    ext z; simp [kernelN]
  rw [hset]
  refine isOpen_iInter_of_finite fun k ↦ isOpen_lt continuous_const ?_
  have hfun : (fun z ↦ triSignedAreaN n P z k) = fun z ↦ (1 / 2 : ℝ) *
      ((P k - z).re * (P (k + 1) - z).im - (P k - z).im * (P (k + 1) - z).re) := by
    ext z
    simp only [triSignedAreaN, Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  rw [hfun]; fun_prop

/-- Convexity of `kernelN n P` for any `n`-gon. -/
theorem convex_kernelN (n : ℕ) [NeZero n] (P : Polygon ℂ n) : Convex ℝ (kernelN n P) := by
  intro z₁ hz₁ z₂ hz₂ s t hs ht hst k
  rw [triSignedAreaN_affine n P hst z₁ z₂ k]
  rcases hs.eq_or_lt with rfl | hs'
  · simpa [show t = 1 by linarith] using hz₂ k
  · exact add_pos_of_pos_of_nonneg (mul_pos hs' (hz₁ k)) (mul_nonneg ht (hz₂ k).le)

private lemma complex_normSq_div_convex_le (z w : ℂ) {a b s t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    ‖s • z + t • w‖ ^ 2 / (s * a + t * b) ≤ s * (‖z‖ ^ 2 / a) + t * (‖w‖ ^ 2 / b) := by
  have hden : 0 < s * a + t * b := by rcases lt_or_ge s (1 / 2) with h | h <;> nlinarith
  have hid : (s * (‖z‖ ^ 2 / a) + t * (‖w‖ ^ 2 / b)) -
      ‖s • z + t • w‖ ^ 2 / (s * a + t * b) =
      s * t * ‖b • z - a • w‖ ^ 2 / (a * b * (s * a + t * b)) := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.real_smul,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    field_simp [ha.ne', hb.ne', hden.ne']
    rw [show t = 1 - s by linarith]; ring
  have hnn : 0 ≤ s * t * ‖b • z - a • w‖ ^ 2 / (a * b * (s * a + t * b)) := by positivity
  linarith

/-- Convexity of `z ↦ optEnergyN n P z f` on `kernelN n P` for every `n`-gon and boundary
datum `f`. -/
theorem convexOn_optEnergyN (n : ℕ) [NeZero n] (P : Polygon ℂ n) (f : Fin n → ℝ) :
    ConvexOn ℝ (kernelN n P) (fun z ↦ optEnergyN n P z f) := by
  refine ⟨convex_kernelN n P, fun z₁ hz₁ z₂ hz₂ s t hs ht hst ↦ ?_⟩
  have hz := convex_kernelN n P hz₁ hz₂ hs ht hst
  set u₁ := optValueN n P z₁ f; set u₂ := optValueN n P z₂ f
  simp only [smul_eq_mul]
  refine (dirichletEnergyN_ge_optEnergyN n hz (s * u₁ + t * u₂) f).trans ?_
  rw [dirichletEnergyN, optEnergyN, optEnergyN, dirichletEnergyN, dirichletEnergyN,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hgc : gradCoeffN n P (s • z₁ + t • z₂) (s * u₁ + t * u₂) f k =
      s • gradCoeffN n P z₁ u₁ f k + t • gradCoeffN n P z₂ u₂ f k := by
    rw [show t = 1 - s by linarith]
    simp only [gradCoeffN, Complex.real_smul, Complex.ofReal_add, Complex.ofReal_sub,
      Complex.ofReal_one, Complex.ofReal_mul]; ring
  rw [hgc, triSignedAreaN_affine n P hst z₁ z₂ k,
    show 4 * (s * triSignedAreaN n P z₁ k + t * triSignedAreaN n P z₂ k) =
      s * (4 * triSignedAreaN n P z₁ k) + t * (4 * triSignedAreaN n P z₂ k) by ring]
  exact complex_normSq_div_convex_le _ _ (mul_pos (by norm_num) (hz₁ k))
    (mul_pos (by norm_num) (hz₂ k)) hs ht hst

/-- On any `n`-gon (`n ≥ 1`), for real affine boundary data `L ∘ P`, the optimal energy
`optEnergyN n P z (L ∘ P)` is independent of `z ∈ kernelN n P`. -/
theorem optEnergyN_affine_const (n : ℕ) [NeZero n] (P : Polygon ℂ n) (L : ℂ →ᵃ[ℝ] ℝ)
    {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ kernelN n P) (hz₂ : z₂ ∈ kernelN n P) :
    optEnergyN n P z₁ (fun k ↦ L (P k)) = optEnergyN n P z₂ (fun k ↦ L (P k)) := by
  set a : ℝ := L.linear 1; set b : ℝ := L.linear Complex.I
  set fL : Fin n → ℝ := fun k ↦ L (P k)
  have hab : ∀ z w : ℂ, L w - L z = (w - z).re * a + (w - z).im * b := fun z w ↦ by
    have hmap : L w - L z = L.linear (w - z) := by
      simpa only [vsub_eq_sub] using (L.linear_apply_vsub w z).symm
    have hdec : w - z = (w - z).re • (1 : ℂ) + (w - z).im • Complex.I := by
      apply Complex.ext <;> simp [Complex.real_smul]
    rw [hmap]; conv_lhs => rw [hdec]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hsum_re : ∑ k : Fin n, (P (k + 1) - P k).re = 0 := by
    simp_rw [Complex.sub_re, Finset.sum_sub_distrib]
    linarith [Fintype.sum_equiv (Equiv.addRight (1 : Fin n))
      (fun k ↦ (P (k + 1)).re) (fun k ↦ (P k).re) fun _ ↦ rfl]
  have hsum_im : ∑ k : Fin n, (P (k + 1) - P k).im = 0 := by
    simp_rw [Complex.sub_im, Finset.sum_sub_distrib]
    linarith [Fintype.sum_equiv (Equiv.addRight (1 : Fin n))
      (fun k ↦ (P (k + 1)).im) (fun k ↦ (P k).im) fun _ ↦ rfl]
  have hval : ∀ z ∈ kernelN n P, optEnergyN n P z fL =
      (∑ k : Fin n, triSignedAreaN n P z k) * (a ^ 2 + b ^ 2) := fun z hz ↦ by
    have hu_eq : ∀ u : ℝ, dirichletEnergyN n P z u fL =
        (u - L z) ^ 2 * cotWeightSumN n P z +
          (∑ k : Fin n, triSignedAreaN n P z k) * (a ^ 2 + b ^ 2) := fun u ↦ by
      have hterm : ∀ k : Fin n, ‖gradCoeffN n P z u fL k‖ ^ 2 / (4 * triSignedAreaN n P z k) =
          (u - L z) ^ 2 * (‖P (k + 1) - P k‖ ^ 2 / (4 * triSignedAreaN n P z k)) +
            (u - L z) * (b * (P (k + 1) - P k).re - a * (P (k + 1) - P k).im) +
            triSignedAreaN n P z k * (a ^ 2 + b ^ 2) := fun k ↦ by
        have hAk : triSignedAreaN n P z k ≠ 0 := (hz k).ne'
        have hfk : fL k = L z + (P k - z).re * a + (P k - z).im * b := by linarith [hab z (P k)]
        have hfk1 : fL (k + 1) = L z + (P (k + 1) - z).re * a + (P (k + 1) - z).im * b := by
          linarith [hab z (P (k + 1))]
        rw [gradCoeffN, hfk, hfk1, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
        field_simp [hAk]
        simp only [triSignedAreaN, Complex.normSq_apply, Complex.star_def, Complex.add_re,
          Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
          Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
        ring
      rw [dirichletEnergyN, cotWeightSumN_eq_sum]
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
        Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_re, hsum_im]
      ring
    have hge : (∑ k : Fin n, triSignedAreaN n P z k) * (a ^ 2 + b ^ 2) ≤ optEnergyN n P z fL := by
      rw [optEnergyN, hu_eq]
      nlinarith [cotWeightSumN_pos_of_mem_kernel n hz, sq_nonneg (optValueN n P z fL - L z)]
    have hle : optEnergyN n P z fL ≤ (∑ k : Fin n, triSignedAreaN n P z k) * (a ^ 2 + b ^ 2) := by
      have h := dirichletEnergyN_ge_optEnergyN n hz (L z) fL
      rw [hu_eq (L z), sub_self] at h; linarith
    exact le_antisymm hle hge
  have ha_const : ∀ z : ℂ, ∑ k : Fin n, triSignedAreaN n P z k =
      (1 / 2 : ℝ) * ∑ k : Fin n, (star (P k) * P (k + 1)).im := fun z ↦ by
    have hid : ∀ k : Fin n, triSignedAreaN n P z k = (1 / 2 : ℝ) * ((star (P k) * P (k + 1)).im +
        (z.re * (P k).im - z.im * (P k).re) - (z.re * (P (k + 1)).im - z.im * (P (k + 1)).re)) :=
      fun k ↦ by
        simp only [triSignedAreaN, Complex.star_def, Complex.mul_im, Complex.conj_re,
          Complex.conj_im, Complex.sub_re, Complex.sub_im]; ring
    simp_rw [hid]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have htel := Fintype.sum_equiv (Equiv.addRight (1 : Fin n))
      (fun k ↦ z.re * (P (k + 1)).im - z.im * (P (k + 1)).re)
      (fun k ↦ z.re * (P k).im - z.im * (P k).re) fun _ ↦ rfl
    rw [htel, add_sub_cancel_right]
  rw [hval z₁ hz₁, hval z₂ hz₂, ha_const z₁, ha_const z₂]

/-- For triangles (`n = 3`), every boundary datum `f : Fin 3 → ℝ` is affine when the vertices are
affinely independent, so `optEnergyN 3 T z f` is constant on `kernelN 3 T`. -/
theorem optEnergyN_three_const_on_kernel {T : Polygon ℂ 3}
    (hT : AffineIndependent ℝ (complexToPlane ∘ T)) {z₁ z₂ : ℂ}
    (hz₁ : z₁ ∈ kernelN 3 T) (hz₂ : z₂ ∈ kernelN 3 T) (f : Fin 3 → ℝ) :
    optEnergyN 3 T z₁ f = optEnergyN 3 T z₂ f := by
  have hspan : affineSpan ℝ (Set.range (complexToPlane ∘ T)) = ⊤ :=
    hT.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
      (by rw [Fintype.card_fin, finrank_euclideanSpace_fin])
  let b : AffineBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 2)) := ⟨complexToPlane ∘ T, hT, hspan⟩
  let L : ℂ →ᵃ[ℝ] ℝ := (f 0 • b.coord 0 + f 1 • b.coord 1 + f 2 • b.coord 2).comp complexToPlane
  have hf_fun : f = fun k ↦ L (T k) := funext fun k ↦ by
    change f k = (f 0 • b.coord 0 + f 1 • b.coord 1 + f 2 • b.coord 2) (b k)
    fin_cases k <;> simp [b.coord_apply]
  rw [hf_fun]
  exact optEnergyN_affine_const 3 T L hz₁ hz₂

/-! ### Polygons with `n ≥ 5`: Co-Rank `n - 3` and Pentagon Counterexample -/

/-- Linear evaluation map sending `L : ℂ →ᵃ[ℝ] ℝ` to `(L (P 0), ..., L (P (n - 1)))` in
`EuclideanSpace ℝ (Fin n)`. -/
@[nolint defsWithUnderscore]
noncomputable def affineEvalMapN (n : ℕ) (P : Polygon ℂ n) :
    (ℂ →ᵃ[ℝ] ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun L := WithLp.toLp 2 (fun i ↦ L (P i))
  map_add' _ _ := by ext i; rfl
  map_smul' _ _ := by ext i; rfl

/-- Evaluation formula for `affineEvalMapN`. -/
@[simp]
theorem affineEvalMapN_apply (n : ℕ) (P : Polygon ℂ n) (L : ℂ →ᵃ[ℝ] ℝ) (i : Fin n) :
    affineEvalMapN n P L i = L (P i) := by rfl

/-- Subspace of corner evaluations of real affine functions `L : ℂ →ᵃ[ℝ] ℝ` on an `n`-gon `P`,
viewed in `EuclideanSpace ℝ (Fin n)`. -/
@[nolint defsWithUnderscore]
noncomputable def affineSubspaceN (n : ℕ) (P : Polygon ℂ n) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  LinearMap.range (affineEvalMapN n P)

/-- Definitional unfolding of `affineSubspaceN`. -/
theorem affineSubspaceN_def (n : ℕ) (P : Polygon ℂ n) :
    affineSubspaceN n P = LinearMap.range (affineEvalMapN n P) := by rfl

/-- Membership criterion for `affineSubspaceN`. -/
@[simp]
theorem mem_affineSubspaceN_iff {n : ℕ} {P : Polygon ℂ n} {v : EuclideanSpace ℝ (Fin n)} :
    v ∈ affineSubspaceN n P ↔ ∃ L : ℂ →ᵃ[ℝ] ℝ, ∀ i : Fin n, v i = L (P i) := by
  rw [affineSubspaceN_def, LinearMap.mem_range]
  exact ⟨fun ⟨L, hL⟩ ↦ ⟨L, fun i ↦ by rw [← hL, affineEvalMapN_apply]⟩,
    fun ⟨L, hL⟩ ↦ ⟨L, by ext i; rw [affineEvalMapN_apply, hL i]⟩⟩

private def mkComplexAffine (a b c : ℝ) : ℂ →ᵃ[ℝ] ℝ where
  toFun z := a * z.re + b * z.im + c
  linear :=
    { toFun := fun z ↦ a * z.re + b * z.im
      map_add' := fun z w ↦ by simp only [Complex.add_re, Complex.add_im]; ring
      map_smul' := fun r z ↦ by
        simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, RingHom.id_apply, smul_eq_mul]; ring }
  map_vadd' p v := by
    simp only [vadd_eq_add, LinearMap.coe_mk, AddHom.coe_mk, Complex.add_re, Complex.add_im]; ring

private noncomputable def complexAffineEquiv : (ℂ →ᵃ[ℝ] ℝ) ≃ₗ[ℝ] (ℝ × ℝ × ℝ) where
  toFun L := (L.linear 1, L.linear Complex.I, L 0)
  invFun t := mkComplexAffine t.1 t.2.1 t.2.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv L := by
    ext z
    change L.linear 1 * z.re + L.linear Complex.I * z.im + L 0 = L z
    have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := by
      apply Complex.ext <;> simp [Complex.real_smul]
    have hmap : L z - L 0 = L.linear z := by
      simpa only [vsub_eq_sub, sub_zero] using (L.linear_apply_vsub z 0).symm
    have hlin : L.linear z = z.re * L.linear 1 + z.im * L.linear Complex.I := by
      conv_lhs => rw [hz]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    linarith
  right_inv t := by
    rcases t with ⟨a, b, c⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [mkComplexAffine]

private lemma injective_affineEvalMapN {n : ℕ} {P : Polygon ℂ n}
    (hspan : affineSpan ℝ (Set.range (complexToPlane ∘ P)) = ⊤) :
    Function.Injective (affineEvalMapN n P) := by
  rw [injective_iff_map_eq_zero]
  intro L hL
  have hzero : ∀ i : Fin n, L (P i) = 0 := fun i ↦ by
    simpa [affineEvalMapN_apply] using congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) hL
  let φ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ L.linear 1 * v 0 + L.linear Complex.I * v 1
      map_add' := fun u v ↦ by simp only [PiLp.add_apply]; ring
      map_smul' := fun r v ↦ by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have hφ_plane : ∀ z : ℂ, φ (complexToPlane z) = L.linear z := fun z ↦ by
    have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := by
      apply Complex.ext <;> simp [Complex.real_smul]
    change L.linear 1 * complexToPlane z 0 + L.linear Complex.I * complexToPlane z 1 = L.linear z
    rw [complexToPlane_apply z 0, complexToPlane_apply z 1]
    simp only [Fin.isValue, ite_true, one_ne_zero, ite_false]
    conv_rhs => rw [hz]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
  have hvspan := AffineSubspace.vectorSpan_eq_top_of_affineSpan_eq_top ℝ _ _ hspan
  have hφ_zero : ∀ v : EuclideanSpace ℝ (Fin 2), φ v = 0 := by
    have hle : (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) ≤ LinearMap.ker φ := by
      rw [← hvspan, vectorSpan_def, Submodule.span_le]
      rintro v ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
      simp only [Function.comp_apply, vsub_eq_sub, SetLike.mem_coe, LinearMap.mem_ker, map_sub,
        hφ_plane]
      have hij : L (P i) - L (P j) = L.linear (P i - P j) := by
        simpa only [vsub_eq_sub] using (L.linear_apply_vsub (P i) (P j)).symm
      rw [← map_sub, ← hij, hzero i, hzero j, sub_self]
    exact fun v ↦ hle trivial
  have h1 : L.linear 1 = 0 := by simpa [φ] using hφ_zero (WithLp.toLp 2 ![1, 0])
  have hI : L.linear Complex.I = 0 := by simpa [φ] using hφ_zero (WithLp.toLp 2 ![0, 1])
  obtain ⟨_, ⟨i₀, rfl⟩⟩ := AffineSubspace.nonempty_of_affineSpan_eq_top ℝ _ _ hspan
  have h0 : L 0 = 0 := by
    have hi₀ : L (P i₀) - L 0 = L.linear (P i₀) := by
      simpa only [vsub_eq_sub, sub_zero] using (L.linear_apply_vsub (P i₀) 0).symm
    have hlin0 : L.linear (P i₀) = 0 := by rw [← hφ_plane, hφ_zero]
    linarith [hzero i₀]
  exact complexAffineEquiv.injective (by simp [complexAffineEquiv, h1, hI, h0])

/-- For an `n`-gon whose vertices affinely span the plane (forcing `3 ≤ n`), the subspace
`affineSubspaceN` of affine vertex values has dimension `3` and its orthogonal complement has
dimension `n - 3`. -/
theorem finrank_ortho_affineEval2D {n : ℕ} {P : Polygon ℂ n}
    (hspan : affineSpan ℝ (Set.range (complexToPlane ∘ P)) = ⊤) :
    Module.finrank ℝ (affineSubspaceN n P) = 3 ∧
      Module.finrank ℝ (affineSubspaceN n P)ᗮ = n - 3 := by
  have hdim : Module.finrank ℝ (affineSubspaceN n P) = 3 := by
    rw [affineSubspaceN_def, LinearMap.finrank_range_of_inj (injective_affineEvalMapN hspan),
      complexAffineEquiv.finrank_eq, Module.finrank_prod, Module.finrank_prod,
      Module.finrank_self]
  have hortho := Submodule.finrank_add_finrank_orthogonal (affineSubspaceN n P)
  rw [hdim, finrank_euclideanSpace_fin] at hortho
  exact ⟨hdim, by omega⟩

/-- When `5 ≤ n` and the vertices of `P` affinely span the plane, the orthogonal complement of
affine vertex data has dimension at least `2`. -/
theorem two_le_finrank_ortho_affineEval2D {n : ℕ} (hn : 5 ≤ n) {P : Polygon ℂ n}
    (hspan : affineSpan ℝ (Set.range (complexToPlane ∘ P)) = ⊤) :
    2 ≤ Module.finrank ℝ (affineSubspaceN n P)ᗮ := by
  have h := (finrank_ortho_affineEval2D hspan).2; omega

/-- Explicit strictly positively convex pentagon with Gaussian-integer vertices
`2, 1 + i, -1 + i, -1 - i, 1 - i`. -/
@[nolint defsWithUnderscore]
def pentagonP5 : Polygon ℂ 5 :=
  ⟨![2, 1 + Complex.I, -1 + Complex.I, -1 - Complex.I, 1 - Complex.I]⟩

/-- Vertex formula for `pentagonP5`. -/
@[simp]
theorem pentagonP5_apply (k : Fin 5) :
    pentagonP5 k = ![2, 1 + Complex.I, -1 + Complex.I, -1 - Complex.I, 1 - Complex.I] k := by
  rfl

/-- Strict positive convexity of `pentagonP5` in the oriented Euclidean plane. -/
theorem isStrictlyPosConvex_pentagonP5 :
    (pentagonP5.map complexToPlane).IsStrictlyPosConvex stdPlaneOrientation := by
  have hrot : ∀ m : Fin 5, finRotate 5 m = m + 1 := fun m ↦ by fin_cases m <;> rfl
  rw [Polygon.isStrictlyPosConvex_iff]
  refine ⟨by decide, fun i k hki hkr ↦ ?_⟩
  rw [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def, Polygon.map_apply,
    Polygon.map_apply, Polygon.map_apply, stdPlaneOrientation_areaForm_apply, hrot i]
  fin_cases i <;> fin_cases k
  all_goals
    dsimp only at hki hkr ⊢
    try (exfalso; revert hki hkr; decide)
  all_goals simp [pentagonP5]
  all_goals norm_num

/-- The vertices of `pentagonP5` affinely span the plane. -/
theorem affineSpan_pentagonP5 :
    affineSpan ℝ (Set.range (complexToPlane ∘ pentagonP5)) = ⊤ := by
  rw [AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ _ _
    (Set.range_nonempty _), eq_top_iff]
  intro v _
  have h10 := vsub_mem_vectorSpan ℝ (s := Set.range (complexToPlane ∘ pentagonP5))
    (Set.mem_range_self 1) (Set.mem_range_self 0)
  have h40 := vsub_mem_vectorSpan ℝ (s := Set.range (complexToPlane ∘ pentagonP5))
    (Set.mem_range_self 4) (Set.mem_range_self 0)
  have hv : v = ((-v 0 + v 1) / 2) • (complexToPlane (pentagonP5 1) -ᵥ
      complexToPlane (pentagonP5 0)) + ((-v 0 - v 1) / 2) •
      (complexToPlane (pentagonP5 4) -ᵥ complexToPlane (pentagonP5 0)) := by
    ext j; fin_cases j <;> simp [pentagonP5] <;> ring
  rw [hv]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ h10) (Submodule.smul_mem _ _ h40)

private lemma triSignedAreaN_pentagonP5_vals (t : ℝ) :
    triSignedAreaN 5 pentagonP5 (t : ℂ) 0 = (2 - t) / 2 ∧
    triSignedAreaN 5 pentagonP5 (t : ℂ) 1 = 1 ∧
    triSignedAreaN 5 pentagonP5 (t : ℂ) 2 = 1 + t ∧
    triSignedAreaN 5 pentagonP5 (t : ℂ) 3 = 1 ∧
    triSignedAreaN 5 pentagonP5 (t : ℂ) 4 = (2 - t) / 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (simp [triSignedAreaN, Complex.mul_im]; ring)

/-- A real point `(t : ℂ)` lies in `kernelN 5 pentagonP5` iff `-1 < t ∧ t < 2`. -/
theorem ofReal_mem_kernelN_pentagonP5_iff (t : ℝ) :
    (t : ℂ) ∈ kernelN 5 pentagonP5 ↔ -1 < t ∧ t < 2 := by
  obtain ⟨ha0, ha1, ha2, ha3, ha4⟩ := triSignedAreaN_pentagonP5_vals t
  rw [mem_kernelN_iff]
  refine ⟨fun ht ↦ ⟨by have := ht 2; linarith, by have := ht 0; linarith⟩, fun ⟨ht1, ht2⟩ k ↦ ?_⟩
  fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ha0, ha1, ha2, ha3, ha4] <;> linarith

/-- The origin `0` lies in `kernelN 5 pentagonP5`. -/
theorem zero_mem_kernelN_pentagonP5 : (0 : ℂ) ∈ kernelN 5 pentagonP5 := by
  simpa using (ofReal_mem_kernelN_pentagonP5_iff 0).mpr ⟨by norm_num, by norm_num⟩

/-- Nonemptiness of `kernelN 5 pentagonP5`. -/
theorem kernelN_pentagonP5_nonempty : (kernelN 5 pentagonP5).Nonempty :=
  ⟨0, zero_mem_kernelN_pentagonP5⟩

/-- First boundary data vector `(1, 0, 0, 0, 0)` on `pentagonP5` (conjugation-even). -/
@[nolint defsWithUnderscore]
def pentagonData₁ : Fin 5 → ℝ := ![1, 0, 0, 0, 0]

/-- Second boundary data vector `(0, 1, 0, 0, -1)` on `pentagonP5` (conjugation-odd). -/
@[nolint defsWithUnderscore]
def pentagonData₂ : Fin 5 → ℝ := ![0, 1, 0, 0, -1]

private lemma star_pentagonP5 (k : Fin 5) : star (pentagonP5 k) = pentagonP5 (-k) := by
  fin_cases k <;> simp [pentagonP5] <;> ring

private lemma triSignedAreaN_pentagonP5_star (z : ℂ) (k : Fin 5) :
    triSignedAreaN 5 pentagonP5 (star z) k = triSignedAreaN 5 pentagonP5 z (-(k + 1)) := by
  have hk0 : pentagonP5 k = star (pentagonP5 (-k)) := by rw [star_pentagonP5, neg_neg]
  have hk1 : pentagonP5 (k + 1) = star (pentagonP5 (-(k + 1))) := by rw [star_pentagonP5, neg_neg]
  rw [triSignedAreaN, triSignedAreaN, show -(k + 1) + 1 = -k by abel, hk0, hk1]
  simp only [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.sub_re,
    Complex.sub_im]; ring

private lemma dirichletEnergyN_pentagonP5_star {f : Fin 5 → ℝ} {ε : ℝ} (hε : ε ^ 2 = 1)
    (hf : ∀ k : Fin 5, f (-k) = ε * f k) (z : ℂ) (u : ℝ) :
    dirichletEnergyN 5 pentagonP5 (star z) (ε * u) f = dirichletEnergyN 5 pentagonP5 z u f := by
  rw [dirichletEnergyN, dirichletEnergyN]
  refine Fintype.sum_equiv ((Equiv.addRight (1 : Fin 5)).trans (Equiv.neg (Fin 5))) _ _ fun k ↦ ?_
  change ‖gradCoeffN 5 pentagonP5 (star z) (ε * u) f k‖ ^ 2 /
      (4 * triSignedAreaN 5 pentagonP5 (star z) k) =
    ‖gradCoeffN 5 pentagonP5 z u f (-(k + 1))‖ ^ 2 /
      (4 * triSignedAreaN 5 pentagonP5 z (-(k + 1)))
  rw [triSignedAreaN_pentagonP5_star]; congr 1
  have hk0 : pentagonP5 k = star (pentagonP5 (-k)) := by rw [star_pentagonP5, neg_neg]
  have hk1 : pentagonP5 (k + 1) = star (pentagonP5 (-(k + 1))) := by rw [star_pentagonP5, neg_neg]
  have hfk : f k = ε * f (-k) := by linear_combination -ε * hf k - f k * hε
  have hfk1 : f (k + 1) = ε * f (-(k + 1)) := by
    linear_combination -ε * hf (k + 1) - f (k + 1) * hε
  have hgc : gradCoeffN 5 pentagonP5 (star z) (ε * u) f k =
      -(ε : ℂ) * star (gradCoeffN 5 pentagonP5 z u f (-(k + 1))) := by
    rw [gradCoeffN, gradCoeffN, show -(k + 1) + 1 = -k by abel, hk0, hk1, hfk, hfk1]
    apply Complex.ext <;>
    · simp only [Complex.star_def, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.conj_re,
        Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_mul]; ring
  rw [hgc, norm_mul, norm_neg, Complex.norm_real, norm_star, mul_pow, Real.norm_eq_abs, sq_abs,
    hε, one_mul]

private lemma optEnergyN_pentagonP5_re_le {f : Fin 5 → ℝ} {ε : ℝ} (hε : ε ^ 2 = 1)
    (hf : ∀ k : Fin 5, f (-k) = ε * f k) {z : ℂ} (hz : z ∈ kernelN 5 pentagonP5) :
    (z.re : ℂ) ∈ kernelN 5 pentagonP5 ∧
      optEnergyN 5 pentagonP5 (z.re : ℂ) f ≤ optEnergyN 5 pentagonP5 z f := by
  have hstar_mem : ∀ w ∈ kernelN 5 pentagonP5, star w ∈ kernelN 5 pentagonP5 := fun w hw k ↦ by
    rw [triSignedAreaN_pentagonP5_star]; exact hw (-(k + 1))
  have hstar_le : ∀ w ∈ kernelN 5 pentagonP5,
      optEnergyN 5 pentagonP5 (star w) f ≤ optEnergyN 5 pentagonP5 w f := fun w hw ↦
    ((dirichletEnergyN_ge_optEnergyN 5 (hstar_mem w hw)
      (ε * optValueN 5 pentagonP5 w f) f).trans_eq
        (dirichletEnergyN_pentagonP5_star hε hf w _)).trans_eq (optEnergyN_def 5 _ w f).symm
  have hsz := hstar_mem z hz
  have hsym : optEnergyN 5 pentagonP5 (star z) f = optEnergyN 5 pentagonP5 z f := by
    refine le_antisymm (hstar_le z hz) ?_
    have h2 := hstar_le (star z) hsz
    rwa [star_star] at h2
  have hmid : (z.re : ℂ) = (1 / 2 : ℝ) • z + (1 / 2 : ℝ) • star z := by
    apply Complex.ext <;> simp [Complex.real_smul]; ring
  refine ⟨hmid ▸ convex_kernelN 5 pentagonP5 hz hsz (by norm_num) (by norm_num) (by norm_num), ?_⟩
  have hconv := (convexOn_optEnergyN 5 pentagonP5 f).2 hz hsz
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  dsimp only at hconv; rw [← hmid, hsym] at hconv; simp only [smul_eq_mul] at hconv; linarith

private lemma optEnergyN_pentagonData₂_ofReal {t : ℝ} (ht : (t : ℂ) ∈ kernelN 5 pentagonP5) :
    optEnergyN 5 pentagonP5 (t : ℂ) pentagonData₂ = (t ^ 2 + 6) / 2 := by
  have hf₂ : ∀ k : Fin 5, pentagonData₂ (-k) = (-1 : ℝ) * pentagonData₂ k := fun k ↦ by
    fin_cases k <;> simp [pentagonData₂]
  have hsym := dirichletEnergyN_pentagonP5_star (ε := -1) (by norm_num) hf₂ (t : ℂ)
    (optValueN 5 pentagonP5 (t : ℂ) pentagonData₂)
  simp only [Complex.star_def, Complex.conj_ofReal, neg_one_mul] at hsym
  have hquad := dirichletEnergyN_eq_optEnergyN_add 5 ht
    (-optValueN 5 pentagonP5 (t : ℂ) pentagonData₂) pentagonData₂
  rw [hsym, optEnergyN_def] at hquad
  have hpos := cotWeightSumN_pos_of_mem_kernel 5 ht
  have hu0 : optValueN 5 pentagonP5 (t : ℂ) pentagonData₂ = 0 := by
    have hsq0 : (-optValueN 5 pentagonP5 (t : ℂ) pentagonData₂ -
        optValueN 5 pentagonP5 (t : ℂ) pentagonData₂) ^ 2 = 0 := by nlinarith
    linarith [sq_eq_zero_iff.mp hsq0]
  obtain ⟨ha0, ha1, ha2, ha3, ha4⟩ := triSignedAreaN_pentagonP5_vals t
  have hne : 2 - t ≠ 0 := by linarith [((ofReal_mem_kernelN_pentagonP5_iff t).mp ht).2]
  rw [optEnergyN, hu0, dirichletEnergyN, Fin.sum_univ_five, ha0, ha1, ha2, ha3, ha4]
  simp only [gradCoeffN, show (0 : Fin 5) + 1 = 1 from rfl, show (1 : Fin 5) + 1 = 2 from rfl,
    show (2 : Fin 5) + 1 = 3 from rfl, show (3 : Fin 5) + 1 = 4 from rfl,
    show (4 : Fin 5) + 1 = 0 from rfl, pentagonP5_apply, pentagonData₂, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im]; field_simp [hne]; ring

/-- On the strictly convex pentagon `pentagonP5`, the boundary data vectors `pentagonData₁` and
`pentagonData₂` admit no common optimal insertion point in `kernelN 5 pentagonP5`. -/
theorem pentagon_no_common_minimizer :
    ¬ ∃ z ∈ kernelN 5 pentagonP5,
      IsMinOn (fun w ↦ optEnergyN 5 pentagonP5 w pentagonData₁) (kernelN 5 pentagonP5) z ∧
      IsMinOn (fun w ↦ optEnergyN 5 pentagonP5 w pentagonData₂) (kernelN 5 pentagonP5) z := by
  rintro ⟨z, hz, hmin₁, hmin₂⟩
  have hf₁ : ∀ k : Fin 5, pentagonData₁ (-k) = (1 : ℝ) * pentagonData₁ k := fun k ↦ by
    fin_cases k <;> simp [pentagonData₁]
  have hf₂ : ∀ k : Fin 5, pentagonData₂ (-k) = (-1 : ℝ) * pentagonData₂ k := fun k ↦ by
    fin_cases k <;> simp [pentagonData₂]
  obtain ⟨ht_mem, hre₁⟩ := optEnergyN_pentagonP5_re_le (by norm_num) hf₁ hz
  obtain ⟨_, hre₂⟩ := optEnergyN_pentagonP5_re_le (by norm_num) hf₂ hz
  have hle0 : optEnergyN 5 pentagonP5 (z.re : ℂ) pentagonData₂ ≤
      optEnergyN 5 pentagonP5 ((0 : ℝ) : ℂ) pentagonData₂ := by
    simpa using hre₂.trans (hmin₂ zero_mem_kernelN_pentagonP5)
  have h0_mem : ((0 : ℝ) : ℂ) ∈ kernelN 5 pentagonP5 := by simpa using zero_mem_kernelN_pentagonP5
  rw [optEnergyN_pentagonData₂_ofReal ht_mem, optEnergyN_pentagonData₂_ofReal h0_mem] at hle0
  have hre_zero : z.re = 0 := by nlinarith [sq_nonneg z.re]
  have h1_mem : (1 : ℂ) ∈ kernelN 5 pentagonP5 := by
    simpa using (ofReal_mem_kernelN_pentagonP5_iff 1).mpr ⟨by norm_num, by norm_num⟩
  have h0_le_1 : optEnergyN 5 pentagonP5 0 pentagonData₁ ≤
      dirichletEnergyN 5 pentagonP5 1 (2 / 9) pentagonData₁ :=
    calc optEnergyN 5 pentagonP5 0 pentagonData₁
        = optEnergyN 5 pentagonP5 (z.re : ℂ) pentagonData₁ := by rw [hre_zero]; norm_num
      _ ≤ optEnergyN 5 pentagonP5 z pentagonData₁ := hre₁
      _ ≤ optEnergyN 5 pentagonP5 1 pentagonData₁ := hmin₁ h1_mem
      _ ≤ dirichletEnergyN 5 pentagonP5 1 (2 / 9) pentagonData₁ :=
          dirichletEnergyN_ge_optEnergyN 5 h1_mem (2 / 9) pentagonData₁
  have hre_a : (star (pentagonP5 1 - pentagonP5 0) * (pentagonP5 1 - 0)).re = 0 := by
    simp [Complex.mul_re]; norm_num
  have hre_b : (star (-(pentagonP5 0 - pentagonP5 4)) * (pentagonP5 4 - 0)).re = 0 := by
    simp [Complex.mul_re]; norm_num
  have hu0 : optValueN 5 pentagonP5 0 pentagonData₁ = 0 := by
    rw [optValueN, Fin.sum_univ_five]
    simp only [pentagonData₁, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      mul_zero, add_zero, mul_one, spokeWeightN, show (0 : Fin 5) + 1 = 1 from rfl,
      show (0 : Fin 5) - 1 = 4 from rfl, hre_a, hre_b, zero_div]
  have hE0 : optEnergyN 5 pentagonP5 0 pentagonData₁ = 1 := by
    obtain ⟨ha0, ha1, ha2, ha3, ha4⟩ := triSignedAreaN_pentagonP5_vals 0
    simp only [Complex.ofReal_zero] at ha0 ha1 ha2 ha3 ha4
    rw [optEnergyN, hu0, dirichletEnergyN, Fin.sum_univ_five, ha0, ha1, ha2, ha3, ha4]
    simp only [gradCoeffN, show (0 : Fin 5) + 1 = 1 from rfl, show (1 : Fin 5) + 1 = 2 from rfl,
      show (2 : Fin 5) + 1 = 3 from rfl, show (3 : Fin 5) + 1 = 4 from rfl,
      show (4 : Fin 5) + 1 = 0 from rfl, pentagonP5_apply, pentagonData₁,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp; norm_num
  have hE1 : dirichletEnergyN 5 pentagonP5 1 (2 / 9) pentagonData₁ = 7 / 9 := by
    obtain ⟨ha0, ha1, ha2, ha3, ha4⟩ := triSignedAreaN_pentagonP5_vals 1
    simp only [Complex.ofReal_one] at ha0 ha1 ha2 ha3 ha4
    rw [dirichletEnergyN, Fin.sum_univ_five, ha0, ha1, ha2, ha3, ha4]
    simp only [gradCoeffN, show (0 : Fin 5) + 1 = 1 from rfl, show (1 : Fin 5) + 1 = 2 from rfl,
      show (2 : Fin 5) + 1 = 3 from rfl, show (3 : Fin 5) + 1 = 4 from rfl,
      show (4 : Fin 5) + 1 = 0 from rfl, pentagonP5_apply, pentagonData₁,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp; norm_num
  linarith

end Papers.arxiv_2609_00917
