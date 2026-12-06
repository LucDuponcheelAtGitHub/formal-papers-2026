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

public import PaperLib.Geometry.Polygon.EarClipping
public import PaperLib.Geometry.Polygon.SignedArea
public import Mathlib.LinearAlgebra.Matrix.Symmetric

import Mathlib.Analysis.Complex.Convex

/-!
# Fan Triangulation Setup, Dirichlet Energy, and Optimal Inserted Value

Formalization of Sections 2 and 3 of Marc Alexa's *"The Discrete Harmonic Center of a
Quadrilateral"* (`arXiv:2609.00917`):

* **Fan triangulation and kernel**: edges `e_k`, spokes `s_k`, triangle signed areas `A_k`,
  convexity of the kernel `K = {z | ∀ k, 0 < A_k(z)}`, and nonemptiness of `K` for any
  positively oriented simple quadrilateral via an internal diagonal.
* **Piecewise-linear interpolant and Dirichlet energy**: triangle gradients `g_k`, spoke currents
  `τ_k`, Dirichlet energy `E_D(z, u; f)`, and similarity invariance.
* **Cotangent weights and Schur complement**: spoke weights `ω_k`, weight sum `ℓ`, optimal
  inserted value `u^*`, Schur complement `L^*(z)`, reduced energy `E_D^*(z; f)`, and the
  Kirchhoff closure equivalence `∑ k, τ_k = 0 ↔ u = u^*`.

## Main declarations

* `Papers.arxiv_2609_00917.edgeVec`, `Papers.arxiv_2609_00917.spokeVec`,
  `Papers.arxiv_2609_00917.triSignedArea`, `Papers.arxiv_2609_00917.kernel`,
  `Papers.arxiv_2609_00917.convex_kernel`, `Papers.arxiv_2609_00917.kernel_nonempty`.
* `Papers.arxiv_2609_00917.gradCoeff`, `Papers.arxiv_2609_00917.triGrad`,
  `Papers.arxiv_2609_00917.spokeCurrent`, `Papers.arxiv_2609_00917.dirichletEnergy`,
  `Papers.arxiv_2609_00917.optEnergy_similarity_invariant`.
* `Papers.arxiv_2609_00917.spokeWeight`, `Papers.arxiv_2609_00917.cotWeightSum`,
  `Papers.arxiv_2609_00917.optValue`, `Papers.arxiv_2609_00917.boundaryStiffnessMatrix`,
  `Papers.arxiv_2609_00917.schurMatrix`, `Papers.arxiv_2609_00917.optEnergy`,
  `Papers.arxiv_2609_00917.sum_spokeCurrent_eq_zero_iff`.

## Source correspondence

* `rippa_insertion.tex` (Sections 2–3):
  - `Eq. (1)`, `Eq. (3)`: `edgeVec`, `spokeVec`,
    `triSignedArea`, `kernel`, `convex_kernel`, `kernel_nonempty`.
  - `Eq. (4)`, `Eq. (7)`: `gradCoeff`, `triGrad`, `spokeCurrent`,
    `dirichletEnergy`.
  - `Lemma 1`: `dirichletEnergy_similarity`, `optEnergy_similarity_invariant`.
  - `Eq. (8)`, `Eq. (12)`: `spokeWeight`, `cotWeightSum`,
    `cotWeightSum_eq_sum_normSq`, `cotWeightSum_pos_of_mem_kernel`, `optValue`,
    `boundaryStiffnessMatrix`, `schurMatrix`, `optEnergy`, `dirichletEnergy_eq_optEnergy_add`,
    `optEnergy_eq_quadraticForm`.
  - `Lemma 2`: `sum_spokeCurrent_eq`, `sum_spokeCurrent_eq_zero_iff`.

## Formalization Notes

None for Sections 2–3.
-/

public section

open Complex Matrix
open scoped ComplexConjugate EuclideanGeometry

namespace Papers.arxiv_2609_00917

/-! ### Section 2: Fan Triangulation, Signed Areas, Kernel, and Gradients -/

/-- The `k`-th directed edge vector `e_k = z_{k+1} - z_k` of a quadrilateral `Q`. -/
@[nolint defsWithUnderscore]
def edgeVec (Q : Polygon ℂ 4) (k : Fin 4) : ℂ :=
  Q (k + 1) - Q k

/-- The `k`-th spoke vector `s_k = z_k - z` from inserted vertex `z` to corner `k`. -/
@[nolint defsWithUnderscore]
def spokeVec (Q : Polygon ℂ 4) (z : ℂ) (k : Fin 4) : ℂ :=
  Q k - z

theorem edgeVec_def (Q : Polygon ℂ 4) (k : Fin 4) :
    edgeVec Q k = Q (k + 1) - Q k := by rfl

theorem spokeVec_def (Q : Polygon ℂ 4) (z : ℂ) (k : Fin 4) :
    spokeVec Q z k = Q k - z := by rfl

/-- Relation between edges and spokes: `e_k = s_{k+1} - s_k`. -/
@[simp]
theorem spokeVec_succ_sub_spokeVec (Q : Polygon ℂ 4) (z : ℂ) (k : Fin 4) :
    spokeVec Q z (k + 1) - spokeVec Q z k = edgeVec Q k := by
  simp only [spokeVec, edgeVec]; ring

/-- Cyclic edge vectors sum to zero: `∑ k, e_k = 0`. -/
@[simp]
theorem sum_edgeVec (Q : Polygon ℂ 4) : ∑ k : Fin 4, edgeVec Q k = 0 := by
  simp [Fin.sum_univ_four, edgeVec]
  ring

/-- Signed area `A_k(z) = (1/2) Im(conj s_k * s_{k+1})` of fan triangle `T_k = (z, z_k, z_{k+1})`.
-/
@[nolint defsWithUnderscore]
noncomputable def triSignedArea (Q : Polygon ℂ 4) (z : ℂ) (k : Fin 4) : ℝ :=
  (1 / 2 : ℝ) * (star (spokeVec Q z k) * spokeVec Q z (k + 1)).im

theorem triSignedArea_def (Q : Polygon ℂ 4) (z : ℂ) (k : Fin 4) :
    triSignedArea Q z k = (1 / 2 : ℝ) * (star (spokeVec Q z k) * spokeVec Q z (k + 1)).im := by
  rfl

/-- Explicit real-coordinate expansion of `2 * triSignedArea Q z k`. -/
theorem two_mul_triSignedArea_eq (Q : Polygon ℂ 4) (z : ℂ) (k : Fin 4) :
    2 * triSignedArea Q z k =
      (Q k - z).re * (Q (k + 1) - z).im - (Q k - z).im * (Q (k + 1) - z).re := by
  simp only [triSignedArea, spokeVec, Complex.star_def, Complex.mul_im, Complex.conj_re,
    Complex.conj_im, neg_mul]
  ring

/-- Canonical real affine identification of `ℂ` with the Euclidean plane `ℝ²`. -/
@[nolint defsWithUnderscore]
noncomputable def complexToPlane : ℂ →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ((WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toLinearMap.comp
    ((ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.toLinearMap.comp
      Complex.equivRealProdCLM.toLinearMap)).toAffineMap

@[simp]
theorem complexToPlane_apply (z : ℂ) (i : Fin 2) :
    complexToPlane z i = if i = 0 then z.re else z.im := by
  fin_cases i <;> rfl

/-- `triSignedArea Q z k` equals the Euclidean signed area of triangle `(z, Q k, Q (k+1))`. -/
theorem triSignedArea_eq_polygon_signedArea (Q : Polygon ℂ 4) (z : ℂ) (k : Fin 4) :
    triSignedArea Q z k =
      ((⟨![z, Q k, Q (k + 1)]⟩ : Polygon ℂ 3).map complexToPlane).signedArea
        EuclideanGeometry.stdPlaneOrientation := by
  rw [Polygon.signedArea_three, EuclideanGeometry.stdPlaneOrientation_areaForm_apply]
  have h0 : complexToPlane (Q k) 0 = (Q k).re := complexToPlane_apply _ 0
  have h1 : complexToPlane (Q k) 1 = (Q k).im := complexToPlane_apply _ 1
  have h2 : complexToPlane (Q (k + 1)) 0 = (Q (k + 1)).re := complexToPlane_apply _ 0
  have h3 : complexToPlane (Q (k + 1)) 1 = (Q (k + 1)).im := complexToPlane_apply _ 1
  have h4 : complexToPlane z 0 = z.re := complexToPlane_apply z 0
  have h5 : complexToPlane z 1 = z.im := complexToPlane_apply z 1
  simp only [Polygon.map_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, vsub_eq_sub, PiLp.sub_apply, h0, h1, h2, h3, h4, h5]
  simp only [triSignedArea, spokeVec, Complex.star_def, Complex.mul_im, Complex.conj_re,
    Complex.conj_im, Complex.sub_re, Complex.sub_im]
  ring

private lemma im_conj_mul_eq_det (u v : ℂ) :
    (star u * v).im = u.re * v.im - u.im * v.re := by
  simp only [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

/-- `triSignedArea Q z k` is real-affine in `z`. -/
theorem two_mul_triSignedArea_eq_edge (Q : Polygon ℂ 4) (z : ℂ) (k : Fin 4) :
    2 * triSignedArea Q z k =
      (Q k - z).re * (edgeVec Q k).im - (Q k - z).im * (edgeVec Q k).re := by
  rw [two_mul_triSignedArea_eq, edgeVec]
  simp only [Complex.sub_re, Complex.sub_im]
  ring

/-- `triSignedArea Q z k` as an affine function of `z`: `2 A_k(z) = Im(conj(Q k) * Q(k+1)) +
Im(conj(e_k) * z)`. -/
theorem two_mul_triSignedArea_affine (Q : Polygon ℂ 4) (z : ℂ) (k : Fin 4) :
    2 * triSignedArea Q z k =
      (star (Q k) * Q (k + 1)).im + (star (edgeVec Q k) * z).im := by
  rw [two_mul_triSignedArea_eq, im_conj_mul_eq_det, im_conj_mul_eq_det, edgeVec]
  simp only [Complex.sub_re, Complex.sub_im]
  ring

/-- Sum of fan triangle signed areas equals the Varignon diagonal area `(1/2) Im(conj(z_2 - z_0) *
(z_3 - z_1))`, independent of `z`. -/
theorem sum_triSignedArea (Q : Polygon ℂ 4) (z : ℂ) :
    ∑ k : Fin 4, triSignedArea Q z k =
      (1 / 2 : ℝ) * (star (Q 2 - Q 0) * (Q 3 - Q 1)).im := by
  rw [Fin.sum_univ_four]
  have h0 : (0 : Fin 4) + 1 = 1 := rfl
  have h1 : (1 : Fin 4) + 1 = 2 := rfl
  have h2 : (2 : Fin 4) + 1 = 3 := rfl
  have h3 : (3 : Fin 4) + 1 = 0 := rfl
  simp only [triSignedArea_def, spokeVec_def, im_conj_mul_eq_det, h0, h1, h2, h3,
    Complex.sub_re, Complex.sub_im]
  ring

/-- The kernel `K = {z ∈ ℂ | ∀ k, 0 < A_k(z)}` of points strictly seeing all four edges. -/
@[nolint defsWithUnderscore]
def kernel (Q : Polygon ℂ 4) : Set ℂ :=
  {z : ℂ | ∀ k : Fin 4, 0 < triSignedArea Q z k}

@[simp]
theorem mem_kernel_iff {Q : Polygon ℂ 4} {z : ℂ} :
    z ∈ kernel Q ↔ ∀ k : Fin 4, 0 < triSignedArea Q z k := Iff.rfl

/-- The kernel `K` of any quadrilateral is convex. -/
theorem convex_kernel (Q : Polygon ℂ 4) : Convex ℝ (kernel Q) := by
  intro x hx y hy a b ha hb hab k
  change ∀ k : Fin 4, 0 < triSignedArea Q x k at hx
  change ∀ k : Fin 4, 0 < triSignedArea Q y k at hy
  change 0 < triSignedArea Q (a • x + b • y) k
  have hlin : triSignedArea Q (a • x + b • y) k =
      a * triSignedArea Q x k + b * triSignedArea Q y k := by
    have h1 := two_mul_triSignedArea_affine Q (a • x + b • y) k
    have h2 := two_mul_triSignedArea_affine Q x k
    have h3 := two_mul_triSignedArea_affine Q y k
    have hre : (a • x + b • y).re = a * x.re + b * y.re := by simp [Complex.real_smul]
    have him : (a • x + b • y).im = a * x.im + b * y.im := by simp [Complex.real_smul]
    simp only [im_conj_mul_eq_det, hre, him] at h1 h2 h3
    set C := (Q k).re * (Q (k + 1)).im - (Q k).im * (Q (k + 1)).re
    set L : ℝ → ℝ → ℝ := fun u v => (edgeVec Q k).re * v - (edgeVec Q k).im * u
    have h1' : 2 * triSignedArea Q (a • x + b • y) k =
        C + (a * L x.re x.im + b * L y.re y.im) := by
      have : (edgeVec Q k).re * (a * x.im + b * y.im) -
          (edgeVec Q k).im * (a * x.re + b * y.re) = a * L x.re x.im + b * L y.re y.im := by
        dsimp [L]; ring
      linarith
    have hC : C = a * C + b * C := by linear_combination -C * hab
    have hlin2 : 2 * triSignedArea Q (a • x + b • y) k =
        2 * (a * triSignedArea Q x k + b * triSignedArea Q y k) := by
      calc 2 * triSignedArea Q (a • x + b • y) k
          = (a * C + b * C) + (a * L x.re x.im + b * L y.re y.im) := by rw [← hC, h1']
        _ = a * (C + L x.re x.im) + b * (C + L y.re y.im) := by ring
        _ = a * (2 * triSignedArea Q x k) + b * (2 * triSignedArea Q y k) := by
            rw [← h2, ← h3]
        _ = 2 * (a * triSignedArea Q x k + b * triSignedArea Q y k) := by ring
    linarith
  rw [hlin]
  rcases ha.eq_or_lt with rfl | ha'
  · have hb1 : b = 1 := by linarith
    simpa [hb1] using hy k
  · exact add_pos_of_pos_of_nonneg (mul_pos ha' (hx k)) (mul_nonneg hb (hy k).le)

/-- Helper: every positively oriented triangle has positive signed area `Im(conj(T 1 - T 0) *
(T 2 - T 0)) > 0`. -/
private theorem im_conj_pos_of_isPositivelyOriented_three {T : Polygon ℂ 3}
    (hpos : T.IsPositivelyOriented) :
    0 < (star (T 1 - T 0) * (T 2 - T 0)).im := by
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ
    (fun k : Fin 3 => toLex ((T k).re, (T k).im)) Finset.univ_nonempty
  have hmin : ∀ k : Fin 3, (T i).re ≤ (T k).re ∧
      ((T k).re = (T i).re → (T i).im ≤ (T k).im) := fun k =>
    (Prod.Lex.le_iff.mp (hi k (Finset.mem_univ k))).elim
      (fun hlt => ⟨hlt.le, fun h => absurd h hlt.ne'⟩) (fun ⟨heq, him⟩ => ⟨heq.le, fun _ => him⟩)
  have him := hpos.im_div_pos_of_lexMin hmin
  rw [Polygon.inVec_def, Polygon.outVec_def, Complex.div_im, ← sub_div] at him
  have hne : T (finRotate 3 i) - T i ≠ 0 := by
    simpa [Polygon.outVec_def] using hpos.isSimple.outVec_ne_zero i
  have hdet_i : 0 < (star (T (finRotate 3 i) - T i) * (T ((finRotate 3).symm i) - T i)).im := by
    rw [im_conj_mul_eq_det]
    have him' : 0 < ((T (finRotate 3 i) - T i).re * (T ((finRotate 3).symm i) - T i).im -
        (T (finRotate 3 i) - T i).im * (T ((finRotate 3).symm i) - T i).re) /
        Complex.normSq (T (finRotate 3 i) - T i) := by
      convert him using 2
      ring
    exact (div_pos_iff_of_pos_right (Complex.normSq_pos.mpr hne)).mp him'
  have hcyc : (star (T (finRotate 3 i) - T i) * (T ((finRotate 3).symm i) - T i)).im =
      (star (T 1 - T 0) * (T 2 - T 0)).im := by
    have h_det_cyc : ∀ a b c : ℂ,
        (star (b - a) * (c - a)).im = (star (c - b) * (a - b)).im := fun a b c => by
      simp only [im_conj_mul_eq_det, Complex.sub_re, Complex.sub_im]; ring
    fin_cases i
    · have hr0 : finRotate 3 (0 : Fin 3) = 1 := rfl
      have hs0 : (finRotate 3).symm (0 : Fin 3) = 2 := by decide
      change (star (T (finRotate 3 0) - T 0) * (T ((finRotate 3).symm 0) - T 0)).im = _
      rw [hr0, hs0]
    · have hr1 : finRotate 3 (1 : Fin 3) = 2 := rfl
      have hs1 : (finRotate 3).symm (1 : Fin 3) = 0 := by decide
      change (star (T (finRotate 3 1) - T 1) * (T ((finRotate 3).symm 1) - T 1)).im = _
      rw [hr1, hs1]
      exact (h_det_cyc (T 0) (T 1) (T 2)).symm
    · have hr2 : finRotate 3 (2 : Fin 3) = 0 := rfl
      have hs2 : (finRotate 3).symm (2 : Fin 3) = 1 := by decide
      change (star (T (finRotate 3 2) - T 2) * (T ((finRotate 3).symm 2) - T 2)).im = _
      rw [hr2, hs2]
      exact (h_det_cyc (T 1) (T 2) (T 0)).symm.trans (h_det_cyc (T 0) (T 1) (T 2)).symm
  linarith

/-- Cyclic relabelling shifts `triSignedArea` indices. -/
private theorem triSignedArea_rotate (Q : Polygon ℂ 4) (z : ℂ) (k : Fin 4) :
    triSignedArea Q.rotate z k = triSignedArea Q z (k + 1) := by
  simp only [triSignedArea, spokeVec, Polygon.rotate_apply]
  fin_cases k <;> rfl

/-- Helper for `kernel_nonempty` when vertex `0` is an endpoint of an internal diagonal. -/
private theorem exists_mem_kernel_of_diag_zero {Q' : Polygon ℂ 4}
    (hQpos : Q'.IsPositivelyOriented) {j : Fin 4} (hj_diag : Q'.IsInternalDiagonal 0 j) :
    ∃ z : ℂ, z ∈ kernel Q' := by
  have hj_eq : j = (2 : Fin 4) := by
    rw [Polygon.isInternalDiagonal_iff] at hj_diag
    have hne0 : j ≠ 0 := hj_diag.1.symm
    have hne1 : j ≠ 1 := by simpa [show finRotate 4 0 = 1 by decide] using hj_diag.2.1
    have hne3 : j ≠ 3 := fun h => hj_diag.2.2.1 (by rw [h]; decide)
    revert hne0 hne1 hne3
    fin_cases j <;> simp
  have hj_diag2 : openSegment ℝ (Q' 0) (Q' (2 : Fin 4)) ⊆ Q'.interiorRegion := by
    rw [Polygon.isInternalDiagonal_iff] at hj_diag
    simpa [hj_eq] using hj_diag.2.2.2
  obtain ⟨hLpos, hRpos⟩ := hQpos.split_isPositivelyOriented (j := (2 : Fin 4))
    (by decide) (by decide) hj_diag2
  have hLarea := im_conj_pos_of_isPositivelyOriented_three hLpos
  have hRarea := im_conj_pos_of_isPositivelyOriented_three hRpos
  have hL0 : Q'.splitLeft (2 : Fin 4) 0 = Q' 0 := by rw [Polygon.splitLeft_apply]; rfl
  have hL1 : Q'.splitLeft (2 : Fin 4) 1 = Q' 1 := by rw [Polygon.splitLeft_apply]; rfl
  have hL2 : Q'.splitLeft (2 : Fin 4) 2 = Q' 2 := by rw [Polygon.splitLeft_apply]; rfl
  have hR0 : Q'.splitRight (2 : Fin 4) 0 = Q' 2 := by rw [Polygon.splitRight_apply]; simp
  have hR1 : Q'.splitRight (2 : Fin 4) 1 = Q' 3 := by rw [Polygon.splitRight_apply]; simp
  have hR2 : Q'.splitRight (2 : Fin 4) 2 = Q' 0 := by rw [Polygon.splitRight_apply]; simp
  rw [hL0, hL1, hL2] at hLarea
  rw [hR0, hR1, hR2] at hRarea
  let z : ℂ := midpoint ℝ (Q' 0) (Q' 2)
  have hz_eq : z = (1 / 2 : ℝ) • (Q' 0 + Q' 2) := by
    simp [z, midpoint_eq_smul_add, invOf_eq_inv]
  refine ⟨z, fun k => ?_⟩
  have hs0 : spokeVec Q' z 0 = (1 / 2 : ℝ) • (Q' 0 - Q' 2) := by
    simp [spokeVec, hz_eq, Complex.real_smul]; ring
  have hs2 : spokeVec Q' z 2 = (1 / 2 : ℝ) • (Q' 2 - Q' 0) := by
    simp [spokeVec, hz_eq, Complex.real_smul]; ring
  have hs1 : spokeVec Q' z 1 = (Q' 1 - Q' 0) - (1 / 2 : ℝ) • (Q' 2 - Q' 0) := by
    simp [spokeVec, hz_eq, Complex.real_smul]; ring
  have hs3 : spokeVec Q' z 3 = (Q' 3 - Q' 2) - (1 / 2 : ℝ) • (Q' 0 - Q' 2) := by
    simp [spokeVec, hz_eq, Complex.real_smul]; ring
  have hsmul_im : ∀ (r : ℝ) (u v : ℂ), (star (r • u) * v).im = r * (star u * v).im :=
    fun r u v => by simp [Complex.real_smul, Complex.mul_im]; ring
  have hsmul_im_r : ∀ (u : ℂ) (r : ℝ) (v : ℂ), (star u * (r • v)).im = r * (star u * v).im :=
    fun u r v => by simp [Complex.real_smul, Complex.mul_im]; ring
  fin_cases k
  · change 0 < triSignedArea Q' z 0
    rw [triSignedArea_def, show (0 : Fin 4) + 1 = 1 by rfl, hs0, hs1, hsmul_im,
      mul_sub, Complex.sub_im, hsmul_im_r]
    have hid0 : (star (Q' 0 - Q' 2) * (Q' 1 - Q' 0)).im =
        (star (Q' 1 - Q' 0) * (Q' 2 - Q' 0)).im := by
      simp only [im_conj_mul_eq_det, Complex.sub_re, Complex.sub_im]; ring
    have hid1 : (star (Q' 0 - Q' 2) * (Q' 2 - Q' 0)).im = 0 := by
      simp only [im_conj_mul_eq_det, Complex.sub_re, Complex.sub_im]; ring
    rw [hid0, hid1, mul_zero, sub_zero]; positivity
  · change 0 < triSignedArea Q' z 1
    rw [triSignedArea_def, show (1 : Fin 4) + 1 = 2 by rfl, hs1, hs2, hsmul_im_r,
      star_sub, sub_mul, Complex.sub_im, hsmul_im]
    have hid1 : (star (Q' 2 - Q' 0) * (Q' 2 - Q' 0)).im = 0 := by
      simp only [im_conj_mul_eq_det, Complex.sub_re, Complex.sub_im]; ring
    rw [hid1, mul_zero, sub_zero]; positivity
  · change 0 < triSignedArea Q' z 2
    rw [triSignedArea_def, show (2 : Fin 4) + 1 = 3 by rfl, hs2, hs3, hsmul_im,
      mul_sub, Complex.sub_im, hsmul_im_r]
    have hid0 : (star (Q' 2 - Q' 0) * (Q' 3 - Q' 2)).im =
        (star (Q' 3 - Q' 2) * (Q' 0 - Q' 2)).im := by
      simp only [im_conj_mul_eq_det, Complex.sub_re, Complex.sub_im]; ring
    have hid1 : (star (Q' 2 - Q' 0) * (Q' 0 - Q' 2)).im = 0 := by
      simp only [im_conj_mul_eq_det, Complex.sub_re, Complex.sub_im]; ring
    rw [hid0, hid1, mul_zero, sub_zero]; positivity
  · change 0 < triSignedArea Q' z 3
    rw [triSignedArea_def, show (3 : Fin 4) + 1 = 0 by rfl, hs3, hs0, hsmul_im_r,
      star_sub, sub_mul, Complex.sub_im, hsmul_im]
    have hid1 : (star (Q' 0 - Q' 2) * (Q' 0 - Q' 2)).im = 0 := by
      simp only [im_conj_mul_eq_det, Complex.sub_re, Complex.sub_im]; ring
    rw [hid1, mul_zero, sub_zero]; positivity

private theorem isInternalDiagonal_fin_cases (Q : Polygon ℂ 4) {i₀ j₀ : Fin 4}
    (hdiag0 : Q.IsInternalDiagonal i₀ j₀) :
    Q.IsInternalDiagonal 0 2 ∨ Q.rotate.IsInternalDiagonal 0 2 := by
  have his := hdiag0
  rw [Polygon.isInternalDiagonal_iff] at his
  rcases his with ⟨hne, h1, h2, _⟩
  fin_cases i₀ <;> fin_cases j₀
  all_goals try exact False.elim (hne rfl)
  all_goals try exact False.elim (h1 (by decide))
  all_goals try exact False.elim (h2 (by decide))
  · exact Or.inl hdiag0
  · refine Or.inr ?_
    rw [Polygon.isInternalDiagonal_rotate_iff]
    change Q.IsInternalDiagonal 1 3
    exact hdiag0
  · exact Or.inl hdiag0.symm
  · refine Or.inr ?_
    rw [Polygon.isInternalDiagonal_rotate_iff]
    change Q.IsInternalDiagonal 1 3
    exact hdiag0.symm

/-- Every positively oriented simple quadrilateral has a nonempty kernel `K`. Specifically, the
midpoint of any internal diagonal lies in `K`. -/
theorem kernel_nonempty {Q : Polygon ℂ 4} (hpos : Q.IsPositivelyOriented) :
    (kernel Q).Nonempty := by
  obtain ⟨i₀, j₀, hdiag0⟩ := hpos.exists_internalDiagonal (by decide : 4 ≤ 4)
  rcases isInternalDiagonal_fin_cases Q hdiag0 with hj | hj
  · exact exists_mem_kernel_of_diag_zero hpos hj
  · obtain ⟨z, hz⟩ := exists_mem_kernel_of_diag_zero (hpos.iterate_rotate 1) hj
    refine ⟨z, fun k => ?_⟩
    have hrot : triSignedArea Q.rotate z (k - 1) = triSignedArea Q z k := by
      rw [triSignedArea_rotate, sub_add_cancel]
    exact hrot ▸ hz (k - 1)

private lemma star_mul_self_im (w : ℂ) : (star w * w).im = 0 := by
  simp [Complex.mul_im]; ring

/-- A point `z` with `∀ k, triSignedArea Q z k ≠ 0` forces every edge vector `edgeVec Q k ≠ 0`. -/
theorem edgeVec_ne_zero_of_triSignedArea_ne_zero {Q : Polygon ℂ 4} {z : ℂ}
    (hA : ∀ k : Fin 4, triSignedArea Q z k ≠ 0) (k : Fin 4) : edgeVec Q k ≠ 0 := by
  intro he
  apply hA k
  have hsq : spokeVec Q z (k + 1) = spokeVec Q z k := by
    rw [← sub_eq_zero, spokeVec_succ_sub_spokeVec, he]
  rw [triSignedArea, hsq, star_mul_self_im, mul_zero]

/-- A point `z ∈ kernel Q` forces every edge vector `edgeVec Q k ≠ 0`. -/
theorem edgeVec_ne_zero_of_mem_kernel {Q : Polygon ℂ 4} {z : ℂ} (hz : z ∈ kernel Q) (k : Fin 4) :
    edgeVec Q k ≠ 0 :=
  edgeVec_ne_zero_of_triSignedArea_ne_zero (fun j => (hz j).ne') k

/-- Coefficient `c_k = u e_k - f_k s_{k+1} + f_{k+1} s_k` in the gradient formula on `T_k`. -/
@[nolint defsWithUnderscore]
noncomputable def gradCoeff (Q : Polygon ℂ 4) (z : ℂ) (u : ℝ) (f : Fin 4 → ℝ) (k : Fin 4) : ℂ :=
  (u : ℂ) * edgeVec Q k - (f k : ℂ) * spokeVec Q z (k + 1) + (f (k + 1) : ℂ) * spokeVec Q z k

theorem gradCoeff_def (Q : Polygon ℂ 4) (z : ℂ) (u : ℝ) (f : Fin 4 → ℝ) (k : Fin 4) :
    gradCoeff Q z u f k =
      (u : ℂ) * edgeVec Q k - (f k : ℂ) * spokeVec Q z (k + 1) +
        (f (k + 1) : ℂ) * spokeVec Q z k := by rfl

/-- Constant real gradient `g_k = i c_k / (2 A_k)` of the linear interpolant on `T_k`. -/
@[nolint defsWithUnderscore]
noncomputable def triGrad (Q : Polygon ℂ 4) (z : ℂ) (u : ℝ) (f : Fin 4 → ℝ) (k : Fin 4) : ℂ :=
  Complex.I * gradCoeff Q z u f k / (2 * (triSignedArea Q z k : ℂ))

theorem triGrad_def (Q : Polygon ℂ 4) (z : ℂ) (u : ℝ) (f : Fin 4 → ℝ) (k : Fin 4) :
    triGrad Q z u f k =
      Complex.I * gradCoeff Q z u f k / (2 * (triSignedArea Q z k : ℂ)) := by rfl

private lemma re_I_mul_conj_mul_self (w : ℂ) : (Complex.I * (star w * w)).re = 0 := by
  have h : star w * w = ((Complex.normSq w : ℝ) : ℂ) := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj]
  rw [h]
  simp

private lemma im_I_mul_mul (w₁ w₂ : ℂ) :
    (Complex.I * (star w₁ * w₂)).re = -(star w₁ * w₂).im := by
  simp [Complex.I_mul]

/-- Recovering edge difference `f_{k+1} - f_k = Re(conj e_k * g_k)`. -/
theorem re_conj_edgeVec_mul_triGrad {Q : Polygon ℂ 4} {z : ℂ} (u : ℝ) (f : Fin 4 → ℝ)
    {k : Fin 4} (hA : triSignedArea Q z k ≠ 0) :
    (star (edgeVec Q k) * triGrad Q z u f k).re = f (k + 1) - f k := by
  rw [triGrad_def, gradCoeff_def]
  set A := triSignedArea Q z k
  have hsplit : star (edgeVec Q k) * (Complex.I * ((u : ℂ) * edgeVec Q k -
      (f k : ℂ) * spokeVec Q z (k + 1) + (f (k + 1) : ℂ) * spokeVec Q z k) / (2 * (A : ℂ))) =
      ((u : ℂ) * (Complex.I * (star (edgeVec Q k) * edgeVec Q k)) -
      (f k : ℂ) * (Complex.I * (star (edgeVec Q k) * spokeVec Q z (k + 1))) +
      (f (k + 1) : ℂ) * (Complex.I * (star (edgeVec Q k) * spokeVec Q z k))) /
        ((2 * A : ℝ) : ℂ) := by
    push_cast; ring
  rw [hsplit]
  have hdiv : ∀ w : ℂ, (w / ((2 * A : ℝ) : ℂ)).re = w.re / (2 * A) := fun w => by
    rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.re_mul_ofReal, div_eq_mul_inv]
  rw [hdiv]
  simp only [Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul, re_I_mul_conj_mul_self,
    mul_zero, zero_sub, im_I_mul_mul]
  have he : edgeVec Q k = spokeVec Q z (k + 1) - spokeVec Q z k :=
    (spokeVec_succ_sub_spokeVec Q z k).symm
  have him1 : (star (edgeVec Q k) * spokeVec Q z (k + 1)).im = -(2 * A) := by
    rw [he, star_sub, sub_mul, Complex.sub_im, star_mul_self_im]
    simp only [A, triSignedArea, im_conj_mul_eq_det, spokeVec, Complex.sub_re, Complex.sub_im]
    ring
  have him2 : (star (edgeVec Q k) * spokeVec Q z k).im = -(2 * A) := by
    rw [he, star_sub, sub_mul, Complex.sub_im, star_mul_self_im]
    simp only [A, triSignedArea, im_conj_mul_eq_det, spokeVec, Complex.sub_re, Complex.sub_im]
    ring
  rw [him1, him2]
  field_simp [hA]
  ring

/-- Recovering spoke difference `f_k - u = Re(conj s_k * g_k)`. -/
theorem re_conj_spokeVec_mul_triGrad {Q : Polygon ℂ 4} {z : ℂ} (u : ℝ) (f : Fin 4 → ℝ)
    {k : Fin 4} (hA : triSignedArea Q z k ≠ 0) :
    (star (spokeVec Q z k) * triGrad Q z u f k).re = f k - u := by
  rw [triGrad_def, gradCoeff_def]
  set A := triSignedArea Q z k
  have hsplit : star (spokeVec Q z k) * (Complex.I * ((u : ℂ) * edgeVec Q k -
      (f k : ℂ) * spokeVec Q z (k + 1) + (f (k + 1) : ℂ) * spokeVec Q z k) / (2 * (A : ℂ))) =
      ((u : ℂ) * (Complex.I * (star (spokeVec Q z k) * edgeVec Q k)) -
      (f k : ℂ) * (Complex.I * (star (spokeVec Q z k) * spokeVec Q z (k + 1))) +
      (f (k + 1) : ℂ) * (Complex.I * (star (spokeVec Q z k) * spokeVec Q z k))) /
        ((2 * A : ℝ) : ℂ) := by
    push_cast; ring
  rw [hsplit]
  have hdiv : ∀ w : ℂ, (w / ((2 * A : ℝ) : ℂ)).re = w.re / (2 * A) := fun w => by
    rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.re_mul_ofReal, div_eq_mul_inv]
  rw [hdiv]
  simp only [Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul, re_I_mul_conj_mul_self,
    mul_zero, add_zero, im_I_mul_mul]
  have him1 : (star (spokeVec Q z k) * edgeVec Q k).im = 2 * A := by
    rw [← spokeVec_succ_sub_spokeVec Q z k, mul_sub, Complex.sub_im, star_mul_self_im, sub_zero]
    simp only [A, triSignedArea, im_conj_mul_eq_det, spokeVec, Complex.sub_re, Complex.sub_im]
    ring
  have him2 : (star (spokeVec Q z k) * spokeVec Q z (k + 1)).im = 2 * A := by
    simp only [A, triSignedArea, im_conj_mul_eq_det, spokeVec, Complex.sub_re, Complex.sub_im]
    ring
  rw [him1, him2]
  field_simp [hA]
  ring

/-- Recovering spoke difference on the adjacent triangle `f_k - u = Re(conj s_k * g_{k-1})`. -/
theorem re_conj_spokeVec_mul_triGrad_prev {Q : Polygon ℂ 4} {z : ℂ} (u : ℝ) (f : Fin 4 → ℝ)
    {k : Fin 4} (hA : triSignedArea Q z (k - 1) ≠ 0) :
    (star (spokeVec Q z k) * triGrad Q z u f (k - 1)).re = f k - u := by
  have hsub : spokeVec Q z k = spokeVec Q z (k - 1) + edgeVec Q (k - 1) := by
    have := spokeVec_succ_sub_spokeVec Q z (k - 1)
    rw [sub_add_cancel] at this
    rw [← this]
    ring
  rw [hsub, star_add, add_mul, Complex.add_re, re_conj_spokeVec_mul_triGrad u f hA,
    re_conj_edgeVec_mul_triGrad u f hA, sub_add_cancel]
  ring

/-- Spoke current `τ_k ∈ ℝ` defined by `conj(s_k) * (g_k - g_{k-1}) = i τ_k`. -/
@[nolint defsWithUnderscore]
noncomputable def spokeCurrent (Q : Polygon ℂ 4) (z : ℂ) (u : ℝ) (f : Fin 4 → ℝ) (k : Fin 4) : ℝ :=
  (star (spokeVec Q z k) * (triGrad Q z u f k - triGrad Q z u f (k - 1))).im

theorem spokeCurrent_def (Q : Polygon ℂ 4) (z : ℂ) (u : ℝ) (f : Fin 4 → ℝ) (k : Fin 4) :
    spokeCurrent Q z u f k =
      (star (spokeVec Q z k) * (triGrad Q z u f k - triGrad Q z u f (k - 1))).im := by rfl

/-- Complex gradient jump identity `conj(s_k) * (g_k - g_{k-1}) = i τ_k`. -/
theorem conj_spokeVec_mul_sub_triGrad {Q : Polygon ℂ 4} {z : ℂ} (u : ℝ) (f : Fin 4 → ℝ)
    {k : Fin 4} (hAk : triSignedArea Q z k ≠ 0) (hAp : triSignedArea Q z (k - 1) ≠ 0) :
    star (spokeVec Q z k) * (triGrad Q z u f k - triGrad Q z u f (k - 1)) =
      Complex.I * (spokeCurrent Q z u f k : ℂ) := by
  apply Complex.ext
  · rw [mul_sub, Complex.sub_re, re_conj_spokeVec_mul_triGrad u f hAk,
      re_conj_spokeVec_mul_triGrad_prev u f hAp, sub_self, Complex.I_mul]
    simp
  · simp [spokeCurrent]

/-- Unconstrained Dirichlet energy `E_D(z, u; f) = ∑ k, |c_k|^2 / (4 A_k)`. -/
@[nolint defsWithUnderscore]
noncomputable def dirichletEnergy (Q : Polygon ℂ 4) (z : ℂ) (u : ℝ) (f : Fin 4 → ℝ) : ℝ :=
  ∑ k : Fin 4, ‖gradCoeff Q z u f k‖ ^ 2 / (4 * triSignedArea Q z k)

theorem dirichletEnergy_def (Q : Polygon ℂ 4) (z : ℂ) (u : ℝ) (f : Fin 4 → ℝ) :
    dirichletEnergy Q z u f =
      ∑ k : Fin 4, ‖gradCoeff Q z u f k‖ ^ 2 / (4 * triSignedArea Q z k) := by
  rfl

/-- Equivalence `E_D(z, u; f) = ∑ k, A_k * |g_k|^2`. -/
theorem dirichletEnergy_eq_sum_area_mul_normSq {Q : Polygon ℂ 4} {z : ℂ} (u : ℝ) (f : Fin 4 → ℝ)
    (hA : ∀ k : Fin 4, triSignedArea Q z k ≠ 0) :
    dirichletEnergy Q z u f = ∑ k : Fin 4, triSignedArea Q z k * ‖triGrad Q z u f k‖ ^ 2 := by
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [triGrad_def, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_mul,
    Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, div_pow, mul_pow, sq_abs]
  have hAk := hA k
  field_simp [hAk]
  ring

/-- Similarity map `w ↦ a * w + b` as a real affine map on `ℂ`. -/
@[nolint defsWithUnderscore]
noncomputable def simAffineMap (a b : ℂ) : ℂ →ᵃ[ℝ] ℂ where
  toFun w := a * w + b
  linear := (LinearMap.mul ℂ ℂ a).restrictScalars ℝ
  map_vadd' v p := by simp [vadd_eq_add]; ring

@[simp]
theorem simAffineMap_apply (a b w : ℂ) : simAffineMap a b w = a * w + b := by rfl

private lemma star_mul_conj_smul (a x y : ℂ) :
    star (a * x) * (a * y) = ((‖a‖ ^ 2 : ℝ) : ℂ) * (star x * y) := by
  have hconj : star a * a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [star_mul]
  calc (star x * star a) * (a * y)
      = (star a * a) * (star x * y) := by ring
    _ = ((‖a‖ ^ 2 : ℝ) : ℂ) * (star x * y) := by rw [hconj]

/-- Similarity invariance of `dirichletEnergy` under `w ↦ a * w + b` (`a ≠ 0`). -/
theorem dirichletEnergy_similarity (Q : Polygon ℂ 4) (z : ℂ) (u : ℝ) (f : Fin 4 → ℝ)
    {a : ℂ} (ha : a ≠ 0) (b : ℂ) :
    dirichletEnergy (Q.map (simAffineMap a b)) (a * z + b) u f = dirichletEnergy Q z u f := by
  refine Finset.sum_congr rfl fun k _ => ?_
  have he : edgeVec (Q.map (simAffineMap a b)) k = a * edgeVec Q k := by
    simp [edgeVec, simAffineMap]; ring
  have hs : ∀ j, spokeVec (Q.map (simAffineMap a b)) (a * z + b) j = a * spokeVec Q z j :=
    fun j => by simp [spokeVec, simAffineMap]; ring
  have hA : triSignedArea (Q.map (simAffineMap a b)) (a * z + b) k =
      ‖a‖ ^ 2 * triSignedArea Q z k := by
    rw [triSignedArea_def, triSignedArea_def, hs k, hs (k + 1), star_mul_conj_smul,
      Complex.im_ofReal_mul]
    ring
  have hc : gradCoeff (Q.map (simAffineMap a b)) (a * z + b) u f k = a * gradCoeff Q z u f k := by
    rw [gradCoeff_def, gradCoeff_def, he, hs k, hs (k + 1)]
    ring
  rw [hc, hA, norm_mul, mul_pow]
  have ha2 : ‖a‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr ha)
  field_simp [ha2]

/-! ### Section 3: Cotangent Weights, Schur Complement, and Closure Condition -/

/-- Cotangent spoke weight `ω_k = Re(conj e_k * s_{k+1}) / (4 A_k) + Re(-conj e_{k-1} * s_{k-1}) /
(4 A_{k-1})`. -/
@[nolint defsWithUnderscore]
noncomputable def spokeWeight (Q : Polygon ℂ 4) (z : ℂ) (k : Fin 4) : ℝ :=
  (star (edgeVec Q k) * spokeVec Q z (k + 1)).re / (4 * triSignedArea Q z k) +
    (star (-edgeVec Q (k - 1)) * spokeVec Q z (k - 1)).re / (4 * triSignedArea Q z (k - 1))

theorem spokeWeight_def (Q : Polygon ℂ 4) (z : ℂ) (k : Fin 4) :
    spokeWeight Q z k =
      (star (edgeVec Q k) * spokeVec Q z (k + 1)).re / (4 * triSignedArea Q z k) +
        (star (-edgeVec Q (k - 1)) * spokeVec Q z (k - 1)).re /
          (4 * triSignedArea Q z (k - 1)) := by
  rfl

/-- Sum of spoke weights `ℓ(z) = ∑ k, ω_k`. -/
@[nolint defsWithUnderscore]
noncomputable def cotWeightSum (Q : Polygon ℂ 4) (z : ℂ) : ℝ :=
  ∑ k : Fin 4, spokeWeight Q z k

theorem cotWeightSum_def (Q : Polygon ℂ 4) (z : ℂ) :
    cotWeightSum Q z = ∑ k : Fin 4, spokeWeight Q z k := by rfl

private lemma re_conj_mul_self (w : ℂ) : (star w * w).re = ‖w‖ ^ 2 := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- Closed form `ℓ(z) = ∑ k, |e_k|^2 / (4 A_k)` for the sum of spoke weights. -/
theorem cotWeightSum_eq_sum_normSq (Q : Polygon ℂ 4) (z : ℂ) :
    cotWeightSum Q z = ∑ k : Fin 4, ‖edgeVec Q k‖ ^ 2 / (4 * triSignedArea Q z k) := by
  rw [cotWeightSum_def]
  simp_rw [spokeWeight_def, Finset.sum_add_distrib]
  have hshift : ∑ k : Fin 4,
      (star (-edgeVec Q (k - 1)) * spokeVec Q z (k - 1)).re / (4 * triSignedArea Q z (k - 1)) =
      ∑ k : Fin 4,
        (star (-edgeVec Q k) * spokeVec Q z k).re / (4 * triSignedArea Q z k) := by
    refine Fintype.sum_equiv (Equiv.subRight (1 : Fin 4)) _ _ fun k => rfl
  rw [hshift, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← add_div]
  congr 1
  have hid : star (edgeVec Q k) * spokeVec Q z (k + 1) + star (-edgeVec Q k) * spokeVec Q z k =
      star (edgeVec Q k) * edgeVec Q k := by
    rw [star_neg, neg_mul, ← sub_eq_add_neg, ← mul_sub, spokeVec_succ_sub_spokeVec]
  rw [← Complex.add_re, hid, re_conj_mul_self]

/-- Inside the kernel `K`, `ℓ(z) > 0`. -/
theorem cotWeightSum_pos_of_mem_kernel {Q : Polygon ℂ 4} {z : ℂ} (hz : z ∈ kernel Q) :
    0 < cotWeightSum Q z := by
  rw [cotWeightSum_eq_sum_normSq]
  refine Finset.sum_pos (fun k _ => ?_) Finset.univ_nonempty
  have he := edgeVec_ne_zero_of_mem_kernel hz k
  exact div_pos (pow_pos (norm_pos_iff.mpr he) 2) (mul_pos (by norm_num) (hz k))

/-- Discrete harmonic value `u^*(z; f) = (∑ k, ω_k f_k) / ℓ(z)`. -/
@[nolint defsWithUnderscore]
noncomputable def optValue (Q : Polygon ℂ 4) (z : ℂ) (f : Fin 4 → ℝ) : ℝ :=
  (∑ k : Fin 4, spokeWeight Q z k * f k) / cotWeightSum Q z

theorem optValue_def (Q : Polygon ℂ 4) (z : ℂ) (f : Fin 4 → ℝ) :
    optValue Q z f = (∑ k : Fin 4, spokeWeight Q z k * f k) / cotWeightSum Q z := by rfl

/-- The `4 × 4` corner-block stiffness matrix `L'(z)` with quadratic form
`fᵀ L'(z) f = ∑ k, ‖f_{k+1} s_k - f_k s_{k+1}‖^2 / (4 A_k)`. -/
@[nolint defsWithUnderscore]
noncomputable def boundaryStiffnessMatrix (Q : Polygon ℂ 4) (z : ℂ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j =>
    ∑ k : Fin 4,
      (if k = i ∧ k = j then ‖spokeVec Q z (k + 1)‖ ^ 2
      else if k + 1 = i ∧ k + 1 = j then ‖spokeVec Q z k‖ ^ 2
      else if (k = i ∧ k + 1 = j) ∨ (k + 1 = i ∧ k = j) then
        -(star (spokeVec Q z k) * spokeVec Q z (k + 1)).re
      else 0) / (4 * triSignedArea Q z k)

/-- `L'(z)` is symmetric. -/
theorem boundaryStiffnessMatrix_isSymm (Q : Polygon ℂ 4) (z : ℂ) :
    (boundaryStiffnessMatrix Q z).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, boundaryStiffnessMatrix, Matrix.of_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hik : k = i <;> by_cases hjk : k = j <;>
    by_cases hi1 : k + 1 = i <;> by_cases hj1 : k + 1 = j <;>
    simp [hik, hjk, hi1, hj1, and_comm, or_comm]

/-- Quadratic expansion of `fᵀ L'(z) f`. -/
theorem dotProduct_boundaryStiffnessMatrix_mulVec (Q : Polygon ℂ 4) (z : ℂ) (f : Fin 4 → ℝ) :
    dotProduct f (boundaryStiffnessMatrix Q z *ᵥ f) =
      ∑ k : Fin 4,
        ‖-(f k : ℂ) * spokeVec Q z (k + 1) + (f (k + 1) : ℂ) * spokeVec Q z k‖ ^ 2 /
          (4 * triSignedArea Q z k) := by
  rw [dotProduct]
  simp_rw [Matrix.mulVec, dotProduct, boundaryStiffnessMatrix, Matrix.of_apply, Finset.mul_sum,
    Finset.sum_mul]
  let G : Fin 4 → Fin 4 → Fin 4 → ℝ := fun i j k =>
    f i * ((if k = i ∧ k = j then ‖spokeVec Q z (k + 1)‖ ^ 2
      else if k + 1 = i ∧ k + 1 = j then ‖spokeVec Q z k‖ ^ 2
      else if (k = i ∧ k + 1 = j) ∨ (k + 1 = i ∧ k = j) then
        -(star (spokeVec Q z k) * spokeVec Q z (k + 1)).re
      else 0) / (4 * triSignedArea Q z k) * f j)
  have hG_lhs : (∑ i : Fin 4, ∑ j : Fin 4, f i * ∑ k : Fin 4,
      (if k = i ∧ k = j then ‖spokeVec Q z (k + 1)‖ ^ 2
        else if k + 1 = i ∧ k + 1 = j then ‖spokeVec Q z k‖ ^ 2
        else if (k = i ∧ k + 1 = j) ∨ (k + 1 = i ∧ k = j) then
          -(star (spokeVec Q z k) * spokeVec Q z (k + 1)).re
        else 0) / (4 * triSignedArea Q z k) * f j) =
      ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, G i j k :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _
  have hinner_comm : (∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, G i j k) =
      ∑ k : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4, G i j k := by
    calc (∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, G i j k)
        = ∑ i : Fin 4, ∑ k : Fin 4, ∑ j : Fin 4, G i j k :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ k : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4, G i j k := Finset.sum_comm
  rw [hG_lhs, hinner_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 : ∀ i : Fin 4, k = i → k + 1 = i → False := fun i h1 h2 => by
    have : k = k + 1 := h1.trans h2.symm
    fin_cases k <;> simp at this
  have hne : k ≠ k + 1 := fun h => h1 k rfl h.symm
  have hk_sum : ∀ g : Fin 4 → Fin 4 → ℝ,
      ∑ i : Fin 4, ∑ j : Fin 4, g i j =
        g k k + g (k + 1) (k + 1) + g k (k + 1) + g (k + 1) k +
        ∑ i ∈ Finset.univ.filter (fun i => i ≠ k ∧ i ≠ k + 1), ∑ j, g i j +
        ∑ j ∈ Finset.univ.filter (fun j => j ≠ k ∧ j ≠ k + 1), (g k j + g (k + 1) j) := by
    intro g
    fin_cases k <;>
      simp [Fin.sum_univ_four, Finset.sum_filter, show (0 : Fin 4) + 1 = 1 by rfl,
        show (1 : Fin 4) + 1 = 2 by rfl, show (2 : Fin 4) + 1 = 3 by rfl,
        show (3 : Fin 4) + 1 = 0 by rfl] <;> ring
  have hzero : (∑ i ∈ Finset.univ.filter (fun i => i ≠ k ∧ i ≠ k + 1), ∑ j, G i j k) = 0 := by
    refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j _ => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp [G, hi.1.symm, hi.2.symm]
  have hzero2 : (∑ j ∈ Finset.univ.filter (fun j => j ≠ k ∧ j ≠ k + 1),
        (G k j k + G (k + 1) j k)) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    simp [G, hj.1.symm, hj.2.symm, hne, hne.symm]
  rw [hk_sum (fun i j => G i j k), hzero, hzero2, add_zero, add_zero]
  simp only [G, hne, hne.symm, and_self, ↓reduceIte, and_false, false_and, or_false, false_or]
  have hnorm : ‖-(f k : ℂ) * spokeVec Q z (k + 1) + (f (k + 1) : ℂ) * spokeVec Q z k‖ ^ 2 =
      f k ^ 2 * ‖spokeVec Q z (k + 1)‖ ^ 2 + f (k + 1) ^ 2 * ‖spokeVec Q z k‖ ^ 2 -
        2 * f k * f (k + 1) * (star (spokeVec Q z k) * spokeVec Q z (k + 1)).re := by
    have hre := re_conj_mul_self
      (-(f k : ℂ) * spokeVec Q z (k + 1) + (f (k + 1) : ℂ) * spokeVec Q z k)
    rw [← hre]
    have hs1 : (star (spokeVec Q z (k + 1)) * spokeVec Q z (k + 1)).re =
        ‖spokeVec Q z (k + 1)‖ ^ 2 := re_conj_mul_self _
    have hs0 : (star (spokeVec Q z k) * spokeVec Q z k).re = ‖spokeVec Q z k‖ ^ 2 :=
      re_conj_mul_self _
    have hcomm : (star (spokeVec Q z (k + 1)) * spokeVec Q z k).re =
        (star (spokeVec Q z k) * spokeVec Q z (k + 1)).re := by
      rw [← Complex.conj_re, ← Complex.star_def, star_mul, star_star]
    have e1 : ((-(f k : ℂ) * star (spokeVec Q z (k + 1))) *
        (-(f k : ℂ) * spokeVec Q z (k + 1))).re = f k ^ 2 * ‖spokeVec Q z (k + 1)‖ ^ 2 := by
      rw [show (-(f k : ℂ) * star (spokeVec Q z (k + 1))) * (-(f k : ℂ) * spokeVec Q z (k + 1)) =
        (((f k ^ 2 : ℝ) : ℂ)) * (star (spokeVec Q z (k + 1)) * spokeVec Q z (k + 1)) by
        push_cast; ring, Complex.re_ofReal_mul, hs1]
    have e4 : (((f (k + 1) : ℂ) * star (spokeVec Q z k)) *
        ((f (k + 1) : ℂ) * spokeVec Q z k)).re = f (k + 1) ^ 2 * ‖spokeVec Q z k‖ ^ 2 := by
      rw [show ((f (k + 1) : ℂ) * star (spokeVec Q z k)) * ((f (k + 1) : ℂ) * spokeVec Q z k) =
        (((f (k + 1) ^ 2 : ℝ) : ℂ)) * (star (spokeVec Q z k) * spokeVec Q z k) by
        push_cast; ring, Complex.re_ofReal_mul, hs0]
    have e2 : ((-(f k : ℂ) * star (spokeVec Q z (k + 1))) *
        ((f (k + 1) : ℂ) * spokeVec Q z k)).re =
        -(f k * f (k + 1) * (star (spokeVec Q z k) * spokeVec Q z (k + 1)).re) := by
      rw [show (-(f k : ℂ) * star (spokeVec Q z (k + 1))) * ((f (k + 1) : ℂ) * spokeVec Q z k) =
        (((-(f k * f (k + 1)) : ℝ) : ℂ)) * (star (spokeVec Q z (k + 1)) * spokeVec Q z k) by
        push_cast; ring, Complex.re_ofReal_mul, hcomm]; ring
    have e3 : (((f (k + 1) : ℂ) * star (spokeVec Q z k)) *
        (-(f k : ℂ) * spokeVec Q z (k + 1))).re =
        -(f k * f (k + 1) * (star (spokeVec Q z k) * spokeVec Q z (k + 1)).re) := by
      rw [show ((f (k + 1) : ℂ) * star (spokeVec Q z k)) * (-(f k : ℂ) * spokeVec Q z (k + 1)) =
        (((-(f k * f (k + 1)) : ℝ) : ℂ)) * (star (spokeVec Q z k) * spokeVec Q z (k + 1)) by
        push_cast; ring, Complex.re_ofReal_mul]; ring
    have hsplit : star (-(f k : ℂ) * spokeVec Q z (k + 1) + (f (k + 1) : ℂ) * spokeVec Q z k) *
        (-(f k : ℂ) * spokeVec Q z (k + 1) + (f (k + 1) : ℂ) * spokeVec Q z k) =
        ((-(f k : ℂ) * star (spokeVec Q z (k + 1))) * (-(f k : ℂ) * spokeVec Q z (k + 1)) +
         (-(f k : ℂ) * star (spokeVec Q z (k + 1))) * ((f (k + 1) : ℂ) * spokeVec Q z k)) +
        (((f (k + 1) : ℂ) * star (spokeVec Q z k)) * (-(f k : ℂ) * spokeVec Q z (k + 1)) +
         ((f (k + 1) : ℂ) * star (spokeVec Q z k)) * ((f (k + 1) : ℂ) * spokeVec Q z k)) := by
      simp only [star_add, star_mul, Complex.star_def, Complex.conj_ofReal, star_neg, neg_mul]
      ring
    rw [hsplit, Complex.add_re, Complex.add_re, Complex.add_re, e1, e2, e3, e4]
    ring
  rw [hnorm]
  ring

/-- Quadratic decomposition of `dirichletEnergy` in `u`:
`E_D(z, u; f) = ℓ u^2 - 2 u ∑ ω_k f_k + fᵀ L'(z) f`. -/
theorem dirichletEnergy_eq_quad_u (Q : Polygon ℂ 4) (z : ℂ) (u : ℝ) (f : Fin 4 → ℝ) :
    dirichletEnergy Q z u f =
      cotWeightSum Q z * u ^ 2 - 2 * u * (∑ k : Fin 4, spokeWeight Q z k * f k) +
        dotProduct f (boundaryStiffnessMatrix Q z *ᵥ f) := by
  rw [dirichletEnergy_def, cotWeightSum_eq_sum_normSq, dotProduct_boundaryStiffnessMatrix_mulVec]
  have hsum_norm : ∀ k : Fin 4, ‖gradCoeff Q z u f k‖ ^ 2 =
      u ^ 2 * ‖edgeVec Q k‖ ^ 2 +
      2 * u * (f (k + 1) * (star (edgeVec Q k) * spokeVec Q z k).re -
        f k * (star (edgeVec Q k) * spokeVec Q z (k + 1)).re) +
      ‖-(f k : ℂ) * spokeVec Q z (k + 1) + (f (k + 1) : ℂ) * spokeVec Q z k‖ ^ 2 := by
    intro k
    set A := (u : ℂ) * edgeVec Q k
    set B := -(f k : ℂ) * spokeVec Q z (k + 1) + (f (k + 1) : ℂ) * spokeVec Q z k
    have hc : gradCoeff Q z u f k = A + B := by simp [gradCoeff, A, B]; ring
    rw [hc, ← re_conj_mul_self (A + B)]
    have hcomm : (star B * A).re = (star A * B).re := by
      rw [← Complex.conj_re, ← Complex.star_def, star_mul, star_star]
    have hsplit : (star (A + B) * (A + B)).re =
        (star A * A).re + 2 * (star A * B).re + (star B * B).re := by
      have hmul : star (A + B) * (A + B) = star A * A + star A * B + (star B * A + star B * B) := by
        rw [star_add]; ring
      rw [hmul, Complex.add_re, Complex.add_re, Complex.add_re, hcomm]
      ring
    rw [hsplit, re_conj_mul_self A, re_conj_mul_self B]
    have hA : ‖A‖ ^ 2 = u ^ 2 * ‖edgeVec Q k‖ ^ 2 := by
      simp [A, mul_pow]
    have hAB : (star A * B).re =
        u * (f (k + 1) * (star (edgeVec Q k) * spokeVec Q z k).re -
          f k * (star (edgeVec Q k) * spokeVec Q z (k + 1)).re) := by
      have hre : star A * B = ((u * f (k + 1) : ℝ) : ℂ) * (star (edgeVec Q k) * spokeVec Q z k) -
          ((u * f k : ℝ) : ℂ) * (star (edgeVec Q k) * spokeVec Q z (k + 1)) := by
        simp only [A, B, star_mul, Complex.star_def, Complex.conj_ofReal]
        push_cast; ring
      rw [hre, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
      ring
    rw [hA, hAB]; ring
  simp_rw [hsum_norm, add_div, Finset.sum_add_distrib]
  have h1 : ∑ k : Fin 4, u ^ 2 * ‖edgeVec Q k‖ ^ 2 / (4 * triSignedArea Q z k) =
      (∑ k : Fin 4, ‖edgeVec Q k‖ ^ 2 / (4 * triSignedArea Q z k)) * u ^ 2 := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => by ring
  have h2 : ∑ k : Fin 4,
      2 * u * (f (k + 1) * (star (edgeVec Q k) * spokeVec Q z k).re -
        f k * (star (edgeVec Q k) * spokeVec Q z (k + 1)).re) / (4 * triSignedArea Q z k) =
      -(2 * u * ∑ k : Fin 4, spokeWeight Q z k * f k) := by
    have hlin : ∑ k : Fin 4,
        2 * u * (f (k + 1) * (star (edgeVec Q k) * spokeVec Q z k).re -
          f k * (star (edgeVec Q k) * spokeVec Q z (k + 1)).re) / (4 * triSignedArea Q z k) =
        2 * u * (∑ k : Fin 4, f (k + 1) * (star (edgeVec Q k) * spokeVec Q z k).re /
          (4 * triSignedArea Q z k) -
          ∑ k : Fin 4, f k * (star (edgeVec Q k) * spokeVec Q z (k + 1)).re /
          (4 * triSignedArea Q z k)) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hlin]
    have hshift : ∑ k : Fin 4,
        f (k + 1) * (star (edgeVec Q k) * spokeVec Q z k).re / (4 * triSignedArea Q z k) =
        ∑ k : Fin 4,
          f k * (star (edgeVec Q (k - 1)) * spokeVec Q z (k - 1)).re /
            (4 * triSignedArea Q z (k - 1)) := by
      refine Fintype.sum_equiv (Equiv.addRight (1 : Fin 4)) _ _ fun k => by simp
    rw [hshift, ← Finset.sum_sub_distrib]
    have hneg : ∀ k : Fin 4,
        f k * (star (edgeVec Q (k - 1)) * spokeVec Q z (k - 1)).re /
          (4 * triSignedArea Q z (k - 1)) -
        f k * (star (edgeVec Q k) * spokeVec Q z (k + 1)).re / (4 * triSignedArea Q z k) =
        -(spokeWeight Q z k * f k) := fun k => by
      rw [spokeWeight_def, star_neg, neg_mul, Complex.neg_re]
      ring
    simp_rw [hneg, Finset.sum_neg_distrib]
    ring
  rw [h1, h2]
  ring

/-- The `4 × 4` Schur complement stiffness matrix `L^*(z) = L'(z) - ℓ(z)^{-1} l l^T`. -/
@[nolint defsWithUnderscore]
noncomputable def schurMatrix (Q : Polygon ℂ 4) (z : ℂ) : Matrix (Fin 4) (Fin 4) ℝ :=
  boundaryStiffnessMatrix Q z - (cotWeightSum Q z)⁻¹ •
    Matrix.vecMulVec (fun k => -spokeWeight Q z k) (fun k => -spokeWeight Q z k)

/-- `L^*(z)` is symmetric. -/
theorem schurMatrix_isSymm (Q : Polygon ℂ 4) (z : ℂ) : (schurMatrix Q z).IsSymm := by
  ext i j
  simp only [schurMatrix, Matrix.transpose_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, smul_eq_mul]
  have hsym := (boundaryStiffnessMatrix_isSymm Q z).apply j i
  rw [hsym]
  ring

/-- Reduced Dirichlet energy `E_D^*(z; f) = E_D(z, u^*(z; f); f)`. -/
@[nolint defsWithUnderscore]
noncomputable def optEnergy (Q : Polygon ℂ 4) (z : ℂ) (f : Fin 4 → ℝ) : ℝ :=
  dirichletEnergy Q z (optValue Q z f) f

theorem optEnergy_def (Q : Polygon ℂ 4) (z : ℂ) (f : Fin 4 → ℝ) :
    optEnergy Q z f = dirichletEnergy Q z (optValue Q z f) f := by rfl

/-- Completing the square in `u`: `E_D(z, u; f) = E_D^*(z; f) + ℓ(z) (u - u^*)^2`. -/
theorem dirichletEnergy_eq_optEnergy_add {Q : Polygon ℂ 4} {z : ℂ} (u : ℝ) (f : Fin 4 → ℝ)
    (hℓ : cotWeightSum Q z ≠ 0) :
    dirichletEnergy Q z u f =
      optEnergy Q z f + cotWeightSum Q z * (u - optValue Q z f) ^ 2 := by
  rw [optEnergy_def, dirichletEnergy_eq_quad_u Q z u f, dirichletEnergy_eq_quad_u Q z _ f,
    optValue_def]
  field_simp [hℓ]
  ring

/-- Inside the kernel (or whenever `ℓ(z) > 0`), `u^*` uniquely minimizes `u ↦ E_D(z, u; f)`. -/
theorem optValue_unique_min {Q : Polygon ℂ 4} {z : ℂ} (f : Fin 4 → ℝ)
    (hℓ : 0 < cotWeightSum Q z) (u : ℝ) :
    optEnergy Q z f ≤ dirichletEnergy Q z u f ∧
      (dirichletEnergy Q z u f = optEnergy Q z f ↔ u = optValue Q z f) := by
  rw [dirichletEnergy_eq_optEnergy_add u f hℓ.ne']
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg hℓ.le (sq_nonneg _))
  · rw [add_eq_left, mul_eq_zero, or_iff_right hℓ.ne', sq_eq_zero_iff, sub_eq_zero]

/-- Quadratic form representation `E_D^*(z; f) = fᵀ L^*(z) f`. -/
theorem optEnergy_eq_quadraticForm {Q : Polygon ℂ 4} {z : ℂ} (f : Fin 4 → ℝ)
    (hℓ : cotWeightSum Q z ≠ 0) :
    optEnergy Q z f = dotProduct f (schurMatrix Q z *ᵥ f) := by
  rw [optEnergy_def, dirichletEnergy_eq_quad_u Q z _ f, optValue_def]
  have hsub : dotProduct f (schurMatrix Q z *ᵥ f) =
      dotProduct f (boundaryStiffnessMatrix Q z *ᵥ f) -
        (cotWeightSum Q z)⁻¹ * (∑ k : Fin 4, spokeWeight Q z k * f k) ^ 2 := by
    simp only [schurMatrix, Matrix.sub_mulVec, dotProduct_sub]
    congr 1
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    congr 1
    simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, mul_neg, neg_mul, neg_neg]
    have hinner : ∀ i : Fin 4,
        (∑ j : Fin 4, spokeWeight Q z i * spokeWeight Q z j * f j) =
          spokeWeight Q z i * ∑ j : Fin 4, spokeWeight Q z j * f j := fun i => by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hinner, ← mul_assoc, ← Finset.sum_mul, sq]
    congr 1
    refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [hsub]
  field_simp [hℓ]
  ring

/-- `E_D^*(z; f) ≥ 0` whenever `z ∈ kernel Q`. -/
theorem optEnergy_nonneg_of_mem_kernel {Q : Polygon ℂ 4} {z : ℂ} (hz : z ∈ kernel Q)
    (f : Fin 4 → ℝ) : 0 ≤ optEnergy Q z f := by
  rw [optEnergy_def, dirichletEnergy_def]
  exact Finset.sum_nonneg fun k _ => div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (hz k).le)

/-- Constant data `f = const c` has optimal value `c`. -/
theorem optValue_const {Q : Polygon ℂ 4} {z : ℂ} (c : ℝ) (hℓ : cotWeightSum Q z ≠ 0) :
    optValue Q z (fun _ => c) = c := by
  rw [optValue_def, ← Finset.sum_mul, ← cotWeightSum_def, mul_div_cancel_left₀ c hℓ]

/-- Constant vectors lie in the kernel of `schurMatrix Q z`. -/
theorem schurMatrix_mulVec_const {Q : Polygon ℂ 4} {z : ℂ} (c : ℝ) (hℓ : cotWeightSum Q z ≠ 0) :
    schurMatrix Q z *ᵥ (fun _ => c) = 0 := by
  ext i
  simp only [Pi.zero_apply]
  have hrow : (boundaryStiffnessMatrix Q z *ᵥ (fun _ => c)) i =
      ∑ k : Fin 4,
        ((if k = i then (‖spokeVec Q z (k + 1)‖ ^ 2 -
            (star (spokeVec Q z k) * spokeVec Q z (k + 1)).re) else 0) +
         (if k + 1 = i then (‖spokeVec Q z k‖ ^ 2 -
            (star (spokeVec Q z k) * spokeVec Q z (k + 1)).re) else 0)) * c /
          (4 * triSignedArea Q z k) := by
    simp only [Matrix.mulVec, dotProduct, boundaryStiffnessMatrix, Matrix.of_apply,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hik : k = i
    · subst hik
      have hjk : Finset.univ.sum (fun j : Fin 4 =>
          (if k = k ∧ k = j then ‖spokeVec Q z (k + 1)‖ ^ 2
          else if k + 1 = k ∧ k + 1 = j then ‖spokeVec Q z k‖ ^ 2
          else if (k = k ∧ k + 1 = j) ∨ (k + 1 = k ∧ k = j) then
            -(star (spokeVec Q z k) * spokeVec Q z (k + 1)).re
          else 0) / (4 * triSignedArea Q z k) * c) =
          (‖spokeVec Q z (k + 1)‖ ^ 2 - (star (spokeVec Q z k) * spokeVec Q z (k + 1)).re) * c /
            (4 * triSignedArea Q z k) := by
        fin_cases k <;> simp [Fin.sum_univ_four] <;> ring
      rw [hjk]; simp
    · by_cases hi1 : k + 1 = i
      · have hjk : ∑ j : Fin 4,
            (if k = i ∧ k = j then ‖spokeVec Q z (k + 1)‖ ^ 2
            else if k + 1 = i ∧ k + 1 = j then ‖spokeVec Q z k‖ ^ 2
            else if (k = i ∧ k + 1 = j) ∨ (k + 1 = i ∧ k = j) then
              -(star (spokeVec Q z k) * spokeVec Q z (k + 1)).re
            else 0) / (4 * triSignedArea Q z k) * c =
            (‖spokeVec Q z k‖ ^ 2 - (star (spokeVec Q z k) * spokeVec Q z (k + 1)).re) * c /
              (4 * triSignedArea Q z k) := by
          subst hi1; fin_cases k <;> simp [Fin.sum_univ_four] <;> ring
        rw [hjk]; simp [hik, hi1]
      · have hjk : ∑ j : Fin 4,
            (if k = i ∧ k = j then ‖spokeVec Q z (k + 1)‖ ^ 2
            else if k + 1 = i ∧ k + 1 = j then ‖spokeVec Q z k‖ ^ 2
            else if (k = i ∧ k + 1 = j) ∨ (k + 1 = i ∧ k = j) then
              -(star (spokeVec Q z k) * spokeVec Q z (k + 1)).re
            else 0) / (4 * triSignedArea Q z k) * c = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          simp [hik, hi1]
        rw [hjk]; simp [hik, hi1]
  have he_re1 : ∀ k : Fin 4, ‖spokeVec Q z (k + 1)‖ ^ 2 -
      (star (spokeVec Q z k) * spokeVec Q z (k + 1)).re =
      (star (edgeVec Q k) * spokeVec Q z (k + 1)).re := fun k => by
    rw [← re_conj_mul_self (spokeVec Q z (k + 1)), ← spokeVec_succ_sub_spokeVec, star_sub,
      sub_mul, Complex.sub_re]
  have he_re2 : ∀ k : Fin 4, ‖spokeVec Q z k‖ ^ 2 -
      (star (spokeVec Q z k) * spokeVec Q z (k + 1)).re =
      (star (-edgeVec Q k) * spokeVec Q z k).re := fun k => by
    have hcomm : (star (spokeVec Q z k) * spokeVec Q z (k + 1)).re =
        (star (spokeVec Q z (k + 1)) * spokeVec Q z k).re := by
      rw [← Complex.conj_re, ← Complex.star_def, star_mul, star_star]
    rw [hcomm, ← re_conj_mul_self (spokeVec Q z k), ← spokeVec_succ_sub_spokeVec,
      show -(spokeVec Q z (k + 1) - spokeVec Q z k) = spokeVec Q z k - spokeVec Q z (k + 1) by ring,
      star_sub, sub_mul, Complex.sub_re]
  simp only [schurMatrix, Matrix.sub_mulVec, Pi.sub_apply, hrow, he_re1, he_re2]
  have hsum_i : ∑ k : Fin 4,
      ((if k = i then (star (edgeVec Q k) * spokeVec Q z (k + 1)).re else 0) +
       (if k + 1 = i then (star (-edgeVec Q k) * spokeVec Q z k).re else 0)) * c /
        (4 * triSignedArea Q z k) = spokeWeight Q z i * c := by
    have h0 : ∑ k : Fin 4,
        ((if k = (0 : Fin 4) then (star (edgeVec Q k) * spokeVec Q z (k + 1)).re else 0) +
         (if k + 1 = (0 : Fin 4) then (star (-edgeVec Q k) * spokeVec Q z k).re else 0)) * c /
          (4 * triSignedArea Q z k) = spokeWeight Q z 0 * c := by
      rw [Fin.sum_univ_four, spokeWeight_def]
      norm_num [show (0 : Fin 4) + 1 = 1 by rfl, show (3 : Fin 4) + 1 = 0 by rfl,
        show (0 : Fin 4) - 1 = 3 by rfl]
      ring
    have h1 : ∑ k : Fin 4,
        ((if k = (1 : Fin 4) then (star (edgeVec Q k) * spokeVec Q z (k + 1)).re else 0) +
         (if k + 1 = (1 : Fin 4) then (star (-edgeVec Q k) * spokeVec Q z k).re else 0)) * c /
          (4 * triSignedArea Q z k) = spokeWeight Q z 1 * c := by
      rw [Fin.sum_univ_four, spokeWeight_def]
      norm_num [show (1 : Fin 4) + 1 = 2 by rfl, show (0 : Fin 4) + 1 = 1 by rfl,
        show (1 : Fin 4) - 1 = 0 by rfl]
      ring
    have h2 : ∑ k : Fin 4,
        ((if k = (2 : Fin 4) then (star (edgeVec Q k) * spokeVec Q z (k + 1)).re else 0) +
         (if k + 1 = (2 : Fin 4) then (star (-edgeVec Q k) * spokeVec Q z k).re else 0)) * c /
          (4 * triSignedArea Q z k) = spokeWeight Q z 2 * c := by
      rw [Fin.sum_univ_four, spokeWeight_def]
      norm_num [show (2 : Fin 4) + 1 = 3 by rfl, show (1 : Fin 4) + 1 = 2 by rfl,
        show (2 : Fin 4) - 1 = 1 by rfl]
      ring
    have h3 : ∑ k : Fin 4,
        ((if k = (3 : Fin 4) then (star (edgeVec Q k) * spokeVec Q z (k + 1)).re else 0) +
         (if k + 1 = (3 : Fin 4) then (star (-edgeVec Q k) * spokeVec Q z k).re else 0)) * c /
          (4 * triSignedArea Q z k) = spokeWeight Q z 3 * c := by
      rw [Fin.sum_univ_four, spokeWeight_def]
      norm_num [show (3 : Fin 4) + 1 = 0 by rfl, show (2 : Fin 4) + 1 = 3 by rfl,
        show (3 : Fin 4) - 1 = 2 by rfl]
      ring
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  have hvec : (((cotWeightSum Q z)⁻¹ •
      Matrix.vecMulVec (fun k => -spokeWeight Q z k) (fun k => -spokeWeight Q z k)) *ᵥ
      fun _ => c) i = spokeWeight Q z i * c := by
    rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
    simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, mul_neg, neg_mul, neg_neg]
    have hinner : (∑ j : Fin 4, spokeWeight Q z i * spokeWeight Q z j * c) =
        spokeWeight Q z i * cotWeightSum Q z * c := by
      rw [cotWeightSum_def, Finset.mul_sum, Finset.sum_mul]
    rw [hinner, show (cotWeightSum Q z)⁻¹ * (spokeWeight Q z i * cotWeightSum Q z * c) =
      ((cotWeightSum Q z)⁻¹ * cotWeightSum Q z) * (spokeWeight Q z i * c) by ring,
      inv_mul_cancel₀ hℓ, one_mul]
  rw [hsum_i, hvec, sub_self]

/-- Similarity invariance of `optValue` and `optEnergy` under `w ↦ a * w + b` (`a ≠ 0`). -/
theorem optEnergy_similarity_invariant (Q : Polygon ℂ 4) (z : ℂ) (f : Fin 4 → ℝ)
    {a : ℂ} (ha : a ≠ 0) (b : ℂ) :
    optValue (Q.map (simAffineMap a b)) (a * z + b) f = optValue Q z f ∧
    optEnergy (Q.map (simAffineMap a b)) (a * z + b) f = optEnergy Q z f := by
  have he : ∀ k, edgeVec (Q.map (simAffineMap a b)) k = a * edgeVec Q k := fun k => by
    simp [simAffineMap, edgeVec]; ring
  have hs : ∀ k, spokeVec (Q.map (simAffineMap a b)) (a * z + b) k = a * spokeVec Q z k :=
    fun k => by simp [simAffineMap, spokeVec]; ring
  have hA : ∀ k, triSignedArea (Q.map (simAffineMap a b)) (a * z + b) k =
      ‖a‖ ^ 2 * triSignedArea Q z k := fun k => by
    rw [triSignedArea_def, triSignedArea_def, hs k, hs (k + 1), star_mul_conj_smul,
      Complex.im_ofReal_mul]
    ring
  have hω : ∀ k, spokeWeight (Q.map (simAffineMap a b)) (a * z + b) k = spokeWeight Q z k :=
    fun k => by
    have hre1 : (star (edgeVec (Q.map (simAffineMap a b)) k) *
        spokeVec (Q.map (simAffineMap a b)) (a * z + b) (k + 1)).re =
        ‖a‖ ^ 2 * (star (edgeVec Q k) * spokeVec Q z (k + 1)).re := by
      rw [he k, hs (k + 1), star_mul_conj_smul, Complex.re_ofReal_mul]
    have hre2 : (star (-edgeVec (Q.map (simAffineMap a b)) (k - 1)) *
        spokeVec (Q.map (simAffineMap a b)) (a * z + b) (k - 1)).re =
        ‖a‖ ^ 2 * (star (-edgeVec Q (k - 1)) * spokeVec Q z (k - 1)).re := by
      rw [he (k - 1), hs (k - 1),
        show -(a * edgeVec Q (k - 1)) = a * -edgeVec Q (k - 1) by ring,
        star_mul_conj_smul, Complex.re_ofReal_mul]
    have ha2 : ‖a‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr ha)
    rw [spokeWeight_def, spokeWeight_def, hre1, hre2, hA k, hA (k - 1)]
    congr 1 <;> field_simp [ha2]
  have hℓ : cotWeightSum (Q.map (simAffineMap a b)) (a * z + b) = cotWeightSum Q z := by
    simp only [cotWeightSum_def, hω]
  have hu : optValue (Q.map (simAffineMap a b)) (a * z + b) f = optValue Q z f := by
    simp only [optValue_def, hω, hℓ]
  refine ⟨hu, ?_⟩
  rw [optEnergy_def, optEnergy_def, hu]
  exact dirichletEnergy_similarity Q z (optValue Q z f) f ha b

/-- Raw identity `∑ k, τ_k = 2 * (∑ k, ω_k f_k - ℓ(z) * u)`. -/
theorem sum_spokeCurrent_eq_raw {Q : Polygon ℂ 4} {z : ℂ} (u : ℝ) (f : Fin 4 → ℝ) :
    ∑ k : Fin 4, spokeCurrent Q z u f k =
      2 * (∑ k : Fin 4, spokeWeight Q z k * f k - cotWeightSum Q z * u) := by
  have hshift : ∑ k : Fin 4, (star (spokeVec Q z k) * triGrad Q z u f (k - 1)).im =
      ∑ k : Fin 4, (star (spokeVec Q z (k + 1)) * triGrad Q z u f k).im := by
    refine Fintype.sum_equiv (Equiv.subRight (1 : Fin 4)) _ _ fun k => by simp
  simp_rw [spokeCurrent_def, mul_sub, Complex.sub_im, Finset.sum_sub_distrib, hshift,
    ← Finset.sum_sub_distrib, ← Complex.sub_im, ← sub_mul, ← star_sub]
  have he : ∀ k : Fin 4, spokeVec Q z k - spokeVec Q z (k + 1) = -edgeVec Q k := fun k => by
    rw [← spokeVec_succ_sub_spokeVec Q z k]; ring
  simp_rw [he, star_neg, neg_mul, Complex.neg_im, triGrad_def]
  have him_div : ∀ k : Fin 4,
      -((star (edgeVec Q k) * (Complex.I * gradCoeff Q z u f k /
        (2 * (triSignedArea Q z k : ℂ)))).im) =
      -((star (edgeVec Q k) * gradCoeff Q z u f k).re / (2 * triSignedArea Q z k)) := fun k => by
    have hsplit : star (edgeVec Q k) * (Complex.I * gradCoeff Q z u f k /
        (2 * (triSignedArea Q z k : ℂ))) =
        Complex.I * (star (edgeVec Q k) * gradCoeff Q z u f k) /
          ((2 * triSignedArea Q z k : ℝ) : ℂ) := by
      push_cast; ring
    rw [hsplit, div_eq_mul_inv, ← Complex.ofReal_inv, Complex.im_mul_ofReal, Complex.I_mul,
      Complex.mul_re]
    simp [div_eq_mul_inv]
  simp_rw [him_div, Finset.sum_neg_distrib]
  have hterm : ∀ k : Fin 4,
      (star (edgeVec Q k) * gradCoeff Q z u f k).re / (2 * triSignedArea Q z k) =
      u * (‖edgeVec Q k‖ ^ 2 / (2 * triSignedArea Q z k)) -
        f k * ((star (edgeVec Q k) * spokeVec Q z (k + 1)).re / (2 * triSignedArea Q z k)) +
        f (k + 1) * ((star (edgeVec Q k) * spokeVec Q z k).re / (2 * triSignedArea Q z k)) := by
    intro k
    rw [gradCoeff_def]
    have hre : (star (edgeVec Q k) * ((u : ℂ) * edgeVec Q k -
        (f k : ℂ) * spokeVec Q z (k + 1) + (f (k + 1) : ℂ) * spokeVec Q z k)).re =
        u * ‖edgeVec Q k‖ ^ 2 - f k * (star (edgeVec Q k) * spokeVec Q z (k + 1)).re +
          f (k + 1) * (star (edgeVec Q k) * spokeVec Q z k).re := by
      have h1 : star (edgeVec Q k) * ((u : ℂ) * edgeVec Q k -
          (f k : ℂ) * spokeVec Q z (k + 1) + (f (k + 1) : ℂ) * spokeVec Q z k) =
          (u : ℂ) * (star (edgeVec Q k) * edgeVec Q k) -
          (f k : ℂ) * (star (edgeVec Q k) * spokeVec Q z (k + 1)) +
          (f (k + 1) : ℂ) * (star (edgeVec Q k) * spokeVec Q z k) := by ring
      rw [h1, Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
        Complex.re_ofReal_mul, re_conj_mul_self]
    rw [hre]; ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hu_sum : ∑ k : Fin 4, u * (‖edgeVec Q k‖ ^ 2 / (2 * triSignedArea Q z k)) =
      2 * u * cotWeightSum Q z := by
    rw [cotWeightSum_eq_sum_normSq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hf_shift : ∑ k : Fin 4,
      f (k + 1) * ((star (edgeVec Q k) * spokeVec Q z k).re / (2 * triSignedArea Q z k)) =
      ∑ k : Fin 4,
        f k * ((star (edgeVec Q (k - 1)) * spokeVec Q z (k - 1)).re /
          (2 * triSignedArea Q z (k - 1))) := by
    refine Fintype.sum_equiv (Equiv.addRight (1 : Fin 4)) _ _ fun k => by simp
  rw [hu_sum, hf_shift]
  have hf_sum : ∑ k : Fin 4,
      (f k * ((star (edgeVec Q k) * spokeVec Q z (k + 1)).re / (2 * triSignedArea Q z k)) -
       f k * ((star (edgeVec Q (k - 1)) * spokeVec Q z (k - 1)).re /
         (2 * triSignedArea Q z (k - 1)))) =
      2 * ∑ k : Fin 4, spokeWeight Q z k * f k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [spokeWeight_def, star_neg, neg_mul, Complex.neg_re]
    ring
  rw [← hf_sum, Finset.sum_sub_distrib]
  ring

/-- `∑ k, τ_k = 2 ℓ(z) (u^* - u)` whenever `ℓ(z) ≠ 0`. -/
theorem sum_spokeCurrent_eq {Q : Polygon ℂ 4} {z : ℂ} (u : ℝ) (f : Fin 4 → ℝ)
    (hℓ : cotWeightSum Q z ≠ 0) :
    ∑ k : Fin 4, spokeCurrent Q z u f k = 2 * cotWeightSum Q z * (optValue Q z f - u) := by
  rw [sum_spokeCurrent_eq_raw u f, optValue_def]
  field_simp [hℓ]

/-- Kirchhoff closure condition: the cyclic sum of spoke currents `∑ k, τ_k` vanishes if and only
if `u` equals the discrete harmonic value `u^*`, whenever `ℓ(z) ≠ 0`. -/
theorem sum_spokeCurrent_eq_zero_iff {Q : Polygon ℂ 4} {z : ℂ} (u : ℝ) (f : Fin 4 → ℝ)
    (hℓ : cotWeightSum Q z ≠ 0) :
    ∑ k : Fin 4, spokeCurrent Q z u f k = 0 ↔ u = optValue Q z f := by
  rw [sum_spokeCurrent_eq u f hℓ]
  rw [mul_eq_zero, or_iff_right (mul_ne_zero two_ne_zero hℓ), sub_eq_zero, eq_comm]

/-- Specialization of `sum_spokeCurrent_eq_zero_iff` to points `z ∈ kernel Q`. -/
theorem sum_spokeCurrent_eq_zero_iff_of_mem_kernel {Q : Polygon ℂ 4} {z : ℂ} (hz : z ∈ kernel Q)
    (u : ℝ) (f : Fin 4 → ℝ) :
    ∑ k : Fin 4, spokeCurrent Q z u f k = 0 ↔ u = optValue Q z f :=
  sum_spokeCurrent_eq_zero_iff u f (cotWeightSum_pos_of_mem_kernel hz).ne'

end Papers.arxiv_2609_00917
