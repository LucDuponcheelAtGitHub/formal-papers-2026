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

public import Mathlib.Order.Filter.Extr
public import Papers.arxiv_2609_00917.Setup

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Affine Data, Linear Precision, and Landscape Decomposition

Formalization of Section 4 of Marc Alexa's *"The Discrete Harmonic Center of a Quadrilateral"*
(`arXiv:2609.00917`):

* **Affine data and linear precision**: affine corner data `f_k = Re(conj a * z_k) + b`, the
  three-dimensional affine subspace `P ⊂ ℝ⁴`, linear precision `u^*(z; f) = Re(conj a * z) + b`,
  constant triangle gradients `g_k = a`, and `z`-independence of `E_D^*(z; f)` and `L^*(z) f`.
* **Affine dependency and landscape decomposition**: the canonical affine dependency vector
  `n ∈ ℝ⁴` built from alternating signed areas of corner triples, the exact orthogonal
  decomposition `E_D^*(z; f) = fᵀ L_0 f + φ(z) (nᵀ f)^2` over `K`, and independence of
  `arg min_{z ∈ K} E_D^*(z; f)` from non-affine corner data `f`.

## Main declarations

* `Papers.arxiv_2609_00917.quadSignedArea`, `Papers.arxiv_2609_00917.isOpen_kernel`,
  `Papers.arxiv_2609_00917.affineCornerData`, `Papers.arxiv_2609_00917.isAffineData`,
  `Papers.arxiv_2609_00917.affineSubspace`.
* `Papers.arxiv_2609_00917.triGrad_affineCornerData`,
  `Papers.arxiv_2609_00917.optValue_affineCornerData`,
  `Papers.arxiv_2609_00917.optEnergy_affineCornerData`,
  `Papers.arxiv_2609_00917.schurMatrix_mulVec_affineCornerData`.
* `Papers.arxiv_2609_00917.isAffineDep`, `Papers.arxiv_2609_00917.affineDep`,
  `Papers.arxiv_2609_00917.isAffineDep_affineDep`,
  `Papers.arxiv_2609_00917.isAffineData_iff_dotProduct_affineDep`.
* `Papers.arxiv_2609_00917.optScalarField`,
  `Papers.arxiv_2609_00917.baseStiffnessMatrix`, `Papers.arxiv_2609_00917.basePhi`,
  `Papers.arxiv_2609_00917.schurMatrix_sub_eq_smul_vecMulVec`,
  `Papers.arxiv_2609_00917.optEnergy_eq_baseQuadratic_add`,
  `Papers.arxiv_2609_00917.optEnergy_decomposition_exists`.

## Source correspondence

* `rippa_insertion.tex` (Section 4):
  - `Lemma 3`: `affineCornerData`, `triGrad_affineCornerData`,
    `optValue_affineCornerData`, `optEnergy_affineCornerData`,
    `schurMatrix_mulVec_affineCornerData`.
  - `Eq. (15)`: `isAffineDep`, `affineDep`, `isAffineDep_affineDep`,
    `finrank_affineSubspace_eq_three`, `isAffineData_iff_dotProduct_affineDep`.
  - `Proposition 1`: `optScalarField`, `baseStiffnessMatrix`, `basePhi`,
    `schurMatrix_sub_eq_smul_vecMulVec`, `optEnergy_eq_baseQuadratic_add`,
    `optEnergy_decomposition_exists`.

## Formalization Notes

None for Section 4.
-/

public section

open Complex Matrix
open scoped ComplexConjugate

namespace Papers.arxiv_2609_00917

/-! ### Section 4: Affine Data, Linear Precision, and Landscape Decomposition -/

/-- The signed area `(1 / 2) Im(conj(z_2 - z_0) * (z_3 - z_1))` of a quadrilateral `Q`. -/
@[nolint defsWithUnderscore]
noncomputable def quadSignedArea (Q : Polygon ℂ 4) : ℝ :=
  (1 / 2 : ℝ) * (star (Q 2 - Q 0) * (Q 3 - Q 1)).im

/-- Definitional expansion of `quadSignedArea`. -/
theorem quadSignedArea_def (Q : Polygon ℂ 4) :
    quadSignedArea Q = (1 / 2 : ℝ) * (star (Q 2 - Q 0) * (Q 3 - Q 1)).im := by rfl

/-- The fan triangle signed areas sum to `quadSignedArea Q` independently of `z`. -/
theorem sum_triSignedArea_eq_quadSignedArea (Q : Polygon ℂ 4) (z : ℂ) :
    ∑ k : Fin 4, triSignedArea Q z k = quadSignedArea Q := sum_triSignedArea Q z

/-- Any point in `kernel Q` forces `0 < quadSignedArea Q`. -/
theorem quadSignedArea_pos_of_mem_kernel {Q : Polygon ℂ 4} {z : ℂ} (hz : z ∈ kernel Q) :
    0 < quadSignedArea Q := by
  rw [← sum_triSignedArea_eq_quadSignedArea Q z]
  exact Finset.sum_pos (fun k _ ↦ mem_kernel_iff.mp hz k) Finset.univ_nonempty

private lemma im_conj_mul_det (u v : ℂ) :
    (star u * v).im = u.re * v.im - u.im * v.re := by
  simp only [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring

private lemma re_conj_mul_comm (u v : ℂ) : (star u * v).re = (star v * u).re := by
  rw [← Complex.conj_re, ← Complex.star_def, star_mul, star_star]

private lemma re_conj_mul_self_normSq (w : ℂ) : (star w * w).re = ‖w‖ ^ 2 := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- Each fan triangle signed area `z ↦ triSignedArea Q z k` is real-affine. -/
theorem triSignedArea_affine (Q : Polygon ℂ 4) {s t : ℝ} (hst : s + t = 1) (z₁ z₂ : ℂ)
    (k : Fin 4) :
    triSignedArea Q (s • z₁ + t • z₂) k =
      s * triSignedArea Q z₁ k + t * triSignedArea Q z₂ k := by
  have h := two_mul_triSignedArea_affine Q (s • z₁ + t • z₂) k
  have h1 := two_mul_triSignedArea_affine Q z₁ k
  have h2 := two_mul_triSignedArea_affine Q z₂ k
  have him : (star (edgeVec Q k) * (s • z₁ + t • z₂)).im =
      s * (star (edgeVec Q k) * z₁).im + t * (star (edgeVec Q k) * z₂).im := by
    simp only [mul_add, Complex.add_im, Complex.real_smul]
    have hs1 : (star (edgeVec Q k) * ((s : ℂ) * z₁)).im = s * (star (edgeVec Q k) * z₁).im := by
      rw [mul_left_comm, Complex.im_ofReal_mul]
    have ht1 : (star (edgeVec Q k) * ((t : ℂ) * z₂)).im = t * (star (edgeVec Q k) * z₂).im := by
      rw [mul_left_comm, Complex.im_ofReal_mul]
    rw [hs1, ht1]
  have h2mul : 2 * triSignedArea Q (s • z₁ + t • z₂) k =
      2 * (s * triSignedArea Q z₁ k + t * triSignedArea Q z₂ k) := by
    linear_combination h - s * h1 - t * h2 + him - (star (Q k) * Q (k + 1)).im * hst
  linarith

/-- Continuity of `z ↦ triSignedArea Q z k`. -/
theorem continuous_triSignedArea (Q : Polygon ℂ 4) (k : Fin 4) :
    Continuous (fun z ↦ triSignedArea Q z k) := by
  have hfun : (fun z ↦ triSignedArea Q z k) =
      fun z ↦ (1 / 2 : ℝ) * ((star (Q k) * Q (k + 1)).im + (star (edgeVec Q k) * z).im) := by
    ext z; linarith [two_mul_triSignedArea_affine Q z k]
  rw [hfun]; fun_prop

/-- The kernel `kernel Q` of a quadrilateral is open in `ℂ`. -/
theorem isOpen_kernel (Q : Polygon ℂ 4) : IsOpen (kernel Q) := by
  have hset : kernel Q = ⋂ k : Fin 4, {z : ℂ | 0 < triSignedArea Q z k} := by
    ext z; simp [mem_kernel_iff]
  rw [hset]
  exact isOpen_iInter_of_finite fun k ↦ isOpen_lt continuous_const (continuous_triSignedArea Q k)

/-- Real-affinity of `(z, u) ↦ gradCoeff Q z u f k`. -/
theorem gradCoeff_affine (Q : Polygon ℂ 4) {s t : ℝ} (hst : s + t = 1) (z₁ z₂ : ℂ)
    (u₁ u₂ : ℝ) (f : Fin 4 → ℝ) (k : Fin 4) :
    gradCoeff Q (s • z₁ + t • z₂) (s * u₁ + t * u₂) f k =
      s • gradCoeff Q z₁ u₁ f k + t • gradCoeff Q z₂ u₂ f k := by
  have ht : t = 1 - s := by linarith
  subst ht
  simp only [gradCoeff_def, spokeVec_def, Complex.real_smul, Complex.ofReal_add,
    Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul]
  ring

/-- Additivity of `optValue Q z` in the corner values `f`. -/
theorem optValue_add (Q : Polygon ℂ 4) (z : ℂ) (f₁ f₂ : Fin 4 → ℝ) :
    optValue Q z (f₁ + f₂) = optValue Q z f₁ + optValue Q z f₂ := by
  simp only [optValue_def, Pi.add_apply, mul_add, Finset.sum_add_distrib, add_div]

/-- Homogeneity of `optValue Q z` in the corner values `f`. -/
theorem optValue_smul (Q : Polygon ℂ 4) (z : ℂ) (c : ℝ) (f : Fin 4 → ℝ) :
    optValue Q z (c • f) = c * optValue Q z f := by
  simp only [optValue_def, Pi.smul_apply, smul_eq_mul]
  have hsum : ∑ k : Fin 4, spokeWeight Q z k * (c * f k) =
      c * ∑ k : Fin 4, spokeWeight Q z k * f k := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsum, mul_div_assoc]

/-- Corner data sampled from an affine function `z ↦ Re(conj a * z) + b`. -/
@[nolint defsWithUnderscore]
def affineCornerData (Q : Polygon ℂ 4) (a : ℂ) (b : ℝ) : Fin 4 → ℝ :=
  fun k ↦ (star a * Q k).re + b

/-- Definitional expansion of `affineCornerData`. -/
theorem affineCornerData_def (Q : Polygon ℂ 4) (a : ℂ) (b : ℝ) :
    affineCornerData Q a b = fun k ↦ (star a * Q k).re + b := by rfl

/-- Evaluation formula for `affineCornerData`. -/
@[simp]
theorem affineCornerData_apply (Q : Polygon ℂ 4) (a : ℂ) (b : ℝ) (k : Fin 4) :
    affineCornerData Q a b k = (star a * Q k).re + b := by rfl

/-- Zero parameters produce zero corner data. -/
@[simp]
theorem affineCornerData_zero (Q : Polygon ℂ 4) : affineCornerData Q 0 0 = 0 := by ext k; simp

/-- Additivity of `affineCornerData` in `(a, b)`. -/
theorem affineCornerData_add (Q : Polygon ℂ 4) (a₁ a₂ : ℂ) (b₁ b₂ : ℝ) :
    affineCornerData Q (a₁ + a₂) (b₁ + b₂) =
      affineCornerData Q a₁ b₁ + affineCornerData Q a₂ b₂ := by
  ext k; simp only [affineCornerData_apply, Pi.add_apply, star_add, add_mul, Complex.add_re]; ring

/-- Real homogeneity of `affineCornerData` in `(a, b)`. -/
theorem affineCornerData_smul (Q : Polygon ℂ 4) (r : ℝ) (a : ℂ) (b : ℝ) :
    affineCornerData Q (r • a) (r * b) = r • affineCornerData Q a b := by
  ext k
  simp only [affineCornerData_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul, star_mul',
    Complex.star_def, Complex.conj_ofReal, mul_assoc, Complex.re_ofReal_mul]
  ring

/-- Predicate asserting that corner data `f : Fin 4 → ℝ` is sampled from a real affine function. -/
@[nolint defsWithUnderscore]
def isAffineData (Q : Polygon ℂ 4) (f : Fin 4 → ℝ) : Prop :=
  ∃ a : ℂ, ∃ b : ℝ, f = affineCornerData Q a b

/-- Definitional unfolding of `isAffineData`. -/
theorem isAffineData_def (Q : Polygon ℂ 4) (f : Fin 4 → ℝ) :
    isAffineData Q f ↔ ∃ a : ℂ, ∃ b : ℝ, f = affineCornerData Q a b := by exact Iff.rfl

/-- Characterization of `isAffineData`. -/
theorem isAffineData_iff {Q : Polygon ℂ 4} {f : Fin 4 → ℝ} :
    isAffineData Q f ↔ ∃ a : ℂ, ∃ b : ℝ, f = affineCornerData Q a b := by exact Iff.rfl

/-- Linear evaluation map `(a, b) ↦ affineCornerData Q a b` from `ℂ × ℝ` into `ℝ⁴`. -/
@[nolint defsWithUnderscore]
def affineEvalMap (Q : Polygon ℂ 4) : (ℂ × ℝ) →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun p := affineCornerData Q p.1 p.2
  map_add' p₁ p₂ := affineCornerData_add Q p₁.1 p₂.1 p₁.2 p₂.2
  map_smul' r p := affineCornerData_smul Q r p.1 p.2

/-- Evaluation formula for `affineEvalMap`. -/
@[simp]
theorem affineEvalMap_apply (Q : Polygon ℂ 4) (p : ℂ × ℝ) :
    affineEvalMap Q p = affineCornerData Q p.1 p.2 := by rfl

/-- The subspace `P ⊂ ℝ⁴` of affine corner data for `Q`. -/
@[nolint defsWithUnderscore]
noncomputable def affineSubspace (Q : Polygon ℂ 4) : Submodule ℝ (Fin 4 → ℝ) :=
  LinearMap.range (affineEvalMap Q)

/-- Definitional expansion of `affineSubspace`. -/
theorem affineSubspace_def (Q : Polygon ℂ 4) :
    affineSubspace Q = LinearMap.range (affineEvalMap Q) := by rfl

/-- Membership in `affineSubspace Q` characterizes affine corner data. -/
@[simp]
theorem mem_affineSubspace_iff {Q : Polygon ℂ 4} {f : Fin 4 → ℝ} :
    f ∈ affineSubspace Q ↔ isAffineData Q f := by
  simp only [affineSubspace_def, LinearMap.mem_range, affineEvalMap_apply, Prod.exists,
    isAffineData_def]
  exact exists₂_congr fun _ _ ↦ eq_comm

/-- The affine subspace `P ⊂ ℝ⁴` has dimension at most `3`. -/
theorem finrank_affineSubspace_le (Q : Polygon ℂ 4) :
    Module.finrank ℝ (affineSubspace Q) ≤ 3 := by
  rw [affineSubspace_def]
  have h1 := LinearMap.finrank_range_le (affineEvalMap Q)
  have h2 : Module.finrank ℝ (ℂ × ℝ) = 3 := by
    rw [Module.finrank_prod, Complex.finrank_real_complex, Module.finrank_self]
  exact h1.trans h2.le

/-- Algebraic identity `i * c_k = 2 * A_k * a` for affine corner data with inserted value
`u = Re(conj a * z) + b`. -/
theorem I_mul_gradCoeff_affineCornerData (Q : Polygon ℂ 4) (z a : ℂ) (b : ℝ) (k : Fin 4) :
    Complex.I * gradCoeff Q z ((star a * z).re + b) (affineCornerData Q a b) k =
      2 * (triSignedArea Q z k : ℂ) * a := by
  rw [gradCoeff_def, edgeVec_def, spokeVec_def, spokeVec_def, triSignedArea_def, spokeVec_def,
    spokeVec_def, im_conj_mul_det]
  change Complex.I * _ = ((2 : ℝ) : ℂ) * _ * a
  apply Complex.ext
  · simp only [Complex.I_mul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im, affineCornerData_apply,
      Complex.star_def, Complex.conj_re, Complex.conj_im, mul_zero, sub_zero, zero_mul]
    ring
  · simp only [Complex.I_mul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im, affineCornerData_apply,
      Complex.star_def, Complex.conj_re, Complex.conj_im, mul_zero, sub_zero, zero_mul]
    ring

/-- For affine corner data `f = affineCornerData Q a b` with `u = Re(conj a * z) + b`, every
nondegenerate triangle has constant gradient `g_k = a`. -/
theorem triGrad_affineCornerData {Q : Polygon ℂ 4} {z : ℂ} (a : ℂ) (b : ℝ) {k : Fin 4}
    (hA : triSignedArea Q z k ≠ 0) :
    triGrad Q z ((star a * z).re + b) (affineCornerData Q a b) k = a := by
  rw [triGrad_def, I_mul_gradCoeff_affineCornerData]
  have hA' : (2 * (triSignedArea Q z k : ℂ)) ≠ 0 := by exact_mod_cast mul_ne_zero two_ne_zero hA
  rw [mul_comm _ a, mul_div_cancel_right₀ a hA']

/-- Linear precision: for affine corner data `f = affineCornerData Q a b`, the optimal inserted
value reproduces `u^*(z; f) = Re(conj a * z) + b` whenever all triangle areas and `ℓ(z)` are
nonzero. -/
theorem optValue_affineCornerData {Q : Polygon ℂ 4} {z : ℂ} (a : ℂ) (b : ℝ)
    (hA : ∀ k : Fin 4, triSignedArea Q z k ≠ 0) (hℓ : cotWeightSum Q z ≠ 0) :
    optValue Q z (affineCornerData Q a b) = (star a * z).re + b := by
  have hsum : ∑ k : Fin 4, spokeCurrent Q z ((star a * z).re + b) (affineCornerData Q a b) k =
      0 := Finset.sum_eq_zero fun k _ ↦ by
    rw [spokeCurrent_def, triGrad_affineCornerData a b (hA k),
      triGrad_affineCornerData a b (hA (k - 1)), sub_self, mul_zero, Complex.zero_im]
  exact ((sum_spokeCurrent_eq_zero_iff _ _ hℓ).mp hsum).symm

/-- Kernel specialization of linear precision for `optValue`. -/
theorem optValue_affineCornerData_of_mem_kernel {Q : Polygon ℂ 4} {z : ℂ} (hz : z ∈ kernel Q)
    (a : ℂ) (b : ℝ) : optValue Q z (affineCornerData Q a b) = (star a * z).re + b :=
  optValue_affineCornerData a b (fun k ↦ (mem_kernel_iff.mp hz k).ne')
    (cotWeightSum_pos_of_mem_kernel hz).ne'

/-- At the optimal inserted value, affine corner data yields constant triangle gradient `a` on
every triangle. -/
theorem triGrad_optValue_affineCornerData {Q : Polygon ℂ 4} {z : ℂ} (a : ℂ) (b : ℝ)
    (hA : ∀ k : Fin 4, triSignedArea Q z k ≠ 0) (hℓ : cotWeightSum Q z ≠ 0) (k : Fin 4) :
    triGrad Q z (optValue Q z (affineCornerData Q a b)) (affineCornerData Q a b) k = a := by
  rw [optValue_affineCornerData a b hA hℓ, triGrad_affineCornerData a b (hA k)]

/-- For affine corner data `f = affineCornerData Q a b`, the reduced Dirichlet energy is
`E_D^*(z; f) = |a|^2 * quadSignedArea Q`, independent of `z`. -/
theorem optEnergy_affineCornerData {Q : Polygon ℂ 4} {z : ℂ} (a : ℂ) (b : ℝ)
    (hA : ∀ k : Fin 4, triSignedArea Q z k ≠ 0) (hℓ : cotWeightSum Q z ≠ 0) :
    optEnergy Q z (affineCornerData Q a b) = ‖a‖ ^ 2 * quadSignedArea Q := by
  rw [optEnergy_def, optValue_affineCornerData a b hA hℓ,
    dirichletEnergy_eq_sum_area_mul_normSq _ _ hA]
  have hterm : ∑ k : Fin 4,
      triSignedArea Q z k * ‖triGrad Q z ((star a * z).re + b) (affineCornerData Q a b) k‖ ^ 2 =
      (∑ k : Fin 4, triSignedArea Q z k) * ‖a‖ ^ 2 := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [triGrad_affineCornerData a b (hA k)]
  rw [hterm, sum_triSignedArea_eq_quadSignedArea, mul_comm]

/-- Kernel specialization: `E_D^*(z; f) = |a|^2 * quadSignedArea Q` for `z ∈ kernel Q`. -/
theorem optEnergy_affineCornerData_of_mem_kernel {Q : Polygon ℂ 4} {z : ℂ} (hz : z ∈ kernel Q)
    (a : ℂ) (b : ℝ) : optEnergy Q z (affineCornerData Q a b) = ‖a‖ ^ 2 * quadSignedArea Q :=
  optEnergy_affineCornerData a b (fun k ↦ (mem_kernel_iff.mp hz k).ne')
    (cotWeightSum_pos_of_mem_kernel hz).ne'

/-- Any two valid insertion points yield the same reduced Dirichlet energy on affine data. -/
theorem optEnergy_affineSubspace_eq {Q : Polygon ℂ 4} {z₁ z₂ : ℂ}
    (hz₁ : z₁ ∈ kernel Q) (hz₂ : z₂ ∈ kernel Q) {f : Fin 4 → ℝ} (hf : f ∈ affineSubspace Q) :
    optEnergy Q z₁ f = optEnergy Q z₂ f := by
  rw [mem_affineSubspace_iff] at hf; obtain ⟨a, b, rfl⟩ := hf
  rw [optEnergy_affineCornerData_of_mem_kernel hz₁, optEnergy_affineCornerData_of_mem_kernel hz₂]

/-- Boundary summation identity `∑ k, c_k = ∑ k, h_k (z_{k-1} - z_{k+1})`, independent of
`(z, u)`. -/
theorem sum_gradCoeff_eq (Q : Polygon ℂ 4) (z : ℂ) (u : ℝ) (h : Fin 4 → ℝ) :
    ∑ k : Fin 4, gradCoeff Q z u h k =
      ∑ k : Fin 4, (h k : ℂ) * (Q (k - 1) - Q (k + 1)) := by
  have hexp : ∀ k : Fin 4, gradCoeff Q z u h k =
      (u : ℂ) * edgeVec Q k + ((h (k + 1) : ℂ) * Q k - (h k : ℂ) * Q (k + 1)) +
        ((h k : ℂ) - (h (k + 1) : ℂ)) * z := fun k ↦ by
    rw [gradCoeff_def, spokeVec_def, spokeVec_def]; ring
  simp_rw [hexp, Finset.sum_add_distrib]
  have hu : ∑ k : Fin 4, (u : ℂ) * edgeVec Q k = 0 := by
    rw [← Finset.mul_sum, sum_edgeVec, mul_zero]
  have hshift_z : ∑ k : Fin 4, (h (k + 1) : ℂ) * z = ∑ k : Fin 4, (h k : ℂ) * z :=
    Fintype.sum_equiv (Equiv.addRight (1 : Fin 4)) _ _ fun _ ↦ rfl
  have hz : ∑ k : Fin 4, ((h k : ℂ) - (h (k + 1) : ℂ)) * z = 0 := by
    simp_rw [sub_mul, Finset.sum_sub_distrib, hshift_z, sub_self]
  have hshift_Q : ∑ k : Fin 4, (h (k + 1) : ℂ) * Q k = ∑ k : Fin 4, (h k : ℂ) * Q (k - 1) :=
    Fintype.sum_equiv (Equiv.addRight (1 : Fin 4)) _ _ fun k ↦ by simp
  rw [hu, zero_add, hz, add_zero, Finset.sum_sub_distrib, hshift_Q, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Explicit boundary formula showing `L^*(z) *ᵥ f` is independent of `z` for affine corner data
`f = affineCornerData Q a b`. -/
theorem schurMatrix_mulVec_affineCornerData {Q : Polygon ℂ 4} {z : ℂ} (a : ℂ) (b : ℝ)
    (hA : ∀ k : Fin 4, triSignedArea Q z k ≠ 0) (hℓ : cotWeightSum Q z ≠ 0) :
    schurMatrix Q z *ᵥ affineCornerData Q a b =
      fun k ↦ (1 / 2 : ℝ) * (star a * (Complex.I * (Q (k - 1) - Q (k + 1)))).re := by
  set f := affineCornerData Q a b
  have hdot : ∀ h : Fin 4 → ℝ,
      dotProduct h (schurMatrix Q z *ᵥ f) =
        ∑ k : Fin 4, h k * ((1 / 2 : ℝ) * (star a * (Complex.I * (Q (k - 1) - Q (k + 1)))).re) :=
    fun h ↦ by
    have hsym : dotProduct f (schurMatrix Q z *ᵥ h) = dotProduct h (schurMatrix Q z *ᵥ f) := by
      rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, (schurMatrix_isSymm Q z).eq,
        dotProduct_comm]
    have hpol : 2 * dotProduct h (schurMatrix Q z *ᵥ f) =
        optEnergy Q z (f + h) - optEnergy Q z f - optEnergy Q z h := by
      rw [optEnergy_eq_quadraticForm (f + h) hℓ, optEnergy_eq_quadraticForm f hℓ,
        optEnergy_eq_quadraticForm h hℓ, Matrix.mulVec_add, dotProduct_add, add_dotProduct,
        add_dotProduct, hsym]
      ring
    set uf := optValue Q z f; set uh := optValue Q z h
    have hg_add : ∀ k : Fin 4, triGrad Q z (uf + uh) (f + h) k =
        triGrad Q z uf f k + triGrad Q z uh h k := fun k ↦ by
      simp only [triGrad_def, gradCoeff_def, Pi.add_apply, Complex.ofReal_add]; ring
    have he_diff : optEnergy Q z (f + h) - optEnergy Q z f - optEnergy Q z h =
        2 * ∑ k : Fin 4, triSignedArea Q z k * (star a * triGrad Q z uh h k).re := by
      rw [optEnergy_def, optEnergy_def, optEnergy_def, optValue_add Q z f h,
        dirichletEnergy_eq_sum_area_mul_normSq _ _ hA,
        dirichletEnergy_eq_sum_area_mul_normSq _ _ hA,
        dirichletEnergy_eq_sum_area_mul_normSq _ _ hA,
        ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hg_add k, triGrad_optValue_affineCornerData a b hA hℓ k]
      have hnorm : ‖a + triGrad Q z uh h k‖ ^ 2 =
          ‖a‖ ^ 2 + ‖triGrad Q z uh h k‖ ^ 2 + 2 * (star a * triGrad Q z uh h k).re := by
        have hsplit : star (a + triGrad Q z uh h k) * (a + triGrad Q z uh h k) =
            star a * a + star (triGrad Q z uh h k) * triGrad Q z uh h k +
              (star a * triGrad Q z uh h k + star (triGrad Q z uh h k) * a) := by
          rw [star_add]; ring
        rw [← re_conj_mul_self_normSq, hsplit, Complex.add_re, Complex.add_re, Complex.add_re,
          re_conj_mul_self_normSq, re_conj_mul_self_normSq,
          re_conj_mul_comm (triGrad Q z uh h k) a]
        ring
      rw [hnorm]; ring
    have hterm : ∀ k : Fin 4, triSignedArea Q z k * (star a * triGrad Q z uh h k).re =
        (1 / 2 : ℝ) * (star a * (Complex.I * gradCoeff Q z uh h k)).re := fun k ↦ by
      rw [triGrad_def]
      have hdiv : star a * (Complex.I * gradCoeff Q z uh h k / (2 * (triSignedArea Q z k : ℂ))) =
          (star a * (Complex.I * gradCoeff Q z uh h k)) /
            ((2 * triSignedArea Q z k : ℝ) : ℂ) := by push_cast; ring
      rw [hdiv, div_eq_mul_inv, ← Complex.ofReal_inv, Complex.re_mul_ofReal]
      have hAk := hA k; field_simp [hAk]
    have hsum_term : ∑ k : Fin 4, triSignedArea Q z k * (star a * triGrad Q z uh h k).re =
        (1 / 2 : ℝ) * (star a * (Complex.I * ∑ k : Fin 4, gradCoeff Q z uh h k)).re := by
      calc ∑ k : Fin 4, triSignedArea Q z k * (star a * triGrad Q z uh h k).re
          = ∑ k : Fin 4, (1 / 2 : ℝ) * (star a * (Complex.I * gradCoeff Q z uh h k)).re :=
              Finset.sum_congr rfl fun k _ ↦ hterm k
        _ = (1 / 2 : ℝ) * (star a * (Complex.I * ∑ k : Fin 4, gradCoeff Q z uh h k)).re := by
              conv_rhs => rw [Finset.mul_sum, Finset.mul_sum, Complex.re_sum, Finset.mul_sum]
    have hboundary : (1 / 2 : ℝ) *
        (star a * (Complex.I * ∑ k : Fin 4, gradCoeff Q z uh h k)).re =
        ∑ k : Fin 4,
          h k * ((1 / 2 : ℝ) * (star a * (Complex.I * (Q (k - 1) - Q (k + 1)))).re) := by
      rw [sum_gradCoeff_eq, Finset.mul_sum, Finset.mul_sum, Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hm : star a * (Complex.I * ((h k : ℂ) * (Q (k - 1) - Q (k + 1)))) =
          ((h k : ℝ) : ℂ) * (star a * (Complex.I * (Q (k - 1) - Q (k + 1)))) := by ring
      rw [hm, Complex.re_ofReal_mul]; ring
    linarith
  ext i
  simpa [dotProduct, Pi.single_apply] using hdot (Pi.single i 1)

/-- For `z₁, z₂ ∈ kernel Q` and `f ∈ affineSubspace Q`, `L^*(z₁) *ᵥ f = L^*(z₂) *ᵥ f`. -/
theorem schurMatrix_mulVec_affineSubspace_eq {Q : Polygon ℂ 4} {z₁ z₂ : ℂ}
    (hz₁ : z₁ ∈ kernel Q) (hz₂ : z₂ ∈ kernel Q) {f : Fin 4 → ℝ} (hf : f ∈ affineSubspace Q) :
    schurMatrix Q z₁ *ᵥ f = schurMatrix Q z₂ *ᵥ f := by
  rw [mem_affineSubspace_iff] at hf; obtain ⟨a, b, rfl⟩ := hf
  rw [schurMatrix_mulVec_affineCornerData a b (fun k ↦ (mem_kernel_iff.mp hz₁ k).ne')
      (cotWeightSum_pos_of_mem_kernel hz₁).ne',
    schurMatrix_mulVec_affineCornerData a b (fun k ↦ (mem_kernel_iff.mp hz₂ k).ne')
      (cotWeightSum_pos_of_mem_kernel hz₂).ne']

/-- Predicate defining an affine dependency `n ∈ ℝ⁴` of the quadrilateral corners:
`∑ k, n_k = 0` and `∑ k, n_k z_k = 0`. -/
@[nolint defsWithUnderscore]
def isAffineDep (Q : Polygon ℂ 4) (n : Fin 4 → ℝ) : Prop :=
  ∑ k : Fin 4, n k = 0 ∧ ∑ k : Fin 4, n k • Q k = 0

/-- Definitional unfolding of `isAffineDep`. -/
theorem isAffineDep_def (Q : Polygon ℂ 4) (n : Fin 4 → ℝ) :
    isAffineDep Q n ↔ ∑ k : Fin 4, n k = 0 ∧ ∑ k : Fin 4, n k • Q k = 0 := by exact Iff.rfl

/-- Characterization of `isAffineDep`. -/
theorem isAffineDep_iff {Q : Polygon ℂ 4} {n : Fin 4 → ℝ} :
    isAffineDep Q n ↔ ∑ k : Fin 4, n k = 0 ∧ ∑ k : Fin 4, n k • Q k = 0 := by exact Iff.rfl

private lemma dotProduct_affineCornerData_eq (Q : Polygon ℂ 4) (n : Fin 4 → ℝ) (a : ℂ) (b : ℝ) :
    dotProduct n (affineCornerData Q a b) =
      (star a * ∑ k : Fin 4, n k • Q k).re + b * ∑ k : Fin 4, n k := by
  simp only [dotProduct, affineCornerData_apply, mul_add, Finset.sum_add_distrib, Finset.mul_sum,
    Complex.re_sum, Complex.real_smul]
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hm : star a * ((n k : ℂ) * Q k) = ((n k : ℝ) : ℂ) * (star a * Q k) := by ring
    rw [hm, Complex.re_ofReal_mul]
  · exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-- `n` is an affine dependency iff it is orthogonal to all affine corner data. -/
theorem isAffineDep_iff_forall_dotProduct_affineCornerData (Q : Polygon ℂ 4) (n : Fin 4 → ℝ) :
    isAffineDep Q n ↔ ∀ a : ℂ, ∀ b : ℝ, dotProduct n (affineCornerData Q a b) = 0 := by
  constructor
  · rintro ⟨h1, h2⟩ a b
    rw [dotProduct_affineCornerData_eq, h1, h2, mul_zero, mul_zero, Complex.zero_re, add_zero]
  · intro h
    have hb : ∑ k : Fin 4, n k = 0 := by simpa [dotProduct_affineCornerData_eq] using h 0 1
    have hre : (∑ k : Fin 4, n k • Q k).re = 0 := by
      simpa [dotProduct_affineCornerData_eq] using h 1 0
    have him : (∑ k : Fin 4, n k • Q k).im = 0 := by
      have hI0 := h Complex.I 0
      simp only [dotProduct_affineCornerData_eq, Complex.star_def, Complex.conj_I, neg_mul,
        Complex.neg_re, Complex.I_mul_re, zero_mul, add_zero, neg_eq_zero] at hI0
      exact hI0
    exact ⟨hb, Complex.ext hre him⟩

/-- `n` is an affine dependency iff it is orthogonal to `affineSubspace Q`. -/
theorem isAffineDep_iff_forall_mem_affineSubspace (Q : Polygon ℂ 4) (n : Fin 4 → ℝ) :
    isAffineDep Q n ↔ ∀ f ∈ affineSubspace Q, dotProduct n f = 0 := by
  rw [isAffineDep_iff_forall_dotProduct_affineCornerData]
  constructor
  · intro h f hf; rw [mem_affineSubspace_iff] at hf; obtain ⟨a, b, rfl⟩ := hf; exact h a b
  · intro h a b; exact h _ (mem_affineSubspace_iff.mpr ⟨a, b, rfl⟩)

/-- Canonical affine dependency vector `n ∈ ℝ⁴` given by the alternating signed areas of the
corner triples `(Q(k+1), Q(k+2), Q(k+3))`. -/
@[nolint defsWithUnderscore]
noncomputable def affineDep (Q : Polygon ℂ 4) (k : Fin 4) : ℝ :=
  (-1 : ℝ) ^ (k : ℕ) *
    ((1 / 2 : ℝ) * (star (Q (k + 2) - Q (k + 1)) * (Q (k + 3) - Q (k + 1))).im)

/-- Definitional expansion of `affineDep`. -/
theorem affineDep_def (Q : Polygon ℂ 4) :
    affineDep Q = fun k : Fin 4 ↦ (-1 : ℝ) ^ (k : ℕ) *
      ((1 / 2 : ℝ) * (star (Q (k + 2) - Q (k + 1)) * (Q (k + 3) - Q (k + 1))).im) := by rfl

/-- Evaluation formula for `affineDep`. -/
theorem affineDep_apply (Q : Polygon ℂ 4) (k : Fin 4) :
    affineDep Q k = (-1 : ℝ) ^ (k : ℕ) *
      ((1 / 2 : ℝ) * (star (Q (k + 2) - Q (k + 1)) * (Q (k + 3) - Q (k + 1))).im) := by rfl

/-- The canonical vector `affineDep Q` satisfies the affine dependency equations `∑ k, n_k = 0`
and `∑ k, n_k z_k = 0` for every quadrilateral `Q`. -/
theorem isAffineDep_affineDep (Q : Polygon ℂ 4) : isAffineDep Q (affineDep Q) := by
  rw [isAffineDep_iff, Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [affineDep_apply, Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, neg_mul,
    Fin.val_two, even_two, Even.neg_pow, one_pow, show (3 : Fin 4).val = 3 by rfl,
    show (-1 : ℝ) ^ 3 = -1 by norm_num, im_conj_mul_det, Complex.sub_re, Complex.sub_im,
    show (0 : Fin 4) + 1 = 1 by rfl, show (0 : Fin 4) + 2 = 2 by rfl,
    show (0 : Fin 4) + 3 = 3 by rfl, show (1 : Fin 4) + 1 = 2 by rfl,
    show (1 : Fin 4) + 2 = 3 by rfl, show (1 : Fin 4) + 3 = 0 by rfl,
    show (2 : Fin 4) + 1 = 3 by rfl, show (2 : Fin 4) + 2 = 0 by rfl,
    show (2 : Fin 4) + 3 = 1 by rfl, show (3 : Fin 4) + 1 = 0 by rfl,
    show (3 : Fin 4) + 2 = 1 by rfl, show (3 : Fin 4) + 3 = 2 by rfl]
  refine ⟨by ring, Complex.ext ?_ ?_⟩
  · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.zero_re]; ring
  · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, Complex.zero_im]; ring

/-- Even entries of `affineDep Q` sum to `quadSignedArea Q`. -/
theorem affineDep_zero_add_two (Q : Polygon ℂ 4) :
    affineDep Q 0 + affineDep Q 2 = quadSignedArea Q := by
  simp only [affineDep_apply, quadSignedArea_def, Fin.val_zero, pow_zero, one_mul, Fin.val_two,
    even_two, Even.neg_pow, one_pow, im_conj_mul_det, Complex.sub_re, Complex.sub_im,
    show (0 : Fin 4) + 1 = 1 by rfl, show (0 : Fin 4) + 2 = 2 by rfl,
    show (0 : Fin 4) + 3 = 3 by rfl, show (2 : Fin 4) + 1 = 3 by rfl,
    show (2 : Fin 4) + 2 = 0 by rfl, show (2 : Fin 4) + 3 = 1 by rfl]
  ring

/-- Odd entries of `affineDep Q` sum to `-quadSignedArea Q`. -/
theorem affineDep_one_add_three (Q : Polygon ℂ 4) :
    affineDep Q 1 + affineDep Q 3 = -quadSignedArea Q := by
  have h0 := (isAffineDep_affineDep Q).1
  rw [Fin.sum_univ_four] at h0; linarith [affineDep_zero_add_two Q]

/-- Any point in `kernel Q` forces `affineDep Q ≠ 0`. -/
theorem affineDep_ne_zero_of_mem_kernel {Q : Polygon ℂ 4} {z : ℂ} (hz : z ∈ kernel Q) :
    affineDep Q ≠ 0 := by
  intro hn
  have hpos := quadSignedArea_pos_of_mem_kernel hz
  have hsum := affineDep_zero_add_two Q
  rw [hn] at hsum; simp only [Pi.zero_apply, add_zero] at hsum; linarith

/-- Any positively oriented simple quadrilateral has `affineDep Q ≠ 0`. -/
theorem affineDep_ne_zero_of_isPositivelyOriented {Q : Polygon ℂ 4}
    (hpos : Q.IsPositivelyOriented) : affineDep Q ≠ 0 :=
  let ⟨_, hz⟩ := kernel_nonempty hpos
  affineDep_ne_zero_of_mem_kernel hz

/-- When every corner triple `(Q(k+1), Q(k+2), Q(k+3))` is positively oriented, the coefficients
of `affineDep Q` alternate in sign `+ - + -`. -/
theorem affineDep_alternating_sign_of_convex {Q : Polygon ℂ 4}
    (hconv : ∀ k : Fin 4, 0 < (star (Q (k + 2) - Q (k + 1)) * (Q (k + 3) - Q (k + 1))).im)
    (k : Fin 4) : 0 < (-1 : ℝ) ^ (k : ℕ) * affineDep Q k := by
  rw [affineDep_apply, ← mul_assoc, ← sq]
  exact mul_pos (sq_pos_of_ne_zero (pow_ne_zero _ (by norm_num)))
    (mul_pos (by norm_num) (hconv k))

/-- If `u, v ∈ ℂ` are `ℝ`-linearly independent (`Im(conj u * v) ≠ 0`), then any `w ∈ ℂ`
orthogonal to both (`Re(conj u * w) = 0` and `Re(conj v * w) = 0`) vanishes. -/
theorem eq_zero_of_re_conj_mul_eq_zero {u v w : ℂ} (huv : (star u * v).im ≠ 0)
    (hu : (star u * w).re = 0) (hv : (star v * w).re = 0) : w = 0 := by
  rw [im_conj_mul_det] at huv
  simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, neg_mul,
    sub_neg_eq_add] at hu hv
  have hre : w.re * (u.re * v.im - u.im * v.re) = 0 := by
    linear_combination v.im * hu - u.im * hv
  have him : w.im * (u.re * v.im - u.im * v.re) = 0 := by
    linear_combination -v.re * hu + u.re * hv
  exact Complex.ext (mul_eq_zero.mp hre |>.resolve_right huv)
    (mul_eq_zero.mp him |>.resolve_right huv)

/-- Whenever `affineDep Q ≠ 0`, `affineSubspace Q` has dimension exactly `3`. -/
theorem finrank_affineSubspace_eq_three {Q : Polygon ℂ 4} (hn : affineDep Q ≠ 0) :
    Module.finrank ℝ (affineSubspace Q) = 3 := by
  have hex : ∃ k : Fin 4, affineDep Q k ≠ 0 := by
    by_contra hall; push Not at hall; exact hn (funext hall)
  obtain ⟨k, hk⟩ := hex
  have him : (star (Q (k + 2) - Q (k + 1)) * (Q (k + 3) - Q (k + 1))).im ≠ 0 := fun h0 ↦
    hk (by rw [affineDep_apply, h0, mul_zero, mul_zero])
  have hinj : Function.Injective (affineEvalMap Q) := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨a, b⟩ hp
    have hk1 : (star a * Q (k + 1)).re + b = 0 := by simpa using congrFun hp (k + 1)
    have hk2 : (star a * Q (k + 2)).re + b = 0 := by simpa using congrFun hp (k + 2)
    have hk3 : (star a * Q (k + 3)).re + b = 0 := by simpa using congrFun hp (k + 3)
    have hu : (star (Q (k + 2) - Q (k + 1)) * a).re = 0 := by
      rw [re_conj_mul_comm, mul_sub, Complex.sub_re]; linarith
    have hv : (star (Q (k + 3) - Q (k + 1)) * a).re = 0 := by
      rw [re_conj_mul_comm, mul_sub, Complex.sub_re]; linarith
    have ha : a = 0 := eq_zero_of_re_conj_mul_eq_zero him hu hv
    exact Prod.ext ha (by simpa [ha] using hk1)
  rw [affineSubspace_def, LinearMap.finrank_range_of_inj hinj, Module.finrank_prod,
    Complex.finrank_real_complex, Module.finrank_self]

/-- Kernel specialization: `dim (affineSubspace Q) = 3` whenever `(kernel Q).Nonempty`. -/
theorem finrank_affineSubspace_eq_three_of_mem_kernel {Q : Polygon ℂ 4} {z : ℂ}
    (hz : z ∈ kernel Q) : Module.finrank ℝ (affineSubspace Q) = 3 :=
  finrank_affineSubspace_eq_three (affineDep_ne_zero_of_mem_kernel hz)

private def dotProductLM (n : Fin 4 → ℝ) : (Fin 4 → ℝ) →ₗ[ℝ] ℝ where
  toFun f := dotProduct n f
  map_add' f g := dotProduct_add n f g
  map_smul' r f := by simp [dotProduct_smul]

/-- Any nonzero vector `n : Fin 4 → ℝ` has strictly positive squared Euclidean norm `n ⬝ᵥ n`. -/
theorem dotProduct_self_pos_of_ne_zero {n : Fin 4 → ℝ} (hn : n ≠ 0) :
    0 < dotProduct n n := by
  have hne : dotProduct n n ≠ 0 := fun h0 ↦ hn (funext fun k ↦ mul_self_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg (n j)).mp h0 k
      (Finset.mem_univ k)))
  exact lt_of_le_of_ne (Finset.sum_nonneg fun j _ ↦ mul_self_nonneg _) hne.symm

private theorem affineSubspace_eq_ker_dotProductLM {Q : Polygon ℂ 4} (hn : affineDep Q ≠ 0) :
    affineSubspace Q = LinearMap.ker (dotProductLM (affineDep Q)) := by
  have hle : affineSubspace Q ≤ LinearMap.ker (dotProductLM (affineDep Q)) := fun f hf ↦
    (isAffineDep_iff_forall_mem_affineSubspace Q (affineDep Q)).mp (isAffineDep_affineDep Q) f hf
  have hnn := dotProduct_self_pos_of_ne_zero hn
  have hsurj : LinearMap.range (dotProductLM (affineDep Q)) = ⊤ := by
    rw [eq_top_iff]; intro r _
    refine ⟨(r / dotProduct (affineDep Q) (affineDep Q)) • affineDep Q, ?_⟩
    change dotProduct (affineDep Q)
      ((r / dotProduct (affineDep Q) (affineDep Q)) • affineDep Q) = r
    rw [dotProduct_smul, smul_eq_mul]; field_simp [hnn.ne']
  have hrank : Module.finrank ℝ (LinearMap.ker (dotProductLM (affineDep Q))) = 3 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (dotProductLM (affineDep Q))
    rw [hsurj, finrank_top, Module.finrank_self, Module.finrank_pi, Fintype.card_fin] at hrn
    omega
  exact Submodule.eq_of_le_of_finrank_eq hle (by rw [finrank_affineSubspace_eq_three hn, hrank])

/-- When `affineDep Q ≠ 0`, `f : Fin 4 → ℝ` is affine iff it is orthogonal to `affineDep Q`. -/
theorem isAffineData_iff_dotProduct_affineDep {Q : Polygon ℂ 4} (hn : affineDep Q ≠ 0)
    (f : Fin 4 → ℝ) : isAffineData Q f ↔ dotProduct (affineDep Q) f = 0 := by
  rw [← mem_affineSubspace_iff, affineSubspace_eq_ker_dotProductLM hn]; rfl

/-- Kernel specialization: `isAffineData Q f ↔ dotProduct (affineDep Q) f = 0`. -/
theorem isAffineData_iff_dotProduct_affineDep_of_mem_kernel {Q : Polygon ℂ 4} {z : ℂ}
    (hz : z ∈ kernel Q) (f : Fin 4 → ℝ) :
    isAffineData Q f ↔ dotProduct (affineDep Q) f = 0 :=
  isAffineData_iff_dotProduct_affineDep (affineDep_ne_zero_of_mem_kernel hz) f

/-- Whenever `affineDep Q ≠ 0`, the space of affine dependencies is the 1-dimensional line
spanned by `affineDep Q`. -/
theorem isAffineDep_iff_exists_smul {Q : Polygon ℂ 4} (hn : affineDep Q ≠ 0) {m : Fin 4 → ℝ} :
    isAffineDep Q m ↔ ∃ c : ℝ, m = c • affineDep Q := by
  constructor
  · intro hm
    have hnn := (dotProduct_self_pos_of_ne_zero hn).ne'
    let c : ℝ := dotProduct (affineDep Q) m / dotProduct (affineDep Q) (affineDep Q)
    have hdiff_aff : isAffineData Q (m - c • affineDep Q) := by
      rw [isAffineData_iff_dotProduct_affineDep hn, dotProduct_sub, dotProduct_smul, smul_eq_mul]
      dsimp [c]; field_simp [hnn]; ring
    have hdiff_zero : dotProduct (m - c • affineDep Q) (m - c • affineDep Q) = 0 := by
      rw [dotProduct_sub]
      have h1 := (isAffineDep_iff_forall_mem_affineSubspace Q m).mp hm _
        (mem_affineSubspace_iff.mpr hdiff_aff)
      have h2 := (isAffineDep_iff_forall_mem_affineSubspace Q (affineDep Q)).mp
        (isAffineDep_affineDep Q) _ (mem_affineSubspace_iff.mpr hdiff_aff)
      rw [dotProduct_comm (m - c • affineDep Q) m, h1, dotProduct_smul, smul_eq_mul,
        dotProduct_comm (m - c • affineDep Q) (affineDep Q), h2, mul_zero, sub_zero]
    refine ⟨c, sub_eq_zero.mp (funext fun k ↦ mul_self_eq_zero.mp ?_)⟩
    exact (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ ↦ mul_self_nonneg ((m - c • affineDep Q) j))).mp hdiff_zero k (Finset.mem_univ k)
  · rintro ⟨c, rfl⟩
    rw [isAffineDep_iff_forall_mem_affineSubspace]
    intro f hf
    rw [smul_dotProduct,
      (isAffineDep_iff_forall_mem_affineSubspace Q (affineDep Q)).mp (isAffineDep_affineDep Q) f
        hf,
      smul_zero]

/-- Canonical scalar field `z ↦ E_D^*(z; n) / (n ⬝ᵥ n)^2` governing the location dependence of
`E_D^*(z; f)`. -/
@[nolint defsWithUnderscore]
noncomputable def optScalarField (Q : Polygon ℂ 4) (z : ℂ) : ℝ :=
  optEnergy Q z (affineDep Q) / (dotProduct (affineDep Q) (affineDep Q)) ^ 2

/-- Definitional expansion of `optScalarField`. -/
theorem optScalarField_def (Q : Polygon ℂ 4) (z : ℂ) :
    optScalarField Q z =
      optEnergy Q z (affineDep Q) / (dotProduct (affineDep Q) (affineDep Q)) ^ 2 := by rfl

/-- Reference-point stiffness matrix `L_0 = L^*(w)`. -/
@[nolint defsWithUnderscore]
noncomputable def baseStiffnessMatrix (Q : Polygon ℂ 4) (w : ℂ) : Matrix (Fin 4) (Fin 4) ℝ :=
  schurMatrix Q w

/-- Definitional expansion of `baseStiffnessMatrix`. -/
theorem baseStiffnessMatrix_def (Q : Polygon ℂ 4) (w : ℂ) :
    baseStiffnessMatrix Q w = schurMatrix Q w := by rfl

/-- Reference-point scalar landscape `φ_w(z) = optScalarField Q z - optScalarField Q w`. -/
@[nolint defsWithUnderscore]
noncomputable def basePhi (Q : Polygon ℂ 4) (w z : ℂ) : ℝ :=
  optScalarField Q z - optScalarField Q w

/-- Definitional expansion of `basePhi`. -/
theorem basePhi_def (Q : Polygon ℂ 4) (w z : ℂ) :
    basePhi Q w z = optScalarField Q z - optScalarField Q w := by rfl

/-- Changing the reference point shifts `basePhi` by a constant independent of `z`. -/
theorem basePhi_offset (Q : Polygon ℂ 4) (w w' z : ℂ) :
    basePhi Q w z - basePhi Q w' z = optScalarField Q w' - optScalarField Q w := by
  simp only [basePhi_def]; ring

/-- `baseStiffnessMatrix Q w` is symmetric. -/
theorem baseStiffnessMatrix_isSymm (Q : Polygon ℂ 4) (w : ℂ) :
    (baseStiffnessMatrix Q w).IsSymm := schurMatrix_isSymm Q w

/-- For `w ∈ kernel Q`, `baseStiffnessMatrix Q w` is positive semidefinite. -/
theorem baseStiffnessMatrix_posSemidef {Q : Polygon ℂ 4} {w : ℂ} (hw : w ∈ kernel Q)
    (f : Fin 4 → ℝ) : 0 ≤ dotProduct f (baseStiffnessMatrix Q w *ᵥ f) := by
  rw [baseStiffnessMatrix_def,
    ← optEnergy_eq_quadraticForm f (cotWeightSum_pos_of_mem_kernel hw).ne']
  exact optEnergy_nonneg_of_mem_kernel hw f

/-- Rank-one Schur difference formula: for `z, w ∈ kernel Q`,
`L^*(z) - L^*(w) = (optScalarField Q z - optScalarField Q w) • (n n^T)`. -/
theorem schurMatrix_sub_eq_smul_vecMulVec {Q : Polygon ℂ 4} {z w : ℂ}
    (hz : z ∈ kernel Q) (hw : w ∈ kernel Q) :
    schurMatrix Q z - schurMatrix Q w =
      basePhi Q w z • Matrix.vecMulVec (affineDep Q) (affineDep Q) := by
  set n := affineDep Q
  have hn : n ≠ 0 := affineDep_ne_zero_of_mem_kernel hz
  have hnn : dotProduct n n ≠ 0 := (dotProduct_self_pos_of_ne_zero hn).ne'
  have hMz : ∀ p ∈ affineSubspace Q, (schurMatrix Q z - schurMatrix Q w) *ᵥ p = 0 := fun p hp ↦ by
    rw [Matrix.sub_mulVec, schurMatrix_mulVec_affineSubspace_eq hz hw hp, sub_self]
  have hM_sym : (schurMatrix Q z - schurMatrix Q w).IsSymm :=
    (schurMatrix_isSymm Q z).sub (schurMatrix_isSymm Q w)
  have hdecomp : ∀ v : Fin 4 → ℝ,
      ∃ p ∈ affineSubspace Q, v = p + (dotProduct n v / dotProduct n n) • n := fun v ↦
    ⟨v - (dotProduct n v / dotProduct n n) • n, by
      rw [mem_affineSubspace_iff, isAffineData_iff_dotProduct_affineDep hn, dotProduct_sub,
        dotProduct_smul, smul_eq_mul]; field_simp [hnn]; ring, by ring⟩
  have hMn : dotProduct n ((schurMatrix Q z - schurMatrix Q w) *ᵥ n) =
      optEnergy Q z n - optEnergy Q w n := by
    rw [Matrix.sub_mulVec, dotProduct_sub,
      ← optEnergy_eq_quadraticForm n (cotWeightSum_pos_of_mem_kernel hz).ne',
      ← optEnergy_eq_quadraticForm n (cotWeightSum_pos_of_mem_kernel hw).ne']
  have hM_mul : ∀ v : Fin 4 → ℝ, (schurMatrix Q z - schurMatrix Q w) *ᵥ v =
      (dotProduct n v / dotProduct n n) • ((schurMatrix Q z - schurMatrix Q w) *ᵥ n) := fun v ↦ by
    obtain ⟨p, hp, hv⟩ := hdecomp v
    conv_lhs => rw [hv]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, hMz p hp, zero_add]
  ext i j
  simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  let ei : Fin 4 → ℝ := Pi.single i 1
  let ej : Fin 4 → ℝ := Pi.single j 1
  obtain ⟨pi, hpi, hei⟩ := hdecomp ei
  have hdot_pi : dotProduct pi ((schurMatrix Q z - schurMatrix Q w) *ᵥ n) = 0 := by
    rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, hM_sym.eq, hMz pi hpi, zero_dotProduct]
  have h_entry : (schurMatrix Q z - schurMatrix Q w) i j =
      dotProduct ei ((schurMatrix Q z - schurMatrix Q w) *ᵥ ej) := by
    simp [dotProduct, Matrix.mulVec, ei, ej, Pi.single_apply]
  have hdot_ei : dotProduct ei ((schurMatrix Q z - schurMatrix Q w) *ᵥ n) =
      (dotProduct n ei / dotProduct n n) *
        dotProduct n ((schurMatrix Q z - schurMatrix Q w) *ᵥ n) := by
    conv_lhs => rw [hei]
    rw [add_dotProduct, smul_dotProduct, smul_eq_mul, hdot_pi, zero_add]
  have hni : dotProduct n ei = n i := by simp [ei, dotProduct, Pi.single_apply]
  have hnj : dotProduct n ej = n j := by simp [ej, dotProduct, Pi.single_apply]
  rw [h_entry, hM_mul ej, dotProduct_smul, smul_eq_mul, hdot_ei, hMn, hni, hnj,
    basePhi_def, optScalarField_def, optScalarField_def]
  have hnn' : dotProduct (affineDep Q) (affineDep Q) ≠ 0 := hnn
  dsimp only [n]
  field_simp [hnn']

/-- Exact landscape decomposition `E_D^*(z; f) = fᵀ L_0 f + φ_w(z) (nᵀ f)^2` for `z, w ∈ kernel Q`.
-/
theorem optEnergy_eq_baseQuadratic_add {Q : Polygon ℂ 4} {z w : ℂ}
    (hz : z ∈ kernel Q) (hw : w ∈ kernel Q) (f : Fin 4 → ℝ) :
    optEnergy Q z f = dotProduct f (baseStiffnessMatrix Q w *ᵥ f) +
      basePhi Q w z * (dotProduct (affineDep Q) f) ^ 2 := by
  have heq : schurMatrix Q z =
      baseStiffnessMatrix Q w + basePhi Q w z • Matrix.vecMulVec (affineDep Q) (affineDep Q) := by
    rw [baseStiffnessMatrix_def, ← schurMatrix_sub_eq_smul_vecMulVec hz hw]; abel
  rw [optEnergy_eq_quadraticForm f (cotWeightSum_pos_of_mem_kernel hz).ne', heq,
    Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  congr 1
  simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, sq]
  have hinner : ∀ i : Fin 4,
      (∑ j : Fin 4, affineDep Q i * affineDep Q j * f j) =
        affineDep Q i * ∑ j : Fin 4, affineDep Q j * f j := fun i ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hinner, ← mul_assoc, ← Finset.sum_mul]
  rw [Finset.sum_congr rfl fun i _ ↦ mul_comm (f i) (affineDep Q i)]; ring

/-- Characterization of minimizers for non-affine corner data via `optScalarField Q`. -/
theorem isMinOn_optEnergy_iff_isMinOn_optScalarField {Q : Polygon ℂ 4} {f : Fin 4 → ℝ}
    (hf : ¬ isAffineData Q f) {z : ℂ} (hz : z ∈ kernel Q) :
    IsMinOn (fun w ↦ optEnergy Q w f) (kernel Q) z ↔
      IsMinOn (optScalarField Q) (kernel Q) z := by
  have hn := affineDep_ne_zero_of_mem_kernel hz
  have hnf2 : 0 < (dotProduct (affineDep Q) f) ^ 2 :=
    sq_pos_of_ne_zero (mt (isAffineData_iff_dotProduct_affineDep hn f).mpr hf)
  have hle : ∀ w ∈ kernel Q,
      (optEnergy Q z f ≤ optEnergy Q w f ↔ optScalarField Q z ≤ optScalarField Q w) :=
    fun w hw ↦ by
    rw [optEnergy_eq_baseQuadratic_add hz hz f, optEnergy_eq_baseQuadratic_add hw hz f,
      basePhi_def, basePhi_def]
    exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
  exact ⟨fun hmin w hw ↦ (hle w hw).mp (hmin hw), fun hmin w hw ↦ (hle w hw).mpr (hmin hw)⟩

/-- Existence of the landscape decomposition `E_D^*(z; f) = fᵀ L_0 f + φ(z) (nᵀ f)^2` with a
symmetric PSD matrix `L_0` and scalar field `φ` independent of `f`, identifying
`arg min_{z ∈ K} E_D^*(z; f) = arg min_{z ∈ K} φ(z)` for every non-affine `f`. -/
theorem optEnergy_decomposition_exists {Q : Polygon ℂ 4} (hK : (kernel Q).Nonempty) :
    ∃ (L₀ : Matrix (Fin 4) (Fin 4) ℝ) (φ : ℂ → ℝ),
      L₀.IsSymm ∧ (∀ f : Fin 4 → ℝ, 0 ≤ dotProduct f (L₀ *ᵥ f)) ∧
      (∀ z ∈ kernel Q, ∀ f : Fin 4 → ℝ,
        optEnergy Q z f = dotProduct f (L₀ *ᵥ f) + φ z * (dotProduct (affineDep Q) f) ^ 2) ∧
      (∀ f : Fin 4 → ℝ, ¬ isAffineData Q f → ∀ z ∈ kernel Q,
        IsMinOn (fun w ↦ optEnergy Q w f) (kernel Q) z ↔ IsMinOn φ (kernel Q) z) := by
  obtain ⟨w₀, hw₀⟩ := hK
  refine ⟨baseStiffnessMatrix Q w₀, basePhi Q w₀, baseStiffnessMatrix_isSymm Q w₀,
    fun f ↦ baseStiffnessMatrix_posSemidef hw₀ f,
    fun z hz f ↦ optEnergy_eq_baseQuadratic_add hz hw₀ f, fun f hf z hz ↦ ?_⟩
  rw [isMinOn_optEnergy_iff_isMinOn_optScalarField hf hz]
  have hiff : ∀ u ∈ kernel Q,
      (optScalarField Q z ≤ optScalarField Q u ↔ basePhi Q w₀ z ≤ basePhi Q w₀ u) :=
    fun u _ ↦ by simp only [basePhi_def]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  exact ⟨fun hmin u hu ↦ (hiff u hu).mp (hmin hu), fun hmin u hu ↦ (hiff u hu).mpr (hmin hu)⟩

end Papers.arxiv_2609_00917
